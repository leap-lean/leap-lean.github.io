import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part91
import Submission.ConwayDiagram.TorusShell.Part28
import Submission.ConwayDiagram.TorusShell.Part29

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem csus_level_sheet_bdry_cycle_orientations : (ContinuousOn modelTorusProj (plSolidTorus (1 / 2) \ plCoreSquare) ∧
      (∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ z : Torus2, modelTorusProj (modelTorusParam r z) = z) ∧
      (∀ u ∈ plSolidTorus (1 / 2) \ plCoreSquare,
        0 < plTorusDist u ∧ modelTorusParam (plTorusDist u) (modelTorusProj u) = u)) →
    ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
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
           (((Φ_col e.1) 0 - 2) * (Φ_col e.2) 2 - (Φ_col e.1) 2 * ((Φ_col e.2) 0 - 2) < 0) ∧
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
  intro _hPolar
    V_out O_sub σ_ori β_out β_in Φ_col
    c δ_col r₁ r₁' r₂' r₂ R_box η₀ sgn cells_βin cells_βout
    K K₀ V_S₀ K_fcore sideOfSimp cells_core cells_MK S
    hComp_V hOpen_Osub
    hCont_βout hInj_βout hMaps_βout
    hCont_βin hInj_βin hMaps_βin
    hCont_Φcol hMaps_Φcol hInv_βout hInv_βin
    hc_Ioo hδ_pos hδ_le
    hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
    hsgn hBase hBlend hSpec
  dsimp only

  let c_s : ℝ := c + sgn * η₀
  let r_a : ℝ := csus_rA r₁' δ_col

  have hr₁_pos : 0 < r₁ := by linarith
  have hr₁_ra : r₁ < r_a := by dsimp [r_a, csus_rA]; linarith
  have hra_hi : r_a < 5 / 16 := by dsimp [r_a, csus_rA]; linarith
  have hc_s : c_s ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) := hBase.2.2.2.2.1 sgn hsgn

  have hFrame_sub_shell : ∀ u ∈ planarFrame c_s r₁ r_a, u ∈ plTorusShell (1 / 4) (5 / 16) := by
    rintro u ⟨hlo, hhi, hu1⟩
    have h0_abs : |u 0 - 2| ≤ r_a := le_trans (le_max_left _ _) hhi
    have hu0_lo : 27 / 16 < u 0 := by linarith [(abs_le.mp h0_abs).1]
    have hu1_abs : |u 1| < 1 / 64 := by rw [hu1]; exact abs_lt.mpr hc_s
    have hmax01 : max (|u 0|) (|u 1|) = u 0 := by
      rw [abs_of_pos (by linarith)]
      exact max_eq_left (by linarith)
    have hdist : plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
      unfold plTorusDist
      rw [hmax01]
    exact ⟨by rw [hdist]; linarith, by rw [hdist]; linarith⟩

  have hBdry1_sub_shell : ∀ u ∈ planarFrameBdry c_s r₁, u ∈ plTorusShell (1 / 4) (5 / 16) := by
    rintro u ⟨hr_eq, hu1⟩
    exact hFrame_sub_shell u ⟨le_of_eq hr_eq.symm, le_of_lt (hr_eq.trans_lt hr₁_ra), hu1⟩

  obtain ⟨E_in, E_out, hEin_iff, hEin_ne, hEout_ne, hEin_nd, hEout_nd, hPerm_S, hDisj_verts,
      hProps_Ein_base, hCov_Ein_3D, hDisjSeg_Ein_3D,
      hProps_Eout, hCov_Eout, hDisjSeg_Eout⟩ :=
    csus_bdry_edges_split_affine_cover_and_outer_ccw
      V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀ sgn
      cells_βin cells_βout K K₀ V_S₀ K_fcore sideOfSimp cells_core cells_MK S
      hComp_V hOpen_Osub
      hCont_βout hInj_βout hMaps_βout
      hCont_βin hInj_βin hMaps_βin
      hCont_Φcol hMaps_Φcol hInv_βout hInv_βin
      hc_Ioo hδ_pos hδ_le
      hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hsgn hBase hBlend hSpec

  obtain ⟨S_in, E_a, hOri_Sin, hEa_ne, hEa_nd, hPerm_Sin, hCarr_Sin, hDet_Sin,
      hProps_Ea, hCov_Ea_3D, hDisjSeg_Ea_3D⟩ :=
    csus_inner_collar_subsurf_and_seam_cycle
      tri_surf_partition_valid_fans_and_chi_add
      V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀ sgn
      cells_βin cells_βout K K₀ V_S₀ K_fcore sideOfSimp cells_core cells_MK S E_in
      hCont_βin hMaps_βin hCont_Φcol hInv_βin
      hc_Ioo hδ_pos hδ_le
      hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hsgn hBase hBlend hSpec
      hEin_nd hEin_iff

  let rotFn : Bool × Bool → ℝ × ℝ → ℝ × ℝ := fun m p =>
    match m with
    | (false, false) => (p.1, p.2)
    | (false, true)  => (-p.2, p.1)
    | (true, false)  => (-p.1, -p.2)
    | (true, true)   => (p.2, -p.1)

  let rotInvIdx : Bool × Bool → Bool × Bool := fun m =>
    match m with
    | (false, false) => (false, false)
    | (false, true)  => (true, true)
    | (true, false)  => (true, false)
    | (true, true)   => (false, true)

  have hRot_left : ∀ (m : Bool × Bool) (p : ℝ × ℝ), rotFn (rotInvIdx m) (rotFn m p) = p := by
    rintro ⟨b₁, b₂⟩ p
    cases b₁ <;> cases b₂ <;> simp [rotInvIdx, rotFn]

  have hRot_right : ∀ (m : Bool × Bool) (p : ℝ × ℝ), rotFn m (rotFn (rotInvIdx m) p) = p := by
    rintro ⟨b₁, b₂⟩ p
    cases b₁ <;> cases b₂ <;> simp [rotInvIdx, rotFn]

  have hRot_norm : ∀ (m : Bool × Bool) (p : ℝ × ℝ),
      max (|(rotFn m p).1|) (|(rotFn m p).2|) = max (|p.1|) (|p.2|) := by
    rintro ⟨b₁, b₂⟩ p
    cases b₁ <;> cases b₂ <;> simp [rotFn, abs_neg, max_comm]

  have hRot_cross : ∀ (m : Bool × Bool) (a b : ℝ × ℝ),
      (rotFn m a).1 * (rotFn m b).2 - (rotFn m a).2 * (rotFn m b).1 =
        a.1 * b.2 - a.2 * b.1 := by
    rintro ⟨b₁, b₂⟩ a b
    cases b₁ <;> cases b₂
    · dsimp only [rotFn]
    · dsimp only [rotFn]; ring
    · dsimp only [rotFn]; ring
    · dsimp only [rotFn]; ring

  have hRot_det : ∀ (m : Bool × Bool) (a b d : ℝ × ℝ),
      ((rotFn m b).1 - (rotFn m a).1) * ((rotFn m d).2 - (rotFn m a).2) -
        ((rotFn m b).2 - (rotFn m a).2) * ((rotFn m d).1 - (rotFn m a).1) =
        (b.1 - a.1) * (d.2 - a.2) - (b.2 - a.2) * (d.1 - a.1) := by
    rintro ⟨b₁, b₂⟩ a b d
    cases b₁ <;> cases b₂
    · dsimp only [rotFn]
    · dsimp only [rotFn]; ring
    · dsimp only [rotFn]; ring
    · dsimp only [rotFn]; ring

  have hRot_diag : ∀ (m : Bool × Bool) (a b : ℝ × ℝ),
      ((a.1 ≤ a.2 ∧ b.1 ≤ b.2) ∨ (a.2 ≤ a.1 ∧ b.2 ≤ b.1)) →
      ((a.1 ≤ -a.2 ∧ b.1 ≤ -b.2) ∨ (-a.2 ≤ a.1 ∧ -b.2 ≤ b.1)) →
      (((rotFn m a).1 ≤ (rotFn m a).2 ∧ (rotFn m b).1 ≤ (rotFn m b).2) ∨
       ((rotFn m a).2 ≤ (rotFn m a).1 ∧ (rotFn m b).2 ≤ (rotFn m b).1)) ∧
      (((rotFn m a).1 ≤ -((rotFn m a).2) ∧ (rotFn m b).1 ≤ -((rotFn m b).2)) ∨
       (-((rotFn m a).2) ≤ (rotFn m a).1 ∧ -((rotFn m b).2) ≤ (rotFn m b).1)) := by
    rintro ⟨b₁, b₂⟩ a b h1 h2
    cases b₁ <;> cases b₂ <;> dsimp only [rotFn]
    · exact ⟨h1, h2⟩
    · refine ⟨h2.symm, ?_⟩
      rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    · refine ⟨?_, ?_⟩
      · rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
      · rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
    · refine ⟨?_, ?_⟩
      · rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
      · rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩

  let proj02Lin : R3 →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun u => (u 0, u 2)
      map_add' := fun u v => by ext <;> simp [PiLp.add_apply]
      map_smul' := fun r u => by ext <;> simp [PiLp.smul_apply] }

  let rotLin : Bool × Bool → (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := fun m =>
    { toFun := rotFn m
      map_add' := fun p q => by
        rcases m with ⟨b₁, b₂⟩
        cases b₁ <;> cases b₂ <;> simp [rotFn, add_comm]
      map_smul' := fun r p => by
        rcases m with ⟨b₁, b₂⟩
        cases b₁ <;> cases b₂ <;> simp [rotFn, mul_neg] }

  let psiAff : Bool × Bool → R3 →ᵃ[ℝ] (ℝ × ℝ) := fun m =>
    ((rotLin m).comp proj02Lin).toAffineMap +
      AffineMap.const ℝ R3 (rotFn m (-2, 0))

  have hPsi_eval : ∀ (m : Bool × Bool) (u : R3), psiAff m u = rotFn m (u 0 - 2, u 2) := by
    intro m u
    change rotLin m (u 0, u 2) + rotLin m (-2, 0) = rotLin m (u 0 - 2, u 2)
    rw [← LinearMap.map_add]
    congr 1
    ext <;> simp [sub_eq_add_neg]

  have hCont_psi : ∀ m : Bool × Bool, Continuous (psiAff m) := by
    intro m
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hCont_proj : Continuous (fun u : R3 => (u 0 - 2, u 2)) :=
      ((hCont_coord 0).sub continuous_const).prodMk (hCont_coord 2)
    have hCont_rot : Continuous (rotFn m) := by
      rcases m with ⟨b₁, b₂⟩
      cases b₁ <;> cases b₂ <;> dsimp only [rotFn]
      · exact continuous_fst.prodMk continuous_snd
      · exact continuous_snd.neg.prodMk continuous_fst
      · exact continuous_fst.neg.prodMk continuous_snd.neg
      · exact continuous_snd.prodMk continuous_fst.neg
    have hEq : (psiAff m : R3 → ℝ × ℝ) = rotFn m ∘ fun u : R3 => (u 0 - 2, u 2) := by
      funext u
      exact hPsi_eval m u
    rw [hEq]
    exact hCont_rot.comp hCont_proj

  have hInj_psi : ∀ m : Bool × Bool, Set.InjOn (psiAff m) {u : R3 | u 1 = c_s} := by
    intro m u₁ hu₁ u₂ hu₂ hEq
    rw [hPsi_eval, hPsi_eval] at hEq
    have hpair : (u₁ 0 - 2, u₁ 2) = (u₂ 0 - 2, u₂ 2) := by
      calc (u₁ 0 - 2, u₁ 2)
          = rotFn (rotInvIdx m) (rotFn m (u₁ 0 - 2, u₁ 2)) := (hRot_left m _).symm
        _ = rotFn (rotInvIdx m) (rotFn m (u₂ 0 - 2, u₂ 2)) := by rw [hEq]
        _ = (u₂ 0 - 2, u₂ 2) := hRot_left m _
    have h0 : u₁ 0 = u₂ 0 := by linarith [(Prod.mk.inj hpair).1]
    have h1 : u₁ 1 = u₂ 1 := hu₁.trans hu₂.symm
    have h2 : u₁ 2 = u₂ 2 := (Prod.mk.inj hpair).2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  let liftSlice : ℝ × ℝ → R3 := fun p => BraidClosure.mkR3 (2 + p.1) c_s p.2

  have hLift_props : ∀ (m : Bool × Bool) (r : ℝ) (q : ℝ × ℝ),
      max (|q.1|) (|q.2|) = r →
      let u := liftSlice (rotFn (rotInvIdx m) q)
      u ∈ planarFrameBdry c_s r ∧ psiAff m u = q := by
    intro m r q hq
    dsimp only
    let p := rotFn (rotInvIdx m) q
    have hu0 : (liftSlice p) 0 = 2 + p.1 := rfl
    have hu1 : (liftSlice p) 1 = c_s := rfl
    have hu2 : (liftSlice p) 2 = p.2 := rfl
    refine ⟨⟨?_, hu1⟩, ?_⟩
    · change max (|(liftSlice p) 0 - 2|) (|(liftSlice p) 2|) = r
      rw [hu0, hu2, show 2 + p.1 - 2 = p.1 by ring]
      dsimp only [p]
      rw [hRot_norm]
      exact hq
    · rw [hPsi_eval, hu0, hu2, show 2 + p.1 - 2 = p.1 by ring]
      exact hRot_right m q

  obtain ⟨e_hd, he_hd⟩ := List.exists_mem_of_ne_nil E_a hEa_ne
  have he_hd_bdry : e_hd ∈ annBdryEdges S_in :=
    hPerm_Sin.symm.subset (List.mem_append_right _ he_hd)
  have he_hd_dir : e_hd ∈ annDirEdges S_in := by
    unfold annBdryEdges at he_hd_bdry
    exact (List.mem_filter.mp he_hd_bdry).1
  have hv₀_vert : e_hd.1 ∈ annSurfVerts S_in := by
    unfold annDirEdges at he_hd_dir
    rw [List.mem_flatMap] at he_hd_dir
    rcases he_hd_dir with ⟨t₀, ht₀, he_t₀⟩
    unfold annSurfVerts
    simp only [List.mem_dedup, List.mem_flatMap]
    refine ⟨t₀, ht₀, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t₀ ⊢
    rcases he_t₀ with rfl | rfl | rfl <;> simp

  have hv₀_bdry : Φ_col e_hd.1 ∈ planarFrameBdry c_s r_a :=
    (hProps_Ea e_hd he_hd).2 e_hd.1 (left_mem_segment ℝ e_hd.1 e_hd.2)

  have hex_m : ∃ m : Bool × Bool, (psiAff m (Φ_col e_hd.1)).1 = r_a := by
    have hmax : max (|(Φ_col e_hd.1) 0 - 2|) (|(Φ_col e_hd.1) 2|) = r_a := hv₀_bdry.1
    rcases max_choice (|(Φ_col e_hd.1) 0 - 2|) (|(Φ_col e_hd.1) 2|) with hm0 | hm2
    · have ha : |(Φ_col e_hd.1) 0 - 2| = r_a := hm0.symm.trans hmax
      rcases abs_choice ((Φ_col e_hd.1) 0 - 2) with hp | hn
      · refine ⟨(false, false), ?_⟩
        rw [hPsi_eval (false, false) (Φ_col e_hd.1)]; dsimp only [rotFn]; linarith
      · refine ⟨(true, false), ?_⟩
        rw [hPsi_eval (true, false) (Φ_col e_hd.1)]; dsimp only [rotFn]; linarith
    · have hb : |(Φ_col e_hd.1) 2| = r_a := hm2.symm.trans hmax
      rcases abs_choice ((Φ_col e_hd.1) 2) with hp | hn
      · refine ⟨(true, true), ?_⟩
        rw [hPsi_eval (true, true) (Φ_col e_hd.1)]; dsimp only [rotFn]; linarith
      · refine ⟨(false, true), ?_⟩
        rw [hPsi_eval (false, true) (Φ_col e_hd.1)]; dsimp only [rotFn]; linarith

  obtain ⟨m₀, hm₀_east⟩ := hex_m
  let ϕ : R3 → ℝ × ℝ := fun y => psiAff m₀ (Φ_col y)

  have hSub_Sin_W : annSurfCarrier S_in ⊆ V_out \ O_sub := by
    intro y hy
    obtain ⟨hfr, hβ⟩ := hCarr_Sin y hy
    rw [← hβ]
    exact hMaps_βin (hFrame_sub_shell (Φ_col y) hfr)

  have hCont_ϕ : ContinuousOn ϕ (annSurfCarrier S_in) :=
    (hCont_psi m₀).comp_continuousOn (hCont_Φcol.mono hSub_Sin_W)

  have hInj_ϕ : Set.InjOn ϕ (annSurfCarrier S_in) := by
    intro y₁ hy₁ y₂ hy₂ hEq
    obtain ⟨⟨_, _, hu1⟩, hβ1⟩ := hCarr_Sin y₁ hy₁
    obtain ⟨⟨_, _, hu2⟩, hβ2⟩ := hCarr_Sin y₂ hy₂
    have hΦ_eq : Φ_col y₁ = Φ_col y₂ := hInj_psi m₀ hu1 hu2 hEq
    calc y₁ = β_in (Φ_col y₁) := hβ1.symm
      _ = β_in (Φ_col y₂) := by rw [hΦ_eq]
      _ = y₂ := hβ2

  have hBounds_ϕ : ∀ y ∈ annSurfCarrier S_in,
      r₁ ≤ max (|(ϕ y).1|) (|(ϕ y).2|) ∧ max (|(ϕ y).1|) (|(ϕ y).2|) ≤ r_a := by
    intro y hy
    obtain ⟨⟨hlo, hhi, _⟩, _⟩ := hCarr_Sin y hy
    dsimp only [ϕ]
    rw [hPsi_eval, hRot_norm]
    exact ⟨hlo, hhi⟩

  have hDet_ϕ : ∀ t ∈ S_in,
      0 < ((ϕ t.2.1).1 - (ϕ t.1).1) * ((ϕ t.2.2).2 - (ϕ t.1).2) -
          ((ϕ t.2.1).2 - (ϕ t.1).2) * ((ϕ t.2.2).1 - (ϕ t.1).1) := by
    intro t ht
    dsimp only [ϕ]
    rw [hPsi_eval, hPsi_eval, hPsi_eval, hRot_det]
    have hsub1 : ((Φ_col t.2.1) 0 - 2) - ((Φ_col t.1) 0 - 2) = (Φ_col t.2.1) 0 - (Φ_col t.1) 0 := by ring
    have hsub2 : ((Φ_col t.2.2) 0 - 2) - ((Φ_col t.1) 0 - 2) = (Φ_col t.2.2) 0 - (Φ_col t.1) 0 := by ring
    dsimp only
    rw [hsub1, hsub2]
    exact hDet_Sin t ht

  have hSeg_Ein_sub : ∀ e ∈ E_in,
      segment ℝ (Φ_col e.1) (Φ_col e.2) ⊆ planarFrameBdry c_s r₁ := by
    intro e he v hv
    rw [hCov_Ein_3D]
    exact Set.mem_biUnion he hv

  have hProps_Ein_ϕ : ∀ e ∈ E_in,
      max (|(ϕ e.1).1|) (|(ϕ e.1).2|) = r₁ ∧
      max (|(ϕ e.2).1|) (|(ϕ e.2).2|) = r₁ ∧
      ϕ '' segment ℝ e.1 e.2 = segment ℝ (ϕ e.1) (ϕ e.2) ∧
      (((ϕ e.1).1 ≤ (ϕ e.1).2 ∧ (ϕ e.2).1 ≤ (ϕ e.2).2) ∨
       ((ϕ e.1).2 ≤ (ϕ e.1).1 ∧ (ϕ e.2).2 ≤ (ϕ e.2).1)) ∧
      (((ϕ e.1).1 ≤ -((ϕ e.1).2) ∧ (ϕ e.2).1 ≤ -((ϕ e.2).2)) ∨
       (-((ϕ e.1).2) ≤ (ϕ e.1).1 ∧ -((ϕ e.2).2) ≤ (ϕ e.2).1)) := by
    intro e he
    obtain ⟨_, hb1, hb2, hβ_seg, hd1, hd2, _⟩ := hProps_Ein_base e he
    have hmax1 : max (|(ϕ e.1).1|) (|(ϕ e.1).2|) = r₁ := by
      dsimp only [ϕ]; rw [hPsi_eval, hRot_norm]; exact hb1.1
    have hmax2 : max (|(ϕ e.2).1|) (|(ϕ e.2).2|) = r₁ := by
      dsimp only [ϕ]; rw [hPsi_eval, hRot_norm]; exact hb2.1
    have hΦ_seg : Φ_col '' segment ℝ e.1 e.2 = segment ℝ (Φ_col e.1) (Φ_col e.2) := by
      rw [← hβ_seg, ← Set.image_comp]
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        change Φ_col (β_in v) ∈ _
        rw [hInv_βin v (hBdry1_sub_shell v (hSeg_Ein_sub e he hv))]
        exact hv
      · intro v hv
        exact ⟨v, hv, hInv_βin v (hBdry1_sub_shell v (hSeg_Ein_sub e he hv))⟩
    have hϕ_seg : ϕ '' segment ℝ e.1 e.2 = segment ℝ (ϕ e.1) (ϕ e.2) := by
      change (psiAff m₀ ∘ Φ_col) '' segment ℝ e.1 e.2 = _
      rw [Set.image_comp, hΦ_seg]
      exact image_segment ℝ (psiAff m₀) (Φ_col e.1) (Φ_col e.2)
    have hdiag := hRot_diag m₀ ((Φ_col e.1) 0 - 2, (Φ_col e.1) 2)
      ((Φ_col e.2) 0 - 2, (Φ_col e.2) 2) hd1 hd2
    dsimp only [ϕ] at hmax1 hmax2 hϕ_seg ⊢
    rw [hPsi_eval m₀ (Φ_col e.1), hPsi_eval m₀ (Φ_col e.2)]
    exact ⟨by rw [← hPsi_eval]; exact hmax1,
           by rw [← hPsi_eval]; exact hmax2,
           by rw [← hPsi_eval, ← hPsi_eval]; exact hϕ_seg,
           hdiag.1, hdiag.2⟩

  have hCov_Ein_ϕ :
      {p : ℝ × ℝ | max (|p.1|) (|p.2|) = r₁} =
        (⋃ e ∈ E_in, segment ℝ (ϕ e.1) (ϕ e.2)) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hq
      obtain ⟨hu_bdry, hpsi_u⟩ := hLift_props m₀ r₁ q hq
      let u := liftSlice (rotFn (rotInvIdx m₀) q)
      have hu_mem : u ∈ ⋃ e ∈ E_in, segment ℝ (Φ_col e.1) (Φ_col e.2) := by
        rwa [← hCov_Ein_3D]
      rw [Set.mem_iUnion₂] at hu_mem
      rcases hu_mem with ⟨e, he, hu_seg⟩
      refine ⟨e, he, ?_⟩
      rw [← image_segment ℝ (psiAff m₀) (Φ_col e.1) (Φ_col e.2)]
      exact ⟨u, hu_seg, hpsi_u⟩
    · rintro ⟨e, he, hq_seg⟩
      rw [← image_segment ℝ (psiAff m₀) (Φ_col e.1) (Φ_col e.2)] at hq_seg
      rcases hq_seg with ⟨v, hv_seg, rfl⟩
      have hv_bdry : v ∈ planarFrameBdry c_s r₁ := hSeg_Ein_sub e he hv_seg
      rw [hPsi_eval, hRot_norm]
      exact hv_bdry.1

  have hDisjSeg_Ein_ϕ : ∀ e₁ ∈ E_in, ∀ e₂ ∈ E_in, e₁ ≠ e₂ →
      Disjoint (openSegment ℝ (ϕ e₁.1) (ϕ e₁.2)) (segment ℝ (ϕ e₂.1) (ϕ e₂.2)) := by
    intro e₁ he₁ e₂ he₂ hne
    rw [← image_openSegment ℝ (psiAff m₀) (Φ_col e₁.1) (Φ_col e₁.2),
        ← image_segment ℝ (psiAff m₀) (Φ_col e₂.1) (Φ_col e₂.2)]
    refine Disjoint.image (hDisjSeg_Ein_3D e₁ he₁ e₂ he₂ hne) (hInj_psi m₀) ?_ ?_
    · intro v hv
      exact (hSeg_Ein_sub e₁ he₁ (openSegment_subset_segment ℝ _ _ hv)).2
    · intro v hv
      exact (hSeg_Ein_sub e₂ he₂ hv).2

  have hProps_Ea_ϕ : ∀ e ∈ E_a,
      e.1 ≠ e.2 ∧ ∀ y ∈ segment ℝ e.1 e.2, max (|(ϕ y).1|) (|(ϕ y).2|) = r_a := by
    intro e he
    refine ⟨(hProps_Ea e he).1, fun y hy => ?_⟩
    dsimp only [ϕ]
    rw [hPsi_eval, hRot_norm]
    exact ((hProps_Ea e he).2 y hy).1

  have hCov_Ea_ϕ :
      {p : ℝ × ℝ | max (|p.1|) (|p.2|) = r_a} =
        (⋃ e ∈ E_a, ϕ '' segment ℝ e.1 e.2) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hq
      obtain ⟨hu_bdry, hpsi_u⟩ := hLift_props m₀ r_a q hq
      let u := liftSlice (rotFn (rotInvIdx m₀) q)
      have hu_mem : u ∈ ⋃ e ∈ E_a, Φ_col '' segment ℝ e.1 e.2 := by
        rwa [← hCov_Ea_3D]
      rw [Set.mem_iUnion₂] at hu_mem
      rcases hu_mem with ⟨e, he, y, hy_seg, hy_eq⟩
      refine ⟨e, he, y, hy_seg, ?_⟩
      change psiAff m₀ (Φ_col y) = q
      rw [hy_eq]
      exact hpsi_u
    · rintro ⟨e, he, y, hy_seg, rfl⟩
      exact (hProps_Ea_ϕ e he).2 y hy_seg

  have hDisjSeg_Ea_ϕ : ∀ e₁ ∈ E_a, ∀ e₂ ∈ E_a, e₁ ≠ e₂ →
      Disjoint (ϕ '' openSegment ℝ e₁.1 e₁.2) (ϕ '' segment ℝ e₂.1 e₂.2) := by
    intro e₁ he₁ e₂ he₂ hne
    change Disjoint ((psiAff m₀ ∘ Φ_col) '' openSegment ℝ e₁.1 e₁.2)
      ((psiAff m₀ ∘ Φ_col) '' segment ℝ e₂.1 e₂.2)
    rw [Set.image_comp, Set.image_comp]
    refine Disjoint.image (hDisjSeg_Ea_3D e₁ he₁ e₂ he₂ hne) (hInj_psi m₀) ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact ((hProps_Ea e₁ he₁).2 y (openSegment_subset_segment ℝ _ _ hy)).2
    · rintro _ ⟨y, hy, rfl⟩
      exact ((hProps_Ea e₂ he₂).2 y hy).2

  obtain ⟨N, σ_in, _, hMesh_N, hSign_Ein, hSum_zero⟩ :=
    ann_tri_surf_midpoint_ray_winding_sum
      r₁ r_a S_in ϕ E_in E_a
      hr₁_pos hr₁_ra hOri_Sin hCont_ϕ hInj_ϕ
      (fun y hy => (hBounds_ϕ y hy).1)
      hEin_ne hEin_nd hEa_nd hPerm_Sin
      hProps_Ein_ϕ hCov_Ein_ϕ hDisjSeg_Ein_ϕ
      (fun e he y hy => (hProps_Ea_ϕ e he).2 y hy)

  have hSum_one :=
    outer_seam_east_min_slope_and_ccw_winding
      r₁ r_a S_in ϕ E_in E_a N
      hr₁_pos hr₁_ra hOri_Sin hCont_ϕ hInj_ϕ
      hBounds_ϕ hDet_ϕ
      hEa_ne hEa_nd hPerm_Sin
      (fun e he => ⟨(hProps_Ein_ϕ e he).1, (hProps_Ein_ϕ e he).2.1⟩)
      hProps_Ea_ϕ hCov_Ea_ϕ hDisjSeg_Ea_ϕ
      ⟨e_hd.1, hv₀_vert, hm₀_east⟩
      hMesh_N

  have hσ_eq : σ_in = -1 := by omega

  have hCW_Ein : ∀ e ∈ E_in,
      ((Φ_col e.1) 0 - 2) * (Φ_col e.2) 2 - (Φ_col e.1) 2 * ((Φ_col e.2) 0 - 2) < 0 := by
    intro e he
    have hpos := hSign_Ein e he
    rw [hσ_eq] at hpos
    dsimp only [ϕ] at hpos
    rw [hPsi_eval, hPsi_eval, hRot_cross] at hpos
    norm_num at hpos
    linarith

  refine ⟨E_in, E_out, hEin_ne, hEout_ne, hEin_nd, hEout_nd, hPerm_S, hDisj_verts,
    fun e he => ?_,
    hCov_Ein_3D, hDisjSeg_Ein_3D,
    hProps_Eout, hCov_Eout, hDisjSeg_Eout⟩
  obtain ⟨hne, hb1, hb2, hseg, hd1, hd2, hcells⟩ := hProps_Ein_base e he
  exact ⟨hne, hb1, hb2, hseg, hCW_Ein e he, hd1, hd2, hcells⟩


theorem csus_tri_surf_seam_gluing_and_chi_add : ∀ (S₁ S₂ : List AnnTri3) (E_seam : List (R3 × R3)),
      IsOrientedTriSurf2 S₁ →
      IsOrientedTriSurf2 S₂ →
      E_seam.Nodup →
      (∀ e ∈ E_seam, e ∈ annBdryEdges S₁ ∧ (e.2, e.1) ∈ annBdryEdges S₂) →
      (∀ e ∈ annDirEdges S₁, ∀ e' ∈ annDirEdges S₂, e ≠ e') →
      (∀ t₁ ∈ S₁, ∀ t₂ ∈ S₂,
        annTriSet t₁ ∩ annTriSet t₂ =
          convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3))) →
      (∀ v ∈ annSurfVerts S₁, v ∈ annSurfVerts S₂ →
        (∃ u_in u_out : R3, (u_in, v) ∈ E_seam ∧ (v, u_out) ∈ E_seam) ∧
        (∀ e ∈ annBdryEdges S₁, (e.1 = v ∨ e.2 = v) → e ∈ E_seam) ∧
        (∀ e ∈ annBdryEdges S₂, (e.1 = v ∨ e.2 = v) → (e.2, e.1) ∈ E_seam) ∧
        2 ≤ (annLinkArrows S₂ v).length) →
      IsOrientedTriSurf2 (S₁ ++ S₂) ∧
      annSurfCarrier (S₁ ++ S₂) = annSurfCarrier S₁ ∪ annSurfCarrier S₂ ∧
      (∀ e : R3 × R3, e ∈ annBdryEdges (S₁ ++ S₂) ↔
        (e ∈ annBdryEdges S₁ ∧ e ∉ E_seam) ∨
        (e ∈ annBdryEdges S₂ ∧ (e.2, e.1) ∉ E_seam)) ∧
      annNegTwoChi (S₁ ++ S₂) = annNegTwoChi S₁ + annNegTwoChi S₂ :=
by
  classical
  intro S₁ S₂ E_seam hS₁ hS₂ hSeam_nd hSeam_bdry hDisjDir hInter hShared

  have hIdxEq : ∀ {α : Type _} (l : List α) {i j : ℕ} (hi : i < l.length) (hj : j < l.length),
      i = j → l[i]'hi = l[j]'hj := by
    intro _ _ _ _ _ _ h
    subst h
    rfl

  have hMemVerts : ∀ (K : List AnnTri3) (v : R3),
      v ∈ annSurfVerts K ↔ ∃ t ∈ K, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by
    intro K v
    change v ∈ @List.dedup R3 (Classical.decEq R3) (K.flatMap fun t => [t.1, t.2.1, t.2.2]) ↔ _
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    simp only [List.mem_cons, List.not_mem_nil, or_false]

  have hNodupVerts : ∀ K : List AnnTri3, (annSurfVerts K).Nodup := by
    intro K
    exact @List.nodup_dedup R3 (Classical.decEq R3) (K.flatMap fun t => [t.1, t.2.1, t.2.2])

  have hBdryMem : ∀ (K : List AnnTri3) (e : R3 × R3),
      e ∈ annBdryEdges K ↔ e ∈ annDirEdges K ∧ (e.2, e.1) ∉ annDirEdges K := by
    intro K e
    unfold annBdryEdges
    rw [List.mem_filter]
    simp only [decide_eq_true_eq]

  have hDirVerts : ∀ (K : List AnnTri3) (e : R3 × R3),
      e ∈ annDirEdges K → e.1 ∈ annSurfVerts K ∧ e.2 ∈ annSurfVerts K := by
    intro K e he
    unfold annDirEdges at he
    rw [List.mem_flatMap] at he
    rcases he with ⟨t, ht, he_t⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
    rcases he_t with rfl | rfl | rfl
    · exact ⟨(hMemVerts K t.1).mpr ⟨t, ht, Or.inl rfl⟩,
        (hMemVerts K t.2.1).mpr ⟨t, ht, Or.inr (Or.inl rfl)⟩⟩
    · exact ⟨(hMemVerts K t.2.1).mpr ⟨t, ht, Or.inr (Or.inl rfl)⟩,
        (hMemVerts K t.2.2).mpr ⟨t, ht, Or.inr (Or.inr rfl)⟩⟩
    · exact ⟨(hMemVerts K t.2.2).mpr ⟨t, ht, Or.inr (Or.inr rfl)⟩,
        (hMemVerts K t.1).mpr ⟨t, ht, Or.inl rfl⟩⟩

  have hArrowTri : ∀ (t : AnnTri3) (v : R3) (p : R3 × R3),
      (if @decide (v = t.1) (Classical.propDecidable _) then some (t.2.1, t.2.2)
       else if @decide (v = t.2.1) (Classical.propDecidable _) then some (t.2.2, t.1)
       else if @decide (v = t.2.2) (Classical.propDecidable _) then some (t.1, t.2.1)
       else none) = some p ↔
      (v = t.1 ∧ (t.2.1, t.2.2) = p) ∨
      (v ≠ t.1 ∧ v = t.2.1 ∧ (t.2.2, t.1) = p) ∨
      (v ≠ t.1 ∧ v ≠ t.2.1 ∧ v = t.2.2 ∧ (t.1, t.2.1) = p) := by
    intro t v p
    by_cases h1 : v = t.1
    · subst h1; simp
    · by_cases h2 : v = t.2.1
      · subst h2; simp [h1]
      · by_cases h3 : v = t.2.2
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3]

  have hLinkEmpty : ∀ (K : List AnnTri3) (v : R3),
      v ∉ annSurfVerts K → annLinkArrows K v = [] := by
    intro K v hv_not
    rw [List.eq_nil_iff_forall_not_mem]
    intro p hp
    unfold annLinkArrows at hp
    rw [List.mem_filterMap] at hp
    rcases hp with ⟨t, ht, hp_t⟩
    rw [hArrowTri] at hp_t
    rcases hp_t with ⟨hv, _⟩ | ⟨_, hv, _⟩ | ⟨_, _, hv, _⟩
    · exact hv_not ((hMemVerts K v).mpr ⟨t, ht, Or.inl hv⟩)
    · exact hv_not ((hMemVerts K v).mpr ⟨t, ht, Or.inr (Or.inl hv)⟩)
    · exact hv_not ((hMemVerts K v).mpr ⟨t, ht, Or.inr (Or.inr hv)⟩)

  
  have hOpenFan : ∀ (K : List AnnTri3) (v : R3),
      IsOrientedTriSurf2 K →
      v ∈ annSurfVerts K →
      (∃ e₀ ∈ annBdryEdges K, e₀.1 = v ∨ e₀.2 = v) →
      ∃ (us : List R3) (_ : 2 ≤ us.length),
        us.Nodup ∧
        v ∉ us ∧
        (annLinkArrows K v).Perm
          ((List.finRange (us.length - 1)).map fun i =>
            (us[i.val]'(by omega), us[i.val + 1]'(by omega))) ∧
        (∀ x : R3, (v, x) ∈ annBdryEdges K ↔ x = us[0]'(by omega)) ∧
        (∀ x : R3, (x, v) ∈ annBdryEdges K ↔ x = us[us.length - 1]'(by omega)) ∧
        (∀ x ∈ us, (v, x) ∈ annDirEdges K ∨ (x, v) ∈ annDirEdges K) ∧
        (∀ (j : ℕ) (hj : j < us.length), 1 ≤ j → j + 1 < us.length →
          (v, us[j]'hj) ∈ annDirEdges K ∧ (us[j]'hj, v) ∈ annDirEdges K) := by
    intro K v hK hv hHasBdry
    have hTriDist : ∀ t ∈ K, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
      intro t ht
      have hnc := hK.2.2.1 t ht
      refine ⟨?_, ?_, ?_⟩
      · intro hEq
        refine hnc ((collinear_pair ℝ t.2.1 t.2.2).subset ?_)
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hEq] at hz ⊢
        rcases hz with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · intro hEq
        refine hnc ((collinear_pair ℝ t.1 t.2.2).subset ?_)
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hEq] at hz ⊢
        rcases hz with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
      · intro hEq
        refine hnc ((collinear_pair ℝ t.1 t.2.1).subset ?_)
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hEq] at hz ⊢
        rcases hz with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
    have hOutIff : ∀ x : R3, (v, x) ∈ annDirEdges K ↔ ∃ y : R3, (x, y) ∈ annLinkArrows K v := by
      intro x
      constructor
      · intro hd
        unfold annDirEdges at hd
        rw [List.mem_flatMap] at hd
        rcases hd with ⟨t, ht, he⟩
        obtain ⟨hd12, hd23, hd31⟩ := hTriDist t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨t.2.2, ?_⟩
          unfold annLinkArrows
          rw [List.mem_filterMap]
          exact ⟨t, ht, (hArrowTri t t.1 (t.2.1, t.2.2)).mpr (Or.inl ⟨rfl, rfl⟩)⟩
        · refine ⟨t.1, ?_⟩
          unfold annLinkArrows
          rw [List.mem_filterMap]
          exact ⟨t, ht, (hArrowTri t t.2.1 (t.2.2, t.1)).mpr (Or.inr (Or.inl ⟨hd12.symm, rfl, rfl⟩))⟩
        · refine ⟨t.2.1, ?_⟩
          unfold annLinkArrows
          rw [List.mem_filterMap]
          exact ⟨t, ht,
            (hArrowTri t t.2.2 (t.1, t.2.1)).mpr (Or.inr (Or.inr ⟨hd31, hd23.symm, rfl, rfl⟩))⟩
      · rintro ⟨y, hy⟩
        unfold annLinkArrows at hy
        rw [List.mem_filterMap] at hy
        rcases hy with ⟨t, ht, hp⟩
        rw [hArrowTri] at hp
        unfold annDirEdges
        rw [List.mem_flatMap]
        refine ⟨t, ht, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rcases hp with ⟨rfl, heq⟩ | ⟨_, rfl, heq⟩ | ⟨_, _, rfl, heq⟩
        · exact Or.inl (Prod.ext rfl (congrArg Prod.fst heq).symm)
        · exact Or.inr (Or.inl (Prod.ext rfl (congrArg Prod.fst heq).symm))
        · exact Or.inr (Or.inr (Prod.ext rfl (congrArg Prod.fst heq).symm))
    have hInIff : ∀ x : R3, (x, v) ∈ annDirEdges K ↔ ∃ y : R3, (y, x) ∈ annLinkArrows K v := by
      intro x
      constructor
      · intro hd
        unfold annDirEdges at hd
        rw [List.mem_flatMap] at hd
        rcases hd with ⟨t, ht, he⟩
        obtain ⟨hd12, hd23, hd31⟩ := hTriDist t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨t.2.2, ?_⟩
          unfold annLinkArrows
          rw [List.mem_filterMap]
          exact ⟨t, ht, (hArrowTri t t.2.1 (t.2.2, t.1)).mpr (Or.inr (Or.inl ⟨hd12.symm, rfl, rfl⟩))⟩
        · refine ⟨t.1, ?_⟩
          unfold annLinkArrows
          rw [List.mem_filterMap]
          exact ⟨t, ht,
            (hArrowTri t t.2.2 (t.1, t.2.1)).mpr (Or.inr (Or.inr ⟨hd31, hd23.symm, rfl, rfl⟩))⟩
        · refine ⟨t.2.1, ?_⟩
          unfold annLinkArrows
          rw [List.mem_filterMap]
          exact ⟨t, ht, (hArrowTri t t.1 (t.2.1, t.2.2)).mpr (Or.inl ⟨rfl, rfl⟩)⟩
      · rintro ⟨y, hy⟩
        unfold annLinkArrows at hy
        rw [List.mem_filterMap] at hy
        rcases hy with ⟨t, ht, hp⟩
        rw [hArrowTri] at hp
        unfold annDirEdges
        rw [List.mem_flatMap]
        refine ⟨t, ht, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rcases hp with ⟨rfl, heq⟩ | ⟨_, rfl, heq⟩ | ⟨_, _, rfl, heq⟩
        · exact Or.inr (Or.inr (Prod.ext (congrArg Prod.snd heq).symm rfl))
        · exact Or.inl (Prod.ext (congrArg Prod.snd heq).symm rfl)
        · exact Or.inr (Or.inl (Prod.ext (congrArg Prod.snd heq).symm rfl))
    obtain ⟨us, hus_nd, hv_us, hFan⟩ := hK.2.2.2.2 v hv
    rcases hFan with ⟨h3, hPermCyc⟩ | ⟨h2, hPermOpen⟩
    · exfalso
      have hSymmDir : ∀ x : R3, (v, x) ∈ annDirEdges K ↔ (x, v) ∈ annDirEdges K := by
        intro x
        constructor
        · intro hx
          obtain ⟨y, hy⟩ := (hOutIff x).mp hx
          have hy' := hPermCyc.subset hy
          rw [List.mem_map] at hy'
          rcases hy' with ⟨i, _, hi_eq⟩
          have hi_fst : us[i.val]'i.isLt = x := congrArg Prod.fst hi_eq
          let j_val : ℕ := if i.val = 0 then us.length - 1 else i.val - 1
          have hj_lt : j_val < us.length := by
            dsimp [j_val]
            split_ifs <;> omega
          have hj_mod : (j_val + 1) % us.length = i.val := by
            dsimp [j_val]
            split_ifs with h0
            · rw [show us.length - 1 + 1 = us.length by omega, Nat.mod_self, h0]
            · rw [show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
          let j : Fin us.length := ⟨j_val, hj_lt⟩
          refine (hInIff x).mpr ⟨us[j.val]'j.isLt, hPermCyc.symm.subset ?_⟩
          rw [List.mem_map]
          refine ⟨j, List.mem_finRange j, Prod.ext rfl ?_⟩
          exact (hIdxEq us _ i.isLt hj_mod).trans hi_fst
        · intro hx
          obtain ⟨y, hy⟩ := (hInIff x).mp hx
          have hy' := hPermCyc.subset hy
          rw [List.mem_map] at hy'
          rcases hy' with ⟨i, _, hi_eq⟩
          have hi_snd :
              us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = x :=
            congrArg Prod.snd hi_eq
          let j : Fin us.length :=
            ⟨(i.val + 1) % us.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
          refine (hOutIff x).mpr
            ⟨us[(j.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)),
              hPermCyc.symm.subset ?_⟩
          rw [List.mem_map]
          exact ⟨j, List.mem_finRange j, Prod.ext hi_snd rfl⟩
      rcases hHasBdry with ⟨⟨a, b⟩, hab_bdry, hab_v⟩
      obtain ⟨hab_dir, hnba_dir⟩ := (hBdryMem K (a, b)).mp hab_bdry
      rcases hab_v with rfl | rfl
      · exact hnba_dir ((hSymmDir b).mp hab_dir)
      · exact hnba_dir ((hSymmDir a).mpr hab_dir)
    · have hOutOpen : ∀ x : R3,
          (v, x) ∈ annDirEdges K ↔ ∃ i : Fin (us.length - 1), us[i.val]'(by omega) = x := by
        intro x
        constructor
        · intro hx
          obtain ⟨y, hy⟩ := (hOutIff x).mp hx
          have hy' := hPermOpen.subset hy
          rw [List.mem_map] at hy'
          rcases hy' with ⟨i, _, hi_eq⟩
          exact ⟨i, congrArg Prod.fst hi_eq⟩
        · rintro ⟨i, hi_eq⟩
          refine (hOutIff x).mpr ⟨us[i.val + 1]'(by omega), hPermOpen.symm.subset ?_⟩
          rw [List.mem_map]
          exact ⟨i, List.mem_finRange i, Prod.ext hi_eq rfl⟩
      have hInOpen : ∀ x : R3,
          (x, v) ∈ annDirEdges K ↔ ∃ i : Fin (us.length - 1), us[i.val + 1]'(by omega) = x := by
        intro x
        constructor
        · intro hx
          obtain ⟨y, hy⟩ := (hInIff x).mp hx
          have hy' := hPermOpen.subset hy
          rw [List.mem_map] at hy'
          rcases hy' with ⟨i, _, hi_eq⟩
          exact ⟨i, congrArg Prod.snd hi_eq⟩
        · rintro ⟨i, hi_eq⟩
          refine (hInIff x).mpr ⟨us[i.val]'(by omega), hPermOpen.symm.subset ?_⟩
          rw [List.mem_map]
          exact ⟨i, List.mem_finRange i, Prod.ext rfl hi_eq⟩
      refine ⟨us, h2, hus_nd, hv_us, hPermOpen, ?_, ?_, ?_, ?_⟩
      · intro x
        constructor
        · intro hb
          obtain ⟨hd, hnd⟩ := (hBdryMem K (v, x)).mp hb
          obtain ⟨i, hi_eq⟩ := (hOutOpen x).mp hd
          by_cases hi0 : i.val = 0
          · exact hi_eq.symm.trans (hIdxEq us (by omega) (by omega) hi0)
          · exfalso
            have h1_lt : (i.val - 1) + 1 < us.length := by omega
            have h2_lt : i.val < us.length := by omega
            refine hnd ((hInOpen x).mpr ⟨⟨i.val - 1, by omega⟩, ?_⟩)
            dsimp only
            exact (hIdxEq us h1_lt h2_lt (by omega)).trans hi_eq
        · rintro rfl
          refine (hBdryMem K _).mpr ⟨(hOutOpen _).mpr ⟨⟨0, by omega⟩, rfl⟩, ?_⟩
          intro hIn
          obtain ⟨j, hj_eq⟩ := (hInOpen _).mp hIn
          have hInj := (hus_nd.getElem_inj_iff).mp hj_eq
          omega
      · intro x
        constructor
        · intro hb
          obtain ⟨hd, hnd⟩ := (hBdryMem K (x, v)).mp hb
          obtain ⟨i, hi_eq⟩ := (hInOpen x).mp hd
          by_cases hiL : i.val + 1 = us.length - 1
          · exact hi_eq.symm.trans (hIdxEq us (by omega) (by omega) hiL)
          · exfalso
            have hi_lt := i.isLt
            exact hnd ((hOutOpen x).mpr ⟨⟨i.val + 1, by omega⟩, hi_eq⟩)
        · rintro rfl
          have h1_lt : (us.length - 2) + 1 < us.length := by omega
          have h2_lt : us.length - 1 < us.length := by omega
          refine (hBdryMem K _).mpr
            ⟨(hInOpen _).mpr ⟨⟨us.length - 2, by omega⟩, ?_⟩, ?_⟩
          · dsimp only
            exact hIdxEq us h1_lt h2_lt (by omega)
          · intro hOut
            obtain ⟨j, hj_eq⟩ := (hOutOpen _).mp hOut
            have hInj := (hus_nd.getElem_inj_iff).mp hj_eq
            have hj_lt := j.isLt
            omega
      · intro x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
        by_cases hj1 : j < us.length - 1
        · exact Or.inl ((hOutOpen _).mpr ⟨⟨j, hj1⟩, rfl⟩)
        · have h1_lt : (us.length - 2) + 1 < us.length := by omega
          refine Or.inr ((hInOpen _).mpr ⟨⟨us.length - 2, by omega⟩, ?_⟩)
          dsimp only
          exact hIdxEq us h1_lt hj (by omega)
      · intro j hj hj1 hj2
        have h1_lt : (j - 1) + 1 < us.length := by omega
        refine ⟨(hOutOpen _).mpr ⟨⟨j, by omega⟩, rfl⟩,
          (hInOpen _).mpr ⟨⟨j - 1, by omega⟩, ?_⟩⟩
        dsimp only
        exact hIdxEq us h1_lt hj (by omega)

  
  have hOpenSplice : ∀ (v : R3) (us₁ us₂ : List R3) (arrows₁ arrows₂ : List (R3 × R3))
      (h₁ : 2 ≤ us₁.length) (h₂ : 3 ≤ us₂.length),
      us₁.Nodup →
      v ∉ us₁ →
      us₂.Nodup →
      v ∉ us₂ →
      us₂[0]'(by omega) = us₁[us₁.length - 1]'(by omega) →
      us₂[us₂.length - 1]'(by omega) = us₁[0]'(by omega) →
      (∀ (j : ℕ) (hj : j < us₂.length), 1 ≤ j → j + 1 < us₂.length → us₂[j]'hj ∉ us₁) →
      arrows₁.Perm
        ((List.finRange (us₁.length - 1)).map fun i =>
          (us₁[i.val]'(by omega), us₁[i.val + 1]'(by omega))) →
      arrows₂.Perm
        ((List.finRange (us₂.length - 1)).map fun j =>
          (us₂[j.val]'(by omega), us₂[j.val + 1]'(by omega))) →
      IsValidVertexFan (arrows₁ ++ arrows₂) v := by
    intro v us₁ us₂ arrows₁ arrows₂ h₁ h₂ hus₁_nd hv₁ hus₂_nd hv₂ hEnd0 hEndLast hDisjInt hPerm₁ hPerm₂
    let a : ℕ := us₁.length
    let b : ℕ := us₂.length
    have ha_eq : us₁.length = a := rfl
    have hb_eq : us₂.length = b := rfl
    have ha : 2 ≤ a := h₁
    have hb : 3 ≤ b := h₂
    let ws : List R3 := (us₂.drop 1).take (b - 2)
    let us : List R3 := us₁ ++ ws
    have hws_len : ws.length = b - 2 := by
      simp [ws, b]
      omega
    have hus_len : us.length = a + (b - 2) := by
      simp [us, a, hws_len]
    have h3 : 3 ≤ us.length := by omega
    have hws_get : ∀ (m : ℕ) (hm : m < ws.length), ws[m]'hm = us₂[1 + m]'(by omega) := by
      intro m hm
      dsimp [ws]
      rw [List.getElem_take, List.getElem_drop]
    have hSub_ws : ws.Sublist us₂ :=
      (List.take_sublist (b - 2) (us₂.drop 1)).trans (List.drop_sublist 1 us₂)
    have hws_nd : ws.Nodup := hSub_ws.nodup hus₂_nd
    have hv_ws : v ∉ ws := fun h => hv₂ (hSub_ws.subset h)
    have hv_us : v ∉ us := by
      simp only [us, List.mem_append, not_or]
      exact ⟨hv₁, hv_ws⟩
    have hus_nd : us.Nodup := by
      refine List.nodup_append.mpr ⟨hus₁_nd, hws_nd, ?_⟩
      intro x hx y hy hxy
      subst hxy
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hy
      rw [hws_get m hm] at hx
      exact hDisjInt (1 + m) (by omega) (by omega) (by omega) hx
    have hShift : ∀ (r : ℕ), ∀ _ : r ≤ b - 2,
        us[(a - 1) + r]'(by omega) = us₂[r]'(by omega) := by
      intro r hr
      by_cases hr0 : r = 0
      · subst hr0
        have hlt : (a - 1) + 0 < us₁.length := by omega
        calc us[(a - 1) + 0]'(by omega)
            = us₁[(a - 1) + 0]'hlt := List.getElem_append_left hlt
          _ = us₁[us₁.length - 1]'(by omega) := hIdxEq us₁ hlt (by omega) (by omega)
          _ = us₂[0]'(by omega) := hEnd0.symm
      · have hle : us₁.length ≤ (a - 1) + r := by omega
        have hm_lt : (a - 1) + r - us₁.length < ws.length := by omega
        calc us[(a - 1) + r]'(by omega)
            = ws[(a - 1) + r - us₁.length]'hm_lt := List.getElem_append_right hle
          _ = us₂[1 + ((a - 1) + r - us₁.length)]'(by omega) := hws_get _ hm_lt
          _ = us₂[r]'(by omega) := hIdxEq us₂ (by omega) (by omega) (by omega)
    let cyc : List (R3 × R3) :=
      (List.finRange us.length).map fun i =>
        (us[i.val]'i.isLt, us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
    let lin₁ : List (R3 × R3) :=
      (List.finRange (us₁.length - 1)).map fun i =>
        (us₁[i.val]'(by omega), us₁[i.val + 1]'(by omega))
    let lin₂ : List (R3 × R3) :=
      (List.finRange (us₂.length - 1)).map fun j =>
        (us₂[j.val]'(by omega), us₂[j.val + 1]'(by omega))
    have hCycLen : cyc.length = a + (b - 2) := by
      simp [cyc, hus_len]
    have hLin1Len : lin₁.length = a - 1 := by
      simp [lin₁, a]
    have hLin2Len : lin₂.length = b - 1 := by
      simp [lin₂, b]
    have hLenEq : cyc.length = (lin₁ ++ lin₂).length := by
      rw [List.length_append, hCycLen, hLin1Len, hLin2Len]
      omega
    have hCycEq : cyc = lin₁ ++ lin₂ := by
      refine List.ext_getElem hLenEq ?_
      intro k hk₁ hk₂
      have hk_us : k < us.length := by omega
      have hCyc_k : cyc[k]'hk₁ =
          (us[k]'hk_us, us[(k + 1) % us.length]'(Nat.mod_lt _ (by omega))) := by
        dsimp [cyc]
        rw [List.getElem_map]
        let idx := (List.finRange us.length)[k]'(by simpa [cyc] using hk₁)
        have h_idx : idx.val = k := by simp [idx]
        exact Prod.ext
          (hIdxEq us idx.isLt hk_us h_idx)
          (hIdxEq us _ _ (by rw [h_idx]))
      rw [hCyc_k]
      by_cases hk_lt : k < lin₁.length
      · rw [List.getElem_append_left hk_lt]
        have hk_a1 : k < a - 1 := by omega
        have hLin1_k : lin₁[k]'hk_lt = (us₁[k]'(by omega), us₁[k + 1]'(by omega)) := by
          dsimp [lin₁]
          rw [List.getElem_map]
          let idx := (List.finRange (us₁.length - 1))[k]'(by simpa [lin₁] using hk_lt)
          have h_idx : idx.val = k := by simp [idx]
          exact Prod.ext
            (hIdxEq us₁ _ _ h_idx)
            (hIdxEq us₁ _ _ (by rw [h_idx]))
        rw [hLin1_k]
        have hk_l1 : k < us₁.length := by omega
        have hk1_l1 : k + 1 < us₁.length := by omega
        have hmod : (k + 1) % us.length = k + 1 := Nat.mod_eq_of_lt (by omega)
        refine Prod.ext (List.getElem_append_left hk_l1) ?_
        calc us[(k + 1) % us.length]'(Nat.mod_lt _ (by omega))
            = us[k + 1]'(by omega) := hIdxEq us _ (by omega) hmod
          _ = us₁[k + 1]'hk1_l1 := List.getElem_append_left hk1_l1
      · have hk_ge : lin₁.length ≤ k := Nat.le_of_not_lt hk_lt
        rw [List.getElem_append_right hk_ge]
        let r : ℕ := k - lin₁.length
        have hr_lt : r < lin₂.length := by
          dsimp [r]
          rw [List.length_append] at hk₂
          omega
        have hr_le : r ≤ b - 2 := by omega
        have hk_eq : k = (a - 1) + r := by
          dsimp [r]
          omega
        have hLin2_r : lin₂[k - lin₁.length]'hr_lt =
            (us₂[r]'(by omega), us₂[r + 1]'(by omega)) := by
          dsimp [lin₂]
          rw [List.getElem_map]
          let idx := (List.finRange (us₂.length - 1))[k - lin₁.length]'(by simpa [lin₂] using hr_lt)
          have h_idx : idx.val = r := by simp [idx, r]
          exact Prod.ext
            (hIdxEq us₂ _ _ h_idx)
            (hIdxEq us₂ _ _ (by rw [h_idx]))
        rw [hLin2_r]
        have hFst : us[k]'hk_us = us₂[r]'(by omega) :=
          (hIdxEq us hk_us (by omega) hk_eq).trans (hShift r hr_le)
        refine Prod.ext hFst ?_
        by_cases hr_lt2 : r < b - 2
        · have hmod : (k + 1) % us.length = (a - 1) + (r + 1) := by
            have hk1 : k + 1 = (a - 1) + (r + 1) := by omega
            rw [hk1]
            exact Nat.mod_eq_of_lt (by omega)
          exact (hIdxEq us _ (by omega) hmod).trans (hShift (r + 1) (by omega))
        · have hr_eq : r = b - 2 := by omega
          have hmod : (k + 1) % us.length = 0 := by
            have hk1 : k + 1 = us.length := by omega
            rw [hk1, Nat.mod_self]
          have h0_l1 : 0 < us₁.length := by omega
          calc us[(k + 1) % us.length]'(Nat.mod_lt _ (by omega))
              = us[0]'(by omega) := hIdxEq us _ (by omega) hmod
            _ = us₁[0]'h0_l1 := List.getElem_append_left h0_l1
            _ = us₂[us₂.length - 1]'(by omega) := hEndLast.symm
            _ = us₂[r + 1]'(by omega) := hIdxEq us₂ (by omega) (by omega) (by omega)
    refine ⟨us, hus_nd, hv_us, Or.inl ⟨h3, ?_⟩⟩
    have hPermApp : (arrows₁ ++ arrows₂).Perm (lin₁ ++ lin₂) := hPerm₁.append hPerm₂
    rwa [← hCycEq] at hPermApp

  
  have hSharedInfo : ∀ v ∈ annSurfVerts S₁, v ∈ annSurfVerts S₂ →
      IsValidVertexFan (annLinkArrows (S₁ ++ S₂) v) v ∧
      (∀ x₁ x₂ : R3, (v, x₁) ∈ E_seam → (v, x₂) ∈ E_seam → x₁ = x₂) := by
    intro v hv₁ hv₂
    obtain ⟨⟨u_in, u_out, hu_in, hu_out⟩, _, _, hLen2⟩ := hShared v hv₁ hv₂
    have hb1_in : (u_in, v) ∈ annBdryEdges S₁ := (hSeam_bdry (u_in, v) hu_in).1
    have hb2_in : (v, u_in) ∈ annBdryEdges S₂ := (hSeam_bdry (u_in, v) hu_in).2
    have hb1_out : (v, u_out) ∈ annBdryEdges S₁ := (hSeam_bdry (v, u_out) hu_out).1
    have hb2_out : (u_out, v) ∈ annBdryEdges S₂ := (hSeam_bdry (v, u_out) hu_out).2
    obtain ⟨us₁, h₁_len, hus₁_nd, hv_us₁, hPerm₁, hOut₁, hIn₁, hSpoke₁, _⟩ :=
      hOpenFan S₁ v hS₁ hv₁ ⟨(v, u_out), hb1_out, Or.inl rfl⟩
    obtain ⟨us₂, h₂_len_raw, hus₂_nd, hv_us₂, hPerm₂, hOut₂, hIn₂, _, hInt₂⟩ :=
      hOpenFan S₂ v hS₂ hv₂ ⟨(v, u_in), hb2_in, Or.inl rfl⟩
    have hUniqOut : ∀ x₁ x₂ : R3, (v, x₁) ∈ E_seam → (v, x₂) ∈ E_seam → x₁ = x₂ := by
      intro x₁ x₂ hx₁ hx₂
      have h1 : x₁ = us₁[0]'(by omega) := (hOut₁ x₁).mp (hSeam_bdry (v, x₁) hx₁).1
      have h2 : x₂ = us₁[0]'(by omega) := (hOut₁ x₂).mp (hSeam_bdry (v, x₂) hx₂).1
      exact h1.trans h2.symm
    have hPerm2Len : (annLinkArrows S₂ v).length = us₂.length - 1 := by
      have hEq := hPerm₂.length_eq
      simpa using hEq
    have h₂_len : 3 ≤ us₂.length := by omega
    have hEnd0 : us₂[0]'(by omega) = us₁[us₁.length - 1]'(by omega) := by
      have h1 : u_in = us₁[us₁.length - 1]'(by omega) := (hIn₁ u_in).mp hb1_in
      have h2 : u_in = us₂[0]'(by omega) := (hOut₂ u_in).mp hb2_in
      exact h2.symm.trans h1
    have hEndLast : us₂[us₂.length - 1]'(by omega) = us₁[0]'(by omega) := by
      have h1 : u_out = us₁[0]'(by omega) := (hOut₁ u_out).mp hb1_out
      have h2 : u_out = us₂[us₂.length - 1]'(by omega) := (hIn₂ u_out).mp hb2_out
      exact h2.symm.trans h1
    have hDisjInt : ∀ (j : ℕ) (hj : j < us₂.length),
        1 ≤ j → j + 1 < us₂.length → us₂[j]'hj ∉ us₁ := by
      intro j hj hj1 hj2 hmem
      obtain ⟨hd2_out, hd2_in⟩ := hInt₂ j hj hj1 hj2
      rcases hSpoke₁ (us₂[j]'hj) hmem with hd1_out | hd1_in
      · exact hDisjDir _ hd1_out _ hd2_out rfl
      · exact hDisjDir _ hd1_in _ hd2_in rfl
    have hArrowsApp : annLinkArrows (S₁ ++ S₂) v = annLinkArrows S₁ v ++ annLinkArrows S₂ v := by
      unfold annLinkArrows
      exact List.filterMap_append
    refine ⟨?_, hUniqOut⟩
    rw [hArrowsApp]
    exact hOpenSplice v us₁ us₂ (annLinkArrows S₁ v) (annLinkArrows S₂ v)
      h₁_len h₂_len hus₁_nd hv_us₁ hus₂_nd hv_us₂ hEnd0 hEndLast hDisjInt hPerm₁ hPerm₂

  have hDirApp : annDirEdges (S₁ ++ S₂) = annDirEdges S₁ ++ annDirEdges S₂ := by
    unfold annDirEdges
    exact List.flatMap_append

  have hDir12_nd : (annDirEdges (S₁ ++ S₂)).Nodup := by
    rw [hDirApp]
    exact List.nodup_append.mpr ⟨hS₁.2.1, hS₂.2.1, hDisjDir⟩

  have hVerts12_iff : ∀ v : R3,
      v ∈ annSurfVerts (S₁ ++ S₂) ↔ v ∈ annSurfVerts S₁ ∨ v ∈ annSurfVerts S₂ := by
    intro v
    rw [hMemVerts, hMemVerts, hMemVerts]
    constructor
    · rintro ⟨t, ht, hv⟩
      rcases List.mem_append.mp ht with ht₁ | ht₂
      · exact Or.inl ⟨t, ht₁, hv⟩
      · exact Or.inr ⟨t, ht₂, hv⟩
    · rintro (⟨t, ht₁, hv⟩ | ⟨t, ht₂, hv⟩)
      · exact ⟨t, List.mem_append_left _ ht₁, hv⟩
      · exact ⟨t, List.mem_append_right _ ht₂, hv⟩

  
  have hGoal1 : IsOrientedTriSurf2 (S₁ ++ S₂) := by
    refine ⟨?_, hDir12_nd, ?_, ?_, ?_⟩
    · refine List.nodup_append.mpr ⟨hS₁.1, hS₂.1, ?_⟩
      intro t₁ ht₁ t₂ ht₂ hEq
      subst hEq
      have hd₁ : (t₁.1, t₁.2.1) ∈ annDirEdges S₁ := by
        unfold annDirEdges
        rw [List.mem_flatMap]
        exact ⟨t₁, ht₁, List.mem_cons_self⟩
      have hd₂ : (t₁.1, t₁.2.1) ∈ annDirEdges S₂ := by
        unfold annDirEdges
        rw [List.mem_flatMap]
        exact ⟨t₁, ht₂, List.mem_cons_self⟩
      exact hDisjDir _ hd₁ _ hd₂ rfl
    · intro t ht
      rcases List.mem_append.mp ht with ht₁ | ht₂
      · exact hS₁.2.2.1 t ht₁
      · exact hS₂.2.2.1 t ht₂
    · intro t₁ ht₁ t₂ ht₂
      rcases List.mem_append.mp ht₁ with ht₁_1 | ht₁_2 <;>
        rcases List.mem_append.mp ht₂ with ht₂_1 | ht₂_2
      · exact hS₁.2.2.2.1 t₁ ht₁_1 t₂ ht₂_1
      · exact hInter t₁ ht₁_1 t₂ ht₂_2
      · rw [Set.inter_comm (annTriSet t₁),
            Set.inter_comm ({t₁.1, t₁.2.1, t₁.2.2} : Set R3)]
        exact hInter t₂ ht₂_1 t₁ ht₁_2
      · exact hS₂.2.2.2.1 t₁ ht₁_2 t₂ ht₂_2
    · intro v hv
      have hArrowsApp : annLinkArrows (S₁ ++ S₂) v = annLinkArrows S₁ v ++ annLinkArrows S₂ v := by
        unfold annLinkArrows
        exact List.filterMap_append
      by_cases hv₁ : v ∈ annSurfVerts S₁
      · by_cases hv₂ : v ∈ annSurfVerts S₂
        · exact (hSharedInfo v hv₁ hv₂).1
        · rw [hArrowsApp, hLinkEmpty S₂ v hv₂, List.append_nil]
          exact hS₁.2.2.2.2 v hv₁
      · rcases (hVerts12_iff v).mp hv with hv₁' | hv₂
        · exact absurd hv₁' hv₁
        · rw [hArrowsApp, hLinkEmpty S₁ v hv₁, List.nil_append]
          exact hS₂.2.2.2.2 v hv₂

  
  have hGoal2 : annSurfCarrier (S₁ ++ S₂) = annSurfCarrier S₁ ∪ annSurfCarrier S₂ := by
    ext y
    simp only [annSurfCarrier, List.mem_append, Set.mem_setOf_eq, Set.mem_union]
    constructor
    · rintro ⟨t, ht₁ | ht₂, hy⟩
      · exact Or.inl ⟨t, ht₁, hy⟩
      · exact Or.inr ⟨t, ht₂, hy⟩
    · rintro (⟨t, ht₁, hy⟩ | ⟨t, ht₂, hy⟩)
      · exact ⟨t, Or.inl ht₁, hy⟩
      · exact ⟨t, Or.inr ht₂, hy⟩

  
  have hGoal3 : ∀ e : R3 × R3, e ∈ annBdryEdges (S₁ ++ S₂) ↔
      (e ∈ annBdryEdges S₁ ∧ e ∉ E_seam) ∨
      (e ∈ annBdryEdges S₂ ∧ (e.2, e.1) ∉ E_seam) := by
    intro e
    rw [hBdryMem, hDirApp, List.mem_append, List.mem_append, not_or]
    constructor
    · rintro ⟨he₁ | he₂, hnsw₁, hnsw₂⟩
      · left
        refine ⟨(hBdryMem S₁ e).mpr ⟨he₁, hnsw₁⟩, ?_⟩
        intro he_s
        exact hnsw₂ ((hBdryMem S₂ (e.2, e.1)).mp (hSeam_bdry e he_s).2).1
      · right
        refine ⟨(hBdryMem S₂ e).mpr ⟨he₂, hnsw₂⟩, ?_⟩
        intro hsw_s
        exact hnsw₁ ((hBdryMem S₁ (e.2, e.1)).mp (hSeam_bdry (e.2, e.1) hsw_s).1).1
    · rintro (⟨he_b₁, hne_s⟩ | ⟨he_b₂, hnsw_s⟩)
      · obtain ⟨he_d₁, hnsw₁⟩ := (hBdryMem S₁ e).mp he_b₁
        refine ⟨Or.inl he_d₁, hnsw₁, ?_⟩
        intro hsw_d₂
        have hv₁ : e.1 ∈ annSurfVerts S₁ := (hDirVerts S₁ e he_d₁).1
        have hv₂ : e.1 ∈ annSurfVerts S₂ := (hDirVerts S₂ (e.2, e.1) hsw_d₂).2
        exact hne_s ((hShared e.1 hv₁ hv₂).2.1 e he_b₁ (Or.inl rfl))
      · obtain ⟨he_d₂, hnsw₂⟩ := (hBdryMem S₂ e).mp he_b₂
        refine ⟨Or.inr he_d₂, ?_, hnsw₂⟩
        intro hsw_d₁
        have hv₁ : e.1 ∈ annSurfVerts S₁ := (hDirVerts S₁ (e.2, e.1) hsw_d₁).2
        have hv₂ : e.1 ∈ annSurfVerts S₂ := (hDirVerts S₂ e he_d₂).1
        exact hnsw_s ((hShared e.1 hv₁ hv₂).2.2.1 e he_b₂ (Or.inl rfl))

  
  have hGoal4 : annNegTwoChi (S₁ ++ S₂) = annNegTwoChi S₁ + annNegTwoChi S₂ := by
    have hB1_nd : (annBdryEdges S₁).Nodup := hS₁.2.1.filter _
    have hB2_nd : (annBdryEdges S₂).Nodup := hS₂.2.1.filter _
    have hB12_nd : (annBdryEdges (S₁ ++ S₂)).Nodup := hDir12_nd.filter _
    let B₁ : Finset (R3 × R3) := (annBdryEdges S₁).toFinset
    let B₂ : Finset (R3 × R3) := (annBdryEdges S₂).toFinset
    let B₁₂ : Finset (R3 × R3) := (annBdryEdges (S₁ ++ S₂)).toFinset
    let E : Finset (R3 × R3) := E_seam.toFinset
    let E_sw : Finset (R3 × R3) := E.image Prod.swap
    have hMem_Esw : ∀ e : R3 × R3, e ∈ E_sw ↔ (e.2, e.1) ∈ E_seam := by
      intro e
      simp only [E_sw, E, Finset.mem_image, List.mem_toFinset]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hsw
        exact ⟨(e.2, e.1), hsw, Prod.ext rfl rfl⟩
    have hSub₁ : E ⊆ B₁ := by
      intro e he
      simp only [E, B₁, List.mem_toFinset] at he ⊢
      exact (hSeam_bdry e he).1
    have hSub₂ : E_sw ⊆ B₂ := by
      intro e he
      rw [hMem_Esw] at he
      simp only [B₂, List.mem_toFinset]
      exact (hSeam_bdry (e.2, e.1) he).2
    have hB12_eq : B₁₂ = (B₁ \ E) ∪ (B₂ \ E_sw) := by
      ext e
      simp only [B₁₂, B₁, B₂, E, List.mem_toFinset, Finset.mem_union, Finset.mem_sdiff,
        hMem_Esw, hGoal3]
    have hDisjB : Disjoint (B₁ \ E) (B₂ \ E_sw) := by
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      simp only [B₁, B₂, Finset.mem_sdiff, List.mem_toFinset] at he₁ he₂
      exact hDisjDir e ((hBdryMem S₁ e).mp he₁.1).1 e ((hBdryMem S₂ e).mp he₂.1).1 rfl
    have hCardB12 : B₁₂.card = (B₁ \ E).card + (B₂ \ E_sw).card := by
      rw [hB12_eq, Finset.card_union_of_disjoint hDisjB]
    have hCardSdiff1 : (B₁ \ E).card + E.card = B₁.card :=
      Finset.card_sdiff_add_card_eq_card hSub₁
    have hCardSdiff2 : (B₂ \ E_sw).card + E_sw.card = B₂.card :=
      Finset.card_sdiff_add_card_eq_card hSub₂
    have hCardEsw : E_sw.card = E.card :=
      Finset.card_image_of_injective E Prod.swap_injective
    have hCardB1_len : B₁.card = (annBdryEdges S₁).length := List.toFinset_card_of_nodup hB1_nd
    have hCardB2_len : B₂.card = (annBdryEdges S₂).length := List.toFinset_card_of_nodup hB2_nd
    have hCardB12_len : B₁₂.card = (annBdryEdges (S₁ ++ S₂)).length :=
      List.toFinset_card_of_nodup hB12_nd
    have hCardE_len : E.card = E_seam.length := List.toFinset_card_of_nodup hSeam_nd
    have hBdryLenEq :
        (annBdryEdges (S₁ ++ S₂)).length + 2 * E_seam.length =
          (annBdryEdges S₁).length + (annBdryEdges S₂).length := by
      omega
    let V₁ : Finset R3 := (annSurfVerts S₁).toFinset
    let V₂ : Finset R3 := (annSurfVerts S₂).toFinset
    let V₁₂ : Finset R3 := (annSurfVerts (S₁ ++ S₂)).toFinset
    let V_sh : Finset R3 := V₁ ∩ V₂
    have hV12_eq : V₁₂ = V₁ ∪ V₂ := by
      ext v
      simp only [V₁₂, V₁, V₂, List.mem_toFinset, Finset.mem_union, hVerts12_iff]
    have hCardV_union : V₁₂.card + V_sh.card = V₁.card + V₂.card := by
      dsimp [V_sh]
      rw [hV12_eq]
      exact Finset.card_union_add_card_inter V₁ V₂
    have hCardV1_len : V₁.card = (annSurfVerts S₁).length :=
      List.toFinset_card_of_nodup (hNodupVerts S₁)
    have hCardV2_len : V₂.card = (annSurfVerts S₂).length :=
      List.toFinset_card_of_nodup (hNodupVerts S₂)
    have hCardV12_len : V₁₂.card = (annSurfVerts (S₁ ++ S₂)).length :=
      List.toFinset_card_of_nodup (hNodupVerts (S₁ ++ S₂))
    have hCardEV : E.card = V_sh.card := by
      refine Finset.card_nbij Prod.fst ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_coe, E, V_sh, V₁, V₂, Finset.mem_inter, List.mem_toFinset] at he ⊢
        obtain ⟨hb₁, hb₂⟩ := hSeam_bdry e he
        exact ⟨(hDirVerts S₁ e ((hBdryMem S₁ e).mp hb₁).1).1,
          (hDirVerts S₂ (e.2, e.1) ((hBdryMem S₂ (e.2, e.1)).mp hb₂).1).2⟩
      · intro e₁ he₁ e₂ he₂ hFst
        simp only [Finset.mem_coe, E, List.mem_toFinset] at he₁ he₂
        obtain ⟨hb₁, hb₂⟩ := hSeam_bdry e₁ he₁
        have hv₁ : e₁.1 ∈ annSurfVerts S₁ := (hDirVerts S₁ e₁ ((hBdryMem S₁ e₁).mp hb₁).1).1
        have hv₂ : e₁.1 ∈ annSurfVerts S₂ :=
          (hDirVerts S₂ (e₁.2, e₁.1) ((hBdryMem S₂ (e₁.2, e₁.1)).mp hb₂).1).2
        have he₁' : (e₁.1, e₁.2) ∈ E_seam := he₁
        have he₂' : (e₁.1, e₂.2) ∈ E_seam := by
          rw [hFst]
          exact he₂
        have hSnd : e₁.2 = e₂.2 := (hSharedInfo e₁.1 hv₁ hv₂).2 e₁.2 e₂.2 he₁' he₂'
        exact Prod.ext hFst hSnd
      · intro v hv
        simp only [Finset.mem_coe, V_sh, V₁, V₂, Finset.mem_inter, List.mem_toFinset] at hv
        obtain ⟨⟨_, u_out, _, hu_out⟩, _, _, _⟩ := hShared v hv.1 hv.2
        refine ⟨(v, u_out), ?_, rfl⟩
        simp only [Finset.mem_coe, E, List.mem_toFinset]
        exact hu_out
    have hVertsLenEq :
        (annSurfVerts (S₁ ++ S₂)).length + E_seam.length =
          (annSurfVerts S₁).length + (annSurfVerts S₂).length := by
      omega
    unfold annNegTwoChi
    rw [List.length_append]
    omega

  exact ⟨hGoal1, hGoal2, hGoal3, hGoal4⟩


theorem csus_sc_planar_frame_cut_mesh : (∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
      IsOrientedTriSurf2 S →
      (let S' := cutSurfByPlanes planes S;
       (S ≠ [] → S' ≠ []) ∧
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = annSurfCarrier S ∧
       annBdryCarrier S' = annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S ∧
       (∀ t' ∈ S', ∃ t ∈ S, annTriSet t' ⊆ annTriSet t) ∧
       (∀ t' ∈ S', ∀ p ∈ planes,
         (∀ y ∈ annTriSet t', inner ℝ p.1 y ≤ p.2) ∨
         (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y)))) →
    ∀ (r₁ r₂ : ℝ) (planes : List (R3 × ℝ)),
      0 < r₁ → r₁ < r₂ →
      IsPreconnected (planarFrame 0 r₁ r₂) ∧
      ∃ S : List AnnTri3,
        S ≠ [] ∧
        IsOrientedTriSurf2 S ∧
        annSurfCarrier S = planarFrame 0 r₁ r₂ ∧
        annBdryCarrier S = planarFrameBdry 0 r₁ ∪ planarFrameBdry 0 r₂ ∧
        (∀ t ∈ S, ∀ p ∈ planes,
          (∀ y ∈ annTriSet t, inner ℝ p.1 y ≤ p.2) ∨
          (∀ y ∈ annTriSet t, p.2 ≤ inner ℝ p.1 y)) ∧
        (∀ t ∈ S, 0 < (t.2.1 0 - t.1 0) * (t.2.2 2 - t.1 2) - (t.2.1 2 - t.1 2) * (t.2.2 0 - t.1 0)) ∧
        (∀ t ∈ S,
          (∀ y ∈ annTriSet t, y 1 = 0 ∧ r₁ ≤ y 0 - 2 ∧ y 0 - 2 ≤ r₂ ∧ |y 2| ≤ y 0 - 2) ∨
          (∀ y ∈ annTriSet t, y 1 = 0 ∧ r₁ ≤ y 2 ∧ y 2 ≤ r₂ ∧ |y 0 - 2| ≤ y 2) ∨
          (∀ y ∈ annTriSet t, y 1 = 0 ∧ r₁ ≤ 2 - y 0 ∧ 2 - y 0 ≤ r₂ ∧ |y 2| ≤ 2 - y 0) ∨
          (∀ y ∈ annTriSet t, y 1 = 0 ∧ r₁ ≤ -y 2 ∧ -y 2 ≤ r₂ ∧ |y 0 - 2| ≤ -y 2)) ∧
        (∀ e ∈ annDirEdges S,
          ((max (|e.1 0 - 2|) (|e.1 2|) = r₂ ∧ max (|e.2 0 - 2|) (|e.2 2|) = r₂) ↔
            (e ∈ annBdryEdges S ∧ max (|e.1 0 - 2|) (|e.1 2|) = r₂)) ∧
          (max (|e.1 0 - 2|) (|e.1 2|) = r₂ → e ∈ annBdryEdges S →
            segment ℝ e.1 e.2 ⊆ planarFrameBdry 0 r₂ ∧
            0 < (e.1 0 - 2) * e.2 2 - e.1 2 * (e.2 0 - 2)) ∧
          ((max (|e.1 0 - 2|) (|e.1 2|) = r₁ ∧ max (|e.2 0 - 2|) (|e.2 2|) = r₁) ↔
            (e ∈ annBdryEdges S ∧ max (|e.1 0 - 2|) (|e.1 2|) = r₁)) ∧
          (max (|e.1 0 - 2|) (|e.1 2|) = r₁ → e ∈ annBdryEdges S →
            segment ℝ e.1 e.2 ⊆ planarFrameBdry 0 r₁ ∧
            (e.1 0 - 2) * e.2 2 - e.1 2 * (e.2 0 - 2) < 0)) ∧
        (∀ v ∈ annSurfVerts S, ∀ r_end : ℝ,
          (r_end = r₁ ∨ r_end = r₂) →
          max (|v 0 - 2|) (|v 2|) = r_end →
          (|v 0 - 2| = r_end ∧ |v 2| = r_end) ∨
          ∃ (A B : R3) (p : R3 × ℝ),
            p ∈ planes ∧
            A ∈ planarFrameBdry 0 r_end ∧
            B ∈ planarFrameBdry 0 r_end ∧
            segment ℝ A B ⊆ planarFrameBdry 0 r_end ∧
            v ∈ openSegment ℝ A B ∧
            inner ℝ p.1 v = p.2 ∧
            (inner ℝ p.1 A - p.2) * (inner ℝ p.1 B - p.2) < 0) :=
by
  classical
  intro hCut r₁ r₂ planes hr₁ hr₁₂
  have hr₂_pos : 0 < r₂ := lt_trans hr₁ hr₁₂
  have hr₁_ne : r₁ ≠ 0 := ne_of_gt hr₁
  have hr₂_ne : r₂ ≠ 0 := ne_of_gt hr₂_pos
  have hdiff_pos : 0 < r₂ - r₁ := sub_pos.mpr hr₁₂
  have hdiff_ne : r₂ - r₁ ≠ 0 := ne_of_gt hdiff_pos

  have hExtR3 : ∀ u v : R3, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun x y z => by simp [BraidClosure.mkR3]
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun x y z => by simp [BraidClosure.mkR3]
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun x y z => by simp [BraidClosure.mkR3]

  let r2D : R3 → ℝ := fun u => max (|u 0 - 2|) (|u 2|)
  let det2 : AnnTri3 → ℝ := fun t =>
    (t.2.1 0 - t.1 0) * (t.2.2 2 - t.1 2) - (t.2.1 2 - t.1 2) * (t.2.2 0 - t.1 0)
  let Q_E : Set R3 := {y : R3 | y 1 = 0 ∧ r₁ ≤ y 0 - 2 ∧ y 0 - 2 ≤ r₂ ∧ |y 2| ≤ y 0 - 2}
  let Q_N : Set R3 := {y : R3 | y 1 = 0 ∧ r₁ ≤ y 2 ∧ y 2 ≤ r₂ ∧ |y 0 - 2| ≤ y 2}
  let Q_W : Set R3 := {y : R3 | y 1 = 0 ∧ r₁ ≤ 2 - y 0 ∧ 2 - y 0 ≤ r₂ ∧ |y 2| ≤ 2 - y 0}
  let Q_S : Set R3 := {y : R3 | y 1 = 0 ∧ r₁ ≤ -y 2 ∧ -y 2 ≤ r₂ ∧ |y 0 - 2| ≤ -y 2}
  let QuadTrap : AnnTri3 → Prop := fun t =>
    (∀ y ∈ annTriSet t, y ∈ Q_E) ∨
    (∀ y ∈ annTriSet t, y ∈ Q_N) ∨
    (∀ y ∈ annTriSet t, y ∈ Q_W) ∨
    (∀ y ∈ annTriSet t, y ∈ Q_S)

  
  
  
  have hPreconn_frame : IsPreconnected (planarFrame 0 r₁ r₂) := by
    let Box2 : ℝ → ℝ → ℝ → ℝ → Set R3 := fun a₀ b₀ a₂ b₂ =>
      {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧ x 1 = 0 ∧ a₂ ≤ x 2 ∧ x 2 ≤ b₂}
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
    have hBox2Conv : ∀ a₀ b₀ a₂ b₂ : ℝ, Convex ℝ (Box2 a₀ b₀ a₂ b₂) := by
      intro a₀ b₀ a₂ b₂ x ⟨hx0a, hx0b, hx1, hx2a, hx2b⟩ y ⟨hy0a, hy0b, hy1, hy2a, hy2b⟩ α β hα hβ hαβ
      simp only [Box2, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact ⟨hConvLo hα hβ hαβ hx0a hy0a, hConvHi hα hβ hαβ hx0b hy0b,
        by rw [hx1, hy1]; ring,
        hConvLo hα hβ hαβ hx2a hy2a, hConvHi hα hβ hαβ hx2b hy2b⟩
    let R_E := Box2 (2 + r₁) (2 + r₂) (-r₂) r₂
    let R_N := Box2 (2 - r₂) (2 + r₂) r₁ r₂
    let R_W := Box2 (2 - r₂) (2 - r₁) (-r₂) r₂
    let R_S := Box2 (2 - r₂) (2 + r₂) (-r₂) (-r₁)
    have hPE : IsPreconnected R_E := (hBox2Conv _ _ _ _).isPreconnected
    have hPN : IsPreconnected R_N := (hBox2Conv _ _ _ _).isPreconnected
    have hPW : IsPreconnected R_W := (hBox2Conv _ _ _ _).isPreconnected
    have hPS : IsPreconnected R_S := (hBox2Conv _ _ _ _).isPreconnected
    have hEN : IsPreconnected (R_E ∪ R_N) := by
      refine hPE.union (BraidClosure.mkR3 (2 + r₂) 0 r₂) ?_ ?_ hPN
      · simp only [R_E, Box2, Set.mem_setOf_eq, hMk0, hMk1, hMk2]
        exact ⟨by linarith, le_rfl, trivial, by linarith, le_rfl⟩
      · simp only [R_N, Box2, Set.mem_setOf_eq, hMk0, hMk1, hMk2]
        exact ⟨by linarith, le_rfl, trivial, by linarith, le_rfl⟩
    have hENW : IsPreconnected ((R_E ∪ R_N) ∪ R_W) := by
      refine hEN.union (BraidClosure.mkR3 (2 - r₂) 0 r₂) ?_ ?_ hPW
      · right
        simp only [R_N, Box2, Set.mem_setOf_eq, hMk0, hMk1, hMk2]
        exact ⟨le_rfl, by linarith, trivial, by linarith, le_rfl⟩
      · simp only [R_W, Box2, Set.mem_setOf_eq, hMk0, hMk1, hMk2]
        exact ⟨le_rfl, by linarith, trivial, by linarith, le_rfl⟩
    have hENWS : IsPreconnected (((R_E ∪ R_N) ∪ R_W) ∪ R_S) := by
      refine hENW.union (BraidClosure.mkR3 (2 - r₂) 0 (-r₂)) ?_ ?_ hPS
      · right
        simp only [R_W, Box2, Set.mem_setOf_eq, hMk0, hMk1, hMk2]
        exact ⟨le_rfl, by linarith, trivial, le_rfl, by linarith⟩
      · simp only [R_S, Box2, Set.mem_setOf_eq, hMk0, hMk1, hMk2]
        exact ⟨le_rfl, by linarith, trivial, le_rfl, by linarith⟩
    have hEqBoxes : planarFrame 0 r₁ r₂ = (((R_E ∪ R_N) ∪ R_W) ∪ R_S) := by
      ext u
      simp only [planarFrame, R_E, R_N, R_W, R_S, Box2, Set.mem_setOf_eq, Set.mem_union]
      constructor
      · rintro ⟨hlo, hhi, hu1⟩
        have h0_abs : |u 0 - 2| ≤ r₂ := le_trans (le_max_left _ _) hhi
        have h2_abs : |u 2| ≤ r₂ := le_trans (le_max_right _ _) hhi
        rcases abs_le.mp h0_abs with ⟨hu0_lo, hu0_hi⟩
        rcases abs_le.mp h2_abs with ⟨hu2_lo, hu2_hi⟩
        rcases le_max_iff.mp hlo with h0_big | h2_big
        · rcases le_abs.mp h0_big with h0_pos | h0_neg
          · left; left; left
            exact ⟨by linarith, by linarith, hu1, hu2_lo, hu2_hi⟩
          · left; right
            exact ⟨by linarith, by linarith, hu1, hu2_lo, hu2_hi⟩
        · rcases le_abs.mp h2_big with h2_pos | h2_neg
          · left; left; right
            exact ⟨by linarith, by linarith, hu1, h2_pos, hu2_hi⟩
          · right
            exact ⟨by linarith, by linarith, hu1, hu2_lo, by linarith⟩
      · intro hu
        rcases hu with ((hE | hN) | hW) | hS
        · rcases hE with ⟨h0a, h0b, hu1, h2a, h2b⟩
          refine ⟨le_trans (by linarith [le_abs_self (u 0 - 2)]) (le_max_left _ _),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨h2a, h2b⟩), hu1⟩
        · rcases hN with ⟨h0a, h0b, hu1, h2a, h2b⟩
          refine ⟨le_trans (by linarith [le_abs_self (u 2)]) (le_max_right _ _),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, h2b⟩), hu1⟩
        · rcases hW with ⟨h0a, h0b, hu1, h2a, h2b⟩
          refine ⟨le_trans (by linarith [neg_le_abs (u 0 - 2)]) (le_max_left _ _),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨h2a, h2b⟩), hu1⟩
        · rcases hS with ⟨h0a, h0b, hu1, h2a, h2b⟩
          refine ⟨le_trans (by linarith [neg_le_abs (u 2)]) (le_max_right _ _),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨h2a, by linarith⟩), hu1⟩
    rwa [hEqBoxes]

  
  
  
  let barySet : R3 → R3 → R3 → Set R3 → Set R3 := fun p₀ p₁ p₂ Z =>
    {z : R3 | ∃ w₀ w₁ w₂ : ℝ,
      0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
      (0 < w₀ → p₀ ∈ Z) ∧ (0 < w₁ → p₁ ∈ Z) ∧ (0 < w₂ → p₂ ∈ Z) ∧
      z = w₀ • p₀ + w₁ • p₁ + w₂ • p₂}

  have hSub_bary : ∀ (p₀ p₁ p₂ : R3) (Z : Set R3),
      Z ⊆ {p₀, p₁, p₂} → convexHull ℝ Z ⊆ barySet p₀ p₁ p₂ Z := by
    intro p₀ p₁ p₂ Z hZ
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

  have hBary_sub : ∀ (p₀ p₁ p₂ : R3) (Z : Set R3),
      barySet p₀ p₁ p₂ Z ⊆ convexHull ℝ Z := by
    rintro p₀ p₁ p₂ Z _ ⟨w₀, w₁, w₂, hw0, hw1, hw2, hw_sum, hp0Z, hp1Z, hp2Z, rfl⟩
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

  have hFin2 : ∀ s : Fin 2, s = 0 ∨ s = 1 := by intro s; fin_cases s <;> decide
  have hFin4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by intro q; fin_cases q <;> decide
  have hFin8 : ∀ k : Fin 8,
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
    intro k; fin_cases k <;> decide

  have hBaseMesh : ∃ S₀ : List AnnTri3,
      S₀ ≠ [] ∧
      IsOrientedTriSurf2 S₀ ∧
      annSurfCarrier S₀ = planarFrame 0 r₁ r₂ ∧
      annBdryCarrier S₀ = planarFrameBdry 0 r₁ ∪ planarFrameBdry 0 r₂ ∧
      (∀ t ∈ S₀, 0 < det2 t) ∧
      (∀ t ∈ S₀, QuadTrap t) ∧
      (∀ v ∈ annSurfVerts S₀,
        (|v 0 - 2| = r₁ ∧ |v 2| = r₁) ∨ (|v 0 - 2| = r₂ ∧ |v 2| = r₂)) := by
    let V₈ : Fin 8 → R3 := fun i =>
      match i.val with
      | 0 => BraidClosure.mkR3 (2 + r₁) 0 (-r₁)
      | 1 => BraidClosure.mkR3 (2 + r₁) 0 r₁
      | 2 => BraidClosure.mkR3 (2 - r₁) 0 r₁
      | 3 => BraidClosure.mkR3 (2 - r₁) 0 (-r₁)
      | 4 => BraidClosure.mkR3 (2 + r₂) 0 (-r₂)
      | 5 => BraidClosure.mkR3 (2 + r₂) 0 r₂
      | 6 => BraidClosure.mkR3 (2 - r₂) 0 r₂
      | _ => BraidClosure.mkR3 (2 - r₂) 0 (-r₂)

    have hV0 : V₈ 0 = BraidClosure.mkR3 (2 + r₁) 0 (-r₁) := rfl
    have hV1 : V₈ 1 = BraidClosure.mkR3 (2 + r₁) 0 r₁ := rfl
    have hV2 : V₈ 2 = BraidClosure.mkR3 (2 - r₁) 0 r₁ := rfl
    have hV3 : V₈ 3 = BraidClosure.mkR3 (2 - r₁) 0 (-r₁) := rfl
    have hV4 : V₈ 4 = BraidClosure.mkR3 (2 + r₂) 0 (-r₂) := rfl
    have hV5 : V₈ 5 = BraidClosure.mkR3 (2 + r₂) 0 r₂ := rfl
    have hV6 : V₈ 6 = BraidClosure.mkR3 (2 - r₂) 0 r₂ := rfl
    have hV7 : V₈ 7 = BraidClosure.mkR3 (2 - r₂) 0 (-r₂) := rfl

    let mapT8 : Fin 8 × Fin 8 × Fin 8 → AnnTri3 := fun t => (V₈ t.1, V₈ t.2.1, V₈ t.2.2)
    let mapE8 : Fin 8 × Fin 8 → R3 × R3 := fun e => (V₈ e.1, V₈ e.2)
    let S₀_idx : List (Fin 8 × Fin 8 × Fin 8) :=
      [(0, 4, 5), (0, 5, 1), (1, 5, 6), (1, 6, 2),
       (2, 6, 7), (2, 7, 3), (3, 7, 4), (3, 4, 0)]
    let S₀ : List AnnTri3 := S₀_idx.map mapT8

    have hComb_S₀ :
        S₀ ≠ [] ∧ S₀.Nodup ∧ (annDirEdges S₀).Nodup ∧
        annBdryEdges S₀ =
          ([(4, 5), (1, 0), (5, 6), (2, 1), (6, 7), (3, 2), (7, 4), (0, 3)] :
            List (Fin 8 × Fin 8)).map mapE8 ∧
        (∀ v ∈ annSurfVerts S₀,
          (|v 0 - 2| = r₁ ∧ |v 2| = r₁) ∨ (|v 0 - 2| = r₂ ∧ |v 2| = r₂)) ∧
        (∀ v ∈ annSurfVerts S₀, IsValidVertexFan (annLinkArrows S₀ v) v) := by
      let vCode : R3 → ℕ := fun u =>
        (if (r₁ + r₂) / 2 ≤ |u 0 - 2| then 4 else 0) +
          (if u 0 < 2 then (if 0 ≤ u 2 then 2 else 3) else (if 0 ≤ u 2 then 1 else 0))

      have hvCode : ∀ i : Fin 8, vCode (V₈ i) = i.val := by
        have hab1 : |r₁| = r₁ := abs_of_pos hr₁
        have hab1n : |-r₁| = r₁ := by rw [abs_neg]; exact hab1
        have hab2 : |r₂| = r₂ := abs_of_pos hr₂_pos
        have hab2n : |-r₂| = r₂ := by rw [abs_neg]; exact hab2
        intro i
        fin_cases i <;>
          dsimp [vCode, V₈] <;>
          simp only [hMk0, hMk2,
            show 2 + r₁ - 2 = r₁ by ring,
            show 2 - r₁ - 2 = -r₁ by ring,
            show 2 + r₂ - 2 = r₂ by ring,
            show 2 - r₂ - 2 = -r₂ by ring,
            hab1, hab1n, hab2, hab2n] <;>
          split_ifs <;> linarith

      have hInj_V8 : Function.Injective V₈ := by
        intro i j hij
        apply Fin.ext
        rw [← hvCode i, ← hvCode j, hij]

      have hInj_mapT8 : Function.Injective mapT8 := by
        intro a b hab
        have h1 := hInj_V8 (Prod.mk.inj hab).1
        have h2 := hInj_V8 (Prod.mk.inj (Prod.mk.inj hab).2).1
        have h3 := hInj_V8 (Prod.mk.inj (Prod.mk.inj hab).2).2
        exact Prod.ext h1 (Prod.ext h2 h3)

      have hInj_mapE8 : Function.Injective mapE8 := by
        intro a b hab
        exact Prod.ext (hInj_V8 (Prod.mk.inj hab).1) (hInj_V8 (Prod.mk.inj hab).2)

      have hS₀_ne : S₀ ≠ [] := by simp [S₀, S₀_idx]

      have hS₀_nd : S₀.Nodup := by
        have hnd : S₀_idx.Nodup := by decide
        exact hnd.map hInj_mapT8

      let dirEdgesIdx : List (Fin 8 × Fin 8) :=
        S₀_idx.flatMap fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]

      have hDirEdges_S₀ : annDirEdges S₀ = dirEdgesIdx.map mapE8 := by
        unfold annDirEdges
        simp [S₀, dirEdgesIdx, mapT8, mapE8, List.flatMap_map, List.map_flatMap]

      have hDirEdges_S₀_nd : (annDirEdges S₀).Nodup := by
        rw [hDirEdges_S₀]
        have hnd : dirEdgesIdx.Nodup := by decide
        exact hnd.map hInj_mapE8

      let bdryEdgesIdx : List (Fin 8 × Fin 8) :=
        dirEdgesIdx.filter fun e => decide ((e.2, e.1) ∉ dirEdgesIdx)

      have hBdryEdges_S₀ : annBdryEdges S₀ =
          ([(4, 5), (1, 0), (5, 6), (2, 1), (6, 7), (3, 2), (7, 4), (0, 3)] :
            List (Fin 8 × Fin 8)).map mapE8 := by
        have hEq_filter : annBdryEdges S₀ = bdryEdgesIdx.map mapE8 := by
          unfold annBdryEdges
          rw [hDirEdges_S₀, List.filter_map]
          refine congr_arg (List.map mapE8) (List.filter_congr fun e _ => ?_)
          dsimp only [Function.comp]
          have hiff : (mapE8 (e.2, e.1) ∉ dirEdgesIdx.map mapE8) ↔ ((e.2, e.1) ∉ dirEdgesIdx) :=
            not_iff_not.mpr (List.mem_map_of_injective hInj_mapE8)
          by_cases hm : (e.2, e.1) ∉ dirEdgesIdx
          · rw [show ((mapE8 e).2, (mapE8 e).1) = mapE8 (e.2, e.1) from rfl,
                @decide_eq_true _ (Classical.propDecidable _) (hiff.mpr hm), decide_eq_true hm]
          · rw [show ((mapE8 e).2, (mapE8 e).1) = mapE8 (e.2, e.1) from rfl,
                @decide_eq_false _ (Classical.propDecidable _) (mt hiff.mp hm), decide_eq_false hm]
        have hbdry_eval : bdryEdgesIdx =
            [(4, 5), (1, 0), (5, 6), (2, 1), (6, 7), (3, 2), (7, 4), (0, 3)] := by decide
        rw [hEq_filter, hbdry_eval]

      have hVerts_S₀_mem : ∀ v ∈ annSurfVerts S₀, ∃ k : Fin 8, v = V₈ k := by
        intro v hv
        unfold annSurfVerts at hv
        simp only [S₀, mapT8, List.mem_dedup, List.mem_flatMap, List.mem_map,
          List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with ⟨_, ⟨t, _, rfl⟩, rfl | rfl | rfl⟩
        · exact ⟨t.1, rfl⟩
        · exact ⟨t.2.1, rfl⟩
        · exact ⟨t.2.2, rfl⟩

      have hVerts_S₀_corners : ∀ v ∈ annSurfVerts S₀,
          (|v 0 - 2| = r₁ ∧ |v 2| = r₁) ∨ (|v 0 - 2| = r₂ ∧ |v 2| = r₂) := by
        intro v hv
        rcases hVerts_S₀_mem v hv with ⟨k, rfl⟩
        have hab1 : |r₁| = r₁ := abs_of_pos hr₁
        have hab1n : |-r₁| = r₁ := by rw [abs_neg]; exact hab1
        have hab2 : |r₂| = r₂ := abs_of_pos hr₂_pos
        have hab2n : |-r₂| = r₂ := by rw [abs_neg]; exact hab2
        rcases hFin8 k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hV0, hMk0, hMk2, show 2 + r₁ - 2 = r₁ by ring]; exact Or.inl ⟨hab1, hab1n⟩
        · rw [hV1, hMk0, hMk2, show 2 + r₁ - 2 = r₁ by ring]; exact Or.inl ⟨hab1, hab1⟩
        · rw [hV2, hMk0, hMk2, show 2 - r₁ - 2 = -r₁ by ring]; exact Or.inl ⟨hab1n, hab1⟩
        · rw [hV3, hMk0, hMk2, show 2 - r₁ - 2 = -r₁ by ring]; exact Or.inl ⟨hab1n, hab1n⟩
        · rw [hV4, hMk0, hMk2, show 2 + r₂ - 2 = r₂ by ring]; exact Or.inr ⟨hab2, hab2n⟩
        · rw [hV5, hMk0, hMk2, show 2 + r₂ - 2 = r₂ by ring]; exact Or.inr ⟨hab2, hab2⟩
        · rw [hV6, hMk0, hMk2, show 2 - r₂ - 2 = -r₂ by ring]; exact Or.inr ⟨hab2n, hab2⟩
        · rw [hV7, hMk0, hMk2, show 2 - r₂ - 2 = -r₂ by ring]; exact Or.inr ⟨hab2n, hab2n⟩

      let linkArrowsIdx : Fin 8 → List (Fin 8 × Fin 8) := fun k =>
        S₀_idx.filterMap fun t =>
          if k = t.1 then some (t.2.1, t.2.2)
          else if k = t.2.1 then some (t.2.2, t.1)
          else if k = t.2.2 then some (t.1, t.2.1)
          else none

      have hLinkArrows_S₀ : ∀ k : Fin 8,
          annLinkArrows S₀ (V₈ k) = (linkArrowsIdx k).map mapE8 := by
        intro k
        unfold annLinkArrows
        simp only [S₀, linkArrowsIdx, List.filterMap_map, List.map_filterMap]
        refine List.filterMap_congr fun t _ => ?_
        dsimp only [Function.comp, mapT8, mapE8]
        have hd_eq : ∀ (P Q : Prop) [Decidable Q], (P ↔ Q) →
            @decide P (Classical.propDecidable _) = decide Q := by
          intro P Q _ hPQ
          by_cases hQ : Q
          · rw [@decide_eq_true _ (Classical.propDecidable _) (hPQ.mpr hQ), decide_eq_true hQ]
          · rw [@decide_eq_false _ (Classical.propDecidable _) (mt hPQ.mp hQ), decide_eq_false hQ]
        have h1 : (V₈ k = V₈ t.1) ↔ (k = t.1) := ⟨fun h => hInj_V8 h, congr_arg V₈⟩
        have h2 : (V₈ k = V₈ t.2.1) ↔ (k = t.2.1) := ⟨fun h => hInj_V8 h, congr_arg V₈⟩
        have h3 : (V₈ k = V₈ t.2.2) ↔ (k = t.2.2) := ⟨fun h => hInj_V8 h, congr_arg V₈⟩
        rw [hd_eq _ _ h1, hd_eq _ _ h2, hd_eq _ _ h3]
        by_cases hk1 : k = t.1
        · simp only [hk1, decide_true, ↓reduceIte, Option.map_some]
        · simp only [hk1, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hk2 : k = t.2.1
          · simp only [hk2, decide_true, ↓reduceIte, Option.map_some]
          · simp only [hk2, decide_false, Bool.false_eq_true, ↓reduceIte]
            by_cases hk3 : k = t.2.2
            · simp only [hk3, decide_true, ↓reduceIte, Option.map_some]
            · simp only [hk3, decide_false, Bool.false_eq_true, ↓reduceIte, Option.map_none]

      have hFans_S₀ : ∀ v ∈ annSurfVerts S₀, IsValidVertexFan (annLinkArrows S₀ v) v := by
        have hOpen4 : ∀ (k f₀ f₁ f₂ f₃ : Fin 8),
            ([f₀, f₁, f₂, f₃] : List (Fin 8)).Nodup →
            k ∉ ([f₀, f₁, f₂, f₃] : List (Fin 8)) →
            (linkArrowsIdx k).Perm [(f₀, f₁), (f₁, f₂), (f₂, f₃)] →
            IsValidVertexFan (annLinkArrows S₀ (V₈ k)) (V₈ k) := by
          intro k f₀ f₁ f₂ f₃ hnd hnot hperm
          let us : List R3 := ([f₀, f₁, f₂, f₃] : List (Fin 8)).map V₈
          refine ⟨us, hnd.map hInj_V8, ?_, Or.inr ⟨by simp [us], ?_⟩⟩
          · intro hmem
            exact hnot ((List.mem_map_of_injective hInj_V8).mp hmem)
          · rw [hLinkArrows_S₀ k]
            exact hperm.map mapE8
        intro v hv
        rcases hVerts_S₀_mem v hv with ⟨k, rfl⟩
        fin_cases k
        · exact hOpen4 0 3 4 5 1 (by decide) (by decide) (by decide)
        · exact hOpen4 1 0 5 6 2 (by decide) (by decide) (by decide)
        · exact hOpen4 2 1 6 7 3 (by decide) (by decide) (by decide)
        · exact hOpen4 3 2 7 4 0 (by decide) (by decide) (by decide)
        · exact hOpen4 4 5 0 3 7 (by decide) (by decide) (by decide)
        · exact hOpen4 5 6 1 0 4 (by decide) (by decide) (by decide)
        · exact hOpen4 6 7 2 1 5 (by decide) (by decide) (by decide)
        · exact hOpen4 7 4 3 2 6 (by decide) (by decide) (by decide)

      exact ⟨hS₀_ne, hS₀_nd, hDirEdges_S₀_nd, hBdryEdges_S₀, hVerts_S₀_corners, hFans_S₀⟩

    obtain ⟨hS₀_ne, hS₀_nd, hDirEdges_S₀_nd, hBdryEdges_S₀, hVerts_S₀_corners, hFans_S₀⟩ := hComb_S₀

    
    
    
    let ρ_lin : R3 →ₗ[ℝ] R3 := {
      toFun := fun u => BraidClosure.mkR3 (-u 2) (u 1) (u 0)
      map_add' := fun x y => by
        refine hExtR3 _ _ ?_ ?_ ?_ <;> simp [BraidClosure.mkR3] <;> ring
      map_smul' := fun r x => by
        refine hExtR3 _ _ ?_ ?_ ?_ <;> simp [BraidClosure.mkR3] <;> ring
    }
    let ρ : R3 →ᵃ[ℝ] R3 := ρ_lin.toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 2 0 (-2))

    have hρ_apply : ∀ u : R3, ρ u = BraidClosure.mkR3 (2 - u 2) (u 1) (u 0 - 2) := by
      intro u
      refine hExtR3 _ _ ?_ ?_ ?_ <;> simp [ρ, ρ_lin, BraidClosure.mkR3] <;> ring

    have hρ0 : ∀ u : R3, (ρ u) 0 = 2 - u 2 := fun u => by rw [hρ_apply, hMk0]
    have hρ1 : ∀ u : R3, (ρ u) 1 = u 1 := fun u => by rw [hρ_apply, hMk1]
    have hρ2 : ∀ u : R3, (ρ u) 2 = u 0 - 2 := fun u => by rw [hρ_apply, hMk2]

    have hρ4 : ∀ u : R3, ρ (ρ (ρ (ρ u))) = u := by
      intro u
      refine hExtR3 _ _ ?_ ?_ ?_
      · simp only [hρ0, hρ2]; ring
      · simp only [hρ1]
      · simp only [hρ0, hρ2]; ring

    have hInj_ρ : Function.Injective ρ := by
      intro x y hxy
      calc x = ρ (ρ (ρ (ρ x))) := (hρ4 x).symm
        _ = ρ (ρ (ρ (ρ y))) := by rw [hxy]
        _ = y := hρ4 y

    let rotTri : AnnTri3 → AnnTri3 := fun t => (ρ t.1, ρ t.2.1, ρ t.2.2)

    have hRotTri4 : ∀ t : AnnTri3, rotTri (rotTri (rotTri (rotTri t))) = t := by
      rintro ⟨a, b, c⟩
      exact Prod.ext (hρ4 a) (Prod.ext (hρ4 b) (hρ4 c))

    have hAnnTriSet_rot : ∀ t : AnnTri3, annTriSet (rotTri t) = ρ '' annTriSet t := by
      rintro ⟨a, b, c⟩
      unfold annTriSet
      dsimp only [rotTri]
      rw [AffineMap.image_convexHull, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]

    have hDet2_rot : ∀ t : AnnTri3, det2 (rotTri t) = det2 t := by
      rintro ⟨a, b, c⟩
      dsimp only [det2, rotTri]
      simp only [hρ0, hρ2]
      ring

    have hρ_V0 : ρ (V₈ 0) = V₈ 1 := by
      rw [hV0, hV1, hρ_apply]; exact hExtR3 _ _ (by simp [hMk0, hMk2]) (by simp [hMk1]) (by simp [hMk0, hMk2])
    have hρ_V1 : ρ (V₈ 1) = V₈ 2 := by
      rw [hV1, hV2, hρ_apply]; exact hExtR3 _ _ (by simp [hMk0, hMk2]) (by simp [hMk1]) (by simp [hMk0, hMk2])
    have hρ_V2 : ρ (V₈ 2) = V₈ 3 := by
      rw [hV2, hV3, hρ_apply]; exact hExtR3 _ _ (by simp [hMk0, hMk2]) (by simp [hMk1]) (by simp [hMk0, hMk2])
    have hρ_V3 : ρ (V₈ 3) = V₈ 0 := by
      rw [hV3, hV0, hρ_apply]; exact hExtR3 _ _ (by simp [hMk0, hMk2]) (by simp [hMk1]) (by simp [hMk0, hMk2])
    have hρ_V4 : ρ (V₈ 4) = V₈ 5 := by
      rw [hV4, hV5, hρ_apply]; exact hExtR3 _ _ (by simp [hMk0, hMk2]) (by simp [hMk1]) (by simp [hMk0, hMk2])
    have hρ_V5 : ρ (V₈ 5) = V₈ 6 := by
      rw [hV5, hV6, hρ_apply]; exact hExtR3 _ _ (by simp [hMk0, hMk2]) (by simp [hMk1]) (by simp [hMk0, hMk2])
    have hρ_V6 : ρ (V₈ 6) = V₈ 7 := by
      rw [hV6, hV7, hρ_apply]; exact hExtR3 _ _ (by simp [hMk0, hMk2]) (by simp [hMk1]) (by simp [hMk0, hMk2])
    have hρ_V7 : ρ (V₈ 7) = V₈ 4 := by
      rw [hV7, hV4, hρ_apply]; exact hExtR3 _ _ (by simp [hMk0, hMk2]) (by simp [hMk1]) (by simp [hMk0, hMk2])

    let T₀ : AnnTri3 := (V₈ 0, V₈ 4, V₈ 5)
    let T₁ : AnnTri3 := (V₈ 0, V₈ 5, V₈ 1)
    let T_base : Fin 2 → AnnTri3 := fun s => if s.val = 0 then T₀ else T₁
    let U_tri : Fin 4 → Fin 2 → AnnTri3 := fun q s =>
      match q.val with
      | 0 => T_base s
      | 1 => rotTri (T_base s)
      | 2 => rotTri (rotTri (T_base s))
      | _ => rotTri (rotTri (rotTri (T_base s)))

    have hTb0 : T_base 0 = T₀ := rfl
    have hTb1 : T_base 1 = T₁ := rfl
    have hU0 : ∀ s : Fin 2, U_tri 0 s = T_base s := fun _ => rfl
    have hU1 : ∀ s : Fin 2, U_tri 1 s = rotTri (T_base s) := fun _ => rfl
    have hU2 : ∀ s : Fin 2, U_tri 2 s = rotTri (rotTri (T_base s)) := fun _ => rfl
    have hU3 : ∀ s : Fin 2, U_tri 3 s = rotTri (rotTri (rotTri (T_base s))) := fun _ => rfl

    have hS₀_list : S₀ =
        [U_tri 0 0, U_tri 0 1, U_tri 1 0, U_tri 1 1,
         U_tri 2 0, U_tri 2 1, U_tri 3 0, U_tri 3 1] := by
      dsimp only [S₀, S₀_idx, List.map, mapT8]
      rw [hU0, hU0, hU1, hU1, hU2, hU2, hU3, hU3, hTb0, hTb1]
      dsimp only [T₀, T₁, rotTri]
      rw [hρ_V0, hρ_V1, hρ_V2, hρ_V3, hρ_V4, hρ_V5, hρ_V6, hρ_V7]

    have hMem_S₀_iff : ∀ t : AnnTri3, t ∈ S₀ ↔ ∃ (q : Fin 4) (s : Fin 2), t = U_tri q s := by
      intro t
      rw [hS₀_list]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨0, 0, rfl⟩
        · exact ⟨0, 1, rfl⟩
        · exact ⟨1, 0, rfl⟩
        · exact ⟨1, 1, rfl⟩
        · exact ⟨2, 0, rfl⟩
        · exact ⟨2, 1, rfl⟩
        · exact ⟨3, 0, rfl⟩
        · exact ⟨3, 1, rfl⟩
      · rintro ⟨q, s, rfl⟩
        fin_cases q <;> fin_cases s <;> simp

    have hDet_Tbase : ∀ s : Fin 2, 0 < det2 (T_base s) := by
      intro s
      rcases hFin2 s with rfl | rfl
      · rw [hTb0]
        dsimp only [T₀, det2]
        rw [hV0, hV4, hV5]
        simp only [hMk0, hMk2]
        have heq : ((2 + r₂) - (2 + r₁)) * (r₂ - -r₁) - (-r₂ - -r₁) * ((2 + r₂) - (2 + r₁)) =
            2 * r₂ * (r₂ - r₁) := by ring
        rw [heq]; positivity
      · rw [hTb1]
        dsimp only [T₁, det2]
        rw [hV0, hV5, hV1]
        simp only [hMk0, hMk2]
        have heq : ((2 + r₂) - (2 + r₁)) * (r₁ - -r₁) - (r₂ - -r₁) * ((2 + r₁) - (2 + r₁)) =
            2 * r₁ * (r₂ - r₁) := by ring
        rw [heq]; positivity

    have hDet_S₀ : ∀ t ∈ S₀, 0 < det2 t := by
      intro t ht
      rcases (hMem_S₀_iff t).mp ht with ⟨q, s, rfl⟩
      rcases hFin4 q with rfl | rfl | rfl | rfl
      · rw [hU0]; exact hDet_Tbase s
      · rw [hU1, hDet2_rot]; exact hDet_Tbase s
      · rw [hU2, hDet2_rot, hDet2_rot]; exact hDet_Tbase s
      · rw [hU3, hDet2_rot, hDet2_rot, hDet2_rot]; exact hDet_Tbase s

    have hNonCollin_of_det : ∀ t : AnnTri3, 0 < det2 t → ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := by
      intro t hdet hcol
      rw [collinear_iff_of_mem (Set.mem_insert t.1 _)] at hcol
      rcases hcol with ⟨v, hv⟩
      obtain ⟨c₁, hc₁⟩ := hv t.2.1 (by simp)
      obtain ⟨c₂, hc₂⟩ := hv t.2.2 (by simp)
      have h10 : t.2.1 0 - t.1 0 = c₁ * v 0 := by
        have h : t.2.1 0 = (c₁ • v) 0 + t.1 0 := congr_arg (fun z : R3 => z 0) hc₁
        rw [PiLp.smul_apply, smul_eq_mul] at h; linarith
      have h12 : t.2.1 2 - t.1 2 = c₁ * v 2 := by
        have h : t.2.1 2 = (c₁ • v) 2 + t.1 2 := congr_arg (fun z : R3 => z 2) hc₁
        rw [PiLp.smul_apply, smul_eq_mul] at h; linarith
      have h20 : t.2.2 0 - t.1 0 = c₂ * v 0 := by
        have h : t.2.2 0 = (c₂ • v) 0 + t.1 0 := congr_arg (fun z : R3 => z 0) hc₂
        rw [PiLp.smul_apply, smul_eq_mul] at h; linarith
      have h22 : t.2.2 2 - t.1 2 = c₂ * v 2 := by
        have h : t.2.2 2 = (c₂ • v) 2 + t.1 2 := congr_arg (fun z : R3 => z 2) hc₂
        rw [PiLp.smul_apply, smul_eq_mul] at h; linarith
      have hz : det2 t = 0 := by
        dsimp only [det2]
        rw [h10, h12, h20, h22]
        ring
      linarith

    have hConv_QE : Convex ℝ Q_E := by
      intro x ⟨hx1, hxlo, hxhi, hxabs⟩ y ⟨hy1, hylo, hyhi, hyabs⟩ a b ha hb hab
      simp only [Q_E, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hsub : a * x 0 + b * y 0 - 2 = a * (x 0 - 2) + b * (y 0 - 2) := by
        calc a * x 0 + b * y 0 - 2 = a * x 0 + b * y 0 - (a + b) * 2 := by rw [hab, one_mul]
          _ = a * (x 0 - 2) + b * (y 0 - 2) := by ring
      refine ⟨by rw [hx1, hy1]; ring, ?_, ?_, ?_⟩
      · rw [hsub]
        calc r₁ = (a + b) * r₁ := by rw [hab, one_mul]
          _ = a * r₁ + b * r₁ := by ring
          _ ≤ a * (x 0 - 2) + b * (y 0 - 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hxlo ha) (mul_le_mul_of_nonneg_left hylo hb)
      · rw [hsub]
        calc a * (x 0 - 2) + b * (y 0 - 2)
            ≤ a * r₂ + b * r₂ :=
              add_le_add (mul_le_mul_of_nonneg_left hxhi ha) (mul_le_mul_of_nonneg_left hyhi hb)
          _ = (a + b) * r₂ := by ring
          _ = r₂ := by rw [hab, one_mul]
      · rw [hsub]
        calc |a * x 2 + b * y 2|
            ≤ |a * x 2| + |b * y 2| := abs_add_le _ _
          _ = a * |x 2| + b * |y 2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * (x 0 - 2) + b * (y 0 - 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hxabs ha) (mul_le_mul_of_nonneg_left hyabs hb)

    have hρ_EN : ∀ y ∈ Q_E, ρ y ∈ Q_N := by
      rintro y ⟨hy1, hylo, hyhi, hyabs⟩
      simp only [Q_N, Set.mem_setOf_eq, hρ0, hρ1, hρ2]
      exact ⟨hy1, hylo, hyhi, by rw [show 2 - y 2 - 2 = -y 2 by ring, abs_neg]; exact hyabs⟩

    have hρ_NW : ∀ y ∈ Q_N, ρ y ∈ Q_W := by
      rintro y ⟨hy1, hylo, hyhi, hyabs⟩
      simp only [Q_W, Set.mem_setOf_eq, hρ0, hρ1, hρ2]
      exact ⟨hy1, by linarith, by linarith, by rw [show 2 - (2 - y 2) = y 2 by ring]; exact hyabs⟩

    have hρ_WS : ∀ y ∈ Q_W, ρ y ∈ Q_S := by
      rintro y ⟨hy1, hylo, hyhi, hyabs⟩
      simp only [Q_S, Set.mem_setOf_eq, hρ0, hρ1, hρ2]
      exact ⟨hy1, by linarith, by linarith,
        by rw [show 2 - y 2 - 2 = -y 2 by ring, abs_neg, show -(y 0 - 2) = 2 - y 0 by ring]; exact hyabs⟩

    have hρ_SE : ∀ y ∈ Q_S, ρ y ∈ Q_E := by
      rintro y ⟨hy1, hylo, hyhi, hyabs⟩
      simp only [Q_E, Set.mem_setOf_eq, hρ0, hρ1, hρ2]
      exact ⟨hy1, by linarith, by linarith,
        by rw [show 2 - y 2 - 2 = -y 2 by ring]; exact hyabs⟩

    have hTbase_QE : ∀ s : Fin 2, annTriSet (T_base s) ⊆ Q_E := by
      have hab1 : |r₁| = r₁ := abs_of_pos hr₁
      have hab1n : |-r₁| = r₁ := by rw [abs_neg]; exact hab1
      have hab2 : |r₂| = r₂ := abs_of_pos hr₂_pos
      have hab2n : |-r₂| = r₂ := by rw [abs_neg]; exact hab2
      have hv0_E : V₈ 0 ∈ Q_E := by
        rw [hV0]
        simp only [Q_E, Set.mem_setOf_eq, hMk0, hMk1, hMk2, show 2 + r₁ - 2 = r₁ by ring, hab1n]
        exact ⟨trivial, le_rfl, le_of_lt hr₁₂, le_rfl⟩
      have hv1_E : V₈ 1 ∈ Q_E := by
        rw [hV1]
        simp only [Q_E, Set.mem_setOf_eq, hMk0, hMk1, hMk2, show 2 + r₁ - 2 = r₁ by ring, hab1]
        exact ⟨trivial, le_rfl, le_of_lt hr₁₂, le_rfl⟩
      have hv4_E : V₈ 4 ∈ Q_E := by
        rw [hV4]
        simp only [Q_E, Set.mem_setOf_eq, hMk0, hMk1, hMk2, show 2 + r₂ - 2 = r₂ by ring, hab2n]
        exact ⟨trivial, le_of_lt hr₁₂, le_rfl, le_rfl⟩
      have hv5_E : V₈ 5 ∈ Q_E := by
        rw [hV5]
        simp only [Q_E, Set.mem_setOf_eq, hMk0, hMk1, hMk2, show 2 + r₂ - 2 = r₂ by ring, hab2]
        exact ⟨trivial, le_of_lt hr₁₂, le_rfl, le_rfl⟩
      intro s
      rcases hFin2 s with rfl | rfl
      · rw [hTb0]
        refine convexHull_min ?_ hConv_QE
        rintro y (rfl | rfl | rfl)
        · exact hv0_E
        · exact hv4_E
        · exact hv5_E
      · rw [hTb1]
        refine convexHull_min ?_ hConv_QE
        rintro y (rfl | rfl | rfl)
        · exact hv0_E
        · exact hv5_E
        · exact hv1_E

    have hQuad_S₀ : ∀ t ∈ S₀, QuadTrap t := by
      intro t ht
      rcases (hMem_S₀_iff t).mp ht with ⟨q, s, rfl⟩
      rcases hFin4 q with rfl | rfl | rfl | rfl
      · rw [hU0]; exact Or.inl (fun y hy => hTbase_QE s hy)
      · right; left
        intro y hy
        rw [hU1, hAnnTriSet_rot] at hy
        rcases hy with ⟨u, hu, rfl⟩
        exact hρ_EN u (hTbase_QE s hu)
      · right; right; left
        intro y hy
        rw [hU2, hAnnTriSet_rot, hAnnTriSet_rot] at hy
        rcases hy with ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact hρ_NW _ (hρ_EN u (hTbase_QE s hu))
      · right; right; right
        intro y hy
        rw [hU3, hAnnTriSet_rot, hAnnTriSet_rot, hAnnTriSet_rot] at hy
        rcases hy with ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
        exact hρ_WS _ (hρ_NW _ (hρ_EN u (hTbase_QE s hu)))

    
    let PropInter : AnnTri3 → AnnTri3 → Prop := fun t₁ t₂ =>
      annTriSet t₁ ∩ annTriSet t₂ ⊆
        convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2})

    have hDiag_Inter : ∀ t : AnnTri3, PropInter t t := by
      intro t y ⟨hy, _⟩
      rw [Set.inter_self]
      exact hy

    have hSymm_Inter : ∀ t₁ t₂ : AnnTri3, PropInter t₁ t₂ → PropInter t₂ t₁ := by
      intro t₁ t₂ h y ⟨hy2, hy1⟩
      rw [Set.inter_comm ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)]
      exact h ⟨hy1, hy2⟩

    have hRot_Inter : ∀ t₁ t₂ : AnnTri3, PropInter t₁ t₂ → PropInter (rotTri t₁) (rotTri t₂) := by
      intro t₁ t₂ h
      dsimp only [PropInter]
      rw [hAnnTriSet_rot, hAnnTriSet_rot, ← Set.image_inter hInj_ρ]
      rintro _ ⟨u, hu, rfl⟩
      have hu_c := h hu
      have himg : ρ '' convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) =
          convexHull ℝ (({(rotTri t₁).1, (rotTri t₁).2.1, (rotTri t₁).2.2} : Set R3) ∩
            {(rotTri t₂).1, (rotTri t₂).2.1, (rotTri t₂).2.2}) := by
        rw [AffineMap.image_convexHull, Set.image_inter hInj_ρ]
        dsimp only [rotTri]
        simp only [Set.image_insert_eq, Set.image_singleton]
      rw [← himg]
      exact ⟨u, hu_c, rfl⟩

    have hSep : ∀ (t₁ t₂ : AnnTri3) (c₀ c₂ c : ℝ),
        (∀ v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3),
          c₀ * v 0 + c₂ * v 2 ≤ c ∧
          (c₀ * v 0 + c₂ * v 2 = c → v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3))) →
        (∀ w ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3), c ≤ c₀ * w 0 + c₂ * w 2) →
        PropInter t₁ t₂ := by
      intro t₁ t₂ c₀ c₂ c h1 h2 y ⟨hy1, hy2⟩
      let φ : R3 → ℝ := fun u => c₀ * u 0 + c₂ * u 2
      have hφ_comb : ∀ (a₀ a₁ a₂ : ℝ) (p₀ p₁ p₂ : R3),
          φ (a₀ • p₀ + a₁ • p₁ + a₂ • p₂) = a₀ * φ p₀ + a₁ * φ p₁ + a₂ * φ p₂ := by
        intro a₀ a₁ a₂ p₀ p₁ p₂
        simp only [φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      obtain ⟨a₀, a₁, a₂, ha0, ha1, ha2, ha_sum, _, _, _, hya⟩ :=
        hSub_bary t₁.1 t₁.2.1 t₁.2.2 {t₁.1, t₁.2.1, t₁.2.2} Set.Subset.rfl hy1
      obtain ⟨b₀, b₁, b₂, hb0, hb1, hb2, hb_sum, _, _, _, hyb⟩ :=
        hSub_bary t₂.1 t₂.2.1 t₂.2.2 {t₂.1, t₂.2.1, t₂.2.2} Set.Subset.rfl hy2
      have h1_0 := h1 t₁.1 (by simp)
      have h1_1 := h1 t₁.2.1 (by simp)
      have h1_2 := h1 t₁.2.2 (by simp)
      have h2_0 := h2 t₂.1 (by simp)
      have h2_1 := h2 t₂.2.1 (by simp)
      have h2_2 := h2 t₂.2.2 (by simp)
      have hφy_a : φ y = a₀ * φ t₁.1 + a₁ * φ t₁.2.1 + a₂ * φ t₁.2.2 := by
        rw [hya, hφ_comb]
      have hφy_b : φ y = b₀ * φ t₂.1 + b₁ * φ t₂.2.1 + b₂ * φ t₂.2.2 := by
        rw [hyb, hφ_comb]
      have hφy_ge : c ≤ φ y := by
        rw [hφy_b]
        calc c = (b₀ + b₁ + b₂) * c := by rw [hb_sum, one_mul]
          _ = b₀ * c + b₁ * c + b₂ * c := by ring
          _ ≤ b₀ * φ t₂.1 + b₁ * φ t₂.2.1 + b₂ * φ t₂.2.2 :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left h2_0 hb0)
              (mul_le_mul_of_nonneg_left h2_1 hb1))
              (mul_le_mul_of_nonneg_left h2_2 hb2)
      have hSum_le : a₀ * (c - φ t₁.1) + a₁ * (c - φ t₁.2.1) + a₂ * (c - φ t₁.2.2) ≤ 0 := by
        have hId : a₀ * (c - φ t₁.1) + a₁ * (c - φ t₁.2.1) + a₂ * (c - φ t₁.2.2) =
            (a₀ + a₁ + a₂) * c - φ y := by rw [hφy_a]; ring
        rw [hId, ha_sum, one_mul]
        linarith
      have hd0 : 0 ≤ c - φ t₁.1 := sub_nonneg.mpr h1_0.1
      have hd1 : 0 ≤ c - φ t₁.2.1 := sub_nonneg.mpr h1_1.1
      have hd2 : 0 ≤ c - φ t₁.2.2 := sub_nonneg.mpr h1_2.1
      refine hBary_sub t₁.1 t₁.2.1 t₁.2.2
        (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2})
        ⟨a₀, a₁, a₂, ha0, ha1, ha2, ha_sum, ?_, ?_, ?_, hya⟩
      · intro hp0
        refine ⟨by simp, h1_0.2 ?_⟩
        have hterm1 : 0 ≤ a₁ * (c - φ t₁.2.1) := mul_nonneg ha1 hd1
        have hterm2 : 0 ≤ a₂ * (c - φ t₁.2.2) := mul_nonneg ha2 hd2
        nlinarith
      · intro hp1
        refine ⟨by simp, h1_1.2 ?_⟩
        have hterm0 : 0 ≤ a₀ * (c - φ t₁.1) := mul_nonneg ha0 hd0
        have hterm2 : 0 ≤ a₂ * (c - φ t₁.2.2) := mul_nonneg ha2 hd2
        nlinarith
      · intro hp2
        refine ⟨by simp, h1_2.2 ?_⟩
        have hterm0 : 0 ≤ a₀ * (c - φ t₁.1) := mul_nonneg ha0 hd0
        have hterm1 : 0 ≤ a₁ * (c - φ t₁.2.1) := mul_nonneg ha1 hd1
        nlinarith

    have hEE : ∀ s₁ s₂ : Fin 2, PropInter (T_base s₁) (T_base s₂) := by
      have h01 : PropInter T₀ T₁ := by
        refine hSep T₀ T₁ (-(r₂ + r₁)) (r₂ - r₁) (-2 * (r₂ + r₁) - 2 * r₁ * r₂) ?_ ?_
        · rintro v (rfl | rfl | rfl) <;> dsimp only [T₀, T₁]
          · refine ⟨by rw [hV0, hMk0, hMk2]; linarith, fun _ => by simp⟩
          · refine ⟨by rw [hV4, hMk0, hMk2]; nlinarith, fun hEq => ?_⟩
            exfalso; rw [hV4, hMk0, hMk2] at hEq; nlinarith
          · refine ⟨by rw [hV5, hMk0, hMk2]; linarith, fun _ => by simp⟩
        · rintro w (rfl | rfl | rfl) <;> dsimp only [T₁]
          · rw [hV0, hMk0, hMk2]; linarith
          · rw [hV5, hMk0, hMk2]; linarith
          · rw [hV1, hMk0, hMk2]; nlinarith
      intro s₁ s₂
      rcases hFin2 s₁ with rfl | rfl <;> rcases hFin2 s₂ with rfl | rfl
      · exact hDiag_Inter _
      · rw [hTb0, hTb1]; exact h01
      · rw [hTb1, hTb0]; exact hSymm_Inter _ _ h01
      · exact hDiag_Inter _

    have hEN : ∀ s₁ s₂ : Fin 2, PropInter (T_base s₁) (rotTri (T_base s₂)) := by
      have hT2 : rotTri T₀ = (V₈ 1, V₈ 5, V₈ 6) := by
        dsimp only [rotTri, T₀]; rw [hρ_V0, hρ_V4, hρ_V5]
      have hT3 : rotTri T₁ = (V₈ 1, V₈ 6, V₈ 2) := by
        dsimp only [rotTri, T₁]; rw [hρ_V0, hρ_V5, hρ_V1]
      have h02 : PropInter T₀ (rotTri T₀) := by
        rw [hT2]
        refine hSep T₀ (V₈ 1, V₈ 5, V₈ 6) (-1) 1 (-2) ?_ ?_
        · rintro v (rfl | rfl | rfl) <;> dsimp only [T₀]
          · refine ⟨by rw [hV0, hMk0, hMk2]; linarith, fun hEq => ?_⟩
            rw [hV0, hMk0, hMk2] at hEq; linarith
          · refine ⟨by rw [hV4, hMk0, hMk2]; linarith, fun hEq => ?_⟩
            rw [hV4, hMk0, hMk2] at hEq; linarith
          · exact ⟨by rw [hV5, hMk0, hMk2]; linarith, fun _ => by simp⟩
        · rintro w (rfl | rfl | rfl) <;>
            simp only [hV1, hV5, hV6, hMk0, hMk2] <;> linarith
      have h03 : PropInter T₀ (rotTri T₁) := by
        rw [hT3]
        refine hSep T₀ (V₈ 1, V₈ 6, V₈ 2) (-2) 1 (-4 - r₁) ?_ ?_
        · rintro v (rfl | rfl | rfl) <;> dsimp only [T₀]
          · refine ⟨by rw [hV0, hMk0, hMk2]; linarith, fun hEq => ?_⟩
            rw [hV0, hMk0, hMk2] at hEq; linarith
          · refine ⟨by rw [hV4, hMk0, hMk2]; linarith, fun hEq => ?_⟩
            rw [hV4, hMk0, hMk2] at hEq; linarith
          · refine ⟨by rw [hV5, hMk0, hMk2]; linarith, fun hEq => ?_⟩
            rw [hV5, hMk0, hMk2] at hEq; linarith
        · rintro w (rfl | rfl | rfl) <;>
            simp only [hV1, hV6, hV2, hMk0, hMk2] <;> linarith
      have h12 : PropInter T₁ (rotTri T₀) := by
        rw [hT2]
        refine hSep T₁ (V₈ 1, V₈ 5, V₈ 6) (-1) 1 (-2) ?_ ?_
        · rintro v (rfl | rfl | rfl) <;> dsimp only [T₁]
          · refine ⟨by rw [hV0, hMk0, hMk2]; linarith, fun hEq => ?_⟩
            rw [hV0, hMk0, hMk2] at hEq; linarith
          · exact ⟨by rw [hV5, hMk0, hMk2]; linarith, fun _ => by simp⟩
          · exact ⟨by rw [hV1, hMk0, hMk2]; linarith, fun _ => by simp⟩
        · rintro w (rfl | rfl | rfl) <;>
            simp only [hV1, hV5, hV6, hMk0, hMk2] <;> linarith
      have h31 : PropInter (rotTri T₁) T₁ := by
        rw [hT3]
        refine hSep (V₈ 1, V₈ 6, V₈ 2) T₁ 1 (-1) 2 ?_ ?_
        · rintro v (rfl | rfl | rfl) <;> dsimp only [T₁]
          · exact ⟨by rw [hV1, hMk0, hMk2]; linarith, fun _ => by simp⟩
          · refine ⟨by rw [hV6, hMk0, hMk2]; linarith, fun hEq => ?_⟩
            rw [hV6, hMk0, hMk2] at hEq; linarith
          · refine ⟨by rw [hV2, hMk0, hMk2]; linarith, fun hEq => ?_⟩
            rw [hV2, hMk0, hMk2] at hEq; linarith
        · rintro w (rfl | rfl | rfl) <;> dsimp only [T₁] <;>
            simp only [hV0, hV5, hV1, hMk0, hMk2] <;> linarith
      intro s₁ s₂
      rcases hFin2 s₁ with rfl | rfl <;> rcases hFin2 s₂ with rfl | rfl
      · rw [hTb0]; exact h02
      · rw [hTb0, hTb1]; exact h03
      · rw [hTb1, hTb0]; exact h12
      · rw [hTb1]; exact hSymm_Inter _ _ h31

    have hEW : ∀ s₁ s₂ : Fin 2, PropInter (T_base s₁) (rotTri (rotTri (T_base s₂))) := by
      have hT4 : rotTri (rotTri T₀) = (V₈ 2, V₈ 6, V₈ 7) := by
        dsimp only [rotTri, T₀]; rw [hρ_V0, hρ_V4, hρ_V5, hρ_V1, hρ_V6]
      have hT5 : rotTri (rotTri T₁) = (V₈ 2, V₈ 7, V₈ 3) := by
        dsimp only [rotTri, T₁]; rw [hρ_V0, hρ_V5, hρ_V1, hρ_V6, hρ_V2]
      intro s₁ s₂
      refine hSep (T_base s₁) (rotTri (rotTri (T_base s₂))) (-1) 0 (-2) ?_ ?_
      · rcases hFin2 s₁ with rfl | rfl
        · rw [hTb0]; dsimp only [T₀]
          rintro v (rfl | rfl | rfl)
          · refine ⟨by rw [hV0, hMk0]; linarith, fun hEq => ?_⟩
            rw [hV0, hMk0] at hEq; linarith
          · refine ⟨by rw [hV4, hMk0]; linarith, fun hEq => ?_⟩
            rw [hV4, hMk0] at hEq; linarith
          · refine ⟨by rw [hV5, hMk0]; linarith, fun hEq => ?_⟩
            rw [hV5, hMk0] at hEq; linarith
        · rw [hTb1]; dsimp only [T₁]
          rintro v (rfl | rfl | rfl)
          · refine ⟨by rw [hV0, hMk0]; linarith, fun hEq => ?_⟩
            rw [hV0, hMk0] at hEq; linarith
          · refine ⟨by rw [hV5, hMk0]; linarith, fun hEq => ?_⟩
            rw [hV5, hMk0] at hEq; linarith
          · refine ⟨by rw [hV1, hMk0]; linarith, fun hEq => ?_⟩
            rw [hV1, hMk0] at hEq; linarith
      · rcases hFin2 s₂ with rfl | rfl
        · rw [hTb0, hT4]
          rintro w (rfl | rfl | rfl) <;>
            simp only [hV2, hV6, hV7, hMk0, hMk2] <;> linarith
        · rw [hTb1, hT5]
          rintro w (rfl | rfl | rfl) <;>
            simp only [hV2, hV7, hV3, hMk0, hMk2] <;> linarith

    have hInter_S₀ : ∀ t₁ ∈ S₀, ∀ t₂ ∈ S₀,
        annTriSet t₁ ∩ annTriSet t₂ =
          convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
      intro t₁ ht₁ t₂ ht₂
      refine Set.Subset.antisymm ?_
        (convexHull_min (fun v hv => ⟨subset_convexHull ℝ _ hv.1, subset_convexHull ℝ _ hv.2⟩)
          ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _)))
      rcases (hMem_S₀_iff t₁).mp ht₁ with ⟨q₁, s₁, rfl⟩
      rcases (hMem_S₀_iff t₂).mp ht₂ with ⟨q₂, s₂, rfl⟩
      change PropInter (U_tri q₁ s₁) (U_tri q₂ s₂)
      rcases hFin4 q₁ with rfl | rfl | rfl | rfl <;> rcases hFin4 q₂ with rfl | rfl | rfl | rfl
      · rw [hU0, hU0]; exact hEE s₁ s₂
      · rw [hU0, hU1]; exact hEN s₁ s₂
      · rw [hU0, hU2]; exact hEW s₁ s₂
      · rw [hU0, hU3]
        have h := hRot_Inter _ _ (hRot_Inter _ _ (hRot_Inter _ _ (hEN s₂ s₁)))
        rw [hRotTri4] at h
        exact hSymm_Inter _ _ h
      · rw [hU1, hU0]; exact hSymm_Inter _ _ (hEN s₂ s₁)
      · rw [hU1, hU1]; exact hRot_Inter _ _ (hEE s₁ s₂)
      · rw [hU1, hU2]; exact hRot_Inter _ _ (hEN s₁ s₂)
      · rw [hU1, hU3]; exact hRot_Inter _ _ (hEW s₁ s₂)
      · rw [hU2, hU0]; exact hSymm_Inter _ _ (hEW s₂ s₁)
      · rw [hU2, hU1]; exact hSymm_Inter _ _ (hRot_Inter _ _ (hEN s₂ s₁))
      · rw [hU2, hU2]; exact hRot_Inter _ _ (hRot_Inter _ _ (hEE s₁ s₂))
      · rw [hU2, hU3]; exact hRot_Inter _ _ (hRot_Inter _ _ (hEN s₁ s₂))
      · rw [hU3, hU0]
        have h := hRot_Inter _ _ (hRot_Inter _ _ (hRot_Inter _ _ (hEN s₁ s₂)))
        rwa [hRotTri4] at h
      · rw [hU3, hU1]; exact hSymm_Inter _ _ (hRot_Inter _ _ (hEW s₂ s₁))
      · rw [hU3, hU2]; exact hSymm_Inter _ _ (hRot_Inter _ _ (hRot_Inter _ _ (hEN s₂ s₁)))
      · rw [hU3, hU3]; exact hRot_Inter _ _ (hRot_Inter _ _ (hRot_Inter _ _ (hEE s₁ s₂)))

    have hOri_S₀ : IsOrientedTriSurf2 S₀ :=
      ⟨hS₀_nd, hDirEdges_S₀_nd, fun t ht => hNonCollin_of_det t (hDet_S₀ t ht), hInter_S₀, hFans_S₀⟩

    
    
    
    have hQE_cover : Q_E ⊆ annTriSet T₀ ∪ annTriSet T₁ := by
      rintro u ⟨hu1, hx_lo, hx_hi, hz_abs⟩
      let x : ℝ := u 0 - 2
      let z : ℝ := u 2
      have hx_pos : 0 < x := lt_of_lt_of_le hr₁ hx_lo
      rcases abs_le.mp hz_abs with ⟨hz_lo, hz_hi⟩
      by_cases hdiag : (r₂ - r₁) * z + 2 * r₁ * r₂ ≤ (r₂ + r₁) * x
      · left
        let w₀ : ℝ := (r₂ - x) / (r₂ - r₁)
        let w₅ : ℝ := (x + z) / (2 * r₂)
        let w₄ : ℝ := 1 - w₀ - w₅
        have hw0 : 0 ≤ w₀ := div_nonneg (by dsimp [x]; linarith) (le_of_lt hdiff_pos)
        have hw5 : 0 ≤ w₅ := div_nonneg (by dsimp [x, z]; linarith) (by linarith)
        have hw4_eq : w₄ = ((r₂ + r₁) * x - (r₂ - r₁) * z - 2 * r₁ * r₂) / (2 * r₂ * (r₂ - r₁)) := by
          dsimp only [w₄, w₀, w₅]
          field_simp [hr₂_ne, hdiff_ne]
          ring
        have hw4 : 0 ≤ w₄ := by
          rw [hw4_eq]
          exact div_nonneg (by linarith) (by positivity)
        refine hBary_sub T₀.1 T₀.2.1 T₀.2.2 {T₀.1, T₀.2.1, T₀.2.2}
          ⟨w₀, w₄, w₅, hw0, hw4, hw5, by dsimp [w₄]; ring,
            fun _ => by simp, fun _ => by simp, fun _ => by simp, ?_⟩
        refine hExtR3 _ _ ?_ ?_ ?_
        · dsimp only [T₀]; rw [hV0, hV4, hV5]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk0]
          dsimp only [w₄, w₀, w₅, x, z]
          field_simp [hr₂_ne, hdiff_ne]
          ring
        · dsimp only [T₀]; rw [hV0, hV4, hV5]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk1, hu1]
          ring
        · dsimp only [T₀]; rw [hV0, hV4, hV5]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk2]
          dsimp only [w₄, w₀, w₅, x, z]
          field_simp [hr₂_ne, hdiff_ne]
          ring
      · right
        let w₀ : ℝ := (x - z) / (2 * r₁)
        let w₅ : ℝ := (x - r₁) / (r₂ - r₁)
        let w₁ : ℝ := 1 - w₀ - w₅
        have hw0 : 0 ≤ w₀ := div_nonneg (by dsimp [x, z]; linarith) (by linarith)
        have hw5 : 0 ≤ w₅ := div_nonneg (by dsimp [x]; linarith) (le_of_lt hdiff_pos)
        have hw1_eq : w₁ = (2 * r₁ * r₂ + (r₂ - r₁) * z - (r₂ + r₁) * x) / (2 * r₁ * (r₂ - r₁)) := by
          dsimp only [w₁, w₀, w₅]
          field_simp [hr₁_ne, hdiff_ne]
          ring
        have hw1 : 0 ≤ w₁ := by
          rw [hw1_eq]
          exact div_nonneg (by linarith) (by positivity)
        refine hBary_sub T₁.1 T₁.2.1 T₁.2.2 {T₁.1, T₁.2.1, T₁.2.2}
          ⟨w₀, w₅, w₁, hw0, hw5, hw1, by dsimp [w₁]; ring,
            fun _ => by simp, fun _ => by simp, fun _ => by simp, ?_⟩
        refine hExtR3 _ _ ?_ ?_ ?_
        · dsimp only [T₁]; rw [hV0, hV5, hV1]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk0]
          dsimp only [w₁, w₀, w₅, x, z]
          field_simp [hr₁_ne, hdiff_ne]
          ring
        · dsimp only [T₁]; rw [hV0, hV5, hV1]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk1, hu1]
          ring
        · dsimp only [T₁]; rw [hV0, hV5, hV1]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk2]
          dsimp only [w₁, w₀, w₅, x, z]
          field_simp [hr₁_ne, hdiff_ne]
          ring

    have hCarr_S₀ : annSurfCarrier S₀ = planarFrame 0 r₁ r₂ := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro y ⟨t, ht, hy⟩
        rcases hQuad_S₀ t ht with hE | hN | hW | hS
        · obtain ⟨hy1, hlo, hhi, habs⟩ := hE y hy
          exact ⟨le_trans (le_trans hlo (le_abs_self _)) (le_max_left _ _),
            max_le (abs_le.mpr ⟨by linarith, hhi⟩) (le_trans habs hhi), hy1⟩
        · obtain ⟨hy1, hlo, hhi, habs⟩ := hN y hy
          exact ⟨le_trans (le_trans hlo (le_abs_self _)) (le_max_right _ _),
            max_le (le_trans habs hhi) (abs_le.mpr ⟨by linarith, hhi⟩), hy1⟩
        · obtain ⟨hy1, hlo, hhi, habs⟩ := hW y hy
          exact ⟨le_trans (le_trans hlo (by linarith [neg_le_abs (y 0 - 2)])) (le_max_left _ _),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (le_trans habs hhi), hy1⟩
        · obtain ⟨hy1, hlo, hhi, habs⟩ := hS y hy
          exact ⟨le_trans (le_trans hlo (by linarith [neg_le_abs (y 2)])) (le_max_right _ _),
            max_le (le_trans habs hhi) (abs_le.mpr ⟨by linarith, by linarith⟩), hy1⟩
      · rintro u ⟨hlo, hhi, hu1⟩
        have hQuadSplit : u ∈ Q_E ∨ u ∈ Q_N ∨ u ∈ Q_W ∨ u ∈ Q_S := by
          rcases max_choice (|u 0 - 2|) (|u 2|) with hm0 | hm2
          · rw [hm0] at hlo hhi
            have hz_le : |u 2| ≤ |u 0 - 2| := by rw [← hm0]; exact le_max_right _ _
            rcases le_or_gt 2 (u 0) with hx | hx
            · have hab : |u 0 - 2| = u 0 - 2 := abs_of_nonneg (by linarith)
              rw [hab] at hlo hhi hz_le
              exact Or.inl ⟨hu1, hlo, hhi, hz_le⟩
            · have hab : |u 0 - 2| = 2 - u 0 := by rw [abs_sub_comm]; exact abs_of_pos (by linarith)
              rw [hab] at hlo hhi hz_le
              exact Or.inr (Or.inr (Or.inl ⟨hu1, hlo, hhi, hz_le⟩))
          · rw [hm2] at hlo hhi
            have hx_le : |u 0 - 2| ≤ |u 2| := by rw [← hm2]; exact le_max_left _ _
            rcases le_or_gt 0 (u 2) with hz | hz
            · have hab : |u 2| = u 2 := abs_of_nonneg hz
              rw [hab] at hlo hhi hx_le
              exact Or.inr (Or.inl ⟨hu1, hlo, hhi, hx_le⟩)
            · have hab : |u 2| = -u 2 := abs_of_neg hz
              rw [hab] at hlo hhi hx_le
              exact Or.inr (Or.inr (Or.inr ⟨hu1, hlo, hhi, hx_le⟩))
        have hLiftQE : ∀ w ∈ Q_E,
            (∃ s : Fin 2, w ∈ annTriSet (U_tri 0 s)) ∧
            (∃ s : Fin 2, ρ w ∈ annTriSet (U_tri 1 s)) ∧
            (∃ s : Fin 2, ρ (ρ w) ∈ annTriSet (U_tri 2 s)) ∧
            (∃ s : Fin 2, ρ (ρ (ρ w)) ∈ annTriSet (U_tri 3 s)) := by
          intro w hw
          have h0 : ∃ s : Fin 2, w ∈ annTriSet (T_base s) := by
            rcases hQE_cover hw with hT0 | hT1
            · exact ⟨0, by rwa [hTb0]⟩
            · exact ⟨1, by rwa [hTb1]⟩
          rcases h0 with ⟨s, hs⟩
          refine ⟨⟨s, by rwa [hU0]⟩, ⟨s, ?_⟩, ⟨s, ?_⟩, ⟨s, ?_⟩⟩
          · rw [hU1, hAnnTriSet_rot]; exact ⟨w, hs, rfl⟩
          · rw [hU2, hAnnTriSet_rot, hAnnTriSet_rot]; exact ⟨ρ w, ⟨w, hs, rfl⟩, rfl⟩
          · rw [hU3, hAnnTriSet_rot, hAnnTriSet_rot, hAnnTriSet_rot]
            exact ⟨ρ (ρ w), ⟨ρ w, ⟨w, hs, rfl⟩, rfl⟩, rfl⟩
        rcases hQuadSplit with huE | huN | huW | huS
        · obtain ⟨s, hs⟩ := (hLiftQE u huE).1
          exact ⟨U_tri 0 s, (hMem_S₀_iff _).mpr ⟨0, s, rfl⟩, hs⟩
        · have hwE : ρ (ρ (ρ u)) ∈ Q_E := hρ_SE _ (hρ_WS _ (hρ_NW u huN))
          obtain ⟨s, hs⟩ := (hLiftQE _ hwE).2.1
          rw [hρ4 u] at hs
          exact ⟨U_tri 1 s, (hMem_S₀_iff _).mpr ⟨1, s, rfl⟩, hs⟩
        · have hwE : ρ (ρ u) ∈ Q_E := hρ_SE _ (hρ_WS u huW)
          obtain ⟨s, hs⟩ := (hLiftQE _ hwE).2.2.1
          rw [hρ4 u] at hs
          exact ⟨U_tri 2 s, (hMem_S₀_iff _).mpr ⟨2, s, rfl⟩, hs⟩
        · have hwE : ρ u ∈ Q_E := hρ_SE u huS
          obtain ⟨s, hs⟩ := (hLiftQE _ hwE).2.2.2
          rw [hρ4 u] at hs
          exact ⟨U_tri 3 s, (hMem_S₀_iff _).mpr ⟨3, s, rfl⟩, hs⟩

    have hρ_bdry : ∀ {r : ℝ} {u : R3}, u ∈ planarFrameBdry 0 r → ρ u ∈ planarFrameBdry 0 r := by
      rintro r u ⟨hmax, hu1⟩
      refine ⟨?_, by rw [hρ1, hu1]⟩
      rw [hρ0, hρ2, show 2 - u 2 - 2 = -u 2 by ring, abs_neg, max_comm]
      exact hmax

    have hBdry_S₀ : annBdryCarrier S₀ = planarFrameBdry 0 r₁ ∪ planarFrameBdry 0 r₂ := by
      have hEastSeg_out : segment ℝ (V₈ 4) (V₈ 5) =
          {u : R3 | u 0 = 2 + r₂ ∧ u 1 = 0 ∧ |u 2| ≤ r₂} := by
        ext u
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨a, b, ha, hb, hab, rfl⟩
          rw [hV4, hV5]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2]
          refine ⟨by linear_combination (2 + r₂) * hab, by ring, abs_le.mpr ⟨?_, ?_⟩⟩
          · calc -r₂ = (a + b) * (-r₂) := by rw [hab, one_mul]
              _ = a * -r₂ + b * -r₂ := by ring
              _ ≤ a * -r₂ + b * r₂ :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left (show -r₂ ≤ r₂ by linarith) hb)
          · calc a * -r₂ + b * r₂
              ≤ a * r₂ + b * r₂ :=
                add_le_add (mul_le_mul_of_nonneg_left (show -r₂ ≤ r₂ by linarith) ha) le_rfl
              _ = (a + b) * r₂ := by ring
              _ = r₂ := by rw [hab, one_mul]
        · rintro ⟨hu0, hu1, hu2_abs⟩
          rcases abs_le.mp hu2_abs with ⟨hu2_lo, hu2_hi⟩
          let α : ℝ := (u 2 + r₂) / (2 * r₂)
          have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
          have hα1 : 0 ≤ 1 - α := by
            have : 1 - α = (r₂ - u 2) / (2 * r₂) := by dsimp [α]; field_simp [hr₂_ne]; ring
            rw [this]; exact div_nonneg (by linarith) (by linarith)
          refine ⟨1 - α, α, hα1, hα0, by ring, hExtR3 _ _ ?_ ?_ ?_⟩
          · rw [hV4, hV5]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hu0]; ring
          · rw [hV4, hV5]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk1, hu1]; ring
          · rw [hV4, hV5]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk2]
            dsimp only [α]; field_simp [hr₂_ne]; ring
      have hEastSeg_in : segment ℝ (V₈ 1) (V₈ 0) =
          {u : R3 | u 0 = 2 + r₁ ∧ u 1 = 0 ∧ |u 2| ≤ r₁} := by
        ext u
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨a, b, ha, hb, hab, rfl⟩
          rw [hV1, hV0]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hMk1, hMk2]
          refine ⟨by linear_combination (2 + r₁) * hab, by ring, abs_le.mpr ⟨?_, ?_⟩⟩
          · calc -r₁ = (a + b) * (-r₁) := by rw [hab, one_mul]
              _ = a * -r₁ + b * -r₁ := by ring
              _ ≤ a * r₁ + b * -r₁ :=
                add_le_add (mul_le_mul_of_nonneg_left (show -r₁ ≤ r₁ by linarith) ha) le_rfl
          · calc a * r₁ + b * -r₁
              ≤ a * r₁ + b * r₁ :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left (show -r₁ ≤ r₁ by linarith) hb)
              _ = (a + b) * r₁ := by ring
              _ = r₁ := by rw [hab, one_mul]
        · rintro ⟨hu0, hu1, hu2_abs⟩
          rcases abs_le.mp hu2_abs with ⟨hu2_lo, hu2_hi⟩
          let α : ℝ := (r₁ - u 2) / (2 * r₁)
          have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
          have hα1 : 0 ≤ 1 - α := by
            have : 1 - α = (r₁ + u 2) / (2 * r₁) := by dsimp [α]; field_simp [hr₁_ne]; ring
            rw [this]; exact div_nonneg (by linarith) (by linarith)
          refine ⟨1 - α, α, hα1, hα0, by ring, hExtR3 _ _ ?_ ?_ ?_⟩
          · rw [hV1, hV0]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hu0]; ring
          · rw [hV1, hV0]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk1, hu1]; ring
          · rw [hV1, hV0]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk2]
            dsimp only [α]; field_simp [hr₁_ne]; ring
      have h45_sub : segment ℝ (V₈ 4) (V₈ 5) ⊆ planarFrameBdry 0 r₂ := by
        rw [hEastSeg_out]
        rintro u ⟨hu0, hu1, hu2⟩
        refine ⟨?_, hu1⟩
        rw [hu0, show 2 + r₂ - 2 = r₂ by ring, abs_of_pos hr₂_pos]
        exact max_eq_left hu2
      have h10_sub : segment ℝ (V₈ 1) (V₈ 0) ⊆ planarFrameBdry 0 r₁ := by
        rw [hEastSeg_in]
        rintro u ⟨hu0, hu1, hu2⟩
        refine ⟨?_, hu1⟩
        rw [hu0, show 2 + r₁ - 2 = r₁ by ring, abs_of_pos hr₁]
        exact max_eq_left hu2
      have hSeg56 : segment ℝ (V₈ 5) (V₈ 6) = ρ '' segment ℝ (V₈ 4) (V₈ 5) := by
        rw [image_segment ℝ ρ, hρ_V4, hρ_V5]
      have hSeg67 : segment ℝ (V₈ 6) (V₈ 7) = ρ '' segment ℝ (V₈ 5) (V₈ 6) := by
        rw [image_segment ℝ ρ, hρ_V5, hρ_V6]
      have hSeg74 : segment ℝ (V₈ 7) (V₈ 4) = ρ '' segment ℝ (V₈ 6) (V₈ 7) := by
        rw [image_segment ℝ ρ, hρ_V6, hρ_V7]
      have hSeg21 : segment ℝ (V₈ 2) (V₈ 1) = ρ '' segment ℝ (V₈ 1) (V₈ 0) := by
        rw [image_segment ℝ ρ, hρ_V1, hρ_V0]
      have hSeg32 : segment ℝ (V₈ 3) (V₈ 2) = ρ '' segment ℝ (V₈ 2) (V₈ 1) := by
        rw [image_segment ℝ ρ, hρ_V2, hρ_V1]
      have hSeg03 : segment ℝ (V₈ 0) (V₈ 3) = ρ '' segment ℝ (V₈ 3) (V₈ 2) := by
        rw [image_segment ℝ ρ, hρ_V3, hρ_V2]
      refine Set.Subset.antisymm ?_ ?_
      · rintro y ⟨e, he, hy⟩
        rw [hBdryEdges_S₀] at he
        simp only [List.map, mapE8, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (h45_sub hy)
        · exact Or.inl (h10_sub hy)
        · rw [hSeg56] at hy; rcases hy with ⟨u, hu, rfl⟩; exact Or.inr (hρ_bdry (h45_sub hu))
        · rw [hSeg21] at hy; rcases hy with ⟨u, hu, rfl⟩; exact Or.inl (hρ_bdry (h10_sub hu))
        · rw [hSeg67, hSeg56] at hy; rcases hy with ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          exact Or.inr (hρ_bdry (hρ_bdry (h45_sub hu)))
        · rw [hSeg32, hSeg21] at hy; rcases hy with ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          exact Or.inl (hρ_bdry (hρ_bdry (h10_sub hu)))
        · rw [hSeg74, hSeg67, hSeg56] at hy
          rcases hy with ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
          exact Or.inr (hρ_bdry (hρ_bdry (hρ_bdry (h45_sub hu))))
        · rw [hSeg03, hSeg32, hSeg21] at hy
          rcases hy with ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
          exact Or.inl (hρ_bdry (hρ_bdry (hρ_bdry (h10_sub hu))))
      · have hSideSplit : ∀ {r : ℝ} {u : R3}, 0 < r → u ∈ planarFrameBdry 0 r →
            (u 0 = 2 + r ∧ u 1 = 0 ∧ |u 2| ≤ r) ∨
            ((ρ (ρ (ρ u))) 0 = 2 + r ∧ (ρ (ρ (ρ u))) 1 = 0 ∧ |(ρ (ρ (ρ u))) 2| ≤ r) ∨
            ((ρ (ρ u)) 0 = 2 + r ∧ (ρ (ρ u)) 1 = 0 ∧ |(ρ (ρ u)) 2| ≤ r) ∨
            ((ρ u) 0 = 2 + r ∧ (ρ u) 1 = 0 ∧ |(ρ u) 2| ≤ r) := by
          intro r u hr ⟨hmax, hu1⟩
          have hx_le : |u 0 - 2| ≤ r := by rw [← hmax]; exact le_max_left _ _
          have hz_le : |u 2| ≤ r := by rw [← hmax]; exact le_max_right _ _
          rcases max_choice (|u 0 - 2|) (|u 2|) with hm0 | hm2
          · have hx_eq : |u 0 - 2| = r := hm0.symm.trans hmax
            rcases le_or_gt 2 (u 0) with hx | hx
            · rw [abs_of_nonneg (by linarith)] at hx_eq
              exact Or.inl ⟨by linarith, hu1, hz_le⟩
            · rw [abs_of_neg (by linarith)] at hx_eq
              right; right; left
              simp only [hρ0, hρ1, hρ2]
              exact ⟨by linarith, hu1, by rwa [show 2 - u 2 - 2 = -u 2 by ring, abs_neg]⟩
          · have hz_eq : |u 2| = r := hm2.symm.trans hmax
            rcases le_or_gt 0 (u 2) with hz | hz
            · rw [abs_of_nonneg hz] at hz_eq
              right; left
              simp only [hρ0, hρ1, hρ2]
              refine ⟨by linarith, hu1, ?_⟩
              have h2c : 2 - (u 0 - 2) - 2 = -(u 0 - 2) := by ring
              rw [h2c, abs_neg]; exact hx_le
            · rw [abs_of_neg hz] at hz_eq
              right; right; right
              simp only [hρ0, hρ1, hρ2]
              exact ⟨by linarith, hu1, hx_le⟩
        rintro u (hu1_b | hu2_b)
        · rcases hSideSplit hr₁ hu1_b with hE | hN | hW | hS
          · refine ⟨(V₈ 1, V₈ 0), ?_, by rwa [hEastSeg_in]⟩
            rw [hBdryEdges_S₀]; simp [mapE8]
          · refine ⟨(V₈ 2, V₈ 1), ?_, ?_⟩
            · rw [hBdryEdges_S₀]; simp [mapE8]
            · rw [hSeg21]; exact ⟨ρ (ρ (ρ u)), by rwa [hEastSeg_in], hρ4 u⟩
          · refine ⟨(V₈ 3, V₈ 2), ?_, ?_⟩
            · rw [hBdryEdges_S₀]; simp [mapE8]
            · rw [hSeg32, hSeg21]; exact ⟨ρ (ρ (ρ u)), ⟨ρ (ρ u), by rwa [hEastSeg_in], rfl⟩, hρ4 u⟩
          · refine ⟨(V₈ 0, V₈ 3), ?_, ?_⟩
            · rw [hBdryEdges_S₀]; simp [mapE8]
            · rw [hSeg03, hSeg32, hSeg21]
              exact ⟨ρ (ρ (ρ u)), ⟨ρ (ρ u), ⟨ρ u, by rwa [hEastSeg_in], rfl⟩, rfl⟩, hρ4 u⟩
        · rcases hSideSplit hr₂_pos hu2_b with hE | hN | hW | hS
          · refine ⟨(V₈ 4, V₈ 5), ?_, by rwa [hEastSeg_out]⟩
            rw [hBdryEdges_S₀]; simp [mapE8]
          · refine ⟨(V₈ 5, V₈ 6), ?_, ?_⟩
            · rw [hBdryEdges_S₀]; simp [mapE8]
            · rw [hSeg56]; exact ⟨ρ (ρ (ρ u)), by rwa [hEastSeg_out], hρ4 u⟩
          · refine ⟨(V₈ 6, V₈ 7), ?_, ?_⟩
            · rw [hBdryEdges_S₀]; simp [mapE8]
            · rw [hSeg67, hSeg56]; exact ⟨ρ (ρ (ρ u)), ⟨ρ (ρ u), by rwa [hEastSeg_out], rfl⟩, hρ4 u⟩
          · refine ⟨(V₈ 7, V₈ 4), ?_, ?_⟩
            · rw [hBdryEdges_S₀]; simp [mapE8]
            · rw [hSeg74, hSeg67, hSeg56]
              exact ⟨ρ (ρ (ρ u)), ⟨ρ (ρ u), ⟨ρ u, by rwa [hEastSeg_out], rfl⟩, rfl⟩, hρ4 u⟩

    exact ⟨S₀, hS₀_ne, hOri_S₀, hCarr_S₀, hBdry_S₀, hDet_S₀, hQuad_S₀, hVerts_S₀_corners⟩

  obtain ⟨S₀, hS₀_ne, hOri_S₀, hCarr_S₀, hBdry_S₀, hDet_S₀, hQuad_S₀, hVerts_S₀_corners⟩ := hBaseMesh
  clear hSub_bary hBary_sub hFin2 hFin4 hFin8

  
  
  
  have hEdgeRoot : ∀ (w : R3) (b : ℝ) (p q : R3),
      (inner ℝ w p - b) * (inner ℝ w q - b) < 0 →
      ∃ α : ℝ, 0 < α ∧ α < 1 ∧
        edgeRoot w b p q = (1 - α) • p + α • q ∧
        edgeRoot w b p q ∈ openSegment ℝ p q ∧
        inner ℝ w (edgeRoot w b p q) = b := by
    have hLam : ∀ (w : R3) (b : ℝ) (x y : R3),
        (inner ℝ w x - b) * (inner ℝ w y - b) < 0 →
        let hx := inner ℝ w x - b
        let hy := inner ℝ w y - b
        let lam := -hx / (hy - hx)
        0 < lam ∧ lam < 1 ∧ inner ℝ w ((1 - lam) • x + lam • y) = b := by
      intro w b x y hprod
      dsimp only
      set hx := inner ℝ w x - b
      set hy := inner ℝ w y - b
      have hdiff_ne : hy - hx ≠ 0 := by
        intro hz
        have hxy : hy = hx := sub_eq_zero.mp hz
        rw [hxy] at hprod
        nlinarith [sq_nonneg hx]
      have hbounds : 0 < -hx / (hy - hx) ∧ -hx / (hy - hx) < 1 := by
        rcases lt_or_gt_of_ne hdiff_ne with hneg | hpos
        · have h1 : 0 < hx := by nlinarith
          have h2 : hy < 0 := by nlinarith
          have hnum : -hx < 0 := neg_lt_zero.mpr h1
          exact ⟨div_pos_of_neg_of_neg hnum hneg, (div_lt_one_of_neg hneg).mpr (by linarith)⟩
        · have h1 : hx < 0 := by nlinarith
          have h2 : 0 < hy := by nlinarith
          exact ⟨div_pos (neg_pos.mpr h1) hpos, (div_lt_one hpos).mpr (by linarith)⟩
      refine ⟨hbounds.1, hbounds.2, ?_⟩
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have hix : inner ℝ w x = hx + b := by dsimp [hx]; ring
      have hiy : inner ℝ w y = hy + b := by dsimp [hy]; ring
      rw [hix, hiy]
      field_simp [hdiff_ne]
      ring
    intro w b p q hprod
    unfold edgeRoot
    by_cases hlex : @decide (lexLeR3 p q) (Classical.propDecidable _) = true
    · rw [if_pos hlex]
      obtain ⟨hpos, hlt1, hinn⟩ := hLam w b p q hprod
      set lam := -(inner ℝ w p - b) / ((inner ℝ w q - b) - (inner ℝ w p - b))
      exact ⟨lam, hpos, hlt1, rfl, ⟨1 - lam, lam, by linarith, hpos, by ring, rfl⟩, hinn⟩
    · rw [if_neg hlex]
      have hprod' : (inner ℝ w q - b) * (inner ℝ w p - b) < 0 := by linarith
      obtain ⟨hpos, hlt1, hinn⟩ := hLam w b q p hprod'
      set lam' := -(inner ℝ w q - b) / ((inner ℝ w p - b) - (inner ℝ w q - b))
      let α : ℝ := 1 - lam'
      have hEqVec : (1 - lam') • q + lam' • p = (1 - α) • p + α • q := by
        dsimp only [α]
        rw [show 1 - (1 - lam') = lam' by ring, add_comm]
      exact ⟨α, by dsimp [α]; linarith, by dsimp [α]; linarith, hEqVec,
        ⟨1 - α, α, by dsimp [α]; linarith, by dsimp [α]; linarith, by ring, hEqVec.symm⟩,
        hinn⟩

  have hDet_cyc : ∀ a b c : R3, det2 (a, b, c) = det2 (b, c, a) := by
    intro a b c; dsimp only [det2]; ring

  have hSplit2 : ∀ (w : R3) (b : ℝ) (a p q : R3),
      0 < det2 (a, p, q) →
      (inner ℝ w p - b) * (inner ℝ w q - b) < 0 →
      ∀ τ ∈ ([(a, p, edgeRoot w b p q), (a, edgeRoot w b p q, q)] : List AnnTri3),
        0 < det2 τ ∧
        annTriSet τ ⊆ annTriSet (a, p, q) ∧
        (∀ v ∈ ({τ.1, τ.2.1, τ.2.2} : Set R3),
          v ∈ ({a, p, q} : Set R3) ∨
          ∃ A ∈ ({a, p, q} : Set R3), ∃ B ∈ ({a, p, q} : Set R3),
            (inner ℝ w A - b) * (inner ℝ w B - b) < 0 ∧
            v ∈ openSegment ℝ A B ∧
            inner ℝ w v = b) := by
    intro w b a p q hdet hprod τ hτ
    obtain ⟨α, hα0, hα1, hM_eq, hM_open, hM_in⟩ := hEdgeRoot w b p q hprod
    set M := edgeRoot w b p q
    have hM_hull : M ∈ annTriSet (a, p, q) := by
      rw [hM_eq]
      exact convex_convexHull ℝ ({a, p, q} : Set R3)
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
        (by linarith) (le_of_lt hα0) (by ring)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · refine ⟨?_, ?_, ?_⟩
      · have hEq : det2 (a, p, M) = α * det2 (a, p, q) := by
          rw [hM_eq]; dsimp only [det2]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hEq]; exact mul_pos hα0 hdet
      · refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro v (rfl | rfl | rfl)
        · exact subset_convexHull ℝ _ (by simp)
        · exact subset_convexHull ℝ _ (by simp)
        · exact hM_hull
      · rintro v (rfl | rfl | rfl)
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inr ⟨p, by simp, q, by simp, hprod, hM_open, hM_in⟩
    · refine ⟨?_, ?_, ?_⟩
      · have hEq : det2 (a, M, q) = (1 - α) * det2 (a, p, q) := by
          rw [hM_eq]; dsimp only [det2]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hEq]; exact mul_pos (by linarith) hdet
      · refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro v (rfl | rfl | rfl)
        · exact subset_convexHull ℝ _ (by simp)
        · exact hM_hull
        · exact subset_convexHull ℝ _ (by simp)
      · rintro v (rfl | rfl | rfl)
        · exact Or.inl (by simp)
        · exact Or.inr ⟨p, by simp, q, by simp, hprod, hM_open, hM_in⟩
        · exact Or.inl (by simp)

  have hSplit3 : ∀ (w : R3) (b : ℝ) (a p q : R3),
      0 < det2 (a, p, q) →
      (inner ℝ w a - b) * (inner ℝ w p - b) < 0 →
      (inner ℝ w a - b) * (inner ℝ w q - b) < 0 →
      let M₁ := edgeRoot w b a p
      let M₂ := edgeRoot w b a q
      ∀ τ ∈ ([(a, M₁, M₂), (M₁, p, q), (M₁, q, M₂)] : List AnnTri3),
        0 < det2 τ ∧
        annTriSet τ ⊆ annTriSet (a, p, q) ∧
        (∀ v ∈ ({τ.1, τ.2.1, τ.2.2} : Set R3),
          v ∈ ({a, p, q} : Set R3) ∨
          ∃ A ∈ ({a, p, q} : Set R3), ∃ B ∈ ({a, p, q} : Set R3),
            (inner ℝ w A - b) * (inner ℝ w B - b) < 0 ∧
            v ∈ openSegment ℝ A B ∧
            inner ℝ w v = b) := by
    intro w b a p q hdet hprod1 hprod2 M₁ M₂ τ hτ
    obtain ⟨α₁, hα1_0, hα1_1, hM1_eq, hM1_open, hM1_in⟩ := hEdgeRoot w b a p hprod1
    obtain ⟨α₂, hα2_0, hα2_1, hM2_eq, hM2_open, hM2_in⟩ := hEdgeRoot w b a q hprod2
    have hM1_hull : M₁ ∈ annTriSet (a, p, q) := by
      dsimp only [M₁]; rw [hM1_eq]
      exact convex_convexHull ℝ ({a, p, q} : Set R3)
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
        (by linarith) (le_of_lt hα1_0) (by ring)
    have hM2_hull : M₂ ∈ annTriSet (a, p, q) := by
      dsimp only [M₂]; rw [hM2_eq]
      exact convex_convexHull ℝ ({a, p, q} : Set R3)
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
        (by linarith) (le_of_lt hα2_0) (by ring)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl | rfl
    · refine ⟨?_, ?_, ?_⟩
      · have hEq : det2 (a, M₁, M₂) = α₁ * α₂ * det2 (a, p, q) := by
          dsimp only [M₁, M₂]; rw [hM1_eq, hM2_eq]; dsimp only [det2]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hEq]; positivity
      · refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro v (rfl | rfl | rfl)
        · exact subset_convexHull ℝ _ (by simp)
        · exact hM1_hull
        · exact hM2_hull
      · rintro v (rfl | rfl | rfl)
        · exact Or.inl (by simp)
        · exact Or.inr ⟨a, by simp, p, by simp, hprod1, hM1_open, hM1_in⟩
        · exact Or.inr ⟨a, by simp, q, by simp, hprod2, hM2_open, hM2_in⟩
    · refine ⟨?_, ?_, ?_⟩
      · have hEq : det2 (M₁, p, q) = (1 - α₁) * det2 (a, p, q) := by
          dsimp only [M₁]; rw [hM1_eq]; dsimp only [det2]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hEq]; exact mul_pos (by linarith) hdet
      · refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro v (rfl | rfl | rfl)
        · exact hM1_hull
        · exact subset_convexHull ℝ _ (by simp)
        · exact subset_convexHull ℝ _ (by simp)
      · rintro v (rfl | rfl | rfl)
        · exact Or.inr ⟨a, by simp, p, by simp, hprod1, hM1_open, hM1_in⟩
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
    · refine ⟨?_, ?_, ?_⟩
      · have hEq : det2 (M₁, q, M₂) = α₁ * (1 - α₂) * det2 (a, p, q) := by
          dsimp only [M₁, M₂]; rw [hM1_eq, hM2_eq]; dsimp only [det2]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hEq]; exact mul_pos (mul_pos hα1_0 (by linarith)) hdet
      · refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro v (rfl | rfl | rfl)
        · exact hM1_hull
        · exact subset_convexHull ℝ _ (by simp)
        · exact hM2_hull
      · rintro v (rfl | rfl | rfl)
        · exact Or.inr ⟨a, by simp, p, by simp, hprod1, hM1_open, hM1_in⟩
        · exact Or.inl (by simp)
        · exact Or.inr ⟨a, by simp, q, by simp, hprod2, hM2_open, hM2_in⟩

  have hCutTriStep : ∀ (w : R3) (b : ℝ) (t : AnnTri3),
      0 < det2 t →
      ∀ τ ∈ cutTriByPlane w b t,
        0 < det2 τ ∧
        annTriSet τ ⊆ annTriSet t ∧
        (∀ v ∈ ({τ.1, τ.2.1, τ.2.2} : Set R3),
          v ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∨
          ∃ A ∈ ({t.1, t.2.1, t.2.2} : Set R3), ∃ B ∈ ({t.1, t.2.1, t.2.2} : Set R3),
            (inner ℝ w A - b) * (inner ℝ w B - b) < 0 ∧
            v ∈ openSegment ℝ A B ∧
            inner ℝ w v = b) := by
    intro w b ⟨p₀, p₁, p₂⟩ hdet τ hτ
    have hSet1 : ({p₁, p₂, p₀} : Set R3) = {p₀, p₁, p₂} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hSet2 : ({p₂, p₀, p₁} : Set R3) = {p₀, p₁, p₂} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hZeroOpp : ∀ {x y z : ℝ},
        ¬ ((0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z) ∨ (x ≤ 0 ∧ y ≤ 0 ∧ z ≤ 0)) →
        x = 0 → y * z < 0 := by
      intro x y z hnot hx0
      subst hx0
      rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos <;>
        rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
      · exfalso; exact hnot (Or.inr ⟨le_rfl, le_of_lt hy_neg, le_of_lt hz_neg⟩)
      · exfalso; exact hnot (Or.inr ⟨le_rfl, le_of_lt hy_neg, le_rfl⟩)
      · exact mul_neg_of_neg_of_pos hy_neg hz_pos
      · exfalso; exact hnot (Or.inr ⟨le_rfl, le_rfl, le_of_lt hz_neg⟩)
      · exfalso; exact hnot (Or.inl ⟨le_rfl, le_rfl, le_rfl⟩)
      · exfalso; exact hnot (Or.inl ⟨le_rfl, le_rfl, le_of_lt hz_pos⟩)
      · exact mul_neg_of_pos_of_neg hy_pos hz_neg
      · exfalso; exact hnot (Or.inl ⟨le_rfl, le_of_lt hy_pos, le_rfl⟩)
      · exfalso; exact hnot (Or.inl ⟨le_rfl, le_of_lt hy_pos, le_of_lt hz_pos⟩)
    unfold cutTriByPlane at hτ
    dsimp only at hτ
    set h0 := inner ℝ w p₀ - b
    set h1 := inner ℝ w p₁ - b
    set h2 := inner ℝ w p₂ - b
    by_cases hb1 : (0 ≤ h0 ∧ 0 ≤ h1 ∧ 0 ≤ h2) ∨ (h0 ≤ 0 ∧ h1 ≤ 0 ∧ h2 ≤ 0)
    · rw [@decide_eq_true _ (Classical.propDecidable _) hb1, if_pos rfl] at hτ
      simp only [List.mem_singleton] at hτ
      subst hτ
      exact ⟨hdet, Set.Subset.rfl, fun _ hv => Or.inl hv⟩
    · rw [@decide_eq_false _ (Classical.propDecidable _) hb1, if_neg (by decide : ¬ (false = true))] at hτ
      by_cases hb2 : h0 = 0
      · rw [@decide_eq_true _ (Classical.propDecidable _) hb2, if_pos rfl] at hτ
        exact hSplit2 w b p₀ p₁ p₂ hdet (hZeroOpp hb1 hb2) τ hτ
      · rw [@decide_eq_false _ (Classical.propDecidable _) hb2, if_neg (by decide : ¬ (false = true))] at hτ
        by_cases hb3 : h1 = 0
        · rw [@decide_eq_true _ (Classical.propDecidable _) hb3, if_pos rfl] at hτ
          have hb1' : ¬ ((0 ≤ h1 ∧ 0 ≤ h2 ∧ 0 ≤ h0) ∨ (h1 ≤ 0 ∧ h2 ≤ 0 ∧ h0 ≤ 0)) := by tauto
          have hdet' : 0 < det2 (p₁, p₂, p₀) := by rw [← hDet_cyc]; exact hdet
          obtain ⟨hd, hsub, hv⟩ := hSplit2 w b p₁ p₂ p₀ hdet' (hZeroOpp hb1' hb3) τ hτ
          refine ⟨hd, hsub.trans (by unfold annTriSet; dsimp; rw [hSet1]), fun v hvm => ?_⟩
          rcases hv v hvm with hin | ⟨A, hA, B, hB, hpAB, ho, hin_v⟩
          · rw [hSet1] at hin; exact Or.inl hin
          · rw [hSet1] at hA hB; exact Or.inr ⟨A, hA, B, hB, hpAB, ho, hin_v⟩
        · rw [@decide_eq_false _ (Classical.propDecidable _) hb3, if_neg (by decide : ¬ (false = true))] at hτ
          by_cases hb4 : h2 = 0
          · rw [@decide_eq_true _ (Classical.propDecidable _) hb4, if_pos rfl] at hτ
            have hb1' : ¬ ((0 ≤ h2 ∧ 0 ≤ h0 ∧ 0 ≤ h1) ∨ (h2 ≤ 0 ∧ h0 ≤ 0 ∧ h1 ≤ 0)) := by tauto
            have hdet' : 0 < det2 (p₂, p₀, p₁) := by rw [← hDet_cyc, ← hDet_cyc]; exact hdet
            obtain ⟨hd, hsub, hv⟩ := hSplit2 w b p₂ p₀ p₁ hdet' (hZeroOpp hb1' hb4) τ hτ
            refine ⟨hd, hsub.trans (by unfold annTriSet; dsimp; rw [hSet2]), fun v hvm => ?_⟩
            rcases hv v hvm with hin | ⟨A, hA, B, hB, hpAB, ho, hin_v⟩
            · rw [hSet2] at hin; exact Or.inl hin
            · rw [hSet2] at hA hB; exact Or.inr ⟨A, hA, B, hB, hpAB, ho, hin_v⟩
          · rw [@decide_eq_false _ (Classical.propDecidable _) hb4, if_neg (by decide : ¬ (false = true))] at hτ
            by_cases hb5 : h0 * h1 < 0 ∧ h0 * h2 < 0
            · rw [@decide_eq_true _ (Classical.propDecidable _) hb5, if_pos rfl] at hτ
              exact hSplit3 w b p₀ p₁ p₂ hdet hb5.1 hb5.2 τ hτ
            · rw [@decide_eq_false _ (Classical.propDecidable _) hb5, if_neg (by decide : ¬ (false = true))] at hτ
              by_cases hb6 : h1 * h2 < 0 ∧ h1 * h0 < 0
              · rw [@decide_eq_true _ (Classical.propDecidable _) hb6, if_pos rfl] at hτ
                have hdet' : 0 < det2 (p₁, p₂, p₀) := by rw [← hDet_cyc]; exact hdet
                obtain ⟨hd, hsub, hv⟩ := hSplit3 w b p₁ p₂ p₀ hdet' hb6.1 hb6.2 τ hτ
                refine ⟨hd, hsub.trans (by unfold annTriSet; dsimp; rw [hSet1]), fun v hvm => ?_⟩
                rcases hv v hvm with hin | ⟨A, hA, B, hB, hpAB, ho, hin_v⟩
                · rw [hSet1] at hin; exact Or.inl hin
                · rw [hSet1] at hA hB; exact Or.inr ⟨A, hA, B, hB, hpAB, ho, hin_v⟩
              · rw [@decide_eq_false _ (Classical.propDecidable _) hb6, if_neg (by decide : ¬ (false = true))] at hτ
                have hb7 : h2 * h0 < 0 ∧ h2 * h1 < 0 := by
                  rcases lt_trichotomy h0 0 with h0n | h0z | h0p
                  · rcases lt_trichotomy h1 0 with h1n | h1z | h1p
                    · rcases lt_trichotomy h2 0 with h2n | h2z | h2p
                      · exfalso; exact hb1 (Or.inr ⟨le_of_lt h0n, le_of_lt h1n, le_of_lt h2n⟩)
                      · exact absurd h2z hb4
                      · exact ⟨mul_neg_of_pos_of_neg h2p h0n, mul_neg_of_pos_of_neg h2p h1n⟩
                    · exact absurd h1z hb3
                    · rcases lt_trichotomy h2 0 with h2n | h2z | h2p
                      · exfalso; exact hb6 ⟨mul_neg_of_pos_of_neg h1p h2n, mul_neg_of_pos_of_neg h1p h0n⟩
                      · exact absurd h2z hb4
                      · exfalso; exact hb5 ⟨mul_neg_of_neg_of_pos h0n h1p, mul_neg_of_neg_of_pos h0n h2p⟩
                  · exact absurd h0z hb2
                  · rcases lt_trichotomy h1 0 with h1n | h1z | h1p
                    · rcases lt_trichotomy h2 0 with h2n | h2z | h2p
                      · exfalso; exact hb5 ⟨mul_neg_of_pos_of_neg h0p h1n, mul_neg_of_pos_of_neg h0p h2n⟩
                      · exact absurd h2z hb4
                      · exfalso; exact hb6 ⟨mul_neg_of_neg_of_pos h1n h2p, mul_neg_of_neg_of_pos h1n h0p⟩
                    · exact absurd h1z hb3
                    · rcases lt_trichotomy h2 0 with h2n | h2z | h2p
                      · exact ⟨mul_neg_of_neg_of_pos h2n h0p, mul_neg_of_neg_of_pos h2n h1p⟩
                      · exact absurd h2z hb4
                      · exfalso; exact hb1 (Or.inl ⟨le_of_lt h0p, le_of_lt h1p, le_of_lt h2p⟩)
                have hdet' : 0 < det2 (p₂, p₀, p₁) := by rw [← hDet_cyc, ← hDet_cyc]; exact hdet
                obtain ⟨hd, hsub, hv⟩ := hSplit3 w b p₂ p₀ p₁ hdet' hb7.1 hb7.2 τ hτ
                refine ⟨hd, hsub.trans (by unfold annTriSet; dsimp; rw [hSet2]), fun v hvm => ?_⟩
                rcases hv v hvm with hin | ⟨A, hA, B, hB, hpAB, ho, hin_v⟩
                · rw [hSet2] at hin; exact Or.inl hin
                · rw [hSet2] at hA hB; exact Or.inr ⟨A, hA, B, hB, hpAB, ho, hin_v⟩
  clear hEdgeRoot hSplit2 hSplit3

  
  have hQuad_aff : ∀ {t : AnnTri3}, QuadTrap t →
      ∃ (c₀ c₂ cc : ℝ),
        ∀ y ∈ annTriSet t,
          y 1 = 0 ∧ r2D y = c₀ * y 0 + c₂ * y 2 + cc ∧
          r₁ ≤ c₀ * y 0 + c₂ * y 2 + cc ∧ c₀ * y 0 + c₂ * y 2 + cc ≤ r₂ := by
    intro t hQ
    rcases hQ with hE | hN | hW | hS
    · refine ⟨1, 0, -2, fun y hy => ?_⟩
      obtain ⟨hy1, hlo, hhi, habs⟩ := hE y hy
      refine ⟨hy1, ?_, by linarith, by linarith⟩
      dsimp only [r2D]; rw [abs_of_nonneg (by linarith), max_eq_left habs]; ring
    · refine ⟨0, 1, 0, fun y hy => ?_⟩
      obtain ⟨hy1, hlo, hhi, habs⟩ := hN y hy
      refine ⟨hy1, ?_, by linarith, by linarith⟩
      dsimp only [r2D]
      have hz : |y 2| = y 2 := abs_of_nonneg (by linarith)
      rw [hz, max_eq_right habs]; ring
    · refine ⟨-1, 0, 2, fun y hy => ?_⟩
      obtain ⟨hy1, hlo, hhi, habs⟩ := hW y hy
      refine ⟨hy1, ?_, by linarith, by linarith⟩
      dsimp only [r2D]
      have hx : |y 0 - 2| = 2 - y 0 := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
      rw [hx, max_eq_left habs]; ring
    · refine ⟨0, -1, 0, fun y hy => ?_⟩
      obtain ⟨hy1, hlo, hhi, habs⟩ := hS y hy
      refine ⟨hy1, ?_, by linarith, by linarith⟩
      dsimp only [r2D]
      have hz : |y 2| = -y 2 := abs_of_nonpos (by linarith)
      rw [hz, max_eq_right habs]; ring

  have hQuad_openSeg_bdry : ∀ {t : AnnTri3} {A B v : R3} {r_end : ℝ},
      QuadTrap t →
      A ∈ annTriSet t → B ∈ annTriSet t →
      v ∈ openSegment ℝ A B →
      (r_end = r₁ ∨ r_end = r₂) →
      r2D v = r_end →
      segment ℝ A B ⊆ planarFrameBdry 0 r_end := by
    rintro t A B v r_end hQ hA hB ⟨a, b, ha, hb, hab, hv_eq⟩ hrend hrv
    obtain ⟨c₀, c₂, cc, hAff⟩ := hQuad_aff hQ
    let ell : R3 → ℝ := fun y => c₀ * y 0 + c₂ * y 2 + cc
    have hEll_seg : ∀ (α β : ℝ) (x y : R3), α + β = 1 →
        ell (α • x + β • y) = α * ell x + β * ell y := by
      intro α β x y hsum
      simp only [ell, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc c₀ * (α * x 0 + β * y 0) + c₂ * (α * x 2 + β * y 2) + cc
          = α * (c₀ * x 0 + c₂ * x 2 + cc) + β * (c₀ * y 0 + c₂ * y 2 + cc) + cc * (1 - (α + β)) := by ring
        _ = α * (c₀ * x 0 + c₂ * x 2 + cc) + β * (c₀ * y 0 + c₂ * y 2 + cc) := by rw [hsum]; ring
    have hv_t : v ∈ annTriSet t := by
      rw [← hv_eq]
      exact convex_convexHull ℝ _ hA hB (le_of_lt ha) (le_of_lt hb) hab
    obtain ⟨_, hrA, hloA, hhiA⟩ := hAff A hA
    obtain ⟨_, hrB, hloB, hhiB⟩ := hAff B hB
    obtain ⟨_, hrv_ell, _, _⟩ := hAff v hv_t
    have hv_comb : ell v = a * ell A + b * ell B := by
      rw [← hv_eq]; exact hEll_seg a b A B hab
    have hAB_eq : ell A = r_end ∧ ell B = r_end := by
      have hv_val : a * ell A + b * ell B = r_end := hv_comb.symm.trans (hrv_ell.symm.trans hrv)
      rcases hrend with hre | hre
      · rw [hre] at hv_val ⊢
        have h1 : 0 ≤ a * (ell A - r₁) := mul_nonneg (le_of_lt ha) (sub_nonneg.mpr hloA)
        have h2 : 0 ≤ b * (ell B - r₁) := mul_nonneg (le_of_lt hb) (sub_nonneg.mpr hloB)
        have hzero : a * (ell A - r₁) + b * (ell B - r₁) = 0 := by
          linear_combination hv_val - r₁ * hab
        have hzA : ell A = r₁ := by
          rcases mul_eq_zero.mp (show a * (ell A - r₁) = 0 by linarith) with h | h
          · exact absurd h (ne_of_gt ha)
          · linarith
        have hzB : ell B = r₁ := by
          rcases mul_eq_zero.mp (show b * (ell B - r₁) = 0 by linarith) with h | h
          · exact absurd h (ne_of_gt hb)
          · linarith
        exact ⟨hzA, hzB⟩
      · rw [hre] at hv_val ⊢
        have h1 : 0 ≤ a * (r₂ - ell A) := mul_nonneg (le_of_lt ha) (sub_nonneg.mpr hhiA)
        have h2 : 0 ≤ b * (r₂ - ell B) := mul_nonneg (le_of_lt hb) (sub_nonneg.mpr hhiB)
        have hzero : a * (r₂ - ell A) + b * (r₂ - ell B) = 0 := by
          linear_combination r₂ * hab - hv_val
        have hzA : ell A = r₂ := by
          rcases mul_eq_zero.mp (show a * (r₂ - ell A) = 0 by linarith) with h | h
          · exact absurd h (ne_of_gt ha)
          · linarith
        have hzB : ell B = r₂ := by
          rcases mul_eq_zero.mp (show b * (r₂ - ell B) = 0 by linarith) with h | h
          · exact absurd h (ne_of_gt hb)
          · linarith
        exact ⟨hzA, hzB⟩
    rintro y ⟨α, β, hα, hβ, hαβ, rfl⟩
    have hy_t : α • A + β • B ∈ annTriSet t := convex_convexHull ℝ _ hA hB hα hβ hαβ
    obtain ⟨hy1, hry, _, _⟩ := hAff _ hy_t
    refine ⟨?_, hy1⟩
    change r2D (α • A + β • B) = r_end
    rw [hry]
    change ell (α • A + β • B) = r_end
    rw [hEll_seg α β A B hαβ, hAB_eq.1, hAB_eq.2]
    linear_combination r_end * hαβ

  have hCutPlanesInvariants : ∀ ps : List (R3 × ℝ),
      let S_ps := cutSurfByPlanes ps S₀
      (∀ t ∈ S_ps, 0 < det2 t) ∧
      (∀ t ∈ S_ps, QuadTrap t) ∧
      (∀ v ∈ annSurfVerts S_ps, ∀ r_end : ℝ,
        (r_end = r₁ ∨ r_end = r₂) →
        r2D v = r_end →
        (|v 0 - 2| = r_end ∧ |v 2| = r_end) ∨
        ∃ (A B : R3) (p : R3 × ℝ),
          p ∈ ps ∧
          A ∈ planarFrameBdry 0 r_end ∧
          B ∈ planarFrameBdry 0 r_end ∧
          segment ℝ A B ⊆ planarFrameBdry 0 r_end ∧
          v ∈ openSegment ℝ A B ∧
          inner ℝ p.1 v = p.2 ∧
          (inner ℝ p.1 A - p.2) * (inner ℝ p.1 B - p.2) < 0) := by
    intro ps
    induction ps using List.reverseRecOn with
    | nil =>
      have hNil : cutSurfByPlanes [] S₀ = S₀ := rfl
      dsimp only
      rw [hNil]
      refine ⟨hDet_S₀, hQuad_S₀, fun v hv r_end _ hrv => Or.inl ?_⟩
      rcases hVerts_S₀_corners v hv with ⟨hc0, hc2⟩ | ⟨hc0, hc2⟩
      · have hr_eq : r_end = r₁ := by
          dsimp only [r2D] at hrv; rw [hc0, hc2, max_self] at hrv; exact hrv.symm
        rw [hr_eq]; exact ⟨hc0, hc2⟩
      · have hr_eq : r_end = r₂ := by
          dsimp only [r2D] at hrv; rw [hc0, hc2, max_self] at hrv; exact hrv.symm
        rw [hr_eq]; exact ⟨hc0, hc2⟩
    | append_singleton ps p ih =>
      obtain ⟨ih_det, ih_quad, ih_verts⟩ := ih
      have hStepEq : cutSurfByPlanes (ps ++ [p]) S₀ =
          (cutSurfByPlanes ps S₀).flatMap (cutTriByPlane p.1 p.2) := by
        unfold cutSurfByPlanes cutSurfByPlane
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      rw [hStepEq]
      refine ⟨?_, ?_, ?_⟩
      · intro τ hτ
        rw [List.mem_flatMap] at hτ
        rcases hτ with ⟨t, ht, hτ_t⟩
        exact (hCutTriStep p.1 p.2 t (ih_det t ht) τ hτ_t).1
      · intro τ hτ
        rw [List.mem_flatMap] at hτ
        rcases hτ with ⟨t, ht, hτ_t⟩
        have hsub := (hCutTriStep p.1 p.2 t (ih_det t ht) τ hτ_t).2.1
        rcases ih_quad t ht with hE | hN | hW | hS
        · exact Or.inl (fun y hy => hE y (hsub hy))
        · exact Or.inr (Or.inl (fun y hy => hN y (hsub hy)))
        · exact Or.inr (Or.inr (Or.inl (fun y hy => hW y (hsub hy))))
        · exact Or.inr (Or.inr (Or.inr (fun y hy => hS y (hsub hy))))
      · intro v hv r_end hrend hrv
        unfold annSurfVerts at hv
        simp only [List.mem_dedup, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with ⟨τ, ⟨t, ht, hτ_t⟩, hv_τ⟩
        have hv_set : v ∈ ({τ.1, τ.2.1, τ.2.2} : Set R3) := by
          rcases hv_τ with rfl | rfl | rfl <;> simp
        rcases (hCutTriStep p.1 p.2 t (ih_det t ht) τ hτ_t).2.2 v hv_set with hv_old |
            ⟨A, hA_t, B, hB_t, hpAB, hv_open, hv_in⟩
        · have hv_mem_ps : v ∈ annSurfVerts (cutSurfByPlanes ps S₀) := by
            unfold annSurfVerts
            simp only [List.mem_dedup, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
            refine ⟨t, ht, ?_⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv_old
            rcases hv_old with rfl | rfl | rfl <;> tauto
          rcases ih_verts v hv_mem_ps r_end hrend hrv with hcor |
              ⟨A, B, q, hq_ps, hA_b, hB_b, hseg_b, ho, hin_q, hpq⟩
          · exact Or.inl hcor
          · exact Or.inr ⟨A, B, q, List.mem_append_left _ hq_ps, hA_b, hB_b, hseg_b, ho, hin_q, hpq⟩
        · have hseg_b : segment ℝ A B ⊆ planarFrameBdry 0 r_end :=
            hQuad_openSeg_bdry (ih_quad t ht)
              (subset_convexHull ℝ _ hA_t) (subset_convexHull ℝ _ hB_t)
              hv_open hrend hrv
          exact Or.inr ⟨A, B, p, List.mem_append_right _ (List.mem_singleton_self p),
            hseg_b (left_mem_segment ℝ A B), hseg_b (right_mem_segment ℝ A B),
            hseg_b, hv_open, hv_in, hpAB⟩

  
  
  
  obtain ⟨hS_ne_imp, hOri_S, hCarr_S_raw, hBdry_S_raw, hChi_raw, hSub_raw, hPlanes_S⟩ :=
    hCut planes S₀ hOri_S₀
  have hS_ne : cutSurfByPlanes planes S₀ ≠ [] := hS_ne_imp hS₀_ne
  have hCarr_S : annSurfCarrier (cutSurfByPlanes planes S₀) = planarFrame 0 r₁ r₂ :=
    hCarr_S_raw.trans hCarr_S₀
  have hBdry_S : annBdryCarrier (cutSurfByPlanes planes S₀) =
      planarFrameBdry 0 r₁ ∪ planarFrameBdry 0 r₂ :=
    hBdry_S_raw.trans hBdry_S₀
  obtain ⟨hDet_S, hQuad_S, hRoots_S⟩ := hCutPlanesInvariants planes
  dsimp only at hDet_S hQuad_S hRoots_S
  obtain ⟨S, hS_def⟩ : ∃ S : List AnnTri3, cutSurfByPlanes planes S₀ = S := ⟨_, rfl⟩
  rw [hS_def] at hOri_S hS_ne hCarr_S hBdry_S hPlanes_S hDet_S hQuad_S hRoots_S
  clear hCut hS_ne_imp hCarr_S_raw hBdry_S_raw hChi_raw hSub_raw hCutPlanesInvariants hCutTriStep hQuad_openSeg_bdry
  clear hS₀_ne hOri_S₀ hCarr_S₀ hBdry_S₀ hDet_S₀ hQuad_S₀ hVerts_S₀_corners hS_def S₀

  have hSameEnd : ∀ p q : R3, (p, q) ∈ annDirEdges S →
      (r2D p = r₂ ∧ r2D q = r₂ →
        segment ℝ p q ⊆ planarFrameBdry 0 r₂ ∧ 0 < (p 0 - 2) * q 2 - p 2 * (q 0 - 2)) ∧
      (r2D p = r₁ ∧ r2D q = r₁ →
        segment ℝ p q ⊆ planarFrameBdry 0 r₁ ∧ (p 0 - 2) * q 2 - p 2 * (q 0 - 2) < 0) := by
    have hPos_of_mul : ∀ {x y : ℝ}, 0 < x * y → 0 ≤ y → 0 < x := by
      intro x y hxy hy
      by_contra hx
      push_neg at hx
      exact not_le_of_gt hxy (mul_nonpos_of_nonpos_of_nonneg hx hy)
    intro p q hpq
    unfold annDirEdges at hpq
    rw [List.mem_flatMap] at hpq
    rcases hpq with ⟨t, ht, hpq_t⟩
    have hdet_t := hDet_S t ht
    have hQ_t := hQuad_S t ht
    have hex_d : ∃ d : R3,
        p ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
        q ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
        d ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
        0 < det2 (p, q, d) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpq_t
      rcases hpq_t with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨t.2.2, by simp, by simp, by simp, hdet_t⟩
      · exact ⟨t.1, by simp, by simp, by simp, by rw [← hDet_cyc]; exact hdet_t⟩
      · exact ⟨t.2.1, by simp, by simp, by simp, by rw [← hDet_cyc, ← hDet_cyc]; exact hdet_t⟩
    rcases hex_d with ⟨d, hp_m, hq_m, hd_m, hdet_pqd⟩
    have hp_t : p ∈ annTriSet t := subset_convexHull ℝ _ hp_m
    have hq_t : q ∈ annTriSet t := subset_convexHull ℝ _ hq_m
    have hd_t : d ∈ annTriSet t := subset_convexHull ℝ _ hd_m
    have hSeg_bdry : ∀ r_e : ℝ, r2D p = r_e → r2D q = r_e → segment ℝ p q ⊆ planarFrameBdry 0 r_e := by
      rintro r_e hrp hrq _ ⟨α, β, hα, hβ, hαβ, rfl⟩
      obtain ⟨c₀, c₂, cc, hAff⟩ := hQuad_aff hQ_t
      have hy_t : α • p + β • q ∈ annTriSet t := convex_convexHull ℝ _ hp_t hq_t hα hβ hαβ
      obtain ⟨hy1, hry, _, _⟩ := hAff _ hy_t
      have hrp_e := (hAff p hp_t).2.1.symm.trans hrp
      have hrq_e := (hAff q hq_t).2.1.symm.trans hrq
      refine ⟨?_, hy1⟩
      change r2D (α • p + β • q) = r_e
      rw [hry]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination α * hrp_e + β * hrq_e + (r_e - cc) * hαβ
    dsimp only [det2] at hdet_pqd
    rcases hQ_t with hE | hN | hW | hS
    · obtain ⟨_, hp_lo, _, hp_abs⟩ := hE p hp_t
      obtain ⟨_, hq_lo, _, hq_abs⟩ := hE q hq_t
      obtain ⟨_, hd_lo, hd_hi, _⟩ := hE d hd_t
      have hr_p : r2D p = p 0 - 2 := by
        dsimp only [r2D]; rw [abs_of_nonneg (by linarith), max_eq_left hp_abs]
      have hr_q : r2D q = q 0 - 2 := by
        dsimp only [r2D]; rw [abs_of_nonneg (by linarith), max_eq_left hq_abs]
      constructor
      · rintro ⟨hp2, hq2⟩
        refine ⟨hSeg_bdry r₂ hp2 hq2, ?_⟩
        have hp0 : p 0 = 2 + r₂ := by linarith
        have hq0 : q 0 = 2 + r₂ := by linarith
        rw [hp0, hq0] at hdet_pqd ⊢
        have hprod : 0 < (q 2 - p 2) * (2 + r₂ - d 0) := by linear_combination hdet_pqd
        have hqz : 0 < q 2 - p 2 := hPos_of_mul hprod (by linarith)
        rw [show (2 + r₂ - 2) * q 2 - p 2 * (2 + r₂ - 2) = r₂ * (q 2 - p 2) by ring]
        exact mul_pos hr₂_pos hqz
      · rintro ⟨hp1, hq1⟩
        refine ⟨hSeg_bdry r₁ hp1 hq1, ?_⟩
        have hp0 : p 0 = 2 + r₁ := by linarith
        have hq0 : q 0 = 2 + r₁ := by linarith
        rw [hp0, hq0] at hdet_pqd ⊢
        have hprod : 0 < (p 2 - q 2) * (d 0 - 2 - r₁) := by linear_combination hdet_pqd
        have hpz : 0 < p 2 - q 2 := hPos_of_mul hprod (by linarith)
        rw [show (2 + r₁ - 2) * q 2 - p 2 * (2 + r₁ - 2) = -(r₁ * (p 2 - q 2)) by ring]
        exact neg_lt_zero.mpr (mul_pos hr₁ hpz)
    · obtain ⟨_, hp_lo, _, hp_abs⟩ := hN p hp_t
      obtain ⟨_, hq_lo, _, hq_abs⟩ := hN q hq_t
      obtain ⟨_, hd_lo, hd_hi, _⟩ := hN d hd_t
      have hp_z : |p 2| = p 2 := abs_of_nonneg (by linarith)
      have hq_z : |q 2| = q 2 := abs_of_nonneg (by linarith)
      have hr_p : r2D p = p 2 := by dsimp only [r2D]; rw [hp_z, max_eq_right hp_abs]
      have hr_q : r2D q = q 2 := by dsimp only [r2D]; rw [hq_z, max_eq_right hq_abs]
      constructor
      · rintro ⟨hp2, hq2⟩
        refine ⟨hSeg_bdry r₂ hp2 hq2, ?_⟩
        have hpz : p 2 = r₂ := hr_p.symm.trans hp2
        have hqz : q 2 = r₂ := hr_q.symm.trans hq2
        rw [hpz, hqz] at hdet_pqd ⊢
        have hprod : 0 < (p 0 - q 0) * (r₂ - d 2) := by linear_combination hdet_pqd
        have hpx : 0 < p 0 - q 0 := hPos_of_mul hprod (by linarith)
        rw [show (p 0 - 2) * r₂ - r₂ * (q 0 - 2) = r₂ * (p 0 - q 0) by ring]
        exact mul_pos hr₂_pos hpx
      · rintro ⟨hp1, hq1⟩
        refine ⟨hSeg_bdry r₁ hp1 hq1, ?_⟩
        have hpz : p 2 = r₁ := hr_p.symm.trans hp1
        have hqz : q 2 = r₁ := hr_q.symm.trans hq1
        rw [hpz, hqz] at hdet_pqd ⊢
        have hprod : 0 < (q 0 - p 0) * (d 2 - r₁) := by linear_combination hdet_pqd
        have hqx : 0 < q 0 - p 0 := hPos_of_mul hprod (by linarith)
        rw [show (p 0 - 2) * r₁ - r₁ * (q 0 - 2) = -(r₁ * (q 0 - p 0)) by ring]
        exact neg_lt_zero.mpr (mul_pos hr₁ hqx)
    · obtain ⟨_, hp_lo, _, hp_abs⟩ := hW p hp_t
      obtain ⟨_, hq_lo, _, hq_abs⟩ := hW q hq_t
      obtain ⟨_, hd_lo, hd_hi, _⟩ := hW d hd_t
      have hr_p : r2D p = 2 - p 0 := by
        dsimp only [r2D]; rw [abs_sub_comm, abs_of_nonneg (by linarith), max_eq_left hp_abs]
      have hr_q : r2D q = 2 - q 0 := by
        dsimp only [r2D]; rw [abs_sub_comm, abs_of_nonneg (by linarith), max_eq_left hq_abs]
      constructor
      · rintro ⟨hp2, hq2⟩
        refine ⟨hSeg_bdry r₂ hp2 hq2, ?_⟩
        have hp0 : p 0 = 2 - r₂ := by linarith
        have hq0 : q 0 = 2 - r₂ := by linarith
        rw [hp0, hq0] at hdet_pqd ⊢
        have hprod : 0 < (p 2 - q 2) * (r₂ - (2 - d 0)) := by linear_combination hdet_pqd
        have hpz : 0 < p 2 - q 2 := hPos_of_mul hprod (by linarith)
        rw [show (2 - r₂ - 2) * q 2 - p 2 * (2 - r₂ - 2) = r₂ * (p 2 - q 2) by ring]
        exact mul_pos hr₂_pos hpz
      · rintro ⟨hp1, hq1⟩
        refine ⟨hSeg_bdry r₁ hp1 hq1, ?_⟩
        have hp0 : p 0 = 2 - r₁ := by linarith
        have hq0 : q 0 = 2 - r₁ := by linarith
        rw [hp0, hq0] at hdet_pqd ⊢
        have hprod : 0 < (q 2 - p 2) * ((2 - d 0) - r₁) := by linear_combination hdet_pqd
        have hqz : 0 < q 2 - p 2 := hPos_of_mul hprod (by linarith)
        rw [show (2 - r₁ - 2) * q 2 - p 2 * (2 - r₁ - 2) = -(r₁ * (q 2 - p 2)) by ring]
        exact neg_lt_zero.mpr (mul_pos hr₁ hqz)
    · obtain ⟨_, hp_lo, _, hp_abs⟩ := hS p hp_t
      obtain ⟨_, hq_lo, _, hq_abs⟩ := hS q hq_t
      obtain ⟨_, hd_lo, hd_hi, _⟩ := hS d hd_t
      have hp_z : |p 2| = -p 2 := abs_of_nonpos (by linarith)
      have hq_z : |q 2| = -q 2 := abs_of_nonpos (by linarith)
      have hr_p : r2D p = -p 2 := by dsimp only [r2D]; rw [hp_z, max_eq_right hp_abs]
      have hr_q : r2D q = -q 2 := by dsimp only [r2D]; rw [hq_z, max_eq_right hq_abs]
      constructor
      · rintro ⟨hp2, hq2⟩
        refine ⟨hSeg_bdry r₂ hp2 hq2, ?_⟩
        have hpz : p 2 = -r₂ := by linarith
        have hqz : q 2 = -r₂ := by linarith
        rw [hpz, hqz] at hdet_pqd ⊢
        have hprod : 0 < (q 0 - p 0) * (r₂ - -d 2) := by linear_combination hdet_pqd
        have hqx : 0 < q 0 - p 0 := hPos_of_mul hprod (by linarith)
        rw [show (p 0 - 2) * -r₂ - -r₂ * (q 0 - 2) = r₂ * (q 0 - p 0) by ring]
        exact mul_pos hr₂_pos hqx
      · rintro ⟨hp1, hq1⟩
        refine ⟨hSeg_bdry r₁ hp1 hq1, ?_⟩
        have hpz : p 2 = -r₁ := by linarith
        have hqz : q 2 = -r₁ := by linarith
        rw [hpz, hqz] at hdet_pqd ⊢
        have hprod : 0 < (p 0 - q 0) * (-d 2 - r₁) := by linear_combination hdet_pqd
        have hpx : 0 < p 0 - q 0 := hPos_of_mul hprod (by linarith)
        rw [show (p 0 - 2) * -r₁ - -r₁ * (q 0 - 2) = -(r₁ * (p 0 - q 0)) by ring]
        exact neg_lt_zero.mpr (mul_pos hr₁ hpx)

  have hBdryMidpointMatch : ∀ e : R3 × R3, e ∈ annBdryEdges S →
      r2D e.2 = r2D e.1 := by
    intro e he
    have he_dir : e ∈ annDirEdges S := by
      unfold annBdryEdges at he
      exact (List.mem_filter.mp he).1
    unfold annDirEdges at he_dir
    rw [List.mem_flatMap] at he_dir
    rcases he_dir with ⟨t, ht, he_t⟩
    have hmem : e.1 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧ e.2 ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
      rcases he_t with rfl | rfl | rfl <;> simp
    have he1_t : e.1 ∈ annTriSet t := subset_convexHull ℝ _ hmem.1
    have he2_t : e.2 ∈ annTriSet t := subset_convexHull ℝ _ hmem.2
    obtain ⟨c₀, c₂, cc, hAff⟩ := hQuad_aff (hQuad_S t ht)
    let m : R3 := (1 / 2 : ℝ) • e.1 + (1 / 2 : ℝ) • e.2
    have hm_seg : m ∈ segment ℝ e.1 e.2 :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hm_t : m ∈ annTriSet t :=
      convex_convexHull ℝ _ he1_t he2_t (by norm_num) (by norm_num) (by norm_num)
    have he1_bc : e.1 ∈ planarFrameBdry 0 r₁ ∪ planarFrameBdry 0 r₂ := by
      rw [← hBdry_S]; exact ⟨e, he, left_mem_segment ℝ e.1 e.2⟩
    have he2_bc : e.2 ∈ planarFrameBdry 0 r₁ ∪ planarFrameBdry 0 r₂ := by
      rw [← hBdry_S]; exact ⟨e, he, right_mem_segment ℝ e.1 e.2⟩
    have hm_bc : m ∈ planarFrameBdry 0 r₁ ∪ planarFrameBdry 0 r₂ := by
      rw [← hBdry_S]; exact ⟨e, he, hm_seg⟩
    have hr1_aff := (hAff e.1 he1_t).2.1
    have hr2_aff := (hAff e.2 he2_t).2.1
    have hrm_aff := (hAff m hm_t).2.1
    have hrm_avg : r2D m = (r2D e.1 + r2D e.2) / 2 := by
      rw [hrm_aff, hr1_aff, hr2_aff]
      dsimp only [m]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have he1_or : r2D e.1 = r₁ ∨ r2D e.1 = r₂ := by
      rcases he1_bc with h | h; exact Or.inl h.1; exact Or.inr h.1
    have he2_or : r2D e.2 = r₁ ∨ r2D e.2 = r₂ := by
      rcases he2_bc with h | h; exact Or.inl h.1; exact Or.inr h.1
    have hm_or : r2D m = r₁ ∨ r2D m = r₂ := by
      rcases hm_bc with h | h; exact Or.inl h.1; exact Or.inr h.1
    rcases he1_or with h1 | h1 <;> rcases he2_or with h2 | h2 <;>
      rcases hm_or with hm_r | hm_r <;> linarith

  have hEdges_S : ∀ e ∈ annDirEdges S,
      ((r2D e.1 = r₂ ∧ r2D e.2 = r₂) ↔ (e ∈ annBdryEdges S ∧ r2D e.1 = r₂)) ∧
      (r2D e.1 = r₂ → e ∈ annBdryEdges S →
        segment ℝ e.1 e.2 ⊆ planarFrameBdry 0 r₂ ∧
        0 < (e.1 0 - 2) * e.2 2 - e.1 2 * (e.2 0 - 2)) ∧
      ((r2D e.1 = r₁ ∧ r2D e.2 = r₁) ↔ (e ∈ annBdryEdges S ∧ r2D e.1 = r₁)) ∧
      (r2D e.1 = r₁ → e ∈ annBdryEdges S →
        segment ℝ e.1 e.2 ⊆ planarFrameBdry 0 r₁ ∧
        (e.1 0 - 2) * e.2 2 - e.1 2 * (e.2 0 - 2) < 0) := by
    intro e he
    have hMem_bdry : ∀ d : R3 × R3,
        d ∈ annBdryEdges S ↔ d ∈ annDirEdges S ∧ (d.2, d.1) ∉ annDirEdges S := by
      intro d; unfold annBdryEdges; simp [List.mem_filter]
    refine ⟨?_, ?_, ?_, ?_⟩
    · constructor
      · rintro ⟨hr1, hr2⟩
        have hpos := ((hSameEnd e.1 e.2 he).1 ⟨hr1, hr2⟩).2
        refine ⟨(hMem_bdry e).mpr ⟨he, fun hrev => ?_⟩, hr1⟩
        have hpos_rev := ((hSameEnd e.2 e.1 hrev).1 ⟨hr2, hr1⟩).2
        linarith
      · rintro ⟨he_b, hr1⟩
        exact ⟨hr1, (hBdryMidpointMatch e he_b).trans hr1⟩
    · intro hr1 he_b
      exact (hSameEnd e.1 e.2 he).1 ⟨hr1, (hBdryMidpointMatch e he_b).trans hr1⟩
    · constructor
      · rintro ⟨hr1, hr2⟩
        have hneg := ((hSameEnd e.1 e.2 he).2 ⟨hr1, hr2⟩).2
        refine ⟨(hMem_bdry e).mpr ⟨he, fun hrev => ?_⟩, hr1⟩
        have hneg_rev := ((hSameEnd e.2 e.1 hrev).2 ⟨hr2, hr1⟩).2
        linarith
      · rintro ⟨he_b, hr1⟩
        exact ⟨hr1, (hBdryMidpointMatch e he_b).trans hr1⟩
    · intro hr1 he_b
      exact (hSameEnd e.1 e.2 he).2 ⟨hr1, (hBdryMidpointMatch e he_b).trans hr1⟩

  exact ⟨hPreconn_frame, S, hS_ne, hOri_S, hCarr_S, hBdry_S, hPlanes_S,
    hDet_S, hQuad_S, hEdges_S, hRoots_S⟩


theorem csus_sc_bdry_stellar_subdivision : ∀ (S : List AnnTri3) (ws : List R3),
      IsOrientedTriSurf2 S →
      (∀ t ∈ S, t.1 1 = 0 ∧ t.2.1 1 = 0 ∧ t.2.2 1 = 0) →
      (∀ t ∈ S, 0 < (t.2.1 0 - t.1 0) * (t.2.2 2 - t.1 2) - (t.2.1 2 - t.1 2) * (t.2.2 0 - t.1 0)) →
      (∀ w ∈ ws, w ∈ annBdryCarrier S) →
      ∃ S' : List AnnTri3,
        (S ≠ [] → S' ≠ []) ∧
        IsOrientedTriSurf2 S' ∧
        annSurfCarrier S' = annSurfCarrier S ∧
        annBdryCarrier S' = annBdryCarrier S ∧
        (∀ t' ∈ S', t'.1 1 = 0 ∧ t'.2.1 1 = 0 ∧ t'.2.2 1 = 0) ∧
        (∀ t' ∈ S', 0 < (t'.2.1 0 - t'.1 0) * (t'.2.2 2 - t'.1 2) - (t'.2.1 2 - t'.1 2) * (t'.2.2 0 - t'.1 0)) ∧
        (∀ t' ∈ S', ∃ t ∈ S, annTriSet t' ⊆ annTriSet t) ∧
        (∀ v : R3, v ∈ annSurfVerts S' ↔ v ∈ annSurfVerts S ∨ v ∈ ws) ∧
        (∀ e' ∈ annBdryEdges S', ∃ e ∈ annBdryEdges S,
          segment ℝ e'.1 e'.2 ⊆ segment ℝ e.1 e.2 ∧
          ∃ α₁ α₂ : ℝ, 0 ≤ α₁ ∧ α₁ < α₂ ∧ α₂ ≤ 1 ∧
            e'.1 = (1 - α₁) • e.1 + α₁ • e.2 ∧
            e'.2 = (1 - α₂) • e.1 + α₂ • e.2) :=
by
  classical
  
  
  
  let barySet : R3 → R3 → R3 → Set R3 → Set R3 := fun p₀ p₁ p₂ Z =>
    {z : R3 | ∃ w₀ w₁ w₂ : ℝ,
      0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
      (0 < w₀ → p₀ ∈ Z) ∧ (0 < w₁ → p₁ ∈ Z) ∧ (0 < w₂ → p₂ ∈ Z) ∧
      z = w₀ • p₀ + w₁ • p₁ + w₂ • p₂}

  have hSub_bary : ∀ (p₀ p₁ p₂ : R3) (Z : Set R3),
      Z ⊆ {p₀, p₁, p₂} → convexHull ℝ Z ⊆ barySet p₀ p₁ p₂ Z := by
    intro p₀ p₁ p₂ Z hZ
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

  have hBary_sub : ∀ (p₀ p₁ p₂ : R3) (Z : Set R3),
      barySet p₀ p₁ p₂ Z ⊆ convexHull ℝ Z := by
    rintro p₀ p₁ p₂ Z _ ⟨w₀, w₁, w₂, hw0, hw1, hw2, hw_sum, hp0Z, hp1Z, hp2Z, rfl⟩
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

  have hNotCollinearOfDet : ∀ (p₀ p₁ p₂ : R3),
      0 < (p₁ 0 - p₀ 0) * (p₂ 2 - p₀ 2) - (p₁ 2 - p₀ 2) * (p₂ 0 - p₀ 0) →
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) := by
    intro p₀ p₁ p₂ hdet hcol
    rw [collinear_iff_of_mem (Set.mem_insert p₀ _)] at hcol
    rcases hcol with ⟨v, hv⟩
    obtain ⟨r₁, hr₁⟩ := hv p₁ (by simp)
    obtain ⟨r₂, hr₂⟩ := hv p₂ (by simp)
    have h10 : p₁ 0 = r₁ * v 0 + p₀ 0 := by
      have := congr_arg (fun x : R3 => x 0) hr₁
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
    have h12 : p₁ 2 = r₁ * v 2 + p₀ 2 := by
      have := congr_arg (fun x : R3 => x 2) hr₁
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
    have h20 : p₂ 0 = r₂ * v 0 + p₀ 0 := by
      have := congr_arg (fun x : R3 => x 0) hr₂
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
    have h22 : p₂ 2 = r₂ * v 2 + p₀ 2 := by
      have := congr_arg (fun x : R3 => x 2) hr₂
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
    have hzero : (p₁ 0 - p₀ 0) * (p₂ 2 - p₀ 2) - (p₁ 2 - p₀ 2) * (p₂ 0 - p₀ 0) = 0 := by
      rw [h10, h12, h20, h22]; ring
    linarith

  have hGeom : ∀ (a b d w : R3) (lam : ℝ),
      a 1 = 0 → b 1 = 0 → d 1 = 0 →
      0 < (b 0 - a 0) * (d 2 - a 2) - (b 2 - a 2) * (d 0 - a 0) →
      0 < lam → lam < 1 → w = (1 - lam) • a + lam • b →
      w 1 = 0 ∧
      0 < (w 0 - a 0) * (d 2 - a 2) - (w 2 - a 2) * (d 0 - a 0) ∧
      0 < (b 0 - w 0) * (d 2 - w 2) - (b 2 - w 2) * (d 0 - w 0) ∧
      ¬ Collinear ℝ ({a, w, d} : Set R3) ∧
      ¬ Collinear ℝ ({w, b, d} : Set R3) ∧
      segment ℝ a w ⊆ segment ℝ a b ∧
      segment ℝ w b ⊆ segment ℝ a b ∧
      segment ℝ a b = segment ℝ a w ∪ segment ℝ w b ∧
      annTriSet (a, w, d) ⊆ annTriSet (a, b, d) ∧
      annTriSet (w, b, d) ⊆ annTriSet (a, b, d) ∧
      annTriSet (a, b, d) = annTriSet (a, w, d) ∪ annTriSet (w, b, d) ∧
      annTriSet (a, w, d) ∩ annTriSet (w, b, d) =
        convexHull ℝ (({a, w, d} : Set R3) ∩ {w, b, d}) ∧
      (∀ t : AnnTri3,
        ¬ (a ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧ b ∈ ({t.1, t.2.1, t.2.2} : Set R3)) →
        annTriSet (a, b, d) ∩ annTriSet t =
          convexHull ℝ (({a, b, d} : Set R3) ∩ {t.1, t.2.1, t.2.2}) →
        annTriSet (a, w, d) ∩ annTriSet t =
          convexHull ℝ (({a, w, d} : Set R3) ∩ {t.1, t.2.1, t.2.2}) ∧
        annTriSet (w, b, d) ∩ annTriSet t =
          convexHull ℝ (({w, b, d} : Set R3) ∩ {t.1, t.2.1, t.2.2})) := by
    intro a b d w lam ha1 hb1 hd1 hDet hlam0 hlam1 hw
    have hw0 : w 0 = (1 - lam) * a 0 + lam * b 0 := by
      have := congr_arg (fun x : R3 => x 0) hw
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
    have hw1 : w 1 = 0 := by
      have := congr_arg (fun x : R3 => x 1) hw
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha1, hb1] at this
      exact this
    have hw2 : w 2 = (1 - lam) * a 2 + lam * b 2 := by
      have := congr_arg (fun x : R3 => x 2) hw
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
    have hDet1 : 0 < (w 0 - a 0) * (d 2 - a 2) - (w 2 - a 2) * (d 0 - a 0) := by
      have hEq : (w 0 - a 0) * (d 2 - a 2) - (w 2 - a 2) * (d 0 - a 0) =
          lam * ((b 0 - a 0) * (d 2 - a 2) - (b 2 - a 2) * (d 0 - a 0)) := by
        rw [hw0, hw2]; ring
      rw [hEq]; exact mul_pos hlam0 hDet
    have hDet2 : 0 < (b 0 - w 0) * (d 2 - w 2) - (b 2 - w 2) * (d 0 - w 0) := by
      have hEq : (b 0 - w 0) * (d 2 - w 2) - (b 2 - w 2) * (d 0 - w 0) =
          (1 - lam) * ((b 0 - a 0) * (d 2 - a 2) - (b 2 - a 2) * (d 0 - a 0)) := by
        rw [hw0, hw2]; ring
      rw [hEq]; exact mul_pos (sub_pos.mpr hlam1) hDet
    have hNC1 : ¬ Collinear ℝ ({a, w, d} : Set R3) := hNotCollinearOfDet a w d hDet1
    have hNC2 : ¬ Collinear ℝ ({w, b, d} : Set R3) := hNotCollinearOfDet w b d hDet2
    have hw_seg : w ∈ segment ℝ a b :=
      ⟨1 - lam, lam, by linarith, le_of_lt hlam0, by ring, hw.symm⟩
    have hSeg1 : segment ℝ a w ⊆ segment ℝ a b := by
      rintro z ⟨c₁, c₂, hc1, hc2, hcsum, rfl⟩
      refine ⟨c₁ + c₂ * (1 - lam), c₂ * lam, by nlinarith, by positivity, by nlinarith, ?_⟩
      rw [hw]; module
    have hSeg2 : segment ℝ w b ⊆ segment ℝ a b := by
      rintro z ⟨c₁, c₂, hc1, hc2, hcsum, rfl⟩
      refine ⟨c₁ * (1 - lam), c₁ * lam + c₂, by nlinarith, by nlinarith, by nlinarith, ?_⟩
      rw [hw]; module
    have hSegEq : segment ℝ a b = segment ℝ a w ∪ segment ℝ w b := by
      refine Set.Subset.antisymm ?_ (Set.union_subset hSeg1 hSeg2)
      rintro y ⟨α, β, hα, hβ, hsum, rfl⟩
      have hlam_ne : lam ≠ 0 := ne_of_gt hlam0
      have h1lam_pos : 0 < 1 - lam := sub_pos.mpr hlam1
      have h1lam_ne : 1 - lam ≠ 0 := ne_of_gt h1lam_pos
      rcases le_or_gt β lam with hle | hgt
      · left
        let θ : ℝ := β / lam
        have hθ0 : 0 ≤ θ := div_nonneg hβ (le_of_lt hlam0)
        have hθ1 : θ ≤ 1 := (div_le_one hlam0).mpr hle
        refine ⟨1 - θ, θ, by linarith, hθ0, by ring, ?_⟩
        rw [hw]
        have hθlam : θ * lam = β := div_mul_cancel₀ β hlam_ne
        have hα_eq : 1 - β = α := by linarith
        calc (1 - θ) • a + θ • ((1 - lam) • a + lam • b)
            = (1 - θ * lam) • a + (θ * lam) • b := by module
          _ = α • a + β • b := by rw [hθlam, hα_eq]
      · right
        let θ : ℝ := (β - lam) / (1 - lam)
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (le_of_lt h1lam_pos)
        have hθ1 : θ ≤ 1 := (div_le_one h1lam_pos).mpr (by linarith)
        refine ⟨1 - θ, θ, by linarith, hθ0, by ring, ?_⟩
        rw [hw]
        have h1θ : (1 - θ) * (1 - lam) = α := by
          dsimp [θ]
          calc (1 - (β - lam) / (1 - lam)) * (1 - lam)
              = (1 - lam) - ((β - lam) / (1 - lam)) * (1 - lam) := by ring
            _ = (1 - lam) - (β - lam) := by rw [div_mul_cancel₀ _ h1lam_ne]
            _ = α := by linarith
        have h2θ : (1 - θ) * lam + θ = β := by
          have h_id : (1 - θ) * (1 - lam) + ((1 - θ) * lam + θ) = 1 := by ring
          linarith
        calc (1 - θ) • ((1 - lam) • a + lam • b) + θ • b
            = ((1 - θ) * (1 - lam)) • a + ((1 - θ) * lam + θ) • b := by module
          _ = α • a + β • b := by rw [h1θ, h2θ]
    have hCramer : ∀ {γa γb γd γa' γb' γd' : ℝ},
        γa + γb + γd = 1 → γa' + γb' + γd' = 1 →
        γa • a + γb • b + γd • d = γa' • a + γb' • b + γd' • d →
        γa = γa' ∧ γb = γb' ∧ γd = γd' := by
      intro γa γb γd γa' γb' γd' hs hs' hvec
      have h0 : γa * a 0 + γb * b 0 + γd * d 0 = γa' * a 0 + γb' * b 0 + γd' * d 0 := by
        have := congr_arg (fun x : R3 => x 0) hvec
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
      have h2 : γa * a 2 + γb * b 2 + γd * d 2 = γa' * a 2 + γb' * b 2 + γd' * d 2 := by
        have := congr_arg (fun x : R3 => x 2) hvec
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
      have e0 : (γb - γb') * (b 0 - a 0) + (γd - γd') * (d 0 - a 0) = 0 := by
        linear_combination h0 - a 0 * hs + a 0 * hs'
      have e2 : (γb - γb') * (b 2 - a 2) + (γd - γd') * (d 2 - a 2) = 0 := by
        linear_combination h2 - a 2 * hs + a 2 * hs'
      have hb_det : (γb - γb') * ((b 0 - a 0) * (d 2 - a 2) - (b 2 - a 2) * (d 0 - a 0)) = 0 := by
        linear_combination (d 2 - a 2) * e0 - (d 0 - a 0) * e2
      have hd_det : (γd - γd') * ((b 0 - a 0) * (d 2 - a 2) - (b 2 - a 2) * (d 0 - a 0)) = 0 := by
        linear_combination (b 0 - a 0) * e2 - (b 2 - a 2) * e0
      have hdet_ne : (b 0 - a 0) * (d 2 - a 2) - (b 2 - a 2) * (d 0 - a 0) ≠ 0 := ne_of_gt hDet
      have hb_eq : γb = γb' := sub_eq_zero.mp ((mul_eq_zero.mp hb_det).resolve_right hdet_ne)
      have hd_eq : γd = γd' := sub_eq_zero.mp ((mul_eq_zero.mp hd_det).resolve_right hdet_ne)
      exact ⟨by linarith, hb_eq, hd_eq⟩
    have hw_tri : w ∈ annTriSet (a, b, d) := by
      refine hBary_sub a b d {a, b, d} ⟨1 - lam, lam, 0, by linarith, le_of_lt hlam0, le_rfl,
        by ring, fun _ => by simp, fun _ => by simp, fun h => absurd h (lt_irrefl 0), ?_⟩
      simp [hw]
    have hTri1 : annTriSet (a, w, d) ⊆ annTriSet (a, b, d) := by
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro z (rfl | rfl | rfl)
      · exact subset_convexHull ℝ _ (by simp)
      · exact hw_tri
      · exact subset_convexHull ℝ _ (by simp)
    have hTri2 : annTriSet (w, b, d) ⊆ annTriSet (a, b, d) := by
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro z (rfl | rfl | rfl)
      · exact hw_tri
      · exact subset_convexHull ℝ _ (by simp)
      · exact subset_convexHull ℝ _ (by simp)
    have hTriEq : annTriSet (a, b, d) = annTriSet (a, w, d) ∪ annTriSet (w, b, d) := by
      refine Set.Subset.antisymm ?_ (Set.union_subset hTri1 hTri2)
      intro y hy
      obtain ⟨γa, γb, γd, hγa, hγb, hγd, hγ_sum, _, _, _, rfl⟩ :=
        hSub_bary a b d {a, b, d} Set.Subset.rfl hy
      have hlam_ne : lam ≠ 0 := ne_of_gt hlam0
      have h1lam_pos : 0 < 1 - lam := sub_pos.mpr hlam1
      have h1lam_ne : 1 - lam ≠ 0 := ne_of_gt h1lam_pos
      rcases le_or_gt (γb * (1 - lam)) (γa * lam) with hle | hgt
      · left
        let α₁ : ℝ := (γa * lam - γb * (1 - lam)) / lam
        let α₂ : ℝ := γb / lam
        refine hBary_sub a w d {a, w, d}
          ⟨α₁, α₂, γd, div_nonneg (by linarith) (le_of_lt hlam0),
            div_nonneg hγb (le_of_lt hlam0), hγd,
            by dsimp [α₁, α₂]; field_simp; nlinarith,
            fun _ => by simp, fun _ => by simp, fun _ => by simp, ?_⟩
        have h1 : α₁ + α₂ * (1 - lam) = γa := by dsimp [α₁, α₂]; field_simp; ring
        have h2 : α₂ * lam = γb := div_mul_cancel₀ γb hlam_ne
        symm
        calc α₁ • a + α₂ • w + γd • d
            = (α₁ + α₂ * (1 - lam)) • a + (α₂ * lam) • b + γd • d := by rw [hw]; module
          _ = γa • a + γb • b + γd • d := by rw [h1, h2]
      · right
        let β₁ : ℝ := γa / (1 - lam)
        let β₂ : ℝ := (γb * (1 - lam) - γa * lam) / (1 - lam)
        refine hBary_sub w b d {w, b, d}
          ⟨β₁, β₂, γd, div_nonneg hγa (le_of_lt h1lam_pos),
            div_nonneg (by linarith) (le_of_lt h1lam_pos), hγd,
            by dsimp [β₁, β₂]; field_simp; nlinarith,
            fun _ => by simp, fun _ => by simp, fun _ => by simp, ?_⟩
        have h1 : β₁ * (1 - lam) = γa := div_mul_cancel₀ γa h1lam_ne
        have h2 : β₁ * lam + β₂ = γb := by dsimp [β₁, β₂]; field_simp; ring
        symm
        calc β₁ • w + β₂ • b + γd • d
            = (β₁ * (1 - lam)) • a + (β₁ * lam + β₂) • b + γd • d := by rw [hw]; module
          _ = γa • a + γb • b + γd • d := by rw [h1, h2]
    have hSibInter : annTriSet (a, w, d) ∩ annTriSet (w, b, d) =
        convexHull ℝ (({a, w, d} : Set R3) ∩ {w, b, d}) := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro y ⟨hy1, hy2⟩
        obtain ⟨α₁, α₂, α₃, hα1, hα2, hα3, hα_sum, _, _, _, hya⟩ :=
          hSub_bary a w d {a, w, d} Set.Subset.rfl hy1
        obtain ⟨β₁, β₂, β₃, hβ1, hβ2, hβ3, hβ_sum, _, _, _, hyb⟩ :=
          hSub_bary w b d {w, b, d} Set.Subset.rfl hy2
        have hVecEq : (α₁ + α₂ * (1 - lam)) • a + (α₂ * lam) • b + α₃ • d =
            (β₁ * (1 - lam)) • a + (β₁ * lam + β₂) • b + β₃ • d := by
          calc (α₁ + α₂ * (1 - lam)) • a + (α₂ * lam) • b + α₃ • d
              = α₁ • a + α₂ • w + α₃ • d := by rw [hw]; module
            _ = y := hya.symm
            _ = β₁ • w + β₂ • b + β₃ • d := hyb
            _ = (β₁ * (1 - lam)) • a + (β₁ * lam + β₂) • b + β₃ • d := by rw [hw]; module
        obtain ⟨hc1, hc2, _⟩ := hCramer (by linarith) (by linarith) hVecEq
        have hlin : lam * α₁ + (1 - lam) * β₂ = 0 := by
          linear_combination lam * hc1 - (1 - lam) * hc2
        have hα1_zero : α₁ = 0 := by nlinarith
        exact hBary_sub a w d (({a, w, d} : Set R3) ∩ {w, b, d})
          ⟨α₁, α₂, α₃, hα1, hα2, hα3, hα_sum,
            fun hpos => absurd (hα1_zero ▸ hpos) (lt_irrefl 0),
            fun _ => by simp, fun _ => by simp, hya⟩
      · exact convexHull_min
          (fun z hz => ⟨subset_convexHull ℝ _ hz.1, subset_convexHull ℝ _ hz.2⟩)
          ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _))
    have hNonSib : ∀ t : AnnTri3,
        ¬ (a ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧ b ∈ ({t.1, t.2.1, t.2.2} : Set R3)) →
        annTriSet (a, b, d) ∩ annTriSet t =
          convexHull ℝ (({a, b, d} : Set R3) ∩ {t.1, t.2.1, t.2.2}) →
        annTriSet (a, w, d) ∩ annTriSet t =
          convexHull ℝ (({a, w, d} : Set R3) ∩ {t.1, t.2.1, t.2.2}) ∧
        annTriSet (w, b, d) ∩ annTriSet t =
          convexHull ℝ (({w, b, d} : Set R3) ∩ {t.1, t.2.1, t.2.2}) := by
      intro t hab_not hInter
      let Vt : Set R3 := {t.1, t.2.1, t.2.2}
      constructor
      · refine Set.Subset.antisymm ?_
          (convexHull_min (fun z hz => ⟨subset_convexHull ℝ _ hz.1, subset_convexHull ℝ _ hz.2⟩)
            ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _)))
        rintro y ⟨hy_awd, hy_t⟩
        have hy_abd_t : y ∈ convexHull ℝ (({a, b, d} : Set R3) ∩ Vt) := by
          rw [← hInter]; exact ⟨hTri1 hy_awd, hy_t⟩
        obtain ⟨γa, γb, γd, _, _, _, hγ_sum, hγa_mem, hγb_mem, hγd_mem, hy_γ⟩ :=
          hSub_bary a b d (({a, b, d} : Set R3) ∩ Vt) Set.inter_subset_left hy_abd_t
        obtain ⟨α₁, α₂, α₃, hα1, hα2, hα3, hα_sum, _, _, _, hy_α⟩ :=
          hSub_bary a w d {a, w, d} Set.Subset.rfl hy_awd
        have hVecEq : γa • a + γb • b + γd • d =
            (α₁ + α₂ * (1 - lam)) • a + (α₂ * lam) • b + α₃ • d := by
          calc γa • a + γb • b + γd • d = y := hy_γ.symm
            _ = α₁ • a + α₂ • w + α₃ • d := hy_α
            _ = (α₁ + α₂ * (1 - lam)) • a + (α₂ * lam) • b + α₃ • d := by rw [hw]; module
        obtain ⟨hc_a, hc_b, hc_d⟩ := hCramer hγ_sum (by linarith) hVecEq
        refine hBary_sub a w d (({a, w, d} : Set R3) ∩ Vt)
          ⟨α₁, α₂, α₃, hα1, hα2, hα3, hα_sum, ?_, ?_, ?_, hy_α⟩
        · intro hpos
          have hγa_pos : 0 < γa := by nlinarith
          exact ⟨by simp, (hγa_mem hγa_pos).2⟩
        · intro hpos
          exfalso
          have hγa_pos : 0 < γa := by nlinarith
          have hγb_pos : 0 < γb := by nlinarith
          exact hab_not ⟨(hγa_mem hγa_pos).2, (hγb_mem hγb_pos).2⟩
        · intro hpos
          have hγd_pos : 0 < γd := by linarith
          exact ⟨by simp, (hγd_mem hγd_pos).2⟩
      · refine Set.Subset.antisymm ?_
          (convexHull_min (fun z hz => ⟨subset_convexHull ℝ _ hz.1, subset_convexHull ℝ _ hz.2⟩)
            ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _)))
        rintro y ⟨hy_wbd, hy_t⟩
        have hy_abd_t : y ∈ convexHull ℝ (({a, b, d} : Set R3) ∩ Vt) := by
          rw [← hInter]; exact ⟨hTri2 hy_wbd, hy_t⟩
        obtain ⟨γa, γb, γd, _, _, _, hγ_sum, hγa_mem, hγb_mem, hγd_mem, hy_γ⟩ :=
          hSub_bary a b d (({a, b, d} : Set R3) ∩ Vt) Set.inter_subset_left hy_abd_t
        obtain ⟨β₁, β₂, β₃, hβ1, hβ2, hβ3, hβ_sum, _, _, _, hy_β⟩ :=
          hSub_bary w b d {w, b, d} Set.Subset.rfl hy_wbd
        have hVecEq : γa • a + γb • b + γd • d =
            (β₁ * (1 - lam)) • a + (β₁ * lam + β₂) • b + β₃ • d := by
          calc γa • a + γb • b + γd • d = y := hy_γ.symm
            _ = β₁ • w + β₂ • b + β₃ • d := hy_β
            _ = (β₁ * (1 - lam)) • a + (β₁ * lam + β₂) • b + β₃ • d := by rw [hw]; module
        obtain ⟨hc_a, hc_b, hc_d⟩ := hCramer hγ_sum (by linarith) hVecEq
        refine hBary_sub w b d (({w, b, d} : Set R3) ∩ Vt)
          ⟨β₁, β₂, β₃, hβ1, hβ2, hβ3, hβ_sum, ?_, ?_, ?_, hy_β⟩
        · intro hpos
          exfalso
          have hγa_pos : 0 < γa := by nlinarith
          have hγb_pos : 0 < γb := by nlinarith
          exact hab_not ⟨(hγa_mem hγa_pos).2, (hγb_mem hγb_pos).2⟩
        · intro hpos
          have hγb_pos : 0 < γb := by nlinarith
          exact ⟨by simp, (hγb_mem hγb_pos).2⟩
        · intro hpos
          have hγd_pos : 0 < γd := by linarith
          exact ⟨by simp, (hγd_mem hγd_pos).2⟩
    exact ⟨hw1, hDet1, hDet2, hNC1, hNC2, hSeg1, hSeg2, hSegEq,
      hTri1, hTri2, hTriEq, hSibInter, hNonSib⟩

  
  
  
  let openChain : List R3 → List (R3 × R3) := fun us => List.zip us us.tail
  let cycArrows : List R3 → List (R3 × R3) := fun us =>
    (List.finRange us.length).map fun i =>
      (us[i.val]'i.isLt,
       us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
  let openArrows : List R3 → List (R3 × R3) := fun us =>
    (List.finRange (us.length - 1)).map fun i =>
      (us[i.val]'(by omega), us[i.val + 1]'(by omega))

  have hOpenEq : ∀ us : List R3, openArrows us = openChain us := by
    intro us
    refine List.ext_getElem ?_ ?_
    · simp [openArrows, openChain]
    · intro k hk1 hk2
      simp [openArrows, openChain]

  have hHead_eq_getElem : ∀ (us : List R3) (hne : us ≠ []),
      us[0]'(List.length_pos_iff.mpr hne) = us.head hne := by
    intro us hne
    rcases us with _ | ⟨x, xs⟩
    · exact absurd rfl hne
    · rfl

  have hLast_eq_getElem : ∀ (us : List R3) (hne : us ≠ []),
      us[us.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) zero_lt_one) = us.getLast hne := by
    intro us hne
    simpa using List.get_length_sub_one (Nat.sub_lt (List.length_pos_iff.mpr hne) zero_lt_one)

  have hCycEq : ∀ (us : List R3) (hne : us ≠ []),
      cycArrows us = openChain us ++ [(us.getLast hne, us.head hne)] := by
    intro us hne
    have hpos : 0 < us.length := List.length_pos_iff.mpr hne
    have hlen_oc : (openChain us).length = us.length - 1 := by
      simp [openChain]
    refine List.ext_getElem ?_ ?_
    · simp [cycArrows, hlen_oc]; omega
    · intro k hk1 hk2
      by_cases hlt : k < (openChain us).length
      · rw [List.getElem_append_left hlt]
        have hk_lt : k + 1 < us.length := by omega
        simp [cycArrows, openChain, Nat.mod_eq_of_lt hk_lt]
      · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
        have hk_eq : k = us.length - 1 := by
          simp [cycArrows] at hk1
          omega
        have hk_sub : k - (openChain us).length = 0 := by omega
        simp only [cycArrows, List.getElem_map, List.getElem_finRange, Fin.val_cast, Fin.val_mk,
          hk_sub, List.getElem_cons_zero]
        refine Prod.ext ?_ ?_
        · subst hk_eq
          exact hLast_eq_getElem us hne
        · have hmod : (k + 1) % us.length = 0 := by
            have : k + 1 = us.length := by omega
            simp [this]
          simp only [hmod]
          exact hHead_eq_getElem us hne

  have hOpenSplit : ∀ (X : List R3) (y : R3) (Z : List R3),
      openChain (X ++ y :: Z) = openChain (X ++ [y]) ++ openChain (y :: Z) := by
    intro X y Z
    induction X with
    | nil => rfl
    | cons x xs ih =>
      rcases xs with _ | ⟨x₂, xs'⟩
      · rfl
      · change (x, x₂) :: openChain ((x₂ :: xs') ++ y :: Z) =
          (x, x₂) :: openChain ((x₂ :: xs') ++ [y]) ++ openChain (y :: Z)
        rw [ih]
        exact List.cons_append.symm

  have hMemOpenOfMem : ∀ (us : List R3), 2 ≤ us.length → ∀ z ∈ us,
      ∃ p ∈ openChain us, p.1 = z ∨ p.2 = z := by
    intro us
    induction us with
    | nil => intro h; simp at h
    | cons x xs ih =>
      rcases xs with _ | ⟨y, zs⟩
      · intro h; simp at h
      · intro _ z hz
        simp only [List.mem_cons] at hz
        rcases hz with hzx | hzy | hzs
        · exact ⟨(x, y), List.mem_cons_self, Or.inl hzx.symm⟩
        · exact ⟨(x, y), List.mem_cons_self, Or.inr hzy.symm⟩
        · have hlen2 : 2 ≤ (y :: zs).length := by
            rcases zs with _ | ⟨z₀, zs'⟩
            · simp at hzs
            · simp
          obtain ⟨p, hp, hpz⟩ := ih hlen2 z (List.mem_cons_of_mem y hzs)
          exact ⟨p, List.mem_cons_of_mem (x, y) hp, hpz⟩

  have hMemOpenDecomp : ∀ (us : List R3) (p q : R3),
      (p, q) ∈ openChain us → ∃ L₁ L₂ : List R3, us = L₁ ++ p :: q :: L₂ := by
    intro us
    induction us with
    | nil => intro p q h; simp [openChain] at h
    | cons x xs ih =>
      rcases xs with _ | ⟨y, zs⟩
      · intro p q h; simp [openChain] at h
      · intro p q h
        change (p, q) ∈ (x, y) :: openChain (y :: zs) at h
        rcases List.mem_cons.mp h with heq | htail
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨[], zs, rfl⟩
        · obtain ⟨L₁, L₂, hEq⟩ := ih p q htail
          exact ⟨x :: L₁, L₂, by rw [List.cons_append, hEq]⟩

  have hFanPerm : ∀ {l₁ l₂ : List (R3 × R3)} {v : R3},
      l₁.Perm l₂ → IsValidVertexFan l₁ v → IsValidVertexFan l₂ v := by
    rintro l₁ l₂ v hPerm ⟨us, hnd, hnv, hfan⟩
    refine ⟨us, hnd, hnv, ?_⟩
    rcases hfan with ⟨h3, hp⟩ | ⟨h2, hp⟩
    · exact Or.inl ⟨h3, hPerm.symm.trans hp⟩
    · exact Or.inr ⟨h2, hPerm.symm.trans hp⟩

  have hPermSnoc : ∀ (xs : List (R3 × R3)) (p : R3 × R3),
      (xs ++ [p]).Perm (p :: xs) := by
    intro xs p
    have h := List.perm_middle (l₁ := xs) (a := p) (l₂ := [])
    rwa [List.append_nil] at h

  have hFanSplices : ∀ (a b d w : R3),
      a ≠ b → b ≠ d → d ≠ a → w ≠ a → w ≠ b → w ≠ d →
      IsValidVertexFan [(d, a), (b, d)] w ∧
      (∀ arrows_rest : List (R3 × R3),
        (∀ x y : R3, (x, y) ∈ arrows_rest → x ≠ w ∧ y ≠ w) →
        (∀ y : R3, (y, b) ∉ (b, d) :: arrows_rest) →
        IsValidVertexFan ((b, d) :: arrows_rest) a →
        IsValidVertexFan ((w, d) :: arrows_rest) a) ∧
      (∀ arrows_rest : List (R3 × R3),
        (∀ x y : R3, (x, y) ∈ arrows_rest → x ≠ w ∧ y ≠ w) →
        (∀ y : R3, (a, y) ∉ (d, a) :: arrows_rest) →
        IsValidVertexFan ((d, a) :: arrows_rest) b →
        IsValidVertexFan ((d, w) :: arrows_rest) b) ∧
      (∀ arrows_rest : List (R3 × R3),
        (∀ x y : R3, (x, y) ∈ arrows_rest → x ≠ w ∧ y ≠ w) →
        IsValidVertexFan ((a, b) :: arrows_rest) d →
        IsValidVertexFan ((a, w) :: (w, b) :: arrows_rest) d) := by
    intro a b d w hab hbd hda hwa hwb hwd
    refine ⟨?_, ?_, ?_, ?_⟩
    · 
      refine ⟨[b, d, a], ?_, ?_, Or.inr ⟨by simp, ?_⟩⟩
      · simp [hbd, hab.symm, hda]
      · simp [hwb, hwd, hwa]
      · rw [show ((List.finRange ([b, d, a].length - 1)).map _) = openArrows [b, d, a] from rfl,
            hOpenEq]
        exact List.Perm.swap (b, d) (d, a) []
    · 
      intro arrows_rest hNoW hNoInB ⟨us, hus_nd, ha_not_us, hFan⟩
      rcases hFan with ⟨hus3, hPerm⟩ | ⟨hus2, hPerm⟩
      · exfalso
        have hne : us ≠ [] := by intro h; simp [h] at hus3
        rw [show ((List.finRange us.length).map _) = cycArrows us from rfl, hCycEq us hne] at hPerm
        have hbd_in : (b, d) ∈ openChain us ++ [(us.getLast hne, us.head hne)] :=
          hPerm.subset List.mem_cons_self
        rcases List.mem_append.mp hbd_in with hbd_oc | hbd_wrap
        · obtain ⟨L₁, L₂, hus_eq⟩ := hMemOpenDecomp us b d hbd_oc
          by_cases hL1 : L₁ = []
          · subst hL1
            have hhead : us.head hne = b := by simp [hus_eq]
            have hwrap_mem : (us.getLast hne, b) ∈ openChain us ++ [(us.getLast hne, us.head hne)] := by
              rw [hhead]; exact List.mem_append_right _ List.mem_cons_self
            exact hNoInB (us.getLast hne) (hPerm.symm.subset hwrap_mem)
          · let y := L₁.getLast hL1
            have hus_eq2 : us = L₁.dropLast ++ y :: b :: d :: L₂ := by
              calc us = L₁ ++ b :: d :: L₂ := hus_eq
                _ = (L₁.dropLast ++ [y]) ++ b :: d :: L₂ := by
                    rw [List.dropLast_append_getLast hL1]
                _ = L₁.dropLast ++ y :: b :: d :: L₂ := by simp
            have hyb_oc : (y, b) ∈ openChain us := by
              rw [hus_eq2, hOpenSplit L₁.dropLast y (b :: d :: L₂)]
              exact List.mem_append_right _ List.mem_cons_self
            exact hNoInB y (hPerm.symm.subset (List.mem_append_left _ hyb_oc))
        · simp only [List.mem_singleton] at hbd_wrap
          have hlast_b : us.getLast hne = b := (Prod.mk.inj hbd_wrap).1.symm
          have hus_dl : us = us.dropLast ++ [b] := by
            rw [← hlast_b]; exact (List.dropLast_append_getLast hne).symm
          have hdl_len : 2 ≤ us.dropLast.length := by
            simp [List.length_dropLast]; omega
          have hdl_ne : us.dropLast ≠ [] := by intro h; simp [h] at hdl_len
          let y := us.dropLast.getLast hdl_ne
          have hus_eq2 : us = us.dropLast.dropLast ++ y :: b :: [] := by
            calc us = us.dropLast ++ [b] := hus_dl
              _ = (us.dropLast.dropLast ++ [y]) ++ [b] := by
                  rw [List.dropLast_append_getLast hdl_ne]
              _ = us.dropLast.dropLast ++ y :: b :: [] := by simp
          have hyb_oc : (y, b) ∈ openChain us := by
            rw [hus_eq2, hOpenSplit us.dropLast.dropLast y [b]]
            exact List.mem_append_right _ List.mem_cons_self
          exact hNoInB y (hPerm.symm.subset (List.mem_append_left _ hyb_oc))
      · rw [show ((List.finRange (us.length - 1)).map _) = openArrows us from rfl, hOpenEq] at hPerm
        have hbd_oc : (b, d) ∈ openChain us := hPerm.subset List.mem_cons_self
        obtain ⟨L₁, L₂, hus_eq⟩ := hMemOpenDecomp us b d hbd_oc
        have hL1_nil : L₁ = [] := by
          by_contra hL1
          let y := L₁.getLast hL1
          have hus_eq2 : us = L₁.dropLast ++ y :: b :: d :: L₂ := by
            calc us = L₁ ++ b :: d :: L₂ := hus_eq
              _ = (L₁.dropLast ++ [y]) ++ b :: d :: L₂ := by
                  rw [List.dropLast_append_getLast hL1]
              _ = L₁.dropLast ++ y :: b :: d :: L₂ := by simp
          have hyb_oc : (y, b) ∈ openChain us := by
            rw [hus_eq2, hOpenSplit L₁.dropLast y (b :: d :: L₂)]
            exact List.mem_append_right _ List.mem_cons_self
          exact hNoInB y (hPerm.symm.subset hyb_oc)
        subst hL1_nil
        simp only [List.nil_append] at hus_eq
        subst hus_eq
        change ((b, d) :: arrows_rest).Perm ((b, d) :: openChain (d :: L₂)) at hPerm
        have hPerm_rest : arrows_rest.Perm (openChain (d :: L₂)) := hPerm.cons_inv
        have hw_not_tail : w ∉ d :: L₂ := by
          intro hw_in
          rcases List.mem_cons.mp hw_in with rfl | hw_L2
          · exact hwd rfl
          · have hlen2 : 2 ≤ (d :: L₂).length := by
              rcases L₂ with _ | ⟨x, xs⟩
              · simp at hw_L2
              · simp
            obtain ⟨p, hp, hpw⟩ := hMemOpenOfMem (d :: L₂) hlen2 w hw_in
            have hp_rest := hPerm_rest.symm.subset hp
            rcases hpw with hp1 | hp2
            · exact (hNoW p.1 p.2 hp_rest).1 hp1
            · exact (hNoW p.1 p.2 hp_rest).2 hp2
        refine ⟨w :: d :: L₂, ?_, ?_, Or.inr ⟨by simp, ?_⟩⟩
        · exact List.nodup_cons.mpr ⟨hw_not_tail, (List.nodup_cons.mp hus_nd).2⟩
        · simp [hwa.symm, show a ∉ d :: L₂ from fun h => ha_not_us (List.mem_cons_of_mem b h)]
        · rw [show ((List.finRange ((w :: d :: L₂).length - 1)).map _) =
                openArrows (w :: d :: L₂) from rfl, hOpenEq]
          exact hPerm_rest.cons (w, d)
    · 
      intro arrows_rest hNoW hNoOutA ⟨us, hus_nd, hb_not_us, hFan⟩
      rcases hFan with ⟨hus3, hPerm⟩ | ⟨hus2, hPerm⟩
      · exfalso
        have hne : us ≠ [] := by intro h; simp [h] at hus3
        rw [show ((List.finRange us.length).map _) = cycArrows us from rfl, hCycEq us hne] at hPerm
        have hda_in : (d, a) ∈ openChain us ++ [(us.getLast hne, us.head hne)] :=
          hPerm.subset List.mem_cons_self
        rcases List.mem_append.mp hda_in with hda_oc | hda_wrap
        · obtain ⟨L₁, L₂, hus_eq⟩ := hMemOpenDecomp us d a hda_oc
          rcases L₂ with _ | ⟨y, L₂'⟩
          · have hlast_a : us.getLast hne = a := by
              have hne2 : [d, a] ≠ [] := by simp
              have := List.getLast_append_of_right_ne_nil L₁ [d, a] hne2
              simpa [hus_eq] using this
            have hwrap_mem : (a, us.head hne) ∈ openChain us ++ [(us.getLast hne, us.head hne)] := by
              rw [← hlast_a]; exact List.mem_append_right _ List.mem_cons_self
            exact hNoOutA (us.head hne) (hPerm.symm.subset hwrap_mem)
          · have hay_oc : (a, y) ∈ openChain us := by
              rw [hus_eq, hOpenSplit L₁ d (a :: y :: L₂')]
              exact List.mem_append_right _ (List.mem_cons_of_mem (d, a) List.mem_cons_self)
            exact hNoOutA y (hPerm.symm.subset (List.mem_append_left _ hay_oc))
        · simp only [List.mem_singleton] at hda_wrap
          have hhead_a : us.head hne = a := (Prod.mk.inj hda_wrap).2.symm
          rcases us with _ | ⟨u₀, _ | ⟨y, zs⟩⟩
          · exact absurd rfl hne
          · simp at hus3
          · simp only [List.head_cons] at hhead_a
            subst u₀
            have hay_mem : (a, y) ∈ openChain (a :: y :: zs) ++
                [((a :: y :: zs).getLast hne, (a :: y :: zs).head hne)] :=
              List.mem_append_left _ List.mem_cons_self
            exact hNoOutA y (hPerm.symm.subset hay_mem)
      · rw [show ((List.finRange (us.length - 1)).map _) = openArrows us from rfl, hOpenEq] at hPerm
        have hda_oc : (d, a) ∈ openChain us := hPerm.subset List.mem_cons_self
        obtain ⟨L₁, L₂, hus_eq⟩ := hMemOpenDecomp us d a hda_oc
        have hL2_nil : L₂ = [] := by
          rcases L₂ with _ | ⟨y, L₂'⟩
          · rfl
          · exfalso
            have hay_oc : (a, y) ∈ openChain us := by
              rw [hus_eq, hOpenSplit L₁ d (a :: y :: L₂')]
              exact List.mem_append_right _ (List.mem_cons_of_mem (d, a) List.mem_cons_self)
            exact hNoOutA y (hPerm.symm.subset hay_oc)
        subst hL2_nil
        subst hus_eq
        have hSplit1 : openChain (L₁ ++ [d, a]) = openChain (L₁ ++ [d]) ++ [(d, a)] :=
          hOpenSplit L₁ d [a]
        rw [hSplit1] at hPerm
        have hPerm_da : ((d, a) :: arrows_rest).Perm ((d, a) :: openChain (L₁ ++ [d])) :=
          hPerm.trans (hPermSnoc (openChain (L₁ ++ [d])) (d, a))
        have hPerm_rest : arrows_rest.Perm (openChain (L₁ ++ [d])) := hPerm_da.cons_inv
        have hw_not_pref : w ∉ L₁ ++ [d] := by
          intro hw_in
          rcases List.mem_append.mp hw_in with hw_L1 | hw_d
          · have hlen2 : 2 ≤ (L₁ ++ [d]).length := by
              rcases L₁ with _ | ⟨x, xs⟩
              · simp at hw_L1
              · simp
            obtain ⟨p, hp, hpw⟩ := hMemOpenOfMem (L₁ ++ [d]) hlen2 w hw_in
            have hp_rest := hPerm_rest.symm.subset hp
            rcases hpw with hp1 | hp2
            · exact (hNoW p.1 p.2 hp_rest).1 hp1
            · exact (hNoW p.1 p.2 hp_rest).2 hp2
          · simp only [List.mem_singleton] at hw_d
            exact hwd hw_d
        have hnd_pref : (L₁ ++ [d]).Nodup := by
          have hus_assoc : L₁ ++ [d, a] = (L₁ ++ [d]) ++ [a] := by simp
          rw [hus_assoc] at hus_nd
          exact (List.nodup_append.mp hus_nd).1
        refine ⟨(L₁ ++ [d]) ++ [w], ?_, ?_, Or.inr ⟨by simp, ?_⟩⟩
        · refine List.nodup_append.mpr ⟨hnd_pref, List.nodup_singleton w, ?_⟩
          intro x hx y hy hxy
          simp only [List.mem_singleton] at hy
          subst hy; subst hxy
          exact hw_not_pref hx
        · intro hb_in
          rcases List.mem_append.mp hb_in with hb_pref | hb_w
          · refine hb_not_us ?_
            have : L₁ ++ [d, a] = (L₁ ++ [d]) ++ [a] := by simp
            rw [this]; exact List.mem_append_left _ hb_pref
          · simp only [List.mem_singleton] at hb_w
            exact hwb hb_w.symm
        · have hEq_us' : (L₁ ++ [d]) ++ [w] = L₁ ++ [d, w] := by simp
          rw [show ((List.finRange (((L₁ ++ [d]) ++ [w]).length - 1)).map _) =
                openArrows ((L₁ ++ [d]) ++ [w]) from rfl, hOpenEq, hEq_us', hOpenSplit L₁ d [w]]
          exact (hPerm_rest.cons (d, w)).trans (hPermSnoc (openChain (L₁ ++ [d])) (d, w)).symm
    · 
      intro arrows_rest hNoW ⟨us, hus_nd, hd_not_us, hFan⟩
      have hw_not_us : w ∉ us := by
        intro hw_in
        have hus2 : 2 ≤ us.length := by
          rcases hFan with ⟨h3, _⟩ | ⟨h2, _⟩ <;> omega
        obtain ⟨p, hp_oc, hpw⟩ := hMemOpenOfMem us hus2 w hw_in
        have hp_mem : p ∈ (a, b) :: arrows_rest := by
          rcases hFan with ⟨_, hPerm⟩ | ⟨_, hPerm⟩
          · have hne : us ≠ [] := by intro h; simp [h] at hus2
            rw [show ((List.finRange us.length).map _) = cycArrows us from rfl,
                hCycEq us hne] at hPerm
            exact hPerm.symm.subset (List.mem_append_left _ hp_oc)
          · rw [show ((List.finRange (us.length - 1)).map _) = openArrows us from rfl,
                hOpenEq] at hPerm
            exact hPerm.symm.subset hp_oc
        rcases List.mem_cons.mp hp_mem with hp_ab | hp_rest
        · rw [hp_ab] at hpw
          rcases hpw with ha_w | hb_w
          · exact hwa ha_w.symm
          · exact hwb hb_w.symm
        · rcases hpw with hp1 | hp2
          · exact (hNoW p.1 p.2 hp_rest).1 hp1
          · exact (hNoW p.1 p.2 hp_rest).2 hp2
      rcases hFan with ⟨hus3, hPerm⟩ | ⟨hus2, hPerm⟩
      · 
        have hne : us ≠ [] := by intro h; simp [h] at hus3
        rw [show ((List.finRange us.length).map _) = cycArrows us from rfl, hCycEq us hne] at hPerm
        have hab_in : (a, b) ∈ openChain us ++ [(us.getLast hne, us.head hne)] :=
          hPerm.subset List.mem_cons_self
        rcases List.mem_append.mp hab_in with hab_oc | hab_wrap
        · 
          obtain ⟨L₁, L₂, hus_eq⟩ := hMemOpenDecomp us a b hab_oc
          let us' : List R3 := L₁ ++ a :: w :: b :: L₂
          have hPerm_us' : us'.Perm (w :: us) := by
            have h1 : us' = (L₁ ++ [a]) ++ w :: (b :: L₂) := by simp [us']
            have h2 : us = (L₁ ++ [a]) ++ (b :: L₂) := by simp [hus_eq]
            rw [h1, h2]
            exact List.perm_middle
          have hnd_us' : us'.Nodup :=
            hPerm_us'.nodup_iff.mpr (List.nodup_cons.mpr ⟨hw_not_us, hus_nd⟩)
          have hd_not_us' : d ∉ us' := by
            intro hd_in
            rcases List.mem_cons.mp (hPerm_us'.subset hd_in) with rfl | hd_us
            · exact hwd.symm rfl
            · exact hd_not_us hd_us
          have hlen3_us' : 3 ≤ us'.length := by simp [us']; omega
          have hne' : us' ≠ [] := by simp [us']
          have hhead_eq : us'.head hne' = us.head hne := by
            subst hus_eq
            rcases L₁ with _ | ⟨x, xs⟩ <;> rfl
          have hlast_eq : us'.getLast hne' = us.getLast hne := by
            subst hus_eq
            have h1 : a :: w :: b :: L₂ ≠ [] := by simp
            have h2 : a :: b :: L₂ ≠ [] := by simp
            rw [List.getLast_append_of_right_ne_nil L₁ (a :: w :: b :: L₂) h1,
                List.getLast_append_of_right_ne_nil L₁ (a :: b :: L₂) h2]
            simp
          let wrap : R3 × R3 := (us.getLast hne, us.head hne)
          have hOC_us : (openChain us ++ [wrap]).Perm
              ((a, b) :: (openChain (L₁ ++ [a]) ++ openChain (b :: L₂) ++ [wrap])) := by
            have hsp : openChain us ++ [wrap] =
                openChain (L₁ ++ [a]) ++ (a, b) :: (openChain (b :: L₂) ++ [wrap]) := by
              rw [hus_eq, hOpenSplit L₁ a (b :: L₂)]
              simp [openChain]
            rw [hsp]
            simpa [List.append_assoc] using
              List.perm_middle (l₁ := openChain (L₁ ++ [a])) (a := (a, b))
                (l₂ := openChain (b :: L₂) ++ [wrap])
          have hPerm_rest : arrows_rest.Perm
              (openChain (L₁ ++ [a]) ++ openChain (b :: L₂) ++ [wrap]) :=
            (hPerm.trans hOC_us).cons_inv
          have hOC_us' : ((a, w) :: (w, b) ::
              (openChain (L₁ ++ [a]) ++ openChain (b :: L₂) ++ [wrap])).Perm
              (openChain us' ++ [wrap]) := by
            have hsp' : openChain us' ++ [wrap] =
                openChain (L₁ ++ [a]) ++ (a, w) :: (w, b) :: (openChain (b :: L₂) ++ [wrap]) := by
              dsimp [us']
              rw [hOpenSplit L₁ a (w :: b :: L₂)]
              simp [openChain]
            rw [hsp']
            have hp1 : (openChain (L₁ ++ [a]) ++ (a, w) :: (w, b) :: (openChain (b :: L₂) ++ [wrap])).Perm
                ((a, w) :: (openChain (L₁ ++ [a]) ++ (w, b) :: (openChain (b :: L₂) ++ [wrap]))) :=
              List.perm_middle
            have hp2 : (openChain (L₁ ++ [a]) ++ (w, b) :: (openChain (b :: L₂) ++ [wrap])).Perm
                ((w, b) :: (openChain (L₁ ++ [a]) ++ (openChain (b :: L₂) ++ [wrap]))) :=
              List.perm_middle
            simpa [List.append_assoc] using (hp1.trans (hp2.cons (a, w))).symm
          refine ⟨us', hnd_us', hd_not_us', Or.inl ⟨hlen3_us', ?_⟩⟩
          rw [show ((List.finRange us'.length).map _) = cycArrows us' from rfl,
              hCycEq us' hne', hhead_eq, hlast_eq]
          exact ((hPerm_rest.cons (w, b)).cons (a, w)).trans hOC_us'
        · 
          simp only [List.mem_singleton] at hab_wrap
          have hlast_a : us.getLast hne = a := (Prod.mk.inj hab_wrap).1.symm
          have hhead_b : us.head hne = b := (Prod.mk.inj hab_wrap).2.symm
          let us' : List R3 := us ++ [w]
          have hnd_us' : us'.Nodup := by
            refine List.nodup_append.mpr ⟨hus_nd, List.nodup_singleton w, ?_⟩
            intro x hx y hy hxy
            simp only [List.mem_singleton] at hy
            subst hy; subst hxy
            exact hw_not_us hx
          have hd_not_us' : d ∉ us' := by
            intro hd_in
            rcases List.mem_append.mp hd_in with hd_us | hd_w
            · exact hd_not_us hd_us
            · simp only [List.mem_singleton] at hd_w
              exact hwd hd_w.symm
          have hlen3_us' : 3 ≤ us'.length := by simp [us']; omega
          have hne' : us' ≠ [] := by simp [us']
          have hhead_us' : us'.head hne' = b := by
            rcases us with _ | ⟨x, xs⟩
            · exact absurd rfl hne
            · exact hhead_b
          have hlast_us' : us'.getLast hne' = w := by
            simpa [us'] using List.getLast_append_of_right_ne_nil us [w] (by simp)
          have hOC_us' : openChain us' = openChain us ++ [(a, w)] := by
            have hus_dl : us = us.dropLast ++ [a] := by
              rw [← hlast_a]; exact (List.dropLast_append_getLast hne).symm
            have hus'_dl : us' = us.dropLast ++ [a, w] := by
              dsimp [us']; rw [hus_dl]; simp
            rw [hus'_dl, hOpenSplit us.dropLast a [w], ← hus_dl]
            rfl
          have hPerm_ab : ((a, b) :: arrows_rest).Perm ((a, b) :: openChain us) := by
            rw [hlast_a, hhead_b] at hPerm
            exact hPerm.trans (hPermSnoc (openChain us) (a, b))
          have hPerm_rest : arrows_rest.Perm (openChain us) := hPerm_ab.cons_inv
          refine ⟨us', hnd_us', hd_not_us', Or.inl ⟨hlen3_us', ?_⟩⟩
          rw [show ((List.finRange us'.length).map _) = cycArrows us' from rfl,
              hCycEq us' hne', hhead_us', hlast_us', hOC_us', List.append_assoc]
          have hp1 : (openChain us ++ [(a, w), (w, b)]).Perm
              ((a, w) :: (openChain us ++ [(w, b)])) :=
            List.perm_middle (l₁ := openChain us) (a := (a, w)) (l₂ := [(w, b)])
          have hp2 : (openChain us ++ [(w, b)]).Perm ((w, b) :: openChain us) :=
            hPermSnoc (openChain us) (w, b)
          exact ((hPerm_rest.cons (w, b)).cons (a, w)).trans (hp1.trans (hp2.cons (a, w))).symm
      · 
        rw [show ((List.finRange (us.length - 1)).map _) = openArrows us from rfl, hOpenEq] at hPerm
        have hab_oc : (a, b) ∈ openChain us := hPerm.subset List.mem_cons_self
        obtain ⟨L₁, L₂, hus_eq⟩ := hMemOpenDecomp us a b hab_oc
        let us' : List R3 := L₁ ++ a :: w :: b :: L₂
        have hPerm_us' : us'.Perm (w :: us) := by
          have h1 : us' = (L₁ ++ [a]) ++ w :: (b :: L₂) := by simp [us']
          have h2 : us = (L₁ ++ [a]) ++ (b :: L₂) := by simp [hus_eq]
          rw [h1, h2]
          exact List.perm_middle
        have hnd_us' : us'.Nodup :=
          hPerm_us'.nodup_iff.mpr (List.nodup_cons.mpr ⟨hw_not_us, hus_nd⟩)
        have hd_not_us' : d ∉ us' := by
          intro hd_in
          rcases List.mem_cons.mp (hPerm_us'.subset hd_in) with rfl | hd_us
          · exact hwd.symm rfl
          · exact hd_not_us hd_us
        have hOC_us : (openChain us).Perm
            ((a, b) :: (openChain (L₁ ++ [a]) ++ openChain (b :: L₂))) := by
          rw [hus_eq, hOpenSplit L₁ a (b :: L₂)]
          exact List.perm_middle
        have hPerm_rest : arrows_rest.Perm (openChain (L₁ ++ [a]) ++ openChain (b :: L₂)) :=
          (hPerm.trans hOC_us).cons_inv
        refine ⟨us', hnd_us', hd_not_us', Or.inr ⟨by simp [us']; omega, ?_⟩⟩
        rw [show ((List.finRange (us'.length - 1)).map _) = openArrows us' from rfl,
            hOpenEq]
        have hsp' : openChain us' =
            openChain (L₁ ++ [a]) ++ (a, w) :: (w, b) :: openChain (b :: L₂) := by
          dsimp [us']
          rw [hOpenSplit L₁ a (w :: b :: L₂)]
          rfl
        rw [hsp']
        have hp1 : (openChain (L₁ ++ [a]) ++ (a, w) :: (w, b) :: openChain (b :: L₂)).Perm
            ((a, w) :: (openChain (L₁ ++ [a]) ++ (w, b) :: openChain (b :: L₂))) :=
          List.perm_middle
        have hp2 : (openChain (L₁ ++ [a]) ++ (w, b) :: openChain (b :: L₂)).Perm
            ((w, b) :: (openChain (L₁ ++ [a]) ++ openChain (b :: L₂))) :=
          List.perm_middle
        exact ((hPerm_rest.cons (w, b)).cons (a, w)).trans (hp1.trans (hp2.cons (a, w))).symm

  
  
  
  have hTriLink : ∀ (x y z : R3), x ≠ y → y ≠ z → z ≠ x →
      annLinkArrows [(x, y, z)] x = [(y, z)] ∧
      annLinkArrows [(x, y, z)] y = [(z, x)] ∧
      annLinkArrows [(x, y, z)] z = [(x, y)] ∧
      (∀ v : R3, v ≠ x → v ≠ y → v ≠ z → annLinkArrows [(x, y, z)] v = []) := by
    intro x y z hxy hyz hzx
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [annLinkArrows]
    · simp [annLinkArrows, hxy.symm]
    · simp [annLinkArrows, hzx, hyz.symm]
    · intro v hvx hvy hvz
      simp [annLinkArrows, hvx, hvy, hvz]

  have hEdgeComb : ∀ (S : List AnnTri3) (a b w : R3),
      IsOrientedTriSurf2 S →
      (a, b) ∈ annBdryEdges S →
      w ∉ annSurfVerts S →
      ∃ (t_star : AnnTri3) (d : R3) (S_rest : List AnnTri3),
        let S₁ : List AnnTri3 := (a, w, d) :: (w, b, d) :: S_rest
        t_star ∈ S ∧
        S.Perm (t_star :: S_rest) ∧
        ({t_star.1, t_star.2.1, t_star.2.2} : Set R3) = {a, b, d} ∧
        (t_star.2.1 0 - t_star.1 0) * (t_star.2.2 2 - t_star.1 2) -
          (t_star.2.1 2 - t_star.1 2) * (t_star.2.2 0 - t_star.1 0) =
          (b 0 - a 0) * (d 2 - a 2) - (b 2 - a 2) * (d 0 - a 0) ∧
        (a ≠ b ∧ b ≠ d ∧ d ≠ a) ∧
        (w ≠ a ∧ w ≠ b ∧ w ≠ d) ∧
        (a ∈ annSurfVerts S ∧ b ∈ annSurfVerts S ∧ d ∈ annSurfVerts S) ∧
        (∀ t ∈ S_rest, t ∈ S ∧ w ∉ ({t.1, t.2.1, t.2.2} : Set R3) ∧
          ¬ (a ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧ b ∈ ({t.1, t.2.1, t.2.2} : Set R3))) ∧
        S₁ ≠ [] ∧
        S₁.Nodup ∧
        (annDirEdges S₁).Nodup ∧
        (∀ v : R3, v ∈ annSurfVerts S₁ ↔ v ∈ annSurfVerts S ∨ v = w) ∧
        (∀ e' : R3 × R3, e' ∈ annBdryEdges S₁ ↔
          e' = (a, w) ∨ e' = (w, b) ∨ (e' ∈ annBdryEdges S ∧ e' ≠ (a, b))) ∧
        (∀ v x y : R3, (x, y) ∈ annLinkArrows S_rest v → x ≠ w ∧ y ≠ w) ∧
        annLinkArrows S₁ w = [(d, a), (b, d)] ∧
        ((annLinkArrows S a).Perm ((b, d) :: annLinkArrows S_rest a) ∧
          annLinkArrows S₁ a = (w, d) :: annLinkArrows S_rest a ∧
          ∀ y : R3, (y, b) ∉ (b, d) :: annLinkArrows S_rest a) ∧
        ((annLinkArrows S b).Perm ((d, a) :: annLinkArrows S_rest b) ∧
          annLinkArrows S₁ b = (d, w) :: annLinkArrows S_rest b ∧
          ∀ y : R3, (a, y) ∉ (d, a) :: annLinkArrows S_rest b) ∧
        ((annLinkArrows S d).Perm ((a, b) :: annLinkArrows S_rest d) ∧
          annLinkArrows S₁ d = (a, w) :: (w, b) :: annLinkArrows S_rest d) ∧
        (∀ v : R3, v ≠ w → v ≠ a → v ≠ b → v ≠ d →
          (annLinkArrows S₁ v).Perm (annLinkArrows S v)) := by
    intro S a b w hOri hab_bdry hw_vert
    have hMem_verts : ∀ (K : List AnnTri3) (v : R3),
        v ∈ annSurfVerts K ↔ ∃ t ∈ K, v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
      intro K v
      unfold annSurfVerts
      simp only [List.mem_dedup, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
        Set.mem_insert_iff, Set.mem_singleton_iff]
    have hMem_bdry : ∀ (K : List AnnTri3) (e : R3 × R3),
        e ∈ annBdryEdges K ↔ e ∈ annDirEdges K ∧ (e.2, e.1) ∉ annDirEdges K := by
      intro K e
      unfold annBdryEdges
      simp [List.mem_filter]
    obtain ⟨hab_dir, hba_not_dir⟩ := (hMem_bdry S (a, b)).mp hab_bdry
    have hab_flat : ∃ t_star ∈ S,
        (a, b) ∈ [(t_star.1, t_star.2.1), (t_star.2.1, t_star.2.2), (t_star.2.2, t_star.1)] := by
      unfold annDirEdges at hab_dir
      rwa [List.mem_flatMap] at hab_dir
    obtain ⟨t_star, ht_star, hab_in_t⟩ := hab_flat
    obtain ⟨s₁, s₂, hS_eq⟩ := List.append_of_mem ht_star
    let S_rest : List AnnTri3 := s₁ ++ s₂
    have hPerm_S : S.Perm (t_star :: S_rest) := by
      rw [hS_eq]; exact List.perm_middle
    have hSlot : ∃ d : R3,
        t_star = (a, b, d) ∨ t_star = (d, a, b) ∨ t_star = (b, d, a) := by
      rcases t_star with ⟨v₁, v₂, v₃⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab_in_t
      rcases hab_in_t with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨v₃, Or.inl rfl⟩
      · exact ⟨v₁, Or.inr (Or.inl rfl)⟩
      · exact ⟨v₂, Or.inr (Or.inr rfl)⟩
    obtain ⟨d, ht_slots⟩ := hSlot
    have hVertSet_t : ({t_star.1, t_star.2.1, t_star.2.2} : Set R3) = {a, b, d} := by
      rcases ht_slots with rfl | rfl | rfl
      · rfl
      · ext z
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (h | h | h)
          · exact Or.inr (Or.inr h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rintro (h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact Or.inl h
      · ext z
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact Or.inl h
        · rintro (h | h | h)
          · exact Or.inr (Or.inr h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
    have hDetEq_t :
        (t_star.2.1 0 - t_star.1 0) * (t_star.2.2 2 - t_star.1 2) -
          (t_star.2.1 2 - t_star.1 2) * (t_star.2.2 0 - t_star.1 0) =
          (b 0 - a 0) * (d 2 - a 2) - (b 2 - a 2) * (d 0 - a 0) := by
      rcases ht_slots with rfl | rfl | rfl
      · rfl
      · dsimp; ring
      · dsimp; ring
    have hDirPerm_t :
        [(t_star.1, t_star.2.1), (t_star.2.1, t_star.2.2), (t_star.2.2, t_star.1)].Perm
          [(a, b), (b, d), (d, a)] := by
      rcases ht_slots with rfl | rfl | rfl
      · exact List.Perm.rfl
      · exact (List.Perm.swap (a, b) (d, a) [(b, d)]).trans
          ((List.Perm.swap (b, d) (d, a) []).cons (a, b))
      · exact ((List.Perm.swap (a, b) (d, a) []).cons (b, d)).trans
          (List.Perm.swap (a, b) (b, d) [(d, a)])
    have hNC_abd : ¬ Collinear ℝ ({a, b, d} : Set R3) := by
      rw [← hVertSet_t]; exact hOri.2.2.1 t_star ht_star
    have hDist_abd : a ≠ b ∧ b ≠ d ∧ d ≠ a := by
      refine ⟨fun h => hNC_abd ?_, fun h => hNC_abd ?_, fun h => hNC_abd ?_⟩
      · refine (collinear_pair ℝ b d).subset ?_
        rintro z (rfl | rfl | rfl)
        · exact Or.inl h
        · exact Or.inl rfl
        · exact Or.inr rfl
      · refine (collinear_pair ℝ a d).subset ?_
        rintro z (rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr h
        · exact Or.inr rfl
      · refine (collinear_pair ℝ a b).subset ?_
        rintro z (rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inl h
    obtain ⟨hab, hbd, hda⟩ := hDist_abd
    have ha_vert : a ∈ annSurfVerts S :=
      (hMem_verts S a).mpr ⟨t_star, ht_star, by rw [hVertSet_t]; simp⟩
    have hb_vert : b ∈ annSurfVerts S :=
      (hMem_verts S b).mpr ⟨t_star, ht_star, by rw [hVertSet_t]; simp⟩
    have hd_vert : d ∈ annSurfVerts S :=
      (hMem_verts S d).mpr ⟨t_star, ht_star, by rw [hVertSet_t]; simp⟩
    have hwa : w ≠ a := fun h => hw_vert (h ▸ ha_vert)
    have hwb : w ≠ b := fun h => hw_vert (h ▸ hb_vert)
    have hwd : w ≠ d := fun h => hw_vert (h ▸ hd_vert)
    have hDirPerm_S : (annDirEdges S).Perm ([(a, b), (b, d), (d, a)] ++ annDirEdges S_rest) := by
      have h1 : annDirEdges S =
          annDirEdges s₁ ++
            ([(t_star.1, t_star.2.1), (t_star.2.1, t_star.2.2), (t_star.2.2, t_star.1)] ++
              annDirEdges s₂) := by
        rw [hS_eq]; simp [annDirEdges, List.flatMap_append]
      have h2 : annDirEdges S_rest = annDirEdges s₁ ++ annDirEdges s₂ := by
        simp [S_rest, annDirEdges, List.flatMap_append]
      rw [h1, h2]
      have hp : (annDirEdges s₁ ++
          ([(t_star.1, t_star.2.1), (t_star.2.1, t_star.2.2), (t_star.2.2, t_star.1)] ++
            annDirEdges s₂)).Perm
          ([(t_star.1, t_star.2.1), (t_star.2.1, t_star.2.2), (t_star.2.2, t_star.1)] ++
            (annDirEdges s₁ ++ annDirEdges s₂)) := by
        rw [← List.append_assoc]
        exact ((List.perm_append_comm).append List.Perm.rfl).trans (by simp [List.append_assoc])
      exact hp.trans (hDirPerm_t.append List.Perm.rfl)
    have hNd_split : ([(a, b), (b, d), (d, a)] ++ annDirEdges S_rest).Nodup :=
      hDirPerm_S.nodup_iff.mp hOri.2.1
    obtain ⟨_, hNd_dir_rest, hDisj_3_rest⟩ := List.nodup_append.mp hNd_split
    have hab_not_rest : (a, b) ∉ annDirEdges S_rest := fun h =>
      hDisj_3_rest (a, b) (by simp) (a, b) h rfl
    have hbd_not_rest : (b, d) ∉ annDirEdges S_rest := fun h =>
      hDisj_3_rest (b, d) (by simp) (b, d) h rfl
    have hda_not_rest : (d, a) ∉ annDirEdges S_rest := fun h =>
      hDisj_3_rest (d, a) (by simp) (d, a) h rfl
    have hRest_props : ∀ t ∈ S_rest, t ∈ S ∧ w ∉ ({t.1, t.2.1, t.2.2} : Set R3) ∧
        ¬ (a ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧ b ∈ ({t.1, t.2.1, t.2.2} : Set R3)) := by
      intro t ht
      have ht_S : t ∈ S := hPerm_S.symm.subset (List.mem_cons_of_mem t_star ht)
      have hw_not_t : w ∉ ({t.1, t.2.1, t.2.2} : Set R3) := fun hw_t =>
        hw_vert ((hMem_verts S w).mpr ⟨t, ht_S, hw_t⟩)
      refine ⟨ht_S, hw_not_t, ?_⟩
      rintro ⟨ha_t, hb_t⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha_t hb_t
      rcases ha_t with ha1 | ha2 | ha3 <;> rcases hb_t with hb1 | hb2 | hb3
      · exact hab (ha1.trans hb1.symm)
      · exact hab_not_rest (List.mem_flatMap.mpr ⟨t, ht, by simp [ha1, hb2]⟩)
      · exact hba_not_dir (List.mem_flatMap.mpr ⟨t, ht_S, by simp [ha1, hb3]⟩)
      · exact hba_not_dir (List.mem_flatMap.mpr ⟨t, ht_S, by simp [ha2, hb1]⟩)
      · exact hab (ha2.trans hb2.symm)
      · exact hab_not_rest (List.mem_flatMap.mpr ⟨t, ht, by simp [ha2, hb3]⟩)
      · exact hab_not_rest (List.mem_flatMap.mpr ⟨t, ht, by simp [ha3, hb1]⟩)
      · exact hba_not_dir (List.mem_flatMap.mpr ⟨t, ht_S, by simp [ha3, hb2]⟩)
      · exact hab (ha3.trans hb3.symm)
    have hDirRest_no_w : ∀ e ∈ annDirEdges S_rest, e.1 ≠ w ∧ e.2 ≠ w := by
      intro e he
      unfold annDirEdges at he
      rcases List.mem_flatMap.mp he with ⟨t, ht, he_t⟩
      have hw_not := (hRest_props t ht).2.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
      rcases he_t with rfl | rfl | rfl
      · exact ⟨fun h => hw_not (Or.inl h.symm), fun h => hw_not (Or.inr (Or.inl h.symm))⟩
      · exact ⟨fun h => hw_not (Or.inr (Or.inl h.symm)), fun h => hw_not (Or.inr (Or.inr h.symm))⟩
      · exact ⟨fun h => hw_not (Or.inr (Or.inr h.symm)), fun h => hw_not (Or.inl h.symm)⟩
    let S₁ : List AnnTri3 := (a, w, d) :: (w, b, d) :: S_rest
    have hNd_Srest : S_rest.Nodup := (List.nodup_cons.mp (hPerm_S.nodup_iff.mp hOri.1)).2
    have hNd_S1 : S₁.Nodup := by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hNd_Srest⟩⟩
      · intro hmem
        rcases List.mem_cons.mp hmem with heq | hrest
        · exact hwa (Prod.mk.inj heq).1.symm
        · exact (hRest_props (a, w, d) hrest).2.1 (by simp)
      · intro hrest
        exact (hRest_props (w, b, d) hrest).2.1 (by simp)
    let P6 : List (R3 × R3) := [(a, w), (w, d), (d, a), (w, b), (b, d), (d, w)]
    have hDir_S1_eq : annDirEdges S₁ = P6 ++ annDirEdges S_rest := by
      simp [S₁, P6, annDirEdges]
    have hNd_P6 : P6.Nodup := by
      simp [P6, List.nodup_cons, Prod.mk.injEq, hab, hab.symm, hbd, hbd.symm,
        hda, hda.symm, hwa, hwa.symm, hwb, hwb.symm, hwd, hwd.symm]
    have hNd_Dir_S1 : (annDirEdges S₁).Nodup := by
      rw [hDir_S1_eq]
      refine List.nodup_append.mpr ⟨hNd_P6, hNd_dir_rest, ?_⟩
      intro e₁ he₁ e₂ he₂ heq
      subst heq
      obtain ⟨hne1, hne2⟩ := hDirRest_no_w e₁ he₂
      simp only [P6, List.mem_cons, List.not_mem_nil, or_false] at he₁
      rcases he₁ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hne2 rfl
      · exact hne1 rfl
      · exact hda_not_rest he₂
      · exact hne1 rfl
      · exact hbd_not_rest he₂
      · exact hne2 rfl
    have hVerts_S1 : ∀ v : R3, v ∈ annSurfVerts S₁ ↔ v ∈ annSurfVerts S ∨ v = w := by
      intro v
      rw [hMem_verts S₁ v, hMem_verts S v]
      have hS_ex : (∃ t ∈ S, v ∈ ({t.1, t.2.1, t.2.2} : Set R3)) ↔
          v ∈ ({a, b, d} : Set R3) ∨ ∃ t ∈ S_rest, v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
        constructor
        · rintro ⟨t, ht, hv⟩
          rcases List.mem_cons.mp (hPerm_S.subset ht) with rfl | ht_r
          · rw [hVertSet_t] at hv; exact Or.inl hv
          · exact Or.inr ⟨t, ht_r, hv⟩
        · rintro (hv | ⟨t, ht_r, hv⟩)
          · exact ⟨t_star, ht_star, by rwa [hVertSet_t]⟩
          · exact ⟨t, (hRest_props t ht_r).1, hv⟩
      rw [hS_ex]
      simp only [S₁, List.mem_cons, exists_eq_or_imp, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl) | hrest)
        · exact Or.inl (Or.inl (Or.inl rfl))
        · exact Or.inr rfl
        · exact Or.inl (Or.inl (Or.inr (Or.inr rfl)))
        · exact Or.inr rfl
        · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
        · exact Or.inl (Or.inl (Or.inr (Or.inr rfl)))
        · exact Or.inl (Or.inr hrest)
      · rintro (((rfl | rfl | rfl) | hrest) | rfl)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
        · exact Or.inl (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inr hrest)
        · exact Or.inl (Or.inr (Or.inl rfl))
    have hBdry_S1 : ∀ e' : R3 × R3, e' ∈ annBdryEdges S₁ ↔
        e' = (a, w) ∨ e' = (w, b) ∨ (e' ∈ annBdryEdges S ∧ e' ≠ (a, b)) := by
      intro e'
      rw [hMem_bdry S₁ e', hMem_bdry S e', hDir_S1_eq]
      have hMem_DirS : ∀ x : R3 × R3, x ∈ annDirEdges S ↔
          x = (a, b) ∨ x = (b, d) ∨ x = (d, a) ∨ x ∈ annDirEdges S_rest := by
        intro x
        rw [hDirPerm_S.mem_iff]
        simp [or_assoc]
      have hwa_not_S1 : (w, a) ∉ P6 ++ annDirEdges S_rest := by
        intro h
        rcases List.mem_append.mp h with hp | hr
        · simp [P6, Prod.mk.injEq, hab, hab.symm, hbd, hbd.symm, hda, hda.symm,
            hwa, hwa.symm, hwb, hwb.symm, hwd, hwd.symm] at hp
        · exact (hDirRest_no_w (w, a) hr).1 rfl
      have hbw_not_S1 : (b, w) ∉ P6 ++ annDirEdges S_rest := by
        intro h
        rcases List.mem_append.mp h with hp | hr
        · simp [P6, Prod.mk.injEq, hab, hab.symm, hbd, hbd.symm, hda, hda.symm,
            hwa, hwa.symm, hwb, hwb.symm, hwd, hwd.symm] at hp
        · exact (hDirRest_no_w (b, w) hr).2 rfl
      have hab_not_S1 : (a, b) ∉ P6 ++ annDirEdges S_rest := by
        intro h
        rcases List.mem_append.mp h with hp | hr
        · simp [P6, Prod.mk.injEq, hab, hab.symm, hbd, hbd.symm, hda, hda.symm,
            hwa, hwa.symm, hwb, hwb.symm, hwd, hwd.symm] at hp
        · exact hab_not_rest hr
      have hRevEquiv : ∀ x : R3 × R3,
          (x = (b, d) ∨ x = (d, a) ∨ x ∈ annDirEdges S_rest) →
          ((x.2, x.1) ∈ P6 ++ annDirEdges S_rest ↔ (x.2, x.1) ∈ annDirEdges S) := by
        intro x hx
        have hx_S : x ∈ annDirEdges S := (hMem_DirS x).mpr (Or.inr hx)
        have hx_no_w : x.1 ≠ w ∧ x.2 ≠ w := by
          rcases hx with rfl | rfl | hrest
          · exact ⟨hwb.symm, hwd.symm⟩
          · exact ⟨hwd.symm, hwa.symm⟩
          · exact hDirRest_no_w x hrest
        have hrev_ne_ab : (x.2, x.1) ≠ (a, b) := by
          intro hrev
          have hxb : x = (b, a) := Prod.ext (Prod.mk.inj hrev).2 (Prod.mk.inj hrev).1
          exact hba_not_dir (hxb ▸ hx_S)
        rw [hMem_DirS (x.2, x.1)]
        simp only [List.mem_append, P6, List.mem_cons, List.not_mem_nil, or_false]
        have hn1 : (x.2, x.1) ≠ (a, w) := fun h => hx_no_w.1 (Prod.mk.inj h).2
        have hn2 : (x.2, x.1) ≠ (w, d) := fun h => hx_no_w.2 (Prod.mk.inj h).1
        have hn4 : (x.2, x.1) ≠ (w, b) := fun h => hx_no_w.2 (Prod.mk.inj h).1
        have hn6 : (x.2, x.1) ≠ (d, w) := fun h => hx_no_w.1 (Prod.mk.inj h).2
        constructor
        · rintro ((h | h | h | h | h | h) | hr)
          · exact absurd h hn1
          · exact absurd h hn2
          · exact Or.inr (Or.inr (Or.inl h))
          · exact absurd h hn4
          · exact Or.inr (Or.inl h)
          · exact absurd h hn6
          · exact Or.inr (Or.inr (Or.inr hr))
        · rintro (h | h | h | hr)
          · exact absurd h hrev_ne_ab
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr hr
      constructor
      · rintro ⟨he'_in, hrev_not⟩
        rcases List.mem_append.mp he'_in with hp | hr
        · simp only [P6, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd (List.mem_append_left _ (by simp [P6])) hrev_not
          · refine Or.inr (Or.inr ⟨⟨(hMem_DirS (d, a)).mpr (by simp), ?_⟩,
              fun h => hda (Prod.mk.inj h).1⟩)
            rwa [← hRevEquiv (d, a) (Or.inr (Or.inl rfl))]
          · exact Or.inr (Or.inl rfl)
          · refine Or.inr (Or.inr ⟨⟨(hMem_DirS (b, d)).mpr (by simp), ?_⟩,
              fun h => hab.symm (Prod.mk.inj h).1⟩)
            rwa [← hRevEquiv (b, d) (Or.inl rfl)]
          · exact absurd (List.mem_append_left _ (by simp [P6])) hrev_not
        · refine Or.inr (Or.inr ⟨⟨(hMem_DirS e').mpr (Or.inr (Or.inr (Or.inr hr))), ?_⟩,
            fun h => hab_not_rest (h ▸ hr)⟩)
          rwa [← hRevEquiv e' (Or.inr (Or.inr hr))]
      · rintro (rfl | rfl | ⟨⟨he'_S, hrev_S⟩, hne_ab⟩)
        · exact ⟨List.mem_append_left _ (by simp [P6]), hwa_not_S1⟩
        · exact ⟨List.mem_append_left _ (by simp [P6]), hbw_not_S1⟩
        · have hx : e' = (b, d) ∨ e' = (d, a) ∨ e' ∈ annDirEdges S_rest := by
            rcases (hMem_DirS e').mp he'_S with rfl | hrest
            · exact absurd rfl hne_ab
            · exact hrest
          refine ⟨?_, fun hrev => hrev_S ((hRevEquiv e' hx).mp hrev)⟩
          rcases hx with rfl | rfl | hr
          · exact List.mem_append_left _ (by simp [P6])
          · exact List.mem_append_left _ (by simp [P6])
          · exact List.mem_append_right _ hr
    have hLinkRest_no_w : ∀ v x y : R3, (x, y) ∈ annLinkArrows S_rest v → x ≠ w ∧ y ≠ w := by
      intro v x y hxy
      unfold annLinkArrows at hxy
      rcases List.mem_filterMap.mp hxy with ⟨⟨v₁, v₂, v₃⟩, ht, hopt⟩
      have hw_not := (hRest_props (v₁, v₂, v₃) ht).2.1
      dsimp only at hopt hw_not
      by_cases h1 : v = v₁
      · simp [h1] at hopt; rcases hopt with ⟨rfl, rfl⟩
        exact ⟨fun h => hw_not (Or.inr (Or.inl h.symm)), fun h => hw_not (Or.inr (Or.inr h.symm))⟩
      · simp [h1] at hopt
        by_cases h2 : v = v₂
        · simp [h2] at hopt; rcases hopt with ⟨rfl, rfl⟩
          exact ⟨fun h => hw_not (Or.inr (Or.inr h.symm)), fun h => hw_not (Or.inl h.symm)⟩
        · simp [h2] at hopt
          by_cases h3 : v = v₃
          · simp [h3] at hopt; rcases hopt with ⟨rfl, rfl⟩
            exact ⟨fun h => hw_not (Or.inl h.symm), fun h => hw_not (Or.inr (Or.inl h.symm))⟩
          · simp [h3] at hopt
    have hLinkRest_w_nil : annLinkArrows S_rest w = [] := by
      unfold annLinkArrows
      rw [List.filterMap_eq_nil_iff]
      intro t ht
      have hw_not := (hRest_props t ht).2.1
      have h1 : w ≠ t.1 := fun h => hw_not (Or.inl h)
      have h2 : w ≠ t.2.1 := fun h => hw_not (Or.inr (Or.inl h))
      have h3 : w ≠ t.2.2 := fun h => hw_not (Or.inr (Or.inr h))
      simp [h1, h2, h3]
    have hLinkAppend : ∀ (l₁ l₂ : List AnnTri3) (v : R3),
        annLinkArrows (l₁ ++ l₂) v = annLinkArrows l₁ v ++ annLinkArrows l₂ v :=
      fun _ _ _ => List.filterMap_append
    have hLinkCons : ∀ (t : AnnTri3) (ts : List AnnTri3) (v : R3),
        annLinkArrows (t :: ts) v = annLinkArrows [t] v ++ annLinkArrows ts v :=
      fun t ts v => hLinkAppend [t] ts v
    have hLinkS_perm : ∀ v : R3,
        (annLinkArrows S v).Perm (annLinkArrows [t_star] v ++ annLinkArrows S_rest v) := by
      intro v
      have h1 : annLinkArrows S v =
          annLinkArrows s₁ v ++ (annLinkArrows [t_star] v ++ annLinkArrows s₂ v) := by
        rw [hS_eq, hLinkAppend, hLinkCons]
      have h2 : annLinkArrows S_rest v = annLinkArrows s₁ v ++ annLinkArrows s₂ v :=
        hLinkAppend s₁ s₂ v
      rw [h1, h2, ← List.append_assoc]
      exact ((List.perm_append_comm).append List.Perm.rfl).trans (by simp [List.append_assoc])
    have hLinkS1_eq : ∀ v : R3,
        annLinkArrows S₁ v =
          annLinkArrows [(a, w, d)] v ++ annLinkArrows [(w, b, d)] v ++ annLinkArrows S_rest v := by
      intro v
      dsimp [S₁]
      rw [hLinkCons (a, w, d) ((w, b, d) :: S_rest) v,
          hLinkCons (w, b, d) S_rest v, ← List.append_assoc]
    obtain ⟨ht_awd_a, ht_awd_w, ht_awd_d, ht_awd_other⟩ := hTriLink a w d hwa.symm hwd hda
    obtain ⟨ht_wbd_w, ht_wbd_b, ht_wbd_d, ht_wbd_other⟩ := hTriLink w b d hwb hbd hwd.symm
    have ht_star_links :
        annLinkArrows [t_star] a = [(b, d)] ∧
        annLinkArrows [t_star] b = [(d, a)] ∧
        annLinkArrows [t_star] d = [(a, b)] ∧
        (∀ v : R3, v ≠ a → v ≠ b → v ≠ d → annLinkArrows [t_star] v = []) := by
      rcases ht_slots with rfl | rfl | rfl
      · obtain ⟨h1, h2, h3, h4⟩ := hTriLink a b d hab hbd hda
        exact ⟨h1, h2, h3, h4⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hTriLink d a b hda hab hbd
        exact ⟨h2, h3, h1, fun v hva hvb hvd => h4 v hvd hva hvb⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hTriLink b d a hbd hda hab
        exact ⟨h3, h1, h2, fun v hva hvb hvd => h4 v hvb hvd hva⟩
    have hLink_w : annLinkArrows S₁ w = [(d, a), (b, d)] := by
      rw [hLinkS1_eq w, ht_awd_w, ht_wbd_w, hLinkRest_w_nil]; rfl
    have hLink_a_S1 : annLinkArrows S₁ a = (w, d) :: annLinkArrows S_rest a := by
      rw [hLinkS1_eq a, ht_awd_a, ht_wbd_other a hwa.symm hab hda.symm]; rfl
    have hLink_b_S1 : annLinkArrows S₁ b = (d, w) :: annLinkArrows S_rest b := by
      rw [hLinkS1_eq b, ht_awd_other b hab.symm hwb.symm hbd, ht_wbd_b]; rfl
    have hLink_d_S1 : annLinkArrows S₁ d = (a, w) :: (w, b) :: annLinkArrows S_rest d := by
      rw [hLinkS1_eq d, ht_awd_d, ht_wbd_d]; rfl
    have hLink_a_perm : (annLinkArrows S a).Perm ((b, d) :: annLinkArrows S_rest a) := by
      simpa [ht_star_links.1] using hLinkS_perm a
    have hLink_b_perm : (annLinkArrows S b).Perm ((d, a) :: annLinkArrows S_rest b) := by
      simpa [ht_star_links.2.1] using hLinkS_perm b
    have hLink_d_perm : (annLinkArrows S d).Perm ((a, b) :: annLinkArrows S_rest d) := by
      simpa [ht_star_links.2.2.1] using hLinkS_perm d
    have hNoInB_a : ∀ y : R3, (y, b) ∉ (b, d) :: annLinkArrows S_rest a := by
      intro y hy
      have hy_S : (y, b) ∈ annLinkArrows S a := hLink_a_perm.symm.subset hy
      unfold annLinkArrows at hy_S
      rcases List.mem_filterMap.mp hy_S with ⟨⟨v₁, v₂, v₃⟩, ht, hopt⟩
      apply hba_not_dir
      unfold annDirEdges
      rw [List.mem_flatMap]
      refine ⟨(v₁, v₂, v₃), ht, ?_⟩
      dsimp only at hopt ⊢
      by_cases h1 : a = v₁
      · simp [h1] at hopt; rcases hopt with ⟨_, rfl⟩; simp [h1]
      · simp [h1] at hopt
        by_cases h2 : a = v₂
        · simp [h2] at hopt; rcases hopt with ⟨_, rfl⟩; simp [h2]
        · simp [h2] at hopt
          by_cases h3 : a = v₃
          · simp [h3] at hopt; rcases hopt with ⟨_, rfl⟩; simp [h3]
          · simp [h3] at hopt
    have hNoOutA_b : ∀ y : R3, (a, y) ∉ (d, a) :: annLinkArrows S_rest b := by
      intro y hy
      have hy_S : (a, y) ∈ annLinkArrows S b := hLink_b_perm.symm.subset hy
      unfold annLinkArrows at hy_S
      rcases List.mem_filterMap.mp hy_S with ⟨⟨v₁, v₂, v₃⟩, ht, hopt⟩
      apply hba_not_dir
      unfold annDirEdges
      rw [List.mem_flatMap]
      refine ⟨(v₁, v₂, v₃), ht, ?_⟩
      dsimp only at hopt ⊢
      by_cases h1 : b = v₁
      · simp [h1] at hopt; rcases hopt with ⟨rfl, _⟩; simp [h1]
      · simp [h1] at hopt
        by_cases h2 : b = v₂
        · simp [h2] at hopt; rcases hopt with ⟨rfl, _⟩; simp [h2]
        · simp [h2] at hopt
          by_cases h3 : b = v₃
          · simp [h3] at hopt; rcases hopt with ⟨rfl, _⟩; simp [h3]
          · simp [h3] at hopt
    have hLink_other : ∀ v : R3, v ≠ w → v ≠ a → v ≠ b → v ≠ d →
        (annLinkArrows S₁ v).Perm (annLinkArrows S v) := by
      intro v hvw hva hvb hvd
      have h1 : annLinkArrows S₁ v = annLinkArrows S_rest v := by
        rw [hLinkS1_eq v, ht_awd_other v hva hvw hvd, ht_wbd_other v hvw hvb hvd]; simp
      rw [h1]
      simpa [ht_star_links.2.2.2 v hva hvb hvd] using (hLinkS_perm v).symm
    exact ⟨t_star, d, S_rest, ht_star, hPerm_S, hVertSet_t, hDetEq_t,
      ⟨hab, hbd, hda⟩, ⟨hwa, hwb, hwd⟩, ⟨ha_vert, hb_vert, hd_vert⟩,
      hRest_props, List.cons_ne_nil _ _, hNd_S1, hNd_Dir_S1, hVerts_S1, hBdry_S1,
      hLinkRest_no_w, hLink_w, ⟨hLink_a_perm, hLink_a_S1, hNoInB_a⟩,
      ⟨hLink_b_perm, hLink_b_S1, hNoOutA_b⟩, ⟨hLink_d_perm, hLink_d_S1⟩, hLink_other⟩

  
  
  
  have hStep : ∀ (S : List AnnTri3) (w : R3),
      IsOrientedTriSurf2 S →
      (∀ t ∈ S, t.1 1 = 0 ∧ t.2.1 1 = 0 ∧ t.2.2 1 = 0) →
      (∀ t ∈ S, 0 < (t.2.1 0 - t.1 0) * (t.2.2 2 - t.1 2) - (t.2.1 2 - t.1 2) * (t.2.2 0 - t.1 0)) →
      w ∈ annBdryCarrier S →
      ∃ S₁ : List AnnTri3,
        (S ≠ [] → S₁ ≠ []) ∧
        IsOrientedTriSurf2 S₁ ∧
        annSurfCarrier S₁ = annSurfCarrier S ∧
        annBdryCarrier S₁ = annBdryCarrier S ∧
        (∀ t' ∈ S₁, t'.1 1 = 0 ∧ t'.2.1 1 = 0 ∧ t'.2.2 1 = 0) ∧
        (∀ t' ∈ S₁, 0 < (t'.2.1 0 - t'.1 0) * (t'.2.2 2 - t'.1 2) - (t'.2.1 2 - t'.1 2) * (t'.2.2 0 - t'.1 0)) ∧
        (∀ t' ∈ S₁, ∃ t ∈ S, annTriSet t' ⊆ annTriSet t) ∧
        (∀ v : R3, v ∈ annSurfVerts S₁ ↔ v ∈ annSurfVerts S ∨ v = w) ∧
        (∀ e' ∈ annBdryEdges S₁, ∃ e ∈ annBdryEdges S,
          segment ℝ e'.1 e'.2 ⊆ segment ℝ e.1 e.2 ∧
          ∃ α₁ α₂ : ℝ, 0 ≤ α₁ ∧ α₁ < α₂ ∧ α₂ ≤ 1 ∧
            e'.1 = (1 - α₁) • e.1 + α₁ • e.2 ∧
            e'.2 = (1 - α₂) • e.1 + α₂ • e.2) := by
    intro S w hOri hPlanar hDet hw_bdry
    by_cases hw_vert : w ∈ annSurfVerts S
    · refine ⟨S, id, hOri, rfl, rfl, hPlanar, hDet,
        fun t' ht' => ⟨t', ht', Set.Subset.rfl⟩,
        fun v => ⟨fun hv => Or.inl hv, fun h => h.elim id (fun heq => heq ▸ hw_vert)⟩,
        fun e' he' => ⟨e', he', Set.Subset.rfl, 0, 1, le_rfl, zero_lt_one, le_rfl,
          by simp, by simp⟩⟩
    · rcases hw_bdry with ⟨⟨a, b⟩, hab_bdry, hw_seg⟩
      obtain ⟨t_star, d, S_rest, ht_star, hPerm_S, hVertSet_t, hDetEq_t,
        ⟨hab, hbd, hda⟩, ⟨hwa, hwb, hwd⟩, ⟨ha_vert, hb_vert, hd_vert⟩,
        hRest_props, hS1_ne, hNd_S1, hNd_Dir_S1, hVerts_S1, hBdry_S1,
        hLinkRest_no_w, hLink_w, ⟨hLink_a_perm, hLink_a_S1, hNoInB_a⟩,
        ⟨hLink_b_perm, hLink_b_S1, hNoOutA_b⟩, ⟨hLink_d_perm, hLink_d_S1⟩,
        hLink_other⟩ := hEdgeComb S a b w hOri hab_bdry hw_vert
      let S₁ : List AnnTri3 := (a, w, d) :: (w, b, d) :: S_rest
      rcases hw_seg with ⟨α, lam, hα0, hlam_le0, hsum_αlam, hw_comb⟩
      have hw_eq : w = (1 - lam) • a + lam • b := by
        have hα_eq : α = 1 - lam := by linarith
        rw [← hw_comb, hα_eq]
      have hlam0 : 0 < lam := by
        refine lt_of_le_of_ne hlam_le0 ?_
        intro hzero
        subst hzero
        simp at hw_eq
        exact hwa hw_eq
      have hlam1 : lam < 1 := by
        refine lt_of_le_of_ne (by linarith) ?_
        intro hone
        subst hone
        simp at hw_eq
        exact hwb hw_eq
      have hPl_t := hPlanar t_star ht_star
      have hCoord1_mem : ∀ z ∈ ({t_star.1, t_star.2.1, t_star.2.2} : Set R3), z 1 = 0 := by
        rintro z (rfl | rfl | rfl)
        · exact hPl_t.1
        · exact hPl_t.2.1
        · exact hPl_t.2.2
      have ha1 : a 1 = 0 := hCoord1_mem a (by rw [hVertSet_t]; simp)
      have hb1 : b 1 = 0 := hCoord1_mem b (by rw [hVertSet_t]; simp)
      have hd1 : d 1 = 0 := hCoord1_mem d (by rw [hVertSet_t]; simp)
      have hDet_abd : 0 < (b 0 - a 0) * (d 2 - a 2) - (b 2 - a 2) * (d 0 - a 0) := by
        rw [← hDetEq_t]; exact hDet t_star ht_star
      have hTri_tstar : annTriSet t_star = annTriSet (a, b, d) := by
        simp only [annTriSet, hVertSet_t]
      obtain ⟨hw1, hDet_awd, hDet_wbd, hNC_awd, hNC_wbd,
        hSeg_aw, hSeg_wb, hSeg_eq, hTri_awd_sub, hTri_wbd_sub,
        hTri_abd_eq, hSibInter, hNonSib⟩ :=
        hGeom a b d w lam ha1 hb1 hd1 hDet_abd hlam0 hlam1 hw_eq
      obtain ⟨hFan_w, hSplice_a, hSplice_b, hSplice_d⟩ :=
        hFanSplices a b d w hab hbd hda hwa hwb hwd
      have hDiag : ∀ τ : AnnTri3,
          annTriSet τ ∩ annTriSet τ =
            convexHull ℝ (({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ {τ.1, τ.2.1, τ.2.2}) :=
        fun τ => by simp [annTriSet]
      have hSymm : ∀ τ₁ τ₂ : AnnTri3,
          annTriSet τ₁ ∩ annTriSet τ₂ =
            convexHull ℝ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ {τ₂.1, τ₂.2.1, τ₂.2.2}) →
          annTriSet τ₂ ∩ annTriSet τ₁ =
            convexHull ℝ (({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3) ∩ {τ₁.1, τ₁.2.1, τ₁.2.2}) :=
        fun τ₁ τ₂ h => by
          rw [Set.inter_comm (annTriSet τ₂), h,
              Set.inter_comm ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3)]
      have hOri_S1 : IsOrientedTriSurf2 S₁ := by
        refine ⟨hNd_S1, hNd_Dir_S1, ?_, ?_, ?_⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact hNC_awd
          · rcases List.mem_cons.mp ht' with rfl | ht_r
            · exact hNC_wbd
            · exact hOri.2.2.1 t (hRest_props t ht_r).1
        · intro t₁ ht₁ t₂ ht₂
          have hRestInter : ∀ t ∈ S_rest,
              annTriSet (a, w, d) ∩ annTriSet t =
                convexHull ℝ (({a, w, d} : Set R3) ∩ {t.1, t.2.1, t.2.2}) ∧
              annTriSet (w, b, d) ∩ annTriSet t =
                convexHull ℝ (({w, b, d} : Set R3) ∩ {t.1, t.2.1, t.2.2}) := by
            intro t ht_r
            obtain ⟨ht_S, _, hab_not_t⟩ := hRest_props t ht_r
            have hInter_t := hOri.2.2.2.1 t_star ht_star t ht_S
            rw [hTri_tstar, hVertSet_t] at hInter_t
            exact hNonSib t hab_not_t hInter_t
          simp only [S₁, List.mem_cons] at ht₁ ht₂
          rcases ht₁ with rfl | rfl | ht₁_r <;> rcases ht₂ with rfl | rfl | ht₂_r
          · exact hDiag _
          · exact hSibInter
          · exact (hRestInter t₂ ht₂_r).1
          · exact hSymm _ _ hSibInter
          · exact hDiag _
          · exact (hRestInter t₂ ht₂_r).2
          · exact hSymm _ _ (hRestInter t₁ ht₁_r).1
          · exact hSymm _ _ (hRestInter t₁ ht₁_r).2
          · exact hOri.2.2.2.1 t₁ (hRest_props t₁ ht₁_r).1 t₂ (hRest_props t₂ ht₂_r).1
        · intro v hv
          by_cases hvw : v = w
          · subst hvw
            rw [hLink_w]; exact hFan_w
          · by_cases hva : v = a
            · subst hva
              rw [hLink_a_S1]
              exact hSplice_a (annLinkArrows S_rest v) (hLinkRest_no_w v) hNoInB_a
                (hFanPerm hLink_a_perm (hOri.2.2.2.2 v ha_vert))
            · by_cases hvb : v = b
              · subst hvb
                rw [hLink_b_S1]
                exact hSplice_b (annLinkArrows S_rest v) (hLinkRest_no_w v) hNoOutA_b
                  (hFanPerm hLink_b_perm (hOri.2.2.2.2 v hb_vert))
              · by_cases hvd : v = d
                · subst hvd
                  rw [hLink_d_S1]
                  exact hSplice_d (annLinkArrows S_rest v) (hLinkRest_no_w v)
                    (hFanPerm hLink_d_perm (hOri.2.2.2.2 v hd_vert))
                · have hv_S : v ∈ annSurfVerts S :=
                    ((hVerts_S1 v).mp hv).resolve_right hvw
                  exact hFanPerm (hLink_other v hvw hva hvb hvd).symm (hOri.2.2.2.2 v hv_S)
      have hCarr_S1 : annSurfCarrier S₁ = annSurfCarrier S := by
        ext y
        unfold annSurfCarrier
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨t', ht', hy⟩
          simp only [S₁, List.mem_cons] at ht'
          rcases ht' with rfl | rfl | ht_r
          · exact ⟨t_star, ht_star, hTri_tstar.symm ▸ hTri_awd_sub hy⟩
          · exact ⟨t_star, ht_star, hTri_tstar.symm ▸ hTri_wbd_sub hy⟩
          · exact ⟨t', (hRest_props t' ht_r).1, hy⟩
        · rintro ⟨t, ht, hy⟩
          rcases List.mem_cons.mp (hPerm_S.subset ht) with rfl | ht_r
          · rw [hTri_tstar, hTri_abd_eq] at hy
            rcases hy with hy1 | hy2
            · exact ⟨(a, w, d), by simp [S₁], hy1⟩
            · exact ⟨(w, b, d), by simp [S₁], hy2⟩
          · exact ⟨t, by simp [S₁, ht_r], hy⟩
      have hBdryCarr_S1 : annBdryCarrier S₁ = annBdryCarrier S := by
        ext y
        unfold annBdryCarrier
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨e', he', hy⟩
          rcases (hBdry_S1 e').mp he' with rfl | rfl | ⟨he'_S, _⟩
          · exact ⟨(a, b), hab_bdry, hSeg_aw hy⟩
          · exact ⟨(a, b), hab_bdry, hSeg_wb hy⟩
          · exact ⟨e', he'_S, hy⟩
        · rintro ⟨e, he_S, hy⟩
          by_cases he_ab : e = (a, b)
          · subst he_ab
            rw [hSeg_eq] at hy
            rcases hy with hy1 | hy2
            · exact ⟨(a, w), (hBdry_S1 (a, w)).mpr (Or.inl rfl), hy1⟩
            · exact ⟨(w, b), (hBdry_S1 (w, b)).mpr (Or.inr (Or.inl rfl)), hy2⟩
          · exact ⟨e, (hBdry_S1 e).mpr (Or.inr (Or.inr ⟨he_S, he_ab⟩)), hy⟩
      refine ⟨S₁, fun _ => hS1_ne, hOri_S1, hCarr_S1, hBdryCarr_S1, ?_, ?_, ?_, hVerts_S1, ?_⟩
      · intro t' ht'
        simp only [S₁, List.mem_cons] at ht'
        rcases ht' with rfl | rfl | ht_r
        · exact ⟨ha1, hw1, hd1⟩
        · exact ⟨hw1, hb1, hd1⟩
        · exact hPlanar t' (hRest_props t' ht_r).1
      · intro t' ht'
        simp only [S₁, List.mem_cons] at ht'
        rcases ht' with rfl | rfl | ht_r
        · exact hDet_awd
        · exact hDet_wbd
        · exact hDet t' (hRest_props t' ht_r).1
      · intro t' ht'
        simp only [S₁, List.mem_cons] at ht'
        rcases ht' with rfl | rfl | ht_r
        · exact ⟨t_star, ht_star, hTri_tstar ▸ hTri_awd_sub⟩
        · exact ⟨t_star, ht_star, hTri_tstar ▸ hTri_wbd_sub⟩
        · exact ⟨t', (hRest_props t' ht_r).1, Set.Subset.rfl⟩
      · intro e' he'
        rcases (hBdry_S1 e').mp he' with rfl | rfl | ⟨he'_S, _⟩
        · exact ⟨(a, b), hab_bdry, hSeg_aw, 0, lam, le_rfl, hlam0, le_of_lt hlam1,
            by simp, hw_eq⟩
        · exact ⟨(a, b), hab_bdry, hSeg_wb, lam, 1, le_of_lt hlam0, hlam1, le_rfl,
            hw_eq, by simp⟩
        · exact ⟨e', he'_S, Set.Subset.rfl, 0, 1, le_rfl, zero_lt_one, le_rfl,
            by simp, by simp⟩

  
  intro S ws
  induction ws generalizing S with
  | nil =>
    intro hOri hPlanar hDet _
    exact ⟨S, id, hOri, rfl, rfl, hPlanar, hDet,
      fun t' ht' => ⟨t', ht', Set.Subset.rfl⟩,
      fun v => by simp,
      fun e' he' => ⟨e', he', Set.Subset.rfl, 0, 1, le_rfl, zero_lt_one, le_rfl,
        by simp, by simp⟩⟩
  | cons w rest ih =>
    intro hOri hPlanar hDet hWs
    have hw_bdry : w ∈ annBdryCarrier S := hWs w List.mem_cons_self
    obtain ⟨S₁, hNe₁, hOri₁, hCarr₁, hBdryCarr₁, hPlanar₁, hDet₁, hSub₁, hVerts₁, hEdges₁⟩ :=
      hStep S w hOri hPlanar hDet hw_bdry
    have hWs_rest : ∀ u ∈ rest, u ∈ annBdryCarrier S₁ := by
      intro u hu
      rw [hBdryCarr₁]
      exact hWs u (List.mem_cons_of_mem w hu)
    obtain ⟨S', hNe', hOri', hCarr', hBdryCarr', hPlanar', hDet', hSub', hVerts', hEdges'⟩ :=
      ih S₁ hOri₁ hPlanar₁ hDet₁ hWs_rest
    refine ⟨S', fun hne => hNe' (hNe₁ hne), hOri', hCarr'.trans hCarr₁,
      hBdryCarr'.trans hBdryCarr₁, hPlanar', hDet', ?_, ?_, ?_⟩
    · intro t' ht'
      obtain ⟨t₁, ht₁, hsub₁⟩ := hSub' t' ht'
      obtain ⟨t, ht, hsub⟩ := hSub₁ t₁ ht₁
      exact ⟨t, ht, hsub₁.trans hsub⟩
    · intro v
      rw [hVerts' v, hVerts₁ v, List.mem_cons, or_assoc]
    · intro e' he'
      obtain ⟨e₁, he₁, hseg₁, β₁, β₂, hβ1_0, hβ12, hβ2_1, he'1, he'2⟩ := hEdges' e' he'
      obtain ⟨e, he, hseg, α₁, α₂, hα1_0, hα12, hα2_1, he1_1, he1_2⟩ := hEdges₁ e₁ he₁
      let γ₁ : ℝ := (1 - β₁) * α₁ + β₁ * α₂
      let γ₂ : ℝ := (1 - β₂) * α₁ + β₂ * α₂
      refine ⟨e, he, hseg₁.trans hseg, γ₁, γ₂, by dsimp [γ₁]; nlinarith,
        by dsimp [γ₁, γ₂]; nlinarith, by dsimp [γ₂]; nlinarith, ?_, ?_⟩
      · rw [he'1, he1_1, he1_2]
        dsimp [γ₁]
        module
      · rw [he'2, he1_1, he1_2]
        dsimp [γ₂]
        module


theorem csus_sc_frame_bdry_opposite_edge_perm : ∀ (r sgn : ℝ) (E₁ E₂ : List (R3 × R3)),
      0 < r →
      (sgn = 1 ∨ sgn = -1) →
      E₁.Nodup →
      E₂.Nodup →
      planarFrameBdry 0 r = (⋃ e ∈ E₁, segment ℝ e.1 e.2) →
      planarFrameBdry 0 r = (⋃ e ∈ E₂, segment ℝ e.1 e.2) →
      (∀ e₁ ∈ E₁, ∀ e₂ ∈ E₁, e₁ ≠ e₂ → Disjoint (openSegment ℝ e₁.1 e₁.2) (segment ℝ e₂.1 e₂.2)) →
      (∀ e₁ ∈ E₂, ∀ e₂ ∈ E₂, e₁ ≠ e₂ → Disjoint (openSegment ℝ e₁.1 e₁.2) (segment ℝ e₂.1 e₂.2)) →
      (∀ e ∈ E₁, 0 < sgn * ((e.1 0 - 2) * e.2 2 - e.1 2 * (e.2 0 - 2))) →
      (∀ e ∈ E₂, 0 < (-sgn) * ((e.1 0 - 2) * e.2 2 - e.1 2 * (e.2 0 - 2))) →
      (∀ v : R3, (∃ e ∈ E₁, v = e.1 ∨ v = e.2) ↔ (∃ e ∈ E₂, v = e.1 ∨ v = e.2)) →
      E₂.Perm (E₁.map Prod.swap) :=
by
  intro r sgn E₁ E₂ _hr _hsgn hnd₁ hnd₂ hcov₁ hcov₂ hdisj₁ hdisj₂ hori₁ hori₂ hverts
  have hExtR3 : ∀ u v : R3, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    refine PiLp.ext fun j => ?_
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
  let inOpen1D : ℝ → ℝ → ℝ → Prop := fun z x y => (x < z ∧ z < y) ∨ (y < z ∧ z < x)
  have hNotOpenSymm : ∀ {z x y : ℝ}, ¬ inOpen1D z x y → ¬ inOpen1D z y x :=
    fun h h' => h h'.symm
  have hSortedEq : ∀ u₁ v₁ u₂ v₂ m₀ : ℝ,
      u₁ < m₀ ∧ m₀ < v₁ →
      u₂ < m₀ ∧ m₀ < v₂ →
      ¬ inOpen1D u₂ u₁ v₁ →
      ¬ inOpen1D v₂ u₁ v₁ →
      ¬ inOpen1D u₁ u₂ v₂ →
      ¬ inOpen1D v₁ u₂ v₂ →
      u₁ = u₂ ∧ v₁ = v₂ := by
    intro u₁ v₁ u₂ v₂ m₀ ⟨hu₁, hv₁⟩ ⟨hu₂, hv₂⟩ hnu₂ hnv₂ hnu₁ hnv₁
    refine ⟨?_, ?_⟩
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hnu₂ (Or.inl ⟨hlt, lt_trans hu₂ hv₁⟩)
      · exact hnu₁ (Or.inl ⟨hgt, lt_trans hu₁ hv₂⟩)
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hnv₁ (Or.inl ⟨lt_trans hu₂ hv₁, hlt⟩)
      · exact hnv₂ (Or.inl ⟨lt_trans hu₁ hv₂, hgt⟩)
  have hIntervalEq : ∀ a₀ b₀ p₀ q₀ m₀ : ℝ,
      inOpen1D m₀ a₀ b₀ →
      inOpen1D m₀ p₀ q₀ →
      ¬ inOpen1D p₀ a₀ b₀ →
      ¬ inOpen1D q₀ a₀ b₀ →
      ¬ inOpen1D a₀ p₀ q₀ →
      ¬ inOpen1D b₀ p₀ q₀ →
      (a₀ = p₀ ∧ b₀ = q₀) ∨ (a₀ = q₀ ∧ b₀ = p₀) := by
    intro a₀ b₀ p₀ q₀ m₀ hm_ab hm_pq hnp hnq hna hnb
    rcases hm_ab with hab | hba <;> rcases hm_pq with hpq | hqp
    · exact Or.inl (hSortedEq a₀ b₀ p₀ q₀ m₀ hab hpq hnp hnq hna hnb)
    · exact Or.inr (hSortedEq a₀ b₀ q₀ p₀ m₀ hab hqp hnq hnp
        (hNotOpenSymm hna) (hNotOpenSymm hnb))
    · have h := hSortedEq b₀ a₀ p₀ q₀ m₀ hba hpq
        (hNotOpenSymm hnp) (hNotOpenSymm hnq) hnb hna
      exact Or.inr ⟨h.2, h.1⟩
    · have h := hSortedEq b₀ a₀ q₀ p₀ m₀ hba hqp
        (hNotOpenSymm hnq) (hNotOpenSymm hnp) (hNotOpenSymm hnb) (hNotOpenSymm hna)
      exact Or.inl ⟨h.2, h.1⟩
  have hOpenSegCollin : ∀ (i : Fin 3) (u x y : R3),
      x ≠ y →
      (∀ j : Fin 3, j ≠ i → u j = x j ∧ y j = x j) →
      (u ∈ openSegment ℝ x y ↔ inOpen1D (u i) (x i) (y i)) := by
    intro i u x y hxy hother
    have hxi_ne : x i ≠ y i := by
      intro hEq
      apply hxy
      refine PiLp.ext fun j => ?_
      by_cases hji : j = i
      · subst j; exact hEq
      · exact (hother j hji).2.symm
    constructor
    · rintro ⟨α, β, hα, hβ, hαβ, hcomb⟩
      have hci : α * x i + β * y i = u i := by
        have := congr_arg (fun z : R3 => z i) hcomb
        simpa [PiLp.add_apply, PiLp.smul_apply] using this
      have hdiff1 : u i - x i = β * (y i - x i) := by
        calc u i - x i = (α * x i + β * y i) - (α + β) * x i := by rw [hci, hαβ, one_mul]
          _ = β * (y i - x i) := by ring
      have hdiff2 : y i - u i = α * (y i - x i) := by
        calc y i - u i = (α + β) * y i - (α * x i + β * y i) := by rw [hci, hαβ, one_mul]
          _ = α * (y i - x i) := by ring
      rcases lt_or_gt_of_ne hxi_ne with hlt | hgt
      · have h1 : 0 < β * (y i - x i) := mul_pos hβ (sub_pos.mpr hlt)
        have h2 : 0 < α * (y i - x i) := mul_pos hα (sub_pos.mpr hlt)
        exact Or.inl ⟨by linarith, by linarith⟩
      · have h1 : 0 < α * (x i - y i) := mul_pos hα (sub_pos.mpr hgt)
        have h2 : 0 < β * (x i - y i) := mul_pos hβ (sub_pos.mpr hgt)
        have hdiff1' : x i - u i = β * (x i - y i) := by linarith
        have hdiff2' : u i - y i = α * (x i - y i) := by linarith
        exact Or.inr ⟨by linarith, by linarith⟩
    · intro hin
      let α : ℝ := (y i - u i) / (y i - x i)
      let β : ℝ := (u i - x i) / (y i - x i)
      have hαβ_pos : 0 < α ∧ 0 < β ∧ y i - x i ≠ 0 := by
        rcases hin with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hd : 0 < y i - x i := by linarith
          exact ⟨div_pos (by linarith) hd, div_pos (by linarith) hd, ne_of_gt hd⟩
        · have hd : y i - x i < 0 := by linarith
          exact ⟨div_pos_of_neg_of_neg (by linarith) hd,
            div_pos_of_neg_of_neg (by linarith) hd, ne_of_lt hd⟩
      rcases hαβ_pos with ⟨hα, hβ, hne⟩
      have hαβ : α + β = 1 := by
        dsimp only [α, β]
        rw [← add_div, show (y i - u i) + (u i - x i) = y i - x i by ring, div_self hne]
      refine ⟨α, β, hα, hβ, hαβ, PiLp.ext fun j => ?_⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      by_cases hji : j = i
      · subst j
        dsimp only [α, β]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
            show (y i - u i) * x i + (u i - x i) * y i = u i * (y i - x i) by ring,
            mul_div_cancel_right₀ _ hne]
      · obtain ⟨huj, hyj⟩ := hother j hji
        rw [hyj, huj, ← add_mul, hαβ, one_mul]
  have hExtreme : ∀ (X Y V B : ℝ),
      -B ≤ X → X ≤ B → -B ≤ Y → Y ≤ B → |V| = B →
      (∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α + β = 1 ∧ α * X + β * Y = V) →
      X = V ∧ Y = V := by
    rintro X Y V B hXlo hXhi hYlo hYhi hVabs ⟨α, β, hα, hβ, hαβ, hcomb⟩
    rcases le_or_gt 0 V with hV0 | hV0
    · have hVB : V = B := by rwa [abs_of_nonneg hV0] at hVabs
      have hsum : α * (B - X) + β * (B - Y) = 0 := by
        calc α * (B - X) + β * (B - Y)
            = (α + β) * B - (α * X + β * Y) := by ring
          _ = 1 * B - V := by rw [hαβ, hcomb]
          _ = 0 := by linarith
      have hnnX : 0 ≤ α * (B - X) := mul_nonneg (le_of_lt hα) (by linarith)
      have hnnY : 0 ≤ β * (B - Y) := mul_nonneg (le_of_lt hβ) (by linarith)
      have hXeq : X = B := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : 0 < α * (B - X) := mul_pos hα (by linarith)
          linarith
        · linarith
      have hYeq : Y = B := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : 0 < β * (B - Y) := mul_pos hβ (by linarith)
          linarith
        · linarith
      exact ⟨hXeq.trans hVB.symm, hYeq.trans hVB.symm⟩
    · have hVB : V = -B := by
        rw [abs_of_neg hV0] at hVabs
        linarith
      have hsum : α * (X + B) + β * (Y + B) = 0 := by
        calc α * (X + B) + β * (Y + B)
            = (α * X + β * Y) + (α + β) * B := by ring
          _ = V + 1 * B := by rw [hcomb, hαβ]
          _ = 0 := by linarith
      have hnnX : 0 ≤ α * (X + B) := mul_nonneg (le_of_lt hα) (by linarith)
      have hnnY : 0 ≤ β * (Y + B) := mul_nonneg (le_of_lt hβ) (by linarith)
      have hXeq : X = -B := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith
        · have : 0 < α * (X + B) := mul_pos hα (by linarith)
          linarith
      have hYeq : Y = -B := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith
        · have : 0 < β * (Y + B) := mul_pos hβ (by linarith)
          linarith
      exact ⟨hXeq.trans hVB.symm, hYeq.trans hVB.symm⟩
  have hPin0 : ∀ x y v : R3,
      x ∈ planarFrameBdry 0 r →
      y ∈ planarFrameBdry 0 r →
      v ∈ openSegment ℝ x y →
      |v 0 - 2| = r →
      x 0 = v 0 ∧ y 0 = v 0 := by
    rintro x y v hx hy ⟨α, β, hα, hβ, hαβ, hcomb⟩ hv0
    have hx_b := abs_le.mp (hx.1 ▸ le_max_left (|x 0 - 2|) (|x 2|))
    have hy_b := abs_le.mp (hy.1 ▸ le_max_left (|y 0 - 2|) (|y 2|))
    have hc0 : α * x 0 + β * y 0 = v 0 := by
      have := congr_arg (fun z : R3 => z 0) hcomb
      simpa [PiLp.add_apply, PiLp.smul_apply] using this
    have hc0' : α * (x 0 - 2) + β * (y 0 - 2) = v 0 - 2 := by
      calc α * (x 0 - 2) + β * (y 0 - 2) = (α * x 0 + β * y 0) - 2 * (α + β) := by ring
        _ = v 0 - 2 := by rw [hc0, hαβ]; ring
    obtain ⟨h1, h2⟩ := hExtreme (x 0 - 2) (y 0 - 2) (v 0 - 2) r
      hx_b.1 hx_b.2 hy_b.1 hy_b.2 hv0 ⟨α, β, hα, hβ, hαβ, hc0'⟩
    exact ⟨by linarith, by linarith⟩
  have hPin2 : ∀ x y v : R3,
      x ∈ planarFrameBdry 0 r →
      y ∈ planarFrameBdry 0 r →
      v ∈ openSegment ℝ x y →
      |v 2| = r →
      x 2 = v 2 ∧ y 2 = v 2 := by
    rintro x y v hx hy ⟨α, β, hα, hβ, hαβ, hcomb⟩ hv2
    have hx_b := abs_le.mp (hx.1 ▸ le_max_right (|x 0 - 2|) (|x 2|))
    have hy_b := abs_le.mp (hy.1 ▸ le_max_right (|y 0 - 2|) (|y 2|))
    have hc2 : α * x 2 + β * y 2 = v 2 := by
      have := congr_arg (fun z : R3 => z 2) hcomb
      simpa [PiLp.add_apply, PiLp.smul_apply] using this
    exact hExtreme (x 2) (y 2) (v 2) r hx_b.1 hx_b.2 hy_b.1 hy_b.2 hv2 ⟨α, β, hα, hβ, hαβ, hc2⟩
  have hSub : ∀ (s : ℝ) (L₁ L₂ : List (R3 × R3)),
      planarFrameBdry 0 r = (⋃ e ∈ L₁, segment ℝ e.1 e.2) →
      planarFrameBdry 0 r = (⋃ e ∈ L₂, segment ℝ e.1 e.2) →
      (∀ e₁ ∈ L₁, ∀ e₂ ∈ L₁, e₁ ≠ e₂ → Disjoint (openSegment ℝ e₁.1 e₁.2) (segment ℝ e₂.1 e₂.2)) →
      (∀ e₁ ∈ L₂, ∀ e₂ ∈ L₂, e₁ ≠ e₂ → Disjoint (openSegment ℝ e₁.1 e₁.2) (segment ℝ e₂.1 e₂.2)) →
      (∀ e ∈ L₁, 0 < s * ((e.1 0 - 2) * e.2 2 - e.1 2 * (e.2 0 - 2))) →
      (∀ e ∈ L₂, 0 < (-s) * ((e.1 0 - 2) * e.2 2 - e.1 2 * (e.2 0 - 2))) →
      (∀ v : R3, (∃ e ∈ L₁, v = e.1 ∨ v = e.2) ↔ (∃ e ∈ L₂, v = e.1 ∨ v = e.2)) →
      ∀ a b : R3, (a, b) ∈ L₂ → (b, a) ∈ L₁ := by
    intro s L₁ L₂ hc₁ hc₂ hd₁ hd₂ ho₁ ho₂ hv a b he
    have hEdgeNe : ∀ (t : ℝ) (L : List (R3 × R3)),
        (∀ e ∈ L, 0 < t * ((e.1 0 - 2) * e.2 2 - e.1 2 * (e.2 0 - 2))) →
        ∀ u w : R3, (u, w) ∈ L → u ≠ w := by
      intro t L ho u w huw hEq
      have hpos := ho (u, w) huw
      subst w
      have hzero : t * ((u 0 - 2) * u 2 - u 2 * (u 0 - 2)) = 0 := by ring
      linarith
    have hab_ne : a ≠ b := hEdgeNe (-s) L₂ ho₂ a b he
    have hSegBdry₁ : ∀ e ∈ L₁, ∀ z ∈ segment ℝ e.1 e.2, z ∈ planarFrameBdry 0 r := by
      intro e he' z hz
      rw [hc₁]
      exact Set.mem_biUnion he' hz
    have hSegBdry₂ : ∀ e ∈ L₂, ∀ z ∈ segment ℝ e.1 e.2, z ∈ planarFrameBdry 0 r := by
      intro e he' z hz
      rw [hc₂]
      exact Set.mem_biUnion he' hz
    have ha_bdry : a ∈ planarFrameBdry 0 r := hSegBdry₂ (a, b) he a (left_mem_segment ℝ a b)
    have hb_bdry : b ∈ planarFrameBdry 0 r := hSegBdry₂ (a, b) he b (right_mem_segment ℝ a b)
    have hNotOpenAB : ∀ v : R3, (∃ d ∈ L₁, v = d.1 ∨ v = d.2) → v ∉ openSegment ℝ a b := by
      intro v hv₁ hv_open
      obtain ⟨e', he', hve'⟩ := (hv v).mp hv₁
      have hv_seg : v ∈ segment ℝ e'.1 e'.2 := by
        rcases hve' with rfl | rfl
        · exact left_mem_segment ℝ e'.1 e'.2
        · exact right_mem_segment ℝ e'.1 e'.2
      by_cases hne : e' = (a, b)
      · subst e'
        rcases hve' with rfl | rfl
        · exact hab_ne (left_mem_openSegment_iff.mp hv_open)
        · exact hab_ne (right_mem_openSegment_iff.mp hv_open)
      · exact Set.disjoint_left.mp (hd₂ (a, b) he e' he' (Ne.symm hne)) hv_open hv_seg
    let m : R3 := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
    have hm_open_ab : m ∈ openSegment ℝ a b :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hm_bdry : m ∈ planarFrameBdry 0 r :=
      hSegBdry₂ (a, b) he m (openSegment_subset_segment ℝ a b hm_open_ab)
    have hm_union₁ : m ∈ ⋃ d ∈ L₁, segment ℝ d.1 d.2 := hc₁ ▸ hm_bdry
    obtain ⟨⟨p, q⟩, hd, hm_seg_pq⟩ := Set.mem_iUnion₂.mp hm_union₁
    have hpq_ne : p ≠ q := hEdgeNe s L₁ ho₁ p q hd
    have hp_bdry : p ∈ planarFrameBdry 0 r := hSegBdry₁ (p, q) hd p (left_mem_segment ℝ p q)
    have hq_bdry : q ∈ planarFrameBdry 0 r := hSegBdry₁ (p, q) hd q (right_mem_segment ℝ p q)
    have hp_not_ab : p ∉ openSegment ℝ a b := hNotOpenAB p ⟨(p, q), hd, Or.inl rfl⟩
    have hq_not_ab : q ∉ openSegment ℝ a b := hNotOpenAB q ⟨(p, q), hd, Or.inr rfl⟩
    have hpm_ne : p ≠ m := fun hEq => hp_not_ab (hEq ▸ hm_open_ab)
    have hqm_ne : q ≠ m := fun hEq => hq_not_ab (hEq ▸ hm_open_ab)
    have hm_open_pq : m ∈ openSegment ℝ p q :=
      mem_openSegment_of_ne_left_right hpm_ne hqm_ne hm_seg_pq
    have hNotOpenPQ : ∀ v : R3, (∃ e' ∈ L₂, v = e'.1 ∨ v = e'.2) → v ∉ openSegment ℝ p q := by
      intro v hv₂ hv_open
      obtain ⟨d', hd', hvd'⟩ := (hv v).mpr hv₂
      have hv_seg : v ∈ segment ℝ d'.1 d'.2 := by
        rcases hvd' with rfl | rfl
        · exact left_mem_segment ℝ d'.1 d'.2
        · exact right_mem_segment ℝ d'.1 d'.2
      by_cases hne : d' = (p, q)
      · subst d'
        rcases hvd' with rfl | rfl
        · exact hpq_ne (left_mem_openSegment_iff.mp hv_open)
        · exact hpq_ne (right_mem_openSegment_iff.mp hv_open)
      · exact Set.disjoint_left.mp (hd₁ (p, q) hd d' hd' (Ne.symm hne)) hv_open hv_seg
    have ha_not_pq : a ∉ openSegment ℝ p q := hNotOpenPQ a ⟨(a, b), he, Or.inl rfl⟩
    have hb_not_pq : b ∉ openSegment ℝ p q := hNotOpenPQ b ⟨(a, b), he, Or.inr rfl⟩
    have hPairEq : (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by
      rcases max_choice (|m 0 - 2|) (|m 2|) with hmax0 | hmax2
      · have hm0_r : |m 0 - 2| = r := hmax0.symm.trans hm_bdry.1
        obtain ⟨ha0, hb0⟩ := hPin0 a b m ha_bdry hb_bdry hm_open_ab hm0_r
        obtain ⟨hp0, hq0⟩ := hPin0 p q m hp_bdry hq_bdry hm_open_pq hm0_r
        have hOther : ∀ u x y : R3,
            u 0 = m 0 → u 1 = 0 → x 0 = m 0 → x 1 = 0 → y 0 = m 0 → y 1 = 0 →
            ∀ j : Fin 3, j ≠ 2 → u j = x j ∧ y j = x j := by
          intro u x y hu0 hu1 hx0 hx1 hy0 hy1 j hj
          fin_cases j
          · exact ⟨hu0.trans hx0.symm, hy0.trans hx0.symm⟩
          · exact ⟨hu1.trans hx1.symm, hy1.trans hx1.symm⟩
          · exact absurd rfl hj
        have h1 := (hOpenSegCollin 2 m a b hab_ne
          (hOther m a b rfl hm_bdry.2 ha0 ha_bdry.2 hb0 hb_bdry.2)).mp hm_open_ab
        have h2 := (hOpenSegCollin 2 m p q hpq_ne
          (hOther m p q rfl hm_bdry.2 hp0 hp_bdry.2 hq0 hq_bdry.2)).mp hm_open_pq
        have h3 := mt (hOpenSegCollin 2 p a b hab_ne
          (hOther p a b hp0 hp_bdry.2 ha0 ha_bdry.2 hb0 hb_bdry.2)).mpr hp_not_ab
        have h4 := mt (hOpenSegCollin 2 q a b hab_ne
          (hOther q a b hq0 hq_bdry.2 ha0 ha_bdry.2 hb0 hb_bdry.2)).mpr hq_not_ab
        have h5 := mt (hOpenSegCollin 2 a p q hpq_ne
          (hOther a p q ha0 ha_bdry.2 hp0 hp_bdry.2 hq0 hq_bdry.2)).mpr ha_not_pq
        have h6 := mt (hOpenSegCollin 2 b p q hpq_ne
          (hOther b p q hb0 hb_bdry.2 hp0 hp_bdry.2 hq0 hq_bdry.2)).mpr hb_not_pq
        rcases hIntervalEq (a 2) (b 2) (p 2) (q 2) (m 2) h1 h2 h3 h4 h5 h6 with
          ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
        · exact Or.inl ⟨hExtR3 a p (ha0.trans hp0.symm) (ha_bdry.2.trans hp_bdry.2.symm) ha2,
            hExtR3 b q (hb0.trans hq0.symm) (hb_bdry.2.trans hq_bdry.2.symm) hb2⟩
        · exact Or.inr ⟨hExtR3 a q (ha0.trans hq0.symm) (ha_bdry.2.trans hq_bdry.2.symm) ha2,
            hExtR3 b p (hb0.trans hp0.symm) (hb_bdry.2.trans hp_bdry.2.symm) hb2⟩
      · have hm2_r : |m 2| = r := hmax2.symm.trans hm_bdry.1
        obtain ⟨ha2, hb2⟩ := hPin2 a b m ha_bdry hb_bdry hm_open_ab hm2_r
        obtain ⟨hp2, hq2⟩ := hPin2 p q m hp_bdry hq_bdry hm_open_pq hm2_r
        have hOther : ∀ u x y : R3,
            u 1 = 0 → u 2 = m 2 → x 1 = 0 → x 2 = m 2 → y 1 = 0 → y 2 = m 2 →
            ∀ j : Fin 3, j ≠ 0 → u j = x j ∧ y j = x j := by
          intro u x y hu1 hu2 hx1 hx2 hy1 hy2 j hj
          fin_cases j
          · exact absurd rfl hj
          · exact ⟨hu1.trans hx1.symm, hy1.trans hx1.symm⟩
          · exact ⟨hu2.trans hx2.symm, hy2.trans hx2.symm⟩
        have h1 := (hOpenSegCollin 0 m a b hab_ne
          (hOther m a b hm_bdry.2 rfl ha_bdry.2 ha2 hb_bdry.2 hb2)).mp hm_open_ab
        have h2 := (hOpenSegCollin 0 m p q hpq_ne
          (hOther m p q hm_bdry.2 rfl hp_bdry.2 hp2 hq_bdry.2 hq2)).mp hm_open_pq
        have h3 := mt (hOpenSegCollin 0 p a b hab_ne
          (hOther p a b hp_bdry.2 hp2 ha_bdry.2 ha2 hb_bdry.2 hb2)).mpr hp_not_ab
        have h4 := mt (hOpenSegCollin 0 q a b hab_ne
          (hOther q a b hq_bdry.2 hq2 ha_bdry.2 ha2 hb_bdry.2 hb2)).mpr hq_not_ab
        have h5 := mt (hOpenSegCollin 0 a p q hpq_ne
          (hOther a p q ha_bdry.2 ha2 hp_bdry.2 hp2 hq_bdry.2 hq2)).mpr ha_not_pq
        have h6 := mt (hOpenSegCollin 0 b p q hpq_ne
          (hOther b p q hb_bdry.2 hb2 hp_bdry.2 hp2 hq_bdry.2 hq2)).mpr hb_not_pq
        rcases hIntervalEq (a 0) (b 0) (p 0) (q 0) (m 0) h1 h2 h3 h4 h5 h6 with
          ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
        · exact Or.inl ⟨hExtR3 a p ha0 (ha_bdry.2.trans hp_bdry.2.symm) (ha2.trans hp2.symm),
            hExtR3 b q hb0 (hb_bdry.2.trans hq_bdry.2.symm) (hb2.trans hq2.symm)⟩
        · exact Or.inr ⟨hExtR3 a q ha0 (ha_bdry.2.trans hq_bdry.2.symm) (ha2.trans hq2.symm),
            hExtR3 b p hb0 (hb_bdry.2.trans hp_bdry.2.symm) (hb2.trans hp2.symm)⟩
    rcases hPairEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exfalso
      have hpos1 := ho₁ (a, b) hd
      have hpos2 := ho₂ (a, b) he
      rw [neg_mul] at hpos2
      linarith
    · exact hd
  have hnd_swap : (E₁.map Prod.swap).Nodup := hnd₁.map Prod.swap_injective
  refine (List.perm_ext_iff_of_nodup hnd₂ hnd_swap).mpr ?_
  rintro ⟨a, b⟩
  constructor
  · intro he₂
    exact List.mem_map.mpr ⟨(b, a),
      hSub sgn E₁ E₂ hcov₁ hcov₂ hdisj₁ hdisj₂ hori₁ hori₂ hverts a b he₂, rfl⟩
  · intro he_swap
    rcases List.mem_map.mp he_swap with ⟨d, hd₁, hdeq⟩
    have hd_ba : d = (b, a) := by
      have := congr_arg Prod.swap hdeq
      simpa [Prod.swap_swap] using this
    rw [hd_ba] at hd₁
    have hori₁' : ∀ e ∈ E₁, 0 < (-(-sgn)) * ((e.1 0 - 2) * e.2 2 - e.1 2 * (e.2 0 - 2)) := by
      intro e he
      rw [neg_neg]
      exact hori₁ e he
    exact hSub (-sgn) E₂ E₁ hcov₂ hcov₁ hdisj₂ hdisj₁ hori₂ hori₁'
      (fun v => (hverts v).symm) b a hd₁


theorem csus_sc_ramp_map_and_zone_affinity : ∀ (c c_s r_sh1 r_sh2 r_lo r_z1 r_z2 r_hi : ℝ) (flatAtLo : Bool)
      (β Φ_col : R3 → R3) (cells_β : List PolyCell3) (E_tgt : List (R3 × R3)),
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      c_s ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      1 / 4 ≤ r_sh1 →
      r_sh1 ≤ r_lo →
      19 / 64 ≤ r_lo →
      r_lo < r_z1 →
      r_z1 < r_z2 →
      r_z2 < r_hi →
      r_hi ≤ 29 / 64 →
      r_hi ≤ r_sh2 →
      r_sh2 ≤ 1 / 2 →
      IsPolyCellPartition (plTorusShell r_sh1 r_sh2) cells_β →
      (∀ H ∈ cells_β, ∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn β B (polyCellSet H)) →
      Set.InjOn β (plTorusShell r_sh1 r_sh2) →
      (∀ u ∈ plTorusShell r_sh1 r_sh2, Φ_col (β u) = u) →
      (let r_seam := if flatAtLo then r_hi else r_lo
       let r_free := if flatAtLo then r_lo else r_hi
       let r_buf := if flatAtLo then (r_z2 + r_hi) / 2 else (r_lo + r_z1) / 2
       (∀ e ∈ E_tgt,
         e.1 ≠ e.2 ∧
         Φ_col e.1 ∈ planarFrameBdry c_s r_seam ∧
         Φ_col e.2 ∈ planarFrameBdry c_s r_seam ∧
         β '' segment ℝ (Φ_col e.1) (Φ_col e.2) = segment ℝ e.1 e.2 ∧
         (((Φ_col e.1) 0 - 2 ≤ (Φ_col e.1) 2 ∧ (Φ_col e.2) 0 - 2 ≤ (Φ_col e.2) 2) ∨
          ((Φ_col e.1) 2 ≤ (Φ_col e.1) 0 - 2 ∧ (Φ_col e.2) 2 ≤ (Φ_col e.2) 0 - 2)) ∧
         (((Φ_col e.1) 0 - 2 ≤ -((Φ_col e.1) 2) ∧ (Φ_col e.2) 0 - 2 ≤ -((Φ_col e.2) 2)) ∨
          (-((Φ_col e.1) 2) ≤ (Φ_col e.1) 0 - 2 ∧ -((Φ_col e.2) 2) ≤ (Φ_col e.2) 0 - 2)) ∧
         ∀ H ∈ cells_β, ∀ h ∈ H,
           (∀ u ∈ segment ℝ (Φ_col e.1) (Φ_col e.2), inner ℝ h.1 u ≤ h.2) ∨
           (∀ u ∈ segment ℝ (Φ_col e.1) (Φ_col e.2), h.2 ≤ inner ℝ h.1 u)) →
       (∀ e ∈ E_tgt, β (Φ_col e.1) = e.1 ∧ β (Φ_col e.2) = e.2) ∧
       ∃ (Υ : R3 → R3) (planes_match planes_ramp : List (R3 × ℝ)),
         Continuous Υ ∧
         Set.InjOn Υ {v : R3 | v 1 = 0} ∧
         (∀ v ∈ planarFrame 0 r_lo r_hi,
           Υ v ∈ plTorusShell r_lo r_hi ∧
           Υ v ∈ plTorusShell r_sh1 r_sh2 ∧
           (Υ v) 0 = v 0 ∧
           (Υ v) 2 = v 2 ∧
           0 ≤ (Υ v) 0 ∧
           plTorusDist (Υ v) = max (|v 0 - 2|) (|v 2|)) ∧
         (∀ v ∈ planarFrame 0 r_lo r_hi,
           (if flatAtLo then r_z2 ≤ max (|v 0 - 2|) (|v 2|) else max (|v 0 - 2|) (|v 2|) ≤ r_z1) →
           Υ v = BraidClosure.mkR3 (v 0) c_s (v 2)) ∧
         (∀ v ∈ planarFrame 0 r_lo r_hi,
           (if flatAtLo then max (|v 0 - 2|) (|v 2|) ≤ r_z1 else r_z2 ≤ max (|v 0 - 2|) (|v 2|)) →
           Υ v = BraidClosure.mkR3 (v 0) c (v 2)) ∧
         Υ '' planarFrameBdry 0 r_free = {u : R3 | u ∈ plTorusBdry r_free ∧ 0 ≤ u 0 ∧ u 1 = c} ∧
         (if flatAtLo then
            Υ '' {v : R3 | v ∈ planarFrame 0 r_lo r_hi ∧ max (|v 0 - 2|) (|v 2|) ≤ r_z1} =
              {u : R3 | u ∈ plTorusShell r_lo r_z1 ∧ 0 ≤ u 0 ∧ u 1 = c}
          else
            Υ '' {v : R3 | v ∈ planarFrame 0 r_lo r_hi ∧ r_z2 ≤ max (|v 0 - 2|) (|v 2|)} =
              {u : R3 | u ∈ plTorusShell r_z2 r_hi ∧ 0 ≤ u 0 ∧ u 1 = c}) ∧
         (∀ p ∈ planes_match, p ∈ planes_ramp) ∧
         (∀ e ∈ E_tgt, ∀ p ∈ planes_match,
           (∀ v ∈ segment ℝ (BraidClosure.mkR3 ((Φ_col e.1) 0) 0 ((Φ_col e.1) 2))
                            (BraidClosure.mkR3 ((Φ_col e.2) 0) 0 ((Φ_col e.2) 2)),
             inner ℝ p.1 v ≤ p.2) ∨
           (∀ v ∈ segment ℝ (BraidClosure.mkR3 ((Φ_col e.1) 0) 0 ((Φ_col e.1) 2))
                            (BraidClosure.mkR3 ((Φ_col e.2) 0) 0 ((Φ_col e.2) 2)),
             p.2 ≤ inner ℝ p.1 v)) ∧
         (∀ t : AnnTri3,
           annTriSet t ⊆ planarFrame 0 (if flatAtLo then r_buf else r_lo) (if flatAtLo then r_hi else r_buf) →
           (∀ p ∈ planes_match,
             (∀ v ∈ annTriSet t, inner ℝ p.1 v ≤ p.2) ∨
             (∀ v ∈ annTriSet t, p.2 ≤ inner ℝ p.1 v)) →
           ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn (fun v => β (Υ v)) A (annTriSet t)) ∧
         (∀ t : AnnTri3,
           ((∀ v ∈ annTriSet t, v 1 = 0 ∧ r_lo ≤ v 0 - 2 ∧ v 0 - 2 ≤ r_hi ∧ |v 2| ≤ v 0 - 2) ∨
            (∀ v ∈ annTriSet t, v 1 = 0 ∧ r_lo ≤ v 2 ∧ v 2 ≤ r_hi ∧ |v 0 - 2| ≤ v 2) ∨
            (∀ v ∈ annTriSet t, v 1 = 0 ∧ r_lo ≤ 2 - v 0 ∧ 2 - v 0 ≤ r_hi ∧ |v 2| ≤ 2 - v 0) ∨
            (∀ v ∈ annTriSet t, v 1 = 0 ∧ r_lo ≤ -v 2 ∧ -v 2 ≤ r_hi ∧ |v 0 - 2| ≤ -v 2)) →
           (∀ p ∈ planes_ramp,
             (∀ v ∈ annTriSet t, inner ℝ p.1 v ≤ p.2) ∨
             (∀ v ∈ annTriSet t, p.2 ≤ inner ℝ p.1 v)) →
           ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn (fun v => β (Υ v)) A (annTriSet t))) :=
by
  classical
  intro c c_s r_sh1 r_sh2 r_lo r_z1 r_z2 r_hi flatAtLo β Φ_col cells_β E_tgt
  intro hc hc_s _hr_sh1_lo0 hr_sh1_lo hr_lo_19 hr_lo_z1 hr_z1_z2 hr_z2_hi hr_hi_29 hr_hi_sh2 hr_sh2_12
  intro hPart_β hAff_β _hInj_β hInv_β
  dsimp only
  set r_seam : ℝ := if flatAtLo then r_hi else r_lo
  set r_free : ℝ := if flatAtLo then r_lo else r_hi
  set r_buf : ℝ := if flatAtLo then (r_z2 + r_hi) / 2 else (r_lo + r_z1) / 2
  intro hEtgt

  have hExtR3 : ∀ u v : R3, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hInnerR3 : ∀ p q : R3, inner ℝ p q = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 := by
    intro p q
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    ring

  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun x y z => by simp [BraidClosure.mkR3]
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun x y z => by simp [BraidClosure.mkR3]
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun x y z => by simp [BraidClosure.mkR3]

  have hAddR3 : ∀ (x y : R3) (i : Fin 3), (x + y) i = x i + y i :=
    fun x y i => by simp [PiLp.add_apply]
  have hSmulR3 : ∀ (a : ℝ) (x : R3) (i : Fin 3), (a • x) i = a * x i :=
    fun a x i => by simp [PiLp.smul_apply, smul_eq_mul]

  have hr_seam_bounds : r_lo ≤ r_seam ∧ r_seam ≤ r_hi := by
    dsimp [r_seam]; cases flatAtLo <;> simp <;> linarith
  have hr_free_bounds : r_lo ≤ r_free ∧ r_free ≤ r_hi := by
    dsimp [r_free]; cases flatAtLo <;> simp <;> linarith
  have hc_abs : |c| ≤ 1 / 64 := abs_le.mpr ⟨le_of_lt hc.1, le_of_lt hc.2⟩
  have hcs_abs : |c_s| ≤ 1 / 64 := abs_le.mpr ⟨le_of_lt hc_s.1, le_of_lt hc_s.2⟩
  have hdr_pos : 0 < r_z2 - r_z1 := sub_pos.mpr hr_z1_z2

  have hDist_of_r2D : ∀ u : R3, |u 1| ≤ 1 / 64 → max (|u 0 - 2|) (|u 2|) ≤ 1 / 2 →
      0 ≤ u 0 ∧ plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
    intro u hu1 hr
    have hu0_abs : |u 0 - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hr
    have hu0_lo : 3 / 2 ≤ u 0 := by linarith [(abs_le.mp hu0_abs).1]
    have hu0_nonneg : 0 ≤ u 0 := by linarith
    have hmax01 : max (|u 0|) (|u 1|) = u 0 := by
      rw [abs_of_nonneg hu0_nonneg]
      exact max_eq_left (by linarith)
    refine ⟨hu0_nonneg, ?_⟩
    unfold plTorusDist
    rw [hmax01]

  have hR2D_of_dist : ∀ u : R3, |u 1| ≤ 1 / 64 → 0 ≤ u 0 → plTorusDist u ≤ 1 / 2 →
      plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
    intro u hu1 hu0 hd
    unfold plTorusDist at hd ⊢
    have h1 : |max (|u 0|) (|u 1|) - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hd
    have hm_lo : 3 / 2 ≤ max (|u 0|) (|u 1|) := by linarith [(abs_le.mp h1).1]
    rcases max_choice (|u 0|) (|u 1|) with hm | hm
    · rw [hm, abs_of_nonneg hu0]
    · exfalso
      rw [hm] at hm_lo
      linarith

  
  have hP_end : ∀ e ∈ E_tgt, β (Φ_col e.1) = e.1 ∧ β (Φ_col e.2) = e.2 := by
    intro e he
    rcases hEtgt e he with ⟨hne, hu1_b, hu2_b, hβ_seg, hDiag1, hDiag2, hCellSign⟩
    set u₁ : R3 := Φ_col e.1
    set u₂ : R3 := Φ_col e.2
    have hu1_r : max (|u₁ 0 - 2|) (|u₁ 2|) = r_seam := hu1_b.1
    have hu1_1 : u₁ 1 = c_s := hu1_b.2
    have hu2_r : max (|u₂ 0 - 2|) (|u₂ 2|) = r_seam := hu2_b.1
    have hu2_1 : u₂ 1 = c_s := hu2_b.2
    have hx1_le : |u₁ 0 - 2| ≤ r_seam := by rw [← hu1_r]; exact le_max_left _ _
    have hz1_le : |u₁ 2| ≤ r_seam := by rw [← hu1_r]; exact le_max_right _ _
    have hx2_le : |u₂ 0 - 2| ≤ r_seam := by rw [← hu2_r]; exact le_max_left _ _
    have hz2_le : |u₂ 2| ≤ r_seam := by rw [← hu2_r]; exact le_max_right _ _
    have hSide : (u₁ 0 - 2 = u₂ 0 - 2 ∧ |u₁ 0 - 2| = r_seam) ∨
        (u₁ 2 = u₂ 2 ∧ |u₁ 2| = r_seam) := by
      rcases hDiag1 with ⟨hd1_1, hd1_2⟩ | ⟨hd1_1, hd1_2⟩ <;>
        rcases hDiag2 with ⟨hd2_1, hd2_2⟩ | ⟨hd2_1, hd2_2⟩
      · left
        have habs1 : |u₁ 2| ≤ -(u₁ 0 - 2) := abs_le.mpr ⟨by linarith, by linarith⟩
        have habs2 : |u₂ 2| ≤ -(u₂ 0 - 2) := abs_le.mpr ⟨by linarith, by linarith⟩
        have hnp1 : u₁ 0 - 2 ≤ 0 := by linarith [abs_nonneg (u₁ 2)]
        have hnp2 : u₂ 0 - 2 ≤ 0 := by linarith [abs_nonneg (u₂ 2)]
        have hr1 : -(u₁ 0 - 2) = r_seam := by
          have := hu1_r; rw [abs_of_nonpos hnp1, max_eq_left habs1] at this; exact this
        have hr2 : -(u₂ 0 - 2) = r_seam := by
          have := hu2_r; rw [abs_of_nonpos hnp2, max_eq_left habs2] at this; exact this
        exact ⟨by linarith, by rw [abs_of_nonpos hnp1, hr1]⟩
      · right
        have habs1 : |u₁ 0 - 2| ≤ u₁ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        have habs2 : |u₂ 0 - 2| ≤ u₂ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hnn1 : 0 ≤ u₁ 2 := by linarith [abs_nonneg (u₁ 0 - 2)]
        have hnn2 : 0 ≤ u₂ 2 := by linarith [abs_nonneg (u₂ 0 - 2)]
        have hr1 : u₁ 2 = r_seam := by
          have := hu1_r; rw [abs_of_nonneg hnn1, max_eq_right habs1] at this; exact this
        have hr2 : u₂ 2 = r_seam := by
          have := hu2_r; rw [abs_of_nonneg hnn2, max_eq_right habs2] at this; exact this
        exact ⟨by linarith, by rw [abs_of_nonneg hnn1, hr1]⟩
      · right
        have habs1 : |u₁ 0 - 2| ≤ -u₁ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        have habs2 : |u₂ 0 - 2| ≤ -u₂ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hnp1 : u₁ 2 ≤ 0 := by linarith [abs_nonneg (u₁ 0 - 2)]
        have hnp2 : u₂ 2 ≤ 0 := by linarith [abs_nonneg (u₂ 0 - 2)]
        have hr1 : -u₁ 2 = r_seam := by
          have := hu1_r; rw [abs_of_nonpos hnp1, max_eq_right habs1] at this; exact this
        have hr2 : -u₂ 2 = r_seam := by
          have := hu2_r; rw [abs_of_nonpos hnp2, max_eq_right habs2] at this; exact this
        exact ⟨by linarith, by rw [abs_of_nonpos hnp1, hr1]⟩
      · left
        have habs1 : |u₁ 2| ≤ u₁ 0 - 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        have habs2 : |u₂ 2| ≤ u₂ 0 - 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hnn1 : 0 ≤ u₁ 0 - 2 := by linarith [abs_nonneg (u₁ 2)]
        have hnn2 : 0 ≤ u₂ 0 - 2 := by linarith [abs_nonneg (u₂ 2)]
        have hr1 : u₁ 0 - 2 = r_seam := by
          have := hu1_r; rw [abs_of_nonneg hnn1, max_eq_left habs1] at this; exact this
        have hr2 : u₂ 0 - 2 = r_seam := by
          have := hu2_r; rw [abs_of_nonneg hnn2, max_eq_left habs2] at this; exact this
        exact ⟨by linarith, by rw [abs_of_nonneg hnn1, hr1]⟩
    have hSeg_sh : segment ℝ u₁ u₂ ⊆ plTorusShell r_sh1 r_sh2 := by
      intro u hu
      rw [segment_eq_image] at hu
      rcases hu with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      have h1θ0 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
      have hc0 : ((1 - θ) • u₁ + θ • u₂) 0 - 2 = (1 - θ) * (u₁ 0 - 2) + θ * (u₂ 0 - 2) := by
        rw [hAddR3, hSmulR3, hSmulR3]; ring
      have hc1 : ((1 - θ) • u₁ + θ • u₂) 1 = c_s := by
        rw [hAddR3, hSmulR3, hSmulR3, hu1_1, hu2_1]; ring
      have hc2 : ((1 - θ) • u₁ + θ • u₂) 2 = (1 - θ) * u₁ 2 + θ * u₂ 2 := by
        rw [hAddR3, hSmulR3, hSmulR3]
      have hx_ub : |((1 - θ) • u₁ + θ • u₂) 0 - 2| ≤ r_seam := by
        rw [hc0]
        calc |(1 - θ) * (u₁ 0 - 2) + θ * (u₂ 0 - 2)|
            ≤ |(1 - θ) * (u₁ 0 - 2)| + |θ * (u₂ 0 - 2)| := abs_add_le _ _
          _ = (1 - θ) * |u₁ 0 - 2| + θ * |u₂ 0 - 2| := by
              rw [abs_mul, abs_mul, abs_of_nonneg h1θ0, abs_of_nonneg hθ0]
          _ ≤ (1 - θ) * r_seam + θ * r_seam :=
              add_le_add (mul_le_mul_of_nonneg_left hx1_le h1θ0) (mul_le_mul_of_nonneg_left hx2_le hθ0)
          _ = r_seam := by ring
      have hz_ub : |((1 - θ) • u₁ + θ • u₂) 2| ≤ r_seam := by
        rw [hc2]
        calc |(1 - θ) * u₁ 2 + θ * u₂ 2|
            ≤ |(1 - θ) * u₁ 2| + |θ * u₂ 2| := abs_add_le _ _
          _ = (1 - θ) * |u₁ 2| + θ * |u₂ 2| := by
              rw [abs_mul, abs_mul, abs_of_nonneg h1θ0, abs_of_nonneg hθ0]
          _ ≤ (1 - θ) * r_seam + θ * r_seam :=
              add_le_add (mul_le_mul_of_nonneg_left hz1_le h1θ0) (mul_le_mul_of_nonneg_left hz2_le hθ0)
          _ = r_seam := by ring
      have hr_u : max (|((1 - θ) • u₁ + θ • u₂) 0 - 2|) (|((1 - θ) • u₁ + θ • u₂) 2|) = r_seam := by
        rcases hSide with ⟨hx_eq, hx_abs⟩ | ⟨hz_eq, hz_abs⟩
        · have hx_u : |((1 - θ) • u₁ + θ • u₂) 0 - 2| = r_seam := by
            rw [hc0, ← hx_eq, show (1 - θ) * (u₁ 0 - 2) + θ * (u₁ 0 - 2) = u₁ 0 - 2 by ring, hx_abs]
          rw [hx_u]
          exact max_eq_left hz_ub
        · have hz_u : |((1 - θ) • u₁ + θ • u₂) 2| = r_seam := by
            rw [hc2, ← hz_eq, show (1 - θ) * u₁ 2 + θ * u₁ 2 = u₁ 2 by ring, hz_abs]
          rw [hz_u]
          exact max_eq_right hx_ub
      have hdist_u : plTorusDist ((1 - θ) • u₁ + θ • u₂) = r_seam := by
        have hd := (hDist_of_r2D ((1 - θ) • u₁ + θ • u₂) (by rw [hc1]; exact hcs_abs)
          (by rw [hr_u]; linarith [hr_seam_bounds.2])).2
        exact hd.trans hr_u
      exact ⟨by rw [hdist_u]; linarith [hr_seam_bounds.1],
             by rw [hdist_u]; linarith [hr_seam_bounds.2]⟩
    let m : R3 := (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂
    have hm_seg : m ∈ segment ℝ u₁ u₂ := by
      rw [segment_eq_image]
      exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by dsimp [m]; module⟩
    have hm_sh : m ∈ plTorusShell r_sh1 r_sh2 := hSeg_sh hm_seg
    rw [hPart_β.2.2] at hm_sh
    rcases hm_sh with ⟨H₀, hH₀, hm_cell⟩
    have hSeg_cell : segment ℝ u₁ u₂ ⊆ polyCellSet H₀ := by
      intro u hu h hh
      rcases hCellSign H₀ hH₀ h hh with hLe | hGe
      · exact hLe u hu
      · have h1 : h.2 ≤ inner ℝ h.1 u₁ := hGe u₁ (left_mem_segment ℝ u₁ u₂)
        have h2 : h.2 ≤ inner ℝ h.1 u₂ := hGe u₂ (right_mem_segment ℝ u₁ u₂)
        have hm_le : inner ℝ h.1 m ≤ h.2 := hm_cell h hh
        have hm_exp : inner ℝ h.1 m = (1 / 2 : ℝ) * inner ℝ h.1 u₁ + (1 / 2 : ℝ) * inner ℝ h.1 u₂ := by
          dsimp [m]
          rw [inner_add_right, inner_smul_right, inner_smul_right]
        have heq1 : inner ℝ h.1 u₁ = h.2 := by linarith
        have heq2 : inner ℝ h.1 u₂ = h.2 := by linarith
        rw [segment_eq_image] at hu
        rcases hu with ⟨θ, _, rfl⟩
        rw [inner_add_right, inner_smul_right, inner_smul_right, heq1, heq2]
        linarith
    obtain ⟨B₀, hEqB₀⟩ := hAff_β H₀ hH₀
    have hEq_seg : Set.EqOn β B₀ (segment ℝ u₁ u₂) := hEqB₀.mono hSeg_cell
    have hβ1 : β u₁ = B₀ u₁ := hEq_seg (left_mem_segment ℝ u₁ u₂)
    have hβ2 : β u₂ = B₀ u₂ := hEq_seg (right_mem_segment ℝ u₁ u₂)
    have hSeg_eq : segment ℝ (β u₁) (β u₂) = segment ℝ e.1 e.2 := by
      rw [hβ1, hβ2, ← image_segment ℝ B₀ u₁ u₂, ← hEq_seg.image_eq, hβ_seg]
    set y₁ : R3 := β u₁
    set y₂ : R3 := β u₂
    have hu_ne : u₁ ≠ u₂ := by
      intro hu_eq
      have hy_eq : y₂ = y₁ := congr_arg β hu_eq.symm
      have hSing : segment ℝ e.1 e.2 = {y₁} := by
        rw [← hSeg_eq, hy_eq, segment_same]
      have he1 : e.1 = y₁ := by
        have := left_mem_segment ℝ e.1 e.2
        rwa [hSing, Set.mem_singleton_iff] at this
      have he2 : e.2 = y₁ := by
        have := right_mem_segment ℝ e.1 e.2
        rwa [hSing, Set.mem_singleton_iff] at this
      exact hne (he1.trans he2.symm)
    have hy1_mem : y₁ ∈ segment ℝ e.1 e.2 := by rw [← hSeg_eq]; exact left_mem_segment ℝ y₁ y₂
    have hy2_mem : y₂ ∈ segment ℝ e.1 e.2 := by rw [← hSeg_eq]; exact right_mem_segment ℝ y₁ y₂
    have he1_mem : e.1 ∈ segment ℝ y₁ y₂ := by rw [hSeg_eq]; exact left_mem_segment ℝ e.1 e.2
    have he2_mem : e.2 ∈ segment ℝ y₁ y₂ := by rw [hSeg_eq]; exact right_mem_segment ℝ e.1 e.2
    rw [segment_eq_image] at hy1_mem hy2_mem he1_mem he2_mem
    rcases hy1_mem with ⟨s₁, ⟨hs1_0, hs1_1⟩, hy1_comb⟩
    rcases hy2_mem with ⟨s₂, ⟨hs2_0, hs2_1⟩, hy2_comb⟩
    rcases he1_mem with ⟨t₁, ⟨ht1_0, ht1_1⟩, he1_comb⟩
    rcases he2_mem with ⟨t₂, ⟨ht2_0, ht2_1⟩, he2_comb⟩
    dsimp only at hy1_comb hy2_comb he1_comb he2_comb
    have hSum1 : (1 - t₁) * s₁ + t₁ * s₂ = 0 := by
      have hsmul : ((1 - t₁) * s₁ + t₁ * s₂) • (e.2 - e.1) = 0 := by
        calc ((1 - t₁) * s₁ + t₁ * s₂) • (e.2 - e.1)
            = ((1 - t₁) • ((1 - s₁) • e.1 + s₁ • e.2) + t₁ • ((1 - s₂) • e.1 + s₂ • e.2)) - e.1 := by module
          _ = ((1 - t₁) • y₁ + t₁ • y₂) - e.1 := by rw [hy1_comb, hy2_comb]
          _ = e.1 - e.1 := by rw [he1_comb]
          _ = 0 := sub_self e.1
      exact (smul_eq_zero.mp hsmul).resolve_right (sub_ne_zero.mpr hne.symm)
    have hSum2 : (1 - t₂) * (1 - s₁) + t₂ * (1 - s₂) = 0 := by
      have hsmul : ((1 - t₂) * (1 - s₁) + t₂ * (1 - s₂)) • (e.1 - e.2) = 0 := by
        calc ((1 - t₂) * (1 - s₁) + t₂ * (1 - s₂)) • (e.1 - e.2)
            = ((1 - t₂) • ((1 - s₁) • e.1 + s₁ • e.2) + t₂ • ((1 - s₂) • e.1 + s₂ • e.2)) - e.2 := by module
          _ = ((1 - t₂) • y₁ + t₂ • y₂) - e.2 := by rw [hy1_comb, hy2_comb]
          _ = e.2 - e.2 := by rw [he2_comb]
          _ = 0 := sub_self e.2
      exact (smul_eq_zero.mp hsmul).resolve_right (sub_ne_zero.mpr hne)
    have hs_zero : s₁ = 0 ∨ s₂ = 0 := by
      by_contra hnz
      push_neg at hnz
      have hs1_pos : 0 < s₁ := lt_of_le_of_ne hs1_0 (Ne.symm hnz.1)
      have hs2_pos : 0 < s₂ := lt_of_le_of_ne hs2_0 (Ne.symm hnz.2)
      let μ : ℝ := min s₁ s₂
      have hμ_pos : 0 < μ := lt_min hs1_pos hs2_pos
      have hμ1 : μ ≤ s₁ := min_le_left s₁ s₂
      have hμ2 : μ ≤ s₂ := min_le_right s₁ s₂
      have h1t1 : 0 ≤ 1 - t₁ := sub_nonneg.mpr ht1_1
      have hlb : μ ≤ (1 - t₁) * s₁ + t₁ * s₂ := by
        calc μ = (1 - t₁) * μ + t₁ * μ := by ring
          _ ≤ (1 - t₁) * s₁ + t₁ * s₂ :=
              add_le_add (mul_le_mul_of_nonneg_left hμ1 h1t1) (mul_le_mul_of_nonneg_left hμ2 ht1_0)
      linarith
    have hs_one : s₁ = 1 ∨ s₂ = 1 := by
      by_contra hno
      push_neg at hno
      have hs1_lt : 0 < 1 - s₁ := sub_pos.mpr (lt_of_le_of_ne hs1_1 hno.1)
      have hs2_lt : 0 < 1 - s₂ := sub_pos.mpr (lt_of_le_of_ne hs2_1 hno.2)
      let ν : ℝ := min (1 - s₁) (1 - s₂)
      have hν_pos : 0 < ν := lt_min hs1_lt hs2_lt
      have hν1 : ν ≤ 1 - s₁ := min_le_left _ _
      have hν2 : ν ≤ 1 - s₂ := min_le_right _ _
      have h1t2 : 0 ≤ 1 - t₂ := sub_nonneg.mpr ht2_1
      have hlb : ν ≤ (1 - t₂) * (1 - s₁) + t₂ * (1 - s₂) := by
        calc ν = (1 - t₂) * ν + t₂ * ν := by ring
          _ ≤ (1 - t₂) * (1 - s₁) + t₂ * (1 - s₂) :=
              add_le_add (mul_le_mul_of_nonneg_left hν1 h1t2) (mul_le_mul_of_nonneg_left hν2 ht2_0)
      linarith
    rcases hs_zero with rfl | rfl
    · rcases hs_one with h01 | rfl
      · norm_num at h01
      · refine ⟨?_, ?_⟩
        · change y₁ = e.1; rw [← hy1_comb]; simp
        · change y₂ = e.2; rw [← hy2_comb]; simp
    · rcases hs_one with rfl | h01
      · exfalso
        have hy1_e2 : y₁ = e.2 := by rw [← hy1_comb]; simp
        have hu1_inv : Φ_col y₁ = u₁ := hInv_β u₁ (hSeg_sh (left_mem_segment ℝ u₁ u₂))
        rw [hy1_e2] at hu1_inv
        exact hu_ne hu1_inv.symm
      · norm_num at h01

  
  let r2D : R3 → ℝ := fun v => max (|v 0 - 2|) (|v 2|)
  let tau : R3 → ℝ := fun v =>
    min 1 (max 0 (if flatAtLo then (r2D v - r_z1) / (r_z2 - r_z1) else (r_z2 - r2D v) / (r_z2 - r_z1)))
  let Υ : R3 → R3 := fun v =>
    BraidClosure.mkR3 (v 0) ((1 - tau v) * c + tau v * c_s) (v 2)

  have hCont_coord : ∀ i : Fin 3, Continuous (fun v : R3 => v i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_r2D : Continuous r2D :=
    (((hCont_coord 0).sub continuous_const).abs).max ((hCont_coord 2).abs)
  have hCont_tau : Continuous tau := by
    dsimp only [tau]
    cases flatAtLo
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact continuous_const.min (continuous_const.max ((continuous_const.sub hCont_r2D).div_const _))
    · simp only [↓reduceIte]
      exact continuous_const.min (continuous_const.max ((hCont_r2D.sub continuous_const).div_const _))

  have hC1 : Continuous Υ := by
    change Continuous (fun v : R3 => WithLp.toLp 2 (fun i : Fin 3 =>
      if i.val = 0 then v 0 else if i.val = 1 then (1 - tau v) * c + tau v * c_s else v 2))
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · change Continuous (fun v : R3 => v 0)
      exact hCont_coord 0
    · change Continuous (fun v : R3 => (1 - tau v) * c + tau v * c_s)
      exact ((continuous_const.sub hCont_tau).mul continuous_const).add (hCont_tau.mul continuous_const)
    · change Continuous (fun v : R3 => v 2)
      exact hCont_coord 2

  have hC2 : Set.InjOn Υ {v : R3 | v 1 = 0} := by
    intro v₁ hv₁ v₂ hv₂ hEq
    have h0 : v₁ 0 = v₂ 0 := by
      have := congr_arg (fun u : R3 => u 0) hEq
      simpa only [Υ, hMk0] using this
    have h2 : v₁ 2 = v₂ 2 := by
      have := congr_arg (fun u : R3 => u 2) hEq
      simpa only [Υ, hMk2] using this
    exact hExtR3 v₁ v₂ h0 (hv₁.trans hv₂.symm) h2

  have hC3 : ∀ v ∈ planarFrame 0 r_lo r_hi,
      Υ v ∈ plTorusShell r_lo r_hi ∧
      Υ v ∈ plTorusShell r_sh1 r_sh2 ∧
      (Υ v) 0 = v 0 ∧
      (Υ v) 2 = v 2 ∧
      0 ≤ (Υ v) 0 ∧
      plTorusDist (Υ v) = max (|v 0 - 2|) (|v 2|) := by
    intro v hv
    have hv_lo : r_lo ≤ r2D v := hv.1
    have hv_hi : r2D v ≤ r_hi := hv.2.1
    have htau0 : 0 ≤ tau v := le_min zero_le_one (le_max_left 0 _)
    have htau1 : tau v ≤ 1 := min_le_left 1 _
    have h1tau0 : 0 ≤ 1 - tau v := sub_nonneg.mpr htau1
    have hΥ0 : (Υ v) 0 = v 0 := hMk0 _ _ _
    have hΥ1 : (Υ v) 1 = (1 - tau v) * c + tau v * c_s := hMk1 _ _ _
    have hΥ2 : (Υ v) 2 = v 2 := hMk2 _ _ _
    have hΥ1_abs : |(Υ v) 1| ≤ 1 / 64 := by
      rw [hΥ1]
      refine abs_le.mpr ⟨?_, ?_⟩
      · calc -(1 / 64 : ℝ) = (1 - tau v) * (-(1 / 64 : ℝ)) + tau v * (-(1 / 64 : ℝ)) := by ring
          _ ≤ (1 - tau v) * c + tau v * c_s :=
              add_le_add (mul_le_mul_of_nonneg_left (le_of_lt hc.1) h1tau0)
                (mul_le_mul_of_nonneg_left (le_of_lt hc_s.1) htau0)
      · calc (1 - tau v) * c + tau v * c_s
            ≤ (1 - tau v) * (1 / 64 : ℝ) + tau v * (1 / 64 : ℝ) :=
              add_le_add (mul_le_mul_of_nonneg_left (le_of_lt hc.2) h1tau0)
                (mul_le_mul_of_nonneg_left (le_of_lt hc_s.2) htau0)
          _ = 1 / 64 := by ring
    have hΥ_r2D : max (|(Υ v) 0 - 2|) (|(Υ v) 2|) = r2D v := by
      rw [hΥ0, hΥ2]
    obtain ⟨hΥ0_nn, hΥ_dist⟩ := hDist_of_r2D (Υ v) hΥ1_abs (by rw [hΥ_r2D]; linarith)
    have hΥ_dist' : plTorusDist (Υ v) = r2D v := hΥ_dist.trans hΥ_r2D
    exact ⟨⟨by rw [hΥ_dist']; exact hv_lo, by rw [hΥ_dist']; exact hv_hi⟩,
           ⟨by rw [hΥ_dist']; linarith, by rw [hΥ_dist']; linarith⟩,
           hΥ0, hΥ2, hΥ0_nn, hΥ_dist'⟩

  have hC4 : ∀ v ∈ planarFrame 0 r_lo r_hi,
      (if flatAtLo then r_z2 ≤ max (|v 0 - 2|) (|v 2|) else max (|v 0 - 2|) (|v 2|) ≤ r_z1) →
      Υ v = BraidClosure.mkR3 (v 0) c_s (v 2) := by
    intro v _ hZone
    have htau_eq : tau v = 1 := by
      dsimp only [tau, r2D]
      cases flatAtLo
      · simp only [Bool.false_eq_true, ↓reduceIte] at hZone ⊢
        have hq : 1 ≤ (r_z2 - max (|v 0 - 2|) (|v 2|)) / (r_z2 - r_z1) :=
          (one_le_div hdr_pos).mpr (by linarith)
        exact min_eq_left (le_trans hq (le_max_right 0 _))
      · simp only [↓reduceIte] at hZone ⊢
        have hq : 1 ≤ (max (|v 0 - 2|) (|v 2|) - r_z1) / (r_z2 - r_z1) :=
          (one_le_div hdr_pos).mpr (by linarith)
        exact min_eq_left (le_trans hq (le_max_right 0 _))
    dsimp only [Υ]
    rw [htau_eq]
    exact hExtR3 _ _ (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])

  have hC5 : ∀ v ∈ planarFrame 0 r_lo r_hi,
      (if flatAtLo then max (|v 0 - 2|) (|v 2|) ≤ r_z1 else r_z2 ≤ max (|v 0 - 2|) (|v 2|)) →
      Υ v = BraidClosure.mkR3 (v 0) c (v 2) := by
    intro v _ hZone
    have htau_eq : tau v = 0 := by
      dsimp only [tau, r2D]
      cases flatAtLo
      · simp only [Bool.false_eq_true, ↓reduceIte] at hZone ⊢
        have hq : (r_z2 - max (|v 0 - 2|) (|v 2|)) / (r_z2 - r_z1) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hdr_pos)
        rw [max_eq_left hq]
        exact min_eq_right zero_le_one
      · simp only [↓reduceIte] at hZone ⊢
        have hq : (max (|v 0 - 2|) (|v 2|) - r_z1) / (r_z2 - r_z1) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hdr_pos)
        rw [max_eq_left hq]
        exact min_eq_right zero_le_one
    dsimp only [Υ]
    rw [htau_eq]
    exact hExtR3 _ _ (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])

  have hC6 : Υ '' planarFrameBdry 0 r_free =
      {u : R3 | u ∈ plTorusBdry r_free ∧ 0 ≤ u 0 ∧ u 1 = c} := by
    ext u
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv_b, rfl⟩
      have hv_f : v ∈ planarFrame 0 r_lo r_hi :=
        ⟨by rw [hv_b.1]; exact hr_free_bounds.1, by rw [hv_b.1]; exact hr_free_bounds.2, hv_b.2⟩
      have hv_z : if flatAtLo then max (|v 0 - 2|) (|v 2|) ≤ r_z1 else r_z2 ≤ max (|v 0 - 2|) (|v 2|) := by
        rw [hv_b.1]; dsimp [r_free]; cases flatAtLo <;> simp <;> linarith
      have hΥ_eq := hC5 v hv_f hv_z
      have hc3 := hC3 v hv_f
      refine ⟨?_, hc3.2.2.2.2.1, ?_⟩
      · change plTorusDist (Υ v) = r_free
        exact hc3.2.2.2.2.2.trans hv_b.1
      · rw [hΥ_eq, hMk1]
    · rintro ⟨hu_bdry, hu0, hu1⟩
      have hu_dist : plTorusDist u = r_free := hu_bdry
      have hu_r2D : max (|u 0 - 2|) (|u 2|) = r_free := by
        have hd := hR2D_of_dist u (by rw [hu1]; exact hc_abs) hu0 (by rw [hu_dist]; linarith [hr_free_bounds.2])
        exact hd.symm.trans hu_dist
      let v : R3 := BraidClosure.mkR3 (u 0) 0 (u 2)
      have hv_b : v ∈ planarFrameBdry 0 r_free :=
        ⟨by dsimp [v]; rw [hMk0, hMk2]; exact hu_r2D, by dsimp [v]; rw [hMk1]⟩
      have hv_f : v ∈ planarFrame 0 r_lo r_hi :=
        ⟨by rw [hv_b.1]; exact hr_free_bounds.1, by rw [hv_b.1]; exact hr_free_bounds.2, hv_b.2⟩
      have hv_z : if flatAtLo then max (|v 0 - 2|) (|v 2|) ≤ r_z1 else r_z2 ≤ max (|v 0 - 2|) (|v 2|) := by
        rw [hv_b.1]; dsimp [r_free]; cases flatAtLo <;> simp <;> linarith
      refine ⟨v, hv_b, ?_⟩
      rw [hC5 v hv_f hv_z]
      exact hExtR3 _ _ (by simp [v, BraidClosure.mkR3]) (by simp [BraidClosure.mkR3, hu1])
        (by simp [v, BraidClosure.mkR3])

  have hC7 : if flatAtLo then
        Υ '' {v : R3 | v ∈ planarFrame 0 r_lo r_hi ∧ max (|v 0 - 2|) (|v 2|) ≤ r_z1} =
          {u : R3 | u ∈ plTorusShell r_lo r_z1 ∧ 0 ≤ u 0 ∧ u 1 = c}
      else
        Υ '' {v : R3 | v ∈ planarFrame 0 r_lo r_hi ∧ r_z2 ≤ max (|v 0 - 2|) (|v 2|)} =
          {u : R3 | u ∈ plTorusShell r_z2 r_hi ∧ 0 ≤ u 0 ∧ u 1 = c} := by
    cases flatAtLo
    · simp only [Bool.false_eq_true, ↓reduceIte]
      ext u
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨v, ⟨hv_f, hv_z⟩, rfl⟩
        have hc3 := hC3 v hv_f
        have hΥ_eq : Υ v = BraidClosure.mkR3 (v 0) c (v 2) := by
          have := hC5 v hv_f; simp only [Bool.false_eq_true, ↓reduceIte] at this; exact this hv_z
        exact ⟨⟨by rw [hc3.2.2.2.2.2]; exact hv_z, by rw [hc3.2.2.2.2.2]; exact hv_f.2.1⟩,
               hc3.2.2.2.2.1, by rw [hΥ_eq, hMk1]⟩
      · rintro ⟨⟨hu_lo, hu_hi⟩, hu0, hu1⟩
        have hu_r2D : plTorusDist u = max (|u 0 - 2|) (|u 2|) :=
          hR2D_of_dist u (by rw [hu1]; exact hc_abs) hu0 (by linarith)
        let v : R3 := BraidClosure.mkR3 (u 0) 0 (u 2)
        have hv_r : max (|v 0 - 2|) (|v 2|) = plTorusDist u := by
          dsimp [v]; rw [hMk0, hMk2, hu_r2D]
        have hv_f : v ∈ planarFrame 0 r_lo r_hi :=
          ⟨by rw [hv_r]; linarith, by rw [hv_r]; exact hu_hi, by dsimp [v]; rw [hMk1]⟩
        have hv_z : r_z2 ≤ max (|v 0 - 2|) (|v 2|) := by rw [hv_r]; exact hu_lo
        have hΥ_eq : Υ v = BraidClosure.mkR3 (v 0) c (v 2) := by
          have := hC5 v hv_f; simp only [Bool.false_eq_true, ↓reduceIte] at this; exact this hv_z
        refine ⟨v, ⟨hv_f, hv_z⟩, ?_⟩
        rw [hΥ_eq]
        exact hExtR3 _ _ (by simp [v, BraidClosure.mkR3]) (by simp [BraidClosure.mkR3, hu1])
          (by simp [v, BraidClosure.mkR3])
    · simp only [↓reduceIte]
      ext u
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨v, ⟨hv_f, hv_z⟩, rfl⟩
        have hc3 := hC3 v hv_f
        have hΥ_eq : Υ v = BraidClosure.mkR3 (v 0) c (v 2) := by
          have := hC5 v hv_f; simp only [↓reduceIte] at this; exact this hv_z
        exact ⟨⟨by rw [hc3.2.2.2.2.2]; exact hv_f.1, by rw [hc3.2.2.2.2.2]; exact hv_z⟩,
               hc3.2.2.2.2.1, by rw [hΥ_eq, hMk1]⟩
      · rintro ⟨⟨hu_lo, hu_hi⟩, hu0, hu1⟩
        have hu_r2D : plTorusDist u = max (|u 0 - 2|) (|u 2|) :=
          hR2D_of_dist u (by rw [hu1]; exact hc_abs) hu0 (by linarith)
        let v : R3 := BraidClosure.mkR3 (u 0) 0 (u 2)
        have hv_r : max (|v 0 - 2|) (|v 2|) = plTorusDist u := by
          dsimp [v]; rw [hMk0, hMk2, hu_r2D]
        have hv_f : v ∈ planarFrame 0 r_lo r_hi :=
          ⟨by rw [hv_r]; exact hu_lo, by rw [hv_r]; linarith, by dsimp [v]; rw [hMk1]⟩
        have hv_z : max (|v 0 - 2|) (|v 2|) ≤ r_z1 := by rw [hv_r]; exact hu_hi
        have hΥ_eq : Υ v = BraidClosure.mkR3 (v 0) c (v 2) := by
          have := hC5 v hv_f; simp only [↓reduceIte] at this; exact this hv_z
        refine ⟨v, ⟨hv_f, hv_z⟩, ?_⟩
        rw [hΥ_eq]
        exact hExtR3 _ _ (by simp [v, BraidClosure.mkR3]) (by simp [BraidClosure.mkR3, hu1])
          (by simp [v, BraidClosure.mkR3])

  
  let mkSheetLin : ℝ → ℝ → (R3 →ₗ[ℝ] R3) := fun m₀ m₂ =>
    { toFun := fun v => BraidClosure.mkR3 (v 0) (m₀ * v 0 + m₂ * v 2) (v 2)
      map_add' := fun x y => hExtR3 _ _
        (by rw [hMk0, hAddR3, hAddR3, hMk0, hMk0])
        (by rw [hMk1, hAddR3, hAddR3, hAddR3, hMk1, hMk1]; ring)
        (by rw [hMk2, hAddR3, hAddR3, hMk2, hMk2])
      map_smul' := fun r x => hExtR3 _ _
        (by rw [RingHom.id_apply, hMk0, hSmulR3, hSmulR3, hMk0])
        (by rw [RingHom.id_apply, hMk1, hSmulR3, hSmulR3, hSmulR3, hMk1]; ring)
        (by rw [RingHom.id_apply, hMk2, hSmulR3, hSmulR3, hMk2]) }

  let mkSheetAff : ℝ → ℝ → ℝ → (R3 →ᵃ[ℝ] R3) := fun m₀ m₂ d₀ =>
    (mkSheetLin m₀ m₂).toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 0 d₀ 0)

  have hSheet_apply : ∀ m₀ m₂ d₀ : ℝ, ∀ v : R3,
      mkSheetAff m₀ m₂ d₀ v = BraidClosure.mkR3 (v 0) (m₀ * v 0 + m₂ * v 2 + d₀) (v 2) := by
    intro m₀ m₂ d₀ v
    have hcoe : mkSheetAff m₀ m₂ d₀ v = mkSheetLin m₀ m₂ v + BraidClosure.mkR3 0 d₀ 0 := by
      change ((mkSheetLin m₀ m₂).toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 0 d₀ 0)) v = _
      rw [AffineMap.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap, AffineMap.coe_const, Function.const_apply]
    rw [hcoe]
    refine hExtR3 _ _ ?_ ?_ ?_
    · rw [hAddR3, hMk0]; change v 0 + (BraidClosure.mkR3 0 d₀ 0) 0 = v 0; rw [hMk0, add_zero]
    · rw [hAddR3, hMk1]; change (m₀ * v 0 + m₂ * v 2) + (BraidClosure.mkR3 0 d₀ 0) 1 = _; rw [hMk1, hMk1]
    · rw [hAddR3, hMk2]; change v 2 + (BraidClosure.mkR3 0 d₀ 0) 2 = v 2; rw [hMk2, add_zero]

  let pbPlane : ℝ → ℝ → ℝ → (R3 × ℝ) → (R3 × ℝ) := fun m₀ m₂ d₀ p =>
    (BraidClosure.mkR3 (p.1 0 + m₀ * p.1 1) 0 (p.1 2 + m₂ * p.1 1), p.2 - d₀ * p.1 1)

  have hPbPlane : ∀ m₀ m₂ d₀ : ℝ, ∀ p : R3 × ℝ, ∀ v : R3,
      inner ℝ (pbPlane m₀ m₂ d₀ p).1 v - (pbPlane m₀ m₂ d₀ p).2 =
        inner ℝ p.1 (mkSheetAff m₀ m₂ d₀ v) - p.2 := by
    intro m₀ m₂ d₀ p v
    dsimp only [pbPlane]
    rw [hInnerR3, hInnerR3, hSheet_apply, hMk0, hMk1, hMk2, hMk0, hMk1, hMk2]
    ring

  let s : ℝ := if flatAtLo then (c_s - c) / (r_z2 - r_z1) else -(c_s - c) / (r_z2 - r_z1)
  let b_base : ℝ := if flatAtLo then c - s * r_z1 else c - s * r_z2
  let sheetParams : List (ℝ × ℝ × ℝ) :=
    [(0, 0, c), (s, 0, b_base - 2 * s), (0, s, b_base), (-s, 0, b_base + 2 * s), (0, -s, b_base)]
  let zonePlanes : ℝ → List (R3 × ℝ) := fun r_c =>
    [(BraidClosure.mkR3 1 0 0, 2 + r_c),
     (BraidClosure.mkR3 (-1) 0 0, r_c - 2),
     (BraidClosure.mkR3 0 0 1, r_c),
     (BraidClosure.mkR3 0 0 (-1), r_c)]
  let planes_match : List (R3 × ℝ) :=
    cells_β.flatMap (fun H => H.map (pbPlane 0 0 c_s))
  let planes_ramp : List (R3 × ℝ) :=
    planes_match ++ zonePlanes r_z1 ++ zonePlanes r_z2 ++
      sheetParams.flatMap (fun q => cells_β.flatMap (fun H => H.map (pbPlane q.1 q.2.1 q.2.2)))

  have hC8 : ∀ p ∈ planes_match, p ∈ planes_ramp := by
    intro p hp
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp))

  have hC9 : ∀ e ∈ E_tgt, ∀ p ∈ planes_match,
      (∀ v ∈ segment ℝ (BraidClosure.mkR3 ((Φ_col e.1) 0) 0 ((Φ_col e.1) 2))
                       (BraidClosure.mkR3 ((Φ_col e.2) 0) 0 ((Φ_col e.2) 2)),
        inner ℝ p.1 v ≤ p.2) ∨
      (∀ v ∈ segment ℝ (BraidClosure.mkR3 ((Φ_col e.1) 0) 0 ((Φ_col e.1) 2))
                       (BraidClosure.mkR3 ((Φ_col e.2) 0) 0 ((Φ_col e.2) 2)),
        p.2 ≤ inner ℝ p.1 v) := by
    intro e he p hp
    rcases List.mem_flatMap.mp hp with ⟨H, hH, hpH⟩
    rcases List.mem_map.mp hpH with ⟨h, hh, rfl⟩
    let v₁ : R3 := BraidClosure.mkR3 ((Φ_col e.1) 0) 0 ((Φ_col e.1) 2)
    let v₂ : R3 := BraidClosure.mkR3 ((Φ_col e.2) 0) 0 ((Φ_col e.2) 2)
    have hEtgt_e := hEtgt e he
    have hv1_map : mkSheetAff 0 0 c_s v₁ = Φ_col e.1 := by
      rw [hSheet_apply]
      exact hExtR3 _ _ (by simp [v₁, BraidClosure.mkR3])
        (by simp [BraidClosure.mkR3, hEtgt_e.2.1.2]) (by simp [v₁, BraidClosure.mkR3])
    have hv2_map : mkSheetAff 0 0 c_s v₂ = Φ_col e.2 := by
      rw [hSheet_apply]
      exact hExtR3 _ _ (by simp [v₂, BraidClosure.mkR3])
        (by simp [BraidClosure.mkR3, hEtgt_e.2.2.1.2]) (by simp [v₂, BraidClosure.mkR3])
    have hMapSeg : ∀ v ∈ segment ℝ v₁ v₂, mkSheetAff 0 0 c_s v ∈ segment ℝ (Φ_col e.1) (Φ_col e.2) := by
      intro v hv
      rw [← hv1_map, ← hv2_map, ← image_segment ℝ (mkSheetAff 0 0 c_s) v₁ v₂]
      exact Set.mem_image_of_mem _ hv
    rcases hEtgt_e.2.2.2.2.2.2 H hH h hh with hLe | hGe
    · left
      intro v hv
      have h1 := hLe _ (hMapSeg v hv)
      have hid := hPbPlane 0 0 c_s h v
      linarith
    · right
      intro v hv
      have h1 := hGe _ (hMapSeg v hv)
      have hid := hPbPlane 0 0 c_s h v
      linarith

  have hLiftSheet : ∀ (t : AnnTri3) (m₀ m₂ d₀ : ℝ),
      annTriSet t ⊆ planarFrame 0 r_lo r_hi →
      (∀ v ∈ annTriSet t, Υ v = mkSheetAff m₀ m₂ d₀ v) →
      (∀ H ∈ cells_β, ∀ h ∈ H,
        (∀ v ∈ annTriSet t, inner ℝ (pbPlane m₀ m₂ d₀ h).1 v ≤ (pbPlane m₀ m₂ d₀ h).2) ∨
        (∀ v ∈ annTriSet t, (pbPlane m₀ m₂ d₀ h).2 ≤ inner ℝ (pbPlane m₀ m₂ d₀ h).1 v)) →
      ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn (fun v => β (Υ v)) A (annTriSet t) := by
    intro t m₀ m₂ d₀ hSubF hEqΥ hSignPb
    have hp1 : t.1 ∈ annTriSet t := subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) (by simp)
    have hp2 : t.2.1 ∈ annTriSet t := subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) (by simp)
    have hp3 : t.2.2 ∈ annTriSet t := subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) (by simp)
    have hConvT : Convex ℝ (annTriSet t) := convex_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)
    let m₁₂ : R3 := (1 / 2 : ℝ) • t.1 + (1 / 2 : ℝ) • t.2.1
    have hm12 : m₁₂ ∈ annTriSet t := hConvT hp1 hp2 (by norm_num) (by norm_num) (by norm_num)
    let g : R3 := (1 / 3 : ℝ) • t.1 + (1 / 3 : ℝ) • t.2.1 + (1 / 3 : ℝ) • t.2.2
    have hg_eq : g = (2 / 3 : ℝ) • m₁₂ + (1 / 3 : ℝ) • t.2.2 := by
      dsimp [g, m₁₂]; module
    have hg_mem : g ∈ annTriSet t := by
      rw [hg_eq]
      exact hConvT hm12 hp3 (by norm_num) (by norm_num) (by norm_num)
    have hΥg_sh : Υ g ∈ plTorusShell r_sh1 r_sh2 := (hC3 g (hSubF hg_mem)).2.1
    rw [hPart_β.2.2] at hΥg_sh
    rcases hΥg_sh with ⟨H₀, hH₀, hΥg_cell⟩
    have hΥ_cell : ∀ v ∈ annTriSet t, Υ v ∈ polyCellSet H₀ := by
      intro v hv h hh
      let p : R3 × ℝ := pbPlane m₀ m₂ d₀ h
      have hp_v : inner ℝ p.1 v - p.2 = inner ℝ h.1 (Υ v) - h.2 := by
        dsimp [p]; rw [hPbPlane m₀ m₂ d₀ h v, hEqΥ v hv]
      have hp_g_le : inner ℝ p.1 g ≤ p.2 := by
        have hg_id : inner ℝ p.1 g - p.2 = inner ℝ h.1 (Υ g) - h.2 := by
          dsimp [p]; rw [hPbPlane m₀ m₂ d₀ h g, hEqΥ g hg_mem]
        linarith [hΥg_cell h hh]
      have hp_le_v : inner ℝ p.1 v ≤ p.2 := by
        rcases hSignPb H₀ hH₀ h hh with hLe | hGe
        · exact hLe v hv
        · have hge1 : p.2 ≤ inner ℝ p.1 t.1 := hGe t.1 hp1
          have hge2 : p.2 ≤ inner ℝ p.1 t.2.1 := hGe t.2.1 hp2
          have hge3 : p.2 ≤ inner ℝ p.1 t.2.2 := hGe t.2.2 hp3
          have hg_exp : inner ℝ p.1 g =
              (1 / 3 : ℝ) * inner ℝ p.1 t.1 + (1 / 3 : ℝ) * inner ℝ p.1 t.2.1 +
              (1 / 3 : ℝ) * inner ℝ p.1 t.2.2 := by
            dsimp [g]
            rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right]
          have hle1 : inner ℝ p.1 t.1 ≤ p.2 := by linarith
          have hle2 : inner ℝ p.1 t.2.1 ≤ p.2 := by linarith
          have hle3 : inner ℝ p.1 t.2.2 ≤ p.2 := by linarith
          have hSubHalf : annTriSet t ⊆ {x : R3 | inner ℝ p.1 x ≤ p.2} := by
            refine convexHull_min ?_ ?_
            · intro x hx
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            · intro x hx y hy a b ha hb hab
              change inner ℝ p.1 (a • x + b • y) ≤ p.2
              rw [inner_add_right, inner_smul_right, inner_smul_right]
              have hx' : inner ℝ p.1 x ≤ p.2 := hx
              have hy' : inner ℝ p.1 y ≤ p.2 := hy
              calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
                  ≤ a * p.2 + b * p.2 :=
                    add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
                _ = (a + b) * p.2 := by ring
                _ = p.2 := by rw [hab, one_mul]
          exact hSubHalf hv
      linarith
    obtain ⟨B₀, hEqB₀⟩ := hAff_β H₀ hH₀
    refine ⟨B₀.comp (mkSheetAff m₀ m₂ d₀), ?_⟩
    intro v hv
    dsimp only
    rw [hEqB₀ (hΥ_cell v hv), hEqΥ v hv]
    rfl

  have hC10 : ∀ t : AnnTri3,
      annTriSet t ⊆ planarFrame 0 (if flatAtLo then r_buf else r_lo) (if flatAtLo then r_hi else r_buf) →
      (∀ p ∈ planes_match,
        (∀ v ∈ annTriSet t, inner ℝ p.1 v ≤ p.2) ∨
        (∀ v ∈ annTriSet t, p.2 ≤ inner ℝ p.1 v)) →
      ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn (fun v => β (Υ v)) A (annTriSet t) := by
    intro t hSubMatch hSignMatch
    have hSubF : annTriSet t ⊆ planarFrame 0 r_lo r_hi := by
      intro v hv
      have hm := hSubMatch hv
      dsimp only [r_buf] at hm
      cases flatAtLo
      · simp only [Bool.false_eq_true, ↓reduceIte] at hm
        exact ⟨hm.1, by linarith [hm.2.1], hm.2.2⟩
      · simp only [↓reduceIte] at hm
        exact ⟨by linarith [hm.1], hm.2.1, hm.2.2⟩
    have hEqΥ : ∀ v ∈ annTriSet t, Υ v = mkSheetAff 0 0 c_s v := by
      intro v hv
      have hm := hSubMatch hv
      have hz : if flatAtLo then r_z2 ≤ max (|v 0 - 2|) (|v 2|) else max (|v 0 - 2|) (|v 2|) ≤ r_z1 := by
        dsimp only [r_buf] at hm
        cases flatAtLo <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢ <;> linarith [hm.1, hm.2.1]
      rw [hC4 v (hSubF hv) hz, hSheet_apply]
      simp
    refine hLiftSheet t 0 0 c_s hSubF hEqΥ ?_
    intro H hH h hh
    exact hSignMatch (pbPlane 0 0 c_s h)
      (List.mem_flatMap.mpr ⟨H, hH, List.mem_map.mpr ⟨h, hh, rfl⟩⟩)

  have hMemSheetRamp : ∀ (q : ℝ × ℝ × ℝ), q ∈ sheetParams → ∀ H ∈ cells_β, ∀ h ∈ H,
      pbPlane q.1 q.2.1 q.2.2 h ∈ planes_ramp := by
    intro q hq H hH h hh
    refine List.mem_append_right _ ?_
    exact List.mem_flatMap.mpr ⟨q, hq, List.mem_flatMap.mpr ⟨H, hH, List.mem_map.mpr ⟨h, hh, rfl⟩⟩⟩

  have hMemZone1 : ∀ p ∈ zonePlanes r_z1, p ∈ planes_ramp := by
    intro p hp
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp))

  have hMemZone2 : ∀ p ∈ zonePlanes r_z2, p ∈ planes_ramp := by
    intro p hp
    exact List.mem_append_left _ (List.mem_append_right _ hp)

  have hRampQuad : ∀ (t : AnnTri3) (ell : R3 → ℝ) (q₀ q₂ q_d : ℝ),
      (q₀, q₂, q_d) ∈ sheetParams →
      annTriSet t ⊆ planarFrame 0 r_lo r_hi →
      (∀ v ∈ annTriSet t, r2D v = ell v ∧ s * ell v + b_base = q₀ * v 0 + q₂ * v 2 + q_d) →
      ((∀ v ∈ annTriSet t, ell v ≤ r_z1) ∨ (∀ v ∈ annTriSet t, r_z1 ≤ ell v)) →
      ((∀ v ∈ annTriSet t, ell v ≤ r_z2) ∨ (∀ v ∈ annTriSet t, r_z2 ≤ ell v)) →
      (∀ p ∈ planes_ramp,
        (∀ v ∈ annTriSet t, inner ℝ p.1 v ≤ p.2) ∨
        (∀ v ∈ annTriSet t, p.2 ≤ inner ℝ p.1 v)) →
      ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn (fun v => β (Υ v)) A (annTriSet t) := by
    intro t ell q₀ q₂ q_d hq_mem hSubF hEll hZ1 hZ2 hSignRamp
    rcases hZ1 with hLe1 | hGe1
    · cases flatAtLo
      · refine hLiftSheet t 0 0 c_s hSubF ?_ ?_
        · intro v hv
          have hz : max (|v 0 - 2|) (|v 2|) ≤ r_z1 := by
            change r2D v ≤ r_z1; rw [(hEll v hv).1]; exact hLe1 v hv
          have hc4 := hC4 v (hSubF hv)
          simp only [Bool.false_eq_true, ↓reduceIte] at hc4
          rw [hc4 hz, hSheet_apply]; simp
        · intro H hH h hh
          exact hSignRamp (pbPlane 0 0 c_s h)
            (hC8 _ (List.mem_flatMap.mpr ⟨H, hH, List.mem_map.mpr ⟨h, hh, rfl⟩⟩))
      · refine hLiftSheet t 0 0 c hSubF ?_ ?_
        · intro v hv
          have hz : max (|v 0 - 2|) (|v 2|) ≤ r_z1 := by
            change r2D v ≤ r_z1; rw [(hEll v hv).1]; exact hLe1 v hv
          have hc5 := hC5 v (hSubF hv)
          simp only [↓reduceIte] at hc5
          rw [hc5 hz, hSheet_apply]; simp
        · intro H hH h hh
          exact hSignRamp (pbPlane 0 0 c h) (hMemSheetRamp (0, 0, c) (by simp [sheetParams]) H hH h hh)
    · rcases hZ2 with hLe2 | hGe2
      · refine hLiftSheet t q₀ q₂ q_d hSubF ?_ ?_
        · intro v hv
          have hr_eq : r2D v = ell v := (hEll v hv).1
          have hlin_eq : s * ell v + b_base = q₀ * v 0 + q₂ * v 2 + q_d := (hEll v hv).2
          have hl1 : r_z1 ≤ ell v := hGe1 v hv
          have hl2 : ell v ≤ r_z2 := hLe2 v hv
          have hΥ1_eq : (1 - tau v) * c + tau v * c_s = s * ell v + b_base := by
            dsimp only [tau, s, b_base]
            rw [hr_eq]
            cases flatAtLo
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hq0 : 0 ≤ (r_z2 - ell v) / (r_z2 - r_z1) :=
                div_nonneg (by linarith) (le_of_lt hdr_pos)
              have hq1 : (r_z2 - ell v) / (r_z2 - r_z1) ≤ 1 :=
                (div_le_one hdr_pos).mpr (by linarith)
              rw [max_eq_right hq0, min_eq_right hq1]
              ring
            · simp only [↓reduceIte]
              have hq0 : 0 ≤ (ell v - r_z1) / (r_z2 - r_z1) :=
                div_nonneg (by linarith) (le_of_lt hdr_pos)
              have hq1 : (ell v - r_z1) / (r_z2 - r_z1) ≤ 1 :=
                (div_le_one hdr_pos).mpr (by linarith)
              rw [max_eq_right hq0, min_eq_right hq1]
              ring
          dsimp only [Υ]
          rw [hΥ1_eq, hlin_eq, hSheet_apply]
        · intro H hH h hh
          exact hSignRamp (pbPlane q₀ q₂ q_d h) (hMemSheetRamp (q₀, q₂, q_d) hq_mem H hH h hh)
      · cases flatAtLo
        · refine hLiftSheet t 0 0 c hSubF ?_ ?_
          · intro v hv
            have hz : r_z2 ≤ max (|v 0 - 2|) (|v 2|) := by
              change r_z2 ≤ r2D v; rw [(hEll v hv).1]; exact hGe2 v hv
            have hc5 := hC5 v (hSubF hv)
            simp only [Bool.false_eq_true, ↓reduceIte] at hc5
            rw [hc5 hz, hSheet_apply]; simp
          · intro H hH h hh
            exact hSignRamp (pbPlane 0 0 c h) (hMemSheetRamp (0, 0, c) (by simp [sheetParams]) H hH h hh)
        · refine hLiftSheet t 0 0 c_s hSubF ?_ ?_
          · intro v hv
            have hz : r_z2 ≤ max (|v 0 - 2|) (|v 2|) := by
              change r_z2 ≤ r2D v; rw [(hEll v hv).1]; exact hGe2 v hv
            have hc4 := hC4 v (hSubF hv)
            simp only [↓reduceIte] at hc4
            rw [hc4 hz, hSheet_apply]; simp
          · intro H hH h hh
            exact hSignRamp (pbPlane 0 0 c_s h)
              (hC8 _ (List.mem_flatMap.mpr ⟨H, hH, List.mem_map.mpr ⟨h, hh, rfl⟩⟩))

  have hC11 : ∀ t : AnnTri3,
      ((∀ v ∈ annTriSet t, v 1 = 0 ∧ r_lo ≤ v 0 - 2 ∧ v 0 - 2 ≤ r_hi ∧ |v 2| ≤ v 0 - 2) ∨
       (∀ v ∈ annTriSet t, v 1 = 0 ∧ r_lo ≤ v 2 ∧ v 2 ≤ r_hi ∧ |v 0 - 2| ≤ v 2) ∨
       (∀ v ∈ annTriSet t, v 1 = 0 ∧ r_lo ≤ 2 - v 0 ∧ 2 - v 0 ≤ r_hi ∧ |v 2| ≤ 2 - v 0) ∨
       (∀ v ∈ annTriSet t, v 1 = 0 ∧ r_lo ≤ -v 2 ∧ -v 2 ≤ r_hi ∧ |v 0 - 2| ≤ -v 2)) →
      (∀ p ∈ planes_ramp,
        (∀ v ∈ annTriSet t, inner ℝ p.1 v ≤ p.2) ∨
        (∀ v ∈ annTriSet t, p.2 ≤ inner ℝ p.1 v)) →
      ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn (fun v => β (Υ v)) A (annTriSet t) := by
    intro t hQuad hSignRamp
    rcases hQuad with hE | hN | hW | hS
    · have hEll : ∀ v ∈ annTriSet t,
          r2D v = v 0 - 2 ∧ s * (v 0 - 2) + b_base = s * v 0 + 0 * v 2 + (b_base - 2 * s) := by
        intro v hv
        rcases hE v hv with ⟨_, hlo, _, habs⟩
        refine ⟨?_, by ring⟩
        dsimp [r2D]
        rw [abs_of_nonneg (by linarith)]
        exact max_eq_left habs
      have hSubF : annTriSet t ⊆ planarFrame 0 r_lo r_hi := by
        intro v hv
        rcases hE v hv with ⟨hv1, hlo, hhi, _⟩
        have hr := (hEll v hv).1
        exact ⟨by change r_lo ≤ r2D v; rw [hr]; exact hlo,
               by change r2D v ≤ r_hi; rw [hr]; exact hhi, hv1⟩
      have hZ : ∀ r_c : ℝ, (BraidClosure.mkR3 1 0 0, 2 + r_c) ∈ planes_ramp →
          (∀ v ∈ annTriSet t, v 0 - 2 ≤ r_c) ∨ (∀ v ∈ annTriSet t, r_c ≤ v 0 - 2) := by
        intro r_c hmem
        rcases hSignRamp _ hmem with hLe | hGe
        · left; intro v hv
          have := hLe v hv; rw [hInnerR3, hMk0, hMk1, hMk2] at this; linarith
        · right; intro v hv
          have := hGe v hv; rw [hInnerR3, hMk0, hMk1, hMk2] at this; linarith
      exact hRampQuad t (fun v => v 0 - 2) s 0 (b_base - 2 * s) (by simp [sheetParams])
        hSubF hEll (hZ r_z1 (hMemZone1 _ (by simp [zonePlanes])))
        (hZ r_z2 (hMemZone2 _ (by simp [zonePlanes]))) hSignRamp
    · have hEll : ∀ v ∈ annTriSet t,
          r2D v = v 2 ∧ s * v 2 + b_base = 0 * v 0 + s * v 2 + b_base := by
        intro v hv
        rcases hN v hv with ⟨_, hlo, _, habs⟩
        refine ⟨?_, by ring⟩
        dsimp [r2D]
        have hv2_abs : |v 2| = v 2 := abs_of_nonneg (by linarith)
        rw [hv2_abs]
        exact max_eq_right habs
      have hSubF : annTriSet t ⊆ planarFrame 0 r_lo r_hi := by
        intro v hv
        rcases hN v hv with ⟨hv1, hlo, hhi, _⟩
        have hr := (hEll v hv).1
        exact ⟨by change r_lo ≤ r2D v; rw [hr]; exact hlo,
               by change r2D v ≤ r_hi; rw [hr]; exact hhi, hv1⟩
      have hZ : ∀ r_c : ℝ, (BraidClosure.mkR3 0 0 1, r_c) ∈ planes_ramp →
          (∀ v ∈ annTriSet t, v 2 ≤ r_c) ∨ (∀ v ∈ annTriSet t, r_c ≤ v 2) := by
        intro r_c hmem
        rcases hSignRamp _ hmem with hLe | hGe
        · left; intro v hv
          have := hLe v hv; rw [hInnerR3, hMk0, hMk1, hMk2] at this; linarith
        · right; intro v hv
          have := hGe v hv; rw [hInnerR3, hMk0, hMk1, hMk2] at this; linarith
      exact hRampQuad t (fun v => v 2) 0 s b_base (by simp [sheetParams])
        hSubF hEll (hZ r_z1 (hMemZone1 _ (by simp [zonePlanes])))
        (hZ r_z2 (hMemZone2 _ (by simp [zonePlanes]))) hSignRamp
    · have hEll : ∀ v ∈ annTriSet t,
          r2D v = 2 - v 0 ∧ s * (2 - v 0) + b_base = (-s) * v 0 + 0 * v 2 + (b_base + 2 * s) := by
        intro v hv
        rcases hW v hv with ⟨_, hlo, _, habs⟩
        refine ⟨?_, by ring⟩
        dsimp [r2D]
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        exact max_eq_left habs
      have hSubF : annTriSet t ⊆ planarFrame 0 r_lo r_hi := by
        intro v hv
        rcases hW v hv with ⟨hv1, hlo, hhi, _⟩
        have hr := (hEll v hv).1
        exact ⟨by change r_lo ≤ r2D v; rw [hr]; exact hlo,
               by change r2D v ≤ r_hi; rw [hr]; exact hhi, hv1⟩
      have hZ : ∀ r_c : ℝ, (BraidClosure.mkR3 (-1) 0 0, r_c - 2) ∈ planes_ramp →
          (∀ v ∈ annTriSet t, 2 - v 0 ≤ r_c) ∨ (∀ v ∈ annTriSet t, r_c ≤ 2 - v 0) := by
        intro r_c hmem
        rcases hSignRamp _ hmem with hLe | hGe
        · left; intro v hv
          have := hLe v hv; rw [hInnerR3, hMk0, hMk1, hMk2] at this; linarith
        · right; intro v hv
          have := hGe v hv; rw [hInnerR3, hMk0, hMk1, hMk2] at this; linarith
      exact hRampQuad t (fun v => 2 - v 0) (-s) 0 (b_base + 2 * s) (by simp [sheetParams])
        hSubF hEll (hZ r_z1 (hMemZone1 _ (by simp [zonePlanes])))
        (hZ r_z2 (hMemZone2 _ (by simp [zonePlanes]))) hSignRamp
    · have hEll : ∀ v ∈ annTriSet t,
          r2D v = -v 2 ∧ s * (-v 2) + b_base = 0 * v 0 + (-s) * v 2 + b_base := by
        intro v hv
        rcases hS v hv with ⟨_, hlo, _, habs⟩
        refine ⟨?_, by ring⟩
        dsimp [r2D]
        have hv2_abs : |v 2| = -v 2 := abs_of_nonpos (by linarith)
        rw [hv2_abs]
        exact max_eq_right habs
      have hSubF : annTriSet t ⊆ planarFrame 0 r_lo r_hi := by
        intro v hv
        rcases hS v hv with ⟨hv1, hlo, hhi, _⟩
        have hr := (hEll v hv).1
        exact ⟨by change r_lo ≤ r2D v; rw [hr]; exact hlo,
               by change r2D v ≤ r_hi; rw [hr]; exact hhi, hv1⟩
      have hZ : ∀ r_c : ℝ, (BraidClosure.mkR3 0 0 (-1), r_c) ∈ planes_ramp →
          (∀ v ∈ annTriSet t, -v 2 ≤ r_c) ∨ (∀ v ∈ annTriSet t, r_c ≤ -v 2) := by
        intro r_c hmem
        rcases hSignRamp _ hmem with hLe | hGe
        · left; intro v hv
          have := hLe v hv; rw [hInnerR3, hMk0, hMk1, hMk2] at this; linarith
        · right; intro v hv
          have := hGe v hv; rw [hInnerR3, hMk0, hMk1, hMk2] at this; linarith
      exact hRampQuad t (fun v => -v 2) 0 (-s) b_base (by simp [sheetParams])
        hSubF hEll (hZ r_z1 (hMemZone1 _ (by simp [zonePlanes])))
        (hZ r_z2 (hMemZone2 _ (by simp [zonePlanes]))) hSignRamp

  exact ⟨hP_end, Υ, planes_match, planes_ramp, hC1, hC2, hC3, hC4, hC5, hC6, hC7,
    hC8, hC9, hC10, hC11⟩

