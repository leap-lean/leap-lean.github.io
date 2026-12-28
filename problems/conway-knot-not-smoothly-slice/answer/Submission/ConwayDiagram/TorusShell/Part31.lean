import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part92
import Submission.ConwayDiagram.TorusShell.Part21
import Submission.ConwayDiagram.TorusShell.Part30

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem csus_single_collar_ramp_and_seam_match : (∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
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
    (∀ (c r₁ r₂ : ℝ) (T_cap : List AnnTri3),
      0 < r₁ → r₁ < r₂ → IsOrientedTriSurf2 T_cap →
      annSurfCarrier T_cap = planarFrame c r₁ r₂ →
      annBdryCarrier T_cap = planarFrameBdry c r₁ ∪ planarFrameBdry c r₂ →
      annNegTwoChi T_cap = 0) →
    (∀ (S : List AnnTri3) (f : R3 → R3),
      IsOrientedTriSurf2 S →
      Set.InjOn f (annSurfCarrier S) →
      (∀ t ∈ S, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f A (annTriSet t)) →
      (let S' := S.map (fun t => (f t.1, f t.2.1, f t.2.2))
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = f '' annSurfCarrier S ∧
       annBdryCarrier S' = f '' annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S)) →
    ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β Φ_col : R3 → R3)
      (c c_s r_sh1 r_sh2 r_lo r_z1 r_z2 r_hi : ℝ) (flatAtLo : Bool)
      (cells_β : List PolyCell3) (E_tgt : List (R3 × R3)),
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
      (σ_ori = 1 ∨ σ_ori = -1) →
      ContinuousOn β (plTorusShell r_sh1 r_sh2) →
      IsPolyCellPartition (plTorusShell r_sh1 r_sh2) cells_β →
      (∀ H ∈ cells_β, ∃ B : R3 →ᵃ[ℝ] R3,
        0 < σ_ori * LinearMap.det B.linear ∧ Set.EqOn β B (polyCellSet H)) →
      Set.InjOn β (plTorusShell r_sh1 r_sh2) →
      Set.MapsTo β (plTorusShell r_sh1 r_sh2) (V_out \ O_sub) →
      (∀ u ∈ plTorusShell r_sh1 r_sh2, Φ_col (β u) = u) →
      (let r_seam := if flatAtLo then r_hi else r_lo
       let r_free := if flatAtLo then r_lo else r_hi
       E_tgt ≠ [] →
       E_tgt.Nodup →
       (∀ e ∈ E_tgt,
         e.1 ≠ e.2 ∧
         Φ_col e.1 ∈ planarFrameBdry c_s r_seam ∧
         Φ_col e.2 ∈ planarFrameBdry c_s r_seam ∧
         β '' segment ℝ (Φ_col e.1) (Φ_col e.2) = segment ℝ e.1 e.2 ∧
         (if flatAtLo then
            ((Φ_col e.1) 0 - 2) * (Φ_col e.2) 2 - (Φ_col e.1) 2 * ((Φ_col e.2) 0 - 2) < 0
          else
            0 < ((Φ_col e.1) 0 - 2) * (Φ_col e.2) 2 - (Φ_col e.1) 2 * ((Φ_col e.2) 0 - 2)) ∧
         (((Φ_col e.1) 0 - 2 ≤ (Φ_col e.1) 2 ∧ (Φ_col e.2) 0 - 2 ≤ (Φ_col e.2) 2) ∨
          ((Φ_col e.1) 2 ≤ (Φ_col e.1) 0 - 2 ∧ (Φ_col e.2) 2 ≤ (Φ_col e.2) 0 - 2)) ∧
         (((Φ_col e.1) 0 - 2 ≤ -((Φ_col e.1) 2) ∧ (Φ_col e.2) 0 - 2 ≤ -((Φ_col e.2) 2)) ∨
          (-((Φ_col e.1) 2) ≤ (Φ_col e.1) 0 - 2 ∧ -((Φ_col e.2) 2) ≤ (Φ_col e.2) 0 - 2)) ∧
         ∀ H ∈ cells_β, ∀ h ∈ H,
           (∀ u ∈ segment ℝ (Φ_col e.1) (Φ_col e.2), inner ℝ h.1 u ≤ h.2) ∨
           (∀ u ∈ segment ℝ (Φ_col e.1) (Φ_col e.2), h.2 ≤ inner ℝ h.1 u)) →
       planarFrameBdry c_s r_seam = (⋃ e ∈ E_tgt, segment ℝ (Φ_col e.1) (Φ_col e.2)) →
       (∀ e₁ ∈ E_tgt, ∀ e₂ ∈ E_tgt, e₁ ≠ e₂ →
         Disjoint (openSegment ℝ (Φ_col e₁.1) (Φ_col e₁.2)) (segment ℝ (Φ_col e₂.1) (Φ_col e₂.2))) →
       ∃ (K_side : List AnnTri3) (E_free : List (R3 × R3)),
         K_side ≠ [] ∧
         IsOrientedTriSurf2 K_side ∧
         IsPreconnected (annSurfCarrier K_side) ∧
         annNegTwoChi K_side = 0 ∧
         annSurfCarrier K_side ⊆
           {y : R3 | y ∈ annSubShell V_out O_sub Φ_col ∧
             r_lo ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r_hi} ∧
         {y : R3 | y ∈ annSurfCarrier K_side ∧ plTorusDist (Φ_col y) = r_seam} =
           (⋃ e ∈ E_tgt, segment ℝ e.1 e.2) ∧
         (∀ v ∈ annSurfVerts K_side,
           plTorusDist (Φ_col v) = r_seam ↔ ∃ e ∈ E_tgt, v = e.1 ∨ v = e.2) ∧
         (∀ t ∈ K_side,
           annTriSet t ∩ {y : R3 | plTorusDist (Φ_col y) = r_seam} =
             convexHull ℝ ({v : R3 | v ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧ plTorusDist (Φ_col v) = r_seam}) ∧
           (({v : R3 | v ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧ plTorusDist (Φ_col v) = r_seam}).Nonempty →
             ∃ e ∈ E_tgt,
               {v : R3 | v ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧ plTorusDist (Φ_col v) = r_seam} ⊆ {e.1, e.2})) ∧
         (∀ t ∈ K_side,
           (∃ y ∈ annTriSet t, plTorusDist (Φ_col y) = r_seam) →
           ∀ y ∈ annTriSet t,
             if flatAtLo then r_z1 < plTorusDist (Φ_col y) else plTorusDist (Φ_col y) < r_z2) ∧
         (annBdryEdges K_side).Perm (E_tgt.map Prod.swap ++ E_free) ∧
         (∀ e ∈ E_free, plTorusDist (Φ_col e.1) = r_free ∧ plTorusDist (Φ_col e.2) = r_free) ∧
         (⋃ e ∈ E_free, segment ℝ e.1 e.2) =
           β '' {u : R3 | u ∈ plTorusBdry r_free ∧ 0 ≤ u 0 ∧ u 1 = c} ∧
         (∀ v ∈ annSurfVerts K_side,
           plTorusDist (Φ_col v) = r_seam → 2 ≤ (annLinkArrows K_side v).length) ∧
         (if flatAtLo then
            {y : R3 | y ∈ annSurfCarrier K_side ∧ plTorusDist (Φ_col y) ≤ r_z1} =
              β '' {u : R3 | u ∈ plTorusShell r_lo r_z1 ∧ 0 ≤ u 0 ∧ u 1 = c}
          else
            {y : R3 | y ∈ annSurfCarrier K_side ∧ r_z2 ≤ plTorusDist (Φ_col y)} =
              β '' {u : R3 | u ∈ plTorusShell r_z2 r_hi ∧ 0 ≤ u 0 ∧ u 1 = c}) ∧
         (∀ t ∈ K_side,
           (if flatAtLo then ∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ r_z1
            else ∀ y ∈ annTriSet t, r_z2 ≤ plTorusDist (Φ_col y)) →
           0 < ((Φ_col t.2.1) 0 - (Φ_col t.1) 0) * ((Φ_col t.2.2) 2 - (Φ_col t.1) 2) -
               ((Φ_col t.2.1) 2 - (Φ_col t.1) 2) * ((Φ_col t.2.2) 0 - (Φ_col t.1) 0))) :=
by
  classical
  intro hCut hFrameChi hMapSurf
  intro V_out O_sub σ_ori β Φ_col c c_s r_sh1 r_sh2 r_lo r_z1 r_z2 r_hi flatAtLo cells_β E_tgt
  intro hc hc_s hr_sh1_lo0 hr_sh1_lo hr_lo_19 hr_lo_z1 hr_z1_z2 hr_z2_hi hr_hi_29 hr_hi_sh2 hr_sh2_12
  intro _hσ_ori hCont_β hPart_β hAff_β hInj_β hMaps_β hInv_β
  dsimp only
  set r_seam : ℝ := if flatAtLo then r_hi else r_lo
  set r_free : ℝ := if flatAtLo then r_lo else r_hi
  intro _hEtgt_ne hEtgt_nd hEtgt_props hCov_Etgt hDisjSeg_Etgt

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

  
  have hAff_β' : ∀ H ∈ cells_β, ∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn β B (polyCellSet H) := by
    intro H hH
    obtain ⟨B, _, hEq⟩ := hAff_β H hH
    exact ⟨B, hEq⟩

  have hEtgt_s5 : ∀ e ∈ E_tgt,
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
        (∀ u ∈ segment ℝ (Φ_col e.1) (Φ_col e.2), h.2 ≤ inner ℝ h.1 u) := by
    intro e he
    rcases hEtgt_props e he with ⟨h1, h2, h3, h4, _, h6, h7, h8⟩
    exact ⟨h1, h2, h3, h4, h6, h7, h8⟩

  set r_buf : ℝ := if flatAtLo then (r_z2 + r_hi) / 2 else (r_lo + r_z1) / 2
  set r_ramp_lo : ℝ := if flatAtLo then r_lo else r_buf
  set r_ramp_hi : ℝ := if flatAtLo then r_buf else r_hi
  set r_match_lo : ℝ := if flatAtLo then r_buf else r_lo
  set r_match_hi : ℝ := if flatAtLo then r_hi else r_buf
  let r2D : R3 → ℝ := fun v => max (|v 0 - 2|) (|v 2|)

  obtain ⟨hEnd_β, Υ, planes_match, planes_ramp, hCont_Υ, hInj_Υ, hShell_Υ,
      hZoneSeam_Υ, hZoneFree_Υ, hImgBdry_Υ, hImgZone_Υ, hSubPlanes,
      hEtgt0_sign, hAff_match, hAff_ramp⟩ :=
    csus_sc_ramp_map_and_zone_affinity c c_s r_sh1 r_sh2 r_lo r_z1 r_z2 r_hi flatAtLo
      β Φ_col cells_β E_tgt
      hc hc_s hr_sh1_lo0 hr_sh1_lo hr_lo_19 hr_lo_z1 hr_z1_z2 hr_z2_hi hr_hi_29 hr_hi_sh2 hr_sh2_12
      hPart_β hAff_β' hInj_β hInv_β hEtgt_s5

  have hr_lo_pos : 0 < r_lo := by linarith
  have hr_lo_hi : r_lo < r_hi := by linarith
  have hr_buf_bounds : r_lo < r_buf ∧ r_buf < r_hi := by
    dsimp [r_buf]; cases flatAtLo <;> simp <;> constructor <;> linarith
  have hr_ramp_pos : 0 < r_ramp_lo := by
    dsimp [r_ramp_lo]; cases flatAtLo <;> simp <;> linarith
  have hr_ramp_lt : r_ramp_lo < r_ramp_hi := by
    dsimp [r_ramp_lo, r_ramp_hi]; cases flatAtLo <;> simp <;> linarith [hr_buf_bounds.1, hr_buf_bounds.2]
  have hr_match_pos : 0 < r_match_lo := by
    dsimp [r_match_lo]; cases flatAtLo <;> simp <;> linarith [hr_buf_bounds.1]
  have hr_match_lt : r_match_lo < r_match_hi := by
    dsimp [r_match_lo, r_match_hi]; cases flatAtLo <;> simp <;> linarith [hr_buf_bounds.1, hr_buf_bounds.2]
  have hr_buf_pos : 0 < r_buf := by linarith [hr_buf_bounds.1]
  have hr_seam_pos : 0 < r_seam := by
    dsimp [r_seam]; cases flatAtLo <;> simp <;> linarith
  have hr_buf_ne_free : r_buf ≠ r_free := by
    dsimp [r_free]; cases flatAtLo <;> simp <;> linarith [hr_buf_bounds.1, hr_buf_bounds.2]
  have hr_buf_ne_seam : r_buf ≠ r_seam := by
    dsimp [r_seam]; cases flatAtLo <;> simp <;> linarith [hr_buf_bounds.1, hr_buf_bounds.2]
  have hr_seam_ne_free : r_seam ≠ r_free := by
    dsimp [r_seam, r_free]; cases flatAtLo <;> simp <;> linarith

  have hPreconn_frame : IsPreconnected (planarFrame 0 r_lo r_hi) :=
    (csus_sc_planar_frame_cut_mesh hCut r_lo r_hi [] hr_lo_pos hr_lo_hi).1

  obtain ⟨T_ramp, hTramp_ne, hOri_Tramp, hCarr_Tramp, hBdryCarr_Tramp,
      hPlanes_Tramp, hDet_Tramp, hQuad_Tramp, hEdges_Tramp, _⟩ :=
    (csus_sc_planar_frame_cut_mesh hCut r_ramp_lo r_ramp_hi planes_ramp hr_ramp_pos hr_ramp_lt).2

  obtain ⟨T_match, hTmatch_ne, hOri_Tmatch, hCarr_Tmatch, hBdryCarr_Tmatch,
      hPlanes_Tmatch, hDet_Tmatch, hQuad_Tmatch, hEdges_Tmatch, hRoot_Tmatch⟩ :=
    (csus_sc_planar_frame_cut_mesh hCut r_match_lo r_match_hi planes_match hr_match_pos hr_match_lt).2

  
  have hVert_in_Carr : ∀ (L : List AnnTri3) (v : R3),
      v ∈ annSurfVerts L → v ∈ annSurfCarrier L := by
    intro L v hv
    unfold annSurfVerts at hv
    simp only [List.mem_dedup, List.mem_flatMap] at hv
    rcases hv with ⟨t, ht, hv_t⟩
    refine ⟨t, ht, subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_t
    rcases hv_t with rfl | rfl | rfl <;> simp

  have hDirEdge_verts : ∀ (L : List AnnTri3) (e : R3 × R3),
      e ∈ annDirEdges L →
      ∃ t ∈ L, e.1 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
               e.2 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
               segment ℝ e.1 e.2 ⊆ annTriSet t := by
    intro L e he
    unfold annDirEdges at he
    rw [List.mem_flatMap] at he
    rcases he with ⟨t, ht, he_t⟩
    have hmem : e.1 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧ e.2 ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
      rcases he_t with rfl | rfl | rfl <;> simp
    refine ⟨t, ht, hmem.1, hmem.2, ?_⟩
    rw [← convexHull_pair]
    exact convexHull_mono (by intro x hx; rcases hx with rfl | rfl; exact hmem.1; exact hmem.2)

  have hMem_bdryEdges : ∀ (L : List AnnTri3) (e : R3 × R3),
      e ∈ annBdryEdges L ↔ e ∈ annDirEdges L ∧ (e.2, e.1) ∉ annDirEdges L := by
    intro L e
    unfold annBdryEdges
    simp [List.mem_filter]

  have hDistVerts_surf : ∀ (L : List AnnTri3), IsOrientedTriSurf2 L →
      ∀ t ∈ L, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    intro L hOriL t ht
    have hnc := hOriL.2.2.1 t ht
    refine ⟨fun h => hnc ?_, fun h => hnc ?_, fun h => hnc ?_⟩
    · exact (collinear_pair ℝ t.2.1 t.2.2).subset (by
        intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h] at hz ⊢; tauto)
    · exact (collinear_pair ℝ t.1 t.2.2).subset (by
        intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h] at hz ⊢; tauto)
    · exact (collinear_pair ℝ t.1 t.2.1).subset (by
        intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h] at hz ⊢; tauto)

  have hDirEdge_ne : ∀ (L : List AnnTri3), IsOrientedTriSurf2 L →
      ∀ e ∈ annDirEdges L, e.1 ≠ e.2 := by
    intro L hOriL e he
    unfold annDirEdges at he
    rw [List.mem_flatMap] at he
    rcases he with ⟨t, ht, he_t⟩
    obtain ⟨h12, h23, h31⟩ := hDistVerts_surf L hOriL t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
    rcases he_t with rfl | rfl | rfl <;> assumption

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

  have hNonCollin_hull_inter : ∀ (p₀ p₁ p₂ : R3),
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      ∀ (X Y : Set R3), X ⊆ {p₀, p₁, p₂} → Y ⊆ {p₀, p₁, p₂} →
      convexHull ℝ X ∩ convexHull ℝ Y ⊆ convexHull ℝ (X ∩ Y) := by
    intro p₀ p₁ p₂ hnc X Y hX hY y ⟨hyX, hyY⟩
    obtain ⟨a₀, a₁, a₂, ha0, ha1, ha2, ha_sum, ha_p0, ha_p1, ha_p2, hya⟩ :=
      hSub_bary p₀ p₁ p₂ X hX hyX
    obtain ⟨b₀, b₁, b₂, hb0, hb1, hb2, hb_sum, hb_p0, hb_p1, hb_p2, hyb⟩ :=
      hSub_bary p₀ p₁ p₂ Y hY hyY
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
    exact hBary_sub p₀ p₁ p₂ (X ∩ Y) ⟨a₀, a₁, a₂, ha0, ha1, ha2, ha_sum,
      fun h => ⟨ha_p0 h, hb_p0 (hb0_eq ▸ h)⟩,
      fun h => ⟨ha_p1 h, hb_p1 (hb1_eq ▸ h)⟩,
      fun h => ⟨ha_p2 h, hb_p2 (hb2_eq ▸ h)⟩, hya⟩

  have hVert_mem_Edge_of_mem_Seg : ∀ (L : List AnnTri3), IsOrientedTriSurf2 L →
      ∀ v ∈ annSurfVerts L, ∀ e ∈ annDirEdges L, v ∈ segment ℝ e.1 e.2 →
      v = e.1 ∨ v = e.2 := by
    intro L hOriL v hv e he hv_seg
    unfold annSurfVerts at hv
    simp only [List.mem_dedup, List.mem_flatMap] at hv
    rcases hv with ⟨t₁, ht₁, hv_t1⟩
    have hv_set1 : v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_t1
      rcases hv_t1 with rfl | rfl | rfl <;> simp
    obtain ⟨t₂, ht₂, he1, he2, hseg_t2⟩ := hDirEdge_verts L e he
    have hv_12 : v ∈ convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) := by
      rw [← hOriL.2.2.2.1 t₁ ht₁ t₂ ht₂]
      exact ⟨subset_convexHull ℝ _ hv_set1, hseg_t2 hv_seg⟩
    have hv_inter1 := hNonCollin_hull_inter t₁.1 t₁.2.1 t₁.2.2 (hOriL.2.2.1 t₁ ht₁)
      {v} (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2})
      (Set.singleton_subset_iff.mpr hv_set1) Set.inter_subset_left
      ⟨subset_convexHull ℝ _ (Set.mem_singleton v), hv_12⟩
    have hv_set2 : v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by
      by_contra hnv2
      have hemp : ({v} : Set R3) ∩ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) = ∅ := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨rfl, _, hz2⟩; exact hnv2 hz2
      rw [hemp, convexHull_empty] at hv_inter1
      exact hv_inter1
    rw [← convexHull_pair] at hv_seg
    have hv_inter2 := hNonCollin_hull_inter t₂.1 t₂.2.1 t₂.2.2 (hOriL.2.2.1 t₂ ht₂)
      {v} {e.1, e.2}
      (Set.singleton_subset_iff.mpr hv_set2)
      (by intro z hz; rcases hz with rfl | rfl; exact he1; exact he2)
      ⟨subset_convexHull ℝ _ (Set.mem_singleton v), hv_seg⟩
    by_contra hne
    rcases not_or.mp hne with ⟨hne1, hne2⟩
    have hemp : ({v} : Set R3) ∩ {e.1, e.2} = ∅ := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_insert_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl, rfl | rfl⟩
      · exact hne1 rfl
      · exact hne2 rfl
    rw [hemp, convexHull_empty] at hv_inter2
    exact hv_inter2

  have hBdryEdges_disj_openSeg : ∀ (L : List AnnTri3), IsOrientedTriSurf2 L →
      ∀ e₁ ∈ annBdryEdges L, ∀ e₂ ∈ annBdryEdges L, e₁ ≠ e₂ →
      Disjoint (openSegment ℝ e₁.1 e₁.2) (segment ℝ e₂.1 e₂.2) := by
    intro L hOriL e₁ he₁ e₂ he₂ hne
    rw [Set.disjoint_left]
    intro y hy_open hy_seg
    have he₁_dir := ((hMem_bdryEdges L e₁).mp he₁).1
    have he₂_dir := ((hMem_bdryEdges L e₂).mp he₂).1
    have he₁_ne := hDirEdge_ne L hOriL e₁ he₁_dir
    obtain ⟨t₁, ht₁, he1_1, he1_2, _⟩ := hDirEdge_verts L e₁ he₁_dir
    obtain ⟨t₂, ht₂, he2_1, he2_2, hseg2⟩ := hDirEdge_verts L e₂ he₂_dir
    have hy_e1_hull : y ∈ convexHull ℝ ({e₁.1, e₁.2} : Set R3) := by
      rw [convexHull_pair]; exact openSegment_subset_segment ℝ e₁.1 e₁.2 hy_open
    have hy_t1 : y ∈ annTriSet t₁ :=
      convexHull_mono (by intro z hz; rcases hz with rfl | rfl; exact he1_1; exact he1_2) hy_e1_hull
    have hy_12 : y ∈ convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) := by
      rw [← hOriL.2.2.2.1 t₁ ht₁ t₂ ht₂]
      exact ⟨hy_t1, hseg2 hy_seg⟩
    have hy_sub1 := hNonCollin_hull_inter t₁.1 t₁.2.1 t₁.2.2 (hOriL.2.2.1 t₁ ht₁)
      {e₁.1, e₁.2} (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2})
      (by intro z hz; rcases hz with rfl | rfl; exact he1_1; exact he1_2)
      Set.inter_subset_left ⟨hy_e1_hull, hy_12⟩
    have hNotInSingle : ∀ z₀ : R3, y ∉ convexHull ℝ ({e₁.1, e₁.2} ∩ ({z₀} : Set R3)) := by
      intro z₀ hy_z
      have hsub_z : ({e₁.1, e₁.2} : Set R3) ∩ {z₀} ⊆ {z₀} := Set.inter_subset_right
      have hy_eq : y = z₀ := by
        have hm := convexHull_mono hsub_z hy_z
        rwa [convexHull_singleton, Set.mem_singleton_iff] at hm
      rcases hy_open with ⟨a, b, ha, hb, hab, hy_ab⟩
      by_cases hz1 : z₀ = e₁.1
      · subst hz1
        have hdiff : b • (e₁.2 - e₁.1) = 0 := by
          have ha_eq : a = 1 - b := by linarith
          rw [ha_eq] at hy_ab
          calc b • (e₁.2 - e₁.1) = ((1 - b) • e₁.1 + b • e₁.2) - e₁.1 := by module
            _ = y - e₁.1 := by rw [hy_ab]
            _ = 0 := sub_eq_zero.mpr hy_eq
        rcases smul_eq_zero.mp hdiff with hb0 | hsub0
        · linarith
        · exact he₁_ne (sub_eq_zero.mp hsub0).symm
      · have hemp : ({e₁.1, e₁.2} : Set R3) ∩ {z₀} ⊆ {e₁.2} := by
          intro w hw
          rcases hw.1 with rfl | rfl
          · exact absurd hw.2.symm hz1
          · exact Set.mem_singleton e₁.2
        have hy_e2 : y = e₁.2 := by
          have hm := convexHull_mono hemp hy_z
          rwa [convexHull_singleton, Set.mem_singleton_iff] at hm
        have hdiff : a • (e₁.1 - e₁.2) = 0 := by
          have hb_eq : b = 1 - a := by linarith
          rw [hb_eq] at hy_ab
          calc a • (e₁.1 - e₁.2) = (a • e₁.1 + (1 - a) • e₁.2) - e₁.2 := by module
            _ = y - e₁.2 := by rw [hy_ab]
            _ = 0 := sub_eq_zero.mpr hy_e2
        rcases smul_eq_zero.mp hdiff with ha0 | hsub0
        · linarith
        · exact he₁_ne (sub_eq_zero.mp hsub0)
    have he1_in_t2 : ({e₁.1, e₁.2} : Set R3) ⊆ {t₂.1, t₂.2.1, t₂.2.2} := by
      intro z hz
      by_contra hnz
      rcases hz with rfl | rfl
      · have hsub_z : ({e₁.1, e₁.2} : Set R3) ∩ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) ⊆
            ({e₁.1, e₁.2} : Set R3) ∩ {e₁.2} := by
          intro w hw
          rcases hw.1 with rfl | rfl
          · exact absurd hw.2.2 hnz
          · exact ⟨hw.1, rfl⟩
        exact hNotInSingle e₁.2 (convexHull_mono hsub_z hy_sub1)
      · have hsub_z : ({e₁.1, e₁.2} : Set R3) ∩ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) ⊆
            ({e₁.1, e₁.2} : Set R3) ∩ {e₁.1} := by
          intro w hw
          rcases hw.1 with rfl | rfl
          · exact ⟨hw.1, rfl⟩
          · exact absurd hw.2.2 hnz
        exact hNotInSingle e₁.1 (convexHull_mono hsub_z hy_sub1)
    rw [← convexHull_pair] at hy_seg
    have hy_sub2 := hNonCollin_hull_inter t₂.1 t₂.2.1 t₂.2.2 (hOriL.2.2.1 t₂ ht₂)
      {e₁.1, e₁.2} {e₂.1, e₂.2} he1_in_t2
      (by intro z hz; rcases hz with rfl | rfl; exact he2_1; exact he2_2)
      ⟨hy_e1_hull, hy_seg⟩
    have he1_in_e2 : ({e₁.1, e₁.2} : Set R3) ⊆ {e₂.1, e₂.2} := by
      intro z hz
      by_contra hnz
      rcases hz with rfl | rfl
      · have hsub_z : ({e₁.1, e₁.2} : Set R3) ∩ {e₂.1, e₂.2} ⊆ ({e₁.1, e₁.2} : Set R3) ∩ {e₁.2} := by
          intro w hw; rcases hw.1 with rfl | rfl; exact absurd hw.2 hnz; exact ⟨hw.1, rfl⟩
        exact hNotInSingle e₁.2 (convexHull_mono hsub_z hy_sub2)
      · have hsub_z : ({e₁.1, e₁.2} : Set R3) ∩ {e₂.1, e₂.2} ⊆ ({e₁.1, e₁.2} : Set R3) ∩ {e₁.1} := by
          intro w hw; rcases hw.1 with rfl | rfl; exact ⟨hw.1, rfl⟩; exact absurd hw.2 hnz
        exact hNotInSingle e₁.1 (convexHull_mono hsub_z hy_sub2)
    have h1_mem := he1_in_e2 (Set.mem_insert e₁.1 _)
    have h2_mem := he1_in_e2 (Set.mem_insert_of_mem _ (Set.mem_singleton e₁.2))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1_mem h2_mem
    rcases h1_mem with h1a | h1b <;> rcases h2_mem with h2a | h2b
    · exact he₁_ne (h1a.trans h2a.symm)
    · exact hne (Prod.ext h1a h2b)
    · have hsw : (e₂.2, e₂.1) = e₁ := Prod.ext h1b.symm h2a.symm
      exact ((hMem_bdryEdges L e₂).mp he₂).2 (hsw ▸ he₁_dir)
    · exact he₁_ne (h1b.trans h2b.symm)

  have hOpenFan_bdry : ∀ (L : List AnnTri3) (v : R3),
      IsOrientedTriSurf2 L →
      v ∈ annSurfVerts L →
      (∃ e₀ ∈ annBdryEdges L, e₀.1 = v ∨ e₀.2 = v) →
      ∃ u_in u_out : R3, (u_in, v) ∈ annBdryEdges L ∧ (v, u_out) ∈ annBdryEdges L := by
    intro L v hOriL hv hex_e₀
    have hOut_iff : ∀ x : R3, (v, x) ∈ annDirEdges L ↔ ∃ y : R3, (x, y) ∈ annLinkArrows L v := by
      intro x
      unfold annDirEdges annLinkArrows
      simp only [List.mem_flatMap, List.mem_filterMap]
      constructor
      · rintro ⟨t, ht, hx⟩
        obtain ⟨hne12, hne23, hne31⟩ := hDistVerts_surf L hOriL t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
        rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨t.2.2, t, ht, by simp⟩
        · exact ⟨t.1, t, ht, by simp [Ne.symm hne12]⟩
        · exact ⟨t.2.1, t, ht, by simp [hne31, Ne.symm hne23]⟩
      · rintro ⟨y, ⟨v₁, v₂, v₃⟩, ht, hopt⟩
        refine ⟨(v₁, v₂, v₃), ht, ?_⟩
        dsimp only at hopt ⊢
        by_cases h1 : v = v₁
        · simp [h1] at hopt; obtain ⟨hx, _⟩ := hopt; rw [← hx]; simp [h1]
        · simp [h1] at hopt
          by_cases h2 : v = v₂
          · simp [h2] at hopt; obtain ⟨hx, _⟩ := hopt; rw [← hx]; simp [h2]
          · simp [h2] at hopt
            by_cases h3 : v = v₃
            · simp [h3] at hopt; obtain ⟨hx, _⟩ := hopt; rw [← hx]; simp [h3]
            · simp [h3] at hopt
    have hIn_iff : ∀ x : R3, (x, v) ∈ annDirEdges L ↔ ∃ y : R3, (y, x) ∈ annLinkArrows L v := by
      intro x
      unfold annDirEdges annLinkArrows
      simp only [List.mem_flatMap, List.mem_filterMap]
      constructor
      · rintro ⟨t, ht, hx⟩
        obtain ⟨hne12, hne23, hne31⟩ := hDistVerts_surf L hOriL t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
        rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨t.2.2, t, ht, by simp [Ne.symm hne12]⟩
        · exact ⟨t.1, t, ht, by simp [hne31, Ne.symm hne23]⟩
        · exact ⟨t.2.1, t, ht, by simp⟩
      · rintro ⟨y, ⟨v₁, v₂, v₃⟩, ht, hopt⟩
        refine ⟨(v₁, v₂, v₃), ht, ?_⟩
        dsimp only at hopt ⊢
        by_cases h1 : v = v₁
        · simp [h1] at hopt; obtain ⟨_, hx⟩ := hopt; rw [← hx]; simp [h1]
        · simp [h1] at hopt
          by_cases h2 : v = v₂
          · simp [h2] at hopt; obtain ⟨_, hx⟩ := hopt; rw [← hx]; simp [h2]
          · simp [h2] at hopt
            by_cases h3 : v = v₃
            · simp [h3] at hopt; obtain ⟨_, hx⟩ := hopt; rw [← hx]; simp [h3]
            · simp [h3] at hopt
    obtain ⟨us, hus_nd, _, hFan⟩ := hOriL.2.2.2.2 v hv
    rcases hFan with ⟨hus3, hPermCyc⟩ | ⟨hus2, hPermOpen⟩
    · exfalso
      rcases hex_e₀ with ⟨⟨a, b⟩, he₀_bdry, he₀_v⟩
      rw [hMem_bdryEdges] at he₀_bdry
      have hPos : 0 < us.length := by omega
      have hSymm : ∀ x : R3, (v, x) ∈ annDirEdges L ↔ (x, v) ∈ annDirEdges L := by
        intro x
        rw [hOut_iff, hIn_iff]
        constructor
        · rintro ⟨y, hxy⟩
          rw [hPermCyc.mem_iff, List.mem_map] at hxy
          rcases hxy with ⟨i, _, hi_eq⟩
          have hx_eq : us[i.val]'i.isLt = x := (Prod.mk.inj hi_eq).1
          let j_val : ℕ := (i.val + us.length - 1) % us.length
          have hj_lt : j_val < us.length := Nat.mod_lt _ hPos
          have hj_next : (j_val + 1) % us.length = i.val := by
            dsimp [j_val]
            have hi_lt := i.isLt
            by_cases hi0 : i.val = 0
            · simp [hi0, Nat.mod_eq_of_lt (by omega : us.length - 1 < us.length),
                Nat.sub_add_cancel (by omega : 1 ≤ us.length)]
            · have hle : i.val + us.length - 1 = us.length + (i.val - 1) := by omega
              have hi1_lt : i.val - 1 < us.length := by omega
              have hi1_add : i.val - 1 + 1 = i.val := by omega
              rw [hle, Nat.add_mod_left, Nat.mod_eq_of_lt hi1_lt, hi1_add, Nat.mod_eq_of_lt hi_lt]
          refine ⟨us[j_val]'hj_lt, hPermCyc.symm.subset ?_⟩
          rw [List.mem_map]
          refine ⟨⟨j_val, hj_lt⟩, List.mem_finRange _, ?_⟩
          refine Prod.ext rfl ?_
          dsimp only
          simp only [hj_next, hx_eq]
        · rintro ⟨y, hyx⟩
          rw [hPermCyc.mem_iff, List.mem_map] at hyx
          rcases hyx with ⟨i, _, hi_eq⟩
          have hx_eq : us[(i.val + 1) % us.length]'(Nat.mod_lt _ hPos) = x := (Prod.mk.inj hi_eq).2
          let j_val : ℕ := (i.val + 1) % us.length
          have hj_lt : j_val < us.length := Nat.mod_lt _ hPos
          refine ⟨us[(j_val + 1) % us.length]'(Nat.mod_lt _ hPos), hPermCyc.symm.subset ?_⟩
          rw [List.mem_map]
          exact ⟨⟨j_val, hj_lt⟩, List.mem_finRange _, Prod.ext hx_eq rfl⟩
      dsimp only at he₀_v
      rcases he₀_v with rfl | rfl
      · exact he₀_bdry.2 ((hSymm b).mp he₀_bdry.1)
      · exact he₀_bdry.2 ((hSymm a).mpr he₀_bdry.1)
    · have h0_lt : 0 < us.length := by omega
      have hlast_lt : us.length - 1 < us.length := by omega
      let u_out : R3 := us[0]'h0_lt
      let u_in : R3 := us[us.length - 1]'hlast_lt
      refine ⟨u_in, u_out, ?_, ?_⟩
      · rw [hMem_bdryEdges, hIn_iff, hOut_iff]
        refine ⟨?_, ?_⟩
        · refine ⟨us[us.length - 2]'(by omega), hPermOpen.symm.subset ?_⟩
          rw [List.mem_map]
          refine ⟨⟨us.length - 2, by omega⟩, List.mem_finRange _, ?_⟩
          refine Prod.ext rfl ?_
          have hidx : us.length - 2 + 1 = us.length - 1 := by omega
          simp only [u_in, hidx]
        · rintro ⟨y, hy⟩
          rw [hPermOpen.mem_iff, List.mem_map] at hy
          rcases hy with ⟨i, _, hi_eq⟩
          have heq : us[i.val]'(by omega) = us[us.length - 1]'hlast_lt := (Prod.mk.inj hi_eq).1
          have hi_idx : i.val = us.length - 1 := (hus_nd.getElem_inj_iff).mp heq
          have hi_lt := i.isLt
          omega
      · rw [hMem_bdryEdges, hOut_iff, hIn_iff]
        refine ⟨?_, ?_⟩
        · refine ⟨us[1]'(by omega), hPermOpen.symm.subset ?_⟩
          rw [List.mem_map]
          exact ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩
        · rintro ⟨y, hy⟩
          rw [hPermOpen.mem_iff, List.mem_map] at hy
          rcases hy with ⟨i, _, hi_eq⟩
          have heq : us[i.val + 1]'(by omega) = us[0]'h0_lt := (Prod.mk.inj hi_eq).2
          have hi_idx : i.val + 1 = 0 := (hus_nd.getElem_inj_iff).mp heq
          omega

  
  let QuadTrap : ℝ → ℝ → AnnTri3 → Prop := fun r_a r_b t =>
    (∀ y ∈ annTriSet t, y 1 = 0 ∧ r_a ≤ y 0 - 2 ∧ y 0 - 2 ≤ r_b ∧ |y 2| ≤ y 0 - 2) ∨
    (∀ y ∈ annTriSet t, y 1 = 0 ∧ r_a ≤ y 2 ∧ y 2 ≤ r_b ∧ |y 0 - 2| ≤ y 2) ∨
    (∀ y ∈ annTriSet t, y 1 = 0 ∧ r_a ≤ 2 - y 0 ∧ 2 - y 0 ≤ r_b ∧ |y 2| ≤ 2 - y 0) ∨
    (∀ y ∈ annTriSet t, y 1 = 0 ∧ r_a ≤ -y 2 ∧ -y 2 ≤ r_b ∧ |y 0 - 2| ≤ -y 2)

  have hQuad_not_all3 : ∀ {r_a r_b r_end : ℝ} {t : AnnTri3},
      0 ≤ r_a → ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
      QuadTrap r_a r_b t →
      ¬ (r2D t.1 = r_end ∧ r2D t.2.1 = r_end ∧ r2D t.2.2 = r_end) := by
    rintro r_a r_b r_end t hr_a hnc hQ ⟨hr1, hr2, hr3⟩
    have hm1 : t.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hm2 : t.2.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hm3 : t.2.2 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    apply hnc
    rw [collinear_iff_of_mem (Set.mem_insert t.1 _)]
    rcases hQ with hE | hN | hW | hS
    · refine ⟨BraidClosure.mkR3 0 0 1, fun p hp => ?_⟩
      have hp_t : p ∈ annTriSet t := subset_convexHull ℝ _ hp
      have hp_r : r2D p = r_end := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl <;> assumption
      obtain ⟨hp1, hp_lo, _, hp_abs⟩ := hE p hp_t
      obtain ⟨ht1_1, ht1_lo, _, ht1_abs⟩ := hE t.1 hm1
      have hp0 : p 0 - 2 = r_end := by
        have : r2D p = p 0 - 2 := by
          dsimp [r2D]; rw [abs_of_nonneg (by linarith)]; exact max_eq_left hp_abs
        linarith
      have ht0 : t.1 0 - 2 = r_end := by
        have : r2D t.1 = t.1 0 - 2 := by
          dsimp [r2D]; rw [abs_of_nonneg (by linarith)]; exact max_eq_left ht1_abs
        linarith
      refine ⟨p 2 - t.1 2, hExtR3 _ _ ?_ ?_ ?_⟩
      · simp [hMk0]; linarith
      · simp [hMk1, hp1, ht1_1]
      · simp [hMk2]
    · refine ⟨BraidClosure.mkR3 1 0 0, fun p hp => ?_⟩
      have hp_t : p ∈ annTriSet t := subset_convexHull ℝ _ hp
      have hp_r : r2D p = r_end := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl <;> assumption
      obtain ⟨hp1, hp_lo, _, hp_abs⟩ := hN p hp_t
      obtain ⟨ht1_1, ht1_lo, _, ht1_abs⟩ := hN t.1 hm1
      have hp2 : p 2 = r_end := by
        have habs2 : |p 2| = p 2 := abs_of_nonneg (by linarith)
        have : r2D p = p 2 := by dsimp [r2D]; rw [habs2]; exact max_eq_right hp_abs
        linarith
      have ht2 : t.1 2 = r_end := by
        have habs2 : |t.1 2| = t.1 2 := abs_of_nonneg (by linarith)
        have : r2D t.1 = t.1 2 := by dsimp [r2D]; rw [habs2]; exact max_eq_right ht1_abs
        linarith
      refine ⟨p 0 - t.1 0, hExtR3 _ _ ?_ ?_ ?_⟩
      · simp [hMk0]
      · simp [hMk1, hp1, ht1_1]
      · simp [hMk2]; linarith
    · refine ⟨BraidClosure.mkR3 0 0 1, fun p hp => ?_⟩
      have hp_t : p ∈ annTriSet t := subset_convexHull ℝ _ hp
      have hp_r : r2D p = r_end := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl <;> assumption
      obtain ⟨hp1, hp_lo, _, hp_abs⟩ := hW p hp_t
      obtain ⟨ht1_1, ht1_lo, _, ht1_abs⟩ := hW t.1 hm1
      have hp0 : 2 - p 0 = r_end := by
        have : r2D p = 2 - p 0 := by
          dsimp [r2D]
          have habs : |p 0 - 2| = 2 - p 0 := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
          rw [habs]; exact max_eq_left hp_abs
        linarith
      have ht0 : 2 - t.1 0 = r_end := by
        have : r2D t.1 = 2 - t.1 0 := by
          dsimp [r2D]
          have habs : |t.1 0 - 2| = 2 - t.1 0 := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
          rw [habs]; exact max_eq_left ht1_abs
        linarith
      refine ⟨p 2 - t.1 2, hExtR3 _ _ ?_ ?_ ?_⟩
      · simp [hMk0]; linarith
      · simp [hMk1, hp1, ht1_1]
      · simp [hMk2]
    · refine ⟨BraidClosure.mkR3 1 0 0, fun p hp => ?_⟩
      have hp_t : p ∈ annTriSet t := subset_convexHull ℝ _ hp
      have hp_r : r2D p = r_end := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl <;> assumption
      obtain ⟨hp1, hp_lo, _, hp_abs⟩ := hS p hp_t
      obtain ⟨ht1_1, ht1_lo, _, ht1_abs⟩ := hS t.1 hm1
      have hp2 : -p 2 = r_end := by
        have habs2 : |p 2| = -p 2 := abs_of_nonpos (by linarith)
        have : r2D p = -p 2 := by dsimp [r2D]; rw [habs2]; exact max_eq_right hp_abs
        linarith
      have ht2 : -t.1 2 = r_end := by
        have habs2 : |t.1 2| = -t.1 2 := abs_of_nonpos (by linarith)
        have : r2D t.1 = -t.1 2 := by dsimp [r2D]; rw [habs2]; exact max_eq_right ht1_abs
        linarith
      refine ⟨p 0 - t.1 0, hExtR3 _ _ ?_ ?_ ?_⟩
      · simp [hMk0]
      · simp [hMk1, hp1, ht1_1]
      · simp [hMk2]; linarith

  have hQuad_face_hull : ∀ {r_a r_b r_end : ℝ} {t : AnnTri3},
      0 ≤ r_a → (r_end = r_a ∨ r_end = r_b) → QuadTrap r_a r_b t →
      annTriSet t ∩ {y : R3 | r2D y = r_end} =
        convexHull ℝ ({v : R3 | v ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧ r2D v = r_end}) := by
    intro r_a r_b r_end t hr_a hrend hQ
    let S_t : Set R3 := {v : R3 | v ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧ r2D v = r_end}
    have hEll : ∃ (c₀ c₂ c_const : ℝ),
        ∀ y ∈ annTriSet t, r2D y = c₀ * y 0 + c₂ * y 2 + c_const ∧
          r_a ≤ c₀ * y 0 + c₂ * y 2 + c_const ∧ c₀ * y 0 + c₂ * y 2 + c_const ≤ r_b := by
      rcases hQ with hE | hN | hW | hS
      · refine ⟨1, 0, -2, fun y hy => ?_⟩
        obtain ⟨_, hlo, hhi, habs⟩ := hE y hy
        refine ⟨?_, by linarith, by linarith⟩
        dsimp [r2D]; rw [abs_of_nonneg (by linarith), max_eq_left habs]; ring
      · refine ⟨0, 1, 0, fun y hy => ?_⟩
        obtain ⟨_, hlo, hhi, habs⟩ := hN y hy
        refine ⟨?_, by linarith, by linarith⟩
        dsimp [r2D]
        have hy2 : |y 2| = y 2 := abs_of_nonneg (by linarith)
        rw [hy2, max_eq_right habs]; ring
      · refine ⟨-1, 0, 2, fun y hy => ?_⟩
        obtain ⟨_, hlo, hhi, habs⟩ := hW y hy
        refine ⟨?_, by linarith, by linarith⟩
        dsimp [r2D]
        have hx : |y 0 - 2| = 2 - y 0 := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
        rw [hx, max_eq_left habs]; ring
      · refine ⟨0, -1, 0, fun y hy => ?_⟩
        obtain ⟨_, hlo, hhi, habs⟩ := hS y hy
        refine ⟨?_, by linarith, by linarith⟩
        dsimp [r2D]
        have hy2 : |y 2| = -y 2 := abs_of_nonpos (by linarith)
        rw [hy2, max_eq_right habs]; ring
    rcases hEll with ⟨c₀, c₂, cc, hEll_t⟩
    let ell : R3 → ℝ := fun y => c₀ * y 0 + c₂ * y 2 + cc
    have hEll_comb : ∀ (w₀ w₁ w₂ : ℝ) (p₀ p₁ p₂ : R3),
        w₀ + w₁ + w₂ = 1 →
        ell (w₀ • p₀ + w₁ • p₁ + w₂ • p₂) = w₀ * ell p₀ + w₁ * ell p₁ + w₂ * ell p₂ := by
      intro w₀ w₁ w₂ p₀ p₁ p₂ hw
      simp only [ell, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc c₀ * (w₀ * p₀ 0 + w₁ * p₁ 0 + w₂ * p₂ 0) +
            c₂ * (w₀ * p₀ 2 + w₁ * p₁ 2 + w₂ * p₂ 2) + cc
          = w₀ * (c₀ * p₀ 0 + c₂ * p₀ 2 + cc) +
            w₁ * (c₀ * p₁ 0 + c₂ * p₁ 2 + cc) +
            w₂ * (c₀ * p₂ 0 + c₂ * p₂ 2 + cc) +
            cc * (1 - (w₀ + w₁ + w₂)) := by ring
        _ = w₀ * (c₀ * p₀ 0 + c₂ * p₀ 2 + cc) +
            w₁ * (c₀ * p₁ 0 + c₂ * p₁ 2 + cc) +
            w₂ * (c₀ * p₂ 0 + c₂ * p₂ 2 + cc) := by rw [hw]; ring
    refine Set.Subset.antisymm ?_ ?_
    · rintro y ⟨hy_t, hy_r⟩
      obtain ⟨w₀, w₁, w₂, hw0, hw1, hw2, hw_sum, _, _, _, rfl⟩ :=
        hSub_bary t.1 t.2.1 t.2.2 {t.1, t.2.1, t.2.2} Set.Subset.rfl hy_t
      have hm1 : t.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
      have hm2 : t.2.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
      have hm3 : t.2.2 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
      obtain ⟨hr1, hlo1, hhi1⟩ := hEll_t t.1 hm1
      obtain ⟨hr2, hlo2, hhi2⟩ := hEll_t t.2.1 hm2
      obtain ⟨hr3, hlo3, hhi3⟩ := hEll_t t.2.2 hm3
      have hy_ell : ell (w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2) = r_end :=
        (hEll_t _ hy_t).1.symm.trans hy_r
      rw [hEll_comb w₀ w₁ w₂ t.1 t.2.1 t.2.2 hw_sum] at hy_ell
      refine hBary_sub t.1 t.2.1 t.2.2 S_t ⟨w₀, w₁, w₂, hw0, hw1, hw2, hw_sum, ?_, ?_, ?_, rfl⟩
      · intro hpos
        refine ⟨by simp, ?_⟩
        rw [hr1]
        rcases hrend with rfl | rfl
        · nlinarith
        · nlinarith
      · intro hpos
        refine ⟨by simp, ?_⟩
        rw [hr2]
        rcases hrend with rfl | rfl
        · nlinarith
        · nlinarith
      · intro hpos
        refine ⟨by simp, ?_⟩
        rw [hr3]
        rcases hrend with rfl | rfl
        · nlinarith
        · nlinarith
    · have hSub_aff : S_t ⊆ annTriSet t ∩ {y : R3 | ell y = r_end} := by
        rintro v ⟨hv_v, hv_r⟩
        have hv_t : v ∈ annTriSet t := subset_convexHull ℝ _ hv_v
        exact ⟨hv_t, (hEll_t v hv_t).1.symm.trans hv_r⟩
      have hConv_aff : Convex ℝ {y : R3 | ell y = r_end} := by
        intro x hx y hy a b ha hb hab
        have hc_ell := hEll_comb a b 0 x y 0 (by linarith)
        simp only [zero_smul, add_zero, zero_mul] at hc_ell
        have hx' : ell x = r_end := hx
        have hy' : ell y = r_end := hy
        change ell (a • x + b • y) = r_end
        rw [hc_ell, hx', hy', ← add_mul, hab, one_mul]
      intro y hy
      have hy' := convexHull_mono hSub_aff hy
      have hy'' : y ∈ annTriSet t ∩ {y : R3 | ell y = r_end} :=
        convexHull_min Set.Subset.rfl ((convex_convexHull ℝ _).inter hConv_aff) hy'
      exact ⟨hy''.1, (hEll_t y hy''.1).1.trans hy''.2⟩

  have hQuad_dirEdge_bdry : ∀ {r_a r_b : ℝ} {L : List AnnTri3},
      0 < r_a → r_a < r_b →
      IsOrientedTriSurf2 L →
      (∀ t ∈ L, 0 < (t.2.1 0 - t.1 0) * (t.2.2 2 - t.1 2) - (t.2.1 2 - t.1 2) * (t.2.2 0 - t.1 0)) →
      (∀ t ∈ L, QuadTrap r_a r_b t) →
      ∀ e ∈ annDirEdges L,
        (r2D e.1 = r_b ∧ r2D e.2 = r_b →
          0 < (e.1 0 - 2) * e.2 2 - e.1 2 * (e.2 0 - 2) ∧ e ∈ annBdryEdges L) ∧
        (r2D e.1 = r_a ∧ r2D e.2 = r_a →
          (e.1 0 - 2) * e.2 2 - e.1 2 * (e.2 0 - 2) < 0 ∧ e ∈ annBdryEdges L) := by
    intro r_a r_b L hr_a hr_ab hOriL hDetL hQuadL
    have hSign : ∀ p q : R3, (p, q) ∈ annDirEdges L →
        (r2D p = r_b ∧ r2D q = r_b → 0 < (p 0 - 2) * q 2 - p 2 * (q 0 - 2)) ∧
        (r2D p = r_a ∧ r2D q = r_a → (p 0 - 2) * q 2 - p 2 * (q 0 - 2) < 0) := by
      intro p q hpq
      unfold annDirEdges at hpq
      rw [List.mem_flatMap] at hpq
      rcases hpq with ⟨t, ht, hpq_t⟩
      have hdet_t := hDetL t ht
      have hQ_t := hQuadL t ht
      have hnc_t := hOriL.2.2.1 t ht
      have hex_d : ∃ d : R3,
          p ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
          q ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
          d ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
          (∀ r_e : ℝ, r2D p = r_e → r2D q = r_e → r2D d ≠ r_e) ∧
          0 < (q 0 - p 0) * (d 2 - p 2) - (q 2 - p 2) * (d 0 - p 0) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpq_t
        rcases hpq_t with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨t.2.2, by simp, by simp, by simp, fun r_e hp hq hd =>
            hQuad_not_all3 (le_of_lt hr_a) hnc_t hQ_t ⟨hp, hq, hd⟩, hdet_t⟩
        · refine ⟨t.1, by simp, by simp, by simp, fun r_e hp hq hd =>
            hQuad_not_all3 (le_of_lt hr_a) hnc_t hQ_t ⟨hd, hp, hq⟩, by linarith⟩
        · refine ⟨t.2.1, by simp, by simp, by simp, fun r_e hp hq hd =>
            hQuad_not_all3 (le_of_lt hr_a) hnc_t hQ_t ⟨hq, hd, hp⟩, by linarith⟩
      rcases hex_d with ⟨d, hp_m, hq_m, hd_m, hd_ne, hdet_pqd⟩
      have hp_t : p ∈ annTriSet t := subset_convexHull ℝ _ hp_m
      have hq_t : q ∈ annTriSet t := subset_convexHull ℝ _ hq_m
      have hd_t : d ∈ annTriSet t := subset_convexHull ℝ _ hd_m
      rcases hQ_t with hE | hN | hW | hS
      · obtain ⟨_, hp_lo, _, hp_abs⟩ := hE p hp_t
        obtain ⟨_, hq_lo, _, hq_abs⟩ := hE q hq_t
        obtain ⟨_, hd_lo, hd_hi, hd_abs⟩ := hE d hd_t
        have hr_p : r2D p = p 0 - 2 := by dsimp [r2D]; rw [abs_of_nonneg (by linarith), max_eq_left hp_abs]
        have hr_q : r2D q = q 0 - 2 := by dsimp [r2D]; rw [abs_of_nonneg (by linarith), max_eq_left hq_abs]
        have hr_d : r2D d = d 0 - 2 := by dsimp [r2D]; rw [abs_of_nonneg (by linarith), max_eq_left hd_abs]
        constructor
        · rintro ⟨hpb, hqb⟩
          have hd_ne' := hd_ne r_b hpb hqb
          have hd_lt : d 0 - 2 < r_b := lt_of_le_of_ne hd_hi (by intro h; exact hd_ne' (hr_d.trans h))
          have hp_eq : p 0 = 2 + r_b := by linarith [hr_p.symm.trans hpb]
          have hq_eq : q 0 = 2 + r_b := by linarith [hr_q.symm.trans hqb]
          rw [hp_eq, hq_eq] at hdet_pqd ⊢
          have hqp : 0 < q 2 - p 2 := by nlinarith
          nlinarith
        · rintro ⟨hpa, hqa⟩
          have hd_ne' := hd_ne r_a hpa hqa
          have hd_gt : r_a < d 0 - 2 := lt_of_le_of_ne hd_lo (by intro h; exact hd_ne' (hr_d.trans h.symm))
          have hp_eq : p 0 = 2 + r_a := by linarith [hr_p.symm.trans hpa]
          have hq_eq : q 0 = 2 + r_a := by linarith [hr_q.symm.trans hqa]
          rw [hp_eq, hq_eq] at hdet_pqd ⊢
          have hqp : q 2 - p 2 < 0 := by nlinarith
          nlinarith
      · obtain ⟨_, hp_lo, _, hp_abs⟩ := hN p hp_t
        obtain ⟨_, hq_lo, _, hq_abs⟩ := hN q hq_t
        obtain ⟨_, hd_lo, hd_hi, hd_abs⟩ := hN d hd_t
        have hr_p : r2D p = p 2 := by
          dsimp [r2D]; have h : |p 2| = p 2 := abs_of_nonneg (by linarith); rw [h, max_eq_right hp_abs]
        have hr_q : r2D q = q 2 := by
          dsimp [r2D]; have h : |q 2| = q 2 := abs_of_nonneg (by linarith); rw [h, max_eq_right hq_abs]
        have hr_d : r2D d = d 2 := by
          dsimp [r2D]; have h : |d 2| = d 2 := abs_of_nonneg (by linarith); rw [h, max_eq_right hd_abs]
        constructor
        · rintro ⟨hpb, hqb⟩
          have hd_ne' := hd_ne r_b hpb hqb
          have hd_lt : d 2 < r_b := lt_of_le_of_ne hd_hi (by intro h; exact hd_ne' (hr_d.trans h))
          have hp_eq : p 2 = r_b := hr_p.symm.trans hpb
          have hq_eq : q 2 = r_b := hr_q.symm.trans hqb
          rw [hp_eq, hq_eq] at hdet_pqd ⊢
          have hqp : q 0 - p 0 < 0 := by nlinarith
          nlinarith
        · rintro ⟨hpa, hqa⟩
          have hd_ne' := hd_ne r_a hpa hqa
          have hd_gt : r_a < d 2 := lt_of_le_of_ne hd_lo (by intro h; exact hd_ne' (hr_d.trans h.symm))
          have hp_eq : p 2 = r_a := hr_p.symm.trans hpa
          have hq_eq : q 2 = r_a := hr_q.symm.trans hqa
          rw [hp_eq, hq_eq] at hdet_pqd ⊢
          have hqp : 0 < q 0 - p 0 := by nlinarith
          nlinarith
      · obtain ⟨_, hp_lo, _, hp_abs⟩ := hW p hp_t
        obtain ⟨_, hq_lo, _, hq_abs⟩ := hW q hq_t
        obtain ⟨_, hd_lo, hd_hi, hd_abs⟩ := hW d hd_t
        have hr_p : r2D p = 2 - p 0 := by
          dsimp [r2D]; have h : |p 0 - 2| = 2 - p 0 := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
          rw [h, max_eq_left hp_abs]
        have hr_q : r2D q = 2 - q 0 := by
          dsimp [r2D]; have h : |q 0 - 2| = 2 - q 0 := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
          rw [h, max_eq_left hq_abs]
        have hr_d : r2D d = 2 - d 0 := by
          dsimp [r2D]; have h : |d 0 - 2| = 2 - d 0 := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
          rw [h, max_eq_left hd_abs]
        constructor
        · rintro ⟨hpb, hqb⟩
          have hd_ne' := hd_ne r_b hpb hqb
          have hd_lt : 2 - d 0 < r_b := lt_of_le_of_ne hd_hi (by intro h; exact hd_ne' (hr_d.trans h))
          have hp_eq : p 0 = 2 - r_b := by linarith [hr_p.symm.trans hpb]
          have hq_eq : q 0 = 2 - r_b := by linarith [hr_q.symm.trans hqb]
          rw [hp_eq, hq_eq] at hdet_pqd ⊢
          have hqp : q 2 - p 2 < 0 := by nlinarith
          nlinarith
        · rintro ⟨hpa, hqa⟩
          have hd_ne' := hd_ne r_a hpa hqa
          have hd_gt : r_a < 2 - d 0 := lt_of_le_of_ne hd_lo (by intro h; exact hd_ne' (hr_d.trans h.symm))
          have hp_eq : p 0 = 2 - r_a := by linarith [hr_p.symm.trans hpa]
          have hq_eq : q 0 = 2 - r_a := by linarith [hr_q.symm.trans hqa]
          rw [hp_eq, hq_eq] at hdet_pqd ⊢
          have hqp : 0 < q 2 - p 2 := by nlinarith
          nlinarith
      · obtain ⟨_, hp_lo, _, hp_abs⟩ := hS p hp_t
        obtain ⟨_, hq_lo, _, hq_abs⟩ := hS q hq_t
        obtain ⟨_, hd_lo, hd_hi, hd_abs⟩ := hS d hd_t
        have hr_p : r2D p = -p 2 := by
          dsimp [r2D]; have h : |p 2| = -p 2 := abs_of_nonpos (by linarith); rw [h, max_eq_right hp_abs]
        have hr_q : r2D q = -q 2 := by
          dsimp [r2D]; have h : |q 2| = -q 2 := abs_of_nonpos (by linarith); rw [h, max_eq_right hq_abs]
        have hr_d : r2D d = -d 2 := by
          dsimp [r2D]; have h : |d 2| = -d 2 := abs_of_nonpos (by linarith); rw [h, max_eq_right hd_abs]
        constructor
        · rintro ⟨hpb, hqb⟩
          have hd_ne' := hd_ne r_b hpb hqb
          have hd_lt : -d 2 < r_b := lt_of_le_of_ne hd_hi (by intro h; exact hd_ne' (hr_d.trans h))
          have hp_eq : p 2 = -r_b := by linarith [hr_p.symm.trans hpb]
          have hq_eq : q 2 = -r_b := by linarith [hr_q.symm.trans hqb]
          rw [hp_eq, hq_eq] at hdet_pqd ⊢
          have hqp : 0 < q 0 - p 0 := by nlinarith
          nlinarith
        · rintro ⟨hpa, hqa⟩
          have hd_ne' := hd_ne r_a hpa hqa
          have hd_gt : r_a < -d 2 := lt_of_le_of_ne hd_lo (by intro h; exact hd_ne' (hr_d.trans h.symm))
          have hp_eq : p 2 = -r_a := by linarith [hr_p.symm.trans hpa]
          have hq_eq : q 2 = -r_a := by linarith [hr_q.symm.trans hqa]
          rw [hp_eq, hq_eq] at hdet_pqd ⊢
          have hqp : q 0 - p 0 < 0 := by nlinarith
          nlinarith
    intro e he
    refine ⟨fun hrb => ?_, fun hra => ?_⟩
    · have hpos := (hSign e.1 e.2 he).1 hrb
      refine ⟨hpos, (hMem_bdryEdges L e).mpr ⟨he, fun hrev => ?_⟩⟩
      have hpos_rev := (hSign e.2 e.1 hrev).1 ⟨hrb.2, hrb.1⟩
      linarith
    · have hneg := (hSign e.1 e.2 he).2 hra
      refine ⟨hneg, (hMem_bdryEdges L e).mpr ⟨he, fun hrev => ?_⟩⟩
      have hneg_rev := (hSign e.2 e.1 hrev).2 ⟨hra.2, hra.1⟩
      linarith

  
  let E_buf : List (R3 × R3) :=
    (annBdryEdges T_ramp).filter (fun e => @decide (r2D e.1 = r_buf) (Classical.propDecidable _))
  let E_free_0 : List (R3 × R3) :=
    (annBdryEdges T_ramp).filter (fun e => @decide (r2D e.1 = r_free) (Classical.propDecidable _))

  have hTramp_bdry_ends : ∀ e ∈ annBdryEdges T_ramp,
      (r2D e.1 = r_buf ∧ r2D e.2 = r_buf ∧ segment ℝ e.1 e.2 ⊆ planarFrameBdry 0 r_buf ∧
        0 < (if flatAtLo then (1 : ℝ) else -1) * ((e.1 0 - 2) * e.2 2 - e.1 2 * (e.2 0 - 2))) ∨
      (r2D e.1 = r_free ∧ r2D e.2 = r_free ∧ segment ℝ e.1 e.2 ⊆ planarFrameBdry 0 r_free) := by
    intro e he
    have he_dir := ((hMem_bdryEdges T_ramp e).mp he).1
    have he1_bc : e.1 ∈ annBdryCarrier T_ramp := ⟨e, he, left_mem_segment ℝ e.1 e.2⟩
    rw [hBdryCarr_Tramp] at he1_bc
    obtain ⟨h1a, h1b, h2a, h2b⟩ := hEdges_Tramp e he_dir
    cases flatAtLo
    · dsimp [r_ramp_lo, r_ramp_hi, r_buf, r_free] at he1_bc h1a h1b h2a h2b ⊢
      rcases he1_bc with he1_lo | he1_hi
      · left
        have hr1 : r2D e.1 = (r_lo + r_z1) / 2 := he1_lo.1
        have hr12 := h2a.mpr ⟨he, hr1⟩
        obtain ⟨hseg, hdet⟩ := h2b hr1 he
        exact ⟨hr12.1, hr12.2, hseg, by linarith⟩
      · right
        have hr1 : r2D e.1 = r_hi := he1_hi.1
        have hr12 := h1a.mpr ⟨he, hr1⟩
        exact ⟨hr12.1, hr12.2, (h1b hr1 he).1⟩
    · dsimp [r_ramp_lo, r_ramp_hi, r_buf, r_free] at he1_bc h1a h1b h2a h2b ⊢
      rcases he1_bc with he1_lo | he1_hi
      · right
        have hr1 : r2D e.1 = r_lo := he1_lo.1
        have hr12 := h2a.mpr ⟨he, hr1⟩
        exact ⟨hr12.1, hr12.2, (h2b hr1 he).1⟩
      · left
        have hr1 : r2D e.1 = (r_z2 + r_hi) / 2 := he1_hi.1
        have hr12 := h1a.mpr ⟨he, hr1⟩
        obtain ⟨hseg, hdet⟩ := h1b hr1 he
        exact ⟨hr12.1, hr12.2, hseg, by linarith⟩

  have hCov_Ebuf : planarFrameBdry 0 r_buf = (⋃ e ∈ E_buf, segment ℝ e.1 e.2) := by
    ext y
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hy
      have hy_bc : y ∈ annBdryCarrier T_ramp := by
        rw [hBdryCarr_Tramp]
        dsimp [r_ramp_lo, r_ramp_hi]
        cases flatAtLo <;> simp [r_buf] at hy ⊢ <;> [exact Or.inl hy; exact Or.inr hy]
      rcases hy_bc with ⟨e, he, hy_seg⟩
      rcases hTramp_bdry_ends e he with ⟨hr1, _, _, _⟩ | ⟨_, _, hseg_fr⟩
      · refine ⟨e, ?_, hy_seg⟩
        simp only [E_buf, List.mem_filter, he, true_and, decide_eq_true_eq]
        exact hr1
      · exfalso
        exact hr_buf_ne_free (hy.1.symm.trans (hseg_fr hy_seg).1)
    · rintro ⟨e, he_buf, hy_seg⟩
      simp only [E_buf, List.mem_filter, decide_eq_true_eq] at he_buf
      rcases hTramp_bdry_ends e he_buf.1 with ⟨_, _, hseg, _⟩ | ⟨hr_fr, _, _⟩
      · exact hseg hy_seg
      · exact absurd (he_buf.2.symm.trans hr_fr) hr_buf_ne_free

  have hCov_Efree0 : planarFrameBdry 0 r_free = (⋃ e ∈ E_free_0, segment ℝ e.1 e.2) := by
    ext y
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hy
      have hy_bc : y ∈ annBdryCarrier T_ramp := by
        rw [hBdryCarr_Tramp]
        dsimp [r_ramp_lo, r_ramp_hi]
        cases flatAtLo <;> simp [r_free] at hy ⊢ <;> [exact Or.inr hy; exact Or.inl hy]
      rcases hy_bc with ⟨e, he, hy_seg⟩
      rcases hTramp_bdry_ends e he with ⟨_, _, hseg_buf, _⟩ | ⟨hr1, _, _⟩
      · exfalso
        exact hr_buf_ne_free ((hseg_buf hy_seg).1.symm.trans hy.1)
      · refine ⟨e, ?_, hy_seg⟩
        simp only [E_free_0, List.mem_filter, he, true_and, decide_eq_true_eq]
        exact hr1
    · rintro ⟨e, he_fr, hy_seg⟩
      simp only [E_free_0, List.mem_filter, decide_eq_true_eq] at he_fr
      rcases hTramp_bdry_ends e he_fr.1 with ⟨hr_bf, _, _, _⟩ | ⟨_, _, hseg⟩
      · exact absurd (hr_bf.symm.trans he_fr.2) hr_buf_ne_free
      · exact hseg hy_seg

  
  let ι₀_lin : R3 →ₗ[ℝ] R3 := {
    toFun := fun u => BraidClosure.mkR3 (u 0) 0 (u 2)
    map_add' := fun x y => by ext i; fin_cases i <;> simp [BraidClosure.mkR3]
    map_smul' := fun r x => by ext i; fin_cases i <;> simp [BraidClosure.mkR3]
  }
  let ι₀_aff : R3 →ᵃ[ℝ] R3 := ι₀_lin.toAffineMap
  let ι_cs_aff : R3 →ᵃ[ℝ] R3 :=
    ι₀_lin.toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 0 c_s 0)

  have hι0_apply : ∀ u : R3, ι₀_aff u = BraidClosure.mkR3 (u 0) 0 (u 2) := fun _ => rfl
  have hιcs_apply : ∀ v : R3, ι_cs_aff v = BraidClosure.mkR3 (v 0) c_s (v 2) := by
    intro v
    refine hExtR3 _ _ ?_ ?_ ?_ <;> simp [ι_cs_aff, ι₀_lin, BraidClosure.mkR3]
  have hι_left_cs : ∀ u : R3, u 1 = c_s → ι_cs_aff (ι₀_aff u) = u := by
    intro u hu1
    rw [hιcs_apply, hι0_apply]
    exact hExtR3 _ _ (by simp [hMk0]) (by simp [hMk1, hu1]) (by simp [hMk2])

  let E_tgt_0 : List (R3 × R3) := E_tgt.map (fun e => (ι₀_aff (Φ_col e.1), ι₀_aff (Φ_col e.2)))

  have hEtgt0_nd : E_tgt_0.Nodup := by
    refine hEtgt_nd.map_on ?_
    intro e₁ he₁ e₂ he₂ hEq
    have h1 := (Prod.mk.inj hEq).1
    have h2 := (Prod.mk.inj hEq).2
    have hu1_1 : (Φ_col e₁.1) 1 = c_s := (hEtgt_props e₁ he₁).2.1.2
    have hu1_2 : (Φ_col e₂.1) 1 = c_s := (hEtgt_props e₂ he₂).2.1.2
    have hu2_1 : (Φ_col e₁.2) 1 = c_s := (hEtgt_props e₁ he₁).2.2.1.2
    have hu2_2 : (Φ_col e₂.2) 1 = c_s := (hEtgt_props e₂ he₂).2.2.1.2
    have hΦ1 : Φ_col e₁.1 = Φ_col e₂.1 := by
      rw [← hι_left_cs _ hu1_1, ← hι_left_cs _ hu1_2, h1]
    have hΦ2 : Φ_col e₁.2 = Φ_col e₂.2 := by
      rw [← hι_left_cs _ hu2_1, ← hι_left_cs _ hu2_2, h2]
    refine Prod.ext ?_ ?_
    · rw [← (hEnd_β e₁ he₁).1, ← (hEnd_β e₂ he₂).1, hΦ1]
    · rw [← (hEnd_β e₁ he₁).2, ← (hEnd_β e₂ he₂).2, hΦ2]

  have hCov_Etgt0 : planarFrameBdry 0 r_seam = (⋃ d ∈ E_tgt_0, segment ℝ d.1 d.2) := by
    ext v
    simp only [E_tgt_0, List.mem_map, Set.mem_iUnion, exists_prop]
    constructor
    · intro hv
      have hu_mem : ι_cs_aff v ∈ planarFrameBdry c_s r_seam := by
        rw [hιcs_apply]
        exact ⟨by simp only [hMk0, hMk2]; exact hv.1, hMk1 _ _ _⟩
      rw [hCov_Etgt, Set.mem_iUnion₂] at hu_mem
      rcases hu_mem with ⟨e, he, huv⟩
      have hv_eq : ι₀_aff (ι_cs_aff v) = v := by
        rw [hιcs_apply, hι0_apply]
        exact hExtR3 _ _ (by simp [hMk0]) (by simp [hMk1, hv.2]) (by simp [hMk2])
      have hv_seg : v ∈ ι₀_aff '' segment ℝ (Φ_col e.1) (Φ_col e.2) := ⟨ι_cs_aff v, huv, hv_eq⟩
      rw [image_segment ℝ ι₀_aff] at hv_seg
      exact ⟨(ι₀_aff (Φ_col e.1), ι₀_aff (Φ_col e.2)), ⟨e, he, rfl⟩, hv_seg⟩
    · rintro ⟨_, ⟨e, he, rfl⟩, hv_seg⟩
      dsimp only at hv_seg
      rw [← image_segment ℝ ι₀_aff] at hv_seg
      rcases hv_seg with ⟨u, hu_seg, rfl⟩
      have hu_bdry : u ∈ planarFrameBdry c_s r_seam := by
        rw [hCov_Etgt]; exact Set.mem_biUnion he hu_seg
      rw [hι0_apply]
      exact ⟨by simp only [hMk0, hMk2]; exact hu_bdry.1, hMk1 _ _ _⟩

  have hDisjSeg_Etgt0 : ∀ d₁ ∈ E_tgt_0, ∀ d₂ ∈ E_tgt_0, d₁ ≠ d₂ →
      Disjoint (openSegment ℝ d₁.1 d₁.2) (segment ℝ d₂.1 d₂.2) := by
    intro d₁ hd₁ d₂ hd₂ hd_ne
    rcases List.mem_map.mp hd₁ with ⟨e₁, he₁, rfl⟩
    rcases List.mem_map.mp hd₂ with ⟨e₂, he₂, rfl⟩
    have he_ne : e₁ ≠ e₂ := by rintro rfl; exact hd_ne rfl
    rw [Set.disjoint_left]
    intro v hv_open hv_seg
    dsimp only at hv_open hv_seg
    have hu_open : ι_cs_aff v ∈ openSegment ℝ (Φ_col e₁.1) (Φ_col e₁.2) := by
      have hm : ι_cs_aff v ∈ ι_cs_aff '' openSegment ℝ (ι₀_aff (Φ_col e₁.1)) (ι₀_aff (Φ_col e₁.2)) :=
        Set.mem_image_of_mem _ hv_open
      rwa [image_openSegment ℝ ι_cs_aff, hι_left_cs _ (hEtgt_props e₁ he₁).2.1.2,
           hι_left_cs _ (hEtgt_props e₁ he₁).2.2.1.2] at hm
    have hu_seg : ι_cs_aff v ∈ segment ℝ (Φ_col e₂.1) (Φ_col e₂.2) := by
      have hm : ι_cs_aff v ∈ ι_cs_aff '' segment ℝ (ι₀_aff (Φ_col e₂.1)) (ι₀_aff (Φ_col e₂.2)) :=
        Set.mem_image_of_mem _ hv_seg
      rwa [image_segment ℝ ι_cs_aff, hι_left_cs _ (hEtgt_props e₂ he₂).2.1.2,
           hι_left_cs _ (hEtgt_props e₂ he₂).2.2.1.2] at hm
    exact Set.disjoint_left.mp (hDisjSeg_Etgt e₁ he₁ e₂ he₂ he_ne) hu_open hu_seg

  let V_buf_0 : List R3 := E_buf.flatMap (fun e => [e.1, e.2])
  let V_tgt_0 : List R3 := E_tgt_0.flatMap (fun d => [d.1, d.2])

  have hMem_Vbuf0 : ∀ w : R3, w ∈ V_buf_0 ↔ ∃ e ∈ E_buf, w = e.1 ∨ w = e.2 := by
    intro w; simp [V_buf_0]
  have hMem_Vtgt0 : ∀ w : R3, w ∈ V_tgt_0 ↔ ∃ d ∈ E_tgt_0, w = d.1 ∨ w = d.2 := by
    intro w; simp [V_tgt_0]

  have hVbuf0_bdry : ∀ w ∈ V_buf_0, w ∈ planarFrameBdry 0 r_buf := by
    intro w hw
    rw [hMem_Vbuf0] at hw
    rcases hw with ⟨e, he, rfl | rfl⟩
    · rw [hCov_Ebuf]; exact Set.mem_biUnion he (left_mem_segment ℝ e.1 e.2)
    · rw [hCov_Ebuf]; exact Set.mem_biUnion he (right_mem_segment ℝ e.1 e.2)

  have hVtgt0_bdry : ∀ w ∈ V_tgt_0, w ∈ planarFrameBdry 0 r_seam := by
    intro w hw
    rw [hMem_Vtgt0] at hw
    rcases hw with ⟨d, hd, rfl | rfl⟩
    · rw [hCov_Etgt0]; exact Set.mem_biUnion hd (left_mem_segment ℝ d.1 d.2)
    · rw [hCov_Etgt0]; exact Set.mem_biUnion hd (right_mem_segment ℝ d.1 d.2)

  have hTmatch_y1 : ∀ t ∈ T_match, t.1 1 = 0 ∧ t.2.1 1 = 0 ∧ t.2.2 1 = 0 := by
    intro t ht
    have hm1 : t.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hm2 : t.2.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hm3 : t.2.2 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    rcases hQuad_Tmatch t ht with hE | hN | hW | hS
    · exact ⟨(hE t.1 hm1).1, (hE t.2.1 hm2).1, (hE t.2.2 hm3).1⟩
    · exact ⟨(hN t.1 hm1).1, (hN t.2.1 hm2).1, (hN t.2.2 hm3).1⟩
    · exact ⟨(hW t.1 hm1).1, (hW t.2.1 hm2).1, (hW t.2.2 hm3).1⟩
    · exact ⟨(hS t.1 hm1).1, (hS t.2.1 hm2).1, (hS t.2.2 hm3).1⟩

  have hWs_in_bdry : ∀ w ∈ V_buf_0 ++ V_tgt_0, w ∈ annBdryCarrier T_match := by
    intro w hw
    rw [hBdryCarr_Tmatch]
    rcases List.mem_append.mp hw with hw_buf | hw_tgt
    · have hb := hVbuf0_bdry w hw_buf
      dsimp [r_match_lo, r_match_hi]
      cases flatAtLo <;> simp [r_buf] at hb ⊢ <;> [exact Or.inr hb; exact Or.inl hb]
    · have hs := hVtgt0_bdry w hw_tgt
      dsimp [r_match_lo, r_match_hi]
      cases flatAtLo <;> simp [r_seam] at hs ⊢ <;> [exact Or.inl hs; exact Or.inr hs]

  obtain ⟨T_match', hTmatch'_ne_imp, hOri_Tmatch', hCarr_Tmatch', hBdryCarr_Tmatch',
      _, hDet_Tmatch', hSub_Tmatch', hVerts_Tmatch', hBdrySub_Tmatch'⟩ :=
    csus_sc_bdry_stellar_subdivision T_match (V_buf_0 ++ V_tgt_0)
      hOri_Tmatch hTmatch_y1 hDet_Tmatch hWs_in_bdry

  have hTmatch'_ne : T_match' ≠ [] := hTmatch'_ne_imp hTmatch_ne
  have hQuad_Tmatch' : ∀ t' ∈ T_match', QuadTrap r_match_lo r_match_hi t' := by
    intro t' ht'
    obtain ⟨t, ht, hsub⟩ := hSub_Tmatch' t' ht'
    rcases hQuad_Tmatch t ht with hE | hN | hW | hS
    · exact Or.inl (fun y hy => hE y (hsub hy))
    · exact Or.inr (Or.inl (fun y hy => hN y (hsub hy)))
    · exact Or.inr (Or.inr (Or.inl (fun y hy => hW y (hsub hy))))
    · exact Or.inr (Or.inr (Or.inr (fun y hy => hS y (hsub hy))))

  
  have hLocalizeEnd : ∀ (r_end : ℝ) (E_ref : List (R3 × R3)),
      (r_end = r_match_lo ∨ r_end = r_match_hi) →
      planarFrameBdry 0 r_end = (⋃ d ∈ E_ref, segment ℝ d.1 d.2) →
      (∀ d ∈ E_ref, d.1 ≠ d.2) →
      (∀ d ∈ E_ref, ∀ p ∈ planes_match,
        (∀ u ∈ segment ℝ d.1 d.2, inner ℝ p.1 u ≤ p.2) ∨
        (∀ u ∈ segment ℝ d.1 d.2, p.2 ≤ inner ℝ p.1 u)) →
      ∀ v ∈ annSurfVerts T_match, r2D v = r_end → ∃ d ∈ E_ref, v = d.1 ∨ v = d.2 := by
    intro r_end E_ref hrend hCov_ref hNe_ref hSign_ref v hv hrv
    have hv_carr : v ∈ planarFrame 0 r_match_lo r_match_hi := by
      rw [← hCarr_Tmatch]; exact hVert_in_Carr T_match v hv
    have hv_bdry : v ∈ planarFrameBdry 0 r_end := ⟨hrv, hv_carr.2.2⟩
    have hv_u : v ∈ ⋃ d ∈ E_ref, segment ℝ d.1 d.2 := by rwa [← hCov_ref]
    rw [Set.mem_iUnion₂] at hv_u
    rcases hv_u with ⟨d, hd_mem, hv_seg⟩
    by_cases hv_end : v = d.1 ∨ v = d.2
    · exact ⟨d, hd_mem, hv_end⟩
    · exfalso
      rcases not_or.mp hv_end with ⟨hv_ne1, hv_ne2⟩
      have hd1_bdry : d.1 ∈ planarFrameBdry 0 r_end := by
        rw [hCov_ref]; exact Set.mem_biUnion hd_mem (left_mem_segment ℝ d.1 d.2)
      have hd2_bdry : d.2 ∈ planarFrameBdry 0 r_end := by
        rw [hCov_ref]; exact Set.mem_biUnion hd_mem (right_mem_segment ℝ d.1 d.2)
      have hv_open_d : v ∈ openSegment ℝ d.1 d.2 := by
        rcases hv_seg with ⟨a, b, ha, hb, hab, hab_eq⟩
        have ha_pos : 0 < a := lt_of_le_of_ne ha (by
          rintro rfl; have hb1 : b = 1 := by linarith
          subst hb1; simp at hab_eq; exact hv_ne2 hab_eq.symm)
        have hb_pos : 0 < b := lt_of_le_of_ne hb (by
          rintro rfl; have ha1 : a = 1 := by linarith
          subst ha1; simp at hab_eq; exact hv_ne1 hab_eq.symm)
        exact ⟨a, b, ha_pos, hb_pos, hab, hab_eq⟩
      have hPin0 : ∀ {x y : R3}, x ∈ planarFrameBdry 0 r_end → y ∈ planarFrameBdry 0 r_end →
          v ∈ openSegment ℝ x y → |v 0 - 2| = r_end → x 0 = v 0 ∧ y 0 = v 0 := by
        rintro x y hx hy ⟨a, b, ha, hb, hab, hcomb⟩ hv0_abs
        have hx_abs : |x 0 - 2| ≤ r_end := by rw [← hx.1]; exact le_max_left _ _
        have hy_abs : |y 0 - 2| ≤ r_end := by rw [← hy.1]; exact le_max_left _ _
        have hcomb0 : a * x 0 + b * y 0 = v 0 := by
          have := congr_arg (fun z : R3 => z 0) hcomb
          simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
        rcases le_or_gt 2 (v 0) with hv2 | hv2
        · have hv0_eq : v 0 - 2 = r_end := by rwa [abs_of_nonneg (by linarith)] at hv0_abs
          have hx_hi : x 0 - 2 ≤ r_end := (abs_le.mp hx_abs).2
          have hy_hi : y 0 - 2 ≤ r_end := (abs_le.mp hy_abs).2
          have hsum : a * (r_end - (x 0 - 2)) + b * (r_end - (y 0 - 2)) = 0 := by
            calc a * (r_end - (x 0 - 2)) + b * (r_end - (y 0 - 2))
                = (a + b) * (r_end + 2) - (a * x 0 + b * y 0) := by ring
              _ = 1 * (r_end + 2) - v 0 := by rw [hab, hcomb0]
              _ = 0 := by linarith
          exact ⟨by nlinarith, by nlinarith⟩
        · have hv0_eq : 2 - v 0 = r_end := by
            rw [abs_of_neg (by linarith)] at hv0_abs; linarith
          have hx_lo : -r_end ≤ x 0 - 2 := (abs_le.mp hx_abs).1
          have hy_lo : -r_end ≤ y 0 - 2 := (abs_le.mp hy_abs).1
          have hsum : a * ((x 0 - 2) + r_end) + b * ((y 0 - 2) + r_end) = 0 := by
            calc a * ((x 0 - 2) + r_end) + b * ((y 0 - 2) + r_end)
                = (a * x 0 + b * y 0) + (a + b) * (r_end - 2) := by ring
              _ = v 0 + 1 * (r_end - 2) := by rw [hcomb0, hab]
              _ = 0 := by linarith
          exact ⟨by nlinarith, by nlinarith⟩
      have hPin2 : ∀ {x y : R3}, x ∈ planarFrameBdry 0 r_end → y ∈ planarFrameBdry 0 r_end →
          v ∈ openSegment ℝ x y → |v 2| = r_end → x 2 = v 2 ∧ y 2 = v 2 := by
        rintro x y hx hy ⟨a, b, ha, hb, hab, hcomb⟩ hv2_abs
        have hx_abs : |x 2| ≤ r_end := by rw [← hx.1]; exact le_max_right _ _
        have hy_abs : |y 2| ≤ r_end := by rw [← hy.1]; exact le_max_right _ _
        have hcomb2 : a * x 2 + b * y 2 = v 2 := by
          have := congr_arg (fun z : R3 => z 2) hcomb
          simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
        rcases le_or_gt 0 (v 2) with hv0 | hv0
        · have hv2_eq : v 2 = r_end := by rwa [abs_of_nonneg hv0] at hv2_abs
          have hx_hi : x 2 ≤ r_end := (abs_le.mp hx_abs).2
          have hy_hi : y 2 ≤ r_end := (abs_le.mp hy_abs).2
          have hsum : a * (r_end - x 2) + b * (r_end - y 2) = 0 := by
            calc a * (r_end - x 2) + b * (r_end - y 2)
                = (a + b) * r_end - (a * x 2 + b * y 2) := by ring
              _ = 1 * r_end - v 2 := by rw [hab, hcomb2]
              _ = 0 := by linarith
          exact ⟨by nlinarith, by nlinarith⟩
        · have hv2_eq : -v 2 = r_end := by rwa [abs_of_neg hv0] at hv2_abs
          have hx_lo : -r_end ≤ x 2 := (abs_le.mp hx_abs).1
          have hy_lo : -r_end ≤ y 2 := (abs_le.mp hy_abs).1
          have hsum : a * (x 2 + r_end) + b * (y 2 + r_end) = 0 := by
            calc a * (x 2 + r_end) + b * (y 2 + r_end)
                = (a * x 2 + b * y 2) + (a + b) * r_end := by ring
              _ = v 2 + 1 * r_end := by rw [hcomb2, hab]
              _ = 0 := by linarith
          exact ⟨by nlinarith, by nlinarith⟩
      rcases hRoot_Tmatch v hv r_end hrend hrv with ⟨hcor0, hcor2⟩ |
          ⟨A, B, p, hp_mem, hA_bdry, hB_bdry, _, hv_open_AB, hp_v, hp_AB_neg⟩
      · obtain ⟨hd1_0, hd2_0⟩ := hPin0 hd1_bdry hd2_bdry hv_open_d hcor0
        obtain ⟨hd1_2, hd2_2⟩ := hPin2 hd1_bdry hd2_bdry hv_open_d hcor2
        exact hNe_ref d hd_mem (hExtR3 _ _ (hd1_0.trans hd2_0.symm)
          (hd1_bdry.2.trans hd2_bdry.2.symm) (hd1_2.trans hd2_2.symm))
      · rcases hv_open_d with ⟨a, b, ha, hb, hab, hv_ab⟩
        have hSign_dp := hSign_ref d hd_mem p hp_mem
        have hProd_nonneg : 0 ≤ (inner ℝ p.1 d.1 - p.2) * (inner ℝ p.1 d.2 - p.2) := by
          rcases hSign_dp with hle | hge
          · have h1 := hle d.1 (left_mem_segment ℝ d.1 d.2)
            have h2 := hle d.2 (right_mem_segment ℝ d.1 d.2)
            nlinarith
          · have h1 := hge d.1 (left_mem_segment ℝ d.1 d.2)
            have h2 := hge d.2 (right_mem_segment ℝ d.1 d.2)
            nlinarith
        rcases max_choice (|v 0 - 2|) (|v 2|) with hmax0 | hmax2
        · have hv0_abs : |v 0 - 2| = r_end := hmax0.symm.trans hrv
          obtain ⟨hA0, hB0⟩ := hPin0 hA_bdry hB_bdry hv_open_AB hv0_abs
          obtain ⟨hd1_0, hd2_0⟩ := hPin0 hd1_bdry hd2_bdry ⟨a, b, ha, hb, hab, hv_ab⟩ hv0_abs
          have hLine : ∀ x : R3, x 0 = v 0 → x 1 = 0 →
              inner ℝ p.1 x - p.2 = p.1 2 * (x 2 - v 2) := by
            intro x hx0 hx1
            rw [← hp_v, hInnerR3 p.1 x, hInnerR3 p.1 v, hx0, hx1, hv_bdry.2]
            ring
          rw [hLine A hA0 hA_bdry.2, hLine B hB0 hB_bdry.2] at hp_AB_neg
          have hp2_ne : p.1 2 ≠ 0 := by intro hz; rw [hz] at hp_AB_neg; norm_num at hp_AB_neg
          have hp2_sq : 0 < (p.1 2) ^ 2 := sq_pos_of_ne_zero hp2_ne
          have hd2_ne : d.1 2 ≠ d.2 2 := by
            intro hz
            exact hNe_ref d hd_mem (hExtR3 _ _ (hd1_0.trans hd2_0.symm)
              (hd1_bdry.2.trans hd2_bdry.2.symm) hz)
          have hd2_sq : 0 < (d.1 2 - d.2 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hd2_ne)
          have hv2_comb : a * d.1 2 + b * d.2 2 = v 2 := by
            have := congr_arg (fun z : R3 => z 2) hv_ab
            simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
          have hProd_eq : (inner ℝ p.1 d.1 - p.2) * (inner ℝ p.1 d.2 - p.2) =
              -(a * b * (p.1 2) ^ 2 * (d.1 2 - d.2 2) ^ 2) := by
            rw [hLine d.1 hd1_0 hd1_bdry.2, hLine d.2 hd2_0 hd2_bdry.2, ← hv2_comb,
              show a = 1 - b by linarith]
            ring
          have hProd_neg : (inner ℝ p.1 d.1 - p.2) * (inner ℝ p.1 d.2 - p.2) < 0 := by
            rw [hProd_eq]; linarith [show 0 < a * b * (p.1 2) ^ 2 * (d.1 2 - d.2 2) ^ 2 by positivity]
          linarith
        · have hv2_abs : |v 2| = r_end := hmax2.symm.trans hrv
          obtain ⟨hA2, hB2⟩ := hPin2 hA_bdry hB_bdry hv_open_AB hv2_abs
          obtain ⟨hd1_2, hd2_2⟩ := hPin2 hd1_bdry hd2_bdry ⟨a, b, ha, hb, hab, hv_ab⟩ hv2_abs
          have hLine : ∀ x : R3, x 2 = v 2 → x 1 = 0 →
              inner ℝ p.1 x - p.2 = p.1 0 * (x 0 - v 0) := by
            intro x hx2 hx1
            rw [← hp_v, hInnerR3 p.1 x, hInnerR3 p.1 v, hx2, hx1, hv_bdry.2]
            ring
          rw [hLine A hA2 hA_bdry.2, hLine B hB2 hB_bdry.2] at hp_AB_neg
          have hp0_ne : p.1 0 ≠ 0 := by intro hz; rw [hz] at hp_AB_neg; norm_num at hp_AB_neg
          have hp0_sq : 0 < (p.1 0) ^ 2 := sq_pos_of_ne_zero hp0_ne
          have hd0_ne : d.1 0 ≠ d.2 0 := by
            intro hz
            exact hNe_ref d hd_mem (hExtR3 _ _ hz
              (hd1_bdry.2.trans hd2_bdry.2.symm) (hd1_2.trans hd2_2.symm))
          have hd0_sq : 0 < (d.1 0 - d.2 0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hd0_ne)
          have hv0_comb : a * d.1 0 + b * d.2 0 = v 0 := by
            have := congr_arg (fun z : R3 => z 0) hv_ab
            simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
          have hProd_eq : (inner ℝ p.1 d.1 - p.2) * (inner ℝ p.1 d.2 - p.2) =
              -(a * b * (p.1 0) ^ 2 * (d.1 0 - d.2 0) ^ 2) := by
            rw [hLine d.1 hd1_2 hd1_bdry.2, hLine d.2 hd2_2 hd2_bdry.2, ← hv0_comb,
              show a = 1 - b by linarith]
            ring
          have hProd_neg : (inner ℝ p.1 d.1 - p.2) * (inner ℝ p.1 d.2 - p.2) < 0 := by
            rw [hProd_eq]; linarith [show 0 < a * b * (p.1 0) ^ 2 * (d.1 0 - d.2 0) ^ 2 by positivity]
          linarith

  have hVerts_Tmatch'_buf : ∀ v : R3,
      (v ∈ annSurfVerts T_match' ∧ r2D v = r_buf) ↔ v ∈ V_buf_0 := by
    intro v
    rw [hVerts_Tmatch', List.mem_append]
    constructor
    · rintro ⟨hv_tm | hv_vb | hv_vt, hrv⟩
      · rw [hMem_Vbuf0]
        refine hLocalizeEnd r_buf E_buf ?_ hCov_Ebuf ?_ ?_ v hv_tm hrv
        · dsimp [r_match_lo, r_match_hi]; cases flatAtLo <;> simp
        · intro d hd
          simp only [E_buf, List.mem_filter] at hd
          exact hDirEdge_ne T_ramp hOri_Tramp d (((hMem_bdryEdges T_ramp d).mp hd.1).1)
        · intro d hd p hp
          simp only [E_buf, List.mem_filter] at hd
          obtain ⟨t, ht, _, _, hseg_t⟩ :=
            hDirEdge_verts T_ramp d (((hMem_bdryEdges T_ramp d).mp hd.1).1)
          rcases hPlanes_Tramp t ht p (hSubPlanes p hp) with hle | hge
          · exact Or.inl (fun u hu => hle u (hseg_t hu))
          · exact Or.inr (fun u hu => hge u (hseg_t hu))
      · exact hv_vb
      · exfalso
        exact hr_buf_ne_seam (hrv.symm.trans (hVtgt0_bdry v hv_vt).1)
    · intro hv_vb
      exact ⟨Or.inr (Or.inl hv_vb), (hVbuf0_bdry v hv_vb).1⟩

  have hVerts_Tmatch'_seam : ∀ v : R3,
      (v ∈ annSurfVerts T_match' ∧ r2D v = r_seam) ↔ v ∈ V_tgt_0 := by
    intro v
    rw [hVerts_Tmatch', List.mem_append]
    constructor
    · rintro ⟨hv_tm | hv_vb | hv_vt, hrv⟩
      · rw [hMem_Vtgt0]
        refine hLocalizeEnd r_seam E_tgt_0 ?_ hCov_Etgt0 ?_ ?_ v hv_tm hrv
        · dsimp [r_match_lo, r_match_hi, r_seam]; cases flatAtLo <;> simp
        · intro d hd hEq
          rcases List.mem_map.mp hd with ⟨e, he, rfl⟩
          dsimp only at hEq
          have hu1 : (Φ_col e.1) 1 = c_s := (hEtgt_props e he).2.1.2
          have hu2 : (Φ_col e.2) 1 = c_s := (hEtgt_props e he).2.2.1.2
          have hΦ : Φ_col e.1 = Φ_col e.2 := by
            rw [← hι_left_cs _ hu1, ← hι_left_cs _ hu2, hEq]
          have he_eq : e.1 = e.2 := by
            rw [← (hEnd_β e he).1, ← (hEnd_β e he).2, hΦ]
          exact (hEtgt_props e he).1 he_eq
        · intro d hd p hp
          rcases List.mem_map.mp hd with ⟨e, he, rfl⟩
          exact hEtgt0_sign e he p hp
      · exfalso
        exact hr_buf_ne_seam ((hVbuf0_bdry v hv_vb).1.symm.trans hrv)
      · exact hv_vt
    · intro hv_vt
      exact ⟨Or.inr (Or.inr hv_vt), (hVtgt0_bdry v hv_vt).1⟩

  
  let E_match_buf : List (R3 × R3) :=
    (annBdryEdges T_match').filter (fun e => @decide (r2D e.1 = r_buf) (Classical.propDecidable _))
  let E_match_seam : List (R3 × R3) :=
    (annBdryEdges T_match').filter (fun e => @decide (r2D e.1 = r_seam) (Classical.propDecidable _))

  have hTmatch'_bdry_ends : ∀ e' ∈ annBdryEdges T_match',
      (r2D e'.1 = r_buf ∧ r2D e'.2 = r_buf ∧ segment ℝ e'.1 e'.2 ⊆ planarFrameBdry 0 r_buf ∧
        0 < (-(if flatAtLo then (1 : ℝ) else -1)) * ((e'.1 0 - 2) * e'.2 2 - e'.1 2 * (e'.2 0 - 2))) ∨
      (r2D e'.1 = r_seam ∧ r2D e'.2 = r_seam ∧ segment ℝ e'.1 e'.2 ⊆ planarFrameBdry 0 r_seam ∧
        0 < (-(if flatAtLo then (-1 : ℝ) else 1)) * ((e'.1 0 - 2) * e'.2 2 - e'.1 2 * (e'.2 0 - 2))) := by
    intro e' he'
    obtain ⟨e, he, hseg_sub, α₁, α₂, hα1, hα12, hα2, he1_eq, he2_eq⟩ := hBdrySub_Tmatch' e' he'
    have he_dir := ((hMem_bdryEdges T_match e).mp he).1
    have he1_bc : e.1 ∈ annBdryCarrier T_match := ⟨e, he, left_mem_segment ℝ e.1 e.2⟩
    rw [hBdryCarr_Tmatch] at he1_bc
    obtain ⟨h1a, h1b, h2a, h2b⟩ := hEdges_Tmatch e he_dir
    have hDetScale : (e'.1 0 - 2) * e'.2 2 - e'.1 2 * (e'.2 0 - 2) =
        (α₂ - α₁) * ((e.1 0 - 2) * e.2 2 - e.1 2 * (e.2 0 - 2)) := by
      rw [he1_eq, he2_eq]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hα_pos : 0 < α₂ - α₁ := by linarith
    cases flatAtLo
    · dsimp [r_match_lo, r_match_hi, r_buf, r_seam] at he1_bc h1a h1b h2a h2b ⊢
      rcases he1_bc with he1_lo | he1_hi
      · right
        obtain ⟨hseg, hdet⟩ := h2b he1_lo.1 he
        have hseg' := hseg_sub.trans hseg
        exact ⟨(hseg' (left_mem_segment ℝ _ _)).1, (hseg' (right_mem_segment ℝ _ _)).1,
          hseg', by rw [hDetScale]; nlinarith⟩
      · left
        obtain ⟨hseg, hdet⟩ := h1b he1_hi.1 he
        have hseg' := hseg_sub.trans hseg
        exact ⟨(hseg' (left_mem_segment ℝ _ _)).1, (hseg' (right_mem_segment ℝ _ _)).1,
          hseg', by rw [hDetScale]; nlinarith⟩
    · dsimp [r_match_lo, r_match_hi, r_buf, r_seam] at he1_bc h1a h1b h2a h2b ⊢
      rcases he1_bc with he1_lo | he1_hi
      · left
        obtain ⟨hseg, hdet⟩ := h2b he1_lo.1 he
        have hseg' := hseg_sub.trans hseg
        exact ⟨(hseg' (left_mem_segment ℝ _ _)).1, (hseg' (right_mem_segment ℝ _ _)).1,
          hseg', by rw [hDetScale]; nlinarith⟩
      · right
        obtain ⟨hseg, hdet⟩ := h1b he1_hi.1 he
        have hseg' := hseg_sub.trans hseg
        exact ⟨(hseg' (left_mem_segment ℝ _ _)).1, (hseg' (right_mem_segment ℝ _ _)).1,
          hseg', by rw [hDetScale]; nlinarith⟩

  have hCov_Ematch_buf : planarFrameBdry 0 r_buf = (⋃ e ∈ E_match_buf, segment ℝ e.1 e.2) := by
    ext y
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hy
      have hy_bc : y ∈ annBdryCarrier T_match' := by
        rw [hBdryCarr_Tmatch', hBdryCarr_Tmatch]
        dsimp [r_match_lo, r_match_hi]
        cases flatAtLo <;> simp [r_buf] at hy ⊢ <;> [exact Or.inr hy; exact Or.inl hy]
      rcases hy_bc with ⟨e, he, hy_seg⟩
      rcases hTmatch'_bdry_ends e he with ⟨hr1, _, _, _⟩ | ⟨_, _, hseg_sm, _⟩
      · exact ⟨e, by simp [E_match_buf, he, hr1], hy_seg⟩
      · exact absurd (hy.1.symm.trans (hseg_sm hy_seg).1) hr_buf_ne_seam
    · rintro ⟨e, he_mb, hy_seg⟩
      simp only [E_match_buf, List.mem_filter, decide_eq_true_eq] at he_mb
      rcases hTmatch'_bdry_ends e he_mb.1 with ⟨_, _, hseg, _⟩ | ⟨hr_sm, _, _, _⟩
      · exact hseg hy_seg
      · exact absurd (he_mb.2.symm.trans hr_sm) hr_buf_ne_seam

  have hCov_Ematch_seam : planarFrameBdry 0 r_seam = (⋃ e ∈ E_match_seam, segment ℝ e.1 e.2) := by
    ext y
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hy
      have hy_bc : y ∈ annBdryCarrier T_match' := by
        rw [hBdryCarr_Tmatch', hBdryCarr_Tmatch]
        dsimp [r_match_lo, r_match_hi]
        cases flatAtLo <;> simp [r_seam] at hy ⊢ <;> [exact Or.inl hy; exact Or.inr hy]
      rcases hy_bc with ⟨e, he, hy_seg⟩
      rcases hTmatch'_bdry_ends e he with ⟨_, _, hseg_bf, _⟩ | ⟨hr1, _, _, _⟩
      · exact absurd ((hseg_bf hy_seg).1.symm.trans hy.1) hr_buf_ne_seam
      · exact ⟨e, by simp [E_match_seam, he, hr1], hy_seg⟩
    · rintro ⟨e, he_ms, hy_seg⟩
      simp only [E_match_seam, List.mem_filter, decide_eq_true_eq] at he_ms
      rcases hTmatch'_bdry_ends e he_ms.1 with ⟨hr_bf, _, _, _⟩ | ⟨_, _, hseg, _⟩
      · exact absurd (hr_bf.symm.trans he_ms.2) hr_buf_ne_seam
      · exact hseg hy_seg

  have hDirEdge_verts_mem : ∀ (L : List AnnTri3) (e : R3 × R3),
      e ∈ annDirEdges L → e.1 ∈ annSurfVerts L ∧ e.2 ∈ annSurfVerts L := by
    intro L e he
    obtain ⟨t, ht, he1, he2, _⟩ := hDirEdge_verts L e he
    unfold annSurfVerts
    simp only [List.mem_dedup, List.mem_flatMap]
    refine ⟨⟨t, ht, ?_⟩, ⟨t, ht, ?_⟩⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1
      rcases he1 with h | h | h <;> simp [h]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he2
      rcases he2 with h | h | h <;> simp [h]

  have hPerm_buf : E_match_buf.Perm (E_buf.map Prod.swap) := by
    refine csus_sc_frame_bdry_opposite_edge_perm r_buf (if flatAtLo then 1 else -1)
      E_buf E_match_buf hr_buf_pos
      (by cases flatAtLo <;> simp)
      ((hOri_Tramp.2.1.filter _).filter _)
      ((hOri_Tmatch'.2.1.filter _).filter _)
      hCov_Ebuf hCov_Ematch_buf
      (fun e₁ he₁ e₂ he₂ hne =>
        hBdryEdges_disj_openSeg T_ramp hOri_Tramp e₁ (List.mem_of_mem_filter he₁)
          e₂ (List.mem_of_mem_filter he₂) hne)
      (fun e₁ he₁ e₂ he₂ hne =>
        hBdryEdges_disj_openSeg T_match' hOri_Tmatch' e₁ (List.mem_of_mem_filter he₁)
          e₂ (List.mem_of_mem_filter he₂) hne)
      (fun e he => by
        simp only [E_buf, List.mem_filter, decide_eq_true_eq] at he
        rcases hTramp_bdry_ends e he.1 with ⟨_, _, _, hdet⟩ | ⟨hr_fr, _, _⟩
        · exact hdet
        · exact absurd (he.2.symm.trans hr_fr) hr_buf_ne_free)
      (fun e he => by
        simp only [E_match_buf, List.mem_filter, decide_eq_true_eq] at he
        rcases hTmatch'_bdry_ends e he.1 with ⟨_, _, _, hdet⟩ | ⟨hr_sm, _, _, _⟩
        · exact hdet
        · exact absurd (he.2.symm.trans hr_sm) hr_buf_ne_seam)
      (fun v => ?_)
    rw [← hMem_Vbuf0, ← hVerts_Tmatch'_buf]
    constructor
    · rintro ⟨hv_tm', hrv⟩
      have hv_bdry : v ∈ planarFrameBdry 0 r_buf := by
        have hv_c := hVert_in_Carr T_match' v hv_tm'
        rw [hCarr_Tmatch', hCarr_Tmatch] at hv_c
        exact ⟨hrv, hv_c.2.2⟩
      rw [hCov_Ematch_buf, Set.mem_iUnion₂] at hv_bdry
      rcases hv_bdry with ⟨e, he_mb, hv_seg⟩
      have he_dir := ((hMem_bdryEdges T_match' e).mp (List.mem_of_mem_filter he_mb)).1
      exact ⟨e, he_mb, hVert_mem_Edge_of_mem_Seg T_match' hOri_Tmatch' v hv_tm' e he_dir hv_seg⟩
    · rintro ⟨e, he_mb, rfl | rfl⟩
      · simp only [E_match_buf, List.mem_filter, decide_eq_true_eq] at he_mb
        have he_dir := ((hMem_bdryEdges T_match' e).mp he_mb.1).1
        exact ⟨(hDirEdge_verts_mem T_match' e he_dir).1, he_mb.2⟩
      · simp only [E_match_buf, List.mem_filter, decide_eq_true_eq] at he_mb
        have he_dir := ((hMem_bdryEdges T_match' e).mp he_mb.1).1
        rcases hTmatch'_bdry_ends e he_mb.1 with ⟨_, hr2, _, _⟩ | ⟨hr_sm, _, _, _⟩
        · exact ⟨(hDirEdge_verts_mem T_match' e he_dir).2, hr2⟩
        · exact absurd (he_mb.2.symm.trans hr_sm) hr_buf_ne_seam

  have hPerm_seam : E_match_seam.Perm (E_tgt_0.map Prod.swap) := by
    refine csus_sc_frame_bdry_opposite_edge_perm r_seam (if flatAtLo then -1 else 1)
      E_tgt_0 E_match_seam hr_seam_pos
      (by cases flatAtLo <;> simp)
      hEtgt0_nd
      ((hOri_Tmatch'.2.1.filter _).filter _)
      hCov_Etgt0 hCov_Ematch_seam
      hDisjSeg_Etgt0
      (fun e₁ he₁ e₂ he₂ hne =>
        hBdryEdges_disj_openSeg T_match' hOri_Tmatch' e₁ (List.mem_of_mem_filter he₁)
          e₂ (List.mem_of_mem_filter he₂) hne)
      (fun d hd => by
        rcases List.mem_map.mp hd with ⟨e, he, rfl⟩
        have hdet := (hEtgt_props e he).2.2.2.2.1
        dsimp only
        simp only [hι0_apply, hMk0, hMk2]
        cases flatAtLo <;> simp at hdet ⊢ <;> linarith)
      (fun e he => by
        simp only [E_match_seam, List.mem_filter, decide_eq_true_eq] at he
        rcases hTmatch'_bdry_ends e he.1 with ⟨hr_bf, _, _, _⟩ | ⟨_, _, _, hdet⟩
        · exact absurd (hr_bf.symm.trans he.2) hr_buf_ne_seam
        · exact hdet)
      (fun v => ?_)
    rw [← hMem_Vtgt0, ← hVerts_Tmatch'_seam]
    constructor
    · rintro ⟨hv_tm', hrv⟩
      have hv_bdry : v ∈ planarFrameBdry 0 r_seam := by
        have hv_c := hVert_in_Carr T_match' v hv_tm'
        rw [hCarr_Tmatch', hCarr_Tmatch] at hv_c
        exact ⟨hrv, hv_c.2.2⟩
      rw [hCov_Ematch_seam, Set.mem_iUnion₂] at hv_bdry
      rcases hv_bdry with ⟨e, he_ms, hv_seg⟩
      have he_dir := ((hMem_bdryEdges T_match' e).mp (List.mem_of_mem_filter he_ms)).1
      exact ⟨e, he_ms, hVert_mem_Edge_of_mem_Seg T_match' hOri_Tmatch' v hv_tm' e he_dir hv_seg⟩
    · rintro ⟨e, he_ms, rfl | rfl⟩
      · simp only [E_match_seam, List.mem_filter, decide_eq_true_eq] at he_ms
        have he_dir := ((hMem_bdryEdges T_match' e).mp he_ms.1).1
        exact ⟨(hDirEdge_verts_mem T_match' e he_dir).1, he_ms.2⟩
      · simp only [E_match_seam, List.mem_filter, decide_eq_true_eq] at he_ms
        have he_dir := ((hMem_bdryEdges T_match' e).mp he_ms.1).1
        rcases hTmatch'_bdry_ends e he_ms.1 with ⟨hr_bf, _, _, _⟩ | ⟨_, hr2, _, _⟩
        · exact absurd (hr_bf.symm.trans he_ms.2) hr_buf_ne_seam
        · exact ⟨(hDirEdge_verts_mem T_match' e he_dir).2, hr2⟩

  have hLink2_Tmatch' : ∀ v ∈ annSurfVerts T_match', ∀ r_end : ℝ,
      (r_end = r_buf ∨ r_end = r_seam) → r2D v = r_end →
      2 ≤ (annLinkArrows T_match' v).length := by
    intro v hv r_end hrend hrv
    have hex_bdry : ∃ e₀ ∈ annBdryEdges T_match', e₀.1 = v ∨ e₀.2 = v := by
      have hv_bdry : v ∈ planarFrameBdry 0 r_end := by
        have hv_c := hVert_in_Carr T_match' v hv
        rw [hCarr_Tmatch', hCarr_Tmatch] at hv_c
        exact ⟨hrv, hv_c.2.2⟩
      rcases hrend with rfl | rfl
      · rw [hCov_Ematch_buf, Set.mem_iUnion₂] at hv_bdry
        rcases hv_bdry with ⟨e, he_mb, hv_seg⟩
        have he_b := List.mem_of_mem_filter he_mb
        exact ⟨e, he_b, (hVert_mem_Edge_of_mem_Seg T_match' hOri_Tmatch' v hv e
          (((hMem_bdryEdges T_match' e).mp he_b).1) hv_seg).imp Eq.symm Eq.symm⟩
      · rw [hCov_Ematch_seam, Set.mem_iUnion₂] at hv_bdry
        rcases hv_bdry with ⟨e, he_ms, hv_seg⟩
        have he_b := List.mem_of_mem_filter he_ms
        exact ⟨e, he_b, (hVert_mem_Edge_of_mem_Seg T_match' hOri_Tmatch' v hv e
          (((hMem_bdryEdges T_match' e).mp he_b).1) hv_seg).imp Eq.symm Eq.symm⟩
    obtain ⟨w_in, w_out, hw_in_bdry, hw_out_bdry⟩ :=
      hOpenFan_bdry T_match' v hOri_Tmatch' hv hex_bdry
    have hr_win : r2D w_in = r_end := by
      rcases hTmatch'_bdry_ends (w_in, v) hw_in_bdry with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩ <;>
        (dsimp at h1 h2; linarith)
    have hr_wout : r2D w_out = r_end := by
      rcases hTmatch'_bdry_ends (v, w_out) hw_out_bdry with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩ <;>
        (dsimp at h1 h2; linarith)
    have hex_a1 : ∃ x₁ : R3, (w_out, x₁) ∈ annLinkArrows T_match' v := by
      have hdir := ((hMem_bdryEdges T_match' (v, w_out)).mp hw_out_bdry).1
      unfold annDirEdges at hdir
      rw [List.mem_flatMap] at hdir
      rcases hdir with ⟨t, ht, ht_e⟩
      obtain ⟨hne12, hne23, hne31⟩ := hDistVerts_surf T_match' hOri_Tmatch' t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ht_e
      unfold annLinkArrows
      rcases ht_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨t.2.2, List.mem_filterMap.mpr ⟨t, ht, by simp⟩⟩
      · exact ⟨t.1, List.mem_filterMap.mpr ⟨t, ht, by simp [Ne.symm hne12]⟩⟩
      · exact ⟨t.2.1, List.mem_filterMap.mpr ⟨t, ht, by simp [hne31, Ne.symm hne23]⟩⟩
    have hex_a2 : ∃ x₂ : R3, (x₂, w_in) ∈ annLinkArrows T_match' v := by
      have hdir := ((hMem_bdryEdges T_match' (w_in, v)).mp hw_in_bdry).1
      unfold annDirEdges at hdir
      rw [List.mem_flatMap] at hdir
      rcases hdir with ⟨t, ht, ht_e⟩
      obtain ⟨hne12, hne23, hne31⟩ := hDistVerts_surf T_match' hOri_Tmatch' t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ht_e
      unfold annLinkArrows
      rcases ht_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨t.2.2, List.mem_filterMap.mpr ⟨t, ht, by simp [Ne.symm hne12]⟩⟩
      · exact ⟨t.1, List.mem_filterMap.mpr ⟨t, ht, by simp [hne31, Ne.symm hne23]⟩⟩
      · exact ⟨t.2.1, List.mem_filterMap.mpr ⟨t, ht, by simp⟩⟩
    obtain ⟨x₁, hx₁_mem⟩ := hex_a1
    obtain ⟨x₂, hx₂_mem⟩ := hex_a2
    have hne_arrows : (w_out, x₁) ≠ (x₂, w_in) := by
      intro hEq
      have hx1_eq : x₁ = w_in := (Prod.mk.inj hEq).2
      rw [hx1_eq] at hx₁_mem
      unfold annLinkArrows at hx₁_mem
      rw [List.mem_filterMap] at hx₁_mem
      rcases hx₁_mem with ⟨⟨a, b, d⟩, ht, hopt⟩
      have hnc := hOri_Tmatch'.2.2.1 (a, b, d) ht
      have hQ := hQuad_Tmatch' (a, b, d) ht
      dsimp only at hopt
      have hAll3 : r2D a = r_end ∧ r2D b = r_end ∧ r2D d = r_end := by
        by_cases h1 : v = a
        · simp [h1] at hopt; rcases hopt with ⟨rfl, rfl⟩
          exact ⟨h1 ▸ hrv, hr_wout, hr_win⟩
        · simp [h1] at hopt
          by_cases h2 : v = b
          · simp [h2] at hopt; rcases hopt with ⟨rfl, rfl⟩
            exact ⟨hr_win, h2 ▸ hrv, hr_wout⟩
          · simp [h2] at hopt
            by_cases h3 : v = d
            · simp [h3] at hopt; rcases hopt with ⟨rfl, rfl⟩
              exact ⟨hr_wout, hr_win, h3 ▸ hrv⟩
            · simp [h3] at hopt
      exact hQuad_not_all3 (le_of_lt hr_match_pos) hnc hQ hAll3
    match hL : annLinkArrows T_match' v with
    | [] => rw [hL] at hx₁_mem; exact absurd hx₁_mem List.not_mem_nil
    | [p₀] =>
      rw [hL, List.mem_singleton] at hx₁_mem hx₂_mem
      exact absurd (hx₁_mem.trans hx₂_mem.symm) hne_arrows
    | _ :: _ :: _ => simp

  
  let T_model : List AnnTri3 := T_ramp ++ T_match'

  have hSeam_buf : ∀ e ∈ E_buf, e ∈ annBdryEdges T_ramp ∧ (e.2, e.1) ∈ annBdryEdges T_match' := by
    intro e he
    refine ⟨List.mem_of_mem_filter he, ?_⟩
    have hsw : (e.2, e.1) ∈ E_buf.map Prod.swap := List.mem_map.mpr ⟨e, he, rfl⟩
    exact List.mem_of_mem_filter (hPerm_buf.symm.subset hsw)

  have hDisjDir_buf : ∀ e ∈ annDirEdges T_ramp, ∀ e' ∈ annDirEdges T_match', e ≠ e' := by
    rintro e he_r _ he_m rfl
    obtain ⟨he1_r, he2_r⟩ := hDirEdge_verts_mem T_ramp e he_r
    obtain ⟨he1_m, he2_m⟩ := hDirEdge_verts_mem T_match' e he_m
    have hc1_r := hVert_in_Carr T_ramp e.1 he1_r
    have hc2_r := hVert_in_Carr T_ramp e.2 he2_r
    have hc1_m := hVert_in_Carr T_match' e.1 he1_m
    have hc2_m := hVert_in_Carr T_match' e.2 he2_m
    rw [hCarr_Tramp] at hc1_r hc2_r
    rw [hCarr_Tmatch', hCarr_Tmatch] at hc1_m hc2_m
    unfold planarFrame at hc1_r hc2_r hc1_m hc2_m
    have hr1 : r2D e.1 = r_buf := by
      dsimp [r_ramp_lo, r_ramp_hi, r_match_lo, r_match_hi, r2D] at hc1_r hc1_m ⊢
      cases flatAtLo <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc1_r hc1_m ⊢ <;> linarith
    have hr2 : r2D e.2 = r_buf := by
      dsimp [r_ramp_lo, r_ramp_hi, r_match_lo, r_match_hi, r2D] at hc2_r hc2_m ⊢
      cases flatAtLo <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc2_r hc2_m ⊢ <;> linarith
    have he_bdry_r : e ∈ annBdryEdges T_ramp := by
      obtain ⟨h1a, _, h2a, _⟩ := hEdges_Tramp e he_r
      dsimp [r_ramp_lo, r_ramp_hi] at h1a h2a
      cases flatAtLo
      · simp only [Bool.false_eq_true, ↓reduceIte] at h2a
        exact (h2a.mp ⟨hr1, hr2⟩).1
      · simp only [↓reduceIte] at h1a
        exact (h1a.mp ⟨hr1, hr2⟩).1
    have he_buf : e ∈ E_buf := by simp [E_buf, he_bdry_r, hr1]
    have hsw_m := (hSeam_buf e he_buf).2
    exact ((hMem_bdryEdges T_match' (e.2, e.1)).mp hsw_m).2 he_m

  have hInterTri_buf : ∀ t₁ ∈ T_ramp, ∀ t₂ ∈ T_match',
      annTriSet t₁ ∩ annTriSet t₂ =
        convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
    intro t₁ ht₁ t₂ ht₂
    refine Set.Subset.antisymm ?_ ?_
    · rintro y ⟨hy1, hy2⟩
      have hc1 : y ∈ planarFrame 0 r_ramp_lo r_ramp_hi := by rw [← hCarr_Tramp]; exact ⟨t₁, ht₁, hy1⟩
      have hc2 : y ∈ planarFrame 0 r_match_lo r_match_hi := by
        rw [← hCarr_Tmatch, ← hCarr_Tmatch']; exact ⟨t₂, ht₂, hy2⟩
      unfold planarFrame at hc1 hc2
      have hry : r2D y = r_buf := by
        dsimp [r_ramp_lo, r_ramp_hi, r_match_lo, r_match_hi, r2D] at hc1 hc2 ⊢
        cases flatAtLo <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc1 hc2 ⊢ <;> linarith
      let A₂ : Set R3 := {v : R3 | v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧ r2D v = r_buf}
      have hy_A2 : y ∈ convexHull ℝ A₂ := by
        rw [← hQuad_face_hull (le_of_lt hr_match_pos)
          (by dsimp [r_match_lo, r_match_hi]; cases flatAtLo <;> simp) (hQuad_Tmatch' t₂ ht₂)]
        exact ⟨hy2, hry⟩
      have hA2_ne : A₂.Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, convexHull_empty] at hy_A2; exact hy_A2
      have hex_e0 : ∃ e₀ ∈ E_buf, A₂ ⊆ {e₀.1, e₀.2} := by
        have hNotAll3 : ¬ (r2D t₂.1 = r_buf ∧ r2D t₂.2.1 = r_buf ∧ r2D t₂.2.2 = r_buf) :=
          hQuad_not_all3 (r_end := r_buf) (le_of_lt hr_match_pos)
            (hOri_Tmatch'.2.2.1 t₂ ht₂) (hQuad_Tmatch' t₂ ht₂)
        have hEdge_in_Ebuf : ∀ p q : R3, (p, q) ∈ annDirEdges T_match' →
            r2D p = r_buf → r2D q = r_buf → (q, p) ∈ E_buf := by
          intro p q hpq hp_r hq_r
          have hbd := hQuad_dirEdge_bdry hr_match_pos hr_match_lt hOri_Tmatch' hDet_Tmatch'
            hQuad_Tmatch' (p, q) hpq
          have hpq_bdry : (p, q) ∈ annBdryEdges T_match' := by
            dsimp [r_match_lo, r_match_hi] at hbd
            cases flatAtLo
            · simp only [Bool.false_eq_true, ↓reduceIte] at hbd
              exact (hbd.1 ⟨hp_r, hq_r⟩).2
            · simp only [↓reduceIte] at hbd
              exact (hbd.2 ⟨hp_r, hq_r⟩).2
          have hpq_mb : (p, q) ∈ E_match_buf := by simp [E_match_buf, hpq_bdry, hp_r]
          have hsw := hPerm_buf.subset hpq_mb
          rcases List.mem_map.mp hsw with ⟨e₀, he₀, he₀_eq⟩
          have : e₀ = (q, p) := by
            rcases e₀ with ⟨a, b⟩; dsimp [Prod.swap] at he₀_eq
            exact Prod.ext (Prod.mk.inj he₀_eq).2 (Prod.mk.inj he₀_eq).1
          rwa [← this]
        have hSingle_in_Ebuf : ∀ v₀ : R3, v₀ ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) →
            r2D v₀ = r_buf → ∃ e₀ ∈ E_buf, v₀ = e₀.1 ∨ v₀ = e₀.2 := by
          intro v₀ hv₀ hrv0
          have hv₀_verts : v₀ ∈ annSurfVerts T_match' := by
            unfold annSurfVerts; simp only [List.mem_dedup, List.mem_flatMap]
            refine ⟨t₂, ht₂, ?_⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv₀
            rcases hv₀ with rfl | rfl | rfl <;> simp
          exact (hMem_Vbuf0 v₀).mp ((hVerts_Tmatch'_buf v₀).mp ⟨hv₀_verts, hrv0⟩)
        by_cases h1 : r2D t₂.1 = r_buf <;> by_cases h2 : r2D t₂.2.1 = r_buf <;>
            by_cases h3 : r2D t₂.2.2 = r_buf
        · exact absurd ⟨h1, h2, h3⟩ hNotAll3
        · refine ⟨(t₂.2.1, t₂.1), hEdge_in_Ebuf t₂.1 t₂.2.1
            (List.mem_flatMap.mpr ⟨t₂, ht₂, by simp⟩) h1 h2, ?_⟩
          rintro v ⟨hv_t, hv_r⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv_t ⊢
          rcases hv_t with rfl | rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl
          · exact absurd hv_r h3
        · refine ⟨(t₂.1, t₂.2.2), hEdge_in_Ebuf t₂.2.2 t₂.1
            (List.mem_flatMap.mpr ⟨t₂, ht₂, by simp⟩) h3 h1, ?_⟩
          rintro v ⟨hv_t, hv_r⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv_t ⊢
          rcases hv_t with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hv_r h2
          · exact Or.inr rfl
        · obtain ⟨e₀, he₀, hv0⟩ := hSingle_in_Ebuf t₂.1 (by simp) h1
          refine ⟨e₀, he₀, ?_⟩
          rintro v ⟨hv_t, hv_r⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv_t ⊢
          rcases hv_t with rfl | rfl | rfl
          · exact hv0
          · exact absurd hv_r h2
          · exact absurd hv_r h3
        · refine ⟨(t₂.2.2, t₂.2.1), hEdge_in_Ebuf t₂.2.1 t₂.2.2
            (List.mem_flatMap.mpr ⟨t₂, ht₂, by simp⟩) h2 h3, ?_⟩
          rintro v ⟨hv_t, hv_r⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv_t ⊢
          rcases hv_t with rfl | rfl | rfl
          · exact absurd hv_r h1
          · exact Or.inr rfl
          · exact Or.inl rfl
        · obtain ⟨e₀, he₀, hv0⟩ := hSingle_in_Ebuf t₂.2.1 (by simp) h2
          refine ⟨e₀, he₀, ?_⟩
          rintro v ⟨hv_t, hv_r⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv_t ⊢
          rcases hv_t with rfl | rfl | rfl
          · exact absurd hv_r h1
          · exact hv0
          · exact absurd hv_r h3
        · obtain ⟨e₀, he₀, hv0⟩ := hSingle_in_Ebuf t₂.2.2 (by simp) h3
          refine ⟨e₀, he₀, ?_⟩
          rintro v ⟨hv_t, hv_r⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv_t ⊢
          rcases hv_t with rfl | rfl | rfl
          · exact absurd hv_r h1
          · exact absurd hv_r h2
          · exact hv0
        · rcases hA2_ne with ⟨v, hv_t, hv_r⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv_t
          rcases hv_t with rfl | rfl | rfl
          · exact absurd hv_r h1
          · exact absurd hv_r h2
          · exact absurd hv_r h3
      obtain ⟨e₀, he₀_buf, hA2_sub⟩ := hex_e0
      have he₀_dir := ((hMem_bdryEdges T_ramp e₀).mp (List.mem_of_mem_filter he₀_buf)).1
      obtain ⟨t₀, ht₀, he0_1, he0_2, _⟩ := hDirEdge_verts T_ramp e₀ he₀_dir
      have hA2_t0 : A₂ ⊆ ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) := by
        intro v hv
        rcases hA2_sub hv with rfl | rfl
        · exact he0_1
        · exact he0_2
      have hy_10 : y ∈ convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₀.1, t₀.2.1, t₀.2.2}) := by
        rw [← hOri_Tramp.2.2.2.1 t₁ ht₁ t₀ ht₀]
        exact ⟨hy1, convexHull_mono hA2_t0 hy_A2⟩
      have hy_inter := hNonCollin_hull_inter t₀.1 t₀.2.1 t₀.2.2 (hOri_Tramp.2.2.1 t₀ ht₀)
        (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₀.1, t₀.2.1, t₀.2.2}) A₂
        Set.inter_subset_right hA2_t0 ⟨hy_10, hy_A2⟩
      refine convexHull_mono ?_ hy_inter
      exact fun v hv => ⟨hv.1.1, hv.2.1⟩
    · exact convexHull_min
        (fun v hv => ⟨subset_convexHull ℝ _ hv.1, subset_convexHull ℝ _ hv.2⟩)
        ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _))

  have hSharedVerts_buf : ∀ v ∈ annSurfVerts T_ramp, v ∈ annSurfVerts T_match' →
      (∃ u_in u_out : R3, (u_in, v) ∈ E_buf ∧ (v, u_out) ∈ E_buf) ∧
      (∀ e ∈ annBdryEdges T_ramp, (e.1 = v ∨ e.2 = v) → e ∈ E_buf) ∧
      (∀ e ∈ annBdryEdges T_match', (e.1 = v ∨ e.2 = v) → (e.2, e.1) ∈ E_buf) ∧
      2 ≤ (annLinkArrows T_match' v).length := by
    intro v hv_r hv_m
    have hc_r := hVert_in_Carr T_ramp v hv_r
    have hc_m := hVert_in_Carr T_match' v hv_m
    rw [hCarr_Tramp] at hc_r
    rw [hCarr_Tmatch', hCarr_Tmatch] at hc_m
    unfold planarFrame at hc_r hc_m
    have hrv : r2D v = r_buf := by
      dsimp [r_ramp_lo, r_ramp_hi, r_match_lo, r_match_hi, r2D] at hc_r hc_m ⊢
      cases flatAtLo <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc_r hc_m ⊢ <;> linarith
    have hv_vb : v ∈ V_buf_0 := (hVerts_Tmatch'_buf v).mp ⟨hv_m, hrv⟩
    obtain ⟨e₀, he₀_buf, hv_e0⟩ := (hMem_Vbuf0 v).mp hv_vb
    have hInc_r : ∀ e ∈ annBdryEdges T_ramp, (e.1 = v ∨ e.2 = v) → e ∈ E_buf := by
      intro e he hev
      rcases hTramp_bdry_ends e he with ⟨hr1, _, _, _⟩ | ⟨hr1, hr2, _⟩
      · simp [E_buf, he, hr1]
      · exfalso
        rcases hev with rfl | rfl
        · exact hr_buf_ne_free (hrv.symm.trans hr1)
        · exact hr_buf_ne_free (hrv.symm.trans hr2)
    have hInc_m : ∀ e ∈ annBdryEdges T_match', (e.1 = v ∨ e.2 = v) → (e.2, e.1) ∈ E_buf := by
      intro e he hev
      rcases hTmatch'_bdry_ends e he with ⟨hr1, _, _, _⟩ | ⟨hr1, hr2, _, _⟩
      · have he_mb : e ∈ E_match_buf := by simp [E_match_buf, he, hr1]
        have hsw := hPerm_buf.subset he_mb
        rcases List.mem_map.mp hsw with ⟨d, hd, hd_eq⟩
        have : d = (e.2, e.1) := by
          rcases d with ⟨a, b⟩; dsimp [Prod.swap] at hd_eq
          exact Prod.ext (Prod.mk.inj hd_eq).2 (Prod.mk.inj hd_eq).1
        rwa [← this]
      · exfalso
        rcases hev with rfl | rfl
        · exact hr_buf_ne_seam (hrv.symm.trans hr1)
        · exact hr_buf_ne_seam (hrv.symm.trans hr2)
    obtain ⟨u_in, u_out, hu_in, hu_out⟩ :=
      hOpenFan_bdry T_ramp v hOri_Tramp hv_r
        ⟨e₀, List.mem_of_mem_filter he₀_buf, by rcases hv_e0 with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]⟩
    exact ⟨⟨u_in, u_out, hInc_r _ hu_in (Or.inr rfl), hInc_r _ hu_out (Or.inl rfl)⟩,
      hInc_r, hInc_m, hLink2_Tmatch' v hv_m r_buf (Or.inl rfl) hrv⟩

  obtain ⟨hOri_Tmodel, hCarr_Tmodel_raw, hBdryEdges_Tmodel_iff, _⟩ :=
    csus_tri_surf_seam_gluing_and_chi_add T_ramp T_match' E_buf
      hOri_Tramp hOri_Tmatch'
      ((hOri_Tramp.2.1.filter _).filter _)
      hSeam_buf hDisjDir_buf hInterTri_buf hSharedVerts_buf

  
  have hCarr_Tmodel : annSurfCarrier T_model = planarFrame 0 r_lo r_hi := by
    change annSurfCarrier (T_ramp ++ T_match') = planarFrame 0 r_lo r_hi
    rw [hCarr_Tmodel_raw, hCarr_Tramp, hCarr_Tmatch', hCarr_Tmatch]
    ext v
    unfold planarFrame
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    dsimp [r_ramp_lo, r_ramp_hi, r_match_lo, r_match_hi]
    constructor
    · intro hv
      cases flatAtLo
      · simp only [Bool.false_eq_true, ↓reduceIte] at hv
        rcases hv with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact ⟨by linarith [hr_buf_bounds.1], h2, h3⟩
        · exact ⟨h1, by linarith [hr_buf_bounds.2], h3⟩
      · simp only [↓reduceIte] at hv
        rcases hv with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact ⟨h1, by linarith [hr_buf_bounds.2], h3⟩
        · exact ⟨by linarith [hr_buf_bounds.1], h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      rcases le_total (max (|v 0 - 2|) (|v 2|)) r_buf with hle | hge
      · cases flatAtLo
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact Or.inr ⟨h1, hle, h3⟩
        · simp only [↓reduceIte]; exact Or.inl ⟨h1, hle, h3⟩
      · cases flatAtLo
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact Or.inl ⟨hge, h2, h3⟩
        · simp only [↓reduceIte]; exact Or.inr ⟨hge, h2, h3⟩

  have hPerm_Tmodel_bdry : (annBdryEdges T_model).Perm (E_match_seam ++ E_free_0) := by
    have hNd_lhs : (annBdryEdges T_model).Nodup := hOri_Tmodel.2.1.filter _
    have hNd_rhs : (E_match_seam ++ E_free_0).Nodup := by
      have hNd_ms : E_match_seam.Nodup := (hOri_Tmatch'.2.1.filter _).filter _
      have hNd_fr : E_free_0.Nodup := (hOri_Tramp.2.1.filter _).filter _
      refine List.nodup_append.mpr ⟨hNd_ms, hNd_fr, ?_⟩
      rintro e he_ms _ he_fr rfl
      simp only [E_match_seam, List.mem_filter, decide_eq_true_eq] at he_ms
      simp only [E_free_0, List.mem_filter, decide_eq_true_eq] at he_fr
      exact hr_seam_ne_free (he_ms.2.symm.trans he_fr.2)
    rw [List.perm_ext_iff_of_nodup hNd_lhs hNd_rhs]
    intro e
    change e ∈ annBdryEdges (T_ramp ++ T_match') ↔ e ∈ E_match_seam ++ E_free_0
    rw [hBdryEdges_Tmodel_iff, List.mem_append]
    constructor
    · rintro (⟨he_r, hne_buf⟩ | ⟨he_m, hnsw_buf⟩)
      · rcases hTramp_bdry_ends e he_r with ⟨hr1, _, _, _⟩ | ⟨hr1, _, _⟩
        · exact absurd (by simp [E_buf, he_r, hr1]) hne_buf
        · exact Or.inr (by simp [E_free_0, he_r, hr1])
      · rcases hTmatch'_bdry_ends e he_m with ⟨hr1, _, _, _⟩ | ⟨hr1, _, _, _⟩
        · exfalso
          have he_mb : e ∈ E_match_buf := by simp [E_match_buf, he_m, hr1]
          rcases List.mem_map.mp (hPerm_buf.subset he_mb) with ⟨d, hd, hd_eq⟩
          have : d = (e.2, e.1) := by
            rcases d with ⟨a, b⟩; dsimp [Prod.swap] at hd_eq
            exact Prod.ext (Prod.mk.inj hd_eq).2 (Prod.mk.inj hd_eq).1
          exact hnsw_buf (this ▸ hd)
        · exact Or.inl (by simp [E_match_seam, he_m, hr1])
    · rintro (he_ms | he_fr)
      · right
        simp only [E_match_seam, List.mem_filter, decide_eq_true_eq] at he_ms
        refine ⟨he_ms.1, fun hsw => ?_⟩
        rcases hTmatch'_bdry_ends e he_ms.1 with ⟨hr_bf, _, _, _⟩ | ⟨_, hr2, _, _⟩
        · exact hr_buf_ne_seam (hr_bf.symm.trans he_ms.2)
        · simp only [E_buf, List.mem_filter, decide_eq_true_eq] at hsw
          exact hr_buf_ne_seam (hsw.2.symm.trans hr2)
      · left
        simp only [E_free_0, List.mem_filter, decide_eq_true_eq] at he_fr
        refine ⟨he_fr.1, fun hbf => ?_⟩
        simp only [E_buf, List.mem_filter, decide_eq_true_eq] at hbf
        exact hr_buf_ne_free (hbf.2.symm.trans he_fr.2)

  have hBdryCarr_Tmodel :
      annBdryCarrier T_model = planarFrameBdry 0 r_lo ∪ planarFrameBdry 0 r_hi := by
    have hUnion : annBdryCarrier T_model = planarFrameBdry 0 r_seam ∪ planarFrameBdry 0 r_free := by
      rw [hCov_Ematch_seam, hCov_Efree0]
      ext y
      unfold annBdryCarrier
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨e, he, hy⟩
        rcases List.mem_append.mp (hPerm_Tmodel_bdry.subset he) with hms | hfr
        · exact Or.inl ⟨e, hms, hy⟩
        · exact Or.inr ⟨e, hfr, hy⟩
      · rintro (⟨e, hms, hy⟩ | ⟨e, hfr, hy⟩)
        · exact ⟨e, hPerm_Tmodel_bdry.symm.subset (List.mem_append_left _ hms), hy⟩
        · exact ⟨e, hPerm_Tmodel_bdry.symm.subset (List.mem_append_right _ hfr), hy⟩
    rw [hUnion]
    dsimp [r_seam, r_free]
    cases flatAtLo
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]; exact Set.union_comm _ _

  have hChi_Tmodel : annNegTwoChi T_model = 0 :=
    hFrameChi 0 r_lo r_hi T_model hr_lo_pos hr_lo_hi hOri_Tmodel hCarr_Tmodel hBdryCarr_Tmodel

  let f : R3 → R3 := fun v => β (Υ v)
  let mapT : AnnTri3 → AnnTri3 := fun d => (f d.1, f d.2.1, f d.2.2)
  let mapE : R3 × R3 → R3 × R3 := fun e => (f e.1, f e.2)
  let K_side : List AnnTri3 := T_model.map mapT
  let E_free : List (R3 × R3) := E_free_0.map mapE

  have hProps_f : ∀ v ∈ planarFrame 0 r_lo r_hi,
      f v ∈ V_out \ O_sub ∧
      Φ_col (f v) = Υ v ∧
      plTorusDist (Φ_col (f v)) = r2D v ∧
      f v ∈ annSubShell V_out O_sub Φ_col ∧
      r_lo ≤ plTorusDist (Φ_col (f v)) ∧
      plTorusDist (Φ_col (f v)) ≤ r_hi := by
    intro v hv
    obtain ⟨_, hsh12, _, _, _, hdist⟩ := hShell_Υ v hv
    have hmem_V : f v ∈ V_out \ O_sub := hMaps_β hsh12
    have hΦ_eq : Φ_col (f v) = Υ v := hInv_β (Υ v) hsh12
    have hdist_f : plTorusDist (Φ_col (f v)) = r2D v := by rw [hΦ_eq]; exact hdist
    unfold planarFrame at hv
    refine ⟨hmem_V, hΦ_eq, hdist_f, ⟨hmem_V, ?_, ?_⟩, ?_, ?_⟩
    · rw [hdist_f]; dsimp [r2D]; linarith [hv.1]
    · rw [hdist_f]; dsimp [r2D]; linarith [hv.2.1]
    · rw [hdist_f]; exact hv.1
    · rw [hdist_f]; exact hv.2.1

  have hInj_f : Set.InjOn f (planarFrame 0 r_lo r_hi) := by
    intro v₁ hv₁ v₂ hv₂ hEq
    have hΥ_eq : Υ v₁ = Υ v₂ := by
      rw [← (hProps_f v₁ hv₁).2.1, ← (hProps_f v₂ hv₂).2.1, hEq]
    exact hInj_Υ hv₁.2.2 hv₂.2.2 hΥ_eq

  have hAff_Tmodel : ∀ d ∈ T_model, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f A (annTriSet d) := by
    intro d hd
    rcases List.mem_append.mp hd with hd_r | hd_m
    · refine hAff_ramp d ?_ (hPlanes_Tramp d hd_r)
      have hlo_le : r_lo ≤ r_ramp_lo := by
        dsimp [r_ramp_lo]; cases flatAtLo <;> simp <;> linarith [hr_buf_bounds.1]
      have hhi_ge : r_ramp_hi ≤ r_hi := by
        dsimp [r_ramp_hi]; cases flatAtLo <;> simp <;> linarith [hr_buf_bounds.2]
      rcases hQuad_Tramp d hd_r with hE | hN | hW | hS
      · exact Or.inl fun v hv =>
          ⟨(hE v hv).1, le_trans hlo_le (hE v hv).2.1, le_trans (hE v hv).2.2.1 hhi_ge, (hE v hv).2.2.2⟩
      · exact Or.inr (Or.inl fun v hv =>
          ⟨(hN v hv).1, le_trans hlo_le (hN v hv).2.1, le_trans (hN v hv).2.2.1 hhi_ge, (hN v hv).2.2.2⟩)
      · exact Or.inr (Or.inr (Or.inl fun v hv =>
          ⟨(hW v hv).1, le_trans hlo_le (hW v hv).2.1, le_trans (hW v hv).2.2.1 hhi_ge, (hW v hv).2.2.2⟩))
      · exact Or.inr (Or.inr (Or.inr fun v hv =>
          ⟨(hS v hv).1, le_trans hlo_le (hS v hv).2.1, le_trans (hS v hv).2.2.1 hhi_ge, (hS v hv).2.2.2⟩))
    · obtain ⟨t, ht, hsub⟩ := hSub_Tmatch' d hd_m
      refine hAff_match d (fun v hv => ?_) (fun p hp => ?_)
      · have hvc : v ∈ annSurfCarrier T_match := ⟨t, ht, hsub hv⟩
        rw [hCarr_Tmatch] at hvc
        exact hvc
      · rcases hPlanes_Tmatch t ht p hp with hle | hge
        · exact Or.inl fun v hv => hle v (hsub hv)
        · exact Or.inr fun v hv => hge v (hsub hv)

  obtain ⟨hOri_Kside, hCarr_Kside_raw, _, hChi_Kside_raw⟩ :=
    hMapSurf T_model f hOri_Tmodel (hCarr_Tmodel.symm ▸ hInj_f) hAff_Tmodel

  have hCarr_Kside : annSurfCarrier K_side = f '' planarFrame 0 r_lo r_hi := by
    change annSurfCarrier (T_model.map mapT) = _
    rw [hCarr_Kside_raw, hCarr_Tmodel]

  have hG1 : K_side ≠ [] := by
    cases hTr : T_ramp with
    | nil => exact absurd hTr hTramp_ne
    | cons d ds => simp [K_side, T_model, hTr]

  have hG3 : IsPreconnected (annSurfCarrier K_side) := by
    rw [hCarr_Kside]
    exact hPreconn_frame.image f
      (hCont_β.comp hCont_Υ.continuousOn (fun v hv => (hShell_Υ v hv).2.1))

  have hG4 : annNegTwoChi K_side = 0 := by
    change annNegTwoChi (T_model.map mapT) = 0
    rw [hChi_Kside_raw, hChi_Tmodel]

  have hG5 : annSurfCarrier K_side ⊆
      {y : R3 | y ∈ annSubShell V_out O_sub Φ_col ∧
        r_lo ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r_hi} := by
    rw [hCarr_Kside]
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨_, _, _, hsub, hlo, hhi⟩ := hProps_f v hv
    exact ⟨hsub, hlo, hhi⟩

  have hSeamBdry_in_Frame : planarFrameBdry 0 r_seam ⊆ planarFrame 0 r_lo r_hi := by
    rintro v ⟨hrv, hv1⟩
    unfold planarFrame
    refine ⟨?_, ?_, hv1⟩
    · rw [hrv]; dsimp [r_seam]; cases flatAtLo <;> simp <;> linarith
    · rw [hrv]; dsimp [r_seam]; cases flatAtLo <;> simp <;> linarith

  have hΥ_on_seam : ∀ v ∈ planarFrameBdry 0 r_seam,
      Υ v = BraidClosure.mkR3 (v 0) c_s (v 2) := by
    intro v hv
    refine hZoneSeam_Υ v (hSeamBdry_in_Frame hv) ?_
    rw [hv.1]; dsimp [r_seam]; cases flatAtLo <;> simp <;> linarith

  have hF_etgt0 : ∀ e ∈ E_tgt,
      f (ι₀_aff (Φ_col e.1)) = e.1 ∧ f (ι₀_aff (Φ_col e.2)) = e.2 := by
    intro e he
    have hu1_b := (hEtgt_props e he).2.1
    have hu2_b := (hEtgt_props e he).2.2.1
    have hv1_b : ι₀_aff (Φ_col e.1) ∈ planarFrameBdry 0 r_seam := by
      rw [hι0_apply]; exact ⟨by simp only [hMk0, hMk2]; exact hu1_b.1, hMk1 _ _ _⟩
    have hv2_b : ι₀_aff (Φ_col e.2) ∈ planarFrameBdry 0 r_seam := by
      rw [hι0_apply]; exact ⟨by simp only [hMk0, hMk2]; exact hu2_b.1, hMk1 _ _ _⟩
    have hΥ1 : Υ (ι₀_aff (Φ_col e.1)) = Φ_col e.1 := by
      rw [hΥ_on_seam _ hv1_b, hι0_apply]
      exact hExtR3 _ _ (by simp [hMk0]) (by simp [hMk1, hu1_b.2]) (by simp [hMk2])
    have hΥ2 : Υ (ι₀_aff (Φ_col e.2)) = Φ_col e.2 := by
      rw [hΥ_on_seam _ hv2_b, hι0_apply]
      exact hExtR3 _ _ (by simp [hMk0]) (by simp [hMk1, hu2_b.2]) (by simp [hMk2])
    dsimp [f]
    rw [hΥ1, hΥ2]
    exact hEnd_β e he

  have hG6 : {y : R3 | y ∈ annSurfCarrier K_side ∧ plTorusDist (Φ_col y) = r_seam} =
      (⋃ e ∈ E_tgt, segment ℝ e.1 e.2) := by
    have hLHS : {y : R3 | y ∈ annSurfCarrier K_side ∧ plTorusDist (Φ_col y) = r_seam} =
        f '' planarFrameBdry 0 r_seam := by
      rw [hCarr_Kside]
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, hr_y⟩
        rw [(hProps_f v hv).2.2.1] at hr_y
        exact ⟨v, ⟨hr_y, hv.2.2⟩, rfl⟩
      · rintro ⟨v, hv_b, rfl⟩
        have hv_f := hSeamBdry_in_Frame hv_b
        exact ⟨⟨v, hv_f, rfl⟩, (hProps_f v hv_f).2.2.1.trans hv_b.1⟩
    have hImg_Υ_seam : Υ '' planarFrameBdry 0 r_seam = planarFrameBdry c_s r_seam := by
      ext u
      simp only [Set.mem_image]
      constructor
      · rintro ⟨v, hv_b, rfl⟩
        rw [hΥ_on_seam v hv_b]
        exact ⟨by simp only [hMk0, hMk2]; exact hv_b.1, hMk1 _ _ _⟩
      · intro hu_b
        have hv_b : ι₀_aff u ∈ planarFrameBdry 0 r_seam := by
          rw [hι0_apply]; exact ⟨by simp only [hMk0, hMk2]; exact hu_b.1, hMk1 _ _ _⟩
        refine ⟨ι₀_aff u, hv_b, ?_⟩
        rw [hΥ_on_seam _ hv_b, hι0_apply]
        exact hExtR3 _ _ (by simp [hMk0]) (by simp [hMk1, hu_b.2]) (by simp [hMk2])
    rw [hLHS, show f '' planarFrameBdry 0 r_seam = β '' (Υ '' planarFrameBdry 0 r_seam) from
      (Set.image_image β Υ _).symm, hImg_Υ_seam, hCov_Etgt, Set.image_iUnion₂]
    refine Set.iUnion₂_congr fun e he => (hEtgt_props e he).2.2.2.1

  have hVerts_Kside_iff : ∀ y : R3,
      y ∈ annSurfVerts K_side ↔ ∃ v ∈ annSurfVerts T_model, f v = y := by
    intro y
    unfold annSurfVerts
    simp only [K_side, mapT, List.mem_dedup, List.flatMap_map, List.mem_flatMap,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨d, hd, rfl | rfl | rfl⟩
      · exact ⟨d.1, ⟨d, hd, Or.inl rfl⟩, rfl⟩
      · exact ⟨d.2.1, ⟨d, hd, Or.inr (Or.inl rfl)⟩, rfl⟩
      · exact ⟨d.2.2, ⟨d, hd, Or.inr (Or.inr rfl)⟩, rfl⟩
    · rintro ⟨v, ⟨d, hd, rfl | rfl | rfl⟩, rfl⟩
      · exact ⟨d, hd, Or.inl rfl⟩
      · exact ⟨d, hd, Or.inr (Or.inl rfl)⟩
      · exact ⟨d, hd, Or.inr (Or.inr rfl)⟩

  have hTramp_not_seam : ∀ v ∈ planarFrame 0 r_ramp_lo r_ramp_hi, r2D v ≠ r_seam := by
    intro v hv hEq
    unfold planarFrame at hv
    dsimp [r_ramp_lo, r_ramp_hi, r_seam, r2D] at hv hEq
    cases flatAtLo <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv hEq <;>
      linarith [hr_buf_bounds.1, hr_buf_bounds.2]

  have hG7 : ∀ y ∈ annSurfVerts K_side,
      plTorusDist (Φ_col y) = r_seam ↔ ∃ e ∈ E_tgt, y = e.1 ∨ y = e.2 := by
    intro y hy
    rcases (hVerts_Kside_iff y).mp hy with ⟨v, hv_m, rfl⟩
    have hv_f : v ∈ planarFrame 0 r_lo r_hi := by
      rw [← hCarr_Tmodel]; exact hVert_in_Carr T_model v hv_m
    rw [(hProps_f v hv_f).2.2.1]
    constructor
    · intro hrv
      have hv_split : v ∈ annSurfVerts T_ramp ∨ v ∈ annSurfVerts T_match' := by
        change v ∈ annSurfVerts (T_ramp ++ T_match') at hv_m
        unfold annSurfVerts at hv_m ⊢
        simp only [List.mem_dedup, List.flatMap_append, List.mem_append] at hv_m ⊢
        exact hv_m
      rcases hv_split with hv_r | hv_tm'
      · exfalso
        have hvc := hVert_in_Carr T_ramp v hv_r
        rw [hCarr_Tramp] at hvc
        exact hTramp_not_seam v hvc hrv
      · have hv_vt : v ∈ V_tgt_0 := (hVerts_Tmatch'_seam v).mp ⟨hv_tm', hrv⟩
        rcases (hMem_Vtgt0 v).mp hv_vt with ⟨d, hd_et0, rfl | rfl⟩
        · rcases List.mem_map.mp hd_et0 with ⟨e, he, rfl⟩
          exact ⟨e, he, Or.inl (hF_etgt0 e he).1⟩
        · rcases List.mem_map.mp hd_et0 with ⟨e, he, rfl⟩
          exact ⟨e, he, Or.inr (hF_etgt0 e he).2⟩
    · rintro ⟨e, he, hEq | hEq⟩
      · have hv1_b : ι₀_aff (Φ_col e.1) ∈ planarFrameBdry 0 r_seam := by
          rw [hι0_apply]; exact ⟨by simp only [hMk0, hMk2]; exact (hEtgt_props e he).2.1.1, hMk1 _ _ _⟩
        have hv_eq : v = ι₀_aff (Φ_col e.1) :=
          hInj_f hv_f (hSeamBdry_in_Frame hv1_b) (hEq.trans (hF_etgt0 e he).1.symm)
        rw [hv_eq]; exact hv1_b.1
      · have hv2_b : ι₀_aff (Φ_col e.2) ∈ planarFrameBdry 0 r_seam := by
          rw [hι0_apply]; exact ⟨by simp only [hMk0, hMk2]; exact (hEtgt_props e he).2.2.1.1, hMk1 _ _ _⟩
        have hv_eq : v = ι₀_aff (Φ_col e.2) :=
          hInj_f hv_f (hSeamBdry_in_Frame hv2_b) (hEq.trans (hF_etgt0 e he).2.symm)
        rw [hv_eq]; exact hv2_b.1

  have hTriSet_map : ∀ d ∈ T_model, ∀ A_d : R3 →ᵃ[ℝ] R3,
      Set.EqOn f A_d (annTriSet d) →
      annTriSet (mapT d) = A_d '' annTriSet d ∧ annTriSet (mapT d) = f '' annTriSet d := by
    intro d _ A_d hEq
    have h1 : f d.1 = A_d d.1 := hEq (subset_convexHull ℝ _ (by simp))
    have h2 : f d.2.1 = A_d d.2.1 := hEq (subset_convexHull ℝ _ (by simp))
    have h3 : f d.2.2 = A_d d.2.2 := hEq (subset_convexHull ℝ _ (by simp))
    have himg_verts : (⇑A_d) '' ({d.1, d.2.1, d.2.2} : Set R3) = {f d.1, f d.2.1, f d.2.2} := by
      rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, h1, h2, h3]
    have hA_eq : annTriSet (mapT d) = A_d '' annTriSet d := by
      unfold annTriSet
      dsimp [mapT]
      rw [AffineMap.image_convexHull, himg_verts]
    exact ⟨hA_eq, hA_eq.trans (hEq.image_eq.symm)⟩

  have hG8 : ∀ t ∈ K_side,
      annTriSet t ∩ {y : R3 | plTorusDist (Φ_col y) = r_seam} =
        convexHull ℝ ({v : R3 | v ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧ plTorusDist (Φ_col v) = r_seam}) ∧
      (({v : R3 | v ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧ plTorusDist (Φ_col v) = r_seam}).Nonempty →
        ∃ e ∈ E_tgt,
          {v : R3 | v ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧ plTorusDist (Φ_col v) = r_seam} ⊆ {e.1, e.2}) := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨d, hd, rfl⟩
    obtain ⟨A_d, hEq_d⟩ := hAff_Tmodel d hd
    obtain ⟨hTri_A, hTri_f⟩ := hTriSet_map d hd A_d hEq_d
    have hd_sub_frame : annTriSet d ⊆ planarFrame 0 r_lo r_hi := by
      intro u hu; rw [← hCarr_Tmodel]; exact ⟨d, hd, hu⟩
    rcases List.mem_append.mp hd with hd_r | hd_m
    · have hEmpty1 : annTriSet (mapT d) ∩ {y : R3 | plTorusDist (Φ_col y) = r_seam} = ∅ := by
        rw [hTri_f]
        ext y; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨u, hu, rfl⟩, hr_y⟩
        rw [(hProps_f u (hd_sub_frame hu)).2.2.1] at hr_y
        have huc : u ∈ planarFrame 0 r_ramp_lo r_ramp_hi := by rw [← hCarr_Tramp]; exact ⟨d, hd_r, hu⟩
        exact hTramp_not_seam u huc hr_y
      have hEmpty2 : {v : R3 | v ∈ ({(mapT d).1, (mapT d).2.1, (mapT d).2.2} : Set R3) ∧
          plTorusDist (Φ_col v) = r_seam} = ∅ := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hy_v, hr_y⟩
        have hy_in : y ∈ annTriSet (mapT d) ∩ {z : R3 | plTorusDist (Φ_col z) = r_seam} :=
          ⟨subset_convexHull ℝ _ hy_v, hr_y⟩
        rw [hEmpty1] at hy_in; exact hy_in
      rw [hEmpty1, hEmpty2, convexHull_empty]
      exact ⟨rfl, fun hne => absurd hne Set.not_nonempty_empty⟩
    · let S_d : Set R3 := {u : R3 | u ∈ ({d.1, d.2.1, d.2.2} : Set R3) ∧ r2D u = r_seam}
      let S_t : Set R3 := {v : R3 | v ∈ ({(mapT d).1, (mapT d).2.1, (mapT d).2.2} : Set R3) ∧
        plTorusDist (Φ_col v) = r_seam}
      have hSd_sub : S_d ⊆ annTriSet d := fun u hu => subset_convexHull ℝ _ hu.1
      have hf_Sd : f '' S_d = S_t := by
        ext v
        simp only [S_d, S_t, mapT, Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨u, ⟨hu_v, hru⟩, rfl⟩
          have hu_f : u ∈ planarFrame 0 r_lo r_hi := hd_sub_frame (subset_convexHull ℝ _ hu_v)
          refine ⟨?_, (hProps_f u hu_f).2.2.1.trans hru⟩
          rcases hu_v with rfl | rfl | rfl <;> tauto
        · rintro ⟨rfl | rfl | rfl, hrv⟩
          · have hf1 : d.1 ∈ planarFrame 0 r_lo r_hi :=
              hd_sub_frame (subset_convexHull ℝ ({d.1, d.2.1, d.2.2} : Set R3) (by simp))
            exact ⟨d.1, ⟨Or.inl rfl, (hProps_f d.1 hf1).2.2.1.symm.trans hrv⟩, rfl⟩
          · have hf2 : d.2.1 ∈ planarFrame 0 r_lo r_hi :=
              hd_sub_frame (subset_convexHull ℝ ({d.1, d.2.1, d.2.2} : Set R3) (by simp))
            exact ⟨d.2.1, ⟨Or.inr (Or.inl rfl), (hProps_f d.2.1 hf2).2.2.1.symm.trans hrv⟩, rfl⟩
          · have hf3 : d.2.2 ∈ planarFrame 0 r_lo r_hi :=
              hd_sub_frame (subset_convexHull ℝ ({d.1, d.2.1, d.2.2} : Set R3) (by simp))
            exact ⟨d.2.2, ⟨Or.inr (Or.inr rfl), (hProps_f d.2.2 hf3).2.2.1.symm.trans hrv⟩, rfl⟩
      have hAd_Sd : (⇑A_d) '' S_d = S_t := (hEq_d.mono hSd_sub).image_eq.symm.trans hf_Sd
      have hInter_eq : annTriSet (mapT d) ∩ {y : R3 | plTorusDist (Φ_col y) = r_seam} =
          (⇑A_d) '' (annTriSet d ∩ {u : R3 | r2D u = r_seam}) := by
        have hEq_sub : Set.EqOn f A_d (annTriSet d ∩ {u : R3 | r2D u = r_seam}) :=
          hEq_d.mono Set.inter_subset_left
        rw [← hEq_sub.image_eq, hTri_f]
        ext y
        simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨u, hu, rfl⟩, hry⟩
          exact ⟨u, ⟨hu, (hProps_f u (hd_sub_frame hu)).2.2.1.symm.trans hry⟩, rfl⟩
        · rintro ⟨u, ⟨hu, hru⟩, rfl⟩
          exact ⟨⟨u, hu, rfl⟩, (hProps_f u (hd_sub_frame hu)).2.2.1.trans hru⟩
      have hFace_d : annTriSet d ∩ {u : R3 | r2D u = r_seam} = convexHull ℝ S_d :=
        hQuad_face_hull (le_of_lt hr_match_pos)
          (by dsimp [r_match_lo, r_match_hi, r_seam]; cases flatAtLo <;> simp)
          (hQuad_Tmatch' d hd_m)
      refine ⟨by rw [hInter_eq, hFace_d, AffineMap.image_convexHull, hAd_Sd], fun hSt_ne => ?_⟩
      have hSd_ne : S_d.Nonempty := by
        rcases hSt_ne with ⟨y, hy⟩
        have hy' : y ∈ f '' S_d := hf_Sd.symm ▸ hy
        rcases hy' with ⟨u, hu, _⟩
        exact ⟨u, hu⟩
      have hex_d0 : ∃ d₀ ∈ E_tgt_0, S_d ⊆ {d₀.1, d₀.2} := by
        have hNotAll3 : ¬ (r2D d.1 = r_seam ∧ r2D d.2.1 = r_seam ∧ r2D d.2.2 = r_seam) :=
          hQuad_not_all3 (r_end := r_seam) (le_of_lt hr_match_pos)
            (hOri_Tmatch'.2.2.1 d hd_m) (hQuad_Tmatch' d hd_m)
        have hEdge_in_Etgt0 : ∀ p q : R3, (p, q) ∈ annDirEdges T_match' →
            r2D p = r_seam → r2D q = r_seam → (q, p) ∈ E_tgt_0 := by
          intro p q hpq hp_r hq_r
          have hbd := hQuad_dirEdge_bdry hr_match_pos hr_match_lt hOri_Tmatch' hDet_Tmatch'
            hQuad_Tmatch' (p, q) hpq
          have hpq_bdry : (p, q) ∈ annBdryEdges T_match' := by
            dsimp [r_match_lo, r_match_hi, r_seam] at hbd hp_r hq_r
            cases flatAtLo
            · simp only [Bool.false_eq_true, ↓reduceIte] at hbd hp_r hq_r
              exact (hbd.2 ⟨hp_r, hq_r⟩).2
            · simp only [↓reduceIte] at hbd hp_r hq_r
              exact (hbd.1 ⟨hp_r, hq_r⟩).2
          have hpq_ms : (p, q) ∈ E_match_seam := by simp [E_match_seam, hpq_bdry, hp_r]
          rcases List.mem_map.mp (hPerm_seam.subset hpq_ms) with ⟨d₀, hd₀, hd₀_eq⟩
          have : d₀ = (q, p) := by
            rcases d₀ with ⟨a, b⟩; dsimp [Prod.swap] at hd₀_eq
            exact Prod.ext (Prod.mk.inj hd₀_eq).2 (Prod.mk.inj hd₀_eq).1
          rwa [← this]
        have hSingle_in_Etgt0 : ∀ v₀ : R3, v₀ ∈ ({d.1, d.2.1, d.2.2} : Set R3) →
            r2D v₀ = r_seam → ∃ d₀ ∈ E_tgt_0, v₀ = d₀.1 ∨ v₀ = d₀.2 := by
          intro v₀ hv₀ hrv0
          have hv₀_verts : v₀ ∈ annSurfVerts T_match' := by
            unfold annSurfVerts; simp only [List.mem_dedup, List.mem_flatMap]
            refine ⟨d, hd_m, ?_⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv₀
            rcases hv₀ with rfl | rfl | rfl <;> simp
          exact (hMem_Vtgt0 v₀).mp ((hVerts_Tmatch'_seam v₀).mp ⟨hv₀_verts, hrv0⟩)
        by_cases h1 : r2D d.1 = r_seam <;> by_cases h2 : r2D d.2.1 = r_seam <;>
            by_cases h3 : r2D d.2.2 = r_seam
        · exact absurd ⟨h1, h2, h3⟩ hNotAll3
        · refine ⟨(d.2.1, d.1), hEdge_in_Etgt0 d.1 d.2.1
            (List.mem_flatMap.mpr ⟨d, hd_m, by simp⟩) h1 h2, ?_⟩
          rintro u ⟨hu_t, hu_r⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu_t ⊢
          rcases hu_t with rfl | rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl
          · exact absurd hu_r h3
        · refine ⟨(d.1, d.2.2), hEdge_in_Etgt0 d.2.2 d.1
            (List.mem_flatMap.mpr ⟨d, hd_m, by simp⟩) h3 h1, ?_⟩
          rintro u ⟨hu_t, hu_r⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu_t ⊢
          rcases hu_t with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hu_r h2
          · exact Or.inr rfl
        · obtain ⟨d₀, hd₀, hv0⟩ := hSingle_in_Etgt0 d.1 (by simp) h1
          refine ⟨d₀, hd₀, ?_⟩
          rintro u ⟨hu_t, hu_r⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu_t ⊢
          rcases hu_t with rfl | rfl | rfl
          · exact hv0
          · exact absurd hu_r h2
          · exact absurd hu_r h3
        · refine ⟨(d.2.2, d.2.1), hEdge_in_Etgt0 d.2.1 d.2.2
            (List.mem_flatMap.mpr ⟨d, hd_m, by simp⟩) h2 h3, ?_⟩
          rintro u ⟨hu_t, hu_r⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu_t ⊢
          rcases hu_t with rfl | rfl | rfl
          · exact absurd hu_r h1
          · exact Or.inr rfl
          · exact Or.inl rfl
        · obtain ⟨d₀, hd₀, hv0⟩ := hSingle_in_Etgt0 d.2.1 (by simp) h2
          refine ⟨d₀, hd₀, ?_⟩
          rintro u ⟨hu_t, hu_r⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu_t ⊢
          rcases hu_t with rfl | rfl | rfl
          · exact absurd hu_r h1
          · exact hv0
          · exact absurd hu_r h3
        · obtain ⟨d₀, hd₀, hv0⟩ := hSingle_in_Etgt0 d.2.2 (by simp) h3
          refine ⟨d₀, hd₀, ?_⟩
          rintro u ⟨hu_t, hu_r⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu_t ⊢
          rcases hu_t with rfl | rfl | rfl
          · exact absurd hu_r h1
          · exact absurd hu_r h2
          · exact hv0
        · rcases hSd_ne with ⟨u, hu_t, hu_r⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu_t
          rcases hu_t with rfl | rfl | rfl
          · exact absurd hu_r h1
          · exact absurd hu_r h2
          · exact absurd hu_r h3
      obtain ⟨d₀, hd₀_mem, hSd_sub_d0⟩ := hex_d0
      rcases List.mem_map.mp hd₀_mem with ⟨e, he, rfl⟩
      refine ⟨e, he, ?_⟩
      change S_t ⊆ {e.1, e.2}
      rw [← hf_Sd]
      rintro _ ⟨u, hu_Sd, rfl⟩
      rcases hSd_sub_d0 hu_Sd with rfl | rfl
      · exact Or.inl (hF_etgt0 e he).1
      · exact Or.inr (hF_etgt0 e he).2

  have hG9 : ∀ t ∈ K_side,
      (∃ y ∈ annTriSet t, plTorusDist (Φ_col y) = r_seam) →
      ∀ y ∈ annTriSet t,
        if flatAtLo then r_z1 < plTorusDist (Φ_col y) else plTorusDist (Φ_col y) < r_z2 := by
    rintro t ht ⟨y₀, hy₀_t, hy₀_r⟩ y hy_t
    rcases List.mem_map.mp ht with ⟨d, hd, rfl⟩
    obtain ⟨A_d, hEq_d⟩ := hAff_Tmodel d hd
    obtain ⟨_, hTri_f⟩ := hTriSet_map d hd A_d hEq_d
    have hd_sub_frame : annTriSet d ⊆ planarFrame 0 r_lo r_hi := by
      intro u hu; rw [← hCarr_Tmodel]; exact ⟨d, hd, hu⟩
    rw [hTri_f] at hy₀_t hy_t
    rcases hy₀_t with ⟨u₀, hu₀_d, rfl⟩
    rcases hy_t with ⟨u, hu_d, rfl⟩
    rw [(hProps_f u₀ (hd_sub_frame hu₀_d)).2.2.1] at hy₀_r
    rw [(hProps_f u (hd_sub_frame hu_d)).2.2.1]
    rcases List.mem_append.mp hd with hd_r | hd_m
    · exfalso
      have huc : u₀ ∈ planarFrame 0 r_ramp_lo r_ramp_hi := by
        rw [← hCarr_Tramp]; exact ⟨d, hd_r, hu₀_d⟩
      exact hTramp_not_seam u₀ huc hy₀_r
    · have huc : u ∈ planarFrame 0 r_match_lo r_match_hi := by
        rw [← hCarr_Tmatch, ← hCarr_Tmatch']; exact ⟨d, hd_m, hu_d⟩
      unfold planarFrame at huc
      dsimp [r_match_lo, r_match_hi, r2D] at huc ⊢
      cases flatAtLo
      · simp only [Bool.false_eq_true, ↓reduceIte, r_buf] at huc ⊢
        linarith [huc.2.1]
      · simp only [↓reduceIte, r_buf] at huc ⊢
        linarith [huc.1]

  have hDirEdges_Kside : annDirEdges K_side = (annDirEdges T_model).map mapE := by
    unfold annDirEdges
    simp [K_side, mapT, mapE, List.flatMap_map, List.map_flatMap]

  have hBdryEdges_Kside : annBdryEdges K_side = (annBdryEdges T_model).map mapE := by
    unfold annBdryEdges
    rw [hDirEdges_Kside, List.filter_map]
    refine congr_arg (List.map mapE) (List.filter_congr fun e he => ?_)
    dsimp [Function.comp, mapE]
    obtain ⟨he1_v, he2_v⟩ := hDirEdge_verts_mem T_model e he
    have he1_f : e.1 ∈ planarFrame 0 r_lo r_hi := by
      rw [← hCarr_Tmodel]; exact hVert_in_Carr T_model e.1 he1_v
    have he2_f : e.2 ∈ planarFrame 0 r_lo r_hi := by
      rw [← hCarr_Tmodel]; exact hVert_in_Carr T_model e.2 he2_v
    have hMem_iff : (f e.2, f e.1) ∈ (annDirEdges T_model).map mapE ↔
        (e.2, e.1) ∈ annDirEdges T_model := by
      rw [List.mem_map]
      constructor
      · rintro ⟨d, hd, hd_eq⟩
        obtain ⟨hd1_v, hd2_v⟩ := hDirEdge_verts_mem T_model d hd
        have hd1_f : d.1 ∈ planarFrame 0 r_lo r_hi := by
          rw [← hCarr_Tmodel]; exact hVert_in_Carr T_model d.1 hd1_v
        have hd2_f : d.2 ∈ planarFrame 0 r_lo r_hi := by
          rw [← hCarr_Tmodel]; exact hVert_in_Carr T_model d.2 hd2_v
        have h1 : d.1 = e.2 := hInj_f hd1_f he2_f (Prod.mk.inj hd_eq).1
        have h2 : d.2 = e.1 := hInj_f hd2_f he1_f (Prod.mk.inj hd_eq).2
        have hd_pair : d = (e.2, e.1) := Prod.ext h1 h2
        rwa [hd_pair] at hd
      · intro hrev
        exact ⟨(e.2, e.1), hrev, rfl⟩
    exact decide_eq_decide.mpr (not_iff_not.mpr hMem_iff)

  have hG10 : (annBdryEdges K_side).Perm (E_tgt.map Prod.swap ++ E_free) := by
    rw [hBdryEdges_Kside]
    have h1 := hPerm_Tmodel_bdry.map mapE
    rw [List.map_append] at h1
    have h2 : (E_match_seam.map mapE).Perm (E_tgt.map Prod.swap) := by
      have hp := hPerm_seam.map mapE
      have hEq_map : (E_tgt_0.map Prod.swap).map mapE = E_tgt.map Prod.swap := by
        simp only [E_tgt_0, List.map_map]
        refine List.map_congr_left fun e he => ?_
        dsimp [Function.comp, Prod.swap, mapE]
        exact Prod.ext (hF_etgt0 e he).2 (hF_etgt0 e he).1
      rwa [hEq_map] at hp
    exact h1.trans (h2.append List.Perm.rfl)

  have hG11 : ∀ e ∈ E_free, plTorusDist (Φ_col e.1) = r_free ∧ plTorusDist (Φ_col e.2) = r_free := by
    intro e he
    rcases List.mem_map.mp he with ⟨d, hd_fr, rfl⟩
    simp only [E_free_0, List.mem_filter, decide_eq_true_eq] at hd_fr
    have hd_dir := ((hMem_bdryEdges T_ramp d).mp hd_fr.1).1
    obtain ⟨hd1_v, hd2_v⟩ := hDirEdge_verts_mem T_ramp d hd_dir
    have hd1_f : d.1 ∈ planarFrame 0 r_lo r_hi := by
      rw [← hCarr_Tmodel]; change d.1 ∈ annSurfCarrier (T_ramp ++ T_match')
      rw [hCarr_Tmodel_raw]; exact Or.inl (hVert_in_Carr T_ramp d.1 hd1_v)
    have hd2_f : d.2 ∈ planarFrame 0 r_lo r_hi := by
      rw [← hCarr_Tmodel]; change d.2 ∈ annSurfCarrier (T_ramp ++ T_match')
      rw [hCarr_Tmodel_raw]; exact Or.inl (hVert_in_Carr T_ramp d.2 hd2_v)
    rcases hTramp_bdry_ends d hd_fr.1 with ⟨hr_bf, _, _, _⟩ | ⟨hr1, hr2, _⟩
    · exact absurd (hr_bf.symm.trans hd_fr.2) hr_buf_ne_free
    · dsimp [mapE]
      exact ⟨(hProps_f d.1 hd1_f).2.2.1.trans hr1, (hProps_f d.2 hd2_f).2.2.1.trans hr2⟩

  have hG12 : (⋃ e ∈ E_free, segment ℝ e.1 e.2) =
      β '' {u : R3 | u ∈ plTorusBdry r_free ∧ 0 ≤ u 0 ∧ u 1 = c} := by
    have hSeg_map : ∀ d ∈ E_free_0, segment ℝ (f d.1) (f d.2) = f '' segment ℝ d.1 d.2 := by
      intro d hd_fr
      simp only [E_free_0, List.mem_filter] at hd_fr
      have hd_dir := ((hMem_bdryEdges T_ramp d).mp hd_fr.1).1
      obtain ⟨t, ht, _, _, hseg_t⟩ := hDirEdge_verts T_ramp d hd_dir
      obtain ⟨A_t, hEq_t⟩ := hAff_Tmodel t (List.mem_append_left _ ht)
      have h1 : f d.1 = A_t d.1 := hEq_t (hseg_t (left_mem_segment ℝ d.1 d.2))
      have h2 : f d.2 = A_t d.2 := hEq_t (hseg_t (right_mem_segment ℝ d.1 d.2))
      rw [h1, h2, ← image_segment ℝ A_t d.1 d.2]
      exact (hEq_t.mono hseg_t).image_eq.symm
    have hLHS : (⋃ e ∈ E_free, segment ℝ e.1 e.2) = f '' (⋃ d ∈ E_free_0, segment ℝ d.1 d.2) := by
      rw [Set.image_iUnion₂]
      simp only [E_free, List.mem_map, Set.iUnion_exists, Set.biUnion_and', Set.iUnion_iUnion_eq_right]
      exact Set.iUnion₂_congr fun d hd => hSeg_map d hd
    rw [hLHS, ← hCov_Efree0, show f '' planarFrameBdry 0 r_free = β '' (Υ '' planarFrameBdry 0 r_free) from
      (Set.image_image β Υ _).symm, hImgBdry_Υ]

  have hG13 : ∀ y ∈ annSurfVerts K_side,
      plTorusDist (Φ_col y) = r_seam → 2 ≤ (annLinkArrows K_side y).length := by
    intro y hy hr_y
    rcases (hVerts_Kside_iff y).mp hy with ⟨v, hv_m, rfl⟩
    have hv_f : v ∈ planarFrame 0 r_lo r_hi := by
      rw [← hCarr_Tmodel]; exact hVert_in_Carr T_model v hv_m
    have hrv : r2D v = r_seam := (hProps_f v hv_f).2.2.1.symm.trans hr_y
    have hv_tm' : v ∈ annSurfVerts T_match' := by
      have hv_split : v ∈ annSurfVerts T_ramp ∨ v ∈ annSurfVerts T_match' := by
        change v ∈ annSurfVerts (T_ramp ++ T_match') at hv_m
        unfold annSurfVerts at hv_m ⊢
        simp only [List.mem_dedup, List.flatMap_append, List.mem_append] at hv_m ⊢
        exact hv_m
      rcases hv_split with hv_r | hv_tm'
      · exfalso
        have hvc := hVert_in_Carr T_ramp v hv_r
        rw [hCarr_Tramp] at hvc
        exact hTramp_not_seam v hvc hrv
      · exact hv_tm'
    have hArrows_map : annLinkArrows K_side (f v) = (annLinkArrows T_model v).map mapE := by
      unfold annLinkArrows
      rw [show K_side = T_model.map mapT from rfl, List.filterMap_map, List.map_filterMap]
      refine List.filterMap_congr fun d hd => ?_
      have hd1_f : d.1 ∈ planarFrame 0 r_lo r_hi := by
        rw [← hCarr_Tmodel]; exact ⟨d, hd, subset_convexHull ℝ _ (by simp)⟩
      have hd2_f : d.2.1 ∈ planarFrame 0 r_lo r_hi := by
        rw [← hCarr_Tmodel]; exact ⟨d, hd, subset_convexHull ℝ _ (by simp)⟩
      have hd3_f : d.2.2 ∈ planarFrame 0 r_lo r_hi := by
        rw [← hCarr_Tmodel]; exact ⟨d, hd, subset_convexHull ℝ _ (by simp)⟩
      have heq1 : (f v = f d.1) ↔ (v = d.1) := ⟨hInj_f hv_f hd1_f, congr_arg f⟩
      have heq2 : (f v = f d.2.1) ↔ (v = d.2.1) := ⟨hInj_f hv_f hd2_f, congr_arg f⟩
      have heq3 : (f v = f d.2.2) ↔ (v = d.2.2) := ⟨hInj_f hv_f hd3_f, congr_arg f⟩
      dsimp [Function.comp, mapT, mapE]
      have hd_eq : ∀ (P Q : Prop), (P ↔ Q) →
          @decide P (Classical.propDecidable _) = @decide Q (Classical.propDecidable _) := by
        intro P Q hPQ
        by_cases hQ : Q
        · rw [@decide_eq_true _ (Classical.propDecidable _) (hPQ.mpr hQ),
              @decide_eq_true _ (Classical.propDecidable _) hQ]
        · rw [@decide_eq_false _ (Classical.propDecidable _) (mt hPQ.mp hQ),
              @decide_eq_false _ (Classical.propDecidable _) hQ]
      rw [hd_eq _ _ heq1, hd_eq _ _ heq2, hd_eq _ _ heq3]
      cases @decide (v = d.1) (Classical.propDecidable _) <;>
        cases @decide (v = d.2.1) (Classical.propDecidable _) <;>
        cases @decide (v = d.2.2) (Classical.propDecidable _) <;> rfl
    have hLen_eq : (annLinkArrows K_side (f v)).length =
        (annLinkArrows T_ramp v).length + (annLinkArrows T_match' v).length := by
      rw [hArrows_map, List.length_map]
      change (annLinkArrows (T_ramp ++ T_match') v).length = _
      unfold annLinkArrows
      rw [List.filterMap_append, List.length_append]
    have h2 := hLink2_Tmatch' v hv_tm' r_seam (Or.inr rfl) hrv
    omega

  have hG14 : if flatAtLo then
        {y : R3 | y ∈ annSurfCarrier K_side ∧ plTorusDist (Φ_col y) ≤ r_z1} =
          β '' {u : R3 | u ∈ plTorusShell r_lo r_z1 ∧ 0 ≤ u 0 ∧ u 1 = c}
      else
        {y : R3 | y ∈ annSurfCarrier K_side ∧ r_z2 ≤ plTorusDist (Φ_col y)} =
          β '' {u : R3 | u ∈ plTorusShell r_z2 r_hi ∧ 0 ≤ u 0 ∧ u 1 = c} := by
    cases flatAtLo
    · simp only [Bool.false_eq_true, ↓reduceIte] at hImgZone_Υ ⊢
      rw [← hImgZone_Υ, Set.image_image, show (fun x => β (Υ x)) = f from rfl, hCarr_Kside]
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, hry⟩
        refine ⟨v, ⟨hv, ?_⟩, rfl⟩
        change r_z2 ≤ r2D v
        rwa [← (hProps_f v hv).2.2.1]
      · rintro ⟨v, ⟨hv, hrv⟩, rfl⟩
        refine ⟨⟨v, hv, rfl⟩, ?_⟩
        rw [(hProps_f v hv).2.2.1]
        exact hrv
    · simp only [↓reduceIte] at hImgZone_Υ ⊢
      rw [← hImgZone_Υ, Set.image_image, show (fun x => β (Υ x)) = f from rfl, hCarr_Kside]
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, hry⟩
        refine ⟨v, ⟨hv, ?_⟩, rfl⟩
        change r2D v ≤ r_z1
        rwa [← (hProps_f v hv).2.2.1]
      · rintro ⟨v, ⟨hv, hrv⟩, rfl⟩
        refine ⟨⟨v, hv, rfl⟩, ?_⟩
        rw [(hProps_f v hv).2.2.1]
        exact hrv

  have hG15 : ∀ t ∈ K_side,
      (if flatAtLo then ∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ r_z1
       else ∀ y ∈ annTriSet t, r_z2 ≤ plTorusDist (Φ_col y)) →
      0 < ((Φ_col t.2.1) 0 - (Φ_col t.1) 0) * ((Φ_col t.2.2) 2 - (Φ_col t.1) 2) -
          ((Φ_col t.2.1) 2 - (Φ_col t.1) 2) * ((Φ_col t.2.2) 0 - (Φ_col t.1) 0) := by
    intro t ht _
    rcases List.mem_map.mp ht with ⟨d, hd, rfl⟩
    have hd1_f : d.1 ∈ planarFrame 0 r_lo r_hi := by
      rw [← hCarr_Tmodel]; exact ⟨d, hd, subset_convexHull ℝ _ (by simp)⟩
    have hd2_f : d.2.1 ∈ planarFrame 0 r_lo r_hi := by
      rw [← hCarr_Tmodel]; exact ⟨d, hd, subset_convexHull ℝ _ (by simp)⟩
    have hd3_f : d.2.2 ∈ planarFrame 0 r_lo r_hi := by
      rw [← hCarr_Tmodel]; exact ⟨d, hd, subset_convexHull ℝ _ (by simp)⟩
    dsimp [mapT]
    rw [(hProps_f d.1 hd1_f).2.1, (hProps_f d.2.1 hd2_f).2.1, (hProps_f d.2.2 hd3_f).2.1,
        (hShell_Υ d.1 hd1_f).2.2.1, (hShell_Υ d.1 hd1_f).2.2.2.1,
        (hShell_Υ d.2.1 hd2_f).2.2.1, (hShell_Υ d.2.1 hd2_f).2.2.2.1,
        (hShell_Υ d.2.2 hd3_f).2.2.1, (hShell_Υ d.2.2 hd3_f).2.2.2.1]
    rcases List.mem_append.mp hd with hd_r | hd_m
    · exact hDet_Tramp d hd_r
    · exact hDet_Tmatch' d hd_m

  exact ⟨K_side, E_free, hG1, hOri_Kside, hG3, hG4, hG5, hG6, hG7, hG8, hG9,
    hG10, hG11, hG12, hG13, hG14, hG15⟩


theorem csus_dual_section_lift_and_collar_ramp_gluing : (∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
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
    (∀ (c r₁ r₂ : ℝ) (T_cap : List AnnTri3),
      0 < r₁ → r₁ < r₂ → IsOrientedTriSurf2 T_cap →
      annSurfCarrier T_cap = planarFrame c r₁ r₂ →
      annBdryCarrier T_cap = planarFrameBdry c r₁ ∪ planarFrameBdry c r₂ →
      annNegTwoChi T_cap = 0) →
    (∀ (S : List AnnTri3) (f : R3 → R3),
      IsOrientedTriSurf2 S →
      Set.InjOn f (annSurfCarrier S) →
      (∀ t ∈ S, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f A (annTriSet t)) →
      (let S' := S.map (fun t => (f t.1, f t.2.1, f t.2.2))
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = f '' annSurfCarrier S ∧
       annBdryCarrier S' = f '' annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S)) →
    (∀ c : ℝ, c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      Continuous (fun p : ℝ × R3 => sliceClamp p.1 c p.2) ∧
      ∀ r_tgt ∈ Set.Icc (1 / 4 : ℝ) (1 / 2),
        ∀ u ∈ plTorusShell (1 / 4) (1 / 2),
          0 ≤ u 0 → u 1 = c →
          0 ≤ (sliceClamp r_tgt c u) 0 ∧
          (sliceClamp r_tgt c u) 1 = c ∧
          sliceClamp r_tgt c u ∈ planarFrameBdry c r_tgt ∧
          plTorusDist (sliceClamp r_tgt c u) = r_tgt ∧
          (plTorusDist u = r_tgt → sliceClamp r_tgt c u = u)) →
    ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r₀ r₁ r₁' r₂' r₂ r₃ R_box η₀ sgn : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K : List AnnTri3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (K_fcore : List AnnTri3) (sideOfSimp : Finset (Fin K₀.n) → ℝ)
      (cells_core cells_MK : List PolyCell3) (O_B : Set R3) (S : List AnnTri3),
      IsCompact V_out →
      IsOpen O_sub →
      (σ_ori = 1 ∨ σ_ori = -1) →
      HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out →
      Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)) →
      Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub) →
      HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (5 / 16)) β_in →
      Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)) →
      Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub) →
      Disjoint (β_out '' plTorusShell (7 / 16) (1 / 2)) (β_in '' plTorusShell (1 / 4) (5 / 16)) →
      IsPiecewiseAffineMapOn (V_out \ O_sub) Φ_col →
      Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)) →
      (∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u) →
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v) →
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      39 / 128 < r₀ →
      r₀ < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < r₃ →
      r₃ < 57 / 128 →
      (sgn = 1 ∨ sgn = -1) →
      csus_IsDerivedCoreBase V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ K
        R_box η₀ cells_βin cells_βout K₀ V_S₀ K_fcore sideOfSimp →
      csus_IsBlendProps V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ η₀ K
        K₀ V_S₀ sideOfSimp cells_core cells_MK →
      csus_IsLevelSheetSpec V_out O_sub β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ η₀ sgn
        cells_βin cells_βout K K₀ V_S₀ sideOfSimp S →
      (let W_mid := annSubShell V_out O_sub Φ_col
       let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
       let F_core := {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
       let Ψ_K := csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀
       let Φ_bic := csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp
       let π₀ := csus_pi0Fn K₀ V_S₀
       let M_K := {y : R3 | y ∈ W_core ∧ 1 / 2 ≤ Ψ_K y}
       O_B ∩ (M_K \ interior M_K) =
         {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = sgn * (1 / 2) ∧
           r₁' < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₂'} →
       ∃ K_ext : List AnnTri3,
         IsOrientedTriSurf2 K_ext ∧
         annSurfCarrier K_ext ⊆
           {y : R3 | y ∈ W_mid ∧ (plTorusDist (Φ_col y) ≤ r₁ ∨ r₂ ≤ plTorusDist (Φ_col y))} ∧
         annSurfCarrier S ∩ annSurfCarrier K_ext = annBdryCarrier S ∧
         (∀ t ∈ K_ext, (annTriSet t ∩ annBdryCarrier S).Nonempty →
           ∀ y ∈ annTriSet t, r₀ < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₃) ∧
         (∀ C : Set R3, C.Nonempty → C ⊆ annSurfCarrier K_ext →
           IsClosed C → IsClosed (annSurfCarrier K_ext \ C) →
           (C ∩ annBdryCarrier (S ++ K_ext)).Nonempty) ∧
         IsCollarAlignedSurf W_mid β_out β_in Φ_col c (S ++ K_ext) ∧
         annNegTwoChi (S ++ K_ext) = annNegTwoChi K ∧
         (∀ α : ℝ → R3, ContinuousOn α (Set.Icc 0 1) → α 0 = α 1 →
           Set.MapsTo α (Set.Icc 0 1) (O_B ∩ (M_K \ interior M_K)) →
           (IsNullhomotopicLoopIn F_core (π₀ ∘ α) →
             IsNullhomotopicLoopIn (O_B ∩ (M_K \ interior M_K)) α) ∧
           (IsNullhomotopicLoopIn (annSurfCarrier S) α →
             IsNullhomotopicLoopIn (O_B ∩ (M_K \ interior M_K)) α))) :=
by
  classical
  intro hCut hFrameChi hMapSurf hSliceClamp
    V_out O_sub σ_ori β_out β_in Φ_col
    c δ_col r₀ r₁ r₁' r₂' r₂ r₃ R_box η₀ sgn cells_βin cells_βout
    K K₀ V_S₀ K_fcore sideOfSimp cells_core cells_MK O_B S
    hComp_V hOpen_Osub hσ_ori
    hOri_βout hInj_βout hMaps_βout
    hOri_βin hInj_βin hMaps_βin
    hDisj_β hPA_Φcol hMaps_Φcol hInv_βout hInv_βin
    hc_Ioo hδ_pos hδ_le
    hr₀_lo hr₀_r₁ hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_r₃ hr₃_hi
    hsgn hBase hBlend hSpec
  dsimp only
  intro hWin

  let W : Set R3 := V_out \ O_sub
  let W_mid : Set R3 := annSubShell V_out O_sub Φ_col
  let W_core : Set R3 := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core : Set R3 :=
    {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
  let Ψ_K : R3 → ℝ := csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀
  let Φ_bic : R3 → ℝ := csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp
  let π₀ : R3 → R3 := csus_pi0Fn K₀ V_S₀
  let M_K : Set R3 := {y : R3 | y ∈ W_core ∧ 1 / 2 ≤ Ψ_K y}
  let c_s : ℝ := c + sgn * η₀

  have hr₁_lo : 39 / 128 < r₁ := lt_trans hr₀_lo hr₀_r₁
  have hr₂_hi : r₂ < 57 / 128 := lt_trans hr₂_r₃ hr₃_hi
  have hr₁_r₂ : r₁ < r₂ := by linarith

  obtain ⟨_, _, hη₀_pos, hη₀_le, hc_s_fn,
      hPart_βin, hAff_βin, hPart_βout, hAff_βout,
      _, hOri_Kfcore, hCarr_Kfcore, _,
      _, _, _, _, _,
      _, _, _, _, hImg_K1,
      _, _, _, _, _, _, _, _, _, _, _,
      hColInv_Wcore, _, _⟩ := id hBase

  obtain ⟨_, _, hCont_Ψ, _, _, _, hCont_bic, _, hFlat_blend,
      _, _, _, _, hId_π₀, _⟩ := id hBlend

  obtain ⟨hOri_S, hCarr_S, _, hBdryCarr_S, hBdryR_S, hChi_S, hIntPt_S, _, _⟩ := id hSpec

  have hc_s : c_s ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) := hc_s_fn sgn hsgn

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)
  have hCont_rΦ : ContinuousOn (fun y : R3 => plTorusDist (Φ_col y)) W :=
    hCont_dist.comp_continuousOn hPA_Φcol.1

  have hClosed_W : IsClosed W := (hComp_V.diff hOpen_Osub).isClosed
  have hClosed_Wcore : IsClosed W_core := by
    have hEq : W_core = W ∩ (fun y : R3 => plTorusDist (Φ_col y)) ⁻¹' Set.Icc r₁ r₂ := rfl
    rw [hEq]
    exact hCont_rΦ.preimage_isClosed_of_isClosed hClosed_W isClosed_Icc

  
  have hFcore_ne0_Wcore : ∀ p ∈ F_core, p ≠ 0 → p ∈ W_core := by
    intro p hp hp0
    by_contra hp_not
    have hne : ¬ ∃ w ∈ (sdCombMan K₀).carrier, (sdCombMan K₀).geomMap w = p := by
      rintro ⟨w, hw, hw_eq⟩
      have hp_mem : p ∈ compCoreShell V_out O_sub Φ_col r₁ r₂ := by
        rw [← hImg_K1]
        exact ⟨w, hw, hw_eq⟩
      exact hp_not hp_mem
    have hw0 : csus_baryCoords K₀ p = 0 := by
      unfold csus_baryCoords
      simp [hne]
    have hf0 : csus_f2 K₀ V_S₀ p = 0 := by simp [csus_f2, hw0]
    have hπ0 : π₀ p = 0 := by
      change csus_pi0Fn K₀ V_S₀ p = 0
      simp [csus_pi0Fn, CombMan3.geomMap, hw0, hf0]
    exact hp0 ((hId_π₀ p hp).symm.trans hπ0)

  have hFcore_sub_Wcore : F_core ⊆ W_core := by
    intro p hp
    by_cases hp0 : p = 0
    · subst hp0
      have h0_K : (0 : R3) ∈ annSurfCarrier K_fcore := by rwa [hCarr_Kfcore]
      rcases h0_K with ⟨t, ht, h0_t⟩
      have hnc : ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := hOri_Kfcore.2.2.1 t ht
      have hex_v : ∃ v ∈ ({t.1, t.2.1, t.2.2} : Set R3), v ≠ 0 := by
        by_contra hall
        have hsub : ({t.1, t.2.1, t.2.2} : Set R3) ⊆ {(0 : R3)} :=
          fun v hv => by_contra fun hne => hall ⟨v, hv, hne⟩
        exact hnc ((collinear_singleton ℝ (0 : R3)).subset hsub)
      rcases hex_v with ⟨v, hv_mem, hv_ne⟩
      have hv_t : v ∈ annTriSet t := subset_convexHull ℝ _ hv_mem
      have hseg_sub : (fun α : ℝ => α • v) '' Set.Ioo (0 : ℝ) 1 ⊆ W_core := by
        rintro z ⟨α, ⟨hα0, hα1⟩, rfl⟩
        have hz_t : α • v ∈ annTriSet t := by
          change α • v ∈ convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)
          have hconv := convex_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) h0_t hv_t
            (by linarith : 0 ≤ 1 - α) (le_of_lt hα0) (by ring)
          simpa using hconv
        have hz_F : α • v ∈ F_core := by
          change α • v ∈ {y : R3 | y ∈ annSurfCarrier K ∧
            r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
          rw [← hCarr_Kfcore]
          exact ⟨t, ht, hz_t⟩
        exact hFcore_ne0_Wcore (α • v) hz_F (smul_ne_zero (ne_of_gt hα0) hv_ne)
      have h0_clos : (0 : R3) ∈ closure ((fun α : ℝ => α • v) '' Set.Ioo (0 : ℝ) 1) := by
        rw [mem_closure_iff]
        intro U hOpenU h0U
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hOpenU 0 h0U
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
        let α₀ : ℝ := min (1 / 2) (ε / (2 * ‖v‖))
        have hα₀_pos : 0 < α₀ := lt_min (by norm_num) (div_pos hε (by linarith))
        have hα₀_lt1 : α₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have hα₀_le : α₀ ≤ ε / (2 * ‖v‖) := min_le_right _ _
        refine ⟨α₀ • v, hBall ?_, ⟨α₀, ⟨hα₀_pos, hα₀_lt1⟩, rfl⟩⟩
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (le_of_lt hα₀_pos)]
        have hmul : α₀ * ‖v‖ ≤ (ε / (2 * ‖v‖)) * ‖v‖ :=
          mul_le_mul_of_nonneg_right hα₀_le (le_of_lt hv_pos)
        have hsimp : (ε / (2 * ‖v‖)) * ‖v‖ = ε / 2 := by
          field_simp [ne_of_gt hv_pos]
        linarith
      exact closure_minimal hseg_sub hClosed_Wcore h0_clos
    · exact hFcore_ne0_Wcore p hp hp0

  
  have hClosed_AnnSurf : ∀ L : List AnnTri3, IsClosed (annSurfCarrier L) := by
    intro L
    induction L with
    | nil =>
        have hEq : annSurfCarrier [] = ∅ := by
          ext y; simp [annSurfCarrier]
        rw [hEq]; exact isClosed_empty
    | cons t ts ih =>
        have hEq : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
          ext y; simp [annSurfCarrier]
        rw [hEq]
        have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite :=
          ((Set.finite_singleton t.2.2).insert t.2.1).insert t.1
        have hComp_t : IsCompact (convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)) :=
          Set.Finite.isCompact_convexHull (𝕜 := ℝ) hFin
        exact hComp_t.isClosed.union ih

  
  obtain ⟨j_sgn, H_sec, hPreconn_S, hCont_j, hMaps_j, hCont_Hsec, hMaps_Hsec, hEnd_Hsec⟩ :=
    csus_dual_cell_section_and_fiber_homotopy
      V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀ sgn
      cells_βin cells_βout K K₀ V_S₀ K_fcore sideOfSimp cells_core cells_MK S
      hComp_V hOpen_Osub hPA_Φcol.1 hMaps_Φcol hc_Ioo hδ_pos hδ_le
      hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi hsgn
      hFcore_sub_Wcore hBase hBlend hSpec

  
  have hGoal_C8 : ∀ α : ℝ → R3, ContinuousOn α (Set.Icc 0 1) → α 0 = α 1 →
      Set.MapsTo α (Set.Icc 0 1) (O_B ∩ (M_K \ interior M_K)) →
      (IsNullhomotopicLoopIn F_core (π₀ ∘ α) →
        IsNullhomotopicLoopIn (O_B ∩ (M_K \ interior M_K)) α) ∧
      (IsNullhomotopicLoopIn (annSurfCarrier S) α →
        IsNullhomotopicLoopIn (O_B ∩ (M_K \ interior M_K)) α) := by
    intro α hCont_α hLoop_α hMaps_α
    let Win : Set R3 := O_B ∩ (M_K \ interior M_K)
    have hWin_S : Win = {y : R3 | y ∈ annSurfCarrier S ∧
        r₁' < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₂'} := by
      change O_B ∩ (M_K \ interior M_K) = _
      rw [hWin, hCarr_S]
      ext y
      simp only [Set.mem_ofPred_eq]
      tauto
    have hSub_S_W : annSurfCarrier S ⊆ W := by
      intro y hy
      rw [hCarr_S] at hy
      exact hy.1.1
    have hCont_rΦ_S : ContinuousOn (fun y : R3 => plTorusDist (Φ_col y)) (annSurfCarrier S) :=
      hCont_rΦ.mono hSub_S_W
    have hMaps_α_S : Set.MapsTo α (Set.Icc 0 1) (annSurfCarrier S) := by
      intro t ht
      have hmem : α t ∈ Win := hMaps_α ht
      rw [hWin_S] at hmem
      exact hmem.1
    have hHalf2 : IsNullhomotopicLoopIn (annSurfCarrier S) α → IsNullhomotopicLoopIn Win α := by
      rintro ⟨H, hCont_H, hMaps_H, hEnd_H, hPer_H⟩
      obtain ⟨hCont_sc_joint, hProps_sc⟩ := hSliceClamp c_s hc_s
      have hCont_rα : ContinuousOn (fun t : ℝ => plTorusDist (Φ_col (α t))) (Set.Icc 0 1) :=
        hCont_rΦ_S.comp hCont_α hMaps_α_S
      obtain ⟨t_min, ht_min, hIsMin⟩ :=
        isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hCont_rα
      obtain ⟨t_max, ht_max, hIsMax⟩ :=
        isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hCont_rα
      have hα_min_win : α t_min ∈ Win := hMaps_α ht_min
      have hα_max_win : α t_max ∈ Win := hMaps_α ht_max
      rw [hWin_S] at hα_min_win hα_max_win
      let r_min : ℝ := plTorusDist (Φ_col (α t_min))
      let r_max : ℝ := plTorusDist (Φ_col (α t_max))
      have hr_min_gt : r₁' < r_min := hα_min_win.2.1
      have hr_max_lt : r_max < r₂' := hα_max_win.2.2
      have hr_α_lo : ∀ t ∈ Set.Icc (0 : ℝ) 1, r_min ≤ plTorusDist (Φ_col (α t)) :=
        isMinOn_iff.mp hIsMin
      have hr_α_hi : ∀ t ∈ Set.Icc (0 : ℝ) 1, plTorusDist (Φ_col (α t)) ≤ r_max :=
        isMaxOn_iff.mp hIsMax
      let r_a : ℝ := csus_rA r₁' δ_col
      let r_b : ℝ := csus_rB r₁' δ_col
      let r_c : ℝ := csus_rC r₂' δ_col
      let r_d : ℝ := csus_rD r₂' δ_col
      have hr₁'_ra : r₁' < r_a := by dsimp [r_a, csus_rA]; linarith
      have hra_rb : r_a < r_b := by dsimp [r_a, r_b, csus_rA, csus_rB]; linarith
      have hrb_col : r_b < 39 / 128 + δ_col := by dsimp [r_b, csus_rB]; linarith
      have hrc_rd : r_c < r_d := by dsimp [r_c, r_d, csus_rC, csus_rD]; linarith
      have hrd_r₂' : r_d < r₂' := by dsimp [r_d, csus_rD]; linarith
      have hcol_rc : 57 / 128 - δ_col < r_c := by dsimp [r_c, csus_rC]; linarith
      let r_lo : ℝ := (r₁' + min r_min r_a) / 2
      let r_hi : ℝ := (max r_max r_d + r₂') / 2
      have hr_lo_gt : r₁' < r_lo := by
        have hlt : r₁' < min r_min r_a := lt_min hr_min_gt hr₁'_ra
        dsimp [r_lo]; linarith
      have hr_lo_lt_min : r_lo < r_min := by
        have hle : min r_min r_a ≤ r_min := min_le_left _ _
        dsimp [r_lo]; linarith
      have hr_lo_lt_ra : r_lo < r_a := by
        have hle : min r_min r_a ≤ r_a := min_le_right _ _
        dsimp [r_lo]; linarith
      have hr_hi_lt : r_hi < r₂' := by
        have hlt : max r_max r_d < r₂' := max_lt hr_max_lt hrd_r₂'
        dsimp [r_hi]; linarith
      have hr_hi_gt_max : r_max < r_hi := by
        have hle : r_max ≤ max r_max r_d := le_max_left _ _
        dsimp [r_hi]; linarith
      have hr_hi_gt_rd : r_d < r_hi := by
        have hle : r_d ≤ max r_max r_d := le_max_right _ _
        dsimp [r_hi]; linarith
      have hr_lo_hi : r_lo < r_hi := by linarith
      let S_mid : Set R3 :=
        {y : R3 | y ∈ annSurfCarrier S ∧ r_lo ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r_hi}
      let S_hi : Set R3 := {y : R3 | y ∈ annSurfCarrier S ∧ r_hi ≤ plTorusDist (Φ_col y)}
      let S_lo : Set R3 := {y : R3 | y ∈ annSurfCarrier S ∧ plTorusDist (Φ_col y) ≤ r_lo}
      let ρ_α : R3 → R3 := fun y =>
        if r_hi < plTorusDist (Φ_col y) then β_out (sliceClamp r_hi c_s (Φ_col y))
        else if plTorusDist (Φ_col y) < r_lo then β_in (sliceClamp r_lo c_s (Φ_col y))
        else y
      have hClosed_S : IsClosed (annSurfCarrier S) := hClosed_AnnSurf S
      have hClosed_Smid : IsClosed S_mid := by
        have hEq : S_mid = annSurfCarrier S ∩
            (fun y : R3 => plTorusDist (Φ_col y)) ⁻¹' Set.Icc r_lo r_hi := rfl
        rw [hEq]
        exact hCont_rΦ_S.preimage_isClosed_of_isClosed hClosed_S isClosed_Icc
      have hClosed_Shi : IsClosed S_hi := by
        have hEq : S_hi = annSurfCarrier S ∩
            (fun y : R3 => plTorusDist (Φ_col y)) ⁻¹' Set.Ici r_hi := rfl
        rw [hEq]
        exact hCont_rΦ_S.preimage_isClosed_of_isClosed hClosed_S isClosed_Ici
      have hClosed_Slo : IsClosed S_lo := by
        have hEq : S_lo = annSurfCarrier S ∩
            (fun y : R3 => plTorusDist (Φ_col y)) ⁻¹' Set.Iic r_lo := rfl
        rw [hEq]
        exact hCont_rΦ_S.preimage_isClosed_of_isClosed hClosed_S isClosed_Iic
      have hUnion_S : annSurfCarrier S = (S_mid ∪ S_hi) ∪ S_lo := by
        ext y
        constructor
        · intro hy
          rcases le_total r_hi (plTorusDist (Φ_col y)) with hhi | hhi
          · exact Or.inl (Or.inr ⟨hy, hhi⟩)
          · rcases le_total (plTorusDist (Φ_col y)) r_lo with hlo | hlo
            · exact Or.inr ⟨hy, hlo⟩
            · exact Or.inl (Or.inl ⟨hy, hlo, hhi⟩)
        · rintro ((hm | hh) | hl)
          · exact hm.1
          · exact hh.1
          · exact hl.1
      have hEqOn_mid : Set.EqOn ρ_α (fun y => y) S_mid := by
        rintro y ⟨_, hlo, hhi⟩
        have hn1 : ¬ (r_hi < plTorusDist (Φ_col y)) := not_lt.mpr hhi
        have hn2 : ¬ (plTorusDist (Φ_col y) < r_lo) := not_lt.mpr hlo
        dsimp only [ρ_α]
        simp only [hn1, hn2, ↓reduceIte]
      have hr_hi_Icc : r_hi ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
      have hr_lo_Icc : r_lo ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
      have hShi_props : ∀ y ∈ S_hi,
          0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 1 = c_s ∧ β_out (Φ_col y) = y ∧
          sliceClamp r_hi c_s (Φ_col y) ∈ plTorusShell (7 / 16) (1 / 2) ∧
          β_out (sliceClamp r_hi c_s (Φ_col y)) ∈ Win ∧
          (plTorusDist (Φ_col y) = r_hi → β_out (sliceClamp r_hi c_s (Φ_col y)) = y) := by
        rintro y ⟨hyS, hhi⟩
        have hy_S_mem : y ∈ {z : R3 | z ∈ W_core ∧ Ψ_K z ≤ 3 / 4 ∧ Φ_bic z = sgn * (1 / 2)} := by
          rwa [← hCarr_S]
        rcases hy_S_mem with ⟨hy_core, hΨ_y, hΦ_y⟩
        have hrd_le : csus_rD r₂' δ_col ≤ plTorusDist (Φ_col y) := le_trans (le_of_lt hr_hi_gt_rd) hhi
        have hrc_le : csus_rC r₂' δ_col ≤ plTorusDist (Φ_col y) := le_trans (le_of_lt hrc_rd) hrd_le
        obtain ⟨hu0, hu1⟩ := ((hFlat_blend y hy_core (Or.inr hrd_le)).2 sgn hsgn).mp ⟨hΨ_y, hΦ_y⟩
        have hβ_id : β_out (Φ_col y) = y := (hColInv_Wcore y hy_core).2 hrc_le
        have hu_sh : Φ_col y ∈ plTorusShell (1 / 4) (1 / 2) := hMaps_Φcol hy_core.1
        obtain ⟨hsc0, hsc1, _, hsc_dist, hsc_id⟩ :=
          hProps_sc r_hi hr_hi_Icc (Φ_col y) hu_sh hu0 hu1
        let u' : R3 := sliceClamp r_hi c_s (Φ_col y)
        have hu'_out : u' ∈ plTorusShell (7 / 16) (1 / 2) :=
          ⟨by dsimp [u']; rw [hsc_dist]; linarith, by dsimp [u']; rw [hsc_dist]; linarith⟩
        have hz'_W : β_out u' ∈ W := hMaps_βout hu'_out
        have hΦ_z' : Φ_col (β_out u') = u' := hInv_βout u' hu'_out
        have hz'_core : β_out u' ∈ W_core :=
          ⟨hz'_W, by rw [hΦ_z', hsc_dist]; linarith, by rw [hΦ_z', hsc_dist]; linarith⟩
        have hrd_z' : csus_rD r₂' δ_col ≤ plTorusDist (Φ_col (β_out u')) := by
          rw [hΦ_z', hsc_dist]; exact le_of_lt hr_hi_gt_rd
        obtain ⟨hΨ_z', hΦb_z'⟩ := ((hFlat_blend (β_out u') hz'_core (Or.inr hrd_z')).2 sgn hsgn).mpr
          ⟨by rwa [hΦ_z'], by rwa [hΦ_z']⟩
        have hz'_win : β_out u' ∈ Win := by
          rw [hWin_S, hCarr_S]
          exact ⟨⟨hz'_core, hΨ_z', hΦb_z'⟩,
            by rw [hΦ_z', hsc_dist]; exact hr_lo_gt.trans hr_lo_hi,
            by rw [hΦ_z', hsc_dist]; exact hr_hi_lt⟩
        refine ⟨hu0, hu1, hβ_id, hu'_out, hz'_win, fun heq => ?_⟩
        change β_out (sliceClamp r_hi c_s (Φ_col y)) = y
        rw [hsc_id heq, hβ_id]
      have hSlo_props : ∀ y ∈ S_lo,
          0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 1 = c_s ∧ β_in (Φ_col y) = y ∧
          sliceClamp r_lo c_s (Φ_col y) ∈ plTorusShell (1 / 4) (5 / 16) ∧
          β_in (sliceClamp r_lo c_s (Φ_col y)) ∈ Win ∧
          (plTorusDist (Φ_col y) = r_lo → β_in (sliceClamp r_lo c_s (Φ_col y)) = y) := by
        rintro y ⟨hyS, hlo⟩
        have hy_S_mem : y ∈ {z : R3 | z ∈ W_core ∧ Ψ_K z ≤ 3 / 4 ∧ Φ_bic z = sgn * (1 / 2)} := by
          rwa [← hCarr_S]
        rcases hy_S_mem with ⟨hy_core, hΨ_y, hΦ_y⟩
        have hra_ge : plTorusDist (Φ_col y) ≤ csus_rA r₁' δ_col := le_trans hlo (le_of_lt hr_lo_lt_ra)
        have hrb_ge : plTorusDist (Φ_col y) ≤ csus_rB r₁' δ_col := le_trans hra_ge (le_of_lt hra_rb)
        obtain ⟨hv0, hv1⟩ := ((hFlat_blend y hy_core (Or.inl hra_ge)).2 sgn hsgn).mp ⟨hΨ_y, hΦ_y⟩
        have hβ_id : β_in (Φ_col y) = y := (hColInv_Wcore y hy_core).1 hrb_ge
        have hv_sh : Φ_col y ∈ plTorusShell (1 / 4) (1 / 2) := hMaps_Φcol hy_core.1
        obtain ⟨hsc0, hsc1, _, hsc_dist, hsc_id⟩ :=
          hProps_sc r_lo hr_lo_Icc (Φ_col y) hv_sh hv0 hv1
        let v' : R3 := sliceClamp r_lo c_s (Φ_col y)
        have hv'_in : v' ∈ plTorusShell (1 / 4) (5 / 16) :=
          ⟨by dsimp [v']; rw [hsc_dist]; linarith, by dsimp [v']; rw [hsc_dist]; linarith⟩
        have hz'_W : β_in v' ∈ W := hMaps_βin hv'_in
        have hΦ_z' : Φ_col (β_in v') = v' := hInv_βin v' hv'_in
        have hz'_core : β_in v' ∈ W_core :=
          ⟨hz'_W, by rw [hΦ_z', hsc_dist]; linarith, by rw [hΦ_z', hsc_dist]; linarith⟩
        have hra_z' : plTorusDist (Φ_col (β_in v')) ≤ csus_rA r₁' δ_col := by
          rw [hΦ_z', hsc_dist]; exact le_of_lt hr_lo_lt_ra
        obtain ⟨hΨ_z', hΦb_z'⟩ := ((hFlat_blend (β_in v') hz'_core (Or.inl hra_z')).2 sgn hsgn).mpr
          ⟨by rwa [hΦ_z'], by rwa [hΦ_z']⟩
        have hz'_win : β_in v' ∈ Win := by
          rw [hWin_S, hCarr_S]
          exact ⟨⟨hz'_core, hΨ_z', hΦb_z'⟩,
            by rw [hΦ_z', hsc_dist]; exact hr_lo_gt,
            by rw [hΦ_z', hsc_dist]; exact hr_lo_hi.trans hr_hi_lt⟩
        refine ⟨hv0, hv1, hβ_id, hv'_in, hz'_win, fun heq => ?_⟩
        change β_in (sliceClamp r_lo c_s (Φ_col y)) = y
        rw [hsc_id heq, hβ_id]
      have hEqOn_hi : Set.EqOn ρ_α (fun y => β_out (sliceClamp r_hi c_s (Φ_col y))) S_hi := by
        intro y hy
        rcases lt_or_eq_of_le hy.2 with hgt | heq
        · dsimp only [ρ_α]; simp only [hgt, ↓reduceIte]
        · have hn1 : ¬ (r_hi < plTorusDist (Φ_col y)) := by linarith
          have hn2 : ¬ (plTorusDist (Φ_col y) < r_lo) := by linarith
          dsimp only [ρ_α]; simp only [hn1, hn2, ↓reduceIte]
          exact ((hShi_props y hy).2.2.2.2.2 heq.symm).symm
      have hEqOn_lo : Set.EqOn ρ_α (fun y => β_in (sliceClamp r_lo c_s (Φ_col y))) S_lo := by
        intro y hy
        rcases lt_or_eq_of_le hy.2 with hlt | heq
        · have hn1 : ¬ (r_hi < plTorusDist (Φ_col y)) := by linarith
          dsimp only [ρ_α]; simp only [hn1, hlt, ↓reduceIte]
        · have hn1 : ¬ (r_hi < plTorusDist (Φ_col y)) := by linarith
          have hn2 : ¬ (plTorusDist (Φ_col y) < r_lo) := by linarith
          dsimp only [ρ_α]; simp only [hn1, hn2, ↓reduceIte]
          exact ((hSlo_props y hy).2.2.2.2.2 heq).symm
      have hCont_sc_r : ∀ r_t : ℝ, Continuous (fun u : R3 => sliceClamp r_t c_s u) :=
        fun r_t => hCont_sc_joint.comp (continuous_const.prodMk continuous_id)
      have hCont_ρ : ContinuousOn ρ_α (annSurfCarrier S) := by
        have hC_mid : ContinuousOn ρ_α S_mid := continuousOn_id.congr hEqOn_mid
        have hC_hi : ContinuousOn ρ_α S_hi := by
          refine (hOri_βout.1.comp
            (((hCont_sc_r r_hi).comp_continuousOn hPA_Φcol.1).mono
              (fun y hy => hSub_S_W hy.1))
            (fun y hy => (hShi_props y hy).2.2.2.1)).congr hEqOn_hi
        have hC_lo : ContinuousOn ρ_α S_lo := by
          refine (hOri_βin.1.comp
            (((hCont_sc_r r_lo).comp_continuousOn hPA_Φcol.1).mono
              (fun y hy => hSub_S_W hy.1))
            (fun y hy => (hSlo_props y hy).2.2.2.1)).congr hEqOn_lo
        rw [hUnion_S]
        exact (hC_mid.union_of_isClosed hC_hi hClosed_Smid hClosed_Shi).union_of_isClosed
          hC_lo (hClosed_Smid.union hClosed_Shi) hClosed_Slo
      have hMaps_ρ : Set.MapsTo ρ_α (annSurfCarrier S) Win := by
        intro y hy
        rw [hUnion_S] at hy
        rcases hy with (hm | hh) | hl
        · rw [hEqOn_mid hm, hWin_S]
          exact ⟨hm.1, lt_of_lt_of_le hr_lo_gt hm.2.1, lt_of_le_of_lt hm.2.2 hr_hi_lt⟩
        · rw [hEqOn_hi hh]
          exact (hShi_props y hh).2.2.2.2.1
        · rw [hEqOn_lo hl]
          exact (hSlo_props y hl).2.2.2.2.1
      have hα_mid : ∀ t ∈ Set.Icc (0 : ℝ) 1, α t ∈ S_mid := by
        intro t ht
        exact ⟨hMaps_α_S ht,
          le_of_lt (lt_of_lt_of_le hr_lo_lt_min (hr_α_lo t ht)),
          le_of_lt (lt_of_le_of_lt (hr_α_hi t ht) hr_hi_gt_max)⟩
      refine ⟨fun p => ρ_α (H p),
        hCont_ρ.comp hCont_H (fun p hp => hMaps_H p.1 hp.1 p.2 hp.2),
        fun s hs t ht => hMaps_ρ (hMaps_H s hs t ht),
        fun t ht => ?_,
        fun s hs => by dsimp only; rw [hPer_H s hs]⟩
      dsimp only
      rw [(hEnd_H t ht).1, (hEnd_H t ht).2,
          hEqOn_mid (hα_mid t ht), hEqOn_mid (hα_mid 0 ⟨le_rfl, zero_le_one⟩)]
      exact ⟨rfl, rfl⟩
    refine ⟨fun hNull_F => hHalf2 ?_, hHalf2⟩
    rcases hNull_F with ⟨H₀, hCont_H0, hMaps_H0, hEnd_H0, hPer_H0⟩
    let H_S : ℝ × ℝ → R3 := fun p =>
      if p.1 ≤ 1 / 3 then H_sec (3 * p.1, α p.2)
      else if p.1 ≤ 2 / 3 then j_sgn (H₀ (3 * p.1 - 1, p.2))
      else H_sec (3 - 3 * p.1, α 0)
    let P₁ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 3) ×ˢ Set.Icc (0 : ℝ) 1
    let P₂ : Set (ℝ × ℝ) := Set.Icc (1 / 3 : ℝ) (2 / 3) ×ˢ Set.Icc (0 : ℝ) 1
    let P₃ : Set (ℝ × ℝ) := Set.Icc (2 / 3 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    have hCl_P1 : IsClosed P₁ := isClosed_Icc.prod isClosed_Icc
    have hCl_P2 : IsClosed P₂ := isClosed_Icc.prod isClosed_Icc
    have hCl_P3 : IsClosed P₃ := isClosed_Icc.prod isClosed_Icc
    have hSq_union : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 = (P₁ ∪ P₂) ∪ P₃ := by
      ext p
      simp only [P₁, P₂, P₃, Set.mem_prod, Set.mem_Icc, Set.mem_union]
      constructor
      · rintro ⟨⟨hs0, hs1⟩, ht⟩
        rcases le_total p.1 (1 / 3) with h13 | h13
        · exact Or.inl (Or.inl ⟨⟨hs0, h13⟩, ht⟩)
        · rcases le_total p.1 (2 / 3) with h23 | h23
          · exact Or.inl (Or.inr ⟨⟨h13, h23⟩, ht⟩)
          · exact Or.inr ⟨⟨h23, hs1⟩, ht⟩
      · rintro ((⟨⟨h1, h2⟩, ht⟩ | ⟨⟨h1, h2⟩, ht⟩) | ⟨⟨h1, h2⟩, ht⟩)
        · exact ⟨⟨h1, by linarith⟩, ht⟩
        · exact ⟨⟨by linarith, by linarith⟩, ht⟩
        · exact ⟨⟨by linarith, h2⟩, ht⟩
    have hEq_P1 : Set.EqOn H_S (fun p : ℝ × ℝ => H_sec (3 * p.1, α p.2)) P₁ := by
      rintro p ⟨⟨_, hs⟩, _⟩
      dsimp only [H_S]
      simp only [hs, ↓reduceIte]
    have hEq_P2 : Set.EqOn H_S (fun p : ℝ × ℝ => j_sgn (H₀ (3 * p.1 - 1, p.2))) P₂ := by
      rintro p ⟨⟨hs1, hs2⟩, ht⟩
      rcases eq_or_lt_of_le hs1 with heq | hgt
      · dsimp only [H_S]
        rw [← heq]
        norm_num
        rw [(hEnd_Hsec (α p.2) (hMaps_α_S ht)).2, (hEnd_H0 p.2 ht).1]
        rfl
      · have hn1 : ¬ (p.1 ≤ 1 / 3) := not_le.mpr hgt
        dsimp only [H_S]
        simp only [hn1, hs2, ↓reduceIte]
    have hEq_P3 : Set.EqOn H_S (fun p : ℝ × ℝ => H_sec (3 - 3 * p.1, α 0)) P₃ := by
      rintro p ⟨⟨hs1, _⟩, ht⟩
      rcases eq_or_lt_of_le hs1 with heq | hgt
      · dsimp only [H_S]
        rw [← heq]
        norm_num
        rw [(hEnd_H0 p.2 ht).2, (hEnd_Hsec (α 0) (hMaps_α_S ⟨le_rfl, zero_le_one⟩)).2]
        rfl
      · have hn1 : ¬ (p.1 ≤ 1 / 3) := by linarith
        have hn2 : ¬ (p.1 ≤ 2 / 3) := not_le.mpr hgt
        dsimp only [H_S]
        simp only [hn1, hn2, ↓reduceIte]
    have hC_P1 : ContinuousOn H_S P₁ := by
      have hg1 : ContinuousOn (fun p : ℝ × ℝ => (3 * p.1, α p.2)) P₁ :=
        ((continuous_const.mul continuous_fst).continuousOn).prodMk
          (hCont_α.comp continuous_snd.continuousOn (fun _ hp => hp.2))
      refine (hCont_Hsec.comp hg1 ?_).congr hEq_P1
      rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ht⟩
      exact ⟨⟨by linarith, by linarith⟩, hMaps_α_S ht⟩
    have hC_P2 : ContinuousOn H_S P₂ := by
      have hg2 : ContinuousOn (fun p : ℝ × ℝ => (3 * p.1 - 1, p.2)) P₂ :=
        (((continuous_const.mul continuous_fst).sub continuous_const).continuousOn).prodMk
          continuous_snd.continuousOn
      have hH0_P2 : ContinuousOn (fun p : ℝ × ℝ => H₀ (3 * p.1 - 1, p.2)) P₂ := by
        refine hCont_H0.comp hg2 ?_
        rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ht⟩
        exact ⟨⟨by linarith, by linarith⟩, ht⟩
      refine (hCont_j.comp hH0_P2 ?_).congr hEq_P2
      rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ht⟩
      exact hMaps_H0 (3 * s - 1) ⟨by linarith, by linarith⟩ t ht
    have hC_P3 : ContinuousOn H_S P₃ := by
      have hg3 : ContinuousOn (fun p : ℝ × ℝ => (3 - 3 * p.1, α 0)) P₃ :=
        ((continuous_const.sub (continuous_const.mul continuous_fst)).continuousOn).prodMk
          continuousOn_const
      refine (hCont_Hsec.comp hg3 ?_).congr hEq_P3
      rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, _⟩
      exact ⟨⟨by linarith, by linarith⟩, hMaps_α_S ⟨le_rfl, zero_le_one⟩⟩
    refine ⟨H_S, ?_, ?_, ?_, ?_⟩
    · rw [hSq_union]
      exact (hC_P1.union_of_isClosed hC_P2 hCl_P1 hCl_P2).union_of_isClosed
        hC_P3 (hCl_P1.union hCl_P2) hCl_P3
    · intro s hs t ht
      have hp : (s, t) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := ⟨hs, ht⟩
      rw [hSq_union] at hp
      rcases hp with (hp1 | hp2) | hp3
      · rw [hEq_P1 hp1]
        exact hMaps_Hsec _ ⟨by linarith [hp1.1.1], by linarith [hp1.1.2]⟩ _ (hMaps_α_S ht)
      · rw [hEq_P2 hp2]
        exact hMaps_j (hMaps_H0 _ ⟨by linarith [hp2.1.1], by linarith [hp2.1.2]⟩ _ ht)
      · rw [hEq_P3 hp3]
        exact hMaps_Hsec _ ⟨by linarith [hp3.1.2], by linarith [hp3.1.1]⟩ _
          (hMaps_α_S ⟨le_rfl, zero_le_one⟩)
    · intro t ht
      refine ⟨?_, ?_⟩
      · change H_S (0, t) = α t
        rw [hEq_P1 ⟨⟨le_rfl, by norm_num⟩, ht⟩]
        dsimp only
        rw [mul_zero, (hEnd_Hsec (α t) (hMaps_α_S ht)).1]
      · change H_S (1, t) = α 0
        rw [hEq_P3 ⟨⟨by norm_num, le_rfl⟩, ht⟩]
        dsimp only
        norm_num
        exact (hEnd_Hsec (α 0) (hMaps_α_S ⟨le_rfl, zero_le_one⟩)).1
    · intro s _
      dsimp only [H_S]
      split_ifs with h1 h2
      · rw [hLoop_α]
      · rw [hPer_H0 (3 * s - 1) ⟨by linarith, by linarith⟩]
      · rfl

  
  rcases model_torus_polar_coords_and_core_noncontractible with
    ⟨_, _, hMP_proj, _, hMP_left, hMP_right, _, _⟩
  obtain ⟨E_in, E_out, hEin_ne, hEout_ne, hEin_nd, hEout_nd, hPerm_bdryS, hDisj_Ein_Eout,
      hProps_Ein, hCov_Ein, hDisjSeg_Ein,
      hProps_Eout, hCov_Eout, hDisjSeg_Eout⟩ :=
    csus_level_sheet_bdry_cycle_orientations
      ⟨hMP_proj, hMP_left, hMP_right⟩
      V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀ sgn
      cells_βin cells_βout K K₀ V_S₀ K_fcore sideOfSimp cells_core cells_MK S
      hComp_V hOpen_Osub
      hOri_βout.1 hInj_βout hMaps_βout
      hOri_βin.1 hInj_βin hMaps_βin
      hPA_Φcol.1 hMaps_Φcol hInv_βout hInv_βin
      hc_Ioo hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi hsgn
      hBase hBlend hSpec

  
  obtain ⟨K_in, E_free_in, hKin_ne, hOri_Kin, hPreconn_Kin, hChi_Kin, hSub_Kin,
      hSeamSet_Kin, hSeamVerts_Kin, hTriSeam_Kin, hAdjR_Kin,
      hPerm_Kin, hFreeR_Kin, hFreeSet_Kin, hLink2_Kin, hStrip_Kin, hDet_Kin⟩ :=
    csus_single_collar_ramp_and_seam_match
      hCut hFrameChi hMapSurf
      V_out O_sub σ_ori β_in Φ_col c c_s
      (1 / 4) (5 / 16) (19 / 64) r₀ ((r₀ + r₁) / 2) r₁ true cells_βin E_in
      hc_Ioo hc_s
      le_rfl (by norm_num) le_rfl
      (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by norm_num)
      hσ_ori hOri_βin.1 hPart_βin hAff_βin hInj_βin hMaps_βin hInv_βin
      hEin_ne hEin_nd
      (by simpa only [↓reduceIte] using hProps_Ein)
      (by simpa only [↓reduceIte] using hCov_Ein)
      hDisjSeg_Ein

  obtain ⟨K_out, E_free_out, hKout_ne, hOri_Kout, hPreconn_Kout, hChi_Kout, hSub_Kout,
      hSeamSet_Kout, hSeamVerts_Kout, hTriSeam_Kout, hAdjR_Kout,
      hPerm_Kout, hFreeR_Kout, hFreeSet_Kout, hLink2_Kout, hStrip_Kout, hDet_Kout⟩ :=
    csus_single_collar_ramp_and_seam_match
      hCut hFrameChi hMapSurf
      V_out O_sub σ_ori β_out Φ_col c c_s
      (7 / 16) (1 / 2) r₂ ((r₂ + r₃) / 2) r₃ (29 / 64) false cells_βout E_out
      hc_Ioo hc_s
      (by norm_num) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
      le_rfl (by norm_num) le_rfl
      hσ_ori hOri_βout.1 hPart_βout hAff_βout hInj_βout hMaps_βout hInv_βout
      hEout_ne hEout_nd
      (by simpa only [Bool.false_eq_true, ↓reduceIte] using hProps_Eout)
      (by simpa only [Bool.false_eq_true, ↓reduceIte] using hCov_Eout)
      hDisjSeg_Eout

  simp only [↓reduceIte] at hSeamSet_Kin hSeamVerts_Kin hTriSeam_Kin hAdjR_Kin hFreeR_Kin
  simp only [↓reduceIte] at hFreeSet_Kin hLink2_Kin hStrip_Kin hDet_Kin
  simp only [Bool.false_eq_true, ↓reduceIte] at hSeamSet_Kout hSeamVerts_Kout hTriSeam_Kout hAdjR_Kout hFreeR_Kout
  simp only [Bool.false_eq_true, ↓reduceIte] at hFreeSet_Kout hLink2_Kout hStrip_Kout hDet_Kout

  
  have hVert_in_Carr : ∀ (L : List AnnTri3) (v : R3),
      v ∈ annSurfVerts L → v ∈ annSurfCarrier L := by
    intro L v hv
    unfold annSurfVerts at hv
    simp only [List.mem_dedup, List.mem_flatMap] at hv
    rcases hv with ⟨t, ht, hv_t⟩
    refine ⟨t, ht, subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_t
    rcases hv_t with rfl | rfl | rfl <;> simp

  have hDirEdge_verts : ∀ (L : List AnnTri3) (e : R3 × R3),
      e ∈ annDirEdges L →
      ∃ t ∈ L, e.1 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
               e.2 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
               segment ℝ e.1 e.2 ⊆ annTriSet t := by
    intro L e he
    unfold annDirEdges at he
    rw [List.mem_flatMap] at he
    rcases he with ⟨t, ht, he_t⟩
    have hmem : e.1 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧ e.2 ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
      rcases he_t with rfl | rfl | rfl <;> simp
    refine ⟨t, ht, hmem.1, hmem.2, ?_⟩
    rw [← convexHull_pair]
    exact convexHull_mono (by intro x hx; rcases hx with rfl | rfl; exact hmem.1; exact hmem.2)

  have hMem_bdryEdges : ∀ (L : List AnnTri3) (e : R3 × R3),
      e ∈ annBdryEdges L ↔ e ∈ annDirEdges L ∧ (e.2, e.1) ∉ annDirEdges L := by
    intro L e
    unfold annBdryEdges
    simp [List.mem_filter]

  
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

  
  have hOpenFan_bdry : ∀ (L : List AnnTri3) (v : R3),
      IsOrientedTriSurf2 L →
      v ∈ annSurfVerts L →
      (∃ e₀ ∈ annBdryEdges L, e₀.1 = v ∨ e₀.2 = v) →
      ∃ u_in u_out : R3, (u_in, v) ∈ annBdryEdges L ∧ (v, u_out) ∈ annBdryEdges L := by
    intro L v hOriL hv hex_e₀
    have hDistVerts : ∀ t ∈ L, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
      intro t ht
      have hnc := hOriL.2.2.1 t ht
      refine ⟨fun h => hnc ?_, fun h => hnc ?_, fun h => hnc ?_⟩
      · exact (collinear_pair ℝ t.2.1 t.2.2).subset (by
          intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h] at hz ⊢; tauto)
      · exact (collinear_pair ℝ t.1 t.2.2).subset (by
          intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h] at hz ⊢; tauto)
      · exact (collinear_pair ℝ t.1 t.2.1).subset (by
          intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h] at hz ⊢; tauto)
    have hOut_iff : ∀ x : R3, (v, x) ∈ annDirEdges L ↔ ∃ y : R3, (x, y) ∈ annLinkArrows L v := by
      intro x
      unfold annDirEdges annLinkArrows
      simp only [List.mem_flatMap, List.mem_filterMap]
      constructor
      · rintro ⟨t, ht, hx⟩
        obtain ⟨hne12, hne23, hne31⟩ := hDistVerts t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
        rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨t.2.2, t, ht, by simp⟩
        · exact ⟨t.1, t, ht, by simp [Ne.symm hne12]⟩
        · exact ⟨t.2.1, t, ht, by simp [hne31, Ne.symm hne23]⟩
      · rintro ⟨y, ⟨v₁, v₂, v₃⟩, ht, hopt⟩
        refine ⟨(v₁, v₂, v₃), ht, ?_⟩
        dsimp only at hopt ⊢
        by_cases h1 : v = v₁
        · simp [h1] at hopt; obtain ⟨hx, _⟩ := hopt; rw [← hx]; simp [h1]
        · simp [h1] at hopt
          by_cases h2 : v = v₂
          · simp [h2] at hopt; obtain ⟨hx, _⟩ := hopt; rw [← hx]; simp [h2]
          · simp [h2] at hopt
            by_cases h3 : v = v₃
            · simp [h3] at hopt; obtain ⟨hx, _⟩ := hopt; rw [← hx]; simp [h3]
            · simp [h3] at hopt
    have hIn_iff : ∀ x : R3, (x, v) ∈ annDirEdges L ↔ ∃ y : R3, (y, x) ∈ annLinkArrows L v := by
      intro x
      unfold annDirEdges annLinkArrows
      simp only [List.mem_flatMap, List.mem_filterMap]
      constructor
      · rintro ⟨t, ht, hx⟩
        obtain ⟨hne12, hne23, hne31⟩ := hDistVerts t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
        rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨t.2.2, t, ht, by simp [Ne.symm hne12]⟩
        · exact ⟨t.1, t, ht, by simp [hne31, Ne.symm hne23]⟩
        · exact ⟨t.2.1, t, ht, by simp⟩
      · rintro ⟨y, ⟨v₁, v₂, v₃⟩, ht, hopt⟩
        refine ⟨(v₁, v₂, v₃), ht, ?_⟩
        dsimp only at hopt ⊢
        by_cases h1 : v = v₁
        · simp [h1] at hopt; obtain ⟨_, hx⟩ := hopt; rw [← hx]; simp [h1]
        · simp [h1] at hopt
          by_cases h2 : v = v₂
          · simp [h2] at hopt; obtain ⟨_, hx⟩ := hopt; rw [← hx]; simp [h2]
          · simp [h2] at hopt
            by_cases h3 : v = v₃
            · simp [h3] at hopt; obtain ⟨_, hx⟩ := hopt; rw [← hx]; simp [h3]
            · simp [h3] at hopt
    obtain ⟨us, hus_nd, _, hFan⟩ := hOriL.2.2.2.2 v hv
    rcases hFan with ⟨hus3, hPermCyc⟩ | ⟨hus2, hPermOpen⟩
    · exfalso
      rcases hex_e₀ with ⟨⟨a, b⟩, he₀_bdry, he₀_v⟩
      rw [hMem_bdryEdges] at he₀_bdry
      have hPos : 0 < us.length := by omega
      have hSymm : ∀ x : R3, (v, x) ∈ annDirEdges L ↔ (x, v) ∈ annDirEdges L := by
        intro x
        rw [hOut_iff, hIn_iff]
        constructor
        · rintro ⟨y, hxy⟩
          rw [hPermCyc.mem_iff, List.mem_map] at hxy
          rcases hxy with ⟨i, _, hi_eq⟩
          have hx_eq : us[i.val]'i.isLt = x := (Prod.mk.inj hi_eq).1
          let j_val : ℕ := (i.val + us.length - 1) % us.length
          have hj_lt : j_val < us.length := Nat.mod_lt _ hPos
          have hj_next : (j_val + 1) % us.length = i.val := by
            dsimp [j_val]
            have hi_lt := i.isLt
            by_cases hi0 : i.val = 0
            · simp [hi0, Nat.mod_eq_of_lt (by omega : us.length - 1 < us.length),
                Nat.sub_add_cancel (by omega : 1 ≤ us.length)]
            · have hle : i.val + us.length - 1 = us.length + (i.val - 1) := by omega
              have hi1_lt : i.val - 1 < us.length := by omega
              have hi1_add : i.val - 1 + 1 = i.val := by omega
              rw [hle, Nat.add_mod_left, Nat.mod_eq_of_lt hi1_lt, hi1_add, Nat.mod_eq_of_lt hi_lt]
          refine ⟨us[j_val]'hj_lt, hPermCyc.symm.subset ?_⟩
          rw [List.mem_map]
          refine ⟨⟨j_val, hj_lt⟩, List.mem_finRange _, ?_⟩
          refine Prod.ext rfl ?_
          dsimp only
          simp only [hj_next, hx_eq]
        · rintro ⟨y, hyx⟩
          rw [hPermCyc.mem_iff, List.mem_map] at hyx
          rcases hyx with ⟨i, _, hi_eq⟩
          have hx_eq : us[(i.val + 1) % us.length]'(Nat.mod_lt _ hPos) = x := (Prod.mk.inj hi_eq).2
          let j_val : ℕ := (i.val + 1) % us.length
          have hj_lt : j_val < us.length := Nat.mod_lt _ hPos
          refine ⟨us[(j_val + 1) % us.length]'(Nat.mod_lt _ hPos), hPermCyc.symm.subset ?_⟩
          rw [List.mem_map]
          exact ⟨⟨j_val, hj_lt⟩, List.mem_finRange _, Prod.ext hx_eq rfl⟩
      dsimp only at he₀_v
      rcases he₀_v with rfl | rfl
      · exact he₀_bdry.2 ((hSymm b).mp he₀_bdry.1)
      · exact he₀_bdry.2 ((hSymm a).mpr he₀_bdry.1)
    · have h0_lt : 0 < us.length := by omega
      have hlast_lt : us.length - 1 < us.length := by omega
      let u_out : R3 := us[0]'h0_lt
      let u_in : R3 := us[us.length - 1]'hlast_lt
      refine ⟨u_in, u_out, ?_, ?_⟩
      · rw [hMem_bdryEdges, hIn_iff, hOut_iff]
        refine ⟨?_, ?_⟩
        · refine ⟨us[us.length - 2]'(by omega), hPermOpen.symm.subset ?_⟩
          rw [List.mem_map]
          refine ⟨⟨us.length - 2, by omega⟩, List.mem_finRange _, ?_⟩
          refine Prod.ext rfl ?_
          have hidx : us.length - 2 + 1 = us.length - 1 := by omega
          simp only [u_in, hidx]
        · rintro ⟨y, hy⟩
          rw [hPermOpen.mem_iff, List.mem_map] at hy
          rcases hy with ⟨i, _, hi_eq⟩
          have heq : us[i.val]'(by omega) = us[us.length - 1]'hlast_lt := (Prod.mk.inj hi_eq).1
          have hi_idx : i.val = us.length - 1 := (hus_nd.getElem_inj_iff).mp heq
          have hi_lt := i.isLt
          omega
      · rw [hMem_bdryEdges, hOut_iff, hIn_iff]
        refine ⟨?_, ?_⟩
        · refine ⟨us[1]'(by omega), hPermOpen.symm.subset ?_⟩
          rw [List.mem_map]
          exact ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩
        · rintro ⟨y, hy⟩
          rw [hPermOpen.mem_iff, List.mem_map] at hy
          rcases hy with ⟨i, _, hi_eq⟩
          have heq : us[i.val + 1]'(by omega) = us[0]'h0_lt := (Prod.mk.inj hi_eq).2
          have hi_idx : i.val + 1 = 0 := (hus_nd.getElem_inj_iff).mp heq
          omega

  
  let K_ext : List AnnTri3 := K_in ++ K_out

  have hDisj_Kin_Kout_carr : Disjoint (annSurfCarrier K_in) (annSurfCarrier K_out) := by
    rw [Set.disjoint_left]
    intro y hy_in hy_out
    have h1 : plTorusDist (Φ_col y) ≤ r₁ := (hSub_Kin hy_in).2.2
    have h2 : r₂ ≤ plTorusDist (Φ_col y) := (hSub_Kout hy_out).2.1
    linarith

  obtain ⟨hOri_Kext, hCarr_Kext, hBdryEdges_Kext, hChi_Kext_raw⟩ :=
    csus_tri_surf_seam_gluing_and_chi_add K_in K_out []
      hOri_Kin hOri_Kout List.nodup_nil
      (fun _ h => absurd h List.not_mem_nil)
      (fun e he_in e' he_out hEq => by
        obtain ⟨t₁, ht₁, he1, _, _⟩ := hDirEdge_verts K_in e he_in
        obtain ⟨t₂, ht₂, he2, _, _⟩ := hDirEdge_verts K_out e' he_out
        have hy_in : e.1 ∈ annSurfCarrier K_in := ⟨t₁, ht₁, subset_convexHull ℝ _ he1⟩
        have hy_out : e'.1 ∈ annSurfCarrier K_out := ⟨t₂, ht₂, subset_convexHull ℝ _ he2⟩
        rw [hEq] at hy_in
        exact Set.disjoint_left.mp hDisj_Kin_Kout_carr hy_in hy_out)
      (fun t₁ ht₁ t₂ ht₂ => by
        have hDisjT : annTriSet t₁ ∩ annTriSet t₂ = ∅ := by
          ext y; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hy1, hy2⟩
          exact Set.disjoint_left.mp hDisj_Kin_Kout_carr ⟨t₁, ht₁, hy1⟩ ⟨t₂, ht₂, hy2⟩
        have hDisjV : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) = ∅ := by
          ext v; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hv1, hv2⟩
          exact Set.disjoint_left.mp hDisj_Kin_Kout_carr
            ⟨t₁, ht₁, subset_convexHull ℝ _ hv1⟩ ⟨t₂, ht₂, subset_convexHull ℝ _ hv2⟩
        rw [hDisjT, hDisjV, convexHull_empty])
      (fun v hv_in hv_out =>
        absurd (hVert_in_Carr K_out v hv_out)
          (Set.disjoint_left.mp hDisj_Kin_Kout_carr (hVert_in_Carr K_in v hv_in)))

  have hChi_Kext : annNegTwoChi K_ext = 0 := by
    change annNegTwoChi (K_in ++ K_out) = 0
    rw [hChi_Kext_raw, hChi_Kin, hChi_Kout, add_zero]

  have hGoal_C2 : annSurfCarrier K_ext ⊆
      {y : R3 | y ∈ W_mid ∧ (plTorusDist (Φ_col y) ≤ r₁ ∨ r₂ ≤ plTorusDist (Φ_col y))} := by
    intro y hy
    change y ∈ annSurfCarrier (K_in ++ K_out) at hy
    rw [hCarr_Kext] at hy
    rcases hy with hy_in | hy_out
    · exact ⟨(hSub_Kin hy_in).1, Or.inl (hSub_Kin hy_in).2.2⟩
    · exact ⟨(hSub_Kout hy_out).1, Or.inr (hSub_Kout hy_out).2.1⟩

  have hGoal_C3 : annSurfCarrier S ∩ annSurfCarrier K_ext = annBdryCarrier S := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro y ⟨hyS, hyK⟩
      have hy_core : y ∈ W_core := by rw [hCarr_S] at hyS; exact hyS.1
      change y ∈ annSurfCarrier (K_in ++ K_out) at hyK
      rw [hCarr_Kext] at hyK
      rcases hyK with hy_in | hy_out
      · have hr_eq : plTorusDist (Φ_col y) = r₁ :=
          le_antisymm (hSub_Kin hy_in).2.2 hy_core.2.1
        have hy_seam : y ∈ {z : R3 | z ∈ annSurfCarrier K_in ∧ plTorusDist (Φ_col z) = r₁} :=
          ⟨hy_in, hr_eq⟩
        rw [hSeamSet_Kin, Set.mem_iUnion₂] at hy_seam
        rcases hy_seam with ⟨e, he_in, hy_seg⟩
        have he_bdry : e ∈ annBdryEdges S :=
          hPerm_bdryS.symm.subset (List.mem_append_left _ he_in)
        exact ⟨e, he_bdry, hy_seg⟩
      · have hr_eq : plTorusDist (Φ_col y) = r₂ :=
          le_antisymm hy_core.2.2 (hSub_Kout hy_out).2.1
        have hy_seam : y ∈ {z : R3 | z ∈ annSurfCarrier K_out ∧ plTorusDist (Φ_col z) = r₂} :=
          ⟨hy_out, hr_eq⟩
        rw [hSeamSet_Kout, Set.mem_iUnion₂] at hy_seam
        rcases hy_seam with ⟨e, he_out, hy_seg⟩
        have he_bdry : e ∈ annBdryEdges S :=
          hPerm_bdryS.symm.subset (List.mem_append_right _ he_out)
        exact ⟨e, he_bdry, hy_seg⟩
    · rintro y ⟨e, he_bdry, hy_seg⟩
      have he_dir : e ∈ annDirEdges S := ((hMem_bdryEdges S e).mp he_bdry).1
      obtain ⟨t, ht, _, _, hseg_t⟩ := hDirEdge_verts S e he_dir
      refine ⟨⟨t, ht, hseg_t hy_seg⟩, ?_⟩
      change y ∈ annSurfCarrier (K_in ++ K_out)
      rw [hCarr_Kext]
      have he_split : e ∈ E_in ++ E_out := hPerm_bdryS.subset he_bdry
      rcases List.mem_append.mp he_split with he_in | he_out
      · left
        have hy_u : y ∈ ⋃ e₀ ∈ E_in, segment ℝ e₀.1 e₀.2 := Set.mem_biUnion he_in hy_seg
        rw [← hSeamSet_Kin] at hy_u
        exact hy_u.1
      · right
        have hy_u : y ∈ ⋃ e₀ ∈ E_out, segment ℝ e₀.1 e₀.2 := Set.mem_biUnion he_out hy_seg
        rw [← hSeamSet_Kout] at hy_u
        exact hy_u.1

  have hGoal_C4 : ∀ t ∈ K_ext, (annTriSet t ∩ annBdryCarrier S).Nonempty →
      ∀ y ∈ annTriSet t, r₀ < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₃ := by
    rintro t ht ⟨z, hz_t, hz_bdry⟩ y hy_t
    rcases List.mem_append.mp ht with ht_in | ht_out
    · have hz_le : plTorusDist (Φ_col z) ≤ r₁ := (hSub_Kin ⟨t, ht_in, hz_t⟩).2.2
      have hz_r1 : plTorusDist (Φ_col z) = r₁ := by
        rcases hBdryR_S z hz_bdry with h1 | h2
        · exact h1
        · linarith
      have hr0_lt : r₀ < plTorusDist (Φ_col y) := hAdjR_Kin t ht_in ⟨z, hz_t, hz_r1⟩ y hy_t
      have hy_le : plTorusDist (Φ_col y) ≤ r₁ := (hSub_Kin ⟨t, ht_in, hy_t⟩).2.2
      exact ⟨hr0_lt, by linarith⟩
    · have hz_ge : r₂ ≤ plTorusDist (Φ_col z) := (hSub_Kout ⟨t, ht_out, hz_t⟩).2.1
      have hz_r2 : plTorusDist (Φ_col z) = r₂ := by
        rcases hBdryR_S z hz_bdry with h1 | h2
        · linarith
        · exact h2
      have hr3_gt : plTorusDist (Φ_col y) < r₃ := hAdjR_Kout t ht_out ⟨z, hz_t, hz_r2⟩ y hy_t
      have hy_ge : r₂ ≤ plTorusDist (Φ_col y) := (hSub_Kout ⟨t, ht_out, hy_t⟩).2.1
      exact ⟨by linarith, hr3_gt⟩

  
  have hBdryS_nd : (annBdryEdges S).Nodup := hOri_S.2.1.filter _

  have hSeam_S_Kext : ∀ e ∈ annBdryEdges S,
      e ∈ annBdryEdges S ∧ (e.2, e.1) ∈ annBdryEdges K_ext := by
    intro e he
    refine ⟨he, ?_⟩
    change (e.2, e.1) ∈ annBdryEdges (K_in ++ K_out)
    rw [hBdryEdges_Kext]
    rcases List.mem_append.mp (hPerm_bdryS.subset he) with he_in | he_out
    · left
      have hsw : (e.2, e.1) ∈ E_in.map Prod.swap := List.mem_map.mpr ⟨e, he_in, rfl⟩
      exact ⟨hPerm_Kin.symm.subset (List.mem_append_left _ hsw), List.not_mem_nil⟩
    · right
      have hsw : (e.2, e.1) ∈ E_out.map Prod.swap := List.mem_map.mpr ⟨e, he_out, rfl⟩
      exact ⟨hPerm_Kout.symm.subset (List.mem_append_left _ hsw), List.not_mem_nil⟩

  have hDisjDir_S_Kext : ∀ e ∈ annDirEdges S, ∀ e' ∈ annDirEdges K_ext, e ≠ e' := by
    rintro e he_S _ he_K rfl
    obtain ⟨t₁, ht₁, he1_t1, he2_t1, _⟩ := hDirEdge_verts S e he_S
    have he_ne : e.1 ≠ e.2 := by
      intro hEq
      have hnc := hOri_S.2.2.1 t₁ ht₁
      unfold annDirEdges at he_S
      rw [List.mem_flatMap] at he_S
      rcases he_S with ⟨t', ht', he_t'⟩
      have hnc' := hOri_S.2.2.1 t' ht'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t'
      rcases he_t' with rfl | rfl | rfl
      · dsimp at hEq
        exact hnc' ((collinear_pair ℝ t'.2.1 t'.2.2).subset (by
          intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hEq] at hz ⊢; tauto))
      · dsimp at hEq
        exact hnc' ((collinear_pair ℝ t'.1 t'.2.2).subset (by
          intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hEq] at hz ⊢; tauto))
      · dsimp at hEq
        exact hnc' ((collinear_pair ℝ t'.1 t'.2.1).subset (by
          intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hEq] at hz ⊢; tauto))
    have he1_core : e.1 ∈ W_core := by
      have hmem : e.1 ∈ annSurfCarrier S := ⟨t₁, ht₁, subset_convexHull ℝ _ he1_t1⟩
      rw [hCarr_S] at hmem; exact hmem.1
    have he2_core : e.2 ∈ W_core := by
      have hmem : e.2 ∈ annSurfCarrier S := ⟨t₁, ht₁, subset_convexHull ℝ _ he2_t1⟩
      rw [hCarr_S] at hmem; exact hmem.1
    change e ∈ annDirEdges (K_in ++ K_out) at he_K
    unfold annDirEdges at he_K
    rw [List.flatMap_append] at he_K
    rcases List.mem_append.mp he_K with he_in | he_out
    · change e ∈ annDirEdges K_in at he_in
      obtain ⟨t₂, ht₂, he1_t2, he2_t2, _⟩ := hDirEdge_verts K_in e he_in
      have hr1_e1 : plTorusDist (Φ_col e.1) = r₁ :=
        le_antisymm (hSub_Kin ⟨t₂, ht₂, subset_convexHull ℝ _ he1_t2⟩).2.2 he1_core.2.1
      have hr1_e2 : plTorusDist (Φ_col e.2) = r₁ :=
        le_antisymm (hSub_Kin ⟨t₂, ht₂, subset_convexHull ℝ _ he2_t2⟩).2.2 he2_core.2.1
      obtain ⟨e₀, he₀_in, hsub_e0⟩ :=
        (hTriSeam_Kin t₂ ht₂).2 ⟨e.1, he1_t2, hr1_e1⟩
      have he1_e0 : e.1 = e₀.1 ∨ e.1 = e₀.2 := hsub_e0 ⟨he1_t2, hr1_e1⟩
      have he2_e0 : e.2 = e₀.1 ∨ e.2 = e₀.2 := hsub_e0 ⟨he2_t2, hr1_e2⟩
      rcases he1_e0 with h1 | h1 <;> rcases he2_e0 with h2 | h2
      · exact he_ne (h1.trans h2.symm)
      · have he_eq : e = e₀ := Prod.ext h1 h2
        have hsw_bdry : (e₀.2, e₀.1) ∈ annBdryEdges K_in :=
          hPerm_Kin.symm.subset (List.mem_append_left _ (List.mem_map.mpr ⟨e₀, he₀_in, rfl⟩))
        exact ((hMem_bdryEdges K_in (e₀.2, e₀.1)).mp hsw_bdry).2 (he_eq ▸ he_in)
      · have he_eq : e = (e₀.2, e₀.1) := Prod.ext h1 h2
        have he₀_bdry : e₀ ∈ annBdryEdges S :=
          hPerm_bdryS.symm.subset (List.mem_append_left _ he₀_in)
        exact ((hMem_bdryEdges S e₀).mp he₀_bdry).2 (he_eq ▸ he_S)
      · exact he_ne (h1.trans h2.symm)
    · change e ∈ annDirEdges K_out at he_out
      obtain ⟨t₂, ht₂, he1_t2, he2_t2, _⟩ := hDirEdge_verts K_out e he_out
      have hr2_e1 : plTorusDist (Φ_col e.1) = r₂ :=
        le_antisymm he1_core.2.2 (hSub_Kout ⟨t₂, ht₂, subset_convexHull ℝ _ he1_t2⟩).2.1
      have hr2_e2 : plTorusDist (Φ_col e.2) = r₂ :=
        le_antisymm he2_core.2.2 (hSub_Kout ⟨t₂, ht₂, subset_convexHull ℝ _ he2_t2⟩).2.1
      obtain ⟨e₀, he₀_out, hsub_e0⟩ :=
        (hTriSeam_Kout t₂ ht₂).2 ⟨e.1, he1_t2, hr2_e1⟩
      have he1_e0 : e.1 = e₀.1 ∨ e.1 = e₀.2 := hsub_e0 ⟨he1_t2, hr2_e1⟩
      have he2_e0 : e.2 = e₀.1 ∨ e.2 = e₀.2 := hsub_e0 ⟨he2_t2, hr2_e2⟩
      rcases he1_e0 with h1 | h1 <;> rcases he2_e0 with h2 | h2
      · exact he_ne (h1.trans h2.symm)
      · have he_eq : e = e₀ := Prod.ext h1 h2
        have hsw_bdry : (e₀.2, e₀.1) ∈ annBdryEdges K_out :=
          hPerm_Kout.symm.subset (List.mem_append_left _ (List.mem_map.mpr ⟨e₀, he₀_out, rfl⟩))
        exact ((hMem_bdryEdges K_out (e₀.2, e₀.1)).mp hsw_bdry).2 (he_eq ▸ he_out)
      · have he_eq : e = (e₀.2, e₀.1) := Prod.ext h1 h2
        have he₀_bdry : e₀ ∈ annBdryEdges S :=
          hPerm_bdryS.symm.subset (List.mem_append_right _ he₀_out)
        exact ((hMem_bdryEdges S e₀).mp he₀_bdry).2 (he_eq ▸ he_S)
      · exact he_ne (h1.trans h2.symm)

  have hInterTri_S_Kext : ∀ t₁ ∈ S, ∀ t₂ ∈ K_ext,
      annTriSet t₁ ∩ annTriSet t₂ =
        convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
    intro t₁ ht₁ t₂ ht₂
    refine Set.Subset.antisymm ?_ ?_
    · rintro y ⟨hy1, hy2⟩
      have hy_core : y ∈ W_core := by
        have hmem : y ∈ annSurfCarrier S := ⟨t₁, ht₁, hy1⟩
        rw [hCarr_S] at hmem; exact hmem.1
      rcases List.mem_append.mp ht₂ with ht₂_in | ht₂_out
      · have hr_eq : plTorusDist (Φ_col y) = r₁ :=
          le_antisymm (hSub_Kin ⟨t₂, ht₂_in, hy2⟩).2.2 hy_core.2.1
        let A : Set R3 := {v : R3 | v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧ plTorusDist (Φ_col v) = r₁}
        have hyA : y ∈ convexHull ℝ A := by
          rw [← (hTriSeam_Kin t₂ ht₂_in).1]
          exact ⟨hy2, hr_eq⟩
        have hA_ne : A.Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty] at hempty
          rw [hempty, convexHull_empty] at hyA
          exact hyA
        obtain ⟨e₀, he₀_in, hA_sub⟩ := (hTriSeam_Kin t₂ ht₂_in).2 hA_ne
        have he₀_bdry : e₀ ∈ annBdryEdges S :=
          hPerm_bdryS.symm.subset (List.mem_append_left _ he₀_in)
        obtain ⟨t₀, ht₀, he01, he02, _⟩ :=
          hDirEdge_verts S e₀ (((hMem_bdryEdges S e₀).mp he₀_bdry).1)
        have hA_t0 : A ⊆ ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) := by
          intro v hv
          rcases hA_sub hv with rfl | rfl
          · exact he01
          · exact he02
        have hy_t0 : y ∈ annTriSet t₀ := convexHull_mono hA_t0 hyA
        have hy_10 : y ∈ convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₀.1, t₀.2.1, t₀.2.2}) := by
          rw [← hOri_S.2.2.2.1 t₁ ht₁ t₀ ht₀]
          exact ⟨hy1, hy_t0⟩
        have hy_inter :=
          hNonCollin_hull_inter t₀.1 t₀.2.1 t₀.2.2 (hOri_S.2.2.1 t₀ ht₀)
            (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₀.1, t₀.2.1, t₀.2.2}) A
            Set.inter_subset_right hA_t0 ⟨hy_10, hyA⟩
        refine convexHull_mono ?_ hy_inter
        exact fun v hv => ⟨hv.1.1, hv.2.1⟩
      · have hr_eq : plTorusDist (Φ_col y) = r₂ :=
          le_antisymm hy_core.2.2 (hSub_Kout ⟨t₂, ht₂_out, hy2⟩).2.1
        let A : Set R3 := {v : R3 | v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧ plTorusDist (Φ_col v) = r₂}
        have hyA : y ∈ convexHull ℝ A := by
          rw [← (hTriSeam_Kout t₂ ht₂_out).1]
          exact ⟨hy2, hr_eq⟩
        have hA_ne : A.Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty] at hempty
          rw [hempty, convexHull_empty] at hyA
          exact hyA
        obtain ⟨e₀, he₀_out, hA_sub⟩ := (hTriSeam_Kout t₂ ht₂_out).2 hA_ne
        have he₀_bdry : e₀ ∈ annBdryEdges S :=
          hPerm_bdryS.symm.subset (List.mem_append_right _ he₀_out)
        obtain ⟨t₀, ht₀, he01, he02, _⟩ :=
          hDirEdge_verts S e₀ (((hMem_bdryEdges S e₀).mp he₀_bdry).1)
        have hA_t0 : A ⊆ ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) := by
          intro v hv
          rcases hA_sub hv with rfl | rfl
          · exact he01
          · exact he02
        have hy_t0 : y ∈ annTriSet t₀ := convexHull_mono hA_t0 hyA
        have hy_10 : y ∈ convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₀.1, t₀.2.1, t₀.2.2}) := by
          rw [← hOri_S.2.2.2.1 t₁ ht₁ t₀ ht₀]
          exact ⟨hy1, hy_t0⟩
        have hy_inter :=
          hNonCollin_hull_inter t₀.1 t₀.2.1 t₀.2.2 (hOri_S.2.2.1 t₀ ht₀)
            (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₀.1, t₀.2.1, t₀.2.2}) A
            Set.inter_subset_right hA_t0 ⟨hy_10, hyA⟩
        refine convexHull_mono ?_ hy_inter
        exact fun v hv => ⟨hv.1.1, hv.2.1⟩
    · exact convexHull_min
        (fun v hv => ⟨subset_convexHull ℝ _ hv.1, subset_convexHull ℝ _ hv.2⟩)
        ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _))

  have hSharedVerts_S_Kext : ∀ v ∈ annSurfVerts S, v ∈ annSurfVerts K_ext →
      (∃ u_in u_out : R3, (u_in, v) ∈ annBdryEdges S ∧ (v, u_out) ∈ annBdryEdges S) ∧
      (∀ e ∈ annBdryEdges S, (e.1 = v ∨ e.2 = v) → e ∈ annBdryEdges S) ∧
      (∀ e ∈ annBdryEdges K_ext, (e.1 = v ∨ e.2 = v) → (e.2, e.1) ∈ annBdryEdges S) ∧
      2 ≤ (annLinkArrows K_ext v).length := by
    intro v hv_S hv_K
    have hv_core : v ∈ W_core := by
      have hmem := hVert_in_Carr S v hv_S
      rw [hCarr_S] at hmem; exact hmem.1
    have hv_split : v ∈ annSurfVerts K_in ∨ v ∈ annSurfVerts K_out := by
      change v ∈ annSurfVerts (K_in ++ K_out) at hv_K
      unfold annSurfVerts at hv_K ⊢
      simp only [List.mem_dedup, List.flatMap_append, List.mem_append] at hv_K ⊢
      exact hv_K
    have hArrows_len : (annLinkArrows K_ext v).length =
        (annLinkArrows K_in v).length + (annLinkArrows K_out v).length := by
      change (annLinkArrows (K_in ++ K_out) v).length = _
      unfold annLinkArrows
      rw [List.filterMap_append, List.length_append]
    have hBdryK_inc : ∀ e ∈ annBdryEdges K_ext, (e.1 = v ∨ e.2 = v) → (e.2, e.1) ∈ annBdryEdges S := by
      intro e he_K he_v
      change e ∈ annBdryEdges (K_in ++ K_out) at he_K
      rw [hBdryEdges_Kext] at he_K
      rcases he_K with ⟨he_in, _⟩ | ⟨he_out, _⟩
      · rcases List.mem_append.mp (hPerm_Kin.subset he_in) with hsw | hfree
        · rcases List.mem_map.mp hsw with ⟨e₀, he₀_in, rfl⟩
          exact hPerm_bdryS.symm.subset (List.mem_append_left _ he₀_in)
        · exfalso
          have hfr := hFreeR_Kin e hfree
          rcases he_v with rfl | rfl
          · linarith [hv_core.2.1, hfr.1]
          · linarith [hv_core.2.1, hfr.2]
      · rcases List.mem_append.mp (hPerm_Kout.subset he_out) with hsw | hfree
        · rcases List.mem_map.mp hsw with ⟨e₀, he₀_out, rfl⟩
          exact hPerm_bdryS.symm.subset (List.mem_append_right _ he₀_out)
        · exfalso
          have hfr := hFreeR_Kout e hfree
          rcases he_v with rfl | rfl
          · linarith [hv_core.2.2, hfr.1]
          · linarith [hv_core.2.2, hfr.2]
    rcases hv_split with hv_in | hv_out
    · have hr_v : plTorusDist (Φ_col v) = r₁ :=
        le_antisymm (hSub_Kin (hVert_in_Carr K_in v hv_in)).2.2 hv_core.2.1
      obtain ⟨e₀, he₀_in, hv_e0⟩ := (hSeamVerts_Kin v hv_in).mp hr_v
      have he₀_bdry : e₀ ∈ annBdryEdges S :=
        hPerm_bdryS.symm.subset (List.mem_append_left _ he₀_in)
      have hlen2 : 2 ≤ (annLinkArrows K_in v).length := hLink2_Kin v hv_in hr_v
      refine ⟨hOpenFan_bdry S v hOri_S hv_S ⟨e₀, he₀_bdry, ?_⟩,
        fun _ he _ => he, hBdryK_inc, by omega⟩
      rcases hv_e0 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · have hr_v : plTorusDist (Φ_col v) = r₂ :=
        le_antisymm hv_core.2.2 (hSub_Kout (hVert_in_Carr K_out v hv_out)).2.1
      obtain ⟨e₀, he₀_out, hv_e0⟩ := (hSeamVerts_Kout v hv_out).mp hr_v
      have he₀_bdry : e₀ ∈ annBdryEdges S :=
        hPerm_bdryS.symm.subset (List.mem_append_right _ he₀_out)
      have hlen2 : 2 ≤ (annLinkArrows K_out v).length := hLink2_Kout v hv_out hr_v
      refine ⟨hOpenFan_bdry S v hOri_S hv_S ⟨e₀, he₀_bdry, ?_⟩,
        fun _ he _ => he, hBdryK_inc, by omega⟩
      rcases hv_e0 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl

  obtain ⟨hOri_tot, hCarr_tot, hBdryEdges_tot, hChi_tot_raw⟩ :=
    csus_tri_surf_seam_gluing_and_chi_add S K_ext (annBdryEdges S)
      hOri_S hOri_Kext hBdryS_nd hSeam_S_Kext hDisjDir_S_Kext hInterTri_S_Kext hSharedVerts_S_Kext

  have hGoal_C7 : annNegTwoChi (S ++ K_ext) = annNegTwoChi K := by
    rw [hChi_tot_raw, hChi_S, hChi_Kext, add_zero]

  have hBdryEdges_tot_iff : ∀ e : R3 × R3,
      e ∈ annBdryEdges (S ++ K_ext) ↔ e ∈ E_free_in ∨ e ∈ E_free_out := by
    intro e
    rw [hBdryEdges_tot]
    constructor
    · rintro (⟨he, hne⟩ | ⟨he_K, hnsw⟩)
      · exact absurd he hne
      · change e ∈ annBdryEdges (K_in ++ K_out) at he_K
        rw [hBdryEdges_Kext] at he_K
        rcases he_K with ⟨he_in, _⟩ | ⟨he_out, _⟩
        · rcases List.mem_append.mp (hPerm_Kin.subset he_in) with hsw | hfr
          · rcases List.mem_map.mp hsw with ⟨e₀, he₀_in, rfl⟩
            exact absurd (hPerm_bdryS.symm.subset (List.mem_append_left _ he₀_in)) hnsw
          · exact Or.inl hfr
        · rcases List.mem_append.mp (hPerm_Kout.subset he_out) with hsw | hfr
          · rcases List.mem_map.mp hsw with ⟨e₀, he₀_out, rfl⟩
            exact absurd (hPerm_bdryS.symm.subset (List.mem_append_right _ he₀_out)) hnsw
          · exact Or.inr hfr
    · intro hfr
      right
      have hNotSw : ∀ r_f : ℝ, plTorusDist (Φ_col e.1) = r_f →
          r_f ≠ r₁ → r_f ≠ r₂ → (e.2, e.1) ∉ annBdryEdges S := by
        intro r_f hrf hne1 hne2 hbdry
        have he1_bc : e.1 ∈ annBdryCarrier S :=
          ⟨(e.2, e.1), hbdry, right_mem_segment ℝ e.2 e.1⟩
        rcases hBdryR_S e.1 he1_bc with h1 | h2
        · exact hne1 (hrf.symm.trans h1)
        · exact hne2 (hrf.symm.trans h2)
      rcases hfr with hfr_in | hfr_out
      · refine ⟨?_, hNotSw (19 / 64) (hFreeR_Kin e hfr_in).1 (by linarith) (by linarith)⟩
        change e ∈ annBdryEdges (K_in ++ K_out)
        rw [hBdryEdges_Kext]
        exact Or.inl ⟨hPerm_Kin.symm.subset (List.mem_append_right _ hfr_in), List.not_mem_nil⟩
      · refine ⟨?_, hNotSw (29 / 64) (hFreeR_Kout e hfr_out).1 (by linarith) (by linarith)⟩
        change e ∈ annBdryEdges (K_in ++ K_out)
        rw [hBdryEdges_Kext]
        exact Or.inr ⟨hPerm_Kout.symm.subset (List.mem_append_right _ hfr_out), List.not_mem_nil⟩

  have hBdryCarr_tot : annBdryCarrier (S ++ K_ext) =
      (β_out '' {u : R3 | u ∈ plTorusBdry (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c}) ∪
      (β_in '' {v : R3 | v ∈ plTorusBdry (19 / 64) ∧ 0 ≤ v 0 ∧ v 1 = c}) := by
    rw [← hFreeSet_Kout, ← hFreeSet_Kin]
    ext y
    simp only [annBdryCarrier, hBdryEdges_tot_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro ⟨e, he_in | he_out, hy⟩
      · exact Or.inr ⟨e, he_in, hy⟩
      · exact Or.inl ⟨e, he_out, hy⟩
    · rintro (⟨e, he_out, hy⟩ | ⟨e, he_in, hy⟩)
      · exact ⟨e, Or.inr he_out, hy⟩
      · exact ⟨e, Or.inl he_in, hy⟩

  
  have hMkEastBdry : ∀ (r_val c_val : ℝ),
      0 ≤ r_val → c_val ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      let u := BraidClosure.mkR3 (2 + r_val) c_val 0
      u ∈ plTorusBdry r_val ∧ 0 ≤ u 0 ∧ u 1 = c_val := by
    intro r_val c_val hr_nn hc_v
    dsimp only
    have hu0 : (BraidClosure.mkR3 (2 + r_val) c_val 0) 0 = 2 + r_val := by simp [BraidClosure.mkR3]
    have hu1 : (BraidClosure.mkR3 (2 + r_val) c_val 0) 1 = c_val := by simp [BraidClosure.mkR3]
    have hu2 : (BraidClosure.mkR3 (2 + r_val) c_val 0) 2 = 0 := by simp [BraidClosure.mkR3]
    refine ⟨?_, by linarith, hu1⟩
    change plTorusDist (BraidClosure.mkR3 (2 + r_val) c_val 0) = r_val
    unfold plTorusDist
    rw [hu0, hu1, hu2]
    have hc_abs : |c_val| ≤ 1 / 64 := abs_le.mpr ⟨le_of_lt hc_v.1, le_of_lt hc_v.2⟩
    have h2r_abs : |2 + r_val| = 2 + r_val := abs_of_nonneg (by linarith)
    have hmax1 : max (|2 + r_val|) (|c_val|) = 2 + r_val := by
      rw [h2r_abs]; exact max_eq_left (by linarith)
    rw [hmax1, show 2 + r_val - 2 = r_val by ring, abs_of_nonneg hr_nn, abs_zero]
    exact max_eq_left hr_nn

  have hGoal_C5 : ∀ C : Set R3, C.Nonempty → C ⊆ annSurfCarrier K_ext →
      IsClosed C → IsClosed (annSurfCarrier K_ext \ C) →
      (C ∩ annBdryCarrier (S ++ K_ext)).Nonempty := by
    intro C ⟨y₀, hy₀_C⟩ hC_sub hCl_C hCl_compl
    have hy₀_K : y₀ ∈ annSurfCarrier K_ext := hC_sub hy₀_C
    change y₀ ∈ annSurfCarrier (K_in ++ K_out) at hy₀_K
    rw [hCarr_Kext] at hy₀_K
    rcases hy₀_K with hy₀_in | hy₀_out
    · let A : Set R3 := C ∩ annSurfCarrier K_in
      let B : Set R3 := (annSurfCarrier K_ext \ C) ∩ annSurfCarrier K_in
      have hCl_Kin : IsClosed (annSurfCarrier K_in) := hClosed_AnnSurf K_in
      have hCl_A : IsClosed A := hCl_C.inter hCl_Kin
      have hCl_B : IsClosed B := hCl_compl.inter hCl_Kin
      have hDisj_AB : Disjoint A B := by
        rw [Set.disjoint_left]
        rintro z ⟨hzC, _⟩ ⟨⟨_, hznC⟩, _⟩
        exact hznC hzC
      obtain ⟨U, V, hOpenU, hOpenV, hAU, hBV, hDisjUV⟩ :=
        normal_separation hCl_A hCl_B hDisj_AB
      have hSub_UV : annSurfCarrier K_in ⊆ U ∪ V := by
        intro z hz_in
        by_cases hzC : z ∈ C
        · exact Or.inl (hAU ⟨hzC, hz_in⟩)
        · have hz_ext : z ∈ annSurfCarrier K_ext := by
            change z ∈ annSurfCarrier (K_in ++ K_out); rw [hCarr_Kext]; exact Or.inl hz_in
          exact Or.inr (hBV ⟨⟨hz_ext, hzC⟩, hz_in⟩)
      have hKin_U : annSurfCarrier K_in ⊆ U :=
        hPreconn_Kin.subset_left_of_subset_union hOpenU hOpenV hDisjUV hSub_UV
          ⟨y₀, hy₀_in, hAU ⟨hy₀_C, hy₀_in⟩⟩
      have hKin_C : annSurfCarrier K_in ⊆ C := by
        intro z hz_in
        by_contra hznC
        have hz_ext : z ∈ annSurfCarrier K_ext := by
          change z ∈ annSurfCarrier (K_in ++ K_out); rw [hCarr_Kext]; exact Or.inl hz_in
        exact Set.disjoint_left.mp hDisjUV (hKin_U hz_in) (hBV ⟨⟨hz_ext, hznC⟩, hz_in⟩)
      let w_in : R3 := BraidClosure.mkR3 (2 + 19 / 64) c 0
      have hw_in := hMkEastBdry (19 / 64) c (by norm_num) hc_Ioo
      have hq_free : β_in w_in ∈ ⋃ e ∈ E_free_in, segment ℝ e.1 e.2 := by
        rw [hFreeSet_Kin]
        exact ⟨w_in, hw_in, rfl⟩
      rw [Set.mem_iUnion₂] at hq_free
      rcases hq_free with ⟨e, he_fr, hq_seg⟩
      have he_Kin : e ∈ annBdryEdges K_in :=
        hPerm_Kin.symm.subset (List.mem_append_right _ he_fr)
      obtain ⟨t, ht, _, _, hseg_t⟩ :=
        hDirEdge_verts K_in e (((hMem_bdryEdges K_in e).mp he_Kin).1)
      have hq_Kin : β_in w_in ∈ annSurfCarrier K_in := ⟨t, ht, hseg_t hq_seg⟩
      have hq_bdry : β_in w_in ∈ annBdryCarrier (S ++ K_ext) := by
        rw [hBdryCarr_tot]
        exact Or.inr ⟨w_in, hw_in, rfl⟩
      exact ⟨β_in w_in, hKin_C hq_Kin, hq_bdry⟩
    · let A : Set R3 := C ∩ annSurfCarrier K_out
      let B : Set R3 := (annSurfCarrier K_ext \ C) ∩ annSurfCarrier K_out
      have hCl_Kout : IsClosed (annSurfCarrier K_out) := hClosed_AnnSurf K_out
      have hCl_A : IsClosed A := hCl_C.inter hCl_Kout
      have hCl_B : IsClosed B := hCl_compl.inter hCl_Kout
      have hDisj_AB : Disjoint A B := by
        rw [Set.disjoint_left]
        rintro z ⟨hzC, _⟩ ⟨⟨_, hznC⟩, _⟩
        exact hznC hzC
      obtain ⟨U, V, hOpenU, hOpenV, hAU, hBV, hDisjUV⟩ :=
        normal_separation hCl_A hCl_B hDisj_AB
      have hSub_UV : annSurfCarrier K_out ⊆ U ∪ V := by
        intro z hz_out
        by_cases hzC : z ∈ C
        · exact Or.inl (hAU ⟨hzC, hz_out⟩)
        · have hz_ext : z ∈ annSurfCarrier K_ext := by
            change z ∈ annSurfCarrier (K_in ++ K_out); rw [hCarr_Kext]; exact Or.inr hz_out
          exact Or.inr (hBV ⟨⟨hz_ext, hzC⟩, hz_out⟩)
      have hKout_U : annSurfCarrier K_out ⊆ U :=
        hPreconn_Kout.subset_left_of_subset_union hOpenU hOpenV hDisjUV hSub_UV
          ⟨y₀, hy₀_out, hAU ⟨hy₀_C, hy₀_out⟩⟩
      have hKout_C : annSurfCarrier K_out ⊆ C := by
        intro z hz_out
        by_contra hznC
        have hz_ext : z ∈ annSurfCarrier K_ext := by
          change z ∈ annSurfCarrier (K_in ++ K_out); rw [hCarr_Kext]; exact Or.inr hz_out
        exact Set.disjoint_left.mp hDisjUV (hKout_U hz_out) (hBV ⟨⟨hz_ext, hznC⟩, hz_out⟩)
      let w_out : R3 := BraidClosure.mkR3 (2 + 29 / 64) c 0
      have hw_out := hMkEastBdry (29 / 64) c (by norm_num) hc_Ioo
      have hq_free : β_out w_out ∈ ⋃ e ∈ E_free_out, segment ℝ e.1 e.2 := by
        rw [hFreeSet_Kout]
        exact ⟨w_out, hw_out, rfl⟩
      rw [Set.mem_iUnion₂] at hq_free
      rcases hq_free with ⟨e, he_fr, hq_seg⟩
      have he_Kout : e ∈ annBdryEdges K_out :=
        hPerm_Kout.symm.subset (List.mem_append_right _ he_fr)
      obtain ⟨t, ht, _, _, hseg_t⟩ :=
        hDirEdge_verts K_out e (((hMem_bdryEdges K_out e).mp he_Kout).1)
      have hq_Kout : β_out w_out ∈ annSurfCarrier K_out := ⟨t, ht, hseg_t hq_seg⟩
      have hq_bdry : β_out w_out ∈ annBdryCarrier (S ++ K_ext) := by
        rw [hBdryCarr_tot]
        exact Or.inl ⟨w_out, hw_out, rfl⟩
      exact ⟨β_out w_out, hKout_C hq_Kout, hq_bdry⟩

  
  have hPreconn_tot : IsPreconnected (annSurfCarrier (S ++ K_ext)) := by
    let v_r1 : R3 := BraidClosure.mkR3 (2 + r₁) c_s 0
    let v_r2 : R3 := BraidClosure.mkR3 (2 + r₂) c_s 0
    have hv_r1 := hMkEastBdry r₁ c_s (by linarith) hc_s
    have hv_r2 := hMkEastBdry r₂ c_s (by linarith) hc_s
    have hp1_bdry : β_in v_r1 ∈ annBdryCarrier S := by
      rw [hBdryCarr_S]
      exact Or.inl ⟨v_r1, hv_r1, rfl⟩
    have hp2_bdry : β_out v_r2 ∈ annBdryCarrier S := by
      rw [hBdryCarr_S]
      exact Or.inr ⟨v_r2, hv_r2, rfl⟩
    rw [← hGoal_C3] at hp1_bdry hp2_bdry
    have hp1_Kin : β_in v_r1 ∈ annSurfCarrier K_in := by
      have hk := hp1_bdry.2
      change β_in v_r1 ∈ annSurfCarrier (K_in ++ K_out) at hk
      rw [hCarr_Kext] at hk
      rcases hk with hin | hout
      · exact hin
      · exfalso
        have hr2_le : r₂ ≤ plTorusDist (Φ_col (β_in v_r1)) := (hSub_Kout hout).2.1
        have hv_sh : v_r1 ∈ plTorusShell (1 / 4) (5 / 16) :=
          ⟨by rw [hv_r1.1]; linarith, by rw [hv_r1.1]; linarith⟩
        rw [hInv_βin v_r1 hv_sh, hv_r1.1] at hr2_le
        linarith
    have hp2_Kout : β_out v_r2 ∈ annSurfCarrier K_out := by
      have hk := hp2_bdry.2
      change β_out v_r2 ∈ annSurfCarrier (K_in ++ K_out) at hk
      rw [hCarr_Kext] at hk
      rcases hk with hin | hout
      · exfalso
        have hr1_ge : plTorusDist (Φ_col (β_out v_r2)) ≤ r₁ := (hSub_Kin hin).2.2
        have hu_sh : v_r2 ∈ plTorusShell (7 / 16) (1 / 2) :=
          ⟨by rw [hv_r2.1]; linarith, by rw [hv_r2.1]; linarith⟩
        rw [hInv_βout v_r2 hu_sh, hv_r2.1] at hr1_ge
        linarith
      · exact hout
    have hPre_SKin : IsPreconnected (annSurfCarrier S ∪ annSurfCarrier K_in) :=
      hPreconn_S.union (β_in v_r1) hp1_bdry.1 hp1_Kin hPreconn_Kin
    have hPre_all : IsPreconnected ((annSurfCarrier S ∪ annSurfCarrier K_in) ∪ annSurfCarrier K_out) :=
      hPre_SKin.union (β_out v_r2) (Or.inl hp2_bdry.1) hp2_Kout hPreconn_Kout
    have hEqCarr : annSurfCarrier (S ++ K_ext) =
        (annSurfCarrier S ∪ annSurfCarrier K_in) ∪ annSurfCarrier K_out := by
      rw [hCarr_tot]
      change annSurfCarrier S ∪ annSurfCarrier (K_in ++ K_out) = _
      rw [hCarr_Kext, Set.union_assoc]
    rwa [hEqCarr]

  have hGoal_C6 : IsCollarAlignedSurf W_mid β_out β_in Φ_col c (S ++ K_ext) := by
    refine ⟨hc_Ioo, ?_, hOri_tot, hPreconn_tot, ?_, hBdryCarr_tot, ?_, ?_⟩
    · intro hnil
      have h1 := List.append_eq_nil_iff.mp hnil
      have h2 := List.append_eq_nil_iff.mp h1.2
      exact hKin_ne h2.1
    · intro y hy
      rw [hCarr_tot] at hy
      rcases hy with hyS | hyK
      · rw [hCarr_S] at hyS
        rcases hyS.1 with ⟨hyW, hr1_le, hr2_le⟩
        exact ⟨hyW, by linarith, by linarith⟩
      · exact (hGoal_C2 hyK).1
    · let δ_col' : ℝ := min δ_col (min (r₀ - 39 / 128) (57 / 128 - r₃))
      have hδ'_pos : 0 < δ_col' :=
        lt_min hδ_pos (lt_min (by linarith) (by linarith))
      have hδ'_le_col : δ_col' ≤ δ_col := min_le_left _ _
      have hδ'_le : δ_col' ≤ 1 / 256 := le_trans hδ'_le_col hδ_le
      have hδ'_in : δ_col' ≤ r₀ - 39 / 128 :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      have hδ'_out : δ_col' ≤ 57 / 128 - r₃ :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      refine ⟨δ_col', hδ'_pos, hδ'_le, ?_, ?_⟩
      · ext y
        simp only [Set.mem_ofPred_eq, Set.mem_image]
        constructor
        · rintro ⟨hy_tot, hr_ge⟩
          rw [hCarr_tot] at hy_tot
          have hy_out : y ∈ annSurfCarrier K_out := by
            rcases hy_tot with hyS | hyK
            · rw [hCarr_S] at hyS
              linarith [hyS.1.2.2]
            · change y ∈ annSurfCarrier (K_in ++ K_out) at hyK
              rw [hCarr_Kext] at hyK
              rcases hyK with hy_in | hy_out
              · linarith [(hSub_Kin hy_in).2.2]
              · exact hy_out
          have hy_r3 : y ∈ {z : R3 | z ∈ annSurfCarrier K_out ∧ r₃ ≤ plTorusDist (Φ_col z)} :=
            ⟨hy_out, by linarith⟩
          rw [hStrip_Kout] at hy_r3
          rcases hy_r3 with ⟨u, ⟨hu_sh, hu0, hu1⟩, rfl⟩
          have hu_716 : u ∈ plTorusShell (7 / 16) (1 / 2) :=
            ⟨by linarith [hu_sh.1], by linarith [hu_sh.2]⟩
          rw [hInv_βout u hu_716] at hr_ge
          exact ⟨u, ⟨⟨hr_ge, hu_sh.2⟩, hu0, hu1⟩, rfl⟩
        · rintro ⟨u, ⟨⟨hu_lo, hu_hi⟩, hu0, hu1⟩, rfl⟩
          have hu_716 : u ∈ plTorusShell (7 / 16) (1 / 2) :=
            ⟨by linarith, by linarith⟩
          have hβ_r3 : β_out u ∈ β_out '' {w : R3 | w ∈ plTorusShell r₃ (29 / 64) ∧ 0 ≤ w 0 ∧ w 1 = c} :=
            ⟨u, ⟨⟨by linarith, hu_hi⟩, hu0, hu1⟩, rfl⟩
          rw [← hStrip_Kout] at hβ_r3
          refine ⟨?_, by rw [hInv_βout u hu_716]; exact hu_lo⟩
          rw [hCarr_tot]
          right
          change β_out u ∈ annSurfCarrier (K_in ++ K_out)
          rw [hCarr_Kext]
          exact Or.inr hβ_r3.1
      · ext y
        simp only [Set.mem_ofPred_eq, Set.mem_image]
        constructor
        · rintro ⟨hy_tot, hr_le⟩
          rw [hCarr_tot] at hy_tot
          have hy_in : y ∈ annSurfCarrier K_in := by
            rcases hy_tot with hyS | hyK
            · rw [hCarr_S] at hyS
              linarith [hyS.1.2.1]
            · change y ∈ annSurfCarrier (K_in ++ K_out) at hyK
              rw [hCarr_Kext] at hyK
              rcases hyK with hy_in | hy_out
              · exact hy_in
              · linarith [(hSub_Kout hy_out).2.1]
          have hy_r0 : y ∈ {z : R3 | z ∈ annSurfCarrier K_in ∧ plTorusDist (Φ_col z) ≤ r₀} :=
            ⟨hy_in, by linarith⟩
          rw [hStrip_Kin] at hy_r0
          rcases hy_r0 with ⟨v, ⟨hv_sh, hv0, hv1⟩, rfl⟩
          have hv_14 : v ∈ plTorusShell (1 / 4) (5 / 16) :=
            ⟨by linarith [hv_sh.1], by linarith [hv_sh.2]⟩
          rw [hInv_βin v hv_14] at hr_le
          exact ⟨v, ⟨⟨hv_sh.1, hr_le⟩, hv0, hv1⟩, rfl⟩
        · rintro ⟨v, ⟨⟨hv_lo, hv_hi⟩, hv0, hv1⟩, rfl⟩
          have hv_14 : v ∈ plTorusShell (1 / 4) (5 / 16) :=
            ⟨by linarith, by linarith⟩
          have hβ_r0 : β_in v ∈ β_in '' {w : R3 | w ∈ plTorusShell (19 / 64) r₀ ∧ 0 ≤ w 0 ∧ w 1 = c} :=
            ⟨v, ⟨⟨hv_lo, by linarith⟩, hv0, hv1⟩, rfl⟩
          rw [← hStrip_Kin] at hβ_r0
          refine ⟨?_, by rw [hInv_βin v hv_14]; exact hv_hi⟩
          rw [hCarr_tot]
          right
          change β_in v ∈ annSurfCarrier (K_in ++ K_out)
          rw [hCarr_Kext]
          exact Or.inl hβ_r0.1
    · intro t ht hZone
      rcases List.mem_append.mp ht with htS | htK
      · exfalso
        obtain ⟨y, hy_t, hy_r1, hy_r2⟩ := hIntPt_S t htS
        rcases hZone with h57 | h39
        · linarith [h57 y hy_t]
        · linarith [h39 y hy_t]
      · rcases List.mem_append.mp htK with ht_in | ht_out
        · rcases hZone with h57 | h39
          · exfalso
            have ht1_mem : t.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
            have hle : plTorusDist (Φ_col t.1) ≤ r₁ := (hSub_Kin ⟨t, ht_in, ht1_mem⟩).2.2
            linarith [h57 t.1 ht1_mem]
          · exact hDet_Kin t ht_in (fun y hy => le_trans (h39 y hy) (le_of_lt hr₀_lo))
        · rcases hZone with h57 | h39
          · exact hDet_Kout t ht_out (fun y hy => le_trans (le_of_lt hr₃_hi) (h57 y hy))
          · exfalso
            have ht1_mem : t.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
            have hge : r₂ ≤ plTorusDist (Φ_col t.1) := (hSub_Kout ⟨t, ht_out, ht1_mem⟩).2.1
            linarith [h39 t.1 ht1_mem]

  exact ⟨K_ext, hOri_Kext, hGoal_C2, hGoal_C3, hGoal_C4, hGoal_C5, hGoal_C6, hGoal_C7, hGoal_C8⟩


theorem core_subshell_unsigned_slit_and_local_bicollar (V_out O_in N_in O_sub : Set R3)
    (cells_W : List PolyCell3)
    (σ_ori : ℝ)
    (β_out β_in Φ_col : R3 → R3)
    (c δ_col r₀ r₁ r₁' r₂' r₂ r₃ : ℝ)
    (K : List AnnTri3)
    (hComp_V : IsCompact V_out)
    (hOpen_Oin : IsOpen O_in)
    (hSub_Oin : O_in ⊆ V_out)
    (hInt_V : interior V_out = O_in)
    (hOpen_Osub : IsOpen O_sub)
    (hSub_Osub : O_sub ⊆ N_in)
    (hInt_N : interior N_in = O_sub)
    (hSub_Nin : N_in ⊆ O_in)
    (hInt_W : interior (V_out \ O_sub) = O_in \ N_in)
    (hSub_mid : annSubShell V_out O_sub Φ_col ⊆ O_in \ N_in)
    (hPart_W : IsPolyCellPartition (V_out \ O_sub) cells_W)
    (hσ_ori : σ_ori = 1 ∨ σ_ori = -1)
    (hOri_βout : HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out)
    (hInj_βout : Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)))
    (hMaps_βout : Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub))
    (hOri_βin : HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (5 / 16)) β_in)
    (hInj_βin : Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)))
    (hMaps_βin : Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub))
    (hDisj_β : Disjoint (β_out '' plTorusShell (7 / 16) (1 / 2)) (β_in '' plTorusShell (1 / 4) (5 / 16)))
    (hPA_Φcol : IsPiecewiseAffineMapOn (V_out \ O_sub) Φ_col)
    (hMaps_Φcol : Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)))
    (hInv_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u)
    (hInv_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v)
    (hMid_Φcol : ∀ y ∈ V_out \ O_sub,
      y ∉ β_out '' {u : R3 | u ∈ plTorusShell (7 / 16) (1 / 2) ∧ 7 / 16 < plTorusDist u} →
      y ∉ β_in '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} →
      Φ_col y ∈ plTorusShell (5 / 16) (7 / 16))
    (hSurf : IsCollarAlignedSurf (annSubShell V_out O_sub Φ_col) β_out β_in Φ_col c K)
    (hδ_pos : 0 < δ_col)
    (hδ_le : δ_col ≤ 1 / 256)
    (hCol_out : {y : R3 | y ∈ annSurfCarrier K ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col y)} =
      β_out '' {u : R3 | u ∈ plTorusShell (57 / 128 - δ_col) (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c})
    (hCol_in : {y : R3 | y ∈ annSurfCarrier K ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} =
      β_in '' {v : R3 | v ∈ plTorusShell (19 / 64) (39 / 128 + δ_col) ∧ 0 ≤ v 0 ∧ v 1 = c})
    (hr₀_lo : 39 / 128 < r₀)
    (hr₀_r₁ : r₀ < r₁)
    (hr₁_r₁' : r₁ < r₁')
    (hr₁'_col : r₁' < 39 / 128 + δ_col)
    (hcol_r₂' : 57 / 128 - δ_col < r₂')
    (hr₂'_r₂ : r₂' < r₂)
    (hr₂_r₃ : r₂ < r₃)
    (hr₃_hi : r₃ < 57 / 128) :
    ∃ (Ψ_K Φ_bic : R3 → ℝ) (π₀ ρ_out : R3 → R3)
      (cells_core cells_MK : List PolyCell3) (O_Bp O_Bm : Set R3)
      (S_pos K_ext_pos S_neg K_ext_neg : List AnnTri3),
      let W_mid := annSubShell V_out O_sub Φ_col
      let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
      let F_core := {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
      let M_K := {y : R3 | y ∈ W_core ∧ 1 / 2 ≤ Ψ_K y}
      IsPolyCellPartition W_core cells_core ∧
      ContinuousOn Ψ_K W_core ∧
      (∀ y ∈ W_core, 0 ≤ Ψ_K y) ∧
      (∀ H ∈ cells_core, ∃ (w : R3) (d : ℝ), ∀ y ∈ polyCellSet H, Ψ_K y = inner ℝ w y + d) ∧
      (∀ y ∈ W_core, Ψ_K y = 0 ↔ y ∈ F_core) ∧
      ContinuousOn Φ_bic {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4} ∧
      (∀ y ∈ W_core, Ψ_K y ≤ 3 / 4 → |Φ_bic y| = Ψ_K y) ∧
      IsCompact M_K ∧
      IsPolyCellPartition M_K cells_MK ∧
      IsPLManifoldWithBdry3 M_K ∧
      IsOpen O_Bp ∧
      IsOpen O_Bm ∧
      O_Bp ∩ (M_K \ interior M_K) =
        {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = 1 / 2 ∧
          r₁' < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₂'} ∧
      O_Bm ∩ (M_K \ interior M_K) =
        {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = -(1 / 2) ∧
          r₁' < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₂'} ∧
      ContinuousOn π₀ {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 1 / 2} ∧
      Set.MapsTo π₀ {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 1 / 2} F_core ∧
      (∀ p ∈ F_core, π₀ p = p) ∧
      ContinuousOn ρ_out (W_core \ F_core) ∧
      Set.MapsTo ρ_out (W_core \ F_core) M_K ∧
      (∀ y ∈ M_K, ρ_out y = y) ∧
      (∀ y ∈ W_core, Ψ_K y ≤ 1 / 2 → 0 < Φ_bic y →
        Ψ_K (ρ_out y) = 1 / 2 ∧ Φ_bic (ρ_out y) = 1 / 2 ∧ π₀ (ρ_out y) = π₀ y) ∧
      (∀ y ∈ W_core, Ψ_K y ≤ 1 / 2 → Φ_bic y < 0 →
        Ψ_K (ρ_out y) = 1 / 2 ∧ Φ_bic (ρ_out y) = -(1 / 2) ∧ π₀ (ρ_out y) = π₀ y) ∧
      (∀ y ∈ W_core, r₁' < plTorusDist (Φ_col y) → plTorusDist (Φ_col y) < r₂' →
        0 < Ψ_K y → Ψ_K y ≤ 1 / 2 →
        r₁' < plTorusDist (Φ_col (ρ_out y)) ∧ plTorusDist (Φ_col (ρ_out y)) < r₂') ∧
      IsOrientedTriSurf2 S_pos ∧
      IsOrientedTriSurf2 K_ext_pos ∧
      annSurfCarrier S_pos = {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = 1 / 2} ∧
      annSurfCarrier S_pos ⊆ M_K \ interior M_K ∧
      annSurfCarrier K_ext_pos ⊆
        {y : R3 | y ∈ W_mid ∧ (plTorusDist (Φ_col y) ≤ r₁ ∨ r₂ ≤ plTorusDist (Φ_col y))} ∧
      annSurfCarrier S_pos ∩ annSurfCarrier K_ext_pos = annBdryCarrier S_pos ∧
      (∀ y ∈ annBdryCarrier S_pos, plTorusDist (Φ_col y) = r₁ ∨ plTorusDist (Φ_col y) = r₂) ∧
      (∀ t ∈ K_ext_pos, (annTriSet t ∩ annBdryCarrier S_pos).Nonempty →
        ∀ y ∈ annTriSet t, r₀ < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₃) ∧
      (∀ C : Set R3, C.Nonempty → C ⊆ annSurfCarrier K_ext_pos →
        IsClosed C → IsClosed (annSurfCarrier K_ext_pos \ C) →
        (C ∩ annBdryCarrier (S_pos ++ K_ext_pos)).Nonempty) ∧
      IsCollarAlignedSurf W_mid β_out β_in Φ_col c (S_pos ++ K_ext_pos) ∧
      annNegTwoChi (S_pos ++ K_ext_pos) = annNegTwoChi K ∧
      (∀ α : ℝ → R3, ContinuousOn α (Set.Icc 0 1) → α 0 = α 1 →
        Set.MapsTo α (Set.Icc 0 1) (O_Bp ∩ (M_K \ interior M_K)) →
        (IsNullhomotopicLoopIn F_core (π₀ ∘ α) →
          IsNullhomotopicLoopIn (O_Bp ∩ (M_K \ interior M_K)) α) ∧
        (IsNullhomotopicLoopIn (annSurfCarrier S_pos) α →
          IsNullhomotopicLoopIn (O_Bp ∩ (M_K \ interior M_K)) α)) ∧
      IsOrientedTriSurf2 S_neg ∧
      IsOrientedTriSurf2 K_ext_neg ∧
      annSurfCarrier S_neg = {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = -(1 / 2)} ∧
      annSurfCarrier S_neg ⊆ M_K \ interior M_K ∧
      annSurfCarrier K_ext_neg ⊆
        {y : R3 | y ∈ W_mid ∧ (plTorusDist (Φ_col y) ≤ r₁ ∨ r₂ ≤ plTorusDist (Φ_col y))} ∧
      annSurfCarrier S_neg ∩ annSurfCarrier K_ext_neg = annBdryCarrier S_neg ∧
      (∀ y ∈ annBdryCarrier S_neg, plTorusDist (Φ_col y) = r₁ ∨ plTorusDist (Φ_col y) = r₂) ∧
      (∀ t ∈ K_ext_neg, (annTriSet t ∩ annBdryCarrier S_neg).Nonempty →
        ∀ y ∈ annTriSet t, r₀ < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₃) ∧
      (∀ C : Set R3, C.Nonempty → C ⊆ annSurfCarrier K_ext_neg →
        IsClosed C → IsClosed (annSurfCarrier K_ext_neg \ C) →
        (C ∩ annBdryCarrier (S_neg ++ K_ext_neg)).Nonempty) ∧
      IsCollarAlignedSurf W_mid β_out β_in Φ_col c (S_neg ++ K_ext_neg) ∧
      annNegTwoChi (S_neg ++ K_ext_neg) = annNegTwoChi K ∧
      (∀ α : ℝ → R3, ContinuousOn α (Set.Icc 0 1) → α 0 = α 1 →
        Set.MapsTo α (Set.Icc 0 1) (O_Bm ∩ (M_K \ interior M_K)) →
        (IsNullhomotopicLoopIn F_core (π₀ ∘ α) →
          IsNullhomotopicLoopIn (O_Bm ∩ (M_K \ interior M_K)) α) ∧
        (IsNullhomotopicLoopIn (annSurfCarrier S_neg) α →
          IsNullhomotopicLoopIn (O_Bm ∩ (M_K \ interior M_K)) α)) :=
by
  have hPAOpen : PAOpenAndSubPartitionProp := pa_open_image_and_sub_partition
  have hTK : PAOrientedToolkitProp := pa_oriented_open_map_and_chamber_toolkit
  have hCone : csus_CubeConeChartProp := cube_bdry_simple_loop_homogenized_cone_chart hTK
  rcases model_torus_polar_coords_and_core_noncontractible with
    ⟨_, _, hMP_proj, _, hMP_left, hMP_right, _, _⟩
  have hMP_pack := And.intro hMP_proj (And.intro hMP_left hMP_right)
  have hr₁_lo : 39 / 128 < r₁ := lt_trans hr₀_lo hr₀_r₁
  have hr₂_hi : r₂ < 57 / 128 := lt_trans hr₂_r₃ hr₃_hi
  have hc_Ioo : c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) := hSurf.1
  have hSub_K : annSurfCarrier K ⊆ V_out \ O_sub := fun y hy => (hSurf.2.2.2.2.1 hy).1

  obtain ⟨R_box, η₀, cells_βin, cells_βout, K₀, V_S₀, K_fcore, sideOfSimp, hBase⟩ :=
    csus_arrangement_sd2_and_two_sided_links
      hPAOpen hTK hCone
      arrangement_face_poset_barycenters_and_carrier_bij
      cut_surf_by_planes_preserves_surf_and_chi
      planar_square_frame_tri_surf_zero_chi
      inj_affine_map_preserves_tri_surf_and_chi.2
      tri_surf_partition_valid_fans_and_chi_add
      slice_clamp_continuity_and_band_retraction.1
      hMP_pack
      V_out O_in N_in O_sub cells_W σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ K
      hComp_V hOpen_Oin hSub_Oin hInt_V hOpen_Osub hSub_Osub hInt_N hSub_Nin
      hInt_W hSub_mid hPart_W hσ_ori
      hOri_βout hInj_βout hMaps_βout
      hOri_βin hInj_βin hMaps_βin
      hDisj_β
      hPA_Φcol hMaps_Φcol hInv_βout hInv_βin hMid_Φcol
      hSurf hδ_pos hδ_le hCol_out hCol_in
      hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi

  obtain ⟨cells_core, cells_MK, hBlend⟩ :=
    csus_core_collar_blend_retractions_and_cells
      V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀
      cells_βin cells_βout K K₀ V_S₀ K_fcore sideOfSimp
      hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hPA_Φcol.1 hMaps_Φcol hComp_V hOpen_Osub hSub_K hBase

  obtain ⟨O_Bp, O_Bm, S_pos, S_neg,
      hMan_MK, hOpen_OBp, hOpen_OBm, hWin_Bp, hWin_Bm, hSpec_pos, hSpec_neg⟩ :=
    csus_level_sheets_slit_manifold_and_open_windows
      hPAOpen hTK hCone
      V_out O_in N_in O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀
      cells_βin cells_βout K K₀ V_S₀ K_fcore sideOfSimp cells_core cells_MK
      hComp_V hOpen_Oin hSub_Oin hOpen_Osub hSub_Osub hSub_Nin hInt_W hSub_mid
      hσ_ori
      hOri_βout hInj_βout hMaps_βout
      hOri_βin hInj_βin hMaps_βin
      hPA_Φcol hMaps_Φcol hInv_βout hInv_βin
      hc_Ioo hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hBase hBlend

  obtain ⟨K_ext_pos, hOri_Kext_pos, hSub_Kext_pos, hInter_pos, hAdj_pos,
      hClopen_pos, hSurf_pos, hChi_pos, hLift_pos⟩ :=
    csus_dual_section_lift_and_collar_ramp_gluing
      cut_surf_by_planes_preserves_surf_and_chi
      planar_square_frame_tri_surf_zero_chi
      inj_affine_map_preserves_tri_surf_and_chi.2
      slice_clamp_continuity_and_band_retraction.1
      V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₀ r₁ r₁' r₂' r₂ r₃ R_box η₀ 1
      cells_βin cells_βout K K₀ V_S₀ K_fcore sideOfSimp cells_core cells_MK O_Bp S_pos
      hComp_V hOpen_Osub hσ_ori
      hOri_βout hInj_βout hMaps_βout
      hOri_βin hInj_βin hMaps_βin
      hDisj_β
      hPA_Φcol hMaps_Φcol hInv_βout hInv_βin
      hc_Ioo hδ_pos hδ_le
      hr₀_lo hr₀_r₁ hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_r₃ hr₃_hi
      (Or.inl rfl) hBase hBlend hSpec_pos
      (by simpa only [one_mul] using hWin_Bp)

  obtain ⟨K_ext_neg, hOri_Kext_neg, hSub_Kext_neg, hInter_neg, hAdj_neg,
      hClopen_neg, hSurf_neg, hChi_neg, hLift_neg⟩ :=
    csus_dual_section_lift_and_collar_ramp_gluing
      cut_surf_by_planes_preserves_surf_and_chi
      planar_square_frame_tri_surf_zero_chi
      inj_affine_map_preserves_tri_surf_and_chi.2
      slice_clamp_continuity_and_band_retraction.1
      V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₀ r₁ r₁' r₂' r₂ r₃ R_box η₀ (-1)
      cells_βin cells_βout K K₀ V_S₀ K_fcore sideOfSimp cells_core cells_MK O_Bm S_neg
      hComp_V hOpen_Osub hσ_ori
      hOri_βout hInj_βout hMaps_βout
      hOri_βin hInj_βin hMaps_βin
      hDisj_β
      hPA_Φcol hMaps_Φcol hInv_βout hInv_βin
      hc_Ioo hδ_pos hδ_le
      hr₀_lo hr₀_r₁ hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_r₃ hr₃_hi
      (Or.inr rfl) hBase hBlend hSpec_neg
      (by simpa only [neg_mul, one_mul] using hWin_Bm)

  obtain ⟨hPart_core, _hCont_f2, hCont_Ψ, hBounds_Ψ, hAff_Ψ, hZero_Ψ,
      hCont_Φbic, hAbs_Φbic, _hFlat_col,
      hComp_MK, hPart_MK,
      hCont_π₀, hMaps_π₀, hId_π₀,
      hCont_ρ, hMaps_ρ, hId_ρ,
      hRay_pos, hRay_neg, hRay_win⟩ := id hBlend

  have hNonneg_Ψ : ∀ y ∈ compCoreShell V_out O_sub Φ_col r₁ r₂,
      0 ≤ csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ y :=
    fun y hy => le_trans (hBounds_Ψ y hy).1 (hBounds_Ψ y hy).2.1

  obtain ⟨hOri_Spos, hCarr_Spos0, hSub_Spos_bdry, _, hBdryR_pos, _⟩ := id hSpec_pos
  obtain ⟨hOri_Sneg, hCarr_Sneg0, hSub_Sneg_bdry, _, hBdryR_neg, _⟩ := id hSpec_neg

  have hCarr_Spos :
      annSurfCarrier S_pos =
        {y : R3 | y ∈ compCoreShell V_out O_sub Φ_col r₁ r₂ ∧
          csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ y ≤ 3 / 4 ∧
          csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp y = 1 / 2} := by
    simpa only [one_mul] using hCarr_Spos0

  have hCarr_Sneg :
      annSurfCarrier S_neg =
        {y : R3 | y ∈ compCoreShell V_out O_sub Φ_col r₁ r₂ ∧
          csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ y ≤ 3 / 4 ∧
          csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp y = -(1 / 2)} := by
    simpa only [neg_mul, one_mul] using hCarr_Sneg0

  exact ⟨csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀,
    csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp,
    csus_pi0Fn K₀ V_S₀,
    csus_rhoOutFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀,
    cells_core, cells_MK, O_Bp, O_Bm,
    S_pos, K_ext_pos, S_neg, K_ext_neg,
    hPart_core, hCont_Ψ, hNonneg_Ψ, hAff_Ψ, hZero_Ψ,
    hCont_Φbic, hAbs_Φbic,
    hComp_MK, hPart_MK, hMan_MK,
    hOpen_OBp, hOpen_OBm, hWin_Bp, hWin_Bm,
    hCont_π₀, hMaps_π₀, hId_π₀,
    hCont_ρ, hMaps_ρ, hId_ρ,
    hRay_pos, hRay_neg, hRay_win,
    hOri_Spos, hOri_Kext_pos, hCarr_Spos, hSub_Spos_bdry, hSub_Kext_pos,
    hInter_pos, hBdryR_pos, hAdj_pos, hClopen_pos, hSurf_pos, hChi_pos, hLift_pos,
    hOri_Sneg, hOri_Kext_neg, hCarr_Sneg, hSub_Sneg_bdry, hSub_Kext_neg,
    hInter_neg, hBdryR_neg, hAdj_neg, hClopen_neg, hSurf_neg, hChi_neg, hLift_neg⟩

