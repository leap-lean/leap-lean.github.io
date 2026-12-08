import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part34
import Submission.ConwayDiagram.ZeroHandle.Part031
import Submission.ConwayDiagram.ZeroHandle.Part046
import Submission.ConwayDiagram.ZeroHandle.Part066
import Submission.ConwayDiagram.ZeroHandle.Part070
import Submission.ConwayDiagram.ZeroHandle.Part108
import Submission.ConwayDiagram.ZeroHandle.Part113
import Submission.ConwayDiagram.ZeroHandle.Part114

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2sh_opposite_dual_cup_prism_map : CombDisk2SquareParamProp →
    (∀ (N : ℕ) (tris : List (Finset (Fin N))),
      IsCombDisk2 N tris →
      Surf2DiskF2BoundingAndLinkConst N tris ∧
      ∀ cyc : List (Fin N), IsBdryCycleWalk2 N tris cyc → Surf2BdryCycleSpec N tris cyc) →
    (∀ (X : Set R3) (cells : List PolyCell3) (planes : List (R3 × ℝ)),
      IsPolyCellPartition X cells →
      let cells' := ocSplitPolyCellsMany planes cells
      IsPolyCellPartition X cells' ∧
      (∀ H' ∈ cells', ∃ H ∈ cells, polyCellSet H' ⊆ polyCellSet H) ∧
      (∀ H' ∈ cells', ∀ p ∈ planes,
        (∀ q ∈ polyCellSet H', inner ℝ p.1 q ≤ p.2) ∨
        (∀ q ∈ polyCellSet H', p.2 ≤ inner ℝ p.1 q))) →
    ∀ (K_sd : ZHCombMan3)
      (X₀_sd : Finset (Fin K_sd.n))
      (σ_sd : Fin K_sd.n → ℤ)
      (V_bdry_split : Finset (Fin (K_sd.n + X₀_sd.card)))
      (C_sd : Finset (Fin K_sd.n))
      (ε_star : ℤ)
      (ε_col : ℝ)
      (rimHalfOf : Finset (Fin (K_sd.n + X₀_sd.card)) →
        Finset (Fin (K_sd.n + X₀_sd.card)) → List (Finset (Fin (K_sd.n + X₀_sd.card))))
      (cycLidOf : Fin (K_sd.n + X₀_sd.card) →
        List (Fin (fc1cSdCard (fc1s1BuildSplitMan K_sd X₀_sd σ_sd)))),
      (ε_star = -1 ∨ ε_star = 1) →
      ε_col ∈ Set.Ioc (0 : ℝ) (1 / 8) →
      Cut2SHIntOppLidAndRimSpec K_sd X₀_sd σ_sd V_bdry_split C_sd ε_star rimHalfOf cycLidOf →
      ∃ B_cup : ((Fin (K_sd.n + X₀_sd.card) → ℝ) × ℝ) → (Fin (K_sd.n + X₀_sd.card) → ℝ),
        Cut2SHDualCupMapSpec K_sd X₀_sd σ_sd V_bdry_split C_sd ε_star ε_col B_cup :=
by
  intro hDiskParam _hHomBdry hOcSplit
    K_sd X₀_sd σ_sd V_bdry_split C_sd ε_star ε_col rimHalfOf cycLidOf
    _hε_star hε_col hLidRim
  let M_n := K_sd.n + X₀_sd.card
  let M_split := fc1s1BuildSplitMan K_sd X₀_sd σ_sd
  let emb_neg := fc1s1EmbNeg K_sd X₀_sd
  let emb_pos := fc1s1EmbPos K_sd X₀_sd
  let emb_side := if ε_star = 1 then emb_pos else emb_neg
  let emb_opp := if ε_star = 1 then emb_neg else emb_pos
  let X_opp := X₀_sd.image emb_opp
  let X_side := X₀_sd.image emb_side
  let C_opp := C_sd.image emb_opp
  let tris_C_opp := ((fc1SurfTris K_sd X₀_sd).filter (fun f => decide (f ⊆ C_sd))).map
    (fun f => f.image emb_opp)
  let S_C_opp := surf2Carrier M_n tris_C_opp
  let V_act := (C_opp \ V_bdry_split).filter (fun u => decide (∃ f' ∈ tris_C_opp, u ∈ f'))
  let D_dom := {z : Fin M_n → ℝ | z ∈ S_C_opp ∧ ∃ u ∈ V_act, ∀ v ∈ C_opp, z v ≤ z u}
  let L_bary := cut2shWeightedBaryMap M_split X_opp ε_col

  obtain ⟨hC_sub, hInj_opp, _hDisj_opp_side, _hNodup_tris, _hNodup_tets,
      hTets_spec, hTris_spec, hDom_sub, hSector_ex, hLid_disk, hLid_flags,
      hRim_walk, _hBdry_cov⟩ := id hLidRim

  have hCopp_sub_Xopp : C_opp ⊆ X_opp := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
    exact Finset.mem_image_of_mem _ (hC_sub ha)

  have hVact_mem : ∀ u ∈ V_act, u ∈ C_opp ∧ u ∉ V_bdry_split :=
    fun u hu => Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1

  have hVact_in_Xopp : ∀ u ∈ V_act, u ∈ X_opp :=
    fun u hu => hCopp_sub_Xopp (hVact_mem u hu).1

  have hS1_all : ∀ u ∈ V_act,
      ∃ (sqTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (Φ : ℝ × ℝ → (Fin (fc1cSdCard M_split) → ℝ))
        (wArcOf : ℕ → ℕ → Bool → ℝ → ℝ × ℝ),
        IsSquareTri2 sqTris ∧
        ContinuousOn Φ (closedSquare2 1) ∧
        Set.InjOn Φ (closedSquare2 1) ∧
        Φ '' (closedSquare2 1) = surf2Carrier (fc1cSdCard M_split) (cut2shLidTris M_split X_opp u) ∧
        (∀ T ∈ sqTris,
          (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin (fc1cSdCard M_split) → ℝ), Set.EqOn Φ A (triHull2D T)) ∧
          (∃ f ∈ cut2shLidTris M_split X_opp u,
            Φ '' (triHull2D T) ⊆ simplexCarrier (fc1cSdCard M_split) f)) ∧
        (∀ p ∈ closedSquare2 1,
          Φ p ∈ surf2BdryCarrier (fc1cSdCard M_split) (cut2shLidTris M_split X_opp u) ↔
            max (|p.1|) (|p.2|) = 1) ∧
        (∀ (k_start n : ℕ) (b_fwd : Bool),
          1 ≤ n → n < (cycLidOf u).length → k_start + n ≤ (cycLidOf u).length →
          Cut2SHPerimArcSpec (fc1cSdCard M_split) (cycLidOf u) Φ k_start n b_fwd
            (wArcOf k_start n b_fwd)) :=
    fun u hu =>
      cut2sh_disk2_perim_arc_pa_reparam hDiskParam
        (fc1cSdCard M_split) (cut2shLidTris M_split X_opp u) (cycLidOf u)
        (hLid_disk u hu).1 (hLid_disk u hu).2

  let sqTris_of : Fin M_n → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := fun u =>
    if hu : u ∈ V_act then Classical.choose (hS1_all u hu) else []
  let Φ_of : Fin M_n → ℝ × ℝ → (Fin (fc1cSdCard M_split) → ℝ) := fun u =>
    if hu : u ∈ V_act then Classical.choose (Classical.choose_spec (hS1_all u hu)) else fun _ => 0
  let wArcOf_of : Fin M_n → ℕ → ℕ → Bool → ℝ → ℝ × ℝ := fun u =>
    if hu : u ∈ V_act then
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hS1_all u hu)))
    else fun _ _ _ _ => (0, 0)

  have hS1_of : ∀ u (hu : u ∈ V_act),
      IsSquareTri2 (sqTris_of u) ∧
      ContinuousOn (Φ_of u) (closedSquare2 1) ∧
      Set.InjOn (Φ_of u) (closedSquare2 1) ∧
      (Φ_of u) '' (closedSquare2 1) =
        surf2Carrier (fc1cSdCard M_split) (cut2shLidTris M_split X_opp u) ∧
      (∀ T ∈ sqTris_of u,
        (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin (fc1cSdCard M_split) → ℝ), Set.EqOn (Φ_of u) A (triHull2D T)) ∧
        (∃ f ∈ cut2shLidTris M_split X_opp u,
          (Φ_of u) '' (triHull2D T) ⊆ simplexCarrier (fc1cSdCard M_split) f)) ∧
      (∀ p ∈ closedSquare2 1,
        Φ_of u p ∈ surf2BdryCarrier (fc1cSdCard M_split) (cut2shLidTris M_split X_opp u) ↔
          max (|p.1|) (|p.2|) = 1) ∧
      (∀ (k_start n : ℕ) (b_fwd : Bool),
        1 ≤ n → n < (cycLidOf u).length → k_start + n ≤ (cycLidOf u).length →
        Cut2SHPerimArcSpec (fc1cSdCard M_split) (cycLidOf u) (Φ_of u) k_start n b_fwd
          (wArcOf_of u k_start n b_fwd)) := by
    intro u hu
    dsimp only [sqTris_of, Φ_of, wArcOf_of]
    rw [dite_cond_eq_true (eq_true hu), dite_cond_eq_true (eq_true hu),
      dite_cond_eq_true (eq_true hu)]
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hS1_all u hu)))

  have hMaps_Φ : ∀ u ∈ V_act,
      Set.MapsTo (Φ_of u) (closedSquare2 1)
        (surf2Carrier (fc1cSdCard M_split) (cut2shLidTris M_split X_opp u)) := by
    intro u hu p hp
    rw [← (hS1_of u hu).2.2.2.1]
    exact Set.mem_image_of_mem _ hp

  have hRim_arc_ex : ∀ u ∈ V_act, ∀ u₁ u₂ : Fin M_n,
      u₁ ≠ u → u₂ ≠ u → u₁ ≠ u₂ →
      ({u, u₁, u₂} : Finset (Fin M_n)) ∈ tris_C_opp →
      ∃ w_arc : ℝ → ℝ × ℝ,
        ContinuousOn w_arc (Set.Icc (0 : ℝ) 1) ∧
        Set.InjOn w_arc (Set.Icc (0 : ℝ) 1) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1,
          w_arc s ∈ closedSquare2 1 ∧ max (|(w_arc s).1|) (|(w_arc s).2|) = 1) ∧
        (∀ (hs_mem : ∀ s ∈ rimHalfOf {u, u₁} {u, u₁, u₂}, s ∈ fc1cSdFinset M_split),
          ∀ s ∈ Set.Icc (0 : ℝ) 1,
          Φ_of u (w_arc s) =
            fc1cInterpChain
              (List.ofFn (fun r : Fin (rimHalfOf {u, u₁} {u, u₁, u₂}).length =>
                (Pi.single
                  (fc1cSdEquiv M_split
                    ⟨(rimHalfOf {u, u₁} {u, u₁, u₂})[r.val]'r.isLt,
                      hs_mem _ (List.getElem_mem r.isLt)⟩)
                  (1 : ℝ) : Fin (fc1cSdCard M_split) → ℝ)))
              s) ∧
        (∃ pts : List ℝ,
          2 ≤ pts.length ∧
          (∀ h0 : 0 < pts.length, pts[0]'h0 = 0) ∧
          (∀ hL : pts.length - 1 < pts.length, pts[pts.length - 1]'hL = 1) ∧
          (∀ (j : ℕ) (hj : j + 1 < pts.length), pts[j]'(Nat.lt_of_succ_lt hj) < pts[j + 1]'hj) ∧
          (∀ (j : ℕ) (hj : j + 1 < pts.length),
            ∃ A_j B_j : ℝ × ℝ,
              ∀ s ∈ Set.Icc (pts[j]'(Nat.lt_of_succ_lt hj)) (pts[j + 1]'hj),
                w_arc s = A_j + s • B_j)) := by
    intro u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf'
    have hWalk_inst := hRim_walk u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf'
    dsimp only at hWalk_inst
    obtain ⟨hrh_len, hrh_idx_ex, hrh_s, hrh_int, hrh_last, _hrh_adj, _hrh_zero⟩ := hWalk_inst
    have hrh_len' :
        2 ≤ (rimHalfOf ({u, u₁} : Finset (Fin M_n)) ({u, u₁, u₂} : Finset (Fin M_n))).length :=
      hrh_len
    have hs_mem₀ : ∀ s ∈ rimHalfOf {u, u₁} {u, u₁, u₂}, s ∈ fc1cSdFinset M_split :=
      fun s hs => (hrh_s s hs).1
    have hcyc3 : 3 ≤ (cycLidOf u).length := (hLid_disk u hu).2.1
    have hcyc_pos : 0 < (cycLidOf u).length := by omega
    obtain ⟨k_start, b_fwd, hk_le, hk_eq⟩ := hrh_idx_ex hcyc_pos hs_mem₀
    have hk_le' :
        k_start +
          ((rimHalfOf ({u, u₁} : Finset (Fin M_n)) ({u, u₁, u₂} : Finset (Fin M_n))).length - 1) ≤
          (cycLidOf u).length := hk_le
    have hn_pos : 1 ≤ (rimHalfOf {u, u₁} {u, u₁, u₂}).length - 1 := by omega
    have hn_lt : (rimHalfOf {u, u₁} {u, u₁, u₂}).length - 1 < (cycLidOf u).length := by
      by_contra h_not_lt
      have hn_eq : (rimHalfOf {u, u₁} {u, u₁, u₂}).length - 1 = (cycLidOf u).length := by omega
      have hk0 : k_start = 0 := by omega
      have h0_lt : 0 < (rimHalfOf {u, u₁} {u, u₁, u₂}).length := by omega
      have hL_lt :
          (rimHalfOf {u, u₁} {u, u₁, u₂}).length - 1 <
            (rimHalfOf {u, u₁} {u, u₁, u₂}).length := by omega
      have heq0 := hk_eq 0 h0_lt
      have heqL := hk_eq ((rimHalfOf {u, u₁} {u, u₁, u₂}).length - 1) hL_lt
      have hidx0 :
          (if b_fwd then k_start + 0
           else k_start + ((rimHalfOf {u, u₁} {u, u₁, u₂}).length - 1 - 0)) %
            (cycLidOf u).length = 0 := by
        cases b_fwd <;> simp [hk0, hn_eq]
      have hidxL :
          (if b_fwd then k_start + ((rimHalfOf {u, u₁} {u, u₁, u₂}).length - 1)
           else k_start +
             ((rimHalfOf {u, u₁} {u, u₁, u₂}).length - 1 -
               ((rimHalfOf {u, u₁} {u, u₁, u₂}).length - 1))) %
            (cycLidOf u).length = 0 := by
        cases b_fwd <;> simp [hk0, hn_eq]
      have hget : ∀ (i j : ℕ) (hi : i < (cycLidOf u).length) (hj : j < (cycLidOf u).length),
          i = j → (cycLidOf u)[i]'hi = (cycLidOf u)[j]'hj := by
        rintro i _ hi hj rfl; rfl
      have heq0' :
          fc1cSdEquiv M_split ⟨(rimHalfOf {u, u₁} {u, u₁, u₂})[0]'h0_lt, _⟩ =
            (cycLidOf u)[0]'hcyc_pos :=
        heq0.trans (hget _ 0 _ hcyc_pos hidx0)
      have heqL' :
          fc1cSdEquiv M_split
              ⟨(rimHalfOf {u, u₁} {u, u₁, u₂})[(rimHalfOf {u, u₁} {u, u₁, u₂}).length - 1]'hL_lt,
                _⟩ =
            (cycLidOf u)[0]'hcyc_pos :=
        heqL.trans (hget _ 0 _ hcyc_pos hidxL)
      have h_sub_eq := (fc1cSdEquiv M_split).injective (heq0'.trans heqL'.symm)
      have hrh_0_eq_L :
          (rimHalfOf {u, u₁} {u, u₁, u₂})[0]'h0_lt =
            (rimHalfOf {u, u₁} {u, u₁, u₂})[(rimHalfOf {u, u₁} {u, u₁, u₂}).length - 1]'hL_lt :=
        congrArg Subtype.val h_sub_eq
      have hint0 : ((rimHalfOf {u, u₁} {u, u₁, u₂})[0]'h0_lt) ∩ X_opp = {u, u₁} :=
        hrh_int 0 (by omega)
      obtain ⟨t₀, _, hf'_sub_t0, hrhL_t0⟩ := hrh_last hL_lt
      have hu2_in_f' : u₂ ∈ ({u, u₁, u₂} : Finset (Fin M_n)) := by simp
      have hu2_Xopp : u₂ ∈ X_opp := hCopp_sub_Xopp ((hTris_spec _ hf').2.1 hu2_in_f')
      have hu2_t0 : u₂ ∈ (zhTetFinset t₀ : Finset (Fin M_n)) := hf'_sub_t0 hu2_in_f'
      have h_eq_t0 :
          (rimHalfOf ({u, u₁} : Finset (Fin M_n)) ({u, u₁, u₂} : Finset (Fin M_n)))[0]'h0_lt =
            (zhTetFinset t₀ : Finset (Fin M_n)) :=
        hrh_0_eq_L.trans hrhL_t0
      have hu2_rh0 : u₂ ∈ (rimHalfOf {u, u₁} {u, u₁, u₂})[0]'h0_lt := by
        rw [h_eq_t0]
        exact hu2_t0
      have hu2_pair : u₂ ∈ ({u, u₁} : Finset (Fin M_n)) := by
        rw [← hint0]
        exact Finset.mem_inter.mpr ⟨hu2_rh0, hu2_Xopp⟩
      simp [hu₂, hu₁₂.symm] at hu2_pair
    obtain ⟨hw_cont, hw_inj, hw_sq, hw_eval, hw_pa⟩ :=
      (hS1_of u hu).2.2.2.2.2.2 k_start ((rimHalfOf {u, u₁} {u, u₁, u₂}).length - 1)
        b_fwd hn_pos hn_lt hk_le'
    refine ⟨wArcOf_of u k_start ((rimHalfOf {u, u₁} {u, u₁, u₂}).length - 1) b_fwd,
      hw_cont, hw_inj, hw_sq, ?_, hw_pa⟩
    intro hs_mem s hs
    rw [hw_eval hcyc_pos s hs]
    congr 1
    refine List.ext_getElem ?_ (fun i hi₁ hi₂ => ?_)
    · simp only [List.length_ofFn]
      omega
    · have hi_rh : i < (rimHalfOf {u, u₁} {u, u₁, u₂}).length := by
        simp only [List.length_ofFn] at hi₂
        exact hi₂
      have heq_i := hk_eq i hi_rh
      exact (List.getElem_ofFn hi₁).trans
        ((congrArg (fun v => (Pi.single v (1 : ℝ) : Fin (fc1cSdCard M_split) → ℝ)) heq_i.symm).trans
          (List.getElem_ofFn hi₂).symm)

  let w_arc_of : Fin M_n → Fin M_n → Fin M_n → ℝ → ℝ × ℝ :=
    fun u u₁ u₂ =>
      if h : u ∈ V_act ∧ u₁ ≠ u ∧ u₂ ≠ u ∧ u₁ ≠ u₂ ∧
          ({u, u₁, u₂} : Finset (Fin M_n)) ∈ tris_C_opp then
        Classical.choose (hRim_arc_ex u h.1 u₁ u₂ h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
      else
        fun _ => (0, 0)

  have hWArc_of : ∀ u ∈ V_act, ∀ u₁ u₂ : Fin M_n,
      u₁ ≠ u → u₂ ≠ u → u₁ ≠ u₂ →
      ({u, u₁, u₂} : Finset (Fin M_n)) ∈ tris_C_opp →
      let rh := rimHalfOf {u, u₁} {u, u₁, u₂}
      ContinuousOn (w_arc_of u u₁ u₂) (Set.Icc (0 : ℝ) 1) ∧
      Set.InjOn (w_arc_of u u₁ u₂) (Set.Icc (0 : ℝ) 1) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        w_arc_of u u₁ u₂ s ∈ closedSquare2 1 ∧
        max (|(w_arc_of u u₁ u₂ s).1|) (|(w_arc_of u u₁ u₂ s).2|) = 1) ∧
      (∀ (hs_mem : ∀ s ∈ rh, s ∈ fc1cSdFinset M_split), ∀ s ∈ Set.Icc (0 : ℝ) 1,
        Φ_of u (w_arc_of u u₁ u₂ s) =
          fc1cInterpChain
            (List.ofFn (fun r : Fin rh.length =>
              (Pi.single
                (fc1cSdEquiv M_split ⟨rh[r.val]'r.isLt, hs_mem _ (List.getElem_mem r.isLt)⟩)
                (1 : ℝ) : Fin (fc1cSdCard M_split) → ℝ)))
            s) ∧
      (∃ pts : List ℝ,
        2 ≤ pts.length ∧
        (∀ h0 : 0 < pts.length, pts[0]'h0 = 0) ∧
        (∀ hL : pts.length - 1 < pts.length, pts[pts.length - 1]'hL = 1) ∧
        (∀ (j : ℕ) (hj : j + 1 < pts.length), pts[j]'(Nat.lt_of_succ_lt hj) < pts[j + 1]'hj) ∧
        (∀ (j : ℕ) (hj : j + 1 < pts.length),
          ∃ A_j B_j : ℝ × ℝ,
            ∀ s ∈ Set.Icc (pts[j]'(Nat.lt_of_succ_lt hj)) (pts[j + 1]'hj),
              w_arc_of u u₁ u₂ s = A_j + s • B_j)) := by
    intro u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf'
    have hcond : u ∈ V_act ∧ u₁ ≠ u ∧ u₂ ≠ u ∧ u₁ ≠ u₂ ∧
        ({u, u₁, u₂} : Finset (Fin M_n)) ∈ tris_C_opp :=
      ⟨hu, hu₁, hu₂, hu₁₂, hf'⟩
    dsimp only [w_arc_of]
    rw [dite_cond_eq_true (eq_true hcond)]
    exact Classical.choose_spec (hRim_arc_ex u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf')

  let Ψ_lid_of : Fin M_n → ℝ × ℝ → (Fin M_n → ℝ) :=
    fun u p => L_bary (Φ_of u p)
  let B_cup := cut2shBuildCupMap K_sd X₀_sd σ_sd V_bdry_split C_sd ε_star ε_col
    rimHalfOf Ψ_lid_of w_arc_of

  have hS2_of : ∀ u ∈ V_act, ∀ u₁ u₂ : Fin M_n,
      u₁ ≠ u → u₂ ≠ u → u₁ ≠ u₂ →
      ({u, u₁, u₂} : Finset (Fin M_n)) ∈ tris_C_opp →
      let F := cut2shSectorPrismEval X_opp ε_col u u₁ u₂ (rimHalfOf {u, u₁} {u, u₁, u₂})
        (Ψ_lid_of u) (w_arc_of u u₁ u₂)
      ContinuousOn F (pecsStdTriPrism3 0 1) ∧
      ∃ cells_P : List PolyCell3,
        IsPolyCellPartition (pecsStdTriPrism3 0 1) cells_P ∧
        ∀ P ∈ cells_P,
          (∃ A_P : R3 →ᵃ[ℝ] (Fin M_n → ℝ), Set.EqOn F A_P (polyCellSet P)) ∧
          (∃ t'_P ∈ M_split.tets,
            u ∈ zhTetFinset t'_P ∧
            (∀ x ∈ polyCellSet P, F x ∈ zhSimplexCarrier M_n (zhTetFinset t'_P))) := by
    intro u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf'
    have hf'_sub_Xopp : ({u, u₁, u₂} : Finset (Fin M_n)) ⊆ X_opp :=
      Finset.Subset.trans (hTris_spec _ hf').2.1 hCopp_sub_Xopp
    have hu_X : u ∈ X_opp := hf'_sub_Xopp (by simp)
    have hu1_X : u₁ ∈ X_opp := hf'_sub_Xopp (by simp)
    have hu2_X : u₂ ∈ X_opp := hf'_sub_Xopp (by simp)
    obtain ⟨hrh_len, _, hrh_s, _, hrh_last, hrh_adj, _⟩ :=
      hRim_walk u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf'
    obtain ⟨_, _, hw_sq, hw_eval, hw_pa⟩ := hWArc_of u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf'
    exact cut2sh_sector_prism_pa_partition_and_tets hOcSplit M_split X_opp ε_col
      u u₁ u₂ (rimHalfOf {u, u₁} {u, u₁, u₂}) (sqTris_of u) (Φ_of u) (w_arc_of u u₁ u₂)
      hε_col hu_X hu1_X hu2_X hu₁ hu₂ hu₁₂ hrh_len hrh_s hrh_last hrh_adj
      (hS1_of u hu).1 (hS1_of u hu).2.2.2.2.1 hw_sq hw_eval hw_pa

  have hS3_of : ∀ u ∈ V_act,
      let Lid := cut2shLidTris M_split X_opp u
      Set.InjOn L_bary (surf2Carrier (fc1cSdCard M_split) Lid) ∧
      (∀ y ∈ surf2Carrier (fc1cSdCard M_split) Lid,
        (∑ v ∈ X_opp, (L_bary y) v) = 1 - ε_col ∧
        (∑ v ∈ X_side, (L_bary y) v) = 0 ∧
        7 / 24 ≤ (L_bary y) u ∧
        (∀ j : Fin M_n, (L_bary y) j ≤ (L_bary y) u)) ∧
      (∀ y ∈ surf2Carrier (fc1cSdCard M_split) Lid,
        y ∉ surf2BdryCarrier (fc1cSdCard M_split) Lid →
        (∀ v ∈ X_opp, v ≠ u → (L_bary y) v < (L_bary y) u) ∧
        (∀ v₁ ∈ X_opp, ∀ v₂ ∈ X_opp, v₁ ≠ u → v₂ ≠ u → v₁ ≠ v₂ →
          2 * (L_bary y) v₁ + (L_bary y) v₂ < 1 - ε_col)) ∧
      (∀ (u₁ u₂ : Fin M_n) (rh : List (Finset (Fin M_n)))
         (Φ : ℝ × ℝ → (Fin (fc1cSdCard M_split) → ℝ)) (w_arc : ℝ → ℝ × ℝ),
        u₁ ∈ X_opp → u₂ ∈ X_opp → u₁ ≠ u → u₂ ≠ u → u₁ ≠ u₂ →
        2 ≤ rh.length →
        (∀ s ∈ rh, s ∈ fc1cSdFinset M_split ∧ ({u, u₁} : Finset (Fin M_n)) ⊆ s ∧
          (s \ X_opp).Nonempty) →
        (∀ hL : rh.length - 1 < rh.length,
          ∃ t₀ ∈ M_split.tets, ({u, u₁, u₂} : Finset (Fin M_n)) ⊆ zhTetFinset t₀ ∧
            rh[rh.length - 1]'hL = zhTetFinset t₀) →
        Set.MapsTo Φ (closedSquare2 1) (surf2Carrier (fc1cSdCard M_split) Lid) →
        (∀ s ∈ Set.Icc (0 : ℝ) 1, w_arc s ∈ closedSquare2 1) →
        ∀ x ∈ pecsStdTriPrism3 0 1,
          let z := cut2shSectorPrismEval X_opp ε_col u u₁ u₂ rh (fun p => L_bary (Φ p)) w_arc x
          (∑ v ∈ X_opp, z v) = 1 - ε_col * x 2 ∧
          (∑ v ∈ X_side, z v) = 0 ∧
          7 / 24 ≤ z u ∧
          (∀ j : Fin M_n, z j ≤ z u)) :=
    fun u hu =>
      cut2sh_weighted_bary_lid_inj_and_sep M_split X_opp X_side ε_col u
        hTets_spec hε_col (hVact_in_Xopp u hu) (hLid_flags u hu)

  obtain ⟨hCont_Bcup, hZero_Bcup, hEval_Bcup⟩ :=
    cut2sh_sector_seam_agreement_and_cont K_sd X₀_sd σ_sd V_bdry_split C_sd ε_star ε_col
      rimHalfOf cycLidOf Φ_of w_arc_of hLidRim
      (fun u hu => (hS1_of u hu).2.2.1)
      (fun u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf' =>
        ⟨fun s hs => ((hWArc_of u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf').2.2.1 s hs).1,
         (hWArc_of u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf').2.2.2.1,
         (hS2_of u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf').1⟩)

  have hSecPrismProps : ∀ u ∈ V_act, ∀ u₁ u₂ : Fin M_n,
      u₁ ≠ u → u₂ ≠ u → u₁ ≠ u₂ →
      ({u, u₁, u₂} : Finset (Fin M_n)) ∈ tris_C_opp →
      ∀ x ∈ pecsStdTriPrism3 0 1,
        let z_sec := cut2shSectorPrismEval X_opp ε_col u u₁ u₂
          (rimHalfOf {u, u₁} {u, u₁, u₂}) (Ψ_lid_of u) (w_arc_of u u₁ u₂) x
        (∑ v ∈ X_opp, z_sec v) = 1 - ε_col * x 2 ∧
        (∑ v ∈ X_side, z_sec v) = 0 ∧
        7 / 24 ≤ z_sec u ∧
        (∀ j : Fin M_n, z_sec j ≤ z_sec u) := by
    intro u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf' x hx
    have hf'_sub_Xopp : ({u, u₁, u₂} : Finset (Fin M_n)) ⊆ X_opp :=
      Finset.Subset.trans (hTris_spec _ hf').2.1 hCopp_sub_Xopp
    obtain ⟨hrh_len, _, hrh_s, _, hrh_last, _, _⟩ :=
      hRim_walk u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf'
    exact (hS3_of u hu).2.2.2 u₁ u₂ (rimHalfOf {u, u₁} {u, u₁, u₂}) (Φ_of u) (w_arc_of u u₁ u₂)
      (hf'_sub_Xopp (by simp)) (hf'_sub_Xopp (by simp)) hu₁ hu₂ hu₁₂
      hrh_len hrh_s hrh_last (hMaps_Φ u hu)
      (fun s hs => ((hWArc_of u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf').2.2.1 s hs).1)
      x hx

  have hInj_Bcup : Set.InjOn B_cup (D_dom ×ˢ Set.Icc (0 : ℝ) 1) :=
    cut2sh_dual_cup_global_inj K_sd X₀_sd σ_sd V_bdry_split C_sd ε_star ε_col
      rimHalfOf cycLidOf Φ_of w_arc_of B_cup hε_col hLidRim
      (fun u hu =>
        ⟨(hS1_of u hu).2.2.1,
         hMaps_Φ u hu,
         (hS1_of u hu).2.2.2.2.2.1,
         (hS3_of u hu).1,
         (hS3_of u hu).2.2.1⟩)
      (fun u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf' =>
        ⟨(hWArc_of u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf').2.1,
         (hWArc_of u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf').2.2.1,
         (hWArc_of u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf').2.2.2.1,
         fun x hx =>
           ⟨hEval_Bcup u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf' x hx,
            (hSecPrismProps u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf' x hx).1,
            (hSecPrismProps u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf' x hx).2.2.2⟩⟩)

  refine ⟨B_cup, ?_, hCont_Bcup, hInj_Bcup, hZero_Bcup, ?_, ?_⟩
  · rintro z ⟨hz_S, hz_sum_lt⟩
    exact ⟨hz_S, hDom_sub z hz_S hz_sum_lt⟩
  · rintro z ⟨hz_S, ⟨u, hu, hz_max⟩⟩ τ hτ
    obtain ⟨u₁, u₂, hu₁, hu₂, hu₁₂, hf', hz_simp, hz₂₁, hz₁₀⟩ :=
      hSector_ex u hu z hz_S hz_max
    change Fin M_n → ℝ at z
    change Fin M_n at u u₁ u₂
    change (u₁ : Fin M_n) ≠ u at hu₁
    change (u₂ : Fin M_n) ≠ u at hu₂
    change (u₁ : Fin M_n) ≠ u₂ at hu₁₂
    change z ∈ simplexCarrier M_n {u, u₁, u₂} at hz_simp
    rcases hz_simp with ⟨hz_nonneg, hz_sum, hz_supp⟩
    have hu_not : u ∉ ({u₁, u₂} : Finset (Fin M_n)) := by simp [hu₁.symm, hu₂.symm]
    have hu1_not : u₁ ∉ ({u₂} : Finset (Fin M_n)) := by simp [hu₁₂]
    have hz_sum3 : z u + z u₁ + z u₂ = 1 := by
      have h_eq : ∑ i ∈ ({u, u₁, u₂} : Finset (Fin M_n)), z i = ∑ i : Fin M_n, z i :=
        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hz_supp i hi)
      rw [Finset.sum_insert hu_not, Finset.sum_insert hu1_not, Finset.sum_singleton, hz_sum] at h_eq
      linarith
    let x : R3 := BraidClosure.mkR3 (2 * (z u₁ - z u₂)) (3 * z u₂) τ
    have hx0 : x 0 = 2 * (z u₁ - z u₂) := by simp [x, BraidClosure.mkR3]
    have hx1 : x 1 = 3 * z u₂ := by simp [x, BraidClosure.mkR3]
    have hx2 : x 2 = τ := by simp [x, BraidClosure.mkR3]
    have hx_prism : x ∈ pecsStdTriPrism3 0 1 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hx0]; linarith
      · rw [hx1]; linarith [hz_nonneg u₂]
      · rw [hx0, hx1]; linarith
      · rw [hx2]; exact hτ.1
      · rw [hx2]; exact hτ.2
    have hcard2 : ({u, u₁} : Finset (Fin M_n)).card = 2 := Finset.card_pair hu₁.symm
    have hcard3 : ({u, u₁, u₂} : Finset (Fin M_n)).card = 3 := by
      simp [hu₁.symm, hu₂.symm, hu₁₂]
    have hz_recon :
        (1 - x 0 - x 1) • (Pi.single u (1 : ℝ) : Fin M_n → ℝ) +
        x 0 • simpBarycenter M_n {u, u₁} +
        x 1 • simpBarycenter M_n {u, u₁, u₂} = z := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter, hcard2, hcard3, hx0, hx1]
      by_cases hju : j = u
      · subst hju; simp; linarith
      · by_cases hju1 : j = u₁
        · subst hju1; simp [hju]; ring
        · by_cases hju2 : j = u₂
          · subst hju2; simp [hju, hju1]; ring
          · have hj_not : j ∉ ({u, u₁, u₂} : Finset (Fin M_n)) := by simp [hju, hju1, hju2]
            rw [hz_supp j hj_not]
            simp [hju, hju1, hju2]
    have hB_eq : B_cup (z, τ) =
        cut2shSectorPrismEval X_opp ε_col u u₁ u₂ (rimHalfOf {u, u₁} {u, u₁, u₂})
          (Ψ_lid_of u) (w_arc_of u u₁ u₂) x := by
      have hEval_x :
          B_cup ((1 - x 0 - x 1) • (Pi.single u (1 : ℝ) : Fin M_n → ℝ) +
                 x 0 • simpBarycenter M_n {u, u₁} +
                 x 1 • simpBarycenter M_n {u, u₁, u₂}, x 2) =
            cut2shSectorPrismEval X_opp ε_col u u₁ u₂ (rimHalfOf {u, u₁} {u, u₁, u₂})
              (Ψ_lid_of u) (w_arc_of u u₁ u₂) x :=
        hEval_Bcup u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf' x hx_prism
      rwa [hz_recon, hx2] at hEval_x
    obtain ⟨cells_P, hPart_P, hCells_P⟩ := (hS2_of u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf').2
    have hx_in_union : x ∈ {q : R3 | ∃ P ∈ cells_P, q ∈ polyCellSet P} := by
      rw [← hPart_P.2.2]
      exact hx_prism
    rcases hx_in_union with ⟨P, hP_mem, hx_P⟩
    obtain ⟨_, ⟨t'_P, ht'_P, hu_t'P, hF_t'P⟩⟩ := hCells_P P hP_mem
    have hFx_simp : cut2shSectorPrismEval X_opp ε_col u u₁ u₂ (rimHalfOf {u, u₁} {u, u₁, u₂})
        (Ψ_lid_of u) (w_arc_of u u₁ u₂) x ∈ zhSimplexCarrier M_n (zhTetFinset t'_P) :=
      hF_t'P x hx_P
    obtain ⟨hSum_opp, _, hu_ge, _⟩ :=
      hSecPrismProps u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf' x hx_prism
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hMem_B : B_cup (z, τ) ∈ zhSimplexCarrier M_n (zhTetFinset t'_P) := by
        rw [hB_eq]
        exact hFx_simp
      exact ⟨t'_P, ht'_P, hMem_B⟩
    · rw [hB_eq]
      have hSum_img :
          (∑ v ∈ X_opp, cut2shSectorPrismEval X_opp ε_col u u₁ u₂ (rimHalfOf {u, u₁} {u, u₁, u₂})
            (Ψ_lid_of u) (w_arc_of u u₁ u₂) x v) =
          (∑ a ∈ X₀_sd, cut2shSectorPrismEval X_opp ε_col u u₁ u₂ (rimHalfOf {u, u₁} {u, u₁, u₂})
            (Ψ_lid_of u) (w_arc_of u u₁ u₂) x (emb_opp a)) :=
        Finset.sum_image (fun a₁ _ a₂ _ hEq => hInj_opp hEq)
      exact (hSum_img.symm.trans hSum_opp).trans (by rw [hx2])
    · rw [hB_eq]
      refine Finset.sum_eq_zero (fun a ha => ?_)
      have hDisj_t'P : Disjoint (zhTetFinset t'_P) X_side :=
        (hTets_spec t'_P ht'_P).2.2 ⟨u, Finset.mem_inter.mpr ⟨hu_t'P, hVact_in_Xopp u hu⟩⟩
      have ha_side : emb_side a ∈ X_side := Finset.mem_image_of_mem _ ha
      have ha_not_t'P : emb_side a ∉ zhTetFinset t'_P :=
        fun h_in => Finset.disjoint_left.mp hDisj_t'P h_in ha_side
      exact hFx_simp.2.2 (emb_side a) ha_not_t'P
    · rw [hB_eq]
      rcases Finset.mem_image.mp (hVact_mem u hu).1 with ⟨a, ha_C, ha_eq⟩
      have ha_eq_raw :
          (if ε_star = 1 then fc1s1EmbNeg K_sd X₀_sd else fc1s1EmbPos K_sd X₀_sd) a = u := ha_eq
      have hu_pos :
          0 < cut2shSectorPrismEval X_opp ε_col u u₁ u₂ (rimHalfOf {u, u₁} {u, u₁, u₂})
            (Ψ_lid_of u) (w_arc_of u u₁ u₂) x u := by
        linarith
      refine ⟨a, ha_C, ?_, ?_⟩
      · rw [ha_eq_raw]
        exact (hVact_mem u hu).2
      · rw [ha_eq_raw]
        exact hu_pos
  · intro u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf'
    change Fin M_n at u₁ u₂
    obtain ⟨cells_P, hPart_P, hCells_P⟩ := (hS2_of u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf').2
    refine ⟨cells_P, hPart_P, fun P hP => ?_⟩
    obtain ⟨⟨A_P, hEq_AP⟩, ⟨t'_P, ht'_P, hu_t'P, hF_t'P⟩⟩ := hCells_P P hP
    have hP_sub : polyCellSet P ⊆ pecsStdTriPrism3 0 1 := by
      intro x hx
      rw [hPart_P.2.2]
      exact ⟨P, hP, hx⟩
    refine ⟨⟨A_P, fun x hx => ?_⟩, ⟨t'_P, ht'_P, hu_t'P, fun x hx => ?_⟩⟩
    · exact (hEval_Bcup u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf' x (hP_sub hx)).trans (hEq_AP hx)
    · have hEq_x :
          B_cup ((1 - x 0 - x 1) • (Pi.single u (1 : ℝ) : Fin M_n → ℝ) +
                 x 0 • simpBarycenter M_n {u, u₁} +
                 x 1 • simpBarycenter M_n {u, u₁, u₂}, x 2) =
            cut2shSectorPrismEval X_opp ε_col u u₁ u₂ (rimHalfOf {u, u₁} {u, u₁, u₂})
              (Ψ_lid_of u) (w_arc_of u u₁ u₂) x :=
        hEval_Bcup u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf' x (hP_sub hx)
      have hMem_x :
          cut2shSectorPrismEval X_opp ε_col u u₁ u₂ (rimHalfOf {u, u₁} {u, u₁, u₂})
              (Ψ_lid_of u) (w_arc_of u u₁ u₂) x ∈
            zhSimplexCarrier M_n (zhTetFinset t'_P) :=
        hF_t'P x hx
      rw [← hEq_x] at hMem_x
      exact hMem_x


theorem cut2sh_annulus_gluing_and_ebox_cells : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (r₃ c₁ : ℝ)
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₀ : Finset (Fin K.n))
      (ψ_K : (Fin K.n → ℝ) → AddCircle (1 : ℝ))
      (K_sd : ZHCombMan3)
      (π_sd : (Fin K_sd.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (X₀_sd : Finset (Fin K_sd.n))
      (σ_sd : Fin K_sd.n → ℤ)
      (C_sd_of : Finset (Fin K.n) → Finset (Fin K_sd.n))
      (V_bdry_split : Finset (Fin (K_sd.n + X₀_sd.card)))
      (C_star : Finset (Fin K.n))
      (ε_star : ℤ)
      (α_mid α₂ η_col : ℝ)
      (E_plus : R3 → (Fin (K_sd.n + X₀_sd.card) → ℝ))
      (cells_core : List PolyCell3)
      (B_cup : ((Fin (K_sd.n + X₀_sd.card) → ℝ) × ℝ) → (Fin (K_sd.n + X₀_sd.card) → ℝ)),
      FC1SCPushShellGeomSpec α_mid α₂ →
      Cut2SHSplitAndRetractSpec W₁₁ t₀ X₁ r₃ c₁ K ι_K X₀ ψ_K
        K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split →
      Cut2SHPushedCoreSpec W₁₁ t₀ X₁ r₃ K ι_K X₀
        K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split
        C_star ε_star α_mid α₂ η_col E_plus cells_core →
      Cut2SHDualCupMapSpec K_sd X₀_sd σ_sd V_bdry_split (C_sd_of C_star) ε_star
        (min (1 / 8) η_col) B_cup →
      ∃ (E_box : R3 → (Fin K.n → ℝ)) (cells_E : List PolyCell3),
        let S_all := surf2Carrier K.n (fc1SurfTris K X₀)
        let S_Cstar := surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C_star)))
        let π_split := fc1s1SplitPi K_sd X₀_sd
        let emb_opp := if ε_star = 1 then fc1s1EmbNeg K_sd X₀_sd else fc1s1EmbPos K_sd X₀_sd
        ContinuousOn E_box (closedCube3 1) ∧
        Set.InjOn E_box (closedCube3 1) ∧
        E_box '' closedCube3 1 ⊆ K.carrier \ K.bdryCarrier ∧
        Disjoint (ι_K '' (E_box '' closedCube3 1))
          (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_mid) ∧
        IsPolyCellPartition (closedCube3 1) cells_E ∧
        (∀ H ∈ cells_E,
          (∃ A_H : R3 →ᵃ[ℝ] (Fin K.n → ℝ), Set.EqOn E_box A_H (polyCellSet H)) ∧
          (∃ t ∈ K.tets, E_box '' polyCellSet H ⊆ zhSimplexCarrier K.n (zhTetFinset t))) ∧
        (∀ q ∈ closedCube3 1, E_box q ∈ S_all ↔ max (|q 0|) (|q 1|) = 3 / 4) ∧
        (∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) = 3 / 4 → E_box q ∈ S_Cstar) ∧
        ¬ IsZHNullhomotopicLoopIn S_Cstar (fun s => E_box ((3 / 4 : ℝ) • zhSqRim s)) ∧
        (∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) ≤ 3 / 4 →
          E_box q = π_sd (π_split (E_plus
            (BraidClosure.mkR3 ((4 / 3 : ℝ) * q 0) ((4 / 3 : ℝ) * q 1) (q 2))))) ∧
        (∀ q ∈ closedCube3 1, 3 / 4 < max (|q 0|) (|q 1|) →
          ∃ z ∈ (fc1s1BuildSplitMan K_sd X₀_sd σ_sd).carrier,
            E_box q = π_sd (π_split z) ∧
            π_split z ∉ surf2Carrier K_sd.n (fc1SurfTris K_sd X₀_sd) ∧
            ∃ a ∈ X₀_sd, 0 < z (emb_opp a)) :=
by
  intro W₁₁ t₀ X₁ r₃ c₁ K ι_K X₀ ψ_K K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split
    C_star ε_star α_mid α₂ η_col E_plus cells_core B_cup
    hPushGeom hSplit hCore hCup
  have hOcSplit := hPushGeom.2.2.2.2.2.2.2.2.1
  clear hPushGeom
  
  have hPillar1 :
      let C_out : Set R3 := {q : R3 | q ∈ closedCube3 1 ∧ 3 / 4 ≤ max (|q 0|) (|q 1|)}
      let q_rim : R3 → R3 := fun q =>
        let rim := ssbccpRhoSym2D ((4 / 3 : ℝ) * q 0) ((4 / 3 : ℝ) * q 1)
        BraidClosure.mkR3 rim.1 rim.2 (q 2)
      (∀ q ∈ C_out, q_rim q ∈ closedCube3 1 ∧ max (|(q_rim q) 0|) (|(q_rim q) 1|) = 1) ∧
      (∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) = 3 / 4 →
        q_rim q = BraidClosure.mkR3 ((4 / 3 : ℝ) * q 0) ((4 / 3 : ℝ) * q 1) (q 2)) ∧
      (∀ q ∈ C_out,
        ssbccpISym2D ((4 / 3 : ℝ) * max (|q 0|) (|q 1|))
          (ssbccpRhoSym2D ((4 / 3 : ℝ) * q 0) ((4 / 3 : ℝ) * q 1)) =
          ((4 / 3 : ℝ) * q 0, (4 / 3 : ℝ) * q 1)) ∧
      ContinuousOn q_rim C_out ∧
      (∃ chambers : List (PolyCell3 × (R3 →ᵃ[ℝ] R3) × (R3 →ᵃ[ℝ] ℝ)),
        (∀ c ∈ chambers, polyCellSet c.1 ⊆ C_out ∧
          (∀ q ∈ polyCellSet c.1,
            q_rim q = c.2.1 q ∧ 4 * max (|q 0|) (|q 1|) - 3 = c.2.2 q)) ∧
        (∀ q ∈ C_out, ∃ c ∈ chambers, q ∈ polyCellSet c.1)) ∧
      (∃ pullbackCell : (R3 →ᵃ[ℝ] R3) → PolyCell3 → PolyCell3,
        ∀ (M : R3 →ᵃ[ℝ] R3) (H : PolyCell3),
          polyCellSet (pullbackCell M H) = M ⁻¹' polyCellSet H) ∧
      (∀ (n_tgt : ℕ) (tets : List (Fin n_tgt × Fin n_tgt × Fin n_tgt × Fin n_tgt))
         (E : R3 → (Fin n_tgt → ℝ))
         (pieces : List (PolyCell3 × (R3 →ᵃ[ℝ] (Fin n_tgt → ℝ)) ×
           (Fin n_tgt × Fin n_tgt × Fin n_tgt × Fin n_tgt))),
        (∀ pc ∈ pieces, pc.2.2 ∈ tets ∧
          Set.EqOn E pc.2.1 (polyCellSet pc.1) ∧
          E '' polyCellSet pc.1 ⊆ zhSimplexCarrier n_tgt (zhTetFinset pc.2.2)) →
        (∀ q ∈ closedCube3 1, ∃ pc ∈ pieces, q ∈ polyCellSet pc.1) →
        ∃ cells_E : List PolyCell3,
          IsPolyCellPartition (closedCube3 1) cells_E ∧
          ∀ H ∈ cells_E,
            (∃ A_H : R3 →ᵃ[ℝ] (Fin n_tgt → ℝ), Set.EqOn E A_H (polyCellSet H)) ∧
            (∃ t ∈ tets, E '' polyCellSet H ⊆ zhSimplexCarrier n_tgt (zhTetFinset t))) := by
    clear W₁₁ t₀ X₁ r₃ c₁ K ι_K X₀ ψ_K K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split
      C_star ε_star α_mid α₂ η_col E_plus cells_core B_cup hSplit hCore hCup
    intro C_out q_rim
    have hInnerMk : ∀ (a b c : ℝ) (q : R3),
        inner ℝ (BraidClosure.mkR3 a b c) q = a * q 0 + b * q 1 + c * q 2 := by
      intro a b c q
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [BraidClosure.mkR3]
      ring
    have hMkCoord : ∀ a b c : ℝ,
        (BraidClosure.mkR3 a b c) 0 = a ∧
        (BraidClosure.mkR3 a b c) 1 = b ∧
        (BraidClosure.mkR3 a b c) 2 = c := by
      intro a b c
      exact ⟨by simp [BraidClosure.mkR3], by simp [BraidClosure.mkR3], by simp [BraidClosure.mkR3]⟩
    let pullbackHalfspace : (R3 →ᵃ[ℝ] R3) → (R3 × ℝ) → (R3 × ℝ) :=
      fun M p => (LinearMap.adjoint M.linear p.1, p.2 - inner ℝ p.1 (M 0))
    let pullbackCell : (R3 →ᵃ[ℝ] R3) → PolyCell3 → PolyCell3 :=
      fun M H => H.map (pullbackHalfspace M)
    have hPull : ∀ (M : R3 →ᵃ[ℝ] R3) (H : PolyCell3),
        polyCellSet (pullbackCell M H) = M ⁻¹' polyCellSet H := by
      intro M H
      ext q
      simp only [polyCellSet, pullbackCell, Set.mem_setOf_eq, Set.mem_preimage, List.mem_map,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, pullbackHalfspace]
      have hMq : M q = M.linear q + M 0 := by
        simpa [vadd_eq_add] using M.map_vadd (0 : R3) q
      refine forall_congr' fun p => forall_congr' fun _ => ?_
      rw [LinearMap.adjoint_inner_left, hMq, inner_add_right]
      constructor <;> intro h <;> linarith
    have hEtaZero : ∀ r : ℝ, 1 ≤ r → ssbccpEtaSym r 0 = 0 := by
      intro r hr
      simp only [ssbccpEtaSym, le_refl, ↓reduceIte]
      have h1 : (0 : ℝ) / 2 = 0 := by norm_num
      rw [h1, max_eq_left_iff]
      linarith
    have hEtaOdd : ∀ (r y : ℝ), 1 ≤ r → ssbccpEtaSym r (-y) = - ssbccpEtaSym r y := by
      intro r y hr
      rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
      · have hny_pos : 0 < -y := by linarith
        have h1 : ¬ (0 ≤ y) := by linarith
        have h2 : 0 ≤ -y := le_of_lt hny_pos
        simp only [ssbccpEtaSym, h1, h2, ↓reduceIte]
        rcases le_total ((-y) / 2) (-y - (r - 1)) with hle | hle
        · rw [max_eq_right hle, min_eq_right (by linarith)]
          ring
        · rw [max_eq_left hle, min_eq_left (by linarith)]
          ring
      · simp [hEtaZero r hr]
      · have h1 : 0 ≤ y := le_of_lt hy_pos
        have h2 : ¬ (0 ≤ -y) := by linarith
        simp only [ssbccpEtaSym, h1, h2, ↓reduceIte]
        rcases le_total (y / 2) (y - (r - 1)) with hle | hle
        · rw [max_eq_right hle, min_eq_right (by linarith)]
          ring
        · rw [max_eq_left hle, min_eq_left (by linarith)]
          ring
    have hEtaNonnegSpec : ∀ (r y : ℝ), 1 ≤ r → r ≤ 4 / 3 → 0 ≤ y → y ≤ r →
        0 ≤ ssbccpEtaSym r y ∧ ssbccpEtaSym r y ≤ 1 ∧ (ssbccpEtaSym r y = 1 ↔ y = r) := by
      intro r y hr1 hr43 hy0 hyr
      simp only [ssbccpEtaSym, hy0, ↓reduceIte]
      have h0 : 0 ≤ max (y / 2) (y - (r - 1)) := le_trans (by linarith) (le_max_left _ _)
      have h1 : max (y / 2) (y - (r - 1)) ≤ 1 := max_le (by linarith) (by linarith)
      refine ⟨h0, h1, ?_⟩
      constructor
      · intro hEq
        rcases max_choice (y / 2) (y - (r - 1)) with hL | hR
        · linarith
        · linarith
      · intro hy_eq
        subst hy_eq
        rw [max_eq_right (by linarith)]
        ring
    have hEtaSpec : ∀ (r y : ℝ), 1 ≤ r → r ≤ 4 / 3 → |y| ≤ r →
        |ssbccpEtaSym r y| ≤ 1 ∧
        (ssbccpEtaSym r y = 1 ↔ y = r) ∧
        (ssbccpEtaSym r y = -1 ↔ y = -r) := by
      intro r y hr1 hr43 hy
      rcases abs_le.mp hy with ⟨hylo, hyhi⟩
      rcases le_or_gt 0 y with hy0 | hyn
      · obtain ⟨h0, h1, hEq1⟩ := hEtaNonnegSpec r y hr1 hr43 hy0 hyhi
        refine ⟨abs_le.mpr ⟨by linarith, h1⟩, hEq1, ?_⟩
        constructor
        · intro hm1; linarith
        · intro hmr; linarith
      · have hny0 : 0 ≤ -y := by linarith
        have hnyhi : -y ≤ r := by linarith
        obtain ⟨h0, h1, hEq1⟩ := hEtaNonnegSpec r (-y) hr1 hr43 hny0 hnyhi
        have hodd : ssbccpEtaSym r y = - ssbccpEtaSym r (-y) := by
          have h := hEtaOdd r (-y) hr1
          rw [neg_neg] at h
          exact h
        rw [hodd]
        refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_, ?_⟩
        · constructor
          · intro hp1; linarith
          · intro hpr; linarith
        · constructor
          · intro hm1
            have : ssbccpEtaSym r (-y) = 1 := by linarith
            have := hEq1.mp this
            linarith
          · intro hmr
            have : -y = r := by linarith
            rw [hEq1.mpr this]
    have hYInv : ∀ (r y : ℝ), 1 ≤ r → |y| ≤ r → ssbccpYSym r (ssbccpEtaSym r y) = y := by
      intro r y hr1 hy
      rcases abs_le.mp hy with ⟨hylo, hyhi⟩
      rcases le_or_gt 0 y with hy0 | hyn
      · simp only [ssbccpEtaSym, hy0, ↓reduceIte]
        rcases le_total (y / 2) (y - (r - 1)) with hle | hle
        · rw [max_eq_right hle]
          have hu0 : 0 ≤ y - (r - 1) := by linarith
          simp only [ssbccpYSym, hu0, ↓reduceIte]
          rw [min_eq_right (by linarith)]
          ring
        · rw [max_eq_left hle]
          have hu0 : 0 ≤ y / 2 := by linarith
          simp only [ssbccpYSym, hu0, ↓reduceIte]
          rw [min_eq_left (by linarith)]
          ring
      · have hnhy0 : ¬ (0 ≤ y) := by linarith
        simp only [ssbccpEtaSym, hnhy0, ↓reduceIte]
        have hu_lt : min (y / 2) (y + (r - 1)) < 0 :=
          lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hnu0 : ¬ (0 ≤ min (y / 2) (y + (r - 1))) := by linarith
        simp only [ssbccpYSym, hnu0, ↓reduceIte]
        rcases le_total (y / 2) (y + (r - 1)) with hle | hle
        · rw [min_eq_left hle, max_eq_left (by linarith)]
          ring
        · rw [min_eq_right hle, max_eq_right (by linarith)]
          ring
    have hEtaOne : ∀ y : ℝ, ssbccpEtaSym 1 y = y := by
      intro y
      simp only [ssbccpEtaSym]
      split_ifs with hy
      · rw [max_eq_right (by linarith)]; ring
      · rw [min_eq_right (by linarith)]; ring
    have hRho2D : ∀ x₀ x₁ : ℝ,
        1 ≤ max (|x₀|) (|x₁|) → max (|x₀|) (|x₁|) ≤ 4 / 3 →
        let r := max (|x₀|) (|x₁|)
        let rim := ssbccpRhoSym2D x₀ x₁
        max (|rim.1|) (|rim.2|) = 1 ∧ ssbccpISym2D r rim = (x₀, x₁) := by
      intro x₀ x₁ hr1 hr43
      set r := max (|x₀|) (|x₁|)
      have hx0_abs : |x₀| ≤ r := le_max_left _ _
      have hx1_abs : |x₁| ≤ r := le_max_right _ _
      obtain ⟨hE0_bd, hE0_p1, hE0_m1⟩ := hEtaSpec r x₀ hr1 hr43 hx0_abs
      obtain ⟨hE1_bd, hE1_p1, hE1_m1⟩ := hEtaSpec r x₁ hr1 hr43 hx1_abs
      have hinv0 : ssbccpYSym r (ssbccpEtaSym r x₀) = x₀ := hYInv r x₀ hr1 hx0_abs
      have hinv1 : ssbccpYSym r (ssbccpEtaSym r x₁) = x₁ := hYInv r x₁ hr1 hx1_abs
      dsimp only [ssbccpRhoSym2D]
      change max (|(if x₀ = r then (1, ssbccpEtaSym r x₁)
          else if x₁ = r then (ssbccpEtaSym r x₀, 1)
          else if -x₀ = r then (-1, ssbccpEtaSym r x₁)
          else (ssbccpEtaSym r x₀, -1)).1|)
        (|(if x₀ = r then (1, ssbccpEtaSym r x₁)
          else if x₁ = r then (ssbccpEtaSym r x₀, 1)
          else if -x₀ = r then (-1, ssbccpEtaSym r x₁)
          else (ssbccpEtaSym r x₀, -1)).2|) = 1 ∧
        ssbccpISym2D r (if x₀ = r then (1, ssbccpEtaSym r x₁)
          else if x₁ = r then (ssbccpEtaSym r x₀, 1)
          else if -x₀ = r then (-1, ssbccpEtaSym r x₁)
          else (ssbccpEtaSym r x₀, -1)) = (x₀, x₁)
      split_ifs with hb1 hb2 hb3
      · refine ⟨by simp [max_eq_left hE1_bd], ?_⟩
        simp [ssbccpISym2D, hinv1, hb1]
      · have hne1 : ssbccpEtaSym r x₀ ≠ 1 := fun h => hb1 (hE0_p1.mp h)
        refine ⟨by simp [max_eq_right hE0_bd], ?_⟩
        simp [ssbccpISym2D, hne1, hinv0, hb2]
      · have hne1 : ssbccpEtaSym r x₁ ≠ 1 := fun h => hb2 (hE1_p1.mp h)
        have hx0_eq : -r = x₀ := by linarith
        refine ⟨by simp [max_eq_left hE1_bd], ?_⟩
        simp [ssbccpISym2D, (by norm_num : (-1 : ℝ) ≠ 1), hne1, hinv1, hx0_eq]
      · have hne_p1 : ssbccpEtaSym r x₀ ≠ 1 := fun h => hb1 (hE0_p1.mp h)
        have hne_m1 : ssbccpEtaSym r x₀ ≠ -1 := fun h => hb3 (by linarith [hE0_m1.mp h])
        have hx1_eq : -r = x₁ := by
          rcases max_choice (|x₀|) (|x₁|) with hM0 | hM1
          · have habs0 : |x₀| = r := hM0.symm
            rcases abs_cases x₀ with ⟨h, _⟩ | ⟨h, _⟩
            · exact False.elim (hb1 (by linarith))
            · exact False.elim (hb3 (by linarith))
          · have habs1 : |x₁| = r := hM1.symm
            rcases abs_cases x₁ with ⟨h, _⟩ | ⟨h, _⟩
            · exact False.elim (hb2 (by linarith))
            · linarith
        refine ⟨by simp [max_eq_right hE0_bd], ?_⟩
        simp [ssbccpISym2D, hne_p1, (by norm_num : (-1 : ℝ) ≠ 1), hne_m1, hinv0, hx1_eq]
    have hMaxScale : ∀ (c a b : ℝ), 0 ≤ c → max (|c * a|) (|c * b|) = c * max (|a|) (|b|) := by
      intro c a b hc
      rw [abs_mul, abs_mul, abs_of_nonneg hc, mul_max_of_nonneg _ _ hc]
    have hConj1 : ∀ q ∈ C_out, q_rim q ∈ closedCube3 1 ∧ max (|(q_rim q) 0|) (|(q_rim q) 1|) = 1 := by
      intro q ⟨hq_cube, hq_lo⟩
      have hq_hi : max (|q 0|) (|q 1|) ≤ 1 := max_le (hq_cube 0) (hq_cube 1)
      have hr_eq : max (|(4 / 3 : ℝ) * q 0|) (|(4 / 3 : ℝ) * q 1|) =
          (4 / 3 : ℝ) * max (|q 0|) (|q 1|) := hMaxScale (4 / 3) (q 0) (q 1) (by norm_num)
      have hr1 : 1 ≤ max (|(4 / 3 : ℝ) * q 0|) (|(4 / 3 : ℝ) * q 1|) := by linarith
      have hr43 : max (|(4 / 3 : ℝ) * q 0|) (|(4 / 3 : ℝ) * q 1|) ≤ 4 / 3 := by linarith
      have hR := (hRho2D ((4 / 3 : ℝ) * q 0) ((4 / 3 : ℝ) * q 1) hr1 hr43).1
      set rim := ssbccpRhoSym2D ((4 / 3 : ℝ) * q 0) ((4 / 3 : ℝ) * q 1)
      obtain ⟨hc0, hc1, hc2⟩ := hMkCoord rim.1 rim.2 (q 2)
      have hmax_rim : max (|(q_rim q) 0|) (|(q_rim q) 1|) = 1 := by
        dsimp only [q_rim]
        rw [hc0, hc1]
        exact hR
      refine ⟨?_, hmax_rim⟩
      intro i
      fin_cases i
      · change |(q_rim q) 0| ≤ 1
        exact le_trans (le_max_left _ _) (le_of_eq hmax_rim)
      · change |(q_rim q) 1| ≤ 1
        exact le_trans (le_max_right _ _) (le_of_eq hmax_rim)
      · change |(q_rim q) 2| ≤ 1
        dsimp only [q_rim]; rw [hc2]; exact hq_cube 2
    have hConj2 : ∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) = 3 / 4 →
        q_rim q = BraidClosure.mkR3 ((4 / 3 : ℝ) * q 0) ((4 / 3 : ℝ) * q 1) (q 2) := by
      intro q _ hmax
      set x₀ := (4 / 3 : ℝ) * q 0 with hx₀_def
      set x₁ := (4 / 3 : ℝ) * q 1 with hx₁_def
      have hr : max (|x₀|) (|x₁|) = 1 := by
        rw [hx₀_def, hx₁_def, hMaxScale (4 / 3) (q 0) (q 1) (by norm_num), hmax]
        norm_num
      have hRho1 : ssbccpRhoSym2D x₀ x₁ = (x₀, x₁) := by
        unfold ssbccpRhoSym2D
        rw [hr]
        dsimp only
        split_ifs with hb1 hb2 hb3
        · rw [hEtaOne, hb1]
        · rw [hEtaOne, hb2]
        · rw [hEtaOne]; ext <;> simp <;> linarith
        · rw [hEtaOne]
          have hx1 : x₁ = -1 := by
            rcases max_choice (|x₀|) (|x₁|) with hM0 | hM1
            · have habs : |x₀| = 1 := by rw [← hM0]; exact hr
              rcases eq_or_eq_neg_of_abs_eq habs with hx | hx
              · exact False.elim (hb1 hx)
              · exact False.elim (hb3 (by rw [hx]; norm_num))
            · have habs : |x₁| = 1 := by rw [← hM1]; exact hr
              rcases eq_or_eq_neg_of_abs_eq habs with hx | hx
              · exact False.elim (hb2 hx)
              · exact hx
          rw [hx1]
      dsimp only [q_rim]
      rw [← hx₀_def, ← hx₁_def, hRho1]
    have hConj3 : ∀ q ∈ C_out,
        ssbccpISym2D ((4 / 3 : ℝ) * max (|q 0|) (|q 1|))
          (ssbccpRhoSym2D ((4 / 3 : ℝ) * q 0) ((4 / 3 : ℝ) * q 1)) =
          ((4 / 3 : ℝ) * q 0, (4 / 3 : ℝ) * q 1) := by
      intro q ⟨hq_cube, hq_lo⟩
      have hq_hi : max (|q 0|) (|q 1|) ≤ 1 := max_le (hq_cube 0) (hq_cube 1)
      have hr_eq : max (|(4 / 3 : ℝ) * q 0|) (|(4 / 3 : ℝ) * q 1|) =
          (4 / 3 : ℝ) * max (|q 0|) (|q 1|) := hMaxScale (4 / 3) (q 0) (q 1) (by norm_num)
      have hr1 : 1 ≤ max (|(4 / 3 : ℝ) * q 0|) (|(4 / 3 : ℝ) * q 1|) := by linarith
      have hr43 : max (|(4 / 3 : ℝ) * q 0|) (|(4 / 3 : ℝ) * q 1|) ≤ 4 / 3 := by linarith
      have hI := (hRho2D ((4 / 3 : ℝ) * q 0) ((4 / 3 : ℝ) * q 1) hr1 hr43).2
      rwa [hr_eq] at hI
    let octLin : Bool → ℝ → ℝ → (R3 →ₗ[ℝ] R3) := fun b s₀ s₁ =>
      { toFun := fun u =>
          if b then BraidClosure.mkR3 (s₀ * u 1) (s₁ * u 0) (u 2)
          else BraidClosure.mkR3 (s₀ * u 0) (s₁ * u 1) (u 2)
        map_add' := fun x y => by
          cases b <;> ext i <;> fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
        map_smul' := fun c x => by
          cases b <;> ext i <;> fin_cases i <;> simp [BraidClosure.mkR3] <;> ring }
    let octLinInv : Bool → ℝ → ℝ → (R3 →ₗ[ℝ] R3) := fun b s₀ s₁ =>
      { toFun := fun q =>
          if b then BraidClosure.mkR3 (s₁ * q 1) (s₀ * q 0) (q 2)
          else BraidClosure.mkR3 (s₀ * q 0) (s₁ * q 1) (q 2)
        map_add' := fun x y => by
          cases b <;> ext i <;> fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
        map_smul' := fun c x => by
          cases b <;> ext i <;> fin_cases i <;> simp [BraidClosure.mkR3] <;> ring }
    have hOctRightInv : ∀ (b : Bool) (s₀ s₁ : ℝ),
        (s₀ = 1 ∨ s₀ = -1) → (s₁ = 1 ∨ s₁ = -1) →
        ∀ q : R3, octLin b s₀ s₁ (octLinInv b s₀ s₁ q) = q := by
      intro b s₀ s₁ hs₀ hs₁ q
      have hs₀_sq : s₀ * s₀ = 1 := by rcases hs₀ with rfl | rfl <;> norm_num
      have hs₁_sq : s₁ * s₁ = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
      cases b <;> ext i <;> fin_cases i <;> simp [octLin, octLinInv, BraidClosure.mkR3]
      · linear_combination q 0 * hs₀_sq
      · linear_combination q 1 * hs₁_sq
      · linear_combination q 0 * hs₀_sq
      · linear_combination q 1 * hs₁_sq
    let W_base : PolyCell3 :=
      [(BraidClosure.mkR3 (-1) 0 0, -(3 / 4)), (BraidClosure.mkR3 1 0 0, 1),
       (BraidClosure.mkR3 0 (-1) 0, 0), (BraidClosure.mkR3 (-1) 1 0, 0),
       (BraidClosure.mkR3 0 0 1, 1), (BraidClosure.mkR3 0 0 (-1), 1)]
    have hWBaseIff : ∀ u : R3, u ∈ polyCellSet W_base ↔
        3 / 4 ≤ u 0 ∧ u 0 ≤ 1 ∧ 0 ≤ u 1 ∧ u 1 ≤ u 0 ∧ |u 2| ≤ 1 := by
      intro u
      simp only [polyCellSet, W_base, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, hInnerMk, abs_le]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hOctEquiv : ∀ (b : Bool) (s₀ s₁ : ℝ),
        (s₀ = 1 ∨ s₀ = -1) → (s₁ = 1 ∨ s₁ = -1) →
        ∀ u ∈ polyCellSet W_base,
          let q := octLin b s₀ s₁ u
          q ∈ C_out ∧
          max (|q 0|) (|q 1|) = u 0 ∧
          q_rim q = octLin b s₀ s₁
            (BraidClosure.mkR3 1 (ssbccpEtaSym ((4 / 3 : ℝ) * u 0) ((4 / 3 : ℝ) * u 1)) (u 2)) := by
      intro b s₀ s₁ hs₀ hs₁ u hu
      obtain ⟨hu0_lo, hu0_hi, hu1_lo, hu1_hi, hu2_abs⟩ := (hWBaseIff u).mp hu
      set r := (4 / 3 : ℝ) * u 0 with hr_def
      set y := (4 / 3 : ℝ) * u 1 with hy_def
      have hr1 : 1 ≤ r := by linarith [hr_def]
      have hr43 : r ≤ 4 / 3 := by linarith [hr_def]
      have hy0 : 0 ≤ y := by linarith [hy_def]
      have hyr : y ≤ r := by linarith [hr_def, hy_def]
      have hEta_r : ssbccpEtaSym r r = 1 :=
        (hEtaNonnegSpec r r hr1 hr43 (by linarith) le_rfl).2.2.mpr rfl
      have hEta_mr : ssbccpEtaSym r (-r) = -1 := by
        rw [hEtaOdd r r hr1, hEta_r]
      have habs_s0 : |s₀| = 1 := by rcases hs₀ with rfl | rfl <;> norm_num
      have habs_s1 : |s₁| = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
      have hne_mr : -r ≠ r := by linarith
      have hne_my : -y ≠ r := by linarith
      cases b
      · have hq0 : (octLin false s₀ s₁ u) 0 = s₀ * u 0 := by simp [octLin, BraidClosure.mkR3]
        have hq1 : (octLin false s₀ s₁ u) 1 = s₁ * u 1 := by simp [octLin, BraidClosure.mkR3]
        have hq2 : (octLin false s₀ s₁ u) 2 = u 2 := by simp [octLin, BraidClosure.mkR3]
        have habs0 : |(octLin false s₀ s₁ u) 0| = u 0 := by
          rw [hq0, abs_mul, habs_s0, one_mul, abs_of_nonneg (by linarith)]
        have habs1 : |(octLin false s₀ s₁ u) 1| = u 1 := by
          rw [hq1, abs_mul, habs_s1, one_mul, abs_of_nonneg hu1_lo]
        have hmax : max (|(octLin false s₀ s₁ u) 0|) (|(octLin false s₀ s₁ u) 1|) = u 0 := by
          rw [habs0, habs1, max_eq_left hu1_hi]
        have hCout : octLin false s₀ s₁ u ∈ C_out := by
          refine ⟨fun i => ?_, by linarith⟩
          fin_cases i
          · change |(octLin false s₀ s₁ u) 0| ≤ 1; rw [habs0]; exact hu0_hi
          · change |(octLin false s₀ s₁ u) 1| ≤ 1; rw [habs1]; linarith
          · change |(octLin false s₀ s₁ u) 2| ≤ 1; rw [hq2]; exact hu2_abs
        refine ⟨hCout, hmax, ?_⟩
        have hrmax : max (|(4 / 3 : ℝ) * (octLin false s₀ s₁ u) 0|)
            (|(4 / 3 : ℝ) * (octLin false s₀ s₁ u) 1|) = r := by
          rw [hMaxScale (4 / 3) _ _ (by norm_num), hmax, hr_def]
        have hRho : ssbccpRhoSym2D ((4 / 3 : ℝ) * (octLin false s₀ s₁ u) 0)
            ((4 / 3 : ℝ) * (octLin false s₀ s₁ u) 1) = (s₀ * 1, s₁ * ssbccpEtaSym r y) := by
          unfold ssbccpRhoSym2D
          rw [hrmax, hq0, hq1]
          dsimp only
          have hx0_rw : (4 / 3 : ℝ) * (s₀ * u 0) = s₀ * r := by rw [hr_def]; ring
          have hx1_rw : (4 / 3 : ℝ) * (s₁ * u 1) = s₁ * y := by rw [hy_def]; ring
          rw [hx0_rw, hx1_rw]
          rcases hs₀ with rfl | rfl <;> rcases hs₁ with rfl | rfl
          · simp
          · simp [hEtaOdd r y hr1]
          · rcases lt_or_eq_of_le hyr with hlt | hy_eq_r
            · have hne_y : y ≠ r := ne_of_lt hlt
              simp [hne_mr, hne_y]
            · rw [hy_eq_r]
              simp [hne_mr, hEta_mr, hEta_r]
          · simp [hne_mr, hne_my, hEtaOdd r y hr1]
        dsimp only [q_rim]
        rw [hRho, hq2]
        ext i; fin_cases i <;> simp [octLin, BraidClosure.mkR3]
      · have hq0 : (octLin true s₀ s₁ u) 0 = s₀ * u 1 := by simp [octLin, BraidClosure.mkR3]
        have hq1 : (octLin true s₀ s₁ u) 1 = s₁ * u 0 := by simp [octLin, BraidClosure.mkR3]
        have hq2 : (octLin true s₀ s₁ u) 2 = u 2 := by simp [octLin, BraidClosure.mkR3]
        have habs0 : |(octLin true s₀ s₁ u) 0| = u 1 := by
          rw [hq0, abs_mul, habs_s0, one_mul, abs_of_nonneg hu1_lo]
        have habs1 : |(octLin true s₀ s₁ u) 1| = u 0 := by
          rw [hq1, abs_mul, habs_s1, one_mul, abs_of_nonneg (by linarith)]
        have hmax : max (|(octLin true s₀ s₁ u) 0|) (|(octLin true s₀ s₁ u) 1|) = u 0 := by
          rw [habs0, habs1, max_eq_right hu1_hi]
        have hCout : octLin true s₀ s₁ u ∈ C_out := by
          refine ⟨fun i => ?_, by linarith⟩
          fin_cases i
          · change |(octLin true s₀ s₁ u) 0| ≤ 1; rw [habs0]; linarith
          · change |(octLin true s₀ s₁ u) 1| ≤ 1; rw [habs1]; exact hu0_hi
          · change |(octLin true s₀ s₁ u) 2| ≤ 1; rw [hq2]; exact hu2_abs
        refine ⟨hCout, hmax, ?_⟩
        have hrmax : max (|(4 / 3 : ℝ) * (octLin true s₀ s₁ u) 0|)
            (|(4 / 3 : ℝ) * (octLin true s₀ s₁ u) 1|) = r := by
          rw [hMaxScale (4 / 3) _ _ (by norm_num), hmax, hr_def]
        have hRho : ssbccpRhoSym2D ((4 / 3 : ℝ) * (octLin true s₀ s₁ u) 0)
            ((4 / 3 : ℝ) * (octLin true s₀ s₁ u) 1) = (s₀ * ssbccpEtaSym r y, s₁ * 1) := by
          unfold ssbccpRhoSym2D
          rw [hrmax, hq0, hq1]
          dsimp only
          have hx0_rw : (4 / 3 : ℝ) * (s₀ * u 1) = s₀ * y := by rw [hy_def]; ring
          have hx1_rw : (4 / 3 : ℝ) * (s₁ * u 0) = s₁ * r := by rw [hr_def]; ring
          rw [hx0_rw, hx1_rw]
          rcases hs₀ with rfl | rfl <;> rcases hs₁ with rfl | rfl
          · rcases lt_or_eq_of_le hyr with hlt | hy_eq_r
            · have hne_y : y ≠ r := ne_of_lt hlt
              simp [hne_y]
            · rw [hy_eq_r]; simp [hEta_r]
          · rcases lt_or_eq_of_le hyr with hlt | hy_eq_r
            · have hne_y : y ≠ r := ne_of_lt hlt
              simp [hne_y, hne_mr, hne_my]
            · rw [hy_eq_r]; simp [hEta_mr, hEta_r]
          · simp [hne_my, hEtaOdd r y hr1]
          · rcases lt_or_eq_of_le hyr with hlt | hy_eq_r
            · have hne_py : y ≠ r := ne_of_lt hlt
              simp [hne_my, hne_mr, hne_py, hEtaOdd r y hr1]
            · rw [hy_eq_r]; simp [hne_mr, hEta_mr, hEta_r]
        dsimp only [q_rim]
        rw [hRho, hq2]
        ext i; fin_cases i <;> simp [octLin, BraidClosure.mkR3]
    let W_canon_0 : PolyCell3 := (BraidClosure.mkR3 4 (-2) 0, 3) :: W_base
    let W_canon_1 : PolyCell3 := (BraidClosure.mkR3 (-4) 2 0, -3) :: W_base
    let R_lin_0 : R3 →ₗ[ℝ] R3 :=
      { toFun := fun u => BraidClosure.mkR3 0 (-(4 / 3 : ℝ) * (u 0 - u 1)) (u 2)
        map_add' := fun x y => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
        map_smul' := fun c x => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring }
    let R_canon_0 : R3 →ᵃ[ℝ] R3 :=
      R_lin_0.toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 1 1 0)
    let R_lin_1 : R3 →ₗ[ℝ] R3 :=
      { toFun := fun u => BraidClosure.mkR3 0 ((2 / 3 : ℝ) * u 1) (u 2)
        map_add' := fun x y => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
        map_smul' := fun c x => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring }
    let R_canon_1 : R3 →ᵃ[ℝ] R3 :=
      R_lin_1.toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 1 0 0)
    let T_lin : R3 →ₗ[ℝ] ℝ :=
      { toFun := fun u => 4 * u 0
        map_add' := fun x y => by dsimp; ring
        map_smul' := fun c x => by dsimp; ring }
    let T_canon : R3 →ᵃ[ℝ] ℝ :=
      T_lin.toAffineMap + AffineMap.const ℝ R3 (-3 : ℝ)
    have hCanon0 : ∀ u ∈ polyCellSet W_canon_0,
        u ∈ polyCellSet W_base ∧
        BraidClosure.mkR3 1 (ssbccpEtaSym ((4 / 3 : ℝ) * u 0) ((4 / 3 : ℝ) * u 1)) (u 2) =
          R_canon_0 u ∧
        4 * u 0 - 3 = T_canon u := by
      intro u hu
      have hhead : inner ℝ (BraidClosure.mkR3 4 (-2) 0) u ≤ 3 := hu _ List.mem_cons_self
      have hbase : u ∈ polyCellSet W_base :=
        fun p hp => hu p (List.mem_cons_of_mem _ hp)
      rw [hInnerMk] at hhead
      obtain ⟨_, _, hu1_lo, _, _⟩ := (hWBaseIff u).mp hbase
      have hy0 : 0 ≤ (4 / 3 : ℝ) * u 1 := by linarith
      have hEta : ssbccpEtaSym ((4 / 3 : ℝ) * u 0) ((4 / 3 : ℝ) * u 1) =
          1 - (4 / 3 : ℝ) * (u 0 - u 1) := by
        simp only [ssbccpEtaSym, hy0, ↓reduceIte]
        rw [max_eq_right (by linarith)]
        ring
      refine ⟨hbase, ?_, ?_⟩
      · rw [hEta]
        ext i; fin_cases i <;> simp [R_canon_0, R_lin_0, BraidClosure.mkR3] <;> ring
      · simp [T_canon, T_lin]; ring
    have hCanon1 : ∀ u ∈ polyCellSet W_canon_1,
        u ∈ polyCellSet W_base ∧
        BraidClosure.mkR3 1 (ssbccpEtaSym ((4 / 3 : ℝ) * u 0) ((4 / 3 : ℝ) * u 1)) (u 2) =
          R_canon_1 u ∧
        4 * u 0 - 3 = T_canon u := by
      intro u hu
      have hhead : inner ℝ (BraidClosure.mkR3 (-4) 2 0) u ≤ -3 := hu _ List.mem_cons_self
      have hbase : u ∈ polyCellSet W_base :=
        fun p hp => hu p (List.mem_cons_of_mem _ hp)
      rw [hInnerMk] at hhead
      obtain ⟨_, _, hu1_lo, _, _⟩ := (hWBaseIff u).mp hbase
      have hy0 : 0 ≤ (4 / 3 : ℝ) * u 1 := by linarith
      have hEta : ssbccpEtaSym ((4 / 3 : ℝ) * u 0) ((4 / 3 : ℝ) * u 1) =
          (2 / 3 : ℝ) * u 1 := by
        simp only [ssbccpEtaSym, hy0, ↓reduceIte]
        rw [max_eq_left (by linarith)]
        ring
      refine ⟨hbase, ?_, ?_⟩
      · rw [hEta]
        ext i; fin_cases i <;> simp [R_canon_1, R_lin_1, BraidClosure.mkR3]
      · simp [T_canon, T_lin]; ring
    let signs : List ℝ := [1, -1]
    let mkChamber : Bool → ℝ → ℝ → Bool →
        (PolyCell3 × (R3 →ᵃ[ℝ] R3) × (R3 →ᵃ[ℝ] ℝ)) := fun b s₀ s₁ isSide =>
      let invAff := (octLinInv b s₀ s₁).toAffineMap
      let fwdAff := (octLin b s₀ s₁).toAffineMap
      let W_c := if isSide then W_canon_1 else W_canon_0
      let R_c := if isSide then R_canon_1 else R_canon_0
      (pullbackCell invAff W_c, fwdAff.comp (R_c.comp invAff), T_canon.comp invAff)
    let chambers : List (PolyCell3 × (R3 →ᵃ[ℝ] R3) × (R3 →ᵃ[ℝ] ℝ)) :=
      ([false, true] : List Bool).flatMap fun b =>
        signs.flatMap fun s₀ =>
          signs.flatMap fun s₁ =>
            ([false, true] : List Bool).map fun isSide =>
              mkChamber b s₀ s₁ isSide
    have hChSpec : ∀ c ∈ chambers, polyCellSet c.1 ⊆ C_out ∧
        (∀ q ∈ polyCellSet c.1,
          q_rim q = c.2.1 q ∧ 4 * max (|q 0|) (|q 1|) - 3 = c.2.2 q) := by
      intro c hc
      simp only [chambers, signs, List.mem_flatMap, List.mem_map, List.mem_cons,
        List.not_mem_nil, or_false] at hc
      rcases hc with ⟨b, hb, s₀, hs₀, s₁, hs₁, isSide, hSide, rfl⟩
      have hSpec_u : ∀ q ∈ polyCellSet (mkChamber b s₀ s₁ isSide).1,
          q ∈ C_out ∧
          q_rim q = (mkChamber b s₀ s₁ isSide).2.1 q ∧
          4 * max (|q 0|) (|q 1|) - 3 = (mkChamber b s₀ s₁ isSide).2.2 q := by
        intro q hq
        dsimp only [mkChamber] at hq ⊢
        rw [hPull] at hq
        change octLinInv b s₀ s₁ q ∈ polyCellSet (if isSide then W_canon_1 else W_canon_0) at hq
        set u := octLinInv b s₀ s₁ q
        have hqu : octLin b s₀ s₁ u = q := hOctRightInv b s₀ s₁ hs₀ hs₁ q
        rcases hSide with rfl | rfl
        · obtain ⟨hbase, hR0, hT0⟩ := hCanon0 u hq
          obtain ⟨hCout_u, hmax_u, hRim_u⟩ := hOctEquiv b s₀ s₁ hs₀ hs₁ u hbase
          rw [hqu] at hCout_u hmax_u hRim_u
          refine ⟨hCout_u, ?_, ?_⟩
          · rw [hRim_u, hR0]; rfl
          · rw [hmax_u, hT0]; rfl
        · obtain ⟨hbase, hR1, hT1⟩ := hCanon1 u hq
          obtain ⟨hCout_u, hmax_u, hRim_u⟩ := hOctEquiv b s₀ s₁ hs₀ hs₁ u hbase
          rw [hqu] at hCout_u hmax_u hRim_u
          refine ⟨hCout_u, ?_, ?_⟩
          · rw [hRim_u, hR1]; rfl
          · rw [hmax_u, hT1]; rfl
      exact ⟨fun q hq => (hSpec_u q hq).1, fun q hq => ⟨(hSpec_u q hq).2.1, (hSpec_u q hq).2.2⟩⟩
    have hChCov : ∀ q ∈ C_out, ∃ c ∈ chambers, q ∈ polyCellSet c.1 := by
      intro q ⟨hq_cube, hq_lo⟩
      let b : Bool := decide (|q 0| < |q 1|)
      let s₀ : ℝ := if 0 ≤ q 0 then 1 else -1
      let s₁ : ℝ := if 0 ≤ q 1 then 1 else -1
      have hb_mem : b ∈ ([false, true] : List Bool) := by cases b <;> simp
      have hs₀_mem : s₀ ∈ signs := by dsimp [s₀, signs]; split_ifs <;> simp
      have hs₁_mem : s₁ ∈ signs := by dsimp [s₁, signs]; split_ifs <;> simp
      have hs₀_abs : s₀ * q 0 = |q 0| := by
        dsimp [s₀]; split_ifs with h0
        · rw [one_mul, abs_of_nonneg h0]
        · rw [abs_of_neg (by linarith)]; ring
      have hs₁_abs : s₁ * q 1 = |q 1| := by
        dsimp [s₁]; split_ifs with h1
        · rw [one_mul, abs_of_nonneg h1]
        · rw [abs_of_neg (by linarith)]; ring
      set u := octLinInv b s₀ s₁ q with hu_def
      have hu_base : u ∈ polyCellSet W_base := by
        rw [hWBaseIff]
        by_cases hlt : |q 0| < |q 1|
        · have hb_eq : b = true := decide_eq_true hlt
          have hu0 : u 0 = |q 1| := by simp [hu_def, hb_eq, octLinInv, BraidClosure.mkR3, hs₁_abs]
          have hu1 : u 1 = |q 0| := by simp [hu_def, hb_eq, octLinInv, BraidClosure.mkR3, hs₀_abs]
          have hu2 : u 2 = q 2 := by simp [hu_def, hb_eq, octLinInv, BraidClosure.mkR3]
          have hmax : max (|q 0|) (|q 1|) = |q 1| := max_eq_right (le_of_lt hlt)
          rw [hu0, hu1, hu2]
          exact ⟨by linarith, hq_cube 1, abs_nonneg _, le_of_lt hlt, hq_cube 2⟩
        · have hb_eq : b = false := decide_eq_false hlt
          have hge : |q 1| ≤ |q 0| := not_lt.mp hlt
          have hu0 : u 0 = |q 0| := by simp [hu_def, hb_eq, octLinInv, BraidClosure.mkR3, hs₀_abs]
          have hu1 : u 1 = |q 1| := by simp [hu_def, hb_eq, octLinInv, BraidClosure.mkR3, hs₁_abs]
          have hu2 : u 2 = q 2 := by simp [hu_def, hb_eq, octLinInv, BraidClosure.mkR3]
          have hmax : max (|q 0|) (|q 1|) = |q 0| := max_eq_left hge
          rw [hu0, hu1, hu2]
          exact ⟨by linarith, hq_cube 0, abs_nonneg _, hge, hq_cube 2⟩
      rcases le_total (4 * u 0 - 2 * u 1) 3 with hsplit | hsplit
      · refine ⟨mkChamber b s₀ s₁ false, ?_, ?_⟩
        · simp only [chambers, List.mem_flatMap, List.mem_map]
          exact ⟨b, hb_mem, s₀, hs₀_mem, s₁, hs₁_mem, false, by simp, rfl⟩
        · dsimp only [mkChamber]
          rw [hPull]
          change u ∈ polyCellSet W_canon_0
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp_base
          · dsimp only; rw [hInnerMk]; linarith
          · exact hu_base p hp_base
      · refine ⟨mkChamber b s₀ s₁ true, ?_, ?_⟩
        · simp only [chambers, List.mem_flatMap, List.mem_map]
          exact ⟨b, hb_mem, s₀, hs₀_mem, s₁, hs₁_mem, true, by simp, rfl⟩
        · dsimp only [mkChamber]
          rw [hPull]
          change u ∈ polyCellSet W_canon_1
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp_base
          · dsimp only; rw [hInnerMk]; linarith
          · exact hu_base p hp_base
    have hClosedPoly : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
      intro H
      induction H with
      | nil =>
          have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
          rw [hEq]; exact isClosed_univ
      | cons p rest ih =>
          have hEq : polyCellSet (p :: rest) =
              {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet rest := by
            ext x; simp [polyCellSet]
          rw [hEq]
          exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih
    have hUnionList : ∀ L : List (PolyCell3 × (R3 →ᵃ[ℝ] R3) × (R3 →ᵃ[ℝ] ℝ)),
        (∀ c ∈ L, ∀ q ∈ polyCellSet c.1, q_rim q = c.2.1 q) →
        let U := L.foldr (fun c acc => polyCellSet c.1 ∪ acc) ∅
        IsClosed U ∧
        ContinuousOn q_rim U ∧
        (∀ q : R3, q ∈ U ↔ ∃ c ∈ L, q ∈ polyCellSet c.1) := by
      intro L hEqL
      induction L with
      | nil =>
          exact ⟨isClosed_empty, continuousOn_empty q_rim, fun q => by simp⟩
      | cons c rest ih =>
          obtain ⟨hCl_rest, hCont_rest, hMem_rest⟩ :=
            ih (fun c' hc' => hEqL c' (List.mem_cons_of_mem _ hc'))
          have hCl_c : IsClosed (polyCellSet c.1) := hClosedPoly c.1
          have hCont_c : ContinuousOn q_rim (polyCellSet c.1) :=
            c.2.1.continuous_of_finiteDimensional.continuousOn.congr
              (fun q hq => hEqL c List.mem_cons_self q hq)
          refine ⟨hCl_c.union hCl_rest,
            hCont_c.union_of_isClosed hCont_rest hCl_c hCl_rest, fun q => ?_⟩
          simp only [List.foldr_cons, Set.mem_union, hMem_rest, List.mem_cons, exists_eq_or_imp]
    obtain ⟨_, hContU, hMemU⟩ :=
      hUnionList chambers (fun c hc q hq => ((hChSpec c hc).2 q hq).1)
    have hCout_eq : C_out = chambers.foldr (fun c acc => polyCellSet c.1 ∪ acc) ∅ := by
      ext q
      rw [hMemU]
      exact ⟨fun hq => hChCov q hq, fun ⟨c, hc, hq⟩ => (hChSpec c hc).1 hq⟩
    have hConj4 : ContinuousOn q_rim C_out := by
      rwa [hCout_eq]
    have hConj7 : ∀ (n_tgt : ℕ) (tets : List (Fin n_tgt × Fin n_tgt × Fin n_tgt × Fin n_tgt))
        (E : R3 → (Fin n_tgt → ℝ))
        (pieces : List (PolyCell3 × (R3 →ᵃ[ℝ] (Fin n_tgt → ℝ)) ×
          (Fin n_tgt × Fin n_tgt × Fin n_tgt × Fin n_tgt))),
        (∀ pc ∈ pieces, pc.2.2 ∈ tets ∧
          Set.EqOn E pc.2.1 (polyCellSet pc.1) ∧
          E '' polyCellSet pc.1 ⊆ zhSimplexCarrier n_tgt (zhTetFinset pc.2.2)) →
        (∀ q ∈ closedCube3 1, ∃ pc ∈ pieces, q ∈ polyCellSet pc.1) →
        ∃ cells_E : List PolyCell3,
          IsPolyCellPartition (closedCube3 1) cells_E ∧
          ∀ H ∈ cells_E,
            (∃ A_H : R3 →ᵃ[ℝ] (Fin n_tgt → ℝ), Set.EqOn E A_H (polyCellSet H)) ∧
            (∃ t ∈ tets, E '' polyCellSet H ⊆ zhSimplexCarrier n_tgt (zhTetFinset t)) := by
      intro n_tgt tets E pieces hPieces hCovCube
      have hBoxSet : polyCellSet (ssbccpBoxCell 1 1) = closedCube3 1 := by
        ext q
        simp only [polyCellSet, ssbccpBoxCell, closedCube3, Set.mem_setOf_eq, List.mem_cons,
          List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hInnerMk]
        constructor
        · rintro ⟨h1, h2, h3, h4, h5, h6⟩ i
          fin_cases i
          · change |q 0| ≤ 1; exact abs_le.mpr ⟨by linarith, by linarith⟩
          · change |q 1| ≤ 1; exact abs_le.mpr ⟨by linarith, by linarith⟩
          · change |q 2| ≤ 1; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · intro hq
          have h0 := abs_le.mp (hq 0)
          have h1 := abs_le.mp (hq 1)
          have h2 := abs_le.mp (hq 2)
          exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      have hOpenCube1 : IsOpen (openCube3 1) := by
        have hEq : openCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| < 1} := by
          ext x; simp [openCube3]
        rw [hEq]
        exact isOpen_iInter_of_finite fun i =>
          isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).abs continuous_const
      have hZeroInInt : (0 : R3) ∈ interior (polyCellSet (ssbccpBoxCell 1 1)) := by
        rw [hBoxSet]
        have hSub : openCube3 1 ⊆ interior (closedCube3 1) :=
          hOpenCube1.subset_interior_iff.mpr (fun x hx i => le_of_lt (hx i))
        exact hSub (fun i => by simp)
      have hInitPart : IsPolyCellPartition (closedCube3 1) [ssbccpBoxCell 1 1] := by
        refine ⟨?_, ?_, ?_⟩
        · intro H hH
          rw [List.mem_singleton.mp hH]
          exact ⟨0, hZeroInInt⟩
        · intro i j hij
          have hi : i.val < 1 := i.isLt
          have hj : j.val < 1 := j.isLt
          exact False.elim (hij (Fin.ext (by omega)))
        · ext q
          simp [hBoxSet]
      let planes_all : List (R3 × ℝ) := pieces.flatMap Prod.fst
      let cells_E : List PolyCell3 := ocSplitPolyCellsMany planes_all [ssbccpBoxCell 1 1]
      obtain ⟨hPartE, hSubInit, hSignE⟩ :=
        hOcSplit (closedCube3 1) [ssbccpBoxCell 1 1] planes_all hInitPart
      refine ⟨cells_E, hPartE, fun H hH => ?_⟩
      have hConvH : Convex ℝ (polyCellSet H) := by
        intro x hx y hy a b ha hb hab p hp
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        have hxp := hx p hp
        have hyp := hy p hp
        calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
            ≤ a * p.2 + b * p.2 :=
              add_le_add (mul_le_mul_of_nonneg_left hxp ha) (mul_le_mul_of_nonneg_left hyp hb)
          _ = (a + b) * p.2 := by ring
          _ = p.2 := by rw [hab, one_mul]
      have hSubCubeH : polyCellSet H ⊆ closedCube3 1 := by
        obtain ⟨H₀, hH₀, hSub₀⟩ := hSubInit H hH
        rw [List.mem_singleton.mp hH₀, hBoxSet] at hSub₀
        exact hSub₀
      obtain ⟨q₀, hq₀_int⟩ := hPartE.1 H hH
      have hq₀_H : q₀ ∈ polyCellSet H := interior_subset hq₀_int
      obtain ⟨pc₀, hpc₀_mem, _⟩ := hCovCube q₀ (hSubCubeH hq₀_H)
      have hm_pos : 0 < pieces.length := List.length_pos_of_mem hpc₀_mem
      have hExistsPc : ∃ pc ∈ pieces, polyCellSet H ⊆ polyCellSet pc.1 := by
        by_contra hNoPc
        push_neg at hNoPc
        have hBadIdx : ∀ i : Fin pieces.length,
            ∃ x ∈ polyCellSet H, ∃ p ∈ (pieces[i.val]'i.isLt).1, p.2 < inner ℝ p.1 x := by
          intro i
          have hNotSub : ¬ (polyCellSet H ⊆ polyCellSet (pieces[i.val]'i.isLt).1) :=
            hNoPc (pieces[i.val]'i.isLt) (List.getElem_mem i.isLt)
          rw [Set.not_subset] at hNotSub
          rcases hNotSub with ⟨x, hxH, hxNot⟩
          simp only [polyCellSet, Set.mem_setOf_eq, not_forall, not_le] at hxNot
          rcases hxNot with ⟨p, hp_mem, hp_lt⟩
          exact ⟨x, hxH, p, hp_mem, hp_lt⟩
        let x_bad : Fin pieces.length → R3 := fun i => Classical.choose (hBadIdx i)
        have hx_bad_H : ∀ i : Fin pieces.length, x_bad i ∈ polyCellSet H :=
          fun i => (Classical.choose_spec (hBadIdx i)).1
        let p_bad : Fin pieces.length → (R3 × ℝ) :=
          fun i => Classical.choose (Classical.choose_spec (hBadIdx i)).2
        have hp_bad_spec : ∀ i : Fin pieces.length,
            p_bad i ∈ (pieces[i.val]'i.isLt).1 ∧ (p_bad i).2 < inner ℝ (p_bad i).1 (x_bad i) :=
          fun i => Classical.choose_spec (Classical.choose_spec (hBadIdx i)).2
        have hp_bad_ge : ∀ i : Fin pieces.length, ∀ q ∈ polyCellSet H,
            (p_bad i).2 ≤ inner ℝ (p_bad i).1 q := by
          intro i
          have hp_in_all : p_bad i ∈ planes_all :=
            List.mem_flatMap.mpr
              ⟨pieces[i.val]'i.isLt, List.getElem_mem i.isLt, (hp_bad_spec i).1⟩
          rcases hSignE H hH (p_bad i) hp_in_all with hLe | hGe
          · exfalso
            have h1 := hLe (x_bad i) (hx_bad_H i)
            have h2 := (hp_bad_spec i).2
            linarith
          · exact hGe
        let m_real : ℝ := (pieces.length : ℝ)
        have hm_rpos : 0 < m_real := Nat.cast_pos.mpr hm_pos
        have hw_pos : 0 < m_real⁻¹ := inv_pos.mpr hm_rpos
        have hw_nonneg : ∀ _ : Fin pieces.length, 0 ≤ m_real⁻¹ := fun _ => le_of_lt hw_pos
        have hw_sum : (∑ _ : Fin pieces.length, m_real⁻¹) = 1 := by
          simp [m_real, ne_of_gt hm_rpos]
        let x_star : R3 := ∑ i : Fin pieces.length, m_real⁻¹ • x_bad i
        have hx_star_H : x_star ∈ polyCellSet H :=
          hConvH.sum_mem (fun i _ => hw_nonneg i) hw_sum (fun i _ => hx_bad_H i)
        obtain ⟨pc_star, hpc_star_mem, hx_star_pc⟩ := hCovCube x_star (hSubCubeH hx_star_H)
        obtain ⟨idx, hidx_lt, hpc_eq⟩ := List.mem_iff_getElem.mp hpc_star_mem
        let j : Fin pieces.length := ⟨idx, hidx_lt⟩
        have hx_star_j : x_star ∈ polyCellSet (pieces[j.val]'j.isLt).1 := by
          simpa [j, hpc_eq] using hx_star_pc
        have hLe_star : inner ℝ (p_bad j).1 x_star ≤ (p_bad j).2 :=
          hx_star_j (p_bad j) (hp_bad_spec j).1
        have hLt_star : (p_bad j).2 < inner ℝ (p_bad j).1 x_star := by
          dsimp only [x_star]
          rw [inner_sum]
          have hTermLe : ∀ i ∈ (Finset.univ : Finset (Fin pieces.length)),
              m_real⁻¹ * (p_bad j).2 ≤ inner ℝ (p_bad j).1 (m_real⁻¹ • x_bad i) := by
            intro i _
            rw [real_inner_smul_right]
            exact mul_le_mul_of_nonneg_left (hp_bad_ge j (x_bad i) (hx_bad_H i)) (le_of_lt hw_pos)
          have hTermLt : m_real⁻¹ * (p_bad j).2 < inner ℝ (p_bad j).1 (m_real⁻¹ • x_bad j) := by
            rw [real_inner_smul_right]
            exact mul_lt_mul_of_pos_left (hp_bad_spec j).2 hw_pos
          have hSumLt := Finset.sum_lt_sum hTermLe ⟨j, Finset.mem_univ j, hTermLt⟩
          have hLhs : (∑ _ : Fin pieces.length, m_real⁻¹ * (p_bad j).2) = (p_bad j).2 := by
            rw [← Finset.sum_mul, hw_sum, one_mul]
          linarith
        linarith
      obtain ⟨pc, hpc_mem, hSub_pc⟩ := hExistsPc
      obtain ⟨ht_mem, hEq_pc, hImg_pc⟩ := hPieces pc hpc_mem
      exact ⟨⟨pc.2.1, hEq_pc.mono hSub_pc⟩,
        ⟨pc.2.2, ht_mem, Set.Subset.trans (Set.image_mono hSub_pc) hImg_pc⟩⟩
    exact ⟨hConj1, hConj2, hConj3, hConj4, ⟨chambers, hChSpec, hChCov⟩,
      ⟨pullbackCell, hPull⟩, hConj7⟩
  
  have hPillar2 :
      let M_split := fc1s1BuildSplitMan K_sd X₀_sd σ_sd
      let π_split := fc1s1SplitPi K_sd X₀_sd
      let emb_side := if ε_star = 1 then fc1s1EmbPos K_sd X₀_sd else fc1s1EmbNeg K_sd X₀_sd
      let emb_opp := if ε_star = 1 then fc1s1EmbNeg K_sd X₀_sd else fc1s1EmbPos K_sd X₀_sd
      let S_all := surf2Carrier K.n (fc1SurfTris K X₀)
      let S_Cstar := surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C_star)))
      let S_C_side := surf2Carrier M_split.n
        (((fc1SurfTris K_sd X₀_sd).filter (fun f => decide (f ⊆ C_sd_of C_star))).map
          (fun f => f.image emb_side))
      let S_C_opp := surf2Carrier M_split.n
        (((fc1SurfTris K_sd X₀_sd).filter (fun f => decide (f ⊆ C_sd_of C_star))).map
          (fun f => f.image emb_opp))
      let C_out : Set R3 := {q : R3 | q ∈ closedCube3 1 ∧ 3 / 4 ≤ max (|q 0|) (|q 1|)}
      let q_rim : R3 → R3 := fun q =>
        let rim := ssbccpRhoSym2D ((4 / 3 : ℝ) * q 0) ((4 / 3 : ℝ) * q 1)
        BraidClosure.mkR3 rim.1 rim.2 (q 2)
      (∀ q ∈ C_out, q_rim q ∈ closedCube3 1 ∧ max (|(q_rim q) 0|) (|(q_rim q) 1|) = 1) →
      (∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) = 3 / 4 →
        q_rim q = BraidClosure.mkR3 ((4 / 3 : ℝ) * q 0) ((4 / 3 : ℝ) * q 1) (q 2)) →
      (∀ q ∈ C_out,
        ssbccpISym2D ((4 / 3 : ℝ) * max (|q 0|) (|q 1|))
          (ssbccpRhoSym2D ((4 / 3 : ℝ) * q 0) ((4 / 3 : ℝ) * q 1)) =
          ((4 / 3 : ℝ) * q 0, (4 / 3 : ℝ) * q 1)) →
      ContinuousOn q_rim C_out →
      ∃ (flip_side : (Fin (K_sd.n + X₀_sd.card) → ℝ) →ₗ[ℝ] (Fin (K_sd.n + X₀_sd.card) → ℝ))
        (E_box : R3 → (Fin K.n → ℝ)),
        (∀ z ∈ S_C_side, flip_side z ∈ S_C_opp ∧
          (∑ v ∈ V_bdry_split, flip_side z v) = (∑ v ∈ V_bdry_split, z v)) ∧
        ContinuousOn E_box (closedCube3 1) ∧
        Set.InjOn E_box (closedCube3 1) ∧
        E_box '' closedCube3 1 ⊆ K.carrier \ K.bdryCarrier ∧
        Disjoint (ι_K '' (E_box '' closedCube3 1))
          (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_mid) ∧
        (∀ q ∈ closedCube3 1, E_box q ∈ S_all ↔ max (|q 0|) (|q 1|) = 3 / 4) ∧
        (∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) = 3 / 4 → E_box q ∈ S_Cstar) ∧
        ¬ IsZHNullhomotopicLoopIn S_Cstar (fun s => E_box ((3 / 4 : ℝ) • zhSqRim s)) ∧
        (∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) ≤ 3 / 4 →
          E_box q = π_sd (π_split (E_plus
            (BraidClosure.mkR3 ((4 / 3 : ℝ) * q 0) ((4 / 3 : ℝ) * q 1) (q 2))))) ∧
        (∀ q ∈ C_out,
          E_box q = π_sd (π_split (B_cup (flip_side (E_plus (q_rim q)),
            4 * max (|q 0|) (|q 1|) - 3)))) ∧
        (∀ q ∈ closedCube3 1, 3 / 4 < max (|q 0|) (|q 1|) →
          ∃ z ∈ M_split.carrier,
            E_box q = π_sd (π_split z) ∧
            π_split z ∉ surf2Carrier K_sd.n (fc1SurfTris K_sd X₀_sd) ∧
            ∃ a ∈ X₀_sd, 0 < z (emb_opp a)) := by
    clear hOcSplit hPillar1
    intro M_split π_split emb_side emb_opp S_all S_Cstar S_C_side S_C_opp C_out q_rim
      hConj1 hConj2 hConj3 hContQrim
    obtain ⟨_, _, hInjPiSd, hImgKsdCarrier, hImgKsdBdry, hTetSd, _, _, _, hMuSpec,
      hCompSd, _, _, _, hInjNeg, hInjPos, _, _, hMuSplit, hImgSplitCarrier, _,
      hImgSneg, hImgSpos, _, _, hInjSplitInt, _, hTetSplit, _, _, _, _,
      hVbdryEq, _⟩ := hSplit
    obtain ⟨hCstarComp, _, hEpsStar, _, _, _, hEtaCol, _, hTetAvoidMid,
      hContEplus, hInjEplus, hEplusCarrier, _, hRimPlus, hCoreOppBound, _,
      hInjSafeK, hSafeKCarrier, hSafeKAvoidMid, hSafeKSall, hSafeKSCstar,
      hNotNullSafeK, _, _⟩ := hCore
    obtain ⟨hDomSub, hContBcup, hInjBcup, hCupZero, hCupCarrier, _⟩ := hCup
    let S_sd_all := surf2Carrier K_sd.n (fc1SurfTris K_sd X₀_sd)
    let S_neg_all := surf2Carrier M_split.n
      ((fc1SurfTris K_sd X₀_sd).map (fun f => f.image (fc1s1EmbNeg K_sd X₀_sd)))
    let S_pos_all := surf2Carrier M_split.n
      ((fc1SurfTris K_sd X₀_sd).map (fun f => f.image (fc1s1EmbPos K_sd X₀_sd)))
    let E_safe_K : R3 → (Fin K.n → ℝ) := fun x => π_sd (π_split (E_plus x))
    let C_sd := C_sd_of C_star
    let C_opp := C_sd.image emb_opp
    let tris_C_opp := ((fc1SurfTris K_sd X₀_sd).filter (fun f => decide (f ⊆ C_sd))).map
      (fun f => f.image emb_opp)
    let V_act := (C_opp \ V_bdry_split).filter (fun u => decide (∃ f' ∈ tris_C_opp, u ∈ f'))
    let D_dom := {z : Fin M_split.n → ℝ | z ∈ S_C_opp ∧ ∃ u ∈ V_act, ∀ v ∈ C_opp, z v ≤ z u}
    have hInnerMk : ∀ (a b c : ℝ) (q : R3),
        inner ℝ (BraidClosure.mkR3 a b c) q = a * q 0 + b * q 1 + c * q 2 := by
      intro a b c q
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [BraidClosure.mkR3]
      ring
    let flipVert : Fin (K_sd.n + X₀_sd.card) → Fin (K_sd.n + X₀_sd.card) :=
      Fin.addCases (fc1s1EmbPos K_sd X₀_sd)
        (fun j => fc1s1EmbNeg K_sd X₀_sd (X₀_sd.equivFin.symm j).1)
    have hFlipNeg : ∀ i : Fin K_sd.n,
        flipVert (fc1s1EmbNeg K_sd X₀_sd i) = fc1s1EmbPos K_sd X₀_sd i := by
      intro i
      exact Fin.addCases_left i
    have hFlipPos : ∀ i : Fin K_sd.n,
        flipVert (fc1s1EmbPos K_sd X₀_sd i) = fc1s1EmbNeg K_sd X₀_sd i := by
      intro i
      unfold fc1s1EmbPos
      split_ifs with hi
      · dsimp only [flipVert]
        rw [Fin.addCases_right]
        simp only [Equiv.symm_apply_apply]
      · exact (Fin.addCases_left i).trans (dif_neg hi)
    have hInv : Function.Involutive flipVert := by
      intro u
      refine @Fin.addCases K_sd.n X₀_sd.card (fun u => flipVert (flipVert u) = u)
        (fun i => ?_) (fun j => ?_) u
      · change flipVert (flipVert (fc1s1EmbNeg K_sd X₀_sd i)) = fc1s1EmbNeg K_sd X₀_sd i
        rw [hFlipNeg, hFlipPos]
      · dsimp only [flipVert]
        rw [Fin.addCases_right]
        change flipVert (fc1s1EmbNeg K_sd X₀_sd (X₀_sd.equivFin.symm j).1) =
          Fin.natAdd K_sd.n j
        rw [hFlipNeg]
        unfold fc1s1EmbPos
        rw [dif_pos (X₀_sd.equivFin.symm j).2]
        have hSubEq : (⟨(X₀_sd.equivFin.symm j).1, (X₀_sd.equivFin.symm j).2⟩ :
            {x // x ∈ X₀_sd}) = X₀_sd.equivFin.symm j := Subtype.ext rfl
        rw [hSubEq, Equiv.apply_symm_apply]
    have hFlipSideEmb : ∀ i : Fin K_sd.n, flipVert (emb_side i) = emb_opp i := by
      intro i
      dsimp only [emb_side, emb_opp]
      rcases hEpsStar with hEps | hEps <;> simp [hEps, hFlipNeg, hFlipPos]
    have hProjNeg : ∀ i : Fin K_sd.n, fc1s1ProjVert K_sd X₀_sd (fc1s1EmbNeg K_sd X₀_sd i) = i := by
      intro i
      exact Fin.addCases_left i
    have hProjPos : ∀ i : Fin K_sd.n, fc1s1ProjVert K_sd X₀_sd (fc1s1EmbPos K_sd X₀_sd i) = i := by
      intro i
      unfold fc1s1EmbPos fc1s1ProjVert
      split_ifs with hi
      · rw [Fin.addCases_right, Equiv.symm_apply_apply]
      · exact Fin.addCases_left i
    have hProjOpp : ∀ i : Fin K_sd.n, fc1s1ProjVert K_sd X₀_sd (emb_opp i) = i := by
      intro i
      dsimp only [emb_opp]
      split_ifs <;> simp [hProjNeg, hProjPos]
    have hProjFlip : ∀ u : Fin (K_sd.n + X₀_sd.card),
        fc1s1ProjVert K_sd X₀_sd (flipVert u) = fc1s1ProjVert K_sd X₀_sd u := by
      intro u
      refine @Fin.addCases K_sd.n X₀_sd.card
        (fun u => fc1s1ProjVert K_sd X₀_sd (flipVert u) = fc1s1ProjVert K_sd X₀_sd u)
        (fun i => ?_) (fun j => ?_) u
      · change fc1s1ProjVert K_sd X₀_sd (flipVert (fc1s1EmbNeg K_sd X₀_sd i)) =
          fc1s1ProjVert K_sd X₀_sd (fc1s1EmbNeg K_sd X₀_sd i)
        rw [hFlipNeg, hProjPos, hProjNeg]
      · dsimp only [flipVert]
        rw [Fin.addCases_right, hProjNeg]
        unfold fc1s1ProjVert
        rw [Fin.addCases_right]
    let flip_side : (Fin (K_sd.n + X₀_sd.card) → ℝ) →ₗ[ℝ] (Fin (K_sd.n + X₀_sd.card) → ℝ) :=
      { toFun := fun z u => z (flipVert u)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hFlipSideInv : ∀ z : Fin (K_sd.n + X₀_sd.card) → ℝ, flip_side (flip_side z) = z := by
      intro z; ext u; exact congrArg z (hInv u)
    have hSplitFlip : ∀ z : Fin (K_sd.n + X₀_sd.card) → ℝ, π_split (flip_side z) = π_split z := by
      intro z
      change ∑ u : Fin (K_sd.n + X₀_sd.card),
          z (flipVert u) • Pi.single (fc1s1ProjVert K_sd X₀_sd u) (1 : ℝ) =
        ∑ v : Fin (K_sd.n + X₀_sd.card),
          z v • Pi.single (fc1s1ProjVert K_sd X₀_sd v) (1 : ℝ)
      exact Finset.sum_bijective flipVert hInv.bijective
        (fun _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩)
        (fun u _ => by rw [hProjFlip u])
    have hFilterUnivMem : ∀ {α : Type} {ft : Fintype α} {P : α → Prop} {inst : DecidablePred P}
        (u : α), u ∈ @Finset.filter α P inst (@Finset.univ α ft) ↔ P u :=
      fun {_} {ft} {_} {inst} u =>
        (@Finset.mem_filter _ _ inst (@Finset.univ _ ft) u).trans
          (and_iff_right (@Finset.mem_univ _ ft u))
    have hVbdryMem : ∀ u : Fin (K_sd.n + X₀_sd.card),
        u ∈ V_bdry_split ↔
          ∃ f_b : Finset (Fin K_sd.n), K_sd.isBdryFace f_b ∧ fc1s1ProjVert K_sd X₀_sd u ∈ f_b := by
      intro u
      rw [hVbdryEq]
      exact hFilterUnivMem u
    have hVbdryFlip : ∀ u : Fin (K_sd.n + X₀_sd.card),
        u ∈ V_bdry_split ↔ flipVert u ∈ V_bdry_split := by
      intro u
      rw [hVbdryMem u, hVbdryMem (flipVert u), hProjFlip u]
    have hFlipBridge : ∀ z ∈ S_C_side, flip_side z ∈ S_C_opp ∧
        (∑ v ∈ V_bdry_split, flip_side z v) = (∑ v ∈ V_bdry_split, z v) := by
      intro z hz
      have hSumBdry : (∑ v ∈ V_bdry_split, flip_side z v) = (∑ v ∈ V_bdry_split, z v) :=
        Finset.sum_bijective flipVert hInv.bijective hVbdryFlip (fun _ _ => rfl)
      refine ⟨?_, hSumBdry⟩
      rcases hz with ⟨f', hf'_mem, hz_nonneg, hz_sum1, hz_supp⟩
      rcases List.mem_map.mp hf'_mem with ⟨f_sd, hf_sd_filt, hf'_eq⟩
      refine ⟨f_sd.image emb_opp, List.mem_map.mpr ⟨f_sd, hf_sd_filt, rfl⟩, ?_, ?_, ?_⟩
      · intro u; exact hz_nonneg (flipVert u)
      · have hSumUniv : (∑ u : Fin (K_sd.n + X₀_sd.card), z (flipVert u)) =
            ∑ u : Fin (K_sd.n + X₀_sd.card), z u :=
          Finset.sum_bijective flipVert hInv.bijective
            (fun _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩) (fun _ _ => rfl)
        exact hSumUniv.trans hz_sum1
      · intro u hu_not
        apply hz_supp (flipVert u)
        intro hfu
        rw [← hf'_eq] at hfu
        rcases Finset.mem_image.mp hfu with ⟨a, ha_in, ha_eq⟩
        apply hu_not
        refine Finset.mem_image.mpr ⟨a, ha_in, ?_⟩
        have h1 := congrArg flipVert ha_eq
        rw [hFlipSideEmb a, hInv u] at h1
        exact h1
    have hRimInDom : ∀ q ∈ C_out, flip_side (E_plus (q_rim q)) ∈ D_dom := by
      intro q hq
      obtain ⟨hrim_cube, hrim_max⟩ := hConj1 q hq
      obtain ⟨hEp_side, hEp_bdry⟩ := hRimPlus (q_rim q) hrim_cube hrim_max
      obtain ⟨hFl_opp, hFl_bdry⟩ := hFlipBridge (E_plus (q_rim q)) hEp_side
      exact hDomSub ⟨hFl_opp, by linarith⟩
    let S_core_lin : R3 →ₗ[ℝ] R3 :=
      { toFun := fun q => BraidClosure.mkR3 ((4 / 3 : ℝ) * q 0) ((4 / 3 : ℝ) * q 1) (q 2)
        map_add' := fun x y => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
        map_smul' := fun c x => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring }
    have hScoreCube : ∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) ≤ 3 / 4 →
        S_core_lin q ∈ closedCube3 1 := by
      intro q hq_cube hq_le i
      have h0 : |q 0| ≤ 3 / 4 := le_trans (le_max_left _ _) hq_le
      have h1 : |q 1| ≤ 3 / 4 := le_trans (le_max_right _ _) hq_le
      fin_cases i
      · change |(4 / 3 : ℝ) * q 0| ≤ 1
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3)]; linarith
      · change |(4 / 3 : ℝ) * q 1| ≤ 1
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3)]; linarith
      · change |q 2| ≤ 1; exact hq_cube 2
    let E_box : R3 → (Fin K.n → ℝ) := fun q =>
      @ite _ (max (|q 0|) (|q 1|) ≤ 3 / 4) (Classical.propDecidable _)
        (π_sd (π_split (E_plus (S_core_lin q))))
        (π_sd (π_split (B_cup (flip_side (E_plus (q_rim q)), 4 * max (|q 0|) (|q 1|) - 3))))
    have hEqIn : ∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) ≤ 3 / 4 →
        E_box q = π_sd (π_split (E_plus
          (BraidClosure.mkR3 ((4 / 3 : ℝ) * q 0) ((4 / 3 : ℝ) * q 1) (q 2)))) := by
      intro q _ hq_le
      dsimp only [E_box]
      rw [@if_pos (max (|q 0|) (|q 1|) ≤ 3 / 4) (Classical.propDecidable _) hq_le]
      rfl
    have hEqOut : ∀ q ∈ C_out,
        E_box q = π_sd (π_split (B_cup (flip_side (E_plus (q_rim q)),
          4 * max (|q 0|) (|q 1|) - 3))) := by
      intro q hq_Cout
      dsimp only [E_box]
      by_cases hq_le : max (|q 0|) (|q 1|) ≤ 3 / 4
      · rw [@if_pos (max (|q 0|) (|q 1|) ≤ 3 / 4) (Classical.propDecidable _) hq_le]
        have hmax_eq : max (|q 0|) (|q 1|) = 3 / 4 := le_antisymm hq_le hq_Cout.2
        have hτ0 : 4 * max (|q 0|) (|q 1|) - 3 = 0 := by rw [hmax_eq]; norm_num
        have hrim_eq : q_rim q = S_core_lin q := hConj2 q hq_Cout.1 hmax_eq
        rw [hτ0, hCupZero _ (hRimInDom q hq_Cout), hSplitFlip, hrim_eq]
      · rw [@if_neg (max (|q 0|) (|q 1|) ≤ 3 / 4) (Classical.propDecidable _) hq_le]
    have hContCoord0 : Continuous (fun q : R3 => q 0) := by
      have hEq : (fun q : R3 => q 0) = fun q : R3 => inner ℝ (BraidClosure.mkR3 1 0 0) q := by
        ext q; rw [hInnerMk]; ring
      rw [hEq]; exact continuous_const.inner continuous_id
    have hContCoord1 : Continuous (fun q : R3 => q 1) := by
      have hEq : (fun q : R3 => q 1) = fun q : R3 => inner ℝ (BraidClosure.mkR3 0 1 0) q := by
        ext q; rw [hInnerMk]; ring
      rw [hEq]; exact continuous_const.inner continuous_id
    have hContCoord2 : Continuous (fun q : R3 => q 2) := by
      have hEq : (fun q : R3 => q 2) = fun q : R3 => inner ℝ (BraidClosure.mkR3 0 0 1) q := by
        ext q; rw [hInnerMk]; ring
      rw [hEq]; exact continuous_const.inner continuous_id
    have hContMax : Continuous (fun q : R3 => max (|q 0|) (|q 1|)) :=
      (hContCoord0.abs).max (hContCoord1.abs)
    have hClosedCube : IsClosed (closedCube3 1) := by
      have hEq : closedCube3 1 =
          {q : R3 | |q 0| ≤ 1} ∩ ({q : R3 | |q 1| ≤ 1} ∩ {q : R3 | |q 2| ≤ 1}) := by
        ext q
        simp only [closedCube3, Set.mem_setOf_eq, Set.mem_inter_iff]
        constructor
        · intro h; exact ⟨h 0, h 1, h 2⟩
        · rintro ⟨h0, h1, h2⟩ i
          fin_cases i
          · exact h0
          · exact h1
          · exact h2
      rw [hEq]
      exact (isClosed_le hContCoord0.abs continuous_const).inter
        ((isClosed_le hContCoord1.abs continuous_const).inter
          (isClosed_le hContCoord2.abs continuous_const))
    let C_in : Set R3 := {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4}
    have hClosedCin : IsClosed C_in :=
      hClosedCube.inter (isClosed_le hContMax continuous_const)
    have hClosedCout : IsClosed C_out :=
      hClosedCube.inter (isClosed_le continuous_const hContMax)
    have hContEboxIn : ContinuousOn E_box C_in := by
      have hInnerCont : ContinuousOn (fun q => π_sd (π_split (E_plus (S_core_lin q)))) C_in :=
        (π_sd.comp π_split).continuous_of_finiteDimensional.comp_continuousOn
          (hContEplus.comp S_core_lin.continuous_of_finiteDimensional.continuousOn
            (fun q hq => hScoreCube q hq.1 hq.2))
      exact hInnerCont.congr (fun q hq => hEqIn q hq.1 hq.2)
    have hContEboxOut : ContinuousOn E_box C_out := by
      have hf1 : ContinuousOn (fun q => flip_side (E_plus (q_rim q))) C_out :=
        flip_side.continuous_of_finiteDimensional.comp_continuousOn
          (hContEplus.comp hContQrim (fun q hq => (hConj1 q hq).1))
      have hf2 : ContinuousOn (fun q : R3 => 4 * max (|q 0|) (|q 1|) - 3) C_out :=
        ((continuous_const.mul hContMax).sub continuous_const).continuousOn
      have hPair : ContinuousOn
          (fun q => (flip_side (E_plus (q_rim q)), 4 * max (|q 0|) (|q 1|) - 3)) C_out :=
        hf1.prodMk hf2
      have hMapsPair : Set.MapsTo
          (fun q => (flip_side (E_plus (q_rim q)), 4 * max (|q 0|) (|q 1|) - 3))
          C_out (D_dom ×ˢ Set.Icc (0 : ℝ) 1) := by
        intro q hq
        have hmax_hi : max (|q 0|) (|q 1|) ≤ 1 := max_le (hq.1 0) (hq.1 1)
        exact ⟨hRimInDom q hq, ⟨by linarith [hq.2], by linarith⟩⟩
      have hOuterCont : ContinuousOn
          (fun q => π_sd (π_split (B_cup (flip_side (E_plus (q_rim q)),
            4 * max (|q 0|) (|q 1|) - 3)))) C_out :=
        (π_sd.comp π_split).continuous_of_finiteDimensional.comp_continuousOn
          (hContBcup.comp hPair hMapsPair)
      exact hOuterCont.congr (fun q hq => hEqOut q hq)
    have hCubeUnion : closedCube3 1 = C_in ∪ C_out := by
      ext q
      simp only [C_in, C_out, Set.mem_union, Set.mem_setOf_eq]
      constructor
      · intro hq
        rcases le_total (max (|q 0|) (|q 1|)) (3 / 4) with hle | hge
        · exact Or.inl ⟨hq, hle⟩
        · exact Or.inr ⟨hq, hge⟩
      · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
    have hContEbox : ContinuousOn E_box (closedCube3 1) := by
      rw [hCubeUnion]
      exact hContEboxIn.union_of_isClosed hContEboxOut hClosedCin hClosedCout
    have hSplitCoordLe : ∀ z ∈ M_split.carrier, ∀ u : Fin (K_sd.n + X₀_sd.card),
        z u ≤ (π_split z) (fc1s1ProjVert K_sd X₀_sd u) := by
      intro z hz u
      rcases hz with ⟨t', _, hz_nonneg, _, _⟩
      set v := fc1s1ProjVert K_sd X₀_sd u
      have hApply : (π_split z) v =
          ∑ u' : Fin (K_sd.n + X₀_sd.card),
            z u' * ((Pi.single (fc1s1ProjVert K_sd X₀_sd u') (1 : ℝ) : Fin K_sd.n → ℝ) v) := by
        change (∑ u' : Fin (K_sd.n + X₀_sd.card),
          z u' • (Pi.single (fc1s1ProjVert K_sd X₀_sd u') (1 : ℝ) : Fin K_sd.n → ℝ)) v = _
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul]
      rw [hApply]
      have hTermU : z u =
          z u * ((Pi.single (fc1s1ProjVert K_sd X₀_sd u) (1 : ℝ) : Fin K_sd.n → ℝ) v) := by
        simp [v]
      rw [hTermU]
      exact Finset.single_le_sum
        (f := fun u' : Fin (K_sd.n + X₀_sd.card) =>
          z u' * ((Pi.single (fc1s1ProjVert K_sd X₀_sd u') (1 : ℝ) : Fin K_sd.n → ℝ) v))
        (fun u' _ => mul_nonneg (hz_nonneg u') (by simp only [Pi.single_apply]; split_ifs <;> norm_num))
        (Finset.mem_univ u)
    have hBdrySubCarrier : K_sd.bdryCarrier ⊆ K_sd.carrier := by
      intro w ⟨f_b, ⟨_, hlen⟩, hw_fb⟩
      set L := K_sd.tets.filter (fun t => decide (f_b ⊆ zhTetFinset t))
      match hL : L with
      | [] =>
          simp at hlen
      | t_sd :: _ =>
          have ht_in_L : t_sd ∈ L := by rw [hL]; exact List.mem_cons_self
          obtain ⟨ht_mem, hsub_dec⟩ := List.mem_filter.mp ht_in_L
          have hsub : f_b ⊆ zhTetFinset t_sd := of_decide_eq_true hsub_dec
          exact ⟨t_sd, ht_mem, hw_fb.1, hw_fb.2.1,
            fun i hi => hw_fb.2.2 i (fun hif => hi (hsub hif))⟩
    have hOuterFull : ∀ q ∈ closedCube3 1, 3 / 4 < max (|q 0|) (|q 1|) →
        let τ := 4 * max (|q 0|) (|q 1|) - 3
        let z := B_cup (flip_side (E_plus (q_rim q)), τ)
        0 < τ ∧ τ ≤ 1 ∧
        z ∈ M_split.carrier ∧
        E_box q = π_sd (π_split z) ∧
        (∑ a ∈ X₀_sd, z (emb_opp a)) = 1 - min (1 / 8) η_col * τ ∧
        π_split z ∉ S_sd_all ∧
        E_box q ∈ K.carrier \ K.bdryCarrier ∧
        E_box q ∉ S_all ∧
        ι_K (E_box q) ∉ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_mid ∧
        (∃ a ∈ X₀_sd, 0 < z (emb_opp a)) := by
      intro q hq_cube hq_gt
      have hq_Cout : q ∈ C_out := ⟨hq_cube, le_of_lt hq_gt⟩
      have hmax_hi : max (|q 0|) (|q 1|) ≤ 1 := max_le (hq_cube 0) (hq_cube 1)
      set τ := 4 * max (|q 0|) (|q 1|) - 3 with hτ_def
      have hτ_pos : 0 < τ := by linarith [hτ_def]
      have hτ_le1 : τ ≤ 1 := by linarith [hτ_def]
      have hτ_Icc : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hτ_pos, hτ_le1⟩
      have hz0_dom : flip_side (E_plus (q_rim q)) ∈ D_dom := hRimInDom q hq_Cout
      set z := B_cup (flip_side (E_plus (q_rim q)), τ)
      obtain ⟨hz_car, hz_opp_sum, hz_side_sum, ⟨a, ha_Csd, ha_not_bdry, ha_pos⟩⟩ :=
        hCupCarrier _ hz0_dom τ hτ_Icc
      have ha_X0sd : a ∈ X₀_sd := (hCompSd C_star hCstarComp).2.1 ha_Csd
      have hEbox_z : E_box q = π_sd (π_split z) := hEqOut q hq_Cout
      have hw_sd_car : π_split z ∈ K_sd.carrier := by
        rw [← hImgSplitCarrier]; exact ⟨z, hz_car, rfl⟩
      have hw_K_car : E_box q ∈ K.carrier := by
        rw [hEbox_z, ← hImgKsdCarrier]; exact ⟨π_split z, hw_sd_car, rfl⟩
      have hEpsColPos : 0 < min (1 / 8 : ℝ) η_col := lt_min (by norm_num) hEtaCol.1
      have hMuLt1 : fc1sMu K_sd X₀_sd (π_split z) < 1 := by
        rw [hMuSplit z]
        have hSumFlip : (∑ x ∈ X₀_sd, z (fc1s1EmbNeg K_sd X₀_sd x)) +
              (∑ x ∈ X₀_sd, z (fc1s1EmbPos K_sd X₀_sd x)) =
            (∑ x ∈ X₀_sd, z (emb_opp x)) + (∑ x ∈ X₀_sd, z (emb_side x)) := by
          dsimp only [emb_opp, emb_side]
          rcases hEpsStar with hEps | hEps <;> simp [hEps, add_comm]
        rw [hSumFlip, hz_opp_sum, hz_side_sum, add_zero]
        nlinarith [mul_pos hEpsColPos hτ_pos]
      obtain ⟨_, hMuEq1Iff, hSdIffSall⟩ := hMuSpec (π_split z) hw_sd_car
      have hNotSsd : π_split z ∉ S_sd_all := by
        intro hMem
        have h1 := hMuEq1Iff.mpr hMem
        linarith
      have hNotSall : E_box q ∉ S_all := by
        rw [hEbox_z]
        exact fun hMem => hNotSsd (hSdIffSall.mpr hMem)
      have hPosProj : 0 < (π_split z) a := by
        have hle := hSplitCoordLe z hz_car (emb_opp a)
        rw [hProjOpp a] at hle
        linarith
      have hNotKBdry : E_box q ∉ K.bdryCarrier := by
        rw [hEbox_z, ← hImgKsdBdry]
        rintro ⟨w_b, hw_b_bdry, hw_b_eq⟩
        have hw_b_car : w_b ∈ K_sd.carrier := hBdrySubCarrier hw_b_bdry
        have hw_eq : w_b = π_split z := hInjPiSd hw_b_car hw_sd_car hw_b_eq
        rcases hw_b_bdry with ⟨f_b, hf_b_bdry, _, _, hw_b_supp⟩
        rw [hw_eq] at hw_b_supp
        have ha_in_fb : a ∈ f_b := by
          by_contra ha_not_fb
          have h0 := hw_b_supp a ha_not_fb
          linarith
        apply ha_not_bdry
        rw [hVbdryMem]
        exact ⟨f_b, hf_b_bdry, by rw [hProjOpp a]; exact ha_in_fb⟩
      have hNotTetMid : ι_K (E_box q) ∉ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_mid := by
        rcases hz_car with ⟨t', ht'_mem, hz_t'⟩
        obtain ⟨t_sd, ht_sd_mem, ht_sd_img, _, _⟩ := hTetSplit t' ht'_mem
        have hw_sd_tet : π_split z ∈ zhSimplexCarrier K_sd.n (zhTetFinset t_sd) := by
          rw [← ht_sd_img]; exact ⟨z, hz_t', rfl⟩
        have ha_in_tsd : a ∈ zhTetFinset t_sd := by
          by_contra ha_not_tsd
          have h0 := hw_sd_tet.2.2 a ha_not_tsd
          linarith
        have hNonemptySd : (zhTetFinset t_sd ∩ X₀_sd).Nonempty :=
          ⟨a, Finset.mem_inter.mpr ⟨ha_in_tsd, ha_X0sd⟩⟩
        obtain ⟨t, ht_mem, ht_sub, ht_nonempty⟩ := hTetSd t_sd ht_sd_mem
        have hNonemptyK : (zhTetFinset t ∩ X₀).Nonempty := ht_nonempty hNonemptySd
        have hw_K_tet : E_box q ∈ zhSimplexCarrier K.n (zhTetFinset t) := by
          rw [hEbox_z]; exact ht_sub ⟨π_split z, hw_sd_tet, rfl⟩
        exact Set.disjoint_left.mp (hTetAvoidMid t ht_mem hNonemptyK)
          ⟨E_box q, hw_K_tet, rfl⟩
      exact ⟨hτ_pos, hτ_le1, hz_car, hEbox_z, hz_opp_sum, hNotSsd,
        ⟨hw_K_car, hNotKBdry⟩, hNotSall, hNotTetMid, ⟨a, ha_X0sd, ha_pos⟩⟩
    have hImgInt : E_box '' closedCube3 1 ⊆ K.carrier \ K.bdryCarrier := by
      rintro _ ⟨q, hq_cube, rfl⟩
      by_cases hq_le : max (|q 0|) (|q 1|) ≤ 3 / 4
      · rw [hEqIn q hq_cube hq_le]
        exact hSafeKCarrier ⟨S_core_lin q, hScoreCube q hq_cube hq_le, rfl⟩
      · exact (hOuterFull q hq_cube (lt_of_not_ge hq_le)).2.2.2.2.2.2.1
    have hDisjMid : Disjoint (ι_K '' (E_box '' closedCube3 1))
        (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_mid) := by
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨q, hq_cube, rfl⟩, rfl⟩
      by_cases hq_le : max (|q 0|) (|q 1|) ≤ 3 / 4
      · rw [hEqIn q hq_cube hq_le]
        exact Set.disjoint_left.mp hSafeKAvoidMid
          ⟨E_safe_K (S_core_lin q), ⟨S_core_lin q, hScoreCube q hq_cube hq_le, rfl⟩, rfl⟩
      · exact (hOuterFull q hq_cube (lt_of_not_ge hq_le)).2.2.2.2.2.2.2.2.1
    have hScoreMax : ∀ q : R3,
        max (|(S_core_lin q) 0|) (|(S_core_lin q) 1|) = (4 / 3 : ℝ) * max (|q 0|) (|q 1|) := by
      intro q
      change max (|(4 / 3 : ℝ) * q 0|) (|(4 / 3 : ℝ) * q 1|) = _
      have hc : (0 : ℝ) ≤ 4 / 3 := by norm_num
      rw [abs_mul, abs_mul, abs_of_nonneg hc]
      rcases le_total (|q 0|) (|q 1|) with h | h
      · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h hc)]
      · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h hc)]
    have hSallIff : ∀ q ∈ closedCube3 1, E_box q ∈ S_all ↔ max (|q 0|) (|q 1|) = 3 / 4 := by
      intro q hq_cube
      by_cases hq_le : max (|q 0|) (|q 1|) ≤ 3 / 4
      · rw [hEqIn q hq_cube hq_le]
        change E_safe_K (S_core_lin q) ∈ S_all ↔ _
        rw [hSafeKSall (S_core_lin q) (hScoreCube q hq_cube hq_le), hScoreMax q]
        constructor <;> intro h <;> linarith
      · have hgt : 3 / 4 < max (|q 0|) (|q 1|) := lt_of_not_ge hq_le
        have hNot := (hOuterFull q hq_cube hgt).2.2.2.2.2.2.2.1
        exact ⟨fun h => False.elim (hNot h), fun h => by linarith⟩
    have hSCstarOn34 : ∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) = 3 / 4 → E_box q ∈ S_Cstar := by
      intro q hq_cube hq_eq
      have hq_le : max (|q 0|) (|q 1|) ≤ 3 / 4 := le_of_eq hq_eq
      rw [hEqIn q hq_cube hq_le]
      apply hSafeKSCstar (S_core_lin q) (hScoreCube q hq_cube hq_le)
      rw [hScoreMax q, hq_eq]
      norm_num
    have hSqRimEq : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        E_box ((3 / 4 : ℝ) • zhSqRim s) = E_safe_K (zhSqRim s) := by
      intro s ⟨hs0, hs1⟩
      have hv_spec : zhSqRim s ∈ closedCube3 1 ∧ (zhSqRim s) 2 = 0 := by
        unfold zhSqRim
        split_ifs with h1 h2 h3
        · refine ⟨fun i => ?_, by simp [BraidClosure.mkR3]⟩
          fin_cases i <;> simp [BraidClosure.mkR3] <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
        · refine ⟨fun i => ?_, by simp [BraidClosure.mkR3]⟩
          fin_cases i <;> simp [BraidClosure.mkR3] <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
        · refine ⟨fun i => ?_, by simp [BraidClosure.mkR3]⟩
          fin_cases i <;> simp [BraidClosure.mkR3] <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
        · refine ⟨fun i => ?_, by simp [BraidClosure.mkR3]⟩
          fin_cases i <;> simp [BraidClosure.mkR3] <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
      obtain ⟨hv_cube, hv2⟩ := hv_spec
      set q := (3 / 4 : ℝ) • zhSqRim s
      have hq0_abs : |q 0| ≤ 3 / 4 := by
        change |(3 / 4 : ℝ) * (zhSqRim s) 0| ≤ 3 / 4
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
        linarith [hv_cube 0]
      have hq1_abs : |q 1| ≤ 3 / 4 := by
        change |(3 / 4 : ℝ) * (zhSqRim s) 1| ≤ 3 / 4
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
        linarith [hv_cube 1]
      have hq2_zero : q 2 = 0 := by
        change (3 / 4 : ℝ) * (zhSqRim s) 2 = 0
        rw [hv2, mul_zero]
      have hq_cube : q ∈ closedCube3 1 := by
        intro i
        fin_cases i
        · change |q 0| ≤ 1; linarith
        · change |q 1| ≤ 1; linarith
        · change |q 2| ≤ 1; rw [hq2_zero]; norm_num
      have hq_max : max (|q 0|) (|q 1|) ≤ 3 / 4 := max_le hq0_abs hq1_abs
      rw [hEqIn q hq_cube hq_max]
      have hScoreQ : BraidClosure.mkR3 ((4 / 3 : ℝ) * q 0) ((4 / 3 : ℝ) * q 1) (q 2) =
          zhSqRim s := by
        ext i
        fin_cases i
        · change (BraidClosure.mkR3 _ _ _) 0 = (zhSqRim s) 0
          simp [BraidClosure.mkR3, q]; ring
        · change (BraidClosure.mkR3 _ _ _) 1 = (zhSqRim s) 1
          simp [BraidClosure.mkR3, q]; ring
        · change (BraidClosure.mkR3 _ _ _) 2 = (zhSqRim s) 2
          simp [BraidClosure.mkR3, hq2_zero, hv2]
      rw [hScoreQ]
    have hNotNullEbox : ¬ IsZHNullhomotopicLoopIn S_Cstar
        (fun s => E_box ((3 / 4 : ℝ) • zhSqRim s)) := by
      rintro ⟨H, p₀, hp₀, hContH, hImH, hPerH, hEndH⟩
      exact hNotNullSafeK ⟨H, p₀, hp₀, hContH, hImH, hPerH,
        fun t ht => ⟨(hEndH t ht).1.trans (hSqRimEq t ht), (hEndH t ht).2⟩⟩
    have hIntFromNotSsd : ∀ (z : Fin (K_sd.n + X₀_sd.card) → ℝ),
        z ∈ M_split.carrier → π_split z ∉ S_sd_all →
        z ∈ M_split.carrier \ (S_neg_all ∪ S_pos_all) := by
      intro z hz_car hz_not
      dsimp only [S_sd_all] at hz_not
      refine ⟨hz_car, ?_⟩
      rintro (hz_neg | hz_pos)
      · apply hz_not; rw [← hImgSneg]; exact ⟨z, hz_neg, rfl⟩
      · apply hz_not; rw [← hImgSpos]; exact ⟨z, hz_pos, rfl⟩
    have hLiftSplitEq : ∀ (z₁ z₂ : Fin (K_sd.n + X₀_sd.card) → ℝ),
        z₁ ∈ M_split.carrier → z₂ ∈ M_split.carrier →
        π_split z₂ ∉ S_sd_all →
        π_sd (π_split z₁) = π_sd (π_split z₂) →
        z₁ = z₂ := by
      intro z₁ z₂ hz₁ hz₂ hz₂_not hEqK
      have hw₁ : π_split z₁ ∈ K_sd.carrier := by rw [← hImgSplitCarrier]; exact ⟨z₁, hz₁, rfl⟩
      have hw₂ : π_split z₂ ∈ K_sd.carrier := by rw [← hImgSplitCarrier]; exact ⟨z₂, hz₂, rfl⟩
      have hEqSd : π_split z₁ = π_split z₂ := hInjPiSd hw₁ hw₂ hEqK
      have hz₁_not : π_split z₁ ∉ S_sd_all := by rwa [hEqSd]
      exact hInjSplitInt (hIntFromNotSsd z₁ hz₁ hz₁_not) (hIntFromNotSsd z₂ hz₂ hz₂_not) hEqSd
    have hNoCross : ∀ q_in ∈ closedCube3 1, max (|q_in 0|) (|q_in 1|) ≤ 3 / 4 →
        ∀ q_out ∈ closedCube3 1, 3 / 4 < max (|q_out 0|) (|q_out 1|) →
        E_box q_in ≠ E_box q_out := by
      intro q_in hqin_cube hqin_le q_out hqout_cube hqout_gt hEq
      have hOut := hOuterFull q_out hqout_cube hqout_gt
      obtain ⟨hτ_pos, hτ_le1, hz_out_car, hEout_eq, hz_out_opp, hz_out_not, _⟩ := hOut
      set x_in := S_core_lin q_in
      have hxin_cube : x_in ∈ closedCube3 1 := hScoreCube q_in hqin_cube hqin_le
      have hzin_car : E_plus x_in ∈ M_split.carrier := hEplusCarrier ⟨x_in, hxin_cube, rfl⟩
      have hEin_eq : E_box q_in = π_sd (π_split (E_plus x_in)) := hEqIn q_in hqin_cube hqin_le
      rw [hEin_eq, hEout_eq] at hEq
      have hz_eq := hLiftSplitEq (E_plus x_in) _ hzin_car hz_out_car hz_out_not hEq
      have hOppLe := hCoreOppBound x_in hxin_cube
      rw [hz_eq, hz_out_opp] at hOppLe
      have hEpsLe : min (1 / 8 : ℝ) η_col ≤ η_col := min_le_right _ _
      have hEpsNonneg : 0 ≤ min (1 / 8 : ℝ) η_col := le_min (by norm_num) (le_of_lt hEtaCol.1)
      have hMulLe : min (1 / 8 : ℝ) η_col * (4 * max (|q_out 0|) (|q_out 1|) - 3) ≤ η_col := by
        calc min (1 / 8 : ℝ) η_col * (4 * max (|q_out 0|) (|q_out 1|) - 3)
            ≤ min (1 / 8 : ℝ) η_col * 1 := mul_le_mul_of_nonneg_left hτ_le1 hEpsNonneg
          _ = min (1 / 8 : ℝ) η_col := mul_one _
          _ ≤ η_col := hEpsLe
      linarith [hEtaCol.1]
    have hInjEbox : Set.InjOn E_box (closedCube3 1) := by
      intro q₁ hq₁ q₂ hq₂ hEq
      by_cases h1 : max (|q₁ 0|) (|q₁ 1|) ≤ 3 / 4 <;>
        by_cases h2 : max (|q₂ 0|) (|q₂ 1|) ≤ 3 / 4
      · rw [hEqIn q₁ hq₁ h1, hEqIn q₂ hq₂ h2] at hEq
        have hScEq : S_core_lin q₁ = S_core_lin q₂ :=
          hInjSafeK (hScoreCube q₁ hq₁ h1) (hScoreCube q₂ hq₂ h2) hEq
        have hc0 : (S_core_lin q₁) 0 = (S_core_lin q₂) 0 := congrArg (fun v : R3 => v 0) hScEq
        have hc1 : (S_core_lin q₁) 1 = (S_core_lin q₂) 1 := congrArg (fun v : R3 => v 1) hScEq
        have hc2 : (S_core_lin q₁) 2 = (S_core_lin q₂) 2 := congrArg (fun v : R3 => v 2) hScEq
        simp only [S_core_lin, LinearMap.coe_mk, AddHom.coe_mk, BraidClosure.mkR3, WithLp.ofLp_toLp,
           Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, Fin.val_two,
          OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at hc0 hc1 hc2
        ext i
        fin_cases i
        · change q₁ 0 = q₂ 0; linarith
        · change q₁ 1 = q₂ 1; linarith
        · change q₁ 2 = q₂ 2; linarith
      · exact False.elim (hNoCross q₁ hq₁ h1 q₂ hq₂ (lt_of_not_ge h2) hEq)
      · exact False.elim (hNoCross q₂ hq₂ h2 q₁ hq₁ (lt_of_not_ge h1) hEq.symm)
      · have hgt1 : 3 / 4 < max (|q₁ 0|) (|q₁ 1|) := lt_of_not_ge h1
        have hgt2 : 3 / 4 < max (|q₂ 0|) (|q₂ 1|) := lt_of_not_ge h2
        have hCout1 : q₁ ∈ C_out := ⟨hq₁, le_of_lt hgt1⟩
        have hCout2 : q₂ ∈ C_out := ⟨hq₂, le_of_lt hgt2⟩
        obtain ⟨hτ1_pos, hτ1_le1, hz1_car, hE1_eq, _, _, _⟩ := hOuterFull q₁ hq₁ hgt1
        obtain ⟨hτ2_pos, hτ2_le1, hz2_car, hE2_eq, _, hz2_not, _⟩ := hOuterFull q₂ hq₂ hgt2
        rw [hE1_eq, hE2_eq] at hEq
        have hz_eq := hLiftSplitEq _ _ hz1_car hz2_car hz2_not hEq
        have hp1_mem : (flip_side (E_plus (q_rim q₁)), 4 * max (|q₁ 0|) (|q₁ 1|) - 3) ∈
            D_dom ×ˢ Set.Icc (0 : ℝ) 1 := ⟨hRimInDom q₁ hCout1, ⟨le_of_lt hτ1_pos, hτ1_le1⟩⟩
        have hp2_mem : (flip_side (E_plus (q_rim q₂)), 4 * max (|q₂ 0|) (|q₂ 1|) - 3) ∈
            D_dom ×ˢ Set.Icc (0 : ℝ) 1 := ⟨hRimInDom q₂ hCout2, ⟨le_of_lt hτ2_pos, hτ2_le1⟩⟩
        have hPairEq := hInjBcup hp1_mem hp2_mem hz_eq
        obtain ⟨hFlipEq, hTauEq⟩ := Prod.mk.inj hPairEq
        have hMaxEq : max (|q₁ 0|) (|q₁ 1|) = max (|q₂ 0|) (|q₂ 1|) := by linarith
        have hEpEq : E_plus (q_rim q₁) = E_plus (q_rim q₂) := by
          rw [← hFlipSideInv (E_plus (q_rim q₁)), ← hFlipSideInv (E_plus (q_rim q₂)), hFlipEq]
        have hRimEq : q_rim q₁ = q_rim q₂ :=
          hInjEplus (hConj1 q₁ hCout1).1 (hConj1 q₂ hCout2).1 hEpEq
        have hRim0 : (q_rim q₁) 0 = (q_rim q₂) 0 := congrArg (fun v : R3 => v 0) hRimEq
        have hRim1 : (q_rim q₁) 1 = (q_rim q₂) 1 := congrArg (fun v : R3 => v 1) hRimEq
        have hRim2 : (q_rim q₁) 2 = (q_rim q₂) 2 := congrArg (fun v : R3 => v 2) hRimEq
        dsimp only [q_rim] at hRim0 hRim1 hRim2
        simp only [BraidClosure.mkR3, WithLp.ofLp_toLp, Fin.val_zero, ↓reduceIte, Fin.val_one,
          one_ne_zero, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at hRim0 hRim1 hRim2
        have hRhoEq : ssbccpRhoSym2D ((4 / 3 : ℝ) * q₁ 0) ((4 / 3 : ℝ) * q₁ 1) =
            ssbccpRhoSym2D ((4 / 3 : ℝ) * q₂ 0) ((4 / 3 : ℝ) * q₂ 1) :=
          Prod.ext hRim0 hRim1
        have hIEq : ((4 / 3 : ℝ) * q₁ 0, (4 / 3 : ℝ) * q₁ 1) =
            ((4 / 3 : ℝ) * q₂ 0, (4 / 3 : ℝ) * q₂ 1) := by
          rw [← hConj3 q₁ hCout1, ← hConj3 q₂ hCout2, hMaxEq, hRhoEq]
        obtain ⟨hq0_eq, hq1_eq⟩ := Prod.mk.inj hIEq
        ext i
        fin_cases i
        · change q₁ 0 = q₂ 0; linarith
        · change q₁ 1 = q₂ 1; linarith
        · change q₁ 2 = q₂ 2; exact hRim2
    refine ⟨flip_side, E_box, hFlipBridge, hContEbox, hInjEbox, hImgInt, hDisjMid,
      hSallIff, hSCstarOn34, hNotNullEbox, hEqIn, hEqOut, ?_⟩
    intro q hq_cube hq_gt
    obtain ⟨_, _, hz_car, hE_eq, _, hz_not, _, _, _, hex_a⟩ := hOuterFull q hq_cube hq_gt
    exact ⟨_, hz_car, hE_eq, hz_not, hex_a⟩
  
  have hPillar3 : ∀
      (C_sd : Finset (Fin K_sd.n))
      (ε_col : ℝ)
      (flip_side : (Fin (K_sd.n + X₀_sd.card) → ℝ) →ₗ[ℝ] (Fin (K_sd.n + X₀_sd.card) → ℝ))
      (E_box : R3 → (Fin K.n → ℝ))
      (chambers : List (PolyCell3 × (R3 →ᵃ[ℝ] R3) × (R3 →ᵃ[ℝ] ℝ)))
      (pullbackCell : (R3 →ᵃ[ℝ] R3) → PolyCell3 → PolyCell3),
      (∀ (M : R3 →ᵃ[ℝ] R3) (H : PolyCell3),
        polyCellSet (pullbackCell M H) = M ⁻¹' polyCellSet H) →
      (∀ pieces : List (PolyCell3 × (R3 →ᵃ[ℝ] (Fin K.n → ℝ)) ×
          (Fin K.n × Fin K.n × Fin K.n × Fin K.n)),
        (∀ pc ∈ pieces, pc.2.2 ∈ K.tets ∧
          Set.EqOn E_box pc.2.1 (polyCellSet pc.1) ∧
          E_box '' polyCellSet pc.1 ⊆ zhSimplexCarrier K.n (zhTetFinset pc.2.2)) →
        (∀ q ∈ closedCube3 1, ∃ pc ∈ pieces, q ∈ polyCellSet pc.1) →
        ∃ cells_E : List PolyCell3,
          IsPolyCellPartition (closedCube3 1) cells_E ∧
          ∀ H ∈ cells_E,
            (∃ A_H : R3 →ᵃ[ℝ] (Fin K.n → ℝ), Set.EqOn E_box A_H (polyCellSet H)) ∧
            (∃ t ∈ K.tets, E_box '' polyCellSet H ⊆ zhSimplexCarrier K.n (zhTetFinset t))) →
      let M_split := fc1s1BuildSplitMan K_sd X₀_sd σ_sd
      let π_split := fc1s1SplitPi K_sd X₀_sd
      let emb_side := if ε_star = 1 then fc1s1EmbPos K_sd X₀_sd else fc1s1EmbNeg K_sd X₀_sd
      let emb_opp := if ε_star = 1 then fc1s1EmbNeg K_sd X₀_sd else fc1s1EmbPos K_sd X₀_sd
      let S_C_side := surf2Carrier M_split.n
        (((fc1SurfTris K_sd X₀_sd).filter (fun f => decide (f ⊆ C_sd))).map
          (fun f => f.image emb_side))
      let S_C_opp := surf2Carrier M_split.n
        (((fc1SurfTris K_sd X₀_sd).filter (fun f => decide (f ⊆ C_sd))).map
          (fun f => f.image emb_opp))
      let C_out : Set R3 := {q : R3 | q ∈ closedCube3 1 ∧ 3 / 4 ≤ max (|q 0|) (|q 1|)}
      let q_rim : R3 → R3 := fun q =>
        let rim := ssbccpRhoSym2D ((4 / 3 : ℝ) * q 0) ((4 / 3 : ℝ) * q 1)
        BraidClosure.mkR3 rim.1 rim.2 (q 2)
      (∀ q ∈ C_out, q_rim q ∈ closedCube3 1 ∧ max (|(q_rim q) 0|) (|(q_rim q) 1|) = 1) →
      (∀ c ∈ chambers, polyCellSet c.1 ⊆ C_out ∧
        (∀ q ∈ polyCellSet c.1, q_rim q = c.2.1 q ∧ 4 * max (|q 0|) (|q 1|) - 3 = c.2.2 q)) →
      (∀ q ∈ C_out, ∃ c ∈ chambers, q ∈ polyCellSet c.1) →
      Function.Injective emb_opp →
      (∀ t' ∈ M_split.tets, ∃ t_sd ∈ K_sd.tets,
        π_split '' zhSimplexCarrier M_split.n (zhTetFinset t') =
          zhSimplexCarrier K_sd.n (zhTetFinset t_sd)) →
      (∀ t_sd ∈ K_sd.tets, ∃ t ∈ K.tets,
        π_sd '' zhSimplexCarrier K_sd.n (zhTetFinset t_sd) ⊆
          zhSimplexCarrier K.n (zhTetFinset t)) →
      (∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 →
        E_plus x ∈ S_C_side ∧ (∑ u ∈ V_bdry_split, E_plus x u) < 1 / 4) →
      IsPolyCellPartition (closedCube3 1) cells_core →
      (∀ H ∈ cells_core,
        (∃ A'_H : R3 →ᵃ[ℝ] (Fin M_split.n → ℝ), Set.EqOn E_plus A'_H (polyCellSet H)) ∧
        (∃ t'_H ∈ M_split.tets,
          E_plus '' polyCellSet H ⊆ zhSimplexCarrier M_split.n (zhTetFinset t'_H))) →
      Cut2SHDualCupMapSpec K_sd X₀_sd σ_sd V_bdry_split C_sd ε_star ε_col B_cup →
      (∀ z ∈ S_C_side, flip_side z ∈ S_C_opp ∧
        (∑ v ∈ V_bdry_split, flip_side z v) = (∑ v ∈ V_bdry_split, z v)) →
      (∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) ≤ 3 / 4 →
        E_box q = π_sd (π_split (E_plus
          (BraidClosure.mkR3 ((4 / 3 : ℝ) * q 0) ((4 / 3 : ℝ) * q 1) (q 2))))) →
      (∀ q ∈ C_out,
        E_box q = π_sd (π_split (B_cup (flip_side (E_plus (q_rim q)),
          4 * max (|q 0|) (|q 1|) - 3)))) →
      ∃ cells_E : List PolyCell3,
        IsPolyCellPartition (closedCube3 1) cells_E ∧
        ∀ H ∈ cells_E,
          (∃ A_H : R3 →ᵃ[ℝ] (Fin K.n → ℝ), Set.EqOn E_box A_H (polyCellSet H)) ∧
          (∃ t ∈ K.tets, E_box '' polyCellSet H ⊆ zhSimplexCarrier K.n (zhTetFinset t)) := by
    clear W₁₁ t₀ X₁ r₃ c₁ ι_K X₀ ψ_K C_sd_of C_star α_mid α₂ η_col
      hOcSplit hSplit hCore hCup hPillar1 hPillar2
    intro C_sd ε_col flip_side E_box chambers pullbackCell hPull hCoverEngine
      M_split π_split emb_side emb_opp S_C_side S_C_opp C_out q_rim
      hRimMem hChSpec hChCov hInjOpp hTetSplit hTetSd hRimPlus hPartCore hCellsCore
      hCup hFlipBridge hEqIn hEqOut
    have hInnerMk : ∀ (a b c : ℝ) (q : R3),
        inner ℝ (BraidClosure.mkR3 a b c) q = a * q 0 + b * q 1 + c * q 2 := by
      intro a b c q
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [BraidClosure.mkR3]
      ring
    have hPolyAppend : ∀ H₁ H₂ : PolyCell3,
        polyCellSet (H₁ ++ H₂) = polyCellSet H₁ ∩ polyCellSet H₂ := by
      intro H₁ H₂
      ext q
      simp [polyCellSet, List.mem_append, or_imp, forall_and]
    have hTetChain : ∀ t' ∈ M_split.tets, ∃ t ∈ K.tets,
        ∀ z ∈ zhSimplexCarrier M_split.n (zhTetFinset t'),
          π_sd (π_split z) ∈ zhSimplexCarrier K.n (zhTetFinset t) := by
      intro t' ht'
      obtain ⟨t_sd, ht_sd, hImg1⟩ := hTetSplit t' ht'
      obtain ⟨t, ht, hImg2⟩ := hTetSd t_sd ht_sd
      refine ⟨t, ht, fun z hz => hImg2 ⟨π_split z, ?_, rfl⟩⟩
      rw [← hImg1]
      exact ⟨z, hz, rfl⟩
    let tetKOf : {t' // t' ∈ M_split.tets} → (Fin K.n × Fin K.n × Fin K.n × Fin K.n) :=
      fun ⟨t', ht'⟩ => Classical.choose (hTetChain t' ht')
    have hTetKOf : ∀ (t' : Fin M_split.n × Fin M_split.n × Fin M_split.n × Fin M_split.n)
        (ht' : t' ∈ M_split.tets),
        tetKOf ⟨t', ht'⟩ ∈ K.tets ∧
        ∀ z ∈ zhSimplexCarrier M_split.n (zhTetFinset t'),
          π_sd (π_split z) ∈ zhSimplexCarrier K.n (zhTetFinset (tetKOf ⟨t', ht'⟩)) :=
      fun t' ht' => Classical.choose_spec (hTetChain t' ht')
    let e₀ : R3 := BraidClosure.mkR3 1 0 0
    let e₁ : R3 := BraidClosure.mkR3 0 1 0
    let e₂ : R3 := BraidClosure.mkR3 0 0 1
    let halfspaceOfAff : (R3 →ᵃ[ℝ] ℝ) → ℝ → (R3 × ℝ) :=
      fun L d => (BraidClosure.mkR3 (L.linear e₀) (L.linear e₁) (L.linear e₂), d - L 0)
    have hHalfspaceAff : ∀ (L : R3 →ᵃ[ℝ] ℝ) (d : ℝ) (q : R3),
        inner ℝ (halfspaceOfAff L d).1 q ≤ (halfspaceOfAff L d).2 ↔ L q ≤ d := by
      intro L d q
      dsimp only [halfspaceOfAff]
      rw [hInnerMk]
      have hq_decomp : q = q 0 • e₀ + q 1 • e₁ + q 2 • e₂ := by
        ext i; fin_cases i <;> simp [e₀, e₁, e₂, BraidClosure.mkR3]
      have hLq : L q = L.linear q + L 0 := by
        simpa [vadd_eq_add] using L.map_vadd (0 : R3) q
      have hLin : L.linear q = q 0 * L.linear e₀ + q 1 * L.linear e₁ + q 2 * L.linear e₂ := by
        conv_lhs => rw [hq_decomp]
        simp [map_add, map_smul, smul_eq_mul]
      rw [hLq, hLin]
      constructor <;> intro h <;> linarith
    let S_core_lin : R3 →ₗ[ℝ] R3 :=
      { toFun := fun q => BraidClosure.mkR3 ((4 / 3 : ℝ) * q 0) ((4 / 3 : ℝ) * q 1) (q 2)
        map_add' := fun x y => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
        map_smul' := fun c x => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring }
    let S_core : R3 →ᵃ[ℝ] R3 := S_core_lin.toAffineMap
    let L_K : (Fin M_split.n → ℝ) →ᵃ[ℝ] (Fin K.n → ℝ) := (π_sd.comp π_split).toAffineMap
    have hBox34 : ∀ q : R3, q ∈ polyCellSet (ssbccpBoxCell (3 / 4) 1) ↔
        q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) ≤ 3 / 4 := by
      intro q
      simp only [polyCellSet, ssbccpBoxCell, closedCube3, Set.mem_setOf_eq, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hInnerMk, max_le_iff, abs_le]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        refine ⟨fun i => ?_, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        fin_cases i
        · change -1 ≤ q 0 ∧ q 0 ≤ 1; exact ⟨by linarith, by linarith⟩
        · change -1 ≤ q 1 ∧ q 1 ≤ 1; exact ⟨by linarith, by linarith⟩
        · change -1 ≤ q 2 ∧ q 2 ≤ 1; exact ⟨by linarith, by linarith⟩
      · rintro ⟨hq_cube, ⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩
        obtain ⟨h2a, h2b⟩ := hq_cube 2
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    let pieces_in : List (PolyCell3 × (R3 →ᵃ[ℝ] (Fin K.n → ℝ)) ×
        (Fin K.n × Fin K.n × Fin K.n × Fin K.n)) :=
      cells_core.attach.map fun ⟨H, hH⟩ =>
        let A'_H := Classical.choose (hCellsCore H hH).1
        let t'_H := Classical.choose (hCellsCore H hH).2
        let ht'_H := (Classical.choose_spec (hCellsCore H hH).2).1
        (ssbccpBoxCell (3 / 4) 1 ++ pullbackCell S_core H,
         L_K.comp (A'_H.comp S_core),
         tetKOf ⟨t'_H, ht'_H⟩)
    have hPiecesInValid : ∀ pc ∈ pieces_in, pc.2.2 ∈ K.tets ∧
        Set.EqOn E_box pc.2.1 (polyCellSet pc.1) ∧
        E_box '' polyCellSet pc.1 ⊆ zhSimplexCarrier K.n (zhTetFinset pc.2.2) := by
      intro pc hpc
      rcases List.mem_map.mp hpc with ⟨⟨H, hH⟩, _, rfl⟩
      set A'_H := Classical.choose (hCellsCore H hH).1
      have hA'_spec : Set.EqOn E_plus A'_H (polyCellSet H) :=
        Classical.choose_spec (hCellsCore H hH).1
      set t'_H := Classical.choose (hCellsCore H hH).2
      set ht'_H := (Classical.choose_spec (hCellsCore H hH).2).1
      have ht'_sub : E_plus '' polyCellSet H ⊆ zhSimplexCarrier M_split.n (zhTetFinset t'_H) :=
        (Classical.choose_spec (hCellsCore H hH).2).2
      obtain ⟨htK_mem, htK_push⟩ := hTetKOf t'_H ht'_H
      refine ⟨htK_mem, ?_, ?_⟩
      · intro q hq
        rw [hPolyAppend, Set.mem_inter_iff, hBox34, hPull] at hq
        obtain ⟨⟨hq_cube, hq_le⟩, hSq_H⟩ := hq
        have hEq1 := hEqIn q hq_cube hq_le
        have hEq2 := hA'_spec hSq_H
        change E_box q = π_sd (π_split (A'_H (S_core q)))
        rw [hEq1]
        exact congrArg (fun z => π_sd (π_split z)) hEq2
      · rintro _ ⟨q, hq, rfl⟩
        rw [hPolyAppend, Set.mem_inter_iff, hBox34, hPull] at hq
        obtain ⟨⟨hq_cube, hq_le⟩, hSq_H⟩ := hq
        rw [hEqIn q hq_cube hq_le]
        exact htK_push _ (ht'_sub ⟨S_core q, hSq_H, rfl⟩)
    have hPiecesInCov : ∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) ≤ 3 / 4 →
        ∃ pc ∈ pieces_in, q ∈ polyCellSet pc.1 := by
      intro q hq_cube hq_le
      have hSq_cube : S_core q ∈ closedCube3 1 := by
        intro i
        have h0 : |q 0| ≤ 3 / 4 := le_trans (le_max_left _ _) hq_le
        have h1 : |q 1| ≤ 3 / 4 := le_trans (le_max_right _ _) hq_le
        fin_cases i
        · change |(4 / 3 : ℝ) * q 0| ≤ 1
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3)]; linarith
        · change |(4 / 3 : ℝ) * q 1| ≤ 1
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3)]; linarith
        · change |q 2| ≤ 1; exact hq_cube 2
      have hSq_mem : S_core q ∈ {x : R3 | ∃ H ∈ cells_core, x ∈ polyCellSet H} := by
        rw [← hPartCore.2.2]; exact hSq_cube
      rcases hSq_mem with ⟨H, hH, hSq_H⟩
      refine ⟨_, List.mem_map.mpr ⟨⟨H, hH⟩, List.mem_attach _ _, rfl⟩, ?_⟩
      rw [hPolyAppend, Set.mem_inter_iff, hBox34, hPull]
      exact ⟨⟨hq_cube, hq_le⟩, hSq_H⟩
    let C_opp := C_sd.image emb_opp
    let tris_C_opp := ((fc1SurfTris K_sd X₀_sd).filter (fun f => decide (f ⊆ C_sd))).map
      (fun f => f.image emb_opp)
    let V_act := (C_opp \ V_bdry_split).filter (fun u => decide (∃ f' ∈ tris_C_opp, u ∈ f'))
    obtain ⟨hDomSub, _, _, _, _, hPrismSpec⟩ := hCup
    have hBaryRecon : ∀ (u u₁ u₂ : Fin M_split.n),
        u₁ ≠ u → u₂ ≠ u → u₁ ≠ u₂ →
        ∀ z ∈ S_C_opp,
          1 ≤ z u + z u₁ + z u₂ →
          z u₂ ≤ z u₁ →
          z u₁ ≤ z u →
          let x₀ := 2 * (z u₁ - z u₂)
          let x₁ := 3 * z u₂
          (1 - x₀ - x₁) • (Pi.single u (1 : ℝ) : Fin M_split.n → ℝ) +
            x₀ • simpBarycenter M_split.n {u, u₁} +
            x₁ • simpBarycenter M_split.n {u, u₁, u₂} = z := by
      intro u u₁ u₂ hu1 hu2 hu12 z hz_surf hsum3 h21 h10
      rcases hz_surf with ⟨f_z, _, hz_nonneg, hz_sum1, _⟩
      let S₃ : Finset (Fin M_split.n) := {u, u₁, u₂}
      have hu_not : u ∉ ({u₁, u₂} : Finset (Fin M_split.n)) := by
        simp [hu1.symm, hu2.symm]
      have hu1_not : u₁ ∉ ({u₂} : Finset (Fin M_split.n)) := by
        simp [hu12]
      have hcard2 : ({u, u₁} : Finset (Fin M_split.n)).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hu1.symm]), Finset.card_singleton]
      have hcard3 : ({u, u₁, u₂} : Finset (Fin M_split.n)).card = 3 := by
        rw [Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hu1_not,
          Finset.card_singleton]
      have hsum_S3 : ∑ j ∈ S₃, z j = z u + z u₁ + z u₂ := by
        dsimp only [S₃]
        rw [Finset.sum_insert hu_not, Finset.sum_insert hu1_not, Finset.sum_singleton, add_assoc]
      have hsplit_univ : (∑ j ∈ Finset.univ \ S₃, z j) + (∑ j ∈ S₃, z j) = 1 := by
        rw [Finset.sum_sdiff (Finset.subset_univ S₃), hz_sum1]
      have hrest_nonneg : 0 ≤ ∑ j ∈ Finset.univ \ S₃, z j :=
        Finset.sum_nonneg (fun j _ => hz_nonneg j)
      have hrest_zero : ∑ j ∈ Finset.univ \ S₃, z j = 0 := by linarith
      have hsum3_eq1 : z u + z u₁ + z u₂ = 1 := by linarith
      have hzero_out : ∀ j : Fin M_split.n, j ∉ S₃ → z j = 0 := by
        intro j hj
        have hj_mem : j ∈ Finset.univ \ S₃ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hz_nonneg k)).mp hrest_zero j hj_mem
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter, hcard2, hcard3]
      by_cases hju : j = u
      · subst hju
        have hm2 : j ∈ ({j, u₁} : Finset (Fin M_split.n)) := by simp
        have hm3 : j ∈ ({j, u₁, u₂} : Finset (Fin M_split.n)) := by simp
        simp only [Pi.single_eq_same, hm2, hm3, ↓reduceIte]
        norm_num
        linarith
      · by_cases hju1 : j = u₁
        · subst hju1
          have hm2 : j ∈ ({u, j} : Finset (Fin M_split.n)) := by simp
          have hm3 : j ∈ ({u, j, u₂} : Finset (Fin M_split.n)) := by simp
          simp only [Pi.single_eq_of_ne hju, hm2, hm3, ↓reduceIte]
          norm_num
          linarith
        · by_cases hju2 : j = u₂
          · subst hju2
            have hm2 : j ∉ ({u, u₁} : Finset (Fin M_split.n)) := by simp [hju, hju1]
            have hm3 : j ∈ ({u, u₁, j} : Finset (Fin M_split.n)) := by simp
            simp only [Pi.single_eq_of_ne hju, hm2, hm3, ↓reduceIte]
            ring
          · have hm2 : j ∉ ({u, u₁} : Finset (Fin M_split.n)) := by simp [hju, hju1]
            have hm3 : j ∉ ({u, u₁, u₂} : Finset (Fin M_split.n)) := by simp [hju, hju1, hju2]
            have hj0 : z j = 0 := hzero_out j hm3
            simp only [Pi.single_eq_of_ne hju, hm2, hm3, ↓reduceIte, hj0]
            ring
    let linNegSum3 : Fin M_split.n → Fin M_split.n → Fin M_split.n →
        ((Fin M_split.n → ℝ) →ₗ[ℝ] ℝ) := fun u u₁ u₂ =>
      { toFun := fun z => -(z u + z u₁ + z u₂)
        map_add' := fun x y => by dsimp; ring
        map_smul' := fun c x => by dsimp; ring }
    let linDiff : Fin M_split.n → Fin M_split.n →
        ((Fin M_split.n → ℝ) →ₗ[ℝ] ℝ) := fun a b =>
      { toFun := fun z => z a - z b
        map_add' := fun x y => by dsimp; ring
        map_smul' := fun c x => by dsimp; ring }
    let mkXAff : (R3 →ᵃ[ℝ] (Fin M_split.n → ℝ)) → Fin M_split.n → Fin M_split.n →
        (R3 →ᵃ[ℝ] ℝ) → (R3 →ᵃ[ℝ] R3) := fun Z u₁ u₂ T_m =>
      let linPart : R3 →ₗ[ℝ] R3 :=
        { toFun := fun v =>
            BraidClosure.mkR3 (2 * (Z.linear v u₁ - Z.linear v u₂)) (3 * Z.linear v u₂) (T_m.linear v)
          map_add' := fun x y => by
            ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
          map_smul' := fun c x => by
            ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring }
      linPart.toAffineMap +
        AffineMap.const ℝ R3 (BraidClosure.mkR3 (2 * (Z 0 u₁ - Z 0 u₂)) (3 * Z 0 u₂) (T_m 0))
    have hMkXAff : ∀ (Z : R3 →ᵃ[ℝ] (Fin M_split.n → ℝ)) (u₁ u₂ : Fin M_split.n)
        (T_m : R3 →ᵃ[ℝ] ℝ) (q : R3),
        mkXAff Z u₁ u₂ T_m q = BraidClosure.mkR3 (2 * (Z q u₁ - Z q u₂)) (3 * Z q u₂) (T_m q) := by
      intro Z u₁ u₂ T_m q
      have hZq : Z q = Z.linear q + Z 0 := by
        simpa [vadd_eq_add] using Z.map_vadd (0 : R3) q
      have hTq : T_m q = T_m.linear q + T_m 0 := by
        simpa [vadd_eq_add] using T_m.map_vadd (0 : R3) q
      ext i; fin_cases i <;> simp [mkXAff, BraidClosure.mkR3, hZq, hTq] <;> ring
    let isActiveTriple : (Fin M_split.n × Fin M_split.n × Fin M_split.n) → Prop :=
      fun tr => tr.1 ∈ V_act ∧ tr.2.1 ≠ tr.1 ∧ tr.2.2 ≠ tr.1 ∧ tr.2.1 ≠ tr.2.2 ∧
        ({tr.1, tr.2.1, tr.2.2} : Finset (Fin M_split.n)) ∈ tris_C_opp
    let activeTriples : List (Fin M_split.n × Fin M_split.n × Fin M_split.n) :=
      ((List.finRange M_split.n).flatMap fun u =>
        (List.finRange M_split.n).flatMap fun u₁ =>
          (List.finRange M_split.n).map fun u₂ => (u, u₁, u₂)).filter
        (fun tr => @decide (isActiveTriple tr) (Classical.propDecidable _))
    have hActiveMem : ∀ tr : Fin M_split.n × Fin M_split.n × Fin M_split.n,
        tr ∈ activeTriples ↔ isActiveTriple tr := by
      intro ⟨u, u₁, u₂⟩
      simp only [activeTriples, List.mem_filter, List.mem_flatMap, List.mem_map,
        List.mem_finRange, true_and]
      constructor
      · intro h
        exact @of_decide_eq_true _ (Classical.propDecidable _) h.2
      · intro h
        refine ⟨⟨u, u₁, u₂, rfl⟩, @decide_eq_true _ (Classical.propDecidable _) h⟩
    let piecesForTriple : {tr // tr ∈ activeTriples} →
        List (PolyCell3 × (R3 →ᵃ[ℝ] (Fin K.n → ℝ)) ×
          (Fin K.n × Fin K.n × Fin K.n × Fin K.n)) := fun ⟨tr, htr⟩ =>
      let u := tr.1; let u₁ := tr.2.1; let u₂ := tr.2.2
      have hAct : isActiveTriple tr := (hActiveMem tr).mp htr
      let hexP := hPrismSpec u hAct.1 u₁ u₂ hAct.2.1 hAct.2.2.1 hAct.2.2.2.1 hAct.2.2.2.2
      let cells_P := Classical.choose hexP
      let hP_all := (Classical.choose_spec hexP).2
      chambers.flatMap fun c =>
        cells_core.attach.flatMap fun ⟨H, hH⟩ =>
          cells_P.attach.map fun ⟨P, hP⟩ =>
            let A'_H := Classical.choose (hCellsCore H hH).1
            let Z : R3 →ᵃ[ℝ] (Fin M_split.n → ℝ) := flip_side.toAffineMap.comp (A'_H.comp c.2.1)
            let X_aff : R3 →ᵃ[ℝ] R3 := mkXAff Z u₁ u₂ c.2.2
            let H_sec : PolyCell3 :=
              [halfspaceOfAff ((linNegSum3 u u₁ u₂).toAffineMap.comp Z) (-1),
               halfspaceOfAff ((linDiff u₂ u₁).toAffineMap.comp Z) 0,
               halfspaceOfAff ((linDiff u₁ u).toAffineMap.comp Z) 0]
            let A_P := Classical.choose (hP_all P hP).1
            let t'_P := Classical.choose (hP_all P hP).2
            let ht'_P := (Classical.choose_spec (hP_all P hP).2).1
            ((c.1 ++ pullbackCell c.2.1 H) ++ (H_sec ++ pullbackCell X_aff P),
             L_K.comp (A_P.comp X_aff),
             tetKOf ⟨t'_P, ht'_P⟩)
    let pieces_out : List (PolyCell3 × (R3 →ᵃ[ℝ] (Fin K.n → ℝ)) ×
        (Fin K.n × Fin K.n × Fin K.n × Fin K.n)) :=
      activeTriples.attach.flatMap piecesForTriple
    have hPiecesOutValid : ∀ pc ∈ pieces_out, pc.2.2 ∈ K.tets ∧
        Set.EqOn E_box pc.2.1 (polyCellSet pc.1) ∧
        E_box '' polyCellSet pc.1 ⊆ zhSimplexCarrier K.n (zhTetFinset pc.2.2) := by
      intro pc hpc
      rcases List.mem_flatMap.mp hpc with ⟨⟨tr, htr⟩, _, hpc_tr⟩
      dsimp only [piecesForTriple] at hpc_tr
      rcases List.mem_flatMap.mp hpc_tr with ⟨c, hc_mem, hpc_c⟩
      rcases List.mem_flatMap.mp hpc_c with ⟨⟨H, hH⟩, _, hpc_H⟩
      rcases List.mem_map.mp hpc_H with ⟨⟨P, hP⟩, _, rfl⟩
      set u := tr.1; set u₁ := tr.2.1; set u₂ := tr.2.2
      have hAct : isActiveTriple tr := (hActiveMem tr).mp htr
      set hexP := hPrismSpec u hAct.1 u₁ u₂ hAct.2.1 hAct.2.2.1 hAct.2.2.2.1 hAct.2.2.2.2
      set hP_all := (Classical.choose_spec hexP).2
      set A'_H := Classical.choose (hCellsCore H hH).1
      have hA'_spec : Set.EqOn E_plus A'_H (polyCellSet H) :=
        Classical.choose_spec (hCellsCore H hH).1
      set Z : R3 →ᵃ[ℝ] (Fin M_split.n → ℝ) := flip_side.toAffineMap.comp (A'_H.comp c.2.1)
      set X_aff : R3 →ᵃ[ℝ] R3 := mkXAff Z u₁ u₂ c.2.2
      set A_P := Classical.choose (hP_all P hP).1
      have hAP_spec := Classical.choose_spec (hP_all P hP).1
      set t'_P := Classical.choose (hP_all P hP).2
      set ht'_P := (Classical.choose_spec (hP_all P hP).2).1
      have ht'_sub := (Classical.choose_spec (hP_all P hP).2).2.2
      obtain ⟨htK_mem, htK_push⟩ := hTetKOf t'_P ht'_P
      have hEvalOnQ : ∀ q ∈ polyCellSet
          ((c.1 ++ pullbackCell c.2.1 H) ++
            ([halfspaceOfAff ((linNegSum3 u u₁ u₂).toAffineMap.comp Z) (-1),
              halfspaceOfAff ((linDiff u₂ u₁).toAffineMap.comp Z) 0,
              halfspaceOfAff ((linDiff u₁ u).toAffineMap.comp Z) 0] ++
             pullbackCell X_aff P)),
          E_box q = π_sd (π_split (A_P (X_aff q))) ∧
          B_cup (Z q, (X_aff q) 2) = A_P (X_aff q) ∧
          B_cup (Z q, (X_aff q) 2) ∈ zhSimplexCarrier M_split.n (zhTetFinset t'_P) := by
        intro q hq
        rw [hPolyAppend, hPolyAppend, hPolyAppend, Set.mem_inter_iff,
          Set.mem_inter_iff, Set.mem_inter_iff, hPull, hPull] at hq
        obtain ⟨⟨hq_c, hRm_H⟩, ⟨hq_sec, hX_P⟩⟩ := hq
        have hq_Cout : q ∈ C_out := (hChSpec c hc_mem).1 hq_c
        obtain ⟨hq_rim_eq, hq_tau_eq⟩ := (hChSpec c hc_mem).2 q hq_c
        obtain ⟨hrim_cube, hrim_max⟩ := hRimMem q hq_Cout
        have hEp_eq : E_plus (q_rim q) = A'_H (c.2.1 q) := by
          rw [hq_rim_eq]; exact hA'_spec hRm_H
        have hZq_eq : flip_side (E_plus (q_rim q)) = Z q := by
          rw [hEp_eq]; rfl
        have hEp_side : E_plus (q_rim q) ∈ S_C_side := (hRimPlus (q_rim q) hrim_cube hrim_max).1
        have hZq_opp : Z q ∈ S_C_opp := by
          rw [← hZq_eq]; exact (hFlipBridge _ hEp_side).1
        simp only [polyCellSet, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, hHalfspaceAff] at hq_sec
        obtain ⟨hs1, hs2, hs3⟩ := hq_sec
        change -(Z q u + Z q u₁ + Z q u₂) ≤ -1 at hs1
        change Z q u₂ - Z q u₁ ≤ 0 at hs2
        change Z q u₁ - Z q u ≤ 0 at hs3
        have hRecon := hBaryRecon u u₁ u₂ hAct.2.1 hAct.2.2.1 hAct.2.2.2.1 (Z q) hZq_opp
          (by linarith) (by linarith) (by linarith)
        have hX_coords : (X_aff q) 0 = 2 * (Z q u₁ - Z q u₂) ∧
            (X_aff q) 1 = 3 * Z q u₂ ∧ (X_aff q) 2 = c.2.2 q := by
          rw [hMkXAff]
          exact ⟨by simp [BraidClosure.mkR3], by simp [BraidClosure.mkR3],
            by simp [BraidClosure.mkR3]⟩
        have hComb_eq : (1 - (X_aff q) 0 - (X_aff q) 1) •
              (Pi.single u (1 : ℝ) : Fin M_split.n → ℝ) +
            (X_aff q) 0 • simpBarycenter M_split.n {u, u₁} +
            (X_aff q) 1 • simpBarycenter M_split.n {u, u₁, u₂} = Z q := by
          rw [hX_coords.1, hX_coords.2.1]; exact hRecon
        have hBcup_eq : B_cup (Z q, (X_aff q) 2) = A_P (X_aff q) := by
          rw [← hComb_eq]; exact hAP_spec (X_aff q) hX_P
        have hBcup_mem : B_cup (Z q, (X_aff q) 2) ∈
            zhSimplexCarrier M_split.n (zhTetFinset t'_P) := by
          rw [← hComb_eq]; exact ht'_sub (X_aff q) hX_P
        have hEbox_q : E_box q = π_sd (π_split (A_P (X_aff q))) := by
          rw [hEqOut q hq_Cout, hZq_eq, hq_tau_eq, ← hX_coords.2.2, hBcup_eq]
        exact ⟨hEbox_q, hBcup_eq, hBcup_mem⟩
      refine ⟨htK_mem, ?_, ?_⟩
      · intro q hq
        exact (hEvalOnQ q hq).1
      · rintro _ ⟨q, hq, rfl⟩
        obtain ⟨hEbox_q, hBcup_eq, hBcup_mem⟩ := hEvalOnQ q hq
        rw [hEbox_q, ← hBcup_eq]
        exact htK_push _ hBcup_mem
    have hPiecesOutCov : ∀ q ∈ C_out, ∃ pc ∈ pieces_out, q ∈ polyCellSet pc.1 := by
      intro q hq_Cout
      obtain ⟨c, hc_mem, hq_c⟩ := hChCov q hq_Cout
      obtain ⟨hq_rim_eq, hq_tau_eq⟩ := (hChSpec c hc_mem).2 q hq_c
      obtain ⟨hrim_cube, hrim_max⟩ := hRimMem q hq_Cout
      have hRm_mem : c.2.1 q ∈ {x : R3 | ∃ H ∈ cells_core, x ∈ polyCellSet H} := by
        rw [← hPartCore.2.2, ← hq_rim_eq]; exact hrim_cube
      rcases hRm_mem with ⟨H, hH, hRm_H⟩
      set A'_H := Classical.choose (hCellsCore H hH).1
      have hA'_spec : Set.EqOn E_plus A'_H (polyCellSet H) :=
        Classical.choose_spec (hCellsCore H hH).1
      set Z : R3 →ᵃ[ℝ] (Fin M_split.n → ℝ) := flip_side.toAffineMap.comp (A'_H.comp c.2.1)
      have hZq_eq : Z q = flip_side (E_plus (q_rim q)) := by
        change flip_side (A'_H (c.2.1 q)) = flip_side (E_plus (q_rim q))
        rw [← hq_rim_eq, hA'_spec (by rwa [hq_rim_eq])]
      obtain ⟨hEp_side, hEp_bdry⟩ := hRimPlus (q_rim q) hrim_cube hrim_max
      obtain ⟨hZ_opp, hZ_bdry⟩ := hFlipBridge (E_plus (q_rim q)) hEp_side
      rw [← hZq_eq] at hZ_opp hZ_bdry
      have hZ_lt : (∑ v ∈ V_bdry_split, Z q v) < 1 / 4 := by linarith
      obtain ⟨_, u, hu_act, hu_max⟩ := hDomSub ⟨hZ_opp, hZ_lt⟩
      rcases hZ_opp with ⟨f', hf'_mem, hZ_nonneg, hZ_sum1, hZ_supp⟩
      have hf'_info : f'.card = 3 ∧ f' ⊆ C_opp := by
        rcases List.mem_map.mp hf'_mem with ⟨f_sd, hf_sd_filt, rfl⟩
        obtain ⟨hf_sd_tris, hf_sd_sub⟩ := List.mem_filter.mp hf_sd_filt
        have hf_sub : f_sd ⊆ C_sd := of_decide_eq_true hf_sd_sub
        have hf_card3 : f_sd.card = 3 := by
          unfold fc1SurfTris at hf_sd_tris
          exact (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf_sd_tris).1)).2
        exact ⟨(Finset.card_image_of_injective f_sd hInjOpp).trans hf_card3,
          Finset.image_subset_image hf_sub⟩
      have hu_in_f' : u ∈ f' := by
        by_contra hu_not
        have hZu0 : Z q u = 0 := hZ_supp u hu_not
        have hAll0 : ∀ j : Fin M_split.n, Z q j = 0 := by
          intro j
          by_cases hj : j ∈ f'
          · have hle : Z q j ≤ Z q u := hu_max j (hf'_info.2 hj)
            linarith [hZ_nonneg j]
          · exact hZ_supp j hj
        have : (∑ j : Fin M_split.n, Z q j) = 0 := Finset.sum_eq_zero (fun j _ => hAll0 j)
        linarith
      have hcard_er : (f'.erase u).card = 2 := by
        rw [Finset.card_erase_of_mem hu_in_f', hf'_info.1]
      obtain ⟨a, b, hab_ne, her_eq⟩ := Finset.card_eq_two.mp hcard_er
      have ha_ne_u : a ≠ u := by
        have ha_er : a ∈ f'.erase u := by rw [her_eq]; simp
        exact (Finset.mem_erase.mp ha_er).1
      have hb_ne_u : b ≠ u := by
        have hb_er : b ∈ f'.erase u := by rw [her_eq]; simp
        exact (Finset.mem_erase.mp hb_er).1
      have hf'_insert : ({u, a, b} : Finset (Fin M_split.n)) = f' := by
        calc ({u, a, b} : Finset (Fin M_split.n))
            = insert u {a, b} := rfl
          _ = insert u (f'.erase u) := by rw [← her_eq]
          _ = f' := Finset.insert_erase hu_in_f'
      let u₁ : Fin M_split.n := if Z q b ≤ Z q a then a else b
      let u₂ : Fin M_split.n := if Z q b ≤ Z q a then b else a
      have hu1_ne_u : u₁ ≠ u := by dsimp [u₁]; split_ifs <;> assumption
      have hu2_ne_u : u₂ ≠ u := by dsimp [u₂]; split_ifs <;> assumption
      have hu12_ne : u₁ ≠ u₂ := by
        dsimp [u₁, u₂]; split_ifs
        · exact hab_ne
        · exact hab_ne.symm
      have hSetEq : ({u, u₁, u₂} : Finset (Fin M_split.n)) = f' := by
        dsimp [u₁, u₂]; split_ifs
        · exact hf'_insert
        · rw [← hf'_insert]; ext x; simp; tauto
      have hu2_le_u1 : Z q u₂ ≤ Z q u₁ := by
        dsimp [u₁, u₂]; split_ifs with hba
        · exact hba
        · linarith
      have hu1_le_u : Z q u₁ ≤ Z q u := by
        have hu1_mem : u₁ ∈ f' := by rw [← hSetEq]; simp
        exact hu_max u₁ (hf'_info.2 hu1_mem)
      have hsum3_eq1 : Z q u + Z q u₁ + Z q u₂ = 1 := by
        have hu_not12 : u ∉ ({u₁, u₂} : Finset (Fin M_split.n)) := by
          simp [hu1_ne_u.symm, hu2_ne_u.symm]
        have hu1_not2 : u₁ ∉ ({u₂} : Finset (Fin M_split.n)) := by simp [hu12_ne]
        have hsum_f' : ∑ j ∈ f', Z q j = Z q u + Z q u₁ + Z q u₂ := by
          rw [← hSetEq, Finset.sum_insert hu_not12, Finset.sum_insert hu1_not2,
            Finset.sum_singleton, add_assoc]
        have hrest0 : ∑ j ∈ Finset.univ \ f', Z q j = 0 :=
          Finset.sum_eq_zero (fun j hj => hZ_supp j (Finset.mem_sdiff.mp hj).2)
        have hsplit := Finset.sum_sdiff (Finset.subset_univ f') (f := Z q)
        linarith
      have htr_act : isActiveTriple (u, u₁, u₂) :=
        ⟨hu_act, hu1_ne_u, hu2_ne_u, hu12_ne, by rwa [hSetEq]⟩
      have htr_mem : (u, u₁, u₂) ∈ activeTriples := (hActiveMem (u, u₁, u₂)).mpr htr_act
      set hexP := hPrismSpec u hu_act u₁ u₂ hu1_ne_u hu2_ne_u hu12_ne (by rwa [hSetEq])
      set cells_P := Classical.choose hexP
      have hPartP : IsPolyCellPartition (pecsStdTriPrism3 0 1) cells_P :=
        (Classical.choose_spec hexP).1
      set X_aff : R3 →ᵃ[ℝ] R3 := mkXAff Z u₁ u₂ c.2.2
      have hX_in_prism : X_aff q ∈ pecsStdTriPrism3 0 1 := by
        rw [hMkXAff]
        obtain ⟨hq_cube, hq_lo⟩ := hq_Cout
        have hq_hi : max (|q 0|) (|q 1|) ≤ 1 := max_le (hq_cube 0) (hq_cube 1)
        have hZu2_0 : 0 ≤ Z q u₂ := hZ_nonneg u₂
        simp only [pecsStdTriPrism3, Set.mem_setOf_eq, BraidClosure.mkR3, WithLp.ofLp_toLp,
          Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte, one_ne_zero,
          OfNat.ofNat_ne_zero, (by decide : (2 : ℕ) ≠ 1)]
        change 0 ≤ 2 * (Z q u₁ - Z q u₂) ∧ 0 ≤ 3 * Z q u₂ ∧
          2 * (Z q u₁ - Z q u₂) + 3 * Z q u₂ ≤ 1 ∧
          0 ≤ c.2.2 q ∧ c.2.2 q ≤ 1
        exact ⟨by linarith, by linarith, by linarith, by linarith [hq_tau_eq],
          by linarith [hq_tau_eq]⟩
      have hX_memP : X_aff q ∈ {x : R3 | ∃ P ∈ cells_P, x ∈ polyCellSet P} := by
        rw [← hPartP.2.2]; exact hX_in_prism
      rcases hX_memP with ⟨P, hP, hX_P⟩
      refine ⟨_, List.mem_flatMap.mpr ⟨⟨(u, u₁, u₂), htr_mem⟩, List.mem_attach _ _,
        List.mem_flatMap.mpr ⟨c, hc_mem, List.mem_flatMap.mpr ⟨⟨H, hH⟩, List.mem_attach _ _,
          List.mem_map.mpr ⟨⟨P, hP⟩, List.mem_attach _ _, rfl⟩⟩⟩⟩, ?_⟩
      rw [hPolyAppend, hPolyAppend, hPolyAppend, Set.mem_inter_iff,
        Set.mem_inter_iff, Set.mem_inter_iff, hPull, hPull]
      refine ⟨⟨hq_c, hRm_H⟩, ⟨?_, hX_P⟩⟩
      simp only [polyCellSet, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, hHalfspaceAff]
      change -(Z q u + Z q u₁ + Z q u₂) ≤ -1 ∧ Z q u₂ - Z q u₁ ≤ 0 ∧ Z q u₁ - Z q u ≤ 0
      exact ⟨by linarith, by linarith, by linarith⟩
    refine hCoverEngine (pieces_in ++ pieces_out) ?_ ?_
    · intro pc hpc
      rcases List.mem_append.mp hpc with hIn | hOut
      · exact hPiecesInValid pc hIn
      · exact hPiecesOutValid pc hOut
    · intro q hq_cube
      rcases le_total (max (|q 0|) (|q 1|)) (3 / 4) with hIn | hOut
      · obtain ⟨pc, hpc, hq_pc⟩ := hPiecesInCov q hq_cube hIn
        exact ⟨pc, List.mem_append_left _ hpc, hq_pc⟩
      · obtain ⟨pc, hpc, hq_pc⟩ := hPiecesOutCov q ⟨hq_cube, hOut⟩
        exact ⟨pc, List.mem_append_right _ hpc, hq_pc⟩
  
  obtain ⟨hConj1, hConj2, hConj3, hContQrim, ⟨chambers, hChSpec, hChCov⟩,
    ⟨pullbackCell, hPull⟩, hConj7⟩ := hPillar1
  obtain ⟨flip_side, E_box, hFlipBridge, hContEbox, hInjEbox, hImgInt, hDisjMid,
    hSallIff, hSCstarOn34, hNotNullEbox, hEqIn, hEqOut, hOuterWit⟩ :=
    hPillar2 hConj1 hConj2 hConj3 hContQrim
  obtain ⟨_, _, _, _, _, hTetSd, _, _, _, _, _, _, _, _, hInjNeg, hInjPos,
    _, _, _, _, _, _, _, _, _, _, _, hTetSplit, _⟩ := hSplit
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hRimPlus, _, _,
    _, _, _, _, _, _, hPartCore, hCellsCore⟩ := hCore
  have hInjOpp : Function.Injective
      (if ε_star = 1 then fc1s1EmbNeg K_sd X₀_sd else fc1s1EmbPos K_sd X₀_sd) := by
    split_ifs
    · exact hInjNeg
    · exact hInjPos
  obtain ⟨cells_E, hPartE, hCellsE⟩ :=
    hPillar3 (C_sd_of C_star) (min (1 / 8) η_col) flip_side E_box chambers pullbackCell
      hPull (hConj7 K.n K.tets E_box)
      hConj1 hChSpec hChCov hInjOpp
      (fun t' ht' => let ⟨t_sd, ht_sd, hImg, _, _⟩ := hTetSplit t' ht'; ⟨t_sd, ht_sd, hImg⟩)
      (fun t_sd ht_sd => let ⟨t, ht, hSub, _⟩ := hTetSd t_sd ht_sd; ⟨t, ht, hSub⟩)
      hRimPlus hPartCore hCellsCore hCup hFlipBridge hEqIn hEqOut
  exact ⟨E_box, cells_E, hContEbox, hInjEbox, hImgInt, hDisjMid,
    hPartE, hCellsE, hSallIff, hSCstarOn34, hNotNullEbox, hEqIn, hOuterWit⟩


theorem cut2sh_interior_arr_openness_on_comb_man3 : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    (∀ (X : Set R3) (cells : List PolyCell3) (planes : List (R3 × ℝ)),
      IsPolyCellPartition X cells →
      let cells' := ocSplitPolyCellsMany planes cells
      IsPolyCellPartition X cells' ∧
      (∀ H' ∈ cells', ∃ H ∈ cells, polyCellSet H' ⊆ polyCellSet H) ∧
      (∀ H' ∈ cells', ∀ p ∈ planes,
        (∀ q ∈ polyCellSet H', inner ℝ p.1 q ≤ p.2) ∨
        (∀ q ∈ polyCellSet H', p.2 ≤ inner ℝ p.1 q))) →
    ∀ (K : ZHCombMan3) (E_box : R3 → (Fin K.n → ℝ)) (cells_E : List PolyCell3),
      IsZHOrientablePLMan3 K →
      ContinuousOn E_box (closedCube3 1) →
      Set.InjOn E_box (closedCube3 1) →
      E_box '' closedCube3 1 ⊆ K.carrier →
      IsPolyCellPartition (closedCube3 1) cells_E →
      (∀ H ∈ cells_E,
        (∃ A_H : R3 →ᵃ[ℝ] (Fin K.n → ℝ), Set.EqOn E_box A_H (polyCellSet H)) ∧
        (∃ t ∈ K.tets, E_box '' polyCellSet H ⊆ zhSimplexCarrier K.n (zhTetFinset t))) →
      ∃ O_box : Set (Fin K.n → ℝ),
        IsOpen O_box ∧ O_box ∩ K.carrier = E_box '' openCube3 (31 / 32) :=
by
  classical
  intro hArr hOcSplit K E_box cells_E hMan hContE hInjE hSubK hPartE hCellsE

  
  
  
  have hContCoord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hInnerMk : ∀ (a b c : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 a b c) x = a * x 0 + b * x 1 + c * x 2 := by
    intro a b c x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change inner ℝ ((BraidClosure.mkR3 a b c) 0) (x 0) +
           inner ℝ ((BraidClosure.mkR3 a b c) 1) (x 1) +
           inner ℝ ((BraidClosure.mkR3 a b c) 2) (x 2) = _
    simp [BraidClosure.mkR3]
    ring

  have hOpenCube : ∀ B : ℝ, IsOpen (openCube3 B) := by
    intro B
    have hEq : openCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| < B} := by
      ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hContCoord i).abs continuous_const

  have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
    intro B
    have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hContCoord i).abs continuous_const

  have hCompactCube : ∀ B : ℝ, IsCompact (closedCube3 B) := by
    intro B
    let M : ℝ := max B 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M)) (hClosedCube B) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hM0 : 0 ≤ M := le_max_right B 0
    have hBM : B ≤ M := le_max_left B 0
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ M ^ 2 := by
      intro i
      have hi : |x i| ≤ M := le_trans (hx i) hBM
      have h0 : 0 ≤ |x i| := abs_nonneg _
      nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith

  have hPolyClosed : ∀ C : PolyCell3, IsClosed (polyCellSet C) := by
    intro C
    induction C with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq]; exact isClosed_univ
    | cons p tl ih =>
      have hEq : polyCellSet (p :: tl) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet tl := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (Continuous.inner continuous_const continuous_id) continuous_const).inter ih

  have hPolyConv : ∀ C : PolyCell3, Convex ℝ (polyCellSet C) := by
    intro C x hx y hy a b ha hb hab p hp
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
            (mul_le_mul_of_nonneg_left (hy p hp) hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]

  have hAffAdd : ∀ (M : R3 →ᵃ[ℝ] R3) (p v : R3), M (p + v) = M p + M.linear v := by
    intro M p v
    have hv : v +ᵥ p = p + v := by change v + p = p + v; exact add_comm v p
    rw [← hv, M.map_vadd p v]
    change M.linear v + M p = M p + M.linear v
    exact add_comm _ _

  have hPbPlane : ∀ (M : R3 →ᵃ[ℝ] R3) (H : PolyCell3) (x : R3),
      x ∈ polyCellSet (H.map (pullbackPlane3 M)) ↔ M x ∈ polyCellSet H := by
    intro M H x
    have hSingle : ∀ p : R3 × ℝ,
        inner ℝ (pullbackPlane3 M p).1 x ≤ (pullbackPlane3 M p).2 ↔
        inner ℝ p.1 (M x) ≤ p.2 := by
      intro p
      dsimp [pullbackPlane3]
      rw [LinearMap.adjoint_inner_left]
      have hMx : M x = M 0 + M.linear x := by
        simpa using hAffAdd M 0 x
      rw [hMx, inner_add_right]
      constructor <;> intro h <;> linarith
    simp only [polyCellSet, Set.mem_ofPred_eq, List.mem_map]
    constructor
    · intro hx p hp
      exact (hSingle p).mp (hx (pullbackPlane3 M p) ⟨p, hp, rfl⟩)
    · rintro hx _ ⟨p, hp, rfl⟩
      exact (hSingle p).mpr (hx p hp)

  
  
  
  have hBarySelect : ∀ (C : Set R3) (Qs : List PolyCell3),
      C.Nonempty →
      Convex ℝ C →
      (∀ x ∈ C, ∃ Q ∈ Qs, x ∈ polyCellSet Q) →
      (∀ Q ∈ Qs, ∀ p ∈ Q,
        (∀ x ∈ C, inner ℝ p.1 x ≤ p.2) ∨ (∀ x ∈ C, p.2 ≤ inner ℝ p.1 x)) →
      ∃ Q ∈ Qs, C ⊆ polyCellSet Q := by
    intro C Qs hC_ne hC_conv hCov hSign
    by_contra hNot
    push_neg at hNot
    rcases hC_ne with ⟨x₀, hx₀⟩
    rcases hCov x₀ hx₀ with ⟨Q₀, hQ₀, _⟩
    have hm_pos : 0 < Qs.length := List.length_pos_of_mem hQ₀
    let m : ℕ := Qs.length
    have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hm_inv_pos : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.mpr hm_rpos
    have hm_inv_nonneg : (0 : ℝ) ≤ (m : ℝ)⁻¹ := le_of_lt hm_inv_pos
    have hViol : ∀ i : Fin m, ∃ x ∈ C, ∃ p ∈ Qs[i.val]'i.isLt, p.2 < inner ℝ p.1 x := by
      intro i
      have hnsub := hNot (Qs[i.val]'i.isLt) (List.getElem_mem i.isLt)
      by_contra hAll
      push_neg at hAll
      exact hnsub (fun x hx p hp => hAll x hx p hp)
    let x_of : Fin m → R3 := fun i => Classical.choose (hViol i)
    have hx_of : ∀ i : Fin m,
        x_of i ∈ C ∧ ∃ p ∈ Qs[i.val]'i.isLt, p.2 < inner ℝ p.1 (x_of i) :=
      fun i => Classical.choose_spec (hViol i)
    let p_of : Fin m → R3 × ℝ := fun i => Classical.choose (hx_of i).2
    have hp_of : ∀ i : Fin m,
        p_of i ∈ Qs[i.val]'i.isLt ∧ (p_of i).2 < inner ℝ (p_of i).1 (x_of i) :=
      fun i => Classical.choose_spec (hx_of i).2
    have hGeAll : ∀ i j : Fin m, (p_of i).2 ≤ inner ℝ (p_of i).1 (x_of j) := by
      intro i j
      rcases hSign (Qs[i.val]'i.isLt) (List.getElem_mem i.isLt) (p_of i) (hp_of i).1 with hLe | hGe
      · exfalso
        exact not_lt_of_ge (hLe (x_of i) (hx_of i).1) (hp_of i).2
      · exact hGe (x_of j) (hx_of j).1
    let x_star : R3 := ∑ j : Fin m, (m : ℝ)⁻¹ • x_of j
    have hSumW : (∑ _j : Fin m, (m : ℝ)⁻¹) = 1 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ne_of_gt hm_rpos]
    have hx_star_C : x_star ∈ C :=
      hC_conv.sum_mem (fun _ _ => hm_inv_nonneg) hSumW (fun j _ => (hx_of j).1)
    rcases hCov x_star hx_star_C with ⟨Q, hQ_mem, hx_star_Q⟩
    rcases List.mem_iff_getElem.mp hQ_mem with ⟨idx, hidx, hQ_eq⟩
    let i₀ : Fin m := ⟨idx, hidx⟩
    have hx_star_le : inner ℝ (p_of i₀).1 x_star ≤ (p_of i₀).2 := by
      have hQ_i0 : Qs[i₀.val]'i₀.isLt = Q := hQ_eq
      rw [← hQ_i0] at hx_star_Q
      exact hx_star_Q (p_of i₀) (hp_of i₀).1
    have hx_star_gt : (p_of i₀).2 < inner ℝ (p_of i₀).1 x_star := by
      dsimp [x_star]
      rw [inner_sum]
      have hSumTerms : ∑ j : Fin m, (m : ℝ)⁻¹ * (p_of i₀).2 <
          ∑ j : Fin m, inner ℝ (p_of i₀).1 ((m : ℝ)⁻¹ • x_of j) := by
        refine Finset.sum_lt_sum ?_ ⟨i₀, Finset.mem_univ i₀, ?_⟩
        · intro j _
          rw [inner_smul_right]
          exact mul_le_mul_of_nonneg_left (hGeAll i₀ j) hm_inv_nonneg
        · rw [inner_smul_right]
          exact mul_lt_mul_of_pos_left (hp_of i₀).2 hm_inv_pos
      have hLHS : (∑ _j : Fin m, (m : ℝ)⁻¹ * (p_of i₀).2) = (p_of i₀).2 := by
        rw [← Finset.sum_mul, hSumW, one_mul]
      linarith
    linarith

  have hFlatMapPart : ∀ (X : Set R3) (L₁ : List PolyCell3)
      (subOf : {P // P ∈ L₁} → List PolyCell3),
      IsPolyCellPartition X L₁ →
      (∀ p : {P // P ∈ L₁}, IsPolyCellPartition (polyCellSet p.1) (subOf p)) →
      IsPolyCellPartition X (L₁.attach.flatMap subOf) := by
    intro X L₁ subOf hPart1 hSub
    let R_disj : PolyCell3 → PolyCell3 → Prop :=
      fun A B => Disjoint (interior (polyCellSet A)) (interior (polyCellSet B))
    have hPair1 : L₁.Pairwise R_disj := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      exact hPart1.2.1 ⟨i, hi⟩ ⟨j, hj⟩ (fun hEq => Nat.ne_of_lt hij (Fin.ext_iff.mp hEq))
    have hPairAttach : L₁.attach.Pairwise (fun p q => R_disj p.1 q.1) := by
      have hMap : (L₁.attach.map Subtype.val).Pairwise R_disj := by
        rwa [List.attach_map_subtype_val]
      exact List.pairwise_map.mp hMap
    have hPairSub : ∀ p : {P // P ∈ L₁}, (subOf p).Pairwise R_disj := by
      intro p
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      exact (hSub p).2.1 ⟨i, hi⟩ ⟨j, hj⟩ (fun hEq => Nat.ne_of_lt hij (Fin.ext_iff.mp hEq))
    have hSubMono : ∀ (p : {P // P ∈ L₁}) (C : PolyCell3),
        C ∈ subOf p → polyCellSet C ⊆ polyCellSet p.1 := by
      intro p C hC x hx
      rw [(hSub p).2.2]
      exact ⟨C, hC, hx⟩
    have hPairFlat : ∀ (xs : List {P // P ∈ L₁}),
        xs.Pairwise (fun p q => R_disj p.1 q.1) →
        (xs.flatMap subOf).Pairwise R_disj := by
      intro xs hpw
      induction xs with
      | nil => exact List.Pairwise.nil
      | cons p tl ih =>
        rcases List.pairwise_cons.mp hpw with ⟨hHead, hTail⟩
        rw [List.flatMap_cons, List.pairwise_append]
        refine ⟨hPairSub p, ih hTail, ?_⟩
        intro C₁ hC₁ C₂ hC₂
        rcases List.mem_flatMap.mp hC₂ with ⟨q, hq_tl, hC₂_q⟩
        exact (hHead q hq_tl).mono
          (interior_mono (hSubMono p C₁ hC₁))
          (interior_mono (hSubMono q C₂ hC₂_q))
    have hPW := hPairFlat L₁.attach hPairAttach
    refine ⟨?_, ?_, ?_⟩
    · intro C hC
      rcases List.mem_flatMap.mp hC with ⟨p, _, hCp⟩
      exact (hSub p).1 C hCp
    · intro i j hij
      rw [List.pairwise_iff_getElem] at hPW
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact hPW i.val j.val i.isLt j.isLt hlt
      · exact absurd (Fin.ext heq) hij
      · exact (hPW j.val i.val j.isLt i.isLt hgt).symm
    · ext x
      rw [hPart1.2.2]
      simp only [Set.mem_ofPred_eq, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨P, hP, hxP⟩
        have hEqP := (hSub ⟨P, hP⟩).2.2
        rw [hEqP] at hxP
        rcases hxP with ⟨C, hC, hxC⟩
        exact ⟨C, ⟨P, hP, hC⟩, hxC⟩
      · rintro ⟨C, ⟨P, hP, hC⟩, hxC⟩
        exact ⟨P, hP, hSubMono ⟨P, hP⟩ C hC hxC⟩

  have h_s1 : ∀ (κ : R3 →ᵃ[ℝ] R3) (F : R3 → R3),
      Set.MapsTo κ (closedCube3 1) (closedCube3 1) →
      ContinuousOn F (closedCube3 1) →
      (∀ H ∈ cells_E, (∃ u ∈ closedCube3 1, κ u ∈ polyCellSet H) →
        ∃ (Y_H : Set R3) (M_H : R3 →ᵃ[ℝ] R3) (G_H : R3 → R3),
          IsPiecewiseAffineMapOn Y_H G_H ∧
          (∀ u ∈ closedCube3 1, κ u ∈ polyCellSet H → M_H u ∈ Y_H ∧ F u = G_H (M_H u))) →
      IsPiecewiseAffineMapOn (closedCube3 1) F := by
    intro κ F hMaps_κ hContF hStage2
    let H_unit : PolyCell3 := pullbackCubePlanes 1
    have hUnitSet : polyCellSet H_unit = closedCube3 1 := by
      ext x
      simp only [H_unit, pullbackCubePlanes, polyCellSet, closedCube3, Set.mem_ofPred_eq,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      simp only [hInnerMk]
      constructor
      · rintro ⟨h0p, h0m, h1p, h1m, h2p, h2m⟩ i
        fin_cases i
        · change |x 0| ≤ 1; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · change |x 1| ≤ 1; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · change |x 2| ≤ 1; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · intro hx
        have h0 := abs_le.mp (hx 0)
        have h1 := abs_le.mp (hx 1)
        have h2 := abs_le.mp (hx 2)
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hPartUnit : IsPolyCellPartition (closedCube3 1) [H_unit] := by
      refine ⟨?_, ?_, ?_⟩
      · intro H hH
        simp only [List.mem_singleton] at hH
        subst hH
        rw [hUnitSet]
        have hSub1 : openCube3 1 ⊆ closedCube3 1 := fun x hx i => le_of_lt (hx i)
        have h0_1 : (0 : R3) ∈ openCube3 1 := by intro i; change |(0 : R3) i| < 1; simp
        exact ⟨0, interior_maximal hSub1 (hOpenCube 1) h0_1⟩
      · intro i j hij
        have hi : i.val < 1 := i.isLt
        have hj : j.val < 1 := j.isLt
        exact absurd (Fin.ext (by omega)) hij
      · ext x
        simp [hUnitSet]
    let planes_1 : List (R3 × ℝ) := cells_E.flatMap (fun H => H.map (pullbackPlane3 κ))
    obtain ⟨hPart1, _, hSign1⟩ := hOcSplit (closedCube3 1) [H_unit] planes_1 hPartUnit
    let cells_1 : List PolyCell3 := ocSplitPolyCellsMany planes_1 [H_unit]
    have hP_sub_cube : ∀ p : {P // P ∈ cells_1}, polyCellSet p.1 ⊆ closedCube3 1 := by
      intro p x hx
      rw [hPart1.2.2]
      exact ⟨p.1, p.2, hx⟩
    have hP_data : ∀ p : {P // P ∈ cells_1},
        ∃ subCells : List PolyCell3,
          IsPolyCellPartition (polyCellSet p.1) subCells ∧
          ∀ C ∈ subCells, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn F A (polyCellSet C) := by
      intro p
      rcases hPart1.1 p.1 p.2 with ⟨u_P, hu_P_int⟩
      have hu_P_mem : u_P ∈ polyCellSet p.1 := interior_subset hu_P_int
      let Qs_1 : List PolyCell3 := cells_E.map (fun H => H.map (pullbackPlane3 κ))
      have hCov1 : ∀ u ∈ polyCellSet p.1, ∃ Q ∈ Qs_1, u ∈ polyCellSet Q := by
        intro u hu
        have hκu : κ u ∈ closedCube3 1 := hMaps_κ (hP_sub_cube p hu)
        rw [hPartE.2.2] at hκu
        rcases hκu with ⟨H, hH, hκu_H⟩
        exact ⟨H.map (pullbackPlane3 κ), List.mem_map_of_mem hH, (hPbPlane κ H u).mpr hκu_H⟩
      have hSgn1 : ∀ Q ∈ Qs_1, ∀ pl ∈ Q,
          (∀ u ∈ polyCellSet p.1, inner ℝ pl.1 u ≤ pl.2) ∨
          (∀ u ∈ polyCellSet p.1, pl.2 ≤ inner ℝ pl.1 u) := by
        intro Q hQ pl hpl
        rcases List.mem_map.mp hQ with ⟨H, hH, rfl⟩
        exact hSign1 p.1 p.2 pl (List.mem_flatMap.mpr ⟨H, hH, hpl⟩)
      obtain ⟨Q₁, hQ₁, hSubQ₁⟩ :=
        hBarySelect (polyCellSet p.1) Qs_1 ⟨u_P, hu_P_mem⟩ (hPolyConv p.1) hCov1 hSgn1
      rcases List.mem_map.mp hQ₁ with ⟨H_P, hHP, rfl⟩
      have hP_in_HP : ∀ u ∈ polyCellSet p.1, κ u ∈ polyCellSet H_P :=
        fun u hu => (hPbPlane κ H_P u).mp (hSubQ₁ hu)
      obtain ⟨Y_H, M_H, G_H, ⟨_, cells_Y, hPartY, hAffY⟩, hFG⟩ :=
        hStage2 H_P hHP ⟨u_P, hP_sub_cube p hu_P_mem, hP_in_HP u_P hu_P_mem⟩
      have hPartSingleP : IsPolyCellPartition (polyCellSet p.1) [p.1] := by
        refine ⟨?_, ?_, ?_⟩
        · intro H hH; simp only [List.mem_singleton] at hH; subst hH; exact ⟨u_P, hu_P_int⟩
        · intro i j hij
          have hi : i.val < 1 := i.isLt
          have hj : j.val < 1 := j.isLt
          exact absurd (Fin.ext (by omega)) hij
        · ext x; simp
      let planes_2 : List (R3 × ℝ) := cells_Y.flatMap (fun V => V.map (pullbackPlane3 M_H))
      obtain ⟨hPart2, _, hSign2⟩ := hOcSplit (polyCellSet p.1) [p.1] planes_2 hPartSingleP
      let subCells : List PolyCell3 := ocSplitPolyCellsMany planes_2 [p.1]
      refine ⟨subCells, hPart2, ?_⟩
      intro C hC
      rcases hPart2.1 C hC with ⟨u_C, hu_C_int⟩
      have hu_C_mem : u_C ∈ polyCellSet C := interior_subset hu_C_int
      have hC_sub_P : polyCellSet C ⊆ polyCellSet p.1 := by
        intro u hu; rw [hPart2.2.2]; exact ⟨C, hC, hu⟩
      let Qs_2 : List PolyCell3 := cells_Y.map (fun V => V.map (pullbackPlane3 M_H))
      have hCov2 : ∀ u ∈ polyCellSet C, ∃ Q ∈ Qs_2, u ∈ polyCellSet Q := by
        intro u hu
        have hu_P : u ∈ polyCellSet p.1 := hC_sub_P hu
        have hMu : M_H u ∈ Y_H := (hFG u (hP_sub_cube p hu_P) (hP_in_HP u hu_P)).1
        rw [hPartY.2.2] at hMu
        rcases hMu with ⟨V, hV, hMu_V⟩
        exact ⟨V.map (pullbackPlane3 M_H), List.mem_map_of_mem hV, (hPbPlane M_H V u).mpr hMu_V⟩
      have hSgn2 : ∀ Q ∈ Qs_2, ∀ pl ∈ Q,
          (∀ u ∈ polyCellSet C, inner ℝ pl.1 u ≤ pl.2) ∨
          (∀ u ∈ polyCellSet C, pl.2 ≤ inner ℝ pl.1 u) := by
        intro Q hQ pl hpl
        rcases List.mem_map.mp hQ with ⟨V, hV, rfl⟩
        exact hSign2 C hC pl (List.mem_flatMap.mpr ⟨V, hV, hpl⟩)
      obtain ⟨Q₂, hQ₂, hSubQ₂⟩ :=
        hBarySelect (polyCellSet C) Qs_2 ⟨u_C, hu_C_mem⟩ (hPolyConv C) hCov2 hSgn2
      rcases List.mem_map.mp hQ₂ with ⟨V_C, hVC, rfl⟩
      obtain ⟨B_V, hEq_BV⟩ := hAffY V_C hVC
      refine ⟨B_V.comp M_H, ?_⟩
      intro u hu
      have hu_P : u ∈ polyCellSet p.1 := hC_sub_P hu
      have hMu_VC : M_H u ∈ polyCellSet V_C := (hPbPlane M_H V_C u).mp (hSubQ₂ hu)
      rw [(hFG u (hP_sub_cube p hu_P) (hP_in_HP u hu_P)).2, hEq_BV hMu_VC]
      rfl
    let subOf : {P // P ∈ cells_1} → List PolyCell3 := fun p => Classical.choose (hP_data p)
    have hSubSpec : ∀ p : {P // P ∈ cells_1},
        IsPolyCellPartition (polyCellSet p.1) (subOf p) ∧
        ∀ C ∈ subOf p, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn F A (polyCellSet C) :=
      fun p => Classical.choose_spec (hP_data p)
    refine ⟨hContF, cells_1.attach.flatMap subOf,
      hFlatMapPart (closedCube3 1) cells_1 subOf hPart1 (fun p => (hSubSpec p).1), ?_⟩
    intro C hC
    rcases List.mem_flatMap.mp hC with ⟨p, _, hCp⟩
    exact (hSubSpec p).2 C hCp

  
  
  
  have hAvoidPlanes : ∀ (L : List (R3 × ℝ)), (∀ p ∈ L, p.1 ≠ 0) →
      ∀ U : Set R3, IsOpen U → U.Nonempty →
      ∃ z ∈ U, ∀ p ∈ L, inner ℝ p.1 z ≠ p.2 := by
    intro L
    induction L with
    | nil =>
      intro _ U _ ⟨z, hz⟩
      exact ⟨z, hz, fun _ hp => False.elim (List.not_mem_nil hp)⟩
    | cons p tl ih =>
      intro hL U hOpenU ⟨x₀, hx₀⟩
      have hp_ne : p.1 ≠ 0 := hL p List.mem_cons_self
      have htl : ∀ q ∈ tl, q.1 ≠ 0 := fun q hq => hL q (List.mem_cons_of_mem p hq)
      obtain ⟨δ, hδ_pos, hBall⟩ := Metric.isOpen_iff.mp hOpenU x₀ hx₀
      have hEx1 : ∃ x₁ ∈ U, inner ℝ p.1 x₁ ≠ p.2 := by
        by_cases hEq : inner ℝ p.1 x₀ = p.2
        · have hnorm_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp_ne
          let t : ℝ := δ / (2 * ‖p.1‖)
          have ht_pos : 0 < t := div_pos hδ_pos (mul_pos (by norm_num) hnorm_pos)
          let x₁ : R3 := x₀ + t • p.1
          have hx₁_U : x₁ ∈ U := by
            apply hBall
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (le_of_lt ht_pos)]
            have : t * ‖p.1‖ = δ / 2 := by
              dsimp [t]; field_simp [ne_of_gt hnorm_pos]
            linarith
          refine ⟨x₁, hx₁_U, ?_⟩
          have hIn : inner ℝ p.1 x₁ = p.2 + t * ‖p.1‖ ^ 2 := by
            dsimp [x₁]
            rw [inner_add_right, inner_smul_right, hEq, real_inner_self_eq_norm_sq]
          have hpos : 0 < t * ‖p.1‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hnorm_pos)
          linarith
        · exact ⟨x₀, hx₀, hEq⟩
      obtain ⟨x₁, hx₁_U, hx₁_ne⟩ := hEx1
      have hOpenNe : IsOpen {x : R3 | inner ℝ p.1 x ≠ p.2} :=
        isOpen_ne_fun (Continuous.inner continuous_const continuous_id) continuous_const
      obtain ⟨z, ⟨hz_U, hz_p⟩, hz_tl⟩ :=
        ih htl (U ∩ {x : R3 | inner ℝ p.1 x ≠ p.2}) (hOpenU.inter hOpenNe) ⟨x₁, hx₁_U, hx₁_ne⟩
      refine ⟨z, hz_U, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq_tl
      · exact hz_p
      · exact hz_tl q hq_tl

  have h_s2 : ∀ F : R3 → R3,
      IsPiecewiseAffineMapOn (closedCube3 1) F →
      Set.InjOn F (closedCube3 1) →
      ∃ ε : ℝ, 0 < ε ∧ Metric.ball (F 0) ε ⊆ F '' closedCube3 1 := by
    intro F ⟨hContF, cells, hPart, hAff⟩ hInjF
    have hCellSub : ∀ h : {H // H ∈ cells}, polyCellSet h.1 ⊆ closedCube3 1 := by
      intro h x hx; rw [hPart.2.2]; exact ⟨h.1, h.2, hx⟩
    let A_of : {H // H ∈ cells} → (R3 →ᵃ[ℝ] R3) := fun h => Classical.choose (hAff h.1 h.2)
    have hEq_A : ∀ h : {H // H ∈ cells}, Set.EqOn F (A_of h) (polyCellSet h.1) :=
      fun h => Classical.choose_spec (hAff h.1 h.2)
    have hLinInj : ∀ h : {H // H ∈ cells}, Function.Injective (A_of h).linear := by
      intro h u v huv
      by_contra hne
      have hw_ne : u - v ≠ 0 := sub_ne_zero.mpr hne
      have hw_pos : 0 < ‖u - v‖ := norm_pos_iff.mpr hw_ne
      rcases hPart.1 h.1 h.2 with ⟨x₀, hx₀_int⟩
      obtain ⟨r₀, hr₀_pos, hBall₀⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_int
      let t : ℝ := r₀ / (2 * ‖u - v‖)
      have ht_pos : 0 < t := div_pos hr₀_pos (mul_pos (by norm_num) hw_pos)
      let x₁ : R3 := x₀ + t • (u - v)
      have hx₀_cell : x₀ ∈ polyCellSet h.1 := interior_subset hx₀_int
      have hx₁_cell : x₁ ∈ polyCellSet h.1 := by
        apply interior_subset (hBall₀ ?_)
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt ht_pos)]
        have : t * ‖u - v‖ = r₀ / 2 := by
          dsimp [t]; field_simp [ne_of_gt hw_pos]
        linarith
      have hLinZero : (A_of h).linear (u - v) = 0 := by
        rw [map_sub, huv, sub_self]
      have hFx_eq : F x₁ = F x₀ := by
        rw [hEq_A h hx₁_cell, hEq_A h hx₀_cell]
        dsimp [x₁]
        rw [hAffAdd (A_of h) x₀ (t • (u - v)), map_smul, hLinZero, smul_zero, add_zero]
      have hx_eq : x₁ = x₀ :=
        hInjF (hCellSub h hx₁_cell) (hCellSub h hx₀_cell) hFx_eq
      have htw_zero : t • (u - v) = 0 := by
        have := congrArg (fun z => z - x₀) hx_eq
        simpa [x₁] using this
      rcases smul_eq_zero.mp htw_zero with ht0 | hw0
      · linarith
      · exact hw_ne hw0
    let eL_of : (h : {H // H ∈ cells}) → (R3 ≃ₗ[ℝ] R3) :=
      fun h => LinearEquiv.ofInjectiveEndo (A_of h).linear (hLinInj h)
    let A_inv_of : {H // H ∈ cells} → (R3 →ᵃ[ℝ] R3) := fun h => {
      toFun := fun y => (eL_of h).symm (y - A_of h 0)
      linear := (eL_of h).symm.toLinearMap
      map_vadd' := fun p v => by
        change (eL_of h).symm ((v + p) - A_of h 0) =
          (eL_of h).symm v + (eL_of h).symm (p - A_of h 0)
        rw [add_sub_assoc, map_add]
    }
    have hLeft_A : ∀ (h : {H // H ∈ cells}) (x : R3), A_inv_of h (A_of h x) = x := by
      intro h x
      change (eL_of h).symm (A_of h x - A_of h 0) = x
      have hAx : A_of h x = A_of h 0 + (eL_of h) x := by
        simpa [eL_of] using hAffAdd (A_of h) 0 x
      rw [hAx, add_sub_cancel_left, LinearEquiv.symm_apply_apply]
    have hRight_A : ∀ (h : {H // H ∈ cells}) (y : R3), A_of h (A_inv_of h y) = y := by
      intro h y
      have hAy : A_of h (A_inv_of h y) = A_of h 0 + (A_of h).linear (A_inv_of h y) := by
        simpa only [zero_add] using hAffAdd (A_of h) 0 (A_inv_of h y)
      rw [hAy]
      change A_of h 0 + (eL_of h) ((eL_of h).symm (y - A_of h 0)) = y
      rw [LinearEquiv.apply_symm_apply, add_sub_cancel]
    let eHomeo_of : {H // H ∈ cells} → (R3 ≃ₜ R3) := fun h => {
      toFun := A_of h
      invFun := A_inv_of h
      left_inv := hLeft_A h
      right_inv := hRight_A h
      continuous_toFun := (A_of h).continuous_of_finiteDimensional
      continuous_invFun := (A_inv_of h).continuous_of_finiteDimensional
    }
    let H_nz : {H // H ∈ cells} → PolyCell3 :=
      fun h => h.1.filter (fun p => decide (p.1 ≠ 0))
    have hHnz_eq : ∀ h : {H // H ∈ cells}, polyCellSet (H_nz h) = polyCellSet h.1 := by
      intro h
      rcases hPart.1 h.1 h.2 with ⟨x₀, hx₀_int⟩
      have hx₀ : x₀ ∈ polyCellSet h.1 := interior_subset hx₀_int
      ext x
      simp only [polyCellSet, Set.mem_ofPred_eq, H_nz, List.mem_filter, decide_eq_true_eq]
      constructor
      · intro hx p hp
        by_cases hp0 : p.1 = 0
        · have h0 : (0 : ℝ) ≤ p.2 := by
            have := hx₀ p hp; rwa [hp0, inner_zero_left] at this
          rw [hp0, inner_zero_left]; exact h0
        · exact hx p ⟨hp, hp0⟩
      · intro hx p hp
        exact hx p hp.1
    let H_img : {H // H ∈ cells} → PolyCell3 :=
      fun h => (H_nz h).map (pullbackPlane3 (A_inv_of h))
    let Y_of : {H // H ∈ cells} → Set R3 := fun h => F '' polyCellSet h.1
    have hY_pre : ∀ h : {H // H ∈ cells}, Y_of h = (eHomeo_of h).symm ⁻¹' polyCellSet h.1 := by
      intro h
      ext y
      simp only [Y_of, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hEq_A h hx]
        change A_inv_of h (A_of h x) ∈ polyCellSet h.1
        rwa [hLeft_A h x]
      · intro hy
        have hy' : A_inv_of h y ∈ polyCellSet h.1 := hy
        refine ⟨A_inv_of h y, hy', ?_⟩
        rw [hEq_A h hy', hRight_A h y]
    have hY_poly : ∀ h : {H // H ∈ cells}, Y_of h = polyCellSet (H_img h) := by
      intro h
      rw [hY_pre h, ← hHnz_eq h]
      ext y
      exact (hPbPlane (A_inv_of h) (H_nz h) y).symm
    have hIntY_pre : ∀ h : {H // H ∈ cells},
        interior (Y_of h) = (eHomeo_of h).symm ⁻¹' interior (polyCellSet h.1) := by
      intro h
      rw [hY_pre h, ← (eHomeo_of h).symm.preimage_interior]
    have hClIntY : ∀ h : {H // H ∈ cells}, closure (interior (Y_of h)) = Y_of h := by
      intro h
      rcases hPart.1 h.1 h.2 with ⟨x₀, hx₀_int⟩
      have hIntNe : (interior (Y_of h)).Nonempty := by
        refine ⟨A_of h x₀, ?_⟩
        rw [hIntY_pre h, Set.mem_preimage]
        change A_inv_of h (A_of h x₀) ∈ interior (polyCellSet h.1)
        rwa [hLeft_A h x₀]
      have hConvY : Convex ℝ (Y_of h) := by rw [hY_poly h]; exact hPolyConv (H_img h)
      have hClosedY : IsClosed (Y_of h) := by rw [hY_poly h]; exact hPolyClosed (H_img h)
      rw [hConvY.closure_interior_eq_closure_of_nonempty_interior hIntNe, hClosedY.closure_eq]
    have hHimg_nz : ∀ (h : {H // H ∈ cells}) (q : R3 × ℝ), q ∈ H_img h → q.1 ≠ 0 := by
      intro h q hq hq0
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      have hp_nz : p.1 ≠ 0 := of_decide_eq_true (List.mem_filter.mp hp).2
      apply hp_nz
      rw [← inner_self_eq_zero (𝕜 := ℝ)]
      have hInvLin : (A_inv_of h).linear ((A_of h).linear p.1) = p.1 :=
        (eL_of h).symm_apply_apply p.1
      calc inner ℝ p.1 p.1
          = inner ℝ p.1 ((A_inv_of h).linear ((A_of h).linear p.1)) := by rw [hInvLin]
        _ = inner ℝ (LinearMap.adjoint (A_inv_of h).linear p.1) ((A_of h).linear p.1) :=
            (LinearMap.adjoint_inner_left _ _ _).symm
        _ = inner ℝ (pullbackPlane3 (A_inv_of h) p).1 ((A_of h).linear p.1) := rfl
        _ = inner ℝ 0 ((A_of h).linear p.1) := by rw [hq0]
        _ = 0 := inner_zero_left _

    have h0_cube : (0 : R3) ∈ closedCube3 1 := by intro i; change |(0 : R3) i| ≤ 1; simp
    have h0_open1 : (0 : R3) ∈ openCube3 1 := by intro i; change |(0 : R3) i| < 1; simp
    have hCompImg : IsCompact (F '' closedCube3 1) :=
      (hCompactCube 1).image_of_continuousOn hContF
    obtain ⟨y_max, _, hy_max⟩ :=
      hCompImg.exists_isMaxOn ⟨F 0, ⟨0, h0_cube, rfl⟩⟩ continuous_norm.continuousOn
    have hy_max' : ∀ y ∈ F '' closedCube3 1, ‖y‖ ≤ ‖y_max‖ := isMaxOn_iff.mp hy_max
    let R_box : ℝ := 2 * ‖y_max‖ + 4
    have hRbox_pos : 0 < R_box := by dsimp [R_box]; linarith [norm_nonneg y_max]
    have hImgSubHalf : F '' closedCube3 1 ⊆ openCube3 (R_box / 2) := by
      intro y hy i
      have h1 : ‖y‖ ≤ ‖y_max‖ := hy_max' y hy
      have h2 : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
      dsimp [R_box]; linarith
    have hImgSubOpen : F '' closedCube3 1 ⊆ openCube3 R_box :=
      fun y hy i => lt_trans (hImgSubHalf hy i) (by linarith)

    let planes : List (R3 × ℝ) := arrGridPlanes R_box 1 ++ cells.attach.flatMap H_img
    have hGridSpec : HasCubeGridPlanes planes R_box 1 := by
      refine ⟨hRbox_pos, le_rfl, ?_, fun p hp => List.mem_append_left _ hp⟩
      intro p hp
      rcases List.mem_append.mp hp with hp_grid | hp_cell
      · simp only [arrGridPlanes, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_map] at hp_grid
        rcases hp_grid with ⟨j, _, _, rfl⟩
        intro h0
        dsimp only at h0
        have hj : (arrAxisVec j) j = 0 := by rw [h0]; simp
        fin_cases j <;> simp [arrAxisVec, BraidClosure.mkR3] at hj
      · rcases List.mem_flatMap.mp hp_cell with ⟨h, _, hp_h⟩
        exact hHimg_nz h p hp_h
    have hSpec := hArr planes R_box 1 hGridSpec
    have hc1 := hSpec.1
    have hc4 := hSpec.2.2.2.1
    have hc5 := hSpec.2.2.2.2.1
    have hc7 := hSpec.2.2.2.2.2.2.1
    have hc8 := hSpec.2.2.2.2.2.2.2.1
    have hc9 := hSpec.2.2.2.2.2.2.2.2.1
    have hc10 := hSpec.2.2.2.2.2.2.2.2.2.1
    have hc12 := hSpec.2.2.2.2.2.2.2.2.2.2.2.1
    have hc20 := hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

    have hPtSign0 : ∀ (x : R3) (i : Fin planes.length),
        arrPtSign planes x i = 0 ↔
          inner ℝ (planes[i.val]'i.isLt).1 x < (planes[i.val]'i.isLt).2 := by
      intro x i; unfold arrPtSign; dsimp only
      split_ifs with hlt heq
      · simp [hlt]
      · simp [hlt]
      · simp [hlt]
    have hPtSign1 : ∀ (x : R3) (i : Fin planes.length),
        arrPtSign planes x i = 1 ↔
          inner ℝ (planes[i.val]'i.isLt).1 x = (planes[i.val]'i.isLt).2 := by
      intro x i; unfold arrPtSign; dsimp only
      split_ifs with hlt heq
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h (ne_of_lt hlt)⟩
      · simp [heq]
      · simp [heq]
    have hPtSign2 : ∀ (x : R3) (i : Fin planes.length),
        arrPtSign planes x i = 2 ↔
          (planes[i.val]'i.isLt).2 < inner ℝ (planes[i.val]'i.isLt).1 x := by
      intro x i; unfold arrPtSign; dsimp only
      split_ifs with hlt heq
      · exact ⟨fun h => absurd h (by decide), fun h => absurd hlt (not_lt_of_gt h)⟩
      · exact ⟨fun h => absurd h (by decide), fun h => absurd heq (ne_of_gt h)⟩
      · exact ⟨fun _ => lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq), fun _ => rfl⟩

    have hOpenCube_of_relInt : ∀ (τ : ArrSign planes.length) (y z : R3),
        y ∈ arrRelInt planes R_box τ → y ∈ openCube3 R_box →
        z ∈ arrRelInt planes R_box τ → z ∈ openCube3 R_box := by
      intro τ y z hy_rel hy_open hz_rel j
      have hInnerAxis : ∀ x : R3, inner ℝ (arrAxisVec j) x = x j := by
        intro x
        fin_cases j <;> simp [arrAxisVec, hInnerMk]
      have hLoMem : (arrAxisVec j, -R_box) ∈ planes := by
        apply hGridSpec.2.2.2
        unfold arrGridPlanes
        refine List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩
        refine List.mem_map.mpr ⟨0, ?_, ?_⟩
        · simp; exact ⟨0, by omega, by norm_num⟩
        · simp
      have hHiMem : (arrAxisVec j, R_box) ∈ planes := by
        apply hGridSpec.2.2.2
        unfold arrGridPlanes
        refine List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩
        refine List.mem_map.mpr ⟨2, ?_, ?_⟩
        · simp; exact ⟨2, by omega, by norm_num⟩
        · ext
          · rfl
          · dsimp; ring
      rcases List.mem_iff_getElem.mp hLoMem with ⟨ilo, hilo, hEqLo⟩
      rcases List.mem_iff_getElem.mp hHiMem with ⟨ihi, hihi, hEqHi⟩
      let i_lo : Fin planes.length := ⟨ilo, hilo⟩
      let i_hi : Fin planes.length := ⟨ihi, hihi⟩
      have hy_j := abs_lt.mp (hy_open j)
      have hy_lo2 : arrPtSign planes y i_lo = 2 := by
        rw [hPtSign2]
        change (planes[ilo]'hilo).2 < inner ℝ (planes[ilo]'hilo).1 y
        rw [hEqLo, hInnerAxis]
        exact hy_j.1
      have hy_hi0 : arrPtSign planes y i_hi = 0 := by
        rw [hPtSign0]
        change inner ℝ (planes[ihi]'hihi).1 y < (planes[ihi]'hihi).2
        rw [hEqHi, hInnerAxis]
        exact hy_j.2
      have hz_sign : arrPtSign planes z = arrPtSign planes y := by
        rw [hz_rel.2, hy_rel.2]
      have hz_lo : -R_box < z j := by
        have h2 : arrPtSign planes z i_lo = 2 := by rw [hz_sign]; exact hy_lo2
        rw [hPtSign2] at h2
        change (planes[ilo]'hilo).2 < inner ℝ (planes[ilo]'hilo).1 z at h2
        rwa [hEqLo, hInnerAxis] at h2
      have hz_hi : z j < R_box := by
        have h0 : arrPtSign planes z i_hi = 0 := by rw [hz_sign]; exact hy_hi0
        rw [hPtSign0] at h0
        change inner ℝ (planes[ihi]'hihi).1 z < (planes[ihi]'hihi).2 at h0
        rwa [hEqHi, hInnerAxis] at h0
      exact abs_lt.mpr ⟨hz_lo, hz_hi⟩

    have hAvoidRank3 : ∀ z ∈ closedCube3 R_box,
        (∀ p ∈ planes, inner ℝ p.1 z ≠ p.2) →
        arrRank planes (arrPtSign planes z) = 3 := by
      intro z _ hAv
      have hTop : arrDirSubmod planes (arrPtSign planes z) = ⊤ := by
        ext v
        simp only [Submodule.mem_top, iff_true]
        intro i hi
        exfalso
        rw [hPtSign1] at hi
        exact hAv (planes[i.val]'i.isLt) (List.getElem_mem i.isLt) hi
      unfold arrRank
      rw [hTop, finrank_top, finrank_euclideanSpace_fin]

    let ch_all : Finset (ArrSign planes.length) :=
      (arrRealizable planes R_box).filter (fun τ => arrRank planes τ = 3)
    let ch_of : {H // H ∈ cells} → Finset (ArrSign planes.length) :=
      fun h => ch_all.filter (fun τ => (arrRelInt planes R_box τ ∩ Y_of h).Nonempty)
    let C_img : Finset (ArrSign planes.length) := cells.attach.toFinset.biUnion ch_of

    have hCimg_sub : C_img ⊆ ch_all := by
      intro τ hτ
      rcases Finset.mem_biUnion.mp hτ with ⟨h, _, hτ_h⟩
      exact (Finset.mem_filter.mp hτ_h).1

    have hChSubY : ∀ (h : {H // H ∈ cells}) (τ : ArrSign planes.length),
        τ ∈ ch_of h →
        arrClosedFace planes R_box τ ⊆ Y_of h ∧
        arrRelInt planes R_box τ ⊆ interior (Y_of h) := by
      intro h τ hτ
      rcases Finset.mem_filter.mp hτ with ⟨hτ_ch, y₀, hy₀_rel, hy₀_Y⟩
      rcases Finset.mem_filter.mp hτ_ch with ⟨hτ_real, hτ_rk⟩
      have hSub : arrClosedFace planes R_box τ ⊆ Y_of h := by
        rw [hY_poly h]
        intro z hz q hq
        have hq_pl : q ∈ planes :=
          List.mem_append_right _ (List.mem_flatMap.mpr ⟨h, List.mem_attach _ h, hq⟩)
        rcases List.mem_iff_getElem.mp hq_pl with ⟨idx, hidx, hq_eq⟩
        let i : Fin planes.length := ⟨idx, hidx⟩
        have hy₀_q : inner ℝ q.1 y₀ ≤ q.2 := by
          rw [hY_poly h] at hy₀_Y; exact hy₀_Y q hq
        have hτ_not2 : τ i ≠ 2 := by
          intro h2
          rw [← hy₀_rel.2, hPtSign2] at h2
          change (planes[idx]'hidx).2 < inner ℝ (planes[idx]'hidx).1 y₀ at h2
          rw [hq_eq] at h2; linarith
        have hz_i := (hz.2 i).1 hτ_not2
        change inner ℝ (planes[idx]'hidx).1 z ≤ (planes[idx]'hidx).2 at hz_i
        rwa [hq_eq] at hz_i
      refine ⟨hSub, ?_⟩
      have hOpenRel : IsOpen (arrRelInt planes R_box τ) := (hc12 τ hτ_real hτ_rk).2.1
      have hRelSubCl : arrRelInt planes R_box τ ⊆ arrClosedFace planes R_box τ := by
        intro z hz
        exact (hc5 τ hτ_real z hz.1).mpr (by rw [hz.2]; exact hc1 τ)
      exact interior_maximal (hRelSubCl.trans hSub) hOpenRel

    have hY_eq_union : ∀ h : {H // H ∈ cells},
        Y_of h = ⋃ τ ∈ ch_of h, arrClosedFace planes R_box τ := by
      intro h
      apply Set.Subset.antisymm
      · let U_ch : Set R3 := ⋃ τ ∈ ch_of h, arrClosedFace planes R_box τ
        have hCompU : IsCompact U_ch := by
          refine Finset.isCompact_biUnion (ch_of h) (fun τ hτ => ?_)
          exact (hc7 τ (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).1).2.1
        rw [← hClIntY h]
        refine closure_minimal ?_ hCompU.isClosed
        intro y hy
        change y ∈ U_ch
        rw [← hCompU.isClosed.closure_eq, Metric.mem_closure_iff]
        intro r hr
        have hy_Y : y ∈ Y_of h := interior_subset hy
        have hy_open : y ∈ openCube3 R_box :=
          hImgSubOpen (Set.image_mono (hCellSub h) hy_Y)
        let W : Set R3 := (interior (Y_of h) ∩ openCube3 R_box) ∩ Metric.ball y r
        have hOpenW : IsOpen W :=
          (isOpen_interior.inter (hOpenCube R_box)).inter Metric.isOpen_ball
        have hy_W : y ∈ W := ⟨⟨hy, hy_open⟩, Metric.mem_ball_self hr⟩
        obtain ⟨z, ⟨⟨hz_intY, hz_open⟩, hz_ball⟩, hz_av⟩ :=
          hAvoidPlanes planes hGridSpec.2.2.1 W hOpenW ⟨y, hy_W⟩
        have hz_cl : z ∈ closedCube3 R_box := fun i => le_of_lt (hz_open i)
        let τ_z := arrPtSign planes z
        have hτz_real : τ_z ∈ arrRealizable planes R_box := (hc4 z hz_cl).1
        have hz_rel : z ∈ arrRelInt planes R_box τ_z := (hc4 z hz_cl).2
        have hτz_ch : τ_z ∈ ch_of h :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨hτz_real, hAvoidRank3 z hz_cl hz_av⟩,
             ⟨z, hz_rel, interior_subset hz_intY⟩⟩
        have hz_face : z ∈ arrClosedFace planes R_box τ_z :=
          (hc5 τ_z hτz_real z hz_cl).mpr (hc1 τ_z)
        exact ⟨z, Set.mem_biUnion hτz_ch hz_face, by rwa [dist_comm]⟩
      · exact Set.iUnion₂_subset (fun τ hτ => (hChSubY h τ hτ).1)

    have hImg_eq_union : F '' closedCube3 1 = ⋃ τ ∈ C_img, arrClosedFace planes R_box τ := by
      apply Set.Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        rw [hPart.2.2] at hx
        rcases hx with ⟨H, hH, hxH⟩
        have hyY : F x ∈ Y_of ⟨H, hH⟩ := ⟨x, hxH, rfl⟩
        rw [hY_eq_union ⟨H, hH⟩] at hyY
        rcases Set.mem_iUnion₂.mp hyY with ⟨τ, hτ, hy_face⟩
        have hτ_C : τ ∈ C_img :=
          Finset.mem_biUnion.mpr ⟨⟨H, hH⟩, List.mem_toFinset.mpr (List.mem_attach _ _), hτ⟩
        exact Set.mem_biUnion hτ_C hy_face
      · intro y hy
        rcases Set.mem_iUnion₂.mp hy with ⟨τ, hτ_C, hy_face⟩
        rcases Finset.mem_biUnion.mp hτ_C with ⟨h, _, hτ⟩
        exact Set.image_mono (hCellSub h) ((hChSubY h τ hτ).1 hy_face)

    let bdryC : Set R3 := closedCube3 1 \ openCube3 1
    have hCompBdryC : IsCompact bdryC := (hCompactCube 1).diff (hOpenCube 1)
    have hNeBdryC : bdryC.Nonempty := by
      refine ⟨BraidClosure.mkR3 1 0 0, ?_, ?_⟩
      · intro i; fin_cases i <;> simp [BraidClosure.mkR3]
      · intro h; have h0 := h 0; simp [BraidClosure.mkR3] at h0
    have hCompImgBdry : IsCompact (F '' bdryC) :=
      hCompBdryC.image_of_continuousOn (hContF.mono Set.sdiff_subset)
    obtain ⟨z_bdry, hz_bdry, hMinBdry⟩ :=
      hCompImgBdry.exists_isMinOn (hNeBdryC.image F)
        (continuous_const.dist continuous_id).continuousOn
    have hMinBdry' : ∀ z ∈ F '' bdryC, dist (F 0) z_bdry ≤ dist (F 0) z :=
      isMinOn_iff.mp hMinBdry
    let d_bdry : ℝ := dist (F 0) z_bdry
    have hd_bdry_pos : 0 < d_bdry := by
      rw [dist_pos]
      intro hEq
      rcases hz_bdry with ⟨x_b, hx_b, rfl⟩
      have hx0 : (0 : R3) = x_b := hInjF h0_cube hx_b.1 hEq
      exact hx_b.2 (hx0 ▸ h0_open1)
    let ε : ℝ := min (d_bdry / 2) (R_box / 4)
    have hε_pos : 0 < ε := lt_min (half_pos hd_bdry_pos) (by linarith)
    let B : Set R3 := Metric.ball (F 0) ε
    have hB_sub_open : B ⊆ openCube3 R_box := by
      intro y hy i
      have hF0 : |(F 0) i| < R_box / 2 := hImgSubHalf ⟨0, h0_cube, rfl⟩ i
      have hdist : dist y (F 0) < ε := hy
      have hε_r : ε ≤ R_box / 4 := min_le_right _ _
      have hcoord : |y i - (F 0) i| ≤ ‖y - F 0‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - F 0) i
      rw [← dist_eq_norm] at hcoord
      have htri : |y i| ≤ |y i - (F 0) i| + |(F 0) i| := by
        simpa using abs_add_le (y i - (F 0) i) ((F 0) i)
      linarith
    have hDisjB_bdry : Disjoint B (F '' bdryC) := by
      rw [Set.disjoint_left]
      intro y hy hy_b
      have h1 : d_bdry ≤ dist (F 0) y := hMinBdry' y hy_b
      have h2 : dist y (F 0) < ε := hy
      have h3 : ε ≤ d_bdry / 2 := min_le_left _ _
      rw [dist_comm] at h2
      linarith

    have hWallCross : ∀ (τ₂ τ_in τ_out : ArrSign planes.length) (y₂ : R3),
        τ₂ ∈ arrRealizable planes R_box →
        arrRank planes τ₂ = 2 →
        y₂ ∈ arrRelInt planes R_box τ₂ →
        y₂ ∈ B →
        τ_in ∈ C_img →
        arrSignLe τ₂ τ_in →
        τ_out ∈ ch_all →
        arrSignLe τ₂ τ_out →
        τ_out ≠ τ_in →
        τ_out ∈ C_img := by
      intro τ₂ τ_in τ_out y₂ hτ₂_real hτ₂_rk hy₂_rel hy₂_B hτin_C hLe_in hτout_ch hLe_out hNe_out
      have hBaryOpen : arrBary planes R_box τ₂ ∈ openCube3 R_box :=
        hOpenCube_of_relInt τ₂ y₂ (arrBary planes R_box τ₂) hy₂_rel (hB_sub_open hy₂_B)
          (hc10 τ₂ hτ₂_real).2.2.1
      let S_adj : Finset (ArrSign planes.length) := ch_all.filter (fun τ₃ => arrSignLe τ₂ τ₃)
      have hCardAdj : S_adj.card = 2 := by
        have h20 := hc20 τ₂ hτ₂_real hτ₂_rk hBaryOpen
        have hEqS : @Finset.filter _ (fun τ₃ : ArrSign planes.length =>
            arrRank planes τ₃ = 3 ∧ arrSignLe τ₂ τ₃)
            (Classical.decPred _) (arrRealizable planes R_box) = S_adj := by
          ext τ₃
          simp [S_adj, ch_all, and_assoc]
        rwa [← hEqS]
      have hPairSub : ({τ_in, τ_out} : Finset (ArrSign planes.length)) ⊆ S_adj := by
        intro τ hτ
        rcases Finset.mem_insert.mp hτ with rfl | hτ'
        · exact Finset.mem_filter.mpr ⟨hCimg_sub hτin_C, hLe_in⟩
        · rw [Finset.mem_singleton.mp hτ']
          exact Finset.mem_filter.mpr ⟨hτout_ch, hLe_out⟩
      have hSadj_eq : S_adj = {τ_in, τ_out} :=
        (Finset.eq_of_subset_of_card_le hPairSub
          (by rw [hCardAdj, Finset.card_pair hNe_out.symm])).symm

      let W₂ : Submodule ℝ R3 := arrDirSubmod planes τ₂
      have hFinW2 : Module.finrank ℝ W₂ = 2 := hτ₂_rk
      have hFinOrth : Module.finrank ℝ ↥W₂ᗮ = 1 := by
        have hSum := Submodule.finrank_add_finrank_orthogonal W₂
        rw [hFinW2, finrank_euclideanSpace_fin] at hSum
        omega
      obtain ⟨v_orth, hv_orth_ne, hv_orth_span⟩ := (finrank_eq_one_iff' (K := ℝ)).mp hFinOrth
      let n₀ : R3 := v_orth.1
      have hn₀_ne : n₀ ≠ 0 := fun h0 => hv_orth_ne (Subtype.ext h0)
      have hn₀_pos : 0 < ‖n₀‖ := norm_pos_iff.mpr hn₀_ne
      have hPlaneMult : ∀ i : Fin planes.length, τ₂ i = 1 →
          ∃ c : ℝ, c ≠ 0 ∧ (planes[i.val]'i.isLt).1 = c • n₀ := by
        intro i hi
        have hMemOrth : (planes[i.val]'i.isLt).1 ∈ W₂ᗮ := by
          rw [Submodule.mem_orthogonal]
          intro u hu
          rw [real_inner_comm]
          exact hu i hi
        obtain ⟨c, hc⟩ := hv_orth_span ⟨(planes[i.val]'i.isLt).1, hMemOrth⟩
        have hc_val : (planes[i.val]'i.isLt).1 = c • n₀ := (Subtype.ext_iff.mp hc).symm
        have hc_ne : c ≠ 0 := by
          intro hc0
          rw [hc0, zero_smul] at hc_val
          exact hGridSpec.2.2.1 (planes[i.val]'i.isLt) (List.getElem_mem i.isLt) hc_val
        exact ⟨c, hc_ne, hc_val⟩
      have hExists1 : ∃ i₀ : Fin planes.length, τ₂ i₀ = 1 := by
        by_contra hNone
        push_neg at hNone
        have hTop : W₂ = ⊤ := by
          ext v; simp only [Submodule.mem_top, iff_true]
          intro i hi; exact absurd hi (hNone i)
        have h3 : Module.finrank ℝ W₂ = 3 := by
          rw [hTop, finrank_top, finrank_euclideanSpace_fin]
        omega

      obtain ⟨r_loc, hr_loc, hBallLoc, hDirLoc⟩ := hc9 τ₂ hτ₂_real y₂ hy₂_rel
      obtain ⟨r_cube, hr_cube, hBallCube⟩ :=
        Metric.isOpen_iff.mp (hOpenCube R_box) y₂ (hB_sub_open hy₂_B)
      let r₁ : ℝ := min r_loc r_cube
      have hr₁_pos : 0 < r₁ := lt_min hr_loc hr_cube

      have hBallW2 : ∀ w : R3, ‖w‖ < r₁ → inner ℝ n₀ w = 0 →
          y₂ + w ∈ arrRelInt planes R_box τ₂ := by
        intro w hw hn0w
        have hw_W2 : w ∈ W₂ := by
          intro i hi
          obtain ⟨c, _, hc_eq⟩ := hPlaneMult i hi
          rw [hc_eq, real_inner_smul_left, hn0w, mul_zero]
        exact hDirLoc w hw_W2 (lt_of_lt_of_le hw (min_le_left _ _))

      have hBallChamber : ∀ w : R3, ‖w‖ < r₁ → inner ℝ n₀ w ≠ 0 →
          arrPtSign planes (y₂ + w) ∈ ({τ_in, τ_out} : Finset (ArrSign planes.length)) := by
        intro w hw hn0w
        have hyw_open : y₂ + w ∈ openCube3 R_box := by
          apply hBallCube
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          exact lt_of_lt_of_le hw (min_le_right _ _)
        have hyw_cl : y₂ + w ∈ closedCube3 R_box := fun i => le_of_lt (hyw_open i)
        have hyw_ball : y₂ + w ∈ Metric.ball y₂ r_loc ∩ closedCube3 R_box := by
          refine ⟨?_, hyw_cl⟩
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          exact lt_of_lt_of_le hw (min_le_left _ _)
        have hLe_yw : arrSignLe τ₂ (arrPtSign planes (y₂ + w)) := hBallLoc (y₂ + w) hyw_ball
        have hAv_yw : ∀ p ∈ planes, inner ℝ p.1 (y₂ + w) ≠ p.2 := by
          intro p hp
          rcases List.mem_iff_getElem.mp hp with ⟨idx, hidx, hp_eq⟩
          let i : Fin planes.length := ⟨idx, hidx⟩
          rw [← hp_eq]
          change inner ℝ (planes[i.val]'i.isLt).1 (y₂ + w) ≠ (planes[i.val]'i.isLt).2
          intro hEq_in
          have hSign1 : arrPtSign planes (y₂ + w) i = 1 := (hPtSign1 (y₂ + w) i).mpr hEq_in
          by_cases hi1 : τ₂ i = 1
          · obtain ⟨c, hc_ne, hc_eq⟩ := hPlaneMult i hi1
            have hy₂_eq : inner ℝ (planes[i.val]'i.isLt).1 y₂ = (planes[i.val]'i.isLt).2 := by
              rw [← hPtSign1, hy₂_rel.2]; exact hi1
            rw [inner_add_right, hy₂_eq, hc_eq, real_inner_smul_left] at hEq_in
            have hmul0 : c * inner ℝ n₀ w = 0 := by linarith
            exact (mul_eq_zero.mp hmul0).elim hc_ne hn0w
          · rcases hLe_yw i with hEq | h1
            · rw [hSign1] at hEq; exact hi1 hEq
            · exact hi1 h1
        have hMemS : arrPtSign planes (y₂ + w) ∈ S_adj :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨(hc4 _ hyw_cl).1, hAvoidRank3 _ hyw_cl hAv_yw⟩, hLe_yw⟩
        rwa [← hSadj_eq]

      have hSameSign : ∀ w₁ w₂ : R3, ‖w₁‖ < r₁ → ‖w₂‖ < r₁ →
          0 < inner ℝ n₀ w₁ * inner ℝ n₀ w₂ →
          arrPtSign planes (y₂ + w₁) = arrPtSign planes (y₂ + w₂) := by
        intro w₁ w₂ hw₁ hw₂ hProd
        have hLe1 : arrSignLe τ₂ (arrPtSign planes (y₂ + w₁)) := by
          apply hBallLoc (y₂ + w₁) ⟨?_, fun j => le_of_lt (hBallCube ?_ j)⟩
          · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
            exact lt_of_lt_of_le hw₁ (min_le_left _ _)
          · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
            exact lt_of_lt_of_le hw₁ (min_le_right _ _)
        have hLe2 : arrSignLe τ₂ (arrPtSign planes (y₂ + w₂)) := by
          apply hBallLoc (y₂ + w₂) ⟨?_, fun j => le_of_lt (hBallCube ?_ j)⟩
          · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
            exact lt_of_lt_of_le hw₂ (min_le_left _ _)
          · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
            exact lt_of_lt_of_le hw₂ (min_le_right _ _)
        funext i
        by_cases hi1 : τ₂ i = 1
        · obtain ⟨c, hc_ne, hc_eq⟩ := hPlaneMult i hi1
          have hy₂_eq : inner ℝ (planes[i.val]'i.isLt).1 y₂ = (planes[i.val]'i.isLt).2 := by
            rw [← hPtSign1, hy₂_rel.2]; exact hi1
          let u₁ : ℝ := c * inner ℝ n₀ w₁
          let u₂ : ℝ := c * inner ℝ n₀ w₂
          let b_i : ℝ := (planes[i.val]'i.isLt).2
          have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne
          have hSameC : 0 < u₁ * u₂ := by
            have : u₁ * u₂ = c ^ 2 * (inner ℝ n₀ w₁ * inner ℝ n₀ w₂) := by
              dsimp [u₁, u₂]; ring
            rw [this]; exact mul_pos hc2_pos hProd
          have hu1_ne : u₁ ≠ 0 := by
            intro h0; rw [h0, zero_mul] at hSameC; linarith
          have hu2_ne : u₂ ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hSameC; linarith
          have hiff_neg : u₁ < 0 ↔ u₂ < 0 := by
            constructor
            · intro h1; by_contra h2
              have : u₁ * u₂ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt h1) (by linarith)
              linarith
            · intro h2; by_contra h1
              have : u₁ * u₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_lt h2)
              linarith
          unfold arrPtSign; dsimp only
          change (if inner ℝ (planes[i.val]'i.isLt).1 (y₂ + w₁) < b_i then (0 : Fin 3)
                  else if inner ℝ (planes[i.val]'i.isLt).1 (y₂ + w₁) = b_i then 1 else 2) =
                 (if inner ℝ (planes[i.val]'i.isLt).1 (y₂ + w₂) < b_i then 0
                  else if inner ℝ (planes[i.val]'i.isLt).1 (y₂ + w₂) = b_i then 1 else 2)
          rw [inner_add_right, inner_add_right, hy₂_eq, hc_eq,
            real_inner_smul_left, real_inner_smul_left]
          change (if b_i + u₁ < b_i then (0 : Fin 3) else if b_i + u₁ = b_i then 1 else 2) =
                 (if b_i + u₂ < b_i then 0 else if b_i + u₂ = b_i then 1 else 2)
          have hlt1 : b_i + u₁ < b_i ↔ u₁ < 0 := ⟨by intro h; linarith, by intro h; linarith⟩
          have hlt2 : b_i + u₂ < b_i ↔ u₂ < 0 := ⟨by intro h; linarith, by intro h; linarith⟩
          have heq1 : ¬ (b_i + u₁ = b_i) := fun h => hu1_ne (by linarith)
          have heq2 : ¬ (b_i + u₂ = b_i) := fun h => hu2_ne (by linarith)
          simp only [hlt1, hlt2, hiff_neg, heq1, heq2, ↓reduceIte]
        · have he1 : τ₂ i = arrPtSign planes (y₂ + w₁) i :=
            (hLe1 i).resolve_right hi1
          have he2 : τ₂ i = arrPtSign planes (y₂ + w₂) i :=
            (hLe2 i).resolve_right hi1
          rw [← he1, ← he2]

      let s₀ : ℝ := r₁ / (2 * ‖n₀‖)
      have hs₀_pos : 0 < s₀ := div_pos hr₁_pos (mul_pos (by norm_num) hn₀_pos)
      have hs₀_norm : ‖s₀ • n₀‖ < r₁ := by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hs₀_pos)]
        have : s₀ * ‖n₀‖ = r₁ / 2 := by dsimp [s₀]; field_simp [ne_of_gt hn₀_pos]
        linarith
      have hs₀_neg_norm : ‖-(s₀ • n₀)‖ < r₁ := by rw [norm_neg]; exact hs₀_norm
      have hInPos : 0 < inner ℝ n₀ (s₀ • n₀) := by
        rw [inner_smul_right, real_inner_self_eq_norm_sq]
        exact mul_pos hs₀_pos (sq_pos_of_pos hn₀_pos)
      have hInNeg : inner ℝ n₀ (-(s₀ • n₀)) < 0 := by
        rw [inner_neg_right]; linarith
      have hOppNe : arrPtSign planes (y₂ + s₀ • n₀) ≠ arrPtSign planes (y₂ + -(s₀ • n₀)) := by
        obtain ⟨i₀, hi₀⟩ := hExists1
        obtain ⟨c, hc_ne, hc_eq⟩ := hPlaneMult i₀ hi₀
        have hy₂_eq : inner ℝ (planes[i₀.val]'i₀.isLt).1 y₂ = (planes[i₀.val]'i₀.isLt).2 := by
          rw [← hPtSign1, hy₂_rel.2]; exact hi₀
        intro hEq
        have hEq_i0 := congrFun hEq i₀
        rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
        · have h1 : arrPtSign planes (y₂ + s₀ • n₀) i₀ = 0 := by
            rw [hPtSign0, inner_add_right, hy₂_eq, hc_eq, real_inner_smul_left]
            have : c * inner ℝ n₀ (s₀ • n₀) < 0 := mul_neg_of_neg_of_pos hc_neg hInPos
            linarith
          have h2 : arrPtSign planes (y₂ + -(s₀ • n₀)) i₀ = 2 := by
            rw [hPtSign2, inner_add_right, hy₂_eq, hc_eq, real_inner_smul_left]
            have : 0 < c * inner ℝ n₀ (-(s₀ • n₀)) := mul_pos_of_neg_of_neg hc_neg hInNeg
            linarith
          rw [h1, h2] at hEq_i0; exact absurd hEq_i0 (by decide)
        · exact hc_ne rfl
        · have h1 : arrPtSign planes (y₂ + s₀ • n₀) i₀ = 2 := by
            rw [hPtSign2, inner_add_right, hy₂_eq, hc_eq, real_inner_smul_left]
            have : 0 < c * inner ℝ n₀ (s₀ • n₀) := mul_pos hc_pos hInPos
            linarith
          have h2 : arrPtSign planes (y₂ + -(s₀ • n₀)) i₀ = 0 := by
            rw [hPtSign0, inner_add_right, hy₂_eq, hc_eq, real_inner_smul_left]
            have : c * inner ℝ n₀ (-(s₀ • n₀)) < 0 := mul_neg_of_pos_of_neg hc_pos hInNeg
            linarith
          rw [h1, h2] at hEq_i0; exact absurd hEq_i0 (by decide)

      let τ_p := arrPtSign planes (y₂ + s₀ • n₀)
      let τ_m := arrPtSign planes (y₂ + -(s₀ • n₀))
      have hτp_mem : τ_p ∈ ({τ_in, τ_out} : Finset (ArrSign planes.length)) :=
        hBallChamber (s₀ • n₀) hs₀_norm (ne_of_gt hInPos)
      have hτm_mem : τ_m ∈ ({τ_in, τ_out} : Finset (ArrSign planes.length)) :=
        hBallChamber (-(s₀ • n₀)) hs₀_neg_norm (ne_of_lt hInNeg)
      let n_dir : R3 := if τ_p = τ_in then n₀ else -n₀
      have hndir_norm : ‖n_dir‖ = ‖n₀‖ := by
        dsimp [n_dir]; split_ifs <;> simp
      have hndir_ne : n_dir ≠ 0 := by
        intro h0; have := congrArg norm h0; rw [hndir_norm, norm_zero] at this; linarith
      have hs₀_ndir_norm : ‖s₀ • n_dir‖ < r₁ := by
        rw [norm_smul, hndir_norm, ← norm_smul]; exact hs₀_norm
      have hDirTri : ∀ w : R3, ‖w‖ < r₁ →
          (0 < inner ℝ n_dir w → y₂ + w ∈ arrRelInt planes R_box τ_in) ∧
          (inner ℝ n_dir w = 0 → y₂ + w ∈ arrRelInt planes R_box τ₂) ∧
          (inner ℝ n_dir w < 0 → y₂ + w ∈ arrRelInt planes R_box τ_out) := by
        intro w hw
        have hyw_cl : y₂ + w ∈ closedCube3 R_box := by
          intro j; apply le_of_lt; apply hBallCube
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          exact lt_of_lt_of_le hw (min_le_right _ _)
        refine ⟨?_, ?_, ?_⟩
        · intro hpos
          refine ⟨hyw_cl, ?_⟩
          dsimp [n_dir] at hpos
          split_ifs at hpos with hp_eq
          · rw [hSameSign w (s₀ • n₀) hw hs₀_norm (mul_pos hpos hInPos)]
            exact hp_eq
          · rw [inner_neg_left] at hpos
            have hwn : inner ℝ n₀ w < 0 := by linarith
            have hm_eq : τ_m = τ_in := by
              rcases Finset.mem_insert.mp hτp_mem with h1 | h1
              · exact absurd h1 hp_eq
              · have hp_out : τ_p = τ_out := Finset.mem_singleton.mp h1
                rcases Finset.mem_insert.mp hτm_mem with h2 | h2
                · exact h2
                · exfalso; apply hOppNe; change τ_p = τ_m; rw [hp_out, Finset.mem_singleton.mp h2]
            rw [hSameSign w (-(s₀ • n₀)) hw hs₀_neg_norm (mul_pos_of_neg_of_neg hwn hInNeg)]
            exact hm_eq
        · intro hzero
          have hn0w : inner ℝ n₀ w = 0 := by
            dsimp [n_dir] at hzero
            split_ifs at hzero with hp_eq
            · exact hzero
            · rw [inner_neg_left] at hzero; linarith
          exact hBallW2 w hw hn0w
        · intro hneg
          refine ⟨hyw_cl, ?_⟩
          dsimp [n_dir] at hneg
          split_ifs at hneg with hp_eq
          · have hm_out : τ_m = τ_out := by
              rcases Finset.mem_insert.mp hτm_mem with h2 | h2
              · exfalso; apply hOppNe; change τ_p = τ_m; rw [hp_eq, h2]
              · exact Finset.mem_singleton.mp h2
            rw [hSameSign w (-(s₀ • n₀)) hw hs₀_neg_norm (mul_pos_of_neg_of_neg hneg hInNeg)]
            exact hm_out
          · rw [inner_neg_left] at hneg
            have hwn : 0 < inner ℝ n₀ w := by linarith
            have hp_out : τ_p = τ_out := by
              rcases Finset.mem_insert.mp hτp_mem with h1 | h1
              · exact absurd h1 hp_eq
              · exact Finset.mem_singleton.mp h1
            rw [hSameSign w (s₀ • n₀) hw hs₀_norm (mul_pos hwn hInPos)]
            exact hp_out

      rcases Finset.mem_biUnion.mp hτin_C with ⟨h₁, _, hτin_h1⟩
      have hy₂_face_in : y₂ ∈ arrClosedFace planes R_box τ_in :=
        (hc5 τ_in (Finset.mem_filter.mp (hCimg_sub hτin_C)).1 y₂ hy₂_rel.1).mpr
          (by rw [hy₂_rel.2]; exact hLe_in)
      have hy₂_Y1 : y₂ ∈ Y_of h₁ := (hChSubY h₁ τ_in hτin_h1).1 hy₂_face_in
      rcases hy₂_Y1 with ⟨x₂, hx₂_cell1, hFx₂⟩
      have hx₂_cube : x₂ ∈ closedCube3 1 := hCellSub h₁ hx₂_cell1
      have hx₂_open1 : x₂ ∈ openCube3 1 := by
        by_contra hnot
        have hx₂_bdry : x₂ ∈ bdryC := ⟨hx₂_cube, hnot⟩
        exact Set.disjoint_left.mp hDisjB_bdry hy₂_B ⟨x₂, hx₂_bdry, hFx₂⟩

      by_cases hx₂_int : x₂ ∈ interior (polyCellSet h₁.1)
      · have hy₂_intY1 : y₂ ∈ interior (Y_of h₁) := by
          rw [hIntY_pre h₁, Set.mem_preimage, ← hFx₂, hEq_A h₁ hx₂_cell1]
          change A_inv_of h₁ (A_of h₁ x₂) ∈ interior (polyCellSet h₁.1)
          rwa [hLeft_A h₁ x₂]
        obtain ⟨r_y, hr_y, hBallY⟩ := Metric.isOpen_iff.mp isOpen_interior y₂ hy₂_intY1
        let s : ℝ := min r₁ r_y / (2 * ‖n_dir‖)
        have hs_pos : 0 < s := div_pos (lt_min hr₁_pos hr_y) (by rw [hndir_norm]; positivity)
        let w : R3 := -(s • n_dir)
        have hw_lt : ‖w‖ < min r₁ r_y := by
          dsimp [w]
          rw [norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
          have hnorm_pos : 0 < ‖n_dir‖ := by rw [hndir_norm]; exact hn₀_pos
          have : s * ‖n_dir‖ = min r₁ r_y / 2 := by dsimp [s]; field_simp [ne_of_gt hnorm_pos]
          linarith [lt_min hr₁_pos hr_y]
        have hw_neg : inner ℝ n_dir w < 0 := by
          dsimp [w]
          rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, hndir_norm]
          have : 0 < s * ‖n₀‖ ^ 2 := mul_pos hs_pos (sq_pos_of_pos hn₀_pos)
          linarith
        have hyw_out : y₂ + w ∈ arrRelInt planes R_box τ_out :=
          (hDirTri w (lt_of_lt_of_le hw_lt (min_le_left _ _))).2.2 hw_neg
        have hyw_Y1 : y₂ + w ∈ Y_of h₁ := by
          apply interior_subset (hBallY ?_)
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          exact lt_of_lt_of_le hw_lt (min_le_right _ _)
        refine Finset.mem_biUnion.mpr ⟨h₁, List.mem_toFinset.mpr (List.mem_attach _ h₁), ?_⟩
        exact Finset.mem_filter.mpr ⟨hτout_ch, ⟨y₂ + w, hyw_out, hyw_Y1⟩⟩
      · let d : R3 := (A_inv_of h₁).linear n_dir
        have hd_map : (A_of h₁).linear d = n_dir := (eL_of h₁).apply_symm_apply n_dir
        have hd_ne : d ≠ 0 := by
          intro hd0; rw [hd0, map_zero] at hd_map; exact hndir_ne hd_map.symm
        have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
        have hx_plus_int : x₂ + s₀ • d ∈ interior (polyCellSet h₁.1) := by
          have hInPosDir : 0 < inner ℝ n_dir (s₀ • n_dir) := by
            rw [inner_smul_right, real_inner_self_eq_norm_sq, hndir_norm]
            exact mul_pos hs₀_pos (sq_pos_of_pos hn₀_pos)
          have hy_plus_in : y₂ + s₀ • n_dir ∈ arrRelInt planes R_box τ_in :=
            (hDirTri (s₀ • n_dir) hs₀_ndir_norm).1 hInPosDir
          have hy_plus_intY1 : y₂ + s₀ • n_dir ∈ interior (Y_of h₁) :=
            (hChSubY h₁ τ_in hτin_h1).2 hy_plus_in
          rw [hIntY_pre h₁, Set.mem_preimage] at hy_plus_intY1
          have hA_plus : A_of h₁ (x₂ + s₀ • d) = y₂ + s₀ • n_dir := by
            rw [hAffAdd (A_of h₁) x₂ (s₀ • d), ← hEq_A h₁ hx₂_cell1, hFx₂, map_smul, hd_map]
          rw [← hA_plus] at hy_plus_intY1
          change A_inv_of h₁ (A_of h₁ (x₂ + s₀ • d)) ∈ interior (polyCellSet h₁.1) at hy_plus_intY1
          rwa [hLeft_A h₁] at hy_plus_intY1
        have hRayOut : ∀ s : ℝ, 0 < s → x₂ - s • d ∉ polyCellSet h₁.1 := by
          intro s hs hx_minus
          let a : ℝ := s / (s₀ + s)
          let b : ℝ := s₀ / (s₀ + s)
          have hsum_pos : 0 < s₀ + s := by linarith
          have ha_pos : 0 < a := div_pos hs hsum_pos
          have hb_nonneg : 0 ≤ b := le_of_lt (div_pos hs₀_pos hsum_pos)
          have hab : a + b = 1 := by dsimp [a, b]; field_simp [ne_of_gt hsum_pos]; ring
          have hCombo : a • (x₂ + s₀ • d) + b • (x₂ - s • d) = x₂ := by
            have hcancel : a * s₀ - b * s = 0 := by
              dsimp [a, b]; field_simp [ne_of_gt hsum_pos]; ring
            calc a • (x₂ + s₀ • d) + b • (x₂ - s • d)
                = (a + b) • x₂ + (a * s₀ - b * s) • d := by
                    rw [smul_add, smul_sub, add_smul, sub_smul, smul_smul, smul_smul]
                    abel
              _ = x₂ := by rw [hab, hcancel, one_smul, zero_smul, add_zero]
          have hx₂_in := (hPolyConv h₁.1).combo_interior_closure_mem_interior
            hx_plus_int (subset_closure hx_minus) ha_pos hb_nonneg hab
          rw [hCombo] at hx₂_in
          exact hx₂_int hx₂_in

        let badCells := cells.attach.toFinset.filter (fun h => x₂ ∉ polyCellSet h.1)
        let U_near : Set R3 := openCube3 1 \ (⋃ h ∈ badCells, polyCellSet h.1)
        have hOpenNear : IsOpen U_near :=
          (hOpenCube 1).sdiff (isClosed_biUnion_finset (fun h _ => hPolyClosed h.1))
        have hx₂_near : x₂ ∈ U_near := by
          refine ⟨hx₂_open1, ?_⟩
          intro hmem
          rcases Set.mem_iUnion₂.mp hmem with ⟨h, hh_bad, hx₂_h⟩
          exact (Finset.mem_filter.mp hh_bad).2 hx₂_h
        obtain ⟨r_x, hr_x, hBallX⟩ := Metric.isOpen_iff.mp hOpenNear x₂ hx₂_near
        let s_ray : ℝ := r_x / (2 * ‖d‖)
        have hs_ray_pos : 0 < s_ray := div_pos hr_x (mul_pos (by norm_num) hd_pos)
        let x_ray : R3 := x₂ - s_ray • d
        have hx_ray_near : x_ray ∈ U_near := by
          apply hBallX
          rw [Metric.mem_ball, dist_eq_norm]
          have : x_ray - x₂ = -(s_ray • d) := by dsimp [x_ray]; abel
          rw [this, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hs_ray_pos)]
          have : s_ray * ‖d‖ = r_x / 2 := by dsimp [s_ray]; field_simp [ne_of_gt hd_pos]
          linarith
        have hx_ray_cube : x_ray ∈ closedCube3 1 := fun i => le_of_lt (hx_ray_near.1 i)
        rw [hPart.2.2] at hx_ray_cube
        rcases hx_ray_cube with ⟨H₂, hH₂, hx_ray_H2⟩
        let h₂ : {H // H ∈ cells} := ⟨H₂, hH₂⟩
        have hx₂_cell2 : x₂ ∈ polyCellSet h₂.1 := by
          by_contra hnot2
          have hh₂_bad : h₂ ∈ badCells :=
            Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_attach _ h₂), hnot2⟩
          exact hx_ray_near.2 (Set.mem_biUnion hh₂_bad hx_ray_H2)
        let v₂ : R3 := (A_of h₂).linear d
        have hv₂_ne : v₂ ≠ 0 := fun hv0 =>
          hd_ne (hLinInj h₂ (by rw [map_zero]; exact hv0))
        have hv₂_pos : 0 < ‖v₂‖ := norm_pos_iff.mpr hv₂_ne
        let θ : ℝ := min (1 / 2) (r₁ / (2 * s_ray * ‖v₂‖))
        have hθ_pos : 0 < θ :=
          lt_min (by norm_num) (div_pos hr₁_pos (mul_pos (mul_pos (by norm_num) hs_ray_pos) hv₂_pos))
        have hθ_le1 : θ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
        let s : ℝ := θ * s_ray
        have hs_pos : 0 < s := mul_pos hθ_pos hs_ray_pos
        let x' : R3 := x₂ - s • d
        have hx'_cell2 : x' ∈ polyCellSet h₂.1 := by
          have hEqX' : (1 - θ) • x₂ + θ • x_ray = x' := by
            dsimp [x', x_ray, s]
            rw [smul_sub, sub_smul, one_smul, smul_smul]
            abel
          rw [← hEqX']
          exact hPolyConv h₂.1 hx₂_cell2 hx_ray_H2 (by linarith) (le_of_lt hθ_pos) (by ring)
        have hx'_not1 : x' ∉ polyCellSet h₁.1 := hRayOut s hs_pos
        let w : R3 := -(s • v₂)
        have hFx' : F x' = y₂ + w := by
          rw [hEq_A h₂ hx'_cell2]
          have hx'_add : x' = x₂ + -(s • d) := sub_eq_add_neg x₂ (s • d)
          rw [hx'_add, hAffAdd (A_of h₂) x₂ (-(s • d)), ← hEq_A h₂ hx₂_cell2, hFx₂,
            map_neg, map_smul]
        have hw_lt : ‖w‖ < r₁ := by
          dsimp [w, s]
          rw [norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
          have hθ_bound : θ ≤ r₁ / (2 * s_ray * ‖v₂‖) := min_le_right _ _
          have hdenom_pos : 0 < 2 * s_ray * ‖v₂‖ :=
            mul_pos (mul_pos (by norm_num) hs_ray_pos) hv₂_pos
          have hle : (θ * s_ray) * ‖v₂‖ ≤ r₁ / 2 := by
            have := mul_le_mul_of_nonneg_right hθ_bound
              (le_of_lt (mul_pos hs_ray_pos hv₂_pos))
            have hEqR : (r₁ / (2 * s_ray * ‖v₂‖)) * (s_ray * ‖v₂‖) = r₁ / 2 := by
              field_simp [ne_of_gt hs_ray_pos, ne_of_gt hv₂_pos]
            linarith
          linarith
        rcases lt_trichotomy (inner ℝ n_dir w) 0 with hw_neg | hw_zero | hw_pos
        · have hyw_out : y₂ + w ∈ arrRelInt planes R_box τ_out :=
            (hDirTri w hw_lt).2.2 hw_neg
          have hyw_Y2 : y₂ + w ∈ Y_of h₂ := ⟨x', hx'_cell2, hFx'⟩
          refine Finset.mem_biUnion.mpr ⟨h₂, List.mem_toFinset.mpr (List.mem_attach _ h₂), ?_⟩
          exact Finset.mem_filter.mpr ⟨hτout_ch, ⟨y₂ + w, hyw_out, hyw_Y2⟩⟩
        · exfalso
          have hyw_rel2 : y₂ + w ∈ arrRelInt planes R_box τ₂ := (hDirTri w hw_lt).2.1 hw_zero
          have hyw_face_in : y₂ + w ∈ arrClosedFace planes R_box τ_in :=
            (hc5 τ_in (Finset.mem_filter.mp (hCimg_sub hτin_C)).1 (y₂ + w) hyw_rel2.1).mpr
              (by rw [hyw_rel2.2]; exact hLe_in)
          have hyw_Y1 : y₂ + w ∈ Y_of h₁ := (hChSubY h₁ τ_in hτin_h1).1 hyw_face_in
          rcases hyw_Y1 with ⟨x₁, hx₁_cell1, hFx₁⟩
          have hx_eq : x₁ = x' :=
            hInjF (hCellSub h₁ hx₁_cell1) (hCellSub h₂ hx'_cell2) (by rw [hFx₁, hFx'])
          exact hx'_not1 (hx_eq ▸ hx₁_cell1)
        · exfalso
          have hyw_rel_in : y₂ + w ∈ arrRelInt planes R_box τ_in := (hDirTri w hw_lt).1 hw_pos
          have hyw_Y1 : y₂ + w ∈ Y_of h₁ :=
            interior_subset ((hChSubY h₁ τ_in hτin_h1).2 hyw_rel_in)
          rcases hyw_Y1 with ⟨x₁, hx₁_cell1, hFx₁⟩
          have hx_eq : x₁ = x' :=
            hInjF (hCellSub h₁ hx₁_cell1) (hCellSub h₂ hx'_cell2) (by rw [hFx₁, hFx'])
          exact hx'_not1 (hx_eq ▸ hx₁_cell1)

    have hRankLe1 : ∀ z ∈ closedCube3 R_box,
        arrRank planes (arrPtSign planes z) ≤ 1 →
        ∃ p₁ ∈ planes, ∃ p₂ ∈ planes,
          inner ℝ p₁.1 z = p₁.2 ∧ inner ℝ p₂.1 z = p₂.2 ∧ ∀ c : ℝ, p₂.1 ≠ c • p₁.1 := by
      intro z _ hRk1
      let τ := arrPtSign planes z
      let W := arrDirSubmod planes τ
      have hEx1 : ∃ i₁ : Fin planes.length, τ i₁ = 1 := by
        by_contra hNone; push_neg at hNone
        have hTop : W = ⊤ := by
          ext v; simp only [Submodule.mem_top, iff_true]
          intro i hi; exact absurd hi (hNone i)
        have h3 : arrRank planes τ = 3 := by
          change Module.finrank ℝ W = 3
          rw [hTop, finrank_top, finrank_euclideanSpace_fin]
        dsimp [τ] at h3
        omega
      obtain ⟨i₁, hi₁⟩ := hEx1
      let p₁ := planes[i₁.val]'i₁.isLt
      have hp₁_mem : p₁ ∈ planes := List.getElem_mem i₁.isLt
      have hp₁_nz : p₁.1 ≠ 0 := hGridSpec.2.2.1 p₁ hp₁_mem
      have hp₁_eq : inner ℝ p₁.1 z = p₁.2 := (hPtSign1 z i₁).mp hi₁
      have hEx2 : ∃ i₂ : Fin planes.length, τ i₂ = 1 ∧
          ∀ c : ℝ, (planes[i₂.val]'i₂.isLt).1 ≠ c • p₁.1 := by
        by_contra hAllMult; push_neg at hAllMult
        let S₁ : Submodule ℝ R3 := ℝ ∙ p₁.1
        have hSubW : S₁ᗮ ≤ W := by
          intro v hv i hi
          obtain ⟨c, hc⟩ := hAllMult i hi
          have hv0 : inner ℝ p₁.1 v = 0 :=
            (Submodule.mem_orthogonal S₁ v).mp hv p₁.1 (Submodule.mem_span_singleton_self p₁.1)
          rw [hc, real_inner_smul_left, hv0, mul_zero]
        have hFinS1 : Module.finrank ℝ S₁ = 1 := finrank_span_singleton hp₁_nz
        have hFinOrthS1 : Module.finrank ℝ ↥S₁ᗮ = 2 := by
          have hSum := Submodule.finrank_add_finrank_orthogonal S₁
          rw [hFinS1, finrank_euclideanSpace_fin] at hSum
          omega
        have hLeFin : Module.finrank ℝ ↥S₁ᗮ ≤ arrRank planes τ := Submodule.finrank_mono hSubW
        dsimp [τ] at hLeFin
        omega
      obtain ⟨i₂, hi₂, hNotMult⟩ := hEx2
      exact ⟨p₁, hp₁_mem, planes[i₂.val]'i₂.isLt, List.getElem_mem i₂.isLt,
        hp₁_eq, (hPtSign1 z i₂).mp hi₂, hNotMult⟩

    let mkAvoidPlane : R3 → (R3 × ℝ) → (R3 × ℝ) → (R3 × ℝ) :=
      fun y₀ p₁ p₂ =>
        ((inner ℝ p₁.1 y₀ - p₁.2) • p₂.1 - (inner ℝ p₂.1 y₀ - p₂.2) • p₁.1,
         (inner ℝ p₁.1 y₀ - p₁.2) * p₂.2 - (inner ℝ p₂.1 y₀ - p₂.2) * p₁.2)
    let avoidPlanes : R3 → List (R3 × ℝ) :=
      fun y₀ =>
        (planes.flatMap (fun p₁ => planes.map (fun p₂ => mkAvoidPlane y₀ p₁ p₂))).filter
          (fun q => decide (q.1 ≠ 0))

    have hSegRank2 : ∀ (y₀ y₁ : R3),
        (∀ p ∈ planes, inner ℝ p.1 y₀ ≠ p.2) →
        (∀ q ∈ avoidPlanes y₀, inner ℝ q.1 y₁ ≠ q.2) →
        ∀ θ : ℝ, (1 - θ) • y₀ + θ • y₁ ∈ closedCube3 R_box →
        2 ≤ arrRank planes (arrPtSign planes ((1 - θ) • y₀ + θ • y₁)) := by
      intro y₀ y₁ hAv₀ hAv₁ θ hz_cl
      let z := (1 - θ) • y₀ + θ • y₁
      by_contra hlt2
      have hle1 : arrRank planes (arrPtSign planes z) ≤ 1 := by
        dsimp [z]; omega
      obtain ⟨p₁, hp₁, p₂, hp₂, hz₁, hz₂, hNotMult⟩ := hRankLe1 z hz_cl hle1
      let a₁ : ℝ := inner ℝ p₁.1 y₀ - p₁.2
      let a₂ : ℝ := inner ℝ p₂.1 y₀ - p₂.2
      have ha₁_ne : a₁ ≠ 0 := sub_ne_zero.mpr (hAv₀ p₁ hp₁)
      let q := mkAvoidPlane y₀ p₁ p₂
      have hq_nz : q.1 ≠ 0 := by
        intro hq0
        have hsub : a₁ • p₂.1 - a₂ • p₁.1 = 0 := hq0
        have hp2_eq : p₂.1 = (a₁⁻¹ * a₂) • p₁.1 := by
          calc p₂.1 = a₁⁻¹ • (a₁ • p₂.1) := by rw [inv_smul_smul₀ ha₁_ne]
            _ = a₁⁻¹ • (a₂ • p₁.1) := by rw [sub_eq_zero.mp hsub]
            _ = (a₁⁻¹ * a₂) • p₁.1 := smul_smul _ _ _
        exact hNotMult (a₁⁻¹ * a₂) hp2_eq
      have hq_mem : q ∈ avoidPlanes y₀ := by
        refine List.mem_filter.mpr ⟨?_, decide_eq_true hq_nz⟩
        exact List.mem_flatMap.mpr ⟨p₁, hp₁, List.mem_map_of_mem hp₂⟩
      have hqy₀ : inner ℝ q.1 y₀ = q.2 := by
        dsimp [q, mkAvoidPlane]
        rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
        ring
      have hqz : inner ℝ q.1 z = q.2 := by
        dsimp [q, mkAvoidPlane]
        rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hz₁, hz₂]
      have hLin : q.2 = (1 - θ) * q.2 + θ * inner ℝ q.1 y₁ := by
        calc q.2 = inner ℝ q.1 z := hqz.symm
          _ = (1 - θ) * inner ℝ q.1 y₀ + θ * inner ℝ q.1 y₁ := by
              dsimp [z]; rw [inner_add_right, inner_smul_right, inner_smul_right]
          _ = (1 - θ) * q.2 + θ * inner ℝ q.1 y₁ := by rw [hqy₀]
      have hProd0 : θ * (inner ℝ q.1 y₁ - q.2) = 0 := by linarith
      have hqy₁_ne : inner ℝ q.1 y₁ - q.2 ≠ 0 := sub_ne_zero.mpr (hAv₁ q hq_mem)
      have hθ0 : θ = 0 := (mul_eq_zero.mp hProd0).resolve_right hqy₁_ne
      have hzy₀ : z = y₀ := by dsimp [z]; rw [hθ0]; simp
      rw [hzy₀] at hz₁
      exact hAv₀ p₁ hp₁ hz₁

    have hSegProp : ∀ y_a ∈ B, ∀ y_b ∈ B,
        (∀ θ ∈ Set.Icc (0 : ℝ) 1,
          2 ≤ arrRank planes (arrPtSign planes ((1 - θ) • y_a + θ • y_b))) →
        (∃ τ₃ ∈ C_img, y_a ∈ arrClosedFace planes R_box τ₃) →
        (∃ τ₃ ∈ C_img, y_b ∈ arrClosedFace planes R_box τ₃) := by
      intro y_a hy_a y_b hy_b hRk2 ⟨τ_start, hτ_start, hya_face⟩
      let cl : ℝ → ℝ := fun t => max 0 (min 1 t)
      let γ : ℝ → R3 := fun t => (1 - cl t) • y_a + cl t • y_b
      have hCont_cl : Continuous cl :=
        continuous_const.max (continuous_const.min continuous_id)
      have hCont_γ : Continuous γ :=
        ((continuous_const.sub hCont_cl).smul continuous_const).add
          (hCont_cl.smul continuous_const)
      have hcl_Icc : ∀ t : ℝ, cl t ∈ Set.Icc (0 : ℝ) 1 := fun t =>
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      have hγ_B : ∀ t : ℝ, γ t ∈ B := fun t =>
        convex_ball (F 0) ε hy_a hy_b
          (sub_nonneg.mpr (hcl_Icc t).2) (hcl_Icc t).1 (by ring)
      let K_in : Set ℝ := ⋃ τ₃ ∈ C_img, γ ⁻¹' arrClosedFace planes R_box τ₃
      let K_out : Set ℝ := ⋃ τ₃ ∈ ch_all \ C_img, γ ⁻¹' arrClosedFace planes R_box τ₃
      have hClosed_Kin : IsClosed K_in := by
        refine isClosed_biUnion_finset (fun τ₃ hτ₃ => ?_)
        exact (hc7 τ₃ (Finset.mem_filter.mp (hCimg_sub hτ₃)).1).2.1.isClosed.preimage hCont_γ
      have hClosed_Kout : IsClosed K_out := by
        refine isClosed_biUnion_finset (fun τ₃ hτ₃ => ?_)
        have hch := (Finset.mem_sdiff.mp hτ₃).1
        exact (hc7 τ₃ (Finset.mem_filter.mp hch).1).2.1.isClosed.preimage hCont_γ
      have hCovR : (Set.univ : Set ℝ) ⊆ K_in ∪ K_out := by
        intro t _
        let z := γ t
        have hz_B : z ∈ B := hγ_B t
        have hz_open : z ∈ openCube3 R_box := hB_sub_open hz_B
        have hz_cl : z ∈ closedCube3 R_box := fun i => le_of_lt (hz_open i)
        let σ := arrPtSign planes z
        have hσ_real : σ ∈ arrRealizable planes R_box := (hc4 z hz_cl).1
        have hz_rel : z ∈ arrRelInt planes R_box σ := (hc4 z hz_cl).2
        have hσ_ge2 : 2 ≤ arrRank planes σ := hRk2 (cl t) (hcl_Icc t)
        have hσ_le3 : arrRank planes σ ≤ 3 := (hc7 σ hσ_real).1
        have hExCh : ∃ τ₃ ∈ ch_all, z ∈ arrClosedFace planes R_box τ₃ := by
          rcases (by omega : arrRank planes σ = 2 ∨ arrRank planes σ = 3) with hrk2 | hrk3
          · have hBaryOpen : arrBary planes R_box σ ∈ openCube3 R_box :=
              hOpenCube_of_relInt σ z (arrBary planes R_box σ) hz_rel hz_open
                (hc10 σ hσ_real).2.2.1
            have hCard2 := hc20 σ hσ_real hrk2 hBaryOpen
            have hCardPos : 0 < (@Finset.filter _
                (fun τ₃ : ArrSign planes.length => arrRank planes τ₃ = 3 ∧ arrSignLe σ τ₃)
                (Classical.decPred _) (arrRealizable planes R_box)).card := by
              rw [hCard2]; norm_num
            obtain ⟨τ₃, hτ₃_filt⟩ := Finset.card_pos.mp hCardPos
            have hτ₃_mem :=
              (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτ₃_filt
            exact ⟨τ₃, Finset.mem_filter.mpr ⟨hτ₃_mem.1, hτ₃_mem.2.1⟩,
              (hc5 τ₃ hτ₃_mem.1 z hz_cl).mpr hτ₃_mem.2.2⟩
          · exact ⟨σ, Finset.mem_filter.mpr ⟨hσ_real, hrk3⟩,
              (hc5 σ hσ_real z hz_cl).mpr (hc1 σ)⟩
        obtain ⟨τ₃, hτ₃_ch, hz_face⟩ := hExCh
        by_cases hτ₃_in : τ₃ ∈ C_img
        · exact Or.inl (Set.mem_biUnion hτ₃_in hz_face)
        · exact Or.inr (Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨hτ₃_ch, hτ₃_in⟩) hz_face)
      have hDisjK : Disjoint K_in K_out := by
        rw [Set.disjoint_left]
        intro t ht_in ht_out
        rcases Set.mem_iUnion₂.mp ht_in with ⟨τ_in, hτ_in, hz_in⟩
        rcases Set.mem_iUnion₂.mp ht_out with ⟨τ_out, hτ_out_diff, hz_out⟩
        rcases Finset.mem_sdiff.mp hτ_out_diff with ⟨hτ_out_ch, hτ_out_not⟩
        have hNe_out : τ_out ≠ τ_in := fun hEq => hτ_out_not (hEq ▸ hτ_in)
        let z := γ t
        have hz_B : z ∈ B := hγ_B t
        have hz_open : z ∈ openCube3 R_box := hB_sub_open hz_B
        have hz_cl : z ∈ closedCube3 R_box := fun i => le_of_lt (hz_open i)
        let σ := arrPtSign planes z
        have hσ_real : σ ∈ arrRealizable planes R_box := (hc4 z hz_cl).1
        have hz_rel : z ∈ arrRelInt planes R_box σ := (hc4 z hz_cl).2
        have hLe_in : arrSignLe σ τ_in :=
          (hc5 τ_in (Finset.mem_filter.mp (hCimg_sub hτ_in)).1 z hz_cl).mp hz_in
        have hLe_out : arrSignLe σ τ_out :=
          (hc5 τ_out (Finset.mem_filter.mp hτ_out_ch).1 z hz_cl).mp hz_out
        have hσ_ge2 : 2 ≤ arrRank planes σ := hRk2 (cl t) (hcl_Icc t)
        have hσ_le3 : arrRank planes σ ≤ 3 := (hc7 σ hσ_real).1
        rcases (by omega : arrRank planes σ = 2 ∨ arrRank planes σ = 3) with hrk2 | hrk3
        · exact hτ_out_not
            (hWallCross σ τ_in τ_out z hσ_real hrk2 hz_rel hz_B
              hτ_in hLe_in hτ_out_ch hLe_out hNe_out)
        · have hEq_in : σ = τ_in := by
            by_contra hne
            have hlt := hc8 σ hσ_real τ_in (Finset.mem_filter.mp (hCimg_sub hτ_in)).1 ⟨hLe_in, hne⟩
            have hrk_in : arrRank planes τ_in = 3 := (Finset.mem_filter.mp (hCimg_sub hτ_in)).2
            omega
          have hEq_out : σ = τ_out := by
            by_contra hne
            have hlt := hc8 σ hσ_real τ_out (Finset.mem_filter.mp hτ_out_ch).1 ⟨hLe_out, hne⟩
            have hrk_out : arrRank planes τ_out = 3 := (Finset.mem_filter.mp hτ_out_ch).2
            omega
          exact hNe_out (hEq_out.symm.trans hEq_in)
      have hKin_compl : K_in = K_outᶜ := by
        ext t
        constructor
        · intro ht hto; exact Set.disjoint_left.mp hDisjK ht hto
        · intro hnot
          rcases hCovR (Set.mem_univ t) with htin | htout
          · exact htin
          · exact absurd htout hnot
      have hKout_compl : K_out = K_inᶜ := by
        ext t
        constructor
        · intro hto htin; exact Set.disjoint_left.mp hDisjK htin hto
        · intro hnot
          rcases hCovR (Set.mem_univ t) with htin | htout
          · exact absurd htin hnot
          · exact htout
      have hOpen_Kin : IsOpen K_in := by rw [hKin_compl]; exact isOpen_compl_iff.mpr hClosed_Kout
      have hOpen_Kout : IsOpen K_out := by rw [hKout_compl]; exact isOpen_compl_iff.mpr hClosed_Kin
      have h0_in : (0 : ℝ) ∈ K_in := by
        refine Set.mem_biUnion hτ_start ?_
        have hγ0 : γ 0 = y_a := by simp [γ, cl]
        simpa [hγ0] using hya_face
      have hUniv_in : (Set.univ : Set ℝ) ⊆ K_in :=
        isPreconnected_univ.subset_left_of_subset_union
          hOpen_Kin hOpen_Kout hDisjK hCovR ⟨0, trivial, h0_in⟩
      have h1_in : (1 : ℝ) ∈ K_in := hUniv_in trivial
      rcases Set.mem_iUnion₂.mp h1_in with ⟨τ₃, hτ₃, h1_face⟩
      have hγ1 : γ 1 = y_b := by simp [γ, cl]
      exact ⟨τ₃, hτ₃, by simpa [hγ1] using h1_face⟩

    have h0_mem_part : ∃ H₀ ∈ cells, (0 : R3) ∈ polyCellSet H₀ := by
      have h0 := h0_cube; rwa [hPart.2.2] at h0
    rcases h0_mem_part with ⟨H₀, hH₀, h0_H0⟩
    let h₀ : {H // H ∈ cells} := ⟨H₀, hH₀⟩
    have hF0_cl : F 0 ∈ closure (interior (Y_of h₀)) := by
      rw [hClIntY h₀]; exact ⟨0, h0_H0, rfl⟩
    have hStartNe : (B ∩ interior (Y_of h₀)).Nonempty :=
      mem_closure_iff.mp hF0_cl B Metric.isOpen_ball (Metric.mem_ball_self hε_pos)
    obtain ⟨y_start, ⟨hy_start_B, hy_start_intY⟩, hy_start_av⟩ :=
      hAvoidPlanes planes hGridSpec.2.2.1 (B ∩ interior (Y_of h₀))
        (Metric.isOpen_ball.inter isOpen_interior) hStartNe
    have hy_start_cl : y_start ∈ closedCube3 R_box :=
      fun i => le_of_lt (hB_sub_open hy_start_B i)
    let τ_start := arrPtSign planes y_start
    have hτ_start_C : τ_start ∈ C_img := by
      refine Finset.mem_biUnion.mpr ⟨h₀, List.mem_toFinset.mpr (List.mem_attach _ h₀), ?_⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨(hc4 _ hy_start_cl).1, hAvoidRank3 _ hy_start_cl hy_start_av⟩,
         ⟨y_start, (hc4 _ hy_start_cl).2, interior_subset hy_start_intY⟩⟩
    have hy_start_face : y_start ∈ arrClosedFace planes R_box τ_start :=
      (hc5 τ_start (hc4 _ hy_start_cl).1 y_start hy_start_cl).mpr (hc1 τ_start)

    refine ⟨ε, hε_pos, ?_⟩
    rw [← hCompImg.isClosed.closure_eq]
    intro y hy_B
    rw [Metric.mem_closure_iff]
    intro r hr
    obtain ⟨y_end, ⟨hy_end_B, hy_end_ball⟩, hy_end_av⟩ :=
      hAvoidPlanes planes hGridSpec.2.2.1 (B ∩ Metric.ball y r)
        (Metric.isOpen_ball.inter Metric.isOpen_ball)
        ⟨y, hy_B, Metric.mem_ball_self hr⟩
    let L_all : List (R3 × ℝ) := planes ++ avoidPlanes y_start ++ avoidPlanes y_end
    have hLall_nz : ∀ q ∈ L_all, q.1 ≠ 0 := by
      intro q hq
      rcases List.mem_append.mp hq with hq12 | hq3
      · rcases List.mem_append.mp hq12 with hq1 | hq2
        · exact hGridSpec.2.2.1 q hq1
        · exact of_decide_eq_true (List.mem_filter.mp hq2).2
      · exact of_decide_eq_true (List.mem_filter.mp hq3).2
    obtain ⟨y_mid, hy_mid_B, hy_mid_av⟩ :=
      hAvoidPlanes L_all hLall_nz B Metric.isOpen_ball ⟨F 0, Metric.mem_ball_self hε_pos⟩
    have hy_mid_av_s : ∀ q ∈ avoidPlanes y_start, inner ℝ q.1 y_mid ≠ q.2 :=
      fun q hq => hy_mid_av q (List.mem_append_left _ (List.mem_append_right _ hq))
    have hy_mid_av_e : ∀ q ∈ avoidPlanes y_end, inner ℝ q.1 y_mid ≠ q.2 :=
      fun q hq => hy_mid_av q (List.mem_append_right _ hq)
    have hMidFace : ∃ τ₃ ∈ C_img, y_mid ∈ arrClosedFace planes R_box τ₃ := by
      refine hSegProp y_start hy_start_B y_mid hy_mid_B ?_ ⟨τ_start, hτ_start_C, hy_start_face⟩
      intro θ hθ
      have hz_B : (1 - θ) • y_start + θ • y_mid ∈ B :=
        convex_ball (F 0) ε hy_start_B hy_mid_B (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
      exact hSegRank2 y_start y_mid hy_start_av hy_mid_av_s θ
        (fun i => le_of_lt (hB_sub_open hz_B i))
    have hEndFace : ∃ τ₃ ∈ C_img, y_end ∈ arrClosedFace planes R_box τ₃ := by
      refine hSegProp y_mid hy_mid_B y_end hy_end_B ?_ hMidFace
      intro θ hθ
      have hz_B : (1 - θ) • y_mid + θ • y_end ∈ B :=
        convex_ball (F 0) ε hy_mid_B hy_end_B (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
      have hSwap : (1 - θ) • y_mid + θ • y_end = (1 - (1 - θ)) • y_end + (1 - θ) • y_mid := by
        have : 1 - (1 - θ) = θ := by ring
        rw [this, add_comm]
      rw [hSwap]
      exact hSegRank2 y_end y_mid hy_end_av hy_mid_av_e (1 - θ)
        (fun i => le_of_lt (hB_sub_open (hSwap ▸ hz_B) i))
    rcases hEndFace with ⟨τ₃, hτ₃, hy_end_face⟩
    have hy_end_img : y_end ∈ F '' closedCube3 1 := by
      rw [hImg_eq_union]
      exact Set.mem_biUnion hτ₃ hy_end_face
    exact ⟨y_end, hy_end_img, by rwa [dist_comm]⟩

  
  
  
  have hTetRoundTrip : ∀ t ∈ K.tets, ∀ w ∈ zhSimplexCarrier K.n (zhTetFinset t),
      c2aTetCoordProj t w ∈ stdTetSet3 ∧
      zhStdTetEmbed K.n t (c2aTetCoordProj t w) = w := by
    intro t ht w hw
    have hCard4 : (zhTetFinset t).card = 4 := hMan.2.2.1 t ht
    dsimp [zhTetFinset] at hCard4
    have ht0_not : t.1 ∉ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin K.n)) := by
      intro hmem
      rw [Finset.insert_eq_of_mem hmem] at hCard4
      have hle1 := Finset.card_insert_le t.2.1 ({t.2.2.1, t.2.2.2} : Finset (Fin K.n))
      have hle2 := Finset.card_insert_le t.2.2.1 ({t.2.2.2} : Finset (Fin K.n))
      rw [Finset.card_singleton] at hle2
      omega
    rw [Finset.card_insert_of_notMem ht0_not] at hCard4
    have ht1_not : t.2.1 ∉ ({t.2.2.1, t.2.2.2} : Finset (Fin K.n)) := by
      intro hmem
      rw [Finset.insert_eq_of_mem hmem] at hCard4
      have hle2 := Finset.card_insert_le t.2.2.1 ({t.2.2.2} : Finset (Fin K.n))
      rw [Finset.card_singleton] at hle2
      omega
    rw [Finset.card_insert_of_notMem ht1_not] at hCard4
    have ht2_not : t.2.2.1 ∉ ({t.2.2.2} : Finset (Fin K.n)) := by
      intro hmem
      rw [Finset.insert_eq_of_mem hmem, Finset.card_singleton] at hCard4
      omega
    have hSum4 : w t.1 + (w t.2.1 + (w t.2.2.1 + w t.2.2.2)) = 1 := by
      have hSubSum := Finset.sum_subset (Finset.subset_univ (zhTetFinset t))
        (fun i _ hi => hw.2.2 i hi)
      rw [hw.2.1] at hSubSum
      dsimp [zhTetFinset] at hSubSum
      rw [Finset.sum_insert ht0_not, Finset.sum_insert ht1_not,
        Finset.sum_insert ht2_not, Finset.sum_singleton] at hSubSum
      exact hSubSum
    have hu0 : (c2aTetCoordProj t w) 0 = w t.2.1 := by simp [c2aTetCoordProj, BraidClosure.mkR3]
    have hu1 : (c2aTetCoordProj t w) 1 = w t.2.2.1 := by simp [c2aTetCoordProj, BraidClosure.mkR3]
    have hu2 : (c2aTetCoordProj t w) 2 = w t.2.2.2 := by simp [c2aTetCoordProj, BraidClosure.mkR3]
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hu0]; exact hw.1 t.2.1
      · rw [hu1]; exact hw.1 t.2.2.1
      · rw [hu2]; exact hw.1 t.2.2.2
      · rw [hu0, hu1, hu2]; linarith [hw.1 t.1]
    · ext i
      simp only [zhStdTetEmbed, zhTetBaryComb, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hu0, hu1, hu2]
      have h10 : 1 - w t.2.1 - w t.2.2.1 - w t.2.2.2 = w t.1 := by linarith
      rw [h10]
      have hne01 : t.1 ≠ t.2.1 := fun h => ht0_not (by simp [h])
      have hne02 : t.1 ≠ t.2.2.1 := fun h => ht0_not (by simp [h])
      have hne03 : t.1 ≠ t.2.2.2 := fun h => ht0_not (by simp [h])
      have hne12 : t.2.1 ≠ t.2.2.1 := fun h => ht1_not (by simp [h])
      have hne13 : t.2.1 ≠ t.2.2.2 := fun h => ht1_not (by simp [h])
      have hne23 : t.2.2.1 ≠ t.2.2.2 := Finset.notMem_singleton.mp ht2_not
      by_cases hi0 : i = t.1
      · subst hi0; simp [hne01, hne02, hne03]
      · by_cases hi1 : i = t.2.1
        · subst hi1; simp [Ne.symm hne01, hne12, hne13]
        · by_cases hi2 : i = t.2.2.1
          · subst hi2; simp [Ne.symm hne02, Ne.symm hne12, hne23]
          · by_cases hi3 : i = t.2.2.2
            · subst hi3; simp [Ne.symm hne03, Ne.symm hne13, Ne.symm hne23]
            · have hi_not : i ∉ zhTetFinset t := by
                simp [zhTetFinset, hi0, hi1, hi2, hi3]
              simp [hi0, hi1, hi2, hi3, hw.2.2 i hi_not]

  have hStarOfPos : ∀ w ∈ K.carrier, ∀ v : Fin K.n, 0 < w v → w ∈ K.closedStar v := by
    rintro w ⟨t, ht, hw_t⟩ v hwv
    have hv_in : v ∈ zhTetFinset t := by
      by_contra hnot
      have h0 := hw_t.2.2 v hnot
      linarith
    exact ⟨t, ht, hv_in, hw_t⟩

  have hPtOpen : ∀ q₀ ∈ openCube3 (31 / 32),
      ∃ δ : ℝ, 0 < δ ∧ Metric.ball (E_box q₀) δ ∩ K.carrier ⊆ E_box '' openCube3 (31 / 32) := by
    intro q₀ hq₀
    have hq₀_cube : q₀ ∈ closedCube3 1 :=
      fun i => le_trans (le_of_lt (hq₀ i)) (by norm_num)
    let w₀ : Fin K.n → ℝ := E_box q₀
    have hw₀_K : w₀ ∈ K.carrier := hSubK ⟨q₀, hq₀_cube, rfl⟩
    have hExV0 : ∃ v₀ : Fin K.n, 0 < w₀ v₀ := by
      rcases hw₀_K with ⟨_, _, _, hw₀_sum, _⟩
      by_contra hAllLe
      push_neg at hAllLe
      have hle0 : ∑ i : Fin K.n, w₀ i ≤ 0 := Finset.sum_nonpos (fun i _ => hAllLe i)
      linarith
    obtain ⟨v₀, hv₀_pos⟩ := hExV0
    have hContEv0 : ContinuousOn (fun q => E_box q v₀) (closedCube3 1) :=
      (continuous_apply v₀).comp_continuousOn hContE
    obtain ⟨δ_q, hδ_q_pos, hBall_q⟩ :=
      Metric.continuousOn_iff.mp hContEv0 q₀ hq₀_cube (w₀ v₀ / 2) (half_pos hv₀_pos)
    let m_q₀ : ℝ := max (|q₀ 0|) (max (|q₀ 1|) (|q₀ 2|))
    have hm_lt : m_q₀ < 31 / 32 := max_lt (hq₀ 0) (max_lt (hq₀ 1) (hq₀ 2))
    let r₀ : ℝ := min ((31 / 32 - m_q₀) / 2) (δ_q / 4)
    have hr₀_pos : 0 < r₀ := lt_min (by linarith) (by linarith)
    let κ : R3 →ᵃ[ℝ] R3 := {
      toFun := fun u => r₀ • u + q₀
      linear := LinearMap.lsmul ℝ R3 r₀
      map_vadd' := fun p v => by
        change r₀ • (v + p) + q₀ = r₀ • v + (r₀ • p + q₀)
        rw [smul_add, add_assoc]
    }
    have hκ0 : κ 0 = q₀ := by change r₀ • (0 : R3) + q₀ = q₀; simp
    have hInj_κ : Function.Injective κ := by
      intro u₁ u₂ hEq
      have hsmul : r₀ • u₁ = r₀ • u₂ := add_right_cancel hEq
      exact smul_right_injective R3 (ne_of_gt hr₀_pos) hsmul
    have hMaps_κ_3132 : Set.MapsTo κ (closedCube3 1) (openCube3 (31 / 32)) := by
      intro u hu i
      have hqi_le : |q₀ i| ≤ m_q₀ := by
        fin_cases i
        · exact le_max_left _ _
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · exact le_trans (le_max_right _ _) (le_max_right _ _)
      have hui : |u i| ≤ 1 := hu i
      have hr₀_bound : r₀ ≤ (31 / 32 - m_q₀) / 2 := min_le_left _ _
      change |(r₀ • u + q₀) i| < 31 / 32
      have hCoord : (r₀ • u + q₀) i = r₀ * u i + q₀ i := by
        simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hCoord]
      have htri : |r₀ * u i + q₀ i| ≤ |r₀ * u i| + |q₀ i| := abs_add_le _ _
      rw [abs_mul, abs_of_pos hr₀_pos] at htri
      have hmul : r₀ * |u i| ≤ r₀ := by nlinarith
      linarith
    have hMaps_κ : Set.MapsTo κ (closedCube3 1) (closedCube3 1) :=
      fun u hu i => le_trans (le_of_lt (hMaps_κ_3132 hu i)) (by norm_num)
    have hPos_Eκ : ∀ u ∈ closedCube3 1, 0 < E_box (κ u) v₀ := by
      intro u hu
      have hNormU : ‖u‖ ≤ 2 := by
        have hsq : ∀ i : Fin 3, |u i| ^ 2 ≤ 1 := by
          intro i; have := hu i; have := abs_nonneg (u i); nlinarith
        have hnsq := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
        rw [Fin.sum_univ_three] at hnsq
        have h0' : ‖u.ofLp 0‖ ^ 2 = |u 0| ^ 2 := by simp [Real.norm_eq_abs]
        have h1' : ‖u.ofLp 1‖ ^ 2 = |u 1| ^ 2 := by simp [Real.norm_eq_abs]
        have h2' : ‖u.ofLp 2‖ ^ 2 = |u 2| ^ 2 := by simp [Real.norm_eq_abs]
        have h0s := hsq 0; have h1s := hsq 1; have h2s := hsq 2
        have hn0 := norm_nonneg u
        nlinarith
      have hdist_lt : dist (κ u) q₀ < δ_q := by
        rw [dist_eq_norm]
        change ‖(r₀ • u + q₀) - q₀‖ < δ_q
        rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (le_of_lt hr₀_pos)]
        have hr₀_d : r₀ ≤ δ_q / 4 := min_le_right _ _
        nlinarith
      have hclose := hBall_q (κ u) (hMaps_κ hu) hdist_lt
      rw [Real.dist_eq] at hclose
      linarith [(abs_lt.mp hclose).1]
    have hMaps_Eκ_star : Set.MapsTo (fun u => E_box (κ u)) (closedCube3 1) (K.closedStar v₀) :=
      fun u hu => hStarOfPos (E_box (κ u)) (hSubK ⟨κ u, hMaps_κ hu, rfl⟩) v₀ (hPos_Eκ u hu)

    have hStarChart : ∃ (φ_v : (Fin K.n → ℝ) → R3) (ψ_v : R3 → (Fin K.n → ℝ)),
        ContinuousOn φ_v (K.closedStar v₀) ∧
        (∀ w ∈ K.closedStar v₀, ψ_v (φ_v w) = w) ∧
        (∀ t ∈ K.tets, v₀ ∈ zhTetFinset t →
          IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed K.n t)) := by
      by_cases hBdryV : ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v₀ ∈ f
      · obtain ⟨φ_v, ψ_v, hCont_φ, _, hPA_t, _, _, hLeft_φ, _⟩ :=
          (hMan.2.2.2.2.2.2 v₀).2 hBdryV
        exact ⟨φ_v, ψ_v, hCont_φ, hLeft_φ, hPA_t⟩
      · obtain ⟨φ_v, ψ_v, hCont_φ, _, hPA_t, _, _, hLeft_φ, _⟩ :=
          (hMan.2.2.2.2.2.2 v₀).1 (fun f hf hv => hBdryV ⟨f, hf, hv⟩)
        exact ⟨φ_v, ψ_v, hCont_φ, hLeft_φ, hPA_t⟩
    obtain ⟨φ_v, ψ_v, hCont_φ, hLeft_φ, hPA_star⟩ := hStarChart

    let F : R3 → R3 := fun u => φ_v (E_box (κ u))
    have hContF : ContinuousOn F (closedCube3 1) :=
      hCont_φ.comp (hContE.comp κ.continuous_of_finiteDimensional.continuousOn hMaps_κ) hMaps_Eκ_star
    have hInjF : Set.InjOn F (closedCube3 1) := by
      intro u₁ hu₁ u₂ hu₂ hEqF
      have hEqE : E_box (κ u₁) = E_box (κ u₂) := by
        calc E_box (κ u₁) = ψ_v (F u₁) := (hLeft_φ _ (hMaps_Eκ_star hu₁)).symm
          _ = ψ_v (F u₂) := by rw [hEqF]
          _ = E_box (κ u₂) := hLeft_φ _ (hMaps_Eκ_star hu₂)
      exact hInj_κ (hInjE (hMaps_κ hu₁) (hMaps_κ hu₂) hEqE)
    have hStage2 : ∀ H ∈ cells_E, (∃ u ∈ closedCube3 1, κ u ∈ polyCellSet H) →
        ∃ (Y_H : Set R3) (M_H : R3 →ᵃ[ℝ] R3) (G_H : R3 → R3),
          IsPiecewiseAffineMapOn Y_H G_H ∧
          (∀ u ∈ closedCube3 1, κ u ∈ polyCellSet H → M_H u ∈ Y_H ∧ F u = G_H (M_H u)) := by
      rintro H hH ⟨u_H, hu_H_cube, hκ_uH⟩
      obtain ⟨⟨A_H, hEq_AH⟩, ⟨t_H, ht_H, hImg_tH⟩⟩ := hCellsE H hH
      have hw_uH : E_box (κ u_H) ∈ zhSimplexCarrier K.n (zhTetFinset t_H) :=
        hImg_tH ⟨κ u_H, hκ_uH, rfl⟩
      have hv₀_tH : v₀ ∈ zhTetFinset t_H := by
        by_contra hnot
        have h0 := hw_uH.2.2 v₀ hnot
        linarith [hPos_Eκ u_H hu_H_cube]
      refine ⟨stdTetSet3, (c2aTetCoordProj t_H).toAffineMap.comp (A_H.comp κ),
        φ_v ∘ zhStdTetEmbed K.n t_H, hPA_star t_H ht_H hv₀_tH, ?_⟩
      intro u _ hκ_u
      have hEq_u : A_H (κ u) = E_box (κ u) := (hEq_AH hκ_u).symm
      have hw_u : E_box (κ u) ∈ zhSimplexCarrier K.n (zhTetFinset t_H) :=
        hImg_tH ⟨κ u, hκ_u, rfl⟩
      obtain ⟨hInTet, hRound⟩ := hTetRoundTrip t_H ht_H (E_box (κ u)) hw_u
      refine ⟨?_, ?_⟩
      · change c2aTetCoordProj t_H (A_H (κ u)) ∈ stdTetSet3
        rwa [hEq_u]
      · change φ_v (E_box (κ u)) = φ_v (zhStdTetEmbed K.n t_H (c2aTetCoordProj t_H (A_H (κ u))))
        rw [hEq_u, hRound]

    have hPA_F : IsPiecewiseAffineMapOn (closedCube3 1) F :=
      h_s1 κ F hMaps_κ hContF hStage2
    obtain ⟨ε, hε_pos, hBallF⟩ := h_s2 F hPA_F hInjF
    have hw₀_star : w₀ ∈ K.closedStar v₀ := hStarOfPos w₀ hw₀_K v₀ hv₀_pos
    have hF0_eq : F 0 = φ_v w₀ := by dsimp [F, w₀]; rw [hκ0]
    obtain ⟨δ₁, hδ₁_pos, hBall_φ⟩ :=
      Metric.continuousOn_iff.mp hCont_φ w₀ hw₀_star ε hε_pos
    let δ : ℝ := min δ₁ (w₀ v₀ / 2)
    refine ⟨δ, lt_min hδ₁_pos (half_pos hv₀_pos), ?_⟩
    rintro w ⟨hw_ball, hw_K⟩
    have hw_dist : dist w w₀ < δ := hw_ball
    have hwv₀_close : |w v₀ - w₀ v₀| < w₀ v₀ / 2 := by
      have h1 : dist (w v₀) (w₀ v₀) ≤ dist w w₀ := dist_le_pi_dist w w₀ v₀
      rw [Real.dist_eq] at h1
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le hw_dist (min_le_right _ _))
    have hwv₀_pos : 0 < w v₀ := by linarith [(abs_lt.mp hwv₀_close).1]
    have hw_star : w ∈ K.closedStar v₀ := hStarOfPos w hw_K v₀ hwv₀_pos
    have hφw_ball : φ_v w ∈ Metric.ball (F 0) ε := by
      rw [Metric.mem_ball, hF0_eq]
      exact hBall_φ w hw_star (lt_of_lt_of_le hw_dist (min_le_left _ _))
    rcases hBallF hφw_ball with ⟨u, hu_cube, hFu_eq⟩
    have hw_eq : w = E_box (κ u) := by
      calc w = ψ_v (φ_v w) := (hLeft_φ w hw_star).symm
        _ = ψ_v (F u) := by rw [← hFu_eq]
        _ = E_box (κ u) := hLeft_φ (E_box (κ u)) (hMaps_Eκ_star hu_cube)
    exact ⟨κ u, hMaps_κ_3132 hu_cube, hw_eq.symm⟩

  
  
  
  let O_box : Set (Fin K.n → ℝ) :=
    ⋃ (q₀ : R3) (hq₀ : q₀ ∈ openCube3 (31 / 32)),
      Metric.ball (E_box q₀) (Classical.choose (hPtOpen q₀ hq₀))
  refine ⟨O_box, isOpen_iUnion (fun q₀ => isOpen_iUnion (fun _ => Metric.isOpen_ball)), ?_⟩
  apply Set.Subset.antisymm
  · rintro w ⟨hw_O, hw_K⟩
    rcases Set.mem_iUnion₂.mp hw_O with ⟨q₀, hq₀, hw_ball⟩
    exact (Classical.choose_spec (hPtOpen q₀ hq₀)).2 ⟨hw_ball, hw_K⟩
  · rintro w ⟨q₀, hq₀, rfl⟩
    have hq₀_cube : q₀ ∈ closedCube3 1 :=
      fun i => le_trans (le_of_lt (hq₀ i)) (by norm_num)
    exact ⟨Set.mem_iUnion₂.mpr ⟨q₀, hq₀,
      Metric.mem_ball_self (Classical.choose_spec (hPtOpen q₀ hq₀)).1⟩,
      hSubK ⟨q₀, hq₀_cube, rfl⟩⟩


theorem cut2sh_ubox_covering_lift_and_sign_bounds : ∀ (W₁₁ M₁_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ : ℝ)
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (T_K_m T_K_p S_mid_K : Set (Fin K.n → ℝ))
      (v_r2_K v_r3_K : Fin 4 → Fin K.n)
      (X₀ : Finset (Fin K.n))
      (ψ_K y₂_K : (Fin K.n → ℝ) → AddCircle (1 : ℝ))
      (K_sd : ZHCombMan3)
      (π_sd : (Fin K_sd.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (X₀_sd : Finset (Fin K_sd.n))
      (σ_sd : Fin K_sd.n → ℤ)
      (C_sd_of : Finset (Fin K.n) → Finset (Fin K_sd.n))
      (V_bdry_split : Finset (Fin (K_sd.n + X₀_sd.card)))
      (C_star : Finset (Fin K.n))
      (ε_star : ℤ)
      (α_mid α₂ η_col : ℝ)
      (E_plus : R3 → (Fin (K_sd.n + X₀_sd.card) → ℝ))
      (cells_core : List PolyCell3)
      (E_box : R3 → (Fin K.n → ℝ)),
      IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K →
      Cut2SHSplitAndRetractSpec W₁₁ t₀ X₁ r₃ c₁ K ι_K X₀ ψ_K
        K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split →
      Cut2SHPushedCoreSpec W₁₁ t₀ X₁ r₃ K ι_K X₀
        K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split
        C_star ε_star α_mid α₂ η_col E_plus cells_core →
      ContinuousOn E_box (closedCube3 1) →
      E_box '' closedCube3 1 ⊆ K.carrier →
      (∀ q ∈ closedCube3 1, E_box q ∈ surf2Carrier K.n (fc1SurfTris K X₀) ↔
        max (|q 0|) (|q 1|) = 3 / 4) →
      (∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) ≤ 3 / 4 →
        E_box q = π_sd (fc1s1SplitPi K_sd X₀_sd (E_plus
          (BraidClosure.mkR3 ((4 / 3 : ℝ) * q 0) ((4 / 3 : ℝ) * q 1) (q 2))))) →
      (∀ q ∈ closedCube3 1, 3 / 4 < max (|q 0|) (|q 1|) →
        ∃ z ∈ (fc1s1BuildSplitMan K_sd X₀_sd σ_sd).carrier,
          E_box q = π_sd (fc1s1SplitPi K_sd X₀_sd z) ∧
          fc1s1SplitPi K_sd X₀_sd z ∉ surf2Carrier K_sd.n (fc1SurfTris K_sd X₀_sd) ∧
          ∃ a ∈ X₀_sd,
            0 < z ((if ε_star = 1 then fc1s1EmbNeg K_sd X₀_sd else fc1s1EmbPos K_sd X₀_sd) a)) →
      ∃ u_box : R3 → ℝ,
        ContinuousOn u_box (closedCube3 1) ∧
        (∀ q ∈ closedCube3 1, ψ_K (E_box q) = QuotientAddGroup.mk (u_box q)) ∧
        (∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) = 3 / 4 → u_box q = c₁) ∧
        (∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) < 3 / 4 →
          0 < (ε_star : ℝ) * (u_box q - c₁) ∧ (ε_star : ℝ) * (u_box q - c₁) < 1) ∧
        (∀ q ∈ closedCube3 1, 3 / 4 < max (|q 0|) (|q 1|) →
          -(1 / 8 : ℝ) < (ε_star : ℝ) * (u_box q - c₁) ∧ (ε_star : ℝ) * (u_box q - c₁) < 0) :=
by
  classical
  intro W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
    K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K
    K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split
    C_star ε_star α_mid α₂ η_col E_plus cells_core E_box
    hSlice hSplitRetr hCore hContE hSubK hSurfIff hEqIn hOutWit

  
  rcases hSlice with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hCont_ψK, _, _, _, _, _, _, _, _, _, hψK_iff, _⟩

  let M_split := fc1s1BuildSplitMan K_sd X₀_sd σ_sd
  let π_split := fc1s1SplitPi K_sd X₀_sd
  let emb_neg := fc1s1EmbNeg K_sd X₀_sd
  let emb_pos := fc1s1EmbPos K_sd X₀_sd
  let emb_side := if ε_star = 1 then emb_pos else emb_neg
  let emb_opp := if ε_star = 1 then emb_neg else emb_pos
  let S_all := surf2Carrier K.n (fc1SurfTris K X₀)
  let S_sd_all := surf2Carrier K_sd.n (fc1SurfTris K_sd X₀_sd)

  rcases hSplitRetr with ⟨_, _, _, _, _, hSdTet, _, _, _, hMuSpec, _, _,
    ⟨h_K, hhK_X0, hhK_X0sd, hhK_tet, hhK_sd_tet⟩,
    _, _, _, _, hPiEmb, _, hPiSplitCarr, _, _, _, _, _, _, _, hSplitTet, _, _, _, hSignIso, _⟩

  rcases hCore with ⟨_, _, hε_star, _, _, _, hη_col, _, _,
    hCont_Eplus, _, hSub_Eplus, _, _, _, hColPos, _⟩

  
  let H_lin : (Fin K.n → ℝ) → ℝ := fun w => ∑ i : Fin K.n, w i * h_K i
  let h_sd : Fin K_sd.n → ℝ := fun u => ∑ i : Fin K.n, (π_sd (Pi.single u 1)) i * h_K i

  have hCont_Hlin : Continuous H_lin :=
    continuous_finsetSum Finset.univ (fun i _ => (continuous_apply i).mul continuous_const)

  have hH_pull : ∀ w_sd : Fin K_sd.n → ℝ,
      H_lin (π_sd w_sd) = ∑ u : Fin K_sd.n, w_sd u * h_sd u := by
    intro w_sd
    have hw_eq : w_sd = ∑ u : Fin K_sd.n, w_sd u • Pi.single u (1 : ℝ) := by
      funext v
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    have hπ_eq : π_sd w_sd = ∑ u : Fin K_sd.n, w_sd u • π_sd (Pi.single u (1 : ℝ)) := by
      conv_lhs => rw [hw_eq]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun u _ => map_smul π_sd (w_sd u) _)
    dsimp only [H_lin, h_sd]
    calc ∑ i : Fin K.n, (π_sd w_sd) i * h_K i
        = ∑ i : Fin K.n, (∑ u : Fin K_sd.n, w_sd u * (π_sd (Pi.single u 1)) i) * h_K i := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [hπ_eq, Finset.sum_apply]
            simp only [Pi.smul_apply, smul_eq_mul]
      _ = ∑ i : Fin K.n, ∑ u : Fin K_sd.n, w_sd u * ((π_sd (Pi.single u 1)) i * h_K i) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (fun u _ => mul_assoc _ _ _)
      _ = ∑ u : Fin K_sd.n, ∑ i : Fin K.n, w_sd u * ((π_sd (Pi.single u 1)) i * h_K i) :=
            Finset.sum_comm
      _ = ∑ u : Fin K_sd.n, w_sd u * ∑ i : Fin K.n, (π_sd (Pi.single u 1)) i * h_K i :=
            Finset.sum_congr rfl (fun u _ => (Finset.mul_sum _ _ _).symm)

  have hH_surf : ∀ w ∈ S_all, H_lin w = c₁ ∧ ψ_K w = QuotientAddGroup.mk (H_lin w) := by
    rintro w ⟨f, hf_tris, hw_f⟩
    unfold fc1SurfTris at hf_tris
    rcases List.mem_filter.mp hf_tris with ⟨hf_pow, hf_dec⟩
    rw [Finset.mem_toList, Finset.mem_powersetCard] at hf_pow
    rcases of_decide_eq_true hf_dec with ⟨t, ht_K, hf_sub_t⟩
    rcases Finset.card_pos.mp (by omega : 0 < f.card) with ⟨v₀, hv₀⟩
    have hInt_t : (zhTetFinset t ∩ X₀).Nonempty :=
      ⟨v₀, Finset.mem_inter.mpr ⟨hf_sub_t hv₀, hf_pow.1 hv₀⟩⟩
    have hw_tet : w ∈ zhSimplexCarrier K.n (zhTetFinset t) :=
      ⟨hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hif => hi (hf_sub_t hif))⟩
    have hEq_c1 : H_lin w = c₁ := by
      dsimp only [H_lin]
      have hterm : ∀ i : Fin K.n, w i * h_K i = w i * c₁ := by
        intro i
        by_cases hif : i ∈ f
        · rw [hhK_X0 i (hf_pow.1 hif)]
        · rw [hw_f.2.2 i hif, zero_mul, zero_mul]
      calc ∑ i : Fin K.n, w i * h_K i
          = ∑ i : Fin K.n, w i * c₁ := Finset.sum_congr rfl (fun i _ => hterm i)
        _ = (∑ i : Fin K.n, w i) * c₁ := (Finset.sum_mul _ _ _).symm
        _ = c₁ := by rw [hw_f.2.1, one_mul]
    exact ⟨hEq_c1, (hhK_tet t ht_K hInt_t).2 w hw_tet⟩

  have hH_mu : ∀ w_sd ∈ K_sd.carrier, 0 < fc1sMu K_sd X₀_sd w_sd →
      ψ_K (π_sd w_sd) = QuotientAddGroup.mk (H_lin (π_sd w_sd)) ∧
      |H_lin (π_sd w_sd) - c₁| < 1 / 8 := by
    rintro w_sd ⟨t_sd, ht_sd, hw_sd⟩ hmu_pos
    have hex_x : ∃ x₀ ∈ X₀_sd, 0 < w_sd x₀ := by
      by_contra hno
      push_neg at hno
      have hle : fc1sMu K_sd X₀_sd w_sd ≤ 0 := Finset.sum_nonpos hno
      linarith
    rcases hex_x with ⟨x₀, hx₀, hwx₀⟩
    have hx₀_tet : x₀ ∈ zhTetFinset t_sd := by
      by_contra hnot
      have hz := hw_sd.2.2 x₀ hnot
      linarith
    have hInt_sd : (zhTetFinset t_sd ∩ X₀_sd).Nonempty :=
      ⟨x₀, Finset.mem_inter.mpr ⟨hx₀_tet, hx₀⟩⟩
    obtain ⟨t, ht_K, hSub_tet, hImp_int⟩ := hSdTet t_sd ht_sd
    let w := π_sd w_sd
    have hw_tet : w ∈ zhSimplexCarrier K.n (zhTetFinset t) := hSub_tet ⟨w_sd, hw_sd, rfl⟩
    have hInt_t : (zhTetFinset t ∩ X₀).Nonempty := hImp_int hInt_sd
    refine ⟨(hhK_tet t ht_K hInt_t).2 w hw_tet, ?_⟩
    have hDiff_eq : H_lin w - c₁ = ∑ i : Fin K.n, w i * (h_K i - c₁) := by
      dsimp only [H_lin]
      calc (∑ i : Fin K.n, w i * h_K i) - c₁
          = (∑ i : Fin K.n, w i * h_K i) - (∑ i : Fin K.n, w i) * c₁ := by
              rw [hw_tet.2.1, one_mul]
        _ = (∑ i : Fin K.n, w i * h_K i) - ∑ i : Fin K.n, w i * c₁ := by
              rw [Finset.sum_mul]
        _ = ∑ i : Fin K.n, (w i * h_K i - w i * c₁) := (Finset.sum_sub_distrib _ _).symm
        _ = ∑ i : Fin K.n, w i * (h_K i - c₁) :=
              Finset.sum_congr rfl (fun i _ => (mul_sub _ _ _).symm)
    have hex_i : ∃ i₀ ∈ (Finset.univ : Finset (Fin K.n)), 0 < w i₀ := by
      by_contra hno
      push_neg at hno
      have hle : (∑ i : Fin K.n, w i) ≤ 0 := Finset.sum_nonpos hno
      linarith [hw_tet.2.1]
    rcases hex_i with ⟨i₀, hi₀_univ, hwi₀⟩
    have hi₀_tet : i₀ ∈ zhTetFinset t := by
      by_contra hnot
      linarith [hw_tet.2.2 i₀ hnot]
    have hle_each : ∀ i ∈ (Finset.univ : Finset (Fin K.n)),
        |w i * (h_K i - c₁)| ≤ w i * (1 / 8 : ℝ) := by
      intro i _
      rw [abs_mul, abs_of_nonneg (hw_tet.1 i)]
      by_cases hit : i ∈ zhTetFinset t
      · exact mul_le_mul_of_nonneg_left
          (le_of_lt ((hhK_tet t ht_K hInt_t).1 i hit).1) (hw_tet.1 i)
      · rw [hw_tet.2.2 i hit, zero_mul, zero_mul]
    have hlt_i₀ : |w i₀ * (h_K i₀ - c₁)| < w i₀ * (1 / 8 : ℝ) := by
      rw [abs_mul, abs_of_nonneg (hw_tet.1 i₀)]
      exact mul_lt_mul_of_pos_left ((hhK_tet t ht_K hInt_t).1 i₀ hi₀_tet).1 hwi₀
    calc |H_lin w - c₁|
        = |∑ i : Fin K.n, w i * (h_K i - c₁)| := by rw [hDiff_eq]
      _ ≤ ∑ i : Fin K.n, |w i * (h_K i - c₁)| := Finset.abs_sum_le_sum_abs _ _
      _ < ∑ i : Fin K.n, w i * (1 / 8 : ℝ) :=
          Finset.sum_lt_sum hle_each ⟨i₀, hi₀_univ, hlt_i₀⟩
      _ = (∑ i : Fin K.n, w i) * (1 / 8 : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = 1 / 8 := by rw [hw_tet.2.1, one_mul]

  have hH_split : ∀ z ∈ M_split.carrier, π_split z ∉ S_sd_all → ∀ a ∈ X₀_sd,
      (0 < z (emb_neg a) →
        ψ_K (π_sd (π_split z)) = QuotientAddGroup.mk (H_lin (π_sd (π_split z))) ∧
        -(1 / 8 : ℝ) < H_lin (π_sd (π_split z)) - c₁ ∧
        H_lin (π_sd (π_split z)) - c₁ < 0) ∧
      (0 < z (emb_pos a) →
        ψ_K (π_sd (π_split z)) = QuotientAddGroup.mk (H_lin (π_sd (π_split z))) ∧
        0 < H_lin (π_sd (π_split z)) - c₁ ∧
        H_lin (π_sd (π_split z)) - c₁ < 1 / 8) := by
    intro z hz hnot_S a ha
    rcases hz with ⟨t', ht', hz_t'⟩
    obtain ⟨t_sd, ht_sd, hImg_eq, _⟩ := hSplitTet t' ht'
    let w_sd := π_split z
    have hw_sd : w_sd ∈ zhSimplexCarrier K_sd.n (zhTetFinset t_sd) := by
      rw [← hImg_eq]
      exact ⟨z, hz_t', rfl⟩
    have hw_sd_carr : w_sd ∈ K_sd.carrier := ⟨t_sd, ht_sd, hw_sd⟩
    have hPi_nonneg : ∀ u : Fin (K_sd.n + X₀_sd.card),
        0 ≤ (π_split (Pi.single u (1 : ℝ))) a := by
      intro u
      change 0 ≤ (∑ v : Fin (K_sd.n + X₀_sd.card),
        (Pi.single u (1 : ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ) v •
          (Pi.single (fc1s1ProjVert K_sd X₀_sd v) (1 : ℝ) : Fin K_sd.n → ℝ)) a
      rw [Finset.sum_apply]
      refine Finset.sum_nonneg (fun v _ => ?_)
      simp only [Pi.smul_apply, smul_eq_mul]
      refine mul_nonneg ?_ ?_
      · by_cases hv : v = u <;> simp [hv]
      · by_cases ha' : a = fc1s1ProjVert K_sd X₀_sd v <;> simp [ha']
    have hw_sd_apply : w_sd a =
        ∑ u : Fin (K_sd.n + X₀_sd.card), z u * (π_split (Pi.single u (1 : ℝ))) a := by
      let z' : Fin (K_sd.n + X₀_sd.card) → ℝ := z
      have hz_eq : z' = ∑ u : Fin (K_sd.n + X₀_sd.card), z' u • Pi.single u (1 : ℝ) := by
        funext v
        simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
      have hπz : π_split z' =
          ∑ u : Fin (K_sd.n + X₀_sd.card), z' u • π_split (Pi.single u (1 : ℝ)) := by
        dsimp only [π_split]
        conv_lhs => rw [hz_eq]
        rw [map_sum]
        exact Finset.sum_congr rfl (fun u _ => map_smul (fc1s1SplitPi K_sd X₀_sd) (z' u) _)
      change (π_split z') a = _
      rw [hπz, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      rfl
    have hCoord_le : ∀ u₀ : Fin (K_sd.n + X₀_sd.card),
        π_split (Pi.single u₀ (1 : ℝ)) = Pi.single a (1 : ℝ) → z u₀ ≤ w_sd a := by
      intro u₀ hu₀
      rw [hw_sd_apply]
      have hterm0 : z u₀ = z u₀ * (π_split (Pi.single u₀ (1 : ℝ))) a := by
        rw [hu₀, Pi.single_eq_same, mul_one]
      rw [hterm0]
      exact Finset.single_le_sum
        (fun u _ => mul_nonneg (hz_t'.1 u) (hPi_nonneg u)) (Finset.mem_univ u₀)
    have hex_b0 : ∃ b₀ ∈ zhTetFinset t_sd \ X₀_sd, 0 < w_sd b₀ := by
      have hMu_le : fc1sMu K_sd X₀_sd w_sd ≤ 1 := (hMuSpec w_sd hw_sd_carr).1
      have hMu_ne : fc1sMu K_sd X₀_sd w_sd ≠ 1 :=
        fun h1 => hnot_S ((hMuSpec w_sd hw_sd_carr).2.1.mp h1)
      have hMu_lt : fc1sMu K_sd X₀_sd w_sd < 1 := lt_of_le_of_ne hMu_le hMu_ne
      by_contra hno
      push_neg at hno
      have hSum_eq : (∑ u : Fin K_sd.n, w_sd u) = ∑ x ∈ X₀_sd, w_sd x := by
        symm
        refine Finset.sum_subset (Finset.subset_univ X₀_sd) (fun u _ hu_not => ?_)
        by_cases hut : u ∈ zhTetFinset t_sd
        · exact le_antisymm (hno u (Finset.mem_sdiff.mpr ⟨hut, hu_not⟩)) (hw_sd.1 u)
        · exact hw_sd.2.2 u hut
      change (∑ x ∈ X₀_sd, w_sd x) < 1 at hMu_lt
      linarith [hw_sd.2.1, hSum_eq]
    rcases hex_b0 with ⟨b₀, hb₀_sdiff, hwb₀⟩
    have hDiff_sd : H_lin (π_sd w_sd) - c₁ = ∑ u : Fin K_sd.n, w_sd u * (h_sd u - c₁) := by
      rw [hH_pull w_sd]
      calc (∑ u : Fin K_sd.n, w_sd u * h_sd u) - c₁
          = (∑ u : Fin K_sd.n, w_sd u * h_sd u) - (∑ u : Fin K_sd.n, w_sd u) * c₁ := by
              rw [hw_sd.2.1, one_mul]
        _ = (∑ u : Fin K_sd.n, w_sd u * h_sd u) - ∑ u : Fin K_sd.n, w_sd u * c₁ := by
              rw [Finset.sum_mul]
        _ = ∑ u : Fin K_sd.n, (w_sd u * h_sd u - w_sd u * c₁) :=
              (Finset.sum_sub_distrib _ _).symm
        _ = ∑ u : Fin K_sd.n, w_sd u * (h_sd u - c₁) :=
              Finset.sum_congr rfl (fun u _ => (mul_sub _ _ _).symm)
    constructor
    · intro hpos_neg
      have hwa_pos : 0 < w_sd a := lt_of_lt_of_le hpos_neg (hCoord_le (emb_neg a) (hPiEmb a ha).1)
      have ha_tet : a ∈ zhTetFinset t_sd := by
        by_contra hnot
        linarith [hw_sd.2.2 a hnot]
      have hInt_sd : (zhTetFinset t_sd ∩ X₀_sd).Nonempty :=
        ⟨a, Finset.mem_inter.mpr ⟨ha_tet, ha⟩⟩
      have hmu_pos : 0 < fc1sMu K_sd X₀_sd w_sd :=
        lt_of_lt_of_le hwa_pos (Finset.single_le_sum (fun x _ => hw_sd.1 x) ha)
      obtain ⟨hψ_eq, habs_lt⟩ := hH_mu w_sd hw_sd_carr hmu_pos
      have hσ_neg : ∀ u ∈ zhTetFinset t_sd \ X₀_sd, σ_sd u = -1 :=
        (hSignIso z ⟨t', ht', hz_t'⟩ hnot_S a ha).1 hpos_neg t_sd ht_sd hw_sd
      have hlt_sd : ∀ u ∈ zhTetFinset t_sd \ X₀_sd, h_sd u < c₁ := by
        rcases hhK_sd_tet t_sd ht_sd hInt_sd with hLeft | hRight
        · exact fun u hu => (hLeft u hu).2
        · exfalso
          have h1 := hσ_neg b₀ hb₀_sdiff
          have h2 := (hRight b₀ hb₀_sdiff).1
          omega
      have hle_zero : ∀ u ∈ (Finset.univ : Finset (Fin K_sd.n)),
          w_sd u * (h_sd u - c₁) ≤ (0 : ℝ) := by
        intro u _
        by_cases hut : u ∈ zhTetFinset t_sd
        · by_cases hux : u ∈ X₀_sd
          · have h_eq : h_sd u = c₁ := hhK_X0sd u hux
            rw [h_eq, sub_self, mul_zero]
          · exact mul_nonpos_of_nonneg_of_nonpos (hw_sd.1 u)
              (sub_nonpos.mpr (le_of_lt (hlt_sd u (Finset.mem_sdiff.mpr ⟨hut, hux⟩))))
        · rw [hw_sd.2.2 u hut, zero_mul]
      have hlt_b0 : w_sd b₀ * (h_sd b₀ - c₁) < (0 : ℝ) :=
        mul_neg_of_pos_of_neg hwb₀ (sub_neg.mpr (hlt_sd b₀ hb₀_sdiff))
      have hSum_neg : H_lin (π_sd w_sd) - c₁ < 0 := by
        rw [hDiff_sd]
        calc ∑ u : Fin K_sd.n, w_sd u * (h_sd u - c₁)
            < ∑ _u : Fin K_sd.n, (0 : ℝ) :=
              Finset.sum_lt_sum hle_zero ⟨b₀, Finset.mem_univ b₀, hlt_b0⟩
          _ = 0 := Finset.sum_const_zero
      exact ⟨hψ_eq, (abs_lt.mp habs_lt).1, hSum_neg⟩
    · intro hpos_pos
      have hwa_pos : 0 < w_sd a := lt_of_lt_of_le hpos_pos (hCoord_le (emb_pos a) (hPiEmb a ha).2)
      have ha_tet : a ∈ zhTetFinset t_sd := by
        by_contra hnot
        linarith [hw_sd.2.2 a hnot]
      have hInt_sd : (zhTetFinset t_sd ∩ X₀_sd).Nonempty :=
        ⟨a, Finset.mem_inter.mpr ⟨ha_tet, ha⟩⟩
      have hmu_pos : 0 < fc1sMu K_sd X₀_sd w_sd :=
        lt_of_lt_of_le hwa_pos (Finset.single_le_sum (fun x _ => hw_sd.1 x) ha)
      obtain ⟨hψ_eq, habs_lt⟩ := hH_mu w_sd hw_sd_carr hmu_pos
      have hσ_pos : ∀ u ∈ zhTetFinset t_sd \ X₀_sd, σ_sd u = 1 :=
        (hSignIso z ⟨t', ht', hz_t'⟩ hnot_S a ha).2 hpos_pos t_sd ht_sd hw_sd
      have hgt_sd : ∀ u ∈ zhTetFinset t_sd \ X₀_sd, c₁ < h_sd u := by
        rcases hhK_sd_tet t_sd ht_sd hInt_sd with hLeft | hRight
        · exfalso
          have h1 := hσ_pos b₀ hb₀_sdiff
          have h2 := (hLeft b₀ hb₀_sdiff).1
          omega
        · exact fun u hu => (hRight u hu).2
      have hge_zero : ∀ u ∈ (Finset.univ : Finset (Fin K_sd.n)),
          (0 : ℝ) ≤ w_sd u * (h_sd u - c₁) := by
        intro u _
        by_cases hut : u ∈ zhTetFinset t_sd
        · by_cases hux : u ∈ X₀_sd
          · have h_eq : h_sd u = c₁ := hhK_X0sd u hux
            rw [h_eq, sub_self, mul_zero]
          · exact mul_nonneg (hw_sd.1 u)
              (sub_nonneg.mpr (le_of_lt (hgt_sd u (Finset.mem_sdiff.mpr ⟨hut, hux⟩))))
        · rw [hw_sd.2.2 u hut, zero_mul]
      have hgt_b0 : (0 : ℝ) < w_sd b₀ * (h_sd b₀ - c₁) :=
        mul_pos hwb₀ (sub_pos.mpr (hgt_sd b₀ hb₀_sdiff))
      have hSum_pos : 0 < H_lin (π_sd w_sd) - c₁ := by
        rw [hDiff_sd]
        calc (0 : ℝ)
            = ∑ _u : Fin K_sd.n, (0 : ℝ) := Finset.sum_const_zero.symm
          _ < ∑ u : Fin K_sd.n, w_sd u * (h_sd u - c₁) :=
              Finset.sum_lt_sum hge_zero ⟨b₀, Finset.mem_univ b₀, hgt_b0⟩
      exact ⟨hψ_eq, hSum_pos, (abs_lt.mp habs_lt).2⟩

  
  let boxSet (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ) : Set R3 :=
    {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧ a₁ ≤ x 1 ∧ x 1 ≤ b₁ ∧ a₂ ≤ x 2 ∧ x 2 ≤ b₂}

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

  have hBoxConv : ∀ a₀ b₀ a₁ b₁ a₂ b₂ : ℝ, Convex ℝ (boxSet a₀ b₀ a₁ b₁ a₂ b₂) := by
    intro a₀ b₀ a₁ b₁ a₂ b₂ x hx y hy α β hα hβ hαβ
    rcases hx with ⟨hx0a, hx0b, hx1a, hx1b, hx2a, hx2b⟩
    rcases hy with ⟨hy0a, hy0b, hy1a, hy1b, hy2a, hy2b⟩
    dsimp only [boxSet, Set.mem_ofPred_eq]
    exact ⟨hConvLo hα hβ hαβ hx0a hy0a, hConvHi hα hβ hαβ hx0b hy0b,
      hConvLo hα hβ hαβ hx1a hy1a, hConvHi hα hβ hαβ hx1b hy1b,
      hConvLo hα hβ hαβ hx2a hy2a, hConvHi hα hβ hαβ hx2b hy2b⟩

  have hConv_cube : Convex ℝ (closedCube3 1) := by
    have hEq : closedCube3 1 = boxSet (-1) 1 (-1) 1 (-1) 1 := by
      ext x
      constructor
      · intro hx
        exact ⟨(abs_le.mp (hx 0)).1, (abs_le.mp (hx 0)).2,
          (abs_le.mp (hx 1)).1, (abs_le.mp (hx 1)).2,
          (abs_le.mp (hx 2)).1, (abs_le.mp (hx 2)).2⟩
      · rintro ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩ i
        fin_cases i
        · exact abs_le.mpr ⟨h0a, h0b⟩
        · exact abs_le.mpr ⟨h1a, h1b⟩
        · exact abs_le.mpr ⟨h2a, h2b⟩
    rw [hEq]
    exact hBoxConv (-1) 1 (-1) 1 (-1) 1

  let q_base : R3 := BraidClosure.mkR3 (3 / 4) 0 0
  have hq_base : q_base ∈ closedCube3 1 := by
    intro i
    fin_cases i <;> simp [q_base, BraidClosure.mkR3] <;> norm_num
  have hm_base : max (|q_base 0|) (|q_base 1|) = 3 / 4 := by
    simp [q_base, BraidClosure.mkR3]
    norm_num
  have hSurf_base : E_box q_base ∈ S_all := (hSurfIff q_base hq_base).mpr hm_base

  let F : R3 → AddCircle (1 : ℝ) := fun q => ψ_K (E_box q)
  have hContF : ContinuousOn F (closedCube3 1) :=
    hCont_ψK.comp hContE (fun q hq => hSubK ⟨q, hq, rfl⟩)
  have hF_base : F q_base = QuotientAddGroup.mk c₁ :=
    (hψK_iff (E_box q_base) (hSubK ⟨q_base, hq_base, rfl⟩)).mpr hSurf_base

  have hp_cov : IsCoveringMap (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) :=
    AddCircle.isCoveringMap_coe (1 : ℝ)

  let scale_q : ↑unitInterval × ↥(closedCube3 1) → ↥(closedCube3 1) :=
    fun tx => ⟨(1 - (tx.1 : ℝ)) • q_base + (tx.1 : ℝ) • tx.2.1,
      hConv_cube hq_base tx.2.2 (unitInterval.one_sub_nonneg tx.1)
        (unitInterval.nonneg tx.1) (sub_add_cancel 1 (tx.1 : ℝ))⟩

  have hCont_sc : Continuous scale_q := by
    refine Continuous.subtype_mk ?_ _
    exact (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      continuous_const).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd)))

  let F_hom : C(↑unitInterval × ↥(closedCube3 1), AddCircle (1 : ℝ)) :=
    ⟨fun tx => F (scale_q tx).1,
      (continuousOn_iff_continuous_domRestrict.mp hContF).comp hCont_sc⟩
  let f₀ : C(↥(closedCube3 1), ℝ) := ContinuousMap.const _ c₁

  have hF0 : ∀ x : ↥(closedCube3 1), F_hom (0, x) = QuotientAddGroup.mk (f₀ x) := by
    intro x
    change F ((1 - (0 : ℝ)) • q_base + (0 : ℝ) • x.1) = QuotientAddGroup.mk c₁
    simp only [sub_zero, one_smul, zero_smul, add_zero]
    exact hF_base

  let F_til := hp_cov.liftHomotopy F_hom f₀ hF0
  let u_box : R3 → ℝ := fun q => if hq : q ∈ closedCube3 1 then F_til (1, ⟨q, hq⟩) else c₁

  have hCont_u : ContinuousOn u_box (closedCube3 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : (closedCube3 1).domRestrict u_box = fun x : ↥(closedCube3 1) => F_til (1, x) := by
      funext ⟨q, hq⟩
      exact dif_pos hq
    rw [hEqDom]
    exact F_til.continuous.comp (continuous_const.prodMk continuous_id)

  have hLift_u : ∀ q ∈ closedCube3 1, ψ_K (E_box q) = QuotientAddGroup.mk (u_box q) := by
    intro q hq
    have h1 := congrFun (hp_cov.liftHomotopy_lifts F_hom f₀ hF0) (1, ⟨q, hq⟩)
    dsimp only [Function.comp_apply, u_box] at h1 ⊢
    rw [dif_pos hq]
    symm
    refine h1.trans ?_
    change F ((1 - (1 : ℝ)) • q_base + (1 : ℝ) • q) = F q
    simp only [sub_self, zero_smul, one_smul, zero_add]

  have hu_base : u_box q_base = c₁ := by
    let α₁ : ↑unitInterval → ℝ := fun t => F_til (t, ⟨q_base, hq_base⟩)
    let α₂ : ↑unitInterval → ℝ := fun _ => c₁
    have hCont_α1 : Continuous α₁ :=
      F_til.continuous.comp (continuous_id.prodMk continuous_const)
    have hComp_α : (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ α₁ =
        (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ α₂ := by
      funext t
      have ht := congrFun (hp_cov.liftHomotopy_lifts F_hom f₀ hF0) (t, ⟨q_base, hq_base⟩)
      dsimp only [Function.comp_apply, α₁, α₂] at ht ⊢
      refine ht.trans ?_
      change F ((1 - (t : ℝ)) • q_base + (t : ℝ) • q_base) = QuotientAddGroup.mk c₁
      rw [← add_smul, sub_add_cancel, one_smul]
      exact hF_base
    have hAt0 : α₁ 0 = α₂ 0 := hp_cov.liftHomotopy_zero F_hom f₀ hF0 ⟨q_base, hq_base⟩
    have hEq_α := congrFun (hp_cov.eq_of_comp_eq hCont_α1 continuous_const hComp_α 0 hAt0) 1
    dsimp only [u_box]
    rw [dif_pos hq_base]
    exact hEq_α

  
  let S_outer : Set R3 := {q ∈ closedCube3 1 | 3 / 4 ≤ max (|q 0|) (|q 1|)}
  have hPre_outer : IsPreconnected S_outer := by
    let O_E := boxSet (3 / 4) 1 (-1) 1 (-1) 1
    let O_N := boxSet (-1) 1 (3 / 4) 1 (-1) 1
    let O_W := boxSet (-1) (-(3 / 4)) (-1) 1 (-1) 1
    let O_S := boxSet (-1) 1 (-1) (-(3 / 4)) (-1) 1
    have hPE : IsPreconnected O_E := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hPN : IsPreconnected O_N := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hPW : IsPreconnected O_W := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hPS : IsPreconnected O_S := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hEN : IsPreconnected (O_E ∪ O_N) := by
      refine hPE.union (BraidClosure.mkR3 1 1 0) ?_ ?_ hPN
      · simp [O_E, boxSet, BraidClosure.mkR3]; norm_num
      · simp [O_N, boxSet, BraidClosure.mkR3]; norm_num
    have hENW : IsPreconnected ((O_E ∪ O_N) ∪ O_W) := by
      refine hEN.union (BraidClosure.mkR3 (-1) 1 0) ?_ ?_ hPW
      · right; simp [O_N, boxSet, BraidClosure.mkR3]; norm_num
      · simp [O_W, boxSet, BraidClosure.mkR3]; norm_num
    have hENWS : IsPreconnected (((O_E ∪ O_N) ∪ O_W) ∪ O_S) := by
      refine hENW.union (BraidClosure.mkR3 (-1) (-1) 0) ?_ ?_ hPS
      · right; simp [O_W, boxSet, BraidClosure.mkR3]; norm_num
      · simp [O_S, boxSet, BraidClosure.mkR3]; norm_num
    have hEq_outer : S_outer = (((O_E ∪ O_N) ∪ O_W) ∪ O_S) := by
      ext q
      simp only [S_outer, O_E, O_N, O_W, O_S, boxSet, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨hq_cube, hm_lo⟩
        rcases abs_le.mp (hq_cube 0) with ⟨hq0a, hq0b⟩
        rcases abs_le.mp (hq_cube 1) with ⟨hq1a, hq1b⟩
        rcases abs_le.mp (hq_cube 2) with ⟨hq2a, hq2b⟩
        rcases le_max_iff.mp hm_lo with h0_big | h1_big
        · rcases le_abs.mp h0_big with h0_pos | h0_neg
          · left; left; left; exact ⟨h0_pos, hq0b, hq1a, hq1b, hq2a, hq2b⟩
          · left; right; exact ⟨hq0a, by linarith, hq1a, hq1b, hq2a, hq2b⟩
        · rcases le_abs.mp h1_big with h1_pos | h1_neg
          · left; left; right; exact ⟨hq0a, hq0b, h1_pos, hq1b, hq2a, hq2b⟩
          · right; exact ⟨hq0a, hq0b, hq1a, by linarith, hq2a, hq2b⟩
      · intro hmem
        have hBounds : |q 0| ≤ 1 ∧ |q 1| ≤ 1 ∧ |q 2| ≤ 1 ∧ 3 / 4 ≤ max (|q 0|) (|q 1|) := by
          rcases hmem with ((hE | hN) | hW) | hS
          · rcases hE with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            exact ⟨abs_le.mpr ⟨by linarith, h0b⟩, abs_le.mpr ⟨h1a, h1b⟩, abs_le.mpr ⟨h2a, h2b⟩,
              le_trans (by linarith [le_abs_self (q 0)]) (le_max_left _ _)⟩
          · rcases hN with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            exact ⟨abs_le.mpr ⟨h0a, h0b⟩, abs_le.mpr ⟨by linarith, h1b⟩, abs_le.mpr ⟨h2a, h2b⟩,
              le_trans (by linarith [le_abs_self (q 1)]) (le_max_right _ _)⟩
          · rcases hW with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            exact ⟨abs_le.mpr ⟨h0a, by linarith⟩, abs_le.mpr ⟨h1a, h1b⟩, abs_le.mpr ⟨h2a, h2b⟩,
              le_trans (by linarith [neg_le_abs (q 0)]) (le_max_left _ _)⟩
          · rcases hS with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            exact ⟨abs_le.mpr ⟨h0a, h0b⟩, abs_le.mpr ⟨h1a, by linarith⟩, abs_le.mpr ⟨h2a, h2b⟩,
              le_trans (by linarith [neg_le_abs (q 1)]) (le_max_right _ _)⟩
        refine ⟨?_, hBounds.2.2.2⟩
        intro i
        fin_cases i
        · exact hBounds.1
        · exact hBounds.2.1
        · exact hBounds.2.2.1
    rw [hEq_outer]
    exact hENWS

  have hu_outer : ∀ q ∈ S_outer, u_box q = H_lin (E_box q) := by
    have : PreconnectedSpace ↥S_outer := isPreconnected_iff_preconnectedSpace.mp hPre_outer
    let g₁ : ↥S_outer → ℝ := fun x => u_box x.1
    let g₂ : ↥S_outer → ℝ := fun x => H_lin (E_box x.1)
    have hCont_g1 : Continuous g₁ :=
      hCont_u.comp_continuous continuous_subtype_val (fun x => x.2.1)
    have hCont_g2 : Continuous g₂ :=
      hCont_Hlin.comp (hContE.comp_continuous continuous_subtype_val (fun x => x.2.1))
    have hComp_g : (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ g₁ =
        (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ g₂ := by
      funext ⟨q, hq_cube, hm_lo⟩
      dsimp only [Function.comp_apply, g₁, g₂]
      rw [← hLift_u q hq_cube]
      rcases lt_or_eq_of_le hm_lo with hm_gt | hm_eq
      · obtain ⟨z, hz, hEq_z, hnotS_z, a, ha, hpos_z⟩ := hOutWit q hq_cube hm_gt
        rw [hEq_z]
        rcases hε_star with hε | hε
        · have hne1 : ε_star ≠ 1 := by omega
          simp only [hne1, ↓reduceIte] at hpos_z
          exact ((hH_split z hz hnotS_z a ha).2 hpos_z).1
        · simp only [hε, ↓reduceIte] at hpos_z
          exact ((hH_split z hz hnotS_z a ha).1 hpos_z).1
      · exact (hH_surf (E_box q) ((hSurfIff q hq_cube).mpr hm_eq.symm)).2
    have hq_base_out : q_base ∈ S_outer := ⟨hq_base, le_of_eq hm_base.symm⟩
    have hAt_base : g₁ ⟨q_base, hq_base_out⟩ = g₂ ⟨q_base, hq_base_out⟩ := by
      dsimp only [g₁, g₂]
      rw [hu_base, (hH_surf (E_box q_base) hSurf_base).1]
    have hEq_g := hp_cov.eq_of_comp_eq hCont_g1 hCont_g2 hComp_g ⟨q_base, hq_base_out⟩ hAt_base
    intro q hq
    exact congrFun hEq_g ⟨q, hq⟩

  have hConj3 : ∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) = 3 / 4 → u_box q = c₁ := by
    intro q hq hm
    rw [hu_outer q ⟨hq, le_of_eq hm.symm⟩]
    exact (hH_surf (E_box q) ((hSurfIff q hq).mpr hm)).1

  have hConj5 : ∀ q ∈ closedCube3 1, 3 / 4 < max (|q 0|) (|q 1|) →
      -(1 / 8 : ℝ) < (ε_star : ℝ) * (u_box q - c₁) ∧
      (ε_star : ℝ) * (u_box q - c₁) < 0 := by
    intro q hq hm
    rw [hu_outer q ⟨hq, le_of_lt hm⟩]
    obtain ⟨z, hz, hEq_z, hnotS_z, a, ha, hpos_z⟩ := hOutWit q hq hm
    rw [hEq_z]
    rcases hε_star with hε | hε
    · have hne1 : ε_star ≠ 1 := by omega
      simp only [hne1, ↓reduceIte] at hpos_z
      obtain ⟨_, hlo, hhi⟩ := (hH_split z hz hnotS_z a ha).2 hpos_z
      rw [hε]
      norm_num
      exact ⟨by linarith, by linarith⟩
    · simp only [hε, ↓reduceIte] at hpos_z
      obtain ⟨_, hlo, hhi⟩ := (hH_split z hz hnotS_z a ha).1 hpos_z
      rw [hε]
      norm_num
      exact ⟨by linarith, by linarith⟩

  
  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let γ_in : ℝ → R3 := fun s => s • e₀
  let x_in : ℝ → R3 := fun s => ((4 / 3 : ℝ) * s) • e₀

  have he₀_smul : ∀ r : ℝ, r • e₀ = BraidClosure.mkR3 r 0 0 := by
    intro r
    ext i
    fin_cases i <;> simp [e₀, BraidClosure.mkR3]

  have hγ_base : γ_in (3 / 4) = q_base := he₀_smul (3 / 4)

  have hCont_γin : Continuous γ_in := continuous_id.smul continuous_const
  have hCont_xin : Continuous x_in := (continuous_const.mul continuous_id).smul continuous_const

  have hγ_cube : ∀ s ∈ Set.Icc (0 : ℝ) (3 / 4), γ_in s ∈ closedCube3 1 := by
    rintro s ⟨hs0, hs1⟩ i
    dsimp only [γ_in]
    rw [he₀_smul s]
    fin_cases i <;> simp [BraidClosure.mkR3]
    rw [abs_of_nonneg hs0]; linarith

  have hγ_max : ∀ s ∈ Set.Icc (0 : ℝ) (3 / 4), max (|(γ_in s) 0|) (|(γ_in s) 1|) = s := by
    rintro s ⟨hs0, _⟩
    dsimp only [γ_in]
    rw [he₀_smul s]
    simp [BraidClosure.mkR3, abs_of_nonneg hs0, hs0]

  have hx_cube : ∀ s ∈ Set.Icc (0 : ℝ) (3 / 4), x_in s ∈ closedCube3 1 := by
    rintro s ⟨hs0, hs1⟩ i
    dsimp only [x_in]
    rw [he₀_smul ((4 / 3 : ℝ) * s)]
    fin_cases i <;> simp [BraidClosure.mkR3]
    rw [abs_of_nonneg hs0]; linarith

  have hEqIn_γ : ∀ s ∈ Set.Icc (0 : ℝ) (3 / 4),
      E_box (γ_in s) = π_sd (π_split (E_plus (x_in s))) := by
    intro s hs
    have hm_le : max (|(γ_in s) 0|) (|(γ_in s) 1|) ≤ 3 / 4 := by
      rw [hγ_max s hs]; exact hs.2
    rw [hEqIn (γ_in s) (hγ_cube s hs) hm_le]
    congr 3
    dsimp only [γ_in, x_in]
    rw [he₀_smul s, he₀_smul ((4 / 3 : ℝ) * s)]
    ext i
    fin_cases i <;> simp [BraidClosure.mkR3]

  let μ_fn : ℝ → ℝ := fun s => fc1sMu K_sd X₀_sd (π_split (E_plus (x_in s)))

  have hCont_μ : ContinuousOn μ_fn (Set.Icc (0 : ℝ) (3 / 4)) := by
    have hCont_muMap : Continuous (fc1sMu K_sd X₀_sd) :=
      continuous_finsetSum X₀_sd (fun x _ => continuous_apply x)
    have hCont_πs : Continuous π_split :=
      LinearMap.continuous_of_finiteDimensional π_split
    exact (hCont_muMap.comp hCont_πs).comp_continuousOn
      (hCont_Eplus.comp hCont_xin.continuousOn hx_cube)

  have hws_carr : ∀ s ∈ Set.Icc (0 : ℝ) (3 / 4),
      π_split (E_plus (x_in s)) ∈ K_sd.carrier := by
    intro s hs
    rw [← hPiSplitCarr]
    exact ⟨E_plus (x_in s), hSub_Eplus ⟨x_in s, hx_cube s hs, rfl⟩, rfl⟩

  have hμ_34 : μ_fn (3 / 4) = 1 := by
    have hs34 : (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) (3 / 4) := ⟨by norm_num, le_rfl⟩
    have hw_carr := hws_carr (3 / 4) hs34
    have hπ_surf : π_sd (π_split (E_plus (x_in (3 / 4)))) ∈ S_all := by
      rw [← hEqIn_γ (3 / 4) hs34, hγ_base]
      exact hSurf_base
    exact (hMuSpec _ hw_carr).2.1.mpr ((hMuSpec _ hw_carr).2.2.mpr hπ_surf)

  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ :=
    Metric.continuousWithinAt_iff.mp
      (hCont_μ (3 / 4) ⟨by norm_num, le_rfl⟩) (2 * η_col) (by linarith [hη_col.1])

  let δ_n : ℝ := min (3 / 8) (δ₀ / 2)
  have hδ_n_pos : 0 < δ_n := lt_min (by norm_num) (by linarith)
  have hδ_n_le38 : δ_n ≤ 3 / 8 := min_le_left _ _
  have hδ_n_ltδ₀ : δ_n < δ₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)

  let s_near : ℝ := 3 / 4 - δ_n
  have hs_near_lo : 3 / 8 ≤ s_near := by dsimp only [s_near]; linarith
  have hs_near_lt : s_near < 3 / 4 := by dsimp only [s_near]; linarith

  let J_near : Set ℝ := Set.Icc s_near (3 / 4)
  have hJ_sub : J_near ⊆ Set.Icc (0 : ℝ) (3 / 4) :=
    fun s hs => ⟨by linarith [hs.1], hs.2⟩

  have hμ_on_J : ∀ s ∈ J_near, 1 - 2 * η_col < μ_fn s := by
    intro s hs
    have hdist_s : dist s (3 / 4) < δ₀ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]
      have hs_lo : 3 / 4 - δ_n ≤ s := hs.1
      linarith
    have hd := hδ₀_ball (hJ_sub hs) hdist_s
    rw [hμ_34, Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1]

  have hu_near : u_box (γ_in s_near) = H_lin (E_box (γ_in s_near)) := by
    have : PreconnectedSpace ↥J_near := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    let β₁ : ↥J_near → ℝ := fun s => u_box (γ_in s.1)
    let β₂ : ↥J_near → ℝ := fun s => H_lin (E_box (γ_in s.1))
    have hCont_β1 : Continuous β₁ :=
      hCont_u.comp_continuous (hCont_γin.comp continuous_subtype_val)
        (fun s => hγ_cube s.1 (hJ_sub s.2))
    have hCont_β2 : Continuous β₂ :=
      hCont_Hlin.comp (hContE.comp_continuous (hCont_γin.comp continuous_subtype_val)
        (fun s => hγ_cube s.1 (hJ_sub s.2)))
    have hComp_β : (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ β₁ =
        (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ β₂ := by
      funext ⟨s, hsJ⟩
      dsimp only [Function.comp_apply, β₁, β₂]
      have hsIcc := hJ_sub hsJ
      rw [← hLift_u (γ_in s) (hγ_cube s hsIcc), hEqIn_γ s hsIcc]
      have hμ_pos : 0 < μ_fn s := by linarith [hμ_on_J s hsJ, hη_col.2]
      exact (hH_mu _ (hws_carr s hsIcc) hμ_pos).1
    let s_top : ↥J_near := ⟨3 / 4, le_of_lt hs_near_lt, le_rfl⟩
    have hAt_top : β₁ s_top = β₂ s_top := by
      dsimp only [β₁, β₂, s_top]
      rw [hγ_base, hu_base, (hH_surf (E_box q_base) hSurf_base).1]
    have hEq_β := hp_cov.eq_of_comp_eq hCont_β1 hCont_β2 hComp_β s_top hAt_top
    exact congrFun hEq_β ⟨s_near, le_rfl, le_of_lt hs_near_lt⟩

  let q_near : R3 := γ_in s_near
  let z_near : Fin M_split.n → ℝ := E_plus (x_in s_near)
  have hs_near_Icc : s_near ∈ Set.Icc (0 : ℝ) (3 / 4) :=
    hJ_sub ⟨le_rfl, le_of_lt hs_near_lt⟩
  have hq_near_cube : q_near ∈ closedCube3 1 := hγ_cube s_near hs_near_Icc
  have hm_near_lt : max (|q_near 0|) (|q_near 1|) < 3 / 4 := by
    rw [hγ_max s_near hs_near_Icc]; exact hs_near_lt
  have hz_near_carr : z_near ∈ M_split.carrier :=
    hSub_Eplus ⟨x_in s_near, hx_cube s_near hs_near_Icc, rfl⟩
  have hnotS_near : π_split z_near ∉ S_sd_all := by
    intro hmem
    have hInS : E_box q_near ∈ S_all := by
      rw [hEqIn_γ s_near hs_near_Icc]
      exact (hMuSpec _ (hws_carr s_near hs_near_Icc)).2.2.mp hmem
    have hm_eq := (hSurfIff q_near hq_near_cube).mp hInS
    linarith [hm_near_lt]

  have hColSum_pos : 0 < ∑ a ∈ X₀_sd, z_near (emb_side a) :=
    hColPos (x_in s_near) (hx_cube s_near hs_near_Icc)
      (le_of_lt (hμ_on_J s_near ⟨le_rfl, le_of_lt hs_near_lt⟩))

  have hex_a1 : ∃ a₁ ∈ X₀_sd, 0 < z_near (emb_side a₁) := by
    by_contra hno
    push_neg at hno
    have hle : (∑ a ∈ X₀_sd, z_near (emb_side a)) ≤ 0 := Finset.sum_nonpos hno
    linarith
  rcases hex_a1 with ⟨a₁, ha₁, hpos_a1⟩

  have hNear_bounds : 0 < (ε_star : ℝ) * (u_box q_near - c₁) ∧
      (ε_star : ℝ) * (u_box q_near - c₁) < 1 := by
    rw [hu_near, hEqIn_γ s_near hs_near_Icc]
    rcases hε_star with hε | hε
    · have hne1 : ε_star ≠ 1 := by omega
      dsimp only [emb_side] at hpos_a1
      simp only [hne1, ↓reduceIte] at hpos_a1
      obtain ⟨_, hlo, hhi⟩ := (hH_split z_near hz_near_carr hnotS_near a₁ ha₁).1 hpos_a1
      rw [hε]
      norm_num
      exact ⟨by linarith, by linarith⟩
    · dsimp only [emb_side] at hpos_a1
      simp only [hε, ↓reduceIte] at hpos_a1
      obtain ⟨_, hlo, hhi⟩ := (hH_split z_near hz_near_carr hnotS_near a₁ ha₁).2 hpos_a1
      rw [hε]
      norm_num
      exact ⟨by linarith, by linarith⟩

  have hNoInt_core : ∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) < 3 / 4 →
      ∀ n : ℤ, (ε_star : ℝ) * (u_box q - c₁) ≠ (n : ℝ) := by
    intro q hq hm n hEq_n
    let m : ℤ := if ε_star = 1 then n else -n
    have hu_eq : u_box q = c₁ + (m : ℝ) := by
      dsimp only [m]
      rcases hε_star with hε | hε
      · have hne1 : ε_star ≠ 1 := by omega
        simp only [hne1, ↓reduceIte, Int.cast_neg]
        rw [hε] at hEq_n
        norm_num at hEq_n
        linarith
      · simp only [hε, ↓reduceIte]
        rw [hε] at hEq_n
        norm_num at hEq_n
        linarith
    have hm_zero : (QuotientAddGroup.mk (m : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
      exact ⟨m, by simp⟩
    have hψ_eq : ψ_K (E_box q) = QuotientAddGroup.mk c₁ := by
      rw [hLift_u q hq, hu_eq, QuotientAddGroup.mk_add, hm_zero, add_zero]
    have hInS : E_box q ∈ S_all :=
      (hψK_iff (E_box q) (hSubK ⟨q, hq, rfl⟩)).mp hψ_eq
    have hm_eq := (hSurfIff q hq).mp hInS
    linarith

  have hConj4 : ∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) < 3 / 4 →
      0 < (ε_star : ℝ) * (u_box q - c₁) ∧ (ε_star : ℝ) * (u_box q - c₁) < 1 := by
    intro q hq hm
    let γ : ℝ → R3 := fun t => (1 - t) • q_near + t • q
    have hCont_γ : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hγ_in_cube : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ closedCube3 1 :=
      fun t ht => hConv_cube hq_near_cube hq (by linarith [ht.2]) ht.1 (sub_add_cancel 1 t)
    have hγ_in_core : ∀ t ∈ Set.Icc (0 : ℝ) 1, max (|(γ t) 0|) (|(γ t) 1|) < 3 / 4 := by
      intro t ht
      have hcoord_lt : ∀ j : Fin 3, |q_near j| < 3 / 4 → |q j| < 3 / 4 → |(γ t) j| < 3 / 4 := by
        intro j hj_n hj_q
        dsimp only [γ]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · simp [hj_n]
        · have h1t_nonneg : 0 ≤ 1 - t := by linarith [ht.2]
          calc |(1 - t) * q_near j + t * q j|
              ≤ |(1 - t) * q_near j| + |t * q j| := abs_add_le _ _
            _ = (1 - t) * |q_near j| + t * |q j| := by
                rw [abs_mul, abs_mul, abs_of_nonneg h1t_nonneg, abs_of_nonneg (le_of_lt ht_pos)]
            _ < (1 - t) * (3 / 4) + t * (3 / 4) := by
                have h1 : (1 - t) * |q_near j| ≤ (1 - t) * (3 / 4) :=
                  mul_le_mul_of_nonneg_left (le_of_lt hj_n) h1t_nonneg
                have h2 : t * |q j| < t * (3 / 4) :=
                  mul_lt_mul_of_pos_left hj_q ht_pos
                linarith
            _ = 3 / 4 := by ring
      exact max_lt
        (hcoord_lt 0 (lt_of_le_of_lt (le_max_left _ _) hm_near_lt)
          (lt_of_le_of_lt (le_max_left _ _) hm))
        (hcoord_lt 1 (lt_of_le_of_lt (le_max_right _ _) hm_near_lt)
          (lt_of_le_of_lt (le_max_right _ _) hm))
    let g : ℝ → ℝ := fun t => (ε_star : ℝ) * (u_box (γ t) - c₁)
    have hCont_g : ContinuousOn g (Set.uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      exact continuousOn_const.mul
        ((hCont_u.comp hCont_γ.continuousOn hγ_in_cube).sub continuousOn_const)
    have hg0_eq : g 0 = (ε_star : ℝ) * (u_box q_near - c₁) := by
      dsimp only [g, γ]
      rw [sub_zero, one_smul, zero_smul, add_zero]
    have hg1_eq : g 1 = (ε_star : ℝ) * (u_box q - c₁) := by
      dsimp only [g, γ]
      rw [sub_self, zero_smul, one_smul, zero_add]
    rw [← hg1_eq]
    constructor
    · by_contra hle0
      push_neg at hle0
      have h0_mem : (0 : ℝ) ∈ Set.uIcc (g 0) (g 1) :=
        Set.mem_uIcc.mpr (Or.inr ⟨hle0, le_of_lt (hg0_eq.symm ▸ hNear_bounds.1)⟩)
      obtain ⟨t₀, ht₀_uIcc, hgt₀⟩ := intermediate_value_uIcc hCont_g h0_mem
      rw [Set.uIcc_of_le zero_le_one] at ht₀_uIcc
      exact hNoInt_core (γ t₀) (hγ_in_cube t₀ ht₀_uIcc) (hγ_in_core t₀ ht₀_uIcc) 0
        (by rw [Int.cast_zero]; exact hgt₀)
    · by_contra hge1
      push_neg at hge1
      have h1_mem : (1 : ℝ) ∈ Set.uIcc (g 0) (g 1) :=
        Set.mem_uIcc.mpr (Or.inl ⟨le_of_lt (hg0_eq.symm ▸ hNear_bounds.2), hge1⟩)
      obtain ⟨t₁, ht₁_uIcc, hgt₁⟩ := intermediate_value_uIcc hCont_g h1_mem
      rw [Set.uIcc_of_le zero_le_one] at ht₁_uIcc
      exact hNoInt_core (γ t₁) (hγ_in_cube t₁ ht₁_uIcc) (hγ_in_core t₁ ht₁_uIcc) 1
        (by rw [Int.cast_one]; exact hgt₁)

  exact ⟨u_box, hCont_u, hLift_u, hConj3, hConj4, hConj5⟩


theorem cut2sh_dual_cup_collar_openness_and_ubox : CombDisk2SquareParamProp →
    (∀ K : ZHCombMan3, IsZHOrientablePLMan3 K ↔ IsFC1CombMan3 K) →
    (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ((∀ (X Y : Set R3) (cells_X : List PolyCell3) (F : R3 → R3),
        IsPolyCellPartition X cells_X → X ⊆ Y → IsPiecewiseAffineMapOn Y F → IsPiecewiseAffineMapOn X F) ∧
     (∀ (X : Set R3) (A A_inv : R3 →ᵃ[ℝ] R3) (F : R3 → R3),
        (∀ x : R3, A_inv (A x) = x) → (∀ y : R3, A (A_inv y) = y) →
        IsPiecewiseAffineMapOn X (F ∘ A) → IsPiecewiseAffineMapOn (A '' X) F)) →
    ∀ (W₁₁ M₁_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ : ℝ)
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (T_K_m T_K_p S_mid_K : Set (Fin K.n → ℝ))
      (v_r2_K v_r3_K : Fin 4 → Fin K.n)
      (X₀ : Finset (Fin K.n))
      (ψ_K y₂_K : (Fin K.n → ℝ) → AddCircle (1 : ℝ)),
      IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K →
      ∀ (K_sd : ZHCombMan3)
        (π_sd : (Fin K_sd.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
        (X₀_sd : Finset (Fin K_sd.n))
        (σ_sd : Fin K_sd.n → ℤ)
        (C_sd_of : Finset (Fin K.n) → Finset (Fin K_sd.n))
        (V_bdry_split : Finset (Fin (K_sd.n + X₀_sd.card)))
        (C_star : Finset (Fin K.n))
        (ε_star : ℤ)
        (α_mid α₂ η_col : ℝ)
        (E_plus : R3 → (Fin (K_sd.n + X₀_sd.card) → ℝ))
        (cells_core : List PolyCell3),
        FC1SCPushShellGeomSpec α_mid α₂ →
        Cut2SHSplitAndRetractSpec W₁₁ t₀ X₁ r₃ c₁ K ι_K X₀ ψ_K
          K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split →
        Cut2SHPushedCoreSpec W₁₁ t₀ X₁ r₃ K ι_K X₀
          K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split
          C_star ε_star α_mid α₂ η_col E_plus cells_core →
        ∃ E_box : R3 → (Fin K.n → ℝ),
          IsCut2SafeProper2Handle W₁₁ t₀ X₁ r₃ c₁ K ι_K X₀ ψ_K C_star (ε_star : ℝ) α_mid E_box :=
by
  intro hDiskParam hEquiv hArr _hPoly
    W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
    K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K hSlice
    K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split
    C_star ε_star α_mid α₂ η_col E_plus cells_core
    hPushGeom hSplitRetr hCore
  let ε_col : ℝ := min (1 / 8) η_col
  have hε_col : ε_col ∈ Set.Ioc (0 : ℝ) (1 / 8) :=
    ⟨lt_min (by norm_num) hCore.2.2.2.2.2.2.1.1, min_le_left _ _⟩
  obtain ⟨rimHalfOf, cycLidOf, hLidRim⟩ :=
    cut2sh_int_opp_link_and_lid_disk2
      pecs_two_regular_graph_cycle_walk comb_disk2_f2_homology_and_bdry_spec
      W₁₁ t₀ X₁ r₃ c₁ K ι_K X₀ ψ_K
      K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split C_star ε_star
      hSplitRetr hCore.1 hCore.2.2.1
  have hOcSplit := hPushGeom.2.2.2.2.2.2.2.2.1
  obtain ⟨B_cup, hCup⟩ :=
    cut2sh_opposite_dual_cup_prism_map
      hDiskParam comb_disk2_f2_homology_and_bdry_spec hOcSplit
      K_sd X₀_sd σ_sd V_bdry_split (C_sd_of C_star) ε_star ε_col rimHalfOf cycLidOf
      hCore.2.2.1 hε_col hLidRim
  obtain ⟨E_box, cells_E, hContE, hInjE, hSubE, hDisjE, hPartE, hCellsE,
      hSurfIff, hSurfCstar, hRimEss, hEqIn, hOutWit⟩ :=
    cut2sh_annulus_gluing_and_ebox_cells
      W₁₁ t₀ X₁ r₃ c₁ K ι_K X₀ ψ_K
      K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split
      C_star ε_star α_mid α₂ η_col E_plus cells_core B_cup
      hPushGeom hSplitRetr hCore hCup
  have hSubK : E_box '' closedCube3 1 ⊆ K.carrier := fun _ hw => (hSubE hw).1
  have hManK : IsZHOrientablePLMan3 K := (hEquiv K).mpr hSlice.2.2.2.2.2.1
  have hOpenBox :=
    cut2sh_interior_arr_openness_on_comb_man3
      hArr hOcSplit K E_box cells_E hManK hContE hInjE hSubK hPartE hCellsE
  have huBox :=
    cut2sh_ubox_covering_lift_and_sign_bounds
      W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
      K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K
      K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split
      C_star ε_star α_mid α₂ η_col E_plus cells_core E_box
      hSlice hSplitRetr hCore hContE hSubK hSurfIff hEqIn hOutWit
  have hε_real : (ε_star : ℝ) = -1 ∨ (ε_star : ℝ) = 1 := by
    rcases hCore.2.2.1 with hε | hε
    · left; rw [hε]; norm_num
    · right; rw [hε]; norm_num
  have hα_mid_hi : α_mid < 1 / 2 := lt_trans hCore.2.2.2.2.1 hCore.2.2.2.2.2.1
  exact ⟨E_box, hCore.1, hCore.2.1, hε_real, hCore.2.2.2.1, hα_mid_hi,
    hCore.2.2.2.2.2.2.2.1, hCore.2.2.2.2.2.2.2.2.1,
    hContE, hInjE, hSubE, hDisjE,
    ⟨cells_E, hPartE, hCellsE⟩, hOpenBox,
    hSurfIff, hSurfCstar, hRimEss, huBox⟩


theorem cut2_safe_2handle_extraction_via_prism_push : ZHCombLoopDiskProp →
    CombDisk2SquareParamProp →
    (∀ K : ZHCombMan3, IsZHOrientablePLMan3 K ↔ IsFC1CombMan3 K) →
    (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ((∀ (X Y : Set R3) (cells_X : List PolyCell3) (F : R3 → R3),
        IsPolyCellPartition X cells_X → X ⊆ Y → IsPiecewiseAffineMapOn Y F → IsPiecewiseAffineMapOn X F) ∧
     (∀ (X : Set R3) (A A_inv : R3 →ᵃ[ℝ] R3) (F : R3 → R3),
        (∀ x : R3, A_inv (A x) = x) → (∀ y : R3, A (A_inv y) = y) →
        IsPiecewiseAffineMapOn X (F ∘ A) → IsPiecewiseAffineMapOn (A '' X) F)) →
    ∀ (W₁₁ M₁_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (g'₁_slab_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ : ℝ),
      let P₁ := torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ 1 / 8 ≤ |x 0|}
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      t₀ ∈ W₁₁.tets →
      IsZHOrientablePLMan3 M₁_ext →
      Set.InjOn ι₁_ext M₁_ext.carrier →
      ι₁_ext '' M₁_ext.carrier =
        W₁₁.carrier \ (X₁ \ (ι₁_ext '' (T'_minus ∪ T'_plus)) ∪
          zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) →
      Disjoint (ι₁_ext '' M₁_ext.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) →
      X₁ ∩ (ι₁_ext '' M₁_ext.carrier) = ι₁_ext '' (T'_minus ∪ T'_plus) →
      Disjoint T'_minus T'_plus →
      ContinuousOn g'₁_slab X₁ →
      ContinuousOn g'₁_slab_inv P₁ →
      Set.MapsTo g'₁_slab X₁ P₁ →
      Set.MapsTo g'₁_slab_inv P₁ X₁ →
      (∀ w ∈ X₁, g'₁_slab_inv (g'₁_slab w) = w) →
      (∀ q ∈ P₁, g'₁_slab (g'₁_slab_inv q) = q) →
      g'₁_slab '' (ι₁_ext '' T'_minus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)} →
      g'₁_slab '' (ι₁_ext '' T'_plus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = (1 / 8 : ℝ)} →
      ∀ (K : ZHCombMan3)
        (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (T_K_m T_K_p S_mid_K : Set (Fin K.n → ℝ))
        (v_r2_K v_r3_K : Fin 4 → Fin K.n)
        (X₀ : Finset (Fin K.n))
        (ψ_K y₂_K : (Fin K.n → ℝ) → AddCircle (1 : ℝ)),
        IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
          K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K →
        0 < cut2CompMeasure K X₀ →
        ∃ (C_star : Finset (Fin K.n)) (σ_attach α_mid : ℝ) (E_box : R3 → (Fin K.n → ℝ)),
          IsCut2SafeProper2Handle W₁₁ t₀ X₁ r₃ c₁ K ι_K X₀ ψ_K C_star σ_attach α_mid E_box :=
by
  intro hLoop hDiskParam hEquiv hArr hPoly
    W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab g'₁_slab_inv φ₁ r₂ r₃ c₁
    P₁
    hMan_W11 hBdry_W11 ht0 _hMan_M1 hInj_ι1 hImg_M1 hDisj_M1_r2 hInter_X1_M1 hDisj_T'm_T'p
    hCont_g1 hCont_g1inv hMaps_g1 hMaps_g1inv hLeft_g1 hRight_g1 hImg_T'm hImg_T'p
    K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K hSlice hpos
  obtain ⟨hPuncSphere, hEulerLe2, _⟩ := non_sphere_surface_essential_loop_and_innermost_disk
  have hKuhn :=
    fc1sc_kuhn_sd1_filled_disk_and_laminar_spec comb_disk2_f2_homology_and_bdry_spec
  obtain ⟨hInitLoop, hWeightPos⟩ :=
    cut2sh_q_rank_nullity_and_weight_pos_characterization
      hPuncSphere hEulerLe2 hDiskParam
      W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab g'₁_slab_inv φ₁ r₂ r₃ c₁
      hInj_ι1 hInter_X1_M1 hDisj_T'm_T'p
      hCont_g1 hCont_g1inv hMaps_g1 hMaps_g1inv hLeft_g1 hRight_g1 hImg_T'm hImg_T'p
      K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K hSlice hpos
  obtain ⟨K_sd, π_sd, X₀_sd, σ_sd, C_sd_of, V_bdry_split, hSplitRetr⟩ :=
    cut2sh_sd1_direct_split_and_bdry_vfan_retract
      fc1imb_surf2_relabel_and_cycle_susp
      W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
      K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K hSlice
  obtain ⟨C_star, ε_star, α_mid, α₂, η_col, E_plus, cells_core, hCore⟩ :=
    cut2sh_innermost_split_loop_and_pushed_core
      hLoop hDiskParam hEquiv hKuhn fc1sc_polycell_minmax_and_prefix_shell_push
      W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
      hMan_W11 hBdry_W11 ht0 hInj_ι1 hImg_M1 hDisj_M1_r2 hInter_X1_M1
      K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K
      hSlice hInitLoop hWeightPos
      K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split hSplitRetr
  have hα_mid_lo : 3 / 8 < α_mid := by
    linarith [hSlice.1, hSlice.2.1, hCore.2.2.2.1]
  have hPushGeom : FC1SCPushShellGeomSpec α_mid α₂ :=
    fc1sc_polycell_minmax_and_prefix_shell_push α_mid α₂
      hα_mid_lo hCore.2.2.2.2.1 hCore.2.2.2.2.2.1
  obtain ⟨E_box, hHandle⟩ :=
    cut2sh_dual_cup_collar_openness_and_ubox
      hDiskParam hEquiv hArr hPoly
      W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
      K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K hSlice
      K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split
      C_star ε_star α_mid α₂ η_col E_plus cells_core
      hPushGeom hSplitRetr hCore
  exact ⟨C_star, (ε_star : ℝ), α_mid, E_box, hHandle⟩


theorem cut2ad_mid_bisect_man3_and_pl_homeo : ∀ (K : ZHCombMan3) (a b : Fin K.n),
      IsFC1CombMan3 K →
      a ≠ b →
      (∃ t ∈ K.tets, a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) →
      (∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → ¬ (a ∈ f_b ∧ b ∈ f_b)) →
      let K' := fc1iMidBisect K a b
      let π : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) := fc1iMidIncl LinearMap.id a b
      let σ_inv : (Fin K.n → ℝ) → (Fin K'.n → ℝ) := fun z =>
        Fin.lastCases (2 * max 0 (min (z a) (z b)))
          (fun i => z i - (if i = a ∨ i = b then max 0 (min (z a) (z b)) else 0))
      (IsFC1CombMan3 K' ∧
        ∀ f' : Finset (Fin K'.n),
          K'.isBdryFace f' ↔ ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ f' = f.image Fin.castSucc) ∧
      (ContinuousOn σ_inv K.carrier ∧
        Set.MapsTo π K'.carrier K.carrier ∧
        Set.MapsTo σ_inv K.carrier K'.carrier ∧
        (∀ w' ∈ K'.carrier, σ_inv (π w') = w') ∧
        (∀ w ∈ K.carrier, π (σ_inv w) = w) ∧
        (∀ w' ∈ K'.carrier, w' ∈ K'.bdryCarrier ↔ π w' ∈ K.bdryCarrier)) ∧
      ((∀ i : Fin K.n, π (Pi.single (Fin.castSucc i) 1) = Pi.single i 1) ∧
        π (Pi.single (Fin.last K.n) 1) =
          (1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1) ∧
      (∀ t' ∈ K'.tets, ∃ t ∈ K.tets, ∃ A_sub : R3 →ᵃ[ℝ] R3,
        π '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆ zhSimplexCarrier K.n (zhTetFinset t) ∧
        (∀ i : Fin K.n, Fin.castSucc i ∈ zhTetFinset t' → i ∈ zhTetFinset t) ∧
        A_sub '' stdTetSet3 ⊆ stdTetSet3 ∧
        (∀ u ∈ stdTetSet3, π (zhStdTetEmbed K'.n t' u) = zhStdTetEmbed K.n t (A_sub u))) ∧
      (∀ t ∈ K.tets,
        (¬ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) →
          fc1iMapTet4 Fin.castSucc t ∈ K'.tets ∧
          ∃ L₀ : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ),
            Set.EqOn σ_inv L₀ (zhSimplexCarrier K.n (zhTetFinset t)) ∧
            σ_inv '' zhSimplexCarrier K.n (zhTetFinset t) ⊆
              zhSimplexCarrier K'.n (zhTetFinset (fc1iMapTet4 Fin.castSucc t))) ∧
        (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t →
          ∃ L_le L_ge : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ),
            Set.EqOn σ_inv L_le {w ∈ zhSimplexCarrier K.n (zhTetFinset t) | w a ≤ w b} ∧
            σ_inv '' {w ∈ zhSimplexCarrier K.n (zhTetFinset t) | w a ≤ w b} ⊆
              zhSimplexCarrier K'.n (zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t)) ∧
            Set.EqOn σ_inv L_ge {w ∈ zhSimplexCarrier K.n (zhTetFinset t) | w b ≤ w a} ∧
            σ_inv '' {w ∈ zhSimplexCarrier K.n (zhTetFinset t) | w b ≤ w a} ⊆
              zhSimplexCarrier K'.n (zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t)))) ∧
      ((∀ t' ∈ K'.tets,
          Fin.last K.n ∈ zhTetFinset t' ∨
          ∃ t ∈ K.tets, ¬ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) ∧
            t' = fc1iMapTet4 Fin.castSucc t) ∧
        (∀ t' ∈ K'.tets, ¬ (Fin.castSucc a ∈ zhTetFinset t' ∧ Fin.castSucc b ∈ zhTetFinset t')) ∧
        (∀ u v : Fin K.n,
          (∃ t' ∈ K'.tets, Fin.castSucc u ∈ zhTetFinset t' ∧ Fin.castSucc v ∈ zhTetFinset t') →
          (∃ t ∈ K.tets, u ∈ zhTetFinset t ∧ v ∈ zhTetFinset t))) :=
by
  intro K a b hFC1 hab hEdge hNotBdry
  let K' : ZHCombMan3 :=
    { n := K.n + 1
      tets := K.tets.flatMap (fun t =>
        if a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t then
          [fc1iMapTet4 (fc1iRepVert b) t, fc1iMapTet4 (fc1iRepVert a) t]
        else
          [fc1iMapTet4 Fin.castSucc t]) }
  let π : (Fin (K.n + 1) → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) := fc1iMidIncl LinearMap.id a b
  let σ_inv : (Fin K.n → ℝ) → (Fin (K.n + 1) → ℝ) := fun z =>
    Fin.lastCases (2 * max 0 (min (z a) (z b)))
      (fun i => z i - (if i = a ∨ i = b then max 0 (min (z a) (z b)) else 0))
  change
    (IsFC1CombMan3 K' ∧
      ∀ f' : Finset (Fin K'.n),
        K'.isBdryFace f' ↔ ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ f' = f.image Fin.castSucc) ∧
    (ContinuousOn σ_inv K.carrier ∧
      Set.MapsTo π K'.carrier K.carrier ∧
      Set.MapsTo σ_inv K.carrier K'.carrier ∧
      (∀ w' ∈ K'.carrier, σ_inv (π w') = w') ∧
      (∀ w ∈ K.carrier, π (σ_inv w) = w) ∧
      (∀ w' ∈ K'.carrier, w' ∈ K'.bdryCarrier ↔ π w' ∈ K.bdryCarrier)) ∧
    ((∀ i : Fin K.n, π (Pi.single (Fin.castSucc i) 1) = Pi.single i 1) ∧
      π (Pi.single (Fin.last K.n) 1) =
        (1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1) ∧
    (∀ t' ∈ K'.tets, ∃ t ∈ K.tets, ∃ A_sub : R3 →ᵃ[ℝ] R3,
      π '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆ zhSimplexCarrier K.n (zhTetFinset t) ∧
      (∀ i : Fin K.n, Fin.castSucc i ∈ zhTetFinset t' → i ∈ zhTetFinset t) ∧
      A_sub '' stdTetSet3 ⊆ stdTetSet3 ∧
      (∀ u ∈ stdTetSet3, π (zhStdTetEmbed K'.n t' u) = zhStdTetEmbed K.n t (A_sub u))) ∧
    (∀ t ∈ K.tets,
      (¬ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) →
        fc1iMapTet4 Fin.castSucc t ∈ K'.tets ∧
        ∃ L₀ : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ),
          Set.EqOn σ_inv L₀ (zhSimplexCarrier K.n (zhTetFinset t)) ∧
          σ_inv '' zhSimplexCarrier K.n (zhTetFinset t) ⊆
            zhSimplexCarrier K'.n (zhTetFinset (fc1iMapTet4 Fin.castSucc t))) ∧
      (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t →
        ∃ L_le L_ge : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ),
          Set.EqOn σ_inv L_le {w ∈ zhSimplexCarrier K.n (zhTetFinset t) | w a ≤ w b} ∧
          σ_inv '' {w ∈ zhSimplexCarrier K.n (zhTetFinset t) | w a ≤ w b} ⊆
            zhSimplexCarrier K'.n (zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t)) ∧
          Set.EqOn σ_inv L_ge {w ∈ zhSimplexCarrier K.n (zhTetFinset t) | w b ≤ w a} ∧
          σ_inv '' {w ∈ zhSimplexCarrier K.n (zhTetFinset t) | w b ≤ w a} ⊆
            zhSimplexCarrier K'.n (zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t)))) ∧
    ((∀ t' ∈ K'.tets,
        Fin.last K.n ∈ zhTetFinset t' ∨
        ∃ t ∈ K.tets, ¬ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) ∧
          t' = fc1iMapTet4 Fin.castSucc t) ∧
      (∀ t' ∈ K'.tets, ¬ (Fin.castSucc a ∈ zhTetFinset t' ∧ Fin.castSucc b ∈ zhTetFinset t')) ∧
      (∀ u v : Fin K.n,
        (∃ t' ∈ K'.tets, Fin.castSucc u ∈ zhTetFinset t' ∧ Fin.castSucc v ∈ zhTetFinset t') →
        (∃ t ∈ K.tets, u ∈ zhTetFinset t ∧ v ∈ zhTetFinset t)))

  
  have hπ_eval : ∀ (w' : Fin (K.n + 1) → ℝ) (j : Fin K.n),
      π w' j = w' (Fin.castSucc j) +
        w' (Fin.last K.n) * (if j = a ∨ j = b then (1 / 2 : ℝ) else 0) := by
    intro w' j
    dsimp only [π, fc1iMidIncl, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_coe, id_eq]
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    have hsum : ∑ i : Fin K.n, w' (Fin.castSucc i) * (Pi.single i (1 : ℝ) : Fin K.n → ℝ) j =
        w' (Fin.castSucc j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        rw [Pi.single_eq_of_ne hij.symm 1, mul_zero]
      · intro hj_not
        exact absurd (Finset.mem_univ j) hj_not
    rw [hsum]
    by_cases hja : j = a
    · simp only [Pi.single_apply, hja, hab, ↓reduceIte, true_or]
      ring
    · by_cases hjb : j = b
      · simp only [Pi.single_apply, hjb, hab.symm, ↓reduceIte, or_true]
        ring
      · simp only [Pi.single_apply, hja, hjb, ↓reduceIte, or_self]
        ring

  have hSingle_cast : ∀ i : Fin K.n, π (Pi.single (Fin.castSucc i) 1) = Pi.single i 1 := by
    intro i
    ext j
    rw [hπ_eval]
    have hlast : (Pi.single (Fin.castSucc i) (1 : ℝ) : Fin (K.n + 1) → ℝ) (Fin.last K.n) = 0 :=
      Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm 1
    change (Pi.single (Fin.castSucc i) (1 : ℝ) : Fin (K.n + 1) → ℝ) (Fin.castSucc j) +
      (Pi.single (Fin.castSucc i) (1 : ℝ) : Fin (K.n + 1) → ℝ) (Fin.last K.n) *
        (if j = a ∨ j = b then (1 / 2 : ℝ) else 0) = (Pi.single i (1 : ℝ) : Fin K.n → ℝ) j
    rw [hlast, zero_mul, add_zero]
    by_cases hji : j = i
    · subst hji
      simp
    · have hcs : Fin.castSucc j ≠ Fin.castSucc i := fun h => hji (Fin.castSucc_inj.mp h)
      rw [Pi.single_eq_of_ne hcs 1, Pi.single_eq_of_ne hji 1]

  have hSingle_last : π (Pi.single (Fin.last K.n) 1) =
      (1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1 := by
    ext j
    rw [hπ_eval]
    have hcs : (Pi.single (Fin.last K.n) (1 : ℝ) : Fin (K.n + 1) → ℝ) (Fin.castSucc j) = 0 :=
      Pi.single_eq_of_ne (Fin.castSucc_ne_last j) 1
    have hlast : (Pi.single (Fin.last K.n) (1 : ℝ) : Fin (K.n + 1) → ℝ) (Fin.last K.n) = 1 :=
      Pi.single_eq_same (Fin.last K.n) 1
    change (Pi.single (Fin.last K.n) (1 : ℝ) : Fin (K.n + 1) → ℝ) (Fin.castSucc j) +
      (Pi.single (Fin.last K.n) (1 : ℝ) : Fin (K.n + 1) → ℝ) (Fin.last K.n) *
        (if j = a ∨ j = b then (1 / 2 : ℝ) else 0) = _
    rw [hcs, hlast, zero_add, one_mul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hja : j = a
    · simp only [Pi.single_apply, hja, hab, ↓reduceIte, true_or]
      ring
    · by_cases hjb : j = b
      · simp only [Pi.single_apply, hjb, hab.symm, ↓reduceIte, or_true]
        ring
      · simp only [Pi.single_apply, hja, hjb, ↓reduceIte, or_self]
        ring

  
  let π_raw : (Fin (K.n + 1) → ℝ) → (Fin K.n → ℝ) := fun w i =>
    w i.castSucc + w (Fin.last K.n) *
      (if i = a then 1 - (1 / 2 : ℝ) else if i = b then (1 / 2 : ℝ) else 0)
  have hπ_raw_eq : ∀ w' : Fin (K.n + 1) → ℝ, π_raw w' = π w' := by
    intro w'
    ext j
    rw [hπ_eval w' j]
    change w' (Fin.castSucc j) + w' (Fin.last K.n) *
      (if j = a then 1 - (1 / 2 : ℝ) else if j = b then (1 / 2 : ℝ) else 0) = _
    by_cases hja : j = a
    · simp only [hja, ↓reduceIte, true_or]; ring
    · by_cases hjb : j = b
      · simp only [hjb, hab.symm, ↓reduceIte, or_true]
      · simp only [hja, hjb, ↓reduceIte, or_self]

  obtain ⟨hFC1', ⟨σ₀, _hCont_σ₀, hMaps_π0, _hMaps_σ₀, hLeft₀0, _hRight₀⟩,
      hBdry₀0, hParent₀0⟩ :=
    (c2is_bdry_fullness_and_weighted_edge_bisect
      fc1imb_surf2_relabel_and_cycle_susp
      fc1imb_surf2_interior_edge_subdiv
      c2is_surf2_path_susp_and_bdry_edge_subdiv).2
      K a b (1 / 2) hFC1 hab hEdge ⟨by norm_num, by norm_num⟩

  have hMaps_π : Set.MapsTo π K'.carrier K.carrier := by
    intro w' hw'
    rw [← hπ_raw_eq w']
    exact hMaps_π0 hw'

  have hLeft₀ : ∀ w' ∈ K'.carrier, σ₀ (π w') = w' := by
    intro w' hw'
    rw [← hπ_raw_eq w']
    exact hLeft₀0 w' hw'

  have hBdry₀ : ∀ w' ∈ K'.carrier, w' ∈ K'.bdryCarrier ↔ π w' ∈ K.bdryCarrier := by
    intro w' hw'
    rw [← hπ_raw_eq w']
    exact (hBdry₀0 w' hw').symm

  have hParent₀ : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
      (t' : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)),
      t' ∈ fc1tBisectTets [t] a b →
      π '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
        zhSimplexCarrier K.n (zhTetFinset t) := by
    rintro t t' ht' _ ⟨w', hw', rfl⟩
    rw [← hπ_raw_eq w']
    exact hParent₀0 t t' ht' ⟨w', hw', rfl⟩

  have hBdryFace' : ∀ f' : Finset (Fin K'.n),
      K'.isBdryFace f' ↔ ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ f' = f.image Fin.castSucc :=
    (fc1imb_facets_bdry_and_orient K a b hFC1 hab hEdge hNotBdry).2.2.2.2.2.2

  
  have hMapFinset : ∀ {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂)
      (s : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
      zhTetFinset (fc1iMapTet4 g s) = (zhTetFinset s).image g := by
    intro m₁ m₂ g s
    ext x
    simp [zhTetFinset, fc1iMapTet4]

  have hCastPull : ∀ {c i : Fin K.n} {s : Fin K.n × Fin K.n × Fin K.n × Fin K.n},
      Fin.castSucc i ∈ zhTetFinset (fc1iMapTet4 (fc1iRepVert c) s) →
      i ∈ zhTetFinset s ∧ i ≠ c := by
    intro c i s hmem
    rw [hMapFinset, Finset.mem_image] at hmem
    rcases hmem with ⟨x, hx, hxeq⟩
    unfold fc1iRepVert at hxeq
    split_ifs at hxeq with hxc
    · exact absurd hxeq.symm (Fin.castSucc_ne_last i)
    · have hxi : x = i := Fin.castSucc_inj.mp hxeq
      subst hxi
      exact ⟨hx, hxc⟩

  have hCastPullUnsplit : ∀ {i : Fin K.n} {s : Fin K.n × Fin K.n × Fin K.n × Fin K.n},
      Fin.castSucc i ∈ zhTetFinset (fc1iMapTet4 Fin.castSucc s) →
      i ∈ zhTetFinset s := by
    intro i s hmem
    rw [hMapFinset, Finset.mem_image] at hmem
    rcases hmem with ⟨x, hx, hxeq⟩
    exact (Fin.castSucc_inj.mp hxeq) ▸ hx

  have hConj6_1 : ∀ t' ∈ K'.tets,
      Fin.last K.n ∈ zhTetFinset t' ∨
      ∃ t ∈ K.tets, ¬ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) ∧
        t' = fc1iMapTet4 Fin.castSucc t := by
    intro t' ht'
    dsimp only [K'] at ht'
    rw [List.mem_flatMap] at ht'
    rcases ht' with ⟨t, ht, ht'_in⟩
    by_cases hab_t : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
    · left
      simp only [hab_t, and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht'_in
      rcases ht'_in with rfl | rfl
      · rw [hMapFinset, Finset.mem_image]
        exact ⟨b, hab_t.2, by simp [fc1iRepVert]⟩
      · rw [hMapFinset, Finset.mem_image]
        exact ⟨a, hab_t.1, by simp [fc1iRepVert]⟩
    · right
      simp only [hab_t, ↓reduceIte, List.mem_singleton] at ht'_in
      exact ⟨t, ht, hab_t, ht'_in⟩

  have hConj6_2 : ∀ t' ∈ K'.tets,
      ¬ (Fin.castSucc a ∈ zhTetFinset t' ∧ Fin.castSucc b ∈ zhTetFinset t') := by
    rintro t' ht' ⟨ha', hb'⟩
    dsimp only [K'] at ht'
    rw [List.mem_flatMap] at ht'
    rcases ht' with ⟨t, _ht, ht'_in⟩
    by_cases hab_t : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
    · simp only [hab_t, and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht'_in
      rcases ht'_in with rfl | rfl
      · exact (hCastPull hb').2 rfl
      · exact (hCastPull ha').2 rfl
    · simp only [hab_t, ↓reduceIte, List.mem_singleton] at ht'_in
      subst ht'_in
      exact hab_t ⟨hCastPullUnsplit ha', hCastPullUnsplit hb'⟩

  have hConj6_3 : ∀ u v : Fin K.n,
      (∃ t' ∈ K'.tets, Fin.castSucc u ∈ zhTetFinset t' ∧ Fin.castSucc v ∈ zhTetFinset t') →
      (∃ t ∈ K.tets, u ∈ zhTetFinset t ∧ v ∈ zhTetFinset t) := by
    rintro u v ⟨t', ht', hu', hv'⟩
    dsimp only [K'] at ht'
    rw [List.mem_flatMap] at ht'
    rcases ht' with ⟨t, ht, ht'_in⟩
    refine ⟨t, ht, ?_⟩
    by_cases hab_t : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
    · simp only [hab_t, and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht'_in
      rcases ht'_in with rfl | rfl
      · exact ⟨(hCastPull hu').1, (hCastPull hv').1⟩
      · exact ⟨(hCastPull hu').1, (hCastPull hv').1⟩
    · simp only [hab_t, ↓reduceIte, List.mem_singleton] at ht'_in
      subst ht'_in
      exact ⟨hCastPullUnsplit hu', hCastPullUnsplit hv'⟩

  
  let stdCorner : Fin 4 → R3 :=
    ![BraidClosure.mkR3 0 0 0, BraidClosure.mkR3 1 0 0,
      BraidClosure.mkR3 0 1 0, BraidClosure.mkR3 0 0 1]

  have hCornerStd : ∀ m : Fin 4, stdCorner m ∈ stdTetSet3 := by
    intro m
    fin_cases m <;> simp [stdCorner, stdTetSet3, BraidClosure.mkR3]

  have hConvStd : Convex ℝ stdTetSet3 := by
    intro x hx y hy α β hα hβ hαβ
    simp only [stdTetSet3, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_⟩
    nlinarith

  have hEmbedCorner : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (m : Fin 4),
      zhStdTetEmbed K.n t (stdCorner m) =
        Pi.single (![t.1, t.2.1, t.2.2.1, t.2.2.2] m) (1 : ℝ) := by
    intro t m
    fin_cases m <;>
    · ext j
      simp [zhStdTetEmbed, zhTetBaryComb, stdCorner, BraidClosure.mkR3]

  have hEmbedAff4 : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
      (w₀ w₁ w₂ w₃ : ℝ) (_hw : w₀ + w₁ + w₂ + w₃ = 1) (x₀ x₁ x₂ x₃ : R3),
      zhStdTetEmbed K.n t (w₀ • x₀ + w₁ • x₁ + w₂ • x₂ + w₃ • x₃) =
        w₀ • zhStdTetEmbed K.n t x₀ + w₁ • zhStdTetEmbed K.n t x₁ +
        w₂ • zhStdTetEmbed K.n t x₂ + w₃ • zhStdTetEmbed K.n t x₃ := by
    intro t w₀ w₁ w₂ w₃ hw x₀ x₁ x₂ x₃
    have hw₀ : w₀ = 1 - w₁ - w₂ - w₃ := by linarith
    ext j
    simp only [zhStdTetEmbed, zhTetBaryComb, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    dsimp only [Matrix.cons_val]
    rw [hw₀]
    ring

  have hSplitAff : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
      a ∈ zhTetFinset t → b ∈ zhTetFinset t → ∀ c : Fin K.n,
      ∃ A_sub : R3 →ᵃ[ℝ] R3,
        A_sub '' stdTetSet3 ⊆ stdTetSet3 ∧
        ∀ u ∈ stdTetSet3,
          π (zhStdTetEmbed K'.n (fc1iMapTet4 (fc1iRepVert c) t) u) =
            zhStdTetEmbed K.n t (A_sub u) := by
    intro t ha hb c
    let slotT : Fin 4 → Fin K.n := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
    have hSlotEx : ∀ v ∈ zhTetFinset t, ∃ k : Fin 4, slotT k = v := by
      intro v hv
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    obtain ⟨k_a, hka⟩ := hSlotEx a ha
    obtain ⟨k_b, hkb⟩ := hSlotEx b hb
    let p_mid : R3 := (1 / 2 : ℝ) • stdCorner k_a + (1 / 2 : ℝ) • stdCorner k_b
    have hp_mid_mem : p_mid ∈ stdTetSet3 :=
      hConvStd (hCornerStd k_a) (hCornerStd k_b) (by norm_num) (by norm_num) (by norm_num)
    let p : Fin 4 → R3 := fun m => if slotT m = c then p_mid else stdCorner m
    have hp_mem : ∀ m : Fin 4, p m ∈ stdTetSet3 := by
      intro m
      dsimp only [p]
      split_ifs
      · exact hp_mid_mem
      · exact hCornerStd m
    let L_sub : R3 →ₗ[ℝ] R3 :=
      { toFun := fun u => u 0 • (p 1 - p 0) + u 1 • (p 2 - p 0) + u 2 • (p 3 - p 0)
        map_add' := fun x y => by
          ext d; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        map_smul' := fun r x => by
          ext d; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring }
    let A_sub : R3 →ᵃ[ℝ] R3 :=
      { toFun := fun u => p 0 + L_sub u
        linear := L_sub
        map_vadd' := fun q v => by
          dsimp only [vadd_eq_add]
          rw [map_add]
          abel }
    have hFormula : ∀ u : R3, A_sub u =
        (1 - u 0 - u 1 - u 2) • p 0 + u 0 • p 1 + u 1 • p 2 + u 2 • p 3 := by
      intro u
      ext d
      change p 0 d + (u 0 * (p 1 d - p 0 d) + u 1 * (p 2 d - p 0 d) + u 2 * (p 3 d - p 0 d)) =
        (1 - u 0 - u 1 - u 2) * p 0 d + u 0 * p 1 d + u 1 * p 2 d + u 2 * p 3 d
      ring
    have hImgStd : A_sub '' stdTetSet3 ⊆ stdTetSet3 := by
      rintro _ ⟨u, hu, rfl⟩
      let w : Fin 4 → ℝ := ![1 - u 0 - u 1 - u 2, u 0, u 1, u 2]
      have hw_eq : A_sub u = ∑ m : Fin 4, w m • p m := by
        rw [hFormula u, Fin.sum_univ_four]
        dsimp [w]
      rw [hw_eq]
      refine hConvStd.sum_mem (fun m _ => ?_) ?_ (fun m _ => hp_mem m)
      · fin_cases m <;> dsimp [w] <;> linarith [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2]
      · simp [Fin.sum_univ_four, w]; ring
    have hEmbedMid : zhStdTetEmbed K.n t p_mid = π (Pi.single (Fin.last K.n) 1) := by
      have hp_mid4 : p_mid = (1 / 2 : ℝ) • stdCorner k_a + (1 / 2 : ℝ) • stdCorner k_b +
          (0 : ℝ) • (0 : R3) + (0 : ℝ) • (0 : R3) := by
        simp [p_mid]
      rw [hp_mid4, hEmbedAff4 t (1 / 2) (1 / 2) 0 0 (by norm_num),
        hEmbedCorner t k_a, hEmbedCorner t k_b]
      dsimp only [slotT] at hka hkb
      rw [hSingle_last, hka, hkb]
      simp
    have hSlotEq : ∀ m : Fin 4,
        π (Pi.single (fc1iRepVert c (slotT m)) 1) = zhStdTetEmbed K.n t (p m) := by
      intro m
      dsimp only [fc1iRepVert, p]
      split_ifs with hm
      · exact hEmbedMid.symm
      · rw [hSingle_cast, hEmbedCorner t m]
    refine ⟨A_sub, hImgStd, ?_⟩
    intro u _hu
    have hExpand' : zhStdTetEmbed K'.n (fc1iMapTet4 (fc1iRepVert c) t) u =
        (1 - u 0 - u 1 - u 2) • Pi.single (fc1iRepVert c (slotT 0)) (1 : ℝ) +
        u 0 • Pi.single (fc1iRepVert c (slotT 1)) (1 : ℝ) +
        u 1 • Pi.single (fc1iRepVert c (slotT 2)) (1 : ℝ) +
        u 2 • Pi.single (fc1iRepVert c (slotT 3)) (1 : ℝ) := rfl
    rw [hExpand']
    simp only [map_add, map_smul]
    rw [hSlotEq 0, hSlotEq 1, hSlotEq 2, hSlotEq 3, hFormula u,
      hEmbedAff4 t (1 - u 0 - u 1 - u 2) (u 0) (u 1) (u 2) (by ring)]

  have hConj4 : ∀ t' ∈ K'.tets, ∃ t ∈ K.tets, ∃ A_sub : R3 →ᵃ[ℝ] R3,
      π '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆ zhSimplexCarrier K.n (zhTetFinset t) ∧
      (∀ i : Fin K.n, Fin.castSucc i ∈ zhTetFinset t' → i ∈ zhTetFinset t) ∧
      A_sub '' stdTetSet3 ⊆ stdTetSet3 ∧
      (∀ u ∈ stdTetSet3, π (zhStdTetEmbed K'.n t' u) = zhStdTetEmbed K.n t (A_sub u)) := by
    intro t' ht'
    dsimp only [K'] at ht'
    rw [List.mem_flatMap] at ht'
    rcases ht' with ⟨t, ht, ht'_in⟩
    have ht'_bis : t' ∈ fc1tBisectTets [t] a b := by
      simpa [fc1tBisectTets] using ht'_in
    have hSub_t : π '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
        zhSimplexCarrier K.n (zhTetFinset t) := hParent₀ t t' ht'_bis
    by_cases hab_t : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
    · simp only [hab_t, and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht'_in
      rcases ht'_in with rfl | rfl
      · obtain ⟨A_sub, hImgStd, hEqU⟩ := hSplitAff t hab_t.1 hab_t.2 b
        exact ⟨t, ht, A_sub, hSub_t, fun i hi => (hCastPull hi).1, hImgStd, hEqU⟩
      · obtain ⟨A_sub, hImgStd, hEqU⟩ := hSplitAff t hab_t.1 hab_t.2 a
        exact ⟨t, ht, A_sub, hSub_t, fun i hi => (hCastPull hi).1, hImgStd, hEqU⟩
    · simp only [hab_t, ↓reduceIte, List.mem_singleton] at ht'_in
      subst ht'_in
      refine ⟨t, ht, AffineMap.id ℝ R3, hSub_t, fun i hi => hCastPullUnsplit hi,
        by rintro _ ⟨u, hu, rfl⟩; exact hu, ?_⟩
      intro u _hu
      have hExpand' : zhStdTetEmbed K'.n (fc1iMapTet4 Fin.castSucc t) u =
          (1 - u 0 - u 1 - u 2) • Pi.single (Fin.castSucc t.1) (1 : ℝ) +
          u 0 • Pi.single (Fin.castSucc t.2.1) (1 : ℝ) +
          u 1 • Pi.single (Fin.castSucc t.2.2.1) (1 : ℝ) +
          u 2 • Pi.single (Fin.castSucc t.2.2.2) (1 : ℝ) := rfl
      rw [hExpand']
      simp only [map_add, map_smul, hSingle_cast, AffineMap.id_apply]
      rfl

  
  let σ_param : ℝ → (Fin K.n → ℝ) → (Fin (K.n + 1) → ℝ) := fun θ z =>
    Fin.lastCases (2 * θ) (fun i => z i - (if i = a ∨ i = b then θ else 0))

  have hSimpParam : ∀ (z : Fin K.n → ℝ) (θ : ℝ),
      (∀ i : Fin K.n, 0 ≤ z i) → ∑ i : Fin K.n, z i = 1 →
      0 ≤ θ → θ ≤ z a → θ ≤ z b →
      (∀ j : Fin K'.n, 0 ≤ σ_param θ z j) ∧ ∑ j : Fin K'.n, σ_param θ z j = 1 := by
    intro z θ hz_nn hz_sum hθ0 hθa hθb
    refine ⟨?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simp only [σ_param, Fin.lastCases_last]
        linarith
      · intro i
        simp only [σ_param, Fin.lastCases_castSucc]
        by_cases h : i = a ∨ i = b
        · rcases h with rfl | rfl <;> simp <;> linarith
        · simp [h, hz_nn i]
    · rw [Fin.sum_univ_castSucc]
      simp only [σ_param, Fin.lastCases_castSucc, Fin.lastCases_last,
        Finset.sum_sub_distrib, hz_sum]
      have hsplit : ∀ i : Fin K.n,
          (if i = a ∨ i = b then θ else 0) =
          (if i = a then θ else 0) + (if i = b then θ else 0) := by
        intro i
        by_cases hia : i = a
        · simp only [hia, hab, ↓reduceIte, true_or, add_zero]
        · by_cases hib : i = b
          · simp only [hib, hab.symm, ↓reduceIte, or_true, zero_add]
          · simp only [hia, hib, ↓reduceIte, or_self, add_zero]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      ring

  let mkL : ((Fin K.n → ℝ) →ₗ[ℝ] ℝ) → ((Fin K.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ)) := fun ℓ =>
    { toFun := fun w => σ_param (ℓ w) w
      map_add' := fun x y => by
        ext j
        refine Fin.lastCases ?_ ?_ j
        · simp only [σ_param, Pi.add_apply, Fin.lastCases_last, map_add]
          ring
        · intro i
          simp only [σ_param, Pi.add_apply, Fin.lastCases_castSucc, map_add]
          split_ifs <;> ring
      map_smul' := fun r x => by
        ext j
        refine Fin.lastCases ?_ ?_ j
        · simp only [σ_param, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            Fin.lastCases_last, map_smul]
          ring
        · intro i
          simp only [σ_param, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            Fin.lastCases_castSucc, map_smul]
          split_ifs <;> ring }

  let L₀ : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ) := mkL 0
  let L_le : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ) := mkL (LinearMap.proj a)
  let L_ge : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ) := mkL (LinearMap.proj b)

  have hConj5 : ∀ t ∈ K.tets,
      (¬ (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) →
        fc1iMapTet4 Fin.castSucc t ∈ K'.tets ∧
        ∃ L_u : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ),
          Set.EqOn σ_inv L_u (zhSimplexCarrier K.n (zhTetFinset t)) ∧
          σ_inv '' zhSimplexCarrier K.n (zhTetFinset t) ⊆
            zhSimplexCarrier K'.n (zhTetFinset (fc1iMapTet4 Fin.castSucc t))) ∧
      (a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t →
        ∃ L₁ L₂ : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ),
          Set.EqOn σ_inv L₁ {w ∈ zhSimplexCarrier K.n (zhTetFinset t) | w a ≤ w b} ∧
          σ_inv '' {w ∈ zhSimplexCarrier K.n (zhTetFinset t) | w a ≤ w b} ⊆
            zhSimplexCarrier K'.n (zhTetFinset (fc1iMapTet4 (fc1iRepVert a) t)) ∧
          Set.EqOn σ_inv L₂ {w ∈ zhSimplexCarrier K.n (zhTetFinset t) | w b ≤ w a} ∧
          σ_inv '' {w ∈ zhSimplexCarrier K.n (zhTetFinset t) | w b ≤ w a} ⊆
            zhSimplexCarrier K'.n (zhTetFinset (fc1iMapTet4 (fc1iRepVert b) t))) := by
    intro t ht
    refine ⟨?_, ?_⟩
    · intro hnot
      have ht'_mem : fc1iMapTet4 Fin.castSucc t ∈ K'.tets := by
        dsimp only [K']
        rw [List.mem_flatMap]
        exact ⟨t, ht, by simp [hnot]⟩
      have hEq_L0 : Set.EqOn σ_inv L₀ (zhSimplexCarrier K.n (zhTetFinset t)) := by
        intro w hw
        have hmin0 : min (w a) (w b) = 0 := by
          rcases not_and_or.mp hnot with ha_not | hb_not
          · rw [hw.2.2 a ha_not, min_eq_left (hw.1 b)]
          · rw [hw.2.2 b hb_not, min_eq_right (hw.1 a)]
        have hθ0 : max 0 (min (w a) (w b)) = 0 := by rw [hmin0, max_self]
        change σ_param (max 0 (min (w a) (w b))) w = σ_param 0 w
        rw [hθ0]
      refine ⟨ht'_mem, L₀, hEq_L0, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      rw [hEq_L0 hw]
      obtain ⟨hnn, hsum⟩ := hSimpParam w 0 hw.1 hw.2.1 le_rfl (hw.1 a) (hw.1 b)
      refine ⟨hnn, hsum, ?_⟩
      intro j
      refine Fin.lastCases ?_ ?_ j
      · intro _
        simp [L₀, mkL, σ_param]
      · intro i hj_cs
        have hi_not : i ∉ zhTetFinset t := by
          intro hi
          apply hj_cs
          rw [hMapFinset, Finset.mem_image]
          exact ⟨i, hi, rfl⟩
        simp only [L₀, mkL, σ_param, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.zero_apply, Fin.lastCases_castSucc]
        rw [hw.2.2 i hi_not]
        simp
    · rintro ⟨ha_t, hb_t⟩
      have hEq_le : Set.EqOn σ_inv L_le
          {w ∈ zhSimplexCarrier K.n (zhTetFinset t) | w a ≤ w b} := by
        rintro w ⟨hw, hle⟩
        have hθ : max 0 (min (w a) (w b)) = w a := by
          rw [min_eq_left hle, max_eq_right (hw.1 a)]
        change σ_param (max 0 (min (w a) (w b))) w = σ_param (w a) w
        rw [hθ]
      have hEq_ge : Set.EqOn σ_inv L_ge
          {w ∈ zhSimplexCarrier K.n (zhTetFinset t) | w b ≤ w a} := by
        rintro w ⟨hw, hge⟩
        have hθ : max 0 (min (w a) (w b)) = w b := by
          rw [min_eq_right hge, max_eq_right (hw.1 b)]
        change σ_param (max 0 (min (w a) (w b))) w = σ_param (w b) w
        rw [hθ]
      refine ⟨L_le, L_ge, hEq_le, ?_, hEq_ge, ?_⟩
      · rintro _ ⟨w, ⟨hw, hle⟩, rfl⟩
        rw [hEq_le ⟨hw, hle⟩]
        obtain ⟨hnn, hsum⟩ := hSimpParam w (w a) hw.1 hw.2.1 (hw.1 a) le_rfl hle
        refine ⟨hnn, hsum, ?_⟩
        intro j
        refine Fin.lastCases ?_ ?_ j
        · intro hj_last
          exfalso
          apply hj_last
          rw [hMapFinset, Finset.mem_image]
          exact ⟨a, ha_t, by simp [fc1iRepVert]⟩
        · intro i hj_cs
          simp only [L_le, mkL, σ_param, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.proj_apply, Fin.lastCases_castSucc]
          by_cases hia : i = a
          · subst hia; simp
          · have hi_not : i ∉ zhTetFinset t := by
              intro hi
              apply hj_cs
              rw [hMapFinset, Finset.mem_image]
              exact ⟨i, hi, by simp [fc1iRepVert, hia]⟩
            have hib : i ≠ b := fun h => hi_not (h ▸ hb_t)
            rw [hw.2.2 i hi_not]
            simp [hia, hib]
      · rintro _ ⟨w, ⟨hw, hge⟩, rfl⟩
        rw [hEq_ge ⟨hw, hge⟩]
        obtain ⟨hnn, hsum⟩ := hSimpParam w (w b) hw.1 hw.2.1 (hw.1 b) hge le_rfl
        refine ⟨hnn, hsum, ?_⟩
        intro j
        refine Fin.lastCases ?_ ?_ j
        · intro hj_last
          exfalso
          apply hj_last
          rw [hMapFinset, Finset.mem_image]
          exact ⟨b, hb_t, by simp [fc1iRepVert]⟩
        · intro i hj_cs
          simp only [L_ge, mkL, σ_param, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.proj_apply, Fin.lastCases_castSucc]
          by_cases hib : i = b
          · subst hib; simp
          · have hi_not : i ∉ zhTetFinset t := by
              intro hi
              apply hj_cs
              rw [hMapFinset, Finset.mem_image]
              exact ⟨i, hi, by simp [fc1iRepVert, hib]⟩
            have hia : i ≠ a := fun h => hi_not (h ▸ ha_t)
            rw [hw.2.2 i hi_not]
            simp [hia, hib]

  
  have hCont_σ : Continuous σ_inv := by
    refine continuous_pi (fun j => ?_)
    refine Fin.lastCases ?_ ?_ j
    · simp only [σ_inv, Fin.lastCases_last]
      exact continuous_const.mul
        (continuous_const.max ((continuous_apply a).min (continuous_apply b)))
    · intro i
      simp only [σ_inv, Fin.lastCases_castSucc]
      split_ifs
      · exact (continuous_apply i).sub
          (continuous_const.max ((continuous_apply a).min (continuous_apply b)))
      · exact (continuous_apply i).sub continuous_const

  have hMaps_σ : Set.MapsTo σ_inv K.carrier K'.carrier := by
    rintro w ⟨t, ht, hw⟩
    by_cases hab_t : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t
    · obtain ⟨_L₁, _L₂, _hEq_le, hSub_le, _hEq_ge, hSub_ge⟩ := (hConj5 t ht).2 hab_t
      rcases le_total (w a) (w b) with hle | hge
      · refine ⟨fc1iMapTet4 (fc1iRepVert a) t, ?_, hSub_le ⟨w, ⟨hw, hle⟩, rfl⟩⟩
        dsimp only [K']
        rw [List.mem_flatMap]
        exact ⟨t, ht, by simp [hab_t]⟩
      · refine ⟨fc1iMapTet4 (fc1iRepVert b) t, ?_, hSub_ge ⟨w, ⟨hw, hge⟩, rfl⟩⟩
        dsimp only [K']
        rw [List.mem_flatMap]
        exact ⟨t, ht, by simp [hab_t]⟩
    · obtain ⟨ht'_mem, _L₀, _hEq_0, hSub_0⟩ := (hConj5 t ht).1 hab_t
      exact ⟨fc1iMapTet4 Fin.castSucc t, ht'_mem, hSub_0 ⟨w, hw, rfl⟩⟩

  have hRight_σ : ∀ z : Fin K.n → ℝ, π (σ_inv z) = z := by
    intro z
    ext j
    rw [hπ_eval]
    simp only [σ_inv, Fin.lastCases_castSucc, Fin.lastCases_last]
    split_ifs <;> ring

  have hLeft_σ : ∀ w' ∈ K'.carrier, σ_inv (π w') = w' := by
    intro w' hw'
    have h1 : π w' ∈ K.carrier := hMaps_π hw'
    have h2 : σ_inv (π w') ∈ K'.carrier := hMaps_σ h1
    calc σ_inv (π w')
        = σ₀ (π (σ_inv (π w'))) := (hLeft₀ (σ_inv (π w')) h2).symm
      _ = σ₀ (π w') := by rw [hRight_σ (π w')]
      _ = w' := hLeft₀ w' hw'

  exact ⟨⟨hFC1', hBdryFace'⟩,
    ⟨hCont_σ.continuousOn, hMaps_π, hMaps_σ, hLeft_σ,
      fun w _ => hRight_σ w, hBdry₀⟩,
    ⟨hSingle_cast, hSingle_last⟩,
    hConj4,
    hConj5,
    ⟨hConj6_1, hConj6_2, hConj6_3⟩⟩

