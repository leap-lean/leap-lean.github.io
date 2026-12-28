import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part92
import Submission.ConwayDiagram.SharedPL.Part93

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem two_bridge_half_annulus_polygons : WindingEngineSpec →
    MeistersParabolaProp →
    ∀ (ts : List ℝ) (γ : ℝ → ℝ × ℝ),
      3 ≤ ts.length →
      (∀ h0 : 0 < ts.length, ts[0]'h0 = 0) →
      (∀ i : ℕ, ∀ hi : i + 1 < ts.length, ts[i]'(Nat.lt_of_succ_lt hi) < ts[i + 1]'hi) →
      (∀ t ∈ ts, t < 1) →
      (∀ θ : ℝ, γ (θ + 1) = γ θ) →
      (∀ θ : ℝ, 4 / 3 < max (|(γ θ).1|) (|(γ θ).2|) ∧ max (|(γ θ).1|) (|(γ θ).2|) < 5 / 3) →
      (∀ i : Fin ts.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        let t₀ := ts[i.val]'i.isLt
        let t₁ := if h : i.val + 1 < ts.length then ts[i.val + 1]'h else 1
        γ ((1 - α) * t₀ + α * t₁) = (1 - α) • γ t₀ + α • γ t₁) →
      IsSimplePoly2D (ts.map γ) →
      wRay (ts.map γ) (0, 0) = 1 →
      (∀ γ_sq1 : ℝ → ℝ × ℝ,
        (∀ θ : ℝ, γ_sq1 (θ + 1) = γ_sq1 θ) →
        (∀ θ : ℝ, max (|(γ_sq1 θ).1|) (|(γ_sq1 θ).2|) = 1) →
        IsAffineOnListSegs [5 / 8, 1 / 2, 1 / 4, 1 / 8] γ_sq1 →
        IsAffineOnListSegs [9 / 8, 1, 3 / 4, 5 / 8] γ_sq1 →
        [5 / 8, 1 / 2, 1 / 4, 1 / 8].map γ_sq1 = [(-1, 0), (-1, 1), (1, 1), (1, 0)] →
        [9 / 8, 1, 3 / 4, 5 / 8].map γ_sq1 = [(1, 0), (1, -1), (-1, -1), (-1, 0)] →
        ∃ (v_N v_S : List ℝ) (Q_N Q_S : List (ℝ × ℝ)),
          ValidTwoBridgePair [5 / 8, 1 / 2, 1 / 4, 1 / 8] [9 / 8, 1, 3 / 4, 5 / 8]
            v_N v_S Q_N Q_S γ_sq1 γ ∧
          filledPoly2D Q_N ∪ filledPoly2D Q_S ⊆ annulusSq12 ∧
          ∀ x ∈ filledPoly2D Q_N ∪ filledPoly2D Q_S,
            x ∉ polyEdgeSet2D (ts.map γ) → wRay (ts.map γ) x = 1) ∧
      (∀ γ_sq2 : ℝ → ℝ × ℝ,
        (∀ θ : ℝ, γ_sq2 (θ + 1) = γ_sq2 θ) →
        (∀ θ : ℝ, max (|(γ_sq2 θ).1|) (|(γ_sq2 θ).2|) = 2) →
        IsAffineOnListSegs [1 / 8, 1 / 4, 1 / 2, 5 / 8] γ_sq2 →
        IsAffineOnListSegs [5 / 8, 3 / 4, 1, 9 / 8] γ_sq2 →
        [1 / 8, 1 / 4, 1 / 2, 5 / 8].map γ_sq2 = [(2, 0), (2, 2), (-2, 2), (-2, 0)] →
        [5 / 8, 3 / 4, 1, 9 / 8].map γ_sq2 = [(-2, 0), (-2, -2), (2, -2), (2, 0)] →
        ∃ (u_N u_S : List ℝ) (Q_N Q_S : List (ℝ × ℝ)),
          ValidTwoBridgePair u_N u_S [1 / 8, 1 / 4, 1 / 2, 5 / 8] [5 / 8, 3 / 4, 1, 9 / 8]
            Q_N Q_S γ γ_sq2 ∧
          filledPoly2D Q_N ∪ filledPoly2D Q_S ⊆ annulusSq12 ∧
          ∀ x ∈ filledPoly2D Q_N ∪ filledPoly2D Q_S,
            x ∉ polyEdgeSet2D (ts.map γ) → wRay (ts.map γ) x = 0) :=
by
  classical
  intro hWind hMeisters ts γ hts3 hts0 hts_mono hts_lt1 hPer_γ hBand_γ hAff_γ hSimp_P hw0_P
  let P : List (ℝ × ℝ) := ts.map γ
  have hPlen3 : 3 ≤ P.length := by
    simp only [P, List.length_map]
    exact hts3

  obtain ⟨hRange_P, hPre_Ico, hInj_mod1, hGrid⟩ :=
    periodic_pa_curve_bijection_and_grid_subdiv hWind ts γ
      hts3 hts0 hts_mono hts_lt1 hPer_γ hAff_γ hSimp_P
  obtain ⟨hTwoChain,
    hChain_sq1N, hChain_sq1S, hChain_sq2N, hChain_sq2S,
    hSet_sq1N, hSet_sq1S, hSet_sq2N, hSet_sq2S,
    hSum_sq1, hSum_sq2, hSqLoop⟩ :=
    two_chain_bridge_loop_and_square_half_chains hWind

  have hEdge_band : ∀ p ∈ polyEdgeSet2D P,
      4 / 3 < max (|p.1|) (|p.2|) ∧ max (|p.1|) (|p.2|) < 5 / 3 := by
    intro p hp
    have hp_univ : p ∈ γ '' Set.univ := hRange_P.symm ▸ hp
    rcases hp_univ with ⟨θ, _, rfl⟩
    exact hBand_γ θ

  have hComp_seg : ∀ a b : ℝ × ℝ, IsCompact (segment ℝ a b) := by
    intro a b
    rw [← convexHull_pair a b]
    exact Set.Finite.isCompact_convexHull ℝ ((Set.finite_singleton b).insert a)

  have hComp_P : IsCompact (polyEdgeSet2D P) :=
    isCompact_iUnion (fun _ => hComp_seg _ _)

  obtain ⟨ε_P, tris_P, hPT_P, _⟩ := hMeisters P hSimp_P
  have h0_not_P : ((0 : ℝ), (0 : ℝ)) ∉ polyEdgeSet2D P := by
    intro hmem
    have hgt := (hEdge_band (0, 0) hmem).1
    norm_num at hgt
  have hε_P : ε_P = 1 := by
    have hor := (hPT_P.2.2.2.2.1 (0, 0) h0_not_P).2
    have hw0_P' : wRay P (0, 0) = 1 := hw0_P
    rw [hw0_P'] at hor
    rcases hor with hbad | heq
    · omega
    · exact heq.symm
  have hwP_01 : ∀ x : ℝ × ℝ, wRay P x = 0 ∨ wRay P x = 1 :=
    hPT_P.2.2.2.2.2 hε_P

  have hwP_sq43 : ∀ p ∈ closedSquare2 (4 / 3), wRay P p = 1 := by
    have hEqBall : closedSquare2 (4 / 3) = Metric.closedBall ((0 : ℝ), (0 : ℝ)) (4 / 3) := by
      ext q
      simp only [closedSquare2, Set.mem_setOf_eq, Metric.mem_closedBall,
        Prod.dist_eq, Real.dist_eq, sub_zero, max_le_iff]
    have hPre_sq : IsPreconnected (closedSquare2 (4 / 3)) := by
      rw [hEqBall]
      exact (convex_closedBall ((0 : ℝ), (0 : ℝ)) (4 / 3)).isPreconnected
    have hDisj_sq : Disjoint (closedSquare2 (4 / 3)) (polyEdgeSet2D P) := by
      rw [Set.disjoint_left]
      intro q hq hqP
      have hle : max (|q.1|) (|q.2|) ≤ 4 / 3 := max_le hq.1 hq.2
      linarith [(hEdge_band q hqP).1]
    have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ closedSquare2 (4 / 3) := by
      simp only [closedSquare2, Set.mem_setOf_eq]
      norm_num
    intro p hp
    have hEq := hWind.2.2.1 P hPlen3 (closedSquare2 (4 / 3)) hPre_sq hDisj_sq p hp (0, 0) h0_mem
    exact hEq.trans hw0_P

  have hwP_1 : wRay P (1, 0) = 1 :=
    hwP_sq43 (1, 0) (by simp only [closedSquare2, Set.mem_setOf_eq]; norm_num)
  have hwP_neg1 : wRay P (-1, 0) = 1 :=
    hwP_sq43 (-1, 0) (by simp only [closedSquare2, Set.mem_setOf_eq]; norm_num)

  have hwP_02 : wRay P (0, 2) = 0 := by
    unfold wRay
    refine List.sum_eq_zero ?_
    intro z hz
    rcases List.mem_map.mp hz with ⟨i, _, rfl⟩
    let a := P[i.val]'i.isLt
    let b := P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    have ha_mem : a ∈ P := List.getElem_mem i.isLt
    have hb_mem : b ∈ P := List.getElem_mem _
    rcases List.mem_map.mp ha_mem with ⟨ta, _, ha_eq⟩
    rcases List.mem_map.mp hb_mem with ⟨tb, _, hb_eq⟩
    have ha2_lt : a.2 < 2 := by
      have h1 : a.2 ≤ |a.2| := le_abs_self a.2
      have h2 : |a.2| ≤ max (|a.1|) (|a.2|) := le_max_right _ _
      have h3 : max (|a.1|) (|a.2|) < 5 / 3 := by
        rw [← ha_eq]
        exact (hBand_γ ta).2
      linarith
    have hb2_lt : b.2 < 2 := by
      have h1 : b.2 ≤ |b.2| := le_abs_self b.2
      have h2 : |b.2| ≤ max (|b.1|) (|b.2|) := le_max_right _ _
      have h3 : max (|b.1|) (|b.2|) < 5 / 3 := by
        rw [← hb_eq]
        exact (hBand_γ tb).2
      linarith
    change edgeCrossInt a b (0, 2) = 0
    unfold edgeCrossInt
    rw [if_neg (fun h => by dsimp only at h; linarith [h.2]),
      if_neg (fun h => by dsimp only at h; linarith [h.2])]

  have hwP_2_and_neg2 : wRay P (2, 0) = 0 ∧ wRay P (-2, 0) = 0 := by
    let E_W : Set (ℝ × ℝ) := segment ℝ (-2, 0) (-2, 2)
    let E_N : Set (ℝ × ℝ) := segment ℝ (-2, 2) (2, 2)
    let E_E : Set (ℝ × ℝ) := segment ℝ (2, 2) (2, 0)
    let S_arch : Set (ℝ × ℝ) := (E_W ∪ E_N) ∪ E_E
    have hPre_WN : IsPreconnected (E_W ∪ E_N) :=
      IsPreconnected.union (-2, 2) (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
        (convex_segment _ _).isPreconnected (convex_segment _ _).isPreconnected
    have hPre_arch : IsPreconnected S_arch :=
      IsPreconnected.union (2, 2) (Or.inr (right_mem_segment ℝ _ _)) (left_mem_segment ℝ _ _)
        hPre_WN (convex_segment _ _).isPreconnected
    have hDisj_arch : Disjoint S_arch (polyEdgeSet2D P) := by
      rw [Set.disjoint_left]
      intro q hq hqP
      have hlt53 : max (|q.1|) (|q.2|) < 5 / 3 := (hEdge_band q hqP).2
      have hge2 : (2 : ℝ) ≤ max (|q.1|) (|q.2|) := by
        rcases hq with (hW | hN) | hE
        · rcases hW with ⟨u, v, _, _, huv, hq_eq⟩
          have hq1 : q.1 = -2 := by
            rw [← hq_eq]
            simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            linarith
          have h2 : (2 : ℝ) ≤ |q.1| := by rw [hq1]; norm_num
          exact le_trans h2 (le_max_left (|q.1|) (|q.2|))
        · rcases hN with ⟨u, v, _, _, huv, hq_eq⟩
          have hq2 : q.2 = 2 := by
            rw [← hq_eq]
            simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            linarith
          have h2 : (2 : ℝ) ≤ |q.2| := by rw [hq2]; norm_num
          exact le_trans h2 (le_max_right (|q.1|) (|q.2|))
        · rcases hE with ⟨u, v, _, _, huv, hq_eq⟩
          have hq1 : q.1 = 2 := by
            rw [← hq_eq]
            simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            linarith
          have h2 : (2 : ℝ) ≤ |q.1| := by rw [hq1]; norm_num
          exact le_trans h2 (le_max_left (|q.1|) (|q.2|))
      linarith
    have h02_mem : ((0 : ℝ), (2 : ℝ)) ∈ S_arch := by
      left; right
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        norm_num
    have h20_mem : ((2 : ℝ), (0 : ℝ)) ∈ S_arch := Or.inr (right_mem_segment ℝ _ _)
    have hm20_mem : ((-2 : ℝ), (0 : ℝ)) ∈ S_arch := Or.inl (Or.inl (left_mem_segment ℝ _ _))
    exact ⟨(hWind.2.2.1 P hPlen3 S_arch hPre_arch hDisj_arch (2, 0) h20_mem (0, 2) h02_mem).trans hwP_02,
      (hWind.2.2.1 P hPlen3 S_arch hPre_arch hDisj_arch (-2, 0) hm20_mem (0, 2) h02_mem).trans hwP_02⟩

  have hSegHoriz : ∀ {a b : ℝ}, a ≤ b → ∀ p : ℝ × ℝ,
      p ∈ segment ℝ (a, (0 : ℝ)) (b, 0) ↔ a ≤ p.1 ∧ p.1 ≤ b ∧ p.2 = 0 := by
    intro a b hab p
    constructor
    · rintro ⟨u, v, hu, hv, huv, rfl⟩
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      refine ⟨?_, ?_, by ring⟩
      · calc a = (u + v) * a := by rw [huv, one_mul]
          _ = u * a + v * a := by ring
          _ ≤ u * a + v * b := add_le_add le_rfl (mul_le_mul_of_nonneg_left hab hv)
      · calc u * a + v * b
            ≤ u * b + v * b := add_le_add (mul_le_mul_of_nonneg_left hab hu) le_rfl
          _ = (u + v) * b := by ring
          _ = b := by rw [huv, one_mul]
    · rintro ⟨ha, hb, hp2⟩
      rcases lt_or_eq_of_le hab with hlt | rfl
      · have hpos : 0 < b - a := sub_pos.mpr hlt
        have hne : b - a ≠ 0 := ne_of_gt hpos
        let α : ℝ := (p.1 - a) / (b - a)
        have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr ha) (le_of_lt hpos)
        have hα1 : α ≤ 1 := (div_le_one hpos).mpr (by linarith)
        refine ⟨1 - α, α, by linarith, hα0, by ring, ?_⟩
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, α]
          field_simp [hne]
          ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          linarith
      · have hp1 : p.1 = a := le_antisymm hb ha
        refine ⟨1, 0, by norm_num, by norm_num, by norm_num, ?_⟩
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
          linarith

  have hOpenSegHoriz : ∀ {a b : ℝ}, a < b → ∀ p ∈ openSegment ℝ (a, (0 : ℝ)) (b, 0),
      a < p.1 ∧ p.1 < b ∧ p.2 = 0 := by
    intro a b hlt p hp
    rcases hp with ⟨u, v, hu, hv, huv, rfl⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine ⟨?_, ?_, by ring⟩
    · calc a = (u + v) * a := by rw [huv, one_mul]
        _ = u * a + v * a := by ring
        _ < u * a + v * b := add_lt_add_right (mul_lt_mul_of_pos_left hlt hv) (u * a)
    · calc u * a + v * b
          < u * b + v * b := add_lt_add_left (mul_lt_mul_of_pos_left hlt hu) (v * b)
        _ = (u + v) * b := by ring
        _ = b := by rw [huv, one_mul]

  have hSegInterLeft : ∀ {x y : ℝ × ℝ} {S : Set (ℝ × ℝ)},
      Disjoint (openSegment ℝ x y) S → y ∉ S → segment ℝ x y ∩ S ⊆ {x} := by
    intro x y S hDisj hy p ⟨hp_seg, hp_S⟩
    rw [← insert_endpoints_openSegment ℝ x y] at hp_seg
    rcases hp_seg with rfl | rfl | hp_open
    · rfl
    · exact absurd hp_S hy
    · exact absurd hp_S (Set.disjoint_left.mp hDisj hp_open)

  have hSegInterRight : ∀ {x y : ℝ × ℝ} {S : Set (ℝ × ℝ)},
      Disjoint (openSegment ℝ x y) S → x ∉ S → segment ℝ x y ∩ S ⊆ {y} := by
    intro x y S hDisj hx p ⟨hp_seg, hp_S⟩
    rw [← insert_endpoints_openSegment ℝ x y] at hp_seg
    rcases hp_seg with rfl | rfl | hp_open
    · exact absurd hp_S hx
    · rfl
    · exact absurd hp_S (Set.disjoint_left.mp hDisj hp_open)

  let segE : Set (ℝ × ℝ) := segment ℝ (1, 0) (2, 0)
  let segW : Set (ℝ × ℝ) := segment ℝ (-2, 0) (-1, 0)
  let K_E : Set (ℝ × ℝ) := segE ∩ polyEdgeSet2D P
  let K_W : Set (ℝ × ℝ) := segW ∩ polyEdgeSet2D P

  have hComp_KE : IsCompact K_E := (hComp_seg _ _).inter hComp_P
  have hComp_KW : IsCompact K_W := (hComp_seg _ _).inter hComp_P

  have hNe_KE : K_E.Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    have hDisj : Disjoint segE (polyEdgeSet2D P) := Set.disjoint_iff_inter_eq_empty.mpr hEmpty
    have hEq := hWind.2.2.1 P hPlen3 segE (convex_segment _ _).isPreconnected hDisj
      (1, 0) (left_mem_segment ℝ _ _) (2, 0) (right_mem_segment ℝ _ _)
    rw [hwP_1, hwP_2_and_neg2.1] at hEq
    omega

  have hNe_KW : K_W.Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    have hDisj : Disjoint segW (polyEdgeSet2D P) := Set.disjoint_iff_inter_eq_empty.mpr hEmpty
    have hEq := hWind.2.2.1 P hPlen3 segW (convex_segment _ _).isPreconnected hDisj
      (-1, 0) (right_mem_segment ℝ _ _) (-2, 0) (left_mem_segment ℝ _ _)
    rw [hwP_neg1, hwP_2_and_neg2.2] at hEq
    omega

  obtain ⟨p_mE, hp_mE, hMin_KE⟩ := hComp_KE.exists_isMinOn hNe_KE continuous_fst.continuousOn
  obtain ⟨p_pE, hp_pE, hMax_KE⟩ := hComp_KE.exists_isMaxOn hNe_KE continuous_fst.continuousOn
  obtain ⟨p_mW, hp_mW, hMax_KW⟩ := hComp_KW.exists_isMaxOn hNe_KW continuous_fst.continuousOn
  obtain ⟨p_pW, hp_pW, hMin_KW⟩ := hComp_KW.exists_isMinOn hNe_KW continuous_fst.continuousOn

  let x_mE : ℝ := p_mE.1
  let x_pE : ℝ := p_pE.1
  let x_mW : ℝ := p_mW.1
  let x_pW : ℝ := p_pW.1

  have h_KE_props : ∀ p ∈ K_E, p = (p.1, 0) ∧ 4 / 3 < p.1 ∧ p.1 < 5 / 3 := by
    intro p hp
    obtain ⟨h1, _, hp2⟩ := (hSegHoriz (by norm_num : (1 : ℝ) ≤ 2) p).mp hp.1
    have hband := hEdge_band p hp.2
    have hmax : max (|p.1|) (|p.2|) = p.1 := by
      rw [hp2, abs_zero, abs_of_pos (by linarith), max_eq_left (by linarith)]
    rw [hmax] at hband
    exact ⟨Prod.ext rfl hp2, hband.1, hband.2⟩

  have h_KW_props : ∀ p ∈ K_W, p = (p.1, 0) ∧ -(5 / 3 : ℝ) < p.1 ∧ p.1 < -(4 / 3 : ℝ) := by
    intro p hp
    obtain ⟨_, hm1, hp2⟩ := (hSegHoriz (by norm_num : (-2 : ℝ) ≤ -1) p).mp hp.1
    have hband := hEdge_band p hp.2
    have hmax : max (|p.1|) (|p.2|) = -p.1 := by
      rw [hp2, abs_zero, abs_of_neg (by linarith), max_eq_left (by linarith)]
    rw [hmax] at hband
    exact ⟨Prod.ext rfl hp2, by linarith [hband.2], by linarith [hband.1]⟩

  obtain ⟨hp_mE_eq, hx_mE_lo, hx_mE_hi⟩ := h_KE_props p_mE hp_mE
  obtain ⟨hp_pE_eq, hx_pE_lo, hx_pE_hi⟩ := h_KE_props p_pE hp_pE
  obtain ⟨hp_mW_eq, hx_mW_lo, hx_mW_hi⟩ := h_KW_props p_mW hp_mW
  obtain ⟨hp_pW_eq, hx_pW_lo, hx_pW_hi⟩ := h_KW_props p_pW hp_pW

  have hx_mE_mem : (x_mE, (0 : ℝ)) ∈ polyEdgeSet2D P := hp_mE_eq ▸ hp_mE.2
  have hx_pE_mem : (x_pE, (0 : ℝ)) ∈ polyEdgeSet2D P := hp_pE_eq ▸ hp_pE.2
  have hx_mW_mem : (x_mW, (0 : ℝ)) ∈ polyEdgeSet2D P := hp_mW_eq ▸ hp_mW.2
  have hx_pW_mem : (x_pW, (0 : ℝ)) ∈ polyEdgeSet2D P := hp_pW_eq ▸ hp_pW.2

  have hx_mE_avoid : ∀ x : ℝ, 1 ≤ x → x < x_mE → (x, (0 : ℝ)) ∉ polyEdgeSet2D P := by
    intro x hx1 hxlt hmem
    have hseg : (x, (0 : ℝ)) ∈ segE :=
      (hSegHoriz (by norm_num) (x, 0)).mpr ⟨hx1, by linarith, rfl⟩
    have hle : x_mE ≤ x := isMinOn_iff.mp hMin_KE (x, 0) ⟨hseg, hmem⟩
    linarith

  have hx_pE_avoid : ∀ x : ℝ, x_pE < x → x ≤ 2 → (x, (0 : ℝ)) ∉ polyEdgeSet2D P := by
    intro x hxgt hx2 hmem
    have hseg : (x, (0 : ℝ)) ∈ segE :=
      (hSegHoriz (by norm_num) (x, 0)).mpr ⟨by linarith, hx2, rfl⟩
    have hge : x ≤ x_pE := isMaxOn_iff.mp hMax_KE (x, 0) ⟨hseg, hmem⟩
    linarith

  have hx_mW_avoid : ∀ x : ℝ, x_mW < x → x ≤ -1 → (x, (0 : ℝ)) ∉ polyEdgeSet2D P := by
    intro x hxgt hxm1 hmem
    have hseg : (x, (0 : ℝ)) ∈ segW :=
      (hSegHoriz (by norm_num) (x, 0)).mpr ⟨by linarith, hxm1, rfl⟩
    have hge : x ≤ x_mW := isMaxOn_iff.mp hMax_KW (x, 0) ⟨hseg, hmem⟩
    linarith

  have hx_pW_avoid : ∀ x : ℝ, -2 ≤ x → x < x_pW → (x, (0 : ℝ)) ∉ polyEdgeSet2D P := by
    intro x hxm2 hxlt hmem
    have hseg : (x, (0 : ℝ)) ∈ segW :=
      (hSegHoriz (by norm_num) (x, 0)).mpr ⟨hxm2, by linarith, rfl⟩
    have hle : x_pW ≤ x := isMinOn_iff.mp hMin_KW (x, 0) ⟨hseg, hmem⟩
    linarith

  have hLiftParams : ∀ (x_E x_W : ℝ),
      (x_E, (0 : ℝ)) ∈ polyEdgeSet2D P →
      (x_W, (0 : ℝ)) ∈ polyEdgeSet2D P →
      x_W < x_E →
      ∃ t_E t_W : ℝ,
        0 ≤ t_E ∧ t_E < 1 ∧ t_E < t_W ∧ t_W < t_E + 1 ∧
        γ t_E = (x_E, 0) ∧ γ t_W = (x_W, 0) := by
    intro x_E x_W hE hW hlt_EW
    obtain ⟨t_E, ⟨htE0, htE1⟩, hγE⟩ := hPre_Ico (x_E, 0) hE
    obtain ⟨t_W0, ⟨htW0, htW1⟩, hγW0⟩ := hPre_Ico (x_W, 0) hW
    have hne : t_E ≠ t_W0 := by
      intro heq
      rw [heq, hγW0] at hγE
      have hEq1 : x_W = x_E := congrArg Prod.fst hγE
      linarith
    by_cases hlt : t_E < t_W0
    · exact ⟨t_E, t_W0, htE0, htE1, hlt, by linarith, hγE, hγW0⟩
    · have hgt : t_W0 < t_E := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      refine ⟨t_E, t_W0 + 1, htE0, htE1, by linarith, by linarith, hγE, ?_⟩
      rw [hPer_γ t_W0]
      exact hγW0

  have hArcInterEndpoints : ∀ {t_E t_W : ℝ} {p : ℝ × ℝ},
      p ∈ γ '' Set.Icc t_E t_W →
      p ∈ γ '' Set.Icc t_W (t_E + 1) →
      p = γ t_E ∨ p = γ t_W := by
    intro t_E t_W p hp1 hp2
    rcases hp1 with ⟨s₁, ⟨hs₁_lo, hs₁_hi⟩, rfl⟩
    rcases hp2 with ⟨s₂, ⟨hs₂_lo, hs₂_hi⟩, hEq⟩
    obtain ⟨k, hk⟩ := (hInj_mod1 s₂ s₁).mp hEq
    have hk_ge0_r : (0 : ℝ) ≤ (k : ℝ) := by linarith
    have hk_le1_r : (k : ℝ) ≤ (1 : ℝ) := by linarith
    have hk_ge0 : (0 : ℤ) ≤ k := by exact_mod_cast hk_ge0_r
    have hk_le1 : k ≤ 1 := by exact_mod_cast hk_le1_r
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · right
      have hs_eq : s₁ = t_W := by push_cast at hk; linarith
      rw [hs_eq]
    · left
      have hs_eq : s₁ = t_E := by push_cast at hk; linarith
      rw [hs_eq]

  have hBoxPreconn : ∀ (c : ℝ × ℝ) (r : ℝ),
      IsPreconnected {z : ℝ × ℝ | |z.1 - c.1| < r ∧ |z.2 - c.2| < r} := by
    intro c r
    have hEqBall : {z : ℝ × ℝ | |z.1 - c.1| < r ∧ |z.2 - c.2| < r} = Metric.ball c r := by
      ext z
      simp only [Set.mem_setOf_eq, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff]
    rw [hEqBall]
    exact (convex_ball c r).isPreconnected

  constructor
  · 
    intro γ_sq1 hPer_sq1 hMax_sq1 hAff_sq1_N hAff_sq1_S hMap_sq1_N hMap_sq1_S
    obtain ⟨t_mE, t_mW, ht_mE0, ht_mE1, ht_mEW, ht_mW_hi, hγ_mE, hγ_mW⟩ :=
      hLiftParams x_mE x_mW hx_mE_mem hx_mW_mem (by linarith)
    obtain ⟨hAsc_vN, hAsc_vS, _, _, hEnd_vN, hEnd_vS,
      hAff_vN, hAff_vS, _, _,
      hOpen_vN, hOpen_vS, _, _,
      hSet_vN, hSet_vS, _, _,
      hCross_vNS, _⟩ := hGrid t_mE t_mW ht_mE0 ht_mE1 ht_mEW ht_mW_hi

    let u_N : List ℝ := [5 / 8, 1 / 2, 1 / 4, 1 / 8]
    let u_S : List ℝ := [9 / 8, 1, 3 / 4, 5 / 8]
    let v_N : List ℝ := tbpGridPts ts t_mE t_mW
    let v_S : List ℝ := tbpGridPts ts t_mW (t_mE + 1)
    let A_N : List (ℝ × ℝ) := [(-1, 0), (-1, 1), (1, 1), (1, 0)]
    let A_S : List (ℝ × ℝ) := [(1, 0), (1, -1), (-1, -1), (-1, 0)]
    let B_N : List (ℝ × ℝ) := v_N.map γ
    let B_S : List (ℝ × ℝ) := v_S.map γ
    let Q_N : List (ℝ × ℝ) := (u_N.map γ_sq1) ++ B_N
    let Q_S : List (ℝ × ℝ) := (u_S.map γ_sq1) ++ B_S
    let S_bot : Set (ℝ × ℝ) := segment ℝ (1, 0) (x_mE, 0)
    let S_top : Set (ℝ × ℝ) := segment ℝ (-1, 0) (x_mW, 0)

    have hQN_eq : Q_N = A_N ++ B_N := by
      dsimp only [Q_N, u_N, A_N]
      rw [hMap_sq1_N]
    have hQS_eq : Q_S = A_S ++ B_S := by
      dsimp only [Q_S, u_S, A_S]
      rw [hMap_sq1_S]

    have hDesc_uN : IsStrictlyDescList u_N := by
      refine ⟨by simp [u_N], fun i hi => ?_⟩
      simp only [u_N, List.length_cons, List.length_nil] at hi
      match i with
      | 0 => norm_num [u_N]
      | 1 => norm_num [u_N]
      | 2 => norm_num [u_N]
      | n + 3 => omega

    have hDesc_uS : IsStrictlyDescList u_S := by
      refine ⟨by simp [u_S], fun i hi => ?_⟩
      simp only [u_S, List.length_cons, List.length_nil] at hi
      match i with
      | 0 => norm_num [u_S]
      | 1 => norm_num [u_S]
      | 2 => norm_num [u_S]
      | n + 3 => omega

    have hMap_sq1_N_pts : γ_sq1 (5 / 8) = (-1, 0) ∧ γ_sq1 (1 / 8) = (1, 0) := by
      have h := hMap_sq1_N
      simp only [List.map_cons, List.map_nil, List.cons.injEq] at h
      exact ⟨h.1, h.2.2.2.1⟩

    have hMap_sq1_S_0 : γ_sq1 (9 / 8) = (1, 0) := by
      have h := hMap_sq1_S
      simp only [List.map_cons, List.map_nil, List.cons.injEq] at h
      exact h.1

    have hvN_len2 : 2 ≤ v_N.length := hAsc_vN.1
    have hvS_len2 : 2 ≤ v_S.length := hAsc_vS.1
    have hvN_pos : 0 < (tbpGridPts ts t_mE t_mW).length := lt_of_lt_of_le (by decide) hAsc_vN.1
    have hvS_pos : 0 < (tbpGridPts ts t_mW (t_mE + 1)).length :=
      lt_of_lt_of_le (by decide) hAsc_vS.1
    have hvN_0 : v_N[0]'hvN_pos = t_mE :=
      (hEnd_vN hvN_pos (Nat.sub_lt hvN_pos Nat.zero_lt_one)).1
    have hvN_L : v_N[v_N.length - 1]'(Nat.sub_lt hvN_pos Nat.zero_lt_one) = t_mW :=
      (hEnd_vN hvN_pos (Nat.sub_lt hvN_pos Nat.zero_lt_one)).2
    have hvS_0 : v_S[0]'hvS_pos = t_mW :=
      (hEnd_vS hvS_pos (Nat.sub_lt hvS_pos Nat.zero_lt_one)).1
    have hvS_L : v_S[v_S.length - 1]'(Nat.sub_lt hvS_pos Nat.zero_lt_one) = t_mE + 1 :=
      (hEnd_vS hvS_pos (Nat.sub_lt hvS_pos Nat.zero_lt_one)).2
    have hγ_mE1 : γ (t_mE + 1) = (x_mE, 0) := (hPer_γ t_mE).trans hγ_mE

    have hDisj_Sbot_Stop : Disjoint S_bot S_top := by
      rw [Set.disjoint_left]
      intro p hp_bot hp_top
      have h1 : 1 ≤ p.1 := ((hSegHoriz (by linarith) p).mp hp_bot).1
      have htop' : p ∈ segment ℝ (x_mW, 0) (-1, 0) := by
        dsimp only [S_top] at hp_top
        rwa [segment_symm ℝ] at hp_top
      have hm1 : p.1 ≤ -1 := ((hSegHoriz (by linarith) p).mp htop').2.1
      linarith

    have hDisj_open_bot :
        Disjoint (openSegment ℝ ((1 : ℝ), (0 : ℝ)) (x_mE, 0))
          (γ_sq1 '' Set.univ ∪ γ '' Set.univ) := by
      rw [Set.disjoint_left]
      intro p hp hmem
      obtain ⟨hp1_gt, hp1_lt, hp2_eq⟩ := hOpenSegHoriz (by linarith : (1 : ℝ) < x_mE) p hp
      rcases hmem with ⟨θ, _, hEq⟩ | hp_γ
      · have hmax1 := hMax_sq1 θ
        rw [hEq, hp2_eq, abs_zero, abs_of_pos (by linarith), max_eq_left (by linarith)] at hmax1
        linarith
      · rw [hRange_P] at hp_γ
        have hp_eq : p = (p.1, 0) := Prod.ext rfl hp2_eq
        rw [hp_eq] at hp_γ
        exact hx_mE_avoid p.1 (by linarith) hp1_lt hp_γ

    have hDisj_open_top :
        Disjoint (openSegment ℝ ((-1 : ℝ), (0 : ℝ)) (x_mW, 0))
          (γ_sq1 '' Set.univ ∪ γ '' Set.univ) := by
      rw [Set.disjoint_left]
      intro p hp hmem
      have hp' : p ∈ openSegment ℝ (x_mW, 0) (-1, 0) := by
        rwa [openSegment_symm ℝ] at hp
      obtain ⟨hp1_gt, hp1_lt, hp2_eq⟩ := hOpenSegHoriz (by linarith : x_mW < -1) p hp'
      rcases hmem with ⟨θ, _, hEq⟩ | hp_γ
      · have hmax1 := hMax_sq1 θ
        rw [hEq, hp2_eq, abs_zero, abs_of_neg (by linarith), max_eq_left (by linarith)] at hmax1
        linarith
      · rw [hRange_P] at hp_γ
        have hp_eq : p = (p.1, 0) := Prod.ext rfl hp2_eq
        rw [hp_eq] at hp_γ
        exact hx_mW_avoid p.1 hp1_gt (by linarith) hp_γ

    have hDisj_bot_max1 :
        Disjoint (openSegment ℝ ((1 : ℝ), (0 : ℝ)) (x_mE, 0))
          {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1} := by
      rw [Set.disjoint_left]
      intro p hp hmax1
      obtain ⟨hp1_gt, _, hp2_eq⟩ := hOpenSegHoriz (by linarith : (1 : ℝ) < x_mE) p hp
      change max (|p.1|) (|p.2|) = 1 at hmax1
      rw [hp2_eq, abs_zero, abs_of_pos (by linarith), max_eq_left (by linarith)] at hmax1
      linarith

    have hDisj_top_max1 :
        Disjoint (openSegment ℝ ((-1 : ℝ), (0 : ℝ)) (x_mW, 0))
          {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1} := by
      rw [Set.disjoint_left]
      intro p hp hmax1
      have hp' : p ∈ openSegment ℝ (x_mW, 0) (-1, 0) := by
        rwa [openSegment_symm ℝ] at hp
      obtain ⟨_, hp1_lt, hp2_eq⟩ := hOpenSegHoriz (by linarith : x_mW < -1) p hp'
      change max (|p.1|) (|p.2|) = 1 at hmax1
      rw [hp2_eq, abs_zero, abs_of_neg (by linarith), max_eq_left (by linarith)] at hmax1
      linarith

    have hSub_AN : openChainSet2D A_N ⊆ {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1} := by
      intro p hp; rw [hSet_sq1N] at hp; exact hp.1
    have hSub_AS : openChainSet2D A_S ⊆ {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1} := by
      intro p hp; rw [hSet_sq1S] at hp; exact hp.1
    have hSub_BN : openChainSet2D B_N ⊆ γ '' Set.univ := by
      dsimp only [B_N]; rw [hSet_vN]; exact Set.image_mono (Set.subset_univ _)
    have hSub_BS : openChainSet2D B_S ⊆ γ '' Set.univ := by
      dsimp only [B_S]; rw [hSet_vS]; exact Set.image_mono (Set.subset_univ _)

    have hDisj_A_γ : ∀ {S_A : Set (ℝ × ℝ)},
        S_A ⊆ {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1} →
        Disjoint S_A (γ '' Set.univ) := by
      intro S_A hSub
      rw [Set.disjoint_left]
      rintro p hpA ⟨θ, _, rfl⟩
      have h1 : max (|(γ θ).1|) (|(γ θ).2|) = 1 := hSub hpA
      linarith [(hBand_γ θ).1]

    have hBN_0 : B_N[0]'(by simp [B_N]; omega) = (x_mE, 0) := by
      simp only [B_N, List.getElem_map, hvN_0, hγ_mE]
    have hBN_L : B_N[B_N.length - 1]'(by simp [B_N]; omega) = (x_mW, 0) := by
      simp only [B_N, List.length_map, List.getElem_map, hvN_L, hγ_mW]
    have hBS_0 : B_S[0]'(by simp [B_S]; omega) = (x_mW, 0) := by
      simp only [B_S, List.getElem_map, hvS_0, hγ_mW]
    have hBS_L : B_S[B_S.length - 1]'(by simp [B_S]; omega) = (x_mE, 0) := by
      simp only [B_S, List.length_map, List.getElem_map, hvS_L, hγ_mE1]

    have hNotIn_max1 : ∀ {x : ℝ}, 1 < |x| →
        (x, (0 : ℝ)) ∉ {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1} := by
      intro x hx hmem
      change max (|x|) (|(0 : ℝ)|) = 1 at hmem
      rw [abs_zero, max_eq_left (abs_nonneg x)] at hmem
      linarith

    have hNotIn_γ : ∀ {x : ℝ}, |x| ≤ 1 → (x, (0 : ℝ)) ∉ γ '' Set.univ := by
      rintro x hx ⟨θ, _, hEq⟩
      have hgt := (hBand_γ θ).1
      rw [hEq] at hgt
      change 4 / 3 < max (|x|) (|(0 : ℝ)|) at hgt
      rw [abs_zero, max_eq_left (abs_nonneg x)] at hgt
      linarith

    have hLoop_QN := hTwoChain A_N B_N hChain_sq1N hOpen_vN
      ((hDisj_A_γ hSub_AN).mono_right hSub_BN)
      (by
        intro ha0 haL hb0 hbL
        have ha0_eq : A_N[0]'ha0 = (-1, 0) := rfl
        have haL_eq : A_N[A_N.length - 1]'haL = (1, 0) := rfl
        have hb0_eq : B_N[0]'hb0 = (x_mE, 0) := hBN_0
        have hbL_eq : B_N[B_N.length - 1]'hbL = (x_mW, 0) := hBN_L
        dsimp only
        rw [ha0_eq, haL_eq, hb0_eq, hbL_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [segment_symm ℝ (x_mW, 0) (-1, 0)]
          exact hDisj_Sbot_Stop
        · exact hSegInterLeft (hDisj_bot_max1.mono_right hSub_AN)
            (fun h => hNotIn_max1 (by rw [abs_of_pos (by linarith)]; linarith) (hSub_AN h))
        · exact hSegInterRight
            (hDisj_open_bot.mono_right (Set.Subset.trans hSub_BN Set.subset_union_right))
            (fun h => hNotIn_γ (by norm_num) (hSub_BN h))
        · exact hSegInterRight
            (by rw [openSegment_symm ℝ]; exact hDisj_top_max1.mono_right hSub_AN)
            (fun h => hNotIn_max1 (by rw [abs_of_neg (by linarith)]; linarith) (hSub_AN h))
        · exact hSegInterLeft
            (by
              rw [openSegment_symm ℝ]
              exact hDisj_open_top.mono_right (Set.Subset.trans hSub_BN Set.subset_union_right))
            (fun h => hNotIn_γ (by norm_num) (hSub_BN h)))

    have hLoop_QS := hTwoChain A_S B_S hChain_sq1S hOpen_vS
      ((hDisj_A_γ hSub_AS).mono_right hSub_BS)
      (by
        intro ha0 haL hb0 hbL
        have ha0_eq : A_S[0]'ha0 = (1, 0) := rfl
        have haL_eq : A_S[A_S.length - 1]'haL = (-1, 0) := rfl
        have hb0_eq : B_S[0]'hb0 = (x_mW, 0) := hBS_0
        have hbL_eq : B_S[B_S.length - 1]'hbL = (x_mE, 0) := hBS_L
        dsimp only
        rw [ha0_eq, haL_eq, hb0_eq, hbL_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [segment_symm ℝ (x_mE, 0) (1, 0)]
          exact hDisj_Sbot_Stop.symm
        · exact hSegInterLeft (hDisj_top_max1.mono_right hSub_AS)
            (fun h => hNotIn_max1 (by rw [abs_of_neg (by linarith)]; linarith) (hSub_AS h))
        · exact hSegInterRight
            (hDisj_open_top.mono_right (Set.Subset.trans hSub_BS Set.subset_union_right))
            (fun h => hNotIn_γ (by norm_num) (hSub_BS h))
        · exact hSegInterRight
            (by rw [openSegment_symm ℝ]; exact hDisj_bot_max1.mono_right hSub_AS)
            (fun h => hNotIn_max1 (by rw [abs_of_pos (by linarith)]; linarith) (hSub_AS h))
        · exact hSegInterLeft
            (by
              rw [openSegment_symm ℝ]
              exact hDisj_open_bot.mono_right (Set.Subset.trans hSub_BS Set.subset_union_right))
            (fun h => hNotIn_γ (by norm_num) (hSub_BS h)))

    have hSimp_QN : IsSimplePoly2D Q_N := hQN_eq.symm ▸ hLoop_QN.1
    have hSimp_QS : IsSimplePoly2D Q_S := hQS_eq.symm ▸ hLoop_QS.1

    have hQN_unpack := hLoop_QN.2 (by simp [A_N]) (by simp [A_N])
      (by simp [B_N]; omega) (by simp [B_N]; omega)
    have hQS_unpack := hLoop_QS.2 (by simp [A_S]) (by simp [A_S])
      (by simp [B_S]; omega) (by simp [B_S]; omega)

    have hEdge_QN :
        polyEdgeSet2D Q_N = openChainSet2D A_N ∪ S_bot ∪ openChainSet2D B_N ∪ S_top := by
      rw [hQN_eq, hQN_unpack.1]
      have ha0 : A_N[0]'(by simp [A_N]) = (-1, 0) := rfl
      have haL : A_N[A_N.length - 1]'(by simp [A_N]) = (1, 0) := rfl
      rw [ha0, haL, hBN_0, hBN_L, segment_symm ℝ (x_mW, 0) (-1, 0)]

    have hEdge_QS :
        polyEdgeSet2D Q_S = openChainSet2D A_S ∪ S_top ∪ openChainSet2D B_S ∪ S_bot := by
      rw [hQS_eq, hQS_unpack.1]
      have ha0 : A_S[0]'(by simp [A_S]) = (1, 0) := rfl
      have haL : A_S[A_S.length - 1]'(by simp [A_S]) = (-1, 0) := rfl
      rw [ha0, haL, hBS_0, hBS_L, segment_symm ℝ (x_mE, 0) (1, 0)]

    have hwRay_sum1 : ∀ x : ℝ × ℝ,
        wRay Q_N x + wRay Q_S x = wRay P x - wRay (squareLoop2D 1) x := by
      intro x
      have hwN := hQN_unpack.2 x
      have hwS := hQS_unpack.2 x
      have ha0N : A_N[0]'(by simp [A_N]) = (-1, 0) := rfl
      have haLN : A_N[A_N.length - 1]'(by simp [A_N]) = (1, 0) := rfl
      have ha0S : A_S[0]'(by simp [A_S]) = (1, 0) := rfl
      have haLS : A_S[A_S.length - 1]'(by simp [A_S]) = (-1, 0) := rfl
      rw [ha0N, haLN, hBN_0, hBN_L] at hwN
      rw [ha0S, haLS, hBS_0, hBS_L] at hwS
      rw [hQN_eq, hQS_eq, hwN, hwS]
      have hb1 : edgeCrossInt (x_mE, 0) (1, 0) x = -edgeCrossInt (1, 0) (x_mE, 0) x :=
        hWind.1 (1, 0) (x_mE, 0) x
      have hb2 : edgeCrossInt (-1, 0) (x_mW, 0) x = -edgeCrossInt (x_mW, 0) (-1, 0) x :=
        hWind.1 (x_mW, 0) (-1, 0) x
      have hA := hSum_sq1 x
      have hB := hCross_vNS x
      dsimp only [A_N, A_S, B_N, B_S, v_N, v_S, P] at *
      linarith

    have hEdge_inter1 : polyEdgeSet2D Q_N ∩ polyEdgeSet2D Q_S ⊆ S_bot ∪ S_top := by
      rintro p ⟨hpN, hpS⟩
      rw [hEdge_QN] at hpN
      rw [hEdge_QS] at hpS
      rcases hpN with ((hpAN | hpBot) | hpBN) | hpTop
      · rcases hpS with ((hpAS | hpTop) | hpBS) | hpBot
        · rw [hSet_sq1N] at hpAN
          rw [hSet_sq1S] at hpAS
          have hp2 : p.2 = 0 := le_antisymm hpAS.2 hpAN.2
          have hp1_abs : |p.1| = 1 := by
            have hm := hpAN.1
            rw [hp2, abs_zero, max_eq_left (abs_nonneg p.1)] at hm
            exact hm
          rcases le_or_gt 0 p.1 with hnonneg | hneg
          · have hp1 : p.1 = 1 := by linarith [abs_of_nonneg hnonneg]
            have hp_eq : p = (1, 0) := Prod.ext hp1 hp2
            rw [hp_eq]
            exact Or.inl (left_mem_segment ℝ _ _)
          · have hp1 : p.1 = -1 := by linarith [abs_of_neg hneg]
            have hp_eq : p = (-1, 0) := Prod.ext hp1 hp2
            rw [hp_eq]
            exact Or.inr (left_mem_segment ℝ _ _)
        · exact Or.inr hpTop
        · exact False.elim (Set.disjoint_left.mp (hDisj_A_γ hSub_AN) hpAN (hSub_BS hpBS))
        · exact Or.inl hpBot
      · exact Or.inl hpBot
      · rcases hpS with ((hpAS | hpTop) | hpBS) | hpBot
        · exact False.elim (Set.disjoint_left.mp (hDisj_A_γ hSub_AS) hpAS (hSub_BN hpBN))
        · exact Or.inr hpTop
        · dsimp only [B_N] at hpBN
          dsimp only [B_S] at hpBS
          rw [hSet_vN] at hpBN
          rw [hSet_vS] at hpBS
          rcases hArcInterEndpoints hpBN hpBS with hE | hW
          · rw [hE, hγ_mE]
            exact Or.inl (right_mem_segment ℝ _ _)
          · rw [hW, hγ_mW]
            exact Or.inr (right_mem_segment ℝ _ _)
        · exact Or.inl hpBot
      · exact Or.inr hpTop

    have hVerts_QN : ∀ v ∈ Q_N, v ∈ closedSquare2 2 := by
      intro v hv
      rw [hQN_eq] at hv
      rcases List.mem_append.mp hv with hvA | hvB
      · simp only [A_N, List.mem_cons, List.not_mem_nil, or_false] at hvA
        rcases hvA with rfl | rfl | rfl | rfl <;>
          simp only [closedSquare2, Set.mem_setOf_eq] <;> norm_num
      · rcases List.mem_map.mp hvB with ⟨t, _, rfl⟩
        have hb := (hBand_γ t).2
        exact ⟨le_trans (le_max_left _ _) (by linarith),
          le_trans (le_max_right _ _) (by linarith)⟩

    have hVerts_QS : ∀ v ∈ Q_S, v ∈ closedSquare2 2 := by
      intro v hv
      rw [hQS_eq] at hv
      rcases List.mem_append.mp hv with hvA | hvB
      · simp only [A_S, List.mem_cons, List.not_mem_nil, or_false] at hvA
        rcases hvA with rfl | rfl | rfl | rfl <;>
          simp only [closedSquare2, Set.mem_setOf_eq] <;> norm_num
      · rcases List.mem_map.mp hvB with ⟨t, _, rfl⟩
        have hb := (hBand_γ t).2
        exact ⟨le_trans (le_max_left _ _) (by linarith),
          le_trans (le_max_right _ _) (by linarith)⟩

    have hEdges_ge1 : ∀ p ∈ polyEdgeSet2D Q_N ∪ polyEdgeSet2D Q_S,
        1 ≤ max (|p.1|) (|p.2|) := by
      have hBot1 : ∀ p ∈ S_bot, 1 ≤ max (|p.1|) (|p.2|) := by
        intro p hp
        have h1 : 1 ≤ p.1 := ((hSegHoriz (by linarith) p).mp hp).1
        exact le_trans (by linarith [le_abs_self p.1]) (le_max_left _ _)
      have hTop1 : ∀ p ∈ S_top, 1 ≤ max (|p.1|) (|p.2|) := by
        intro p hp
        have hp' : p ∈ segment ℝ (x_mW, 0) (-1, 0) := by
          dsimp only [S_top] at hp
          rwa [segment_symm ℝ] at hp
        have hm1 : p.1 ≤ -1 := ((hSegHoriz (by linarith) p).mp hp').2.1
        exact le_trans (by linarith [neg_le_abs p.1]) (le_max_left _ _)
      rintro p (hpN | hpS)
      · rw [hEdge_QN] at hpN
        rcases hpN with ((hpA | hpB0) | hpBN) | hpT0
        · have hm : max (|p.1|) (|p.2|) = 1 := hSub_AN hpA
          linarith
        · exact hBot1 p hpB0
        · rcases hSub_BN hpBN with ⟨θ, _, rfl⟩
          linarith [(hBand_γ θ).1]
        · exact hTop1 p hpT0
      · rw [hEdge_QS] at hpS
        rcases hpS with ((hpA | hpT0) | hpBS) | hpB0
        · have hm : max (|p.1|) (|p.2|) = 1 := hSub_AS hpA
          linarith
        · exact hTop1 p hpT0
        · rcases hSub_BS hpBS with ⟨θ, _, rfl⟩
          linarith [(hBand_γ θ).1]
        · exact hBot1 p hpB0

    have hQN_len_ge : 6 ≤ Q_N.length := by
      dsimp only [Q_N, u_N, B_N]
      simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
      omega
    have hQS_len_ge : 6 ≤ Q_S.length := by
      dsimp only [Q_S, u_S, B_S]
      simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
      omega

    let i_N : Fin Q_N.length := ⟨3, by omega⟩
    let i_S : Fin Q_S.length := ⟨Q_S.length - 1, by omega⟩

    have hQN_iN : Q_N[i_N.val]'i_N.isLt = (1, 0) := by
      dsimp only [Q_N, i_N]
      rw [List.getElem_append_left (by simp [u_N])]
      simp only [u_N, List.getElem_map, List.getElem_cons_succ, List.getElem_cons_zero]
      exact hMap_sq1_N_pts.2

    have hQN_iN1 :
        Q_N[(i_N.val + 1) % Q_N.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_N.isLt)) =
          (x_mE, 0) := by
      have hmod : (i_N.val + 1) % Q_N.length = 4 :=
        Nat.mod_eq_of_lt (by dsimp only [i_N]; omega)
      simp only [hmod]
      dsimp only [Q_N]
      rw [List.getElem_append_right (by simp [u_N])]
      have hsub : 4 - (u_N.map γ_sq1).length = 0 := by simp [u_N]
      simp only [hsub, hBN_0]

    have hQS_iS : Q_S[i_S.val]'i_S.isLt = (x_mE, 0) := by
      dsimp only [Q_S, i_S]
      have hge4 : (u_S.map γ_sq1).length ≤ ((u_S.map γ_sq1) ++ B_S).length - 1 := by
        simp only [u_S, B_S, List.length_append, List.length_map, List.length_cons, List.length_nil]
        omega
      rw [List.getElem_append_right hge4]
      have hidx : ((u_S.map γ_sq1) ++ B_S).length - 1 - (u_S.map γ_sq1).length = B_S.length - 1 := by
        simp only [u_S, List.length_append, List.length_map, List.length_cons, List.length_nil]
        omega
      simp only [hidx, hBS_L]

    have hQS_iS1 :
        Q_S[(i_S.val + 1) % Q_S.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_S.isLt)) =
          (1, 0) := by
      have hadd : i_S.val + 1 = Q_S.length := by dsimp only [i_S]; omega
      simp only [hadd, Nat.mod_self]
      dsimp only [Q_S]
      rw [List.getElem_append_left (by simp [u_S])]
      simp only [u_S, List.getElem_map, List.getElem_cons_zero]
      exact hMap_sq1_S_0

    have hMid_nbhd1 :
        let a := Q_N[i_N.val]'i_N.isLt
        let b := Q_N[(i_N.val + 1) % Q_N.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_N.isLt))
        let mid := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
        ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ z : ℝ × ℝ,
          |z.1 - mid.1| < r₀ → |z.2 - mid.2| < r₀ → wRay Q_N z + wRay Q_S z = 1 := by
      dsimp only
      rw [hQN_iN, hQN_iN1]
      let mid : ℝ × ℝ := (1 / 2 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (1 / 2 : ℝ) • (x_mE, 0)
      have hmid1 : mid.1 = (1 + x_mE) / 2 := by
        simp only [mid, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
      have hmid2 : mid.2 = 0 := by
        simp only [mid, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
      have hmid_eq : mid = (mid.1, 0) := Prod.ext rfl hmid2
      have hSeg_mid_disj : Disjoint (segment ℝ (1, 0) mid) (polyEdgeSet2D P) := by
        rw [Set.disjoint_left]
        intro q hq hqP
        rw [hmid_eq] at hq
        obtain ⟨hq1_lo, hq1_hi, hq2⟩ := (hSegHoriz (by linarith) q).mp hq
        have hq_eq : q = (q.1, 0) := Prod.ext rfl hq2
        rw [hq_eq] at hqP
        exact hx_mE_avoid q.1 hq1_lo (by linarith) hqP
      have hwP_mid : wRay P mid = 1 :=
        (hWind.2.2.1 P hPlen3 (segment ℝ (1, 0) mid) (convex_segment _ _).isPreconnected
          hSeg_mid_disj mid (right_mem_segment ℝ _ _) (1, 0) (left_mem_segment ℝ _ _)).trans hwP_1
      have hmid_not_P : mid ∉ polyEdgeSet2D P :=
        Set.disjoint_left.mp hSeg_mid_disj (right_mem_segment ℝ _ _)
      obtain ⟨ε_m, hε_m, hBall_m⟩ :=
        Metric.isOpen_iff.mp hComp_P.isClosed.isOpen_compl mid hmid_not_P
      let r₀ : ℝ := min ε_m ((mid.1 - 1) / 2)
      have hr₀_pos : 0 < r₀ := lt_min hε_m (by linarith)
      have hr₀_le1 : r₀ ≤ ε_m := min_le_left _ _
      have hr₀_le2 : r₀ ≤ (mid.1 - 1) / 2 := min_le_right _ _
      let B₀ : Set (ℝ × ℝ) := {z : ℝ × ℝ | |z.1 - mid.1| < r₀ ∧ |z.2 - mid.2| < r₀}
      have hDisj_B0 : Disjoint B₀ (polyEdgeSet2D P) := by
        rw [Set.disjoint_left]
        intro z hz
        have hdist : dist z mid < ε_m := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          exact lt_of_lt_of_le (max_lt hz.1 hz.2) hr₀_le1
        exact hBall_m hdist
      have hmid_in_B0 : mid ∈ B₀ := by
        simp only [B₀, Set.mem_setOf_eq, sub_self, abs_zero]
        exact ⟨hr₀_pos, hr₀_pos⟩
      refine ⟨r₀, hr₀_pos, ?_⟩
      intro z hz1 hz2
      have hwP_z : wRay P z = 1 :=
        (hWind.2.2.1 P hPlen3 B₀ (hBoxPreconn mid r₀) hDisj_B0
          z ⟨hz1, hz2⟩ mid hmid_in_B0).trans hwP_mid
      have hz1_gt1 : 1 < z.1 := by
        have hlo := (abs_lt.mp hz1).1
        linarith
      have hmax_gt1 : 1 < max (|z.1|) (|z.2|) :=
        lt_of_lt_of_le (by linarith [le_abs_self z.1]) (le_max_left _ _)
      have hwSq1_z : wRay (squareLoop2D 1) z = 0 :=
        (hSqLoop 1 (by norm_num) z).2.1 hmax_gt1
      rw [hwRay_sum1 z, hwP_z, hwSq1_z]
      norm_num

    obtain ⟨hy_N, hy_S, hFillInter1, hSubAnn1, hwRay_col1⟩ :=
      half_annulus_pair_triangulation_and_winding hWind hMeisters
        P Q_N Q_S S_bot S_top i_N i_S 1
        hPlen3 hSimp_QN hSimp_QS hEdge_inter1 hVerts_QN hVerts_QS hEdges_ge1
        (hQS_iS.trans hQN_iN1.symm)
        (hQS_iS1.trans hQN_iN.symm)
        hMid_nbhd1
        (fun x => by
          rw [hwRay_sum1 x]
          rcases hwP_01 x with h0 | h1 <;>
            rcases (hSqLoop 1 (by norm_num) x).1 with hs0 | hs1 <;> omega)
        (fun x hx => by
          rw [hwRay_sum1 x, (hSqLoop 1 (by norm_num) x).2.2 hx]
          have hx_sq : x ∈ closedSquare2 (4 / 3) :=
            ⟨by linarith [le_max_left (|x.1|) (|x.2|)],
              by linarith [le_max_right (|x.1|) (|x.2|)]⟩
          rw [hwP_sq43 x hx_sq]
          norm_num)
        (fun y hy => by
          rw [hwRay_sum1 y] at hy
          rcases hwP_01 y with h0 | h1 <;>
            rcases (hSqLoop 1 (by norm_num) y).1 with hs0 | hs1 <;> omega)

    refine ⟨v_N, v_S, Q_N, Q_S, ?_, hSubAnn1, hwRay_col1⟩
    refine ⟨hDesc_uN, hDesc_uS, hAsc_vN, hAsc_vS,
      fun θ => ⟨hPer_sq1 θ, hPer_γ θ⟩,
      hAff_sq1_N, hAff_sq1_S, hAff_vN, hAff_vS,
      rfl, rfl, hSimp_QN, hSimp_QS, hy_N, hy_S, ?_⟩
    intro huN0 huNL huS0 huSL hvN0 hvNL hvS0 hvSL
    have hu_bot_eq : u_N[u_N.length - 1]'huNL = 1 / 8 := rfl
    have hu_top_eq : u_N[0]'huN0 = 5 / 8 := rfl
    have huS_L_eq : u_S[u_S.length - 1]'huSL = 5 / 8 := rfl
    have huS_0_eq : u_S[0]'huS0 = 9 / 8 := rfl
    have hv_bot_eq : v_N[0]'hvN0 = t_mE := hvN_0
    have hv_top_eq : v_N[v_N.length - 1]'hvNL = t_mW := hvN_L
    dsimp only
    rw [hu_bot_eq, hu_top_eq, huS_L_eq, huS_0_eq, hv_bot_eq, hv_top_eq, hvS_0, hvS_L,
      hMap_sq1_N_pts.2, hMap_sq1_N_pts.1, hγ_mE, hγ_mW]
    exact ⟨by norm_num, by norm_num, rfl, by norm_num, ht_mE0, ht_mE1, rfl, rfl,
      hDisj_Sbot_Stop, hDisj_open_bot, hDisj_open_top, hFillInter1⟩

  · 
    intro γ_sq2 hPer_sq2 hMax_sq2 hAff_sq2_N hAff_sq2_S hMap_sq2_N hMap_sq2_S
    obtain ⟨t_pE, t_pW, ht_pE0, ht_pE1, ht_pEW, ht_pW_hi, hγ_pE, hγ_pW⟩ :=
      hLiftParams x_pE x_pW hx_pE_mem hx_pW_mem (by linarith)
    obtain ⟨hAsc_ptsN, hAsc_ptsS, hDesc_uN, hDesc_uS, hEnd_ptsN, hEnd_ptsS,
      _, _, hAff_uN, hAff_uS,
      _, _, hOpen_uN, hOpen_uS,
      _, _, hSet_uN, hSet_uS,
      _, hCross_uNS⟩ := hGrid t_pE t_pW ht_pE0 ht_pE1 ht_pEW ht_pW_hi

    let pts_N : List ℝ := tbpGridPts ts t_pE t_pW
    let pts_S : List ℝ := tbpGridPts ts t_pW (t_pE + 1)
    let u_N : List ℝ := pts_N.reverse
    let u_S : List ℝ := pts_S.reverse
    let v_N : List ℝ := [1 / 8, 1 / 4, 1 / 2, 5 / 8]
    let v_S : List ℝ := [5 / 8, 3 / 4, 1, 9 / 8]
    let A_N : List (ℝ × ℝ) := u_N.map γ
    let A_S : List (ℝ × ℝ) := u_S.map γ
    let B_N : List (ℝ × ℝ) := [(2, 0), (2, 2), (-2, 2), (-2, 0)]
    let B_S : List (ℝ × ℝ) := [(-2, 0), (-2, -2), (2, -2), (2, 0)]
    let Q_N : List (ℝ × ℝ) := A_N ++ (v_N.map γ_sq2)
    let Q_S : List (ℝ × ℝ) := A_S ++ (v_S.map γ_sq2)
    let S_bot : Set (ℝ × ℝ) := segment ℝ (x_pE, 0) (2, 0)
    let S_top : Set (ℝ × ℝ) := segment ℝ (x_pW, 0) (-2, 0)

    have hQN_eq : Q_N = A_N ++ B_N := by
      dsimp only [Q_N, v_N, B_N]
      rw [hMap_sq2_N]
    have hQS_eq : Q_S = A_S ++ B_S := by
      dsimp only [Q_S, v_S, B_S]
      rw [hMap_sq2_S]

    have hAsc_vN : IsStrictlyAscList v_N := by
      refine ⟨by simp [v_N], fun i hi => ?_⟩
      simp only [v_N, List.length_cons, List.length_nil] at hi
      match i with
      | 0 => norm_num [v_N]
      | 1 => norm_num [v_N]
      | 2 => norm_num [v_N]
      | n + 3 => omega

    have hAsc_vS : IsStrictlyAscList v_S := by
      refine ⟨by simp [v_S], fun i hi => ?_⟩
      simp only [v_S, List.length_cons, List.length_nil] at hi
      match i with
      | 0 => norm_num [v_S]
      | 1 => norm_num [v_S]
      | 2 => norm_num [v_S]
      | n + 3 => omega

    have hMap_sq2_N_pts : γ_sq2 (1 / 8) = (2, 0) ∧ γ_sq2 (5 / 8) = (-2, 0) := by
      have h := hMap_sq2_N
      simp only [List.map_cons, List.map_nil, List.cons.injEq] at h
      exact ⟨h.1, h.2.2.2.1⟩

    have hMap_sq2_S_L : γ_sq2 (9 / 8) = (2, 0) := by
      have h := hMap_sq2_S
      simp only [List.map_cons, List.map_nil, List.cons.injEq] at h
      exact h.2.2.2.1

    have hptsN_len2 : 2 ≤ pts_N.length := hAsc_ptsN.1
    have hptsS_len2 : 2 ≤ pts_S.length := hAsc_ptsS.1
    have hptsN_pos : 0 < (tbpGridPts ts t_pE t_pW).length := lt_of_lt_of_le (by decide) hAsc_ptsN.1
    have hptsS_pos : 0 < (tbpGridPts ts t_pW (t_pE + 1)).length :=
      lt_of_lt_of_le (by decide) hAsc_ptsS.1
    have hptsN_0 : pts_N[0]'hptsN_pos = t_pE :=
      (hEnd_ptsN hptsN_pos (Nat.sub_lt hptsN_pos Nat.zero_lt_one)).1
    have hptsN_L : pts_N[pts_N.length - 1]'(Nat.sub_lt hptsN_pos Nat.zero_lt_one) = t_pW :=
      (hEnd_ptsN hptsN_pos (Nat.sub_lt hptsN_pos Nat.zero_lt_one)).2
    have hptsS_0 : pts_S[0]'hptsS_pos = t_pW :=
      (hEnd_ptsS hptsS_pos (Nat.sub_lt hptsS_pos Nat.zero_lt_one)).1
    have hptsS_L : pts_S[pts_S.length - 1]'(Nat.sub_lt hptsS_pos Nat.zero_lt_one) = t_pE + 1 :=
      (hEnd_ptsS hptsS_pos (Nat.sub_lt hptsS_pos Nat.zero_lt_one)).2
    have hγ_pE1 : γ (t_pE + 1) = (x_pE, 0) := (hPer_γ t_pE).trans hγ_pE

    have huN_len2 : 2 ≤ u_N.length := by simp only [u_N, List.length_reverse]; exact hptsN_len2
    have huS_len2 : 2 ≤ u_S.length := by simp only [u_S, List.length_reverse]; exact hptsS_len2

    have huN_0 : ∀ h : 0 < u_N.length, u_N[0]'h = t_pW := by
      intro h
      dsimp only [u_N]
      rw [List.getElem_reverse]
      simp only [Nat.sub_zero, hptsN_L]

    have huN_L : ∀ h : u_N.length - 1 < u_N.length, u_N[u_N.length - 1]'h = t_pE := by
      intro h
      dsimp only [u_N]
      rw [List.getElem_reverse]
      simp only [List.length_reverse, Nat.sub_self, hptsN_0]

    have huS_0 : ∀ h : 0 < u_S.length, u_S[0]'h = t_pE + 1 := by
      intro h
      dsimp only [u_S]
      rw [List.getElem_reverse]
      simp only [Nat.sub_zero, hptsS_L]

    have huS_L : ∀ h : u_S.length - 1 < u_S.length, u_S[u_S.length - 1]'h = t_pW := by
      intro h
      dsimp only [u_S]
      rw [List.getElem_reverse]
      simp only [List.length_reverse, Nat.sub_self, hptsS_0]

    have hDisj_Sbot_Stop : Disjoint S_bot S_top := by
      rw [Set.disjoint_left]
      intro p hp_bot hp_top
      have hlo : x_pE ≤ p.1 := ((hSegHoriz (by linarith) p).mp hp_bot).1
      have htop' : p ∈ segment ℝ (-2, 0) (x_pW, 0) := by
        dsimp only [S_top] at hp_top
        rwa [segment_symm ℝ] at hp_top
      have hhi : p.1 ≤ x_pW := ((hSegHoriz (by linarith) p).mp htop').2.1
      linarith

    have hDisj_open_bot :
        Disjoint (openSegment ℝ (x_pE, (0 : ℝ)) (2, 0))
          (γ '' Set.univ ∪ γ_sq2 '' Set.univ) := by
      rw [Set.disjoint_left]
      intro p hp hmem
      obtain ⟨hp1_gt, hp1_lt, hp2_eq⟩ := hOpenSegHoriz (by linarith : x_pE < 2) p hp
      rcases hmem with hp_γ | ⟨θ, _, hEq⟩
      · rw [hRange_P] at hp_γ
        have hp_eq : p = (p.1, 0) := Prod.ext rfl hp2_eq
        rw [hp_eq] at hp_γ
        exact hx_pE_avoid p.1 hp1_gt (by linarith) hp_γ
      · have hmax2 := hMax_sq2 θ
        rw [hEq, hp2_eq, abs_zero, abs_of_pos (by linarith), max_eq_left (by linarith)] at hmax2
        linarith

    have hDisj_open_top :
        Disjoint (openSegment ℝ (x_pW, (0 : ℝ)) (-2, 0))
          (γ '' Set.univ ∪ γ_sq2 '' Set.univ) := by
      rw [Set.disjoint_left]
      intro p hp hmem
      have hp' : p ∈ openSegment ℝ (-2, 0) (x_pW, 0) := by rwa [openSegment_symm ℝ] at hp
      obtain ⟨hp1_gt, hp1_lt, hp2_eq⟩ := hOpenSegHoriz (by linarith : (-2 : ℝ) < x_pW) p hp'
      rcases hmem with hp_γ | ⟨θ, _, hEq⟩
      · rw [hRange_P] at hp_γ
        have hp_eq : p = (p.1, 0) := Prod.ext rfl hp2_eq
        rw [hp_eq] at hp_γ
        exact hx_pW_avoid p.1 (by linarith) hp1_lt hp_γ
      · have hmax2 := hMax_sq2 θ
        rw [hEq, hp2_eq, abs_zero, abs_of_neg (by linarith), max_eq_left (by linarith)] at hmax2
        linarith

    have hDisj_bot_max2 :
        Disjoint (openSegment ℝ (x_pE, (0 : ℝ)) (2, 0))
          {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 2} := by
      rw [Set.disjoint_left]
      intro p hp hmax2
      obtain ⟨_, hp1_lt, hp2_eq⟩ := hOpenSegHoriz (by linarith : x_pE < 2) p hp
      change max (|p.1|) (|p.2|) = 2 at hmax2
      rw [hp2_eq, abs_zero, abs_of_pos (by linarith), max_eq_left (by linarith)] at hmax2
      linarith

    have hDisj_top_max2 :
        Disjoint (openSegment ℝ (x_pW, (0 : ℝ)) (-2, 0))
          {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 2} := by
      rw [Set.disjoint_left]
      intro p hp hmax2
      have hp' : p ∈ openSegment ℝ (-2, 0) (x_pW, 0) := by rwa [openSegment_symm ℝ] at hp
      obtain ⟨hp1_gt, _, hp2_eq⟩ := hOpenSegHoriz (by linarith : (-2 : ℝ) < x_pW) p hp'
      change max (|p.1|) (|p.2|) = 2 at hmax2
      rw [hp2_eq, abs_zero, abs_of_neg (by linarith), max_eq_left (by linarith)] at hmax2
      linarith

    have hSub_AN : openChainSet2D A_N ⊆ γ '' Set.univ := by
      dsimp only [A_N, u_N]; rw [hSet_uN]; exact Set.image_mono (Set.subset_univ _)
    have hSub_AS : openChainSet2D A_S ⊆ γ '' Set.univ := by
      dsimp only [A_S, u_S]; rw [hSet_uS]; exact Set.image_mono (Set.subset_univ _)
    have hSub_BN : openChainSet2D B_N ⊆ {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 2} := by
      intro p hp; rw [hSet_sq2N] at hp; exact hp.1
    have hSub_BS : openChainSet2D B_S ⊆ {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 2} := by
      intro p hp; rw [hSet_sq2S] at hp; exact hp.1

    have hDisj_γ_B : ∀ {S_B : Set (ℝ × ℝ)},
        S_B ⊆ {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 2} →
        Disjoint (γ '' Set.univ) S_B := by
      intro S_B hSub
      rw [Set.disjoint_left]
      rintro _ ⟨θ, _, rfl⟩ hpB
      have h2 : max (|(γ θ).1|) (|(γ θ).2|) = 2 := hSub hpB
      linarith [(hBand_γ θ).2]

    have hAN_0 : A_N[0]'(by simp [A_N]; omega) = (x_pW, 0) := by
      simp only [A_N, List.getElem_map, huN_0 (by omega), hγ_pW]
    have hAN_L : A_N[A_N.length - 1]'(by simp [A_N]; omega) = (x_pE, 0) := by
      simp only [A_N, List.length_map, List.getElem_map, huN_L (by omega), hγ_pE]
    have hAS_0 : A_S[0]'(by simp [A_S]; omega) = (x_pE, 0) := by
      simp only [A_S, List.getElem_map, huS_0 (by omega), hγ_pE1]
    have hAS_L : A_S[A_S.length - 1]'(by simp [A_S]; omega) = (x_pW, 0) := by
      simp only [A_S, List.length_map, List.getElem_map, huS_L (by omega), hγ_pW]

    have hNotIn_max2 : ∀ {x : ℝ}, |x| < 2 →
        (x, (0 : ℝ)) ∉ {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 2} := by
      intro x hx hmem
      change max (|x|) (|(0 : ℝ)|) = 2 at hmem
      rw [abs_zero, max_eq_left (abs_nonneg x)] at hmem
      linarith

    have hNotIn_γ2 : ∀ {x : ℝ}, 2 ≤ |x| → (x, (0 : ℝ)) ∉ γ '' Set.univ := by
      rintro x hx ⟨θ, _, hEq⟩
      have hlt := (hBand_γ θ).2
      rw [hEq] at hlt
      change max (|x|) (|(0 : ℝ)|) < 5 / 3 at hlt
      rw [abs_zero, max_eq_left (abs_nonneg x)] at hlt
      linarith

    have hLoop_QN := hTwoChain A_N B_N hOpen_uN hChain_sq2N
      ((hDisj_γ_B hSub_BN).mono_left hSub_AN)
      (by
        intro ha0 haL hb0 hbL
        have ha0_eq : A_N[0]'ha0 = (x_pW, 0) := hAN_0
        have haL_eq : A_N[A_N.length - 1]'haL = (x_pE, 0) := hAN_L
        have hb0_eq : B_N[0]'hb0 = (2, 0) := rfl
        have hbL_eq : B_N[B_N.length - 1]'hbL = (-2, 0) := rfl
        dsimp only
        rw [ha0_eq, haL_eq, hb0_eq, hbL_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [segment_symm ℝ (-2, 0) (x_pW, 0)]
          exact hDisj_Sbot_Stop
        · exact hSegInterLeft
            (hDisj_open_bot.mono_right (Set.Subset.trans hSub_AN Set.subset_union_left))
            (fun h => hNotIn_γ2 (by norm_num) (hSub_AN h))
        · exact hSegInterRight (hDisj_bot_max2.mono_right hSub_BN)
            (fun h => hNotIn_max2 (by rw [abs_of_pos (by linarith)]; linarith) (hSub_BN h))
        · exact hSegInterRight
            (by
              rw [openSegment_symm ℝ]
              exact hDisj_open_top.mono_right (Set.Subset.trans hSub_AN Set.subset_union_left))
            (fun h => hNotIn_γ2 (by norm_num) (hSub_AN h))
        · exact hSegInterLeft
            (by rw [openSegment_symm ℝ]; exact hDisj_top_max2.mono_right hSub_BN)
            (fun h => hNotIn_max2 (by rw [abs_of_neg (by linarith)]; linarith) (hSub_BN h)))

    have hLoop_QS := hTwoChain A_S B_S hOpen_uS hChain_sq2S
      ((hDisj_γ_B hSub_BS).mono_left hSub_AS)
      (by
        intro ha0 haL hb0 hbL
        have ha0_eq : A_S[0]'ha0 = (x_pE, 0) := hAS_0
        have haL_eq : A_S[A_S.length - 1]'haL = (x_pW, 0) := hAS_L
        have hb0_eq : B_S[0]'hb0 = (-2, 0) := rfl
        have hbL_eq : B_S[B_S.length - 1]'hbL = (2, 0) := rfl
        dsimp only
        rw [ha0_eq, haL_eq, hb0_eq, hbL_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [segment_symm ℝ (2, 0) (x_pE, 0)]
          exact hDisj_Sbot_Stop.symm
        · exact hSegInterLeft
            (hDisj_open_top.mono_right (Set.Subset.trans hSub_AS Set.subset_union_left))
            (fun h => hNotIn_γ2 (by norm_num) (hSub_AS h))
        · exact hSegInterRight (hDisj_top_max2.mono_right hSub_BS)
            (fun h => hNotIn_max2 (by rw [abs_of_neg (by linarith)]; linarith) (hSub_BS h))
        · exact hSegInterRight
            (by
              rw [openSegment_symm ℝ]
              exact hDisj_open_bot.mono_right (Set.Subset.trans hSub_AS Set.subset_union_left))
            (fun h => hNotIn_γ2 (by norm_num) (hSub_AS h))
        · exact hSegInterLeft
            (by rw [openSegment_symm ℝ]; exact hDisj_bot_max2.mono_right hSub_BS)
            (fun h => hNotIn_max2 (by rw [abs_of_pos (by linarith)]; linarith) (hSub_BS h)))

    have hSimp_QN : IsSimplePoly2D Q_N := hQN_eq.symm ▸ hLoop_QN.1
    have hSimp_QS : IsSimplePoly2D Q_S := hQS_eq.symm ▸ hLoop_QS.1

    have hQN_unpack := hLoop_QN.2 (by simp [A_N]; omega) (by simp [A_N]; omega)
      (by simp [B_N]) (by simp [B_N])
    have hQS_unpack := hLoop_QS.2 (by simp [A_S]; omega) (by simp [A_S]; omega)
      (by simp [B_S]) (by simp [B_S])

    have hEdge_QN :
        polyEdgeSet2D Q_N = openChainSet2D A_N ∪ S_bot ∪ openChainSet2D B_N ∪ S_top := by
      rw [hQN_eq, hQN_unpack.1]
      have hb0 : B_N[0]'(by simp [B_N]) = (2, 0) := rfl
      have hbL : B_N[B_N.length - 1]'(by simp [B_N]) = (-2, 0) := rfl
      rw [hAN_0, hAN_L, hb0, hbL, segment_symm ℝ (-2, 0) (x_pW, 0)]

    have hEdge_QS :
        polyEdgeSet2D Q_S = openChainSet2D A_S ∪ S_top ∪ openChainSet2D B_S ∪ S_bot := by
      rw [hQS_eq, hQS_unpack.1]
      have hb0 : B_S[0]'(by simp [B_S]) = (-2, 0) := rfl
      have hbL : B_S[B_S.length - 1]'(by simp [B_S]) = (2, 0) := rfl
      rw [hAS_0, hAS_L, hb0, hbL, segment_symm ℝ (2, 0) (x_pE, 0)]

    have hwRay_sum2 : ∀ x : ℝ × ℝ,
        wRay Q_N x + wRay Q_S x = wRay (squareLoop2D 2) x - wRay P x := by
      intro x
      have hwN := hQN_unpack.2 x
      have hwS := hQS_unpack.2 x
      have hb0N : B_N[0]'(by simp [B_N]) = (2, 0) := rfl
      have hbLN : B_N[B_N.length - 1]'(by simp [B_N]) = (-2, 0) := rfl
      have hb0S : B_S[0]'(by simp [B_S]) = (-2, 0) := rfl
      have hbLS : B_S[B_S.length - 1]'(by simp [B_S]) = (2, 0) := rfl
      rw [hAN_0, hAN_L, hb0N, hbLN] at hwN
      rw [hAS_0, hAS_L, hb0S, hbLS] at hwS
      rw [hQN_eq, hQS_eq, hwN, hwS]
      have hb1 : edgeCrossInt (2, 0) (x_pE, 0) x = -edgeCrossInt (x_pE, 0) (2, 0) x :=
        hWind.1 (x_pE, 0) (2, 0) x
      have hb2 : edgeCrossInt (x_pW, 0) (-2, 0) x = -edgeCrossInt (-2, 0) (x_pW, 0) x :=
        hWind.1 (-2, 0) (x_pW, 0) x
      have hA := hCross_uNS x
      have hB := hSum_sq2 x
      dsimp only [A_N, A_S, B_N, B_S, u_N, u_S, pts_N, pts_S, P] at *
      linarith

    have hEdge_inter2 : polyEdgeSet2D Q_N ∩ polyEdgeSet2D Q_S ⊆ S_bot ∪ S_top := by
      rintro p ⟨hpN, hpS⟩
      rw [hEdge_QN] at hpN
      rw [hEdge_QS] at hpS
      rcases hpN with ((hpAN | hpBot) | hpBN) | hpTop
      · rcases hpS with ((hpAS | hpTop) | hpBS) | hpBot
        · dsimp only [A_N, u_N] at hpAN
          dsimp only [A_S, u_S] at hpAS
          rw [hSet_uN] at hpAN
          rw [hSet_uS] at hpAS
          rcases hArcInterEndpoints hpAN hpAS with hE | hW
          · rw [hE, hγ_pE]
            exact Or.inl (left_mem_segment ℝ _ _)
          · rw [hW, hγ_pW]
            exact Or.inr (left_mem_segment ℝ _ _)
        · exact Or.inr hpTop
        · exact False.elim (Set.disjoint_left.mp (hDisj_γ_B hSub_BS) (hSub_AN hpAN) hpBS)
        · exact Or.inl hpBot
      · exact Or.inl hpBot
      · rcases hpS with ((hpAS | hpTop) | hpBS) | hpBot
        · exact False.elim (Set.disjoint_left.mp (hDisj_γ_B hSub_BN) (hSub_AS hpAS) hpBN)
        · exact Or.inr hpTop
        · rw [hSet_sq2N] at hpBN
          rw [hSet_sq2S] at hpBS
          have hp2 : p.2 = 0 := le_antisymm hpBS.2 hpBN.2
          have hp1_abs : |p.1| = 2 := by
            have hm := hpBN.1
            rw [hp2, abs_zero, max_eq_left (abs_nonneg p.1)] at hm
            exact hm
          rcases le_or_gt 0 p.1 with hnonneg | hneg
          · have hp1 : p.1 = 2 := by linarith [abs_of_nonneg hnonneg]
            have hp_eq : p = (2, 0) := Prod.ext hp1 hp2
            rw [hp_eq]
            exact Or.inl (right_mem_segment ℝ _ _)
          · have hp1 : p.1 = -2 := by linarith [abs_of_neg hneg]
            have hp_eq : p = (-2, 0) := Prod.ext hp1 hp2
            rw [hp_eq]
            exact Or.inr (right_mem_segment ℝ _ _)
        · exact Or.inl hpBot
      · exact Or.inr hpTop

    have hVerts_QN : ∀ v ∈ Q_N, v ∈ closedSquare2 2 := by
      intro v hv
      rw [hQN_eq] at hv
      rcases List.mem_append.mp hv with hvA | hvB
      · rcases List.mem_map.mp hvA with ⟨t, _, rfl⟩
        have hb := (hBand_γ t).2
        exact ⟨le_trans (le_max_left _ _) (by linarith),
          le_trans (le_max_right _ _) (by linarith)⟩
      · simp only [B_N, List.mem_cons, List.not_mem_nil, or_false] at hvB
        rcases hvB with rfl | rfl | rfl | rfl <;>
          simp only [closedSquare2, Set.mem_setOf_eq] <;> norm_num

    have hVerts_QS : ∀ v ∈ Q_S, v ∈ closedSquare2 2 := by
      intro v hv
      rw [hQS_eq] at hv
      rcases List.mem_append.mp hv with hvA | hvB
      · rcases List.mem_map.mp hvA with ⟨t, _, rfl⟩
        have hb := (hBand_γ t).2
        exact ⟨le_trans (le_max_left _ _) (by linarith),
          le_trans (le_max_right _ _) (by linarith)⟩
      · simp only [B_S, List.mem_cons, List.not_mem_nil, or_false] at hvB
        rcases hvB with rfl | rfl | rfl | rfl <;>
          simp only [closedSquare2, Set.mem_setOf_eq] <;> norm_num

    have hEdges_ge1 : ∀ p ∈ polyEdgeSet2D Q_N ∪ polyEdgeSet2D Q_S,
        1 ≤ max (|p.1|) (|p.2|) := by
      have hBot1 : ∀ p ∈ S_bot, 1 ≤ max (|p.1|) (|p.2|) := by
        intro p hp
        have hlo : x_pE ≤ p.1 := ((hSegHoriz (by linarith) p).mp hp).1
        exact le_trans (by linarith [le_abs_self p.1]) (le_max_left _ _)
      have hTop1 : ∀ p ∈ S_top, 1 ≤ max (|p.1|) (|p.2|) := by
        intro p hp
        have hp' : p ∈ segment ℝ (-2, 0) (x_pW, 0) := by
          dsimp only [S_top] at hp
          rwa [segment_symm ℝ] at hp
        have hhi : p.1 ≤ x_pW := ((hSegHoriz (by linarith) p).mp hp').2.1
        exact le_trans (by linarith [neg_le_abs p.1]) (le_max_left _ _)
      rintro p (hpN | hpS)
      · rw [hEdge_QN] at hpN
        rcases hpN with ((hpA | hpB0) | hpBN) | hpT0
        · rcases hSub_AN hpA with ⟨θ, _, rfl⟩
          linarith [(hBand_γ θ).1]
        · exact hBot1 p hpB0
        · have hm : max (|p.1|) (|p.2|) = 2 := hSub_BN hpBN
          linarith
        · exact hTop1 p hpT0
      · rw [hEdge_QS] at hpS
        rcases hpS with ((hpA | hpT0) | hpBS) | hpB0
        · rcases hSub_AS hpA with ⟨θ, _, rfl⟩
          linarith [(hBand_γ θ).1]
        · exact hTop1 p hpT0
        · have hm : max (|p.1|) (|p.2|) = 2 := hSub_BS hpBS
          linarith
        · exact hBot1 p hpB0

    have hQN_len_eq : Q_N.length = u_N.length + 4 := by
      dsimp only [Q_N, A_N, v_N]
      simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    have hQS_len_eq : Q_S.length = u_S.length + 4 := by
      dsimp only [Q_S, A_S, v_S]
      simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]

    let i_N : Fin Q_N.length := ⟨u_N.length - 1, by omega⟩
    let i_S : Fin Q_S.length := ⟨Q_S.length - 1, by omega⟩

    have hQN_iN : Q_N[i_N.val]'i_N.isLt = (x_pE, 0) := by
      dsimp only [Q_N, i_N]
      rw [List.getElem_append_left (by simp only [A_N, List.length_map]; omega)]
      have hlenA : u_N.length - 1 = A_N.length - 1 := by simp [A_N]
      simp only [hlenA, hAN_L]

    have hQN_iN1 :
        Q_N[(i_N.val + 1) % Q_N.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_N.isLt)) =
          (2, 0) := by
      have hmod : (i_N.val + 1) % Q_N.length = u_N.length := by
        have hadd : i_N.val + 1 = u_N.length := by dsimp only [i_N]; omega
        rw [hadd]
        exact Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
      dsimp only [Q_N]
      rw [List.getElem_append_right (by simp [A_N])]
      have hsub : u_N.length - A_N.length = 0 := by simp [A_N]
      simp only [hsub, v_N, List.getElem_map, List.getElem_cons_zero]
      exact hMap_sq2_N_pts.1

    have hQS_iS : Q_S[i_S.val]'i_S.isLt = (2, 0) := by
      dsimp only [Q_S, i_S]
      have hgeA : A_S.length ≤ (A_S ++ v_S.map γ_sq2).length - 1 := by
        simp only [A_S, v_S, List.length_append, List.length_map, List.length_cons, List.length_nil]
        omega
      rw [List.getElem_append_right hgeA]
      have hsub : (A_S ++ v_S.map γ_sq2).length - 1 - A_S.length = 3 := by
        simp only [A_S, v_S, List.length_append, List.length_map, List.length_cons, List.length_nil]
        omega
      simp only [hsub, v_S, List.getElem_map, List.getElem_cons_succ, List.getElem_cons_zero]
      exact hMap_sq2_S_L

    have hQS_iS1 :
        Q_S[(i_S.val + 1) % Q_S.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_S.isLt)) =
          (x_pE, 0) := by
      have hadd : i_S.val + 1 = Q_S.length := by dsimp only [i_S]; omega
      simp only [hadd, Nat.mod_self]
      dsimp only [Q_S]
      rw [List.getElem_append_left (by simp only [A_S, List.length_map]; omega)]
      exact hAS_0

    have hMid_nbhd2 :
        let a := Q_N[i_N.val]'i_N.isLt
        let b := Q_N[(i_N.val + 1) % Q_N.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_N.isLt))
        let mid := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
        ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ z : ℝ × ℝ,
          |z.1 - mid.1| < r₀ → |z.2 - mid.2| < r₀ → wRay Q_N z + wRay Q_S z = 1 := by
      dsimp only
      rw [hQN_iN, hQN_iN1]
      let mid : ℝ × ℝ := (1 / 2 : ℝ) • (x_pE, (0 : ℝ)) + (1 / 2 : ℝ) • (2, 0)
      have hmid1 : mid.1 = (x_pE + 2) / 2 := by
        simp only [mid, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
      have hmid2 : mid.2 = 0 := by
        simp only [mid, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
      have hmid_eq : mid = (mid.1, 0) := Prod.ext rfl hmid2
      have hSeg_mid_disj : Disjoint (segment ℝ mid (2, 0)) (polyEdgeSet2D P) := by
        rw [Set.disjoint_left]
        intro q hq hqP
        rw [hmid_eq] at hq
        obtain ⟨hq1_lo, hq1_hi, hq2⟩ := (hSegHoriz (by linarith) q).mp hq
        have hq_eq : q = (q.1, 0) := Prod.ext rfl hq2
        rw [hq_eq] at hqP
        exact hx_pE_avoid q.1 (by linarith) hq1_hi hqP
      have hwP_mid : wRay P mid = 0 :=
        (hWind.2.2.1 P hPlen3 (segment ℝ mid (2, 0)) (convex_segment _ _).isPreconnected
          hSeg_mid_disj mid (left_mem_segment ℝ _ _) (2, 0)
          (right_mem_segment ℝ _ _)).trans hwP_2_and_neg2.1
      have hmid_not_P : mid ∉ polyEdgeSet2D P :=
        Set.disjoint_left.mp hSeg_mid_disj (left_mem_segment ℝ _ _)
      obtain ⟨ε_m, hε_m, hBall_m⟩ :=
        Metric.isOpen_iff.mp hComp_P.isClosed.isOpen_compl mid hmid_not_P
      let r₀ : ℝ := min ε_m (min ((2 - mid.1) / 2) 1)
      have hr₀_pos : 0 < r₀ := lt_min hε_m (lt_min (by linarith) (by norm_num))
      have hr₀_le1 : r₀ ≤ ε_m := min_le_left _ _
      have hr₀_le2 : r₀ ≤ (2 - mid.1) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hr₀_le3 : r₀ ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
      let B₀ : Set (ℝ × ℝ) := {z : ℝ × ℝ | |z.1 - mid.1| < r₀ ∧ |z.2 - mid.2| < r₀}
      have hDisj_B0 : Disjoint B₀ (polyEdgeSet2D P) := by
        rw [Set.disjoint_left]
        intro z hz
        have hdist : dist z mid < ε_m := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          exact lt_of_lt_of_le (max_lt hz.1 hz.2) hr₀_le1
        exact hBall_m hdist
      have hmid_in_B0 : mid ∈ B₀ := by
        simp only [B₀, Set.mem_setOf_eq, sub_self, abs_zero]
        exact ⟨hr₀_pos, hr₀_pos⟩
      refine ⟨r₀, hr₀_pos, ?_⟩
      intro z hz1 hz2
      have hwP_z : wRay P z = 0 :=
        (hWind.2.2.1 P hPlen3 B₀ (hBoxPreconn mid r₀) hDisj_B0
          z ⟨hz1, hz2⟩ mid hmid_in_B0).trans hwP_mid
      have hz1_abs : |z.1| < 2 := by
        rcases abs_lt.mp hz1 with ⟨hlo, hhi⟩
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have hz2_abs : |z.2| < 2 := by
        rw [hmid2, sub_zero] at hz2
        linarith
      have hmax_lt2 : max (|z.1|) (|z.2|) < 2 := max_lt hz1_abs hz2_abs
      have hwSq2_z : wRay (squareLoop2D 2) z = 1 :=
        (hSqLoop 2 (by norm_num) z).2.2 hmax_lt2
      rw [hwRay_sum2 z, hwSq2_z, hwP_z]
      norm_num

    obtain ⟨hy_N, hy_S, hFillInter2, hSubAnn2, hwRay_col2⟩ :=
      half_annulus_pair_triangulation_and_winding hWind hMeisters
        P Q_N Q_S S_bot S_top i_N i_S 0
        hPlen3 hSimp_QN hSimp_QS hEdge_inter2 hVerts_QN hVerts_QS hEdges_ge1
        (hQS_iS.trans hQN_iN1.symm)
        (hQS_iS1.trans hQN_iN.symm)
        hMid_nbhd2
        (fun x => by
          rw [hwRay_sum2 x]
          rcases hwP_01 x with h0 | h1 <;>
            rcases (hSqLoop 2 (by norm_num) x).1 with hs0 | hs1 <;> omega)
        (fun x hx => by
          rw [hwRay_sum2 x, (hSqLoop 2 (by norm_num) x).2.2 (by linarith)]
          have hx_sq : x ∈ closedSquare2 (4 / 3) :=
            ⟨by linarith [le_max_left (|x.1|) (|x.2|)],
              by linarith [le_max_right (|x.1|) (|x.2|)]⟩
          rw [hwP_sq43 x hx_sq]
          norm_num)
        (fun y hy => by
          rw [hwRay_sum2 y] at hy
          rcases hwP_01 y with h0 | h1 <;>
            rcases (hSqLoop 2 (by norm_num) y).1 with hs0 | hs1 <;> omega)

    refine ⟨u_N, u_S, Q_N, Q_S, ?_, hSubAnn2, hwRay_col2⟩
    refine ⟨hDesc_uN, hDesc_uS, hAsc_vN, hAsc_vS,
      fun θ => ⟨hPer_γ θ, hPer_sq2 θ⟩,
      hAff_uN, hAff_uS, hAff_sq2_N, hAff_sq2_S,
      rfl, rfl, hSimp_QN, hSimp_QS, hy_N, hy_S, ?_⟩
    intro huN0 huNL huS0 huSL hvN0 hvNL hvS0 hvSL
    have hv_bot_eq : v_N[0]'hvN0 = 1 / 8 := rfl
    have hv_top_eq : v_N[v_N.length - 1]'hvNL = 5 / 8 := rfl
    have hvS_0_eq : v_S[0]'hvS0 = 5 / 8 := rfl
    have hvS_L_eq : v_S[v_S.length - 1]'hvSL = 9 / 8 := rfl
    dsimp only
    rw [huN_L huNL, huN_0 huN0, huS_L huSL, huS_0 huS0,
      hv_bot_eq, hv_top_eq, hvS_0_eq, hvS_L_eq,
      hγ_pE, hγ_pW, hMap_sq2_N_pts.1, hMap_sq2_N_pts.2]
    exact ⟨ht_pE0, ht_pE1, rfl, rfl, by norm_num, by norm_num, rfl, by norm_num,
      hDisj_Sbot_Stop, hDisj_open_bot, hDisj_open_top, hFillInter2⟩


theorem z_equiv_annulus_lift_and_two_sided_untwist : PAOpenAndSubPartitionProp →
    (∀ (w : R3) (c : ℝ), IsGlobalPA (fun x => inner ℝ w x + c)) →
    (∀ (a : ℝ) (f : R3 → ℝ), IsGlobalPA f → IsGlobalPA (fun x => a * f x)) →
    (∀ f g : R3 → ℝ, IsGlobalPA f → IsGlobalPA g →
      IsGlobalPA (fun x => f x + g x) ∧
      IsGlobalPA (fun x => f x - g x) ∧
      IsGlobalPA (fun x => max (f x) (g x)) ∧
      IsGlobalPA (fun x => min (f x) (g x))) →
    (∀ (X : Set R3) (cells_X : List PolyCell3) (f₀ f₁ f₂ : R3 → ℝ),
      IsPolyCellPartition X cells_X →
      IsGlobalPA f₀ → IsGlobalPA f₁ → IsGlobalPA f₂ →
      IsPiecewiseAffineMapOn X (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x))) →
    Omega2DChartSpec →
    ∀ (f_band Φ_2D : ℝ × ℝ → ℝ × ℝ),
      Set.InjOn f_band {q : ℝ × ℝ | |q.2| ≤ 5 / 32} →
      (∀ θ z : ℝ, |z| ≤ 5 / 32 → |(f_band (θ, z)).2| < 1 / 16) →
      (∀ θ z : ℝ, f_band (θ + 1, z) = ((f_band (θ, z)).1 + 1, (f_band (θ, z)).2)) →
      IsPiecewiseAffineMapOn (stripBandBox3 (-(5 / 32)) (5 / 32)) (liftStrip2D f_band) →
      (∀ θ z : ℝ, Φ_2D (θ + 1, z) = Φ_2D (θ, z)) →
      (∀ θ : ℝ, ∀ z ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16), Φ_2D (θ, z) ∈ annulusSq12) →
      (∀ θ z : ℝ, |z| ≤ 5 / 32 → Φ_2D (θ, z) = omega2D (f_band (θ, z))) →
      (∀ θ : ℝ,
        Φ_2D (θ, -(3 / 16)) = omega2D (θ, -(3 / 16)) ∧
        Φ_2D (θ, 3 / 16) = omega2D (θ, 3 / 16)) →
      (∀ θ₁ θ₂ : ℝ,
        ∀ z₁ ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16),
        ∀ z₂ ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16),
        Φ_2D (θ₁, z₁) = Φ_2D (θ₂, z₂) →
        ∃ k : ℤ, θ₁ - θ₂ = (k : ℝ) ∧ z₁ = z₂) →
      IsPiecewiseAffineMapOn (stripBandBox3 (-(3 / 16)) (-(5 / 32))) (liftStrip2D Φ_2D) →
      IsPiecewiseAffineMapOn (stripBandBox3 (5 / 32) (3 / 16)) (liftStrip2D Φ_2D) →
      ∃ φ₀ φ₀_inv : ℝ × ℝ → ℝ × ℝ,
        IsZEquivStripPL2D φ₀ φ₀_inv ∧
        (∀ θ z : ℝ, |z| ≤ 5 / 32 → φ₀ (θ, z) = f_band (θ, z)) :=
by
  classical
  intro hPAOpen hAffPA hSmulPA hLatPA hMkPA hOmg
    f_band Φ_2D _hInj_band hBound_band hEquiv_band hPA_band
    hΦ_per hΦ_ann hΦ_mid hΦ_bdry hΦ_inj hPA_lo hPA_hi

  rcases hOmg with ⟨hOmg_per, hOmg_norm, _, hOmg_inj, hOmg_surj,
    _, _, _, _, _, _, _, _, Θ_cir, hΘ_cont, hΘ_omg, hΘ_pull⟩

  have hR3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hCont_mkR3 : ∀ {α : Type} [TopologicalSpace α] {f₀ f₁ f₂ : α → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun a => BraidClosure.mkR3 (f₀ a) (f₁ a) (f₂ a)) := by
    intro α _ f₀ f₁ f₂ hc0 hc1 hc2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [BraidClosure.mkR3]
    · exact hc0
    · exact hc1
    · exact hc2

  have hInner_mk : ∀ a b c : ℝ, ∀ x : R3,
      inner ℝ (BraidClosure.mkR3 a b c) x = a * x 0 + b * x 1 + c * x 2 := by
    intro a b c x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change x 0 * a + x 1 * b + x 2 * c = a * x 0 + b * x 1 + c * x 2
    ring

  have hNorm_sq : ∀ x : R3, ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
    intro x
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]

  have hBasis_dist : ∀ (x : R3) (i : Fin 3) (t : ℝ),
      let u : R3 := if i = 0 then BraidClosure.mkR3 t 0 0
        else if i = 1 then BraidClosure.mkR3 0 t 0
        else BraidClosure.mkR3 0 0 t
      dist (x + u) x = |t| ∧ (x + u) i = x i + t := by
    intro x i t u
    have hsub : x + u - x = u := add_sub_cancel_left x u
    rw [dist_eq_norm, hsub]
    have hu_sq : ‖u‖ ^ 2 = |t| ^ 2 := by
      rw [hNorm_sq u, sq_abs]
      fin_cases i <;> (dsimp [u, BraidClosure.mkR3]; ring)
    have hnorm : ‖u‖ = |t| := by
      nlinarith [norm_nonneg u, abs_nonneg t, hu_sq]
    refine ⟨hnorm, ?_⟩
    fin_cases i <;> dsimp [u, BraidClosure.mkR3]

  let boxSet3 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Set R3 := fun a₀ b₀ a₁ b₁ a₂ b₂ =>
    {p : R3 | a₀ ≤ p 0 ∧ p 0 ≤ b₀ ∧ a₁ ≤ p 1 ∧ p 1 ≤ b₁ ∧ a₂ ≤ p 2 ∧ p 2 ≤ b₂}

  let openBoxSet3 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Set R3 := fun a₀ b₀ a₁ b₁ a₂ b₂ =>
    {p : R3 | a₀ < p 0 ∧ p 0 < b₀ ∧ a₁ < p 1 ∧ p 1 < b₁ ∧ a₂ < p 2 ∧ p 2 < b₂}

  let boxCell3 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → PolyCell3 := fun a₀ b₀ a₁ b₁ a₂ b₂ =>
    [(BraidClosure.mkR3 (-1) 0 0, -a₀), (BraidClosure.mkR3 1 0 0, b₀),
     (BraidClosure.mkR3 0 (-1) 0, -a₁), (BraidClosure.mkR3 0 1 0, b₁),
     (BraidClosure.mkR3 0 0 (-1), -a₂), (BraidClosure.mkR3 0 0 1, b₂)]

  have hBoxCellSet : ∀ a₀ b₀ a₁ b₁ a₂ b₂ : ℝ,
      polyCellSet (boxCell3 a₀ b₀ a₁ b₁ a₂ b₂) = boxSet3 a₀ b₀ a₁ b₁ a₂ b₂ := by
    intro a₀ b₀ a₁ b₁ a₂ b₂
    ext p
    simp only [polyCellSet, boxCell3, boxSet3, Set.mem_ofPred_eq,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hInner_mk]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

  have hClosedBox : ∀ a₀ b₀ a₁ b₁ a₂ b₂ : ℝ,
      IsClosed (boxSet3 a₀ b₀ a₁ b₁ a₂ b₂) := fun _ _ _ _ _ _ =>
    (isClosed_le continuous_const (hCont_coord 0)).inter
      ((isClosed_le (hCont_coord 0) continuous_const).inter
        ((isClosed_le continuous_const (hCont_coord 1)).inter
          ((isClosed_le (hCont_coord 1) continuous_const).inter
            ((isClosed_le continuous_const (hCont_coord 2)).inter
              (isClosed_le (hCont_coord 2) continuous_const)))))

  have hOpenBox : ∀ a₀ b₀ a₁ b₁ a₂ b₂ : ℝ,
      IsOpen (openBoxSet3 a₀ b₀ a₁ b₁ a₂ b₂) := fun _ _ _ _ _ _ =>
    (isOpen_lt continuous_const (hCont_coord 0)).inter
      ((isOpen_lt (hCont_coord 0) continuous_const).inter
        ((isOpen_lt continuous_const (hCont_coord 1)).inter
          ((isOpen_lt (hCont_coord 1) continuous_const).inter
            ((isOpen_lt continuous_const (hCont_coord 2)).inter
              (isOpen_lt (hCont_coord 2) continuous_const)))))

  have hCompactBox : ∀ a₀ b₀ a₁ b₁ a₂ b₂ : ℝ,
      IsCompact (boxSet3 a₀ b₀ a₁ b₁ a₂ b₂) := by
    intro a₀ b₀ a₁ b₁ a₂ b₂
    let R : ℝ := max (|a₀|) (|b₀|) + max (|a₁|) (|b₁|) + max (|a₂|) (|b₂|) + 1
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) R)
      (hClosedBox a₀ b₀ a₁ b₁ a₂ b₂) ?_
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases hp with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
    have hp0 : |p 0| ≤ max (|a₀|) (|b₀|) := abs_le.mpr
      ⟨by linarith [neg_le_abs a₀, le_max_left (|a₀|) (|b₀|)],
       by linarith [le_abs_self b₀, le_max_right (|a₀|) (|b₀|)]⟩
    have hp1 : |p 1| ≤ max (|a₁|) (|b₁|) := abs_le.mpr
      ⟨by linarith [neg_le_abs a₁, le_max_left (|a₁|) (|b₁|)],
       by linarith [le_abs_self b₁, le_max_right (|a₁|) (|b₁|)]⟩
    have hp2 : |p 2| ≤ max (|a₂|) (|b₂|) := abs_le.mpr
      ⟨by linarith [neg_le_abs a₂, le_max_left (|a₂|) (|b₂|)],
       by linarith [le_abs_self b₂, le_max_right (|a₂|) (|b₂|)]⟩
    have hsq0 : (p 0) ^ 2 ≤ (max (|a₀|) (|b₀|)) ^ 2 := by
      rw [← sq_abs (p 0)]; nlinarith [abs_nonneg (p 0)]
    have hsq1 : (p 1) ^ 2 ≤ (max (|a₁|) (|b₁|)) ^ 2 := by
      rw [← sq_abs (p 1)]; nlinarith [abs_nonneg (p 1)]
    have hsq2 : (p 2) ^ 2 ≤ (max (|a₂|) (|b₂|)) ^ 2 := by
      rw [← sq_abs (p 2)]; nlinarith [abs_nonneg (p 2)]
    have hM0 : 0 ≤ max (|a₀|) (|b₀|) := le_trans (abs_nonneg _) (le_max_left _ _)
    have hM1 : 0 ≤ max (|a₁|) (|b₁|) := le_trans (abs_nonneg _) (le_max_left _ _)
    have hM2 : 0 ≤ max (|a₂|) (|b₂|) := le_trans (abs_nonneg _) (le_max_left _ _)
    have hns := hNorm_sq p
    dsimp only [R]
    nlinarith [norm_nonneg p]

  have hIntBox : ∀ a₀ b₀ a₁ b₁ a₂ b₂ : ℝ,
      interior (boxSet3 a₀ b₀ a₁ b₁ a₂ b₂) = openBoxSet3 a₀ b₀ a₁ b₁ a₂ b₂ := by
    intro a₀ b₀ a₁ b₁ a₂ b₂
    refine Set.Subset.antisymm ?_ ?_
    · intro p hp
      obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hp)
      have hHalf : |ε / 2| < ε ∧ |-(ε / 2)| < ε := by
        rw [abs_neg, abs_of_pos (by linarith : 0 < ε / 2)]
        exact ⟨by linarith, by linarith⟩
      have hStep : ∀ i : Fin 3,
          (p + (if i = 0 then BraidClosure.mkR3 (ε / 2) 0 0
            else if i = 1 then BraidClosure.mkR3 0 (ε / 2) 0
            else BraidClosure.mkR3 0 0 (ε / 2))) ∈ boxSet3 a₀ b₀ a₁ b₁ a₂ b₂ ∧
          (p + (if i = 0 then BraidClosure.mkR3 (-(ε / 2)) 0 0
            else if i = 1 then BraidClosure.mkR3 0 (-(ε / 2)) 0
            else BraidClosure.mkR3 0 0 (-(ε / 2)))) ∈ boxSet3 a₀ b₀ a₁ b₁ a₂ b₂ := by
        intro i
        refine ⟨interior_subset (hBall ?_), interior_subset (hBall ?_)⟩
        · rw [Metric.mem_ball, (hBasis_dist p i (ε / 2)).1]; exact hHalf.1
        · rw [Metric.mem_ball, (hBasis_dist p i (-(ε / 2))).1]; exact hHalf.2
      have h0p : (p + _) 0 ≤ b₀ := (hStep 0).1.2.1
      have h0m : a₀ ≤ (p + _) 0 := (hStep 0).2.1
      rw [(hBasis_dist p 0 (ε / 2)).2] at h0p
      rw [(hBasis_dist p 0 (-(ε / 2))).2] at h0m
      have h1p : (p + _) 1 ≤ b₁ := (hStep 1).1.2.2.2.1
      have h1m : a₁ ≤ (p + _) 1 := (hStep 1).2.2.2.1
      rw [(hBasis_dist p 1 (ε / 2)).2] at h1p
      rw [(hBasis_dist p 1 (-(ε / 2))).2] at h1m
      have h2p : (p + _) 2 ≤ b₂ := (hStep 2).1.2.2.2.2.2
      have h2m : a₂ ≤ (p + _) 2 := (hStep 2).2.2.2.2.2.1
      rw [(hBasis_dist p 2 (ε / 2)).2] at h2p
      rw [(hBasis_dist p 2 (-(ε / 2))).2] at h2m
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · refine interior_maximal ?_ (hOpenBox a₀ b₀ a₁ b₁ a₂ b₂)
      rintro p ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
      exact ⟨le_of_lt h0a, le_of_lt h0b, le_of_lt h1a, le_of_lt h1b, le_of_lt h2a, le_of_lt h2b⟩

  have hPartBox : ∀ {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ},
      a₀ < b₀ → a₁ < b₁ → a₂ < b₂ →
      IsPolyCellPartition (boxSet3 a₀ b₀ a₁ b₁ a₂ b₂) [boxCell3 a₀ b₀ a₁ b₁ a₂ b₂] := by
    intro a₀ b₀ a₁ b₁ a₂ b₂ h0 h1 h2
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_singleton.mp hH with rfl
      rw [hBoxCellSet, hIntBox]
      refine ⟨BraidClosure.mkR3 ((a₀ + b₀) / 2) ((a₁ + b₁) / 2) ((a₂ + b₂) / 2), ?_⟩
      change a₀ < (a₀ + b₀) / 2 ∧ (a₀ + b₀) / 2 < b₀ ∧
        a₁ < (a₁ + b₁) / 2 ∧ (a₁ + b₁) / 2 < b₁ ∧
        a₂ < (a₂ + b₂) / 2 ∧ (a₂ + b₂) / 2 < b₂
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · intro i j hij
      have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
      have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt
      exact absurd (Fin.ext (hi.trans hj.symm)) hij
    · ext p
      simp only [List.mem_singleton, exists_eq_left, hBoxCellSet]
      rfl

  have hSlab_eq_box : ∀ a b : ℝ,
      stripSlab3 a b = boxSet3 a b (-(3 / 16)) (3 / 16) 0 1 := by
    intro a b
    ext p
    simp only [stripSlab3, boxSet3, Set.mem_ofPred_eq, abs_le]
    tauto

  have hBand_eq_box : ∀ z_a z_b : ℝ,
      stripBandBox3 z_a z_b = boxSet3 0 1 z_a z_b 0 1 := fun _ _ => rfl

  have hBand316_eq_slab : stripBandBox3 (-(3 / 16)) (3 / 16) = stripSlab3 0 1 := by
    rw [hSlab_eq_box 0 1, hBand_eq_box]

  have hDisjCoord : ∀ (i : Fin 3) (c : ℝ) {X₁ X₂ : Set R3},
      (∀ x ∈ X₁, x i ≤ c) → (∀ x ∈ X₂, c ≤ x i) →
      Disjoint (interior X₁) (interior X₂) := by
    intro i c X₁ X₂ h1 h2
    rw [Set.disjoint_left]
    intro x hx1 hx2
    obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx1)
    let x' : R3 := x + (if i = 0 then BraidClosure.mkR3 (ε / 2) 0 0
      else if i = 1 then BraidClosure.mkR3 0 (ε / 2) 0
      else BraidClosure.mkR3 0 0 (ε / 2))
    have hx'_ball : x' ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, (hBasis_dist x i (ε / 2)).1, abs_of_pos (by linarith : 0 < ε / 2)]
      linarith
    have hle1 : x' i ≤ c := h1 x' (interior_subset (hBall hx'_ball))
    rw [(hBasis_dist x i (ε / 2)).2] at hle1
    have hle2 : c ≤ x i := h2 x (interior_subset hx2)
    linarith

  have hPACongr : ∀ {X : Set R3} {F G : R3 → R3},
      IsPiecewiseAffineMapOn X F → Set.EqOn G F X → IsPiecewiseAffineMapOn X G := by
    intro X F G hPA hEq
    rcases hPA with ⟨hCont, cells, hPart, hAff⟩
    refine ⟨hCont.congr hEq, cells, hPart, fun H hH => ?_⟩
    obtain ⟨A, hA⟩ := hAff H hH
    refine ⟨A, (hEq.mono ?_).trans hA⟩
    intro x hx
    rw [hPart.2.2]
    exact ⟨H, hH, hx⟩

  have hAppendPart : ∀ {X₁ X₂ : Set R3} {L₁ L₂ : List PolyCell3},
      IsPolyCellPartition X₁ L₁ →
      IsPolyCellPartition X₂ L₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPolyCellPartition (X₁ ∪ X₂) (L₁ ++ L₂) := by
    intro X₁ X₂ L₁ L₂ hP₁ hP₂ hDisjInt
    have hSub₁ : ∀ H ∈ L₁, polyCellSet H ⊆ X₁ := by
      intro H hH x hx; rw [hP₁.2.2]; exact ⟨H, hH, hx⟩
    have hSub₂ : ∀ H ∈ L₂, polyCellSet H ⊆ X₂ := by
      intro H hH x hx; rw [hP₂.2.2]; exact ⟨H, hH, hx⟩
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · exact hP₁.1 H h1
      · exact hP₂.1 H h2
    · intro i j hij
      by_cases hi : i.val < L₁.length <;> by_cases hj : j.val < L₁.length
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_left hj]
        exact hP₁.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
        exact hDisjInt.mono (interior_mono (hSub₁ _ (List.getElem_mem _)))
          (interior_mono (hSub₂ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
        exact hDisjInt.symm.mono (interior_mono (hSub₂ _ (List.getElem_mem _)))
          (interior_mono (hSub₁ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        have hi_len : i.val < L₁.length + L₂.length := by
          simpa only [List.length_append] using i.isLt
        have hj_len : j.val < L₁.length + L₂.length := by
          simpa only [List.length_append] using j.isLt
        have hi2 : i.val - L₁.length < L₂.length := by omega
        have hj2 : j.val - L₁.length < L₂.length := by omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hi),
          List.getElem_append_right (Nat.le_of_not_lt hj)]
        exact hP₂.2.1 ⟨i.val - L₁.length, hi2⟩ ⟨j.val - L₁.length, hj2⟩
          (fun h => by have hv := Fin.mk.inj h; exact hij (Fin.ext (by omega)))
    · ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append, hP₁.2.2, hP₂.2.2]
      constructor
      · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
        · exact ⟨H, Or.inl hH, hx⟩
        · exact ⟨H, Or.inr hH, hx⟩
      · rintro ⟨H, hH | hH, hx⟩
        · exact Or.inl ⟨H, hH, hx⟩
        · exact Or.inr ⟨H, hH, hx⟩

  have hPastePA : ∀ {X₁ X₂ : Set R3} {F F₁ F₂ : R3 → R3},
      IsClosed X₁ →
      IsClosed X₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPiecewiseAffineMapOn X₁ F₁ →
      IsPiecewiseAffineMapOn X₂ F₂ →
      Set.EqOn F F₁ X₁ →
      Set.EqOn F F₂ X₂ →
      IsPiecewiseAffineMapOn (X₁ ∪ X₂) F := by
    intro X₁ X₂ F F₁ F₂ hCl₁ hCl₂ hDisj hPA₁ hPA₂ hEq₁ hEq₂
    have hCont : ContinuousOn F (X₁ ∪ X₂) :=
      (hPA₁.1.congr hEq₁).union_of_isClosed (hPA₂.1.congr hEq₂) hCl₁ hCl₂
    obtain ⟨L₁, hP₁, hA₁⟩ := hPA₁.2
    obtain ⟨L₂, hP₂, hA₂⟩ := hPA₂.2
    refine ⟨hCont, L₁ ++ L₂, hAppendPart hP₁ hP₂ hDisj, ?_⟩
    intro H hH
    rcases List.mem_append.mp hH with h1 | h2
    · obtain ⟨A, hA⟩ := hA₁ H h1
      refine ⟨A, (hEq₁.mono ?_).trans hA⟩
      intro x hx; rw [hP₁.2.2]; exact ⟨H, h1, hx⟩
    · obtain ⟨A, hA⟩ := hA₂ H h2
      refine ⟨A, (hEq₂.mono ?_).trans hA⟩
      intro x hx; rw [hP₂.2.2]; exact ⟨H, h2, hx⟩

  have hGPA_const : ∀ c : ℝ, IsGlobalPA (fun _ => c) := by
    intro c
    simpa only [inner_zero_left, zero_add] using hAffPA 0 c

  have hGPA_coord : ∀ i : Fin 3, IsGlobalPA (fun x => x i) := by
    intro i
    fin_cases i
    · have h := hAffPA (BraidClosure.mkR3 1 0 0) 0
      convert h using 1; ext x; change x 0 = inner ℝ (BraidClosure.mkR3 1 0 0) x + 0
      rw [hInner_mk]; ring
    · have h := hAffPA (BraidClosure.mkR3 0 1 0) 0
      convert h using 1; ext x; change x 1 = inner ℝ (BraidClosure.mkR3 0 1 0) x + 0
      rw [hInner_mk]; ring
    · have h := hAffPA (BraidClosure.mkR3 0 0 1) 0
      convert h using 1; ext x; change x 2 = inner ℝ (BraidClosure.mkR3 0 0 1) x + 0
      rw [hInner_mk]; ring

  have hGPA_trap : ∀ {f g : R3 → ℝ},
      IsGlobalPA f → IsGlobalPA g → IsGlobalPA (fun x => trapCoord (f x) (g x)) := by
    intro f g hf hg
    have hd : IsGlobalPA (fun x => g x - 1 / 2) := (hLatPA g _ hg (hGPA_const (1 / 2))).2.1
    have hf2 : IsGlobalPA (fun x => (1 / 2 : ℝ) * f x) := hSmulPA (1 / 2) f hf
    have hlo : IsGlobalPA (fun x => (1 / 2 : ℝ) * f x - (g x - 1 / 2)) :=
      (hLatPA _ _ hf2 hd).2.1
    have hhi : IsGlobalPA (fun x => (1 / 2 : ℝ) * f x + (g x - 1 / 2)) :=
      (hLatPA _ _ hf2 hd).1
    have hmin : IsGlobalPA (fun x => min (f x) ((1 / 2 : ℝ) * f x + (g x - 1 / 2))) :=
      (hLatPA _ _ hf hhi).2.2.2
    have hmax : IsGlobalPA (fun x =>
        max ((1 / 2 : ℝ) * f x - (g x - 1 / 2)) (min (f x) ((1 / 2 : ℝ) * f x + (g x - 1 / 2)))) :=
      (hLatPA _ _ hlo hmin).2.2.1
    convert hmax using 1
    ext x
    unfold trapCoord
    dsimp only
    have hdiv : f x / 2 = (1 / 2 : ℝ) * f x := by ring
    rw [hdiv]

  have hEquivIntOfPlus1 : ∀ {G : ℝ × ℝ → ℝ × ℝ},
      (∀ θ z : ℝ, G (θ + 1, z) = ((G (θ, z)).1 + 1, (G (θ, z)).2)) →
      ∀ (k : ℤ) (θ z : ℝ), G (θ + (k : ℝ), z) = ((G (θ, z)).1 + (k : ℝ), (G (θ, z)).2) := by
    intro G hG1
    have hNat : ∀ (n : ℕ) (θ z : ℝ),
        G (θ + (n : ℝ), z) = ((G (θ, z)).1 + (n : ℝ), (G (θ, z)).2) := by
      intro n
      induction n with
      | zero => intro θ z; simp
      | succ n ih =>
          intro θ z
          have hadd : θ + ((n + 1 : ℕ) : ℝ) = (θ + (n : ℝ)) + 1 := by push_cast; ring
          rw [hadd, hG1, ih θ z]
          ext
          · dsimp only; push_cast; ring
          · rfl
    intro k θ z
    rcases k with n | n
    · exact_mod_cast hNat n θ z
    · have hcast : (Int.negSucc n : ℝ) = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      have hback := hNat (n + 1) (θ + -((n + 1 : ℕ) : ℝ)) z
      have hcancel : θ + -((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) = θ := by ring
      rw [hcancel] at hback
      have h1 : (G (θ + -((n + 1 : ℕ) : ℝ), z)).1 = (G (θ, z)).1 + -((n + 1 : ℕ) : ℝ) := by
        have h1' := congrArg Prod.fst hback
        dsimp only at h1'
        linarith
      have h2 : (G (θ + -((n + 1 : ℕ) : ℝ), z)).2 = (G (θ, z)).2 :=
        (congrArg Prod.snd hback).symm
      exact Prod.ext h1 h2

  have hTrap1 : ∀ ρ : ℝ, 1 ≤ ρ → ρ ≤ 2 → 2 * trapCoord 1 (ρ / 2) = ρ := by
    intro ρ h1 h2
    unfold trapCoord
    dsimp only
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    ring

  have hTrapNeg1 : ∀ ρ : ℝ, 1 ≤ ρ → ρ ≤ 2 → 2 * trapCoord (-1) (ρ / 2) = -ρ := by
    intro ρ h1 h2
    unfold trapCoord
    dsimp only
    rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    ring

  let quarterOmega2D : ℤ → ℝ × ℝ → ℝ × ℝ := fun m qz =>
    let k : ℤ := m / 4
    let j : ℤ := m % 4
    let ρ : ℝ := 3 / 2 + (8 / 3) * qz.2
    let s : ℝ := qz.1 - (k : ℝ)
    if j = 0 then (ρ, 2 * trapCoord (-1 + 8 * s) (ρ / 2))
    else if j = 1 then (2 * trapCoord (3 - 8 * s) (ρ / 2), ρ)
    else if j = 2 then (-ρ, 2 * trapCoord (5 - 8 * s) (ρ / 2))
    else (2 * trapCoord (-7 + 8 * s) (ρ / 2), -ρ)

  have hQuarter_eq : ∀ (m : ℤ) (θ z : ℝ),
      (m : ℝ) / 4 ≤ θ → θ ≤ ((m : ℝ) + 1) / 4 → |z| ≤ 3 / 16 →
      quarterOmega2D m (θ, z) = omega2D (θ, z) := by
    intro m θ z hθ_lo hθ_hi hz
    let k : ℤ := m / 4
    let j : ℤ := m % 4
    have hm_div : 4 * k + j = m := Int.mul_ediv_add_emod m 4
    have hj0 : 0 ≤ j := Int.emod_nonneg m (by omega)
    have hj4 : j < 4 := Int.emod_lt_of_pos m (by omega)
    have hm_real : (m : ℝ) = 4 * (k : ℝ) + (j : ℝ) := by exact_mod_cast hm_div.symm
    let ρ : ℝ := 3 / 2 + (8 / 3) * z
    rcases abs_le.mp hz with ⟨hz_lo, hz_hi⟩
    have hρ1 : 1 ≤ ρ := by dsimp only [ρ]; linarith
    have hρ2 : ρ ≤ 2 := by dsimp only [ρ]; linarith
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases lt_or_eq_of_le hθ_hi with hθ_lt | rfl
    · have hk_lo : (k : ℝ) ≤ θ := by
        have hj_r : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj0
        linarith [hm_real]
      have hk_hi : θ < (k : ℝ) + 1 := by
        have hj_r : (j : ℝ) ≤ 3 := by exact_mod_cast (show j ≤ 3 by omega)
        linarith [hm_real]
      have hfl : Int.floor θ = k := Int.floor_eq_iff.mpr ⟨hk_lo, hk_hi⟩
      dsimp only [quarterOmega2D, omega2D]
      change (if j = 0 then (ρ, 2 * trapCoord (-1 + 8 * (θ - (k : ℝ))) (ρ / 2))
        else if j = 1 then (2 * trapCoord (3 - 8 * (θ - (k : ℝ))) (ρ / 2), ρ)
        else if j = 2 then (-ρ, 2 * trapCoord (5 - 8 * (θ - (k : ℝ))) (ρ / 2))
        else (2 * trapCoord (-7 + 8 * (θ - (k : ℝ))) (ρ / 2), -ρ)) = _
      rw [hfl]
      rcases hj_cases with hj_eq | hj_eq | hj_eq | hj_eq
      · have hj_r : (j : ℝ) = 0 := by exact_mod_cast hj_eq
        rw [ite_eq_left hj_eq, ite_eq_left (by linarith [hm_real, hj_r] : θ - (k : ℝ) < 1 / 4)]
      · have hj_r : (j : ℝ) = 1 := by exact_mod_cast hj_eq
        rw [ite_eq_right (by omega), ite_eq_left hj_eq,
          ite_eq_right (by linarith [hm_real, hj_r] : ¬ (θ - (k : ℝ) < 1 / 4)),
          ite_eq_left (by linarith [hm_real, hj_r] : θ - (k : ℝ) < 1 / 2)]
      · have hj_r : (j : ℝ) = 2 := by exact_mod_cast hj_eq
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hj_eq,
          ite_eq_right (by linarith [hm_real, hj_r] : ¬ (θ - (k : ℝ) < 1 / 4)),
          ite_eq_right (by linarith [hm_real, hj_r] : ¬ (θ - (k : ℝ) < 1 / 2)),
          ite_eq_left (by linarith [hm_real, hj_r] : θ - (k : ℝ) < 3 / 4)]
      · have hj_r : (j : ℝ) = 3 := by exact_mod_cast hj_eq
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by linarith [hm_real, hj_r] : ¬ (θ - (k : ℝ) < 1 / 4)),
          ite_eq_right (by linarith [hm_real, hj_r] : ¬ (θ - (k : ℝ) < 1 / 2)),
          ite_eq_right (by linarith [hm_real, hj_r] : ¬ (θ - (k : ℝ) < 3 / 4))]
    · rcases hj_cases with hj_eq | hj_eq | hj_eq | hj_eq
      · have hj_r : (j : ℝ) = 0 := by exact_mod_cast hj_eq
        have hθ_val : ((m : ℝ) + 1) / 4 = (k : ℝ) + 1 / 4 := by linarith [hm_real, hj_r]
        have hfl : Int.floor (((m : ℝ) + 1) / 4) = k :=
          Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
        dsimp only [quarterOmega2D, omega2D]
        change (if j = 0 then (ρ, 2 * trapCoord (-1 + 8 * (((m : ℝ) + 1) / 4 - (k : ℝ))) (ρ / 2))
          else _) = _
        rw [ite_eq_left hj_eq, hfl]
        have hs : ((m : ℝ) + 1) / 4 - (k : ℝ) = 1 / 4 := by linarith
        rw [hs, ite_eq_right (by norm_num : ¬ ((1 / 4 : ℝ) < 1 / 4)),
          ite_eq_left (by norm_num : (1 / 4 : ℝ) < 1 / 2)]
        have harg1 : (-1 : ℝ) + 8 * (1 / 4) = 1 := by norm_num
        have harg2 : (3 : ℝ) - 8 * (1 / 4) = 1 := by norm_num
        rw [harg1, harg2, hTrap1 ρ hρ1 hρ2]
      · have hj_r : (j : ℝ) = 1 := by exact_mod_cast hj_eq
        have hθ_val : ((m : ℝ) + 1) / 4 = (k : ℝ) + 1 / 2 := by linarith [hm_real, hj_r]
        have hfl : Int.floor (((m : ℝ) + 1) / 4) = k :=
          Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
        dsimp only [quarterOmega2D, omega2D]
        change (if j = 0 then _ else if j = 1 then
          (2 * trapCoord (3 - 8 * (((m : ℝ) + 1) / 4 - (k : ℝ))) (ρ / 2), ρ) else _) = _
        rw [ite_eq_right (by omega), ite_eq_left hj_eq, hfl]
        have hs : ((m : ℝ) + 1) / 4 - (k : ℝ) = 1 / 2 := by linarith
        rw [hs, ite_eq_right (by norm_num : ¬ ((1 / 2 : ℝ) < 1 / 4)),
          ite_eq_right (by norm_num : ¬ ((1 / 2 : ℝ) < 1 / 2)),
          ite_eq_left (by norm_num : (1 / 2 : ℝ) < 3 / 4)]
        have harg1 : (3 : ℝ) - 8 * (1 / 2) = -1 := by norm_num
        have harg2 : (5 : ℝ) - 8 * (1 / 2) = 1 := by norm_num
        rw [harg1, harg2, hTrapNeg1 ρ hρ1 hρ2, hTrap1 ρ hρ1 hρ2]
      · have hj_r : (j : ℝ) = 2 := by exact_mod_cast hj_eq
        have hθ_val : ((m : ℝ) + 1) / 4 = (k : ℝ) + 3 / 4 := by linarith [hm_real, hj_r]
        have hfl : Int.floor (((m : ℝ) + 1) / 4) = k :=
          Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
        dsimp only [quarterOmega2D, omega2D]
        change (if j = 0 then _ else if j = 1 then _ else if j = 2 then
          (-ρ, 2 * trapCoord (5 - 8 * (((m : ℝ) + 1) / 4 - (k : ℝ))) (ρ / 2)) else _) = _
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hj_eq, hfl]
        have hs : ((m : ℝ) + 1) / 4 - (k : ℝ) = 3 / 4 := by linarith
        rw [hs, ite_eq_right (by norm_num : ¬ ((3 / 4 : ℝ) < 1 / 4)),
          ite_eq_right (by norm_num : ¬ ((3 / 4 : ℝ) < 1 / 2)),
          ite_eq_right (by norm_num : ¬ ((3 / 4 : ℝ) < 3 / 4))]
        have harg1 : (5 : ℝ) - 8 * (3 / 4) = -1 := by norm_num
        have harg2 : (-7 : ℝ) + 8 * (3 / 4) = -1 := by norm_num
        rw [harg1, harg2, hTrapNeg1 ρ hρ1 hρ2]
      · have hj_r : (j : ℝ) = 3 := by exact_mod_cast hj_eq
        have hθ_val : ((m : ℝ) + 1) / 4 = (k : ℝ) + 1 := by linarith [hm_real, hj_r]
        have hfl : Int.floor (((m : ℝ) + 1) / 4) = k + 1 := by
          rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
        dsimp only [quarterOmega2D, omega2D]
        change (if j = 0 then _ else if j = 1 then _ else if j = 2 then _ else
          (2 * trapCoord (-7 + 8 * (((m : ℝ) + 1) / 4 - (k : ℝ))) (ρ / 2), -ρ)) = _
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hfl]
        have hs1 : ((m : ℝ) + 1) / 4 - (k : ℝ) = 1 := by linarith
        have hs2 : ((m : ℝ) + 1) / 4 - ((k + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
        rw [hs1, hs2, ite_eq_left (by norm_num : (0 : ℝ) < 1 / 4)]
        have harg1 : (-7 : ℝ) + 8 * 1 = 1 := by norm_num
        have harg2 : (-1 : ℝ) + 8 * 0 = -1 := by norm_num
        rw [harg1, harg2, hTrap1 ρ hρ1 hρ2, hTrapNeg1 ρ hρ1 hρ2]

  have hPA_quarter : ∀ m : ℤ,
      IsPiecewiseAffineMapOn (stripSlab3 ((m : ℝ) / 4) (((m : ℝ) + 1) / 4))
        (liftStrip2D omega2D) := by
    intro m
    let k : ℤ := m / 4
    let j : ℤ := m % 4
    have hρ_pa : IsGlobalPA (fun p => 3 / 2 + (8 / 3 : ℝ) * p 1) :=
      (hLatPA _ _ (hGPA_const (3 / 2)) (hSmulPA (8 / 3) _ (hGPA_coord 1))).1
    have hρ2_pa : IsGlobalPA (fun p => (1 / 2 : ℝ) * (3 / 2 + (8 / 3 : ℝ) * p 1)) :=
      hSmulPA (1 / 2) _ hρ_pa
    have hnegρ_pa : IsGlobalPA (fun p => (-1 : ℝ) * (3 / 2 + (8 / 3 : ℝ) * p 1)) :=
      hSmulPA (-1) _ hρ_pa
    have hs_pa : IsGlobalPA (fun p => p 0 - (k : ℝ)) :=
      (hLatPA _ _ (hGPA_coord 0) (hGPA_const (k : ℝ))).2.1
    have h8s_pa : IsGlobalPA (fun p => (8 : ℝ) * (p 0 - (k : ℝ))) :=
      hSmulPA 8 _ hs_pa
    have ht0_pa : IsGlobalPA (fun p =>
        (2 : ℝ) * trapCoord (-1 + (8 : ℝ) * (p 0 - (k : ℝ)))
          ((1 / 2 : ℝ) * (3 / 2 + (8 / 3 : ℝ) * p 1))) :=
      hSmulPA 2 _ (hGPA_trap ((hLatPA _ _ (hGPA_const (-1)) h8s_pa).1) hρ2_pa)
    have ht1_pa : IsGlobalPA (fun p =>
        (2 : ℝ) * trapCoord (3 - (8 : ℝ) * (p 0 - (k : ℝ)))
          ((1 / 2 : ℝ) * (3 / 2 + (8 / 3 : ℝ) * p 1))) :=
      hSmulPA 2 _ (hGPA_trap ((hLatPA _ _ (hGPA_const 3) h8s_pa).2.1) hρ2_pa)
    have ht2_pa : IsGlobalPA (fun p =>
        (2 : ℝ) * trapCoord (5 - (8 : ℝ) * (p 0 - (k : ℝ)))
          ((1 / 2 : ℝ) * (3 / 2 + (8 / 3 : ℝ) * p 1))) :=
      hSmulPA 2 _ (hGPA_trap ((hLatPA _ _ (hGPA_const 5) h8s_pa).2.1) hρ2_pa)
    have ht3_pa : IsGlobalPA (fun p =>
        (2 : ℝ) * trapCoord (-7 + (8 : ℝ) * (p 0 - (k : ℝ)))
          ((1 / 2 : ℝ) * (3 / 2 + (8 / 3 : ℝ) * p 1))) :=
      hSmulPA 2 _ (hGPA_trap ((hLatPA _ _ (hGPA_const (-7)) h8s_pa).1) hρ2_pa)
    let f₀ : R3 → ℝ :=
      if j = 0 then fun p => 3 / 2 + (8 / 3 : ℝ) * p 1
      else if j = 1 then fun p => (2 : ℝ) * trapCoord (3 - (8 : ℝ) * (p 0 - (k : ℝ)))
        ((1 / 2 : ℝ) * (3 / 2 + (8 / 3 : ℝ) * p 1))
      else if j = 2 then fun p => (-1 : ℝ) * (3 / 2 + (8 / 3 : ℝ) * p 1)
      else fun p => (2 : ℝ) * trapCoord (-7 + (8 : ℝ) * (p 0 - (k : ℝ)))
        ((1 / 2 : ℝ) * (3 / 2 + (8 / 3 : ℝ) * p 1))
    let f₁ : R3 → ℝ :=
      if j = 0 then fun p => (2 : ℝ) * trapCoord (-1 + (8 : ℝ) * (p 0 - (k : ℝ)))
        ((1 / 2 : ℝ) * (3 / 2 + (8 / 3 : ℝ) * p 1))
      else if j = 1 then fun p => 3 / 2 + (8 / 3 : ℝ) * p 1
      else if j = 2 then fun p => (2 : ℝ) * trapCoord (5 - (8 : ℝ) * (p 0 - (k : ℝ)))
        ((1 / 2 : ℝ) * (3 / 2 + (8 / 3 : ℝ) * p 1))
      else fun p => (-1 : ℝ) * (3 / 2 + (8 / 3 : ℝ) * p 1)
    have hf₀_pa : IsGlobalPA f₀ := by
      dsimp only [f₀]; split_ifs
      · exact hρ_pa
      · exact ht1_pa
      · exact hnegρ_pa
      · exact ht3_pa
    have hf₁_pa : IsGlobalPA f₁ := by
      dsimp only [f₁]; split_ifs
      · exact ht0_pa
      · exact hρ_pa
      · exact ht2_pa
      · exact hnegρ_pa
    have hPartQ : IsPolyCellPartition (stripSlab3 ((m : ℝ) / 4) (((m : ℝ) + 1) / 4))
        [boxCell3 ((m : ℝ) / 4) (((m : ℝ) + 1) / 4) (-(3 / 16)) (3 / 16) 0 1] := by
      rw [hSlab_eq_box]
      exact hPartBox (by linarith) (by norm_num) (by norm_num)
    have hPA_mk := hMkPA _ _ f₀ f₁ (fun p => p 2) hPartQ hf₀_pa hf₁_pa (hGPA_coord 2)
    refine hPACongr hPA_mk ?_
    intro p hp
    dsimp only [liftStrip2D]
    rw [← hQuarter_eq m (p 0) (p 1) hp.1 hp.2.1 hp.2.2.1]
    have hhalf : (3 / 2 + (8 / 3 : ℝ) * p 1) / 2 =
        (1 / 2 : ℝ) * (3 / 2 + (8 / 3 : ℝ) * p 1) := by ring
    have hneg : -(3 / 2 + (8 / 3 : ℝ) * p 1) =
        (-1 : ℝ) * (3 / 2 + (8 / 3 : ℝ) * p 1) := by ring
    apply hR3_ext
    · change (quarterOmega2D m (p 0, p 1)).1 = f₀ p
      dsimp only [quarterOmega2D, f₀, k, j]
      split_ifs
      · rfl
      · dsimp only; rw [hhalf]
      · dsimp only; rw [hneg]
      · dsimp only; rw [hhalf]
    · change (quarterOmega2D m (p 0, p 1)).2 = f₁ p
      dsimp only [quarterOmega2D, f₁, k, j]
      split_ifs
      · dsimp only; rw [hhalf]
      · rfl
      · dsimp only; rw [hhalf]
      · dsimp only; rw [hneg]
    · rfl

  have hSlabUnion : ∀ {a b c : ℝ}, a ≤ b → b ≤ c →
      stripSlab3 a b ∪ stripSlab3 b c = stripSlab3 a c := by
    intro a b c hab hbc
    ext p
    simp only [stripSlab3, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨h1, h2, hr⟩ | ⟨h1, h2, hr⟩)
      · exact ⟨h1, le_trans h2 hbc, hr⟩
      · exact ⟨le_trans hab h1, h2, hr⟩
    · rintro ⟨h1, h2, hr⟩
      rcases le_total (p 0) b with hle | hge
      · exact Or.inl ⟨h1, hle, hr⟩
      · exact Or.inr ⟨hge, h2, hr⟩

  have hPA_quarters_nat : ∀ (m₀ : ℤ) (n : ℕ),
      IsPiecewiseAffineMapOn
        (stripSlab3 ((m₀ : ℝ) / 4) (((m₀ : ℝ) + ((n + 1 : ℕ) : ℝ)) / 4))
        (liftStrip2D omega2D) := by
    intro m₀ n
    induction n with
    | zero =>
        simpa using hPA_quarter m₀
    | succ n ih =>
        let b : ℝ := ((m₀ : ℝ) + ((n + 1 : ℕ) : ℝ)) / 4
        let c : ℝ := ((m₀ : ℝ) + ((n + 1 + 1 : ℕ) : ℝ)) / 4
        have hstep : IsPiecewiseAffineMapOn (stripSlab3 b c) (liftStrip2D omega2D) := by
          have hm1 := hPA_quarter (m₀ + (n + 1 : ℕ))
          have hb_eq : (((m₀ + (n + 1 : ℕ) : ℤ) : ℝ) / 4) = b := by dsimp [b]; push_cast; ring
          have hc_eq : ((((m₀ + (n + 1 : ℕ) : ℤ) : ℝ) + 1) / 4) = c := by
            dsimp [c]; push_cast; ring
          rwa [hb_eq, hc_eq] at hm1
        have hCl1 : IsClosed (stripSlab3 ((m₀ : ℝ) / 4) b) := by
          rw [hSlab_eq_box]; exact hClosedBox _ _ _ _ _ _
        have hCl2 : IsClosed (stripSlab3 b c) := by
          rw [hSlab_eq_box]; exact hClosedBox _ _ _ _ _ _
        have hDisj : Disjoint (interior (stripSlab3 ((m₀ : ℝ) / 4) b))
            (interior (stripSlab3 b c)) :=
          hDisjCoord 0 b (fun _ hx => hx.2.1) (fun _ hx => hx.1)
        have hPasted := hPastePA hCl1 hCl2 hDisj ih hstep (Set.eqOn_refl _ _) (Set.eqOn_refl _ _)
        have hnn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hab : (m₀ : ℝ) / 4 ≤ b := by dsimp only [b]; linarith
        have hbc : b ≤ c := by dsimp only [b, c]; push_cast; linarith
        rwa [hSlabUnion hab hbc] at hPasted

  have hPA_omega_symm : ∀ (K : ℕ), 1 ≤ K →
      IsPiecewiseAffineMapOn (stripSlab3 (-(K : ℝ)) (K : ℝ)) (liftStrip2D omega2D) := by
    intro K hK
    have h := hPA_quarters_nat (-(4 * (K : ℤ))) (8 * K - 1)
    have h1 : (((-(4 * (K : ℤ)) : ℤ) : ℝ) / 4) = -(K : ℝ) := by push_cast; ring
    have h2 : (((-(4 * (K : ℤ)) : ℤ) : ℝ) + ((8 * K - 1 + 1 : ℕ) : ℝ)) / 4 = (K : ℝ) := by
      have hsub : 8 * K - 1 + 1 = 8 * K := by omega
      rw [hsub]; push_cast; ring
    rwa [h1, h2] at h

  let W_mid : Set R3 := stripBandBox3 (-(5 / 32)) (5 / 32)
  have hComp_Wmid : IsCompact W_mid := by
    dsimp only [W_mid]; rw [hBand_eq_box]; exact hCompactBox _ _ _ _ _ _
  have hNe_Wmid : W_mid.Nonempty := by
    refine ⟨BraidClosure.mkR3 0 0 0, ?_⟩
    change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 ∧ -(5 / 32 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 5 / 32 ∧
      (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1
    norm_num
  have hCont_band0 : ContinuousOn (fun p : R3 => |(liftStrip2D f_band p) 0|) W_mid :=
    ((hCont_coord 0).abs).comp_continuousOn hPA_band.1
  obtain ⟨p_m0, _, hp_m0⟩ := hComp_Wmid.exists_isMaxOn hNe_Wmid hCont_band0
  have hp_m0' : ∀ p ∈ W_mid, |(liftStrip2D f_band p) 0| ≤ |(liftStrip2D f_band p_m0) 0| :=
    isMaxOn_iff.mp hp_m0
  let B₀ : ℝ := |(liftStrip2D f_band p_m0) 0|
  have hB₀_nonneg : 0 ≤ B₀ := abs_nonneg _
  let K₀ : ℕ := (Int.floor B₀).toNat + 1
  have hK₀_ge1 : 1 ≤ K₀ := by dsimp [K₀]; omega
  have hB₀_le_K₀ : B₀ ≤ (K₀ : ℝ) := by
    have hfl_nn : 0 ≤ Int.floor B₀ := Int.floor_nonneg.mpr hB₀_nonneg
    have htoNat : ((Int.floor B₀).toNat : ℤ) = Int.floor B₀ := Int.toNat_of_nonneg hfl_nn
    have htoNat_r : ((Int.floor B₀).toNat : ℝ) = (Int.floor B₀ : ℝ) := by exact_mod_cast htoNat
    dsimp only [K₀]
    push_cast
    rw [htoNat_r]
    linarith [Int.lt_floor_add_one B₀]
  have hMaps_band : Set.MapsTo (liftStrip2D f_band) W_mid (stripSlab3 (-(K₀ : ℝ)) (K₀ : ℝ)) := by
    intro p hp
    have h0_abs : |(liftStrip2D f_band p) 0| ≤ (K₀ : ℝ) := le_trans (hp_m0' p hp) hB₀_le_K₀
    rcases abs_le.mp h0_abs with ⟨h0_lo, h0_hi⟩
    have hz_abs : |p 1| ≤ 5 / 32 := abs_le.mpr ⟨hp.2.2.1, hp.2.2.2.1⟩
    have h1_lt : |(f_band (p 0, p 1)).2| < 1 / 16 := hBound_band (p 0) (p 1) hz_abs
    have h1_le : |(liftStrip2D f_band p) 1| ≤ 3 / 16 := by
      change |(f_band (p 0, p 1)).2| ≤ 3 / 16
      linarith
    exact ⟨h0_lo, h0_hi, h1_le, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  have hComp_K₀ : IsCompact (stripSlab3 (-(K₀ : ℝ)) (K₀ : ℝ)) := by
    rw [hSlab_eq_box]; exact hCompactBox _ _ _ _ _ _
  have hPA_comp_mid : IsPiecewiseAffineMapOn W_mid
      (fun p => liftStrip2D omega2D (liftStrip2D f_band p)) :=
    hPAOpen.2.1 W_mid (stripSlab3 (-(K₀ : ℝ)) (K₀ : ℝ))
      (liftStrip2D f_band) (liftStrip2D omega2D)
      hComp_Wmid hComp_K₀ hMaps_band hPA_band (hPA_omega_symm K₀ hK₀_ge1)
  have hPA_mid : IsPiecewiseAffineMapOn W_mid (liftStrip2D Φ_2D) := by
    refine hPACongr hPA_comp_mid ?_
    intro p hp
    have hz_abs : |p 1| ≤ 5 / 32 := abs_le.mpr ⟨hp.2.2.1, hp.2.2.2.1⟩
    dsimp only [liftStrip2D]
    change BraidClosure.mkR3 (Φ_2D (p 0, p 1)).1 (Φ_2D (p 0, p 1)).2 (p 2) =
      BraidClosure.mkR3
        (omega2D ((f_band (p 0, p 1)).1, (f_band (p 0, p 1)).2)).1
        (omega2D ((f_band (p 0, p 1)).1, (f_band (p 0, p 1)).2)).2 (p 2)
    rw [Prod.mk.eta, hΦ_mid (p 0) (p 1) hz_abs]

  have hBandUnion : ∀ {a b c : ℝ}, a ≤ b → b ≤ c →
      stripBandBox3 a b ∪ stripBandBox3 b c = stripBandBox3 a c := by
    intro a b c hab hbc
    ext p
    simp only [stripBandBox3, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨h0a, h0b, h1a, h1b, hr⟩ | ⟨h0a, h0b, h1a, h1b, hr⟩)
      · exact ⟨h0a, h0b, h1a, le_trans h1b hbc, hr⟩
      · exact ⟨h0a, h0b, le_trans hab h1a, h1b, hr⟩
    · rintro ⟨h0a, h0b, h1a, h1b, hr⟩
      rcases le_total (p 1) b with hle | hge
      · exact Or.inl ⟨h0a, h0b, h1a, hle, hr⟩
      · exact Or.inr ⟨h0a, h0b, hge, h1b, hr⟩

  have hPA_lomid : IsPiecewiseAffineMapOn (stripBandBox3 (-(3 / 16)) (5 / 32))
      (liftStrip2D Φ_2D) := by
    rw [← hBandUnion (by norm_num : (-(3 / 16) : ℝ) ≤ -(5 / 32)) (by norm_num)]
    refine hPastePA ?_ ?_ ?_ hPA_lo hPA_mid (Set.eqOn_refl _ _) (Set.eqOn_refl _ _)
    · rw [hBand_eq_box]; exact hClosedBox _ _ _ _ _ _
    · rw [hBand_eq_box]; exact hClosedBox _ _ _ _ _ _
    · exact hDisjCoord 1 (-(5 / 32)) (fun _ hx => hx.2.2.2.1) (fun _ hx => hx.2.2.1)

  have hPA_Φ01 : IsPiecewiseAffineMapOn (stripSlab3 0 1) (liftStrip2D Φ_2D) := by
    rw [← hBand316_eq_slab, ← hBandUnion (by norm_num : (-(3 / 16) : ℝ) ≤ 5 / 32) (by norm_num)]
    refine hPastePA ?_ ?_ ?_ hPA_lomid hPA_hi (Set.eqOn_refl _ _) (Set.eqOn_refl _ _)
    · rw [hBand_eq_box]; exact hClosedBox _ _ _ _ _ _
    · rw [hBand_eq_box]; exact hClosedBox _ _ _ _ _ _
    · exact hDisjCoord 1 (5 / 32) (fun _ hx => hx.2.2.2.1) (fun _ hx => hx.2.2.1)

  have hΦ_per_nat : ∀ (n : ℕ) (θ z : ℝ), Φ_2D (θ + (n : ℝ), z) = Φ_2D (θ, z) := by
    intro n
    induction n with
    | zero => intro θ z; simp
    | succ n ih =>
        intro θ z
        have hadd : θ + ((n + 1 : ℕ) : ℝ) = (θ + (n : ℝ)) + 1 := by push_cast; ring
        rw [hadd, hΦ_per, ih θ z]

  have hΦ_per_int : ∀ (k : ℤ) (θ z : ℝ), Φ_2D (θ + (k : ℝ), z) = Φ_2D (θ, z) := by
    intro k θ z
    rcases k with n | n
    · exact_mod_cast hΦ_per_nat n θ z
    · have hcast : (Int.negSucc n : ℝ) = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      have hback := hΦ_per_nat (n + 1) (θ + -((n + 1 : ℕ) : ℝ)) z
      have hcancel : θ + -((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) = θ := by ring
      rw [hcancel] at hback
      exact hback.symm

  let shiftAff : ℤ → (R3 →ᵃ[ℝ] R3) := fun k =>
    AffineMap.id ℝ R3 + AffineMap.const ℝ R3 (BraidClosure.mkR3 (k : ℝ) 0 0)

  have hShift_coords : ∀ (k : ℤ) (p : R3),
      (shiftAff k p) 0 = p 0 + (k : ℝ) ∧
      (shiftAff k p) 1 = p 1 ∧
      (shiftAff k p) 2 = p 2 := by
    intro k p
    refine ⟨?_, ?_, ?_⟩
    · change p 0 + (k : ℝ) = p 0 + (k : ℝ); rfl
    · change p 1 + 0 = p 1; ring
    · change p 2 + 0 = p 2; ring

  have hSingleAffPA : ∀ {X : Set R3} {cells_X : List PolyCell3} (L : R3 →ᵃ[ℝ] R3),
      IsPolyCellPartition X cells_X → IsPiecewiseAffineMapOn X L := by
    intro X cells_X L hPart
    exact ⟨L.continuous_of_finiteDimensional.continuousOn,
      cells_X, hPart, fun _ _ => ⟨L, Set.eqOn_refl L _⟩⟩

  have hCompAffLeft : ∀ {X : Set R3} {F : R3 → R3} (L : R3 →ᵃ[ℝ] R3),
      IsPiecewiseAffineMapOn X F → IsPiecewiseAffineMapOn X (fun x => L (F x)) := by
    intro X F L hPA
    obtain ⟨cells, hPart, hAff⟩ := hPA.2
    refine ⟨L.continuous_of_finiteDimensional.comp_continuousOn hPA.1, cells, hPart, ?_⟩
    intro H hH
    obtain ⟨A, hA⟩ := hAff H hH
    exact ⟨L.comp A, fun x hx => congrArg L (hA hx)⟩

  have hPA_Φ12 : IsPiecewiseAffineMapOn (stripSlab3 1 2) (liftStrip2D Φ_2D) := by
    have hPart12 : IsPolyCellPartition (stripSlab3 1 2)
        [boxCell3 1 2 (-(3 / 16)) (3 / 16) 0 1] := by
      rw [hSlab_eq_box]; exact hPartBox (by norm_num) (by norm_num) (by norm_num)
    have hComp12 : IsCompact (stripSlab3 1 2) := by
      rw [hSlab_eq_box]; exact hCompactBox _ _ _ _ _ _
    have hComp01 : IsCompact (stripSlab3 0 1) := by
      rw [hSlab_eq_box]; exact hCompactBox _ _ _ _ _ _
    have hMaps_sh : Set.MapsTo (shiftAff (-1)) (stripSlab3 1 2) (stripSlab3 0 1) := by
      intro p hp
      obtain ⟨hc0, hc1, hc2⟩ := hShift_coords (-1) p
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hc0]; push_cast; linarith [hp.1]
      · rw [hc0]; push_cast; linarith [hp.2.1]
      · rw [hc1]; exact hp.2.2.1
      · rw [hc2]; exact hp.2.2.2.1
      · rw [hc2]; exact hp.2.2.2.2
    have hPA_comp := hPAOpen.2.1 (stripSlab3 1 2) (stripSlab3 0 1)
      (shiftAff (-1)) (liftStrip2D Φ_2D) hComp12 hComp01 hMaps_sh
      (hSingleAffPA (shiftAff (-1)) hPart12) hPA_Φ01
    refine hPACongr hPA_comp ?_
    intro p _
    obtain ⟨hc0, hc1, hc2⟩ := hShift_coords (-1) p
    dsimp only [liftStrip2D]
    rw [hc0, hc1, hc2, hΦ_per_int (-1) (p 0) (p 1)]

  have hPA_Φ02 : IsPiecewiseAffineMapOn (stripSlab3 0 2) (liftStrip2D Φ_2D) := by
    rw [← hSlabUnion (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)]
    refine hPastePA ?_ ?_ ?_ hPA_Φ01 hPA_Φ12 (Set.eqOn_refl _ _) (Set.eqOn_refl _ _)
    · rw [hSlab_eq_box]; exact hClosedBox _ _ _ _ _ _
    · rw [hSlab_eq_box]; exact hClosedBox _ _ _ _ _ _
    · exact hDisjCoord 0 1 (fun _ hx => hx.2.1) (fun _ hx => hx.1)

  have hOpen_subslab : ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ 2 → b - a < 1 →
      IsOpen {y : ℝ × ℝ | ∃ θ ∈ Set.Ioo a b, ∃ z ∈ Set.Ioo (-(3 / 16) : ℝ) (3 / 16),
        Φ_2D (θ, z) = y} := by
    intro a b ha0 hab hb2 hlen
    have hSub : stripSlab3 a b ⊆ stripSlab3 0 2 := fun p hp =>
      ⟨le_trans ha0 hp.1, le_trans hp.2.1 hb2, hp.2.2⟩
    have hPart_ab : IsPolyCellPartition (stripSlab3 a b)
        [boxCell3 a b (-(3 / 16)) (3 / 16) 0 1] := by
      rw [hSlab_eq_box]; exact hPartBox hab (by norm_num) (by norm_num)
    have hComp_ab : IsCompact (stripSlab3 a b) := by
      rw [hSlab_eq_box]; exact hCompactBox _ _ _ _ _ _
    have hPA_ab : IsPiecewiseAffineMapOn (stripSlab3 a b) (liftStrip2D Φ_2D) :=
      hPAOpen.2.2.1 (stripSlab3 0 2) (stripSlab3 a b) _ (liftStrip2D Φ_2D) hPA_Φ02 hSub hPart_ab
    have hInj_ab : Set.InjOn (liftStrip2D Φ_2D) (stripSlab3 a b) := by
      intro p hp q hq hEq
      have h0 : (Φ_2D (p 0, p 1)).1 = (Φ_2D (q 0, q 1)).1 := congrArg (fun v : R3 => v 0) hEq
      have h1 : (Φ_2D (p 0, p 1)).2 = (Φ_2D (q 0, q 1)).2 := congrArg (fun v : R3 => v 1) hEq
      have h2 : p 2 = q 2 := by
        change (liftStrip2D Φ_2D p) 2 = (liftStrip2D Φ_2D q) 2
        exact congrArg (fun v : R3 => v 2) hEq
      have hp1_mem : p 1 ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16) := abs_le.mp hp.2.2.1
      have hq1_mem : q 1 ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16) := abs_le.mp hq.2.2.1
      obtain ⟨k, hk, hz_eq⟩ := hΦ_inj (p 0) (q 0) (p 1) hp1_mem (q 1) hq1_mem (Prod.ext h0 h1)
      have hk_lt1 : (k : ℝ) < 1 := by linarith [hp.2.1, hq.1]
      have hk_gt_neg1 : (-1 : ℝ) < (k : ℝ) := by linarith [hp.1, hq.2.1]
      have hk_hi : k < 1 := by exact_mod_cast hk_lt1
      have hk_lo : -1 < k := by exact_mod_cast hk_gt_neg1
      have hk0 : k = 0 := by omega
      have hp0_eq : p 0 = q 0 := by rw [hk0] at hk; push_cast at hk; linarith
      exact hR3_ext hp0_eq hz_eq h2
    have hOpen3 := (hPAOpen.1 (stripSlab3 a b) (liftStrip2D Φ_2D) hComp_ab hPA_ab hInj_ab).1
    let ι2 : ℝ × ℝ → R3 := fun y => BraidClosure.mkR3 y.1 y.2 (1 / 2)
    have hCont_ι2 : Continuous ι2 :=
      hCont_mkR3 continuous_fst continuous_snd continuous_const
    have hOpen_pre : IsOpen (ι2 ⁻¹' ((liftStrip2D Φ_2D) '' interior (stripSlab3 a b))) :=
      hOpen3.preimage hCont_ι2
    convert hOpen_pre using 1
    ext y
    rw [hSlab_eq_box, hIntBox]
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image, openBoxSet3]
    constructor
    · rintro ⟨θ, ⟨hθa, hθb⟩, z, ⟨hza, hzb⟩, rfl⟩
      refine ⟨BraidClosure.mkR3 θ z (1 / 2), ?_, ?_⟩
      · exact ⟨hθa, hθb, hza, hzb, by rw [hMk2]; norm_num, by rw [hMk2]; norm_num⟩
      · apply hR3_ext <;> rfl
    · rintro ⟨p, ⟨hp0a, hp0b, hp1a, hp1b, _, _⟩, hp_eq⟩
      refine ⟨p 0, ⟨hp0a, hp0b⟩, p 1, ⟨hp1a, hp1b⟩, ?_⟩
      have hy1 : (Φ_2D (p 0, p 1)).1 = y.1 := congrArg (fun v : R3 => v 0) hp_eq
      have hy2 : (Φ_2D (p 0, p 1)).2 = y.2 := congrArg (fun v : R3 => v 1) hp_eq
      exact Prod.ext hy1 hy2

  let U_img : Set (ℝ × ℝ) :=
    {y : ℝ × ℝ | ∃ θ : ℝ, ∃ z ∈ Set.Ioo (-(3 / 16) : ℝ) (3 / 16), Φ_2D (θ, z) = y}
  have hOpen_Uimg : IsOpen U_img := by
    have hOpen1 := hOpen_subslab (by norm_num : (0 : ℝ) ≤ 0)
      (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num) (by norm_num)
    have hOpen2 := hOpen_subslab (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 5 / 4) (by norm_num) (by norm_num)
    have hEq_union : U_img =
        {y : ℝ × ℝ | ∃ θ ∈ Set.Ioo (0 : ℝ) (3 / 4),
          ∃ z ∈ Set.Ioo (-(3 / 16) : ℝ) (3 / 16), Φ_2D (θ, z) = y} ∪
        {y : ℝ × ℝ | ∃ θ ∈ Set.Ioo (1 / 2 : ℝ) (5 / 4),
          ∃ z ∈ Set.Ioo (-(3 / 16) : ℝ) (3 / 16), Φ_2D (θ, z) = y} := by
      ext y
      simp only [U_img, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨θ, z, hz, rfl⟩
        let k : ℤ := Int.floor θ
        let u : ℝ := θ - (k : ℝ)
        have hu0 : 0 ≤ u := by dsimp only [u, k]; linarith [Int.floor_le θ]
        have hu1 : u < 1 := by dsimp only [u, k]; linarith [Int.lt_floor_add_one θ]
        have hΦ_u : Φ_2D (u, z) = Φ_2D (θ, z) := by
          have hθ : θ = u + (k : ℝ) := by dsimp only [u]; ring
          conv_rhs => rw [hθ, hΦ_per_int k u z]
        by_cases h14 : u < 1 / 4
        · right
          refine ⟨u + 1, ⟨by linarith, by linarith⟩, z, hz, ?_⟩
          rw [hΦ_per u z, hΦ_u]
        · by_cases h12 : u ≤ 1 / 2
          · left
            exact ⟨u, ⟨by linarith, by linarith⟩, z, hz, hΦ_u⟩
          · right
            exact ⟨u, ⟨by linarith, by linarith⟩, z, hz, hΦ_u⟩
      · rintro (⟨θ, _, z, hz, rfl⟩ | ⟨θ, _, z, hz, rfl⟩)
        · exact ⟨θ, z, hz, rfl⟩
        · exact ⟨θ, z, hz, rfl⟩
    rw [hEq_union]
    exact hOpen1.union hOpen2

  have hBdry_char : ∀ (θ : ℝ) (z : ℝ), z ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16) →
      (max (|(Φ_2D (θ, z)).1|) (|(Φ_2D (θ, z)).2|) = 1 ↔ z = -(3 / 16)) ∧
      (max (|(Φ_2D (θ, z)).1|) (|(Φ_2D (θ, z)).2|) = 2 ↔ z = 3 / 16) := by
    intro θ z hz
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro hmax1
      obtain ⟨θ', z', hz', hEq⟩ := hOmg_surj (Φ_2D (θ, z)) (hΦ_ann θ z hz)
      have hnorm := (hOmg_norm θ' z' hz').1
      rw [hEq, hmax1] at hnorm
      have hz'_eq : z' = -(3 / 16) := by linarith
      rw [hz'_eq, ← (hΦ_bdry θ').1] at hEq
      obtain ⟨_, _, hz_eq⟩ := hΦ_inj θ' θ (-(3 / 16)) ⟨le_rfl, by norm_num⟩ z hz hEq
      exact hz_eq.symm
    · rintro rfl
      rw [(hΦ_bdry θ).1, (hOmg_norm θ (-(3 / 16)) ⟨le_rfl, by norm_num⟩).1]
      ring
    · intro hmax2
      obtain ⟨θ', z', hz', hEq⟩ := hOmg_surj (Φ_2D (θ, z)) (hΦ_ann θ z hz)
      have hnorm := (hOmg_norm θ' z' hz').1
      rw [hEq, hmax2] at hnorm
      have hz'_eq : z' = 3 / 16 := by linarith
      rw [hz'_eq, ← (hΦ_bdry θ').2] at hEq
      obtain ⟨_, _, hz_eq⟩ := hΦ_inj θ' θ (3 / 16) ⟨by norm_num, le_rfl⟩ z hz hEq
      exact hz_eq.symm
    · rintro rfl
      rw [(hΦ_bdry θ).2, (hOmg_norm θ (3 / 16) ⟨by norm_num, le_rfl⟩).1]
      ring

  let D₀₁ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-(3 / 16) : ℝ) (3 / 16)
  have hCont_Φ_D01 : ContinuousOn Φ_2D D₀₁ := by
    let ι₀ : ℝ × ℝ → R3 := fun q => BraidClosure.mkR3 q.1 q.2 0
    have hCont_ι₀ : Continuous ι₀ :=
      hCont_mkR3 continuous_fst continuous_snd continuous_const
    have hMaps_ι₀ : Set.MapsTo ι₀ D₀₁ (stripSlab3 0 1) := fun q hq =>
      ⟨hq.1.1, hq.1.2, abs_le.mpr hq.2,
       by dsimp only [ι₀]; rw [hMk2],
       by dsimp only [ι₀]; rw [hMk2]; norm_num⟩
    have hCont3 : ContinuousOn (fun q => liftStrip2D Φ_2D (ι₀ q)) D₀₁ :=
      hPA_Φ01.1.comp hCont_ι₀.continuousOn hMaps_ι₀
    exact ((hCont_coord 0).comp_continuousOn hCont3).prodMk
      ((hCont_coord 1).comp_continuousOn hCont3)

  let K_img : Set (ℝ × ℝ) := Φ_2D '' D₀₁
  have hClosed_Kimg : IsClosed K_img :=
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hCont_Φ_D01).isClosed

  let Ω_open : Set (ℝ × ℝ) :=
    {y : ℝ × ℝ | 1 < max (|y.1|) (|y.2|) ∧ max (|y.1|) (|y.2|) < 2}
  have hPreconn_Ω : IsPreconnected Ω_open := by
    let R_E : Set (ℝ × ℝ) := Set.Ioo (1 : ℝ) 2 ×ˢ Set.Ioo (-2 : ℝ) 2
    let R_N : Set (ℝ × ℝ) := Set.Ioo (-2 : ℝ) 2 ×ˢ Set.Ioo (1 : ℝ) 2
    let R_W : Set (ℝ × ℝ) := Set.Ioo (-2 : ℝ) (-1) ×ˢ Set.Ioo (-2 : ℝ) 2
    let R_S : Set (ℝ × ℝ) := Set.Ioo (-2 : ℝ) 2 ×ˢ Set.Ioo (-2 : ℝ) (-1)
    have hPE : IsPreconnected R_E := isPreconnected_Ioo.prod isPreconnected_Ioo
    have hPN : IsPreconnected R_N := isPreconnected_Ioo.prod isPreconnected_Ioo
    have hPW : IsPreconnected R_W := isPreconnected_Ioo.prod isPreconnected_Ioo
    have hPS : IsPreconnected R_S := isPreconnected_Ioo.prod isPreconnected_Ioo
    have hEN : IsPreconnected (R_E ∪ R_N) :=
      hPE.union (3 / 2, 3 / 2) ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
        ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩ hPN
    have hENW : IsPreconnected ((R_E ∪ R_N) ∪ R_W) :=
      hEN.union (-(3 / 2), 3 / 2)
        (Or.inr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩)
        ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩ hPW
    have hENWS : IsPreconnected (((R_E ∪ R_N) ∪ R_W) ∪ R_S) :=
      hENW.union (-(3 / 2), -(3 / 2))
        (Or.inr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩)
        ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩ hPS
    have hEq_Ω : Ω_open = (((R_E ∪ R_N) ∪ R_W) ∪ R_S) := by
      ext ⟨x, y⟩
      simp only [Ω_open, R_E, R_N, R_W, R_S, Set.mem_ofPred_eq, Set.mem_union,
        Set.mem_prod, Set.mem_Ioo]
      constructor
      · rintro ⟨hgt1, hlt2⟩
        have hx_abs : |x| < 2 := lt_of_le_of_lt (le_max_left _ _) hlt2
        have hy_abs : |y| < 2 := lt_of_le_of_lt (le_max_right _ _) hlt2
        rcases abs_lt.mp hx_abs with ⟨hx_lo, hx_hi⟩
        rcases abs_lt.mp hy_abs with ⟨hy_lo, hy_hi⟩
        rcases lt_max_iff.mp hgt1 with hx1 | hy1
        · rcases lt_abs.mp hx1 with hxp | hxn
          · left; left; left; exact ⟨⟨hxp, hx_hi⟩, ⟨hy_lo, hy_hi⟩⟩
          · left; right; exact ⟨⟨hx_lo, by linarith⟩, ⟨hy_lo, hy_hi⟩⟩
        · rcases lt_abs.mp hy1 with hyp | hyn
          · left; left; right; exact ⟨⟨hx_lo, hx_hi⟩, ⟨hyp, hy_hi⟩⟩
          · right; exact ⟨⟨hx_lo, hx_hi⟩, ⟨hy_lo, by linarith⟩⟩
      · intro h
        rcases h with (((⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ | ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩) |
          ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩) | ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩)
        · exact ⟨lt_of_lt_of_le (by linarith [le_abs_self x]) (le_max_left _ _),
            max_lt (abs_lt.mpr ⟨by linarith, hx2⟩) (abs_lt.mpr ⟨hy1, hy2⟩)⟩
        · exact ⟨lt_of_lt_of_le (by linarith [le_abs_self y]) (le_max_right _ _),
            max_lt (abs_lt.mpr ⟨hx1, hx2⟩) (abs_lt.mpr ⟨by linarith, hy2⟩)⟩
        · exact ⟨lt_of_lt_of_le (by linarith [neg_le_abs x]) (le_max_left _ _),
            max_lt (abs_lt.mpr ⟨hx1, by linarith⟩) (abs_lt.mpr ⟨hy1, hy2⟩)⟩
        · exact ⟨lt_of_lt_of_le (by linarith [neg_le_abs y]) (le_max_right _ _),
            max_lt (abs_lt.mpr ⟨hx1, hx2⟩) (abs_lt.mpr ⟨hy1, by linarith⟩)⟩
    rwa [hEq_Ω]

  have hU_sub_K : U_img ⊆ K_img := by
    rintro _ ⟨θ, z, hz, rfl⟩
    let k : ℤ := Int.floor θ
    let u : ℝ := θ - (k : ℝ)
    refine ⟨(u, z), ⟨⟨by dsimp only [u, k]; linarith [Int.floor_le θ],
      by dsimp only [u, k]; linarith [Int.lt_floor_add_one θ]⟩, ⟨le_of_lt hz.1, le_of_lt hz.2⟩⟩, ?_⟩
    have hθ : θ = u + (k : ℝ) := by dsimp only [u]; ring
    conv_rhs => rw [hθ, hΦ_per_int k u z]

  have hU_sub_Ω : U_img ⊆ Ω_open := by
    rintro _ ⟨θ, z, hz, rfl⟩
    have hz_cc : z ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16) := ⟨le_of_lt hz.1, le_of_lt hz.2⟩
    have hann := hΦ_ann θ z hz_cc
    have hne1 : max (|(Φ_2D (θ, z)).1|) (|(Φ_2D (θ, z)).2|) ≠ 1 :=
      fun h1 => by linarith [(hBdry_char θ z hz_cc).1.mp h1, hz.1]
    have hne2 : max (|(Φ_2D (θ, z)).1|) (|(Φ_2D (θ, z)).2|) ≠ 2 :=
      fun h2 => by linarith [(hBdry_char θ z hz_cc).2.mp h2, hz.2]
    exact ⟨lt_of_le_of_ne hann.1 hne1.symm, lt_of_le_of_ne hann.2 hne2⟩

  have hΩ_union : Ω_open ⊆ U_img ∪ K_imgᶜ := by
    intro y hy
    by_cases hyK : y ∈ K_img
    · left
      rcases hyK with ⟨⟨θ, z⟩, ⟨_, hz⟩, rfl⟩
      have hne1 : z ≠ -(3 / 16) := fun hz1 => by
        have hm := (hBdry_char θ z hz).1.mpr hz1
        linarith [hy.1]
      have hne2 : z ≠ 3 / 16 := fun hz2 => by
        have hm := (hBdry_char θ z hz).2.mpr hz2
        linarith [hy.2]
      exact ⟨θ, z, ⟨lt_of_le_of_ne hz.1 hne1.symm, lt_of_le_of_ne hz.2 hne2⟩, rfl⟩
    · exact Or.inr hyK

  have hDisj_UK : Disjoint U_img K_imgᶜ :=
    Set.disjoint_left.mpr (fun _ hyU hyKc => hyKc (hU_sub_K hyU))

  have hInter_ΩU : (Ω_open ∩ U_img).Nonempty := by
    have h0_in_U : Φ_2D (0, 0) ∈ U_img := ⟨0, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
    exact ⟨Φ_2D (0, 0), hU_sub_Ω h0_in_U, h0_in_U⟩

  have hΩ_sub_U : Ω_open ⊆ U_img :=
    hPreconn_Ω.subset_left_of_subset_union hOpen_Uimg hClosed_Kimg.isOpen_compl
      hDisj_UK hΩ_union hInter_ΩU

  have hSurj_Φ : ∀ y ∈ annulusSq12,
      ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∃ z ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16), Φ_2D (θ, z) = y := by
    intro y hy
    have hRaw : ∃ θ : ℝ, ∃ z ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16), Φ_2D (θ, z) = y := by
      rcases lt_or_eq_of_le hy.1 with hgt1 | heq1
      · rcases lt_or_eq_of_le hy.2 with hlt2 | heq2
        · obtain ⟨θ, z, hz, hEq⟩ := hΩ_sub_U ⟨hgt1, hlt2⟩
          exact ⟨θ, z, ⟨le_of_lt hz.1, le_of_lt hz.2⟩, hEq⟩
        · obtain ⟨θ, z, hz, hEq⟩ := hOmg_surj y hy
          have hnorm := (hOmg_norm θ z hz).1
          rw [hEq, heq2] at hnorm
          have hz_eq : z = 3 / 16 := by linarith
          rw [hz_eq, ← (hΦ_bdry θ).2] at hEq
          exact ⟨θ, 3 / 16, ⟨by norm_num, le_rfl⟩, hEq⟩
      · obtain ⟨θ, z, hz, hEq⟩ := hOmg_surj y hy
        have hnorm := (hOmg_norm θ z hz).1
        rw [hEq, ← heq1] at hnorm
        have hz_eq : z = -(3 / 16) := by linarith
        rw [hz_eq, ← (hΦ_bdry θ).1] at hEq
        exact ⟨θ, -(3 / 16), ⟨le_rfl, by norm_num⟩, hEq⟩
    obtain ⟨θ, z, hz, rfl⟩ := hRaw
    let k : ℤ := Int.floor θ
    let u : ℝ := θ - (k : ℝ)
    refine ⟨u, ⟨by dsimp only [u, k]; linarith [Int.floor_le θ],
      by dsimp only [u, k]; linarith [Int.lt_floor_add_one θ]⟩, z, hz, ?_⟩
    have hθ : θ = u + (k : ℝ) := by dsimp only [u]; ring
    conv_rhs => rw [hθ, hΦ_per_int k u z]

  letI : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  let cov : IsCoveringMap (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) :=
    AddCircle.isCoveringMap_coe (1 : ℝ)

  have hMk_add_int : ∀ (x : ℝ) (m : ℤ),
      (QuotientAddGroup.mk (x + (m : ℝ)) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk x := by
    intro x m
    change ((x + (m : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ))
    rw [AddCircle.coe_add (1 : ℝ) x (m : ℝ)]
    have hm0 : ((m : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m, by simp⟩
    rw [hm0, add_zero]

  have hMk_zero_int : ∀ x : ℝ,
      (QuotientAddGroup.mk x : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (0 : ℝ) →
      ∃ m : ℤ, x = (m : ℝ) := by
    intro x hx
    have hx0 : (x : AddCircle (1 : ℝ)) = 0 := by simpa using hx
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hx0
    exact ⟨m, by simpa using hm.symm⟩

  let D_waist : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-(5 / 32) : ℝ) (5 / 32)
  have hCont_band_D : ContinuousOn f_band D_waist := by
    let ι₀ : ℝ × ℝ → R3 := fun q => BraidClosure.mkR3 q.1 q.2 0
    have hCont_ι₀ : Continuous ι₀ :=
      hCont_mkR3 continuous_fst continuous_snd continuous_const
    have hMaps_ι₀ : Set.MapsTo ι₀ D_waist (stripBandBox3 (-(5 / 32)) (5 / 32)) := fun q hq =>
      ⟨hq.1.1, hq.1.2, hq.2.1, hq.2.2,
       by dsimp only [ι₀]; rw [hMk2],
       by dsimp only [ι₀]; rw [hMk2]; norm_num⟩
    have hCont3 : ContinuousOn (fun q => liftStrip2D f_band (ι₀ q)) D_waist :=
      hPA_band.1.comp hCont_ι₀.continuousOn hMaps_ι₀
    exact ((hCont_coord 0).comp_continuousOn hCont3).prodMk
      ((hCont_coord 1).comp_continuousOn hCont3)

  let scaleArg : ↑unitInterval × ↥D₀₁ → ℝ × ℝ := fun p => (p.2.1.1, (p.1 : ℝ) * p.2.1.2)
  have hCont_scale : Continuous scaleArg :=
    ((continuous_fst.comp continuous_subtype_val).comp continuous_snd).prodMk
      ((continuous_subtype_val.comp continuous_fst).mul
        ((continuous_snd.comp continuous_subtype_val).comp continuous_snd))
  have hMem_scale : ∀ p : ↑unitInterval × ↥D₀₁, scaleArg p ∈ D₀₁ := by
    intro p
    have hs0 : (0 : ℝ) ≤ (p.1 : ℝ) := unitInterval.nonneg p.1
    have hs1 : (p.1 : ℝ) ≤ 1 := unitInterval.le_one p.1
    rcases p.2.2.2 with ⟨hz_lo, hz_hi⟩
    exact ⟨p.2.2.1, ⟨by nlinarith, by nlinarith⟩⟩
  have hCont_Φ_scale : Continuous (Φ_2D ∘ scaleArg) :=
    hCont_Φ_D01.comp_continuous hCont_scale hMem_scale
  have hMem_ann_scale : ∀ p : ↑unitInterval × ↥D₀₁, (Φ_2D ∘ scaleArg) p ∈ annulusSq12 :=
    fun p => hΦ_ann _ _ (hMem_scale p).2

  let H_map : C(↑unitInterval × ↥D₀₁, AddCircle (1 : ℝ)) :=
    ⟨Θ_cir ∘ (Φ_2D ∘ scaleArg), hΘ_cont.comp_continuous hCont_Φ_scale hMem_ann_scale⟩

  let baseArg : ↥D₀₁ → ℝ × ℝ := fun a => (a.1.1, 0)
  have hCont_base : Continuous baseArg :=
    (continuous_fst.comp continuous_subtype_val).prodMk continuous_const
  have hMem_base : ∀ a : ↥D₀₁, baseArg a ∈ D_waist :=
    fun a => ⟨a.2.1, ⟨by norm_num, by norm_num⟩⟩
  let f₀_map : C(↥D₀₁, ℝ) :=
    ⟨Prod.fst ∘ (f_band ∘ baseArg),
      continuous_fst.comp (hCont_band_D.comp_continuous hCont_base hMem_base)⟩

  have hH0 : ∀ a : ↥D₀₁, H_map (0, a) = QuotientAddGroup.mk (f₀_map a) := by
    intro a
    change Θ_cir (Φ_2D (a.1.1, (0 : ℝ) * a.1.2)) = QuotientAddGroup.mk (f_band (a.1.1, 0)).1
    rw [zero_mul, hΦ_mid a.1.1 0 (by norm_num)]
    have hbz : (f_band (a.1.1, 0)).2 ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16) := by
      rcases abs_lt.mp (hBound_band a.1.1 0 (by norm_num)) with ⟨hlo, hhi⟩
      exact ⟨by linarith, by linarith⟩
    simpa only [Prod.mk.eta] using hΘ_omg (f_band (a.1.1, 0)).1 (f_band (a.1.1, 0)).2 hbz

  let H_tilde : C(↑unitInterval × ↥D₀₁, ℝ) := cov.liftHomotopy H_map f₀_map hH0

  let clampD : ℝ × ℝ → ℝ × ℝ := fun q =>
    (max 0 (min 1 q.1), max (-(3 / 16)) (min (3 / 16) q.2))
  have hCont_clamp : Continuous clampD :=
    (continuous_const.max (continuous_const.min continuous_fst)).prodMk
      (continuous_const.max (continuous_const.min continuous_snd))
  have hClamp_mem : ∀ q : ℝ × ℝ, clampD q ∈ D₀₁ := fun q =>
    ⟨⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩,
     ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
  have hClamp_id : ∀ q ∈ D₀₁, clampD q = q := by
    rintro ⟨θ, z⟩ ⟨⟨hθ0, hθ1⟩, ⟨hz0, hz1⟩⟩
    dsimp only [clampD]
    rw [min_eq_right hθ1, max_eq_right hθ0, min_eq_right hz1, max_eq_right hz0]

  let θ_lift₀ : ℝ × ℝ → ℝ := fun q => H_tilde (1, ⟨clampD q, hClamp_mem q⟩)
  have hCont_θ0 : Continuous θ_lift₀ :=
    H_tilde.continuous.comp (continuous_const.prodMk (hCont_clamp.subtype_mk hClamp_mem))

  have hLift_D01 : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16),
      QuotientAddGroup.mk (θ_lift₀ (θ, z)) = Θ_cir (Φ_2D (θ, z)) := by
    intro θ hθ z hz
    have hq : (θ, z) ∈ D₀₁ := ⟨hθ, hz⟩
    have hcl : (⟨clampD (θ, z), hClamp_mem (θ, z)⟩ : ↥D₀₁) = ⟨(θ, z), hq⟩ :=
      Subtype.ext (hClamp_id (θ, z) hq)
    dsimp only [θ_lift₀]
    rw [hcl]
    have hl : (QuotientAddGroup.mk (H_tilde (1, ⟨(θ, z), hq⟩)) : AddCircle (1 : ℝ)) =
        H_map (1, ⟨(θ, z), hq⟩) :=
      congrFun (cov.liftHomotopy_lifts H_map f₀_map hH0) (1, ⟨(θ, z), hq⟩)
    rw [hl]
    change Θ_cir (Φ_2D (θ, (1 : ℝ) * z)) = Θ_cir (Φ_2D (θ, z))
    rw [one_mul]

  let a₀_pt : ↥D₀₁ := ⟨(0, 0), ⟨⟨le_rfl, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
  have hθ0_00 : θ_lift₀ (0, 0) = (f_band (0, 0)).1 := by
    have hEq_s := cov.eq_of_comp_eq
      (g₁ := fun s : unitInterval => H_tilde (s, a₀_pt))
      (g₂ := fun _ : unitInterval => (f_band (0, 0)).1)
      (H_tilde.continuous.comp (continuous_id.prodMk continuous_const))
      continuous_const
      (by
        ext s
        have hl : (QuotientAddGroup.mk (H_tilde (s, a₀_pt)) : AddCircle (1 : ℝ)) =
            H_map (s, a₀_pt) :=
          congrFun (cov.liftHomotopy_lifts H_map f₀_map hH0) (s, a₀_pt)
        dsimp only [Function.comp]
        rw [hl]
        change Θ_cir (Φ_2D (0, (s : ℝ) * 0)) = QuotientAddGroup.mk (f_band (0, 0)).1
        have h0a : Θ_cir (Φ_2D (0, (0 : ℝ) * 0)) = QuotientAddGroup.mk (f_band (0, 0)).1 :=
          hH0 a₀_pt
        rw [mul_zero]
        rw [zero_mul] at h0a
        exact h0a)
      (0 : unitInterval)
      (cov.liftHomotopy_zero H_map f₀_map hH0 a₀_pt)
    have h1 := congrFun hEq_s (1 : unitInterval)
    have hcl : (⟨clampD (0, 0), hClamp_mem (0, 0)⟩ : ↥D₀₁) = a₀_pt :=
      Subtype.ext (hClamp_id (0, 0) a₀_pt.2)
    dsimp only [θ_lift₀]
    rw [hcl]
    exact h1

  have hθ0_waist : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℝ, |z| ≤ 5 / 32 →
      θ_lift₀ (θ, z) = (f_band (θ, z)).1 := by
    letI : PreconnectedSpace ↥D_waist :=
      isPreconnected_iff_preconnectedSpace.mp (isPreconnected_Icc.prod isPreconnected_Icc)
    let w₀ : ↥D_waist := ⟨(0, 0), ⟨⟨le_rfl, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
    have hEq_w := cov.eq_of_comp_eq
      (hCont_θ0.comp continuous_subtype_val)
      (continuous_fst.comp (hCont_band_D.comp_continuous continuous_subtype_val (fun w => w.2)))
      (by
        ext w
        dsimp only [Function.comp]
        rw [hLift_D01 w.1.1 w.2.1 w.1.2 ⟨by linarith [w.2.2.1], by linarith [w.2.2.2]⟩,
          hΦ_mid w.1.1 w.1.2 (abs_le.mpr w.2.2)]
        have hbz : (f_band w.1).2 ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16) := by
          rcases abs_lt.mp (hBound_band w.1.1 w.1.2 (abs_le.mpr w.2.2)) with ⟨hlo, hhi⟩
          exact ⟨by linarith, by linarith⟩
        simpa only [Prod.mk.eta] using hΘ_omg (f_band w.1).1 (f_band w.1).2 hbz)
      w₀
      hθ0_00
    intro θ hθ z hz
    exact congrFun hEq_w ⟨(θ, z), ⟨hθ, abs_le.mp hz⟩⟩

  have hθ0_seam : ∀ z ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16),
      θ_lift₀ (1, z) = θ_lift₀ (0, z) + 1 := by
    let I_316 : Set ℝ := Set.Icc (-(3 / 16) : ℝ) (3 / 16)
    letI : PreconnectedSpace ↥I_316 :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    let z₀ : ↥I_316 := ⟨0, ⟨by norm_num, by norm_num⟩⟩
    have hEq_z := cov.eq_of_comp_eq
      (g₁ := fun z : ↥I_316 => θ_lift₀ (1, z.1))
      (g₂ := fun z : ↥I_316 => θ_lift₀ (0, z.1) + 1)
      (hCont_θ0.comp (continuous_const.prodMk continuous_subtype_val))
      ((hCont_θ0.comp (continuous_const.prodMk continuous_subtype_val)).add continuous_const)
      (by
        ext z
        dsimp only [Function.comp]
        have hL : QuotientAddGroup.mk (θ_lift₀ (1, z.1)) = Θ_cir (Φ_2D (0, z.1)) := by
          rw [hLift_D01 1 ⟨by norm_num, le_rfl⟩ z.1 z.2]
          have h10 : Φ_2D (1, z.1) = Φ_2D (0, z.1) := by simpa using hΦ_per 0 z.1
          rw [h10]
        have hR : QuotientAddGroup.mk (θ_lift₀ (0, z.1) + 1) = Θ_cir (Φ_2D (0, z.1)) := by
          have hadd1 := hMk_add_int (θ_lift₀ (0, z.1)) 1
          push_cast at hadd1
          rw [hadd1, hLift_D01 0 ⟨le_rfl, by norm_num⟩ z.1 z.2]
        rw [hL, hR])
      z₀
      (by
        dsimp only [z₀]
        rw [hθ0_waist 1 ⟨by norm_num, le_rfl⟩ 0 (by norm_num),
          hθ0_waist 0 ⟨le_rfl, by norm_num⟩ 0 (by norm_num)]
        have heq10 := congrArg Prod.fst (hEquiv_band 0 0)
        dsimp only at heq10
        simpa using heq10)
    intro z hz
    exact congrFun hEq_z ⟨z, hz⟩

  have hBdry_shift_lift : ∀ z_s ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16),
      (∀ θ : ℝ, Φ_2D (θ, z_s) = omega2D (θ, z_s)) →
      ∃ m : ℤ, ∀ θ ∈ Set.Icc (0 : ℝ) 1, θ_lift₀ (θ, z_s) = θ + (m : ℝ) := by
    intro z_s hzs hbdry
    have h0_proj : (QuotientAddGroup.mk (θ_lift₀ (0, z_s)) : AddCircle (1 : ℝ)) =
        QuotientAddGroup.mk (0 : ℝ) := by
      rw [hLift_D01 0 ⟨le_rfl, by norm_num⟩ z_s hzs, hbdry 0, hΘ_omg 0 z_s hzs]
    obtain ⟨m, hm0⟩ := hMk_zero_int (θ_lift₀ (0, z_s)) h0_proj
    refine ⟨m, ?_⟩
    let I_01 : Set ℝ := Set.Icc (0 : ℝ) 1
    letI : PreconnectedSpace ↥I_01 :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    let t₀ : ↥I_01 := ⟨0, ⟨le_rfl, by norm_num⟩⟩
    have hEq_t := cov.eq_of_comp_eq
      (g₁ := fun t : ↥I_01 => θ_lift₀ (t.1, z_s))
      (g₂ := fun t : ↥I_01 => t.1 + (m : ℝ))
      (hCont_θ0.comp (continuous_subtype_val.prodMk continuous_const))
      (continuous_subtype_val.add continuous_const)
      (by
        ext t
        dsimp only [Function.comp]
        rw [hLift_D01 t.1 t.2 z_s hzs, hbdry t.1, hΘ_omg t.1 z_s hzs, hMk_add_int t.1 m])
      t₀
      (by dsimp only [t₀]; rw [hm0, zero_add])
    intro θ hθ
    exact congrFun hEq_t ⟨θ, hθ⟩

  obtain ⟨m_lo, hm_lo⟩ := hBdry_shift_lift (-(3 / 16)) ⟨le_rfl, by norm_num⟩
    (fun θ => (hΦ_bdry θ).1)
  obtain ⟨m_hi, hm_hi⟩ := hBdry_shift_lift (3 / 16) ⟨by norm_num, le_rfl⟩
    (fun θ => (hΦ_bdry θ).2)

  let Φ_raw : ℝ × ℝ → ℝ × ℝ := fun q =>
    (θ_lift₀ (q.1 - (Int.floor q.1 : ℝ), q.2) + (Int.floor q.1 : ℝ),
     (3 / 8 : ℝ) * (max (|(Φ_2D q).1|) (|(Φ_2D q).2|) - 3 / 2))

  have hEquiv_raw : ∀ θ z : ℝ, Φ_raw (θ + 1, z) = ((Φ_raw (θ, z)).1 + 1, (Φ_raw (θ, z)).2) := by
    intro θ z
    dsimp only [Φ_raw]
    have hfl : (Int.floor (θ + 1) : ℝ) = (Int.floor θ : ℝ) + 1 := by
      rw [Int.floor_add_one]; push_cast; rfl
    have hsub : θ + 1 - ((Int.floor θ : ℝ) + 1) = θ - (Int.floor θ : ℝ) := by ring
    rw [hfl, hsub, hΦ_per θ z]
    ext
    · dsimp only; ring
    · rfl

  have hEquiv_raw_int : ∀ (k : ℤ) (θ z : ℝ),
      Φ_raw (θ + (k : ℝ), z) = ((Φ_raw (θ, z)).1 + (k : ℝ), (Φ_raw (θ, z)).2) :=
    hEquivIntOfPlus1 hEquiv_raw

  let Φ_lift : ℝ × ℝ → ℝ × ℝ := fun q =>
    (θ_lift₀ q, (3 / 8 : ℝ) * (max (|(Φ_2D q).1|) (|(Φ_2D q).2|) - 3 / 2))

  have hRaw_eq_lift : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16),
      Φ_raw (θ, z) = Φ_lift (θ, z) := by
    intro θ hθ z hz
    dsimp only [Φ_raw, Φ_lift]
    rcases lt_or_eq_of_le hθ.2 with hlt1 | rfl
    · have hfl : Int.floor θ = 0 := by
        rw [Int.floor_eq_iff]; push_cast; exact ⟨hθ.1, by linarith⟩
      rw [hfl]
      simp
    · have hfl : Int.floor (1 : ℝ) = 1 := by norm_num
      rw [hfl]
      push_cast
      rw [sub_self, ← hθ0_seam z hz]

  have hPA_Φ_band316 : IsPiecewiseAffineMapOn (stripBandBox3 (-(3 / 16)) (3 / 16))
      (liftStrip2D Φ_2D) := by
    rwa [hBand316_eq_slab]

  obtain ⟨hPull_omg, hPA_lift_band316⟩ :=
    hΘ_pull (-(3 / 16)) (3 / 16) Φ_2D θ_lift₀ le_rfl (by norm_num) le_rfl hPA_Φ_band316
      (fun θ hθ z hz => ⟨hΦ_ann θ z hz, hLift_D01 θ hθ z hz⟩)
      hCont_θ0.continuousOn

  have hPA_raw : IsPiecewiseAffineMapOn (stripSlab3 0 1) (liftStrip2D Φ_raw) := by
    rw [hBand316_eq_slab] at hPA_lift_band316
    refine hPACongr hPA_lift_band316 ?_
    intro p hp
    dsimp only [liftStrip2D]
    rw [hRaw_eq_lift (p 0) ⟨hp.1, hp.2.1⟩ (p 1) (abs_le.mp hp.2.2.1)]

  have hRaw_omg : ∀ (θ : ℝ) (z : ℝ), z ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16) →
      (Φ_raw (θ, z)).2 ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16) ∧
      omega2D (Φ_raw (θ, z)) = Φ_2D (θ, z) := by
    intro θ z hz
    let k : ℤ := Int.floor θ
    let u : ℝ := θ - (k : ℝ)
    have hu : u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by dsimp only [u, k]; linarith [Int.floor_le θ],
       by dsimp only [u, k]; linarith [Int.lt_floor_add_one θ]⟩
    have hθ : θ = u + (k : ℝ) := by dsimp only [u]; ring
    have hPull_u : (Φ_lift (u, z)).2 ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16) ∧
        omega2D (Φ_lift (u, z)) = Φ_2D (u, z) := hPull_omg u hu z hz
    rcases hPull_u with ⟨hz_mem, homg⟩
    rw [← hRaw_eq_lift u hu z hz] at hz_mem homg
    rw [hθ, hEquiv_raw_int k u z, hΦ_per_int k u z]
    refine ⟨hz_mem, ?_⟩
    rw [hOmg_per (Φ_raw (u, z)).1 (Φ_raw (u, z)).2 k, Prod.mk.eta, homg]

  have hWaist_raw : ∀ θ z : ℝ, |z| ≤ 5 / 32 → Φ_raw (θ, z) = f_band (θ, z) := by
    have hEquiv_band_int := hEquivIntOfPlus1 hEquiv_band
    intro θ z hz
    let k : ℤ := Int.floor θ
    let u : ℝ := θ - (k : ℝ)
    have hu : u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by dsimp only [u, k]; linarith [Int.floor_le θ],
       by dsimp only [u, k]; linarith [Int.lt_floor_add_one θ]⟩
    have hz_cc : z ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16) := by
      rcases abs_le.mp hz with ⟨hlo, hhi⟩; exact ⟨by linarith, by linarith⟩
    have hu_eq : Φ_raw (u, z) = f_band (u, z) := by
      rw [hRaw_eq_lift u hu z hz_cc]
      dsimp only [Φ_lift]
      rw [hθ0_waist u hu z hz, hΦ_mid u z hz]
      have hbz : (f_band (u, z)).2 ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16) := by
        rcases abs_lt.mp (hBound_band u z hz) with ⟨hlo, hhi⟩
        exact ⟨by linarith, by linarith⟩
      have hnorm := (hOmg_norm (f_band (u, z)).1 (f_band (u, z)).2 hbz).1
      rw [Prod.mk.eta] at hnorm
      rw [hnorm]
      ext
      · rfl
      · dsimp only; ring
    have hθ : θ = u + (k : ℝ) := by dsimp only [u]; ring
    rw [hθ, hEquiv_raw_int k u z, hEquiv_band_int k u z, hu_eq]

  have hBdry_raw : ∀ θ : ℝ,
      Φ_raw (θ, -(3 / 16)) = (θ + (m_lo : ℝ), -(3 / 16)) ∧
      Φ_raw (θ, 3 / 16) = (θ + (m_hi : ℝ), 3 / 16) := by
    intro θ
    let k : ℤ := Int.floor θ
    let u : ℝ := θ - (k : ℝ)
    have hu : u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by dsimp only [u, k]; linarith [Int.floor_le θ],
       by dsimp only [u, k]; linarith [Int.lt_floor_add_one θ]⟩
    have hθ : θ = u + (k : ℝ) := by dsimp only [u]; ring
    refine ⟨?_, ?_⟩
    · have hu_lo : Φ_raw (u, -(3 / 16)) = (u + (m_lo : ℝ), -(3 / 16)) := by
        rw [hRaw_eq_lift u hu (-(3 / 16)) ⟨le_rfl, by norm_num⟩]
        dsimp only [Φ_lift]
        rw [hm_lo u hu, (hΦ_bdry u).1, (hOmg_norm u (-(3 / 16)) ⟨le_rfl, by norm_num⟩).1]
        ext
        · rfl
        · dsimp only; ring
      conv_lhs => rw [hθ, hEquiv_raw_int k u (-(3 / 16)), hu_lo]
      ext
      · dsimp only [u]; ring
      · rfl
    · have hu_hi : Φ_raw (u, 3 / 16) = (u + (m_hi : ℝ), 3 / 16) := by
        rw [hRaw_eq_lift u hu (3 / 16) ⟨by norm_num, le_rfl⟩]
        dsimp only [Φ_lift]
        rw [hm_hi u hu, (hΦ_bdry u).2, (hOmg_norm u (3 / 16) ⟨by norm_num, le_rfl⟩).1]
        ext
        · rfl
        · dsimp only; ring
      conv_lhs => rw [hθ, hEquiv_raw_int k u (3 / 16), hu_hi]
      ext
      · dsimp only [u]; ring
      · rfl

  let S_316 : Set (ℝ × ℝ) := {q : ℝ × ℝ | |q.2| ≤ 3 / 16}
  have hBij_raw : Set.BijOn Φ_raw S_316 S_316 := by
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      exact abs_le.mpr (hRaw_omg q.1 q.2 (abs_le.mp hq)).1
    · rintro ⟨θ₁, z₁⟩ hz₁ ⟨θ₂, z₂⟩ hz₂ hEq
      have hz₁_cc : z₁ ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16) := abs_le.mp hz₁
      have hz₂_cc : z₂ ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16) := abs_le.mp hz₂
      have hΦ_eq : Φ_2D (θ₁, z₁) = Φ_2D (θ₂, z₂) := by
        rw [← (hRaw_omg θ₁ z₁ hz₁_cc).2, ← (hRaw_omg θ₂ z₂ hz₂_cc).2, hEq]
      obtain ⟨k, hk, rfl⟩ := hΦ_inj θ₁ θ₂ z₁ hz₁_cc z₂ hz₂_cc hΦ_eq
      have hθ₁ : θ₁ = θ₂ + (k : ℝ) := by linarith
      have h1 := congrArg Prod.fst hEq
      rw [hθ₁, hEquiv_raw_int k θ₂ z₁] at h1
      dsimp only at h1
      have hk0 : (k : ℝ) = 0 := by linarith
      exact Prod.ext (by linarith) rfl
    · rintro ⟨θ_t, z_t⟩ hzt
      have hzt_cc : z_t ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16) := abs_le.mp hzt
      obtain ⟨θ₀, _, z₀, hz₀, hΦ₀⟩ := hSurj_Φ (omega2D (θ_t, z_t)) (hOmg_norm θ_t z_t hzt_cc).2
      obtain ⟨hz_r, homg_r⟩ := hRaw_omg θ₀ z₀ hz₀
      rw [hΦ₀] at homg_r
      have homg_r' : omega2D ((Φ_raw (θ₀, z₀)).1, (Φ_raw (θ₀, z₀)).2) = omega2D (θ_t, z_t) := by
        simpa only [Prod.mk.eta] using homg_r
      obtain ⟨hz_eq, m, hm⟩ := hOmg_inj (Φ_raw (θ₀, z₀)).1 (Φ_raw (θ₀, z₀)).2
        θ_t z_t hz_r hzt_cc homg_r'
      refine ⟨(θ₀ + (-m : ℤ), z₀), abs_le.mpr hz₀, ?_⟩
      rw [hEquiv_raw_int (-m) θ₀ z₀]
      ext
      · dsimp only; push_cast; linarith
      · exact hz_eq

  have hExtendEquivSlabPA : ∀ {G : ℝ × ℝ → ℝ × ℝ},
      (∀ θ z : ℝ, G (θ + 1, z) = ((G (θ, z)).1 + 1, (G (θ, z)).2)) →
      IsPiecewiseAffineMapOn (stripSlab3 0 1) (liftStrip2D G) →
      ∀ (k₀ : ℤ) (n : ℕ),
        IsPiecewiseAffineMapOn
          (stripSlab3 (k₀ : ℝ) ((k₀ : ℝ) + ((n + 1 : ℕ) : ℝ)))
          (liftStrip2D G) := by
    intro G hG1 hPA01
    have hG_int := hEquivIntOfPlus1 hG1
    have hUnit : ∀ k : ℤ,
        IsPiecewiseAffineMapOn (stripSlab3 (k : ℝ) ((k : ℝ) + 1)) (liftStrip2D G) := by
      intro k
      have hPart_k : IsPolyCellPartition (stripSlab3 (k : ℝ) ((k : ℝ) + 1))
          [boxCell3 (k : ℝ) ((k : ℝ) + 1) (-(3 / 16)) (3 / 16) 0 1] := by
        rw [hSlab_eq_box]; exact hPartBox (by linarith) (by norm_num) (by norm_num)
      have hComp_k : IsCompact (stripSlab3 (k : ℝ) ((k : ℝ) + 1)) := by
        rw [hSlab_eq_box]; exact hCompactBox _ _ _ _ _ _
      have hComp01 : IsCompact (stripSlab3 0 1) := by
        rw [hSlab_eq_box]; exact hCompactBox _ _ _ _ _ _
      have hMaps_sh : Set.MapsTo (shiftAff (-k))
          (stripSlab3 (k : ℝ) ((k : ℝ) + 1)) (stripSlab3 0 1) := by
        intro p hp
        obtain ⟨hc0, hc1, hc2⟩ := hShift_coords (-k) p
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hc0]; push_cast; linarith [hp.1]
        · rw [hc0]; push_cast; linarith [hp.2.1]
        · rw [hc1]; exact hp.2.2.1
        · rw [hc2]; exact hp.2.2.2.1
        · rw [hc2]; exact hp.2.2.2.2
      have hPA_pre := hPAOpen.2.1 (stripSlab3 (k : ℝ) ((k : ℝ) + 1)) (stripSlab3 0 1)
        (shiftAff (-k)) (liftStrip2D G) hComp_k hComp01 hMaps_sh
        (hSingleAffPA (shiftAff (-k)) hPart_k) hPA01
      have hPA_post := hCompAffLeft (shiftAff k) hPA_pre
      refine hPACongr hPA_post ?_
      intro p _
      obtain ⟨hc0, hc1, hc2⟩ := hShift_coords (-k) p
      obtain ⟨hd0, hd1, hd2⟩ := hShift_coords k (liftStrip2D G (shiftAff (-k) p))
      apply hR3_ext
      · rw [hd0]
        change (G (p 0, p 1)).1 = (G ((shiftAff (-k) p) 0, (shiftAff (-k) p) 1)).1 + (k : ℝ)
        rw [hc0, hc1]
        have heq := congrArg Prod.fst (hG_int k (p 0 + ((-k : ℤ) : ℝ)) (p 1))
        dsimp only at heq
        have harg : p 0 + ((-k : ℤ) : ℝ) + (k : ℝ) = p 0 := by push_cast; ring
        rw [harg] at heq
        exact heq
      · rw [hd1]
        change (G (p 0, p 1)).2 = (G ((shiftAff (-k) p) 0, (shiftAff (-k) p) 1)).2
        rw [hc0, hc1]
        have heq := congrArg Prod.snd (hG_int k (p 0 + ((-k : ℤ) : ℝ)) (p 1))
        dsimp only at heq
        have harg : p 0 + ((-k : ℤ) : ℝ) + (k : ℝ) = p 0 := by push_cast; ring
        rw [harg] at heq
        exact heq
      · rw [hd2]
        change p 2 = (shiftAff (-k) p) 2
        exact hc2.symm
    intro k₀ n
    induction n with
    | zero =>
        simpa using hUnit k₀
    | succ n ih =>
        let b : ℝ := (k₀ : ℝ) + ((n + 1 : ℕ) : ℝ)
        let c : ℝ := (k₀ : ℝ) + ((n + 1 + 1 : ℕ) : ℝ)
        have hstep : IsPiecewiseAffineMapOn (stripSlab3 b c) (liftStrip2D G) := by
          have hm1 := hUnit (k₀ + (n + 1 : ℕ))
          have hb_eq : (((k₀ + (n + 1 : ℕ) : ℤ) : ℝ)) = b := by dsimp only [b]; push_cast; ring
          have hc_eq : (((k₀ + (n + 1 : ℕ) : ℤ) : ℝ) + 1) = c := by
            dsimp only [c]; push_cast; ring
          rwa [hc_eq, hb_eq] at hm1
        have hCl1 : IsClosed (stripSlab3 (k₀ : ℝ) b) := by
          rw [hSlab_eq_box]; exact hClosedBox _ _ _ _ _ _
        have hCl2 : IsClosed (stripSlab3 b c) := by
          rw [hSlab_eq_box]; exact hClosedBox _ _ _ _ _ _
        have hDisj : Disjoint (interior (stripSlab3 (k₀ : ℝ) b)) (interior (stripSlab3 b c)) :=
          hDisjCoord 0 b (fun _ hx => hx.2.1) (fun _ hx => hx.1)
        have hPasted := hPastePA hCl1 hCl2 hDisj ih hstep (Set.eqOn_refl _ _) (Set.eqOn_refl _ _)
        have hnn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hab : (k₀ : ℝ) ≤ b := by dsimp only [b]; linarith
        have hbc : b ≤ c := by dsimp only [b, c]; push_cast; linarith
        rwa [hSlabUnion hab hbc] at hPasted

  let twistSig : ℤ → ℤ → ℝ → ℝ := fun a b z =>
    (a : ℝ) * max 0 (-32 * (z + 5 / 32)) + (b : ℝ) * max 0 (32 * (z - 5 / 32))

  let T_shear : ℤ → ℤ → ℝ × ℝ → ℝ × ℝ := fun a b q =>
    (q.1 - twistSig a b q.2, q.2)

  have hShear_inv : ∀ (a b : ℤ) (q : ℝ × ℝ),
      T_shear (-a) (-b) (T_shear a b q) = q := by
    intro a b ⟨θ, z⟩
    dsimp only [T_shear, twistSig]
    ext
    · dsimp only; push_cast; ring
    · rfl

  have hShear_waist : ∀ (a b : ℤ) (θ z : ℝ), |z| ≤ 5 / 32 →
      T_shear a b (θ, z) = (θ, z) := by
    intro a b θ z hz
    rcases abs_le.mp hz with ⟨hlo, hhi⟩
    dsimp only [T_shear, twistSig]
    rw [max_eq_left (by linarith : -32 * (z + 5 / 32) ≤ 0),
      max_eq_left (by linarith : 32 * (z - 5 / 32) ≤ 0)]
    ext
    · dsimp only; ring
    · rfl

  have hShear_bdry : ∀ (a b : ℤ) (θ : ℝ),
      T_shear a b (θ, -(3 / 16)) = (θ - (a : ℝ), -(3 / 16)) ∧
      T_shear a b (θ, 3 / 16) = (θ - (b : ℝ), 3 / 16) := by
    intro a b θ
    dsimp only [T_shear, twistSig]
    refine ⟨?_, ?_⟩
    · have h1 : (-32 : ℝ) * (-(3 / 16) + 5 / 32) = 1 := by norm_num
      have h2 : (32 : ℝ) * (-(3 / 16) - 5 / 32) = -11 := by norm_num
      rw [h1, h2, max_eq_right (by norm_num : (0 : ℝ) ≤ 1),
        max_eq_left (by norm_num : (-11 : ℝ) ≤ 0)]
      ext
      · dsimp only; ring
      · rfl
    · have h1 : (-32 : ℝ) * (3 / 16 + 5 / 32) = -11 := by norm_num
      have h2 : (32 : ℝ) * (3 / 16 - 5 / 32) = 1 := by norm_num
      rw [h1, h2, max_eq_left (by norm_num : (-11 : ℝ) ≤ 0),
        max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
      ext
      · dsimp only; ring
      · rfl

  have hBij_shear : Set.BijOn (T_shear m_lo m_hi) S_316 S_316 := by
    refine ⟨fun q hq => hq, ?_, ?_⟩
    · intro q₁ _ q₂ _ hEq
      calc q₁ = T_shear (-m_lo) (-m_hi) (T_shear m_lo m_hi q₁) := (hShear_inv m_lo m_hi q₁).symm
        _ = T_shear (-m_lo) (-m_hi) (T_shear m_lo m_hi q₂) := by rw [hEq]
        _ = q₂ := hShear_inv m_lo m_hi q₂
    · intro q hq
      exact ⟨T_shear (-m_lo) (-m_hi) q, hq, by
        simpa only [neg_neg] using hShear_inv (-m_lo) (-m_hi) q⟩

  let φ₀ : ℝ × ℝ → ℝ × ℝ := fun q =>
    if |q.2| ≤ 3 / 16 then Φ_raw (T_shear m_lo m_hi q) else q

  have hBij_φ₀ : Set.BijOn φ₀ S_316 S_316 :=
    (hBij_raw.comp hBij_shear).congr (fun q hq => by
      dsimp only [φ₀, Function.comp]
      exact (ite_eq_left hq).symm)

  have hφ₀_waist : ∀ θ z : ℝ, |z| ≤ 5 / 32 → φ₀ (θ, z) = f_band (θ, z) := by
    intro θ z hz
    have hz316 : |z| ≤ 3 / 16 := by linarith
    dsimp only [φ₀]
    rw [ite_eq_left hz316, hShear_waist m_lo m_hi θ z hz, hWaist_raw θ z hz]

  have hφ₀_bdry : ∀ θ : ℝ,
      φ₀ (θ, -(3 / 16)) = (θ, -(3 / 16)) ∧ φ₀ (θ, 3 / 16) = (θ, 3 / 16) := by
    intro θ
    dsimp only [φ₀]
    refine ⟨?_, ?_⟩
    · rw [ite_eq_left (by norm_num : |(-(3 / 16 : ℝ))| ≤ 3 / 16),
        (hShear_bdry m_lo m_hi θ).1, (hBdry_raw (θ - (m_lo : ℝ))).1]
      ext
      · dsimp only; ring
      · rfl
    · rw [ite_eq_left (by norm_num : |(3 / 16 : ℝ)| ≤ 3 / 16),
        (hShear_bdry m_lo m_hi θ).2, (hBdry_raw (θ - (m_hi : ℝ))).2]
      ext
      · dsimp only; ring
      · rfl

  have hEquiv_φ₀ : ∀ θ z : ℝ, φ₀ (θ + 1, z) = ((φ₀ (θ, z)).1 + 1, (φ₀ (θ, z)).2) := by
    intro θ z
    dsimp only [φ₀]
    by_cases hz : |z| ≤ 3 / 16
    · rw [ite_eq_left hz, ite_eq_left hz]
      have hsh : T_shear m_lo m_hi (θ + 1, z) = ((T_shear m_lo m_hi (θ, z)).1 + 1, z) := by
        dsimp only [T_shear]
        ext
        · dsimp only; ring
        · rfl
      rw [hsh]
      exact hEquiv_raw (T_shear m_lo m_hi (θ, z)).1 z
    · rw [ite_eq_right hz, ite_eq_right hz]

  have hEquiv_φ₀_int : ∀ (k : ℤ) (θ z : ℝ),
      φ₀ (θ + (k : ℝ), z) = ((φ₀ (θ, z)).1 + (k : ℝ), (φ₀ (θ, z)).2) :=
    hEquivIntOfPlus1 hEquiv_φ₀

  have hIntAbsBound : ∀ a : ℤ, |(a : ℝ)| ≤ (a.natAbs : ℝ) := by
    intro a
    rcases a with n | n
    · simp
    · have hc : (Int.negSucc n : ℝ) = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
      have hn : (Int.negSucc n).natAbs = n + 1 := rfl
      rw [hc, hn, abs_neg, abs_of_nonneg (Nat.cast_nonneg (n + 1))]

  let M_sh : ℕ := m_lo.natAbs + m_hi.natAbs
  have hPA_φ₀ : IsPiecewiseAffineMapOn (stripSlab3 0 1) (liftStrip2D φ₀) := by
    have hPA_raw_wide : IsPiecewiseAffineMapOn
        (stripSlab3 (-((M_sh : ℝ) + 1)) ((M_sh : ℝ) + 2)) (liftStrip2D Φ_raw) := by
      have h := hExtendEquivSlabPA hEquiv_raw hPA_raw (-((M_sh : ℤ) + 1)) (2 * M_sh + 2)
      have h1 : (((-((M_sh : ℤ) + 1) : ℤ) : ℝ)) = -((M_sh : ℝ) + 1) := by push_cast; ring
      have h2 : (((-((M_sh : ℤ) + 1) : ℤ) : ℝ) + ((2 * M_sh + 2 + 1 : ℕ) : ℝ)) =
          (M_sh : ℝ) + 2 := by push_cast; ring
      rwa [h2, h1] at h
    have hPart01 : IsPolyCellPartition (stripSlab3 0 1)
        [boxCell3 0 1 (-(3 / 16)) (3 / 16) 0 1] := by
      rw [hSlab_eq_box]; exact hPartBox (by norm_num) (by norm_num) (by norm_num)
    have hComp01 : IsCompact (stripSlab3 0 1) := by
      rw [hSlab_eq_box]; exact hCompactBox _ _ _ _ _ _
    have hComp_wide : IsCompact (stripSlab3 (-((M_sh : ℝ) + 1)) ((M_sh : ℝ) + 2)) := by
      rw [hSlab_eq_box]; exact hCompactBox _ _ _ _ _ _
    have hu1_pa : IsGlobalPA (fun p =>
        (m_lo : ℝ) * max 0 ((-32 : ℝ) * (p 1 + 5 / 32))) :=
      hSmulPA (m_lo : ℝ) _
        ((hLatPA _ _ (hGPA_const 0)
          (hSmulPA (-32) _ ((hLatPA _ _ (hGPA_coord 1) (hGPA_const (5 / 32))).1))).2.2.1)
    have hu2_pa : IsGlobalPA (fun p =>
        (m_hi : ℝ) * max 0 ((32 : ℝ) * (p 1 - 5 / 32))) :=
      hSmulPA (m_hi : ℝ) _
        ((hLatPA _ _ (hGPA_const 0)
          (hSmulPA 32 _ ((hLatPA _ _ (hGPA_coord 1) (hGPA_const (5 / 32))).2.1))).2.2.1)
    have hsh0_pa : IsGlobalPA (fun p => p 0 - twistSig m_lo m_hi (p 1)) :=
      (hLatPA _ _ (hGPA_coord 0) ((hLatPA _ _ hu1_pa hu2_pa).1)).2.1
    have hPA_shear : IsPiecewiseAffineMapOn (stripSlab3 0 1)
        (liftStrip2D (T_shear m_lo m_hi)) :=
      hMkPA _ _ _ _ _ hPart01 hsh0_pa (hGPA_coord 1) (hGPA_coord 2)
    have hMaps_shear : Set.MapsTo (liftStrip2D (T_shear m_lo m_hi))
        (stripSlab3 0 1) (stripSlab3 (-((M_sh : ℝ) + 1)) ((M_sh : ℝ) + 2)) := by
      intro p hp
      rcases abs_le.mp hp.2.2.1 with ⟨hz_lo, hz_hi⟩
      let u₁ : ℝ := max 0 (-32 * (p 1 + 5 / 32))
      let u₂ : ℝ := max 0 (32 * (p 1 - 5 / 32))
      have hu₁_0 : 0 ≤ u₁ := le_max_left _ _
      have hu₁_1 : u₁ ≤ 1 := max_le (by norm_num) (by linarith)
      have hu₂_0 : 0 ≤ u₂ := le_max_left _ _
      have hu₂_1 : u₂ ≤ 1 := max_le (by norm_num) (by linarith)
      have hsig_abs : |twistSig m_lo m_hi (p 1)| ≤ (M_sh : ℝ) := by
        calc |twistSig m_lo m_hi (p 1)|
            = |(m_lo : ℝ) * u₁ + (m_hi : ℝ) * u₂| := rfl
          _ ≤ |(m_lo : ℝ) * u₁| + |(m_hi : ℝ) * u₂| := abs_add_le _ _
          _ = |(m_lo : ℝ)| * u₁ + |(m_hi : ℝ)| * u₂ := by
              rw [abs_mul, abs_mul, abs_of_nonneg hu₁_0, abs_of_nonneg hu₂_0]
          _ ≤ (m_lo.natAbs : ℝ) * 1 + (m_hi.natAbs : ℝ) * 1 := by
              have hb1 := hIntAbsBound m_lo
              have hb2 := hIntAbsBound m_hi
              nlinarith [abs_nonneg (m_lo : ℝ), abs_nonneg (m_hi : ℝ)]
          _ = (M_sh : ℝ) := by dsimp only [M_sh]; push_cast; ring
      rcases abs_le.mp hsig_abs with ⟨hsig_lo, hsig_hi⟩
      refine ⟨?_, ?_, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
      · change -((M_sh : ℝ) + 1) ≤ p 0 - twistSig m_lo m_hi (p 1); linarith [hp.1]
      · change p 0 - twistSig m_lo m_hi (p 1) ≤ (M_sh : ℝ) + 2; linarith [hp.2.1]
    have hPA_comp := hPAOpen.2.1 (stripSlab3 0 1)
      (stripSlab3 (-((M_sh : ℝ) + 1)) ((M_sh : ℝ) + 2))
      (liftStrip2D (T_shear m_lo m_hi)) (liftStrip2D Φ_raw)
      hComp01 hComp_wide hMaps_shear hPA_shear hPA_raw_wide
    refine hPACongr hPA_comp ?_
    intro p hp
    dsimp only [liftStrip2D, φ₀]
    rw [ite_eq_left hp.2.2.1]
    rfl

  let F : R3 → R3 := liftStrip2D φ₀
  have hComp01 : IsCompact (stripSlab3 0 1) := by
    rw [hSlab_eq_box]; exact hCompactBox _ _ _ _ _ _
  have hNe01 : (stripSlab3 0 1).Nonempty := by
    refine ⟨BraidClosure.mkR3 0 0 0, ?_⟩
    change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 ∧ |(0 : ℝ)| ≤ 3 / 16 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1
    norm_num
  have hCont_F0 : ContinuousOn (fun p : R3 => |(F p) 0|) (stripSlab3 0 1) :=
    ((hCont_coord 0).abs).comp_continuousOn hPA_φ₀.1
  obtain ⟨p_mB, _, hp_mB⟩ := hComp01.exists_isMaxOn hNe01 hCont_F0
  have hp_mB' : ∀ p ∈ stripSlab3 0 1, |(F p) 0| ≤ |(F p_mB) 0| :=
    isMaxOn_iff.mp hp_mB
  let B : ℝ := |(F p_mB) 0|
  have hB_nonneg : 0 ≤ B := abs_nonneg _
  let N : ℕ := (Int.floor B).toNat + 3
  have hB_add2_lt_N : B + 2 < (N : ℝ) := by
    have hfl_nn : 0 ≤ Int.floor B := Int.floor_nonneg.mpr hB_nonneg
    have htoNat : ((Int.floor B).toNat : ℤ) = Int.floor B := Int.toNat_of_nonneg hfl_nn
    have htoNat_r : ((Int.floor B).toNat : ℝ) = (Int.floor B : ℝ) := by exact_mod_cast htoNat
    dsimp only [N]
    push_cast
    rw [htoNat_r]
    linarith [Int.lt_floor_add_one B]

  have hPre_bound : ∀ θ_s z_s : ℝ, |z_s| ≤ 3 / 16 →
      0 ≤ (φ₀ (θ_s, z_s)).1 → (φ₀ (θ_s, z_s)).1 ≤ 1 →
      -(N : ℝ) ≤ θ_s ∧ θ_s ≤ (N : ℝ) := by
    intro θ_s z_s hzs hy0_lo hy0_hi
    let k : ℤ := Int.floor θ_s
    let u : ℝ := θ_s - (k : ℝ)
    have hu0 : 0 ≤ u := by dsimp only [u, k]; linarith [Int.floor_le θ_s]
    have hu1 : u < 1 := by dsimp only [u, k]; linarith [Int.lt_floor_add_one θ_s]
    have hp_u : BraidClosure.mkR3 u z_s 0 ∈ stripSlab3 0 1 :=
      ⟨hu0, le_of_lt hu1, hzs, by rw [hMk2], by rw [hMk2]; norm_num⟩
    have hφu_bound : |(φ₀ (u, z_s)).1| ≤ B := hp_mB' (BraidClosure.mkR3 u z_s 0) hp_u
    rcases abs_le.mp hφu_bound with ⟨hφu_lo, hφu_hi⟩
    have hθ_eq : θ_s = u + (k : ℝ) := by dsimp only [u]; ring
    have heq_k : (φ₀ (θ_s, z_s)).1 = (φ₀ (u, z_s)).1 + (k : ℝ) := by
      conv_lhs => rw [hθ_eq, hEquiv_φ₀_int k u z_s]
    have hk_lo : -B ≤ (k : ℝ) := by linarith
    have hk_hi : (k : ℝ) ≤ 1 + B := by linarith
    exact ⟨by dsimp only [u] at hu0; linarith, by dsimp only [u] at hu1; linarith⟩

  have hPA_FN : IsPiecewiseAffineMapOn (stripSlab3 (-(N : ℝ)) (N : ℝ)) F := by
    have h := hExtendEquivSlabPA hEquiv_φ₀ hPA_φ₀ (-(N : ℤ)) (2 * N - 1)
    have h1 : (((-(N : ℤ) : ℤ) : ℝ)) = -(N : ℝ) := by push_cast; ring
    have h2 : (((-(N : ℤ) : ℤ) : ℝ) + ((2 * N - 1 + 1 : ℕ) : ℝ)) = (N : ℝ) := by
      have hsub : 2 * N - 1 + 1 = 2 * N := by dsimp only [N]; omega
      rw [hsub]; push_cast; ring
    rw [h2, h1] at h
    exact h

  have hComp_FN : IsCompact (stripSlab3 (-(N : ℝ)) (N : ℝ)) := by
    rw [hSlab_eq_box]; exact hCompactBox _ _ _ _ _ _

  have hInj_FN : Set.InjOn F (stripSlab3 (-(N : ℝ)) (N : ℝ)) := by
    intro p hp q hq hEq
    have h0 : (φ₀ (p 0, p 1)).1 = (φ₀ (q 0, q 1)).1 := congrArg (fun v : R3 => v 0) hEq
    have h1 : (φ₀ (p 0, p 1)).2 = (φ₀ (q 0, q 1)).2 := congrArg (fun v : R3 => v 1) hEq
    have h2 : p 2 = q 2 := by
      change (F p) 2 = (F q) 2
      exact congrArg (fun v : R3 => v 2) hEq
    have hpq : (p 0, p 1) = (q 0, q 1) :=
      hBij_φ₀.injOn hp.2.2.1 hq.2.2.1 (Prod.ext h0 h1)
    exact hR3_ext (congrArg Prod.fst hpq) (congrArg Prod.snd hpq) h2

  have hSub_01_FN : stripSlab3 0 1 ⊆ F '' stripSlab3 (-(N : ℝ)) (N : ℝ) := by
    intro y hy
    obtain ⟨⟨θ_s, z_s⟩, hzs, hφ_eq⟩ := hBij_φ₀.surjOn (show (y 0, y 1) ∈ S_316 from hy.2.2.1)
    have hφ0 : (φ₀ (θ_s, z_s)).1 = y 0 := congrArg Prod.fst hφ_eq
    have hφ1 : (φ₀ (θ_s, z_s)).2 = y 1 := congrArg Prod.snd hφ_eq
    obtain ⟨hθ_lo, hθ_hi⟩ := hPre_bound θ_s z_s hzs (hφ0.symm ▸ hy.1) (hφ0.symm ▸ hy.2.1)
    refine ⟨BraidClosure.mkR3 θ_s z_s (y 2),
      ⟨hθ_lo, hθ_hi, hzs, hy.2.2.2.1, hy.2.2.2.2⟩, ?_⟩
    apply hR3_ext
    · exact hφ0
    · exact hφ1
    · rfl

  obtain ⟨_, F_inv, hPL_F⟩ := hPAOpen.1 (stripSlab3 (-(N : ℝ)) (N : ℝ)) F hComp_FN hPA_FN hInj_FN

  have hPart01 : IsPolyCellPartition (stripSlab3 0 1)
      [boxCell3 0 1 (-(3 / 16)) (3 / 16) 0 1] := by
    rw [hSlab_eq_box]; exact hPartBox (by norm_num) (by norm_num) (by norm_num)

  have hPA_Finv01 : IsPiecewiseAffineMapOn (stripSlab3 0 1) F_inv :=
    hPAOpen.2.2.1 (F '' stripSlab3 (-(N : ℝ)) (N : ℝ)) (stripSlab3 0 1) _ F_inv
      hPL_F.2.1 hSub_01_FN hPart01

  let φ₀_inv : ℝ × ℝ → ℝ × ℝ := fun q =>
    if |q.2| ≤ 3 / 16 then
      let k : ℤ := Int.floor q.1
      let x₀ : R3 := F_inv (BraidClosure.mkR3 (q.1 - (k : ℝ)) q.2 0)
      (x₀ 0 + (k : ℝ), x₀ 1)
    else q

  have hInv_props : ∀ θ z : ℝ, |z| ≤ 3 / 16 →
      |(φ₀_inv (θ, z)).2| ≤ 3 / 16 ∧ φ₀ (φ₀_inv (θ, z)) = (θ, z) := by
    intro θ z hz
    let k : ℤ := Int.floor θ
    let u : ℝ := θ - (k : ℝ)
    have hu0 : 0 ≤ u := by dsimp only [u, k]; linarith [Int.floor_le θ]
    have hu1 : u < 1 := by dsimp only [u, k]; linarith [Int.lt_floor_add_one θ]
    let y₀ : R3 := BraidClosure.mkR3 u z 0
    have hy₀_01 : y₀ ∈ stripSlab3 0 1 :=
      ⟨hu0, le_of_lt hu1, hz, by dsimp only [y₀]; rw [hMk2],
       by dsimp only [y₀]; rw [hMk2]; norm_num⟩
    have hy₀_img : y₀ ∈ F '' stripSlab3 (-(N : ℝ)) (N : ℝ) := hSub_01_FN hy₀_01
    let x₀ : R3 := F_inv y₀
    have hx₀_mem : x₀ ∈ stripSlab3 (-(N : ℝ)) (N : ℝ) := hPL_F.2.2.2.1 hy₀_img
    have hFx₀ : F x₀ = y₀ := hPL_F.2.2.2.2.2 y₀ hy₀_img
    have hφ_x₀ : φ₀ (x₀ 0, x₀ 1) = (u, z) :=
      Prod.ext (congrArg (fun v : R3 => v 0) hFx₀) (congrArg (fun v : R3 => v 1) hFx₀)
    dsimp only [φ₀_inv]
    rw [ite_eq_left hz]
    refine ⟨hx₀_mem.2.2.1, ?_⟩
    change φ₀ (x₀ 0 + (k : ℝ), x₀ 1) = (θ, z)
    rw [hEquiv_φ₀_int k (x₀ 0) (x₀ 1), hφ_x₀]
    ext
    · dsimp only [u]; ring
    · rfl

  have hLeft_φ₀ : ∀ θ z : ℝ, |z| ≤ 3 / 16 → φ₀_inv (φ₀ (θ, z)) = (θ, z) := by
    intro θ z hz
    have hq_mem : φ₀ (θ, z) ∈ S_316 := hBij_φ₀.mapsTo hz
    obtain ⟨hinv_mem, hright_q⟩ := hInv_props (φ₀ (θ, z)).1 (φ₀ (θ, z)).2 hq_mem
    rw [Prod.mk.eta] at hinv_mem hright_q
    exact hBij_φ₀.injOn hinv_mem hz hright_q

  have hEquiv_φ₀_inv : ∀ θ z : ℝ,
      φ₀_inv (θ + 1, z) = ((φ₀_inv (θ, z)).1 + 1, (φ₀_inv (θ, z)).2) := by
    intro θ z
    dsimp only [φ₀_inv]
    by_cases hz : |z| ≤ 3 / 16
    · rw [ite_eq_left hz, ite_eq_left hz]
      have hfl : (Int.floor (θ + 1) : ℝ) = (Int.floor θ : ℝ) + 1 := by
        rw [Int.floor_add_one]; push_cast; rfl
      have hsub : θ + 1 - ((Int.floor θ : ℝ) + 1) = θ - (Int.floor θ : ℝ) := by ring
      dsimp only
      rw [hfl, hsub]
      ext
      · dsimp only; ring
      · rfl
    · rw [ite_eq_right hz, ite_eq_right hz]

  have hPA_φ₀_inv : IsPiecewiseAffineMapOn (stripSlab3 0 1) (liftStrip2D φ₀_inv) := by
    refine hPACongr hPA_Finv01 ?_
    intro p hp
    let q : ℝ × ℝ := φ₀_inv (p 0, p 1)
    obtain ⟨hq_z, hφ_q⟩ := hInv_props (p 0) (p 1) hp.2.2.1
    have hq_eq0 : (φ₀ (q.1, q.2)).1 = p 0 := by
      simpa only [Prod.mk.eta] using congrArg Prod.fst hφ_q
    have hq_eq1 : (φ₀ (q.1, q.2)).2 = p 1 := by
      simpa only [Prod.mk.eta] using congrArg Prod.snd hφ_q
    obtain ⟨hq_lo, hq_hi⟩ := hPre_bound q.1 q.2 hq_z (hq_eq0.symm ▸ hp.1) (hq_eq0.symm ▸ hp.2.1)
    let x_p : R3 := BraidClosure.mkR3 q.1 q.2 (p 2)
    have hxp_mem : x_p ∈ stripSlab3 (-(N : ℝ)) (N : ℝ) :=
      ⟨hq_lo, hq_hi, hq_z, hp.2.2.2.1, hp.2.2.2.2⟩
    have hF_xp : F x_p = p := by
      apply hR3_ext
      · exact hq_eq0
      · exact hq_eq1
      · rfl
    have hFinv_p : F_inv p = x_p := by
      rw [← hF_xp]
      exact hPL_F.2.2.2.2.1 x_p hxp_mem
    exact hFinv_p.symm

  refine ⟨φ₀, φ₀_inv, ⟨?_, ?_, hLeft_φ₀, ?_, hEquiv_φ₀, hEquiv_φ₀_inv, hφ₀_bdry,
    hPA_φ₀, hPA_φ₀_inv⟩, hφ₀_waist⟩
  · intro θ z hz
    exact hBij_φ₀.mapsTo hz
  · intro θ z hz
    exact (hInv_props θ z hz).1
  · intro θ z hz
    exact (hInv_props θ z hz).2


theorem complementary_annuli_fill_and_dehn_untwist : PAOpenAndSubPartitionProp →
    WindingEngineSpec →
    MeistersParabolaProp →
    (∀ (w : R3) (c : ℝ), IsGlobalPA (fun x => inner ℝ w x + c)) →
    (∀ (a : ℝ) (f : R3 → ℝ), IsGlobalPA f → IsGlobalPA (fun x => a * f x)) →
    (∀ f g : R3 → ℝ, IsGlobalPA f → IsGlobalPA g →
      IsGlobalPA (fun x => f x + g x) ∧
      IsGlobalPA (fun x => f x - g x) ∧
      IsGlobalPA (fun x => max (f x) (g x)) ∧
      IsGlobalPA (fun x => min (f x) (g x))) →
    (∀ (X : Set R3) (cells_X : List PolyCell3) (f₀ f₁ f₂ : R3 → ℝ),
      IsPolyCellPartition X cells_X →
      IsGlobalPA f₀ → IsGlobalPA f₁ → IsGlobalPA f₂ →
      IsPiecewiseAffineMapOn X (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x))) →
    ∀ f_band : ℝ × ℝ → ℝ × ℝ,
      IsAlignedWaistBand f_band →
      ∃ φ₀ φ₀_inv : ℝ × ℝ → ℝ × ℝ,
        IsZEquivStripPL2D φ₀ φ₀_inv ∧
        (∀ θ z : ℝ, |z| ≤ 5 / 32 → φ₀ (θ, z) = f_band (θ, z)) :=
by
  classical
  intro hPAOpen hWind hMeisters hAffPA hSmulPA hLatPA hMkPA f_band hBand
  have hOmg : Omega2DChartSpec :=
    omega2D_chart_and_pa_sector_pullback hAffPA hSmulPA hLatPA hMkPA
  rcases id hOmg with ⟨hOmg_per, hOmg_norm, _, hOmg_inj, _,
    hAff_sq1_N, hAff_sq1_S, hAff_sq2_N, hAff_sq2_S,
    hMap_sq1_N, hMap_sq1_S, hMap_sq2_N, hMap_sq2_S, _⟩
  rcases hBand with ⟨hInj_band, hBound_band, hEquiv_band, hPA_band0,
    ts, hts3, hts0, hts_mono, hts_lt1,
    hSimp_lo, hSimp_hi, hAff_lohi, hw0_lo, hw0_hi, hPlo_in_hi, hPhi_out_lo, hMid_band⟩

  let γ_lo : ℝ → ℝ × ℝ := fun t => omega2D (f_band (t, -(5 / 32)))
  let γ_hi : ℝ → ℝ × ℝ := fun t => omega2D (f_band (t, 5 / 32))
  let P_lo : List (ℝ × ℝ) := ts.map γ_lo
  let P_hi : List (ℝ × ℝ) := ts.map γ_hi
  let γ_sq1 : ℝ → ℝ × ℝ := fun θ => omega2D (θ, -(3 / 16))
  let γ_sq2 : ℝ → ℝ × ℝ := fun θ => omega2D (θ, 3 / 16)

  have hPACongr : ∀ {X : Set R3} {F G : R3 → R3},
      IsPiecewiseAffineMapOn X F → Set.EqOn G F X → IsPiecewiseAffineMapOn X G := by
    intro X F G hPA hEq
    rcases hPA with ⟨hCont, cells, hPart, hAff⟩
    refine ⟨hCont.congr hEq, cells, hPart, fun H hH => ?_⟩
    obtain ⟨A, hA⟩ := hAff H hH
    refine ⟨A, (hEq.mono ?_).trans hA⟩
    intro x hx
    rw [hPart.2.2]
    exact ⟨H, hH, hx⟩

  have hPA_band : IsPiecewiseAffineMapOn (stripBandBox3 (-(5 / 32)) (5 / 32))
      (liftStrip2D f_band) := by
    have hSetEq :
        {p : R3 | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ |p 1| ≤ 5 / 32 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} =
          stripBandBox3 (-(5 / 32)) (5 / 32) := by
      ext p
      simp only [stripBandBox3, Set.mem_ofPred_eq, abs_le]
      tauto
    rwa [← hSetEq]

  have hEquiv_nat : ∀ (n : ℕ) (θ z : ℝ),
      f_band (θ + (n : ℝ), z) = ((f_band (θ, z)).1 + (n : ℝ), (f_band (θ, z)).2) := by
    intro n
    induction n with
    | zero =>
        intro θ z
        simp
    | succ n ih =>
        intro θ z
        have hadd : θ + ((n + 1 : ℕ) : ℝ) = (θ + (n : ℝ)) + 1 := by push_cast; ring
        rw [hadd, hEquiv_band, ih (θ) z]
        ext
        · dsimp only; push_cast; ring
        · rfl

  have hEquiv_int : ∀ (k : ℤ) (θ z : ℝ),
      f_band (θ + (k : ℝ), z) = ((f_band (θ, z)).1 + (k : ℝ), (f_band (θ, z)).2) := by
    intro k θ z
    rcases k with n | n
    · exact_mod_cast hEquiv_nat n θ z
    · have hcast : (Int.negSucc n : ℝ) = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      have hback := hEquiv_nat (n + 1) (θ - ((n + 1 : ℕ) : ℝ)) z
      have hcancel : θ - ((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) = θ := by ring
      rw [hcancel] at hback
      have h1 : (f_band (θ + -((n + 1 : ℕ) : ℝ), z)).1 =
          (f_band (θ, z)).1 + -((n + 1 : ℕ) : ℝ) := by
        have h1' := congrArg Prod.fst hback
        dsimp only at h1'
        have harg : θ - ((n + 1 : ℕ) : ℝ) = θ + -((n + 1 : ℕ) : ℝ) := by ring
        rw [harg] at h1'
        linarith
      have h2 : (f_band (θ + -((n + 1 : ℕ) : ℝ), z)).2 = (f_band (θ, z)).2 := by
        have h2' := congrArg Prod.snd hback
        dsimp only at h2'
        have harg : θ - ((n + 1 : ℕ) : ℝ) = θ + -((n + 1 : ℕ) : ℝ) := by ring
        rw [harg] at h2'
        exact h2'.symm
      ext
      · exact h1
      · exact h2

  have hOmg_band_per1 : ∀ θ z : ℝ,
      omega2D (f_band (θ + 1, z)) = omega2D (f_band (θ, z)) := by
    intro θ z
    rw [hEquiv_band θ z]
    simpa using hOmg_per (f_band (θ, z)).1 (f_band (θ, z)).2 1

  have hOmg_band_box : ∀ θ z : ℝ, |z| ≤ 5 / 32 →
      omega2D (f_band (θ, z)) ∈ annulusSq12 ∧
      4 / 3 < max (|(omega2D (f_band (θ, z))).1|) (|(omega2D (f_band (θ, z))).2|) ∧
      max (|(omega2D (f_band (θ, z))).1|) (|(omega2D (f_band (θ, z))).2|) < 5 / 3 := by
    intro θ z hz
    have hfz_lt : |(f_band (θ, z)).2| < 1 / 16 := hBound_band θ z hz
    rcases abs_lt.mp hfz_lt with ⟨hfz_lo, hfz_hi⟩
    have hfz_mem : (f_band (θ, z)).2 ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16) :=
      ⟨by linarith, by linarith⟩
    obtain ⟨hmax_eq, hmem_ann⟩ := hOmg_norm (f_band (θ, z)).1 (f_band (θ, z)).2 hfz_mem
    have hprod_eq : ((f_band (θ, z)).1, (f_band (θ, z)).2) = f_band (θ, z) := Prod.mk.eta
    rw [hprod_eq] at hmax_eq hmem_ann
    refine ⟨hmem_ann, ?_, ?_⟩ <;> rw [hmax_eq] <;> linarith

  have hWaist_inj : ∀ θ₁ z₁ θ₂ z₂ : ℝ,
      |z₁| ≤ 5 / 32 → |z₂| ≤ 5 / 32 →
      omega2D (f_band (θ₁, z₁)) = omega2D (f_band (θ₂, z₂)) →
      z₁ = z₂ ∧ ∃ k : ℤ, θ₁ - θ₂ = (k : ℝ) := by
    intro θ₁ z₁ θ₂ z₂ hz₁ hz₂ hEq
    have hfz₁ : (f_band (θ₁, z₁)).2 ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16) := by
      rcases abs_lt.mp (hBound_band θ₁ z₁ hz₁) with ⟨hlo, hhi⟩
      exact ⟨by linarith, by linarith⟩
    have hfz₂ : (f_band (θ₂, z₂)).2 ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16) := by
      rcases abs_lt.mp (hBound_band θ₂ z₂ hz₂) with ⟨hlo, hhi⟩
      exact ⟨by linarith, by linarith⟩
    have hEq' :
        omega2D ((f_band (θ₁, z₁)).1, (f_band (θ₁, z₁)).2) =
          omega2D ((f_band (θ₂, z₂)).1, (f_band (θ₂, z₂)).2) := by
      simpa only [Prod.mk.eta] using hEq
    obtain ⟨hf2_eq, k, hfk⟩ :=
      hOmg_inj (f_band (θ₁, z₁)).1 (f_band (θ₁, z₁)).2
        (f_band (θ₂, z₂)).1 (f_band (θ₂, z₂)).2 hfz₁ hfz₂ hEq'
    have hf_eq : f_band (θ₁, z₁) = f_band (θ₂ + (k : ℝ), z₂) := by
      rw [hEquiv_int k θ₂ z₂]
      ext
      · dsimp only; linarith
      · dsimp only; exact hf2_eq
    have hpair_eq : (θ₁, z₁) = (θ₂ + (k : ℝ), z₂) :=
      hInj_band hz₁ hz₂ hf_eq
    have hθ_eq : θ₁ = θ₂ + (k : ℝ) := congrArg Prod.fst hpair_eq
    have hz_eq : z₁ = z₂ := congrArg Prod.snd hpair_eq
    exact ⟨hz_eq, k, by linarith⟩

  have hCurveRange_eq : ∀ γ : ℝ → ℝ × ℝ,
      (∀ θ : ℝ, γ (θ + 1) = γ θ) →
      (∀ i : Fin ts.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        let t₀ := ts[i.val]'i.isLt
        let t₁ := if h : i.val + 1 < ts.length then ts[i.val + 1]'h else 1
        γ ((1 - α) * t₀ + α * t₁) = (1 - α) • γ t₀ + α • γ t₁) →
      γ '' Set.univ = polyEdgeSet2D (ts.map γ) := by
    intro γ hPer1 hAff_γ
    have hPer_nat : ∀ (n : ℕ) (θ : ℝ), γ (θ + (n : ℝ)) = γ θ := by
      intro n
      induction n with
      | zero => intro θ; simp
      | succ n ih =>
          intro θ
          have hadd : θ + ((n + 1 : ℕ) : ℝ) = (θ + (n : ℝ)) + 1 := by push_cast; ring
          rw [hadd, hPer1, ih θ]
    have hPer_int : ∀ (k : ℤ) (θ : ℝ), γ (θ + (k : ℝ)) = γ θ := by
      intro k θ
      rcases k with n | n
      · exact_mod_cast hPer_nat n θ
      · have hcast : (Int.negSucc n : ℝ) = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast]
        have hback := hPer_nat (n + 1) (θ + -((n + 1 : ℕ) : ℝ))
        have hcancel : θ + -((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) = θ := by ring
        rw [hcancel] at hback
        exact hback.symm
    have hNextVert : ∀ i : Fin ts.length,
        (ts.map γ)[(i.val + 1) % (ts.map γ).length]'
          (Nat.mod_lt _ (by simp; omega)) =
          γ (if h : i.val + 1 < ts.length then ts[i.val + 1]'h else 1) := by
      intro i
      by_cases h : i.val + 1 < ts.length
      · have hlen : (ts.map γ).length = ts.length := List.length_map _
        have hmod : (i.val + 1) % (ts.map γ).length = i.val + 1 := by
          rw [hlen]
          exact Nat.mod_eq_of_lt h
        simp only [h, ↓reduceDIte, List.getElem_map]
        congr 2
      · have hi_eq : i.val + 1 = ts.length := by omega
        have h0_pos : 0 < ts.length := by omega
        rw [dite_eq_right h]
        simp only [List.length_map, hi_eq, Nat.mod_self, List.getElem_map, hts0 h0_pos]
        have h10 : γ 1 = γ 0 := by simpa using hPer1 0
        exact h10.symm
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨θ, _, rfl⟩
      let m : ℤ := Int.floor θ
      let u : ℝ := θ - (m : ℝ)
      have hu0 : 0 ≤ u := by dsimp only [u, m]; linarith [Int.floor_le θ]
      have hu1 : u < 1 := by dsimp only [u, m]; linarith [Int.lt_floor_add_one θ]
      have hγ_u : γ θ = γ u := by
        have hθ_eq : θ = u + (m : ℝ) := by dsimp only [u]; ring
        conv_lhs => rw [hθ_eq]
        exact hPer_int m u
      rw [hγ_u]
      have h0_pos : 0 < ts.length := by omega
      let S : Finset (Fin ts.length) :=
        Finset.univ.filter (fun j : Fin ts.length => ts[j.val]'j.isLt ≤ u)
      have h0_mem : (⟨0, h0_pos⟩ : Fin ts.length) ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hts0 h0_pos]
        exact hu0
      obtain ⟨i, hi_mem, hi_max⟩ := Finset.exists_max_image S (fun j => j.val) ⟨_, h0_mem⟩
      have ht₀_le : ts[i.val]'i.isLt ≤ u := (Finset.mem_filter.mp hi_mem).2
      let t₀ : ℝ := ts[i.val]'i.isLt
      let t₁ : ℝ := if h : i.val + 1 < ts.length then ts[i.val + 1]'h else 1
      have hu_le_t₁ : u ≤ t₁ := by
        dsimp only [t₁]
        split_ifs with h
        · by_contra hnot
          have hle : ts[i.val + 1]'h ≤ u := le_of_lt (not_le.mp hnot)
          have hip1_mem : (⟨i.val + 1, h⟩ : Fin ts.length) ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
          have hbad : i.val + 1 ≤ i.val := hi_max ⟨i.val + 1, h⟩ hip1_mem
          omega
        · exact le_of_lt hu1
      have ht₀_lt_t₁ : t₀ < t₁ := by
        dsimp only [t₀, t₁]
        split_ifs with h
        · exact hts_mono i.val h
        · exact hts_lt1 _ (List.getElem_mem _)
      have hdiff_pos : 0 < t₁ - t₀ := sub_pos.mpr ht₀_lt_t₁
      have hdiff_ne : t₁ - t₀ ≠ 0 := ne_of_gt hdiff_pos
      let α : ℝ := (u - t₀) / (t₁ - t₀)
      have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr ht₀_le) (le_of_lt hdiff_pos)
      have hα1 : α ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith)
      have hu_comb : (1 - α) * t₀ + α * t₁ = u := by
        dsimp only [α]
        field_simp [hdiff_ne]
        ring
      have hγ_comb : γ u = (1 - α) • γ t₀ + α • γ t₁ := by
        rw [← hu_comb]
        exact hAff_γ i α ⟨hα0, hα1⟩
      rw [hγ_comb]
      refine Set.mem_iUnion.mpr ⟨⟨i.val, by simp [i.isLt]⟩, ?_⟩
      change (1 - α) • γ t₀ + α • γ t₁ ∈
        segment ℝ ((ts.map γ)[i.val]'(by simp [i.isLt]))
          ((ts.map γ)[(i.val + 1) % (ts.map γ).length]'(Nat.mod_lt _ (by simp; omega)))
      rw [hNextVert i]
      simp only [List.getElem_map]
      exact ⟨1 - α, α, by linarith, hα0, by ring, rfl⟩
    · intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨k, hk_seg⟩
      let i : Fin ts.length := ⟨k.val, by simpa using k.isLt⟩
      have hk_seg' : x ∈
          segment ℝ ((ts.map γ)[i.val]'(by simp [i.isLt]))
            ((ts.map γ)[(i.val + 1) % (ts.map γ).length]'(Nat.mod_lt _ (by simp; omega))) :=
        hk_seg
      rw [hNextVert i] at hk_seg'
      simp only [List.getElem_map] at hk_seg'
      rcases hk_seg' with ⟨a, b, ha, hb, hab, rfl⟩
      have ha_eq : a = 1 - b := by linarith
      have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
      rw [ha_eq, ← hAff_γ i b hb_mem]
      exact ⟨_, Set.mem_univ _, rfl⟩

  have hRange_lo : γ_lo '' Set.univ = polyEdgeSet2D P_lo :=
    hCurveRange_eq γ_lo (fun θ => hOmg_band_per1 θ (-(5 / 32)))
      (fun i α hα => (hAff_lohi i α hα).1)
  have hRange_hi : γ_hi '' Set.univ = polyEdgeSet2D P_hi :=
    hCurveRange_eq γ_hi (fun θ => hOmg_band_per1 θ (5 / 32))
      (fun i α hα => (hAff_lohi i α hα).2)

  have hSq1_per : ∀ θ : ℝ, γ_sq1 (θ + 1) = γ_sq1 θ :=
    fun θ => by simpa [γ_sq1] using hOmg_per θ (-(3 / 16)) 1
  have hSq2_per : ∀ θ : ℝ, γ_sq2 (θ + 1) = γ_sq2 θ :=
    fun θ => by simpa [γ_sq2] using hOmg_per θ (3 / 16) 1
  have hSq1_max : ∀ θ : ℝ, max (|(γ_sq1 θ).1|) (|(γ_sq1 θ).2|) = 1 := by
    intro θ
    have h := (hOmg_norm θ (-(3 / 16)) ⟨le_rfl, by norm_num⟩).1
    dsimp only [γ_sq1]
    linarith
  have hSq2_max : ∀ θ : ℝ, max (|(γ_sq2 θ).1|) (|(γ_sq2 θ).2|) = 2 := by
    intro θ
    have h := (hOmg_norm θ (3 / 16) ⟨by norm_num, le_rfl⟩).1
    dsimp only [γ_sq2]
    linarith

  obtain ⟨v_lo_N, v_lo_S, Q_lo_N, Q_lo_S, hValid_lo, hSubAnn_lo, hwRay_lo_col⟩ :=
    (two_bridge_half_annulus_polygons hWind hMeisters ts γ_lo
      hts3 hts0 hts_mono hts_lt1
      (fun θ => hOmg_band_per1 θ (-(5 / 32)))
      (fun θ => (hOmg_band_box θ (-(5 / 32)) (by norm_num)).2)
      (fun i α hα => (hAff_lohi i α hα).1)
      hSimp_lo hw0_lo).1
      γ_sq1 hSq1_per hSq1_max hAff_sq1_N hAff_sq1_S hMap_sq1_N hMap_sq1_S

  obtain ⟨Ψ_lo, hPer_Ψlo, hBdry_Ψlo, hInFill_Ψlo, hAvoid_Ψlo, hInj_Ψlo, hPA_Ψlo⟩ :=
    trapezoid_two_bridge_collar_engine hPAOpen hWind hMeisters
      (-(3 / 16)) (-(5 / 32))
      [5 / 8, 1 / 2, 1 / 4, 1 / 8] [9 / 8, 1, 3 / 4, 5 / 8]
      v_lo_N v_lo_S Q_lo_N Q_lo_S γ_sq1 γ_lo
      (by norm_num) hValid_lo

  obtain ⟨u_hi_N, u_hi_S, Q_hi_N, Q_hi_S, hValid_hi, hSubAnn_hi, hwRay_hi_col⟩ :=
    (two_bridge_half_annulus_polygons hWind hMeisters ts γ_hi
      hts3 hts0 hts_mono hts_lt1
      (fun θ => hOmg_band_per1 θ (5 / 32))
      (fun θ => (hOmg_band_box θ (5 / 32) (by norm_num)).2)
      (fun i α hα => (hAff_lohi i α hα).2)
      hSimp_hi hw0_hi).2
      γ_sq2 hSq2_per hSq2_max hAff_sq2_N hAff_sq2_S hMap_sq2_N hMap_sq2_S

  obtain ⟨Ψ_hi, hPer_Ψhi, hBdry_Ψhi, hInFill_Ψhi, hAvoid_Ψhi, hInj_Ψhi, hPA_Ψhi⟩ :=
    trapezoid_two_bridge_collar_engine hPAOpen hWind hMeisters
      (5 / 32) (3 / 16)
      u_hi_N u_hi_S
      [1 / 8, 1 / 4, 1 / 2, 5 / 8] [5 / 8, 3 / 4, 1, 9 / 8]
      Q_hi_N Q_hi_S γ_hi γ_sq2
      (by norm_num) hValid_hi

  have hDisj_Plo_Phi : Disjoint (filledPoly2D P_lo) (polyEdgeSet2D P_hi) := by
    rw [Set.disjoint_left]
    intro y hy_lo hy_hi
    rcases hy_lo with hy_edge_lo | hw_lo
    · rw [← hRange_lo] at hy_edge_lo
      rw [← hRange_hi] at hy_hi
      rcases hy_edge_lo with ⟨θ₁, _, rfl⟩
      rcases hy_hi with ⟨θ₂, _, hEq⟩
      have hz_eq := (hWaist_inj θ₂ (5 / 32) θ₁ (-(5 / 32))
        (by norm_num) (by norm_num) hEq).1
      linarith
    · have hw0 : wRay P_lo y = 0 := hPhi_out_lo y hy_hi
      omega

  have hwRay_hi_on_Plo : ∀ y ∈ filledPoly2D P_lo, wRay P_hi y = 1 := by
    intro y hy
    obtain ⟨ε_lo, tris_lo, hTri_lo, hPara_lo⟩ := hMeisters P_lo hSimp_lo
    have h0_not_Plo : ((0 : ℝ), (0 : ℝ)) ∉ polyEdgeSet2D P_lo := by
      rw [← hRange_lo]
      rintro ⟨θ, _, hEq⟩
      have hgt := (hOmg_band_box θ (-(5 / 32)) (by norm_num)).2.1
      change 4 / 3 < max (|(γ_lo θ).1|) (|(γ_lo θ).2|) at hgt
      rw [hEq] at hgt
      norm_num at hgt
    have hε_lo : ε_lo = 1 := by
      have hor := (hTri_lo.2.2.2.2.1 (0, 0) h0_not_Plo).2
      have hw0_lo' : wRay P_lo (0, 0) = 1 := hw0_lo
      rw [hw0_lo'] at hor
      rcases hor with hbad | heq
      · omega
      · exact heq.symm
    obtain ⟨uTris_lo, Φ_lo, hPH_lo⟩ := hPara_lo hε_lo
    have hClosed_tri : ∀ u : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), IsClosed (triHull2D u) := by
      intro u
      unfold triHull2D
      have hFin : ({u.1, u.2.1, u.2.2} : Set (ℝ × ℝ)).Finite :=
        ((Set.finite_singleton _).insert _).insert _
      exact (Set.Finite.isCompact_convexHull ℝ hFin).isClosed
    have hCont_tri : ∀ u ∈ uTris_lo, ContinuousOn Φ_lo (triHull2D u) := by
      intro u hu
      rcases List.mem_iff_getElem.mp hu with ⟨n, hn, rfl⟩
      have hn' : n < tris_lo.length := hPH_lo.1 ▸ hn
      obtain ⟨_, m00, m01, m10, m11, b0, b1, _, hAff_u⟩ :=
        hPH_lo.2.2.2.2.2.2.1 ⟨n, hn'⟩ hn
      have hCont_aff : Continuous (fun p : ℝ × ℝ =>
          (m00 * p.1 + m01 * p.2 + b0, m10 * p.1 + m11 * p.2 + b1)) :=
        (((continuous_const.mul continuous_fst).add
          (continuous_const.mul continuous_snd)).add continuous_const).prodMk
        (((continuous_const.mul continuous_fst).add
          (continuous_const.mul continuous_snd)).add continuous_const)
      exact hCont_aff.continuousOn.congr (fun p hp => hAff_u p hp)
    have hClosedCont_list : ∀ L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        (∀ u ∈ L, ContinuousOn Φ_lo (triHull2D u)) →
        IsClosed (⋃ u ∈ L, triHull2D u) ∧ ContinuousOn Φ_lo (⋃ u ∈ L, triHull2D u) := by
      intro L
      induction L with
      | nil =>
          intro _
          simp [continuousOn_empty]
      | cons u rest ih =>
          intro hSub
          obtain ⟨hCl_rest, hCont_rest⟩ := ih (fun v hv => hSub v (List.mem_cons_of_mem _ hv))
          have hUnionEq :
              (⋃ v ∈ u :: rest, triHull2D v) = triHull2D u ∪ (⋃ v ∈ rest, triHull2D v) := by
            ext p
            simp
          rw [hUnionEq]
          exact ⟨(hClosed_tri u).union hCl_rest,
            (hSub u List.mem_cons_self).union_of_isClosed hCont_rest (hClosed_tri u) hCl_rest⟩
    have hCont_conv : ContinuousOn Φ_lo
        (convexHull ℝ {p : ℝ × ℝ | p ∈ parabolaPoly P_lo.length}) := by
      rw [← hPH_lo.2.1]
      exact (hClosedCont_list uTris_lo hCont_tri).2
    have hPre_Dlo : IsPreconnected (⋃ t ∈ tris_lo, triHull2D t) := by
      rw [← hPH_lo.2.2.2.2.1.image_eq]
      exact (convex_convexHull ℝ _).isPreconnected.image Φ_lo hCont_conv
    have hDlo_eq : (⋃ t ∈ tris_lo, triHull2D t) = filledPoly2D P_lo := by
      ext x
      by_cases hx_edge : x ∈ polyEdgeSet2D P_lo
      · exact ⟨fun _ => Or.inl hx_edge, fun _ => hTri_lo.2.2.2.1 hx_edge⟩
      · have hiff := (hTri_lo.2.2.2.2.1 x hx_edge).1
        rw [hε_lo] at hiff
        simp only [filledPoly2D, Set.mem_ofPred_eq, hx_edge, false_or]
        exact hiff
    rw [hDlo_eq] at hPre_Dlo
    have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ filledPoly2D P_lo := Or.inr hw0_lo
    have hEq_w := hWind.2.2.1 P_hi hSimp_hi.1 (filledPoly2D P_lo)
      hPre_Dlo hDisj_Plo_Phi y hy (0, 0) h0_mem
    rwa [hw0_hi] at hEq_w

  let Φ_2D : ℝ × ℝ → ℝ × ℝ := fun q =>
    if q.2 < -(5 / 32) then Ψ_lo q
    else if q.2 ≤ 5 / 32 then omega2D (f_band q)
    else Ψ_hi q

  have hΦ_eq_lo : ∀ θ : ℝ, ∀ z ∈ Set.Icc (-(3 / 16) : ℝ) (-(5 / 32)),
      Φ_2D (θ, z) = Ψ_lo (θ, z) := by
    intro θ z hz
    dsimp only [Φ_2D]
    by_cases hlt : z < -(5 / 32)
    · rw [ite_eq_left hlt]
    · have hz_eq : z = -(5 / 32) := by linarith [hz.2]
      rw [ite_eq_right hlt, ite_eq_left (by linarith : z ≤ 5 / 32), hz_eq, (hBdry_Ψlo θ).2]

  have hΦ_eq_mid : ∀ θ z : ℝ, |z| ≤ 5 / 32 →
      Φ_2D (θ, z) = omega2D (f_band (θ, z)) := by
    intro θ z hz
    rcases abs_le.mp hz with ⟨hz_lo, hz_hi⟩
    dsimp only [Φ_2D]
    rw [ite_eq_right (by linarith : ¬ (z < -(5 / 32))), ite_eq_left hz_hi]

  have hΦ_eq_hi : ∀ θ : ℝ, ∀ z ∈ Set.Icc (5 / 32 : ℝ) (3 / 16),
      Φ_2D (θ, z) = Ψ_hi (θ, z) := by
    intro θ z hz
    dsimp only [Φ_2D]
    by_cases hle : z ≤ 5 / 32
    · have hz_eq : z = 5 / 32 := by linarith [hz.1]
      rw [ite_eq_right (by linarith : ¬ (z < -(5 / 32))), ite_eq_left hle, hz_eq, (hBdry_Ψhi θ).1]
    · rw [ite_eq_right (by linarith : ¬ (z < -(5 / 32))), ite_eq_right hle]

  have hΦ_per : ∀ θ z : ℝ, Φ_2D (θ + 1, z) = Φ_2D (θ, z) := by
    intro θ z
    dsimp only [Φ_2D]
    split_ifs
    · exact hPer_Ψlo θ z
    · exact hOmg_band_per1 θ z
    · exact hPer_Ψhi θ z

  have hΦ_ann : ∀ θ : ℝ, ∀ z ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16),
      Φ_2D (θ, z) ∈ annulusSq12 := by
    intro θ z hz
    by_cases hlt : z < -(5 / 32)
    · have hz_lo : z ∈ Set.Icc (-(3 / 16) : ℝ) (-(5 / 32)) := ⟨hz.1, le_of_lt hlt⟩
      rw [hΦ_eq_lo θ z hz_lo]
      exact hSubAnn_lo (hInFill_Ψlo θ z hz_lo)
    · by_cases hle : z ≤ 5 / 32
      · have hz_abs : |z| ≤ 5 / 32 := abs_le.mpr ⟨by linarith, hle⟩
        rw [hΦ_eq_mid θ z hz_abs]
        exact (hOmg_band_box θ z hz_abs).1
      · have hz_hi : z ∈ Set.Icc (5 / 32 : ℝ) (3 / 16) := ⟨by linarith, hz.2⟩
        rw [hΦ_eq_hi θ z hz_hi]
        exact hSubAnn_hi (hInFill_Ψhi θ z hz_hi)

  have hΦ_bdry : ∀ θ : ℝ,
      Φ_2D (θ, -(3 / 16)) = omega2D (θ, -(3 / 16)) ∧
      Φ_2D (θ, 3 / 16) = omega2D (θ, 3 / 16) := by
    intro θ
    refine ⟨?_, ?_⟩
    · rw [hΦ_eq_lo θ (-(3 / 16)) ⟨le_rfl, by norm_num⟩, (hBdry_Ψlo θ).1]
    · rw [hΦ_eq_hi θ (3 / 16) ⟨by norm_num, le_rfl⟩, (hBdry_Ψhi θ).2]

  have hRegimeA_props : ∀ θ z : ℝ, -(3 / 16) ≤ z → z < -(5 / 32) →
      Φ_2D (θ, z) ∉ polyEdgeSet2D P_lo ∧
      wRay P_lo (Φ_2D (θ, z)) = 1 ∧
      wRay P_hi (Φ_2D (θ, z)) = 1 := by
    intro θ z hz_lo hz_lt
    have hz_mem : z ∈ Set.Icc (-(3 / 16) : ℝ) (-(5 / 32)) := ⟨hz_lo, le_of_lt hz_lt⟩
    rw [hΦ_eq_lo θ z hz_mem]
    have hfill : Ψ_lo (θ, z) ∈ filledPoly2D Q_lo_N ∪ filledPoly2D Q_lo_S :=
      hInFill_Ψlo θ z hz_mem
    have hnot_Plo : Ψ_lo (θ, z) ∉ polyEdgeSet2D P_lo := by
      rcases lt_or_eq_of_le hz_lo with hgt | rfl
      · rw [← hRange_lo]
        exact (hAvoid_Ψlo θ z ⟨hgt, hz_lt⟩).2
      · rw [(hBdry_Ψlo θ).1, ← hRange_lo]
        rintro ⟨t, _, hEq⟩
        have h1 := hSq1_max θ
        have hgt := (hOmg_band_box t (-(5 / 32)) (by norm_num)).2.1
        change 4 / 3 < max (|(γ_lo t).1|) (|(γ_lo t).2|) at hgt
        rw [hEq] at hgt
        linarith
    have hw_lo : wRay P_lo (Ψ_lo (θ, z)) = 1 := hwRay_lo_col _ hfill hnot_Plo
    exact ⟨hnot_Plo, hw_lo, hwRay_hi_on_Plo _ (Or.inr hw_lo)⟩

  have hRegimeC_props : ∀ θ z : ℝ, 5 / 32 < z → z ≤ 3 / 16 →
      Φ_2D (θ, z) ∉ polyEdgeSet2D P_hi ∧
      wRay P_hi (Φ_2D (θ, z)) = 0 := by
    intro θ z hz_gt hz_hi
    have hz_mem : z ∈ Set.Icc (5 / 32 : ℝ) (3 / 16) := ⟨le_of_lt hz_gt, hz_hi⟩
    rw [hΦ_eq_hi θ z hz_mem]
    have hfill : Ψ_hi (θ, z) ∈ filledPoly2D Q_hi_N ∪ filledPoly2D Q_hi_S :=
      hInFill_Ψhi θ z hz_mem
    have hnot_Phi : Ψ_hi (θ, z) ∉ polyEdgeSet2D P_hi := by
      rcases lt_or_eq_of_le hz_hi with hlt | rfl
      · rw [← hRange_hi]
        exact (hAvoid_Ψhi θ z ⟨hz_gt, hlt⟩).1
      · rw [(hBdry_Ψhi θ).2, ← hRange_hi]
        rintro ⟨t, _, hEq⟩
        have h2 := hSq2_max θ
        have hlt := (hOmg_band_box t (5 / 32) (by norm_num)).2.2
        change max (|(γ_hi t).1|) (|(γ_hi t).2|) < 5 / 3 at hlt
        rw [hEq] at hlt
        linarith
    exact ⟨hnot_Phi, hwRay_hi_col _ hfill hnot_Phi⟩

  have hNot_AB : ∀ θ₁ z₁ θ₂ z₂ : ℝ,
      -(3 / 16) ≤ z₁ → z₁ < -(5 / 32) → |z₂| ≤ 5 / 32 →
      Φ_2D (θ₁, z₁) ≠ Φ_2D (θ₂, z₂) := by
    intro θ₁ z₁ θ₂ z₂ hz₁_lo hz₁_lt hz₂ hEq
    obtain ⟨hnot_Plo, hw_lo1, _⟩ := hRegimeA_props θ₁ z₁ hz₁_lo hz₁_lt
    rcases abs_le.mp hz₂ with ⟨hz₂_lo, hz₂_hi⟩
    rw [hΦ_eq_mid θ₂ z₂ hz₂] at hEq
    rcases lt_or_eq_of_le hz₂_lo with hgt_lo | rfl
    · rcases lt_or_eq_of_le hz₂_hi with hlt_hi | rfl
      · have hw0 : wRay P_lo (omega2D (f_band (θ₂, z₂))) = 0 :=
          (hMid_band θ₂ z₂ ⟨hgt_lo, hlt_hi⟩).2.2.1
        rw [← hEq] at hw0
        omega
      · have hmem_hi : γ_hi θ₂ ∈ polyEdgeSet2D P_hi := by
          rw [← hRange_hi]; exact ⟨θ₂, Set.mem_univ _, rfl⟩
        have hw0 : wRay P_lo (γ_hi θ₂) = 0 := hPhi_out_lo (γ_hi θ₂) hmem_hi
        change Φ_2D (θ₁, z₁) = γ_hi θ₂ at hEq
        rw [← hEq] at hw0
        omega
    · have hmem_lo : γ_lo θ₂ ∈ polyEdgeSet2D P_lo := by
        rw [← hRange_lo]; exact ⟨θ₂, Set.mem_univ _, rfl⟩
      exact hnot_Plo (hEq ▸ hmem_lo)

  have hNot_BC : ∀ θ₁ z₁ θ₂ z₂ : ℝ,
      |z₁| ≤ 5 / 32 → 5 / 32 < z₂ → z₂ ≤ 3 / 16 →
      Φ_2D (θ₁, z₁) ≠ Φ_2D (θ₂, z₂) := by
    intro θ₁ z₁ θ₂ z₂ hz₁ hz₂_gt hz₂_hi hEq
    obtain ⟨hnot_Phi, hw_hi0⟩ := hRegimeC_props θ₂ z₂ hz₂_gt hz₂_hi
    rcases abs_le.mp hz₁ with ⟨hz₁_lo, hz₁_hi⟩
    rw [hΦ_eq_mid θ₁ z₁ hz₁] at hEq
    rcases lt_or_eq_of_le hz₁_hi with hlt_hi | rfl
    · rcases lt_or_eq_of_le hz₁_lo with hgt_lo | rfl
      · have hw1 : wRay P_hi (omega2D (f_band (θ₁, z₁))) = 1 :=
          (hMid_band θ₁ z₁ ⟨hgt_lo, hlt_hi⟩).2.2.2
        rw [hEq] at hw1
        omega
      · have hmem_lo : γ_lo θ₁ ∈ polyEdgeSet2D P_lo := by
          rw [← hRange_lo]; exact ⟨θ₁, Set.mem_univ _, rfl⟩
        have hw1 : wRay P_hi (γ_lo θ₁) = 1 := hPlo_in_hi (γ_lo θ₁) hmem_lo
        change γ_lo θ₁ = Φ_2D (θ₂, z₂) at hEq
        rw [hEq] at hw1
        omega
    · have hmem_hi : γ_hi θ₁ ∈ polyEdgeSet2D P_hi := by
        rw [← hRange_hi]; exact ⟨θ₁, Set.mem_univ _, rfl⟩
      exact hnot_Phi (hEq.symm ▸ hmem_hi)

  have hNot_AC : ∀ θ₁ z₁ θ₂ z₂ : ℝ,
      -(3 / 16) ≤ z₁ → z₁ < -(5 / 32) → 5 / 32 < z₂ → z₂ ≤ 3 / 16 →
      Φ_2D (θ₁, z₁) ≠ Φ_2D (θ₂, z₂) := by
    intro θ₁ z₁ θ₂ z₂ hz₁_lo hz₁_lt hz₂_gt hz₂_hi hEq
    have hw1 := (hRegimeA_props θ₁ z₁ hz₁_lo hz₁_lt).2.2
    have hw0 := (hRegimeC_props θ₂ z₂ hz₂_gt hz₂_hi).2
    rw [hEq] at hw1
    omega

  have hΦ_inj : ∀ θ₁ θ₂ : ℝ,
      ∀ z₁ ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16),
      ∀ z₂ ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16),
      Φ_2D (θ₁, z₁) = Φ_2D (θ₂, z₂) →
      ∃ k : ℤ, θ₁ - θ₂ = (k : ℝ) ∧ z₁ = z₂ := by
    intro θ₁ θ₂ z₁ hz₁ z₂ hz₂ hEq
    by_cases h1A : z₁ < -(5 / 32)
    · by_cases h2A : z₂ < -(5 / 32)
      · have hz₁_lo : z₁ ∈ Set.Icc (-(3 / 16) : ℝ) (-(5 / 32)) := ⟨hz₁.1, le_of_lt h1A⟩
        have hz₂_lo : z₂ ∈ Set.Icc (-(3 / 16) : ℝ) (-(5 / 32)) := ⟨hz₂.1, le_of_lt h2A⟩
        rw [hΦ_eq_lo θ₁ z₁ hz₁_lo, hΦ_eq_lo θ₂ z₂ hz₂_lo] at hEq
        obtain ⟨hz_eq, k, hk⟩ := hInj_Ψlo θ₁ θ₂ z₁ hz₁_lo z₂ hz₂_lo hEq
        exact ⟨k, hk, hz_eq⟩
      · by_cases h2B : z₂ ≤ 5 / 32
        · exact absurd hEq (hNot_AB θ₁ z₁ θ₂ z₂ hz₁.1 h1A (abs_le.mpr ⟨by linarith, h2B⟩))
        · exact absurd hEq (hNot_AC θ₁ z₁ θ₂ z₂ hz₁.1 h1A (by linarith) hz₂.2)
    · by_cases h1B : z₁ ≤ 5 / 32
      · have hz₁_abs : |z₁| ≤ 5 / 32 := abs_le.mpr ⟨by linarith, h1B⟩
        by_cases h2A : z₂ < -(5 / 32)
        · exact absurd hEq.symm (hNot_AB θ₂ z₂ θ₁ z₁ hz₂.1 h2A hz₁_abs)
        · by_cases h2B : z₂ ≤ 5 / 32
          · have hz₂_abs : |z₂| ≤ 5 / 32 := abs_le.mpr ⟨by linarith, h2B⟩
            rw [hΦ_eq_mid θ₁ z₁ hz₁_abs, hΦ_eq_mid θ₂ z₂ hz₂_abs] at hEq
            obtain ⟨hz_eq, k, hk⟩ := hWaist_inj θ₁ z₁ θ₂ z₂ hz₁_abs hz₂_abs hEq
            exact ⟨k, hk, hz_eq⟩
          · exact absurd hEq (hNot_BC θ₁ z₁ θ₂ z₂ hz₁_abs (by linarith) hz₂.2)
      · have hz₁_gt : 5 / 32 < z₁ := by linarith
        by_cases h2A : z₂ < -(5 / 32)
        · exact absurd hEq.symm (hNot_AC θ₂ z₂ θ₁ z₁ hz₂.1 h2A hz₁_gt hz₁.2)
        · by_cases h2B : z₂ ≤ 5 / 32
          · exact absurd hEq.symm
              (hNot_BC θ₂ z₂ θ₁ z₁ (abs_le.mpr ⟨by linarith, h2B⟩) hz₁_gt hz₁.2)
          · have hz₁_hi : z₁ ∈ Set.Icc (5 / 32 : ℝ) (3 / 16) := ⟨le_of_lt hz₁_gt, hz₁.2⟩
            have hz₂_hi : z₂ ∈ Set.Icc (5 / 32 : ℝ) (3 / 16) := ⟨by linarith, hz₂.2⟩
            rw [hΦ_eq_hi θ₁ z₁ hz₁_hi, hΦ_eq_hi θ₂ z₂ hz₂_hi] at hEq
            obtain ⟨hz_eq, k, hk⟩ := hInj_Ψhi θ₁ θ₂ z₁ hz₁_hi z₂ hz₂_hi hEq
            exact ⟨k, hk, hz_eq⟩

  have hPA_Φ_lo :
      IsPiecewiseAffineMapOn (stripBandBox3 (-(3 / 16)) (-(5 / 32))) (liftStrip2D Φ_2D) := by
    refine hPACongr hPA_Ψlo ?_
    intro p hp
    dsimp only [liftStrip2D]
    rw [hΦ_eq_lo (p 0) (p 1) ⟨hp.2.2.1, hp.2.2.2.1⟩]

  have hPA_Φ_hi :
      IsPiecewiseAffineMapOn (stripBandBox3 (5 / 32) (3 / 16)) (liftStrip2D Φ_2D) := by
    refine hPACongr hPA_Ψhi ?_
    intro p hp
    dsimp only [liftStrip2D]
    rw [hΦ_eq_hi (p 0) (p 1) ⟨hp.2.2.1, hp.2.2.2.1⟩]

  exact z_equiv_annulus_lift_and_two_sided_untwist
    hPAOpen hAffPA hSmulPA hLatPA hMkPA hOmg
    f_band Φ_2D
    hInj_band hBound_band hEquiv_band hPA_band
    hΦ_per hΦ_ann hΦ_eq_mid hΦ_bdry hΦ_inj hPA_Φ_lo hPA_Φ_hi


theorem z_equiv_strip_periodic_slab_and_group_laws : PAOpenAndSubPartitionProp →
    (∀ (a₀ : ℝ) (F : R3 → R3),
      IsPiecewiseAffineMapOn (stripSlab3 a₀ (a₀ + 1)) F →
      (∀ p : R3, F (p + BraidClosure.mkR3 1 0 0) = F p + BraidClosure.mkR3 1 0 0) →
      ∀ a b : ℝ, a < b → IsPiecewiseAffineMapOn (stripSlab3 a b) F) ∧
    (∀ ψ ψ_inv φ φ_inv : ℝ × ℝ → ℝ × ℝ,
      IsZEquivStripPL2D ψ ψ_inv →
      IsZEquivStripPL2D φ φ_inv →
      IsZEquivStripPL2D (compStrip2D ψ φ) (compStrip2D φ_inv ψ_inv)) ∧
    (∀ φ φ_inv : ℝ × ℝ → ℝ × ℝ,
      IsZEquivStripPL2D φ φ_inv →
      IsZEquivStripPL2D (reflectStrip2D φ) (reflectStrip2D φ_inv)) ∧
    (∀ ψ ψ_inv : ℝ × ℝ → ℝ × ℝ,
      IsZEquivStripPL2D ψ ψ_inv →
      IsZEquivStripConcordant ψ ψ_inv →
      IsZEquivStripConcordant ψ_inv ψ) ∧
    (∀ α α_inv β β_inv : ℝ × ℝ → ℝ × ℝ,
      IsZEquivStripConcordant α α_inv →
      IsZEquivStripConcordant β β_inv →
      IsZEquivStripConcordant (compStrip2D α β) (compStrip2D β_inv α_inv)) ∧
    (∀ φ φ_inv : ℝ × ℝ → ℝ × ℝ,
      IsZEquivStripConcordant (reflectStrip2D φ) (reflectStrip2D φ_inv) →
      IsZEquivStripConcordant φ φ_inv) :=
by
  classical
  intro hPAOpen

  have hR3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hInnerMk : ∀ (a b c : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 a b c) x = a * x 0 + b * x 1 + c * x 2 := by
    intro a b c x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change inner ℝ a (x 0) + inner ℝ b (x 1) + inner ℝ c (x 2) =
      a * x 0 + b * x 1 + c * x 2
    simp only [RCLike.inner_apply, conj_trivial]
    ring

  let shVec : ℝ → R3 := fun d => BraidClosure.mkR3 d 0 0
  let e₀ : R3 := BraidClosure.mkR3 1 0 0

  have hAddSh0 : ∀ (d : ℝ) (p : R3), (p + shVec d) 0 = p 0 + d := fun _ _ => rfl
  have hAddSh1 : ∀ (d : ℝ) (p : R3), (p + shVec d) 1 = p 1 := fun _ p => add_zero (p 1)
  have hAddSh2 : ∀ (d : ℝ) (p : R3), (p + shVec d) 2 = p 2 := fun _ p => add_zero (p 2)

  have hShZero : ∀ p : R3, p + shVec 0 = p := by
    intro p
    apply hR3_ext
    · exact add_zero (p 0)
    · exact add_zero (p 1)
    · exact add_zero (p 2)

  have hShAdd : ∀ (d₁ d₂ : ℝ) (p : R3), p + shVec (d₁ + d₂) = (p + shVec d₁) + shVec d₂ := by
    intro d₁ d₂ p
    apply hR3_ext
    · change p 0 + (d₁ + d₂) = (p 0 + d₁) + d₂; ring
    · change p 1 + 0 = (p 1 + 0) + 0; ring
    · change p 2 + 0 = (p 2 + 0) + 0; ring

  let mkLin0 : ℝ → (R3 →ₗ[ℝ] R3) := fun c =>
    { toFun := fun x => BraidClosure.mkR3 (c * x 0) (x 1) (x 2)
      map_add' := fun x y => by
        apply hR3_ext
        · change c * (x 0 + y 0) = c * x 0 + c * y 0; ring
        · rfl
        · rfl
      map_smul' := fun r x => by
        apply hR3_ext
        · change c * (r * x 0) = r * (c * x 0); ring
        · rfl
        · rfl }

  let mkAff0 : ℝ → ℝ → (R3 →ᵃ[ℝ] R3) := fun c d =>
    { toFun := fun x => BraidClosure.mkR3 (c * x 0 + d) (x 1) (x 2)
      linear := mkLin0 c
      map_vadd' := fun p v => by
        rw [vadd_eq_add, vadd_eq_add]
        apply hR3_ext
        · change c * (v 0 + p 0) + d = c * v 0 + (c * p 0 + d); ring
        · rfl
        · rfl }

  have hSingleAffPA : ∀ {X : Set R3} {cells_X : List PolyCell3} (L : R3 →ᵃ[ℝ] R3),
      IsPolyCellPartition X cells_X → IsPiecewiseAffineMapOn X L := by
    intro X cells_X L hPart
    exact ⟨L.continuous_of_finiteDimensional.continuousOn,
      cells_X, hPart, fun _ _ => ⟨L, Set.eqOn_refl L _⟩⟩

  have hCompAffLeft : ∀ {X : Set R3} {F : R3 → R3} (L : R3 →ᵃ[ℝ] R3),
      IsPiecewiseAffineMapOn X F → IsPiecewiseAffineMapOn X (fun x => L (F x)) := by
    intro X F L hPA
    obtain ⟨cells, hPart, hAff⟩ := hPA.2
    refine ⟨L.continuous_of_finiteDimensional.comp_continuousOn hPA.1, cells, hPart, ?_⟩
    intro H hH
    obtain ⟨A, hA⟩ := hAff H hH
    exact ⟨L.comp A, fun x hx => congrArg L (hA hx)⟩

  have hClosed_slab : ∀ a b : ℝ, IsClosed (stripSlab3 a b) := by
    intro a b
    have hEq : stripSlab3 a b =
        {p : R3 | a ≤ p 0} ∩ ({p : R3 | p 0 ≤ b} ∩
          ({p : R3 | |p 1| ≤ 3 / 16} ∩ ({p : R3 | 0 ≤ p 2} ∩ {p : R3 | p 2 ≤ 1}))) := by
      ext p
      simp only [stripSlab3, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [hEq]
    exact (isClosed_le continuous_const (hCont_coord 0)).inter
      ((isClosed_le (hCont_coord 0) continuous_const).inter
        ((isClosed_le (hCont_coord 1).abs continuous_const).inter
          ((isClosed_le continuous_const (hCont_coord 2)).inter
            (isClosed_le (hCont_coord 2) continuous_const))))

  have hComp_slab : ∀ a b : ℝ, IsCompact (stripSlab3 a b) := by
    intro a b
    let M₀ : ℝ := max (|a|) (|b|)
    let R : ℝ := M₀ + 2
    have hM₀_nonneg : 0 ≤ M₀ := le_trans (abs_nonneg a) (le_max_left _ _)
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) R) (hClosed_slab a b) ?_
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right]
    have hp0_abs : |p 0| ≤ M₀ := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have h1 : -M₀ ≤ -|a| := neg_le_neg (le_max_left (|a|) (|b|))
        have h2 : -|a| ≤ a := neg_abs_le a
        linarith [hp.1]
      · have h1 : b ≤ |b| := le_abs_self b
        have h2 : |b| ≤ M₀ := le_max_right (|a|) (|b|)
        linarith [hp.2.1]
    have hp1_abs : |p 1| ≤ 1 := by linarith [hp.2.2.1]
    have hp2_abs : |p 2| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2.2.2.1], hp.2.2.2.2⟩
    have hsq0 : |p 0| ^ 2 ≤ M₀ ^ 2 := by nlinarith [abs_nonneg (p 0)]
    have hsq1 : |p 1| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (p 1)]
    have hsq2 : |p 2| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (p 2)]
    have hnorm_sq : ‖p‖ ^ 2 = ∑ i : Fin 3, ‖p.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) p
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖p.ofLp 0‖ ^ 2 = |p 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖p.ofLp 1‖ ^ 2 = |p 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖p.ofLp 2‖ ^ 2 = |p 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hR_eq : R = M₀ + 2 := rfl
    nlinarith [norm_nonneg p]

  let slabCell : ℝ → ℝ → PolyCell3 := fun a b =>
    [(BraidClosure.mkR3 (-1) 0 0, -a), (BraidClosure.mkR3 1 0 0, b),
     (BraidClosure.mkR3 0 (-1) 0, 3 / 16), (BraidClosure.mkR3 0 1 0, 3 / 16),
     (BraidClosure.mkR3 0 0 (-1), 0), (BraidClosure.mkR3 0 0 1, 1)]

  have hCellEq : ∀ a b : ℝ, polyCellSet (slabCell a b) = stripSlab3 a b := by
    intro a b
    ext x
    dsimp only [polyCellSet, slabCell, stripSlab3]
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, hInnerMk]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩,
        by linarith, by linarith⟩
    · rintro ⟨ha, hb, h1, h2a, h2b⟩
      rcases abs_le.mp h1 with ⟨h1a, h1b⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

  have hPart_slab : ∀ {a b : ℝ}, a < b → IsPolyCellPartition (stripSlab3 a b) [slabCell a b] := by
    intro a b hab
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_singleton.mp hH with rfl
      rw [hCellEq a b]
      let U : Set R3 := {x : R3 | a < x 0 ∧ x 0 < b ∧ |x 1| < 3 / 16 ∧ 0 < x 2 ∧ x 2 < 1}
      have hOpen_U : IsOpen U :=
        (isOpen_lt continuous_const (hCont_coord 0)).inter
          ((isOpen_lt (hCont_coord 0) continuous_const).inter
            ((isOpen_lt (hCont_coord 1).abs continuous_const).inter
              ((isOpen_lt continuous_const (hCont_coord 2)).inter
                (isOpen_lt (hCont_coord 2) continuous_const))))
      have hSub_U : U ⊆ stripSlab3 a b := fun x hx =>
        ⟨le_of_lt hx.1, le_of_lt hx.2.1, le_of_lt hx.2.2.1,
          le_of_lt hx.2.2.2.1, le_of_lt hx.2.2.2.2⟩
      refine ⟨BraidClosure.mkR3 ((a + b) / 2) 0 (1 / 2),
        mem_interior.mpr ⟨U, hSub_U, hOpen_U, ?_⟩⟩
      dsimp only [U]
      change a < (a + b) / 2 ∧ (a + b) / 2 < b ∧ |(0 : ℝ)| < 3 / 16 ∧
        (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
      exact ⟨by linarith, by linarith, by norm_num, by norm_num, by norm_num⟩
    · intro i j hij
      exfalso
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      exact hij (Fin.ext (by omega))
    · ext x
      simp only [Set.mem_ofPred_eq, List.mem_singleton, exists_eq_left, hCellEq a b]

  have hUnion_slab : ∀ {c₁ c₂ c₃ : ℝ}, c₁ ≤ c₂ → c₂ ≤ c₃ →
      stripSlab3 c₁ c₂ ∪ stripSlab3 c₂ c₃ = stripSlab3 c₁ c₃ := by
    intro c₁ c₂ c₃ h12 h23
    ext p
    constructor
    · rintro (hp | hp)
      · exact ⟨hp.1, le_trans hp.2.1 h23, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
      · exact ⟨le_trans h12 hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
    · intro hp
      rcases le_total (p 0) c₂ with hle | hge
      · exact Or.inl ⟨hp.1, hle, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
      · exact Or.inr ⟨hge, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩

  have hDisj_slab : ∀ c₁ c₂ c₃ : ℝ,
      Disjoint (interior (stripSlab3 c₁ c₂)) (interior (stripSlab3 c₂ c₃)) := by
    intro c₁ c₂ c₃
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hc₂_le : c₂ ≤ x 0 := (interior_subset hx₂).1
    let g : ℝ → R3 := fun t => BraidClosure.mkR3 (x 0 + t) (x 1) (x 2)
    have hg0 : g 0 = x := by
      apply hR3_ext
      · change x 0 + 0 = x 0; ring
      · rfl
      · rfl
    have hCont_g : Continuous g := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [g, BraidClosure.mkR3]
      · exact continuous_const.add continuous_id
      · exact continuous_const
      · exact continuous_const
    have hNhds : g ⁻¹' interior (stripSlab3 c₁ c₂) ∈ nhds (0 : ℝ) :=
      hCont_g.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (hg0.symm ▸ hx₁))
    obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
    have hInBall : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < ε / 2)]
      linarith
    have hMem : g (ε / 2) ∈ stripSlab3 c₁ c₂ := interior_subset (hBall hInBall)
    have hle : x 0 + ε / 2 ≤ c₂ := hMem.2.1
    linarith

  have hAppendPart : ∀ {X₁ X₂ : Set R3} {L₁ L₂ : List PolyCell3},
      IsPolyCellPartition X₁ L₁ →
      IsPolyCellPartition X₂ L₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPolyCellPartition (X₁ ∪ X₂) (L₁ ++ L₂) := by
    intro X₁ X₂ L₁ L₂ hP₁ hP₂ hDisjInt
    have hSub₁ : ∀ H ∈ L₁, polyCellSet H ⊆ X₁ := by
      intro H hH x hx
      rw [hP₁.2.2]
      exact ⟨H, hH, hx⟩
    have hSub₂ : ∀ H ∈ L₂, polyCellSet H ⊆ X₂ := by
      intro H hH x hx
      rw [hP₂.2.2]
      exact ⟨H, hH, hx⟩
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · exact hP₁.1 H h1
      · exact hP₂.1 H h2
    · intro i j hij
      by_cases hi : i.val < L₁.length <;> by_cases hj : j.val < L₁.length
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_left hj]
        refine hP₁.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ ?_
        intro h
        exact hij (Fin.ext (Fin.mk.inj h))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
        exact hDisjInt.mono (interior_mono (hSub₁ _ (List.getElem_mem _)))
          (interior_mono (hSub₂ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
        exact hDisjInt.symm.mono (interior_mono (hSub₂ _ (List.getElem_mem _)))
          (interior_mono (hSub₁ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        have hi_len : i.val < L₁.length + L₂.length := by
          simpa only [List.length_append] using i.isLt
        have hj_len : j.val < L₁.length + L₂.length := by
          simpa only [List.length_append] using j.isLt
        have hi2 : i.val - L₁.length < L₂.length := by omega
        have hj2 : j.val - L₁.length < L₂.length := by omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hi),
          List.getElem_append_right (Nat.le_of_not_lt hj)]
        refine hP₂.2.1 ⟨i.val - L₁.length, hi2⟩ ⟨j.val - L₁.length, hj2⟩ ?_
        intro h
        have hval : i.val - L₁.length = j.val - L₁.length := Fin.mk.inj h
        exact hij (Fin.ext (by omega))
    · ext x
      rw [hP₁.2.2, hP₂.2.2]
      constructor
      · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
        · exact ⟨H, List.mem_append_left _ hH, hx⟩
        · exact ⟨H, List.mem_append_right _ hH, hx⟩
      · rintro ⟨H, hH, hx⟩
        rcases List.mem_append.mp hH with h1 | h2
        · exact Or.inl ⟨H, h1, hx⟩
        · exact Or.inr ⟨H, h2, hx⟩

  have hPastePA : ∀ {X₁ X₂ : Set R3} {F F₁ F₂ : R3 → R3},
      IsClosed X₁ →
      IsClosed X₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPiecewiseAffineMapOn X₁ F₁ →
      IsPiecewiseAffineMapOn X₂ F₂ →
      Set.EqOn F F₁ X₁ →
      Set.EqOn F F₂ X₂ →
      IsPiecewiseAffineMapOn (X₁ ∪ X₂) F := by
    intro X₁ X₂ F F₁ F₂ hCl₁ hCl₂ hDisj hPA₁ hPA₂ hEq₁ hEq₂
    have hCont : ContinuousOn F (X₁ ∪ X₂) :=
      (hPA₁.1.congr hEq₁).union_of_isClosed (hPA₂.1.congr hEq₂) hCl₁ hCl₂
    obtain ⟨L₁, hP₁, hA₁⟩ := hPA₁.2
    obtain ⟨L₂, hP₂, hA₂⟩ := hPA₂.2
    refine ⟨hCont, L₁ ++ L₂, hAppendPart hP₁ hP₂ hDisj, ?_⟩
    intro H hH
    rcases List.mem_append.mp hH with h1 | h2
    · obtain ⟨A, hA⟩ := hA₁ H h1
      refine ⟨A, (hEq₁.mono ?_).trans hA⟩
      intro x hx
      rw [hP₁.2.2]
      exact ⟨H, h1, hx⟩
    · obtain ⟨A, hA⟩ := hA₂ H h2
      refine ⟨A, (hEq₂.mono ?_).trans hA⟩
      intro x hx
      rw [hP₂.2.2]
      exact ⟨H, h2, hx⟩

  have hMapsToSlab : ∀ {a b : ℝ} {G : R3 → R3},
      a < b →
      ContinuousOn G (stripSlab3 a b) →
      (∀ p ∈ stripSlab3 a b, |(G p) 1| ≤ 3 / 16 ∧ (G p) 2 ∈ Set.Icc (0 : ℝ) 1) →
      ∃ M : ℝ, 0 < M ∧ Set.MapsTo G (stripSlab3 a b) (stripSlab3 (-M) M) := by
    intro a b G hab hContG hStripG
    have hNe : (stripSlab3 a b).Nonempty := by
      refine ⟨BraidClosure.mkR3 a 0 0, ?_⟩
      change a ≤ a ∧ a ≤ b ∧ |(0 : ℝ)| ≤ 3 / 16 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1
      exact ⟨le_rfl, le_of_lt hab, by norm_num, le_rfl, zero_le_one⟩
    have hContAbs : ContinuousOn (fun p : R3 => |(G p) 0|) (stripSlab3 a b) :=
      (hCont_coord 0).abs.comp_continuousOn hContG
    obtain ⟨p_max, _, hMax⟩ := (hComp_slab a b).exists_isMaxOn hNe hContAbs
    have hMax' : ∀ p ∈ stripSlab3 a b, |(G p) 0| ≤ |(G p_max) 0| := isMaxOn_iff.mp hMax
    let M : ℝ := |(G p_max) 0| + 1
    have hM_pos : 0 < M := by
      dsimp only [M]
      linarith [abs_nonneg ((G p_max) 0)]
    refine ⟨M, hM_pos, ?_⟩
    intro p hp
    have h0_le : |(G p) 0| ≤ M := by
      have h := hMax' p hp
      dsimp only [M]
      linarith
    rcases abs_le.mp h0_le with ⟨hlo, hhi⟩
    obtain ⟨h1, h2a, h2b⟩ := hStripG p hp
    exact ⟨hlo, hhi, h1, h2a, h2b⟩

  have hSlabUpg : ∀ (a₀ : ℝ) (F : R3 → R3),
      IsPiecewiseAffineMapOn (stripSlab3 a₀ (a₀ + 1)) F →
      (∀ p : R3, F (p + BraidClosure.mkR3 1 0 0) = F p + BraidClosure.mkR3 1 0 0) →
      ∀ a b : ℝ, a < b → IsPiecewiseAffineMapOn (stripSlab3 a b) F := by
    intro a₀ F hPA₀ hPer₁ a b hab
    have hPerNat : ∀ (n : ℕ) (p : R3), F (p + shVec (n : ℝ)) = F p + shVec (n : ℝ) := by
      intro n
      induction n with
      | zero =>
        intro p
        simp only [Nat.cast_zero, hShZero]
      | succ n ih =>
        intro p
        have hstep1 : p + shVec ((n + 1 : ℕ) : ℝ) = (p + shVec (n : ℝ)) + e₀ := by
          rw [Nat.cast_add, Nat.cast_one]
          exact hShAdd (n : ℝ) 1 p
        have hstep2 : F p + shVec ((n + 1 : ℕ) : ℝ) = (F p + shVec (n : ℝ)) + e₀ := by
          rw [Nat.cast_add, Nat.cast_one]
          exact hShAdd (n : ℝ) 1 (F p)
        rw [hstep1, hPer₁, ih p, hstep2]
    have hPerZ : ∀ (k : ℤ) (p : R3), F (p + shVec (k : ℝ)) = F p + shVec (k : ℝ) := by
      intro k p
      cases k with
      | ofNat n =>
        simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using hPerNat n p
      | negSucc n =>
        let q : R3 := p + shVec ((Int.negSucc n : ℤ) : ℝ)
        have hqp : q + shVec ((n + 1 : ℕ) : ℝ) = p := by
          dsimp only [q]
          rw [← hShAdd]
          have hsum : ((Int.negSucc n : ℤ) : ℝ) + ((n + 1 : ℕ) : ℝ) = 0 := by
            push_cast
            ring
          rw [hsum, hShZero]
        have hFq : F p = F q + shVec ((n + 1 : ℕ) : ℝ) := by
          calc F p = F (q + shVec ((n + 1 : ℕ) : ℝ)) := by rw [hqp]
            _ = F q + shVec ((n + 1 : ℕ) : ℝ) := hPerNat (n + 1) q
        apply hR3_ext
        · have h0 := congrArg (fun x : R3 => x 0) hFq
          change (F q) 0 = (F p + shVec ((Int.negSucc n : ℤ) : ℝ)) 0
          rw [hAddSh0] at h0 ⊢
          push_cast at h0 ⊢
          linarith
        · have h1 := congrArg (fun x : R3 => x 1) hFq
          rw [hAddSh1] at h1 ⊢
          exact h1.symm
        · have h2 := congrArg (fun x : R3 => x 2) hFq
          rw [hAddSh2] at h2 ⊢
          exact h2.symm
    have hPA_unit : ∀ k : ℤ,
        IsPiecewiseAffineMapOn (stripSlab3 (a₀ + (k : ℝ)) (a₀ + (k : ℝ) + 1)) F := by
      intro k
      let X_k : Set R3 := stripSlab3 (a₀ + (k : ℝ)) (a₀ + (k : ℝ) + 1)
      let T_neg : R3 →ᵃ[ℝ] R3 := mkAff0 1 (-(k : ℝ))
      let T_pos : R3 →ᵃ[ℝ] R3 := mkAff0 1 (k : ℝ)
      have hMaps_Tneg : Set.MapsTo T_neg X_k (stripSlab3 a₀ (a₀ + 1)) := by
        intro x hx
        have h0 : (T_neg x) 0 = 1 * x 0 + -(k : ℝ) := rfl
        have h1 : (T_neg x) 1 = x 1 := rfl
        have h2 : (T_neg x) 2 = x 2 := rfl
        exact ⟨by rw [h0]; linarith [hx.1], by rw [h0]; linarith [hx.2.1],
          by rw [h1]; exact hx.2.2.1, by rw [h2]; exact hx.2.2.2.1, by rw [h2]; exact hx.2.2.2.2⟩
      have hPA_Tneg : IsPiecewiseAffineMapOn X_k T_neg :=
        hSingleAffPA T_neg (hPart_slab (by linarith))
      have hPA_comp1 : IsPiecewiseAffineMapOn X_k (fun x => F (T_neg x)) :=
        hPAOpen.2.1 X_k (stripSlab3 a₀ (a₀ + 1)) T_neg F
          (hComp_slab _ _) (hComp_slab _ _) hMaps_Tneg hPA_Tneg hPA₀
      have hPA_comp2 : IsPiecewiseAffineMapOn X_k (fun x => T_pos (F (T_neg x))) :=
        hCompAffLeft T_pos hPA_comp1
      have hEqF : (fun x => T_pos (F (T_neg x))) = F := by
        funext x
        have hx_sh : T_neg x + shVec (k : ℝ) = x := by
          apply hR3_ext
          · change (1 * x 0 + -(k : ℝ)) + (k : ℝ) = x 0; ring
          · exact add_zero (x 1)
          · exact add_zero (x 2)
        have hTpos_eq : ∀ y : R3, T_pos y = y + shVec (k : ℝ) := by
          intro y
          apply hR3_ext
          · change 1 * y 0 + (k : ℝ) = y 0 + (k : ℝ); ring
          · exact (add_zero (y 1)).symm
          · exact (add_zero (y 2)).symm
        rw [hTpos_eq (F (T_neg x)), ← hPerZ k (T_neg x), hx_sh]
      rwa [hEqF] at hPA_comp2
    have hPA_multi : ∀ (N : ℕ) (k : ℤ),
        IsPiecewiseAffineMapOn
          (stripSlab3 (a₀ + (k : ℝ)) (a₀ + (k : ℝ) + ((N + 1 : ℕ) : ℝ))) F := by
      intro N
      induction N with
      | zero =>
        intro k
        have h1 : ((0 + 1 : ℕ) : ℝ) = 1 := by norm_num
        rw [h1]
        exact hPA_unit k
      | succ N ih =>
        intro k
        let c₁ : ℝ := a₀ + (k : ℝ)
        let c₂ : ℝ := a₀ + (k : ℝ) + ((N + 1 : ℕ) : ℝ)
        let c₃ : ℝ := a₀ + (k : ℝ) + ((N + 1 + 1 : ℕ) : ℝ)
        have hN0 : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_nonneg (N + 1)
        have hc12 : c₁ ≤ c₂ := by dsimp only [c₁, c₂]; linarith
        have hc23 : c₂ ≤ c₃ := by dsimp only [c₂, c₃]; push_cast; linarith
        have hPA_right : IsPiecewiseAffineMapOn (stripSlab3 c₂ c₃) F := by
          have hc2_eq : c₂ = a₀ + ((k + (N + 1 : ℕ) : ℤ) : ℝ) := by
            dsimp only [c₂]; push_cast; ring
          have hc3_eq : c₃ = a₀ + ((k + (N + 1 : ℕ) : ℤ) : ℝ) + 1 := by
            dsimp only [c₃]; push_cast; ring
          rw [hc2_eq, hc3_eq]
          exact hPA_unit (k + (N + 1 : ℕ))
        have hPasted : IsPiecewiseAffineMapOn (stripSlab3 c₁ c₂ ∪ stripSlab3 c₂ c₃) F :=
          hPastePA (hClosed_slab c₁ c₂) (hClosed_slab c₂ c₃) (hDisj_slab c₁ c₂ c₃)
            (ih k) hPA_right (Set.eqOn_refl F _) (Set.eqOn_refl F _)
        rwa [hUnion_slab hc12 hc23] at hPasted
    let k_min : ℤ := Int.floor (a - a₀)
    let k_max : ℤ := Int.floor (b - a₀)
    have hk_min_le : (k_min : ℝ) ≤ a - a₀ := Int.floor_le (a - a₀)
    have hk_max_gt : b - a₀ < (k_max : ℝ) + 1 := Int.lt_floor_add_one (b - a₀)
    have hk_lt_real : (k_min : ℝ) < ((k_max + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    have hk_lt_int : k_min < k_max + 1 := Int.cast_lt.mp hk_lt_real
    have hk_sub_nonneg : 0 ≤ k_max - k_min := by omega
    let N : ℕ := (k_max - k_min).toNat
    have hN_int : (N : ℤ) = k_max - k_min := Int.toNat_of_nonneg hk_sub_nonneg
    have hN_real : (N : ℝ) = (k_max : ℝ) - (k_min : ℝ) := by
      have h := congrArg (fun z : ℤ => (z : ℝ)) hN_int
      simpa only [Int.cast_natCast, Int.cast_sub] using h
    have hSub : stripSlab3 a b ⊆
        stripSlab3 (a₀ + (k_min : ℝ)) (a₀ + (k_min : ℝ) + ((N + 1 : ℕ) : ℝ)) := by
      intro p hp
      have hlo : a₀ + (k_min : ℝ) ≤ a := by linarith
      have hhi : b ≤ a₀ + (k_min : ℝ) + ((N + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, hN_real]
        linarith
      exact ⟨le_trans hlo hp.1, le_trans hp.2.1 hhi, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
    exact hPAOpen.2.2.1 _ (stripSlab3 a b) [slabCell a b] F
      (hPA_multi N k_min) hSub (hPart_slab hab)

  have hLiftComp : ∀ (f g : ℝ × ℝ → ℝ × ℝ) (p : R3),
      liftStrip2D (compStrip2D f g) p = liftStrip2D f (liftStrip2D g p) := by
    intro f g p
    unfold liftStrip2D compStrip2D
    dsimp only
    rw [hMk0, hMk1, hMk2, Prod.mk.eta]

  have hLiftPer : ∀ {f : ℝ × ℝ → ℝ × ℝ},
      (∀ θ z : ℝ, f (θ + 1, z) = ((f (θ, z)).1 + 1, (f (θ, z)).2)) →
      ∀ p : R3, liftStrip2D f (p + e₀) = liftStrip2D f p + e₀ := by
    intro f hf p
    have hp0 : (p + e₀) 0 = p 0 + 1 := rfl
    have hp1 : (p + e₀) 1 = p 1 := add_zero (p 1)
    have hp2 : (p + e₀) 2 = p 2 := add_zero (p 2)
    unfold liftStrip2D
    rw [hp0, hp1, hp2, hf (p 0) (p 1)]
    apply hR3_ext
    · rfl
    · exact (add_zero _).symm
    · exact (add_zero _).symm

  have hLiftCompPA01 : ∀ {f g : ℝ × ℝ → ℝ × ℝ},
      IsPiecewiseAffineMapOn (stripSlab3 0 1) (liftStrip2D g) →
      (∀ θ z : ℝ, |z| ≤ 3 / 16 → |(g (θ, z)).2| ≤ 3 / 16) →
      IsPiecewiseAffineMapOn (stripSlab3 0 1) (liftStrip2D f) →
      (∀ θ z : ℝ, f (θ + 1, z) = ((f (θ, z)).1 + 1, (f (θ, z)).2)) →
      IsPiecewiseAffineMapOn (stripSlab3 0 1) (liftStrip2D (compStrip2D f g)) := by
    intro f g hPA_g hg_z hPA_f hf_per
    obtain ⟨M, hM_pos, hMaps_g⟩ := hMapsToSlab zero_lt_one hPA_g.1 (fun p hp =>
      ⟨hg_z (p 0) (p 1) hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩)
    have hPA_f_M : IsPiecewiseAffineMapOn (stripSlab3 (-M) M) (liftStrip2D f) :=
      hSlabUpg 0 (liftStrip2D f) (by simpa only [zero_add] using hPA_f)
        (hLiftPer hf_per) (-M) M (by linarith)
    have hPA_comp : IsPiecewiseAffineMapOn (stripSlab3 0 1)
        (fun p => liftStrip2D f (liftStrip2D g p)) :=
      hPAOpen.2.1 (stripSlab3 0 1) (stripSlab3 (-M) M) (liftStrip2D g) (liftStrip2D f)
        (hComp_slab 0 1) (hComp_slab (-M) M) hMaps_g hPA_g hPA_f_M
    have hEq : liftStrip2D (compStrip2D f g) = fun p => liftStrip2D f (liftStrip2D g p) :=
      funext (hLiftComp f g)
    rwa [← hEq] at hPA_comp

  have hCompPL : ∀ ψ ψ_inv φ φ_inv : ℝ × ℝ → ℝ × ℝ,
      IsZEquivStripPL2D ψ ψ_inv →
      IsZEquivStripPL2D φ φ_inv →
      IsZEquivStripPL2D (compStrip2D ψ φ) (compStrip2D φ_inv ψ_inv) := by
    intro ψ ψ_inv φ φ_inv hψ hφ
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro θ z hz
      unfold compStrip2D
      simpa only [Prod.mk.eta] using hψ.1 (φ (θ, z)).1 (φ (θ, z)).2 (hφ.1 θ z hz)
    · intro θ z hz
      unfold compStrip2D
      simpa only [Prod.mk.eta] using hφ.2.1 (ψ_inv (θ, z)).1 (ψ_inv (θ, z)).2 (hψ.2.1 θ z hz)
    · intro θ z hz
      unfold compStrip2D
      have h1 : ψ_inv (ψ (φ (θ, z))) = φ (θ, z) := by
        simpa only [Prod.mk.eta] using hψ.2.2.1 (φ (θ, z)).1 (φ (θ, z)).2 (hφ.1 θ z hz)
      rw [h1]
      exact hφ.2.2.1 θ z hz
    · intro θ z hz
      unfold compStrip2D
      have h1 : φ (φ_inv (ψ_inv (θ, z))) = ψ_inv (θ, z) := by
        simpa only [Prod.mk.eta] using hφ.2.2.2.1 (ψ_inv (θ, z)).1 (ψ_inv (θ, z)).2 (hψ.2.1 θ z hz)
      rw [h1]
      exact hψ.2.2.2.1 θ z hz
    · intro θ z
      unfold compStrip2D
      rw [hφ.2.2.2.2.1 θ z, hψ.2.2.2.2.1 (φ (θ, z)).1 (φ (θ, z)).2, Prod.mk.eta]
    · intro θ z
      unfold compStrip2D
      rw [hψ.2.2.2.2.2.1 θ z, hφ.2.2.2.2.2.1 (ψ_inv (θ, z)).1 (ψ_inv (θ, z)).2, Prod.mk.eta]
    · intro θ
      unfold compStrip2D
      refine ⟨?_, ?_⟩
      · rw [(hφ.2.2.2.2.2.2.1 θ).1, (hψ.2.2.2.2.2.2.1 θ).1]
      · rw [(hφ.2.2.2.2.2.2.1 θ).2, (hψ.2.2.2.2.2.2.1 θ).2]
    · exact hLiftCompPA01 hφ.2.2.2.2.2.2.2.1 hφ.1 hψ.2.2.2.2.2.2.2.1 hψ.2.2.2.2.1
    · exact hLiftCompPA01 hψ.2.2.2.2.2.2.2.2 hψ.2.1 hφ.2.2.2.2.2.2.2.2 hφ.2.2.2.2.2.1

  let S₀₁ : R3 →ᵃ[ℝ] R3 := mkAff0 (-1) 1
  have hMaps_S01 : Set.MapsTo S₀₁ (stripSlab3 0 1) (stripSlab3 0 1) := by
    intro p hp
    have h0 : (S₀₁ p) 0 = -1 * p 0 + 1 := rfl
    have h1 : (S₀₁ p) 1 = p 1 := rfl
    have h2 : (S₀₁ p) 2 = p 2 := rfl
    exact ⟨by rw [h0]; linarith [hp.2.1], by rw [h0]; linarith [hp.1],
      by rw [h1]; exact hp.2.2.1, by rw [h2]; exact hp.2.2.2.1, by rw [h2]; exact hp.2.2.2.2⟩
  have hPA_S01 : IsPiecewiseAffineMapOn (stripSlab3 0 1) S₀₁ :=
    hSingleAffPA S₀₁ (hPart_slab zero_lt_one)

  have hLiftReflPA01 : ∀ {g : ℝ × ℝ → ℝ × ℝ},
      IsPiecewiseAffineMapOn (stripSlab3 0 1) (liftStrip2D g) →
      (∀ θ z : ℝ, g (θ + 1, z) = ((g (θ, z)).1 + 1, (g (θ, z)).2)) →
      IsPiecewiseAffineMapOn (stripSlab3 0 1) (liftStrip2D (reflectStrip2D g)) := by
    intro g hPA_g hg_per
    have hStep1 : IsPiecewiseAffineMapOn (stripSlab3 0 1) (fun p => liftStrip2D g (S₀₁ p)) :=
      hPAOpen.2.1 (stripSlab3 0 1) (stripSlab3 0 1) S₀₁ (liftStrip2D g)
        (hComp_slab 0 1) (hComp_slab 0 1) hMaps_S01 hPA_S01 hPA_g
    have hStep2 : IsPiecewiseAffineMapOn (stripSlab3 0 1) (fun p => S₀₁ (liftStrip2D g (S₀₁ p))) :=
      hCompAffLeft S₀₁ hStep1
    have hEq : (fun p => S₀₁ (liftStrip2D g (S₀₁ p))) = liftStrip2D (reflectStrip2D g) := by
      funext p
      have hp0 : (S₀₁ p) 0 = -(p 0) + 1 := by change -1 * p 0 + 1 = -(p 0) + 1; ring
      have hp1 : (S₀₁ p) 1 = p 1 := rfl
      have hp2 : (S₀₁ p) 2 = p 2 := rfl
      have hg_eval : g ((S₀₁ p) 0, (S₀₁ p) 1) =
          ((g (-(p 0), p 1)).1 + 1, (g (-(p 0), p 1)).2) := by
        rw [hp0, hp1]
        exact hg_per (-(p 0)) (p 1)
      unfold liftStrip2D reflectStrip2D
      dsimp only
      rw [hg_eval]
      apply hR3_ext
      · change -1 * ((g (-(p 0), p 1)).1 + 1) + 1 = -(g (-(p 0), p 1)).1; ring
      · rfl
      · exact hp2
    rwa [hEq] at hStep2

  have hReflPer : ∀ {g : ℝ × ℝ → ℝ × ℝ},
      (∀ θ z : ℝ, g (θ + 1, z) = ((g (θ, z)).1 + 1, (g (θ, z)).2)) →
      ∀ θ z : ℝ, reflectStrip2D g (θ + 1, z) =
        ((reflectStrip2D g (θ, z)).1 + 1, (reflectStrip2D g (θ, z)).2) := by
    intro g hg_per θ z
    have h1 := hg_per (-θ - 1) z
    rw [show (-θ - 1) + 1 = -θ by ring] at h1
    unfold reflectStrip2D
    dsimp only
    rw [show -(θ + 1) = -θ - 1 by ring]
    have hfst : (g (-θ, z)).1 = (g (-θ - 1, z)).1 + 1 := by rw [h1]
    have hsnd : (g (-θ, z)).2 = (g (-θ - 1, z)).2 := by rw [h1]
    refine Prod.ext ?_ hsnd.symm
    dsimp only
    linarith

  have hReflPL : ∀ φ φ_inv : ℝ × ℝ → ℝ × ℝ,
      IsZEquivStripPL2D φ φ_inv →
      IsZEquivStripPL2D (reflectStrip2D φ) (reflectStrip2D φ_inv) := by
    intro φ φ_inv hφ
    refine ⟨?_, ?_, ?_, ?_, hReflPer hφ.2.2.2.2.1, hReflPer hφ.2.2.2.2.2.1, ?_,
      hLiftReflPA01 hφ.2.2.2.2.2.2.2.1 hφ.2.2.2.2.1,
      hLiftReflPA01 hφ.2.2.2.2.2.2.2.2 hφ.2.2.2.2.2.1⟩
    · intro θ z hz
      unfold reflectStrip2D
      dsimp only
      exact hφ.1 (-θ) z hz
    · intro θ z hz
      unfold reflectStrip2D
      dsimp only
      exact hφ.2.1 (-θ) z hz
    · intro θ z hz
      unfold reflectStrip2D
      dsimp only
      rw [neg_neg, Prod.mk.eta, hφ.2.2.1 (-θ) z hz]
      dsimp only
      rw [neg_neg]
    · intro θ z hz
      unfold reflectStrip2D
      dsimp only
      rw [neg_neg, Prod.mk.eta, hφ.2.2.2.1 (-θ) z hz]
      dsimp only
      rw [neg_neg]
    · intro θ
      unfold reflectStrip2D
      dsimp only
      refine ⟨?_, ?_⟩
      · rw [(hφ.2.2.2.2.2.2.1 (-θ)).1]; dsimp only; rw [neg_neg]
      · rw [(hφ.2.2.2.2.2.2.1 (-θ)).2]; dsimp only; rw [neg_neg]

  have hInvConc : ∀ ψ ψ_inv : ℝ × ℝ → ℝ × ℝ,
      IsZEquivStripPL2D ψ ψ_inv →
      IsZEquivStripConcordant ψ ψ_inv →
      IsZEquivStripConcordant ψ_inv ψ := by
    rintro ψ ψ_inv hPL ⟨H, H_inv, hPA, hDom, hPer, hLids, hEnds⟩
    refine ⟨H_inv, H, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      exact ⟨(hPA a b hab).2, (hPA a b hab).1⟩
    · intro p hp1 hp2
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hDom p hp1 hp2
      exact ⟨h3, h4, h1, h2, h6, h5⟩
    · intro p
      exact ⟨(hPer p).2, (hPer p).1⟩
    · intro θ s hs
      refine ⟨?_, ?_⟩
      · let p := BraidClosure.mkR3 θ (-(3 / 16)) s
        have hp1 : |p 1| ≤ 3 / 16 := by change |(-(3 / 16 : ℝ))| ≤ 3 / 16; norm_num
        have hleft := (hDom p hp1 hs).2.2.2.2.1
        calc H_inv p = H_inv (H p) := by rw [(hLids θ s hs).1]
          _ = p := hleft
      · let p := BraidClosure.mkR3 θ (3 / 16) s
        have hp1 : |p 1| ≤ 3 / 16 := by change |(3 / 16 : ℝ)| ≤ 3 / 16; norm_num
        have hleft := (hDom p hp1 hs).2.2.2.2.1
        calc H_inv p = H_inv (H p) := by rw [(hLids θ s hs).2]
          _ = p := hleft
    · intro θ z hz
      refine ⟨?_, ?_⟩
      · let q := ψ_inv (θ, z)
        have hqz : |q.2| ≤ 3 / 16 := hPL.2.1 θ z hz
        have hψq : ψ (q.1, q.2) = (θ, z) := by
          simpa only [Prod.mk.eta] using hPL.2.2.2.1 θ z hz
        let u := BraidClosure.mkR3 q.1 q.2 0
        have hu_left : H_inv (H u) = u := (hDom u hqz ⟨le_rfl, zero_le_one⟩).2.2.2.2.1
        have hHu : H u = BraidClosure.mkR3 θ z 0 := by
          rw [(hEnds q.1 q.2 hqz).1]
          unfold liftStrip2D
          dsimp only [u]
          rw [hMk0, hMk1, hMk2, hψq]
        have hu_lift : u = liftStrip2D ψ_inv (BraidClosure.mkR3 θ z 0) := by
          unfold liftStrip2D
          rw [hMk0, hMk1, hMk2]
        calc H_inv (BraidClosure.mkR3 θ z 0)
            = H_inv (H u) := by rw [← hHu]
          _ = u := hu_left
          _ = liftStrip2D ψ_inv (BraidClosure.mkR3 θ z 0) := hu_lift
      · let p₁ := BraidClosure.mkR3 θ z 1
        have hleft : H_inv (H p₁) = p₁ := (hDom p₁ hz ⟨zero_le_one, le_rfl⟩).2.2.2.2.1
        calc H_inv p₁ = H_inv (H p₁) := by rw [(hEnds θ z hz).2]
          _ = p₁ := hleft

  have hCompConc : ∀ α α_inv β β_inv : ℝ × ℝ → ℝ × ℝ,
      IsZEquivStripConcordant α α_inv →
      IsZEquivStripConcordant β β_inv →
      IsZEquivStripConcordant (compStrip2D α β) (compStrip2D β_inv α_inv) := by
    rintro α α_inv β β_inv
      ⟨H_α, H_α_inv, hPA_α, hDom_α, hPer_α, hLids_α, hEnds_α⟩
      ⟨H_β, H_β_inv, hPA_β, hDom_β, hPer_β, hLids_β, hEnds_β⟩
    refine ⟨fun p => H_α (H_β p), fun p => H_β_inv (H_α_inv p), ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      obtain ⟨M₁, hM₁_pos, hMaps₁⟩ := hMapsToSlab hab (hPA_β a b hab).1.1 (fun p hp => by
        obtain ⟨h1, h2, _, _, _, _⟩ := hDom_β p hp.2.2.1 ⟨hp.2.2.2.1, hp.2.2.2.2⟩
        exact ⟨h1, by rw [h2]; exact ⟨hp.2.2.2.1, hp.2.2.2.2⟩⟩)
      obtain ⟨M₂, hM₂_pos, hMaps₂⟩ := hMapsToSlab hab (hPA_α a b hab).2.1 (fun p hp => by
        obtain ⟨_, _, h3, h4, _, _⟩ := hDom_α p hp.2.2.1 ⟨hp.2.2.2.1, hp.2.2.2.2⟩
        exact ⟨h3, by rw [h4]; exact ⟨hp.2.2.2.1, hp.2.2.2.2⟩⟩)
      exact ⟨
        hPAOpen.2.1 (stripSlab3 a b) (stripSlab3 (-M₁) M₁) H_β H_α
          (hComp_slab a b) (hComp_slab (-M₁) M₁) hMaps₁
          (hPA_β a b hab).1 (hPA_α (-M₁) M₁ (by linarith)).1,
        hPAOpen.2.1 (stripSlab3 a b) (stripSlab3 (-M₂) M₂) H_α_inv H_β_inv
          (hComp_slab a b) (hComp_slab (-M₂) M₂) hMaps₂
          (hPA_α a b hab).2 (hPA_β (-M₂) M₂ (by linarith)).2⟩
    · intro p hp1 hp2
      obtain ⟨hβ1, hβ2, _, _, hβ_left, _⟩ := hDom_β p hp1 hp2
      obtain ⟨hα_sub1, hα_sub2, _, _, hα_sub_left, _⟩ :=
        hDom_α (H_β p) hβ1 (by rwa [hβ2])
      obtain ⟨_, _, hαinv1, hαinv2, _, hα_right⟩ := hDom_α p hp1 hp2
      obtain ⟨_, _, hβinv_sub1, hβinv_sub2, _, hβ_sub_right⟩ :=
        hDom_β (H_α_inv p) hαinv1 (by rwa [hαinv2])
      refine ⟨hα_sub1, hα_sub2.trans hβ2, hβinv_sub1, hβinv_sub2.trans hαinv2, ?_, ?_⟩
      · dsimp only
        rw [hα_sub_left, hβ_left]
      · dsimp only
        rw [hβ_sub_right, hα_right]
    · intro p
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [(hPer_β p).1, (hPer_α (H_β p)).1]
      · dsimp only
        rw [(hPer_α p).2, (hPer_β (H_α_inv p)).2]
    · intro θ s hs
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [(hLids_β θ s hs).1, (hLids_α θ s hs).1]
      · dsimp only
        rw [(hLids_β θ s hs).2, (hLids_α θ s hs).2]
    · intro θ z hz
      refine ⟨?_, ?_⟩
      · dsimp only
        let p₀ := BraidClosure.mkR3 θ z 0
        have hβ0 : H_β p₀ = liftStrip2D β p₀ := (hEnds_β θ z hz).1
        have hβz : |(β (θ, z)).2| ≤ 3 / 16 := by
          have h := (hDom_β p₀ hz ⟨le_rfl, zero_le_one⟩).1
          rw [hβ0] at h
          simpa only [liftStrip2D, hMk0, hMk1, p₀] using h
        have hLift_eq : liftStrip2D β p₀ = BraidClosure.mkR3 (β (θ, z)).1 (β (θ, z)).2 0 := rfl
        change H_α (H_β p₀) = liftStrip2D (compStrip2D α β) p₀
        rw [hβ0, hLift_eq, (hEnds_α (β (θ, z)).1 (β (θ, z)).2 hβz).1, ← hLift_eq,
          ← hLiftComp α β p₀]
      · dsimp only
        rw [(hEnds_β θ z hz).2, (hEnds_α θ z hz).2]

  let R₀ : R3 →ᵃ[ℝ] R3 := mkAff0 (-1) 0
  have hR₀_inv : ∀ p : R3, R₀ (R₀ p) = p := by
    intro p
    apply hR3_ext
    · change -1 * (-1 * p 0 + 0) + 0 = p 0; ring
    · rfl
    · rfl

  have hReflConc : ∀ φ φ_inv : ℝ × ℝ → ℝ × ℝ,
      IsZEquivStripConcordant (reflectStrip2D φ) (reflectStrip2D φ_inv) →
      IsZEquivStripConcordant φ φ_inv := by
    rintro φ φ_inv ⟨H', H'_inv, hPA', hDom', hPer', hLids', hEnds'⟩
    have hConjPA : ∀ {G' : R3 → R3},
        (∀ a b : ℝ, a < b → IsPiecewiseAffineMapOn (stripSlab3 a b) G') →
        ∀ a b : ℝ, a < b → IsPiecewiseAffineMapOn (stripSlab3 a b) (fun p => R₀ (G' (R₀ p))) := by
      intro G' hPA_G a b hab
      have hMaps_R0 : Set.MapsTo R₀ (stripSlab3 a b) (stripSlab3 (-b) (-a)) := by
        intro p hp
        have h0 : (R₀ p) 0 = -1 * p 0 + 0 := rfl
        exact ⟨by rw [h0]; linarith [hp.2.1], by rw [h0]; linarith [hp.1],
          hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
      have hPA_R0 : IsPiecewiseAffineMapOn (stripSlab3 a b) R₀ :=
        hSingleAffPA R₀ (hPart_slab hab)
      have hStep1 : IsPiecewiseAffineMapOn (stripSlab3 a b) (fun p => G' (R₀ p)) :=
        hPAOpen.2.1 (stripSlab3 a b) (stripSlab3 (-b) (-a)) R₀ G'
          (hComp_slab a b) (hComp_slab (-b) (-a)) hMaps_R0 hPA_R0
          (hPA_G (-b) (-a) (by linarith))
      exact hCompAffLeft R₀ hStep1
    have hConjPer : ∀ {G' : R3 → R3},
        (∀ q : R3, G' (q + e₀) = G' q + e₀) →
        ∀ p : R3, R₀ (G' (R₀ (p + e₀))) = R₀ (G' (R₀ p)) + e₀ := by
      intro G' hPer_G p
      have hR0_shift : R₀ (p + e₀) + e₀ = R₀ p := by
        apply hR3_ext
        · change (-1 * (p 0 + 1) + 0) + 1 = -1 * p 0 + 0; ring
        · change (p 1 + 0) + 0 = p 1; ring
        · change (p 2 + 0) + 0 = p 2; ring
      have hG_eq : G' (R₀ p) = G' (R₀ (p + e₀)) + e₀ := by
        rw [← hR0_shift]
        exact hPer_G (R₀ (p + e₀))
      apply hR3_ext
      · have h0 := congrArg (fun x : R3 => x 0) hG_eq
        change (G' (R₀ p)) 0 = (G' (R₀ (p + e₀))) 0 + 1 at h0
        change -1 * (G' (R₀ (p + e₀))) 0 + 0 = (-1 * (G' (R₀ p)) 0 + 0) + 1
        linarith
      · have h1 := congrArg (fun x : R3 => x 1) hG_eq
        change (G' (R₀ p)) 1 = (G' (R₀ (p + e₀))) 1 + 0 at h1
        change (G' (R₀ (p + e₀))) 1 = (G' (R₀ p)) 1 + 0
        linarith
      · have h2 := congrArg (fun x : R3 => x 2) hG_eq
        change (G' (R₀ p)) 2 = (G' (R₀ (p + e₀))) 2 + 0 at h2
        change (G' (R₀ (p + e₀))) 2 = (G' (R₀ p)) 2 + 0
        linarith
    refine ⟨fun p => R₀ (H' (R₀ p)), fun p => R₀ (H'_inv (R₀ p)), ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      exact ⟨hConjPA (fun c d hcd => (hPA' c d hcd).1) a b hab,
        hConjPA (fun c d hcd => (hPA' c d hcd).2) a b hab⟩
    · intro p hp1 hp2
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hDom' (R₀ p) hp1 hp2
      refine ⟨h1, h2, h3, h4, ?_, ?_⟩
      · dsimp only
        rw [hR₀_inv (H' (R₀ p)), h5, hR₀_inv p]
      · dsimp only
        rw [hR₀_inv (H'_inv (R₀ p)), h6, hR₀_inv p]
    · intro p
      exact ⟨hConjPer (fun q => (hPer' q).1) p, hConjPer (fun q => (hPer' q).2) p⟩
    · intro θ s hs
      refine ⟨?_, ?_⟩
      · dsimp only
        have hmk : R₀ (BraidClosure.mkR3 θ (-(3 / 16)) s) =
            BraidClosure.mkR3 (-θ) (-(3 / 16)) s := by
          apply hR3_ext
          · change -1 * θ + 0 = -θ; ring
          · rfl
          · rfl
        calc R₀ (H' (R₀ (BraidClosure.mkR3 θ (-(3 / 16)) s)))
            = R₀ (R₀ (BraidClosure.mkR3 θ (-(3 / 16)) s)) := by
                rw [hmk, (hLids' (-θ) s hs).1, ← hmk]
          _ = BraidClosure.mkR3 θ (-(3 / 16)) s := hR₀_inv _
      · dsimp only
        have hmk : R₀ (BraidClosure.mkR3 θ (3 / 16) s) =
            BraidClosure.mkR3 (-θ) (3 / 16) s := by
          apply hR3_ext
          · change -1 * θ + 0 = -θ; ring
          · rfl
          · rfl
        calc R₀ (H' (R₀ (BraidClosure.mkR3 θ (3 / 16) s)))
            = R₀ (R₀ (BraidClosure.mkR3 θ (3 / 16) s)) := by
                rw [hmk, (hLids' (-θ) s hs).2, ← hmk]
          _ = BraidClosure.mkR3 θ (3 / 16) s := hR₀_inv _
    · intro θ z hz
      refine ⟨?_, ?_⟩
      · dsimp only
        have hmk0 : R₀ (BraidClosure.mkR3 θ z 0) = BraidClosure.mkR3 (-θ) z 0 := by
          apply hR3_ext
          · change -1 * θ + 0 = -θ; ring
          · rfl
          · rfl
        rw [hmk0, (hEnds' (-θ) z hz).1]
        unfold liftStrip2D reflectStrip2D
        dsimp only
        rw [hMk0, hMk1, hMk2, neg_neg]
        apply hR3_ext
        · change -1 * -(φ (θ, z)).1 + 0 = (φ (θ, z)).1; ring
        · rfl
        · rfl
      · dsimp only
        have hmk1 : R₀ (BraidClosure.mkR3 θ z 1) = BraidClosure.mkR3 (-θ) z 1 := by
          apply hR3_ext
          · change -1 * θ + 0 = -θ; ring
          · rfl
          · rfl
        calc R₀ (H' (R₀ (BraidClosure.mkR3 θ z 1)))
            = R₀ (R₀ (BraidClosure.mkR3 θ z 1)) := by
                rw [hmk1, (hEnds' (-θ) z hz).2, ← hmk1]
          _ = BraidClosure.mkR3 θ z 1 := hR₀_inv _

  exact ⟨hSlabUpg, hCompPL, hReflPL, hInvConc, hCompConc, hReflConc⟩


theorem parabola_prism_chart_and_interior_image : PAOpenAndSubPartitionProp →
    WindingEngineSpec →
    MeistersParabolaProp →
    ∀ (Q_loc : List (ℝ × ℝ)) (tris_loc : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      IsSimplePoly2D Q_loc →
      PolyTriangulationData Q_loc 1 tris_loc →
      let M : ℕ := Q_loc.length
      let C_M : Set (ℝ × ℝ) := convexHull ℝ {p | p ∈ parabolaPoly M}
      let P_M : Set R3 := {p : R3 | (p 0, p 1) ∈ C_M ∧ p 2 ∈ Set.Icc (0 : ℝ) 1}
      let K_M : Set R3 := {p : R3 | (p 0, p 1) ∈ C_M ∧ p 2 ∈ Set.Icc (-1 : ℝ) 2}
      let D_loc : Set (ℝ × ℝ) := ⋃ t ∈ tris_loc, triHull2D t
      let X_loc : Set R3 := {p : R3 | (p 0, p 1) ∈ D_loc ∧ p 2 ∈ Set.Icc (0 : ℝ) 1}
      ∃ (Φ_loc Φ_loc_inv : ℝ × ℝ → ℝ × ℝ) (cells_KM : List PolyCell3),
        IsCompact P_M ∧
        IsCompact X_loc ∧
        IsCompact K_M ∧
        IsPolyCellPartition K_M cells_KM ∧
        IsPiecewiseAffineMapOn K_M (liftStrip2D Φ_loc) ∧
        Set.InjOn (liftStrip2D Φ_loc) K_M ∧
        IsPLHomeoOn P_M X_loc (liftStrip2D Φ_loc) (liftStrip2D Φ_loc_inv) ∧
        Set.BijOn Φ_loc C_M D_loc ∧
        (∀ u ∈ C_M, Φ_loc_inv (Φ_loc u) = u) ∧
        (∀ q ∈ D_loc, Φ_loc (Φ_loc_inv q) = q) ∧
        Φ_loc '' polyEdgeSet2D (parabolaPoly M) = polyEdgeSet2D Q_loc ∧
        polyEdgeSet2D (parabolaPoly M) ⊆ C_M ∧
        (liftStrip2D Φ_loc) '' interior K_M =
          {p : R3 | (p 0, p 1) ∈ D_loc \ polyEdgeSet2D Q_loc ∧ p 2 ∈ Set.Ioo (-1 : ℝ) 2} :=
by
  classical
  intro hPAOpen hWind hMeisters Q_loc tris_loc hSimp hTri_loc
  let M : ℕ := Q_loc.length
  let C_M : Set (ℝ × ℝ) := convexHull ℝ {p | p ∈ parabolaPoly M}
  let P_M : Set R3 := {p : R3 | (p 0, p 1) ∈ C_M ∧ p 2 ∈ Set.Icc (0 : ℝ) 1}
  let K_M : Set R3 := {p : R3 | (p 0, p 1) ∈ C_M ∧ p 2 ∈ Set.Icc (-1 : ℝ) 2}
  let D_loc : Set (ℝ × ℝ) := ⋃ t ∈ tris_loc, triHull2D t
  let X_loc : Set R3 := {p : R3 | (p 0, p 1) ∈ D_loc ∧ p 2 ∈ Set.Icc (0 : ℝ) 1}
  have hM3 : 3 ≤ M := hSimp.1

  
  
  
  have hR3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl

  have hInnerMk : ∀ (a b c : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 a b c) x = a * x 0 + b * x 1 + c * x 2 := by
    intro a b c x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change x 0 * a + x 1 * b + x 2 * c = a * x 0 + b * x 1 + c * x 2
    ring

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  let eR3 : R3 ≃ₜ (ℝ × ℝ) × ℝ := {
    toFun := fun p => ((p 0, p 1), p 2)
    invFun := fun q => BraidClosure.mkR3 q.1.1 q.1.2 q.2
    left_inv := fun p => hR3_ext rfl rfl rfl
    right_inv := fun q => by ext <;> rfl
    continuous_toFun := ((hCont_coord 0).prodMk (hCont_coord 1)).prodMk (hCont_coord 2)
    continuous_invFun := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [BraidClosure.mkR3]
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd.comp continuous_fst
      · exact continuous_snd
  }

  have hPrismEq : ∀ (A : Set (ℝ × ℝ)) (B : Set ℝ),
      {p : R3 | (p 0, p 1) ∈ A ∧ p 2 ∈ B} = eR3.symm '' (A ×ˢ B) := by
    intro A B
    ext p
    constructor
    · intro hp
      exact ⟨eR3 p, hp, eR3.symm_apply_apply p⟩
    · rintro ⟨q, hq, rfl⟩
      exact hq

  have hPrismComp : ∀ {A : Set (ℝ × ℝ)} {z₁ z₂ : ℝ},
      IsCompact A → IsCompact {p : R3 | (p 0, p 1) ∈ A ∧ p 2 ∈ Set.Icc z₁ z₂} := by
    intro A z₁ z₂ hA
    rw [hPrismEq A (Set.Icc z₁ z₂)]
    exact (hA.prod isCompact_Icc).image eR3.symm.continuous

  have hPrismInt : ∀ (A : Set (ℝ × ℝ)) (z₁ z₂ : ℝ),
      interior {p : R3 | (p 0, p 1) ∈ A ∧ p 2 ∈ Set.Icc z₁ z₂} =
        {p : R3 | (p 0, p 1) ∈ interior A ∧ p 2 ∈ Set.Ioo z₁ z₂} := by
    intro A z₁ z₂
    rw [hPrismEq A (Set.Icc z₁ z₂), ← eR3.symm.image_interior,
      interior_prod_eq, interior_Icc, ← hPrismEq (interior A) (Set.Ioo z₁ z₂)]

  have hConv3 : ∀ {S : Set (ℝ × ℝ)}, Convex ℝ S →
      ∀ {p₀ p₁ p₂ : ℝ × ℝ}, p₀ ∈ S → p₁ ∈ S → p₂ ∈ S →
      ∀ {w₀ w₁ w₂ : ℝ}, 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
        w₀ • p₀ + w₁ • p₁ + w₂ • p₂ ∈ S := by
    intro S hConv p₀ p₁ p₂ hp₀ hp₁ hp₂ w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
    by_cases h12 : w₁ + w₂ = 0
    · have hw₁0 : w₁ = 0 := by linarith
      have hw₂0 : w₂ = 0 := by linarith
      have hw₀1 : w₀ = 1 := by linarith
      rw [hw₀1, hw₁0, hw₂0, one_smul, zero_smul, zero_smul, add_zero, add_zero]
      exact hp₀
    · have hs_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
      let s := w₁ + w₂
      have hq : (w₁ / s) • p₁ + (w₂ / s) • p₂ ∈ S :=
        hConv hp₁ hp₂ (div_nonneg hw₁ (le_of_lt hs_pos)) (div_nonneg hw₂ (le_of_lt hs_pos))
          (by rw [← add_div, div_self h12])
      have hcomb : w₀ • p₀ + s • ((w₁ / s) • p₁ + (w₂ / s) • p₂) ∈ S :=
        hConv hp₀ hq hw₀ (le_of_lt hs_pos) (by dsimp [s]; linarith)
      have heq : w₀ • p₀ + s • ((w₁ / s) • p₁ + (w₂ / s) • p₂) =
          w₀ • p₀ + w₁ • p₁ + w₂ • p₂ := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12,
          mul_div_cancel₀ _ h12, add_assoc]
      rwa [heq] at hcomb

  have hIntHalf2D : ∀ (a b d : ℝ), 0 < a ^ 2 + b ^ 2 →
      interior {v : ℝ × ℝ | a * v.1 + b * v.2 + d ≤ 0} =
        {v : ℝ × ℝ | a * v.1 + b * v.2 + d < 0} := by
    intro a b d hpos
    refine Set.Subset.antisymm ?_ ?_
    · intro v hv
      have hv_mem : v ∈ {w : ℝ × ℝ | a * w.1 + b * w.2 + d ≤ 0} := interior_subset hv
      have hv_le : a * v.1 + b * v.2 + d ≤ 0 := hv_mem
      by_contra hnot
      have hv_ge : 0 ≤ a * v.1 + b * v.2 + d := not_lt.mp hnot
      let γ : ℝ → ℝ × ℝ := fun t => (v.1 + t * a, v.2 + t * b)
      have hCont_γ : Continuous γ :=
        (continuous_const.add (continuous_id.mul continuous_const)).prodMk
          (continuous_const.add (continuous_id.mul continuous_const))
      have hγ0 : γ 0 = v := by ext <;> simp [γ]
      have hNhds : γ ⁻¹' interior {w : ℝ × ℝ | a * w.1 + b * w.2 + d ≤ 0} ∈ nhds (0 : ℝ) :=
        hCont_γ.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (by rwa [hγ0]))
      obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
      have hIn : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
        linarith
      have hMem : γ (ε / 2) ∈ {w : ℝ × ℝ | a * w.1 + b * w.2 + d ≤ 0} :=
        interior_subset (hBall hIn)
      have hLe : a * (γ (ε / 2)).1 + b * (γ (ε / 2)).2 + d ≤ 0 := hMem
      have hExp : a * (γ (ε / 2)).1 + b * (γ (ε / 2)).2 + d =
          (a * v.1 + b * v.2 + d) + (ε / 2) * (a ^ 2 + b ^ 2) := by
        dsimp [γ]
        ring
      rw [hExp] at hLe
      nlinarith
    · refine interior_maximal
        (fun w (hw : a * w.1 + b * w.2 + d < 0) =>
          show a * w.1 + b * w.2 + d ≤ 0 from le_of_lt hw) ?_
      exact isOpen_lt
        (((continuous_const.mul continuous_fst).add
          (continuous_const.mul continuous_snd)).add continuous_const)
        continuous_const

  
  
  
  let cPt : ℕ → ℝ × ℝ := fun m => ((m : ℝ), (m : ℝ) ^ 2)
  have hlen_P : (parabolaPoly M).length = M := List.length_ofFn
  have hc_mem_CM : ∀ m < M, cPt m ∈ C_M := fun m hm =>
    subset_convexHull ℝ {p | p ∈ parabolaPoly M} (List.mem_ofFn.mpr ⟨⟨m, hm⟩, rfl⟩)
  have hConv_CM : Convex ℝ C_M := convex_convexHull ℝ {p | p ∈ parabolaPoly M}

  have hComp_CM : IsCompact C_M :=
    Set.Finite.isCompact_convexHull ℝ (parabolaPoly M).finite_toSet

  have hGet_parab : ∀ (m : ℕ) (hm : m < (parabolaPoly M).length),
      (parabolaPoly M)[m]'hm = cPt m := fun m hm => List.getElem_ofFn hm

  have hEdge_parab : ∀ v : ℝ × ℝ,
      v ∈ polyEdgeSet2D (parabolaPoly M) ↔
        ∃ i : Fin M, v ∈ segment ℝ (cPt i.val) (cPt ((i.val + 1) % M)) := by
    intro v
    unfold polyEdgeSet2D
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hv⟩
      let m : ℕ := i.val
      have hmP : m < (parabolaPoly M).length := i.isLt
      have hiM : m < M := by omega
      have hseg_eq :
          segment ℝ ((parabolaPoly M)[m]'hmP)
            ((parabolaPoly M)[(m + 1) % (parabolaPoly M).length]'
              (Nat.mod_lt _ (Nat.zero_lt_of_lt hmP))) =
          segment ℝ (cPt m) (cPt ((m + 1) % M)) := by
        rw [hGet_parab m hmP,
          hGet_parab ((m + 1) % (parabolaPoly M).length)
            (Nat.mod_lt _ (Nat.zero_lt_of_lt hmP)),
          congrArg (fun L => cPt ((m + 1) % L)) hlen_P]
      have hv' : v ∈ segment ℝ (cPt m) (cPt ((m + 1) % M)) := hseg_eq ▸ hv
      exact ⟨⟨m, hiM⟩, hv'⟩
    · rintro ⟨i, hv⟩
      let m : ℕ := i.val
      have hiP : m < (parabolaPoly M).length := by dsimp [m]; omega
      refine ⟨⟨m, hiP⟩, ?_⟩
      dsimp only
      rw [hGet_parab m hiP,
        hGet_parab ((m + 1) % (parabolaPoly M).length)
          (Nat.mod_lt _ (Nat.zero_lt_of_lt hiP)),
        congrArg (fun L => cPt ((m + 1) % L)) hlen_P]
      exact hv

  have hSubEdge_CM : polyEdgeSet2D (parabolaPoly M) ⊆ C_M := by
    intro v hv
    rcases (hEdge_parab v).mp hv with ⟨i, hseg⟩
    exact hConv_CM.segment_subset (hc_mem_CM i.val i.isLt)
      (hc_mem_CM ((i.val + 1) % M) (Nat.mod_lt _ (by omega))) hseg

  let nextIdx : Fin M → ℕ := fun i => (i.val + 1) % M
  let phi : Fin M → ℝ × ℝ → ℝ := fun i v =>
    let ci := cPt i.val
    let cj := cPt (nextIdx i)
    (cj.2 - ci.2) * (v.1 - ci.1) - (cj.1 - ci.1) * (v.2 - ci.2)

  have hPhi_aff : ∀ (i : Fin M) (u w : ℝ × ℝ) (t₀ t₁ : ℝ), t₀ + t₁ = 1 →
      phi i (t₀ • u + t₁ • w) = t₀ * phi i u + t₁ * phi i w := by
    intro i u w t₀ t₁ ht
    have ht0 : t₀ = 1 - t₁ := by linarith
    subst ht0
    dsimp only [phi, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    ring

  have hPhi_lt : ∀ (i : Fin M), i.val + 1 < M → ∀ v : ℝ × ℝ,
      phi i v = (2 * (i.val : ℝ) + 1) * v.1 - v.2 - (i.val : ℝ) * ((i.val : ℝ) + 1) := by
    intro i hi v
    have hmod : nextIdx i = i.val + 1 := Nat.mod_eq_of_lt hi
    dsimp only [phi, cPt]
    rw [hmod]
    push_cast
    ring

  have hPhi_last : ∀ (i : Fin M), i.val = M - 1 → ∀ v : ℝ × ℝ,
      phi i v = (((M - 1 : ℕ) : ℝ)) * (v.2 - (((M - 1 : ℕ) : ℝ)) * v.1) := by
    intro i hi v
    have hmod : nextIdx i = 0 := by
      dsimp only [nextIdx]
      rw [hi, Nat.sub_add_cancel (by omega), Nat.mod_self]
    dsimp only [phi, cPt]
    rw [hmod, hi]
    push_cast
    ring

  have hCM_eq_half : C_M = ⋂ i : Fin M, {v : ℝ × ℝ | phi i v ≤ 0} := by
    refine Set.Subset.antisymm ?_ ?_
    · rw [Set.subset_iInter_iff]
      intro i
      refine convexHull_min ?_ ?_
      · intro p hp
        rcases List.mem_ofFn.mp hp with ⟨k, rfl⟩
        change phi i (cPt k.val) ≤ 0
        by_cases hi : i.val + 1 < M
        · rw [hPhi_lt i hi (cPt k.val)]
          dsimp only [cPt]
          have hfac : (2 * (i.val : ℝ) + 1) * (k.val : ℝ) - (k.val : ℝ) ^ 2 -
              (i.val : ℝ) * ((i.val : ℝ) + 1) =
              -((k.val : ℝ) - (i.val : ℝ)) * ((k.val : ℝ) - ((i.val : ℝ) + 1)) := by ring
          rw [hfac]
          by_cases hki : k.val ≤ i.val
          · have h1 : (k.val : ℝ) ≤ (i.val : ℝ) := Nat.cast_le.mpr hki
            nlinarith
          · have h1 : i.val + 1 ≤ k.val := by omega
            have h2 : (i.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast h1
            nlinarith
        · have hi_eq : i.val = M - 1 := by omega
          rw [hPhi_last i hi_eq (cPt k.val)]
          dsimp only [cPt]
          let L : ℝ := ((M - 1 : ℕ) : ℝ)
          have hkL : (k.val : ℝ) ≤ L := Nat.cast_le.mpr (by omega)
          have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
          have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg (M - 1)
          have hfac : L * ((k.val : ℝ) ^ 2 - L * (k.val : ℝ)) =
              L * (k.val : ℝ) * ((k.val : ℝ) - L) := by ring
          change L * ((k.val : ℝ) ^ 2 - L * (k.val : ℝ)) ≤ 0
          rw [hfac]
          exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hL0 hk0) (by linarith)
      · intro u hu w hw t₀ t₁ ht₀ ht₁ hsum
        change phi i (t₀ • u + t₁ • w) ≤ 0
        rw [hPhi_aff i u w t₀ t₁ hsum]
        have hu' : phi i u ≤ 0 := hu
        have hw' : phi i w ≤ 0 := hw
        nlinarith
    · rintro ⟨x, y⟩ hv
      have hv_all : ∀ i : Fin M, phi i (x, y) ≤ 0 :=
        fun i => (Set.mem_iInter.mp hv i : (x, y) ∈ {v : ℝ × ℝ | phi i v ≤ 0})
      let L : ℝ := ((M - 1 : ℕ) : ℝ)
      have hL_ge2 : (2 : ℝ) ≤ L := by
        have h2 : 2 ≤ M - 1 := by omega
        dsimp only [L]
        exact_mod_cast h2
      have h0_le : x ≤ y := by
        have h := hv_all ⟨0, by omega⟩
        rw [hPhi_lt ⟨0, by omega⟩ (by dsimp only; omega) (x, y)] at h
        dsimp only at h
        norm_num at h
        linarith
      have hlast_le : y ≤ L * x := by
        have h := hv_all ⟨M - 1, by omega⟩
        rw [hPhi_last ⟨M - 1, by omega⟩ rfl (x, y)] at h
        change L * (y - L * x) ≤ 0 at h
        nlinarith
      have hx_nonneg : 0 ≤ x := by nlinarith
      rcases eq_or_lt_of_le hx_nonneg with rfl | hx_pos
      · have hy0 : y = 0 := by linarith
        subst hy0
        simpa only [cPt, Nat.cast_zero, sq, mul_zero] using hc_mem_CM 0 (by omega)
      · let s : ℝ := y / x
        have hs1 : 1 ≤ s := by
          dsimp only [s]
          rw [le_div_iff₀ hx_pos]
          linarith
        have hsL : s ≤ L := by
          dsimp only [s]
          rw [div_le_iff₀ hx_pos]
          exact hlast_le
        let ns : ℕ := (Int.floor s).toNat
        have hfl_ge1 : (1 : ℤ) ≤ Int.floor s := Int.le_floor.mpr (by norm_num; exact hs1)
        have hns_int : (ns : ℤ) = Int.floor s := Int.toNat_of_nonneg (by omega)
        have hns_ge1 : 1 ≤ ns := by omega
        have hns_real : (ns : ℝ) = (Int.floor s : ℝ) := by exact_mod_cast hns_int
        let k : ℕ := min ns (M - 2)
        have hk_ge1 : 1 ≤ k := le_min hns_ge1 (by omega)
        have hk_le : k ≤ M - 2 := min_le_right _ _
        have hks : (k : ℝ) ≤ s ∧ s ≤ (k : ℝ) + 1 := by
          by_cases hle : ns ≤ M - 2
          · have hk_eq : k = ns := min_eq_left hle
            rw [hk_eq, hns_real]
            exact ⟨Int.floor_le s, le_of_lt (Int.lt_floor_add_one s)⟩
          · have hk_eq : k = M - 2 := min_eq_right (by omega)
            have hns_geM1 : M - 1 ≤ ns := by omega
            have hL_le_ns : L ≤ (ns : ℝ) := Nat.cast_le.mpr hns_geM1
            have hs_eq_L : s = L := by linarith [Int.floor_le s]
            have hL_eq : L = (k : ℝ) + 1 := by
              dsimp only [L]
              rw [hk_eq, show M - 1 = (M - 2) + 1 by omega]
              push_cast
              ring
            exact ⟨by linarith, by linarith⟩
        let ak : ℝ := (k : ℝ)
        have hak_ge1 : 1 ≤ ak := by
          dsimp only [ak]
          exact_mod_cast hk_ge1
        have hak_pos : 0 < ak := by linarith
        have hak1_pos : 0 < ak + 1 := by linarith
        have hkx_le : ak * x ≤ y := by
          have h := hks.1
          dsimp only [s] at h
          rwa [le_div_iff₀ hx_pos] at h
        have hy_le_k1x : y ≤ (ak + 1) * x := by
          have h := hks.2
          dsimp only [s] at h
          rwa [div_le_iff₀ hx_pos] at h
        have hphi_k : (2 * ak + 1) * x - y - ak * (ak + 1) ≤ 0 := by
          have h := hv_all ⟨k, by omega⟩
          rw [hPhi_lt ⟨k, by omega⟩ (by dsimp only; omega) (x, y)] at h
          exact h
        let lam1 : ℝ := ((ak + 1) * x - y) / ak
        let lam2 : ℝ := (y - ak * x) / (ak + 1)
        let lam0 : ℝ := 1 - lam1 - lam2
        have hlam1_eq : ak * lam1 = (ak + 1) * x - y :=
          mul_div_cancel₀ _ (ne_of_gt hak_pos)
        have hlam2_eq : (ak + 1) * lam2 = y - ak * x :=
          mul_div_cancel₀ _ (ne_of_gt hak1_pos)
        have hlam1_nn : 0 ≤ lam1 := div_nonneg (by linarith) (le_of_lt hak_pos)
        have hlam2_nn : 0 ≤ lam2 := div_nonneg (by linarith) (le_of_lt hak1_pos)
        have hlam0_prod : ak * (ak + 1) * lam0 =
            ak * (ak + 1) - ((2 * ak + 1) * x - y) := by
          calc ak * (ak + 1) * lam0
              = ak * (ak + 1) - (ak + 1) * (ak * lam1) - ak * ((ak + 1) * lam2) := by
                dsimp only [lam0]; ring
            _ = ak * (ak + 1) - (ak + 1) * ((ak + 1) * x - y) - ak * (y - ak * x) := by
                rw [hlam1_eq, hlam2_eq]
            _ = ak * (ak + 1) - ((2 * ak + 1) * x - y) := by ring
        have hlam0_nn : 0 ≤ lam0 := by
          have hprod_nn : 0 ≤ ak * (ak + 1) * lam0 := by linarith
          have hden_pos : 0 < ak * (ak + 1) := mul_pos hak_pos hak1_pos
          nlinarith
        have hComb_eq : lam0 • cPt 0 + lam1 • cPt k + lam2 • cPt (k + 1) = (x, y) := by
          refine Prod.ext ?_ ?_
          · dsimp only [cPt, Prod.smul_fst, Prod.fst_add, smul_eq_mul]
            push_cast
            calc lam0 * 0 + lam1 * ak + lam2 * (ak + 1)
                = ak * lam1 + (ak + 1) * lam2 := by ring
              _ = ((ak + 1) * x - y) + (y - ak * x) := by rw [hlam1_eq, hlam2_eq]
              _ = x := by ring
          · dsimp only [cPt, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
            push_cast
            calc lam0 * 0 ^ 2 + lam1 * ak ^ 2 + lam2 * (ak + 1) ^ 2
                = ak * (ak * lam1) + (ak + 1) * ((ak + 1) * lam2) := by ring
              _ = ak * ((ak + 1) * x - y) + (ak + 1) * (y - ak * x) := by
                  rw [hlam1_eq, hlam2_eq]
              _ = y := by ring
        rw [← hComb_eq]
        exact hConv3 hConv_CM (hc_mem_CM 0 (by omega)) (hc_mem_CM k (by omega))
          (hc_mem_CM (k + 1) (by omega)) hlam0_nn hlam1_nn hlam2_nn (by dsimp [lam0]; ring)

  have hInt_CM_lt : interior C_M = {v : ℝ × ℝ | ∀ i : Fin M, phi i v < 0} := by
    rw [hCM_eq_half, interior_iInter_of_finite]
    have hEach : ∀ i : Fin M,
        interior {v : ℝ × ℝ | phi i v ≤ 0} = {v : ℝ × ℝ | phi i v < 0} := by
      intro i
      let ci := cPt i.val
      let cj := cPt (nextIdx i)
      let Ai : ℝ := cj.2 - ci.2
      let Bi : ℝ := -(cj.1 - ci.1)
      let Di : ℝ := -Ai * ci.1 - Bi * ci.2
      have hLin : ∀ v : ℝ × ℝ, phi i v = Ai * v.1 + Bi * v.2 + Di := by
        intro v
        dsimp only [phi, Ai, Bi, Di]
        ring
      have hNe : nextIdx i ≠ i.val := by
        dsimp only [nextIdx]
        by_cases hlt : i.val + 1 < M
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have heq : i.val + 1 = M := by omega
          rw [heq, Nat.mod_self]; omega
      have hBi_ne : Bi ≠ 0 := by
        dsimp only [Bi, cj, ci, cPt]
        intro h0
        have h1 : (nextIdx i : ℝ) = (i.val : ℝ) := by linarith
        exact hNe (Nat.cast_injective h1)
      have hSq_pos : 0 < Ai ^ 2 + Bi ^ 2 := by
        have hB2 : 0 < Bi ^ 2 := sq_pos_of_ne_zero hBi_ne
        nlinarith [sq_nonneg Ai]
      have hSet1 : {v : ℝ × ℝ | phi i v ≤ 0} = {v : ℝ × ℝ | Ai * v.1 + Bi * v.2 + Di ≤ 0} := by
        ext v; simp only [Set.mem_ofPred_eq, hLin v]
      have hSet2 : {v : ℝ × ℝ | phi i v < 0} = {v : ℝ × ℝ | Ai * v.1 + Bi * v.2 + Di < 0} := by
        ext v; simp only [Set.mem_ofPred_eq, hLin v]
      rw [hSet1, hSet2]
      exact hIntHalf2D Ai Bi Di hSq_pos
    ext v
    simp only [Set.mem_iInter, hEach, Set.mem_ofPred_eq]

  have hEdge_iff_zero : ∀ v ∈ C_M,
      v ∈ polyEdgeSet2D (parabolaPoly M) ↔ ∃ i : Fin M, phi i v = 0 := by
    rintro ⟨x, y⟩ hvC
    have hv_all : ∀ r : Fin M, phi r (x, y) ≤ 0 := by
      rw [hCM_eq_half] at hvC
      exact fun r => (Set.mem_iInter.mp hvC r : (x, y) ∈ {v : ℝ × ℝ | phi r v ≤ 0})
    let L : ℝ := ((M - 1 : ℕ) : ℝ)
    have hL_ge2 : (2 : ℝ) ≤ L := by
      have h2 : 2 ≤ M - 1 := by omega
      dsimp only [L]
      exact_mod_cast h2
    have hx_nonneg : 0 ≤ x := by
      have h0 := hv_all ⟨0, by omega⟩
      rw [hPhi_lt ⟨0, by omega⟩ (by dsimp only; omega) (x, y)] at h0
      dsimp only at h0
      norm_num at h0
      have hlast := hv_all ⟨M - 1, by omega⟩
      rw [hPhi_last ⟨M - 1, by omega⟩ rfl (x, y)] at hlast
      change L * (y - L * x) ≤ 0 at hlast
      have hy_le : y ≤ L * x := by nlinarith
      nlinarith
    rw [hEdge_parab (x, y)]
    constructor
    · rintro ⟨i, hseg⟩
      rw [segment_eq_image] at hseg
      rcases hseg with ⟨α, hα, hEq⟩
      refine ⟨i, ?_⟩
      rw [← hEq, hPhi_aff i (cPt i.val) (cPt (nextIdx i)) (1 - α) α (by ring)]
      have hc0 : phi i (cPt i.val) = 0 := by dsimp [phi]; ring
      have hc1 : phi i (cPt (nextIdx i)) = 0 := by dsimp [phi]; ring
      rw [hc0, hc1]
      ring
    · rintro ⟨i, hzero⟩
      refine ⟨i, ?_⟩
      rw [segment_eq_image]
      by_cases hi : i.val + 1 < M
      · let a : ℝ := (i.val : ℝ)
        have hmod : (i.val + 1) % M = i.val + 1 := Nat.mod_eq_of_lt hi
        rw [hmod]
        rw [hPhi_lt i hi (x, y)] at hzero
        dsimp only at hzero
        have hy_eq : y = (2 * a + 1) * x - a * (a + 1) := by dsimp [a]; linarith
        have ha_le_x : a ≤ x := by
          rcases Nat.eq_zero_or_pos i.val with hiz | hipos
          · dsimp only [a]; rw [hiz]; norm_num; exact hx_nonneg
          · have hprev := hv_all ⟨i.val - 1, by omega⟩
            rw [hPhi_lt ⟨i.val - 1, by omega⟩ (by dsimp only; omega) (x, y)] at hprev
            dsimp only at hprev
            have hcast : ((i.val - 1 : ℕ) : ℝ) = a - 1 := by
              dsimp only [a]
              rw [Nat.cast_sub hipos]
              norm_num
            rw [hcast, hy_eq] at hprev
            nlinarith
        have hx_le_a1 : x ≤ a + 1 := by
          by_cases hi2 : i.val + 2 < M
          · have hnext := hv_all ⟨i.val + 1, by omega⟩
            rw [hPhi_lt ⟨i.val + 1, by omega⟩ (by dsimp only; omega) (x, y)] at hnext
            dsimp only at hnext
            have hcast : ((i.val + 1 : ℕ) : ℝ) = a + 1 := by
              dsimp only [a]; push_cast; ring
            rw [hcast, hy_eq] at hnext
            nlinarith
          · have hi_eq : i.val + 1 = M - 1 := by omega
            have hL_eq : L = a + 1 := by
              dsimp only [L, a]
              rw [← hi_eq]
              push_cast
              ring
            have hlast := hv_all ⟨M - 1, by omega⟩
            rw [hPhi_last ⟨M - 1, by omega⟩ rfl (x, y)] at hlast
            change L * (y - L * x) ≤ 0 at hlast
            have hy_le_Lx : y ≤ L * x := by nlinarith
            rw [hL_eq, hy_eq] at hy_le_Lx
            have ha_ge1 : 1 ≤ a := by linarith
            nlinarith
        refine ⟨x - a, ⟨by linarith, by linarith⟩, ?_⟩
        refine Prod.ext ?_ ?_
        · dsimp only [cPt, a, Prod.smul_fst, Prod.fst_add, smul_eq_mul]
          push_cast; ring
        · dsimp only [cPt, a, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
          push_cast
          rw [hy_eq]
          dsimp only [a]
          ring
      · have hi_eq : i.val = M - 1 := by omega
        have hmod : (i.val + 1) % M = 0 := by
          rw [hi_eq, Nat.sub_add_cancel (by omega), Nat.mod_self]
        rw [hmod]
        rw [hPhi_last i hi_eq (x, y)] at hzero
        change L * (y - L * x) = 0 at hzero
        have hy_eq : y = L * x := by nlinarith
        have hx_le_L : x ≤ L := by
          have hprev := hv_all ⟨M - 2, by omega⟩
          rw [hPhi_lt ⟨M - 2, by omega⟩ (by dsimp only; omega) (x, y)] at hprev
          dsimp only at hprev
          have hcast : ((M - 2 : ℕ) : ℝ) = L - 1 := by
            dsimp only [L]
            have hsub : M - 1 = (M - 2) + 1 := by omega
            rw [hsub]
            push_cast
            ring
          rw [hcast, hy_eq] at hprev
          nlinarith
        have hL_pos : 0 < L := by linarith
        have hL_ne : L ≠ 0 := ne_of_gt hL_pos
        refine ⟨1 - x / L, ⟨by rw [sub_nonneg, div_le_one hL_pos]; exact hx_le_L,
          by linarith [div_nonneg hx_nonneg (le_of_lt hL_pos)]⟩, ?_⟩
        rw [hi_eq]
        refine Prod.ext ?_ ?_
        · dsimp only [cPt, L, Prod.smul_fst, Prod.fst_add, smul_eq_mul]
          push_cast
          have hcancel : (1 - (1 - x / L)) * L = x := by
            rw [show 1 - (1 - x / L) = x / L by ring]
            exact div_mul_cancel₀ x hL_ne
          linarith
        · dsimp only [cPt, L, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
          push_cast
          rw [hy_eq]
          dsimp only [L]
          have hcancel : (1 - (1 - x / ((M - 1 : ℕ) : ℝ))) * ((M - 1 : ℕ) : ℝ) ^ 2 =
              ((M - 1 : ℕ) : ℝ) * x := by
            rw [show 1 - (1 - x / ((M - 1 : ℕ) : ℝ)) = x / ((M - 1 : ℕ) : ℝ) by ring,
              sq, ← mul_assoc, div_mul_cancel₀ x hL_ne, mul_comm]
          linarith

  have hInt_CM : interior C_M = C_M \ polyEdgeSet2D (parabolaPoly M) := by
    rw [hInt_CM_lt]
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
    constructor
    · intro hlt
      have hvC : v ∈ C_M := by
        rw [hCM_eq_half]
        exact Set.mem_iInter.mpr (fun i => le_of_lt (hlt i))
      refine ⟨hvC, ?_⟩
      rw [hEdge_iff_zero v hvC]
      rintro ⟨i, h0⟩
      linarith [hlt i]
    · rintro ⟨hvC, hnotE⟩ i
      have hle : phi i v ≤ 0 := by
        rw [hCM_eq_half] at hvC
        exact Set.mem_iInter.mp hvC i
      refine lt_of_le_of_ne hle ?_
      intro h0
      exact hnotE ((hEdge_iff_zero v hvC).mpr ⟨i, h0⟩)

  
  
  
  let triBary0 : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ × ℝ → ℝ := fun u q =>
    det2D (u.2.2 - u.2.1) (q - u.2.1) / det2D (u.2.1 - u.1) (u.2.2 - u.1)
  let triBary1 : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ × ℝ → ℝ := fun u q =>
    det2D (u.1 - u.2.2) (q - u.2.2) / det2D (u.2.1 - u.1) (u.2.2 - u.1)
  let triBary2 : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ × ℝ → ℝ := fun u q =>
    det2D (u.2.1 - u.1) (q - u.1) / det2D (u.2.1 - u.1) (u.2.2 - u.1)

  have hTriBaryProps : ∀ (u : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (u.2.1 - u.1) (u.2.2 - u.1) →
      (∀ q : ℝ × ℝ,
        triBary0 u q + triBary1 u q + triBary2 u q = 1 ∧
        triBary0 u q • u.1 + triBary1 u q • u.2.1 + triBary2 u q • u.2.2 = q) ∧
      triHull2D u = {q : ℝ × ℝ | 0 ≤ triBary0 u q ∧ 0 ≤ triBary1 u q ∧ 0 ≤ triBary2 u q} ∧
      (∀ q ∈ triInt2D u, 0 < triBary0 u q ∧ 0 < triBary1 u q ∧ 0 < triBary2 u q) ∧
      interior (triHull2D u) =
        {q : ℝ × ℝ | 0 < triBary0 u q ∧ 0 < triBary1 u q ∧ 0 < triBary2 u q} ∧
      (interior (triHull2D u)).Nonempty ∧
      interior (triHull2D u) ⊆ triInt2D u := by
    intro u hDet
    have hDet_ne : det2D (u.2.1 - u.1) (u.2.2 - u.1) ≠ 0 := ne_of_gt hDet
    have hAlg : ∀ q : ℝ × ℝ,
        triBary0 u q + triBary1 u q + triBary2 u q = 1 ∧
        triBary0 u q • u.1 + triBary1 u q • u.2.1 + triBary2 u q • u.2.2 = q := by
      intro q
      let D := det2D (u.2.1 - u.1) (u.2.2 - u.1)
      have hD : D ≠ 0 := hDet_ne
      have hb0 : D * triBary0 u q = det2D (u.2.2 - u.2.1) (q - u.2.1) :=
        mul_div_cancel₀ _ hD
      have hb1 : D * triBary1 u q = det2D (u.1 - u.2.2) (q - u.2.2) :=
        mul_div_cancel₀ _ hD
      have hb2 : D * triBary2 u q = det2D (u.2.1 - u.1) (q - u.1) :=
        mul_div_cancel₀ _ hD
      refine ⟨?_, ?_⟩
      · apply mul_left_cancel₀ hD
        calc D * (triBary0 u q + triBary1 u q + triBary2 u q)
            = D * triBary0 u q + D * triBary1 u q + D * triBary2 u q := by ring
          _ = det2D (u.2.2 - u.2.1) (q - u.2.1) + det2D (u.1 - u.2.2) (q - u.2.2) +
                det2D (u.2.1 - u.1) (q - u.1) := by rw [hb0, hb1, hb2]
          _ = D * 1 := by dsimp [D, det2D]; ring
      · refine Prod.ext ?_ ?_
        · apply mul_left_cancel₀ hD
          dsimp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
          calc D * (triBary0 u q * u.1.1 + triBary1 u q * u.2.1.1 + triBary2 u q * u.2.2.1)
              = (D * triBary0 u q) * u.1.1 + (D * triBary1 u q) * u.2.1.1 +
                  (D * triBary2 u q) * u.2.2.1 := by ring
            _ = det2D (u.2.2 - u.2.1) (q - u.2.1) * u.1.1 +
                  det2D (u.1 - u.2.2) (q - u.2.2) * u.2.1.1 +
                  det2D (u.2.1 - u.1) (q - u.1) * u.2.2.1 := by rw [hb0, hb1, hb2]
            _ = D * q.1 := by dsimp [D, det2D]; ring
        · apply mul_left_cancel₀ hD
          dsimp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
          calc D * (triBary0 u q * u.1.2 + triBary1 u q * u.2.1.2 + triBary2 u q * u.2.2.2)
              = (D * triBary0 u q) * u.1.2 + (D * triBary1 u q) * u.2.1.2 +
                  (D * triBary2 u q) * u.2.2.2 := by ring
            _ = det2D (u.2.2 - u.2.1) (q - u.2.1) * u.1.2 +
                  det2D (u.1 - u.2.2) (q - u.2.2) * u.2.1.2 +
                  det2D (u.2.1 - u.1) (q - u.1) * u.2.2.2 := by rw [hb0, hb1, hb2]
            _ = D * q.2 := by dsimp [D, det2D]; ring
    have hDetAff : ∀ (p₁ p₂ x y : ℝ × ℝ) (t₀ t₁ : ℝ), t₀ + t₁ = 1 →
        det2D (p₂ - p₁) ((t₀ • x + t₁ • y) - p₁) =
          t₀ * det2D (p₂ - p₁) (x - p₁) + t₁ * det2D (p₂ - p₁) (y - p₁) := by
      intro p₁ p₂ x y t₀ t₁ ht
      have ht0 : t₀ = 1 - t₁ := by linarith
      subst ht0
      dsimp [det2D]
      ring
    have hHullEq :
        triHull2D u = {q : ℝ × ℝ | 0 ≤ triBary0 u q ∧ 0 ≤ triBary1 u q ∧ 0 ≤ triBary2 u q} := by
      refine Set.Subset.antisymm ?_ ?_
      · refine convexHull_min ?_ ?_
        · intro q hq
          rcases hq with rfl | rfl | rfl
          · refine ⟨div_nonneg (le_of_lt ?_) (le_of_lt hDet),
              div_nonneg ?_ (le_of_lt hDet),
              div_nonneg ?_ (le_of_lt hDet)⟩
            · rw [show det2D (u.2.2 - u.2.1) (u.1 - u.2.1) = det2D (u.2.1 - u.1) (u.2.2 - u.1) by
                dsimp [det2D]; ring]
              exact hDet
            · rw [show det2D (u.1 - u.2.2) (u.1 - u.2.2) = 0 by dsimp [det2D]; ring]
            · rw [show det2D (u.2.1 - u.1) (u.1 - u.1) = 0 by dsimp [det2D]; ring]
          · refine ⟨div_nonneg ?_ (le_of_lt hDet),
              div_nonneg (le_of_lt ?_) (le_of_lt hDet),
              div_nonneg ?_ (le_of_lt hDet)⟩
            · rw [show det2D (u.2.2 - u.2.1) (u.2.1 - u.2.1) = 0 by dsimp [det2D]; ring]
            · rw [show det2D (u.1 - u.2.2) (u.2.1 - u.2.2) = det2D (u.2.1 - u.1) (u.2.2 - u.1) by
                dsimp [det2D]; ring]
              exact hDet
            · rw [show det2D (u.2.1 - u.1) (u.2.1 - u.1) = 0 by dsimp [det2D]; ring]
          · refine ⟨div_nonneg ?_ (le_of_lt hDet),
              div_nonneg ?_ (le_of_lt hDet),
              div_nonneg (le_of_lt ?_) (le_of_lt hDet)⟩
            · rw [show det2D (u.2.2 - u.2.1) (u.2.2 - u.2.1) = 0 by dsimp [det2D]; ring]
            · rw [show det2D (u.1 - u.2.2) (u.2.2 - u.2.2) = 0 by dsimp [det2D]; ring]
            · exact hDet
        · intro x hx y hy t₀ t₁ ht₀ ht₁ hsum
          rcases hx with ⟨hx0, hx1, hx2⟩
          rcases hy with ⟨hy0, hy1, hy2⟩
          have hb0_aff : triBary0 u (t₀ • x + t₁ • y) = t₀ * triBary0 u x + t₁ * triBary0 u y := by
            dsimp only [triBary0]
            rw [hDetAff u.2.1 u.2.2 x y t₀ t₁ hsum, add_div, mul_div_assoc, mul_div_assoc]
          have hb1_aff : triBary1 u (t₀ • x + t₁ • y) = t₀ * triBary1 u x + t₁ * triBary1 u y := by
            dsimp only [triBary1]
            rw [hDetAff u.2.2 u.1 x y t₀ t₁ hsum, add_div, mul_div_assoc, mul_div_assoc]
          have hb2_aff : triBary2 u (t₀ • x + t₁ • y) = t₀ * triBary2 u x + t₁ * triBary2 u y := by
            dsimp only [triBary2]
            rw [hDetAff u.1 u.2.1 x y t₀ t₁ hsum, add_div, mul_div_assoc, mul_div_assoc]
          exact ⟨by rw [hb0_aff]; nlinarith, by rw [hb1_aff]; nlinarith, by rw [hb2_aff]; nlinarith⟩
      · intro q ⟨hq0, hq1, hq2⟩
        rw [← (hAlg q).2]
        exact hConv3 (convex_convexHull ℝ _)
          (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp))
          hq0 hq1 hq2 (hAlg q).1
    have hTriIntPos : ∀ q ∈ triInt2D u,
        0 < triBary0 u q ∧ 0 < triBary1 u q ∧ 0 < triBary2 u q := by
      intro q ⟨hqH, hqNotE⟩
      rw [hHullEq] at hqH
      rcases hqH with ⟨hq0, hq1, hq2⟩
      obtain ⟨hsum, hcomb⟩ := hAlg q
      refine ⟨lt_of_le_of_ne hq0 ?_, lt_of_le_of_ne hq1 ?_, lt_of_le_of_ne hq2 ?_⟩
      · intro h0
        apply hqNotE
        left; right
        rw [segment_eq_image]
        refine ⟨triBary2 u q, ⟨hq2, by linarith⟩, ?_⟩
        calc (1 - triBary2 u q) • u.2.1 + triBary2 u q • u.2.2
            = (0 : ℝ) • u.1 + triBary1 u q • u.2.1 + triBary2 u q • u.2.2 := by
              rw [zero_smul, zero_add, show 1 - triBary2 u q = triBary1 u q by linarith]
          _ = q := by rw [← h0] at hcomb; exact hcomb
      · intro h0
        apply hqNotE
        right
        rw [segment_eq_image]
        refine ⟨triBary0 u q, ⟨hq0, by linarith⟩, ?_⟩
        calc (1 - triBary0 u q) • u.2.2 + triBary0 u q • u.1
            = triBary0 u q • u.1 + (0 : ℝ) • u.2.1 + triBary2 u q • u.2.2 := by
              rw [zero_smul, add_zero, add_comm,
                show 1 - triBary0 u q = triBary2 u q by linarith]
          _ = q := by rw [← h0] at hcomb; exact hcomb
      · intro h0
        apply hqNotE
        left; left
        rw [segment_eq_image]
        refine ⟨triBary1 u q, ⟨hq1, by linarith⟩, ?_⟩
        calc (1 - triBary1 u q) • u.1 + triBary1 u q • u.2.1
            = triBary0 u q • u.1 + triBary1 u q • u.2.1 + (0 : ℝ) • u.2.2 := by
              rw [zero_smul, add_zero, show 1 - triBary1 u q = triBary0 u q by linarith]
          _ = q := by rw [← h0] at hcomb; exact hcomb
    have hEdgeInt : ∀ (p₁ p₂ : ℝ × ℝ), p₁ ≠ p₂ →
        interior {q : ℝ × ℝ | 0 ≤ det2D (p₂ - p₁) (q - p₁) / det2D (u.2.1 - u.1) (u.2.2 - u.1)} =
          {q : ℝ × ℝ | 0 < det2D (p₂ - p₁) (q - p₁) / det2D (u.2.1 - u.1) (u.2.2 - u.1)} := by
      intro p₁ p₂ hne
      let invD : ℝ := (det2D (u.2.1 - u.1) (u.2.2 - u.1))⁻¹
      have hinvD : 0 < invD := inv_pos.mpr hDet
      let A : ℝ := (p₂.2 - p₁.2) * invD
      let B : ℝ := -(p₂.1 - p₁.1) * invD
      let C : ℝ := -A * p₁.1 - B * p₁.2
      have hEqFn : ∀ q : ℝ × ℝ,
          -(det2D (p₂ - p₁) (q - p₁) / det2D (u.2.1 - u.1) (u.2.2 - u.1)) =
            A * q.1 + B * q.2 + C := by
        intro q
        dsimp only [A, B, C, invD, det2D, Prod.fst_sub, Prod.snd_sub]
        rw [div_eq_mul_inv]
        ring
      have hAB_pos : 0 < A ^ 2 + B ^ 2 := by
        have hp_ne : p₂.1 - p₁.1 ≠ 0 ∨ p₂.2 - p₁.2 ≠ 0 := by
          by_contra hall
          rcases not_or.mp hall with ⟨h1, h2⟩
          apply hne
          exact Prod.ext (by linarith [not_ne_iff.mp h1]) (by linarith [not_ne_iff.mp h2])
        rcases hp_ne with h1 | h2
        · have hB_ne : B ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h1) (ne_of_gt hinvD)
          nlinarith [sq_pos_of_ne_zero hB_ne, sq_nonneg A]
        · have hA_ne : A ≠ 0 := mul_ne_zero h2 (ne_of_gt hinvD)
          nlinarith [sq_pos_of_ne_zero hA_ne, sq_nonneg B]
      have hS1 :
          {q : ℝ × ℝ | 0 ≤ det2D (p₂ - p₁) (q - p₁) / det2D (u.2.1 - u.1) (u.2.2 - u.1)} =
            {q : ℝ × ℝ | A * q.1 + B * q.2 + C ≤ 0} := by
        ext q
        simp only [Set.mem_ofPred_eq, ← hEqFn q]
        constructor <;> intro h <;> linarith
      have hS2 :
          {q : ℝ × ℝ | 0 < det2D (p₂ - p₁) (q - p₁) / det2D (u.2.1 - u.1) (u.2.2 - u.1)} =
            {q : ℝ × ℝ | A * q.1 + B * q.2 + C < 0} := by
        ext q
        simp only [Set.mem_ofPred_eq, ← hEqFn q]
        constructor <;> intro h <;> linarith
      rw [hS1, hS2]
      exact hIntHalf2D A B C hAB_pos
    have hne12 : u.2.1 ≠ u.2.2 := by
      intro h; rw [h] at hDet; dsimp [det2D] at hDet; linarith
    have hne20 : u.2.2 ≠ u.1 := by
      intro h; rw [h] at hDet; dsimp [det2D] at hDet; linarith
    have hne01 : u.1 ≠ u.2.1 := by
      intro h; rw [← h] at hDet; dsimp [det2D] at hDet; linarith
    have hIntEq : interior (triHull2D u) =
        {q : ℝ × ℝ | 0 < triBary0 u q ∧ 0 < triBary1 u q ∧ 0 < triBary2 u q} := by
      have hSplit :
          {q : ℝ × ℝ | 0 ≤ triBary0 u q ∧ 0 ≤ triBary1 u q ∧ 0 ≤ triBary2 u q} =
            {q : ℝ × ℝ | 0 ≤ triBary0 u q} ∩
              ({q : ℝ × ℝ | 0 ≤ triBary1 u q} ∩ {q : ℝ × ℝ | 0 ≤ triBary2 u q}) := rfl
      rw [hHullEq, hSplit, interior_inter, interior_inter,
        hEdgeInt u.2.1 u.2.2 hne12, hEdgeInt u.2.2 u.1 hne20, hEdgeInt u.1 u.2.1 hne01]
      rfl
    have hIntNonempty : (interior (triHull2D u)).Nonempty := by
      let g : ℝ × ℝ := ((u.1.1 + u.2.1.1 + u.2.2.1) / 3, (u.1.2 + u.2.1.2 + u.2.2.2) / 3)
      refine ⟨g, ?_⟩
      rw [hIntEq]
      have hg0 : det2D (u.2.2 - u.2.1) (g - u.2.1) =
          det2D (u.2.1 - u.1) (u.2.2 - u.1) / 3 := by dsimp [g, det2D]; ring
      have hg1 : det2D (u.1 - u.2.2) (g - u.2.2) =
          det2D (u.2.1 - u.1) (u.2.2 - u.1) / 3 := by dsimp [g, det2D]; ring
      have hg2 : det2D (u.2.1 - u.1) (g - u.1) =
          det2D (u.2.1 - u.1) (u.2.2 - u.1) / 3 := by dsimp [g, det2D]; ring
      exact ⟨div_pos (by rw [hg0]; linarith) hDet,
        div_pos (by rw [hg1]; linarith) hDet,
        div_pos (by rw [hg2]; linarith) hDet⟩
    have hIntSub : interior (triHull2D u) ⊆ triInt2D u := by
      intro q hq
      refine ⟨interior_subset hq, ?_⟩
      rw [hIntEq] at hq
      rcases hq with ⟨hb0, hb1, hb2⟩
      rintro ((hseg01 | hseg12) | hseg20)
      · rw [segment_eq_image] at hseg01
        rcases hseg01 with ⟨α, _, rfl⟩
        have hzero : det2D (u.2.1 - u.1) (((1 - α) • u.1 + α • u.2.1) - u.1) = 0 := by
          dsimp [det2D]; ring
        dsimp only [triBary2] at hb2
        rw [hzero, zero_div] at hb2
        linarith
      · rw [segment_eq_image] at hseg12
        rcases hseg12 with ⟨α, _, rfl⟩
        have hzero : det2D (u.2.2 - u.2.1) (((1 - α) • u.2.1 + α • u.2.2) - u.2.1) = 0 := by
          dsimp [det2D]; ring
        dsimp only [triBary0] at hb0
        rw [hzero, zero_div] at hb0
        linarith
      · rw [segment_eq_image] at hseg20
        rcases hseg20 with ⟨α, _, rfl⟩
        have hzero : det2D (u.1 - u.2.2) (((1 - α) • u.2.2 + α • u.1) - u.2.2) = 0 := by
          dsimp [det2D]; ring
        dsimp only [triBary1] at hb1
        rw [hzero, zero_div] at hb1
        linarith
    exact ⟨hAlg, hHullEq, hTriIntPos, hIntEq, hIntNonempty, hIntSub⟩

  
  
  
  have hComp_Dloc : IsCompact D_loc := by
    refine tris_loc.finite_toSet.isCompact_biUnion (fun t _ => ?_)
    exact Set.Finite.isCompact_convexHull ℝ
      (((Set.finite_singleton t.2.2).insert t.2.1).insert t.1)

  obtain ⟨δ₀, hδ₀_pos, hJump⟩ := hWind.2.2.2.1 Q_loc hSimp ⟨0, by omega⟩
  obtain ⟨hp_plus_not, _, hw_diff⟩ :=
    hJump (δ₀ / 2) (by linarith) (by linarith)
  have hSubRay1 : ∀ {p q : ℝ × ℝ}, wRay Q_loc p - wRay Q_loc q = 1 → wRay Q_loc p = 1 := by
    intro p q hdiff
    have hp01 := hTri_loc.2.2.2.2.2 rfl p
    have hq01 := hTri_loc.2.2.2.2.2 rfl q
    omega
  have hw_plus_eq1 := hSubRay1 hw_diff

  obtain ⟨ε_m, tris', hTri', hParab⟩ := hMeisters Q_loc hSimp
  have hε_m : ε_m = 1 := by
    have h0ε := (hTri'.2.2.2.2.1 _ hp_plus_not).2
    omega
  obtain ⟨uTris, Φ_loc, hHomeo⟩ := hParab hε_m
  obtain ⟨hlen_ut, hCover_u, hTris'_pos, hPos_u, hBij_Dm, hImgEdge_Φ, hTriAff_idx, _⟩ := hHomeo

  have hDm_eq_Dloc : (⋃ t ∈ tris', triHull2D t) = D_loc := by
    ext x
    by_cases hx : x ∈ polyEdgeSet2D Q_loc
    · exact ⟨fun _ => hTri_loc.2.2.2.1 hx, fun _ => hTri'.2.2.2.1 hx⟩
    · rw [(hTri'.2.2.2.2.1 x hx).1, hε_m, ← (hTri_loc.2.2.2.2.1 x hx).1]

  have hBij_Φ : Set.BijOn Φ_loc C_M D_loc := by
    rwa [hDm_eq_Dloc] at hBij_Dm

  have hAff_u : ∀ u ∈ uTris, ∃ m00 m01 m10 m11 b0 b1 : ℝ,
      ∀ p ∈ triHull2D u,
        Φ_loc p = (m00 * p.1 + m01 * p.2 + b0, m10 * p.1 + m11 * p.2 + b1) := by
    intro u hu
    rcases List.mem_iff_getElem.mp hu with ⟨k, hk_u, rfl⟩
    have hk_t : k < tris'.length := hlen_ut ▸ hk_u
    obtain ⟨_, m00, m01, m10, m11, b0, b1, _, hEq⟩ := hTriAff_idx ⟨k, hk_t⟩ hk_u
    exact ⟨m00, m01, m10, m11, b0, b1, hEq⟩

  have hPullInt : ∀ (k : ℕ) (hk_u : k < uTris.length) (hk_t : k < tris'.length),
      Φ_loc '' triInt2D (uTris[k]'hk_u) ⊆ triInt2D (tris'[k]'hk_t) := by
    intro k hk_u hk_t
    let u := uTris[k]'hk_u
    let t := tris'[k]'hk_t
    obtain ⟨hImg_ut, m00, m01, m10, m11, b0, b1, _, hAff⟩ := hTriAff_idx ⟨k, hk_t⟩ hk_u
    have hDet_u : 0 < det2D (u.2.1 - u.1) (u.2.2 - u.1) :=
      hPos_u u (List.getElem_mem hk_u)
    have hDet_t : 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) :=
      (hTris'_pos t (List.getElem_mem hk_t)).2.2.2
    obtain ⟨hAlg_u, hHull_u, hIntPos_u, _, _, _⟩ := hTriBaryProps u hDet_u
    obtain ⟨_, hHull_t, _, _, _, _⟩ := hTriBaryProps t hDet_t
    let A : ℝ × ℝ → ℝ × ℝ := fun q =>
      (m00 * q.1 + m01 * q.2 + b0, m10 * q.1 + m11 * q.2 + b1)
    have hu0_in : u.1 ∈ triHull2D u := subset_convexHull ℝ _ (by simp)
    have hu1_in : u.2.1 ∈ triHull2D u := subset_convexHull ℝ _ (by simp)
    have hu2_in : u.2.2 ∈ triHull2D u := subset_convexHull ℝ _ (by simp)
    have hAu0 : A u.1 ∈ triHull2D t := by
      have heq : A u.1 = Φ_loc u.1 := (hAff u.1 hu0_in).symm
      rw [heq, ← hImg_ut]
      exact Set.mem_image_of_mem _ hu0_in
    have hAu1 : A u.2.1 ∈ triHull2D t := by
      have heq : A u.2.1 = Φ_loc u.2.1 := (hAff u.2.1 hu1_in).symm
      rw [heq, ← hImg_ut]
      exact Set.mem_image_of_mem _ hu1_in
    have hAu2 : A u.2.2 ∈ triHull2D t := by
      have heq : A u.2.2 = Φ_loc u.2.2 := (hAff u.2.2 hu2_in).symm
      rw [heq, ← hImg_ut]
      exact Set.mem_image_of_mem _ hu2_in
    have hNoEdge : ∀ (a b d : ℝ × ℝ),
        (∀ q ∈ triHull2D t, 0 ≤ det2D (b - a) (q - a)) →
        d ∈ triHull2D t →
        0 < det2D (b - a) (d - a) →
        ∀ p ∈ triInt2D u, Φ_loc p ∉ segment ℝ a b := by
      intro a b d hNonneg_t hd_in hd_pos p hp hOnSeg
      obtain ⟨hb0, hb1, hb2⟩ := hIntPos_u p hp
      obtain ⟨hsum, hcomb⟩ := hAlg_u p
      have hAp_eq : Φ_loc p = A p := hAff p hp.1
      rw [hAp_eq, segment_eq_image] at hOnSeg
      rcases hOnSeg with ⟨α, _, hSegEq⟩
      have hDetZero : det2D (b - a) (A p - a) = 0 := by
        rw [← hSegEq]; dsimp [det2D]; ring
      have hDetComb : det2D (b - a) (A p - a) =
          triBary0 u p * det2D (b - a) (A u.1 - a) +
          triBary1 u p * det2D (b - a) (A u.2.1 - a) +
          triBary2 u p * det2D (b - a) (A u.2.2 - a) := by
        have hb0_eq : triBary0 u p = 1 - triBary1 u p - triBary2 u p := by linarith
        have hp1 : p.1 = triBary0 u p * u.1.1 + triBary1 u p * u.2.1.1 +
            triBary2 u p * u.2.2.1 := (congrArg Prod.fst hcomb).symm
        have hp2 : p.2 = triBary0 u p * u.1.2 + triBary1 u p * u.2.1.2 +
            triBary2 u p * u.2.2.2 := (congrArg Prod.snd hcomb).symm
        have h1 : A p = triBary0 u p • A u.1 + triBary1 u p • A u.2.1 +
            triBary2 u p • A u.2.2 := by
          refine Prod.ext ?_ ?_
          · dsimp only [A, Prod.smul_fst, Prod.fst_add, smul_eq_mul]
            rw [hp1, hp2, hb0_eq]; ring
          · dsimp only [A, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
            rw [hp1, hp2, hb0_eq]; ring
        rw [h1]
        dsimp only [det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [hb0_eq]
        ring
      have h0_nn : 0 ≤ det2D (b - a) (A u.1 - a) := hNonneg_t _ hAu0
      have h1_nn : 0 ≤ det2D (b - a) (A u.2.1 - a) := hNonneg_t _ hAu1
      have h2_nn : 0 ≤ det2D (b - a) (A u.2.2 - a) := hNonneg_t _ hAu2
      have h0_z : det2D (b - a) (A u.1 - a) = 0 := by nlinarith
      have h1_z : det2D (b - a) (A u.2.1 - a) = 0 := by nlinarith
      have h2_z : det2D (b - a) (A u.2.2 - a) = 0 := by nlinarith
      have hAllZero : triHull2D u ⊆ {x : ℝ × ℝ | det2D (b - a) (A x - a) = 0} := by
        refine convexHull_min ?_ ?_
        · rintro x (rfl | rfl | rfl)
          · exact h0_z
          · exact h1_z
          · exact h2_z
        · intro x hx y hy t₀ t₁ _ _ ht
          change det2D (b - a) (A (t₀ • x + t₁ • y) - a) = 0
          have ht0 : t₀ = 1 - t₁ := by linarith
          have hlin : det2D (b - a) (A (t₀ • x + t₁ • y) - a) =
              t₀ * det2D (b - a) (A x - a) + t₁ * det2D (b - a) (A y - a) := by
            subst ht0; dsimp [A, det2D]; ring
          have hx' : det2D (b - a) (A x - a) = 0 := hx
          have hy' : det2D (b - a) (A y - a) = 0 := hy
          rw [hlin, hx', hy']
          ring
      have hd_img : d ∈ Φ_loc '' triHull2D u := by rwa [hImg_ut]
      rcases hd_img with ⟨xd, hxd_in, hxd_eq⟩
      have hAd : A xd = d := (hAff xd hxd_in).symm.trans hxd_eq
      have hd_z : det2D (b - a) (d - a) = 0 := by
        rw [← hAd]
        exact hAllZero hxd_in
      linarith
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨by rw [← hImg_ut]; exact Set.mem_image_of_mem _ hp.1, ?_⟩
    rintro ((hseg01 | hseg12) | hseg20)
    · refine hNoEdge t.1 t.2.1 t.2.2 ?_ (subset_convexHull ℝ _ (by simp)) hDet_t p hp hseg01
      intro q hq
      rw [hHull_t] at hq
      exact (div_nonneg_iff.mp hq.2.2).resolve_right (fun h => by linarith [h.2]) |>.1
    · refine hNoEdge t.2.1 t.2.2 t.1 ?_ (subset_convexHull ℝ _ (by simp))
        (by rw [show det2D (t.2.2 - t.2.1) (t.1 - t.2.1) = det2D (t.2.1 - t.1) (t.2.2 - t.1) by
          dsimp [det2D]; ring]; exact hDet_t) p hp hseg12
      intro q hq
      rw [hHull_t] at hq
      exact (div_nonneg_iff.mp hq.1).resolve_right (fun h => by linarith [h.2]) |>.1
    · refine hNoEdge t.2.2 t.1 t.2.1 ?_ (subset_convexHull ℝ _ (by simp))
        (by rw [show det2D (t.1 - t.2.2) (t.2.1 - t.2.2) = det2D (t.2.1 - t.1) (t.2.2 - t.1) by
          dsimp [det2D]; ring]; exact hDet_t) p hp hseg20
      intro q hq
      rw [hHull_t] at hq
      exact (div_nonneg_iff.mp hq.2.1).resolve_right (fun h => by linarith [h.2]) |>.1

  have hDisj_u : ∀ i j : Fin uTris.length, i ≠ j →
      Disjoint (triInt2D (uTris[i.val]'i.isLt)) (triInt2D (uTris[j.val]'j.isLt)) := by
    intro i j hij
    have hPair := List.pairwise_iff_getElem.mp hTri'.2.2.1
    have hi_t : i.val < tris'.length := hlen_ut ▸ i.isLt
    have hj_t : j.val < tris'.length := hlen_ut ▸ j.isLt
    have hDisj_t : Disjoint (triInt2D (tris'[i.val]'hi_t)) (triInt2D (tris'[j.val]'hj_t)) := by
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact hPair i.val j.val hi_t hj_t hlt
      · exact absurd (Fin.ext heq) hij
      · exact (hPair j.val i.val hj_t hi_t hgt).symm
    rw [Set.disjoint_left]
    intro p hp_i hp_j
    exact Set.disjoint_left.mp hDisj_t
      (hPullInt i.val i.isLt hi_t (Set.mem_image_of_mem _ hp_i))
      (hPullInt j.val j.isLt hj_t (Set.mem_image_of_mem _ hp_j))

  
  
  
  let halfPlane3 : ℝ × ℝ → ℝ × ℝ → R3 × ℝ := fun p q =>
    (BraidClosure.mkR3 (q.2 - p.2) (-(q.1 - p.1)) 0,
     (q.2 - p.2) * p.1 - (q.1 - p.1) * p.2)
  let triPrismCell : ℝ → ℝ → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → PolyCell3 :=
    fun z_lo z_hi u =>
      [halfPlane3 u.1 u.2.1, halfPlane3 u.2.1 u.2.2, halfPlane3 u.2.2 u.1,
       (BraidClosure.mkR3 0 0 1, z_hi),
       (BraidClosure.mkR3 0 0 (-1), -z_lo)]

  have hHalfPlaneIff : ∀ (p q : ℝ × ℝ) (x : R3),
      inner ℝ (halfPlane3 p q).1 x ≤ (halfPlane3 p q).2 ↔
        0 ≤ det2D (q - p) ((x 0, x 1) - p) := by
    intro p q x
    dsimp only [halfPlane3]
    rw [hInnerMk]
    dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
    constructor <;> intro h <;> linarith

  have hPrismCellSet : ∀ (z_lo z_hi : ℝ) (u : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (u.2.1 - u.1) (u.2.2 - u.1) →
      polyCellSet (triPrismCell z_lo z_hi u) =
        {x : R3 | (x 0, x 1) ∈ triHull2D u ∧ x 2 ∈ Set.Icc z_lo z_hi} := by
    intro z_lo z_hi u hDet
    obtain ⟨_, hHull_u, _, _, _, _⟩ := hTriBaryProps u hDet
    ext x
    simp only [polyCellSet, triPrismCell, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, hHalfPlaneIff, hInnerMk, Set.mem_ofPred_eq, Set.mem_Icc]
    rw [hHull_u]
    simp only [Set.mem_ofPred_eq, triBary0, triBary1, triBary2]
    constructor
    · rintro ⟨h01, h12, h20, hzhi, hzlo⟩
      refine ⟨⟨div_nonneg h12 (le_of_lt hDet), div_nonneg h20 (le_of_lt hDet),
        div_nonneg h01 (le_of_lt hDet)⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨hb0, hb1, hb2⟩, ⟨hzlo, hzhi⟩⟩
      have h12 : 0 ≤ det2D (u.2.2 - u.2.1) ((x 0, x 1) - u.2.1) :=
        (div_nonneg_iff.mp hb0).resolve_right (fun h => by linarith [h.2]) |>.1
      have h20 : 0 ≤ det2D (u.1 - u.2.2) ((x 0, x 1) - u.2.2) :=
        (div_nonneg_iff.mp hb1).resolve_right (fun h => by linarith [h.2]) |>.1
      have h01 : 0 ≤ det2D (u.2.1 - u.1) ((x 0, x 1) - u.1) :=
        (div_nonneg_iff.mp hb2).resolve_right (fun h => by linarith [h.2]) |>.1
      exact ⟨h01, h12, h20, by linarith, by linarith⟩

  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq]
      exact isClosed_univ
    | cons hd tl ih =>
      have hEq : polyCellSet (hd :: tl) =
          {x : R3 | inner ℝ hd.1 x ≤ hd.2} ∩ polyCellSet tl := by
        ext x
        simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

  have hUnionContOn : ∀ (L : List PolyCell3) (F : R3 → R3),
      (∀ H ∈ L, ContinuousOn F (polyCellSet H)) →
      IsClosed {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} ∧
        ContinuousOn F {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} := by
    intro L F hContL
    induction L with
    | nil =>
      have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
        ext x; simp
      rw [hEq]
      exact ⟨isClosed_empty, continuousOn_empty F⟩
    | cons hd tl ih =>
      obtain ⟨hCl_tl, hCont_tl⟩ := ih (fun H hH => hContL H (List.mem_cons_of_mem hd hH))
      have hEq : {x : R3 | ∃ H ∈ hd :: tl, x ∈ polyCellSet H} =
          polyCellSet hd ∪ {x : R3 | ∃ H ∈ tl, x ∈ polyCellSet H} := by
        ext x
        simp only [Set.mem_ofPred_eq, List.mem_cons, Set.mem_union]
        constructor
        · rintro ⟨H, rfl | hH, hx⟩
          · exact Or.inl hx
          · exact Or.inr ⟨H, hH, hx⟩
        · rintro (hx | ⟨H, hH, hx⟩)
          · exact ⟨hd, Or.inl rfl, hx⟩
          · exact ⟨H, Or.inr hH, hx⟩
      rw [hEq]
      exact ⟨(hClosedCell hd).union hCl_tl,
        (hContL hd List.mem_cons_self).union_of_isClosed hCont_tl (hClosedCell hd) hCl_tl⟩

  have hExtrude : ∀ (z_lo z_hi : ℝ), z_lo < z_hi →
      let Z : Set R3 := {p : R3 | (p 0, p 1) ∈ C_M ∧ p 2 ∈ Set.Icc z_lo z_hi}
      let cells : List PolyCell3 := uTris.map (triPrismCell z_lo z_hi)
      IsPolyCellPartition Z cells ∧ IsPiecewiseAffineMapOn Z (liftStrip2D Φ_loc) := by
    intro z_lo z_hi hz
    let Z : Set R3 := {p : R3 | (p 0, p 1) ∈ C_M ∧ p 2 ∈ Set.Icc z_lo z_hi}
    let cells : List PolyCell3 := uTris.map (triPrismCell z_lo z_hi)
    have hPart : IsPolyCellPartition Z cells := by
      refine ⟨?_, ?_, ?_⟩
      · intro H hH
        rcases List.mem_map.mp hH with ⟨u, hu, rfl⟩
        have hDet_u : 0 < det2D (u.2.1 - u.1) (u.2.2 - u.1) := hPos_u u hu
        obtain ⟨_, _, _, _, ⟨gu, hgu⟩, _⟩ := hTriBaryProps u hDet_u
        rw [hPrismCellSet z_lo z_hi u hDet_u, hPrismInt (triHull2D u) z_lo z_hi]
        exact ⟨BraidClosure.mkR3 gu.1 gu.2 ((z_lo + z_hi) / 2),
          ⟨by simpa only [hMk0, hMk1, Prod.mk.eta] using hgu,
            ⟨by rw [hMk2]; linarith, by rw [hMk2]; linarith⟩⟩⟩
      · intro i j hij
        have hi_u : i.val < uTris.length := by simpa only [cells, List.length_map] using i.isLt
        have hj_u : j.val < uTris.length := by simpa only [cells, List.length_map] using j.isLt
        have hget_i : cells[i] = triPrismCell z_lo z_hi (uTris[i.val]'hi_u) := by simp [cells]
        have hget_j : cells[j] = triPrismCell z_lo z_hi (uTris[j.val]'hj_u) := by simp [cells]
        rw [hget_i, hget_j]
        have hDet_i := hPos_u _ (List.getElem_mem hi_u)
        have hDet_j := hPos_u _ (List.getElem_mem hj_u)
        obtain ⟨_, _, _, _, _, hSub_i⟩ := hTriBaryProps _ hDet_i
        obtain ⟨_, _, _, _, _, hSub_j⟩ := hTriBaryProps _ hDet_j
        rw [hPrismCellSet z_lo z_hi _ hDet_i, hPrismCellSet z_lo z_hi _ hDet_j,
          hPrismInt _ z_lo z_hi, hPrismInt _ z_lo z_hi, Set.disjoint_left]
        intro x hx_i hx_j
        have hij_u : (⟨i.val, hi_u⟩ : Fin uTris.length) ≠ ⟨j.val, hj_u⟩ :=
          fun h => hij (Fin.ext (Fin.mk.inj h))
        exact Set.disjoint_left.mp (hDisj_u ⟨i.val, hi_u⟩ ⟨j.val, hj_u⟩ hij_u)
          (hSub_i hx_i.1) (hSub_j hx_j.1)
      · ext x
        dsimp only [Z, C_M, M]
        simp only [cells, Set.mem_ofPred_eq, List.mem_map]
        rw [← hCover_u]
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨⟨u, hu, hxu⟩, hxz⟩
          refine ⟨triPrismCell z_lo z_hi u, ⟨u, hu, rfl⟩, ?_⟩
          rw [hPrismCellSet z_lo z_hi u (hPos_u u hu)]
          exact ⟨hxu, hxz⟩
        · rintro ⟨_, ⟨u, hu, rfl⟩, hx⟩
          rw [hPrismCellSet z_lo z_hi u (hPos_u u hu)] at hx
          exact ⟨⟨u, hu, hx.1⟩, hx.2⟩
    have hCellAff : ∀ H ∈ cells, ∃ A : R3 →ᵃ[ℝ] R3,
        Set.EqOn (liftStrip2D Φ_loc) A (polyCellSet H) := by
      intro H hH
      rcases List.mem_map.mp hH with ⟨u, hu, rfl⟩
      obtain ⟨m00, m01, m10, m11, b0, b1, hEq2D⟩ := hAff_u u hu
      let L_u : R3 →ₗ[ℝ] R3 := {
        toFun := fun x => BraidClosure.mkR3 (m00 * x 0 + m01 * x 1) (m10 * x 0 + m11 * x 1) (x 2)
        map_add' := fun x y => by
          apply hR3_ext
          · change m00 * (x 0 + y 0) + m01 * (x 1 + y 1) =
              (m00 * x 0 + m01 * x 1) + (m00 * y 0 + m01 * y 1); ring
          · change m10 * (x 0 + y 0) + m11 * (x 1 + y 1) =
              (m10 * x 0 + m11 * x 1) + (m10 * y 0 + m11 * y 1); ring
          · rfl
        map_smul' := fun r x => by
          apply hR3_ext
          · change m00 * (r * x 0) + m01 * (r * x 1) = r * (m00 * x 0 + m01 * x 1); ring
          · change m10 * (r * x 0) + m11 * (r * x 1) = r * (m10 * x 0 + m11 * x 1); ring
          · rfl
      }
      let A_u : R3 →ᵃ[ℝ] R3 :=
        L_u.toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 b0 b1 0)
      refine ⟨A_u, ?_⟩
      intro x hx
      rw [hPrismCellSet z_lo z_hi u (hPos_u u hu)] at hx
      have h2d := hEq2D (x 0, x 1) hx.1
      unfold liftStrip2D
      rw [h2d]
      apply hR3_ext
      · change m00 * x 0 + m01 * x 1 + b0 = (m00 * x 0 + m01 * x 1) + b0; ring
      · change m10 * x 0 + m11 * x 1 + b1 = (m10 * x 0 + m11 * x 1) + b1; ring
      · change x 2 = x 2 + 0; ring
    have hContZ : ContinuousOn (liftStrip2D Φ_loc) Z := by
      rw [hPart.2.2]
      refine (hUnionContOn cells (liftStrip2D Φ_loc) ?_).2
      intro H hH
      obtain ⟨A, hA⟩ := hCellAff H hH
      exact A.continuous_of_finiteDimensional.continuousOn.congr hA
    exact ⟨hPart, hContZ, cells, hPart, hCellAff⟩

  
  
  
  have hComp_PM : IsCompact P_M := hPrismComp hComp_CM
  have hComp_Xloc : IsCompact X_loc := hPrismComp hComp_Dloc
  have hComp_KM : IsCompact K_M := hPrismComp hComp_CM

  obtain ⟨_, hPA_PM⟩ := hExtrude 0 1 zero_lt_one
  let cells_KM : List PolyCell3 := uTris.map (triPrismCell (-1) 2)
  obtain ⟨hPart_KM, hPA_KM⟩ := hExtrude (-1) 2 (by norm_num)

  have hInj_KM : Set.InjOn (liftStrip2D Φ_loc) K_M := by
    intro p₁ hp₁ p₂ hp₂ hEq
    have h0 : (liftStrip2D Φ_loc p₁) 0 = (liftStrip2D Φ_loc p₂) 0 :=
      congrArg (fun x : R3 => x 0) hEq
    have h1 : (liftStrip2D Φ_loc p₁) 1 = (liftStrip2D Φ_loc p₂) 1 :=
      congrArg (fun x : R3 => x 1) hEq
    have h2 : (liftStrip2D Φ_loc p₁) 2 = (liftStrip2D Φ_loc p₂) 2 :=
      congrArg (fun x : R3 => x 2) hEq
    have hEq2D : Φ_loc (p₁ 0, p₁ 1) = Φ_loc (p₂ 0, p₂ 1) := Prod.ext h0 h1
    have h01 : (p₁ 0, p₁ 1) = (p₂ 0, p₂ 1) := hBij_Φ.injOn hp₁.1 hp₂.1 hEq2D
    exact hR3_ext (congrArg Prod.fst h01) (congrArg Prod.snd h01) h2

  have hPM_sub_KM : P_M ⊆ K_M :=
    fun _ hp => ⟨hp.1, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hInj_PM : Set.InjOn (liftStrip2D Φ_loc) P_M := hInj_KM.mono hPM_sub_KM

  have hImg_PM : (liftStrip2D Φ_loc) '' P_M = X_loc := by
    ext y
    constructor
    · rintro ⟨p, ⟨hpC, hpZ⟩, rfl⟩
      exact ⟨hBij_Φ.mapsTo hpC, hpZ⟩
    · intro ⟨hyD, hyZ⟩
      obtain ⟨u, huC, huEq⟩ := hBij_Φ.surjOn hyD
      refine ⟨BraidClosure.mkR3 u.1 u.2 (y 2), ⟨?_, hyZ⟩, ?_⟩
      · simpa only [hMk0, hMk1, Prod.mk.eta] using huC
      · unfold liftStrip2D
        simp only [hMk0, hMk1, hMk2, Prod.mk.eta]
        rw [huEq]
        exact hR3_ext rfl rfl rfl

  obtain ⟨_, F_inv, hPL_F⟩ := hPAOpen.1 P_M (liftStrip2D Φ_loc) hComp_PM hPA_PM hInj_PM
  rw [hImg_PM] at hPL_F

  let Φ_loc_inv : ℝ × ℝ → ℝ × ℝ := fun q =>
    let r := F_inv (BraidClosure.mkR3 q.1 q.2 0)
    (r 0, r 1)

  have hLeft_Φ : ∀ u ∈ C_M, Φ_loc_inv (Φ_loc u) = u := by
    intro u huC
    let w₀ : R3 := BraidClosure.mkR3 u.1 u.2 0
    have hw₀ : w₀ ∈ P_M := ⟨by simpa only [w₀, hMk0, hMk1, Prod.mk.eta] using huC,
      ⟨le_rfl, zero_le_one⟩⟩
    have hLw₀ : liftStrip2D Φ_loc w₀ = BraidClosure.mkR3 (Φ_loc u).1 (Φ_loc u).2 0 := by
      unfold liftStrip2D
      simp only [w₀, hMk0, hMk1, hMk2, Prod.mk.eta]
    have hInv := hPL_F.2.2.2.2.1 w₀ hw₀
    rw [hLw₀] at hInv
    dsimp only [Φ_loc_inv]
    rw [hInv]
    exact Prod.ext rfl rfl

  have hMaps_Φinv : ∀ q ∈ D_loc, Φ_loc_inv q ∈ C_M := by
    intro q hq
    obtain ⟨u, huC, rfl⟩ := hBij_Φ.surjOn hq
    rwa [hLeft_Φ u huC]

  have hRight_Φ : ∀ q ∈ D_loc, Φ_loc (Φ_loc_inv q) = q := by
    intro q hq
    obtain ⟨u, huC, rfl⟩ := hBij_Φ.surjOn hq
    rw [hLeft_Φ u huC]

  have hEq_Finv : Set.EqOn (liftStrip2D Φ_loc_inv) F_inv X_loc := by
    intro p hp
    let u := Φ_loc_inv (p 0, p 1)
    have huC : u ∈ C_M := hMaps_Φinv (p 0, p 1) hp.1
    have hΦu : Φ_loc u = (p 0, p 1) := hRight_Φ (p 0, p 1) hp.1
    let wp : R3 := BraidClosure.mkR3 u.1 u.2 (p 2)
    have hwp : wp ∈ P_M := ⟨by simpa only [wp, hMk0, hMk1, Prod.mk.eta] using huC, hp.2⟩
    have hLwp : liftStrip2D Φ_loc wp = p := by
      unfold liftStrip2D
      simp only [wp, hMk0, hMk1, hMk2, Prod.mk.eta]
      rw [hΦu]
      exact hR3_ext rfl rfl rfl
    have hInv := hPL_F.2.2.2.2.1 wp hwp
    rw [hLwp] at hInv
    exact hInv.symm

  have hPA_Φinv : IsPiecewiseAffineMapOn X_loc (liftStrip2D Φ_loc_inv) := by
    obtain ⟨hCont_Finv, cells_X, hPart_X, hAff_X⟩ := hPL_F.2.1
    refine ⟨hCont_Finv.congr hEq_Finv, cells_X, hPart_X, ?_⟩
    intro H hH
    obtain ⟨A, hA⟩ := hAff_X H hH
    refine ⟨A, (hEq_Finv.mono ?_).trans hA⟩
    intro x hx
    rw [hPart_X.2.2]
    exact ⟨H, hH, hx⟩

  have hPL_Φ : IsPLHomeoOn P_M X_loc (liftStrip2D Φ_loc) (liftStrip2D Φ_loc_inv) := by
    refine ⟨hPA_PM, hPA_Φinv, hPL_F.2.2.1, ?_, ?_, ?_⟩
    · intro p hp
      rw [hEq_Finv hp]
      exact hPL_F.2.2.2.1 hp
    · intro p hp
      rw [hEq_Finv (hPL_F.2.2.1 hp)]
      exact hPL_F.2.2.2.2.1 p hp
    · intro y hy
      rw [hEq_Finv hy]
      exact hPL_F.2.2.2.2.2 y hy

  have hImgInt2D :
      Φ_loc '' (C_M \ polyEdgeSet2D (parabolaPoly M)) = D_loc \ polyEdgeSet2D Q_loc := by
    ext q
    constructor
    · rintro ⟨u, ⟨huC, huNotE⟩, rfl⟩
      refine ⟨hBij_Φ.mapsTo huC, ?_⟩
      rw [← hImgEdge_Φ]
      rintro ⟨w, hwE, hwEq⟩
      exact huNotE (hBij_Φ.injOn huC (hSubEdge_CM hwE) hwEq.symm ▸ hwE)
    · rintro ⟨hqD, hqNotE⟩
      obtain ⟨u, huC, rfl⟩ := hBij_Φ.surjOn hqD
      refine ⟨u, ⟨huC, ?_⟩, rfl⟩
      intro huE
      apply hqNotE
      rw [← hImgEdge_Φ]
      exact Set.mem_image_of_mem _ huE

  have hIntImg_KM :
      (liftStrip2D Φ_loc) '' interior K_M =
        {p : R3 | (p 0, p 1) ∈ D_loc \ polyEdgeSet2D Q_loc ∧ p 2 ∈ Set.Ioo (-1 : ℝ) 2} := by
    rw [hPrismInt C_M (-1) 2, hInt_CM]
    ext y
    constructor
    · rintro ⟨p, ⟨hp2D, hpZ⟩, rfl⟩
      refine ⟨?_, hpZ⟩
      rw [← hImgInt2D]
      exact Set.mem_image_of_mem Φ_loc hp2D
    · rintro ⟨hy2D, hyZ⟩
      rw [← hImgInt2D] at hy2D
      rcases hy2D with ⟨u, hu, huEq⟩
      refine ⟨BraidClosure.mkR3 u.1 u.2 (y 2), ⟨?_, hyZ⟩, ?_⟩
      · simpa only [hMk0, hMk1, Prod.mk.eta] using hu
      · unfold liftStrip2D
        simp only [hMk0, hMk1, hMk2, Prod.mk.eta]
        rw [huEq]
        exact hR3_ext rfl rfl rfl

  exact ⟨Φ_loc, Φ_loc_inv, cells_KM,
    hComp_PM, hComp_Xloc, hComp_KM,
    hPart_KM, hPA_KM, hInj_KM,
    hPL_Φ, hBij_Φ, hLeft_Φ, hRight_Φ,
    hImgEdge_Φ, hSubEdge_CM, hIntImg_KM⟩

