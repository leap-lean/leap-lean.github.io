import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part05
import Submission.ConwayDiagram.SharedPL.Part01
import Submission.ConwayDiagram.SharedPL.Part13

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem chs_half_slab_apex_and_slope_fan : ∀ (planes : List (R3 × ℝ)) (C₂ C₂_rim C₂_sub : List (ℝ × ℝ))
      (ε₀ : ℝ) (isPos : Bool),
      jordanDisk2D C₂_rim ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
      IsCompact (jordanDisk2D C₂) →
      IsCompact (jordanDisk2D C₂_rim) →
      IsOpen (jordanInt2D C₂) →
      IsOpen (jordanInt2D C₂_rim) →
      jordanDisk2D C₂ ⊆ jordanInt2D C₂_rim →
      0 < ε₀ → ε₀ < 1 →
      HasCubeGridPlanes planes 1 1 →
      (BraidClosure.mkR3 0 0 1, ε₀) ∈ planes →
      (BraidClosure.mkR3 0 0 (-1), ε₀) ∈ planes →
      ArrPosetDiamondAndCarrierSpec planes 1 1 →
      ChsPolySubdivAndTrapSpec planes C₂ C₂_rim C₂_sub →
      ∃ (mainApex : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → R3)
        (edgeFan : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) →
                   ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) →
                   (ℝ × ℝ) → (ℝ × ℝ) → List R3),
        ChsHalfSlabApexFanSpec C₂ (chsBuildBaseT0 planes C₂ C₂_rim) isPos
          (chsBuildHalfTets planes C₂ C₂_rim ε₀ isPos) mainApex edgeFan :=
by
  have hPart1 :
      ∀ (planes : List (R3 × ℝ)) (C₂ C₂_rim : List (ℝ × ℝ)) (ε₀ : ℝ) (isPos : Bool),
        jordanDisk2D C₂_rim ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
        (jordanInt2D C₂_rim \ jordanDisk2D C₂).Nonempty →
        IsOpen (jordanInt2D C₂_rim \ jordanDisk2D C₂) →
        0 < ε₀ → ε₀ < 1 →
        HasCubeGridPlanes planes 1 1 →
        ArrPosetDiamondAndCarrierSpec planes 1 1 →
        ChsAfBaseLiftSpec planes C₂ C₂_rim ε₀ isPos := by
    classical
    intro planes C₂ C₂_rim ε₀ isPos hRim_sub hU_ne hU_open hε₀ hε₀_lt1 hGrid hArr
    let U_ann : Set (ℝ × ℝ) := jordanInt2D C₂_rim \ jordanDisk2D C₂
    let T₀ := chsBuildBaseT0 planes C₂ C₂_rim
    let chambers := chsHalfChambers planes C₂ C₂_rim ε₀ isPos
    let tets := chsBuildHalfTets planes C₂ C₂_rim ε₀ isPos
    let sgn : ℝ := if isPos then 1 else -1
    let V_half : Set R3 := {y : R3 | (y 0, y 1) ∈ U_ann ∧ 0 < sgn * (y 2) ∧ |y 2| < ε₀}
    have hsgn_sq : sgn * sgn = 1 := by
      dsimp [sgn]; cases isPos <;> norm_num
    have hsgn_abs : |sgn| = 1 := by
      dsimp [sgn]; cases isPos <;> norm_num
    have hsgn_ne : sgn ≠ 0 := by
      dsimp [sgn]; cases isPos <;> norm_num
    have hInner3 : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
      intro u v
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial]
      change v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = u 0 * v 0 + u 1 * v 1 + u 2 * v 2
      ring
    have hSign0 : ∀ (x : R3) (i : Fin planes.length),
        arrPtSign planes x i = 0 ↔
          inner ℝ (planes[i.val]'i.isLt).1 x < (planes[i.val]'i.isLt).2 := by
      intro x i
      dsimp [arrPtSign]
      split_ifs with h1 h2
      · exact ⟨fun _ => h1, fun _ => rfl⟩
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h (not_lt.mpr (le_of_eq h2.symm))⟩
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩
    have hSign1 : ∀ (x : R3) (i : Fin planes.length),
        arrPtSign planes x i = 1 ↔
          inner ℝ (planes[i.val]'i.isLt).1 x = (planes[i.val]'i.isLt).2 := by
      intro x i
      dsimp [arrPtSign]
      split_ifs with h1 h2
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h (ne_of_lt h1)⟩
      · exact ⟨fun _ => h2, fun _ => rfl⟩
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h h2⟩
    have hSign2 : ∀ (x : R3) (i : Fin planes.length),
        arrPtSign planes x i = 2 ↔
          (planes[i.val]'i.isLt).2 < inner ℝ (planes[i.val]'i.isLt).1 x := by
      intro x i
      dsimp [arrPtSign]
      split_ifs with h1 h2
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h (not_lt_of_gt h1)⟩
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h2 (ne_of_gt h)⟩
      · refine ⟨fun _ => ?_, fun _ => rfl⟩
        exact lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
    have hBaryRel : ∀ σ ∈ arrRealizable planes 1,
        arrBary planes 1 σ ∈ closedCube3 1 ∧ arrPtSign planes (arrBary planes 1 σ) = σ :=
      fun σ hσ => (hArr.2.2.2.2.2.2.2.2.2.1 σ hσ).2.2.1
    have hz0_in_planes : (BraidClosure.mkR3 0 0 1, (0 : ℝ)) ∈ planes := by
      apply hGrid.2.2.2
      unfold arrGridPlanes
      refine List.mem_flatMap.mpr ⟨⟨2, by decide⟩, List.mem_finRange _, ?_⟩
      refine List.mem_map.mpr ⟨(1 : ℝ), by simp [List.range_succ], ?_⟩
      apply Prod.ext
      · ext j; fin_cases j <;> rfl
      · norm_num
    rcases List.mem_iff_getElem.mp hz0_in_planes with ⟨idx_z0, hidx_z0, hz0_eq⟩
    let i_z0 : Fin planes.length := ⟨idx_z0, hidx_z0⟩
    have hi_z0_1 : (planes[i_z0.val]'i_z0.isLt).1 = BraidClosure.mkR3 0 0 1 := congrArg Prod.fst hz0_eq
    have hi_z0_2 : (planes[i_z0.val]'i_z0.isLt).2 = 0 := congrArg Prod.snd hz0_eq
    have hInner_z0 : ∀ x : R3, inner ℝ (planes[i_z0.val]'i_z0.isLt).1 x = x 2 := by
      intro x
      rw [hi_z0_1, hInner3]
      change (0 : ℝ) * x 0 + 0 * x 1 + 1 * x 2 = x 2
      ring
    have hConj1 : ∀ τ₃ ∈ chambers,
        0 < sgn * ((arrBary planes 1 τ₃) 2) ∧
        ∀ y ∈ arrClosedFace planes 1 τ₃, 0 ≤ sgn * (y 2) := by
      intro τ₃ hτ₃
      rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτ₃ with
        ⟨hτ₃_real, _, ⟨y₀, hy₀_rel, hy₀_V⟩⟩
      have hy₀_sgn : 0 < sgn * (y₀ 2) := hy₀_V.2.1
      have hy₀_pt : arrPtSign planes y₀ = τ₃ := hy₀_rel.2
      have hb_pt : arrPtSign planes (arrBary planes 1 τ₃) = τ₃ := (hBaryRel τ₃ hτ₃_real).2
      cases isPos
      · have hsgn_eq : sgn = -1 := rfl
        rw [hsgn_eq] at hy₀_sgn ⊢
        have hy₀_neg : y₀ 2 < 0 := by linarith
        have hτ_iz0 : τ₃ i_z0 = 0 := by
          rw [← hy₀_pt, hSign0, hInner_z0, hi_z0_2]
          exact hy₀_neg
        have hb_neg : (arrBary planes 1 τ₃) 2 < 0 := by
          have h : arrPtSign planes (arrBary planes 1 τ₃) i_z0 = 0 := by rw [hb_pt, hτ_iz0]
          rwa [hSign0, hInner_z0, hi_z0_2] at h
        refine ⟨by linarith, ?_⟩
        intro y hy
        have hy_le := (hy.2 i_z0).1 (by rw [hτ_iz0]; decide)
        rw [hInner_z0, hi_z0_2] at hy_le
        linarith
      · have hsgn_eq : sgn = 1 := rfl
        rw [hsgn_eq] at hy₀_sgn ⊢
        have hy₀_pos : 0 < y₀ 2 := by linarith
        have hτ_iz0 : τ₃ i_z0 = 2 := by
          rw [← hy₀_pt, hSign2, hInner_z0, hi_z0_2]
          exact hy₀_pos
        have hb_pos : 0 < (arrBary planes 1 τ₃) 2 := by
          have h : arrPtSign planes (arrBary planes 1 τ₃) i_z0 = 2 := by rw [hb_pt, hτ_iz0]
          rwa [hSign2, hInner_z0, hi_z0_2] at h
        refine ⟨by linarith, ?_⟩
        intro y hy
        have hy_ge := (hy.2 i_z0).2 (by rw [hτ_iz0]; decide)
        rw [hInner_z0, hi_z0_2] at hy_ge
        linarith
    have hAvoid : ∀ (L : List (R3 × ℝ)), (∀ p ∈ L, p.1 ≠ 0) →
        ∀ (c : R3) (ρ : ℝ), 0 < ρ → ∃ x ∈ Metric.ball c ρ, ∀ p ∈ L, inner ℝ p.1 x ≠ p.2 := by
      intro L
      induction L with
      | nil =>
        intro _ c ρ hρ
        exact ⟨c, Metric.mem_ball_self hρ, fun _ hp => nomatch hp⟩
      | cons p ps ih =>
        intro hne c ρ hρ
        have hp_ne : p.1 ≠ 0 := hne p List.mem_cons_self
        have hps_ne : ∀ q ∈ ps, q.1 ≠ 0 := fun q hq => hne q (List.mem_cons_of_mem _ hq)
        have hn_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp_ne
        by_cases hd : inner ℝ p.1 c = p.2
        · let t : ℝ := ρ / (3 * ‖p.1‖)
          have ht_pos : 0 < t := div_pos hρ (by positivity)
          let c' : R3 := c + t • p.1
          let ρ' : ℝ := ρ / 3
          have hρ'_pos : 0 < ρ' := by dsimp [ρ']; linarith
          obtain ⟨x, hx_ball, hx_ps⟩ := ih hps_ne c' ρ' hρ'_pos
          have hxc' : ‖x - c'‖ < ρ / 3 := by simpa [Metric.mem_ball, dist_eq_norm, ρ'] using hx_ball
          have hx_c : x ∈ Metric.ball c ρ := by
            rw [Metric.mem_ball, dist_eq_norm]
            have hsplit : x - c = (x - c') + t • p.1 := by dsimp [c']; abel
            rw [hsplit]
            have htri := norm_add_le (x - c') (t • p.1)
            have htn : ‖t • p.1‖ = ρ / 3 := by
              rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
              dsimp [t]
              field_simp [ne_of_gt hn_pos]
            linarith
          refine ⟨x, hx_c, ?_⟩
          intro q hq
          rcases List.mem_cons.mp hq with hqp | hq_ps
          · rw [hqp]
            intro h_eq
            have hdiff : inner ℝ p.1 (c' - x) = (ρ / 3) * ‖p.1‖ := by
              dsimp [c']
              rw [inner_sub_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
                hd, h_eq]
              dsimp [t]
              field_simp [ne_of_gt hn_pos]
              ring
            have hcs := abs_real_inner_le_norm p.1 (c' - x)
            rw [hdiff, abs_of_pos (mul_pos hρ'_pos hn_pos), norm_sub_rev] at hcs
            dsimp only [ρ'] at hcs
            nlinarith
          · exact hx_ps q hq_ps
        · have hd_abs : 0 < |inner ℝ p.1 c - p.2| := abs_pos.mpr (sub_ne_zero.mpr hd)
          let ρ' : ℝ := min ρ (|inner ℝ p.1 c - p.2| / (2 * ‖p.1‖))
          have hρ'_pos : 0 < ρ' := lt_min hρ (div_pos hd_abs (by positivity))
          obtain ⟨x, hx_ball, hx_ps⟩ := ih hps_ne c ρ' hρ'_pos
          have hxc : ‖x - c‖ < ρ' := by simpa [Metric.mem_ball, dist_eq_norm] using hx_ball
          refine ⟨x, Metric.ball_subset_ball (min_le_left _ _) hx_ball, ?_⟩
          intro q hq
          rcases List.mem_cons.mp hq with hqp | hq_ps
          · rw [hqp]
            intro h_eq
            have hdiff : inner ℝ p.1 (x - c) = -(inner ℝ p.1 c - p.2) := by
              rw [inner_sub_right, h_eq]; ring
            have hcs := abs_real_inner_le_norm p.1 (x - c)
            rw [hdiff, abs_neg] at hcs
            have hxc2 : ‖x - c‖ < |inner ℝ p.1 c - p.2| / (2 * ‖p.1‖) :=
              lt_of_lt_of_le hxc (min_le_right _ _)
            have hmul : ‖p.1‖ * ‖x - c‖ < |inner ℝ p.1 c - p.2| / 2 := by
              have := mul_lt_mul_of_pos_left hxc2 hn_pos
              field_simp [ne_of_gt hn_pos] at this
              linarith
            linarith
          · exact hx_ps q hq_ps
    have hCh_ne : chambers.Nonempty := by
      obtain ⟨q₀, hq₀⟩ := hU_ne
      have hq₀_sq : |q₀.1| < 1 ∧ |q₀.2| < 1 := hRim_sub (Or.inr hq₀.1)
      have hCont : ∀ i : Fin 3, Continuous (fun y : R3 => y i) :=
        fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
      let O : Set R3 :=
        ((fun y : R3 => (y 0, y 1)) ⁻¹' U_ann) ∩
        {y : R3 | 0 < sgn * (y 2)} ∩
        {y : R3 | |y 2| < ε₀} ∩
        (⋂ i : Fin 3, {y : R3 | |y i| < 1})
      have hOpen_O : IsOpen O := by
        refine (((hU_open.preimage ((hCont 0).prodMk (hCont 1))).inter
          (isOpen_lt continuous_const (continuous_const.mul (hCont 2)))).inter
          (isOpen_lt (hCont 2).abs continuous_const)).inter
          (isOpen_iInter_of_finite fun i => isOpen_lt (hCont i).abs continuous_const)
      let y₀ : R3 := mkCubePt q₀ (sgn * (ε₀ / 2))
      have hy₀_O : y₀ ∈ O := by
        refine ⟨⟨⟨hq₀, ?_⟩, ?_⟩, ?_⟩
        · change 0 < sgn * (sgn * (ε₀ / 2))
          rw [← mul_assoc, hsgn_sq, one_mul]
          linarith
        · change |sgn * (ε₀ / 2)| < ε₀
          rw [abs_mul, hsgn_abs, one_mul, abs_of_pos (by linarith)]
          linarith
        · rw [Set.mem_iInter]
          intro i
          fin_cases i
          · exact hq₀_sq.1
          · exact hq₀_sq.2
          · change |sgn * (ε₀ / 2)| < 1
            rw [abs_mul, hsgn_abs, one_mul, abs_of_pos (by linarith)]
            linarith
      obtain ⟨r₀, hr₀, hBall_O⟩ := Metric.isOpen_iff.mp hOpen_O y₀ hy₀_O
      obtain ⟨y_star, hy_ball, hy_av⟩ := hAvoid planes hGrid.2.2.1 y₀ r₀ hr₀
      have hy_O : y_star ∈ O := hBall_O hy_ball
      have hy_cube : y_star ∈ closedCube3 1 := by
        intro i
        exact le_of_lt (Set.mem_iInter.mp hy_O.2 i)
      have hy_V : y_star ∈ V_half := ⟨hy_O.1.1.1, hy_O.1.1.2, hy_O.1.2⟩
      let τ_star := arrPtSign planes y_star
      have hτ_real : τ_star ∈ arrRealizable planes 1 := (hArr.2.2.2.1 y_star hy_cube).1
      have hy_rel : y_star ∈ arrRelInt planes 1 τ_star := (hArr.2.2.2.1 y_star hy_cube).2
      have hτ_ne1 : ∀ i : Fin planes.length, τ_star i ≠ 1 := by
        intro i h1
        have heq := (hSign1 y_star i).mp h1
        exact hy_av (planes[i.val]'i.isLt) (List.getElem_mem _) heq
      have hDir_top : arrDirSubmod planes τ_star = ⊤ := by
        ext v
        simp only [Submodule.mem_top, iff_true]
        intro i hi
        exact absurd hi (hτ_ne1 i)
      have hRank3 : arrRank planes τ_star = 3 := by
        dsimp [arrRank]
        rw [hDir_top]
        exact (Submodule.topEquiv.finrank_eq).trans
          (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
      exact ⟨τ_star, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨hτ_real, hRank3, ⟨y_star, hy_rel, hy_V⟩⟩⟩
    have hCh_sub : ∀ τ ∈ chambers, τ ∈ arrRealizable planes 1 ∧ arrRank planes τ = 3 := by
      intro τ hτ
      rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτ with ⟨h1, h2, _⟩
      exact ⟨h1, h2⟩
    let K := arrBuildCombMan3 planes 1 chambers
    let Φ := arrVertOf planes 1 chambers
    have hC21 := hArr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 chambers hCh_ne hCh_sub
    have hAct_iff := hC21.1
    have hInj_Φ := hC21.2.1
    have hImg_Φ := hC21.2.2.1
    have hPos_Φ := hC21.2.2.2.1
    have hNodup_tets := hC21.2.2.2.2.2.1
    have hTetFlag := hC21.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hInj_pos : Function.Injective K.pos := by
      intro u v huv
      have hu_act := (hPos_Φ u).1
      have hv_act := (hPos_Φ v).1
      have hu_real : Φ u ∈ arrRealizable planes 1 := (hAct_iff (Φ u)).mp hu_act |>.1
      have hv_real : Φ v ∈ arrRealizable planes 1 := (hAct_iff (Φ v)).mp hv_act |>.1
      have hb_eq : arrBary planes 1 (Φ u) = arrBary planes 1 (Φ v) := by
        rw [← (hPos_Φ u).2, ← (hPos_Φ v).2, huv]
      have hΦ_eq : Φ u = Φ v := by
        rw [← (hBaryRel (Φ u) hu_real).2, ← (hBaryRel (Φ v) hv_real).2, hb_eq]
      exact hInj_Φ hΦ_eq
    have hTetVertImg : ∀ t : Fin K.n × Fin K.n × Fin K.n × Fin K.n,
        tetVertSet3 (K.pos t.1, K.pos t.2.1, K.pos t.2.2.1, K.pos t.2.2.2) =
          K.pos '' (tetFinset t : Set (Fin K.n)) := by
      intro t
      ext x
      simp [tetVertSet3, tetFinset]
    have hConj2 : ∀ T₁ ∈ tets, ∀ T₂ ∈ tets, tetVertSet3 T₁ = tetVertSet3 T₂ → T₁ = T₂ := by
      intro T₁ hT₁ T₂ hT₂ hEq
      rcases List.mem_map.mp hT₁ with ⟨t₁, ht₁, rfl⟩
      rcases List.mem_map.mp hT₂ with ⟨t₂, ht₂, rfl⟩
      rw [hTetVertImg t₁, hTetVertImg t₂] at hEq
      have hSetEq : (tetFinset t₁ : Set (Fin K.n)) = (tetFinset t₂ : Set (Fin K.n)) :=
        (Set.image_injective.mpr hInj_pos) hEq
      have hFinEq : tetFinset t₁ = tetFinset t₂ := Finset.coe_inj.mp hSetEq
      rcases List.mem_iff_getElem.mp ht₁ with ⟨a, ha, rfl⟩
      rcases List.mem_iff_getElem.mp ht₂ with ⟨b, hb, rfl⟩
      have ha' : a < (K.tets.map tetFinset).length := by simpa using ha
      have hb' : b < (K.tets.map tetFinset).length := by simpa using hb
      have hGetEq : (K.tets.map tetFinset)[a]'ha' = (K.tets.map tetFinset)[b]'hb' := by
        simpa using hFinEq
      have hab : a = b := (hNodup_tets.getElem_inj_iff).mp hGetEq
      subst hab
      rfl
    have hConj3 : ∀ F ∈ arrFlags planes 1 chambers,
        ∃ T ∈ tets,
          tetVertSet3 T =
            {arrBary planes 1 F.1, arrBary planes 1 F.2.1,
             arrBary planes 1 F.2.2.1, arrBary planes 1 F.2.2.2} := by
      intro F hF
      have hF_spec : IsArrFlag4 planes 1 chambers F :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF |>.2
      rcases hF_spec with ⟨hF0_r, hF1_r, hF2_r, hF3_c, hr0, hr1, hr2, hr3, hle01, hle12, hle23⟩
      have hF3_r : F.2.2.2 ∈ arrRealizable planes 1 := (hCh_sub _ hF3_c).1
      have hle13 : arrSignLe F.2.1 F.2.2.2 := hArr.2.1 _ _ _ hle12 hle23
      have hle03 : arrSignLe F.1 F.2.2.2 := hArr.2.1 _ _ _ hle01 hle13
      have hle33 : arrSignLe F.2.2.2 F.2.2.2 := hArr.1 _
      have h0_act : F.1 ∈ Finset.univ.image Φ := by
        rw [hImg_Φ, hAct_iff]; exact ⟨hF0_r, F.2.2.2, hF3_c, hle03⟩
      have h1_act : F.2.1 ∈ Finset.univ.image Φ := by
        rw [hImg_Φ, hAct_iff]; exact ⟨hF1_r, F.2.2.2, hF3_c, hle13⟩
      have h2_act : F.2.2.1 ∈ Finset.univ.image Φ := by
        rw [hImg_Φ, hAct_iff]; exact ⟨hF2_r, F.2.2.2, hF3_c, hle23⟩
      have h3_act : F.2.2.2 ∈ Finset.univ.image Φ := by
        rw [hImg_Φ, hAct_iff]; exact ⟨hF3_r, F.2.2.2, hF3_c, hle33⟩
      rcases Finset.mem_image.mp h0_act with ⟨v₀, _, hv₀⟩
      rcases Finset.mem_image.mp h1_act with ⟨v₁, _, hv₁⟩
      rcases Finset.mem_image.mp h2_act with ⟨v₂, _, hv₂⟩
      rcases Finset.mem_image.mp h3_act with ⟨v₃, _, hv₃⟩
      have hv01 : v₀ ≠ v₁ := fun h => by
        have := congrArg (arrRank planes ∘ Φ) h; dsimp at this; rw [hv₀, hv₁, hr0, hr1] at this; omega
      have hv02 : v₀ ≠ v₂ := fun h => by
        have := congrArg (arrRank planes ∘ Φ) h; dsimp at this; rw [hv₀, hv₂, hr0, hr2] at this; omega
      have hv03 : v₀ ≠ v₃ := fun h => by
        have := congrArg (arrRank planes ∘ Φ) h; dsimp at this; rw [hv₀, hv₃, hr0, hr3] at this; omega
      have hv12 : v₁ ≠ v₂ := fun h => by
        have := congrArg (arrRank planes ∘ Φ) h; dsimp at this; rw [hv₁, hv₂, hr1, hr2] at this; omega
      have hv13 : v₁ ≠ v₃ := fun h => by
        have := congrArg (arrRank planes ∘ Φ) h; dsimp at this; rw [hv₁, hv₃, hr1, hr3] at this; omega
      have hv23 : v₂ ≠ v₃ := fun h => by
        have := congrArg (arrRank planes ∘ Φ) h; dsimp at this; rw [hv₂, hv₃, hr2, hr3] at this; omega
      let s : Finset (Fin K.n) := {v₀, v₁, v₂, v₃}
      have hs_card : s.card = 4 := by
        dsimp [s]
        rw [Finset.card_insert_of_notMem (by simp [hv01, hv02, hv03]),
            Finset.card_insert_of_notMem (by simp [hv12, hv13]),
            Finset.card_insert_of_notMem (by simp [hv23]),
            Finset.card_singleton]
      have hs_img : s.image Φ = {F.1, F.2.1, F.2.2.1, F.2.2.2} := by
        dsimp [s]
        simp [hv₀, hv₁, hv₂, hv₃]
      have hs_mem : s ∈ K.tets.map tetFinset :=
        (hTetFlag s).mpr ⟨hs_card, F, hF, hs_img⟩
      rcases List.mem_map.mp hs_mem with ⟨t, ht, ht_eq⟩
      refine ⟨(K.pos t.1, K.pos t.2.1, K.pos t.2.2.1, K.pos t.2.2.2),
        List.mem_map.mpr ⟨t, ht, rfl⟩, ?_⟩
      rw [hTetVertImg t, ht_eq]
      dsimp only [s]
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
      dsimp only [K]
      dsimp only [Φ] at hv₀ hv₁ hv₂ hv₃
      rw [(hPos_Φ v₀).2, (hPos_Φ v₁).2, (hPos_Φ v₂).2, (hPos_Φ v₃).2, hv₀, hv₁, hv₂, hv₃]
    have hConj4 : ∀ T ∈ tets,
        ∃ F ∈ arrFlags planes 1 chambers,
          tetVertSet3 T =
            {arrBary planes 1 F.1, arrBary planes 1 F.2.1,
             arrBary planes 1 F.2.2.1, arrBary planes 1 F.2.2.2} := by
      intro T hT
      rcases List.mem_map.mp hT with ⟨t, ht, rfl⟩
      have hs_mem : tetFinset t ∈ K.tets.map tetFinset := List.mem_map.mpr ⟨t, ht, rfl⟩
      obtain ⟨_, F, hF, hs_img⟩ := (hTetFlag (tetFinset t)).mp hs_mem
      refine ⟨F, hF, ?_⟩
      rw [hTetVertImg t]
      have hPosEq : K.pos = (arrBary planes 1) ∘ Φ := funext fun v => (hPos_Φ v).2
      rw [hPosEq, Set.image_comp, ← Finset.coe_image, hs_img]
      simp
    have hConj5 : ∀ Δ ∈ T₀,
        ∃ f ∈ chsBaseFlags2 planes C₂ C₂_rim,
          Δ = chsMkTri2 planes f ∧
          chsAfTriFace2 planes Δ = f.2.2 ∧
          (arrBary planes 1 f.1) 2 = 0 ∧
          (arrBary planes 1 f.2.1) 2 = 0 ∧
          ({mkCubePt Δ.1 0, mkCubePt Δ.2.1 0, mkCubePt Δ.2.2 0} : Set R3) =
            {arrBary planes 1 f.1, arrBary planes 1 f.2.1, arrBary planes 1 f.2.2} := by
      intro Δ hΔ
      rcases List.mem_map.mp hΔ with ⟨f, hf_list, hΔ_eq⟩
      have hf : f ∈ chsBaseFlags2 planes C₂ C₂_rim := Finset.mem_toList.mp hf_list
      have hf_spec : IsChsBaseFlag2 planes C₂ C₂_rim f :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf |>.2
      rcases hf_spec with ⟨hf0_r, hf1_r, hf2_base, hr0, hr1, hle01, hle12⟩
      rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf2_base with
        ⟨hf2_r, hr2, hb2_z0, _⟩
      have hf2_iz0 : f.2.2 i_z0 = 1 := by
        rw [← (hBaryRel f.2.2 hf2_r).2, hSign1, hInner_z0, hi_z0_2]
        exact hb2_z0
      have hf1_iz0 : f.2.1 i_z0 = 1 := by
        rcases hle12 i_z0 with h | h
        · rw [h, hf2_iz0]
        · exact h
      have hf0_iz0 : f.1 i_z0 = 1 := by
        rcases hle01 i_z0 with h | h
        · rw [h, hf1_iz0]
        · exact h
      have hb1_z0 : (arrBary planes 1 f.2.1) 2 = 0 := by
        have h : arrPtSign planes (arrBary planes 1 f.2.1) i_z0 = 1 := by
          rw [(hBaryRel f.2.1 hf1_r).2, hf1_iz0]
        rwa [hSign1, hInner_z0, hi_z0_2] at h
      have hb0_z0 : (arrBary planes 1 f.1) 2 = 0 := by
        have h : arrPtSign planes (arrBary planes 1 f.1) i_z0 = 1 := by
          rw [(hBaryRel f.1 hf0_r).2, hf0_iz0]
        rwa [hSign1, hInner_z0, hi_z0_2] at h
      have hMkB0 : mkCubePt ((arrBary planes 1 f.1) 0, (arrBary planes 1 f.1) 1) 0 =
          arrBary planes 1 f.1 := by
        ext j; fin_cases j
        · rfl
        · rfl
        · exact hb0_z0.symm
      have hMkB1 : mkCubePt ((arrBary planes 1 f.2.1) 0, (arrBary planes 1 f.2.1) 1) 0 =
          arrBary planes 1 f.2.1 := by
        ext j; fin_cases j
        · rfl
        · rfl
        · exact hb1_z0.symm
      have hMkB2 : mkCubePt ((arrBary planes 1 f.2.2) 0, (arrBary planes 1 f.2.2) 1) 0 =
          arrBary planes 1 f.2.2 := by
        ext j; fin_cases j
        · rfl
        · rfl
        · exact hb2_z0.symm
      refine ⟨f, hf, hΔ_eq.symm, ?_, hb0_z0, hb1_z0, ?_⟩
      · rw [← hΔ_eq]
        dsimp only [chsMkTri2]
        split_ifs with hdet
        · dsimp only [chsAfTriFace2]
          rw [hMkB1, hMkB2, (hBaryRel f.2.1 hf1_r).2, (hBaryRel f.2.2 hf2_r).2]
          have hnot2 : ¬ (arrRank planes f.2.1 = 2) := by omega
          rw [if_neg (fun hd => hnot2 (@of_decide_eq_true _ (Classical.propDecidable _) hd))]
        · dsimp only [chsAfTriFace2]
          rw [hMkB2, (hBaryRel f.2.2 hf2_r).2]
          rw [if_pos (@decide_eq_true _ (Classical.propDecidable _) hr2)]
      · rw [← hΔ_eq]
        dsimp only [chsMkTri2]
        split_ifs with hdet
        · dsimp only
          rw [hMkB0, hMkB1, hMkB2]
        · dsimp only
          rw [hMkB0, hMkB1, hMkB2]
          ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hConj6 : ∀ τ₂ ∈ chsBaseFaces2 planes C₂ C₂_rim,
        (∀ i : Fin planes.length, τ₂ i = 1 →
          (planes[i.val]'i.isLt).1 0 = 0 ∧
          (planes[i.val]'i.isLt).1 1 = 0 ∧
          sgn * ((planes[i.val]'i.isLt).1 2) ≠ 0) ∧
        chsAfLiftChamber planes isPos τ₂ ∈ chambers ∧
        arrSignLe τ₂ (chsAfLiftChamber planes isPos τ₂) ∧
        (∀ σ₃ ∈ chambers, arrSignLe τ₂ σ₃ → σ₃ = chsAfLiftChamber planes isPos τ₂) := by
      let H_z : Submodule ℝ R3 := {
        carrier := {v : R3 | v 2 = 0}
        add_mem' := fun {a b} ha hb => by
          change a 2 + b 2 = 0
          have ha' : a 2 = 0 := ha
          have hb' : b 2 = 0 := hb
          rw [ha', hb', add_zero]
        zero_mem' := rfl
        smul_mem' := fun r {a} ha => by
          change r * a 2 = 0
          have ha' : a 2 = 0 := ha
          rw [ha', mul_zero]
      }
      let e2 : ↥H_z ≃ₗ[ℝ] (ℝ × ℝ) := {
        toFun := fun v => (v.1 0, v.1 1)
        invFun := fun p => ⟨BraidClosure.mkR3 p.1 p.2 0, rfl⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
          ext j; fin_cases j
          · rfl
          · rfl
          · exact hv.symm)
        right_inv := fun p => by ext <;> rfl
        map_add' := fun a b => by ext <;> rfl
        map_smul' := fun r a => by ext <;> rfl
      }
      have hFinHz : Module.finrank ℝ ↥H_z = 2 := by
        rw [e2.finrank_eq, Module.finrank_prod, Module.finrank_self]
      intro τ₂ hτ₂
      rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτ₂ with
        ⟨hτ₂_r, hr2, hb2_z0, hb2_U⟩
      have hτ₂_iz0 : τ₂ i_z0 = 1 := by
        rw [← (hBaryRel τ₂ hτ₂_r).2, hSign1, hInner_z0, hi_z0_2]
        exact hb2_z0
      have hSub_Hz : arrDirSubmod planes τ₂ ≤ H_z := by
        intro v hv
        have h := hv i_z0 hτ₂_iz0
        rwa [hInner_z0] at h
      have hDir_eq : arrDirSubmod planes τ₂ = H_z := by
        refine Submodule.eq_of_le_of_finrank_eq hSub_Hz ?_
        change arrRank planes τ₂ = Module.finrank ℝ ↥H_z
        rw [hr2, hFinHz]
      have hNorms : ∀ i : Fin planes.length, τ₂ i = 1 →
          (planes[i.val]'i.isLt).1 0 = 0 ∧
          (planes[i.val]'i.isLt).1 1 = 0 ∧
          sgn * ((planes[i.val]'i.isLt).1 2) ≠ 0 := by
        intro i hi1
        have he0_mem : BraidClosure.mkR3 1 0 0 ∈ arrDirSubmod planes τ₂ := by
          rw [hDir_eq]; rfl
        have he1_mem : BraidClosure.mkR3 0 1 0 ∈ arrDirSubmod planes τ₂ := by
          rw [hDir_eq]; rfl
        have hn0 : (planes[i.val]'i.isLt).1 0 = 0 := by
          have h := he0_mem i hi1
          rw [hInner3] at h
          change (planes[i.val]'i.isLt).1 0 * 1 + (planes[i.val]'i.isLt).1 1 * 0 +
            (planes[i.val]'i.isLt).1 2 * 0 = 0 at h
          linarith
        have hn1 : (planes[i.val]'i.isLt).1 1 = 0 := by
          have h := he1_mem i hi1
          rw [hInner3] at h
          change (planes[i.val]'i.isLt).1 0 * 0 + (planes[i.val]'i.isLt).1 1 * 1 +
            (planes[i.val]'i.isLt).1 2 * 0 = 0 at h
          linarith
        have hne0 : (planes[i.val]'i.isLt).1 ≠ 0 := hGrid.2.2.1 _ (List.getElem_mem _)
        have hn2 : (planes[i.val]'i.isLt).1 2 ≠ 0 := by
          intro hz
          apply hne0
          ext j; fin_cases j
          · exact hn0
          · exact hn1
          · exact hz
        exact ⟨hn0, hn1, mul_ne_zero hsgn_ne hn2⟩
      let b₂ := arrBary planes 1 τ₂
      have hb2_sq : |b₂ 0| < 1 ∧ |b₂ 1| < 1 := hRim_sub (Or.inr hb2_U.1)
      have hb2_open : b₂ ∈ openCube3 1 := by
        intro j; fin_cases j
        · exact hb2_sq.1
        · exact hb2_sq.2
        · change |b₂ 2| < 1; rw [hb2_z0, abs_zero]; norm_num
      have hb2_rel : b₂ ∈ arrRelInt planes 1 τ₂ := (hArr.2.2.2.2.2.2.2.2.2.1 τ₂ hτ₂_r).2.2.1
      obtain ⟨ε_b2, hε_b2, hC9_ball, _⟩ := hArr.2.2.2.2.2.2.2.2.1 τ₂ hτ₂_r b₂ hb2_rel
      let δ : ℝ := min ε_b2 ε₀ / 2
      have hδ_pos : 0 < δ := by
        dsimp [δ]; exact div_pos (lt_min hε_b2 hε₀) (by norm_num)
      have hδ_lt_εb2 : δ < ε_b2 := by
        have : min ε_b2 ε₀ ≤ ε_b2 := min_le_left _ _
        dsimp [δ]; linarith
      have hδ_lt_ε0 : δ < ε₀ := by
        have : min ε_b2 ε₀ ≤ ε₀ := min_le_right _ _
        dsimp [δ]; linarith
      let e_z : R3 := BraidClosure.mkR3 0 0 sgn
      have he_z_norm : ‖e_z‖ = 1 := by
        have hsq : ‖e_z‖ ^ 2 = ∑ j : Fin 3, ‖e_z.ofLp j‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) e_z
        rw [Fin.sum_univ_three] at hsq
        have h0 : ‖e_z.ofLp 0‖ ^ 2 = 0 := by change |(0 : ℝ)| ^ 2 = 0; norm_num
        have h1 : ‖e_z.ofLp 1‖ ^ 2 = 0 := by change |(0 : ℝ)| ^ 2 = 0; norm_num
        have h2 : ‖e_z.ofLp 2‖ ^ 2 = 1 := by change |sgn| ^ 2 = 1; rw [hsgn_abs]; norm_num
        rw [h0, h1, h2] at hsq
        nlinarith [norm_nonneg e_z]
      let y_pos : R3 := b₂ + δ • e_z
      let y_neg : R3 := b₂ - δ • e_z
      have hy_pos_cube : y_pos ∈ closedCube3 1 := by
        intro j; fin_cases j
        · change |b₂ 0 + δ * 0| ≤ 1; rw [mul_zero, add_zero]; exact le_of_lt hb2_sq.1
        · change |b₂ 1 + δ * 0| ≤ 1; rw [mul_zero, add_zero]; exact le_of_lt hb2_sq.2
        · change |b₂ 2 + δ * sgn| ≤ 1
          rw [hb2_z0, zero_add, abs_mul, abs_of_pos hδ_pos, hsgn_abs, mul_one]
          linarith
      have hy_neg_cube : y_neg ∈ closedCube3 1 := by
        intro j; fin_cases j
        · change |b₂ 0 - δ * 0| ≤ 1; rw [mul_zero, sub_zero]; exact le_of_lt hb2_sq.1
        · change |b₂ 1 - δ * 0| ≤ 1; rw [mul_zero, sub_zero]; exact le_of_lt hb2_sq.2
        · change |b₂ 2 - δ * sgn| ≤ 1
          rw [hb2_z0, zero_sub, abs_neg, abs_mul, abs_of_pos hδ_pos, hsgn_abs, mul_one]
          linarith
      have hy_pos_ball : y_pos ∈ Metric.ball b₂ ε_b2 := by
        rw [Metric.mem_ball, dist_eq_norm]
        have : y_pos - b₂ = δ • e_z := by dsimp [y_pos]; abel
        rw [this, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos), he_z_norm, mul_one]
        exact hδ_lt_εb2
      have hy_neg_ball : y_neg ∈ Metric.ball b₂ ε_b2 := by
        rw [Metric.mem_ball, dist_eq_norm]
        have : y_neg - b₂ = (-δ) • e_z := by dsimp [y_neg]; ext j; simp [PiLp.smul_apply]
        rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos, he_z_norm, mul_one]
        exact hδ_lt_εb2
      have hle_pos : arrSignLe τ₂ (arrPtSign planes y_pos) :=
        hC9_ball y_pos ⟨hy_pos_ball, hy_pos_cube⟩
      have hle_neg : arrSignLe τ₂ (arrPtSign planes y_neg) :=
        hC9_ball y_neg ⟨hy_neg_ball, hy_neg_cube⟩
      have hPt_pos_eq : arrPtSign planes y_pos = chsAfLiftChamber planes isPos τ₂ := by
        funext i
        by_cases hi1 : τ₂ i = 1
        · obtain ⟨hn0, hn1, hns_ne⟩ := hNorms i hi1
          have hb2_eq : inner ℝ (planes[i.val]'i.isLt).1 b₂ = (planes[i.val]'i.isLt).2 := by
            rw [← hSign1, (hBaryRel τ₂ hτ₂_r).2]; exact hi1
          have hval_pos : inner ℝ (planes[i.val]'i.isLt).1 y_pos =
              (planes[i.val]'i.isLt).2 + δ * (sgn * ((planes[i.val]'i.isLt).1 2)) := by
            dsimp [y_pos]
            rw [inner_add_right, hb2_eq, inner_smul_right, hInner3]
            change (planes[i.val]'i.isLt).2 + δ * ((planes[i.val]'i.isLt).1 0 * 0 +
              (planes[i.val]'i.isLt).1 1 * 0 + (planes[i.val]'i.isLt).1 2 * sgn) = _
            ring
          dsimp [chsAfLiftChamber]
          rw [if_pos hi1]
          by_cases hneg : sgn * ((planes[i.val]'i.isLt).1 2) < 0
          · rw [if_pos (@decide_eq_true _ _ hneg)]
            rw [hSign0, hval_pos]
            nlinarith
          · rw [if_neg (fun hd => hneg (@of_decide_eq_true _ _ hd))]
            have hpos : 0 < sgn * ((planes[i.val]'i.isLt).1 2) :=
              lt_of_le_of_ne (not_lt.mp hneg) hns_ne.symm
            rw [hSign2, hval_pos]
            nlinarith
        · dsimp [chsAfLiftChamber]
          rw [if_neg hi1]
          rcases hle_pos i with h | h
          · exact h.symm
          · exact absurd h hi1
      let σ_pos := chsAfLiftChamber planes isPos τ₂
      have hσ_pos_real : σ_pos ∈ arrRealizable planes 1 := by
        dsimp [σ_pos]; rw [← hPt_pos_eq]; exact (hArr.2.2.2.1 y_pos hy_pos_cube).1
      have hy_pos_rel : y_pos ∈ arrRelInt planes 1 σ_pos := by
        dsimp [σ_pos]; rw [← hPt_pos_eq]; exact (hArr.2.2.2.1 y_pos hy_pos_cube).2
      have hσ_pos_ne1 : ∀ i : Fin planes.length, σ_pos i ≠ 1 := by
        intro i
        dsimp [σ_pos, chsAfLiftChamber]
        by_cases hi1 : τ₂ i = 1
        · rw [if_pos hi1]
          split_ifs <;> decide
        · rw [if_neg hi1]; exact hi1
      have hσ_pos_rk3 : arrRank planes σ_pos = 3 := by
        have htop : arrDirSubmod planes σ_pos = ⊤ := by
          ext v; simp only [Submodule.mem_top, iff_true]
          intro i hi; exact absurd hi (hσ_pos_ne1 i)
        dsimp [arrRank]; rw [htop]
        exact (Submodule.topEquiv.finrank_eq).trans
          (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
      have hy_pos_V : y_pos ∈ V_half := by
        refine ⟨?_, ?_, ?_⟩
        · have h0 : y_pos 0 = b₂ 0 := by change b₂ 0 + δ * 0 = b₂ 0; ring
          have h1 : y_pos 1 = b₂ 1 := by change b₂ 1 + δ * 0 = b₂ 1; ring
          rw [h0, h1]; exact hb2_U
        · have h2 : y_pos 2 = δ * sgn := by change b₂ 2 + δ * sgn = δ * sgn; rw [hb2_z0, zero_add]
          rw [h2, show sgn * (δ * sgn) = δ * (sgn * sgn) by ring, hsgn_sq, mul_one]
          exact hδ_pos
        · have h2 : y_pos 2 = δ * sgn := by change b₂ 2 + δ * sgn = δ * sgn; rw [hb2_z0, zero_add]
          rw [h2, abs_mul, abs_of_pos hδ_pos, hsgn_abs, mul_one]
          exact hδ_lt_ε0
      have hσ_pos_ch : σ_pos ∈ chambers :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨hσ_pos_real, hσ_pos_rk3, ⟨y_pos, hy_pos_rel, hy_pos_V⟩⟩
      have hle_lift : arrSignLe τ₂ σ_pos := by
        dsimp [σ_pos]; rw [← hPt_pos_eq]; exact hle_pos
      let σ_neg := arrPtSign planes y_neg
      have hσ_neg_real : σ_neg ∈ arrRealizable planes 1 := (hArr.2.2.2.1 y_neg hy_neg_cube).1
      have hσ_neg_ne1 : ∀ i : Fin planes.length, σ_neg i ≠ 1 := by
        intro i
        by_cases hi1 : τ₂ i = 1
        · obtain ⟨_, _, hns_ne⟩ := hNorms i hi1
          have hb2_eq : inner ℝ (planes[i.val]'i.isLt).1 b₂ = (planes[i.val]'i.isLt).2 := by
            rw [← hSign1, (hBaryRel τ₂ hτ₂_r).2]; exact hi1
          have hval_neg : inner ℝ (planes[i.val]'i.isLt).1 y_neg =
              (planes[i.val]'i.isLt).2 - δ * (sgn * ((planes[i.val]'i.isLt).1 2)) := by
            dsimp [y_neg]
            rw [inner_sub_right, hb2_eq, inner_smul_right, hInner3]
            change (planes[i.val]'i.isLt).2 - δ * ((planes[i.val]'i.isLt).1 0 * 0 +
              (planes[i.val]'i.isLt).1 1 * 0 + (planes[i.val]'i.isLt).1 2 * sgn) = _
            ring
          intro h_eq1
          have heq := (hSign1 y_neg i).mp h_eq1
          rw [hval_neg] at heq
          have hmul0 : δ * (sgn * ((planes[i.val]'i.isLt).1 2)) = 0 := by linarith
          exact (mul_ne_zero (ne_of_gt hδ_pos) hns_ne) hmul0
        · rcases hle_neg i with h | h
          · dsimp [σ_neg]; rw [← h]; exact hi1
          · exact absurd h hi1
      have hσ_neg_rk3 : arrRank planes σ_neg = 3 := by
        have htop : arrDirSubmod planes σ_neg = ⊤ := by
          ext v; simp only [Submodule.mem_top, iff_true]
          intro i hi; exact absurd hi (hσ_neg_ne1 i)
        dsimp [arrRank]; rw [htop]
        exact (Submodule.topEquiv.finrank_eq).trans
          (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
      have hy_neg_z : sgn * (y_neg 2) = -δ := by
        have h2 : y_neg 2 = -(δ * sgn) := by change b₂ 2 - δ * sgn = -(δ * sgn); rw [hb2_z0, zero_sub]
        rw [h2, show sgn * -(δ * sgn) = -δ * (sgn * sgn) by ring, hsgn_sq, mul_one]
      have hσ_neg_not_ch : σ_neg ∉ chambers := by
        intro hmem
        rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hmem with
          ⟨_, _, ⟨z, hz_rel, hz_V⟩⟩
        have hz_pt : arrPtSign planes z = σ_neg := hz_rel.2
        have hz_pos : 0 < sgn * (z 2) := hz_V.2.1
        cases isPos
        · have hsgn_eq : sgn = -1 := rfl
          rw [hsgn_eq] at hz_pos hy_neg_z
          have hz2 : z 2 < 0 := by linarith
          have hy2 : 0 < y_neg 2 := by linarith
          have h1 : σ_neg i_z0 = 0 := by rw [← hz_pt, hSign0, hInner_z0, hi_z0_2]; exact hz2
          have h2 : σ_neg i_z0 = 2 := by dsimp [σ_neg]; rw [hSign2, hInner_z0, hi_z0_2]; exact hy2
          rw [h1] at h2; exact absurd h2 (by decide)
        · have hsgn_eq : sgn = 1 := rfl
          rw [hsgn_eq] at hz_pos hy_neg_z
          have hz2 : 0 < z 2 := by linarith
          have hy2 : y_neg 2 < 0 := by linarith
          have h1 : σ_neg i_z0 = 2 := by rw [← hz_pt, hSign2, hInner_z0, hi_z0_2]; exact hz2
          have h2 : σ_neg i_z0 = 0 := by dsimp [σ_neg]; rw [hSign0, hInner_z0, hi_z0_2]; exact hy2
          rw [h1] at h2; exact absurd h2 (by decide)
      have hpos_ne_neg : σ_pos ≠ σ_neg := fun h => hσ_neg_not_ch (h ▸ hσ_pos_ch)
      let D23 := @Finset.filter _ (fun τ₃ : ArrSign planes.length =>
        arrRank planes τ₃ = 3 ∧ arrSignLe τ₂ τ₃)
        (Classical.decPred _) (arrRealizable planes 1)
      have hD23_card : D23.card = 2 :=
        hArr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 τ₂ hτ₂_r hr2 hb2_open
      have hPair_sub : ({σ_pos, σ_neg} : Finset (ArrSign planes.length)) ⊆ D23 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hσ_pos_real, hσ_pos_rk3, hle_lift⟩
        · exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hσ_neg_real, hσ_neg_rk3, hle_neg⟩
      have hPair_eq : ({σ_pos, σ_neg} : Finset (ArrSign planes.length)) = D23 :=
        Finset.eq_of_subset_of_card_le hPair_sub (by rw [hD23_card, Finset.card_pair hpos_ne_neg])
      refine ⟨hNorms, hσ_pos_ch, hle_lift, ?_⟩
      intro σ₃ hσ₃_ch hle_σ3
      have hσ₃_D : σ₃ ∈ D23 :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨(hCh_sub σ₃ hσ₃_ch).1, (hCh_sub σ₃ hσ₃_ch).2, hle_σ3⟩
      rw [← hPair_eq] at hσ₃_D
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσ₃_D
      rcases hσ₃_D with rfl | rfl
      · rfl
      · exact absurd hσ₃_ch hσ_neg_not_ch
    have hConj7 : ∀ Δ ∈ T₀,
        0 < sgn * ((chsAfMainApex planes isPos Δ) 2) ∧
        ∃! T : Tet3, T ∈ tets ∧
          ({mkCubePt Δ.1 0, mkCubePt Δ.2.1 0, mkCubePt Δ.2.2 0} : Set R3) ⊆ tetVertSet3 T ∧
          tetVertSet3 T =
            {mkCubePt Δ.1 0, mkCubePt Δ.2.1 0, mkCubePt Δ.2.2 0, chsAfMainApex planes isPos Δ} := by
      intro Δ hΔ
      obtain ⟨f, hf, _, hTriFace, _, _, hBaseSet⟩ := hConj5 Δ hΔ
      have hf_spec : IsChsBaseFlag2 planes C₂ C₂_rim f :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf |>.2
      rcases hf_spec with ⟨hf0_r, hf1_r, hf2_base, hr0, hr1, hle01, hle12⟩
      have hf2_r : f.2.2 ∈ arrRealizable planes 1 :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf2_base |>.1
      have hr2 : arrRank planes f.2.2 = 2 :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf2_base |>.2.1
      obtain ⟨_, hLift_ch, hLift_le, _⟩ := hConj6 f.2.2 hf2_base
      have hApex_eq : chsAfMainApex planes isPos Δ =
          arrBary planes 1 (chsAfLiftChamber planes isPos f.2.2) := by
        dsimp [chsAfMainApex]; rw [hTriFace]
      have hApex_pos : 0 < sgn * ((chsAfMainApex planes isPos Δ) 2) := by
        rw [hApex_eq]; exact (hConj1 _ hLift_ch).1
      let F_top := (f.1, f.2.1, f.2.2, chsAfLiftChamber planes isPos f.2.2)
      have hF_top : F_top ∈ arrFlags planes 1 chambers := by
        refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, ?_⟩
        exact ⟨hf0_r, hf1_r, hf2_r, hLift_ch, hr0, hr1, hr2, (hCh_sub _ hLift_ch).2,
          hle01, hle12, hLift_le⟩
      obtain ⟨T, hT_mem, hT_verts⟩ := hConj3 F_top hF_top
      have hT_eq : tetVertSet3 T =
          {mkCubePt Δ.1 0, mkCubePt Δ.2.1 0, mkCubePt Δ.2.2 0, chsAfMainApex planes isPos Δ} := by
        rw [hT_verts, hApex_eq]
        dsimp [F_top]
        ext x
        have hmem : x ∈ ({mkCubePt Δ.1 0, mkCubePt Δ.2.1 0, mkCubePt Δ.2.2 0} : Set R3) ↔
            x ∈ ({arrBary planes 1 f.1, arrBary planes 1 f.2.1, arrBary planes 1 f.2.2} : Set R3) := by
          rw [hBaseSet]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
        tauto
      have hT_sub : ({mkCubePt Δ.1 0, mkCubePt Δ.2.1 0, mkCubePt Δ.2.2 0} : Set R3) ⊆ tetVertSet3 T := by
        rw [hT_eq]
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        tauto
      refine ⟨hApex_pos, T, ⟨hT_mem, hT_sub, hT_eq⟩, ?_⟩
      rintro T' ⟨hT'_mem, _, hT'_eq⟩
      exact hConj2 T' hT'_mem T hT_mem (hT'_eq.trans hT_eq.symm)
    exact ⟨hConj1, hConj2, hConj3, hConj4, hConj5, hConj6, hConj7⟩
  have hPart2 :
      ∀ (planes : List (R3 × ℝ)) (C₂ C₂_rim C₂_sub : List (ℝ × ℝ))
        (ε₀ : ℝ) (isPos : Bool) (Δ_L Δ_R : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (u v : ℝ × ℝ),
        IsCompact (jordanDisk2D C₂) →
        IsCompact (jordanDisk2D C₂_rim) →
        IsOpen (jordanInt2D C₂) →
        IsOpen (jordanInt2D C₂_rim) →
        jordanDisk2D C₂ ⊆ jordanInt2D C₂_rim →
        HasCubeGridPlanes planes 1 1 →
        ArrPosetDiamondAndCarrierSpec planes 1 1 →
        ChsPolySubdivAndTrapSpec planes C₂ C₂_rim C₂_sub →
        ChsAfBaseLiftSpec planes C₂ C₂_rim ε₀ isPos →
        Δ_L ∈ chsBuildBaseT0 planes C₂ C₂_rim →
        Δ_R ∈ chsBuildBaseT0 planes C₂ C₂_rim →
        Δ_L ≠ Δ_R →
        u ∈ polyEdgeSet2D C₂ →
        v ∉ polyEdgeSet2D C₂ →
        ({u, v} : Set (ℝ × ℝ)) ⊆ tri2Verts Δ_L →
        ({u, v} : Set (ℝ × ℝ)) ⊆ tri2Verts Δ_R →
        (let sgn : ℝ := if isPos then 1 else -1
         let tets := chsBuildHalfTets planes C₂ C₂_rim ε₀ isPos
         let τ₂_L := chsAfTriFace2 planes Δ_L
         let τ₂_R := chsAfTriFace2 planes Δ_R
         let fan := chsAfEdgeFan planes isPos Δ_L Δ_R u v
         (τ₂_L = τ₂_R →
           1 ≤ fan.length ∧
           fan.Nodup ∧
           (∀ w ∈ fan, 0 < sgn * (w 2)) ∧
           (∀ h0 : 0 < fan.length, fan[0]'h0 = chsAfMainApex planes isPos Δ_L) ∧
           (∀ hL : fan.length - 1 < fan.length, fan[fan.length - 1]'hL = chsAfMainApex planes isPos Δ_R) ∧
           (∀ (j : ℕ) (hj : j + 1 < fan.length),
             ∃ T ∈ tets, tetVertSet3 T =
               {mkCubePt u 0, mkCubePt v 0, fan[j]'(Nat.lt_of_succ_lt hj), fan[j + 1]'hj}) ∧
           (∀ T ∈ tets, ({mkCubePt u 0, mkCubePt v 0} : Set R3) ⊆ tetVertSet3 T →
             tetVertSet3 T = {mkCubePt Δ_L.1 0, mkCubePt Δ_L.2.1 0, mkCubePt Δ_L.2.2 0, chsAfMainApex planes isPos Δ_L} ∨
             tetVertSet3 T = {mkCubePt Δ_R.1 0, mkCubePt Δ_R.2.1 0, mkCubePt Δ_R.2.2 0, chsAfMainApex planes isPos Δ_R} ∨
             ∃ (j : ℕ) (hj : j + 1 < fan.length),
               tetVertSet3 T =
                 {mkCubePt u 0, mkCubePt v 0, fan[j]'(Nat.lt_of_succ_lt hj), fan[j + 1]'hj})) ∧
         (τ₂_L ≠ τ₂_R →
           let p₀ := mkCubePt u 0
           let p₁ := mkCubePt v 0
           let τ₀ := arrPtSign planes p₀
           let τ₁ := arrPtSign planes p₁
           let n_perp := chsAfEdgePerp planes Δ_L u v
           τ₀ ∈ arrRealizable planes 1 ∧
           τ₁ ∈ arrRealizable planes 1 ∧
           arrRank planes τ₀ = 0 ∧
           arrRank planes τ₁ = 1 ∧
           arrSignLe τ₀ τ₁ ∧
           arrBary planes 1 τ₀ = p₀ ∧
           arrBary planes 1 τ₁ = p₁ ∧
           v ∈ jordanInt2D C₂_rim \ jordanDisk2D C₂ ∧
           τ₂_L ∈ chsBaseFaces2 planes C₂ C₂_rim ∧
           τ₂_R ∈ chsBaseFaces2 planes C₂ C₂_rim ∧
           arrSignLe τ₁ τ₂_L ∧
           arrSignLe τ₁ τ₂_R ∧
           ({mkCubePt Δ_L.1 0, mkCubePt Δ_L.2.1 0, mkCubePt Δ_L.2.2 0} : Set R3) =
             {p₀, p₁, arrBary planes 1 τ₂_L} ∧
           ({mkCubePt Δ_R.1 0, mkCubePt Δ_R.2.1 0, mkCubePt Δ_R.2.2 0} : Set R3) =
             {p₀, p₁, arrBary planes 1 τ₂_R} ∧
           inner ℝ n_perp (arrBary planes 1 τ₂_L - p₁) < 0 ∧
           0 < inner ℝ n_perp (arrBary planes 1 τ₂_R - p₁) ∧
           (∀ σ₂ ∈ arrRealizable planes 1,
             arrRank planes σ₂ = 2 → arrSignLe τ₁ σ₂ → (arrBary planes 1 σ₂) 2 = 0 →
             σ₂ = τ₂_L ∨ σ₂ = τ₂_R))) := by
    classical
    intro planes C₂ C₂_rim C₂_sub ε₀ isPos Δ_L Δ_R u v
      _hComp_C2 hComp_rim hOpen_C2 _hOpen_rim hC2_sub_rim _hGrid hArr hTrap hLift
      hΔ_L hΔ_R hne_Δ hu hv huv_L huv_R
    dsimp only
    let sgn : ℝ := if isPos then 1 else -1
    let chambers := chsHalfChambers planes C₂ C₂_rim ε₀ isPos
    let tets := chsBuildHalfTets planes C₂ C₂_rim ε₀ isPos
    let τ₂_L := chsAfTriFace2 planes Δ_L
    let τ₂_R := chsAfTriFace2 planes Δ_R
    let p₀ := mkCubePt u 0
    let p₁ := mkCubePt v 0
    let τ₀ := arrPtSign planes p₀
    let τ₁ := arrPtSign planes p₁
    let U_ann : Set (ℝ × ℝ) := jordanInt2D C₂_rim \ jordanDisk2D C₂
    have hInner3 : ∀ x y : R3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
      intro x y
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial]
      change y 0 * x 0 + y 1 * x 1 + y 2 * x 2 = x 0 * y 0 + x 1 * y 1 + x 2 * y 2
      ring
    have hSign0 : ∀ (x : R3) (i : Fin planes.length),
        arrPtSign planes x i = 0 ↔
          inner ℝ (planes[i.val]'i.isLt).1 x < (planes[i.val]'i.isLt).2 := by
      intro x i; dsimp [arrPtSign]
      split_ifs with h1 h2
      · exact ⟨fun _ => h1, fun _ => rfl⟩
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h (not_lt.mpr (le_of_eq h2.symm))⟩
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩
    have hSign1 : ∀ (x : R3) (i : Fin planes.length),
        arrPtSign planes x i = 1 ↔
          inner ℝ (planes[i.val]'i.isLt).1 x = (planes[i.val]'i.isLt).2 := by
      intro x i; dsimp [arrPtSign]
      split_ifs with h1 h2
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h (ne_of_lt h1)⟩
      · exact ⟨fun _ => h2, fun _ => rfl⟩
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h h2⟩
    have hSign2 : ∀ (x : R3) (i : Fin planes.length),
        arrPtSign planes x i = 2 ↔
          (planes[i.val]'i.isLt).2 < inner ℝ (planes[i.val]'i.isLt).1 x := by
      intro x i; dsimp [arrPtSign]
      split_ifs with h1 h2
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h (not_lt_of_gt h1)⟩
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h2 (ne_of_gt h)⟩
      · exact ⟨fun _ => lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2), fun _ => rfl⟩
    have hBaryRel : ∀ σ ∈ arrRealizable planes 1,
        arrBary planes 1 σ ∈ closedCube3 1 ∧ arrPtSign planes (arrBary planes 1 σ) = σ :=
      fun σ hσ => (hArr.2.2.2.2.2.2.2.2.2.1 σ hσ).2.2.1
    have hu_ne_v : u ≠ v := fun h => hv (h ▸ hu)
    have hp0_ne_p1 : p₀ ≠ p₁ := by
      intro h
      apply hu_ne_v
      apply Prod.ext
      · exact congrArg (fun x : R3 => x 0) h
      · exact congrArg (fun x : R3 => x 1) h
    have hLift4 := hLift.2.2.2.1
    have hLift5 := hLift.2.2.2.2.1
    have hLift6 := hLift.2.2.2.2.2.1
    have hLift7 := hLift.2.2.2.2.2.2
    obtain ⟨f_L, hf_L, hΔL_mk, hFace_L, _, _, hSet_L⟩ := hLift5 Δ_L hΔ_L
    obtain ⟨f_R, hf_R, hΔR_mk, hFace_R, _, _, hSet_R⟩ := hLift5 Δ_R hΔ_R
    have hfL_ne_fR : f_L ≠ f_R := fun h => hne_Δ (by rw [hΔL_mk, hΔR_mk, h])
    have hfL_spec : IsChsBaseFlag2 planes C₂ C₂_rim f_L :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf_L |>.2
    have hfR_spec : IsChsBaseFlag2 planes C₂ C₂_rim f_R :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf_R |>.2
    rcases hfL_spec with ⟨hfL0_r, hfL1_r, hfL2_base, hrL0, hrL1, hleL01, hleL12⟩
    rcases hfR_spec with ⟨hfR0_r, hfR1_r, hfR2_base, hrR0, hrR1, hleR01, hleR12⟩
    have hτ2L_eq : τ₂_L = f_L.2.2 := hFace_L
    have hτ2R_eq : τ₂_R = f_R.2.2 := hFace_R
    have hτ2L_base : τ₂_L ∈ chsBaseFaces2 planes C₂ C₂_rim := hτ2L_eq ▸ hfL2_base
    have hτ2R_base : τ₂_R ∈ chsBaseFaces2 planes C₂ C₂_rim := hτ2R_eq ▸ hfR2_base
    rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτ2L_base with
      ⟨hτ2L_r, hrL2, hb2L_z0, hb2L_U⟩
    rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτ2R_base with
      ⟨hτ2R_r, hrR2, hb2R_z0, hb2R_U⟩
    have hTriMkSub : ∀ (Δ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (q : ℝ × ℝ),
        q ∈ tri2Verts Δ → mkCubePt q 0 ∈ ({mkCubePt Δ.1 0, mkCubePt Δ.2.1 0, mkCubePt Δ.2.2 0} : Set R3) := by
      intro Δ q hq
      rcases hq with rfl | rfl | rfl <;> simp
    have hp0_memL : p₀ ∈ ({arrBary planes 1 f_L.1, arrBary planes 1 f_L.2.1, arrBary planes 1 τ₂_L} : Set R3) := by
      rw [hτ2L_eq, ← hSet_L]
      exact hTriMkSub Δ_L u (huv_L (by simp))
    have hp1_memL : p₁ ∈ ({arrBary planes 1 f_L.1, arrBary planes 1 f_L.2.1, arrBary planes 1 τ₂_L} : Set R3) := by
      rw [hτ2L_eq, ← hSet_L]
      exact hTriMkSub Δ_L v (huv_L (by simp))
    have hp0_memR : p₀ ∈ ({arrBary planes 1 f_R.1, arrBary planes 1 f_R.2.1, arrBary planes 1 τ₂_R} : Set R3) := by
      rw [hτ2R_eq, ← hSet_R]
      exact hTriMkSub Δ_R u (huv_R (by simp))
    have hp1_memR : p₁ ∈ ({arrBary planes 1 f_R.1, arrBary planes 1 f_R.2.1, arrBary planes 1 τ₂_R} : Set R3) := by
      rw [hτ2R_eq, ← hSet_R]
      exact hTriMkSub Δ_R v (huv_R (by simp))
    have hExtractSign : ∀ (x : R3) (σ₀ σ₁ σ₂ : ArrSign planes.length),
        σ₀ ∈ arrRealizable planes 1 → σ₁ ∈ arrRealizable planes 1 → σ₂ ∈ arrRealizable planes 1 →
        x ∈ ({arrBary planes 1 σ₀, arrBary planes 1 σ₁, arrBary planes 1 σ₂} : Set R3) →
        arrPtSign planes x ∈ ({σ₀, σ₁, σ₂} : Set (ArrSign planes.length)) ∧
        arrPtSign planes x ∈ arrRealizable planes 1 ∧
        arrBary planes 1 (arrPtSign planes x) = x := by
      intro x σ₀ σ₁ σ₂ hr0 hr1 hr2 hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · rw [(hBaryRel σ₀ hr0).2]; exact ⟨Or.inl rfl, hr0, rfl⟩
      · rw [(hBaryRel σ₁ hr1).2]; exact ⟨Or.inr (Or.inl rfl), hr1, rfl⟩
      · rw [(hBaryRel σ₂ hr2).2]; exact ⟨Or.inr (Or.inr rfl), hr2, rfl⟩
    obtain ⟨hτ0_inL, hτ0_r, hb_τ0⟩ := hExtractSign p₀ f_L.1 f_L.2.1 τ₂_L hfL0_r hfL1_r hτ2L_r hp0_memL
    obtain ⟨hτ1_inL, hτ1_r, hb_τ1⟩ := hExtractSign p₁ f_L.1 f_L.2.1 τ₂_L hfL0_r hfL1_r hτ2L_r hp1_memL
    obtain ⟨hτ0_inR, _, _⟩ := hExtractSign p₀ f_R.1 f_R.2.1 τ₂_R hfR0_r hfR1_r hτ2R_r hp0_memR
    obtain ⟨hτ1_inR, _, _⟩ := hExtractSign p₁ f_R.1 f_R.2.1 τ₂_R hfR0_r hfR1_r hτ2R_r hp1_memR
    change τ₀ ∈ ({f_L.1, f_L.2.1, τ₂_L} : Set (ArrSign planes.length)) at hτ0_inL
    change τ₀ ∈ arrRealizable planes 1 at hτ0_r
    change arrBary planes 1 τ₀ = p₀ at hb_τ0
    change τ₁ ∈ ({f_L.1, f_L.2.1, τ₂_L} : Set (ArrSign planes.length)) at hτ1_inL
    change τ₁ ∈ arrRealizable planes 1 at hτ1_r
    change arrBary planes 1 τ₁ = p₁ at hb_τ1
    change τ₀ ∈ ({f_R.1, f_R.2.1, τ₂_R} : Set (ArrSign planes.length)) at hτ0_inR
    change τ₁ ∈ ({f_R.1, f_R.2.1, τ₂_R} : Set (ArrSign planes.length)) at hτ1_inR
    have hSet4_union : ∀ (x₁ x₂ x₃ w : R3),
        ({x₁, x₂, x₃, w} : Set R3) = ({x₁, x₂, x₃} : Set R3) ∪ {w} := by
      intro x₁ x₂ x₃ w; ext y
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun h => h.elim (Or.inl ∘ Or.inl) (fun h => h.elim (Or.inl ∘ Or.inr ∘ Or.inl)
        (fun h => h.elim (Or.inl ∘ Or.inr ∘ Or.inr) Or.inr)),
        fun h => h.elim (fun h => h.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inl)
          (Or.inr ∘ Or.inr ∘ Or.inl))) (Or.inr ∘ Or.inr ∘ Or.inr)⟩
    have hτ0_ne_τ1 : τ₀ ≠ τ₁ := fun h => hp0_ne_p1 (by rw [← hb_τ0, ← hb_τ1, h])
    have hτ0_ne_2L : τ₀ ≠ τ₂_L := by
      intro h
      have hb_eq : arrBary planes 1 τ₂_L = p₀ := by rw [← h, hb_τ0]
      have hu_U : u ∈ U_ann := by
        have : ((arrBary planes 1 τ₂_L) 0, (arrBary planes 1 τ₂_L) 1) ∈ U_ann := hb2L_U
        rwa [hb_eq] at this
      exact hu_U.2 (Or.inl hu)
    have hτ0_ne_2R : τ₀ ≠ τ₂_R := by
      intro h
      have hb_eq : arrBary planes 1 τ₂_R = p₀ := by rw [← h, hb_τ0]
      have hu_U : u ∈ U_ann := by
        have : ((arrBary planes 1 τ₂_R) 0, (arrBary planes 1 τ₂_R) 1) ∈ U_ann := hb2R_U
        rwa [hb_eq] at this
      exact hu_U.2 (Or.inl hu)
    refine ⟨?_, ?_⟩
    · intro hEq
      change τ₂_L = τ₂_R at hEq
      have hFan_eq : chsAfEdgeFan planes isPos Δ_L Δ_R u v = [chsAfMainApex planes isPos Δ_L] := by
        dsimp [chsAfEdgeFan]
        rw [if_pos (@decide_eq_true _ (Classical.propDecidable _) hEq)]
      have hApex_LR : chsAfMainApex planes isPos Δ_L = chsAfMainApex planes isPos Δ_R := by
        dsimp [chsAfMainApex]
        exact congrArg (arrBary planes 1 ∘ chsAfLiftChamber planes isPos) hEq
      have hApex_pos : 0 < sgn * ((chsAfMainApex planes isPos Δ_L) 2) :=
        (hLift7 Δ_L hΔ_L).1
      have hτ1_eq_2L : τ₁ = τ₂_L := by
        by_contra hne1
        have hne1R : τ₁ ≠ τ₂_R := by rwa [← hEq]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hτ0_inL hτ1_inL hτ0_inR hτ1_inR
        have h0L : τ₀ = f_L.1 ∨ τ₀ = f_L.2.1 :=
          hτ0_inL.elim Or.inl (fun h => h.elim Or.inr (fun h2 => absurd h2 hτ0_ne_2L))
        have h1L : τ₁ = f_L.1 ∨ τ₁ = f_L.2.1 :=
          hτ1_inL.elim Or.inl (fun h => h.elim Or.inr (fun h2 => absurd h2 hne1))
        have h0R : τ₀ = f_R.1 ∨ τ₀ = f_R.2.1 :=
          hτ0_inR.elim Or.inl (fun h => h.elim Or.inr (fun h2 => absurd h2 hτ0_ne_2R))
        have h1R : τ₁ = f_R.1 ∨ τ₁ = f_R.2.1 :=
          hτ1_inR.elim Or.inl (fun h => h.elim Or.inr (fun h2 => absurd h2 hne1R))
        rcases h0L with h0a | h0b <;> rcases h1L with h1a | h1b
        · exact hτ0_ne_τ1 (h0a.trans h1a.symm)
        · have hrk0 : arrRank planes τ₀ = 0 := h0a ▸ hrL0
          have hrk1 : arrRank planes τ₁ = 1 := h1b ▸ hrL1
          have h0R' : τ₀ = f_R.1 := by
            rcases h0R with h | h
            · exact h
            · exfalso; rw [h, hrR1] at hrk0; omega
          have h1R' : τ₁ = f_R.2.1 := by
            rcases h1R with h | h
            · exfalso; rw [h, hrR0] at hrk1; omega
            · exact h
          apply hfL_ne_fR
          exact Prod.ext (h0a.symm.trans h0R') (Prod.ext (h1b.symm.trans h1R')
            (hτ2L_eq.symm.trans (hEq.trans hτ2R_eq)))
        · have hrk0 : arrRank planes τ₀ = 1 := h0b ▸ hrL1
          have hrk1 : arrRank planes τ₁ = 0 := h1a ▸ hrL0
          have h0R' : τ₀ = f_R.2.1 := by
            rcases h0R with h | h
            · exfalso; rw [h, hrR0] at hrk0; omega
            · exact h
          have h1R' : τ₁ = f_R.1 := by
            rcases h1R with h | h
            · exact h
            · exfalso; rw [h, hrR1] at hrk1; omega
          apply hfL_ne_fR
          exact Prod.ext (h1a.symm.trans h1R') (Prod.ext (h0b.symm.trans h0R')
            (hτ2L_eq.symm.trans (hEq.trans hτ2R_eq)))
        · exact hτ0_ne_τ1 (h0b.trans h1b.symm)
      rw [hFan_eq]
      refine ⟨by simp, List.nodup_singleton _, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw
        simp only [List.mem_singleton] at hw
        rwa [hw]
      · intro _; rfl
      · intro _; exact hApex_LR
      · intro j hj
        simp at hj
      · intro T hT huv_T
        obtain ⟨F, hF, hT_verts⟩ := hLift4 T hT
        have hF_spec : IsArrFlag4 planes 1 chambers F :=
          (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF |>.2
        rcases hF_spec with ⟨hF0_r, hF1_r, hF2_r, hF3_c, hrF0, hrF1, hrF2, hrF3,
          hleF01, hleF12, hleF23⟩
        have hF3_r : F.2.2.2 ∈ arrRealizable planes 1 :=
          (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF3_c |>.1
        have hp0_inF : p₀ ∈ ({arrBary planes 1 F.1, arrBary planes 1 F.2.1,
            arrBary planes 1 F.2.2.1, arrBary planes 1 F.2.2.2} : Set R3) := by
          rw [← hT_verts]; exact huv_T (Or.inl rfl)
        have hp1_inF : p₁ ∈ ({arrBary planes 1 F.1, arrBary planes 1 F.2.1,
            arrBary planes 1 F.2.2.1, arrBary planes 1 F.2.2.2} : Set R3) := by
          rw [← hT_verts]; exact huv_T (Or.inr rfl)
        have hτ0_inF : τ₀ ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Set (ArrSign planes.length)) := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp0_inF ⊢
          rcases hp0_inF with h | h | h | h
          · left; dsimp [τ₀]; rw [h, (hBaryRel F.1 hF0_r).2]
          · right; left; dsimp [τ₀]; rw [h, (hBaryRel F.2.1 hF1_r).2]
          · right; right; left; dsimp [τ₀]; rw [h, (hBaryRel F.2.2.1 hF2_r).2]
          · right; right; right; dsimp [τ₀]; rw [h, (hBaryRel F.2.2.2 hF3_r).2]
        have hτ1_inF : τ₁ ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Set (ArrSign planes.length)) := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp1_inF ⊢
          rcases hp1_inF with h | h | h | h
          · left; dsimp [τ₁]; rw [h, (hBaryRel F.1 hF0_r).2]
          · right; left; dsimp [τ₁]; rw [h, (hBaryRel F.2.1 hF1_r).2]
          · right; right; left; dsimp [τ₁]; rw [h, (hBaryRel F.2.2.1 hF2_r).2]
          · right; right; right; dsimp [τ₁]; rw [h, (hBaryRel F.2.2.2 hF3_r).2]
        have hF2_eq : F.2.2.1 = τ₂_L := by
          have hrk1 : arrRank planes τ₁ = 2 := hτ1_eq_2L ▸ hrL2
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hτ1_inF
          rcases hτ1_inF with h | h | h | h
          · exfalso; rw [h, hrF0] at hrk1; omega
          · exfalso; rw [h, hrF1] at hrk1; omega
          · exact h.symm.trans hτ1_eq_2L
          · exfalso; rw [h, hrF3] at hrk1; omega
        have hF3_eq : F.2.2.2 = chsAfLiftChamber planes isPos τ₂_L :=
          (hLift6 τ₂_L hτ2L_base).2.2.2 F.2.2.2 hF3_c (hF2_eq ▸ hleF23)
        have hbF3 : arrBary planes 1 F.2.2.2 = chsAfMainApex planes isPos Δ_L := by
          rw [hF3_eq]; rfl
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hτ0_inL hτ0_inR hτ0_inF
        have h0L : τ₀ = f_L.1 ∨ τ₀ = f_L.2.1 :=
          hτ0_inL.elim Or.inl (fun h => h.elim Or.inr (fun h2 => absurd h2 hτ0_ne_2L))
        have h0R : τ₀ = f_R.1 ∨ τ₀ = f_R.2.1 :=
          hτ0_inR.elim Or.inl (fun h => h.elim Or.inr (fun h2 => absurd h2 hτ0_ne_2R))
        rcases h0L with h0_eq | h0_eq
        · have hrk0 : arrRank planes τ₀ = 0 := h0_eq ▸ hrL0
          have h0R_eq : τ₀ = f_R.1 := by
            rcases h0R with h | h
            · exact h
            · exfalso; rw [h, hrR1] at hrk0; omega
          have hF0_eq : F.1 = τ₀ := by
            rcases hτ0_inF with h | h | h | h
            · exact h.symm
            · exfalso; rw [h, hrF1] at hrk0; omega
            · exfalso; rw [h, hrF2] at hrk0; omega
            · exfalso; rw [h, hrF3] at hrk0; omega
          have hne_1LR : f_L.2.1 ≠ f_R.2.1 := fun h12 => hfL_ne_fR
            (Prod.ext (h0_eq.symm.trans h0R_eq) (Prod.ext h12
              (hτ2L_eq.symm.trans (hEq.trans hτ2R_eq))))
          let D02 := @Finset.filter _ (fun ν : ArrSign planes.length =>
            arrRank planes ν = 1 ∧ arrSignLe τ₀ ν ∧ arrSignLe ν τ₂_L)
            (Classical.decPred _) (arrRealizable planes 1)
          have hD02_card : D02.card = 2 :=
            hArr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 τ₀ hτ0_r τ₂_L hτ2L_r hrk0 hrL2
              (hArr.2.1 _ _ _ (h0_eq ▸ hleL01) (hτ2L_eq ▸ hleL12))
          have hSub_D02 : ({f_L.2.1, f_R.2.1} : Finset (ArrSign planes.length)) ⊆ D02 := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
                ⟨hfL1_r, hrL1, h0_eq ▸ hleL01, hτ2L_eq ▸ hleL12⟩
            · exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
                ⟨hfR1_r, hrR1, h0R_eq ▸ hleR01, hEq ▸ hτ2R_eq ▸ hleR12⟩
          have hEq_D02 : ({f_L.2.1, f_R.2.1} : Finset (ArrSign planes.length)) = D02 :=
            Finset.eq_of_subset_of_card_le hSub_D02 (by rw [hD02_card, Finset.card_pair hne_1LR])
          have hF1_mem : F.2.1 ∈ D02 :=
            (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
              ⟨hF1_r, hrF1, hF0_eq ▸ hleF01, hF2_eq ▸ hleF12⟩
          rw [← hEq_D02] at hF1_mem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hF1_mem
          rcases hF1_mem with hF1_L | hF1_R
          · left
            rw [hT_verts, hF0_eq, h0_eq, hF1_L, hF2_eq, hτ2L_eq, hbF3,
              hSet4_union, hSet4_union, hSet_L]
          · right; left
            rw [hT_verts, hF0_eq, h0R_eq, hF1_R, hF2_eq, hEq, hτ2R_eq, hbF3, hApex_LR,
              hSet4_union, hSet4_union, hSet_R]
        · have hrk0 : arrRank planes τ₀ = 1 := h0_eq ▸ hrL1
          have h0R_eq : τ₀ = f_R.2.1 := by
            rcases h0R with h | h
            · exfalso; rw [h, hrR0] at hrk0; omega
            · exact h
          have hF1_eq : F.2.1 = τ₀ := by
            rcases hτ0_inF with h | h | h | h
            · exfalso; rw [h, hrF0] at hrk0; omega
            · exact h.symm
            · exfalso; rw [h, hrF2] at hrk0; omega
            · exfalso; rw [h, hrF3] at hrk0; omega
          have hne_0LR : f_L.1 ≠ f_R.1 := fun h00 => hfL_ne_fR
            (Prod.ext h00 (Prod.ext (h0_eq.symm.trans h0R_eq)
              (hτ2L_eq.symm.trans (hEq.trans hτ2R_eq))))
          let D01 := arrVerts0 planes 1 τ₀
          have hD01_card : D01.card = 2 :=
            hArr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 τ₀ hτ0_r hrk0
          have hSub_D01 : ({f_L.1, f_R.1} : Finset (ArrSign planes.length)) ⊆ D01 := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
                ⟨hfL0_r, hrL0, h0_eq ▸ hleL01⟩
            · exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
                ⟨hfR0_r, hrR0, h0R_eq ▸ hleR01⟩
          have hEq_D01 : ({f_L.1, f_R.1} : Finset (ArrSign planes.length)) = D01 :=
            Finset.eq_of_subset_of_card_le hSub_D01 (by rw [hD01_card, Finset.card_pair hne_0LR])
          have hF0_mem : F.1 ∈ D01 :=
            (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
              ⟨hF0_r, hrF0, hF1_eq ▸ hleF01⟩
          rw [← hEq_D01] at hF0_mem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hF0_mem
          rcases hF0_mem with hF0_L | hF0_R
          · left
            rw [hT_verts, hF0_L, hF1_eq, h0_eq, hF2_eq, hτ2L_eq, hbF3,
              hSet4_union, hSet4_union, hSet_L]
          · right; left
            rw [hT_verts, hF0_R, hF1_eq, h0R_eq, hF2_eq, hEq, hτ2R_eq, hbF3, hApex_LR,
              hSet4_union, hSet4_union, hSet_R]
    · intro hne_2LR
      change τ₂_L ≠ τ₂_R at hne_2LR
      have hτ1_ne_2L : τ₁ ≠ τ₂_L := by
        intro h1
        have hrk1 : arrRank planes τ₁ = 2 := h1 ▸ hrL2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hτ1_inR
        rcases hτ1_inR with h | h | h
        · rw [h, hrR0] at hrk1; omega
        · rw [h, hrR1] at hrk1; omega
        · exact hne_2LR (h1.symm.trans h)
      have hτ1_ne_2R : τ₁ ≠ τ₂_R := by
        intro h1
        have hrk1 : arrRank planes τ₁ = 2 := h1 ▸ hrR2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hτ1_inL
        rcases hτ1_inL with h | h | h
        · rw [h, hrL0] at hrk1; omega
        · rw [h, hrL1] at hrk1; omega
        · exact hne_2LR (h.symm.trans h1)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hτ0_inL hτ1_inL hτ0_inR hτ1_inR
      have h0L : τ₀ = f_L.1 ∨ τ₀ = f_L.2.1 :=
        hτ0_inL.elim Or.inl (fun h => h.elim Or.inr (fun h2 => absurd h2 hτ0_ne_2L))
      have h1L : τ₁ = f_L.1 ∨ τ₁ = f_L.2.1 :=
        hτ1_inL.elim Or.inl (fun h => h.elim Or.inr (fun h2 => absurd h2 hτ1_ne_2L))
      have h0R : τ₀ = f_R.1 ∨ τ₀ = f_R.2.1 :=
        hτ0_inR.elim Or.inl (fun h => h.elim Or.inr (fun h2 => absurd h2 hτ0_ne_2R))
      have h1R : τ₁ = f_R.1 ∨ τ₁ = f_R.2.1 :=
        hτ1_inR.elim Or.inl (fun h => h.elim Or.inr (fun h2 => absurd h2 hτ1_ne_2R))
      have hτ0_eq_L0 : τ₀ = f_L.1 := by
        rcases h0L with h0 | h0
        · exact h0
        · exfalso
          have h1 : τ₁ = f_L.1 := by
            rcases h1L with h | h
            · exact h
            · exact absurd (h0.trans h.symm) hτ0_ne_τ1
          have hp0_rel : p₀ ∈ arrRelInt planes 1 f_L.2.1 := by
            rw [← h0, ← hb_τ0]
            exact (hArr.2.2.2.2.2.2.2.2.2.1 τ₀ hτ0_r).2.2.1
          have hp1_closed : p₁ ∈ arrClosedFace planes 1 f_L.2.1 := by
            have hp1_cube : p₁ ∈ closedCube3 1 := hb_τ1 ▸ (hBaryRel τ₁ hτ1_r).1
            rw [hArr.2.2.2.2.1 f_L.2.1 hfL1_r p₁ hp1_cube]
            change arrSignLe τ₁ f_L.2.1
            rwa [h1]
          have hTrapC2 := (hTrap.2.2.2.2.2.2.1 C₂ List.mem_cons_self f_L.2.1 hfL1_r
            ⟨p₀, hp0_rel, hu⟩).1 p₁ hp1_closed
          exact hv hTrapC2
      have hτ1_eq_L1 : τ₁ = f_L.2.1 := by
        rcases h1L with h | h
        · exact absurd (hτ0_eq_L0.trans h.symm) hτ0_ne_τ1
        · exact h
      have hrk0 : arrRank planes τ₀ = 0 := hτ0_eq_L0 ▸ hrL0
      have hrk1 : arrRank planes τ₁ = 1 := hτ1_eq_L1 ▸ hrL1
      have hτ0_eq_R0 : τ₀ = f_R.1 := by
        rcases h0R with h | h
        · exact h
        · exfalso; rw [h, hrR1] at hrk0; omega
      have hτ1_eq_R1 : τ₁ = f_R.2.1 := by
        rcases h1R with h | h
        · exfalso; rw [h, hrR0] at hrk1; omega
        · exact h
      have hle01 : arrSignLe τ₀ τ₁ := by rw [hτ0_eq_L0, hτ1_eq_L1]; exact hleL01
      have hle12L : arrSignLe τ₁ τ₂_L := by rw [hτ1_eq_L1, hτ2L_eq]; exact hleL12
      have hle12R : arrSignLe τ₁ τ₂_R := by rw [hτ1_eq_R1, hτ2R_eq]; exact hleR12
      have hTriSet_L : ({mkCubePt Δ_L.1 0, mkCubePt Δ_L.2.1 0, mkCubePt Δ_L.2.2 0} : Set R3) =
          {p₀, p₁, arrBary planes 1 τ₂_L} := by
        rw [hSet_L, ← hτ0_eq_L0, ← hτ1_eq_L1, ← hτ2L_eq, hb_τ0, hb_τ1]
      have hTriSet_R : ({mkCubePt Δ_R.1 0, mkCubePt Δ_R.2.1 0, mkCubePt Δ_R.2.2 0} : Set R3) =
          {p₀, p₁, arrBary planes 1 τ₂_R} := by
        rw [hSet_R, ← hτ0_eq_R0, ← hτ1_eq_R1, ← hτ2R_eq, hb_τ0, hb_τ1]
      have hv_Uann : v ∈ U_ann := by
        let π₂ : R3 → ℝ × ℝ := fun y => (y 0, y 1)
        have hCont_π2 : Continuous π₂ :=
          (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).prodMk
            (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)
        let S : Set (ℝ × ℝ) := π₂ '' arrRelInt planes 1 τ₂_L
        have hPreconn_S : IsPreconnected S :=
          ((hArr.2.2.2.2.2.2.1 τ₂_L hτ2L_r).2.2.2).isPreconnected.image π₂ hCont_π2.continuousOn
        have hS_no_edge : ∀ q ∈ S, q ∉ polyEdgeSet2D C₂ ∧ q ∉ polyEdgeSet2D C₂_rim := by
          rintro q ⟨x, hx_rel, rfl⟩
          refine ⟨?_, ?_⟩
          · intro hx_e2
            have hle1 := (hTrap.2.2.2.2.2.2.1 C₂ List.mem_cons_self τ₂_L hτ2L_r
              ⟨x, hx_rel, hx_e2⟩).2 hb2L_z0
            omega
          · intro hx_erim
            have hle1 := (hTrap.2.2.2.2.2.2.1 C₂_rim
              (List.mem_cons_of_mem _ List.mem_cons_self) τ₂_L hτ2L_r
              ⟨x, hx_rel, hx_erim⟩).2 hb2L_z0
            omega
        let O₂ : Set (ℝ × ℝ) := jordanInt2D C₂ ∪ (jordanDisk2D C₂_rim)ᶜ
        have hOpen_O1 : IsOpen U_ann := hTrap.2.1
        have hOpen_O2 : IsOpen O₂ := hOpen_C2.union hComp_rim.isClosed.isOpen_compl
        have hDisj_O : Disjoint U_ann O₂ := by
          rw [Set.disjoint_left]
          rintro q ⟨hq_rim, hq_not_d2⟩ (hq_int2 | hq_not_drim)
          · exact hq_not_d2 (Or.inr hq_int2)
          · exact hq_not_drim (Or.inr hq_rim)
        have hSub_UO : S ⊆ U_ann ∪ O₂ := by
          intro q hq
          obtain ⟨hne2, hnerim⟩ := hS_no_edge q hq
          by_cases hd2 : q ∈ jordanDisk2D C₂
          · rcases hd2 with he2 | hi2
            · exact absurd he2 hne2
            · exact Or.inr (Or.inl hi2)
          · by_cases hdrim : q ∈ jordanDisk2D C₂_rim
            · rcases hdrim with herim | hirim
              · exact absurd herim hnerim
              · exact Or.inl ⟨hirim, hd2⟩
            · exact Or.inr (Or.inr hdrim)
        have hInter_ne : (S ∩ U_ann).Nonempty := by
          refine ⟨π₂ (arrBary planes 1 τ₂_L), ?_, hb2L_U⟩
          exact Set.mem_image_of_mem _ (hArr.2.2.2.2.2.2.2.2.2.1 τ₂_L hτ2L_r).2.2.1
        have hS_sub_U : S ⊆ U_ann :=
          hPreconn_S.subset_left_of_subset_union hOpen_O1 hOpen_O2 hDisj_O hSub_UO hInter_ne
        let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
        have hU_sub_B : U_ann ⊆ B_col2 := by
          rintro q ⟨hq1, hq2⟩
          exact ⟨Or.inr hq1, fun hi2 => hq2 (Or.inr hi2)⟩
        have hClosed_B : IsClosed B_col2 := by
          dsimp [B_col2]
          rw [Set.sdiff_eq]
          exact hComp_rim.isClosed.inter (isClosed_compl_iff.mpr hOpen_C2)
        have hRel_sub : arrRelInt planes 1 τ₂_L ⊆ π₂ ⁻¹' B_col2 := by
          intro x hx
          exact hU_sub_B (hS_sub_U (Set.mem_image_of_mem _ hx))
        have hClos_sub : arrClosedFace planes 1 τ₂_L ⊆ π₂ ⁻¹' B_col2 := by
          rw [(hArr.2.2.2.2.2.2.2.2.2.1 τ₂_L hτ2L_r).2.2.2]
          exact closure_minimal hRel_sub (hClosed_B.preimage hCont_π2)
        have hp1_closed : p₁ ∈ arrClosedFace planes 1 τ₂_L := by
          have hp1_cube : p₁ ∈ closedCube3 1 := hb_τ1 ▸ (hBaryRel τ₁ hτ1_r).1
          rw [hArr.2.2.2.2.1 τ₂_L hτ2L_r p₁ hp1_cube]
          exact hle12L
        have hv_B : v ∈ B_col2 := hClos_sub hp1_closed
        have hv_not_d2 : v ∉ jordanDisk2D C₂ := by
          rintro (he2 | hi2)
          · exact hv he2
          · exact hv_B.2 hi2
        have hv_not_erim : v ∉ polyEdgeSet2D C₂_rim := by
          intro herim
          have hp1_rel : p₁ ∈ arrRelInt planes 1 τ₁ :=
            hb_τ1 ▸ (hArr.2.2.2.2.2.2.2.2.2.1 τ₁ hτ1_r).2.2.1
          have hp0_closed : p₀ ∈ arrClosedFace planes 1 τ₁ := by
            have hp0_cube : p₀ ∈ closedCube3 1 := hb_τ0 ▸ (hBaryRel τ₀ hτ0_r).1
            rw [hArr.2.2.2.2.1 τ₁ hτ1_r p₀ hp0_cube]
            exact hle01
          have hu_erim : u ∈ polyEdgeSet2D C₂_rim :=
            (hTrap.2.2.2.2.2.2.1 C₂_rim (List.mem_cons_of_mem _ List.mem_cons_self) τ₁ hτ1_r
              ⟨p₁, hp1_rel, herim⟩).1 p₀ hp0_closed
          exact (hC2_sub_rim (Or.inl hu)).1 hu_erim
        rcases hv_B.1 with herim | hirim
        · exact absurd herim hv_not_erim
        · exact ⟨hirim, hv_not_d2⟩
      let d : R3 := p₁ - p₀
      have hd_ne : d ≠ 0 := sub_ne_zero.mpr hp0_ne_p1.symm
      have hd_z0 : d 2 = 0 := by change (0 : ℝ) - 0 = 0; ring
      have hd_mem_dir : d ∈ arrDirSubmod planes τ₁ := by
        intro i hi1
        have hp1_eq : inner ℝ (planes[i.val]'i.isLt).1 p₁ = (planes[i.val]'i.isLt).2 := by
          rw [← hSign1]; exact hi1
        have hτ0_i1 : τ₀ i = 1 := by
          rcases hle01 i with h | h
          · rw [h, hi1]
          · exact h
        have hp0_eq : inner ℝ (planes[i.val]'i.isLt).1 p₀ = (planes[i.val]'i.isLt).2 := by
          rw [← hSign1]; exact hτ0_i1
        dsimp [d]
        rw [inner_sub_right, hp1_eq, hp0_eq, sub_self]
      have hDir_τ1 : arrDirSubmod planes τ₁ = ℝ ∙ d := by
        have hSub_d : (ℝ ∙ d) ≤ arrDirSubmod planes τ₁ := by
          intro x hx
          rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
          exact Submodule.smul_mem _ c hd_mem_dir
        apply (Submodule.eq_of_le_of_finrank_eq hSub_d ?_).symm
        rw [finrank_span_singleton hd_ne, ← hrk1]
        rfl
      let n_raw : R3 := BraidClosure.mkR3 (-d 1) (d 0) 0
      let L : ℝ := d 0 ^ 2 + d 1 ^ 2
      have hL_pos : 0 < L := by
        by_contra hle
        have h0 : d 0 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
        have h1 : d 1 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
        apply hd_ne
        ext j; fin_cases j
        · exact h0
        · exact h1
        · exact hd_z0
      have hL_ne : L ≠ 0 := ne_of_gt hL_pos
      have hDecomp2D : ∀ w : R3, w 2 = 0 →
          w = (inner ℝ w d / L) • d + (inner ℝ w n_raw / L) • n_raw := by
        intro w hw2
        have hwd : inner ℝ w d = w 0 * d 0 + w 1 * d 1 := by
          rw [hInner3, hd_z0]; ring
        have hwn : inner ℝ w n_raw = w 0 * (-d 1) + w 1 * d 0 := by
          rw [hInner3]; change w 0 * (-d 1) + w 1 * d 0 + w 2 * 0 = _; ring
        rw [hwd, hwn]
        ext j; fin_cases j
        · change w 0 = ((w 0 * d 0 + w 1 * d 1) / L) * d 0 +
            ((w 0 * (-d 1) + w 1 * d 0) / L) * (-d 1)
          field_simp [hL_ne]; dsimp [L]; ring
        · change w 1 = ((w 0 * d 0 + w 1 * d 1) / L) * d 1 +
            ((w 0 * (-d 1) + w 1 * d 0) / L) * d 0
          field_simp [hL_ne]; dsimp [L]; ring
        · change w 2 = ((w 0 * d 0 + w 1 * d 1) / L) * d 2 +
            ((w 0 * (-d 1) + w 1 * d 0) / L) * 0
          rw [hw2, hd_z0]; ring
      have hNraw_ne0 : ∀ σ ∈ arrRealizable planes 1,
          arrRank planes σ = 2 → arrSignLe τ₁ σ → (arrBary planes 1 σ) 2 = 0 →
          inner ℝ n_raw (arrBary planes 1 σ - p₁) ≠ 0 := by
        intro σ hσ_r hσ_rk2 hle_σ hbσ_z0 h_zero
        let w := arrBary planes 1 σ - p₁
        have hw2 : w 2 = 0 := by change (arrBary planes 1 σ) 2 - 0 = 0; linarith
        have hw_n : inner ℝ w n_raw = 0 := by rw [real_inner_comm]; exact h_zero
        have hw_mem : w ∈ arrDirSubmod planes τ₁ := by
          rw [hDir_τ1, hDecomp2D w hw2, hw_n, zero_div, zero_smul, add_zero]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self d)
        have hσ_eq : σ = τ₁ := by
          funext i
          by_cases hi1 : τ₁ i = 1
          · have hw0 := hw_mem i hi1
            dsimp [w] at hw0
            rw [inner_sub_right] at hw0
            have hp1_eq : inner ℝ (planes[i.val]'i.isLt).1 p₁ = (planes[i.val]'i.isLt).2 := by
              rw [← hSign1]; exact hi1
            have hb_eq : inner ℝ (planes[i.val]'i.isLt).1 (arrBary planes 1 σ) =
                (planes[i.val]'i.isLt).2 := by linarith
            rw [← (hBaryRel σ hσ_r).2, hi1]
            exact (hSign1 _ i).mpr hb_eq
          · rcases hle_σ i with h | h
            · exact h.symm
            · exact absurd h hi1
        rw [hσ_eq, hrk1] at hσ_rk2
        omega
      have hSameHalf : ∀ σ_a ∈ arrRealizable planes 1, ∀ σ_b ∈ arrRealizable planes 1,
          arrSignLe τ₁ σ_a → arrSignLe τ₁ σ_b →
          (arrBary planes 1 σ_a) 2 = 0 → (arrBary planes 1 σ_b) 2 = 0 →
          0 < inner ℝ n_raw (arrBary planes 1 σ_a - p₁) *
              inner ℝ n_raw (arrBary planes 1 σ_b - p₁) →
          σ_a = σ_b := by
        intro σ_a hσa_r σ_b hσb_r hlea hleb hza hzb hprod
        let wa := arrBary planes 1 σ_a - p₁
        let wb := arrBary planes 1 σ_b - p₁
        let αa := inner ℝ n_raw wa
        let αb := inner ℝ n_raw wb
        have hαa_ne : αa ≠ 0 := fun h0 => by
          change 0 < αa * αb at hprod; rw [h0, zero_mul] at hprod; linarith
        let κ : ℝ := αb / αa
        have hκ_pos : 0 < κ := by
          have hEq_κ : κ = (αa * αb) / (αa ^ 2) := by dsimp [κ]; field_simp [hαa_ne]
          rw [hEq_κ]
          exact div_pos hprod (sq_pos_of_ne_zero hαa_ne)
        let u_diff := wb - κ • wa
        have hu_z0 : u_diff 2 = 0 := by
          change ((arrBary planes 1 σ_b) 2 - 0) - κ * ((arrBary planes 1 σ_a) 2 - 0) = 0
          rw [hza, hzb]; ring
        have hu_n0 : inner ℝ u_diff n_raw = 0 := by
          rw [real_inner_comm]
          dsimp [u_diff]
          rw [inner_sub_right, inner_smul_right]
          change αb - (αb / αa) * αa = 0
          field_simp [hαa_ne]; ring
        have hu_dir : u_diff ∈ arrDirSubmod planes τ₁ := by
          rw [hDir_τ1, hDecomp2D u_diff hu_z0, hu_n0, zero_div, zero_smul, add_zero]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self d)
        funext i
        by_cases hi1 : τ₁ i = 1
        · have hp1_eq : inner ℝ (planes[i.val]'i.isLt).1 p₁ = (planes[i.val]'i.isLt).2 := by
            rw [← hSign1]; exact hi1
          have hu0 := hu_dir i hi1
          dsimp [u_diff, wa, wb] at hu0
          rw [inner_sub_right, inner_smul_right, inner_sub_right, inner_sub_right, hp1_eq] at hu0
          have hrel_ab : inner ℝ (planes[i.val]'i.isLt).1 (arrBary planes 1 σ_b) -
              (planes[i.val]'i.isLt).2 =
              κ * (inner ℝ (planes[i.val]'i.isLt).1 (arrBary planes 1 σ_a) -
                (planes[i.val]'i.isLt).2) := by linarith
          rw [← (hBaryRel σ_a hσa_r).2, ← (hBaryRel σ_b hσb_r).2]
          by_cases hlt_a : inner ℝ (planes[i.val]'i.isLt).1 (arrBary planes 1 σ_a) <
              (planes[i.val]'i.isLt).2
          · have hlt_b : inner ℝ (planes[i.val]'i.isLt).1 (arrBary planes 1 σ_b) <
                (planes[i.val]'i.isLt).2 := by
              have : κ * (inner ℝ (planes[i.val]'i.isLt).1 (arrBary planes 1 σ_a) -
                (planes[i.val]'i.isLt).2) < 0 := mul_neg_of_pos_of_neg hκ_pos (by linarith)
              linarith
            rw [(hSign0 _ i).mpr hlt_a, (hSign0 _ i).mpr hlt_b]
          · by_cases heq_a : inner ℝ (planes[i.val]'i.isLt).1 (arrBary planes 1 σ_a) =
                (planes[i.val]'i.isLt).2
            · have heq_b : inner ℝ (planes[i.val]'i.isLt).1 (arrBary planes 1 σ_b) =
                  (planes[i.val]'i.isLt).2 := by
                rw [heq_a, sub_self, mul_zero] at hrel_ab; linarith
              rw [(hSign1 _ i).mpr heq_a, (hSign1 _ i).mpr heq_b]
            · have hgt_a : (planes[i.val]'i.isLt).2 <
                  inner ℝ (planes[i.val]'i.isLt).1 (arrBary planes 1 σ_a) :=
                lt_of_le_of_ne (not_lt.mp hlt_a) (Ne.symm heq_a)
              have hgt_b : (planes[i.val]'i.isLt).2 <
                  inner ℝ (planes[i.val]'i.isLt).1 (arrBary planes 1 σ_b) := by
                have : 0 < κ * (inner ℝ (planes[i.val]'i.isLt).1 (arrBary planes 1 σ_a) -
                  (planes[i.val]'i.isLt).2) := mul_pos hκ_pos (by linarith)
                linarith
              rw [(hSign2 _ i).mpr hgt_a, (hSign2 _ i).mpr hgt_b]
        · rcases hlea i with ha | ha
          · rcases hleb i with hb | hb
            · exact ha.symm.trans hb
            · exact absurd hb hi1
          · exact absurd ha hi1
      have huL_ne : inner ℝ n_raw (arrBary planes 1 τ₂_L - p₁) ≠ 0 :=
        hNraw_ne0 τ₂_L hτ2L_r hrL2 hle12L hb2L_z0
      have huR_ne : inner ℝ n_raw (arrBary planes 1 τ₂_R - p₁) ≠ 0 :=
        hNraw_ne0 τ₂_R hτ2R_r hrR2 hle12R hb2R_z0
      have hProd_neg : inner ℝ n_raw (arrBary planes 1 τ₂_L - p₁) *
          inner ℝ n_raw (arrBary planes 1 τ₂_R - p₁) < 0 := by
        have hle0 : inner ℝ n_raw (arrBary planes 1 τ₂_L - p₁) *
            inner ℝ n_raw (arrBary planes 1 τ₂_R - p₁) ≤ 0 := by
          by_contra hgt
          exact hne_2LR (hSameHalf τ₂_L hτ2L_r τ₂_R hτ2R_r hle12L hle12R hb2L_z0 hb2R_z0 (not_le.mp hgt))
        exact lt_of_le_of_ne hle0 (mul_ne_zero huL_ne huR_ne)
      let n_perp := chsAfEdgePerp planes Δ_L u v
      have hPerp_signs : inner ℝ n_perp (arrBary planes 1 τ₂_L - p₁) < 0 ∧
          0 < inner ℝ n_perp (arrBary planes 1 τ₂_R - p₁) := by
        dsimp [n_perp, chsAfEdgePerp]
        change inner ℝ (if @decide (inner ℝ n_raw (arrBary planes 1 τ₂_L - p₁) < 0) _
          then n_raw else -n_raw) (arrBary planes 1 τ₂_L - p₁) < 0 ∧
          0 < inner ℝ (if @decide (inner ℝ n_raw (arrBary planes 1 τ₂_L - p₁) < 0) _
          then n_raw else -n_raw) (arrBary planes 1 τ₂_R - p₁)
        by_cases hneg : inner ℝ n_raw (arrBary planes 1 τ₂_L - p₁) < 0
        · rw [if_pos (@decide_eq_true _ _ hneg)]
          exact ⟨hneg, by nlinarith⟩
        · rw [if_neg (fun hd => hneg (@of_decide_eq_true _ _ hd))]
          have hpos : 0 < inner ℝ n_raw (arrBary planes 1 τ₂_L - p₁) :=
            lt_of_le_of_ne (not_lt.mp hneg) huL_ne.symm
          rw [inner_neg_left, inner_neg_left]
          exact ⟨by linarith, by nlinarith⟩
      have hPerp_prod_eq : ∀ x y : R3,
          inner ℝ n_perp x * inner ℝ n_perp y = inner ℝ n_raw x * inner ℝ n_raw y := by
        intro x y
        dsimp only [n_perp, chsAfEdgePerp]
        change inner ℝ (if @decide (inner ℝ n_raw (arrBary planes 1 τ₂_L - p₁) < 0) _
          then n_raw else -n_raw) x *
          inner ℝ (if @decide (inner ℝ n_raw (arrBary planes 1 τ₂_L - p₁) < 0) _
          then n_raw else -n_raw) y = _
        split_ifs
        · rfl
        · rw [inner_neg_left, inner_neg_left]; ring
      have hFloor_exh : ∀ σ₂ ∈ arrRealizable planes 1,
          arrRank planes σ₂ = 2 → arrSignLe τ₁ σ₂ → (arrBary planes 1 σ₂) 2 = 0 →
          σ₂ = τ₂_L ∨ σ₂ = τ₂_R := by
        intro σ₂ hσ₂_r hσ₂_rk2 hle_σ2 hbσ2_z0
        have huσ_raw : inner ℝ n_raw (arrBary planes 1 σ₂ - p₁) ≠ 0 :=
          hNraw_ne0 σ₂ hσ₂_r hσ₂_rk2 hle_σ2 hbσ2_z0
        have huσ_perp : inner ℝ n_perp (arrBary planes 1 σ₂ - p₁) ≠ 0 := by
          intro h0
          have hsq := hPerp_prod_eq (arrBary planes 1 σ₂ - p₁) (arrBary planes 1 σ₂ - p₁)
          rw [h0, zero_mul] at hsq
          exact (mul_ne_zero huσ_raw huσ_raw) hsq.symm
        rcases lt_or_gt_of_ne huσ_perp with hlt | hgt
        · left
          apply hSameHalf σ₂ hσ₂_r τ₂_L hτ2L_r hle_σ2 hle12L hbσ2_z0 hb2L_z0
          rw [← hPerp_prod_eq]
          exact mul_pos_of_neg_of_neg hlt hPerp_signs.1
        · right
          apply hSameHalf σ₂ hσ₂_r τ₂_R hτ2R_r hle_σ2 hle12R hbσ2_z0 hb2R_z0
          rw [← hPerp_prod_eq]
          exact mul_pos hgt hPerp_signs.2
      exact ⟨hτ0_r, hτ1_r, hrk0, hrk1, hle01, hb_τ0, hb_τ1, hv_Uann,
        hτ2L_base, hτ2R_base, hle12L, hle12R, hTriSet_L, hTriSet_R,
        hPerp_signs.1, hPerp_signs.2, hFloor_exh⟩
  have hPart3 :
      ∀ (planes : List (R3 × ℝ)) (C₂ C₂_rim : List (ℝ × ℝ)) (ε₀ : ℝ) (isPos : Bool)
        (Δ_L Δ_R : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (u v : ℝ × ℝ),
        jordanDisk2D C₂_rim ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
        IsOpen (jordanInt2D C₂_rim \ jordanDisk2D C₂) →
        0 < ε₀ → ε₀ < 1 →
        HasCubeGridPlanes planes 1 1 →
        ArrPosetDiamondAndCarrierSpec planes 1 1 →
        ChsAfBaseLiftSpec planes C₂ C₂_rim ε₀ isPos →
        Δ_L ∈ chsBuildBaseT0 planes C₂ C₂_rim →
        Δ_R ∈ chsBuildBaseT0 planes C₂ C₂_rim →
        chsAfTriFace2 planes Δ_L ≠ chsAfTriFace2 planes Δ_R →
        (let p₀ := mkCubePt u 0
         let p₁ := mkCubePt v 0
         let τ₀ := arrPtSign planes p₀
         let τ₁ := arrPtSign planes p₁
         let τ₂_L := chsAfTriFace2 planes Δ_L
         let τ₂_R := chsAfTriFace2 planes Δ_R
         let n_perp := chsAfEdgePerp planes Δ_L u v
         let sgn : ℝ := if isPos then 1 else -1
         let tets := chsBuildHalfTets planes C₂ C₂_rim ε₀ isPos
         let fan := chsAfEdgeFan planes isPos Δ_L Δ_R u v
         τ₀ ∈ arrRealizable planes 1 →
         τ₁ ∈ arrRealizable planes 1 →
         arrRank planes τ₀ = 0 →
         arrRank planes τ₁ = 1 →
         arrSignLe τ₀ τ₁ →
         arrBary planes 1 τ₀ = p₀ →
         arrBary planes 1 τ₁ = p₁ →
         v ∈ jordanInt2D C₂_rim \ jordanDisk2D C₂ →
         τ₂_L ∈ chsBaseFaces2 planes C₂ C₂_rim →
         τ₂_R ∈ chsBaseFaces2 planes C₂ C₂_rim →
         arrSignLe τ₁ τ₂_L →
         arrSignLe τ₁ τ₂_R →
         ({mkCubePt Δ_L.1 0, mkCubePt Δ_L.2.1 0, mkCubePt Δ_L.2.2 0} : Set R3) =
           {p₀, p₁, arrBary planes 1 τ₂_L} →
         ({mkCubePt Δ_R.1 0, mkCubePt Δ_R.2.1 0, mkCubePt Δ_R.2.2 0} : Set R3) =
           {p₀, p₁, arrBary planes 1 τ₂_R} →
         inner ℝ n_perp (arrBary planes 1 τ₂_L - p₁) < 0 →
         0 < inner ℝ n_perp (arrBary planes 1 τ₂_R - p₁) →
         (∀ σ₂ ∈ arrRealizable planes 1,
           arrRank planes σ₂ = 2 → arrSignLe τ₁ σ₂ → (arrBary planes 1 σ₂) 2 = 0 →
           σ₂ = τ₂_L ∨ σ₂ = τ₂_R) →
         1 ≤ fan.length ∧
         fan.Nodup ∧
         (∀ w ∈ fan, 0 < sgn * (w 2)) ∧
         (∀ h0 : 0 < fan.length, fan[0]'h0 = chsAfMainApex planes isPos Δ_L) ∧
         (∀ hL : fan.length - 1 < fan.length, fan[fan.length - 1]'hL = chsAfMainApex planes isPos Δ_R) ∧
         (∀ (j : ℕ) (hj : j + 1 < fan.length),
           ∃ T ∈ tets, tetVertSet3 T =
             {mkCubePt u 0, mkCubePt v 0, fan[j]'(Nat.lt_of_succ_lt hj), fan[j + 1]'hj}) ∧
         (∀ T ∈ tets, ({mkCubePt u 0, mkCubePt v 0} : Set R3) ⊆ tetVertSet3 T →
           tetVertSet3 T = {mkCubePt Δ_L.1 0, mkCubePt Δ_L.2.1 0, mkCubePt Δ_L.2.2 0, chsAfMainApex planes isPos Δ_L} ∨
           tetVertSet3 T = {mkCubePt Δ_R.1 0, mkCubePt Δ_R.2.1 0, mkCubePt Δ_R.2.2 0, chsAfMainApex planes isPos Δ_R} ∨
           ∃ (j : ℕ) (hj : j + 1 < fan.length),
             tetVertSet3 T =
               {mkCubePt u 0, mkCubePt v 0, fan[j]'(Nat.lt_of_succ_lt hj), fan[j + 1]'hj})) := by
    classical
    intro planes C₂ C₂_rim ε₀ isPos Δ_L Δ_R u v
      hRim_sub hU_open hε₀ hε₀_lt1 hGrid hArr hLift _hΔ_L _hΔ_R hne_2LR
      p₀ p₁ τ₀ τ₁ τ₂_L τ₂_R n_perp sgn tets fan
      hτ0_r hτ1_r hrk0 hrk1 hle01 hb_τ0 hb_τ1 hv_U hτ2L_base hτ2R_base
      hle12L hle12R hTriSet_L hTriSet_R hPerp_L hPerp_R hFloor_exh
    let U_ann : Set (ℝ × ℝ) := jordanInt2D C₂_rim \ jordanDisk2D C₂
    let chambers := chsHalfChambers planes C₂ C₂_rim ε₀ isPos
    let V_half : Set R3 := {y : R3 | (y 0, y 1) ∈ U_ann ∧ 0 < sgn * (y 2) ∧ |y 2| < ε₀}
    let e_z : R3 := BraidClosure.mkR3 0 0 sgn
    let d : R3 := p₁ - p₀
    let L : ℝ := inner ℝ n_perp n_perp
    change τ₂_L ≠ τ₂_R at hne_2LR
    have hSet4_union : ∀ (x₁ x₂ x₃ w : R3),
        ({x₁, x₂, x₃, w} : Set R3) = ({x₁, x₂, x₃} : Set R3) ∪ {w} := by
      intro x₁ x₂ x₃ w; ext y
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun h => h.elim (Or.inl ∘ Or.inl) (fun h => h.elim (Or.inl ∘ Or.inr ∘ Or.inl)
        (fun h => h.elim (Or.inl ∘ Or.inr ∘ Or.inr) Or.inr)),
        fun h => h.elim (fun h => h.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inl)
          (Or.inr ∘ Or.inr ∘ Or.inl))) (Or.inr ∘ Or.inr ∘ Or.inr)⟩
    have hSet4_swap : ∀ (x₁ x₂ x₃ x₄ : R3),
        ({x₁, x₂, x₃, x₄} : Set R3) = {x₁, x₂, x₄, x₃} := by
      intro x₁ x₂ x₃ x₄; ext y
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun h => h.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inl)
        (fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inr) (Or.inr ∘ Or.inr ∘ Or.inl))),
        fun h => h.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inl)
        (fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inr) (Or.inr ∘ Or.inr ∘ Or.inl)))⟩
    have hsgn_sq : sgn * sgn = 1 := by dsimp [sgn]; cases isPos <;> norm_num
    have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; cases isPos <;> norm_num
    have hsgn_ne : sgn ≠ 0 := by dsimp [sgn]; cases isPos <;> norm_num
    have hInner3 : ∀ x y : R3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
      intro x y
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial]
      change y 0 * x 0 + y 1 * x 1 + y 2 * x 2 = x 0 * y 0 + x 1 * y 1 + x 2 * y 2
      ring
    have hSign0 : ∀ (x : R3) (i : Fin planes.length),
        arrPtSign planes x i = 0 ↔
          inner ℝ (planes[i.val]'i.isLt).1 x < (planes[i.val]'i.isLt).2 := by
      intro x i; dsimp [arrPtSign]
      split_ifs with h1 h2
      · exact ⟨fun _ => h1, fun _ => rfl⟩
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h (not_lt.mpr (le_of_eq h2.symm))⟩
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩
    have hSign1 : ∀ (x : R3) (i : Fin planes.length),
        arrPtSign planes x i = 1 ↔
          inner ℝ (planes[i.val]'i.isLt).1 x = (planes[i.val]'i.isLt).2 := by
      intro x i; dsimp [arrPtSign]
      split_ifs with h1 h2
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h (ne_of_lt h1)⟩
      · exact ⟨fun _ => h2, fun _ => rfl⟩
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h h2⟩
    have hSign2 : ∀ (x : R3) (i : Fin planes.length),
        arrPtSign planes x i = 2 ↔
          (planes[i.val]'i.isLt).2 < inner ℝ (planes[i.val]'i.isLt).1 x := by
      intro x i; dsimp [arrPtSign]
      split_ifs with h1 h2
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h (not_lt_of_gt h1)⟩
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h2 (ne_of_gt h)⟩
      · exact ⟨fun _ => lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2), fun _ => rfl⟩
    have hBaryRel : ∀ σ ∈ arrRealizable planes 1,
        arrBary planes 1 σ ∈ closedCube3 1 ∧ arrPtSign planes (arrBary planes 1 σ) = σ :=
      fun σ hσ => (hArr.2.2.2.2.2.2.2.2.2.1 σ hσ).2.2.1
    have hz0_in_planes : (BraidClosure.mkR3 0 0 1, (0 : ℝ)) ∈ planes := by
      apply hGrid.2.2.2
      unfold arrGridPlanes
      refine List.mem_flatMap.mpr ⟨⟨2, by decide⟩, List.mem_finRange _, ?_⟩
      refine List.mem_map.mpr ⟨(1 : ℝ), by simp [List.range_succ], ?_⟩
      apply Prod.ext
      · ext j; fin_cases j <;> rfl
      · norm_num
    rcases List.mem_iff_getElem.mp hz0_in_planes with ⟨idx_z0, hidx_z0, hz0_eq⟩
    let i_z0 : Fin planes.length := ⟨idx_z0, hidx_z0⟩
    have hi_z0_1 : (planes[i_z0.val]'i_z0.isLt).1 = BraidClosure.mkR3 0 0 1 := congrArg Prod.fst hz0_eq
    have hi_z0_2 : (planes[i_z0.val]'i_z0.isLt).2 = 0 := congrArg Prod.snd hz0_eq
    have hInner_z0 : ∀ x : R3, inner ℝ (planes[i_z0.val]'i_z0.isLt).1 x = x 2 := by
      intro x; rw [hi_z0_1, hInner3]
      change (0 : ℝ) * x 0 + 0 * x 1 + 1 * x 2 = x 2; ring
    have hp1_ne_p0 : p₁ ≠ p₀ := by
      intro h
      have hτ : τ₁ = τ₀ := congrArg (arrPtSign planes) h
      rw [hτ, hrk0] at hrk1; omega
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr hp1_ne_p0
    have hd_z0 : d 2 = 0 := by change (0 : ℝ) - 0 = 0; ring
    have hn_perp_cases : n_perp = BraidClosure.mkR3 (-d 1) (d 0) 0 ∨
        n_perp = -BraidClosure.mkR3 (-d 1) (d 0) 0 := by
      let cond : Bool := @decide
        (inner ℝ (BraidClosure.mkR3 (-d 1) (d 0) 0) (arrBary planes 1 τ₂_L - p₁) < 0)
        (Classical.propDecidable _)
      have hEq_np : n_perp =
        if cond = true then BraidClosure.mkR3 (-d 1) (d 0) 0 else -BraidClosure.mkR3 (-d 1) (d 0) 0 := rfl
      rw [hEq_np]
      by_cases h : cond = true
      · left; rw [if_pos h]
      · right; rw [if_neg h]
    have hn_perp_z0 : n_perp 2 = 0 := by
      rcases hn_perp_cases with h | h <;> (rw [h]; simp [BraidClosure.mkR3])
    have hL_eq : L = d 0 ^ 2 + d 1 ^ 2 := by
      dsimp [L]
      rcases hn_perp_cases with h | h
      · rw [h, hInner3]; change (-d 1) * (-d 1) + d 0 * d 0 + 0 * 0 = _; ring
      · rw [h, inner_neg_left, inner_neg_right, neg_neg, hInner3]
        change (-d 1) * (-d 1) + d 0 * d 0 + 0 * 0 = _; ring
    have hL_pos : 0 < L := by
      rw [hL_eq]
      by_contra hle
      have h0 : d 0 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
      have h1 : d 1 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
      apply hd_ne
      ext j; fin_cases j
      · exact h0
      · exact h1
      · exact hd_z0
    have hL_ne : L ≠ 0 := ne_of_gt hL_pos
    have hOrth_dn : inner ℝ n_perp d = 0 := by
      rcases hn_perp_cases with h | h
      · rw [h, hInner3, hd_z0]; change (-d 1) * d 0 + d 0 * d 1 + 0 * 0 = 0; ring
      · rw [h, inner_neg_left, hInner3, hd_z0]; change -((-d 1) * d 0 + d 0 * d 1 + 0 * 0) = 0; ring
    have hOrth_ne : inner ℝ n_perp e_z = 0 := by
      rw [hInner3, hn_perp_z0]; change n_perp 0 * 0 + n_perp 1 * 0 + 0 * sgn = 0; ring
    have hInner_ez : ∀ x : R3, inner ℝ x e_z = sgn * (x 2) := by
      intro x; rw [hInner3]; change x 0 * 0 + x 1 * 0 + x 2 * sgn = sgn * x 2; ring
    have hDecomp3D : ∀ w : R3,
        w = (inner ℝ w d / L) • d + (inner ℝ w n_perp / L) • n_perp + (inner ℝ w e_z) • e_z := by
      intro w
      have hwd : inner ℝ w d = w 0 * d 0 + w 1 * d 1 := by
        rw [hInner3, hd_z0]; ring
      have hwe : inner ℝ w e_z = sgn * (w 2) := hInner_ez w
      have hwn_term : (inner ℝ w n_perp / L) • n_perp =
          ((w 0 * (-d 1) + w 1 * d 0) / L) • BraidClosure.mkR3 (-d 1) (d 0) 0 := by
        rcases hn_perp_cases with h | h
        · rw [h]
          have h1 : inner ℝ w (BraidClosure.mkR3 (-d 1) (d 0) 0) = w 0 * (-d 1) + w 1 * d 0 := by
            rw [hInner3]; change w 0 * (-d 1) + w 1 * d 0 + w 2 * 0 = _; ring
          rw [h1]
        · rw [h, inner_neg_right, smul_neg]
          have h1 : inner ℝ w (BraidClosure.mkR3 (-d 1) (d 0) 0) = w 0 * (-d 1) + w 1 * d 0 := by
            rw [hInner3]; change w 0 * (-d 1) + w 1 * d 0 + w 2 * 0 = _; ring
          rw [h1]
          ext j; simp [PiLp.smul_apply]; ring
      rw [hwd, hwe, hwn_term, hL_eq]
      ext j; fin_cases j
      · change w 0 = ((w 0 * d 0 + w 1 * d 1) / (d 0 ^ 2 + d 1 ^ 2)) * d 0 +
          ((w 0 * (-d 1) + w 1 * d 0) / (d 0 ^ 2 + d 1 ^ 2)) * (-d 1) + (sgn * w 2) * 0
        rw [ ← hL_eq ]; field_simp [hL_ne]; rw [hL_eq]; ring
      · change w 1 = ((w 0 * d 0 + w 1 * d 1) / (d 0 ^ 2 + d 1 ^ 2)) * d 1 +
          ((w 0 * (-d 1) + w 1 * d 0) / (d 0 ^ 2 + d 1 ^ 2)) * d 0 + (sgn * w 2) * 0
        rw [ ← hL_eq ]; field_simp [hL_ne]; rw [hL_eq]; ring
      · change w 2 = ((w 0 * d 0 + w 1 * d 1) / (d 0 ^ 2 + d 1 ^ 2)) * d 2 +
          ((w 0 * (-d 1) + w 1 * d 0) / (d 0 ^ 2 + d 1 ^ 2)) * 0 + (sgn * w 2) * sgn
        rw [hd_z0, show (sgn * w 2) * sgn = w 2 * (sgn * sgn) by ring, hsgn_sq]; ring
    have hd_mem_dir : d ∈ arrDirSubmod planes τ₁ := by
      intro i hi1
      have hp1_eq : inner ℝ (planes[i.val]'i.isLt).1 p₁ = (planes[i.val]'i.isLt).2 :=
        (hSign1 p₁ i).mp hi1
      have hτ0_i1 : τ₀ i = 1 := by
        rcases hle01 i with h | h
        · rw [h, hi1]
        · exact h
      have hp0_eq : inner ℝ (planes[i.val]'i.isLt).1 p₀ = (planes[i.val]'i.isLt).2 :=
        (hSign1 p₀ i).mp hτ0_i1
      dsimp [d]; rw [inner_sub_right, hp1_eq, hp0_eq, sub_self]
    have hDir_τ1 : arrDirSubmod planes τ₁ = ℝ ∙ d := by
      have hSub_d : (ℝ ∙ d) ≤ arrDirSubmod planes τ₁ := by
        intro x hx
        rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
        exact Submodule.smul_mem _ c hd_mem_dir
      refine (Submodule.eq_of_le_of_finrank_eq hSub_d ?_).symm
      rw [finrank_span_singleton hd_ne]
      exact hrk1.symm
    let aCoeff : Fin planes.length → ℝ := fun i => inner ℝ (planes[i.val]'i.isLt).1 n_perp / L
    let bCoeff : Fin planes.length → ℝ := fun i => inner ℝ (planes[i.val]'i.isLt).1 e_z
    let slopePt : R3 → ℝ := fun x => inner ℝ n_perp (x - p₁) / (sgn * (x 2))
    have hPlaneDecomp : ∀ i : Fin planes.length, τ₁ i = 1 →
        (planes[i.val]'i.isLt).1 = (aCoeff i) • n_perp + (bCoeff i) • e_z ∧
        (aCoeff i ≠ 0 ∨ bCoeff i ≠ 0) ∧
        (∀ x : R3,
          inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2 =
            aCoeff i * inner ℝ n_perp (x - p₁) + bCoeff i * (sgn * (x 2))) ∧
        (∀ x : R3, 0 < sgn * (x 2) →
          inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2 =
            (sgn * (x 2)) * (aCoeff i * slopePt x + bCoeff i)) := by
      intro i hi1
      let n_i := (planes[i.val]'i.isLt).1
      let c_i := (planes[i.val]'i.isLt).2
      have hnd0 : inner ℝ n_i d = 0 := hd_mem_dir i hi1
      have hp1_eq : inner ℝ n_i p₁ = c_i := (hSign1 p₁ i).mp hi1
      have hn_eq : n_i = (aCoeff i) • n_perp + (bCoeff i) • e_z := by
        have hd3 := hDecomp3D n_i
        rw [hnd0, zero_div, zero_smul, zero_add] at hd3
        exact hd3
      have hab_ne : aCoeff i ≠ 0 ∨ bCoeff i ≠ 0 := by
        by_contra hboth
        push_neg at hboth
        have h0 : n_i = 0 := by rw [hn_eq, hboth.1, hboth.2, zero_smul, zero_smul, add_zero]
        exact hGrid.2.2.1 _ (List.getElem_mem _) h0
      have hexp : ∀ x : R3, inner ℝ n_i x - c_i =
          aCoeff i * inner ℝ n_perp (x - p₁) + bCoeff i * (sgn * (x 2)) := by
        intro x
        have h1 : inner ℝ n_i x - c_i = inner ℝ n_i (x - p₁) := by
          rw [inner_sub_right, hp1_eq]
        rw [h1, hn_eq, inner_add_left, inner_smul_left, inner_smul_left]
        simp only [conj_trivial]
        have hez_xp1 : inner ℝ e_z (x - p₁) = sgn * (x 2) := by
          rw [real_inner_comm, hInner_ez]
          change sgn * (x 2 - 0) = sgn * (x 2); ring
        rw [hez_xp1]
      refine ⟨hn_eq, hab_ne, hexp, ?_⟩
      intro x hpos
      have h1 : (sgn * x 2) * (aCoeff i * slopePt x + bCoeff i) =
          aCoeff i * ((sgn * x 2) * (inner ℝ n_perp (x - p₁) / (sgn * x 2))) +
          bCoeff i * (sgn * x 2) := by dsimp only [slopePt]; ring
      rw [hexp x, h1, mul_div_cancel₀ _ (ne_of_gt hpos)]
    have hSignVal : ∀ val : ℝ,
        (if @decide (val < 0) (Classical.propDecidable _) then (0 : Fin 3)
         else if @decide (val = 0) (Classical.propDecidable _) then 1 else 2) =
        if val < 0 then 0 else if val = 0 then 1 else 2 := by
      intro val
      by_cases hlt : val < 0
      · rw [if_pos (@decide_eq_true _ _ hlt), if_pos hlt]
      · rw [if_neg (fun hd => hlt (@of_decide_eq_true _ _ hd)), if_neg hlt]
        by_cases heq : val = 0
        · rw [if_pos (@decide_eq_true _ _ heq), if_pos heq]
        · rw [if_neg (fun hd => heq (@of_decide_eq_true _ _ hd)), if_neg heq]
    let Φ_ray : ℝ → ArrSign planes.length := chsAfSlopeSign planes isPos τ₁ n_perp
    have hRay_le : ∀ s : ℝ, arrSignLe τ₁ (Φ_ray s) := by
      intro s i
      dsimp only [Φ_ray, chsAfSlopeSign]
      by_cases hi1 : τ₁ i = 1
      · exact Or.inr hi1
      · rw [if_neg hi1]; exact Or.inl rfl
    have hRay_recover : ∀ (σ : ArrSign planes.length) (x : R3),
        x ∈ arrRelInt planes 1 σ → arrSignLe τ₁ σ → 0 < sgn * (x 2) →
        σ = Φ_ray (slopePt x) := by
      intro σ x hx_rel hle_σ hz_pos
      funext i
      dsimp only [Φ_ray, chsAfSlopeSign]
      by_cases hi1 : τ₁ i = 1
      · rw [if_pos hi1, ← hx_rel.2]
        have hfac := (hPlaneDecomp i hi1).2.2.2 x hz_pos
        let val := aCoeff i * slopePt x + bCoeff i
        change arrPtSign planes x i =
          if @decide (val < 0) (Classical.propDecidable _) then 0
          else if @decide (val = 0) (Classical.propDecidable _) then 1
          else 2
        by_cases hv_lt : val < 0
        · rw [if_pos (@decide_eq_true _ _ hv_lt), hSign0]
          have : (sgn * x 2) * val < 0 := mul_neg_of_pos_of_neg hz_pos hv_lt
          linarith
        · rw [if_neg (fun hd => hv_lt (@of_decide_eq_true _ _ hd))]
          by_cases hv_eq : val = 0
          · rw [if_pos (@decide_eq_true _ _ hv_eq), hSign1]
            have : (sgn * x 2) * val = 0 := by rw [hv_eq, mul_zero]
            linarith
          · rw [if_neg (fun hd => hv_eq (@of_decide_eq_true _ _ hd)), hSign2]
            have hv_gt : 0 < val := lt_of_le_of_ne (not_lt.mp hv_lt) (Ne.symm hv_eq)
            have : 0 < (sgn * x 2) * val := mul_pos hz_pos hv_gt
            linarith
      · rw [if_neg hi1]
        rcases hle_σ i with h | h
        · exact h.symm
        · exact absurd h hi1
    have hp1_rel : p₁ ∈ arrRelInt planes 1 τ₁ :=
      hb_τ1 ▸ (hArr.2.2.2.2.2.2.2.2.2.1 τ₁ hτ1_r).2.2.1
    obtain ⟨ε_p1, hε_p1, hC9_p1, _⟩ := hArr.2.2.2.2.2.2.2.2.1 τ₁ hτ1_r p₁ hp1_rel
    have hv_sq : |v.1| < 1 ∧ |v.2| < 1 := hRim_sub (Or.inr hv_U.1)
    have hp1_open : ∀ j : Fin 3, |p₁ j| < 1 := by
      intro j; fin_cases j
      · exact hv_sq.1
      · exact hv_sq.2
      · change |(0 : ℝ)| < 1; norm_num
    have hCont_coord : ∀ j : Fin 3, Continuous (fun y : R3 => y j) :=
      fun j => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j
    let O_p1 : Set R3 :=
      ((fun y : R3 => (y 0, y 1)) ⁻¹' U_ann) ∩
      (⋂ j : Fin 3, {y : R3 | |y j| < 1}) ∩
      Metric.ball p₁ ε_p1
    have hOpen_Op1 : IsOpen O_p1 :=
      ((hU_open.preimage ((hCont_coord 0).prodMk (hCont_coord 1))).inter
        (isOpen_iInter_of_finite fun j => isOpen_lt (hCont_coord j).abs continuous_const)).inter
        Metric.isOpen_ball
    have hp1_in_Op1 : p₁ ∈ O_p1 :=
      ⟨⟨hv_U, Set.mem_iInter.mpr hp1_open⟩, Metric.mem_ball_self hε_p1⟩
    obtain ⟨r_p1, hr_p1, hBall_Op1⟩ := Metric.isOpen_iff.mp hOpen_Op1 p₁ hp1_in_Op1
    let r_star : ℝ := min r_p1 ε₀
    have hr_star_pos : 0 < r_star := lt_min hr_p1 hε₀
    have hRay_real : ∀ s : ℝ,
        Φ_ray s ∈ arrRealizable planes 1 ∧
        (arrRelInt planes 1 (Φ_ray s) ∩ V_half).Nonempty ∧
        0 < sgn * ((arrBary planes 1 (Φ_ray s)) 2) := by
      intro s
      let w_s : R3 := (s / L) • n_perp + e_z
      have hws_2 : w_s 2 = sgn := by
        change (s / L) * (n_perp 2) + sgn = sgn
        rw [hn_perp_z0, mul_zero, zero_add]
      have hws_norm_ge1 : 1 ≤ ‖w_s‖ := by
        have hle : |w_s 2| ≤ ‖w_s‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w_s 2
        rwa [hws_2, hsgn_abs] at hle
      have hws_pos : 0 < ‖w_s‖ := lt_of_lt_of_le zero_lt_one hws_norm_ge1
      let t : ℝ := r_star / (2 * ‖w_s‖)
      have ht_pos : 0 < t := div_pos hr_star_pos (by positivity)
      have ht_lt_rstar : t < r_star := by
        have h2le : 2 ≤ 2 * ‖w_s‖ := by linarith
        calc t = r_star / (2 * ‖w_s‖) := rfl
          _ ≤ r_star / 2 := div_le_div_of_nonneg_left (le_of_lt hr_star_pos) (by norm_num) h2le
          _ < r_star := by linarith
      let y_s : R3 := p₁ + t • w_s
      have hys_ball : y_s ∈ Metric.ball p₁ r_p1 := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : y_s - p₁ = t • w_s := by dsimp [y_s]; abel
        rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
        have htw : t * ‖w_s‖ = r_star / 2 := by
          dsimp [t]; field_simp [ne_of_gt hws_pos]
        rw [htw]
        have hr2_lt : r_star / 2 < r_star := by linarith
        exact lt_of_lt_of_le hr2_lt (min_le_left _ _)
      have hys_O : y_s ∈ O_p1 := hBall_Op1 hys_ball
      have hys_cube : y_s ∈ closedCube3 1 :=
        fun j => le_of_lt (Set.mem_iInter.mp hys_O.1.2 j)
      have hys_le : arrSignLe τ₁ (arrPtSign planes y_s) :=
        hC9_p1 y_s ⟨hys_O.2, hys_cube⟩
      have hys_2 : y_s 2 = t * sgn := by
        change (0 : ℝ) + t * w_s 2 = t * sgn
        rw [hws_2, zero_add]
      have hys_sgn2 : sgn * (y_s 2) = t := by
        rw [hys_2, show sgn * (t * sgn) = t * (sgn * sgn) by ring, hsgn_sq, mul_one]
      have hys_V : y_s ∈ V_half := by
        refine ⟨hys_O.1.1, ?_, ?_⟩
        · rw [hys_sgn2]; exact ht_pos
        · rw [hys_2, abs_mul, abs_of_pos ht_pos, hsgn_abs, mul_one]
          exact lt_of_lt_of_le ht_lt_rstar (min_le_right _ _)
      have hys_slope : slopePt y_s = s := by
        dsimp [slopePt]
        rw [hys_sgn2]
        have hdiff : y_s - p₁ = t • w_s := by dsimp [y_s]; abel
        rw [hdiff, inner_smul_right]
        have hnw : inner ℝ n_perp w_s = s := by
          dsimp [w_s]
          rw [inner_add_right, inner_smul_right, hOrth_ne, add_zero]
          change (s / L) * L = s
          field_simp [hL_ne]
        rw [hnw]
        exact mul_div_cancel_left₀ s (ne_of_gt ht_pos)
      have hys_real : arrPtSign planes y_s ∈ arrRealizable planes 1 :=
        (hArr.2.2.2.1 y_s hys_cube).1
      have hys_rel : y_s ∈ arrRelInt planes 1 (arrPtSign planes y_s) :=
        (hArr.2.2.2.1 y_s hys_cube).2
      have hEq_ray : arrPtSign planes y_s = Φ_ray s := by
        rw [← hys_slope]
        exact hRay_recover (arrPtSign planes y_s) y_s hys_rel hys_le (hys_sgn2 ▸ ht_pos)
      have hΦ_real : Φ_ray s ∈ arrRealizable planes 1 := hEq_ray ▸ hys_real
      have hy_in_rel : y_s ∈ arrRelInt planes 1 (Φ_ray s) := hEq_ray ▸ hys_rel
      refine ⟨hΦ_real, ⟨y_s, hy_in_rel, hys_V⟩, ?_⟩
      have hb_pt : arrPtSign planes (arrBary planes 1 (Φ_ray s)) = Φ_ray s :=
        (hBaryRel (Φ_ray s) hΦ_real).2
      cases isPos
      · have hsgn_eq : sgn = -1 := rfl
        rw [hsgn_eq] at hys_sgn2 ⊢
        have hy_neg : y_s 2 < 0 := by linarith
        have hiz0 : (Φ_ray s) i_z0 = 0 := by
          rw [← hEq_ray, hSign0, hInner_z0, hi_z0_2]; exact hy_neg
        have hb_neg : (arrBary planes 1 (Φ_ray s)) 2 < 0 := by
          have h : arrPtSign planes (arrBary planes 1 (Φ_ray s)) i_z0 = 0 := by rw [hb_pt, hiz0]
          rwa [hSign0, hInner_z0, hi_z0_2] at h
        linarith
      · have hsgn_eq : sgn = 1 := rfl
        rw [hsgn_eq] at hys_sgn2 ⊢
        have hy_pos : 0 < y_s 2 := by linarith
        have hiz0 : (Φ_ray s) i_z0 = 2 := by
          rw [← hEq_ray, hSign2, hInner_z0, hi_z0_2]; exact hy_pos
        have hb_pos : 0 < (arrBary planes 1 (Φ_ray s)) 2 := by
          have h : arrPtSign planes (arrBary planes 1 (Φ_ray s)) i_z0 = 2 := by rw [hb_pt, hiz0]
          rwa [hSign2, hInner_z0, hi_z0_2] at h
        linarith
    let J₁ := @Finset.filter _ (fun i : Fin planes.length =>
      τ₁ i = 1 ∧ aCoeff i ≠ 0) (Classical.decPred _) Finset.univ
    let S_roots := chsAfSlopeRoots planes isPos τ₁ n_perp
    let k := S_roots.card
    let iso := S_roots.orderIsoOfFin (rfl : S_roots.card = k)
    let s_root : Fin k → ℝ := fun r => (iso r).1
    let t_sample : Fin (k + 1) → ℝ := fun m =>
      if hk : 0 < k then
        if m.val = 0 then s_root ⟨0, hk⟩ - 1
        else if hm : m.val < k then
          (s_root ⟨m.val - 1, by omega⟩ + s_root ⟨m.val, hm⟩) / 2
        else s_root ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ + 1
      else 0
    have hS_roots_mem : ∀ s : ℝ,
        s ∈ S_roots ↔ ∃ i : Fin planes.length, τ₁ i = 1 ∧ aCoeff i ≠ 0 ∧ s = -bCoeff i / aCoeff i := by
      intro s
      dsimp [S_roots, chsAfSlopeRoots]
      rw [(@Finset.mem_image _ _ (Classical.decEq ℝ) _ _ _)]
      constructor
      · rintro ⟨i, hi_J, rfl⟩
        rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hi_J with ⟨_, hi1, ha_ne⟩
        exact ⟨i, hi1, ha_ne, rfl⟩
      · rintro ⟨i, hi1, ha_ne, rfl⟩
        exact ⟨i, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨Finset.mem_univ i, hi1, ha_ne⟩, rfl⟩
    have hRay_eq1_iff : ∀ (s : ℝ) (i : Fin planes.length),
        (Φ_ray s) i = 1 ↔ (τ₁ i = 1 ∧ aCoeff i ≠ 0 ∧ s = -bCoeff i / aCoeff i) := by
      intro s i
      dsimp only [Φ_ray, chsAfSlopeSign]
      by_cases hi1 : τ₁ i = 1
      · rw [if_pos hi1]
        let val := aCoeff i * s + bCoeff i
        change (if @decide (val < 0) (Classical.propDecidable _) then (0 : Fin 3)
          else if @decide (val = 0) (Classical.propDecidable _) then 1 else 2) = 1 ↔ _
        have hval_iff : (if @decide (val < 0) (Classical.propDecidable _) then (0 : Fin 3)
            else if @decide (val = 0) (Classical.propDecidable _) then 1 else 2) = 1 ↔ val = 0 := by
          rw [hSignVal]
          split_ifs with hlt heq
          · exact ⟨fun h => absurd h (by decide), fun h => absurd h (ne_of_lt hlt)⟩
          · exact ⟨fun _ => heq, fun _ => rfl⟩
          · exact ⟨fun h => absurd h (by decide), fun h => absurd h heq⟩
        rw [hval_iff]
        constructor
        · intro hv0
          have hab := (hPlaneDecomp i hi1).2.1
          have ha_ne : aCoeff i ≠ 0 := by
            intro ha0
            have hb0 : bCoeff i = 0 := by dsimp [val] at hv0; rw [ha0, zero_mul, zero_add] at hv0; exact hv0
            rcases hab with ha | hb
            · exact ha ha0
            · exact hb hb0
          refine ⟨hi1, ha_ne, ?_⟩
          rw [eq_div_iff ha_ne]
          dsimp [val] at hv0
          linarith
        · rintro ⟨_, ha_ne, rfl⟩
          dsimp [val]
          field_simp [ha_ne]
          ring
      · rw [if_neg hi1]
        exact ⟨fun h => absurd h hi1, fun h => absurd h.1 hi1⟩
    have hk_pos : 0 < k := by
      have hJ_ne : ∃ i : Fin planes.length, τ₁ i = 1 ∧ aCoeff i ≠ 0 := by
        by_contra hnone
        push_neg at hnone
        have hn_mem : n_perp ∈ arrDirSubmod planes τ₁ := by
          intro i hi1
          have ha0 : aCoeff i = 0 := hnone i hi1
          dsimp [aCoeff] at ha0
          have := (div_eq_zero_iff.mp ha0).resolve_right hL_ne
          exact this
        rw [hDir_τ1] at hn_mem
        rcases Submodule.mem_span_singleton.mp hn_mem with ⟨c, hc⟩
        have h0 : L = 0 :=
          calc L = inner ℝ n_perp n_perp := rfl
            _ = inner ℝ n_perp (c • d) := by rw [hc]
            _ = c * inner ℝ n_perp d := inner_smul_right _ _ _
            _ = 0 := by rw [hOrth_dn, mul_zero]
        exact hL_ne h0
      rcases hJ_ne with ⟨i₀, hi₀_1, ha₀_ne⟩
      have hs_mem : -bCoeff i₀ / aCoeff i₀ ∈ S_roots :=
        (hS_roots_mem _).mpr ⟨i₀, hi₀_1, ha₀_ne, rfl⟩
      exact Finset.card_pos.mpr ⟨_, hs_mem⟩
    have hMono_root : StrictMono s_root := fun a b hab => iso.strictMono hab
    have hSample_lt_iff : ∀ (m : Fin (k + 1)) (r : Fin k),
        (m.val ≤ r.val ↔ t_sample m < s_root r) ∧
        (r.val < m.val ↔ s_root r < t_sample m) := by
      intro m r
      have h_le : m.val ≤ r.val → t_sample m < s_root r := by
        intro hm_le
        dsimp only [t_sample]
        rw [dif_pos hk_pos]
        by_cases hm0 : m.val = 0
        · rw [if_pos hm0]
          have hr0 : s_root ⟨0, hk_pos⟩ ≤ s_root r :=
            hMono_root.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
          linarith
        · rw [if_neg hm0]
          have hm_lt_k : m.val < k := lt_of_le_of_lt hm_le r.isLt
          rw [dif_pos hm_lt_k]
          have hlt_adj : s_root ⟨m.val - 1, by omega⟩ <
              s_root ⟨m.val, hm_lt_k⟩ :=
            hMono_root (Fin.mk_lt_mk.mpr (by omega))
          have hle_mr : s_root ⟨m.val, hm_lt_k⟩ ≤ s_root r :=
            hMono_root.monotone (Fin.mk_le_mk.mpr hm_le)
          linarith
      have h_gt : r.val < m.val → s_root r < t_sample m := by
        intro hr_lt
        dsimp only [t_sample]
        rw [dif_pos hk_pos]
        have hm_ne0 : m.val ≠ 0 := by omega
        rw [if_neg hm_ne0]
        by_cases hm_lt_k : m.val < k
        · rw [dif_pos hm_lt_k]
          have hle_rm : s_root r ≤ s_root ⟨m.val - 1, by omega⟩ :=
            hMono_root.monotone (Fin.mk_le_mk.mpr (by omega))
          have hlt_adj : s_root ⟨m.val - 1, by omega⟩ <
              s_root ⟨m.val, hm_lt_k⟩ :=
            hMono_root (Fin.mk_lt_mk.mpr (by omega))
          linarith
        · rw [dif_neg hm_lt_k]
          have hle_rk : s_root r ≤ s_root ⟨k - 1, Nat.sub_lt hk_pos Nat.zero_lt_one⟩ :=
            hMono_root.monotone (Fin.mk_le_mk.mpr (by omega))
          linarith
      refine ⟨⟨h_le, ?_⟩, ⟨h_gt, ?_⟩⟩
      · intro hlt
        by_contra hnot
        have hgt := h_gt (by omega)
        linarith
      · intro hgt
        by_contra hnot
        have hle := h_le (by omega)
        linarith
    have hNotRoot_rk3 : ∀ s : ℝ, s ∉ S_roots →
        arrRank planes (Φ_ray s) = 3 ∧ Φ_ray s ∈ chambers := by
      intro s hs_not
      have hne1 : ∀ i : Fin planes.length, (Φ_ray s) i ≠ 1 := by
        intro i h1
        obtain ⟨hi1, ha_ne, hs_eq⟩ := (hRay_eq1_iff s i).mp h1
        exact hs_not ((hS_roots_mem s).mpr ⟨i, hi1, ha_ne, hs_eq⟩)
      have htop : arrDirSubmod planes (Φ_ray s) = ⊤ := by
        ext v; simp only [Submodule.mem_top, iff_true]
        intro i hi; exact absurd hi (hne1 i)
      have hrk3 : arrRank planes (Φ_ray s) = 3 := by
        dsimp [arrRank]; rw [htop]
        exact (Submodule.topEquiv.finrank_eq).trans
          (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
      obtain ⟨h_real, h_ne, _⟩ := hRay_real s
      exact ⟨hrk3, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨h_real, hrk3, h_ne⟩⟩
    have hRoot_rk2 : ∀ s ∈ S_roots, arrRank planes (Φ_ray s) = 2 := by
      intro s hs_in
      obtain ⟨i₀, hi₀_1, ha₀_ne, hs_eq⟩ := (hS_roots_mem s).mp hs_in
      have hΦ_i0 : (Φ_ray s) i₀ = 1 := (hRay_eq1_iff s i₀).mpr ⟨hi₀_1, ha₀_ne, hs_eq⟩
      let w_s : R3 := (s / L) • n_perp + e_z
      have hws_2 : w_s 2 = sgn := by
        change (s / L) * (n_perp 2) + sgn = sgn
        rw [hn_perp_z0, mul_zero, zero_add]
      have hws_ne : w_s ≠ 0 := by
        intro h0
        have : w_s 2 = 0 := congrArg (fun x : R3 => x 2) h0
        rw [hws_2] at this
        exact hsgn_ne this
      have hd_in : d ∈ arrDirSubmod planes (Φ_ray s) := by
        intro i hi
        have hτ1_i : τ₁ i = 1 := ((hRay_eq1_iff s i).mp hi).1
        exact hd_mem_dir i hτ1_i
      have hws_in : w_s ∈ arrDirSubmod planes (Φ_ray s) := by
        intro i hi
        obtain ⟨hτ1_i, ha_ne, hs_root_i⟩ := (hRay_eq1_iff s i).mp hi
        have hn_eq := (hPlaneDecomp i hτ1_i).1
        rw [hn_eq]
        dsimp [w_s]
        rw [inner_add_left, inner_smul_left, inner_smul_left, inner_add_right,
          inner_smul_right, inner_add_right, inner_smul_right]
        simp only [conj_trivial]
        have hez_perp : inner ℝ e_z n_perp = 0 := by rw [real_inner_comm]; exact hOrth_ne
        have hez_ez : inner ℝ e_z e_z = 1 := by
          rw [hInner3]; change (0 : ℝ) * 0 + 0 * 0 + sgn * sgn = 1; linarith [hsgn_sq]
        rw [hOrth_ne, hez_perp, hez_ez]
        change aCoeff i * ((s / L) * L + 0) + bCoeff i * ((s / L) * 0 + 1) = 0
        rw [hs_root_i]
        field_simp [hL_ne, ha_ne]
        ring
      have hInf_bot : (ℝ ∙ d) ⊓ (ℝ ∙ w_s) = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        rcases Submodule.mem_inf.mp hx with ⟨hxd, hxw⟩
        rcases Submodule.mem_span_singleton.mp hxd with ⟨α, rfl⟩
        rcases Submodule.mem_span_singleton.mp hxw with ⟨β, hβ⟩
        have hz : (β • w_s) 2 = (α • d) 2 := congrArg (fun y : R3 => y 2) hβ
        change β * (w_s 2) = α * (d 2) at hz
        rw [hws_2, hd_z0, mul_zero] at hz
        have hβ0 : β = 0 := (mul_eq_zero.mp hz).resolve_right hsgn_ne
        rw [← hβ, hβ0, zero_smul]
        exact Submodule.zero_mem ⊥
      have hSup_rk2 : Module.finrank ℝ ↥((ℝ ∙ d) ⊔ (ℝ ∙ w_s)) = 2 := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ d) (ℝ ∙ w_s)
        rw [hInf_bot, finrank_bot, add_zero,
          finrank_span_singleton hd_ne, finrank_span_singleton hws_ne] at h
        omega
      have hSup_le : (ℝ ∙ d) ⊔ (ℝ ∙ w_s) ≤ arrDirSubmod planes (Φ_ray s) := by
        refine sup_le ?_ ?_
        · intro x hx
          rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
          exact Submodule.smul_mem _ c hd_in
        · intro x hx
          rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
          exact Submodule.smul_mem _ c hws_in
      have hrk_ge2 : 2 ≤ arrRank planes (Φ_ray s) := by
        dsimp [arrRank]
        rw [← hSup_rk2]
        exact Submodule.finrank_mono hSup_le
      have hΦ_real : Φ_ray s ∈ arrRealizable planes 1 := (hRay_real s).1
      have hrk_le3 : arrRank planes (Φ_ray s) ≤ 3 := (hArr.2.2.2.2.2.2.1 _ hΦ_real).1
      have hrk_ne3 : arrRank planes (Φ_ray s) ≠ 3 := by
        intro hrk3
        have hne1 := (hArr.2.2.2.2.2.2.2.2.2.2.2.1 _ hΦ_real hrk3).1 i₀
        exact hne1 hΦ_i0
      omega
    let C_ch : Fin (k + 1) → ArrSign planes.length := fun m => Φ_ray (t_sample m)
    let F_fc : Fin k → ArrSign planes.length := fun r => Φ_ray (s_root r)
    have hSample_not_root : ∀ m : Fin (k + 1), t_sample m ∉ S_roots := by
      intro m hm_in
      let r : Fin k := iso.symm ⟨t_sample m, hm_in⟩
      have hsr : s_root r = t_sample m := by
        dsimp [s_root, r]
        exact congrArg Subtype.val (iso.apply_symm_apply ⟨t_sample m, hm_in⟩)
      rcases le_or_gt m.val r.val with hle | hgt
      · linarith [(hSample_lt_iff m r).1.mp hle, hsr]
      · linarith [(hSample_lt_iff m r).2.mp hgt, hsr]
    have hC_props : ∀ m : Fin (k + 1),
        arrRank planes (C_ch m) = 3 ∧ C_ch m ∈ chambers :=
      fun m => hNotRoot_rk3 (t_sample m) (hSample_not_root m)
    have hF_rk2 : ∀ r : Fin k, arrRank planes (F_fc r) = 2 :=
      fun r => hRoot_rk2 (s_root r) (iso r).2
    have hSameSignVal : ∀ (a u₁ u₂ : ℝ), a ≠ 0 → 0 < u₁ * u₂ →
        (if @decide (a * u₁ < 0) (Classical.propDecidable _) then (0 : Fin 3)
         else if @decide (a * u₁ = 0) (Classical.propDecidable _) then 1 else 2) =
        (if @decide (a * u₂ < 0) (Classical.propDecidable _) then 0
         else if @decide (a * u₂ = 0) (Classical.propDecidable _) then 1 else 2) := by
      intro a u₁ u₂ ha_ne hprod
      have hu1_ne : u₁ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hprod; linarith
      have hu2_ne : u₂ ≠ 0 := fun h0 => by rw [h0, mul_zero] at hprod; linarith
      have hau1_ne : a * u₁ ≠ 0 := mul_ne_zero ha_ne hu1_ne
      have hau2_ne : a * u₂ ≠ 0 := mul_ne_zero ha_ne hu2_ne
      have haprod : 0 < (a * u₁) * (a * u₂) := by
        calc 0 < (a ^ 2) * (u₁ * u₂) := mul_pos (sq_pos_of_ne_zero ha_ne) hprod
          _ = (a * u₁) * (a * u₂) := by ring
      rw [hSignVal, hSignVal]
      split_ifs <;> first | rfl | (exfalso; nlinarith)
    have hIncidence : ∀ (r : Fin k) (m : Fin (k + 1)),
        arrSignLe (F_fc r) (C_ch m) ↔ (m.val = r.val ∨ m.val = r.val + 1) := by
      intro r m
      constructor
      · intro hle
        by_contra hnot
        have hcases : m.val < r.val ∨ r.val + 1 < m.val := by omega
        rcases hcases with hlt | hgt
        · let q : Fin k := ⟨m.val, lt_trans hlt r.isLt⟩
          obtain ⟨i, hi1, ha_ne, hroot_q⟩ := (hS_roots_mem (s_root q)).mp (iso q).2
          have hb_eq : bCoeff i = -aCoeff i * s_root q := by
            rw [eq_div_iff ha_ne] at hroot_q; linarith
          have hqr : s_root q < s_root r := hMono_root (Fin.mk_lt_mk.mpr hlt)
          have htm : t_sample m < s_root q := (hSample_lt_iff m q).1.mp le_rfl
          have hF_ne1 : (F_fc r) i ≠ 1 := by
            intro h1
            have := ((hRay_eq1_iff (s_root r) i).mp h1).2.2
            linarith [hroot_q]
          have hFC_eq : (F_fc r) i = (C_ch m) i := by
            rcases hle i with h | h
            · exact h
            · exact absurd h hF_ne1
          dsimp only [F_fc, C_ch, Φ_ray, chsAfSlopeSign] at hFC_eq
          rw [if_pos hi1, if_pos hi1] at hFC_eq
          change (if @decide (aCoeff i * s_root r + bCoeff i < 0) _ then (0 : Fin 3)
            else if @decide (aCoeff i * s_root r + bCoeff i = 0) _ then 1 else 2) =
            (if @decide (aCoeff i * t_sample m + bCoeff i < 0) _ then 0
            else if @decide (aCoeff i * t_sample m + bCoeff i = 0) _ then 1 else 2) at hFC_eq
          have hv1 : aCoeff i * s_root r + bCoeff i = aCoeff i * (s_root r - s_root q) := by
            rw [hb_eq]; ring
          have hv2 : aCoeff i * t_sample m + bCoeff i = aCoeff i * (t_sample m - s_root q) := by
            rw [hb_eq]; ring
          rw [hv1, hv2, hSignVal, hSignVal] at hFC_eq
          have hopp : (aCoeff i * (s_root r - s_root q)) * (aCoeff i * (t_sample m - s_root q)) < 0 := by
            have : (aCoeff i * (s_root r - s_root q)) * (aCoeff i * (t_sample m - s_root q)) =
                (aCoeff i ^ 2) * ((s_root r - s_root q) * (t_sample m - s_root q)) := by ring
            rw [this]
            exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ha_ne)
              (mul_neg_of_pos_of_neg (by linarith) (by linarith))
          split_ifs at hFC_eq <;> first | exact absurd hFC_eq (by decide) | nlinarith
        · let q : Fin k := ⟨r.val + 1, lt_of_lt_of_le hgt (Nat.le_of_lt_succ m.isLt)⟩
          obtain ⟨i, hi1, ha_ne, hroot_q⟩ := (hS_roots_mem (s_root q)).mp (iso q).2
          have hb_eq : bCoeff i = -aCoeff i * s_root q := by
            rw [eq_div_iff ha_ne] at hroot_q; linarith
          have hrq : s_root r < s_root q := hMono_root (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r.val))
          have htm : s_root q < t_sample m := (hSample_lt_iff m q).2.mp hgt
          have hF_ne1 : (F_fc r) i ≠ 1 := by
            intro h1
            have := ((hRay_eq1_iff (s_root r) i).mp h1).2.2
            linarith [hroot_q]
          have hFC_eq : (F_fc r) i = (C_ch m) i := by
            rcases hle i with h | h
            · exact h
            · exact absurd h hF_ne1
          dsimp only [F_fc, C_ch, Φ_ray, chsAfSlopeSign] at hFC_eq
          rw [if_pos hi1, if_pos hi1] at hFC_eq
          change (if @decide (aCoeff i * s_root r + bCoeff i < 0) _ then (0 : Fin 3)
            else if @decide (aCoeff i * s_root r + bCoeff i = 0) _ then 1 else 2) =
            (if @decide (aCoeff i * t_sample m + bCoeff i < 0) _ then 0
            else if @decide (aCoeff i * t_sample m + bCoeff i = 0) _ then 1 else 2) at hFC_eq
          have hv1 : aCoeff i * s_root r + bCoeff i = aCoeff i * (s_root r - s_root q) := by
            rw [hb_eq]; ring
          have hv2 : aCoeff i * t_sample m + bCoeff i = aCoeff i * (t_sample m - s_root q) := by
            rw [hb_eq]; ring
          rw [hv1, hv2, hSignVal, hSignVal] at hFC_eq
          have hopp : (aCoeff i * (s_root r - s_root q)) * (aCoeff i * (t_sample m - s_root q)) < 0 := by
            have : (aCoeff i * (s_root r - s_root q)) * (aCoeff i * (t_sample m - s_root q)) =
                (aCoeff i ^ 2) * ((s_root r - s_root q) * (t_sample m - s_root q)) := by ring
            rw [this]
            exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ha_ne)
              (mul_neg_of_neg_of_pos (by linarith) (by linarith))
          split_ifs at hFC_eq <;> first | exact absurd hFC_eq (by decide) | nlinarith
      · intro hm_or i
        dsimp only [F_fc, C_ch, Φ_ray, chsAfSlopeSign]
        by_cases hi1 : τ₁ i = 1
        · by_cases ha0 : aCoeff i = 0
          · left
            rw [if_pos hi1, if_pos hi1]
            change (if @decide (aCoeff i * s_root r + bCoeff i < 0) _ then (0 : Fin 3)
              else if @decide (aCoeff i * s_root r + bCoeff i = 0) _ then 1 else 2) =
              (if @decide (aCoeff i * t_sample m + bCoeff i < 0) _ then 0
              else if @decide (aCoeff i * t_sample m + bCoeff i = 0) _ then 1 else 2)
            rw [ha0, zero_mul, zero_mul]
          · have hs_in : -bCoeff i / aCoeff i ∈ S_roots :=
              (hS_roots_mem _).mpr ⟨i, hi1, ha0, rfl⟩
            let q : Fin k := iso.symm ⟨-bCoeff i / aCoeff i, hs_in⟩
            have hsq : s_root q = -bCoeff i / aCoeff i :=
              congrArg Subtype.val (iso.apply_symm_apply ⟨-bCoeff i / aCoeff i, hs_in⟩)
            by_cases hqr : q = r
            · right
              change (Φ_ray (s_root r)) i = 1
              rw [hRay_eq1_iff]
              exact ⟨hi1, ha0, hqr ▸ hsq⟩
            · left
              rw [if_pos hi1, if_pos hi1]
              change (if @decide (aCoeff i * s_root r + bCoeff i < 0) _ then (0 : Fin 3)
                else if @decide (aCoeff i * s_root r + bCoeff i = 0) _ then 1 else 2) =
                (if @decide (aCoeff i * t_sample m + bCoeff i < 0) _ then 0
                else if @decide (aCoeff i * t_sample m + bCoeff i = 0) _ then 1 else 2)
              have hb_eq : bCoeff i = -aCoeff i * s_root q := by
                rw [eq_div_iff ha0] at hsq; linarith
              rw [show aCoeff i * s_root r + bCoeff i = aCoeff i * (s_root r - s_root q) by
                    rw [hb_eq]; ring,
                  show aCoeff i * t_sample m + bCoeff i = aCoeff i * (t_sample m - s_root q) by
                    rw [hb_eq]; ring]
              apply hSameSignVal (aCoeff i) (s_root r - s_root q) (t_sample m - s_root q) ha0
              have hq_ne_r : q.val ≠ r.val := fun h => hqr (Fin.ext h)
              by_cases hqltr : q.val < r.val
              · have hqltm : q.val < m.val := by omega
                have h1 : 0 < s_root r - s_root q :=
                  sub_pos.mpr (hMono_root (Fin.mk_lt_mk.mpr hqltr))
                have h2 : 0 < t_sample m - s_root q :=
                  sub_pos.mpr ((hSample_lt_iff m q).2.mp hqltm)
                exact mul_pos h1 h2
              · have hrltq : r.val < q.val := by omega
                have hmleq : m.val ≤ q.val := by omega
                have h1 : s_root r - s_root q < 0 :=
                  sub_neg.mpr (hMono_root (Fin.mk_lt_mk.mpr hrltq))
                have h2 : t_sample m - s_root q < 0 :=
                  sub_neg.mpr ((hSample_lt_iff m q).1.mp hmleq)
                exact mul_pos_of_neg_of_neg h1 h2
        · left; rw [if_neg hi1, if_neg hi1]
    have hEnd_L : C_ch ⟨0, Nat.zero_lt_succ k⟩ = chsAfLiftChamber planes isPos τ₂_L := by
      let m0 : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
      rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτ2L_base with
        ⟨hτ2L_r, _, hb2L_z0, _⟩
      obtain ⟨hNorms_L, _, _, _⟩ := hLift.2.2.2.2.2.1 τ₂_L hτ2L_base
      funext i
      dsimp only [C_ch, Φ_ray, chsAfSlopeSign, chsAfLiftChamber]
      by_cases hi1 : τ₁ i = 1
      · rw [if_pos hi1]
        change (if @decide (aCoeff i * t_sample m0 + bCoeff i < 0) _ then (0 : Fin 3)
          else if @decide (aCoeff i * t_sample m0 + bCoeff i = 0) _ then 1 else 2) = _
        by_cases hi2 : τ₂_L i = 1
        · rw [if_pos hi2]
          obtain ⟨hn0, hn1, hns_ne⟩ := hNorms_L i hi2
          have ha0 : aCoeff i = 0 := by
            dsimp [aCoeff]
            rw [hInner3, hn0, hn1, hn_perp_z0]
            norm_num
          have hb_eq : bCoeff i = sgn * ((planes[i.val]'i.isLt).1 2) :=
            hInner_ez (planes[i.val]'i.isLt).1
          rw [ha0, zero_mul, zero_add, hb_eq]
          by_cases hneg : sgn * ((planes[i.val]'i.isLt).1 2) < 0
          · rw [if_pos (@decide_eq_true _ _ hneg), if_pos (@decide_eq_true _ _ hneg)]
          · rw [if_neg (fun hd => hneg (@of_decide_eq_true _ _ hd)),
                if_neg (fun hd => hns_ne (@of_decide_eq_true _ _ hd)),
                if_neg (fun hd => hneg (@of_decide_eq_true _ _ hd))]
        · rw [if_neg hi2]
          have hbL_exp := (hPlaneDecomp i hi1).2.2.1 (arrBary planes 1 τ₂_L)
          rw [hb2L_z0, mul_zero, mul_zero, add_zero] at hbL_exp
          have hbL_ne : inner ℝ (planes[i.val]'i.isLt).1 (arrBary planes 1 τ₂_L) ≠
              (planes[i.val]'i.isLt).2 := by
            intro heq
            have h1 := (hSign1 (arrBary planes 1 τ₂_L) i).mpr heq
            rw [(hBaryRel τ₂_L hτ2L_r).2] at h1
            exact hi2 h1
          have ha_ne : aCoeff i ≠ 0 := by
            intro ha0
            rw [ha0, zero_mul] at hbL_exp
            exact hbL_ne (sub_eq_zero.mp hbL_exp)
          have hs_in : -bCoeff i / aCoeff i ∈ S_roots :=
            (hS_roots_mem _).mpr ⟨i, hi1, ha_ne, rfl⟩
          let q : Fin k := iso.symm ⟨-bCoeff i / aCoeff i, hs_in⟩
          have hsq : s_root q = -bCoeff i / aCoeff i :=
            congrArg Subtype.val (iso.apply_symm_apply ⟨-bCoeff i / aCoeff i, hs_in⟩)
          have hb_eq : bCoeff i = -aCoeff i * s_root q := by
            rw [eq_div_iff ha_ne] at hsq; linarith
          have htm_lt : t_sample m0 - s_root q < 0 :=
            sub_neg.mpr ((hSample_lt_iff m0 q).1.mp (Nat.zero_le _))
          rw [show aCoeff i * t_sample m0 + bCoeff i = aCoeff i * (t_sample m0 - s_root q) by
                rw [hb_eq]; ring]
          rw [← (hBaryRel τ₂_L hτ2L_r).2]
          have hsame := hSameSignVal (aCoeff i) (t_sample m0 - s_root q)
            (inner ℝ n_perp (arrBary planes 1 τ₂_L - p₁)) ha_ne
            (mul_pos_of_neg_of_neg htm_lt hPerp_L)
          rw [hsame, hSignVal]
          have hprod_ne : aCoeff i * inner ℝ n_perp (arrBary planes 1 τ₂_L - p₁) ≠ 0 :=
            mul_ne_zero ha_ne (ne_of_lt hPerp_L)
          by_cases hlt_p : aCoeff i * inner ℝ n_perp (arrBary planes 1 τ₂_L - p₁) < 0
          · rw [if_pos hlt_p]
            have hlt_b : inner ℝ (planes[i.val]'i.isLt).1 (arrBary planes 1 τ₂_L) <
                (planes[i.val]'i.isLt).2 := by linarith [hbL_exp]
            exact ((hSign0 _ i).mpr hlt_b).symm
          · rw [if_neg hlt_p, if_neg hprod_ne]
            have hgt_p : 0 < aCoeff i * inner ℝ n_perp (arrBary planes 1 τ₂_L - p₁) :=
              lt_of_le_of_ne (not_lt.mp hlt_p) (Ne.symm hprod_ne)
            have hgt_b : (planes[i.val]'i.isLt).2 <
                inner ℝ (planes[i.val]'i.isLt).1 (arrBary planes 1 τ₂_L) := by linarith [hbL_exp]
            exact ((hSign2 _ i).mpr hgt_b).symm
      · rw [if_neg hi1]
        have hi2 : τ₂_L i ≠ 1 := by
          rcases hle12L i with h | h
          · rw [← h]; exact hi1
          · exact absurd h hi1
        rw [if_neg hi2]
        rcases hle12L i with h | h
        · exact h
        · exact absurd h hi1
    have hEnd_R : C_ch ⟨k, Nat.lt_succ_self k⟩ = chsAfLiftChamber planes isPos τ₂_R := by
      let mk_end : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
      rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτ2R_base with
        ⟨hτ2R_r, _, hb2R_z0, _⟩
      obtain ⟨hNorms_R, _, _, _⟩ := hLift.2.2.2.2.2.1 τ₂_R hτ2R_base
      funext i
      dsimp only [C_ch, Φ_ray, chsAfSlopeSign, chsAfLiftChamber]
      by_cases hi1 : τ₁ i = 1
      · rw [if_pos hi1]
        change (if @decide (aCoeff i * t_sample mk_end + bCoeff i < 0) _ then (0 : Fin 3)
          else if @decide (aCoeff i * t_sample mk_end + bCoeff i = 0) _ then 1 else 2) = _
        by_cases hi2 : τ₂_R i = 1
        · rw [if_pos hi2]
          obtain ⟨hn0, hn1, hns_ne⟩ := hNorms_R i hi2
          have ha0 : aCoeff i = 0 := by
            dsimp [aCoeff]
            rw [hInner3, hn0, hn1, hn_perp_z0]
            norm_num
          have hb_eq : bCoeff i = sgn * ((planes[i.val]'i.isLt).1 2) :=
            hInner_ez (planes[i.val]'i.isLt).1
          rw [ha0, zero_mul, zero_add, hb_eq]
          by_cases hneg : sgn * ((planes[i.val]'i.isLt).1 2) < 0
          · rw [if_pos (@decide_eq_true _ _ hneg), if_pos (@decide_eq_true _ _ hneg)]
          · rw [if_neg (fun hd => hneg (@of_decide_eq_true _ _ hd)),
                if_neg (fun hd => hns_ne (@of_decide_eq_true _ _ hd)),
                if_neg (fun hd => hneg (@of_decide_eq_true _ _ hd))]
        · rw [if_neg hi2]
          have hbR_exp := (hPlaneDecomp i hi1).2.2.1 (arrBary planes 1 τ₂_R)
          rw [hb2R_z0, mul_zero, mul_zero, add_zero] at hbR_exp
          have hbR_ne : inner ℝ (planes[i.val]'i.isLt).1 (arrBary planes 1 τ₂_R) ≠
              (planes[i.val]'i.isLt).2 := by
            intro heq
            have h1 := (hSign1 (arrBary planes 1 τ₂_R) i).mpr heq
            rw [(hBaryRel τ₂_R hτ2R_r).2] at h1
            exact hi2 h1
          have ha_ne : aCoeff i ≠ 0 := by
            intro ha0
            rw [ha0, zero_mul] at hbR_exp
            exact hbR_ne (sub_eq_zero.mp hbR_exp)
          have hs_in : -bCoeff i / aCoeff i ∈ S_roots :=
            (hS_roots_mem _).mpr ⟨i, hi1, ha_ne, rfl⟩
          let q : Fin k := iso.symm ⟨-bCoeff i / aCoeff i, hs_in⟩
          have hsq : s_root q = -bCoeff i / aCoeff i :=
            congrArg Subtype.val (iso.apply_symm_apply ⟨-bCoeff i / aCoeff i, hs_in⟩)
          have hb_eq : bCoeff i = -aCoeff i * s_root q := by
            rw [eq_div_iff ha_ne] at hsq; linarith
          have htm_gt : 0 < t_sample mk_end - s_root q :=
            sub_pos.mpr ((hSample_lt_iff mk_end q).2.mp q.isLt)
          rw [show aCoeff i * t_sample mk_end + bCoeff i = aCoeff i * (t_sample mk_end - s_root q) by
                rw [hb_eq]; ring]
          rw [← (hBaryRel τ₂_R hτ2R_r).2]
          have hsame := hSameSignVal (aCoeff i) (t_sample mk_end - s_root q)
            (inner ℝ n_perp (arrBary planes 1 τ₂_R - p₁)) ha_ne
            (mul_pos htm_gt hPerp_R)
          rw [hsame, hSignVal]
          have hprod_ne : aCoeff i * inner ℝ n_perp (arrBary planes 1 τ₂_R - p₁) ≠ 0 :=
            mul_ne_zero ha_ne (ne_of_gt hPerp_R)
          by_cases hlt_p : aCoeff i * inner ℝ n_perp (arrBary planes 1 τ₂_R - p₁) < 0
          · rw [if_pos hlt_p]
            have hlt_b : inner ℝ (planes[i.val]'i.isLt).1 (arrBary planes 1 τ₂_R) <
                (planes[i.val]'i.isLt).2 := by linarith [hbR_exp]
            exact ((hSign0 _ i).mpr hlt_b).symm
          · rw [if_neg hlt_p, if_neg hprod_ne]
            have hgt_p : 0 < aCoeff i * inner ℝ n_perp (arrBary planes 1 τ₂_R - p₁) :=
              lt_of_le_of_ne (not_lt.mp hlt_p) (Ne.symm hprod_ne)
            have hgt_b : (planes[i.val]'i.isLt).2 <
                inner ℝ (planes[i.val]'i.isLt).1 (arrBary planes 1 τ₂_R) := by linarith [hbR_exp]
            exact ((hSign2 _ i).mpr hgt_b).symm
      · rw [if_neg hi1]
        have hi2 : τ₂_R i ≠ 1 := by
          rcases hle12R i with h | h
          · rw [← h]; exact hi1
          · exact absurd h hi1
        rw [if_neg hi2]
        rcases hle12R i with h | h
        · exact h
        · exact absurd h hi1
    have hChamber_bucket : ∀ s₃ : ℝ, s₃ ∉ S_roots → ∃ m : Fin (k + 1), Φ_ray s₃ = C_ch m := by
      intro s₃ hs3_not
      by_cases hany : ∃ q : Fin k, s_root q < s₃
      · let S_lt := @Finset.filter _ (fun q : Fin k => s_root q < s₃) (Classical.decPred _) Finset.univ
        rcases hany with ⟨q₀, hq₀⟩
        have hS_ne : S_lt.Nonempty :=
          ⟨q₀, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ q₀, hq₀⟩⟩
        let q_max : Fin k := S_lt.max' hS_ne
        have hq_max_lt : s_root q_max < s₃ :=
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (Finset.max'_mem S_lt hS_ne)).2
        let m : Fin (k + 1) := ⟨q_max.val + 1, Nat.succ_lt_succ q_max.isLt⟩
        refine ⟨m, ?_⟩
        funext i
        dsimp only [C_ch, Φ_ray, chsAfSlopeSign]
        by_cases hi1 : τ₁ i = 1
        · rw [if_pos hi1, if_pos hi1]
          change (if @decide (aCoeff i * s₃ + bCoeff i < 0) _ then (0 : Fin 3)
            else if @decide (aCoeff i * s₃ + bCoeff i = 0) _ then 1 else 2) =
            (if @decide (aCoeff i * t_sample m + bCoeff i < 0) _ then 0
            else if @decide (aCoeff i * t_sample m + bCoeff i = 0) _ then 1 else 2)
          by_cases ha0 : aCoeff i = 0
          · rw [ha0, zero_mul, zero_mul]
          · have hs_in : -bCoeff i / aCoeff i ∈ S_roots :=
              (hS_roots_mem _).mpr ⟨i, hi1, ha0, rfl⟩
            let q : Fin k := iso.symm ⟨-bCoeff i / aCoeff i, hs_in⟩
            have hsq : s_root q = -bCoeff i / aCoeff i :=
              congrArg Subtype.val (iso.apply_symm_apply ⟨-bCoeff i / aCoeff i, hs_in⟩)
            have hb_eq : bCoeff i = -aCoeff i * s_root q := by
              rw [eq_div_iff ha0] at hsq; linarith
            rw [show aCoeff i * s₃ + bCoeff i = aCoeff i * (s₃ - s_root q) by rw [hb_eq]; ring,
                show aCoeff i * t_sample m + bCoeff i = aCoeff i * (t_sample m - s_root q) by
                  rw [hb_eq]; ring]
            apply hSameSignVal (aCoeff i) (s₃ - s_root q) (t_sample m - s_root q) ha0
            by_cases hqm : q.val < m.val
            · have hq_le : q ≤ q_max := Nat.le_of_lt_succ hqm
              have h1 : 0 < s₃ - s_root q :=
                sub_pos.mpr (lt_of_le_of_lt (hMono_root.monotone hq_le) hq_max_lt)
              have h2 : 0 < t_sample m - s_root q :=
                sub_pos.mpr ((hSample_lt_iff m q).2.mp hqm)
              exact mul_pos h1 h2
            · have hq_gt : q_max < q := Nat.lt_of_succ_le (Nat.not_lt.mp hqm)
              have hnot_lt : ¬ (s_root q < s₃) := by
                intro hlt
                have hq_in : q ∈ S_lt :=
                  (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ q, hlt⟩
                exact not_le_of_gt hq_gt (Finset.le_max' S_lt q hq_in)
              have hs3_ne : s₃ ≠ s_root q := fun h => hs3_not (h ▸ (iso q).2)
              have h1 : s₃ - s_root q < 0 :=
                sub_neg.mpr (lt_of_le_of_ne (not_lt.mp hnot_lt) hs3_ne)
              have h2 : t_sample m - s_root q < 0 :=
                sub_neg.mpr ((hSample_lt_iff m q).1.mp (Nat.not_lt.mp hqm))
              exact mul_pos_of_neg_of_neg h1 h2
        · rw [if_neg hi1, if_neg hi1]
      · push_neg at hany
        let m0 : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
        refine ⟨m0, ?_⟩
        funext i
        dsimp only [C_ch, Φ_ray, chsAfSlopeSign]
        by_cases hi1 : τ₁ i = 1
        · rw [if_pos hi1, if_pos hi1]
          change (if @decide (aCoeff i * s₃ + bCoeff i < 0) _ then (0 : Fin 3)
            else if @decide (aCoeff i * s₃ + bCoeff i = 0) _ then 1 else 2) =
            (if @decide (aCoeff i * t_sample m0 + bCoeff i < 0) _ then 0
            else if @decide (aCoeff i * t_sample m0 + bCoeff i = 0) _ then 1 else 2)
          by_cases ha0 : aCoeff i = 0
          · rw [ha0, zero_mul, zero_mul]
          · have hs_in : -bCoeff i / aCoeff i ∈ S_roots :=
              (hS_roots_mem _).mpr ⟨i, hi1, ha0, rfl⟩
            let q : Fin k := iso.symm ⟨-bCoeff i / aCoeff i, hs_in⟩
            have hsq : s_root q = -bCoeff i / aCoeff i :=
              congrArg Subtype.val (iso.apply_symm_apply ⟨-bCoeff i / aCoeff i, hs_in⟩)
            have hb_eq : bCoeff i = -aCoeff i * s_root q := by
              rw [eq_div_iff ha0] at hsq; linarith
            rw [show aCoeff i * s₃ + bCoeff i = aCoeff i * (s₃ - s_root q) by rw [hb_eq]; ring,
                show aCoeff i * t_sample m0 + bCoeff i = aCoeff i * (t_sample m0 - s_root q) by
                  rw [hb_eq]; ring]
            apply hSameSignVal (aCoeff i) (s₃ - s_root q) (t_sample m0 - s_root q) ha0
            have hs3_ne : s₃ ≠ s_root q := fun h => hs3_not (h ▸ (iso q).2)
            have h1 : s₃ - s_root q < 0 := sub_neg.mpr (lt_of_le_of_ne (hany q) hs3_ne)
            have h2 : t_sample m0 - s_root q < 0 :=
              sub_neg.mpr ((hSample_lt_iff m0 q).1.mp (Nat.zero_le _))
            exact mul_pos_of_neg_of_neg h1 h2
        · rw [if_neg hi1, if_neg hi1]
    let fanGen : Fin (2 * k + 1) → R3 := fun idx =>
      if hmod : idx.val % 2 = 0 then
        arrBary planes 1 (C_ch ⟨idx.val / 2, by omega⟩)
      else
        arrBary planes 1 (F_fc ⟨idx.val / 2, by omega⟩)
    have hFan_eq : chsAfEdgeFan planes isPos Δ_L Δ_R u v = List.ofFn fanGen := by
      dsimp only [chsAfEdgeFan]
      rw [if_neg (fun hd => hne_2LR (@of_decide_eq_true _ (Classical.propDecidable _) hd))]
    have hC_inj : Function.Injective C_ch := by
      intro m₁ m₂ heq
      by_contra hne
      have hlt_or : m₁ < m₂ ∨ m₂ < m₁ := lt_or_gt_of_ne hne
      have hsep : ∀ a b : Fin (k + 1), a < b → C_ch a ≠ C_ch b := by
        intro a b hab hEq_ab
        let r : Fin k := ⟨a.val, lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)⟩
        obtain ⟨i, hi1, ha_ne, hroot_r⟩ := (hS_roots_mem (s_root r)).mp (iso r).2
        have hb_eq : bCoeff i = -aCoeff i * s_root r := by
          rw [eq_div_iff ha_ne] at hroot_r; linarith
        have hta : t_sample a < s_root r := (hSample_lt_iff a r).1.mp le_rfl
        have htb : s_root r < t_sample b := (hSample_lt_iff b r).2.mp hab
        have hCa_i : (C_ch a) i = (C_ch b) i := congrFun hEq_ab i
        dsimp only [C_ch, Φ_ray, chsAfSlopeSign] at hCa_i
        rw [if_pos hi1, if_pos hi1] at hCa_i
        change (if @decide (aCoeff i * t_sample a + bCoeff i < 0) _ then (0 : Fin 3)
          else if @decide (aCoeff i * t_sample a + bCoeff i = 0) _ then 1 else 2) =
          (if @decide (aCoeff i * t_sample b + bCoeff i < 0) _ then 0
          else if @decide (aCoeff i * t_sample b + bCoeff i = 0) _ then 1 else 2) at hCa_i
        rw [show aCoeff i * t_sample a + bCoeff i = aCoeff i * (t_sample a - s_root r) by
              rw [hb_eq]; ring,
            show aCoeff i * t_sample b + bCoeff i = aCoeff i * (t_sample b - s_root r) by
              rw [hb_eq]; ring,
            hSignVal, hSignVal] at hCa_i
        have hopp : (aCoeff i * (t_sample a - s_root r)) * (aCoeff i * (t_sample b - s_root r)) < 0 := by
          have : (aCoeff i * (t_sample a - s_root r)) * (aCoeff i * (t_sample b - s_root r)) =
              (aCoeff i ^ 2) * ((t_sample a - s_root r) * (t_sample b - s_root r)) := by ring
          rw [this]
          exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ha_ne)
            (mul_neg_of_neg_of_pos (by linarith) (by linarith))
        split_ifs at hCa_i <;> first | exact absurd hCa_i (by decide) | nlinarith
      rcases hlt_or with hlt | hgt
      · exact hsep m₁ m₂ hlt heq
      · exact hsep m₂ m₁ hgt heq.symm
    have hF_inj : Function.Injective F_fc := by
      intro r₁ r₂ heq
      by_contra hne
      obtain ⟨i, hi1, ha_ne, hroot_1⟩ := (hS_roots_mem (s_root r₁)).mp (iso r₁).2
      have h1 : (F_fc r₁) i = 1 := (hRay_eq1_iff (s_root r₁) i).mpr ⟨hi1, ha_ne, hroot_1⟩
      rw [heq] at h1
      have h2 := ((hRay_eq1_iff (s_root r₂) i).mp h1).2.2
      have hsr_eq : s_root r₁ = s_root r₂ := hroot_1.trans h2.symm
      exact hne (hMono_root.injective hsr_eq)
    have hNodup_fan : (List.ofFn fanGen).Nodup := by
      rw [List.nodup_ofFn]
      intro idx₁ idx₂ hEq
      dsimp only [fanGen] at hEq
      by_cases h1 : idx₁.val % 2 = 0 <;> by_cases h2 : idx₂.val % 2 = 0
      · rw [dif_pos h1, dif_pos h2] at hEq
        have hC_eq : C_ch ⟨idx₁.val / 2, by omega⟩ = C_ch ⟨idx₂.val / 2, by omega⟩ := by
          have h1' := congrArg (arrPtSign planes) hEq
          dsimp only [C_ch] at h1' ⊢
          rwa [(hBaryRel _ (hRay_real _).1).2, (hBaryRel _ (hRay_real _).1).2] at h1'
        have hm_eq := Fin.mk.inj (hC_inj hC_eq)
        exact Fin.ext (by omega)
      · rw [dif_pos h1, dif_neg h2] at hEq
        exfalso
        have hCF : C_ch ⟨idx₁.val / 2, by omega⟩ = F_fc ⟨idx₂.val / 2, by omega⟩ := by
          have h1' := congrArg (arrPtSign planes) hEq
          dsimp only [C_ch, F_fc] at h1' ⊢
          rwa [(hBaryRel _ (hRay_real _).1).2, (hBaryRel _ (hRay_real _).1).2] at h1'
        have hrk := congrArg (arrRank planes) hCF
        rw [(hC_props _).1, hF_rk2 _] at hrk
        omega
      · rw [dif_neg h1, dif_pos h2] at hEq
        exfalso
        have hFC : F_fc ⟨idx₁.val / 2, by omega⟩ = C_ch ⟨idx₂.val / 2, by omega⟩ := by
          have h1' := congrArg (arrPtSign planes) hEq
          dsimp only [C_ch, F_fc] at h1' ⊢
          rwa [(hBaryRel _ (hRay_real _).1).2, (hBaryRel _ (hRay_real _).1).2] at h1'
        have hrk := congrArg (arrRank planes) hFC
        rw [hF_rk2 _, (hC_props _).1] at hrk
        omega
      · rw [dif_neg h1, dif_neg h2] at hEq
        have hF_eq : F_fc ⟨idx₁.val / 2, by omega⟩ = F_fc ⟨idx₂.val / 2, by omega⟩ := by
          have h1' := congrArg (arrPtSign planes) hEq
          dsimp only [F_fc] at h1' ⊢
          rwa [(hBaryRel _ (hRay_real _).1).2, (hBaryRel _ (hRay_real _).1).2] at h1'
        have hr_eq := Fin.mk.inj (hF_inj hF_eq)
        exact Fin.ext (by omega)
    suffices hSuff : ∀ (L_fan : List R3), L_fan = List.ofFn fanGen →
        1 ≤ L_fan.length ∧
        L_fan.Nodup ∧
        (∀ w ∈ L_fan, 0 < sgn * (w 2)) ∧
        (∀ h0 : 0 < L_fan.length, L_fan[0]'h0 = chsAfMainApex planes isPos Δ_L) ∧
        (∀ hL : L_fan.length - 1 < L_fan.length, L_fan[L_fan.length - 1]'hL = chsAfMainApex planes isPos Δ_R) ∧
        (∀ (j : ℕ) (hj : j + 1 < L_fan.length),
          ∃ T ∈ tets, tetVertSet3 T =
            {mkCubePt u 0, mkCubePt v 0, L_fan[j]'(Nat.lt_of_succ_lt hj), L_fan[j + 1]'hj}) ∧
        (∀ T ∈ tets, ({mkCubePt u 0, mkCubePt v 0} : Set R3) ⊆ tetVertSet3 T →
          tetVertSet3 T = {mkCubePt Δ_L.1 0, mkCubePt Δ_L.2.1 0, mkCubePt Δ_L.2.2 0, chsAfMainApex planes isPos Δ_L} ∨
          tetVertSet3 T = {mkCubePt Δ_R.1 0, mkCubePt Δ_R.2.1 0, mkCubePt Δ_R.2.2 0, chsAfMainApex planes isPos Δ_R} ∨
          ∃ (j : ℕ) (hj : j + 1 < L_fan.length),
            tetVertSet3 T =
              {mkCubePt u 0, mkCubePt v 0, L_fan[j]'(Nat.lt_of_succ_lt hj), L_fan[j + 1]'hj}) by
      exact hSuff fan hFan_eq
    rintro _ rfl
    refine ⟨by rw [List.length_ofFn]; omega, hNodup_fan, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      rcases List.mem_ofFn.mp hw with ⟨idx, rfl⟩
      dsimp only [fanGen]
      by_cases h : idx.val % 2 = 0
      · rw [dif_pos h]; exact (hRay_real _).2.2
      · rw [dif_neg h]; exact (hRay_real _).2.2
    · intro h0
      rw [List.getElem_ofFn]
      dsimp only [fanGen]
      rw [dif_pos (by decide : 0 % 2 = 0)]
      have hidx0 : (⟨0 / 2, by omega⟩ : Fin (k + 1)) = ⟨0, Nat.zero_lt_succ k⟩ := rfl
      rw [hidx0, hEnd_L]
      rfl
    · intro hL
      rw [List.getElem_ofFn]
      have hlen : (List.ofFn fanGen).length - 1 = 2 * k := by rw [List.length_ofFn]; omega
      have hmod : ((List.ofFn fanGen).length - 1) % 2 = 0 := by rw [hlen]; omega
      dsimp only [fanGen]
      rw [dif_pos hmod]
      have hidxk : (⟨((List.ofFn fanGen).length - 1) / 2, by omega⟩ : Fin (k + 1)) =
          ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp only; rw [hlen]; omega)
      rw [hidxk, hEnd_R]
      rfl
    · intro j hj
      rw [List.length_ofFn] at hj
      let r : Fin k := ⟨j / 2, by omega⟩
      rw [List.getElem_ofFn, List.getElem_ofFn]
      by_cases hj_even : j % 2 = 0
      · have hj1_odd : ¬ ((j + 1) % 2 = 0) := by omega
        dsimp only [fanGen]
        rw [dif_pos hj_even, dif_neg hj1_odd]
        let m_r : Fin (k + 1) := ⟨j / 2, by omega⟩
        have hr1 : (⟨(j + 1) / 2, by omega⟩ : Fin k) = r := Fin.ext (by dsimp [r]; omega)
        rw [hr1]
        let F_fl := (τ₀, τ₁, F_fc r, C_ch m_r)
        have hF_fl : F_fl ∈ arrFlags planes 1 chambers := by
          refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, ?_⟩
          exact ⟨hτ0_r, hτ1_r, (hRay_real _).1, (hC_props m_r).2,
            hrk0, hrk1, hF_rk2 r, (hC_props m_r).1,
            hle01, hRay_le _, (hIncidence r m_r).mpr (Or.inl rfl)⟩
        obtain ⟨T, hT_mem, hT_verts⟩ := hLift.2.2.1 F_fl hF_fl
        refine ⟨T, hT_mem, ?_⟩
        rw [hT_verts]
        dsimp only [F_fl]
        rw [hb_τ0, hb_τ1]
        exact hSet4_swap p₀ p₁ _ _
      · have hj1_even : (j + 1) % 2 = 0 := by omega
        dsimp only [fanGen]
        rw [dif_neg hj_even, dif_pos hj1_even]
        let m_r1 : Fin (k + 1) := ⟨(j + 1) / 2, by omega⟩
        have hm_eq : m_r1.val = r.val + 1 := by dsimp [m_r1, r]; omega
        let F_fl := (τ₀, τ₁, F_fc r, C_ch m_r1)
        have hF_fl : F_fl ∈ arrFlags planes 1 chambers := by
          refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, ?_⟩
          exact ⟨hτ0_r, hτ1_r, (hRay_real _).1, (hC_props m_r1).2,
            hrk0, hrk1, hF_rk2 r, (hC_props m_r1).1,
            hle01, hRay_le _, (hIncidence r m_r1).mpr (Or.inr hm_eq)⟩
        obtain ⟨T, hT_mem, hT_verts⟩ := hLift.2.2.1 F_fl hF_fl
        refine ⟨T, hT_mem, ?_⟩
        rw [hT_verts]
        dsimp only [F_fl]
        rw [hb_τ0, hb_τ1]
    · intro T hT huv_T
      obtain ⟨F, hF, hT_verts⟩ := hLift.2.2.2.1 T hT
      have hF_spec : IsArrFlag4 planes 1 chambers F :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF |>.2
      rcases hF_spec with ⟨hF0_r, hF1_r, hF2_r, hF3_c, hrF0, hrF1, hrF2, hrF3,
        hleF01, hleF12, hleF23⟩
      have hF3_r : F.2.2.2 ∈ arrRealizable planes 1 :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF3_c |>.1
      have hp0_inF : p₀ ∈ ({arrBary planes 1 F.1, arrBary planes 1 F.2.1,
          arrBary planes 1 F.2.2.1, arrBary planes 1 F.2.2.2} : Set R3) := by
        rw [← hT_verts]; exact huv_T (Or.inl rfl)
      have hp1_inF : p₁ ∈ ({arrBary planes 1 F.1, arrBary planes 1 F.2.1,
          arrBary planes 1 F.2.2.1, arrBary planes 1 F.2.2.2} : Set R3) := by
        rw [← hT_verts]; exact huv_T (Or.inr rfl)
      have hF0_eq : F.1 = τ₀ := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp0_inF
        rcases hp0_inF with h | h | h | h
        · dsimp [τ₀]; rw [h, (hBaryRel F.1 hF0_r).2]
        · exfalso; have h' : τ₀ = F.2.1 := by dsimp [τ₀]; rw [h, (hBaryRel F.2.1 hF1_r).2]
          rw [h', hrF1] at hrk0; omega
        · exfalso; have h' : τ₀ = F.2.2.1 := by dsimp [τ₀]; rw [h, (hBaryRel F.2.2.1 hF2_r).2]
          rw [h', hrF2] at hrk0; omega
        · exfalso; have h' : τ₀ = F.2.2.2 := by dsimp [τ₀]; rw [h, (hBaryRel F.2.2.2 hF3_r).2]
          rw [h', hrF3] at hrk0; omega
      have hF1_eq : F.2.1 = τ₁ := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp1_inF
        rcases hp1_inF with h | h | h | h
        · exfalso; have h' : τ₁ = F.1 := by dsimp [τ₁]; rw [h, (hBaryRel F.1 hF0_r).2]
          rw [h', hrF0] at hrk1; omega
        · dsimp [τ₁]; rw [h, (hBaryRel F.2.1 hF1_r).2]
        · exfalso; have h' : τ₁ = F.2.2.1 := by dsimp [τ₁]; rw [h, (hBaryRel F.2.2.1 hF2_r).2]
          rw [h', hrF2] at hrk1; omega
        · exfalso; have h' : τ₁ = F.2.2.2 := by dsimp [τ₁]; rw [h, (hBaryRel F.2.2.2 hF3_r).2]
          rw [h', hrF3] at hrk1; omega
      let b₂ := arrBary planes 1 F.2.2.1
      let b₃ := arrBary planes 1 F.2.2.2
      have hb2_closed_F3 : b₂ ∈ arrClosedFace planes 1 F.2.2.2 := by
        rw [hArr.2.2.2.2.1 F.2.2.2 hF3_r b₂ (hBaryRel F.2.2.1 hF2_r).1]
        rw [(hBaryRel F.2.2.1 hF2_r).2]
        exact hleF23
      have hb2_nonneg : 0 ≤ sgn * (b₂ 2) := (hLift.1 F.2.2.2 hF3_c).2 b₂ hb2_closed_F3
      have hb3_pos : 0 < sgn * (b₃ 2) := (hLift.1 F.2.2.2 hF3_c).1
      rcases lt_or_eq_of_le hb2_nonneg with hb2_pos | hb2_eq0
      · right; right
        have hle_1_F2 : arrSignLe τ₁ F.2.2.1 := hF1_eq ▸ hleF12
        have hle_1_F3 : arrSignLe τ₁ F.2.2.2 := hArr.2.1 _ _ _ hle_1_F2 hleF23
        have hb2_rel : b₂ ∈ arrRelInt planes 1 F.2.2.1 :=
          (hArr.2.2.2.2.2.2.2.2.2.1 F.2.2.1 hF2_r).2.2.1
        have hb3_rel : b₃ ∈ arrRelInt planes 1 F.2.2.2 :=
          (hArr.2.2.2.2.2.2.2.2.2.1 F.2.2.2 hF3_r).2.2.1
        have hF2_ray : F.2.2.1 = Φ_ray (slopePt b₂) :=
          hRay_recover F.2.2.1 b₂ hb2_rel hle_1_F2 hb2_pos
        have hF3_ray : F.2.2.2 = Φ_ray (slopePt b₃) :=
          hRay_recover F.2.2.2 b₃ hb3_rel hle_1_F3 hb3_pos
        have hs2_in : slopePt b₂ ∈ S_roots := by
          by_contra hnot
          have hrk3 := (hNotRoot_rk3 (slopePt b₂) hnot).1
          rw [← hF2_ray, hrF2] at hrk3; omega
        have hs3_not : slopePt b₃ ∉ S_roots := by
          intro hin
          have hrk2 := hRoot_rk2 (slopePt b₃) hin
          rw [← hF3_ray, hrF3] at hrk2; omega
        let r : Fin k := iso.symm ⟨slopePt b₂, hs2_in⟩
        have hsr : slopePt b₂ = s_root r :=
          (congrArg Subtype.val (iso.apply_symm_apply ⟨slopePt b₂, hs2_in⟩)).symm
        have hF2_eq_Fr : F.2.2.1 = F_fc r := by rw [hF2_ray, hsr]
        obtain ⟨m, hΦ3_eq_Cm⟩ := hChamber_bucket (slopePt b₃) hs3_not
        have hF3_eq_Cm : F.2.2.2 = C_ch m := hF3_ray.trans hΦ3_eq_Cm
        have hm_cases : m.val = r.val ∨ m.val = r.val + 1 := by
          apply (hIncidence r m).mp
          rwa [← hF2_eq_Fr, ← hF3_eq_Cm]
        rcases hm_cases with hm_eq | hm_eq
        · let j : ℕ := 2 * r.val
          have hj : j + 1 < (List.ofFn fanGen).length := by rw [List.length_ofFn]; dsimp [j]; omega
          refine ⟨j, hj, ?_⟩
          rw [List.getElem_ofFn, List.getElem_ofFn]
          dsimp only [fanGen]
          have hj_even : j % 2 = 0 := by dsimp [j]; omega
          have hj1_odd : ¬ ((j + 1) % 2 = 0) := by dsimp [j]; omega
          rw [dif_pos hj_even, dif_neg hj1_odd]
          have hm_idx : (⟨j / 2, by omega⟩ : Fin (k + 1)) = m :=
            Fin.ext (by dsimp [j]; omega)
          have hr_idx : (⟨(j + 1) / 2, by omega⟩ : Fin k) = r :=
            Fin.ext (by dsimp [j]; omega)
          rw [hm_idx, hr_idx, ← hF3_eq_Cm, ← hF2_eq_Fr, hT_verts, hF0_eq, hF1_eq, hb_τ0, hb_τ1]
          exact hSet4_swap p₀ p₁ _ _
        · let j : ℕ := 2 * r.val + 1
          have hj : j + 1 < (List.ofFn fanGen).length := by rw [List.length_ofFn]; dsimp [j]; omega
          refine ⟨j, hj, ?_⟩
          rw [List.getElem_ofFn, List.getElem_ofFn]
          dsimp only [fanGen]
          have hj_odd : ¬ (j % 2 = 0) := by dsimp [j]; omega
          have hj1_even : (j + 1) % 2 = 0 := by dsimp [j]; omega
          rw [dif_neg hj_odd, dif_pos hj1_even]
          have hr_idx : (⟨j / 2, by omega⟩ : Fin k) = r :=
            Fin.ext (by dsimp [j]; omega)
          have hm_idx : (⟨(j + 1) / 2, by omega⟩ : Fin (k + 1)) = m :=
            Fin.ext (by dsimp [j]; omega)
          rw [hr_idx, hm_idx, ← hF2_eq_Fr, ← hF3_eq_Cm, hT_verts, hF0_eq, hF1_eq, hb_τ0, hb_τ1]
      · have hb2_z0 : b₂ 2 = 0 := (mul_eq_zero.mp hb2_eq0.symm).resolve_left hsgn_ne
        have hF2_LR := hFloor_exh F.2.2.1 hF2_r hrF2 (hF1_eq ▸ hleF12) hb2_z0
        rcases hF2_LR with hL | hR
        · left
          have hF3_eq : F.2.2.2 = chsAfLiftChamber planes isPos τ₂_L :=
            (hLift.2.2.2.2.2.1 τ₂_L hτ2L_base).2.2.2 F.2.2.2 hF3_c (hL ▸ hleF23)
          rw [hT_verts, hF0_eq, hF1_eq, hL, hF3_eq, hb_τ0, hb_τ1]
          change ({p₀, p₁, arrBary planes 1 τ₂_L, chsAfMainApex planes isPos Δ_L} : Set R3) = _
          rw [hSet4_union, hSet4_union, hTriSet_L]
        · right; left
          have hF3_eq : F.2.2.2 = chsAfLiftChamber planes isPos τ₂_R :=
            (hLift.2.2.2.2.2.1 τ₂_R hτ2R_base).2.2.2 F.2.2.2 hF3_c (hR ▸ hleF23)
          rw [hT_verts, hF0_eq, hF1_eq, hR, hF3_eq, hb_τ0, hb_τ1]
          change ({p₀, p₁, arrBary planes 1 τ₂_R, chsAfMainApex planes isPos Δ_R} : Set R3) = _
          rw [hSet4_union, hSet4_union, hTriSet_R]
  intro planes C₂ C₂_rim C₂_sub ε₀ isPos
    hRim_sub hComp_C2 hComp_rim hOpen_C2 hOpen_rim hC2_sub_rim
    hε₀ hε₀_lt1 hGrid _hLidPos _hLidNeg hArr hTrap
  have hLift : ChsAfBaseLiftSpec planes C₂ C₂_rim ε₀ isPos :=
    hPart1 planes C₂ C₂_rim ε₀ isPos hRim_sub hTrap.1 hTrap.2.1 hε₀ hε₀_lt1 hGrid hArr
  refine ⟨chsAfMainApex planes isPos, chsAfEdgeFan planes isPos, ?_, ?_⟩
  · exact hLift.2.2.2.2.2.2
  · intro Δ_L hΔ_L Δ_R hΔ_R hne_Δ u v hu hv huv_L huv_R
    have hD := hPart2 planes C₂ C₂_rim C₂_sub ε₀ isPos Δ_L Δ_R u v
      hComp_C2 hComp_rim hOpen_C2 hOpen_rim hC2_sub_rim hGrid hArr hTrap hLift
      hΔ_L hΔ_R hne_Δ hu hv huv_L huv_R
    by_cases hEq_face : chsAfTriFace2 planes Δ_L = chsAfTriFace2 planes Δ_R
    · exact hD.1 hEq_face
    · obtain ⟨h0r, h1r, hrk0, hrk1, hle01, hb0, hb1, hv_U, h2Lb, h2Rb,
        hle12L, hle12R, hSetL, hSetR, hPerpL, hPerpR, hExh⟩ := hD.2 hEq_face
      exact hPart3 planes C₂ C₂_rim ε₀ isPos Δ_L Δ_R u v
        hRim_sub hTrap.2.1 hε₀ hε₀_lt1 hGrid hArr hLift hΔ_L hΔ_R hEq_face
        h0r h1r hrk0 hrk1 hle01 hb0 hb1 hv_U h2Lb h2Rb
        hle12L hle12R hSetL hSetR hPerpL hPerpR hExh


theorem collar_half_slab_flag_triangulation : ∀ (C₂ C₂_rim : List (ℝ × ℝ)) (ε₀ : ℝ) (cells_col2 : List PolyCell3) (Φ₂₁ : R3 → R3),
      IsSimplePoly2D C₂ →
      IsSimplePoly2D C₂_rim →
      jordanDisk2D C₂_rim ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
      IsCompact (jordanDisk2D C₂) →
      IsCompact (jordanDisk2D C₂_rim) →
      IsOpen (jordanInt2D C₂) →
      IsOpen (jordanInt2D C₂_rim) →
      jordanDisk2D C₂ ⊆ jordanInt2D C₂_rim →
      0 < ε₀ → ε₀ < 1 →
      (let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
       let W_col2 : Set R3 := {x : R3 | (x 0, x 1) ∈ B_col2 ∧ |x 2| ≤ ε₀}
       IsCompact B_col2 →
       IsPolyCellPartition W_col2 cells_col2 →
       IsPiecewiseAffineMapOn W_col2 Φ₂₁ →
       ∃ (C₂_sub : List (ℝ × ℝ))
         (T₀ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
         (tets_pos tets_neg : List Tet3)
         (mainApex_pos mainApex_neg : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → R3)
         (edgeFan_pos edgeFan_neg :
           ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) →
           ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) →
           (ℝ × ℝ) → (ℝ × ℝ) → List R3),
         CollarBaseTriSpec C₂ C₂_rim Φ₂₁ C₂_sub T₀ ∧
         CollarHalfSlabMeshSpec C₂ C₂_rim ε₀ Φ₂₁ T₀ true tets_pos mainApex_pos edgeFan_pos ∧
         CollarHalfSlabMeshSpec C₂ C₂_rim ε₀ Φ₂₁ T₀ false tets_neg mainApex_neg edgeFan_neg) :=
by
  classical
  intro C₂ C₂_rim ε₀ cells_col2 Φ₂₁
    hSimp_C2 hSimp_rim hRim_sub hComp_C2 hComp_rim hOpen_C2 hOpen_rim
    hC2_sub_rim hε₀ hε₀_lt1 B_col2 W_col2 hComp_Bcol2 _hPart_Wcol2 hPA_Φ21
  obtain ⟨_, cells_Φ, hPart_Φ, hAff_Φ⟩ := hPA_Φ21
  let slabPlanes : List (R3 × ℝ) :=
    [(BraidClosure.mkR3 0 0 1, ε₀), (BraidClosure.mkR3 0 0 (-1), ε₀)]
  let cellPlanes : List (R3 × ℝ) :=
    ((cells_col2 ++ cells_Φ).flatten).filter
      (fun p => @decide (p.1 ≠ 0) (Classical.propDecidable _))
  let planes : List (R3 × ℝ) :=
    arrGridPlanes 1 1 ++ slabPlanes ++ cellPlanes ++
      chsPolyEdgePlanes C₂ ++ chsPolyEdgePlanes C₂_rim
  have hAxis_ne : ∀ j : Fin 3, arrAxisVec j ≠ 0 := by
    intro j h0
    fin_cases j
    · have h : (arrAxisVec ⟨0, by decide⟩) 0 = (0 : R3) 0 := congrArg (fun v : R3 => v 0) h0
      dsimp [arrAxisVec, BraidClosure.mkR3] at h
      norm_num at h
    · have h : (arrAxisVec ⟨1, by decide⟩) 1 = (0 : R3) 1 := congrArg (fun v : R3 => v 1) h0
      dsimp [arrAxisVec, BraidClosure.mkR3] at h
      norm_num at h
    · have h : (arrAxisVec ⟨2, by decide⟩) 2 = (0 : R3) 2 := congrArg (fun v : R3 => v 2) h0
      dsimp [arrAxisVec, BraidClosure.mkR3] at h
      norm_num at h
  have hGrid_ne : ∀ p ∈ arrGridPlanes 1 1, p.1 ≠ 0 := by
    intro p hp
    dsimp [arrGridPlanes] at hp
    rcases List.mem_flatMap.mp hp with ⟨j, _, hj⟩
    rcases List.mem_map.mp hj with ⟨_, _, rfl⟩
    exact hAxis_ne j
  have hSlab_ne : ∀ p ∈ slabPlanes, p.1 ≠ 0 := by
    intro p hp
    simp only [slabPlanes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · intro h0
      have h : (BraidClosure.mkR3 0 0 1) 2 = (0 : R3) 2 := congrArg (fun v : R3 => v 2) h0
      dsimp [BraidClosure.mkR3] at h
      norm_num at h
    · intro h0
      have h : (BraidClosure.mkR3 0 0 (-1)) 2 = (0 : R3) 2 := congrArg (fun v : R3 => v 2) h0
      dsimp [BraidClosure.mkR3] at h
      norm_num at h
  have hCell_ne : ∀ p ∈ cellPlanes, p.1 ≠ 0 := by
    intro p hp
    dsimp only [cellPlanes] at hp
    have hd := List.of_mem_filter hp
    exact @of_decide_eq_true (p.1 ≠ 0) (Classical.propDecidable _) hd
  have hPolyEdge_ne : ∀ (Q : List (ℝ × ℝ)), ∀ p ∈ chsPolyEdgePlanes Q, p.1 ≠ 0 := by
    intro Q p hp
    dsimp only [chsPolyEdgePlanes] at hp
    have hd := List.of_mem_filter hp
    exact @of_decide_eq_true (p.1 ≠ 0) (Classical.propDecidable _) hd
  have hPlanes_ne : ∀ p ∈ planes, p.1 ≠ 0 := by
    intro p hp
    rcases List.mem_append.mp hp with hp4 | hp_rim
    · rcases List.mem_append.mp hp4 with hp3 | hp_C2
      · rcases List.mem_append.mp hp3 with hp2 | hp_cell
        · rcases List.mem_append.mp hp2 with hp_grid | hp_slab
          · exact hGrid_ne p hp_grid
          · exact hSlab_ne p hp_slab
        · exact hCell_ne p hp_cell
      · exact hPolyEdge_ne C₂ p hp_C2
    · exact hPolyEdge_ne C₂_rim p hp_rim
  have hGrid : HasCubeGridPlanes planes 1 1 := by
    refine ⟨by norm_num, le_rfl, hPlanes_ne, ?_⟩
    intro p hp
    exact List.mem_append_left _
      (List.mem_append_left _
        (List.mem_append_left _
          (List.mem_append_left _ hp)))
  have hSlab_sub : ∀ p ∈ slabPlanes, p ∈ planes := fun p hp =>
    List.mem_append_left _
      (List.mem_append_left _
        (List.mem_append_left _
          (List.mem_append_right _ hp)))
  have hSlab_pos : (BraidClosure.mkR3 0 0 1, ε₀) ∈ planes :=
    hSlab_sub _ List.mem_cons_self
  have hSlab_neg : (BraidClosure.mkR3 0 0 (-1), ε₀) ∈ planes :=
    hSlab_sub _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hCells_Φ_sub : ∀ p ∈ cells_Φ.flatten, p.1 ≠ 0 → p ∈ planes := by
    intro p hp hne
    have hp_flat : p ∈ (cells_col2 ++ cells_Φ).flatten := by
      rw [List.flatten_append]
      exact List.mem_append_right _ hp
    have hp_filt : p ∈ cellPlanes :=
      List.mem_filter_of_mem hp_flat (@decide_eq_true _ (Classical.propDecidable _) hne)
    exact List.mem_append_left _
      (List.mem_append_left _
        (List.mem_append_right _ hp_filt))
  have hEdge_C2 : ∀ p ∈ chsPolyEdgePlanes C₂, p ∈ planes := fun p hp =>
    List.mem_append_left _ (List.mem_append_right _ hp)
  have hEdge_rim : ∀ p ∈ chsPolyEdgePlanes C₂_rim, p ∈ planes := fun p hp =>
    List.mem_append_right _ hp
  have hArr : ArrPosetDiamondAndCarrierSpec planes 1 1 :=
    arrangement_face_poset_barycenters_and_carrier_bij planes 1 1 hGrid
  obtain ⟨C₂_sub, hTrap⟩ :=
    chs_annular_closure_and_c2_subdivision planes C₂ C₂_rim
      hSimp_C2 hSimp_rim hRim_sub hComp_C2 hComp_rim hOpen_C2 hOpen_rim
      hC2_sub_rim hGrid hArr hEdge_C2 hEdge_rim
  obtain ⟨hBaseTri, hCells⟩ :=
    chs_base_tri_and_half_slab_cells planes C₂ C₂_rim C₂_sub ε₀ cells_Φ Φ₂₁
      hSimp_C2 hSimp_rim hRim_sub hComp_C2 hComp_rim hOpen_C2 hOpen_rim
      hC2_sub_rim hε₀ hε₀_lt1 hComp_Bcol2 hPart_Φ hAff_Φ
      hGrid hSlab_pos hSlab_neg hCells_Φ_sub hArr hTrap
  obtain ⟨mainApex_pos, edgeFan_pos, hApexFan_pos⟩ :=
    chs_half_slab_apex_and_slope_fan planes C₂ C₂_rim C₂_sub ε₀ true
      hRim_sub hComp_C2 hComp_rim hOpen_C2 hOpen_rim
      hC2_sub_rim hε₀ hε₀_lt1 hGrid hSlab_pos hSlab_neg hArr hTrap
  obtain ⟨mainApex_neg, edgeFan_neg, hApexFan_neg⟩ :=
    chs_half_slab_apex_and_slope_fan planes C₂ C₂_rim C₂_sub ε₀ false
      hRim_sub hComp_C2 hComp_rim hOpen_C2 hOpen_rim
      hC2_sub_rim hε₀ hε₀_lt1 hGrid hSlab_pos hSlab_neg hArr hTrap
  rcases hCells true with ⟨hc1_p, hc2_p, hc3_p, hc4_p, hc5_p, hc6_p, hc7_p⟩
  rcases hApexFan_pos with ⟨ha8_p, ha9_p⟩
  rcases hCells false with ⟨hc1_n, hc2_n, hc3_n, hc4_n, hc5_n, hc6_n, hc7_n⟩
  rcases hApexFan_neg with ⟨ha8_n, ha9_n⟩
  exact ⟨C₂_sub, chsBuildBaseT0 planes C₂ C₂_rim,
    chsBuildHalfTets planes C₂ C₂_rim ε₀ true,
    chsBuildHalfTets planes C₂ C₂_rim ε₀ false,
    mainApex_pos, mainApex_neg, edgeFan_pos, edgeFan_neg,
    hBaseTri,
    ⟨hc1_p, hc2_p, hc3_p, hc4_p, hc5_p, hc6_p, hc7_p, ha8_p, ha9_p⟩,
    ⟨hc1_n, hc2_n, hc3_n, hc4_n, hc5_n, hc6_n, hc7_n, ha8_n, ha9_n⟩⟩


theorem simple_poly_edge_eq_jordan_and_inj_image : (∀ (P Q : List (ℝ × ℝ)),
      IsSimplePoly2D P →
      IsSimplePoly2D Q →
      polyEdgeSet2D P = polyEdgeSet2D Q →
      jordanInt2D P = jordanInt2D Q ∧ jordanDisk2D P = jordanDisk2D Q) ∧
    (∀ (P : List (ℝ × ℝ)) (ψ : ℝ × ℝ → ℝ × ℝ),
      IsSimplePoly2D P →
      Set.InjOn ψ (polyEdgeSet2D P) →
      (∀ j : Fin P.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        ψ ((1 - α) • (P[j.val]'j.isLt) +
            α • (P[(j.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) =
          (1 - α) • ψ (P[j.val]'j.isLt) +
            α • ψ (P[(j.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) →
      IsSimplePoly2D (P.map ψ) ∧ polyEdgeSet2D (P.map ψ) = ψ '' polyEdgeSet2D P) :=
by
  classical
  have hGetCongr : ∀ {K : List (ℝ × ℝ)} {k₁ k₂ : ℕ} (h₁ : k₁ < K.length) (h₂ : k₂ < K.length),
      k₁ = k₂ → K[k₁]'h₁ = K[k₂]'h₂ := by
    rintro _ _ _ _ _ rfl
    rfl
  constructor
  · intro P Q hSimpP hSimpQ hEdge
    let straddles : (ℝ × ℝ) → (ℝ × ℝ) → ℝ → Prop := fun a b y =>
      (a.2 < y ∧ y < b.2) ∨ (b.2 < y ∧ y < a.2)
    let rayHitX : (ℝ × ℝ) → (ℝ × ℝ) → ℝ → ℝ := fun a b y =>
      a.1 + (b.1 - a.1) / (b.2 - a.2) * (y - a.2)
    have hSegHit : ∀ (a b : ℝ × ℝ) (y : ℝ), a.2 ≠ y → b.2 ≠ y →
        ∀ t : ℝ, (t, y) ∈ segment ℝ a b ↔ straddles a b y ∧ t = rayHitX a b y := by
      intro a b y ha hb t
      rw [segment_eq_image ℝ a b]
      constructor
      · rintro ⟨θ, ⟨hθ0, hθ1⟩, hpt⟩
        have hpt1 : (1 - θ) * a.1 + θ * b.1 = t := by
          simpa only [Prod.smul_fst, Prod.fst_add, smul_eq_mul] using congrArg Prod.fst hpt
        have hpt2 : (1 - θ) * a.2 + θ * b.2 = y := by
          simpa only [Prod.smul_snd, Prod.snd_add, smul_eq_mul] using congrArg Prod.snd hpt
        have hθ_ne0 : θ ≠ 0 := by
          intro h0
          rw [h0] at hpt2
          exact ha (by linarith)
        have hθ_ne1 : θ ≠ 1 := by
          intro h1
          rw [h1] at hpt2
          exact hb (by linarith)
        have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθ_ne0)
        have h1θ_pos : 0 < 1 - θ := by
          have : θ < 1 := lt_of_le_of_ne hθ1 hθ_ne1
          linarith
        have hmul_y : θ * (b.2 - a.2) = y - a.2 := by linarith
        have hba_ne : b.2 - a.2 ≠ 0 := by
          intro hzero
          rw [hzero, mul_zero] at hmul_y
          exact ha (by linarith)
        have hStr : straddles a b y := by
          rcases lt_or_gt_of_ne (sub_ne_zero.mp hba_ne) with hlt | hgt
          · exact Or.inr ⟨by nlinarith, by nlinarith⟩
          · exact Or.inl ⟨by nlinarith, by nlinarith⟩
        have ht_eq : t = rayHitX a b y := by
          dsimp only [rayHitX]
          have hθ_eq : θ = (y - a.2) / (b.2 - a.2) := eq_div_of_mul_eq hba_ne hmul_y
          rw [← hpt1, hθ_eq]
          field_simp [hba_ne]
          ring
        exact ⟨hStr, ht_eq⟩
      · rintro ⟨hStr, rfl⟩
        have hba_ne : b.2 - a.2 ≠ 0 := by
          rcases hStr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> intro h0 <;> linarith
        let θ : ℝ := (y - a.2) / (b.2 - a.2)
        have h1θ_eq : 1 - θ = (b.2 - y) / (b.2 - a.2) := by
          dsimp only [θ]
          field_simp [hba_ne]
          ring
        have hθ_Icc : θ ∈ Set.Icc (0 : ℝ) 1 := by
          rcases hStr with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hpos1 : 0 < θ := div_pos (by linarith) (by linarith)
            have hpos2 : 0 < 1 - θ := by rw [h1θ_eq]; exact div_pos (by linarith) (by linarith)
            exact ⟨le_of_lt hpos1, by linarith⟩
          · have hpos1 : 0 < θ := div_pos_of_neg_of_neg (by linarith) (by linarith)
            have hpos2 : 0 < 1 - θ := by rw [h1θ_eq]; exact div_pos_of_neg_of_neg (by linarith) (by linarith)
            exact ⟨le_of_lt hpos1, by linarith⟩
        refine ⟨θ, hθ_Icc, ?_⟩
        apply Prod.ext
        · dsimp only [rayHitX, θ]
          simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
          field_simp [hba_ne]
          ring
        · dsimp only [θ]
          simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
          field_simp [hba_ne]
          ring
    have hSegCross : ∀ (a b : ℝ × ℝ) (t₀ y : ℝ), a.2 ≠ y → b.2 ≠ y →
        (edgeCrossInt a b (t₀, y) = 0 ∨ edgeCrossInt a b (t₀, y) = 1 ∨ edgeCrossInt a b (t₀, y) = -1) ∧
        (edgeCrossInt a b (t₀, y) ≠ 0 ↔ straddles a b y ∧ t₀ < rayHitX a b y) := by
      intro a b t₀ y ha hb
      by_cases h1 : a.2 ≤ y ∧ y < b.2
      · have hay : a.2 < y := lt_of_le_of_ne h1.1 ha
        have hStr : straddles a b y := Or.inl ⟨hay, h1.2⟩
        have hba_pos : 0 < b.2 - a.2 := by linarith
        have hba_ne : b.2 - a.2 ≠ 0 := ne_of_gt hba_pos
        have hIdent : (rayHitX a b y - t₀) * (b.2 - a.2) =
            (b.1 - a.1) * (y - a.2) - (t₀ - a.1) * (b.2 - a.2) := by
          dsimp only [rayHitX]
          field_simp [hba_ne]
          ring
        by_cases hlt : (t₀ - a.1) * (b.2 - a.2) < (b.1 - a.1) * (y - a.2)
        · have hc : edgeCrossInt a b (t₀, y) = 1 := by
            unfold edgeCrossInt
            dsimp only
            rw [if_pos h1, if_pos hlt]
          rw [hc]
          refine ⟨Or.inr (Or.inl rfl), ?_⟩
          have ht₀_lt : t₀ < rayHitX a b y := by nlinarith
          exact ⟨fun _ => ⟨hStr, ht₀_lt⟩, fun _ => by norm_num⟩
        · have hc : edgeCrossInt a b (t₀, y) = 0 := by
            unfold edgeCrossInt
            dsimp only
            rw [if_pos h1, if_neg hlt]
          rw [hc]
          refine ⟨Or.inl rfl, ?_⟩
          constructor
          · intro h0; exact absurd rfl h0
          · rintro ⟨_, ht₀_lt⟩
            exfalso
            apply hlt
            nlinarith
      · by_cases h2 : b.2 ≤ y ∧ y < a.2
        · have hby : b.2 < y := lt_of_le_of_ne h2.1 hb
          have hStr : straddles a b y := Or.inr ⟨hby, h2.2⟩
          have hab_pos : 0 < a.2 - b.2 := by linarith
          have hba_ne : b.2 - a.2 ≠ 0 := by linarith
          have hIdent : (rayHitX a b y - t₀) * (a.2 - b.2) =
              (a.1 - b.1) * (y - b.2) - (t₀ - b.1) * (a.2 - b.2) := by
            dsimp only [rayHitX]
            field_simp [hba_ne]
            ring
          by_cases hlt : (t₀ - b.1) * (a.2 - b.2) < (a.1 - b.1) * (y - b.2)
          · have hc : edgeCrossInt a b (t₀, y) = -1 := by
              unfold edgeCrossInt
              dsimp only
              rw [if_neg h1, if_pos h2, if_pos hlt]
            rw [hc]
            refine ⟨Or.inr (Or.inr rfl), ?_⟩
            have ht₀_lt : t₀ < rayHitX a b y := by nlinarith
            exact ⟨fun _ => ⟨hStr, ht₀_lt⟩, fun _ => by norm_num⟩
          · have hc : edgeCrossInt a b (t₀, y) = 0 := by
              unfold edgeCrossInt
              dsimp only
              rw [if_neg h1, if_pos h2, if_neg hlt]
            rw [hc]
            refine ⟨Or.inl rfl, ?_⟩
            constructor
            · intro h0; exact absurd rfl h0
            · rintro ⟨_, ht₀_lt⟩
              exfalso
              apply hlt
              nlinarith
        · have hc : edgeCrossInt a b (t₀, y) = 0 := by
            unfold edgeCrossInt
            dsimp only
            rw [if_neg h1, if_neg h2]
          rw [hc]
          refine ⟨Or.inl rfl, ?_⟩
          constructor
          · intro h0; exact absurd rfl h0
          · rintro ⟨hStr, _⟩
            exfalso
            rcases hStr with ⟨ha1, hb1⟩ | ⟨hb1, ha1⟩
            · exact h1 ⟨le_of_lt ha1, hb1⟩
            · exact h2 ⟨le_of_lt hb1, ha1⟩
    have hSegRayIff : ∀ (a b : ℝ × ℝ) (t₀ y t : ℝ), a.2 ≠ y → b.2 ≠ y →
        ((t₀ < t ∧ (t, y) ∈ segment ℝ a b) ↔
          (edgeCrossInt a b (t₀, y) ≠ 0 ∧ rayHitX a b y = t)) := by
      intro a b t₀ y t ha hb
      rw [hSegHit a b y ha hb t, (hSegCross a b t₀ y ha hb).2]
      constructor
      · rintro ⟨ht, hStr, rfl⟩
        exact ⟨⟨hStr, ht⟩, rfl⟩
      · rintro ⟨⟨hStr, ht⟩, rfl⟩
        exact ⟨ht, hStr, rfl⟩
    have hPolyParity : ∀ (R : List (ℝ × ℝ)), IsSimplePoly2D R →
        ∀ (t₀ y : ℝ), (∀ v ∈ R, v.2 ≠ y) →
        ∃ S : Finset ℝ,
          (↑S : Set ℝ) = {t : ℝ | t₀ < t ∧ (t, y) ∈ polyEdgeSet2D R} ∧
          (wRay R (t₀, y)) % 2 = (S.card : ℤ) % 2 := by
      intro R hSimp t₀ y hNoV
      let L := R.length
      let a : Fin L → ℝ × ℝ := fun i => R[i.val]'i.isLt
      let b : Fin L → ℝ × ℝ := fun i =>
        R[(i.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      let hit : Fin L → ℝ := fun i => rayHitX (a i) (b i) y
      have ha_ne : ∀ i : Fin L, (a i).2 ≠ y := fun i => hNoV (a i) (List.getElem_mem _)
      have hb_ne : ∀ i : Fin L, (b i).2 ≠ y := fun i => hNoV (b i) (List.getElem_mem _)
      let F_R : Finset (Fin L) := Finset.univ.filter (fun i => edgeCrossInt (a i) (b i) (t₀, y) ≠ 0)
      let S : Finset ℝ := F_R.image hit
      refine ⟨S, ?_, ?_⟩
      · ext t
        simp only [S, F_R, Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, Set.mem_ofPred_eq, polyEdgeSet2D, Set.mem_iUnion]
        constructor
        · rintro ⟨i, hi_nz, rfl⟩
          obtain ⟨ht₀, hmem⟩ := (hSegRayIff (a i) (b i) t₀ y (hit i) (ha_ne i) (hb_ne i)).mpr ⟨hi_nz, rfl⟩
          exact ⟨ht₀, i, hmem⟩
        · rintro ⟨ht₀, i, hmem⟩
          obtain ⟨hi_nz, hhit⟩ := (hSegRayIff (a i) (b i) t₀ y t (ha_ne i) (hb_ne i)).mp ⟨ht₀, hmem⟩
          exact ⟨i, hi_nz, hhit⟩
      · have hInj : Set.InjOn hit ↑F_R := by
          intro i hi j hj hhit_eq
          have hi_nz : edgeCrossInt (a i) (b i) (t₀, y) ≠ 0 :=
            (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
          have hj_nz : edgeCrossInt (a j) (b j) (t₀, y) ≠ 0 :=
            (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
          let q : ℝ × ℝ := (hit i, y)
          have hq_i : q ∈ segment ℝ (a i) (b i) :=
            ((hSegRayIff (a i) (b i) t₀ y (hit i) (ha_ne i) (hb_ne i)).mpr ⟨hi_nz, rfl⟩).2
          have hq_j : q ∈ segment ℝ (a j) (b j) :=
            ((hSegRayIff (a j) (b j) t₀ y (hit i) (ha_ne j) (hb_ne j)).mpr ⟨hj_nz, hhit_eq.symm⟩).2
          by_contra hne
          have hval_ne : i.val ≠ j.val := fun hv => hne (Fin.ext hv)
          by_cases hij : (i.val + 1) % L = j.val
          · have hbj_idx : (j.val + 1) % L = (i.val + 2) % L := by
              rw [← hij, Nat.mod_add_mod]
            have haj : a j = b i := hGetCongr j.isLt _ hij.symm
            have hbj : b j = R[(i.val + 2) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) :=
              hGetCongr _ _ hbj_idx
            rw [haj, hbj] at hq_j
            have hq_eq : q = b i := Set.mem_singleton_iff.mp (hSimp.2.2.1 i ⟨hq_i, hq_j⟩)
            exact hb_ne i (congrArg Prod.snd hq_eq).symm
          · by_cases hji : (j.val + 1) % L = i.val
            · have hbi_idx : (i.val + 1) % L = (j.val + 2) % L := by
                rw [← hji, Nat.mod_add_mod]
              have hai : a i = b j := hGetCongr i.isLt _ hji.symm
              have hbi : b i = R[(j.val + 2) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) :=
                hGetCongr _ _ hbi_idx
              rw [hai, hbi] at hq_i
              have hq_eq : q = b j := Set.mem_singleton_iff.mp (hSimp.2.2.1 j ⟨hq_j, hq_i⟩)
              exact hb_ne j (congrArg Prod.snd hq_eq).symm
            · exact Set.disjoint_left.mp (hSimp.2.2.2 i j hval_ne hij hji) hq_i hq_j
        have hCard : S.card = F_R.card := Finset.card_image_of_injOn hInj
        have hwRay_sum : wRay R (t₀, y) = ∑ i ∈ F_R, edgeCrossInt (a i) (b i) (t₀, y) := by
          unfold wRay
          rw [← Fin.sum_univ_def]
          refine (Finset.sum_subset (Finset.subset_univ F_R) ?_).symm
          intro i _ hi_not
          simp only [F_R, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi_not
          exact hi_not
        rw [hwRay_sum, Finset.sum_int_mod]
        have hTermMod : ∀ i ∈ F_R, (edgeCrossInt (a i) (b i) (t₀, y)) % 2 = 1 := by
          intro i hi
          have hi_nz : edgeCrossInt (a i) (b i) (t₀, y) ≠ 0 := (Finset.mem_filter.mp hi).2
          rcases (hSegCross (a i) (b i) t₀ y (ha_ne i) (hb_ne i)).1 with h0 | h1 | hm1
          · exact absurd h0 hi_nz
          · rw [h1]; norm_num
          · rw [hm1]; norm_num
        rw [Finset.sum_congr rfl hTermMod, Finset.sum_const, nsmul_one, hCard]
    have hClosedSeg : ∀ u v : ℝ × ℝ, IsClosed (segment ℝ u v) := by
      intro u v
      rw [segment_eq_image ℝ u v]
      have hCont : Continuous (fun θ : ℝ => (1 - θ) • u + θ • v) :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      exact (isCompact_Icc.image hCont).isClosed
    have hClosedE : IsClosed (polyEdgeSet2D P) :=
      isClosed_iUnion_of_finite fun i : Fin P.length => hClosedSeg _ _
    have hMod2Nz : ∀ w ε : ℤ, (ε = 1 ∨ ε = -1) → (w = 0 ∨ w = ε) → (w ≠ 0 ↔ w % 2 = 1) := by
      intro w ε hε hw
      rcases hε with rfl | rfl <;> rcases hw with rfl | rfl <;> omega
    obtain ⟨ε_P, tris_P, hTriP, _⟩ :=
      meisters_polygon_triangulation_and_parabola_homeo w_ray_engine_and_triangle P hSimpP
    obtain ⟨ε_Q, tris_Q, hTriQ, _⟩ :=
      meisters_polygon_triangulation_and_parabola_homeo w_ray_engine_and_triangle Q hSimpQ
    have hInt : jordanInt2D P = jordanInt2D Q := by
      ext x₀
      simp only [jordanInt2D, Set.mem_ofPred_eq]
      by_cases hx₀ : x₀ ∈ polyEdgeSet2D P
      · have hx₀Q : x₀ ∈ polyEdgeSet2D Q := hEdge ▸ hx₀
        simp [hx₀, hx₀Q]
      · have hx₀Q : x₀ ∉ polyEdgeSet2D Q := fun h => hx₀ (hEdge.symm ▸ h)
        simp only [hx₀, hx₀Q, not_false_eq_true, true_and]
        obtain ⟨r₀, hr₀, hBall⟩ := Metric.isOpen_iff.mp hClosedE.isOpen_compl x₀ hx₀
        have hDisjP : Disjoint (Metric.ball x₀ r₀) (polyEdgeSet2D P) :=
          Set.disjoint_left.mpr fun z hz => hBall hz
        have hDisjQ : Disjoint (Metric.ball x₀ r₀) (polyEdgeSet2D Q) :=
          hEdge ▸ hDisjP
        let V_PQ : Finset ℝ := (P.toFinset ∪ Q.toFinset).image Prod.snd
        obtain ⟨y_star, hy_Ioo, hy_not⟩ :=
          (Set.Ioo_infinite (show x₀.2 - r₀ < x₀.2 + r₀ by linarith)).exists_notMem_finset V_PQ
        have hNoVP : ∀ v ∈ P, v.2 ≠ y_star := by
          intro v hv heq
          apply hy_not
          exact Finset.mem_image.mpr ⟨v, Finset.mem_union_left _ (List.mem_toFinset.mpr hv), heq⟩
        have hNoVQ : ∀ v ∈ Q, v.2 ≠ y_star := by
          intro v hv heq
          apply hy_not
          exact Finset.mem_image.mpr ⟨v, Finset.mem_union_right _ (List.mem_toFinset.mpr hv), heq⟩
        let p₀ : ℝ × ℝ := (x₀.1, y_star)
        have hx₀_ball : x₀ ∈ Metric.ball x₀ r₀ := Metric.mem_ball_self hr₀
        have hp₀_ball : p₀ ∈ Metric.ball x₀ r₀ := by
          rw [Metric.mem_ball, Prod.dist_eq]
          dsimp only [p₀]
          rw [dist_self, Real.dist_eq]
          exact max_lt hr₀ (abs_lt.mpr ⟨by linarith [hy_Ioo.1], by linarith [hy_Ioo.2]⟩)
        have hp₀P : p₀ ∉ polyEdgeSet2D P := hBall hp₀_ball
        have hp₀Q : p₀ ∉ polyEdgeSet2D Q := fun h => hp₀P (hEdge.symm ▸ h)
        have hwP_eq : wRay P x₀ = wRay P p₀ :=
          w_ray_engine_and_triangle.2.2.1 P hSimpP.1 (Metric.ball x₀ r₀)
            (convex_ball x₀ r₀).isPreconnected hDisjP x₀ hx₀_ball p₀ hp₀_ball
        have hwQ_eq : wRay Q x₀ = wRay Q p₀ :=
          w_ray_engine_and_triangle.2.2.1 Q hSimpQ.1 (Metric.ball x₀ r₀)
            (convex_ball x₀ r₀).isPreconnected hDisjQ x₀ hx₀_ball p₀ hp₀_ball
        obtain ⟨S_P, hSP_set, hSP_mod⟩ := hPolyParity P hSimpP x₀.1 y_star hNoVP
        obtain ⟨S_Q, hSQ_set, hSQ_mod⟩ := hPolyParity Q hSimpQ x₀.1 y_star hNoVQ
        have hSP_eq_SQ : S_P = S_Q := by
          apply Finset.coe_inj.mp
          rw [hSP_set, hSQ_set, hEdge]
        have hw_mod_eq : (wRay P p₀) % 2 = (wRay Q p₀) % 2 := by
          rw [hSP_mod, hSQ_mod, hSP_eq_SQ]
        have hwP_bin : wRay P p₀ = 0 ∨ wRay P p₀ = ε_P := (hTriP.2.2.2.2.1 p₀ hp₀P).2
        have hwQ_bin : wRay Q p₀ = 0 ∨ wRay Q p₀ = ε_Q := (hTriQ.2.2.2.2.1 p₀ hp₀Q).2
        rw [hwP_eq, hwQ_eq, hMod2Nz _ _ hTriP.1 hwP_bin, hMod2Nz _ _ hTriQ.1 hwQ_bin, hw_mod_eq]
    exact ⟨hInt, by simp only [jordanDisk2D, hEdge, hInt]⟩
  · intro P ψ hSimp hInj hAff
    let P' := P.map ψ
    have hLen : P'.length = P.length := List.length_map ψ
    let u : Fin P.length → ℝ × ℝ := fun j => P[j.val]'j.isLt
    let v : Fin P.length → ℝ × ℝ := fun j =>
      P[(j.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
    have hSubSeg : ∀ j : Fin P.length, segment ℝ (u j) (v j) ⊆ polyEdgeSet2D P :=
      fun j _ hp => Set.mem_iUnion.mpr ⟨j, hp⟩
    have hSegImg : ∀ j : Fin P.length,
        ψ '' segment ℝ (u j) (v j) = segment ℝ (ψ (u j)) (ψ (v j)) := by
      intro j
      rw [segment_eq_image ℝ (u j) (v j), segment_eq_image ℝ (ψ (u j)) (ψ (v j)),
        Set.image_image]
      refine Set.image_congr fun α hα => ?_
      exact hAff j α hα
    have hSegMap : ∀ i' : Fin P'.length,
        let i : Fin P.length := ⟨i'.val, hLen ▸ i'.isLt⟩
        segment ℝ (P'[i'.val]'i'.isLt)
          (P'[(i'.val + 1) % P'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt))) =
        ψ '' segment ℝ (u i) (v i) := by
      intro i' i
      have hg0 : P'[i'.val]'i'.isLt = ψ (u i) := by
        dsimp only [P', u, i]
        rw [List.getElem_map]
      have hmod : (i'.val + 1) % P'.length = (i.val + 1) % P.length :=
        congrArg (fun m => (i'.val + 1) % m) hLen
      have hg1 : P'[(i'.val + 1) % P'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)) =
          ψ (v i) := by
        have hlt : (i.val + 1) % P.length < P'.length := hLen.symm ▸ Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
        rw [hGetCongr _ hlt hmod]
        dsimp only [P', v]
        rw [List.getElem_map]
      rw [hg0, hg1, hSegImg i]
    have hEdgeMap : polyEdgeSet2D P' = ψ '' polyEdgeSet2D P := by
      ext q
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      constructor
      · rintro ⟨i', hq⟩
        let i : Fin P.length := ⟨i'.val, hLen ▸ i'.isLt⟩
        rw [hSegMap i'] at hq
        rcases hq with ⟨p, hp, rfl⟩
        exact ⟨p, Set.mem_iUnion.mpr ⟨i, hp⟩, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        rcases Set.mem_iUnion.mp hp with ⟨i, hi⟩
        let i' : Fin P'.length := ⟨i.val, hLen.symm ▸ i.isLt⟩
        refine ⟨i', ?_⟩
        rw [hSegMap i']
        exact ⟨p, hi, rfl⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, hEdgeMap⟩
    · rw [hLen]
      exact hSimp.1
    · intro i'
      let i : Fin P.length := ⟨i'.val, hLen ▸ i'.isLt⟩
      have hg0 : P'[i'.val]'i'.isLt = ψ (u i) := by
        dsimp only [P', u, i]
        rw [List.getElem_map]
      have hmod : (i'.val + 1) % P'.length = (i.val + 1) % P.length :=
        congrArg (fun m => (i'.val + 1) % m) hLen
      have hg1 : P'[(i'.val + 1) % P'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)) =
          ψ (v i) := by
        have hlt : (i.val + 1) % P.length < P'.length := hLen.symm ▸ Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
        rw [hGetCongr _ hlt hmod]
        dsimp only [P', v]
        rw [List.getElem_map]
      rw [hg0, hg1]
      intro heq
      have hu_mem : u i ∈ polyEdgeSet2D P := hSubSeg i (left_mem_segment ℝ _ _)
      have hv_mem : v i ∈ polyEdgeSet2D P := hSubSeg i (right_mem_segment ℝ _ _)
      exact hSimp.2.1 i (hInj hu_mem hv_mem heq)
    · intro i'
      let i : Fin P.length := ⟨i'.val, hLen ▸ i'.isLt⟩
      let i₁' : Fin P'.length := ⟨(i'.val + 1) % P'.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)⟩
      let i₁ : Fin P.length := ⟨i₁'.val, hLen ▸ i₁'.isLt⟩
      have hmod1 : (i'.val + 1) % P'.length = (i.val + 1) % P.length :=
        congrArg (fun m => (i'.val + 1) % m) hLen
      have hmod2 : (i₁'.val + 1) % P'.length = (i'.val + 2) % P'.length := by
        dsimp only [i₁']
        rw [Nat.mod_add_mod]
      have hseg2_eq :
          segment ℝ (P'[(i'.val + 1) % P'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)))
            (P'[(i'.val + 2) % P'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt))) =
          segment ℝ (P'[i₁'.val]'i₁'.isLt)
            (P'[(i₁'.val + 1) % P'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₁'.isLt))) := by
        congr 1
        exact hGetCongr _ _ hmod2.symm
      rw [hSegMap i', hseg2_eq, hSegMap i₁']
      have hu1 : u i₁ = v i := hGetCongr i₁.isLt _ hmod1
      have hv1_idx : (i₁.val + 1) % P.length = (i.val + 2) % P.length := by
        dsimp only [i₁, i₁']
        rw [hmod1, Nat.mod_add_mod]
      have hv1 : v i₁ = P[(i.val + 2) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) :=
        hGetCongr _ _ hv1_idx
      rw [← Set.InjOn.image_inter hInj (hSubSeg i) (hSubSeg i₁)]
      have hinter_sub : segment ℝ (u i) (v i) ∩ segment ℝ (u i₁) (v i₁) ⊆ {v i} := by
        rw [hu1, hv1]
        exact hSimp.2.2.1 i
      refine Set.Subset.trans (Set.image_mono hinter_sub) ?_
      rw [Set.image_singleton]
      have hg1 : P'[(i'.val + 1) % P'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)) =
          ψ (v i) := by
        have hlt : (i.val + 1) % P.length < P'.length := hLen.symm ▸ Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
        rw [hGetCongr _ hlt hmod1]
        dsimp only [P', v]
        rw [List.getElem_map]
      rw [hg1]
    · intro i' j' hne hij' hji'
      let i : Fin P.length := ⟨i'.val, hLen ▸ i'.isLt⟩
      let j : Fin P.length := ⟨j'.val, hLen ▸ j'.isLt⟩
      have hij : (i.val + 1) % P.length ≠ j.val := by
        dsimp only [i, j]
        rwa [← hLen]
      have hji : (j.val + 1) % P.length ≠ i.val := by
        dsimp only [i, j]
        rwa [← hLen]
      rw [hSegMap i', hSegMap j', Set.disjoint_iff_inter_eq_empty,
        ← Set.InjOn.image_inter hInj (hSubSeg i) (hSubSeg j),
        Set.disjoint_iff_inter_eq_empty.mp (hSimp.2.2.2 i j hne hij hji),
        Set.image_empty]


theorem collar_rim_touch_bounds_and_tri_dichotomy : ∀ (C₂ C₂_rim : List (ℝ × ℝ)) (σ_side : ℝ) (Φ₂₁ : R3 → R3)
      (C₂_sub : List (ℝ × ℝ)) (T₀ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      IsSimplePoly2D C₂ →
      IsSimplePoly2D C₂_rim →
      IsCompact (jordanDisk2D C₂) →
      IsCompact (jordanDisk2D C₂_rim) →
      IsOpen (jordanInt2D C₂) →
      IsOpen (jordanInt2D C₂_rim) →
      jordanDisk2D C₂ ⊆ jordanInt2D C₂_rim →
      jordanInt2D C₂_sub = jordanInt2D C₂ →
      (σ_side = 1 ∨ σ_side = -1) →
      (let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
       IsCompact B_col2 →
       (∀ q ∈ polyEdgeSet2D C₂, (Φ₂₁ (mkCubePt q 0)) 2 = 0) →
       (∀ q ∈ B_col2 \ polyEdgeSet2D C₂, 0 < σ_side * (Φ₂₁ (mkCubePt q 0)) 2) →
       CollarBaseTriSpec C₂ C₂_rim Φ₂₁ C₂_sub T₀ →
       ∃ (d_rim h_touch h_rim : ℝ),
         0 < d_rim ∧ 0 < h_touch ∧ 0 < h_rim ∧
         (∀ p ∈ jordanDisk2D C₂, ∀ r ∈ (jordanInt2D C₂_rim)ᶜ,
           d_rim ≤ ‖mkCubePt p 0 - mkCubePt r 0‖) ∧
         (∀ q ∈ B_col2,
           (∃ r ∈ (jordanInt2D C₂_rim)ᶜ, ‖mkCubePt q 0 - mkCubePt r 0‖ ≤ d_rim) →
           h_rim ≤ σ_side * (Φ₂₁ (mkCubePt q 0)) 2) ∧
         (∀ Δ ∈ T₀, ∀ p ∈ tri2Verts Δ, p ∉ polyEdgeSet2D C₂ →
           h_touch ≤ σ_side * (Φ₂₁ (mkCubePt p 0)) 2) ∧
         ctr_TouchingTriDichotomy C₂ C₂_rim C₂_sub T₀) :=
by
  intro C₂ C₂_rim σ_side Φ₂₁ C₂_sub T₀
    hSimp_C2 hSimp_rim hComp_C2 _hComp_rim _hOpen_C2 _hOpen_rim
    hC2_sub_rim hIntEq _hσ_side B_col2
    hComp_Bcol2 hZero_C2 hSign_Φ21 hBaseTri
  obtain ⟨hSimp_sub, hEdge_sub, hwRay_sub, _hT0_ne, _hT0_nodup, hT0_det,
    hT0_disj, hT0_union, hT0_inter, hT0_vertC2, hT0_baseEdge, _hT0_radEdge, hT0_aff⟩ := hBaseTri
  let h : ℝ × ℝ → ℝ := fun q => σ_side * (Φ₂₁ (mkCubePt q 0)) 2
  have hMk_0 : ∀ p : ℝ × ℝ, (mkCubePt p 0) 0 = p.1 := by
    intro p; simp [mkCubePt, BraidClosure.mkR3]
  have hMk_1 : ∀ p : ℝ × ℝ, (mkCubePt p 0) 1 = p.2 := by
    intro p; simp [mkCubePt, BraidClosure.mkR3]
  have hMk_inj : ∀ p q : ℝ × ℝ, mkCubePt p 0 = mkCubePt q 0 → p = q := by
    intro p q heq
    have h1 : p.1 = q.1 := by
      have := congrArg (fun x : R3 => x 0) heq
      simpa only [hMk_0] using this
    have h2 : p.2 = q.2 := by
      have := congrArg (fun x : R3 => x 1) heq
      simpa only [hMk_1] using this
    exact Prod.ext h1 h2
  have hMk_cont : Continuous (fun p : ℝ × ℝ => mkCubePt p 0) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · simpa [mkCubePt, BraidClosure.mkR3] using continuous_fst
    · simpa [mkCubePt, BraidClosure.mkR3] using continuous_snd
    · simpa [mkCubePt, BraidClosure.mkR3] using continuous_const
  have hMk_comb : ∀ (p q : ℝ × ℝ) (t : ℝ),
      mkCubePt ((1 - t) • p + t • q) 0 = (1 - t) • mkCubePt p 0 + t • mkCubePt q 0 := by
    intro p q t
    ext i
    fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3] <;> ring
  have hSegComp : ∀ a b : ℝ × ℝ, IsCompact (segment ℝ a b) := by
    intro a b
    rw [← convexHull_pair a b]
    exact Set.Finite.isCompact_convexHull ℝ ({a, b} : Set (ℝ × ℝ)).toFinite
  
  have hSegDetZero : ∀ x y p : ℝ × ℝ, p ∈ segment ℝ x y → det2D (y - x) (p - x) = 0 := by
    rintro x y _ ⟨u, v, _, _, huv, rfl⟩
    have hu : u = 1 - v := by linarith
    rw [hu]
    unfold det2D
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hSegSubEdges : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (x y : ℝ × ℝ),
      x ∈ tri2Verts T → y ∈ tri2Verts T → segment ℝ x y ⊆ triEdges2D T := by
    rintro ⟨a, b, c⟩ x y hx hy z hz
    rcases hx with hxa | hxb | hxc <;> rcases hy with hya | hyb | hyc <;> subst x <;> subst y
    · rw [segment_same ℝ, Set.mem_singleton_iff] at hz; rw [hz]
      exact Or.inl (Or.inl (left_mem_segment ℝ a b))
    · exact Or.inl (Or.inl hz)
    · rw [segment_symm ℝ] at hz; exact Or.inr hz
    · rw [segment_symm ℝ] at hz; exact Or.inl (Or.inl hz)
    · rw [segment_same ℝ, Set.mem_singleton_iff] at hz; rw [hz]
      exact Or.inl (Or.inr (left_mem_segment ℝ b c))
    · exact Or.inl (Or.inr hz)
    · exact Or.inr hz
    · rw [segment_symm ℝ] at hz; exact Or.inl (Or.inr hz)
    · rw [segment_same ℝ, Set.mem_singleton_iff] at hz; rw [hz]
      exact Or.inr (left_mem_segment ℝ c a)
  have hTriDist : ∀ Δ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1) →
      Δ.1 ≠ Δ.2.1 ∧ Δ.2.1 ≠ Δ.2.2 ∧ Δ.2.2 ≠ Δ.1 := by
    rintro ⟨a, b, c⟩ hD
    dsimp only at hD ⊢
    refine ⟨fun hab => ?_, fun hbc => ?_, fun hca => ?_⟩
    · rw [hab] at hD; unfold det2D at hD; simp at hD
    · rw [hbc] at hD; unfold det2D at hD; linarith
    · rw [hca] at hD; unfold det2D at hD; simp at hD
  have hCentroidInt : ∀ Δ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1) →
      (1 / 3 : ℝ) • Δ.1 + (1 / 3 : ℝ) • Δ.2.1 + (1 / 3 : ℝ) • Δ.2.2 ∈ triInt2D Δ := by
    rintro ⟨a, b, c⟩ hD
    dsimp only at hD ⊢
    let g : ℝ × ℝ := (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c
    have hg_hull : g ∈ triHull2D (a, b, c) := by
      have ha : a ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (Or.inl rfl)
      have hb : b ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
      have hc : c ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (Or.inr (Or.inr rfl))
      have hbc_mid : (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • c ∈ triHull2D (a, b, c) :=
        (convex_convexHull ℝ _) hb hc (by norm_num) (by norm_num) (by norm_num)
      have hg_eq : g = (1 / 3 : ℝ) • a + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • b + (1 / 2 : ℝ) • c) := by
        ext <;> dsimp [g] <;> ring
      rw [hg_eq]
      exact (convex_convexHull ℝ _) ha hbc_mid (by norm_num) (by norm_num) (by norm_num)
    refine ⟨hg_hull, ?_⟩
    rintro ((hseg_ab | hseg_bc) | hseg_ca)
    · have h0 := hSegDetZero a b g hseg_ab
      have h1 : det2D (b - a) (g - a) = (1 / 3 : ℝ) * det2D (b - a) (c - a) := by
        unfold det2D; dsimp [g]; ring
      linarith
    · have h0 := hSegDetZero b c g hseg_bc
      have h1 : det2D (c - b) (g - b) = (1 / 3 : ℝ) * det2D (b - a) (c - a) := by
        unfold det2D; dsimp [g]; ring
      linarith
    · have h0 := hSegDetZero c a g hseg_ca
      have h1 : det2D (a - c) (g - c) = (1 / 3 : ℝ) * det2D (b - a) (c - a) := by
        unfold det2D; dsimp [g]; ring
      linarith
  have hInterSubEdges : ∀ Δ Δ' : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1) →
      Disjoint (triInt2D Δ) (triInt2D Δ') →
      convexHull ℝ (tri2Verts Δ ∩ tri2Verts Δ') ⊆ triEdges2D Δ := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ hD hDisj
    let S : Set (ℝ × ℝ) := tri2Verts (a, b, c) ∩ tri2Verts (a', b', c')
    change convexHull ℝ S ⊆ triEdges2D (a, b, c)
    by_cases haS : a ∈ S
    · by_cases hbS : b ∈ S
      · by_cases hcS : c ∈ S
        · exfalso
          obtain ⟨hab, hbc, hca⟩ := hTriDist (a, b, c) hD
          have hPigeon32 : ∀ x y : ℝ × ℝ,
              ¬ (a ∈ ({x, y} : Set (ℝ × ℝ)) ∧
                 b ∈ ({x, y} : Set (ℝ × ℝ)) ∧
                 c ∈ ({x, y} : Set (ℝ × ℝ))) := by
            rintro x y ⟨ha_xy, hb_xy, hc_xy⟩
            rcases ha_xy with ha_xy | ha_xy <;>
              rcases hb_xy with hb_xy | hb_xy <;>
              rcases hc_xy with hc_xy | hc_xy
            · exact hab (ha_xy.trans hb_xy.symm)
            · exact hab (ha_xy.trans hb_xy.symm)
            · exact hca (hc_xy.trans ha_xy.symm)
            · exact hbc (hb_xy.trans hc_xy.symm)
            · exact hbc (hb_xy.trans hc_xy.symm)
            · exact hca (hc_xy.trans ha_xy.symm)
            · exact hab (ha_xy.trans hb_xy.symm)
            · exact hab (ha_xy.trans hb_xy.symm)
          have ha'_in : a' ∈ tri2Verts (a, b, c) := by
            by_contra hnot
            have ha_bc : a ∈ ({b', c'} : Set (ℝ × ℝ)) := by
              rcases haS.2 with rfl | hmem
              · exact False.elim (hnot (Or.inl rfl))
              · exact hmem
            have hb_bc : b ∈ ({b', c'} : Set (ℝ × ℝ)) := by
              rcases hbS.2 with rfl | hmem
              · exact False.elim (hnot (Or.inr (Or.inl rfl)))
              · exact hmem
            have hc_bc : c ∈ ({b', c'} : Set (ℝ × ℝ)) := by
              rcases hcS.2 with rfl | hmem
              · exact False.elim (hnot (Or.inr (Or.inr rfl)))
              · exact hmem
            exact hPigeon32 b' c' ⟨ha_bc, hb_bc, hc_bc⟩
          have hb'_in : b' ∈ tri2Verts (a, b, c) := by
            by_contra hnot
            have ha_ac : a ∈ ({a', c'} : Set (ℝ × ℝ)) := by
              rcases haS.2 with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact False.elim (hnot (Or.inl rfl))
              · exact Or.inr rfl
            have hb_ac : b ∈ ({a', c'} : Set (ℝ × ℝ)) := by
              rcases hbS.2 with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact False.elim (hnot (Or.inr (Or.inl rfl)))
              · exact Or.inr rfl
            have hc_ac : c ∈ ({a', c'} : Set (ℝ × ℝ)) := by
              rcases hcS.2 with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact False.elim (hnot (Or.inr (Or.inr rfl)))
              · exact Or.inr rfl
            exact hPigeon32 a' c' ⟨ha_ac, hb_ac, hc_ac⟩
          have hc'_in : c' ∈ tri2Verts (a, b, c) := by
            by_contra hnot
            have ha_ab : a ∈ ({a', b'} : Set (ℝ × ℝ)) := by
              rcases haS.2 with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact False.elim (hnot (Or.inl rfl))
            have hb_ab : b ∈ ({a', b'} : Set (ℝ × ℝ)) := by
              rcases hbS.2 with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact False.elim (hnot (Or.inr (Or.inl rfl)))
            have hc_ab : c ∈ ({a', b'} : Set (ℝ × ℝ)) := by
              rcases hcS.2 with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact False.elim (hnot (Or.inr (Or.inr rfl)))
            exact hPigeon32 a' b' ⟨ha_ab, hb_ab, hc_ab⟩
          have hg_int := hCentroidInt (a, b, c) hD
          have hSubVerts : ({a, b, c} : Set (ℝ × ℝ)) ⊆ {a', b', c'} := by
            rintro x (rfl | rfl | rfl)
            · exact haS.2
            · exact hbS.2
            · exact hcS.2
          have hg_hull' : (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c ∈
              triHull2D (a', b', c') :=
            convexHull_mono hSubVerts hg_int.1
          have hEdgesSub : triEdges2D (a', b', c') ⊆ triEdges2D (a, b, c) := by
            rintro x ((hx_ab | hx_bc) | hx_ca)
            · exact hSegSubEdges (a, b, c) a' b' ha'_in hb'_in hx_ab
            · exact hSegSubEdges (a, b, c) b' c' hb'_in hc'_in hx_bc
            · exact hSegSubEdges (a, b, c) c' a' hc'_in ha'_in hx_ca
          have hg_int' : (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c ∈
              triInt2D (a', b', c') :=
            ⟨hg_hull', fun he => hg_int.2 (hEdgesSub he)⟩
          exact Set.disjoint_left.mp hDisj hg_int hg_int'
        · have hSub : S ⊆ ({a, b} : Set (ℝ × ℝ)) := by
            intro x hx
            rcases hx.1 with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact False.elim (hcS hx)
          intro x hx
          have hx_seg : x ∈ segment ℝ a b := by
            rw [← convexHull_pair a b]
            exact convexHull_mono hSub hx
          exact Or.inl (Or.inl hx_seg)
      · have hSub : S ⊆ ({c, a} : Set (ℝ × ℝ)) := by
          intro x hx
          rcases hx.1 with rfl | rfl | rfl
          · exact Or.inr rfl
          · exact False.elim (hbS hx)
          · exact Or.inl rfl
        intro x hx
        have hx_seg : x ∈ segment ℝ c a := by
          rw [← convexHull_pair c a]
          exact convexHull_mono hSub hx
        exact Or.inr hx_seg
    · have hSub : S ⊆ ({b, c} : Set (ℝ × ℝ)) := by
        intro x hx
        rcases hx.1 with rfl | rfl | rfl
        · exact False.elim (haS hx)
        · exact Or.inl rfl
        · exact Or.inr rfl
      intro x hx
      have hx_seg : x ∈ segment ℝ b c := by
        rw [← convexHull_pair b c]
        exact convexHull_mono hSub hx
      exact Or.inl (Or.inr hx_seg)
  have hMidExtremal : ∀ Δ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1) →
      ∀ u_a ∈ tri2Verts Δ, ∀ u_b ∈ tri2Verts Δ, u_a ≠ u_b →
      ∀ S : Set (ℝ × ℝ), S ⊆ tri2Verts Δ →
      (1 / 2 : ℝ) • u_a + (1 / 2 : ℝ) • u_b ∈ convexHull ℝ S →
      u_a ∈ S ∧ u_b ∈ S := by
    rintro ⟨a, b, c⟩ hD u_a hua u_b hub huab_ne S hS_sub hm_mem
    have hOneSide : ∀ u ∈ tri2Verts (a, b, c), ∀ w ∈ tri2Verts (a, b, c), u ≠ w →
        (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • w ∈ convexHull ℝ S → u ∈ S := by
      intro u hu w hw huw hm_uw
      by_contra hu_not
      dsimp only at hD
      rcases hu with hua' | hub' | huc' <;> subst u
      · have hSub : S ⊆ ({b, c} : Set (ℝ × ℝ)) := by
          intro x hx
          rcases hS_sub hx with hxa | hxb | hxc
          · rw [hxa] at hx; exact False.elim (hu_not hx)
          · rw [hxb]; exact Or.inl rfl
          · rw [hxc]; exact Or.inr rfl
        have hm_seg : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • w ∈ segment ℝ b c := by
          rw [← convexHull_pair b c]
          exact convexHull_mono hSub hm_uw
        have h0 := hSegDetZero b c _ hm_seg
        rcases hw with hwa | hwb | hwc <;> subst w
        · exact huw rfl
        · have h1 : det2D (c - b) (((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) - b) =
              (1 / 2 : ℝ) * det2D (b - a) (c - a) := by
            unfold det2D; simp; ring
          linarith
        · have h1 : det2D (c - b) (((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • c) - b) =
              (1 / 2 : ℝ) * det2D (b - a) (c - a) := by
            unfold det2D; simp; ring
          linarith
      · have hSub : S ⊆ ({c, a} : Set (ℝ × ℝ)) := by
          intro x hx
          rcases hS_sub hx with hxa | hxb | hxc
          · rw [hxa]; exact Or.inr rfl
          · rw [hxb] at hx; exact False.elim (hu_not hx)
          · rw [hxc]; exact Or.inl rfl
        have hm_seg : (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • w ∈ segment ℝ c a := by
          rw [← convexHull_pair c a]
          exact convexHull_mono hSub hm_uw
        have h0 := hSegDetZero c a _ hm_seg
        rcases hw with hwa | hwb | hwc <;> subst w
        · have h1 : det2D (a - c) (((1 / 2 : ℝ) • b + (1 / 2 : ℝ) • a) - c) =
              (1 / 2 : ℝ) * det2D (b - a) (c - a) := by
            unfold det2D; simp; ring
          linarith
        · exact huw rfl
        · have h1 : det2D (a - c) (((1 / 2 : ℝ) • b + (1 / 2 : ℝ) • c) - c) =
              (1 / 2 : ℝ) * det2D (b - a) (c - a) := by
            unfold det2D; simp; ring
          linarith
      · have hSub : S ⊆ ({a, b} : Set (ℝ × ℝ)) := by
          intro x hx
          rcases hS_sub hx with hxa | hxb | hxc
          · rw [hxa]; exact Or.inl rfl
          · rw [hxb]; exact Or.inr rfl
          · rw [hxc] at hx; exact False.elim (hu_not hx)
        have hm_seg : (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • w ∈ segment ℝ a b := by
          rw [← convexHull_pair a b]
          exact convexHull_mono hSub hm_uw
        have h0 := hSegDetZero a b _ hm_seg
        rcases hw with hwa | hwb | hwc <;> subst w
        · have h1 : det2D (b - a) (((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • a) - a) =
              (1 / 2 : ℝ) * det2D (b - a) (c - a) := by
            unfold det2D; simp; ring
          linarith
        · have h1 : det2D (b - a) (((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • b) - a) =
              (1 / 2 : ℝ) * det2D (b - a) (c - a) := by
            unfold det2D; simp; ring
          linarith
        · exact huw rfl
    refine ⟨hOneSide u_a hua u_b hub huab_ne hm_mem, ?_⟩
    rw [add_comm] at hm_mem
    exact hOneSide u_b hub u_a hua huab_ne.symm hm_mem
  have hAffSeg : ∀ Δ ∈ T₀, ∀ p ∈ triHull2D Δ, ∀ q ∈ triHull2D Δ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      h ((1 - t) • p + t • q) = (1 - t) * h p + t * h q := by
    intro Δ hΔ p hp q hq t ht
    obtain ⟨A, hA⟩ := hT0_aff Δ hΔ
    have hcomb_mem : (1 - t) • p + t • q ∈ triHull2D Δ :=
      (convex_convexHull ℝ _) hp hq (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hΦ_comb : Φ₂₁ (mkCubePt ((1 - t) • p + t • q) 0) =
        (1 - t) • Φ₂₁ (mkCubePt p 0) + t • Φ₂₁ (mkCubePt q 0) := by
      rw [hA _ hcomb_mem, hA _ hp, hA _ hq, hMk_comb]
      calc A ((1 - t) • mkCubePt p 0 + t • mkCubePt q 0)
          = A (AffineMap.lineMap (mkCubePt p 0) (mkCubePt q 0) t) := by
            rw [AffineMap.lineMap_apply_module]
        _ = AffineMap.lineMap (A (mkCubePt p 0)) (A (mkCubePt q 0)) t :=
            AffineMap.apply_lineMap A _ _ t
        _ = (1 - t) • A (mkCubePt p 0) + t • A (mkCubePt q 0) :=
            AffineMap.lineMap_apply_module _ _ t
    dsimp only [h]
    rw [hΦ_comb]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hAffMid : ∀ Δ ∈ T₀, ∀ p ∈ triHull2D Δ, ∀ q ∈ triHull2D Δ,
      h ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) = (1 / 2 : ℝ) * h p + (1 / 2 : ℝ) * h q := by
    intro Δ hΔ p hp q hq
    have h12 := hAffSeg Δ hΔ p hp q hq (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩
    have hsub : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rwa [hsub] at h12
  have hAffCentroid : ∀ Δ ∈ T₀,
      h ((1 / 3 : ℝ) • Δ.1 + (1 / 3 : ℝ) • Δ.2.1 + (1 / 3 : ℝ) • Δ.2.2) =
        (1 / 3 : ℝ) * h Δ.1 + (1 / 3 : ℝ) * h Δ.2.1 + (1 / 3 : ℝ) * h Δ.2.2 := by
    intro Δ hΔ
    have ha : Δ.1 ∈ triHull2D Δ := subset_convexHull ℝ _ (Or.inl rfl)
    have hb : Δ.2.1 ∈ triHull2D Δ := subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
    have hc : Δ.2.2 ∈ triHull2D Δ := subset_convexHull ℝ _ (Or.inr (Or.inr rfl))
    have hbc : (1 / 2 : ℝ) • Δ.2.1 + (1 / 2 : ℝ) • Δ.2.2 ∈ triHull2D Δ :=
      (convex_convexHull ℝ _) hb hc (by norm_num) (by norm_num) (by norm_num)
    have hEq : (1 / 3 : ℝ) • Δ.1 + (1 / 3 : ℝ) • Δ.2.1 + (1 / 3 : ℝ) • Δ.2.2 =
        (1 - (2 / 3 : ℝ)) • Δ.1 + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • Δ.2.1 + (1 / 2 : ℝ) • Δ.2.2) := by
      ext <;> simp <;> ring
    rw [hEq, hAffSeg Δ hΔ Δ.1 ha _ hbc (2 / 3 : ℝ) ⟨by norm_num, by norm_num⟩,
      hAffMid Δ hΔ Δ.2.1 hb Δ.2.2 hc]
    ring
  have hClosedContUnion : ∀ L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      (∀ Δ ∈ L, ∃ A : R3 →ᵃ[ℝ] R3, ∀ q ∈ triHull2D Δ, Φ₂₁ (mkCubePt q 0) = A (mkCubePt q 0)) →
      IsClosed (⋃ Δ ∈ L, triHull2D Δ) ∧ ContinuousOn h (⋃ Δ ∈ L, triHull2D Δ) := by
    intro L hL_aff
    induction L with
    | nil =>
      simp only [List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty]
      exact ⟨isClosed_empty, continuousOn_empty h⟩
    | cons Δ rest ih =>
      obtain ⟨hClosed_rest, hCont_rest⟩ :=
        ih (fun Δ' hΔ' => hL_aff Δ' (List.mem_cons_of_mem Δ hΔ'))
      obtain ⟨A, hA⟩ := hL_aff Δ List.mem_cons_self
      have hClosed_Δ : IsClosed (triHull2D Δ) :=
        (Set.Finite.isCompact_convexHull ℝ ({Δ.1, Δ.2.1, Δ.2.2} : Set (ℝ × ℝ)).toFinite).isClosed
      have hCont_A : Continuous (fun q : ℝ × ℝ => σ_side * (A (mkCubePt q 0)) 2) :=
        continuous_const.mul
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp
            (A.continuous_of_finiteDimensional.comp hMk_cont))
      have hCont_Δ : ContinuousOn h (triHull2D Δ) :=
        hCont_A.continuousOn.congr (fun q hq => by dsimp only [h]; rw [hA q hq])
      have hUnionCons : (⋃ Δ' ∈ Δ :: rest, triHull2D Δ') =
          triHull2D Δ ∪ ⋃ Δ' ∈ rest, triHull2D Δ' := by
        ext x; simp
      rw [hUnionCons]
      exact ⟨hClosed_Δ.union hClosed_rest,
        hCont_Δ.union_of_isClosed hCont_rest hClosed_Δ hClosed_rest⟩
  have hCont_h : ContinuousOn h B_col2 := by
    dsimp only [B_col2]
    rw [← hT0_union]
    exact (hClosedContUnion T₀ hT0_aff).2

  
  let E_rim : Set (ℝ × ℝ) := polyEdgeSet2D C₂_rim
  let d3 : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun p q => ‖mkCubePt p 0 - mkCubePt q 0‖
  have hCont_d3 : Continuous (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => d3 pq.1 pq.2) :=
    ((hMk_cont.comp continuous_fst).sub (hMk_cont.comp continuous_snd)).norm
  have hd3_self : ∀ p : ℝ × ℝ, d3 p p = 0 := fun p => by simp [d3]
  have hd3_pos : ∀ p q : ℝ × ℝ, p ≠ q → 0 < d3 p q := by
    intro p q hne
    exact norm_pos_iff.mpr (sub_ne_zero.mpr fun hEq => hne (hMk_inj p q hEq))
  have hComp_Erim : IsCompact E_rim := by
    exact isCompact_iUnion fun i : Fin C₂_rim.length => hSegComp _ _
  have hLen_rim_pos : 0 < C₂_rim.length := by have := hSimp_rim.1; omega
  let e_star : ℝ × ℝ := C₂_rim[0]'hLen_rim_pos
  have he_star_mem : e_star ∈ E_rim :=
    Set.mem_iUnion.mpr ⟨⟨0, hLen_rim_pos⟩, left_mem_segment ℝ _ _⟩
  have hNe_Erim : E_rim.Nonempty := ⟨e_star, he_star_mem⟩
  have hLen_C2_pos : 0 < C₂.length := by have := hSimp_C2.1; omega
  have hNe_C2 : (jordanDisk2D C₂).Nonempty :=
    ⟨C₂[0]'hLen_C2_pos, Or.inl (Set.mem_iUnion.mpr ⟨⟨0, hLen_C2_pos⟩, left_mem_segment ℝ _ _⟩)⟩
  have hRimCross : ∀ q ∈ jordanDisk2D C₂_rim, ∀ r ∈ (jordanInt2D C₂_rim)ᶜ,
      ∃ e ∈ E_rim, d3 q e ≤ d3 q r := by
    intro q hq r hr
    by_cases hqE : q ∈ E_rim
    · exact ⟨q, hqE, by rw [hd3_self]; exact norm_nonneg _⟩
    · by_cases hrE : r ∈ E_rim
      · exact ⟨r, hrE, le_rfl⟩
      · have hqInt : q ∈ jordanInt2D C₂_rim := by
          rcases hq with hq' | hq'
          · exact False.elim (hqE hq')
          · exact hq'
        have hrW : wRay C₂_rim r = 0 := by
          by_contra hne
          exact hr ⟨hrE, hne⟩
        have hNotDisj : ¬ Disjoint (segment ℝ q r) E_rim := by
          intro hDisj
          have hwEq := w_ray_engine_and_triangle.2.2.1 C₂_rim hSimp_rim.1
            (segment ℝ q r) (convex_segment q r).isPreconnected hDisj
            q (left_mem_segment ℝ q r) r (right_mem_segment ℝ q r)
          exact hqInt.2 (hwEq.trans hrW)
        obtain ⟨e, he_seg, he_E⟩ := Set.not_disjoint_iff.mp hNotDisj
        rcases he_seg with ⟨a, b, ha, hb, hab, rfl⟩
        refine ⟨a • q + b • r, he_E, ?_⟩
        have hDiff : mkCubePt q 0 - mkCubePt (a • q + b • r) 0 =
            b • (mkCubePt q 0 - mkCubePt r 0) := by
          have ha' : a = 1 - b := by linarith
          rw [ha']
          ext i
          fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3] <;> ring
        have hb1 : b ≤ 1 := by linarith
        dsimp only [d3]
        rw [hDiff, norm_smul, Real.norm_of_nonneg hb]
        calc b * ‖mkCubePt q 0 - mkCubePt r 0‖
            ≤ 1 * ‖mkCubePt q 0 - mkCubePt r 0‖ :=
              mul_le_mul_of_nonneg_right hb1 (norm_nonneg _)
          _ = ‖mkCubePt q 0 - mkCubePt r 0‖ := one_mul _
  obtain ⟨⟨p₀, e₀⟩, ⟨hp₀, he₀⟩, hMin_d⟩ :=
    (hComp_C2.prod hComp_Erim).exists_isMinOn (hNe_C2.prod hNe_Erim) hCont_d3.continuousOn
  have hMin_d' : ∀ p ∈ jordanDisk2D C₂, ∀ e ∈ E_rim, d3 p₀ e₀ ≤ d3 p e := by
    intro p hp e he
    exact isMinOn_iff.mp hMin_d (p, e) ⟨hp, he⟩
  have hp₀_ne_e₀ : p₀ ≠ e₀ := by
    intro hEq
    rw [hEq] at hp₀
    exact (hC2_sub_rim hp₀).1 he₀
  have hd_min_pos : 0 < d3 p₀ e₀ := hd3_pos p₀ e₀ hp₀_ne_e₀
  let d_rim : ℝ := d3 p₀ e₀ / 2
  have hd_rim_pos : 0 < d_rim := by dsimp [d_rim]; linarith
  have hSep_rim : ∀ p ∈ jordanDisk2D C₂, ∀ r ∈ (jordanInt2D C₂_rim)ᶜ,
      d_rim ≤ ‖mkCubePt p 0 - mkCubePt r 0‖ := by
    intro p hp r hr
    obtain ⟨e, he, hde⟩ := hRimCross p (Or.inr (hC2_sub_rim hp)) r hr
    have hmin := hMin_d' p hp e he
    change d_rim ≤ d3 p r
    dsimp [d_rim]
    linarith
  let P_rim : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (B_col2 ×ˢ E_rim) ∩ {qe : (ℝ × ℝ) × (ℝ × ℝ) | d3 qe.1 qe.2 ≤ d_rim}
  let K'_rim : Set (ℝ × ℝ) := Prod.fst '' P_rim
  have hComp_K'rim : IsCompact K'_rim :=
    (((hComp_Bcol2.prod hComp_Erim).inter_right
      (isClosed_le hCont_d3 continuous_const)).image continuous_fst)
  have he_star_B : e_star ∈ B_col2 := by
    refine ⟨Or.inl he_star_mem, fun hInt2 => ?_⟩
    exact (hC2_sub_rim (Or.inr hInt2)).1 he_star_mem
  have hNe_K'rim : K'_rim.Nonempty :=
    ⟨e_star, (e_star, e_star), ⟨⟨he_star_B, he_star_mem⟩,
      show d3 e_star e_star ≤ d_rim by rw [hd3_self]; exact le_of_lt hd_rim_pos⟩, rfl⟩
  have hK'rim_sub_B : K'_rim ⊆ B_col2 := by
    rintro q ⟨⟨q', e⟩, ⟨⟨hq', _⟩, _⟩, rfl⟩
    exact hq'
  obtain ⟨q_min, hq_min, hMin_hrim⟩ :=
    hComp_K'rim.exists_isMinOn hNe_K'rim (hCont_h.mono hK'rim_sub_B)
  let h_rim : ℝ := h q_min
  have hh_rim_pos : 0 < h_rim := by
    rcases hq_min with ⟨⟨q', e⟩, ⟨⟨hq', he⟩, hd_le⟩, rfl⟩
    have hq'_notC2 : q' ∉ polyEdgeSet2D C₂ := by
      intro hqC2
      have hmin := hMin_d' q' (Or.inl hqC2) e he
      dsimp [d_rim] at hd_le
      linarith
    exact hSign_Φ21 q' ⟨hq', hq'_notC2⟩
  have hh_rim_spec : ∀ q ∈ B_col2,
      (∃ r ∈ (jordanInt2D C₂_rim)ᶜ, ‖mkCubePt q 0 - mkCubePt r 0‖ ≤ d_rim) →
      h_rim ≤ h q := by
    intro q hq ⟨r, hr, hdr⟩
    obtain ⟨e, he, hqe_le⟩ := hRimCross q hq.1 r hr
    have hq_K : q ∈ K'_rim := ⟨(q, e), ⟨⟨hq, he⟩, le_trans hqe_le hdr⟩, rfl⟩
    exact isMinOn_iff.mp hMin_hrim q hq_K

  
  have hExtRayDetPos : ∀ (j : Fin C₂_sub.length) (v : ℝ × ℝ),
      let u₀ := C₂_sub[j.val]'j.isLt
      let u₁ := C₂_sub[(j.val + 1) % C₂_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
      let m := (1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • u₁
      det2D (v - u₀) (u₁ - u₀) ≠ 0 →
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, (1 - t) • m + t • v ∉ jordanInt2D C₂_sub) →
      0 < det2D (v - u₀) (u₁ - u₀) := by
    intro j v u₀ u₁ m hDetNe hExt
    obtain ⟨hLen3, hNeAdj, hInterAdj, hDisjNonAdj⟩ := id hSimp_sub
    have hget : ∀ (n₁ n₂ : ℕ) (h₁ : n₁ < C₂_sub.length) (h₂ : n₂ < C₂_sub.length),
        n₁ = n₂ → C₂_sub[n₁]'h₁ = C₂_sub[n₂]'h₂ := by
      rintro n _ h₁ h₂ rfl; rfl
    have hu01 : u₀ ≠ u₁ := hNeAdj j
    have hm_ne_u0 : m ≠ u₀ := by
      intro heq
      have h1 : ((1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • u₁).1 = u₀.1 := congrArg Prod.fst heq
      have h2 : ((1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • u₁).2 = u₀.2 := congrArg Prod.snd heq
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
      exact hu01 (Prod.ext (by linarith) (by linarith))
    have hm_ne_u1 : m ≠ u₁ := by
      intro heq
      have h1 : ((1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • u₁).1 = u₁.1 := congrArg Prod.fst heq
      have h2 : ((1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • u₁).2 = u₁.2 := congrArg Prod.snd heq
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
      exact hu01 (Prod.ext (by linarith) (by linarith))
    let seg : Fin C₂_sub.length → Set (ℝ × ℝ) := fun k =>
      segment ℝ (C₂_sub[k.val]'k.isLt)
        (C₂_sub[(k.val + 1) % C₂_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
    have hm_seg_j : m ∈ seg j :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hm_not_other : ∀ k : Fin C₂_sub.length, k ≠ j → m ∉ seg k := by
      intro k hkne hmk
      have hj_ne_k : j.val ≠ k.val := fun hval => hkne (Fin.ext hval.symm)
      by_cases hjk : (j.val + 1) % C₂_sub.length = k.val
      · have hmod2 : (k.val + 1) % C₂_sub.length = (j.val + 2) % C₂_sub.length := by
          rw [← hjk, Nat.mod_add_mod]
        have hseg_eq : seg k = segment ℝ u₁
            (C₂_sub[(j.val + 2) % C₂_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
          dsimp only [seg, u₁]
          rw [hget _ _ _ _ hjk.symm, hget _ _ _ _ hmod2]
        rw [hseg_eq] at hmk
        have hm_eq : m ∈ ({u₁} : Set (ℝ × ℝ)) := hInterAdj j ⟨hm_seg_j, hmk⟩
        exact hm_ne_u1 hm_eq
      · by_cases hkj : (k.val + 1) % C₂_sub.length = j.val
        · have hmod2 : (j.val + 1) % C₂_sub.length = (k.val + 2) % C₂_sub.length := by
            rw [← hkj, Nat.mod_add_mod]
          have hseg_eq : seg j = segment ℝ
              (C₂_sub[(k.val + 1) % C₂_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
              (C₂_sub[(k.val + 2) % C₂_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
            dsimp only [seg]
            rw [hget _ _ _ _ hkj.symm, hget _ _ _ _ hmod2]
          have hmj' : m ∈ segment ℝ
              (C₂_sub[(k.val + 1) % C₂_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
              (C₂_sub[(k.val + 2) % C₂_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
            rwa [← hseg_eq]
          have hm_eq := hInterAdj k ⟨hmk, hmj'⟩
          rw [Set.mem_singleton_iff, hget _ _ _ j.isLt hkj] at hm_eq
          exact hm_ne_u0 hm_eq
        · exact Set.disjoint_left.mp (hDisjNonAdj j k hj_ne_k hjk hkj) hm_seg_j hmk
    let F_j : Set (ℝ × ℝ) := ⋃ k ∈ (Finset.univ.erase j : Finset (Fin C₂_sub.length)), seg k
    have hClosed_Fj : IsClosed F_j :=
      (Finset.univ.erase j).finite_toSet.isClosed_biUnion fun k _ => (hSegComp _ _).isClosed
    have hm_not_Fj : m ∉ F_j := by
      intro hmF
      rcases Set.mem_iUnion₂.mp hmF with ⟨k, hk_er, hmk⟩
      exact hm_not_other k (Finset.ne_of_mem_erase hk_er) hmk
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hClosed_Fj.isOpen_compl m hm_not_Fj
    have hStepInBall : ∀ (w : ℝ × ℝ) (s_hi : ℝ), 0 < s_hi →
        let s := min s_hi (r / (2 * (‖w‖ + 1)))
        0 < s ∧ m + s • w ∈ Metric.ball m r := by
      intro w s_hi hs_hi s
      have hden_pos : 0 < 2 * (‖w‖ + 1) := by linarith [norm_nonneg w]
      have hdiv_pos : 0 < r / (2 * (‖w‖ + 1)) := div_pos hr_pos hden_pos
      have hs_pos : 0 < s := lt_min hs_hi hdiv_pos
      refine ⟨hs_pos, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (le_of_lt hs_pos)]
      calc s * ‖w‖
          ≤ (r / (2 * (‖w‖ + 1))) * ‖w‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg w)
        _ < (r / (2 * (‖w‖ + 1))) * (2 * (‖w‖ + 1)) :=
            mul_lt_mul_of_pos_left (by linarith [norm_nonneg w]) hdiv_pos
        _ = r := div_mul_cancel₀ r (ne_of_gt hden_pos)
    let H_plus : Set (ℝ × ℝ) := Metric.ball m r ∩ {p : ℝ × ℝ | 0 < det2D (u₁ - u₀) (p - u₀)}
    have hConv_half : Convex ℝ {p : ℝ × ℝ | 0 < det2D (u₁ - u₀) (p - u₀)} := by
      intro x hx y hy a b ha hb hab
      change 0 < det2D (u₁ - u₀) ((a • x + b • y) - u₀)
      have hdx : 0 < det2D (u₁ - u₀) (x - u₀) := hx
      have hdy : 0 < det2D (u₁ - u₀) (y - u₀) := hy
      have hcomb : det2D (u₁ - u₀) ((a • x + b • y) - u₀) =
          a * det2D (u₁ - u₀) (x - u₀) + b * det2D (u₁ - u₀) (y - u₀) := by
        have hb' : b = 1 - a := by linarith
        rw [hb']
        unfold det2D
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hcomb]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hdx) (mul_nonneg hb (le_of_lt hdy))
    have hPreconn_H : IsPreconnected H_plus :=
      ((convex_ball m r).inter hConv_half).isPreconnected
    have hDisj_H : Disjoint H_plus (polyEdgeSet2D C₂_sub) := by
      rw [Set.disjoint_left]
      intro p hp hp_edge
      obtain ⟨k, hk_seg⟩ := Set.mem_iUnion.mp hp_edge
      by_cases hkj : k = j
      · subst hkj
        have h0 := hSegDetZero u₀ u₁ p hk_seg
        have hp_det : 0 < det2D (u₁ - u₀) (p - u₀) := hp.2
        linarith
      · have hp_Fj : p ∈ F_j :=
          Set.mem_iUnion₂.mpr ⟨k, Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩, hk_seg⟩
        exact hr_sub hp.1 hp_Fj
    let nL : ℝ × ℝ := (-(u₁.2 - u₀.2), u₁.1 - u₀.1)
    obtain ⟨δ₀, hδ₀_pos, hJump⟩ := w_ray_engine_and_triangle.2.2.2.1 C₂_sub hSimp_sub j
    let δ_star : ℝ := min (δ₀ / 2) (r / (2 * (‖nL‖ + 1)))
    obtain ⟨hδ_pos, hp_ball⟩ := hStepInBall nL (δ₀ / 2) (by linarith)
    have hδ_lt : δ_star < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let p_plus : ℝ × ℝ := m + δ_star • nL
    have hp_sq_pos : 0 < (u₁.1 - u₀.1) ^ 2 + (u₁.2 - u₀.2) ^ 2 := by
      by_contra hle
      have h01 : u₁.1 - u₀.1 = 0 := by nlinarith [sq_nonneg (u₁.1 - u₀.1), sq_nonneg (u₁.2 - u₀.2)]
      have h02 : u₁.2 - u₀.2 = 0 := by nlinarith [sq_nonneg (u₁.1 - u₀.1), sq_nonneg (u₁.2 - u₀.2)]
      exact hu01 (Prod.ext (by linarith) (by linarith))
    have hp_det : 0 < det2D (u₁ - u₀) (p_plus - u₀) := by
      have hEq : det2D (u₁ - u₀) (p_plus - u₀) =
          δ_star * ((u₁.1 - u₀.1) ^ 2 + (u₁.2 - u₀.2) ^ 2) := by
        unfold det2D
        dsimp [p_plus, m, nL]
        ring
      rw [hEq]
      exact mul_pos hδ_pos hp_sq_pos
    have hp_H : p_plus ∈ H_plus := ⟨hp_ball, hp_det⟩
    obtain ⟨hp_notE, hm_notE, hw_diff⟩ := hJump δ_star hδ_pos hδ_lt
    have hw_p1 : wRay C₂_sub p_plus = 1 := by
      have h1 : wRay C₂_sub p_plus = 0 ∨ wRay C₂_sub p_plus = 1 := hwRay_sub p_plus hp_notE
      have h2 : wRay C₂_sub (m - δ_star • nL) = 0 ∨ wRay C₂_sub (m - δ_star • nL) = 1 :=
        hwRay_sub (m - δ_star • nL) hm_notE
      have hw_diff' : wRay C₂_sub p_plus - wRay C₂_sub (m - δ_star • nL) = 1 := hw_diff
      omega
    by_contra hNotPos
    have hDetSwap : 0 < det2D (u₁ - u₀) (v - u₀) := by
      have hle : det2D (v - u₀) (u₁ - u₀) ≤ 0 := not_lt.mp hNotPos
      have hlt : det2D (v - u₀) (u₁ - u₀) < 0 := lt_of_le_of_ne hle hDetNe
      have hanti : det2D (v - u₀) (u₁ - u₀) = -det2D (u₁ - u₀) (v - u₀) := by
        unfold det2D; ring
      linarith
    let t_star : ℝ := min (1 / 2 : ℝ) (r / (2 * (‖v - m‖ + 1)))
    obtain ⟨ht_pos, hq_ball_shift⟩ := hStepInBall (v - m) (1 / 2 : ℝ) (by norm_num)
    have ht_lt1 : t_star < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let q_star : ℝ × ℝ := (1 - t_star) • m + t_star • v
    have hq_eq : q_star = m + t_star • (v - m) := by
      ext <;> dsimp [q_star] <;> ring
    have hq_ball : q_star ∈ Metric.ball m r := by
      rwa [hq_eq]
    have hq_det : 0 < det2D (u₁ - u₀) (q_star - u₀) := by
      have hEq : det2D (u₁ - u₀) (q_star - u₀) = t_star * det2D (u₁ - u₀) (v - u₀) := by
        unfold det2D
        dsimp [q_star, m]
        ring
      rw [hEq]
      exact mul_pos ht_pos hDetSwap
    have hq_H : q_star ∈ H_plus := ⟨hq_ball, hq_det⟩
    have hw_q : wRay C₂_sub q_star = wRay C₂_sub p_plus :=
      w_ray_engine_and_triangle.2.2.1 C₂_sub hLen3 H_plus hPreconn_H hDisj_H
        q_star hq_H p_plus hp_H
    have hq_notE : q_star ∉ polyEdgeSet2D C₂_sub :=
      Set.disjoint_left.mp hDisj_H hq_H
    have hq_int : q_star ∈ jordanInt2D C₂_sub :=
      ⟨hq_notE, by rw [hw_q, hw_p1]; decide⟩
    exact hExt t_star ⟨ht_pos, ht_lt1⟩ hq_int

  
  have hTriHullSubB : ∀ Δ ∈ T₀, triHull2D Δ ⊆ B_col2 := by
    intro Δ hΔ q hq
    dsimp only [B_col2]
    rw [← hT0_union]
    exact Set.mem_biUnion hΔ hq
  have hVertInB : ∀ Δ ∈ T₀, ∀ p ∈ tri2Verts Δ, p ∈ B_col2 := by
    intro Δ hΔ p hp
    exact hTriHullSubB Δ hΔ (subset_convexHull ℝ _ hp)
  have hh_zero : ∀ q ∈ polyEdgeSet2D C₂, h q = 0 := by
    intro q hq
    dsimp only [h]
    rw [hZero_C2 q hq, mul_zero]
  haveI : Std.Symm (fun Δ₁ Δ₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) =>
      Disjoint (triInt2D Δ₁) (triInt2D Δ₂)) := ⟨fun _ _ hd => hd.symm⟩
  have hConj1 : ∀ Δ ∈ T₀, Disjoint (triInt2D Δ) (polyEdgeSet2D C₂) := by
    intro Δ hΔ
    rw [Set.disjoint_left]
    intro x hx_int hx_C2
    rw [← hEdge_sub] at hx_C2
    obtain ⟨j, hx_seg⟩ := Set.mem_iUnion.mp hx_C2
    let u₀ := C₂_sub[j.val]'j.isLt
    let u₁ := C₂_sub[(j.val + 1) % C₂_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
    obtain ⟨Δ_j, ⟨hΔj_mem, huv_sub⟩, _⟩ := hT0_baseEdge j
    have hu₀_v : u₀ ∈ tri2Verts Δ_j := huv_sub (Or.inl rfl)
    have hu₁_v : u₁ ∈ tri2Verts Δ_j := huv_sub (Or.inr rfl)
    have hx_edges_j : x ∈ triEdges2D Δ_j :=
      hSegSubEdges Δ_j u₀ u₁ hu₀_v hu₁_v hx_seg
    have hx_hull_j : x ∈ triHull2D Δ_j :=
      segment_subset_convexHull hu₀_v hu₁_v hx_seg
    by_cases hEq : Δ = Δ_j
    · subst hEq
      exact hx_int.2 hx_edges_j
    · have hDisj_j : Disjoint (triInt2D Δ) (triInt2D Δ_j) :=
        List.Pairwise.forall hT0_disj hΔ hΔj_mem hEq
      have hx_inter : x ∈ convexHull ℝ (tri2Verts Δ ∩ tri2Verts Δ_j) := by
        rw [← hT0_inter Δ hΔ Δ_j hΔj_mem]
        exact ⟨hx_int.1, hx_hull_j⟩
      exact hx_int.2 (hInterSubEdges Δ Δ_j (hT0_det Δ hΔ) hDisj_j hx_inter)
  have hConj2 : ∀ Δ ∈ T₀, ∃ v ∈ tri2Verts Δ, v ∉ polyEdgeSet2D C₂ := by
    intro Δ hΔ
    by_contra hAll
    push_neg at hAll
    have hg_int := hCentroidInt Δ (hT0_det Δ hΔ)
    have hg_B : (1 / 3 : ℝ) • Δ.1 + (1 / 3 : ℝ) • Δ.2.1 + (1 / 3 : ℝ) • Δ.2.2 ∈ B_col2 :=
      hTriHullSubB Δ hΔ hg_int.1
    have hg_notC2 :
        (1 / 3 : ℝ) • Δ.1 + (1 / 3 : ℝ) • Δ.2.1 + (1 / 3 : ℝ) • Δ.2.2 ∉ polyEdgeSet2D C₂ :=
      Set.disjoint_left.mp (hConj1 Δ hΔ) hg_int
    have hg_pos : 0 < h ((1 / 3 : ℝ) • Δ.1 + (1 / 3 : ℝ) • Δ.2.1 + (1 / 3 : ℝ) • Δ.2.2) :=
      hSign_Φ21 _ ⟨hg_B, hg_notC2⟩
    have hg_eq := hAffCentroid Δ hΔ
    have h1 : h Δ.1 = 0 := hh_zero Δ.1 (hAll Δ.1 (Or.inl rfl))
    have h2 : h Δ.2.1 = 0 := hh_zero Δ.2.1 (hAll Δ.2.1 (Or.inr (Or.inl rfl)))
    have h3 : h Δ.2.2 = 0 := hh_zero Δ.2.2 (hAll Δ.2.2 (Or.inr (Or.inr rfl)))
    rw [h1, h2, h3] at hg_eq
    linarith
  have hListMinPos : ∀ L : List (ℝ × ℝ), (∀ p ∈ L, 0 < h p) →
      ∃ h_touch : ℝ, 0 < h_touch ∧ ∀ p ∈ L, h_touch ≤ h p := by
    intro L hL
    induction L with
    | nil => exact ⟨1, one_pos, fun _ hp => False.elim (List.not_mem_nil hp)⟩
    | cons x xs ih =>
      obtain ⟨m_xs, hm_pos, hm_le⟩ := ih (fun p hp => hL p (List.mem_cons_of_mem x hp))
      refine ⟨min (h x) m_xs, lt_min (hL x List.mem_cons_self) hm_pos, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hpxs
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (hm_le p hpxs)
  let L_off : List (ℝ × ℝ) :=
    (T₀.flatMap (fun Δ => [Δ.1, Δ.2.1, Δ.2.2])).filter
      (fun p => @decide (p ∉ polyEdgeSet2D C₂) (Classical.propDecidable _))
  have hLoff_pos : ∀ p ∈ L_off, 0 < h p := by
    intro p hp
    rcases List.mem_filter.mp hp with ⟨hp_flat, hp_dec⟩
    have hp_notC2 : p ∉ polyEdgeSet2D C₂ := @of_decide_eq_true _ (Classical.propDecidable _) hp_dec
    rcases List.mem_flatMap.mp hp_flat with ⟨Δ, hΔ, hp_list⟩
    have hp_vert : p ∈ tri2Verts Δ := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_list
      exact hp_list
    exact hSign_Φ21 p ⟨hVertInB Δ hΔ p hp_vert, hp_notC2⟩
  obtain ⟨h_touch, hh_touch_pos, hh_touch_list⟩ := hListMinPos L_off hLoff_pos
  have hh_touch_spec : ∀ Δ ∈ T₀, ∀ p ∈ tri2Verts Δ, p ∉ polyEdgeSet2D C₂ →
      h_touch ≤ h p := by
    intro Δ hΔ p hp hp_notC2
    apply hh_touch_list p
    rw [List.mem_filter]
    refine ⟨List.mem_flatMap.mpr ⟨Δ, hΔ, ?_⟩,
      @decide_eq_true_iff _ (Classical.propDecidable _) |>.mpr hp_notC2⟩
    rcases hp with rfl | rfl | rfl <;> simp
  have hPairEq : ∀ p₁ p₂ q₁ q₂ : ℝ × ℝ, p₁ ≠ p₂ →
      p₁ ∈ ({q₁, q₂} : Set (ℝ × ℝ)) → p₂ ∈ ({q₁, q₂} : Set (ℝ × ℝ)) →
      ({p₁, p₂} : Set (ℝ × ℝ)) = {q₁, q₂} := by
    intro p₁ p₂ q₁ q₂ hpne hp1 hp2
    rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl
    · exact False.elim (hpne rfl)
    · rfl
    · ext x; simp [or_comm]
    · exact False.elim (hpne rfl)
  have hTypeI : ∀ Δ ∈ T₀, ∀ u v₁ v₂ : ℝ × ℝ,
      tri2Verts Δ = {u, v₁, v₂} →
      u ∈ polyEdgeSet2D C₂ →
      v₁ ∉ polyEdgeSet2D C₂ →
      v₂ ∉ polyEdgeSet2D C₂ →
      v₁ ≠ v₂ →
      0 < det2D (v₁ - u) (v₂ - u) →
      ∃ (j : Fin C₂_sub.length) (w₁ w₂ : ℝ × ℝ),
        w₁ ∈ B_col2 \ polyEdgeSet2D C₂ ∧
        w₂ ∈ B_col2 \ polyEdgeSet2D C₂ ∧
        w₁ ≠ w₂ ∧
        tri2Verts Δ = {C₂_sub[j.val]'j.isLt, w₁, w₂} ∧
        0 < det2D (w₁ - C₂_sub[j.val]'j.isLt) (w₂ - C₂_sub[j.val]'j.isLt) := by
    intro Δ hΔ u v₁ v₂ hVerts hu_C2 hv1_not hv2_not hv12_ne hDet_u
    have hu_v : u ∈ tri2Verts Δ := by rw [hVerts]; exact Or.inl rfl
    have hv1_v : v₁ ∈ tri2Verts Δ := by rw [hVerts]; exact Or.inr (Or.inl rfl)
    have hv2_v : v₂ ∈ tri2Verts Δ := by rw [hVerts]; exact Or.inr (Or.inr rfl)
    have hu_sub : u ∈ C₂_sub := (hT0_vertC2 Δ hΔ u hu_v).mp hu_C2
    obtain ⟨idx, hidx, hget_u⟩ := List.mem_iff_getElem.mp hu_sub
    refine ⟨⟨idx, hidx⟩, v₁, v₂,
      ⟨hVertInB Δ hΔ v₁ hv1_v, hv1_not⟩,
      ⟨hVertInB Δ hΔ v₂ hv2_v, hv2_not⟩,
      hv12_ne, ?_, ?_⟩
    · dsimp only; rwa [hget_u]
    · dsimp only; rwa [hget_u]
  have hTypeII : ∀ Δ ∈ T₀, ∀ u_a u_b v : ℝ × ℝ,
      tri2Verts Δ = {u_a, u_b, v} →
      u_a ∈ polyEdgeSet2D C₂ →
      u_b ∈ polyEdgeSet2D C₂ →
      v ∉ polyEdgeSet2D C₂ →
      u_a ≠ u_b →
      ∃ (j : Fin C₂_sub.length) (w : ℝ × ℝ),
        let u₀ := C₂_sub[j.val]'j.isLt
        let u₁ := C₂_sub[(j.val + 1) % C₂_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
        w ∈ B_col2 \ polyEdgeSet2D C₂ ∧
        tri2Verts Δ = {u₀, u₁, w} ∧
        0 < det2D (w - u₀) (u₁ - u₀) := by
    intro Δ hΔ u_a u_b v hVerts hua_C2 hub_C2 hv_not huab_ne
    have hua_v : u_a ∈ tri2Verts Δ := by rw [hVerts]; exact Or.inl rfl
    have hub_v : u_b ∈ tri2Verts Δ := by rw [hVerts]; exact Or.inr (Or.inl rfl)
    have hv_v : v ∈ tri2Verts Δ := by rw [hVerts]; exact Or.inr (Or.inr rfl)
    have hua_hull : u_a ∈ triHull2D Δ := subset_convexHull ℝ _ hua_v
    have hub_hull : u_b ∈ triHull2D Δ := subset_convexHull ℝ _ hub_v
    let m_ab : ℝ × ℝ := (1 / 2 : ℝ) • u_a + (1 / 2 : ℝ) • u_b
    have hm_hull : m_ab ∈ triHull2D Δ :=
      (convex_convexHull ℝ _) hua_hull hub_hull (by norm_num) (by norm_num) (by norm_num)
    have hm_B : m_ab ∈ B_col2 := hTriHullSubB Δ hΔ hm_hull
    have hm_h0 : h m_ab = 0 := by
      dsimp only [m_ab]
      rw [hAffMid Δ hΔ u_a hua_hull u_b hub_hull, hh_zero u_a hua_C2, hh_zero u_b hub_C2]
      ring
    have hm_C2 : m_ab ∈ polyEdgeSet2D C₂ := by
      by_contra hm_not
      have hm_pos := hSign_Φ21 m_ab ⟨hm_B, hm_not⟩
      linarith
    have hm_sub : m_ab ∈ polyEdgeSet2D C₂_sub := hEdge_sub.symm ▸ hm_C2
    obtain ⟨j, hm_seg⟩ := Set.mem_iUnion.mp hm_sub
    let u₀ := C₂_sub[j.val]'j.isLt
    let u₁ := C₂_sub[(j.val + 1) % C₂_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
    have hu01_ne : u₀ ≠ u₁ := hSimp_sub.2.1 j
    have hu₀_C2 : u₀ ∈ polyEdgeSet2D C₂ :=
      hEdge_sub ▸ Set.mem_iUnion.mpr ⟨j, left_mem_segment ℝ u₀ u₁⟩
    have hu₁_C2 : u₁ ∈ polyEdgeSet2D C₂ :=
      hEdge_sub ▸ Set.mem_iUnion.mpr ⟨j, right_mem_segment ℝ u₀ u₁⟩
    obtain ⟨Δ_j, ⟨hΔj_mem, huv_sub⟩, _⟩ := hT0_baseEdge j
    have hu₀_vj : u₀ ∈ tri2Verts Δ_j := huv_sub (Or.inl rfl)
    have hu₁_vj : u₁ ∈ tri2Verts Δ_j := huv_sub (Or.inr rfl)
    have hm_hull_j : m_ab ∈ triHull2D Δ_j :=
      segment_subset_convexHull hu₀_vj hu₁_vj hm_seg
    have hm_inter : m_ab ∈ convexHull ℝ (tri2Verts Δ ∩ tri2Verts Δ_j) := by
      rw [← hT0_inter Δ hΔ Δ_j hΔj_mem]
      exact ⟨hm_hull, hm_hull_j⟩
    obtain ⟨hua_inter, hub_inter⟩ :=
      hMidExtremal Δ (hT0_det Δ hΔ) u_a hua_v u_b hub_v huab_ne
        (tri2Verts Δ ∩ tri2Verts Δ_j) Set.inter_subset_left hm_inter
    obtain ⟨w_j, hwj_v, hwj_notC2⟩ := hConj2 Δ_j hΔj_mem
    have hTwoPair : ∃ y₁ y₂ : ℝ × ℝ,
        ∀ z ∈ tri2Verts Δ_j, z ∈ polyEdgeSet2D C₂ → z ∈ ({y₁, y₂} : Set (ℝ × ℝ)) := by
      rcases hwj_v with rfl | rfl | rfl
      · refine ⟨Δ_j.2.1, Δ_j.2.2, ?_⟩
        rintro z (rfl | hz) hzC2
        · exact False.elim (hwj_notC2 hzC2)
        · exact hz
      · refine ⟨Δ_j.1, Δ_j.2.2, ?_⟩
        rintro z (rfl | rfl | rfl) hzC2
        · exact Or.inl rfl
        · exact False.elim (hwj_notC2 hzC2)
        · exact Or.inr rfl
      · refine ⟨Δ_j.1, Δ_j.2.1, ?_⟩
        rintro z (rfl | rfl | rfl) hzC2
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (hwj_notC2 hzC2)
    obtain ⟨y₁, y₂, hSub_y⟩ := hTwoPair
    have hEq_01 : ({u₀, u₁} : Set (ℝ × ℝ)) = {y₁, y₂} :=
      hPairEq u₀ u₁ y₁ y₂ hu01_ne (hSub_y u₀ hu₀_vj hu₀_C2) (hSub_y u₁ hu₁_vj hu₁_C2)
    have hEq_ab : ({u_a, u_b} : Set (ℝ × ℝ)) = {y₁, y₂} :=
      hPairEq u_a u_b y₁ y₂ huab_ne (hSub_y u_a hua_inter.2 hua_C2) (hSub_y u_b hub_inter.2 hub_C2)
    have hPair_ab_01 : ({u_a, u_b} : Set (ℝ × ℝ)) = {u₀, u₁} :=
      hEq_ab.trans hEq_01.symm
    have hVerts_u01 : tri2Verts Δ = {u₀, u₁, v} := by
      have hiff : ∀ z : ℝ × ℝ, (z = u_a ∨ z = u_b) ↔ (z = u₀ ∨ z = u₁) := by
        intro z
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using Set.ext_iff.mp hPair_ab_01 z
      ext z
      rw [hVerts]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [← or_assoc, hiff z, or_assoc]
    have hDet_vu0_ne : det2D (v - u₀) (u₁ - u₀) ≠ 0 := by
      intro hDet0
      let f : ℝ × ℝ → ℝ := fun p => det2D (u₁ - u₀) (p - u₀)
      have hf_zero : ∀ p ∈ ({u₀, u₁, v} : Set (ℝ × ℝ)), f p = 0 := by
        rintro p (rfl | rfl | rfl)
        · dsimp only [f]; unfold det2D; simp only [Prod.fst_sub, Prod.snd_sub]; ring
        · dsimp only [f]; unfold det2D; simp only [Prod.fst_sub, Prod.snd_sub]; ring
        · dsimp only [f]; unfold det2D at *; simp only [Prod.fst_sub, Prod.snd_sub] at *; linarith
      have hfa : f Δ.1 = 0 := hf_zero Δ.1 (hVerts_u01 ▸ Or.inl rfl)
      have hfb : f Δ.2.1 = 0 := hf_zero Δ.2.1 (hVerts_u01 ▸ Or.inr (Or.inl rfl))
      have hfc : f Δ.2.2 = 0 := hf_zero Δ.2.2 (hVerts_u01 ▸ Or.inr (Or.inr rfl))
      have hD_Δ := hT0_det Δ hΔ
      have hId1 : (u₁.1 - u₀.1) * det2D (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1) =
          (Δ.2.1.1 - Δ.1.1) * (f Δ.2.2 - f Δ.1) - (Δ.2.2.1 - Δ.1.1) * (f Δ.2.1 - f Δ.1) := by
        dsimp only [f]; unfold det2D; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      have hId2 : (u₁.2 - u₀.2) * det2D (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1) =
          (Δ.2.1.2 - Δ.1.2) * (f Δ.2.2 - f Δ.1) - (Δ.2.2.2 - Δ.1.2) * (f Δ.2.1 - f Δ.1) := by
        dsimp only [f]; unfold det2D; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      rw [hfa, hfb, hfc] at hId1 hId2
      have h1 : u₁.1 - u₀.1 = 0 := by nlinarith
      have h2 : u₁.2 - u₀.2 = 0 := by nlinarith
      exact hu01_ne (Prod.ext (by linarith) (by linarith))
    have hRayExt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (1 - t) • ((1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • u₁) + t • v ∉ jordanInt2D C₂_sub := by
      intro t ht
      rw [hIntEq]
      have hu₀_hull : u₀ ∈ triHull2D Δ :=
        subset_convexHull ℝ (tri2Verts Δ) (by rw [hVerts_u01]; exact Or.inl rfl)
      have hu₁_hull : u₁ ∈ triHull2D Δ :=
        subset_convexHull ℝ (tri2Verts Δ) (by rw [hVerts_u01]; exact Or.inr (Or.inl rfl))
      have hv_hull : v ∈ triHull2D Δ :=
        subset_convexHull ℝ (tri2Verts Δ) (by rw [hVerts_u01]; exact Or.inr (Or.inr rfl))
      have hmj_hull : (1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • u₁ ∈ triHull2D Δ :=
        (convex_convexHull ℝ _) hu₀_hull hu₁_hull (by norm_num) (by norm_num) (by norm_num)
      have hray_hull : (1 - t) • ((1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • u₁) + t • v ∈ triHull2D Δ :=
        (convex_convexHull ℝ _) hmj_hull hv_hull
          (by linarith [ht.2]) (le_of_lt ht.1) (sub_add_cancel 1 t)
      exact (hTriHullSubB Δ hΔ hray_hull).2
    have hDet_vu0_pos : 0 < det2D (v - u₀) (u₁ - u₀) :=
      hExtRayDetPos j v hDet_vu0_ne hRayExt
    exact ⟨j, v, ⟨hVertInB Δ hΔ v hv_v, hv_not⟩, hVerts_u01, hDet_vu0_pos⟩
  have hConj3 : ∀ Δ ∈ T₀, (∃ p ∈ tri2Verts Δ, p ∈ polyEdgeSet2D C₂) →
      (∃ (j : Fin C₂_sub.length) (v₁ v₂ : ℝ × ℝ),
        v₁ ∈ B_col2 \ polyEdgeSet2D C₂ ∧
        v₂ ∈ B_col2 \ polyEdgeSet2D C₂ ∧
        v₁ ≠ v₂ ∧
        tri2Verts Δ = {C₂_sub[j.val]'j.isLt, v₁, v₂} ∧
        0 < det2D (v₁ - C₂_sub[j.val]'j.isLt) (v₂ - C₂_sub[j.val]'j.isLt)) ∨
      (∃ (j : Fin C₂_sub.length) (v : ℝ × ℝ),
        let u₀ := C₂_sub[j.val]'j.isLt
        let u₁ := C₂_sub[(j.val + 1) % C₂_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
        v ∈ B_col2 \ polyEdgeSet2D C₂ ∧
        tri2Verts Δ = {u₀, u₁, v} ∧
        0 < det2D (v - u₀) (u₁ - u₀)) := by
    intro Δ hΔ hTouch
    obtain ⟨hab, hbc, hca⟩ := hTriDist Δ (hT0_det Δ hΔ)
    have hD := hT0_det Δ hΔ
    by_cases ha : Δ.1 ∈ polyEdgeSet2D C₂ <;>
      by_cases hb : Δ.2.1 ∈ polyEdgeSet2D C₂ <;>
      by_cases hc : Δ.2.2 ∈ polyEdgeSet2D C₂
    · exfalso
      obtain ⟨w, hw, hw_not⟩ := hConj2 Δ hΔ
      rcases hw with rfl | rfl | rfl
      · exact hw_not ha
      · exact hw_not hb
      · exact hw_not hc
    · exact Or.inr (hTypeII Δ hΔ Δ.1 Δ.2.1 Δ.2.2 rfl ha hb hc hab)
    · refine Or.inr (hTypeII Δ hΔ Δ.1 Δ.2.2 Δ.2.1 ?_ ha hc hb hca.symm)
      ext x; simp [tri2Verts, or_comm, or_left_comm, or_assoc]
    · exact Or.inl (hTypeI Δ hΔ Δ.1 Δ.2.1 Δ.2.2 rfl ha hb hc hbc hD)
    · refine Or.inr (hTypeII Δ hΔ Δ.2.1 Δ.2.2 Δ.1 ?_ hb hc ha hbc)
      ext x; simp [tri2Verts, or_comm, or_left_comm, or_assoc]
    · refine Or.inl (hTypeI Δ hΔ Δ.2.1 Δ.2.2 Δ.1 ?_ hb hc ha hca ?_)
      · ext x; simp [tri2Verts, or_comm, or_left_comm, or_assoc]
      · have hEq : det2D (Δ.2.2 - Δ.2.1) (Δ.1 - Δ.2.1) = det2D (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1) := by
          unfold det2D; simp; ring
        linarith
    · refine Or.inl (hTypeI Δ hΔ Δ.2.2 Δ.1 Δ.2.1 ?_ hc ha hb hab ?_)
      · ext x; simp [tri2Verts, or_comm, or_left_comm, or_assoc]
      · have hEq : det2D (Δ.1 - Δ.2.2) (Δ.2.1 - Δ.2.2) = det2D (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1) := by
          unfold det2D; simp; ring
        linarith
    · exfalso
      obtain ⟨p, hp, hp_C2⟩ := hTouch
      rcases hp with rfl | rfl | rfl
      · exact ha hp_C2
      · exact hb hp_C2
      · exact hc hp_C2
  exact ⟨d_rim, h_touch, h_rim, hd_rim_pos, hh_touch_pos, hh_rim_pos,
    hSep_rim, hh_rim_spec, hh_touch_spec, hConj1, hConj2, hConj3⟩


theorem collar_vertex_fans_and_touching_ring_cycle : ∀ (C₂ C₂_rim : List (ℝ × ℝ)) (Φ₂₁ : R3 → R3)
      (C₂_sub : List (ℝ × ℝ)) (T₀ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      IsOpen (jordanInt2D C₂_rim) →
      jordanDisk2D C₂ ⊆ jordanInt2D C₂_rim →
      jordanInt2D C₂_sub = jordanInt2D C₂ →
      CollarBaseTriSpec C₂ C₂_rim Φ₂₁ C₂_sub T₀ →
      ctr_TouchingTriDichotomy C₂ C₂_rim C₂_sub T₀ →
      ∃ (M₀ : ℕ)
        (idx_base : Fin M₀ → Fin C₂_sub.length)
        (first_ring last_ring : Fin C₂_sub.length → Fin M₀)
        (u_base v_out : Fin M₀ → ℝ × ℝ)
        (Δ_ring : Fin M₀ → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        ctr_OrientedRingData C₂ C₂_rim C₂_sub T₀
          M₀ idx_base first_ring last_ring u_base v_out Δ_ring :=
by
  classical
  intro C₂ C₂_rim Φ₂₁ C₂_sub T₀ _hOpen_rim _hC2_sub_rim _hIntEq hBaseTri hDichot
  let B_col2 : Set (ℝ × ℝ) := jordanDisk2D C₂_rim \ jordanInt2D C₂
  obtain ⟨hSimp_sub, hEdge_sub, _, _, hT0_nodup, _, hT0_pw, _, hT0_inter,
    _, hT0_baseEdge, hT0_radTwin, _⟩ := hBaseTri
  obtain ⟨_, _, hDich_cases⟩ := hDichot
  obtain ⟨hL3, hAdjNe, _, hNonAdjDisj⟩ := hSimp_sub
  have hL_pos : 0 < C₂_sub.length := by omega

  
  have hBaryHull : ∀ (Δ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p₀ p₁ p₂ : ℝ × ℝ),
      tri2Verts Δ = {p₀, p₁, p₂} →
      ∀ c₀ c₁ c₂ : ℝ, 0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → c₀ + c₁ + c₂ = 1 →
        c₀ • p₀ + c₁ • p₁ + c₂ • p₂ ∈ triHull2D Δ := by
    intro Δ p₀ p₁ p₂ hVerts c₀ c₁ c₂ hc₀ hc₁ hc₂ hsum
    change c₀ • p₀ + c₁ • p₁ + c₂ • p₂ ∈ convexHull ℝ (tri2Verts Δ)
    rw [hVerts]
    let S : Set (ℝ × ℝ) := {p₀, p₁, p₂}
    have hp₀ : p₀ ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    have hp₁ : p₁ ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    have hp₂ : p₂ ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    by_cases hs0 : c₁ + c₂ = 0
    · have hc₁0 : c₁ = 0 := by linarith
      have hc₂0 : c₂ = 0 := by linarith
      have hc₀1 : c₀ = 1 := by linarith
      simpa [hc₀1, hc₁0, hc₂0] using hp₀
    · have hs_pos : 0 < c₁ + c₂ := lt_of_le_of_ne (by linarith) (Ne.symm hs0)
      let s : ℝ := c₁ + c₂
      let m : ℝ × ℝ := (c₁ / s) • p₁ + (c₂ / s) • p₂
      have hm : m ∈ convexHull ℝ S := by
        refine (convex_convexHull ℝ S) hp₁ hp₂ (div_nonneg hc₁ (le_of_lt hs_pos))
          (div_nonneg hc₂ (le_of_lt hs_pos)) ?_
        dsimp [s]
        field_simp [ne_of_gt hs_pos]
      have hqm : c₀ • p₀ + s • m ∈ convexHull ℝ S :=
        (convex_convexHull ℝ S) hp₀ hm hc₀ (le_of_lt hs_pos) (by dsimp [s]; linarith)
      have hEq : c₀ • p₀ + s • m = c₀ • p₀ + c₁ • p₁ + c₂ • p₂ := by
        ext <;> dsimp [m, s] <;> field_simp [ne_of_gt hs_pos] <;> ring
      rwa [hEq] at hqm

  
  have hBaryInt : ∀ (Δ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p₀ p₁ p₂ : ℝ × ℝ),
      tri2Verts Δ = {p₀, p₁, p₂} →
      det2D (p₁ - p₀) (p₂ - p₀) ≠ 0 →
      ∀ c₀ c₁ c₂ : ℝ, 0 < c₀ → 0 < c₁ → 0 < c₂ → c₀ + c₁ + c₂ = 1 →
        c₀ • p₀ + c₁ • p₁ + c₂ • p₂ ∈ triInt2D Δ := by
    intro Δ p₀ p₁ p₂ hVerts hDet c₀ c₁ c₂ hc₀ hc₁ hc₂ hsum
    let q : ℝ × ℝ := c₀ • p₀ + c₁ • p₁ + c₂ • p₂
    refine ⟨hBaryHull Δ p₀ p₁ p₂ hVerts c₀ c₁ c₂ (le_of_lt hc₀) (le_of_lt hc₁) (le_of_lt hc₂) hsum, ?_⟩
    have hc₀_eq : c₀ = 1 - c₁ - c₂ := by linarith
    have hD01 : det2D (p₁ - p₀) (q - p₀) = c₂ * det2D (p₁ - p₀) (p₂ - p₀) := by
      dsimp [q, det2D]; rw [hc₀_eq]; ring
    have hD12 : det2D (p₂ - p₁) (q - p₁) = c₀ * det2D (p₁ - p₀) (p₂ - p₀) := by
      dsimp [q, det2D]; rw [hc₀_eq]; ring
    have hD20 : det2D (p₀ - p₂) (q - p₂) = c₁ * det2D (p₁ - p₀) (p₂ - p₀) := by
      dsimp [q, det2D]; rw [hc₀_eq]; ring
    have hD01_ne : det2D (p₁ - p₀) (q - p₀) ≠ 0 := by
      rw [hD01]; exact mul_ne_zero (ne_of_gt hc₂) hDet
    have hD12_ne : det2D (p₂ - p₁) (q - p₁) ≠ 0 := by
      rw [hD12]; exact mul_ne_zero (ne_of_gt hc₀) hDet
    have hD20_ne : det2D (p₀ - p₂) (q - p₂) ≠ 0 := by
      rw [hD20]; exact mul_ne_zero (ne_of_gt hc₁) hDet
    have hSegDet : ∀ a b : ℝ × ℝ, q ∈ segment ℝ a b → det2D (b - a) (q - a) = 0 := by
      rintro a b ⟨u, v, _, _, huv, hq_eq⟩
      have hu_eq : u = 1 - v := by linarith
      rw [← hq_eq]
      dsimp [det2D]
      rw [hu_eq]
      ring
    have hSegSelf : ∀ a : ℝ × ℝ, q ∈ segment ℝ a a → q = a := by
      rintro a ⟨u, v, _, _, huv, hq_eq⟩
      have hu_eq : u = 1 - v := by linarith
      rw [← hq_eq]
      ext <;> dsimp <;> rw [hu_eq] <;> ring
    have hNotSeg : ∀ a b : ℝ × ℝ,
        a ∈ ({p₀, p₁, p₂} : Set (ℝ × ℝ)) →
        b ∈ ({p₀, p₁, p₂} : Set (ℝ × ℝ)) →
        q ∉ segment ℝ a b := by
      intro a b ha hb hseg
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · have hqa := hSegSelf _ hseg
        exact hD01_ne (by rw [hqa]; dsimp [det2D]; ring)
      · exact hD01_ne (hSegDet _ _ hseg)
      · rw [segment_symm] at hseg
        exact hD20_ne (hSegDet _ _ hseg)
      · rw [segment_symm] at hseg
        exact hD01_ne (hSegDet _ _ hseg)
      · have hqa := hSegSelf _ hseg
        exact hD12_ne (by rw [hqa]; dsimp [det2D]; ring)
      · exact hD12_ne (hSegDet _ _ hseg)
      · exact hD20_ne (hSegDet _ _ hseg)
      · rw [segment_symm] at hseg
        exact hD12_ne (hSegDet _ _ hseg)
      · have hqa := hSegSelf _ hseg
        exact hD20_ne (by rw [hqa]; dsimp [det2D]; ring)
    have hv1 : Δ.1 ∈ ({p₀, p₁, p₂} : Set (ℝ × ℝ)) := by rw [← hVerts]; simp [tri2Verts]
    have hv2 : Δ.2.1 ∈ ({p₀, p₁, p₂} : Set (ℝ × ℝ)) := by rw [← hVerts]; simp [tri2Verts]
    have hv3 : Δ.2.2 ∈ ({p₀, p₁, p₂} : Set (ℝ × ℝ)) := by rw [← hVerts]; simp [tri2Verts]
    rintro ((h12 | h23) | h31)
    · exact hNotSeg Δ.1 Δ.2.1 hv1 hv2 h12
    · exact hNotSeg Δ.2.1 Δ.2.2 hv2 hv3 h23
    · exact hNotSeg Δ.2.2 Δ.1 hv3 hv1 h31

  
  have hSameSide : ∀ (Δ₁ Δ₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (u w a b : ℝ × ℝ),
      tri2Verts Δ₁ = {u, w, a} →
      tri2Verts Δ₂ = {u, w, b} →
      0 < det2D (w - u) (a - u) * det2D (w - u) (b - u) →
      ¬ Disjoint (triInt2D Δ₁) (triInt2D Δ₂) := by
    intro Δ₁ Δ₂ u w a b hV1 hV2 hProd
    let e : ℝ × ℝ := w - u
    let a' : ℝ × ℝ := a - u
    let b' : ℝ × ℝ := b - u
    let Da : ℝ := det2D e a'
    let Db : ℝ := det2D e b'
    have hDa_ne : Da ≠ 0 := by
      intro h0
      have : (0 : ℝ) < 0 * Db := by dsimp [Da, Db] at *; rwa [h0] at hProd
      linarith
    have hDb_ne : Db ≠ 0 := by
      intro h0
      have : (0 : ℝ) < Da * 0 := by dsimp [Da, Db] at *; rwa [h0] at hProd
      linarith
    let lam : ℝ := Db / Da
    have hlam_pos : 0 < lam := by
      dsimp [lam, Da, Db]
      rcases mul_pos_iff.mp hProd with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact div_pos hb ha
      · exact div_pos_of_neg_of_neg hb ha
    let mu : ℝ := det2D b' a' / Da
    have hCramer : b' = mu • e + lam • a' := by
      ext <;> simp only [mu, lam, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        field_simp [hDa_ne] <;> dsimp [b', a', e, Da, Db, det2D] <;> ring
    have hmu_den : 0 < |mu| + 1 := by linarith [abs_nonneg mu]
    let ε : ℝ := min (1 / 8 : ℝ) (min (1 / (8 * lam)) (1 / (8 * (|mu| + 1))))
    have hε_pos : 0 < ε := by
      dsimp [ε]
      exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hε_le1 : ε ≤ 1 / 8 := min_le_left _ _
    have hε_le2 : ε ≤ 1 / (8 * lam) := le_trans (min_le_right _ _) (min_le_left _ _)
    have hε_le3 : ε ≤ 1 / (8 * (|mu| + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
    have hε_lam_le : ε * lam ≤ 1 / 8 := by
      calc ε * lam ≤ (1 / (8 * lam)) * lam := mul_le_mul_of_nonneg_right hε_le2 (le_of_lt hlam_pos)
        _ = 1 / 8 := by field_simp [ne_of_gt hlam_pos]
    have hε_abs_mu : ε * |mu| ≤ 1 / 8 := by
      calc ε * |mu|
          ≤ (1 / (8 * (|mu| + 1))) * |mu| := mul_le_mul_of_nonneg_right hε_le3 (abs_nonneg mu)
        _ ≤ (1 / (8 * (|mu| + 1))) * (|mu| + 1) := by
            refine mul_le_mul_of_nonneg_left (by linarith) ?_
            positivity
        _ = 1 / 8 := by field_simp [ne_of_gt hmu_den]
    have hε_mu_lo : -(1 / 8 : ℝ) ≤ ε * mu := by
      have h1 : -|mu| ≤ mu := neg_abs_le mu
      have h2 : ε * (-|mu|) ≤ ε * mu := mul_le_mul_of_nonneg_left h1 (le_of_lt hε_pos)
      linarith
    have hε_mu_hi : ε * mu ≤ 1 / 8 := by
      have h1 : mu ≤ |mu| := le_abs_self mu
      have h2 : ε * mu ≤ ε * |mu| := mul_le_mul_of_nonneg_left h1 (le_of_lt hε_pos)
      linarith
    let p : ℝ × ℝ := (1 / 2 - ε) • u + (1 / 2 : ℝ) • w + ε • b
    have hp2 : p ∈ triInt2D Δ₂ :=
      hBaryInt Δ₂ u w b hV2 hDb_ne (1 / 2 - ε) (1 / 2) ε
        (by linarith) (by norm_num) hε_pos (by ring)
    have hb_eq : b = (1 - mu - lam) • u + mu • w + lam • a := by
      have h1 := congrArg Prod.fst hCramer
      have h2 := congrArg Prod.snd hCramer
      dsimp [b', e, a'] at h1 h2
      ext <;> dsimp <;> linarith
    have hp_eq : p = (1 / 2 - ε * mu - ε * lam) • u + (1 / 2 + ε * mu) • w + (ε * lam) • a := by
      dsimp [p]
      rw [hb_eq]
      ext <;> dsimp <;> ring
    have hp1 : p ∈ triInt2D Δ₁ := by
      rw [hp_eq]
      exact hBaryInt Δ₁ u w a hV1 hDa_ne
        (1 / 2 - ε * mu - ε * lam) (1 / 2 + ε * mu) (ε * lam)
        (by linarith) (by linarith) (mul_pos hε_pos hlam_pos) (by ring)
    exact Set.not_disjoint_iff.mpr ⟨p, hp1, hp2⟩

  
  have hCCWCone : ∀ (m : ℕ), 1 ≤ m →
      ∀ (r : Fin m → ℝ × ℝ),
        (∀ s : Fin m,
          0 < det2D (r s) (r ⟨(s.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)⟩)) →
        ∀ z : ℝ × ℝ, z ≠ (0, 0) →
          ∃ (s : Fin m) (α β : ℝ),
            0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧
            z = α • r s + β • r ⟨(s.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)⟩ := by
    intro m hm r hDet_r z hz
    let nxt : Fin m → Fin m := fun s => ⟨(s.val + 1) % m, Nat.mod_lt _ hm⟩
    let prv : Fin m → Fin m := fun s => ⟨(s.val + m - 1) % m, Nat.mod_lt _ hm⟩
    have h_prv_nxt : ∀ s : Fin m, prv (nxt s) = s := by
      intro s
      ext
      dsimp [nxt, prv]
      by_cases hs1 : s.val + 1 < m
      · rw [Nat.mod_eq_of_lt hs1, show s.val + 1 + m - 1 = s.val + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
      · rw [show s.val + 1 = m by omega, Nat.mod_self, Nat.zero_add,
            Nat.mod_eq_of_lt (by omega : m - 1 < m)]
        omega
    have h_nxt_prv : ∀ s : Fin m, nxt (prv s) = s := by
      intro s
      ext
      dsimp [nxt, prv]
      by_cases hs0 : s.val = 0
      · rw [hs0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
            show m - 1 + 1 = m by omega, Nat.mod_self]
      · rw [show s.val + m - 1 = (s.val - 1) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : s.val - 1 < m),
            show s.val - 1 + 1 = s.val by omega, Nat.mod_eq_of_lt s.isLt]
    have hBij_nxt : Function.Bijective nxt :=
      ⟨Function.LeftInverse.injective h_prv_nxt, Function.RightInverse.surjective h_nxt_prv⟩
    have hIter_nxt : ∀ (k : ℕ) (s : Fin m), (nxt^[k] s).val = (s.val + k) % m := by
      intro k
      induction k with
      | zero =>
          intro s
          simp [Nat.mod_eq_of_lt s.isLt]
      | succ k ih =>
          intro s
          rw [Function.iterate_succ_apply']
          dsimp [nxt]
          rw [ih s, Nat.mod_add_mod, Nat.add_assoc]
    let f : Fin m → ℝ := fun s => det2D z (r s)
    by_cases hHit : ∃ s : Fin m, f s ≤ 0 ∧ 0 ≤ f (nxt s)
    · obtain ⟨s, hfs, hfnxt⟩ := hHit
      let Ds : ℝ := det2D (r s) (r (nxt s))
      have hDs : 0 < Ds := hDet_r s
      have hDs_ne : Ds ≠ 0 := ne_of_gt hDs
      let α : ℝ := f (nxt s) / Ds
      let β : ℝ := (-f s) / Ds
      have hα : 0 ≤ α := div_nonneg hfnxt (le_of_lt hDs)
      have hβ : 0 ≤ β := div_nonneg (neg_nonneg.mpr hfs) (le_of_lt hDs)
      have hz_eq : z = α • r s + β • r (nxt s) := by
        ext <;> simp only [α, β, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
          field_simp [hDs_ne] <;> dsimp [f, Ds, det2D] <;> ring
      have hαβ_pos : 0 < α + β := by
        by_contra hle
        have hα0 : α = 0 := by linarith
        have hβ0 : β = 0 := by linarith
        apply hz
        rw [hz_eq, hα0, hβ0]
        ext <;> simp
      exact ⟨s, α, β, hα, hβ, hαβ_pos, hz_eq⟩
    · exfalso
      have hStepNeg : ∀ s : Fin m, f s ≤ 0 → f (nxt s) < 0 := by
        intro s hle
        by_contra hge
        exact hHit ⟨s, hle, le_of_not_gt hge⟩
      have hSignAll : (∀ s : Fin m, f s < 0) ∨ (∀ s : Fin m, 0 < f s) := by
        by_cases hex : ∃ s₀ : Fin m, f s₀ ≤ 0
        · left
          obtain ⟨s₀, hs₀⟩ := hex
          have hIterNeg : ∀ n : ℕ, 0 < n → f (nxt^[n] s₀) < 0 := by
            intro n
            induction n with
            | zero => intro h; omega
            | succ n ih =>
                intro _
                by_cases hn0 : n = 0
                · subst hn0; simpa using hStepNeg s₀ hs₀
                · rw [Function.iterate_succ_apply']
                  exact hStepNeg _ (le_of_lt (ih (Nat.pos_of_ne_zero hn0)))
          intro s
          let k : ℕ := if s₀.val < s.val then s.val - s₀.val else s.val + m - s₀.val
          have hk_pos : 0 < k := by
            dsimp [k]; split_ifs <;> omega
          have hk_eq : nxt^[k] s₀ = s := by
            ext
            rw [hIter_nxt]
            dsimp [k]
            split_ifs with hlt
            · rw [show s₀.val + (s.val - s₀.val) = s.val by omega, Nat.mod_eq_of_lt s.isLt]
            · rw [show s₀.val + (s.val + m - s₀.val) = s.val + m by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
          rw [← hk_eq]
          exact hIterNeg k hk_pos
        · right
          intro s
          by_contra hle
          exact hex ⟨s, le_of_not_gt hle⟩
      have hf_ne : ∀ s : Fin m, f s ≠ 0 := by
        intro s
        rcases hSignAll with hneg | hpos
        · exact ne_of_lt (hneg s)
        · exact ne_of_gt (hpos s)
      have hf_prod : ∀ s : Fin m, 0 < f s * f (nxt s) := by
        intro s
        rcases hSignAll with hneg | hpos
        · exact mul_pos_of_neg_of_neg (hneg s) (hneg (nxt s))
        · exact mul_pos (hpos s) (hpos (nxt s))
      have hz_sq : 0 < z.1 ^ 2 + z.2 ^ 2 := by
        by_contra hle
        have hz1 : z.1 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
        have hz2 : z.2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
        exact hz (Prod.ext hz1 hz2)
      let q : Fin m → ℝ := fun s => (z.1 * (r s).1 + z.2 * (r s).2) / f s
      have hq_diff : ∀ s : Fin m, 0 < q s - q (nxt s) := by
        intro s
        have hId : q s - q (nxt s) =
            ((z.1 ^ 2 + z.2 ^ 2) * det2D (r s) (r (nxt s))) / (f s * f (nxt s)) := by
          dsimp [q]
          field_simp [hf_ne s, hf_ne (nxt s)]
          dsimp [f, det2D]
          ring
        rw [hId]
        exact div_pos (mul_pos hz_sq (hDet_r s)) (hf_prod s)
      have hUniv_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      have hSumPos : 0 < ∑ s ∈ (Finset.univ : Finset (Fin m)), (q s - q (nxt s)) :=
        Finset.sum_pos (fun s _ => hq_diff s) hUniv_ne
      have hSumBij : ∑ s ∈ (Finset.univ : Finset (Fin m)), q (nxt s) =
          ∑ s ∈ (Finset.univ : Finset (Fin m)), q s :=
        Finset.sum_bijective nxt hBij_nxt (fun _ => by simp) (fun _ _ => rfl)
      rw [Finset.sum_sub_distrib, hSumBij, sub_self] at hSumPos
      exact lt_irrefl 0 hSumPos

  
  have hSub_mem_C2 : ∀ j : Fin C₂_sub.length, C₂_sub[j.val]'j.isLt ∈ polyEdgeSet2D C₂ := by
    intro j
    rw [← hEdge_sub]
    exact Set.mem_iUnion.mpr ⟨j, left_mem_segment ℝ _ _⟩

  have hInj_sub : Function.Injective (fun j : Fin C₂_sub.length => C₂_sub[j.val]'j.isLt) := by
    intro a b hEq
    dsimp only at hEq
    by_contra hab_ne
    have hval_ne : a.val ≠ b.val := fun hv => hab_ne (Fin.ext hv)
    by_cases h1 : (a.val + 1) % C₂_sub.length = b.val
    · have hne := hAdjNe a
      have hb_eq : C₂_sub[(a.val + 1) % C₂_sub.length]'(Nat.mod_lt _ hL_pos) =
          C₂_sub[b.val]'b.isLt := by
        simp [h1]
      exact hne (hEq.trans hb_eq.symm)
    · by_cases h2 : (b.val + 1) % C₂_sub.length = a.val
      · have hne := hAdjNe b
        have ha_eq : C₂_sub[(b.val + 1) % C₂_sub.length]'(Nat.mod_lt _ hL_pos) =
            C₂_sub[a.val]'a.isLt := by
          simp [h2]
        exact hne (hEq.symm.trans ha_eq.symm)
      · have hDisj := hNonAdjDisj a b hval_ne h1 h2
        have hmem_a : C₂_sub[a.val]'a.isLt ∈
            segment ℝ (C₂_sub[a.val]'a.isLt)
              (C₂_sub[(a.val + 1) % C₂_sub.length]'(Nat.mod_lt _ hL_pos)) :=
          left_mem_segment ℝ _ _
        have hmem_b : C₂_sub[a.val]'a.isLt ∈
            segment ℝ (C₂_sub[b.val]'b.isLt)
              (C₂_sub[(b.val + 1) % C₂_sub.length]'(Nat.mod_lt _ hL_pos)) := by
          rw [hEq]
          exact left_mem_segment ℝ _ _
        exact Set.disjoint_left.mp hDisj hmem_a hmem_b

  have hDisj_T0 : ∀ Δ₁ ∈ T₀, ∀ Δ₂ ∈ T₀, Δ₁ ≠ Δ₂ → Disjoint (triInt2D Δ₁) (triInt2D Δ₂) := by
    intro Δ₁ h1 Δ₂ h2 hne
    obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp h1
    obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp h2
    have hi_ne : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
    rcases lt_or_gt_of_ne hi_ne with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hT0_pw i₁ i₂ hi₁ hi₂ hlt
    · exact (List.pairwise_iff_getElem.mp hT0_pw i₂ i₁ hi₂ hi₁ hgt).symm

  let jp1 : Fin C₂_sub.length → Fin C₂_sub.length :=
    fun j => ⟨(j.val + 1) % C₂_sub.length, Nat.mod_lt _ hL_pos⟩
  let jm1 : Fin C₂_sub.length → Fin C₂_sub.length :=
    fun j => ⟨(j.val + C₂_sub.length - 1) % C₂_sub.length, Nat.mod_lt _ hL_pos⟩

  have h_jp1_jm1 : ∀ j : Fin C₂_sub.length, jp1 (jm1 j) = j := by
    intro j
    ext
    dsimp [jp1, jm1]
    by_cases hj0 : j.val = 0
    · rw [hj0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : C₂_sub.length - 1 < C₂_sub.length),
          show C₂_sub.length - 1 + 1 = C₂_sub.length by omega, Nat.mod_self]
    · rw [show j.val + C₂_sub.length - 1 = (j.val - 1) + C₂_sub.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - 1 < C₂_sub.length),
          show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]

  have h_jm1_jp1 : ∀ j : Fin C₂_sub.length, jm1 (jp1 j) = j := by
    intro j
    ext
    dsimp [jp1, jm1]
    by_cases hj1 : j.val + 1 < C₂_sub.length
    · rw [Nat.mod_eq_of_lt hj1, show j.val + 1 + C₂_sub.length - 1 = j.val + C₂_sub.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    · rw [show j.val + 1 = C₂_sub.length by omega, Nat.mod_self, Nat.zero_add,
          Nat.mod_eq_of_lt (by omega : C₂_sub.length - 1 < C₂_sub.length)]
      omega

  have h_jp1_ne : ∀ j : Fin C₂_sub.length, jp1 j ≠ j := by
    intro j hEq
    have hval : (j.val + 1) % C₂_sub.length = j.val := congrArg Fin.val hEq
    by_cases hj1 : j.val + 1 < C₂_sub.length
    · rw [Nat.mod_eq_of_lt hj1] at hval; omega
    · rw [show j.val + 1 = C₂_sub.length by omega, Nat.mod_self] at hval; omega

  have h_jm1_ne : ∀ j : Fin C₂_sub.length, jm1 j ≠ j := by
    intro j hEq
    exact h_jp1_ne (jm1 j) (by rw [h_jp1_jm1, hEq])

  have h_jm1_ne_jp1 : ∀ j : Fin C₂_sub.length, jm1 j ≠ jp1 j := by
    intro j hEq
    have hEq2 : j = jp1 (jp1 j) := by
      calc j = jp1 (jm1 j) := (h_jp1_jm1 j).symm
        _ = jp1 (jp1 j) := congrArg jp1 hEq
    have hval : j.val = ((j.val + 1) % C₂_sub.length + 1) % C₂_sub.length := congrArg Fin.val hEq2
    by_cases hj1 : j.val + 1 < C₂_sub.length
    · rw [Nat.mod_eq_of_lt hj1] at hval
      by_cases hj2 : j.val + 2 < C₂_sub.length
      · rw [show j.val + 1 + 1 = j.val + 2 by omega, Nat.mod_eq_of_lt hj2] at hval; omega
      · rw [show j.val + 1 + 1 = C₂_sub.length by omega, Nat.mod_self] at hval; omega
    · rw [show j.val + 1 = C₂_sub.length by omega, Nat.mod_self, Nat.zero_add,
          Nat.mod_eq_of_lt (by omega : 1 < C₂_sub.length)] at hval
      omega

  have hBaseEdgeCanon : ∀ j : Fin C₂_sub.length,
      ∃ p : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ),
        p.1 ∈ T₀ ∧
        p.2 ∈ B_col2 \ polyEdgeSet2D C₂ ∧
        tri2Verts p.1 = {C₂_sub[j.val]'j.isLt, C₂_sub[(jp1 j).val]'(jp1 j).isLt, p.2} ∧
        0 < det2D (p.2 - C₂_sub[j.val]'j.isLt)
                  (C₂_sub[(jp1 j).val]'(jp1 j).isLt - C₂_sub[j.val]'j.isLt) ∧
        ∀ Δ ∈ T₀,
          ({C₂_sub[j.val]'j.isLt, C₂_sub[(jp1 j).val]'(jp1 j).isLt} : Set (ℝ × ℝ)) ⊆ tri2Verts Δ ↔
            Δ = p.1 := by
    intro j
    let u₀ := C₂_sub[j.val]'j.isLt
    let u₁ := C₂_sub[(jp1 j).val]'(jp1 j).isLt
    have hu01_ne : u₀ ≠ u₁ := fun h => h_jp1_ne j (hInj_sub h).symm
    obtain ⟨Δ_e, ⟨hΔ_mem, huv_sub⟩, hΔ_uniq⟩ := hT0_baseEdge j
    have hu₀_in : u₀ ∈ tri2Verts Δ_e := huv_sub (Or.inl rfl)
    have hu₁_in : u₁ ∈ tri2Verts Δ_e := huv_sub (Or.inr rfl)
    rcases hDich_cases Δ_e hΔ_mem ⟨u₀, hu₀_in, hSub_mem_C2 j⟩ with
      ⟨j', v₁, v₂, hv₁, hv₂, _, hV, _⟩ | ⟨j', v, hv, hV, hDet⟩
    · exfalso
      have hu₀_eq : u₀ = C₂_sub[j'.val]'j'.isLt := by
        rw [hV] at hu₀_in
        rcases hu₀_in with h0 | h1 | h2
        · exact h0
        · exfalso; exact hv₁.2 (h1 ▸ hSub_mem_C2 j)
        · exfalso; exact hv₂.2 (h2 ▸ hSub_mem_C2 j)
      have hu₁_eq : u₁ = C₂_sub[j'.val]'j'.isLt := by
        rw [hV] at hu₁_in
        rcases hu₁_in with h0 | h1 | h2
        · exact h0
        · exfalso; exact hv₁.2 (h1 ▸ hSub_mem_C2 (jp1 j))
        · exfalso; exact hv₂.2 (h2 ▸ hSub_mem_C2 (jp1 j))
      exact hu01_ne (hu₀_eq.trans hu₁_eq.symm)
    · have hj_or : j = j' ∨ j = jp1 j' := by
        rw [hV] at hu₀_in
        rcases hu₀_in with h0 | h1 | hv0
        · exact Or.inl (hInj_sub h0)
        · exact Or.inr (hInj_sub h1)
        · exfalso; exact hv.2 (hv0 ▸ hSub_mem_C2 j)
      have hjp1_or : jp1 j = j' ∨ jp1 j = jp1 j' := by
        rw [hV] at hu₁_in
        rcases hu₁_in with h0 | h1 | hv1
        · exact Or.inl (hInj_sub h0)
        · exact Or.inr (hInj_sub h1)
        · exfalso; exact hv.2 (hv1 ▸ hSub_mem_C2 (jp1 j))
      have hj_eq : j = j' := by
        rcases hj_or with rfl | hj_eq1
        · rfl
        · rcases hjp1_or with hjp1_eq1 | hjp1_eq2
          · exfalso
            have hjm1 : jm1 j = j' := by rw [hj_eq1, h_jm1_jp1]
            exact h_jm1_ne_jp1 j (hjm1.trans hjp1_eq1.symm)
          · exfalso
            exact h_jp1_ne j (hjp1_eq2.trans hj_eq1.symm)
      subst hj_eq
      refine ⟨(Δ_e, v), hΔ_mem, hv, hV, hDet, ?_⟩
      intro Δ hΔ
      constructor
      · intro hsub
        exact hΔ_uniq Δ ⟨hΔ, hsub⟩
      · rintro rfl
        exact huv_sub

  let Δ_edge : Fin C₂_sub.length → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
    fun j => (Classical.choose (hBaseEdgeCanon j)).1
  let v_edge : Fin C₂_sub.length → ℝ × ℝ :=
    fun j => (Classical.choose (hBaseEdgeCanon j)).2
  have hEdgeSpec : ∀ j : Fin C₂_sub.length,
      Δ_edge j ∈ T₀ ∧
      v_edge j ∈ B_col2 \ polyEdgeSet2D C₂ ∧
      tri2Verts (Δ_edge j) =
        {C₂_sub[j.val]'j.isLt, C₂_sub[(jp1 j).val]'(jp1 j).isLt, v_edge j} ∧
      0 < det2D (v_edge j - C₂_sub[j.val]'j.isLt)
                (C₂_sub[(jp1 j).val]'(jp1 j).isLt - C₂_sub[j.val]'j.isLt) ∧
      ∀ Δ ∈ T₀,
        ({C₂_sub[j.val]'j.isLt, C₂_sub[(jp1 j).val]'(jp1 j).isLt} : Set (ℝ × ℝ)) ⊆ tri2Verts Δ ↔
          Δ = Δ_edge j :=
    fun j => Classical.choose_spec (hBaseEdgeCanon j)

  
  have hVertexFan : ∀ j : Fin C₂_sub.length,
      ∃ p : List (ℝ × ℝ) × List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        1 ≤ p.2.length ∧
        p.1.length = p.2.length ∧
        p.2.Nodup ∧
        (∀ v ∈ p.1, v ∈ B_col2 \ polyEdgeSet2D C₂) ∧
        (∀ Δ ∈ p.2, Δ ∈ T₀) ∧
        (∀ h0 : 0 < p.1.length, p.1[0]'h0 = v_edge (jm1 j)) ∧
        (∀ (s : ℕ) (hs1 : s + 1 < p.2.length) (hv0 : s < p.1.length) (hv1 : s + 1 < p.1.length),
          p.1[s]'hv0 ≠ p.1[s + 1]'hv1 ∧
          tri2Verts (p.2[s]'(Nat.lt_of_succ_lt hs1)) =
            {C₂_sub[j.val]'j.isLt, p.1[s]'hv0, p.1[s + 1]'hv1} ∧
          0 < det2D (p.1[s]'hv0 - C₂_sub[j.val]'j.isLt)
                    (p.1[s + 1]'hv1 - C₂_sub[j.val]'j.isLt)) ∧
        (∀ (hd : p.2.length - 1 < p.2.length) (hv : p.2.length - 1 < p.1.length),
          p.1[p.2.length - 1]'hv = v_edge j ∧
          p.2[p.2.length - 1]'hd = Δ_edge j) ∧
        (∀ Δ ∈ T₀, Δ ∈ p.2 ↔
          C₂_sub[j.val]'j.isLt ∈ tri2Verts Δ ∧ Δ ≠ Δ_edge (jm1 j)) := by
    intro j
    let u : ℝ × ℝ := C₂_sub[j.val]'j.isLt
    let u_prev : ℝ × ℝ := C₂_sub[(jm1 j).val]'(jm1 j).isLt
    let u_next : ℝ × ℝ := C₂_sub[(jp1 j).val]'(jp1 j).isLt
    let Δ_in : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := Δ_edge (jm1 j)
    let Δ_out : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := Δ_edge j
    have hu_mem_sub : u ∈ C₂_sub := List.getElem_mem _
    have hu_C2 : u ∈ polyEdgeSet2D C₂ := hSub_mem_C2 j
    have hu_prev_C2 : u_prev ∈ polyEdgeSet2D C₂ := hSub_mem_C2 (jm1 j)
    have hu_next_C2 : u_next ∈ polyEdgeSet2D C₂ := hSub_mem_C2 (jp1 j)
    have hu_ne_next : u ≠ u_next := fun h => h_jp1_ne j (hInj_sub h).symm
    have hu_prev_ne_next : u_prev ≠ u_next := fun h => h_jm1_ne_jp1 j (hInj_sub h)

    have hIn_spec := hEdgeSpec (jm1 j)
    have hOut_spec := hEdgeSpec j
    have hV_in : tri2Verts Δ_in = {u_prev, u, v_edge (jm1 j)} := by
      have h := hIn_spec.2.2.1
      rw [h_jp1_jm1 j] at h
      exact h
    have hDet_in : det2D (v_edge (jm1 j) - u) (u_prev - u) < 0 := by
      have h := hIn_spec.2.2.2.1
      rw [h_jp1_jm1 j] at h
      have hId : det2D (v_edge (jm1 j) - u) (u_prev - u) =
          -det2D (v_edge (jm1 j) - u_prev) (u - u_prev) := by
        dsimp [det2D]; ring
      linarith
    have hV_out : tri2Verts Δ_out = {u, u_next, v_edge j} := hOut_spec.2.2.1
    have hDet_out : 0 < det2D (v_edge j - u) (u_next - u) := hOut_spec.2.2.2.1
    have hIn_ne_Out : Δ_in ≠ Δ_out := by
      intro hEq
      have hmem : u_next ∈ tri2Verts Δ_in := by
        rw [hEq, hV_out]; simp
      rw [hV_in] at hmem
      rcases hmem with h1 | h2 | h3
      · exact hu_prev_ne_next h1.symm
      · exact hu_ne_next h2.symm
      · exact hIn_spec.2.1.2 (h3 ▸ hu_next_C2)

    let S_u : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
      T₀.toFinset.filter (fun Δ => u ∈ tri2Verts Δ)
    have hMem_Su : ∀ Δ, Δ ∈ S_u ↔ Δ ∈ T₀ ∧ u ∈ tri2Verts Δ := by
      intro Δ
      simp [S_u]
    have hΔ_in_Su : Δ_in ∈ S_u := (hMem_Su Δ_in).mpr ⟨hIn_spec.1, by rw [hV_in]; simp⟩
    have hΔ_out_Su : Δ_out ∈ S_u := (hMem_Su Δ_out).mpr ⟨hOut_spec.1, by rw [hV_out]; simp⟩

    have hTypeI_mid : ∀ Δ, (Δ ∈ S_u ∧ Δ ≠ Δ_in ∧ Δ ≠ Δ_out) →
        ∃ pv : (ℝ × ℝ) × (ℝ × ℝ),
          pv.1 ∈ B_col2 \ polyEdgeSet2D C₂ ∧
          pv.2 ∈ B_col2 \ polyEdgeSet2D C₂ ∧
          pv.1 ≠ pv.2 ∧
          tri2Verts Δ = {u, pv.1, pv.2} ∧
          0 < det2D (pv.1 - u) (pv.2 - u) := by
      rintro Δ ⟨hΔ_Su, hne_in, hne_out⟩
      obtain ⟨hΔ_T0, hu_in_Δ⟩ := (hMem_Su Δ).mp hΔ_Su
      rcases hDich_cases Δ hΔ_T0 ⟨u, hu_in_Δ, hu_C2⟩ with
        ⟨j', v₁, v₂, hv₁, hv₂, hv12_ne, hV, hDet⟩ | ⟨j', v, hv, hV, _⟩
      · have hu_eq : u = C₂_sub[j'.val]'j'.isLt := by
          rw [hV] at hu_in_Δ
          rcases hu_in_Δ with h0 | h1 | h2
          · exact h0
          · exfalso; exact hv₁.2 (h1 ▸ hu_C2)
          · exfalso; exact hv₂.2 (h2 ▸ hu_C2)
        refine ⟨(v₁, v₂), hv₁, hv₂, hv12_ne, ?_, ?_⟩
        · rwa [← hu_eq] at hV
        · rwa [← hu_eq] at hDet
      · exfalso
        rw [hV] at hu_in_Δ
        rcases hu_in_Δ with h0 | h1 | h2
        · have hj_eq : j = j' := hInj_sub h0
          subst hj_eq
          have hsub : ({u, u_next} : Set (ℝ × ℝ)) ⊆ tri2Verts Δ := by
            rw [hV]; intro x hx; rcases hx with rfl | rfl <;> simp [u, u_next, jp1]
          exact hne_out ((hOut_spec.2.2.2.2 Δ hΔ_T0).mp hsub)
        · have hjp_eq : j = jp1 j' := hInj_sub h1
          have hjm_eq : jm1 j = j' := by rw [hjp_eq, h_jm1_jp1]
          have hsub : ({u_prev, u} : Set (ℝ × ℝ)) ⊆ tri2Verts Δ := by
            rw [hV]
            intro x hx
            rcases hx with rfl | rfl
            · simp [u_prev, hjm_eq]
            · right; left; exact h1
          have hsub' : ({C₂_sub[(jm1 j).val]'(jm1 j).isLt,
              C₂_sub[(jp1 (jm1 j)).val]'(jp1 (jm1 j)).isLt} : Set (ℝ × ℝ)) ⊆ tri2Verts Δ := by
            simpa [h_jp1_jm1 j] using hsub
          exact hne_in ((hIn_spec.2.2.2.2 Δ hΔ_T0).mp hsub')
        · exact hv.2 (h2 ▸ hu_C2)

    let midPair : ∀ Δ, (Δ ∈ S_u ∧ Δ ≠ Δ_in ∧ Δ ≠ Δ_out) → (ℝ × ℝ) × (ℝ × ℝ) :=
      fun Δ h => Classical.choose (hTypeI_mid Δ h)
    have hMidSpec : ∀ Δ (h : Δ ∈ S_u ∧ Δ ≠ Δ_in ∧ Δ ≠ Δ_out),
        (midPair Δ h).1 ∈ B_col2 \ polyEdgeSet2D C₂ ∧
        (midPair Δ h).2 ∈ B_col2 \ polyEdgeSet2D C₂ ∧
        (midPair Δ h).1 ≠ (midPair Δ h).2 ∧
        tri2Verts Δ = {u, (midPair Δ h).1, (midPair Δ h).2} ∧
        0 < det2D ((midPair Δ h).1 - u) ((midPair Δ h).2 - u) :=
      fun Δ h => Classical.choose_spec (hTypeI_mid Δ h)

    let w_out : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ :=
      fun Δ => if h : Δ ∈ S_u ∧ Δ ≠ Δ_in ∧ Δ ≠ Δ_out then (midPair Δ h).2 else v_edge (jm1 j)
    let w_in : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ :=
      fun Δ => if h : Δ ∈ S_u ∧ Δ ≠ Δ_in ∧ Δ ≠ Δ_out then (midPair Δ h).1 else v_edge j

    have hw_out_spec : ∀ Δ ∈ S_u, Δ ≠ Δ_out →
        w_out Δ ∈ B_col2 \ polyEdgeSet2D C₂ ∧
        ∃ a : ℝ × ℝ, tri2Verts Δ = {u, w_out Δ, a} ∧ det2D (w_out Δ - u) (a - u) < 0 := by
      intro Δ hSu hne_out
      by_cases hne_in : Δ = Δ_in
      · subst hne_in
        have hfalse : ¬ (Δ_in ∈ S_u ∧ Δ_in ≠ Δ_in ∧ Δ_in ≠ Δ_out) := fun h => h.2.1 rfl
        have hw_eq : w_out Δ_in = v_edge (jm1 j) := dif_neg hfalse
        rw [hw_eq]
        refine ⟨hIn_spec.2.1, u_prev, ?_, hDet_in⟩
        rw [hV_in]
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      · have hmid : Δ ∈ S_u ∧ Δ ≠ Δ_in ∧ Δ ≠ Δ_out := ⟨hSu, hne_in, hne_out⟩
        have hw_eq : w_out Δ = (midPair Δ hmid).2 := dif_pos hmid
        obtain ⟨_, hv2, _, hV, hDet⟩ := hMidSpec Δ hmid
        rw [hw_eq]
        refine ⟨hv2, (midPair Δ hmid).1, ?_, ?_⟩
        · rw [hV]
          ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        · have hNeg : det2D ((midPair Δ hmid).2 - u) ((midPair Δ hmid).1 - u) =
              -det2D ((midPair Δ hmid).1 - u) ((midPair Δ hmid).2 - u) := by
            dsimp [det2D]; ring
          linarith

    have hw_in_spec : ∀ Δ ∈ S_u, Δ ≠ Δ_in →
        w_in Δ ∈ B_col2 \ polyEdgeSet2D C₂ ∧
        ∃ b : ℝ × ℝ, tri2Verts Δ = {u, w_in Δ, b} ∧ 0 < det2D (w_in Δ - u) (b - u) := by
      intro Δ hSu hne_in
      by_cases hne_out : Δ = Δ_out
      · subst hne_out
        have hfalse : ¬ (Δ_out ∈ S_u ∧ Δ_out ≠ Δ_in ∧ Δ_out ≠ Δ_out) := fun h => h.2.2 rfl
        have hw_eq : w_in Δ_out = v_edge j := dif_neg hfalse
        rw [hw_eq]
        refine ⟨hOut_spec.2.1, u_next, ?_, hDet_out⟩
        rw [hV_out]
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      · have hmid : Δ ∈ S_u ∧ Δ ≠ Δ_in ∧ Δ ≠ Δ_out := ⟨hSu, hne_in, hne_out⟩
        have hw_eq : w_in Δ = (midPair Δ hmid).1 := dif_pos hmid
        obtain ⟨hv1, _, _, hV, hDet⟩ := hMidSpec Δ hmid
        rw [hw_eq]
        exact ⟨hv1, (midPair Δ hmid).2, hV, hDet⟩

    have hw_out_inj : ∀ Δ₁ ∈ S_u, ∀ Δ₂ ∈ S_u,
        Δ₁ ≠ Δ_out → Δ₂ ≠ Δ_out → w_out Δ₁ = w_out Δ₂ → Δ₁ = Δ₂ := by
      intro Δ₁ h1 Δ₂ h2 ho1 ho2 hw_eq
      by_contra hne
      obtain ⟨_, a₁, hV1, hD1⟩ := hw_out_spec Δ₁ h1 ho1
      obtain ⟨_, a₂, hV2, hD2⟩ := hw_out_spec Δ₂ h2 ho2
      rw [← hw_eq] at hV2 hD2
      have hProd : 0 < det2D (w_out Δ₁ - u) (a₁ - u) * det2D (w_out Δ₁ - u) (a₂ - u) :=
        mul_pos_of_neg_of_neg hD1 hD2
      exact hSameSide Δ₁ Δ₂ u (w_out Δ₁) a₁ a₂ hV1 hV2 hProd
        (hDisj_T0 Δ₁ ((hMem_Su Δ₁).mp h1).1 Δ₂ ((hMem_Su Δ₂).mp h2).1 hne)

    have hVertInSu : ∀ Δ' ∈ S_u, ∀ w : ℝ × ℝ, w ∉ polyEdgeSet2D C₂ → w ∈ tri2Verts Δ' →
        (Δ' ≠ Δ_in ∧ w = w_in Δ') ∨ (Δ' ≠ Δ_out ∧ w = w_out Δ') := by
      intro Δ' hSu' w hw_notC2 hw_in
      by_cases h1 : Δ' = Δ_in
      · subst h1
        right
        refine ⟨hIn_ne_Out, ?_⟩
        have hfalse : ¬ (Δ_in ∈ S_u ∧ Δ_in ≠ Δ_in ∧ Δ_in ≠ Δ_out) := fun h => h.2.1 rfl
        rw [show w_out Δ_in = v_edge (jm1 j) from dif_neg hfalse]
        rw [hV_in] at hw_in
        rcases hw_in with rfl | rfl | rfl
        · exfalso; exact hw_notC2 hu_prev_C2
        · exfalso; exact hw_notC2 hu_C2
        · rfl
      · by_cases h2 : Δ' = Δ_out
        · subst h2
          left
          refine ⟨hIn_ne_Out.symm, ?_⟩
          have hfalse : ¬ (Δ_out ∈ S_u ∧ Δ_out ≠ Δ_in ∧ Δ_out ≠ Δ_out) := fun h => h.2.2 rfl
          rw [show w_in Δ_out = v_edge j from dif_neg hfalse]
          rw [hV_out] at hw_in
          rcases hw_in with rfl | rfl | rfl
          · exfalso; exact hw_notC2 hu_C2
          · exfalso; exact hw_notC2 hu_next_C2
          · rfl
        · have hmid : Δ' ∈ S_u ∧ Δ' ≠ Δ_in ∧ Δ' ≠ Δ_out := ⟨hSu', h1, h2⟩
          have hw_i : w_in Δ' = (midPair Δ' hmid).1 := dif_pos hmid
          have hw_o : w_out Δ' = (midPair Δ' hmid).2 := dif_pos hmid
          rw [(hMidSpec Δ' hmid).2.2.2.1] at hw_in
          rcases hw_in with rfl | hw1 | hw2
          · exfalso; exact hw_notC2 hu_C2
          · exact Or.inl ⟨h1, hw1.trans hw_i.symm⟩
          · exact Or.inr ⟨h2, hw2.trans hw_o.symm⟩

    have hTwin : ∀ Δ, (Δ ∈ S_u ∧ Δ ≠ Δ_out) →
        ∃ Δ' ∈ S_u, Δ' ≠ Δ ∧ Δ' ≠ Δ_in ∧ w_in Δ' = w_out Δ := by
      rintro Δ ⟨hSu, hne_out⟩
      obtain ⟨hw_mem, a, hV, _⟩ := hw_out_spec Δ hSu hne_out
      have hΔ_T0 : Δ ∈ T₀ := ((hMem_Su Δ).mp hSu).1
      have huv_sub : ({u, w_out Δ} : Set (ℝ × ℝ)) ⊆ tri2Verts Δ := by
        rw [hV]; intro x hx; rcases hx with rfl | rfl <;> simp
      obtain ⟨Δ₁, hΔ₁_T0, Δ₂, hΔ₂_T0, hΔ12_ne, hsub₁, hsub₂, _⟩ :=
        hT0_radTwin u hu_mem_sub (w_out Δ) hw_mem.2 ⟨Δ, hΔ_T0, huv_sub⟩
      let Δ' := if Δ = Δ₁ then Δ₂ else Δ₁
      have hΔ'_ne : Δ' ≠ Δ := by
        dsimp [Δ']
        split_ifs with hEq
        · subst hEq; exact hΔ12_ne.symm
        · exact Ne.symm hEq
      have hΔ'_T0_and_sub : Δ' ∈ T₀ ∧ ({u, w_out Δ} : Set (ℝ × ℝ)) ⊆ tri2Verts Δ' := by
        dsimp [Δ']
        split_ifs
        · exact ⟨hΔ₂_T0, hsub₂⟩
        · exact ⟨hΔ₁_T0, hsub₁⟩
      have hΔ'_Su : Δ' ∈ S_u :=
        (hMem_Su Δ').mpr ⟨hΔ'_T0_and_sub.1, hΔ'_T0_and_sub.2 (by simp)⟩
      have hw_in_Δ' : w_out Δ ∈ tri2Verts Δ' := hΔ'_T0_and_sub.2 (by simp)
      rcases hVertInSu Δ' hΔ'_Su (w_out Δ) hw_mem.2 hw_in_Δ' with ⟨hne_in', hwin_eq⟩ | ⟨hne_out', hwout_eq⟩
      · exact ⟨Δ', hΔ'_Su, hΔ'_ne, hne_in', hwin_eq.symm⟩
      · exfalso
        exact hΔ'_ne (hw_out_inj Δ' hΔ'_Su Δ hSu hne_out' hne_out hwout_eq.symm)

    let σ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
      fun Δ => if h : Δ ∈ S_u ∧ Δ ≠ Δ_out then Classical.choose (hTwin Δ h) else Δ_in

    have hσ_spec : ∀ Δ, (h : Δ ∈ S_u ∧ Δ ≠ Δ_out) →
        σ Δ ∈ S_u ∧ σ Δ ≠ Δ ∧ σ Δ ≠ Δ_in ∧ w_in (σ Δ) = w_out Δ := by
      intro Δ h
      have hEq : σ Δ = Classical.choose (hTwin Δ h) := dif_pos h
      rw [hEq]
      exact Classical.choose_spec (hTwin Δ h)

    have hMaps_Su : Set.MapsTo σ (↑S_u) (↑S_u) := by
      intro Δ hSu
      by_cases hne : Δ ≠ Δ_out
      · exact (hσ_spec Δ ⟨hSu, hne⟩).1
      · have hfalse : ¬ (Δ ∈ S_u ∧ Δ ≠ Δ_out) := fun h => hne h.2
        rw [show σ Δ = Δ_in from dif_neg hfalse]
        exact hΔ_in_Su

    have hσ_eq_in : ∀ Δ ∈ S_u, σ Δ = Δ_in ↔ Δ = Δ_out := by
      intro Δ hSu
      constructor
      · intro hEq
        by_contra hne
        exact (hσ_spec Δ ⟨hSu, hne⟩).2.2.1 hEq
      · rintro rfl
        have hfalse : ¬ (Δ_out ∈ S_u ∧ Δ_out ≠ Δ_out) := fun h => h.2 rfl
        exact dif_neg hfalse

    have hInj_Su : Set.InjOn σ (↑S_u) := by
      intro Δ₁ h1 Δ₂ h2 hEq
      by_cases ho1 : Δ₁ = Δ_out
      · subst ho1
        have hin1 : σ Δ_out = Δ_in := (hσ_eq_in Δ_out hΔ_out_Su).mpr rfl
        exact ((hσ_eq_in Δ₂ h2).mp (hEq.symm.trans hin1)).symm
      · by_cases ho2 : Δ₂ = Δ_out
        · subst ho2
          have hin2 : σ Δ_out = Δ_in := (hσ_eq_in Δ_out hΔ_out_Su).mpr rfl
          exact (hσ_eq_in Δ₁ h1).mp (hEq.trans hin2)
        · have hw1 := (hσ_spec Δ₁ ⟨h1, ho1⟩).2.2.2
          have hw2 := (hσ_spec Δ₂ ⟨h2, ho2⟩).2.2.2
          exact hw_out_inj Δ₁ h1 Δ₂ h2 ho1 ho2 (by rw [← hw1, hEq, hw2])

    have hPeriodic : ∀ (A : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (x₀ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        Set.MapsTo σ (↑A) (↑A) → Set.InjOn σ (↑A) → x₀ ∈ A →
        ∃ k : ℕ, 0 < k ∧ σ^[k] x₀ = x₀ := by
      intro A x₀ hMapsA hInjA hx₀
      let R_idx := Finset.range (A.card + 1)
      have hCardLt : A.card < R_idx.card := by simp [R_idx]
      have hMapsIter : Set.MapsTo (fun n : ℕ => σ^[n] x₀) (↑R_idx) (↑A) := by
        intro n _
        exact hMapsA.iterate n hx₀
      obtain ⟨a, _, b, _, hab_ne, hab_eq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hCardLt hMapsIter
      have hCancel : ∀ u v : ℕ, u < v → σ^[u] x₀ = σ^[v] x₀ →
          ∃ k : ℕ, 0 < k ∧ σ^[k] x₀ = x₀ := by
        intro u v huv hEq_uv
        have hv_split : v = u + (v - u) := by omega
        rw [hv_split, Function.iterate_add_apply] at hEq_uv
        have hx_vu : σ^[v - u] x₀ ∈ (↑A : Set _) := hMapsA.iterate (v - u) hx₀
        have hEq_base : x₀ = σ^[v - u] x₀ := (hInjA.iterate hMapsA u) hx₀ hx_vu hEq_uv
        exact ⟨v - u, by omega, hEq_base.symm⟩
      rcases lt_or_gt_of_ne hab_ne with hlt | hgt
      · exact hCancel a b hlt hab_eq
      · exact hCancel b a hgt hab_eq.symm

    have hPer_in : ∃ k : ℕ, 0 < k ∧ σ^[k] Δ_in = Δ_in :=
      hPeriodic S_u Δ_in hMaps_Su hInj_Su hΔ_in_Su
    let K : ℕ := Nat.find hPer_in
    have hK_pos : 0 < K := (Nat.find_spec hPer_in).1
    have hK_eq : σ^[K] Δ_in = Δ_in := (Nat.find_spec hPer_in).2
    have hK_min : ∀ m : ℕ, m < K → ¬ (0 < m ∧ σ^[m] Δ_in = Δ_in) :=
      fun m hm => Nat.find_min hPer_in hm

    have hOrb_inj : ∀ a b : ℕ, a < K → b < K → σ^[a] Δ_in = σ^[b] Δ_in → a = b := by
      intro a b ha hb hEq
      by_contra hne
      have hLt : ∀ u v : ℕ, u < v → v < K → σ^[u] Δ_in = σ^[v] Δ_in → False := by
        intro u v huv hvK hEq_uv
        rw [show v = u + (v - u) by omega, Function.iterate_add_apply] at hEq_uv
        have hEq0 : Δ_in = σ^[v - u] Δ_in :=
          (hInj_Su.iterate hMaps_Su u) hΔ_in_Su (hMaps_Su.iterate (v - u) hΔ_in_Su) hEq_uv
        exact hK_min (v - u) (by omega) ⟨by omega, hEq0.symm⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hLt a b hlt hb hEq
      · exact hLt b a hgt ha hEq.symm

    have hKm1_out : σ^[K - 1] Δ_in = Δ_out := by
      have hStep : σ (σ^[K - 1] Δ_in) = Δ_in := by
        rw [← Function.iterate_succ_apply' σ (K - 1) Δ_in,
            show (K - 1).succ = K by omega, hK_eq]
      exact (hσ_eq_in _ (hMaps_Su.iterate (K - 1) hΔ_in_Su)).mp hStep

    have hK_ge2 : 2 ≤ K := by
      by_contra hlt2
      have hK1 : K = 1 := by omega
      have : Δ_in = Δ_out := by simpa [hK1] using hKm1_out
      exact hIn_ne_Out this

    let Orb : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
      (Finset.range K).image (fun s => σ^[s] Δ_in)
    have hOrb_sub : Orb ⊆ S_u := by
      intro Δ hΔ
      rcases Finset.mem_image.mp hΔ with ⟨s, _, rfl⟩
      exact hMaps_Su.iterate s hΔ_in_Su
    have hMaps_Orb : Set.MapsTo σ (↑Orb) (↑Orb) := by
      intro Δ hΔ
      rcases Finset.mem_image.mp hΔ with ⟨s, hs, rfl⟩
      have hsK : s < K := Finset.mem_range.mp hs
      change σ (σ^[s] Δ_in) ∈ Orb
      by_cases hs1 : s + 1 < K
      · rw [← Function.iterate_succ_apply' σ s Δ_in]
        exact Finset.mem_image.mpr ⟨s + 1, Finset.mem_range.mpr hs1, rfl⟩
      · have hs_eq : s = K - 1 := by omega
        rw [hs_eq, ← Function.iterate_succ_apply' σ (K - 1) Δ_in,
            show (K - 1).succ = K by omega, hK_eq]
        exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hK_pos, rfl⟩
    have hSurj_Orb : Set.SurjOn σ (↑Orb) (↑Orb) :=
      Finset.surjOn_of_injOn_of_card_le σ (fun x hx => hMaps_Orb hx)
        (hInj_Su.mono hOrb_sub) le_rfl

    have hSu_eq_Orb : ∀ Δ ∈ S_u, Δ ∈ Orb := by
      intro Δ₀ hΔ₀_Su
      by_contra hNotOrb
      let S_rem : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := S_u \ Orb
      have hMaps_rem : Set.MapsTo σ (↑S_rem) (↑S_rem) := by
        intro x hx
        have hx_Su : x ∈ S_u := (Finset.mem_sdiff.mp hx).1
        have hx_not : x ∉ Orb := (Finset.mem_sdiff.mp hx).2
        refine Finset.mem_sdiff.mpr ⟨hMaps_Su hx_Su, ?_⟩
        intro hσx_Orb
        obtain ⟨y, hy_Orb, hy_eq⟩ := hSurj_Orb hσx_Orb
        have hyx : y = x := hInj_Su (hOrb_sub hy_Orb) hx_Su hy_eq
        exact hx_not (hyx ▸ hy_Orb)
      have hΔ₀_rem : Δ₀ ∈ S_rem := Finset.mem_sdiff.mpr ⟨hΔ₀_Su, hNotOrb⟩
      have hRem_sub : S_rem ⊆ S_u := Finset.sdiff_subset
      obtain ⟨m, hm_pos, hm_per⟩ :=
        hPeriodic S_rem Δ₀ hMaps_rem (hInj_Su.mono hRem_sub) hΔ₀_rem
      let Δ_cyc : Fin m → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun s => σ^[s.val] Δ₀
      have hCyc_rem : ∀ s : Fin m, Δ_cyc s ∈ S_rem :=
        fun s => hMaps_rem.iterate s.val hΔ₀_rem
      have hΔ_in_Orb : Δ_in ∈ Orb :=
        Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hK_pos, rfl⟩
      have hΔ_out_Orb : Δ_out ∈ Orb :=
        Finset.mem_image.mpr ⟨K - 1, Finset.mem_range.mpr (by omega), hKm1_out⟩
      have hCyc_mid : ∀ s : Fin m, Δ_cyc s ∈ S_u ∧ Δ_cyc s ≠ Δ_in ∧ Δ_cyc s ≠ Δ_out := by
        intro s
        obtain ⟨hs_Su, hs_notOrb⟩ := Finset.mem_sdiff.mp (hCyc_rem s)
        exact ⟨hs_Su, fun h => hs_notOrb (h ▸ hΔ_in_Orb), fun h => hs_notOrb (h ▸ hΔ_out_Orb)⟩
      have hCyc_nxt : ∀ s : Fin m,
          Δ_cyc ⟨(s.val + 1) % m, Nat.mod_lt _ hm_pos⟩ = σ (Δ_cyc s) := by
        intro s
        dsimp [Δ_cyc]
        by_cases hs1 : s.val + 1 < m
        · rw [Nat.mod_eq_of_lt hs1, Function.iterate_succ_apply']
        · rw [show s.val + 1 = m by omega, Nat.mod_self, show σ^[0] Δ₀ = Δ₀ from rfl,
              ← Function.iterate_succ_apply' σ s.val Δ₀,
              show (s.val).succ = m by omega, hm_per]
      let r : Fin m → ℝ × ℝ := fun s => w_in (Δ_cyc s) - u
      have hr_nxt : ∀ s : Fin m,
          r ⟨(s.val + 1) % m, Nat.mod_lt _ hm_pos⟩ = w_out (Δ_cyc s) - u := by
        intro s
        dsimp [r]
        rw [hCyc_nxt s, (hσ_spec (Δ_cyc s) ⟨(hCyc_mid s).1, (hCyc_mid s).2.2⟩).2.2.2]
      have hDet_cyc : ∀ s : Fin m,
          0 < det2D (r s) (r ⟨(s.val + 1) % m, Nat.mod_lt _ hm_pos⟩) := by
        intro s
        rw [hr_nxt s]
        have hmid := hCyc_mid s
        have hwi : w_in (Δ_cyc s) = (midPair (Δ_cyc s) hmid).1 := dif_pos hmid
        have hwo : w_out (Δ_cyc s) = (midPair (Δ_cyc s) hmid).2 := dif_pos hmid
        dsimp [r]
        rw [hwi, hwo]
        exact (hMidSpec (Δ_cyc s) hmid).2.2.2.2
      let z : ℝ × ℝ := (u_next - u) + (v_edge j - u)
      have hz_ne : z ≠ (0, 0) := by
        intro hz0
        have h1 := congrArg Prod.fst hz0
        have h2 := congrArg Prod.snd hz0
        dsimp [z] at h1 h2
        have hx1 : u_next.1 - u.1 = -((v_edge j).1 - u.1) := by linarith
        have hx2 : u_next.2 - u.2 = -((v_edge j).2 - u.2) := by linarith
        have hD0 : det2D (v_edge j - u) (u_next - u) = 0 := by
          dsimp [det2D]
          rw [hx1, hx2]
          ring
        linarith
      obtain ⟨s, α, β, hα, hβ, hαβ_pos, hz_cone⟩ :=
        hCCWCone m hm_pos r hDet_cyc z hz_ne
      let t : ℝ := min (1 / 4 : ℝ) (1 / (2 * (α + β)))
      have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
      have ht_le1 : t ≤ 1 / 4 := min_le_left _ _
      have ht_le2 : t * (α + β) ≤ 1 / 2 := by
        calc t * (α + β)
            ≤ (1 / (2 * (α + β))) * (α + β) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hαβ_pos)
          _ = 1 / 2 := by field_simp [ne_of_gt hαβ_pos]
      let p : ℝ × ℝ := u + t • z
      have hp_ne_u : p ≠ u := by
        intro hp_eq
        have htz : t • z = (0, 0) := by
          ext
          · have := congrArg Prod.fst hp_eq; dsimp [p] at this ⊢; linarith
          · have := congrArg Prod.snd hp_eq; dsimp [p] at this ⊢; linarith
        rcases smul_eq_zero.mp htz with ht0 | hz0
        · linarith
        · exact hz_ne hz0
      have hp_out : p ∈ triHull2D Δ_out := by
        have hp_bary : p = (1 - 2 * t) • u + t • u_next + t • v_edge j := by
          ext <;> dsimp [p, z] <;> ring
        rw [hp_bary]
        exact hBaryHull Δ_out u u_next (v_edge j) hV_out (1 - 2 * t) t t
          (by linarith) (le_of_lt ht_pos) (le_of_lt ht_pos) (by ring)
      have hp_cyc : p ∈ triHull2D (Δ_cyc s) := by
        have hmid := hCyc_mid s
        have hwi : w_in (Δ_cyc s) = (midPair (Δ_cyc s) hmid).1 := dif_pos hmid
        have hwo : w_out (Δ_cyc s) = (midPair (Δ_cyc s) hmid).2 := dif_pos hmid
        have hV_cyc : tri2Verts (Δ_cyc s) = {u, w_in (Δ_cyc s), w_out (Δ_cyc s)} := by
          rw [hwi, hwo]; exact (hMidSpec (Δ_cyc s) hmid).2.2.2.1
        have hp_bary : p = (1 - t * α - t * β) • u +
            (t * α) • w_in (Δ_cyc s) + (t * β) • w_out (Δ_cyc s) := by
          dsimp [p]
          rw [hz_cone, hr_nxt s]
          dsimp [r]
          ext <;> dsimp <;> ring
        rw [hp_bary]
        exact hBaryHull (Δ_cyc s) u (w_in (Δ_cyc s)) (w_out (Δ_cyc s)) hV_cyc
          (1 - t * α - t * β) (t * α) (t * β)
          (by linarith) (mul_nonneg (le_of_lt ht_pos) hα) (mul_nonneg (le_of_lt ht_pos) hβ)
          (by ring)
      have hInterVerts : tri2Verts Δ_out ∩ tri2Verts (Δ_cyc s) = {u} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hx_out, hx_cyc⟩
          rw [hV_out] at hx_out
          have hmid := hCyc_mid s
          obtain ⟨hv1_c, hv2_c, _, hV_c, _⟩ := hMidSpec (Δ_cyc s) hmid
          rcases hx_out with rfl | rfl | rfl
          · rfl
          · rw [hV_c] at hx_cyc
            rcases hx_cyc with h0 | h1 | h2
            · exfalso; exact hu_ne_next h0.symm
            · exfalso; exact hv1_c.2 (h1 ▸ hu_next_C2)
            · exfalso; exact hv2_c.2 (h2 ▸ hu_next_C2)
          · exfalso
            let Δ_prev_out := σ^[K - 2] Δ_in
            have hPrev_Orb : Δ_prev_out ∈ Orb :=
              Finset.mem_image.mpr ⟨K - 2, Finset.mem_range.mpr (by omega), rfl⟩
            have hPrev_Su : Δ_prev_out ∈ S_u := hOrb_sub hPrev_Orb
            have hPrev_ne_out : Δ_prev_out ≠ Δ_out := by
              intro hEq
              rw [← hKm1_out] at hEq
              have := hOrb_inj (K - 2) (K - 1) (by omega) (by omega) hEq
              omega
            have hσ_prev : σ Δ_prev_out = Δ_out := by
              dsimp [Δ_prev_out]
              rw [← Function.iterate_succ_apply' σ (K - 2) Δ_in,
                  show (K - 2).succ = K - 1 by omega, hKm1_out]
            have hw_prev : w_out Δ_prev_out = v_edge j := by
              have hw_eq := (hσ_spec Δ_prev_out ⟨hPrev_Su, hPrev_ne_out⟩).2.2.2
              rw [hσ_prev] at hw_eq
              have hfalse : ¬ (Δ_out ∈ S_u ∧ Δ_out ≠ Δ_in ∧ Δ_out ≠ Δ_out) := fun h => h.2.2 rfl
              have hwin_out : w_in Δ_out = v_edge j := dif_neg hfalse
              exact hw_eq.symm.trans hwin_out
            have hSub_prev : ({u, v_edge j} : Set (ℝ × ℝ)) ⊆ tri2Verts Δ_prev_out := by
              obtain ⟨_, a_p, hVp, _⟩ := hw_out_spec Δ_prev_out hPrev_Su hPrev_ne_out
              rw [hVp, hw_prev]
              intro y hy; rcases hy with rfl | rfl <;> simp
            have hSub_out : ({u, v_edge j} : Set (ℝ × ℝ)) ⊆ tri2Verts Δ_out := by
              rw [hV_out]; intro y hy; rcases hy with rfl | rfl <;> simp
            have hSub_cyc : ({u, v_edge j} : Set (ℝ × ℝ)) ⊆ tri2Verts (Δ_cyc s) := by
              intro y hy
              rcases hy with rfl | rfl
              · exact ((hMem_Su (Δ_cyc s)).mp hmid.1).2
              · exact hx_cyc
            obtain ⟨Δ₁, _, Δ₂, _, _, _, _, hOnly2⟩ :=
              hT0_radTwin u hu_mem_sub (v_edge j) hOut_spec.2.1.2
                ⟨Δ_out, hOut_spec.1, hSub_out⟩
            have h12_prev := hOnly2 Δ_prev_out ((hMem_Su Δ_prev_out).mp hPrev_Su).1 hSub_prev
            have h12_out := hOnly2 Δ_out hOut_spec.1 hSub_out
            have h12_cyc := hOnly2 (Δ_cyc s) ((hMem_Su (Δ_cyc s)).mp hmid.1).1 hSub_cyc
            have hCyc_eq : Δ_cyc s = Δ_prev_out ∨ Δ_cyc s = Δ_out := by
              rcases h12_prev with rfl | rfl <;> rcases h12_out with h_o1 | h_o2
              · exfalso; exact hPrev_ne_out h_o1.symm
              · subst h_o2; exact h12_cyc
              · subst h_o1; exact h12_cyc.symm
              · exfalso; exact hPrev_ne_out h_o2.symm
            have hNot_s : Δ_cyc s ∉ Orb := (Finset.mem_sdiff.mp (hCyc_rem s)).2
            rcases hCyc_eq with hEq1 | hEq2
            · exact hNot_s (hEq1 ▸ hPrev_Orb)
            · exact hNot_s (hEq2 ▸ hΔ_out_Orb)
        · rintro rfl
          exact ⟨by rw [hV_out]; simp, ((hMem_Su (Δ_cyc s)).mp (hCyc_mid s).1).2⟩
      have hp_inter : p ∈ triHull2D Δ_out ∩ triHull2D (Δ_cyc s) := ⟨hp_out, hp_cyc⟩
      rw [hT0_inter Δ_out hOut_spec.1 (Δ_cyc s) ((hMem_Su (Δ_cyc s)).mp (hCyc_mid s).1).1,
          hInterVerts, convexHull_singleton] at hp_inter
      exact hp_ne_u hp_inter

    let v_fan : List (ℝ × ℝ) := List.ofFn (fun s : Fin (K - 1) => w_out (σ^[s.val] Δ_in))
    let Δ_fan : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
      List.ofFn (fun s : Fin (K - 1) => σ^[s.val + 1] Δ_in)

    refine ⟨(v_fan, Δ_fan), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Δ_fan]; omega
    · simp [v_fan, Δ_fan]
    · rw [List.nodup_ofFn]
      intro s₁ s₂ hEq
      have h := hOrb_inj (s₁.val + 1) (s₂.val + 1) (by omega) (by omega) hEq
      exact Fin.ext (by omega)
    · intro v hv
      rcases List.mem_ofFn.mp hv with ⟨s, rfl⟩
      have hs_Su : σ^[s.val] Δ_in ∈ S_u := hMaps_Su.iterate s.val hΔ_in_Su
      have hs_ne_out : σ^[s.val] Δ_in ≠ Δ_out := by
        intro hEq
        rw [← hKm1_out] at hEq
        have := hOrb_inj s.val (K - 1) (by omega) (by omega) hEq
        omega
      exact (hw_out_spec (σ^[s.val] Δ_in) hs_Su hs_ne_out).1
    · intro Δ hΔ
      rcases List.mem_ofFn.mp hΔ with ⟨s, rfl⟩
      exact ((hMem_Su _).mp (hMaps_Su.iterate (s.val + 1) hΔ_in_Su)).1
    · intro h0
      simp only [v_fan, List.getElem_ofFn, Function.iterate_zero_apply]
      have hfalse : ¬ (Δ_in ∈ S_u ∧ Δ_in ≠ Δ_in ∧ Δ_in ≠ Δ_out) := fun h => h.2.1 rfl
      exact dif_neg hfalse
    · intro s hs1 hv0 hv1
      have hsK : s + 1 < K - 1 := by simpa [Δ_fan] using hs1
      simp only [v_fan, Δ_fan, List.getElem_ofFn]
      let Δ_cur := σ^[s + 1] Δ_in
      have hCur_Su : Δ_cur ∈ S_u := hMaps_Su.iterate (s + 1) hΔ_in_Su
      have hCur_ne_in : Δ_cur ≠ Δ_in := by
        intro hEq
        have := hOrb_inj (s + 1) 0 (by omega) hK_pos hEq
        omega
      have hCur_ne_out : Δ_cur ≠ Δ_out := by
        intro hEq
        rw [← hKm1_out] at hEq
        have := hOrb_inj (s + 1) (K - 1) (by omega) (by omega) hEq
        omega
      have hmid : Δ_cur ∈ S_u ∧ Δ_cur ≠ Δ_in ∧ Δ_cur ≠ Δ_out :=
        ⟨hCur_Su, hCur_ne_in, hCur_ne_out⟩
      have hPrev_Su : σ^[s] Δ_in ∈ S_u := hMaps_Su.iterate s hΔ_in_Su
      have hPrev_ne_out : σ^[s] Δ_in ≠ Δ_out := by
        intro hEq
        rw [← hKm1_out] at hEq
        have := hOrb_inj s (K - 1) (by omega) (by omega) hEq
        omega
      have hw0_eq : w_out (σ^[s] Δ_in) = (midPair Δ_cur hmid).1 := by
        have hstep : σ (σ^[s] Δ_in) = Δ_cur := (Function.iterate_succ_apply' σ s Δ_in).symm
        have hlink := (hσ_spec (σ^[s] Δ_in) ⟨hPrev_Su, hPrev_ne_out⟩).2.2.2
        rw [hstep] at hlink
        have hwi : w_in Δ_cur = (midPair Δ_cur hmid).1 := dif_pos hmid
        exact hlink.symm.trans hwi
      have hw1_eq : w_out Δ_cur = (midPair Δ_cur hmid).2 := dif_pos hmid
      change w_out (σ^[s] Δ_in) ≠ w_out Δ_cur ∧
        tri2Verts Δ_cur = {u, w_out (σ^[s] Δ_in), w_out Δ_cur} ∧
        0 < det2D (w_out (σ^[s] Δ_in) - u) (w_out Δ_cur - u)
      rw [hw0_eq, hw1_eq]
      obtain ⟨_, _, hne12, hV12, hD12⟩ := hMidSpec Δ_cur hmid
      exact ⟨hne12, hV12, hD12⟩
    · intro hd hv
      have hlen_eq : Δ_fan.length - 1 = K - 2 := by simp [Δ_fan]; omega
      simp only [v_fan, Δ_fan, List.getElem_ofFn, hlen_eq]
      have hΔ_last : σ^[K - 2 + 1] Δ_in = Δ_out := by
        rw [show K - 2 + 1 = K - 1 by omega, hKm1_out]
      have hPrev_Su : σ^[K - 2] Δ_in ∈ S_u := hMaps_Su.iterate (K - 2) hΔ_in_Su
      have hPrev_ne_out : σ^[K - 2] Δ_in ≠ Δ_out := by
        intro hEq
        rw [← hKm1_out] at hEq
        have := hOrb_inj (K - 2) (K - 1) (by omega) (by omega) hEq
        omega
      have hv_last : w_out (σ^[K - 2] Δ_in) = v_edge j := by
        have hlink := (hσ_spec (σ^[K - 2] Δ_in) ⟨hPrev_Su, hPrev_ne_out⟩).2.2.2
        rw [← Function.iterate_succ_apply' σ (K - 2) Δ_in, hΔ_last] at hlink
        have hfalse : ¬ (Δ_out ∈ S_u ∧ Δ_out ≠ Δ_in ∧ Δ_out ≠ Δ_out) := fun h => h.2.2 rfl
        have hwi : w_in Δ_out = v_edge j := dif_neg hfalse
        exact hlink.symm.trans hwi
      exact ⟨hv_last, hΔ_last⟩
    · intro Δ hΔ_T0
      constructor
      · intro hMem
        rcases List.mem_ofFn.mp hMem with ⟨s, rfl⟩
        have hs_Su : σ^[s.val + 1] Δ_in ∈ S_u := hMaps_Su.iterate (s.val + 1) hΔ_in_Su
        have hs_ne : σ^[s.val + 1] Δ_in ≠ Δ_in := by
          intro hEq
          have := hOrb_inj (s.val + 1) 0 (by omega) hK_pos hEq
          omega
        exact ⟨((hMem_Su _).mp hs_Su).2, hs_ne⟩
      · rintro ⟨hu_in_Δ, hne_in⟩
        have hSu : Δ ∈ S_u := (hMem_Su Δ).mpr ⟨hΔ_T0, hu_in_Δ⟩
        obtain ⟨r, hr_mem, hr_eq⟩ := Finset.mem_image.mp (hSu_eq_Orb Δ hSu)
        have hrK : r < K := Finset.mem_range.mp hr_mem
        have hr_ne0 : r ≠ 0 := by
          intro hr0
          subst hr0
          exact hne_in hr_eq.symm
        refine List.mem_ofFn.mpr ⟨⟨r - 1, by omega⟩, ?_⟩
        simpa [show r - 1 + 1 = r by omega] using hr_eq

  
  let v_fan : Fin C₂_sub.length → List (ℝ × ℝ) :=
    fun j => (Classical.choose (hVertexFan j)).1
  let Δ_fan : Fin C₂_sub.length → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    fun j => (Classical.choose (hVertexFan j)).2
  have hFanSpec : ∀ j : Fin C₂_sub.length,
      1 ≤ (Δ_fan j).length ∧
      (v_fan j).length = (Δ_fan j).length ∧
      (Δ_fan j).Nodup ∧
      (∀ v ∈ v_fan j, v ∈ B_col2 \ polyEdgeSet2D C₂) ∧
      (∀ Δ ∈ Δ_fan j, Δ ∈ T₀) ∧
      (∀ h0 : 0 < (v_fan j).length, (v_fan j)[0]'h0 = v_edge (jm1 j)) ∧
      (∀ (s : ℕ) (hs1 : s + 1 < (Δ_fan j).length)
          (hv0 : s < (v_fan j).length) (hv1 : s + 1 < (v_fan j).length),
        (v_fan j)[s]'hv0 ≠ (v_fan j)[s + 1]'hv1 ∧
        tri2Verts ((Δ_fan j)[s]'(Nat.lt_of_succ_lt hs1)) =
          {C₂_sub[j.val]'j.isLt, (v_fan j)[s]'hv0, (v_fan j)[s + 1]'hv1} ∧
        0 < det2D ((v_fan j)[s]'hv0 - C₂_sub[j.val]'j.isLt)
                  ((v_fan j)[s + 1]'hv1 - C₂_sub[j.val]'j.isLt)) ∧
      (∀ (hd : (Δ_fan j).length - 1 < (Δ_fan j).length)
          (hv : (Δ_fan j).length - 1 < (v_fan j).length),
        (v_fan j)[(Δ_fan j).length - 1]'hv = v_edge j ∧
        (Δ_fan j)[(Δ_fan j).length - 1]'hd = Δ_edge j) ∧
      (∀ Δ ∈ T₀, Δ ∈ Δ_fan j ↔
        C₂_sub[j.val]'j.isLt ∈ tri2Verts Δ ∧ Δ ≠ Δ_edge (jm1 j)) :=
    fun j => Classical.choose_spec (hVertexFan j)

  have hlen_ge1 : ∀ j : Fin C₂_sub.length, 1 ≤ (Δ_fan j).length := fun j => (hFanSpec j).1
  have hlen_v : ∀ j : Fin C₂_sub.length, (v_fan j).length = (Δ_fan j).length :=
    fun j => (hFanSpec j).2.1

  have hGetFanV : ∀ (j₁ j₂ : Fin C₂_sub.length) (s₁ s₂ : ℕ)
      (h₁ : s₁ < (v_fan j₁).length) (h₂ : s₂ < (v_fan j₂).length),
      j₁ = j₂ → s₁ = s₂ → (v_fan j₁)[s₁]'h₁ = (v_fan j₂)[s₂]'h₂ := by
    rintro j₁ _ s₁ _ h₁ _ rfl rfl
    rfl
  have hGetFanΔ : ∀ (j₁ j₂ : Fin C₂_sub.length) (s₁ s₂ : ℕ)
      (h₁ : s₁ < (Δ_fan j₁).length) (h₂ : s₂ < (Δ_fan j₂).length),
      j₁ = j₂ → s₁ = s₂ → (Δ_fan j₁)[s₁]'h₁ = (Δ_fan j₂)[s₂]'h₂ := by
    rintro j₁ _ s₁ _ h₁ _ rfl rfl
    rfl

  let pref : ℕ → ℕ :=
    fun n => Nat.rec 0
      (fun m acc => acc + if h : m < C₂_sub.length then (Δ_fan ⟨m, h⟩).length else 0) n
  have hpref0 : pref 0 = 0 := rfl
  have hpref_succ : ∀ m : ℕ,
      pref (m + 1) = pref m + (if h : m < C₂_sub.length then (Δ_fan ⟨m, h⟩).length else 0) :=
    fun _ => rfl
  have hpref_step : ∀ j : Fin C₂_sub.length, pref (j.val + 1) = pref j.val + (Δ_fan j).length := by
    intro j
    rw [hpref_succ, dif_pos j.isLt]
  have hpref_mono : ∀ {a b : ℕ}, a ≤ b → pref a ≤ pref b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih =>
        rw [hpref_succ]
        omega
  have hpref_strict : ∀ j : Fin C₂_sub.length, pref j.val < pref (j.val + 1) := by
    intro j
    have h1 := hpref_step j
    have h2 := hlen_ge1 j
    omega

  let M₀ : ℕ := pref C₂_sub.length
  have hM0_def : M₀ = pref C₂_sub.length := rfl
  have hM0_ge3 : 3 ≤ M₀ := by
    have h0 : pref 0 = 0 := hpref0
    have h01 : pref 0 < pref 1 := hpref_strict ⟨0, by omega⟩
    have h12 : pref 1 < pref 2 := hpref_strict ⟨1, by omega⟩
    have h23 : pref 2 < pref 3 := hpref_strict ⟨2, by omega⟩
    have h3L : pref 3 ≤ pref C₂_sub.length := hpref_mono hL3
    omega
  have hM0_pos : 0 < M₀ := by omega

  let first_ring : Fin C₂_sub.length → Fin M₀ := fun j =>
    ⟨pref j.val, by
      have h1 := hpref_strict j
      have h2 := hpref_mono (by omega : j.val + 1 ≤ C₂_sub.length)
      omega⟩
  let last_ring : Fin C₂_sub.length → Fin M₀ := fun j =>
    ⟨pref (j.val + 1) - 1, by
      have h1 := hpref_strict j
      have h2 := hpref_mono (by omega : j.val + 1 ≤ C₂_sub.length)
      omega⟩

  have hPrefCover : ∀ (n : ℕ), n ≤ C₂_sub.length → ∀ m : ℕ, m < pref n →
      ∃ j : Fin C₂_sub.length, j.val < n ∧ pref j.val ≤ m ∧ m < pref (j.val + 1) := by
    intro n
    induction n with
    | zero =>
        intro _ m hm
        rw [hpref0] at hm
        omega
    | succ n ih =>
        intro hn m hm
        rcases lt_or_ge m (pref n) with hlt | hge
        · obtain ⟨j, hjn, hlo, hhi⟩ := ih (by omega) m hlt
          exact ⟨j, by omega, hlo, hhi⟩
        · exact ⟨⟨n, by omega⟩, Nat.lt_succ_self n, hge, hm⟩

  have hPrefUniq : ∀ (m : ℕ) (j₁ j₂ : Fin C₂_sub.length),
      pref j₁.val ≤ m → m < pref (j₁.val + 1) →
      pref j₂.val ≤ m → m < pref (j₂.val + 1) → j₁ = j₂ := by
    intro m j₁ j₂ hlo1 hhi1 hlo2 hhi2
    by_contra hne
    have hval_ne : j₁.val ≠ j₂.val := fun hv => hne (Fin.ext hv)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have := hpref_mono (by omega : j₁.val + 1 ≤ j₂.val); omega
    · have := hpref_mono (by omega : j₂.val + 1 ≤ j₁.val); omega

  have hExIdx : ∀ k : Fin M₀,
      ∃ j : Fin C₂_sub.length, pref j.val ≤ k.val ∧ k.val < pref (j.val + 1) := by
    intro k
    obtain ⟨j, _, hlo, hhi⟩ := hPrefCover C₂_sub.length le_rfl k.val k.isLt
    exact ⟨j, hlo, hhi⟩

  let idx_base : Fin M₀ → Fin C₂_sub.length := fun k => Classical.choose (hExIdx k)
  have hIdxSpec : ∀ k : Fin M₀,
      pref (idx_base k).val ≤ k.val ∧ k.val < pref ((idx_base k).val + 1) :=
    fun k => Classical.choose_spec (hExIdx k)
  have hIdx_iff : ∀ (k : Fin M₀) (j : Fin C₂_sub.length),
      idx_base k = j ↔ pref j.val ≤ k.val ∧ k.val < pref (j.val + 1) := by
    intro k j
    constructor
    · rintro rfl; exact hIdxSpec k
    · rintro ⟨hlo, hhi⟩
      exact hPrefUniq k.val (idx_base k) j (hIdxSpec k).1 (hIdxSpec k).2 hlo hhi

  let local_idx : Fin M₀ → ℕ := fun k => k.val - pref (idx_base k).val
  have hLocalLt : ∀ k : Fin M₀, local_idx k < (Δ_fan (idx_base k)).length := by
    intro k
    obtain ⟨hlo, hhi⟩ := hIdxSpec k
    have hstep := hpref_step (idx_base k)
    dsimp [local_idx]
    omega
  have hk_decomp : ∀ k : Fin M₀, k.val = pref (idx_base k).val + local_idx k := by
    intro k
    have hlo := (hIdxSpec k).1
    dsimp [local_idx]
    omega

  let u_base : Fin M₀ → ℝ × ℝ := fun k => C₂_sub[(idx_base k).val]'(idx_base k).isLt
  let v_out : Fin M₀ → ℝ × ℝ := fun k =>
    (v_fan (idx_base k))[local_idx k]'(by rw [hlen_v]; exact hLocalLt k)
  let Δ_ring : Fin M₀ → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun k =>
    (Δ_fan (idx_base k))[local_idx k]'(hLocalLt k)

  have hStepLaws : ∀ k : Fin M₀,
      let kp1 : Fin M₀ := ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      (u_base k = u_base kp1 ∧ v_out k ≠ v_out kp1 ∧
        tri2Verts (Δ_ring k) = {u_base k, v_out k, v_out kp1} ∧
        0 < det2D (v_out k - u_base k) (v_out kp1 - u_base k)) ∨
      (v_out k = v_out kp1 ∧ u_base k ≠ u_base kp1 ∧
        (idx_base kp1).val = ((idx_base k).val + 1) % C₂_sub.length ∧
        tri2Verts (Δ_ring k) = {u_base k, u_base kp1, v_out k} ∧
        0 < det2D (v_out k - u_base k) (u_base kp1 - u_base k)) := by
    intro k
    let kp1 : Fin M₀ := ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
    let j : Fin C₂_sub.length := idx_base k
    let s : ℕ := local_idx k
    have hs_lt : s < (Δ_fan j).length := hLocalLt k
    have hk_eq : k.val = pref j.val + s := hk_decomp k
    by_cases hs1 : s + 1 < (Δ_fan j).length
    · left
      have hk1_lt : k.val + 1 < M₀ := by
        have hstep := hpref_step j
        have hle := hpref_mono (by omega : j.val + 1 ≤ C₂_sub.length)
        omega
      have hkp1_val : kp1.val = pref j.val + (s + 1) := by
        dsimp [kp1]
        rw [Nat.mod_eq_of_lt hk1_lt]
        omega
      have hIdx_kp1 : idx_base kp1 = j := by
        refine (hIdx_iff kp1 j).mpr ⟨by omega, ?_⟩
        have hstep := hpref_step j
        omega
      have hLoc_kp1 : local_idx kp1 = s + 1 := by
        dsimp [local_idx]
        rw [hIdx_kp1, hkp1_val]
        omega
      have hu_eq : u_base k = u_base kp1 := by
        dsimp [u_base]
        simp [hIdx_kp1, j]
      have hv_kp1 : v_out kp1 = (v_fan j)[s + 1]'(by rw [hlen_v]; exact hs1) :=
        hGetFanV (idx_base kp1) j (local_idx kp1) (s + 1) _ _ hIdx_kp1 hLoc_kp1
      have hv_k_def : v_out k = (v_fan j)[s]'(by rw [hlen_v]; exact hs_lt) := rfl
      have hΔ_k_def : Δ_ring k = (Δ_fan j)[s]'hs_lt := rfl
      have hu_k_def : u_base k = C₂_sub[j.val]'j.isLt := rfl
      obtain ⟨hv_ne, hV_s, hD_s⟩ :=
        (hFanSpec j).2.2.2.2.2.2.1 s hs1 (by rw [hlen_v]; exact hs_lt) (by rw [hlen_v]; exact hs1)
      refine ⟨hu_eq, ?_, ?_, ?_⟩
      · change v_out k ≠ v_out kp1
        rw [hv_k_def, hv_kp1]
        exact hv_ne
      · change tri2Verts (Δ_ring k) = {u_base k, v_out k, v_out kp1}
        rw [hΔ_k_def, hu_k_def, hv_k_def, hv_kp1]
        exact hV_s
      · change 0 < det2D (v_out k - u_base k) (v_out kp1 - u_base k)
        rw [hu_k_def, hv_k_def, hv_kp1]
        exact hD_s
    · right
      have hs_eq : s = (Δ_fan j).length - 1 := by omega
      have hk1_eq : k.val + 1 = pref (j.val + 1) := by
        have hstep := hpref_step j
        omega
      have hkp1_idx_loc : idx_base kp1 = jp1 j ∧ local_idx kp1 = 0 := by
        by_cases hj1 : j.val + 1 < C₂_sub.length
        · have hk1_lt : pref (j.val + 1) < M₀ := by
            have h1 := hpref_strict ⟨j.val + 1, hj1⟩
            have h2 := hpref_mono (by omega : (j.val + 1) + 1 ≤ C₂_sub.length)
            dsimp only at h1
            omega
          have hkp1_val : kp1.val = pref (j.val + 1) := by
            dsimp [kp1]; rw [hk1_eq, Nat.mod_eq_of_lt hk1_lt]
          have hjp1_val : (jp1 j).val = j.val + 1 := by
            dsimp [jp1]; exact Nat.mod_eq_of_lt hj1
          have hIdx : idx_base kp1 = jp1 j := by
            refine (hIdx_iff kp1 (jp1 j)).mpr ?_
            rw [hkp1_val, hjp1_val]
            exact ⟨le_rfl, by simpa [hjp1_val] using hpref_strict (jp1 j)⟩
          refine ⟨hIdx, ?_⟩
          dsimp [local_idx]
          rw [hIdx, hkp1_val, hjp1_val, Nat.sub_self]
        · have hj_last : j.val + 1 = C₂_sub.length := by omega
          have hkp1_val : kp1.val = 0 := by
            dsimp [kp1]; rw [hk1_eq, hj_last, ← hM0_def, Nat.mod_self]
          have hjp1_val : (jp1 j).val = 0 := by
            dsimp [jp1]; rw [hj_last, Nat.mod_self]
          have hIdx : idx_base kp1 = jp1 j := by
            refine (hIdx_iff kp1 (jp1 j)).mpr ?_
            rw [hkp1_val, hjp1_val, hpref0]
            exact ⟨le_rfl, by simpa [hjp1_val, hpref0] using hpref_strict (jp1 j)⟩
          refine ⟨hIdx, ?_⟩
          dsimp [local_idx]
          rw [hIdx, hkp1_val, hjp1_val, hpref0]
      obtain ⟨hIdx_kp1, hLoc_kp1⟩ := hkp1_idx_loc
      have hlen_pos_j : 0 < (Δ_fan j).length := hlen_ge1 j
      obtain ⟨hv_last, hΔ_last⟩ := (hFanSpec j).2.2.2.2.2.2.2.1
        (Nat.sub_lt hlen_pos_j Nat.zero_lt_one)
        (by rw [hlen_v]; exact Nat.sub_lt hlen_pos_j Nat.zero_lt_one)
      have hv_k : v_out k = v_edge j :=
        (hGetFanV j j s ((Δ_fan j).length - 1) _ _ rfl hs_eq).trans hv_last
      have hΔ_k : Δ_ring k = Δ_edge j :=
        (hGetFanΔ j j s ((Δ_fan j).length - 1) _ _ rfl hs_eq).trans hΔ_last
      have hv_kp1 : v_out kp1 = v_edge j := by
        have h0_bound : 0 < (v_fan (jp1 j)).length := by
          rw [hlen_v]; exact hlen_ge1 (jp1 j)
        have h0_eq : (v_fan (jp1 j))[0]'h0_bound = v_edge j :=
          ((hFanSpec (jp1 j)).2.2.2.2.2.1 h0_bound).trans (congrArg v_edge (h_jm1_jp1 j))
        exact (hGetFanV (idx_base kp1) (jp1 j) (local_idx kp1) 0 _ _ hIdx_kp1 hLoc_kp1).trans h0_eq
      have hu_kp1 : u_base kp1 = C₂_sub[(jp1 j).val]'(jp1 j).isLt := by
        dsimp [u_base]
        simp [hIdx_kp1]
      have hu_ne : u_base k ≠ u_base kp1 := by
        rw [hu_kp1]
        dsimp [u_base, j]
        exact fun h => h_jp1_ne j (hInj_sub h).symm
      refine ⟨hv_k.trans hv_kp1.symm, hu_ne, ?_, ?_, ?_⟩
      · rw [hIdx_kp1]
      · change tri2Verts (Δ_ring k) = {u_base k, u_base kp1, v_out k}
        rw [hΔ_k, hv_k, hu_kp1]
        exact (hEdgeSpec j).2.2.1
      · change 0 < det2D (v_out k - u_base k) (u_base kp1 - u_base k)
        rw [hv_k, hu_kp1]
        exact (hEdgeSpec j).2.2.2.1

  have hUniqueOwner : ∀ Δ ∈ T₀, ∀ j₁ j₂ : Fin C₂_sub.length,
      Δ ∈ Δ_fan j₁ → Δ ∈ Δ_fan j₂ → j₁ = j₂ := by
    intro Δ hΔ_T0 j₁ j₂ h1 h2
    obtain ⟨hu1, hne1⟩ := ((hFanSpec j₁).2.2.2.2.2.2.2.2 Δ hΔ_T0).mp h1
    obtain ⟨hu2, hne2⟩ := ((hFanSpec j₂).2.2.2.2.2.2.2.2 Δ hΔ_T0).mp h2
    rcases hDich_cases Δ hΔ_T0 ⟨C₂_sub[j₁.val]'j₁.isLt, hu1, hSub_mem_C2 j₁⟩ with
      ⟨j₀, v₁, v₂, hv₁, hv₂, _, hV, _⟩ | ⟨j₀, v, hv, hV, _⟩
    · have hj1_eq : j₁ = j₀ := by
        rw [hV] at hu1
        rcases hu1 with h0 | h_v1 | h_v2
        · exact hInj_sub h0
        · exfalso; exact hv₁.2 (h_v1 ▸ hSub_mem_C2 j₁)
        · exfalso; exact hv₂.2 (h_v2 ▸ hSub_mem_C2 j₁)
      have hj2_eq : j₂ = j₀ := by
        rw [hV] at hu2
        rcases hu2 with h0 | h_v1 | h_v2
        · exact hInj_sub h0
        · exfalso; exact hv₁.2 (h_v1 ▸ hSub_mem_C2 j₂)
        · exfalso; exact hv₂.2 (h_v2 ▸ hSub_mem_C2 j₂)
      exact hj1_eq.trans hj2_eq.symm
    · have hΔ_eq : Δ = Δ_edge j₀ := by
        refine ((hEdgeSpec j₀).2.2.2.2 Δ hΔ_T0).mp ?_
        rw [hV]; intro x hx; rcases hx with rfl | rfl <;> simp [jp1]
      have hj1_eq : j₁ = j₀ := by
        rw [hV] at hu1
        rcases hu1 with h0 | h_jp | h_v
        · exact hInj_sub h0
        · exfalso
          have hjp : j₁ = jp1 j₀ := hInj_sub h_jp
          have hjm : jm1 j₁ = j₀ := by rw [hjp, h_jm1_jp1]
          exact hne1 (hΔ_eq.trans (congrArg Δ_edge hjm.symm))
        · exfalso; exact hv.2 (h_v ▸ hSub_mem_C2 j₁)
      have hj2_eq : j₂ = j₀ := by
        rw [hV] at hu2
        rcases hu2 with h0 | h_jp | h_v
        · exact hInj_sub h0
        · exfalso
          have hjp : j₂ = jp1 j₀ := hInj_sub h_jp
          have hjm : jm1 j₂ = j₀ := by rw [hjp, h_jm1_jp1]
          exact hne2 (hΔ_eq.trans (congrArg Δ_edge hjm.symm))
        · exfalso; exact hv.2 (h_v ▸ hSub_mem_C2 j₂)
      exact hj1_eq.trans hj2_eq.symm

  refine ⟨M₀, idx_base, first_ring, last_ring, u_base, v_out, Δ_ring,
    hM0_ge3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · 
    intro k₁ k₂ hk12
    dsimp only
    have hk_le : k₁.val ≤ k₂.val := hk12
    by_contra hlt
    have hsep := hpref_mono (by omega : (idx_base k₂).val + 1 ≤ (idx_base k₁).val)
    have h1 := (hIdxSpec k₁).1
    have h2 := (hIdxSpec k₂).2
    omega
  · 
    intro j
    refine ⟨?_, ?_⟩
    · dsimp [first_ring, last_ring]
      have := hpref_strict j
      omega
    · intro k
      rw [hIdx_iff k j]
      dsimp [first_ring, last_ring]
      have := hpref_strict j
      omega
  · 
    intro _
    exact hpref0
  · 
    intro j hj1
    dsimp [first_ring, last_ring]
    have := hpref_strict j
    omega
  · 
    intro hL
    dsimp [last_ring]
    have h1 := hpref_strict ⟨C₂_sub.length - 1, Nat.sub_lt hL Nat.zero_lt_one⟩
    dsimp only at h1
    rw [show C₂_sub.length - 1 + 1 = C₂_sub.length by omega] at h1 ⊢
    omega
  · 
    intro k₁ k₂ hEq
    have hΔ1_T0 : Δ_ring k₁ ∈ T₀ :=
      (hFanSpec (idx_base k₁)).2.2.2.2.1 _ (List.getElem_mem _)
    have hMem1 : Δ_ring k₁ ∈ Δ_fan (idx_base k₁) := List.getElem_mem _
    have hMem2 : Δ_ring k₁ ∈ Δ_fan (idx_base k₂) := hEq ▸ List.getElem_mem _
    have hj_eq : idx_base k₁ = idx_base k₂ :=
      hUniqueOwner (Δ_ring k₁) hΔ1_T0 (idx_base k₁) (idx_base k₂) hMem1 hMem2
    have hLoc_eq : local_idx k₁ = local_idx k₂ := by
      have hk₂_lt1 : local_idx k₂ < (Δ_fan (idx_base k₁)).length := by
        rw [hj_eq]; exact hLocalLt k₂
      have hEq_same :
          (Δ_fan (idx_base k₁))[local_idx k₁]'(hLocalLt k₁) =
            (Δ_fan (idx_base k₁))[local_idx k₂]'hk₂_lt1 :=
        hEq.trans (hGetFanΔ (idx_base k₂) (idx_base k₁) (local_idx k₂) (local_idx k₂)
          (hLocalLt k₂) hk₂_lt1 hj_eq.symm rfl)
      exact ((hFanSpec (idx_base k₁)).2.2.1.getElem_inj_iff).mp hEq_same
    ext
    rw [hk_decomp k₁, hk_decomp k₂, hj_eq, hLoc_eq]
  · 
    intro k
    let km1 : Fin M₀ := ⟨(k.val + M₀ - 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
    let kp1 : Fin M₀ := ⟨(k.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
    have hkp1_km1 : (⟨(km1.val + 1) % M₀, Nat.mod_lt _ (Nat.zero_lt_of_lt km1.isLt)⟩ : Fin M₀) = k := by
      ext
      dsimp [km1]
      by_cases hk0 : k.val = 0
      · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : M₀ - 1 < M₀),
            show M₀ - 1 + 1 = M₀ by omega, Nat.mod_self]
      · rw [show k.val + M₀ - 1 = (k.val - 1) + M₀ by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : k.val - 1 < M₀),
            show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt k.isLt]
    have hv_mem : v_out k ∈ B_col2 \ polyEdgeSet2D C₂ :=
      (hFanSpec (idx_base k)).2.2.2.1 _ (List.getElem_mem _)
    have hΔ_mem : Δ_ring k ∈ T₀ :=
      (hFanSpec (idx_base k)).2.2.2.2.1 _ (List.getElem_mem _)
    have hOri_k := hStepLaws k
    have hSub_k : ({u_base k, v_out k} : Set (ℝ × ℝ)) ⊆ tri2Verts (Δ_ring k) := by
      rcases hOri_k with ⟨_, _, hV, _⟩ | ⟨_, _, _, hV, _⟩
      · rw [hV]; intro x hx; rcases hx with rfl | rfl <;> simp
      · rw [hV]; intro x hx; rcases hx with rfl | rfl <;> simp
    have hSub_km1 : ({u_base k, v_out k} : Set (ℝ × ℝ)) ⊆ tri2Verts (Δ_ring km1) := by
      have hOri_km1 := hStepLaws km1
      dsimp only at hOri_km1
      rw [hkp1_km1] at hOri_km1
      rcases hOri_km1 with ⟨hu_eq, _, hV, _⟩ | ⟨hv_eq, _, _, hV, _⟩
      · rw [hV, hu_eq]; intro x hx; rcases hx with rfl | rfl <;> simp
      · rw [hV, hv_eq]; intro x hx; rcases hx with rfl | rfl <;> simp
    exact ⟨rfl, hv_mem, hΔ_mem, hSub_km1, hSub_k, hOri_k⟩
  · 
    intro Δ hΔ_T0
    constructor
    · intro hTouch
      have hInSomeFan : ∃ j₀ : Fin C₂_sub.length, Δ ∈ Δ_fan j₀ := by
        rcases hDich_cases Δ hΔ_T0 hTouch with
          ⟨j₀, v₁, v₂, hv₁, hv₂, _, hV, _⟩ | ⟨j₀, v, hv, hV, _⟩
        · refine ⟨j₀, ((hFanSpec j₀).2.2.2.2.2.2.2.2 Δ hΔ_T0).mpr ⟨?_, ?_⟩⟩
          · rw [hV]; simp
          · intro hEq
            have hmem_prev : C₂_sub[(jm1 j₀).val]'(jm1 j₀).isLt ∈ tri2Verts Δ := by
              rw [hEq, (hEdgeSpec (jm1 j₀)).2.2.1]; simp
            rw [hV] at hmem_prev
            rcases hmem_prev with h0 | h1 | h2
            · exact h_jm1_ne j₀ (hInj_sub h0)
            · exact hv₁.2 (h1 ▸ hSub_mem_C2 (jm1 j₀))
            · exact hv₂.2 (h2 ▸ hSub_mem_C2 (jm1 j₀))
        · refine ⟨j₀, ((hFanSpec j₀).2.2.2.2.2.2.2.2 Δ hΔ_T0).mpr ⟨?_, ?_⟩⟩
          · rw [hV]; simp
          · intro hEq
            have hmem_prev : C₂_sub[(jm1 j₀).val]'(jm1 j₀).isLt ∈ tri2Verts Δ := by
              rw [hEq, (hEdgeSpec (jm1 j₀)).2.2.1]; simp
            rw [hV] at hmem_prev
            rcases hmem_prev with h0 | h1 | h2
            · exact h_jm1_ne j₀ (hInj_sub h0)
            · exact h_jm1_ne_jp1 j₀ (hInj_sub h1)
            · exact hv.2 (h2 ▸ hSub_mem_C2 (jm1 j₀))
      obtain ⟨j₀, hj₀_mem⟩ := hInSomeFan
      obtain ⟨s, hs_lt, rfl⟩ := List.mem_iff_getElem.mp hj₀_mem
      have hk_lt : pref j₀.val + s < M₀ := by
        have h1 := hpref_step j₀
        have h2 := hpref_mono (by omega : j₀.val + 1 ≤ C₂_sub.length)
        omega
      let k : Fin M₀ := ⟨pref j₀.val + s, hk_lt⟩
      have hIdx_k : idx_base k = j₀ := by
        refine (hIdx_iff k j₀).mpr ⟨by dsimp [k]; omega, ?_⟩
        have h1 := hpref_step j₀
        dsimp [k]
        omega
      have hLoc_k : local_idx k = s := by
        dsimp [local_idx, k]; rw [hIdx_k]; omega
      exact ⟨k, (hGetFanΔ (idx_base k) j₀ (local_idx k) s (hLocalLt k) hs_lt hIdx_k hLoc_k).symm⟩
    · rintro ⟨k, rfl⟩
      refine ⟨u_base k, ?_, hSub_mem_C2 (idx_base k)⟩
      rcases hStepLaws k with ⟨_, _, hV, _⟩ | ⟨_, _, _, hV, _⟩
      · rw [hV]; simp
      · rw [hV]; simp

