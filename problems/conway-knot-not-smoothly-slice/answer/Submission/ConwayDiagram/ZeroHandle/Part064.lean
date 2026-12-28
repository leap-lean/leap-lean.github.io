import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part063

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem pbtc_star_cone_paste_top_homeo_and_bdry : ∀ (N : ℕ) (v₀ : Fin N) (X_plus D₀ : Set (Fin N → ℝ))
      (φ_plus : (Fin N → ℝ) → R3) (ψ_plus : R3 → (Fin N → ℝ))
      (F_pyr F_pyr_inv : R3 → R3),
      let H_plus := {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}
      let X_full := (pbtcLiftZero '' X_plus) ∪ pbtcStarConeSet D₀
      let φ_full := pbtcHCP_StarPastePhi F_pyr_inv φ_plus
      let ψ_full := pbtcHCP_StarPastePsi F_pyr ψ_plus
      IsCompact D₀ →
      D₀ ⊆ X_plus →
      ContinuousOn ψ_plus H_plus →
      Set.MapsTo φ_plus X_plus H_plus →
      Set.MapsTo ψ_plus H_plus X_plus →
      (∀ w ∈ X_plus, ψ_plus (φ_plus w) = w) →
      (∀ x ∈ H_plus, φ_plus (ψ_plus x) = x) →
      φ_plus (Pi.single v₀ 1) = 0 →
      φ_plus '' D₀ = {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} →
      φ_plus '' {w ∈ X_plus | w v₀ = 0} = {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2} →
      Continuous F_pyr →
      Set.MapsTo F_pyr pbtcHCP_HalfCubeMinusSet pbtcHCP_PyrMinusSet →
      Set.MapsTo F_pyr_inv pbtcHCP_PyrMinusSet pbtcHCP_HalfCubeMinusSet →
      (∀ x ∈ pbtcHCP_HalfCubeMinusSet, F_pyr_inv (F_pyr x) = x) →
      (∀ y ∈ pbtcHCP_PyrMinusSet, F_pyr (F_pyr_inv y) = y) →
      (∀ x : R3, x 2 = 0 → F_pyr x = x ∧ F_pyr_inv x = x) →
      F_pyr_inv (BraidClosure.mkR3 0 0 (-1)) = BraidClosure.mkR3 0 0 (-1) →
      (∀ x : R3, x 2 < 0 → (F_pyr x) 2 < 0) →
      (∀ x ∈ pbtcHCP_HalfCubeMinusSet,
        x ∈ closedCube3 1 \ openCube3 1 ↔
          max (|(F_pyr x) 0|) (|(F_pyr x) 1|) = 1 + (F_pyr x) 2) →
      ContinuousOn φ_full X_full ∧
      ContinuousOn ψ_full (closedCube3 1) ∧
      Set.MapsTo φ_full X_full (closedCube3 1) ∧
      Set.MapsTo ψ_full (closedCube3 1) X_full ∧
      (∀ w ∈ X_full, ψ_full (φ_full w) = w) ∧
      (∀ x ∈ closedCube3 1, φ_full (ψ_full x) = x) ∧
      φ_full (Pi.single (Fin.castSucc v₀) 1) = 0 ∧
      φ_full '' {w ∈ X_full | w (Fin.castSucc v₀) = 0} = closedCube3 1 \ openCube3 1 ∧
      (∀ w ∈ X_plus, φ_full (pbtcLiftZero w) = φ_plus w) ∧
      (∀ (c₀ c₁ c₂ : Fin N),
        zhSimplexCarrier N {c₀, c₁, c₂} ⊆ D₀ →
        ∀ u ∈ stdTetSet3,
          φ_full (zhStdTetEmbed (N + 1)
            (Fin.last N, Fin.castSucc c₀, Fin.castSucc c₁, Fin.castSucc c₂) u) =
            F_pyr_inv (pbtcHCP_ConeRayMap φ_plus c₀ c₁ c₂ u)) :=
by
  intro N v₀ X_plus D₀ φ_plus ψ_plus F_pyr F_pyr_inv H_plus X_full φ_full ψ_full
    hComp_D0 hSub_D0 hCont_ψp hMaps_φp hMaps_ψp hLeft_p hRight_p hZero_p hImgD0_p hImgLink_p
    hCont_Fpyr hMaps_Fpyr hMaps_FpyrInv hLeft_Fpyr hRight_Fpyr hFixZ0_Fpyr hApex_FpyrInv
    hNeg_Fpyr hBdry_Fpyr
  let e_last : Fin (N + 1) → ℝ := Pi.single (Fin.last N) (1 : ℝ)
  let a_bot : R3 := BraidClosure.mkR3 0 0 (-1)
  have hMk_eta : ∀ x : R3, BraidClosure.mkR3 (x 0) (x 1) (x 2) = x := by
    intro x; ext i; fin_cases i <;> rfl
  have hMk_eta0 : ∀ x : R3, x 2 = 0 → BraidClosure.mkR3 (x 0) (x 1) 0 = x := by
    intro x hx2; rw [← hx2]; exact hMk_eta x

  
  have hSingleNe : ∀ {m : ℕ} {c i : Fin m}, i ≠ c → (Pi.single c (1 : ℝ) : Fin m → ℝ) i = 0 :=
    fun h => Pi.single_eq_of_ne (M := fun _ => ℝ) h (1 : ℝ)
  have hLift_last : ∀ u : Fin N → ℝ, (pbtcLiftZero u) (Fin.last N) = 0 := by
    intro u
    dsimp only [pbtcLiftZero, Fin.val_last]
    exact dif_neg (lt_irrefl N)
  have hLift_cast : ∀ (u : Fin N → ℝ) (i : Fin N), (pbtcLiftZero u) (Fin.castSucc i) = u i := by
    intro u i
    dsimp only [pbtcLiftZero, Fin.val_castSucc]
    rw [dif_pos i.isLt]
  have hLift_drop : ∀ u : Fin N → ℝ, (fun i : Fin N => (pbtcLiftZero u) (Fin.castSucc i)) = u :=
    fun u => funext (hLift_cast u)
  have hLiftAdd : ∀ a b : Fin N → ℝ,
      pbtcLiftZero (a + b) = pbtcLiftZero a + pbtcLiftZero b := by
    intro a b
    ext i
    dsimp only [pbtcLiftZero, Pi.add_apply]
    split_ifs <;> ring
  have hLiftSmul : ∀ (r : ℝ) (a : Fin N → ℝ),
      pbtcLiftZero (r • a) = r • pbtcLiftZero a := by
    intro r a
    ext i
    dsimp only [pbtcLiftZero, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have hLiftSingle : ∀ c : Fin N,
      pbtcLiftZero (Pi.single c (1 : ℝ)) = Pi.single (Fin.castSucc c) (1 : ℝ) := by
    intro c
    ext i
    dsimp only [pbtcLiftZero]
    by_cases hi : i.val < N
    · rw [dif_pos hi]
      by_cases hc : (⟨i.val, hi⟩ : Fin N) = c
      · have hval : i.val = c.val := congrArg Fin.val hc
        have hic : i = Fin.castSucc c := Fin.ext hval
        rw [hc, hic, Pi.single_eq_same, Pi.single_eq_same]
      · have hic : i ≠ Fin.castSucc c := by
          intro hEq
          have hval : i.val = c.val := congrArg Fin.val hEq
          exact hc (Fin.ext hval)
        rw [hSingleNe hc, hSingleNe hic]
    · rw [dif_neg hi]
      have hic : i ≠ Fin.castSucc c := by
        intro hEq
        exact hi (hEq ▸ c.isLt)
      rw [hSingleNe hic]
  have hCont_lift : Continuous (@pbtcLiftZero N) := by
    refine continuous_pi fun i => ?_
    dsimp only [pbtcLiftZero]
    by_cases hi : i.val < N
    · simpa only [dif_pos hi] using continuous_apply (⟨i.val, hi⟩ : Fin N)
    · simpa only [dif_neg hi] using continuous_const

  have hPhi_lift : ∀ u : Fin N → ℝ, φ_full (pbtcLiftZero u) = φ_plus u := by
    intro u
    dsimp only [φ_full, pbtcHCP_StarPastePhi]
    rw [if_pos (by rw [hLift_last u]), hLift_drop u]
  have hC9 : ∀ w ∈ X_plus, φ_full (pbtcLiftZero w) = φ_plus w :=
    fun w _ => hPhi_lift w
  have hC7 : φ_full (Pi.single (Fin.castSucc v₀) 1) = 0 := by
    rw [← hLiftSingle v₀, hPhi_lift]
    exact hZero_p

  have hZero_in_Z0 : (0 : R3) ∈ {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} := by
    refine ⟨fun i => ?_, rfl⟩
    change |(0 : ℝ)| ≤ 1
    norm_num
  have hD0_ne : D₀.Nonempty := by
    rw [← hImgD0_p] at hZero_in_Z0
    rcases hZero_in_Z0 with ⟨z, hz, _⟩
    exact ⟨z, hz⟩
  obtain ⟨z_base, hz_base⟩ := hD0_ne
  have hD0_φ : ∀ z ∈ D₀, φ_plus z ∈ closedCube3 1 ∧ (φ_plus z) 2 = 0 := by
    intro z hz
    have hmem : φ_plus z ∈ φ_plus '' D₀ := Set.mem_image_of_mem φ_plus hz
    rwa [hImgD0_p] at hmem
  have hPsi_D0 : ∀ q : R3, q ∈ closedCube3 1 → q 2 = 0 → ψ_plus q ∈ D₀ := by
    intro q hq1 hq2
    have hq_mem : q ∈ φ_plus '' D₀ := by
      rw [hImgD0_p]
      exact ⟨hq1, hq2⟩
    rcases hq_mem with ⟨z, hz, rfl⟩
    rwa [hLeft_p z (hSub_D0 hz)]

  
  have hElast_last : e_last (Fin.last N) = 1 :=
    Pi.single_eq_same (M := fun _ => ℝ) (Fin.last N) (1 : ℝ)
  have hElast_cast : ∀ i : Fin N, e_last (Fin.castSucc i) = 0 :=
    fun i => hSingleNe (Fin.castSucc_ne_last i)
  have hCone_last : ∀ (s : ℝ) (z : Fin N → ℝ),
      ((1 - s) • e_last + s • pbtcLiftZero z) (Fin.last N) = 1 - s := by
    intro s z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hElast_last, hLift_last]
    ring
  have hCone_cast : ∀ (s : ℝ) (z : Fin N → ℝ) (i : Fin N),
      ((1 - s) • e_last + s • pbtcLiftZero z) (Fin.castSucc i) = s * z i := by
    intro s z i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hElast_cast, hLift_cast]
    ring
  have hCone_drop : ∀ (s : ℝ) (z : Fin N → ℝ),
      (fun i : Fin N => ((1 - s) • e_last + s • pbtcLiftZero z) (Fin.castSucc i)) = s • z := by
    intro s z
    ext i
    exact hCone_cast s z i

  have hConeFormula : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ D₀,
      let p := φ_plus z
      let y := BraidClosure.mkR3 (s * p 0) (s * p 1) (s - 1)
      y ∈ pbtcHCP_PyrMinusSet ∧
      φ_full ((1 - s) • e_last + s • pbtcLiftZero z) = F_pyr_inv y := by
    intro s hs z hz
    rcases hs with ⟨hs0, hs1⟩
    rcases hD0_φ z hz with ⟨hp_cube, hp2⟩
    dsimp only
    set p := φ_plus z
    set y := BraidClosure.mkR3 (s * p 0) (s * p 1) (s - 1)
    have hy_pyr : y ∈ pbtcHCP_PyrMinusSet := by
      refine ⟨by change -1 ≤ s - 1; linarith, by change s - 1 ≤ 0; linarith, ?_⟩
      change max (|s * p 0|) (|s * p 1|) ≤ 1 + (s - 1)
      have h0 : |s * p 0| ≤ s := by
        rw [abs_mul, abs_of_nonneg hs0]
        calc s * |p 0| ≤ s * 1 := mul_le_mul_of_nonneg_left (hp_cube 0) hs0
          _ = s := mul_one s
      have h1 : |s * p 1| ≤ s := by
        rw [abs_mul, abs_of_nonneg hs0]
        calc s * |p 1| ≤ s * 1 := mul_le_mul_of_nonneg_left (hp_cube 1) hs0
          _ = s := mul_one s
      linarith [max_le h0 h1]
    refine ⟨hy_pyr, ?_⟩
    dsimp only [φ_full, pbtcHCP_StarPastePhi]
    rw [hCone_last s z, hCone_drop s z]
    rcases eq_or_lt_of_le hs1 with rfl | hs_lt1
    · rw [if_pos (by norm_num), one_smul]
      have hy_eq : y = p := by
        dsimp only [y]
        rw [one_mul, one_mul, sub_self]
        exact hMk_eta0 p hp2
      rw [hy_eq, (hFixZ0_Fpyr p hp2).2]
    · rcases eq_or_lt_of_le hs0 with hs0_eq | hs_pos
      · subst hs0_eq
        rw [sub_zero, if_neg (by norm_num), if_pos le_rfl]
        have hy_eq : y = a_bot := by
          dsimp only [y, a_bot]
          rw [zero_mul, zero_mul, zero_sub]
        rw [hy_eq, hApex_FpyrInv]
      · rw [if_neg (by linarith), if_neg (by linarith)]
        have h1s : 1 - (1 - s) = s := by ring
        rw [h1s, inv_smul_smul₀ (ne_of_gt hs_pos)]

  have hPhi_elast : φ_full e_last = a_bot := by
    have hEq : e_last = (1 - (0 : ℝ)) • e_last + (0 : ℝ) • pbtcLiftZero z_base := by simp
    rw [hEq, (hConeFormula 0 ⟨le_rfl, zero_le_one⟩ z_base hz_base).2]
    simp only [zero_mul, zero_sub]
    exact hApex_FpyrInv

  have hC3 : Set.MapsTo φ_full X_full (closedCube3 1) := by
    rintro w (⟨u, hu, rfl⟩ | ⟨s, hs, z, hz, rfl⟩)
    · rw [hPhi_lift u]
      exact (hMaps_φp hu).1
    · rcases hConeFormula s hs z hz with ⟨hy_pyr, hφ_eq⟩
      rw [hφ_eq]
      exact (hMaps_FpyrInv hy_pyr).1

  have hLeft_lift : ∀ u ∈ X_plus, ψ_full (φ_full (pbtcLiftZero u)) = pbtcLiftZero u := by
    intro u hu
    rw [hPhi_lift u]
    have hx_plus : φ_plus u ∈ H_plus := hMaps_φp hu
    dsimp only [ψ_full, pbtcHCP_StarPastePsi]
    rw [if_pos hx_plus.2, hLeft_p u hu]

  have hC5 : ∀ w ∈ X_full, ψ_full (φ_full w) = w := by
    rintro w (⟨u, hu, rfl⟩ | ⟨s, hs, z, hz, rfl⟩)
    · exact hLeft_lift u hu
    · change ψ_full (φ_full ((1 - s) • e_last + s • pbtcLiftZero z)) =
        (1 - s) • e_last + s • pbtcLiftZero z
      rcases eq_or_lt_of_le hs.2 with rfl | hs_lt1
      · simp only [sub_self, zero_smul, zero_add, one_smul]
        exact hLeft_lift z (hSub_D0 hz)
      · rcases hConeFormula s hs z hz with ⟨hy_pyr, hφ_eq⟩
        set p := φ_plus z
        set y := BraidClosure.mkR3 (s * p 0) (s * p 1) (s - 1)
        set x := F_pyr_inv y
        rw [hφ_eq]
        have hx_minus : x ∈ pbtcHCP_HalfCubeMinusSet := hMaps_FpyrInv hy_pyr
        have hFx : F_pyr x = y := hRight_Fpyr y hy_pyr
        have hx2_not_nonneg : ¬ (0 ≤ x 2) := by
          intro hx2_nonneg
          have hx2_zero : x 2 = 0 := le_antisymm hx_minus.2 hx2_nonneg
          have hFx_id : F_pyr x = x := (hFixZ0_Fpyr x hx2_zero).1
          have hy2_zero : y 2 = 0 := by rw [← hFx, hFx_id, hx2_zero]
          have hy2_val : y 2 = s - 1 := rfl
          linarith
        dsimp only [ψ_full, pbtcHCP_StarPastePsi]
        rw [if_neg hx2_not_nonneg, hFx]
        dsimp only [pbtcHCP_PyrConePsi]
        rcases eq_or_lt_of_le hs.1 with hs0_eq | hs_pos
        · subst hs0_eq
          rw [if_pos (by change (0 : ℝ) - 1 ≤ -1; norm_num)]
          simp [e_last]
        · rw [if_neg (by change ¬ (s - 1 ≤ -1); linarith)]
          have hs_ne : s ≠ 0 := ne_of_gt hs_pos
          have hy2_neg : -y 2 = 1 - s := by change -(s - 1) = 1 - s; ring
          have hy2_one : 1 + y 2 = s := by change 1 + (s - 1) = s; ring
          have hdiv0 : y 0 / (1 + y 2) = p 0 := by
            rw [hy2_one]
            exact mul_div_cancel_left₀ (p 0) hs_ne
          have hdiv1 : y 1 / (1 + y 2) = p 1 := by
            rw [hy2_one]
            exact mul_div_cancel_left₀ (p 1) hs_ne
          rw [hdiv0, hdiv1, hy2_neg, hy2_one, hMk_eta0 p (hD0_φ z hz).2,
            hLeft_p z (hSub_D0 hz)]

  
  have hPsi_neg : ∀ x ∈ closedCube3 1, x 2 < 0 →
      ψ_full x ∈ pbtcStarConeSet D₀ ∧ φ_full (ψ_full x) = x := by
    intro x hx_cube hx2_lt
    have hx_minus : x ∈ pbtcHCP_HalfCubeMinusSet := ⟨hx_cube, le_of_lt hx2_lt⟩
    set y := F_pyr x
    have hy_pyr : y ∈ pbtcHCP_PyrMinusSet := hMaps_Fpyr hx_minus
    have hy2_lt : y 2 < 0 := hNeg_Fpyr x hx2_lt
    have hψ_eq : ψ_full x = pbtcHCP_PyrConePsi ψ_plus y := by
      dsimp only [ψ_full, pbtcHCP_StarPastePsi]
      exact if_neg (not_le.mpr hx2_lt)
    rw [hψ_eq]
    dsimp only [pbtcHCP_PyrConePsi]
    by_cases hy2_le : y 2 ≤ -1
    · rw [if_pos hy2_le]
      have hy2_eq : y 2 = -1 := le_antisymm hy2_le hy_pyr.1
      have hm_le : max (|y 0|) (|y 1|) ≤ 0 := by linarith [hy_pyr.2.2]
      have hy0 : y 0 = 0 := abs_eq_zero.mp (le_antisymm (le_trans (le_max_left _ _) hm_le) (abs_nonneg _))
      have hy1 : y 1 = 0 := abs_eq_zero.mp (le_antisymm (le_trans (le_max_right _ _) hm_le) (abs_nonneg _))
      have hy_bot : y = a_bot := by
        rw [← hMk_eta y, hy0, hy1, hy2_eq]
      have hx_bot : x = a_bot := by
        calc x = F_pyr_inv y := (hLeft_Fpyr x hx_minus).symm
          _ = F_pyr_inv a_bot := by rw [hy_bot]
          _ = a_bot := hApex_FpyrInv
      refine ⟨⟨0, ⟨le_rfl, zero_le_one⟩, z_base, hz_base, by simp⟩, ?_⟩
      change φ_full e_last = x
      rw [hPhi_elast, hx_bot]
    · rw [if_neg hy2_le]
      set s := 1 + y 2
      have hs_pos : 0 < s := by dsimp only [s]; linarith
      have hs_lt1 : s < 1 := by dsimp only [s]; linarith
      have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hs_pos, le_of_lt hs_lt1⟩
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      set q := BraidClosure.mkR3 (y 0 / s) (y 1 / s) 0
      have hq_cube : q ∈ closedCube3 1 := by
        intro i
        fin_cases i
        · change |y 0 / s| ≤ 1
          rw [abs_div, abs_of_pos hs_pos, div_le_one hs_pos]
          exact le_trans (le_max_left _ _) hy_pyr.2.2
        · change |y 1 / s| ≤ 1
          rw [abs_div, abs_of_pos hs_pos, div_le_one hs_pos]
          exact le_trans (le_max_right _ _) hy_pyr.2.2
        · change |(0 : ℝ)| ≤ 1
          norm_num
      have hz_D0 : ψ_plus q ∈ D₀ := hPsi_D0 q hq_cube rfl
      have hφ_q : φ_plus (ψ_plus q) = q := hRight_p q ⟨hq_cube, le_rfl⟩
      have hneg_y2 : -y 2 = 1 - s := by dsimp only [s]; ring
      rw [hneg_y2]
      refine ⟨⟨s, hs_Icc, ψ_plus q, hz_D0, rfl⟩, ?_⟩
      change φ_full ((1 - s) • e_last + s • pbtcLiftZero (ψ_plus q)) = x
      rw [(hConeFormula s hs_Icc (ψ_plus q) hz_D0).2, hφ_q]
      have hmk_y : BraidClosure.mkR3 (s * q 0) (s * q 1) (s - 1) = y := by
        change BraidClosure.mkR3 (s * (y 0 / s)) (s * (y 1 / s)) ((1 + y 2) - 1) = y
        rw [mul_div_cancel₀ (y 0) hs_ne, mul_div_cancel₀ (y 1) hs_ne, add_sub_cancel_left]
        exact hMk_eta y
      rw [hmk_y]
      exact hLeft_Fpyr x hx_minus

  have hC4 : Set.MapsTo ψ_full (closedCube3 1) X_full := by
    intro x hx_cube
    by_cases hx2 : 0 ≤ x 2
    · left
      dsimp only [ψ_full, pbtcHCP_StarPastePsi]
      rw [if_pos hx2]
      exact Set.mem_image_of_mem pbtcLiftZero (hMaps_ψp ⟨hx_cube, hx2⟩)
    · right
      exact (hPsi_neg x hx_cube (lt_of_not_ge hx2)).1

  have hC6 : ∀ x ∈ closedCube3 1, φ_full (ψ_full x) = x := by
    intro x hx_cube
    by_cases hx2 : 0 ≤ x 2
    · dsimp only [ψ_full, pbtcHCP_StarPastePsi]
      rw [if_pos hx2, hPhi_lift]
      exact hRight_p x ⟨hx_cube, hx2⟩
    · exact (hPsi_neg x hx_cube (lt_of_not_ge hx2)).2

  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hContOn_mkR3 : ∀ {S : Set R3} {f₀ f₁ f₂ : R3 → ℝ},
      ContinuousOn f₀ S → ContinuousOn f₁ S → ContinuousOn f₂ S →
      ContinuousOn (fun y => BraidClosure.mkR3 (f₀ y) (f₁ y) (f₂ y)) S := by
    intro S f₀ f₁ f₂ h0 h1 h2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn ?_
    rw [continuousOn_pi]
    intro i
    fin_cases i <;> dsimp <;> assumption

  have hClosedCube1 : IsClosed (closedCube3 1) := by
    have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCompactCube1 : IsCompact (closedCube3 1) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosedCube1 ?_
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
    have hnorm_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith

  have hClosed_Hplus : IsClosed H_plus :=
    hClosedCube1.inter (isClosed_le continuous_const (hCont_coord 2))
  have hClosed_Hminus : IsClosed pbtcHCP_HalfCubeMinusSet :=
    hClosedCube1.inter (isClosed_le (hCont_coord 2) continuous_const)
  have hCube_union : closedCube3 1 = H_plus ∪ pbtcHCP_HalfCubeMinusSet := by
    ext x
    constructor
    · intro hx
      rcases le_total 0 (x 2) with hpos | hneg
      · exact Or.inl ⟨hx, hpos⟩
      · exact Or.inr ⟨hx, hneg⟩
    · rintro (hx | hx) <;> exact hx.1

  have hCont_ψf_plus : ContinuousOn ψ_full H_plus := by
    refine (hCont_lift.comp_continuousOn hCont_ψp).congr ?_
    intro x hx
    dsimp only [ψ_full, pbtcHCP_StarPastePsi, Function.comp_apply]
    exact if_pos hx.2

  have hEqOn_minus : Set.EqOn ψ_full ((pbtcHCP_PyrConePsi ψ_plus) ∘ F_pyr)
      pbtcHCP_HalfCubeMinusSet := by
    intro x hx
    rcases lt_or_eq_of_le hx.2 with hx2_lt | hx2_eq
    · dsimp only [ψ_full, pbtcHCP_StarPastePsi, Function.comp_apply]
      exact if_neg (not_le.mpr hx2_lt)
    · dsimp only [ψ_full, pbtcHCP_StarPastePsi, Function.comp_apply]
      rw [if_pos (le_of_eq hx2_eq.symm), (hFixZ0_Fpyr x hx2_eq).1]
      dsimp only [pbtcHCP_PyrConePsi]
      rw [if_neg (by rw [hx2_eq]; norm_num), hx2_eq]
      simp only [neg_zero, zero_smul, zero_add, add_zero, div_one, one_smul]
      rw [hMk_eta0 x hx2_eq]

  obtain ⟨M₀, hM₀⟩ := (hComp_D0.image hCont_lift).isBounded.exists_norm_le
  let M : ℝ := max M₀ 0
  have hLift_norm_le : ∀ z ∈ D₀, ‖pbtcLiftZero z‖ ≤ M := by
    intro z hz
    exact le_trans (hM₀ (pbtcLiftZero z) (Set.mem_image_of_mem pbtcLiftZero hz)) (le_max_left M₀ 0)

  have hCont_pyrPsi : ContinuousOn (pbtcHCP_PyrConePsi ψ_plus) pbtcHCP_PyrMinusSet := by
    intro y₀ hy₀
    rcases lt_or_eq_of_le hy₀.1 with hy₀_gt | hy₀_eq
    · let U_gt : Set R3 := {y : R3 | -1 < y 2}
      have hOpen_Ugt : IsOpen U_gt := isOpen_lt continuous_const (hCont_coord 2)
      let S_gt : Set R3 := pbtcHCP_PyrMinusSet ∩ U_gt
      let g : R3 → R3 := fun y => BraidClosure.mkR3 (y 0 / (1 + y 2)) (y 1 / (1 + y 2)) 0
      have hDen_ne : ∀ y ∈ S_gt, 1 + y 2 ≠ 0 := by
        intro y hy
        have hy2 : -1 < y 2 := hy.2
        linarith
      have hCont_den : ContinuousOn (fun y : R3 => 1 + y 2) S_gt :=
        continuousOn_const.add (hCont_coord 2).continuousOn
      have hCont_g : ContinuousOn g S_gt :=
        hContOn_mkR3
          ((hCont_coord 0).continuousOn.div hCont_den hDen_ne)
          ((hCont_coord 1).continuousOn.div hCont_den hDen_ne)
          continuousOn_const
      have hMaps_g : Set.MapsTo g S_gt H_plus := by
        intro y hy
        have hy2 : -1 < y 2 := hy.2
        have hs_pos : 0 < 1 + y 2 := by linarith
        refine ⟨?_, le_rfl⟩
        intro i
        fin_cases i
        · change |y 0 / (1 + y 2)| ≤ 1
          rw [abs_div, abs_of_pos hs_pos, div_le_one hs_pos]
          exact le_trans (le_max_left _ _) hy.1.2.2
        · change |y 1 / (1 + y 2)| ≤ 1
          rw [abs_div, abs_of_pos hs_pos, div_le_one hs_pos]
          exact le_trans (le_max_right _ _) hy.1.2.2
        · change |(0 : ℝ)| ≤ 1
          norm_num
      let f_open : R3 → (Fin (N + 1) → ℝ) := fun y =>
        (-y 2) • e_last + (1 + y 2) • pbtcLiftZero (ψ_plus (g y))
      have hCont_fopen : ContinuousOn f_open S_gt :=
        ((hCont_coord 2).neg.continuousOn.smul continuousOn_const).add
          (hCont_den.smul (hCont_lift.comp_continuousOn (hCont_ψp.comp hCont_g hMaps_g)))
      have hEq_open : Set.EqOn (pbtcHCP_PyrConePsi ψ_plus) f_open S_gt := by
        intro y hy
        dsimp only [pbtcHCP_PyrConePsi, f_open, g]
        exact if_neg (not_le.mpr hy.2)
      exact (continuousWithinAt_inter (hOpen_Ugt.mem_nhds hy₀_gt)).mp
        ((hCont_fopen.congr hEq_open).continuousWithinAt ⟨hy₀, hy₀_gt⟩)
    · have hy₀_val : y₀ 2 = -1 := hy₀_eq.symm
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      let C : ℝ := M + ‖e_last‖ + 1
      have hC_pos : 0 < C := by
        dsimp only [C]
        linarith [le_max_right M₀ 0, norm_nonneg e_last]
      refine ⟨ε / C, div_pos hε hC_pos, ?_⟩
      intro y hy hdist
      have hval_y0 : pbtcHCP_PyrConePsi ψ_plus y₀ = e_last := by
        dsimp only [pbtcHCP_PyrConePsi]
        exact if_pos (le_of_eq hy₀_val)
      rw [hval_y0]
      dsimp only [pbtcHCP_PyrConePsi]
      by_cases hy2 : y 2 ≤ -1
      · rw [if_pos hy2, dist_self]
        exact hε
      · rw [if_neg hy2]
        set s := 1 + y 2
        have hs_pos : 0 < s := by dsimp only [s]; linarith
        set q := BraidClosure.mkR3 (y 0 / s) (y 1 / s) 0
        have hq_cube : q ∈ closedCube3 1 := by
          intro i
          fin_cases i
          · change |y 0 / s| ≤ 1
            rw [abs_div, abs_of_pos hs_pos, div_le_one hs_pos]
            exact le_trans (le_max_left _ _) hy.2.2
          · change |y 1 / s| ≤ 1
            rw [abs_div, abs_of_pos hs_pos, div_le_one hs_pos]
            exact le_trans (le_max_right _ _) hy.2.2
          · change |(0 : ℝ)| ≤ 1
            norm_num
        have hz_D0 : ψ_plus q ∈ D₀ := hPsi_D0 q hq_cube rfl
        have hnorm_z : ‖pbtcLiftZero (ψ_plus q)‖ ≤ M := hLift_norm_le (ψ_plus q) hz_D0
        have hdiff_eq :
            ((-y 2) • e_last + s • pbtcLiftZero (ψ_plus q)) - e_last =
              s • (pbtcLiftZero (ψ_plus q) - e_last) := by
          ext i
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, s]
          ring
        change dist ((-y 2) • e_last + s • pbtcLiftZero (ψ_plus q)) e_last < ε
        rw [dist_eq_norm, hdiff_eq, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
        have hsub_le : ‖pbtcLiftZero (ψ_plus q) - e_last‖ ≤ C := by
          have htri := norm_sub_le (pbtcLiftZero (ψ_plus q)) e_last
          dsimp only [C]
          linarith
        have hs_le_dist : s ≤ dist y y₀ := by
          have hs_sub : s = (y - y₀) 2 := by
            change 1 + y 2 = y 2 - y₀ 2
            linarith [hy₀_val]
          have hcoord_le : |(y - y₀) 2| ≤ ‖y - y₀‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (y - y₀) 2
          rw [dist_eq_norm, hs_sub]
          exact le_trans (le_abs_self _) hcoord_le
        have hs_lt : s < ε / C := lt_of_le_of_lt hs_le_dist hdist
        calc s * ‖pbtcLiftZero (ψ_plus q) - e_last‖
            ≤ s * C := mul_le_mul_of_nonneg_left hsub_le (le_of_lt hs_pos)
          _ < (ε / C) * C := mul_lt_mul_of_pos_right hs_lt hC_pos
          _ = ε := div_mul_cancel₀ ε (ne_of_gt hC_pos)

  have hCont_ψf_minus : ContinuousOn ψ_full pbtcHCP_HalfCubeMinusSet :=
    (hCont_pyrPsi.comp hCont_Fpyr.continuousOn hMaps_Fpyr).congr hEqOn_minus

  have hC2 : ContinuousOn ψ_full (closedCube3 1) := by
    rw [hCube_union]
    exact ContinuousOn.union_of_isClosed hCont_ψf_plus hCont_ψf_minus hClosed_Hplus hClosed_Hminus

  have hC1 : ContinuousOn φ_full X_full := by
    rw [continuousOn_iff_isClosed]
    intro F hClosed_F
    have hComp_CF : IsCompact (closedCube3 1 ∩ F) := hCompactCube1.inter_right hClosed_F
    have hClosed_img : IsClosed (ψ_full '' (closedCube3 1 ∩ F)) :=
      (hComp_CF.image_of_continuousOn (hC2.mono Set.inter_subset_left)).isClosed
    refine ⟨ψ_full '' (closedCube3 1 ∩ F), hClosed_img, ?_⟩
    ext w
    constructor
    · rintro ⟨hwF, hwX⟩
      exact ⟨⟨φ_full w, ⟨hC3 hwX, hwF⟩, hC5 w hwX⟩, hwX⟩
    · rintro ⟨⟨x, ⟨hxC, hxF⟩, rfl⟩, hwX⟩
      refine ⟨?_, hwX⟩
      rw [Set.mem_preimage, hC6 x hxC]
      exact hxF

  
  have hEqBdry_iff : ∀ p : R3, p ∈ closedCube3 1 → p 2 = 0 →
      (p ∈ closedCube3 1 \ openCube3 1 ↔ max (|p 0|) (|p 1|) = 1) := by
    intro p hp_cube hp2
    constructor
    · intro hp_bdry
      have hm_le : max (|p 0|) (|p 1|) ≤ 1 := max_le (hp_cube 0) (hp_cube 1)
      by_contra hne
      have hm_lt : max (|p 0|) (|p 1|) < 1 := lt_of_le_of_ne hm_le hne
      apply hp_bdry.2
      intro i
      fin_cases i
      · exact lt_of_le_of_lt (le_max_left _ _) hm_lt
      · exact lt_of_le_of_lt (le_max_right _ _) hm_lt
      · change |p 2| < 1
        rw [hp2, abs_zero]
        exact zero_lt_one
    · intro hm_eq
      refine ⟨hp_cube, fun hp_open => ?_⟩
      have hm_lt : max (|p 0|) (|p 1|) < 1 := max_lt (hp_open 0) (hp_open 1)
      linarith

  have hD0_v0_iff : ∀ z ∈ D₀, z v₀ = 0 ↔ max (|(φ_plus z) 0|) (|(φ_plus z) 1|) = 1 := by
    intro z hz
    rcases hD0_φ z hz with ⟨hp_cube, hp2⟩
    rw [← hEqBdry_iff (φ_plus z) hp_cube hp2]
    constructor
    · intro hz0
      have hmem : φ_plus z ∈ φ_plus '' {w ∈ X_plus | w v₀ = 0} :=
        ⟨z, ⟨hSub_D0 hz, hz0⟩, rfl⟩
      rw [hImgLink_p] at hmem
      exact hmem.1
    · intro hp_bdry
      have hmem : φ_plus z ∈ φ_plus '' {w ∈ X_plus | w v₀ = 0} := by
        rw [hImgLink_p]
        exact ⟨hp_bdry, le_of_eq hp2.symm⟩
      rcases hmem with ⟨w, ⟨hwX, hw0⟩, hφ_eq⟩
      have hzw : z = w := by
        calc z = ψ_plus (φ_plus z) := (hLeft_p z (hSub_D0 hz)).symm
          _ = ψ_plus (φ_plus w) := by rw [hφ_eq]
          _ = w := hLeft_p w hwX
      rw [hzw]
      exact hw0

  have hCone_bdry_iff : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ D₀,
      let w := (1 - s) • e_last + s • pbtcLiftZero z
      w (Fin.castSucc v₀) = 0 ↔ φ_full w ∈ closedCube3 1 \ openCube3 1 := by
    intro s hs z hz
    dsimp only
    rcases hConeFormula s hs z hz with ⟨hy_pyr, hφ_eq⟩
    set p := φ_plus z
    set y := BraidClosure.mkR3 (s * p 0) (s * p 1) (s - 1)
    have hx_minus : F_pyr_inv y ∈ pbtcHCP_HalfCubeMinusSet := hMaps_FpyrInv hy_pyr
    have hFy : F_pyr (F_pyr_inv y) = y := hRight_Fpyr y hy_pyr
    rw [hCone_cast s z v₀, hφ_eq, hBdry_Fpyr (F_pyr_inv y) hx_minus, hFy]
    change s * z v₀ = 0 ↔ max (|s * p 0|) (|s * p 1|) = 1 + (s - 1)
    have hmax_s : max (|s * p 0|) (|s * p 1|) = s * max (|p 0|) (|p 1|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hs.1, mul_max_of_nonneg (|p 0|) (|p 1|) hs.1]
    rw [hmax_s, mul_eq_zero, hD0_v0_iff z hz]
    constructor
    · rintro (rfl | hm1)
      · ring
      · rw [hm1]; ring
    · intro hEq
      have hmul : s * (max (|p 0|) (|p 1|) - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with hs0 | hm0
      · exact Or.inl hs0
      · exact Or.inr (by linarith)

  have hC8 : φ_full '' {w ∈ X_full | w (Fin.castSucc v₀) = 0} = closedCube3 1 \ openCube3 1 := by
    ext x
    constructor
    · rintro ⟨w, ⟨(⟨u, hu, rfl⟩ | ⟨s, hs, z, hz, rfl⟩), hw0⟩, rfl⟩
      · rw [hLift_cast u v₀] at hw0
        rw [hPhi_lift u]
        have hmem : φ_plus u ∈ φ_plus '' {u ∈ X_plus | u v₀ = 0} := ⟨u, ⟨hu, hw0⟩, rfl⟩
        rw [hImgLink_p] at hmem
        exact hmem.1
      · exact (hCone_bdry_iff s hs z hz).mp hw0
    · intro hx_bdry
      by_cases hx2 : 0 ≤ x 2
      · have hmem : x ∈ φ_plus '' {u ∈ X_plus | u v₀ = 0} := by
          rw [hImgLink_p]
          exact ⟨hx_bdry, hx2⟩
        rcases hmem with ⟨u, ⟨huX, hu0⟩, rfl⟩
        refine ⟨pbtcLiftZero u, ⟨Or.inl (Set.mem_image_of_mem _ huX), ?_⟩, hPhi_lift u⟩
        rw [hLift_cast u v₀]
        exact hu0
      · rcases hPsi_neg x hx_bdry.1 (lt_of_not_ge hx2) with ⟨⟨s, hs, z, hz, hw_eq⟩, hφ_eq⟩
        refine ⟨ψ_full x, ⟨Or.inr ⟨s, hs, z, hz, hw_eq⟩, ?_⟩, hφ_eq⟩
        rw [hw_eq] at hφ_eq ⊢
        apply (hCone_bdry_iff s hs z hz).mpr
        rw [hφ_eq]
        exact hx_bdry

  
  have hSumSingle : ∀ c : Fin N, ∑ i : Fin N, (Pi.single c (1 : ℝ) : Fin N → ℝ) i = 1 := by
    intro c
    rw [Finset.sum_eq_single c]
    · exact Pi.single_eq_same (M := fun _ => ℝ) c (1 : ℝ)
    · intro b _ hbc; exact hSingleNe hbc
    · intro hc; exact False.elim (hc (Finset.mem_univ c))

  have hSingleNonneg : ∀ (c i : Fin N), (0 : ℝ) ≤ (Pi.single c (1 : ℝ) : Fin N → ℝ) i := by
    intro c i
    by_cases h : i = c
    · rw [h, Pi.single_eq_same]; norm_num
    · rw [hSingleNe h]

  have hC10 : ∀ (c₀ c₁ c₂ : Fin N),
      zhSimplexCarrier N {c₀, c₁, c₂} ⊆ D₀ →
      ∀ u ∈ stdTetSet3,
        φ_full (zhStdTetEmbed (N + 1)
          (Fin.last N, Fin.castSucc c₀, Fin.castSucc c₁, Fin.castSucc c₂) u) =
          F_pyr_inv (pbtcHCP_ConeRayMap φ_plus c₀ c₁ c₂ u) := by
    intro c₀ c₁ c₂ hSub_c u hu
    rcases hu with ⟨hu0, hu1, hu2, husum⟩
    set s := u 0 + u 1 + u 2
    have hs0_le : 0 ≤ s := by dsimp only [s]; linarith
    rcases eq_or_lt_of_le hs0_le with hs0_eq | hs_pos
    · have hu0_z : u 0 = 0 := by dsimp only [s] at hs0_eq; linarith
      have hu1_z : u 1 = 0 := by dsimp only [s] at hs0_eq; linarith
      have hu2_z : u 2 = 0 := by dsimp only [s] at hs0_eq; linarith
      have hw_eq : zhStdTetEmbed (N + 1)
          (Fin.last N, Fin.castSucc c₀, Fin.castSucc c₁, Fin.castSucc c₂) u = e_last := by
        ext i
        dsimp only [zhStdTetEmbed, zhTetBaryComb, e_last, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        simp only [hu0_z, hu1_z, hu2_z, sub_zero, one_smul, zero_smul, add_zero]
      rw [hw_eq, hPhi_elast]
      dsimp only [pbtcHCP_ConeRayMap]
      rw [if_pos (by linarith), hApex_FpyrInv]
    · have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hs_pos, husum⟩
      let z : Fin N → ℝ :=
        (s⁻¹ * u 0) • Pi.single c₀ (1 : ℝ) +
        (s⁻¹ * u 1) • Pi.single c₁ (1 : ℝ) +
        (s⁻¹ * u 2) • Pi.single c₂ (1 : ℝ)
      have hz_carr : z ∈ zhSimplexCarrier N {c₀, c₁, c₂} := by
        have hsinv : 0 ≤ s⁻¹ := inv_nonneg.mpr (le_of_lt hs_pos)
        refine ⟨?_, ?_, ?_⟩
        · intro i
          dsimp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have t0 := mul_nonneg (mul_nonneg hsinv hu0) (hSingleNonneg c₀ i)
          have t1 := mul_nonneg (mul_nonneg hsinv hu1) (hSingleNonneg c₁ i)
          have t2 := mul_nonneg (mul_nonneg hsinv hu2) (hSingleNonneg c₂ i)
          linarith
        · dsimp only [z]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hSumSingle, mul_one]
          calc s⁻¹ * u 0 + s⁻¹ * u 1 + s⁻¹ * u 2
              = s⁻¹ * (u 0 + u 1 + u 2) := by ring
            _ = s⁻¹ * s := rfl
            _ = 1 := inv_mul_cancel₀ hs_ne
        · intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          rcases hi with ⟨hi0, hi1, hi2⟩
          dsimp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [hSingleNe hi0, hSingleNe hi1, hSingleNe hi2]
          ring
      have hz_D0 : z ∈ D₀ := hSub_c hz_carr
      have hw_eq : zhStdTetEmbed (N + 1)
          (Fin.last N, Fin.castSucc c₀, Fin.castSucc c₁, Fin.castSucc c₂) u =
            (1 - s) • e_last + s • pbtcLiftZero z := by
        have hsz : s • pbtcLiftZero z =
            u 0 • Pi.single (Fin.castSucc c₀) (1 : ℝ) +
            u 1 • Pi.single (Fin.castSucc c₁) (1 : ℝ) +
            u 2 • Pi.single (Fin.castSucc c₂) (1 : ℝ) := by
          dsimp only [z]
          rw [hLiftAdd, hLiftAdd, hLiftSmul, hLiftSmul, hLiftSmul,
            hLiftSingle, hLiftSingle, hLiftSingle, smul_add, smul_add,
            smul_smul, smul_smul, smul_smul,
            mul_inv_cancel_left₀ hs_ne, mul_inv_cancel_left₀ hs_ne, mul_inv_cancel_left₀ hs_ne]
        have h1s : 1 - u 0 - u 1 - u 2 = 1 - s := by dsimp only [s]; ring
        dsimp only [zhStdTetEmbed, zhTetBaryComb, e_last, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        rw [hsz, h1s]
        abel
      rw [hw_eq, (hConeFormula s hs_Icc z hz_D0).2]
      dsimp only [pbtcHCP_ConeRayMap]
      rw [if_neg (not_le.mpr hs_pos)]

  exact ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hC10⟩


theorem pbtc_star_paste_cube_chart_pa : (∀ (R : ℝ), 0 < R → ∀ (planes : List (R3 × ℝ)),
      ∃ cells : List PolyCell3,
        IsPolyCellPartition (closedCube3 R) cells ∧
        ∀ H ∈ cells, ∀ p ∈ planes,
          (∀ x ∈ polyCellSet H, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet H, p.2 ≤ inner ℝ p.1 x)) →
    ∀ (N : ℕ) (ψ_plus : R3 → (Fin N → ℝ)) (F_pyr : R3 → R3)
      (planes_pyr : List (R3 × ℝ)) (lin_pyr : List (R3 →ₗ[ℝ] R3)),
      let H_plus := {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}
      let ψ_full := pbtcHCP_StarPastePsi F_pyr ψ_plus
      IsZHChartPAOn H_plus ψ_plus →
      ContinuousOn ψ_full (closedCube3 1) →
      Set.MapsTo F_pyr pbtcHCP_HalfCubeMinusSet pbtcHCP_PyrMinusSet →
      (∀ x : R3, x 2 = 0 → F_pyr x = x) →
      (∀ x ∈ openCube3 1, x 2 ≤ 0 → -1 < (F_pyr x) 2) →
      (∀ C : Set R3, C ⊆ pbtcHCP_HalfCubeMinusSet →
        (∀ p ∈ planes_pyr, (∀ x ∈ C, inner ℝ p.1 x ≤ p.2) ∨ (∀ x ∈ C, p.2 ≤ inner ℝ p.1 x)) →
        ∃ L ∈ lin_pyr, ∀ x ∈ C, F_pyr x = L x) →
      IsZHChartPAOn (closedCube3 1) ψ_full :=
by
  classical
  intro hArr N ψ_plus F_pyr planes_pyr lin_pyr H_plus ψ_full
    hPA_plus hCont_full hMaps_pyr hFixZ0 hOpen_pyr hLin_pyr
  obtain ⟨_, cells_plus, hPart_plus, hAff_plus⟩ := hPA_plus

  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1

  have hInner : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = u 0 * v 0 + u 1 * v 1 + u 2 * v 2
    ring

  have hInner_e₂ : ∀ x : R3, inner ℝ e₂ x = x 2 := by
    intro x
    rw [hInner]
    change 0 * x 0 + 0 * x 1 + 1 * x 2 = x 2
    ring

  let deltaVec : Fin 3 → ℝ → R3 := fun i t =>
    WithLp.toLp 2 (fun j : Fin 3 => if j = i then t else 0)

  have hDeltaNorm : ∀ (i : Fin 3) (t : ℝ), 0 ≤ t → ‖deltaVec i t‖ = t := by
    intro i t ht
    have hsq : ‖deltaVec i t‖ ^ 2 = t ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (deltaVec i t), Fin.sum_univ_three]
      fin_cases i <;> simp [deltaVec, Real.norm_eq_abs]
    have hnn : 0 ≤ ‖deltaVec i t‖ := norm_nonneg _
    rcases lt_trichotomy ‖deltaVec i t‖ t with hlt | heq | hgt
    · nlinarith
    · exact heq
    · nlinarith

  have he₂_norm : ‖e₂‖ = 1 := by
    have heq : e₂ = deltaVec 2 1 := by
      ext j
      fin_cases j <;> rfl
    rw [heq]
    exact hDeltaNorm 2 1 zero_le_one

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hClosed_cell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    have hCont_inner : ∀ w : R3, Continuous (fun x : R3 => inner ℝ w x) := by
      intro w
      have hfn : (fun x : R3 => inner ℝ w x) =
          fun x : R3 => w 0 * x 0 + w 1 * x 1 + w 2 * x 2 := by
        funext x
        exact hInner w x
      rw [hfn]
      exact ((continuous_const.mul (hCont_coord 0)).add
        (continuous_const.mul (hCont_coord 1))).add (continuous_const.mul (hCont_coord 2))
    have hEq : polyCellSet H = ⋂ p ∈ ({p : R3 × ℝ | p ∈ H} : Set (R3 × ℝ)),
        {x : R3 | inner ℝ p.1 x ≤ p.2} := by
      ext x
      simp [polyCellSet]
    rw [hEq]
    exact isClosed_biInter fun p _ => isClosed_le (hCont_inner p.1) continuous_const

  have hIntCube1 : interior (closedCube3 1) ⊆ openCube3 1 := by
    intro x hx i
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    let v : R3 := deltaVec i (ε / 2)
    have hv_norm : ‖v‖ = ε / 2 := hDeltaNorm i (ε / 2) (by linarith)
    have h_plus : x + v ∈ closedCube3 1 := by
      apply interior_subset
      apply hBall
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hv_norm]
      linarith
    have h_minus : x - v ∈ closedCube3 1 := by
      apply interior_subset
      apply hBall
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hv_norm]
      linarith
    have hvi : v i = ε / 2 := by
      change (if i = i then ε / 2 else 0) = ε / 2
      simp
    have hp_i : |x i + v i| ≤ 1 := h_plus i
    have hm_i : |x i - v i| ≤ 1 := h_minus i
    rw [hvi] at hp_i hm_i
    rcases abs_le.mp hp_i with ⟨_, hhi⟩
    rcases abs_le.mp hm_i with ⟨hlo, _⟩
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

  have hSignInt : ∀ (S : Set R3) (x_star : R3) (p : R3 × ℝ),
      x_star ∈ interior S →
      ((∀ x ∈ S, inner ℝ p.1 x ≤ p.2) ∨ (∀ x ∈ S, p.2 ≤ inner ℝ p.1 x)) →
      inner ℝ p.1 x_star ≤ p.2 →
      ∀ x ∈ S, inner ℝ p.1 x ≤ p.2 := by
    intro S x_star p hx_int hDisj hx_le
    rcases hDisj with hLe | hGe
    · exact hLe
    · by_cases hw : p.1 = 0
      · intro x _
        rw [hw, inner_zero_left] at hx_le ⊢
        exact hx_le
      · exfalso
        have hw_norm : 0 < ‖p.1‖ := norm_pos_iff.mpr hw
        have hw_inner : 0 < inner ℝ p.1 p.1 := real_inner_self_pos.mpr hw
        obtain ⟨r_star, hr_star, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x_star hx_int
        let lam : ℝ := r_star / (2 * ‖p.1‖)
        have hlam_pos : 0 < lam := div_pos hr_star (by linarith)
        let z : R3 := x_star - lam • p.1
        have hz_mem : z ∈ S := by
          apply interior_subset
          apply hBall
          rw [Metric.mem_ball, dist_eq_norm]
          have hdiff : z - x_star = -(lam • p.1) := by
            dsimp [z]
            abel
          rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hlam_pos)]
          have hcancel : lam * ‖p.1‖ = r_star / 2 := by
            dsimp [lam]
            have hne : ‖p.1‖ ≠ 0 := ne_of_gt hw_norm
            field_simp [hne]
          rw [hcancel]
          linarith
        have hz_ge : p.2 ≤ inner ℝ p.1 z := hGe z hz_mem
        have hz_inner : inner ℝ p.1 z = inner ℝ p.1 x_star - lam * inner ℝ p.1 p.1 := by
          dsimp [z]
          rw [inner_sub_right, inner_smul_right]
        have hprod_pos : 0 < lam * inner ℝ p.1 p.1 := mul_pos hlam_pos hw_inner
        linarith

  let liftZeroLin : (Fin N → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ) := {
    toFun := pbtcLiftZero
    map_add' := fun u v => by
      ext i
      dsimp only [pbtcLiftZero, Pi.add_apply]
      split_ifs <;> ring
    map_smul' := fun r u => by
      ext i
      dsimp only [pbtcLiftZero, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> ring
  }

  have hAff_plus_full : ∀ H ∈ cells_plus,
      ∃ A : R3 →ᵃ[ℝ] (Fin (N + 1) → ℝ), Set.EqOn ψ_full A (polyCellSet H) := by
    intro H hH
    obtain ⟨A_H, hEq_H⟩ := hAff_plus H hH
    refine ⟨liftZeroLin.toAffineMap.comp A_H, ?_⟩
    intro x hx
    have hx_plus : x ∈ H_plus := by
      rw [hPart_plus.2.2]
      exact ⟨H, hH, hx⟩
    have hx2 : 0 ≤ x 2 := hx_plus.2
    change pbtcHCP_StarPastePsi F_pyr ψ_plus x = pbtcLiftZero (A_H x)
    dsimp only [pbtcHCP_StarPastePsi]
    rw [if_pos hx2, hEq_H hx]

  let h_hom : R3 × ℝ → R3 := fun p => BraidClosure.mkR3 (p.1 0) (p.1 1) (-p.2)
  let pull_hom : (R3 →ₗ[ℝ] R3) → R3 × ℝ → R3 × ℝ := fun L p =>
    (LinearMap.adjoint L (h_hom p), p.2)

  have hPull_eval : ∀ (L : R3 →ₗ[ℝ] R3) (p : R3 × ℝ) (x : R3),
      inner ℝ (pull_hom L p).1 x =
        p.1 0 * (L x) 0 + p.1 1 * (L x) 1 - p.2 * (L x) 2 := by
    intro L p x
    dsimp only [pull_hom]
    rw [LinearMap.adjoint_inner_left, hInner]
    change p.1 0 * (L x) 0 + p.1 1 * (L x) 1 + (-p.2) * (L x) 2 =
      p.1 0 * (L x) 0 + p.1 1 * (L x) 1 - p.2 * (L x) 2
    ring

  let planes_minus : List (R3 × ℝ) :=
    [(e₂, (0 : ℝ))] ++ planes_pyr ++
      (lin_pyr.flatMap fun L => cells_plus.flatMap fun H => H.map (pull_hom L))

  obtain ⟨cells_cube, hPart_cube, hSign_cube⟩ := hArr 1 zero_lt_one planes_minus

  let cells_minus : List PolyCell3 :=
    cells_cube.filter fun C =>
      @decide (polyCellSet C ⊆ pbtcHCP_HalfCubeMinusSet) (Classical.propDecidable _)

  have hMem_minus : ∀ C : PolyCell3,
      C ∈ cells_minus ↔ C ∈ cells_cube ∧ polyCellSet C ⊆ pbtcHCP_HalfCubeMinusSet := by
    intro C
    dsimp only [cells_minus]
    rw [List.mem_filter]
    simp only [decide_eq_true_eq]

  have hPart_minus : IsPolyCellPartition pbtcHCP_HalfCubeMinusSet cells_minus := by
    refine ⟨?_, ?_, ?_⟩
    · intro C hC
      exact hPart_cube.1 C ((hMem_minus C).mp hC).1
    · let R_disj : PolyCell3 → PolyCell3 → Prop := fun C₁ C₂ =>
        Disjoint (interior (polyCellSet C₁)) (interior (polyCellSet C₂))
      have hPW_cube : List.Pairwise R_disj cells_cube :=
        List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
          hPart_cube.2.1 ⟨i, hi⟩ ⟨j, hj⟩ (fun h => Nat.ne_of_lt hij (Fin.mk.inj h))
      have hPW_minus : List.Pairwise R_disj cells_minus := hPW_cube.filter _
      intro i j hij
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hPW_minus i.val j.val i.isLt j.isLt hlt
      · exact (List.pairwise_iff_getElem.mp hPW_minus j.val i.val j.isLt i.isLt hgt).symm
    · let U_minus : Set R3 := {x : R3 | ∃ C ∈ cells_minus, x ∈ polyCellSet C}
      change pbtcHCP_HalfCubeMinusSet = U_minus
      have hStrictMinus : ∀ x : R3, x ∈ closedCube3 1 → x 2 < 0 → x ∈ U_minus := by
        intro x hx_cube hx2_lt
        have hx_ex : x ∈ {z : R3 | ∃ C ∈ cells_cube, z ∈ polyCellSet C} := by
          rwa [← hPart_cube.2.2]
        obtain ⟨C, hC_cube, hx_C⟩ := hx_ex
        have hSub_C : polyCellSet C ⊆ pbtcHCP_HalfCubeMinusSet := by
          have he₂_mem : (e₂, (0 : ℝ)) ∈ planes_minus := by
            dsimp only [planes_minus]
            simp
          rcases hSign_cube C hC_cube (e₂, 0) he₂_mem with hLe0 | hGe0
          · intro z hz
            have hz_cube : z ∈ closedCube3 1 := by
              rw [hPart_cube.2.2]
              exact ⟨C, hC_cube, hz⟩
            have hz2 : z 2 ≤ 0 := by
              have h1 := hLe0 z hz
              rwa [hInner_e₂] at h1
            exact ⟨hz_cube, hz2⟩
          · exfalso
            have h1 := hGe0 x hx_C
            rw [hInner_e₂] at h1
            linarith
        exact ⟨C, (hMem_minus C).mpr ⟨hC_cube, hSub_C⟩, hx_C⟩
      have hClosed_U : IsClosed U_minus := by
        have hEqU : U_minus = ⋃ C ∈ ({C : PolyCell3 | C ∈ cells_minus} : Set PolyCell3),
            polyCellSet C := by
          ext x
          simp [U_minus]
        rw [hEqU]
        exact (List.finite_toSet cells_minus).isClosed_biUnion fun C _ => hClosed_cell C
      apply Set.Subset.antisymm
      · intro x hx
        rw [← hClosed_U.closure_eq, Metric.mem_closure_iff]
        intro ε hε
        rcases lt_or_eq_of_le hx.2 with hx2_lt | hx2_eq
        · exact ⟨x, hStrictMinus x hx.1 hx2_lt, by simp [hε]⟩
        · let δ : ℝ := min (ε / 2) 1
          have hδ_pos : 0 < δ := lt_min (by linarith) zero_lt_one
          have hδ_le_half : δ ≤ ε / 2 := min_le_left _ _
          have hδ_le1 : δ ≤ 1 := min_le_right _ _
          let b : R3 := x - δ • e₂
          have hb_cube : b ∈ closedCube3 1 := by
            intro i
            fin_cases i
            · change |x 0 - δ * 0| ≤ 1
              rw [mul_zero, sub_zero]
              exact hx.1 0
            · change |x 1 - δ * 0| ≤ 1
              rw [mul_zero, sub_zero]
              exact hx.1 1
            · change |x 2 - δ * 1| ≤ 1
              rw [hx2_eq, mul_one, zero_sub, abs_neg, abs_of_pos hδ_pos]
              exact hδ_le1
          have hb2_lt : b 2 < 0 := by
            change x 2 - δ * 1 < 0
            rw [hx2_eq]
            linarith
          refine ⟨b, hStrictMinus b hb_cube hb2_lt, ?_⟩
          rw [dist_eq_norm]
          have hdiff : x - b = δ • e₂ := by
            dsimp [b]
            abel
          rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos), he₂_norm, mul_one]
          linarith
      · rintro x ⟨C, hC, hx_C⟩
        exact ((hMem_minus C).mp hC).2 hx_C

  have hAff_minus_full : ∀ C ∈ cells_minus,
      ∃ M : R3 →ᵃ[ℝ] (Fin (N + 1) → ℝ), Set.EqOn ψ_full M (polyCellSet C) := by
    intro C hC_minus
    obtain ⟨hC_cube, hC_sub⟩ := (hMem_minus C).mp hC_minus
    have hC_sign_pyr : ∀ p ∈ planes_pyr,
        (∀ x ∈ polyCellSet C, inner ℝ p.1 x ≤ p.2) ∨
        (∀ x ∈ polyCellSet C, p.2 ≤ inner ℝ p.1 x) := by
      intro p hp
      apply hSign_cube C hC_cube p
      dsimp only [planes_minus]
      exact List.mem_append_left _ (List.mem_append_right _ hp)
    obtain ⟨L₀, hL₀_mem, hL₀_eq⟩ := hLin_pyr (polyCellSet C) hC_sub hC_sign_pyr
    obtain ⟨x_star, hx_star_int⟩ := hPart_minus.1 C hC_minus
    have hx_star_C : x_star ∈ polyCellSet C := interior_subset hx_star_int
    have hx_star_minus : x_star ∈ pbtcHCP_HalfCubeMinusSet := hC_sub hx_star_C
    have hx_star_open : x_star ∈ openCube3 1 :=
      hIntCube1 (interior_mono (fun z hz => (hC_sub hz).1) hx_star_int)
    have hy_star_gt : -1 < (L₀ x_star) 2 := by
      rw [← hL₀_eq x_star hx_star_C]
      exact hOpen_pyr x_star hx_star_open hx_star_minus.2
    let s_star : ℝ := 1 + (L₀ x_star) 2
    have hs_star : 0 < s_star := by dsimp [s_star]; linarith
    have hs_star_ne : s_star ≠ 0 := ne_of_gt hs_star
    have hy_star_pyr : L₀ x_star ∈ pbtcHCP_PyrMinusSet := by
      rw [← hL₀_eq x_star hx_star_C]
      exact hMaps_pyr hx_star_minus
    let q_star : R3 := BraidClosure.mkR3 ((L₀ x_star) 0 / s_star) ((L₀ x_star) 1 / s_star) 0
    have hq_star_plus : q_star ∈ H_plus := by
      refine ⟨fun i => ?_, ?_⟩
      · have hmax : max (|(L₀ x_star) 0|) (|(L₀ x_star) 1|) ≤ s_star := hy_star_pyr.2.2
        fin_cases i
        · change |(L₀ x_star) 0 / s_star| ≤ 1
          rw [abs_div, abs_of_pos hs_star, div_le_one hs_star]
          exact le_trans (le_max_left _ _) hmax
        · change |(L₀ x_star) 1 / s_star| ≤ 1
          rw [abs_div, abs_of_pos hs_star, div_le_one hs_star]
          exact le_trans (le_max_right _ _) hmax
        · change |(0 : ℝ)| ≤ 1
          norm_num
      · change (0 : ℝ) ≤ 0
        exact le_rfl
    have hq_star_ex : q_star ∈ {z : R3 | ∃ H ∈ cells_plus, z ∈ polyCellSet H} := by
      rwa [← hPart_plus.2.2]
    obtain ⟨H₀, hH₀_mem, hq_star_H₀⟩ := hq_star_ex
    obtain ⟨A_H0, hEq_H0⟩ := hAff_plus H₀ hH₀_mem
    have hProp_H₀ : ∀ p ∈ H₀, ∀ x ∈ polyCellSet C,
        p.1 0 * (L₀ x) 0 + p.1 1 * (L₀ x) 1 - p.2 * (L₀ x) 2 ≤ p.2 := by
      intro p hp
      have hp_mem : pull_hom L₀ p ∈ planes_minus := by
        dsimp only [planes_minus]
        refine List.mem_append_right _ ?_
        rw [List.mem_flatMap]
        refine ⟨L₀, hL₀_mem, ?_⟩
        rw [List.mem_flatMap]
        exact ⟨H₀, hH₀_mem, List.mem_map.mpr ⟨p, hp, rfl⟩⟩
      have hSign_p := hSign_cube C hC_cube (pull_hom L₀ p) hp_mem
      have hx_star_le : inner ℝ (pull_hom L₀ p).1 x_star ≤ (pull_hom L₀ p).2 := by
        rw [hPull_eval]
        dsimp only [pull_hom]
        have hq_le : inner ℝ p.1 q_star ≤ p.2 := hq_star_H₀ p hp
        rw [hInner] at hq_le
        change p.1 0 * ((L₀ x_star) 0 / s_star) + p.1 1 * ((L₀ x_star) 1 / s_star) +
            p.1 2 * 0 ≤ p.2 at hq_le
        have hmul := mul_le_mul_of_nonneg_right hq_le (le_of_lt hs_star)
        have hdiv0 : p.1 0 * ((L₀ x_star) 0 / s_star) * s_star = p.1 0 * (L₀ x_star) 0 := by
          rw [mul_assoc, div_mul_cancel₀ _ hs_star_ne]
        have hdiv1 : p.1 1 * ((L₀ x_star) 1 / s_star) * s_star = p.1 1 * (L₀ x_star) 1 := by
          rw [mul_assoc, div_mul_cancel₀ _ hs_star_ne]
        dsimp only [s_star] at hmul hdiv0 hdiv1
        linarith
      have hAll_le := hSignInt (polyCellSet C) x_star (pull_hom L₀ p) hx_star_int hSign_p hx_star_le
      intro x hx
      have hx_le := hAll_le x hx
      rw [hPull_eval] at hx_le
      exact hx_le

    let v_const : Fin (N + 1) → ℝ := liftZeroLin (A_H0 0)
    let v₀ : Fin (N + 1) → ℝ := liftZeroLin (A_H0.linear e₀)
    let v₁ : Fin (N + 1) → ℝ := liftZeroLin (A_H0.linear e₁)
    let v_apex : Fin (N + 1) → ℝ := Pi.single (Fin.last N) (1 : ℝ)

    have hLift_AH0 : ∀ a b : ℝ,
        pbtcLiftZero (A_H0 (BraidClosure.mkR3 a b 0)) = a • v₀ + b • v₁ + v_const := by
      intro a b
      have hmk : BraidClosure.mkR3 a b 0 = (a • e₀ + b • e₁) +ᵥ (0 : R3) := by
        rw [vadd_eq_add, add_zero]
        ext i
        fin_cases i <;> simp [e₀, e₁, BraidClosure.mkR3]
      change liftZeroLin (A_H0 (BraidClosure.mkR3 a b 0)) = a • v₀ + b • v₁ + v_const
      rw [hmk, AffineMap.map_vadd, vadd_eq_add]
      simp only [map_add, map_smul]
      rfl

    let B_lin : R3 →ₗ[ℝ] (Fin (N + 1) → ℝ) := {
      toFun := fun y => y 0 • v₀ + y 1 • v₁ + y 2 • (v_const - v_apex)
      map_add' := fun y₁ y₂ => by
        ext i
        simp only [PiLp.add_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      map_smul' := fun r y => by
        ext i
        simp only [PiLp.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring
    }

    let M_C : R3 →ᵃ[ℝ] (Fin (N + 1) → ℝ) :=
      (B_lin.toAffineMap + AffineMap.const ℝ R3 v_const).comp L₀.toAffineMap

    have hMC_eval : ∀ x : R3,
        M_C x = (L₀ x) 0 • v₀ + (L₀ x) 1 • v₁ + (L₀ x) 2 • (v_const - v_apex) + v_const := by
      intro x
      simp only [M_C, AffineMap.comp_apply, AffineMap.coe_add, Pi.add_apply,
        LinearMap.coe_toAffineMap, AffineMap.const_apply]
      rfl

    refine ⟨M_C, ?_⟩
    intro x hx_C
    have hx_minus : x ∈ pbtcHCP_HalfCubeMinusSet := hC_sub hx_C
    have hFx_eq : F_pyr x = L₀ x := hL₀_eq x hx_C
    let y : R3 := L₀ x
    have hy_pyr : y ∈ pbtcHCP_PyrMinusSet := by
      dsimp only [y]
      rw [← hFx_eq]
      exact hMaps_pyr hx_minus
    rw [hMC_eval x]
    change pbtcHCP_StarPastePsi F_pyr ψ_plus x =
      y 0 • v₀ + y 1 • v₁ + y 2 • (v_const - v_apex) + v_const
    dsimp only [pbtcHCP_StarPastePsi]
    by_cases hx2 : 0 ≤ x 2
    · rw [if_pos hx2]
      have hx2_eq0 : x 2 = 0 := le_antisymm hx_minus.2 hx2
      have hy_eq_x : y = x := by
        dsimp only [y]
        rw [← hFx_eq]
        exact hFixZ0 x hx2_eq0
      have hx_H₀ : x ∈ polyCellSet H₀ := by
        intro p hp
        have hprop := hProp_H₀ p hp x hx_C
        change p.1 0 * y 0 + p.1 1 * y 1 - p.2 * y 2 ≤ p.2 at hprop
        rw [hy_eq_x, hx2_eq0] at hprop
        rw [hInner, hx2_eq0]
        linarith
      have hx_mk : x = BraidClosure.mkR3 (x 0) (x 1) 0 := by
        ext i
        fin_cases i <;> simp [BraidClosure.mkR3, hx2_eq0]
      rw [hEq_H0 hx_H₀]
      conv_lhs => rw [hx_mk]
      rw [hLift_AH0 (x 0) (x 1), hy_eq_x, hx2_eq0, zero_smul, add_zero]
    · rw [if_neg hx2, hFx_eq]
      change pbtcHCP_PyrConePsi ψ_plus y =
        y 0 • v₀ + y 1 • v₁ + y 2 • (v_const - v_apex) + v_const
      dsimp only [pbtcHCP_PyrConePsi]
      by_cases hy2 : y 2 ≤ -1
      · rw [if_pos hy2]
        have hy2_eq : y 2 = -1 := le_antisymm hy2 hy_pyr.1
        have hmax0 : max (|y 0|) (|y 1|) ≤ 0 := by
          have hm := hy_pyr.2.2
          linarith
        have hy0_abs : |y 0| ≤ 0 := le_trans (le_max_left _ _) hmax0
        have hy1_abs : |y 1| ≤ 0 := le_trans (le_max_right _ _) hmax0
        have hy0_eq : y 0 = 0 := abs_eq_zero.mp (le_antisymm hy0_abs (abs_nonneg _))
        have hy1_eq : y 1 = 0 := abs_eq_zero.mp (le_antisymm hy1_abs (abs_nonneg _))
        rw [hy0_eq, hy1_eq, hy2_eq]
        ext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, v_apex]
        ring
      · rw [if_neg hy2]
        let s : ℝ := 1 + y 2
        have hs : 0 < s := by dsimp [s]; linarith
        have hs_ne : s ≠ 0 := ne_of_gt hs
        let q : R3 := BraidClosure.mkR3 (y 0 / s) (y 1 / s) 0
        have hq_H₀ : q ∈ polyCellSet H₀ := by
          intro p hp
          have hprop := hProp_H₀ p hp x hx_C
          change p.1 0 * y 0 + p.1 1 * y 1 - p.2 * y 2 ≤ p.2 at hprop
          rw [hInner]
          change p.1 0 * (y 0 / s) + p.1 1 * (y 1 / s) + p.1 2 * 0 ≤ p.2
          have hdiv_eq : p.1 0 * (y 0 / s) + p.1 1 * (y 1 / s) + p.1 2 * 0 =
              (p.1 0 * y 0 + p.1 1 * y 1) / s := by
            field_simp [hs_ne]
            ring
          rw [hdiv_eq, div_le_iff₀ hs]
          dsimp [s]
          linarith
        change (-y 2) • v_apex + s • pbtcLiftZero (ψ_plus q) =
          y 0 • v₀ + y 1 • v₁ + y 2 • (v_const - v_apex) + v_const
        rw [hEq_H0 hq_H₀]
        dsimp only [q]
        rw [hLift_AH0 (y 0 / s) (y 1 / s)]
        ext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have hc0 : s * (y 0 / s) = y 0 := mul_div_cancel₀ (y 0) hs_ne
        have hc1 : s * (y 1 / s) = y 1 := mul_div_cancel₀ (y 1) hs_ne
        dsimp only [s] at hc0 hc1 ⊢
        calc (-y 2) * v_apex i +
              (1 + y 2) * (y 0 / (1 + y 2) * v₀ i + y 1 / (1 + y 2) * v₁ i + v_const i)
            = (-y 2) * v_apex i + ((1 + y 2) * (y 0 / (1 + y 2))) * v₀ i +
              ((1 + y 2) * (y 1 / (1 + y 2))) * v₁ i + (1 + y 2) * v_const i := by ring
          _ = (-y 2) * v_apex i + y 0 * v₀ i + y 1 * v₁ i + (1 + y 2) * v_const i := by
              rw [hc0, hc1]
          _ = y 0 * v₀ i + y 1 * v₁ i + y 2 * (v_const i - v_apex i) + v_const i := by ring

  have hDisjInt : Disjoint (interior H_plus) (interior pbtcHCP_HalfCubeMinusSet) := by
    rw [Set.disjoint_left]
    intro x hx_p hx_m
    have hx_ge0 : 0 ≤ x 2 := (interior_subset hx_p).2
    have hx_le0 : x 2 ≤ 0 := (interior_subset hx_m).2
    have hx2_eq0 : x 2 = 0 := le_antisymm hx_le0 hx_ge0
    obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_p
    let z : R3 := x - (r / 2) • e₂
    have hz_plus : z ∈ H_plus := by
      apply interior_subset
      apply hBall
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : z - x = -((r / 2) • e₂) := by
        dsimp [z]
        abel
      rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith), he₂_norm, mul_one]
      linarith
    have hz2 : 0 ≤ z 2 := hz_plus.2
    change 0 ≤ x 2 - (r / 2) * 1 at hz2
    rw [hx2_eq0] at hz2
    linarith

  have hCubeEq : closedCube3 1 = H_plus ∪ pbtcHCP_HalfCubeMinusSet := by
    ext x
    constructor
    · intro hx
      rcases le_total 0 (x 2) with hge | hle
      · exact Or.inl ⟨hx, hge⟩
      · exact Or.inr ⟨hx, hle⟩
    · rintro (hp | hm)
      · exact hp.1
      · exact hm.1

  have hSub_plus : ∀ H ∈ cells_plus, polyCellSet H ⊆ H_plus := by
    intro H hH x hx
    rw [hPart_plus.2.2]
    exact ⟨H, hH, hx⟩

  have hSub_minus : ∀ C ∈ cells_minus, polyCellSet C ⊆ pbtcHCP_HalfCubeMinusSet := by
    intro C hC
    exact ((hMem_minus C).mp hC).2

  refine ⟨hCont_full, cells_plus ++ cells_minus, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro H hH
    rcases List.mem_append.mp hH with hp | hm
    · exact hPart_plus.1 H hp
    · exact hPart_minus.1 H hm
  · intro i j hij
    by_cases hi : i.val < cells_plus.length <;> by_cases hj : j.val < cells_plus.length
    · change Disjoint (interior (polyCellSet ((cells_plus ++ cells_minus)[i.val]'i.isLt)))
        (interior (polyCellSet ((cells_plus ++ cells_minus)[j.val]'j.isLt)))
      rw [List.getElem_append_left hi, List.getElem_append_left hj]
      exact hPart_plus.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
    · change Disjoint (interior (polyCellSet ((cells_plus ++ cells_minus)[i.val]'i.isLt)))
        (interior (polyCellSet ((cells_plus ++ cells_minus)[j.val]'j.isLt)))
      rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
      exact hDisjInt.mono (interior_mono (hSub_plus _ (List.getElem_mem _)))
        (interior_mono (hSub_minus _ (List.getElem_mem _)))
    · change Disjoint (interior (polyCellSet ((cells_plus ++ cells_minus)[i.val]'i.isLt)))
        (interior (polyCellSet ((cells_plus ++ cells_minus)[j.val]'j.isLt)))
      rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
      exact hDisjInt.symm.mono (interior_mono (hSub_minus _ (List.getElem_mem _)))
        (interior_mono (hSub_plus _ (List.getElem_mem _)))
    · change Disjoint (interior (polyCellSet ((cells_plus ++ cells_minus)[i.val]'i.isLt)))
        (interior (polyCellSet ((cells_plus ++ cells_minus)[j.val]'j.isLt)))
      have hi2 : i.val - cells_plus.length < cells_minus.length := by
        have hlt := i.isLt
        simp only [List.length_append] at hlt
        omega
      have hj2 : j.val - cells_plus.length < cells_minus.length := by
        have hlt := j.isLt
        simp only [List.length_append] at hlt
        omega
      rw [List.getElem_append_right (Nat.le_of_not_lt hi),
        List.getElem_append_right (Nat.le_of_not_lt hj)]
      refine hPart_minus.2.1 ⟨i.val - cells_plus.length, hi2⟩ ⟨j.val - cells_plus.length, hj2⟩ ?_
      intro h
      have hval : i.val - cells_plus.length = j.val - cells_plus.length := Fin.mk.inj h
      exact hij (Fin.ext (by omega))
  · rw [hCubeEq]
    ext x
    simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_append, hPart_plus.2.2, hPart_minus.2.2]
    constructor
    · rintro (⟨H, hH, hx⟩ | ⟨C, hC, hx⟩)
      · exact ⟨H, Or.inl hH, hx⟩
      · exact ⟨C, Or.inr hC, hx⟩
    · rintro ⟨H, hH | hC, hx⟩
      · exact Or.inl ⟨H, hH, hx⟩
      · exact Or.inr ⟨H, hC, hx⟩
  · intro H hH
    rcases List.mem_append.mp hH with hp | hm
    · exact hAff_plus_full H hp
    · exact hAff_minus_full H hm


theorem pbtc_cone_tet_homogenized_ray_pa : (∀ (R : ℝ), 0 < R → ∀ (planes : List (R3 × ℝ)),
      ∃ cells : List PolyCell3,
        IsPolyCellPartition (closedCube3 R) cells ∧
        ∀ H ∈ cells, ∀ p ∈ planes,
          (∀ x ∈ polyCellSet H, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet H, p.2 ≤ inner ℝ p.1 x)) →
    ∀ (N : ℕ) (X_plus D₀ : Set (Fin N → ℝ))
      (φ_plus : (Fin N → ℝ) → R3) (ψ_plus : R3 → (Fin N → ℝ))
      (c₀ c₁ c₂ : Fin N) (t_M : Fin N × Fin N × Fin N × Fin N),
      D₀ ⊆ X_plus →
      (∀ w ∈ X_plus, ψ_plus (φ_plus w) = w) →
      φ_plus '' D₀ = {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} →
      ({c₀, c₁, c₂} : Finset (Fin N)).card = 3 →
      ({c₀, c₁, c₂} : Finset (Fin N)) ⊆ zhTetFinset t_M →
      zhSimplexCarrier N {c₀, c₁, c₂} ⊆ D₀ →
      IsPiecewiseAffineMapOn stdTetSet3 (φ_plus ∘ zhStdTetEmbed N t_M) →
      let y_cone := pbtcHCP_ConeRayMap φ_plus c₀ c₁ c₂
      IsPiecewiseAffineMapOn stdTetSet3 y_cone ∧
      Set.InjOn y_cone stdTetSet3 ∧
      Set.MapsTo y_cone stdTetSet3 pbtcHCP_PyrMinusSet :=
by
  classical
  intro hArr N X_plus D₀ φ_plus ψ_plus c₀ c₁ c₂ t_M
    hSub_D0 hLeft_p hImgD0_p hCard3 hSub_tM hSub_c_D0 hPA_tM
  dsimp only
  let y_cone : R3 → R3 := pbtcHCP_ConeRayMap φ_plus c₀ c₁ c₂
  change IsPiecewiseAffineMapOn stdTetSet3 y_cone ∧
    Set.InjOn y_cone stdTetSet3 ∧
    Set.MapsTo y_cone stdTetSet3 pbtcHCP_PyrMinusSet
  let a_bot : R3 := BraidClosure.mkR3 0 0 (-1)
  let one_vec : R3 := BraidClosure.mkR3 1 1 1

  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have ha_bot0 : a_bot 0 = 0 := rfl
  have ha_bot1 : a_bot 1 = 0 := rfl
  have ha_bot2 : a_bot 2 = -1 := rfl

  have hForallFin3 : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ i : Fin 3, P i := by
    intro P h0 h1 h2 i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hR3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hInnerMkR3 : ∀ (a b c : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 a b c) x = a * x 0 + b * x 1 + c * x 2 := by
    intro a b c x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change x 0 * a + x 1 * b + x 2 * c = a * x 0 + b * x 1 + c * x 2
    ring

  have hCoord_le_norm : ∀ (u : R3) (i : Fin 3), |u i| ≤ ‖u‖ := by
    intro u i
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i

  have hNorm_le_two_sup : ∀ (u : R3) (B : ℝ), 0 ≤ B → (∀ i : Fin 3, |u i| ≤ B) → ‖u‖ ≤ 2 * B := by
    intro u B hB hle
    have hsq : ∀ i : Fin 3, |u i| ^ 2 ≤ B ^ 2 := by
      intro i; have hi := hle i; have h0 : 0 ≤ |u i| := abs_nonneg _; nlinarith
    have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖u.ofLp 0‖ ^ 2 = |u 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖u.ofLp 1‖ ^ 2 = |u 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖u.ofLp 2‖ ^ 2 = |u 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖u‖ := norm_nonneg u
    nlinarith

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  let mkLin3 (row0 row1 row2 : R3) : R3 →ₗ[ℝ] R3 :=
    { toFun := fun u => BraidClosure.mkR3 (inner ℝ row0 u) (inner ℝ row1 u) (inner ℝ row2 u)
      map_add' := fun u v => by
        ext i
        fin_cases i <;> simp [BraidClosure.mkR3, inner_add_right]
      map_smul' := fun r u => by
        ext i
        fin_cases i <;> simp [BraidClosure.mkR3, real_inner_smul_right] }

  
  have hc0_not_mem : c₀ ∉ ({c₁, c₂} : Finset (Fin N)) := by
    intro hmem
    have heq : ({c₀, c₁, c₂} : Finset (Fin N)) = {c₁, c₂} := Finset.insert_eq_of_mem hmem
    have hle : ({c₁, c₂} : Finset (Fin N)).card ≤ 2 := by
      calc ({c₁, c₂} : Finset (Fin N)).card
          ≤ ({c₂} : Finset (Fin N)).card + 1 := Finset.card_insert_le c₁ {c₂}
        _ = 2 := by rw [Finset.card_singleton]
    rw [heq] at hCard3
    omega
  have hc01 : c₀ ≠ c₁ := fun h => hc0_not_mem (by simp [h])
  have hc02 : c₀ ≠ c₂ := fun h => hc0_not_mem (by simp [h])
  have hc12 : c₁ ≠ c₂ := by
    intro h
    subst h
    have heq : ({c₀, c₁, c₁} : Finset (Fin N)) = {c₀, c₁} := by simp
    have hle : ({c₀, c₁} : Finset (Fin N)).card ≤ 2 := by
      calc ({c₀, c₁} : Finset (Fin N)).card
          ≤ ({c₁} : Finset (Fin N)).card + 1 := Finset.card_insert_le c₀ {c₁}
        _ = 2 := by rw [Finset.card_singleton]
    rw [heq] at hCard3
    omega

  let s_fn : R3 → ℝ := fun u => u 0 + u 1 + u 2
  let z_ray : R3 → (Fin N → ℝ) := fun u =>
    ((s_fn u)⁻¹ * u 0) • Pi.single c₀ (1 : ℝ) +
    ((s_fn u)⁻¹ * u 1) • Pi.single c₁ (1 : ℝ) +
    ((s_fn u)⁻¹ * u 2) • Pi.single c₂ (1 : ℝ)

  have hy_cone_eq : ∀ u : R3, y_cone u =
      if s_fn u ≤ 0 then a_bot
      else BraidClosure.mkR3 (s_fn u * (φ_plus (z_ray u)) 0)
        (s_fn u * (φ_plus (z_ray u)) 1) (s_fn u - 1) :=
    fun _ => rfl

  have hSingleNe : ∀ {c i : Fin N}, i ≠ c → (Pi.single c (1 : ℝ) : Fin N → ℝ) i = 0 :=
    fun h => Pi.single_eq_of_ne (M := fun _ => ℝ) h (1 : ℝ)

  have hz_c0 : ∀ u : R3, z_ray u c₀ = (s_fn u)⁻¹ * u 0 := by
    intro u
    dsimp only [z_ray, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Pi.single_eq_same, hSingleNe hc01, hSingleNe hc02]
    ring
  have hz_c1 : ∀ u : R3, z_ray u c₁ = (s_fn u)⁻¹ * u 1 := by
    intro u
    dsimp only [z_ray, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hSingleNe hc01.symm, Pi.single_eq_same, hSingleNe hc12]
    ring
  have hz_c2 : ∀ u : R3, z_ray u c₂ = (s_fn u)⁻¹ * u 2 := by
    intro u
    dsimp only [z_ray, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hSingleNe hc02.symm, hSingleNe hc12.symm, Pi.single_eq_same]
    ring

  have hSumSingle : ∀ c : Fin N, ∑ i : Fin N, (Pi.single c (1 : ℝ) : Fin N → ℝ) i = 1 := by
    intro c
    rw [Finset.sum_eq_single c]
    · exact Pi.single_eq_same (M := fun _ => ℝ) c (1 : ℝ)
    · intro b _ hbc; exact hSingleNe hbc
    · intro hc; exact False.elim (hc (Finset.mem_univ c))

  have hz_mem_D0 : ∀ {u : R3}, u ∈ stdTetSet3 → 0 < s_fn u →
      z_ray u ∈ D₀ ∧
      |(φ_plus (z_ray u)) 0| ≤ 1 ∧
      |(φ_plus (z_ray u)) 1| ≤ 1 ∧
      (φ_plus (z_ray u)) 2 = 0 := by
    intro u hu hs
    rcases hu with ⟨hu0, hu1, hu2, _⟩
    have hsinv : 0 ≤ (s_fn u)⁻¹ := inv_nonneg.mpr (le_of_lt hs)
    have hSingleNonneg : ∀ (c i : Fin N), 0 ≤ (Pi.single c (1 : ℝ) : Fin N → ℝ) i := by
      intro c i
      by_cases h : i = c
      · rw [h, Pi.single_eq_same]; norm_num
      · rw [hSingleNe h]
    have hz_carr : z_ray u ∈ zhSimplexCarrier N {c₀, c₁, c₂} := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        dsimp only [z_ray, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have t0 := mul_nonneg (mul_nonneg hsinv hu0) (hSingleNonneg c₀ i)
        have t1 := mul_nonneg (mul_nonneg hsinv hu1) (hSingleNonneg c₁ i)
        have t2 := mul_nonneg (mul_nonneg hsinv hu2) (hSingleNonneg c₂ i)
        linarith
      · dsimp only [z_ray]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hSumSingle, mul_one]
        have hsum_eq : (s_fn u)⁻¹ * u 0 + (s_fn u)⁻¹ * u 1 + (s_fn u)⁻¹ * u 2 =
            (s_fn u)⁻¹ * s_fn u := by dsimp [s_fn]; ring
        rw [hsum_eq]
        exact inv_mul_cancel₀ (ne_of_gt hs)
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rcases hi with ⟨hi0, hi1, hi2⟩
        dsimp only [z_ray, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hSingleNe hi0, hSingleNe hi1, hSingleNe hi2]
        ring
    have hzD : z_ray u ∈ D₀ := hSub_c_D0 hz_carr
    have hp_mem : φ_plus (z_ray u) ∈ {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} := by
      rw [← hImgD0_p]
      exact Set.mem_image_of_mem φ_plus hzD
    exact ⟨hzD, hp_mem.1 0, hp_mem.1 1, hp_mem.2⟩

  have hy_coord2 : ∀ {u : R3}, u ∈ stdTetSet3 → (y_cone u) 2 = s_fn u - 1 := by
    intro u hu
    rcases hu with ⟨hu0, hu1, hu2, _⟩
    rw [hy_cone_eq]
    by_cases hs : s_fn u ≤ 0
    · rw [if_pos hs, ha_bot2]
      have hs0 : s_fn u = 0 := by dsimp [s_fn] at hs ⊢; linarith
      rw [hs0]; norm_num
    · rw [if_neg hs, hMk2]

  have hMaps_ycone : Set.MapsTo y_cone stdTetSet3 pbtcHCP_PyrMinusSet := by
    intro u hu
    rcases hu with ⟨hu0, hu1, hu2, husum⟩
    rw [hy_cone_eq]
    by_cases hs : s_fn u ≤ 0
    · rw [if_pos hs]
      change -1 ≤ a_bot 2 ∧ a_bot 2 ≤ 0 ∧ max (|a_bot 0|) (|a_bot 1|) ≤ 1 + a_bot 2
      rw [ha_bot0, ha_bot1, ha_bot2]
      norm_num
    · rw [if_neg hs]
      have hs_pos : 0 < s_fn u := not_le.mp hs
      have hs_le1 : s_fn u ≤ 1 := husum
      obtain ⟨_, hp0, hp1, _⟩ := hz_mem_D0 ⟨hu0, hu1, hu2, husum⟩ hs_pos
      refine ⟨by change -1 ≤ s_fn u - 1; linarith,
              by change s_fn u - 1 ≤ 0; linarith, ?_⟩
      change max (|s_fn u * (φ_plus (z_ray u)) 0|) (|s_fn u * (φ_plus (z_ray u)) 1|) ≤
        1 + (s_fn u - 1)
      rw [abs_mul, abs_mul, abs_of_pos hs_pos]
      have hb0 : s_fn u * |(φ_plus (z_ray u)) 0| ≤ s_fn u * 1 :=
        mul_le_mul_of_nonneg_left hp0 (le_of_lt hs_pos)
      have hb1 : s_fn u * |(φ_plus (z_ray u)) 1| ≤ s_fn u * 1 :=
        mul_le_mul_of_nonneg_left hp1 (le_of_lt hs_pos)
      exact max_le (by linarith) (by linarith)

  have hInj_ycone : Set.InjOn y_cone stdTetSet3 := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have hs_eq : s_fn u₁ = s_fn u₂ := by
      have h2 := congrArg (fun x : R3 => x 2) hEq
      rw [hy_coord2 hu₁, hy_coord2 hu₂] at h2
      linarith
    rcases hu₁ with ⟨hu1_0, hu1_1, hu1_2, hu1_sum⟩
    rcases hu₂ with ⟨hu2_0, hu2_1, hu2_2, hu2_sum⟩
    by_cases hs₁ : s_fn u₁ ≤ 0
    · have hs₂ : s_fn u₂ ≤ 0 := hs_eq ▸ hs₁
      dsimp [s_fn] at hs₁ hs₂
      ext i
      fin_cases i <;> dsimp <;> linarith
    · have hs₂ : ¬ (s_fn u₂ ≤ 0) := hs_eq ▸ hs₁
      have hs_pos : 0 < s_fn u₁ := not_le.mp hs₁
      have hs_ne : s_fn u₁ ≠ 0 := ne_of_gt hs_pos
      have hs₂_pos : 0 < s_fn u₂ := not_le.mp hs₂
      obtain ⟨hz₁D, _, _, hp₁_2⟩ := hz_mem_D0 ⟨hu1_0, hu1_1, hu1_2, hu1_sum⟩ hs_pos
      obtain ⟨hz₂D, _, _, hp₂_2⟩ := hz_mem_D0 ⟨hu2_0, hu2_1, hu2_2, hu2_sum⟩ hs₂_pos
      rw [hy_cone_eq u₁, hy_cone_eq u₂, if_neg hs₁, if_neg hs₂, ← hs_eq] at hEq
      have h0 := congrArg (fun x : R3 => x 0) hEq
      have h1 := congrArg (fun x : R3 => x 1) hEq
      rw [hMk0, hMk0] at h0
      rw [hMk1, hMk1] at h1
      have hp0_eq : (φ_plus (z_ray u₁)) 0 = (φ_plus (z_ray u₂)) 0 :=
        mul_left_cancel₀ hs_ne h0
      have hp1_eq : (φ_plus (z_ray u₁)) 1 = (φ_plus (z_ray u₂)) 1 :=
        mul_left_cancel₀ hs_ne h1
      have hp_eq : φ_plus (z_ray u₁) = φ_plus (z_ray u₂) := by
        ext i
        fin_cases i
        · exact hp0_eq
        · exact hp1_eq
        · exact hp₁_2.trans hp₂_2.symm
      have hz_eq : z_ray u₁ = z_ray u₂ := by
        calc z_ray u₁
            = ψ_plus (φ_plus (z_ray u₁)) := (hLeft_p _ (hSub_D0 hz₁D)).symm
          _ = ψ_plus (φ_plus (z_ray u₂)) := by rw [hp_eq]
          _ = z_ray u₂ := hLeft_p _ (hSub_D0 hz₂D)
      have hc0_eq := congrFun hz_eq c₀
      have hc1_eq := congrFun hz_eq c₁
      have hc2_eq := congrFun hz_eq c₂
      rw [hz_c0, hz_c0, ← hs_eq] at hc0_eq
      rw [hz_c1, hz_c1, ← hs_eq] at hc1_eq
      rw [hz_c2, hz_c2, ← hs_eq] at hc2_eq
      have hu0_eq : u₁ 0 = u₂ 0 := by
        calc u₁ 0 = s_fn u₁ * ((s_fn u₁)⁻¹ * u₁ 0) := (mul_inv_cancel_left₀ hs_ne _).symm
          _ = s_fn u₁ * ((s_fn u₁)⁻¹ * u₂ 0) := by rw [hc0_eq]
          _ = u₂ 0 := mul_inv_cancel_left₀ hs_ne _
      have hu1_eq : u₁ 1 = u₂ 1 := by
        calc u₁ 1 = s_fn u₁ * ((s_fn u₁)⁻¹ * u₁ 1) := (mul_inv_cancel_left₀ hs_ne _).symm
          _ = s_fn u₁ * ((s_fn u₁)⁻¹ * u₂ 1) := by rw [hc1_eq]
          _ = u₂ 1 := mul_inv_cancel_left₀ hs_ne _
      have hu2_eq : u₁ 2 = u₂ 2 := by
        calc u₁ 2 = s_fn u₁ * ((s_fn u₁)⁻¹ * u₁ 2) := (mul_inv_cancel_left₀ hs_ne _).symm
          _ = s_fn u₁ * ((s_fn u₁)⁻¹ * u₂ 2) := by rw [hc2_eq]
          _ = u₂ 2 := mul_inv_cancel_left₀ hs_ne _
      ext i
      fin_cases i
      · exact hu0_eq
      · exact hu1_eq
      · exact hu2_eq

  
  let g_tM : R3 → R3 := φ_plus ∘ zhStdTetEmbed N t_M
  obtain ⟨hCont_g, cells_tM, hPart_tM, hAff_tM⟩ := hPA_tM
  let q_vert : Fin N → R3 := fun c =>
    if c = t_M.1 then BraidClosure.mkR3 0 0 0
    else if c = t_M.2.1 then BraidClosure.mkR3 1 0 0
    else if c = t_M.2.2.1 then BraidClosure.mkR3 0 1 0
    else BraidClosure.mkR3 0 0 1

  have hEmbed_apply : ∀ v : R3, zhStdTetEmbed N t_M v =
      (1 - v 0 - v 1 - v 2) • Pi.single t_M.1 (1 : ℝ) +
      v 0 • Pi.single t_M.2.1 (1 : ℝ) +
      v 1 • Pi.single t_M.2.2.1 (1 : ℝ) +
      v 2 • Pi.single t_M.2.2.2 (1 : ℝ) := by
    intro v
    unfold zhStdTetEmbed zhTetBaryComb
    simp

  have hq_vert_spec : ∀ c ∈ zhTetFinset t_M,
      q_vert c ∈ stdTetSet3 ∧ zhStdTetEmbed N t_M (q_vert c) = Pi.single c (1 : ℝ) := by
    intro c hc
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hc
    dsimp only [q_vert]
    by_cases h1 : c = t_M.1
    · rw [if_pos h1, h1]
      refine ⟨by simp [stdTetSet3, BraidClosure.mkR3], ?_⟩
      rw [hEmbed_apply, hMk0, hMk1, hMk2]; simp
    · rw [if_neg h1]
      by_cases h2 : c = t_M.2.1
      · rw [if_pos h2, h2]
        refine ⟨by simp [stdTetSet3, BraidClosure.mkR3], ?_⟩
        rw [hEmbed_apply, hMk0, hMk1, hMk2]; simp
      · rw [if_neg h2]
        by_cases h3 : c = t_M.2.2.1
        · rw [if_pos h3, h3]
          refine ⟨by simp [stdTetSet3, BraidClosure.mkR3], ?_⟩
          rw [hEmbed_apply, hMk0, hMk1, hMk2]; simp
        · rw [if_neg h3]
          have h4 : c = t_M.2.2.2 := by
            rcases hc with rfl | rfl | rfl | h4
            · exact absurd rfl h1
            · exact absurd rfl h2
            · exact absurd rfl h3
            · exact h4
          rw [h4]
          refine ⟨by simp [stdTetSet3, BraidClosure.mkR3], ?_⟩
          rw [hEmbed_apply, hMk0, hMk1, hMk2]; simp

  let q₀ : R3 := q_vert c₀
  let q₁ : R3 := q_vert c₁
  let q₂ : R3 := q_vert c₂
  have hq0 : q₀ ∈ stdTetSet3 ∧ zhStdTetEmbed N t_M q₀ = Pi.single c₀ (1 : ℝ) :=
    hq_vert_spec c₀ (hSub_tM (by simp))
  have hq1 : q₁ ∈ stdTetSet3 ∧ zhStdTetEmbed N t_M q₁ = Pi.single c₁ (1 : ℝ) :=
    hq_vert_spec c₁ (hSub_tM (by simp))
  have hq2 : q₂ ∈ stdTetSet3 ∧ zhStdTetEmbed N t_M q₂ = Pi.single c₂ (1 : ℝ) :=
    hq_vert_spec c₂ (hSub_tM (by simp))

  let L_q : R3 → R3 := fun u => u 0 • q₀ + u 1 • q₁ + u 2 • q₂
  let v_ray : R3 → R3 := fun u => (s_fn u)⁻¹ • L_q u

  have hv_ray_props : ∀ {u : R3}, u ∈ stdTetSet3 → 0 < s_fn u →
      v_ray u ∈ stdTetSet3 ∧ φ_plus (z_ray u) = g_tM (v_ray u) := by
    intro u hu hs
    rcases hu with ⟨hu0, hu1, hu2, _⟩
    have hs_ne : s_fn u ≠ 0 := ne_of_gt hs
    have hsinv : 0 ≤ (s_fn u)⁻¹ := inv_nonneg.mpr (le_of_lt hs)
    let α₀ : ℝ := (s_fn u)⁻¹ * u 0
    let α₁ : ℝ := (s_fn u)⁻¹ * u 1
    let α₂ : ℝ := (s_fn u)⁻¹ * u 2
    have hα0 : 0 ≤ α₀ := mul_nonneg hsinv hu0
    have hα1 : 0 ≤ α₁ := mul_nonneg hsinv hu1
    have hα2 : 0 ≤ α₂ := mul_nonneg hsinv hu2
    have hα_sum : α₀ + α₁ + α₂ = 1 := by
      have hsum_eq : α₀ + α₁ + α₂ = (s_fn u)⁻¹ * s_fn u := by dsimp [α₀, α₁, α₂, s_fn]; ring
      rw [hsum_eq]; exact inv_mul_cancel₀ hs_ne
    have hv_coord : ∀ j : Fin 3, (v_ray u) j = α₀ * q₀ j + α₁ * q₁ j + α₂ * q₂ j := by
      intro j
      dsimp only [v_ray, L_q, α₀, α₁, α₂]
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      ring
    rcases hq0.1 with ⟨hq0_0, hq0_1, hq0_2, hq0_s⟩
    rcases hq1.1 with ⟨hq1_0, hq1_1, hq1_2, hq1_s⟩
    rcases hq2.1 with ⟨hq2_0, hq2_1, hq2_2, hq2_s⟩
    have hv_tet : v_ray u ∈ stdTetSet3 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hv_coord 0]; nlinarith
      · rw [hv_coord 1]; nlinarith
      · rw [hv_coord 2]; nlinarith
      · rw [hv_coord 0, hv_coord 1, hv_coord 2]; nlinarith
    have hv_embed : zhStdTetEmbed N t_M (v_ray u) = z_ray u := by
      have hrem : 1 - (v_ray u) 0 - (v_ray u) 1 - (v_ray u) 2 =
          α₀ * (1 - q₀ 0 - q₀ 1 - q₀ 2) +
          α₁ * (1 - q₁ 0 - q₁ 1 - q₁ 2) +
          α₂ * (1 - q₂ 0 - q₂ 1 - q₂ 2) := by
        calc 1 - (v_ray u) 0 - (v_ray u) 1 - (v_ray u) 2
            = (α₀ + α₁ + α₂) - (α₀ * q₀ 0 + α₁ * q₁ 0 + α₂ * q₂ 0) -
                (α₀ * q₀ 1 + α₁ * q₁ 1 + α₂ * q₂ 1) -
                (α₀ * q₀ 2 + α₁ * q₁ 2 + α₂ * q₂ 2) := by
                rw [← hα_sum, hv_coord 0, hv_coord 1, hv_coord 2]
          _ = α₀ * (1 - q₀ 0 - q₀ 1 - q₀ 2) +
                α₁ * (1 - q₁ 0 - q₁ 1 - q₁ 2) +
                α₂ * (1 - q₂ 0 - q₂ 1 - q₂ 2) := by ring
      have h_aff : zhStdTetEmbed N t_M (v_ray u) =
          α₀ • zhStdTetEmbed N t_M q₀ +
          α₁ • zhStdTetEmbed N t_M q₁ +
          α₂ • zhStdTetEmbed N t_M q₂ := by
        ext k
        rw [hEmbed_apply (v_ray u), hEmbed_apply q₀, hEmbed_apply q₁, hEmbed_apply q₂]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hrem, hv_coord 0, hv_coord 1, hv_coord 2]
        ring
      rw [h_aff, hq0.2, hq1.2, hq2.2]
    refine ⟨hv_tet, ?_⟩
    dsimp only [g_tM, Function.comp_apply]
    rw [hv_embed]

  have hCont_s : Continuous s_fn :=
    ((hCont_coord 0).add (hCont_coord 1)).add (hCont_coord 2)
  have hCont_Lq : Continuous L_q :=
    (((hCont_coord 0).smul continuous_const).add
      ((hCont_coord 1).smul continuous_const)).add
      ((hCont_coord 2).smul continuous_const)

  have hCont_ycone : ContinuousOn y_cone stdTetSet3 := by
    intro u₀ hu₀
    have hs₀_nonneg : 0 ≤ s_fn u₀ := by
      rcases hu₀ with ⟨h0, h1, h2, _⟩; dsimp [s_fn]; linarith
    rcases eq_or_lt_of_le hs₀_nonneg with hs₀_zero | hs₀_pos
    · have hs₀_eq : s_fn u₀ = 0 := hs₀_zero.symm
      have hu₀_coords : u₀ 0 = 0 ∧ u₀ 1 = 0 ∧ u₀ 2 = 0 := by
        rcases hu₀ with ⟨h0, h1, h2, _⟩
        dsimp [s_fn] at hs₀_eq
        exact ⟨by linarith, by linarith, by linarith⟩
      have hy₀ : y_cone u₀ = a_bot := by
        rw [hy_cone_eq, if_pos (le_of_eq hs₀_eq)]
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨ε / 6, by linarith, ?_⟩
      intro u hu hdist
      rw [hy₀, dist_eq_norm]
      rw [dist_eq_norm] at hdist
      have hu_le_norm : ∀ i : Fin 3, u i ≤ ‖u - u₀‖ := by
        intro i
        have hi0 : u₀ i = 0 := by
          fin_cases i
          · exact hu₀_coords.1
          · exact hu₀_coords.2.1
          · exact hu₀_coords.2.2
        have h1 : u i ≤ |(u - u₀) i| := by
          change u i ≤ |u i - u₀ i|
          rw [hi0, sub_zero]
          exact le_abs_self _
        exact le_trans h1 (hCoord_le_norm (u - u₀) i)
      have hs_nonneg : 0 ≤ s_fn u := by
        rcases hu with ⟨h0, h1, h2, _⟩; dsimp [s_fn]; linarith
      have hs_le_3norm : s_fn u ≤ 3 * ‖u - u₀‖ := by
        have h0 := hu_le_norm 0; have h1 := hu_le_norm 1; have h2 := hu_le_norm 2
        dsimp [s_fn]; linarith
      have hy_mem : y_cone u ∈ pbtcHCP_PyrMinusSet := hMaps_ycone hu
      have hy2 : (y_cone u) 2 = s_fn u - 1 := hy_coord2 hu
      have hmax_le : max (|(y_cone u) 0|) (|(y_cone u) 1|) ≤ s_fn u := by
        have hm := hy_mem.2.2
        linarith [hy2]
      have hdiff_le : ∀ i : Fin 3, |(y_cone u - a_bot) i| ≤ s_fn u := by
        refine hForallFin3 ?_ ?_ ?_
        · change |(y_cone u) 0 - a_bot 0| ≤ s_fn u
          rw [ha_bot0, sub_zero]; exact le_trans (le_max_left _ _) hmax_le
        · change |(y_cone u) 1 - a_bot 1| ≤ s_fn u
          rw [ha_bot1, sub_zero]; exact le_trans (le_max_right _ _) hmax_le
        · change |(y_cone u) 2 - a_bot 2| ≤ s_fn u
          rw [ha_bot2, hy2]
          have hsub : s_fn u - 1 - (-1) = s_fn u := by ring
          rw [hsub, abs_of_nonneg hs_nonneg]
      have hnorm_le : ‖y_cone u - a_bot‖ ≤ 2 * s_fn u :=
        hNorm_le_two_sup (y_cone u - a_bot) (s_fn u) hs_nonneg hdiff_le
      linarith
    · let U_pos : Set R3 := {u : R3 | 0 < s_fn u}
      have hOpen_Upos : IsOpen U_pos := isOpen_lt continuous_const hCont_s
      let S_pos : Set R3 := stdTetSet3 ∩ U_pos
      have hCont_vray : ContinuousOn v_ray S_pos :=
        (hCont_s.continuousOn.inv₀ (fun _ h => ne_of_gt h.2)).smul hCont_Lq.continuousOn
      have hMaps_vray : Set.MapsTo v_ray S_pos stdTetSet3 :=
        fun _ h => (hv_ray_props h.1 h.2).1
      let p_fn : R3 → R3 := g_tM ∘ v_ray
      have hCont_pfn : ContinuousOn p_fn S_pos := hCont_g.comp hCont_vray hMaps_vray
      let f_pos : R3 → R3 := fun u =>
        BraidClosure.mkR3 (s_fn u * (p_fn u) 0) (s_fn u * (p_fn u) 1) (s_fn u - 1)
      have hCont_fpos : ContinuousOn f_pos S_pos := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn
          (continuousOn_pi.mpr fun i => ?_)
        fin_cases i <;> dsimp [BraidClosure.mkR3]
        · exact hCont_s.continuousOn.mul ((hCont_coord 0).comp_continuousOn hCont_pfn)
        · exact hCont_s.continuousOn.mul ((hCont_coord 1).comp_continuousOn hCont_pfn)
        · exact hCont_s.continuousOn.sub continuousOn_const
      have hEqOn_Spos : Set.EqOn y_cone f_pos S_pos := by
        intro u hu
        rw [hy_cone_eq, if_neg (not_le.mpr hu.2), (hv_ray_props hu.1 hu.2).2]
        rfl
      have hCWA_inter : ContinuousWithinAt y_cone S_pos u₀ :=
        (hCont_fpos.congr hEqOn_Spos) u₀ ⟨hu₀, hs₀_pos⟩
      exact (continuousWithinAt_inter (hOpen_Upos.mem_nhds hs₀_pos)).mp hCWA_inter

  
  let planes_Tbdry : List (R3 × ℝ) :=
    [(BraidClosure.mkR3 (-1) 0 0, 0),
     (BraidClosure.mkR3 0 (-1) 0, 0),
     (BraidClosure.mkR3 0 0 (-1), 0),
     (one_vec, 1)]

  have hTetEqCell : polyCellSet planes_Tbdry = stdTetSet3 := by
    ext u
    simp only [polyCellSet, planes_Tbdry, one_vec, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, stdTetSet3, Set.mem_setOf_eq, hInnerMkR3]
    constructor
    · rintro ⟨h0, h1, h2, hsum⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h0, h1, h2, hsum⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

  have hTetSubCube : stdTetSet3 ⊆ closedCube3 1 := by
    rintro u ⟨hu0, hu1, hu2, husum⟩
    refine hForallFin3 ?_ ?_ ?_
    · rw [abs_le]; exact ⟨by linarith, by linarith⟩
    · rw [abs_le]; exact ⟨by linarith, by linarith⟩
    · rw [abs_le]; exact ⟨by linarith, by linarith⟩

  let homNormal : R3 × ℝ → R3 := fun p =>
    BraidClosure.mkR3 (inner ℝ p.1 q₀ - p.2) (inner ℝ p.1 q₁ - p.2) (inner ℝ p.1 q₂ - p.2)

  have hHomInner : ∀ (p : R3 × ℝ) (u : R3),
      inner ℝ (homNormal p) u = inner ℝ p.1 (L_q u) - p.2 * s_fn u := by
    intro p u
    dsimp only [homNormal, L_q, s_fn]
    rw [hInnerMkR3, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
    ring

  let planes_hom : List (R3 × ℝ) :=
    cells_tM.flatMap (fun H => H.map (fun p => (homNormal p, (0 : ℝ))))
  let planes_tet : List (R3 × ℝ) := planes_Tbdry ++ planes_hom
  obtain ⟨cells_all, hPart_all, hSign_all⟩ := hArr 1 zero_lt_one planes_tet
  let pred_tet : PolyCell3 → Bool :=
    fun C => @decide (polyCellSet C ⊆ stdTetSet3) (Classical.propDecidable _)
  let cells_cone : List PolyCell3 := cells_all.filter pred_tet

  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq]; exact isClosed_univ
    | cons p ps ih =>
      have hEq : polyCellSet (p :: ps) =
          {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet ps := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id)
        continuous_const).inter ih

  have hClosedUnion : ∀ L : List PolyCell3,
      IsClosed {u : R3 | ∃ C ∈ L, u ∈ polyCellSet C} := by
    intro L
    induction L with
    | nil =>
      have hEq : {u : R3 | ∃ C ∈ ([] : List PolyCell3), u ∈ polyCellSet C} = ∅ := by
        ext u; simp
      rw [hEq]; exact isClosed_empty
    | cons C Cs ih =>
      have hEq : {u : R3 | ∃ C' ∈ C :: Cs, u ∈ polyCellSet C'} =
          polyCellSet C ∪ {u : R3 | ∃ C' ∈ Cs, u ∈ polyCellSet C'} := by
        ext u; simp [List.mem_cons, or_and_right, exists_or]
      rw [hEq]
      exact (hClosedCell C).union ih

  have hPart_cone : IsPolyCellPartition stdTetSet3 cells_cone := by
    refine ⟨?_, ?_, ?_⟩
    · intro C hC
      exact hPart_all.1 C (List.mem_filter.mp hC).1
    · let R_disj : PolyCell3 → PolyCell3 → Prop :=
        fun C₁ C₂ => Disjoint (interior (polyCellSet C₁)) (interior (polyCellSet C₂))
      have hPW_all : List.Pairwise R_disj cells_all := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        exact hPart_all.2.1 ⟨i, hi⟩ ⟨j, hj⟩ (fun hEq => Nat.ne_of_lt hij (Fin.mk.inj hEq))
      have hPW_cone : List.Pairwise R_disj cells_cone :=
        List.Pairwise.filter pred_tet hPW_all
      intro i j hij
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact (List.pairwise_iff_getElem.mp hPW_cone) i.val j.val i.isLt j.isLt hlt
      · exact ((List.pairwise_iff_getElem.mp hPW_cone) j.val i.val j.isLt i.isLt hgt).symm
    · have hStrictIn : ∀ w : R3, 0 < w 0 → 0 < w 1 → 0 < w 2 → w 0 + w 1 + w 2 < 1 →
          w ∈ {u : R3 | ∃ C ∈ cells_cone, u ∈ polyCellSet C} := by
        intro w hw0 hw1 hw2 hwsum
        have hw_cube : w ∈ closedCube3 1 :=
          hTetSubCube ⟨le_of_lt hw0, le_of_lt hw1, le_of_lt hw2, le_of_lt hwsum⟩
        have hw_all : w ∈ {u : R3 | ∃ C ∈ cells_all, u ∈ polyCellSet C} := by
          rwa [← hPart_all.2.2]
        obtain ⟨C, hC_all, hwC⟩ := hw_all
        have hC_sub : polyCellSet C ⊆ stdTetSet3 := by
          rw [← hTetEqCell]
          intro x hx p hp
          have hp_tet : p ∈ planes_tet := List.mem_append_left _ hp
          have hw_lt : inner ℝ p.1 w < p.2 := by
            simp only [planes_Tbdry, one_vec, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl <;> rw [hInnerMkR3] <;> linarith
          rcases hSign_all C hC_all p hp_tet with hLe | hGe
          · exact hLe x hx
          · exfalso; linarith [hGe w hwC]
        have hC_cone : C ∈ cells_cone := by
          refine List.mem_filter.mpr ⟨hC_all, ?_⟩
          simpa only [pred_tet, decide_eq_true_eq] using hC_sub
        exact ⟨C, hC_cone, hwC⟩
      apply Set.Subset.antisymm
      · intro u hu
        rw [← (hClosedUnion cells_cone).closure_eq, Metric.mem_closure_iff]
        intro ε hε
        let u_c : R3 := BraidClosure.mkR3 (1 / 8) (1 / 8) (1 / 8)
        have hdiff_bound : ‖u - u_c‖ ≤ 2 * 2 := by
          refine hNorm_le_two_sup (u - u_c) 2 (by norm_num) ?_
          have h0 := abs_le.mp (hTetSubCube hu 0)
          have h1 := abs_le.mp (hTetSubCube hu 1)
          have h2 := abs_le.mp (hTetSubCube hu 2)
          refine hForallFin3 ?_ ?_ ?_
          · change |u 0 - u_c 0| ≤ 2; dsimp only [u_c]; rw [hMk0, abs_le]; exact ⟨by linarith, by linarith⟩
          · change |u 1 - u_c 1| ≤ 2; dsimp only [u_c]; rw [hMk1, abs_le]; exact ⟨by linarith, by linarith⟩
          · change |u 2 - u_c 2| ≤ 2; dsimp only [u_c]; rw [hMk2, abs_le]; exact ⟨by linarith, by linarith⟩
        let θ : ℝ := min (1 / 2) (ε / 5)
        have hθ_pos : 0 < θ := lt_min (by norm_num) (by linarith)
        have hθ_half : θ ≤ 1 / 2 := min_le_left _ _
        have hθ_eps : θ ≤ ε / 5 := min_le_right _ _
        let w : R3 := (1 - θ) • u + θ • u_c
        have hw_coord : ∀ i : Fin 3, w i = (1 - θ) * u i + θ * (1 / 8) := by
          refine hForallFin3 ?_ ?_ ?_
          · change (1 - θ) * u 0 + θ * u_c 0 = _; dsimp only [u_c]; rw [hMk0]
          · change (1 - θ) * u 1 + θ * u_c 1 = _; dsimp only [u_c]; rw [hMk1]
          · change (1 - θ) * u 2 + θ * u_c 2 = _; dsimp only [u_c]; rw [hMk2]
        rcases hu with ⟨hu0, hu1, hu2, husum⟩
        have hw_mem : w ∈ {x : R3 | ∃ C ∈ cells_cone, x ∈ polyCellSet C} := by
          refine hStrictIn w ?_ ?_ ?_ ?_
          · rw [hw_coord 0]; nlinarith
          · rw [hw_coord 1]; nlinarith
          · rw [hw_coord 2]; nlinarith
          · rw [hw_coord 0, hw_coord 1, hw_coord 2]; nlinarith
        refine ⟨w, hw_mem, ?_⟩
        rw [dist_eq_norm]
        have hsub_eq : u - w = θ • (u - u_c) := by
          ext i
          simp only [w, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hsub_eq, norm_smul, Real.norm_of_nonneg (le_of_lt hθ_pos)]
        nlinarith [norm_nonneg (u - u_c)]
      · rintro u ⟨C, hC, huC⟩
        have hC_sub : polyCellSet C ⊆ stdTetSet3 := by
          simpa only [pred_tet, decide_eq_true_eq] using (List.mem_filter.mp hC).2
        exact hC_sub huC

  
  have hIntSignDef : ∀ (S : Set R3) (u_star : R3) (r_star : ℝ) (w : R3),
      0 < r_star →
      Metric.ball u_star r_star ⊆ S →
      ((∀ u ∈ S, inner ℝ w u ≤ 0) ∨ (∀ u ∈ S, 0 ≤ inner ℝ w u)) →
      inner ℝ w u_star ≤ 0 →
      ∀ u ∈ S, inner ℝ w u ≤ 0 := by
    intro S u_star r_star w hr hBall hOr hStar
    rcases hOr with hLe | hGe
    · exact hLe
    · by_cases hw : w = 0
      · intro u _; rw [hw, inner_zero_left]
      · exfalso
        have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
        have hnw_ne : ‖w‖ ≠ 0 := ne_of_gt hnw
        let c : ℝ := r_star / (2 * ‖w‖)
        have hc_pos : 0 < c := div_pos hr (by linarith)
        let u' : R3 := u_star - c • w
        have hu'_ball : u' ∈ Metric.ball u_star r_star := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : u' - u_star = -(c • w) := by dsimp [u']; abel
          rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hc_pos)]
          have hmul : c * ‖w‖ = r_star / 2 := by
            dsimp [c]; field_simp [hnw_ne]
          linarith
        have h1 : 0 ≤ inner ℝ w u' := hGe u' (hBall hu'_ball)
        have h2 : inner ℝ w u' = inner ℝ w u_star - (r_star / 2) * ‖w‖ := by
          dsimp [u']
          rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
          dsimp [c]
          field_simp [hnw_ne]
        nlinarith

  refine ⟨⟨hCont_ycone, cells_cone, hPart_cone, ?_⟩, hInj_ycone, hMaps_ycone⟩
  intro C hC
  have hC_all : C ∈ cells_all := (List.mem_filter.mp hC).1
  have hC_sub : polyCellSet C ⊆ stdTetSet3 := by
    simpa only [pred_tet, decide_eq_true_eq] using (List.mem_filter.mp hC).2
  obtain ⟨u_star, hu_star_int⟩ := hPart_cone.1 C hC
  obtain ⟨r_star, hr_star, hBall_int⟩ := Metric.isOpen_iff.mp isOpen_interior u_star hu_star_int
  have hBall_C : Metric.ball u_star r_star ⊆ polyCellSet C :=
    hBall_int.trans interior_subset
  have hu_star_C : u_star ∈ polyCellSet C := interior_subset hu_star_int
  have hu_star_tet : u_star ∈ stdTetSet3 := hC_sub hu_star_C
  have hs_star : 0 < s_fn u_star := by
    let δ_e : R3 := BraidClosure.mkR3 (r_star / 4) 0 0
    have hδ_norm : ‖δ_e‖ ≤ 2 * (r_star / 4) := by
      refine hNorm_le_two_sup δ_e (r_star / 4) (by linarith) ?_
      refine hForallFin3 ?_ ?_ ?_
      · dsimp only [δ_e]; rw [hMk0, abs_of_pos (by linarith)]
      · dsimp only [δ_e]; rw [hMk1, abs_zero]; linarith
      · dsimp only [δ_e]; rw [hMk2, abs_zero]; linarith
    have hu_m_ball : u_star - δ_e ∈ Metric.ball u_star r_star := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      linarith
    have hu_m_tet : u_star - δ_e ∈ stdTetSet3 := hC_sub (hBall_C hu_m_ball)
    have h0_nonneg : 0 ≤ (u_star - δ_e) 0 := hu_m_tet.1
    change 0 ≤ u_star 0 - δ_e 0 at h0_nonneg
    dsimp only [δ_e] at h0_nonneg
    rw [hMk0] at h0_nonneg
    rcases hu_star_tet with ⟨_, hu1, hu2, _⟩
    dsimp [s_fn]
    linarith
  have hv_star_tet : v_ray u_star ∈ stdTetSet3 := (hv_ray_props hu_star_tet hs_star).1
  have hv_star_union : v_ray u_star ∈ {x : R3 | ∃ H ∈ cells_tM, x ∈ polyCellSet H} := by
    rwa [← hPart_tM.2.2]
  obtain ⟨H₀, hH₀, hv_star_H₀⟩ := hv_star_union
  have hRay_in_H₀ : ∀ u ∈ polyCellSet C, 0 < s_fn u → v_ray u ∈ polyCellSet H₀ := by
    have hSign_H₀ : ∀ p ∈ H₀, ∀ u ∈ polyCellSet C, inner ℝ (homNormal p) u ≤ 0 := by
      intro p hp
      have hp_hom : (homNormal p, (0 : ℝ)) ∈ planes_hom := by
        simp only [planes_hom, List.mem_flatMap, List.mem_map]
        exact ⟨H₀, hH₀, p, hp, rfl⟩
      have hp_tet : (homNormal p, (0 : ℝ)) ∈ planes_tet := List.mem_append_right _ hp_hom
      have hOr := hSign_all C hC_all (homNormal p, (0 : ℝ)) hp_tet
      have hStar_le : inner ℝ (homNormal p) u_star ≤ 0 := by
        rw [hHomInner]
        have hLq_eq : L_q u_star = s_fn u_star • v_ray u_star := by
          dsimp [v_ray]; rw [smul_inv_smul₀ (ne_of_gt hs_star)]
        rw [hLq_eq, real_inner_smul_right]
        have hp_v : inner ℝ p.1 (v_ray u_star) ≤ p.2 := hv_star_H₀ p hp
        nlinarith
      exact hIntSignDef (polyCellSet C) u_star r_star (homNormal p) hr_star hBall_C hOr hStar_le
    intro u huC hs_pos p hp
    have hle0 : inner ℝ (homNormal p) u ≤ 0 := hSign_H₀ p hp u huC
    rw [hHomInner] at hle0
    have hLq_le : inner ℝ p.1 (L_q u) ≤ p.2 * s_fn u := by linarith
    dsimp [v_ray]
    rw [real_inner_smul_right]
    have hsinv_nonneg : 0 ≤ (s_fn u)⁻¹ := inv_nonneg.mpr (le_of_lt hs_pos)
    calc (s_fn u)⁻¹ * inner ℝ p.1 (L_q u)
        ≤ (s_fn u)⁻¹ * (p.2 * s_fn u) := mul_le_mul_of_nonneg_left hLq_le hsinv_nonneg
      _ = p.2 * ((s_fn u)⁻¹ * s_fn u) := by ring
      _ = p.2 := by rw [inv_mul_cancel₀ (ne_of_gt hs_pos), mul_one]

  obtain ⟨A₀, hA₀⟩ := hAff_tM H₀ hH₀
  have hA₀_decomp : ∀ x : R3, A₀ x = A₀.linear x + A₀ 0 :=
    fun x => congrFun (AffineMap.decomp A₀) x
  let r₀ : R3 := A₀ q₀
  let r₁ : R3 := A₀ q₁
  let r₂ : R3 := A₀ q₂
  let row0 : R3 := BraidClosure.mkR3 (r₀ 0) (r₁ 0) (r₂ 0)
  let row1 : R3 := BraidClosure.mkR3 (r₀ 1) (r₁ 1) (r₂ 1)
  let B₀ : R3 →ᵃ[ℝ] R3 :=
    (mkLin3 row0 row1 one_vec).toAffineMap + AffineMap.const ℝ R3 a_bot
  have hB₀_0 : ∀ u : R3, (B₀ u) 0 = inner ℝ row0 u := by
    intro u
    change (BraidClosure.mkR3 (inner ℝ row0 u) (inner ℝ row1 u) (inner ℝ one_vec u)) 0 + a_bot 0 = _
    rw [hMk0, ha_bot0, add_zero]
  have hB₀_1 : ∀ u : R3, (B₀ u) 1 = inner ℝ row1 u := by
    intro u
    change (BraidClosure.mkR3 (inner ℝ row0 u) (inner ℝ row1 u) (inner ℝ one_vec u)) 1 + a_bot 1 = _
    rw [hMk1, ha_bot1, add_zero]
  have hB₀_2 : ∀ u : R3, (B₀ u) 2 = inner ℝ one_vec u - 1 := by
    intro u
    change (BraidClosure.mkR3 (inner ℝ row0 u) (inner ℝ row1 u) (inner ℝ one_vec u)) 2 + a_bot 2 = _
    rw [hMk2, ha_bot2]
    ring
  refine ⟨B₀, ?_⟩
  intro u huC
  have hu_tet : u ∈ stdTetSet3 := hC_sub huC
  rcases hu_tet with ⟨hu0, hu1, hu2, husum⟩
  rw [hy_cone_eq]
  by_cases hs : s_fn u ≤ 0
  · rw [if_pos hs]
    have hu_zero : u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 := by
      dsimp [s_fn] at hs
      exact ⟨by linarith, by linarith, by linarith⟩
    refine hR3_ext ?_ ?_ ?_
    · rw [ha_bot0, hB₀_0]
      dsimp only [row0]
      rw [hInnerMkR3, hu_zero.1, hu_zero.2.1, hu_zero.2.2]
      ring
    · rw [ha_bot1, hB₀_1]
      dsimp only [row1]
      rw [hInnerMkR3, hu_zero.1, hu_zero.2.1, hu_zero.2.2]
      ring
    · rw [ha_bot2, hB₀_2]
      dsimp only [one_vec]
      rw [hInnerMkR3, hu_zero.1, hu_zero.2.1, hu_zero.2.2]
      ring
  · rw [if_neg hs]
    have hs_pos : 0 < s_fn u := not_le.mp hs
    have hs_ne : s_fn u ≠ 0 := ne_of_gt hs_pos
    have hv_mem : v_ray u ∈ polyCellSet H₀ := hRay_in_H₀ u huC hs_pos
    have hp_eq_A₀ : φ_plus (z_ray u) = A₀ (v_ray u) := by
      rw [(hv_ray_props ⟨hu0, hu1, hu2, husum⟩ hs_pos).2]
      exact hA₀ hv_mem
    have hA₀_vray : A₀ (v_ray u) =
        ((s_fn u)⁻¹ * u 0) • r₀ + ((s_fn u)⁻¹ * u 1) • r₁ + ((s_fn u)⁻¹ * u 2) • r₂ := by
      have h1_sum : (s_fn u)⁻¹ * u 0 + (s_fn u)⁻¹ * u 1 + (s_fn u)⁻¹ * u 2 = 1 := by
        have hsum_eq : (s_fn u)⁻¹ * u 0 + (s_fn u)⁻¹ * u 1 + (s_fn u)⁻¹ * u 2 =
            (s_fn u)⁻¹ * s_fn u := by dsimp [s_fn]; ring
        rw [hsum_eq]; exact inv_mul_cancel₀ hs_ne
      rw [hA₀_decomp (v_ray u)]
      dsimp only [v_ray, L_q, r₀, r₁, r₂]
      rw [hA₀_decomp q₀, hA₀_decomp q₁, hA₀_decomp q₂]
      simp only [map_smul, map_add]
      ext j
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc (s_fn u)⁻¹ * (u 0 * (A₀.linear q₀) j + u 1 * (A₀.linear q₁) j + u 2 * (A₀.linear q₂) j) + (A₀ 0) j
          = (s_fn u)⁻¹ * (u 0 * (A₀.linear q₀) j + u 1 * (A₀.linear q₁) j + u 2 * (A₀.linear q₂) j) +
            ((s_fn u)⁻¹ * u 0 + (s_fn u)⁻¹ * u 1 + (s_fn u)⁻¹ * u 2) * (A₀ 0) j := by
              rw [h1_sum, one_mul]
        _ = (s_fn u)⁻¹ * u 0 * ((A₀.linear q₀) j + (A₀ 0) j) +
            (s_fn u)⁻¹ * u 1 * ((A₀.linear q₁) j + (A₀ 0) j) +
            (s_fn u)⁻¹ * u 2 * ((A₀.linear q₂) j + (A₀ 0) j) := by ring
    rw [hp_eq_A₀, hA₀_vray]
    refine hR3_ext ?_ ?_ ?_
    · rw [hMk0, hB₀_0]
      dsimp only [row0]
      rw [hInnerMkR3]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc s_fn u * ((s_fn u)⁻¹ * u 0 * r₀ 0 + (s_fn u)⁻¹ * u 1 * r₁ 0 + (s_fn u)⁻¹ * u 2 * r₂ 0)
          = (s_fn u * (s_fn u)⁻¹) * (r₀ 0 * u 0 + r₁ 0 * u 1 + r₂ 0 * u 2) := by ring
        _ = r₀ 0 * u 0 + r₁ 0 * u 1 + r₂ 0 * u 2 := by rw [mul_inv_cancel₀ hs_ne, one_mul]
    · rw [hMk1, hB₀_1]
      dsimp only [row1]
      rw [hInnerMkR3]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc s_fn u * ((s_fn u)⁻¹ * u 0 * r₀ 1 + (s_fn u)⁻¹ * u 1 * r₁ 1 + (s_fn u)⁻¹ * u 2 * r₂ 1)
          = (s_fn u * (s_fn u)⁻¹) * (r₀ 1 * u 0 + r₁ 1 * u 1 + r₂ 1 * u 2) := by ring
        _ = r₀ 1 * u 0 + r₁ 1 * u 1 + r₂ 1 * u 2 := by rw [mul_inv_cancel₀ hs_ne, one_mul]
    · rw [hMk2, hB₀_2]
      dsimp only [one_vec, s_fn]
      rw [hInnerMkR3]
      ring


theorem pbtc_half_cube_pyramid_cone_star_paste : ∀ (N : ℕ) (v₀ : Fin N) (X_plus D₀ : Set (Fin N → ℝ))
      (φ_plus : (Fin N → ℝ) → R3) (ψ_plus : R3 → (Fin N → ℝ)),
      let H_plus := {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}
      let X_full := (pbtcLiftZero '' X_plus) ∪ pbtcStarConeSet D₀
      IsCompact X_plus →
      IsCompact D₀ →
      D₀ ⊆ X_plus →
      ContinuousOn φ_plus X_plus →
      IsZHChartPAOn H_plus ψ_plus →
      Set.MapsTo φ_plus X_plus H_plus →
      Set.MapsTo ψ_plus H_plus X_plus →
      (∀ w ∈ X_plus, ψ_plus (φ_plus w) = w) →
      (∀ x ∈ H_plus, φ_plus (ψ_plus x) = x) →
      φ_plus (Pi.single v₀ 1) = 0 →
      φ_plus '' D₀ = {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} →
      φ_plus '' {w ∈ X_plus | w v₀ = 0} = {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2} →
      ∃ (φ_full : (Fin (N + 1) → ℝ) → R3) (ψ_full : R3 → (Fin (N + 1) → ℝ)),
        ContinuousOn φ_full X_full ∧
        IsZHChartPAOn (closedCube3 1) ψ_full ∧
        Set.MapsTo φ_full X_full (closedCube3 1) ∧
        Set.MapsTo ψ_full (closedCube3 1) X_full ∧
        (∀ w ∈ X_full, ψ_full (φ_full w) = w) ∧
        (∀ x ∈ closedCube3 1, φ_full (ψ_full x) = x) ∧
        φ_full (Pi.single (Fin.castSucc v₀) 1) = 0 ∧
        φ_full '' {w ∈ X_full | w (Fin.castSucc v₀) = 0} = closedCube3 1 \ openCube3 1 ∧
        (∀ w ∈ X_plus, φ_full (pbtcLiftZero w) = φ_plus w) ∧
        (∀ (c₀ c₁ c₂ : Fin N) (t_M : Fin N × Fin N × Fin N × Fin N),
          ({c₀, c₁, c₂} : Finset (Fin N)).card = 3 →
          (zhTetFinset t_M).card = 4 →
          ({c₀, c₁, c₂} : Finset (Fin N)) ⊆ zhTetFinset t_M →
          zhSimplexCarrier N (zhTetFinset t_M) ⊆ X_plus →
          zhSimplexCarrier N {c₀, c₁, c₂} ⊆ D₀ →
          IsPiecewiseAffineMapOn stdTetSet3 (φ_plus ∘ zhStdTetEmbed N t_M) →
          IsPiecewiseAffineMapOn stdTetSet3
            (φ_full ∘ zhStdTetEmbed (N + 1)
              (Fin.last N, Fin.castSucc c₀, Fin.castSucc c₁, Fin.castSucc c₂))) :=
by
  intro N v₀ X_plus D₀ φ_plus ψ_plus _H_plus _X_full
    _hComp_Xp hComp_D0 hSub_D0 _hCont_φp hPA_ψp hMaps_φp hMaps_ψp
    hLeft_p hRight_p hZero_p hImgD0_p hImgLink_p
  have hArr := global_pl_comp_arrangement_and_hull_push.2.1
  have hCompPA := piecewise_affine_and_global_pl_homeo_comp.1
  obtain ⟨hCont_Fpyr, _hCont_FpyrInv, hMaps_Fpyr, hMaps_FpyrInv,
    hLeft_Fpyr, hRight_Fpyr, hFixZ0_Fpyr, _hApex_Fpyr, hApex_FpyrInv,
    hNeg_Fpyr, hOpen_Fpyr, hBdry_Fpyr, hPA_FpyrInv,
    planes_pyr, lin_pyr, hLin_Fpyr⟩ :=
    pbtc_half_cube_to_pyr_pl_bijection hArr
  let φ_full := pbtcHCP_StarPastePhi pbtcHCP_PyrToHalfCube φ_plus
  let ψ_full := pbtcHCP_StarPastePsi pbtcHCP_HalfCubeToPyr ψ_plus
  obtain ⟨hCont_φf, hCont_ψf, hMaps_φf, hMaps_ψf,
    hLeft_f, hRight_f, hZero_f, hBdry_f, hLift_eq, hConeEq⟩ :=
    pbtc_star_cone_paste_top_homeo_and_bdry N v₀ X_plus D₀ φ_plus ψ_plus
      pbtcHCP_HalfCubeToPyr pbtcHCP_PyrToHalfCube
      hComp_D0 hSub_D0 hPA_ψp.1 hMaps_φp hMaps_ψp
      hLeft_p hRight_p hZero_p hImgD0_p hImgLink_p
      hCont_Fpyr hMaps_Fpyr hMaps_FpyrInv hLeft_Fpyr hRight_Fpyr
      hFixZ0_Fpyr hApex_FpyrInv hNeg_Fpyr hBdry_Fpyr
  have hPA_ψf : IsZHChartPAOn (closedCube3 1) ψ_full :=
    pbtc_star_paste_cube_chart_pa hArr N ψ_plus pbtcHCP_HalfCubeToPyr planes_pyr lin_pyr
      hPA_ψp hCont_ψf hMaps_Fpyr (fun x hx => (hFixZ0_Fpyr x hx).1) hOpen_Fpyr hLin_Fpyr
  refine ⟨φ_full, ψ_full, hCont_φf, hPA_ψf, hMaps_φf, hMaps_ψf,
    hLeft_f, hRight_f, hZero_f, hBdry_f, hLift_eq, ?_⟩
  intro c₀ c₁ c₂ t_M hCard3 _hCard4 hSub_tM _hSub_Xp hSub_c_D0 hPA_tM
  obtain ⟨hRayPA, hRayInj, hRayMaps⟩ :=
    pbtc_cone_tet_homogenized_ray_pa hArr N X_plus D₀ φ_plus ψ_plus c₀ c₁ c₂ t_M
      hSub_D0 hLeft_p hImgD0_p hCard3 hSub_tM hSub_c_D0 hPA_tM
  have hCompConePA : IsPiecewiseAffineMapOn stdTetSet3
      (pbtcHCP_PyrToHalfCube ∘ pbtcHCP_ConeRayMap φ_plus c₀ c₁ c₂) :=
    hCompPA stdTetSet3 pbtcHCP_PyrMinusSet
      (pbtcHCP_ConeRayMap φ_plus c₀ c₁ c₂) pbtcHCP_PyrToHalfCube
      hRayPA hRayInj hRayMaps hPA_FpyrInv
  have hEqOnCone : Set.EqOn
      (φ_full ∘ zhStdTetEmbed (N + 1)
        (Fin.last N, Fin.castSucc c₀, Fin.castSucc c₁, Fin.castSucc c₂))
      (pbtcHCP_PyrToHalfCube ∘ pbtcHCP_ConeRayMap φ_plus c₀ c₁ c₂)
      stdTetSet3 := by
    intro u hu
    exact hConeEq c₀ c₁ c₂ hSub_c_D0 u hu
  rcases hCompConePA with ⟨hContComp, cells_c, hPart_c, hAff_c⟩
  refine ⟨hContComp.congr hEqOnCone, cells_c, hPart_c, fun H hH => ?_⟩
  obtain ⟨A, hA⟩ := hAff_c H hH
  refine ⟨A, (hEqOnCone.mono ?_).trans hA⟩
  intro u hu
  rw [hPart_c.2.2]
  exact ⟨H, hH, hu⟩


theorem f2_acyclic_comb_2sphere_pl_bicollar_and_cap : (∀ S : PBTCCombSurf2, IsPBTCComb2Sphere S →
      ∃ (β : R3 → (Fin S.n → ℝ)) (β_inv : (Fin S.n → ℝ) → R3),
        ContinuousOn β (closedCube3 1 \ openCube3 1) ∧
        ContinuousOn β_inv S.carrier ∧
        Set.MapsTo β (closedCube3 1 \ openCube3 1) S.carrier ∧
        Set.MapsTo β_inv S.carrier (closedCube3 1 \ openCube3 1) ∧
        (∀ x ∈ closedCube3 1 \ openCube3 1, β_inv (β x) = x) ∧
        (∀ w ∈ S.carrier, β (β_inv w) = w) ∧
        IsZHChartPAOn (closedCube3 1) (pbtcConeMap β) ∧
        (∀ f ∈ S.tris, IsPiecewiseAffineMapOn stdTetSet3 (fun u =>
          if u 0 + u 1 + u 2 = 0 then (0 : R3)
          else (u 0 + u 1 + u 2) • β_inv (
            ((u 0 + u 1 + u 2)⁻¹ * u 0) • Pi.single f.1 1 +
            ((u 0 + u 1 + u 2)⁻¹ * u 1) • Pi.single f.2.1 1 +
            ((u 0 + u 1 + u 2)⁻¹ * u 2) • Pi.single f.2.2 1)))) ∧
    (∀ (M_ext : ZHCombMan3)
       (Q_ext : List (Fin M_ext.n × Fin M_ext.n × Fin M_ext.n × Fin M_ext.n))
       (t_ext : Fin M_ext.n × Fin M_ext.n × Fin M_ext.n × Fin M_ext.n)
       (ψ_ext : R3 → (Fin M_ext.n → ℝ))
       (φ_ext : (Fin M_ext.n → ℝ) → R3)
       (A_t0 : R3 →ᵃ[ℝ] R3)
       (S : PBTCCombSurf2)
       (ι_bdry : Fin S.n → Fin M_ext.n)
       (β : R3 → (Fin S.n → ℝ))
       (β_inv : (Fin S.n → ℝ) → R3),
      IsZHOrientablePLMan3 M_ext →
      IsPBTCValidBuffer M_ext Q_ext t_ext ψ_ext φ_ext A_t0 →
      IsPBTCComb2Sphere S →
      Function.Injective ι_bdry →
      pbtcPushLinear ι_bdry '' S.carrier = M_ext.bdryCarrier →
      ContinuousOn β (closedCube3 1 \ openCube3 1) →
      ContinuousOn β_inv S.carrier →
      Set.MapsTo β (closedCube3 1 \ openCube3 1) S.carrier →
      Set.MapsTo β_inv S.carrier (closedCube3 1 \ openCube3 1) →
      (∀ x ∈ closedCube3 1 \ openCube3 1, β_inv (β x) = x) →
      (∀ w ∈ S.carrier, β (β_inv w) = w) →
      IsZHChartPAOn (closedCube3 1) (pbtcConeMap β) →
      (∀ f ∈ S.tris, IsPiecewiseAffineMapOn stdTetSet3 (fun u =>
        if u 0 + u 1 + u 2 = 0 then (0 : R3)
        else (u 0 + u 1 + u 2) • β_inv (
          ((u 0 + u 1 + u 2)⁻¹ * u 0) • Pi.single f.1 1 +
          ((u 0 + u 1 + u 2)⁻¹ * u 1) • Pi.single f.2.1 1 +
          ((u 0 + u 1 + u 2)⁻¹ * u 2) • Pi.single f.2.2 1))) →
      ∃ (W₁₁ : ZHCombMan3)
        (ι_M : Fin M_ext.n → Fin W₁₁.n)
        (ψ_cap : R3 → (Fin W₁₁.n → ℝ))
        (φ_cap : (Fin W₁₁.n → ℝ) → R3)
        (φ_buf₁₁ : (Fin W₁₁.n → ℝ) → R3),
        let Q_buf₁₁ := Q_ext.map (pbtcMapTet ι_M)
        let t₀₁₁ := pbtcMapTet ι_M t_ext
        let ψ_buf₁₁ := pbtcPushLinear ι_M ∘ ψ_ext
        let C_cap := ψ_cap '' closedCube3 1
        Function.Injective ι_M ∧
        IsZHOrientablePLMan3 W₁₁ ∧
        W₁₁.bdryCarrier = ∅ ∧
        IsPBTCValidBuffer W₁₁ Q_buf₁₁ t₀₁₁ ψ_buf₁₁ φ_buf₁₁ A_t0 ∧
        ContinuousOn ψ_cap (closedCube3 1) ∧
        ContinuousOn φ_cap C_cap ∧
        Set.MapsTo φ_cap C_cap (closedCube3 1) ∧
        (∀ x ∈ closedCube3 1, φ_cap (ψ_cap x) = x) ∧
        (∀ w ∈ C_cap, ψ_cap (φ_cap w) = w) ∧
        (∀ x ∈ closedCube3 1 \ openCube3 1,
          ψ_cap x = pbtcPushLinear ι_M (pbtcPushLinear ι_bdry (β x))) ∧
        W₁₁.carrier = (pbtcPushLinear ι_M '' M_ext.carrier) ∪ C_cap ∧
        (pbtcPushLinear ι_M '' M_ext.carrier) ∩ C_cap = ψ_cap '' (closedCube3 1 \ openCube3 1) ∧
        ψ_cap '' (closedCube3 1 \ openCube3 1) = pbtcPushLinear ι_M '' M_ext.bdryCarrier) :=
by
  constructor
  · intro S hSph
    obtain ⟨f₀, hf₀_mem, hDisk_rem, hWalk_rem, _, hRem_mem, hCarr_S, hInter_rem, hBdry_rem⟩ :=
      pbtc_comb_2sphere_puncture_is_disk2 S hSph
    obtain ⟨sqTris, Φ, _, hSq, hCont_Φ, hInj_Φ, hImg_Φ, hAff_Φ, hBdry_Φ, _⟩ :=
      comb_disk2_square_pl_param S.n ((S.tris.erase f₀).map pbtcTriFinset)
        [f₀.1, f₀.2.1, f₀.2.2] hDisk_rem hWalk_rem
    exact pbtc_square_disk_and_cup_cone_sphere_param S f₀ hf₀_mem hSph.1.2.1 hSph.1.2.2.1
      hRem_mem hCarr_S hInter_rem hBdry_rem sqTris Φ hSq hCont_Φ hInj_Φ hImg_Φ hAff_Φ hBdry_Φ
  · intro M_ext Q_ext t_ext ψ_ext φ_ext A_t0 S ι_bdry β β_inv
      hMan_M hBuf_M hSph hInj_bdry hBdry_eq
      hCont_β hCont_βinv hMaps_β hMaps_βinv hLeft_β hRight_β hPA_cone hPA_tris
    obtain ⟨tets_cone, ψ_cap, φ_cap, φ_buf₁₁,
      hW_ne, hW_nodup, hW_card4, hW_vert, hW_face2, hW_orient, hW_bdry_empty,
      hChart_apex, hChart_int, hBdry_star,
      hBuf_W, hCont_ψcap, hCont_φcap, hMaps_φcap, hLeft_cap, hRight_cap,
      hψcap_bdry, hCarr_W, hInter_W, hBdryCap_eq⟩ :=
      pbtc_cone_cap_comb_orient_and_buffer M_ext Q_ext t_ext ψ_ext φ_ext A_t0 S ι_bdry β β_inv
        hMan_M hBuf_M hSph hInj_bdry hBdry_eq
        hCont_β hCont_βinv hMaps_β hMaps_βinv hLeft_β hRight_β hPA_cone hPA_tris
    let W₁₁ : ZHCombMan3 := {
      n := M_ext.n + 1
      tets := M_ext.tets.map (pbtcMapTet Fin.castSucc) ++ tets_cone
    }
    let ι_M : Fin M_ext.n → Fin W₁₁.n := Fin.castSucc
    have hNoBdry_W : ∀ f : Finset (Fin W₁₁.n), ¬ W₁₁.isBdryFace f := by
      rintro f ⟨hf3, hlen1⟩
      cases hflt : W₁₁.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
      | nil =>
        rw [hflt] at hlen1
        simp at hlen1
      | cons t ts =>
        have ht_mem : t ∈ W₁₁.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
          rw [hflt]
          exact List.mem_cons_self
        rw [List.mem_filter, decide_eq_true_eq] at ht_mem
        have hlen2 : (W₁₁.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 :=
          hW_face2 f hf3 ⟨t, ht_mem.1, ht_mem.2⟩
        rw [hlen1] at hlen2
        norm_num at hlen2
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hClosedCube1 : IsClosed (closedCube3 1) := by
      have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
        ext x
        simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    have hCompactCube1 : IsCompact (closedCube3 1) := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosedCube1 ?_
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
      have hnorm_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
      nlinarith
    have hCompact_Hplus : IsCompact {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} :=
      hCompactCube1.inter_right (isClosed_le continuous_const (hCont_coord 2))
    have hCompact_Zzero : IsCompact {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} :=
      hCompactCube1.inter_right (isClosed_eq (hCont_coord 2) continuous_const)
    have hPA_congr : ∀ {X : Set R3} {F G : R3 → R3},
        IsPiecewiseAffineMapOn X F → Set.EqOn G F X → IsPiecewiseAffineMapOn X G := by
      rintro X F G ⟨hCont, cells, hPart, hAff⟩ hEq
      refine ⟨hCont.congr hEq, cells, hPart, fun H hH => ?_⟩
      obtain ⟨A, hA⟩ := hAff H hH
      refine ⟨A, (hEq.mono ?_).trans hA⟩
      intro x hx
      rw [hPart.2.2]
      exact ⟨H, hH, hx⟩
    have hSingleNe : ∀ {m : ℕ} {c i : Fin m}, i ≠ c → (Pi.single c (1 : ℝ) : Fin m → ℝ) i = 0 :=
      fun h => Pi.single_eq_of_ne (M := fun _ => ℝ) h (1 : ℝ)
    have hLiftSingle : ∀ {n : ℕ} (c : Fin n),
        pbtcLiftZero (Pi.single c (1 : ℝ)) = Pi.single (Fin.castSucc c) (1 : ℝ) := by
      intro n c
      ext i
      dsimp only [pbtcLiftZero]
      by_cases hi : i.val < n
      · rw [dif_pos hi]
        by_cases hc : (⟨i.val, hi⟩ : Fin n) = c
        · have hval : i.val = c.val := congrArg Fin.val hc
          have hic : i = Fin.castSucc c := Fin.ext hval
          rw [hc, hic, Pi.single_eq_same, Pi.single_eq_same]
        · have hic : i ≠ Fin.castSucc c := by
            intro hEq
            have hval : i.val = c.val := congrArg Fin.val hEq
            exact hc (Fin.ext hval)
          rw [hSingleNe hc, hSingleNe hic]
      · rw [dif_neg hi]
        have hic : i ≠ Fin.castSucc c := by
          intro hEq
          exact hi (hEq ▸ c.isLt)
        rw [hSingleNe hic]
    have hLiftAdd : ∀ {n : ℕ} (a b : Fin n → ℝ),
        pbtcLiftZero (a + b) = pbtcLiftZero a + pbtcLiftZero b := by
      intro n a b
      ext i
      dsimp only [pbtcLiftZero, Pi.add_apply]
      split_ifs <;> ring
    have hLiftSmul : ∀ {n : ℕ} (r : ℝ) (a : Fin n → ℝ),
        pbtcLiftZero (r • a) = r • pbtcLiftZero a := by
      intro n r a
      ext i
      dsimp only [pbtcLiftZero, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    have hLiftEmbed : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) (u : R3),
        zhStdTetEmbed (n + 1) (pbtcMapTet Fin.castSucc t) u =
          pbtcLiftZero (zhStdTetEmbed n t u) := by
      intro n t u
      dsimp only [zhStdTetEmbed, zhTetBaryComb, pbtcMapTet]
      rw [hLiftAdd, hLiftAdd, hLiftAdd,
        hLiftSmul, hLiftSmul, hLiftSmul, hLiftSmul,
        hLiftSingle, hLiftSingle, hLiftSingle, hLiftSingle]
    have hSumSingle : ∀ {n : ℕ} (c : Fin n),
        ∑ i : Fin n, (Pi.single c (1 : ℝ) : Fin n → ℝ) i = 1 := by
      intro n c
      rw [Finset.sum_eq_single c]
      · exact Pi.single_eq_same (M := fun _ => ℝ) c (1 : ℝ)
      · intro b _ hbc; exact hSingleNe hbc
      · intro hc; exact False.elim (hc (Finset.mem_univ c))
    have hEmbedMem : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) {u : R3},
        u ∈ stdTetSet3 → zhStdTetEmbed n t u ∈ zhSimplexCarrier n (zhTetFinset t) := by
      intro n t u hu
      rcases hu with ⟨hu0, hu1, hu2, husum⟩
      have h0 : 0 ≤ 1 - u 0 - u 1 - u 2 := by linarith
      have hSingleNonneg : ∀ (c i : Fin n), (0 : ℝ) ≤ (Pi.single c (1 : ℝ) : Fin n → ℝ) i := by
        intro c i
        by_cases h : i = c
        · rw [h, Pi.single_eq_same]; norm_num
        · rw [hSingleNe h]
      refine ⟨?_, ?_, ?_⟩
      · intro i
        dsimp only [zhStdTetEmbed, zhTetBaryComb, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have s0 := mul_nonneg h0 (hSingleNonneg t.1 i)
        have s1 := mul_nonneg hu0 (hSingleNonneg t.2.1 i)
        have s2 := mul_nonneg hu1 (hSingleNonneg t.2.2.1 i)
        have s3 := mul_nonneg hu2 (hSingleNonneg t.2.2.2 i)
        linarith
      · dsimp only [zhStdTetEmbed, zhTetBaryComb]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hSumSingle, mul_one]
        change (1 - u 0 - u 1 - u 2) + u 0 + u 1 + u 2 = 1
        ring
      · intro i hi
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rcases hi with ⟨hi1, hi2, hi3, hi4⟩
        dsimp only [zhStdTetEmbed, zhTetBaryComb]
        simp [hSingleNe hi1, hSingleNe hi2, hSingleNe hi3, hSingleNe hi4]
    have hAllCharts : ∀ v : Fin W₁₁.n,
        ∃ (φ_v : (Fin W₁₁.n → ℝ) → R3) (ψ_v : R3 → (Fin W₁₁.n → ℝ)),
          ContinuousOn φ_v (W₁₁.closedStar v) ∧
          IsZHChartPAOn (closedCube3 1) ψ_v ∧
          (∀ t ∈ W₁₁.tets, v ∈ zhTetFinset t →
            IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed W₁₁.n t)) ∧
          Set.MapsTo φ_v (W₁₁.closedStar v) (closedCube3 1) ∧
          Set.MapsTo ψ_v (closedCube3 1) (W₁₁.closedStar v) ∧
          (∀ w ∈ W₁₁.closedStar v, ψ_v (φ_v w) = w) ∧
          (∀ x ∈ closedCube3 1, φ_v (ψ_v x) = x) ∧
          φ_v (Pi.single v 1) = 0 ∧
          φ_v '' {w ∈ W₁₁.closedStar v | w v = 0} = closedCube3 1 \ openCube3 1 := by
      intro v
      refine Fin.lastCases ?_ ?_ v
      · exact hChart_apex
      · intro v₀
        by_cases hv₀ : v₀ ∈ Set.range ι_bdry
        · obtain ⟨hExBdry_M, hStarEq, hConeTets⟩ := hBdry_star v₀ hv₀
          obtain ⟨φ_plus, ψ_plus, hCont_φp, hPA_ψp, hTetPA_p, hMaps_φp, hMaps_ψp,
            hLeft_p, hRight_p, hZero_p, hImgD0_p, hImgLink_p⟩ :=
            (hMan_M.2.2.2.2.2.2 v₀).2 hExBdry_M
          let X_plus := M_ext.closedStar v₀
          let D₀ := M_ext.closedStar v₀ ∩ M_ext.bdryCarrier
          have hXp_eq : X_plus = ψ_plus '' {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} := by
            ext w
            constructor
            · intro hw
              exact ⟨φ_plus w, hMaps_φp hw, hLeft_p w hw⟩
            · rintro ⟨x, hx, rfl⟩
              exact hMaps_ψp hx
          have hD0_eq : D₀ = ψ_plus '' {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} := by
            ext w
            constructor
            · intro hw
              have hφw : φ_plus w ∈ {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} := by
                rw [← hImgD0_p]
                exact Set.mem_image_of_mem φ_plus hw
              exact ⟨φ_plus w, hφw, hLeft_p w hw.1⟩
            · rintro ⟨x, hx, rfl⟩
              have hx_img : x ∈ φ_plus '' D₀ := by rwa [hImgD0_p]
              rcases hx_img with ⟨w₀, hw₀, rfl⟩
              rwa [hLeft_p w₀ hw₀.1]
          have hComp_Xp : IsCompact X_plus := by
            rw [hXp_eq]
            exact hCompact_Hplus.image_of_continuousOn hPA_ψp.1
          have hComp_D0 : IsCompact D₀ := by
            rw [hD0_eq]
            refine hCompact_Zzero.image_of_continuousOn (hPA_ψp.1.mono ?_)
            rintro x ⟨hx1, hx2⟩
            exact ⟨hx1, le_of_eq hx2.symm⟩
          obtain ⟨φ_full, ψ_full, hCont_full, hPA_full, hMaps_φf, hMaps_ψf,
            hLeft_f, hRight_f, hZero_f, hBdry_f, hLift_eq, hConePA⟩ :=
            pbtc_half_cube_pyramid_cone_star_paste M_ext.n v₀ X_plus D₀ φ_plus ψ_plus
              hComp_Xp hComp_D0 Set.inter_subset_left hCont_φp hPA_ψp hMaps_φp hMaps_ψp
              hLeft_p hRight_p hZero_p hImgD0_p hImgLink_p
          refine ⟨φ_full, ψ_full, ?_, hPA_full, ?_, ?_, ?_, ?_, hRight_f, hZero_f, ?_⟩
          · rwa [hStarEq]
          · intro t ht hv_in_t
            rcases List.mem_append.mp ht with ht_map | ht_cone
            · rcases List.mem_map.mp ht_map with ⟨t_M, ht_M, rfl⟩
              have hv₀_in_tM : v₀ ∈ zhTetFinset t_M := by
                simp only [pbtcMapTet, zhTetFinset, Finset.mem_insert, Finset.mem_singleton,
                  (Fin.castSucc_injective M_ext.n).eq_iff] at hv_in_t ⊢
                exact hv_in_t
              refine hPA_congr (hTetPA_p t_M ht_M hv₀_in_tM) ?_
              intro u hu
              change φ_full (zhStdTetEmbed (M_ext.n + 1) (pbtcMapTet Fin.castSucc t_M) u) =
                φ_plus (zhStdTetEmbed M_ext.n t_M u)
              rw [hLiftEmbed t_M u]
              exact hLift_eq (zhStdTetEmbed M_ext.n t_M u) ⟨t_M, ht_M, hv₀_in_tM, hEmbedMem t_M hu⟩
            · obtain ⟨c₀, c₁, c₂, rfl, hCard3_c, hSub_D0, t_M, ht_M, hv₀_tM, hSub_tM⟩ :=
                hConeTets t ht_cone hv_in_t
              exact hConePA c₀ c₁ c₂ t_M hCard3_c (hMan_M.2.2.1 t_M ht_M) hSub_tM
                (fun w hw => ⟨t_M, ht_M, hv₀_tM, hw⟩) hSub_D0 (hTetPA_p t_M ht_M hv₀_tM)
          · rwa [hStarEq]
          · rwa [hStarEq]
          · intro w hw
            rw [hStarEq] at hw
            exact hLeft_f w hw
          · rwa [hStarEq]
        · exact hChart_int v₀ hv₀
    have hMan_W11 : IsZHOrientablePLMan3 W₁₁ :=
      ⟨hW_ne, hW_nodup, hW_card4, hW_vert,
        fun f hf hex => Or.inr (hW_face2 f hf hex), hW_orient,
        fun v => ⟨fun _ => hAllCharts v, fun ⟨f, hf, _⟩ => False.elim (hNoBdry_W f hf)⟩⟩
    exact ⟨W₁₁, ι_M, ψ_cap, φ_cap, φ_buf₁₁,
      Fin.castSucc_injective M_ext.n, hMan_W11, hW_bdry_empty, hBuf_W,
      hCont_ψcap, hCont_φcap, hMaps_φcap, hLeft_cap, hRight_cap,
      hψcap_bdry, hCarr_W, hInter_W, hBdryCap_eq⟩


theorem bicollared_sphere_covering_separation_in_punctured_torus : ∀ (m : ℕ) (e_fam : Fin m → R3 → Torus3) (χ_in : Torus3 → Bool),
      BrownSchoenflies3DProp →
      0 < m →
      (∀ j : Fin m, ContinuousOn (e_fam j) (closedCube3 (5 / 4) \ openCube3 (3 / 4))) →
      (∀ j : Fin m, Set.InjOn (e_fam j) (closedCube3 (5 / 4) \ openCube3 (3 / 4))) →
      (∀ j : Fin m,
        e_fam j '' (closedCube3 (5 / 4) \ openCube3 (3 / 4)) ⊆
          pbtcOpenPuncture3 (13 / 64) \ punctureBox3 (1 / 16)) →
      (∀ j : Fin m, IsOpen (e_fam j '' (openCube3 (5 / 4) \ closedCube3 (3 / 4)))) →
      (∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
        Disjoint (e_fam j₁ '' (closedCube3 (5 / 4) \ openCube3 (3 / 4)))
                 (e_fam j₂ '' (closedCube3 (5 / 4) \ openCube3 (3 / 4)))) →
      ContinuousOn χ_in
        (pbtcOpenPuncture3 (1 / 4) \
          ⋃ j : Fin m, e_fam j '' (closedCube3 1 \ openCube3 1)) →
      (∀ p ∈ punctureBox3 (1 / 16), χ_in p = true) →
      (∀ p ∈ pbtcOpenPuncture3 (1 / 4) \ pbtcOpenPuncture3 (13 / 64), χ_in p = false) →
      (∀ j : Fin m, ∀ x ∈ closedCube3 1 \ openCube3 1,
        χ_in (e_fam j ((3 / 4 : ℝ) • x)) = !χ_in (e_fam j ((5 / 4 : ℝ) • x))) →
      ∃ (j_star : Fin m)
        (E_in : Set Torus3)
        (B_homeo : R3 → Torus3)
        (B_homeo_inv : Torus3 → R3),
        IsCompact E_in ∧
        E_in ⊆ pbtcOpenPuncture3 (13 / 64) ∧
        punctureBox3 (1 / 16) ⊆ interior E_in ∧
        E_in \ interior E_in = e_fam j_star '' (closedCube3 1 \ openCube3 1) ∧
        ((∀ x ∈ openCube3 1 \ closedCube3 (3 / 4), e_fam j_star x ∈ interior E_in) ∧
         (∀ x ∈ closedCube3 (5 / 4) \ closedCube3 1, e_fam j_star x ∉ E_in) ∨
         (∀ x ∈ closedCube3 (5 / 4) \ closedCube3 1, e_fam j_star x ∈ interior E_in) ∧
         (∀ x ∈ openCube3 1 \ closedCube3 (3 / 4), e_fam j_star x ∉ E_in)) ∧
        ContinuousOn B_homeo (closedCube3 1) ∧
        ContinuousOn B_homeo_inv E_in ∧
        Set.MapsTo B_homeo (closedCube3 1) E_in ∧
        Set.MapsTo B_homeo_inv E_in (closedCube3 1) ∧
        (∀ x ∈ closedCube3 1, B_homeo_inv (B_homeo x) = x) ∧
        (∀ p ∈ E_in, B_homeo (B_homeo_inv p) = p) ∧
        (∀ x ∈ closedCube3 1 \ openCube3 1, B_homeo x = e_fam j_star x) :=
by
  classical
  intro m e_fam χ_in hBS hm_pos he_cont he_inj he_punc he_open he_disj
    hCont_χ hχ_true hχ_false hχ_flip

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_mkR3 : ∀ {α : Type} [TopologicalSpace α] {f₀ f₁ f₂ : α → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun a => BraidClosure.mkR3 (f₀ a) (f₁ a) (f₂ a)) := by
    intro α _ f₀ f₁ f₂ h0 h1 h2
    unfold BraidClosure.mkR3
    refine (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hmkR3_eta : ∀ x : R3, BraidClosure.mkR3 (x 0) (x 1) (x 2) = x := by
    intro x
    ext i
    fin_cases i <;> rfl
  have hOpenCube : ∀ B : ℝ, IsOpen (openCube3 B) := by
    intro B
    have hEq : openCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| < B} := by
      ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
  have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
    intro B
    have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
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
    have hsq0 := hsq 0
    have hsq1 := hsq 1
    have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith

  
  have hChart : ∃ (Υ : R3 → Torus3) (Υ_inv : Torus3 → R3),
      Continuous Υ ∧
      ContinuousOn Υ_inv (pbtcOpenPuncture3 (1 / 4)) ∧
      Set.MapsTo Υ Set.univ (pbtcOpenPuncture3 (1 / 4)) ∧
      (∀ y : R3, Υ_inv (Υ y) = y) ∧
      (∀ p ∈ pbtcOpenPuncture3 (1 / 4), Υ (Υ_inv p) = p) ∧
      (∀ V : Set R3, IsOpen V → IsOpen (Υ '' V)) ∧
      Υ '' openCube3 (13 / 3) = pbtcOpenPuncture3 (13 / 64) ∧
      Υ '' closedCube3 (1 / 3) = punctureBox3 (1 / 16) := by
    let σ : ℝ → ℝ := fun t => t / (4 * (1 + |t|))
    let σ_inv : ℝ → ℝ := fun s => 4 * s / (1 - 4 * |s|)
    have hDen_pos : ∀ t : ℝ, 0 < 4 * (1 + |t|) := fun t => by linarith [abs_nonneg t]
    have hCont_σ : Continuous σ :=
      continuous_id.div (continuous_const.mul (continuous_const.add continuous_abs))
        (fun t => ne_of_gt (hDen_pos t))
    have hσ_abs : ∀ t : ℝ, |σ t| = |t| / (4 * (1 + |t|)) := by
      intro t
      dsimp [σ]
      rw [abs_div, abs_of_pos (hDen_pos t)]
    have hσ_lt : ∀ t : ℝ, |σ t| < 1 / 4 := by
      intro t
      rw [hσ_abs t, div_lt_div_iff₀ (hDen_pos t) (by norm_num)]
      linarith [abs_nonneg t]
    have hσ_left : ∀ t : ℝ, σ_inv (σ t) = t := by
      intro t
      have h1 : 1 + |t| ≠ 0 := by linarith [abs_nonneg t]
      dsimp [σ_inv]
      rw [hσ_abs t]
      dsimp [σ]
      field_simp
      ring
    have hσ_right : ∀ s : ℝ, |s| < 1 / 4 → σ (σ_inv s) = s := by
      intro s hs
      have hden : 0 < 1 - 4 * |s| := by linarith
      have habs_inv : |σ_inv s| = 4 * |s| / (1 - 4 * |s|) := by
        dsimp [σ_inv]
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hden]
      dsimp [σ]
      rw [habs_inv]
      dsimp [σ_inv]
      have hne : 1 - 4 * |s| ≠ 0 := ne_of_gt hden
      field_simp
      ring
    have hCont_σinv : ContinuousOn σ_inv {s : ℝ | |s| < 1 / 4} := by
      refine (continuous_const.mul continuous_id).continuousOn.div
        (continuous_const.sub (continuous_const.mul continuous_abs)).continuousOn ?_
      intro s hs
      change 1 - 4 * |s| ≠ 0
      have hs' : |s| < 1 / 4 := hs
      linarith
    have hσ_lt_iff : ∀ {R : ℝ} (t : ℝ), 0 ≤ R → (|σ t| < R / (4 * (1 + R)) ↔ |t| < R) := by
      intro R t hR
      have hR_den : 0 < 4 * (1 + R) := by linarith
      rw [hσ_abs t, div_lt_div_iff₀ (hDen_pos t) hR_den]
      constructor <;> intro h <;> linarith
    have hσ_le_iff : ∀ {R : ℝ} (t : ℝ), 0 ≤ R → (|σ t| ≤ R / (4 * (1 + R)) ↔ |t| ≤ R) := by
      intro R t hR
      have hR_den : 0 < 4 * (1 + R) := by linarith
      rw [hσ_abs t, div_le_div_iff₀ (hDen_pos t) hR_den]
      constructor <;> intro h <;> linarith

    let Sig_fwd : R3 → R3 := fun y =>
      BraidClosure.mkR3 (1 / 2 + σ (y 0)) (1 / 2 + σ (y 1)) (1 / 2 + σ (y 2))
    let Sig_inv : R3 → R3 := fun z =>
      BraidClosure.mkR3 (σ_inv (z 0 - 1 / 2)) (σ_inv (z 1 - 1 / 2)) (σ_inv (z 2 - 1 / 2))
    let O_14 : Set R3 := {z : R3 | ∀ i : Fin 3, |z i - (1 / 2 : ℝ)| < 1 / 4}
    have hOpen_O14 : IsOpen O_14 := by
      have hEq : O_14 = ⋂ i : Fin 3, {z : R3 | |z i - (1 / 2 : ℝ)| < 1 / 4} := by
        ext z; simp [O_14]
      rw [hEq]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt ((hCont_coord i).sub continuous_const).abs continuous_const
    have hCont_Sig : Continuous Sig_fwd :=
      hCont_mkR3 (continuous_const.add (hCont_σ.comp (hCont_coord 0)))
        (continuous_const.add (hCont_σ.comp (hCont_coord 1)))
        (continuous_const.add (hCont_σ.comp (hCont_coord 2)))
    have hSig_coord : ∀ (y : R3) (i : Fin 3), (Sig_fwd y) i = 1 / 2 + σ (y i) := by
      intro y i; fin_cases i <;> rfl
    have hSiginv_coord : ∀ (z : R3) (i : Fin 3), (Sig_inv z) i = σ_inv (z i - 1 / 2) := by
      intro z i; fin_cases i <;> rfl
    have hSig_mem : ∀ y : R3, Sig_fwd y ∈ O_14 := by
      intro y i
      rw [hSig_coord y i, add_sub_cancel_left]
      exact hσ_lt (y i)
    have hSig_left : ∀ y : R3, Sig_inv (Sig_fwd y) = y := by
      intro y
      ext i
      rw [hSiginv_coord, hSig_coord, add_sub_cancel_left, hσ_left]
    have hSig_right : ∀ z ∈ O_14, Sig_fwd (Sig_inv z) = z := by
      intro z hz
      ext i
      rw [hSig_coord, hSiginv_coord, hσ_right _ (hz i), add_sub_cancel]
    have hCont_Siginv : ContinuousOn Sig_inv O_14 := by
      have hSub : ∀ i : Fin 3, ContinuousOn (fun z : R3 => σ_inv (z i - 1 / 2)) O_14 := by
        intro i
        refine hCont_σinv.comp ((hCont_coord i).sub continuous_const).continuousOn ?_
        intro z hz
        exact hz i
      have hPi : ContinuousOn (fun z : R3 => fun i : Fin 3 =>
          if i.val = 0 then σ_inv (z 0 - 1 / 2)
          else if i.val = 1 then σ_inv (z 1 - 1 / 2)
          else σ_inv (z 2 - 1 / 2)) O_14 := by
        refine continuousOn_pi.mpr fun i => ?_
        fin_cases i
        · exact hSub 0
        · exact hSub 1
        · exact hSub 2
      exact (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.continuous.comp_continuousOn hPi
    have hOpen_Sig : ∀ V : Set R3, IsOpen V → IsOpen (Sig_fwd '' V) := by
      intro V hV
      have hEq : Sig_fwd '' V = O_14 ∩ Sig_inv ⁻¹' V := by
        ext z
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨hSig_mem y, by rw [Set.mem_preimage, hSig_left y]; exact hy⟩
        · rintro ⟨hz, hzV⟩
          exact ⟨Sig_inv z, hzV, hSig_right z hz⟩
      rw [hEq]
      exact hCont_Siginv.isOpen_inter_preimage hOpen_O14 hV

    let fin3Homeo : R3 ≃ₜ ℝ × ℝ × ℝ := {
      toFun := fun x => (x 0, x 1, x 2)
      invFun := fun p => BraidClosure.mkR3 p.1 p.2.1 p.2.2
      left_inv := fun x => hmkR3_eta x
      right_inv := fun ⟨_, _, _⟩ => rfl
      continuous_toFun := (hCont_coord 0).prodMk ((hCont_coord 1).prodMk (hCont_coord 2))
      continuous_invFun := hCont_mkR3 continuous_fst
        (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
    }
    have hOpen_proj : IsOpenMap torus3Proj := by
      have hFact : torus3Proj =
          (Prod.map (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ))
            (Prod.map (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ))
              (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)))) ∘ fin3Homeo := by
        funext x; rfl
      rw [hFact]
      have hmk_open : IsOpenMap (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) :=
        QuotientAddGroup.isOpenMap_coe
      exact (hmk_open.prodMap (hmk_open.prodMap hmk_open)).comp fin3Homeo.isOpenMap
    have hCont_proj : Continuous torus3Proj := by
      unfold torus3Proj
      have hmk : Continuous (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) :=
        (AddCircle.isCoveringMap_coe (1 : ℝ)).continuous
      exact (hmk.comp (hCont_coord 0)).prodMk
        ((hmk.comp (hCont_coord 1)).prodMk (hmk.comp (hCont_coord 2)))

    let Q_38 : Set R3 := {z : R3 | ∀ i : Fin 3, |z i - (1 / 2 : ℝ)| ≤ 3 / 8}
    have hClosed_Q38 : IsClosed Q_38 := by
      have hEq : Q_38 = ⋂ i : Fin 3, {z : R3 | |z i - (1 / 2 : ℝ)| ≤ 3 / 8} := by
        ext z; simp [Q_38]
      rw [hEq]
      exact isClosed_iInter fun i =>
        isClosed_le ((hCont_coord i).sub continuous_const).abs continuous_const
    have hCompact_Q38 : IsCompact Q_38 := by
      refine IsCompact.of_isClosed_subset (hCompactCube 1) hClosed_Q38 ?_
      intro z hz i
      have hi := abs_le.mp (hz i)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hInj_proj_Q38 : Set.InjOn torus3Proj Q_38 := by
      intro z hz w hw hEq
      have h0 : (QuotientAddGroup.mk (z 0) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (w 0) :=
        congrArg Prod.fst hEq
      have h1 : (QuotientAddGroup.mk (z 1) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (w 1) :=
        congrArg (Prod.fst ∘ Prod.snd) hEq
      have h2 : (QuotientAddGroup.mk (z 2) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (w 2) :=
        congrArg (Prod.snd ∘ Prod.snd) hEq
      have hCoordEq : ∀ i : Fin 3,
          (QuotientAddGroup.mk (z i) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (w i) →
          z i = w i := by
        intro i hmk_eq
        have hsub : (QuotientAddGroup.mk (z i - w i) : AddCircle (1 : ℝ)) = 0 := by
          rw [QuotientAddGroup.mk_sub, sub_eq_zero]
          exact hmk_eq
        obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hsub
        rw [zsmul_one] at hn
        have hzi := abs_le.mp (hz i)
        have hwi := abs_le.mp (hw i)
        have hlt_lo : (-1 : ℝ) < (n : ℝ) := by linarith
        have hlt_hi : (n : ℝ) < (1 : ℝ) := by linarith
        have hn_lo : (-1 : ℤ) < n := by exact_mod_cast hlt_lo
        have hn_hi : n < (1 : ℤ) := by exact_mod_cast hlt_hi
        have hn0 : n = 0 := by omega
        subst hn0
        rw [Int.cast_zero] at hn
        linarith
      ext i
      fin_cases i
      · exact hCoordEq 0 h0
      · exact hCoordEq 1 h1
      · exact hCoordEq 2 h2

    let projInv : Torus3 → R3 := fun p =>
      if hp : ∃ z ∈ Q_38, torus3Proj z = p then Classical.choose hp else 0
    have hProjInv_left : ∀ z ∈ Q_38, projInv (torus3Proj z) = z := by
      intro z hz
      have hex : ∃ z' ∈ Q_38, torus3Proj z' = torus3Proj z := ⟨z, hz, rfl⟩
      dsimp [projInv]
      rw [dif_pos hex]
      rcases Classical.choose_spec hex with ⟨hz', hEq⟩
      exact hInj_proj_Q38 hz' hz hEq
    have hCont_projInv_Q38 : ContinuousOn projInv (torus3Proj '' Q_38) := by
      rw [continuousOn_iff_isClosed]
      intro F hClosed_F
      have hComp_QF : IsCompact (Q_38 ∩ F) := hCompact_Q38.inter_right hClosed_F
      refine ⟨torus3Proj '' (Q_38 ∩ F), (hComp_QF.image hCont_proj).isClosed, ?_⟩
      ext p
      constructor
      · rintro ⟨hpF, z, hz, rfl⟩
        rw [Set.mem_preimage, hProjInv_left z hz] at hpF
        exact ⟨⟨z, ⟨hz, hpF⟩, rfl⟩, Set.mem_image_of_mem torus3Proj hz⟩
      · rintro ⟨⟨z, ⟨hz, hzF⟩, rfl⟩, _⟩
        refine ⟨?_, Set.mem_image_of_mem torus3Proj hz⟩
        rw [Set.mem_preimage, hProjInv_left z hz]
        exact hzF
    have hO14_sub_Q38 : O_14 ⊆ Q_38 := fun z hz i => le_of_lt (lt_trans (hz i) (by norm_num))

    let Υ : R3 → Torus3 := fun y => torus3Proj (Sig_fwd y)
    let Υ_inv : Torus3 → R3 := fun p => Sig_inv (projInv p)
    refine ⟨Υ, Υ_inv, hCont_proj.comp hCont_Sig, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine hCont_Siginv.comp (hCont_projInv_Q38.mono (Set.image_mono hO14_sub_Q38)) ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [hProjInv_left z (hO14_sub_Q38 hz)]
      exact hz
    · intro y _
      exact ⟨Sig_fwd y, hSig_mem y, rfl⟩
    · intro y
      dsimp [Υ, Υ_inv]
      rw [hProjInv_left (Sig_fwd y) (hO14_sub_Q38 (hSig_mem y)), hSig_left y]
    · rintro _ ⟨z, hz, rfl⟩
      dsimp [Υ, Υ_inv]
      rw [hProjInv_left z (hO14_sub_Q38 hz), hSig_right z hz]
    · intro V hV
      change IsOpen ((torus3Proj ∘ Sig_fwd) '' V)
      rw [Set.image_comp]
      exact hOpen_proj _ (hOpen_Sig V hV)
    · have hSig_13 : Sig_fwd '' openCube3 (13 / 3) =
          {z : R3 | ∀ i : Fin 3, |z i - (1 / 2 : ℝ)| < 13 / 64} := by
        have hNum : (13 / 3 : ℝ) / (4 * (1 + 13 / 3)) = 13 / 64 := by norm_num
        ext z
        constructor
        · rintro ⟨y, hy, rfl⟩ i
          rw [hSig_coord y i, add_sub_cancel_left, ← hNum]
          exact (hσ_lt_iff (y i) (by norm_num)).mpr (hy i)
        · intro hz
          have hz_O14 : z ∈ O_14 := fun i => lt_trans (hz i) (by norm_num)
          refine ⟨Sig_inv z, ?_, hSig_right z hz_O14⟩
          intro i
          rw [← hσ_lt_iff ((Sig_inv z) i) (by norm_num), hNum]
          have heq : 1 / 2 + σ ((Sig_inv z) i) = z i := by
            rw [← hSig_coord (Sig_inv z) i, hSig_right z hz_O14]
          have hsub : σ ((Sig_inv z) i) = z i - 1 / 2 := by linarith
          rw [hsub]
          exact hz i
      change (torus3Proj ∘ Sig_fwd) '' openCube3 (13 / 3) = pbtcOpenPuncture3 (13 / 64)
      rw [Set.image_comp, hSig_13]
      rfl
    · have hSig_box : Sig_fwd '' closedCube3 (1 / 3) =
          {z : R3 | ∀ i : Fin 3, |z i - (1 / 2 : ℝ)| ≤ 1 / 16} := by
        have hNum : (1 / 3 : ℝ) / (4 * (1 + 1 / 3)) = 1 / 16 := by norm_num
        ext z
        constructor
        · rintro ⟨y, hy, rfl⟩ i
          rw [hSig_coord y i, add_sub_cancel_left, ← hNum]
          exact (hσ_le_iff (y i) (by norm_num)).mpr (hy i)
        · intro hz
          have hz_O14 : z ∈ O_14 := fun i => lt_of_le_of_lt (hz i) (by norm_num)
          refine ⟨Sig_inv z, ?_, hSig_right z hz_O14⟩
          intro i
          rw [← hσ_le_iff ((Sig_inv z) i) (by norm_num), hNum]
          have heq : 1 / 2 + σ ((Sig_inv z) i) = z i := by
            rw [← hSig_coord (Sig_inv z) i, hSig_right z hz_O14]
          have hsub : σ ((Sig_inv z) i) = z i - 1 / 2 := by linarith
          rw [hsub]
          exact hz i
      change (torus3Proj ∘ Sig_fwd) '' closedCube3 (1 / 3) = punctureBox3 (1 / 16)
      rw [Set.image_comp, hSig_box]
      rfl

  
  let supNorm3 : R3 → ℝ := fun x => max (|x 0|) (max (|x 1|) (|x 2|))
  have hCont_sup : Continuous supNorm3 :=
    (hCont_coord 0).abs.max ((hCont_coord 1).abs.max (hCont_coord 2).abs)
  have hClosedCube_sup : ∀ (B : ℝ) (x : R3), x ∈ closedCube3 B ↔ supNorm3 x ≤ B := by
    intro B x
    simp only [closedCube3, supNorm3, Set.mem_setOf_eq, max_le_iff]
    constructor
    · intro hx; exact ⟨hx 0, hx 1, hx 2⟩
    · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
  have hOpenCube_sup : ∀ (B : ℝ) (x : R3), x ∈ openCube3 B ↔ supNorm3 x < B := by
    intro B x
    simp only [openCube3, supNorm3, Set.mem_setOf_eq, max_lt_iff]
    constructor
    · intro hx; exact ⟨hx 0, hx 1, hx 2⟩
    · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
  have hSup_smul : ∀ (c : ℝ) (x : R3), 0 ≤ c → supNorm3 (c • x) = c * supNorm3 x := by
    intro c x hc
    dsimp [supNorm3]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hc,
      ← mul_max_of_nonneg _ _ hc, ← mul_max_of_nonneg _ _ hc]
  let S_1 : Set R3 := closedCube3 1 \ openCube3 1
  have hS1_sup : ∀ x : R3, x ∈ S_1 ↔ supNorm3 x = 1 := by
    intro x
    rw [Set.mem_diff, hClosedCube_sup, hOpenCube_sup, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨le_of_eq h, ge_of_eq h⟩⟩
  have hDiff_cc_oc : ∀ (A B : ℝ) (x : R3),
      x ∈ closedCube3 B \ openCube3 A ↔ A ≤ supNorm3 x ∧ supNorm3 x ≤ B := by
    intro A B x
    rw [Set.mem_diff, hClosedCube_sup, hOpenCube_sup, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  have hDiff_oc_cc : ∀ (A B : ℝ) (x : R3),
      x ∈ openCube3 B \ closedCube3 A ↔ A < supNorm3 x ∧ supNorm3 x < B := by
    intro A B x
    rw [Set.mem_diff, hOpenCube_sup, hClosedCube_sup, not_le]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩

  have hPre_S1 : IsPreconnected S_1 := by
    let faceSet : Fin 3 → ℝ → Set R3 := fun i s => {x : R3 | x ∈ closedCube3 1 ∧ x i = s}
    have hPreFace : ∀ (i : Fin 3) (s : ℝ), IsPreconnected (faceSet i s) := by
      intro i s
      refine Convex.isPreconnected (fun x hx y hy a b ha hb hab => ⟨?_, ?_⟩)
      · intro j
        change |a * x j + b * y j| ≤ 1
        calc |a * x j + b * y j|
            ≤ |a * x j| + |b * y j| := abs_add_le _ _
          _ = a * |x j| + b * |y j| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * 1 + b * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left (hx.1 j) ha)
                (mul_le_mul_of_nonneg_left (hy.1 j) hb)
          _ = 1 := by linarith
      · change a * x i + b * y i = s
        rw [hx.2, hy.2]
        calc a * s + b * s = (a + b) * s := by ring
          _ = s := by rw [hab, one_mul]
    have hP01 : IsPreconnected (faceSet 0 1 ∪ faceSet 1 1) := by
      refine (hPreFace 0 1).union (BraidClosure.mkR3 1 1 1) ⟨?_, rfl⟩ ⟨?_, rfl⟩ (hPreFace 1 1)
      · intro j; fin_cases j <;> simp [BraidClosure.mkR3]
      · intro j; fin_cases j <;> simp [BraidClosure.mkR3]
    have hPpos : IsPreconnected ((faceSet 0 1 ∪ faceSet 1 1) ∪ faceSet 2 1) := by
      refine hP01.union (BraidClosure.mkR3 1 1 1) (Or.inl ⟨?_, rfl⟩) ⟨?_, rfl⟩ (hPreFace 2 1)
      · intro j; fin_cases j <;> simp [BraidClosure.mkR3]
      · intro j; fin_cases j <;> simp [BraidClosure.mkR3]
    have hN01 : IsPreconnected (faceSet 0 (-1) ∪ faceSet 1 (-1)) := by
      refine (hPreFace 0 (-1)).union (BraidClosure.mkR3 (-1) (-1) (-1)) ⟨?_, rfl⟩ ⟨?_, rfl⟩ (hPreFace 1 (-1))
      · intro j; fin_cases j <;> simp [BraidClosure.mkR3]
      · intro j; fin_cases j <;> simp [BraidClosure.mkR3]
    have hPneg : IsPreconnected ((faceSet 0 (-1) ∪ faceSet 1 (-1)) ∪ faceSet 2 (-1)) := by
      refine hN01.union (BraidClosure.mkR3 (-1) (-1) (-1)) (Or.inl ⟨?_, rfl⟩) ⟨?_, rfl⟩ (hPreFace 2 (-1))
      · intro j; fin_cases j <;> simp [BraidClosure.mkR3]
      · intro j; fin_cases j <;> simp [BraidClosure.mkR3]
    have hPall : IsPreconnected
        (((faceSet 0 1 ∪ faceSet 1 1) ∪ faceSet 2 1) ∪
         ((faceSet 0 (-1) ∪ faceSet 1 (-1)) ∪ faceSet 2 (-1))) := by
      refine hPpos.union (BraidClosure.mkR3 1 (-1) 1) (Or.inl (Or.inl ⟨?_, rfl⟩))
        (Or.inl (Or.inr ⟨?_, rfl⟩)) hPneg
      · intro j; fin_cases j <;> simp [BraidClosure.mkR3]
      · intro j; fin_cases j <;> simp [BraidClosure.mkR3]
    have hEq_S1 : S_1 =
        (((faceSet 0 1 ∪ faceSet 1 1) ∪ faceSet 2 1) ∪
         ((faceSet 0 (-1) ∪ faceSet 1 (-1)) ∪ faceSet 2 (-1))) := by
      ext x
      simp only [S_1, faceSet, Set.mem_diff, Set.mem_union, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hx_le, hx_nlt⟩
        simp only [openCube3, Set.mem_setOf_eq, not_forall, not_lt] at hx_nlt
        rcases hx_nlt with ⟨i, hi_ge⟩
        have hi_eq : |x i| = 1 := le_antisymm (hx_le i) hi_ge
        have hx_pm : x i = 1 ∨ x i = -1 := abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hi_eq
        fin_cases i
        · rcases hx_pm with h1 | hm1
          · exact Or.inl (Or.inl (Or.inl ⟨hx_le, h1⟩))
          · exact Or.inr (Or.inl (Or.inl ⟨hx_le, hm1⟩))
        · rcases hx_pm with h1 | hm1
          · exact Or.inl (Or.inl (Or.inr ⟨hx_le, h1⟩))
          · exact Or.inr (Or.inl (Or.inr ⟨hx_le, hm1⟩))
        · rcases hx_pm with h1 | hm1
          · exact Or.inl (Or.inr ⟨hx_le, h1⟩)
          · exact Or.inr (Or.inr ⟨hx_le, hm1⟩)
      · intro hx
        have hNotOpen : ∀ (i : Fin 3) (s : ℝ), |s| = 1 → x ∈ closedCube3 1 → x i = s →
            x ∈ closedCube3 1 ∧ x ∉ openCube3 1 := by
          intro i s hs hx1 hxi
          refine ⟨hx1, fun hlt => ?_⟩
          have hi := hlt i
          rw [hxi, hs] at hi
          linarith
        rcases hx with ((h0 | h1) | h2) | ((h0 | h1) | h2)
        · exact hNotOpen 0 1 (by norm_num) h0.1 h0.2
        · exact hNotOpen 1 1 (by norm_num) h1.1 h1.2
        · exact hNotOpen 2 1 (by norm_num) h2.1 h2.2
        · exact hNotOpen 0 (-1) (by norm_num) h0.1 h0.2
        · exact hNotOpen 1 (-1) (by norm_num) h1.1 h1.2
        · exact hNotOpen 2 (-1) (by norm_num) h2.1 h2.2
    rw [hEq_S1]
    exact hPall

  have hPre_shell : ∀ (I : Set ℝ), Convex ℝ I → (∀ t ∈ I, 0 < t) →
      IsPreconnected {x : R3 | supNorm3 x ∈ I} := by
    intro I hConvI hPosI
    have hEq : {x : R3 | supNorm3 x ∈ I} = (fun p : R3 × ℝ => p.2 • p.1) '' (S_1 ×ˢ I) := by
      ext x
      constructor
      · intro hx
        have ht_pos : 0 < supNorm3 x := hPosI _ hx
        refine ⟨((supNorm3 x)⁻¹ • x, supNorm3 x), ⟨?_, hx⟩,
          smul_inv_smul₀ (ne_of_gt ht_pos) x⟩
        rw [hS1_sup, hSup_smul _ _ (inv_nonneg.mpr (le_of_lt ht_pos)),
          inv_mul_cancel₀ (ne_of_gt ht_pos)]
      · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
        change supNorm3 (t • u) ∈ I
        rw [hSup_smul t u (le_of_lt (hPosI t ht)), (hS1_sup u).mp hu, mul_one]
        exact ht
    rw [hEq]
    exact (hPre_S1.prod hConvI.isPreconnected).image _
      (continuous_snd.smul continuous_fst).continuousOn

  have hPre_ext : ∀ R₀ : ℝ, IsPreconnected (openCube3 R₀)ᶜ := by
    intro R₀
    let extPos : Fin 3 → Set R3 := fun i => {y : R3 | R₀ ≤ y i}
    let extNeg : Fin 3 → Set R3 := fun i => {y : R3 | y i ≤ -R₀}
    have hPrePos : ∀ i : Fin 3, IsPreconnected (extPos i) := by
      intro i
      refine Convex.isPreconnected (fun x hx y hy a b ha hb hab => ?_)
      change R₀ ≤ a * x i + b * y i
      have hx' : R₀ ≤ x i := hx
      have hy' : R₀ ≤ y i := hy
      calc R₀ = (a + b) * R₀ := by rw [hab, one_mul]
        _ = a * R₀ + b * R₀ := by ring
        _ ≤ a * x i + b * y i :=
            add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
    have hPreNeg : ∀ i : Fin 3, IsPreconnected (extNeg i) := by
      intro i
      refine Convex.isPreconnected (fun x hx y hy a b ha hb hab => ?_)
      change a * x i + b * y i ≤ -R₀
      have hx' : x i ≤ -R₀ := hx
      have hy' : y i ≤ -R₀ := hy
      calc a * x i + b * y i
          ≤ a * (-R₀) + b * (-R₀) :=
            add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
        _ = (a + b) * (-R₀) := by ring
        _ = -R₀ := by rw [hab, one_mul]
    have hE01 : IsPreconnected (extPos 0 ∪ extPos 1) :=
      (hPrePos 0).union (BraidClosure.mkR3 R₀ R₀ R₀) (show R₀ ≤ R₀ from le_rfl)
        (show R₀ ≤ R₀ from le_rfl) (hPrePos 1)
    have hEpos : IsPreconnected ((extPos 0 ∪ extPos 1) ∪ extPos 2) :=
      hE01.union (BraidClosure.mkR3 R₀ R₀ R₀) (Or.inl (show R₀ ≤ R₀ from le_rfl))
        (show R₀ ≤ R₀ from le_rfl) (hPrePos 2)
    have hF01 : IsPreconnected (extNeg 0 ∪ extNeg 1) :=
      (hPreNeg 0).union (BraidClosure.mkR3 (-R₀) (-R₀) (-R₀)) (show -R₀ ≤ -R₀ from le_rfl)
        (show -R₀ ≤ -R₀ from le_rfl) (hPreNeg 1)
    have hEneg : IsPreconnected ((extNeg 0 ∪ extNeg 1) ∪ extNeg 2) :=
      hF01.union (BraidClosure.mkR3 (-R₀) (-R₀) (-R₀)) (Or.inl (show -R₀ ≤ -R₀ from le_rfl))
        (show -R₀ ≤ -R₀ from le_rfl) (hPreNeg 2)
    have hEall : IsPreconnected
        (((extPos 0 ∪ extPos 1) ∪ extPos 2) ∪ ((extNeg 0 ∪ extNeg 1) ∪ extNeg 2)) :=
      hEpos.union (BraidClosure.mkR3 R₀ (-R₀) R₀) (Or.inl (Or.inl (show R₀ ≤ R₀ from le_rfl)))
        (Or.inl (Or.inr (show -R₀ ≤ -R₀ from le_rfl))) hEneg
    have hEq_ext : (openCube3 R₀)ᶜ =
        (((extPos 0 ∪ extPos 1) ∪ extPos 2) ∪ ((extNeg 0 ∪ extNeg 1) ∪ extNeg 2)) := by
      ext y
      simp only [openCube3, extPos, extNeg, Set.mem_compl_iff, Set.mem_union, Set.mem_setOf_eq,
        not_forall, not_lt]
      constructor
      · rintro ⟨i, hi⟩
        have hpm : R₀ ≤ y i ∨ y i ≤ -R₀ :=
          (le_abs.mp hi).imp id (fun h => by linarith)
        fin_cases i
        · rcases hpm with h | h
          · exact Or.inl (Or.inl (Or.inl h))
          · exact Or.inr (Or.inl (Or.inl h))
        · rcases hpm with h | h
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inr (Or.inl (Or.inr h))
        · rcases hpm with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
      · rintro (((h | h) | h) | ((h | h) | h))
        · exact ⟨0, le_trans h (le_abs_self _)⟩
        · exact ⟨1, le_trans h (le_abs_self _)⟩
        · exact ⟨2, le_trans h (le_abs_self _)⟩
        · exact ⟨0, le_trans (by linarith) (neg_le_abs _)⟩
        · exact ⟨1, le_trans (by linarith) (neg_le_abs _)⟩
        · exact ⟨2, le_trans (by linarith) (neg_le_abs _)⟩
    rw [hEq_ext]
    exact hEall

  
  let C_bic : Set R3 := closedCube3 (5 / 4) \ openCube3 (3 / 4)
  let O_bic : Set R3 := openCube3 (5 / 4) \ closedCube3 (3 / 4)
  let C_mid : Set R3 := closedCube3 (9 / 8) \ openCube3 (7 / 8)
  let O_mid : Set R3 := openCube3 (9 / 8) \ closedCube3 (7 / 8)
  let C_lo : Set R3 := closedCube3 (7 / 8) \ openCube3 (3 / 4)
  let C_hi : Set R3 := closedCube3 (5 / 4) \ openCube3 (9 / 8)

  have hCompact_Cbic : IsCompact C_bic := (hCompactCube (5 / 4)).diff (hOpenCube (3 / 4))
  have hCompact_Cmid : IsCompact C_mid := (hCompactCube (9 / 8)).diff (hOpenCube (7 / 8))
  have hOpen_Omid : IsOpen O_mid := IsOpen.sdiff (hOpenCube (9 / 8)) (hClosedCube (7 / 8))
  have hCmid_sub_Cbic : C_mid ⊆ C_bic := by
    intro x hx
    rw [hDiff_cc_oc] at hx ⊢
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hOmid_sub_Obic : O_mid ⊆ O_bic := by
    intro x hx
    rw [hDiff_oc_cc] at hx ⊢
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hObic_sub_Cbic : O_bic ⊆ C_bic := by
    intro x hx
    rw [hDiff_oc_cc] at hx
    rw [hDiff_cc_oc]
    exact ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  have hOmid_sub_Cmid : O_mid ⊆ C_mid := by
    intro x hx
    rw [hDiff_oc_cc] at hx
    rw [hDiff_cc_oc]
    exact ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  have hClo_sub_Cbic : C_lo ⊆ C_bic := by
    intro x hx
    rw [hDiff_cc_oc] at hx ⊢
    exact ⟨hx.1, by linarith [hx.2]⟩
  have hChi_sub_Cbic : C_hi ⊆ C_bic := by
    intro x hx
    rw [hDiff_cc_oc] at hx ⊢
    exact ⟨by linarith [hx.1], hx.2⟩
  have hS1_sub_Cbic : S_1 ⊆ C_bic := by
    intro x hx
    rw [hDiff_cc_oc, (hS1_sup x).mp hx]
    norm_num
  have hS1_sub_Obic : S_1 ⊆ O_bic := by
    intro x hx
    rw [hDiff_oc_cc, (hS1_sup x).mp hx]
    norm_num

  have hPre_Cbic : IsPreconnected C_bic := by
    have hEq : C_bic = {x : R3 | supNorm3 x ∈ Set.Icc (3 / 4 : ℝ) (5 / 4)} := by
      ext x; exact hDiff_cc_oc _ _ x
    rw [hEq]
    exact hPre_shell _ (convex_Icc _ _) (fun t ht => by linarith [ht.1])
  have hPre_Cmid : IsPreconnected C_mid := by
    have hEq : C_mid = {x : R3 | supNorm3 x ∈ Set.Icc (7 / 8 : ℝ) (9 / 8)} := by
      ext x; exact hDiff_cc_oc _ _ x
    rw [hEq]
    exact hPre_shell _ (convex_Icc _ _) (fun t ht => by linarith [ht.1])
  have hPre_Clo : IsPreconnected C_lo := by
    have hEq : C_lo = {x : R3 | supNorm3 x ∈ Set.Icc (3 / 4 : ℝ) (7 / 8)} := by
      ext x; exact hDiff_cc_oc _ _ x
    rw [hEq]
    exact hPre_shell _ (convex_Icc _ _) (fun t ht => by linarith [ht.1])
  have hPre_Chi : IsPreconnected C_hi := by
    have hEq : C_hi = {x : R3 | supNorm3 x ∈ Set.Icc (9 / 8 : ℝ) (5 / 4)} := by
      ext x; exact hDiff_cc_oc _ _ x
    rw [hEq]
    exact hPre_shell _ (convex_Icc _ _) (fun t ht => by linarith [ht.1])

  let τ_pos : R3 → R3 := fun x => ((supNorm3 x + 1) / (2 * supNorm3 x)) • x
  let τ_neg : R3 → R3 := fun x => ((3 - supNorm3 x) / (2 * supNorm3 x)) • x
  have hCont_τpos : ContinuousOn τ_pos C_bic := by
    refine (((hCont_sup.add continuous_const).continuousOn.div
      (continuous_const.mul hCont_sup).continuousOn ?_)).smul continuousOn_id
    intro x hx
    have hb := (hDiff_cc_oc _ _ x).mp hx
    change 2 * supNorm3 x ≠ 0
    linarith
  have hCont_τneg : ContinuousOn τ_neg C_bic := by
    refine (((continuous_const.sub hCont_sup).continuousOn.div
      (continuous_const.mul hCont_sup).continuousOn ?_)).smul continuousOn_id
    intro x hx
    have hb := (hDiff_cc_oc _ _ x).mp hx
    change 2 * supNorm3 x ≠ 0
    linarith
  have hSup_τpos : ∀ x ∈ C_bic, supNorm3 (τ_pos x) = (supNorm3 x + 1) / 2 := by
    intro x hx
    rcases (hDiff_cc_oc _ _ x).mp hx with ⟨hlo, _⟩
    have hr_pos : 0 < supNorm3 x := by linarith
    have hc_nonneg : 0 ≤ (supNorm3 x + 1) / (2 * supNorm3 x) :=
      div_nonneg (by linarith) (by linarith)
    dsimp [τ_pos]
    rw [hSup_smul _ _ hc_nonneg]
    have hne : supNorm3 x ≠ 0 := ne_of_gt hr_pos
    field_simp
  have hSup_τneg : ∀ x ∈ C_bic, supNorm3 (τ_neg x) = (3 - supNorm3 x) / 2 := by
    intro x hx
    rcases (hDiff_cc_oc _ _ x).mp hx with ⟨hlo, hhi⟩
    have hr_pos : 0 < supNorm3 x := by linarith
    have hc_nonneg : 0 ≤ (3 - supNorm3 x) / (2 * supNorm3 x) :=
      div_nonneg (by linarith) (by linarith)
    dsimp [τ_neg]
    rw [hSup_smul _ _ hc_nonneg]
    have hne : supNorm3 x ≠ 0 := ne_of_gt hr_pos
    field_simp
  have hMaps_τpos : Set.MapsTo τ_pos C_bic C_mid := by
    intro x hx
    rcases (hDiff_cc_oc _ _ x).mp hx with ⟨hlo, hhi⟩
    rw [hDiff_cc_oc, hSup_τpos x hx]
    exact ⟨by linarith, by linarith⟩
  have hMaps_τneg : Set.MapsTo τ_neg C_bic C_mid := by
    intro x hx
    rcases (hDiff_cc_oc _ _ x).mp hx with ⟨hlo, hhi⟩
    rw [hDiff_cc_oc, hSup_τneg x hx]
    exact ⟨by linarith, by linarith⟩
  have hInj_τpos : Set.InjOn τ_pos C_bic := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hr_eq : supNorm3 x₁ = supNorm3 x₂ := by
      have h1 := hSup_τpos x₁ hx₁
      have h2 := hSup_τpos x₂ hx₂
      rw [hEq] at h1
      linarith
    rcases (hDiff_cc_oc _ _ x₁).mp hx₁ with ⟨hlo₁, _⟩
    have hc_ne : (supNorm3 x₂ + 1) / (2 * supNorm3 x₂) ≠ 0 := by
      rw [← hr_eq]
      exact div_ne_zero (by linarith) (by linarith)
    dsimp [τ_pos] at hEq
    rw [hr_eq] at hEq
    exact smul_right_injective R3 hc_ne hEq
  have hInj_τneg : Set.InjOn τ_neg C_bic := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hr_eq : supNorm3 x₁ = supNorm3 x₂ := by
      have h1 := hSup_τneg x₁ hx₁
      have h2 := hSup_τneg x₂ hx₂
      rw [hEq] at h1
      linarith
    rcases (hDiff_cc_oc _ _ x₁).mp hx₁ with ⟨hlo₁, hhi₁⟩
    have hc_ne : (3 - supNorm3 x₂) / (2 * supNorm3 x₂) ≠ 0 := by
      rw [← hr_eq]
      exact div_ne_zero (by linarith) (by linarith)
    dsimp [τ_neg] at hEq
    rw [hr_eq] at hEq
    exact smul_right_injective R3 hc_ne hEq
  have hImg_τpos : τ_pos '' C_bic = C_mid := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hMaps_τpos hx
    · intro hz
      rcases (hDiff_cc_oc _ _ z).mp hz with ⟨hlo, hhi⟩
      have hz_pos : 0 < supNorm3 z := by linarith
      let x : R3 := ((2 * supNorm3 z - 1) / supNorm3 z) • z
      have hc_nonneg : 0 ≤ (2 * supNorm3 z - 1) / supNorm3 z :=
        div_nonneg (by linarith) (le_of_lt hz_pos)
      have hx_sup : supNorm3 x = 2 * supNorm3 z - 1 := by
        dsimp [x]
        rw [hSup_smul _ _ hc_nonneg, div_mul_cancel₀ _ (ne_of_gt hz_pos)]
      have hx_mem : x ∈ C_bic := by
        rw [hDiff_cc_oc, hx_sup]
        exact ⟨by linarith, by linarith⟩
      refine ⟨x, hx_mem, ?_⟩
      dsimp [τ_pos, x]
      rw [hx_sup, smul_smul]
      have h1 : ((2 * supNorm3 z - 1 + 1) / (2 * (2 * supNorm3 z - 1))) *
          ((2 * supNorm3 z - 1) / supNorm3 z) = 1 := by
        have hne1 : supNorm3 z ≠ 0 := ne_of_gt hz_pos
        have hne2 : 2 * supNorm3 z - 1 ≠ 0 := by linarith
        field_simp
        ring
      rw [h1, one_smul]
  have hImg_τneg : τ_neg '' C_bic = C_mid := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hMaps_τneg hx
    · intro hz
      rcases (hDiff_cc_oc _ _ z).mp hz with ⟨hlo, hhi⟩
      have hz_pos : 0 < supNorm3 z := by linarith
      let x : R3 := ((3 - 2 * supNorm3 z) / supNorm3 z) • z
      have hc_nonneg : 0 ≤ (3 - 2 * supNorm3 z) / supNorm3 z :=
        div_nonneg (by linarith) (le_of_lt hz_pos)
      have hx_sup : supNorm3 x = 3 - 2 * supNorm3 z := by
        dsimp [x]
        rw [hSup_smul _ _ hc_nonneg, div_mul_cancel₀ _ (ne_of_gt hz_pos)]
      have hx_mem : x ∈ C_bic := by
        rw [hDiff_cc_oc, hx_sup]
        exact ⟨by linarith, by linarith⟩
      refine ⟨x, hx_mem, ?_⟩
      dsimp [τ_neg, x]
      rw [hx_sup, smul_smul]
      have h1 : ((3 - (3 - 2 * supNorm3 z)) / (2 * (3 - 2 * supNorm3 z))) *
          ((3 - 2 * supNorm3 z) / supNorm3 z) = 1 := by
        have hne1 : supNorm3 z ≠ 0 := ne_of_gt hz_pos
        have hne2 : 3 - 2 * supNorm3 z ≠ 0 := by linarith
        field_simp
        ring
      rw [h1, one_smul]
  have hτpos_S1 : ∀ x ∈ S_1, τ_pos x = x := by
    intro x hx
    have hr1 : supNorm3 x = 1 := (hS1_sup x).mp hx
    dsimp [τ_pos]
    rw [hr1]
    norm_num
  have hτneg_S1 : ∀ x ∈ S_1, τ_neg x = x := by
    intro x hx
    have hr1 : supNorm3 x = 1 := (hS1_sup x).mp hx
    dsimp [τ_neg]
    rw [hr1]
    norm_num

  have hSingleSphere : ∀ (R₀ : ℝ) (e : R3 → R3),
      0 < R₀ →
      ContinuousOn e C_bic →
      Set.InjOn e C_bic →
      e '' C_bic ⊆ openCube3 R₀ →
      IsOpen (e '' O_bic) →
      ∃ (E_in : Set R3) (B_homeo B_homeo_inv : R3 → R3),
        IsCompact E_in ∧
        E_in ⊆ openCube3 R₀ ∧
        E_in \ interior E_in = e '' S_1 ∧
        (((∀ x ∈ openCube3 1 \ openCube3 (3 / 4), e x ∈ interior E_in) ∧
          (∀ x ∈ closedCube3 (5 / 4) \ closedCube3 1, e x ∉ E_in)) ∨
         ((∀ x ∈ closedCube3 (5 / 4) \ closedCube3 1, e x ∈ interior E_in) ∧
          (∀ x ∈ openCube3 1 \ openCube3 (3 / 4), e x ∉ E_in))) ∧
        ContinuousOn B_homeo (closedCube3 1) ∧
        ContinuousOn B_homeo_inv E_in ∧
        Set.MapsTo B_homeo (closedCube3 1) E_in ∧
        Set.MapsTo B_homeo_inv E_in (closedCube3 1) ∧
        (∀ x ∈ closedCube3 1, B_homeo_inv (B_homeo x) = x) ∧
        (∀ y ∈ E_in, B_homeo (B_homeo_inv y) = y) ∧
        (∀ x ∈ S_1, B_homeo x = e x) := by
    intro R₀ e hR₀ he_cont' he_inj' he_sub' he_open'

    let e_inv : R3 → R3 := fun y =>
      if hy : ∃ x ∈ C_bic, e x = y then Classical.choose hy else 0
    have he_inv_left : ∀ x ∈ C_bic, e_inv (e x) = x := by
      intro x hx
      have hex : ∃ x' ∈ C_bic, e x' = e x := ⟨x, hx, rfl⟩
      dsimp [e_inv]
      rw [dif_pos hex]
      rcases Classical.choose_spec hex with ⟨hx', hEq⟩
      exact he_inj' hx' hx hEq
    have hCont_einv : ContinuousOn e_inv (e '' C_bic) := by
      rw [continuousOn_iff_isClosed]
      intro F hClosed_F
      have hComp_CF : IsCompact (C_bic ∩ F) := hCompact_Cbic.inter_right hClosed_F
      have hClosed_img : IsClosed (e '' (C_bic ∩ F)) :=
        (hComp_CF.image_of_continuousOn (he_cont'.mono Set.inter_subset_left)).isClosed
      refine ⟨e '' (C_bic ∩ F), hClosed_img, ?_⟩
      ext y
      constructor
      · rintro ⟨hyF, x, hx, rfl⟩
        rw [Set.mem_preimage, he_inv_left x hx] at hyF
        exact ⟨⟨x, ⟨hx, hyF⟩, rfl⟩, Set.mem_image_of_mem e hx⟩
      · rintro ⟨⟨x, ⟨hx, hxF⟩, rfl⟩, _⟩
        refine ⟨?_, Set.mem_image_of_mem e hx⟩
        rw [Set.mem_preimage, he_inv_left x hx]
        exact hxF

    have hClosed_eCmid : IsClosed (e '' C_mid) :=
      (hCompact_Cmid.image_of_continuousOn (he_cont'.mono hCmid_sub_Cbic)).isClosed
    have hOpen_eOmid : IsOpen (e '' O_mid) := by
      have hComp_diff : IsCompact (C_bic \ O_mid) := hCompact_Cbic.diff hOpen_Omid
      have hClosed_diff : IsClosed (e '' (C_bic \ O_mid)) :=
        (hComp_diff.image_of_continuousOn (he_cont'.mono Set.diff_subset)).isClosed
      have hEq : e '' O_mid = (e '' O_bic) ∩ (e '' (C_bic \ O_mid))ᶜ := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨Set.mem_image_of_mem e (hOmid_sub_Obic hx), ?_⟩
          rintro ⟨x', ⟨hx'_bic, hx'_nmid⟩, hEq⟩
          have hx_eq : x' = x := he_inj' hx'_bic (hObic_sub_Cbic (hOmid_sub_Obic hx)) hEq
          exact hx'_nmid (hx_eq ▸ hx)
        · rintro ⟨⟨x, hx_obic, rfl⟩, hnot⟩
          by_cases hx_mid : x ∈ O_mid
          · exact Set.mem_image_of_mem e hx_mid
          · exfalso
            exact hnot (Set.mem_image_of_mem e ⟨hObic_sub_Cbic hx_obic, hx_mid⟩)
      rw [hEq]
      exact he_open'.inter hClosed_diff.isOpen_compl

    let hc := AddCircle.isCoveringMap_coe (1 : ℝ)
    let μ : R3 → AddCircle (1 : ℝ) := fun y =>
      if y ∈ e '' C_mid then
        QuotientAddGroup.mk (4 * (supNorm3 (e_inv y) - 7 / 8))
      else 0
    have hμ_out_Omid : ∀ y ∈ (e '' O_mid)ᶜ, μ y = 0 := by
      intro y hy
      by_cases hy_mid : y ∈ e '' C_mid
      · dsimp [μ]
        rw [if_pos hy_mid]
        rcases hy_mid with ⟨x, hx_mid, rfl⟩
        rw [he_inv_left x (hCmid_sub_Cbic hx_mid)]
        have hx_nout : x ∉ O_mid := fun hxO => hy (Set.mem_image_of_mem e hxO)
        rcases (hDiff_cc_oc _ _ x).mp hx_mid with ⟨hlo, hhi⟩
        rw [hDiff_oc_cc, not_and_or, not_lt, not_lt] at hx_nout
        rcases hx_nout with hle | hge
        · have heq : supNorm3 x = 7 / 8 := le_antisymm hle hlo
          rw [heq, show (4 : ℝ) * (7 / 8 - 7 / 8) = 0 by norm_num]
          exact AddCircle.coe_zero (1 : ℝ)
        · have heq : supNorm3 x = 9 / 8 := le_antisymm hhi hge
          rw [heq, show (4 : ℝ) * (9 / 8 - 7 / 8) = 1 by norm_num]
          exact AddCircle.coe_period (1 : ℝ)
      · dsimp [μ]
        rw [if_neg hy_mid]
    have hCont_μ : Continuous μ := by
      rw [← continuousOn_univ]
      have hUniv : (Set.univ : Set R3) = (e '' C_mid) ∪ (e '' O_mid)ᶜ := by
        ext y
        simp only [Set.mem_univ, Set.mem_union, Set.mem_compl_iff, true_iff]
        by_cases hy : y ∈ e '' C_mid
        · exact Or.inl hy
        · exact Or.inr (fun hyO => hy (Set.image_mono hOmid_sub_Cmid hyO))
      rw [hUniv]
      refine ContinuousOn.union_of_isClosed ?_ ?_ hClosed_eCmid hOpen_eOmid.isClosed_compl
      · have hFormula : ContinuousOn
            (fun y : R3 => (QuotientAddGroup.mk (4 * (supNorm3 (e_inv y) - 7 / 8)) : AddCircle (1 : ℝ)))
            (e '' C_mid) :=
          hc.continuous.comp_continuousOn
            (continuousOn_const.mul ((hCont_sup.comp_continuousOn
              (hCont_einv.mono (Set.image_mono hCmid_sub_Cbic))).sub continuousOn_const))
        exact hFormula.congr (fun y hy => by dsimp [μ]; rw [if_pos hy])
      · exact continuousOn_const.congr (fun y hy => hμ_out_Omid y hy)

    let y_inf : R3 := BraidClosure.mkR3 (R₀ + 1) 0 0
    have hy_inf_ext : y_inf ∈ (openCube3 R₀)ᶜ := by
      intro h_in
      have h0 : |R₀ + 1| < R₀ := h_in 0
      rw [abs_of_pos (by linarith)] at h0
      linarith
    have hμ_ext : ∀ y ∈ (openCube3 R₀)ᶜ, μ y = 0 := by
      intro y hy
      have hy_nmid : y ∉ e '' C_mid :=
        fun hm => hy (he_sub' (Set.image_mono hCmid_sub_Cbic hm))
      dsimp [μ]
      rw [if_neg hy_nmid]

    let H_map : C(↑unitInterval × R3, AddCircle (1 : ℝ)) := {
      toFun := fun p => μ ((1 - (p.1 : ℝ)) • y_inf + (p.1 : ℝ) • p.2)
      continuous_toFun := hCont_μ.comp
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const).add
          ((continuous_subtype_val.comp continuous_fst).smul continuous_snd))
    }
    let f0_map : C(R3, ℝ) := ContinuousMap.const R3 (0 : ℝ)
    have hH0 : ∀ y : R3, H_map (0, y) = QuotientAddGroup.mk (f0_map y) := by
      intro y
      change μ ((1 - (0 : ℝ)) • y_inf + (0 : ℝ) • y) = QuotientAddGroup.mk (0 : ℝ)
      rw [sub_zero, one_smul, zero_smul, add_zero,
        hμ_ext y_inf hy_inf_ext, AddCircle.coe_zero (1 : ℝ)]
    let H_til := hc.liftHomotopy H_map f0_map hH0
    let μ_til : R3 → ℝ := fun y => H_til (1, y)
    have hCont_μtil : Continuous μ_til :=
      H_til.continuous.comp (continuous_const.prodMk continuous_id)
    have hμtil_lifts : ∀ y : R3, (QuotientAddGroup.mk (μ_til y) : AddCircle (1 : ℝ)) = μ y := by
      intro y
      have hL := congrFun (hc.liftHomotopy_lifts H_map f0_map hH0) (1, y)
      change QuotientAddGroup.mk (μ_til y) =
        μ ((1 - (1 : ℝ)) • y_inf + (1 : ℝ) • y) at hL
      rw [sub_self, zero_smul, one_smul, zero_add] at hL
      exact hL

    have hμtil_yinf : μ_til y_inf = 0 := by
      let γ₁ : unitInterval → ℝ := fun t => H_til (t, y_inf)
      let γ₂ : unitInterval → ℝ := fun _ => 0
      have hComp_γ : (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ γ₁ =
          (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ γ₂ := by
        funext t
        have hL := congrFun (hc.liftHomotopy_lifts H_map f0_map hH0) (t, y_inf)
        change QuotientAddGroup.mk (γ₁ t) =
          μ ((1 - (t : ℝ)) • y_inf + (t : ℝ) • y_inf) at hL
        have hComb : (1 - (t : ℝ)) • y_inf + (t : ℝ) • y_inf = y_inf := by
          rw [← add_smul, sub_add_cancel, one_smul]
        rw [hComb, hμ_ext y_inf hy_inf_ext] at hL
        change QuotientAddGroup.mk (γ₁ t) = QuotientAddGroup.mk (0 : ℝ)
        rw [hL, AddCircle.coe_zero (1 : ℝ)]
      have hγ0 : γ₁ 0 = γ₂ 0 := hc.liftHomotopy_zero H_map f0_map hH0 y_inf
      have hEq_γ := hc.eq_of_comp_eq
        (H_til.continuous.comp (continuous_id.prodMk continuous_const))
        continuous_const hComp_γ (0 : unitInterval) hγ0
      exact congrFun hEq_γ 1

    have hμtil_ext : ∀ y ∈ (openCube3 R₀)ᶜ, μ_til y = 0 := by
      haveI : PreconnectedSpace ↥(openCube3 R₀)ᶜ :=
        isPreconnected_iff_preconnectedSpace.mp (hPre_ext R₀)
      let g₁ : ↥(openCube3 R₀)ᶜ → ℝ := fun z => μ_til z.1
      let g₂ : ↥(openCube3 R₀)ᶜ → ℝ := fun _ => 0
      have hComp_g : (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ g₁ =
          (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ g₂ := by
        funext z
        change QuotientAddGroup.mk (μ_til z.1) = QuotientAddGroup.mk (0 : ℝ)
        rw [hμtil_lifts z.1, hμ_ext z.1 z.2, AddCircle.coe_zero (1 : ℝ)]
      have hg_eq := hc.eq_of_comp_eq (hCont_μtil.comp continuous_subtype_val)
        continuous_const hComp_g ⟨y_inf, hy_inf_ext⟩ hμtil_yinf
      intro y hy
      exact congrFun hg_eq ⟨y, hy⟩

    let x_in : R3 := BraidClosure.mkR3 (7 / 8) 0 0
    have hxin_sup : supNorm3 x_in = 7 / 8 := by
      dsimp [supNorm3, x_in, BraidClosure.mkR3]; norm_num
    have hxin_mid : x_in ∈ C_mid := by
      rw [hDiff_cc_oc, hxin_sup]; exact ⟨le_rfl, by norm_num⟩
    have hxin_elo : x_in ∈ C_lo := by
      rw [hDiff_cc_oc, hxin_sup]; exact ⟨by norm_num, le_rfl⟩
    have hexin_nout : e x_in ∉ e '' O_mid := by
      rintro ⟨x', hx', hEq⟩
      have hx_eq : x' = x_in := he_inj' (hObic_sub_Cbic (hOmid_sub_Obic hx')) (hCmid_sub_Cbic hxin_mid) hEq
      have hlt := ((hDiff_oc_cc _ _ x').mp hx').1
      rw [hx_eq, hxin_sup] at hlt
      linarith
    have hmk_xin : (QuotientAddGroup.mk (μ_til (e x_in)) : AddCircle (1 : ℝ)) = 0 := by
      rw [hμtil_lifts, hμ_out_Omid _ hexin_nout]
    obtain ⟨k, hk_smul⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hmk_xin
    rw [zsmul_one] at hk_smul
    have hμtil_xin : μ_til (e x_in) = (k : ℝ) := hk_smul.symm

    have hμtil_Cmid : ∀ x ∈ C_mid, μ_til (e x) = (k : ℝ) + 4 * (supNorm3 x - 7 / 8) := by
      haveI : PreconnectedSpace ↥C_mid := isPreconnected_iff_preconnectedSpace.mp hPre_Cmid
      let f₁ : ↥C_mid → ℝ := fun z => μ_til (e z.1)
      let f₂ : ↥C_mid → ℝ := fun z => (k : ℝ) + 4 * (supNorm3 z.1 - 7 / 8)
      have hCont_f₁ : Continuous f₁ :=
        hCont_μtil.comp (continuousOn_iff_continuous_restrict.mp (he_cont'.mono hCmid_sub_Cbic))
      have hCont_f₂ : Continuous f₂ :=
        continuous_const.add (continuous_const.mul ((hCont_sup.comp continuous_subtype_val).sub continuous_const))
      have hmk_k : (QuotientAddGroup.mk (k : ℝ) : AddCircle (1 : ℝ)) = 0 :=
        (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, zsmul_one k⟩
      have hComp_f : (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ f₁ =
          (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ f₂ := by
        funext z
        change QuotientAddGroup.mk (μ_til (e z.1)) =
          QuotientAddGroup.mk ((k : ℝ) + 4 * (supNorm3 z.1 - 7 / 8))
        rw [hμtil_lifts (e z.1)]
        dsimp [μ]
        rw [if_pos (Set.mem_image_of_mem e z.2), he_inv_left z.1 (hCmid_sub_Cbic z.2)]
        change QuotientAddGroup.mk (4 * (supNorm3 z.1 - 7 / 8)) =
          QuotientAddGroup.mk (k : ℝ) + QuotientAddGroup.mk (4 * (supNorm3 z.1 - 7 / 8))
        rw [hmk_k, zero_add]
      have hf0 : f₁ ⟨x_in, hxin_mid⟩ = f₂ ⟨x_in, hxin_mid⟩ := by
        dsimp [f₁, f₂]
        rw [hμtil_xin, hxin_sup]
        ring
      have hf_eq := hc.eq_of_comp_eq hCont_f₁ hCont_f₂ hComp_f ⟨x_in, hxin_mid⟩ hf0
      intro x hx
      exact congrFun hf_eq ⟨x, hx⟩

    have hμtil_int_outside : ∀ y ∉ e '' O_mid, ∃ n : ℤ, μ_til y = (n : ℝ) := by
      intro y hy
      have h0 : (QuotientAddGroup.mk (μ_til y) : AddCircle (1 : ℝ)) = 0 := by
        rw [hμtil_lifts y, hμ_out_Omid y hy]
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0
      rw [zsmul_one] at hn
      exact ⟨n, hn.symm⟩
    have hNo_hi_half : ∀ y : R3, μ_til y ≠ (k : ℝ) + 3 / 2 := by
      intro y hEq
      by_cases hy : y ∈ e '' C_mid
      · rcases hy with ⟨x, hx, rfl⟩
        have hb := (hDiff_cc_oc _ _ x).mp hx
        have hval := hμtil_Cmid x hx
        linarith
      · have hy_nout : y ∉ e '' O_mid := fun hO => hy (Set.image_mono hOmid_sub_Cmid hO)
        obtain ⟨n, hn⟩ := hμtil_int_outside y hy_nout
        have hlt1 : (k : ℝ) + 1 < (n : ℝ) := by linarith
        have hlt2 : (n : ℝ) < (k : ℝ) + 2 := by linarith
        have hi1 : k + 1 < n := by exact_mod_cast hlt1
        have hi2 : n < k + 2 := by exact_mod_cast hlt2
        omega
    have hNo_lo_half : ∀ y : R3, μ_til y ≠ (k : ℝ) - 1 / 2 := by
      intro y hEq
      by_cases hy : y ∈ e '' C_mid
      · rcases hy with ⟨x, hx, rfl⟩
        have hb := (hDiff_cc_oc _ _ x).mp hx
        have hval := hμtil_Cmid x hx
        linarith
      · have hy_nout : y ∉ e '' O_mid := fun hO => hy (Set.image_mono hOmid_sub_Cmid hO)
        obtain ⟨n, hn⟩ := hμtil_int_outside y hy_nout
        have hlt1 : (k : ℝ) - 1 < (n : ℝ) := by linarith
        have hlt2 : (n : ℝ) < (k : ℝ) := by linarith
        have hi1 : k - 1 < n := by exact_mod_cast hlt1
        have hi2 : n < k := by exact_mod_cast hlt2
        omega
    have hμtil_lt_hi : ∀ y : R3, μ_til y < (k : ℝ) + 3 / 2 := by
      have hSub : (Set.univ : Set R3) ⊆
          {y : R3 | μ_til y < (k : ℝ) + 3 / 2} := by
        refine isPreconnected_univ.subset_left_of_subset_union
          (isOpen_lt hCont_μtil continuous_const)
          (isOpen_lt continuous_const hCont_μtil)
          (Set.disjoint_left.mpr fun y h1 h2 => by simp only [Set.mem_setOf_eq] at h1 h2; linarith)
          (fun y _ => lt_or_gt_of_ne (hNo_hi_half y))
          ⟨e x_in, trivial, by change μ_til (e x_in) < _; linarith [hμtil_xin]⟩
      intro y
      exact hSub trivial
    have hμtil_gt_lo : ∀ y : R3, (k : ℝ) - 1 / 2 < μ_til y := by
      have hSub : (Set.univ : Set R3) ⊆
          {y : R3 | (k : ℝ) - 1 / 2 < μ_til y} := by
        refine isPreconnected_univ.subset_left_of_subset_union
          (isOpen_lt continuous_const hCont_μtil)
          (isOpen_lt hCont_μtil continuous_const)
          (Set.disjoint_left.mpr fun y h1 h2 => by simp only [Set.mem_setOf_eq] at h1 h2; linarith)
          (fun y _ => (lt_or_gt_of_ne (hNo_lo_half y)).symm)
          ⟨e x_in, trivial, by change _ < μ_til (e x_in); linarith [hμtil_xin]⟩
      intro y
      exact hSub trivial
    have hμtil_out_two_vals : ∀ y ∉ e '' O_mid, μ_til y = (k : ℝ) ∨ μ_til y = (k : ℝ) + 1 := by
      intro y hy
      obtain ⟨n, hn⟩ := hμtil_int_outside y hy
      have hlo : (k : ℝ) - 1 < (n : ℝ) := by linarith [hμtil_gt_lo y]
      have hhi : (n : ℝ) < (k : ℝ) + 2 := by linarith [hμtil_lt_hi y]
      have hilo : k - 1 < n := by exact_mod_cast hlo
      have hihi : n < k + 2 := by exact_mod_cast hhi
      have hnk : n = k ∨ n = k + 1 := by omega
      rcases hnk with rfl | rfl
      · exact Or.inl hn
      · exact Or.inr (by push_cast at hn; exact hn)

    have hk_cases : k = -1 ∨ k = 0 := by
      have hy_nout : y_inf ∉ e '' O_mid :=
        fun hO => hy_inf_ext (he_sub' (Set.image_mono (hOmid_sub_Cmid.trans hCmid_sub_Cbic) hO))
      rcases hμtil_out_two_vals y_inf hy_nout with h0 | h1
      · rw [hμtil_yinf] at h0
        have hk0 : k = 0 := by exact_mod_cast h0.symm
        exact Or.inr hk0
      · rw [hμtil_yinf] at h1
        have hkm1 : k + 1 = 0 := by exact_mod_cast h1.symm
        exact Or.inl (by omega)

    have hμtil_Clo : ∀ x ∈ C_lo, μ_til (e x) = (k : ℝ) := by
      have hPre_img : IsPreconnected (e '' C_lo) :=
        hPre_Clo.image e (he_cont'.mono hClo_sub_Cbic)
      have hDisj_Omid : ∀ x ∈ C_lo, e x ∉ e '' O_mid := by
        intro x hx ⟨x', hx', hEq⟩
        have hx_eq := he_inj' (hObic_sub_Cbic (hOmid_sub_Obic hx')) (hClo_sub_Cbic hx) hEq
        have h1 := ((hDiff_oc_cc _ _ x').mp hx').1
        have h2 := ((hDiff_cc_oc _ _ x).mp hx).2
        rw [hx_eq] at h1
        linarith
      let V_lo : Set R3 := {y : R3 | μ_til y < (k : ℝ) + 1 / 2}
      let V_hi : Set R3 := {y : R3 | (k : ℝ) + 1 / 2 < μ_til y}
      have hSub : e '' C_lo ⊆ V_lo := by
        refine hPre_img.subset_left_of_subset_union
          (isOpen_lt hCont_μtil continuous_const)
          (isOpen_lt continuous_const hCont_μtil)
          (Set.disjoint_left.mpr fun y (h1 : μ_til y < (k : ℝ) + 1 / 2)
            (h2 : (k : ℝ) + 1 / 2 < μ_til y) => by linarith)
          ?_
          ⟨e x_in, Set.mem_image_of_mem e hxin_elo,
            show μ_til (e x_in) < (k : ℝ) + 1 / 2 by linarith [hμtil_xin]⟩
        rintro _ ⟨x, hx, rfl⟩
        rcases hμtil_out_two_vals (e x) (hDisj_Omid x hx) with h0 | h1
        · exact Or.inl (show μ_til (e x) < (k : ℝ) + 1 / 2 by linarith)
        · exact Or.inr (show (k : ℝ) + 1 / 2 < μ_til (e x) by linarith)
      intro x hx
      have hlt : μ_til (e x) < (k : ℝ) + 1 / 2 := hSub (Set.mem_image_of_mem e hx)
      rcases hμtil_out_two_vals (e x) (hDisj_Omid x hx) with h0 | h1
      · exact h0
      · linarith

    let x_out : R3 := BraidClosure.mkR3 (9 / 8) 0 0
    have hxout_sup : supNorm3 x_out = 9 / 8 := by
      dsimp [supNorm3, x_out, BraidClosure.mkR3]; norm_num
    have hxout_mid : x_out ∈ C_mid := by
      rw [hDiff_cc_oc, hxout_sup]; exact ⟨by norm_num, le_rfl⟩
    have hxout_ehi : x_out ∈ C_hi := by
      rw [hDiff_cc_oc, hxout_sup]; exact ⟨le_rfl, by norm_num⟩
    have hμtil_xout : μ_til (e x_out) = (k : ℝ) + 1 := by
      rw [hμtil_Cmid x_out hxout_mid, hxout_sup]; ring

    have hμtil_Chi : ∀ x ∈ C_hi, μ_til (e x) = (k : ℝ) + 1 := by
      have hPre_img : IsPreconnected (e '' C_hi) :=
        hPre_Chi.image e (he_cont'.mono hChi_sub_Cbic)
      have hDisj_Omid : ∀ x ∈ C_hi, e x ∉ e '' O_mid := by
        intro x hx ⟨x', hx', hEq⟩
        have hx_eq := he_inj' (hObic_sub_Cbic (hOmid_sub_Obic hx')) (hChi_sub_Cbic hx) hEq
        have h1 := ((hDiff_oc_cc _ _ x').mp hx').2
        have h2 := ((hDiff_cc_oc _ _ x).mp hx).1
        rw [hx_eq] at h1
        linarith
      let V_lo : Set R3 := {y : R3 | μ_til y < (k : ℝ) + 1 / 2}
      let V_hi : Set R3 := {y : R3 | (k : ℝ) + 1 / 2 < μ_til y}
      have hSub : e '' C_hi ⊆ V_hi := by
        refine hPre_img.subset_left_of_subset_union
          (isOpen_lt continuous_const hCont_μtil)
          (isOpen_lt hCont_μtil continuous_const)
          (Set.disjoint_left.mpr fun y (h1 : (k : ℝ) + 1 / 2 < μ_til y)
            (h2 : μ_til y < (k : ℝ) + 1 / 2) => by linarith)
          ?_
          ⟨e x_out, Set.mem_image_of_mem e hxout_ehi,
            show (k : ℝ) + 1 / 2 < μ_til (e x_out) by linarith [hμtil_xout]⟩
        rintro _ ⟨x, hx, rfl⟩
        rcases hμtil_out_two_vals (e x) (hDisj_Omid x hx) with h0 | h1
        · exact Or.inr (show μ_til (e x) < (k : ℝ) + 1 / 2 by linarith)
        · exact Or.inl (show (k : ℝ) + 1 / 2 < μ_til (e x) by linarith)
      intro x hx
      have hgt : (k : ℝ) + 1 / 2 < μ_til (e x) := hSub (Set.mem_image_of_mem e hx)
      rcases hμtil_out_two_vals (e x) (hDisj_Omid x hx) with h0 | h1
      · linarith
      · exact h1

    have hμtil_lt_inner : ∀ x ∈ openCube3 1 \ openCube3 (3 / 4), μ_til (e x) < (k : ℝ) + 1 / 2 := by
      intro x hx
      rw [Set.mem_diff, hOpenCube_sup, hOpenCube_sup, not_lt] at hx
      rcases hx with ⟨hhi, hlo⟩
      by_cases hm : supNorm3 x ≤ 7 / 8
      · have hx_lo : x ∈ C_lo := (hDiff_cc_oc _ _ x).mpr ⟨hlo, hm⟩
        rw [hμtil_Clo x hx_lo]; linarith
      · have hx_mid : x ∈ C_mid := (hDiff_cc_oc _ _ x).mpr ⟨by linarith, by linarith⟩
        rw [hμtil_Cmid x hx_mid]; linarith
    have hμtil_gt_outer : ∀ x ∈ closedCube3 (5 / 4) \ closedCube3 1, (k : ℝ) + 1 / 2 < μ_til (e x) := by
      intro x hx
      rw [Set.mem_diff, hClosedCube_sup, hClosedCube_sup, not_le] at hx
      rcases hx with ⟨hhi, hlo⟩
      by_cases hm : 9 / 8 ≤ supNorm3 x
      · have hx_hi : x ∈ C_hi := (hDiff_cc_oc _ _ x).mpr ⟨hm, hhi⟩
        rw [hμtil_Chi x hx_hi]; linarith
      · have hx_mid : x ∈ C_mid := (hDiff_cc_oc _ _ x).mpr ⟨by linarith, by linarith⟩
        rw [hμtil_Cmid x hx_mid]; linarith

    let e_norm : R3 → R3 := fun x => if k = -1 then e (τ_pos x) else e (τ_neg x)
    let μ_hat : R3 → ℝ := fun y => if k = -1 then -μ_til y else μ_til y

    have hEnorm_cont : ContinuousOn e_norm C_bic := by
      by_cases hk1 : k = -1
      · have hEq : e_norm = fun x => e (τ_pos x) := funext fun x => if_pos hk1
        rw [hEq]
        exact (he_cont'.mono hCmid_sub_Cbic).comp hCont_τpos hMaps_τpos
      · have hEq : e_norm = fun x => e (τ_neg x) := funext fun x => if_neg hk1
        rw [hEq]
        exact (he_cont'.mono hCmid_sub_Cbic).comp hCont_τneg hMaps_τneg
    have hEnorm_inj : Set.InjOn e_norm C_bic := by
      by_cases hk1 : k = -1
      · have hEq : e_norm = fun x => e (τ_pos x) := funext fun x => if_pos hk1
        rw [hEq]
        exact (he_inj'.mono hCmid_sub_Cbic).comp hInj_τpos hMaps_τpos
      · have hEq : e_norm = fun x => e (τ_neg x) := funext fun x => if_neg hk1
        rw [hEq]
        exact (he_inj'.mono hCmid_sub_Cbic).comp hInj_τneg hMaps_τneg
    have hEnorm_img : e_norm '' C_bic = e '' C_mid := by
      by_cases hk1 : k = -1
      · have hEq : e_norm = e ∘ τ_pos := funext fun x => if_pos hk1
        rw [hEq, Set.image_comp, hImg_τpos]
      · have hEq : e_norm = e ∘ τ_neg := funext fun x => if_neg hk1
        rw [hEq, Set.image_comp, hImg_τneg]
    have hEnorm_S1 : ∀ x ∈ S_1, e_norm x = e x := by
      intro x hx
      dsimp [e_norm]
      split_ifs
      · rw [hτpos_S1 x hx]
      · rw [hτneg_S1 x hx]
    have hCont_μhat : Continuous μ_hat := by
      by_cases hk1 : k = -1
      · have hEq : μ_hat = fun y => -μ_til y := funext fun y => if_pos hk1
        rw [hEq]; exact hCont_μtil.neg
      · have hEq : μ_hat = μ_til := funext fun y => if_neg hk1
        rw [hEq]; exact hCont_μtil
    have hμhat_val : ∀ x ∈ C_bic, μ_hat (e_norm x) = 5 / 2 - 2 * supNorm3 x := by
      intro x hx
      rcases hk_cases with hkm1 | hk0
      · dsimp [e_norm, μ_hat]
        rw [if_pos hkm1, if_pos hkm1, hμtil_Cmid (τ_pos x) (hMaps_τpos hx), hSup_τpos x hx, hkm1]
        push_cast; ring
      · have hne : k ≠ -1 := by omega
        dsimp [e_norm, μ_hat]
        rw [if_neg hne, if_neg hne, hμtil_Cmid (τ_neg x) (hMaps_τneg hx), hSup_τneg x hx, hk0]
        push_cast; ring
    have hμhat_compl : ∀ y ∉ e_norm '' C_bic, μ_hat y = 0 ∨ μ_hat y = 1 := by
      intro y hy
      rw [hEnorm_img] at hy
      have hy_nout : y ∉ e '' O_mid := fun hO => hy (Set.image_mono hOmid_sub_Cmid hO)
      rcases hk_cases with hkm1 | hk0
      · dsimp [μ_hat]; rw [if_pos hkm1]
        rcases hμtil_out_two_vals y hy_nout with h1 | h2
        · right; rw [h1, hkm1]; norm_num
        · left; rw [h2, hkm1]; norm_num
      · have hne : k ≠ -1 := by omega
        dsimp [μ_hat]; rw [if_neg hne]
        rcases hμtil_out_two_vals y hy_nout with h1 | h2
        · left; rw [h1, hk0]; norm_num
        · right; rw [h2, hk0]; norm_num
    have hμhat_ext : ∀ y ∈ (openCube3 R₀)ᶜ, μ_hat y = 0 := by
      intro y hy
      dsimp [μ_hat]
      split_ifs <;> simp [hμtil_ext y hy]
    have hWitness_in : ∃ y_in ∉ e_norm '' C_bic, μ_hat y_in = 1 := by
      rw [hEnorm_img]
      rcases hk_cases with hkm1 | hk0
      · let w_lo : R3 := BraidClosure.mkR3 (13 / 16) 0 0
        have hw_sup : supNorm3 w_lo = 13 / 16 := by
          dsimp [supNorm3, w_lo, BraidClosure.mkR3]; norm_num
        have hw_clo : w_lo ∈ C_lo := by rw [hDiff_cc_oc, hw_sup]; norm_num
        have hw_nmid : e w_lo ∉ e '' C_mid := by
          rintro ⟨x', hx', hEq⟩
          have heq := he_inj' (hCmid_sub_Cbic hx') (hClo_sub_Cbic hw_clo) hEq
          have hb := ((hDiff_cc_oc _ _ x').mp hx').1
          rw [heq, hw_sup] at hb; linarith
        refine ⟨e w_lo, hw_nmid, ?_⟩
        dsimp [μ_hat]; rw [if_pos hkm1, hμtil_Clo w_lo hw_clo, hkm1]; norm_num
      · have hne : k ≠ -1 := by omega
        let w_hi : R3 := BraidClosure.mkR3 (19 / 16) 0 0
        have hw_sup : supNorm3 w_hi = 19 / 16 := by
          dsimp [supNorm3, w_hi, BraidClosure.mkR3]; norm_num
        have hw_chi : w_hi ∈ C_hi := by rw [hDiff_cc_oc, hw_sup]; norm_num
        have hw_nmid : e w_hi ∉ e '' C_mid := by
          rintro ⟨x', hx', hEq⟩
          have heq := he_inj' (hCmid_sub_Cbic hx') (hChi_sub_Cbic hw_chi) hEq
          have hb := ((hDiff_cc_oc _ _ x').mp hx').2
          rw [heq, hw_sup] at hb; linarith
        refine ⟨e w_hi, hw_nmid, ?_⟩
        dsimp [μ_hat]; rw [if_neg hne, hμtil_Chi w_hi hw_chi, hk0]; norm_num

    let U_in : Set R3 := (e_norm '' C_bic)ᶜ ∩ {y : R3 | 1 / 2 < μ_hat y}
    let U_out : Set R3 := (e_norm '' C_bic)ᶜ ∩ {y : R3 | μ_hat y < 1 / 2}
    have hClosed_enorm : IsClosed (e_norm '' C_bic) := by
      rw [hEnorm_img]; exact hClosed_eCmid
    have hOpen_Uin : IsOpen U_in :=
      hClosed_enorm.isOpen_compl.inter (isOpen_lt continuous_const hCont_μhat)
    have hOpen_Uout : IsOpen U_out :=
      hClosed_enorm.isOpen_compl.inter (isOpen_lt hCont_μhat continuous_const)
    obtain ⟨y_in, hy_in_nmem, hy_in_val⟩ := hWitness_in
    have hNe_Uin : U_in.Nonempty := ⟨y_in, hy_in_nmem, by change _ < μ_hat y_in; linarith⟩
    have hNe_Uout : U_out.Nonempty := by
      have hy_nmem : y_inf ∉ e_norm '' C_bic := by
        rw [hEnorm_img]
        exact fun hm => hy_inf_ext (he_sub' (Set.image_mono hCmid_sub_Cbic hm))
      exact ⟨y_inf, hy_nmem, by change μ_hat y_inf < _; rw [hμhat_ext y_inf hy_inf_ext]; norm_num⟩
    have hBdd_Uin : Bornology.IsBounded U_in := by
      refine (hCompactCube R₀).isBounded.subset ?_
      intro y hy
      have hgt : 1 / 2 < μ_hat y := hy.2
      have hy_in_open : y ∈ openCube3 R₀ := by
        by_contra hnot
        have h0 := hμhat_ext y hnot
        linarith
      exact fun i => le_of_lt (hy_in_open i)
    have hDisj_U : Disjoint U_in U_out :=
      Set.disjoint_left.mpr fun y h1 h2 => by
        have h1' : 1 / 2 < μ_hat y := h1.2
        have h2' : μ_hat y < 1 / 2 := h2.2
        linarith
    have hCompl_enorm : (e_norm '' C_bic)ᶜ = U_in ∪ U_out := by
      ext y
      constructor
      · intro hy
        rcases hμhat_compl y hy with h0 | h1
        · exact Or.inr ⟨hy, by change μ_hat y < _; linarith⟩
        · exact Or.inl ⟨hy, by change _ < μ_hat y; linarith⟩
      · rintro (h | h) <;> exact h.1
    have hFront_Uin : closure U_in \ U_in ⊆ e_norm '' (closedCube3 (3 / 4) \ openCube3 (3 / 4)) := by
      intro y ⟨hy_cl, hy_nin⟩
      have hSub1 : U_in ⊆ {z : R3 | μ_hat z = 1} := by
        intro z hz
        rcases hμhat_compl z hz.1 with h0 | h1
        · have hgt : 1 / 2 < μ_hat z := hz.2; linarith
        · exact h1
      have hy_eq1 : μ_hat y = 1 :=
        closure_minimal hSub1 (isClosed_eq hCont_μhat continuous_const) hy_cl
      have hy_mem : y ∈ e_norm '' C_bic := by
        by_contra hnot
        exact hy_nin ⟨hnot, by change _ < μ_hat y; linarith⟩
      rcases hy_mem with ⟨x, hx, rfl⟩
      have hval := hμhat_val x hx
      have hr : supNorm3 x = 3 / 4 := by linarith
      refine Set.mem_image_of_mem e_norm ?_
      rw [hDiff_cc_oc, hr]
      exact ⟨le_rfl, le_rfl⟩
    have hFront_Uout : closure U_out \ U_out ⊆ e_norm '' (closedCube3 (5 / 4) \ openCube3 (5 / 4)) := by
      intro y ⟨hy_cl, hy_nout⟩
      have hSub0 : U_out ⊆ {z : R3 | μ_hat z = 0} := by
        intro z hz
        rcases hμhat_compl z hz.1 with h0 | h1
        · exact h0
        · have hlt : μ_hat z < 1 / 2 := hz.2; linarith
      have hy_eq0 : μ_hat y = 0 :=
        closure_minimal hSub0 (isClosed_eq hCont_μhat continuous_const) hy_cl
      have hy_mem : y ∈ e_norm '' C_bic := by
        by_contra hnot
        exact hy_nout ⟨hnot, by change μ_hat y < _; linarith⟩
      rcases hy_mem with ⟨x, hx, rfl⟩
      have hval := hμhat_val x hx
      have hr : supNorm3 x = 5 / 4 := by linarith
      refine Set.mem_image_of_mem e_norm ?_
      rw [hDiff_cc_oc, hr]
      exact ⟨le_rfl, le_rfl⟩

    obtain ⟨B_homeo, B_homeo_inv, hCont_B, hCont_Binv, hMaps_B, hMaps_Binv,
      hLeft_B, hRight_B, hB_S1_norm⟩ :=
      hBS e_norm U_in U_out hEnorm_cont hEnorm_inj hOpen_Uin hOpen_Uout hNe_Uin hNe_Uout
        hBdd_Uin hDisj_U hCompl_enorm hFront_Uin hFront_Uout

    let E_in : Set R3 := U_in ∪ e_norm '' (closedCube3 1 \ openCube3 (3 / 4))
    have hEin_char : E_in = {y : R3 | 1 / 2 ≤ μ_hat y} := by
      ext y
      constructor
      · rintro (hyU | ⟨x, hx, rfl⟩)
        · have hgt : 1 / 2 < μ_hat y := hyU.2
          exact show 1 / 2 ≤ μ_hat y from le_of_lt hgt
        · rcases (hDiff_cc_oc _ _ x).mp hx with ⟨hlo, hhi⟩
          have hx_bic : x ∈ C_bic := (hDiff_cc_oc _ _ x).mpr ⟨hlo, by linarith⟩
          change 1 / 2 ≤ μ_hat (e_norm x)
          rw [hμhat_val x hx_bic]
          linarith
      · intro hy_ge
        change 1 / 2 ≤ μ_hat y at hy_ge
        by_cases hy_mem : y ∈ e_norm '' C_bic
        · right
          rcases hy_mem with ⟨x, hx, rfl⟩
          have hval := hμhat_val x hx
          rcases (hDiff_cc_oc _ _ x).mp hx with ⟨hlo, _⟩
          refine Set.mem_image_of_mem e_norm ?_
          rw [hDiff_cc_oc]
          exact ⟨hlo, by linarith⟩
        · left
          rcases hμhat_compl y hy_mem with h0 | h1
          · linarith
          · exact ⟨hy_mem, by change _ < μ_hat y; linarith⟩

    have hInt_Ein_char : interior E_in = {y : R3 | 1 / 2 < μ_hat y} := by
      ext y
      constructor
      · intro hy_int
        have hy_ge : 1 / 2 ≤ μ_hat y := by
          have hmem : y ∈ E_in := interior_subset hy_int
          rwa [hEin_char] at hmem
        rcases lt_or_eq_of_le hy_ge with hlt | heq
        · exact hlt
        · exfalso
          have hy_mem : y ∈ e_norm '' C_bic := by
            by_contra hnot
            rcases hμhat_compl y hnot with h0 | h1 <;> linarith
          rcases hy_mem with ⟨x₀, hx₀, rfl⟩
          have hval₀ := hμhat_val x₀ hx₀
          have hr₀ : supNorm3 x₀ = 1 := by linarith
          let γ : ℝ → R3 := fun t => e_norm (t • x₀)
          have hMaps_γ : Set.MapsTo (fun t : ℝ => t • x₀) (Set.Icc (1 : ℝ) (5 / 4)) C_bic := by
            intro t ht
            rw [hDiff_cc_oc, hSup_smul t x₀ (by linarith [ht.1]), hr₀, mul_one]
            exact ⟨by linarith [ht.1], ht.2⟩
          have hCont_γ : ContinuousOn γ (Set.Icc (1 : ℝ) (5 / 4)) :=
            hEnorm_cont.comp (continuous_id.smul continuous_const).continuousOn hMaps_γ
          have hγ1 : γ 1 ∈ interior E_in := by
            dsimp [γ]; rw [one_smul]; exact hy_int
          have hNhds : γ ⁻¹' interior E_in ∈ nhdsWithin (1 : ℝ) (Set.Icc (1 : ℝ) (5 / 4)) :=
            (hCont_γ 1 ⟨le_rfl, by norm_num⟩) (isOpen_interior.mem_nhds hγ1)
          rcases Metric.mem_nhdsWithin_iff.mp hNhds with ⟨δ, hδ_pos, hδ_ball⟩
          let t₁ : ℝ := 1 + min (δ / 2) (1 / 8)
          have ht₁_gt : 1 < t₁ := by
            dsimp [t₁]
            have hmin : 0 < min (δ / 2) (1 / 8) := lt_min (by linarith) (by norm_num)
            linarith
          have ht₁_le : t₁ ≤ 5 / 4 := by
            dsimp [t₁]
            have hmin : min (δ / 2) (1 / 8) ≤ 1 / 8 := min_le_right _ _
            linarith
          have ht₁_dist : dist t₁ 1 < δ := by
            rw [Real.dist_eq]
            dsimp [t₁]
            have hsub : 1 + min (δ / 2) (1 / 8) - 1 = min (δ / 2) (1 / 8) := by ring
            rw [hsub, abs_of_pos (lt_min (by linarith) (by norm_num))]
            exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
          have hγt₁_int : γ t₁ ∈ interior E_in :=
            hδ_ball ⟨ht₁_dist, ⟨le_of_lt ht₁_gt, ht₁_le⟩⟩
          have hγt₁_Ein : γ t₁ ∈ E_in := interior_subset hγt₁_int
          rw [hEin_char] at hγt₁_Ein
          change 1 / 2 ≤ μ_hat (e_norm (t₁ • x₀)) at hγt₁_Ein
          have ht₁_bic : t₁ • x₀ ∈ C_bic := hMaps_γ ⟨le_of_lt ht₁_gt, ht₁_le⟩
          rw [hμhat_val (t₁ • x₀) ht₁_bic, hSup_smul t₁ x₀ (by linarith), hr₀, mul_one] at hγt₁_Ein
          linarith
      · intro hgt
        refine interior_maximal ?_ (isOpen_lt continuous_const hCont_μhat) hgt
        rw [hEin_char]
        intro z hz
        have hz' : 1 / 2 < μ_hat z := hz
        exact show 1 / 2 ≤ μ_hat z from le_of_lt hz'

    have hCompact_Ein : IsCompact E_in := by
      have hEq : E_in = B_homeo '' closedCube3 1 := by
        ext y
        constructor
        · intro hy
          exact ⟨B_homeo_inv y, hMaps_Binv hy, hRight_B y hy⟩
        · rintro ⟨x, hx, rfl⟩
          exact hMaps_B hx
      rw [hEq]
      exact (hCompactCube 1).image_of_continuousOn hCont_B

    have hSub_Ein_R0 : E_in ⊆ openCube3 R₀ := by
      intro y hy
      rw [hEin_char] at hy
      change 1 / 2 ≤ μ_hat y at hy
      by_contra hnot
      have h0 := hμhat_ext y hnot
      linarith

    have hBdry_Ein : E_in \ interior E_in = e '' S_1 := by
      rw [hInt_Ein_char, hEin_char]
      ext y
      simp only [Set.mem_diff, Set.mem_setOf_eq, not_lt]
      constructor
      · rintro ⟨h1, h2⟩
        have heq : μ_hat y = 1 / 2 := le_antisymm h2 h1
        have hy_mem : y ∈ e_norm '' C_bic := by
          by_contra hnot
          rcases hμhat_compl y hnot with h0 | h1' <;> linarith
        rcases hy_mem with ⟨x, hx, rfl⟩
        have hval := hμhat_val x hx
        have hr1 : supNorm3 x = 1 := by linarith
        have hx_S1 : x ∈ S_1 := (hS1_sup x).mpr hr1
        rw [hEnorm_S1 x hx_S1]
        exact Set.mem_image_of_mem e hx_S1
      · rintro ⟨x, hx, rfl⟩
        have hr1 : supNorm3 x = 1 := (hS1_sup x).mp hx
        have hx_bic : x ∈ C_bic := by rw [hDiff_cc_oc, hr1]; norm_num
        rw [← hEnorm_S1 x hx, hμhat_val x hx_bic, hr1]
        norm_num

    have hSides :
        ((∀ x ∈ openCube3 1 \ openCube3 (3 / 4), e x ∈ interior E_in) ∧
          (∀ x ∈ closedCube3 (5 / 4) \ closedCube3 1, e x ∉ E_in)) ∨
        ((∀ x ∈ closedCube3 (5 / 4) \ closedCube3 1, e x ∈ interior E_in) ∧
          (∀ x ∈ openCube3 1 \ openCube3 (3 / 4), e x ∉ E_in)) := by
      rcases hk_cases with hkm1 | hk0
      · left
        refine ⟨?_, ?_⟩
        · intro x hx
          rw [hInt_Ein_char]
          change 1 / 2 < μ_hat (e x)
          dsimp [μ_hat]; rw [if_pos hkm1]
          have hlt := hμtil_lt_inner x hx
          rw [hkm1] at hlt; push_cast at hlt; linarith
        · intro x hx hmem
          rw [hEin_char] at hmem
          change 1 / 2 ≤ μ_hat (e x) at hmem
          dsimp [μ_hat] at hmem; rw [if_pos hkm1] at hmem
          have hgt := hμtil_gt_outer x hx
          rw [hkm1] at hgt; push_cast at hgt; linarith
      · right
        have hne : k ≠ -1 := by omega
        refine ⟨?_, ?_⟩
        · intro x hx
          rw [hInt_Ein_char]
          change 1 / 2 < μ_hat (e x)
          dsimp [μ_hat]; rw [if_neg hne]
          have hgt := hμtil_gt_outer x hx
          rw [hk0] at hgt; push_cast at hgt; linarith
        · intro x hx hmem
          rw [hEin_char] at hmem
          change 1 / 2 ≤ μ_hat (e x) at hmem
          dsimp [μ_hat] at hmem; rw [if_neg hne] at hmem
          have hlt := hμtil_lt_inner x hx
          rw [hk0] at hlt; push_cast at hlt; linarith

    exact ⟨E_in, B_homeo, B_homeo_inv, hCompact_Ein, hSub_Ein_R0, hBdry_Ein, hSides,
      hCont_B, hCont_Binv, hMaps_B, hMaps_Binv, hLeft_B, hRight_B,
      fun x hx => (hB_S1_norm x hx).trans (hEnorm_S1 x hx)⟩

  
  obtain ⟨Υ, Υ_inv, hCont_Υ, hCont_Υinv, hMaps_Υ, hLeft_Υ, hRight_Υ,
    hOpen_Υ, hImg_13, hImg_box⟩ := hChart
  have hInj_Υ : Function.Injective Υ := Function.LeftInverse.injective hLeft_Υ
  have hPunc_sub : pbtcOpenPuncture3 (13 / 64) ⊆ pbtcOpenPuncture3 (1 / 4) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, fun i => lt_trans (hz i) (by norm_num), rfl⟩

  let e_til : Fin m → R3 → R3 := fun j x => Υ_inv (e_fam j x)
  let χ_til : R3 → Bool := fun y => χ_in (Υ y)

  have he_in_14 : ∀ (j : Fin m) (x : R3), x ∈ C_bic → e_fam j x ∈ pbtcOpenPuncture3 (1 / 4) :=
    fun j x hx => hPunc_sub (he_punc j (Set.mem_image_of_mem _ hx)).1
  have hΥ_etil : ∀ (j : Fin m) (x : R3), x ∈ C_bic → Υ (e_til j x) = e_fam j x :=
    fun j x hx => hRight_Υ _ (he_in_14 j x hx)

  have he_til_cont : ∀ j : Fin m, ContinuousOn (e_til j) C_bic :=
    fun j => hCont_Υinv.comp (he_cont j) (he_in_14 j)
  have he_til_inj : ∀ j : Fin m, Set.InjOn (e_til j) C_bic := by
    intro j x₁ hx₁ x₂ hx₂ hEq
    apply he_inj j hx₁ hx₂
    rw [← hΥ_etil j x₁ hx₁, ← hΥ_etil j x₂ hx₂, hEq]
  have he_til_box : ∀ j : Fin m, e_til j '' C_bic ⊆ openCube3 (13 / 3) \ closedCube3 (1 / 3) := by
    rintro j _ ⟨x, hx, rfl⟩
    have hp := he_punc j (Set.mem_image_of_mem _ hx)
    refine ⟨?_, ?_⟩
    · have hp1 : e_fam j x ∈ Υ '' openCube3 (13 / 3) := by rw [hImg_13]; exact hp.1
      rcases hp1 with ⟨y, hy, hyEq⟩
      rw [← hΥ_etil j x hx] at hyEq
      exact hInj_Υ hyEq ▸ hy
    · intro h_in_box
      have hp2 : Υ (e_til j x) ∈ punctureBox3 (1 / 16) := by
        rw [← hImg_box]; exact Set.mem_image_of_mem Υ h_in_box
      rw [hΥ_etil j x hx] at hp2
      exact hp.2 hp2
  have he_til_open : ∀ j : Fin m, IsOpen (e_til j '' O_bic) := by
    intro j
    have hEq : e_til j '' O_bic = Υ ⁻¹' (e_fam j '' O_bic) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [Set.mem_preimage, hΥ_etil j x (hObic_sub_Cbic hx)]
        exact Set.mem_image_of_mem _ hx
      · rintro ⟨x, hx, hyEq⟩
        refine ⟨x, hx, ?_⟩
        dsimp [e_til]
        rw [hyEq, hLeft_Υ]
    rw [hEq]
    exact (he_open j).preimage hCont_Υ
  have he_til_disj : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
      Disjoint (e_til j₁ '' C_bic) (e_til j₂ '' C_bic) := by
    intro j₁ j₂ hne
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
    have hp₁ : Υ (e_til j₁ x₁) ∈ e_fam j₁ '' C_bic := by
      rw [hΥ_etil j₁ x₁ hx₁]; exact Set.mem_image_of_mem _ hx₁
    have hp₂ : Υ (e_til j₁ x₁) ∈ e_fam j₂ '' C_bic := by
      rw [← hEq, hΥ_etil j₂ x₂ hx₂]; exact Set.mem_image_of_mem _ hx₂
    exact Set.disjoint_left.mp (he_disj j₁ j₂ hne) hp₁ hp₂

  have hSphere_ex : ∀ j : Fin m,
      ∃ (E_in : Set R3) (B_homeo B_homeo_inv : R3 → R3),
        IsCompact E_in ∧
        E_in ⊆ openCube3 (13 / 3) ∧
        E_in \ interior E_in = e_til j '' S_1 ∧
        (((∀ x ∈ openCube3 1 \ openCube3 (3 / 4), e_til j x ∈ interior E_in) ∧
          (∀ x ∈ closedCube3 (5 / 4) \ closedCube3 1, e_til j x ∉ E_in)) ∨
         ((∀ x ∈ closedCube3 (5 / 4) \ closedCube3 1, e_til j x ∈ interior E_in) ∧
          (∀ x ∈ openCube3 1 \ openCube3 (3 / 4), e_til j x ∉ E_in))) ∧
        ContinuousOn B_homeo (closedCube3 1) ∧
        ContinuousOn B_homeo_inv E_in ∧
        Set.MapsTo B_homeo (closedCube3 1) E_in ∧
        Set.MapsTo B_homeo_inv E_in (closedCube3 1) ∧
        (∀ x ∈ closedCube3 1, B_homeo_inv (B_homeo x) = x) ∧
        (∀ y ∈ E_in, B_homeo (B_homeo_inv y) = y) ∧
        (∀ x ∈ S_1, B_homeo x = e_til j x) :=
    fun j => hSingleSphere (13 / 3) (e_til j) (by norm_num)
      (he_til_cont j) (he_til_inj j) ((he_til_box j).trans Set.diff_subset) (he_til_open j)

  let E_til : Fin m → Set R3 := fun j => Classical.choose (hSphere_ex j)
  let B_til : Fin m → R3 → R3 :=
    fun j => Classical.choose (Classical.choose_spec (hSphere_ex j))
  let B_til_inv : Fin m → R3 → R3 :=
    fun j => Classical.choose (Classical.choose_spec (Classical.choose_spec (hSphere_ex j)))
  have hEtil_spec : ∀ j : Fin m,
      IsCompact (E_til j) ∧
      E_til j ⊆ openCube3 (13 / 3) ∧
      E_til j \ interior (E_til j) = e_til j '' S_1 ∧
      (((∀ x ∈ openCube3 1 \ openCube3 (3 / 4), e_til j x ∈ interior (E_til j)) ∧
        (∀ x ∈ closedCube3 (5 / 4) \ closedCube3 1, e_til j x ∉ E_til j)) ∨
       ((∀ x ∈ closedCube3 (5 / 4) \ closedCube3 1, e_til j x ∈ interior (E_til j)) ∧
        (∀ x ∈ openCube3 1 \ openCube3 (3 / 4), e_til j x ∉ E_til j))) ∧
      ContinuousOn (B_til j) (closedCube3 1) ∧
      ContinuousOn (B_til_inv j) (E_til j) ∧
      Set.MapsTo (B_til j) (closedCube3 1) (E_til j) ∧
      Set.MapsTo (B_til_inv j) (E_til j) (closedCube3 1) ∧
      (∀ x ∈ closedCube3 1, B_til_inv j (B_til j x) = x) ∧
      (∀ y ∈ E_til j, B_til j (B_til_inv j y) = y) ∧
      (∀ x ∈ S_1, B_til j x = e_til j x) :=
    fun j => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hSphere_ex j)))

  
  let σ_χ : R3 → ℤ := fun y => if χ_til y = true then -1 else 1
  let σ_E : Fin m → R3 → ℤ := fun j y => if y ∈ E_til j then -1 else 1
  let P_raw : R3 → ℤ := fun y => σ_χ y * ∏ j : Fin m, σ_E j y
  let Sig_til : Fin m → Set R3 := fun j => e_til j '' S_1
  let Ω : Set R3 := (⋃ j : Fin m, Sig_til j)ᶜ

  have hCompact_S1 : IsCompact S_1 := (hCompactCube 1).diff (hOpenCube 1)
  have hClosed_Sig : ∀ j : Fin m, IsClosed (Sig_til j) :=
    fun j => (hCompact_S1.image_of_continuousOn ((he_til_cont j).mono hS1_sub_Cbic)).isClosed
  have hOpen_Ω : IsOpen Ω := (isClosed_iUnion_of_finite hClosed_Sig).isOpen_compl

  have hContAt_σE : ∀ (j : Fin m) (y : R3), y ∈ (Sig_til j)ᶜ → ContinuousAt (σ_E j) y := by
    intro j y hy
    change y ∉ e_til j '' S_1 at hy
    rw [← (hEtil_spec j).2.2.1] at hy
    by_cases hyE : y ∈ E_til j
    · have hy_int : y ∈ interior (E_til j) := by
        by_contra hni; exact hy ⟨hyE, hni⟩
      refine (continuousAt_const : ContinuousAt (fun _ : R3 => (-1 : ℤ)) y).congr ?_
      filter_upwards [isOpen_interior.mem_nhds hy_int] with z hz
      exact (if_pos (interior_subset hz)).symm
    · refine (continuousAt_const : ContinuousAt (fun _ : R3 => (1 : ℤ)) y).congr ?_
      filter_upwards [(hEtil_spec j).1.isClosed.isOpen_compl.mem_nhds hyE] with z hz
      exact (if_neg hz).symm
  have hContOn_σE : ∀ j : Fin m, ContinuousOn (σ_E j) (Sig_til j)ᶜ :=
    fun j y hy => (hContAt_σE j y hy).continuousWithinAt

  have hContOn_χtil : ContinuousOn χ_til Ω := by
    refine hCont_χ.comp hCont_Υ.continuousOn ?_
    intro y hy
    refine ⟨hMaps_Υ trivial, ?_⟩
    rw [Set.mem_iUnion]
    rintro ⟨j, x, hx, hyEq⟩
    rw [← hΥ_etil j x (hS1_sub_Cbic hx)] at hyEq
    have hy_eq : y = e_til j x := (hInj_Υ hyEq).symm
    exact hy (Set.mem_iUnion.mpr ⟨j, hy_eq ▸ Set.mem_image_of_mem _ hx⟩)
  have hContOn_σχ : ContinuousOn σ_χ Ω :=
    (continuous_of_discreteTopology : Continuous (fun b : Bool => if b = true then (-1 : ℤ) else 1)).comp_continuousOn
      hContOn_χtil
  have hContOn_Praw : ContinuousOn P_raw Ω :=
    hContOn_σχ.mul (continuousOn_finset_prod Finset.univ fun j _ =>
      (hContOn_σE j).mono (Set.compl_subset_compl.mpr fun z hz => Set.mem_iUnion.mpr ⟨j, hz⟩))

  have hConst_Z : ∀ {S : Set R3} {f : R3 → ℤ},
      IsPreconnected S → ContinuousOn f S → ∀ a ∈ S, ∀ b ∈ S, f a = f b := by
    intro S f hPre hf a ha b hb
    exact (hPre.image f hf).subsingleton (Set.mem_image_of_mem f ha) (Set.mem_image_of_mem f hb)

  let H_lo : Set R3 := openCube3 1 \ openCube3 (3 / 4)
  let H_hi : Set R3 := closedCube3 (5 / 4) \ closedCube3 1
  have hPre_Hlo : IsPreconnected H_lo := by
    have hEq : H_lo = {x : R3 | supNorm3 x ∈ Set.Ico (3 / 4 : ℝ) 1} := by
      ext x
      rw [Set.mem_diff, hOpenCube_sup, hOpenCube_sup, not_lt]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
    rw [hEq]
    exact hPre_shell _ (convex_Ico _ _) (fun t ht => by linarith [ht.1])
  have hPre_Hhi : IsPreconnected H_hi := by
    have hEq : H_hi = {x : R3 | supNorm3 x ∈ Set.Ioc (1 : ℝ) (5 / 4)} := by
      ext x
      rw [Set.mem_diff, hClosedCube_sup, hClosedCube_sup, not_le]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
    rw [hEq]
    exact hPre_shell _ (convex_Ioc _ _) (fun t ht => by linarith [ht.1])
  have hHlo_sub_Cbic : H_lo ⊆ C_bic := by
    intro x hx
    rw [Set.mem_diff, hOpenCube_sup, hOpenCube_sup, not_lt] at hx
    rw [hDiff_cc_oc]
    exact ⟨hx.2, by linarith [hx.1]⟩
  have hHhi_sub_Cbic : H_hi ⊆ C_bic := by
    intro x hx
    rw [Set.mem_diff, hClosedCube_sup, hClosedCube_sup, not_le] at hx
    rw [hDiff_cc_oc]
    exact ⟨by linarith [hx.2], hx.1⟩

  let u₀ : R3 := BraidClosure.mkR3 1 0 0
  have hu₀_sup : supNorm3 u₀ = 1 := by dsimp [supNorm3, u₀, BraidClosure.mkR3]; norm_num
  have hu₀_S1 : u₀ ∈ S_1 := (hS1_sup u₀).mpr hu₀_sup
  let x_lo : R3 := (3 / 4 : ℝ) • u₀
  let x_hi : R3 := (5 / 4 : ℝ) • u₀
  have hxlo_sup : supNorm3 x_lo = 3 / 4 := by
    dsimp [x_lo]; rw [hSup_smul (3 / 4) u₀ (by norm_num), hu₀_sup, mul_one]
  have hxhi_sup : supNorm3 x_hi = 5 / 4 := by
    dsimp [x_hi]; rw [hSup_smul (5 / 4) u₀ (by norm_num), hu₀_sup, mul_one]
  have hxlo_mem : x_lo ∈ H_lo := by
    rw [Set.mem_diff, hOpenCube_sup, hOpenCube_sup, not_lt, hxlo_sup]; norm_num
  have hxhi_mem : x_hi ∈ H_hi := by
    rw [Set.mem_diff, hClosedCube_sup, hClosedCube_sup, not_le, hxhi_sup]; norm_num

  let c_col : Fin m → ℤ := fun j => P_raw (e_til j x_lo)
  have hPraw_collar : ∀ (j : Fin m), ∀ x ∈ C_bic \ S_1, P_raw (e_til j x) = c_col j := by
    intro j
    have hPunc_in_Ω : ∀ x ∈ C_bic \ S_1, e_til j x ∈ Ω := by
      intro x ⟨hx_bic, hx_nS1⟩ h_in_U
      rcases Set.mem_iUnion.mp h_in_U with ⟨k, x', hx'_S1, hEq⟩
      by_cases hkj : k = j
      · subst hkj
        have heq := he_til_inj k (hS1_sub_Cbic hx'_S1) hx_bic hEq
        exact hx_nS1 (heq ▸ hx'_S1)
      · exact Set.disjoint_left.mp (he_til_disj k j hkj)
          (Set.mem_image_of_mem _ (hS1_sub_Cbic hx'_S1))
          (hEq ▸ Set.mem_image_of_mem _ hx_bic)
    have hHlo_sub_punc : H_lo ⊆ C_bic \ S_1 := by
      intro x hx
      refine ⟨hHlo_sub_Cbic hx, fun hS => ?_⟩
      have hr1 := (hS1_sup x).mp hS
      have hlt := (hOpenCube_sup 1 x).mp hx.1
      linarith
    have hHhi_sub_punc : H_hi ⊆ C_bic \ S_1 := by
      intro x hx
      refine ⟨hHhi_sub_Cbic hx, fun hS => ?_⟩
      have hr1 := (hS1_sup x).mp hS
      have hle := mt (hClosedCube_sup 1 x).mpr hx.2
      exact hle (le_of_eq hr1)
    have hConst_lo : ∀ x ∈ H_lo, P_raw (e_til j x) = P_raw (e_til j x_lo) := by
      intro x hx
      exact hConst_Z (hPre_Hlo.image _ ((he_til_cont j).mono hHlo_sub_Cbic))
        (hContOn_Praw.mono (by rintro _ ⟨z, hz, rfl⟩; exact hPunc_in_Ω z (hHlo_sub_punc hz)))
        _ (Set.mem_image_of_mem _ hx) _ (Set.mem_image_of_mem _ hxlo_mem)
    have hConst_hi : ∀ x ∈ H_hi, P_raw (e_til j x) = P_raw (e_til j x_hi) := by
      intro x hx
      exact hConst_Z (hPre_Hhi.image _ ((he_til_cont j).mono hHhi_sub_Cbic))
        (hContOn_Praw.mono (by rintro _ ⟨z, hz, rfl⟩; exact hPunc_in_Ω z (hHhi_sub_punc hz)))
        _ (Set.mem_image_of_mem _ hx) _ (Set.mem_image_of_mem _ hxhi_mem)
    have hLo_eq_Hi : P_raw (e_til j x_lo) = P_raw (e_til j x_hi) := by
      have hFlip_χ : σ_χ (e_til j x_lo) = -σ_χ (e_til j x_hi) := by
        have hfl := hχ_flip j u₀ hu₀_S1
        have hlo_eq : χ_til (e_til j x_lo) = χ_in (e_fam j x_lo) := by
          dsimp [χ_til]; rw [hΥ_etil j x_lo (hHlo_sub_Cbic hxlo_mem)]
        have hhi_eq : χ_til (e_til j x_hi) = χ_in (e_fam j x_hi) := by
          dsimp [χ_til]; rw [hΥ_etil j x_hi (hHhi_sub_Cbic hxhi_mem)]
        dsimp [σ_χ]
        rw [hlo_eq, hhi_eq]
        change (if χ_in (e_fam j ((3 / 4 : ℝ) • u₀)) = true then (-1 : ℤ) else 1) =
          -(if χ_in (e_fam j ((5 / 4 : ℝ) • u₀)) = true then (-1 : ℤ) else 1)
        rw [hfl]
        cases χ_in (e_fam j ((5 / 4 : ℝ) • u₀)) <;> simp
      have hFlip_j : σ_E j (e_til j x_lo) = -σ_E j (e_til j x_hi) := by
        rcases (hEtil_spec j).2.2.2.1 with ⟨hIn_lo, hOut_hi⟩ | ⟨hIn_hi, hOut_lo⟩
        · have h1 : e_til j x_lo ∈ E_til j := interior_subset (hIn_lo x_lo hxlo_mem)
          have h2 : e_til j x_hi ∉ E_til j := hOut_hi x_hi hxhi_mem
          simp [σ_E, h1, h2]
        · have h1 : e_til j x_hi ∈ E_til j := interior_subset (hIn_hi x_hi hxhi_mem)
          have h2 : e_til j x_lo ∉ E_til j := hOut_lo x_lo hxlo_mem
          simp [σ_E, h1, h2]
      have hOther_eq : ∀ k ∈ (Finset.univ : Finset (Fin m)).erase j,
          σ_E k (e_til j x_lo) = σ_E k (e_til j x_hi) := by
        intro k hk
        have hkj : k ≠ j := Finset.ne_of_mem_erase hk
        have hSub_k : e_til j '' C_bic ⊆ (Sig_til k)ᶜ := by
          rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', hEq⟩
          exact Set.disjoint_left.mp (he_til_disj k j hkj)
            (Set.mem_image_of_mem _ (hS1_sub_Cbic hx'))
            (hEq ▸ Set.mem_image_of_mem _ hx)
        exact hConst_Z (hPre_Cbic.image _ (he_til_cont j))
          ((hContOn_σE k).mono hSub_k)
          _ (Set.mem_image_of_mem _ (hHlo_sub_Cbic hxlo_mem))
          _ (Set.mem_image_of_mem _ (hHhi_sub_Cbic hxhi_mem))
      dsimp [P_raw]
      rw [← Finset.mul_prod_erase Finset.univ (fun k => σ_E k (e_til j x_lo)) (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ (fun k => σ_E k (e_til j x_hi)) (Finset.mem_univ j),
          Finset.prod_congr rfl hOther_eq, hFlip_χ, hFlip_j]
      ring
    intro x ⟨hx_bic, hx_nS1⟩
    rcases (hDiff_cc_oc _ _ x).mp hx_bic with ⟨hlo, hhi⟩
    have hr_ne1 : supNorm3 x ≠ 1 := fun hr1 => hx_nS1 ((hS1_sup x).mpr hr1)
    rcases lt_or_gt_of_ne hr_ne1 with hlt1 | hgt1
    · have hx_in_lo : x ∈ H_lo := by
        rw [Set.mem_diff, hOpenCube_sup, hOpenCube_sup, not_lt]
        exact ⟨hlt1, hlo⟩
      exact hConst_lo x hx_in_lo
    · have hx_in_hi : x ∈ H_hi := by
        rw [Set.mem_diff, hClosedCube_sup, hClosedCube_sup, not_le]
        exact ⟨hhi, hgt1⟩
      rw [hConst_hi x hx_in_hi, ← hLo_eq_Hi]

  let P : R3 → ℤ := fun y =>
    if h : ∃ j : Fin m, y ∈ e_til j '' C_bic then c_col (Classical.choose h) else P_raw y
  have hP_on_bic : ∀ (j : Fin m) (y : R3), y ∈ e_til j '' C_bic → P y = c_col j := by
    intro j y hy
    have hex : ∃ k : Fin m, y ∈ e_til k '' C_bic := ⟨j, hy⟩
    dsimp [P]
    rw [dif_pos hex]
    have hk_mem := Classical.choose_spec hex
    have hkj : Classical.choose hex = j := by
      by_contra hne
      exact Set.disjoint_left.mp (he_til_disj _ j hne) hk_mem hy
    rw [hkj]
  have hP_on_Ω : Set.EqOn P P_raw Ω := by
    intro y hy
    by_cases hex : ∃ j : Fin m, y ∈ e_til j '' C_bic
    · rcases hex with ⟨j, x, hx_bic, rfl⟩
      rw [hP_on_bic j _ (Set.mem_image_of_mem _ hx_bic)]
      have hx_nS1 : x ∉ S_1 := fun hxS => hy (Set.mem_iUnion.mpr ⟨j, Set.mem_image_of_mem _ hxS⟩)
      exact (hPraw_collar j x ⟨hx_bic, hx_nS1⟩).symm
    · dsimp [P]
      rw [dif_neg hex]
  have hCont_P : Continuous P := by
    rw [continuous_iff_continuousAt]
    intro y₀
    by_cases hy₀ : y₀ ∈ Ω
    · exact (hContOn_Praw.congr hP_on_Ω).continuousAt (hOpen_Ω.mem_nhds hy₀)
    · simp only [Ω, Set.mem_compl_iff, not_not, Set.mem_iUnion] at hy₀
      rcases hy₀ with ⟨j, x₀, hx₀_S1, rfl⟩
      have hy₀_open : e_til j x₀ ∈ e_til j '' O_bic :=
        Set.mem_image_of_mem _ (hS1_sub_Obic hx₀_S1)
      refine (continuousAt_const : ContinuousAt (fun _ : R3 => c_col j) (e_til j x₀)).congr ?_
      filter_upwards [(he_til_open j).mem_nhds hy₀_open] with z hz
      exact (hP_on_bic j z (Set.image_mono hObic_sub_Cbic hz)).symm

  let y_far : R3 := BraidClosure.mkR3 5 0 0
  have hy_far_ext : y_far ∉ openCube3 (13 / 3) := by
    intro h_in
    have h0 : |(5 : ℝ)| < 13 / 3 := h_in 0
    norm_num at h0
  have hP_far : P y_far = 1 := by
    have hnex : ¬ ∃ j : Fin m, y_far ∈ e_til j '' C_bic := by
      rintro ⟨j, hy⟩
      exact hy_far_ext ((he_til_box j hy).1)
    dsimp [P]
    rw [dif_neg hnex]
    have hχ_f : χ_til y_far = false := by
      apply hχ_false (Υ y_far)
      refine ⟨hMaps_Υ trivial, ?_⟩
      rw [← hImg_13]
      rintro ⟨z, hz, hzEq⟩
      exact hy_far_ext (hInj_Υ hzEq ▸ hz)
    have hσE_f : ∀ j : Fin m, σ_E j y_far = 1 := by
      intro j
      have hnE : y_far ∉ E_til j := fun hE => hy_far_ext ((hEtil_spec j).2.1 hE)
      simp [σ_E, hnE]
    dsimp [P_raw, σ_χ]
    rw [hχ_f, Finset.prod_eq_one (fun j _ => hσE_f j)]
    simp

  have h0_in_box : (0 : R3) ∈ closedCube3 (1 / 3) := by
    intro i
    change |(0 : ℝ)| ≤ 1 / 3
    norm_num
  have hP_zero : P 0 = -(∏ j : Fin m, σ_E j 0) := by
    have hnex : ¬ ∃ j : Fin m, (0 : R3) ∈ e_til j '' C_bic := by
      rintro ⟨j, h0m⟩
      exact (he_til_box j h0m).2 h0_in_box
    dsimp [P]
    rw [dif_neg hnex]
    have hχ_0 : χ_til 0 = true := by
      apply hχ_true (Υ 0)
      rw [← hImg_box]
      exact Set.mem_image_of_mem Υ h0_in_box
    dsimp [P_raw, σ_χ]
    rw [hχ_0]
    simp

  have hP_eq : P 0 = P y_far :=
    hConst_Z isPreconnected_univ hCont_P.continuousOn 0 trivial y_far trivial
  have hProd_neg1 : (∏ j : Fin m, σ_E j 0) = -1 := by
    rw [hP_zero, hP_far] at hP_eq
    omega
  have hExists_jstar : ∃ j_star : Fin m, (0 : R3) ∈ E_til j_star := by
    by_contra hAllOut
    push_neg at hAllOut
    have hProd1 : (∏ j : Fin m, σ_E j 0) = 1 := by
      refine Finset.prod_eq_one fun j _ => ?_
      simp [σ_E, hAllOut j]
    omega
  obtain ⟨j_star, h0_in_Ej⟩ := hExists_jstar

  have hBox_sub_int : closedCube3 (1 / 3) ⊆ interior (E_til j_star) := by
    have hPre_box : IsPreconnected (closedCube3 (1 / 3)) := by
      refine Convex.isPreconnected (fun x hx y hy a b ha hb hab i => ?_)
      change |a * x i + b * y i| ≤ 1 / 3
      calc |a * x i + b * y i|
          ≤ |a * x i| + |b * y i| := abs_add_le _ _
        _ = a * |x i| + b * |y i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * (1 / 3) + b * (1 / 3) :=
            add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
              (mul_le_mul_of_nonneg_left (hy i) hb)
        _ = 1 / 3 := by linarith
    have hBox_disj_bdry : ∀ y ∈ closedCube3 (1 / 3), y ∉ E_til j_star \ interior (E_til j_star) := by
      intro y hy hbdry
      rw [(hEtil_spec j_star).2.2.1] at hbdry
      exact (he_til_box j_star (Set.image_mono hS1_sub_Cbic hbdry)).2 hy
    have h0_int : (0 : R3) ∈ interior (E_til j_star) := by
      by_contra hni
      exact hBox_disj_bdry 0 h0_in_box ⟨h0_in_Ej, hni⟩
    refine hPre_box.subset_left_of_subset_union
      isOpen_interior
      (hEtil_spec j_star).1.isClosed.isOpen_compl
      (Set.disjoint_left.mpr fun z hz_in hz_out => hz_out (interior_subset hz_in))
      (fun y hy => by
        by_cases hyE : y ∈ E_til j_star
        · left
          by_contra hni
          exact hBox_disj_bdry y hy ⟨hyE, hni⟩
        · exact Or.inr hyE)
      ⟨0, h0_in_box, h0_int⟩

  
  rcases hEtil_spec j_star with ⟨hComp_Ej, hSub_Ej, hBdry_Ej, hSides_Ej,
    hCont_Bj, hCont_Bjinv, hMaps_Bj, hMaps_Bjinv, hLeft_Bj, hRight_Bj, hBj_S1⟩

  let E_in : Set Torus3 := Υ '' E_til j_star
  let B_homeo : R3 → Torus3 := fun x => Υ (B_til j_star x)
  let B_homeo_inv : Torus3 → R3 := fun p => B_til_inv j_star (Υ_inv p)

  have hInt_Ein : interior E_in = Υ '' interior (E_til j_star) := by
    ext p
    constructor
    · intro hp_int
      have hp_Ein : p ∈ E_in := interior_subset hp_int
      rcases hp_Ein with ⟨y, hyE, rfl⟩
      refine Set.mem_image_of_mem Υ ?_
      refine mem_interior.mpr ⟨Υ ⁻¹' interior E_in, ?_, isOpen_interior.preimage hCont_Υ, hp_int⟩
      intro z hz
      have hz_Ein : Υ z ∈ E_in := interior_subset hz
      rcases hz_Ein with ⟨z', hz'E, hz'Eq⟩
      exact hInj_Υ hz'Eq ▸ hz'E
    · intro hp_img
      exact interior_maximal (Set.image_mono interior_subset) (hOpen_Υ _ isOpen_interior) hp_img

  have hEin_sub_13 : E_in ⊆ pbtcOpenPuncture3 (13 / 64) := by
    rw [← hImg_13]
    exact Set.image_mono hSub_Ej

  refine ⟨j_star, E_in, B_homeo, B_homeo_inv,
    hComp_Ej.image hCont_Υ,
    hEin_sub_13,
    ?_, ?_, ?_,
    hCont_Υ.comp_continuousOn hCont_Bj,
    ?_,
    fun x hx => Set.mem_image_of_mem Υ (hMaps_Bj hx),
    ?_, ?_, ?_, ?_⟩
  · rw [← hImg_box, hInt_Ein]
    exact Set.image_mono hBox_sub_int
  · rw [hInt_Ein, ← Set.image_diff hInj_Υ, hBdry_Ej]
    ext p
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [hΥ_etil j_star x (hS1_sub_Cbic hx)]
      exact Set.mem_image_of_mem _ hx
    · rintro ⟨x, hx, rfl⟩
      rw [← hΥ_etil j_star x (hS1_sub_Cbic hx)]
      exact Set.mem_image_of_mem Υ (Set.mem_image_of_mem _ hx)
  · have hOpenSub : openCube3 1 \ closedCube3 (3 / 4) ⊆ openCube3 1 \ openCube3 (3 / 4) := by
      intro x hx
      refine ⟨hx.1, fun hopen => hx.2 ?_⟩
      intro i; exact le_of_lt (hopen i)
    rcases hSides_Ej with ⟨hIn_lo, hOut_hi⟩ | ⟨hIn_hi, hOut_lo⟩
    · left
      refine ⟨?_, ?_⟩
      · intro x hx
        have hx_bic : x ∈ C_bic := hHlo_sub_Cbic (hOpenSub hx)
        rw [hInt_Ein, ← hΥ_etil j_star x hx_bic]
        exact Set.mem_image_of_mem Υ (hIn_lo x (hOpenSub hx))
      · intro x hx hmem
        have hx_bic : x ∈ C_bic := hHhi_sub_Cbic hx
        rw [← hΥ_etil j_star x hx_bic] at hmem
        rcases hmem with ⟨y, hyE, hyEq⟩
        exact hOut_hi x hx (hInj_Υ hyEq ▸ hyE)
    · right
      refine ⟨?_, ?_⟩
      · intro x hx
        have hx_bic : x ∈ C_bic := hHhi_sub_Cbic hx
        rw [hInt_Ein, ← hΥ_etil j_star x hx_bic]
        exact Set.mem_image_of_mem Υ (hIn_hi x hx)
      · intro x hx hmem
        have hx_bic : x ∈ C_bic := hHlo_sub_Cbic (hOpenSub hx)
        rw [← hΥ_etil j_star x hx_bic] at hmem
        rcases hmem with ⟨y, hyE, hyEq⟩
        exact hOut_lo x (hOpenSub hx) (hInj_Υ hyEq ▸ hyE)
  · refine hCont_Bjinv.comp (hCont_Υinv.mono (hEin_sub_13.trans hPunc_sub)) ?_
    rintro _ ⟨y, hyE, rfl⟩
    rw [hLeft_Υ]
    exact hyE
  · rintro _ ⟨y, hyE, rfl⟩
    dsimp [B_homeo_inv]
    rw [hLeft_Υ]
    exact hMaps_Bjinv hyE
  · intro x hx
    dsimp [B_homeo, B_homeo_inv]
    rw [hLeft_Υ, hLeft_Bj x hx]
  · rintro _ ⟨y, hyE, rfl⟩
    dsimp [B_homeo, B_homeo_inv]
    rw [hLeft_Υ, hRight_Bj y hyE]
  · intro x hx
    dsimp [B_homeo]
    rw [hBj_S1 x hx, hΥ_etil j_star x (hS1_sub_Cbic hx)]


theorem pullback_pl_torus3_capping : ∀ (h h_inv : R3 → R3) (ι₃ : Torus3 → R3),
      Continuous h →
      Continuous h_inv →
      (∀ x : R3, h_inv (h x) = x) →
      (∀ y : R3, h (h_inv y) = y) →
      ContinuousOn ι₃ (punctureBox3 (1 / 32))ᶜ →
      Set.MapsTo ι₃ (punctureBox3 (1 / 32))ᶜ (openCube3 2) →
      (∀ x ∈ closedCube3 (1 / 8), ι₃ (torus3Proj x) = x) →
      (∀ p ∈ (punctureBox3 (1 / 32))ᶜ,
        ∃ (U : Set Torus3) (ψ_loc : R3 → Torus3),
          IsOpen U ∧ p ∈ U ∧ U ⊆ (punctureBox3 (1 / 32))ᶜ ∧
          IsOpen (ι₃ '' U) ∧
          ContinuousOn ψ_loc (ι₃ '' U) ∧
          (∀ q ∈ U, ψ_loc (ι₃ q) = q) ∧
          (∀ y ∈ ι₃ '' U, ι₃ (ψ_loc y) = y)) →
      BrownSchoenflies3DProp →
      ZHCombLoopDiskProp →
      ∃ (W₁₁ : ZHCombMan3)
        (Q_buf : List (Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n))
        (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
        (ψ_buf : R3 → (Fin W₁₁.n → ℝ))
        (φ_buf : (Fin W₁₁.n → ℝ) → R3)
        (A_t0 : R3 →ᵃ[ℝ] R3)
        (w_t0 : Fin 4 → R3)
        (Φ₁₁ : (Fin W₁₁.n → ℝ) → Torus3)
        (Φ₁₁_inv : Torus3 → (Fin W₁₁.n → ℝ)),
        let B_buf := {w : Fin W₁₁.n → ℝ | ∃ t ∈ Q_buf, w ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t)}
        let E_ext := {w : Fin W₁₁.n → ℝ | ∃ t ∈ W₁₁.tets, t ∉ Q_buf ∧ w ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t)}
        IsZHOrientablePLMan3 W₁₁ ∧
        W₁₁.bdryCarrier = ∅ ∧
        IsPreconnected W₁₁.carrier ∧
        (∀ t ∈ Q_buf, t ∈ W₁₁.tets) ∧
        t₀ ∈ Q_buf ∧
        IsZHChartPAOn (closedCube3 1) ψ_buf ∧
        ContinuousOn φ_buf B_buf ∧
        Set.MapsTo ψ_buf (closedCube3 1) B_buf ∧
        Set.MapsTo φ_buf B_buf (closedCube3 1) ∧
        (∀ x ∈ closedCube3 1, φ_buf (ψ_buf x) = x) ∧
        (∀ w ∈ B_buf, ψ_buf (φ_buf w) = w) ∧
        B_buf ∩ E_ext = ψ_buf '' (closedCube3 1 \ openCube3 1) ∧
        Function.Injective A_t0 ∧
        A_t0 '' stdTetSet3 ⊆ openCube3 (1 / 2) ∧
        (∀ u ∈ stdTetSet3, ψ_buf (A_t0 u) = zhStdTetEmbed W₁₁.n t₀ u) ∧
        ContinuousOn Φ₁₁ W₁₁.carrier ∧
        Continuous Φ₁₁_inv ∧
        Set.MapsTo Φ₁₁_inv Set.univ W₁₁.carrier ∧
        (∀ w ∈ W₁₁.carrier, Φ₁₁_inv (Φ₁₁ w) = w) ∧
        (∀ p : Torus3, Φ₁₁ (Φ₁₁_inv p) = p) ∧
        ((1 / 4 : ℝ) • ∑ j : Fin 4, w_t0 j) = h 0 ∧
        Φ₁₁ (zhTetBaryComb W₁₁.n t₀ (fun _ => 1 / 4)) = 0 ∧
        (∀ lam : Fin 4 → ℝ,
          (∀ j, 0 ≤ lam j) → (∑ j, lam j = 1) →
          Φ₁₁ (zhTetBaryComb W₁₁.n t₀ lam) = torus3Proj (h_inv (∑ j : Fin 4, lam j • w_t0 j))) :=
by
  classical
  intro h h_inv ι₃ hCont hCont_inv hLeft hRight hι_cont hι_maps hι_sec hι_loc hBS hLD

  have hComp_simp : ∀ (n₀ : ℕ) (s : Finset (Fin n₀)), IsCompact (zhSimplexCarrier n₀ s) := by
    intro n₀ s
    let box : Set (Fin n₀ → ℝ) := Set.univ.pi (fun _ : Fin n₀ => Set.Icc (0 : ℝ) 1)
    have hBox : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hCl1 : IsClosed {w : Fin n₀ → ℝ | ∀ i : Fin n₀, 0 ≤ w i} := by
      have hEq : {w : Fin n₀ → ℝ | ∀ i : Fin n₀, 0 ≤ w i} = ⋂ i : Fin n₀, {w | 0 ≤ w i} := by
        ext w; simp
      rw [hEq]
      exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
    have hCl2 : IsClosed {w : Fin n₀ → ℝ | ∑ i : Fin n₀, w i = 1} :=
      isClosed_eq (continuous_finset_sum _ (fun i _ => continuous_apply i)) continuous_const
    have hCl3 : IsClosed {w : Fin n₀ → ℝ | ∀ i : Fin n₀, i ∉ s → w i = 0} := by
      have hEq : {w : Fin n₀ → ℝ | ∀ i : Fin n₀, i ∉ s → w i = 0} =
          ⋂ i : Fin n₀, ⋂ (_ : i ∉ s), {w | w i = 0} := by
        ext w; simp
      rw [hEq]
      exact isClosed_iInter (fun i => isClosed_iInter (fun _ =>
        isClosed_eq (continuous_apply i) continuous_const))
    have hCl : IsClosed (zhSimplexCarrier n₀ s) := by
      have hEq : zhSimplexCarrier n₀ s =
          ({w | ∀ i, 0 ≤ w i} ∩ {w | ∑ i, w i = 1}) ∩ {w | ∀ i, i ∉ s → w i = 0} := by
        ext w; simp [zhSimplexCarrier, and_assoc]
      rw [hEq]
      exact (hCl1.inter hCl2).inter hCl3
    refine IsCompact.of_isClosed_subset hBox hCl ?_
    intro w hw
    rw [Set.mem_univ_pi]
    intro i
    refine ⟨hw.1 i, ?_⟩
    rw [← hw.2.1]
    exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)

  have hComp_man : ∀ K : ZHCombMan3, IsCompact K.carrier := by
    intro K
    have hEq : K.carrier = ⋃ t ∈ K.tets.toFinset, zhSimplexCarrier K.n (zhTetFinset t) := by
      ext w; simp [ZHCombMan3.carrier]
    rw [hEq]
    exact K.tets.toFinset.finite_toSet.isCompact_biUnion (fun t _ => hComp_simp K.n (zhTetFinset t))

  let pbtcPull : ∀ {m₀ n₀ : ℕ}, (Fin m₀ → Fin n₀) → (Fin n₀ → ℝ) → (Fin m₀ → ℝ) :=
    fun ι w i => w (ι i)
  have hCont_pull : ∀ {m₀ n₀ : ℕ} (ι : Fin m₀ → Fin n₀), Continuous (pbtcPull ι) :=
    fun ι => continuous_pi (fun i => continuous_apply (ι i))
  have hCont_push : ∀ {m₀ n₀ : ℕ} (ι : Fin m₀ → Fin n₀), Continuous (pbtcPushLinear ι) :=
    fun ι => (pbtcPushLinear ι).continuous_of_finiteDimensional

  have hPush_single : ∀ {m₀ n₀ : ℕ} (ι : Fin m₀ → Fin n₀) (i : Fin m₀),
      pbtcPushLinear ι (Pi.single i (1 : ℝ)) = Pi.single (ι i) (1 : ℝ) := by
    intro m₀ n₀ ι i
    change (∑ k : Fin m₀, ((Pi.single i (1 : ℝ) : Fin m₀ → ℝ) k) •
        (Pi.single (ι k) (1 : ℝ) : Fin n₀ → ℝ)) =
      (Pi.single (ι i) (1 : ℝ) : Fin n₀ → ℝ)
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Pi.single_eq_of_ne hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi

  have hDecomp_vec : ∀ {m₀ : ℕ} (u : Fin m₀ → ℝ),
      u = ∑ i : Fin m₀, u i • Pi.single i (1 : ℝ) := by
    intro m₀ u
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj

  have hPush_comp : ∀ {a₀ b₀ c₀ : ℕ} (ι₂ : Fin b₀ → Fin c₀) (ι₁ : Fin a₀ → Fin b₀)
      (u : Fin a₀ → ℝ),
      pbtcPushLinear ι₂ (pbtcPushLinear ι₁ u) = pbtcPushLinear (ι₂ ∘ ι₁) u := by
    intro a₀ b₀ c₀ ι₂ ι₁ u
    change pbtcPushLinear ι₂ (∑ i : Fin a₀, u i • Pi.single (ι₁ i) (1 : ℝ)) =
      ∑ i : Fin a₀, u i • Pi.single (ι₂ (ι₁ i)) (1 : ℝ)
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul, hPush_single]

  have hPull_push : ∀ {m₀ n₀ : ℕ} (ι : Fin m₀ → Fin n₀),
      Function.Injective ι → ∀ u : Fin m₀ → ℝ, pbtcPull ι (pbtcPushLinear ι u) = u := by
    intro m₀ n₀ ι hInj u
    ext i
    change (∑ k : Fin m₀, u k • Pi.single (ι k) (1 : ℝ)) (ι i) = u i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      have hne : ι i ≠ ι k := fun heq => hki (hInj heq).symm
      simp [Pi.single_eq_of_ne hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi

  have hPush_bary : ∀ {m₀ n₀ : ℕ} (ι : Fin m₀ → Fin n₀)
      (t : Fin m₀ × Fin m₀ × Fin m₀ × Fin m₀) (lam : Fin 4 → ℝ),
      pbtcPushLinear ι (zhTetBaryComb m₀ t lam) = zhTetBaryComb n₀ (pbtcMapTet ι t) lam := by
    intro m₀ n₀ ι t lam
    dsimp only [zhTetBaryComb, pbtcMapTet]
    simp only [map_add, map_smul, hPush_single]

  have hBary_mem : ∀ (n₀ : ℕ) (t : Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀) (lam : Fin 4 → ℝ),
      (∀ j, 0 ≤ lam j) → (∑ j, lam j = 1) →
      zhTetBaryComb n₀ t lam ∈ zhSimplexCarrier n₀ (zhTetFinset t) := by
    intro n₀ t lam hnn hsum
    have hSingle_nn : ∀ (v i : Fin n₀), (0 : ℝ) ≤ (Pi.single v (1 : ℝ) : Fin n₀ → ℝ) i := by
      intro v i
      by_cases h : i = v
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    have hSingle_sum : ∀ v : Fin n₀, ∑ i : Fin n₀, (Pi.single v (1 : ℝ) : Fin n₀ → ℝ) i = 1 := by
      intro v
      rw [Finset.sum_eq_single v]
      · simp
      · intro i _ hiv; simp [Pi.single_eq_of_ne hiv]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    refine ⟨?_, ?_, ?_⟩
    · intro i
      dsimp only [zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (add_nonneg (add_nonneg
        (mul_nonneg (hnn 0) (hSingle_nn t.1 i))
        (mul_nonneg (hnn 1) (hSingle_nn t.2.1 i)))
        (mul_nonneg (hnn 2) (hSingle_nn t.2.2.1 i)))
        (mul_nonneg (hnn 3) (hSingle_nn t.2.2.2 i))
    · dsimp only [zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hSingle_sum, mul_one]
      simpa only [Fin.sum_univ_four] using hsum
    · intro i hi
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases hi with ⟨h1, h2, h3, h4⟩
      dsimp only [zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2,
        Pi.single_eq_of_ne h3, Pi.single_eq_of_ne h4]

  have hBdry_sub_carr : ∀ K : ZHCombMan3, K.bdryCarrier ⊆ K.carrier := by
    rintro K w ⟨f, ⟨_, hlen1⟩, hw_f⟩
    cases hL : K.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
    | nil => rw [hL] at hlen1; simp at hlen1
    | cons t ts =>
      have ht_mem : t ∈ K.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
        rw [hL]; exact List.mem_cons_self
      rw [List.mem_filter] at ht_mem
      have hf_sub : f ⊆ zhTetFinset t := of_decide_eq_true ht_mem.2
      exact ⟨t, ht_mem.1, hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hif => hi (hf_sub hif))⟩

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hNorm_le_two_sup : ∀ (u : R3) (B : ℝ), 0 ≤ B → (∀ i : Fin 3, |u i| ≤ B) → ‖u‖ ≤ 2 * B := by
    intro u B hB hle
    have hsq : ∀ i : Fin 3, |u i| ^ 2 ≤ B ^ 2 := by
      intro i; have hi := hle i; have h0 : 0 ≤ |u i| := abs_nonneg _; nlinarith
    have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖u.ofLp 0‖ ^ 2 = |u 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖u.ofLp 1‖ ^ 2 = |u 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖u.ofLp 2‖ ^ 2 = |u 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖u‖ := norm_nonneg u
    nlinarith
  have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
    intro B
    have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter (fun i => isClosed_le (hCont_coord i).abs continuous_const)
  have hCompactCube : ∀ B : ℝ, IsCompact (closedCube3 B) := by
    intro B
    let M : ℝ := max B 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M)) (hClosedCube B) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hNorm_le_two_sup x M (le_max_right B 0) (fun i => le_trans (hx i) (le_max_left B 0))

  let q1 : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  have hCont_q1 : Continuous q1 := continuous_quot_mk
  have hCont_proj : Continuous torus3Proj :=
    (hCont_q1.comp (hCont_coord 0)).prodMk
      ((hCont_q1.comp (hCont_coord 1)).prodMk (hCont_q1.comp (hCont_coord 2)))
  have hSurj_proj : Function.Surjective torus3Proj := by
    rintro ⟨a₀, a₁, a₂⟩
    obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective a₀
    obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective a₁
    obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective a₂
    refine ⟨BraidClosure.mkR3 x₀ x₁ x₂, ?_⟩
    simp [torus3Proj, BraidClosure.mkR3]
  have hPreconn_Torus3 : IsPreconnected (Set.univ : Set Torus3) := by
    have hImg : torus3Proj '' (Set.univ : Set R3) = Set.univ :=
      Set.image_univ.trans hSurj_proj.range_eq
    rw [← hImg]
    exact isPreconnected_univ.image torus3Proj hCont_proj.continuousOn

  have hOpen_punc16_compl : IsOpen (punctureBox3 (1 / 16))ᶜ := by
    let P16 : Set R3 := {x : R3 | ∀ i : Fin 3, |x i - (1 / 2 : ℝ)| ≤ 1 / 16}
    have hCl_P16 : IsClosed P16 := by
      have hEq : P16 = ⋂ i : Fin 3, {x : R3 | |x i - (1 / 2 : ℝ)| ≤ 1 / 16} := by
        ext x; simp [P16]
      rw [hEq]
      exact isClosed_iInter (fun i =>
        isClosed_le ((hCont_coord i).sub continuous_const).abs continuous_const)
    have hSub_P16 : P16 ⊆ closedCube3 1 := by
      intro x hx i
      have hi := abs_le.mp (hx i)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hComp_P16 : IsCompact P16 := IsCompact.of_isClosed_subset (hCompactCube 1) hCl_P16 hSub_P16
    exact (hComp_P16.image hCont_proj).isClosed.isOpen_compl
  have hOpenPunc_sub_Punc : ∀ r : ℝ, pbtcOpenPuncture3 r ⊆ punctureBox3 r :=
    fun r => Set.image_mono (fun _ hx i => le_of_lt (hx i))

  let supNorm3 : R3 → ℝ := fun x => max (|x 0|) (max (|x 1|) (|x 2|))
  have hCont_sup : Continuous supNorm3 :=
    (hCont_coord 0).abs.max ((hCont_coord 1).abs.max (hCont_coord 2).abs)
  have hCoord_le_sup : ∀ (x : R3) (i : Fin 3), |x i| ≤ supNorm3 x := by
    intro x i
    fin_cases i
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hSup_smul : ∀ (c : ℝ) (x : R3), 0 ≤ c → supNorm3 (c • x) = c * supNorm3 x := by
    intro c x hc
    change max (|c * x 0|) (max (|c * x 1|) (|c * x 2|)) = c * max (|x 0|) (max (|x 1|) (|x 2|))
    simp only [abs_mul, abs_of_nonneg hc, ← mul_max_of_nonneg _ _ hc]
  have hOpenCube_iff_sup : ∀ (r : ℝ) (x : R3), x ∈ openCube3 r ↔ supNorm3 x < r := by
    intro r x
    constructor
    · intro hx; exact max_lt (hx 0) (max_lt (hx 1) (hx 2))
    · intro hx i; exact lt_of_le_of_lt (hCoord_le_sup x i) hx
  have hClosedCube_iff_sup : ∀ (r : ℝ) (x : R3), x ∈ closedCube3 r ↔ supNorm3 x ≤ r := by
    intro r x
    constructor
    · intro hx; exact max_le (hx 0) (max_le (hx 1) (hx 2))
    · intro hx i; exact le_trans (hCoord_le_sup x i) hx
  have hBdryCube1_iff_sup : ∀ x : R3, x ∈ closedCube3 1 \ openCube3 1 ↔ supNorm3 x = 1 := by
    intro x
    rw [Set.mem_diff, hClosedCube_iff_sup, hOpenCube_iff_sup, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨le_of_eq h, ge_of_eq h⟩⟩

  obtain ⟨K₀, Q_buf₀, t₀₀, ψ_buf₀, φ_buf₀, A_t0, w_t0, Φ₀, Φ₀_inv,
      hMan₀, hBuf₀, hCont_Φ₀, hCont_Φ₀inv, hMaps_Φ₀inv, hLeft_Φ₀, hRight_Φ₀,
      hBdry_Φ₀, hCover_Φ₀, hBuf_out₀, hw_bary, hΦ₀_bary, hΦ₀_t0⟩ :=
    pullback_kuhn_shell_triangulation h h_inv ι₃ hCont hCont_inv hLeft hRight
      hι_cont hι_maps hι_sec hι_loc

  obtain ⟨K₁, ι₀, π₁, m, S_fam, ι_fam, bic_fam, χ_in,
      hm_pos, hInj_ι₀, hπ₁_single, hMan₁, hCont_Φ₁, hInj_Φ₁, hImg_Φ₁, hBdryImg_Φ₁,
      ⟨φ_buf₁, hBuf₁⟩, hSph_fam, hBic_disj, hBic_punc,
      hCont_χ, hχ_true, hχ_false, hχ_flip, hExtract_M⟩ :=
    punctured_end_compression_to_sphere_submanifold_ext K₀ Q_buf₀ t₀₀ ψ_buf₀ φ_buf₀ A_t0 Φ₀ Φ₀_inv
      hLD hMan₀ hBuf₀ hCont_Φ₀ hCont_Φ₀inv hMaps_Φ₀inv hLeft_Φ₀ hRight_Φ₀
      hBdry_Φ₀ hCover_Φ₀ hBuf_out₀

  let Q_buf₁ := Q_buf₀.map (pbtcMapTet ι₀)
  let t₀₁ := pbtcMapTet ι₀ t₀₀
  let Φ₁ : (Fin K₁.n → ℝ) → Torus3 := Φ₀ ∘ π₁

  have hπ₁_push : ∀ z : Fin K₀.n → ℝ, π₁ (pbtcPushLinear ι₀ z) = z := by
    intro z
    change π₁ (∑ v : Fin K₀.n, z v • (Pi.single (ι₀ v) (1 : ℝ) : Fin K₁.n → ℝ)) = z
    rw [map_sum]
    conv_rhs => rw [hDecomp_vec z]
    exact Finset.sum_congr rfl (fun v _ => by rw [map_smul, hπ₁_single v])

  have hSph_param_all := fun j : Fin m =>
    f2_acyclic_comb_2sphere_pl_bicollar_and_cap.1 (S_fam j) (hSph_fam j).1
  choose β_fam β_inv_fam hβ_props using hSph_param_all

  let C_bic : Set R3 := closedCube3 (5 / 4) \ openCube3 (3 / 4)
  let O_cube_bic : Set R3 := openCube3 (5 / 4) \ closedCube3 (3 / 4)
  have hCbic_iff : ∀ x : R3, x ∈ C_bic ↔ 3 / 4 ≤ supNorm3 x ∧ supNorm3 x ≤ 5 / 4 := by
    intro x
    rw [Set.mem_diff, hClosedCube_iff_sup, hOpenCube_iff_sup, not_lt]
    exact and_comm
  have hObic_iff : ∀ x : R3, x ∈ O_cube_bic ↔ 3 / 4 < supNorm3 x ∧ supNorm3 x < 5 / 4 := by
    intro x
    rw [Set.mem_diff, hOpenCube_iff_sup, hClosedCube_iff_sup, not_le]
    exact and_comm

  let θ_fam : (j : Fin m) → R3 → (Fin (S_fam j).n → ℝ) × ℝ :=
    fun j x => (β_fam j ((supNorm3 x)⁻¹ • x), 4 * (supNorm3 x - 1))
  let e_fam : Fin m → R3 → Torus3 :=
    fun j x => Φ₁ (bic_fam j (θ_fam j x))

  have he_eval_us : ∀ (j : Fin m) {u : Fin (S_fam j).n → ℝ} (hu : u ∈ (S_fam j).carrier)
      (s : ℝ) (hs_pos : 0 < 1 + s / 4),
      let x := (1 + s / 4) • β_inv_fam j u
      supNorm3 x = 1 + s / 4 ∧
      θ_fam j x = (u, s) ∧
      e_fam j x = Φ₁ (bic_fam j (u, s)) := by
    intro j u hu s hs_pos
    set y := β_inv_fam j u
    have hy_mem : y ∈ closedCube3 1 \ openCube3 1 := (hβ_props j).2.2.2.1 hu
    have hy_sup : supNorm3 y = 1 := (hBdryCube1_iff_sup y).mp hy_mem
    set r : ℝ := 1 + s / 4
    have hr_ne : r ≠ 0 := ne_of_gt hs_pos
    have hx_sup : supNorm3 (r • y) = r := by
      rw [hSup_smul r y (le_of_lt hs_pos), hy_sup, mul_one]
    have hθ_eq : θ_fam j (r • y) = (u, s) := by
      dsimp only [θ_fam]
      rw [hx_sup, inv_smul_smul₀ hr_ne, (hβ_props j).2.2.2.2.2.1 u hu]
      exact Prod.ext rfl (by dsimp [r]; ring)
    refine ⟨hx_sup, hθ_eq, ?_⟩
    dsimp only [e_fam]
    rw [hθ_eq]

  have hMaps_ray : Set.MapsTo (fun x : R3 => (supNorm3 x)⁻¹ • x) C_bic
      (closedCube3 1 \ openCube3 1) := by
    intro x hx
    have hx_lo : 0 < supNorm3 x := by have := (hCbic_iff x).mp hx; linarith
    rw [hBdryCube1_iff_sup, hSup_smul _ _ (le_of_lt (inv_pos.mpr hx_lo)),
      inv_mul_cancel₀ (ne_of_gt hx_lo)]

  have hMaps_θ : ∀ j : Fin m,
      Set.MapsTo (θ_fam j) C_bic ((S_fam j).carrier ×ˢ Set.Icc (-1 : ℝ) 1) := by
    intro j x hx
    have hx_bd := (hCbic_iff x).mp hx
    exact ⟨(hβ_props j).2.2.1 (hMaps_ray hx), by linarith, by linarith⟩

  have he_cont : ∀ j : Fin m, ContinuousOn (e_fam j) C_bic := by
    intro j
    have hCont_ray : ContinuousOn (fun x : R3 => (supNorm3 x)⁻¹ • x) C_bic :=
      (hCont_sup.continuousOn.inv₀ (fun x hx => ne_of_gt (by
        have := (hCbic_iff x).mp hx; linarith))).smul continuousOn_id
    have hCont_θ : ContinuousOn (θ_fam j) C_bic :=
      ((hβ_props j).1.comp hCont_ray hMaps_ray).prodMk
        ((continuous_const.mul (hCont_sup.sub continuous_const)).continuousOn)
    have hCont_bic_θ : ContinuousOn (fun x => bic_fam j (θ_fam j x)) C_bic :=
      (hSph_fam j).2.2.1.comp hCont_θ (hMaps_θ j)
    have hMaps_bic_θ : Set.MapsTo (fun x => bic_fam j (θ_fam j x)) C_bic K₁.carrier :=
      fun x hx => ((hSph_fam j).2.2.2.2.1 (hMaps_θ j hx)).1
    exact hCont_Φ₁.comp hCont_bic_θ hMaps_bic_θ

  have he_inj : ∀ j : Fin m, Set.InjOn (e_fam j) C_bic := by
    intro j x₁ hx₁ x₂ hx₂ hEq
    have hθ₁ := hMaps_θ j hx₁
    have hθ₂ := hMaps_θ j hx₂
    have hBicEq : bic_fam j (θ_fam j x₁) = bic_fam j (θ_fam j x₂) :=
      hInj_Φ₁ ((hSph_fam j).2.2.2.2.1 hθ₁).1 ((hSph_fam j).2.2.2.2.1 hθ₂).1 hEq
    have hθEq : θ_fam j x₁ = θ_fam j x₂ := (hSph_fam j).2.2.2.1 hθ₁ hθ₂ hBicEq
    have hSupEq : supNorm3 x₁ = supNorm3 x₂ := by
      have hs := congrArg Prod.snd hθEq
      dsimp only [θ_fam] at hs
      linarith
    set r := supNorm3 x₁
    have hr_pos : 0 < r := by have := (hCbic_iff x₁).mp hx₁; dsimp [r]; linarith
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hray₁ : r⁻¹ • x₁ ∈ closedCube3 1 \ openCube3 1 := hMaps_ray hx₁
    have hray₂ : r⁻¹ • x₂ ∈ closedCube3 1 \ openCube3 1 := by
      rw [hSupEq]
      exact hMaps_ray hx₂
    have hβEq : β_fam j (r⁻¹ • x₁) = β_fam j (r⁻¹ • x₂) := by
      have hf := congrArg Prod.fst hθEq
      dsimp only [θ_fam] at hf
      rwa [← hSupEq] at hf
    have hRayEq : r⁻¹ • x₁ = r⁻¹ • x₂ := by
      calc r⁻¹ • x₁ = β_inv_fam j (β_fam j (r⁻¹ • x₁)) := ((hβ_props j).2.2.2.2.1 _ hray₁).symm
        _ = β_inv_fam j (β_fam j (r⁻¹ • x₂)) := by rw [hβEq]
        _ = r⁻¹ • x₂ := (hβ_props j).2.2.2.2.1 _ hray₂
    calc x₁ = r • (r⁻¹ • x₁) := (smul_inv_smul₀ hr_ne x₁).symm
      _ = r • (r⁻¹ • x₂) := by rw [hRayEq]
      _ = x₂ := smul_inv_smul₀ hr_ne x₂

  have he_cbic_img : ∀ j : Fin m,
      e_fam j '' C_bic = Φ₁ '' (bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc (-1 : ℝ) 1)) := by
    intro j
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨bic_fam j (θ_fam j x), ⟨θ_fam j x, hMaps_θ j hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩, rfl⟩
      have hs_pos : 0 < 1 + s / 4 := by linarith [hs.1]
      obtain ⟨hx_sup, _, he_eq⟩ := he_eval_us j hu s hs_pos
      refine ⟨(1 + s / 4) • β_inv_fam j u, ?_, he_eq⟩
      rw [hCbic_iff, hx_sup]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

  have he_punc : ∀ j : Fin m,
      e_fam j '' C_bic ⊆ pbtcOpenPuncture3 (13 / 64) \ punctureBox3 (1 / 16) := by
    intro j
    rw [he_cbic_img j]
    exact hBic_punc j

  have he_disj : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
      Disjoint (e_fam j₁ '' C_bic) (e_fam j₂ '' C_bic) := by
    intro j₁ j₂ hne
    rw [he_cbic_img j₁, he_cbic_img j₂, Set.disjoint_left]
    rintro p ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hΦeq⟩
    rcases hw₁ with ⟨q₁, hq₁, rfl⟩
    rcases hw₂ with ⟨q₂, hq₂, rfl⟩
    have hBicEq : bic_fam j₁ q₁ = bic_fam j₂ q₂ :=
      hInj_Φ₁ ((hSph_fam j₁).2.2.2.2.1 hq₁).1 ((hSph_fam j₂).2.2.2.2.1 hq₂).1 hΦeq.symm
    exact Set.disjoint_left.mp (hBic_disj j₁ j₂ hne) ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, hBicEq.symm⟩

  have he_bdry1_eval : ∀ (j : Fin m) {x : R3}, x ∈ closedCube3 1 \ openCube3 1 →
      e_fam j x = Φ₁ (pbtcPushLinear (ι_fam j) (β_fam j x)) := by
    intro j x hx
    have hx_sup : supNorm3 x = 1 := (hBdryCube1_iff_sup x).mp hx
    have hu : β_fam j x ∈ (S_fam j).carrier := (hβ_props j).2.2.1 hx
    dsimp only [e_fam, θ_fam]
    rw [hx_sup, inv_one, one_smul]
    have h0 : (4 : ℝ) * (1 - 1) = 0 := by norm_num
    rw [h0, (hSph_fam j).2.2.2.2.2.1 (β_fam j x) hu]

  have he_bdry1_img : ∀ j : Fin m,
      e_fam j '' (closedCube3 1 \ openCube3 1) =
        Φ₁ '' (pbtcPushLinear (ι_fam j) '' (S_fam j).carrier) := by
    intro j
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [he_bdry1_eval j hx]
      exact ⟨_, ⟨β_fam j x, (hβ_props j).2.2.1 hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨β_inv_fam j u, (hβ_props j).2.2.2.1 hu, ?_⟩
      rw [he_bdry1_eval j ((hβ_props j).2.2.2.1 hu), (hβ_props j).2.2.2.2.2.1 u hu]

  have he_open : ∀ j : Fin m, IsOpen (e_fam j '' O_cube_bic) := by
    intro j
    let O_bic : Set (Fin K₁.n → ℝ) := bic_fam j '' ((S_fam j).carrier ×ˢ Set.Ioo (-1 : ℝ) 1)
    have hImgEq : e_fam j '' O_cube_bic = Φ₁ '' O_bic := by
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx_bd := (hObic_iff x).mp hx
        have hx_c : x ∈ C_bic := (hCbic_iff x).mpr ⟨le_of_lt hx_bd.1, le_of_lt hx_bd.2⟩
        exact ⟨_, ⟨θ_fam j x, ⟨(hMaps_θ j hx_c).1, by linarith, by linarith⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩, rfl⟩
        have hs_pos : 0 < 1 + s / 4 := by linarith [hs.1]
        obtain ⟨hx_sup, _, he_eq⟩ := he_eval_us j hu s hs_pos
        refine ⟨(1 + s / 4) • β_inv_fam j u, ?_, he_eq⟩
        rw [hObic_iff, hx_sup]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [hImgEq]
    obtain ⟨U_open, hOpen_U, hU_inter⟩ := (hSph_fam j).2.2.2.2.2.2
    have hObic_sub_K : O_bic ⊆ K₁.carrier := by
      rintro w ⟨q, hq, rfl⟩
      exact ((hSph_fam j).2.2.2.2.1 ⟨hq.1, le_of_lt hq.2.1, le_of_lt hq.2.2⟩).1
    have hDiffEq : K₁.carrier \ O_bic = K₁.carrier ∩ U_openᶜ := by
      dsimp only [O_bic]
      rw [← hU_inter]
      ext w
      simp only [Set.mem_diff, Set.mem_inter_iff, Set.mem_compl_iff]
      exact ⟨fun ⟨hw, hn⟩ => ⟨hw, fun hu => hn ⟨hu, hw⟩⟩,
             fun ⟨hw, hnu⟩ => ⟨hw, fun ⟨hu, _⟩ => hnu hu⟩⟩
    have hComp_diff : IsCompact (K₁.carrier \ O_bic) := by
      rw [hDiffEq]
      exact (hComp_man K₁).inter_right hOpen_U.isClosed_compl
    let C_comp : Set Torus3 := Φ₁ '' (K₁.carrier \ O_bic)
    have hCl_C : IsClosed C_comp :=
      (hComp_diff.image_of_continuousOn (hCont_Φ₁.mono Set.diff_subset)).isClosed
    have hSetEq : Φ₁ '' O_bic = (punctureBox3 (1 / 16))ᶜ ∩ C_compᶜ := by
      ext p
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨?_, ?_⟩
        · rcases hw with ⟨q, hq, rfl⟩
          have hmem_Icc : q ∈ (S_fam j).carrier ×ˢ Set.Icc (-1 : ℝ) 1 :=
            ⟨hq.1, le_of_lt hq.2.1, le_of_lt hq.2.2⟩
          exact (hBic_punc j ⟨_, ⟨q, hmem_Icc, rfl⟩, rfl⟩).2
        · rintro ⟨w', ⟨hw'_K, hw'_not⟩, hΦeq⟩
          exact hw'_not (hInj_Φ₁ hw'_K (hObic_sub_K hw) hΦeq ▸ hw)
      · rintro ⟨hp_np16, hp_nC⟩
        have hp_nop16 : p ∈ (pbtcOpenPuncture3 (1 / 16))ᶜ :=
          fun hop => hp_np16 (hOpenPunc_sub_Punc (1 / 16) hop)
        have hp_img0 : p ∈ Φ₀ '' K₀.carrier :=
          Set.image_mono Set.diff_subset (hCover_Φ₀ hp_nop16)
        rw [← hImg_Φ₁] at hp_img0
        rcases hp_img0 with ⟨w, hw_K, rfl⟩
        by_cases hw_O : w ∈ O_bic
        · exact ⟨w, hw_O, rfl⟩
        · exact False.elim (hp_nC ⟨w, ⟨hw_K, hw_O⟩, rfl⟩)
    rw [hSetEq]
    exact hOpen_punc16_compl.inter hCl_C.isOpen_compl

  have hCont_χ_e : ContinuousOn χ_in
      (pbtcOpenPuncture3 (1 / 4) \
        ⋃ j : Fin m, e_fam j '' (closedCube3 1 \ openCube3 1)) := by
    have hUnionEq : (⋃ j : Fin m, e_fam j '' (closedCube3 1 \ openCube3 1)) =
        ⋃ j : Fin m, Φ₁ '' (pbtcPushLinear (ι_fam j) '' (S_fam j).carrier) :=
      Set.iUnion_congr he_bdry1_img
    rwa [hUnionEq]

  have he_flip : ∀ j : Fin m, ∀ x ∈ closedCube3 1 \ openCube3 1,
      χ_in (e_fam j ((3 / 4 : ℝ) • x)) = !χ_in (e_fam j ((5 / 4 : ℝ) • x)) := by
    intro j x hx
    have hx_sup : supNorm3 x = 1 := (hBdryCube1_iff_sup x).mp hx
    have hu : β_fam j x ∈ (S_fam j).carrier := (hβ_props j).2.2.1 hx
    have hsup34 : supNorm3 ((3 / 4 : ℝ) • x) = 3 / 4 := by
      rw [hSup_smul _ _ (by norm_num), hx_sup, mul_one]
    have hsup54 : supNorm3 ((5 / 4 : ℝ) • x) = 5 / 4 := by
      rw [hSup_smul _ _ (by norm_num), hx_sup, mul_one]
    have he34 : e_fam j ((3 / 4 : ℝ) • x) = Φ₁ (bic_fam j (β_fam j x, -1)) := by
      dsimp only [e_fam, θ_fam]
      rw [hsup34, inv_smul_smul₀ (by norm_num : (3 / 4 : ℝ) ≠ 0)]
      norm_num
    have he54 : e_fam j ((5 / 4 : ℝ) • x) = Φ₁ (bic_fam j (β_fam j x, 1)) := by
      dsimp only [e_fam, θ_fam]
      rw [hsup54, inv_smul_smul₀ (by norm_num : (5 / 4 : ℝ) ≠ 0)]
      norm_num
    rw [he34, he54]
    exact hχ_flip j (β_fam j x) hu

  obtain ⟨j_star, E_in, B_homeo, B_homeo_inv,
      hComp_Ein, hEin_sub, hPunc_in_Ein, hEin_bdry, hSide_dich,
      hCont_B, hCont_Binv, hMaps_B, hMaps_Binv, hLeft_B, hRight_B, hB_bdry1⟩ :=
    bicollared_sphere_covering_separation_in_punctured_torus m e_fam χ_in
      hBS hm_pos he_cont he_inj he_punc he_open he_disj hCont_χ_e hχ_true hχ_false he_flip

  let V_in : Set Torus3 := interior E_in
  let V_out : Set Torus3 := E_inᶜ
  have hOpen_Vin : IsOpen V_in := isOpen_interior
  have hOpen_Vout : IsOpen V_out := hComp_Ein.isClosed.isOpen_compl
  have hDisj_V : Disjoint V_in V_out :=
    Set.disjoint_left.mpr (fun _ hp_in hp_out => hp_out (interior_subset hp_in))
  have hCompl_Sigma :
      (Φ₁ '' (pbtcPushLinear (ι_fam j_star) '' (S_fam j_star).carrier))ᶜ = V_in ∪ V_out := by
    rw [← he_bdry1_img j_star, ← hEin_bdry]
    ext p
    simp only [Set.mem_compl_iff, Set.mem_diff, Set.mem_union, V_in, V_out]
    by_cases hp : p ∈ E_in <;> simp [hp]
  have hSub_Vout : (pbtcOpenPuncture3 (13 / 64))ᶜ ⊆ V_out :=
    Set.compl_subset_compl.mpr hEin_sub

  have hNot_on_Sigma : ∀ u ∈ (S_fam j_star).carrier, ∀ t ∈ Set.Icc (-1 : ℝ) 1, t ≠ 0 →
      Φ₁ (bic_fam j_star (u, t)) ∈ V_in ∪ V_out := by
    intro u hu t ht ht_ne
    rw [← hCompl_Sigma, Set.mem_compl_iff]
    rintro ⟨_, ⟨u', hu', rfl⟩, hΦeq⟩
    rw [← (hSph_fam j_star).2.2.2.2.2.1 u' hu'] at hΦeq
    have hqt : (u, t) ∈ (S_fam j_star).carrier ×ˢ Set.Icc (-1 : ℝ) 1 := ⟨hu, ht⟩
    have hq0 : (u', (0 : ℝ)) ∈ (S_fam j_star).carrier ×ˢ Set.Icc (-1 : ℝ) 1 :=
      ⟨hu', by norm_num, by norm_num⟩
    have hBicEq : bic_fam j_star (u, t) = bic_fam j_star (u', 0) :=
      hInj_Φ₁ ((hSph_fam j_star).2.2.2.2.1 hqt).1 ((hSph_fam j_star).2.2.2.2.1 hq0).1 hΦeq.symm
    have hPairEq : (u, t) = (u', 0) := (hSph_fam j_star).2.2.2.1 hqt hq0 hBicEq
    exact ht_ne (congrArg Prod.snd hPairEq)

  have hCollar_sides :
      (∀ u ∈ (S_fam j_star).carrier, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
        Φ₁ (bic_fam j_star (u, s)) ∈ V_out ∧ Φ₁ (bic_fam j_star (u, -s)) ∈ V_in) ∨
      (∀ u ∈ (S_fam j_star).carrier, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
        Φ₁ (bic_fam j_star (u, -s)) ∈ V_out ∧ Φ₁ (bic_fam j_star (u, s)) ∈ V_in) := by
    have hJ_pre : IsPreconnected (Set.Ico (-1 : ℝ) 0) := (convex_Ico (-1 : ℝ) 0).isPreconnected
    have hFu_cont : ∀ u ∈ (S_fam j_star).carrier,
        ContinuousOn (fun t : ℝ => Φ₁ (bic_fam j_star (u, t))) (Set.Ico (-1 : ℝ) 0) := by
      intro u hu
      have hMaps1 : Set.MapsTo (fun t : ℝ => (u, t)) (Set.Ico (-1 : ℝ) 0)
          ((S_fam j_star).carrier ×ˢ Set.Icc (-1 : ℝ) 1) :=
        fun t ht => ⟨hu, ht.1, le_trans (le_of_lt ht.2) zero_le_one⟩
      have hCont1 : ContinuousOn (fun t : ℝ => bic_fam j_star (u, t)) (Set.Ico (-1 : ℝ) 0) :=
        (hSph_fam j_star).2.2.1.comp (continuous_const.prodMk continuous_id).continuousOn hMaps1
      exact hCont_Φ₁.comp hCont1 (fun t ht => ((hSph_fam j_star).2.2.2.2.1 (hMaps1 ht)).1)
    have hFu_sub : ∀ u ∈ (S_fam j_star).carrier,
        (fun t : ℝ => Φ₁ (bic_fam j_star (u, t))) '' Set.Ico (-1 : ℝ) 0 ⊆ V_in ∪ V_out := by
      rintro u hu _ ⟨t, ht, rfl⟩
      exact hNot_on_Sigma u hu t ⟨ht.1, le_trans (le_of_lt ht.2) zero_le_one⟩ (ne_of_lt ht.2)
    rcases hSide_dich with ⟨hIn_int, hOut_ext⟩ | ⟨hOut_int, hIn_ext⟩
    · left
      intro u hu s hs
      refine ⟨?_, ?_⟩
      · obtain ⟨hx_sup, _, he_eq⟩ := he_eval_us j_star hu s (by linarith [hs.1])
        have hx_mem : (1 + s / 4) • β_inv_fam j_star u ∈ closedCube3 (5 / 4) \ closedCube3 1 := by
          rw [Set.mem_diff, hClosedCube_iff_sup, hClosedCube_iff_sup, hx_sup, not_le]
          exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
        rw [← he_eq]
        exact hOut_ext _ hx_mem
      · obtain ⟨hx_sup, _, he_eq⟩ := he_eval_us j_star hu (-1 / 2) (by norm_num)
        have hx_mem : (1 + (-1 / 2 : ℝ) / 4) • β_inv_fam j_star u ∈
            openCube3 1 \ closedCube3 (3 / 4) := by
          rw [Set.mem_diff, hOpenCube_iff_sup, hClosedCube_iff_sup, hx_sup, not_le]
          exact ⟨by norm_num, by norm_num⟩
        have hHalf_in : Φ₁ (bic_fam j_star (u, -1 / 2)) ∈ V_in := by
          rw [← he_eq]; exact hIn_int _ hx_mem
        have hImg_pre : IsPreconnected
            ((fun t : ℝ => Φ₁ (bic_fam j_star (u, t))) '' Set.Ico (-1 : ℝ) 0) :=
          hJ_pre.image _ (hFu_cont u hu)
        have hSub_Vin := hImg_pre.subset_left_of_subset_union hOpen_Vin hOpen_Vout hDisj_V
          (hFu_sub u hu) ⟨_, ⟨-1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩, hHalf_in⟩
        exact hSub_Vin ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, rfl⟩
    · right
      intro u hu s hs
      refine ⟨?_, ?_⟩
      · obtain ⟨hx_sup, _, he_eq⟩ := he_eval_us j_star hu (-1 / 2) (by norm_num)
        have hx_mem : (1 + (-1 / 2 : ℝ) / 4) • β_inv_fam j_star u ∈
            openCube3 1 \ closedCube3 (3 / 4) := by
          rw [Set.mem_diff, hOpenCube_iff_sup, hClosedCube_iff_sup, hx_sup, not_le]
          exact ⟨by norm_num, by norm_num⟩
        have hHalf_out : Φ₁ (bic_fam j_star (u, -1 / 2)) ∈ V_out := by
          rw [← he_eq]; exact hIn_ext _ hx_mem
        have hImg_pre : IsPreconnected
            ((fun t : ℝ => Φ₁ (bic_fam j_star (u, t))) '' Set.Ico (-1 : ℝ) 0) :=
          hJ_pre.image _ (hFu_cont u hu)
        have hSub_Vout' := hImg_pre.subset_right_of_subset_union hOpen_Vin hOpen_Vout hDisj_V
          (hFu_sub u hu) ⟨_, ⟨-1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩, hHalf_out⟩
        exact hSub_Vout' ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, rfl⟩
      · obtain ⟨hx_sup, _, he_eq⟩ := he_eval_us j_star hu s (by linarith [hs.1])
        have hx_mem : (1 + s / 4) • β_inv_fam j_star u ∈ closedCube3 (5 / 4) \ closedCube3 1 := by
          rw [Set.mem_diff, hClosedCube_iff_sup, hClosedCube_iff_sup, hx_sup, not_le]
          exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
        rw [← he_eq]
        exact hOut_int _ hx_mem

  obtain ⟨M_ext, ι_ext, ι_bdry, hInj_ext, hInj_bdry, hComp_bdry, hMan_Mext,
      hCarr_Mext, hBdry_Mext, ⟨Q_ext, t_ext, ψ_ext, φ_ext, hQ_ext, ht_ext, hBuf_Mext⟩⟩ :=
    hExtract_M j_star V_in V_out hOpen_Vin hOpen_Vout hDisj_V
      hCompl_Sigma hPunc_in_Ein hSub_Vout hCollar_sides

  obtain ⟨hc_β1, hc_β2, hm_β1, hm_β2, hl_β, hr_β, hpa_cone, hpa_tri⟩ := hβ_props j_star

  obtain ⟨W₁₁, ι_M, ψ_cap, φ_cap, φ_buf₁₁,
      hInj_M, hMan_W11, hBdry_W11, hBuf_W11,
      hCont_ψcap, hCont_φcap, hMaps_φcap, hLeft_cap, hRight_cap,
      hψcap_bdry, hCarr_W11, hInter_W11, _⟩ :=
    f2_acyclic_comb_2sphere_pl_bicollar_and_cap.2 M_ext Q_ext t_ext ψ_ext φ_ext A_t0
      (S_fam j_star) ι_bdry (β_fam j_star) (β_inv_fam j_star)
      hMan_Mext hBuf_Mext (hSph_fam j_star).1 hInj_bdry hBdry_Mext
      hc_β1 hc_β2 hm_β1 hm_β2 hl_β hr_β hpa_cone hpa_tri

  let Q_buf₁₁ := Q_ext.map (pbtcMapTet ι_M)
  let t₀₁₁ := pbtcMapTet ι_M t_ext
  let ψ_buf₁₁ := pbtcPushLinear ι_M ∘ ψ_ext
  let C_cap : Set (Fin W₁₁.n → ℝ) := ψ_cap '' closedCube3 1
  let M_in_W11 : Set (Fin W₁₁.n → ℝ) := pbtcPushLinear ι_M '' M_ext.carrier

  let Y₁ : Set Torus3 := Φ₁ '' K₁.carrier
  let Φ₁_inv : Torus3 → (Fin K₁.n → ℝ) := fun p =>
    if hp : p ∈ Y₁ then Classical.choose hp else 0
  have hΦ₁inv_spec : ∀ p ∈ Y₁, Φ₁_inv p ∈ K₁.carrier ∧ Φ₁ (Φ₁_inv p) = p := by
    intro p hp
    dsimp only [Φ₁_inv]
    rw [dif_pos hp]
    exact Classical.choose_spec hp
  have hΦ₁inv_left : ∀ w ∈ K₁.carrier, Φ₁_inv (Φ₁ w) = w := by
    intro w hw
    have hp : Φ₁ w ∈ Y₁ := ⟨w, hw, rfl⟩
    obtain ⟨hm, heq⟩ := hΦ₁inv_spec (Φ₁ w) hp
    exact hInj_Φ₁ hm hw heq
  have hCont_Φ₁inv : ContinuousOn Φ₁_inv Y₁ := by
    rw [continuousOn_iff_isClosed]
    intro t ht
    refine ⟨Φ₁ '' (K₁.carrier ∩ t),
      (((hComp_man K₁).inter_right ht).image_of_continuousOn
        (hCont_Φ₁.mono Set.inter_subset_left)).isClosed, ?_⟩
    ext p
    constructor
    · rintro ⟨hp_pre, hp_Y⟩
      obtain ⟨hm, heq⟩ := hΦ₁inv_spec p hp_Y
      exact ⟨⟨Φ₁_inv p, ⟨hm, hp_pre⟩, heq⟩, hp_Y⟩
    · rintro ⟨⟨w, ⟨hw_K, hw_t⟩, rfl⟩, hp_Y⟩
      refine ⟨?_, hp_Y⟩
      change Φ₁_inv (Φ₁ w) ∈ t
      rwa [hΦ₁inv_left w hw_K]

  have hVinc_sub_Y1 : V_inᶜ ⊆ Y₁ := by
    intro p hp
    have hp_np16 : p ∉ punctureBox3 (1 / 16) := fun h16 => hp (hPunc_in_Ein h16)
    have hp_nop16 : p ∈ (pbtcOpenPuncture3 (1 / 16))ᶜ :=
      fun hop => hp_np16 (hOpenPunc_sub_Punc (1 / 16) hop)
    have hp0 : p ∈ Φ₀ '' K₀.carrier := Set.image_mono Set.diff_subset (hCover_Φ₀ hp_nop16)
    rwa [← hImg_Φ₁] at hp0

  have hVinc_maps_Mext : ∀ p ∈ V_inᶜ, Φ₁_inv p ∈ pbtcPushLinear ι_ext '' M_ext.carrier := by
    intro p hp
    obtain ⟨hm, heq⟩ := hΦ₁inv_spec p (hVinc_sub_Y1 hp)
    rw [hCarr_Mext]
    refine ⟨hm, ?_⟩
    change Φ₁ (Φ₁_inv p) ∈ V_inᶜ
    rwa [heq]

  let Φ₁₁_cap : (Fin W₁₁.n → ℝ) → Torus3 := fun w => B_homeo (φ_cap w)
  let Φ₁₁_ext : (Fin W₁₁.n → ℝ) → Torus3 := fun w =>
    Φ₁ (pbtcPushLinear ι_ext (pbtcPull ι_M w))
  let Φ₁₁ : (Fin W₁₁.n → ℝ) → Torus3 := fun w =>
    if w ∈ C_cap then Φ₁₁_cap w else Φ₁₁_ext w

  let Φ₁₁_inv_cap : Torus3 → (Fin W₁₁.n → ℝ) := fun p => ψ_cap (B_homeo_inv p)
  let Φ₁₁_inv_ext : Torus3 → (Fin W₁₁.n → ℝ) := fun p =>
    pbtcPushLinear ι_M (pbtcPull ι_ext (Φ₁_inv p))
  let Φ₁₁_inv : Torus3 → (Fin W₁₁.n → ℝ) := fun p =>
    if p ∈ E_in then Φ₁₁_inv_cap p else Φ₁₁_inv_ext p

  have hComp_bdry_fn : ι_ext ∘ ι_bdry = ι_fam j_star := funext hComp_bdry

  have hΦ11_agree_on_M : ∀ w ∈ M_in_W11, Φ₁₁ w = Φ₁₁_ext w := by
    intro w hw
    dsimp only [Φ₁₁]
    by_cases hc : w ∈ C_cap
    · rw [if_pos hc]
      have hw_inter : w ∈ ψ_cap '' (closedCube3 1 \ openCube3 1) := by
        rw [← hInter_W11]; exact ⟨hw, hc⟩
      rcases hw_inter with ⟨x, hx, rfl⟩
      dsimp only [Φ₁₁_cap, Φ₁₁_ext]
      rw [hLeft_cap x hx.1, hB_bdry1 x hx, he_bdry1_eval j_star hx,
        hψcap_bdry x hx, hPull_push ι_M hInj_M, hPush_comp, hComp_bdry_fn]
    · exact if_neg hc

  have hCl_M11 : IsClosed M_in_W11 :=
    ((hComp_man M_ext).image (hCont_push ι_M)).isClosed
  have hCl_Ccap : IsClosed C_cap :=
    ((hCompactCube 1).image_of_continuousOn hCont_ψcap).isClosed

  have hCont_Φ11 : ContinuousOn Φ₁₁ W₁₁.carrier := by
    rw [hCarr_W11]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hCl_M11 hCl_Ccap
    · have hMaps_ext : Set.MapsTo (fun w => pbtcPushLinear ι_ext (pbtcPull ι_M w))
          M_in_W11 K₁.carrier := by
        rintro _ ⟨z, hz, rfl⟩
        dsimp only
        rw [hPull_push ι_M hInj_M z]
        have hmem : pbtcPushLinear ι_ext z ∈ pbtcPushLinear ι_ext '' M_ext.carrier := ⟨z, hz, rfl⟩
        rw [hCarr_Mext] at hmem
        exact hmem.1
      have hCont_ext : ContinuousOn Φ₁₁_ext M_in_W11 :=
        hCont_Φ₁.comp (((hCont_push ι_ext).comp (hCont_pull ι_M)).continuousOn) hMaps_ext
      exact hCont_ext.congr hΦ11_agree_on_M
    · have hCont_cap : ContinuousOn Φ₁₁_cap C_cap := hCont_B.comp hCont_φcap hMaps_φcap
      exact hCont_cap.congr (fun w hw => if_pos hw)

  have hΦ11inv_agree_on_Vinc : ∀ p ∈ V_inᶜ, Φ₁₁_inv p = Φ₁₁_inv_ext p := by
    intro p hp
    dsimp only [Φ₁₁_inv]
    by_cases he : p ∈ E_in
    · rw [if_pos he]
      have hp_bdry : p ∈ e_fam j_star '' (closedCube3 1 \ openCube3 1) := by
        rw [← hEin_bdry]; exact ⟨he, hp⟩
      rcases hp_bdry with ⟨x, hx, rfl⟩
      have hBx : B_homeo x = e_fam j_star x := hB_bdry1 x hx
      have hBinv_p : B_homeo_inv (e_fam j_star x) = x := by
        rw [← hBx]; exact hLeft_B x hx.1
      let z₀ : Fin M_ext.n → ℝ := pbtcPushLinear ι_bdry (β_fam j_star x)
      have hz₀_M : z₀ ∈ M_ext.carrier := by
        apply hBdry_sub_carr M_ext
        rw [← hBdry_Mext]
        exact ⟨β_fam j_star x, hm_β1 hx, rfl⟩
      have hPush_z₀ : pbtcPushLinear ι_ext z₀ =
          pbtcPushLinear (ι_fam j_star) (β_fam j_star x) := by
        dsimp only [z₀]; rw [hPush_comp, hComp_bdry_fn]
      have hz₀_K1 : pbtcPushLinear ι_ext z₀ ∈ K₁.carrier := by
        have hmem : pbtcPushLinear ι_ext z₀ ∈ pbtcPushLinear ι_ext '' M_ext.carrier :=
          ⟨z₀, hz₀_M, rfl⟩
        rw [hCarr_Mext] at hmem
        exact hmem.1
      have he_eq_z₀ : e_fam j_star x = Φ₁ (pbtcPushLinear ι_ext z₀) := by
        rw [he_bdry1_eval j_star hx, hPush_z₀]
      dsimp only [Φ₁₁_inv_cap, Φ₁₁_inv_ext]
      rw [hBinv_p, hψcap_bdry x hx, he_eq_z₀, hΦ₁inv_left _ hz₀_K1,
        hPull_push ι_ext hInj_ext z₀]
    · exact if_neg he

  have hCont_Φ11inv : Continuous Φ₁₁_inv := by
    rw [← continuousOn_univ]
    have hUnivEq : (Set.univ : Set Torus3) = V_inᶜ ∪ E_in := by
      ext p
      simp only [Set.mem_univ, Set.mem_union, Set.mem_compl_iff, true_iff]
      by_cases he : p ∈ E_in
      · exact Or.inr he
      · exact Or.inl (fun hin => he (interior_subset hin))
    rw [hUnivEq]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      hOpen_Vin.isClosed_compl hComp_Ein.isClosed
    · have hCont_ext : ContinuousOn Φ₁₁_inv_ext V_inᶜ :=
        ((hCont_push ι_M).comp (hCont_pull ι_ext)).comp_continuousOn
          (hCont_Φ₁inv.mono hVinc_sub_Y1)
      exact hCont_ext.congr hΦ11inv_agree_on_Vinc
    · have hCont_cap : ContinuousOn Φ₁₁_inv_cap E_in :=
        hCont_ψcap.comp hCont_Binv hMaps_Binv
      exact hCont_cap.congr (fun p hp => if_pos hp)

  have hMaps_Φ11inv : Set.MapsTo Φ₁₁_inv Set.univ W₁₁.carrier := by
    intro p _
    rw [hCarr_W11]
    by_cases he : p ∈ E_in
    · right
      dsimp only [Φ₁₁_inv]
      rw [if_pos he]
      exact ⟨B_homeo_inv p, hMaps_Binv he, rfl⟩
    · left
      have hp_v : p ∈ V_inᶜ := fun hin => he (interior_subset hin)
      rw [hΦ11inv_agree_on_Vinc p hp_v]
      rcases hVinc_maps_Mext p hp_v with ⟨z, hz, hzeq⟩
      dsimp only [Φ₁₁_inv_ext]
      rw [← hzeq, hPull_push ι_ext hInj_ext z]
      exact ⟨z, hz, rfl⟩

  have hLeft_Φ11 : ∀ w ∈ W₁₁.carrier, Φ₁₁_inv (Φ₁₁ w) = w := by
    intro w hw
    rw [hCarr_W11] at hw
    rcases hw with ⟨z, hz, rfl⟩ | hw_cap
    · rw [hΦ11_agree_on_M _ ⟨z, hz, rfl⟩]
      dsimp only [Φ₁₁_ext]
      rw [hPull_push ι_M hInj_M z]
      have hmem : pbtcPushLinear ι_ext z ∈ pbtcPushLinear ι_ext '' M_ext.carrier := ⟨z, hz, rfl⟩
      rw [hCarr_Mext] at hmem
      rcases hmem with ⟨hu_K1, hp_Vinc⟩
      rw [hΦ11inv_agree_on_Vinc _ hp_Vinc]
      dsimp only [Φ₁₁_inv_ext]
      rw [hΦ₁inv_left _ hu_K1, hPull_push ι_ext hInj_ext z]
    · have hΦw : Φ₁₁ w = B_homeo (φ_cap w) := if_pos hw_cap
      have hBw_in : B_homeo (φ_cap w) ∈ E_in := hMaps_B (hMaps_φcap hw_cap)
      rw [hΦw]
      dsimp only [Φ₁₁_inv]
      rw [if_pos hBw_in]
      dsimp only [Φ₁₁_inv_cap]
      rw [hLeft_B _ (hMaps_φcap hw_cap), hRight_cap w hw_cap]

  have hRight_Φ11 : ∀ p : Torus3, Φ₁₁ (Φ₁₁_inv p) = p := by
    intro p
    by_cases he : p ∈ E_in
    · have hinv : Φ₁₁_inv p = ψ_cap (B_homeo_inv p) := if_pos he
      have hcap : ψ_cap (B_homeo_inv p) ∈ C_cap := ⟨B_homeo_inv p, hMaps_Binv he, rfl⟩
      rw [hinv]
      dsimp only [Φ₁₁]
      rw [if_pos hcap]
      dsimp only [Φ₁₁_cap]
      rw [hLeft_cap _ (hMaps_Binv he), hRight_B p he]
    · have hp_v : p ∈ V_inᶜ := fun hin => he (interior_subset hin)
      rw [hΦ11inv_agree_on_Vinc p hp_v]
      rcases hVinc_maps_Mext p hp_v with ⟨z, hz, hzeq⟩
      have hinv_z : Φ₁₁_inv_ext p = pbtcPushLinear ι_M z := by
        dsimp only [Φ₁₁_inv_ext]
        rw [← hzeq, hPull_push ι_ext hInj_ext z]
      rw [hinv_z, hΦ11_agree_on_M _ ⟨z, hz, rfl⟩]
      dsimp only [Φ₁₁_ext]
      rw [hPull_push ι_M hInj_M z, hzeq, (hΦ₁inv_spec p (hVinc_sub_Y1 hp_v)).2]

  have hPreconn_W11 : IsPreconnected W₁₁.carrier := by
    have hImgEq : Φ₁₁_inv '' (Set.univ : Set Torus3) = W₁₁.carrier := by
      ext w
      constructor
      · rintro ⟨p, hp, rfl⟩; exact hMaps_Φ11inv hp
      · intro hw; exact ⟨Φ₁₁ w, Set.mem_univ _, hLeft_Φ11 w hw⟩
    rw [← hImgEq]
    exact hPreconn_Torus3.image Φ₁₁_inv hCont_Φ11inv.continuousOn

  have hΦ11_eval_t0 : ∀ lam : Fin 4 → ℝ,
      (∀ j, 0 ≤ lam j) → (∑ j, lam j = 1) →
      Φ₁₁ (zhTetBaryComb W₁₁.n t₀₁₁ lam) = Φ₀ (zhTetBaryComb K₀.n t₀₀ lam) := by
    intro lam hnn hsum
    have ht_ext_mem : t_ext ∈ M_ext.tets := hBuf_Mext.1 t_ext hBuf_Mext.2.1
    have hbary_M : zhTetBaryComb M_ext.n t_ext lam ∈ M_ext.carrier :=
      ⟨t_ext, ht_ext_mem, hBary_mem M_ext.n t_ext lam hnn hsum⟩
    have hbary_push : zhTetBaryComb W₁₁.n t₀₁₁ lam =
        pbtcPushLinear ι_M (zhTetBaryComb M_ext.n t_ext lam) :=
      (hPush_bary ι_M t_ext lam).symm
    rw [hbary_push, hΦ11_agree_on_M _ ⟨_, hbary_M, rfl⟩]
    dsimp only [Φ₁₁_ext]
    rw [hPull_push ι_M hInj_M, hPush_bary ι_ext t_ext lam, ht_ext]
    dsimp only [t₀₁, Φ₁, Function.comp_apply]
    rw [← hPush_bary ι₀ t₀₀ lam, hπ₁_push]

  obtain ⟨hQ11_sub, ht011_mem, _, hPA_ψ11, hCont_φ11, hMaps_ψ11, hMaps_φ11,
      hLeft_buf11, hRight_buf11, hInter_buf11, hInj_At0, hAt0_sub, hAt0_eq⟩ := hBuf_W11

  refine ⟨W₁₁, Q_buf₁₁, t₀₁₁, ψ_buf₁₁, φ_buf₁₁, A_t0, w_t0, Φ₁₁, Φ₁₁_inv,
    hMan_W11, hBdry_W11, hPreconn_W11, hQ11_sub, ht011_mem,
    hPA_ψ11, hCont_φ11, hMaps_ψ11, hMaps_φ11, hLeft_buf11, hRight_buf11, hInter_buf11,
    hInj_At0, hAt0_sub, hAt0_eq,
    hCont_Φ11, hCont_Φ11inv, hMaps_Φ11inv, hLeft_Φ11, hRight_Φ11,
    hw_bary, ?_, ?_⟩
  · rw [hΦ11_eval_t0 (fun _ => 1 / 4) (fun _ => by norm_num) (by rw [Fin.sum_univ_four]; norm_num)]
    exact hΦ₀_bary
  · intro lam hnn hsum
    rw [hΦ11_eval_t0 lam hnn hsum]
    exact hΦ₀_t0 lam hnn hsum

