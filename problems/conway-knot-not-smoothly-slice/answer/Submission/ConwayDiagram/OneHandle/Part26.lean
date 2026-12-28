import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.OneHandle.Part24
import Submission.ConwayDiagram.OneHandle.Part25

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem connelly_4d_blister_single_step_push (M O_sup T : Set R3) (Φ_prev : R3 → ℝ) (ch : AnnBdryChart4D)
    (hComp_M : IsCompact M)
    (hComp_T : IsCompact T)
    (hT_bdry : T ⊆ M \ interior M)
    (hValid : ValidAnnBdryChart4D M O_sup T ch)
    (hPA_Φ : IsLatticePA4 (fun q => Φ_prev q.1))
    (hBound_Φ : ∀ y : R3, 0 ≤ Φ_prev y ∧ Φ_prev y ≤ 1 / 2) :
    let Φ_next : R3 → ℝ := fun y => max (Φ_prev y) (ch.hat y)
    ∃ G_step G_step_inv : R3 × ℝ → R3 × ℝ,
      IsLatticePA4Vec G_step ∧
      IsLatticePA4Vec G_step_inv ∧
      Set.BijOn G_step (annBlister4 M T Φ_prev) (annBlister4 M T Φ_next) ∧
      (∀ q ∈ annBlister4 M T Φ_prev, G_step_inv (G_step q) = q) ∧
      (∀ q ∈ annBlister4 M T Φ_next, G_step (G_step_inv q) = q) ∧
      (∀ q : R3 × ℝ, q.1 ∉ O_sup → G_step q = q ∧ G_step_inv q = q) ∧
      (∀ b ∈ T, G_step (b, Φ_prev b) = (b, Φ_next b)) :=
by
  classical
  intro Φ_next
  have fin3_cases : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ i : Fin 3, P i := by
    intro P h0 h1 h2 i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have r3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    exact PiLp.ext (fin3_cases h0 h1 h2)
  have mkR3_0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := by
    intro a b c; simp [BraidClosure.mkR3]
  have mkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := by
    intro a b c; simp [BraidClosure.mkR3]
  have mkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  
  have hPA4_const : ∀ c : ℝ, IsLatticePA4 (fun _ => c) := by
    intro c
    have hEq : (fun _ : R3 × ℝ => c) = (fun q : R3 × ℝ => inner ℝ (0 : R3) q.1 + 0 * q.2 + c) := by
      funext q; simp
    rw [hEq]
    exact IsLatticePA4.aff 0 0 c
  have hPA4_coord3 : ∀ i : Fin 3, IsLatticePA4 (fun q : R3 × ℝ => q.1 i) := by
    intro i
    let e_i : R3 := BraidClosure.mkR3
      (if i.val = 0 then 1 else 0)
      (if i.val = 1 then 1 else 0)
      (if i.val = 2 then 1 else 0)
    have hEq : (fun q : R3 × ℝ => q.1 i) =
        (fun q : R3 × ℝ => inner ℝ e_i q.1 + 0 * q.2 + 0) := by
      funext q
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      fin_cases i <;> simp [e_i, BraidClosure.mkR3]
    rw [hEq]
    exact IsLatticePA4.aff e_i 0 0
  have hPA4_coord4 : IsLatticePA4 (fun q : R3 × ℝ => q.2) := by
    have hEq : (fun q : R3 × ℝ => q.2) =
        (fun q : R3 × ℝ => inner ℝ (0 : R3) q.1 + 1 * q.2 + 0) := by
      funext q; simp
    rw [hEq]
    exact IsLatticePA4.aff 0 1 0
  have hPA4_neg : ∀ {f : R3 × ℝ → ℝ}, IsLatticePA4 f → IsLatticePA4 (fun q => -f q) := by
    intro f hf
    simpa only [neg_one_mul] using IsLatticePA4.smul (-1) hf
  have hPA4_abs : ∀ {f : R3 × ℝ → ℝ}, IsLatticePA4 f → IsLatticePA4 (fun q => |f q|) := by
    intro f hf
    have hEq : (fun q : R3 × ℝ => |f q|) = (fun q : R3 × ℝ => max (f q) (-f q)) := by
      funext q; exact abs_eq_max_neg
    rw [hEq]
    exact IsLatticePA4.max hf (hPA4_neg hf)
  have hPA4_cont : ∀ (g : R3 × ℝ → ℝ), IsLatticePA4 g → Continuous g := by
    intro g hg
    induction hg with
    | aff w a c =>
      exact ((continuous_const.inner continuous_fst).add
        (continuous_const.mul continuous_snd)).add continuous_const
    | smul r _ ih => exact continuous_const.mul ih
    | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
    | sub _ _ ih₁ ih₂ => exact ih₁.sub ih₂
    | max _ _ ih₁ ih₂ => exact ih₁.max ih₂
    | min _ _ ih₁ ih₂ => exact ih₁.min ih₂
  have hPA4_vec_cont : ∀ {H : R3 × ℝ → R3 × ℝ}, IsLatticePA4Vec H → Continuous H := by
    intro H hH
    have hEq : H = fun q => (WithLp.toLp 2 (fun i : Fin 3 => (H q).1 i), (H q).2) := by
      funext q
      exact Prod.ext (PiLp.ext fun _ => rfl) rfl
    rw [hEq]
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (continuous_pi fun i => hPA4_cont _ (hH.1 i))).prodMk (hPA4_cont _ hH.2)
  have hPA4_comp : ∀ {F : R3 × ℝ → R3 × ℝ} {g : R3 × ℝ → ℝ},
      IsLatticePA4Vec F → IsLatticePA4 g → IsLatticePA4 (fun q => g (F q)) := by
    intro F g hF hg
    induction hg with
    | aff w a c =>
      have hEq : (fun q : R3 × ℝ => inner ℝ w (F q).1 + a * (F q).2 + c) =
          (fun q : R3 × ℝ =>
            (((w 0 * (F q).1 0 + w 1 * (F q).1 1) + w 2 * (F q).1 2) + a * (F q).2) + c) := by
        funext q
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        change (((F q).1 0 * w 0 + (F q).1 1 * w 1 + (F q).1 2 * w 2) + a * (F q).2 + c) = _
        ring
      rw [hEq]
      exact IsLatticePA4.add
        (IsLatticePA4.add
          (IsLatticePA4.add
            (IsLatticePA4.add
              (IsLatticePA4.smul (w 0) (hF.1 0))
              (IsLatticePA4.smul (w 1) (hF.1 1)))
            (IsLatticePA4.smul (w 2) (hF.1 2)))
          (IsLatticePA4.smul a hF.2))
        (hPA4_const c)
    | smul r _ ih => exact IsLatticePA4.smul r ih
    | add _ _ ih₁ ih₂ => exact IsLatticePA4.add ih₁ ih₂
    | sub _ _ ih₁ ih₂ => exact IsLatticePA4.sub ih₁ ih₂
    | max _ _ ih₁ ih₂ => exact IsLatticePA4.max ih₁ ih₂
    | min _ _ ih₁ ih₂ => exact IsLatticePA4.min ih₁ ih₂
  have hPA4_comp_vec : ∀ {F G : R3 × ℝ → R3 × ℝ},
      IsLatticePA4Vec F → IsLatticePA4Vec G → IsLatticePA4Vec (fun q => G (F q)) := by
    intro F G hF hG
    exact ⟨fun i => hPA4_comp (F := F) hF (hG.1 i), hPA4_comp (F := F) hF hG.2⟩
  have hPA4_mkR3 : ∀ {f₀ f₁ f₂ f₃ : R3 × ℝ → ℝ},
      IsLatticePA4 f₀ → IsLatticePA4 f₁ → IsLatticePA4 f₂ → IsLatticePA4 f₃ →
      IsLatticePA4Vec (fun q => (BraidClosure.mkR3 (f₀ q) (f₁ q) (f₂ q), f₃ q)) := by
    intro f₀ f₁ f₂ f₃ h₀ h₁ h₂ h₃
    refine ⟨fin3_cases ?_ ?_ ?_, h₃⟩
    · simpa only [mkR3_0] using h₀
    · simpa only [mkR3_1] using h₁
    · simpa only [mkR3_2] using h₂

  
  let U : Set R3 := {y : R3 | ∀ i : Fin 3, |y i - ch.y₀ i| ≤ ch.ρ}
  let V : Set R3 := {y : R3 | ∀ i : Fin 3, |y i - ch.y₀ i| < ch.ρ}
  let colBox : Set R3 := {z : R3 | |z 0| ≤ 1 ∧ |z 1| ≤ 1 ∧ -1 ≤ z 2 ∧ z 2 ≤ 1 / 2}
  let colOpen : Set R3 := {z : R3 | |z 0| < 1 ∧ |z 1| < 1 ∧ -1 < z 2 ∧ z 2 ≤ 1 / 2}
  let K_act_dom : Set R3 := {z : R3 | |z 0| ≤ 3 / 4 ∧ |z 1| ≤ 3 / 4 ∧ -1 / 2 ≤ z 2 ∧ z 2 ≤ 1 / 2}
  let M_hat : Set (R3 × ℝ) := (M ×ˢ {(0 : ℝ)}) ∪ {q : R3 × ℝ | q.1 ∈ T ∧ 0 ≤ q.2 ∧ q.2 ≤ 1 / 2}
  obtain ⟨hρ_pos, hU_sub, hPL_φ, hφ0, hφ_open, hUM_eq, hφ_intM, hφ_eqT,
    hPA4_φ, hPA4_φinv, hPA4_hat, hBound_hat, hZero_hat, hSupp_hat⟩ := hValid
  obtain ⟨_, _, hMaps_φ, _, hLeft_φ, hRight_φ⟩ := hPL_φ
  have hT_sub_M : T ⊆ M := fun _ hy => (hT_bdry hy).1
  have hV_sub_U : V ⊆ U := fun _ hy i => le_of_lt (hy i)
  have hOpen_sub_Closed : openCube3 1 ⊆ closedCube3 1 := fun _ hx i => le_of_lt (hx i)
  have hBound_Φnext : ∀ y : R3, 0 ≤ Φ_next y ∧ Φ_next y ≤ 1 / 2 :=
    fun y => ⟨le_trans (hBound_Φ y).1 (le_max_left _ _), max_le (hBound_Φ y).2 (hBound_hat y).2⟩
  have hLe_Φ : ∀ y : R3, Φ_prev y ≤ Φ_next y := fun _ => le_max_left _ _
  have hInj_φ : Set.InjOn ch.φ_ext (closedCube3 1) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    calc x₁ = ch.φ_inv_ext (ch.φ_ext x₁) := (hLeft_φ x₁ hx₁).symm
      _ = ch.φ_inv_ext (ch.φ_ext x₂) := by rw [hEq]
      _ = x₂ := hLeft_φ x₂ hx₂
  have hMaps_φinv_V : ∀ y ∈ V, ch.φ_inv_ext y ∈ openCube3 1 ∧ ch.φ_ext (ch.φ_inv_ext y) = y := by
    intro y hy
    have hy' : y ∈ ch.φ_ext '' openCube3 1 := by rwa [hφ_open]
    rcases hy' with ⟨x₀, hx₀_open, rfl⟩
    have hInv : ch.φ_inv_ext (ch.φ_ext x₀) = x₀ := hLeft_φ x₀ (hOpen_sub_Closed hx₀_open)
    rw [hInv]
    exact ⟨hx₀_open, rfl⟩
  have hVM_nonneg : ∀ y ∈ V, y ∈ M → 0 ≤ ch.φ_inv_ext y 2 := by
    intro y hyV hyM
    obtain ⟨hx_open, hx_eq⟩ := hMaps_φinv_V y hyV
    have hy_UM : y ∈ U ∩ M := ⟨hV_sub_U hyV, hyM⟩
    rw [hUM_eq] at hy_UM
    rcases hy_UM with ⟨w, ⟨hw_cube, hw2_nn⟩, hw_eq⟩
    have hx_eq_w : ch.φ_inv_ext y = w :=
      hInj_φ (hOpen_sub_Closed hx_open) hw_cube (hx_eq.trans hw_eq.symm)
    rwa [hx_eq_w]
  have hVT_zero : ∀ y ∈ V, y ∈ T → ch.φ_inv_ext y 2 = 0 := by
    intro y hyV hyT
    have hy_bdry := hT_bdry hyT
    have hnn : 0 ≤ ch.φ_inv_ext y 2 := hVM_nonneg y hyV hy_bdry.1
    have hn_pos : ¬ 0 < ch.φ_inv_ext y 2 := by
      intro hpos
      obtain ⟨hx_open, hx_eq⟩ := hMaps_φinv_V y hyV
      have hInt : ch.φ_ext (ch.φ_inv_ext y) ∈ interior M := hφ_intM (ch.φ_inv_ext y) hx_open hpos
      rw [hx_eq] at hInt
      exact hy_bdry.2 hInt
    exact le_antisymm (not_lt.mp hn_pos) hnn
  have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
    intro B
    have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hComp_Cube1 : IsCompact (closedCube3 1) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) (hClosedCube 1) ?_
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
    have hsq0 := hsq 0
    have hsq1 := hsq 1
    have hsq2 := hsq 2
    have hnorm_nn : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith
  have hComp_Cube34 : IsCompact (closedCube3 (3 / 4)) := by
    refine IsCompact.of_isClosed_subset hComp_Cube1 (hClosedCube (3 / 4)) ?_
    intro x hx i
    exact le_trans (hx i) (by norm_num)
  have h0_Cube34 : (0 : R3) ∈ closedCube3 (3 / 4) := by
    intro i; simp; norm_num
  have hClosed_Kdom : IsClosed K_act_dom := by
    change IsClosed ({z : R3 | |z 0| ≤ 3 / 4} ∩ ({z : R3 | |z 1| ≤ 3 / 4} ∩
      ({z : R3 | -1 / 2 ≤ z 2} ∩ {z : R3 | z 2 ≤ 1 / 2})))
    exact (isClosed_le (hCont_coord 0).abs continuous_const).inter
      ((isClosed_le (hCont_coord 1).abs continuous_const).inter
        ((isClosed_le continuous_const (hCont_coord 2)).inter
          (isClosed_le (hCont_coord 2) continuous_const)))
  have hComp_Kdom : IsCompact K_act_dom := by
    refine IsCompact.of_isClosed_subset hComp_Cube1 hClosed_Kdom ?_
    rintro z ⟨hz0, hz1, hz2_lo, hz2_hi⟩
    refine fin3_cases ?_ ?_ ?_
    · linarith
    · linarith
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h0_Kdom : (0 : R3) ∈ K_act_dom := by
    simp [K_act_dom]; norm_num

  
  let proj_xy : R3 → R3 := fun z => BraidClosure.mkR3 (z 0) (z 1) 0
  let foldNeg : R3 → R3 := fun z => BraidClosure.mkR3 (z 0) (z 1) (max 0 (-z 2))
  let P : R3 → R3 × ℝ := fun z => (ch.φ_ext (foldNeg z), max 0 (z 2))
  let P_inv : R3 × ℝ → R3 := fun q =>
    BraidClosure.mkR3 (ch.φ_inv_ext q.1 0) (ch.φ_inv_ext q.1 1) (q.2 - ch.φ_inv_ext q.1 2)
  let foldNeg_4d : R3 × ℝ → R3 × ℝ := fun q => (foldNeg q.1, 0)
  have hPA4_foldNeg : IsLatticePA4Vec foldNeg_4d :=
    hPA4_mkR3 (hPA4_coord3 0) (hPA4_coord3 1)
      (IsLatticePA4.max (hPA4_const 0) (hPA4_neg (hPA4_coord3 2))) (hPA4_const 0)
  let P_4d : R3 × ℝ → R3 × ℝ := fun q => P q.1
  have hPA4_P4d : IsLatticePA4Vec P_4d :=
    ⟨fun i => hPA4_comp hPA4_foldNeg (hPA4_φ i),
      IsLatticePA4.max (hPA4_const 0) (hPA4_coord3 2)⟩
  let P_inv_4d : R3 × ℝ → R3 × ℝ := fun q => (P_inv q, 0)
  have hPA4_Pinv4d : IsLatticePA4Vec P_inv_4d :=
    hPA4_mkR3 (hPA4_φinv 0) (hPA4_φinv 1)
      (IsLatticePA4.sub hPA4_coord4 (hPA4_φinv 2)) (hPA4_const 0)
  have hCont_pair0 : Continuous (fun x : R3 => (x, (0 : ℝ))) :=
    continuous_id.prodMk continuous_const
  have hCont_P : Continuous P := by
    change Continuous (fun z : R3 => P_4d (z, 0))
    exact (hPA4_vec_cont hPA4_P4d).comp hCont_pair0
  have hCont_φ : Continuous ch.φ_ext := by
    have hEq : ch.φ_ext = fun x : R3 => WithLp.toLp 2 (fun i : Fin 3 => (fun q : R3 × ℝ => ch.φ_ext q.1 i) (x, 0)) := by
      funext x; exact PiLp.ext fun _ => rfl
    rw [hEq]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (continuous_pi fun i => (hPA4_cont _ (hPA4_φ i)).comp hCont_pair0)
  have hFold_box : ∀ z ∈ colBox, foldNeg z ∈ closedCube3 1 := by
    rintro z ⟨hz0, hz1, hz2_lo, _⟩
    refine fin3_cases ?_ ?_ ?_
    · simpa only [foldNeg, mkR3_0] using hz0
    · simpa only [foldNeg, mkR3_1] using hz1
    · simp only [foldNeg, mkR3_2]
      rw [abs_of_nonneg (le_max_left 0 (-z 2))]
      exact max_le (by norm_num) (by linarith)
  have hFold_open : ∀ z ∈ colOpen, foldNeg z ∈ openCube3 1 := by
    rintro z ⟨hz0, hz1, hz2_lo, _⟩
    refine fin3_cases ?_ ?_ ?_
    · simpa only [foldNeg, mkR3_0] using hz0
    · simpa only [foldNeg, mkR3_1] using hz1
    · simp only [foldNeg, mkR3_2]
      rw [abs_of_nonneg (le_max_left 0 (-z 2))]
      exact max_lt (by norm_num) (by linarith)
  have hFold_Kdom : ∀ z ∈ K_act_dom, foldNeg z ∈ closedCube3 (3 / 4) := by
    rintro z ⟨hz0, hz1, hz2_lo, _⟩
    refine fin3_cases ?_ ?_ ?_
    · simpa only [foldNeg, mkR3_0] using hz0
    · simpa only [foldNeg, mkR3_1] using hz1
    · simp only [foldNeg, mkR3_2]
      rw [abs_of_nonneg (le_max_left 0 (-z 2))]
      exact max_le (by norm_num) (by linarith)
  have hLeft_P : ∀ z ∈ colBox, P_inv (P z) = z := by
    intro z hz
    have hInv : ch.φ_inv_ext (ch.φ_ext (foldNeg z)) = foldNeg z :=
      hLeft_φ (foldNeg z) (hFold_box z hz)
    refine r3_ext ?_ ?_ ?_
    · simp only [P_inv, P, mkR3_0, hInv, foldNeg]
    · simp only [P_inv, P, mkR3_1, hInv, foldNeg]
    · simp only [P_inv, P, mkR3_2, hInv, foldNeg]
      rcases le_total 0 (z 2) with hnn | hnp
      · rw [max_eq_right hnn, max_eq_left (by linarith)]; ring
      · rw [max_eq_left hnp, max_eq_right (by linarith)]; ring
  have hRight_P_V : ∀ q ∈ M_hat, q.1 ∈ V → P_inv q ∈ colOpen ∧ P (P_inv q) = q := by
    intro q hq_Mhat hqV
    obtain ⟨hx_open, hx_eq⟩ := hMaps_φinv_V q.1 hqV
    let x : R3 := ch.φ_inv_ext q.1
    have hx0 : |x 0| < 1 := hx_open 0
    have hx1 : |x 1| < 1 := hx_open 1
    have hx2_abs : |x 2| < 1 := hx_open 2
    rcases hq_Mhat with ⟨hqM, hq0⟩ | ⟨hqT, hq_nn, hq_le⟩
    · have hq0' : q.2 = 0 := hq0
      have hx2_nn : 0 ≤ x 2 := hVM_nonneg q.1 hqV hqM
      have hx2_lt1 : x 2 < 1 := (abs_lt.mp hx2_abs).2
      have hCol : P_inv q ∈ colOpen := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa only [P_inv, mkR3_0] using hx0
        · simpa only [P_inv, mkR3_1] using hx1
        · simp only [P_inv, mkR3_2, hq0']; change -1 < 0 - x 2; linarith
        · simp only [P_inv, mkR3_2, hq0']; change 0 - x 2 ≤ 1 / 2; linarith
      have hFold_eq : foldNeg (P_inv q) = x := by
        refine r3_ext ?_ ?_ ?_
        · simp only [foldNeg, P_inv, mkR3_0]; rfl
        · simp only [foldNeg, P_inv, mkR3_1]; rfl
        · simp only [foldNeg, P_inv, mkR3_2, hq0']
          change max 0 (-(0 - x 2)) = x 2
          rw [show -(0 - x 2) = x 2 by ring, max_eq_right hx2_nn]
      refine ⟨hCol, Prod.ext ?_ ?_⟩
      · simp only [P, hFold_eq]; exact hx_eq
      · simp only [P, P_inv, mkR3_2, hq0']
        change max 0 (0 - x 2) = 0
        exact max_eq_left (by linarith)
    · have hx2_zero : x 2 = 0 := hVT_zero q.1 hqV hqT
      have hCol : P_inv q ∈ colOpen := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa only [P_inv, mkR3_0] using hx0
        · simpa only [P_inv, mkR3_1] using hx1
        · simp only [P_inv, mkR3_2]; change -1 < q.2 - x 2; linarith
        · simp only [P_inv, mkR3_2]; change q.2 - x 2 ≤ 1 / 2; linarith
      have hFold_eq : foldNeg (P_inv q) = x := by
        refine r3_ext ?_ ?_ ?_
        · simp only [foldNeg, P_inv, mkR3_0]; rfl
        · simp only [foldNeg, P_inv, mkR3_1]; rfl
        · simp only [foldNeg, P_inv, mkR3_2]
          change max 0 (-(q.2 - x 2)) = x 2
          rw [hx2_zero, sub_zero, max_eq_left (by linarith)]
      refine ⟨hCol, Prod.ext ?_ ?_⟩
      · simp only [P, hFold_eq]; exact hx_eq
      · simp only [P, P_inv, mkR3_2]
        change max 0 (q.2 - x 2) = q.2
        rw [hx2_zero, sub_zero, max_eq_right hq_nn]
  have hBlister_colOpen : ∀ (Φ : R3 → ℝ), (∀ y : R3, 0 ≤ Φ y ∧ Φ y ≤ 1 / 2) →
      ∀ z ∈ colOpen, P z ∈ annBlister4 M T Φ ↔ z 2 ≤ Φ (ch.φ_ext (proj_xy z)) := by
    intro Φ hΦ z hz
    rcases lt_or_ge 0 (z 2) with hz_pos | hz_le
    · have hFold_proj : foldNeg z = proj_xy z := by
        refine r3_ext ?_ ?_ ?_
        · simp only [foldNeg, proj_xy, mkR3_0]
        · simp only [foldNeg, proj_xy, mkR3_1]
        · simp only [foldNeg, proj_xy, mkR3_2]; exact max_eq_left (by linarith)
      have hProj_cube : proj_xy z ∈ closedCube3 1 := by
        refine fin3_cases ?_ ?_ ?_
        · simp only [proj_xy, mkR3_0]; exact le_of_lt hz.1
        · simp only [proj_xy, mkR3_1]; exact le_of_lt hz.2.1
        · simp only [proj_xy, mkR3_2]; norm_num
      have hbT : ch.φ_ext (proj_xy z) ∈ T := hφ_eqT (proj_xy z) hProj_cube (mkR3_2 _ _ _)
      have hPz : P z = (ch.φ_ext (proj_xy z), z 2) := by
        simp only [P, hFold_proj, max_eq_right (le_of_lt hz_pos)]
      rw [hPz]
      constructor
      · intro hMem
        rcases hMem with ⟨_, hZero⟩ | ⟨_, _, hle⟩
        · exfalso; have hz0 : z 2 = 0 := hZero; linarith
        · exact hle
      · intro hle
        exact Or.inr ⟨hbT, le_of_lt hz_pos, hle⟩
    · constructor
      · intro _
        exact le_trans hz_le (hΦ _).1
      · intro _
        have hFold_cube : foldNeg z ∈ closedCube3 1 := hOpen_sub_Closed (hFold_open z hz)
        have hFold_nn : 0 ≤ (foldNeg z) 2 := by
          simp only [foldNeg, mkR3_2]; exact le_max_left 0 (-z 2)
        have hy_UM : ch.φ_ext (foldNeg z) ∈ U ∩ M := by
          rw [hUM_eq]
          exact ⟨foldNeg z, ⟨hFold_cube, hFold_nn⟩, rfl⟩
        exact Or.inl ⟨hy_UM.2, show max 0 (z 2) = 0 from max_eq_left hz_le⟩

  
  let g_fwd : ℝ → ℝ → ℝ → ℝ := fun a b s => max s (2 * s + b - 2 * a)
  let g_inv : ℝ → ℝ → ℝ → ℝ := fun a b w => min w ((1 / 2) * (w - b + 2 * a))
  let clamp1 : ℝ → ℝ → ℝ := fun B δ => max (-B) (min δ B)
  have hShear_left : ∀ a b s : ℝ, g_inv a b (g_fwd a b s) = s := by
    intro a b s
    dsimp only [g_fwd, g_inv]
    rcases le_total s (2 * a - b) with hle | hge
    · rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    · rw [max_eq_right (by linarith), min_eq_right (by linarith)]; ring
  have hShear_right : ∀ a b w : ℝ, g_fwd a b (g_inv a b w) = w := by
    intro a b w
    dsimp only [g_fwd, g_inv]
    rcases le_total w (2 * a - b) with hle | hge
    · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
  have hShear_bounds : ∀ {a b s : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 / 2 →
      ((-1 / 2 ≤ s ∧ s ≤ a) ↔ (-1 / 2 ≤ g_fwd a b s ∧ g_fwd a b s ≤ b)) := by
    intro a b s ha hab hb
    constructor
    · rintro ⟨hs_lo, hs_hi⟩
      dsimp only [g_fwd]
      exact ⟨le_trans hs_lo (le_max_left _ _), max_le (le_trans hs_hi hab) (by linarith)⟩
    · rintro ⟨hw_lo, hw_hi⟩
      have hs_eq : s = g_inv a b (g_fwd a b s) := (hShear_left a b s).symm
      rw [hs_eq]
      dsimp only [g_inv]
      exact ⟨le_min hw_lo (by linarith), le_trans (min_le_right _ _) (by linarith)⟩
  have hShear_floor : ∀ {a b s : ℝ}, 0 ≤ a → b ≤ 1 / 2 → s ≤ -1 / 2 →
      g_fwd a b s = s ∧ g_inv a b s = s := by
    intro a b s ha hb hs
    exact ⟨max_eq_left (by linarith), min_eq_left (by linarith)⟩
  have hShear_eq_fix : ∀ {a s : ℝ}, s ≤ a → g_fwd a a s = s ∧ g_inv a a s = s := by
    intro a s hs
    exact ⟨max_eq_left (by linarith), min_eq_left (by linarith)⟩
  have hShear_at_ceil : ∀ {a b : ℝ}, a ≤ b → g_fwd a b a = b := by
    intro a b hab
    dsimp only [g_fwd]
    rw [show 2 * a + b - 2 * a = b by ring, max_eq_right hab]
  have hClamp_id : ∀ {B δ : ℝ}, -B ≤ δ → δ ≤ B → clamp1 B δ = δ := by
    intro B δ hlo hhi
    dsimp only [clamp1]
    rw [min_eq_left hhi, max_eq_right hlo]
  have hClamp_zero_B : ∀ δ : ℝ, clamp1 0 δ = 0 := by
    intro δ
    dsimp only [clamp1]
    rw [neg_zero]
    exact max_eq_left (min_le_right δ 0)
  have hClamp_zero_δ : ∀ {B : ℝ}, 0 ≤ B → clamp1 B 0 = 0 := by
    intro B hB
    dsimp only [clamp1]
    rw [min_eq_left hB, max_eq_right (by linarith)]

  
  let u₁ : R3 → ℝ := fun z => Φ_prev (ch.φ_ext (proj_xy z))
  let u₂ : R3 → ℝ := fun z => Φ_next (ch.φ_ext (proj_xy z))
  let G_tilde : R3 → R3 := fun z => BraidClosure.mkR3 (z 0) (z 1) (g_fwd (u₁ z) (u₂ z) (z 2))
  let G_tilde_inv : R3 → R3 := fun z => BraidClosure.mkR3 (z 0) (z 1) (g_inv (u₁ z) (u₂ z) (z 2))
  let F_raw : R3 × ℝ → R3 × ℝ := fun q => P (G_tilde (P_inv q))
  let F_inv_raw : R3 × ℝ → R3 × ℝ := fun q => P (G_tilde_inv (P_inv q))
  let proj_xy_4d : R3 × ℝ → R3 × ℝ := fun q => (proj_xy q.1, 0)
  have hPA4_proj_xy : IsLatticePA4Vec proj_xy_4d :=
    hPA4_mkR3 (hPA4_coord3 0) (hPA4_coord3 1) (hPA4_const 0) (hPA4_const 0)
  let φ_proj_4d : R3 × ℝ → R3 × ℝ := fun q => (ch.φ_ext (proj_xy q.1), 0)
  have hPA4_φ_proj : IsLatticePA4Vec φ_proj_4d :=
    ⟨fun i => hPA4_comp hPA4_proj_xy (hPA4_φ i), hPA4_const 0⟩
  have hPA4_u₁ : IsLatticePA4 (fun q : R3 × ℝ => u₁ q.1) := hPA4_comp hPA4_φ_proj hPA_Φ
  have hPA4_u₂ : IsLatticePA4 (fun q : R3 × ℝ => u₂ q.1) :=
    hPA4_comp hPA4_φ_proj (IsLatticePA4.max hPA_Φ hPA4_hat)
  let G_tilde_4d : R3 × ℝ → R3 × ℝ := fun q => (G_tilde q.1, 0)
  have hPA4_Gtilde : IsLatticePA4Vec G_tilde_4d :=
    hPA4_mkR3 (hPA4_coord3 0) (hPA4_coord3 1)
      (IsLatticePA4.max (hPA4_coord3 2)
        (IsLatticePA4.sub
          (IsLatticePA4.add (IsLatticePA4.smul 2 (hPA4_coord3 2)) hPA4_u₂)
          (IsLatticePA4.smul 2 hPA4_u₁)))
      (hPA4_const 0)
  let G_tilde_inv_4d : R3 × ℝ → R3 × ℝ := fun q => (G_tilde_inv q.1, 0)
  have hPA4_Gtilde_inv : IsLatticePA4Vec G_tilde_inv_4d :=
    hPA4_mkR3 (hPA4_coord3 0) (hPA4_coord3 1)
      (IsLatticePA4.min (hPA4_coord3 2)
        (IsLatticePA4.smul (1 / 2)
          (IsLatticePA4.add
            (IsLatticePA4.sub (hPA4_coord3 2) hPA4_u₂)
            (IsLatticePA4.smul 2 hPA4_u₁))))
      (hPA4_const 0)
  have hPA4_Fraw : IsLatticePA4Vec F_raw :=
    hPA4_comp_vec hPA4_Pinv4d (hPA4_comp_vec hPA4_Gtilde hPA4_P4d)
  have hPA4_Finv_raw : IsLatticePA4Vec F_inv_raw :=
    hPA4_comp_vec hPA4_Pinv4d (hPA4_comp_vec hPA4_Gtilde_inv hPA4_P4d)

  let K₁ : Set R3 := ch.φ_ext '' closedCube3 (3 / 4)
  let supDist : R3 → ℝ := fun y =>
    max (|y 0 - ch.y₀ 0|) (max (|y 1 - ch.y₀ 1|) (|y 2 - ch.y₀ 2|))
  have hV_iff_sup : ∀ y : R3, y ∈ V ↔ supDist y < ch.ρ := by
    intro y
    simp only [V, Set.mem_ofPred_eq, supDist, max_lt_iff]
    constructor
    · intro hy; exact ⟨hy 0, hy 1, hy 2⟩
    · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
  have hSub_K₁_V : K₁ ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    dsimp only [V]
    rw [← hφ_open]
    refine Set.mem_image_of_mem _ (fun i => lt_of_le_of_lt (hx i) (by norm_num))
  have hComp_K₁ : IsCompact K₁ := hComp_Cube34.image hCont_φ
  have hNe_K₁ : K₁.Nonempty := ⟨ch.φ_ext 0, Set.mem_image_of_mem _ h0_Cube34⟩
  have hPA4_supDist : IsLatticePA4 (fun q : R3 × ℝ => supDist q.1) :=
    IsLatticePA4.max
      (hPA4_abs (IsLatticePA4.sub (hPA4_coord3 0) (hPA4_const (ch.y₀ 0))))
      (IsLatticePA4.max
        (hPA4_abs (IsLatticePA4.sub (hPA4_coord3 1) (hPA4_const (ch.y₀ 1))))
        (hPA4_abs (IsLatticePA4.sub (hPA4_coord3 2) (hPA4_const (ch.y₀ 2)))))
  have hCont_supDist : Continuous supDist := by
    change Continuous (fun y : R3 => (fun q : R3 × ℝ => supDist q.1) (y, 0))
    exact (hPA4_cont _ hPA4_supDist).comp (continuous_id.prodMk continuous_const)
  obtain ⟨y_m, hy_m_K₁, hy_m_max⟩ :=
    hComp_K₁.exists_isMaxOn hNe_K₁ hCont_supDist.continuousOn
  let m : ℝ := supDist y_m
  have hm_lt : m < ch.ρ := (hV_iff_sup y_m).mp (hSub_K₁_V hy_m_K₁)
  have hgap_pos : 0 < ch.ρ - m := by linarith
  have hgap_ne : ch.ρ - m ≠ 0 := ne_of_gt hgap_pos
  have hinv_pos : 0 < (ch.ρ - m)⁻¹ := inv_pos.mpr hgap_pos
  let τ : R3 → ℝ := fun y => max 0 ((ch.ρ - m)⁻¹ * (ch.ρ - supDist y))
  have hPA4_τ : IsLatticePA4 (fun q : R3 × ℝ => τ q.1) :=
    IsLatticePA4.max (hPA4_const 0)
      (IsLatticePA4.smul (ch.ρ - m)⁻¹
        (IsLatticePA4.sub (hPA4_const ch.ρ) hPA4_supDist))
  have hτ_nn : ∀ y : R3, 0 ≤ τ y := fun _ => le_max_left _ _
  have hτ_K₁ : ∀ y ∈ K₁, 1 ≤ τ y := by
    intro y hy
    have hle_m : supDist y ≤ m := isMaxOn_iff.mp hy_m_max y hy
    have h1 : 1 ≤ (ch.ρ - m)⁻¹ * (ch.ρ - supDist y) := by
      calc (1 : ℝ) = (ch.ρ - m)⁻¹ * (ch.ρ - m) := (inv_mul_cancel₀ hgap_ne).symm
        _ ≤ (ch.ρ - m)⁻¹ * (ch.ρ - supDist y) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hinv_pos)
    exact le_trans h1 (le_max_right _ _)
  have hτ_outV : ∀ y : R3, y ∉ V → τ y = 0 := by
    intro y hy
    have hge : ch.ρ ≤ supDist y := not_lt.mp ((hV_iff_sup y).not.mp hy)
    have hnp : (ch.ρ - m)⁻¹ * (ch.ρ - supDist y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hinv_pos) (by linarith)
    exact max_eq_left hnp

  let K_act : Set (R3 × ℝ) := P '' K_act_dom
  have hComp_Kact : IsCompact K_act := hComp_Kdom.image hCont_P
  have hNe_Kact : K_act.Nonempty := ⟨P 0, Set.mem_image_of_mem P h0_Kdom⟩
  have hKact_in_K₁ : ∀ q ∈ K_act, q.1 ∈ K₁ := by
    rintro _ ⟨z, hz, rfl⟩
    exact Set.mem_image_of_mem _ (hFold_Kdom z hz)
  let dispOf : (R3 × ℝ → R3 × ℝ) → R3 × ℝ → ℝ := fun H q =>
    max (max (|(H q).1 0 - q.1 0|) (max (|(H q).1 1 - q.1 1|) (|(H q).1 2 - q.1 2|)))
        (|(H q).2 - q.2|)
  have hPA4_dispOf : ∀ {H : R3 × ℝ → R3 × ℝ}, IsLatticePA4Vec H → IsLatticePA4 (dispOf H) := by
    intro H hH
    exact IsLatticePA4.max
      (IsLatticePA4.max
        (hPA4_abs (IsLatticePA4.sub (hH.1 0) (hPA4_coord3 0)))
        (IsLatticePA4.max
          (hPA4_abs (IsLatticePA4.sub (hH.1 1) (hPA4_coord3 1)))
          (hPA4_abs (IsLatticePA4.sub (hH.1 2) (hPA4_coord3 2)))))
      (hPA4_abs (IsLatticePA4.sub hH.2 hPA4_coord4))
  let disp : R3 × ℝ → ℝ := fun q => max (dispOf F_raw q) (dispOf F_inv_raw q)
  have hCont_disp : Continuous disp :=
    hPA4_cont _ (IsLatticePA4.max (hPA4_dispOf hPA4_Fraw) (hPA4_dispOf hPA4_Finv_raw))
  obtain ⟨q_max, _, hq_max⟩ :=
    hComp_Kact.exists_isMaxOn hNe_Kact hCont_disp.continuousOn
  let C : ℝ := max 0 (disp q_max) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ max 0 (disp q_max) := le_max_left 0 _
    dsimp only [C]; linarith
  have hDisp_le_C : ∀ q ∈ K_act, disp q ≤ C := by
    intro q hq
    have h1 : disp q ≤ disp q_max := isMaxOn_iff.mp hq_max q hq
    have h2 : disp q_max ≤ max 0 (disp q_max) := le_max_right 0 _
    dsimp only [C]; linarith

  let clampMap : (R3 × ℝ → R3 × ℝ) → R3 × ℝ → R3 × ℝ := fun H q =>
    (BraidClosure.mkR3
      (q.1 0 + clamp1 (C * τ q.1) ((H q).1 0 - q.1 0))
      (q.1 1 + clamp1 (C * τ q.1) ((H q).1 1 - q.1 1))
      (q.1 2 + clamp1 (C * τ q.1) ((H q).1 2 - q.1 2)),
     q.2 + clamp1 (C * τ q.1) ((H q).2 - q.2))
  have hPA4_clampMap : ∀ {H : R3 × ℝ → R3 × ℝ},
      IsLatticePA4Vec H → IsLatticePA4Vec (clampMap H) := by
    intro H hH
    have hB : IsLatticePA4 (fun q : R3 × ℝ => C * τ q.1) := IsLatticePA4.smul C hPA4_τ
    have h1D : ∀ {d : R3 × ℝ → ℝ}, IsLatticePA4 d →
        IsLatticePA4 (fun q => clamp1 (C * τ q.1) (d q)) :=
      fun hd => IsLatticePA4.max (hPA4_neg hB) (IsLatticePA4.min hd hB)
    exact hPA4_mkR3
      (IsLatticePA4.add (hPA4_coord3 0) (h1D (IsLatticePA4.sub (hH.1 0) (hPA4_coord3 0))))
      (IsLatticePA4.add (hPA4_coord3 1) (h1D (IsLatticePA4.sub (hH.1 1) (hPA4_coord3 1))))
      (IsLatticePA4.add (hPA4_coord3 2) (h1D (IsLatticePA4.sub (hH.1 2) (hPA4_coord3 2))))
      (IsLatticePA4.add hPA4_coord4 (h1D (IsLatticePA4.sub hH.2 hPA4_coord4)))
  let G_step : R3 × ℝ → R3 × ℝ := clampMap F_raw
  let G_step_inv : R3 × ℝ → R3 × ℝ := clampMap F_inv_raw
  have hPA4_Gstep : IsLatticePA4Vec G_step := hPA4_clampMap hPA4_Fraw
  have hPA4_Gstep_inv : IsLatticePA4Vec G_step_inv := hPA4_clampMap hPA4_Finv_raw

  have hClampMap_on_Kact : ∀ {H : R3 × ℝ → R3 × ℝ} {q : R3 × ℝ},
      q ∈ K_act → dispOf H q ≤ disp q → clampMap H q = H q := by
    intro H q hq hle_disp
    have hτ1 : 1 ≤ τ q.1 := hτ_K₁ q.1 (hKact_in_K₁ q hq)
    have hCB : C ≤ C * τ q.1 := by nlinarith
    have hdB : dispOf H q ≤ C * τ q.1 := le_trans hle_disp (le_trans (hDisp_le_C q hq) hCB)
    have hd0 : |(H q).1 0 - q.1 0| ≤ C * τ q.1 :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hdB)
    have hd1 : |(H q).1 1 - q.1 1| ≤ C * τ q.1 :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hdB))
    have hd2 : |(H q).1 2 - q.1 2| ≤ C * τ q.1 :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hdB))
    have hd3 : |(H q).2 - q.2| ≤ C * τ q.1 :=
      le_trans (le_max_right _ _) hdB
    refine Prod.ext (r3_ext ?_ ?_ ?_) ?_
    · simp only [clampMap, mkR3_0]
      rw [hClamp_id (abs_le.mp hd0).1 (abs_le.mp hd0).2]; ring
    · simp only [clampMap, mkR3_1]
      rw [hClamp_id (abs_le.mp hd1).1 (abs_le.mp hd1).2]; ring
    · simp only [clampMap, mkR3_2]
      rw [hClamp_id (abs_le.mp hd2).1 (abs_le.mp hd2).2]; ring
    · simp only [clampMap]
      rw [hClamp_id (abs_le.mp hd3).1 (abs_le.mp hd3).2]; ring
  have hRegime1_fwd : ∀ q ∈ K_act, G_step q = F_raw q :=
    fun q hq => hClampMap_on_Kact hq (le_max_left _ _)
  have hRegime1_inv : ∀ q ∈ K_act, G_step_inv q = F_inv_raw q :=
    fun q hq => hClampMap_on_Kact hq (le_max_right _ _)
  have hClampMap_outV : ∀ (H : R3 × ℝ → R3 × ℝ) (q : R3 × ℝ),
      q.1 ∉ V → clampMap H q = q := by
    intro H q hqV
    have hB0 : C * τ q.1 = 0 := by rw [hτ_outV q.1 hqV, mul_zero]
    refine Prod.ext (r3_ext ?_ ?_ ?_) ?_
    · simp only [clampMap, mkR3_0, hB0, hClamp_zero_B, add_zero]
    · simp only [clampMap, mkR3_1, hB0, hClamp_zero_B, add_zero]
    · simp only [clampMap, mkR3_2, hB0, hClamp_zero_B, add_zero]
    · simp only [clampMap, hB0, hClamp_zero_B, add_zero]
  have hRegime2 : ∀ q : R3 × ℝ, q.1 ∉ V → G_step q = q ∧ G_step_inv q = q :=
    fun q hqV => ⟨hClampMap_outV F_raw q hqV, hClampMap_outV F_inv_raw q hqV⟩
  have hClampMap_fix : ∀ (H : R3 × ℝ → R3 × ℝ) (q : R3 × ℝ),
      H q = q → clampMap H q = q := by
    intro H q hHq
    have hB_nn : 0 ≤ C * τ q.1 := mul_nonneg (le_of_lt hC_pos) (hτ_nn q.1)
    refine Prod.ext (r3_ext ?_ ?_ ?_) ?_
    · simp only [clampMap, mkR3_0, hHq, sub_self, hClamp_zero_δ hB_nn, add_zero]
    · simp only [clampMap, mkR3_1, hHq, sub_self, hClamp_zero_δ hB_nn, add_zero]
    · simp only [clampMap, mkR3_2, hHq, sub_self, hClamp_zero_δ hB_nn, add_zero]
    · simp only [clampMap, hHq, sub_self, hClamp_zero_δ hB_nn, add_zero]

  
  have hSub_blister : annBlister4 M T Φ_prev ⊆ annBlister4 M T Φ_next := by
    rintro q (hqM | ⟨hqT, hq0, hq_le⟩)
    · exact Or.inl hqM
    · exact Or.inr ⟨hqT, hq0, le_trans hq_le (hLe_Φ q.1)⟩
  have hNext_sub_Mhat : annBlister4 M T Φ_next ⊆ M_hat := by
    rintro q (hqM | ⟨hqT, hq0, hq_le⟩)
    · exact Or.inl hqM
    · exact Or.inr ⟨hqT, hq0, le_trans hq_le (hBound_Φnext q.1).2⟩
  have hInactive : ∀ q ∈ annBlister4 M T Φ_next, q ∉ K_act →
      q ∈ annBlister4 M T Φ_prev ∧ G_step q = q ∧ G_step_inv q = q := by
    intro q hq_next hq_nact
    by_cases hqV : q.1 ∈ V
    · obtain ⟨hz_open, hPz⟩ := hRight_P_V q (hNext_sub_Mhat hq_next) hqV
      let z : R3 := P_inv q
      have hPz' : P z = q := hPz
      have hz_nKdom : z ∉ K_act_dom := fun hzK => hq_nact ⟨z, hzK, hPz'⟩
      have hPz_next : P z ∈ annBlister4 M T Φ_next := by rwa [hPz']
      have hz2_le_u2 : z 2 ≤ u₂ z :=
        (hBlister_colOpen Φ_next hBound_Φnext z hz_open).mp hPz_next
      rcases lt_or_ge (z 2) (-1 / 2) with hz2_lt | hz2_ge
      · have hz2_le_u1 : z 2 ≤ u₁ z := by
          have : 0 ≤ u₁ z := (hBound_Φ _).1
          linarith
        have hq_prev : q ∈ annBlister4 M T Φ_prev := by
          rw [← hPz']
          exact (hBlister_colOpen Φ_prev hBound_Φ z hz_open).mpr hz2_le_u1
        obtain ⟨hg_f, hg_i⟩ :=
          hShear_floor (hBound_Φ _).1 (hBound_Φnext _).2 (le_of_lt hz2_lt)
        have hGt_eq : G_tilde z = z := by
          refine r3_ext ?_ ?_ ?_
          · simp only [G_tilde, mkR3_0]
          · simp only [G_tilde, mkR3_1]
          · simp only [G_tilde, mkR3_2]; exact hg_f
        have hGti_eq : G_tilde_inv z = z := by
          refine r3_ext ?_ ?_ ?_
          · simp only [G_tilde_inv, mkR3_0]
          · simp only [G_tilde_inv, mkR3_1]
          · simp only [G_tilde_inv, mkR3_2]; exact hg_i
        have hFraw_q : F_raw q = q := by
          change P (G_tilde z) = q
          rw [hGt_eq, hPz']
        have hFinv_q : F_inv_raw q = q := by
          change P (G_tilde_inv z) = q
          rw [hGti_eq, hPz']
        exact ⟨hq_prev, hClampMap_fix F_raw q hFraw_q, hClampMap_fix F_inv_raw q hFinv_q⟩
      · have hz2_le_half : z 2 ≤ 1 / 2 := hz_open.2.2.2
        have hNot_xy : ¬ max (|z 0|) (|z 1|) ≤ 3 / 4 := by
          intro hxy
          rw [max_le_iff] at hxy
          exact hz_nKdom ⟨hxy.1, hxy.2, hz2_ge, hz2_le_half⟩
        have hgt_xy : 3 / 4 < max (|z 0|) (|z 1|) := not_le.mp hNot_xy
        let x₀ : R3 := proj_xy z
        have hx₀_cube : x₀ ∈ closedCube3 1 := by
          refine fin3_cases ?_ ?_ ?_
          · simp only [x₀, proj_xy, mkR3_0]; exact le_of_lt hz_open.1
          · simp only [x₀, proj_xy, mkR3_1]; exact le_of_lt hz_open.2.1
          · simp only [x₀, proj_xy, mkR3_2]; norm_num
        let b_z : R3 := ch.φ_ext x₀
        have hb_zT : b_z ∈ T := hφ_eqT x₀ hx₀_cube (mkR3_2 _ _ _)
        have hb_z_inv : ch.φ_inv_ext b_z = x₀ := hLeft_φ x₀ hx₀_cube
        have hhat_zero : ch.hat b_z = 0 := by
          have hn_pos : ¬ 0 < ch.hat b_z := by
            intro hpos
            have hlt := (hSupp_hat b_z hb_zT hpos).2.1
            rw [hb_z_inv] at hlt
            simp only [x₀, proj_xy, mkR3_0, mkR3_1] at hlt
            linarith
          exact le_antisymm (not_lt.mp hn_pos) (hBound_hat b_z).1
        have hu_eq : u₂ z = u₁ z := by
          dsimp only [u₁, u₂, Φ_next]
          change max (Φ_prev b_z) (ch.hat b_z) = Φ_prev b_z
          rw [hhat_zero]
          exact max_eq_left (hBound_Φ b_z).1
        have hz2_le_u1 : z 2 ≤ u₁ z := by rwa [← hu_eq]
        have hq_prev : q ∈ annBlister4 M T Φ_prev := by
          rw [← hPz']
          exact (hBlister_colOpen Φ_prev hBound_Φ z hz_open).mpr hz2_le_u1
        obtain ⟨hg_f, hg_i⟩ := hShear_eq_fix hz2_le_u1
        have hGt_eq : G_tilde z = z := by
          refine r3_ext ?_ ?_ ?_
          · simp only [G_tilde, mkR3_0]
          · simp only [G_tilde, mkR3_1]
          · simp only [G_tilde, mkR3_2, hu_eq]; exact hg_f
        have hGti_eq : G_tilde_inv z = z := by
          refine r3_ext ?_ ?_ ?_
          · simp only [G_tilde_inv, mkR3_0]
          · simp only [G_tilde_inv, mkR3_1]
          · simp only [G_tilde_inv, mkR3_2, hu_eq]; exact hg_i
        have hFraw_q : F_raw q = q := by
          change P (G_tilde z) = q
          rw [hGt_eq, hPz']
        have hFinv_q : F_inv_raw q = q := by
          change P (G_tilde_inv z) = q
          rw [hGti_eq, hPz']
        exact ⟨hq_prev, hClampMap_fix F_raw q hFraw_q, hClampMap_fix F_inv_raw q hFinv_q⟩
    · obtain ⟨hGs, hGsi⟩ := hRegime2 q hqV
      have hhat0 : ch.hat q.1 = 0 := hZero_hat q.1 hqV
      have hΦ_eq : Φ_next q.1 = Φ_prev q.1 := by
        dsimp only [Φ_next]; rw [hhat0]; exact max_eq_left (hBound_Φ q.1).1
      have hq_prev : q ∈ annBlister4 M T Φ_prev := by
        rcases hq_next with hqM | ⟨hqT, hq0, hq_le⟩
        · exact Or.inl hqM
        · rw [hΦ_eq] at hq_le
          exact Or.inr ⟨hqT, hq0, hq_le⟩
      exact ⟨hq_prev, hGs, hGsi⟩

  have hKdom_sub_open : K_act_dom ⊆ colOpen := by
    rintro z ⟨hz0, hz1, hz2_lo, hz2_hi⟩
    exact ⟨lt_of_le_of_lt hz0 (by norm_num), lt_of_le_of_lt hz1 (by norm_num),
      lt_of_lt_of_le (by norm_num) hz2_lo, hz2_hi⟩
  have hOpen_sub_box : colOpen ⊆ colBox := by
    rintro z ⟨hz0, hz1, hz2_lo, hz2_hi⟩
    exact ⟨le_of_lt hz0, le_of_lt hz1, le_of_lt hz2_lo, hz2_hi⟩
  have hAct_fwd : ∀ q ∈ annBlister4 M T Φ_prev, q ∈ K_act →
      G_step q ∈ annBlister4 M T Φ_next ∧ G_step q ∈ K_act ∧ G_step_inv (G_step q) = q := by
    rintro _ hq_prev ⟨z, hz_Kdom, rfl⟩
    have hz_open : z ∈ colOpen := hKdom_sub_open hz_Kdom
    have hPinv_Pz : P_inv (P z) = z := hLeft_P z (hOpen_sub_box hz_open)
    have hz2_le_u1 : z 2 ≤ u₁ z :=
      (hBlister_colOpen Φ_prev hBound_Φ z hz_open).mp hq_prev
    let z' : R3 := G_tilde z
    have hBounds_z' : -1 / 2 ≤ z' 2 ∧ z' 2 ≤ u₂ z := by
      simpa only [z', G_tilde, mkR3_2] using
        (hShear_bounds (hBound_Φ _).1 (hLe_Φ _) (hBound_Φnext _).2).mp ⟨hz_Kdom.2.2.1, hz2_le_u1⟩
    have hz'_Kdom : z' ∈ K_act_dom := by
      refine ⟨?_, ?_, hBounds_z'.1, le_trans hBounds_z'.2 (hBound_Φnext _).2⟩
      · simpa only [z', G_tilde, mkR3_0] using hz_Kdom.1
      · simpa only [z', G_tilde, mkR3_1] using hz_Kdom.2.1
    have hProj_eq : proj_xy z' = proj_xy z := by
      refine r3_ext ?_ ?_ ?_
      · simp only [z', G_tilde, proj_xy, mkR3_0]
      · simp only [z', G_tilde, proj_xy, mkR3_1]
      · simp only [proj_xy, mkR3_2]
    have hu1_eq : u₁ z' = u₁ z := by simp only [u₁, hProj_eq]
    have hu2_eq : u₂ z' = u₂ z := by simp only [u₂, hProj_eq]
    have hPz_Kact : P z ∈ K_act := ⟨z, hz_Kdom, rfl⟩
    have hPz'_Kact : P z' ∈ K_act := ⟨z', hz'_Kdom, rfl⟩
    have hGs_eq : G_step (P z) = P z' := by
      rw [hRegime1_fwd (P z) hPz_Kact]
      simp only [F_raw, hPinv_Pz, z']
    have hPz'_next : P z' ∈ annBlister4 M T Φ_next := by
      refine (hBlister_colOpen Φ_next hBound_Φnext z' (hKdom_sub_open hz'_Kdom)).mpr ?_
      change z' 2 ≤ u₂ z'
      rw [hu2_eq]
      exact hBounds_z'.2
    have hGti_z' : G_tilde_inv z' = z := by
      refine r3_ext ?_ ?_ ?_
      · simp only [G_tilde_inv, z', G_tilde, mkR3_0]
      · simp only [G_tilde_inv, z', G_tilde, mkR3_1]
      · simp only [G_tilde_inv, z', G_tilde, mkR3_2, hu1_eq, hu2_eq]
        exact hShear_left (u₁ z) (u₂ z) (z 2)
    have hRound : G_step_inv (G_step (P z)) = P z := by
      rw [hGs_eq, hRegime1_inv (P z') hPz'_Kact]
      simp only [F_inv_raw, hLeft_P z' (hOpen_sub_box (hKdom_sub_open hz'_Kdom)), hGti_z']
    rw [hGs_eq] at hRound ⊢
    exact ⟨hPz'_next, hPz'_Kact, hRound⟩
  have hAct_inv : ∀ q' ∈ annBlister4 M T Φ_next, q' ∈ K_act →
      G_step_inv q' ∈ annBlister4 M T Φ_prev ∧ G_step_inv q' ∈ K_act ∧
        G_step (G_step_inv q') = q' := by
    rintro _ hq'_next ⟨z, hz_Kdom, rfl⟩
    have hz_open : z ∈ colOpen := hKdom_sub_open hz_Kdom
    have hPinv_Pz : P_inv (P z) = z := hLeft_P z (hOpen_sub_box hz_open)
    have hz2_le_u2 : z 2 ≤ u₂ z :=
      (hBlister_colOpen Φ_next hBound_Φnext z hz_open).mp hq'_next
    let z_prev : R3 := G_tilde_inv z
    have hgf_zprev : g_fwd (u₁ z) (u₂ z) (z_prev 2) = z 2 := by
      simp only [z_prev, G_tilde_inv, mkR3_2]
      exact hShear_right (u₁ z) (u₂ z) (z 2)
    have hBounds_zprev : -1 / 2 ≤ z_prev 2 ∧ z_prev 2 ≤ u₁ z := by
      refine (hShear_bounds (hBound_Φ _).1 (hLe_Φ _) (hBound_Φnext _).2).mpr ?_
      rw [hgf_zprev]
      exact ⟨hz_Kdom.2.2.1, hz2_le_u2⟩
    have hzprev_Kdom : z_prev ∈ K_act_dom := by
      refine ⟨?_, ?_, hBounds_zprev.1, le_trans hBounds_zprev.2 (hBound_Φ _).2⟩
      · simpa only [z_prev, G_tilde_inv, mkR3_0] using hz_Kdom.1
      · simpa only [z_prev, G_tilde_inv, mkR3_1] using hz_Kdom.2.1
    have hProj_eq : proj_xy z_prev = proj_xy z := by
      refine r3_ext ?_ ?_ ?_
      · simp only [z_prev, G_tilde_inv, proj_xy, mkR3_0]
      · simp only [z_prev, G_tilde_inv, proj_xy, mkR3_1]
      · simp only [proj_xy, mkR3_2]
    have hu1_eq : u₁ z_prev = u₁ z := by simp only [u₁, hProj_eq]
    have hu2_eq : u₂ z_prev = u₂ z := by simp only [u₂, hProj_eq]
    have hPz_Kact : P z ∈ K_act := ⟨z, hz_Kdom, rfl⟩
    have hPzprev_Kact : P z_prev ∈ K_act := ⟨z_prev, hzprev_Kdom, rfl⟩
    have hGsi_eq : G_step_inv (P z) = P z_prev := by
      rw [hRegime1_inv (P z) hPz_Kact]
      simp only [F_inv_raw, hPinv_Pz, z_prev]
    have hPzprev_prev : P z_prev ∈ annBlister4 M T Φ_prev := by
      refine (hBlister_colOpen Φ_prev hBound_Φ z_prev (hKdom_sub_open hzprev_Kdom)).mpr ?_
      change z_prev 2 ≤ u₁ z_prev
      rw [hu1_eq]
      exact hBounds_zprev.2
    have hGt_zprev : G_tilde z_prev = z := by
      refine r3_ext ?_ ?_ ?_
      · simp only [G_tilde, z_prev, G_tilde_inv, mkR3_0]
      · simp only [G_tilde, z_prev, G_tilde_inv, mkR3_1]
      · simp only [G_tilde, mkR3_2, hu1_eq, hu2_eq]
        exact hgf_zprev
    have hRound : G_step (G_step_inv (P z)) = P z := by
      rw [hGsi_eq, hRegime1_fwd (P z_prev) hPzprev_Kact]
      simp only [F_raw, hLeft_P z_prev (hOpen_sub_box (hKdom_sub_open hzprev_Kdom)), hGt_zprev]
    rw [hGsi_eq] at hRound ⊢
    exact ⟨hPzprev_prev, hPzprev_Kact, hRound⟩

  have hMaps_fwd : Set.MapsTo G_step (annBlister4 M T Φ_prev) (annBlister4 M T Φ_next) := by
    intro q hq
    by_cases hact : q ∈ K_act
    · exact (hAct_fwd q hq hact).1
    · have hInact := hInactive q (hSub_blister hq) hact
      rw [hInact.2.1]
      exact hSub_blister hq
  have hMaps_inv : Set.MapsTo G_step_inv (annBlister4 M T Φ_next) (annBlister4 M T Φ_prev) := by
    intro q hq
    by_cases hact : q ∈ K_act
    · exact (hAct_inv q hq hact).1
    · have hInact := hInactive q hq hact
      rw [hInact.2.2]
      exact hInact.1
  have hLeft_all : ∀ q ∈ annBlister4 M T Φ_prev, G_step_inv (G_step q) = q := by
    intro q hq
    by_cases hact : q ∈ K_act
    · exact (hAct_fwd q hq hact).2.2
    · have hInact := hInactive q (hSub_blister hq) hact
      rw [hInact.2.1, hInact.2.2]
  have hRight_all : ∀ q ∈ annBlister4 M T Φ_next, G_step (G_step_inv q) = q := by
    intro q hq
    by_cases hact : q ∈ K_act
    · exact (hAct_inv q hq hact).2.2
    · have hInact := hInactive q hq hact
      rw [hInact.2.2, hInact.2.1]
  have hBij : Set.BijOn G_step (annBlister4 M T Φ_prev) (annBlister4 M T Φ_next) := by
    refine Set.BijOn.mk hMaps_fwd ?_ ?_
    · intro q₁ hq₁ q₂ hq₂ hEq
      calc q₁ = G_step_inv (G_step q₁) := (hLeft_all q₁ hq₁).symm
        _ = G_step_inv (G_step q₂) := by rw [hEq]
        _ = q₂ := hLeft_all q₂ hq₂
    · intro q hq
      exact ⟨G_step_inv q, hMaps_inv hq, hRight_all q hq⟩
  have hOut_Osup : ∀ q : R3 × ℝ, q.1 ∉ O_sup → G_step q = q ∧ G_step_inv q = q := by
    intro q hq_out
    have hq_notV : q.1 ∉ V := fun hqV => hq_out (hU_sub (hV_sub_U hqV))
    exact hRegime2 q hq_notV
  have hCeil_push : ∀ b ∈ T, G_step (b, Φ_prev b) = (b, Φ_next b) := by
    intro b hb
    let q₁ : R3 × ℝ := (b, Φ_prev b)
    have hq₁_prev : q₁ ∈ annBlister4 M T Φ_prev :=
      Or.inr ⟨hb, (hBound_Φ b).1, le_rfl⟩
    by_cases hact : q₁ ∈ K_act
    · have hbV : b ∈ V := hSub_K₁_V (hKact_in_K₁ q₁ hact)
      obtain ⟨_, hx_eq⟩ := hMaps_φinv_V b hbV
      have hx2_zero : ch.φ_inv_ext b 2 = 0 := hVT_zero b hbV hb
      let x : R3 := ch.φ_inv_ext b
      let z : R3 := P_inv q₁
      have hProj_z : proj_xy z = x := by
        refine r3_ext ?_ ?_ ?_
        · simp only [proj_xy, z, P_inv, mkR3_0]; rfl
        · simp only [proj_xy, z, P_inv, mkR3_1]; rfl
        · simp only [proj_xy, mkR3_2]; exact hx2_zero.symm
      have hz2_eq : z 2 = Φ_prev b := by
        simp only [z, P_inv, q₁, mkR3_2, hx2_zero, sub_zero]
      have hu1_z : u₁ z = Φ_prev b := by
        simp only [u₁, hProj_z]; rw [show ch.φ_ext x = b from hx_eq]
      have hu2_z : u₂ z = Φ_next b := by
        simp only [u₂, hProj_z]; rw [show ch.φ_ext x = b from hx_eq]
      have hGt_z2 : (G_tilde z) 2 = Φ_next b := by
        simp only [G_tilde, mkR3_2, hu1_z, hu2_z, hz2_eq]
        exact hShear_at_ceil (hLe_Φ b)
      have hFold_Gt : foldNeg (G_tilde z) = x := by
        refine r3_ext ?_ ?_ ?_
        · simp only [foldNeg, G_tilde, z, P_inv, mkR3_0]; rfl
        · simp only [foldNeg, G_tilde, z, P_inv, mkR3_1]; rfl
        · simp only [foldNeg, mkR3_2, hGt_z2]
          rw [max_eq_left (by linarith [(hBound_Φnext b).1])]
          exact hx2_zero.symm
      rw [show (b, Φ_prev b) = q₁ from rfl, hRegime1_fwd q₁ hact]
      refine Prod.ext ?_ ?_
      · simp only [F_raw, P, show P_inv q₁ = z from rfl, hFold_Gt]
        exact hx_eq
      · simp only [F_raw, P, show P_inv q₁ = z from rfl, hGt_z2]
        exact max_eq_right (hBound_Φnext b).1
    · have hInact := hInactive q₁ (hSub_blister hq₁_prev) hact
      have hhat0 : ch.hat b = 0 := by
        have hn_pos : ¬ 0 < ch.hat b := by
          intro hpos
          obtain ⟨hbV, hxy_lt, hx2_zero⟩ := hSupp_hat b hb hpos
          let x : R3 := ch.φ_inv_ext b
          let z_b : R3 := BraidClosure.mkR3 (x 0) (x 1) (Φ_prev b)
          have hxy_le : max (|x 0|) (|x 1|) ≤ 3 / 4 := le_of_lt hxy_lt
          rw [max_le_iff] at hxy_le
          have hzb_Kdom : z_b ∈ K_act_dom := by
            refine ⟨?_, ?_, ?_, ?_⟩
            · simpa only [z_b, mkR3_0] using hxy_le.1
            · simpa only [z_b, mkR3_1] using hxy_le.2
            · simp only [z_b, mkR3_2]; linarith [(hBound_Φ b).1]
            · simp only [z_b, mkR3_2]; exact (hBound_Φ b).2
          have hFold_zb : foldNeg z_b = x := by
            refine r3_ext ?_ ?_ ?_
            · simp only [foldNeg, z_b, mkR3_0]
            · simp only [foldNeg, z_b, mkR3_1]
            · simp only [foldNeg, z_b, mkR3_2]
              rw [max_eq_left (by linarith [(hBound_Φ b).1])]
              exact hx2_zero.symm
          have hP_zb : P z_b = q₁ := by
            refine Prod.ext ?_ ?_
            · simp only [P, hFold_zb]
              exact hRight_φ b (hV_sub_U hbV)
            · simp only [P, z_b, mkR3_2]
              exact max_eq_right (hBound_Φ b).1
          exact hact ⟨z_b, hzb_Kdom, hP_zb⟩
        exact le_antisymm (not_lt.mp hn_pos) (hBound_hat b).1
      have hΦ_eq : Φ_next b = Φ_prev b := by
        dsimp only [Φ_next]; rw [hhat0]; exact max_eq_left (hBound_Φ b).1
      rw [hΦ_eq]
      exact hInact.2.1

  exact ⟨G_step, G_step_inv, hPA4_Gstep, hPA4_Gstep_inv,
    hBij, hLeft_all, hRight_all, hOut_Osup, hCeil_push⟩


theorem connelly_relative_annulus_internal_collar (_hTK : PAOrientedToolkitProp)
    (hGPA : GlobalPAExtAndClampProp)
    (c₁ c_a c_b c_out r₀ ε₁ σ : ℝ) (p : ℝ × ℝ)
    (M O_sup : Set R3) (cells_M : List PolyCell3)
    (domTris : List AnnTri3) (f_A h_col : R3 → R3)
    (hca_pos : 0 < c_a)
    (hcab : c_a < c_b)
    (hcbc₁ : c_b < c₁)
    (hc₁out : c₁ < c_out)
    (hr₀_pos : 0 < r₀)
    (hε₁ : ε₁ ∈ Set.Ioo (0 : ℝ) (min (r₀ / 4) (1 / 8)))
    (hσ : σ = 1 ∨ σ = -1)
    (hComp_M : IsCompact M)
    (hOpen_Osup : IsOpen O_sup)
    (hPart_M : IsPolyCellPartition M cells_M)
    (hPA_f : IsPAOnTriSurf domTris (sqTubeDom c₁ p r₀) f_A)
    (hPA_col : IsPiecewiseAffineMapOn
      {x : R3 | x ∈ sqTubeHalfShellDom c_out p r₀ ε₁ σ ∧ c_a ≤ |x 0|} h_col)
    (hInj_col : Set.InjOn h_col
      {x : R3 | x ∈ sqTubeHalfShellDom c_out p r₀ ε₁ σ ∧ c_a ≤ |x 0|})
    (hAgree_col : ∀ x ∈ sqTubeDom c₁ p r₀, c_a ≤ |x 0| → f_A x = h_col x)
    (hInj_ext :
      let f_ext : R3 → R3 := fun x => if |x 0| ≤ c₁ then f_A x else h_col x
      Set.InjOn f_ext (sqTubeDom c_out p r₀))
    (hT_bdry :
      let f_ext : R3 → R3 := fun x => if |x 0| ≤ c₁ then f_A x else h_col x
      f_ext '' sqTubeDom c_out p r₀ ⊆ M \ interior M)
    (hCol_in_M :
      ∀ x ∈ sqTubeHalfShellDom c_out p r₀ ε₁ σ, c_a ≤ |x 0| →
        h_col x ∈ M ∧
          (h_col x ∈ M \ interior M ↔ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀))
    (hCol_disj_mid :
      ∀ x ∈ sqTubeHalfShellDom c_out p r₀ ε₁ σ, c_a ≤ |x 0| →
        ∀ u ∈ sqTubeDom c₁ p r₀, |u 0| < c_a → h_col x ≠ f_A u)
    (hCol_Osup_iff :
      ∀ u ∈ sqTubeDom c_out p r₀, c_a ≤ |u 0| → ∀ t ∈ Set.Icc (0 : ℝ) ε₁,
        (h_col (annShellPt p r₀ u (σ * t)) ∈ O_sup ↔ h_col u ∈ O_sup))
    (hMid_in_Osup :
      ∀ x ∈ sqTubeDom c₁ p r₀, |x 0| ≤ c_b → f_A x ∈ O_sup)
    (hOsup_bdry_sub :
      let f_ext : R3 → R3 := fun x => if |x 0| ≤ c₁ then f_A x else h_col x
      O_sup ∩ (M \ interior M) ⊆ f_ext '' sqTubeDom c_out p r₀)
    (hCharts : HasSmallCubeBdryChartsOn M O_sup (O_sup ∩ (M \ interior M))) :
    let f_ext : R3 → R3 := fun x => if |x 0| ≤ c₁ then f_A x else h_col x
    let T : Set R3 := f_ext '' sqTubeDom c_out p r₀
    let S_σ : Set R3 := sqTubeHalfShellDom c_out p r₀ (ε₁ / 4) σ
    ∃ γ_σ : R3 → R3,
      IsPiecewiseAffineMapOn S_σ γ_σ ∧
      Set.InjOn γ_σ S_σ ∧
      γ_σ '' S_σ ⊆ M ∧
      (∀ x ∈ sqTubeDom c_out p r₀, γ_σ x = f_ext x) ∧
      (∀ x ∈ S_σ, f_ext (annSqTubeProj p r₀ x) ∉ O_sup → γ_σ x = h_col x) ∧
      (∀ x ∈ S_σ, f_ext (annSqTubeProj p r₀ x) ∈ O_sup → γ_σ x ∈ O_sup) ∧
      (∀ x ∈ S_σ, γ_σ x ∈ T ↔ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀) :=
by
  classical
  let f_ext : R3 → R3 := fun x => if |x 0| ≤ c₁ then f_A x else h_col x
  let D₁ : Set R3 := sqTubeDom c₁ p r₀
  let D_out : Set R3 := sqTubeDom c_out p r₀
  let T : Set R3 := f_ext '' D_out
  let S_σ : Set R3 := sqTubeHalfShellDom c_out p r₀ (ε₁ / 4) σ
  let E_dom : Set R3 := {x : R3 | x ∈ sqTubeHalfShellDom c_out p r₀ ε₁ σ ∧ c_a ≤ |x 0|}
  let c_cut : ℝ := (c_a + c_b) / 2

  have hε₁_pos : 0 < ε₁ := hε₁.1
  have hε₁_ne : ε₁ ≠ 0 := ne_of_gt hε₁_pos
  have hε₁_lt_r4 : ε₁ < r₀ / 4 := lt_of_lt_of_le hε₁.2 (min_le_left _ _)
  have hεq_pos : 0 < ε₁ / 4 := by linarith
  have hεq_le_r4 : ε₁ / 4 ≤ r₀ / 4 := by linarith
  have hεq_le_ε₁ : ε₁ / 4 ≤ ε₁ := by linarith
  have hca_ccut : c_a < c_cut := by dsimp [c_cut]; linarith
  have hccut_cb : c_cut < c_b := by dsimp [c_cut]; linarith
  have hccut_pos : 0 < c_cut := by linarith
  have hccut_le_c₁ : c_cut ≤ c₁ := by linarith
  have hcout_pos : 0 < c_out := by linarith
  have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num

  obtain ⟨_, hFarkas⟩ := farkas_pa_extension_and_collar_inverse
  obtain ⟨hGPA_aff, hGPA_smul, hGPA_bin, hGPA_vec, _⟩ := global_pa_lattice_and_mcshane_approx
  obtain ⟨_, hComp4, hLift3, hProj3⟩ :=
    lattice_pa4_comp_farkas_and_proj3 hFarkas hGPA_aff hGPA_smul hGPA_bin hGPA_vec

  
  
  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hMkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hCont_rp : Continuous (fun x : R3 => max (|x 1 - p.1|) (|x 2 - p.2|)) :=
    (((hCont_coord 1).sub continuous_const).abs).max
      (((hCont_coord 2).sub continuous_const).abs)

  have hNorm_le_two_sup : ∀ (u : R3) (B : ℝ), 0 ≤ B → (∀ i : Fin 3, |u i| ≤ B) → ‖u‖ ≤ 2 * B := by
    intro u B _ hle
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
    have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCompactCube : ∀ B : ℝ, IsCompact (closedCube3 B) := by
    intro B
    let B₀ : ℝ := max B 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * B₀)) (hClosedCube B) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hNorm_le_two_sup x B₀ (le_max_right B 0) (fun i => le_trans (hx i) (le_max_left B 0))
  have hClosedBox : ∀ a b : R3, IsClosed (closedBox3 a b) := by
    intro a b
    have hEq : closedBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i ≤ x i} ∩ {x : R3 | x i ≤ b i}) := by
      ext x; simp [closedBox3]
    rw [hEq]
    exact isClosed_iInter fun i =>
      (isClosed_le continuous_const (hCont_coord i)).inter
        (isClosed_le (hCont_coord i) continuous_const)
  have hOpenBox : ∀ a b : R3, IsOpen (openBox3 a b) := by
    intro a b
    have hEq : openBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i < x i} ∩ {x : R3 | x i < b i}) := by
      ext x; simp [openBox3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (hCont_coord i)).inter
        (isOpen_lt (hCont_coord i) continuous_const)
  have hCompactBox : ∀ a b : R3, IsCompact (closedBox3 a b) := by
    intro a b
    let B : ℝ := max (max (|a 0|) (|b 0|)) (max (max (|a 1|) (|b 1|)) (max (|a 2|) (|b 2|)))
    refine IsCompact.of_isClosed_subset (hCompactCube B) (hClosedBox a b) ?_
    intro x hx i
    have hxi := hx i
    have ha_le : |a i| ≤ B := by
      fin_cases i
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hb_le : |b i| ≤ B := by
      fin_cases i
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    exact abs_le.mpr ⟨by linarith [(abs_le.mp ha_le).1], by linarith [(abs_le.mp hb_le).2]⟩
  have hBoxCellSet : ∀ a b : R3, polyCellSet (boxPolyCell a b) = closedBox3 a b := by
    intro a b
    ext x
    simp only [polyCellSet, boxPolyCell, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, closedBox3, Set.mem_setOf_eq]
    have hInner : ∀ (d₀ d₁ d₂ : ℝ),
        inner ℝ (BraidClosure.mkR3 d₀ d₁ d₂) x = d₀ * x 0 + d₁ * x 1 + d₂ * x 2 := by
      intro d₀ d₁ d₂
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      change x 0 * d₀ + x 1 * d₁ + x 2 * d₂ = d₀ * x 0 + d₁ * x 1 + d₂ * x 2
      ring
    simp only [hInner]
    constructor
    · rintro ⟨h0b, h0a, h1b, h1a, h2b, h2a⟩ i
      fin_cases i <;> dsimp <;> constructor <;> linarith
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hIntBox : ∀ a b : R3, (∀ i : Fin 3, a i < b i) →
      interior (closedBox3 a b) = openBox3 a b ∧ (openBox3 a b).Nonempty := by
    intro a b hab
    refine ⟨?_, ?_⟩
    · apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
        intro i
        let v : R3 := WithLp.toLp 2 (fun j : Fin 3 => if j = i then ε / 4 else 0)
        have hv_norm : ‖v‖ < ε := by
          have hv_le : ‖v‖ ≤ 2 * (ε / 4) := by
            refine hNorm_le_two_sup v (ε / 4) (by linarith) (fun j => ?_)
            change |if j = i then ε / 4 else 0| ≤ ε / 4
            split_ifs
            · rw [abs_of_pos (by linarith)]
            · rw [abs_zero]; linarith
          linarith
        have h_plus : x + v ∈ closedBox3 a b :=
          interior_subset (hBall (by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv_norm))
        have h_minus : x - v ∈ closedBox3 a b :=
          interior_subset (hBall (by
            rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hv_norm))
        have hvi : v i = ε / 4 := by change (if i = i then ε / 4 else 0) = ε / 4; simp
        have h1 : a i ≤ (x - v) i := (h_minus i).1
        have h2 : (x + v) i ≤ b i := (h_plus i).2
        change a i ≤ x i - v i at h1; change x i + v i ≤ b i at h2
        rw [hvi] at h1 h2
        exact ⟨by linarith, by linarith⟩
      · exact interior_maximal (fun x hx i => ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩) (hOpenBox a b)
    · refine ⟨(1 / 2 : ℝ) • (a + b), fun i => ?_⟩
      have hi := hab i
      change a i < (1 / 2 : ℝ) * (a i + b i) ∧ (1 / 2 : ℝ) * (a i + b i) < b i
      exact ⟨by linarith, by linarith⟩
  have hBoxListPart : ∀ {α : Type} (L : List α) (lo hi : α → R3),
      L.Nodup →
      (∀ a ∈ L, ∀ i : Fin 3, lo a i < hi a i) →
      (∀ a ∈ L, ∀ b ∈ L, a ≠ b → Disjoint (openBox3 (lo a) (hi a)) (openBox3 (lo b) (hi b))) →
      IsCompact {x : R3 | ∃ a ∈ L, x ∈ closedBox3 (lo a) (hi a)} ∧
      IsPolyCellPartition {x : R3 | ∃ a ∈ L, x ∈ closedBox3 (lo a) (hi a)}
        (L.map (fun a => boxPolyCell (lo a) (hi a))) := by
    intro α L lo hi hNodup hLt hDisj
    refine ⟨?_, ?_, ?_, ?_⟩
    · induction L with
      | nil =>
        have hEq : {x : R3 | ∃ a ∈ ([] : List α), x ∈ closedBox3 (lo a) (hi a)} = ∅ := by
          ext x; simp
        rw [hEq]; exact isCompact_empty
      | cons a as ih =>
        rcases List.nodup_cons.mp hNodup with ⟨_, has_nd⟩
        have hEq : {x : R3 | ∃ b ∈ a :: as, x ∈ closedBox3 (lo b) (hi b)} =
            closedBox3 (lo a) (hi a) ∪ {x : R3 | ∃ b ∈ as, x ∈ closedBox3 (lo b) (hi b)} := by
          ext x; simp [List.mem_cons, or_and_right, exists_or]
        rw [hEq]
        exact (hCompactBox (lo a) (hi a)).union
          (ih has_nd (fun b hb => hLt b (List.mem_cons_of_mem a hb))
            (fun b hb c hc => hDisj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc)))
    · intro H hH
      rcases List.mem_map.mp hH with ⟨a, ha, rfl⟩
      rw [hBoxCellSet]
      obtain ⟨hIntEq, hNe⟩ := hIntBox (lo a) (hi a) (hLt a ha)
      rwa [hIntEq]
    · intro i j hij
      have hiL : i.val < L.length := by simpa using i.isLt
      have hjL : j.val < L.length := by simpa using j.isLt
      change Disjoint
        (interior (polyCellSet ((L.map (fun a => boxPolyCell (lo a) (hi a)))[i.val]'i.isLt)))
        (interior (polyCellSet ((L.map (fun a => boxPolyCell (lo a) (hi a)))[j.val]'j.isLt)))
      rw [List.getElem_map, List.getElem_map, hBoxCellSet, hBoxCellSet]
      rw [(hIntBox _ _ (hLt _ (List.getElem_mem hiL))).1,
          (hIntBox _ _ (hLt _ (List.getElem_mem hjL))).1]
      refine hDisj _ (List.getElem_mem hiL) _ (List.getElem_mem hjL) ?_
      intro hEq
      exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp hEq))
    · ext x
      simp only [List.mem_map]
      constructor
      · rintro ⟨a, ha, hx⟩
        exact ⟨boxPolyCell (lo a) (hi a), ⟨a, ha, rfl⟩, by rwa [hBoxCellSet]⟩
      · rintro ⟨H, ⟨a, ha, rfl⟩, hx⟩
        exact ⟨a, ha, by rwa [← hBoxCellSet]⟩
  have hAppendPart : ∀ {X₁ X₂ : Set R3} {L₁ L₂ : List PolyCell3},
      IsPolyCellPartition X₁ L₁ → IsPolyCellPartition X₂ L₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPolyCellPartition (X₁ ∪ X₂) (L₁ ++ L₂) := by
    intro X₁ X₂ L₁ L₂ hP₁ hP₂ hDisjInt
    have hSub₁ : ∀ H ∈ L₁, polyCellSet H ⊆ X₁ := fun H hH x hx => by
      rw [hP₁.2.2]; exact ⟨H, hH, hx⟩
    have hSub₂ : ∀ H ∈ L₂, polyCellSet H ⊆ X₂ := fun H hH x hx => by
      rw [hP₂.2.2]; exact ⟨H, hH, hx⟩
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
        have hi2 : i.val - L₁.length < L₂.length := by
          have := i.isLt; simp only [List.length_append] at this; omega
        have hj2 : j.val - L₁.length < L₂.length := by
          have := j.isLt; simp only [List.length_append] at this; omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hi),
            List.getElem_append_right (Nat.le_of_not_lt hj)]
        refine hP₂.2.1 ⟨i.val - L₁.length, hi2⟩ ⟨j.val - L₁.length, hj2⟩ ?_
        intro h; have hval : i.val - L₁.length = j.val - L₁.length := Fin.mk.inj h
        exact hij (Fin.ext (by omega))
    · ext x
      simp only [Set.mem_union, List.mem_append, hP₁.2.2, hP₂.2.2]
      constructor
      · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
        · exact ⟨H, Or.inl hH, hx⟩
        · exact ⟨H, Or.inr hH, hx⟩
      · rintro ⟨H, hH | hH, hx⟩
        · exact Or.inl ⟨H, hH, hx⟩
        · exact Or.inr ⟨H, hH, hx⟩

  have hFrameSlab : ∀ (a₀ b₀ : ℝ) (q : ℝ × ℝ) (r₁ r₂ : ℝ),
      a₀ < b₀ → 0 < r₁ → r₁ < r₂ →
      let S := {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧
        r₁ ≤ max (|x 1 - q.1|) (|x 2 - q.2|) ∧
        max (|x 1 - q.1|) (|x 2 - q.2|) ≤ r₂}
      IsCompact S ∧ ∃ cells : List PolyCell3, IsPolyCellPartition S cells := by
    intro a₀ b₀ q r₁ r₂ _ _ _
    let loF : Fin 4 → R3 := fun k =>
      match k.val with
      | 0 => BraidClosure.mkR3 a₀ (q.1 + r₁) (q.2 - r₂)
      | 1 => BraidClosure.mkR3 a₀ (q.1 - r₂) (q.2 - r₂)
      | 2 => BraidClosure.mkR3 a₀ (q.1 - r₁) (q.2 + r₁)
      | _ => BraidClosure.mkR3 a₀ (q.1 - r₁) (q.2 - r₂)
    let hiF : Fin 4 → R3 := fun k =>
      match k.val with
      | 0 => BraidClosure.mkR3 b₀ (q.1 + r₂) (q.2 + r₂)
      | 1 => BraidClosure.mkR3 b₀ (q.1 - r₁) (q.2 + r₂)
      | 2 => BraidClosure.mkR3 b₀ (q.1 + r₁) (q.2 + r₂)
      | _ => BraidClosure.mkR3 b₀ (q.1 + r₁) (q.2 - r₁)
    obtain ⟨hCompF, hPartF⟩ := hBoxListPart (List.finRange 4) loF hiF (List.nodup_finRange 4)
      (by intro k _ i; fin_cases k <;> fin_cases i <;> simp [loF, hiF, BraidClosure.mkR3] <;> linarith)
      (by
        intro k₁ _ k₂ _ hne; rw [Set.disjoint_left]; intro x hx₁ hx₂
        have hx1_1 := hx₁ 1; have hx1_2 := hx₁ 2; have hx2_1 := hx₂ 1; have hx2_2 := hx₂ 2
        fin_cases k₁ <;> fin_cases k₂ <;>
          simp [loF, hiF, BraidClosure.mkR3] at hne hx1_1 hx1_2 hx2_1 hx2_2 <;> linarith)
    have hSetEq : {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧
        r₁ ≤ max (|x 1 - q.1|) (|x 2 - q.2|) ∧
        max (|x 1 - q.1|) (|x 2 - q.2|) ≤ r₂} =
        {x : R3 | ∃ k ∈ List.finRange 4, x ∈ closedBox3 (loF k) (hiF k)} := by
      ext x
      simp only [List.mem_finRange, true_and]
      constructor
      · rintro ⟨hx0a, hx0b, hM_lo, hM_hi⟩
        have hx1_abs : |x 1 - q.1| ≤ r₂ := le_trans (le_max_left _ _) hM_hi
        have hx2_abs : |x 2 - q.1 + (q.1 - q.2)| ≤ r₂ := by
          have h2 : |x 2 - q.2| ≤ r₂ := le_trans (le_max_right _ _) hM_hi
          simpa using h2
        have hx2_abs' : |x 2 - q.2| ≤ r₂ := le_trans (le_max_right _ _) hM_hi
        rcases abs_le.mp hx1_abs with ⟨hx1_lo, hx1_hi⟩
        rcases abs_le.mp hx2_abs' with ⟨hx2_lo, hx2_hi⟩
        by_cases hE : q.1 + r₁ ≤ x 1
        · refine ⟨⟨0, by decide⟩, fun i => ?_⟩
          fin_cases i <;> simp [loF, hiF, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
        · by_cases hW : x 1 ≤ q.1 - r₁
          · refine ⟨⟨1, by decide⟩, fun i => ?_⟩
            fin_cases i <;> simp [loF, hiF, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
          · have hx2_big : r₁ ≤ |x 2 - q.2| := by
              rcases le_max_iff.mp hM_lo with h1 | h2
              · have : |x 1 - q.1| < r₁ := abs_lt.mpr ⟨by linarith, by linarith⟩; linarith
              · exact h2
            rcases le_abs.mp hx2_big with hN | hS
            · refine ⟨⟨2, by decide⟩, fun i => ?_⟩
              fin_cases i <;> simp [loF, hiF, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
            · refine ⟨⟨3, by decide⟩, fun i => ?_⟩
              fin_cases i <;> simp [loF, hiF, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
      · rintro ⟨k, hk⟩
        have h0 := hk 0; have h1 := hk 1; have h2 := hk 2
        fin_cases k <;> simp [loF, hiF, BraidClosure.mkR3] at h0 h1 h2
        · exact ⟨h0.1, h0.2,
            le_trans (by linarith : r₁ ≤ x 1 - q.1) (le_trans (le_abs_self _) (le_max_left _ _)),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
        · exact ⟨h0.1, h0.2,
            le_trans (by linarith : r₁ ≤ -(x 1 - q.1)) (le_trans (neg_le_abs _) (le_max_left _ _)),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
        · exact ⟨h0.1, h0.2,
            le_trans (by linarith : r₁ ≤ x 2 - q.2) (le_trans (le_abs_self _) (le_max_right _ _)),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
        · exact ⟨h0.1, h0.2,
            le_trans (by linarith : r₁ ≤ -(x 2 - q.2)) (le_trans (neg_le_abs _) (le_max_right _ _)),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
    rw [hSetEq]
    exact ⟨hCompF, _, hPartF⟩

  have hCompEndShell : ∀ (c_lo c_hi r₁ r₂ : ℝ),
      0 < c_lo → c_lo < c_hi → 0 < r₁ → r₁ < r₂ →
      IsCompact {x : R3 | x ∈ sqTubeShellDom c_hi p r₁ r₂ ∧ c_lo ≤ |x 0|} ∧
      ∃ cells : List PolyCell3,
        IsPolyCellPartition {x : R3 | x ∈ sqTubeShellDom c_hi p r₁ r₂ ∧ c_lo ≤ |x 0|} cells := by
    intro c_lo c_hi r₁ r₂ hclo hclohi hr₁ hr₁₂
    let E_neg := {y : R3 | -c_hi ≤ y 0 ∧ y 0 ≤ -c_lo ∧
      r₁ ≤ max (|y 1 - p.1|) (|y 2 - p.2|) ∧ max (|y 1 - p.1|) (|y 2 - p.2|) ≤ r₂}
    let E_pos := {y : R3 | c_lo ≤ y 0 ∧ y 0 ≤ c_hi ∧
      r₁ ≤ max (|y 1 - p.1|) (|y 2 - p.2|) ∧ max (|y 1 - p.1|) (|y 2 - p.2|) ≤ r₂}
    obtain ⟨hComp_neg, cells_neg, hPart_neg⟩ :=
      hFrameSlab (-c_hi) (-c_lo) p r₁ r₂ (by linarith) hr₁ hr₁₂
    obtain ⟨hComp_pos, cells_pos, hPart_pos⟩ :=
      hFrameSlab c_lo c_hi p r₁ r₂ hclohi hr₁ hr₁₂
    have hDisj_np : Disjoint E_neg E_pos := by
      rw [Set.disjoint_left]
      intro y hneg hpos
      linarith [hneg.2.1, hpos.1, hclo]
    have hEq : {x : R3 | x ∈ sqTubeShellDom c_hi p r₁ r₂ ∧ c_lo ≤ |x 0|} = E_neg ∪ E_pos := by
      ext y
      simp only [sqTubeShellDom, E_neg, E_pos, Set.mem_union, Set.mem_setOf_eq]
      constructor
      · rintro ⟨⟨hy0_hi, hr_lo, hr_hi⟩, hy0_lo⟩
        rcases abs_le.mp hy0_hi with ⟨h0a, h0b⟩
        rcases le_abs.mp hy0_lo with hpos | hneg
        · exact Or.inr ⟨hpos, h0b, hr_lo, hr_hi⟩
        · exact Or.inl ⟨h0a, by linarith, hr_lo, hr_hi⟩
      · rintro (⟨h0a, h0b, hr_lo, hr_hi⟩ | ⟨h0a, h0b, hr_lo, hr_hi⟩)
        · exact ⟨⟨abs_le.mpr ⟨h0a, by linarith⟩, hr_lo, hr_hi⟩,
            le_trans (by linarith) (neg_le_abs (y 0))⟩
        · exact ⟨⟨abs_le.mpr ⟨by linarith, h0b⟩, hr_lo, hr_hi⟩,
            le_trans h0a (le_abs_self (y 0))⟩
    rw [hEq]
    exact ⟨hComp_neg.union hComp_pos, cells_neg ++ cells_pos,
      hAppendPart hPart_neg hPart_pos (hDisj_np.mono interior_subset interior_subset)⟩

  have hHalfShellEq1 : ∀ (c δ : ℝ),
      sqTubeHalfShellDom c p r₀ δ 1 = sqTubeShellDom c p r₀ (r₀ + δ) := by
    intro c δ; ext x
    simp only [sqTubeHalfShellDom, sqTubeShellDom, one_mul, Set.mem_setOf_eq]
    exact ⟨fun ⟨h0, hlo, hhi⟩ => ⟨h0, by linarith, by linarith⟩,
      fun ⟨h0, hlo, hhi⟩ => ⟨h0, by linarith, by linarith⟩⟩

  have hHalfShellEqNeg1 : ∀ (c δ : ℝ),
      sqTubeHalfShellDom c p r₀ δ (-1) = sqTubeShellDom c p (r₀ - δ) r₀ := by
    intro c δ; ext x
    simp only [sqTubeHalfShellDom, sqTubeShellDom, Set.mem_setOf_eq]
    exact ⟨fun ⟨h0, hlo, hhi⟩ => ⟨h0, by linarith, by linarith⟩,
      fun ⟨h0, hlo, hhi⟩ => ⟨h0, by linarith, by linarith⟩⟩

  have hHalfSubShell : ∀ (c δ : ℝ),
      sqTubeHalfShellDom c p r₀ δ σ ⊆ sqTubeShellDom c p (r₀ - δ) (r₀ + δ) := by
    intro c δ x ⟨hx0, hlo, hhi⟩
    rcases hσ with rfl | rfl
    · exact ⟨hx0, by linarith, by linarith⟩
    · exact ⟨hx0, by linarith, by linarith⟩

  have hDomSubHalf : ∀ (c δ : ℝ), 0 ≤ δ → sqTubeDom c p r₀ ⊆ sqTubeHalfShellDom c p r₀ δ σ := by
    intro c δ hδ x ⟨hx0, hxr⟩
    refine ⟨hx0, ?_, ?_⟩
    · change 0 ≤ σ * (max (|x 1 - p.1|) (|x 2 - p.2|) - r₀)
      rw [hxr, sub_self, mul_zero]
    · change σ * (max (|x 1 - p.1|) (|x 2 - p.2|) - r₀) ≤ δ
      rw [hxr, sub_self, mul_zero]
      exact hδ

  
  have hSqFlarePos_props : ∀ M₀ Mp t : ℝ, 0 ≤ t →
      0 ≤ annSqFlarePos M₀ Mp t ∧
      (t = 0 → annSqFlarePos M₀ Mp t = 0) ∧
      annSqFlarePos Mp M₀ (annSqFlarePos M₀ Mp t) = t := by
    intro M₀ Mp t ht
    unfold annSqFlarePos
    refine ⟨le_trans (by linarith) (le_max_left _ _), ?_, ?_⟩
    · rintro rfl
      have hm : min ((2 : ℝ) * 0) (0 + Mp - M₀) ≤ 0 := le_trans (min_le_left _ _) (by norm_num)
      simpa using max_eq_left hm
    · rcases le_total (Mp - M₀) (-(1 / 2 : ℝ) * t) with h1 | h1
      · have hm1 : min (2 * t) (t + Mp - M₀) = t + Mp - M₀ := min_eq_right (by linarith)
        have hx1 : max ((1 / 2 : ℝ) * t) (min (2 * t) (t + Mp - M₀)) = (1 / 2 : ℝ) * t := by
          rw [hm1]; exact max_eq_left (by linarith)
        rw [hx1]
        have hm2 : min (2 * ((1 / 2 : ℝ) * t)) ((1 / 2 : ℝ) * t + M₀ - Mp) = t := by
          have : 2 * ((1 / 2 : ℝ) * t) = t := by ring
          rw [this]; exact min_eq_left (by linarith)
        rw [hm2]; exact max_eq_right (by linarith)
      · rcases le_total (Mp - M₀) t with h2 | h2
        · have hm1 : min (2 * t) (t + Mp - M₀) = t + Mp - M₀ := min_eq_right (by linarith)
          have hx1 : max ((1 / 2 : ℝ) * t) (min (2 * t) (t + Mp - M₀)) = t + Mp - M₀ := by
            rw [hm1]; exact max_eq_right (by linarith)
          rw [hx1]
          have hsub : (t + Mp - M₀) + M₀ - Mp = t := by ring
          rw [hsub]
          have hm2 : min (2 * (t + Mp - M₀)) t = t := min_eq_right (by linarith)
          rw [hm2]; exact max_eq_right (by linarith)
        · have hm1 : min (2 * t) (t + Mp - M₀) = 2 * t := min_eq_left (by linarith)
          have hx1 : max ((1 / 2 : ℝ) * t) (min (2 * t) (t + Mp - M₀)) = 2 * t := by
            rw [hm1]; exact max_eq_right (by linarith)
          rw [hx1]
          have hm2 : min (2 * (2 * t)) (2 * t + M₀ - Mp) = 2 * t + M₀ - Mp :=
            min_eq_right (by linarith)
          rw [hm2]
          have hhalf : (1 / 2 : ℝ) * (2 * t) = t := by ring
          rw [hhalf]; exact max_eq_left (by linarith)

  have hSqFlareCoord_props : ∀ M₀ Mp t : ℝ,
      |annSqFlareCoord M₀ Mp t| = annSqFlarePos M₀ Mp (|t|) ∧
      annSqFlareCoord Mp M₀ (annSqFlareCoord M₀ Mp t) = t ∧
      annSqFlareCoord M₀ M₀ t = t := by
    intro M₀ Mp t
    have h0_fwd := (hSqFlarePos_props M₀ Mp 0 le_rfl).2.1 rfl
    have h0_inv := (hSqFlarePos_props Mp M₀ 0 le_rfl).2.1 rfl
    have h0_id := (hSqFlarePos_props M₀ M₀ 0 le_rfl).2.1 rfl
    rcases le_total 0 t with ht | ht
    · obtain ⟨hnonneg, _, hinv⟩ := hSqFlarePos_props M₀ Mp t ht
      have heq : annSqFlareCoord M₀ Mp t = annSqFlarePos M₀ Mp t := by
        unfold annSqFlareCoord
        rw [max_eq_right ht, max_eq_left (by linarith : -t ≤ 0), h0_fwd, sub_zero]
      rw [heq, abs_of_nonneg ht, abs_of_nonneg hnonneg]
      refine ⟨rfl, ?_, ?_⟩
      · unfold annSqFlareCoord
        rw [max_eq_right hnonneg, max_eq_left (by linarith : -annSqFlarePos M₀ Mp t ≤ 0),
          h0_inv, sub_zero, hinv]
      · unfold annSqFlareCoord
        rw [max_eq_right ht, max_eq_left (by linarith : -t ≤ 0), h0_id, sub_zero]
        unfold annSqFlarePos
        have hsub : t + M₀ - M₀ = t := by ring
        rw [hsub, min_eq_right (by linarith), max_eq_right (by linarith)]
    · obtain ⟨hnonneg, _, hinv⟩ := hSqFlarePos_props M₀ Mp (-t) (by linarith)
      have heq : annSqFlareCoord M₀ Mp t = -annSqFlarePos M₀ Mp (-t) := by
        unfold annSqFlareCoord
        rw [max_eq_left ht, max_eq_right (by linarith : 0 ≤ -t), h0_fwd, zero_sub]
      rw [heq, abs_neg, abs_of_nonpos ht, abs_of_nonneg hnonneg]
      refine ⟨rfl, ?_, ?_⟩
      · unfold annSqFlareCoord
        rw [max_eq_left (by linarith : -annSqFlarePos M₀ Mp (-t) ≤ 0),
          neg_neg, max_eq_right hnonneg, h0_inv, zero_sub, hinv, neg_neg]
      · unfold annSqFlareCoord
        rw [max_eq_left ht, max_eq_right (by linarith : 0 ≤ -t), h0_id, zero_sub]
        unfold annSqFlarePos
        have hsub : -t + M₀ - M₀ = -t := by ring
        rw [hsub, min_eq_right (by linarith), max_eq_right (by linarith), neg_neg]

  have hSqFlareMax : ∀ M₀ Mp x₁ x₂ : ℝ,
      0 ≤ M₀ → (1 / 2 : ℝ) * M₀ ≤ Mp → Mp ≤ 2 * M₀ →
      max (|x₁|) (|x₂|) = M₀ →
      max (|annSqFlareCoord M₀ Mp x₁|) (|annSqFlareCoord M₀ Mp x₂|) = Mp := by
    intro M₀ Mp x₁ x₂ _ hMp_lo hMp_hi hMax
    rw [(hSqFlareCoord_props M₀ Mp x₁).1, (hSqFlareCoord_props M₀ Mp x₂).1]
    have hMono : ∀ a b : ℝ, a ≤ b → annSqFlarePos M₀ Mp a ≤ annSqFlarePos M₀ Mp b := by
      intro a b hab
      unfold annSqFlarePos
      exact max_le_max (by linarith) (min_le_min (by linarith) (by linarith))
    have hAtM : annSqFlarePos M₀ Mp M₀ = Mp := by
      unfold annSqFlarePos
      have hsub : M₀ + Mp - M₀ = Mp := by ring
      rw [hsub, min_eq_right hMp_hi, max_eq_right hMp_lo]
    rcases le_total (|x₁|) (|x₂|) with h12 | h21
    · have hM2 : |x₂| = M₀ := by rw [← hMax, max_eq_right h12]
      rw [max_eq_right (hMono _ _ h12), hM2, hAtM]
    · have hM1 : |x₁| = M₀ := by rw [← hMax, max_eq_left h21]
      rw [max_eq_left (hMono _ _ h21), hM1, hAtM]

  have hProj_props : ∀ (c ε : ℝ), ε ≤ r₀ / 4 →
      ∀ x ∈ sqTubeShellDom c p (r₀ - ε) (r₀ + ε),
        (annSqTubeProj p r₀ x) 0 = x 0 ∧
        annSqTubeProj p r₀ x ∈ sqTubeDom c p r₀ ∧
        (max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ → annSqTubeProj p r₀ x = x) := by
    intro c ε hε_hi x ⟨hx0, hlo, hhi⟩
    set M₀ := max (|x 1 - p.1|) (|x 2 - p.2|)
    refine ⟨rfl, ⟨hx0, ?_⟩, ?_⟩
    · unfold annSqTubeProj
      rw [hMkR3_1, hMkR3_2, add_sub_cancel_left, add_sub_cancel_left]
      exact hSqFlareMax M₀ r₀ (x 1 - p.1) (x 2 - p.2)
        (by linarith) (by linarith) (by linarith) rfl
    · intro hMr₀
      ext i; fin_cases i
      · rfl
      · change p.1 + annSqFlareCoord M₀ r₀ (x 1 - p.1) = x 1
        rw [hMr₀, (hSqFlareCoord_props r₀ r₀ (x 1 - p.1)).2.2]; ring
      · change p.2 + annSqFlareCoord M₀ r₀ (x 2 - p.2) = x 2
        rw [hMr₀, (hSqFlareCoord_props r₀ r₀ (x 2 - p.2)).2.2]; ring

  have hShellPt_props : ∀ (c : ℝ), ∀ u ∈ sqTubeDom c p r₀, ∀ t : ℝ, |t| ≤ r₀ / 4 →
      (annShellPt p r₀ u t) 0 = u 0 ∧
      max (|(annShellPt p r₀ u t) 1 - p.1|) (|(annShellPt p r₀ u t) 2 - p.2|) = r₀ + t := by
    intro c u ⟨_, hur⟩ t ht
    rcases abs_le.mp ht with ⟨ht_lo, ht_hi⟩
    refine ⟨rfl, ?_⟩
    unfold annShellPt
    rw [hMkR3_1, hMkR3_2, add_sub_cancel_left, add_sub_cancel_left]
    exact hSqFlareMax r₀ (r₀ + t) (u 1 - p.1) (u 2 - p.2)
      (le_of_lt hr₀_pos) (by linarith) (by linarith) hur

  have hShellPt_zero : ∀ u : R3, annShellPt p r₀ u 0 = u := by
    intro u
    ext i; fin_cases i
    · rfl
    · change p.1 + annSqFlareCoord r₀ (r₀ + 0) (u 1 - p.1) = u 1
      rw [add_zero, (hSqFlareCoord_props r₀ r₀ (u 1 - p.1)).2.2]; ring
    · change p.2 + annSqFlareCoord r₀ (r₀ + 0) (u 2 - p.2) = u 2
      rw [add_zero, (hSqFlareCoord_props r₀ r₀ (u 2 - p.2)).2.2]; ring

  have hShellPt_roundtrip : ∀ x : R3,
      annShellPt p r₀ (annSqTubeProj p r₀ x) (max (|x 1 - p.1|) (|x 2 - p.2|) - r₀) = x := by
    intro x
    set M₀ := max (|x 1 - p.1|) (|x 2 - p.2|)
    have hsub : r₀ + (M₀ - r₀) = M₀ := by ring
    ext i; fin_cases i
    · rfl
    · change p.1 + annSqFlareCoord r₀ (r₀ + (M₀ - r₀))
        (p.1 + annSqFlareCoord M₀ r₀ (x 1 - p.1) - p.1) = x 1
      rw [hsub, add_sub_cancel_left, (hSqFlareCoord_props M₀ r₀ (x 1 - p.1)).2.1]
      ring
    · change p.2 + annSqFlareCoord r₀ (r₀ + (M₀ - r₀))
        (p.2 + annSqFlareCoord M₀ r₀ (x 2 - p.2) - p.2) = x 2
      rw [hsub, add_sub_cancel_left, (hSqFlareCoord_props M₀ r₀ (x 2 - p.2)).2.1]
      ring

  have hShellPt_inj_u : ∀ (u₁ u₂ : R3) (t : ℝ),
      annShellPt p r₀ u₁ t = annShellPt p r₀ u₂ t → u₁ = u₂ := by
    intro u₁ u₂ t hEq
    have h0 : u₁ 0 = u₂ 0 := by
      change (annShellPt p r₀ u₁ t) 0 = (annShellPt p r₀ u₂ t) 0
      rw [hEq]
    have h1_raw : p.1 + annSqFlareCoord r₀ (r₀ + t) (u₁ 1 - p.1) =
        p.1 + annSqFlareCoord r₀ (r₀ + t) (u₂ 1 - p.1) := by
      change (annShellPt p r₀ u₁ t) 1 = (annShellPt p r₀ u₂ t) 1
      rw [hEq]
    have h2_raw : p.2 + annSqFlareCoord r₀ (r₀ + t) (u₁ 2 - p.2) =
        p.2 + annSqFlareCoord r₀ (r₀ + t) (u₂ 2 - p.2) := by
      change (annShellPt p r₀ u₁ t) 2 = (annShellPt p r₀ u₂ t) 2
      rw [hEq]
    have h1_fl : annSqFlareCoord r₀ (r₀ + t) (u₁ 1 - p.1) =
        annSqFlareCoord r₀ (r₀ + t) (u₂ 1 - p.1) := by linarith
    have h2_fl : annSqFlareCoord r₀ (r₀ + t) (u₁ 2 - p.2) =
        annSqFlareCoord r₀ (r₀ + t) (u₂ 2 - p.2) := by linarith
    have h1_inv := congrArg (annSqFlareCoord (r₀ + t) r₀) h1_fl
    rw [(hSqFlareCoord_props r₀ (r₀ + t) (u₁ 1 - p.1)).2.1,
        (hSqFlareCoord_props r₀ (r₀ + t) (u₂ 1 - p.1)).2.1] at h1_inv
    have h2_inv := congrArg (annSqFlareCoord (r₀ + t) r₀) h2_fl
    rw [(hSqFlareCoord_props r₀ (r₀ + t) (u₁ 2 - p.2)).2.1,
        (hSqFlareCoord_props r₀ (r₀ + t) (u₂ 2 - p.2)).2.1] at h2_inv
    ext i; fin_cases i <;> dsimp
    · exact h0
    · linarith
    · linarith

  
  have hClosed_D1 : IsClosed D₁ :=
    (isClosed_le (hCont_coord 0).abs continuous_const).inter
      (isClosed_eq hCont_rp continuous_const)
  have hClosed_Dout : IsClosed D_out :=
    (isClosed_le (hCont_coord 0).abs continuous_const).inter
      (isClosed_eq hCont_rp continuous_const)
  have hComp_Dout : IsCompact D_out := by
    let B : ℝ := c_out + |p.1| + |p.2| + r₀ + 1
    refine IsCompact.of_isClosed_subset (hCompactCube B) hClosed_Dout ?_
    rintro x ⟨hx0, hxr⟩ i
    have h1 : |x 1 - p.1| ≤ r₀ := by rw [← hxr]; exact le_max_left _ _
    have h2 : |x 2 - p.2| ≤ r₀ := by rw [← hxr]; exact le_max_right _ _
    have hp1 : 0 ≤ |p.1| := abs_nonneg _
    have hp2 : 0 ≤ |p.2| := abs_nonneg _
    fin_cases i
    · change |x 0| ≤ B; dsimp [B]; linarith
    · change |x 1| ≤ B
      have htri : |x 1| ≤ |x 1 - p.1| + |p.1| := by
        calc |x 1| = |(x 1 - p.1) + p.1| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      dsimp [B]; linarith
    · change |x 2| ≤ B
      have htri : |x 2| ≤ |x 2 - p.2| + |p.2| := by
        calc |x 2| = |(x 2 - p.2) + p.2| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      dsimp [B]; linarith

  let D_end : Set R3 := {x : R3 | x ∈ D_out ∧ c_a ≤ |x 0|}
  have hClosed_Dend : IsClosed D_end :=
    hClosed_Dout.inter (isClosed_le continuous_const (hCont_coord 0).abs)
  have hDout_union : D_out = D₁ ∪ D_end := by
    ext x
    constructor
    · intro hx
      rcases le_or_gt (|x 0|) c₁ with hle | hgt
      · exact Or.inl ⟨hle, hx.2⟩
      · exact Or.inr ⟨hx, by linarith⟩
    · rintro (hx | hx)
      · exact ⟨by linarith [hx.1], hx.2⟩
      · exact hx.1

  have hSub_Dend_Edom : D_end ⊆ E_dom :=
    fun x ⟨hx_out, hx_ca⟩ => ⟨hDomSubHalf c_out ε₁ (le_of_lt hε₁_pos) hx_out, hx_ca⟩

  have hEq_fext_Dend : ∀ x ∈ D_end, f_ext x = h_col x := by
    intro x ⟨hx_out, hx_ca⟩
    dsimp only [f_ext]
    split_ifs with hle
    · exact hAgree_col x ⟨hle, hx_out.2⟩ hx_ca
    · rfl

  have hCont_fext : ContinuousOn f_ext D_out := by
    have hCont1 : ContinuousOn f_ext D₁ :=
      hPA_f.2.2.1.congr (fun x hx => by dsimp only [f_ext]; exact if_pos hx.1)
    have hCont2 : ContinuousOn f_ext D_end :=
      (hPA_col.1.mono hSub_Dend_Edom).congr (fun x hx => hEq_fext_Dend x hx)
    rw [hDout_union]
    exact ContinuousOn.union_of_isClosed hCont1 hCont2 hClosed_D1 hClosed_Dend

  have hComp_T : IsCompact T := hComp_Dout.image_of_continuousOn hCont_fext

  let D_cb : Set R3 := {x : R3 | x ∈ D₁ ∧ |x 0| ≤ c_b}
  let K_mid : Set R3 := f_A '' D_cb
  have hClosed_Dcb : IsClosed D_cb :=
    hClosed_D1.inter (isClosed_le (hCont_coord 0).abs continuous_const)
  have hComp_Dcb : IsCompact D_cb :=
    IsCompact.of_isClosed_subset hComp_Dout hClosed_Dcb
      (fun _ ⟨hx_D1, _⟩ => ⟨by linarith [hx_D1.1], hx_D1.2⟩)
  have hComp_Kmid : IsCompact K_mid :=
    hComp_Dcb.image_of_continuousOn (hPA_f.2.2.1.mono fun _ hx => hx.1)
  have hSub_Kmid : K_mid ⊆ O_sup ∩ T := by
    rintro y ⟨x, ⟨hx_D1, hx_cb⟩, rfl⟩
    refine ⟨hMid_in_Osup x hx_D1 hx_cb, ⟨x, ⟨by linarith [hx_D1.1], hx_D1.2⟩, ?_⟩⟩
    dsimp only [f_ext]
    exact if_pos hx_D1.1

  have hComp_Edom : IsCompact E_dom := by
    let B : ℝ := c_out + |p.1| + |p.2| + r₀ + ε₁ + 1
    have hCont_sh : Continuous (fun x : R3 => σ * (max (|x 1 - p.1|) (|x 2 - p.2|) - r₀)) :=
      continuous_const.mul (hCont_rp.sub continuous_const)
    have hClosed_Edom : IsClosed E_dom := by
      have hEq_Edom : E_dom =
          ({x : R3 | |x 0| ≤ c_out} ∩
            ({x : R3 | 0 ≤ σ * (max (|x 1 - p.1|) (|x 2 - p.2|) - r₀)} ∩
             {x : R3 | σ * (max (|x 1 - p.1|) (|x 2 - p.2|) - r₀) ≤ ε₁})) ∩
          {x : R3 | c_a ≤ |x 0|} := rfl
      rw [hEq_Edom]
      exact ((isClosed_le (hCont_coord 0).abs continuous_const).inter
        ((isClosed_le continuous_const hCont_sh).inter
          (isClosed_le hCont_sh continuous_const))).inter
        (isClosed_le continuous_const (hCont_coord 0).abs)
    refine IsCompact.of_isClosed_subset (hCompactCube B) hClosed_Edom ?_
    rintro x ⟨hx_half, _⟩ i
    have hx_sh := hHalfSubShell c_out ε₁ hx_half
    have h1 : |x 1 - p.1| ≤ r₀ + ε₁ := le_trans (le_max_left _ _) hx_sh.2.2
    have h2 : |x 2 - p.2| ≤ r₀ + ε₁ := le_trans (le_max_right _ _) hx_sh.2.2
    have hp1 : 0 ≤ |p.1| := abs_nonneg _
    have hp2 : 0 ≤ |p.2| := abs_nonneg _
    fin_cases i
    · change |x 0| ≤ B; have := hx_sh.1; dsimp [B]; linarith
    · change |x 1| ≤ B
      have htri : |x 1| ≤ |x 1 - p.1| + |p.1| := by
        calc |x 1| = |(x 1 - p.1) + p.1| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      dsimp [B]; linarith
    · change |x 2| ≤ B
      have htri : |x 2| ≤ |x 2 - p.2| + |p.2| := by
        calc |x 2| = |(x 2 - p.2) + p.2| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      dsimp [B]; linarith

  have hNe_Edom : E_dom.Nonempty := by
    refine ⟨BraidClosure.mkR3 c_a (p.1 + r₀) p.2, ?_, ?_⟩
    · apply hDomSubHalf c_out ε₁ (le_of_lt hε₁_pos)
      refine ⟨?_, ?_⟩
      · change |c_a| ≤ c_out; rw [abs_of_pos hca_pos]; linarith
      · change max (|p.1 + r₀ - p.1|) (|p.2 - p.2|) = r₀
        rw [add_sub_cancel_left, sub_self, abs_zero, abs_of_pos hr₀_pos,
          max_eq_left (le_of_lt hr₀_pos)]
    · change c_a ≤ |c_a|; rw [abs_of_pos hca_pos]

  
  
  
  have hPA4_const : ∀ c : ℝ, IsLatticePA4 (fun _ => c) := by
    intro c
    have hEq : (fun _ : R3 × ℝ => c) = (fun q : R3 × ℝ => inner ℝ (0 : R3) q.1 + 0 * q.2 + c) := by
      funext q; simp
    rw [hEq]
    exact IsLatticePA4.aff 0 0 c

  have hPA4_coord3 : ∀ i : Fin 3, IsLatticePA4 (fun q : R3 × ℝ => q.1 i) := by
    intro i
    let e_i : R3 := BraidClosure.mkR3
      (if i.val = 0 then 1 else 0) (if i.val = 1 then 1 else 0) (if i.val = 2 then 1 else 0)
    have hEq : (fun q : R3 × ℝ => q.1 i) = (fun q : R3 × ℝ => inner ℝ e_i q.1 + 0 * q.2 + 0) := by
      funext q
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      fin_cases i <;> simp [e_i, BraidClosure.mkR3]
    rw [hEq]
    exact IsLatticePA4.aff e_i 0 0

  have hPA4_coord4 : IsLatticePA4 (fun q : R3 × ℝ => q.2) := by
    have hEq : (fun q : R3 × ℝ => q.2) = (fun q : R3 × ℝ => inner ℝ (0 : R3) q.1 + 1 * q.2 + 0) := by
      funext q; simp
    rw [hEq]
    exact IsLatticePA4.aff 0 1 0

  have hPA4_neg : ∀ {f : R3 × ℝ → ℝ}, IsLatticePA4 f → IsLatticePA4 (fun q => -f q) := by
    intro f hf
    simpa only [neg_one_mul] using IsLatticePA4.smul (-1) hf

  have hPA4_abs : ∀ {f : R3 × ℝ → ℝ}, IsLatticePA4 f → IsLatticePA4 (fun q => |f q|) := by
    intro f hf
    have hEq : (fun q : R3 × ℝ => |f q|) = (fun q : R3 × ℝ => max (f q) (-f q)) := by
      funext q; exact abs_eq_max_neg
    rw [hEq]
    exact IsLatticePA4.max hf (hPA4_neg hf)

  have hComp4_vec : ∀ {F G : R3 × ℝ → R3 × ℝ},
      IsLatticePA4Vec F → IsLatticePA4Vec G → IsLatticePA4Vec (fun q => G (F q)) :=
    fun {F G} hF hG =>
      ⟨fun i => hComp4 F (fun q => (G q).1 i) hF (hG.1 i),
       hComp4 F (fun q => (G q).2) hF hG.2⟩

  obtain ⟨charts, hCharts_valid, hCharts_cov⟩ :=
    annulus_mid_band_4d_chart_cover hFarkas M O_sup T K_mid
      hComp_M hOpen_Osup hComp_T hComp_Kmid hSub_Kmid hT_bdry hOsup_bdry_sub hCharts

  let Φ_list : List AnnBdryChart4D → R3 → ℝ :=
    fun L => L.foldr (fun ch acc y => max (acc y) (ch.hat y)) (fun _ => 0)

  have hΦ_list_ge : ∀ (L : List AnnBdryChart4D) (ch : AnnBdryChart4D) (y : R3),
      ch ∈ L → ch.hat y ≤ Φ_list L y := by
    intro L
    induction L with
    | nil => intro _ _ h; cases h
    | cons hd tl ih =>
      intro ch y hmem
      change ch.hat y ≤ max (Φ_list tl y) (hd.hat y)
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact le_max_right _ _
      · exact le_trans (ih ch y htl) (le_max_left _ _)

  have hT_sub_M : T ⊆ M := fun _ hy => (hT_bdry hy).1

  have hBlister_zero : annBlister4 M T (fun _ => 0) = M ×ˢ {(0 : ℝ)} := by
    ext q
    simp only [annBlister4, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Set.mem_setOf_eq]
    exact ⟨fun h => h.elim id (fun ⟨hqT, h0, hle0⟩ => ⟨hT_sub_M hqT, le_antisymm hle0 h0⟩),
      fun h => Or.inl h⟩

  have hInd_blister : ∀ L : List AnnBdryChart4D,
      (∀ ch ∈ L, ValidAnnBdryChart4D M O_sup T ch) →
      IsLatticePA4 (fun q => Φ_list L q.1) ∧
      (∀ y : R3, 0 ≤ Φ_list L y ∧ Φ_list L y ≤ 1 / 2) ∧
      (∀ y : R3, y ∉ O_sup → Φ_list L y = 0) ∧
      ∃ G G_inv : R3 × ℝ → R3 × ℝ,
        IsLatticePA4Vec G ∧
        IsLatticePA4Vec G_inv ∧
        Set.BijOn G (M ×ˢ {(0 : ℝ)}) (annBlister4 M T (Φ_list L)) ∧
        (∀ q ∈ M ×ˢ {(0 : ℝ)}, G_inv (G q) = q) ∧
        (∀ q ∈ annBlister4 M T (Φ_list L), G (G_inv q) = q) ∧
        (∀ q : R3 × ℝ, q.1 ∉ O_sup → G q = q ∧ G_inv q = q) ∧
        (∀ b ∈ T, G (b, 0) = (b, Φ_list L b)) := by
    intro L
    induction L with
    | nil =>
      intro _
      refine ⟨hPA4_const 0,
        fun _ => ⟨show (0 : ℝ) ≤ 0 from le_rfl, show (0 : ℝ) ≤ 1 / 2 by norm_num⟩,
        fun _ _ => rfl,
        id, id, ⟨hPA4_coord3, hPA4_coord4⟩, ⟨hPA4_coord3, hPA4_coord4⟩, ?_, ?_, ?_, ?_, ?_⟩
      · rw [show Φ_list [] = (fun _ => 0) from rfl, hBlister_zero]
        exact Set.bijOn_id _
      · intro _ _; rfl
      · intro _ _; rfl
      · intro _ _; exact ⟨rfl, rfl⟩
      · intro _ _; rfl
    | cons ch tl ih =>
      intro hVal
      have hVal_ch : ValidAnnBdryChart4D M O_sup T ch := hVal ch List.mem_cons_self
      obtain ⟨_, hU_sub, _, _, _, _, _, _, _, _, hPA_hat, hBd_hat, hZero_hat, _⟩ :=
        hVal ch List.mem_cons_self
      obtain ⟨hPA_tl, hBd_tl, hOut_tl, G_tl, G_tl_inv, hPA_Gtl, hPA_Gtlinv,
        hBij_tl, hLeft_tl, hRight_tl, hFix_tl, hTop_tl⟩ :=
        ih (fun ch' hmem => hVal ch' (List.mem_cons_of_mem ch hmem))
      obtain ⟨G_st, G_st_inv, hPA_Gst, hPA_Gstinv, hBij_st, hLeft_st, hRight_st,
        hFix_st, hTop_st⟩ :=
        connelly_4d_blister_single_step_push M O_sup T (Φ_list tl) ch
          hComp_M hComp_T hT_bdry hVal_ch hPA_tl hBd_tl
      refine ⟨IsLatticePA4.max hPA_tl hPA_hat,
        fun y => ⟨le_trans (hBd_tl y).1 (le_max_left _ _),
          max_le (hBd_tl y).2 (hBd_hat y).2⟩,
        ?_, fun q => G_st (G_tl q), fun q => G_tl_inv (G_st_inv q),
        hComp4_vec hPA_Gtl hPA_Gst, hComp4_vec hPA_Gstinv hPA_Gtlinv,
        hBij_st.comp hBij_tl, ?_, ?_, ?_, ?_⟩
      · intro y hy_not
        change max (Φ_list tl y) (ch.hat y) = 0
        have hy_not_V : y ∉ {z : R3 | ∀ i : Fin 3, |z i - ch.y₀ i| < ch.ρ} :=
          fun hyV => hy_not (hU_sub (fun i => le_of_lt (hyV i)))
        rw [hOut_tl y hy_not, hZero_hat y hy_not_V, max_self]
      · intro q hq
        dsimp only
        rw [hLeft_st (G_tl q) (hBij_tl.mapsTo hq), hLeft_tl q hq]
      · intro q hq
        dsimp only
        rcases hBij_st.surjOn hq with ⟨w, hw, rfl⟩
        rw [hLeft_st w hw, hRight_tl w hw]
      · intro q hq_not
        dsimp only
        have htl_eq := hFix_tl q hq_not
        have hst_eq := hFix_st q hq_not
        refine ⟨?_, ?_⟩
        · rw [htl_eq.1, hst_eq.1]
        · rw [hst_eq.2, htl_eq.2]
      · intro b hb
        dsimp only
        rw [hTop_tl b hb]
        exact hTop_st b hb

  obtain ⟨hPA_Φtot, hBd_Φtot, hOut_Φtot, G_tot, G_tot_inv,
    _, hPA_Gtot_inv, hBij_Gtot, hLeft_Gtot, hRight_Gtot, hFix_Gtot, hTop_Gtot⟩ :=
    hInd_blister charts hCharts_valid
  let Φ_tot : R3 → ℝ := Φ_list charts

  have hΦtot_on_cb : ∀ u ∈ D₁, |u 0| ≤ c_b → Φ_tot (f_A u) = 1 / 2 := by
    intro u hu_D1 hu_cb
    have hy_Kmid : f_A u ∈ K_mid := ⟨u, ⟨hu_D1, hu_cb⟩, rfl⟩
    obtain ⟨ch, hch_mem, hch_half⟩ := hCharts_cov (f_A u) hy_Kmid
    have hge : 1 / 2 ≤ Φ_tot (f_A u) := by
      rw [← hch_half]
      exact hΦ_list_ge charts ch (f_A u) hch_mem
    exact le_antisymm (hBd_Φtot (f_A u)).2 hge

  
  
  
  let S_mid : Set R3 := sqTubeHalfShellDom c_cut p r₀ (ε₁ / 4) σ
  let S_end : Set R3 := {x : R3 | x ∈ S_σ ∧ c_cut ≤ |x 0|}

  obtain ⟨hComp_Smid, hNe_Smid, ⟨cells_mid, hPart_Smid⟩, hPA_fproj_mid⟩ :=
    sq_tube_tri_surf_proj_shell_pa hGPA_aff hGPA_smul hGPA_bin hGPA_vec
      c₁ c_cut r₀ (ε₁ / 4) σ p domTris f_A
      hccut_pos hccut_le_c₁ hr₀_pos hεq_pos hεq_le_r4 hσ hPA_f

  have hCompPart_Send : IsCompact S_end ∧ ∃ cells_end : List PolyCell3,
      IsPolyCellPartition S_end cells_end := by
    rcases hσ with rfl | rfl
    · simpa only [S_end, S_σ, hHalfShellEq1] using
        hCompEndShell c_cut c_out r₀ (r₀ + ε₁ / 4) hccut_pos (by linarith) hr₀_pos (by linarith)
    · simpa only [S_end, S_σ, hHalfShellEqNeg1] using
        hCompEndShell c_cut c_out (r₀ - ε₁ / 4) r₀ hccut_pos (by linarith) (by linarith) (by linarith)
  obtain ⟨hComp_Send, cells_end, hPart_Send⟩ := hCompPart_Send

  obtain ⟨F_mid_ext, hEq_Fmid, hPA_Fmid⟩ :=
    hLift3 S_mid (fun x => f_A (annSqTubeProj p r₀ x)) hComp_Smid hNe_Smid hPA_fproj_mid
  obtain ⟨h_col_ext, hEq_hcol, hPA_hcol_ext⟩ :=
    hLift3 E_dom h_col hComp_Edom hNe_Edom hPA_col

  let d_fn : R3 → ℝ := fun x => (2 / ε₁) * (σ * (max (|x 1 - p.1|) (|x 2 - p.2|) - r₀))
  let I_mid : R3 × ℝ → R3 × ℝ := fun q => (F_mid_ext q.1, 1 / 2 - d_fn q.1)
  let ζ_end : R3 → ℝ := fun x => Φ_tot (h_col_ext (annSqTubeProj p r₀ x)) - d_fn x
  let W_end_pt : R3 → R3 := fun x =>
    annShellPt p r₀ (annSqTubeProj p r₀ x) (σ * max 0 (-(ε₁ / 2) * ζ_end x))
  let I_end : R3 × ℝ → R3 × ℝ := fun q => (h_col_ext (W_end_pt q.1), max 0 (ζ_end q.1))
  let ι_σ : R3 → R3 × ℝ := fun x => if |x 0| ≤ c_cut then I_mid (x, 0) else I_end (x, 0)
  let γ_σ : R3 → R3 := fun x => (G_tot_inv (ι_σ x)).1

  
  have hPA4_flarePos : ∀ {M_fn Mp_fn g : R3 × ℝ → ℝ},
      IsLatticePA4 M_fn → IsLatticePA4 Mp_fn → IsLatticePA4 g →
      IsLatticePA4 (fun q => annSqFlarePos (M_fn q) (Mp_fn q) (g q)) := by
    intro M_fn Mp_fn g hM hMp hg
    unfold annSqFlarePos
    exact IsLatticePA4.max (IsLatticePA4.smul (1 / 2) hg)
      (IsLatticePA4.min (IsLatticePA4.smul 2 hg)
        (IsLatticePA4.sub (IsLatticePA4.add hg hMp) hM))

  have hPA4_flareCoord : ∀ {M_fn Mp_fn t_fn : R3 × ℝ → ℝ},
      IsLatticePA4 M_fn → IsLatticePA4 Mp_fn → IsLatticePA4 t_fn →
      IsLatticePA4 (fun q => annSqFlareCoord (M_fn q) (Mp_fn q) (t_fn q)) := by
    intro M_fn Mp_fn t_fn hM hMp ht
    unfold annSqFlareCoord
    exact IsLatticePA4.sub
      (hPA4_flarePos hM hMp (IsLatticePA4.max (hPA4_const 0) ht))
      (hPA4_flarePos hM hMp (IsLatticePA4.max (hPA4_const 0) (hPA4_neg ht)))

  let rp_4d : R3 × ℝ → ℝ := fun q => max (|q.1 1 - p.1|) (|q.1 2 - p.2|)
  have hPA4_rp : IsLatticePA4 rp_4d :=
    IsLatticePA4.max
      (hPA4_abs (IsLatticePA4.sub (hPA4_coord3 1) (hPA4_const p.1)))
      (hPA4_abs (IsLatticePA4.sub (hPA4_coord3 2) (hPA4_const p.2)))

  let proj_4d : R3 × ℝ → R3 × ℝ := fun q => (annSqTubeProj p r₀ q.1, 0)
  have hPA4_proj : IsLatticePA4Vec proj_4d := by
    refine ⟨fun i => ?_, hPA4_const 0⟩
    fin_cases i
    · exact hPA4_coord3 0
    · exact IsLatticePA4.add (hPA4_const p.1)
        (hPA4_flareCoord hPA4_rp (hPA4_const r₀)
          (IsLatticePA4.sub (hPA4_coord3 1) (hPA4_const p.1)))
    · exact IsLatticePA4.add (hPA4_const p.2)
        (hPA4_flareCoord hPA4_rp (hPA4_const r₀)
          (IsLatticePA4.sub (hPA4_coord3 2) (hPA4_const p.2)))

  have hPA4_dfn : IsLatticePA4 (fun q : R3 × ℝ => d_fn q.1) :=
    IsLatticePA4.smul (2 / ε₁)
      (IsLatticePA4.smul σ (IsLatticePA4.sub hPA4_rp (hPA4_const r₀)))

  have hPA4_Imid : IsLatticePA4Vec I_mid :=
    ⟨hPA_Fmid, IsLatticePA4.sub (hPA4_const (1 / 2)) hPA4_dfn⟩

  let H_col_proj : R3 × ℝ → R3 × ℝ := fun q => (h_col_ext (annSqTubeProj p r₀ q.1), 0)
  have hPA4_Hcol_proj : IsLatticePA4Vec H_col_proj :=
    ⟨fun i => hComp4 proj_4d (fun q => h_col_ext q.1 i) hPA4_proj (hPA_hcol_ext i),
      hPA4_const 0⟩

  have hPA4_ζend : IsLatticePA4 (fun q : R3 × ℝ => ζ_end q.1) :=
    IsLatticePA4.sub
      (hComp4 H_col_proj (fun q => Φ_tot q.1) hPA4_Hcol_proj hPA_Φtot)
      hPA4_dfn

  let t_end_4d : R3 × ℝ → ℝ := fun q => σ * max 0 (-(ε₁ / 2) * ζ_end q.1)
  have hPA4_tend : IsLatticePA4 t_end_4d :=
    IsLatticePA4.smul σ
      (IsLatticePA4.max (hPA4_const 0) (IsLatticePA4.smul (-(ε₁ / 2)) hPA4_ζend))

  let W_end_4d : R3 × ℝ → R3 × ℝ := fun q => (W_end_pt q.1, 0)
  have hPA4_Wend : IsLatticePA4Vec W_end_4d := by
    refine ⟨fun i => ?_, hPA4_const 0⟩
    fin_cases i
    · exact hPA4_coord3 0
    · exact IsLatticePA4.add (hPA4_const p.1)
        (hPA4_flareCoord (hPA4_const r₀)
          (IsLatticePA4.add (hPA4_const r₀) hPA4_tend)
          (IsLatticePA4.sub (hPA4_proj.1 1) (hPA4_const p.1)))
    · exact IsLatticePA4.add (hPA4_const p.2)
        (hPA4_flareCoord (hPA4_const r₀)
          (IsLatticePA4.add (hPA4_const r₀) hPA4_tend)
          (IsLatticePA4.sub (hPA4_proj.1 2) (hPA4_const p.2)))

  have hPA4_Iend : IsLatticePA4Vec I_end :=
    ⟨fun i => hComp4 W_end_4d (fun q => h_col_ext q.1 i) hPA4_Wend (hPA_hcol_ext i),
      IsLatticePA4.max (hPA4_const 0) hPA4_ζend⟩

  
  have hdfn_bounds : ∀ x ∈ S_σ, 0 ≤ d_fn x ∧ d_fn x ≤ 1 / 2 := by
    intro x ⟨_, hlo, hhi⟩
    have hdiv_pos : 0 < 2 / ε₁ := div_pos (by norm_num) hε₁_pos
    refine ⟨mul_nonneg (le_of_lt hdiv_pos) hlo, ?_⟩
    calc (2 / ε₁) * (σ * (max (|x 1 - p.1|) (|x 2 - p.2|) - r₀))
        ≤ (2 / ε₁) * (ε₁ / 4) := mul_le_mul_of_nonneg_left hhi (le_of_lt hdiv_pos)
      _ = 1 / 2 := by field_simp [hε₁_ne]; ring

  have hIend_on_band : ∀ x ∈ S_σ, c_a ≤ |x 0| → |x 0| ≤ c_b →
      I_end (x, 0) = (f_A (annSqTubeProj p r₀ x), 1 / 2 - d_fn x) := by
    intro x hx hca hcb
    obtain ⟨hu0, hu_Dout, _⟩ := hProj_props c_out (ε₁ / 4) hεq_le_r4 x (hHalfSubShell _ _ hx)
    set u := annSqTubeProj p r₀ x
    have hu_D1 : u ∈ D₁ := ⟨by rw [hu0]; linarith, hu_Dout.2⟩
    have hu_ca : c_a ≤ |u 0| := by rwa [hu0]
    have hu_cb : |u 0| ≤ c_b := by rwa [hu0]
    have hu_Edom : u ∈ E_dom := ⟨hDomSubHalf c_out ε₁ (le_of_lt hε₁_pos) hu_Dout, hu_ca⟩
    have hcol_u : h_col_ext u = f_A u :=
      (hEq_hcol hu_Edom).trans (hAgree_col u hu_D1 hu_ca).symm
    have hΦ_u : Φ_tot (h_col_ext u) = 1 / 2 := by
      rw [hcol_u]
      exact hΦtot_on_cb u hu_D1 hu_cb
    have hζ_eq : ζ_end x = 1 / 2 - d_fn x := by
      dsimp only [ζ_end]; rw [hΦ_u]
    have hζ_nonneg : 0 ≤ ζ_end x := by
      rw [hζ_eq]; linarith [(hdfn_bounds x hx).2]
    have hmax_neg : max 0 (-(ε₁ / 2) * ζ_end x) = 0 :=
      max_eq_left (by nlinarith)
    have hW_eq : W_end_pt x = u := by
      dsimp only [W_end_pt]
      rw [hmax_neg, mul_zero, hShellPt_zero]
    dsimp only [I_end]
    rw [hW_eq, hcol_u, max_eq_right hζ_nonneg, hζ_eq]

  have hIota_lt_ca : ∀ x ∈ S_σ, |x 0| < c_a →
      ι_σ x = (f_A (annSqTubeProj p r₀ x), 1 / 2 - d_fn x) := by
    intro x hx hlt
    have hle_cut : |x 0| ≤ c_cut := by linarith
    have hx_Smid : x ∈ S_mid := ⟨hle_cut, hx.2⟩
    dsimp only [ι_σ, I_mid]
    rw [if_pos hle_cut, hEq_Fmid hx_Smid]

  have hIota_ge_ca : ∀ x ∈ S_σ, c_a ≤ |x 0| → ι_σ x = I_end (x, 0) := by
    intro x hx hge
    dsimp only [ι_σ]
    split_ifs with hle_cut
    · have hx_Smid : x ∈ S_mid := ⟨hle_cut, hx.2⟩
      dsimp only [I_mid]
      rw [hEq_Fmid hx_Smid, hIend_on_band x hx hge (by linarith)]
    · rfl

  
  have hSσ_union : S_σ = S_mid ∪ S_end := by
    ext x
    constructor
    · intro hx
      rcases le_total (|x 0|) c_cut with hle | hge
      · exact Or.inl ⟨hle, hx.2⟩
      · exact Or.inr ⟨hx, hge⟩
    · rintro (hx | hx)
      · exact ⟨by linarith [hx.1], hx.2⟩
      · exact hx.1

  have hDisj_int_S : Disjoint (interior S_mid) (interior S_end) := by
    rw [Set.disjoint_left]
    intro y hy_mid hy_end
    have hy0_le : |y 0| ≤ c_cut := (interior_subset hy_mid).1
    obtain ⟨δ_b, hδ_b, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior y hy_end
    let t_s : ℝ := min (1 / 2) (δ_b / (2 * (c_cut + 1)))
    have ht_pos : 0 < t_s := lt_min (by norm_num) (div_pos hδ_b (by linarith))
    have ht_le_half : t_s ≤ 1 / 2 := min_le_left _ _
    have ht_le_div : t_s ≤ δ_b / (2 * (c_cut + 1)) := min_le_right _ _
    let z : R3 := BraidClosure.mkR3 ((1 - t_s) * y 0) (y 1) (y 2)
    have hz_ball : z ∈ Metric.ball y δ_b := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hle : ‖z - y‖ ≤ 2 * (t_s * c_cut) := by
        refine hNorm_le_two_sup (z - y) (t_s * c_cut)
          (mul_nonneg (le_of_lt ht_pos) (le_of_lt hccut_pos)) (fun i => ?_)
        fin_cases i
        · change |(1 - t_s) * y 0 - y 0| ≤ t_s * c_cut
          have hEq0 : (1 - t_s) * y 0 - y 0 = -(t_s * y 0) := by ring
          rw [hEq0, abs_neg, abs_mul, abs_of_pos ht_pos]
          exact mul_le_mul_of_nonneg_left hy0_le (le_of_lt ht_pos)
        · change |y 1 - y 1| ≤ t_s * c_cut
          rw [sub_self, abs_zero]
          exact mul_nonneg (le_of_lt ht_pos) (le_of_lt hccut_pos)
        · change |y 2 - y 2| ≤ t_s * c_cut
          rw [sub_self, abs_zero]
          exact mul_nonneg (le_of_lt ht_pos) (le_of_lt hccut_pos)
      have hprod : t_s * (2 * (c_cut + 1)) ≤ δ_b :=
        (le_div_iff₀ (by linarith)).mp ht_le_div
      nlinarith
    have hz_end : z ∈ S_end := interior_subset (hBall hz_ball)
    have hz0_ge : c_cut ≤ |z 0| := hz_end.2
    change c_cut ≤ |(1 - t_s) * y 0| at hz0_ge
    rw [abs_mul, abs_of_pos (by linarith)] at hz0_ge
    nlinarith

  let γ_mid : R3 → R3 := fun x => (G_tot_inv (I_mid (x, 0))).1
  let γ_end : R3 → R3 := fun x => (G_tot_inv (I_end (x, 0))).1

  have hPA_γmid : IsPiecewiseAffineMapOn S_mid γ_mid :=
    hProj3 S_mid cells_mid (fun q => G_tot_inv (I_mid q)) hPart_Smid
      (hComp4_vec hPA4_Imid hPA_Gtot_inv)
  have hPA_γend : IsPiecewiseAffineMapOn S_end γ_end :=
    hProj3 S_end cells_end (fun q => G_tot_inv (I_end q)) hPart_Send
      (hComp4_vec hPA4_Iend hPA_Gtot_inv)

  have hEqOn_γmid : Set.EqOn γ_σ γ_mid S_mid := by
    intro x hx
    dsimp only [γ_σ, γ_mid, ι_σ]
    rw [if_pos hx.1]

  have hEqOn_γend : Set.EqOn γ_σ γ_end S_end := by
    intro x hx
    dsimp only [γ_σ, γ_end]
    rw [hIota_ge_ca x hx.1 (by linarith [hx.2])]

  have hPA_γσ : IsPiecewiseAffineMapOn S_σ γ_σ := by
    rw [hSσ_union]
    exact _hTK.2.1 S_mid S_end γ_σ γ_mid γ_end
      hComp_Smid.isClosed hComp_Send.isClosed hDisj_int_S
      hPA_γmid hPA_γend hEqOn_γmid hEqOn_γend

  
  have hEnd_pt_props : ∀ x ∈ S_σ, c_a ≤ |x 0| →
      let u := annSqTubeProj p r₀ x
      let τ := max 0 (-(ε₁ / 2) * ζ_end x)
      u ∈ D_out ∧
      c_a ≤ |u 0| ∧
      f_ext u = h_col u ∧
      h_col_ext u = h_col u ∧
      τ ∈ Set.Icc (0 : ℝ) (ε₁ / 4) ∧
      W_end_pt x ∈ E_dom ∧
      h_col_ext (W_end_pt x) = h_col (W_end_pt x) := by
    intro x hx hge
    obtain ⟨hu0, hu_Dout, _⟩ := hProj_props c_out (ε₁ / 4) hεq_le_r4 x (hHalfSubShell _ _ hx)
    set u := annSqTubeProj p r₀ x
    set τ := max 0 (-(ε₁ / 2) * ζ_end x)
    have hu_ca : c_a ≤ |u 0| := by rwa [hu0]
    have hu_Dend : u ∈ D_end := ⟨hu_Dout, hu_ca⟩
    have hfext_u : f_ext u = h_col u := hEq_fext_Dend u hu_Dend
    have hcol_u : h_col_ext u = h_col u := hEq_hcol (hSub_Dend_Edom hu_Dend)
    have hΦ_nn : 0 ≤ Φ_tot (h_col_ext u) := (hBd_Φtot _).1
    have hd_hi : d_fn x ≤ 1 / 2 := (hdfn_bounds x hx).2
    have hζ_lo : -(1 / 2 : ℝ) ≤ ζ_end x := by
      dsimp only [ζ_end]; linarith
    have hτ_lo : 0 ≤ τ := le_max_left _ _
    have hτ_hi : τ ≤ ε₁ / 4 := max_le (le_of_lt hεq_pos) (by nlinarith)
    have hστ_abs : |σ * τ| ≤ r₀ / 4 := by
      rw [abs_mul, abs_of_nonneg hτ_lo]
      rcases hσ with rfl | rfl <;> simp <;> linarith
    obtain ⟨hw0, hwrp⟩ := hShellPt_props c_out u hu_Dout (σ * τ) hστ_abs
    have hw_Edom : W_end_pt x ∈ E_dom := by
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · change |(annShellPt p r₀ u (σ * τ)) 0| ≤ c_out
        rw [hw0]; exact hu_Dout.1
      · change 0 ≤ σ * (max (|(annShellPt p r₀ u (σ * τ)) 1 - p.1|)
          (|(annShellPt p r₀ u (σ * τ)) 2 - p.2|) - r₀)
        rw [hwrp, add_sub_cancel_left, ← mul_assoc, hσ_sq, one_mul]
        exact hτ_lo
      · change σ * (max (|(annShellPt p r₀ u (σ * τ)) 1 - p.1|)
          (|(annShellPt p r₀ u (σ * τ)) 2 - p.2|) - r₀) ≤ ε₁
        rw [hwrp, add_sub_cancel_left, ← mul_assoc, hσ_sq, one_mul]
        linarith
      · change c_a ≤ |(annShellPt p r₀ u (σ * τ)) 0|
        rwa [hw0]
    exact ⟨hu_Dout, hu_ca, hfext_u, hcol_u, ⟨hτ_lo, hτ_hi⟩, hw_Edom, hEq_hcol hw_Edom⟩

  
  have hMaps_ι : Set.MapsTo ι_σ S_σ (annBlister4 M T Φ_tot) := by
    intro x hx
    obtain ⟨hu0, hu_Dout, _⟩ := hProj_props c_out (ε₁ / 4) hεq_le_r4 x (hHalfSubShell _ _ hx)
    set u := annSqTubeProj p r₀ x
    obtain ⟨hd0, hd_hi⟩ := hdfn_bounds x hx
    rcases lt_or_ge (|x 0|) c_a with hlt_ca | hge_ca
    · rw [hIota_lt_ca x hx hlt_ca]
      have hu_D1 : u ∈ D₁ := ⟨by rw [hu0]; linarith, hu_Dout.2⟩
      have hfext_u : f_ext u = f_A u := by
        dsimp only [f_ext]; exact if_pos hu_D1.1
      have hfu_T : f_A u ∈ T := ⟨u, hu_Dout, hfext_u⟩
      have hΦ_u : Φ_tot (f_A u) = 1 / 2 := hΦtot_on_cb u hu_D1 (by rw [hu0]; linarith)
      exact Or.inr ⟨hfu_T, by linarith, by rw [hΦ_u]; linarith⟩
    · rw [hIota_ge_ca x hx hge_ca]
      obtain ⟨_, _, hfext_u, hcol_u, _, hw_Edom, hcol_w⟩ := hEnd_pt_props x hx hge_ca
      rcases le_or_gt 0 (ζ_end x) with hζ_nn | hζ_neg
      · have hτ0 : max 0 (-(ε₁ / 2) * ζ_end x) = 0 := max_eq_left (by nlinarith)
        have hW_u : W_end_pt x = u := by
          dsimp only [W_end_pt]; rw [hτ0, mul_zero, hShellPt_zero]
        dsimp only [I_end]
        rw [hW_u, hcol_u, max_eq_right hζ_nn]
        have hhu_T : h_col u ∈ T := ⟨u, hu_Dout, hfext_u⟩
        have hζ_le : ζ_end x ≤ Φ_tot (h_col u) := by
          dsimp only [ζ_end]; rw [hcol_u]; linarith
        exact Or.inr ⟨hhu_T, hζ_nn, hζ_le⟩
      · dsimp only [I_end]
        rw [hcol_w, max_eq_left (le_of_lt hζ_neg)]
        exact Or.inl ⟨(hCol_in_M (W_end_pt x) hw_Edom.1 hw_Edom.2).1, rfl⟩

  have hGinv_ι : ∀ x ∈ S_σ, G_tot_inv (ι_σ x) = (γ_σ x, 0) ∧ γ_σ x ∈ M := by
    intro x hx
    rcases hBij_Gtot.surjOn (hMaps_ι hx) with ⟨q₀, hq₀, hEq_q₀⟩
    have hinv_eq : G_tot_inv (ι_σ x) = q₀ := by
      rw [← hEq_q₀, hLeft_Gtot q₀ hq₀]
    rcases hq₀ with ⟨hqM, hq0⟩
    have hγ_eq : γ_σ x = q₀.1 := congrArg Prod.fst hinv_eq
    refine ⟨?_, hγ_eq ▸ hqM⟩
    ext
    · rfl
    · change (G_tot_inv (ι_σ x)).2 = 0
      rw [hinv_eq]; exact hq0

  have hSubM_γσ : γ_σ '' S_σ ⊆ M := by
    rintro y ⟨x, hx, rfl⟩
    exact (hGinv_ι x hx).2

  
  have hIota_pos_form : ∀ x ∈ S_σ, 0 < (ι_σ x).2 →
      let u := annSqTubeProj p r₀ x
      ι_σ x = (f_ext u, Φ_tot (f_ext u) - d_fn x) := by
    intro x hx hpos
    dsimp only
    obtain ⟨hu0, hu_Dout, _⟩ := hProj_props c_out (ε₁ / 4) hεq_le_r4 x (hHalfSubShell _ _ hx)
    set u := annSqTubeProj p r₀ x
    rcases lt_or_ge (|x 0|) c_a with hlt_ca | hge_ca
    · rw [hIota_lt_ca x hx hlt_ca]
      change (f_A u, 1 / 2 - d_fn x) = (f_ext u, Φ_tot (f_ext u) - d_fn x)
      have hu_D1 : u ∈ D₁ := ⟨by rw [hu0]; linarith, hu_Dout.2⟩
      have hfext_u : f_ext u = f_A u := by dsimp only [f_ext]; exact if_pos hu_D1.1
      rw [hfext_u, hΦtot_on_cb u hu_D1 (by rw [hu0]; linarith)]
    · have hEq_end := hIota_ge_ca x hx hge_ca
      rw [hEq_end] at hpos ⊢
      obtain ⟨_, _, hfext_u, hcol_u, _⟩ := hEnd_pt_props x hx hge_ca
      change 0 < max 0 (ζ_end x) at hpos
      have hζ_pos : 0 < ζ_end x := by
        by_contra hle; push_neg at hle
        rw [max_eq_left hle] at hpos; exact lt_irrefl 0 hpos
      have hτ0 : max 0 (-(ε₁ / 2) * ζ_end x) = 0 := max_eq_left (by nlinarith)
      have hW_u : W_end_pt x = u := by
        dsimp only [W_end_pt]; rw [hτ0, mul_zero, hShellPt_zero]
      dsimp only [I_end]
      rw [hW_u, hcol_u, ← hfext_u, max_eq_right (le_of_lt hζ_pos)]
      dsimp only [ζ_end]
      rw [hcol_u, ← hfext_u]

  have hEq_from_proj_dfn : ∀ x₁ x₂ : R3,
      annSqTubeProj p r₀ x₁ = annSqTubeProj p r₀ x₂ →
      d_fn x₁ = d_fn x₂ → x₁ = x₂ := by
    intro x₁ x₂ hu_eq hd_eq
    dsimp only [d_fn] at hd_eq
    have h2ne : (2 / ε₁ : ℝ) ≠ 0 := div_ne_zero two_ne_zero hε₁_ne
    have hσ_diff : σ * (max (|x₁ 1 - p.1|) (|x₁ 2 - p.2|) - r₀) =
        σ * (max (|x₂ 1 - p.1|) (|x₂ 2 - p.2|) - r₀) := mul_left_cancel₀ h2ne hd_eq
    have hrp_eq : max (|x₁ 1 - p.1|) (|x₁ 2 - p.2|) - r₀ =
        max (|x₂ 1 - p.1|) (|x₂ 2 - p.2|) - r₀ := mul_left_cancel₀ hσ_ne hσ_diff
    calc x₁ = annShellPt p r₀ (annSqTubeProj p r₀ x₁)
            (max (|x₁ 1 - p.1|) (|x₁ 2 - p.2|) - r₀) := (hShellPt_roundtrip x₁).symm
      _ = annShellPt p r₀ (annSqTubeProj p r₀ x₂)
            (max (|x₂ 1 - p.1|) (|x₂ 2 - p.2|) - r₀) := by rw [hu_eq, hrp_eq]
      _ = x₂ := hShellPt_roundtrip x₂

  have hInj_ι : Set.InjOn ι_σ S_σ := by
    intro x₁ hx₁ x₂ hx₂ hEq
    obtain ⟨hu1_0, hu1_Dout, _⟩ := hProj_props c_out (ε₁ / 4) hεq_le_r4 x₁ (hHalfSubShell _ _ hx₁)
    obtain ⟨hu2_0, hu2_Dout, _⟩ := hProj_props c_out (ε₁ / 4) hεq_le_r4 x₂ (hHalfSubShell _ _ hx₂)
    set u₁ := annSqTubeProj p r₀ x₁
    set u₂ := annSqTubeProj p r₀ x₂
    have hι2_nn : ∀ x ∈ S_σ, 0 ≤ (ι_σ x).2 := by
      intro x hx
      rcases lt_or_ge (|x 0|) c_a with hlt | hge
      · rw [hIota_lt_ca x hx hlt]; linarith [(hdfn_bounds x hx).2]
      · rw [hIota_ge_ca x hx hge]; exact le_max_left _ _
    rcases lt_or_eq_of_le (hι2_nn x₁ hx₁) with hpos1 | hzero1
    · have hpos2 : 0 < (ι_σ x₂).2 := hEq ▸ hpos1
      have hf1 := hIota_pos_form x₁ hx₁ hpos1
      have hf2 := hIota_pos_form x₂ hx₂ hpos2
      rw [hf1, hf2] at hEq
      have hfu_eq : f_ext u₁ = f_ext u₂ := congrArg Prod.fst hEq
      have hu_eq : u₁ = u₂ := hInj_ext hu1_Dout hu2_Dout hfu_eq
      have h2_eq : Φ_tot (f_ext u₁) - d_fn x₁ = Φ_tot (f_ext u₂) - d_fn x₂ :=
        congrArg Prod.snd hEq
      rw [hu_eq] at h2_eq
      exact hEq_from_proj_dfn x₁ x₂ hu_eq (by linarith)
    · have hs1 : (ι_σ x₁).2 = 0 := hzero1.symm
      have hs2 : (ι_σ x₂).2 = 0 := hEq ▸ hs1
      rcases lt_or_ge (|x₁ 0|) c_a with hlt1 | hge1 <;>
        rcases lt_or_ge (|x₂ 0|) c_a with hlt2 | hge2
      · have hi1 := hIota_lt_ca x₁ hx₁ hlt1
        have hi2 := hIota_lt_ca x₂ hx₂ hlt2
        have hd1 : d_fn x₁ = 1 / 2 := by rw [hi1] at hs1; linarith
        have hd2 : d_fn x₂ = 1 / 2 := by rw [hi2] at hs2; linarith
        have hfA_eq : f_A u₁ = f_A u₂ := by
          have := congrArg Prod.fst hEq; rwa [hi1, hi2] at this
        have hfext_eq : f_ext u₁ = f_ext u₂ := by
          dsimp only [f_ext]
          rw [if_pos (by rw [hu1_0]; linarith), if_pos (by rw [hu2_0]; linarith)]
          exact hfA_eq
        exact hEq_from_proj_dfn x₁ x₂ (hInj_ext hu1_Dout hu2_Dout hfext_eq) (hd1.trans hd2.symm)
      · exfalso
        have hi1 := hIota_lt_ca x₁ hx₁ hlt1
        have hi2 := hIota_ge_ca x₂ hx₂ hge2
        obtain ⟨_, _, _, _, _, hw2_Edom, hcol_w2⟩ := hEnd_pt_props x₂ hx₂ hge2
        have h1_fst : f_A u₁ = h_col (W_end_pt x₂) := by
          have hfst := congrArg Prod.fst hEq
          rw [hi1, hi2] at hfst
          dsimp only [I_end] at hfst
          rwa [hcol_w2] at hfst
        exact hCol_disj_mid (W_end_pt x₂) hw2_Edom.1 hw2_Edom.2
          u₁ ⟨by rw [hu1_0]; linarith, hu1_Dout.2⟩ (by rwa [hu1_0]) h1_fst.symm
      · exfalso
        have hi1 := hIota_ge_ca x₁ hx₁ hge1
        have hi2 := hIota_lt_ca x₂ hx₂ hlt2
        obtain ⟨_, _, _, _, _, hw1_Edom, hcol_w1⟩ := hEnd_pt_props x₁ hx₁ hge1
        have h1_fst : h_col (W_end_pt x₁) = f_A u₂ := by
          have hfst := congrArg Prod.fst hEq
          rw [hi1, hi2] at hfst
          dsimp only [I_end] at hfst
          rwa [hcol_w1] at hfst
        exact hCol_disj_mid (W_end_pt x₁) hw1_Edom.1 hw1_Edom.2
          u₂ ⟨by rw [hu2_0]; linarith, hu2_Dout.2⟩ (by rwa [hu2_0]) h1_fst
      · have hi1 := hIota_ge_ca x₁ hx₁ hge1
        have hi2 := hIota_ge_ca x₂ hx₂ hge2
        obtain ⟨_, _, _, _, hτ1_Icc, hw1_Edom, hcol_w1⟩ := hEnd_pt_props x₁ hx₁ hge1
        obtain ⟨_, _, _, _, hτ2_Icc, hw2_Edom, hcol_w2⟩ := hEnd_pt_props x₂ hx₂ hge2
        have hζ1_le : ζ_end x₁ ≤ 0 := by
          rw [hi1] at hs1
          change max 0 (ζ_end x₁) = 0 at hs1
          by_contra hgt; push_neg at hgt
          rw [max_eq_right (le_of_lt hgt)] at hs1; linarith
        have hζ2_le : ζ_end x₂ ≤ 0 := by
          rw [hi2] at hs2
          change max 0 (ζ_end x₂) = 0 at hs2
          by_contra hgt; push_neg at hgt
          rw [max_eq_right (le_of_lt hgt)] at hs2; linarith
        have hcol_eq : h_col (W_end_pt x₁) = h_col (W_end_pt x₂) := by
          have hfst := congrArg Prod.fst hEq
          rw [hi1, hi2] at hfst
          dsimp only [I_end] at hfst
          rwa [hcol_w1, hcol_w2] at hfst
        have hw_eq : W_end_pt x₁ = W_end_pt x₂ := hInj_col hw1_Edom hw2_Edom hcol_eq
        set τ₁ := max 0 (-(ε₁ / 2) * ζ_end x₁)
        set τ₂ := max 0 (-(ε₁ / 2) * ζ_end x₂)
        have hστ1_abs : |σ * τ₁| ≤ r₀ / 4 := by
          rw [abs_mul, abs_of_nonneg hτ1_Icc.1]
          rcases hσ with rfl | rfl <;> simp <;> linarith [hτ1_Icc.2]
        have hστ2_abs : |σ * τ₂| ≤ r₀ / 4 := by
          rw [abs_mul, abs_of_nonneg hτ2_Icc.1]
          rcases hσ with rfl | rfl <;> simp <;> linarith [hτ2_Icc.2]
        have hrp_w1 := (hShellPt_props c_out u₁ hu1_Dout (σ * τ₁) hστ1_abs).2
        have hrp_w2 := (hShellPt_props c_out u₂ hu2_Dout (σ * τ₂) hστ2_abs).2
        have hστ_eq : σ * τ₁ = σ * τ₂ := by
          have hrp_same : max (|(W_end_pt x₁) 1 - p.1|) (|(W_end_pt x₁) 2 - p.2|) =
              max (|(W_end_pt x₂) 1 - p.1|) (|(W_end_pt x₂) 2 - p.2|) := by rw [hw_eq]
          change max (|(annShellPt p r₀ u₁ (σ * τ₁)) 1 - p.1|)
            (|(annShellPt p r₀ u₁ (σ * τ₁)) 2 - p.2|) =
            max (|(annShellPt p r₀ u₂ (σ * τ₂)) 1 - p.1|)
            (|(annShellPt p r₀ u₂ (σ * τ₂)) 2 - p.2|) at hrp_same
          linarith
        have hτ_eq : τ₁ = τ₂ := mul_left_cancel₀ hσ_ne hστ_eq
        have hu_eq : u₁ = u₂ := by
          apply hShellPt_inj_u u₁ u₂ (σ * τ₁)
          calc annShellPt p r₀ u₁ (σ * τ₁) = W_end_pt x₁ := rfl
            _ = W_end_pt x₂ := hw_eq
            _ = annShellPt p r₀ u₂ (σ * τ₂) := rfl
            _ = annShellPt p r₀ u₂ (σ * τ₁) := by rw [hτ_eq]
        have hτ1_val : τ₁ = -(ε₁ / 2) * ζ_end x₁ := max_eq_right (by nlinarith)
        have hτ2_val : τ₂ = -(ε₁ / 2) * ζ_end x₂ := max_eq_right (by nlinarith)
        have hζ_eq : ζ_end x₁ = ζ_end x₂ := by
          have hmul : -(ε₁ / 2) * ζ_end x₁ = -(ε₁ / 2) * ζ_end x₂ := by
            rw [← hτ1_val, ← hτ2_val, hτ_eq]
          exact mul_left_cancel₀ (by linarith) hmul
        have hd_eq : d_fn x₁ = d_fn x₂ := by
          dsimp only [ζ_end] at hζ_eq
          change Φ_tot (h_col_ext u₁) - d_fn x₁ = Φ_tot (h_col_ext u₂) - d_fn x₂ at hζ_eq
          rw [hu_eq] at hζ_eq
          linarith
        exact hEq_from_proj_dfn x₁ x₂ hu_eq hd_eq

  have hInj_γσ : Set.InjOn γ_σ S_σ := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hinv_eq : G_tot_inv (ι_σ x₁) = G_tot_inv (ι_σ x₂) := by
      rw [(hGinv_ι x₁ hx₁).1, (hGinv_ι x₂ hx₂).1, hEq]
    have hι_eq : ι_σ x₁ = ι_σ x₂ := by
      calc ι_σ x₁ = G_tot (G_tot_inv (ι_σ x₁)) := (hRight_Gtot _ (hMaps_ι hx₁)).symm
        _ = G_tot (G_tot_inv (ι_σ x₂)) := by rw [hinv_eq]
        _ = ι_σ x₂ := hRight_Gtot _ (hMaps_ι hx₂)
    exact hInj_ι hx₁ hx₂ hι_eq

  
  have hOnDout_γσ : ∀ x ∈ D_out, γ_σ x = f_ext x := by
    intro x hx
    have hx_Sσ : x ∈ S_σ := hDomSubHalf c_out (ε₁ / 4) (le_of_lt hεq_pos) hx
    have hproj_x : annSqTubeProj p r₀ x = x :=
      (hProj_props c_out (ε₁ / 4) hεq_le_r4 x (hHalfSubShell _ _ hx_Sσ)).2.2 hx.2
    have hdfn_x : d_fn x = 0 := by
      dsimp only [d_fn]; rw [hx.2, sub_self, mul_zero, mul_zero]
    have hι_x : ι_σ x = (f_ext x, Φ_tot (f_ext x)) := by
      rcases lt_or_ge (|x 0|) c_a with hlt | hge
      · rw [hIota_lt_ca x hx_Sσ hlt, hproj_x, hdfn_x, sub_zero]
        have hx_D1 : x ∈ D₁ := ⟨by linarith, hx.2⟩
        have hfext_x : f_ext x = f_A x := by dsimp only [f_ext]; exact if_pos hx_D1.1
        rw [hfext_x, hΦtot_on_cb x hx_D1 (by linarith)]
      · rw [hIota_ge_ca x hx_Sσ hge]
        obtain ⟨_, _, hfext_x, hcol_x, _⟩ := hEnd_pt_props x hx_Sσ hge
        rw [hproj_x] at hfext_x hcol_x
        have hζ_x : ζ_end x = Φ_tot (f_ext x) := by
          dsimp only [ζ_end]; rw [hproj_x, hcol_x, hfext_x, hdfn_x, sub_zero]
        have hζ_nn : 0 ≤ ζ_end x := by rw [hζ_x]; exact (hBd_Φtot _).1
        have hτ0 : max 0 (-(ε₁ / 2) * ζ_end x) = 0 := max_eq_left (by nlinarith)
        have hW_x : W_end_pt x = x := by
          dsimp only [W_end_pt]; rw [hproj_x, hτ0, mul_zero, hShellPt_zero]
        dsimp only [I_end]
        rw [hW_x, hcol_x, ← hfext_x, max_eq_right hζ_nn, hζ_x]
    have hfx_T : f_ext x ∈ T := ⟨x, hx, rfl⟩
    have hfx_M0 : (f_ext x, (0 : ℝ)) ∈ M ×ˢ {(0 : ℝ)} := ⟨hT_sub_M hfx_T, rfl⟩
    have hG_fx : G_tot (f_ext x, 0) = ι_σ x := by
      rw [hTop_Gtot (f_ext x) hfx_T, hι_x]
    have hGinv_fx : G_tot_inv (ι_σ x) = (f_ext x, 0) := by
      rw [← hG_fx, hLeft_Gtot _ hfx_M0]
    exact congrArg Prod.fst hGinv_fx

  
  have hOutO_γσ : ∀ x ∈ S_σ, f_ext (annSqTubeProj p r₀ x) ∉ O_sup → γ_σ x = h_col x := by
    intro x hx hNotO
    obtain ⟨hu0, hu_Dout, _⟩ := hProj_props c_out (ε₁ / 4) hεq_le_r4 x (hHalfSubShell _ _ hx)
    set u := annSqTubeProj p r₀ x
    have hgt_cb : c_b < |x 0| := by
      by_contra hle_cb; push_neg at hle_cb
      have hu_D1 : u ∈ D₁ := ⟨by rw [hu0]; linarith, hu_Dout.2⟩
      have hfext_u : f_ext u = f_A u := by dsimp only [f_ext]; exact if_pos hu_D1.1
      exact hNotO (hfext_u ▸ hMid_in_Osup u hu_D1 (by rwa [hu0]))
    have hge_ca : c_a ≤ |x 0| := by linarith
    obtain ⟨_, hu_ca, hfext_u, hcol_u, _⟩ := hEnd_pt_props x hx hge_ca
    have hΦ_zero : Φ_tot (h_col_ext u) = 0 :=
      hOut_Φtot _ (by rwa [hcol_u, ← hfext_u])
    have hζ_eq : ζ_end x = -d_fn x := by
      dsimp only [ζ_end]; rw [hΦ_zero, zero_sub]
    have hd_nn : 0 ≤ d_fn x := (hdfn_bounds x hx).1
    have hζ_le0 : ζ_end x ≤ 0 := by rw [hζ_eq]; linarith
    have hτ_eq : max 0 (-(ε₁ / 2) * ζ_end x) = σ * (max (|x 1 - p.1|) (|x 2 - p.2|) - r₀) := by
      have hprod : -(ε₁ / 2) * ζ_end x = σ * (max (|x 1 - p.1|) (|x 2 - p.2|) - r₀) := by
        rw [hζ_eq]; dsimp only [d_fn]; field_simp [hε₁_ne]
      rw [hprod, max_eq_right hx.2.1]
    have hW_x : W_end_pt x = x := by
      dsimp only [W_end_pt]
      rw [hτ_eq, ← mul_assoc, hσ_sq, one_mul]
      exact hShellPt_roundtrip x
    have hx_Edom : x ∈ E_dom :=
      ⟨⟨hx.1, hx.2.1, le_trans hx.2.2 hεq_le_ε₁⟩, hge_ca⟩
    have hι_x : ι_σ x = (h_col x, 0) := by
      rw [hIota_ge_ca x hx hge_ca]
      dsimp only [I_end]
      rw [hW_x, hEq_hcol hx_Edom, max_eq_left hζ_le0]
    have hx_notO : h_col x ∉ O_sup := by
      set t_x := σ * (max (|x 1 - p.1|) (|x 2 - p.2|) - r₀)
      have ht_Icc : t_x ∈ Set.Icc (0 : ℝ) ε₁ := ⟨hx.2.1, le_trans hx.2.2 hεq_le_ε₁⟩
      have hx_sh : annShellPt p r₀ u (σ * t_x) = x := by
        dsimp only [t_x]
        rw [← mul_assoc, hσ_sq, one_mul]
        exact hShellPt_roundtrip x
      intro hIn
      have hIn_u : h_col u ∈ O_sup :=
        (hCol_Osup_iff u hu_Dout hu_ca t_x ht_Icc).mp (hx_sh.symm ▸ hIn)
      exact hNotO (hfext_u.symm ▸ hIn_u)
    dsimp only [γ_σ]
    rw [hι_x, (hFix_Gtot (h_col x, 0) hx_notO).2]

  
  have hInO_γσ : ∀ x ∈ S_σ, f_ext (annSqTubeProj p r₀ x) ∈ O_sup → γ_σ x ∈ O_sup := by
    intro x hx hInO
    obtain ⟨hu0, hu_Dout, _⟩ := hProj_props c_out (ε₁ / 4) hεq_le_r4 x (hHalfSubShell _ _ hx)
    set u := annSqTubeProj p r₀ x
    have hι_fst_inO : (ι_σ x).1 ∈ O_sup := by
      rcases lt_or_ge (|x 0|) c_a with hlt | hge
      · rw [hIota_lt_ca x hx hlt]
        have hfext_u : f_ext u = f_A u := by
          dsimp only [f_ext]; exact if_pos (by rw [hu0]; linarith)
        rwa [← hfext_u]
      · rw [hIota_ge_ca x hx hge]
        obtain ⟨_, hu_ca, hfext_u, _, hτ_Icc, _, hcol_w⟩ := hEnd_pt_props x hx hge
        dsimp only [I_end]
        rw [hcol_w]
        exact (hCol_Osup_iff u hu_Dout hu_ca _
          ⟨hτ_Icc.1, le_trans hτ_Icc.2 hεq_le_ε₁⟩).mpr (hfext_u ▸ hInO)
    by_contra hγ_notO
    have hG_eq : G_tot (γ_σ x, 0) = ι_σ x := by
      rw [← (hGinv_ι x hx).1]
      exact hRight_Gtot _ (hMaps_ι hx)
    rw [(hFix_Gtot (γ_σ x, 0) hγ_notO).1] at hG_eq
    rw [← hG_eq] at hι_fst_inO
    exact hγ_notO hι_fst_inO

  
  have hInT_γσ : ∀ x ∈ S_σ, γ_σ x ∈ T ↔ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ := by
    intro x hx
    constructor
    · rintro ⟨v, hv_Dout, hEq_fv⟩
      have hv_Sσ : v ∈ S_σ := hDomSubHalf c_out (ε₁ / 4) (le_of_lt hεq_pos) hv_Dout
      have hγ_eq : γ_σ v = γ_σ x := by rw [hOnDout_γσ v hv_Dout, hEq_fv]
      have hvx : v = x := hInj_γσ hv_Sσ hx hγ_eq
      rw [← hvx]
      exact hv_Dout.2
    · intro hxr
      have hx_Dout : x ∈ D_out := ⟨hx.1, hxr⟩
      rw [hOnDout_γσ x hx_Dout]
      exact ⟨x, hx_Dout, rfl⟩

  exact ⟨γ_σ, hPA_γσ, hInj_γσ, hSubM_γσ, hOnDout_γσ, hOutO_γσ, hInO_γσ, hInT_γσ⟩


theorem embedded_annulus_pl_bicollar_in_r3 (_hTK : PAOrientedToolkitProp)
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h_tilde h_tilde_inv : R3 → R3)
    (c_in c_mid c_out : ℝ) (p : ℝ × ℝ) (r₀ : ℝ)
    (U_target : Set R3)
    (K domTris : List AnnTri3) (f_A : R3 → R3)
    (hCont_ht : Continuous h_tilde)
    (hOpen_ht : IsOpen (h_tilde '' Set.univ))
    (hCont_inv : ContinuousOn h_tilde_inv (h_tilde '' Set.univ))
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hPA_ht : ∀ N : ℕ, 1 ≤ N →
      IsPiecewiseAffineMapOn
        {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N : ℝ) ∧ |x 2| ≤ (N : ℝ)} h_tilde)
    (hCutoffs :
      let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
      1 - η < c_in ∧ c_in < c_mid ∧ c_mid < c₁ ∧ c₁ < c_out ∧ c_out < 1 - (1 / 2 : ℝ) * η)
    (hr₀_pos : 0 < r₀)
    (hOpen_U : IsOpen U_target)
    (hK_ne : K ≠ [])
    (hOri_K : IsOrientedTriSurf2 K)
    (hConn_K : IsPreconnected (annSurfCarrier K))
    (hSub_U : annSurfCarrier K ⊆ U_target)
    (hPA_f : IsPAOnTriSurf domTris (sqTubeDom (1 - (3 / 4 : ℝ) * η) p r₀) f_A)
    (hInj_f : Set.InjOn f_A (sqTubeDom (1 - (3 / 4 : ℝ) * η) p r₀))
    (hImg_f : f_A '' sqTubeDom (1 - (3 / 4 : ℝ) * η) p r₀ = annSurfCarrier K)
    (hCol_f : ∀ x ∈ sqTubeDom (1 - (3 / 4 : ℝ) * η) p r₀, c_in ≤ |x 0| → f_A x = h_tilde x)
    (hMid_f : ∀ x ∈ sqTubeDom (1 - (3 / 4 : ℝ) * η) p r₀,
      |x 0| < c_mid → f_A x ∈ h_tilde '' {u : R3 | |u 0| < c_mid}) :
    ∃ (ε_bi : ℝ) (β_A β_A_inv : R3 → R3),
      ε_bi ∈ Set.Ioo (0 : ℝ) (min (r₀ / 4) (1 / 8)) ∧
      IsPLHomeoOn (sqTubeShellDom c_out p (r₀ - ε_bi) (r₀ + ε_bi))
        (β_A '' sqTubeShellDom c_out p (r₀ - ε_bi) (r₀ + ε_bi)) β_A β_A_inv ∧
      (∀ x ∈ sqTubeDom (1 - (3 / 4 : ℝ) * η) p r₀, β_A x = f_A x) ∧
      (∀ x ∈ sqTubeShellDom c_out p (r₀ - ε_bi) (r₀ + ε_bi),
        c_mid ≤ |x 0| → β_A x = h_tilde x) ∧
      β_A '' sqTubeShellDom (1 - (3 / 4 : ℝ) * η) p (r₀ - ε_bi) (r₀ + ε_bi) ⊆ U_target :=
by
  classical
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2
  let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
  have hc₁_def : c₁ = 1 - (3 / 4 : ℝ) * η := rfl
  have ⟨hCut_in, hCut_mid, hCut_c1, hCut_out, hCut_hi⟩ :
      1 - η < c_in ∧ c_in < c_mid ∧ c_mid < c₁ ∧ c₁ < c_out ∧
        c_out < 1 - (1 / 2 : ℝ) * η := hCutoffs
  let c_a : ℝ := c_in + (1 / 4 : ℝ) * (c_mid - c_in)
  let c_a0 : ℝ := (c_in + c_a) / 2
  let c_b : ℝ := c_in + (1 / 2 : ℝ) * (c_mid - c_in)

  have hcin_pos : 0 < c_in := by linarith
  have hcin_ca0 : c_in < c_a0 := by dsimp [c_a0, c_a]; linarith
  have hca0_ca : c_a0 < c_a := by dsimp [c_a0, c_a]; linarith
  have hca_pos : 0 < c_a := by dsimp [c_a]; linarith
  have hcab : c_a < c_b := by dsimp [c_a, c_b]; linarith
  have hcb_mid : c_b < c_mid := by dsimp [c_b]; linarith
  have hcbc₁ : c_b < c₁ := by linarith
  have hc₁_pos : 0 < c₁ := by linarith
  have hcout_pos : 0 < c_out := by linarith
  have hcout_lt1 : c_out < 1 := by linarith

  obtain ⟨hRestrPA, _⟩ := poly_cell_partition_restriction_and_pullback
  obtain ⟨hCollarInv, _⟩ := farkas_pa_extension_and_collar_inverse
  have hGPA : GlobalPAExtAndClampProp := global_pa_extension_comp_and_cutoff
  have hWind : WindingEngineSpec := w_ray_engine_and_triangle
  have hMeisters := meisters_polygon_triangulation_and_parabola_homeo hWind
  have hSqSep := square_interior_polygon_rel_homeo_and_separation hWind hMeisters

  
  
  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hMkR3_0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hCont_rp : Continuous (fun x : R3 => max (|x 1 - p.1|) (|x 2 - p.2|)) :=
    (((hCont_coord 1).sub continuous_const).abs).max
      (((hCont_coord 2).sub continuous_const).abs)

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

  have hInj_ht : Function.Injective h_tilde :=
    Function.LeftInverse.injective hLeft_ht
  have hRight_ht : ∀ y ∈ h_tilde '' Set.univ, h_tilde (h_tilde_inv y) = y := by
    rintro y ⟨x, _, rfl⟩
    rw [hLeft_ht]
  have hOpenMap_ht : ∀ U : Set R3, IsOpen U → IsOpen (h_tilde '' U) := by
    intro U hU
    have hEq : h_tilde '' U = (h_tilde '' Set.univ) ∩ h_tilde_inv ⁻¹' U := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, Set.mem_univ x, rfl⟩, by rw [Set.mem_preimage, hLeft_ht]; exact hx⟩
      · rintro ⟨hy_univ, hy_pre⟩
        exact ⟨h_tilde_inv y, hy_pre, hRight_ht y hy_univ⟩
    rw [hEq]
    exact hCont_inv.isOpen_inter_preimage hOpen_ht hU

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
    exact hNorm_le_two_sup x M (le_max_right B 0) (fun i => le_trans (hx i) (le_max_left B 0))
  have hClosedBox : ∀ a b : R3, IsClosed (closedBox3 a b) := by
    intro a b
    have hEq : closedBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i ≤ x i} ∩ {x : R3 | x i ≤ b i}) := by
      ext x; simp [closedBox3]
    rw [hEq]
    exact isClosed_iInter fun i =>
      (isClosed_le continuous_const (hCont_coord i)).inter
        (isClosed_le (hCont_coord i) continuous_const)
  have hOpenBox : ∀ a b : R3, IsOpen (openBox3 a b) := by
    intro a b
    have hEq : openBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i < x i} ∩ {x : R3 | x i < b i}) := by
      ext x; simp [openBox3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (hCont_coord i)).inter
        (isOpen_lt (hCont_coord i) continuous_const)
  have hCompactBox : ∀ a b : R3, IsCompact (closedBox3 a b) := by
    intro a b
    let B : ℝ := max (max (|a 0|) (|b 0|)) (max (max (|a 1|) (|b 1|)) (max (|a 2|) (|b 2|)))
    refine IsCompact.of_isClosed_subset (hCompactCube B) (hClosedBox a b) ?_
    intro x hx i
    have hxi := hx i
    have ha_le : |a i| ≤ B := by
      fin_cases i
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hb_le : |b i| ≤ B := by
      fin_cases i
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    exact abs_le.mpr ⟨by linarith [(abs_le.mp ha_le).1], by linarith [(abs_le.mp hb_le).2]⟩
  have hBoxCellSet : ∀ a b : R3, polyCellSet (boxPolyCell a b) = closedBox3 a b := by
    intro a b
    ext x
    simp only [polyCellSet, boxPolyCell, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, closedBox3, Set.mem_setOf_eq]
    have hInner : ∀ (d₀ d₁ d₂ : ℝ),
        inner ℝ (BraidClosure.mkR3 d₀ d₁ d₂) x = d₀ * x 0 + d₁ * x 1 + d₂ * x 2 := by
      intro d₀ d₁ d₂
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      change x 0 * d₀ + x 1 * d₁ + x 2 * d₂ = d₀ * x 0 + d₁ * x 1 + d₂ * x 2
      ring
    simp only [hInner]
    constructor
    · rintro ⟨h0b, h0a, h1b, h1a, h2b, h2a⟩ i
      fin_cases i <;> dsimp <;> constructor <;> linarith
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hIntBox : ∀ a b : R3, (∀ i : Fin 3, a i < b i) →
      interior (closedBox3 a b) = openBox3 a b ∧ (openBox3 a b).Nonempty := by
    intro a b hab
    refine ⟨?_, ?_⟩
    · apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
        intro i
        let v : R3 := WithLp.toLp 2 (fun j : Fin 3 => if j = i then ε / 4 else 0)
        have hv_norm : ‖v‖ < ε := by
          have hv_le : ‖v‖ ≤ 2 * (ε / 4) := by
            refine hNorm_le_two_sup v (ε / 4) (by linarith) (fun j => ?_)
            change |if j = i then ε / 4 else 0| ≤ ε / 4
            split_ifs
            · rw [abs_of_pos (by linarith)]
            · rw [abs_zero]; linarith
          linarith
        have h_plus : x + v ∈ closedBox3 a b :=
          interior_subset (hBall (by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv_norm))
        have h_minus : x - v ∈ closedBox3 a b :=
          interior_subset (hBall (by
            rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hv_norm))
        have hvi : v i = ε / 4 := by change (if i = i then ε / 4 else 0) = ε / 4; simp
        have h1 : a i ≤ (x - v) i := (h_minus i).1
        have h2 : (x + v) i ≤ b i := (h_plus i).2
        change a i ≤ x i - v i at h1; change x i + v i ≤ b i at h2
        rw [hvi] at h1 h2
        exact ⟨by linarith, by linarith⟩
      · exact interior_maximal (fun x hx i => ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩) (hOpenBox a b)
    · refine ⟨(1 / 2 : ℝ) • (a + b), fun i => ?_⟩
      have hi := hab i
      change a i < (1 / 2 : ℝ) * (a i + b i) ∧ (1 / 2 : ℝ) * (a i + b i) < b i
      exact ⟨by linarith, by linarith⟩
  have hBoxListPart : ∀ {α : Type} (L : List α) (lo hi : α → R3),
      L.Nodup →
      (∀ a ∈ L, ∀ i : Fin 3, lo a i < hi a i) →
      (∀ a ∈ L, ∀ b ∈ L, a ≠ b → Disjoint (openBox3 (lo a) (hi a)) (openBox3 (lo b) (hi b))) →
      IsCompact {x : R3 | ∃ a ∈ L, x ∈ closedBox3 (lo a) (hi a)} ∧
      IsPolyCellPartition {x : R3 | ∃ a ∈ L, x ∈ closedBox3 (lo a) (hi a)}
        (L.map (fun a => boxPolyCell (lo a) (hi a))) := by
    intro α L lo hi hNodup hLt hDisj
    refine ⟨?_, ?_, ?_, ?_⟩
    · induction L with
      | nil =>
        have hEq : {x : R3 | ∃ a ∈ ([] : List α), x ∈ closedBox3 (lo a) (hi a)} = ∅ := by
          ext x; simp
        rw [hEq]; exact isCompact_empty
      | cons a as ih =>
        rcases List.nodup_cons.mp hNodup with ⟨_, has_nd⟩
        have hEq : {x : R3 | ∃ b ∈ a :: as, x ∈ closedBox3 (lo b) (hi b)} =
            closedBox3 (lo a) (hi a) ∪ {x : R3 | ∃ b ∈ as, x ∈ closedBox3 (lo b) (hi b)} := by
          ext x; simp [List.mem_cons, or_and_right, exists_or]
        rw [hEq]
        exact (hCompactBox (lo a) (hi a)).union
          (ih has_nd (fun b hb => hLt b (List.mem_cons_of_mem a hb))
            (fun b hb c hc => hDisj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc)))
    · intro H hH
      rcases List.mem_map.mp hH with ⟨a, ha, rfl⟩
      rw [hBoxCellSet]
      obtain ⟨hIntEq, hNe⟩ := hIntBox (lo a) (hi a) (hLt a ha)
      rwa [hIntEq]
    · intro i j hij
      have hiL : i.val < L.length := by simpa using i.isLt
      have hjL : j.val < L.length := by simpa using j.isLt
      change Disjoint
        (interior (polyCellSet ((L.map (fun a => boxPolyCell (lo a) (hi a)))[i.val]'i.isLt)))
        (interior (polyCellSet ((L.map (fun a => boxPolyCell (lo a) (hi a)))[j.val]'j.isLt)))
      rw [List.getElem_map, List.getElem_map, hBoxCellSet, hBoxCellSet]
      rw [(hIntBox _ _ (hLt _ (List.getElem_mem hiL))).1,
          (hIntBox _ _ (hLt _ (List.getElem_mem hjL))).1]
      refine hDisj _ (List.getElem_mem hiL) _ (List.getElem_mem hjL) ?_
      intro hEq
      exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp hEq))
    · ext x
      simp only [List.mem_map]
      constructor
      · rintro ⟨a, ha, hx⟩
        exact ⟨boxPolyCell (lo a) (hi a), ⟨a, ha, rfl⟩, by rwa [hBoxCellSet]⟩
      · rintro ⟨H, ⟨a, ha, rfl⟩, hx⟩
        exact ⟨a, ha, by rwa [← hBoxCellSet]⟩
  have hAppendPart : ∀ {X₁ X₂ : Set R3} {L₁ L₂ : List PolyCell3},
      IsPolyCellPartition X₁ L₁ → IsPolyCellPartition X₂ L₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPolyCellPartition (X₁ ∪ X₂) (L₁ ++ L₂) := by
    intro X₁ X₂ L₁ L₂ hP₁ hP₂ hDisjInt
    have hSub₁ : ∀ H ∈ L₁, polyCellSet H ⊆ X₁ := fun H hH x hx => by
      rw [hP₁.2.2]; exact ⟨H, hH, hx⟩
    have hSub₂ : ∀ H ∈ L₂, polyCellSet H ⊆ X₂ := fun H hH x hx => by
      rw [hP₂.2.2]; exact ⟨H, hH, hx⟩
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
        have hi2 : i.val - L₁.length < L₂.length := by
          have := i.isLt; simp only [List.length_append] at this; omega
        have hj2 : j.val - L₁.length < L₂.length := by
          have := j.isLt; simp only [List.length_append] at this; omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hi),
            List.getElem_append_right (Nat.le_of_not_lt hj)]
        refine hP₂.2.1 ⟨i.val - L₁.length, hi2⟩ ⟨j.val - L₁.length, hj2⟩ ?_
        intro h; have hval : i.val - L₁.length = j.val - L₁.length := Fin.mk.inj h
        exact hij (Fin.ext (by omega))
    · ext x
      simp only [Set.mem_union, List.mem_append, hP₁.2.2, hP₂.2.2]
      constructor
      · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
        · exact ⟨H, Or.inl hH, hx⟩
        · exact ⟨H, Or.inr hH, hx⟩
      · rintro ⟨H, hH | hH, hx⟩
        · exact Or.inl ⟨H, hH, hx⟩
        · exact Or.inr ⟨H, hH, hx⟩

  have hFrameSlab : ∀ (a₀ b₀ : ℝ) (q : ℝ × ℝ) (r₁ r₂ : ℝ),
      a₀ < b₀ → 0 < r₁ → r₁ < r₂ →
      let S := {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧
        r₁ ≤ max (|x 1 - q.1|) (|x 2 - q.2|) ∧
        max (|x 1 - q.1|) (|x 2 - q.2|) ≤ r₂}
      IsCompact S ∧ ∃ cells : List PolyCell3, IsPolyCellPartition S cells := by
    intro a₀ b₀ q r₁ r₂ hab hr₁ hr₁₂
    let loF : Fin 4 → R3 := fun k =>
      match k.val with
      | 0 => BraidClosure.mkR3 a₀ (q.1 + r₁) (q.2 - r₂)
      | 1 => BraidClosure.mkR3 a₀ (q.1 - r₂) (q.2 - r₂)
      | 2 => BraidClosure.mkR3 a₀ (q.1 - r₁) (q.2 + r₁)
      | _ => BraidClosure.mkR3 a₀ (q.1 - r₁) (q.2 - r₂)
    let hiF : Fin 4 → R3 := fun k =>
      match k.val with
      | 0 => BraidClosure.mkR3 b₀ (q.1 + r₂) (q.2 + r₂)
      | 1 => BraidClosure.mkR3 b₀ (q.1 - r₁) (q.2 + r₂)
      | 2 => BraidClosure.mkR3 b₀ (q.1 + r₁) (q.2 + r₂)
      | _ => BraidClosure.mkR3 b₀ (q.1 + r₁) (q.2 - r₁)
    obtain ⟨hCompF, hPartF⟩ := hBoxListPart (List.finRange 4) loF hiF (List.nodup_finRange 4)
      (by intro k _ i; fin_cases k <;> fin_cases i <;> simp [loF, hiF, BraidClosure.mkR3] <;> linarith)
      (by
        intro k₁ _ k₂ _ hne; rw [Set.disjoint_left]; intro x hx₁ hx₂
        have hx1_1 := hx₁ 1; have hx1_2 := hx₁ 2; have hx2_1 := hx₂ 1; have hx2_2 := hx₂ 2
        fin_cases k₁ <;> fin_cases k₂ <;>
          simp [loF, hiF, BraidClosure.mkR3] at hne hx1_1 hx1_2 hx2_1 hx2_2 <;> linarith)
    have hSetEq : {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧
        r₁ ≤ max (|x 1 - q.1|) (|x 2 - q.2|) ∧
        max (|x 1 - q.1|) (|x 2 - q.2|) ≤ r₂} =
        {x : R3 | ∃ k ∈ List.finRange 4, x ∈ closedBox3 (loF k) (hiF k)} := by
      ext x
      simp only [List.mem_finRange, true_and]
      constructor
      · rintro ⟨hx0a, hx0b, hM_lo, hM_hi⟩
        have hx1_abs : |x 1 - q.1| ≤ r₂ := le_trans (le_max_left _ _) hM_hi
        have hx2_abs : |x 2 - q.2| ≤ r₂ := le_trans (le_max_right _ _) hM_hi
        rcases abs_le.mp hx1_abs with ⟨hx1_lo, hx1_hi⟩
        rcases abs_le.mp hx2_abs with ⟨hx2_lo, hx2_hi⟩
        by_cases hE : q.1 + r₁ ≤ x 1
        · refine ⟨⟨0, by decide⟩, fun i => ?_⟩
          fin_cases i <;> simp [loF, hiF, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
        · by_cases hW : x 1 ≤ q.1 - r₁
          · refine ⟨⟨1, by decide⟩, fun i => ?_⟩
            fin_cases i <;> simp [loF, hiF, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
          · have hx2_big : r₁ ≤ |x 2 - q.2| := by
              rcases le_max_iff.mp hM_lo with h1 | h2
              · have : |x 1 - q.1| < r₁ := abs_lt.mpr ⟨by linarith, by linarith⟩; linarith
              · exact h2
            rcases le_abs.mp hx2_big with hN | hS
            · refine ⟨⟨2, by decide⟩, fun i => ?_⟩
              fin_cases i <;> simp [loF, hiF, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
            · refine ⟨⟨3, by decide⟩, fun i => ?_⟩
              fin_cases i <;> simp [loF, hiF, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
      · rintro ⟨k, hk⟩
        have h0 := hk 0; have h1 := hk 1; have h2 := hk 2
        fin_cases k <;> simp [loF, hiF, BraidClosure.mkR3] at h0 h1 h2
        · exact ⟨h0.1, h0.2,
            le_trans (by linarith : r₁ ≤ x 1 - q.1) (le_trans (le_abs_self _) (le_max_left _ _)),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
        · exact ⟨h0.1, h0.2,
            le_trans (by linarith : r₁ ≤ -(x 1 - q.1)) (le_trans (neg_le_abs _) (le_max_left _ _)),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
        · exact ⟨h0.1, h0.2,
            le_trans (by linarith : r₁ ≤ x 2 - q.2) (le_trans (le_abs_self _) (le_max_right _ _)),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
        · exact ⟨h0.1, h0.2,
            le_trans (by linarith : r₁ ≤ -(x 2 - q.2)) (le_trans (neg_le_abs _) (le_max_right _ _)),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
    rw [hSetEq]
    exact ⟨hCompF, _, hPartF⟩

  have hShellPart : ∀ (c : ℝ) (q : ℝ × ℝ) (r₁ r₂ : ℝ),
      0 < c → 0 < r₁ → r₁ < r₂ →
      IsCompact (sqTubeShellDom c q r₁ r₂) ∧
      ∃ cells : List PolyCell3, IsPolyCellPartition (sqTubeShellDom c q r₁ r₂) cells := by
    intro c q r₁ r₂ hc hr₁ hr₁₂
    have hEq : sqTubeShellDom c q r₁ r₂ =
        {x : R3 | -c ≤ x 0 ∧ x 0 ≤ c ∧
          r₁ ≤ max (|x 1 - q.1|) (|x 2 - q.2|) ∧
          max (|x 1 - q.1|) (|x 2 - q.2|) ≤ r₂} := by
      ext x
      change (|x 0| ≤ c ∧ _) ↔ (-c ≤ x 0 ∧ x 0 ≤ c ∧ _)
      rw [abs_le, and_assoc]
    rw [hEq]
    exact hFrameSlab (-c) c q r₁ r₂ (by linarith) hr₁ hr₁₂

  have hCompEndShell : ∀ (c_lo c_hi r₁ r₂ : ℝ),
      0 < c_lo → c_lo < c_hi → 0 < r₁ → r₁ < r₂ →
      IsCompact {x : R3 | x ∈ sqTubeShellDom c_hi p r₁ r₂ ∧ c_lo ≤ |x 0|} ∧
      ∃ cells : List PolyCell3,
        IsPolyCellPartition {x : R3 | x ∈ sqTubeShellDom c_hi p r₁ r₂ ∧ c_lo ≤ |x 0|} cells := by
    intro c_lo c_hi r₁ r₂ hclo hclohi hr₁ hr₁₂
    let E_neg := {y : R3 | -c_hi ≤ y 0 ∧ y 0 ≤ -c_lo ∧
      r₁ ≤ max (|y 1 - p.1|) (|y 2 - p.2|) ∧ max (|y 1 - p.1|) (|y 2 - p.2|) ≤ r₂}
    let E_pos := {y : R3 | c_lo ≤ y 0 ∧ y 0 ≤ c_hi ∧
      r₁ ≤ max (|y 1 - p.1|) (|y 2 - p.2|) ∧ max (|y 1 - p.1|) (|y 2 - p.2|) ≤ r₂}
    obtain ⟨hComp_neg, cells_neg, hPart_neg⟩ :=
      hFrameSlab (-c_hi) (-c_lo) p r₁ r₂ (by linarith) hr₁ hr₁₂
    obtain ⟨hComp_pos, cells_pos, hPart_pos⟩ :=
      hFrameSlab c_lo c_hi p r₁ r₂ hclohi hr₁ hr₁₂
    have hDisj_np : Disjoint E_neg E_pos := by
      rw [Set.disjoint_left]
      intro y hneg hpos
      linarith [hneg.2.1, hpos.1, hclo]
    have hEq : {x : R3 | x ∈ sqTubeShellDom c_hi p r₁ r₂ ∧ c_lo ≤ |x 0|} = E_neg ∪ E_pos := by
      ext y
      simp only [sqTubeShellDom, E_neg, E_pos, Set.mem_union, Set.mem_setOf_eq]
      constructor
      · rintro ⟨⟨hy0_hi, hr_lo, hr_hi⟩, hy0_lo⟩
        rcases abs_le.mp hy0_hi with ⟨h0a, h0b⟩
        rcases le_abs.mp hy0_lo with hpos | hneg
        · exact Or.inr ⟨hpos, h0b, hr_lo, hr_hi⟩
        · exact Or.inl ⟨h0a, by linarith, hr_lo, hr_hi⟩
      · rintro (⟨h0a, h0b, hr_lo, hr_hi⟩ | ⟨h0a, h0b, hr_lo, hr_hi⟩)
        · exact ⟨⟨abs_le.mpr ⟨h0a, by linarith⟩, hr_lo, hr_hi⟩,
            le_trans (by linarith) (neg_le_abs (y 0))⟩
        · exact ⟨⟨abs_le.mpr ⟨by linarith, h0b⟩, hr_lo, hr_hi⟩,
            le_trans h0a (le_abs_self (y 0))⟩
    rw [hEq]
    exact ⟨hComp_neg.union hComp_pos, cells_neg ++ cells_pos,
      hAppendPart hPart_neg hPart_pos (hDisj_np.mono interior_subset interior_subset)⟩

  have hHalfShellEq1 : ∀ (c δ : ℝ),
      sqTubeHalfShellDom c p r₀ δ 1 = sqTubeShellDom c p r₀ (r₀ + δ) := by
    intro c δ
    ext x
    simp only [sqTubeHalfShellDom, sqTubeShellDom, one_mul, Set.mem_setOf_eq]
    exact ⟨fun ⟨h0, hlo, hhi⟩ => ⟨h0, by linarith, by linarith⟩,
      fun ⟨h0, hlo, hhi⟩ => ⟨h0, by linarith, by linarith⟩⟩

  have hHalfShellEqNeg1 : ∀ (c δ : ℝ),
      sqTubeHalfShellDom c p r₀ δ (-1) = sqTubeShellDom c p (r₀ - δ) r₀ := by
    intro c δ
    ext x
    simp only [sqTubeHalfShellDom, sqTubeShellDom, Set.mem_setOf_eq]
    exact ⟨fun ⟨h0, hlo, hhi⟩ => ⟨h0, by linarith, by linarith⟩,
      fun ⟨h0, hlo, hhi⟩ => ⟨h0, by linarith, by linarith⟩⟩

  have hCompDomBand : ∀ L : ℝ,
      IsCompact {x : R3 | x ∈ sqTubeDom c₁ p r₀ ∧ |x 0| ≤ L} := by
    intro L
    let B : ℝ := c₁ + |p.1| + |p.2| + r₀ + 1
    have hClosed : IsClosed {x : R3 | x ∈ sqTubeDom c₁ p r₀ ∧ |x 0| ≤ L} :=
      ((isClosed_le (hCont_coord 0).abs continuous_const).inter
        (isClosed_eq hCont_rp continuous_const)).inter
        (isClosed_le (hCont_coord 0).abs continuous_const)
    refine IsCompact.of_isClosed_subset (hCompactCube B) hClosed ?_
    rintro x ⟨⟨hx0, hxr⟩, _⟩ i
    have h1 : |x 1 - p.1| ≤ r₀ := by rw [← hxr]; exact le_max_left _ _
    have h2 : |x 2 - p.2| ≤ r₀ := by rw [← hxr]; exact le_max_right _ _
    have hp1 : 0 ≤ |p.1| := abs_nonneg _
    have hp2 : 0 ≤ |p.2| := abs_nonneg _
    fin_cases i
    · change |x 0| ≤ B
      dsimp only [B]; linarith
    · change |x 1| ≤ B
      have htri : |x 1| ≤ |x 1 - p.1| + |p.1| := by
        calc |x 1| = |(x 1 - p.1) + p.1| := by ring_nf
          _ ≤ |x 1 - p.1| + |p.1| := abs_add_le _ _
      dsimp only [B]; linarith
    · change |x 2| ≤ B
      have htri : |x 2| ≤ |x 2 - p.2| + |p.2| := by
        calc |x 2| = |(x 2 - p.2) + p.2| := by ring_nf
          _ ≤ |x 2 - p.2| + |p.2| := abs_add_le _ _
      dsimp only [B]; linarith

  
  
  
  have hSqFlarePos_props : ∀ M Mp t : ℝ, 0 ≤ t →
      0 ≤ annSqFlarePos M Mp t ∧
      (t = 0 → annSqFlarePos M Mp t = 0) ∧
      annSqFlarePos Mp M (annSqFlarePos M Mp t) = t := by
    intro M Mp t ht
    unfold annSqFlarePos
    refine ⟨le_trans (by linarith) (le_max_left _ _), ?_, ?_⟩
    · rintro rfl
      have hm : min ((2 : ℝ) * 0) (0 + Mp - M) ≤ 0 := le_trans (min_le_left _ _) (by norm_num)
      simpa using max_eq_left hm
    · rcases le_total (Mp - M) (-(1 / 2 : ℝ) * t) with h1 | h1
      · have hm1 : min (2 * t) (t + Mp - M) = t + Mp - M := min_eq_right (by linarith)
        have hx1 : max ((1 / 2 : ℝ) * t) (min (2 * t) (t + Mp - M)) = (1 / 2 : ℝ) * t := by
          rw [hm1]; exact max_eq_left (by linarith)
        rw [hx1]
        have hm2 : min (2 * ((1 / 2 : ℝ) * t)) ((1 / 2 : ℝ) * t + M - Mp) = t := by
          have : 2 * ((1 / 2 : ℝ) * t) = t := by ring
          rw [this]; exact min_eq_left (by linarith)
        rw [hm2]; exact max_eq_right (by linarith)
      · rcases le_total (Mp - M) t with h2 | h2
        · have hm1 : min (2 * t) (t + Mp - M) = t + Mp - M := min_eq_right (by linarith)
          have hx1 : max ((1 / 2 : ℝ) * t) (min (2 * t) (t + Mp - M)) = t + Mp - M := by
            rw [hm1]; exact max_eq_right (by linarith)
          rw [hx1]
          have hsub : (t + Mp - M) + M - Mp = t := by ring
          rw [hsub]
          have hm2 : min (2 * (t + Mp - M)) t = t := min_eq_right (by linarith)
          rw [hm2]; exact max_eq_right (by linarith)
        · have hm1 : min (2 * t) (t + Mp - M) = 2 * t := min_eq_left (by linarith)
          have hx1 : max ((1 / 2 : ℝ) * t) (min (2 * t) (t + Mp - M)) = 2 * t := by
            rw [hm1]; exact max_eq_right (by linarith)
          rw [hx1]
          have hm2 : min (2 * (2 * t)) (2 * t + M - Mp) = 2 * t + M - Mp :=
            min_eq_right (by linarith)
          rw [hm2]
          have hhalf : (1 / 2 : ℝ) * (2 * t) = t := by ring
          rw [hhalf]; exact max_eq_left (by linarith)

  have hSqFlareCoord_props : ∀ M Mp t : ℝ,
      |annSqFlareCoord M Mp t| = annSqFlarePos M Mp (|t|) ∧
      annSqFlareCoord Mp M (annSqFlareCoord M Mp t) = t ∧
      annSqFlareCoord M M t = t := by
    intro M Mp t
    have h0_fwd := (hSqFlarePos_props M Mp 0 le_rfl).2.1 rfl
    have h0_inv := (hSqFlarePos_props Mp M 0 le_rfl).2.1 rfl
    have h0_id := (hSqFlarePos_props M M 0 le_rfl).2.1 rfl
    rcases le_total 0 t with ht | ht
    · obtain ⟨hnonneg, _, hinv⟩ := hSqFlarePos_props M Mp t ht
      have heq : annSqFlareCoord M Mp t = annSqFlarePos M Mp t := by
        unfold annSqFlareCoord
        rw [max_eq_right ht, max_eq_left (by linarith : -t ≤ 0), h0_fwd, sub_zero]
      rw [heq, abs_of_nonneg ht, abs_of_nonneg hnonneg]
      refine ⟨rfl, ?_, ?_⟩
      · unfold annSqFlareCoord
        rw [max_eq_right hnonneg, max_eq_left (by linarith : -annSqFlarePos M Mp t ≤ 0),
          h0_inv, sub_zero, hinv]
      · unfold annSqFlareCoord
        rw [max_eq_right ht, max_eq_left (by linarith : -t ≤ 0), h0_id, sub_zero]
        unfold annSqFlarePos
        have hsub : t + M - M = t := by ring
        rw [hsub, min_eq_right (by linarith), max_eq_right (by linarith)]
    · obtain ⟨hnonneg, _, hinv⟩ := hSqFlarePos_props M Mp (-t) (by linarith)
      have heq : annSqFlareCoord M Mp t = -annSqFlarePos M Mp (-t) := by
        unfold annSqFlareCoord
        rw [max_eq_left ht, max_eq_right (by linarith : 0 ≤ -t), h0_fwd, zero_sub]
      rw [heq, abs_neg, abs_of_nonpos ht, abs_of_nonneg hnonneg]
      refine ⟨rfl, ?_, ?_⟩
      · unfold annSqFlareCoord
        rw [max_eq_left (by linarith : -annSqFlarePos M Mp (-t) ≤ 0),
          neg_neg, max_eq_right hnonneg, h0_inv, zero_sub, hinv, neg_neg]
      · unfold annSqFlareCoord
        rw [max_eq_left ht, max_eq_right (by linarith : 0 ≤ -t), h0_id, zero_sub]
        unfold annSqFlarePos
        have hsub : -t + M - M = -t := by ring
        rw [hsub, min_eq_right (by linarith), max_eq_right (by linarith), neg_neg]

  have hSqFlareMax : ∀ M Mp x₁ x₂ : ℝ,
      0 ≤ M → (1 / 2 : ℝ) * M ≤ Mp → Mp ≤ 2 * M →
      max (|x₁|) (|x₂|) = M →
      max (|annSqFlareCoord M Mp x₁|) (|annSqFlareCoord M Mp x₂|) = Mp := by
    intro M Mp x₁ x₂ _ hMp_lo hMp_hi hMax
    rw [(hSqFlareCoord_props M Mp x₁).1, (hSqFlareCoord_props M Mp x₂).1]
    have hMono : ∀ a b : ℝ, a ≤ b → annSqFlarePos M Mp a ≤ annSqFlarePos M Mp b := by
      intro a b hab
      unfold annSqFlarePos
      exact max_le_max (by linarith) (min_le_min (by linarith) (by linarith))
    have hAtM : annSqFlarePos M Mp M = Mp := by
      unfold annSqFlarePos
      have hsub : M + Mp - M = Mp := by ring
      rw [hsub, min_eq_right hMp_hi, max_eq_right hMp_lo]
    rcases le_total (|x₁|) (|x₂|) with h12 | h21
    · have hM2 : |x₂| = M := by rw [← hMax, max_eq_right h12]
      rw [max_eq_right (hMono _ _ h12), hM2, hAtM]
    · have hM1 : |x₁| = M := by rw [← hMax, max_eq_left h21]
      rw [max_eq_left (hMono _ _ h21), hM1, hAtM]

  have hProj_props : ∀ (c ε : ℝ), ε ≤ r₀ / 4 →
      ∀ x ∈ sqTubeShellDom c p (r₀ - ε) (r₀ + ε),
        (annSqTubeProj p r₀ x) 0 = x 0 ∧
        annSqTubeProj p r₀ x ∈ sqTubeDom c p r₀ ∧
        (max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ → annSqTubeProj p r₀ x = x) := by
    intro c ε hε_hi x ⟨hx0, hlo, hhi⟩
    set M := max (|x 1 - p.1|) (|x 2 - p.2|)
    refine ⟨rfl, ⟨hx0, ?_⟩, ?_⟩
    · unfold annSqTubeProj
      rw [hMkR3_1, hMkR3_2, add_sub_cancel_left, add_sub_cancel_left]
      exact hSqFlareMax M r₀ (x 1 - p.1) (x 2 - p.2)
        (by linarith) (by linarith) (by linarith) rfl
    · intro hMr₀
      ext i
      fin_cases i
      · rfl
      · change p.1 + annSqFlareCoord M r₀ (x 1 - p.1) = x 1
        rw [hMr₀, (hSqFlareCoord_props r₀ r₀ (x 1 - p.1)).2.2]; ring
      · change p.2 + annSqFlareCoord M r₀ (x 2 - p.2) = x 2
        rw [hMr₀, (hSqFlareCoord_props r₀ r₀ (x 2 - p.2)).2.2]; ring

  have hShellPt_props : ∀ (c : ℝ), ∀ u ∈ sqTubeDom c p r₀, ∀ t : ℝ, |t| ≤ r₀ / 4 →
      (annShellPt p r₀ u t) 0 = u 0 ∧
      max (|(annShellPt p r₀ u t) 1 - p.1|) (|(annShellPt p r₀ u t) 2 - p.2|) = r₀ + t := by
    intro c u ⟨_, hur⟩ t ht
    rcases abs_le.mp ht with ⟨ht_lo, ht_hi⟩
    refine ⟨rfl, ?_⟩
    unfold annShellPt
    rw [hMkR3_1, hMkR3_2, add_sub_cancel_left, add_sub_cancel_left]
    exact hSqFlareMax r₀ (r₀ + t) (u 1 - p.1) (u 2 - p.2)
      (le_of_lt hr₀_pos) (by linarith) (by linarith) hur

  
  
  
  obtain ⟨M_pos, M_neg, cells_pos, cells_neg, R_box, ε₀,
      hRbox_pos, hε₀, hBdryK_eq, hComp_Mpos, hPart_Mpos, hComp_Mneg, hPart_Mneg,
      hSub_K_cube, hSub_shell_cube, hExt_in_bdry, hMid_sep, hCol_sep⟩ :=
    capped_annulus_two_sided_poly_separation _hTK hWind hMeisters η hη h_tilde h_tilde_inv
      c_in c_mid c_out p r₀ K domTris f_A hCont_ht hOpen_ht hCont_inv hLeft_ht hPA_ht
      hCutoffs hr₀_pos hK_ne hOri_K hPA_f hInj_f hImg_f hCol_f hMid_f

  have hε₀_pos : 0 < ε₀ := hε₀.1
  have hε₀_lt : ε₀ < min (r₀ / 4) (1 / 8) := hε₀.2
  have hε₀_lt_r4 : ε₀ < r₀ / 4 := lt_of_lt_of_le hε₀_lt (min_le_left _ _)

  
  let X_col1 : Set R3 := {x : R3 | x ∈ sqTubeShellDom c₁ p (r₀ - ε₀) (r₀ + ε₀) ∧ c_a ≤ |x 0|}
  have hComp_Xcol1 : IsCompact X_col1 :=
    (hCompEndShell c_a c₁ (r₀ - ε₀) (r₀ + ε₀) hca_pos (by linarith)
      (by linarith) (by linarith)).1
  let K_badU : Set R3 := X_col1 \ (h_tilde ⁻¹' U_target)
  have hComp_KbadU : IsCompact K_badU :=
    hComp_Xcol1.diff (hOpen_U.preimage hCont_ht)
  let distRp : R3 → ℝ := fun x => |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀|
  have hCont_distRp : Continuous distRp := (hCont_rp.sub continuous_const).abs

  have hEx_ε1a : ∃ ε₁a : ℝ, 0 < ε₁a ∧ ε₁a ≤ ε₀ ∧
      ∀ x : R3, c_a ≤ |x 0| → |x 0| ≤ c₁ → distRp x ≤ ε₁a → h_tilde x ∈ U_target := by
    by_cases hNe : K_badU.Nonempty
    · obtain ⟨x_min, hx_min, hMin⟩ :=
        hComp_KbadU.exists_isMinOn hNe hCont_distRp.continuousOn
      have hMin' : ∀ x ∈ K_badU, distRp x_min ≤ distRp x := isMinOn_iff.mp hMin
      have hd_pos : 0 < distRp x_min := by
        have hnn : 0 ≤ distRp x_min := abs_nonneg _
        rcases lt_or_eq_of_le hnn with hpos | hzero
        · exact hpos
        · exfalso
          have hxr : max (|x_min 1 - p.1|) (|x_min 2 - p.2|) = r₀ :=
            sub_eq_zero.mp (abs_eq_zero.mp hzero.symm)
          have hx_dom : x_min ∈ sqTubeDom c₁ p r₀ := ⟨hx_min.1.1.1, hxr⟩
          have hEq : f_A x_min = h_tilde x_min :=
            hCol_f x_min hx_dom (by linarith [hx_min.1.2])
          have hInU : h_tilde x_min ∈ U_target := by
            rw [← hEq]
            exact hSub_U (hImg_f ▸ Set.mem_image_of_mem f_A hx_dom)
          exact hx_min.2 hInU
      refine ⟨min ε₀ (distRp x_min / 2), lt_min hε₀_pos (by linarith), min_le_left _ _, ?_⟩
      intro x hx_lo hx_hi hdist
      by_contra hnotU
      have hd_le0 : distRp x ≤ ε₀ := le_trans hdist (min_le_left _ _)
      rcases abs_le.mp hd_le0 with ⟨hr1, hr2⟩
      have hx_X : x ∈ X_col1 := ⟨⟨hx_hi, by linarith, by linarith⟩, hx_lo⟩
      have hle_min : distRp x_min ≤ distRp x := hMin' x ⟨hx_X, hnotU⟩
      have hd_le2 : distRp x ≤ distRp x_min / 2 := le_trans hdist (min_le_right _ _)
      linarith
    · refine ⟨ε₀, hε₀_pos, le_rfl, ?_⟩
      intro x hx_lo hx_hi hdist
      by_contra hnotU
      rcases abs_le.mp hdist with ⟨hr1, hr2⟩
      have hx_X : x ∈ X_col1 := ⟨⟨hx_hi, by linarith, by linarith⟩, hx_lo⟩
      exact hNe ⟨x, hx_X, hnotU⟩
  obtain ⟨ε₁a, hε₁a_pos, hε₁a_le, hU_on_col1⟩ := hEx_ε1a

  
  let D_ca0 : Set R3 := {u : R3 | u ∈ sqTubeDom c₁ p r₀ ∧ |u 0| ≤ c_a0}
  let F_mid0 : Set R3 := f_A '' D_ca0
  have hComp_Fmid0 : IsCompact F_mid0 :=
    (hCompDomBand c_a0).image_of_continuousOn (hPA_f.2.2.1.mono fun _ hu => hu.1)
  let X_colOut : Set R3 := {x : R3 | x ∈ sqTubeShellDom c_out p (r₀ - ε₀) (r₀ + ε₀) ∧ c_a ≤ |x 0|}
  have hComp_XcolOut : IsCompact X_colOut :=
    (hCompEndShell c_a c_out (r₀ - ε₀) (r₀ + ε₀) hca_pos (by linarith)
      (by linarith) (by linarith)).1
  let K_badD : Set R3 := X_colOut ∩ (h_tilde ⁻¹' F_mid0)
  have hComp_KbadD : IsCompact K_badD :=
    hComp_XcolOut.inter_right (hComp_Fmid0.isClosed.preimage hCont_ht)

  have hEx_ε1 : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ ε₁a ∧
      ∀ x ∈ sqTubeShellDom c_out p (r₀ - ε₁) (r₀ + ε₁), c_a ≤ |x 0| →
        ∀ u ∈ sqTubeDom c₁ p r₀, |u 0| < c_a → h_tilde x ≠ f_A u := by
    have hEx_raw : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ ε₁a ∧
        ∀ x ∈ sqTubeShellDom c_out p (r₀ - ε₁) (r₀ + ε₁), c_a ≤ |x 0| →
          h_tilde x ∉ F_mid0 := by
      by_cases hNe : K_badD.Nonempty
      · obtain ⟨x_min, hx_min, hMin⟩ :=
          hComp_KbadD.exists_isMinOn hNe hCont_distRp.continuousOn
        have hMin' : ∀ x ∈ K_badD, distRp x_min ≤ distRp x := isMinOn_iff.mp hMin
        have hd_pos : 0 < distRp x_min := by
          have hnn : 0 ≤ distRp x_min := abs_nonneg _
          rcases lt_or_eq_of_le hnn with hpos | hzero
          · exact hpos
          · exfalso
            have hxr : max (|x_min 1 - p.1|) (|x_min 2 - p.2|) = r₀ :=
              sub_eq_zero.mp (abs_eq_zero.mp hzero.symm)
            rcases hx_min.2 with ⟨u, ⟨hu_dom, hu0⟩, hEq_fu⟩
            have hx0_ge : c_a ≤ |x_min 0| := hx_min.1.2
            rcases le_or_gt (|x_min 0|) c₁ with hle_c1 | hgt_c1
            · have hx_dom : x_min ∈ sqTubeDom c₁ p r₀ := ⟨hle_c1, hxr⟩
              have hfx : f_A x_min = h_tilde x_min :=
                hCol_f x_min hx_dom (by linarith)
              have hux : u = x_min := hInj_f hu_dom hx_dom (hEq_fu.trans hfx.symm)
              rw [hux] at hu0
              linarith
            · rcases hMid_f u hu_dom (by linarith) with ⟨w, hw0, hEq_w⟩
              have hw0' : |w 0| < c_mid := hw0
              have hwx : w = x_min := hInj_ht (hEq_w.trans hEq_fu)
              rw [hwx] at hw0'
              linarith
        refine ⟨min ε₁a (distRp x_min / 2), lt_min hε₁a_pos (by linarith), min_le_left _ _, ?_⟩
        intro x hx_sh hx_lo hmemF
        have hε_le0 : min ε₁a (distRp x_min / 2) ≤ ε₀ := le_trans (min_le_left _ _) hε₁a_le
        have hx_X : x ∈ X_colOut :=
          ⟨⟨hx_sh.1, by linarith [hx_sh.2.1], by linarith [hx_sh.2.2]⟩, hx_lo⟩
        have hle_min : distRp x_min ≤ distRp x := hMin' x ⟨hx_X, hmemF⟩
        have hd_le2 : distRp x ≤ distRp x_min / 2 :=
          abs_le.mpr ⟨by linarith [hx_sh.2.1, min_le_right ε₁a (distRp x_min / 2)],
            by linarith [hx_sh.2.2, min_le_right ε₁a (distRp x_min / 2)]⟩
        linarith
      · refine ⟨ε₁a, hε₁a_pos, le_rfl, ?_⟩
        intro x hx_sh hx_lo hmemF
        have hx_X : x ∈ X_colOut :=
          ⟨⟨hx_sh.1, by linarith [hx_sh.2.1], by linarith [hx_sh.2.2]⟩, hx_lo⟩
        exact hNe ⟨x, hx_X, hmemF⟩
    obtain ⟨ε₁, hε₁_pos, hε₁_le, hAvoidF⟩ := hEx_raw
    refine ⟨ε₁, hε₁_pos, hε₁_le, ?_⟩
    intro x hx_sh hx_lo u hu_dom hu_lt hEq
    rcases le_or_gt (|u 0|) c_a0 with hle_a0 | hgt_a0
    · exact hAvoidF x hx_sh hx_lo ⟨u, ⟨hu_dom, hle_a0⟩, hEq.symm⟩
    · have hfu : f_A u = h_tilde u := hCol_f u hu_dom (by linarith)
      have hxu : x = u := hInj_ht (hEq.trans hfu)
      rw [hxu] at hx_lo
      linarith
  obtain ⟨ε₁, hε₁_pos, hε₁_le_a, hDisj_col_mid⟩ := hEx_ε1
  have hε₁_le_0 : ε₁ ≤ ε₀ := le_trans hε₁_le_a hε₁a_le
  have hε₁_mem : ε₁ ∈ Set.Ioo (0 : ℝ) (min (r₀ / 4) (1 / 8)) :=
    ⟨hε₁_pos, lt_of_le_of_lt hε₁_le_0 hε₀_lt⟩
  have hε₁_le_r4 : ε₁ ≤ r₀ / 4 := le_of_lt (lt_of_lt_of_le hε₁_mem.2 (min_le_left _ _))

  
  let D_cb : Set R3 := {x : R3 | x ∈ sqTubeDom c₁ p r₀ ∧ |x 0| ≤ c_b}
  let K_cb : Set R3 := f_A '' D_cb
  have hComp_Kcb : IsCompact K_cb :=
    (hCompDomBand c_b).image_of_continuousOn (hPA_f.2.2.1.mono fun _ hx => hx.1)
  let x_base : R3 := BraidClosure.mkR3 0 (p.1 + r₀) p.2
  have hx_base_Dcb : x_base ∈ D_cb := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change |(0 : ℝ)| ≤ c₁; rw [abs_zero]; linarith
    · change max (|p.1 + r₀ - p.1|) (|p.2 - p.2|) = r₀
      rw [add_sub_cancel_left, sub_self, abs_zero, abs_of_pos hr₀_pos, max_eq_left (le_of_lt hr₀_pos)]
    · change |(0 : ℝ)| ≤ c_b; rw [abs_zero]; linarith
  have hNe_Kcb : K_cb.Nonempty := ⟨f_A x_base, Set.mem_image_of_mem f_A hx_base_Dcb⟩
  have hKcb_sub_mid : K_cb ⊆ h_tilde '' {u : R3 | |u 0| < c_mid} := by
    rintro z ⟨x, ⟨hx_dom, hx_cb⟩, rfl⟩
    exact hMid_f x hx_dom (lt_of_le_of_lt hx_cb hcb_mid)
  have hKcb_sub_univ : K_cb ⊆ h_tilde '' Set.univ :=
    Set.Subset.trans hKcb_sub_mid (Set.image_mono (Set.subset_univ _))

  let g0 : R3 → ℝ := fun z => |h_tilde_inv z 0|
  have hCont_g0 : ContinuousOn g0 K_cb :=
    ((hCont_coord 0).abs).comp_continuousOn (hCont_inv.mono hKcb_sub_univ)
  obtain ⟨z_max, hz_max_mem, hz_max⟩ :=
    hComp_Kcb.exists_isMaxOn hNe_Kcb hCont_g0
  have hz_max_lt : g0 z_max < c_mid := by
    rcases hKcb_sub_mid hz_max_mem with ⟨w, hw_lt, hEq_w⟩
    change |h_tilde_inv z_max 0| < c_mid
    rw [← hEq_w, hLeft_ht]
    exact hw_lt
  let c_c : ℝ := max ((c_b + c_mid) / 2) ((g0 z_max + c_mid) / 2)
  have hcb_cc : c_b < c_c := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hcc_mid : c_c < c_mid := max_lt (by linarith) (by linarith)
  have hg0_lt_cc : ∀ z ∈ K_cb, g0 z < c_c := by
    intro z hz
    have hle : g0 z ≤ g0 z_max := isMaxOn_iff.mp hz_max z hz
    have hlt2 : g0 z_max < (g0 z_max + c_mid) / 2 := by linarith
    exact lt_of_le_of_lt hle (lt_of_lt_of_le hlt2 (le_max_right _ _))

  let O_sup : Set R3 := U_target ∩ openCube3 R_box ∩ (h_tilde '' {w : R3 | |w 0| < c_c})
  have hOpen_Osup : IsOpen O_sup :=
    (hOpen_U.inter (hOpenCube R_box)).inter
      (hOpenMap_ht {w : R3 | |w 0| < c_c} (isOpen_lt (hCont_coord 0).abs continuous_const))

  have hOsup_sub_midCube : O_sup ⊆ openCube3 R_box ∩ h_tilde '' {u : R3 | |u 0| < c_mid} := by
    rintro y ⟨⟨_, hy_cube⟩, ⟨w, hw, rfl⟩⟩
    exact ⟨hy_cube, ⟨w, lt_of_lt_of_le hw (le_of_lt hcc_mid), rfl⟩⟩

  have hMid_in_Osup : ∀ x ∈ sqTubeDom c₁ p r₀, |x 0| ≤ c_b → f_A x ∈ O_sup := by
    intro x hx_dom hx_cb
    have hz_K : f_A x ∈ annSurfCarrier K := hImg_f ▸ Set.mem_image_of_mem f_A hx_dom
    have hz_Kcb : f_A x ∈ K_cb := Set.mem_image_of_mem f_A ⟨hx_dom, hx_cb⟩
    rcases hKcb_sub_univ hz_Kcb with ⟨w, _, hEq_w⟩
    refine ⟨⟨hSub_U hz_K, hSub_K_cube hz_K⟩, ⟨h_tilde_inv (f_A x), hg0_lt_cc (f_A x) hz_Kcb, ?_⟩⟩
    exact hRight_ht (f_A x) ⟨w, Set.mem_univ w, hEq_w⟩

  have hCol_Osup_iff : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ u ∈ sqTubeDom c_out p r₀, c_a ≤ |u 0| → ∀ t ∈ Set.Icc (0 : ℝ) ε₁,
        (h_tilde (annShellPt p r₀ u (σ * t)) ∈ O_sup ↔ h_tilde u ∈ O_sup) := by
    intro σ hσ u hu_dom hu_ca t ⟨ht0, ht1⟩
    set w := annShellPt p r₀ u (σ * t)
    have hσt_abs : |σ * t| = t := by
      rw [abs_mul, abs_of_nonneg ht0]
      rcases hσ with rfl | rfl <;> simp
    have hσt_r4 : |σ * t| ≤ r₀ / 4 := by linarith
    obtain ⟨hw0, hwrp⟩ := hShellPt_props c_out u hu_dom (σ * t) hσt_r4
    have hσt_le : -ε₁ ≤ σ * t ∧ σ * t ≤ ε₁ :=
      abs_le.mp (by linarith [hσt_abs, ht1] : |σ * t| ≤ ε₁)
    have hw_sh0 : w ∈ sqTubeShellDom c_out p (r₀ - ε₀) (r₀ + ε₀) :=
      ⟨by rw [hw0]; exact hu_dom.1, by rw [hwrp]; linarith, by rw [hwrp]; linarith⟩
    have hu_sh0 : u ∈ sqTubeShellDom c_out p (r₀ - ε₀) (r₀ + ε₀) :=
      ⟨hu_dom.1, by rw [hu_dom.2]; linarith, by rw [hu_dom.2]; linarith⟩
    have hw_cube : h_tilde w ∈ openCube3 R_box :=
      hSub_shell_cube (Set.mem_image_of_mem h_tilde hw_sh0)
    have hu_cube : h_tilde u ∈ openCube3 R_box :=
      hSub_shell_cube (Set.mem_image_of_mem h_tilde hu_sh0)
    rcases lt_or_ge (|u 0|) c_c with hlt_cc | hge_cc
    · have hu_c1 : |u 0| ≤ c₁ := by linarith
      have hw_U : h_tilde w ∈ U_target := by
        apply hU_on_col1 w (by rwa [hw0]) (by rwa [hw0])
        change |max (|w 1 - p.1|) (|w 2 - p.2|) - r₀| ≤ ε₁a
        rw [hwrp, add_sub_cancel_left, hσt_abs]
        exact le_trans ht1 hε₁_le_a
      have hu_U : h_tilde u ∈ U_target := by
        apply hU_on_col1 u hu_ca hu_c1
        change |max (|u 1 - p.1|) (|u 2 - p.2|) - r₀| ≤ ε₁a
        rw [hu_dom.2, sub_self, abs_zero]
        exact le_of_lt hε₁a_pos
      have hw_O : h_tilde w ∈ O_sup :=
        ⟨⟨hw_U, hw_cube⟩, ⟨w, show |w 0| < c_c by rwa [hw0], rfl⟩⟩
      have hu_O : h_tilde u ∈ O_sup := ⟨⟨hu_U, hu_cube⟩, ⟨u, hlt_cc, rfl⟩⟩
      exact ⟨fun _ => hu_O, fun _ => hw_O⟩
    · have hw_not : h_tilde w ∉ O_sup := by
        rintro ⟨_, ⟨z, hz_lt, hEq_z⟩⟩
        have hz_lt' : |z 0| < c_c := hz_lt
        have hzw : z = w := hInj_ht hEq_z
        rw [hzw, hw0] at hz_lt'
        linarith
      have hu_not : h_tilde u ∉ O_sup := by
        rintro ⟨_, ⟨z, hz_lt, hEq_z⟩⟩
        have hz_lt' : |z 0| < c_c := hz_lt
        have hzu : z = u := hInj_ht hEq_z
        rw [hzu] at hz_lt'
        linarith
      exact ⟨fun h => absurd h hw_not, fun h => absurd h hu_not⟩

  
  
  
  let f_ext : R3 → R3 := fun x => if |x 0| ≤ c₁ then f_A x else h_tilde x
  have hSub_K_T : annSurfCarrier K ⊆ f_ext '' sqTubeDom c_out p r₀ := by
    rw [← hImg_f]
    rintro y ⟨x, ⟨hx0, hxr⟩, rfl⟩
    refine ⟨x, ⟨by linarith [hc₁_def], hxr⟩, ?_⟩
    dsimp only [f_ext]
    rw [if_pos hx0]

  have hInj_ext : Set.InjOn f_ext (sqTubeDom c_out p r₀) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    dsimp only [f_ext] at hEq
    by_cases h1 : |x₁ 0| ≤ c₁ <;> by_cases h2 : |x₂ 0| ≤ c₁
    · rw [if_pos h1, if_pos h2] at hEq
      exact hInj_f ⟨h1, hx₁.2⟩ ⟨h2, hx₂.2⟩ hEq
    · exfalso
      rw [if_pos h1, if_neg h2] at hEq
      rcases le_or_gt c_in (|x₁ 0|) with hge_in | hlt_in
      · rw [hCol_f x₁ ⟨h1, hx₁.2⟩ hge_in] at hEq
        have hx12 : x₁ = x₂ := hInj_ht hEq
        rw [← hx12] at h2
        exact h2 h1
      · rcases hMid_f x₁ ⟨h1, hx₁.2⟩ (by linarith) with ⟨w, hw, hEq_w⟩
        have hw' : |w 0| < c_mid := hw
        have hwx2 : w = x₂ := hInj_ht (hEq_w.trans hEq)
        rw [hwx2] at hw'
        exact h2 (by linarith)
    · exfalso
      rw [if_neg h1, if_pos h2] at hEq
      rcases le_or_gt c_in (|x₂ 0|) with hge_in | hlt_in
      · rw [hCol_f x₂ ⟨h2, hx₂.2⟩ hge_in] at hEq
        have hx12 : x₁ = x₂ := hInj_ht hEq
        rw [hx12] at h1
        exact h1 h2
      · rcases hMid_f x₂ ⟨h2, hx₂.2⟩ (by linarith) with ⟨w, hw, hEq_w⟩
        have hw' : |w 0| < c_mid := hw
        have hwx1 : x₁ = w := hInj_ht (hEq.trans hEq_w.symm)
        rw [← hwx1] at hw'
        exact h1 (by linarith)
    · rw [if_neg h1, if_neg h2] at hEq
      exact hInj_ht hEq

  have hT_bdry_pos : f_ext '' sqTubeDom c_out p r₀ ⊆ M_pos \ interior M_pos := by
    rintro y ⟨x, hx, rfl⟩
    exact (hExt_in_bdry x hx).1
  have hT_bdry_neg : f_ext '' sqTubeDom c_out p r₀ ⊆ M_neg \ interior M_neg := by
    rintro y ⟨x, hx, rfl⟩
    exact (hExt_in_bdry x hx).2

  have hBdry_pos_eq : O_sup ∩ (M_pos \ interior M_pos) = O_sup ∩ annSurfCarrier K := by
    ext y
    exact ⟨fun ⟨hyO, hyB⟩ => ⟨hyO, (hMid_sep y (hOsup_sub_midCube hyO)).2.1.mp hyB⟩,
      fun ⟨hyO, hyK⟩ => ⟨hyO, (hMid_sep y (hOsup_sub_midCube hyO)).2.1.mpr hyK⟩⟩
  have hBdry_neg_eq : O_sup ∩ (M_neg \ interior M_neg) = O_sup ∩ annSurfCarrier K := by
    ext y
    exact ⟨fun ⟨hyO, hyB⟩ => ⟨hyO, (hMid_sep y (hOsup_sub_midCube hyO)).2.2.mp hyB⟩,
      fun ⟨hyO, hyK⟩ => ⟨hyO, (hMid_sep y (hOsup_sub_midCube hyO)).2.2.mpr hyK⟩⟩

  have hDisj_Osup_bdryK : Disjoint O_sup (annBdryCarrier K) := by
    rw [Set.disjoint_left]
    intro y hyO hyB
    rw [hBdryK_eq] at hyB
    rcases hyB with ⟨x, ⟨hx0, _⟩, rfl⟩
    rcases hyO.2 with ⟨w, hw0, hEq_w⟩
    have hw0' : |w 0| < c_c := hw0
    have hwx : w = x := hInj_ht hEq_w
    rw [hwx, hx0] at hw0'
    linarith [hc₁_def]

  have hCharts_pos : HasSmallCubeBdryChartsOn M_pos O_sup (O_sup ∩ (M_pos \ interior M_pos)) :=
    oriented_tri_surf_cube_bdry_charts hWind hSqSep M_pos O_sup cells_pos K
      hComp_Mpos hOpen_Osup hPart_Mpos hK_ne hOri_K hBdry_pos_eq hDisj_Osup_bdryK
  have hCharts_neg : HasSmallCubeBdryChartsOn M_neg O_sup (O_sup ∩ (M_neg \ interior M_neg)) :=
    oriented_tri_surf_cube_bdry_charts hWind hSqSep M_neg O_sup cells_neg K
      hComp_Mneg hOpen_Osup hPart_Mneg hK_ne hOri_K hBdry_neg_eq hDisj_Osup_bdryK

  
  let N_col : ℕ := (Int.ceil (|p.1| + |p.2| + r₀ + 2)).toNat + 1
  have hNcol_ge1 : 1 ≤ N_col := by omega
  have hNcol_bound : |p.1| + |p.2| + r₀ + 2 ≤ (N_col : ℝ) := by
    have hnonneg : 0 ≤ |p.1| + |p.2| + r₀ + 2 := by
      linarith [abs_nonneg p.1, abs_nonneg p.2]
    have hceil_nonneg : 0 ≤ Int.ceil (|p.1| + |p.2| + r₀ + 2) := Int.ceil_nonneg hnonneg
    have h1 : |p.1| + |p.2| + r₀ + 2 ≤ (Int.ceil (|p.1| + |p.2| + r₀ + 2) : ℝ) := Int.le_ceil _
    have h2 : ((Int.ceil (|p.1| + |p.2| + r₀ + 2)).toNat : ℤ) =
        Int.ceil (|p.1| + |p.2| + r₀ + 2) := Int.toNat_of_nonneg hceil_nonneg
    have h3 : (N_col : ℝ) = (Int.ceil (|p.1| + |p.2| + r₀ + 2) : ℝ) + 1 := by
      dsimp [N_col]; exact_mod_cast congrArg (· + 1) h2
    linarith

  have hSub_ht_box : {x : R3 | x ∈ sqTubeShellDom c_out p (r₀ - ε₁) (r₀ + ε₁) ∧ c_a ≤ |x 0|} ⊆
      {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N_col : ℝ) ∧ |x 2| ≤ (N_col : ℝ)} := by
    rintro x ⟨⟨hx0_hi, _, hxr_hi⟩, hx0_lo⟩
    have h1 : |x 1 - p.1| ≤ r₀ + ε₁ := le_trans (le_max_left _ _) hxr_hi
    have h2 : |x 2 - p.2| ≤ r₀ + ε₁ := le_trans (le_max_right _ _) hxr_hi
    have hε1_lt1 : ε₁ < 1 := lt_trans (lt_of_lt_of_le hε₁_mem.2 (min_le_right _ _)) (by norm_num)
    have htri1 : |x 1| ≤ |x 1 - p.1| + |p.1| := by
      calc |x 1| = |(x 1 - p.1) + p.1| := by ring_nf
        _ ≤ |x 1 - p.1| + |p.1| := abs_add_le _ _
    have htri2 : |x 2| ≤ |x 2 - p.2| + |p.2| := by
      calc |x 2| = |(x 2 - p.2) + p.2| := by ring_nf
        _ ≤ |x 2 - p.2| + |p.2| := abs_add_le _ _
    exact ⟨by linarith, by linarith, by linarith [abs_nonneg p.2], by linarith [abs_nonneg p.1]⟩

  have hPA_col_pos : IsPiecewiseAffineMapOn
      {x : R3 | x ∈ sqTubeHalfShellDom c_out p r₀ ε₁ 1 ∧ c_a ≤ |x 0|} h_tilde := by
    simp only [hHalfShellEq1]
    obtain ⟨_, cells_Epos, hPart_Epos⟩ :=
      hCompEndShell c_a c_out r₀ (r₀ + ε₁) hca_pos (by linarith) hr₀_pos (by linarith)
    refine hRestrPA _ _ cells_Epos h_tilde hPart_Epos ?_ (hPA_ht N_col hNcol_ge1)
    rintro x ⟨⟨hx0, hr1, hr2⟩, hx_lo⟩
    exact hSub_ht_box ⟨⟨hx0, by linarith, hr2⟩, hx_lo⟩

  have hPA_col_neg : IsPiecewiseAffineMapOn
      {x : R3 | x ∈ sqTubeHalfShellDom c_out p r₀ ε₁ (-1) ∧ c_a ≤ |x 0|} h_tilde := by
    simp only [hHalfShellEqNeg1]
    obtain ⟨_, cells_Eneg, hPart_Eneg⟩ :=
      hCompEndShell c_a c_out (r₀ - ε₁) r₀ hca_pos (by linarith) (by linarith) (by linarith)
    refine hRestrPA _ _ cells_Eneg h_tilde hPart_Eneg ?_ (hPA_ht N_col hNcol_ge1)
    rintro x ⟨⟨hx0, hr1, hr2⟩, hx_lo⟩
    exact hSub_ht_box ⟨⟨hx0, hr1, by linarith⟩, hx_lo⟩

  obtain ⟨γ_pos, hPA_γpos, hInj_γpos, hSubM_γpos, hOnDom_γpos, hOutO_γpos, hInO_γpos, hInT_γpos⟩ :=
    connelly_relative_annulus_internal_collar _hTK hGPA c₁ c_a c_b c_out r₀ ε₁ 1 p
      M_pos O_sup cells_pos domTris f_A h_tilde
      hca_pos hcab hcbc₁ hCut_out hr₀_pos hε₁_mem (Or.inl rfl)
      hComp_Mpos hOpen_Osup hPart_Mpos hPA_f hPA_col_pos hInj_ht.injOn
      (fun x hx hge => hCol_f x hx (by linarith))
      hInj_ext hT_bdry_pos
      (fun x hx hge => by
        rw [hHalfShellEq1] at hx
        exact (hCol_sep x ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩ hge).1 hx.2.1)
      (fun x hx hge u hu hlt => by
        rw [hHalfShellEq1] at hx
        exact hDisj_col_mid x ⟨hx.1, by linarith [hx.2.1], hx.2.2⟩ hge u hu hlt)
      (hCol_Osup_iff 1 (Or.inl rfl))
      hMid_in_Osup
      (by rw [hBdry_pos_eq]; exact Set.Subset.trans Set.inter_subset_right hSub_K_T)
      hCharts_pos

  obtain ⟨γ_neg, hPA_γneg, hInj_γneg, hSubM_γneg, hOnDom_γneg, hOutO_γneg, hInO_γneg, hInT_γneg⟩ :=
    connelly_relative_annulus_internal_collar _hTK hGPA c₁ c_a c_b c_out r₀ ε₁ (-1) p
      M_neg O_sup cells_neg domTris f_A h_tilde
      hca_pos hcab hcbc₁ hCut_out hr₀_pos hε₁_mem (Or.inr rfl)
      hComp_Mneg hOpen_Osup hPart_Mneg hPA_f hPA_col_neg hInj_ht.injOn
      (fun x hx hge => hCol_f x hx (by linarith))
      hInj_ext hT_bdry_neg
      (fun x hx hge => by
        rw [hHalfShellEqNeg1] at hx
        exact (hCol_sep x ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩ hge).2 hx.2.2)
      (fun x hx hge u hu hlt => by
        rw [hHalfShellEqNeg1] at hx
        exact hDisj_col_mid x ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩ hge u hu hlt)
      (hCol_Osup_iff (-1) (Or.inr rfl))
      hMid_in_Osup
      (by rw [hBdry_neg_eq]; exact Set.Subset.trans Set.inter_subset_right hSub_K_T)
      hCharts_neg

  
  
  
  let ε_bi : ℝ := ε₁ / 4
  have hε_bi_pos : 0 < ε_bi := by dsimp [ε_bi]; linarith
  have hε_bi_lt : ε_bi < min (r₀ / 4) (1 / 8) := by
    dsimp [ε_bi]; linarith [hε₁_mem.2]
  have hε_bi_le_1 : ε_bi ≤ ε₁ := by dsimp [ε_bi]; linarith
  have hε_bi_le_r4 : ε_bi ≤ r₀ / 4 := le_trans hε_bi_le_1 hε₁_le_r4

  let S_pos : Set R3 := sqTubeHalfShellDom c_out p r₀ ε_bi 1
  let S_neg : Set R3 := sqTubeHalfShellDom c_out p r₀ ε_bi (-1)
  let S_out : Set R3 := sqTubeShellDom c_out p (r₀ - ε_bi) (r₀ + ε_bi)

  have hUnion_Sout : S_out = S_pos ∪ S_neg := by
    ext x
    simp only [S_out, S_pos, S_neg, hHalfShellEq1, hHalfShellEqNeg1,
      sqTubeShellDom, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hx0, hlo, hhi⟩
      rcases le_total r₀ (max (|x 1 - p.1|) (|x 2 - p.2|)) with hge | hle
      · exact Or.inl ⟨hx0, hge, hhi⟩
      · exact Or.inr ⟨hx0, hlo, hle⟩
    · rintro (⟨hx0, hge, hhi⟩ | ⟨hx0, hlo, hle⟩)
      · exact ⟨hx0, by linarith, hhi⟩
      · exact ⟨hx0, hlo, by linarith⟩

  have hClosed_Spos : IsClosed S_pos := by
    rw [show S_pos = sqTubeShellDom c_out p r₀ (r₀ + ε_bi) from hHalfShellEq1 c_out ε_bi]
    exact (hShellPart c_out p r₀ (r₀ + ε_bi) hcout_pos hr₀_pos (by linarith)).1.isClosed
  have hClosed_Sneg : IsClosed S_neg := by
    rw [show S_neg = sqTubeShellDom c_out p (r₀ - ε_bi) r₀ from hHalfShellEqNeg1 c_out ε_bi]
    exact (hShellPart c_out p (r₀ - ε_bi) r₀ hcout_pos (by linarith) (by linarith)).1.isClosed
  have hComp_Sout : IsCompact S_out :=
    (hShellPart c_out p (r₀ - ε_bi) (r₀ + ε_bi) hcout_pos (by linarith) (by linarith)).1

  have hDisj_int_S : Disjoint (interior S_pos) (interior S_neg) := by
    rw [Set.disjoint_left]
    intro y hy_pos hy_neg
    have hy_p : y ∈ sqTubeShellDom c_out p r₀ (r₀ + ε_bi) :=
      (hHalfShellEq1 c_out ε_bi) ▸ interior_subset hy_pos
    have hy_n : y ∈ sqTubeShellDom c_out p (r₀ - ε_bi) r₀ :=
      (hHalfShellEqNeg1 c_out ε_bi) ▸ interior_subset hy_neg
    have hy_rp : max (|y 1 - p.1|) (|y 2 - p.2|) = r₀ := le_antisymm hy_n.2.2 hy_p.2.1
    obtain ⟨δ_b, hδ_b, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior y hy_pos
    let t_s : ℝ := min (1 / 2) (δ_b / (4 * (r₀ + 1)))
    have ht_pos : 0 < t_s := lt_min (by norm_num) (div_pos hδ_b (by linarith))
    have ht_le_half : t_s ≤ 1 / 2 := min_le_left _ _
    have ht_le_div : t_s ≤ δ_b / (4 * (r₀ + 1)) := min_le_right _ _
    let z : R3 := BraidClosure.mkR3 (y 0)
      (p.1 + (1 - t_s) * (y 1 - p.1)) (p.2 + (1 - t_s) * (y 2 - p.2))
    have hz_ball : z ∈ Metric.ball y δ_b := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hle : ‖z - y‖ ≤ 2 * (t_s * r₀) := by
        refine hNorm_le_two_sup (z - y) (t_s * r₀) (mul_nonneg (le_of_lt ht_pos) (le_of_lt hr₀_pos))
          (fun i => ?_)
        fin_cases i
        · change |y 0 - y 0| ≤ t_s * r₀
          rw [sub_self, abs_zero]
          exact mul_nonneg (le_of_lt ht_pos) (le_of_lt hr₀_pos)
        · change |p.1 + (1 - t_s) * (y 1 - p.1) - y 1| ≤ t_s * r₀
          have hEq1 : p.1 + (1 - t_s) * (y 1 - p.1) - y 1 = -(t_s * (y 1 - p.1)) := by ring
          rw [hEq1, abs_neg, abs_mul, abs_of_pos ht_pos]
          have h1_le : |y 1 - p.1| ≤ r₀ := by rw [← hy_rp]; exact le_max_left _ _
          exact mul_le_mul_of_nonneg_left h1_le (le_of_lt ht_pos)
        · change |p.2 + (1 - t_s) * (y 2 - p.2) - y 2| ≤ t_s * r₀
          have hEq2 : p.2 + (1 - t_s) * (y 2 - p.2) - y 2 = -(t_s * (y 2 - p.2)) := by ring
          rw [hEq2, abs_neg, abs_mul, abs_of_pos ht_pos]
          have h2_le : |y 2 - p.2| ≤ r₀ := by rw [← hy_rp]; exact le_max_right _ _
          exact mul_le_mul_of_nonneg_left h2_le (le_of_lt ht_pos)
      have hprod : t_s * (4 * (r₀ + 1)) ≤ δ_b :=
        (le_div_iff₀ (by linarith)).mp ht_le_div
      nlinarith
    have hz_pos : z ∈ sqTubeShellDom c_out p r₀ (r₀ + ε_bi) :=
      (hHalfShellEq1 c_out ε_bi) ▸ interior_subset (hBall hz_ball)
    have hz_ge : r₀ ≤ max (|z 1 - p.1|) (|z 2 - p.2|) := hz_pos.2.1
    change r₀ ≤ max (|p.1 + (1 - t_s) * (y 1 - p.1) - p.1|)
      (|p.2 + (1 - t_s) * (y 2 - p.2) - p.2|) at hz_ge
    rw [add_sub_cancel_left, add_sub_cancel_left, abs_mul, abs_mul,
      abs_of_pos (by linarith : 0 < 1 - t_s),
      ← mul_max_of_nonneg _ _ (by linarith : 0 ≤ 1 - t_s), hy_rp] at hz_ge
    nlinarith

  let β_A : R3 → R3 := fun x =>
    if r₀ ≤ max (|x 1 - p.1|) (|x 2 - p.2|) then γ_pos x else γ_neg x

  have hEqOn_pos : Set.EqOn β_A γ_pos S_pos := by
    intro x hx
    have hx' : x ∈ sqTubeShellDom c_out p r₀ (r₀ + ε_bi) := (hHalfShellEq1 c_out ε_bi) ▸ hx
    dsimp only [β_A]
    rw [if_pos hx'.2.1]

  have hEqOn_neg : Set.EqOn β_A γ_neg S_neg := by
    intro x hx
    have hx' : x ∈ sqTubeShellDom c_out p (r₀ - ε_bi) r₀ := (hHalfShellEqNeg1 c_out ε_bi) ▸ hx
    dsimp only [β_A]
    by_cases hge : r₀ ≤ max (|x 1 - p.1|) (|x 2 - p.2|)
    · rw [if_pos hge]
      have hx_dom : x ∈ sqTubeDom c_out p r₀ := ⟨hx'.1, le_antisymm hx'.2.2 hge⟩
      rw [hOnDom_γpos x hx_dom, hOnDom_γneg x hx_dom]
    · rw [if_neg hge]

  have hPA_β : IsPiecewiseAffineMapOn S_out β_A := by
    rw [hUnion_Sout]
    exact _hTK.2.1 S_pos S_neg β_A γ_pos γ_neg
      hClosed_Spos hClosed_Sneg hDisj_int_S hPA_γpos hPA_γneg hEqOn_pos hEqOn_neg

  have hCrossInj : ∀ x_p ∈ S_pos, ∀ x_n ∈ S_neg, γ_pos x_p = γ_neg x_n → x_p = x_n := by
    intro x_p hxp x_n hxn hEq
    by_cases hyO : γ_pos x_p ∈ O_sup
    · have hy_pos : γ_pos x_p ∈ M_pos := hSubM_γpos (Set.mem_image_of_mem γ_pos hxp)
      have hy_neg : γ_pos x_p ∈ M_neg := hEq ▸ hSubM_γneg (Set.mem_image_of_mem γ_neg hxn)
      have hy_K : γ_pos x_p ∈ annSurfCarrier K :=
        (hMid_sep (γ_pos x_p) (hOsup_sub_midCube hyO)).1.mp ⟨hy_pos, hy_neg⟩
      have hy_T : γ_pos x_p ∈ f_ext '' sqTubeDom c_out p r₀ := hSub_K_T hy_K
      have hrp_p : max (|x_p 1 - p.1|) (|x_p 2 - p.2|) = r₀ := (hInT_γpos x_p hxp).mp hy_T
      have hrp_n : max (|x_n 1 - p.1|) (|x_n 2 - p.2|) = r₀ :=
        (hInT_γneg x_n hxn).mp (hEq ▸ hy_T)
      have hxp_dom : x_p ∈ sqTubeDom c_out p r₀ := ⟨hxp.1, hrp_p⟩
      have hxn_dom : x_n ∈ sqTubeDom c_out p r₀ := ⟨hxn.1, hrp_n⟩
      rw [hOnDom_γpos x_p hxp_dom, hOnDom_γneg x_n hxn_dom] at hEq
      exact hInj_ext hxp_dom hxn_dom hEq
    · have hOut_p : f_ext (annSqTubeProj p r₀ x_p) ∉ O_sup :=
        fun hIn => hyO (hInO_γpos x_p hxp hIn)
      have hOut_n : f_ext (annSqTubeProj p r₀ x_n) ∉ O_sup :=
        fun hIn => hyO (hEq ▸ hInO_γneg x_n hxn hIn)
      rw [hOutO_γpos x_p hxp hOut_p, hOutO_γneg x_n hxn hOut_n] at hEq
      exact hInj_ht hEq

  have hInj_β : Set.InjOn β_A S_out := by
    intro x₁ hx₁ x₂ hx₂ hEq
    rw [hUnion_Sout] at hx₁ hx₂
    by_cases h1 : x₁ ∈ S_pos <;> by_cases h2 : x₂ ∈ S_pos
    · rw [hEqOn_pos h1, hEqOn_pos h2] at hEq
      exact hInj_γpos h1 h2 hEq
    · have hx₂_neg : x₂ ∈ S_neg := by
        rcases hx₂ with hp | hn; exact absurd hp h2; exact hn
      rw [hEqOn_pos h1, hEqOn_neg hx₂_neg] at hEq
      exact hCrossInj x₁ h1 x₂ hx₂_neg hEq
    · have hx₁_neg : x₁ ∈ S_neg := by
        rcases hx₁ with hp | hn; exact absurd hp h1; exact hn
      rw [hEqOn_neg hx₁_neg, hEqOn_pos h2] at hEq
      exact (hCrossInj x₂ h2 x₁ hx₁_neg hEq.symm).symm
    · have hx₁_neg : x₁ ∈ S_neg := by
        rcases hx₁ with hp | hn; exact absurd hp h1; exact hn
      have hx₂_neg : x₂ ∈ S_neg := by
        rcases hx₂ with hp | hn; exact absurd hp h2; exact hn
      rw [hEqOn_neg hx₁_neg, hEqOn_neg hx₂_neg] at hEq
      exact hInj_γneg hx₁_neg hx₂_neg hEq

  obtain ⟨β_A_inv, hPA_βinv, hLeft_β, hRight_β⟩ :=
    hCollarInv S_out β_A hComp_Sout hPA_β hInj_β

  have hPL_β : IsPLHomeoOn S_out (β_A '' S_out) β_A β_A_inv :=
    ⟨hPA_β, hPA_βinv, Set.mapsTo_image _ _,
      by rintro y ⟨x, hx, rfl⟩; rwa [hLeft_β x hx], hLeft_β, hRight_β⟩

  refine ⟨ε_bi, β_A, β_A_inv, ⟨hε_bi_pos, hε_bi_lt⟩, hPL_β, ?_, ?_, ?_⟩
  · intro x ⟨hx0, hxr⟩
    have hx_dom_out : x ∈ sqTubeDom c_out p r₀ := ⟨by linarith [hc₁_def], hxr⟩
    dsimp only [β_A]
    rw [if_pos (le_of_eq hxr.symm), hOnDom_γpos x hx_dom_out]
    dsimp only [f_ext]
    rw [if_pos hx0]
  · intro x hx hge_mid
    obtain ⟨hu0, hu_dom, _⟩ := hProj_props c_out ε_bi hε_bi_le_r4 x hx
    set u := annSqTubeProj p r₀ x
    have hfext_u : f_ext u = h_tilde u := by
      dsimp only [f_ext]
      split_ifs with hle_c1
      · exact hCol_f u ⟨hle_c1, hu_dom.2⟩ (by rw [hu0]; linarith)
      · rfl
    have hNotO_u : f_ext u ∉ O_sup := by
      rw [hfext_u]
      rintro ⟨_, ⟨w, hw_lt, hEq_w⟩⟩
      have hw_lt' : |w 0| < c_c := hw_lt
      have hwu : w = u := hInj_ht hEq_w
      rw [hwu, hu0] at hw_lt'
      linarith
    have hx_union : x ∈ S_pos ∪ S_neg := hUnion_Sout ▸ hx
    rcases hx_union with hx_pos | hx_neg
    · rw [hEqOn_pos hx_pos, hOutO_γpos x hx_pos hNotO_u]
    · rw [hEqOn_neg hx_neg, hOutO_γneg x hx_neg hNotO_u]
  · rintro y ⟨x, hx_c1, rfl⟩
    have hx_Sout : x ∈ S_out := ⟨by linarith [hx_c1.1, hc₁_def], hx_c1.2⟩
    obtain ⟨hu0, hu_dom, _⟩ := hProj_props c₁ ε_bi hε_bi_le_r4 x hx_c1
    set u := annSqTubeProj p r₀ x
    have hfext_u : f_ext u = f_A u := by
      dsimp only [f_ext]
      rw [if_pos hu_dom.1]
    have hx_union : x ∈ S_pos ∪ S_neg := hUnion_Sout ▸ hx_Sout
    by_cases hInO : f_ext u ∈ O_sup
    · rcases hx_union with hx_pos | hx_neg
      · rw [hEqOn_pos hx_pos]
        exact (hInO_γpos x hx_pos hInO).1.1
      · rw [hEqOn_neg hx_neg]
        exact (hInO_γneg x hx_neg hInO).1.1
    · have hgt_cb : c_b < |x 0| := by
        by_contra hle_cb
        push_neg at hle_cb
        exact hInO (hfext_u ▸ hMid_in_Osup u hu_dom (by rwa [hu0]))
      have hβ_eq_ht : β_A x = h_tilde x := by
        rcases hx_union with hx_pos | hx_neg
        · rw [hEqOn_pos hx_pos, hOutO_γpos x hx_pos hInO]
        · rw [hEqOn_neg hx_neg, hOutO_γneg x hx_neg hInO]
      rw [hβ_eq_ht]
      apply hU_on_col1 x (by linarith) hx_c1.1
      exact abs_le.mpr ⟨by linarith [hx_c1.2.1], by linarith [hx_c1.2.2]⟩


theorem collar_rim_pa_breakpoints_on_double_period : ∀ (c_cut c₁ : ℝ) (p : ℝ × ℝ) (r₀ : ℝ) (g_col : R3 → R3) (domTris_col : List AnnTri3),
      0 < c_cut →
      c_cut < c₁ →
      0 < r₀ →
      IsPAOnTriSurf domTris_col
        {x : R3 | x ∈ sqTubeDom c₁ p r₀ ∧ c_cut ≤ |x 0|} g_col →
      ∃ s_col_brks : List ℝ,
        2 ≤ s_col_brks.length ∧
        List.IsChain (· < ·) s_col_brks ∧
        (∀ h0 : 0 < s_col_brks.length, s_col_brks[0]'h0 = 0) ∧
        (∀ hL : s_col_brks.length - 1 < s_col_brks.length,
          s_col_brks[s_col_brks.length - 1]'hL = 16 * r₀) ∧
        (∀ r : Fin (s_col_brks.length - 1),
          let a := s_col_brks[r.val]'(Nat.lt_of_lt_of_le r.isLt (Nat.sub_le _ _))
          let b := s_col_brks[r.val + 1]'(Nat.add_lt_of_lt_sub r.isLt)
          ∀ x₀ : ℝ, |x₀| = c_cut → ∀ lam ∈ Set.Icc (0 : ℝ) 1,
            g_col (sqTubePerimPt x₀ p r₀ ((1 - lam) * a + lam * b)) =
              (1 - lam) • g_col (sqTubePerimPt x₀ p r₀ a) +
                lam • g_col (sqTubePerimPt x₀ p r₀ b)) :=
by
  intro c_cut c₁ p r₀ g_col domTris_col hc_pos hc_lt hr₀_pos hPA_col
  let D_col : Set R3 := {x : R3 | x ∈ sqTubeDom c₁ p r₀ ∧ c_cut ≤ |x 0|}
  have hCar_eq : annSurfCarrier domTris_col = D_col := hPA_col.2.1
  have hAff_tri : ∀ d ∈ domTris_col, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn g_col A (annTriSet d) :=
    hPA_col.2.2.2

  have hR3_comb2 : ∀ (α β : ℝ) (u v : R3) (j : Fin 3),
      (α • u + β • v) j = α * u j + β * v j := by
    intro α β u v j
    simp [PiLp.add_apply, PiLp.smul_apply]

  have hR3_comb3 : ∀ (w₁ w₂ w₃ : ℝ) (v₁ v₂ v₃ : R3) (j : Fin 3),
      (w₁ • v₁ + w₂ • v₂ + w₃ • v₃) j = w₁ * v₁ j + w₂ * v₂ j + w₃ * v₃ j := by
    intro w₁ w₂ w₃ v₁ v₂ v₃ j
    simp [PiLp.add_apply, PiLp.smul_apply]

  have hPerimPt0 : ∀ x₀ s : ℝ, (sqTubePerimPt x₀ p r₀ s) 0 = x₀ := fun _ _ => rfl
  have hPerimPt1 : ∀ x₀ s : ℝ,
      (sqTubePerimPt x₀ p r₀ s) 1 = p.1 + (sqPerimParam r₀ s).1 := fun _ _ => rfl
  have hPerimPt2 : ∀ x₀ s : ℝ,
      (sqTubePerimPt x₀ p r₀ s) 2 = p.2 + (sqPerimParam r₀ s).2 := fun _ _ => rfl

  have hSqPerim_eval : ∀ {s : ℝ}, 0 ≤ s → s < 8 * r₀ →
      sqPerimParam r₀ s =
        if s < 2 * r₀ then (r₀, -r₀ + s)
        else if s < 4 * r₀ then (3 * r₀ - s, r₀)
        else if s < 6 * r₀ then (-r₀, 5 * r₀ - s)
        else (-7 * r₀ + s, -r₀) := by
    intro s hs0 hs8
    have hr_not_le : ¬ r₀ ≤ 0 := not_le.mpr hr₀_pos
    have h8r_pos : 0 < 8 * r₀ := by linarith
    have hfl : Int.floor (s / (8 * r₀)) = 0 := by
      rw [Int.floor_eq_iff]
      exact ⟨by simpa using div_nonneg hs0 (le_of_lt h8r_pos),
        by simpa using (div_lt_one h8r_pos).mpr hs8⟩
    unfold sqPerimParam
    rw [if_neg hr_not_le]
    dsimp only
    rw [hfl]
    simp

  have hSqPerim_period : ∀ s : ℝ, sqPerimParam r₀ (s + 8 * r₀) = sqPerimParam r₀ s := by
    intro s
    have hr_not_le : ¬ r₀ ≤ 0 := not_le.mpr hr₀_pos
    have h8r_ne : (8 * r₀ : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have hdiv : (s + 8 * r₀) / (8 * r₀) = s / (8 * r₀) + 1 := by field_simp [h8r_ne]
    unfold sqPerimParam
    rw [if_neg hr_not_le, if_neg hr_not_le]
    dsimp only
    rw [hdiv, Int.floor_add_one]
    push_cast
    have hsub : s + 8 * r₀ - 8 * r₀ * ((Int.floor (s / (8 * r₀)) : ℝ) + 1) =
        s - 8 * r₀ * (Int.floor (s / (8 * r₀)) : ℝ) := by ring
    rw [hsub]

  have hPerimPt_period : ∀ x₀ s : ℝ,
      sqTubePerimPt x₀ p r₀ (s + 8 * r₀) = sqTubePerimPt x₀ p r₀ s := by
    intro x₀ s
    ext j
    fin_cases j <;> simp [sqTubePerimPt, BraidClosure.mkR3, hSqPerim_period s]

  have hSqPerim_max : ∀ s : ℝ,
      max (|(sqPerimParam r₀ s).1|) (|(sqPerimParam r₀ s).2|) = r₀ := by
    intro s
    have hr_not_le : ¬ r₀ ≤ 0 := not_le.mpr hr₀_pos
    have h8r_pos : 0 < 8 * r₀ := by linarith
    unfold sqPerimParam
    rw [if_neg hr_not_le]
    dsimp only
    set u : ℝ := s - 8 * r₀ * (Int.floor (s / (8 * r₀)) : ℝ)
    have hu_lo : 0 ≤ u := by
      have h1 : (Int.floor (s / (8 * r₀)) : ℝ) * (8 * r₀) ≤ s :=
        (le_div_iff₀ h8r_pos).mp (Int.floor_le (s / (8 * r₀)))
      dsimp only [u]; linarith
    have hu_hi : u < 8 * r₀ := by
      have h1 : s < ((Int.floor (s / (8 * r₀)) : ℝ) + 1) * (8 * r₀) :=
        (div_lt_iff₀ h8r_pos).mp (Int.lt_floor_add_one (s / (8 * r₀)))
      dsimp only [u]; linarith
    split_ifs with h2 h4 h6
    · dsimp only; rw [abs_of_pos hr₀_pos]; exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
    · dsimp only; rw [abs_of_pos hr₀_pos]; exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
    · dsimp only; rw [abs_neg, abs_of_pos hr₀_pos]; exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
    · dsimp only; rw [abs_neg, abs_of_pos hr₀_pos]; exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)

  have hPerim_mem_Dcol : ∀ {x₀ : ℝ}, |x₀| = c_cut → ∀ s : ℝ,
      sqTubePerimPt x₀ p r₀ s ∈ D_col := by
    intro x₀ hx₀ s
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hPerimPt0, hx₀]; exact le_of_lt hc_lt
    · rw [hPerimPt1, hPerimPt2, add_sub_cancel_left, add_sub_cancel_left]
      exact hSqPerim_max s
    · rw [hPerimPt0, hx₀]

  let ℓ_k : Fin 4 → R3 → ℝ := fun k z =>
    if k.val = 0 then z 1 - p.1
    else if k.val = 1 then z 2 - p.2
    else if k.val = 2 then -(z 1 - p.1)
    else -(z 2 - p.2)

  let τ_k : Fin 4 → R3 → ℝ := fun k z =>
    if k.val = 0 then r₀ + (z 2 - p.2)
    else if k.val = 1 then 3 * r₀ - (z 1 - p.1)
    else if k.val = 2 then 5 * r₀ - (z 2 - p.2)
    else 7 * r₀ + (z 1 - p.1)

  let ψ_k : Fin 4 → ℝ → ℝ → R3 := fun k x₀ s =>
    if k.val = 0 then BraidClosure.mkR3 x₀ (p.1 + r₀) (p.2 - r₀ + s)
    else if k.val = 1 then BraidClosure.mkR3 x₀ (p.1 + 3 * r₀ - s) (p.2 + r₀)
    else if k.val = 2 then BraidClosure.mkR3 x₀ (p.1 - r₀) (p.2 + 5 * r₀ - s)
    else BraidClosure.mkR3 x₀ (p.1 - 7 * r₀ + s) (p.2 - r₀)

  have hPhi_eq_psi : ∀ (k : Fin 4) (x₀ s : ℝ),
      2 * (k.val : ℝ) * r₀ ≤ s → s ≤ 2 * ((k.val : ℝ) + 1) * r₀ →
      sqTubePerimPt x₀ p r₀ s = ψ_k k x₀ s := by
    intro k x₀ s hs_lo hs_hi
    fin_cases k
    · change 2 * ((0 : ℕ) : ℝ) * r₀ ≤ s at hs_lo
      change s ≤ 2 * (((0 : ℕ) : ℝ) + 1) * r₀ at hs_hi
      have hs0 : 0 ≤ s := by norm_num at hs_lo; linarith
      have hs2 : s ≤ 2 * r₀ := by norm_num at hs_hi; linarith
      rcases lt_or_eq_of_le hs2 with hlt | rfl
      · have hp : sqPerimParam r₀ s = (r₀, -r₀ + s) := by
          rw [hSqPerim_eval hs0 (by linarith), if_pos hlt]
        ext j; fin_cases j <;> simp [sqTubePerimPt, ψ_k, BraidClosure.mkR3, hp] <;> try ring
      · have hp : sqPerimParam r₀ (2 * r₀) = (3 * r₀ - 2 * r₀, r₀) := by
          rw [hSqPerim_eval hs0 (by linarith), if_neg (by linarith), if_pos (by linarith)]
        ext j; fin_cases j <;> simp [sqTubePerimPt, ψ_k, BraidClosure.mkR3, hp] <;> try ring
    · change 2 * ((1 : ℕ) : ℝ) * r₀ ≤ s at hs_lo
      change s ≤ 2 * (((1 : ℕ) : ℝ) + 1) * r₀ at hs_hi
      have hs2 : 2 * r₀ ≤ s := by norm_num at hs_lo; linarith
      have hs4 : s ≤ 4 * r₀ := by norm_num at hs_hi; linarith
      rcases lt_or_eq_of_le hs4 with hlt | rfl
      · have hp : sqPerimParam r₀ s = (3 * r₀ - s, r₀) := by
          rw [hSqPerim_eval (by linarith) (by linarith), if_neg (by linarith), if_pos hlt]
        ext j; fin_cases j <;> simp [sqTubePerimPt, ψ_k, BraidClosure.mkR3, hp] <;> try ring
      · have hp : sqPerimParam r₀ (4 * r₀) = (-r₀, 5 * r₀ - 4 * r₀) := by
          rw [hSqPerim_eval (by linarith) (by linarith), if_neg (by linarith),
            if_neg (by linarith), if_pos (by linarith)]
        ext j; fin_cases j <;> simp [sqTubePerimPt, ψ_k, BraidClosure.mkR3, hp] <;> try ring
    · change 2 * ((2 : ℕ) : ℝ) * r₀ ≤ s at hs_lo
      change s ≤ 2 * (((2 : ℕ) : ℝ) + 1) * r₀ at hs_hi
      have hs4 : 4 * r₀ ≤ s := by norm_num at hs_lo; linarith
      have hs6 : s ≤ 6 * r₀ := by norm_num at hs_hi; linarith
      rcases lt_or_eq_of_le hs6 with hlt | rfl
      · have hp : sqPerimParam r₀ s = (-r₀, 5 * r₀ - s) := by
          rw [hSqPerim_eval (by linarith) (by linarith), if_neg (by linarith),
            if_neg (by linarith), if_pos hlt]
        ext j; fin_cases j <;> simp [sqTubePerimPt, ψ_k, BraidClosure.mkR3, hp] <;> try ring
      · have hp : sqPerimParam r₀ (6 * r₀) = (-7 * r₀ + 6 * r₀, -r₀) := by
          rw [hSqPerim_eval (by linarith) (by linarith), if_neg (by linarith),
            if_neg (by linarith), if_neg (by linarith)]
        ext j; fin_cases j <;> simp [sqTubePerimPt, ψ_k, BraidClosure.mkR3, hp] <;> try ring
    · change 2 * ((3 : ℕ) : ℝ) * r₀ ≤ s at hs_lo
      change s ≤ 2 * (((3 : ℕ) : ℝ) + 1) * r₀ at hs_hi
      have hs6 : 6 * r₀ ≤ s := by norm_num at hs_lo; linarith
      have hs8 : s ≤ 8 * r₀ := by norm_num at hs_hi; linarith
      rcases lt_or_eq_of_le hs8 with hlt | rfl
      · have hp : sqPerimParam r₀ s = (-7 * r₀ + s, -r₀) := by
          rw [hSqPerim_eval (by linarith) hlt, if_neg (by linarith),
            if_neg (by linarith), if_neg (by linarith)]
        ext j; fin_cases j <;> simp [sqTubePerimPt, ψ_k, BraidClosure.mkR3, hp] <;> try ring
      · have hp0 : sqPerimParam r₀ (8 * r₀) = (r₀, -r₀) := by
          have hp_per := hSqPerim_period 0
          rw [zero_add] at hp_per
          rw [hp_per, hSqPerim_eval le_rfl (by linarith), if_pos (by linarith)]
          simp
        ext j; fin_cases j <;> simp [sqTubePerimPt, ψ_k, BraidClosure.mkR3, hp0] <;> try ring

  have hPsi_combo : ∀ (k : Fin 4) (x₀ s₁ s₂ μ : ℝ),
      ψ_k k x₀ ((1 - μ) * s₁ + μ * s₂) =
        (1 - μ) • ψ_k k x₀ s₁ + μ • ψ_k k x₀ s₂ := by
    intro k x₀ s₁ s₂ μ
    ext j
    rw [hR3_comb2]
    fin_cases k <;> fin_cases j <;> dsimp [ψ_k, BraidClosure.mkR3] <;> ring

  have hTau_psi : ∀ (k : Fin 4) (x₀ s : ℝ), τ_k k (ψ_k k x₀ s) = s := by
    intro k x₀ s
    fin_cases k <;> dsimp [τ_k, ψ_k, BraidClosure.mkR3] <;> ring

  have hEll_psi : ∀ (k : Fin 4) (x₀ s : ℝ), ℓ_k k (ψ_k k x₀ s) = r₀ := by
    intro k x₀ s
    fin_cases k <;> dsimp [ℓ_k, ψ_k, BraidClosure.mkR3] <;> ring

  have hPsi_tau : ∀ (k : Fin 4) (x₀ : ℝ) (z : R3),
      z 0 = x₀ → ℓ_k k z = r₀ → ψ_k k x₀ (τ_k k z) = z := by
    intro k x₀ z hz0 hℓ
    ext j
    fin_cases k <;> dsimp [ℓ_k] at hℓ <;> fin_cases j <;>
      dsimp [ψ_k, τ_k, BraidClosure.mkR3] <;> linarith

  have hTau_bary : ∀ (k : Fin 4) (v₁ v₂ v₃ : R3) (w₁ w₂ w₃ : ℝ),
      w₁ + w₂ + w₃ = 1 →
      τ_k k (w₁ • v₁ + w₂ • v₂ + w₃ • v₃) =
        w₁ * τ_k k v₁ + w₂ * τ_k k v₂ + w₃ * τ_k k v₃ := by
    intro k v₁ v₂ v₃ w₁ w₂ w₃ hw
    have hw1 : w₁ = 1 - w₂ - w₃ := by linarith
    fin_cases k <;> dsimp [τ_k] <;> rw [hw1] <;> ring

  have hEll_bary : ∀ (k : Fin 4) (v₁ v₂ v₃ : R3) (w₁ w₂ w₃ : ℝ),
      w₁ + w₂ + w₃ = 1 →
      ℓ_k k (w₁ • v₁ + w₂ • v₂ + w₃ • v₃) =
        w₁ * ℓ_k k v₁ + w₂ * ℓ_k k v₂ + w₃ * ℓ_k k v₃ := by
    intro k v₁ v₂ v₃ w₁ w₂ w₃ hw
    have hw1 : w₁ = 1 - w₂ - w₃ := by linarith
    fin_cases k <;> dsimp [ℓ_k] <;> rw [hw1] <;> ring

  let V_list : List R3 := domTris_col.flatMap (fun d => [d.1, d.2.1, d.2.2])

  have hVert_in_Dcol : ∀ v ∈ V_list, v ∈ D_col := by
    intro v hv
    rcases List.mem_flatMap.mp hv with ⟨d, hd, hv_d⟩
    have hv_tri : v ∈ annTriSet d := by
      apply subset_convexHull ℝ ({d.1, d.2.1, d.2.2} : Set R3)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_d
      rcases hv_d with rfl | rfl | rfl <;> simp
    rw [← hCar_eq]
    exact ⟨d, hd, hv_tri⟩

  have hDcol_ell_le : ∀ z ∈ D_col, ∀ k : Fin 4, ℓ_k k z ≤ r₀ := by
    intro z hz k
    have hmax : max (|z 1 - p.1|) (|z 2 - p.2|) = r₀ := hz.1.2
    have h1 : |z 1 - p.1| ≤ r₀ := by rw [← hmax]; exact le_max_left _ _
    have h2 : |z 2 - p.2| ≤ r₀ := by rw [← hmax]; exact le_max_right _ _
    rcases abs_le.mp h1 with ⟨h1_lo, h1_hi⟩
    rcases abs_le.mp h2 with ⟨h2_lo, h2_hi⟩
    fin_cases k <;> dsimp [ℓ_k] <;> linarith

  have hVert_tau : ∀ v ∈ V_list, ∀ k : Fin 4,
      0 ≤ τ_k k v ∧ τ_k k v ≤ 8 * r₀ := by
    intro v hv k
    have hmax : max (|v 1 - p.1|) (|v 2 - p.2|) = r₀ := (hVert_in_Dcol v hv).1.2
    have h1 : |v 1 - p.1| ≤ r₀ := by rw [← hmax]; exact le_max_left _ _
    have h2 : |v 2 - p.2| ≤ r₀ := by rw [← hmax]; exact le_max_right _ _
    rcases abs_le.mp h1 with ⟨h1_lo, h1_hi⟩
    rcases abs_le.mp h2 with ⟨h2_lo, h2_hi⟩
    fin_cases k <;> dsimp [τ_k] <;> exact ⟨by linarith, by linarith⟩

  let raw_brks : List ℝ :=
    ((List.range 9).map (fun m : ℕ => 2 * (m : ℝ) * r₀)) ++
    ((List.finRange 4).flatMap (fun k =>
      V_list.flatMap (fun v => [τ_k k v, τ_k k v + 8 * r₀])))
  let S_fin : Finset ℝ := raw_brks.toFinset
  let s_col_brks : List ℝ := S_fin.sort (· ≤ ·)

  have hCorner_mem : ∀ m : ℕ, m < 9 → 2 * (m : ℝ) * r₀ ∈ S_fin := by
    intro m hm
    rw [List.mem_toFinset]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩)

  have hTau_mem0 : ∀ (k : Fin 4) (v : R3), v ∈ V_list → τ_k k v ∈ S_fin := by
    intro k v hv
    rw [List.mem_toFinset]
    apply List.mem_append_right
    rw [List.mem_flatMap]
    refine ⟨k, List.mem_finRange k, List.mem_flatMap.mpr ⟨v, hv, by simp⟩⟩

  have hTau_mem8 : ∀ (k : Fin 4) (v : R3), v ∈ V_list → τ_k k v + 8 * r₀ ∈ S_fin := by
    intro k v hv
    rw [List.mem_toFinset]
    apply List.mem_append_right
    rw [List.mem_flatMap]
    refine ⟨k, List.mem_finRange k, List.mem_flatMap.mpr ⟨v, hv, by simp⟩⟩

  have h0_mem : (0 : ℝ) ∈ S_fin := by
    have h := hCorner_mem 0 (by omega)
    norm_num at h
    exact h

  have h16_mem : 16 * r₀ ∈ S_fin := by
    have h := hCorner_mem 8 (by omega)
    have heq : 2 * ((8 : ℕ) : ℝ) * r₀ = 16 * r₀ := by ring
    rwa [heq] at h

  have hS_bounds : ∀ z ∈ S_fin, 0 ≤ z ∧ z ≤ 16 * r₀ := by
    intro z hz
    rw [List.mem_toFinset] at hz
    rcases List.mem_append.mp hz with hC | hT
    · rcases List.mem_map.mp hC with ⟨m, hm, rfl⟩
      have hm_lt : m < 9 := List.mem_range.mp hm
      have hm_le : (m : ℝ) ≤ 8 := by exact_mod_cast (by omega : m ≤ 8)
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      exact ⟨by positivity, by nlinarith⟩
    · rcases List.mem_flatMap.mp hT with ⟨k, _, hk_mem⟩
      rcases List.mem_flatMap.mp hk_mem with ⟨v, hv, hv_mem⟩
      have hvt := hVert_tau v hv k
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_mem
      rcases hv_mem with rfl | rfl
      · exact ⟨hvt.1, by linarith⟩
      · exact ⟨by linarith, by linarith⟩

  have hPair : List.Pairwise (· < ·) s_col_brks :=
    List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort S_fin)

  have hLen_eq : s_col_brks.length = S_fin.card := Finset.length_sort (· ≤ ·)

  have hBrk2 : 2 ≤ s_col_brks.length := by
    have h0_ne_16 : (0 : ℝ) ≠ 16 * r₀ := by linarith
    have hSub : ({0, 16 * r₀} : Finset ℝ) ⊆ S_fin := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact h0_mem
      · exact h16_mem
    have hCard := Finset.card_le_card hSub
    rw [Finset.card_pair h0_ne_16, ← hLen_eq] at hCard
    exact hCard

  have hBrkChain : List.IsChain (· < ·) s_col_brks := hPair.isChain

  have hBrk0 : ∀ h0 : 0 < s_col_brks.length, s_col_brks[0]'h0 = 0 := by
    intro h0
    have hmem0 : s_col_brks[0]'h0 ∈ S_fin :=
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h0)
    have hge0 : (0 : ℝ) ≤ s_col_brks[0]'h0 := (hS_bounds _ hmem0).1
    have h0_in_list : (0 : ℝ) ∈ s_col_brks := (Finset.mem_sort (· ≤ ·)).mpr h0_mem
    rcases List.mem_iff_getElem.mp h0_in_list with ⟨i, hi, hi_eq⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · exact hi_eq
    · exfalso
      have hlt := List.pairwise_iff_getElem.mp hPair 0 i h0 hi hi_pos
      linarith

  have hBrkL : ∀ hL : s_col_brks.length - 1 < s_col_brks.length,
      s_col_brks[s_col_brks.length - 1]'hL = 16 * r₀ := by
    intro hL
    have hmemL : s_col_brks[s_col_brks.length - 1]'hL ∈ S_fin :=
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hL)
    have hle16 : s_col_brks[s_col_brks.length - 1]'hL ≤ 16 * r₀ := (hS_bounds _ hmemL).2
    have h16_in_list : 16 * r₀ ∈ s_col_brks := (Finset.mem_sort (· ≤ ·)).mpr h16_mem
    rcases List.mem_iff_getElem.mp h16_in_list with ⟨i, hi, hi_eq⟩
    have hi_le : i ≤ s_col_brks.length - 1 := by omega
    rcases eq_or_lt_of_le hi_le with rfl | hi_lt
    · exact hi_eq
    · exfalso
      have hlt := List.pairwise_iff_getElem.mp hPair i (s_col_brks.length - 1) hi hL hi_lt
      linarith

  let T_bary : AnnTri3 → Set R3 := fun d =>
    {y : R3 | ∃ w₁ w₂ w₃ : ℝ,
      0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₁ + w₂ + w₃ = 1 ∧
      y = w₁ • d.1 + w₂ • d.2.1 + w₃ • d.2.2}

  have hBary3 : ∀ d : AnnTri3, annTriSet d ⊆ T_bary d := by
    intro d
    refine convexHull_min ?_ ?_
    · intro z hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
    · rintro _ ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hsum, rfl⟩
        _ ⟨w₁', w₂', w₃', hw₁', hw₂', hw₃', hsum', rfl⟩ α β hα hβ hαβ
      refine ⟨α * w₁ + β * w₁', α * w₂ + β * w₂', α * w₃ + β * w₃',
        by positivity, by positivity, by positivity, ?_, ?_⟩
      · calc (α * w₁ + β * w₁') + (α * w₂ + β * w₂') + (α * w₃ + β * w₃')
            = α * (w₁ + w₂ + w₃) + β * (w₁' + w₂' + w₃') := by ring
          _ = 1 := by rw [hsum, hsum']; linarith
      · simp only [add_smul, mul_smul, smul_add]
        abel

  refine ⟨s_col_brks, hBrk2, hBrkChain, hBrk0, hBrkL, ?_⟩
  intro r a b x₀ hx₀ lam hlam
  have hr0 : r.val < s_col_brks.length := Nat.lt_of_lt_of_le r.isLt (Nat.sub_le _ _)
  have hr1 : r.val + 1 < s_col_brks.length := Nat.add_lt_of_lt_sub r.isLt

  have hab : a < b :=
    List.pairwise_iff_getElem.mp hPair r.val (r.val + 1) hr0 hr1 (Nat.lt_succ_self _)
  have ha_mem : a ∈ S_fin := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hr0)
  have hb_mem : b ∈ S_fin := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hr1)
  have ha_lo : 0 ≤ a := (hS_bounds a ha_mem).1
  have hb_hi : b ≤ 16 * r₀ := (hS_bounds b hb_mem).2
  have ha_lt16 : a < 16 * r₀ := lt_of_lt_of_le hab hb_hi

  have hNoGap : ∀ z ∈ S_fin, ¬ (a < z ∧ z < b) := by
    rintro z hz ⟨haz, hzb⟩
    have hz_list : z ∈ s_col_brks := (Finset.mem_sort (· ≤ ·)).mpr hz
    rcases List.mem_iff_getElem.mp hz_list with ⟨i, hi, rfl⟩
    by_cases hir : i ≤ r.val
    · rcases eq_or_lt_of_le hir with rfl | hilt
      · exact lt_irrefl _ haz
      · have := List.pairwise_iff_getElem.mp hPair i r.val hi hr0 hilt
        linarith
    · have hr1_le : r.val + 1 ≤ i := by omega
      rcases eq_or_lt_of_le hr1_le with rfl | hr1lt
      · exact lt_irrefl _ hzb
      · have := List.pairwise_iff_getElem.mp hPair (r.val + 1) i hr1 hi hr1lt
        linarith

  let M_set : Finset ℕ := (Finset.range 8).filter (fun m => 2 * (m : ℝ) * r₀ ≤ a)
  have hM_ne : M_set.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    norm_num
    exact ha_lo
  let m_star : ℕ := M_set.max' hM_ne
  have hm_mem : m_star ∈ M_set := Finset.max'_mem M_set hM_ne
  have hm_lt8 : m_star < 8 := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
  have hm_lo : 2 * (m_star : ℝ) * r₀ ≤ a := (Finset.mem_filter.mp hm_mem).2
  have hm_hi_a : a < 2 * ((m_star + 1 : ℕ) : ℝ) * r₀ := by
    by_contra hge_not
    have hge : 2 * ((m_star + 1 : ℕ) : ℝ) * r₀ ≤ a := not_lt.mp hge_not
    by_cases hm7 : m_star = 7
    · rw [hm7] at hge
      norm_num at hge
      linarith
    · have hm1_lt8 : m_star + 1 < 8 := by omega
      have hm1_mem : m_star + 1 ∈ M_set :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm1_lt8, hge⟩
      have hle := Finset.le_max' M_set (m_star + 1) hm1_mem
      omega
  have hm_hi_b : b ≤ 2 * ((m_star + 1 : ℕ) : ℝ) * r₀ := by
    by_contra hgt_not
    have hgt : 2 * ((m_star + 1 : ℕ) : ℝ) * r₀ < b := not_le.mp hgt_not
    exact hNoGap (2 * ((m_star + 1 : ℕ) : ℝ) * r₀) (hCorner_mem (m_star + 1) (by omega))
      ⟨hm_hi_a, hgt⟩

  have hWallShift : ∃ (k : Fin 4) (a' b' : ℝ),
      a' < b' ∧
      2 * (k.val : ℝ) * r₀ ≤ a' ∧
      b' ≤ 2 * ((k.val : ℝ) + 1) * r₀ ∧
      (∀ v ∈ V_list, ¬ (a' < τ_k k v ∧ τ_k k v < b')) ∧
      sqTubePerimPt x₀ p r₀ a = sqTubePerimPt x₀ p r₀ a' ∧
      sqTubePerimPt x₀ p r₀ b = sqTubePerimPt x₀ p r₀ b' ∧
      sqTubePerimPt x₀ p r₀ ((1 - lam) * a + lam * b) =
        sqTubePerimPt x₀ p r₀ ((1 - lam) * a' + lam * b') := by
    by_cases hm4 : m_star < 4
    · refine ⟨⟨m_star, hm4⟩, a, b, hab, hm_lo, ?_, ?_, rfl, rfl, rfl⟩
      · simpa [Nat.cast_add, Nat.cast_one] using hm_hi_b
      · intro v hv
        exact hNoGap (τ_k ⟨m_star, hm4⟩ v) (hTau_mem0 ⟨m_star, hm4⟩ v hv)
    · let k : Fin 4 := ⟨m_star - 4, by omega⟩
      have hm_eq : (k.val + 4 : ℕ) = m_star := by dsimp [k]; omega
      have hm_cast : (m_star : ℝ) = (k.val : ℝ) + 4 := by
        have h := congrArg (Nat.cast (R := ℝ)) hm_eq
        push_cast at h
        exact h.symm
      have hm1_cast : ((m_star + 1 : ℕ) : ℝ) = (k.val : ℝ) + 5 := by
        push_cast
        linarith
      let a' : ℝ := a - 8 * r₀
      let b' : ℝ := b - 8 * r₀
      have ha'_lo_sub : 2 * (k.val : ℝ) * r₀ ≤ a' := by
        dsimp [a']
        calc 2 * (k.val : ℝ) * r₀
            = 2 * ((k.val : ℝ) + 4) * r₀ - 8 * r₀ := by ring
          _ = 2 * (m_star : ℝ) * r₀ - 8 * r₀ := by rw [hm_cast]
          _ ≤ a - 8 * r₀ := by linarith
      have hb'_hi_sub : b' ≤ 2 * ((k.val : ℝ) + 1) * r₀ := by
        dsimp [b']
        calc b - 8 * r₀
            ≤ 2 * ((m_star + 1 : ℕ) : ℝ) * r₀ - 8 * r₀ := by linarith
          _ = 2 * ((k.val : ℝ) + 5) * r₀ - 8 * r₀ := by rw [hm1_cast]
          _ = 2 * ((k.val : ℝ) + 1) * r₀ := by ring
      refine ⟨k, a', b', by dsimp [a', b']; linarith, ha'_lo_sub, hb'_hi_sub,
        ?_, ?_, ?_, ?_⟩
      · intro v hv ⟨h1, h2⟩
        apply hNoGap (τ_k k v + 8 * r₀) (hTau_mem8 k v hv)
        dsimp [a', b'] at h1 h2
        exact ⟨by linarith, by linarith⟩
      · have ha_eq : a = a' + 8 * r₀ := by dsimp [a']; ring
        rw [ha_eq, hPerimPt_period]
      · have hb_eq : b = b' + 8 * r₀ := by dsimp [b']; ring
        rw [hb_eq, hPerimPt_period]
      · have hcomb_eq : (1 - lam) * a + lam * b = ((1 - lam) * a' + lam * b') + 8 * r₀ := by
          dsimp [a', b']; ring
        rw [hcomb_eq, hPerimPt_period]

  obtain ⟨k, a', b', hab', ha'_lo, hb'_hi, hAvoid_tau, hEq_a, hEq_b, hEq_lam⟩ := hWallShift

  have hx₀_cases : x₀ = c_cut ∨ x₀ = -c_cut := (abs_eq (le_of_lt hc_pos)).mp hx₀
  let σ : ℝ := if x₀ = c_cut then 1 else -1
  have hσ_cases : σ = 1 ∨ σ = -1 := by
    dsimp [σ]
    split_ifs with h <;> simp
  have hσx₀ : σ * x₀ = c_cut := by
    dsimp [σ]
    split_ifs with h
    · rw [h]; ring
    · rcases hx₀_cases with hx1 | hx2
      · exact absurd hx1 h
      · rw [hx2]; ring

  have hSameSleeve : ∀ d ∈ domTris_col, ∀ y ∈ annTriSet d, y 0 = x₀ →
      ∀ z ∈ annTriSet d, c_cut ≤ σ * z 0 := by
    intro d hd y hy hy0 z hz
    by_contra hlt_not
    have hlt : σ * z 0 < c_cut := not_le.mp hlt_not
    have hz_D : z ∈ D_col := by rw [← hCar_eq]; exact ⟨d, hd, hz⟩
    have hz_abs : c_cut ≤ |z 0| := hz_D.2
    have hσz_le : σ * z 0 ≤ -c_cut := by
      rcases hσ_cases with hσ1 | hσn1
      · rw [hσ1, one_mul] at hlt ⊢
        rcases le_abs.mp hz_abs with h1 | h2 <;> linarith
      · rw [hσn1, neg_one_mul] at hlt ⊢
        rcases le_abs.mp hz_abs with h1 | h2 <;> linarith
    let D_den : ℝ := c_cut - σ * z 0
    have hD_pos : 0 < D_den := by dsimp [D_den]; linarith
    have hD_ne : D_den ≠ 0 := ne_of_gt hD_pos
    let α : ℝ := c_cut / D_den
    let β : ℝ := (-σ * z 0) / D_den
    have hα : 0 ≤ α := div_nonneg (le_of_lt hc_pos) (le_of_lt hD_pos)
    have hβ : 0 ≤ β := div_nonneg (by linarith) (le_of_lt hD_pos)
    have hαβ : α + β = 1 := by
      dsimp [α, β, D_den]
      field_simp [hD_ne]
      ring
    have hm_tri : α • z + β • y ∈ annTriSet d :=
      convex_convexHull ℝ _ hz hy hα hβ hαβ
    have hm_D : α • z + β • y ∈ D_col := by
      rw [← hCar_eq]; exact ⟨d, hd, hm_tri⟩
    have hm_abs : c_cut ≤ |(α • z + β • y) 0| := hm_D.2
    have hσm0 : σ * (α • z + β • y) 0 = 0 := by
      rw [hR3_comb2, hy0]
      calc σ * (α * z 0 + β * x₀)
          = α * (σ * z 0) + β * (σ * x₀) := by ring
        _ = (c_cut / D_den) * (σ * z 0) + ((-σ * z 0) / D_den) * c_cut := by
            rw [hσx₀]
        _ = 0 := by field_simp [hD_ne]; ring
    have hm0 : (α • z + β • y) 0 = 0 := by
      rcases hσ_cases with hσ1 | hσn1
      · rw [hσ1, one_mul] at hσm0; exact hσm0
      · rw [hσn1, neg_one_mul, neg_eq_zero] at hσm0; exact hσm0
    rw [hm0, abs_zero] at hm_abs
    linarith

  let s_mid : ℝ := (a' + b') / 2
  have ha'_lt_mid : a' < s_mid := by dsimp [s_mid]; linarith
  have hmid_lt_b' : s_mid < b' := by dsimp [s_mid]; linarith
  let y_mid : R3 := sqTubePerimPt x₀ p r₀ s_mid
  have hy_mid_psi : y_mid = ψ_k k x₀ s_mid :=
    hPhi_eq_psi k x₀ s_mid (by linarith) (by linarith)
  have hy_mid_D : y_mid ∈ D_col := hPerim_mem_Dcol hx₀ s_mid
  have hy_mid_car : y_mid ∈ annSurfCarrier domTris_col := by rwa [hCar_eq]
  rcases hy_mid_car with ⟨d, hd, hy_mid_tri⟩

  let v₁ : R3 := d.1
  let v₂ : R3 := d.2.1
  let v₃ : R3 := d.2.2
  obtain ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hw_sum, hy_mid_bary⟩ := hBary3 d hy_mid_tri

  have hv_mem_V : ∀ v ∈ ({v₁, v₂, v₃} : Set R3), v ∈ V_list := by
    intro v hv
    rw [List.mem_flatMap]
    refine ⟨d, hd, ?_⟩
    rcases hv with rfl | rfl | rfl <;> simp [v₁, v₂, v₃]

  have hv_mem_tri : ∀ v ∈ ({v₁, v₂, v₃} : Set R3), v ∈ annTriSet d :=
    fun v hv => subset_convexHull ℝ ({d.1, d.2.1, d.2.2} : Set R3) hv

  let f_val : R3 → ℝ := fun z => (r₀ - ℓ_k k z) + (σ * z 0 - c_cut)
  have hf_nonneg : ∀ v ∈ ({v₁, v₂, v₃} : Set R3), 0 ≤ f_val v := by
    intro v hv
    have hv_D : v ∈ D_col := hVert_in_Dcol v (hv_mem_V v hv)
    have hℓ_le : ℓ_k k v ≤ r₀ := hDcol_ell_le v hv_D k
    have hσ_ge : c_cut ≤ σ * v 0 :=
      hSameSleeve d hd y_mid hy_mid_tri (hPerimPt0 x₀ s_mid) v (hv_mem_tri v hv)
    dsimp [f_val]
    linarith

  have hf_zero_imp : ∀ v ∈ ({v₁, v₂, v₃} : Set R3), f_val v = 0 →
      ψ_k k x₀ (τ_k k v) = v := by
    intro v hv hf0
    have hv_D : v ∈ D_col := hVert_in_Dcol v (hv_mem_V v hv)
    have hℓ_le : ℓ_k k v ≤ r₀ := hDcol_ell_le v hv_D k
    have hσ_ge : c_cut ≤ σ * v 0 :=
      hSameSleeve d hd y_mid hy_mid_tri (hPerimPt0 x₀ s_mid) v (hv_mem_tri v hv)
    dsimp [f_val] at hf0
    have hℓ_eq : ℓ_k k v = r₀ := by linarith
    have hσ_eq : σ * v 0 = σ * x₀ := by linarith
    have hv0_eq : v 0 = x₀ := by
      rcases hσ_cases with hσ1 | hσn1
      · rw [hσ1, one_mul, one_mul] at hσ_eq; exact hσ_eq
      · rw [hσn1, neg_one_mul, neg_one_mul, neg_inj] at hσ_eq; exact hσ_eq
    exact hPsi_tau k x₀ v hv0_eq hℓ_eq

  have hf_sum_zero : w₁ * f_val v₁ + w₂ * f_val v₂ + w₃ * f_val v₃ = 0 := by
    have hℓ_mid : ℓ_k k y_mid = r₀ := by rw [hy_mid_psi, hEll_psi]
    have hℓ_comb : ℓ_k k y_mid = w₁ * ℓ_k k v₁ + w₂ * ℓ_k k v₂ + w₃ * ℓ_k k v₃ := by
      rw [hy_mid_bary]; exact hEll_bary k v₁ v₂ v₃ w₁ w₂ w₃ hw_sum
    have hy0_mid : y_mid 0 = x₀ := hPerimPt0 x₀ s_mid
    have hy0_comb : y_mid 0 = w₁ * v₁ 0 + w₂ * v₂ 0 + w₃ * v₃ 0 := by
      rw [hy_mid_bary]; exact hR3_comb3 w₁ w₂ w₃ v₁ v₂ v₃ 0
    have h1 : w₁ * ℓ_k k v₁ + w₂ * ℓ_k k v₂ + w₃ * ℓ_k k v₃ = r₀ := by linarith
    have h2 : σ * (w₁ * v₁ 0 + w₂ * v₂ 0 + w₃ * v₃ 0) = c_cut := by
      rw [← hy0_comb, hy0_mid, hσx₀]
    dsimp [f_val]
    calc w₁ * (r₀ - ℓ_k k v₁ + (σ * v₁ 0 - c_cut)) +
          w₂ * (r₀ - ℓ_k k v₂ + (σ * v₂ 0 - c_cut)) +
          w₃ * (r₀ - ℓ_k k v₃ + (σ * v₃ 0 - c_cut))
        = (w₁ + w₂ + w₃) * (r₀ - c_cut) -
          (w₁ * ℓ_k k v₁ + w₂ * ℓ_k k v₂ + w₃ * ℓ_k k v₃) +
          σ * (w₁ * v₁ 0 + w₂ * v₂ 0 + w₃ * v₃ 0) := by ring
      _ = 1 * (r₀ - c_cut) - r₀ + c_cut := by rw [hw_sum, h1, h2]
      _ = 0 := by ring

  have hf1_nn : 0 ≤ f_val v₁ := hf_nonneg v₁ (by simp)
  have hf2_nn : 0 ≤ f_val v₂ := hf_nonneg v₂ (by simp)
  have hf3_nn : 0 ≤ f_val v₃ := hf_nonneg v₃ (by simp)
  have hwf1_nn : 0 ≤ w₁ * f_val v₁ := mul_nonneg hw₁ hf1_nn
  have hwf2_nn : 0 ≤ w₂ * f_val v₂ := mul_nonneg hw₂ hf2_nn
  have hwf3_nn : 0 ≤ w₃ * f_val v₃ := mul_nonneg hw₃ hf3_nn

  have hw1_pos_psi : 0 < w₁ → ψ_k k x₀ (τ_k k v₁) = v₁ := by
    intro hw
    have hwf : w₁ * f_val v₁ = 0 := by linarith
    exact hf_zero_imp v₁ (by simp) ((mul_eq_zero.mp hwf).resolve_left (ne_of_gt hw))

  have hw2_pos_psi : 0 < w₂ → ψ_k k x₀ (τ_k k v₂) = v₂ := by
    intro hw
    have hwf : w₂ * f_val v₂ = 0 := by linarith
    exact hf_zero_imp v₂ (by simp) ((mul_eq_zero.mp hwf).resolve_left (ne_of_gt hw))

  have hw3_pos_psi : 0 < w₃ → ψ_k k x₀ (τ_k k v₃) = v₃ := by
    intro hw
    have hwf : w₃ * f_val v₃ = 0 := by linarith
    exact hf_zero_imp v₃ (by simp) ((mul_eq_zero.mp hwf).resolve_left (ne_of_gt hw))

  have hs_mid_bary : s_mid = w₁ * τ_k k v₁ + w₂ * τ_k k v₂ + w₃ * τ_k k v₃ := by
    calc s_mid = τ_k k (ψ_k k x₀ s_mid) := (hTau_psi k x₀ s_mid).symm
      _ = τ_k k y_mid := by rw [← hy_mid_psi]
      _ = τ_k k (w₁ • v₁ + w₂ • v₂ + w₃ • v₃) := by rw [hy_mid_bary]
      _ = w₁ * τ_k k v₁ + w₂ * τ_k k v₂ + w₃ * τ_k k v₃ :=
          hTau_bary k v₁ v₂ v₃ w₁ w₂ w₃ hw_sum

  have hEx_lo : ∃ v_lo ∈ ({v₁, v₂, v₃} : Set R3),
      ψ_k k x₀ (τ_k k v_lo) = v_lo ∧ τ_k k v_lo ≤ a' := by
    by_contra hNo
    have h1 : w₁ * b' ≤ w₁ * τ_k k v₁ := by
      rcases eq_or_lt_of_le hw₁ with hw0 | hw_pos
      · rw [← hw0, zero_mul, zero_mul]
      · have hnot_le : ¬ (τ_k k v₁ ≤ a') := fun hle =>
          hNo ⟨v₁, by simp, hw1_pos_psi hw_pos, hle⟩
        have hgt_a : a' < τ_k k v₁ := not_le.mp hnot_le
        have hge_b : b' ≤ τ_k k v₁ := by
          by_contra hlt_b
          exact hAvoid_tau v₁ (hv_mem_V v₁ (by simp)) ⟨hgt_a, not_le.mp hlt_b⟩
        exact mul_le_mul_of_nonneg_left hge_b hw₁
    have h2 : w₂ * b' ≤ w₂ * τ_k k v₂ := by
      rcases eq_or_lt_of_le hw₂ with hw0 | hw_pos
      · rw [← hw0, zero_mul, zero_mul]
      · have hnot_le : ¬ (τ_k k v₂ ≤ a') := fun hle =>
          hNo ⟨v₂, by simp, hw2_pos_psi hw_pos, hle⟩
        have hgt_a : a' < τ_k k v₂ := not_le.mp hnot_le
        have hge_b : b' ≤ τ_k k v₂ := by
          by_contra hlt_b
          exact hAvoid_tau v₂ (hv_mem_V v₂ (by simp)) ⟨hgt_a, not_le.mp hlt_b⟩
        exact mul_le_mul_of_nonneg_left hge_b hw₂
    have h3 : w₃ * b' ≤ w₃ * τ_k k v₃ := by
      rcases eq_or_lt_of_le hw₃ with hw0 | hw_pos
      · rw [← hw0, zero_mul, zero_mul]
      · have hnot_le : ¬ (τ_k k v₃ ≤ a') := fun hle =>
          hNo ⟨v₃, by simp, hw3_pos_psi hw_pos, hle⟩
        have hgt_a : a' < τ_k k v₃ := not_le.mp hnot_le
        have hge_b : b' ≤ τ_k k v₃ := by
          by_contra hlt_b
          exact hAvoid_tau v₃ (hv_mem_V v₃ (by simp)) ⟨hgt_a, not_le.mp hlt_b⟩
        exact mul_le_mul_of_nonneg_left hge_b hw₃
    have hb_le_mid : b' ≤ s_mid := by
      calc b' = (w₁ + w₂ + w₃) * b' := by rw [hw_sum, one_mul]
        _ = w₁ * b' + w₂ * b' + w₃ * b' := by ring
        _ ≤ w₁ * τ_k k v₁ + w₂ * τ_k k v₂ + w₃ * τ_k k v₃ :=
            add_le_add (add_le_add h1 h2) h3
        _ = s_mid := hs_mid_bary.symm
    linarith

  have hEx_hi : ∃ v_hi ∈ ({v₁, v₂, v₃} : Set R3),
      ψ_k k x₀ (τ_k k v_hi) = v_hi ∧ b' ≤ τ_k k v_hi := by
    by_contra hNo
    have h1 : w₁ * τ_k k v₁ ≤ w₁ * a' := by
      rcases eq_or_lt_of_le hw₁ with hw0 | hw_pos
      · rw [← hw0, zero_mul, zero_mul]
      · have hnot_ge : ¬ (b' ≤ τ_k k v₁) := fun hge =>
          hNo ⟨v₁, by simp, hw1_pos_psi hw_pos, hge⟩
        have hlt_b : τ_k k v₁ < b' := not_le.mp hnot_ge
        have hle_a : τ_k k v₁ ≤ a' := by
          by_contra hgt_a
          exact hAvoid_tau v₁ (hv_mem_V v₁ (by simp)) ⟨not_le.mp hgt_a, hlt_b⟩
        exact mul_le_mul_of_nonneg_left hle_a hw₁
    have h2 : w₂ * τ_k k v₂ ≤ w₂ * a' := by
      rcases eq_or_lt_of_le hw₂ with hw0 | hw_pos
      · rw [← hw0, zero_mul, zero_mul]
      · have hnot_ge : ¬ (b' ≤ τ_k k v₂) := fun hge =>
          hNo ⟨v₂, by simp, hw2_pos_psi hw_pos, hge⟩
        have hlt_b : τ_k k v₂ < b' := not_le.mp hnot_ge
        have hle_a : τ_k k v₂ ≤ a' := by
          by_contra hgt_a
          exact hAvoid_tau v₂ (hv_mem_V v₂ (by simp)) ⟨not_le.mp hgt_a, hlt_b⟩
        exact mul_le_mul_of_nonneg_left hle_a hw₂
    have h3 : w₃ * τ_k k v₃ ≤ w₃ * a' := by
      rcases eq_or_lt_of_le hw₃ with hw0 | hw_pos
      · rw [← hw0, zero_mul, zero_mul]
      · have hnot_ge : ¬ (b' ≤ τ_k k v₃) := fun hge =>
          hNo ⟨v₃, by simp, hw3_pos_psi hw_pos, hge⟩
        have hlt_b : τ_k k v₃ < b' := not_le.mp hnot_ge
        have hle_a : τ_k k v₃ ≤ a' := by
          by_contra hgt_a
          exact hAvoid_tau v₃ (hv_mem_V v₃ (by simp)) ⟨not_le.mp hgt_a, hlt_b⟩
        exact mul_le_mul_of_nonneg_left hle_a hw₃
    have hmid_le_a : s_mid ≤ a' := by
      calc s_mid = w₁ * τ_k k v₁ + w₂ * τ_k k v₂ + w₃ * τ_k k v₃ := hs_mid_bary
        _ ≤ w₁ * a' + w₂ * a' + w₃ * a' := add_le_add (add_le_add h1 h2) h3
        _ = (w₁ + w₂ + w₃) * a' := by ring
        _ = a' := by rw [hw_sum, one_mul]
    linarith

  obtain ⟨v_lo, hv_lo_mem, hv_lo_psi, hτ_lo_le⟩ := hEx_lo
  obtain ⟨v_hi, hv_hi_mem, hv_hi_psi, hτ_hi_ge⟩ := hEx_hi
  let τ_lo : ℝ := τ_k k v_lo
  let τ_hi : ℝ := τ_k k v_hi
  have hτ_diff_pos : 0 < τ_hi - τ_lo := by dsimp [τ_lo, τ_hi]; linarith
  have hτ_diff_ne : τ_hi - τ_lo ≠ 0 := ne_of_gt hτ_diff_pos
  have hv_lo_tri : v_lo ∈ annTriSet d := hv_mem_tri v_lo hv_lo_mem
  have hv_hi_tri : v_hi ∈ annTriSet d := hv_mem_tri v_hi hv_hi_mem

  have hSeg_in_tri : ∀ s ∈ Set.Icc a' b', sqTubePerimPt x₀ p r₀ s ∈ annTriSet d := by
    rintro s ⟨hsa, hsb⟩
    let θ : ℝ := (s - τ_lo) / (τ_hi - τ_lo)
    have hθ0 : 0 ≤ θ := div_nonneg (by dsimp [τ_lo]; linarith) (le_of_lt hτ_diff_pos)
    have h1θ0 : 0 ≤ 1 - θ := by
      have heq : 1 - θ = (τ_hi - s) / (τ_hi - τ_lo) := by
        dsimp [θ]; field_simp [hτ_diff_ne]; ring
      rw [heq]
      exact div_nonneg (by dsimp [τ_hi]; linarith) (le_of_lt hτ_diff_pos)
    have hs_eq : s = (1 - θ) * τ_lo + θ * τ_hi := by
      dsimp [θ]; field_simp [hτ_diff_ne]; ring
    have hpt_eq : sqTubePerimPt x₀ p r₀ s = (1 - θ) • v_lo + θ • v_hi := by
      rw [hPhi_eq_psi k x₀ s (by linarith) (by linarith), hs_eq,
        hPsi_combo k x₀ τ_lo τ_hi θ]
      dsimp [τ_lo, τ_hi]
      rw [hv_lo_psi, hv_hi_psi]
    rw [hpt_eq]
    exact convex_convexHull ℝ _ hv_lo_tri hv_hi_tri h1θ0 hθ0 (by ring)

  have hφa'_tri : sqTubePerimPt x₀ p r₀ a' ∈ annTriSet d :=
    hSeg_in_tri a' ⟨le_rfl, le_of_lt hab'⟩
  have hφb'_tri : sqTubePerimPt x₀ p r₀ b' ∈ annTriSet d :=
    hSeg_in_tri b' ⟨le_of_lt hab', le_rfl⟩

  rcases hlam with ⟨hlam0, hlam1⟩
  have h1lam0 : 0 ≤ 1 - lam := by linarith
  let s_lam : ℝ := (1 - lam) * a' + lam * b'
  have hs_lam_lo : a' ≤ s_lam := by
    calc a' = (1 - lam) * a' + lam * a' := by ring
      _ ≤ (1 - lam) * a' + lam * b' :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_of_lt hab') hlam0)
  have hs_lam_hi : s_lam ≤ b' := by
    calc (1 - lam) * a' + lam * b'
        ≤ (1 - lam) * b' + lam * b' :=
          add_le_add (mul_le_mul_of_nonneg_left (le_of_lt hab') h1lam0) le_rfl
      _ = b' := by ring
  have hφlam_eq : sqTubePerimPt x₀ p r₀ s_lam =
      (1 - lam) • sqTubePerimPt x₀ p r₀ a' + lam • sqTubePerimPt x₀ p r₀ b' := by
    rw [hPhi_eq_psi k x₀ s_lam (by linarith) (by linarith),
      hPhi_eq_psi k x₀ a' ha'_lo (by linarith),
      hPhi_eq_psi k x₀ b' (by linarith) hb'_hi]
    exact hPsi_combo k x₀ a' b' lam
  have hφlam_tri : sqTubePerimPt x₀ p r₀ s_lam ∈ annTriSet d :=
    hSeg_in_tri s_lam ⟨hs_lam_lo, hs_lam_hi⟩

  obtain ⟨A, hA⟩ := hAff_tri d hd
  rw [hEq_lam, hEq_a, hEq_b]
  change g_col (sqTubePerimPt x₀ p r₀ s_lam) =
    (1 - lam) • g_col (sqTubePerimPt x₀ p r₀ a') + lam • g_col (sqTubePerimPt x₀ p r₀ b')
  rw [hA hφlam_tri, hA hφa'_tri, hA hφb'_tri, hφlam_eq]
  exact Convex.combo_affine_apply (by ring : (1 - lam) + lam = 1)


theorem periodic_curve_simple_poly_calibration : ∀ (P : ℝ) (β : ℝ → R3) (C : List R3) (hPos : 0 < C.length),
      0 < P →
      3 ≤ C.length →
      C.Nodup →
      Continuous β →
      (∀ s : ℝ, β (s + P) = β s) →
      (∀ s₁ s₂ : ℝ, β s₁ = β s₂ ↔ ∃ k : ℤ, s₁ - s₂ = P * (k : ℝ)) →
      {y : R3 | ∃ e ∈ cycleDirEdges C, y ∈ segment ℝ e.1 e.2} = Set.range β →
      (∀ e₁ ∈ cycleDirEdges C, ∀ e₂ ∈ cycleDirEdges C,
        segment ℝ e₁.1 e₁.2 ∩ segment ℝ e₂.1 e₂.2 =
          convexHull ℝ (({e₁.1, e₁.2} : Set R3) ∩ {e₂.1, e₂.2})) →
      ∃ (s_seq : ℤ → ℝ) (ε : ℝ),
        (ε = 1 ∨ ε = -1) ∧
        (∀ m₁ m₂ : ℤ, m₁ < m₂ → 0 < ε * (s_seq m₂ - s_seq m₁)) ∧
        (∀ m : ℤ, s_seq (m + (C.length : ℤ)) = s_seq m + P * ε) ∧
        (∀ m : ℤ,
          β (s_seq m) = cycGet C hPos m ∧
          β '' Set.Icc (min (s_seq m) (s_seq (m + 1))) (max (s_seq m) (s_seq (m + 1))) =
            segment ℝ (cycGet C hPos m) (cycGet C hPos (m + 1))) :=
by
  intro P β C hPos hP hLen3 hNodup hCont _hPer hModP hRange hSegInter
  classical
  let M : ℕ := C.length
  have hM3 : 3 ≤ M := hLen3
  have hM_pos : 0 < M := hPos
  let vPt : Fin M → R3 := fun i => C[i.val]'i.isLt
  let nextIdx : Fin M → Fin M := fun i => ⟨(i.val + 1) % M, Nat.mod_lt _ hM_pos⟩
  let edgeSeg : Fin M → Set R3 := fun i => segment ℝ (vPt i) (vPt (nextIdx i))
  let edgeOpen : Fin M → Set R3 := fun i => openSegment ℝ (vPt i) (vPt (nextIdx i))
  let otherSegs : Fin M → Set R3 := fun i => ⋃ j ∈ Finset.univ.erase i, edgeSeg j

  have hEdgeMem : ∀ i : Fin M, (vPt i, vPt (nextIdx i)) ∈ cycleDirEdges C := by
    intro i
    unfold cycleDirEdges
    rw [List.mem_map]
    exact ⟨i, List.mem_finRange i, rfl⟩

  have hUnion : (⋃ i : Fin M, edgeSeg i) = Set.range β := by
    rw [← hRange]
    ext y
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · rintro ⟨i, hy⟩
      exact ⟨(vPt i, vPt (nextIdx i)), hEdgeMem i, hy⟩
    · rintro ⟨e, he, hy⟩
      unfold cycleDirEdges at he
      rcases List.mem_map.mp he with ⟨i, _, rfl⟩
      exact ⟨i, hy⟩

  have hSegInterFin : ∀ i j : Fin M,
      edgeSeg i ∩ edgeSeg j =
        convexHull ℝ (({vPt i, vPt (nextIdx i)} : Set R3) ∩ {vPt j, vPt (nextIdx j)}) :=
    fun i j => hSegInter _ (hEdgeMem i) _ (hEdgeMem j)

  have hVInj : Function.Injective vPt := by
    intro i j hij
    exact Fin.ext ((hNodup.getElem_inj_iff (hi := i.isLt) (hj := j.isLt)).mp hij)

  have hNextNe : ∀ i : Fin M, nextIdx i ≠ i := by
    intro i hEq
    have hval : (i.val + 1) % M = i.val := congrArg Fin.val hEq
    have hi_lt : i.val < M := i.isLt
    by_cases hlast : i.val + 1 < M
    · rw [Nat.mod_eq_of_lt hlast] at hval
      omega
    · have hEqM : i.val + 1 = M := by omega
      rw [hEqM, Nat.mod_self] at hval
      omega

  have hEndsNe : ∀ i : Fin M, vPt i ≠ vPt (nextIdx i) :=
    fun i h => hNextNe i (hVInj h).symm

  have hNotSubPair : ∀ i j : Fin M, j ≠ i →
      ¬ (({vPt i, vPt (nextIdx i)} : Set R3) ⊆ {vPt j, vPt (nextIdx j)}) := by
    intro i j hji hSub
    have hi_mem : vPt i ∈ ({vPt j, vPt (nextIdx j)} : Set R3) := hSub (by simp)
    have hni_mem : vPt (nextIdx i) ∈ ({vPt j, vPt (nextIdx j)} : Set R3) := hSub (by simp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi_mem hni_mem
    have hij_ne : vPt i ≠ vPt j := fun h => hji (hVInj h).symm
    have hi_eq_nj : nextIdx j = i := by
      rcases hi_mem with h1 | h2
      · exact absurd h1 hij_ne
      · exact (hVInj h2).symm
    have hni_ne_nj : vPt (nextIdx i) ≠ vPt (nextIdx j) := by
      rw [hi_eq_nj]
      exact (hEndsNe i).symm
    have hni_eq_j : nextIdx i = j := by
      rcases hni_mem with h1 | h2
      · exact hVInj h1
      · exact absurd h2 hni_ne_nj
    have hv1 : (j.val + 1) % M = i.val := congrArg Fin.val hi_eq_nj
    have hv2 : (i.val + 1) % M = j.val := congrArg Fin.val hni_eq_j
    have hi_lt : i.val < M := i.isLt
    have hj_lt : j.val < M := j.isLt
    by_cases hj1 : j.val + 1 < M <;> by_cases hi1 : i.val + 1 < M
    · rw [Nat.mod_eq_of_lt hj1] at hv1
      rw [Nat.mod_eq_of_lt hi1] at hv2
      omega
    · rw [Nat.mod_eq_of_lt hj1] at hv1
      have hiM : i.val + 1 = M := by omega
      rw [hiM, Nat.mod_self] at hv2
      omega
    · have hjM : j.val + 1 = M := by omega
      rw [hjM, Nat.mod_self] at hv1
      rw [Nat.mod_eq_of_lt hi1] at hv2
      omega
    · have hjM : j.val + 1 = M := by omega
      have hiM : i.val + 1 = M := by omega
      exact hji (Fin.ext (by omega))

  have hNext2Ne : ∀ i : Fin M, nextIdx (nextIdx i) ≠ i := by
    intro i hEq
    refine hNotSubPair i (nextIdx i) (hNextNe i) ?_
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
    rcases hz with rfl | rfl
    · right
      change vPt i = vPt (nextIdx (nextIdx i))
      rw [hEq]
    · left
      rfl

  have hInterSub : ∀ i j : Fin M, j ≠ i →
      edgeSeg i ∩ edgeSeg j ⊆ ({vPt i, vPt (nextIdx i)} : Set R3) := by
    intro i j hji
    rw [hSegInterFin i j]
    let S_ij : Set R3 := ({vPt i, vPt (nextIdx i)} : Set R3) ∩ {vPt j, vPt (nextIdx j)}
    change convexHull ℝ S_ij ⊆ ({vPt i, vPt (nextIdx i)} : Set R3)
    by_cases hp : vPt i ∈ ({vPt j, vPt (nextIdx j)} : Set R3)
    · have hnq : vPt (nextIdx i) ∉ ({vPt j, vPt (nextIdx j)} : Set R3) := by
        intro hq
        refine hNotSubPair i j hji ?_
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact hp
        · exact hq
      have hS_eq : S_ij = {vPt i} := by
        ext z
        simp only [S_ij, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl, hzj⟩
          · rfl
          · exact absurd hzj hnq
        · rintro rfl
          exact ⟨Or.inl rfl, hp⟩
      rw [hS_eq, convexHull_singleton]
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact Or.inl rfl
    · by_cases hq : vPt (nextIdx i) ∈ ({vPt j, vPt (nextIdx j)} : Set R3)
      · have hS_eq : S_ij = {vPt (nextIdx i)} := by
          ext z
          simp only [S_ij, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl, hzj⟩
            · exact absurd hzj hp
            · rfl
          · rintro rfl
            exact ⟨Or.inr rfl, hq⟩
        rw [hS_eq, convexHull_singleton]
        intro z hz
        rw [Set.mem_singleton_iff.mp hz]
        exact Or.inr rfl
      · have hS_eq : S_ij = ∅ := by
          ext z
          simp only [S_ij, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨rfl | rfl, hzj⟩
          · exact hp hzj
          · exact hq hzj
        rw [hS_eq, convexHull_empty]
        exact Set.empty_subset _

  have hSubEndpoints : ∀ i : Fin M,
      edgeSeg i ∩ otherSegs i ⊆ ({vPt i, vPt (nextIdx i)} : Set R3) := by
    intro i y ⟨hy_i, hy_other⟩
    simp only [otherSegs, Set.mem_iUnion] at hy_other
    rcases hy_other with ⟨j, hj_mem, hy_j⟩
    exact hInterSub i j (Finset.ne_of_mem_erase hj_mem) ⟨hy_i, hy_j⟩

  have hCoverRange : ∀ i : Fin M, edgeSeg i ∪ otherSegs i = Set.range β := by
    intro i
    rw [← hUnion]
    ext y
    simp only [Set.mem_union, otherSegs, Set.mem_iUnion]
    constructor
    · rintro (hy | ⟨j, _, hy⟩)
      · exact ⟨i, hy⟩
      · exact ⟨j, hy⟩
    · rintro ⟨j, hy⟩
      by_cases hji : j = i
      · subst hji; exact Or.inl hy
      · exact Or.inr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hy⟩

  have hSegDecomp : ∀ i : Fin M,
      edgeSeg i = insert (vPt i) (insert (vPt (nextIdx i)) (edgeOpen i)) :=
    fun i => (insert_endpoints_openSegment ℝ (vPt i) (vPt (nextIdx i))).symm

  have hLeftNotOpen : ∀ i : Fin M, vPt i ∉ edgeOpen i :=
    fun i h => hEndsNe i (left_mem_openSegment_iff.mp h)

  have hRightNotOpen : ∀ i : Fin M, vPt (nextIdx i) ∉ edgeOpen i :=
    fun i h => hEndsNe i (right_mem_openSegment_iff.mp h)

  have hDisjOpenOther : ∀ i : Fin M, Disjoint (edgeOpen i) (otherSegs i) := by
    intro i
    rw [Set.disjoint_left]
    intro y hy_open hy_other
    have hy_seg : y ∈ edgeSeg i := openSegment_subset_segment ℝ _ _ hy_open
    have hy_end : y ∈ ({vPt i, vPt (nextIdx i)} : Set R3) :=
      hSubEndpoints i ⟨hy_seg, hy_other⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy_end
    rcases hy_end with rfl | rfl
    · exact hLeftNotOpen i hy_open
    · exact hRightNotOpen i hy_open

  have hClosedSeg : ∀ j : Fin M, IsClosed (edgeSeg j) := by
    intro j
    have hEq : edgeSeg j =
        (fun θ : ℝ => (1 - θ) • vPt j + θ • vPt (nextIdx j)) '' Set.Icc (0 : ℝ) 1 := by
      ext y
      simp only [edgeSeg, segment, Set.mem_setOf_eq, Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨a, b, ha, hb, hab, rfl⟩
        refine ⟨b, ⟨hb, by linarith⟩, ?_⟩
        rw [show 1 - b = a by linarith]
      · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
        exact ⟨1 - θ, θ, by linarith, h0, by ring, rfl⟩
    rw [hEq]
    have hContAff : Continuous (fun θ : ℝ => (1 - θ) • vPt j + θ • vPt (nextIdx j)) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    exact (isCompact_Icc.image hContAff).isClosed

  have hClosedOther : ∀ i : Fin M, IsClosed (otherSegs i) :=
    fun i => isClosed_biUnion_finset (fun j _ => hClosedSeg j)

  have hFundRange : ∀ c : ℝ, β '' Set.Icc c (c + P) = Set.range β := by
    intro c
    apply Set.Subset.antisymm (Set.image_subset_range _ _)
    rintro y ⟨s, rfl⟩
    let k : ℤ := Int.floor ((s - c) / P)
    let s' : ℝ := s - P * (k : ℝ)
    have hfl_lo : (k : ℝ) * P ≤ s - c :=
      (le_div_iff₀ hP).mp (Int.floor_le ((s - c) / P))
    have hfl_hi : s - c < ((k : ℝ) + 1) * P :=
      (div_lt_iff₀ hP).mp (Int.lt_floor_add_one ((s - c) / P))
    refine ⟨s', ⟨by dsimp [s']; linarith, by dsimp [s']; linarith⟩, ?_⟩
    exact (hModP s' s).mpr ⟨-k, by dsimp [s']; push_cast; ring⟩

  have hDichotomy : ∀ (i : Fin M) (J : Set ℝ),
      IsPreconnected J →
      (∀ z ∈ J, β z ≠ vPt i ∧ β z ≠ vPt (nextIdx i)) →
      (∀ z ∈ J, β z ∈ edgeOpen i) ∨ (∀ z ∈ J, β z ∈ otherSegs i) := by
    intro i J hPreJ hAvoid
    by_cases hAllOpen : ∀ z ∈ J, β z ∈ edgeOpen i
    · exact Or.inl hAllOpen
    · push_neg at hAllOpen
      obtain ⟨z₁, hz₁, hz₁_not⟩ := hAllOpen
      right
      intro z₂ hz₂
      by_contra hz₂_not
      let F₁ : Set ℝ := β ⁻¹' (edgeSeg i)
      let F₂ : Set ℝ := β ⁻¹' (otherSegs i)
      have hF₁ : IsClosed F₁ := (hClosedSeg i).preimage hCont
      have hF₂ : IsClosed F₂ := (hClosedOther i).preimage hCont
      have hz₁_U₁ : z₁ ∈ F₁ᶜ := by
        intro hz₁_in
        have hmem : β z₁ ∈ edgeSeg i := hz₁_in
        rw [hSegDecomp i] at hmem
        simp only [Set.mem_insert_iff] at hmem
        rcases hmem with hEq1 | hEq2 | hOpen
        · exact (hAvoid z₁ hz₁).1 hEq1
        · exact (hAvoid z₁ hz₁).2 hEq2
        · exact hz₁_not hOpen
      have hz₂_U₂ : z₂ ∈ F₂ᶜ := hz₂_not
      have hSubUV : J ⊆ F₁ᶜ ∪ F₂ᶜ := by
        intro z hz
        by_cases hz1 : z ∈ F₁
        · right
          intro hz2
          have hEnd : β z ∈ ({vPt i, vPt (nextIdx i)} : Set R3) :=
            hSubEndpoints i ⟨hz1, hz2⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hEnd
          rcases hEnd with hEq1 | hEq2
          · exact (hAvoid z hz).1 hEq1
          · exact (hAvoid z hz).2 hEq2
        · exact Or.inl hz1
      obtain ⟨z, hzJ, hzU₁, hzU₂⟩ :=
        hPreJ (F₁ᶜ) (F₂ᶜ) (isOpen_compl_iff.mpr hF₁) (isOpen_compl_iff.mpr hF₂) hSubUV
          ⟨z₁, hz₁, hz₁_U₁⟩ ⟨z₂, hz₂, hz₂_U₂⟩
      have hzRange : β z ∈ edgeSeg i ∪ otherSegs i := by
        rw [hCoverRange i]
        exact ⟨z, rfl⟩
      rcases hzRange with h1 | h2
      · exact hzU₁ h1
      · exact hzU₂ h2

  have hEdgeCalib : ∀ i : Fin M, ∃ a b : ℝ,
      β a = vPt i ∧
      β b = vPt (nextIdx i) ∧
      β '' Set.Ioo (min a b) (max a b) ⊆ edgeOpen i ∧
      β '' Set.Icc (min a b) (max a b) = edgeSeg i := by
    intro i
    let p : R3 := vPt i
    let q : R3 := vPt (nextIdx i)
    have hp_range : p ∈ Set.range β := by
      rw [← hCoverRange i]
      exact Or.inl (left_mem_segment ℝ p q)
    have hq_range : q ∈ Set.range β := by
      rw [← hCoverRange i]
      exact Or.inl (right_mem_segment ℝ p q)
    obtain ⟨a, hβa⟩ := hp_range
    obtain ⟨b₀, hβb₀⟩ := hq_range
    let k₀ : ℤ := Int.floor ((b₀ - a) / P)
    let b_plus : ℝ := b₀ - P * (k₀ : ℝ)
    let b_minus : ℝ := b_plus - P
    have hβ_plus : β b_plus = q := by
      calc β b_plus = β b₀ := (hModP b_plus b₀).mpr ⟨-k₀, by dsimp [b_plus]; push_cast; ring⟩
        _ = q := hβb₀
    have hβ_minus : β b_minus = q := by
      calc β b_minus = β b_plus := (hModP b_minus b_plus).mpr ⟨-1, by dsimp [b_minus]; push_cast; ring⟩
        _ = q := hβ_plus
    have ha_le_bp : a ≤ b_plus := by
      have h1 : (k₀ : ℝ) * P ≤ b₀ - a := (le_div_iff₀ hP).mp (Int.floor_le ((b₀ - a) / P))
      dsimp [b_plus]
      linarith
    have ha_ne_bp : a ≠ b_plus := by
      intro hEq
      apply hEndsNe i
      change p = q
      rw [← hβa, ← hβ_plus, hEq]
    have ha_lt_bp : a < b_plus := lt_of_le_of_ne ha_le_bp ha_ne_bp
    have hbp_lt_aP : b_plus < a + P := by
      have h1 : b₀ - a < ((k₀ : ℝ) + 1) * P :=
        (div_lt_iff₀ hP).mp (Int.lt_floor_add_one ((b₀ - a) / P))
      dsimp [b_plus]
      linarith
    have hbm_lt_a : b_minus < a := by dsimp [b_minus]; linarith
    have haP_lt_bm : a - P < b_minus := by dsimp [b_minus]; linarith
    have hbm_add_P : b_minus + P = b_plus := by dsimp [b_minus]; ring

    have hAvoidSub : ∀ z : ℝ, b_minus < z → z < b_plus → z ≠ a → β z ≠ p ∧ β z ≠ q := by
      intro z hlo hhi hne
      constructor
      · intro hzp
        rw [← hβa] at hzp
        obtain ⟨k, hk⟩ := (hModP z a).mp hzp
        have hk_gt : 0 < P * ((k : ℝ) + 1) := by linarith
        have hk_lt : 0 < P * (1 - (k : ℝ)) := by linarith
        have hk_gt' : (-1 : ℝ) < (k : ℝ) := by
          linarith [(mul_pos_iff_of_pos_left hP).mp hk_gt]
        have hk_lt' : (k : ℝ) < (1 : ℝ) := by
          linarith [(mul_pos_iff_of_pos_left hP).mp hk_lt]
        have hk_int1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt'
        have hk_int2 : k < (1 : ℤ) := by exact_mod_cast hk_lt'
        have hk0 : k = 0 := by omega
        apply hne
        rw [hk0] at hk
        push_cast at hk
        linarith
      · intro hzq
        rw [← hβ_plus] at hzq
        obtain ⟨k, hk⟩ := (hModP z b_plus).mp hzq
        have hk_gt : 0 < P * ((k : ℝ) + 1) := by dsimp [b_minus] at hlo; linarith
        have hk_lt : 0 < P * (-(k : ℝ)) := by linarith
        have hk_gt' : (-1 : ℝ) < (k : ℝ) := by
          linarith [(mul_pos_iff_of_pos_left hP).mp hk_gt]
        have hk_lt' : (k : ℝ) < (0 : ℝ) := by
          linarith [(mul_pos_iff_of_pos_left hP).mp hk_lt]
        have hk_int1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt'
        have hk_int2 : k < (0 : ℤ) := by exact_mod_cast hk_lt'
        omega

    have hLocateOpen : ∀ y : R3, y ∈ Set.range β → y ≠ p → y ≠ q →
        ∃ s : ℝ, (s ∈ Set.Ioo b_minus a ∨ s ∈ Set.Ioo a b_plus) ∧ β s = y := by
      intro y hy hyp hyq
      rw [← hFundRange b_minus, hbm_add_P] at hy
      rcases hy with ⟨s, ⟨hs_lo, hs_hi⟩, hβs⟩
      have hs_ne_bm : s ≠ b_minus := fun h => hyq (by rw [← hβs, h, hβ_minus])
      have hs_ne_bp : s ≠ b_plus := fun h => hyq (by rw [← hβs, h, hβ_plus])
      have hs_ne_a : s ≠ a := fun h => hyp (by rw [← hβs, h, hβa])
      have hs_gt_bm : b_minus < s := lt_of_le_of_ne hs_lo hs_ne_bm.symm
      have hs_lt_bp : s < b_plus := lt_of_le_of_ne hs_hi hs_ne_bp
      rcases lt_trichotomy s a with hlt | rfl | hgt
      · exact ⟨s, Or.inl ⟨hs_gt_bm, hlt⟩, hβs⟩
      · exact absurd rfl hs_ne_a
      · exact ⟨s, Or.inr ⟨hgt, hs_lt_bp⟩, hβs⟩

    let mid_i : R3 := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
    have hmid_open : mid_i ∈ edgeOpen i :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hmid_ne_p : mid_i ≠ p := by
      intro h; apply hLeftNotOpen i; change p ∈ edgeOpen i; rwa [← h]
    have hmid_ne_q : mid_i ≠ q := by
      intro h; apply hRightNotOpen i; change q ∈ edgeOpen i; rwa [← h]
    have hmid_range : mid_i ∈ Set.range β := by
      rw [← hCoverRange i]
      exact Or.inl (openSegment_subset_segment ℝ p q hmid_open)
    obtain ⟨s_mid, hs_mid_mem, hs_mid_eq⟩ :=
      hLocateOpen mid_i hmid_range hmid_ne_p hmid_ne_q

    let w_out : R3 := vPt (nextIdx (nextIdx i))
    have hw_other : w_out ∈ otherSegs i := by
      simp only [otherSegs, Set.mem_iUnion]
      refine ⟨nextIdx i, Finset.mem_erase.mpr ⟨hNextNe i, Finset.mem_univ _⟩, ?_⟩
      exact right_mem_segment ℝ (vPt (nextIdx i)) w_out
    have hw_ne_p : w_out ≠ p := fun h => hNext2Ne i (hVInj h)
    have hw_ne_q : w_out ≠ q := (hEndsNe (nextIdx i)).symm
    have hw_range : w_out ∈ Set.range β := by
      rw [← hCoverRange i]
      exact Or.inr hw_other
    obtain ⟨s_out, hs_out_mem, hs_out_eq⟩ :=
      hLocateOpen w_out hw_range hw_ne_p hw_ne_q

    have hDicPlus := hDichotomy i (Set.Ioo a b_plus) isPreconnected_Ioo
      (fun z ⟨hz1, hz2⟩ => hAvoidSub z (lt_trans hbm_lt_a hz1) hz2 (ne_of_gt hz1))
    have hDicMinus := hDichotomy i (Set.Ioo b_minus a) isPreconnected_Ioo
      (fun z ⟨hz1, hz2⟩ => hAvoidSub z hz1 (lt_trans hz2 ha_lt_bp) (ne_of_lt hz2))

    rcases hDicPlus with hPlusOpen | hPlusOther <;>
      rcases hDicMinus with hMinusOpen | hMinusOther
    · exfalso
      have hw_open : w_out ∈ edgeOpen i := by
        rw [← hs_out_eq]
        rcases hs_out_mem with hm | hp
        · exact hMinusOpen s_out hm
        · exact hPlusOpen s_out hp
      exact Set.disjoint_left.mp (hDisjOpenOther i) hw_open hw_other
    · refine ⟨a, b_plus, hβa, hβ_plus, ?_, ?_⟩
      · rw [min_eq_left (le_of_lt ha_lt_bp), max_eq_right (le_of_lt ha_lt_bp)]
        rintro _ ⟨z, hz, rfl⟩
        exact hPlusOpen z hz
      · rw [min_eq_left (le_of_lt ha_lt_bp), max_eq_right (le_of_lt ha_lt_bp)]
        apply Set.Subset.antisymm
        · rintro _ ⟨s, ⟨hs1, hs2⟩, rfl⟩
          rcases eq_or_lt_of_le hs1 with rfl | hgt
          · rw [hβa]; exact left_mem_segment ℝ p q
          · rcases lt_or_eq_of_le hs2 with hlt | rfl
            · exact openSegment_subset_segment ℝ p q (hPlusOpen s ⟨hgt, hlt⟩)
            · rw [hβ_plus]; exact right_mem_segment ℝ p q
        · intro y hy
          rw [hSegDecomp i] at hy
          simp only [Set.mem_insert_iff] at hy
          rcases hy with rfl | rfl | hy_open
          · exact ⟨a, ⟨le_rfl, le_of_lt ha_lt_bp⟩, hβa⟩
          · exact ⟨b_plus, ⟨le_of_lt ha_lt_bp, le_rfl⟩, hβ_plus⟩
          · have hy_ne_p : y ≠ p := by
              intro h; apply hLeftNotOpen i; change p ∈ edgeOpen i; rwa [← h]
            have hy_ne_q : y ≠ q := by
              intro h; apply hRightNotOpen i; change q ∈ edgeOpen i; rwa [← h]
            have hy_range : y ∈ Set.range β := by
              rw [← hCoverRange i]
              exact Or.inl (openSegment_subset_segment ℝ p q hy_open)
            obtain ⟨s, hs_mem, hβs⟩ := hLocateOpen y hy_range hy_ne_p hy_ne_q
            rcases hs_mem with hm | hp
            · exfalso
              have hy_other : y ∈ otherSegs i := by
                rw [← hβs]
                exact hMinusOther s hm
              exact Set.disjoint_left.mp (hDisjOpenOther i) hy_open hy_other
            · exact ⟨s, ⟨le_of_lt hp.1, le_of_lt hp.2⟩, hβs⟩
    · refine ⟨a, b_minus, hβa, hβ_minus, ?_, ?_⟩
      · rw [min_eq_right (le_of_lt hbm_lt_a), max_eq_left (le_of_lt hbm_lt_a)]
        rintro _ ⟨z, hz, rfl⟩
        exact hMinusOpen z hz
      · rw [min_eq_right (le_of_lt hbm_lt_a), max_eq_left (le_of_lt hbm_lt_a)]
        apply Set.Subset.antisymm
        · rintro _ ⟨s, ⟨hs1, hs2⟩, rfl⟩
          rcases eq_or_lt_of_le hs1 with rfl | hgt
          · rw [hβ_minus]; exact right_mem_segment ℝ p q
          · rcases lt_or_eq_of_le hs2 with hlt | rfl
            · exact openSegment_subset_segment ℝ p q (hMinusOpen s ⟨hgt, hlt⟩)
            · rw [hβa]; exact left_mem_segment ℝ p q
        · intro y hy
          rw [hSegDecomp i] at hy
          simp only [Set.mem_insert_iff] at hy
          rcases hy with rfl | rfl | hy_open
          · exact ⟨a, ⟨le_of_lt hbm_lt_a, le_rfl⟩, hβa⟩
          · exact ⟨b_minus, ⟨le_rfl, le_of_lt hbm_lt_a⟩, hβ_minus⟩
          · have hy_ne_p : y ≠ p := by
              intro h; apply hLeftNotOpen i; change p ∈ edgeOpen i; rwa [← h]
            have hy_ne_q : y ≠ q := by
              intro h; apply hRightNotOpen i; change q ∈ edgeOpen i; rwa [← h]
            have hy_range : y ∈ Set.range β := by
              rw [← hCoverRange i]
              exact Or.inl (openSegment_subset_segment ℝ p q hy_open)
            obtain ⟨s, hs_mem, hβs⟩ := hLocateOpen y hy_range hy_ne_p hy_ne_q
            rcases hs_mem with hm | hp
            · exact ⟨s, ⟨le_of_lt hm.1, le_of_lt hm.2⟩, hβs⟩
            · exfalso
              have hy_other : y ∈ otherSegs i := by
                rw [← hβs]
                exact hPlusOther s hp
              exact Set.disjoint_left.mp (hDisjOpenOther i) hy_open hy_other
    · exfalso
      have hmid_other : mid_i ∈ otherSegs i := by
        rw [← hs_mid_eq]
        rcases hs_mid_mem with hm | hp
        · exact hMinusOther s_mid hm
        · exact hPlusOther s_mid hp
      exact Set.disjoint_left.mp (hDisjOpenOther i) hmid_open hmid_other

  let a_fn : Fin M → ℝ := fun i => Classical.choose (hEdgeCalib i)
  let b_fn : Fin M → ℝ := fun i => Classical.choose (Classical.choose_spec (hEdgeCalib i))
  have ha_fn : ∀ i : Fin M, β (a_fn i) = vPt i :=
    fun i => (Classical.choose_spec (Classical.choose_spec (hEdgeCalib i))).1
  have hb_fn : ∀ i : Fin M, β (b_fn i) = vPt (nextIdx i) :=
    fun i => (Classical.choose_spec (Classical.choose_spec (hEdgeCalib i))).2.1
  have hOpen_fn : ∀ i : Fin M,
      β '' Set.Ioo (min (a_fn i) (b_fn i)) (max (a_fn i) (b_fn i)) ⊆ edgeOpen i :=
    fun i => (Classical.choose_spec (Classical.choose_spec (hEdgeCalib i))).2.2.1
  have hIcc_fn : ∀ i : Fin M,
      β '' Set.Icc (min (a_fn i) (b_fn i)) (max (a_fn i) (b_fn i)) = edgeSeg i :=
    fun i => (Classical.choose_spec (Classical.choose_spec (hEdgeCalib i))).2.2.2
  have hab_ne : ∀ i : Fin M, a_fn i ≠ b_fn i := by
    intro i hEq
    apply hEndsNe i
    rw [← ha_fn i, ← hb_fn i, hEq]

  let δ : Fin M → ℝ := fun i => b_fn i - a_fn i
  have hδ_ne : ∀ i : Fin M, δ i ≠ 0 :=
    fun i => sub_ne_zero.mpr (hab_ne i).symm
  let pref : ℕ → ℝ := fun r =>
    a_fn ⟨0, hM_pos⟩ + ∑ j ∈ Finset.range r, (if hj : j < M then δ ⟨j, hj⟩ else 0)
  let S_tot : ℝ := ∑ j ∈ Finset.range M, (if hj : j < M then δ ⟨j, hj⟩ else 0)
  let s_seq : ℤ → ℝ := fun m =>
    pref (m % (M : ℤ)).toNat + ((m / (M : ℤ) : ℤ) : ℝ) * S_tot

  have hPref0 : pref 0 = a_fn ⟨0, hM_pos⟩ := by
    simp [pref]
  have hPrefM : pref M = a_fn ⟨0, hM_pos⟩ + S_tot := rfl
  have hPrefSucc : ∀ (r : ℕ) (hr : r < M), pref (r + 1) = pref r + δ ⟨r, hr⟩ := by
    intro r hr
    dsimp only [pref]
    rw [Finset.sum_range_succ, dif_pos hr, add_assoc]

  have hM_zpos : (0 : ℤ) < (M : ℤ) := Nat.cast_pos.mpr hM_pos
  have hM_zne : (M : ℤ) ≠ 0 := ne_of_gt hM_zpos

  have hModCast : ∀ m : ℤ, (((m % (M : ℤ)).toNat : ℕ) : ℤ) = m % (M : ℤ) :=
    fun m => Int.toNat_of_nonneg (Int.emod_nonneg m hM_zne)

  have hModLt : ∀ m : ℤ, (m % (M : ℤ)).toNat < M := by
    intro m
    have h1 : m % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos m hM_zpos
    have h2 := hModCast m
    omega

  have hDecompInt : ∀ m : ℤ,
      m = (((m % (M : ℤ)).toNat : ℕ) : ℤ) + (m / (M : ℤ)) * (M : ℤ) := by
    intro m
    rw [hModCast m]
    have h := Int.emod_add_mul_ediv m (M : ℤ)
    linarith

  have hPer_raw : ∀ m : ℤ, s_seq (m + (M : ℤ)) = s_seq m + S_tot := by
    intro m
    have h1 : (m + (M : ℤ)) % (M : ℤ) = m % (M : ℤ) := by
      simpa using Int.add_mul_emod_self_right m 1 (M : ℤ)
    have h2 : (m + (M : ℤ)) / (M : ℤ) = m / (M : ℤ) + 1 := by
      simpa using Int.add_mul_ediv_right m 1 hM_zne
    dsimp only [s_seq]
    rw [h1, h2]
    push_cast
    ring

  have hStep_s : ∀ (m : ℤ) (hr : (m % (M : ℤ)).toNat < M),
      ((m + 1) % (M : ℤ)).toNat = ((m % (M : ℤ)).toNat + 1) % M ∧
      s_seq (m + 1) - s_seq m = δ ⟨(m % (M : ℤ)).toNat, hr⟩ := by
    intro m hr
    set r : ℕ := (m % (M : ℤ)).toNat
    set d : ℤ := m / (M : ℤ)
    have hm_eq : m + 1 = ((r + 1 : ℕ) : ℤ) + d * (M : ℤ) := by
      have hd := hDecompInt m
      change m = (r : ℤ) + d * (M : ℤ) at hd
      push_cast
      omega
    by_cases hr1 : r + 1 < M
    · have hmod : (m + 1) % (M : ℤ) = ((r + 1 : ℕ) : ℤ) := by
        rw [hm_eq, Int.add_mul_emod_self_right]
        exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr hr1)
      have hdiv : (m + 1) / (M : ℤ) = d := by
        rw [hm_eq, Int.add_mul_ediv_right _ d hM_zne,
          Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr hr1), zero_add]
      have htoNat : ((m + 1) % (M : ℤ)).toNat = r + 1 := by
        rw [hmod]; omega
      refine ⟨by rw [htoNat, Nat.mod_eq_of_lt hr1], ?_⟩
      change pref ((m + 1) % (M : ℤ)).toNat + (((m + 1) / (M : ℤ) : ℤ) : ℝ) * S_tot -
          (pref r + (d : ℝ) * S_tot) = δ ⟨r, hr⟩
      rw [htoNat, hdiv, hPrefSucc r hr]
      ring
    · have hrM : r + 1 = M := by omega
      have hm_eq' : m + 1 = 0 + (d + 1) * (M : ℤ) := by
        rw [hm_eq, hrM]
        push_cast
        ring
      have hmod : (m + 1) % (M : ℤ) = 0 := by
        rw [hm_eq', Int.add_mul_emod_self_right]
        exact Int.emod_eq_of_lt le_rfl hM_zpos
      have hdiv : (m + 1) / (M : ℤ) = d + 1 := by
        rw [hm_eq', Int.add_mul_ediv_right _ (d + 1) hM_zne,
          Int.ediv_eq_zero_of_lt le_rfl hM_zpos, zero_add]
      have htoNat : ((m + 1) % (M : ℤ)).toNat = 0 := by
        rw [hmod]; rfl
      refine ⟨by rw [htoNat, hrM, Nat.mod_self], ?_⟩
      change pref ((m + 1) % (M : ℤ)).toNat + (((m + 1) / (M : ℤ) : ℤ) : ℝ) * S_tot -
          (pref r + (d : ℝ) * S_tot) = δ ⟨r, hr⟩
      have hPref_end : pref 0 + S_tot = pref r + δ ⟨r, hr⟩ := by
        have hs := hPrefSucc r hr
        rw [hrM, hPrefM, ← hPref0] at hs
        exact hs
      rw [htoNat, hdiv]
      push_cast
      linarith

  have hPrefModP : ∀ r : ℕ, r ≤ M →
      ∃ Q : ℤ, pref r = a_fn ⟨r % M, Nat.mod_lt _ hM_pos⟩ + P * (Q : ℝ) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨0, ?_⟩
      have h0 : (⟨0 % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = ⟨0, hM_pos⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hM_pos)
      rw [hPref0, h0]
      simp
    | succ r ih =>
      intro hr1
      have hr : r < M := Nat.lt_of_succ_le hr1
      obtain ⟨Q_r, hQr⟩ := ih (le_of_lt hr)
      have hr_fin : (⟨r % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = ⟨r, hr⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hr)
      rw [hr_fin] at hQr
      have hβ_eq : β (b_fn ⟨r, hr⟩) = β (a_fn ⟨(r + 1) % M, Nat.mod_lt _ hM_pos⟩) := by
        rw [hb_fn ⟨r, hr⟩, ha_fn ⟨(r + 1) % M, Nat.mod_lt _ hM_pos⟩]
      obtain ⟨q_r, hqr⟩ := (hModP _ _).mp hβ_eq
      refine ⟨Q_r + q_r, ?_⟩
      rw [hPrefSucc r hr, hQr]
      dsimp only [δ]
      push_cast
      linarith

  obtain ⟨Q_tot, hQtot⟩ := hPrefModP M le_rfl
  have hM_fin : (⟨M % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = ⟨0, hM_pos⟩ :=
    Fin.ext (Nat.mod_self M)
  rw [hM_fin, hPrefM] at hQtot
  have hTotModP : S_tot = P * (Q_tot : ℝ) := by linarith

  have hShiftIcc : ∀ (u v : ℝ) (N : ℤ),
      β '' Set.Icc (u + P * (N : ℝ)) (v + P * (N : ℝ)) = β '' Set.Icc u v := by
    intro u v N
    ext y
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
      refine ⟨z - P * (N : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
      exact (hModP _ _).mpr ⟨-N, by push_cast; ring⟩
    · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
      refine ⟨z + P * (N : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
      exact (hModP _ _).mpr ⟨N, by ring⟩

  have hShiftIoo : ∀ (u v : ℝ) (N : ℤ),
      β '' Set.Ioo (u + P * (N : ℝ)) (v + P * (N : ℝ)) = β '' Set.Ioo u v := by
    intro u v N
    ext y
    simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
      refine ⟨z - P * (N : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
      exact (hModP _ _).mpr ⟨-N, by push_cast; ring⟩
    · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
      refine ⟨z + P * (N : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
      exact (hModP _ _).mpr ⟨N, by ring⟩

  have hCalibBoth : ∀ (m : ℤ) (hr : (m % (M : ℤ)).toNat < M),
      β (s_seq m) = cycGet C hPos m ∧
      β '' Set.Ioo (min (s_seq m) (s_seq (m + 1))) (max (s_seq m) (s_seq (m + 1))) ⊆
        edgeOpen ⟨(m % (M : ℤ)).toNat, hr⟩ ∧
      β '' Set.Icc (min (s_seq m) (s_seq (m + 1))) (max (s_seq m) (s_seq (m + 1))) =
        segment ℝ (cycGet C hPos m) (cycGet C hPos (m + 1)) := by
    intro m hr
    set r : ℕ := (m % (M : ℤ)).toNat
    set d : ℤ := m / (M : ℤ)
    obtain ⟨Q_r, hQr⟩ := hPrefModP r (le_of_lt hr)
    have hr_fin : (⟨r % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = ⟨r, hr⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hr)
    rw [hr_fin] at hQr
    let N_m : ℤ := Q_r + d * Q_tot
    have hs_m : s_seq m = a_fn ⟨r, hr⟩ + P * (N_m : ℝ) := by
      change pref r + (d : ℝ) * S_tot = a_fn ⟨r, hr⟩ + P * (N_m : ℝ)
      rw [hQr, hTotModP]
      dsimp only [N_m]
      push_cast
      ring
    have hs_m1 : s_seq (m + 1) = b_fn ⟨r, hr⟩ + P * (N_m : ℝ) := by
      have hdiff := (hStep_s m hr).2
      change s_seq (m + 1) - s_seq m = b_fn ⟨r, hr⟩ - a_fn ⟨r, hr⟩ at hdiff
      linarith
    have hv_m : vPt ⟨r, hr⟩ = cycGet C hPos m := rfl
    have hv_m1 : vPt (nextIdx ⟨r, hr⟩) = cycGet C hPos (m + 1) := by
      have hfin : nextIdx ⟨r, hr⟩ = ⟨((m + 1) % (M : ℤ)).toNat, hModLt (m + 1)⟩ :=
        Fin.ext (hStep_s m hr).1.symm
      calc vPt (nextIdx ⟨r, hr⟩)
          = vPt ⟨((m + 1) % (M : ℤ)).toNat, hModLt (m + 1)⟩ := congrArg vPt hfin
        _ = cycGet C hPos (m + 1) := rfl
    refine ⟨?_, ?_, ?_⟩
    · calc β (s_seq m)
          = β (a_fn ⟨r, hr⟩) := (hModP _ _).mpr ⟨N_m, by rw [hs_m]; ring⟩
        _ = vPt ⟨r, hr⟩ := ha_fn ⟨r, hr⟩
        _ = cycGet C hPos m := hv_m
    · rw [hs_m, hs_m1, min_add_add_right, max_add_add_right, hShiftIoo]
      exact hOpen_fn ⟨r, hr⟩
    · rw [hs_m, hs_m1, min_add_add_right, max_add_add_right, hShiftIcc, hIcc_fn ⟨r, hr⟩]
      dsimp only [edgeSeg]
      rw [hv_m, hv_m1]

  have hCalib : ∀ m : ℤ,
      β (s_seq m) = cycGet C hPos m ∧
      β '' Set.Icc (min (s_seq m) (s_seq (m + 1))) (max (s_seq m) (s_seq (m + 1))) =
        segment ℝ (cycGet C hPos m) (cycGet C hPos (m + 1)) :=
    fun m => ⟨(hCalibBoth m (hModLt m)).1, (hCalibBoth m (hModLt m)).2.2⟩

  have hOpenCalib : ∀ (m : ℤ) (hr : (m % (M : ℤ)).toNat < M),
      β '' Set.Ioo (min (s_seq m) (s_seq (m + 1))) (max (s_seq m) (s_seq (m + 1))) ⊆
        edgeOpen ⟨(m % (M : ℤ)).toNat, hr⟩ :=
    fun m hr => (hCalibBoth m hr).2.1

  let Δ : ℤ → ℝ := fun m => s_seq (m + 1) - s_seq m
  have hΔ_eq : ∀ (m : ℤ) (hr : (m % (M : ℤ)).toNat < M),
      Δ m = δ ⟨(m % (M : ℤ)).toNat, hr⟩ :=
    fun m hr => (hStep_s m hr).2
  have hΔ_ne : ∀ m : ℤ, Δ m ≠ 0 := by
    intro m
    rw [hΔ_eq m (hModLt m)]
    exact hδ_ne _

  have hNoFold : ∀ m : ℤ,
      ¬ (0 < (s_seq m - s_seq (m + 1)) * (s_seq (m + 2) - s_seq (m + 1))) := by
    intro m hPosProd
    let x : ℝ := s_seq m
    let y : ℝ := s_seq (m + 1)
    let w : ℝ := s_seq (m + 2)
    have hxy_ne : x ≠ y := by
      intro hEq
      apply hΔ_ne m
      dsimp only [Δ, x, y] at hEq ⊢
      linarith
    have hExistsZ : ∃ z : ℝ,
        z ∈ Set.Ioo (min x y) (max x y) ∧ z ∈ Set.Ioo (min y w) (max y w) := by
      by_cases hyx : y < x
      · have hyw : y < w := by
          by_contra hnw
          have hnonpos : (x - y) * (w - y) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
          dsimp only [x, y, w] at hnonpos
          linarith
        let z : ℝ := (y + min x w) / 2
        have hy_min : y < min x w := lt_min hyx hyw
        have hmin_x : min x w ≤ x := min_le_left x w
        have hmin_w : min x w ≤ w := min_le_right x w
        refine ⟨z, ?_, ?_⟩
        · rw [min_eq_right (le_of_lt hyx), max_eq_left (le_of_lt hyx)]
          exact ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
        · rw [min_eq_left (le_of_lt hyw), max_eq_right (le_of_lt hyw)]
          exact ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
      · have hxy : x < y := lt_of_le_of_ne (not_lt.mp hyx) hxy_ne
        have hwy : w < y := by
          by_contra hnw
          have hnonpos : (x - y) * (w - y) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
          dsimp only [x, y, w] at hnonpos
          linarith
        let z : ℝ := (max x w + y) / 2
        have hmax_y : max x w < y := max_lt hxy hwy
        have hx_max : x ≤ max x w := le_max_left x w
        have hw_max : w ≤ max x w := le_max_right x w
        refine ⟨z, ?_, ?_⟩
        · rw [min_eq_left (le_of_lt hxy), max_eq_right (le_of_lt hxy)]
          exact ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
        · rw [min_eq_right (le_of_lt hwy), max_eq_left (le_of_lt hwy)]
          exact ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
    obtain ⟨z, hz1, hz2⟩ := hExistsZ
    let r₀ : Fin M := ⟨(m % (M : ℤ)).toNat, hModLt m⟩
    let r₁ : Fin M := ⟨((m + 1) % (M : ℤ)).toNat, hModLt (m + 1)⟩
    have hr₁_eq : r₁ = nextIdx r₀ := Fin.ext (hStep_s m (hModLt m)).1
    have hβz_open₀ : β z ∈ edgeOpen r₀ :=
      hOpenCalib m (hModLt m) ⟨z, hz1, rfl⟩
    have hm11 : m + 1 + 1 = m + 2 := by ring
    have hz2' : z ∈ Set.Ioo (min (s_seq (m + 1)) (s_seq (m + 1 + 1)))
        (max (s_seq (m + 1)) (s_seq (m + 1 + 1))) := by
      rw [hm11]
      exact hz2
    have hβz_open₁ : β z ∈ edgeOpen r₁ :=
      hOpenCalib (m + 1) (hModLt (m + 1)) ⟨z, hz2', rfl⟩
    have hβz_other₀ : β z ∈ otherSegs r₀ := by
      simp only [otherSegs, Set.mem_iUnion]
      refine ⟨r₁, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · rw [hr₁_eq]
        exact hNextNe r₀
      · exact openSegment_subset_segment ℝ _ _ hβz_open₁
    exact Set.disjoint_left.mp (hDisjOpenOther r₀) hβz_open₀ hβz_other₀

  let ε : ℝ := if 0 < Δ 0 then 1 else -1
  have hε_cases : ε = 1 ∨ ε = -1 := by
    dsimp only [ε]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hε_sq : ε * ε = 1 := by
    rcases hε_cases with h1 | h2
    · rw [h1]; norm_num
    · rw [h2]; norm_num
  have hε_ne : ε ≠ 0 := by
    rcases hε_cases with h1 | h2
    · rw [h1]; norm_num
    · rw [h2]; norm_num
  have hStepPos0 : 0 < ε * Δ 0 := by
    dsimp only [ε]
    split_ifs with hpos
    · linarith
    · have hlt : Δ 0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hΔ_ne 0)
      linarith
  have hStepPosNat : ∀ n : ℕ, 0 < ε * Δ (n : ℤ) := by
    intro n
    induction n with
    | zero => simpa using hStepPos0
    | succ n ih =>
      by_contra hle
      have hne_prod : ε * Δ (((n + 1 : ℕ) : ℤ)) ≠ 0 :=
        mul_ne_zero hε_ne (hΔ_ne _)
      have hneg : ε * Δ (((n + 1 : ℕ) : ℤ)) < 0 :=
        lt_of_le_of_ne (not_lt.mp hle) hne_prod
      have hmul_neg : (ε * Δ (n : ℤ)) * (ε * Δ (((n + 1 : ℕ) : ℤ))) < 0 :=
        mul_neg_of_pos_of_neg ih hneg
      have hprod_eq :
          (s_seq (n : ℤ) - s_seq ((n : ℤ) + 1)) *
            (s_seq ((n : ℤ) + 2) - s_seq ((n : ℤ) + 1)) =
          -((ε * Δ (n : ℤ)) * (ε * Δ (((n + 1 : ℕ) : ℤ)))) := by
        have hn1 : (((n + 1 : ℕ) : ℤ)) = (n : ℤ) + 1 := by push_cast; ring
        have hn2 : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by ring
        rw [hn1]
        dsimp only [Δ]
        rw [hn2]
        calc (s_seq (n : ℤ) - s_seq ((n : ℤ) + 1)) *
              (s_seq ((n : ℤ) + 2) - s_seq ((n : ℤ) + 1))
            = -(ε * ε) * ((s_seq ((n : ℤ) + 1) - s_seq (n : ℤ)) *
                (s_seq ((n : ℤ) + 2) - s_seq ((n : ℤ) + 1))) := by
                rw [hε_sq]; ring
          _ = -((ε * (s_seq ((n : ℤ) + 1) - s_seq (n : ℤ))) *
                (ε * (s_seq ((n : ℤ) + 2) - s_seq ((n : ℤ) + 1)))) := by ring
      apply hNoFold (n : ℤ)
      linarith

  have hStepPos : ∀ m : ℤ, 0 < ε * Δ m := by
    intro m
    let r : ℕ := (m % (M : ℤ)).toNat
    have hr : r < M := hModLt m
    have hr_mod : ((r : ℤ) % (M : ℤ)).toNat = r := by
      have hmod : (r : ℤ) % (M : ℤ) = (r : ℤ) :=
        Int.emod_eq_of_lt (Nat.cast_nonneg r) (Nat.cast_lt.mpr hr)
      rw [hmod]
      omega
    have hfin : (⟨(m % (M : ℤ)).toNat, hr⟩ : Fin M) = ⟨((r : ℤ) % (M : ℤ)).toNat, hModLt (r : ℤ)⟩ :=
      Fin.ext hr_mod.symm
    have hEqΔ : Δ m = Δ (r : ℤ) := by
      rw [hΔ_eq m hr, hΔ_eq (r : ℤ) (hModLt (r : ℤ))]
      exact congrArg δ hfin
    rw [hEqΔ]
    exact hStepPosNat r

  let g : ℤ → ℝ := fun m => ε * s_seq m
  have hg_mono : StrictMono g := by
    refine strictMono_int_of_lt_succ (fun m => ?_)
    have hpos := hStepPos m
    dsimp only [g, Δ] at hpos ⊢
    linarith

  have hMono_ε : ∀ m₁ m₂ : ℤ, m₁ < m₂ → 0 < ε * (s_seq m₂ - s_seq m₁) := by
    intro m₁ m₂ hm
    have hlt : g m₁ < g m₂ := hg_mono hm
    dsimp only [g] at hlt
    linarith

  let q_ε : ℤ := if ε = 1 then Q_tot else -Q_tot
  have hStot_qε : S_tot = P * ε * (q_ε : ℝ) ∧ ε * S_tot = P * (q_ε : ℝ) := by
    rw [hTotModP]
    rcases hε_cases with h1 | h2
    · dsimp only [q_ε]
      rw [if_pos h1, h1]
      exact ⟨by ring, by ring⟩
    · have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
      dsimp only [q_ε]
      rw [h2, if_neg hne1]
      push_cast
      exact ⟨by ring, by ring⟩

  have hqε_ge1 : 1 ≤ q_ε := by
    have hposM : 0 < ε * (s_seq (M : ℤ) - s_seq 0) := hMono_ε 0 (M : ℤ) hM_zpos
    have hdiffM : s_seq (M : ℤ) - s_seq 0 = S_tot := by
      have hp := hPer_raw 0
      rw [zero_add] at hp
      linarith
    rw [hdiffM, hStot_qε.2] at hposM
    have hq_real : (0 : ℝ) < (q_ε : ℝ) := (mul_pos_iff_of_pos_left hP).mp hposM
    have hq_int : (0 : ℤ) < q_ε := by exact_mod_cast hq_real
    omega

  have hDiscreteIVT : ∀ (w : ℝ) (n : ℕ), 1 ≤ n → g 0 < w → w < g (n : ℤ) →
      ∃ r : ℕ, r < n ∧ g (r : ℤ) ≤ w ∧ w < g ((r : ℤ) + 1) := by
    intro w n
    induction n with
    | zero =>
      intro h1; omega
    | succ n ih =>
      intro _ hg0 hgn1
      have hn1_eq : (((n + 1 : ℕ) : ℤ)) = (n : ℤ) + 1 := by push_cast; ring
      rw [hn1_eq] at hgn1
      by_cases hn0 : n = 0
      · subst hn0
        exact ⟨0, Nat.zero_lt_one, le_of_lt hg0, hgn1⟩
      · have hn1_le : 1 ≤ n := by omega
        rcases lt_or_ge w (g (n : ℤ)) with hlt | hge
        · obtain ⟨r, hr, hlo, hhi⟩ := ih hn1_le hg0 hlt
          exact ⟨r, Nat.lt_succ_of_lt hr, hlo, hhi⟩
        · exact ⟨n, Nat.lt_succ_self n, hge, hgn1⟩

  have hqε_le1 : q_ε ≤ 1 := by
    by_contra hgt1
    have hq2 : 2 ≤ q_ε := by omega
    let z_star : ℝ := s_seq 0 + P * ε
    let w_star : ℝ := g 0 + P
    have hε_zstar : ε * z_star = w_star := by
      dsimp only [z_star, w_star, g]
      calc ε * (s_seq 0 + P * ε)
          = ε * s_seq 0 + P * (ε * ε) := by ring
        _ = ε * s_seq 0 + P := by rw [hε_sq]; ring
    have hε_wstar : ε * w_star = z_star := by
      rw [← hε_zstar]
      calc ε * (ε * z_star) = (ε * ε) * z_star := by ring
        _ = z_star := by rw [hε_sq, one_mul]
    have hg0_lt : g 0 < w_star := by dsimp [w_star]; linarith
    have hgM_eq : g (M : ℤ) = g 0 + P * (q_ε : ℝ) := by
      have hp := hPer_raw 0
      rw [zero_add] at hp
      dsimp only [g]
      rw [hp, mul_add, hStot_qε.2]
    have hw_lt_gM : w_star < g (M : ℤ) := by
      have hq2_real : (2 : ℝ) ≤ (q_ε : ℝ) := by exact_mod_cast hq2
      have h2P : 2 * P ≤ P * (q_ε : ℝ) := by nlinarith
      rw [hgM_eq]
      dsimp only [w_star]
      linarith
    obtain ⟨r, hr, hgr_lo, hgr_hi⟩ :=
      hDiscreteIVT w_star M (by omega) hg0_lt hw_lt_gM
    have hr_mod : ((r : ℤ) % (M : ℤ)).toNat = r := by
      have hmod : (r : ℤ) % (M : ℤ) = (r : ℤ) :=
        Int.emod_eq_of_lt (Nat.cast_nonneg r) (Nat.cast_lt.mpr hr)
      rw [hmod]
      omega
    have hβ_zstar : β z_star = vPt ⟨0, hM_pos⟩ := by
      have h1 : β z_star = β (s_seq 0) := by
        rcases hε_cases with hε1 | hεn1
        · exact (hModP z_star (s_seq 0)).mpr ⟨1, by dsimp [z_star]; rw [hε1]; push_cast; ring⟩
        · exact (hModP z_star (s_seq 0)).mpr ⟨-1, by dsimp [z_star]; rw [hεn1]; push_cast; ring⟩
      have h0_mod : ((0 : ℤ) % (M : ℤ)).toNat = 0 := by
        rw [Int.emod_eq_of_lt le_rfl hM_zpos]
        rfl
      have hcyc0 : cycGet C hPos 0 = vPt ⟨0, hM_pos⟩ := by
        have hfin : (⟨((0 : ℤ) % (M : ℤ)).toNat, hModLt 0⟩ : Fin M) = ⟨0, hM_pos⟩ :=
          Fin.ext h0_mod
        calc cycGet C hPos 0
            = vPt ⟨((0 : ℤ) % (M : ℤ)).toNat, hModLt 0⟩ := rfl
          _ = vPt ⟨0, hM_pos⟩ := congrArg vPt hfin
      rw [h1, (hCalib 0).1, hcyc0]
    rcases lt_or_eq_of_le hgr_lo with hlt | heq
    · have hz_Ioo : z_star ∈ Set.Ioo
          (min (s_seq (r : ℤ)) (s_seq ((r : ℤ) + 1)))
          (max (s_seq (r : ℤ)) (s_seq ((r : ℤ) + 1))) := by
        rw [← hε_zstar] at hlt hgr_hi
        dsimp only [g] at hlt hgr_hi
        rcases hε_cases with hε1 | hεn1
        · rw [hε1] at hlt hgr_hi
          have h1 : s_seq (r : ℤ) < z_star := by linarith
          have h2 : z_star < s_seq ((r : ℤ) + 1) := by linarith
          have hle : s_seq (r : ℤ) ≤ s_seq ((r : ℤ) + 1) := by linarith
          rw [min_eq_left hle, max_eq_right hle]
          exact ⟨h1, h2⟩
        · rw [hεn1] at hlt hgr_hi
          have h1 : s_seq ((r : ℤ) + 1) < z_star := by linarith
          have h2 : z_star < s_seq (r : ℤ) := by linarith
          have hle : s_seq ((r : ℤ) + 1) ≤ s_seq (r : ℤ) := by linarith
          rw [min_eq_right hle, max_eq_left hle]
          exact ⟨h1, h2⟩
      have hv0_open : vPt ⟨0, hM_pos⟩ ∈ edgeOpen ⟨r, hr⟩ := by
        have hmem := hOpenCalib (r : ℤ) (hModLt (r : ℤ)) ⟨z_star, hz_Ioo, hβ_zstar⟩
        have hfin : (⟨((r : ℤ) % (M : ℤ)).toNat, hModLt (r : ℤ)⟩ : Fin M) = ⟨r, hr⟩ :=
          Fin.ext hr_mod
        rwa [congrArg edgeOpen hfin] at hmem
      by_cases hr0 : r = 0
      · have hfin0 : (⟨r, hr⟩ : Fin M) = ⟨0, hM_pos⟩ := Fin.ext hr0
        rw [hfin0] at hv0_open
        exact hLeftNotOpen ⟨0, hM_pos⟩ hv0_open
      · have hne0 : (⟨0, hM_pos⟩ : Fin M) ≠ ⟨r, hr⟩ :=
          fun h => hr0 (congrArg Fin.val h).symm
        have hv0_other : vPt ⟨0, hM_pos⟩ ∈ otherSegs ⟨r, hr⟩ := by
          simp only [otherSegs, Set.mem_iUnion]
          exact ⟨⟨0, hM_pos⟩, Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ _⟩,
            left_mem_segment ℝ _ _⟩
        exact Set.disjoint_left.mp (hDisjOpenOther ⟨r, hr⟩) hv0_open hv0_other
    · have hr_ne0 : r ≠ 0 := by
        intro hr0
        subst hr0
        push_cast at heq
        linarith
      have hsr_eq : s_seq (r : ℤ) = z_star := by
        calc s_seq (r : ℤ) = (ε * ε) * s_seq (r : ℤ) := by rw [hε_sq, one_mul]
          _ = ε * g (r : ℤ) := by dsimp [g]; ring
          _ = ε * w_star := by rw [heq]
          _ = z_star := hε_wstar
      have hcycr : cycGet C hPos (r : ℤ) = vPt ⟨r, hr⟩ := by
        have hfin : (⟨((r : ℤ) % (M : ℤ)).toNat, hModLt (r : ℤ)⟩ : Fin M) = ⟨r, hr⟩ :=
          Fin.ext hr_mod
        calc cycGet C hPos (r : ℤ)
            = vPt ⟨((r : ℤ) % (M : ℤ)).toNat, hModLt (r : ℤ)⟩ := rfl
          _ = vPt ⟨r, hr⟩ := congrArg vPt hfin
      have hv_eq : vPt ⟨r, hr⟩ = vPt ⟨0, hM_pos⟩ := by
        rw [← hcycr, ← (hCalib (r : ℤ)).1, hsr_eq, hβ_zstar]
      exact hr_ne0 (congrArg Fin.val (hVInj hv_eq))

  have hqε_eq1 : q_ε = 1 := le_antisymm hqε_le1 hqε_ge1
  have hStot_eq : S_tot = P * ε := by
    rw [hStot_qε.1, hqε_eq1]
    simp

  have hPer_ε : ∀ m : ℤ, s_seq (m + (C.length : ℤ)) = s_seq m + P * ε := by
    intro m
    change s_seq (m + (M : ℤ)) = s_seq m + P * ε
    rw [hPer_raw m, hStot_eq]

  exact ⟨s_seq, ε, hε_cases, hMono_ε, hPer_ε, hCalib⟩


theorem square_collar_angle_oscillation_and_drift : ∀ (c_cut c₁ : ℝ) (p : ℝ × ℝ) (r₀ : ℝ) (h_tilde h_tilde_inv g_col : R3 → R3) (X : Set R3),
      0 < c_cut →
      c_cut < c₁ →
      0 < r₀ →
      ContinuousOn h_tilde_inv (h_tilde '' Set.univ) →
      (∀ x : R3, h_tilde_inv (h_tilde x) = x) →
      IsCompact X →
      X ⊆ h_tilde '' {u : R3 | |u 0| ≤ c_cut ∧ r₀ / 2 < max (|u 1 - p.1|) (|u 2 - p.2|)} →
      (∀ x ∈ sqTubeDom c₁ p r₀, c_cut ≤ |x 0| →
        g_col x ∈ h_tilde '' {u : R3 | u 0 = x 0 ∧
          |u 1 - x 1| < r₀ / 2 ∧ |u 2 - x 2| < r₀ / 2}) →
      ∃ θ : R3 → ℝ,
        (∃ δ > 0, ∀ y₁ ∈ X, ∀ y₂ ∈ X, ‖y₂ - y₁‖ < δ →
          |θ y₂ - θ y₁ - (Int.floor (θ y₂ - θ y₁ + 1 / 2) : ℝ)| < 1 / 8) ∧
        (∀ x₀ : ℝ, |x₀| = c_cut → ∀ t : ℝ,
          let y := g_col (sqTubePerimPt x₀ p r₀ (8 * r₀ * t))
          |θ y - t - (Int.floor (θ y - t + 1 / 2) : ℝ)| < 1 / 4) :=
by
  classical
  intro c_cut c₁ p r₀ h_tilde h_tilde_inv g_col X
    _hc_pos hc_lt hr₀ hCont_inv hLeft hX_comp hX_sub hCol

  let cmod₁ : ℝ → ℝ := fun z => z - (Int.floor (z + 1 / 2) : ℝ)
  have hCmod_eq : ∀ {z η : ℝ} {k : ℤ},
      z - η = (k : ℝ) → |η| < 1 / 2 → cmod₁ z = η := by
    intro z η k hzk hη
    rcases abs_lt.mp hη with ⟨hη_lo, hη_hi⟩
    have hfl : Int.floor (z + 1 / 2) = k := by
      rw [Int.floor_eq_iff]
      exact ⟨by linarith, by linarith⟩
    dsimp only [cmod₁]
    rw [hfl]
    linarith

  let sqAng : ℝ × ℝ → ℝ := fun w =>
    if w.1 = 1 then (1 + w.2) / 8
    else if w.2 = 1 then (3 - w.1) / 8
    else if w.1 = -1 then (5 - w.2) / 8
    else (7 + w.1) / 8

  have hAng_E : ∀ w : ℝ × ℝ, w.1 = 1 → sqAng w = (1 + w.2) / 8 := by
    intro w hw1
    dsimp only [sqAng]
    rw [if_pos hw1]

  have hAng_E_mod : ∀ w : ℝ × ℝ, w.1 = 1 → sqAng w - (9 + w.2) / 8 = -1 := by
    intro w hw1
    rw [hAng_E w hw1]
    ring

  have hAng_N : ∀ w : ℝ × ℝ, w.2 = 1 → sqAng w = (3 - w.1) / 8 := by
    intro w hw2
    dsimp only [sqAng]
    by_cases h1 : w.1 = 1
    · rw [if_pos h1, h1, hw2]; ring
    · rw [if_neg h1, if_pos hw2]

  have hAng_W : ∀ w : ℝ × ℝ, w.1 = -1 → sqAng w = (5 - w.2) / 8 := by
    intro w hw1
    dsimp only [sqAng]
    have h1 : w.1 ≠ 1 := by linarith
    rw [if_neg h1]
    by_cases h2 : w.2 = 1
    · rw [if_pos h2, hw1, h2]; ring
    · rw [if_neg h2, if_pos hw1]

  have hAng_S_lt : ∀ w : ℝ × ℝ, w.2 = -1 → w.1 < 1 → sqAng w = (7 + w.1) / 8 := by
    intro w hw2 hw1_lt
    dsimp only [sqAng]
    have h1 : w.1 ≠ 1 := ne_of_lt hw1_lt
    have h2 : w.2 ≠ 1 := by linarith
    rw [if_neg h1, if_neg h2]
    by_cases h1m : w.1 = -1
    · rw [if_pos h1m, h1m, hw2]; ring
    · rw [if_neg h1m]

  have hAng_S_mod : ∀ w : ℝ × ℝ, w.2 = -1 → w.1 ≤ 1 →
      ∃ k : ℤ, sqAng w - (7 + w.1) / 8 = (k : ℝ) := by
    intro w hw2 hw1_le
    rcases lt_or_eq_of_le hw1_le with hlt | heq
    · refine ⟨0, ?_⟩
      rw [hAng_S_lt w hw2 hlt]; push_cast; ring
    · refine ⟨-1, ?_⟩
      rw [hAng_E w heq, heq, hw2]; push_cast; ring

  have hWall : ∀ w : ℝ × ℝ, max (|w.1|) (|w.2|) = 1 →
      (-1 ≤ w.1 ∧ w.1 ≤ 1) ∧ (-1 ≤ w.2 ∧ w.2 ≤ 1) ∧
      (w.1 = 1 ∨ w.2 = 1 ∨ w.1 = -1 ∨ w.2 = -1) := by
    intro w hmax
    rcases max_le_iff.mp (le_of_eq hmax) with ⟨h1_le, h2_le⟩
    refine ⟨abs_le.mp h1_le, abs_le.mp h2_le, ?_⟩
    rcases max_choice (|w.1|) (|w.2|) with hm1 | hm2
    · rw [hm1] at hmax
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hmax with hp | hn
      · exact Or.inl hp
      · exact Or.inr (Or.inr (Or.inl hn))
    · rw [hm2] at hmax
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hmax with hp | hn
      · exact Or.inr (Or.inl hp)
      · exact Or.inr (Or.inr (Or.inr hn))

  let d_inf : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun w w' =>
    max (|w'.1 - w.1|) (|w'.2 - w.2|)

  have hd_comm : ∀ w w' : ℝ × ℝ, d_inf w w' = d_inf w' w := by
    intro w w'
    dsimp only [d_inf]
    rw [abs_sub_comm w'.1 w.1, abs_sub_comm w'.2 w.2]

  have hd_nonneg : ∀ w w' : ℝ × ℝ, 0 ≤ d_inf w w' :=
    fun w w' => le_trans (abs_nonneg _) (le_max_left _ _)

  have hSymmLift : ∀ {w w' : ℝ × ℝ},
      (∃ (k : ℤ) (η : ℝ), (sqAng w - sqAng w') - η = (k : ℝ) ∧ |η| ≤ d_inf w' w / 4) →
      ∃ (k : ℤ) (η : ℝ), (sqAng w' - sqAng w) - η = (k : ℝ) ∧ |η| ≤ d_inf w w' / 4 := by
    rintro w w' ⟨k, η, hk, hη⟩
    refine ⟨-k, -η, ?_, ?_⟩
    · push_cast; linarith
    · rw [abs_neg, hd_comm w w']; exact hη

  have hLift_EN : ∀ {w w' : ℝ × ℝ},
      w.1 = 1 → w.2 ≤ 1 → w'.1 ≤ 1 → w'.2 = 1 →
      ∃ (k : ℤ) (η : ℝ), (sqAng w' - sqAng w) - η = (k : ℝ) ∧ |η| ≤ d_inf w w' / 4 := by
    intro w w' hw1 hw2_hi hw'1_hi hw'2
    have hd1 : |w'.1 - w.1| ≤ d_inf w w' := le_max_left _ _
    have hd2 : |w'.2 - w.2| ≤ d_inf w w' := le_max_right _ _
    have h1_sub : 1 - w'.1 ≤ d_inf w w' := by
      have := (abs_le.mp hd1).1; linarith
    have h2_sub : 1 - w.2 ≤ d_inf w w' := by
      have := (abs_le.mp hd2).2; linarith
    refine ⟨0, ((1 - w'.1) + (1 - w.2)) / 8, ?_, ?_⟩
    · rw [hAng_E w hw1, hAng_N w' hw'2]; push_cast; ring
    · exact abs_le.mpr ⟨by linarith [hd_nonneg w w'], by linarith⟩

  have hLift_NW : ∀ {w w' : ℝ × ℝ},
      -1 ≤ w.1 → w.2 = 1 → w'.1 = -1 → w'.2 ≤ 1 →
      ∃ (k : ℤ) (η : ℝ), (sqAng w' - sqAng w) - η = (k : ℝ) ∧ |η| ≤ d_inf w w' / 4 := by
    intro w w' hw1_lo hw2 hw'1 hw'2_hi
    have hd1 : |w'.1 - w.1| ≤ d_inf w w' := le_max_left _ _
    have hd2 : |w'.2 - w.2| ≤ d_inf w w' := le_max_right _ _
    have h1_sub : 1 + w.1 ≤ d_inf w w' := by
      have := (abs_le.mp hd1).1; linarith
    have h2_sub : 1 - w'.2 ≤ d_inf w w' := by
      have := (abs_le.mp hd2).1; linarith
    refine ⟨0, ((1 + w.1) + (1 - w'.2)) / 8, ?_, ?_⟩
    · rw [hAng_N w hw2, hAng_W w' hw'1]; push_cast; ring
    · exact abs_le.mpr ⟨by linarith [hd_nonneg w w'], by linarith⟩

  have hLift_WS : ∀ {w w' : ℝ × ℝ},
      w.1 = -1 → -1 ≤ w.2 → -1 ≤ w'.1 → w'.1 ≤ 1 → w'.2 = -1 →
      ∃ (k : ℤ) (η : ℝ), (sqAng w' - sqAng w) - η = (k : ℝ) ∧ |η| ≤ d_inf w w' / 4 := by
    intro w w' hw1 hw2_lo hw'1_lo hw'1_hi hw'2
    obtain ⟨k', hk'⟩ := hAng_S_mod w' hw'2 hw'1_hi
    have hd1 : |w'.1 - w.1| ≤ d_inf w w' := le_max_left _ _
    have hd2 : |w'.2 - w.2| ≤ d_inf w w' := le_max_right _ _
    have h1_sub : 1 + w'.1 ≤ d_inf w w' := by
      have := (abs_le.mp hd1).2; linarith
    have h2_sub : 1 + w.2 ≤ d_inf w w' := by
      have := (abs_le.mp hd2).1; linarith
    refine ⟨k', ((1 + w'.1) + (1 + w.2)) / 8, ?_, ?_⟩
    · rw [hAng_W w hw1]; linarith
    · exact abs_le.mpr ⟨by linarith [hd_nonneg w w'], by linarith⟩

  have hLift_SE : ∀ {w w' : ℝ × ℝ},
      w.1 ≤ 1 → w.2 = -1 → w'.1 = 1 → -1 ≤ w'.2 →
      ∃ (k : ℤ) (η : ℝ), (sqAng w' - sqAng w) - η = (k : ℝ) ∧ |η| ≤ d_inf w w' / 4 := by
    intro w w' hw1_hi hw2 hw'1 hw'2_lo
    obtain ⟨k_S, hk_S⟩ := hAng_S_mod w hw2 hw1_hi
    have hk_E := hAng_E_mod w' hw'1
    have hd1 : |w'.1 - w.1| ≤ d_inf w w' := le_max_left _ _
    have hd2 : |w'.2 - w.2| ≤ d_inf w w' := le_max_right _ _
    have h1_sub : 1 - w.1 ≤ d_inf w w' := by
      have := (abs_le.mp hd1).2; linarith
    have h2_sub : 1 + w'.2 ≤ d_inf w w' := by
      have := (abs_le.mp hd2).2; linarith
    refine ⟨-1 - k_S, ((1 - w.1) + (1 + w'.2)) / 8, ?_, ?_⟩
    · push_cast; linarith
    · exact abs_le.mpr ⟨by linarith [hd_nonneg w w'], by linarith⟩

  have hPairLift : ∀ {w w' : ℝ × ℝ},
      max (|w.1|) (|w.2|) = 1 →
      max (|w'.1|) (|w'.2|) = 1 →
      d_inf w w' < 1 →
      ∃ (k : ℤ) (η : ℝ), (sqAng w' - sqAng w) - η = (k : ℝ) ∧ |η| ≤ d_inf w w' / 4 := by
    intro w w' hw hw' hd_lt
    obtain ⟨⟨hw1_lo, hw1_hi⟩, ⟨hw2_lo, hw2_hi⟩, hw_wall⟩ := hWall w hw
    obtain ⟨⟨hw'1_lo, hw'1_hi⟩, ⟨hw'2_lo, hw'2_hi⟩, hw'_wall⟩ := hWall w' hw'
    have hd1 : |w'.1 - w.1| ≤ d_inf w w' := le_max_left _ _
    have hd2 : |w'.2 - w.2| ≤ d_inf w w' := le_max_right _ _
    rcases abs_le.mp hd1 with ⟨hd1_lo, hd1_hi⟩
    rcases abs_le.mp hd2 with ⟨hd2_lo, hd2_hi⟩
    rcases hw_wall with hw1_pos | hw2_pos | hw1_neg | hw2_neg
    · rcases hw'_wall with hw'1_pos | hw'2_pos | hw'1_neg | hw'2_neg
      · refine ⟨0, (w'.2 - w.2) / 8, ?_, ?_⟩
        · rw [hAng_E w hw1_pos, hAng_E w' hw'1_pos]; push_cast; ring
        · exact abs_le.mpr ⟨by linarith, by linarith⟩
      · exact hLift_EN hw1_pos hw2_hi hw'1_hi hw'2_pos
      · exfalso; linarith
      · exact hSymmLift (hLift_SE hw'1_hi hw'2_neg hw1_pos hw2_lo)
    · rcases hw'_wall with hw'1_pos | hw'2_pos | hw'1_neg | hw'2_neg
      · exact hSymmLift (hLift_EN hw'1_pos hw'2_hi hw1_hi hw2_pos)
      · refine ⟨0, (w.1 - w'.1) / 8, ?_, ?_⟩
        · rw [hAng_N w hw2_pos, hAng_N w' hw'2_pos]; push_cast; ring
        · exact abs_le.mpr ⟨by linarith, by linarith⟩
      · exact hLift_NW hw1_lo hw2_pos hw'1_neg hw'2_hi
      · exfalso; linarith
    · rcases hw'_wall with hw'1_pos | hw'2_pos | hw'1_neg | hw'2_neg
      · exfalso; linarith
      · exact hSymmLift (hLift_NW hw'1_lo hw'2_pos hw1_neg hw2_hi)
      · refine ⟨0, (w.2 - w'.2) / 8, ?_, ?_⟩
        · rw [hAng_W w hw1_neg, hAng_W w' hw'1_neg]; push_cast; ring
        · exact abs_le.mpr ⟨by linarith, by linarith⟩
      · exact hLift_WS hw1_neg hw2_lo hw'1_lo hw'1_hi hw'2_neg
    · rcases hw'_wall with hw'1_pos | hw'2_pos | hw'1_neg | hw'2_neg
      · exact hLift_SE hw1_hi hw2_neg hw'1_pos hw'2_lo
      · exfalso; linarith
      · exact hSymmLift (hLift_WS hw'1_neg hw'2_lo hw1_lo hw1_hi hw2_neg)
      · obtain ⟨k₁, hk₁⟩ := hAng_S_mod w hw2_neg hw1_hi
        obtain ⟨k₂, hk₂⟩ := hAng_S_mod w' hw'2_neg hw'1_hi
        refine ⟨k₂ - k₁, (w'.1 - w.1) / 8, ?_, ?_⟩
        · push_cast; linarith
        · exact abs_le.mpr ⟨by linarith, by linarith⟩

  have hSqLip : ∀ {w w' : ℝ × ℝ},
      max (|w.1|) (|w.2|) = 1 →
      max (|w'.1|) (|w'.2|) = 1 →
      d_inf w w' < 1 →
      |cmod₁ (sqAng w' - sqAng w)| ≤ d_inf w w' / 4 := by
    intro w w' hw hw' hd_lt
    obtain ⟨k, η, hk, hη⟩ := hPairLift hw hw' hd_lt
    have hη_half : |η| < 1 / 2 := by linarith
    rw [hCmod_eq hk hη_half]
    exact hη

  have hMaxMul : ∀ {c a b : ℝ}, 0 ≤ c → max (c * a) (c * b) = c * max a b := by
    intro c a b hc
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab, max_eq_right (mul_le_mul_of_nonneg_left hab hc)]
    · rw [max_eq_left hba, max_eq_left (mul_le_mul_of_nonneg_left hba hc)]

  have hUnitNorm : ∀ {a b : ℝ}, 0 < max (|a|) (|b|) →
      max (|a / max (|a|) (|b|)|) (|b / max (|a|) (|b|)|) = 1 := by
    intro a b hR
    rcases le_total (|a|) (|b|) with hab | hba
    · have hmax : max (|a|) (|b|) = |b| := max_eq_right hab
      rw [hmax] at hR ⊢
      rw [abs_div, abs_div, abs_abs, div_self (ne_of_gt hR)]
      exact max_eq_right ((div_le_one hR).mpr hab)
    · have hmax : max (|a|) (|b|) = |a| := max_eq_left hba
      rw [hmax] at hR ⊢
      rw [abs_div, abs_div, abs_abs, div_self (ne_of_gt hR)]
      exact max_eq_left ((div_le_one hR).mpr hba)

  let u_fn : R3 → R3 := fun y => h_tilde_inv y
  let R_fn : R3 → ℝ := fun y => max (|u_fn y 1 - p.1|) (|u_fn y 2 - p.2|)
  let projSq : R3 → ℝ × ℝ := fun y => ((u_fn y 1 - p.1) / R_fn y, (u_fn y 2 - p.2) / R_fn y)
  let θ : R3 → ℝ := fun y => sqAng (projSq y)

  refine ⟨θ, ?_, ?_⟩
  · have hOnX : ∀ y ∈ X,
        y ∈ h_tilde '' Set.univ ∧ 0 < R_fn y ∧ max (|(projSq y).1|) (|(projSq y).2|) = 1 := by
      intro y hy
      rcases hX_sub hy with ⟨u, ⟨_, hu_R⟩, rfl⟩
      have hu_eq : u_fn (h_tilde u) = u := hLeft u
      have hR_pos : 0 < R_fn (h_tilde u) := by
        dsimp only [R_fn]; rw [hu_eq]; linarith
      refine ⟨⟨u, Set.mem_univ u, rfl⟩, hR_pos, ?_⟩
      exact hUnitNorm hR_pos
    have hCont_u : ContinuousOn u_fn X :=
      hCont_inv.mono (fun y hy => (hOnX y hy).1)
    have hCont_coord : ∀ j : Fin 3, Continuous (fun z : R3 => z j) :=
      fun j => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j
    have hCont_c1 : ContinuousOn (fun y : R3 => u_fn y 1 - p.1) X :=
      ((hCont_coord 1).comp_continuousOn hCont_u).sub continuousOn_const
    have hCont_c2 : ContinuousOn (fun y : R3 => u_fn y 2 - p.2) X :=
      ((hCont_coord 2).comp_continuousOn hCont_u).sub continuousOn_const
    have hCont_R : ContinuousOn R_fn X :=
      hCont_c1.abs.sup hCont_c2.abs
    have hR_ne : ∀ y ∈ X, R_fn y ≠ 0 :=
      fun y hy => ne_of_gt (hOnX y hy).2.1
    have hCont_proj : ContinuousOn projSq X :=
      (hCont_c1.div hCont_R hR_ne).prodMk (hCont_c2.div hCont_R hR_ne)
    obtain ⟨δ, hδ_pos, hUC⟩ :=
      Metric.uniformContinuousOn_iff.mp
        (hX_comp.uniformContinuousOn_of_continuous hCont_proj) (1 / 2) (by norm_num)
    refine ⟨δ, hδ_pos, ?_⟩
    intro y₁ hy₁ y₂ hy₂ hnorm
    have hdist_y : dist y₁ y₂ < δ := by
      rw [dist_comm, dist_eq_norm]
      exact hnorm
    have hdist_proj : dist (projSq y₁) (projSq y₂) < 1 / 2 := hUC y₁ hy₁ y₂ hy₂ hdist_y
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq,
      abs_sub_comm (projSq y₁).1 (projSq y₂).1, abs_sub_comm (projSq y₁).2 (projSq y₂).2] at hdist_proj
    have hd_half : d_inf (projSq y₁) (projSq y₂) < 1 / 2 := hdist_proj
    have hLip := hSqLip (hOnX y₁ hy₁).2.2 (hOnX y₂ hy₂).2.2 (by linarith)
    change |cmod₁ (θ y₂ - θ y₁)| < 1 / 8
    linarith
  · intro x₀ hx₀ t
    dsimp only
    let x : R3 := sqTubePerimPt x₀ p r₀ (8 * r₀ * t)
    let y : R3 := g_col x
    let u_t : ℝ := t - (Int.floor t : ℝ)
    let w_x : ℝ × ℝ := ((x 1 - p.1) / r₀, (x 2 - p.2) / r₀)
    have hr₀_ne : r₀ ≠ 0 := ne_of_gt hr₀
    have h8r₀_ne : (8 * r₀ : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have hut_lo : 0 ≤ u_t := by
      dsimp only [u_t]; linarith [Int.floor_le t]
    have hut_hi : u_t < 1 := by
      dsimp only [u_t]; linarith [Int.lt_floor_add_one t]
    have hx0_eq : x 0 = x₀ := rfl
    have hx1_sub : x 1 - p.1 = (sqPerimParam r₀ (8 * r₀ * t)).1 := by
      change (p.1 + (sqPerimParam r₀ (8 * r₀ * t)).1) - p.1 = _
      ring
    have hx2_sub : x 2 - p.2 = (sqPerimParam r₀ (8 * r₀ * t)).2 := by
      change (p.2 + (sqPerimParam r₀ (8 * r₀ * t)).2) - p.2 = _
      ring
    have hParam_eq : sqPerimParam r₀ (8 * r₀ * t) =
        if 8 * r₀ * u_t < 2 * r₀ then (r₀, -r₀ + 8 * r₀ * u_t)
        else if 8 * r₀ * u_t < 4 * r₀ then (3 * r₀ - 8 * r₀ * u_t, r₀)
        else if 8 * r₀ * u_t < 6 * r₀ then (-r₀, 5 * r₀ - 8 * r₀ * u_t)
        else (-7 * r₀ + 8 * r₀ * u_t, -r₀) := by
      have hr_not_le : ¬ r₀ ≤ 0 := not_le.mpr hr₀
      have hdiv : (8 * r₀ * t) / (8 * r₀) = t := mul_div_cancel_left₀ t h8r₀_ne
      have hsub : 8 * r₀ * t - 8 * r₀ * (Int.floor t : ℝ) = 8 * r₀ * u_t := by
        dsimp only [u_t]; ring
      unfold sqPerimParam
      rw [if_neg hr_not_le]
      dsimp only
      rw [hdiv, hsub]
    have hw_x_cal : max (|w_x.1|) (|w_x.2|) = 1 ∧ sqAng w_x = u_t := by
      have hw_x_eq : w_x =
          ((sqPerimParam r₀ (8 * r₀ * t)).1 / r₀, (sqPerimParam r₀ (8 * r₀ * t)).2 / r₀) := by
        dsimp only [w_x]; rw [hx1_sub, hx2_sub]
      rw [hw_x_eq, hParam_eq]
      split_ifs with h2 h4 h6
      · have hut_14 : u_t < 1 / 4 := by nlinarith
        have hpair : ((r₀, -r₀ + 8 * r₀ * u_t).1 / r₀, (r₀, -r₀ + 8 * r₀ * u_t).2 / r₀) =
            (1, -1 + 8 * u_t) := by
          ext <;> dsimp only <;> field_simp [hr₀_ne]
        rw [hpair]
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [abs_one]
          exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
        · rw [hAng_E (1, -1 + 8 * u_t) rfl]; dsimp only; ring
      · have hut_ge14 : 1 / 4 ≤ u_t := by nlinarith
        have hut_12 : u_t < 1 / 2 := by nlinarith
        have hpair : ((3 * r₀ - 8 * r₀ * u_t, r₀).1 / r₀, (3 * r₀ - 8 * r₀ * u_t, r₀).2 / r₀) =
            (3 - 8 * u_t, 1) := by
          ext <;> dsimp only <;> field_simp [hr₀_ne]
        rw [hpair]
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [abs_one]
          exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
        · rw [hAng_N (3 - 8 * u_t, 1) rfl]; dsimp only; ring
      · have hut_ge12 : 1 / 2 ≤ u_t := by nlinarith
        have hut_34 : u_t < 3 / 4 := by nlinarith
        have hpair : ((-r₀, 5 * r₀ - 8 * r₀ * u_t).1 / r₀, (-r₀, 5 * r₀ - 8 * r₀ * u_t).2 / r₀) =
            (-1, 5 - 8 * u_t) := by
          ext <;> dsimp only <;> field_simp [hr₀_ne]
        rw [hpair]
        refine ⟨?_, ?_⟩
        · dsimp only
          have habs1 : |(-1 : ℝ)| = 1 := by norm_num
          rw [habs1]
          exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
        · rw [hAng_W (-1, 5 - 8 * u_t) rfl]; dsimp only; ring
      · have hut_ge34 : 3 / 4 ≤ u_t := by nlinarith
        have hpair : ((-7 * r₀ + 8 * r₀ * u_t, -r₀).1 / r₀, (-7 * r₀ + 8 * r₀ * u_t, -r₀).2 / r₀) =
            (-7 + 8 * u_t, -1) := by
          ext <;> dsimp only <;> field_simp [hr₀_ne]
        rw [hpair]
        refine ⟨?_, ?_⟩
        · dsimp only
          have habs1 : |(-1 : ℝ)| = 1 := by norm_num
          rw [habs1]
          exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
        · rw [hAng_S_lt (-7 + 8 * u_t, -1) rfl (by linarith)]; dsimp only; ring
    obtain ⟨hw_x_unit, hw_x_ang⟩ := hw_x_cal
    have hx_dom : x ∈ sqTubeDom c₁ p r₀ := by
      refine ⟨by rw [hx0_eq, hx₀]; exact le_of_lt hc_lt, ?_⟩
      have hx1_mul : x 1 - p.1 = r₀ * w_x.1 := (mul_div_cancel₀ (x 1 - p.1) hr₀_ne).symm
      have hx2_mul : x 2 - p.2 = r₀ * w_x.2 := (mul_div_cancel₀ (x 2 - p.2) hr₀_ne).symm
      rw [hx1_mul, hx2_mul, abs_mul, abs_mul, abs_of_pos hr₀,
        hMaxMul (le_of_lt hr₀), hw_x_unit, mul_one]
    have hx0_ge : c_cut ≤ |x 0| := by rw [hx0_eq, hx₀]
    obtain ⟨u, ⟨_, hu1_lt, hu2_lt⟩, hy_eq⟩ := hCol x hx_dom hx0_ge
    have hu_fn_y : u_fn y = u := by
      dsimp only [u_fn, y]
      rw [← hy_eq, hLeft u]
    let v : ℝ × ℝ := ((u 1 - p.1) / r₀, (u 2 - p.2) / r₀)
    let dv : ℝ := d_inf w_x v
    let R_v : ℝ := max (|v.1|) (|v.2|)
    have hv1_diff : |v.1 - w_x.1| < 1 / 2 := by
      have hsub : v.1 - w_x.1 = (u 1 - x 1) / r₀ := by
        dsimp only [v, w_x]; field_simp [hr₀_ne]; ring
      rw [hsub, abs_div, abs_of_pos hr₀, div_lt_iff₀ hr₀]
      linarith
    have hv2_diff : |v.2 - w_x.2| < 1 / 2 := by
      have hsub : v.2 - w_x.2 = (u 2 - x 2) / r₀ := by
        dsimp only [v, w_x]; field_simp [hr₀_ne]; ring
      rw [hsub, abs_div, abs_of_pos hr₀, div_lt_iff₀ hr₀]
      linarith
    have hdv_lt : dv < 1 / 2 := max_lt hv1_diff hv2_diff
    have hd_v1 : |v.1 - w_x.1| ≤ dv := le_max_left _ _
    have hd_v2 : |v.2 - w_x.2| ≤ dv := le_max_right _ _
    have habs_v1 : |(|v.1| - |w_x.1|)| ≤ dv :=
      le_trans (abs_abs_sub_abs_le_abs_sub v.1 w_x.1) hd_v1
    have habs_v2 : |(|v.2| - |w_x.2|)| ≤ dv :=
      le_trans (abs_abs_sub_abs_le_abs_sub v.2 w_x.2) hd_v2
    rcases max_le_iff.mp (le_of_eq hw_x_unit) with ⟨hwx1_le, hwx2_le⟩
    have hRv_hi : R_v ≤ 1 + dv := by
      refine max_le ?_ ?_
      · linarith [(abs_le.mp habs_v1).2]
      · linarith [(abs_le.mp habs_v2).2]
    have hRv_lo : 1 - dv ≤ R_v := by
      rcases max_choice (|w_x.1|) (|w_x.2|) with hm1 | hm2
      · rw [hm1] at hw_x_unit
        have : 1 - dv ≤ |v.1| := by linarith [(abs_le.mp habs_v1).1]
        exact le_trans this (le_max_left _ _)
      · rw [hm2] at hw_x_unit
        have : 1 - dv ≤ |v.2| := by linarith [(abs_le.mp habs_v2).1]
        exact le_trans this (le_max_right _ _)
    have h1Rv_abs : |1 - R_v| ≤ dv := abs_le.mpr ⟨by linarith, by linarith⟩
    have hRv_pos : 0 < R_v := by linarith
    have hRv_ne : R_v ≠ 0 := ne_of_gt hRv_pos
    have hProj_eq : projSq y = (v.1 / R_v, v.2 / R_v) := by
      have hu1_mul : u 1 - p.1 = r₀ * v.1 := (mul_div_cancel₀ (u 1 - p.1) hr₀_ne).symm
      have hu2_mul : u 2 - p.2 = r₀ * v.2 := (mul_div_cancel₀ (u 2 - p.2) hr₀_ne).symm
      have hR_fn_eq : R_fn y = r₀ * R_v := by
        dsimp only [R_fn, R_v]
        rw [hu_fn_y, hu1_mul, hu2_mul, abs_mul, abs_mul, abs_of_pos hr₀,
          hMaxMul (le_of_lt hr₀)]
      dsimp only [projSq]
      rw [hu_fn_y, hu1_mul, hu2_mul, hR_fn_eq,
        mul_div_mul_left v.1 R_v hr₀_ne, mul_div_mul_left v.2 R_v hr₀_ne]
    have hProj_unit : max (|(projSq y).1|) (|(projSq y).2|) = 1 := by
      rw [hProj_eq]
      exact hUnitNorm hRv_pos
    rcases max_le_iff.mp (le_of_eq hProj_unit) with ⟨hProj1_le, hProj2_le⟩
    have hv1_eq : v.1 = R_v * (projSq y).1 := by
      rw [hProj_eq]; exact (mul_div_cancel₀ v.1 hRv_ne).symm
    have hv2_eq : v.2 = R_v * (projSq y).2 := by
      rw [hProj_eq]; exact (mul_div_cancel₀ v.2 hRv_ne).symm
    have hMS1 : |(projSq y).1 - w_x.1| ≤ 2 * dv := by
      have hdecomp : (projSq y).1 - w_x.1 = (1 - R_v) * (projSq y).1 + (v.1 - w_x.1) := by
        rw [hv1_eq]; ring
      have hmul_le : |1 - R_v| * |(projSq y).1| ≤ |1 - R_v| :=
        mul_le_of_le_one_right (abs_nonneg _) hProj1_le
      calc |(projSq y).1 - w_x.1|
          = |(1 - R_v) * (projSq y).1 + (v.1 - w_x.1)| := by rw [hdecomp]
        _ ≤ |(1 - R_v) * (projSq y).1| + |v.1 - w_x.1| := abs_add_le _ _
        _ = |1 - R_v| * |(projSq y).1| + |v.1 - w_x.1| := by rw [abs_mul]
        _ ≤ 2 * dv := by linarith
    have hMS2 : |(projSq y).2 - w_x.2| ≤ 2 * dv := by
      have hdecomp : (projSq y).2 - w_x.2 = (1 - R_v) * (projSq y).2 + (v.2 - w_x.2) := by
        rw [hv2_eq]; ring
      have hmul_le : |1 - R_v| * |(projSq y).2| ≤ |1 - R_v| :=
        mul_le_of_le_one_right (abs_nonneg _) hProj2_le
      calc |(projSq y).2 - w_x.2|
          = |(1 - R_v) * (projSq y).2 + (v.2 - w_x.2)| := by rw [hdecomp]
        _ ≤ |(1 - R_v) * (projSq y).2| + |v.2 - w_x.2| := abs_add_le _ _
        _ = |1 - R_v| * |(projSq y).2| + |v.2 - w_x.2| := by rw [abs_mul]
        _ ≤ 2 * dv := by linarith
    have hd_proj_le : d_inf w_x (projSq y) ≤ 2 * dv := max_le hMS1 hMS2
    obtain ⟨k, η, hk, hη⟩ := hPairLift hw_x_unit hProj_unit (by linarith)
    have hη_lt14 : |η| < 1 / 4 := by linarith
    have hdiff_int : (θ y - t) - η = ((k - Int.floor t : ℤ) : ℝ) := by
      have hθy : θ y = sqAng (projSq y) := rfl
      rw [hθy]
      rw [hw_x_ang] at hk
      push_cast
      dsimp only [u_t] at hk
      linarith
    change |cmod₁ (θ y - t)| < 1 / 4
    rw [hCmod_eq hdiff_int (by linarith)]
    exact hη_lt14


theorem oriented_tri_surf_cmod1_stokes_winding_cancel : ∀ (K : List AnnTri3) (C_bot C_top : List R3)
      (hPos_bot : 0 < C_bot.length) (hPos_top : 0 < C_top.length)
      (P δ : ℝ) (β_bot β_top : ℝ → R3)
      (s_bot s_top : ℤ → ℝ) (ε_bot ε_top : ℝ) (θ : R3 → ℝ),
      IsOrientedTriSurf2 K →
      IsBdryCycleDecomposition K C_bot C_top →
      0 < P →
      0 < δ →
      Continuous β_bot →
      Continuous β_top →
      (∀ s₁ s₂ : ℝ, β_bot s₁ = β_bot s₂ → ∃ k : ℤ, s₁ - s₂ = P * (k : ℝ)) →
      (∀ s₁ s₂ : ℝ, β_top s₁ = β_top s₂ → ∃ k : ℤ, s₁ - s₂ = P * (k : ℝ)) →
      (ε_bot = 1 ∨ ε_bot = -1) →
      (ε_top = 1 ∨ ε_top = -1) →
      (∀ m₁ m₂ : ℤ, m₁ < m₂ → 0 < ε_bot * (s_bot m₂ - s_bot m₁)) →
      (∀ m : ℤ, s_bot (m + (C_bot.length : ℤ)) = s_bot m + P * ε_bot) →
      (∀ m : ℤ,
        β_bot (s_bot m) = cycGet C_bot hPos_bot m ∧
        β_bot '' Set.Icc (min (s_bot m) (s_bot (m + 1))) (max (s_bot m) (s_bot (m + 1))) =
          segment ℝ (cycGet C_bot hPos_bot m) (cycGet C_bot hPos_bot (m + 1))) →
      (∀ m₁ m₂ : ℤ, m₁ < m₂ → 0 < ε_top * (s_top m₂ - s_top m₁)) →
      (∀ m : ℤ, s_top (m + (C_top.length : ℤ)) = s_top m + P * ε_top) →
      (∀ m : ℤ,
        β_top (s_top m) = cycGet C_top hPos_top m ∧
        β_top '' Set.Icc (min (s_top m) (s_top (m + 1))) (max (s_top m) (s_top (m + 1))) =
          segment ℝ (cycGet C_top hPos_top m) (cycGet C_top hPos_top (m + 1))) →
      (∀ y₁ ∈ annSurfCarrier K, ∀ y₂ ∈ annSurfCarrier K, ‖y₂ - y₁‖ < δ →
        |θ y₂ - θ y₁ - (Int.floor (θ y₂ - θ y₁ + 1 / 2) : ℝ)| < 1 / 8) →
      (∀ t : ℝ,
        |θ (β_bot (P * t)) - t - (Int.floor (θ (β_bot (P * t)) - t + 1 / 2) : ℝ)| < 1 / 4) →
      (∀ t : ℝ,
        |θ (β_top (P * t)) - t - (Int.floor (θ (β_top (P * t)) - t + 1 / 2) : ℝ)| < 1 / 4) →
      ε_bot + ε_top = 0 :=
by
  classical
  intro K C_bot C_top hPos_bot hPos_top P δ β_bot β_top s_bot s_top ε_bot ε_top θ
    hOri hDecomp hP hδ hCont_bot hCont_top hModP_bot hModP_top hε_bot hε_top
    hMono_bot hPer_bot hCal_bot hMono_top hPer_top hCal_top
    hθ_osc hTrack_bot hTrack_top
  have hP_ne : P ≠ 0 := ne_of_gt hP
  let cmod1 : ℝ → ℝ := fun z => z - (Int.floor (z + 1 / 2) : ℝ)
  let ω : R3 → R3 → ℝ := fun x y => cmod1 (θ y - θ x)

  have hIntZero : ∀ {N : ℤ}, |(N : ℝ)| < 1 → N = 0 := by
    intro N hN
    obtain ⟨h1, h2⟩ := abs_lt.mp hN
    have h1' : (-1 : ℤ) < N := by exact_mod_cast h1
    have h2' : N < (1 : ℤ) := by exact_mod_cast h2
    omega

  have hCmodNeg : ∀ {z : ℝ}, |cmod1 z| < 1 / 2 → cmod1 (-z) = -cmod1 z := by
    intro z hz
    dsimp only [cmod1] at hz ⊢
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hz
    set n : ℤ := Int.floor (z + 1 / 2)
    have hfl : Int.floor (-z + 1 / 2) = -n := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨by linarith, by linarith⟩
    rw [hfl]
    push_cast
    ring

  have hCmodAddInt : ∀ (z : ℝ) (k : ℤ), cmod1 (z + (k : ℝ)) = cmod1 z := by
    intro z k
    dsimp only [cmod1]
    have harg : z + (k : ℝ) + 1 / 2 = (z + 1 / 2) + (k : ℝ) := by ring
    rw [harg, Int.floor_add_intCast]
    push_cast
    ring

  have hOscAntisymm : ∀ {x y : R3},
      x ∈ annSurfCarrier K → y ∈ annSurfCarrier K → ‖y - x‖ < δ →
      ω y x = -ω x y := by
    intro x y hx hy hxy
    have hbound : |ω x y| < 1 / 2 := lt_trans (hθ_osc x hx y hy hxy) (by norm_num)
    have hneg : θ x - θ y = -(θ y - θ x) := by ring
    dsimp only [ω]
    rw [hneg]
    exact hCmodNeg hbound

  have hCocycle3 : ∀ {x y z : R3},
      x ∈ annSurfCarrier K → y ∈ annSurfCarrier K → z ∈ annSurfCarrier K →
      ‖y - x‖ < δ → ‖z - y‖ < δ → ‖x - z‖ < δ →
      ω x y + ω y z + ω z x = 0 := by
    intro x y z hx hy hz hxy hyz hzx
    obtain ⟨h1a, h1b⟩ := abs_lt.mp (hθ_osc x hx y hy hxy)
    obtain ⟨h2a, h2b⟩ := abs_lt.mp (hθ_osc y hy z hz hyz)
    obtain ⟨h3a, h3b⟩ := abs_lt.mp (hθ_osc z hz x hx hzx)
    let N : ℤ := Int.floor (θ y - θ x + 1 / 2) + Int.floor (θ z - θ y + 1 / 2) +
      Int.floor (θ x - θ z + 1 / 2)
    have hN_eq : (N : ℝ) = -(ω x y + ω y z + ω z x) := by
      dsimp only [N, ω, cmod1]
      push_cast
      ring
    have hN_lt : |(N : ℝ)| < 1 := by
      rw [hN_eq]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hN0 : N = 0 := hIntZero hN_lt
    have hN0_r : (N : ℝ) = 0 := by exact_mod_cast hN0
    linarith [hN_eq, hN0_r]

  have hCycleModulus : ∀ (C : List R3) (β : ℝ → R3) (s_seq : ℤ → ℝ) (ε : ℝ),
      3 ≤ C.length →
      Continuous β →
      (∀ s₁ s₂ : ℝ, β s₁ = β s₂ → ∃ k : ℤ, s₁ - s₂ = P * (k : ℝ)) →
      (ε = 1 ∨ ε = -1) →
      (∀ m₁ m₂ : ℤ, m₁ < m₂ → 0 < ε * (s_seq m₂ - s_seq m₁)) →
      (∀ m : ℤ, s_seq (m + (C.length : ℤ)) = s_seq m + P * ε) →
      (∀ m : ℤ,
        Set.InjOn β (Set.Icc (min (s_seq m) (s_seq (m + 1))) (max (s_seq m) (s_seq (m + 1))))) ∧
      ∃ μ : ℝ, 0 < μ ∧ μ ≤ δ ∧
        ∀ i : Fin C.length,
          ∀ u₁ ∈ Set.Icc (min (s_seq (i.val : ℤ)) (s_seq ((i.val : ℤ) + 1)))
                         (max (s_seq (i.val : ℤ)) (s_seq ((i.val : ℤ) + 1))),
          ∀ u₂ ∈ Set.Icc (min (s_seq (i.val : ℤ)) (s_seq ((i.val : ℤ) + 1)))
                         (max (s_seq (i.val : ℤ)) (s_seq ((i.val : ℤ) + 1))),
          ‖β u₂ - β u₁‖ < μ → |u₂ - u₁| < P / 4 := by
    intro C β s_seq ε h3 hCont hModP hε hMono hPer
    let J : ℤ → Set ℝ := fun m =>
      Set.Icc (min (s_seq m) (s_seq (m + 1))) (max (s_seq m) (s_seq (m + 1)))
    have hLenJ : ∀ m : ℤ, max (s_seq m) (s_seq (m + 1)) - min (s_seq m) (s_seq (m + 1)) < P := by
      intro m
      have h1 := hMono m (m + 1) (by omega)
      have h2 := hMono (m + 1) (m + (C.length : ℤ)) (by omega)
      rw [hPer m] at h2
      rcases hε with rfl | rfl
      · have hlt : s_seq m < s_seq (m + 1) := by linarith
        rw [max_eq_right (le_of_lt hlt), min_eq_left (le_of_lt hlt)]
        linarith
      · have hlt : s_seq (m + 1) < s_seq m := by linarith
        rw [max_eq_left (le_of_lt hlt), min_eq_right (le_of_lt hlt)]
        linarith
    have hInjJ : ∀ m : ℤ, Set.InjOn β (J m) := by
      intro m u₁ hu₁ u₂ hu₂ hEq
      obtain ⟨k, hk⟩ := hModP u₁ u₂ hEq
      have hdiff : |u₁ - u₂| < P :=
        abs_lt.mpr ⟨by linarith [hu₁.1, hu₂.2, hLenJ m], by linarith [hu₁.2, hu₂.1, hLenJ m]⟩
      rw [hk, abs_mul, abs_of_pos hP] at hdiff
      have hk_lt : |(k : ℝ)| < 1 := by nlinarith
      have hk0 : k = 0 := hIntZero hk_lt
      rw [hk0, Int.cast_zero, mul_zero] at hk
      linarith
    refine ⟨hInjJ, ?_⟩
    let K_far : Set (ℝ × ℝ) :=
      ⋃ i : Fin C.length, (J (i.val : ℤ) ×ˢ J (i.val : ℤ)) ∩ {p : ℝ × ℝ | P / 4 ≤ |p.2 - p.1|}
    have hComp : IsCompact K_far :=
      isCompact_iUnion fun i =>
        (isCompact_Icc.prod isCompact_Icc).inter_right
          (isClosed_le continuous_const (continuous_snd.sub continuous_fst).abs)
    have hCont_g : Continuous (fun p : ℝ × ℝ => ‖β p.2 - β p.1‖) :=
      ((hCont.comp continuous_snd).sub (hCont.comp continuous_fst)).norm
    by_cases hne : K_far.Nonempty
    · obtain ⟨p₀, hp₀, hMin⟩ := hComp.exists_isMinOn hne hCont_g.continuousOn
      have hMin' := isMinOn_iff.mp hMin
      obtain ⟨i₀, ⟨hpJ1, hpJ2⟩, hpfar⟩ := Set.mem_iUnion.mp hp₀
      have hp_ne : p₀.2 ≠ p₀.1 := by
        intro hEq
        have h0 : |p₀.2 - p₀.1| = 0 := by rw [hEq, sub_self, abs_zero]
        have hfar' : P / 4 ≤ |p₀.2 - p₀.1| := hpfar
        linarith
      have hβ_ne : β p₀.2 ≠ β p₀.1 := fun hEq => hp_ne (hInjJ (i₀.val : ℤ) hpJ2 hpJ1 hEq)
      have hg_pos : 0 < ‖β p₀.2 - β p₀.1‖ := norm_sub_pos_iff.mpr hβ_ne
      refine ⟨min δ ‖β p₀.2 - β p₀.1‖, lt_min hδ hg_pos, min_le_left _ _, ?_⟩
      intro i u₁ hu₁ u₂ hu₂ hlt
      by_contra hge
      have hmem : (u₁, u₂) ∈ K_far :=
        Set.mem_iUnion.mpr ⟨i, ⟨hu₁, hu₂⟩, not_lt.mp hge⟩
      have hle : ‖β p₀.2 - β p₀.1‖ ≤ ‖β u₂ - β u₁‖ := hMin' (u₁, u₂) hmem
      have hlt' : ‖β u₂ - β u₁‖ < ‖β p₀.2 - β p₀.1‖ := lt_of_lt_of_le hlt (min_le_right _ _)
      linarith
    · refine ⟨δ, hδ, le_rfl, ?_⟩
      intro i u₁ hu₁ u₂ hu₂ _
      by_contra hge
      exact hne ⟨(u₁, u₂), Set.mem_iUnion.mpr ⟨i, ⟨hu₁, hu₂⟩, not_lt.mp hge⟩⟩

  obtain ⟨h3_bot, h3_top, _, _, _, hPerm_bdry⟩ := hDecomp
  obtain ⟨hInj_bot, μ_bot, hμ_bot_pos, hμ_bot_le, hMod_bot⟩ :=
    hCycleModulus C_bot β_bot s_bot ε_bot h3_bot hCont_bot hModP_bot hε_bot hMono_bot hPer_bot
  obtain ⟨hInj_top, μ_top, hμ_top_pos, hμ_top_le, hMod_top⟩ :=
    hCycleModulus C_top β_top s_top ε_top h3_top hCont_top hModP_top hε_top hMono_top hPer_top
  let μ_all : ℝ := min μ_bot μ_top
  have hμ_all_pos : 0 < μ_all := lt_min hμ_bot_pos hμ_top_pos
  have hμ_all_le_bot : μ_all ≤ μ_bot := min_le_left _ _
  have hμ_all_le_top : μ_all ≤ μ_top := min_le_right _ _
  have hμ_all_le_δ : μ_all ≤ δ := le_trans hμ_all_le_bot hμ_bot_le

  let triPerim : AnnTri3 → ℝ := fun t => ‖t.2.1 - t.1‖ + ‖t.2.2 - t.2.1‖ + ‖t.1 - t.2.2‖
  let D_max : ℝ := 1 + (K.map triPerim).sum
  have hPerimNonneg : ∀ x ∈ K.map triPerim, (0 : ℝ) ≤ x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
    dsimp only [triPerim]
    linarith [norm_nonneg (t.2.1 - t.1), norm_nonneg (t.2.2 - t.2.1), norm_nonneg (t.1 - t.2.2)]
  have hD_pos : 0 < D_max := by
    dsimp only [D_max]
    linarith [List.sum_nonneg hPerimNonneg]
  have hTriPerimLt : ∀ t ∈ K, triPerim t < D_max := by
    intro t ht
    have hle : triPerim t ≤ (K.map triPerim).sum :=
      List.single_le_sum hPerimNonneg (triPerim t) (List.mem_map.mpr ⟨t, ht, rfl⟩)
    dsimp only [D_max]
    linarith

  let M : ℕ := (Int.floor (D_max / μ_all)).toNat + 1
  have hM_ge1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_ge1
  have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
  have hStep_lt_μ : D_max / (M : ℝ) < μ_all := by
    have hdiv_nonneg : 0 ≤ D_max / μ_all := div_nonneg (le_of_lt hD_pos) (le_of_lt hμ_all_pos)
    have hfl_nonneg : 0 ≤ Int.floor (D_max / μ_all) := Int.floor_nonneg.mpr hdiv_nonneg
    have htoNat : ((Int.floor (D_max / μ_all)).toNat : ℤ) = Int.floor (D_max / μ_all) :=
      Int.toNat_of_nonneg hfl_nonneg
    have hM_cast : (M : ℝ) = (Int.floor (D_max / μ_all) : ℝ) + 1 := by
      dsimp only [M]
      push_cast
      have h1 : (((Int.floor (D_max / μ_all)).toNat : ℝ)) = (Int.floor (D_max / μ_all) : ℝ) := by
        exact_mod_cast htoNat
      rw [h1]
    have hlt_M : D_max / μ_all < (M : ℝ) := by
      rw [hM_cast]
      exact Int.lt_floor_add_one (D_max / μ_all)
    rw [div_lt_iff₀ hM_pos, mul_comm]
    exact (div_lt_iff₀ hμ_all_pos).mp hlt_M

  have hDirEdgeProps : ∀ e ∈ annDirEdges K,
      segment ℝ e.1 e.2 ⊆ annSurfCarrier K ∧ ‖e.2 - e.1‖ / (M : ℝ) < μ_all := by
    intro e he
    unfold annDirEdges at he
    obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    have ht_lt : triPerim t < D_max := hTriPerimLt t ht
    have ht1 : t.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have ht2 : t.2.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have ht3 : t.2.2 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hConv : Convex ℝ (annTriSet t) := convex_convexHull ℝ _
    have hSubCar : annTriSet t ⊆ annSurfCarrier K := fun y hy => ⟨t, ht, hy⟩
    rcases hm with rfl | rfl | rfl
    · refine ⟨Set.Subset.trans (hConv.segment_subset ht1 ht2) hSubCar, ?_⟩
      have hlen : ‖t.2.1 - t.1‖ < D_max := by
        dsimp only [triPerim] at ht_lt
        linarith [norm_nonneg (t.2.2 - t.2.1), norm_nonneg (t.1 - t.2.2)]
      exact lt_trans (div_lt_div_of_pos_right hlen hM_pos) hStep_lt_μ
    · refine ⟨Set.Subset.trans (hConv.segment_subset ht2 ht3) hSubCar, ?_⟩
      have hlen : ‖t.2.2 - t.2.1‖ < D_max := by
        dsimp only [triPerim] at ht_lt
        linarith [norm_nonneg (t.2.1 - t.1), norm_nonneg (t.1 - t.2.2)]
      exact lt_trans (div_lt_div_of_pos_right hlen hM_pos) hStep_lt_μ
    · refine ⟨Set.Subset.trans (hConv.segment_subset ht3 ht1) hSubCar, ?_⟩
      have hlen : ‖t.1 - t.2.2‖ < D_max := by
        dsimp only [triPerim] at ht_lt
        linarith [norm_nonneg (t.2.1 - t.1), norm_nonneg (t.2.2 - t.2.1)]
      exact lt_trans (div_lt_div_of_pos_right hlen hM_pos) hStep_lt_μ

  let q : R3 → R3 → ℕ → R3 := fun a b k =>
    (1 - (k : ℝ) / (M : ℝ)) • a + ((k : ℝ) / (M : ℝ)) • b
  let W : R3 → R3 → ℝ := fun a b =>
    ∑ k ∈ Finset.range M, ω (q a b k) (q a b (k + 1))

  have hq0 : ∀ a b : R3, q a b 0 = a := by
    intro a b; dsimp only [q]; simp
  have hqM : ∀ a b : R3, q a b M = b := by
    intro a b; dsimp only [q]; rw [div_self hM_ne, sub_self, zero_smul, one_smul, zero_add]
  have hq_mem_seg : ∀ (a b : R3) {k : ℕ}, k ≤ M → q a b k ∈ segment ℝ a b := by
    intro a b k hk
    have hk_le : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk
    have h0 : 0 ≤ (k : ℝ) / (M : ℝ) := div_nonneg (Nat.cast_nonneg k) (le_of_lt hM_pos)
    have h1 : (k : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr hk_le
    exact ⟨1 - (k : ℝ) / (M : ℝ), (k : ℝ) / (M : ℝ), by linarith, h0, by ring, rfl⟩
  have hq_step_norm : ∀ (a b : R3) (k : ℕ), ‖q a b (k + 1) - q a b k‖ = ‖b - a‖ / (M : ℝ) := by
    intro a b k
    have hdiff : q a b (k + 1) - q a b k = ((M : ℝ))⁻¹ • (b - a) := by
      ext i
      simp only [q, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Nat.cast_add, Nat.cast_one]
      field_simp [hM_ne]
      ring
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM_pos), inv_mul_eq_div]
  have hq_rev : ∀ (a b : R3) {k : ℕ}, k ≤ M → q a b (M - k) = q b a k := by
    intro a b k hk
    ext i
    simp only [q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Nat.cast_sub hk]
    field_simp [hM_ne]
    ring

  have hSegRev : ∀ {a b : R3}, segment ℝ a b ⊆ annSurfCarrier K → ‖b - a‖ / (M : ℝ) < δ →
      W b a = -W a b := by
    intro a b hSub hNorm
    dsimp only [W]
    have hcongr : ∀ k ∈ Finset.range M,
        ω (q b a k) (q b a (k + 1)) = -ω (q a b (M - 1 - k)) (q a b (M - 1 - k + 1)) := by
      intro k hk
      have hk_lt : k < M := Finset.mem_range.mp hk
      let r : ℕ := M - 1 - k
      have hr1 : M - k = r + 1 := by omega
      have hr0 : M - (k + 1) = r := by omega
      have hqk : q b a k = q a b (r + 1) := by
        rw [← hq_rev a b (by omega : k ≤ M), hr1]
      have hqk1 : q b a (k + 1) = q a b r := by
        rw [← hq_rev a b (by omega : k + 1 ≤ M), hr0]
      rw [hqk, hqk1]
      exact hOscAntisymm (hSub (hq_mem_seg a b (by omega : r ≤ M)))
        (hSub (hq_mem_seg a b (by omega : r + 1 ≤ M)))
        (by rw [hq_step_norm]; exact hNorm)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_neg_distrib,
      Finset.sum_range_reflect (fun r => ω (q a b r) (q a b (r + 1))) M]

  have hTriZero : ∀ t ∈ K, W t.1 t.2.1 + W t.2.1 t.2.2 + W t.2.2 t.1 = 0 := by
    intro t ht
    let p₀ : R3 := t.1
    let p₁ : R3 := t.2.1
    let p₂ : R3 := t.2.2
    have he01 : (p₀, p₁) ∈ annDirEdges K :=
      List.mem_flatMap.mpr ⟨t, ht, by simp [p₀, p₁]⟩
    have he12 : (p₁, p₂) ∈ annDirEdges K :=
      List.mem_flatMap.mpr ⟨t, ht, by simp [p₁, p₂]⟩
    have he20 : (p₂, p₀) ∈ annDirEdges K :=
      List.mem_flatMap.mpr ⟨t, ht, by simp [p₂, p₀]⟩
    have hd01 : ‖p₁ - p₀‖ / (M : ℝ) < δ := lt_of_lt_of_le (hDirEdgeProps _ he01).2 hμ_all_le_δ
    have hd12 : ‖p₂ - p₁‖ / (M : ℝ) < δ := lt_of_lt_of_le (hDirEdgeProps _ he12).2 hμ_all_le_δ
    have hd20 : ‖p₀ - p₂‖ / (M : ℝ) < δ := lt_of_lt_of_le (hDirEdgeProps _ he20).2 hμ_all_le_δ
    let P_t : ℕ → ℕ → R3 := fun i j =>
      (1 - ((i : ℝ) + (j : ℝ)) / (M : ℝ)) • p₀ + ((i : ℝ) / (M : ℝ)) • p₁ +
        ((j : ℝ) / (M : ℝ)) • p₂
    have hPt_mem : ∀ {i j : ℕ}, i + j ≤ M → P_t i j ∈ annSurfCarrier K := by
      intro i j hij
      refine ⟨t, ht, ?_⟩
      let w : Fin 3 → ℝ :=
        ![1 - ((i : ℝ) + (j : ℝ)) / (M : ℝ), (i : ℝ) / (M : ℝ), (j : ℝ) / (M : ℝ)]
      let z : Fin 3 → R3 := ![p₀, p₁, p₂]
      refine mem_convexHull_of_exists_fintype w z ?_ ?_ ?_ ?_
      · intro idx
        have hij_r : (i : ℝ) + (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hij
        have hdiv_le : ((i : ℝ) + (j : ℝ)) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr hij_r
        fin_cases idx
        · dsimp [w]; linarith
        · dsimp [w]; exact div_nonneg (Nat.cast_nonneg i) (le_of_lt hM_pos)
        · dsimp [w]; exact div_nonneg (Nat.cast_nonneg j) (le_of_lt hM_pos)
      · rw [Fin.sum_univ_three]; dsimp [w]; ring
      · intro idx; fin_cases idx <;> simp [z, p₀, p₁, p₂]
      · rw [Fin.sum_univ_three]; dsimp [w, z, P_t]
    have hPt_step_i : ∀ i j : ℕ, ‖P_t (i + 1) j - P_t i j‖ < δ := by
      intro i j
      have hdiff : P_t (i + 1) j - P_t i j = ((M : ℝ))⁻¹ • (p₁ - p₀) := by
        ext k
        simp only [P_t, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        field_simp [hM_ne]
        ring
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM_pos), inv_mul_eq_div]
      exact hd01
    have hPt_step_j : ∀ i j : ℕ, ‖P_t i (j + 1) - P_t i j‖ < δ := by
      intro i j
      have hdiff : P_t i (j + 1) - P_t i j = ((M : ℝ))⁻¹ • (p₂ - p₀) := by
        ext k
        simp only [P_t, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        field_simp [hM_ne]
        ring
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM_pos), inv_mul_eq_div,
        norm_sub_rev]
      exact hd20
    have hPt_step_diag : ∀ i j : ℕ, ‖P_t i (j + 1) - P_t (i + 1) j‖ < δ := by
      intro i j
      have hdiff : P_t i (j + 1) - P_t (i + 1) j = ((M : ℝ))⁻¹ • (p₂ - p₁) := by
        ext k
        simp only [P_t, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        field_simp [hM_ne]
        ring
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM_pos), inv_mul_eq_div]
      exact hd12
    have hUpTri : ∀ {i r : ℕ}, i + r + 1 ≤ M →
        ω (P_t i r) (P_t (i + 1) r) =
          ω (P_t i r) (P_t i (r + 1)) - ω (P_t (i + 1) r) (P_t i (r + 1)) := by
      intro i r hir
      have h00 := hPt_mem (by omega : i + r ≤ M)
      have h10 := hPt_mem (by omega : (i + 1) + r ≤ M)
      have h01 := hPt_mem (by omega : i + (r + 1) ≤ M)
      have hcoc := hCocycle3 h00 h10 h01 (hPt_step_i i r) (hPt_step_diag i r)
        (by rw [norm_sub_rev]; exact hPt_step_j i r)
      have hant := hOscAntisymm h00 h01 (hPt_step_j i r)
      linarith
    have hSqDiff : ∀ {i r : ℕ}, i + r + 2 ≤ M →
        ω (P_t i r) (P_t (i + 1) r) - ω (P_t i (r + 1)) (P_t (i + 1) (r + 1)) =
          ω (P_t i r) (P_t i (r + 1)) - ω (P_t (i + 1) r) (P_t (i + 1) (r + 1)) := by
      intro i r hir
      have hup := hUpTri (by omega : i + r + 1 ≤ M)
      have h10 := hPt_mem (by omega : (i + 1) + r ≤ M)
      have h11 := hPt_mem (by omega : (i + 1) + (r + 1) ≤ M)
      have h01 := hPt_mem (by omega : i + (r + 1) ≤ M)
      have hcoc := hCocycle3 h10 h11 h01 (hPt_step_j (i + 1) r)
        (by rw [norm_sub_rev]; exact hPt_step_i i (r + 1))
        (by rw [norm_sub_rev]; exact hPt_step_diag i r)
      have hant1 := hOscAntisymm h01 h11 (hPt_step_i i (r + 1))
      have hant2 := hOscAntisymm h10 h01 (hPt_step_diag i r)
      linarith
    have hPt_0r : ∀ k : ℕ, P_t 0 k = q p₀ p₂ k := by
      intro k; ext idx; simp [P_t, q]
    have hPt_i0 : ∀ k : ℕ, P_t k 0 = q p₀ p₁ k := by
      intro k; ext idx; simp [P_t, q]
    have hPt_diag : ∀ {k : ℕ}, k ≤ M → P_t (M - k) k = q p₁ p₂ k := by
      intro k hk
      ext idx
      simp only [P_t, q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Nat.cast_sub hk]
      field_simp [hM_ne]
      ring
    let H : ℕ → ℝ := fun r => ∑ i ∈ Finset.range (M - r), ω (P_t i r) (P_t (i + 1) r)
    have hRowDiff : ∀ r ∈ Finset.range M,
        H r - H (r + 1) = ω (q p₀ p₂ r) (q p₀ p₂ (r + 1)) - ω (q p₁ p₂ r) (q p₁ p₂ (r + 1)) := by
      intro r hr
      have hr_lt : r < M := Finset.mem_range.mp hr
      let m : ℕ := M - r - 1
      have hMr : M - r = m + 1 := by omega
      have hMr1 : M - (r + 1) = m := by omega
      have hHr : H r = (∑ i ∈ Finset.range m, ω (P_t i r) (P_t (i + 1) r)) +
          ω (P_t m r) (P_t (m + 1) r) := by
        dsimp only [H]; rw [hMr, Finset.sum_range_succ]
      have hHr1 : H (r + 1) = ∑ i ∈ Finset.range m, ω (P_t i (r + 1)) (P_t (i + 1) (r + 1)) := by
        dsimp only [H]; rw [hMr1]
      have hSumSq : ∑ i ∈ Finset.range m,
          (ω (P_t i r) (P_t (i + 1) r) - ω (P_t i (r + 1)) (P_t (i + 1) (r + 1))) =
          ω (P_t 0 r) (P_t 0 (r + 1)) - ω (P_t m r) (P_t m (r + 1)) := by
        have hcongr : ∀ i ∈ Finset.range m,
            ω (P_t i r) (P_t (i + 1) r) - ω (P_t i (r + 1)) (P_t (i + 1) (r + 1)) =
              ω (P_t i r) (P_t i (r + 1)) - ω (P_t (i + 1) r) (P_t (i + 1) (r + 1)) := by
          intro i hi
          have hi_lt : i < m := Finset.mem_range.mp hi
          exact hSqDiff (by omega : i + r + 2 ≤ M)
        rw [Finset.sum_congr rfl hcongr]
        exact Finset.sum_range_sub' (fun i => ω (P_t i r) (P_t i (r + 1))) m
      have hLast : ω (P_t m r) (P_t (m + 1) r) =
          ω (P_t m r) (P_t m (r + 1)) - ω (P_t (m + 1) r) (P_t m (r + 1)) :=
        hUpTri (by omega : m + r + 1 ≤ M)
      have hDiff1 : H r - H (r + 1) =
          ω (P_t 0 r) (P_t 0 (r + 1)) - ω (P_t (m + 1) r) (P_t m (r + 1)) := by
        rw [hHr, hHr1]
        have hsub := Finset.sum_sub_distrib
          (s := Finset.range m)
          (f := fun i => ω (P_t i r) (P_t (i + 1) r))
          (g := fun i => ω (P_t i (r + 1)) (P_t (i + 1) (r + 1)))
        linarith [hSumSq, hLast, hsub]
      rw [hDiff1, hPt_0r r, hPt_0r (r + 1), ← hMr, hPt_diag (by omega : r ≤ M),
        ← hMr1, hPt_diag (by omega : r + 1 ≤ M)]
    have hTel := Finset.sum_range_sub' H M
    rw [Finset.sum_congr rfl hRowDiff, Finset.sum_sub_distrib] at hTel
    have hH0 : H 0 = W p₀ p₁ := by
      dsimp only [H, W]
      rw [Nat.sub_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hPt_i0 i, hPt_i0 (i + 1)]
    have hHM : H M = 0 := by
      dsimp only [H]; rw [Nat.sub_self, Finset.range_zero, Finset.sum_empty]
    have hRev20 : W p₀ p₂ = -W p₂ p₀ :=
      hSegRev (hDirEdgeProps _ he20).1 hd20
    linarith [hTel, hH0, hHM, hRev20]

  let f : R3 × R3 → ℝ := fun e => W e.1 e.2
  have hDirSumZero : ∀ (L : List AnnTri3),
      (∀ t ∈ L, W t.1 t.2.1 + W t.2.1 t.2.2 + W t.2.2 t.1 = 0) →
      ((annDirEdges L).map f).sum = 0 := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons t tl ih =>
      intro hL
      have ht0 := hL t List.mem_cons_self
      have htl := ih (fun t' ht' => hL t' (List.mem_cons_of_mem t ht'))
      have hcons : annDirEdges (t :: tl) =
          (t.1, t.2.1) :: (t.2.1, t.2.2) :: (t.2.2, t.1) :: annDirEdges tl := rfl
      rw [hcons]
      simp only [List.map_cons, List.sum_cons, htl]
      dsimp only [f]
      linarith
  have hSumDirK : ((annDirEdges K).map f).sum = 0 := hDirSumZero K hTriZero
  have hNodupD : (annDirEdges K).Nodup := hOri.2.1
  have hNodupB : (annBdryEdges K).Nodup := hNodupD.filter _
  let D : Finset (R3 × R3) := (annDirEdges K).toFinset
  let B : Finset (R3 × R3) := (annBdryEdges K).toFinset
  let p_bdry : R3 × R3 → Prop := fun e => (e.2, e.1) ∉ annDirEdges K
  have hFilterEq : D.filter p_bdry = B := by
    ext e
    simp only [D, B, p_bdry, Finset.mem_filter, List.mem_toFinset, annBdryEdges,
      List.mem_filter, @decide_eq_true_eq]
  let I_int : Finset (R3 × R3) := D.filter (fun e => ¬ p_bdry e)
  have hSumInt : ∑ e ∈ I_int, f e = 0 := by
    refine Finset.sum_involution (fun e _ => e.swap) ?_ ?_ ?_ ?_
    · intro e he
      have heD : e ∈ annDirEdges K := List.mem_toFinset.mp (Finset.mem_filter.mp he).1
      have hrev : W e.2 e.1 = -W e.1 e.2 :=
        hSegRev (hDirEdgeProps e heD).1 (lt_of_lt_of_le (hDirEdgeProps e heD).2 hμ_all_le_δ)
      dsimp only [f, Prod.swap]
      linarith
    · intro e he hfe hswap
      have heD : e ∈ annDirEdges K := List.mem_toFinset.mp (Finset.mem_filter.mp he).1
      have hrev : W e.2 e.1 = -W e.1 e.2 :=
        hSegRev (hDirEdgeProps e heD).1 (lt_of_lt_of_le (hDirEdgeProps e heD).2 hμ_all_le_δ)
      have heq : f e.swap = f e := congrArg f hswap
      dsimp only [f, Prod.swap] at heq hfe
      exact hfe (by linarith)
    · intro e he
      obtain ⟨heD_fin, hnotp⟩ := Finset.mem_filter.mp he
      have heD : e ∈ annDirEdges K := List.mem_toFinset.mp heD_fin
      have hrevD : (e.2, e.1) ∈ annDirEdges K := not_not.mp hnotp
      refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hrevD, ?_⟩
      dsimp only [p_bdry, Prod.swap]
      exact not_not.mpr heD
    · intro e _
      exact Prod.swap_swap e
  have hSplit := Finset.sum_filter_add_sum_filter_not D p_bdry f
  rw [hFilterEq, hSumInt, add_zero, List.sum_toFinset f hNodupB,
    List.sum_toFinset f hNodupD, hSumDirK] at hSplit
  have hBdrySumCancel :
      ((cycleDirEdges C_bot).map f).sum + ((cycleDirEdges C_top).map f).sum = 0 := by
    have hPermSum := (hPerm_bdry.map f).sum_eq
    rw [List.map_append, List.sum_append] at hPermSum
    linarith [hSplit, hPermSum]

  have getElem_congr_idx : ∀ (S : List R3) {idx₁ idx₂ : ℕ}
      (h₁ : idx₁ < S.length) (h₂ : idx₂ < S.length),
      idx₁ = idx₂ → S[idx₁]'h₁ = S[idx₂]'h₂ := by
    intro S idx₁ idx₂ h₁ h₂ hij
    subst hij
    rfl

  have hCycleEval : ∀ (C : List R3) (hPos : 0 < C.length) (β : ℝ → R3)
      (s_seq : ℤ → ℝ) (ε μ : ℝ),
      (∀ e ∈ cycleDirEdges C, e ∈ annDirEdges K) →
      (ε = 1 ∨ ε = -1) →
      (∀ m : ℤ, s_seq (m + (C.length : ℤ)) = s_seq m + P * ε) →
      (∀ m : ℤ,
        β (s_seq m) = cycGet C hPos m ∧
        β '' Set.Icc (min (s_seq m) (s_seq (m + 1))) (max (s_seq m) (s_seq (m + 1))) =
          segment ℝ (cycGet C hPos m) (cycGet C hPos (m + 1))) →
      (∀ m : ℤ,
        Set.InjOn β (Set.Icc (min (s_seq m) (s_seq (m + 1))) (max (s_seq m) (s_seq (m + 1))))) →
      μ_all ≤ μ →
      (∀ i : Fin C.length,
        ∀ u₁ ∈ Set.Icc (min (s_seq (i.val : ℤ)) (s_seq ((i.val : ℤ) + 1)))
                       (max (s_seq (i.val : ℤ)) (s_seq ((i.val : ℤ) + 1))),
        ∀ u₂ ∈ Set.Icc (min (s_seq (i.val : ℤ)) (s_seq ((i.val : ℤ) + 1)))
                       (max (s_seq (i.val : ℤ)) (s_seq ((i.val : ℤ) + 1))),
        ‖β u₂ - β u₁‖ < μ → |u₂ - u₁| < P / 4) →
      (∀ t : ℝ, |cmod1 (θ (β (P * t)) - t)| < 1 / 4) →
      ((cycleDirEdges C).map f).sum = ε := by
    intro C hPos β s_seq ε μ hSubDir hε hPer hCal hInj hμ_le hMod hTrack
    let F : ℤ → ℝ := fun m => s_seq m / P + cmod1 (θ (cycGet C hPos m) - s_seq m / P)
    have hEdgeW : ∀ i : Fin C.length,
        W (C[i.val]'i.isLt) (C[(i.val + 1) % C.length]'(Nat.mod_lt _ hPos)) =
          F ((i.val : ℤ) + 1) - F (i.val : ℤ) := by
      intro i
      let m_i : ℤ := (i.val : ℤ)
      let a_i : R3 := cycGet C hPos m_i
      let b_i : R3 := cycGet C hPos (m_i + 1)
      let J_i : Set ℝ := Set.Icc (min (s_seq m_i) (s_seq (m_i + 1)))
        (max (s_seq m_i) (s_seq (m_i + 1)))
      have ha_eq : a_i = C[i.val]'i.isLt := by
        dsimp only [a_i, m_i]
        unfold cycGet
        refine getElem_congr_idx C _ i.isLt ?_
        rw [Int.emod_eq_of_lt (Nat.cast_nonneg i.val) (Nat.cast_lt.mpr i.isLt), Int.toNat_natCast]
      have hb_eq : b_i = C[(i.val + 1) % C.length]'(Nat.mod_lt _ hPos) := by
        dsimp only [b_i, m_i]
        unfold cycGet
        refine getElem_congr_idx C _ (Nat.mod_lt _ hPos) ?_
        have hcast : ((i.val : ℤ) + 1) = ((i.val + 1 : ℕ) : ℤ) := by push_cast; rfl
        rw [hcast, ← Int.natCast_emod, Int.toNat_natCast]
      rw [← ha_eq, ← hb_eq]
      have he_mem : (a_i, b_i) ∈ cycleDirEdges C := by
        unfold cycleDirEdges
        refine List.mem_map.mpr ⟨i, List.mem_finRange i, ?_⟩
        rw [ha_eq, hb_eq]
      obtain ⟨hSegSub, hStep_μ⟩ := hDirEdgeProps _ (hSubDir _ he_mem)
      have hEx_σ : ∀ k : ℕ, k ≤ M → ∃ u ∈ J_i, β u = q a_i b_i k := by
        intro k hk
        have hmem : q a_i b_i k ∈ β '' J_i := by
          rw [(hCal m_i).2]
          exact hq_mem_seg a_i b_i hk
        rcases hmem with ⟨u, hu, hβu⟩
        exact ⟨u, hu, hβu⟩
      let σ : ℕ → ℝ := fun k => if hk : k ≤ M then Classical.choose (hEx_σ k hk) else 0
      have hσ_spec : ∀ {k : ℕ}, k ≤ M → σ k ∈ J_i ∧ β (σ k) = q a_i b_i k := by
        intro k hk
        simp only [σ, hk, ↓reduceDIte]
        exact Classical.choose_spec (hEx_σ k hk)
      have hσ0 : σ 0 = s_seq m_i :=
        hInj m_i (hσ_spec (Nat.zero_le M)).1 ⟨min_le_left _ _, le_max_left _ _⟩
          (by rw [(hσ_spec (Nat.zero_le M)).2, hq0, (hCal m_i).1])
      have hσM : σ M = s_seq (m_i + 1) :=
        hInj m_i (hσ_spec le_rfl).1 ⟨min_le_right _ _, le_max_right _ _⟩
          (by rw [(hσ_spec le_rfl).2, hqM, (hCal (m_i + 1)).1])
      let g_pot : ℕ → ℝ := fun k => σ k / P + cmod1 (θ (q a_i b_i k) - σ k / P)
      have hStepTel : ∀ k ∈ Finset.range M,
          ω (q a_i b_i k) (q a_i b_i (k + 1)) = g_pot (k + 1) - g_pot k := by
        intro k hk
        have hk_lt : k < M := Finset.mem_range.mp hk
        have hk0 : k ≤ M := by omega
        have hk1 : k + 1 ≤ M := by omega
        have hβ_k : β (P * (σ k / P)) = q a_i b_i k := by
          rw [mul_div_cancel₀ _ hP_ne, (hσ_spec hk0).2]
        have hβ_k1 : β (P * (σ (k + 1) / P)) = q a_i b_i (k + 1) := by
          rw [mul_div_cancel₀ _ hP_ne, (hσ_spec hk1).2]
        have hη_k : |cmod1 (θ (q a_i b_i k) - σ k / P)| < 1 / 4 := by
          rw [← hβ_k]; exact hTrack (σ k / P)
        have hη_k1 : |cmod1 (θ (q a_i b_i (k + 1)) - σ (k + 1) / P)| < 1 / 4 := by
          rw [← hβ_k1]; exact hTrack (σ (k + 1) / P)
        have hnorm_step : ‖q a_i b_i (k + 1) - q a_i b_i k‖ = ‖b_i - a_i‖ / (M : ℝ) :=
          hq_step_norm a_i b_i k
        have hω_k : |ω (q a_i b_i k) (q a_i b_i (k + 1))| < 1 / 8 :=
          hθ_osc _ (hSegSub (hq_mem_seg a_i b_i hk0)) _ (hSegSub (hq_mem_seg a_i b_i hk1))
            (by rw [hnorm_step]; exact lt_of_lt_of_le hStep_μ hμ_all_le_δ)
        have hΔσ : |σ (k + 1) - σ k| < P / 4 :=
          hMod i (σ k) (hσ_spec hk0).1 (σ (k + 1)) (hσ_spec hk1).1
            (by rw [(hσ_spec hk1).2, (hσ_spec hk0).2, hnorm_step]; exact lt_of_lt_of_le hStep_μ hμ_le)
        have hΔt : |σ (k + 1) / P - σ k / P| < 1 / 4 := by
          rw [← sub_div, abs_div, abs_of_pos hP]
          exact (div_lt_iff₀ hP).mpr (by linarith)
        obtain ⟨h1a, h1b⟩ := abs_lt.mp hω_k
        obtain ⟨h2a, h2b⟩ := abs_lt.mp hΔt
        obtain ⟨h3a, h3b⟩ := abs_lt.mp hη_k1
        obtain ⟨h4a, h4b⟩ := abs_lt.mp hη_k
        let N_k : ℤ :=
          -Int.floor (θ (q a_i b_i (k + 1)) - θ (q a_i b_i k) + 1 / 2) +
           Int.floor (θ (q a_i b_i (k + 1)) - σ (k + 1) / P + 1 / 2) -
           Int.floor (θ (q a_i b_i k) - σ k / P + 1 / 2)
        have hNk_eq : (N_k : ℝ) =
            ω (q a_i b_i k) (q a_i b_i (k + 1)) -
              ((σ (k + 1) / P - σ k / P) +
                cmod1 (θ (q a_i b_i (k + 1)) - σ (k + 1) / P) -
                cmod1 (θ (q a_i b_i k) - σ k / P)) := by
          dsimp only [N_k, ω, cmod1]
          push_cast
          ring
        have hNk_lt : |(N_k : ℝ)| < 1 := by
          rw [hNk_eq]
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
        have hNk0 : N_k = 0 := hIntZero hNk_lt
        have hNk0_r : (N_k : ℝ) = 0 := by exact_mod_cast hNk0
        dsimp only [g_pot]
        linarith [hNk_eq, hNk0_r]
      dsimp only [W]
      rw [Finset.sum_congr rfl hStepTel, Finset.sum_range_sub g_pot M]
      dsimp only [g_pot, F]
      rw [hσM, hσ0, hqM, hq0]
    have hCycleSum : ((cycleDirEdges C).map f).sum = F (C.length : ℤ) - F 0 := by
      unfold cycleDirEdges
      rw [List.map_map]
      have hfn : (f ∘ fun i : Fin C.length =>
          (C[i.val]'i.isLt, C[(i.val + 1) % C.length]'(Nat.mod_lt _ hPos))) =
          (fun i : Fin C.length => F ((i.val : ℤ) + 1) - F (i.val : ℤ)) := by
        funext i
        exact hEdgeW i
      rw [hfn, ← Fin.sum_univ_def,
        Fin.sum_univ_eq_sum_range (fun n : ℕ => F ((n : ℤ) + 1) - F (n : ℤ)) C.length]
      have hcast_sub : ∀ n ∈ Finset.range C.length,
          F ((n : ℤ) + 1) - F (n : ℤ) = F ((n + 1 : ℕ) : ℤ) - F (n : ℤ) := by
        intro n _; push_cast; rfl
      rw [Finset.sum_congr rfl hcast_sub]
      exact Finset.sum_range_sub (fun n : ℕ => F (n : ℤ)) C.length
    have hCycL0 : cycGet C hPos (C.length : ℤ) = cycGet C hPos 0 := by
      unfold cycGet
      refine getElem_congr_idx C _ _ ?_
      rw [Int.emod_self, Int.zero_emod]
    have hsL0 : s_seq (C.length : ℤ) / P = s_seq 0 / P + ε := by
      have hp0 := hPer 0
      rw [zero_add] at hp0
      rw [hp0]
      field_simp [hP_ne]
    have hFL0 : F (C.length : ℤ) - F 0 = ε := by
      dsimp only [F]
      rw [hCycL0, hsL0]
      rcases hε with rfl | rfl
      · have hshift : θ (cycGet C hPos 0) - (s_seq 0 / P + 1) =
            (θ (cycGet C hPos 0) - s_seq 0 / P) + ((-1 : ℤ) : ℝ) := by push_cast; ring
        rw [hshift, hCmodAddInt]
        ring
      · have hshift : θ (cycGet C hPos 0) - (s_seq 0 / P + -1) =
            (θ (cycGet C hPos 0) - s_seq 0 / P) + ((1 : ℤ) : ℝ) := by push_cast; ring
        rw [hshift, hCmodAddInt]
        ring
    rw [hCycleSum, hFL0]

  have hCycSub_bot : ∀ e ∈ cycleDirEdges C_bot, e ∈ annDirEdges K := by
    intro e he
    have heB : e ∈ annBdryEdges K := hPerm_bdry.mem_iff.mpr (List.mem_append.mpr (Or.inl he))
    unfold annBdryEdges at heB
    exact (List.mem_filter.mp heB).1
  have hCycSub_top : ∀ e ∈ cycleDirEdges C_top, e ∈ annDirEdges K := by
    intro e he
    have heB : e ∈ annBdryEdges K := hPerm_bdry.mem_iff.mpr (List.mem_append.mpr (Or.inr he))
    unfold annBdryEdges at heB
    exact (List.mem_filter.mp heB).1

  have hEval_bot : ((cycleDirEdges C_bot).map f).sum = ε_bot :=
    hCycleEval C_bot hPos_bot β_bot s_bot ε_bot μ_bot
      hCycSub_bot hε_bot hPer_bot hCal_bot hInj_bot hμ_all_le_bot hMod_bot hTrack_bot
  have hEval_top : ((cycleDirEdges C_top).map f).sum = ε_top :=
    hCycleEval C_top hPos_top β_top s_top ε_top μ_top
      hCycSub_top hε_top hPer_top hCal_top hInj_top hμ_all_le_top hMod_top hTrack_top

  linarith [hBdrySumCancel, hEval_bot, hEval_top]

