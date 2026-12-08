import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part01
import Submission.ConwayDiagram.SharedPL.Part92
import Submission.ConwayDiagram.OneHandle.Part39

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem loop_disk_concordance_wide_slab_assembly (_hTK : PAOrientedToolkitProp)
    (hLat : pcut_GlobalPALatticeSpec)
    (hRestr : ∀ (X Y : Set R3) (cells_X : List PolyCell3) (F : R3 → R3),
      IsPolyCellPartition X cells_X → X ⊆ Y →
      IsPiecewiseAffineMapOn Y F → IsPiecewiseAffineMapOn X F)
    (hBandConc : ∀ (η_rim : ℝ) (α_rim : R3 → R3),
      η_rim ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      IsPiecewiseAffineMapOn (cubeRimShell η_rim) α_rim →
      Set.InjOn α_rim (cubeRimShell η_rim) →
      Set.MapsTo α_rim cubeRim cylStrip116 →
      ¬ IsNullhomotopicLoopIn cylStrip116 (cubeRimLoop α_rim) →
      ∃ (ε₀ ε₂ : ℝ) (Ψ_frame Ψ_frame_inv : R3 → R3),
        (ε₀ = 1 ∨ ε₀ = -1) ∧
        (ε₂ = 1 ∨ ε₂ = -1) ∧
        IsPLHomeoOn cubeFrame316 cubeFrame316 Ψ_frame Ψ_frame_inv ∧
        IsPiecewiseAffineMapOn (cubeFrame316 ∩ cubeBox532) Ψ_frame ∧
        (∀ w ∈ cubeFrame316, max (|w 0|) (|w 1|) = 1 → Ψ_frame w = w) ∧
        (∀ w ∈ cubeFrame316, |w 2| = 3 / 16 → Ψ_frame w = w) ∧
        (∀ w ∈ cubeFrame316,
          max (|(Ψ_frame w) 0|) (|(Ψ_frame w) 1|) = 1 / 2 ↔ max (|w 0|) (|w 1|) = 1 / 2) ∧
        (∀ w ∈ cubeFrame316,
          max (|(Ψ_frame w) 0|) (|(Ψ_frame w) 1|) = 1 ↔ max (|w 0|) (|w 1|) = 1) ∧
        (∀ w ∈ cubeFrame316, max (|w 0|) (|w 1|) = 1 / 2 → |w 2| ≤ 5 / 32 →
          Ψ_frame w =
            let q := α_rim (BraidClosure.mkR3 (ε₀ * 2 * w 0) (2 * w 1) (ε₂ * (32 / 5) * w 2))
            BraidClosure.mkR3 (q 0 / 2) (q 1 / 2) (q 2)))
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h_tilde h_tilde_inv : R3 → R3)
    (m : ℕ) (hm : 1 ≤ m)
    (B_m B_m1 : Set R3) (cells_Wm : List PolyCell3)
    (α_m α_m1 β_sh β_sh_inv : R3 → R3)
    (Pi_m : R3 → ℝ × ℝ) (cj : ℝ)
    (M_slice O_B_core : Set R3) (E_Δ : R3 → R3)
    (hShell : IsShellCollarAndClampedPA η h_tilde h_tilde_inv m B_m B_m1 α_m α_m1
      cells_Wm β_sh β_sh_inv Pi_m) :
    let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
    let δ_x : ℝ := η / 16
    let Rm : ℝ := (4 * m : ℝ)
    let W_m : Set R3 := B_m1 \ (interior B_m ∪
      h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1|) (|x 2|) < Rm})
    let Θ := emdTroughFwd c₁ δ_x Rm cj
    let Θ_inv := emdTroughInv c₁ δ_x Rm cj
    let V_trough : Set R3 := (β_sh ∘ Θ) ''
      {w : R3 | 3 / 8 < max (|w 0|) (|w 1|) ∧ max (|w 0|) (|w 1|) < 1 ∧ |w 2| < 3 / 16}
    let ι_strip : R3 → R3 := fun z =>
      β_sh (Θ (BraidClosure.mkR3 (z 0 / 2) (z 1 / 2) (z 2)))
    M_slice ⊆ interior W_m →
    (∀ z ∈ M_slice, 0 ≤ (Pi_m z).1 ∧ |(Pi_m z).2 - cj| < 5 / 8) →
    (∀ w ∈ cubeFrame316, 1 / 2 < max (|w 0|) (|w 1|) → β_sh (Θ w) ∉ M_slice) →
    (∀ z ∈ W_m, 0 ≤ (Pi_m z).1 → |(Pi_m z).2 - cj| < 5 / 8 →
      z ∈ h_tilde '' {u : R3 | |u 0| ≤ c₁ ∧
        Rm - 1 / 16 ≤ u 1 ∧ u 1 ≤ Rm + 17 / 4 ∧ |u 2 - cj| < 7 / 8}) →
    (∀ i : Fin 3, IsGlobalPA (fun w => Θ w i) ∧ IsGlobalPA (fun x => Θ_inv x i)) →
    (∀ w : R3, Θ_inv (Θ w) = w) →
    (∀ x : R3, Θ (Θ_inv x) = x) →
    Set.MapsTo Θ_inv (eastMeridSlabDom c₁ Rm cj (5 / 32)) cubeBox532 →
    (∀ w : R3, 3 / 8 ≤ max (|w 0|) (|w 1|) → max (|w 0|) (|w 1|) ≤ 1 → |w 2| ≤ 3 / 16 →
      Θ w ∈ shellCollarInnerDom c₁ δ_x Rm ∧
      max (|(Θ w) 1|) (|(Θ w) 2|) = (Θ w) 1 ∧
      (max (|w 0|) (|w 1|) = 1 ↔
        (|(Θ w) 0| = c₁ ∨ (Θ w) 1 = Rm ∨ (Θ w) 1 = Rm + 4))) →
    (∀ x ∈ eastMeridSlabDom c₁ Rm cj (5 / 32),
      (|x 0| = c₁ → |(Θ_inv x) 0| = 1) ∧
      (x 1 = Rm → (Θ_inv x) 1 = -1) ∧
      (x 1 = Rm + 4 → (Θ_inv x) 1 = 1)) →
    IsOpen V_trough →
    O_B_core ⊆ V_trough →
    O_B_core ∩ (M_slice \ interior M_slice) = ι_strip '' cylStrip116 →
    IsPiecewiseAffineMapOn (closedCube3 1) E_Δ →
    Set.InjOn E_Δ (closedCube3 1) →
    E_Δ '' closedCube3 1 ⊆ M_slice →
    (∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 →
      E_Δ x ∈ O_B_core ∩ (M_slice \ interior M_slice)) →
    ¬ IsNullhomotopicLoopIn (O_B_core ∩ (M_slice \ interior M_slice)) (cubeRimLoop E_Δ) →
    ∃ G_wide : R3 → R3,
      IsEastMeridionalWideSlab η h_tilde m W_m α_m α_m1 cj G_wide :=
by
  classical
  intro c₁ δ_x Rm W_m Θ Θ_inv V_trough ι_strip
  intro hSub_intW hSlice_Pi hOut_frame hEast_conf hGPA_Θ hLeft_Θ hRight_Θ hMaps_Θinv
    hTrough_in hSlab_bdry hOpen_Vtrough hOB_sub_V hStrip_eq hPA_E hInj_E hSub_E hRim_OB hRim_ess

  have hc₁_def : c₁ = 1 - (3 / 4 : ℝ) * η := rfl
  have hδx_def : δ_x = η / 16 := rfl
  have hRm_def : Rm = (4 * m : ℝ) := rfl
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2
  have hc₁_pos : 0 < c₁ := by rw [hc₁_def]; linarith
  have hδx_pos : 0 < δ_x := by rw [hδx_def]; linarith
  have hm_r : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hRm_ge4 : (4 : ℝ) ≤ Rm := by rw [hRm_def]; linarith

  let C_sh : Set R3 := shellCollarDom c₁ δ_x Rm
  let C_in : Set R3 := shellCollarInnerDom c₁ δ_x Rm
  obtain ⟨_, _, _, _, _, hPL_sh, _, hSub_Csh_Wm, _, _, _,
    hβ_end, hβ_in, hβ_out, hβ_bdry_iff, _, _, hPi_Cin, _⟩ := hShell

  have hSub_Cin_Csh : C_in ⊆ C_sh := by
    intro x ⟨hx_dom, hx_col⟩
    refine ⟨hx_dom, ?_⟩
    rcases hx_col with h0 | h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))

  have hR3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i
    fin_cases i <;> assumption

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hCont_maxXY : Continuous (fun x : R3 => max (|x 0|) (|x 1|)) :=
    (hCont_coord 0).abs.max (hCont_coord 1).abs

  have hCont_mkR3 : ∀ {f₀ f₁ f₂ : R3 → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun x : R3 => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
    intro f₀ f₁ f₂ h0 h1 h2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp <;> assumption

  have hInnerMk : ∀ (d₀ d₁ d₂ : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 d₀ d₁ d₂) x = d₀ * x 0 + d₁ * x 1 + d₂ * x 2 := by
    intro d₀ d₁ d₂ x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change x 0 * d₀ + x 1 * d₁ + x 2 * d₂ = d₀ * x 0 + d₁ * x 1 + d₂ * x 2
    ring

  have hGPA_coord : ∀ i : Fin 3, IsGlobalPA (fun x : R3 => x i) := by
    intro i
    fin_cases i
    · change IsGlobalPA (fun x : R3 => x 0)
      simpa only [hInnerMk, one_mul, zero_mul, add_zero, zero_add] using
        hLat.1 (BraidClosure.mkR3 1 0 0) 0
    · change IsGlobalPA (fun x : R3 => x 1)
      simpa only [hInnerMk, one_mul, zero_mul, add_zero, zero_add] using
        hLat.1 (BraidClosure.mkR3 0 1 0) 0
    · change IsGlobalPA (fun x : R3 => x 2)
      simpa only [hInnerMk, one_mul, zero_mul, add_zero, zero_add] using
        hLat.1 (BraidClosure.mkR3 0 0 1) 0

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

  have hPA_congr : ∀ {X : Set R3} {f g : R3 → R3},
      Set.EqOn g f X → IsPiecewiseAffineMapOn X f → IsPiecewiseAffineMapOn X g := by
    intro X f g hEq ⟨hCont, cells, hPart, hAff⟩
    refine ⟨hCont.congr hEq, cells, hPart, fun H hH => ?_⟩
    obtain ⟨A, hA⟩ := hAff H hH
    refine ⟨A, (hEq.mono ?_).trans hA⟩
    intro x hx
    rw [hPart.2.2]
    exact ⟨H, hH, hx⟩

  have hBoxCellSet : ∀ a b : R3, polyCellSet (boxPolyCell a b) = closedBox3 a b := by
    intro a b
    ext x
    simp only [polyCellSet, boxPolyCell, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, closedBox3, Set.mem_ofPred_eq, hInnerMk]
    constructor
    · rintro ⟨h0b, h0a, h1b, h1a, h2b, h2a⟩ i
      fin_cases i <;> dsimp <;> constructor <;> linarith
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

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

  have hSingleBoxPart : ∀ a b : R3, (∀ i : Fin 3, a i < b i) →
      IsPolyCellPartition (closedBox3 a b) [boxPolyCell a b] := by
    intro a b hab
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_singleton.mp hH with rfl
      rw [hBoxCellSet, (hIntBox a b hab).1]
      exact (hIntBox a b hab).2
    · intro i j hij
      have hi_lt : i.val < 1 := i.isLt
      have hj_lt : j.val < 1 := j.isLt
      exact False.elim (hij (Fin.ext (by omega)))
    · ext x
      simp [hBoxCellSet]

  have hPA_rimShell : ∀ η_rim ∈ Set.Ioo (0 : ℝ) (1 / 2),
      IsPiecewiseAffineMapOn (cubeRimShell η_rim) E_Δ := by
    intro η_rim ⟨hηr_pos, hηr_lt⟩
    let c : ℝ := 1 - η_rim
    have hc_gt : 1 / 2 < c := by dsimp [c]; linarith
    have hc_lt : c < 1 := by dsimp [c]; linarith
    let a_E : R3 := BraidClosure.mkR3 c (-1) (-1)
    let b_E : R3 := BraidClosure.mkR3 1 1 1
    let a_W : R3 := BraidClosure.mkR3 (-1) (-1) (-1)
    let b_W : R3 := BraidClosure.mkR3 (-c) 1 1
    let a_N : R3 := BraidClosure.mkR3 (-c) c (-1)
    let b_N : R3 := BraidClosure.mkR3 c 1 1
    let a_S : R3 := BraidClosure.mkR3 (-c) (-1) (-1)
    let b_S : R3 := BraidClosure.mkR3 c (-c) 1
    let R_E : Set R3 := closedBox3 a_E b_E
    let R_W : Set R3 := closedBox3 a_W b_W
    let R_N : Set R3 := closedBox3 a_N b_N
    let R_S : Set R3 := closedBox3 a_S b_S
    have hLt_E : ∀ i : Fin 3, a_E i < b_E i := by
      intro i; fin_cases i <;> simp [a_E, b_E, BraidClosure.mkR3] <;> linarith
    have hLt_W : ∀ i : Fin 3, a_W i < b_W i := by
      intro i; fin_cases i <;> simp [a_W, b_W, BraidClosure.mkR3] <;> linarith
    have hLt_N : ∀ i : Fin 3, a_N i < b_N i := by
      intro i; fin_cases i <;> simp [a_N, b_N, BraidClosure.mkR3] <;> linarith
    have hLt_S : ∀ i : Fin 3, a_S i < b_S i := by
      intro i; fin_cases i <;> simp [a_S, b_S, BraidClosure.mkR3] <;> linarith
    have hBox_sub_cube1 : ∀ {a b : R3},
        (∀ i : Fin 3, -1 ≤ a i ∧ b i ≤ 1) → closedBox3 a b ⊆ closedCube3 1 := by
      intro a b hab x hx i
      exact abs_le.mpr ⟨le_trans (hab i).1 (hx i).1, le_trans (hx i).2 (hab i).2⟩
    have hSub_E1 : R_E ⊆ closedCube3 1 := hBox_sub_cube1 (fun i => by
      fin_cases i <;> simp [a_E, b_E, BraidClosure.mkR3] <;> linarith)
    have hSub_W1 : R_W ⊆ closedCube3 1 := hBox_sub_cube1 (fun i => by
      fin_cases i <;> simp [a_W, b_W, BraidClosure.mkR3] <;> linarith)
    have hSub_N1 : R_N ⊆ closedCube3 1 := hBox_sub_cube1 (fun i => by
      fin_cases i <;> simp [a_N, b_N, BraidClosure.mkR3] <;> linarith)
    have hSub_S1 : R_S ⊆ closedCube3 1 := hBox_sub_cube1 (fun i => by
      fin_cases i <;> simp [a_S, b_S, BraidClosure.mkR3] <;> linarith)
    have hPA_RE : IsPiecewiseAffineMapOn R_E E_Δ :=
      hRestr R_E (closedCube3 1) [boxPolyCell a_E b_E] E_Δ (hSingleBoxPart _ _ hLt_E) hSub_E1 hPA_E
    have hPA_RW : IsPiecewiseAffineMapOn R_W E_Δ :=
      hRestr R_W (closedCube3 1) [boxPolyCell a_W b_W] E_Δ (hSingleBoxPart _ _ hLt_W) hSub_W1 hPA_E
    have hPA_RN : IsPiecewiseAffineMapOn R_N E_Δ :=
      hRestr R_N (closedCube3 1) [boxPolyCell a_N b_N] E_Δ (hSingleBoxPart _ _ hLt_N) hSub_N1 hPA_E
    have hPA_RS : IsPiecewiseAffineMapOn R_S E_Δ :=
      hRestr R_S (closedCube3 1) [boxPolyCell a_S b_S] E_Δ (hSingleBoxPart _ _ hLt_S) hSub_S1 hPA_E
    have hDisj_EW : Disjoint (interior R_E) (interior R_W) := by
      rw [(hIntBox a_W b_W hLt_W).1, Set.disjoint_left]
      intro x hxE hxW
      have h1 : c ≤ x 0 := ((interior_subset hxE) 0).1
      have h2 : x 0 < -c := (hxW 0).2
      linarith
    have hDisj_EWN : Disjoint (interior (R_E ∪ R_W)) (interior R_N) := by
      rw [(hIntBox a_N b_N hLt_N).1, Set.disjoint_left]
      intro x hxEW hxN
      have hN0 := hxN 0
      change -c < x 0 ∧ x 0 < c at hN0
      rcases interior_subset hxEW with hE | hW
      · have : c ≤ x 0 := (hE 0).1; linarith
      · have : x 0 ≤ -c := (hW 0).2; linarith
    have hDisj_EWNS : Disjoint (interior ((R_E ∪ R_W) ∪ R_N)) (interior R_S) := by
      rw [(hIntBox a_S b_S hLt_S).1, Set.disjoint_left]
      intro x hxEWN hxS
      have hS0 := hxS 0
      have hS1 := hxS 1
      change -c < x 0 ∧ x 0 < c at hS0
      change -1 < x 1 ∧ x 1 < -c at hS1
      rcases interior_subset hxEWN with (hE | hW) | hN
      · have : c ≤ x 0 := (hE 0).1; linarith
      · have : x 0 ≤ -c := (hW 0).2; linarith
      · have : c ≤ x 1 := (hN 1).1; linarith
    have hCl_E : IsClosed R_E := hClosedBox a_E b_E
    have hCl_W : IsClosed R_W := hClosedBox a_W b_W
    have hCl_N : IsClosed R_N := hClosedBox a_N b_N
    have hCl_S : IsClosed R_S := hClosedBox a_S b_S
    have hPA_EW := _hTK.2.1 R_E R_W E_Δ E_Δ E_Δ hCl_E hCl_W hDisj_EW hPA_RE hPA_RW
      (Set.eqOn_refl E_Δ _) (Set.eqOn_refl E_Δ _)
    have hPA_EWN := _hTK.2.1 (R_E ∪ R_W) R_N E_Δ E_Δ E_Δ (hCl_E.union hCl_W) hCl_N hDisj_EWN
      hPA_EW hPA_RN (Set.eqOn_refl E_Δ _) (Set.eqOn_refl E_Δ _)
    have hPA_EWNS := _hTK.2.1 ((R_E ∪ R_W) ∪ R_N) R_S E_Δ E_Δ E_Δ
      ((hCl_E.union hCl_W).union hCl_N) hCl_S hDisj_EWNS hPA_EWN hPA_RS
      (Set.eqOn_refl E_Δ _) (Set.eqOn_refl E_Δ _)
    have hShell_eq : cubeRimShell η_rim = ((R_E ∪ R_W) ∪ R_N) ∪ R_S := by
      ext x
      constructor
      · rintro ⟨hx_cube, hx_max⟩
        change c ≤ max (|x 0|) (|x 1|) at hx_max
        rcases abs_le.mp (hx_cube 0) with ⟨h0a, h0b⟩
        rcases abs_le.mp (hx_cube 1) with ⟨h1a, h1b⟩
        rcases abs_le.mp (hx_cube 2) with ⟨h2a, h2b⟩
        by_cases hc0 : c ≤ |x 0|
        · rcases le_abs.mp hc0 with hp0 | hn0
          · left; left; left
            intro i; fin_cases i <;> simp [a_E, b_E, BraidClosure.mkR3] <;>
              exact ⟨by linarith, by linarith⟩
          · left; left; right
            intro i; fin_cases i <;> simp [a_W, b_W, BraidClosure.mkR3] <;>
              exact ⟨by linarith, by linarith⟩
        · rcases abs_lt.mp (lt_of_not_ge hc0) with ⟨hx0_lo, hx0_hi⟩
          have hc1 : c ≤ |x 1| := (le_max_iff.mp hx_max).resolve_left hc0
          rcases le_abs.mp hc1 with hp1 | hn1
          · left; right
            intro i; fin_cases i <;> simp [a_N, b_N, BraidClosure.mkR3] <;>
              exact ⟨by linarith, by linarith⟩
          · right
            intro i; fin_cases i <;> simp [a_S, b_S, BraidClosure.mkR3] <;>
              exact ⟨by linarith, by linarith⟩
      · rintro (((hx | hx) | hx) | hx)
        · refine ⟨hSub_E1 hx, ?_⟩
          have h0 : c ≤ x 0 := (hx 0).1
          exact le_trans (by linarith [le_abs_self (x 0)]) (le_max_left _ _)
        · refine ⟨hSub_W1 hx, ?_⟩
          have h0 : x 0 ≤ -c := (hx 0).2
          exact le_trans (by linarith [neg_le_abs (x 0)]) (le_max_left _ _)
        · refine ⟨hSub_N1 hx, ?_⟩
          have h1 : c ≤ x 1 := (hx 1).1
          exact le_trans (by linarith [le_abs_self (x 1)]) (le_max_right _ _)
        · refine ⟨hSub_S1 hx, ?_⟩
          have h1 : x 1 ≤ -c := (hx 1).2
          exact le_trans (by linarith [neg_le_abs (x 1)]) (le_max_right _ _)
    rwa [hShell_eq]

  have hClosed_cube1 : IsClosed (closedCube3 1) := by
    have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const

  have hComp_cube1 : IsCompact (closedCube3 1) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosed_cube1 ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    simpa only [mul_one] using hNorm_le_two_sup x 1 (by norm_num) hx

  let K_bad : Set R3 := closedCube3 1 ∩ E_Δ ⁻¹' (V_troughᶜ)
  have hClosed_Kbad : IsClosed K_bad :=
    hPA_E.1.preimage_isClosed_of_isClosed hClosed_cube1 hOpen_Vtrough.isClosed_compl
  have hComp_Kbad : IsCompact K_bad :=
    IsCompact.of_isClosed_subset hComp_cube1 hClosed_Kbad Set.inter_subset_left

  have hExists_ηrim : ∃ η_rim ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∀ u ∈ cubeRimShell η_rim, E_Δ u ∈ V_trough := by
    by_cases hne : K_bad.Nonempty
    · obtain ⟨x_max, hx_max, hMax⟩ := hComp_Kbad.exists_isMaxOn hne hCont_maxXY.continuousOn
      have hMax' : ∀ x ∈ K_bad, max (|x 0|) (|x 1|) ≤ max (|x_max 0|) (|x_max 1|) :=
        isMaxOn_iff.mp hMax
      let m_max : ℝ := max (|x_max 0|) (|x_max 1|)
      have hm_le1 : m_max ≤ 1 := max_le (hx_max.1 0) (hx_max.1 1)
      have hm_ne1 : m_max ≠ 1 := by
        intro hm1
        exact hx_max.2 (hOB_sub_V (hRim_OB x_max hx_max.1 hm1).1)
      have hm_lt1 : m_max < 1 := lt_of_le_of_ne hm_le1 hm_ne1
      let η_rim : ℝ := min (1 / 4) ((1 - m_max) / 2)
      refine ⟨η_rim, ⟨lt_min (by norm_num) (by linarith),
        lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩, ?_⟩
      intro u hu
      by_contra hnu
      have hu_bad : u ∈ K_bad := ⟨hu.1, hnu⟩
      have h1 : max (|u 0|) (|u 1|) ≤ m_max := hMax' u hu_bad
      have h2 : η_rim ≤ (1 - m_max) / 2 := min_le_right _ _
      have h3 : 1 - η_rim ≤ max (|u 0|) (|u 1|) := hu.2
      linarith
    · refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
      intro u hu
      by_contra hnu
      exact hne ⟨u, hu.1, hnu⟩

  obtain ⟨η_rim, hη_rim, hRim_in_V⟩ := hExists_ηrim

  let scaleXY2 : R3 → R3 := fun q => BraidClosure.mkR3 (2 * q 0) (2 * q 1) (q 2)
  let halfXY : R3 → R3 := fun z => BraidClosure.mkR3 (z 0 / 2) (z 1 / 2) (z 2)
  let α_rim : R3 → R3 := fun u => scaleXY2 (Θ_inv (β_sh_inv (E_Δ u)))

  have hHalfScale : ∀ q : R3, halfXY (scaleXY2 q) = q := by
    intro q
    apply hR3_ext <;> dsimp [halfXY, scaleXY2, BraidClosure.mkR3] <;> ring

  have hScaleHalf : ∀ z : R3, scaleXY2 (halfXY z) = z := by
    intro z
    apply hR3_ext <;> dsimp [halfXY, scaleXY2, BraidClosure.mkR3] <;> ring

  have hRimCsh : ∀ u ∈ cubeRimShell η_rim,
      E_Δ u ∈ β_sh '' C_sh ∧ β_sh_inv (E_Δ u) ∈ C_sh := by
    intro u hu
    rcases hRim_in_V u hu with ⟨w, ⟨hw1, hw2, hw3⟩, hw_eq⟩
    have hΘw_Csh : Θ w ∈ C_sh :=
      hSub_Cin_Csh (hTrough_in w (by linarith) (by linarith) (by linarith)).1
    have hEu_img : E_Δ u ∈ β_sh '' C_sh := ⟨Θ w, hΘw_Csh, hw_eq⟩
    exact ⟨hEu_img, hPL_sh.2.2.2.1 hEu_img⟩

  have hRim_recover : ∀ u ∈ cubeRimShell η_rim, ι_strip (α_rim u) = E_Δ u := by
    intro u hu
    change β_sh (Θ (halfXY (scaleXY2 (Θ_inv (β_sh_inv (E_Δ u)))))) = E_Δ u
    rw [hHalfScale, hRight_Θ, hPL_sh.2.2.2.2.2 _ (hRimCsh u hu).1]

  obtain ⟨_, cells_Csh, hPart_Csh, _⟩ := hPL_sh.1
  have hPA_scaleΘinv : IsPiecewiseAffineMapOn C_sh (fun x => scaleXY2 (Θ_inv x)) :=
    hLat.2.2.2 C_sh cells_Csh _ _ _ hPart_Csh
      (hLat.2.1 2 _ (hGPA_Θ 0).2) (hLat.2.1 2 _ (hGPA_Θ 1).2) (hGPA_Θ 2).2
  have hPA_βinvE : IsPiecewiseAffineMapOn (cubeRimShell η_rim) (fun u => β_sh_inv (E_Δ u)) :=
    _hTK.1 (cubeRimShell η_rim) (β_sh '' C_sh) E_Δ β_sh_inv
      (hPA_rimShell η_rim hη_rim) (fun u hu => (hRimCsh u hu).1) hPL_sh.2.1
  have hPA_αrim : IsPiecewiseAffineMapOn (cubeRimShell η_rim) α_rim :=
    _hTK.1 (cubeRimShell η_rim) C_sh (fun u => β_sh_inv (E_Δ u)) (fun x => scaleXY2 (Θ_inv x))
      hPA_βinvE (fun u hu => (hRimCsh u hu).2) hPA_scaleΘinv

  have hInj_αrim : Set.InjOn α_rim (cubeRimShell η_rim) := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have hEqE : E_Δ u₁ = E_Δ u₂ := by
      rw [← hRim_recover u₁ hu₁, ← hRim_recover u₂ hu₂, hEq]
    exact hInj_E hu₁.1 hu₂.1 hEqE

  have hHalf_strip_Csh : ∀ z ∈ cylStrip116, Θ (halfXY z) ∈ C_sh := by
    intro z ⟨hz1, hz2⟩
    have hw0 : |(halfXY z) 0| = (1 / 2 : ℝ) * |z 0| := by
      change |z 0 / 2| = (1 / 2 : ℝ) * |z 0|
      rw [div_eq_inv_mul, abs_mul]; norm_num
    have hw1 : |(halfXY z) 1| = (1 / 2 : ℝ) * |z 1| := by
      change |z 1 / 2| = (1 / 2 : ℝ) * |z 1|
      rw [div_eq_inv_mul, abs_mul]; norm_num
    have hmax_w : max (|(halfXY z) 0|) (|(halfXY z) 1|) = 1 / 2 := by
      rw [hw0, hw1, ← mul_max_of_nonneg (|z 0|) (|z 1|) (by norm_num : (0 : ℝ) ≤ 1 / 2), hz1, mul_one]
    have hw2 : |(halfXY z) 2| ≤ 3 / 16 := by
      change |z 2| ≤ 3 / 16; linarith
    exact hSub_Cin_Csh (hTrough_in (halfXY z) (by linarith) (by linarith) hw2).1

  have hMaps_αrim : Set.MapsTo α_rim cubeRim cylStrip116 := by
    intro u hu
    have hEu_mem : E_Δ u ∈ ι_strip '' cylStrip116 := hStrip_eq ▸ hRim_OB u hu.1 hu.2
    rcases hEu_mem with ⟨z, hz, hz_eq⟩
    have hΘ_mem : Θ (halfXY z) ∈ C_sh := hHalf_strip_Csh z hz
    change scaleXY2 (Θ_inv (β_sh_inv (E_Δ u))) ∈ cylStrip116
    rw [← hz_eq]
    change scaleXY2 (Θ_inv (β_sh_inv (β_sh (Θ (halfXY z))))) ∈ cylStrip116
    rw [hPL_sh.2.2.2.2.1 _ hΘ_mem, hLeft_Θ, hScaleHalf]
    exact hz

  have hSqPerim1 : ∀ s : ℝ, max (|(sqPerimParam 1 s).1|) (|(sqPerimParam 1 s).2|) = 1 := by
    intro s
    have hr_not : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    dsimp only [sqPerimParam]
    rw [if_neg hr_not]
    let u : ℝ := s - 8 * 1 * (Int.floor (s / (8 * 1)) : ℝ)
    have hu_lo : 0 ≤ u := by
      have := Int.floor_le (s / (8 * 1))
      dsimp [u]; linarith
    have hu_hi : u < 8 := by
      have := Int.lt_floor_add_one (s / (8 * 1))
      dsimp [u]; linarith
    change max (|(if u < 2 * 1 then ((1 : ℝ), -1 + u)
      else if u < 4 * 1 then (3 * 1 - u, 1)
      else if u < 6 * 1 then (-1, 5 * 1 - u)
      else (-7 * 1 + u, -1)).1|)
      (|(if u < 2 * 1 then ((1 : ℝ), -1 + u)
      else if u < 4 * 1 then (3 * 1 - u, 1)
      else if u < 6 * 1 then (-1, 5 * 1 - u)
      else (-7 * 1 + u, -1)).2|) = 1
    split_ifs with h2 h4 h6
    · dsimp; rw [abs_of_pos (by norm_num : (0 : ℝ) < 1)]
      exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
    · dsimp; rw [abs_of_pos (by norm_num : (0 : ℝ) < 1)]
      exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
    · dsimp
      have h1 : |(-1 : ℝ)| = 1 := by norm_num
      rw [h1]
      exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
    · dsimp
      have h1 : |(-1 : ℝ)| = 1 := by norm_num
      rw [h1]
      exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)

  have hLoop_recover : ∀ t : ℝ, ι_strip (cubeRimLoop α_rim t) = cubeRimLoop E_Δ t := by
    intro t
    let p := sqPerimParam 1 (8 * t)
    let pt := BraidClosure.mkR3 p.1 p.2 0
    have hm_pt : max (|pt 0|) (|pt 1|) = 1 := hSqPerim1 (8 * t)
    have hpt_shell : pt ∈ cubeRimShell η_rim := by
      refine ⟨fun i => ?_, by rw [hm_pt]; linarith [hη_rim.1]⟩
      fin_cases i
      · exact le_trans (le_max_left _ _) (le_of_eq hm_pt)
      · exact le_trans (le_max_right _ _) (le_of_eq hm_pt)
      · simp [pt, BraidClosure.mkR3]
    exact hRim_recover pt hpt_shell

  have hCont_Θ : Continuous Θ := by
    have hΘ_eq : Θ = fun w => BraidClosure.mkR3 (Θ w 0) (Θ w 1) (Θ w 2) := by
      funext w; exact hR3_ext rfl rfl rfl
    rw [hΘ_eq]
    exact hCont_mkR3 (hGPA_Θ 0).1.1 (hGPA_Θ 1).1.1 (hGPA_Θ 2).1.1

  have hCont_halfXY : Continuous halfXY :=
    hCont_mkR3 ((hCont_coord 0).div_const 2) ((hCont_coord 1).div_const 2) (hCont_coord 2)

  have hCont_ι : ContinuousOn ι_strip cylStrip116 :=
    hPL_sh.1.1.comp (hCont_Θ.comp hCont_halfXY).continuousOn hHalf_strip_Csh

  have hEss_αrim : ¬ IsNullhomotopicLoopIn cylStrip116 (cubeRimLoop α_rim) := by
    rintro ⟨H_cyl, hCont_H, hMem_H, hEnd_H, hPer_H⟩
    apply hRim_ess
    refine ⟨fun p => ι_strip (H_cyl p),
      hCont_ι.comp hCont_H (fun p hp => hMem_H p.1 hp.1 p.2 hp.2), ?_, ?_, ?_⟩
    · intro s hs t ht
      rw [hStrip_eq]
      exact ⟨H_cyl (s, t), hMem_H s hs t ht, rfl⟩
    · intro t ht
      refine ⟨?_, ?_⟩
      · change ι_strip (H_cyl (0, t)) = cubeRimLoop E_Δ t
        rw [(hEnd_H t ht).1, hLoop_recover]
      · change ι_strip (H_cyl (1, t)) = cubeRimLoop E_Δ 0
        rw [(hEnd_H t ht).2, hLoop_recover]
    · intro s hs
      change ι_strip (H_cyl (s, 0)) = ι_strip (H_cyl (s, 1))
      rw [hPer_H s hs]

  obtain ⟨ε₀, ε₂, Ψ_frame, Ψ_frame_inv, hε₀, hε₂, hPL_Ψframe, hPA_Ψframe532,
    hΨ_outer, _, hΨ_iff_half, hΨ_iff_one, hΨ_waist⟩ :=
    hBandConc η_rim α_rim hη_rim hPA_αrim hInj_αrim hMaps_αrim hEss_αrim

  let scaleIn : R3 → R3 := fun w =>
    BraidClosure.mkR3 (ε₀ * 2 * w 0) (2 * w 1) (ε₂ * (32 / 5) * w 2)
  let X_out : Set R3 := cubeFrame316 ∩ cubeBox532
  let a_in : R3 := BraidClosure.mkR3 (-(1 / 2)) (-(1 / 2)) (-(5 / 32))
  let b_in : R3 := BraidClosure.mkR3 (1 / 2) (1 / 2) (5 / 32)
  let X_in : Set R3 := closedBox3 a_in b_in
  let H_wide : R3 → R3 := fun w =>
    if 1 / 2 ≤ max (|w 0|) (|w 1|) then β_sh (Θ (Ψ_frame w))
    else E_Δ (scaleIn w)
  let G_wide : R3 → R3 := fun x => H_wide (Θ_inv x)
  let S_wide : Set R3 := eastMeridSlabDom c₁ Rm cj (5 / 32)

  have hScaleIn_abs0 : ∀ w : R3, |(scaleIn w) 0| = 2 * |w 0| := by
    intro w
    change |ε₀ * 2 * w 0| = 2 * |w 0|
    rcases hε₀ with rfl | rfl <;> rw [abs_mul] <;> norm_num

  have hScaleIn_abs1 : ∀ w : R3, |(scaleIn w) 1| = 2 * |w 1| := by
    intro w
    change |2 * w 1| = 2 * |w 1|
    rw [abs_mul]; norm_num

  have hScaleIn_abs2 : ∀ w : R3, |(scaleIn w) 2| = (32 / 5) * |w 2| := by
    intro w
    change |ε₂ * (32 / 5) * w 2| = (32 / 5) * |w 2|
    rcases hε₂ with rfl | rfl <;> rw [abs_mul] <;> norm_num

  have hScaleIn_max : ∀ w : R3,
      max (|(scaleIn w) 0|) (|(scaleIn w) 1|) = 2 * max (|w 0|) (|w 1|) := by
    intro w
    rw [hScaleIn_abs0, hScaleIn_abs1]
    exact (mul_max_of_nonneg (|w 0|) (|w 1|) (by norm_num : (0 : ℝ) ≤ 2)).symm

  have hXin_iff : ∀ w : R3, w ∈ X_in ↔ max (|w 0|) (|w 1|) ≤ 1 / 2 ∧ |w 2| ≤ 5 / 32 := by
    intro w
    constructor
    · intro hw
      have h0 := hw 0; have h1 := hw 1; have h2 := hw 2
      change -(1 / 2) ≤ w 0 ∧ w 0 ≤ 1 / 2 at h0
      change -(1 / 2) ≤ w 1 ∧ w 1 ≤ 1 / 2 at h1
      change -(5 / 32) ≤ w 2 ∧ w 2 ≤ 5 / 32 at h2
      exact ⟨max_le (abs_le.mpr h0) (abs_le.mpr h1), abs_le.mpr h2⟩
    · rintro ⟨hm, h2⟩ i
      fin_cases i
      · exact abs_le.mp (le_trans (le_max_left _ _) hm)
      · exact abs_le.mp (le_trans (le_max_right _ _) hm)
      · exact abs_le.mp h2

  have hMaps_scaleIn : Set.MapsTo scaleIn X_in (closedCube3 1) := by
    intro w hw
    obtain ⟨hm, hw2⟩ := (hXin_iff w).mp hw
    intro i
    fin_cases i
    · change |(scaleIn w) 0| ≤ 1
      rw [hScaleIn_abs0]; linarith [le_trans (le_max_left _ _) hm]
    · change |(scaleIn w) 1| ≤ 1
      rw [hScaleIn_abs1]; linarith [le_trans (le_max_right _ _) hm]
    · change |(scaleIn w) 2| ≤ 1
      rw [hScaleIn_abs2]; linarith

  have hUnion_box532 : X_out ∪ X_in = cubeBox532 := by
    ext w
    constructor
    · rintro (hw | hw)
      · exact hw.2
      · obtain ⟨hm, hw2⟩ := (hXin_iff w).mp hw
        exact ⟨by linarith, hw2⟩
    · rintro ⟨hm1, hw2⟩
      rcases le_total (1 / 2) (max (|w 0|) (|w 1|)) with hge | hle
      · exact Or.inl ⟨⟨hge, hm1, by linarith⟩, ⟨hm1, hw2⟩⟩
      · exact Or.inr ((hXin_iff w).mpr ⟨hle, hw2⟩)

  have hEq_H_out : Set.EqOn H_wide (fun w => β_sh (Θ (Ψ_frame w))) X_out := by
    intro w hw
    dsimp [H_wide]
    exact if_pos hw.1.1

  have hEq_H_in : Set.EqOn H_wide (fun w => E_Δ (scaleIn w)) X_in := by
    intro w hw
    obtain ⟨hm, hw2⟩ := (hXin_iff w).mp hw
    dsimp [H_wide]
    split_ifs with hge
    · have hm_eq : max (|w 0|) (|w 1|) = 1 / 2 := le_antisymm hm hge
      have hw_frame : w ∈ cubeFrame316 := ⟨hge, by linarith, by linarith⟩
      have hsw_shell : scaleIn w ∈ cubeRimShell η_rim :=
        ⟨hMaps_scaleIn hw, by rw [hScaleIn_max, hm_eq]; linarith [hη_rim.1]⟩
      rw [hΨ_waist w hw_frame hm_eq hw2]
      exact hRim_recover (scaleIn w) hsw_shell
    · rfl

  have hClosed_Xout : IsClosed X_out := by
    have hCl_fr : IsClosed cubeFrame316 :=
      (isClosed_le continuous_const hCont_maxXY).inter
        ((isClosed_le hCont_maxXY continuous_const).inter
          (isClosed_le (hCont_coord 2).abs continuous_const))
    have hCl_b532 : IsClosed cubeBox532 :=
      (isClosed_le hCont_maxXY continuous_const).inter
        (isClosed_le (hCont_coord 2).abs continuous_const)
    exact hCl_fr.inter hCl_b532

  have hClosed_Xin : IsClosed X_in := hClosedBox a_in b_in
  have hLt_in : ∀ i : Fin 3, a_in i < b_in i := by
    intro i; fin_cases i <;> simp [a_in, b_in, BraidClosure.mkR3] <;> norm_num

  have hDisj_out_in : Disjoint (interior X_out) (interior X_in) := by
    rw [(hIntBox a_in b_in hLt_in).1, Set.disjoint_left]
    intro w hw_out hw_in
    have hge : 1 / 2 ≤ max (|w 0|) (|w 1|) := (interior_subset hw_out).1.1
    have h0 := hw_in 0; have h1 := hw_in 1
    change -(1 / 2) < w 0 ∧ w 0 < 1 / 2 at h0
    change -(1 / 2) < w 1 ∧ w 1 < 1 / 2 at h1
    have hlt : max (|w 0|) (|w 1|) < 1 / 2 := max_lt (abs_lt.mpr h0) (abs_lt.mpr h1)
    linarith

  obtain ⟨_, cells_frame, hPart_frame, _⟩ := hPL_Ψframe.1
  have hPA_Θ_frame : IsPiecewiseAffineMapOn cubeFrame316 Θ :=
    hPA_congr (fun _ _ => hR3_ext rfl rfl rfl)
      (hLat.2.2.2 cubeFrame316 cells_frame _ _ _ hPart_frame
        (hGPA_Θ 0).1 (hGPA_Θ 1).1 (hGPA_Θ 2).1)
  have hMaps_Θ_frame : Set.MapsTo Θ cubeFrame316 C_sh :=
    fun w' ⟨h1, h2, h3⟩ => hSub_Cin_Csh (hTrough_in w' (by linarith) h2 h3).1
  have hPA_βΘ_frame : IsPiecewiseAffineMapOn cubeFrame316 (fun w' => β_sh (Θ w')) :=
    _hTK.1 cubeFrame316 C_sh Θ β_sh hPA_Θ_frame hMaps_Θ_frame hPL_sh.1
  have hPA_H_out : IsPiecewiseAffineMapOn X_out (fun w => β_sh (Θ (Ψ_frame w))) :=
    _hTK.1 X_out cubeFrame316 Ψ_frame (fun w' => β_sh (Θ w'))
      hPA_Ψframe532 (fun _ hw => hPL_Ψframe.2.2.1 hw.1) hPA_βΘ_frame

  have hPA_scaleIn : IsPiecewiseAffineMapOn X_in scaleIn :=
    hLat.2.2.2 X_in [boxPolyCell a_in b_in] _ _ _ (hSingleBoxPart a_in b_in hLt_in)
      (hLat.2.1 (ε₀ * 2) _ (hGPA_coord 0))
      (hLat.2.1 2 _ (hGPA_coord 1))
      (hLat.2.1 (ε₂ * (32 / 5)) _ (hGPA_coord 2))
  have hPA_H_in : IsPiecewiseAffineMapOn X_in (fun w => E_Δ (scaleIn w)) :=
    _hTK.1 X_in (closedCube3 1) scaleIn E_Δ hPA_scaleIn hMaps_scaleIn hPA_E

  have hPA_Hwide : IsPiecewiseAffineMapOn cubeBox532 H_wide := by
    rw [← hUnion_box532]
    exact _hTK.2.1 X_out X_in H_wide _ _ hClosed_Xout hClosed_Xin hDisj_out_in
      hPA_H_out hPA_H_in hEq_H_out hEq_H_in

  let a_sw : R3 := BraidClosure.mkR3 (-c₁) Rm (cj - 5 / 32)
  let b_sw : R3 := BraidClosure.mkR3 c₁ (Rm + 4) (cj + 5 / 32)
  have hLt_sw : ∀ i : Fin 3, a_sw i < b_sw i := by
    intro i; fin_cases i <;> simp [a_sw, b_sw, BraidClosure.mkR3] <;> linarith
  have hSwide_eq : S_wide = closedBox3 a_sw b_sw := by
    ext x
    constructor
    · rintro ⟨hx0, hx1a, hx1b, hx2⟩ i
      fin_cases i
      · exact abs_le.mp hx0
      · exact ⟨hx1a, hx1b⟩
      · rcases abs_le.mp hx2 with ⟨h2a, h2b⟩
        change cj - 5 / 32 ≤ x 2 ∧ x 2 ≤ cj + 5 / 32
        exact ⟨by linarith, by linarith⟩
    · intro hx
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      change -c₁ ≤ x 0 ∧ x 0 ≤ c₁ at h0
      change Rm ≤ x 1 ∧ x 1 ≤ Rm + 4 at h1
      change cj - 5 / 32 ≤ x 2 ∧ x 2 ≤ cj + 5 / 32 at h2
      exact ⟨abs_le.mpr h0, h1.1, h1.2, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hPart_Swide : IsPolyCellPartition S_wide [boxPolyCell a_sw b_sw] := by
    rw [hSwide_eq]
    exact hSingleBoxPart a_sw b_sw hLt_sw
  have hPA_Θinv : IsPiecewiseAffineMapOn S_wide Θ_inv :=
    hPA_congr (fun _ _ => hR3_ext rfl rfl rfl)
      (hLat.2.2.2 S_wide [boxPolyCell a_sw b_sw] _ _ _ hPart_Swide
        (hGPA_Θ 0).2 (hGPA_Θ 1).2 (hGPA_Θ 2).2)
  have hPA_Gwide : IsPiecewiseAffineMapOn S_wide G_wide :=
    _hTK.1 S_wide cubeBox532 Θ_inv H_wide hPA_Θinv hMaps_Θinv hPA_Hwide

  have hH_in_M : ∀ w ∈ X_in, H_wide w ∈ M_slice := by
    intro w hw
    rw [hEq_H_in hw]
    exact hSub_E (Set.mem_image_of_mem E_Δ (hMaps_scaleIn hw))

  have hH_out_not_M : ∀ w ∈ cubeBox532, 1 / 2 < max (|w 0|) (|w 1|) → H_wide w ∉ M_slice := by
    intro w hw hgt
    have hw_frame : w ∈ cubeFrame316 := ⟨le_of_lt hgt, hw.1, by linarith [hw.2]⟩
    have hw_out : w ∈ X_out := ⟨hw_frame, hw⟩
    rw [hEq_H_out hw_out]
    have hw'_frame : Ψ_frame w ∈ cubeFrame316 := hPL_Ψframe.2.2.1 hw_frame
    have hgt' : 1 / 2 < max (|(Ψ_frame w) 0|) (|(Ψ_frame w) 1|) := by
      refine lt_of_le_of_ne hw'_frame.1 ?_
      intro heq
      have hm_half : max (|w 0|) (|w 1|) = 1 / 2 := (hΨ_iff_half w hw_frame).mp heq.symm
      linarith
    exact hOut_frame (Ψ_frame w) hw'_frame hgt'

  have hInj_scaleIn : Function.Injective scaleIn := by
    intro w₁ w₂ hEq
    have h0 : ε₀ * 2 * w₁ 0 = ε₀ * 2 * w₂ 0 := congrArg (fun x : R3 => x 0) hEq
    have h1 : 2 * w₁ 1 = 2 * w₂ 1 := congrArg (fun x : R3 => x 1) hEq
    have h2 : ε₂ * (32 / 5) * w₁ 2 = ε₂ * (32 / 5) * w₂ 2 := congrArg (fun x : R3 => x 2) hEq
    apply hR3_ext
    · rcases hε₀ with rfl | rfl <;> linarith
    · linarith
    · rcases hε₂ with rfl | rfl <;> linarith

  have hInj_Hwide : Set.InjOn H_wide cubeBox532 := by
    intro w₁ hw₁ w₂ hw₂ hEq
    by_cases h1 : max (|w₁ 0|) (|w₁ 1|) ≤ 1 / 2 <;>
      by_cases h2 : max (|w₂ 0|) (|w₂ 1|) ≤ 1 / 2
    · have hw₁_in : w₁ ∈ X_in := (hXin_iff w₁).mpr ⟨h1, hw₁.2⟩
      have hw₂_in : w₂ ∈ X_in := (hXin_iff w₂).mpr ⟨h2, hw₂.2⟩
      rw [hEq_H_in hw₁_in, hEq_H_in hw₂_in] at hEq
      exact hInj_scaleIn (hInj_E (hMaps_scaleIn hw₁_in) (hMaps_scaleIn hw₂_in) hEq)
    · exfalso
      have hw₁_in : w₁ ∈ X_in := (hXin_iff w₁).mpr ⟨h1, hw₁.2⟩
      have hM1 : H_wide w₁ ∈ M_slice := hH_in_M w₁ hw₁_in
      rw [hEq] at hM1
      exact hH_out_not_M w₂ hw₂ (lt_of_not_ge h2) hM1
    · exfalso
      have hw₂_in : w₂ ∈ X_in := (hXin_iff w₂).mpr ⟨h2, hw₂.2⟩
      have hM2 : H_wide w₂ ∈ M_slice := hH_in_M w₂ hw₂_in
      rw [← hEq] at hM2
      exact hH_out_not_M w₁ hw₁ (lt_of_not_ge h1) hM2
    · have hgt1 : 1 / 2 < max (|w₁ 0|) (|w₁ 1|) := lt_of_not_ge h1
      have hgt2 : 1 / 2 < max (|w₂ 0|) (|w₂ 1|) := lt_of_not_ge h2
      have hw₁_fr : w₁ ∈ cubeFrame316 := ⟨le_of_lt hgt1, hw₁.1, by linarith [hw₁.2]⟩
      have hw₂_fr : w₂ ∈ cubeFrame316 := ⟨le_of_lt hgt2, hw₂.1, by linarith [hw₂.2]⟩
      rw [hEq_H_out ⟨hw₁_fr, hw₁⟩, hEq_H_out ⟨hw₂_fr, hw₂⟩] at hEq
      dsimp only at hEq
      have hq1_Csh : Θ (Ψ_frame w₁) ∈ C_sh := hMaps_Θ_frame (hPL_Ψframe.2.2.1 hw₁_fr)
      have hq2_Csh : Θ (Ψ_frame w₂) ∈ C_sh := hMaps_Θ_frame (hPL_Ψframe.2.2.1 hw₂_fr)
      have hEq_Θ : Θ (Ψ_frame w₁) = Θ (Ψ_frame w₂) := by
        calc Θ (Ψ_frame w₁) = β_sh_inv (β_sh (Θ (Ψ_frame w₁))) :=
              (hPL_sh.2.2.2.2.1 _ hq1_Csh).symm
          _ = β_sh_inv (β_sh (Θ (Ψ_frame w₂))) := by rw [hEq]
          _ = Θ (Ψ_frame w₂) := hPL_sh.2.2.2.2.1 _ hq2_Csh
      have hEq_Ψ : Ψ_frame w₁ = Ψ_frame w₂ := by
        calc Ψ_frame w₁ = Θ_inv (Θ (Ψ_frame w₁)) := (hLeft_Θ _).symm
          _ = Θ_inv (Θ (Ψ_frame w₂)) := by rw [hEq_Θ]
          _ = Ψ_frame w₂ := hLeft_Θ _
      calc w₁ = Ψ_frame_inv (Ψ_frame w₁) := (hPL_Ψframe.2.2.2.2.1 w₁ hw₁_fr).symm
        _ = Ψ_frame_inv (Ψ_frame w₂) := by rw [hEq_Ψ]
        _ = w₂ := hPL_Ψframe.2.2.2.2.1 w₂ hw₂_fr

  have hInj_Gwide : Set.InjOn G_wide S_wide := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hEq_inv : Θ_inv x₁ = Θ_inv x₂ :=
      hInj_Hwide (hMaps_Θinv hx₁) (hMaps_Θinv hx₂) hEq
    calc x₁ = Θ (Θ_inv x₁) := (hRight_Θ x₁).symm
      _ = Θ (Θ_inv x₂) := by rw [hEq_inv]
      _ = x₂ := hRight_Θ x₂

  have hH_in_Wm : ∀ w ∈ cubeBox532, H_wide w ∈ W_m := by
    intro w hw
    rw [← hUnion_box532] at hw
    rcases hw with hw_out | hw_in
    · rw [hEq_H_out hw_out]
      exact hSub_Csh_Wm ⟨Θ (Ψ_frame w), hMaps_Θ_frame (hPL_Ψframe.2.2.1 hw_out.1), rfl⟩
    · exact interior_subset (hSub_intW (hH_in_M w hw_in))

  have hImg_Wm : G_wide '' S_wide ⊆ W_m := by
    rintro _ ⟨x, hx, rfl⟩
    exact hH_in_Wm (Θ_inv x) (hMaps_Θinv hx)

  have hH_Pi : ∀ w ∈ cubeBox532,
      0 ≤ (Pi_m (H_wide w)).1 ∧ |(Pi_m (H_wide w)).2 - cj| < 5 / 8 := by
    intro w hw
    rw [← hUnion_box532] at hw
    rcases hw with hw_out | hw_in
    · rw [hEq_H_out hw_out]
      let w' : R3 := Ψ_frame w
      have hw'_fr : w' ∈ cubeFrame316 := hPL_Ψframe.2.2.1 hw_out.1
      obtain ⟨hq_Cin, hq_max, _⟩ :=
        hTrough_in w' (by linarith [hw'_fr.1]) hw'_fr.2.1 hw'_fr.2.2
      have hPi_eq : Pi_m (β_sh (Θ w')) = ((Θ w') 1, (Θ w') 2) := hPi_Cin (Θ w') hq_Cin
      rw [hPi_eq]
      have hq1_ge : Rm ≤ (Θ w') 1 := by
        have hrm_le : Rm ≤ max (|(Θ w') 1|) (|(Θ w') 2|) := hq_Cin.1.2.1
        rwa [hq_max] at hrm_le
      have hq2_eq : (Θ w') 2 = cj + w' 2 := rfl
      refine ⟨by dsimp; linarith, ?_⟩
      dsimp
      rw [hq2_eq, add_sub_cancel_left]
      linarith [hw'_fr.2.2]
    · exact hSlice_Pi (H_wide w) (hH_in_M w hw_in)

  have hImg_east : G_wide '' S_wide ⊆ h_tilde '' {u : R3 | |u 0| ≤ c₁ ∧
      Rm - 1 / 16 ≤ u 1 ∧ u 1 ≤ Rm + 17 / 4 ∧ |u 2 - cj| < 7 / 8} := by
    rintro _ ⟨x, hx, rfl⟩
    have hw : Θ_inv x ∈ cubeBox532 := hMaps_Θinv hx
    obtain ⟨hPi1, hPi2⟩ := hH_Pi (Θ_inv x) hw
    exact hEast_conf (G_wide x) (hH_in_Wm (Θ_inv x) hw) hPi1 hPi2

  have hBdry_eval : ∀ x ∈ S_wide, max (|(Θ_inv x) 0|) (|(Θ_inv x) 1|) = 1 →
      G_wide x = β_sh x ∧ x ∈ C_sh ∧ max (|x 1|) (|x 2|) = x 1 := by
    intro x hx hm1
    have hw_b532 : Θ_inv x ∈ cubeBox532 := hMaps_Θinv hx
    have hw_fr : Θ_inv x ∈ cubeFrame316 :=
      ⟨by linarith, le_of_eq hm1, by linarith [hw_b532.2]⟩
    have hGx : G_wide x = β_sh x := by
      change H_wide (Θ_inv x) = β_sh x
      rw [hEq_H_out ⟨hw_fr, hw_b532⟩]
      dsimp only
      rw [hΨ_outer (Θ_inv x) hw_fr hm1, hRight_Θ]
    obtain ⟨hx_Cin, hx_max, _⟩ :=
      hTrough_in (Θ_inv x) (by linarith) (le_of_eq hm1) hw_fr.2.2
    rw [hRight_Θ x] at hx_Cin hx_max
    exact ⟨hGx, hSub_Cin_Csh hx_Cin, hx_max⟩

  have hMax1_of_slab_bdry : ∀ x ∈ S_wide,
      (|x 0| = c₁ ∨ x 1 = Rm ∨ x 1 = Rm + 4) →
      max (|(Θ_inv x) 0|) (|(Θ_inv x) 1|) = 1 := by
    intro x hx h_or
    have hw_le1 : max (|(Θ_inv x) 0|) (|(Θ_inv x) 1|) ≤ 1 := (hMaps_Θinv hx).1
    apply le_antisymm hw_le1
    rcases hSlab_bdry x hx with ⟨hb0, hb1a, hb1b⟩
    rcases h_or with h0 | h1 | h2
    · rw [← hb0 h0]; exact le_max_left _ _
    · have : |(Θ_inv x) 1| = 1 := by rw [hb1a h1]; norm_num
      rw [← this]; exact le_max_right _ _
    · have : |(Θ_inv x) 1| = 1 := by rw [hb1b h2]; norm_num
      rw [← this]; exact le_max_right _ _

  refine ⟨G_wide, hPA_Gwide, hInj_Gwide, hImg_Wm, hImg_east, ?_, ?_, ?_, ?_⟩
  · intro x hx hx0
    obtain ⟨hGx, hx_Csh, _⟩ := hBdry_eval x hx (hMax1_of_slab_bdry x hx (Or.inl hx0))
    rw [hGx, hβ_end x hx_Csh hx0]
  · intro x hx hx1
    obtain ⟨hGx, hx_Csh, hx_max⟩ :=
      hBdry_eval x hx (hMax1_of_slab_bdry x hx (Or.inr (Or.inl hx1)))
    rw [hGx, hβ_in x hx_Csh (hx_max.trans hx1)]
  · intro x hx hx1
    obtain ⟨hGx, hx_Csh, hx_max⟩ :=
      hBdry_eval x hx (hMax1_of_slab_bdry x hx (Or.inr (Or.inr hx1)))
    rw [hGx, hβ_out x hx_Csh (hx_max.trans hx1)]
  · intro x hx
    constructor
    · intro hG_bdry
      let w : R3 := Θ_inv x
      have hw_b532 : w ∈ cubeBox532 := hMaps_Θinv hx
      have hw_gt : 1 / 2 < max (|w 0|) (|w 1|) := by
        by_contra hle
        have hw_in : w ∈ X_in := (hXin_iff w).mpr ⟨le_of_not_gt hle, hw_b532.2⟩
        exact hG_bdry.2 (hSub_intW (hH_in_M w hw_in))
      have hw_fr : w ∈ cubeFrame316 := ⟨le_of_lt hw_gt, hw_b532.1, by linarith [hw_b532.2]⟩
      have hG_eq : G_wide x = β_sh (Θ (Ψ_frame w)) := hEq_H_out ⟨hw_fr, hw_b532⟩
      let w' : R3 := Ψ_frame w
      have hw'_fr : w' ∈ cubeFrame316 := hPL_Ψframe.2.2.1 hw_fr
      obtain ⟨hq_Cin, hq_max, hq_iff⟩ :=
        hTrough_in w' (by linarith [hw'_fr.1]) hw'_fr.2.1 hw'_fr.2.2
      have hq_Csh : Θ w' ∈ C_sh := hSub_Cin_Csh hq_Cin
      rw [hG_eq] at hG_bdry
      have hq_or := (hβ_bdry_iff (Θ w') hq_Csh).mp hG_bdry
      rw [hq_max] at hq_or
      have hw'_m1 : max (|w' 0|) (|w' 1|) = 1 := hq_iff.mpr hq_or
      have hw_m1 : max (|w 0|) (|w 1|) = 1 := (hΨ_iff_one w hw_fr).mp hw'_m1
      have hx_or := (hTrough_in w (by linarith) hw_b532.1 hw_fr.2.2).2.2.mp hw_m1
      rwa [hRight_Θ x] at hx_or
    · intro h_or
      obtain ⟨hGx, hx_Csh, hx_max⟩ := hBdry_eval x hx (hMax1_of_slab_bdry x hx h_or)
      rw [hGx]
      apply (hβ_bdry_iff x hx_Csh).mpr
      rwa [hx_max]


theorem east_meridional_dehn_slab_cut (_hLoop : StallingsLoopDiskProp)
    (_hPAOpen : PAOpenAndSubPartitionProp)
    (_hTK : PAOrientedToolkitProp)
    (hLat : pcut_GlobalPALatticeSpec)
    (hBandConc : ∀ (η_rim : ℝ) (α_rim : R3 → R3),
      η_rim ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      IsPiecewiseAffineMapOn (cubeRimShell η_rim) α_rim →
      Set.InjOn α_rim (cubeRimShell η_rim) →
      Set.MapsTo α_rim cubeRim cylStrip116 →
      ¬ IsNullhomotopicLoopIn cylStrip116 (cubeRimLoop α_rim) →
      ∃ (ε₀ ε₂ : ℝ) (Ψ_frame Ψ_frame_inv : R3 → R3),
        (ε₀ = 1 ∨ ε₀ = -1) ∧
        (ε₂ = 1 ∨ ε₂ = -1) ∧
        IsPLHomeoOn cubeFrame316 cubeFrame316 Ψ_frame Ψ_frame_inv ∧
        IsPiecewiseAffineMapOn (cubeFrame316 ∩ cubeBox532) Ψ_frame ∧
        (∀ w ∈ cubeFrame316, max (|w 0|) (|w 1|) = 1 → Ψ_frame w = w) ∧
        (∀ w ∈ cubeFrame316, |w 2| = 3 / 16 → Ψ_frame w = w) ∧
        (∀ w ∈ cubeFrame316,
          max (|(Ψ_frame w) 0|) (|(Ψ_frame w) 1|) = 1 / 2 ↔ max (|w 0|) (|w 1|) = 1 / 2) ∧
        (∀ w ∈ cubeFrame316,
          max (|(Ψ_frame w) 0|) (|(Ψ_frame w) 1|) = 1 ↔ max (|w 0|) (|w 1|) = 1) ∧
        (∀ w ∈ cubeFrame316, max (|w 0|) (|w 1|) = 1 / 2 → |w 2| ≤ 5 / 32 →
          Ψ_frame w =
            let q := α_rim (BraidClosure.mkR3 (ε₀ * 2 * w 0) (2 * w 1) (ε₂ * (32 / 5) * w 2))
            BraidClosure.mkR3 (q 0 / 2) (q 1 / 2) (q 2)))
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h_tilde h_tilde_inv : R3 → R3)
    (hCont_ht : Continuous h_tilde)
    (hOpen_ht : IsOpen (h_tilde '' Set.univ))
    (hCont_inv : ContinuousOn h_tilde_inv (h_tilde '' Set.univ))
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hPA_ht : ∀ N : ℕ, 1 ≤ N →
      IsPiecewiseAffineMapOn
        {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N : ℝ) ∧ |x 2| ≤ (N : ℝ)} h_tilde)
    (m : ℕ) (hm : 1 ≤ m)
    (B_m B_m1 : Set R3) (cells_Bm cells_Bm1 cells_Wm : List PolyCell3)
    (α_m α_m_inv α_m1 α_m1_inv β_sh β_sh_inv : R3 → R3)
    (Pi_m : R3 → ℝ × ℝ) (cj : ℝ)
    (hCut_m : IsOneHandleTightAnnulusCut η h_tilde h_tilde_inv m B_m cells_Bm α_m α_m_inv)
    (hCut_m1 : IsOneHandleTightAnnulusCut η h_tilde h_tilde_inv (m + 1) B_m1 cells_Bm1 α_m1 α_m1_inv)
    (hShell : IsShellCollarAndClampedPA η h_tilde h_tilde_inv m B_m B_m1 α_m α_m1
      cells_Wm β_sh β_sh_inv Pi_m)
    (hcj : |cj| ≤ (4 * m : ℝ) - 2) :
    let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
    let Rm : ℝ := (4 * m : ℝ)
    let W_m : Set R3 := B_m1 \ (interior B_m ∪
      h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1|) (|x 2|) < Rm})
    ∃ G_wide : R3 → R3,
      IsEastMeridionalWideSlab η h_tilde m W_m α_m α_m1 cj G_wide :=
by
  let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
  let δ_x : ℝ := η / 16
  let Rm : ℝ := (4 * m : ℝ)
  let W_m : Set R3 := B_m1 \ (interior B_m ∪
    h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1|) (|x 2|) < Rm})
  obtain ⟨t_minus, t_plus, cells_slice, ht_minus, ht_plus, hComp_M, hPart_M, hMan_M,
      hSub_intW, hSlice_Pi, hOut_frame, hEast_conf⟩ :=
    peeled_shell_core_and_regular_slice_manifold _hPAOpen _hTK hLat
      arrangement_face_poset_barycenters_and_carrier_bij η hη h_tilde h_tilde_inv
      hCont_ht hLeft_ht m hm B_m B_m1 cells_Bm cells_Bm1 cells_Wm
      α_m α_m_inv α_m1 α_m1_inv β_sh β_sh_inv Pi_m cj
      hCut_m hCut_m1 hShell hcj
  let M_slice : Set R3 := emdSliceSet c₁ δ_x Rm W_m β_sh Pi_m t_minus t_plus
  let Θ : R3 → R3 := emdTroughFwd c₁ δ_x Rm cj
  let Θ_inv : R3 → R3 := emdTroughInv c₁ δ_x Rm cj
  let O_B_core : Set R3 := (β_sh ∘ Θ) ''
    {w : R3 | 3 / 8 < max (|w 0|) (|w 1|) ∧ max (|w 0|) (|w 1|) < 1 ∧ |w 2| < 1 / 16}
  let γ_core : ℝ → R3 := emdCoreStripLoop c₁ δ_x Rm cj β_sh
  obtain ⟨hGPA_Θ, hLeft_Θ, hRight_Θ, hMaps_Θinv, hTrough_in, hSlab_bdry,
      hOpen_OB, hOpen_Vtrough, hOB_sub_V, hStrip_eq,
      hCont_γ, hLoop_γ, hMaps_γ, hNotNull_bdry⟩ :=
    east_trough_chart_strip_and_loop_essentiality _hTK hLat
      model_torus_polar_coords_and_core_noncontractible.2.1
      model_torus_polar_coords_and_core_noncontractible.2.2.2.2.1
      η hη h_tilde h_tilde_inv m hm B_m B_m1 cells_Wm
      α_m α_m1 β_sh β_sh_inv Pi_m cj t_minus t_plus
      hShell hcj ht_minus ht_plus
  have hNull_M : IsNullhomotopicLoopIn M_slice γ_core :=
    east_meridional_loop_nullhomotopic_in_slice _hTK η hη h_tilde h_tilde_inv
      hCont_ht hCont_inv hLeft_ht m hm B_m B_m1 cells_Bm cells_Bm1 cells_Wm
      α_m α_m_inv α_m1 α_m1_inv β_sh β_sh_inv Pi_m cj t_minus t_plus
      hCut_m hCut_m1 hShell hcj ht_minus ht_plus
  obtain ⟨E_Δ, hPA_E, hInj_E, hSub_E, _hProp_E, hRim_OB, hRim_ess⟩ :=
    _hLoop M_slice cells_slice O_B_core γ_core
      hComp_M hPart_M hMan_M hOpen_OB hCont_γ hLoop_γ hMaps_γ hNull_M hNotNull_bdry
  exact loop_disk_concordance_wide_slab_assembly _hTK hLat
    poly_cell_partition_restriction_and_pullback.1 hBandConc
    η hη h_tilde h_tilde_inv m hm B_m B_m1 cells_Wm
    α_m α_m1 β_sh β_sh_inv Pi_m cj M_slice O_B_core E_Δ hShell
    hSub_intW hSlice_Pi hOut_frame hEast_conf
    hGPA_Θ hLeft_Θ hRight_Θ hMaps_Θinv hTrough_in hSlab_bdry
    hOpen_Vtrough hOB_sub_V hStrip_eq
    hPA_E hInj_E hSub_E hRim_OB hRim_ess


theorem pcf_wide_collar_boxes_and_slab_disjointness (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (m : ℕ) (hm : 1 ≤ m) :
    let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
    let δ_x : ℝ := η / 16
    let Rm : ℝ := (4 * m : ℝ)
    let U_all : Set R3 := ⋃ (s : Fin 4) (j : Fin (2 * m)), spcOpenNarSlabDom c₁ Rm s j
    let X_fat : Set R3 := ⋃ (s : Fin 4) (j : Fin (2 * m)), pcfFatSlabBox c₁ δ_x Rm s j
    let K_nar_all : Set R3 := ⋃ (s : Fin 4) (j : Fin (2 * m)), pcfNarExcBox c₁ δ_x Rm s j
    (∀ (s₁ s₂ : Fin 4) (j₁ j₂ : Fin (2 * m)), (s₁, j₁) ≠ (s₂, j₂) →
      Disjoint (spcSlabEnclDom c₁ Rm s₁ j₁) (spcSlabEnclDom c₁ Rm s₂ j₂)) ∧
    (∀ (s₁ s₂ : Fin 4) (j₁ j₂ : Fin (2 * m)), (s₁, j₁) ≠ (s₂, j₂) →
      Disjoint (pcfFatSlabBox c₁ δ_x Rm s₁ j₁) (pcfFatSlabBox c₁ δ_x Rm s₂ j₂)) ∧
    (∀ (s : Fin 4) (j : Fin (2 * m)),
      IsCompact (spcNarSlabDom c₁ Rm s j) ∧
      (∃ cells : List PolyCell3, IsPolyCellPartition (spcNarSlabDom c₁ Rm s j) cells) ∧
      IsCompact (spcWideSlabDom c₁ Rm s j) ∧
      (∃ cells : List PolyCell3, IsPolyCellPartition (spcWideSlabDom c₁ Rm s j) cells) ∧
      IsCompact (pcfFatSlabBox c₁ δ_x Rm s j) ∧
      (∃ cells : List PolyCell3, IsPolyCellPartition (pcfFatSlabBox c₁ δ_x Rm s j) cells) ∧
      pcfFatSlabBox c₁ δ_x Rm s j ⊆ pcfWideExtCollarDom m c₁ δ_x Rm ∧
      spcNarSlabDom c₁ Rm s j ⊆ interior (pcfFatSlabBox c₁ δ_x Rm s j)) ∧
    IsCompact X_fat ∧
    (∃ cells_Xfat : List PolyCell3, IsPolyCellPartition X_fat cells_Xfat) ∧
    IsCompact K_nar_all ∧
    (∃ cells_Knar : List PolyCell3, IsPolyCellPartition K_nar_all cells_Knar) ∧
    K_nar_all ⊆ interior X_fat ∧
    oneHandleShellDom c₁ Rm (Rm + 4) ∩ interior K_nar_all = U_all ∧
    (IsClosed (pcfEndStratumDom c₁ δ_x Rm) ∧
      ∃ cells_end : List PolyCell3, IsPolyCellPartition (pcfEndStratumDom c₁ δ_x Rm) cells_end) ∧
    (IsClosed (pcfInAnnStratumDom c₁ Rm) ∧
      ∃ cells_in : List PolyCell3, IsPolyCellPartition (pcfInAnnStratumDom c₁ Rm) cells_in) ∧
    (IsClosed (pcfOutAnnStratumDom c₁ Rm) ∧
      ∃ cells_out : List PolyCell3, IsPolyCellPartition (pcfOutAnnStratumDom c₁ Rm) cells_out) ∧
    (∃ cells_ext : List PolyCell3, IsPolyCellPartition (spcExtCollarDom m c₁ δ_x Rm) cells_ext) ∧
    spcExtCollarDom m c₁ δ_x Rm ⊆ pcfWideExtCollarDom m c₁ δ_x Rm ∧
    pcfWideExtCollarDom m c₁ δ_x Rm =
      ((pcfEndStratumDom c₁ δ_x Rm ∪ pcfInAnnStratumDom c₁ Rm) ∪ pcfOutAnnStratumDom c₁ Rm) ∪
      (⋃ (s : Fin 4) (j : Fin (2 * m)), spcWideSlabDom c₁ Rm s j) ∧
    Disjoint (interior (pcfEndStratumDom c₁ δ_x Rm)) (interior (pcfInAnnStratumDom c₁ Rm)) ∧
    Disjoint (interior (pcfEndStratumDom c₁ δ_x Rm ∪ pcfInAnnStratumDom c₁ Rm))
             (interior (pcfOutAnnStratumDom c₁ Rm)) ∧
    Disjoint (interior ((pcfEndStratumDom c₁ δ_x Rm ∪ pcfInAnnStratumDom c₁ Rm) ∪
                        pcfOutAnnStratumDom c₁ Rm))
             (interior (⋃ (s : Fin 4) (j : Fin (2 * m)), spcWideSlabDom c₁ Rm s j)) ∧
    IsCompact (shellCollarTwoDom c₁ δ_x Rm) ∧
    spcShellOuterBdry c₁ Rm ⊆ interior (shellCollarTwoDom c₁ δ_x Rm) :=
by
  intro c₁ δ_x Rm U_all X_fat K_nar_all
  have hc₁_def : c₁ = 1 - (3 / 4 : ℝ) * η := rfl
  have hδx_def : δ_x = η / 16 := rfl
  have hRm_def : Rm = (4 * m : ℝ) := rfl
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hc₁_pos : 0 < c₁ := by rw [hc₁_def]; linarith [hη.2]
  have hδx_pos : 0 < δ_x := by rw [hδx_def]; linarith [hη.1]
  have hc₁_sub_pos : 0 < c₁ - δ_x := by rw [hc₁_def, hδx_def]; linarith [hη.2]
  have hc₁_add_lt : c₁ + δ_x < 1 := by rw [hc₁_def, hδx_def]; linarith [hη.1]
  have hRm_ge4 : 4 ≤ Rm := by rw [hRm_def]; linarith

  let cj : Fin (2 * m) → ℝ := fun j => -Rm + (4 * j.val : ℝ) + 2
  have hcj_bounds : ∀ j : Fin (2 * m), -Rm + 2 ≤ cj j ∧ cj j ≤ Rm - 2 := by
    intro j
    have hj_nonneg : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
    have hj_lt : j.val + 1 ≤ 2 * m := j.isLt
    have hj_le : ((j.val + 1 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast hj_lt
    push_cast at hj_le
    dsimp only [cj]
    rw [hRm_def]
    constructor <;> linarith

  
  have hMk0 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 0 = x := fun x y z => by simp [BraidClosure.mkR3]
  have hMk1 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 1 = y := fun x y z => by simp [BraidClosure.mkR3]
  have hMk2 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 2 = z := fun x y z => by simp [BraidClosure.mkR3]

  have hContCoord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hContAbs0 : Continuous (fun x : R3 => |x 0|) := (hContCoord 0).abs
  have hContMax12 : Continuous (fun x : R3 => max (|x 1|) (|x 2|)) :=
    (hContCoord 1).abs.max (hContCoord 2).abs

  have hInnerMk : ∀ (a₀ a₁ a₂ : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 a₀ a₁ a₂) x = a₀ * x 0 + a₁ * x 1 + a₂ * x 2 := by
    intro a₀ a₁ a₂ x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring

  have hDistLt_of_sq : ∀ {z x : R3} {ε : ℝ}, 0 < ε →
      (z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2 + (z 2 - x 2) ^ 2 < ε ^ 2 →
      z ∈ Metric.ball x ε := by
    intro z x ε hε hsq
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm_sq : ‖z - x‖ ^ 2 = (z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2 + (z 2 - x 2) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      have h0 : ‖(z - x).ofLp 0‖ ^ 2 = (z 0 - x 0) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]; rfl
      have h1 : ‖(z - x).ofLp 1‖ ^ 2 = (z 1 - x 1) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]; rfl
      have h2 : ‖(z - x).ofLp 2‖ ^ 2 = (z 2 - x 2) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]; rfl
      rw [h0, h1, h2]
    have hnonneg : 0 ≤ ‖z - x‖ := norm_nonneg _
    nlinarith

  have hRotCases : ∀ (k : ℕ) (u : R3),
      (k % 4 = 0 ∧ rot90XY k u = u) ∨
      (k % 4 = 1 ∧ rot90XY k u = BraidClosure.mkR3 (u 0) (-u 2) (u 1)) ∨
      (k % 4 = 2 ∧ rot90XY k u = BraidClosure.mkR3 (u 0) (-u 1) (-u 2)) ∨
      (k % 4 = 3 ∧ rot90XY k u = BraidClosure.mkR3 (u 0) (u 2) (-u 1)) := by
    intro k u
    have hk4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hk4 with h0 | h1 | h2 | h3
    · left; refine ⟨h0, ?_⟩; unfold rot90XY; rw [h0]; rfl
    · right; left; refine ⟨h1, ?_⟩; unfold rot90XY; rw [h1]; rfl
    · right; right; left; refine ⟨h2, ?_⟩
      unfold rot90XY; rw [h2]
      change rot90Once (rot90Once u) = _
      ext i; fin_cases i <;> simp [rot90Once, BraidClosure.mkR3]
    · right; right; right; refine ⟨h3, ?_⟩
      unfold rot90XY; rw [h3]
      change rot90Once (rot90Once (rot90Once u)) = _
      ext i; fin_cases i <;> simp [rot90Once, BraidClosure.mkR3]

  have hRotLeftInv : ∀ (k : ℕ) (u : R3), rot90XY (4 - k % 4) (rot90XY k u) = u := by
    intro k u
    rcases hRotCases k u with ⟨hr, hEq⟩ | ⟨hr, hEq⟩ | ⟨hr, hEq⟩ | ⟨hr, hEq⟩
    · rw [hr, hEq]; unfold rot90XY; norm_num
    · rw [hr, hEq]
      rcases hRotCases 3 (BraidClosure.mkR3 (u 0) (-u 2) (u 1)) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hEq3⟩
      · omega
      · omega
      · omega
      · rw [hEq3]; ext i; fin_cases i <;> simp [BraidClosure.mkR3]
    · rw [hr, hEq]
      rcases hRotCases 2 (BraidClosure.mkR3 (u 0) (-u 1) (-u 2)) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hEq2⟩ | ⟨h, _⟩
      · omega
      · omega
      · rw [hEq2]; ext i; fin_cases i <;> simp [BraidClosure.mkR3]
      · omega
    · rw [hr, hEq]
      rcases hRotCases 1 (BraidClosure.mkR3 (u 0) (u 2) (-u 1)) with ⟨h, _⟩ | ⟨_, hEq1⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · omega
      · rw [hEq1]; ext i; fin_cases i <;> simp [BraidClosure.mkR3]
      · omega
      · omega

  have hRotRightInv : ∀ (k : ℕ) (x : R3), rot90XY k (rot90XY (4 - k % 4) x) = x := by
    intro k x
    have hk4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hk4 with h0 | h1 | h2 | h3
    · rw [h0]
      have h4 : rot90XY 4 x = x := by unfold rot90XY; norm_num
      rw [h4]
      unfold rot90XY; rw [h0]; rfl
    · rw [h1]
      have hEq := hRotLeftInv 3 x
      unfold rot90XY at hEq ⊢
      rw [h1]; simpa using hEq
    · rw [h2]
      have hEq := hRotLeftInv 2 x
      unfold rot90XY at hEq ⊢
      rw [h2]; simpa using hEq
    · rw [h3]
      have hEq := hRotLeftInv 1 x
      unfold rot90XY at hEq ⊢
      rw [h3]; simpa using hEq

  have hRot0 : ∀ (k : ℕ) (u : R3), (rot90XY k u) 0 = u 0 := by
    intro k u
    rcases hRotCases k u with ⟨_, hEq⟩ | ⟨_, hEq⟩ | ⟨_, hEq⟩ | ⟨_, hEq⟩ <;>
      rw [hEq] <;> simp [BraidClosure.mkR3]

  have hRotMax : ∀ (k : ℕ) (u : R3),
      max (|(rot90XY k u) 1|) (|(rot90XY k u) 2|) = max (|u 1|) (|u 2|) := by
    intro k u
    rcases hRotCases k u with ⟨_, hEq⟩ | ⟨_, hEq⟩ | ⟨_, hEq⟩ | ⟨_, hEq⟩
    · rw [hEq]
    · rw [hEq, hMk1, hMk2, abs_neg, max_comm]
    · rw [hEq, hMk1, hMk2, abs_neg, abs_neg]
    · rw [hEq, hMk1, hMk2, abs_neg, max_comm]

  let rotLo : ℕ → R3 → R3 → R3 := fun k a b =>
    match k % 4 with
    | 0 => BraidClosure.mkR3 (a 0) (a 1) (a 2)
    | 1 => BraidClosure.mkR3 (a 0) (-b 2) (a 1)
    | 2 => BraidClosure.mkR3 (a 0) (-b 1) (-b 2)
    | _ => BraidClosure.mkR3 (a 0) (a 2) (-b 1)

  let rotHi : ℕ → R3 → R3 → R3 := fun k a b =>
    match k % 4 with
    | 0 => BraidClosure.mkR3 (b 0) (b 1) (b 2)
    | 1 => BraidClosure.mkR3 (b 0) (-a 2) (b 1)
    | 2 => BraidClosure.mkR3 (b 0) (-a 1) (-a 2)
    | _ => BraidClosure.mkR3 (b 0) (b 2) (-a 1)

  have hRotLt : ∀ (k : ℕ) (a b : R3),
      (∀ i : Fin 3, a i < b i) → ∀ i : Fin 3, rotLo k a b i < rotHi k a b i := by
    intro k a b hab i
    have h0 := hab 0; have h1 := hab 1; have h2 := hab 2
    have hk4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    dsimp only [rotLo, rotHi]
    rcases hk4 with hr | hr | hr | hr <;> rw [hr] <;>
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hMk0, hMk1, hMk2] <;>
      linarith

  have hRotClosedBox : ∀ (k : ℕ) (a b : R3),
      rot90XY k '' closedBox3 a b = closedBox3 (rotLo k a b) (rotHi k a b) := by
    intro k a b
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩ i
      have hu0 := hu 0; have hu1 := hu 1; have hu2 := hu 2
      dsimp only [rotLo, rotHi]
      rcases hRotCases k u with ⟨hr, hEq⟩ | ⟨hr, hEq⟩ | ⟨hr, hEq⟩ | ⟨hr, hEq⟩ <;>
        rw [hr, hEq] <;>
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hMk0, hMk1, hMk2] <;>
        constructor <;> linarith
    · intro hx
      refine ⟨rot90XY (4 - k % 4) x, ?_, hRotRightInv k x⟩
      have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2
      dsimp only [rotLo, rotHi] at hx0 hx1 hx2
      have hk4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      intro i
      rcases hk4 with hr | hr | hr | hr
      · rw [hr] at hx0 hx1 hx2 ⊢
        simp only [hMk0, hMk1, hMk2] at hx0 hx1 hx2
        have h4 : rot90XY 4 x = x := by unfold rot90XY; norm_num
        rw [h4]
        fin_cases i <;> assumption
      · rw [hr] at hx0 hx1 hx2 ⊢
        simp only [hMk0, hMk1, hMk2] at hx0 hx1 hx2
        rcases hRotCases 3 x with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hEq3⟩
        · omega
        · omega
        · omega
        · rw [hEq3]
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hMk0, hMk1, hMk2] <;>
            constructor <;> linarith
      · rw [hr] at hx0 hx1 hx2 ⊢
        simp only [hMk0, hMk1, hMk2] at hx0 hx1 hx2
        rcases hRotCases 2 x with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hEq2⟩ | ⟨h, _⟩
        · omega
        · omega
        · rw [hEq2]
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hMk0, hMk1, hMk2] <;>
            constructor <;> linarith
        · omega
      · rw [hr] at hx0 hx1 hx2 ⊢
        simp only [hMk0, hMk1, hMk2] at hx0 hx1 hx2
        rcases hRotCases 1 x with ⟨h, _⟩ | ⟨_, hEq1⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · omega
        · rw [hEq1]
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hMk0, hMk1, hMk2] <;>
            constructor <;> linarith
        · omega
        · omega

  have hRotOpenBox : ∀ (k : ℕ) (a b : R3),
      rot90XY k '' openBox3 a b = openBox3 (rotLo k a b) (rotHi k a b) := by
    intro k a b
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩ i
      have hu0 := hu 0; have hu1 := hu 1; have hu2 := hu 2
      dsimp only [rotLo, rotHi]
      rcases hRotCases k u with ⟨hr, hEq⟩ | ⟨hr, hEq⟩ | ⟨hr, hEq⟩ | ⟨hr, hEq⟩ <;>
        rw [hr, hEq] <;>
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hMk0, hMk1, hMk2] <;>
        constructor <;> linarith
    · intro hx
      refine ⟨rot90XY (4 - k % 4) x, ?_, hRotRightInv k x⟩
      have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2
      dsimp only [rotLo, rotHi] at hx0 hx1 hx2
      have hk4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      intro i
      rcases hk4 with hr | hr | hr | hr
      · rw [hr] at hx0 hx1 hx2 ⊢
        simp only [hMk0, hMk1, hMk2] at hx0 hx1 hx2
        have h4 : rot90XY 4 x = x := by unfold rot90XY; norm_num
        rw [h4]
        fin_cases i <;> assumption
      · rw [hr] at hx0 hx1 hx2 ⊢
        simp only [hMk0, hMk1, hMk2] at hx0 hx1 hx2
        rcases hRotCases 3 x with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hEq3⟩
        · omega
        · omega
        · omega
        · rw [hEq3]
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hMk0, hMk1, hMk2] <;>
            constructor <;> linarith
      · rw [hr] at hx0 hx1 hx2 ⊢
        simp only [hMk0, hMk1, hMk2] at hx0 hx1 hx2
        rcases hRotCases 2 x with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hEq2⟩ | ⟨h, _⟩
        · omega
        · omega
        · rw [hEq2]
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hMk0, hMk1, hMk2] <;>
            constructor <;> linarith
        · omega
      · rw [hr] at hx0 hx1 hx2 ⊢
        simp only [hMk0, hMk1, hMk2] at hx0 hx1 hx2
        rcases hRotCases 1 x with ⟨h, _⟩ | ⟨_, hEq1⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · omega
        · rw [hEq1]
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hMk0, hMk1, hMk2] <;>
            constructor <;> linarith
        · omega
        · omega

  
  have hClosedBox : ∀ lo hi : R3, IsClosed (closedBox3 lo hi) := by
    intro lo hi
    have hEq : closedBox3 lo hi = ⋂ i : Fin 3, ({x : R3 | lo i ≤ x i} ∩ {x : R3 | x i ≤ hi i}) := by
      ext x; simp [closedBox3]
    rw [hEq]
    exact isClosed_iInter fun i =>
      (isClosed_le continuous_const (hContCoord i)).inter (isClosed_le (hContCoord i) continuous_const)

  have hOpenBox : ∀ lo hi : R3, IsOpen (openBox3 lo hi) := by
    intro lo hi
    have hEq : openBox3 lo hi = ⋂ i : Fin 3, ({x : R3 | lo i < x i} ∩ {x : R3 | x i < hi i}) := by
      ext x; simp [openBox3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (hContCoord i)).inter (isOpen_lt (hContCoord i) continuous_const)

  have hCompactBox : ∀ lo hi : R3, IsCompact (closedBox3 lo hi) := by
    intro lo hi
    let B : ℝ := max (max (|lo 0|) (|hi 0|))
      (max (max (|lo 1|) (|hi 1|)) (max (|lo 2|) (|hi 2|)))
    have hB0 : 0 ≤ B := le_trans (abs_nonneg (lo 0)) (le_trans (le_max_left _ _) (le_max_left _ _))
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * B)) (hClosedBox lo hi) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2
    have hBound : ∀ i : Fin 3, |x i| ≤ B := by
      intro i
      fin_cases i
      · change |x 0| ≤ B
        have hlo : |lo 0| ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
        have hhi : |hi 0| ≤ B := le_trans (le_max_right _ _) (le_max_left _ _)
        exact abs_le.mpr ⟨by linarith [neg_abs_le (lo 0), hx0.1], by linarith [le_abs_self (hi 0), hx0.2]⟩
      · change |x 1| ≤ B
        have hlo : |lo 1| ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
        have hhi : |hi 1| ≤ B := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
        exact abs_le.mpr ⟨by linarith [neg_abs_le (lo 1), hx1.1], by linarith [le_abs_self (hi 1), hx1.2]⟩
      · change |x 2| ≤ B
        have hlo : |lo 2| ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        have hhi : |hi 2| ≤ B := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        exact abs_le.mpr ⟨by linarith [neg_abs_le (lo 2), hx2.1], by linarith [le_abs_self (hi 2), hx2.2]⟩
    have hsq : ∀ i : Fin 3, (x i) ^ 2 ≤ B ^ 2 := by
      intro i
      have hi := hBound i
      have h0 : 0 ≤ |x i| := abs_nonneg (x i)
      have hsq_abs : |x i| ^ 2 ≤ B ^ 2 := by nlinarith
      rwa [sq_abs] at hsq_abs
    have hnorm_sq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      have e0 : ‖x.ofLp 0‖ ^ 2 = (x 0) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      have e1 : ‖x.ofLp 1‖ ^ 2 = (x 1) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      have e2 : ‖x.ofLp 2‖ ^ 2 = (x 2) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      rw [e0, e1, e2]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnn : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith

  have hIntBoxEq : ∀ lo hi : R3, interior (closedBox3 lo hi) = openBox3 lo hi := by
    intro lo hi
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      have hsub : Metric.ball x ε ⊆ closedBox3 lo hi := Set.Subset.trans hball interior_subset
      intro i
      fin_cases i
      · change lo 0 < x 0 ∧ x 0 < hi 0
        let y_lo := BraidClosure.mkR3 (x 0 - ε / 2) (x 1) (x 2)
        let y_hi := BraidClosure.mkR3 (x 0 + ε / 2) (x 1) (x 2)
        have hlo_in : y_lo ∈ closedBox3 lo hi :=
          hsub (hDistLt_of_sq hε (by simp [y_lo, hMk0, hMk1, hMk2]; nlinarith))
        have hhi_in : y_hi ∈ closedBox3 lo hi :=
          hsub (hDistLt_of_sq hε (by simp [y_hi, hMk0, hMk1, hMk2]; nlinarith))
        have h1 := (hlo_in 0).1; have h2 := (hhi_in 0).2
        simp only [y_lo, y_hi, hMk0] at h1 h2
        exact ⟨by linarith, by linarith⟩
      · change lo 1 < x 1 ∧ x 1 < hi 1
        let y_lo := BraidClosure.mkR3 (x 0) (x 1 - ε / 2) (x 2)
        let y_hi := BraidClosure.mkR3 (x 0) (x 1 + ε / 2) (x 2)
        have hlo_in : y_lo ∈ closedBox3 lo hi :=
          hsub (hDistLt_of_sq hε (by simp [y_lo, hMk0, hMk1, hMk2]; nlinarith))
        have hhi_in : y_hi ∈ closedBox3 lo hi :=
          hsub (hDistLt_of_sq hε (by simp [y_hi, hMk0, hMk1, hMk2]; nlinarith))
        have h1 := (hlo_in 1).1; have h2 := (hhi_in 1).2
        simp only [y_lo, y_hi, hMk1] at h1 h2
        exact ⟨by linarith, by linarith⟩
      · change lo 2 < x 2 ∧ x 2 < hi 2
        let y_lo := BraidClosure.mkR3 (x 0) (x 1) (x 2 - ε / 2)
        let y_hi := BraidClosure.mkR3 (x 0) (x 1) (x 2 + ε / 2)
        have hlo_in : y_lo ∈ closedBox3 lo hi :=
          hsub (hDistLt_of_sq hε (by simp [y_lo, hMk0, hMk1, hMk2]; nlinarith))
        have hhi_in : y_hi ∈ closedBox3 lo hi :=
          hsub (hDistLt_of_sq hε (by simp [y_hi, hMk0, hMk1, hMk2]; nlinarith))
        have h1 := (hlo_in 2).1; have h2 := (hhi_in 2).2
        simp only [y_lo, y_hi, hMk2] at h1 h2
        exact ⟨by linarith, by linarith⟩
    · exact interior_maximal (fun x hx i => ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩) (hOpenBox lo hi)

  have hOpenBoxNonempty : ∀ lo hi : R3, (∀ i : Fin 3, lo i < hi i) → (openBox3 lo hi).Nonempty := by
    intro lo hi hlt
    refine ⟨BraidClosure.mkR3 ((lo 0 + hi 0) / 2) ((lo 1 + hi 1) / 2) ((lo 2 + hi 2) / 2), ?_⟩
    have h0 := hlt 0; have h1 := hlt 1; have h2 := hlt 2
    intro i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hMk0, hMk1, hMk2] <;>
      constructor <;> linarith

  have hBoxCellSet : ∀ lo hi : R3, polyCellSet (boxPolyCell lo hi) = closedBox3 lo hi := by
    intro lo hi
    ext x
    simp only [polyCellSet, boxPolyCell, closedBox3, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, hInnerMk, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h0b, h0a, h1b, h1a, h2b, h2a⟩ i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        constructor <;> linarith
    · intro hx
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

  have hSingleBoxPart : ∀ lo hi : R3, (∀ i : Fin 3, lo i < hi i) →
      IsPolyCellPartition (closedBox3 lo hi) [boxPolyCell lo hi] := by
    intro lo hi hlt
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      simp only [List.mem_singleton] at hH
      rw [hH, hBoxCellSet, hIntBoxEq]
      exact hOpenBoxNonempty lo hi hlt
    · intro i j hij
      exfalso
      have hi1 : i.val < 1 := i.isLt
      have hj1 : j.val < 1 := j.isLt
      exact hij (Fin.ext (by omega))
    · ext x
      simp [hBoxCellSet]

  have hBoxListPart : ∀ {α : Type} (L : List α) (lo hi : α → R3),
      L.Nodup →
      (∀ q ∈ L, ∀ i : Fin 3, lo q i < hi q i) →
      (∀ q₁ ∈ L, ∀ q₂ ∈ L, q₁ ≠ q₂ → Disjoint (openBox3 (lo q₁) (hi q₁)) (openBox3 (lo q₂) (hi q₂))) →
      let cells := L.map (fun q => boxPolyCell (lo q) (hi q))
      IsPolyCellPartition {x : R3 | ∃ q ∈ L, x ∈ closedBox3 (lo q) (hi q)} cells ∧
      (∀ H ∈ cells, ∃ q ∈ L, interior (polyCellSet H) = openBox3 (lo q) (hi q)) := by
    intro α L lo hi hNodup hlt hDisj cells
    have hCellInt : ∀ H ∈ cells, ∃ q ∈ L, interior (polyCellSet H) = openBox3 (lo q) (hi q) := by
      intro H hH
      rcases List.mem_map.mp hH with ⟨q, hq, rfl⟩
      exact ⟨q, hq, by rw [hBoxCellSet, hIntBoxEq]⟩
    refine ⟨⟨?_, ?_, ?_⟩, hCellInt⟩
    · intro H hH
      rcases hCellInt H hH with ⟨q, hq, hInt⟩
      rw [hInt]
      exact hOpenBoxNonempty (lo q) (hi q) (hlt q hq)
    · intro i j hij
      have hlen : cells.length = L.length := List.length_map _
      have hiL : i.val < L.length := hlen ▸ i.isLt
      have hjL : j.val < L.length := hlen ▸ j.isLt
      have hci : cells[i] = boxPolyCell (lo (L[i.val]'hiL)) (hi (L[i.val]'hiL)) := by
        change cells[i.val]'i.isLt = _
        exact List.getElem_map _
      have hcj : cells[j] = boxPolyCell (lo (L[j.val]'hjL)) (hi (L[j.val]'hjL)) := by
        change cells[j.val]'j.isLt = _
        exact List.getElem_map _
      have hne_idx : i.val ≠ j.val := Fin.val_ne_of_ne hij
      have hne_elem : L[i.val]'hiL ≠ L[j.val]'hjL := by
        intro hEq
        exact hne_idx ((hNodup.getElem_inj_iff).mp hEq)
      rw [hci, hcj, hBoxCellSet, hBoxCellSet, hIntBoxEq, hIntBoxEq]
      exact hDisj _ (List.getElem_mem hiL) _ (List.getElem_mem hjL) hne_elem
    · ext x
      simp only [cells, List.mem_map, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨q, hq, hxq⟩
        exact ⟨boxPolyCell (lo q) (hi q), ⟨q, hq, rfl⟩, by rwa [hBoxCellSet]⟩
      · rintro ⟨H, ⟨q, hq, rfl⟩, hxH⟩
        exact ⟨q, hq, by rwa [hBoxCellSet] at hxH⟩

  have hAppendPart : ∀ {X₁ X₂ : Set R3} {L₁ L₂ : List PolyCell3},
      IsPolyCellPartition X₁ L₁ →
      IsPolyCellPartition X₂ L₂ →
      (∀ H₁ ∈ L₁, ∀ H₂ ∈ L₂, Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))) →
      IsPolyCellPartition (X₁ ∪ X₂) (L₁ ++ L₂) := by
    intro X₁ X₂ L₁ L₂ hP₁ hP₂ hCross
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · exact hP₁.1 H h1
      · exact hP₂.1 H h2
    · intro i j hij
      have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
      have hi_len : i.val < L₁.length + L₂.length := by simpa [List.length_append] using i.isLt
      have hj_len : j.val < L₁.length + L₂.length := by simpa [List.length_append] using j.isLt
      by_cases hi1 : i.val < L₁.length
      · have hci : (L₁ ++ L₂)[i] = L₁[i.val]'hi1 := List.getElem_append_left hi1
        by_cases hj1 : j.val < L₁.length
        · have hcj : (L₁ ++ L₂)[j] = L₁[j.val]'hj1 := List.getElem_append_left hj1
          rw [hci, hcj]
          exact hP₁.2.1 ⟨i.val, hi1⟩ ⟨j.val, hj1⟩
            (fun h => hne (by have := congrArg Fin.val h; dsimp at this; exact this))
        · have hj2 : L₁.length ≤ j.val := Nat.le_of_not_lt hj1
          have hj_sub : j.val - L₁.length < L₂.length := by omega
          have hcj : (L₁ ++ L₂)[j] = L₂[j.val - L₁.length]'hj_sub := List.getElem_append_right hj2
          rw [hci, hcj]
          exact hCross _ (List.getElem_mem hi1) _ (List.getElem_mem hj_sub)
      · have hi2 : L₁.length ≤ i.val := Nat.le_of_not_lt hi1
        have hi_sub : i.val - L₁.length < L₂.length := by omega
        have hci : (L₁ ++ L₂)[i] = L₂[i.val - L₁.length]'hi_sub := List.getElem_append_right hi2
        by_cases hj1 : j.val < L₁.length
        · have hcj : (L₁ ++ L₂)[j] = L₁[j.val]'hj1 := List.getElem_append_left hj1
          rw [hci, hcj]
          exact (hCross _ (List.getElem_mem hj1) _ (List.getElem_mem hi_sub)).symm
        · have hj2 : L₁.length ≤ j.val := Nat.le_of_not_lt hj1
          have hj_sub : j.val - L₁.length < L₂.length := by omega
          have hcj : (L₁ ++ L₂)[j] = L₂[j.val - L₁.length]'hj_sub := List.getElem_append_right hj2
          rw [hci, hcj]
          exact hP₂.2.1 ⟨i.val - L₁.length, hi_sub⟩ ⟨j.val - L₁.length, hj_sub⟩
            (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
    · rw [hP₁.2.2, hP₂.2.2]
      ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append]
      constructor
      · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
        · exact ⟨H, Or.inl hH, hx⟩
        · exact ⟨H, Or.inr hH, hx⟩
      · rintro ⟨H, hH | hH, hx⟩
        · exact Or.inl ⟨H, hH, hx⟩
        · exact Or.inr ⟨H, hH, hx⟩

  
  let E_env : Fin 4 → Fin (2 * m) → Set R3 := fun s j =>
    rot90XY s.val '' {u : R3 | |u 0| ≤ c₁ + δ_x ∧
      Rm - 1 / 8 ≤ u 1 ∧ u 1 ≤ Rm + 17 / 4 ∧ |u 2 - cj j| ≤ 7 / 8}

  have hDisj_env : ∀ (s₁ s₂ : Fin 4) (j₁ j₂ : Fin (2 * m)), (s₁, j₁) ≠ (s₂, j₂) →
      Disjoint (E_env s₁ j₁) (E_env s₂ j₂) := by
    intro s₁ s₂ j₁ j₂ hne
    rw [Set.disjoint_left]
    rintro x ⟨u, ⟨_, hu1a, _, hu2⟩, rfl⟩ ⟨v, ⟨_, hv1a, _, hv2⟩, hEq⟩
    have hc1 := hcj_bounds j₁
    have hc2 := hcj_bounds j₂
    rcases abs_le.mp hu2 with ⟨hu2_lo, hu2_hi⟩
    rcases abs_le.mp hv2 with ⟨hv2_lo, hv2_hi⟩
    have hu1_pos : 31 / 8 ≤ u 1 := by linarith
    have hv1_pos : 31 / 8 ≤ v 1 := by linarith
    have hu2_abs_lo : -(Rm - 9 / 8) ≤ u 2 := by linarith
    have hu2_abs_hi : u 2 ≤ Rm - 9 / 8 := by linarith
    have hv2_abs_lo : -(Rm - 9 / 8) ≤ v 2 := by linarith
    have hv2_abs_hi : v 2 ≤ Rm - 9 / 8 := by linarith
    by_cases hs : s₁ = s₂
    · subst hs
      have huv : u = v := by
        have h := congrArg (rot90XY (4 - s₁.val % 4)) hEq
        rw [hRotLeftInv, hRotLeftInv] at h
        exact h.symm
      subst huv
      have hj_ne : j₁.val ≠ j₂.val := fun h => hne (congrArg (Prod.mk s₁) (Fin.ext h))
      rcases Nat.lt_or_gt_of_ne hj_ne with hlt | hgt
      · have hle : ((j₁.val + 1 : ℕ) : ℝ) ≤ (j₂.val : ℝ) := by exact_mod_cast hlt
        push_cast at hle
        dsimp only [cj] at hu2_lo hu2_hi hv2_lo hv2_hi
        linarith
      · have hle : ((j₂.val + 1 : ℕ) : ℝ) ≤ (j₁.val : ℝ) := by exact_mod_cast hgt
        push_cast at hle
        dsimp only [cj] at hu2_lo hu2_hi hv2_lo hv2_hi
        linarith
    · have h1 := congrArg (fun w : R3 => w 1) hEq
      have h2 := congrArg (fun w : R3 => w 2) hEq
      fin_cases s₁ <;> fin_cases s₂
      · exact hs rfl
      · dsimp only at h1 h2
        rcases hRotCases 1 v with ⟨h, _⟩ | ⟨_, h1'⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [omega; skip; omega; omega]
        rcases hRotCases 0 u with ⟨_, h0⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [skip; omega; omega; omega]
        rw [h1', h0, hMk1] at h1; linarith
      · dsimp only at h1 h2
        rcases hRotCases 2 v with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h2'⟩ | ⟨h, _⟩ <;> [omega; omega; skip; omega]
        rcases hRotCases 0 u with ⟨_, h0⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [skip; omega; omega; omega]
        rw [h2', h0, hMk1] at h1; linarith
      · dsimp only at h1 h2
        rcases hRotCases 3 v with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h3'⟩ <;> [omega; omega; omega; skip]
        rcases hRotCases 0 u with ⟨_, h0⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [skip; omega; omega; omega]
        rw [h3', h0, hMk1] at h1; linarith
      · dsimp only at h1 h2
        rcases hRotCases 0 v with ⟨_, h0⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [skip; omega; omega; omega]
        rcases hRotCases 1 u with ⟨h, _⟩ | ⟨_, h1'⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [omega; skip; omega; omega]
        rw [h0, h1', hMk2] at h2; linarith
      · exact hs rfl
      · dsimp only at h1 h2
        rcases hRotCases 2 v with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h2'⟩ | ⟨h, _⟩ <;> [omega; omega; skip; omega]
        rcases hRotCases 1 u with ⟨h, _⟩ | ⟨_, h1'⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [omega; skip; omega; omega]
        rw [h2', h1', hMk1, hMk1] at h1; linarith
      · dsimp only at h1 h2
        rcases hRotCases 3 v with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h3'⟩ <;> [omega; omega; omega; skip]
        rcases hRotCases 1 u with ⟨h, _⟩ | ⟨_, h1'⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [omega; skip; omega; omega]
        rw [h3', h1', hMk2, hMk2] at h2; linarith
      · dsimp only at h1 h2
        rcases hRotCases 0 v with ⟨_, h0⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [skip; omega; omega; omega]
        rcases hRotCases 2 u with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h2'⟩ | ⟨h, _⟩ <;> [omega; omega; skip; omega]
        rw [h0, h2', hMk1] at h1; linarith
      · dsimp only at h1 h2
        rcases hRotCases 1 v with ⟨h, _⟩ | ⟨_, h1'⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [omega; skip; omega; omega]
        rcases hRotCases 2 u with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h2'⟩ | ⟨h, _⟩ <;> [omega; omega; skip; omega]
        rw [h1', h2', hMk1, hMk1] at h1; linarith
      · exact hs rfl
      · dsimp only at h1 h2
        rcases hRotCases 3 v with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h3'⟩ <;> [omega; omega; omega; skip]
        rcases hRotCases 2 u with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h2'⟩ | ⟨h, _⟩ <;> [omega; omega; skip; omega]
        rw [h3', h2', hMk1, hMk1] at h1; linarith
      · dsimp only at h1 h2
        rcases hRotCases 0 v with ⟨_, h0⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [skip; omega; omega; omega]
        rcases hRotCases 3 u with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h3'⟩ <;> [omega; omega; omega; skip]
        rw [h0, h3', hMk2] at h2; linarith
      · dsimp only at h1 h2
        rcases hRotCases 1 v with ⟨h, _⟩ | ⟨_, h1'⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [omega; skip; omega; omega]
        rcases hRotCases 3 u with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h3'⟩ <;> [omega; omega; omega; skip]
        rw [h1', h3', hMk2, hMk2] at h2; linarith
      · dsimp only at h1 h2
        rcases hRotCases 2 v with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h2'⟩ | ⟨h, _⟩ <;> [omega; omega; skip; omega]
        rcases hRotCases 3 u with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h3'⟩ <;> [omega; omega; omega; skip]
        rw [h2', h3', hMk2, hMk2] at h2; linarith
      · exact hs rfl

  have hEnclSubEnv : ∀ (s : Fin 4) (j : Fin (2 * m)), spcSlabEnclDom c₁ Rm s j ⊆ E_env s j := by
    rintro s j _ ⟨u, ⟨hu0, hu1a, hu1b, hu2⟩, rfl⟩
    exact ⟨u, ⟨by linarith, by linarith, hu1b, le_of_lt hu2⟩, rfl⟩

  have hFatSubEnv : ∀ (s : Fin 4) (j : Fin (2 * m)), pcfFatSlabBox c₁ δ_x Rm s j ⊆ E_env s j := by
    rintro s j _ ⟨u, ⟨hu0, hu1a, hu1b, hu2⟩, rfl⟩
    exact ⟨u, ⟨hu0, hu1a, by linarith, by linarith⟩, rfl⟩

  have hDisj_encl : ∀ (s₁ s₂ : Fin 4) (j₁ j₂ : Fin (2 * m)), (s₁, j₁) ≠ (s₂, j₂) →
      Disjoint (spcSlabEnclDom c₁ Rm s₁ j₁) (spcSlabEnclDom c₁ Rm s₂ j₂) :=
    fun s₁ s₂ j₁ j₂ hne => (hDisj_env s₁ s₂ j₁ j₂ hne).mono (hEnclSubEnv s₁ j₁) (hEnclSubEnv s₂ j₂)

  have hDisj_fat : ∀ (s₁ s₂ : Fin 4) (j₁ j₂ : Fin (2 * m)), (s₁, j₁) ≠ (s₂, j₂) →
      Disjoint (pcfFatSlabBox c₁ δ_x Rm s₁ j₁) (pcfFatSlabBox c₁ δ_x Rm s₂ j₂) :=
    fun s₁ s₂ j₁ j₂ hne => (hDisj_env s₁ s₂ j₁ j₂ hne).mono (hFatSubEnv s₁ j₁) (hFatSubEnv s₂ j₂)

  
  have hSlabSetEqBox : ∀ (c r₁ r₂ c_sl w : ℝ),
      {u : R3 | |u 0| ≤ c ∧ r₁ ≤ u 1 ∧ u 1 ≤ r₂ ∧ |u 2 - c_sl| ≤ w} =
        closedBox3 (BraidClosure.mkR3 (-c) r₁ (c_sl - w))
                   (BraidClosure.mkR3 c r₂ (c_sl + w)) := by
    intro c r₁ r₂ c_sl w
    ext u
    simp only [closedBox3, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hu0, hu1a, hu1b, hu2⟩ i
      rcases abs_le.mp hu0 with ⟨h0a, h0b⟩
      rcases abs_le.mp hu2 with ⟨h2a, h2b⟩
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hMk0, hMk1, hMk2] <;>
        constructor <;> linarith
    · intro hu
      have h0 := hu 0; have h1 := hu 1; have h2 := hu 2
      simp only [hMk0, hMk1, hMk2] at h0 h1 h2
      exact ⟨abs_le.mpr ⟨h0.1, h0.2⟩, h1.1, h1.2, abs_le.mpr ⟨by linarith, by linarith⟩⟩

  have hOpenSlabSetEqBox : ∀ (c r₁ r₂ c_sl w : ℝ),
      {u : R3 | |u 0| < c ∧ r₁ < u 1 ∧ u 1 < r₂ ∧ |u 2 - c_sl| < w} =
        openBox3 (BraidClosure.mkR3 (-c) r₁ (c_sl - w))
                 (BraidClosure.mkR3 c r₂ (c_sl + w)) := by
    intro c r₁ r₂ c_sl w
    ext u
    simp only [openBox3, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hu0, hu1a, hu1b, hu2⟩ i
      rcases abs_lt.mp hu0 with ⟨h0a, h0b⟩
      rcases abs_lt.mp hu2 with ⟨h2a, h2b⟩
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hMk0, hMk1, hMk2] <;>
        constructor <;> linarith
    · intro hu
      have h0 := hu 0; have h1 := hu 1; have h2 := hu 2
      simp only [hMk0, hMk1, hMk2] at h0 h1 h2
      exact ⟨abs_lt.mpr ⟨h0.1, h0.2⟩, h1.1, h1.2, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

  let a_nar : Fin (2 * m) → R3 := fun j => BraidClosure.mkR3 (-c₁) Rm (cj j - 1 / 8)
  let b_nar : Fin (2 * m) → R3 := fun j => BraidClosure.mkR3 c₁ (Rm + 4) (cj j + 1 / 8)
  let a_wide : Fin (2 * m) → R3 := fun j => BraidClosure.mkR3 (-c₁) Rm (cj j - 5 / 32)
  let b_wide : Fin (2 * m) → R3 := fun j => BraidClosure.mkR3 c₁ (Rm + 4) (cj j + 5 / 32)
  let a_fat : Fin (2 * m) → R3 := fun j => BraidClosure.mkR3 (-(c₁ + δ_x)) (Rm - 1 / 8) (cj j - 5 / 32)
  let b_fat : Fin (2 * m) → R3 := fun j => BraidClosure.mkR3 (c₁ + δ_x) (Rm + 33 / 8) (cj j + 5 / 32)
  let a_exc : Fin (2 * m) → R3 := fun j => BraidClosure.mkR3 (-(c₁ + δ_x / 2)) (Rm - 1 / 16) (cj j - 1 / 8)
  let b_exc : Fin (2 * m) → R3 := fun j => BraidClosure.mkR3 (c₁ + δ_x / 2) (Rm + 65 / 16) (cj j + 1 / 8)

  let lo_nar : Fin 4 → Fin (2 * m) → R3 := fun s j => rotLo s.val (a_nar j) (b_nar j)
  let hi_nar : Fin 4 → Fin (2 * m) → R3 := fun s j => rotHi s.val (a_nar j) (b_nar j)
  let lo_wide : Fin 4 → Fin (2 * m) → R3 := fun s j => rotLo s.val (a_wide j) (b_wide j)
  let hi_wide : Fin 4 → Fin (2 * m) → R3 := fun s j => rotHi s.val (a_wide j) (b_wide j)
  let lo_fat : Fin 4 → Fin (2 * m) → R3 := fun s j => rotLo s.val (a_fat j) (b_fat j)
  let hi_fat : Fin 4 → Fin (2 * m) → R3 := fun s j => rotHi s.val (a_fat j) (b_fat j)
  let lo_exc : Fin 4 → Fin (2 * m) → R3 := fun s j => rotLo s.val (a_exc j) (b_exc j)
  let hi_exc : Fin 4 → Fin (2 * m) → R3 := fun s j => rotHi s.val (a_exc j) (b_exc j)

  have hNarEqBox : ∀ (s : Fin 4) (j : Fin (2 * m)),
      spcNarSlabDom c₁ Rm s j = closedBox3 (lo_nar s j) (hi_nar s j) := by
    intro s j
    unfold spcNarSlabDom eastMeridSlabDom
    change rot90XY s.val '' {x : R3 | |x 0| ≤ c₁ ∧ Rm ≤ x 1 ∧ x 1 ≤ Rm + 4 ∧ |x 2 - cj j| ≤ 1 / 8} = _
    rw [hSlabSetEqBox, hRotClosedBox]

  have hWideEqBox : ∀ (s : Fin 4) (j : Fin (2 * m)),
      spcWideSlabDom c₁ Rm s j = closedBox3 (lo_wide s j) (hi_wide s j) := by
    intro s j
    unfold spcWideSlabDom eastMeridSlabDom
    change rot90XY s.val '' {x : R3 | |x 0| ≤ c₁ ∧ Rm ≤ x 1 ∧ x 1 ≤ Rm + 4 ∧ |x 2 - cj j| ≤ 5 / 32} = _
    rw [hSlabSetEqBox, hRotClosedBox]

  have hFatEqBox : ∀ (s : Fin 4) (j : Fin (2 * m)),
      pcfFatSlabBox c₁ δ_x Rm s j = closedBox3 (lo_fat s j) (hi_fat s j) := by
    intro s j
    unfold pcfFatSlabBox
    change rot90XY s.val '' {u : R3 | |u 0| ≤ c₁ + δ_x ∧ Rm - 1 / 8 ≤ u 1 ∧ u 1 ≤ Rm + 33 / 8 ∧ |u 2 - cj j| ≤ 5 / 32} = _
    rw [hSlabSetEqBox, hRotClosedBox]

  have hExcEqBox : ∀ (s : Fin 4) (j : Fin (2 * m)),
      pcfNarExcBox c₁ δ_x Rm s j = closedBox3 (lo_exc s j) (hi_exc s j) := by
    intro s j
    unfold pcfNarExcBox
    change rot90XY s.val '' {u : R3 | |u 0| ≤ c₁ + δ_x / 2 ∧ Rm - 1 / 16 ≤ u 1 ∧ u 1 ≤ Rm + 65 / 16 ∧ |u 2 - cj j| ≤ 1 / 8} = _
    rw [hSlabSetEqBox, hRotClosedBox]

  have hLt_nar : ∀ (s : Fin 4) (j : Fin (2 * m)) (i : Fin 3), lo_nar s j i < hi_nar s j i := by
    intro s j
    refine hRotLt s.val (a_nar j) (b_nar j) fun i => ?_
    fin_cases i <;> simp only [a_nar, b_nar, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hMk0, hMk1, hMk2] <;> linarith

  have hLt_wide : ∀ (s : Fin 4) (j : Fin (2 * m)) (i : Fin 3), lo_wide s j i < hi_wide s j i := by
    intro s j
    refine hRotLt s.val (a_wide j) (b_wide j) fun i => ?_
    fin_cases i <;> simp only [a_wide, b_wide, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hMk0, hMk1, hMk2] <;> linarith

  have hLt_fat : ∀ (s : Fin 4) (j : Fin (2 * m)) (i : Fin 3), lo_fat s j i < hi_fat s j i := by
    intro s j
    refine hRotLt s.val (a_fat j) (b_fat j) fun i => ?_
    fin_cases i <;> simp only [a_fat, b_fat, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hMk0, hMk1, hMk2] <;> linarith

  have hLt_exc : ∀ (s : Fin 4) (j : Fin (2 * m)) (i : Fin 3), lo_exc s j i < hi_exc s j i := by
    intro s j
    refine hRotLt s.val (a_exc j) (b_exc j) fun i => ?_
    fin_cases i <;> simp only [a_exc, b_exc, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hMk0, hMk1, hMk2] <;> linarith

  have hFatSubWideCol : ∀ (s : Fin 4) (j : Fin (2 * m)),
      pcfFatSlabBox c₁ δ_x Rm s j ⊆ pcfWideExtCollarDom m c₁ δ_x Rm := by
    rintro s j _ ⟨u, ⟨hu0, hu1a, hu1b, hu2⟩, rfl⟩
    change |rot90XY s.val u 0| ≤ c₁ + δ_x ∧
      Rm - 1 / 8 ≤ max (|rot90XY s.val u 1|) (|rot90XY s.val u 2|) ∧
      max (|rot90XY s.val u 1|) (|rot90XY s.val u 2|) ≤ Rm + 33 / 8 ∧ _
    rw [hRot0, hRotMax]
    have hcj := hcj_bounds j
    rcases abs_le.mp hu2 with ⟨hu2_lo, hu2_hi⟩
    have hu1_pos : 0 < u 1 := by linarith
    have hu2_abs : |u 2| ≤ u 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hmax_eq : max (|u 1|) (|u 2|) = u 1 := by
      rw [abs_of_pos hu1_pos, max_eq_left hu2_abs]
    rw [hmax_eq]
    refine ⟨hu0, hu1a, hu1b, ?_⟩
    by_cases hc : c₁ ≤ |u 0|
    · exact Or.inl hc
    · by_cases hr1 : u 1 ≤ Rm
      · exact Or.inr (Or.inl hr1)
      · by_cases hr2 : Rm + 4 ≤ u 1
        · exact Or.inr (Or.inr (Or.inl hr2))
        · exact Or.inr (Or.inr (Or.inr ⟨s, j, u, ⟨by linarith, by linarith, by linarith, hu2⟩, rfl⟩))

  have hNarSubIntFat : ∀ (s : Fin 4) (j : Fin (2 * m)),
      spcNarSlabDom c₁ Rm s j ⊆ interior (pcfFatSlabBox c₁ δ_x Rm s j) := by
    intro s j
    rw [hFatEqBox, hIntBoxEq, ← hRotOpenBox, ← hOpenSlabSetEqBox]
    rintro _ ⟨u, ⟨hu0, hu1a, hu1b, hu2⟩, rfl⟩
    exact ⟨u, ⟨by linarith, by linarith, by linarith, by linarith⟩, rfl⟩

  have hExcSubIntFat : ∀ (s : Fin 4) (j : Fin (2 * m)),
      pcfNarExcBox c₁ δ_x Rm s j ⊆ interior (pcfFatSlabBox c₁ δ_x Rm s j) := by
    intro s j
    rw [hFatEqBox, hIntBoxEq, ← hRotOpenBox, ← hOpenSlabSetEqBox]
    rintro _ ⟨u, ⟨hu0, hu1a, hu1b, hu2⟩, rfl⟩
    exact ⟨u, ⟨by linarith, by linarith, by linarith, by linarith⟩, rfl⟩

  have hSlabBundle : ∀ (s : Fin 4) (j : Fin (2 * m)),
      IsCompact (spcNarSlabDom c₁ Rm s j) ∧
      (∃ cells : List PolyCell3, IsPolyCellPartition (spcNarSlabDom c₁ Rm s j) cells) ∧
      IsCompact (spcWideSlabDom c₁ Rm s j) ∧
      (∃ cells : List PolyCell3, IsPolyCellPartition (spcWideSlabDom c₁ Rm s j) cells) ∧
      IsCompact (pcfFatSlabBox c₁ δ_x Rm s j) ∧
      (∃ cells : List PolyCell3, IsPolyCellPartition (pcfFatSlabBox c₁ δ_x Rm s j) cells) ∧
      pcfFatSlabBox c₁ δ_x Rm s j ⊆ pcfWideExtCollarDom m c₁ δ_x Rm ∧
      spcNarSlabDom c₁ Rm s j ⊆ interior (pcfFatSlabBox c₁ δ_x Rm s j) := by
    intro s j
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hFatSubWideCol s j, hNarSubIntFat s j⟩
    · rw [hNarEqBox]; exact hCompactBox _ _
    · rw [hNarEqBox]; exact ⟨[boxPolyCell (lo_nar s j) (hi_nar s j)], hSingleBoxPart _ _ (hLt_nar s j)⟩
    · rw [hWideEqBox]; exact hCompactBox _ _
    · rw [hWideEqBox]; exact ⟨[boxPolyCell (lo_wide s j) (hi_wide s j)], hSingleBoxPart _ _ (hLt_wide s j)⟩
    · rw [hFatEqBox]; exact hCompactBox _ _
    · rw [hFatEqBox]; exact ⟨[boxPolyCell (lo_fat s j) (hi_fat s j)], hSingleBoxPart _ _ (hLt_fat s j)⟩

  
  have hComp_Xfat : IsCompact X_fat :=
    isCompact_iUnion fun s => isCompact_iUnion fun j => by
      rw [hFatEqBox]; exact hCompactBox _ _

  have hComp_Knar : IsCompact K_nar_all :=
    isCompact_iUnion fun s => isCompact_iUnion fun j => by
      rw [hExcEqBox]; exact hCompactBox _ _

  have hKnar_sub : K_nar_all ⊆ interior X_fat := by
    intro x hx
    simp only [K_nar_all, Set.mem_iUnion] at hx
    rcases hx with ⟨s, j, hxsj⟩
    have hSubFat : pcfFatSlabBox c₁ δ_x Rm s j ⊆ X_fat := fun y hy =>
      Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨j, hy⟩⟩
    exact interior_mono hSubFat (hExcSubIntFat s j hxsj)

  let Idx : Type := Fin 4 × Fin (2 * m)
  let L_idx : List Idx := (Finset.univ : Finset Idx).toList
  have hNodup_idx : L_idx.Nodup := Finset.nodup_toList _
  have hMem_idx : ∀ p : Idx, p ∈ L_idx := fun p => Finset.mem_toList.mpr (Finset.mem_univ p)

  have hPart_Xfat : ∃ cells_Xfat : List PolyCell3, IsPolyCellPartition X_fat cells_Xfat := by
    obtain ⟨hPart, _⟩ := hBoxListPart L_idx (fun p => lo_fat p.1 p.2) (fun p => hi_fat p.1 p.2)
      hNodup_idx (fun p _ => hLt_fat p.1 p.2)
      (fun p₁ _ p₂ _ hne => by
        refine (hDisj_fat p₁.1 p₂.1 p₁.2 p₂.2 hne).mono ?_ ?_
        · rw [hFatEqBox, ← hIntBoxEq]; exact interior_subset
        · rw [hFatEqBox, ← hIntBoxEq]; exact interior_subset)
    have hEqSet : X_fat = {x : R3 | ∃ p ∈ L_idx, x ∈ closedBox3 (lo_fat p.1 p.2) (hi_fat p.1 p.2)} := by
      ext x
      simp only [X_fat, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨s, j, hx⟩; rw [hFatEqBox] at hx; exact ⟨(s, j), hMem_idx (s, j), hx⟩
      · rintro ⟨⟨s, j⟩, _, hx⟩; rw [← hFatEqBox] at hx; exact ⟨s, j, hx⟩
    rw [← hEqSet] at hPart
    exact ⟨_, hPart⟩

  have hExcSubFat : ∀ (s : Fin 4) (j : Fin (2 * m)),
      pcfNarExcBox c₁ δ_x Rm s j ⊆ pcfFatSlabBox c₁ δ_x Rm s j :=
    fun s j => Set.Subset.trans (hExcSubIntFat s j) interior_subset

  have hDisj_exc : ∀ (s₁ s₂ : Fin 4) (j₁ j₂ : Fin (2 * m)), (s₁, j₁) ≠ (s₂, j₂) →
      Disjoint (pcfNarExcBox c₁ δ_x Rm s₁ j₁) (pcfNarExcBox c₁ δ_x Rm s₂ j₂) :=
    fun s₁ s₂ j₁ j₂ hne => (hDisj_fat s₁ s₂ j₁ j₂ hne).mono (hExcSubFat s₁ j₁) (hExcSubFat s₂ j₂)

  have hPart_Knar : ∃ cells_Knar : List PolyCell3, IsPolyCellPartition K_nar_all cells_Knar := by
    obtain ⟨hPart, _⟩ := hBoxListPart L_idx (fun p => lo_exc p.1 p.2) (fun p => hi_exc p.1 p.2)
      hNodup_idx (fun p _ => hLt_exc p.1 p.2)
      (fun p₁ _ p₂ _ hne => by
        refine (hDisj_exc p₁.1 p₂.1 p₁.2 p₂.2 hne).mono ?_ ?_
        · rw [hExcEqBox, ← hIntBoxEq]; exact interior_subset
        · rw [hExcEqBox, ← hIntBoxEq]; exact interior_subset)
    have hEqSet : K_nar_all = {x : R3 | ∃ p ∈ L_idx, x ∈ closedBox3 (lo_exc p.1 p.2) (hi_exc p.1 p.2)} := by
      ext x
      simp only [K_nar_all, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨s, j, hx⟩; rw [hExcEqBox] at hx; exact ⟨(s, j), hMem_idx (s, j), hx⟩
      · rintro ⟨⟨s, j⟩, _, hx⟩; rw [← hExcEqBox] at hx; exact ⟨s, j, hx⟩
    rw [← hEqSet] at hPart
    exact ⟨_, hPart⟩

  have hInt_Knar_eq : interior K_nar_all =
      ⋃ (s : Fin 4) (j : Fin (2 * m)), interior (pcfNarExcBox c₁ δ_x Rm s j) := by
    let A : Idx → Set R3 := fun p => pcfNarExcBox c₁ δ_x Rm p.1 p.2
    have hUnionIdx : K_nar_all = ⋃ p : Idx, A p := by
      ext x
      simp only [K_nar_all, A, Set.mem_iUnion]
      exact ⟨fun ⟨s, j, hx⟩ => ⟨(s, j), hx⟩, fun ⟨⟨s, j⟩, hx⟩ => ⟨s, j, hx⟩⟩
    apply Set.Subset.antisymm
    · intro x hx_int
      rw [hUnionIdx] at hx_int
      rcases Set.mem_iUnion.mp (interior_subset hx_int) with ⟨p₀, hxp₀⟩
      let S_other : Set Idx := {q : Idx | q ≠ p₀}
      let C_other : Set R3 := ⋃ q ∈ S_other, A q
      have hCl_A : ∀ q : Idx, IsClosed (A q) := fun q => by
        dsimp only [A]; rw [hExcEqBox]; exact hClosedBox _ _
      have hCl_other : IsClosed C_other :=
        (Set.toFinite S_other).isClosed_biUnion fun q _ => hCl_A q
      have hx_not_other : x ∉ C_other := by
        intro hmem
        simp only [C_other, Set.mem_iUnion] at hmem
        rcases hmem with ⟨q, hq_ne, hxq⟩
        exact Set.disjoint_left.mp (hDisj_exc p₀.1 q.1 p₀.2 q.2 (Ne.symm hq_ne)) hxp₀ hxq
      let O : Set R3 := interior (⋃ p : Idx, A p) ∩ C_otherᶜ
      have hOpen_O : IsOpen O := isOpen_interior.inter hCl_other.isOpen_compl
      have hO_sub : O ⊆ A p₀ := by
        rintro y ⟨hy_int, hy_not⟩
        rcases Set.mem_iUnion.mp (interior_subset hy_int) with ⟨q, hyq⟩
        by_cases hqp : q = p₀
        · rwa [← hqp]
        · exfalso; exact hy_not (Set.mem_biUnion hqp hyq)
      have hx_int0 : x ∈ interior (A p₀) := interior_maximal hO_sub hOpen_O ⟨hx_int, hx_not_other⟩
      exact Set.mem_iUnion.mpr ⟨p₀.1, Set.mem_iUnion.mpr ⟨p₀.2, hx_int0⟩⟩
    · intro x hx
      simp only [Set.mem_iUnion] at hx
      rcases hx with ⟨s, j, hx_int⟩
      exact interior_mono (fun y hy => Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨j, hy⟩⟩) hx_int

  have hShellInterKnar : oneHandleShellDom c₁ Rm (Rm + 4) ∩ interior K_nar_all = U_all := by
    rw [hInt_Knar_eq]
    have hPerSlab : ∀ (s : Fin 4) (j : Fin (2 * m)),
        oneHandleShellDom c₁ Rm (Rm + 4) ∩ interior (pcfNarExcBox c₁ δ_x Rm s j) =
          spcOpenNarSlabDom c₁ Rm s j := by
      intro s j
      rw [hExcEqBox, hIntBoxEq, ← hRotOpenBox, ← hOpenSlabSetEqBox]
      ext x
      constructor
      · rintro ⟨⟨hx0, hxr1, hxr2⟩, ⟨u, ⟨_, hu1a, _, hu2⟩, rfl⟩⟩
        rw [hRot0] at hx0
        rw [hRotMax] at hxr1 hxr2
        have hcj := hcj_bounds j
        rcases abs_lt.mp hu2 with ⟨hu2_lo, hu2_hi⟩
        have hu1_pos : 0 < u 1 := by linarith
        have hu2_abs : |u 2| ≤ u 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hmax_eq : max (|u 1|) (|u 2|) = u 1 := by
          rw [abs_of_pos hu1_pos, max_eq_left hu2_abs]
        rw [hmax_eq] at hxr1 hxr2
        exact ⟨u, ⟨hx0, hxr1, hxr2, hu2⟩, rfl⟩
      · rintro ⟨u, ⟨hu0, hu1a, hu1b, hu2⟩, rfl⟩
        have hcj := hcj_bounds j
        rcases abs_lt.mp hu2 with ⟨hu2_lo, hu2_hi⟩
        have hu1_pos : 0 < u 1 := by linarith
        have hu2_abs : |u 2| ≤ u 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hmax_eq : max (|u 1|) (|u 2|) = u 1 := by
          rw [abs_of_pos hu1_pos, max_eq_left hu2_abs]
        refine ⟨⟨?_, ?_, ?_⟩, ⟨u, ⟨by linarith, by linarith, by linarith, hu2⟩, rfl⟩⟩
        · rwa [hRot0]
        · rw [hRotMax, hmax_eq]; exact hu1a
        · rw [hRotMax, hmax_eq]; exact hu1b
    ext x
    simp only [U_all, Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨hxD, s, j, hxI⟩
      refine ⟨s, j, ?_⟩
      rw [← hPerSlab s j]
      exact ⟨hxD, hxI⟩
    · rintro ⟨s, j, hxU⟩
      rw [← hPerSlab s j] at hxU
      exact ⟨hxU.1, s, j, hxU.2⟩

  
  let picFrameSet : ℝ → ℝ → ℝ → ℝ → Set R3 := fun x0_lo x0_hi r_in r_out =>
    {x : R3 | x0_lo ≤ x 0 ∧ x 0 ≤ x0_hi ∧ r_in ≤ max (|x 1|) (|x 2|) ∧ max (|x 1|) (|x 2|) ≤ r_out}

  have hPicFramePart : ∀ (x0_lo x0_hi r_in r_out : ℝ),
      x0_lo < x0_hi → 0 < r_in → r_in < r_out →
      IsClosed (picFrameSet x0_lo x0_hi r_in r_out) ∧
      ∃ cells : List PolyCell3,
        IsPolyCellPartition (picFrameSet x0_lo x0_hi r_in r_out) cells ∧
        ∀ H ∈ cells, ∀ x ∈ interior (polyCellSet H),
          x0_lo < x 0 ∧ x 0 < x0_hi ∧ r_in < max (|x 1|) (|x 2|) ∧ max (|x 1|) (|x 2|) < r_out := by
    intro x0_lo x0_hi r_in r_out hx0 hr_pos hr_lt
    have hClosed : IsClosed (picFrameSet x0_lo x0_hi r_in r_out) := by
      have hEq : picFrameSet x0_lo x0_hi r_in r_out =
          {x : R3 | x0_lo ≤ x 0} ∩ ({x : R3 | x 0 ≤ x0_hi} ∩
            ({x : R3 | r_in ≤ max (|x 1|) (|x 2|)} ∩ {x : R3 | max (|x 1|) (|x 2|) ≤ r_out})) := by
        ext x; rfl
      rw [hEq]
      exact (isClosed_le continuous_const (hContCoord 0)).inter
        ((isClosed_le (hContCoord 0) continuous_const).inter
          ((isClosed_le continuous_const hContMax12).inter
            (isClosed_le hContMax12 continuous_const)))
    let pfLo : Fin 4 → R3 := fun q =>
      match q.val with
      | 0 => BraidClosure.mkR3 x0_lo r_in (-r_out)
      | 1 => BraidClosure.mkR3 x0_lo (-r_out) (-r_out)
      | 2 => BraidClosure.mkR3 x0_lo (-r_in) r_in
      | _ => BraidClosure.mkR3 x0_lo (-r_in) (-r_out)
    let pfHi : Fin 4 → R3 := fun q =>
      match q.val with
      | 0 => BraidClosure.mkR3 x0_hi r_out r_out
      | 1 => BraidClosure.mkR3 x0_hi (-r_in) r_out
      | 2 => BraidClosure.mkR3 x0_hi r_in r_out
      | _ => BraidClosure.mkR3 x0_hi r_in (-r_in)
    have hPfLt : ∀ q ∈ List.finRange 4, ∀ i : Fin 3, pfLo q i < pfHi q i := by
      intro q _ i
      fin_cases q <;> dsimp only [pfLo, pfHi] <;>
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hMk0, hMk1, hMk2] <;> linarith
    have hPfDisj : ∀ q₁ ∈ List.finRange 4, ∀ q₂ ∈ List.finRange 4, q₁ ≠ q₂ →
        Disjoint (openBox3 (pfLo q₁) (pfHi q₁)) (openBox3 (pfLo q₂) (pfHi q₂)) := by
      intro q₁ _ q₂ _ hne
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have h1a := hx1 1; have h1b := hx1 2
      have h2a := hx2 1; have h2b := hx2 2
      fin_cases q₁ <;> fin_cases q₂ <;>
        dsimp only [pfLo, pfHi] at h1a h1b h2a h2b <;>
        simp only [hMk1, hMk2] at h1a h1b h2a h2b
      · exact hne rfl
      · linarith
      · linarith
      · linarith
      · linarith
      · exact hne rfl
      · linarith
      · linarith
      · linarith
      · linarith
      · exact hne rfl
      · linarith
      · linarith
      · linarith
      · linarith
      · exact hne rfl
    obtain ⟨hPart, hCellInt⟩ := hBoxListPart (List.finRange 4) pfLo pfHi (List.nodup_finRange 4) hPfLt hPfDisj
    have hSetEq : picFrameSet x0_lo x0_hi r_in r_out =
        {x : R3 | ∃ q ∈ List.finRange 4, x ∈ closedBox3 (pfLo q) (pfHi q)} := by
      ext x
      simp only [picFrameSet, Set.mem_ofPred_eq, List.mem_finRange, true_and]
      constructor
      · rintro ⟨hx0a, hx0b, hm_lo, hm_hi⟩
        have hx1_abs : |x 1| ≤ r_out := le_trans (le_max_left _ _) hm_hi
        have hx2_abs : |x 2| ≤ r_out := le_trans (le_max_right _ _) hm_hi
        rcases abs_le.mp hx1_abs with ⟨hx1a, hx1b⟩
        rcases abs_le.mp hx2_abs with ⟨hx2a, hx2b⟩
        by_cases h1 : r_in ≤ |x 1|
        · rcases le_abs.mp h1 with h1_pos | h1_neg
          · refine ⟨⟨0, by decide⟩, fun i => ?_⟩
            dsimp only [pfLo, pfHi]
            fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hMk0, hMk1, hMk2] <;>
              constructor <;> linarith
          · refine ⟨⟨1, by decide⟩, fun i => ?_⟩
            dsimp only [pfLo, pfHi]
            fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hMk0, hMk1, hMk2] <;>
              constructor <;> linarith
        · have h1_lt : |x 1| < r_in := not_le.mp h1
          rcases abs_lt.mp h1_lt with ⟨hx1_in_lo, hx1_in_hi⟩
          have h2 : r_in ≤ |x 2| := by
            rcases le_max_iff.mp hm_lo with h | h
            · linarith
            · exact h
          rcases le_abs.mp h2 with h2_pos | h2_neg
          · refine ⟨⟨2, by decide⟩, fun i => ?_⟩
            dsimp only [pfLo, pfHi]
            fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hMk0, hMk1, hMk2] <;>
              constructor <;> linarith
          · refine ⟨⟨3, by decide⟩, fun i => ?_⟩
            dsimp only [pfLo, pfHi]
            fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hMk0, hMk1, hMk2] <;>
              constructor <;> linarith
      · rintro ⟨q, hxq⟩
        have h0 := hxq 0; have h1 := hxq 1; have h2 := hxq 2
        fin_cases q <;> dsimp only [pfLo, pfHi] at h0 h1 h2 <;>
          simp only [hMk0, hMk1, hMk2] at h0 h1 h2
        · exact ⟨h0.1, h0.2, le_trans (by linarith [le_abs_self (x 1)]) (le_max_left _ _),
            max_le (abs_le.mpr ⟨by linarith, h1.2⟩) (abs_le.mpr ⟨h2.1, h2.2⟩)⟩
        · exact ⟨h0.1, h0.2, le_trans (by linarith [neg_le_abs (x 1)]) (le_max_left _ _),
            max_le (abs_le.mpr ⟨h1.1, by linarith⟩) (abs_le.mpr ⟨h2.1, h2.2⟩)⟩
        · exact ⟨h0.1, h0.2, le_trans (by linarith [le_abs_self (x 2)]) (le_max_right _ _),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, h2.2⟩)⟩
        · exact ⟨h0.1, h0.2, le_trans (by linarith [neg_le_abs (x 2)]) (le_max_right _ _),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨h2.1, by linarith⟩)⟩
    rw [← hSetEq] at hPart
    refine ⟨hClosed, _, hPart, fun H hH x hx => ?_⟩
    rcases hCellInt H hH with ⟨q, _, hIntEq⟩
    rw [hIntEq] at hx
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    fin_cases q <;> dsimp only [pfLo, pfHi] at h0 h1 h2 <;>
      simp only [hMk0, hMk1, hMk2] at h0 h1 h2
    · exact ⟨h0.1, h0.2, lt_of_lt_of_le (by linarith [le_abs_self (x 1)]) (le_max_left _ _),
        max_lt (abs_lt.mpr ⟨by linarith, h1.2⟩) (abs_lt.mpr ⟨h2.1, h2.2⟩)⟩
    · exact ⟨h0.1, h0.2, lt_of_lt_of_le (by linarith [neg_le_abs (x 1)]) (le_max_left _ _),
        max_lt (abs_lt.mpr ⟨h1.1, by linarith⟩) (abs_lt.mpr ⟨h2.1, h2.2⟩)⟩
    · exact ⟨h0.1, h0.2, lt_of_lt_of_le (by linarith [le_abs_self (x 2)]) (le_max_right _ _),
        max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, h2.2⟩)⟩
    · exact ⟨h0.1, h0.2, lt_of_lt_of_le (by linarith [neg_le_abs (x 2)]) (le_max_right _ _),
        max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨h2.1, by linarith⟩)⟩

  obtain ⟨hCl_endPos, cells_endPos, hPart_endPos, hInt_endPos⟩ :=
    hPicFramePart c₁ (c₁ + δ_x) (Rm - 1 / 8) (Rm + 33 / 8) (by linarith) (by linarith) (by linarith)
  obtain ⟨hCl_endNeg, cells_endNeg, hPart_endNeg, hInt_endNeg⟩ :=
    hPicFramePart (-(c₁ + δ_x)) (-c₁) (Rm - 1 / 8) (Rm + 33 / 8) (by linarith) (by linarith) (by linarith)

  have hEndUnionEq : pcfEndStratumDom c₁ δ_x Rm =
      picFrameSet c₁ (c₁ + δ_x) (Rm - 1 / 8) (Rm + 33 / 8) ∪
      picFrameSet (-(c₁ + δ_x)) (-c₁) (Rm - 1 / 8) (Rm + 33 / 8) := by
    ext x
    simp only [pcfEndStratumDom, picFrameSet, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨hc_lo, hc_hi, hr_lo, hr_hi⟩
      rcases abs_le.mp hc_hi with ⟨hx0_lo, hx0_hi⟩
      rcases le_abs.mp hc_lo with hx0_pos | hx0_neg
      · exact Or.inl ⟨hx0_pos, hx0_hi, hr_lo, hr_hi⟩
      · exact Or.inr ⟨hx0_lo, by linarith, hr_lo, hr_hi⟩
    · rintro (⟨hx0a, hx0b, hr_lo, hr_hi⟩ | ⟨hx0a, hx0b, hr_lo, hr_hi⟩)
      · exact ⟨by linarith [le_abs_self (x 0)], abs_le.mpr ⟨by linarith, hx0b⟩, hr_lo, hr_hi⟩
      · exact ⟨by linarith [neg_le_abs (x 0)], abs_le.mpr ⟨hx0a, by linarith⟩, hr_lo, hr_hi⟩

  let cells_end : List PolyCell3 := cells_endPos ++ cells_endNeg
  have hPart_end : IsPolyCellPartition (pcfEndStratumDom c₁ δ_x Rm) cells_end := by
    rw [hEndUnionEq]
    refine hAppendPart hPart_endPos hPart_endNeg fun H₁ hH₁ H₂ hH₂ => ?_
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [(hInt_endPos H₁ hH₁ x hx1).1, (hInt_endNeg H₂ hH₂ x hx2).2.1]

  have hInt_end : ∀ H ∈ cells_end, ∀ x ∈ interior (polyCellSet H), c₁ < |x 0| := by
    intro H hH x hx
    rcases List.mem_append.mp hH with h1 | h2
    · linarith [(hInt_endPos H h1 x hx).1, le_abs_self (x 0)]
    · linarith [(hInt_endNeg H h2 x hx).2.1, neg_le_abs (x 0)]

  have hCl_end : IsClosed (pcfEndStratumDom c₁ δ_x Rm) := by
    rw [hEndUnionEq]; exact hCl_endPos.union hCl_endNeg

  have hInEq : pcfInAnnStratumDom c₁ Rm = picFrameSet (-c₁) c₁ (Rm - 1 / 8) Rm := by
    ext x; simp [pcfInAnnStratumDom, picFrameSet, abs_le, and_assoc]

  obtain ⟨hCl_in0, cells_in, hPart_in0, hInt_in0⟩ :=
    hPicFramePart (-c₁) c₁ (Rm - 1 / 8) Rm (by linarith) (by linarith) (by linarith)
  have hCl_in : IsClosed (pcfInAnnStratumDom c₁ Rm) := by rwa [hInEq]
  have hPart_in : IsPolyCellPartition (pcfInAnnStratumDom c₁ Rm) cells_in := by rwa [hInEq]
  have hInt_in : ∀ H ∈ cells_in, ∀ x ∈ interior (polyCellSet H),
      |x 0| < c₁ ∧ max (|x 1|) (|x 2|) < Rm := by
    intro H hH x hx
    obtain ⟨h1, h2, _, h4⟩ := hInt_in0 H hH x hx
    exact ⟨abs_lt.mpr ⟨h1, h2⟩, h4⟩

  have hOutEq : pcfOutAnnStratumDom c₁ Rm = picFrameSet (-c₁) c₁ (Rm + 4) (Rm + 33 / 8) := by
    ext x; simp [pcfOutAnnStratumDom, picFrameSet, abs_le, and_assoc]

  obtain ⟨hCl_out0, cells_out, hPart_out0, hInt_out0⟩ :=
    hPicFramePart (-c₁) c₁ (Rm + 4) (Rm + 33 / 8) (by linarith) (by linarith) (by linarith)
  have hCl_out : IsClosed (pcfOutAnnStratumDom c₁ Rm) := by rwa [hOutEq]
  have hPart_out : IsPolyCellPartition (pcfOutAnnStratumDom c₁ Rm) cells_out := by rwa [hOutEq]
  have hInt_out : ∀ H ∈ cells_out, ∀ x ∈ interior (polyCellSet H),
      |x 0| < c₁ ∧ Rm + 4 < max (|x 1|) (|x 2|) := by
    intro H hH x hx
    obtain ⟨h1, h2, h3, _⟩ := hInt_out0 H hH x hx
    exact ⟨abs_lt.mpr ⟨h1, h2⟩, h3⟩

  let D_nar_all : Set R3 := ⋃ (s : Fin 4) (j : Fin (2 * m)), spcNarSlabDom c₁ Rm s j
  obtain ⟨hPart_nar0, hInt_nar0⟩ :=
    hBoxListPart L_idx (fun p => lo_nar p.1 p.2) (fun p => hi_nar p.1 p.2)
      hNodup_idx (fun p _ => hLt_nar p.1 p.2)
      (fun p₁ _ p₂ _ hne => by
        refine (hDisj_fat p₁.1 p₂.1 p₁.2 p₂.2 hne).mono ?_ ?_
        · exact Set.Subset.trans (by rw [← hIntBoxEq, ← hNarEqBox]; exact interior_subset)
            (Set.Subset.trans (hNarSubIntFat p₁.1 p₁.2) interior_subset)
        · exact Set.Subset.trans (by rw [← hIntBoxEq, ← hNarEqBox]; exact interior_subset)
            (Set.Subset.trans (hNarSubIntFat p₂.1 p₂.2) interior_subset))
  let cells_nar : List PolyCell3 := L_idx.map (fun p => boxPolyCell (lo_nar p.1 p.2) (hi_nar p.1 p.2))
  have hDnarEq : D_nar_all = {x : R3 | ∃ p ∈ L_idx, x ∈ closedBox3 (lo_nar p.1 p.2) (hi_nar p.1 p.2)} := by
    ext x
    simp only [D_nar_all, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, j, hx⟩; rw [hNarEqBox] at hx; exact ⟨(s, j), hMem_idx (s, j), hx⟩
    · rintro ⟨⟨s, j⟩, _, hx⟩; rw [← hNarEqBox] at hx; exact ⟨s, j, hx⟩
  have hPart_nar : IsPolyCellPartition D_nar_all cells_nar := by rwa [← hDnarEq] at hPart_nar0
  have hInt_nar : ∀ H ∈ cells_nar, ∀ x ∈ interior (polyCellSet H),
      |x 0| < c₁ ∧ Rm < max (|x 1|) (|x 2|) ∧ max (|x 1|) (|x 2|) < Rm + 4 := by
    intro H hH x hx
    rcases hInt_nar0 H hH with ⟨p, _, hIntEq⟩
    rw [hIntEq] at hx
    have hx_rot : x ∈ rot90XY p.1.val '' openBox3 (a_nar p.2) (b_nar p.2) := by
      rwa [hRotOpenBox]
    rcases hx_rot with ⟨u, hu, rfl⟩
    rw [← hOpenSlabSetEqBox] at hu
    rcases hu with ⟨hu0, hu1a, hu1b, hu2⟩
    have hcj := hcj_bounds p.2
    rcases abs_lt.mp hu2 with ⟨hu2_lo, hu2_hi⟩
    have hu1_pos : 0 < u 1 := by linarith
    have hu2_abs : |u 2| ≤ u 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hmax_eq : max (|u 1|) (|u 2|) = u 1 := by
      rw [abs_of_pos hu1_pos, max_eq_left hu2_abs]
    rw [hRot0, hRotMax, hmax_eq]
    exact ⟨hu0, hu1a, hu1b⟩

  have hWideBounds : ∀ (s : Fin 4) (j : Fin (2 * m)), ∀ x ∈ spcWideSlabDom c₁ Rm s j,
      |x 0| ≤ c₁ ∧ Rm ≤ max (|x 1|) (|x 2|) ∧ max (|x 1|) (|x 2|) ≤ Rm + 4 := by
    rintro s j _ ⟨u, ⟨hu0, hu1a, hu1b, hu2⟩, rfl⟩
    have hcj := hcj_bounds j
    rcases abs_le.mp hu2 with ⟨hu2_lo, hu2_hi⟩
    have hu1_pos : 0 < u 1 := by linarith
    have hu2_abs : |u 2| ≤ u 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hmax_eq : max (|u 1|) (|u 2|) = u 1 := by
      rw [abs_of_pos hu1_pos, max_eq_left hu2_abs]
    rw [hRot0, hRotMax, hmax_eq]
    exact ⟨hu0, hu1a, hu1b⟩

  have hNarSubWide : ∀ (s : Fin 4) (j : Fin (2 * m)),
      spcNarSlabDom c₁ Rm s j ⊆ spcWideSlabDom c₁ Rm s j := by
    rintro s j _ ⟨u, ⟨hu0, hu1a, hu1b, hu2⟩, rfl⟩
    exact ⟨u, ⟨hu0, hu1a, hu1b, le_trans hu2 (by norm_num)⟩, rfl⟩

  have hExtUnionEq : spcExtCollarDom m c₁ δ_x Rm =
      ((pcfEndStratumDom c₁ δ_x Rm ∪ pcfInAnnStratumDom c₁ Rm) ∪ pcfOutAnnStratumDom c₁ Rm) ∪
      D_nar_all := by
    ext x
    simp only [spcExtCollarDom, pcfEndStratumDom, pcfInAnnStratumDom, pcfOutAnnStratumDom,
      D_nar_all, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro ⟨hx0, hr_lo, hr_hi, hdisj⟩
      by_cases hc : c₁ ≤ |x 0|
      · exact Or.inl (Or.inl (Or.inl ⟨hc, hx0, hr_lo, hr_hi⟩))
      · have hc_le : |x 0| ≤ c₁ := le_of_lt (not_le.mp hc)
        rcases hdisj with hc' | hr_in | hr_out | ⟨s, j, hxn⟩
        · exact absurd hc' hc
        · exact Or.inl (Or.inl (Or.inr ⟨hc_le, hr_lo, hr_in⟩))
        · exact Or.inl (Or.inr ⟨hc_le, hr_out, hr_hi⟩)
        · exact Or.inr ⟨s, j, hxn⟩
    · rintro (((⟨hc_lo, hc_hi, hr_lo, hr_hi⟩ | ⟨hc_le, hr_lo, hr_in⟩) | ⟨hc_le, hr_out, hr_hi⟩) | ⟨s, j, hxn⟩)
      · exact ⟨hc_hi, hr_lo, hr_hi, Or.inl hc_lo⟩
      · exact ⟨by linarith, hr_lo, by linarith, Or.inr (Or.inl hr_in)⟩
      · exact ⟨by linarith, by linarith, hr_hi, Or.inr (Or.inr (Or.inl hr_out))⟩
      · obtain ⟨hx0, hxr1, hxr2⟩ := hWideBounds s j x (hNarSubWide s j hxn)
        exact ⟨by linarith, by linarith, by linarith, Or.inr (Or.inr (Or.inr ⟨s, j, hxn⟩))⟩

  have hPart_ext : ∃ cells_ext : List PolyCell3, IsPolyCellPartition (spcExtCollarDom m c₁ δ_x Rm) cells_ext := by
    have hP_EI : IsPolyCellPartition
        (pcfEndStratumDom c₁ δ_x Rm ∪ pcfInAnnStratumDom c₁ Rm) (cells_end ++ cells_in) := by
      refine hAppendPart hPart_end hPart_in fun H₁ hH₁ H₂ hH₂ => ?_
      rw [Set.disjoint_left]; intro x hx1 hx2
      linarith [hInt_end H₁ hH₁ x hx1, (hInt_in H₂ hH₂ x hx2).1]
    have hP_EIO : IsPolyCellPartition
        ((pcfEndStratumDom c₁ δ_x Rm ∪ pcfInAnnStratumDom c₁ Rm) ∪ pcfOutAnnStratumDom c₁ Rm)
        ((cells_end ++ cells_in) ++ cells_out) := by
      refine hAppendPart hP_EI hPart_out fun H₁ hH₁ H₂ hH₂ => ?_
      rw [Set.disjoint_left]; intro x hx1 hx2
      obtain ⟨ho0, ho_rad⟩ := hInt_out H₂ hH₂ x hx2
      rcases List.mem_append.mp hH₁ with h1 | h2
      · linarith [hInt_end H₁ h1 x hx1]
      · linarith [(hInt_in H₁ h2 x hx1).2]
    have hP_all : IsPolyCellPartition
        (((pcfEndStratumDom c₁ δ_x Rm ∪ pcfInAnnStratumDom c₁ Rm) ∪ pcfOutAnnStratumDom c₁ Rm) ∪ D_nar_all)
        (((cells_end ++ cells_in) ++ cells_out) ++ cells_nar) := by
      refine hAppendPart hP_EIO hPart_nar fun H₁ hH₁ H₂ hH₂ => ?_
      rw [Set.disjoint_left]; intro x hx1 hx2
      obtain ⟨hn0, hn_lo, hn_hi⟩ := hInt_nar H₂ hH₂ x hx2
      rcases List.mem_append.mp hH₁ with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · linarith [hInt_end H₁ h1 x hx1]
        · linarith [(hInt_in H₁ h2 x hx1).2]
      · linarith [(hInt_out H₁ h3 x hx1).2]
    rw [← hExtUnionEq] at hP_all
    exact ⟨_, hP_all⟩

  have hExt_sub_wide : spcExtCollarDom m c₁ δ_x Rm ⊆ pcfWideExtCollarDom m c₁ δ_x Rm := by
    rintro x ⟨hx0, hr_lo, hr_hi, hdisj⟩
    refine ⟨hx0, hr_lo, hr_hi, ?_⟩
    rcases hdisj with h1 | h2 | h3 | ⟨s, j, hxn⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr ⟨s, j, hNarSubWide s j hxn⟩))

  have hWide_union : pcfWideExtCollarDom m c₁ δ_x Rm =
      ((pcfEndStratumDom c₁ δ_x Rm ∪ pcfInAnnStratumDom c₁ Rm) ∪ pcfOutAnnStratumDom c₁ Rm) ∪
      (⋃ (s : Fin 4) (j : Fin (2 * m)), spcWideSlabDom c₁ Rm s j) := by
    ext x
    simp only [pcfWideExtCollarDom, pcfEndStratumDom, pcfInAnnStratumDom, pcfOutAnnStratumDom,
      Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro ⟨hx0, hr_lo, hr_hi, hdisj⟩
      by_cases hc : c₁ ≤ |x 0|
      · exact Or.inl (Or.inl (Or.inl ⟨hc, hx0, hr_lo, hr_hi⟩))
      · have hc_le : |x 0| ≤ c₁ := le_of_lt (not_le.mp hc)
        rcases hdisj with hc' | hr_in | hr_out | ⟨s, j, hxw⟩
        · exact absurd hc' hc
        · exact Or.inl (Or.inl (Or.inr ⟨hc_le, hr_lo, hr_in⟩))
        · exact Or.inl (Or.inr ⟨hc_le, hr_out, hr_hi⟩)
        · exact Or.inr ⟨s, j, hxw⟩
    · rintro (((⟨hc_lo, hc_hi, hr_lo, hr_hi⟩ | ⟨hc_le, hr_lo, hr_in⟩) | ⟨hc_le, hr_out, hr_hi⟩) | ⟨s, j, hxw⟩)
      · exact ⟨hc_hi, hr_lo, hr_hi, Or.inl hc_lo⟩
      · exact ⟨by linarith, hr_lo, by linarith, Or.inr (Or.inl hr_in)⟩
      · exact ⟨by linarith, by linarith, hr_hi, Or.inr (Or.inr (Or.inl hr_out))⟩
      · obtain ⟨hx0, hxr1, hxr2⟩ := hWideBounds s j x hxw
        exact ⟨by linarith, by linarith, by linarith, Or.inr (Or.inr (Or.inr ⟨s, j, hxw⟩))⟩

  
  have hInt_x0_lt : ∀ {S : Set R3}, (∀ z ∈ S, |z 0| ≤ c₁) → ∀ x ∈ interior S, |x 0| < c₁ := by
    intro S hS x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hsub : Metric.ball x ε ⊆ S := Set.Subset.trans hball interior_subset
    let σ₀ : ℝ := if 0 ≤ x 0 then 1 else -1
    have hσ_sq : σ₀ ^ 2 = 1 := by dsimp only [σ₀]; split_ifs <;> norm_num
    let z : R3 := BraidClosure.mkR3 (x 0 + σ₀ * (ε / 2)) (x 1) (x 2)
    have hz_in : z ∈ S := hsub (hDistLt_of_sq hε (by
      simp only [z, hMk0, hMk1, hMk2]
      calc (x 0 + σ₀ * (ε / 2) - x 0) ^ 2 + (x 1 - x 1) ^ 2 + (x 2 - x 2) ^ 2
          = σ₀ ^ 2 * (ε / 2) ^ 2 := by ring
        _ = (ε / 2) ^ 2 := by rw [hσ_sq, one_mul]
        _ < ε ^ 2 := by nlinarith))
    have hz0 : |z 0| ≤ c₁ := hS z hz_in
    simp only [z, hMk0] at hz0
    dsimp only [σ₀] at hz0
    by_cases hx0_nn : 0 ≤ x 0
    · simp only [hx0_nn, ↓reduceIte] at hz0
      rw [abs_of_nonneg hx0_nn]
      linarith [le_abs_self (x 0 + 1 * (ε / 2))]
    · simp only [hx0_nn, ↓reduceIte] at hz0
      have hx0_neg : x 0 < 0 := not_le.mp hx0_nn
      rw [abs_of_neg hx0_neg]
      linarith [neg_le_abs (x 0 + -1 * (ε / 2))]

  have hInt_rad_open : ∀ {S : Set R3},
      (∀ z ∈ S, Rm ≤ max (|z 1|) (|z 2|) ∧ max (|z 1|) (|z 2|) ≤ Rm + 4) →
      ∀ x ∈ interior S, Rm < max (|x 1|) (|x 2|) ∧ max (|x 1|) (|x 2|) < Rm + 4 := by
    intro S hS x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hsub : Metric.ball x ε ⊆ S := Set.Subset.trans hball interior_subset
    let M_x : ℝ := max (|x 1|) (|x 2|)
    have hMx_ge : Rm ≤ M_x := (hS x (interior_subset hx)).1
    have hMx_pos : 0 < M_x := by linarith
    let δ : ℝ := min (ε / (4 * M_x)) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (div_pos hε (by linarith)) (by norm_num)
    have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
    have hδ_Mx_le : δ * M_x ≤ ε / 4 := by
      have hle : δ ≤ ε / (4 * M_x) := min_le_left _ _
      calc δ * M_x ≤ (ε / (4 * M_x)) * M_x := mul_le_mul_of_nonneg_right hle (le_of_lt hMx_pos)
        _ = ε / 4 := by field_simp [ne_of_gt hMx_pos]
    have hx1_sq : (x 1) ^ 2 ≤ M_x ^ 2 := by
      have h1 : |x 1| ≤ M_x := le_max_left _ _
      have h0 : 0 ≤ |x 1| := abs_nonneg _
      have hsq : |x 1| ^ 2 ≤ M_x ^ 2 := by nlinarith
      rwa [sq_abs] at hsq
    have hx2_sq : (x 2) ^ 2 ≤ M_x ^ 2 := by
      have h2 : |x 2| ≤ M_x := le_max_right _ _
      have h0 : 0 ≤ |x 2| := abs_nonneg _
      have hsq : |x 2| ^ 2 ≤ M_x ^ 2 := by nlinarith
      rwa [sq_abs] at hsq
    have hδMx_nonneg : 0 ≤ δ * M_x := mul_nonneg (le_of_lt hδ_pos) (le_of_lt hMx_pos)
    let z_minus : R3 := BraidClosure.mkR3 (x 0) ((1 - δ) * x 1) ((1 - δ) * x 2)
    let z_plus : R3 := BraidClosure.mkR3 (x 0) ((1 + δ) * x 1) ((1 + δ) * x 2)
    have hz_minus_in : z_minus ∈ S := hsub (hDistLt_of_sq hε (by
      simp only [z_minus, hMk0, hMk1, hMk2]
      calc (x 0 - x 0) ^ 2 + ((1 - δ) * x 1 - x 1) ^ 2 + ((1 - δ) * x 2 - x 2) ^ 2
          = δ ^ 2 * ((x 1) ^ 2 + (x 2) ^ 2) := by ring
        _ ≤ δ ^ 2 * (2 * M_x ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg δ)
        _ = 2 * (δ * M_x) ^ 2 := by ring
        _ ≤ 2 * (ε / 4) ^ 2 := by nlinarith
        _ < ε ^ 2 := by nlinarith))
    have hz_plus_in : z_plus ∈ S := hsub (hDistLt_of_sq hε (by
      simp only [z_plus, hMk0, hMk1, hMk2]
      calc (x 0 - x 0) ^ 2 + ((1 + δ) * x 1 - x 1) ^ 2 + ((1 + δ) * x 2 - x 2) ^ 2
          = δ ^ 2 * ((x 1) ^ 2 + (x 2) ^ 2) := by ring
        _ ≤ δ ^ 2 * (2 * M_x ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg δ)
        _ = 2 * (δ * M_x) ^ 2 := by ring
        _ ≤ 2 * (ε / 4) ^ 2 := by nlinarith
        _ < ε ^ 2 := by nlinarith))
    have h1m_pos : 0 < 1 - δ := by linarith
    have h1p_pos : 0 < 1 + δ := by linarith
    have hMax_minus : max (|z_minus 1|) (|z_minus 2|) = (1 - δ) * M_x := by
      simp only [z_minus, hMk1, hMk2, abs_mul, abs_of_pos h1m_pos]
      exact (mul_max_of_nonneg (|x 1|) (|x 2|) (le_of_lt h1m_pos)).symm
    have hMax_plus : max (|z_plus 1|) (|z_plus 2|) = (1 + δ) * M_x := by
      simp only [z_plus, hMk1, hMk2, abs_mul, abs_of_pos h1p_pos]
      exact (mul_max_of_nonneg (|x 1|) (|x 2|) (le_of_lt h1p_pos)).symm
    have hlo_z := (hS z_minus hz_minus_in).1
    have hhi_z := (hS z_plus hz_plus_in).2
    rw [hMax_minus] at hlo_z
    rw [hMax_plus] at hhi_z
    have hδMx_pos : 0 < δ * M_x := mul_pos hδ_pos hMx_pos
    exact ⟨by linarith, by linarith⟩

  have hDisj_EI : Disjoint (interior (pcfEndStratumDom c₁ δ_x Rm))
      (interior (pcfInAnnStratumDom c₁ Rm)) := by
    rw [Set.disjoint_left]
    intro x hxE hxI
    have hc_ge : c₁ ≤ |x 0| := (interior_subset hxE).1
    have hc_lt : |x 0| < c₁ := hInt_x0_lt (fun _ hz => hz.1) x hxI
    linarith

  have hDisj_EIO : Disjoint
      (interior (pcfEndStratumDom c₁ δ_x Rm ∪ pcfInAnnStratumDom c₁ Rm))
      (interior (pcfOutAnnStratumDom c₁ Rm)) := by
    rw [Set.disjoint_left]
    intro x hxEI hxO
    have hc_lt : |x 0| < c₁ := hInt_x0_lt (fun _ hz => hz.1) x hxO
    have hr_ge : Rm + 4 ≤ max (|x 1|) (|x 2|) := (interior_subset hxO).2.1
    rcases interior_subset hxEI with hxE | hxI
    · linarith [hxE.1]
    · linarith [hxI.2.2]

  have hDisj_EIOS : Disjoint
      (interior ((pcfEndStratumDom c₁ δ_x Rm ∪ pcfInAnnStratumDom c₁ Rm) ∪ pcfOutAnnStratumDom c₁ Rm))
      (interior (⋃ (s : Fin 4) (j : Fin (2 * m)), spcWideSlabDom c₁ Rm s j)) := by
    rw [Set.disjoint_left]
    intro x hxEIO hxS
    have hS_sub : ∀ z ∈ (⋃ (s : Fin 4) (j : Fin (2 * m)), spcWideSlabDom c₁ Rm s j),
        |z 0| ≤ c₁ ∧ Rm ≤ max (|z 1|) (|z 2|) ∧ max (|z 1|) (|z 2|) ≤ Rm + 4 := by
      intro z hz
      simp only [Set.mem_iUnion] at hz
      rcases hz with ⟨s, j, hzsj⟩
      exact hWideBounds s j z hzsj
    have hc_lt : |x 0| < c₁ := hInt_x0_lt (fun z hz => (hS_sub z hz).1) x hxS
    obtain ⟨hr_gt, hr_lt⟩ := hInt_rad_open (fun z hz => (hS_sub z hz).2) x hxS
    rcases interior_subset hxEIO with (hxE | hxI) | hxO
    · linarith [hxE.1]
    · linarith [hxI.2.2]
    · linarith [hxO.2.1]

  have hComp_Ctwo : IsCompact (shellCollarTwoDom c₁ δ_x Rm) := by
    have hCl_Ctwo : IsClosed (shellCollarTwoDom c₁ δ_x Rm) := by
      have hEq : shellCollarTwoDom c₁ δ_x Rm =
          {x : R3 | |x 0| ≤ c₁ + δ_x} ∩
            ({x : R3 | Rm - 1 / 8 ≤ max (|x 1|) (|x 2|)} ∩
              ({x : R3 | max (|x 1|) (|x 2|) ≤ Rm + 4 + 1 / 8} ∩
                ({x : R3 | c₁ - δ_x ≤ |x 0|} ∪
                  ({x : R3 | max (|x 1|) (|x 2|) ≤ Rm + 1 / 8} ∪
                    {x : R3 | Rm + 4 - 1 / 8 ≤ max (|x 1|) (|x 2|)})))) := by
        ext x; rfl
      rw [hEq]
      exact (isClosed_le hContAbs0 continuous_const).inter
        ((isClosed_le continuous_const hContMax12).inter
          ((isClosed_le hContMax12 continuous_const).inter
            ((isClosed_le continuous_const hContAbs0).union
              ((isClosed_le hContMax12 continuous_const).union
                (isClosed_le continuous_const hContMax12)))))
    let B_two : ℝ := Rm + 5
    refine IsCompact.of_isClosed_subset
      (hCompactBox (BraidClosure.mkR3 (-B_two) (-B_two) (-B_two))
                   (BraidClosure.mkR3 B_two B_two B_two)) hCl_Ctwo ?_
    rintro x ⟨hx0, _, hxr_hi, _⟩ i
    have hx1_abs : |x 1| ≤ Rm + 4 + 1 / 8 := le_trans (le_max_left _ _) hxr_hi
    have hx2_abs : |x 2| ≤ Rm + 4 + 1 / 8 := le_trans (le_max_right _ _) hxr_hi
    rcases abs_le.mp hx0 with ⟨hx0a, hx0b⟩
    rcases abs_le.mp hx1_abs with ⟨hx1a, hx1b⟩
    rcases abs_le.mp hx2_abs with ⟨hx2a, hx2b⟩
    fin_cases i <;> simp only [B_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hMk0, hMk1, hMk2] <;>
      constructor <;> linarith

  have hOutBdry_sub_Ctwo : spcShellOuterBdry c₁ Rm ⊆ interior (shellCollarTwoDom c₁ δ_x Rm) := by
    let U_two : Set R3 := {x : R3 | |x 0| < c₁ + δ_x ∧
      Rm - 1 / 8 < max (|x 1|) (|x 2|) ∧ max (|x 1|) (|x 2|) < Rm + 4 + 1 / 8 ∧
      (c₁ - δ_x < |x 0| ∨ max (|x 1|) (|x 2|) < Rm + 1 / 8 ∨
        Rm + 4 - 1 / 8 < max (|x 1|) (|x 2|))}
    have hOpen_Utwo : IsOpen U_two := by
      have hEq : U_two =
          {x : R3 | |x 0| < c₁ + δ_x} ∩
            ({x : R3 | Rm - 1 / 8 < max (|x 1|) (|x 2|)} ∩
              ({x : R3 | max (|x 1|) (|x 2|) < Rm + 4 + 1 / 8} ∩
                ({x : R3 | c₁ - δ_x < |x 0|} ∪
                  ({x : R3 | max (|x 1|) (|x 2|) < Rm + 1 / 8} ∪
                    {x : R3 | Rm + 4 - 1 / 8 < max (|x 1|) (|x 2|)})))) := by
        ext x; rfl
      rw [hEq]
      exact (isOpen_lt hContAbs0 continuous_const).inter
        ((isOpen_lt continuous_const hContMax12).inter
          ((isOpen_lt hContMax12 continuous_const).inter
            ((isOpen_lt continuous_const hContAbs0).union
              ((isOpen_lt hContMax12 continuous_const).union
                (isOpen_lt continuous_const hContMax12)))))
    have hSub_Ctwo : U_two ⊆ shellCollarTwoDom c₁ δ_x Rm := by
      rintro x ⟨h1, h2, h3, h4⟩
      exact ⟨le_of_lt h1, le_of_lt h2, le_of_lt h3,
        h4.imp le_of_lt (fun h => h.imp le_of_lt le_of_lt)⟩
    refine Set.Subset.trans ?_ (interior_maximal hSub_Ctwo hOpen_Utwo)
    rintro x ⟨⟨hx0, hxr_lo, hxr_hi⟩, hbdry⟩
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    rcases hbdry with h0_eq | hr_eq | hr_eq
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))

  exact ⟨hDisj_encl, hDisj_fat, hSlabBundle,
    hComp_Xfat, hPart_Xfat, hComp_Knar, hPart_Knar, hKnar_sub, hShellInterKnar,
    ⟨hCl_end, cells_end, hPart_end⟩,
    ⟨hCl_in, cells_in, hPart_in⟩,
    ⟨hCl_out, cells_out, hPart_out⟩,
    hPart_ext, hExt_sub_wide, hWide_union,
    hDisj_EI, hDisj_EIO, hDisj_EIOS,
    hComp_Ctwo, hOutBdry_sub_Ctwo⟩


theorem four_stratum_wide_collar_map_and_injectivity (_hTK : PAOrientedToolkitProp)
    (hRestrPull :
      (∀ (X Y : Set R3) (cells_X : List PolyCell3) (F : R3 → R3),
        IsPolyCellPartition X cells_X → X ⊆ Y → IsPiecewiseAffineMapOn Y F →
        IsPiecewiseAffineMapOn X F) ∧
      (∀ (X : Set R3) (A A_inv : R3 →ᵃ[ℝ] R3) (F : R3 → R3),
        (∀ x : R3, A_inv (A x) = x) → (∀ y : R3, A (A_inv y) = y) →
        IsPiecewiseAffineMapOn X (F ∘ A) → IsPiecewiseAffineMapOn (A '' X) F))
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h_tilde h_tilde_inv : R3 → R3)
    (hCont_ht : Continuous h_tilde)
    (hOpen_ht : IsOpen (h_tilde '' Set.univ))
    (hCont_inv : ContinuousOn h_tilde_inv (h_tilde '' Set.univ))
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hPA_ht : ∀ N : ℕ, 1 ≤ N →
      IsPiecewiseAffineMapOn
        {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N : ℝ) ∧ |x 2| ≤ (N : ℝ)} h_tilde)
    (m : ℕ) (hm : 1 ≤ m)
    (B_m B_m1 : Set R3) (cells_Bm cells_Bm1 cells_Wm : List PolyCell3)
    (α_m α_m_inv α_m1 α_m1_inv β_sh β_sh_inv : R3 → R3)
    (Pi_m : R3 → ℝ × ℝ)
    (G_slab : Fin 4 → Fin (2 * m) → R3 → R3)
    (hCut_m : IsOneHandleTightAnnulusCut η h_tilde h_tilde_inv m B_m cells_Bm α_m α_m_inv)
    (hCut_m1 : IsOneHandleTightAnnulusCut η h_tilde h_tilde_inv (m + 1) B_m1 cells_Bm1 α_m1 α_m1_inv)
    (hShell : IsShellCollarAndClampedPA η h_tilde h_tilde_inv m B_m B_m1 α_m α_m1
      cells_Wm β_sh β_sh_inv Pi_m)
    (hSlabs : ∀ (s : Fin 4) (j : Fin (2 * m)),
      IsEastMeridionalWideSlab η (h_tilde ∘ rot90XY s.val) m
        (B_m1 \ (interior B_m ∪
          h_tilde '' {x : R3 | |x 0| = 1 - (3 / 4 : ℝ) * η ∧ max (|x 1|) (|x 2|) < (4 * m : ℝ)}))
        (α_m ∘ rot90XY s.val) (α_m1 ∘ rot90XY s.val)
        (-(4 * m : ℝ) + (4 * j.val : ℝ) + 2)
        (fun x => G_slab s j (rot90XY s.val x)))
    (hDisj_encl : ∀ (s₁ s₂ : Fin 4) (j₁ j₂ : Fin (2 * m)), (s₁, j₁) ≠ (s₂, j₂) →
      Disjoint (spcSlabEnclDom (1 - (3 / 4 : ℝ) * η) (4 * m : ℝ) s₁ j₁)
               (spcSlabEnclDom (1 - (3 / 4 : ℝ) * η) (4 * m : ℝ) s₂ j₂))
    (hDisj_wide : ∀ (s₁ s₂ : Fin 4) (j₁ j₂ : Fin (2 * m)), (s₁, j₁) ≠ (s₂, j₂) →
      Disjoint (spcWideSlabDom (1 - (3 / 4 : ℝ) * η) (4 * m : ℝ) s₁ j₁)
               (spcWideSlabDom (1 - (3 / 4 : ℝ) * η) (4 * m : ℝ) s₂ j₂))
    (hComp_wide : ∀ (s : Fin 4) (j : Fin (2 * m)),
      IsCompact (spcWideSlabDom (1 - (3 / 4 : ℝ) * η) (4 * m : ℝ) s j))
    (hStrata :
      let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
      let δ_x : ℝ := η / 16
      let Rm : ℝ := (4 * m : ℝ)
      (IsClosed (pcfEndStratumDom c₁ δ_x Rm) ∧
        ∃ cells : List PolyCell3, IsPolyCellPartition (pcfEndStratumDom c₁ δ_x Rm) cells) ∧
      (IsClosed (pcfInAnnStratumDom c₁ Rm) ∧
        ∃ cells : List PolyCell3, IsPolyCellPartition (pcfInAnnStratumDom c₁ Rm) cells) ∧
      (IsClosed (pcfOutAnnStratumDom c₁ Rm) ∧
        ∃ cells : List PolyCell3, IsPolyCellPartition (pcfOutAnnStratumDom c₁ Rm) cells) ∧
      pcfWideExtCollarDom m c₁ δ_x Rm =
        ((pcfEndStratumDom c₁ δ_x Rm ∪ pcfInAnnStratumDom c₁ Rm) ∪ pcfOutAnnStratumDom c₁ Rm) ∪
        (⋃ (s : Fin 4) (j : Fin (2 * m)), spcWideSlabDom c₁ Rm s j) ∧
      Disjoint (interior (pcfEndStratumDom c₁ δ_x Rm)) (interior (pcfInAnnStratumDom c₁ Rm)) ∧
      Disjoint (interior (pcfEndStratumDom c₁ δ_x Rm ∪ pcfInAnnStratumDom c₁ Rm))
               (interior (pcfOutAnnStratumDom c₁ Rm)) ∧
      Disjoint (interior ((pcfEndStratumDom c₁ δ_x Rm ∪ pcfInAnnStratumDom c₁ Rm) ∪
                          pcfOutAnnStratumDom c₁ Rm))
               (interior (⋃ (s : Fin 4) (j : Fin (2 * m)), spcWideSlabDom c₁ Rm s j))) :
    let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
    let δ_x : ℝ := η / 16
    let Rm : ℝ := (4 * m : ℝ)
    let W_m : Set R3 := B_m1 \ (interior B_m ∪
      h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1|) (|x 2|) < Rm})
    let D_nar_all : Set R3 := ⋃ (s : Fin 4) (j : Fin (2 * m)), spcNarSlabDom c₁ Rm s j
    (∀ (s : Fin 4) (j : Fin (2 * m)),
      IsPiecewiseAffineMapOn (spcWideSlabDom c₁ Rm s j) (G_slab s j) ∧
      G_slab s j '' spcWideSlabDom c₁ Rm s j ⊆ h_tilde '' spcSlabEnclDom c₁ Rm s j) ∧
    ∃ B_wide : R3 → R3,
      IsPiecewiseAffineMapOn (pcfWideExtCollarDom m c₁ δ_x Rm) B_wide ∧
      Set.InjOn B_wide (pcfWideExtCollarDom m c₁ δ_x Rm) ∧
      (∀ x ∈ pcfWideExtCollarDom m c₁ δ_x Rm, c₁ ≤ |x 0| → B_wide x = h_tilde x) ∧
      (∀ x ∈ pcfWideExtCollarDom m c₁ δ_x Rm, |x 0| ≤ c₁ → max (|x 1|) (|x 2|) ≤ Rm → B_wide x = α_m x) ∧
      (∀ x ∈ pcfWideExtCollarDom m c₁ δ_x Rm, |x 0| ≤ c₁ → Rm + 4 ≤ max (|x 1|) (|x 2|) → B_wide x = α_m1 x) ∧
      (∀ (s : Fin 4) (j : Fin (2 * m)), ∀ x ∈ spcWideSlabDom c₁ Rm s j, B_wide x = G_slab s j x) ∧
      (∀ x ∈ pcfWideExtCollarDom m c₁ δ_x Rm,
        B_wide x ∈ W_m ↔ x ∈ oneHandleShellDom c₁ Rm (Rm + 4)) ∧
      (∀ x ∈ spcExtCollarDom m c₁ δ_x Rm,
        x ∈ shellCollarTwoDom c₁ δ_x Rm → x ∉ D_nar_all → β_sh x = B_wide x) :=
by
  classical
  intro c₁ δ_x Rm W_m D_nar_all
  have hc₁_def : c₁ = 1 - (3 / 4 : ℝ) * η := rfl
  have hδx_def : δ_x = η / 16 := rfl
  have hRm_def : Rm = (4 * m : ℝ) := rfl
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2
  have hδx_pos : 0 < δ_x := by rw [hδx_def]; linarith
  have hc₁_pos : 0 < c₁ := by rw [hc₁_def]; linarith
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hRm_ge4 : (4 : ℝ) ≤ Rm := by rw [hRm_def]; linarith
  have hRm4 : (4 * (m + 1 : ℕ) : ℝ) = Rm + 4 := by rw [hRm_def]; push_cast; ring

  obtain ⟨_, _, _, _, _, _, _, _, hPL_αm, _, hαm_eq_ht, _, hαm_lt_c1, _, hαm_int_Bm,
      _, _, hαm_drift⟩ := hCut_m
  obtain ⟨_, _, _, hBm1_sub_core, _, _, _, hBm1_inv_rad, hPL_αm1, _, hαm1_eq_ht, _,
      hαm1_lt_c1, hαm1_in_Bm1, _, _, _, hαm1_drift⟩ := hCut_m1
  obtain ⟨_, _, _, hWm_bdry_eq, _, _, _, _, hβ_ht, hβ_αm, hβ_αm1, _⟩ := hShell
  obtain ⟨⟨hCl_E, cells_E, hPart_E⟩, ⟨hCl_I, cells_I, hPart_I⟩, ⟨hCl_O, cells_O, hPart_O⟩,
      hWide_union, hDisj_EI, hDisj_EIO, hDisj_EIOS⟩ := hStrata

  have hLeft_αm : ∀ x ∈ oneHandleAnnCollarDom c₁ δ_x Rm (1 / 8), α_m_inv (α_m x) = x :=
    hPL_αm.2.2.2.2.1
  have hLeft_αm1 :
      ∀ x ∈ oneHandleAnnCollarDom c₁ δ_x (4 * (m + 1 : ℕ) : ℝ) (1 / 8),
        α_m1_inv (α_m1 x) = x :=
    hPL_αm1.2.2.2.2.1

  have hRotXY_0 : ∀ x : R3, Nat.iterate rot90Once 0 x = x := fun _ => rfl
  have hRotXY_1 : ∀ x : R3, Nat.iterate rot90Once 1 x = rot90Once x := fun _ => rfl
  have hRotXY_2 : ∀ x : R3, Nat.iterate rot90Once 2 x = rot90Once (rot90Once x) := fun _ => rfl
  have hRotXY_3 : ∀ x : R3,
      Nat.iterate rot90Once 3 x = rot90Once (rot90Once (rot90Once x)) := fun _ => rfl

  let rot90OnceLin : R3 →ₗ[ℝ] R3 := {
    toFun := rot90Once
    map_add' := fun x y => by
      ext i; fin_cases i <;> simp [rot90Once, BraidClosure.mkR3, PiLp.add_apply] <;> ring
    map_smul' := fun r x => by
      ext i; fin_cases i <;> simp [rot90Once, BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul] <;> ring
  }
  let rot90Aff : ℕ → (R3 →ᵃ[ℝ] R3) := fun k =>
    if k % 4 = 0 then LinearMap.id.toAffineMap
    else if k % 4 = 1 then rot90OnceLin.toAffineMap
    else if k % 4 = 2 then (rot90OnceLin.comp rot90OnceLin).toAffineMap
    else (rot90OnceLin.comp (rot90OnceLin.comp rot90OnceLin)).toAffineMap

  have hRotAff_eq : ∀ (k : ℕ) (x : R3), rot90Aff k x = rot90XY k x := by
    intro k x
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h | h | h | h <;>
      (dsimp only [rot90Aff, rot90XY]; rw [h];
       simp [rot90OnceLin, hRotXY_0, hRotXY_1, hRotXY_2, hRotXY_3])

  have hRot_left : ∀ (k : ℕ) (x : R3), rot90XY (4 - k % 4) (rot90XY k x) = x := by
    intro k x
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · have h' : (4 - k % 4) % 4 = 0 := by omega
      dsimp only [rot90XY]; rw [h', h, hRotXY_0, hRotXY_0]
    · have h' : (4 - k % 4) % 4 = 3 := by omega
      dsimp only [rot90XY]; rw [h', h, hRotXY_1, hRotXY_3]
      ext i; fin_cases i <;> dsimp [rot90Once, BraidClosure.mkR3] <;> ring
    · have h' : (4 - k % 4) % 4 = 2 := by omega
      dsimp only [rot90XY]; rw [h', h, hRotXY_2, hRotXY_2]
      ext i; fin_cases i <;> dsimp [rot90Once, BraidClosure.mkR3] <;> ring
    · have h' : (4 - k % 4) % 4 = 1 := by omega
      dsimp only [rot90XY]; rw [h', h, hRotXY_3, hRotXY_1]
      ext i; fin_cases i <;> dsimp [rot90Once, BraidClosure.mkR3] <;> ring

  have hRot_right : ∀ (k : ℕ) (x : R3), rot90XY k (rot90XY (4 - k % 4) x) = x := by
    intro k x
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · have h' : (4 - k % 4) % 4 = 0 := by omega
      dsimp only [rot90XY]; rw [h', h, hRotXY_0, hRotXY_0]
    · have h' : (4 - k % 4) % 4 = 3 := by omega
      dsimp only [rot90XY]; rw [h', h, hRotXY_3, hRotXY_1]
      ext i; fin_cases i <;> dsimp [rot90Once, BraidClosure.mkR3] <;> ring
    · have h' : (4 - k % 4) % 4 = 2 := by omega
      dsimp only [rot90XY]; rw [h', h, hRotXY_2, hRotXY_2]
      ext i; fin_cases i <;> dsimp [rot90Once, BraidClosure.mkR3] <;> ring
    · have h' : (4 - k % 4) % 4 = 1 := by omega
      dsimp only [rot90XY]; rw [h', h, hRotXY_1, hRotXY_3]
      ext i; fin_cases i <;> dsimp [rot90Once, BraidClosure.mkR3] <;> ring

  have hRot_0 : ∀ (k : ℕ) (x : R3), (rot90XY k x) 0 = x 0 := by
    intro k x
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h | h | h | h <;>
      (dsimp only [rot90XY]; rw [h];
       simp [hRotXY_0, hRotXY_1, hRotXY_2, hRotXY_3, rot90Once, BraidClosure.mkR3])

  have hRot_max : ∀ (k : ℕ) (x : R3),
      max (|(rot90XY k x) 1|) (|(rot90XY k x) 2|) = max (|x 1|) (|x 2|) := by
    intro k x
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · dsimp only [rot90XY]; rw [h, hRotXY_0]
    · dsimp only [rot90XY]; rw [h, hRotXY_1]; dsimp [rot90Once, BraidClosure.mkR3]
      rw [abs_neg, max_comm]
    · dsimp only [rot90XY]; rw [h, hRotXY_2]; dsimp [rot90Once, BraidClosure.mkR3]
      rw [abs_neg, abs_neg]
    · dsimp only [rot90XY]; rw [h, hRotXY_3]; dsimp [rot90Once, BraidClosure.mkR3]
      rw [neg_neg, abs_neg, max_comm]

  have hPA_congr : ∀ {X : Set R3} {f g : R3 → R3},
      Set.EqOn g f X → IsPiecewiseAffineMapOn X f → IsPiecewiseAffineMapOn X g := by
    intro X f g hEq ⟨hCont, cells, hPart, hAff⟩
    refine ⟨hCont.congr hEq, cells, hPart, fun H hH => ?_⟩
    obtain ⟨A_H, hA⟩ := hAff H hH
    refine ⟨A_H, (hEq.mono ?_).trans hA⟩
    intro x hx
    rw [hPart.2.2]
    exact ⟨H, hH, hx⟩

  have hSlabs_wide : ∀ (s : Fin 4) (j : Fin (2 * m)),
      IsPiecewiseAffineMapOn (spcWideSlabDom c₁ Rm s j) (G_slab s j) ∧
      G_slab s j '' spcWideSlabDom c₁ Rm s j ⊆ h_tilde '' spcSlabEnclDom c₁ Rm s j := by
    intro s j
    let cj : ℝ := -Rm + (4 * j.val : ℝ) + 2
    let S_east : Set R3 := eastMeridSlabDom c₁ Rm cj (5 / 32)
    have hSlab_sj := hSlabs s j
    have hPA_comp : IsPiecewiseAffineMapOn S_east ((G_slab s j) ∘ (rot90Aff s.val)) := by
      refine hPA_congr (fun u _ => ?_) hSlab_sj.1
      change G_slab s j (rot90Aff s.val u) = G_slab s j (rot90XY s.val u)
      rw [hRotAff_eq]
    have hPA_rot : IsPiecewiseAffineMapOn ((rot90Aff s.val) '' S_east) (G_slab s j) :=
      hRestrPull.2 S_east (rot90Aff s.val) (rot90Aff (4 - s.val % 4)) (G_slab s j)
        (fun x => by rw [hRotAff_eq, hRotAff_eq]; exact hRot_left s.val x)
        (fun y => by rw [hRotAff_eq, hRotAff_eq]; exact hRot_right s.val y)
        hPA_comp
    have hDom_eq : (rot90Aff s.val) '' S_east = spcWideSlabDom c₁ Rm s j := by
      have hFun : ⇑(rot90Aff s.val) = rot90XY s.val := funext (hRotAff_eq s.val)
      rw [hFun]
      rfl
    rw [hDom_eq] at hPA_rot
    refine ⟨hPA_rot, ?_⟩
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have hmem : G_slab s j (rot90XY s.val u) ∈
        (fun x => G_slab s j (rot90XY s.val x)) '' S_east := ⟨u, hu, rfl⟩
    rcases hSlab_sj.2.2.2.1 hmem with ⟨v, hv, hEq_v⟩
    exact ⟨rot90XY s.val v, ⟨v, hv, rfl⟩, hEq_v⟩

  have hIn_sub_Cann : ∀ {x : R3}, |x 0| ≤ c₁ + δ_x →
      Rm - 1 / 8 ≤ max (|x 1|) (|x 2|) → max (|x 1|) (|x 2|) ≤ Rm →
      x ∈ oneHandleAnnCollarDom c₁ δ_x Rm (1 / 8) := by
    intro x hx0 hlo hhi
    exact ⟨hx0, hlo, by linarith⟩

  have hOut_sub_Cann1 : ∀ {x : R3}, |x 0| ≤ c₁ + δ_x →
      Rm + 4 ≤ max (|x 1|) (|x 2|) → max (|x 1|) (|x 2|) ≤ Rm + 33 / 8 →
      x ∈ oneHandleAnnCollarDom c₁ δ_x (4 * (m + 1 : ℕ) : ℝ) (1 / 8) := by
    intro x hx0 hlo hhi
    rw [hRm4]
    exact ⟨hx0, by linarith, by linarith⟩

  have hWide_coords : ∀ (s : Fin 4) (j : Fin (2 * m)) {u : R3},
      u ∈ eastMeridSlabDom c₁ Rm (-Rm + (4 * j.val : ℝ) + 2) (5 / 32) →
      |(rot90XY s.val u) 0| = |u 0| ∧
      |u 0| ≤ c₁ ∧
      max (|(rot90XY s.val u) 1|) (|(rot90XY s.val u) 2|) = u 1 ∧
      Rm ≤ u 1 ∧ u 1 ≤ Rm + 4 ∧
      rot90XY s.val u ∈ pcfWideExtCollarDom m c₁ δ_x Rm := by
    intro s j u ⟨hu0, hu1a, hu1b, hu2⟩
    have hj_lo : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
    have hj_hi : ((j.val + 1 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
      exact_mod_cast (by omega : j.val + 1 ≤ 2 * m)
    push_cast at hj_hi
    have hcj : |-Rm + (4 * j.val : ℝ) + 2| ≤ Rm - 2 := by
      rw [hRm_def] at *; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hu2_abs : |u 2| ≤ Rm - 59 / 32 := by
      have h1 := (abs_le.mp hu2).1
      have h2 := (abs_le.mp hu2).2
      have hc1 := (abs_le.mp hcj).1
      have hc2 := (abs_le.mp hcj).2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hu1_pos : 0 ≤ u 1 := by linarith
    have hmax_u : max (|u 1|) (|u 2|) = u 1 := by
      rw [abs_of_nonneg hu1_pos]
      exact max_eq_left (by linarith)
    have hrot0 : |(rot90XY s.val u) 0| = |u 0| := by rw [hRot_0]
    have hrot_max : max (|(rot90XY s.val u) 1|) (|(rot90XY s.val u) 2|) = u 1 := by
      rw [hRot_max, hmax_u]
    refine ⟨hrot0, hu0, hrot_max, hu1a, hu1b, ?_⟩
    refine ⟨by rw [hrot0]; linarith, by rw [hrot_max]; linarith, by rw [hrot_max]; linarith, ?_⟩
    exact Or.inr (Or.inr (Or.inr ⟨s, j, ⟨u, ⟨hu0, hu1a, hu1b, hu2⟩, rfl⟩⟩))

  let Idx : Type := Fin 4 × Fin (2 * m)
  let B_wide : R3 → R3 := fun x =>
    if c₁ ≤ |x 0| then h_tilde x
    else if max (|x 1|) (|x 2|) ≤ Rm then α_m x
    else if Rm + 4 ≤ max (|x 1|) (|x 2|) then α_m1 x
    else if h : ∃ p : Idx, x ∈ spcWideSlabDom c₁ Rm p.1 p.2 then
      let p := Classical.choose h
      G_slab p.1 p.2 x
    else 0

  have hBw_ht : ∀ x : R3, c₁ ≤ |x 0| → B_wide x = h_tilde x := by
    intro x hc
    dsimp only [B_wide]
    rw [if_pos hc]

  have hBw_αm : ∀ x : R3,
      Rm - 1 / 8 ≤ max (|x 1|) (|x 2|) → |x 0| ≤ c₁ → max (|x 1|) (|x 2|) ≤ Rm →
      B_wide x = α_m x := by
    intro x hlo hx0 hhi
    by_cases hc : c₁ ≤ |x 0|
    · rw [hBw_ht x hc]
      exact (hαm_eq_ht x (hIn_sub_Cann (by linarith) hlo hhi) (by linarith)).symm
    · dsimp only [B_wide]
      rw [if_neg hc, if_pos hhi]

  have hBw_αm1 : ∀ x : R3,
      max (|x 1|) (|x 2|) ≤ Rm + 33 / 8 → |x 0| ≤ c₁ → Rm + 4 ≤ max (|x 1|) (|x 2|) →
      B_wide x = α_m1 x := by
    intro x hhi hx0 hlo
    by_cases hc : c₁ ≤ |x 0|
    · rw [hBw_ht x hc]
      exact (hαm1_eq_ht x (hOut_sub_Cann1 (by linarith) hlo hhi) (by linarith)).symm
    · have hnot_in : ¬ (max (|x 1|) (|x 2|) ≤ Rm) := by linarith
      dsimp only [B_wide]
      rw [if_neg hc, if_neg hnot_in, if_pos hlo]

  have hBw_slab : ∀ (s : Fin 4) (j : Fin (2 * m)),
      ∀ x ∈ spcWideSlabDom c₁ Rm s j, B_wide x = G_slab s j x := by
    rintro s j _ ⟨u, hu, rfl⟩
    obtain ⟨hrot0, hu0_le, hrot_max, hu1_lo, hu1_hi, _⟩ := hWide_coords s j hu
    have hSlab_sj := hSlabs s j
    by_cases hc : c₁ ≤ |(rot90XY s.val u) 0|
    · have hu0_eq : |u 0| = c₁ := by linarith
      rw [hBw_ht _ hc]
      exact (hSlab_sj.2.2.2.2.1 u hu hu0_eq).symm
    · by_cases hr_in : max (|(rot90XY s.val u) 1|) (|(rot90XY s.val u) 2|) ≤ Rm
      · have hu1_eq : u 1 = Rm := by linarith
        dsimp only [B_wide]
        rw [if_neg hc, if_pos hr_in]
        exact (hSlab_sj.2.2.2.2.2.1 u hu hu1_eq).symm
      · by_cases hr_out : Rm + 4 ≤ max (|(rot90XY s.val u) 1|) (|(rot90XY s.val u) 2|)
        · have hu1_eq : u 1 = Rm + 4 := by linarith
          dsimp only [B_wide]
          rw [if_neg hc, if_neg hr_in, if_pos hr_out]
          exact (hSlab_sj.2.2.2.2.2.2.1 u hu hu1_eq).symm
        · have hex : ∃ p : Idx, rot90XY s.val u ∈ spcWideSlabDom c₁ Rm p.1 p.2 :=
            ⟨(s, j), ⟨u, hu, rfl⟩⟩
          dsimp only [B_wide]
          rw [if_neg hc, if_neg hr_in, if_neg hr_out, dif_pos hex]
          let p := Classical.choose hex
          have hp : rot90XY s.val u ∈ spcWideSlabDom c₁ Rm p.1 p.2 := Classical.choose_spec hex
          have hp_eq : p = (s, j) := by
            by_contra hne
            exact Set.disjoint_left.mp (hDisj_wide p.1 s p.2 j hne) hp ⟨u, hu, rfl⟩
          change G_slab p.1 p.2 (rot90XY s.val u) = G_slab s j (rot90XY s.val u)
          rw [hp_eq]

  have hPA_E : IsPiecewiseAffineMapOn (pcfEndStratumDom c₁ δ_x Rm) B_wide := by
    let N : ℕ := 4 * m + 5
    have hN1 : 1 ≤ N := by omega
    have hSub_E : pcfEndStratumDom c₁ δ_x Rm ⊆
        {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N : ℝ) ∧ |x 2| ≤ (N : ℝ)} := by
      intro x ⟨hx0_lo, hx0_hi, _, hxr_hi⟩
      have hx1 : |x 1| ≤ max (|x 1|) (|x 2|) := le_max_left _ _
      have hx2 : |x 2| ≤ max (|x 1|) (|x 2|) := le_max_right _ _
      have hN_cast : (N : ℝ) = Rm + 5 := by dsimp [N]; rw [hRm_def]; push_cast; ring
      rw [hN_cast]
      refine ⟨?_, ?_, by linarith, by linarith⟩
      · rw [hc₁_def] at hx0_lo; linarith
      · rw [hc₁_def, hδx_def] at hx0_hi; linarith
    exact hPA_congr (fun x hx => hBw_ht x hx.1)
      (hRestrPull.1 _ _ cells_E h_tilde hPart_E hSub_E (hPA_ht N hN1))

  have hPA_I : IsPiecewiseAffineMapOn (pcfInAnnStratumDom c₁ Rm) B_wide := by
    have hSub_I : pcfInAnnStratumDom c₁ Rm ⊆ oneHandleAnnCollarDom c₁ δ_x Rm (1 / 8) :=
      fun _ ⟨hx0, hlo, hhi⟩ => hIn_sub_Cann (by linarith) hlo hhi
    exact hPA_congr (fun x ⟨hx0, hlo, hhi⟩ => hBw_αm x hlo hx0 hhi)
      (hRestrPull.1 _ _ cells_I α_m hPart_I hSub_I hPL_αm.1)

  have hPA_O : IsPiecewiseAffineMapOn (pcfOutAnnStratumDom c₁ Rm) B_wide := by
    have hSub_O : pcfOutAnnStratumDom c₁ Rm ⊆
        oneHandleAnnCollarDom c₁ δ_x (4 * (m + 1 : ℕ) : ℝ) (1 / 8) :=
      fun _ ⟨hx0, hlo, hhi⟩ => hOut_sub_Cann1 (by linarith) hlo hhi
    exact hPA_congr (fun x ⟨hx0, hlo, hhi⟩ => hBw_αm1 x hhi hx0 hlo)
      (hRestrPull.1 _ _ cells_O α_m1 hPart_O hSub_O hPL_αm1.1)

  have hPA_empty : IsPiecewiseAffineMapOn (∅ : Set R3) B_wide := by
    refine ⟨continuousOn_empty B_wide, [], ⟨?_, ?_, ?_⟩, ?_⟩
    · intro H hH; cases hH
    · intro i; exact Fin.elim0 i
    · ext x; simp
    · intro H hH; cases hH

  have hList_paste : ∀ (L : List Idx), L.Nodup →
      IsClosed (⋃ p ∈ L, spcWideSlabDom c₁ Rm p.1 p.2) ∧
      IsPiecewiseAffineMapOn (⋃ p ∈ L, spcWideSlabDom c₁ Rm p.1 p.2) B_wide := by
    intro L hnd
    induction L with
    | nil =>
      have hEmpty : (⋃ p ∈ ([] : List Idx), spcWideSlabDom c₁ Rm p.1 p.2) = ∅ := by
        ext x; simp
      rw [hEmpty]
      exact ⟨isClosed_empty, hPA_empty⟩
    | cons p₀ rest ih =>
      rcases List.nodup_cons.mp hnd with ⟨hp₀_not, hnd_rest⟩
      obtain ⟨hCl_rest, hPA_rest⟩ := ih hnd_rest
      have hUnion_cons :
          (⋃ p ∈ (p₀ :: rest), spcWideSlabDom c₁ Rm p.1 p.2) =
          spcWideSlabDom c₁ Rm p₀.1 p₀.2 ∪ (⋃ p ∈ rest, spcWideSlabDom c₁ Rm p.1 p.2) := by
        ext x; simp
      rw [hUnion_cons]
      have hCl_p0 : IsClosed (spcWideSlabDom c₁ Rm p₀.1 p₀.2) :=
        (hComp_wide p₀.1 p₀.2).isClosed
      have hPA_p0 : IsPiecewiseAffineMapOn (spcWideSlabDom c₁ Rm p₀.1 p₀.2) B_wide :=
        hPA_congr (hBw_slab p₀.1 p₀.2) (hSlabs_wide p₀.1 p₀.2).1
      have hDisj_p0 : Disjoint (spcWideSlabDom c₁ Rm p₀.1 p₀.2)
          (⋃ p ∈ rest, spcWideSlabDom c₁ Rm p.1 p.2) := by
        rw [Set.disjoint_left]
        intro x hx0 hx_rest
        rcases Set.mem_iUnion₂.mp hx_rest with ⟨p, hp_mem, hxp⟩
        have hne : p₀ ≠ p := fun heq => hp₀_not (heq ▸ hp_mem)
        exact Set.disjoint_left.mp (hDisj_wide p₀.1 p.1 p₀.2 p.2 hne) hx0 hxp
      refine ⟨hCl_p0.union hCl_rest, ?_⟩
      exact _hTK.2.1 _ _ B_wide B_wide B_wide hCl_p0 hCl_rest
        (hDisj_p0.mono interior_subset interior_subset) hPA_p0 hPA_rest
        (Set.eqOn_refl B_wide _) (Set.eqOn_refl B_wide _)

  let S_wide_all : Set R3 := ⋃ (s : Fin 4) (j : Fin (2 * m)), spcWideSlabDom c₁ Rm s j
  have hS_eq_list :
      (⋃ p ∈ (Finset.univ : Finset Idx).toList, spcWideSlabDom c₁ Rm p.1 p.2) = S_wide_all := by
    ext x
    simp only [S_wide_all, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨s, j⟩, _, hx⟩; exact ⟨s, j, hx⟩
    · rintro ⟨s, j, hx⟩; exact ⟨(s, j), Finset.mem_toList.mpr (Finset.mem_univ _), hx⟩
  obtain ⟨hCl_S, hPA_S⟩ : IsClosed S_wide_all ∧ IsPiecewiseAffineMapOn S_wide_all B_wide := by
    rw [← hS_eq_list]
    exact hList_paste (Finset.univ : Finset Idx).toList (Finset.nodup_toList _)

  have hCl_EI : IsClosed (pcfEndStratumDom c₁ δ_x Rm ∪ pcfInAnnStratumDom c₁ Rm) :=
    hCl_E.union hCl_I
  have hPA_EI : IsPiecewiseAffineMapOn
      (pcfEndStratumDom c₁ δ_x Rm ∪ pcfInAnnStratumDom c₁ Rm) B_wide :=
    _hTK.2.1 _ _ B_wide B_wide B_wide hCl_E hCl_I hDisj_EI hPA_E hPA_I
      (Set.eqOn_refl B_wide _) (Set.eqOn_refl B_wide _)
  have hCl_EIO : IsClosed
      ((pcfEndStratumDom c₁ δ_x Rm ∪ pcfInAnnStratumDom c₁ Rm) ∪ pcfOutAnnStratumDom c₁ Rm) :=
    hCl_EI.union hCl_O
  have hPA_EIO : IsPiecewiseAffineMapOn
      ((pcfEndStratumDom c₁ δ_x Rm ∪ pcfInAnnStratumDom c₁ Rm) ∪ pcfOutAnnStratumDom c₁ Rm) B_wide :=
    _hTK.2.1 _ _ B_wide B_wide B_wide hCl_EI hCl_O hDisj_EIO hPA_EI hPA_O
      (Set.eqOn_refl B_wide _) (Set.eqOn_refl B_wide _)
  have hPA_Bwide : IsPiecewiseAffineMapOn (pcfWideExtCollarDom m c₁ δ_x Rm) B_wide := by
    rw [hWide_union]
    exact _hTK.2.1 _ _ B_wide B_wide B_wide hCl_EIO hCl_S hDisj_EIOS hPA_EIO hPA_S
      (Set.eqOn_refl B_wide _) (Set.eqOn_refl B_wide _)

  have hBw_Wm : ∀ x ∈ pcfWideExtCollarDom m c₁ δ_x Rm,
      B_wide x ∈ W_m ↔ x ∈ oneHandleShellDom c₁ Rm (Rm + 4) := by
    intro x hx
    rcases hx with ⟨hx0_hi, hxr_lo_col, hxr_hi_col, hx_str⟩
    constructor
    · intro hy_Wm
      have hy_Bm1 : B_wide x ∈ B_m1 := hy_Wm.1
      have hx0_le : |x 0| ≤ c₁ := by
        by_contra hgt
        have hc : c₁ < |x 0| := lt_of_not_ge hgt
        have hBw_eq : B_wide x = h_tilde x := hBw_ht x (le_of_lt hc)
        rw [hBw_eq] at hy_Bm1
        rcases hBm1_sub_core hy_Bm1 with ⟨w, hw_core, hw_eq⟩
        have hwx : w = x := by
          calc w = h_tilde_inv (h_tilde w) := (hLeft_ht w).symm
            _ = h_tilde_inv (h_tilde x) := by rw [hw_eq]
            _ = x := hLeft_ht x
        rw [hwx] at hw_core
        linarith [hw_core.1]
      have hxr_lo : Rm ≤ max (|x 1|) (|x 2|) := by
        by_contra hlt'
        have hlt : max (|x 1|) (|x 2|) < Rm := lt_of_not_ge hlt'
        have hBw_eq : B_wide x = α_m x := hBw_αm x hxr_lo_col hx0_le (le_of_lt hlt)
        have hx_ann : x ∈ oneHandleAnnCollarDom c₁ δ_x Rm (1 / 8) :=
          hIn_sub_Cann hx0_hi hxr_lo_col (le_of_lt hlt)
        rcases eq_or_lt_of_le hx0_le with hx0_eq | hx0_lt
        · have hα_ht : α_m x = h_tilde x := hαm_eq_ht x hx_ann (by linarith)
          apply hy_Wm.2
          right
          rw [hBw_eq, hα_ht]
          exact ⟨x, ⟨hx0_eq, hlt⟩, rfl⟩
        · apply hy_Wm.2
          left
          rw [hBw_eq]
          exact hαm_int_Bm x hx_ann hx0_lt hlt
      have hxr_hi : max (|x 1|) (|x 2|) ≤ Rm + 4 := by
        by_contra hgt'
        have hgt : Rm + 4 < max (|x 1|) (|x 2|) := lt_of_not_ge hgt'
        have hBw_eq : B_wide x = α_m1 x := hBw_αm1 x hxr_hi_col hx0_le (le_of_lt hgt)
        have hx_ann1 : x ∈ oneHandleAnnCollarDom c₁ δ_x (4 * (m + 1 : ℕ) : ℝ) (1 / 8) :=
          hOut_sub_Cann1 hx0_hi (le_of_lt hgt) hxr_hi_col
        rw [hBw_eq] at hy_Bm1
        have hle := (hαm1_in_Bm1 x hx_ann1 hx0_le).mp hy_Bm1
        rw [hRm4] at hle
        linarith
      exact ⟨hx0_le, hxr_lo, hxr_hi⟩
    · rintro ⟨hx0_le, hxr_lo, hxr_hi⟩
      rcases hx_str with hc | hr_in | hr_out | ⟨s, j, hx_slab⟩
      · have hx0_eq : |x 0| = c₁ := le_antisymm hx0_le hc
        have hbdry : B_wide x ∈ W_m \ interior W_m := by
          rw [hBw_ht x hc, hWm_bdry_eq]
          exact Or.inr ⟨x, ⟨hx0_eq, hxr_lo, hxr_hi⟩, rfl⟩
        exact hbdry.1
      · have hxr_eq : max (|x 1|) (|x 2|) = Rm := le_antisymm hr_in hxr_lo
        have hbdry : B_wide x ∈ W_m \ interior W_m := by
          rw [hBw_αm x hxr_lo_col hx0_le hr_in, hWm_bdry_eq]
          exact Or.inl (Or.inl ⟨x, ⟨hx0_le, hxr_eq⟩, rfl⟩)
        exact hbdry.1
      · have hxr_eq : max (|x 1|) (|x 2|) = Rm + 4 := le_antisymm hxr_hi hr_out
        have hbdry : B_wide x ∈ W_m \ interior W_m := by
          rw [hBw_αm1 x hxr_hi_col hx0_le hr_out, hWm_bdry_eq]
          exact Or.inl (Or.inr ⟨x, ⟨hx0_le, hxr_eq⟩, rfl⟩)
        exact hbdry.1
      · rw [hBw_slab s j x hx_slab]
        rcases hx_slab with ⟨u, hu, rfl⟩
        exact (hSlabs s j).2.2.1 ⟨u, hu, rfl⟩

  have hLongGuard : ∀ z ∈ pcfWideExtCollarDom m c₁ δ_x Rm,
      |z 0| < c₁ → |h_tilde_inv (B_wide z) 0| < c₁ := by
    intro z hz hz0_lt
    have hz0_le : |z 0| ≤ c₁ := le_of_lt hz0_lt
    rcases hz with ⟨hz0_hi, hzr_lo, hzr_hi, hz_str⟩
    rcases hz_str with hc | hr_in | hr_out | ⟨s, j, hz_slab⟩
    · linarith
    · rw [hBw_αm z hzr_lo hz0_le hr_in]
      exact hαm_lt_c1 z (hIn_sub_Cann hz0_hi hzr_lo hr_in) hz0_lt
    · rw [hBw_αm1 z hzr_hi hz0_le hr_out]
      exact hαm1_lt_c1 z (hOut_sub_Cann1 hz0_hi hr_out hzr_hi) hz0_lt
    · rw [hBw_slab s j z hz_slab]
      rcases (hSlabs_wide s j).2 ⟨z, hz_slab, rfl⟩ with ⟨w, hw_encl, hw_eq⟩
      have hinv_w : h_tilde_inv (G_slab s j z) = w := by rw [← hw_eq, hLeft_ht]
      rw [hinv_w]
      have hw0_le : |w 0| ≤ c₁ := by
        rcases hw_encl with ⟨v, hv, rfl⟩
        rw [hRot_0]
        exact hv.1
      rcases lt_or_eq_of_le hw0_le with hw0_lt | hw0_eq
      · exact hw0_lt
      · exfalso
        rcases hz_slab with ⟨u, hu, rfl⟩
        obtain ⟨hrot0, _, hrot_max, _, _, _⟩ := hWide_coords s j hu
        have hw_Wm : h_tilde w ∈ W_m := by
          rw [hw_eq]
          exact (hSlabs s j).2.2.1 ⟨u, hu, rfl⟩
        have hw_rad_hi : max (|w 1|) (|w 2|) ≤ Rm + 4 := by
          have h := hBm1_inv_rad (h_tilde w) hw_Wm.1 (by rw [hLeft_ht]; linarith)
          rwa [hLeft_ht, hRm4] at h
        have hw_rad_lo : Rm ≤ max (|w 1|) (|w 2|) := by
          by_contra hlt'
          exact hw_Wm.2 (Or.inr ⟨w, ⟨hw0_eq, lt_of_not_ge hlt'⟩, rfl⟩)
        have hG_bdry : G_slab s j (rot90XY s.val u) ∈ W_m \ interior W_m := by
          rw [← hw_eq, hWm_bdry_eq]
          exact Or.inr ⟨w, ⟨hw0_eq, hw_rad_lo, hw_rad_hi⟩, rfl⟩
        rcases ((hSlabs s j).2.2.2.2.2.2.2 u hu).mp hG_bdry with hu0_eq | hu1_eq | hu1_eq
        · linarith
        · have hG_αm : G_slab s j (rot90XY s.val u) = α_m (rot90XY s.val u) :=
            (hSlabs s j).2.2.2.2.2.1 u hu hu1_eq
          have hz_ann : rot90XY s.val u ∈ oneHandleAnnCollarDom c₁ δ_x Rm (1 / 8) :=
            hIn_sub_Cann hz0_hi hzr_lo (by linarith)
          have hlt := hαm_lt_c1 (rot90XY s.val u) hz_ann hz0_lt
          rw [← hG_αm, hinv_w] at hlt
          linarith
        · have hG_αm1 : G_slab s j (rot90XY s.val u) = α_m1 (rot90XY s.val u) :=
            (hSlabs s j).2.2.2.2.2.2.1 u hu hu1_eq
          have hz_ann1 : rot90XY s.val u ∈
              oneHandleAnnCollarDom c₁ δ_x (4 * (m + 1 : ℕ) : ℝ) (1 / 8) :=
            hOut_sub_Cann1 hz0_hi (by linarith) hzr_hi
          have hlt := hαm1_lt_c1 (rot90XY s.val u) hz_ann1 hz0_lt
          rw [← hG_αm1, hinv_w] at hlt
          linarith

  have hInOut_disj : ∀ {z w : R3},
      z ∈ oneHandleAnnCollarDom c₁ δ_x Rm (1 / 8) → max (|z 1|) (|z 2|) ≤ Rm →
      w ∈ oneHandleAnnCollarDom c₁ δ_x (4 * (m + 1 : ℕ) : ℝ) (1 / 8) →
      Rm + 4 ≤ max (|w 1|) (|w 2|) → α_m z ≠ α_m1 w := by
    intro z w hz hzr hw hwr hEq
    have hdz := hαm_drift z hz
    have hdw := hαm1_drift w hw
    rw [← hEq] at hdw
    let q := h_tilde_inv (α_m z)
    have hdz1 := abs_le.mp hdz.2.1
    have hdz2 := abs_le.mp hdz.2.2
    have hdw1 := abs_le.mp hdw.2.1
    have hdw2 := abs_le.mp hdw.2.2
    have hz1 := abs_le.mp (le_trans (le_max_left _ _) hzr)
    have hz2 := abs_le.mp (le_trans (le_max_right _ _) hzr)
    have hq1 : -Rm - 1 / 4 ≤ q 1 ∧ q 1 ≤ Rm + 1 / 4 := ⟨by linarith, by linarith⟩
    have hq2 : -Rm - 1 / 4 ≤ q 2 ∧ q 2 ≤ Rm + 1 / 4 := ⟨by linarith, by linarith⟩
    rcases le_max_iff.mp hwr with hw1 | hw2
    · rcases le_abs.mp hw1 with hp | hn <;> linarith
    · rcases le_abs.mp hw2 with hp | hn <;> linarith

  have hIn_vs_Slab : ∀ {x y : R3} (s : Fin 4) (j : Fin (2 * m)),
      x ∈ pcfWideExtCollarDom m c₁ δ_x Rm → |x 0| < c₁ → max (|x 1|) (|x 2|) ≤ Rm →
      y ∈ spcWideSlabDom c₁ Rm s j → |y 0| < c₁ → B_wide x = B_wide y → x = y := by
    intro x y s j hx hx0_lt hxr_le hy hy0_lt hEq
    have hx0_le : |x 0| ≤ c₁ := le_of_lt hx0_lt
    have hy0_le : |y 0| ≤ c₁ := le_of_lt hy0_lt
    rcases hy with ⟨u, hu, rfl⟩
    obtain ⟨hrot0, _, hrot_max, _, _, hy_wide⟩ := hWide_coords s j hu
    have hy_Wm : B_wide (rot90XY s.val u) ∈ W_m := by
      rw [hBw_slab s j _ ⟨u, hu, rfl⟩]
      exact (hSlabs s j).2.2.1 ⟨u, hu, rfl⟩
    have hx_sh : x ∈ oneHandleShellDom c₁ Rm (Rm + 4) :=
      (hBw_Wm x hx).mp (by rwa [hEq])
    have hxr_eq : max (|x 1|) (|x 2|) = Rm := le_antisymm hxr_le hx_sh.2.1
    have hx_Bw : B_wide x = α_m x := hBw_αm x hx.2.1 hx0_le hxr_le
    have hG_bdry : G_slab s j (rot90XY s.val u) ∈ W_m \ interior W_m := by
      rw [← hBw_slab s j _ ⟨u, hu, rfl⟩, ← hEq, hx_Bw, hWm_bdry_eq]
      exact Or.inl (Or.inl ⟨x, ⟨hx0_le, hxr_eq⟩, rfl⟩)
    have hx_ann : x ∈ oneHandleAnnCollarDom c₁ δ_x Rm (1 / 8) :=
      hIn_sub_Cann hx.1 hx.2.1 hxr_le
    rcases ((hSlabs s j).2.2.2.2.2.2.2 u hu).mp hG_bdry with hu0_eq | hu1_eq | hu1_eq
    · linarith
    · have hy_Bw : B_wide (rot90XY s.val u) = α_m (rot90XY s.val u) :=
        hBw_αm _ hy_wide.2.1 hy0_le (by linarith)
      have hy_ann : rot90XY s.val u ∈ oneHandleAnnCollarDom c₁ δ_x Rm (1 / 8) :=
        hIn_sub_Cann hy_wide.1 hy_wide.2.1 (by linarith)
      rw [hx_Bw, hy_Bw] at hEq
      calc x = α_m_inv (α_m x) := (hLeft_αm x hx_ann).symm
        _ = α_m_inv (α_m (rot90XY s.val u)) := by rw [hEq]
        _ = rot90XY s.val u := hLeft_αm _ hy_ann
    · have hy_Bw : B_wide (rot90XY s.val u) = α_m1 (rot90XY s.val u) :=
        hBw_αm1 _ hy_wide.2.2.1 hy0_le (by linarith)
      have hy_ann1 : rot90XY s.val u ∈
          oneHandleAnnCollarDom c₁ δ_x (4 * (m + 1 : ℕ) : ℝ) (1 / 8) :=
        hOut_sub_Cann1 hy_wide.1 (by linarith) hy_wide.2.2.1
      rw [hx_Bw, hy_Bw] at hEq
      exact False.elim (hInOut_disj hx_ann hxr_le hy_ann1 (by linarith) hEq)

  have hOut_vs_Slab : ∀ {x y : R3} (s : Fin 4) (j : Fin (2 * m)),
      x ∈ pcfWideExtCollarDom m c₁ δ_x Rm → |x 0| < c₁ → Rm + 4 ≤ max (|x 1|) (|x 2|) →
      y ∈ spcWideSlabDom c₁ Rm s j → |y 0| < c₁ → B_wide x = B_wide y → x = y := by
    intro x y s j hx hx0_lt hxr_ge hy hy0_lt hEq
    have hx0_le : |x 0| ≤ c₁ := le_of_lt hx0_lt
    have hy0_le : |y 0| ≤ c₁ := le_of_lt hy0_lt
    rcases hy with ⟨u, hu, rfl⟩
    obtain ⟨hrot0, _, hrot_max, _, _, hy_wide⟩ := hWide_coords s j hu
    have hy_Wm : B_wide (rot90XY s.val u) ∈ W_m := by
      rw [hBw_slab s j _ ⟨u, hu, rfl⟩]
      exact (hSlabs s j).2.2.1 ⟨u, hu, rfl⟩
    have hx_sh : x ∈ oneHandleShellDom c₁ Rm (Rm + 4) :=
      (hBw_Wm x hx).mp (by rwa [hEq])
    have hxr_eq : max (|x 1|) (|x 2|) = Rm + 4 := le_antisymm hx_sh.2.2 hxr_ge
    have hx_Bw : B_wide x = α_m1 x := hBw_αm1 x hx.2.2.1 hx0_le hxr_ge
    have hG_bdry : G_slab s j (rot90XY s.val u) ∈ W_m \ interior W_m := by
      rw [← hBw_slab s j _ ⟨u, hu, rfl⟩, ← hEq, hx_Bw, hWm_bdry_eq]
      exact Or.inl (Or.inr ⟨x, ⟨hx0_le, hxr_eq⟩, rfl⟩)
    have hx_ann1 : x ∈ oneHandleAnnCollarDom c₁ δ_x (4 * (m + 1 : ℕ) : ℝ) (1 / 8) :=
      hOut_sub_Cann1 hx.1 hxr_ge hx.2.2.1
    rcases ((hSlabs s j).2.2.2.2.2.2.2 u hu).mp hG_bdry with hu0_eq | hu1_eq | hu1_eq
    · linarith
    · have hy_Bw : B_wide (rot90XY s.val u) = α_m (rot90XY s.val u) :=
        hBw_αm _ hy_wide.2.1 hy0_le (by linarith)
      have hy_ann : rot90XY s.val u ∈ oneHandleAnnCollarDom c₁ δ_x Rm (1 / 8) :=
        hIn_sub_Cann hy_wide.1 hy_wide.2.1 (by linarith)
      rw [hx_Bw, hy_Bw] at hEq
      exact False.elim (hInOut_disj hy_ann (by linarith) hx_ann1 hxr_ge hEq.symm)
    · have hy_Bw : B_wide (rot90XY s.val u) = α_m1 (rot90XY s.val u) :=
        hBw_αm1 _ hy_wide.2.2.1 hy0_le (by linarith)
      have hy_ann1 : rot90XY s.val u ∈
          oneHandleAnnCollarDom c₁ δ_x (4 * (m + 1 : ℕ) : ℝ) (1 / 8) :=
        hOut_sub_Cann1 hy_wide.1 (by linarith) hy_wide.2.2.1
      rw [hx_Bw, hy_Bw] at hEq
      calc x = α_m1_inv (α_m1 x) := (hLeft_αm1 x hx_ann1).symm
        _ = α_m1_inv (α_m1 (rot90XY s.val u)) := by rw [hEq]
        _ = rot90XY s.val u := hLeft_αm1 _ hy_ann1

  have hInj_Bwide : Set.InjOn B_wide (pcfWideExtCollarDom m c₁ δ_x Rm) := by
    intro x hx y hy hEq
    by_cases hx0 : c₁ ≤ |x 0|
    · have hy0 : c₁ ≤ |y 0| := by
        by_contra hy_not
        have hlt := hLongGuard y hy (lt_of_not_ge hy_not)
        rw [← hEq, hBw_ht x hx0, hLeft_ht x] at hlt
        linarith
      rw [hBw_ht x hx0, hBw_ht y hy0] at hEq
      calc x = h_tilde_inv (h_tilde x) := (hLeft_ht x).symm
        _ = h_tilde_inv (h_tilde y) := by rw [hEq]
        _ = y := hLeft_ht y
    · have hx0_lt : |x 0| < c₁ := lt_of_not_ge hx0
      have hx0_le : |x 0| ≤ c₁ := le_of_lt hx0_lt
      by_cases hy0 : c₁ ≤ |y 0|
      · exfalso
        have hlt := hLongGuard x hx hx0_lt
        rw [hEq, hBw_ht y hy0, hLeft_ht y] at hlt
        linarith
      · have hy0_lt : |y 0| < c₁ := lt_of_not_ge hy0
        have hy0_le : |y 0| ≤ c₁ := le_of_lt hy0_lt
        rcases hx.2.2.2 with hcx | hxr_in | hxr_out | ⟨s₁, j₁, hx_s1⟩
        · exact False.elim (hx0 hcx)
        · rcases hy.2.2.2 with hcy | hyr_in | hyr_out | ⟨s₂, j₂, hy_s2⟩
          · exact False.elim (hy0 hcy)
          · have hx_ann := hIn_sub_Cann hx.1 hx.2.1 hxr_in
            have hy_ann := hIn_sub_Cann hy.1 hy.2.1 hyr_in
            rw [hBw_αm x hx.2.1 hx0_le hxr_in, hBw_αm y hy.2.1 hy0_le hyr_in] at hEq
            calc x = α_m_inv (α_m x) := (hLeft_αm x hx_ann).symm
              _ = α_m_inv (α_m y) := by rw [hEq]
              _ = y := hLeft_αm y hy_ann
          · have hx_ann := hIn_sub_Cann hx.1 hx.2.1 hxr_in
            have hy_ann1 := hOut_sub_Cann1 hy.1 hyr_out hy.2.2.1
            rw [hBw_αm x hx.2.1 hx0_le hxr_in, hBw_αm1 y hy.2.2.1 hy0_le hyr_out] at hEq
            exact False.elim (hInOut_disj hx_ann hxr_in hy_ann1 hyr_out hEq)
          · exact hIn_vs_Slab s₂ j₂ hx hx0_lt hxr_in hy_s2 hy0_lt hEq
        · rcases hy.2.2.2 with hcy | hyr_in | hyr_out | ⟨s₂, j₂, hy_s2⟩
          · exact False.elim (hy0 hcy)
          · have hx_ann1 := hOut_sub_Cann1 hx.1 hxr_out hx.2.2.1
            have hy_ann := hIn_sub_Cann hy.1 hy.2.1 hyr_in
            rw [hBw_αm1 x hx.2.2.1 hx0_le hxr_out, hBw_αm y hy.2.1 hy0_le hyr_in] at hEq
            exact False.elim (hInOut_disj hy_ann hyr_in hx_ann1 hxr_out hEq.symm)
          · have hx_ann1 := hOut_sub_Cann1 hx.1 hxr_out hx.2.2.1
            have hy_ann1 := hOut_sub_Cann1 hy.1 hyr_out hy.2.2.1
            rw [hBw_αm1 x hx.2.2.1 hx0_le hxr_out, hBw_αm1 y hy.2.2.1 hy0_le hyr_out] at hEq
            calc x = α_m1_inv (α_m1 x) := (hLeft_αm1 x hx_ann1).symm
              _ = α_m1_inv (α_m1 y) := by rw [hEq]
              _ = y := hLeft_αm1 y hy_ann1
          · exact hOut_vs_Slab s₂ j₂ hx hx0_lt hxr_out hy_s2 hy0_lt hEq
        · rcases hy.2.2.2 with hcy | hyr_in | hyr_out | ⟨s₂, j₂, hy_s2⟩
          · exact False.elim (hy0 hcy)
          · exact (hIn_vs_Slab s₁ j₁ hy hy0_lt hyr_in hx_s1 hx0_lt hEq.symm).symm
          · exact (hOut_vs_Slab s₁ j₁ hy hy0_lt hyr_out hx_s1 hx0_lt hEq.symm).symm
          · rw [hBw_slab s₁ j₁ x hx_s1, hBw_slab s₂ j₂ y hy_s2] at hEq
            by_cases hp : (s₁, j₁) = (s₂, j₂)
            · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
              rcases hx_s1 with ⟨u₁, hu₁, rfl⟩
              rcases hy_s2 with ⟨u₂, hu₂, rfl⟩
              have hu_eq : u₁ = u₂ := (hSlabs s₁ j₁).2.1 hu₁ hu₂ hEq
              rw [hu_eq]
            · exfalso
              rcases (hSlabs_wide s₁ j₁).2 ⟨x, hx_s1, rfl⟩ with ⟨w₁, hw₁, hw₁_eq⟩
              rcases (hSlabs_wide s₂ j₂).2 ⟨y, hy_s2, rfl⟩ with ⟨w₂, hw₂, hw₂_eq⟩
              have hw_eq : w₁ = w₂ := by
                calc w₁ = h_tilde_inv (h_tilde w₁) := (hLeft_ht w₁).symm
                  _ = h_tilde_inv (h_tilde w₂) := by rw [hw₁_eq, hEq, ← hw₂_eq]
                  _ = w₂ := hLeft_ht w₂
              rw [hw_eq] at hw₁
              exact Set.disjoint_left.mp (hDisj_encl s₁ s₂ j₁ j₂ hp) hw₁ hw₂

  have hBw_βsh : ∀ x ∈ spcExtCollarDom m c₁ δ_x Rm,
      x ∈ shellCollarTwoDom c₁ δ_x Rm → x ∉ D_nar_all → β_sh x = B_wide x := by
    intro x hx_ext hx_two hx_not_nar
    rcases hx_ext with ⟨hx0_hi, hxr_lo, hxr_hi, hx_str⟩
    rcases hx_str with hc | hr_in | hr_out | ⟨s, j, hx_nar⟩
    · rw [hBw_ht x hc]
      exact hβ_ht x hx_two (by linarith)
    · by_cases hc : c₁ ≤ |x 0|
      · rw [hBw_ht x hc]
        exact hβ_ht x hx_two (by linarith)
      · have hx0_le : |x 0| ≤ c₁ := le_of_lt (lt_of_not_ge hc)
        rw [hBw_αm x hxr_lo hx0_le hr_in]
        by_cases hc_m : c₁ - δ_x ≤ |x 0|
        · rw [hβ_ht x hx_two hc_m]
          exact (hαm_eq_ht x (hIn_sub_Cann hx0_hi hxr_lo hr_in) hc_m).symm
        · exact hβ_αm x hx_two (by linarith) (by linarith)
    · by_cases hc : c₁ ≤ |x 0|
      · rw [hBw_ht x hc]
        exact hβ_ht x hx_two (by linarith)
      · have hx0_le : |x 0| ≤ c₁ := le_of_lt (lt_of_not_ge hc)
        rw [hBw_αm1 x hxr_hi hx0_le hr_out]
        by_cases hc_m : c₁ - δ_x ≤ |x 0|
        · rw [hβ_ht x hx_two hc_m]
          exact (hαm1_eq_ht x (hOut_sub_Cann1 hx0_hi hr_out hxr_hi) hc_m).symm
        · exact hβ_αm1 x hx_two (by linarith) (by linarith)
    · exfalso
      apply hx_not_nar
      exact Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨j, hx_nar⟩⟩

  exact ⟨hSlabs_wide, B_wide, hPA_Bwide, hInj_Bwide,
    fun x _ hc => hBw_ht x hc,
    fun x hx hc hxr => hBw_αm x hx.2.1 hc hxr,
    fun x hx hc hxr => hBw_αm1 x hx.2.2.1 hc hxr,
    hBw_slab, hBw_Wm, hBw_βsh⟩


theorem post_cut_excision_regular_closed_and_local_charts (_hPAOpen : PAOpenAndSubPartitionProp)
    (_hTK : PAOrientedToolkitProp)
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h_tilde h_tilde_inv : R3 → R3)
    (m : ℕ) (hm : 1 ≤ m)
    (B_m B_m1 : Set R3) (cells_Wm : List PolyCell3)
    (α_m α_m1 β_sh β_sh_inv : R3 → R3)
    (Pi_m : R3 → ℝ × ℝ)
    (G_slab : Fin 4 → Fin (2 * m) → R3 → R3)
    (B_wide : R3 → R3)
    (hShell : IsShellCollarAndClampedPA η h_tilde h_tilde_inv m B_m B_m1 α_m α_m1
      cells_Wm β_sh β_sh_inv Pi_m)
    (hSlabs : ∀ (s : Fin 4) (j : Fin (2 * m)),
      IsEastMeridionalWideSlab η (h_tilde ∘ rot90XY s.val) m
        (B_m1 \ (interior B_m ∪
          h_tilde '' {x : R3 | |x 0| = 1 - (3 / 4 : ℝ) * η ∧ max (|x 1|) (|x 2|) < (4 * m : ℝ)}))
        (α_m ∘ rot90XY s.val) (α_m1 ∘ rot90XY s.val)
        (-(4 * m : ℝ) + (4 * j.val : ℝ) + 2)
        (fun x => G_slab s j (rot90XY s.val x)))
    (hGeom :
      let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
      let δ_x : ℝ := η / 16
      let Rm : ℝ := (4 * m : ℝ)
      let U_all : Set R3 := ⋃ (s : Fin 4) (j : Fin (2 * m)), spcOpenNarSlabDom c₁ Rm s j
      let X_fat : Set R3 := ⋃ (s : Fin 4) (j : Fin (2 * m)), pcfFatSlabBox c₁ δ_x Rm s j
      let K_nar_all : Set R3 := ⋃ (s : Fin 4) (j : Fin (2 * m)), pcfNarExcBox c₁ δ_x Rm s j
      (∀ (s₁ s₂ : Fin 4) (j₁ j₂ : Fin (2 * m)), (s₁, j₁) ≠ (s₂, j₂) →
        Disjoint (pcfFatSlabBox c₁ δ_x Rm s₁ j₁) (pcfFatSlabBox c₁ δ_x Rm s₂ j₂)) ∧
      (∀ (s : Fin 4) (j : Fin (2 * m)),
        IsCompact (spcNarSlabDom c₁ Rm s j) ∧
        IsCompact (pcfFatSlabBox c₁ δ_x Rm s j) ∧
        (∃ cells : List PolyCell3, IsPolyCellPartition (pcfFatSlabBox c₁ δ_x Rm s j) cells) ∧
        pcfFatSlabBox c₁ δ_x Rm s j ⊆ pcfWideExtCollarDom m c₁ δ_x Rm ∧
        spcNarSlabDom c₁ Rm s j ⊆ interior (pcfFatSlabBox c₁ δ_x Rm s j)) ∧
      IsCompact X_fat ∧
      (∃ cells_Xfat : List PolyCell3, IsPolyCellPartition X_fat cells_Xfat) ∧
      IsCompact K_nar_all ∧
      (∃ cells_Knar : List PolyCell3, IsPolyCellPartition K_nar_all cells_Knar) ∧
      K_nar_all ⊆ interior X_fat ∧
      oneHandleShellDom c₁ Rm (Rm + 4) ∩ interior K_nar_all = U_all ∧
      spcExtCollarDom m c₁ δ_x Rm ⊆ pcfWideExtCollarDom m c₁ δ_x Rm ∧
      IsCompact (shellCollarTwoDom c₁ δ_x Rm) ∧
      spcShellOuterBdry c₁ Rm ⊆ interior (shellCollarTwoDom c₁ δ_x Rm))
    (hBwide :
      let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
      let δ_x : ℝ := η / 16
      let Rm : ℝ := (4 * m : ℝ)
      let W_m : Set R3 := B_m1 \ (interior B_m ∪
        h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1|) (|x 2|) < Rm})
      let D_nar_all : Set R3 := ⋃ (s : Fin 4) (j : Fin (2 * m)), spcNarSlabDom c₁ Rm s j
      (∀ (s : Fin 4) (j : Fin (2 * m)),
        IsPiecewiseAffineMapOn (spcWideSlabDom c₁ Rm s j) (G_slab s j)) ∧
      IsPiecewiseAffineMapOn (pcfWideExtCollarDom m c₁ δ_x Rm) B_wide ∧
      Set.InjOn B_wide (pcfWideExtCollarDom m c₁ δ_x Rm) ∧
      (∀ x ∈ spcExtCollarDom m c₁ δ_x Rm, c₁ ≤ |x 0| → B_wide x = h_tilde x) ∧
      (∀ x ∈ spcExtCollarDom m c₁ δ_x Rm, |x 0| ≤ c₁ → max (|x 1|) (|x 2|) ≤ Rm → B_wide x = α_m x) ∧
      (∀ x ∈ spcExtCollarDom m c₁ δ_x Rm, |x 0| ≤ c₁ → Rm + 4 ≤ max (|x 1|) (|x 2|) → B_wide x = α_m1 x) ∧
      (∀ (s : Fin 4) (j : Fin (2 * m)), ∀ x ∈ spcWideSlabDom c₁ Rm s j, B_wide x = G_slab s j x) ∧
      (∀ x ∈ pcfWideExtCollarDom m c₁ δ_x Rm,
        B_wide x ∈ W_m ↔ x ∈ oneHandleShellDom c₁ Rm (Rm + 4)) ∧
      (∀ x ∈ spcExtCollarDom m c₁ δ_x Rm,
        x ∈ shellCollarTwoDom c₁ δ_x Rm → x ∉ D_nar_all → β_sh x = B_wide x)) :
    let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
    let δ_x : ℝ := η / 16
    let Rm : ℝ := (4 * m : ℝ)
    let W_m : Set R3 := B_m1 \ (interior B_m ∪
      h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1|) (|x 2|) < Rm})
    let U_all : Set R3 := ⋃ (s : Fin 4) (j : Fin (2 * m)), spcOpenNarSlabDom c₁ Rm s j
    let D_nar_all : Set R3 := ⋃ (s : Fin 4) (j : Fin (2 * m)), spcNarSlabDom c₁ Rm s j
    let W_rem : Set R3 := W_m \ ⋃ (s : Fin 4) (j : Fin (2 * m)), G_slab s j '' spcOpenNarSlabDom c₁ Rm s j
    (∀ x ∈ pcfWideExtCollarDom m c₁ δ_x Rm,
      B_wide x ∈ W_rem ↔ x ∈ oneHandleShellDom c₁ Rm (Rm + 4) \ U_all) ∧
    IsCompact W_rem ∧
    (∃ cells_rem : List PolyCell3, IsPolyCellPartition W_rem cells_rem) ∧
    interior W_rem = interior W_m \ ⋃ (s : Fin 4) (j : Fin (2 * m)), G_slab s j '' spcNarSlabDom c₁ Rm s j ∧
    W_rem \ interior W_rem = B_wide '' ((spcShellOuterBdry c₁ Rm \ U_all) ∪ (D_nar_all \ U_all)) ∧
    (∀ x₀ ∈ (spcShellOuterBdry c₁ Rm \ U_all) ∪ (D_nar_all \ U_all),
      ∃ (r : ℝ) (K_loc : Set R3) (F_loc : R3 → R3),
        0 < r ∧
        IsCompact K_loc ∧
        IsPiecewiseAffineMapOn K_loc F_loc ∧
        Set.InjOn F_loc K_loc ∧
        Metric.ball x₀ r ⊆ interior K_loc ∧
        (∀ x ∈ Metric.ball x₀ r ∩ spcExtCollarDom m c₁ δ_x Rm, F_loc x = B_wide x) ∧
        (∀ x ∈ Metric.ball x₀ r,
          F_loc x ∈ W_rem ↔ x ∈ oneHandleShellDom c₁ Rm (Rm + 4) \ U_all)) :=
by
  intro c₁ δ_x Rm W_m U_all D_nar_all W_rem
  have hc₁_def : c₁ = 1 - (3 / 4 : ℝ) * η := rfl
  have hδx_def : δ_x = η / 16 := rfl
  have hRm_def : Rm = (4 * m : ℝ) := rfl
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2
  have hc₁_gt : 5 / 8 < c₁ := by dsimp [c₁]; linarith
  have hc₁_pos : 0 < c₁ := by linarith
  have hc₁_lt1 : c₁ < 1 := by dsimp [c₁]; linarith
  have hδx_pos : 0 < δ_x := by dsimp [δ_x]; linarith
  have hδx_lt : δ_x < 1 / 32 := by dsimp [δ_x]; linarith
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hRm_ge4 : 4 ≤ Rm := by dsimp [Rm]; linarith
  let D_m : Set R3 := oneHandleShellDom c₁ Rm (Rm + 4)
  let C_two : Set R3 := shellCollarTwoDom c₁ δ_x Rm
  let C_sh : Set R3 := shellCollarDom c₁ δ_x Rm
  let X_fat : Set R3 := ⋃ (s : Fin 4) (j : Fin (2 * m)), pcfFatSlabBox c₁ δ_x Rm s j
  let K_nar_all : Set R3 := ⋃ (s : Fin 4) (j : Fin (2 * m)), pcfNarExcBox c₁ δ_x Rm s j
  let O_slabs : Set R3 := ⋃ (s : Fin 4) (j : Fin (2 * m)), G_slab s j '' spcOpenNarSlabDom c₁ Rm s j
  let K_slabs : Set R3 := ⋃ (s : Fin 4) (j : Fin (2 * m)), G_slab s j '' spcNarSlabDom c₁ Rm s j
  obtain ⟨hComp_Wm, hPart_Wm, _, hBdry_Wm, hPL_Ctwo, hPL_Csh, hWm_inter_Ctwo,
    hCsh_sub_Wm, _, _, _, hβ_ht, hβ_αm, hβ_αm1, hβ_bdry, _, _, _, _⟩ := hShell
  obtain ⟨hDisj_fat, hFat_props, hComp_Xfat, ⟨cells_Xfat, hPart_Xfat⟩,
    hComp_Knar, ⟨cells_Knar, hPart_Knar⟩, hKnar_sub_intXfat,
    hDm_inter_intKnar, hExt_sub_wideCol, hComp_Ctwo, hOutBdry_sub_intCtwo⟩ := hGeom
  obtain ⟨hPA_Gslab, hPA_Bwide, hInj_Bwide, hBw_ht, hBw_αm, hBw_αm1,
    hBw_Gslab, hBw_mem_Wm, hβ_eq_Bw⟩ := hBwide
  
  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hDistSq : ∀ p q : R3,
      dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 := by
    intro p q
    rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (p - q), Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  have hDist_lt_of_sq : ∀ (p q : R3) (r : ℝ), 0 < r →
      (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 < r ^ 2 → dist p q < r := by
    intro p q r hr hsq
    have h1 : dist p q ^ 2 < r ^ 2 := by rw [hDistSq]; exact hsq
    have h2 : 0 ≤ dist p q := dist_nonneg
    nlinarith
  have hRot4 : ∀ v : R3, rot90Once (rot90Once (rot90Once (rot90Once v))) = v := by
    intro v
    ext i
    fin_cases i <;> simp only [rot90Once, hMk0, hMk1, hMk2, neg_neg] <;> rfl
  have hRot_left : ∀ (k : ℕ) (v : R3), rot90XY (4 - k % 4) (rot90XY k v) = v := by
    intro k v
    have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hk with h | h | h | h
    · unfold rot90XY; rw [h]; rfl
    · unfold rot90XY; rw [h]; exact hRot4 v
    · unfold rot90XY; rw [h]; exact hRot4 v
    · unfold rot90XY; rw [h]; exact hRot4 v
  have hRotOnce_dist : ∀ a b : R3, dist (rot90Once a) (rot90Once b) = dist a b := by
    intro a b
    have hsq : dist (rot90Once a) (rot90Once b) ^ 2 = dist a b ^ 2 := by
      rw [hDistSq, hDistSq]
      simp only [rot90Once, hMk0, hMk1, hMk2]
      ring
    have h1 : 0 ≤ dist (rot90Once a) (rot90Once b) := dist_nonneg
    have h2 : 0 ≤ dist a b := dist_nonneg
    nlinarith
  have hRot_dist : ∀ (k : ℕ) (a b : R3), dist (rot90XY k a) (rot90XY k b) = dist a b := by
    intro k a b
    have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hk with h | h | h | h <;>
      · unfold rot90XY
        rw [h]
        simp [hRotOnce_dist]
  
  have hOpen_sub_nar : ∀ (s : Fin 4) (j : Fin (2 * m)),
      spcOpenNarSlabDom c₁ Rm s j ⊆ spcNarSlabDom c₁ Rm s j := by
    rintro s j _ ⟨u, ⟨hu0, hu1a, hu1b, hu2⟩, rfl⟩
    exact ⟨u, ⟨hu0, hu1a, hu1b, le_of_lt hu2⟩, rfl⟩
  have hNar_sub_wide : ∀ (s : Fin 4) (j : Fin (2 * m)),
      spcNarSlabDom c₁ Rm s j ⊆ spcWideSlabDom c₁ Rm s j := by
    rintro s j _ ⟨u, ⟨hu0, hu1a, hu1b, hu2⟩, rfl⟩
    exact ⟨u, ⟨hu0, hu1a, hu1b, by linarith⟩, rfl⟩
  have hOpen_sub_wide : ∀ (s : Fin 4) (j : Fin (2 * m)),
      spcOpenNarSlabDom c₁ Rm s j ⊆ spcWideSlabDom c₁ Rm s j :=
    fun s j => (hOpen_sub_nar s j).trans (hNar_sub_wide s j)
  have hWide_sub_fat : ∀ (s : Fin 4) (j : Fin (2 * m)),
      spcWideSlabDom c₁ Rm s j ⊆ pcfFatSlabBox c₁ δ_x Rm s j := by
    rintro s j _ ⟨u, ⟨hu0, hu1a, hu1b, hu2⟩, rfl⟩
    exact ⟨u, ⟨by linarith, by linarith, by linarith, hu2⟩, rfl⟩
  have hWide_sub_wideCol : ∀ (s : Fin 4) (j : Fin (2 * m)),
      spcWideSlabDom c₁ Rm s j ⊆ pcfWideExtCollarDom m c₁ δ_x Rm :=
    fun s j => (hWide_sub_fat s j).trans (hFat_props s j).2.2.2.1
  have hNar_sub_wideCol : ∀ (s : Fin 4) (j : Fin (2 * m)),
      spcNarSlabDom c₁ Rm s j ⊆ pcfWideExtCollarDom m c₁ δ_x Rm :=
    fun s j => (hNar_sub_wide s j).trans (hWide_sub_wideCol s j)
  have hU_sub_Dnar : U_all ⊆ D_nar_all := by
    intro x hx
    simp only [U_all, D_nar_all, Set.mem_iUnion] at hx ⊢
    rcases hx with ⟨s, j, hx⟩
    exact ⟨s, j, hOpen_sub_nar s j hx⟩
  have hDnar_sub_wideCol : D_nar_all ⊆ pcfWideExtCollarDom m c₁ δ_x Rm := by
    intro x hx
    simp only [D_nar_all, Set.mem_iUnion] at hx
    rcases hx with ⟨s, j, hx⟩
    exact hNar_sub_wideCol s j hx
  have hU_sub_wideCol : U_all ⊆ pcfWideExtCollarDom m c₁ δ_x Rm :=
    hU_sub_Dnar.trans hDnar_sub_wideCol
  have hXfat_sub_wideCol : X_fat ⊆ pcfWideExtCollarDom m c₁ δ_x Rm := by
    intro x hx
    simp only [X_fat, Set.mem_iUnion] at hx
    rcases hx with ⟨s, j, hx⟩
    exact (hFat_props s j).2.2.2.1 hx
  have hOslabs_eq : O_slabs = B_wide '' U_all := by
    ext y; constructor
    · intro hy
      simp only [O_slabs, Set.mem_iUnion] at hy
      rcases hy with ⟨s, j, x, hx, rfl⟩
      refine ⟨x, ?_, hBw_Gslab s j x (hOpen_sub_wide s j hx)⟩
      simp only [U_all, Set.mem_iUnion]
      exact ⟨s, j, hx⟩
    · rintro ⟨x, hx, rfl⟩
      simp only [U_all, Set.mem_iUnion] at hx
      rcases hx with ⟨s, j, hx⟩
      simp only [O_slabs, Set.mem_iUnion]
      exact ⟨s, j, x, hx, (hBw_Gslab s j x (hOpen_sub_wide s j hx)).symm⟩
  have hKslabs_eq : K_slabs = B_wide '' D_nar_all := by
    ext y; constructor
    · intro hy
      simp only [K_slabs, Set.mem_iUnion] at hy
      rcases hy with ⟨s, j, x, hx, rfl⟩
      refine ⟨x, ?_, hBw_Gslab s j x (hNar_sub_wide s j hx)⟩
      simp only [D_nar_all, Set.mem_iUnion]
      exact ⟨s, j, hx⟩
    · rintro ⟨x, hx, rfl⟩
      simp only [D_nar_all, Set.mem_iUnion] at hx
      rcases hx with ⟨s, j, hx⟩
      simp only [K_slabs, Set.mem_iUnion]
      exact ⟨s, j, x, hx, (hBw_Gslab s j x (hNar_sub_wide s j hx)).symm⟩
  have hO_sub_K : O_slabs ⊆ K_slabs := by
    rw [hOslabs_eq, hKslabs_eq]
    exact Set.image_mono hU_sub_Dnar
  have hKslabs_sub_Wm : K_slabs ⊆ W_m := by
    intro y hy
    simp only [K_slabs, Set.mem_iUnion] at hy
    rcases hy with ⟨s, j, _, ⟨u, hu, rfl⟩, rfl⟩
    have hu_wide : u ∈ eastMeridSlabDom c₁ Rm (-Rm + (4 * j.val : ℝ) + 2) (5 / 32) :=
      ⟨hu.1, hu.2.1, hu.2.2.1, by linarith [hu.2.2.2]⟩
    exact (hSlabs s j).2.2.1 ⟨u, hu_wide, rfl⟩
  have hComp_Dnar : IsCompact D_nar_all :=
    isCompact_iUnion fun s => isCompact_iUnion fun j => (hFat_props s j).1
  have hClosed_Dnar : IsClosed D_nar_all := hComp_Dnar.isClosed
  have hComp_Kslabs : IsCompact K_slabs := by
    rw [hKslabs_eq]
    exact hComp_Dnar.image_of_continuousOn (hPA_Bwide.1.mono hDnar_sub_wideCol)
  have hClosed_Kslabs : IsClosed K_slabs := hComp_Kslabs.isClosed
  have hConj1 : ∀ x ∈ pcfWideExtCollarDom m c₁ δ_x Rm,
      B_wide x ∈ W_rem ↔ x ∈ D_m \ U_all := by
    intro x hx
    have hWm_iff : B_wide x ∈ W_m ↔ x ∈ D_m := hBw_mem_Wm x hx
    change B_wide x ∈ W_m \ O_slabs ↔ x ∈ D_m \ U_all
    rw [hOslabs_eq]
    constructor
    · rintro ⟨hxW, hxO⟩
      exact ⟨hWm_iff.mp hxW, fun hxU => hxO ⟨x, hxU, rfl⟩⟩
    · rintro ⟨hxD, hxU⟩
      refine ⟨hWm_iff.mpr hxD, ?_⟩
      rintro ⟨x', hx'U, hEq⟩
      exact hxU (hInj_Bwide (hU_sub_wideCol hx'U) hx hEq ▸ hx'U)
  have hIntKnar_sub_wideCol : interior K_nar_all ⊆ pcfWideExtCollarDom m c₁ δ_x Rm :=
    interior_subset.trans (hKnar_sub_intXfat.trans (interior_subset.trans hXfat_sub_wideCol))
  have hExc_eq : W_m \ (B_wide '' interior K_nar_all) = W_rem := by
    change W_m \ (B_wide '' interior K_nar_all) = W_m \ O_slabs
    rw [hOslabs_eq]
    ext y
    constructor
    · rintro ⟨hyWm, hyNot⟩
      refine ⟨hyWm, ?_⟩
      rintro ⟨x, hxU, rfl⟩
      have hx_inter : x ∈ D_m ∩ interior K_nar_all := by
        change x ∈ oneHandleShellDom (1 - (3 / 4 : ℝ) * η) (4 * m : ℝ) ((4 * m : ℝ) + 4) ∩
          interior K_nar_all
        rw [hDm_inter_intKnar]
        exact hxU
      exact hyNot ⟨x, hx_inter.2, rfl⟩
    · rintro ⟨hyWm, hyNot⟩
      refine ⟨hyWm, ?_⟩
      rintro ⟨x, hxInt, rfl⟩
      have hxD : x ∈ D_m := (hBw_mem_Wm x (hIntKnar_sub_wideCol hxInt)).mp hyWm
      have hxU : x ∈ U_all := by
        have hx_inter : x ∈ oneHandleShellDom (1 - (3 / 4 : ℝ) * η) (4 * m : ℝ) ((4 * m : ℝ) + 4) ∩
            interior K_nar_all := ⟨hxD, hxInt⟩
        rw [hDm_inter_intKnar] at hx_inter
        exact hx_inter
      exact hyNot ⟨x, hxU, rfl⟩
  
  have hInt_Wrem : interior W_rem = interior W_m \ K_slabs := by
    apply Set.Subset.antisymm
    · intro y hy
      have hy_intWm : y ∈ interior W_m := interior_mono Set.sdiff_subset hy
      refine ⟨hy_intWm, ?_⟩
      intro hyK
      simp only [K_slabs, Set.mem_iUnion] at hyK
      rcases hyK with ⟨s, j, _, ⟨u, ⟨hu0, hu1a, hu1b, hu2⟩, rfl⟩, hyEq⟩
      let cj : ℝ := -Rm + (4 * j.val : ℝ) + 2
      obtain ⟨ε, hε_pos, hBall_rem⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
      have hx_wide : rot90XY s.val u ∈ spcWideSlabDom c₁ Rm s j :=
        hNar_sub_wide s j ⟨u, ⟨hu0, hu1a, hu1b, hu2⟩, rfl⟩
      obtain ⟨δ, hδ_pos, hCont_δ⟩ :=
        Metric.continuousOn_iff.mp (hPA_Gslab s j).1 (rot90XY s.val u) hx_wide ε hε_pos
      let t : ℝ := min (1 / 2) (δ / 2)
      have ht_pos : 0 < t := lt_min (by norm_num) (by linarith)
      have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
      have ht_le_δ : t ≤ δ / 2 := min_le_right _ _
      let u_t : R3 := BraidClosure.mkR3 (u 0) (u 1) ((1 - t) * u 2 + t * cj)
      let x_t : R3 := rot90XY s.val u_t
      have hut2_lt : |u_t 2 - cj| < 1 / 8 := by
        have hdiff : u_t 2 - cj = (1 - t) * (u 2 - cj) := by
          simp only [u_t, hMk2]; ring
        rw [hdiff, abs_mul, abs_of_pos (by linarith)]
        change |u 2 - cj| ≤ 1 / 8 at hu2
        nlinarith
      have hxt_open : x_t ∈ spcOpenNarSlabDom c₁ Rm s j :=
        ⟨u_t, ⟨hu0, hu1a, hu1b, hut2_lt⟩, rfl⟩
      have hxt_wide : x_t ∈ spcWideSlabDom c₁ Rm s j := hOpen_sub_wide s j hxt_open
      have hdist_xt : dist x_t (rot90XY s.val u) < δ := by
        rw [hRot_dist]
        apply hDist_lt_of_sq u_t u δ hδ_pos
        simp only [u_t, hMk0, hMk1, hMk2]
        have hu2_bds := abs_le.mp hu2
        change -(1 / 8) ≤ u 2 - cj ∧ u 2 - cj ≤ 1 / 8 at hu2_bds
        have hsq2 : (u 2 - cj) ^ 2 ≤ 1 / 64 := by nlinarith
        have hcalc : (u 0 - u 0) ^ 2 + (u 1 - u 1) ^ 2 + ((1 - t) * u 2 + t * cj - u 2) ^ 2 =
            t ^ 2 * (u 2 - cj) ^ 2 := by ring
        rw [hcalc]
        nlinarith
      have hdist_G : dist (G_slab s j x_t) y < ε := by
        rw [← hyEq]
        exact hCont_δ x_t hxt_wide hdist_xt
      have hz_rem : G_slab s j x_t ∈ W_rem :=
        interior_subset (hBall_rem hdist_G)
      have hz_O : G_slab s j x_t ∈ O_slabs := by
        simp only [O_slabs, Set.mem_iUnion]
        exact ⟨s, j, x_t, hxt_open, rfl⟩
      exact hz_rem.2 hz_O
    · apply interior_maximal
      · intro y ⟨hyInt, hyNotK⟩
        exact ⟨interior_subset hyInt, fun hyO => hyNotK (hO_sub_K hyO)⟩
      · exact isOpen_interior.inter hClosed_Kslabs.isOpen_compl
  have hWall_cl : K_slabs \ O_slabs ⊆ closure (interior W_m \ K_slabs) := by
    rintro y ⟨hyK, hyNotO⟩
    simp only [K_slabs, Set.mem_iUnion] at hyK
    rcases hyK with ⟨s, j, _, ⟨u, ⟨hu0, hu1a, hu1b, hu2⟩, rfl⟩, rfl⟩
    let cj : ℝ := -Rm + (4 * j.val : ℝ) + 2
    change |u 2 - cj| ≤ 1 / 8 at hu2
    have hu2_eq : |u 2 - cj| = 1 / 8 := by
      rcases lt_or_eq_of_le hu2 with hlt | heq
      · exfalso
        apply hyNotO
        simp only [O_slabs, Set.mem_iUnion]
        exact ⟨s, j, rot90XY s.val u, ⟨u, ⟨hu0, hu1a, hu1b, hlt⟩, rfl⟩, rfl⟩
      · exact heq
    rw [Metric.mem_closure_iff]
    intro ε hε_pos
    have hx_wide : rot90XY s.val u ∈ spcWideSlabDom c₁ Rm s j :=
      hNar_sub_wide s j ⟨u, ⟨hu0, hu1a, hu1b, hu2⟩, rfl⟩
    obtain ⟨δ, hδ_pos, hCont_δ⟩ :=
      Metric.continuousOn_iff.mp (hPA_Gslab s j).1 (rot90XY s.val u) hx_wide ε hε_pos
    let t : ℝ := min (1 / 64) (δ / 6)
    have ht_pos : 0 < t := lt_min (by norm_num) (by linarith)
    have ht_le64 : t ≤ 1 / 64 := min_le_left _ _
    have ht_leδ : t ≤ δ / 6 := min_le_right _ _
    let σ₂ : ℝ := if cj ≤ u 2 then 1 else -1
    let u_t : R3 := BraidClosure.mkR3 ((1 - t) * u 0) ((1 - t) * u 1 + t * (Rm + 2)) (u 2 + σ₂ * t)
    let x_t : R3 := rot90XY s.val u_t
    have hut0_lt : |u_t 0| < c₁ := by
      simp only [u_t, hMk0, abs_mul, abs_of_pos (by linarith : 0 < 1 - t)]
      nlinarith
    have hut1_gt : Rm < u_t 1 := by
      simp only [u_t, hMk1]; nlinarith
    have hut1_lt : u_t 1 < Rm + 4 := by
      simp only [u_t, hMk1]; nlinarith
    have hut2_eq : |u_t 2 - cj| = 1 / 8 + t := by
      simp only [u_t, hMk2, σ₂]
      split_ifs with hcj
      · have hpos : u 2 - cj = 1 / 8 := by
          rw [← hu2_eq, abs_of_nonneg (by linarith)]
        rw [abs_of_pos (by linarith)]
        linarith
      · have hneg : -(u 2 - cj) = 1 / 8 := by
          rw [← hu2_eq, abs_of_neg (by linarith)]
        rw [abs_of_neg (by linarith)]
        linarith
    have hut_wide : u_t ∈ eastMeridSlabDom c₁ Rm cj (5 / 32) :=
      ⟨le_of_lt hut0_lt, le_of_lt hut1_gt, le_of_lt hut1_lt, by rw [hut2_eq]; linarith⟩
    have hxt_wide : x_t ∈ spcWideSlabDom c₁ Rm s j := ⟨u_t, hut_wide, rfl⟩
    have hz_intWm : G_slab s j x_t ∈ interior W_m := by
      have hz_Wm : G_slab s j x_t ∈ W_m := (hSlabs s j).2.2.1 ⟨u_t, hut_wide, rfl⟩
      by_contra hz_notInt
      have hz_bdry := ((hSlabs s j).2.2.2.2.2.2.2 u_t hut_wide).mp ⟨hz_Wm, hz_notInt⟩
      rcases hz_bdry with h0 | h1 | h2 <;> linarith
    have hz_notK : G_slab s j x_t ∉ K_slabs := by
      intro hzK
      simp only [K_slabs, Set.mem_iUnion] at hzK
      rcases hzK with ⟨s', j', x', hx'Nar, hEq_z⟩
      have hBw_eq : B_wide x' = B_wide x_t := by
        rw [hBw_Gslab s' j' x' (hNar_sub_wide s' j' hx'Nar), hBw_Gslab s j x_t hxt_wide, hEq_z]
      have hx'_eq : x' = x_t :=
        hInj_Bwide (hNar_sub_wideCol s' j' hx'Nar) (hWide_sub_wideCol s j hxt_wide) hBw_eq
      have hPair_eq : (s', j') = (s, j) := by
        by_contra hne
        exact Set.disjoint_left.mp (hDisj_fat s' s j' j hne)
          (hWide_sub_fat s' j' (hNar_sub_wide s' j' hx'Nar))
          (hx'_eq ▸ hWide_sub_fat s j hxt_wide)
      have hs_eq : s' = s := (Prod.ext_iff.mp hPair_eq).1
      have hj_eq : j' = j := (Prod.ext_iff.mp hPair_eq).2
      subst s'; subst j'
      rw [hx'_eq] at hx'Nar
      rcases hx'Nar with ⟨u', hu'Nar, hu'_rot⟩
      have hu'_eq : u' = u_t := by
        have h1 := congrArg (rot90XY (4 - s.val % 4)) hu'_rot
        dsimp [x_t] at h1
        rw [hRot_left, hRot_left] at h1
        exact h1
      subst u'
      have hle : |u_t 2 - cj| ≤ 1 / 8 := hu'Nar.2.2.2
      linarith [hut2_eq]
    have hdist_xt : dist x_t (rot90XY s.val u) < δ := by
      rw [hRot_dist]
      apply hDist_lt_of_sq u_t u δ hδ_pos
      simp only [u_t, hMk0, hMk1, hMk2]
      have hu0_bds := abs_le.mp hu0
      have hsq0 : u 0 ^ 2 ≤ 1 := by nlinarith
      have hsq1 : (Rm + 2 - u 1) ^ 2 ≤ 4 := by nlinarith
      have hσ_sq : σ₂ ^ 2 = 1 := by dsimp [σ₂]; split_ifs <;> norm_num
      have hcalc : ((1 - t) * u 0 - u 0) ^ 2 + ((1 - t) * u 1 + t * (Rm + 2) - u 1) ^ 2 +
          (u 2 + σ₂ * t - u 2) ^ 2 =
          t ^ 2 * (u 0 ^ 2 + (Rm + 2 - u 1) ^ 2 + σ₂ ^ 2) := by ring
      rw [hcalc, hσ_sq]
      nlinarith
    refine ⟨G_slab s j x_t, ⟨hz_intWm, hz_notK⟩, ?_⟩
    rw [dist_comm]
    exact hCont_δ x_t hxt_wide hdist_xt
  
  have hOutBdry_sub_Csh : spcShellOuterBdry c₁ Rm ⊆ C_sh := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    rcases hx.2 with h0 | h1 | h2
    · left; linarith
    · right; left; linarith
    · right; right; linarith
  have hOutBdry_sub_ext : spcShellOuterBdry c₁ Rm ⊆ spcExtCollarDom m c₁ δ_x Rm := by
    rintro x ⟨⟨hx0, hxR1, hxR2⟩, hface⟩
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    rcases hface with h0 | h1 | h2
    · left; linarith
    · right; left; linarith
    · right; right; left; linarith
  have hOuter_β : W_m \ interior W_m = β_sh '' spcShellOuterBdry c₁ Rm := by
    ext y; constructor
    · intro hy
      rw [hBdry_Wm] at hy
      rcases hy with (⟨x, ⟨hx0, hxR⟩, rfl⟩ | ⟨x, ⟨hx0, hxR⟩, rfl⟩) | ⟨x, ⟨hx0, hxR1, hxR2⟩, rfl⟩
      · have hxB : x ∈ spcShellOuterBdry c₁ Rm :=
          ⟨⟨hx0, by linarith, by linarith⟩, Or.inr (Or.inl hxR)⟩
        exact ⟨x, hxB, hβ_αm x (hOutBdry_sub_Csh hxB) hxR⟩
      · have hxB : x ∈ spcShellOuterBdry c₁ Rm :=
          ⟨⟨hx0, by linarith, by linarith⟩, Or.inr (Or.inr hxR)⟩
        exact ⟨x, hxB, hβ_αm1 x (hOutBdry_sub_Csh hxB) hxR⟩
      · have hxB : x ∈ spcShellOuterBdry c₁ Rm :=
          ⟨⟨by linarith, hxR1, hxR2⟩, Or.inl hx0⟩
        exact ⟨x, hxB, hβ_ht x (hOutBdry_sub_Csh hxB) hx0⟩
    · rintro ⟨x, hxB, rfl⟩
      exact (hβ_bdry x (hOutBdry_sub_Csh hxB)).mpr hxB.2
  have hOuter_cl : (W_m \ interior W_m) \ K_slabs ⊆ closure (interior W_m \ K_slabs) := by
    rintro y ⟨hyOut, hyNotK⟩
    rw [hOuter_β] at hyOut
    rcases hyOut with ⟨x, hxB, rfl⟩
    rw [Metric.mem_closure_iff]
    intro ε hε_pos
    obtain ⟨ε_K, hεK_pos, hBall_K⟩ :=
      Metric.isOpen_iff.mp hClosed_Kslabs.isOpen_compl (β_sh x) hyNotK
    let ε' : ℝ := min ε ε_K
    have hε'_pos : 0 < ε' := lt_min hε_pos hεK_pos
    have hxC : x ∈ C_sh := hOutBdry_sub_Csh hxB
    obtain ⟨δ, hδ_pos, hCont_β⟩ :=
      Metric.continuousOn_iff.mp hPL_Csh.1.1 x hxC ε' hε'_pos
    let Mx : ℝ := max (|x 1|) (|x 2|)
    have hMx_lo : Rm ≤ Mx := hxB.1.2.1
    have hMx_hi : Mx ≤ Rm + 4 := hxB.1.2.2
    have hMx_pos : 0 < Mx := by linarith
    let t : ℝ := min (min (δ_x / 4) (1 / 64)) (δ / 6)
    have ht_pos : 0 < t := lt_min (lt_min (by linarith) (by norm_num)) (by linarith)
    have ht_le_δx : t ≤ δ_x / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
    have ht_le64 : t ≤ 1 / 64 := le_trans (min_le_left _ _) (min_le_right _ _)
    have ht_leδ : t ≤ δ / 6 := min_le_right _ _
    let lam_t : ℝ := ((1 - t) * Mx + t * (Rm + 2)) / Mx
    have hlam_mul : lam_t * Mx = (1 - t) * Mx + t * (Rm + 2) :=
      div_mul_cancel₀ _ (ne_of_gt hMx_pos)
    have hlam_pos : 0 < lam_t := div_pos (by nlinarith) hMx_pos
    let x_t : R3 := BraidClosure.mkR3 ((1 - t) * x 0) (lam_t * x 1) (lam_t * x 2)
    have hMax_xt : max (|x_t 1|) (|x_t 2|) = lam_t * Mx := by
      simp only [x_t, hMk1, hMk2, abs_mul, abs_of_pos hlam_pos]
      rcases le_total (|x 1|) (|x 2|) with h12 | h21
      · have h1 : max (|x 1|) (|x 2|) = |x 2| := max_eq_right h12
        have h2 : max (lam_t * |x 1|) (lam_t * |x 2|) = lam_t * |x 2| :=
          max_eq_right (mul_le_mul_of_nonneg_left h12 (le_of_lt hlam_pos))
        dsimp [Mx]; rw [h1, h2]
      · have h1 : max (|x 1|) (|x 2|) = |x 1| := max_eq_left h21
        have h2 : max (lam_t * |x 1|) (lam_t * |x 2|) = lam_t * |x 1| :=
          max_eq_left (mul_le_mul_of_nonneg_left h21 (le_of_lt hlam_pos))
        dsimp [Mx]; rw [h1, h2]
    have hxt0_lt : |x_t 0| < c₁ := by
      simp only [x_t, hMk0, abs_mul, abs_of_pos (by linarith : 0 < 1 - t)]
      nlinarith [hxB.1.1]
    have hxtR_gt : Rm < max (|x_t 1|) (|x_t 2|) := by
      rw [hMax_xt, hlam_mul]; nlinarith
    have hxtR_lt : max (|x_t 1|) (|x_t 2|) < Rm + 4 := by
      rw [hMax_xt, hlam_mul]; nlinarith
    have hxt_Dm : x_t ∈ D_m := ⟨le_of_lt hxt0_lt, le_of_lt hxtR_gt, le_of_lt hxtR_lt⟩
    have hxt_Csh : x_t ∈ C_sh := by
      refine ⟨hxt_Dm, ?_⟩
      rcases hxB.2 with h0 | hR1 | hR2
      · left
        simp only [x_t, hMk0, abs_mul, abs_of_pos (by linarith : 0 < 1 - t), h0]
        nlinarith
      · right; left
        rw [hMax_xt, hlam_mul]
        change Mx = Rm at hR1
        nlinarith
      · right; right
        rw [hMax_xt, hlam_mul]
        change Mx = Rm + 4 at hR2
        nlinarith
    have hz_intWm : β_sh x_t ∈ interior W_m := by
      have hz_Wm : β_sh x_t ∈ W_m := hCsh_sub_Wm ⟨x_t, hxt_Csh, rfl⟩
      by_contra hz_notInt
      have hz_bdry := (hβ_bdry x_t hxt_Csh).mp ⟨hz_Wm, hz_notInt⟩
      rcases hz_bdry with h0 | h1 | h2 <;> linarith
    have hdist_xt : dist x_t x < δ := by
      apply hDist_lt_of_sq x_t x δ hδ_pos
      have hx0_bds := abs_le.mp hxB.1.1
      have hsq0 : (x_t 0 - x 0) ^ 2 ≤ t ^ 2 := by
        simp only [x_t, hMk0]
        have hcalc : ((1 - t) * x 0 - x 0) ^ 2 = t ^ 2 * x 0 ^ 2 := by ring
        rw [hcalc]
        have hx0_sq : x 0 ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have hlam_diff_Mx : |lam_t - 1| * Mx ≤ 2 * t := by
        have hdiff : (lam_t - 1) * Mx = t * (Rm + 2 - Mx) := by linarith [hlam_mul]
        have habs : |Rm + 2 - Mx| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        calc |lam_t - 1| * Mx = |lam_t - 1| * |Mx| := by rw [abs_of_pos hMx_pos]
          _ = |(lam_t - 1) * Mx| := (abs_mul _ _).symm
          _ = |t * (Rm + 2 - Mx)| := by rw [hdiff]
          _ = t * |Rm + 2 - Mx| := by rw [abs_mul, abs_of_pos ht_pos]
          _ ≤ 2 * t := by nlinarith
      have hsq1 : (x_t 1 - x 1) ^ 2 ≤ 4 * t ^ 2 := by
        have hx1_le : |x 1| ≤ Mx := le_max_left _ _
        have habs1 : |x_t 1 - x 1| ≤ 2 * t := by
          simp only [x_t, hMk1]
          calc |lam_t * x 1 - x 1| = |(lam_t - 1) * x 1| := by ring_nf
            _ = |lam_t - 1| * |x 1| := abs_mul _ _
            _ ≤ |lam_t - 1| * Mx := mul_le_mul_of_nonneg_left hx1_le (abs_nonneg _)
            _ ≤ 2 * t := hlam_diff_Mx
        have hbds1 := abs_le.mp habs1
        nlinarith
      have hsq2 : (x_t 2 - x 2) ^ 2 ≤ 4 * t ^ 2 := by
        have hx2_le : |x 2| ≤ Mx := le_max_right _ _
        have habs2 : |x_t 2 - x 2| ≤ 2 * t := by
          simp only [x_t, hMk2]
          calc |lam_t * x 2 - x 2| = |(lam_t - 1) * x 2| := by ring_nf
            _ = |lam_t - 1| * |x 2| := abs_mul _ _
            _ ≤ |lam_t - 1| * Mx := mul_le_mul_of_nonneg_left hx2_le (abs_nonneg _)
            _ ≤ 2 * t := hlam_diff_Mx
        have hbds2 := abs_le.mp habs2
        nlinarith
      nlinarith
    have hdist_β : dist (β_sh x_t) (β_sh x) < ε' := hCont_β x_t hxt_Csh hdist_xt
    have hz_notK : β_sh x_t ∉ K_slabs :=
      hBall_K (lt_of_lt_of_le hdist_β (min_le_right _ _))
    refine ⟨β_sh x_t, ⟨hz_intWm, hz_notK⟩, ?_⟩
    rw [dist_comm]
    exact lt_of_lt_of_le hdist_β (min_le_left _ _)
  
  have hReg_Wrem : W_rem ⊆ closure (interior W_rem) := by
    rw [hInt_Wrem]
    intro y hy
    change y ∈ W_m \ O_slabs at hy
    by_cases hyK : y ∈ K_slabs
    · exact hWall_cl ⟨hyK, hy.2⟩
    · by_cases hyInt : y ∈ interior W_m
      · exact subset_closure ⟨hyInt, hyK⟩
      · exact hOuter_cl ⟨⟨hy.1, hyInt⟩, hyK⟩
  have hPA_Xfat : IsPiecewiseAffineMapOn X_fat B_wide :=
    _hPAOpen.2.2.1 (pcfWideExtCollarDom m c₁ δ_x Rm) X_fat cells_Xfat B_wide
      hPA_Bwide hXfat_sub_wideCol hPart_Xfat
  have hInj_Xfat : Set.InjOn B_wide X_fat :=
    hInj_Bwide.mono hXfat_sub_wideCol
  have hKnar_sub_Xfat : K_nar_all ⊆ X_fat :=
    hKnar_sub_intXfat.trans interior_subset
  have hReg_exc : W_m \ (B_wide '' interior K_nar_all) ⊆
      closure (interior (W_m \ (B_wide '' interior K_nar_all))) := by
    rw [hExc_eq]
    exact hReg_Wrem
  obtain ⟨hComp_exc, cells_rem, hPart_exc⟩ :=
    _hPAOpen.2.2.2 W_m X_fat K_nar_all cells_Wm cells_Knar B_wide
      hComp_Wm hPart_Wm hComp_Xfat hPA_Xfat hInj_Xfat
      hComp_Knar hKnar_sub_Xfat hPart_Knar hReg_exc
  have hComp_Wrem : IsCompact W_rem := hExc_eq ▸ hComp_exc
  have hPart_Wrem : IsPolyCellPartition W_rem cells_rem := hExc_eq ▸ hPart_exc
  
  have hβ_eq_Bw_out : Set.EqOn β_sh B_wide (spcShellOuterBdry c₁ Rm) := by
    intro x hx
    have hxC : x ∈ C_sh := hOutBdry_sub_Csh hx
    have hxExt : x ∈ spcExtCollarDom m c₁ δ_x Rm := hOutBdry_sub_ext hx
    rcases hx.2 with h0 | h1 | h2
    · rw [hβ_ht x hxC h0, hBw_ht x hxExt (by linarith)]
    · rw [hβ_αm x hxC h1, hBw_αm x hxExt hx.1.1 (by linarith)]
    · rw [hβ_αm1 x hxC h2, hBw_αm1 x hxExt hx.1.1 (by linarith)]
  have hOuter_Bw : W_m \ interior W_m = B_wide '' spcShellOuterBdry c₁ Rm := by
    rw [hOuter_β]
    exact Set.image_congr hβ_eq_Bw_out
  have hOutBdry_sub_wideCol : spcShellOuterBdry c₁ Rm ⊆ pcfWideExtCollarDom m c₁ δ_x Rm :=
    hOutBdry_sub_ext.trans hExt_sub_wideCol
  have hBdry_Wrem : W_rem \ interior W_rem =
      B_wide '' ((spcShellOuterBdry c₁ Rm \ U_all) ∪ (D_nar_all \ U_all)) := by
    have hSet_bdry : W_rem \ interior W_rem = ((W_m \ interior W_m) ∪ K_slabs) \ O_slabs := by
      rw [hInt_Wrem]
      change (W_m \ O_slabs) \ (interior W_m \ K_slabs) = ((W_m \ interior W_m) ∪ K_slabs) \ O_slabs
      ext y
      constructor
      · rintro ⟨⟨hyWm, hyNotO⟩, hyNotInt⟩
        refine ⟨?_, hyNotO⟩
        by_cases hyK : y ∈ K_slabs
        · exact Or.inr hyK
        · exact Or.inl ⟨hyWm, fun hyI => hyNotInt ⟨hyI, hyK⟩⟩
      · rintro ⟨⟨hyWm, hyNotI⟩ | hyK, hyNotO⟩
        · exact ⟨⟨hyWm, hyNotO⟩, fun ⟨hyI, _⟩ => hyNotI hyI⟩
        · exact ⟨⟨hKslabs_sub_Wm hyK, hyNotO⟩, fun ⟨_, hyNotK⟩ => hyNotK hyK⟩
    rw [hSet_bdry, hOuter_Bw, hKslabs_eq, hOslabs_eq]
    ext y; constructor
    · rintro ⟨⟨x, hxOut, rfl⟩ | ⟨x, hxNar, rfl⟩, hyNotU⟩
      · exact ⟨x, Or.inl ⟨hxOut, fun hxU => hyNotU ⟨x, hxU, rfl⟩⟩, rfl⟩
      · exact ⟨x, Or.inr ⟨hxNar, fun hxU => hyNotU ⟨x, hxU, rfl⟩⟩, rfl⟩
    · rintro ⟨x, ⟨hxOut, hxNotU⟩ | ⟨hxNar, hxNotU⟩, rfl⟩
      · refine ⟨Or.inl ⟨x, hxOut, rfl⟩, ?_⟩
        rintro ⟨x', hx'U, hEq⟩
        exact hxNotU (hInj_Bwide (hU_sub_wideCol hx'U) (hOutBdry_sub_wideCol hxOut) hEq ▸ hx'U)
      · refine ⟨Or.inr ⟨x, hxNar, rfl⟩, ?_⟩
        rintro ⟨x', hx'U, hEq⟩
        exact hxNotU (hInj_Bwide (hU_sub_wideCol hx'U) (hDnar_sub_wideCol hxNar) hEq ▸ hx'U)
  
  have hCtwo_inter_Dm : C_two ∩ D_m = C_sh := by
    ext z; constructor
    · rintro ⟨hz2, hzD⟩
      exact ⟨hzD, hz2.2.2.2⟩
    · rintro ⟨hzD, hzCol⟩
      exact ⟨⟨by linarith [hzD.1], by linarith [hzD.2.1], by linarith [hzD.2.2], hzCol⟩, hzD⟩
  have hInj_β : Set.InjOn β_sh C_two := by
    intro a ha b hb hab
    calc a = β_sh_inv (β_sh a) := (hPL_Ctwo.2.2.2.2.1 a ha).symm
      _ = β_sh_inv (β_sh b) := by rw [hab]
      _ = b := hPL_Ctwo.2.2.2.2.1 b hb
  have hLoc_charts : ∀ x₀ ∈ (spcShellOuterBdry c₁ Rm \ U_all) ∪ (D_nar_all \ U_all),
      ∃ (r : ℝ) (K_loc : Set R3) (F_loc : R3 → R3),
        0 < r ∧
        IsCompact K_loc ∧
        IsPiecewiseAffineMapOn K_loc F_loc ∧
        Set.InjOn F_loc K_loc ∧
        Metric.ball x₀ r ⊆ interior K_loc ∧
        (∀ x ∈ Metric.ball x₀ r ∩ spcExtCollarDom m c₁ δ_x Rm, F_loc x = B_wide x) ∧
        (∀ x ∈ Metric.ball x₀ r, F_loc x ∈ W_rem ↔ x ∈ D_m \ U_all) := by
    intro x₀ hx₀
    by_cases hx₀_nar : x₀ ∈ D_nar_all
    · simp only [D_nar_all, Set.mem_iUnion] at hx₀_nar
      rcases hx₀_nar with ⟨s, j, hx₀_sj⟩
      have hx₀_int : x₀ ∈ interior (pcfFatSlabBox c₁ δ_x Rm s j) :=
        (hFat_props s j).2.2.2.2 hx₀_sj
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_int
      obtain ⟨cells_fat_sj, hPart_fat_sj⟩ := (hFat_props s j).2.2.1
      refine ⟨r, pcfFatSlabBox c₁ δ_x Rm s j, B_wide, hr_pos,
        (hFat_props s j).2.1,
        _hPAOpen.2.2.1 (pcfWideExtCollarDom m c₁ δ_x Rm) (pcfFatSlabBox c₁ δ_x Rm s j)
          cells_fat_sj B_wide hPA_Bwide (hFat_props s j).2.2.2.1 hPart_fat_sj,
        hInj_Bwide.mono (hFat_props s j).2.2.2.1,
        hr_ball,
        fun _ _ => rfl, ?_⟩
      intro x hx
      exact hConj1 x ((hFat_props s j).2.2.2.1 (interior_subset (hr_ball hx)))
    · have hx₀_out : x₀ ∈ spcShellOuterBdry c₁ Rm := by
        rcases hx₀ with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact False.elim (hx₀_nar h)
      have hx₀_intCtwo : x₀ ∈ interior C_two := hOutBdry_sub_intCtwo hx₀_out
      have hx₀_Ctwo : x₀ ∈ C_two := interior_subset hx₀_intCtwo
      have hx₀_ext : x₀ ∈ spcExtCollarDom m c₁ δ_x Rm := hOutBdry_sub_ext hx₀_out
      have hβx₀_notK : β_sh x₀ ∉ K_slabs := by
        rw [hβ_eq_Bw x₀ hx₀_ext hx₀_Ctwo hx₀_nar, hKslabs_eq]
        rintro ⟨x', hx'Nar, hEq⟩
        exact hx₀_nar (hInj_Bwide (hDnar_sub_wideCol hx'Nar) (hExt_sub_wideCol hx₀_ext) hEq ▸ hx'Nar)
      obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_intCtwo
      obtain ⟨r₂, hr₂_pos, hr₂_ball⟩ :=
        Metric.isOpen_iff.mp hClosed_Dnar.isOpen_compl x₀ hx₀_nar
      obtain ⟨ε_K, hεK_pos, hBall_K⟩ :=
        Metric.isOpen_iff.mp hClosed_Kslabs.isOpen_compl (β_sh x₀) hβx₀_notK
      obtain ⟨r₃, hr₃_pos, hr₃_cont⟩ :=
        Metric.continuousOn_iff.mp hPL_Ctwo.1.1 x₀ hx₀_Ctwo ε_K hεK_pos
      let r : ℝ := min (min r₁ r₂) r₃
      have hr_pos : 0 < r := lt_min (lt_min hr₁_pos hr₂_pos) hr₃_pos
      have hr_le₁ : r ≤ r₁ := le_trans (min_le_left _ _) (min_le_left _ _)
      have hr_le₂ : r ≤ r₂ := le_trans (min_le_left _ _) (min_le_right _ _)
      have hr_le₃ : r ≤ r₃ := min_le_right _ _
      have hr_sub_intCtwo : Metric.ball x₀ r ⊆ interior C_two :=
        (Metric.ball_subset_ball hr_le₁).trans hr₁_ball
      refine ⟨r, C_two, β_sh, hr_pos, hComp_Ctwo, hPL_Ctwo.1, hInj_β, hr_sub_intCtwo, ?_, ?_⟩
      · rintro x ⟨hx_ball, hx_ext⟩
        have hx_Ctwo : x ∈ C_two := interior_subset (hr_sub_intCtwo hx_ball)
        have hx_notNar : x ∉ D_nar_all := hr₂_ball (Metric.ball_subset_ball hr_le₂ hx_ball)
        exact hβ_eq_Bw x hx_ext hx_Ctwo hx_notNar
      · intro x hx_ball
        have hx_Ctwo : x ∈ C_two := interior_subset (hr_sub_intCtwo hx_ball)
        have hx_notNar : x ∉ D_nar_all := hr₂_ball (Metric.ball_subset_ball hr_le₂ hx_ball)
        have hx_notU : x ∉ U_all := fun hU => hx_notNar (hU_sub_Dnar hU)
        have hdist_r₃ : dist x x₀ < r₃ := lt_of_lt_of_le hx_ball hr_le₃
        have hβx_notK : β_sh x ∉ K_slabs := hBall_K (hr₃_cont x hx_Ctwo hdist_r₃)
        have hβx_notO : β_sh x ∉ O_slabs := fun hO => hβx_notK (hO_sub_K hO)
        change β_sh x ∈ W_m \ O_slabs ↔ x ∈ D_m \ U_all
        constructor
        · rintro ⟨hWm, _⟩
          refine ⟨?_, hx_notU⟩
          have hInter : β_sh x ∈ β_sh '' C_sh :=
            hWm_inter_Ctwo.subset ⟨hWm, ⟨x, hx_Ctwo, rfl⟩⟩
          rcases hInter with ⟨x', hx'_Csh, hEq⟩
          have hx'_Ctwo : x' ∈ C_two := by
            have hx'_both : x' ∈ C_two ∩ D_m := by rw [hCtwo_inter_Dm]; exact hx'_Csh
            exact hx'_both.1
          have hx'_eq : x' = x := hInj_β hx'_Ctwo hx_Ctwo hEq
          subst x'
          exact hx'_Csh.1
        · rintro ⟨hxD, _⟩
          refine ⟨?_, hβx_notO⟩
          have hx_Csh : x ∈ C_sh := by
            rw [← hCtwo_inter_Dm]
            exact ⟨hx_Ctwo, hxD⟩
          exact hCsh_sub_Wm ⟨x, hx_Csh, rfl⟩
  exact ⟨hConj1, hComp_Wrem, ⟨cells_rem, hPart_Wrem⟩, hInt_Wrem, hBdry_Wrem, hLoc_charts⟩


theorem post_cut_four_stratum_map_and_residual_polyhedron (_hPAOpen : PAOpenAndSubPartitionProp)
    (_hTK : PAOrientedToolkitProp)
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h_tilde h_tilde_inv : R3 → R3)
    (hCont_ht : Continuous h_tilde)
    (hOpen_ht : IsOpen (h_tilde '' Set.univ))
    (hCont_inv : ContinuousOn h_tilde_inv (h_tilde '' Set.univ))
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hPA_ht : ∀ N : ℕ, 1 ≤ N →
      IsPiecewiseAffineMapOn
        {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N : ℝ) ∧ |x 2| ≤ (N : ℝ)} h_tilde)
    (m : ℕ) (hm : 1 ≤ m)
    (B_m B_m1 : Set R3) (cells_Bm cells_Bm1 cells_Wm : List PolyCell3)
    (α_m α_m_inv α_m1 α_m1_inv β_sh β_sh_inv : R3 → R3)
    (Pi_m : R3 → ℝ × ℝ)
    (G_slab : Fin 4 → Fin (2 * m) → R3 → R3)
    (hCut_m : IsOneHandleTightAnnulusCut η h_tilde h_tilde_inv m B_m cells_Bm α_m α_m_inv)
    (hCut_m1 : IsOneHandleTightAnnulusCut η h_tilde h_tilde_inv (m + 1) B_m1 cells_Bm1 α_m1 α_m1_inv)
    (hShell : IsShellCollarAndClampedPA η h_tilde h_tilde_inv m B_m B_m1 α_m α_m1
      cells_Wm β_sh β_sh_inv Pi_m)
    (hSlabs : ∀ (s : Fin 4) (j : Fin (2 * m)),
      IsEastMeridionalWideSlab η (h_tilde ∘ rot90XY s.val) m
        (B_m1 \ (interior B_m ∪
          h_tilde '' {x : R3 | |x 0| = 1 - (3 / 4 : ℝ) * η ∧ max (|x 1|) (|x 2|) < (4 * m : ℝ)}))
        (α_m ∘ rot90XY s.val) (α_m1 ∘ rot90XY s.val)
        (-(4 * m : ℝ) + (4 * j.val : ℝ) + 2)
        (fun x => G_slab s j (rot90XY s.val x))) :
    let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
    let δ_x : ℝ := η / 16
    let Rm : ℝ := (4 * m : ℝ)
    let W_m : Set R3 := B_m1 \ (interior B_m ∪
      h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1|) (|x 2|) < Rm})
    let U_all : Set R3 := ⋃ (s : Fin 4) (j : Fin (2 * m)), spcOpenNarSlabDom c₁ Rm s j
    let D_nar_all : Set R3 := ⋃ (s : Fin 4) (j : Fin (2 * m)), spcNarSlabDom c₁ Rm s j
    let W_rem : Set R3 := W_m \ ⋃ (s : Fin 4) (j : Fin (2 * m)), G_slab s j '' spcOpenNarSlabDom c₁ Rm s j
    (∀ (s₁ s₂ : Fin 4) (j₁ j₂ : Fin (2 * m)), (s₁, j₁) ≠ (s₂, j₂) →
      Disjoint (spcSlabEnclDom c₁ Rm s₁ j₁) (spcSlabEnclDom c₁ Rm s₂ j₂)) ∧
    (∀ (s : Fin 4) (j : Fin (2 * m)),
      IsPiecewiseAffineMapOn (spcNarSlabDom c₁ Rm s j) (G_slab s j) ∧
      G_slab s j '' spcWideSlabDom c₁ Rm s j ⊆ h_tilde '' spcSlabEnclDom c₁ Rm s j) ∧
    ∃ (B_ext : R3 → R3) (cells_rem : List PolyCell3),
      IsPiecewiseAffineMapOn (spcExtCollarDom m c₁ δ_x Rm) B_ext ∧
      Set.InjOn B_ext (spcExtCollarDom m c₁ δ_x Rm) ∧
      (∀ x ∈ spcExtCollarDom m c₁ δ_x Rm, c₁ ≤ |x 0| → B_ext x = h_tilde x) ∧
      (∀ x ∈ spcExtCollarDom m c₁ δ_x Rm, |x 0| ≤ c₁ → max (|x 1|) (|x 2|) ≤ Rm → B_ext x = α_m x) ∧
      (∀ x ∈ spcExtCollarDom m c₁ δ_x Rm, |x 0| ≤ c₁ → Rm + 4 ≤ max (|x 1|) (|x 2|) → B_ext x = α_m1 x) ∧
      (∀ (s : Fin 4) (j : Fin (2 * m)), ∀ x ∈ spcNarSlabDom c₁ Rm s j, B_ext x = G_slab s j x) ∧
      (∀ x ∈ spcExtCollarDom m c₁ δ_x Rm,
        B_ext x ∈ W_rem ↔ x ∈ oneHandleShellDom c₁ Rm (Rm + 4) \ U_all) ∧
      IsCompact W_rem ∧
      IsPolyCellPartition W_rem cells_rem ∧
      interior W_rem = interior W_m \ ⋃ (s : Fin 4) (j : Fin (2 * m)), G_slab s j '' spcNarSlabDom c₁ Rm s j ∧
      W_rem \ interior W_rem = B_ext '' ((spcShellOuterBdry c₁ Rm \ U_all) ∪ (D_nar_all \ U_all)) ∧
      (∀ x₀ ∈ (spcShellOuterBdry c₁ Rm \ U_all) ∪ (D_nar_all \ U_all),
        ∃ (r : ℝ) (K_loc : Set R3) (F_loc : R3 → R3),
          0 < r ∧
          IsCompact K_loc ∧
          IsPiecewiseAffineMapOn K_loc F_loc ∧
          Set.InjOn F_loc K_loc ∧
          Metric.ball x₀ r ⊆ interior K_loc ∧
          (∀ x ∈ Metric.ball x₀ r ∩ spcExtCollarDom m c₁ δ_x Rm, F_loc x = B_ext x) ∧
          (∀ x ∈ Metric.ball x₀ r,
            F_loc x ∈ W_rem ↔ x ∈ oneHandleShellDom c₁ Rm (Rm + 4) \ U_all)) :=
by
  intro c₁ δ_x Rm W_m U_all D_nar_all W_rem
  have hδx_def : δ_x = η / 16 := rfl
  have hδx_pos : 0 < δ_x := by rw [hδx_def]; linarith [hη.1]

  obtain ⟨hDisj_encl, hDisj_fat, hSlab_boxes, hComp_Xfat, hPart_Xfat, hComp_Knar, hPart_Knar,
      hKnar_sub, hShell_inter_Knar, hEnd_str, hIn_str, hOut_str, hExt_part, hExt_sub_wide,
      hWide_union, hDisj_EI, hDisj_EIO, hDisj_EIOS, hComp_Ctwo, hOutBdry_sub_Ctwo⟩ :=
    pcf_wide_collar_boxes_and_slab_disjointness η hη m hm

  have hNar_sub_wide : ∀ (s : Fin 4) (j : Fin (2 * m)),
      spcNarSlabDom c₁ Rm s j ⊆ spcWideSlabDom c₁ Rm s j := by
    rintro s j _ ⟨u, ⟨hu0, hu1a, hu1b, hu2⟩, rfl⟩
    exact ⟨u, ⟨hu0, hu1a, hu1b, le_trans hu2 (by norm_num)⟩, rfl⟩

  have hWide_sub_fat : ∀ (s : Fin 4) (j : Fin (2 * m)),
      spcWideSlabDom c₁ Rm s j ⊆ pcfFatSlabBox c₁ δ_x Rm s j := by
    rintro s j _ ⟨u, ⟨hu0, hu1a, hu1b, hu2⟩, rfl⟩
    exact ⟨u, ⟨by linarith, by linarith, by linarith, hu2⟩, rfl⟩

  have hDisj_wide : ∀ (s₁ s₂ : Fin 4) (j₁ j₂ : Fin (2 * m)), (s₁, j₁) ≠ (s₂, j₂) →
      Disjoint (spcWideSlabDom c₁ Rm s₁ j₁) (spcWideSlabDom c₁ Rm s₂ j₂) :=
    fun s₁ s₂ j₁ j₂ hne =>
      (hDisj_fat s₁ s₂ j₁ j₂ hne).mono (hWide_sub_fat s₁ j₁) (hWide_sub_fat s₂ j₂)

  obtain ⟨hSlabs_wide, B_wide, hPA_Bwide, hInj_Bwide, hBw_ht, hBw_αm, hBw_αm1,
      hBw_slab, hBw_Wm, hBw_βsh⟩ :=
    four_stratum_wide_collar_map_and_injectivity _hTK
      poly_cell_partition_restriction_and_pullback η hη
      h_tilde h_tilde_inv hCont_ht hOpen_ht hCont_inv hLeft_ht hPA_ht
      m hm B_m B_m1 cells_Bm cells_Bm1 cells_Wm
      α_m α_m_inv α_m1 α_m1_inv β_sh β_sh_inv Pi_m G_slab
      hCut_m hCut_m1 hShell hSlabs hDisj_encl hDisj_wide
      (fun s j => (hSlab_boxes s j).2.2.1)
      ⟨hEnd_str, hIn_str, hOut_str, hWide_union, hDisj_EI, hDisj_EIO, hDisj_EIOS⟩

  have hPA_nar_slab : ∀ (s : Fin 4) (j : Fin (2 * m)),
      IsPiecewiseAffineMapOn (spcNarSlabDom c₁ Rm s j) (G_slab s j) := by
    intro s j
    obtain ⟨cells_nar, hPart_nar⟩ := (hSlab_boxes s j).2.1
    exact poly_cell_partition_restriction_and_pullback.1
      (spcNarSlabDom c₁ Rm s j) (spcWideSlabDom c₁ Rm s j) cells_nar (G_slab s j)
      hPart_nar (hNar_sub_wide s j) (hSlabs_wide s j).1

  obtain ⟨cells_ext, hPart_ext⟩ := hExt_part
  have hPA_Bext : IsPiecewiseAffineMapOn (spcExtCollarDom m c₁ δ_x Rm) B_wide :=
    poly_cell_partition_restriction_and_pullback.1
      (spcExtCollarDom m c₁ δ_x Rm) (pcfWideExtCollarDom m c₁ δ_x Rm) cells_ext B_wide
      hPart_ext hExt_sub_wide hPA_Bwide
  have hInj_Bext : Set.InjOn B_wide (spcExtCollarDom m c₁ δ_x Rm) :=
    hInj_Bwide.mono hExt_sub_wide

  obtain ⟨hBw_Wrem, hComp_Wrem, ⟨cells_rem, hPart_Wrem⟩, hInt_Wrem, hBdry_Wrem, hLoc_charts⟩ :=
    post_cut_excision_regular_closed_and_local_charts _hPAOpen _hTK η hη
      h_tilde h_tilde_inv m hm B_m B_m1 cells_Wm α_m α_m1 β_sh β_sh_inv Pi_m G_slab B_wide
      hShell hSlabs
      ⟨hDisj_fat,
       fun s j => ⟨(hSlab_boxes s j).1, (hSlab_boxes s j).2.2.2.2⟩,
       hComp_Xfat, hPart_Xfat, hComp_Knar, hPart_Knar,
       hKnar_sub, hShell_inter_Knar, hExt_sub_wide, hComp_Ctwo, hOutBdry_sub_Ctwo⟩
      ⟨fun s j => (hSlabs_wide s j).1,
       hPA_Bwide, hInj_Bwide,
       fun x hx hc => hBw_ht x (hExt_sub_wide hx) hc,
       fun x hx hc hxr => hBw_αm x (hExt_sub_wide hx) hc hxr,
       fun x hx hc hxr => hBw_αm1 x (hExt_sub_wide hx) hc hxr,
       hBw_slab, hBw_Wm, hBw_βsh⟩

  refine ⟨hDisj_encl,
    fun s j => ⟨hPA_nar_slab s j, (hSlabs_wide s j).2⟩,
    B_wide, cells_rem,
    hPA_Bext, hInj_Bext,
    fun x hx hc => hBw_ht x (hExt_sub_wide hx) hc,
    fun x hx hc hxr => hBw_αm x (hExt_sub_wide hx) hc hxr,
    fun x hx hc hxr => hBw_αm1 x (hExt_sub_wide hx) hc hxr,
    fun s j x hx => hBw_slab s j x (hNar_sub_wide s j hx),
    fun x hx => hBw_Wrem x (hExt_sub_wide hx),
    hComp_Wrem, hPart_Wrem, hInt_Wrem, hBdry_Wrem, hLoc_charts⟩

