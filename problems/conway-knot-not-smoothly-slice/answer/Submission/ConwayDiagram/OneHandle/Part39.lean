import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part07

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem peeled_shell_core_and_regular_slice_manifold (_hPAOpen : PAOpenAndSubPartitionProp)
    (_hTK : PAOrientedToolkitProp)
    (hLat : pcut_GlobalPALatticeSpec)
    (hArr : ∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid)
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h_tilde h_tilde_inv : R3 → R3)
    (hCont_ht : Continuous h_tilde)
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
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
    let δ_x : ℝ := η / 16
    let Rm : ℝ := (4 * m : ℝ)
    let W_m : Set R3 := B_m1 \ (interior B_m ∪
      h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1|) (|x 2|) < Rm})
    ∃ (t_minus t_plus : ℝ) (cells_slice : List PolyCell3),
      let M_slice : Set R3 := emdSliceSet c₁ δ_x Rm W_m β_sh Pi_m t_minus t_plus
      t_minus ∈ Set.Ioo (cj - 5 / 8) (cj - 9 / 16) ∧
      t_plus ∈ Set.Ioo (cj + 9 / 16) (cj + 5 / 8) ∧
      IsCompact M_slice ∧
      IsPolyCellPartition M_slice cells_slice ∧
      IsPLManifoldWithBdry3 M_slice ∧
      M_slice ⊆ interior W_m ∧
      (∀ z ∈ M_slice, 0 ≤ (Pi_m z).1 ∧ |(Pi_m z).2 - cj| < 5 / 8) ∧
      (∀ w ∈ cubeFrame316, 1 / 2 < max (|w 0|) (|w 1|) →
        β_sh (emdTroughFwd c₁ δ_x Rm cj w) ∉ M_slice) ∧
      (∀ z ∈ W_m, 0 ≤ (Pi_m z).1 → |(Pi_m z).2 - cj| < 5 / 8 →
        z ∈ h_tilde '' {u : R3 | |u 0| ≤ c₁ ∧
          Rm - 1 / 16 ≤ u 1 ∧ u 1 ≤ Rm + 17 / 4 ∧ |u 2 - cj| < 7 / 8}) :=
by
  classical
  clear hCont_ht
  
  
  
  have hPillar3 : ∀ (X_col U_dom M : Set R3) (F : R3 → R3) (a b x_star : R3),
      IsCompact X_col →
      IsPiecewiseAffineMapOn X_col F →
      Set.InjOn F X_col →
      IsOpen U_dom →
      U_dom ⊆ interior X_col →
      (∀ i : Fin 3, a i < b i) →
      x_star ∈ closedBox3 a b \ openBox3 a b →
      x_star ∈ U_dom →
      (∀ x ∈ U_dom, F x ∈ M ↔ x ∈ closedBox3 a b) →
      ∃ (U : Set R3) (φ φ_inv : R3 → R3),
        F x_star ∈ interior U ∧
        IsPLHomeoOn (closedCube3 1) U φ φ_inv ∧
        U ∩ M = φ '' {u : R3 | u ∈ closedCube3 1 ∧ 0 ≤ u 2} := by
    clear hArr η hη h_tilde h_tilde_inv hLeft_ht m hm B_m B_m1 cells_Bm cells_Bm1 cells_Wm
      α_m α_m_inv α_m1 α_m1_inv β_sh β_sh_inv Pi_m cj hCut_m hCut_m1 hShell hcj
    intro X_col U_dom M F a b x_star _hComp_X hPA_F hInj_F hOpen_U hSub_U hLt_ab hx_bdry hx_U hLoc_eq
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
    have hGPA_const : ∀ c : ℝ, IsGlobalPA (fun _ => c) := by
      intro c
      have h0 := hLat.1 0 c
      simpa only [inner_zero_left, zero_add] using h0
    have hGPA_coord : ∀ j : Fin 3, IsGlobalPA (fun x => x j) := by
      intro j
      let ej : R3 := WithLp.toLp 2 (fun k : Fin 3 => if k = j then 1 else 0)
      have hEq : (fun x : R3 => inner ℝ ej x + 0) = (fun x : R3 => x j) := by
        funext x
        rw [add_zero, PiLp.inner_apply, Fin.sum_univ_three]
        fin_cases j <;> simp [ej]
      rw [← hEq]
      exact hLat.1 ej 0
    have hClosedCube1 : IsClosed (closedCube3 1) := by
      have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    have hCompactCube1 : IsCompact (closedCube3 1) := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosedCube1 ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      simpa using hNorm_le_two_sup x 1 zero_le_one hx
    have hOpenCube1 : IsOpen (openCube3 1) := by
      have hEq : openCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| < 1} := by ext x; simp [openCube3]
      rw [hEq]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
    have hOpenSubIntCube1 : openCube3 1 ⊆ interior (closedCube3 1) :=
      interior_maximal (fun x hx i => le_of_lt (hx i)) hOpenCube1
    let cNeg1 : R3 := BraidClosure.mkR3 (-1) (-1) (-1)
    let cPos1 : R3 := BraidClosure.mkR3 1 1 1
    have hCube1CellSet : polyCellSet (boxPolyCell cNeg1 cPos1) = closedCube3 1 := by
      ext x
      simp only [polyCellSet, boxPolyCell, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, closedCube3, Set.mem_ofPred_eq]
      have hInner : ∀ (c₀ c₁ c₂ : ℝ),
          inner ℝ (BraidClosure.mkR3 c₀ c₁ c₂) x = c₀ * x 0 + c₁ * x 1 + c₂ * x 2 := by
        intro c₀ c₁ c₂
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        change x 0 * c₀ + x 1 * c₁ + x 2 * c₂ = c₀ * x 0 + c₁ * x 1 + c₂ * x 2
        ring
      simp only [hInner]
      dsimp only [cNeg1, cPos1, BraidClosure.mkR3]
      norm_num
      constructor
      · rintro ⟨h0b, h0a, h1b, h1a, h2b, h2a⟩ i
        fin_cases i <;> (dsimp; exact abs_le.mpr ⟨by linarith, by linarith⟩)
      · intro h
        have h0 := abs_le.mp (h 0); have h1 := abs_le.mp (h 1); have h2 := abs_le.mp (h 2)
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hPart_Cube1 : IsPolyCellPartition (closedCube3 1) [boxPolyCell cNeg1 cPos1] := by
      refine ⟨?_, ?_, ?_⟩
      · intro H hH
        simp only [List.mem_singleton] at hH
        rw [hH, hCube1CellSet]
        exact ⟨0, hOpenSubIntCube1 (fun i => by simp)⟩
      · intro i j hij
        have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
        have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt
        exact absurd (Fin.ext (hi.trans hj.symm)) hij
      · ext x
        simp [hCube1CellSet]
    let act : Fin 3 → Bool := fun i => decide (x_star i = a i ∨ x_star i = b i)
    let sgn : Fin 3 → ℝ := fun i => if x_star i = b i then -1 else 1
    have hsgn_sq : ∀ i : Fin 3, sgn i * sgn i = 1 := by
      intro i; dsimp [sgn]; split_ifs <;> norm_num
    have hsgn_abs : ∀ i : Fin 3, |sgn i| = 1 := by
      intro i; dsimp [sgn]; split_ifs <;> norm_num
    let clr : Fin 3 → ℝ := fun i =>
      if act i = true then b i - a i else min (x_star i - a i) (b i - x_star i)
    have hclr_pos : ∀ i : Fin 3, 0 < clr i := by
      intro i
      dsimp [clr]
      split_ifs with hact
      · linarith [hLt_ab i]
      · have hnot : ¬ (x_star i = a i ∨ x_star i = b i) := by
          simpa [act] using hact
        push_neg at hnot
        have hxi := hx_bdry.1 i
        have h1 : a i < x_star i := lt_of_le_of_ne hxi.1 hnot.1.symm
        have h2 : x_star i < b i := lt_of_le_of_ne hxi.2 hnot.2
        exact lt_min (by linarith) (by linarith)
    obtain ⟨ε_dom, hε_dom, hBall_dom⟩ := Metric.isOpen_iff.mp hOpen_U x_star hx_U
    let δ : ℝ := min (ε_dom / 4) (min (clr 0) (min (clr 1) (clr 2)) / 2)
    have hδ_pos : 0 < δ :=
      lt_min (by linarith) (half_pos (lt_min (hclr_pos 0) (lt_min (hclr_pos 1) (hclr_pos 2))))
    have hδ_lt_clr : ∀ i : Fin 3, δ < clr i := by
      intro i
      have hle : δ ≤ min (clr 0) (min (clr 1) (clr 2)) / 2 := min_le_right _ _
      have h0 := hclr_pos 0; have h1 := hclr_pos 1; have h2 := hclr_pos 2
      fin_cases i
      · dsimp
        have hm : min (clr 0) (min (clr 1) (clr 2)) ≤ clr 0 := min_le_left _ _
        linarith
      · dsimp
        have hm : min (clr 0) (min (clr 1) (clr 2)) ≤ clr 1 :=
          le_trans (min_le_right _ _) (min_le_left _ _)
        linarith
      · dsimp
        have hm : min (clr 0) (min (clr 1) (clr 2)) ≤ clr 2 :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        linarith
    have hQ_sub_U : ∀ x : R3, (∀ i : Fin 3, |x i - x_star i| ≤ δ) → x ∈ U_dom := by
      intro x hxQ
      refine hBall_dom ?_
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 : ‖x - x_star‖ ≤ 2 * δ :=
        hNorm_le_two_sup (x - x_star) δ (le_of_lt hδ_pos) hxQ
      have h2 : δ ≤ ε_dom / 4 := min_le_left _ _
      linarith
    have hQ_box_iff : ∀ x : R3, (∀ i : Fin 3, |x i - x_star i| ≤ δ) →
        (x ∈ closedBox3 a b ↔ ∀ i : Fin 3, (act i = true → 0 ≤ sgn i * (x i - x_star i))) := by
      intro x hxQ
      constructor
      · intro hxBox i hact
        have hor : x_star i = a i ∨ x_star i = b i := of_decide_eq_true hact
        dsimp [sgn]
        split_ifs with hxb
        · rw [hxb]; linarith [(hxBox i).2]
        · rcases hor with hxa | hxb'
          · rw [hxa]; linarith [(hxBox i).1]
          · exact absurd hxb' hxb
      · intro hOrth i
        have hdist_lt : |x i - x_star i| < clr i := lt_of_le_of_lt (hxQ i) (hδ_lt_clr i)
        cases hact : act i
        · dsimp [clr] at hdist_lt
          simp only [hact, Bool.false_eq_true, ↓reduceIte] at hdist_lt
          rcases abs_lt.mp hdist_lt with ⟨hlo, hhi⟩
          have hm1 : min (x_star i - a i) (b i - x_star i) ≤ x_star i - a i := min_le_left _ _
          have hm2 : min (x_star i - a i) (b i - x_star i) ≤ b i - x_star i := min_le_right _ _
          exact ⟨by linarith, by linarith⟩
        · have hor : x_star i = a i ∨ x_star i = b i := of_decide_eq_true hact
          have hnonneg := hOrth i hact
          dsimp [clr] at hdist_lt
          simp only [hact, ↓reduceIte] at hdist_lt
          rcases abs_lt.mp hdist_lt with ⟨hlo, hhi⟩
          rcases hor with hxa | hxb
          · have hne_b : x_star i ≠ b i := by linarith [hLt_ab i]
            dsimp [sgn] at hnonneg
            simp only [hne_b, ↓reduceIte, one_mul] at hnonneg
            rw [hxa] at hnonneg hhi
            exact ⟨by linarith, by linarith⟩
          · dsimp [sgn] at hnonneg
            simp only [hxb, ↓reduceIte] at hnonneg
            rw [hxb] at hlo
            exact ⟨by linarith, by linarith⟩
    let Ψ₁ : R3 → R3 := id
    let Ψ₁_inv : R3 → R3 := id
    let Ψ₂ : R3 → R3 := fun u =>
      BraidClosure.mkR3 (u 0) (u 2 + max 0 (u 1)) (u 2 + max 0 (-u 1))
    let Ψ₂_inv : R3 → R3 := fun v =>
      BraidClosure.mkR3 (v 0) (v 1 - v 2) (min (v 1) (v 2))
    let Ψ₃ : R3 → R3 := fun u =>
      BraidClosure.mkR3
        (u 2 + max 0 (u 0))
        (u 2 + max 0 (-u 0) + max 0 (u 1))
        (u 2 + max 0 (-u 0) + max 0 (-u 1))
    let Ψ₃_inv : R3 → R3 := fun v =>
      BraidClosure.mkR3 (v 0 - min (v 1) (v 2)) (v 1 - v 2) (min (v 0) (min (v 1) (v 2)))
    have hMaxDiff : ∀ r : ℝ, max 0 r - max 0 (-r) = r := by
      intro r
      rcases le_total 0 r with hr | hr
      · rw [max_eq_right hr, max_eq_left (by linarith)]; ring
      · rw [max_eq_left hr, max_eq_right (by linarith)]; ring
    have hMinMax : ∀ r : ℝ, min (max 0 r) (max 0 (-r)) = 0 := by
      intro r
      rcases le_total 0 r with hr | hr
      · rw [max_eq_right hr, max_eq_left (by linarith), min_eq_right hr]
      · rw [max_eq_left hr, max_eq_right (by linarith), min_eq_left (by linarith)]
    have hAddMin : ∀ c x y : ℝ, min (c + x) (c + y) = c + min x y := by
      intro c x y
      rcases le_total x y with hxy | hxy
      · rw [min_eq_left hxy, min_eq_left (by linarith)]
      · rw [min_eq_right hxy, min_eq_right (by linarith)]
    have hGPA_max0_pos : ∀ j : Fin 3, IsGlobalPA (fun u : R3 => max 0 (u j)) :=
      fun j => (hLat.2.2.1 (fun _ => 0) (fun u => u j) (hGPA_const 0) (hGPA_coord j)).2.2.1
    have hGPA_max0_neg : ∀ j : Fin 3, IsGlobalPA (fun u : R3 => max 0 (-u j)) := by
      intro j
      have hneg : IsGlobalPA (fun u : R3 => -u j) := by
        simpa only [neg_one_mul] using hLat.2.1 (-1) (fun u => u j) (hGPA_coord j)
      exact (hLat.2.2.1 (fun _ => 0) (fun u => -u j) (hGPA_const 0) hneg).2.2.1
    have hGPA_Ψ₁ : ∀ j : Fin 3, IsGlobalPA (fun u => Ψ₁ u j) := hGPA_coord
    have hGPA_Ψ₂ : ∀ j : Fin 3, IsGlobalPA (fun u => Ψ₂ u j) := by
      intro j
      fin_cases j
      · exact hGPA_coord 0
      · exact (hLat.2.2.1 _ _ (hGPA_coord 2) (hGPA_max0_pos 1)).1
      · exact (hLat.2.2.1 _ _ (hGPA_coord 2) (hGPA_max0_neg 1)).1
    have hGPA_Ψ₃ : ∀ j : Fin 3, IsGlobalPA (fun u => Ψ₃ u j) := by
      intro j
      have hBase : IsGlobalPA (fun u : R3 => u 2 + max 0 (-u 0)) :=
        (hLat.2.2.1 _ _ (hGPA_coord 2) (hGPA_max0_neg 0)).1
      fin_cases j
      · exact (hLat.2.2.1 _ _ (hGPA_coord 2) (hGPA_max0_pos 0)).1
      · exact (hLat.2.2.1 _ _ hBase (hGPA_max0_pos 1)).1
      · exact (hLat.2.2.1 _ _ hBase (hGPA_max0_neg 1)).1
    have hLeft_Ψ₂ : ∀ u : R3, Ψ₂_inv (Ψ₂ u) = u := by
      intro u; ext i
      fin_cases i
      · rfl
      · change (u 2 + max 0 (u 1)) - (u 2 + max 0 (-u 1)) = u 1
        linarith [hMaxDiff (u 1)]
      · change min (u 2 + max 0 (u 1)) (u 2 + max 0 (-u 1)) = u 2
        rw [hAddMin, hMinMax (u 1), add_zero]
    have hLeft_Ψ₃ : ∀ u : R3, Ψ₃_inv (Ψ₃ u) = u := by
      intro u
      have hmin12 : min (u 2 + max 0 (-u 0) + max 0 (u 1)) (u 2 + max 0 (-u 0) + max 0 (-u 1)) =
          u 2 + max 0 (-u 0) := by
        rw [hAddMin, hMinMax (u 1), add_zero]
      ext i
      fin_cases i
      · change (u 2 + max 0 (u 0)) -
          min (u 2 + max 0 (-u 0) + max 0 (u 1)) (u 2 + max 0 (-u 0) + max 0 (-u 1)) = u 0
        rw [hmin12]
        linarith [hMaxDiff (u 0)]
      · change (u 2 + max 0 (-u 0) + max 0 (u 1)) - (u 2 + max 0 (-u 0) + max 0 (-u 1)) = u 1
        linarith [hMaxDiff (u 1)]
      · change min (u 2 + max 0 (u 0))
          (min (u 2 + max 0 (-u 0) + max 0 (u 1)) (u 2 + max 0 (-u 0) + max 0 (-u 1))) = u 2
        rw [hmin12, hAddMin, hMinMax (u 0), add_zero]
    have hBnd_Ψ₁ : ∀ u ∈ closedCube3 1, ∀ j : Fin 3, |Ψ₁ u j| ≤ 3 :=
      fun u hu j => le_trans (hu j) (by norm_num)
    have hBnd_Ψ₂ : ∀ u ∈ closedCube3 1, ∀ j : Fin 3, |Ψ₂ u j| ≤ 3 := by
      intro u hu j
      have h0 := abs_le.mp (hu 0); have h1 := abs_le.mp (hu 1); have h2 := abs_le.mp (hu 2)
      have hm1p : 0 ≤ max 0 (u 1) ∧ max 0 (u 1) ≤ 1 :=
        ⟨le_max_left _ _, max_le (by norm_num) h1.2⟩
      have hm1n : 0 ≤ max 0 (-u 1) ∧ max 0 (-u 1) ≤ 1 :=
        ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
      fin_cases j
      · change |u 0| ≤ 3; linarith [hu 0]
      · change |u 2 + max 0 (u 1)| ≤ 3; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · change |u 2 + max 0 (-u 1)| ≤ 3; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hBnd_Ψ₃ : ∀ u ∈ closedCube3 1, ∀ j : Fin 3, |Ψ₃ u j| ≤ 3 := by
      intro u hu j
      have h0 := abs_le.mp (hu 0); have h1 := abs_le.mp (hu 1); have h2 := abs_le.mp (hu 2)
      have hm0p : 0 ≤ max 0 (u 0) ∧ max 0 (u 0) ≤ 1 :=
        ⟨le_max_left _ _, max_le (by norm_num) h0.2⟩
      have hm0n : 0 ≤ max 0 (-u 0) ∧ max 0 (-u 0) ≤ 1 :=
        ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
      have hm1p : 0 ≤ max 0 (u 1) ∧ max 0 (u 1) ≤ 1 :=
        ⟨le_max_left _ _, max_le (by norm_num) h1.2⟩
      have hm1n : 0 ≤ max 0 (-u 1) ∧ max 0 (-u 1) ≤ 1 :=
        ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
      fin_cases j
      · change |u 2 + max 0 (u 0)| ≤ 3; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · change |u 2 + max 0 (-u 0) + max 0 (u 1)| ≤ 3; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · change |u 2 + max 0 (-u 0) + max 0 (-u 1)| ≤ 3; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hOrth_Ψ₂ : ∀ u : R3, (0 ≤ Ψ₂ u 1 ∧ 0 ≤ Ψ₂ u 2) ↔ 0 ≤ u 2 := by
      intro u
      have hmin_eq : min (Ψ₂ u 1) (Ψ₂ u 2) = u 2 := by
        change min (u 2 + max 0 (u 1)) (u 2 + max 0 (-u 1)) = u 2
        rw [hAddMin, hMinMax (u 1), add_zero]
      rw [← le_min_iff, hmin_eq]
    have hOrth_Ψ₃ : ∀ u : R3, (0 ≤ Ψ₃ u 0 ∧ 0 ≤ Ψ₃ u 1 ∧ 0 ≤ Ψ₃ u 2) ↔ 0 ≤ u 2 := by
      intro u
      have hmin_eq : min (Ψ₃ u 0) (min (Ψ₃ u 1) (Ψ₃ u 2)) = u 2 := by
        change min (u 2 + max 0 (u 0))
          (min (u 2 + max 0 (-u 0) + max 0 (u 1)) (u 2 + max 0 (-u 0) + max 0 (-u 1))) = u 2
        rw [hAddMin, hMinMax (u 1), add_zero, hAddMin, hMinMax (u 0), add_zero]
      rw [← le_min_iff, ← le_min_iff, hmin_eq]
    have hNotAllFalse : ¬ (act 0 = false ∧ act 1 = false ∧ act 2 = false) := by
      rintro ⟨h0, h1, h2⟩
      apply hx_bdry.2
      intro i
      have hxi := hx_bdry.1 i
      have hnot : ¬ (x_star i = a i ∨ x_star i = b i) := by
        fin_cases i <;> [simpa [act] using h0; simpa [act] using h1; simpa [act] using h2]
      push_neg at hnot
      exact ⟨lt_of_le_of_ne hxi.1 hnot.1.symm, lt_of_le_of_ne hxi.2 hnot.2⟩
    have hSelectModel : ∃ (σ : Equiv.Perm (Fin 3)) (Ψ Ψ_inv : R3 → R3),
        Ψ 0 = 0 ∧
        (∀ u : R3, Ψ_inv (Ψ u) = u) ∧
        (∀ j : Fin 3, IsGlobalPA (fun u => Ψ u j)) ∧
        (∀ u ∈ closedCube3 1, ∀ j : Fin 3, |Ψ u j| ≤ 3) ∧
        (∀ u : R3, (∀ j : Fin 3, act (σ j) = true → 0 ≤ Ψ u j) ↔ 0 ≤ u 2) := by
      cases h0 : act 0 <;> cases h1 : act 1 <;> cases h2 : act 2
      · exfalso; exact hNotAllFalse ⟨h0, h1, h2⟩
      · refine ⟨Equiv.refl _, Ψ₁, Ψ₁_inv, rfl, fun _ => rfl, hGPA_Ψ₁, hBnd_Ψ₁, fun u => ?_⟩
        constructor
        · intro h; exact h 2 h2
        · intro hu2 j hj; fin_cases j <;> simp [h0, h1, h2] at hj; exact hu2
      · refine ⟨Equiv.swap 1 2, Ψ₁, Ψ₁_inv, rfl, fun _ => rfl, hGPA_Ψ₁, hBnd_Ψ₁, fun u => ?_⟩
        constructor
        · intro h; exact h 2 (by simpa using h1)
        · intro hu2 j hj
          fin_cases j <;> dsimp at hj ⊢
          · have : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
            rw [this, h0] at hj; cases hj
          · have : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
            rw [this, h2] at hj; cases hj
          · exact hu2
      · refine ⟨Equiv.refl _, Ψ₂, Ψ₂_inv, ?_, hLeft_Ψ₂, hGPA_Ψ₂, hBnd_Ψ₂, fun u => ?_⟩
        · ext i; fin_cases i <;> simp [Ψ₂, BraidClosure.mkR3]
        · rw [← hOrth_Ψ₂ u]
          constructor
          · intro h; exact ⟨h 1 h1, h 2 h2⟩
          · rintro ⟨hu1, hu2⟩ j hj
            fin_cases j <;> dsimp at hj ⊢
            · simp [h0] at hj
            · exact hu1
            · exact hu2
      · refine ⟨Equiv.swap 0 2, Ψ₁, Ψ₁_inv, rfl, fun _ => rfl, hGPA_Ψ₁, hBnd_Ψ₁, fun u => ?_⟩
        constructor
        · intro h; exact h 2 (by simpa using h0)
        · intro hu2 j hj
          fin_cases j <;> dsimp at hj ⊢
          · have : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
            rw [this, h2] at hj; cases hj
          · have : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
            rw [this, h1] at hj; cases hj
          · exact hu2
      · refine ⟨Equiv.swap 0 1, Ψ₂, Ψ₂_inv, ?_, hLeft_Ψ₂, hGPA_Ψ₂, hBnd_Ψ₂, fun u => ?_⟩
        · ext i; fin_cases i <;> simp [Ψ₂, BraidClosure.mkR3]
        · rw [← hOrth_Ψ₂ u]
          constructor
          · intro h
            have hs1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
            have hs2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
            exact ⟨h 1 (by rw [hs1]; exact h0), h 2 (by rw [hs2]; exact h2)⟩
          · rintro ⟨hu1, hu2⟩ j hj
            fin_cases j <;> dsimp at hj ⊢
            · have : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
              rw [this, h1] at hj; cases hj
            · exact hu1
            · exact hu2
      · refine ⟨Equiv.swap 0 2, Ψ₂, Ψ₂_inv, ?_, hLeft_Ψ₂, hGPA_Ψ₂, hBnd_Ψ₂, fun u => ?_⟩
        · ext i; fin_cases i <;> simp [Ψ₂, BraidClosure.mkR3]
        · rw [← hOrth_Ψ₂ u]
          constructor
          · intro h
            have hs1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
            have hs2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
            exact ⟨h 1 (by rw [hs1]; exact h1), h 2 (by rw [hs2]; exact h0)⟩
          · rintro ⟨hu1, hu2⟩ j hj
            fin_cases j <;> dsimp at hj ⊢
            · have : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
              rw [this, h2] at hj; cases hj
            · exact hu1
            · exact hu2
      · refine ⟨Equiv.refl _, Ψ₃, Ψ₃_inv, ?_, hLeft_Ψ₃, hGPA_Ψ₃, hBnd_Ψ₃, fun u => ?_⟩
        · ext i; fin_cases i <;> simp [Ψ₃, BraidClosure.mkR3]
        · rw [← hOrth_Ψ₃ u]
          constructor
          · intro h; exact ⟨h 0 h0, h 1 h1, h 2 h2⟩
          · rintro ⟨hu0, hu1, hu2⟩ j _
            fin_cases j
            · exact hu0
            · exact hu1
            · exact hu2
    obtain ⟨σ, Ψ, Ψ_inv, hΨ0, hLeft_Ψ, hGPA_Ψ, hBnd_Ψ, hOrth_Ψ⟩ := hSelectModel
    let θ_coord : Fin 3 → R3 → ℝ := fun i u =>
      x_star i + (sgn i * (δ / 3)) * Ψ u (σ.symm i)
    let θ : R3 → R3 := fun u => BraidClosure.mkR3 (θ_coord 0 u) (θ_coord 1 u) (θ_coord 2 u)
    have hθ_apply : ∀ (u : R3) (i : Fin 3), θ u i = θ_coord i u := by
      intro u i; fin_cases i <;> rfl
    have hθ0 : θ 0 = x_star := by
      ext i
      rw [hθ_apply, show θ_coord i 0 = x_star i + (sgn i * (δ / 3)) * Ψ 0 (σ.symm i) from rfl, hΨ0]
      simp
    have hθ_in_Q : ∀ u ∈ closedCube3 1, ∀ i : Fin 3, |θ u i - x_star i| ≤ δ := by
      intro u hu i
      rw [hθ_apply]
      dsimp [θ_coord]
      rw [add_sub_cancel_left, abs_mul, abs_mul, hsgn_abs i, one_mul,
        abs_of_pos (by linarith : 0 < δ / 3)]
      have hb := hBnd_Ψ u hu (σ.symm i)
      nlinarith
    have hθ_in_U : ∀ u ∈ closedCube3 1, θ u ∈ U_dom :=
      fun u hu => hQ_sub_U (θ u) (hθ_in_Q u hu)
    have hθ_in_X : Set.MapsTo θ (closedCube3 1) X_col :=
      fun u hu => interior_subset (hSub_U (hθ_in_U u hu))
    have hInj_θ : Function.Injective θ := by
      intro u₁ u₂ hEq
      have hΨ_eq : Ψ u₁ = Ψ u₂ := by
        ext j
        have hi := congrArg (fun z : R3 => z (σ j)) hEq
        rw [hθ_apply, hθ_apply] at hi
        dsimp [θ_coord] at hi
        rw [σ.symm_apply_apply] at hi
        have hmul_ne : sgn (σ j) * (δ / 3) ≠ 0 := by
          intro hzero
          rcases mul_eq_zero.mp hzero with hs | hd
          · have hsq := hsgn_sq (σ j); rw [hs, zero_mul] at hsq; norm_num at hsq
          · linarith
        exact mul_left_cancel₀ hmul_ne (by linarith)
      calc u₁ = Ψ_inv (Ψ u₁) := (hLeft_Ψ u₁).symm
        _ = Ψ_inv (Ψ u₂) := by rw [hΨ_eq]
        _ = u₂ := hLeft_Ψ u₂
    have hθ_box_iff : ∀ u ∈ closedCube3 1, θ u ∈ closedBox3 a b ↔ 0 ≤ u 2 := by
      intro u hu
      rw [hQ_box_iff (θ u) (hθ_in_Q u hu), ← hOrth_Ψ u]
      constructor
      · intro h j hj
        have hi := h (σ j) hj
        rw [hθ_apply] at hi
        dsimp [θ_coord] at hi
        rw [σ.symm_apply_apply, add_sub_cancel_left] at hi
        have hsimpl : sgn (σ j) * (sgn (σ j) * (δ / 3) * Ψ u j) = (δ / 3) * Ψ u j := by
          calc sgn (σ j) * (sgn (σ j) * (δ / 3) * Ψ u j)
              = (sgn (σ j) * sgn (σ j)) * (δ / 3) * Ψ u j := by ring
            _ = (δ / 3) * Ψ u j := by rw [hsgn_sq (σ j), one_mul]
        rw [hsimpl] at hi
        nlinarith
      · intro h i hi
        have hj : act (σ (σ.symm i)) = true := by rwa [σ.apply_symm_apply]
        have hpos : 0 ≤ Ψ u (σ.symm i) := h (σ.symm i) hj
        rw [hθ_apply]
        dsimp [θ_coord]
        rw [add_sub_cancel_left]
        have hsimpl : sgn i * (sgn i * (δ / 3) * Ψ u (σ.symm i)) = (δ / 3) * Ψ u (σ.symm i) := by
          calc sgn i * (sgn i * (δ / 3) * Ψ u (σ.symm i))
              = (sgn i * sgn i) * (δ / 3) * Ψ u (σ.symm i) := by ring
            _ = (δ / 3) * Ψ u (σ.symm i) := by rw [hsgn_sq i, one_mul]
        rw [hsimpl]
        nlinarith
    have hGPA_θ : ∀ i : Fin 3, IsGlobalPA (θ_coord i) := by
      intro i
      exact (hLat.2.2.1 _ _ (hGPA_const (x_star i))
        (hLat.2.1 (sgn i * (δ / 3)) _ (hGPA_Ψ (σ.symm i)))).1
    have hPA_θ : IsPiecewiseAffineMapOn (closedCube3 1) θ :=
      hLat.2.2.2 (closedCube3 1) [boxPolyCell cNeg1 cPos1]
        (θ_coord 0) (θ_coord 1) (θ_coord 2) hPart_Cube1 (hGPA_θ 0) (hGPA_θ 1) (hGPA_θ 2)
    let φ : R3 → R3 := fun u => F (θ u)
    have hPA_φ : IsPiecewiseAffineMapOn (closedCube3 1) φ :=
      _hTK.1 (closedCube3 1) X_col θ F hPA_θ hθ_in_X hPA_F
    have hInj_φ : Set.InjOn φ (closedCube3 1) := by
      intro u₁ hu₁ u₂ hu₂ hEq
      exact hInj_θ (hInj_F (hθ_in_X hu₁) (hθ_in_X hu₂) hEq)
    obtain ⟨hOpen_int, φ_inv, hPL_φ⟩ := _hPAOpen.1 (closedCube3 1) φ hCompactCube1 hPA_φ hInj_φ
    let U : Set R3 := φ '' closedCube3 1
    have hInt_mem : F x_star ∈ interior U := by
      refine interior_maximal (Set.image_mono interior_subset) hOpen_int ?_
      refine ⟨0, hOpenSubIntCube1 (fun i => by simp), ?_⟩
      dsimp [φ]
      rw [hθ0]
    have hUM_eq : U ∩ M = φ '' {u : R3 | u ∈ closedCube3 1 ∧ 0 ≤ u 2} := by
      ext y
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hyM⟩
        refine ⟨u, ⟨hu, ?_⟩, rfl⟩
        exact (hθ_box_iff u hu).mp ((hLoc_eq (θ u) (hθ_in_U u hu)).mp hyM)
      · rintro ⟨u, ⟨hu, hu2⟩, rfl⟩
        refine ⟨⟨u, hu, rfl⟩, ?_⟩
        exact (hLoc_eq (θ u) (hθ_in_U u hu)).mpr ((hθ_box_iff u hu).mpr hu2)
    exact ⟨U, φ, φ_inv, hInt_mem, hPL_φ, hUM_eq⟩

  
  
  
  have hPillar2 : ∀ (W_core : Set R3) (f : R3 → ℝ) (a_minus b_minus a_plus b_plus : ℝ),
      IsCompact W_core →
      IsGlobalPA f →
      a_minus < b_minus →
      a_plus < b_plus →
      ∃ t_minus t_plus : ℝ,
        t_minus ∈ Set.Ioo a_minus b_minus ∧
        t_plus ∈ Set.Ioo a_plus b_plus ∧
        (∀ (M : Set R3) (z₀ : R3) (r_ball : ℝ),
          z₀ ∈ W_core → 0 < r_ball →
          ((f z₀ = t_plus ∧ (∀ q ∈ Metric.ball z₀ r_ball, q ∈ M ↔ f q ≤ t_plus)) ∨
           (f z₀ = t_minus ∧ (∀ q ∈ Metric.ball z₀ r_ball, q ∈ M ↔ t_minus ≤ f q))) →
          ∃ (U : Set R3) (φ φ_inv : R3 → R3),
            z₀ ∈ interior U ∧
            IsPLHomeoOn (closedCube3 1) U φ φ_inv ∧
            U ∩ M = φ '' {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}) := by
    clear η hη h_tilde h_tilde_inv hLeft_ht m hm B_m B_m1 cells_Bm cells_Bm1 cells_Wm
      α_m α_m_inv α_m1 α_m1_inv β_sh β_sh_inv Pi_m cj hCut_m hCut_m1 hShell hcj
    intro W_core f a_minus b_minus a_plus b_plus hComp_W hGPA_f hLt_m hLt_p
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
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
    have hGPA_const : ∀ c : ℝ, IsGlobalPA (fun _ => c) := by
      intro c
      simpa only [inner_zero_left, zero_add] using hLat.1 0 c
    have hGPA_coord : ∀ j : Fin 3, IsGlobalPA (fun x => x j) := by
      intro j
      let ej : R3 := WithLp.toLp 2 (fun k : Fin 3 => if k = j then 1 else 0)
      have hEq : (fun x : R3 => inner ℝ ej x + 0) = (fun x : R3 => x j) := by
        funext x
        rw [add_zero, PiLp.inner_apply, Fin.sum_univ_three]
        fin_cases j <;> simp [ej]
      rw [← hEq]
      exact hLat.1 ej 0
    have hPart_Cube : ∀ R : ℝ, 0 < R →
        IsCompact (closedCube3 R) ∧
        IsPolyCellPartition (closedCube3 R)
          [boxPolyCell (BraidClosure.mkR3 (-R) (-R) (-R)) (BraidClosure.mkR3 R R R)] := by
      intro R hR
      have hClosed : IsClosed (closedCube3 R) := by
        have hEq : closedCube3 R = ⋂ i : Fin 3, {x : R3 | |x i| ≤ R} := by ext x; simp [closedCube3]
        rw [hEq]
        exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
      have hComp : IsCompact (closedCube3 R) := by
        refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * R)) hClosed ?_
        intro x hx
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hNorm_le_two_sup x R (le_of_lt hR) hx
      have hOpen : IsOpen (openCube3 R) := by
        have hEq : openCube3 R = ⋂ i : Fin 3, {x : R3 | |x i| < R} := by ext x; simp [openCube3]
        rw [hEq]
        exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
      have hOpenSubInt : openCube3 R ⊆ interior (closedCube3 R) :=
        interior_maximal (fun x hx i => le_of_lt (hx i)) hOpen
      let negR := BraidClosure.mkR3 (-R) (-R) (-R)
      let posR := BraidClosure.mkR3 R R R
      have hCellEq : polyCellSet (boxPolyCell negR posR) = closedCube3 R := by
        ext x
        simp only [polyCellSet, boxPolyCell, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, closedCube3, Set.mem_ofPred_eq]
        have hInner : ∀ (c₀ c₁ c₂ : ℝ),
            inner ℝ (BraidClosure.mkR3 c₀ c₁ c₂) x = c₀ * x 0 + c₁ * x 1 + c₂ * x 2 := by
          intro c₀ c₁ c₂
          rw [PiLp.inner_apply, Fin.sum_univ_three]
          change x 0 * c₀ + x 1 * c₁ + x 2 * c₂ = c₀ * x 0 + c₁ * x 1 + c₂ * x 2
          ring
        simp only [hInner]
        dsimp only [negR, posR, BraidClosure.mkR3]
        norm_num
        constructor
        · rintro ⟨h0b, h0a, h1b, h1a, h2b, h2a⟩ i
          fin_cases i <;> (dsimp; exact abs_le.mpr ⟨by linarith, by linarith⟩)
        · intro h
          have h0 := abs_le.mp (h 0); have h1 := abs_le.mp (h 1); have h2 := abs_le.mp (h 2)
          exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      refine ⟨hComp, ?_, ?_, ?_⟩
      · intro H hH
        simp only [List.mem_singleton] at hH
        rw [hH, hCellEq]
        exact ⟨0, hOpenSubInt (fun i => by simp [hR])⟩
      · intro i j hij
        have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
        have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt
        exact absurd (Fin.ext (hi.trans hj.symm)) hij
      · dsimp only [negR, posR] at hCellEq
        ext x; simp [hCellEq]
    have hEncl_W : ∃ R_box : ℝ, 2 ≤ R_box ∧ W_core ⊆ openCube3 (R_box - 1) := by
      by_cases hW_ne : W_core.Nonempty
      · obtain ⟨z_max, _, hz_max⟩ := hComp_W.exists_isMaxOn hW_ne continuous_norm.continuousOn
        have hz_max' : ∀ z ∈ W_core, ‖z‖ ≤ ‖z_max‖ := isMaxOn_iff.mp hz_max
        refine ⟨‖z_max‖ + 2, by linarith [norm_nonneg z_max], fun z hz i => ?_⟩
        have h1 := hCoord_le_norm z i
        have h2 := hz_max' z hz
        linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hW_ne
        exact ⟨2, le_rfl, by rw [hW_ne]; exact Set.empty_subset _⟩
    obtain ⟨R_box, hR_box_ge2, hW_sub_open⟩ := hEncl_W
    have hR_box_pos : 0 < R_box := by linarith
    obtain ⟨hCont_f, cells_f, hPart_f, hAff_f⟩ := hGPA_f
    let filtPlanes : List (R3 × ℝ) :=
      (cells_f.flatMap id).filter (fun p => decide (p.1 ≠ 0))
    let planes : List (R3 × ℝ) := filtPlanes ++ arrGridPlanes R_box 1
    have hAxisNeZero : ∀ j : Fin 3, arrAxisVec j ≠ 0 := by
      intro j hzero
      have hj := congrArg (fun v : R3 => v j) hzero
      fin_cases j <;> simp [arrAxisVec, BraidClosure.mkR3] at hj
    have hHasGrid : HasCubeGridPlanes planes R_box 1 := by
      refine ⟨hR_box_pos, le_rfl, ?_, fun p hp => List.mem_append_right _ hp⟩
      intro p hp
      rcases List.mem_append.mp hp with hfilt | hgrid
      · exact of_decide_eq_true (List.mem_filter.mp hfilt).2
      · simp only [arrGridPlanes, List.mem_flatMap, List.mem_map] at hgrid
        rcases hgrid with ⟨j, _, _, _, hEq⟩
        rw [← hEq]
        exact hAxisNeZero j
    have hSpec := hArr planes R_box 1 hHasGrid
    obtain ⟨_hLe_refl, _hLe_trans, _hLe_antisymm, hPt_mem, hClosed_iff, hSub_iff,
      _hRank_comp, _hRank_lt, hBall_le, hVerts_bary, _⟩ := hSpec
    have hFaceAff : ∀ σ ∈ arrRealizable planes R_box,
        ∃ (w : R3) (c : ℝ), ∀ y ∈ arrClosedFace planes R_box σ, f y = inner ℝ w y + c := by
      intro σ hσ
      have hNe : (arrRelInt planes R_box σ).Nonempty := (Finset.mem_filter.mp hσ).2
      obtain ⟨x_σ, hx_cube, hx_sign⟩ := hNe
      have hx_univ : x_σ ∈ {x : R3 | ∃ H ∈ cells_f, x ∈ polyCellSet H} := by
        rw [← hPart_f.2.2]; exact Set.mem_univ x_σ
      rcases hx_univ with ⟨H, hH_mem, hx_H⟩
      obtain ⟨w_H, c_H, hEq_H⟩ := hAff_f H hH_mem
      refine ⟨w_H, c_H, fun y hy => hEq_H y (fun p hp => ?_)⟩
      by_cases hp0 : p.1 = 0
      · rw [hp0, inner_zero_left]
        have h0 := hx_H p hp
        rwa [hp0, inner_zero_left] at h0
      · have hp_in_planes : p ∈ planes := by
          refine List.mem_append_left _ (List.mem_filter.mpr ⟨?_, decide_eq_true hp0⟩)
          exact List.mem_flatMap.mpr ⟨H, hH_mem, hp⟩
        rcases List.mem_iff_getElem.mp hp_in_planes with ⟨idx, hidx, hp_eq⟩
        let i_p : Fin planes.length := ⟨idx, hidx⟩
        have hx_le : inner ℝ p.1 x_σ ≤ p.2 := hx_H p hp
        have hσ_ne2 : σ i_p ≠ 2 := by
          rw [← hx_sign]
          dsimp [arrPtSign]
          have hp_i : planes[i_p.val]'i_p.isLt = p := hp_eq
          rw [hp_i]
          split_ifs with hlt heq
          · decide
          · decide
          · exfalso; exact heq (le_antisymm hx_le (not_lt.mp hlt))
        have hy_i := (hy.2 i_p).1 hσ_ne2
        simpa only [i_p, hp_eq] using hy_i
    let V_crit : Finset ℝ :=
      (arrRealizable planes R_box).image (fun ν => f (arrBary planes R_box ν))
    obtain ⟨t_minus, ht_minus, ht_m_not_crit⟩ :=
      (Set.Ioo_infinite hLt_m).exists_notMem_finset V_crit
    obtain ⟨t_plus, ht_plus, ht_p_not_crit⟩ :=
      (Set.Ioo_infinite hLt_p).exists_notMem_finset V_crit
    refine ⟨t_minus, t_plus, ht_minus, ht_plus, ?_⟩
    intro M z₀ r_ball hz₀_W hr_ball hWall
    have hz₀_open_m1 : z₀ ∈ openCube3 (R_box - 1) := hW_sub_open hz₀_W
    have hBall1_in_cube : Metric.ball z₀ 1 ⊆ closedCube3 R_box := by
      intro q hq j
      rw [Metric.mem_ball, dist_eq_norm] at hq
      have h1 : |q j - z₀ j| ≤ ‖q - z₀‖ := hCoord_le_norm (q - z₀) j
      have h2 : |z₀ j| < R_box - 1 := hz₀_open_m1 j
      exact abs_le.mpr ⟨by linarith [(abs_le.mp h1).1, (abs_lt.mp h2).1],
        by linarith [(abs_le.mp h1).2, (abs_lt.mp h2).2]⟩
    have hz₀_cube : z₀ ∈ closedCube3 R_box :=
      hBall1_in_cube (Metric.mem_ball_self zero_lt_one)
    have hfz₀_not_crit : f z₀ ∉ V_crit := by
      rcases hWall with ⟨hf_eq, _⟩ | ⟨hf_eq, _⟩
      · rw [hf_eq]; exact ht_p_not_crit
      · rw [hf_eq]; exact ht_m_not_crit
    let τ₀ : ArrSign planes.length := arrPtSign planes z₀
    obtain ⟨hτ₀_real, hz₀_rel⟩ := hPt_mem z₀ hz₀_cube
    have hz₀_closed : z₀ ∈ arrClosedFace planes R_box τ₀ :=
      (hClosed_iff τ₀ hτ₀_real z₀ hz₀_cube).mpr (_hLe_refl τ₀)
    obtain ⟨hV0_ne, _, _, _⟩ := hVerts_bary τ₀ hτ₀_real
    obtain ⟨ν, hν_mem⟩ := hV0_ne
    have hν_unfold : ν ∈ arrRealizable planes R_box ∧ (arrRank planes ν = 0 ∧ arrSignLe ν τ₀) :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hν_mem
    have hν_real : ν ∈ arrRealizable planes R_box := hν_unfold.1
    have hν_le_τ₀ : arrSignLe ν τ₀ := hν_unfold.2.2
    let b_ν : R3 := arrBary planes R_box ν
    have hb_rel : b_ν ∈ arrRelInt planes R_box ν := (hVerts_bary ν hν_real).2.2.1
    have hb_closed_ν : b_ν ∈ arrClosedFace planes R_box ν :=
      (hClosed_iff ν hν_real b_ν hb_rel.1).mpr (by rw [hb_rel.2]; exact _hLe_refl ν)
    have hb_closed_τ₀ : b_ν ∈ arrClosedFace planes R_box τ₀ :=
      ((hSub_iff ν hν_real τ₀ hτ₀_real).mpr hν_le_τ₀) hb_closed_ν
    let v_star : R3 := z₀ - b_ν
    have hv_dir : v_star ∈ arrDirSubmod planes τ₀ := by
      intro i hi
      have hz_i := hz₀_closed.2 i
      have hb_i := hb_closed_τ₀.2 i
      have h12 : (1 : Fin 3) ≠ 2 := by decide
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      rw [hi] at hz_i hb_i
      have hzq : inner ℝ (planes[i.val]'i.isLt).1 z₀ = (planes[i.val]'i.isLt).2 :=
        le_antisymm (hz_i.1 h12) (hz_i.2 h10)
      have hbq : inner ℝ (planes[i.val]'i.isLt).1 b_ν = (planes[i.val]'i.isLt).2 :=
        le_antisymm (hb_i.1 h12) (hb_i.2 h10)
      dsimp [v_star]
      rw [inner_sub_right, hzq, hbq, sub_self]
    let κ : ℝ := f z₀ - f b_ν
    have hκ_ne : κ ≠ 0 := by
      intro hzero
      have hfb_crit : f b_ν ∈ V_crit := Finset.mem_image_of_mem _ hν_real
      have hfeq : f z₀ = f b_ν := sub_eq_zero.mp hzero
      exact hfz₀_not_crit (hfeq ▸ hfb_crit)
    let u₀ : R3 := κ⁻¹ • v_star
    have hu₀_dir : u₀ ∈ arrDirSubmod planes τ₀ := Submodule.smul_mem _ κ⁻¹ hv_dir
    have hu₀_ne : u₀ ≠ 0 := by
      intro hzero
      have hv0 : v_star = 0 := (smul_eq_zero.mp hzero).resolve_left (inv_ne_zero hκ_ne)
      have hz_eq_b : z₀ = b_ν := sub_eq_zero.mp hv0
      exact hκ_ne (by dsimp [κ]; rw [hz_eq_b, sub_self])
    obtain ⟨ε₀, hε₀_pos, hε₀_le, _⟩ := hBall_le τ₀ hτ₀_real z₀ hz₀_rel
    let r_dir : ℝ := min ε₀ 1 / 2
    have hr_dir_pos : 0 < r_dir := half_pos (lt_min hε₀_pos zero_lt_one)
    have hConstSlope_f : ∀ y ∈ Metric.ball z₀ r_dir, ∀ s : ℝ,
        ‖s • u₀‖ < r_dir → f (y + s • u₀) = f y + s := by
      intro y hy s hs
      have hr_le_ε : 2 * r_dir ≤ ε₀ := by
        dsimp [r_dir]; linarith [min_le_left ε₀ 1]
      have hr_le_1 : 2 * r_dir ≤ 1 := by
        dsimp [r_dir]; linarith [min_le_right ε₀ 1]
      have hy_norm : ‖y - z₀‖ < r_dir := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hys_norm : ‖(y + s • u₀) - z₀‖ < 2 * r_dir := by
        calc ‖(y + s • u₀) - z₀‖ = ‖(y - z₀) + s • u₀‖ := by congr 1; abel
          _ ≤ ‖y - z₀‖ + ‖s • u₀‖ := norm_add_le _ _
          _ < r_dir + r_dir := add_lt_add hy_norm hs
          _ = 2 * r_dir := by ring
      have hy_in : y ∈ Metric.ball z₀ ε₀ ∩ closedCube3 R_box := by
        refine ⟨?_, hBall1_in_cube ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm]; linarith
        · rw [Metric.mem_ball, dist_eq_norm]; linarith
      have hys_in : y + s • u₀ ∈ Metric.ball z₀ ε₀ ∩ closedCube3 R_box := by
        refine ⟨?_, hBall1_in_cube ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm]; linarith
        · rw [Metric.mem_ball, dist_eq_norm]; linarith
      have hle_y : arrSignLe τ₀ (arrPtSign planes y) := hε₀_le y hy_in
      have hle_ys : arrSignLe τ₀ (arrPtSign planes (y + s • u₀)) := hε₀_le _ hys_in
      have hSign_eq : arrPtSign planes (y + s • u₀) = arrPtSign planes y := by
        ext i
        by_cases hi1 : τ₀ i = 1
        · have hperp : inner ℝ (planes[i.val]'i.isLt).1 u₀ = 0 := hu₀_dir i hi1
          have hinner_eq : inner ℝ (planes[i.val]'i.isLt).1 (y + s • u₀) =
              inner ℝ (planes[i.val]'i.isLt).1 y := by
            rw [inner_add_right, inner_smul_right, hperp, mul_zero, add_zero]
          dsimp [arrPtSign]
          rw [hinner_eq]
        · have h1 : τ₀ i = arrPtSign planes y i := (hle_y i).resolve_right hi1
          have h2 : τ₀ i = arrPtSign planes (y + s • u₀) i := (hle_ys i).resolve_right hi1
          rw [← h2, h1]
      let σ : ArrSign planes.length := arrPtSign planes y
      have hσ_real : σ ∈ arrRealizable planes R_box := (hPt_mem y hy_in.2).1
      have hy_closed : y ∈ arrClosedFace planes R_box σ :=
        (hClosed_iff σ hσ_real y hy_in.2).mpr (_hLe_refl σ)
      have hys_closed : y + s • u₀ ∈ arrClosedFace planes R_box σ :=
        (hClosed_iff σ hσ_real (y + s • u₀) hys_in.2).mpr (by rw [hSign_eq]; exact _hLe_refl σ)
      have hFace_sub : arrClosedFace planes R_box τ₀ ⊆ arrClosedFace planes R_box σ :=
        (hSub_iff τ₀ hτ₀_real σ hσ_real).mpr hle_y
      obtain ⟨w_σ, c_σ, hAff_σ⟩ := hFaceAff σ hσ_real
      have hfz := hAff_σ z₀ (hFace_sub hz₀_closed)
      have hfb := hAff_σ b_ν (hFace_sub hb_closed_τ₀)
      have hwv : inner ℝ w_σ v_star = κ := by
        dsimp [v_star, κ]
        rw [inner_sub_right, hfz, hfb]
        ring
      have hwu : inner ℝ w_σ u₀ = 1 := by
        dsimp [u₀]
        rw [inner_smul_right, hwv, inv_mul_cancel₀ hκ_ne]
      rw [hAff_σ (y + s • u₀) hys_closed, hAff_σ y hy_closed,
        inner_add_right, inner_smul_right, hwu, mul_one]
      ring
    have hUnified : ∃ (h : R3 → ℝ) (d₀ : R3),
        IsGlobalPA h ∧
        h z₀ = 0 ∧
        d₀ ≠ 0 ∧
        (∀ q ∈ Metric.ball z₀ r_ball, q ∈ M ↔ 0 ≤ h q) ∧
        (∀ y ∈ Metric.ball z₀ r_dir, ∀ s : ℝ, ‖s • d₀‖ < r_dir → h (y + s • d₀) = h y + s) := by
      rcases hWall with ⟨hf_eq, hM_iff⟩ | ⟨hf_eq, hM_iff⟩
      · refine ⟨fun q => t_plus - f q, -u₀,
          (hLat.2.2.1 _ _ (hGPA_const t_plus) ⟨hCont_f, cells_f, hPart_f, hAff_f⟩).2.1,
          by dsimp; rw [hf_eq, sub_self],
          neg_ne_zero.mpr hu₀_ne,
          fun q hq => by rw [hM_iff q hq]; exact ⟨fun h => by linarith, fun h => by linarith⟩,
          fun y hy s hs => ?_⟩
        have hs' : ‖(-s) • u₀‖ < r_dir := by simpa [neg_smul, smul_neg] using hs
        have hEq : y + s • (-u₀) = y + (-s) • u₀ := by rw [smul_neg, neg_smul]
        dsimp
        rw [hEq, hConstSlope_f y hy (-s) hs']
        ring
      · refine ⟨fun q => f q - t_minus, u₀,
          (hLat.2.2.1 _ _ ⟨hCont_f, cells_f, hPart_f, hAff_f⟩ (hGPA_const t_minus)).2.1,
          by dsimp; rw [hf_eq, sub_self],
          hu₀_ne,
          fun q hq => by rw [hM_iff q hq]; exact ⟨fun h => by linarith, fun h => by linarith⟩,
          fun y hy s hs => ?_⟩
        dsimp
        rw [hConstSlope_f y hy s hs]
        ring
    obtain ⟨h, d₀, hGPA_h, h_z0, hd₀_ne, hM_h_iff, hSlope_h⟩ := hUnified
    have hex_j0 : ∃ j₀ : Fin 3, d₀ j₀ ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hd₀_ne
      ext j; exact hall j
    obtain ⟨j₀, hj₀_ne⟩ := hex_j0
    let v₁ : R3 :=
      if j₀ = 0 then BraidClosure.mkR3 0 1 0 else BraidClosure.mkR3 1 0 0
    let v₂ : R3 :=
      if j₀ = 2 then BraidClosure.mkR3 0 1 0 else BraidClosure.mkR3 0 0 1
    let r₀ : ℝ := min r_ball r_dir / 2
    have hr₀_pos : 0 < r₀ := half_pos (lt_min hr_ball hr_dir_pos)
    have hr₀_le_ball : 2 * r₀ ≤ r_ball := by dsimp [r₀]; linarith [min_le_left r_ball r_dir]
    have hr₀_le_dir : r₀ ≤ r_dir := by dsimp [r₀]; linarith [min_le_right r_ball r_dir, hr_dir_pos]
    have hContAt_h : ContinuousAt h z₀ := hGPA_h.1.continuousAt
    have hBound_pos : 0 < r₀ / (2 * (‖d₀‖ + 1)) :=
      div_pos hr₀_pos (by linarith [norm_nonneg d₀])
    obtain ⟨η_h, hη_h_pos, hη_h_ball⟩ :=
      Metric.continuousAt_iff.mp hContAt_h (r₀ / (2 * (‖d₀‖ + 1))) hBound_pos
    let δ : ℝ := min (min r₀ η_h / (2 * (‖v₁‖ + ‖v₂‖ + 1))) (r₀ / (2 * (‖d₀‖ + 1)))
    have hδ_pos : 0 < δ :=
      lt_min
        (div_pos (lt_min hr₀_pos hη_h_pos) (by linarith [norm_nonneg v₁, norm_nonneg v₂]))
        hBound_pos
    let g : R3 → R3 := fun x => z₀ + (δ * x 0) • v₁ + (δ * x 1) • v₂
    let φ : R3 → R3 := fun x => g x + (-h (g x) + δ * x 2) • d₀
    have hφ0 : φ 0 = z₀ := by
      dsimp [φ, g]
      simp [h_z0]
    have hg_close : ∀ x ∈ closedCube3 1,
        ‖g x - z₀‖ < min r₀ η_h ∧ |h (g x)| < r₀ / (2 * (‖d₀‖ + 1)) := by
      intro x hx
      have hdiff : g x - z₀ = (δ * x 0) • v₁ + (δ * x 1) • v₂ := by dsimp [g]; abel
      have h0_le : |δ * x 0| ≤ δ := by
        rw [abs_mul, abs_of_pos hδ_pos]; nlinarith [hx 0]
      have h1_le : |δ * x 1| ≤ δ := by
        rw [abs_mul, abs_of_pos hδ_pos]; nlinarith [hx 1]
      have hnorm_le : ‖g x - z₀‖ ≤ δ * (‖v₁‖ + ‖v₂‖) := by
        rw [hdiff]
        calc ‖(δ * x 0) • v₁ + (δ * x 1) • v₂‖
            ≤ ‖(δ * x 0) • v₁‖ + ‖(δ * x 1) • v₂‖ := norm_add_le _ _
          _ = |δ * x 0| * ‖v₁‖ + |δ * x 1| * ‖v₂‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ δ * ‖v₁‖ + δ * ‖v₂‖ :=
              add_le_add (mul_le_mul_of_nonneg_right h0_le (norm_nonneg _))
                (mul_le_mul_of_nonneg_right h1_le (norm_nonneg _))
          _ = δ * (‖v₁‖ + ‖v₂‖) := by ring
      have hδ_le1 : δ ≤ min r₀ η_h / (2 * (‖v₁‖ + ‖v₂‖ + 1)) := min_le_left _ _
      have hdenom_pos : 0 < 2 * (‖v₁‖ + ‖v₂‖ + 1) := by linarith [norm_nonneg v₁, norm_nonneg v₂]
      have hlt_min : ‖g x - z₀‖ < min r₀ η_h := by
        have hmul : δ * (2 * (‖v₁‖ + ‖v₂‖ + 1)) ≤ min r₀ η_h :=
          (le_div_iff₀ hdenom_pos).mp hδ_le1
        nlinarith [norm_nonneg v₁, norm_nonneg v₂, hδ_pos]
      refine ⟨hlt_min, ?_⟩
      have hdist_η : dist (g x) z₀ < η_h := by
        rw [dist_eq_norm]; exact lt_of_lt_of_le hlt_min (min_le_right _ _)
      have hh_lt := hη_h_ball hdist_η
      simpa [Real.dist_eq, h_z0] using hh_lt
    have hφ_props : ∀ x ∈ closedCube3 1,
        φ x ∈ Metric.ball z₀ r_ball ∧ h (φ x) = δ * x 2 ∧ (φ x ∈ M ↔ 0 ≤ x 2) := by
      intro x hx
      obtain ⟨hg_min, hhg_lt⟩ := hg_close x hx
      have hg_r0 : ‖g x - z₀‖ < r₀ := lt_of_lt_of_le hg_min (min_le_left _ _)
      have hg_dir : g x ∈ Metric.ball z₀ r_dir := by
        rw [Metric.mem_ball, dist_eq_norm]; linarith
      have hδ_le2 : δ ≤ r₀ / (2 * (‖d₀‖ + 1)) := min_le_right _ _
      have hx2_le : |δ * x 2| ≤ δ := by
        rw [abs_mul, abs_of_pos hδ_pos]; nlinarith [hx 2]
      have hcoef_le : |-h (g x) + δ * x 2| ≤ |h (g x)| + δ := by
        calc |-h (g x) + δ * x 2| ≤ |-h (g x)| + |δ * x 2| := abs_add_le _ _
          _ = |h (g x)| + |δ * x 2| := by rw [abs_neg]
          _ ≤ |h (g x)| + δ := by linarith
      have hdenom_d : 0 < 2 * (‖d₀‖ + 1) := by linarith [norm_nonneg d₀]
      have hmul_d : δ * (2 * (‖d₀‖ + 1)) ≤ r₀ := (le_div_iff₀ hdenom_d).mp hδ_le2
      have hmul_hg : |h (g x)| * (2 * (‖d₀‖ + 1)) < r₀ := (lt_div_iff₀ hdenom_d).mp hhg_lt
      have hsmul_lt_r0 : ‖(-h (g x) + δ * x 2) • d₀‖ < r₀ := by
        rw [norm_smul, Real.norm_eq_abs]
        have h1 : |-h (g x) + δ * x 2| * ‖d₀‖ ≤ (|h (g x)| + δ) * ‖d₀‖ :=
          mul_le_mul_of_nonneg_right hcoef_le (norm_nonneg d₀)
        nlinarith [norm_nonneg d₀, abs_nonneg (h (g x)), hδ_pos]
      have hφ_ball : φ x ∈ Metric.ball z₀ r_ball := by
        rw [Metric.mem_ball, dist_eq_norm]
        have htri : ‖φ x - z₀‖ ≤ ‖g x - z₀‖ + ‖(-h (g x) + δ * x 2) • d₀‖ := by
          calc ‖φ x - z₀‖ = ‖(g x - z₀) + (-h (g x) + δ * x 2) • d₀‖ := by
                dsimp [φ]; congr 1; abel
            _ ≤ ‖g x - z₀‖ + ‖(-h (g x) + δ * x 2) • d₀‖ := norm_add_le _ _
        linarith
      have hh_φ : h (φ x) = δ * x 2 := by
        dsimp [φ]
        rw [hSlope_h (g x) hg_dir (-h (g x) + δ * x 2) (lt_of_lt_of_le hsmul_lt_r0 hr₀_le_dir)]
        ring
      refine ⟨hφ_ball, hh_φ, ?_⟩
      rw [hM_h_iff (φ x) hφ_ball, hh_φ]
      exact ⟨fun h0 => by nlinarith, fun h0 => by nlinarith⟩
    have hInj_φ : Set.InjOn φ (closedCube3 1) := by
      intro x₁ hx₁ x₂ hx₂ hEq
      have hh1 := (hφ_props x₁ hx₁).2.1
      have hh2 := (hφ_props x₂ hx₂).2.1
      have hx2_eq : x₁ 2 = x₂ 2 := by
        have heqh : δ * x₁ 2 = δ * x₂ 2 := by rw [← hh1, hEq, hh2]
        exact mul_left_cancel₀ (ne_of_gt hδ_pos) heqh
      let s₁ : ℝ := -h (g x₁) + δ * x₁ 2
      let s₂ : ℝ := -h (g x₂) + δ * x₂ 2
      have hcoord_eq : ∀ k : Fin 3,
          (δ * x₁ 0) * v₁ k + (δ * x₁ 1) * v₂ k + s₁ * d₀ k =
          (δ * x₂ 0) * v₁ k + (δ * x₂ 1) * v₂ k + s₂ * d₀ k := by
        intro k
        have hk := congrArg (fun q : R3 => q k) hEq
        change (z₀ k + (δ * x₁ 0) * v₁ k + (δ * x₁ 1) * v₂ k) + s₁ * d₀ k =
          (z₀ k + (δ * x₂ 0) * v₁ k + (δ * x₂ 1) * v₂ k) + s₂ * d₀ k at hk
        linarith
      have hv_j0 : v₁ j₀ = 0 ∧ v₂ j₀ = 0 := by
        fin_cases j₀ <;> simp [v₁, v₂, BraidClosure.mkR3]
      have hs_eq : s₁ = s₂ := by
        have hj : s₁ * d₀ j₀ = s₂ * d₀ j₀ := by
          have h := hcoord_eq j₀
          rw [hv_j0.1, hv_j0.2] at h
          linarith
        exact mul_right_cancel₀ hj₀_ne hj
      have hx01_eq : x₁ 0 = x₂ 0 ∧ x₁ 1 = x₂ 1 := by
        fin_cases j₀
        · have hc1 := hcoord_eq 1; have hc2 := hcoord_eq 2
          rw [hs_eq] at hc1 hc2
          simp [v₁, v₂, BraidClosure.mkR3] at hc1 hc2
          exact ⟨hc1.resolve_right (ne_of_gt hδ_pos), hc2.resolve_right (ne_of_gt hδ_pos)⟩
        · have hc0 := hcoord_eq 0; have hc2 := hcoord_eq 2
          rw [hs_eq] at hc0 hc2
          simp [v₁, v₂, BraidClosure.mkR3] at hc0 hc2
          exact ⟨hc0.resolve_right (ne_of_gt hδ_pos), hc2.resolve_right (ne_of_gt hδ_pos)⟩
        · have hc0 := hcoord_eq 0; have hc1 := hcoord_eq 1
          rw [hs_eq] at hc0 hc1
          simp [v₁, v₂, BraidClosure.mkR3] at hc0 hc1
          exact ⟨hc0.resolve_right (ne_of_gt hδ_pos), hc1.resolve_right (ne_of_gt hδ_pos)⟩
      ext i
      fin_cases i
      · exact hx01_eq.1
      · exact hx01_eq.2
      · exact hx2_eq
    obtain ⟨hComp_Cube1, hPart_Cube1⟩ := hPart_Cube 1 zero_lt_one
    let R_g : ℝ := ‖z₀‖ + r₀ + 1
    have hRg_pos : 0 < R_g := by dsimp [R_g]; linarith [norm_nonneg z₀, hr₀_pos]
    obtain ⟨_, hPart_CubeRg⟩ := hPart_Cube R_g hRg_pos
    have hg_maps : Set.MapsTo g (closedCube3 1) (closedCube3 R_g) := by
      intro x hx i
      have hg_r0 : ‖g x - z₀‖ < r₀ := lt_of_lt_of_le (hg_close x hx).1 (min_le_left _ _)
      have hnorm_gx : ‖g x‖ ≤ ‖z₀‖ + r₀ := by
        calc ‖g x‖ = ‖z₀ + (g x - z₀)‖ := by congr 1; abel
          _ ≤ ‖z₀‖ + ‖g x - z₀‖ := norm_add_le _ _
          _ ≤ ‖z₀‖ + r₀ := by linarith
      have hc := hCoord_le_norm (g x) i
      dsimp [R_g]; linarith
    have hPA_g : IsPiecewiseAffineMapOn (closedCube3 1) g := by
      have hg_eq : g = fun x =>
          BraidClosure.mkR3 (z₀ 0 + (δ * v₁ 0) * x 0 + (δ * v₂ 0) * x 1)
            (z₀ 1 + (δ * v₁ 1) * x 0 + (δ * v₂ 1) * x 1)
            (z₀ 2 + (δ * v₁ 2) * x 0 + (δ * v₂ 2) * x 1) := by
        funext x; ext i
        fin_cases i <;>
          (change z₀ _ + (δ * x 0) * v₁ _ + (δ * x 1) * v₂ _ = _; simp [BraidClosure.mkR3]; ring)
      rw [hg_eq]
      have hCoordG : ∀ i : Fin 3,
          IsGlobalPA (fun x : R3 => z₀ i + (δ * v₁ i) * x 0 + (δ * v₂ i) * x 1) := fun i =>
        (hLat.2.2.1 _ _
          ((hLat.2.2.1 _ _ (hGPA_const (z₀ i)) (hLat.2.1 (δ * v₁ i) _ (hGPA_coord 0))).1)
          (hLat.2.1 (δ * v₂ i) _ (hGPA_coord 1))).1
      exact hLat.2.2.2 _ _ _ _ _ hPart_Cube1 (hCoordG 0) (hCoordG 1) (hCoordG 2)
    let G₂ : R3 → R3 := fun y => (-h y) • d₀
    have hPA_G2 : IsPiecewiseAffineMapOn (closedCube3 R_g) G₂ := by
      have hG2_eq : G₂ = fun y =>
          BraidClosure.mkR3 ((-d₀ 0) * h y) ((-d₀ 1) * h y) ((-d₀ 2) * h y) := by
        funext y; ext i
        fin_cases i <;> (change (-h y) * d₀ _ = _; simp [BraidClosure.mkR3]; ring)
      rw [hG2_eq]
      exact hLat.2.2.2 _ _ _ _ _ hPart_CubeRg
        (hLat.2.1 (-d₀ 0) h hGPA_h) (hLat.2.1 (-d₀ 1) h hGPA_h) (hLat.2.1 (-d₀ 2) h hGPA_h)
    have hPA_comp : IsPiecewiseAffineMapOn (closedCube3 1) (fun x => G₂ (g x)) :=
      _hTK.1 (closedCube3 1) (closedCube3 R_g) g G₂ hPA_g hg_maps hPA_G2
    obtain ⟨hCont_comp, cells_c, hPart_c, hAff_c⟩ := hPA_comp
    let L₀_lin : R3 →ₗ[ℝ] R3 := {
      toFun := fun x => (δ * x 0) • v₁ + (δ * x 1) • v₂ + (δ * x 2) • d₀
      map_add' := fun x y => by
        change (δ * (x 0 + y 0)) • v₁ + (δ * (x 1 + y 1)) • v₂ + (δ * (x 2 + y 2)) • d₀ = _
        simp only [mul_add, add_smul]
        abel
      map_smul' := fun r x => by
        change (δ * (r * x 0)) • v₁ + (δ * (r * x 1)) • v₂ + (δ * (r * x 2)) • d₀ = _
        simp only [RingHom.id_apply, smul_add, smul_smul]
        congr 1; congr 1 <;> ring_nf; ring_nf
    }
    let L₀ : R3 →ᵃ[ℝ] R3 := L₀_lin.toAffineMap + AffineMap.const ℝ R3 z₀
    have hφ_decomp : ∀ x : R3, φ x = L₀ x + G₂ (g x) := by
      intro x
      change (z₀ + (δ * x 0) • v₁ + (δ * x 1) • v₂) + (-h (g x) + δ * x 2) • d₀ =
        (((δ * x 0) • v₁ + (δ * x 1) • v₂ + (δ * x 2) • d₀) + z₀) + (-h (g x)) • d₀
      rw [add_smul]
      abel
    have hCont_L0 : Continuous L₀ := L₀.continuous_of_finiteDimensional
    have hPA_φ : IsPiecewiseAffineMapOn (closedCube3 1) φ := by
      refine ⟨(hCont_L0.continuousOn.add hCont_comp).congr (fun x _ => hφ_decomp x),
        cells_c, hPart_c, fun H hH => ?_⟩
      obtain ⟨A_H, hEq_H⟩ := hAff_c H hH
      refine ⟨L₀ + A_H, fun x hx => ?_⟩
      have hGx : G₂ (g x) = A_H x := hEq_H hx
      rw [hφ_decomp x, hGx]
      rfl
    obtain ⟨hOpen_int, φ_inv, hPL_φ⟩ := _hPAOpen.1 (closedCube3 1) φ hComp_Cube1 hPA_φ hInj_φ
    let U : Set R3 := φ '' closedCube3 1
    have hOpenCube1 : IsOpen (openCube3 1) := by
      have hEq : openCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| < 1} := by ext x; simp [openCube3]
      rw [hEq]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
    have hSubCube1 : openCube3 1 ⊆ interior (closedCube3 1) :=
      interior_maximal (fun x hx i => le_of_lt (hx i)) hOpenCube1
    have h0_int : (0 : R3) ∈ interior (closedCube3 1) :=
      hSubCube1 (fun i => by simp)
    have hz₀_intU : z₀ ∈ interior U := by
      refine interior_maximal (Set.image_mono interior_subset) hOpen_int ?_
      exact ⟨0, h0_int, hφ0⟩
    have hUM_eq : U ∩ M = φ '' {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} := by
      ext q
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hqM⟩
        exact ⟨x, ⟨hx, (hφ_props x hx).2.2.mp hqM⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hx2⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, (hφ_props x hx).2.2.mpr hx2⟩
    exact ⟨U, φ, φ_inv, hz₀_intU, hPL_φ, hUM_eq⟩

  
  
  
  have hPillar4 : ∀ (W_core : Set R3) (cells_Wcore : List PolyCell3)
      (f₁ f₂ : R3 → ℝ) (t_minus t_plus : ℝ),
      IsCompact W_core →
      IsPolyCellPartition W_core cells_Wcore →
      IsGlobalPA f₁ →
      IsGlobalPA f₂ →
      IsPLManifoldWithBdry3 {z : R3 | z ∈ W_core ∧ 0 ≤ f₁ z ∧ t_minus ≤ f₂ z ∧ f₂ z ≤ t_plus} →
      let M_slice : Set R3 := {z : R3 | z ∈ W_core ∧ 0 ≤ f₁ z ∧ t_minus ≤ f₂ z ∧ f₂ z ≤ t_plus}
      IsCompact M_slice ∧
      ∃ cells_slice : List PolyCell3, IsPolyCellPartition M_slice cells_slice := by
    clear _hPAOpen hLat hArr η hη h_tilde h_tilde_inv hLeft_ht m hm B_m B_m1 cells_Bm cells_Bm1
      cells_Wm α_m α_m_inv α_m1 α_m1_inv β_sh β_sh_inv Pi_m cj hCut_m hCut_m1 hShell hcj
    intro W_core cells_Wcore f₁ f₂ t_minus t_plus hComp_W hPart_W hGPA_f1 hGPA_f2 hMan M_slice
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
    have hClosedCube1 : IsClosed (closedCube3 1) := by
      have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    have hCompactCube1 : IsCompact (closedCube3 1) := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosedCube1 ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      simpa using hNorm_le_two_sup x 1 zero_le_one hx
    have hOpenCube1 : IsOpen (openCube3 1) := by
      have hEq : openCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| < 1} := by ext x; simp [openCube3]
      rw [hEq]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
    have hOpenSubIntCube1 : openCube3 1 ⊆ interior (closedCube3 1) :=
      interior_maximal (fun x hx i => le_of_lt (hx i)) hOpenCube1
    have hClosed_M : IsClosed M_slice := by
      have hEq : M_slice = W_core ∩ {z | 0 ≤ f₁ z} ∩ {z | t_minus ≤ f₂ z} ∩ {z | f₂ z ≤ t_plus} := by
        ext z; simp [M_slice]; tauto
      rw [hEq]
      exact (((hComp_W.isClosed.inter (isClosed_le continuous_const hGPA_f1.1)).inter
        (isClosed_le continuous_const hGPA_f2.1)).inter (isClosed_le hGPA_f2.1 continuous_const))
    have hComp_M : IsCompact M_slice :=
      IsCompact.of_isClosed_subset hComp_W hClosed_M (fun _ hz => hz.1)
    refine ⟨hComp_M, ?_⟩
    by_cases hM_ne : M_slice.Nonempty
    swap
    · have hEmpty : M_slice = ∅ := Set.not_nonempty_iff_eq_empty.mp hM_ne
      exact ⟨[], by simp, fun i => Fin.elim0 i, by ext x; simp [hEmpty]⟩
    obtain ⟨z_max, _, hz_max⟩ := hComp_M.exists_isMaxOn hM_ne continuous_norm.continuousOn
    have hz_max' : ∀ z ∈ M_slice, ‖z‖ ≤ ‖z_max‖ := isMaxOn_iff.mp hz_max
    let R_box : ℝ := ‖z_max‖ + 1
    have hR_box : 0 < R_box := by dsimp [R_box]; linarith [norm_nonneg z_max]
    have hM_sub_box : M_slice ⊆ closedCube3 R_box := by
      intro z hz i
      have hcoord : |z i| ≤ ‖z‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i
      have hle := hz_max' z hz
      dsimp [R_box]; linarith
    have hRegClosed_M : closure (interior M_slice) = M_slice := by
      apply Set.Subset.antisymm
      · exact hClosed_M.closure_subset_iff.mpr interior_subset
      · intro y hy
        by_cases hy_int : y ∈ interior M_slice
        · exact subset_closure hy_int
        · obtain ⟨U, φ, φ_inv, hy_intU, hPL_φ, hUM_eq⟩ := hMan y ⟨hy, hy_int⟩
          have hy_UM : y ∈ U ∩ M_slice := ⟨interior_subset hy_intU, hy⟩
          rw [hUM_eq] at hy_UM
          rcases hy_UM with ⟨x₀, ⟨hx₀_cube, hx₀_z⟩, rfl⟩
          have hInj_φ : Set.InjOn φ (closedCube3 1) := by
            intro a ha b hb hEq
            calc a = φ_inv (φ a) := (hPL_φ.2.2.2.2.1 a ha).symm
              _ = φ_inv (φ b) := by rw [hEq]
              _ = b := hPL_φ.2.2.2.2.1 b hb
          let U_up : Set R3 := openCube3 1 ∩ {x : R3 | 0 < x 2}
          have hOpen_Uup : IsOpen U_up :=
            hOpenCube1.inter (isOpen_lt continuous_const (hCont_coord 2))
          have hUup_sub : U_up ⊆ interior (closedCube3 1) :=
            fun x hx => hOpenSubIntCube1 hx.1
          have hOpen_img : IsOpen (φ '' U_up) :=
            _hTK.2.2.1 (closedCube3 1) U_up φ hCompactCube1 hPL_φ.1 hInj_φ hOpen_Uup hUup_sub
          have hImg_sub_M : φ '' U_up ⊆ M_slice := by
            rintro z ⟨x, hx, rfl⟩
            have hmem : φ x ∈ φ '' {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} :=
              ⟨x, ⟨fun i => le_of_lt (hx.1 i), le_of_lt hx.2⟩, rfl⟩
            rw [← hUM_eq] at hmem
            exact hmem.2
          have hImg_sub_intM : φ '' U_up ⊆ interior M_slice :=
            interior_maximal hImg_sub_M hOpen_img
          rw [Metric.mem_closure_iff]
          intro ε hε
          obtain ⟨δ, hδ, hCont_δ⟩ :=
            Metric.continuousOn_iff.mp hPL_φ.1.1 x₀ hx₀_cube ε hε
          let t : ℝ := min (1 / 2) (δ / 8)
          have ht_pos : 0 < t := lt_min (by norm_num) (by linarith)
          have ht_le1 : t ≤ 1 / 2 := min_le_left _ _
          have ht_le2 : t ≤ δ / 8 := min_le_right _ _
          let e_up : R3 := BraidClosure.mkR3 0 0 (1 / 2)
          let x' : R3 := (1 - t) • x₀ + t • e_up
          have hx'_up : x' ∈ U_up := by
            refine ⟨fun i => ?_, ?_⟩
            · fin_cases i
              · change |(1 - t) * x₀ 0 + t * 0| < 1
                rw [mul_zero, add_zero, abs_mul, abs_of_nonneg (by linarith)]
                nlinarith [hx₀_cube 0]
              · change |(1 - t) * x₀ 1 + t * 0| < 1
                rw [mul_zero, add_zero, abs_mul, abs_of_nonneg (by linarith)]
                nlinarith [hx₀_cube 1]
              · change |(1 - t) * x₀ 2 + t * (1 / 2)| < 1
                have hlo : 0 < (1 - t) * x₀ 2 + t * (1 / 2) := by nlinarith
                have hhi : (1 - t) * x₀ 2 + t * (1 / 2) < 1 := by
                  have hx2_le : x₀ 2 ≤ 1 := (abs_le.mp (hx₀_cube 2)).2
                  nlinarith
                rw [abs_of_pos hlo]; exact hhi
            · change 0 < (1 - t) * x₀ 2 + t * (1 / 2)
              nlinarith
          have hx'_cube : x' ∈ closedCube3 1 := fun i => le_of_lt (hx'_up.1 i)
          have hdist_lt : dist x' x₀ < δ := by
            rw [dist_eq_norm]
            have hle : ‖x' - x₀‖ ≤ 2 * (2 * t) := by
              refine hNorm_le_two_sup (x' - x₀) (2 * t) (by linarith) (fun i => ?_)
              fin_cases i
              · change |(1 - t) * x₀ 0 + t * 0 - x₀ 0| ≤ 2 * t
                rw [show (1 - t) * x₀ 0 + t * 0 - x₀ 0 = -t * x₀ 0 by ring,
                  abs_mul, abs_neg, abs_of_pos ht_pos]
                nlinarith [hx₀_cube 0]
              · change |(1 - t) * x₀ 1 + t * 0 - x₀ 1| ≤ 2 * t
                rw [show (1 - t) * x₀ 1 + t * 0 - x₀ 1 = -t * x₀ 1 by ring,
                  abs_mul, abs_neg, abs_of_pos ht_pos]
                nlinarith [hx₀_cube 1]
              · change |(1 - t) * x₀ 2 + t * (1 / 2) - x₀ 2| ≤ 2 * t
                rw [show (1 - t) * x₀ 2 + t * (1 / 2) - x₀ 2 = t * (1 / 2 - x₀ 2) by ring,
                  abs_mul, abs_of_pos ht_pos]
                have h1 := (abs_le.mp (hx₀_cube 2)).1
                have h2 := (abs_le.mp (hx₀_cube 2)).2
                have habs : |1 / 2 - x₀ 2| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
                nlinarith
            linarith
          refine ⟨φ x', hImg_sub_intM (Set.mem_image_of_mem _ hx'_up), ?_⟩
          rw [dist_comm]
          exact hCont_δ x' hx'_cube hdist_lt
    have hCellSplitSub : ∀ {Q H : PolyCell3} {q₀ : R3},
        q₀ ∈ interior (polyCellSet Q) →
        q₀ ∈ polyCellSet H →
        (∀ p ∈ H, p.1 ≠ 0 →
          (∀ x ∈ polyCellSet Q, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet Q, p.2 ≤ inner ℝ p.1 x)) →
        polyCellSet Q ⊆ polyCellSet H := by
      intro Q H q₀ hq₀_int hq₀_H hSplit x hxQ p hp
      by_cases hp0 : p.1 = 0
      · rw [hp0, inner_zero_left]
        have h0 := hq₀_H p hp
        rwa [hp0, inner_zero_left] at h0
      · rcases hSplit p hp hp0 with hle | hge
        · exact hle x hxQ
        · exfalso
          obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior q₀ hq₀_int
          have hnorm_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp0
          let s : ℝ := ε / (2 * ‖p.1‖)
          have hs_pos : 0 < s := div_pos hε (by linarith)
          let q' : R3 := q₀ - s • p.1
          have hq'_ball : q' ∈ Metric.ball q₀ ε := by
            rw [Metric.mem_ball, dist_eq_norm]
            have hsub : q' - q₀ = -(s • p.1) := by dsimp [q']; abel
            rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
            dsimp [s]
            have hne : ‖p.1‖ ≠ 0 := ne_of_gt hnorm_pos
            have heq : ε / (2 * ‖p.1‖) * ‖p.1‖ = ε / 2 := by field_simp
            linarith
          have hq'_Q : q' ∈ polyCellSet Q := interior_subset (hBall hq'_ball)
          have h1 : p.2 ≤ inner ℝ p.1 q' := hge q' hq'_Q
          have h2 : inner ℝ p.1 q₀ ≤ p.2 := hq₀_H p hp
          have hinner_q' : inner ℝ p.1 q' = inner ℝ p.1 q₀ - s * ‖p.1‖ ^ 2 := by
            dsimp [q']
            rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
          have hprod_pos : 0 < s * ‖p.1‖ ^ 2 := mul_pos hs_pos (sq_pos_of_pos hnorm_pos)
          linarith
    obtain ⟨cells_f1, hPart_f1, hAff_f1⟩ := hGPA_f1.2
    obtain ⟨cells_f2, hPart_f2, hAff_f2⟩ := hGPA_f2.2
    let wc1 : PolyCell3 → R3 × ℝ := fun H =>
      if h : H ∈ cells_f1 then
        (Classical.choose (hAff_f1 H h), Classical.choose (Classical.choose_spec (hAff_f1 H h)))
      else (0, 0)
    have hwc1_spec : ∀ H (hH : H ∈ cells_f1), ∀ x ∈ polyCellSet H,
        f₁ x = inner ℝ (wc1 H).1 x + (wc1 H).2 := by
      intro H hH x hx
      simp only [wc1, hH, ↓reduceDIte]
      exact Classical.choose_spec (Classical.choose_spec (hAff_f1 H hH)) x hx
    let wc2 : PolyCell3 → R3 × ℝ := fun H =>
      if h : H ∈ cells_f2 then
        (Classical.choose (hAff_f2 H h), Classical.choose (Classical.choose_spec (hAff_f2 H h)))
      else (0, 0)
    have hwc2_spec : ∀ H (hH : H ∈ cells_f2), ∀ x ∈ polyCellSet H,
        f₂ x = inner ℝ (wc2 H).1 x + (wc2 H).2 := by
      intro H hH x hx
      simp only [wc2, hH, ↓reduceDIte]
      exact Classical.choose_spec (Classical.choose_spec (hAff_f2 H hH)) x hx
    let cutCell1 : PolyCell3 → PolyCell3 := fun H => [(-(wc1 H).1, (wc1 H).2)]
    let cutCell2 : PolyCell3 → PolyCell3 := fun H =>
      [((wc2 H).1, t_plus - (wc2 H).2), (-(wc2 H).1, (wc2 H).2 - t_minus)]
    let seedCells : List PolyCell3 :=
      cells_Wcore ++ cells_f1 ++ cells_f2 ++ cells_f1.map cutCell1 ++ cells_f2.map cutCell2
    refine _hTK.2.2.2.2 M_slice R_box seedCells hR_box hClosed_M hM_sub_box hRegClosed_M ?_
    intro Q _ _ hSeed ⟨q₀, hq₀_intQ, hq₀_intM⟩
    have hq₀_M : q₀ ∈ M_slice := interior_subset hq₀_intM
    have hq₀_W : q₀ ∈ {x : R3 | ∃ H ∈ cells_Wcore, x ∈ polyCellSet H} := by
      rw [← hPart_W.2.2]; exact hq₀_M.1
    rcases hq₀_W with ⟨H_W, hHW_mem, hq₀_HW⟩
    have hq₀_U1 : q₀ ∈ {x : R3 | ∃ H ∈ cells_f1, x ∈ polyCellSet H} := by
      rw [← hPart_f1.2.2]; exact Set.mem_univ q₀
    rcases hq₀_U1 with ⟨H_1, hH1_mem, hq₀_H1⟩
    have hq₀_U2 : q₀ ∈ {x : R3 | ∃ H ∈ cells_f2, x ∈ polyCellSet H} := by
      rw [← hPart_f2.2.2]; exact Set.mem_univ q₀
    rcases hq₀_U2 with ⟨H_2, hH2_mem, hq₀_H2⟩
    have hSub_HW : polyCellSet Q ⊆ polyCellSet H_W :=
      hCellSplitSub hq₀_intQ hq₀_HW (fun p hp hp0 =>
        hSeed H_W (by simp [seedCells, hHW_mem]) p hp hp0)
    have hSub_H1 : polyCellSet Q ⊆ polyCellSet H_1 :=
      hCellSplitSub hq₀_intQ hq₀_H1 (fun p hp hp0 =>
        hSeed H_1 (by simp [seedCells, hH1_mem]) p hp hp0)
    have hSub_H2 : polyCellSet Q ⊆ polyCellSet H_2 :=
      hCellSplitSub hq₀_intQ hq₀_H2 (fun p hp hp0 =>
        hSeed H_2 (by simp [seedCells, hH2_mem]) p hp hp0)
    have hq₀_cut1 : q₀ ∈ polyCellSet (cutCell1 H_1) := by
      intro p hp
      simp only [cutCell1, List.mem_singleton] at hp
      rw [hp, inner_neg_left]
      have hf1 := hwc1_spec H_1 hH1_mem q₀ hq₀_H1
      linarith [hq₀_M.2.1]
    have hSub_cut1 : polyCellSet Q ⊆ polyCellSet (cutCell1 H_1) :=
      hCellSplitSub hq₀_intQ hq₀_cut1 (fun p hp hp0 =>
        hSeed (cutCell1 H_1) (by
          simp only [seedCells, List.mem_append, List.mem_map]
          exact Or.inl (Or.inr ⟨H_1, hH1_mem, rfl⟩)) p hp hp0)
    have hq₀_cut2 : q₀ ∈ polyCellSet (cutCell2 H_2) := by
      intro p hp
      simp only [cutCell2, List.mem_cons, List.not_mem_nil, or_false] at hp
      have hf2 := hwc2_spec H_2 hH2_mem q₀ hq₀_H2
      rcases hp with rfl | rfl
      · linarith [hq₀_M.2.2.2]
      · rw [inner_neg_left]; linarith [hq₀_M.2.2.1]
    have hSub_cut2 : polyCellSet Q ⊆ polyCellSet (cutCell2 H_2) :=
      hCellSplitSub hq₀_intQ hq₀_cut2 (fun p hp hp0 =>
        hSeed (cutCell2 H_2) (by
          simp only [seedCells, List.mem_append, List.mem_map]
          exact Or.inr ⟨H_2, hH2_mem, rfl⟩) p hp hp0)
    refine interior_mono (fun x hxQ => ?_)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hPart_W.2.2]; exact ⟨H_W, hHW_mem, hSub_HW hxQ⟩
    · have hc1 := hSub_cut1 hxQ (-(wc1 H_1).1, (wc1 H_1).2) (by simp [cutCell1])
      rw [inner_neg_left] at hc1
      rw [hwc1_spec H_1 hH1_mem x (hSub_H1 hxQ)]
      linarith
    · have hc2 := hSub_cut2 hxQ (-(wc2 H_2).1, (wc2 H_2).2 - t_minus) (by simp [cutCell2])
      rw [inner_neg_left] at hc2
      rw [hwc2_spec H_2 hH2_mem x (hSub_H2 hxQ)]
      linarith
    · have hc2 := hSub_cut2 hxQ ((wc2 H_2).1, t_plus - (wc2 H_2).2) (by simp [cutCell2])
      rw [hwc2_spec H_2 hH2_mem x (hSub_H2 hxQ)]
      linarith

  
  
  
  intro c₁ δ_x Rm W_m
  let C_two : Set R3 := shellCollarTwoDom c₁ δ_x Rm
  let C_peel : Set R3 := emdPeelDom c₁ δ_x Rm
  let W_core : Set R3 := W_m \ (β_sh '' interior C_peel)
  have hPillar1 :
      IsCompact C_two ∧
      IsPiecewiseAffineMapOn C_two β_sh ∧
      Set.InjOn β_sh C_two ∧
      IsGlobalPA (fun z => (Pi_m z).1) ∧
      IsGlobalPA (fun z => (Pi_m z).2) ∧
      (∃ cells_core : List PolyCell3, IsCompact W_core ∧ IsPolyCellPartition W_core cells_core) ∧
      W_core ⊆ interior W_m ∧
      (∀ w ∈ cubeFrame316, 1 / 2 < max (|w 0|) (|w 1|) →
        β_sh (emdTroughFwd c₁ δ_x Rm cj w) ∉ W_core) ∧
      (∀ z ∈ W_m, 0 ≤ (Pi_m z).1 → |(Pi_m z).2 - cj| < 5 / 8 →
        0 < (Pi_m z).1 ∧
        z ∈ h_tilde '' {u : R3 | |u 0| ≤ c₁ ∧
          Rm - 1 / 16 ≤ u 1 ∧ u 1 ≤ Rm + 17 / 4 ∧ |u 2 - cj| < 7 / 8}) ∧
      (∀ (t_minus t_plus : ℝ),
        t_minus ∈ Set.Ioo (cj - 5 / 8) (cj - 9 / 16) →
        t_plus ∈ Set.Ioo (cj + 9 / 16) (cj + 5 / 8) →
        let M_slice : Set R3 := emdSliceSet c₁ δ_x Rm W_m β_sh Pi_m t_minus t_plus
        let a : R3 := BraidClosure.mkR3 (-(c₁ - δ_x / 4)) (Rm + 1 / 32) t_minus
        let b : R3 := BraidClosure.mkR3 (c₁ - δ_x / 4) (Rm + 4 - 1 / 32) t_plus
        (∀ i : Fin 3, a i < b i) ∧
        ∀ z₀ ∈ M_slice, z₀ ∈ W_core \ interior W_core →
          ∃ (U_dom : Set R3) (x_star : R3),
            β_sh x_star = z₀ ∧
            IsOpen U_dom ∧
            U_dom ⊆ interior C_two ∧
            x_star ∈ closedBox3 a b \ openBox3 a b ∧
            x_star ∈ U_dom ∧
            (∀ x ∈ U_dom, β_sh x ∈ M_slice ↔ x ∈ closedBox3 a b)) := by
    clear _hTK hLat hArr hPillar2 hPillar3 hPillar4
    
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hCont_max12 : Continuous (fun x : R3 => max (|x 1|) (|x 2|)) :=
      (hCont_coord 1).abs.max (hCont_coord 2).abs
    have hNorm_le_two_sup : ∀ (u : R3) (B : ℝ), 0 ≤ B → (∀ i : Fin 3, |u i| ≤ B) → ‖u‖ ≤ 2 * B := by
      clear _hPAOpen hCut_m hCut_m1 hShell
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
    have hCompactCube : ∀ B : ℝ, 0 ≤ B → IsCompact (closedCube3 B) := by
      clear _hPAOpen hCut_m hCut_m1 hShell
      intro B hB
      have hClosedCube : IsClosed (closedCube3 B) := by
        have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by
          ext x; simp [closedCube3]
        rw [hEq]
        exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * B)) hClosedCube ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hNorm_le_two_sup x B hB hx
    have hOpenBox : ∀ a b : R3, IsOpen (openBox3 a b) := by
      clear _hPAOpen hCut_m hCut_m1 hShell
      intro a b
      have hEq : openBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i < x i} ∩ {x : R3 | x i < b i}) := by
        ext x; simp [openBox3]
      rw [hEq]
      exact isOpen_iInter_of_finite fun i =>
        (isOpen_lt continuous_const (hCont_coord i)).inter
          (isOpen_lt (hCont_coord i) continuous_const)
    let sqSlabAnn : ℝ → ℝ → ℝ → ℝ → Set R3 := fun a₀ b₀ r₁ r₂ =>
      {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧ r₁ ≤ max (|x 1|) (|x 2|) ∧ max (|x 1|) (|x 2|) ≤ r₂}
    have hSqAnnPart : ∀ (a₀ b₀ r₁ r₂ : ℝ), a₀ < b₀ → 0 < r₁ → r₁ < r₂ →
        ∃ cells : List PolyCell3, IsPolyCellPartition (sqSlabAnn a₀ b₀ r₁ r₂) cells := by
      clear _hPAOpen hCut_m hCut_m1 hShell
      have hInnerMk : ∀ (d₀ d₁ d₂ : ℝ) (x : R3),
          inner ℝ (BraidClosure.mkR3 d₀ d₁ d₂) x = d₀ * x 0 + d₁ * x 1 + d₂ * x 2 := by
        intro d₀ d₁ d₂ x
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        change x 0 * d₀ + x 1 * d₁ + x 2 * d₂ = d₀ * x 0 + d₁ * x 1 + d₂ * x 2
        ring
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
        · ext x; simp [hBoxCellSet]
      have hAppendPart : ∀ {X₁ X₂ : Set R3} {L₁ L₂ : List PolyCell3},
          Disjoint (interior X₁) (interior X₂) →
          IsPolyCellPartition X₁ L₁ →
          IsPolyCellPartition X₂ L₂ →
          IsPolyCellPartition (X₁ ∪ X₂) (L₁ ++ L₂) := by
        intro X₁ X₂ L₁ L₂ hDisj hP₁ hP₂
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
            exact hDisj.mono (interior_mono (hSub₁ _ (List.getElem_mem _)))
              (interior_mono (hSub₂ _ (List.getElem_mem _)))
          · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
              (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
            rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
            exact hDisj.symm.mono (interior_mono (hSub₂ _ (List.getElem_mem _)))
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
          simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append, hP₁.2.2, hP₂.2.2]
          constructor
          · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
            · exact ⟨H, Or.inl hH, hx⟩
            · exact ⟨H, Or.inr hH, hx⟩
          · rintro ⟨H, hH | hH, hx⟩
            · exact Or.inl ⟨H, hH, hx⟩
            · exact Or.inr ⟨H, hH, hx⟩
      intro a₀ b₀ r₁ r₂ hab hr₁ hr₁₂
      let B₁ := closedBox3 (BraidClosure.mkR3 a₀ r₁ (-r₂)) (BraidClosure.mkR3 b₀ r₂ r₂)
      let B₂ := closedBox3 (BraidClosure.mkR3 a₀ (-r₂) (-r₂)) (BraidClosure.mkR3 b₀ (-r₁) r₂)
      let B₃ := closedBox3 (BraidClosure.mkR3 a₀ (-r₁) r₁) (BraidClosure.mkR3 b₀ r₁ r₂)
      let B₄ := closedBox3 (BraidClosure.mkR3 a₀ (-r₁) (-r₂)) (BraidClosure.mkR3 b₀ r₁ (-r₁))
      have hLt₁ : ∀ i : Fin 3, (BraidClosure.mkR3 a₀ r₁ (-r₂)) i < (BraidClosure.mkR3 b₀ r₂ r₂) i := by
        intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> linarith
      have hLt₂ : ∀ i : Fin 3, (BraidClosure.mkR3 a₀ (-r₂) (-r₂)) i < (BraidClosure.mkR3 b₀ (-r₁) r₂) i := by
        intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> linarith
      have hLt₃ : ∀ i : Fin 3, (BraidClosure.mkR3 a₀ (-r₁) r₁) i < (BraidClosure.mkR3 b₀ r₁ r₂) i := by
        intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> linarith
      have hLt₄ : ∀ i : Fin 3, (BraidClosure.mkR3 a₀ (-r₁) (-r₂)) i < (BraidClosure.mkR3 b₀ r₁ (-r₁)) i := by
        intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> linarith
      have hDisj₁₂ : Disjoint (interior B₁) (interior B₂) := by
        refine Disjoint.mono interior_subset interior_subset (Set.disjoint_left.mpr fun x hx₁ hx₂ => ?_)
        have h1 : r₁ ≤ x 1 := (hx₁ 1).1
        have h2 : x 1 ≤ -r₁ := (hx₂ 1).2
        linarith
      have hDisj₃₄ : Disjoint (interior B₃) (interior B₄) := by
        refine Disjoint.mono interior_subset interior_subset (Set.disjoint_left.mpr fun x hx₃ hx₄ => ?_)
        have h1 : r₁ ≤ x 2 := (hx₃ 2).1
        have h2 : x 2 ≤ -r₁ := (hx₄ 2).2
        linarith
      have hDisj_EW_NS : Disjoint (interior (B₁ ∪ B₂)) (interior (B₃ ∪ B₄)) := by
        rw [Set.disjoint_left]
        intro y hyEW hyNS
        obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.mp isOpen_interior y hyEW
        obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.isOpen_iff.mp isOpen_interior y hyNS
        let d : ℝ := min ε₁ ε₂ / 4
        have hd : 0 < d := div_pos (lt_min hε₁ hε₂) (by norm_num)
        let v : R3 := BraidClosure.mkR3 0 d 0
        have hv : ‖v‖ ≤ 2 * d := hNorm_le_two_sup v d (le_of_lt hd) (fun j => by
          fin_cases j <;> simp [v, BraidClosure.mkR3, abs_of_pos hd, le_of_lt hd])
        have hd1 : 2 * d < ε₁ := by dsimp [d]; linarith [min_le_left ε₁ ε₂]
        have hd2 : 2 * d < ε₂ := by dsimp [d]; linarith [min_le_right ε₁ ε₂]
        have hyNS_mem : y ∈ B₃ ∪ B₄ := interior_subset hyNS
        have hy1_le : |y 1| ≤ r₁ := by
          rcases hyNS_mem with h3 | h4
          · exact abs_le.mpr (h3 1)
          · exact abs_le.mpr (h4 1)
        rcases interior_subset hyEW with h1 | h2
        · have hy1_ge : r₁ ≤ y 1 := (h1 1).1
          have hy_plus_NS : y + v ∈ B₃ ∪ B₄ := interior_subset (hb₂ (by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith))
          have h_up : (y + v) 1 ≤ r₁ := by
            rcases hy_plus_NS with h3 | h4
            · exact (h3 1).2
            · exact (h4 1).2
          change y 1 + d ≤ r₁ at h_up
          linarith
        · have hy1_le_neg : y 1 ≤ -r₁ := (h2 1).2
          have hy_minus_NS : y - v ∈ B₃ ∪ B₄ := interior_subset (hb₂ (by
            rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith))
          have h_lo : -r₁ ≤ (y - v) 1 := by
            rcases hy_minus_NS with h3 | h4
            · exact (h3 1).1
            · exact (h4 1).1
          change -r₁ ≤ y 1 - d at h_lo
          linarith
      have hUnionEq : sqSlabAnn a₀ b₀ r₁ r₂ = (B₁ ∪ B₂) ∪ (B₃ ∪ B₄) := by
        ext x
        constructor
        · rintro ⟨hx0a, hx0b, hlo, hhi⟩
          have hx1_abs : |x 1| ≤ r₂ := le_trans (le_max_left _ _) hhi
          have hx2_abs : |x 2| ≤ r₂ := le_trans (le_max_right _ _) hhi
          by_cases hx1 : r₁ ≤ |x 1|
          · left
            rcases le_total 0 (x 1) with hp | hn
            · left
              intro i; fin_cases i <;> dsimp [BraidClosure.mkR3]
              · exact ⟨hx0a, hx0b⟩
              · exact ⟨by rwa [abs_of_nonneg hp] at hx1, (abs_le.mp hx1_abs).2⟩
              · exact abs_le.mp hx2_abs
            · right
              intro i; fin_cases i <;> dsimp [BraidClosure.mkR3]
              · exact ⟨hx0a, hx0b⟩
              · rw [abs_of_nonpos hn] at hx1
                exact ⟨(abs_le.mp hx1_abs).1, by linarith⟩
              · exact abs_le.mp hx2_abs
          · right
            have hx1_lt : |x 1| < r₁ := not_le.mp hx1
            have hx2_ge : r₁ ≤ |x 2| := by
              rcases max_choice (|x 1|) (|x 2|) with hmax | hmax <;> [linarith; linarith]
            rcases le_total 0 (x 2) with hp | hn
            · left
              intro i; fin_cases i <;> dsimp [BraidClosure.mkR3]
              · exact ⟨hx0a, hx0b⟩
              · exact ⟨le_of_lt (abs_lt.mp hx1_lt).1, le_of_lt (abs_lt.mp hx1_lt).2⟩
              · exact ⟨by rwa [abs_of_nonneg hp] at hx2_ge, (abs_le.mp hx2_abs).2⟩
            · right
              intro i; fin_cases i <;> dsimp [BraidClosure.mkR3]
              · exact ⟨hx0a, hx0b⟩
              · exact ⟨le_of_lt (abs_lt.mp hx1_lt).1, le_of_lt (abs_lt.mp hx1_lt).2⟩
              · rw [abs_of_nonpos hn] at hx2_ge
                exact ⟨(abs_le.mp hx2_abs).1, by linarith⟩
        · have hSubBox : ∀ {lo hi : R3},
              x ∈ closedBox3 lo hi →
              a₀ = lo 0 → b₀ = hi 0 → -r₂ ≤ lo 1 → hi 1 ≤ r₂ → -r₂ ≤ lo 2 → hi 2 ≤ r₂ →
              (r₁ ≤ lo 1 ∨ hi 1 ≤ -r₁ ∨ r₁ ≤ lo 2 ∨ hi 2 ≤ -r₁) →
              x ∈ sqSlabAnn a₀ b₀ r₁ r₂ := by
            intro lo hi hx h0a h0b h1a h1b h2a h2b hside
            have y0 := hx 0; have y1 := hx 1; have y2 := hx 2
            have hy1 : |x 1| ≤ r₂ := abs_le.mpr ⟨by linarith, by linarith⟩
            have hy2 : |x 2| ≤ r₂ := abs_le.mpr ⟨by linarith, by linarith⟩
            refine ⟨by linarith, by linarith, ?_, max_le hy1 hy2⟩
            rcases hside with s | s | s | s
            · exact le_trans (by linarith [le_abs_self (x 1)]) (le_max_left _ _)
            · exact le_trans (by linarith [neg_le_abs (x 1)]) (le_max_left _ _)
            · exact le_trans (by linarith [le_abs_self (x 2)]) (le_max_right _ _)
            · exact le_trans (by linarith [neg_le_abs (x 2)]) (le_max_right _ _)
          rintro ((h1 | h2) | (h3 | h4))
          · exact hSubBox h1 rfl rfl (by dsimp [BraidClosure.mkR3]; linarith) le_rfl le_rfl le_rfl
              (Or.inl le_rfl)
          · exact hSubBox h2 rfl rfl le_rfl (by dsimp [BraidClosure.mkR3]; linarith) le_rfl le_rfl
              (Or.inr (Or.inl le_rfl))
          · exact hSubBox h3 rfl rfl (by dsimp [BraidClosure.mkR3]; linarith)
              (by dsimp [BraidClosure.mkR3]; linarith) (by dsimp [BraidClosure.mkR3]; linarith) le_rfl
              (Or.inr (Or.inr (Or.inl le_rfl)))
          · exact hSubBox h4 rfl rfl (by dsimp [BraidClosure.mkR3]; linarith)
              (by dsimp [BraidClosure.mkR3]; linarith) le_rfl (by dsimp [BraidClosure.mkR3]; linarith)
              (Or.inr (Or.inr (Or.inr le_rfl)))
      rw [hUnionEq]
      exact ⟨_, hAppendPart hDisj_EW_NS
        (hAppendPart hDisj₁₂ (hSingleBoxPart _ _ hLt₁) (hSingleBoxPart _ _ hLt₂))
        (hAppendPart hDisj₃₄ (hSingleBoxPart _ _ hLt₃) (hSingleBoxPart _ _ hLt₄))⟩
    have hemdOdd_bounds : ∀ {a₁ a₂ a₃ t : ℝ},
        0 < a₁ → a₁ < a₂ → a₂ < a₃ → |t| ≤ 1 →
        |emdPl3Odd a₁ a₂ a₃ t| ≤ a₃ ∧ (1 / 2 < |t| → a₂ < |emdPl3Odd a₁ a₂ a₃ t|) := by
      clear _hPAOpen hCut_m hCut_m1 hShell
      intro a₁ a₂ a₃ t ha₁ ha₁₂ ha₂₃ ht
      have hPos0 : emdPl3Pos a₁ a₂ a₃ 0 = 0 := by
        dsimp [emdPl3Pos]
        have hm1 : min a₁ ((8 / 3 : ℝ) * a₁ * 0) = 0 := by simp [le_of_lt ha₁]
        have hm2 : max (0 : ℝ) (8 * (a₂ - a₁) * (0 - 3 / 8)) = 0 := max_eq_left (by nlinarith)
        have hm2' : min (a₂ - a₁) (0 : ℝ) = 0 := min_eq_right (by linarith)
        have hm3 : max (0 : ℝ) (2 * (a₃ - a₂) * (0 - 1 / 2)) = 0 := max_eq_left (by nlinarith)
        rw [hm1, hm2, hm2', hm3]; ring
      have hPos_bd : ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 →
          0 ≤ emdPl3Pos a₁ a₂ a₃ u ∧ emdPl3Pos a₁ a₂ a₃ u ≤ a₃ ∧
          (1 / 2 < u → a₂ < emdPl3Pos a₁ a₂ a₃ u) := by
        intro u hu0 hu1
        have h1_nn : 0 ≤ min a₁ ((8 / 3 : ℝ) * a₁ * u) := le_min (le_of_lt ha₁) (by nlinarith)
        have h1_le : min a₁ ((8 / 3 : ℝ) * a₁ * u) ≤ a₁ := min_le_left _ _
        have h2_nn : 0 ≤ min (a₂ - a₁) (max 0 (8 * (a₂ - a₁) * (u - 3 / 8))) :=
          le_min (by linarith) (le_max_left _ _)
        have h2_le : min (a₂ - a₁) (max 0 (8 * (a₂ - a₁) * (u - 3 / 8))) ≤ a₂ - a₁ := min_le_left _ _
        have h3_nn : 0 ≤ max 0 (2 * (a₃ - a₂) * (u - 1 / 2)) := le_max_left _ _
        have h3_le : max 0 (2 * (a₃ - a₂) * (u - 1 / 2)) ≤ a₃ - a₂ :=
          max_le (by linarith) (by nlinarith)
        refine ⟨by dsimp [emdPl3Pos]; linarith, by dsimp [emdPl3Pos]; linarith, fun hu_half => ?_⟩
        have h1_eq : min a₁ ((8 / 3 : ℝ) * a₁ * u) = a₁ := min_eq_left (by nlinarith)
        have h2_eq : min (a₂ - a₁) (max 0 (8 * (a₂ - a₁) * (u - 3 / 8))) = a₂ - a₁ :=
          min_eq_left (le_trans (by nlinarith) (le_max_right _ _))
        have h3_pos : 0 < max 0 (2 * (a₃ - a₂) * (u - 1 / 2)) :=
          lt_of_lt_of_le (by nlinarith) (le_max_right _ _)
        dsimp [emdPl3Pos]; rw [h1_eq, h2_eq]; linarith
      rcases le_total 0 t with ht0 | ht0
      · have ht1 : t ≤ 1 := (abs_le.mp ht).2
        have h_eq : emdPl3Odd a₁ a₂ a₃ t = emdPl3Pos a₁ a₂ a₃ t := by
          dsimp [emdPl3Odd]
          rw [max_eq_right ht0, max_eq_left (by linarith), hPos0, sub_zero]
        obtain ⟨hnn, hle, hgt⟩ := hPos_bd ht0 ht1
        rw [h_eq, abs_of_nonneg hnn, abs_of_nonneg ht0]
        exact ⟨hle, hgt⟩
      · have hmt0 : 0 ≤ -t := by linarith
        have hmt1 : -t ≤ 1 := by linarith [(abs_le.mp ht).1]
        have h_eq : emdPl3Odd a₁ a₂ a₃ t = -emdPl3Pos a₁ a₂ a₃ (-t) := by
          dsimp [emdPl3Odd]
          rw [max_eq_left ht0, max_eq_right hmt0, hPos0, zero_sub]
        obtain ⟨hnn, hle, hgt⟩ := hPos_bd hmt0 hmt1
        rw [h_eq, abs_neg, abs_of_nonneg hnn, abs_of_nonpos ht0]
        exact ⟨hle, hgt⟩
    have hAppendPart : ∀ {X₁ X₂ : Set R3} {L₁ L₂ : List PolyCell3},
        Disjoint (interior X₁) (interior X₂) →
        IsPolyCellPartition X₁ L₁ →
        IsPolyCellPartition X₂ L₂ →
        IsPolyCellPartition (X₁ ∪ X₂) (L₁ ++ L₂) := by
      clear _hPAOpen hCut_m hCut_m1 hShell
      intro X₁ X₂ L₁ L₂ hDisj hP₁ hP₂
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
          exact hDisj.mono (interior_mono (hSub₁ _ (List.getElem_mem _)))
            (interior_mono (hSub₂ _ (List.getElem_mem _)))
        · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
            (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
          rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
          exact hDisj.symm.mono (interior_mono (hSub₂ _ (List.getElem_mem _)))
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
        simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append, hP₁.2.2, hP₂.2.2]
        constructor
        · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
          · exact ⟨H, Or.inl hH, hx⟩
          · exact ⟨H, Or.inr hH, hx⟩
        · rintro ⟨H, hH | hH, hx⟩
          · exact Or.inl ⟨H, hH, hx⟩
          · exact Or.inr ⟨H, hH, hx⟩

    have hη_pos : 0 < η := hη.1
    have hη_lt : η < 1 / 2 := hη.2
    have hc₁_def : c₁ = 1 - (3 / 4 : ℝ) * η := rfl
    have hδx_def : δ_x = η / 16 := rfl
    have hRm_def : Rm = (4 * m : ℝ) := rfl
    have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hRm_ge4 : 4 ≤ Rm := by dsimp [Rm]; linarith
    have hδx_pos : 0 < δ_x := by dsimp [δ_x]; linarith
    have hc₁_pos : 0 < c₁ := by dsimp [c₁]; linarith
    have hc₁_sub_pos : 0 < c₁ - δ_x := by dsimp [c₁, δ_x]; linarith
    have hc₁_qtr_pos : 0 < c₁ - δ_x / 4 := by linarith

    obtain ⟨hComp_Wm, hPart_Wm, _hInt_Wm, hBdry_Wm, hPL_Ctwo, _hPL_Csh,
      hInter_Ctwo, hSub_Csh_Wm, _hs9, _hs10, _hs11, hs12, hs13, hs14, hs15,
      hGPA_Pi1, hGPA_Pi2, hs18, hs19⟩ := hShell
    clear _hInt_Wm _hPL_Csh _hs9 _hs10 _hs11
    
    have hEastConfine : ∀ z ∈ W_m, 0 ≤ (Pi_m z).1 → |(Pi_m z).2 - cj| < 5 / 8 →
        0 < (Pi_m z).1 ∧
        z ∈ h_tilde '' {u : R3 | |u 0| ≤ c₁ ∧
          Rm - 1 / 16 ≤ u 1 ∧ u 1 ≤ Rm + 17 / 4 ∧ |u 2 - cj| < 7 / 8} := by
      intro z hz_Wm hPi1_nn hPi2_lt
      have hz_Bm1 : z ∈ B_m1 := hz_Wm.1
      have hSub_Bm1 := hCut_m1.2.2.2.1
      have hRm1_eq : (4 * ((m + 1 : ℕ) : ℝ)) + 1 / 4 = Rm + 17 / 4 := by
        dsimp [Rm]; push_cast; ring
      have hz_encl : z ∈ h_tilde '' oneHandleCoreDom c₁ (Rm + 17 / 4) := by
        have h := hSub_Bm1 hz_Bm1
        simpa only [hRm1_eq] using h
      rcases hz_encl with ⟨u, ⟨hu0_le, hur_le⟩, rfl⟩
      have hinv_u : h_tilde_inv (h_tilde u) = u := hLeft_ht u
      have hur_ge : Rm - 1 / 16 ≤ max (|u 1|) (|u 2|) := by
        by_contra hlt
        rw [not_le] at hlt
        by_cases hu0_eq : |u 0| = c₁
        · exact hz_Wm.2 (Or.inr ⟨u, ⟨hu0_eq, by linarith⟩, rfl⟩)
        · have hu0_lt : |u 0| < c₁ := lt_of_le_of_ne hu0_le hu0_eq
          exact hz_Wm.2 (Or.inl (hCut_m.2.2.2.2.1 ⟨u, ⟨hu0_lt, hlt⟩, rfl⟩))
      obtain ⟨hd1, hd2⟩ := hs19 (h_tilde u) hz_Wm
      rw [hinv_u] at hd1 hd2
      have hu2_cj : |u 2 - cj| < 7 / 8 := by
        have htri : |u 2 - cj| ≤ |u 2 - (Pi_m (h_tilde u)).2| + |(Pi_m (h_tilde u)).2 - cj| := by
          calc |u 2 - cj| = |(u 2 - (Pi_m (h_tilde u)).2) + ((Pi_m (h_tilde u)).2 - cj)| := by ring_nf
            _ ≤ |u 2 - (Pi_m (h_tilde u)).2| + |(Pi_m (h_tilde u)).2 - cj| := abs_add_le _ _
        rw [abs_sub_comm] at hd2
        linarith
      have hu2_abs : |u 2| < Rm - 1 := by
        have htri : |u 2| ≤ |cj| + |u 2 - cj| := by
          calc |u 2| = |cj + (u 2 - cj)| := by ring_nf
            _ ≤ |cj| + |u 2 - cj| := abs_add_le _ _
        linarith [hcj]
      have hu1_abs_ge : Rm - 1 / 16 ≤ |u 1| := by
        rcases max_choice (|u 1|) (|u 2|) with hmax | hmax
        · rwa [hmax] at hur_ge
        · rw [hmax] at hur_ge; linarith
      have hu1_ge_neg : -1 / 4 ≤ u 1 := by linarith [(abs_le.mp hd1).2]
      have hu1_nonneg : 0 ≤ u 1 := by
        by_contra hneg
        have habs : |u 1| = -u 1 := abs_of_neg (not_le.mp hneg)
        linarith
      have hu1_ge : Rm - 1 / 16 ≤ u 1 := by rwa [abs_of_nonneg hu1_nonneg] at hu1_abs_ge
      have hu1_le : u 1 ≤ Rm + 17 / 4 :=
        le_trans (le_abs_self _) (le_trans (le_max_left _ _) hur_le)
      have hPi1_pos : 0 < (Pi_m (h_tilde u)).1 := by linarith [(abs_le.mp hd1).1]
      exact ⟨hPi1_pos, ⟨u, ⟨hu0_le, hu1_ge, hu1_le, hu2_cj⟩, rfl⟩⟩
    clear hCut_m hCut_m1 hs19 hLeft_ht cells_Bm cells_Bm1 α_m_inv α_m1_inv

    have hPA_Ctwo : IsPiecewiseAffineMapOn C_two β_sh := hPL_Ctwo.1
    have hCont_β_Ctwo : ContinuousOn β_sh C_two := hPA_Ctwo.1
    have hCont_βinv_Ctwo : ContinuousOn β_sh_inv (β_sh '' C_two) := hPL_Ctwo.2.1.1
    have hLeft_β_Ctwo : ∀ x ∈ C_two, β_sh_inv (β_sh x) = x := hPL_Ctwo.2.2.2.2.1
    clear hPL_Ctwo
    have hInj_Ctwo : Set.InjOn β_sh C_two := by
      intro x₁ hx₁ x₂ hx₂ hEq
      calc x₁ = β_sh_inv (β_sh x₁) := (hLeft_β_Ctwo x₁ hx₁).symm
        _ = β_sh_inv (β_sh x₂) := by rw [hEq]
        _ = x₂ := hLeft_β_Ctwo x₂ hx₂

    have hComp_Ctwo : IsCompact C_two := by
      have hClosed : IsClosed C_two := by
        have hEq : C_two =
            {x : R3 | |x 0| ≤ c₁ + δ_x} ∩
            {x : R3 | Rm - 1 / 8 ≤ max (|x 1|) (|x 2|)} ∩
            {x : R3 | max (|x 1|) (|x 2|) ≤ Rm + 4 + 1 / 8} ∩
            ({x : R3 | c₁ - δ_x ≤ |x 0|} ∪
             {x : R3 | max (|x 1|) (|x 2|) ≤ Rm + 1 / 8} ∪
             {x : R3 | Rm + 4 - 1 / 8 ≤ max (|x 1|) (|x 2|)}) := by
          ext x
          simp only [C_two, shellCollarTwoDom, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
          tauto
        rw [hEq]
        exact (((isClosed_le (hCont_coord 0).abs continuous_const).inter
          (isClosed_le continuous_const hCont_max12)).inter
          (isClosed_le hCont_max12 continuous_const)).inter
          (((isClosed_le continuous_const (hCont_coord 0).abs).union
            (isClosed_le hCont_max12 continuous_const)).union
            (isClosed_le continuous_const hCont_max12))
      refine IsCompact.of_isClosed_subset (hCompactCube (Rm + 6) (by linarith)) hClosed ?_
      intro x hx i
      fin_cases i <;> dsimp
      · have := hx.1; linarith [hc₁_def, hδx_def, hη_pos, hη_lt, hRm_ge4]
      · have := le_trans (le_max_left (|x 1|) (|x 2|)) hx.2.2.1; linarith
      · have := le_trans (le_max_right (|x 1|) (|x 2|)) hx.2.2.1; linarith
    have hComp_Cpeel : IsCompact C_peel := by
      have hClosed : IsClosed C_peel := by
        have hEq : C_peel =
            {x : R3 | |x 0| ≤ c₁ + δ_x / 2} ∩
            {x : R3 | Rm - 1 / 16 ≤ max (|x 1|) (|x 2|)} ∩
            {x : R3 | max (|x 1|) (|x 2|) ≤ Rm + 4 + 1 / 16} ∩
            ({x : R3 | c₁ - δ_x / 4 ≤ |x 0|} ∪
             {x : R3 | max (|x 1|) (|x 2|) ≤ Rm + 1 / 32} ∪
             {x : R3 | Rm + 4 - 1 / 32 ≤ max (|x 1|) (|x 2|)}) := by
          ext x
          simp only [C_peel, emdPeelDom, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
          tauto
        rw [hEq]
        exact (((isClosed_le (hCont_coord 0).abs continuous_const).inter
          (isClosed_le continuous_const hCont_max12)).inter
          (isClosed_le hCont_max12 continuous_const)).inter
          (((isClosed_le continuous_const (hCont_coord 0).abs).union
            (isClosed_le hCont_max12 continuous_const)).union
            (isClosed_le continuous_const hCont_max12))
      refine IsCompact.of_isClosed_subset (hCompactCube (Rm + 6) (by linarith)) hClosed ?_
      intro x hx i
      fin_cases i <;> dsimp
      · have := hx.1; linarith [hc₁_def, hδx_def, hη_pos, hη_lt, hRm_ge4]
      · have := le_trans (le_max_left (|x 1|) (|x 2|)) hx.2.2.1; linarith
      · have := le_trans (le_max_right (|x 1|) (|x 2|)) hx.2.2.1; linarith
    have hSub_peel_two : C_peel ⊆ C_two := by
      intro x ⟨hx0, hlo, hhi, hdisj⟩
      refine ⟨by linarith, by linarith, by linarith, ?_⟩
      rcases hdisj with h1 | h2 | h3
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
    have hOpen_β_intCtwo : IsOpen (β_sh '' interior C_two) :=
      (_hPAOpen.1 C_two β_sh hComp_Ctwo hPA_Ctwo hInj_Ctwo).1
    have hOpenImg_Ctwo : ∀ V : Set R3, IsOpen V → V ⊆ interior C_two → IsOpen (β_sh '' V) := by
      intro V hOpenV hSubV
      have hCont_restr : ContinuousOn β_sh_inv (β_sh '' interior C_two) :=
        hCont_βinv_Ctwo.mono (Set.image_mono interior_subset)
      have hEq : β_sh '' V = (β_sh '' interior C_two) ∩ (β_sh_inv ⁻¹' V) := by
        ext z
        constructor
        · rintro ⟨x, hxV, rfl⟩
          exact ⟨⟨x, hSubV hxV, rfl⟩,
            by rw [Set.mem_preimage, hLeft_β_Ctwo x (interior_subset (hSubV hxV))]; exact hxV⟩
        · rintro ⟨⟨x, hxInt, rfl⟩, hzPre⟩
          rw [Set.mem_preimage, hLeft_β_Ctwo x (interior_subset hxInt)] at hzPre
          exact ⟨x, hzPre, rfl⟩
      rw [hEq]
      exact hCont_restr.isOpen_inter_preimage hOpen_β_intCtwo hOpenV

    have hPart_Cpeel_ex : ∃ cells_peel : List PolyCell3, IsPolyCellPartition C_peel cells_peel := by
      let S_pos := sqSlabAnn (c₁ - δ_x / 4) (c₁ + δ_x / 2) (Rm - 1 / 16) (Rm + 4 + 1 / 16)
      let S_neg := sqSlabAnn (-(c₁ + δ_x / 2)) (-(c₁ - δ_x / 4)) (Rm - 1 / 16) (Rm + 4 + 1 / 16)
      let S_in := sqSlabAnn (-(c₁ - δ_x / 4)) (c₁ - δ_x / 4) (Rm - 1 / 16) (Rm + 1 / 32)
      let S_out := sqSlabAnn (-(c₁ - δ_x / 4)) (c₁ - δ_x / 4) (Rm + 4 - 1 / 32) (Rm + 4 + 1 / 16)
      obtain ⟨L_pos, hP_pos⟩ := hSqAnnPart (c₁ - δ_x / 4) (c₁ + δ_x / 2)
        (Rm - 1 / 16) (Rm + 4 + 1 / 16) (by linarith) (by linarith) (by linarith)
      obtain ⟨L_neg, hP_neg⟩ := hSqAnnPart (-(c₁ + δ_x / 2)) (-(c₁ - δ_x / 4))
        (Rm - 1 / 16) (Rm + 4 + 1 / 16) (by linarith) (by linarith) (by linarith)
      obtain ⟨L_in, hP_in⟩ := hSqAnnPart (-(c₁ - δ_x / 4)) (c₁ - δ_x / 4)
        (Rm - 1 / 16) (Rm + 1 / 32) (by linarith) (by linarith) (by linarith)
      obtain ⟨L_out, hP_out⟩ := hSqAnnPart (-(c₁ - δ_x / 4)) (c₁ - δ_x / 4)
        (Rm + 4 - 1 / 32) (Rm + 4 + 1 / 16) (by linarith) (by linarith) (by linarith)
      have hDisj_pn : Disjoint (interior S_pos) (interior S_neg) := by
        refine Disjoint.mono interior_subset interior_subset (Set.disjoint_left.mpr fun x hxp hxn => ?_)
        linarith [hxp.1, hxn.2.1]
      have hDisj_io : Disjoint (interior S_in) (interior S_out) := by
        refine Disjoint.mono interior_subset interior_subset (Set.disjoint_left.mpr fun x hxi hxo => ?_)
        linarith [hxi.2.2.2, hxo.2.2.1]
      have hDisj_pn_io : Disjoint (interior (S_pos ∪ S_neg)) (interior (S_in ∪ S_out)) := by
        rw [Set.disjoint_left]
        intro y hypn hyio
        obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp isOpen_interior y hyio
        let d : ℝ := ε / 4
        have hd : 0 < d := by dsimp [d]; linarith
        let v : R3 := BraidClosure.mkR3 d 0 0
        have hv : ‖v‖ < ε := by
          have := hNorm_le_two_sup v d (le_of_lt hd) (fun j => by
            fin_cases j <;> simp [v, BraidClosure.mkR3, abs_of_pos hd, le_of_lt hd])
          dsimp [d] at this; linarith
        rcases interior_subset hypn with hp | hn
        · have hy_ge : c₁ - δ_x / 4 ≤ y 0 := hp.1
          have hy_plus : y + v ∈ S_in ∪ S_out := interior_subset (hb (by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv))
          have h_up : (y + v) 0 ≤ c₁ - δ_x / 4 := by
            rcases hy_plus with hi | ho <;> [exact hi.2.1; exact ho.2.1]
          change y 0 + d ≤ c₁ - δ_x / 4 at h_up
          linarith
        · have hy_le : y 0 ≤ -(c₁ - δ_x / 4) := hn.2.1
          have hy_minus : y - v ∈ S_in ∪ S_out := interior_subset (hb (by
            rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hv))
          have h_lo : -(c₁ - δ_x / 4) ≤ (y - v) 0 := by
            rcases hy_minus with hi | ho <;> [exact hi.1; exact ho.1]
          change -(c₁ - δ_x / 4) ≤ y 0 - d at h_lo
          linarith
      have hCpeel_eq : C_peel = (S_pos ∪ S_neg) ∪ (S_in ∪ S_out) := by
        ext x
        constructor
        · rintro ⟨hx0, hlo, hhi, hdisj⟩
          by_cases hx0_ge : c₁ - δ_x / 4 ≤ |x 0|
          · left
            rcases le_total 0 (x 0) with hp | hn
            · left; exact ⟨by rwa [abs_of_nonneg hp] at hx0_ge, (abs_le.mp hx0).2, hlo, hhi⟩
            · right; rw [abs_of_nonpos hn] at hx0_ge
              exact ⟨(abs_le.mp hx0).1, by linarith, hlo, hhi⟩
          · right
            have hx0_lt : |x 0| ≤ c₁ - δ_x / 4 := le_of_not_ge hx0_ge
            rcases hdisj with h1 | h2 | h3
            · exact absurd h1 hx0_ge
            · left; exact ⟨(abs_le.mp hx0_lt).1, (abs_le.mp hx0_lt).2, hlo, h2⟩
            · right; exact ⟨(abs_le.mp hx0_lt).1, (abs_le.mp hx0_lt).2, h3, hhi⟩
        · rintro ((hp | hn) | (hi | ho))
          · exact ⟨abs_le.mpr ⟨by linarith [hp.1], hp.2.1⟩, hp.2.2.1, hp.2.2.2,
              Or.inl (by linarith [hp.1, le_abs_self (x 0)])⟩
          · exact ⟨abs_le.mpr ⟨hn.1, by linarith [hn.2.1]⟩, hn.2.2.1, hn.2.2.2,
              Or.inl (by linarith [hn.2.1, neg_le_abs (x 0)])⟩
          · exact ⟨abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2.1]⟩, hi.2.2.1,
              by linarith [hi.2.2.2], Or.inr (Or.inl hi.2.2.2)⟩
          · exact ⟨abs_le.mpr ⟨by linarith [ho.1], by linarith [ho.2.1]⟩,
              by linarith [ho.2.2.1], ho.2.2.2, Or.inr (Or.inr ho.2.2.1)⟩
      rw [hCpeel_eq]
      exact ⟨_, hAppendPart hDisj_pn_io
        (hAppendPart hDisj_pn hP_pos hP_neg)
        (hAppendPart hDisj_io hP_in hP_out)⟩
    obtain ⟨cells_peel, hPart_Cpeel⟩ := hPart_Cpeel_ex

    let V_bdry : Set R3 :=
      {y : R3 | |y 0| < c₁ + δ_x / 2 ∧
        Rm - 1 / 16 < max (|y 1|) (|y 2|) ∧ max (|y 1|) (|y 2|) < Rm + 4 + 1 / 16 ∧
        (c₁ - δ_x / 4 < |y 0| ∨ max (|y 1|) (|y 2|) < Rm + 1 / 32 ∨
          Rm + 4 - 1 / 32 < max (|y 1|) (|y 2|))}
    have hOpen_Vbdry : IsOpen V_bdry := by
      have hEq : V_bdry =
          {y : R3 | |y 0| < c₁ + δ_x / 2} ∩
          {y : R3 | Rm - 1 / 16 < max (|y 1|) (|y 2|)} ∩
          {y : R3 | max (|y 1|) (|y 2|) < Rm + 4 + 1 / 16} ∩
          ({y : R3 | c₁ - δ_x / 4 < |y 0|} ∪
           {y : R3 | max (|y 1|) (|y 2|) < Rm + 1 / 32} ∪
           {y : R3 | Rm + 4 - 1 / 32 < max (|y 1|) (|y 2|)}) := by
        ext y
        simp only [V_bdry, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
        tauto
      rw [hEq]
      exact (((isOpen_lt (hCont_coord 0).abs continuous_const).inter
        (isOpen_lt continuous_const hCont_max12)).inter
        (isOpen_lt hCont_max12 continuous_const)).inter
        (((isOpen_lt continuous_const (hCont_coord 0).abs).union
          (isOpen_lt hCont_max12 continuous_const)).union
          (isOpen_lt continuous_const hCont_max12))
    have hVbdry_sub_int : V_bdry ⊆ interior C_peel := by
      refine interior_maximal (fun y ⟨h0, hlo, hhi, hdisj⟩ => ?_) hOpen_Vbdry
      refine ⟨le_of_lt h0, le_of_lt hlo, le_of_lt hhi, ?_⟩
      rcases hdisj with h1 | h2 | h3
      · exact Or.inl (le_of_lt h1)
      · exact Or.inr (Or.inl (le_of_lt h2))
      · exact Or.inr (Or.inr (le_of_lt h3))

    have hWcore_sub_intWm : W_core ⊆ interior W_m := by
      intro z ⟨hz_Wm, hz_not_peel⟩
      by_contra hz_not_int
      have hz_bdry : z ∈ W_m \ interior W_m := ⟨hz_Wm, hz_not_int⟩
      rw [hBdry_Wm] at hz_bdry
      apply hz_not_peel
      rcases hz_bdry with (⟨x, ⟨hx0, hxr⟩, rfl⟩ | ⟨x, ⟨hx0, hxr⟩, rfl⟩) | ⟨x, ⟨hx0, hlo, hhi⟩, rfl⟩
      · have hx_sh : x ∈ shellCollarDom c₁ δ_x Rm :=
          ⟨⟨hx0, le_of_eq hxr.symm, by linarith⟩, Or.inr (Or.inl (by linarith))⟩
        rw [← hs13 x hx_sh hxr]
        refine ⟨x, hVbdry_sub_int ⟨by linarith, by linarith, by linarith, ?_⟩, rfl⟩
        exact Or.inr (Or.inl (by linarith))
      · have hx_sh : x ∈ shellCollarDom c₁ δ_x Rm :=
          ⟨⟨hx0, by linarith, le_of_eq hxr⟩, Or.inr (Or.inr (by linarith))⟩
        rw [← hs14 x hx_sh hxr]
        refine ⟨x, hVbdry_sub_int ⟨by linarith, by linarith, by linarith, ?_⟩, rfl⟩
        exact Or.inr (Or.inr (by linarith))
      · have hx_sh : x ∈ shellCollarDom c₁ δ_x Rm :=
          ⟨⟨le_of_eq hx0, hlo, hhi⟩, Or.inl (by linarith)⟩
        rw [← hs12 x hx_sh hx0]
        refine ⟨x, hVbdry_sub_int ⟨by linarith, by linarith, by linarith, ?_⟩, rfl⟩
        exact Or.inl (by linarith)
    clear hBdry_Wm hs12 hs13 hs14

    let O_out : Set R3 := interior W_m \ (β_sh '' C_peel)
    have hOpen_Oout : IsOpen O_out :=
      isOpen_interior.sdiff (hComp_Cpeel.image_of_continuousOn (hCont_β_Ctwo.mono hSub_peel_two)).isClosed
    have hOout_sub_intWcore : O_out ⊆ interior W_core :=
      interior_maximal
        (fun z ⟨hz_int, hz_not⟩ => ⟨interior_subset hz_int,
          fun h => hz_not (Set.image_mono interior_subset h)⟩)
        hOpen_Oout
    have hRegClosed_Wcore : W_core ⊆ closure (interior W_core) := by
      intro z hz
      have hz_intWm : z ∈ interior W_m := hWcore_sub_intWm hz
      by_cases hz_peel : z ∈ β_sh '' C_peel
      · rcases hz_peel with ⟨x, hx_peel, rfl⟩
        have hx_two : x ∈ C_two := hSub_peel_two hx_peel
        have hx_sh_img : β_sh x ∈ β_sh '' shellCollarDom c₁ δ_x Rm := by
          rw [← hInter_Ctwo]
          exact ⟨hz.1, ⟨x, hx_two, rfl⟩⟩
        rcases hx_sh_img with ⟨x', hx'_sh, hEq_β⟩
        have hx'_two : x' ∈ C_two :=
          ⟨by linarith [hx'_sh.1.1], by linarith [hx'_sh.1.2.1], by linarith [hx'_sh.1.2.2], hx'_sh.2⟩
        have hx_eq : x' = x := hInj_Ctwo hx'_two hx_two hEq_β
        rw [hx_eq] at hx'_sh
        have hx_not_bdry : ¬ (|x 0| = c₁ ∨ max (|x 1|) (|x 2|) = Rm ∨ max (|x 1|) (|x 2|) = Rm + 4) := by
          rw [← hs15 x hx'_sh]
          intro h; exact h.2 hz_intWm
        push_neg at hx_not_bdry
        have hx0_lt : |x 0| < c₁ := lt_of_le_of_ne hx'_sh.1.1 hx_not_bdry.1
        have hxr_gt : Rm < max (|x 1|) (|x 2|) := lt_of_le_of_ne hx'_sh.1.2.1 hx_not_bdry.2.1.symm
        have hxr_lt : max (|x 1|) (|x 2|) < Rm + 4 := lt_of_le_of_ne hx'_sh.1.2.2 hx_not_bdry.2.2
        have hx_not_V : x ∉ V_bdry := fun hxV => hz.2 ⟨x, hVbdry_sub_int hxV, rfl⟩
        have hx_keep : |x 0| ≤ c₁ - δ_x / 4 ∧
            Rm + 1 / 32 ≤ max (|x 1|) (|x 2|) ∧ max (|x 1|) (|x 2|) ≤ Rm + 4 - 1 / 32 := by
          by_contra hnot
          apply hx_not_V
          refine ⟨by linarith, by linarith, by linarith, ?_⟩
          by_contra hnone
          push_neg at hnone
          exact hnot ⟨hnone.1, hnone.2.1, hnone.2.2⟩
        let r : ℝ := max (|x 1|) (|x 2|)
        have hr_pos : 0 < r := by dsimp [r]; linarith
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨δ, hδ, hContBall⟩ := Metric.continuousOn_iff.mp hCont_β_Ctwo x hx_two ε hε
        let t : ℝ := min (min (δ_x / 4) (1 / 32)) (δ / (16 * (Rm + 6)))
        have ht_pos : 0 < t :=
          lt_min (lt_min (by linarith) (by norm_num)) (div_pos hδ (by linarith))
        have ht_lt1 : t < 1 := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by norm_num)
        let lam : ℝ := 1 - t + t * ((Rm + 2) / r)
        have hlam_pos : 0 < lam := by
          dsimp [lam]
          have hpos2 : 0 < t * ((Rm + 2) / r) := mul_pos ht_pos (div_pos (by linarith) hr_pos)
          linarith
        let u_t : R3 := BraidClosure.mkR3 ((1 - t) * x 0) (lam * x 1) (lam * x 2)
        have hut_max : max (|u_t 1|) (|u_t 2|) = (1 - t) * r + t * (Rm + 2) := by
          change max (|lam * x 1|) (|lam * x 2|) = (1 - t) * r + t * (Rm + 2)
          rw [abs_mul, abs_mul, abs_of_pos hlam_pos, ← mul_max_of_nonneg _ _ (le_of_lt hlam_pos)]
          change lam * r = (1 - t) * r + t * (Rm + 2)
          dsimp [lam]
          have hr_ne : r ≠ 0 := ne_of_gt hr_pos
          field_simp
        have hut0_abs : |u_t 0| = (1 - t) * |x 0| := by
          change |(1 - t) * x 0| = (1 - t) * |x 0|
          rw [abs_mul, abs_of_pos (by linarith)]
        have hut_not_peel : u_t ∉ C_peel := by
          intro hut_p
          have h0_lt : |u_t 0| < c₁ - δ_x / 4 := by
            rw [hut0_abs]; nlinarith [hx_keep.1, hc₁_qtr_pos, ht_pos]
          have hlo_gt : Rm + 1 / 32 < max (|u_t 1|) (|u_t 2|) := by
            rw [hut_max]; nlinarith [hx_keep.2.1, ht_pos]
          have hhi_lt : max (|u_t 1|) (|u_t 2|) < Rm + 4 - 1 / 32 := by
            rw [hut_max]; nlinarith [hx_keep.2.2, ht_pos]
          rcases hut_p.2.2.2 with h1 | h2 | h3 <;> linarith
        have hut_sh : u_t ∈ shellCollarDom c₁ δ_x Rm := by
          have ht_le_dx : t ≤ δ_x / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
          have ht_le_32 : t ≤ 1 / 32 := le_trans (min_le_left _ _) (min_le_right _ _)
          have hu0_le : |u_t 0| ≤ c₁ := by rw [hut0_abs]; nlinarith [hx_keep.1, ht_pos, hδx_pos]
          have hur_ge : Rm ≤ max (|u_t 1|) (|u_t 2|) := by rw [hut_max]; nlinarith [hx_keep.2.1, ht_pos]
          have hur_le : max (|u_t 1|) (|u_t 2|) ≤ Rm + 4 := by rw [hut_max]; nlinarith [hx_keep.2.2, ht_pos]
          refine ⟨⟨hu0_le, hur_ge, hur_le⟩, ?_⟩
          rcases hx_peel.2.2.2 with h1 | h2 | h3
          · left
            have hx0_eq : |x 0| = c₁ - δ_x / 4 := le_antisymm hx_keep.1 h1
            rw [hut0_abs, hx0_eq]
            have hc1_le1 : c₁ - δ_x / 4 ≤ 1 := by dsimp [c₁, δ_x]; linarith
            nlinarith
          · right; left
            have hr_eq : r = Rm + 1 / 32 := le_antisymm h2 hx_keep.2.1
            rw [hut_max, hr_eq]; linarith
          · right; right
            have hr_eq : r = Rm + 4 - 1 / 32 := le_antisymm hx_keep.2.2 h3
            rw [hut_max, hr_eq]; linarith
        have hut_two : u_t ∈ C_two :=
          ⟨by linarith [hut_sh.1.1], by linarith [hut_sh.1.2.1], by linarith [hut_sh.1.2.2], hut_sh.2⟩
        have hut_intWm : β_sh u_t ∈ interior W_m := by
          have hmem_Wm : β_sh u_t ∈ W_m := hSub_Csh_Wm ⟨u_t, hut_sh, rfl⟩
          by_contra hnot_int
          have hbdry : β_sh u_t ∈ W_m \ interior W_m := ⟨hmem_Wm, hnot_int⟩
          rw [hs15 u_t hut_sh] at hbdry
          have hu0_lt : |u_t 0| < c₁ := by rw [hut0_abs]; nlinarith [hx_keep.1, ht_pos, hδx_pos]
          have hur_gt : Rm < max (|u_t 1|) (|u_t 2|) := by rw [hut_max]; nlinarith [hx_keep.2.1, ht_pos]
          have hur_lt : max (|u_t 1|) (|u_t 2|) < Rm + 4 := by rw [hut_max]; nlinarith [hx_keep.2.2, ht_pos]
          rcases hbdry with h1 | h2 | h3 <;> linarith
        have hβut_Oout : β_sh u_t ∈ O_out := by
          refine ⟨hut_intWm, ?_⟩
          rintro ⟨y, hy_peel, hEq⟩
          have hy_eq : y = u_t := hInj_Ctwo (hSub_peel_two hy_peel) hut_two hEq
          exact hut_not_peel (hy_eq ▸ hy_peel)
        have hdist_ut : dist u_t x < δ := by
          rw [dist_eq_norm]
          have hlam_diff : |lam - 1| * r = t * |Rm + 2 - r| := by
            have h1 : (lam - 1) * r = t * (Rm + 2 - r) := by
              dsimp [lam]; have hr_ne : r ≠ 0 := ne_of_gt hr_pos; field_simp; ring
            calc |lam - 1| * r = |(lam - 1) * r| := by rw [abs_mul, abs_of_pos hr_pos]
              _ = |t * (Rm + 2 - r)| := by rw [h1]
              _ = t * |Rm + 2 - r| := by rw [abs_mul, abs_of_pos ht_pos]
          have hrm_diff : |Rm + 2 - r| ≤ 2 :=
            abs_le.mpr ⟨by dsimp [r] at *; linarith [hx_keep.2.2], by dsimp [r] at *; linarith [hx_keep.2.1]⟩
          have hsup : ∀ i : Fin 3, |(u_t - x) i| ≤ 2 * t := by
            intro i
            fin_cases i
            · change |(1 - t) * x 0 - x 0| ≤ 2 * t
              have : (1 - t) * x 0 - x 0 = -t * x 0 := by ring
              rw [this, abs_mul, abs_neg, abs_of_pos ht_pos]
              have hx0_le1 : |x 0| ≤ 1 := by dsimp [c₁] at hx0_lt; linarith
              nlinarith
            · change |lam * x 1 - x 1| ≤ 2 * t
              have : lam * x 1 - x 1 = (lam - 1) * x 1 := by ring
              rw [this, abs_mul]
              have hx1_le_r : |x 1| ≤ r := le_max_left _ _
              nlinarith [abs_nonneg (lam - 1), hlam_diff, hrm_diff]
            · change |lam * x 2 - x 2| ≤ 2 * t
              have : lam * x 2 - x 2 = (lam - 1) * x 2 := by ring
              rw [this, abs_mul]
              have hx2_le_r : |x 2| ≤ r := le_max_right _ _
              nlinarith [abs_nonneg (lam - 1), hlam_diff, hrm_diff]
          have hnorm_le : ‖u_t - x‖ ≤ 2 * (2 * t) := hNorm_le_two_sup (u_t - x) (2 * t) (by linarith) hsup
          have ht_le_d : t ≤ δ / (16 * (Rm + 6)) := min_le_right _ _
          have hmul : t * (16 * (Rm + 6)) ≤ δ := (le_div_iff₀ (by linarith)).mp ht_le_d
          nlinarith
        exact ⟨β_sh u_t, hOout_sub_intWcore hβut_Oout, by
          rw [dist_comm]; exact hContBall u_t hut_two hdist_ut⟩
      · exact subset_closure (hOout_sub_intWcore ⟨hz_intWm, hz_peel⟩)

    obtain ⟨hComp_Wcore, cells_core, hPart_Wcore⟩ :=
      _hPAOpen.2.2.2 W_m C_two C_peel cells_Wm cells_peel β_sh
        hComp_Wm hPart_Wm hComp_Ctwo hPA_Ctwo hInj_Ctwo
        hComp_Cpeel hSub_peel_two hPart_Cpeel hRegClosed_Wcore

    have hFrameExcl : ∀ w ∈ cubeFrame316, 1 / 2 < max (|w 0|) (|w 1|) →
        β_sh (emdTroughFwd c₁ δ_x Rm cj w) ∉ W_core := by
      intro w ⟨_, hw01_le1, hw2_le⟩ hw_gt hmem
      apply hmem.2
      let xw := emdTroughFwd c₁ δ_x Rm cj w
      have hw0_le1 : |w 0| ≤ 1 := le_trans (le_max_left _ _) hw01_le1
      have hw1_le1 : |w 1| ≤ 1 := le_trans (le_max_right _ _) hw01_le1
      have hb0 := hemdOdd_bounds (a₁ := c₁ - δ_x / 2) (a₂ := c₁ - δ_x / 4) (a₃ := c₁)
        (by dsimp [c₁, δ_x]; linarith) (by linarith) (by linarith) hw0_le1
      have hb1 := hemdOdd_bounds (a₁ := 31 / 16) (a₂ := 63 / 32) (a₃ := 2)
        (by norm_num) (by norm_num) (by norm_num) hw1_le1
      let d₁ := emdPl3Odd (31 / 16) (63 / 32) 2 (w 1)
      have hxw0 : xw 0 = emdPl3Odd (c₁ - δ_x / 2) (c₁ - δ_x / 4) c₁ (w 0) := rfl
      have hxw1 : xw 1 = Rm + 2 + d₁ := rfl
      have hxw2 : xw 2 = cj + w 2 := rfl
      have hd1_le2 : -2 ≤ d₁ ∧ d₁ ≤ 2 := abs_le.mp hb1.1
      have hxw1_ge : Rm ≤ xw 1 := by rw [hxw1]; linarith
      have hxw1_le : xw 1 ≤ Rm + 4 := by rw [hxw1]; linarith
      have hxw2_abs : |xw 2| < Rm := by
        rw [hxw2]
        have h1 : |cj + w 2| ≤ |cj| + |w 2| := abs_add_le _ _
        linarith [hcj, hw2_le]
      have hmax_xw : max (|xw 1|) (|xw 2|) = xw 1 := by
        rw [abs_of_nonneg (by linarith : 0 ≤ xw 1)]
        exact max_eq_left (by linarith)
      refine ⟨xw, hVbdry_sub_int ⟨?_, ?_, ?_, ?_⟩, rfl⟩
      · rw [hxw0]; linarith [hb0.1]
      · rw [hmax_xw]; linarith
      · rw [hmax_xw]; linarith
      · rw [lt_max_iff] at hw_gt
        rcases hw_gt with hw0_half | hw1_half
        · left; rw [hxw0]; exact hb0.2 hw0_half
        · right
          have hd1_gt : 63 / 32 < |d₁| := hb1.2 hw1_half
          rw [hmax_xw, hxw1]
          rcases lt_abs.mp hd1_gt with hd1_pos | hd1_neg
          · right; linarith
          · left; linarith

    refine ⟨hComp_Ctwo, hPA_Ctwo, hInj_Ctwo, hGPA_Pi1, hGPA_Pi2,
      ⟨cells_core, hComp_Wcore, hPart_Wcore⟩, hWcore_sub_intWm, hFrameExcl, hEastConfine, ?_⟩
    clear _hPAOpen hComp_Wm hPart_Wm hComp_Wcore hPart_Wcore hPart_Cpeel hRegClosed_Wcore
      hFrameExcl hEastConfine hGPA_Pi1 hGPA_Pi2
    intro t_minus t_plus ht_minus ht_plus M_slice a b
    have hLt_ab : ∀ i : Fin 3, a i < b i := by
      intro i; fin_cases i <;> dsimp [a, b, BraidClosure.mkR3] <;> linarith [ht_minus.2, ht_plus.1]
    refine ⟨hLt_ab, ?_⟩
    intro z₀ hz₀_M hz₀_bdryWcore
    have hz₀_Wcore : z₀ ∈ W_core := hz₀_bdryWcore.1
    have hz₀_intWm : z₀ ∈ interior W_m := hWcore_sub_intWm hz₀_Wcore
    have hz₀_in_Cpeel : z₀ ∈ β_sh '' C_peel := by
      by_contra hz_not
      exact hz₀_bdryWcore.2 (hOout_sub_intWcore ⟨hz₀_intWm, hz_not⟩)
    rcases hz₀_in_Cpeel with ⟨x_star, hx_peel, hβ_xstar⟩
    let U_dom : Set R3 :=
      {x : R3 | |x 0| < c₁ ∧ Rm < x 1 ∧ x 1 < Rm + 4 ∧ |x 2| < Rm - 1 ∧
        (c₁ - δ_x / 2 < |x 0| ∨ x 1 < Rm + 1 / 16 ∨ Rm + 4 - 1 / 16 < x 1)}
    have hOpen_Udom : IsOpen U_dom := by
      have hEq : U_dom =
          {x : R3 | |x 0| < c₁} ∩
          {x : R3 | Rm < x 1} ∩
          {x : R3 | x 1 < Rm + 4} ∩
          {x : R3 | |x 2| < Rm - 1} ∩
          ({x : R3 | c₁ - δ_x / 2 < |x 0|} ∪
           {x : R3 | x 1 < Rm + 1 / 16} ∪
           {x : R3 | Rm + 4 - 1 / 16 < x 1}) := by
        ext x
        simp only [U_dom, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
        tauto
      rw [hEq]
      exact ((((isOpen_lt (hCont_coord 0).abs continuous_const).inter
        (isOpen_lt continuous_const (hCont_coord 1))).inter
        (isOpen_lt (hCont_coord 1) continuous_const)).inter
        (isOpen_lt (hCont_coord 2).abs continuous_const)).inter
        (((isOpen_lt continuous_const (hCont_coord 0).abs).union
          (isOpen_lt (hCont_coord 1) continuous_const)).union
          (isOpen_lt continuous_const (hCont_coord 1)))
    have hUdom_max : ∀ x ∈ U_dom, max (|x 1|) (|x 2|) = x 1 := by
      intro x ⟨_, hx1_gt, _, hx2_lt, _⟩
      rw [abs_of_pos (by linarith : 0 < x 1)]
      exact max_eq_left (by linarith)
    have hUdom_sub_Cin : U_dom ⊆ shellCollarInnerDom c₁ δ_x Rm := by
      intro x hx
      have hm := hUdom_max x hx
      obtain ⟨hx0, hx1_gt, hx1_lt, _, hdisj⟩ := hx
      refine ⟨⟨le_of_lt hx0, by rw [hm]; linarith, by rw [hm]; linarith⟩, ?_⟩
      rw [hm]
      rcases hdisj with h1 | h2 | h3
      · exact Or.inl (le_of_lt h1)
      · exact Or.inr (Or.inl (le_of_lt h2))
      · exact Or.inr (Or.inr (le_of_lt h3))
    have hUdom_sub_Csh : U_dom ⊆ shellCollarDom c₁ δ_x Rm := by
      intro x hx
      obtain ⟨hshell, hdisj⟩ := hUdom_sub_Cin hx
      refine ⟨hshell, ?_⟩
      rcases hdisj with h1 | h2 | h3
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
    have hUdom_sub_intCtwo : U_dom ⊆ interior C_two := by
      refine interior_maximal (fun x hx => ?_) hOpen_Udom
      obtain ⟨hshell, hdisj⟩ := hUdom_sub_Csh hx
      exact ⟨by linarith [hshell.1], by linarith [hshell.2.1], by linarith [hshell.2.2], hdisj⟩
    have hx_two : x_star ∈ C_two := hSub_peel_two hx_peel
    have hx_sh : x_star ∈ shellCollarDom c₁ δ_x Rm := by
      have hmem : β_sh x_star ∈ β_sh '' shellCollarDom c₁ δ_x Rm := by
        rw [← hInter_Ctwo]
        exact ⟨by rw [hβ_xstar]; exact hz₀_Wcore.1, ⟨x_star, hx_two, rfl⟩⟩
      rcases hmem with ⟨x', hx'_sh, hEq⟩
      have hx'_two : x' ∈ C_two :=
        ⟨by linarith [hx'_sh.1.1], by linarith [hx'_sh.1.2.1], by linarith [hx'_sh.1.2.2], hx'_sh.2⟩
      rwa [← hInj_Ctwo hx'_two hx_two hEq]
    have hx_not_bdry : ¬ (|x_star 0| = c₁ ∨ max (|x_star 1|) (|x_star 2|) = Rm ∨
        max (|x_star 1|) (|x_star 2|) = Rm + 4) := by
      rw [← hs15 x_star hx_sh, hβ_xstar]
      intro h; exact h.2 hz₀_intWm
    push_neg at hx_not_bdry
    have hx0_lt : |x_star 0| < c₁ := lt_of_le_of_ne hx_sh.1.1 hx_not_bdry.1
    have hxr_gt : Rm < max (|x_star 1|) (|x_star 2|) :=
      lt_of_le_of_ne hx_sh.1.2.1 hx_not_bdry.2.1.symm
    have hxr_lt : max (|x_star 1|) (|x_star 2|) < Rm + 4 :=
      lt_of_le_of_ne hx_sh.1.2.2 hx_not_bdry.2.2
    have hx_Cin : x_star ∈ shellCollarInnerDom c₁ δ_x Rm := by
      refine ⟨hx_sh.1, ?_⟩
      rcases hx_peel.2.2.2 with h1 | h2 | h3
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
    have hPi_xstar : Pi_m z₀ = (x_star 1, x_star 2) := by
      rw [← hβ_xstar]; exact hs18 x_star hx_Cin
    have hx1_nn : 0 ≤ x_star 1 := by
      have h := hz₀_M.2.1; rwa [hPi_xstar] at h
    have hx2_lo : t_minus ≤ x_star 2 := by
      have h := hz₀_M.2.2.1; rwa [hPi_xstar] at h
    have hx2_hi : x_star 2 ≤ t_plus := by
      have h := hz₀_M.2.2.2; rwa [hPi_xstar] at h
    have hx2_abs_lt : |x_star 2| < Rm - 1 := by
      have hcj_lo : -(Rm - 2) ≤ cj ∧ cj ≤ Rm - 2 := abs_le.mp hcj
      exact abs_lt.mpr ⟨by linarith [ht_minus.1], by linarith [ht_plus.2]⟩
    have hmax_xstar : max (|x_star 1|) (|x_star 2|) = x_star 1 := by
      have hmax_eq : max (|x_star 1|) (|x_star 2|) = |x_star 1| := by
        rcases max_choice (|x_star 1|) (|x_star 2|) with hm | hm
        · exact hm
        · exfalso; rw [hm] at hxr_gt; linarith
      exact hmax_eq.trans (abs_of_nonneg hx1_nn)
    have hx_Udom : x_star ∈ U_dom := by
      refine ⟨hx0_lt, by rwa [← hmax_xstar], by rwa [← hmax_xstar], hx2_abs_lt, ?_⟩
      rcases hx_peel.2.2.2 with h1 | h2 | h3
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by rw [hmax_xstar] at h2; linarith))
      · exact Or.inr (Or.inr (by rw [hmax_xstar] at h3; linarith))
    have hUdom_not_intPeel : ∀ x ∈ U_dom,
        x ∉ interior C_peel ↔
          (|x 0| ≤ c₁ - δ_x / 4 ∧ Rm + 1 / 32 ≤ x 1 ∧ x 1 ≤ Rm + 4 - 1 / 32) := by
      intro x hx
      have hm := hUdom_max x hx
      constructor
      · intro hx_not_int
        have hx_not_V : x ∉ V_bdry := fun hxV => hx_not_int (hVbdry_sub_int hxV)
        by_contra hnot
        apply hx_not_V
        refine ⟨by linarith [hx.1], by rw [hm]; linarith [hx.2.1], by rw [hm]; linarith [hx.2.2.1], ?_⟩
        rw [hm]
        by_contra hnone
        push_neg at hnone
        exact hnot ⟨hnone.1, hnone.2.1, hnone.2.2⟩
      · rintro ⟨hx0_le, hx1_ge, hx1_le⟩ hx_int
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
        let t : ℝ := min (1 / 2) (ε / (8 * (Rm + 6)))
        have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by linarith))
        have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
        let yt : R3 := BraidClosure.mkR3 ((1 - t) * x 0) ((1 - t) * x 1 + t * (Rm + 2)) (x 2)
        have hdist : dist yt x < ε := by
          rw [dist_eq_norm]
          have hsup : ∀ i : Fin 3, |(yt - x) i| ≤ 2 * t := by
            intro i; fin_cases i
            · change |(1 - t) * x 0 - x 0| ≤ 2 * t
              have : (1 - t) * x 0 - x 0 = -t * x 0 := by ring
              rw [this, abs_mul, abs_neg, abs_of_pos ht_pos]
              have hx0_le1 : |x 0| ≤ 1 := by have := hx.1; dsimp [c₁] at this; linarith
              nlinarith
            · change |(1 - t) * x 1 + t * (Rm + 2) - x 1| ≤ 2 * t
              have : (1 - t) * x 1 + t * (Rm + 2) - x 1 = t * (Rm + 2 - x 1) := by ring
              rw [this, abs_mul, abs_of_pos ht_pos]
              have hdiff : |Rm + 2 - x 1| ≤ 2 :=
                abs_le.mpr ⟨by linarith [hx1_le], by linarith [hx1_ge]⟩
              nlinarith
            · change |x 2 - x 2| ≤ 2 * t; rw [sub_self, abs_zero]; linarith
          have hn := hNorm_le_two_sup (yt - x) (2 * t) (by linarith) hsup
          have ht_le_e : t ≤ ε / (8 * (Rm + 6)) := min_le_right _ _
          have hmul : t * (8 * (Rm + 6)) ≤ ε := (le_div_iff₀ (by linarith)).mp ht_le_e
          nlinarith
        have hyt_peel : yt ∈ C_peel := interior_subset (hBall hdist)
        have hyt0 : |yt 0| < c₁ - δ_x / 4 := by
          change |(1 - t) * x 0| < c₁ - δ_x / 4
          rw [abs_mul, abs_of_pos (by linarith)]
          nlinarith
        have hyt1_gt : Rm + 1 / 32 < yt 1 := by
          change Rm + 1 / 32 < (1 - t) * x 1 + t * (Rm + 2); nlinarith
        have hyt1_lt : yt 1 < Rm + 4 - 1 / 32 := by
          change (1 - t) * x 1 + t * (Rm + 2) < Rm + 4 - 1 / 32; nlinarith
        have hyt_max : max (|yt 1|) (|yt 2|) = yt 1 := by
          have hyt2 : |yt 2| < Rm - 1 := hx.2.2.2.1
          rw [abs_of_pos (by linarith : 0 < yt 1)]
          exact max_eq_left (by linarith)
        rcases hyt_peel.2.2.2 with h1 | h2 | h3 <;>
          [linarith; (rw [hyt_max] at h2; linarith); (rw [hyt_max] at h3; linarith)]
    have hLoc_eq : ∀ x ∈ U_dom, β_sh x ∈ M_slice ↔ x ∈ closedBox3 a b := by
      intro x hx
      have hx_Cin' : x ∈ shellCollarInnerDom c₁ δ_x Rm := hUdom_sub_Cin hx
      have hx_Csh' : x ∈ shellCollarDom c₁ δ_x Rm := hUdom_sub_Csh hx
      have hx_Ctwo' : x ∈ C_two := interior_subset (hUdom_sub_intCtwo hx)
      have hβ_Wm : β_sh x ∈ W_m := hSub_Csh_Wm ⟨x, hx_Csh', rfl⟩
      have hPi_x : Pi_m (β_sh x) = (x 1, x 2) := hs18 x hx_Cin'
      have hβ_Wcore_iff : β_sh x ∈ W_core ↔
          (|x 0| ≤ c₁ - δ_x / 4 ∧ Rm + 1 / 32 ≤ x 1 ∧ x 1 ≤ Rm + 4 - 1 / 32) := by
        rw [← hUdom_not_intPeel x hx]
        constructor
        · intro h hx_int
          exact h.2 ⟨x, hx_int, rfl⟩
        · intro hx_not_int
          refine ⟨hβ_Wm, ?_⟩
          rintro ⟨y, hy_int, hEq⟩
          have hy_two : y ∈ C_two := hSub_peel_two (interior_subset hy_int)
          exact hx_not_int (hInj_Ctwo hy_two hx_Ctwo' hEq ▸ hy_int)
      dsimp [M_slice, emdSliceSet]
      change (β_sh x ∈ W_core ∧ 0 ≤ (Pi_m (β_sh x)).1 ∧
        t_minus ≤ (Pi_m (β_sh x)).2 ∧ (Pi_m (β_sh x)).2 ≤ t_plus) ↔ x ∈ closedBox3 a b
      rw [hβ_Wcore_iff, hPi_x]
      constructor
      · rintro ⟨⟨hx0_le, hx1_ge, hx1_le⟩, _, hx2_ge, hx2_le⟩ i
        fin_cases i <;> dsimp [a, b, BraidClosure.mkR3]
        · exact abs_le.mp hx0_le
        · exact ⟨hx1_ge, hx1_le⟩
        · exact ⟨hx2_ge, hx2_le⟩
      · intro hbox
        have h0 := hbox 0; have h1 := hbox 1; have h2 := hbox 2
        dsimp [a, b, BraidClosure.mkR3] at h0 h1 h2
        exact ⟨⟨abs_le.mpr h0, h1.1, h1.2⟩, by linarith [h1.1], h2.1, h2.2⟩
    have hxstar_cl : x_star ∈ closedBox3 a b :=
      (hLoc_eq x_star hx_Udom).mp (by rwa [hβ_xstar])
    have hxstar_not_open : x_star ∉ openBox3 a b := by
      intro hx_open
      let V_int : Set R3 := U_dom ∩ openBox3 a b
      have hOpen_Vint : IsOpen V_int := hOpen_Udom.inter (hOpenBox a b)
      have hSub_Vint : V_int ⊆ interior C_two := Set.inter_subset_left.trans hUdom_sub_intCtwo
      have hOpen_img : IsOpen (β_sh '' V_int) := hOpenImg_Ctwo V_int hOpen_Vint hSub_Vint
      have hImg_sub_Wcore : β_sh '' V_int ⊆ W_core := by
        rintro _ ⟨x, ⟨hxU, hxOp⟩, rfl⟩
        have hxCl : x ∈ closedBox3 a b := fun i => ⟨le_of_lt (hxOp i).1, le_of_lt (hxOp i).2⟩
        exact ((hLoc_eq x hxU).mpr hxCl).1
      have hz₀_in_int : z₀ ∈ interior W_core := by
        refine interior_maximal hImg_sub_Wcore hOpen_img ?_
        exact ⟨x_star, ⟨hx_Udom, hx_open⟩, hβ_xstar⟩
      exact hz₀_bdryWcore.2 hz₀_in_int
    exact ⟨U_dom, x_star, hβ_xstar, hOpen_Udom, hUdom_sub_intCtwo,
      ⟨hxstar_cl, hxstar_not_open⟩, hx_Udom, hLoc_eq⟩

  
  
  
  clear hCut_m hCut_m1 hShell
  obtain ⟨hComp_Ctwo, hPA_Ctwo, hInj_Ctwo, hGPA_Pi1, hGPA_Pi2,
    ⟨cells_core, hComp_Wcore, hPart_Wcore⟩, hWcore_sub_intWm,
    hFrameExcl, hEastConfine, hCollarRed⟩ := hPillar1
  obtain ⟨t_minus, t_plus, ht_minus, ht_plus, hWallChart⟩ :=
    hPillar2 W_core (fun z => (Pi_m z).2) (cj - 5 / 8) (cj - 9 / 16) (cj + 9 / 16) (cj + 5 / 8)
      hComp_Wcore hGPA_Pi2 (by linarith) (by linarith)
  let M_slice : Set R3 := emdSliceSet c₁ δ_x Rm W_m β_sh Pi_m t_minus t_plus
  have hSliceWin : ∀ z ∈ M_slice, 0 ≤ (Pi_m z).1 ∧ |(Pi_m z).2 - cj| < 5 / 8 := by
    intro z hz
    exact ⟨hz.2.1, abs_lt.mpr ⟨by linarith [hz.2.2.1, ht_minus.1], by linarith [hz.2.2.2, ht_plus.2]⟩⟩
  have hMan : IsPLManifoldWithBdry3 M_slice := by
    intro z₀ ⟨hz₀_M, hz₀_not_intM⟩
    by_cases hz₀_intW : z₀ ∈ interior W_core
    · have hPi1_pos : 0 < (Pi_m z₀).1 :=
        (hEastConfine z₀ hz₀_M.1.1 hz₀_M.2.1 (hSliceWin z₀ hz₀_M).2).1
      have hWallOr : (Pi_m z₀).2 = t_plus ∨ (Pi_m z₀).2 = t_minus := by
        by_contra hneither
        push_neg at hneither
        have hgt : t_minus < (Pi_m z₀).2 := lt_of_le_of_ne hz₀_M.2.2.1 hneither.2.symm
        have hlt : (Pi_m z₀).2 < t_plus := lt_of_le_of_ne hz₀_M.2.2.2 hneither.1
        let V_intM : Set R3 :=
          interior W_core ∩ {z | 0 < (Pi_m z).1} ∩
          {z | t_minus < (Pi_m z).2} ∩ {z | (Pi_m z).2 < t_plus}
        have hOpen_V : IsOpen V_intM :=
          (((isOpen_interior.inter (isOpen_lt continuous_const hGPA_Pi1.1)).inter
            (isOpen_lt continuous_const hGPA_Pi2.1)).inter
            (isOpen_lt hGPA_Pi2.1 continuous_const))
        have hSub_V : V_intM ⊆ M_slice := fun z ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ =>
          ⟨interior_subset h1, le_of_lt h2, le_of_lt h3, le_of_lt h4⟩
        exact hz₀_not_intM (interior_maximal hSub_V hOpen_V ⟨⟨⟨hz₀_intW, hPi1_pos⟩, hgt⟩, hlt⟩)
      rcases hWallOr with hEq_p | hEq_m
      · let V_plus : Set R3 :=
          interior W_core ∩ {z | 0 < (Pi_m z).1} ∩ {z | t_minus < (Pi_m z).2}
        have hOpen_Vp : IsOpen V_plus :=
          (isOpen_interior.inter (isOpen_lt continuous_const hGPA_Pi1.1)).inter
            (isOpen_lt continuous_const hGPA_Pi2.1)
        have hz₀_Vp : z₀ ∈ V_plus :=
          ⟨⟨hz₀_intW, hPi1_pos⟩, by change t_minus < (Pi_m z₀).2; rw [hEq_p]; linarith [ht_minus.2, ht_plus.1]⟩
        obtain ⟨r_ball, hr_ball, hBall_p⟩ := Metric.isOpen_iff.mp hOpen_Vp z₀ hz₀_Vp
        refine hWallChart M_slice z₀ r_ball hz₀_M.1 hr_ball (Or.inl ⟨hEq_p, fun q hq => ?_⟩)
        obtain ⟨⟨hqW, hq1⟩, hq2⟩ := hBall_p hq
        exact ⟨fun hM => hM.2.2.2,
          fun hle => ⟨interior_subset hqW, le_of_lt hq1, le_of_lt hq2, hle⟩⟩
      · let V_minus : Set R3 :=
          interior W_core ∩ {z | 0 < (Pi_m z).1} ∩ {z | (Pi_m z).2 < t_plus}
        have hOpen_Vm : IsOpen V_minus :=
          (isOpen_interior.inter (isOpen_lt continuous_const hGPA_Pi1.1)).inter
            (isOpen_lt hGPA_Pi2.1 continuous_const)
        have hz₀_Vm : z₀ ∈ V_minus :=
          ⟨⟨hz₀_intW, hPi1_pos⟩, by change (Pi_m z₀).2 < t_plus; rw [hEq_m]; linarith [ht_minus.2, ht_plus.1]⟩
        obtain ⟨r_ball, hr_ball, hBall_m⟩ := Metric.isOpen_iff.mp hOpen_Vm z₀ hz₀_Vm
        refine hWallChart M_slice z₀ r_ball hz₀_M.1 hr_ball (Or.inr ⟨hEq_m, fun q hq => ?_⟩)
        obtain ⟨⟨hqW, hq1⟩, hq2⟩ := hBall_m hq
        exact ⟨fun hM => hM.2.2.1,
          fun hge => ⟨interior_subset hqW, le_of_lt hq1, hge, le_of_lt hq2⟩⟩
    · obtain ⟨hLt_ab, hCollarAt⟩ := hCollarRed t_minus t_plus ht_minus ht_plus
      obtain ⟨U_dom, x_star, hβ_xstar, hOpen_Udom, hUdom_sub_intCtwo, hx_bdry, hx_Udom, hLoc_eq⟩ :=
        hCollarAt z₀ hz₀_M ⟨hz₀_M.1, hz₀_intW⟩
      obtain ⟨U, φ, φ_inv, hIntU, hPL_φ, hUM_eq⟩ :=
        hPillar3 C_two U_dom M_slice β_sh
          (BraidClosure.mkR3 (-(c₁ - δ_x / 4)) (Rm + 1 / 32) t_minus)
          (BraidClosure.mkR3 (c₁ - δ_x / 4) (Rm + 4 - 1 / 32) t_plus)
          x_star hComp_Ctwo hPA_Ctwo hInj_Ctwo hOpen_Udom hUdom_sub_intCtwo
          hLt_ab hx_bdry hx_Udom hLoc_eq
      rw [hβ_xstar] at hIntU
      exact ⟨U, φ, φ_inv, hIntU, hPL_φ, hUM_eq⟩
  obtain ⟨hComp_M, cells_slice, hPart_M⟩ :=
    hPillar4 W_core cells_core (fun z => (Pi_m z).1) (fun z => (Pi_m z).2) t_minus t_plus
      hComp_Wcore hPart_Wcore hGPA_Pi1 hGPA_Pi2 hMan
  exact ⟨t_minus, t_plus, cells_slice, ht_minus, ht_plus, hComp_M, hPart_M, hMan,
    fun z hz => hWcore_sub_intWm hz.1,
    hSliceWin,
    fun w hw hgt hM => hFrameExcl w hw hgt hM.1,
    fun z hz h1 h2 => (hEastConfine z hz h1 h2).2⟩


theorem east_trough_chart_strip_and_loop_essentiality (_hTK : PAOrientedToolkitProp)
    (hLat : pcut_GlobalPALatticeSpec)
    (hLonCont : ContinuousOn modelLonProj (plSolidTorus (1 / 2)))
    (hProjParam : ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ z : Torus2,
      modelTorusProj (modelTorusParam r z) = z)
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h_tilde h_tilde_inv : R3 → R3)
    (m : ℕ) (hm : 1 ≤ m)
    (B_m B_m1 : Set R3) (cells_Wm : List PolyCell3)
    (α_m α_m1 β_sh β_sh_inv : R3 → R3)
    (Pi_m : R3 → ℝ × ℝ) (cj t_minus t_plus : ℝ)
    (hShell : IsShellCollarAndClampedPA η h_tilde h_tilde_inv m B_m B_m1 α_m α_m1
      cells_Wm β_sh β_sh_inv Pi_m)
    (hcj : |cj| ≤ (4 * m : ℝ) - 2)
    (ht_minus : t_minus ∈ Set.Ioo (cj - 5 / 8) (cj - 9 / 16))
    (ht_plus : t_plus ∈ Set.Ioo (cj + 9 / 16) (cj + 5 / 8)) :
    let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
    let δ_x : ℝ := η / 16
    let Rm : ℝ := (4 * m : ℝ)
    let W_m : Set R3 := B_m1 \ (interior B_m ∪
      h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1|) (|x 2|) < Rm})
    let Θ := emdTroughFwd c₁ δ_x Rm cj
    let Θ_inv := emdTroughInv c₁ δ_x Rm cj
    let M_slice := emdSliceSet c₁ δ_x Rm W_m β_sh Pi_m t_minus t_plus
    let O_B_core : Set R3 := (β_sh ∘ Θ) ''
      {w : R3 | 3 / 8 < max (|w 0|) (|w 1|) ∧ max (|w 0|) (|w 1|) < 1 ∧ |w 2| < 1 / 16}
    let V_trough : Set R3 := (β_sh ∘ Θ) ''
      {w : R3 | 3 / 8 < max (|w 0|) (|w 1|) ∧ max (|w 0|) (|w 1|) < 1 ∧ |w 2| < 3 / 16}
    let ι_strip : R3 → R3 := fun z =>
      β_sh (Θ (BraidClosure.mkR3 (z 0 / 2) (z 1 / 2) (z 2)))
    let γ_core := emdCoreStripLoop c₁ δ_x Rm cj β_sh
    (∀ i : Fin 3, IsGlobalPA (fun w => Θ w i) ∧ IsGlobalPA (fun x => Θ_inv x i)) ∧
    (∀ w : R3, Θ_inv (Θ w) = w) ∧
    (∀ x : R3, Θ (Θ_inv x) = x) ∧
    Set.MapsTo Θ_inv (eastMeridSlabDom c₁ Rm cj (5 / 32)) cubeBox532 ∧
    (∀ w : R3, 3 / 8 ≤ max (|w 0|) (|w 1|) → max (|w 0|) (|w 1|) ≤ 1 → |w 2| ≤ 3 / 16 →
      Θ w ∈ shellCollarInnerDom c₁ δ_x Rm ∧
      max (|(Θ w) 1|) (|(Θ w) 2|) = (Θ w) 1 ∧
      (max (|w 0|) (|w 1|) = 1 ↔
        (|(Θ w) 0| = c₁ ∨ (Θ w) 1 = Rm ∨ (Θ w) 1 = Rm + 4))) ∧
    (∀ x ∈ eastMeridSlabDom c₁ Rm cj (5 / 32),
      (|x 0| = c₁ → |(Θ_inv x) 0| = 1) ∧
      (x 1 = Rm → (Θ_inv x) 1 = -1) ∧
      (x 1 = Rm + 4 → (Θ_inv x) 1 = 1)) ∧
    IsOpen O_B_core ∧
    IsOpen V_trough ∧
    O_B_core ⊆ V_trough ∧
    O_B_core ∩ (M_slice \ interior M_slice) = ι_strip '' cylStrip116 ∧
    ContinuousOn γ_core (Set.Icc (0 : ℝ) 1) ∧
    γ_core 0 = γ_core 1 ∧
    Set.MapsTo γ_core (Set.Icc (0 : ℝ) 1) (O_B_core ∩ (M_slice \ interior M_slice)) ∧
    ¬ IsNullhomotopicLoopIn (O_B_core ∩ (M_slice \ interior M_slice)) γ_core :=
by
  intro c₁ δ_x Rm W_m Θ Θ_inv M_slice O_B_core V_trough ι_strip γ_core
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hRm_ge4 : (4 : ℝ) ≤ Rm := by dsimp [Rm]; linarith
  have hc₁_gt : 5 / 8 < c₁ := by dsimp [c₁]; linarith
  have hc₁_lt1 : c₁ < 1 := by dsimp [c₁]; linarith
  have hδx_pos : 0 < δ_x := by dsimp [δ_x]; linarith
  have hδx_lt : δ_x < 1 / 32 := by dsimp [δ_x]; linarith
  have ha10_pos : 0 < c₁ - δ_x / 2 := by linarith
  have ha12_lt : c₁ - δ_x / 2 < c₁ - δ_x / 4 := by linarith
  have ha23_lt : c₁ - δ_x / 4 < c₁ := by linarith
  have hcj_lo : -(Rm - 2) ≤ cj := (abs_le.mp hcj).1
  have hcj_hi : cj ≤ Rm - 2 := (abs_le.mp hcj).2

  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  
  
  
  have hPos_b1 : ∀ {a₁ a₂ a₃ t : ℝ}, 0 < a₁ → a₁ < a₂ → a₂ < a₃ →
      0 ≤ t → t ≤ 3 / 8 → emdPl3Pos a₁ a₂ a₃ t = (8 / 3 : ℝ) * a₁ * t := by
    intro a₁ a₂ a₃ t ha₁ ha₁₂ ha₂₃ ht0 ht38
    have h1 : min a₁ ((8 / 3 : ℝ) * a₁ * t) = (8 / 3 : ℝ) * a₁ * t :=
      min_eq_right (by nlinarith)
    have h2 : max 0 (8 * (a₂ - a₁) * (t - 3 / 8)) = 0 := max_eq_left (by nlinarith)
    have h3 : min (a₂ - a₁) 0 = 0 := min_eq_right (by linarith)
    have h4 : max 0 (2 * (a₃ - a₂) * (t - 1 / 2)) = 0 := max_eq_left (by nlinarith)
    dsimp only [emdPl3Pos]
    rw [h1, h2, h3, h4]
    ring

  have hPos_b2 : ∀ {a₁ a₂ a₃ t : ℝ}, 0 < a₁ → a₁ < a₂ → a₂ < a₃ →
      3 / 8 ≤ t → t ≤ 1 / 2 →
      emdPl3Pos a₁ a₂ a₃ t = a₁ + 8 * (a₂ - a₁) * (t - 3 / 8) := by
    intro a₁ a₂ a₃ t ha₁ ha₁₂ ha₂₃ ht38 ht12
    have h1 : min a₁ ((8 / 3 : ℝ) * a₁ * t) = a₁ := min_eq_left (by nlinarith)
    have h2 : max 0 (8 * (a₂ - a₁) * (t - 3 / 8)) = 8 * (a₂ - a₁) * (t - 3 / 8) :=
      max_eq_right (by nlinarith)
    have h3 : min (a₂ - a₁) (8 * (a₂ - a₁) * (t - 3 / 8)) = 8 * (a₂ - a₁) * (t - 3 / 8) :=
      min_eq_right (by nlinarith)
    have h4 : max 0 (2 * (a₃ - a₂) * (t - 1 / 2)) = 0 := max_eq_left (by nlinarith)
    dsimp only [emdPl3Pos]
    rw [h1, h2, h3, h4]
    ring

  have hPos_b3 : ∀ {a₁ a₂ a₃ t : ℝ}, 0 < a₁ → a₁ < a₂ → a₂ < a₃ →
      1 / 2 ≤ t →
      emdPl3Pos a₁ a₂ a₃ t = a₂ + 2 * (a₃ - a₂) * (t - 1 / 2) := by
    intro a₁ a₂ a₃ t ha₁ ha₁₂ ha₂₃ ht12
    have h1 : min a₁ ((8 / 3 : ℝ) * a₁ * t) = a₁ := min_eq_left (by nlinarith)
    have h2 : max 0 (8 * (a₂ - a₁) * (t - 3 / 8)) = 8 * (a₂ - a₁) * (t - 3 / 8) :=
      max_eq_right (by nlinarith)
    have h3 : min (a₂ - a₁) (8 * (a₂ - a₁) * (t - 3 / 8)) = a₂ - a₁ :=
      min_eq_left (by nlinarith)
    have h4 : max 0 (2 * (a₃ - a₂) * (t - 1 / 2)) = 2 * (a₃ - a₂) * (t - 1 / 2) :=
      max_eq_right (by nlinarith)
    dsimp only [emdPl3Pos]
    rw [h1, h2, h3, h4]
    ring

  have hInv_b1 : ∀ {a₁ a₂ a₃ y : ℝ}, 0 < a₁ → a₁ < a₂ → a₂ < a₃ →
      y ≤ a₁ → emdPl3InvPos a₁ a₂ a₃ y = (3 / 8 : ℝ) * y / a₁ := by
    intro a₁ a₂ a₃ y ha₁ ha₁₂ ha₂₃ hya₁
    have h1 : min (3 / 8) ((3 / 8 : ℝ) * y / a₁) = (3 / 8 : ℝ) * y / a₁ :=
      min_eq_right ((div_le_iff₀ ha₁).mpr (by linarith))
    have h2 : max 0 ((y - a₁) / (8 * (a₂ - a₁))) = 0 :=
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    have h3 : min (1 / 8 : ℝ) 0 = 0 := min_eq_right (by norm_num)
    have h4 : max 0 ((y - a₂) / (2 * (a₃ - a₂))) = 0 :=
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    dsimp only [emdPl3InvPos]
    rw [h1, h2, h3, h4]
    ring

  have hInv_b2 : ∀ {a₁ a₂ a₃ y : ℝ}, 0 < a₁ → a₁ < a₂ → a₂ < a₃ →
      a₁ ≤ y → y ≤ a₂ →
      emdPl3InvPos a₁ a₂ a₃ y = 3 / 8 + (y - a₁) / (8 * (a₂ - a₁)) := by
    intro a₁ a₂ a₃ y ha₁ ha₁₂ ha₂₃ ha₁y hya₂
    have h1 : min (3 / 8) ((3 / 8 : ℝ) * y / a₁) = 3 / 8 :=
      min_eq_left ((le_div_iff₀ ha₁).mpr (by linarith))
    have hd2 : 0 < 8 * (a₂ - a₁) := by linarith
    have h2 : max 0 ((y - a₁) / (8 * (a₂ - a₁))) = (y - a₁) / (8 * (a₂ - a₁)) :=
      max_eq_right (div_nonneg (by linarith) (le_of_lt hd2))
    have h3 : min (1 / 8) ((y - a₁) / (8 * (a₂ - a₁))) = (y - a₁) / (8 * (a₂ - a₁)) :=
      min_eq_right ((div_le_iff₀ hd2).mpr (by linarith))
    have h4 : max 0 ((y - a₂) / (2 * (a₃ - a₂))) = 0 :=
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    dsimp only [emdPl3InvPos]
    rw [h1, h2, h3, h4]
    ring

  have hInv_b3 : ∀ {a₁ a₂ a₃ y : ℝ}, 0 < a₁ → a₁ < a₂ → a₂ < a₃ →
      a₂ ≤ y →
      emdPl3InvPos a₁ a₂ a₃ y = 1 / 2 + (y - a₂) / (2 * (a₃ - a₂)) := by
    intro a₁ a₂ a₃ y ha₁ ha₁₂ ha₂₃ ha₂y
    have h1 : min (3 / 8) ((3 / 8 : ℝ) * y / a₁) = 3 / 8 :=
      min_eq_left ((le_div_iff₀ ha₁).mpr (by linarith))
    have hd2 : 0 < 8 * (a₂ - a₁) := by linarith
    have h2 : max 0 ((y - a₁) / (8 * (a₂ - a₁))) = (y - a₁) / (8 * (a₂ - a₁)) :=
      max_eq_right (div_nonneg (by linarith) (le_of_lt hd2))
    have h3 : min (1 / 8) ((y - a₁) / (8 * (a₂ - a₁))) = 1 / 8 :=
      min_eq_left ((le_div_iff₀ hd2).mpr (by linarith))
    have hd3 : 0 < 2 * (a₃ - a₂) := by linarith
    have h4 : max 0 ((y - a₂) / (2 * (a₃ - a₂))) = (y - a₂) / (2 * (a₃ - a₂)) :=
      max_eq_right (div_nonneg (by linarith) (le_of_lt hd3))
    dsimp only [emdPl3InvPos]
    rw [h1, h2, h3, h4]
    ring

  have hPos_0 : ∀ {a₁ a₂ a₃ : ℝ}, 0 < a₁ → a₁ < a₂ → a₂ < a₃ →
      emdPl3Pos a₁ a₂ a₃ 0 = 0 := by
    intro a₁ a₂ a₃ ha₁ ha₁₂ ha₂₃
    rw [hPos_b1 ha₁ ha₁₂ ha₂₃ le_rfl (by norm_num)]; ring

  have hPos_38 : ∀ {a₁ a₂ a₃ : ℝ}, 0 < a₁ → a₁ < a₂ → a₂ < a₃ →
      emdPl3Pos a₁ a₂ a₃ (3 / 8) = a₁ := by
    intro a₁ a₂ a₃ ha₁ ha₁₂ ha₂₃
    rw [hPos_b1 ha₁ ha₁₂ ha₂₃ (by norm_num) le_rfl]; ring

  have hPos_12 : ∀ {a₁ a₂ a₃ : ℝ}, 0 < a₁ → a₁ < a₂ → a₂ < a₃ →
      emdPl3Pos a₁ a₂ a₃ (1 / 2) = a₂ := by
    intro a₁ a₂ a₃ ha₁ ha₁₂ ha₂₃
    rw [hPos_b3 ha₁ ha₁₂ ha₂₃ le_rfl]; ring

  have hPos_1 : ∀ {a₁ a₂ a₃ : ℝ}, 0 < a₁ → a₁ < a₂ → a₂ < a₃ →
      emdPl3Pos a₁ a₂ a₃ 1 = a₃ := by
    intro a₁ a₂ a₃ ha₁ ha₁₂ ha₂₃
    rw [hPos_b3 ha₁ ha₁₂ ha₂₃ (by norm_num)]; ring

  have hInv_0 : ∀ {a₁ a₂ a₃ : ℝ}, 0 < a₁ → a₁ < a₂ → a₂ < a₃ →
      emdPl3InvPos a₁ a₂ a₃ 0 = 0 := by
    intro a₁ a₂ a₃ ha₁ ha₁₂ ha₂₃
    rw [hInv_b1 ha₁ ha₁₂ ha₂₃ (le_of_lt ha₁)]; ring

  have hPos_nonneg_and_left : ∀ {a₁ a₂ a₃ t : ℝ}, 0 < a₁ → a₁ < a₂ → a₂ < a₃ →
      0 ≤ t → 0 ≤ emdPl3Pos a₁ a₂ a₃ t ∧ emdPl3InvPos a₁ a₂ a₃ (emdPl3Pos a₁ a₂ a₃ t) = t := by
    intro a₁ a₂ a₃ t ha₁ ha₁₂ ha₂₃ ht0
    have ha₁_ne : a₁ ≠ 0 := ne_of_gt ha₁
    have hd2_ne : a₂ - a₁ ≠ 0 := ne_of_gt (sub_pos.mpr ha₁₂)
    have hd3_ne : a₃ - a₂ ≠ 0 := ne_of_gt (sub_pos.mpr ha₂₃)
    rcases le_total t (3 / 8) with ht38 | ht38
    · rw [hPos_b1 ha₁ ha₁₂ ha₂₃ ht0 ht38]
      refine ⟨by nlinarith, ?_⟩
      rw [hInv_b1 ha₁ ha₁₂ ha₂₃ (by nlinarith)]
      field_simp
    · rcases le_total t (1 / 2) with ht12 | ht12
      · rw [hPos_b2 ha₁ ha₁₂ ha₂₃ ht38 ht12]
        refine ⟨by nlinarith, ?_⟩
        rw [hInv_b2 ha₁ ha₁₂ ha₂₃ (by nlinarith) (by nlinarith)]
        field_simp
        ring
      · rw [hPos_b3 ha₁ ha₁₂ ha₂₃ ht12]
        refine ⟨by nlinarith, ?_⟩
        rw [hInv_b3 ha₁ ha₁₂ ha₂₃ (by nlinarith)]
        field_simp
        ring

  have hPos_right : ∀ {a₁ a₂ a₃ y : ℝ}, 0 < a₁ → a₁ < a₂ → a₂ < a₃ →
      0 ≤ y → emdPl3Pos a₁ a₂ a₃ (emdPl3InvPos a₁ a₂ a₃ y) = y := by
    intro a₁ a₂ a₃ y ha₁ ha₁₂ ha₂₃ hy0
    have ha₁_ne : a₁ ≠ 0 := ne_of_gt ha₁
    have hd2_pos : 0 < 8 * (a₂ - a₁) := by linarith
    have hd3_pos : 0 < 2 * (a₃ - a₂) := by linarith
    have hd2_ne : a₂ - a₁ ≠ 0 := ne_of_gt (sub_pos.mpr ha₁₂)
    have hd3_ne : a₃ - a₂ ≠ 0 := ne_of_gt (sub_pos.mpr ha₂₃)
    rcases le_total y a₁ with hya₁ | ha₁y
    · rw [hInv_b1 ha₁ ha₁₂ ha₂₃ hya₁]
      have ht0 : 0 ≤ (3 / 8 : ℝ) * y / a₁ := div_nonneg (by linarith) (le_of_lt ha₁)
      have ht38 : (3 / 8 : ℝ) * y / a₁ ≤ 3 / 8 := (div_le_iff₀ ha₁).mpr (by linarith)
      rw [hPos_b1 ha₁ ha₁₂ ha₂₃ ht0 ht38]
      field_simp
    · rcases le_total y a₂ with hya₂ | ha₂y
      · rw [hInv_b2 ha₁ ha₁₂ ha₂₃ ha₁y hya₂]
        have hq0 : 0 ≤ (y - a₁) / (8 * (a₂ - a₁)) :=
          div_nonneg (by linarith) (le_of_lt hd2_pos)
        have hq18 : (y - a₁) / (8 * (a₂ - a₁)) ≤ 1 / 8 :=
          (div_le_iff₀ hd2_pos).mpr (by linarith)
        rw [hPos_b2 ha₁ ha₁₂ ha₂₃ (by linarith) (by linarith)]
        field_simp
        ring
      · rw [hInv_b3 ha₁ ha₁₂ ha₂₃ ha₂y]
        have hq0 : 0 ≤ (y - a₂) / (2 * (a₃ - a₂)) :=
          div_nonneg (by linarith) (le_of_lt hd3_pos)
        rw [hPos_b3 ha₁ ha₁₂ ha₂₃ (by linarith)]
        field_simp
        ring

  have hPos_strictMono : ∀ {a₁ a₂ a₃ t₁ t₂ : ℝ}, 0 < a₁ → a₁ < a₂ → a₂ < a₃ →
      0 ≤ t₁ → t₁ < t₂ → emdPl3Pos a₁ a₂ a₃ t₁ < emdPl3Pos a₁ a₂ a₃ t₂ := by
    intro a₁ a₂ a₃ t₁ t₂ ha₁ ha₁₂ ha₂₃ ht₁0 hlt
    have hAt : ∀ {u : ℝ}, 0 ≤ u →
        (u ≤ 3 / 8 → emdPl3Pos a₁ a₂ a₃ u = (8 / 3 : ℝ) * a₁ * u) ∧
        (3 / 8 ≤ u → u ≤ 1 / 2 → emdPl3Pos a₁ a₂ a₃ u = a₁ + 8 * (a₂ - a₁) * (u - 3 / 8)) ∧
        (1 / 2 ≤ u → emdPl3Pos a₁ a₂ a₃ u = a₂ + 2 * (a₃ - a₂) * (u - 1 / 2)) :=
      fun hu => ⟨hPos_b1 ha₁ ha₁₂ ha₂₃ hu, hPos_b2 ha₁ ha₁₂ ha₂₃, hPos_b3 ha₁ ha₁₂ ha₂₃⟩
    have ht₂0 : 0 ≤ t₂ := by linarith
    rcases le_or_gt t₂ (3 / 8) with h2_38 | h2_gt38
    · rw [(hAt ht₁0).1 (by linarith), (hAt ht₂0).1 h2_38]; nlinarith
    · rcases lt_or_ge t₁ (3 / 8) with h1_lt38 | h1_ge38
      · have hL : emdPl3Pos a₁ a₂ a₃ t₁ < a₁ := by
          rw [(hAt ht₁0).1 (le_of_lt h1_lt38)]; nlinarith
        have hR : a₁ ≤ emdPl3Pos a₁ a₂ a₃ t₂ := by
          rcases le_total t₂ (1 / 2) with h2_12 | h2_12
          · rw [(hAt ht₂0).2.1 (le_of_lt h2_gt38) h2_12]; nlinarith
          · rw [(hAt ht₂0).2.2 h2_12]; nlinarith
        linarith
      · rcases le_or_gt t₂ (1 / 2) with h2_12 | h2_gt12
        · rw [(hAt ht₁0).2.1 h1_ge38 (by linarith), (hAt ht₂0).2.1 (le_of_lt h2_gt38) h2_12]
          nlinarith
        · rcases lt_or_ge t₁ (1 / 2) with h1_lt12 | h1_ge12
          · have hL : emdPl3Pos a₁ a₂ a₃ t₁ < a₂ := by
              rw [(hAt ht₁0).2.1 h1_ge38 (le_of_lt h1_lt12)]; nlinarith
            have hR : a₂ ≤ emdPl3Pos a₁ a₂ a₃ t₂ := by
              rw [(hAt ht₂0).2.2 (le_of_lt h2_gt12)]; nlinarith
            linarith
          · rw [(hAt ht₁0).2.2 h1_ge12, (hAt ht₂0).2.2 (le_of_lt h2_gt12)]; nlinarith

  have hOdd_of_nonneg : ∀ {a₁ a₂ a₃ w : ℝ}, 0 < a₁ → a₁ < a₂ → a₂ < a₃ →
      0 ≤ w → emdPl3Odd a₁ a₂ a₃ w = emdPl3Pos a₁ a₂ a₃ w := by
    intro a₁ a₂ a₃ w ha₁ ha₁₂ ha₂₃ hw
    simp [emdPl3Odd, max_eq_right hw, max_eq_left (by linarith : -w ≤ 0),
      hPos_0 ha₁ ha₁₂ ha₂₃]

  have hOdd_of_nonpos : ∀ {a₁ a₂ a₃ w : ℝ}, 0 < a₁ → a₁ < a₂ → a₂ < a₃ →
      w ≤ 0 → emdPl3Odd a₁ a₂ a₃ w = -emdPl3Pos a₁ a₂ a₃ (-w) := by
    intro a₁ a₂ a₃ w ha₁ ha₁₂ ha₂₃ hw
    simp [emdPl3Odd, max_eq_left hw, max_eq_right (by linarith : 0 ≤ -w),
      hPos_0 ha₁ ha₁₂ ha₂₃]

  have hInvOdd_of_nonneg : ∀ {a₁ a₂ a₃ u : ℝ}, 0 < a₁ → a₁ < a₂ → a₂ < a₃ →
      0 ≤ u → emdPl3InvOdd a₁ a₂ a₃ u = emdPl3InvPos a₁ a₂ a₃ u := by
    intro a₁ a₂ a₃ u ha₁ ha₁₂ ha₂₃ hu
    simp [emdPl3InvOdd, max_eq_right hu, max_eq_left (by linarith : -u ≤ 0),
      hInv_0 ha₁ ha₁₂ ha₂₃]

  have hInvOdd_of_nonpos : ∀ {a₁ a₂ a₃ u : ℝ}, 0 < a₁ → a₁ < a₂ → a₂ < a₃ →
      u ≤ 0 → emdPl3InvOdd a₁ a₂ a₃ u = -emdPl3InvPos a₁ a₂ a₃ (-u) := by
    intro a₁ a₂ a₃ u ha₁ ha₁₂ ha₂₃ hu
    simp [emdPl3InvOdd, max_eq_left hu, max_eq_right (by linarith : 0 ≤ -u),
      hInv_0 ha₁ ha₁₂ ha₂₃]

  have hOdd_abs : ∀ {a₁ a₂ a₃ w : ℝ}, 0 < a₁ → a₁ < a₂ → a₂ < a₃ →
      |emdPl3Odd a₁ a₂ a₃ w| = emdPl3Pos a₁ a₂ a₃ |w| := by
    intro a₁ a₂ a₃ w ha₁ ha₁₂ ha₂₃
    rcases le_total 0 w with hw | hw
    · rw [hOdd_of_nonneg ha₁ ha₁₂ ha₂₃ hw, abs_of_nonneg hw,
        abs_of_nonneg (hPos_nonneg_and_left ha₁ ha₁₂ ha₂₃ hw).1]
    · have hmw : 0 ≤ -w := by linarith
      rw [hOdd_of_nonpos ha₁ ha₁₂ ha₂₃ hw, abs_neg, abs_of_nonpos hw,
        abs_of_nonneg (hPos_nonneg_and_left ha₁ ha₁₂ ha₂₃ hmw).1]

  have hOdd_leftInv : ∀ {a₁ a₂ a₃ w : ℝ}, 0 < a₁ → a₁ < a₂ → a₂ < a₃ →
      emdPl3InvOdd a₁ a₂ a₃ (emdPl3Odd a₁ a₂ a₃ w) = w := by
    intro a₁ a₂ a₃ w ha₁ ha₁₂ ha₂₃
    rcases le_total 0 w with hw | hw
    · obtain ⟨h0, hL⟩ := hPos_nonneg_and_left ha₁ ha₁₂ ha₂₃ hw
      rw [hOdd_of_nonneg ha₁ ha₁₂ ha₂₃ hw, hInvOdd_of_nonneg ha₁ ha₁₂ ha₂₃ h0, hL]
    · have hmw : 0 ≤ -w := by linarith
      obtain ⟨h0, hL⟩ := hPos_nonneg_and_left ha₁ ha₁₂ ha₂₃ hmw
      rw [hOdd_of_nonpos ha₁ ha₁₂ ha₂₃ hw,
        hInvOdd_of_nonpos ha₁ ha₁₂ ha₂₃ (by linarith : -emdPl3Pos a₁ a₂ a₃ (-w) ≤ 0),
        neg_neg, hL, neg_neg]

  have hOdd_rightInv : ∀ {a₁ a₂ a₃ u : ℝ}, 0 < a₁ → a₁ < a₂ → a₂ < a₃ →
      emdPl3Odd a₁ a₂ a₃ (emdPl3InvOdd a₁ a₂ a₃ u) = u := by
    intro a₁ a₂ a₃ u ha₁ ha₁₂ ha₂₃
    have hInvNonneg : ∀ {v : ℝ}, 0 ≤ v → 0 ≤ emdPl3InvPos a₁ a₂ a₃ v := by
      intro v hv
      rcases le_total v a₁ with h1 | h1
      · rw [hInv_b1 ha₁ ha₁₂ ha₂₃ h1]; exact div_nonneg (by linarith) (le_of_lt ha₁)
      · rcases le_total v a₂ with h2 | h2
        · rw [hInv_b2 ha₁ ha₁₂ ha₂₃ h1 h2]
          have : 0 ≤ (v - a₁) / (8 * (a₂ - a₁)) := div_nonneg (by linarith) (by linarith)
          linarith
        · rw [hInv_b3 ha₁ ha₁₂ ha₂₃ h2]
          have : 0 ≤ (v - a₂) / (2 * (a₃ - a₂)) := div_nonneg (by linarith) (by linarith)
          linarith
    rcases le_total 0 u with hu | hu
    · rw [hInvOdd_of_nonneg ha₁ ha₁₂ ha₂₃ hu,
        hOdd_of_nonneg ha₁ ha₁₂ ha₂₃ (hInvNonneg hu),
        hPos_right ha₁ ha₁₂ ha₂₃ hu]
    · have hmu : 0 ≤ -u := by linarith
      rw [hInvOdd_of_nonpos ha₁ ha₁₂ ha₂₃ hu,
        hOdd_of_nonpos ha₁ ha₁₂ ha₂₃ (by linarith [hInvNonneg hmu]),
        neg_neg, hPos_right ha₁ ha₁₂ ha₂₃ hmu, neg_neg]

  have hOdd_strictMono : ∀ {a₁ a₂ a₃ : ℝ}, 0 < a₁ → a₁ < a₂ → a₂ < a₃ →
      StrictMono (emdPl3Odd a₁ a₂ a₃) := by
    intro a₁ a₂ a₃ ha₁ ha₁₂ ha₂₃ w₁ w₂ hlt
    rcases le_total 0 w₁ with hw₁ | hw₁
    · rw [hOdd_of_nonneg ha₁ ha₁₂ ha₂₃ hw₁, hOdd_of_nonneg ha₁ ha₁₂ ha₂₃ (by linarith)]
      exact hPos_strictMono ha₁ ha₁₂ ha₂₃ hw₁ hlt
    · rcases le_or_gt w₂ 0 with hw₂ | hw₂
      · rw [hOdd_of_nonpos ha₁ ha₁₂ ha₂₃ hw₁, hOdd_of_nonpos ha₁ ha₁₂ ha₂₃ hw₂]
        have := hPos_strictMono ha₁ ha₁₂ ha₂₃ (by linarith : 0 ≤ -w₂) (by linarith : -w₂ < -w₁)
        linarith
      · rw [hOdd_of_nonpos ha₁ ha₁₂ ha₂₃ hw₁, hOdd_of_nonneg ha₁ ha₁₂ ha₂₃ (le_of_lt hw₂)]
        have h1 : 0 ≤ emdPl3Pos a₁ a₂ a₃ (-w₁) := (hPos_nonneg_and_left ha₁ ha₁₂ ha₂₃ (by linarith)).1
        have h2 : 0 < emdPl3Pos a₁ a₂ a₃ w₂ := by
          simpa only [hPos_0 ha₁ ha₁₂ ha₂₃] using hPos_strictMono ha₁ ha₁₂ ha₂₃ le_rfl hw₂
        linarith

  have hOdd_abs_le_iff : ∀ {a₁ a₂ a₃ : ℝ} (r : ℝ) {w : ℝ},
      0 < a₁ → a₁ < a₂ → a₂ < a₃ → 0 ≤ r →
      (|emdPl3Odd a₁ a₂ a₃ w| ≤ emdPl3Pos a₁ a₂ a₃ r ↔ |w| ≤ r) := by
    intro a₁ a₂ a₃ r w ha₁ ha₁₂ ha₂₃ hr
    rw [hOdd_abs ha₁ ha₁₂ ha₂₃, ← hOdd_of_nonneg ha₁ ha₁₂ ha₂₃ (abs_nonneg w),
      ← hOdd_of_nonneg ha₁ ha₁₂ ha₂₃ hr]
    exact (hOdd_strictMono ha₁ ha₁₂ ha₂₃).le_iff_le

  have hOdd_abs_ge_iff : ∀ {a₁ a₂ a₃ : ℝ} (r : ℝ) {w : ℝ},
      0 < a₁ → a₁ < a₂ → a₂ < a₃ → 0 ≤ r →
      (emdPl3Pos a₁ a₂ a₃ r ≤ |emdPl3Odd a₁ a₂ a₃ w| ↔ r ≤ |w|) := by
    intro a₁ a₂ a₃ r w ha₁ ha₁₂ ha₂₃ hr
    rw [hOdd_abs ha₁ ha₁₂ ha₂₃, ← hOdd_of_nonneg ha₁ ha₁₂ ha₂₃ (abs_nonneg w),
      ← hOdd_of_nonneg ha₁ ha₁₂ ha₂₃ hr]
    exact (hOdd_strictMono ha₁ ha₁₂ ha₂₃).le_iff_le

  have hOdd_abs_eq_iff : ∀ {a₁ a₂ a₃ : ℝ} (r : ℝ) {w : ℝ},
      0 < a₁ → a₁ < a₂ → a₂ < a₃ → 0 ≤ r →
      (|emdPl3Odd a₁ a₂ a₃ w| = emdPl3Pos a₁ a₂ a₃ r ↔ |w| = r) := by
    intro a₁ a₂ a₃ r w ha₁ ha₁₂ ha₂₃ hr
    rw [hOdd_abs ha₁ ha₁₂ ha₂₃, ← hOdd_of_nonneg ha₁ ha₁₂ ha₂₃ (abs_nonneg w),
      ← hOdd_of_nonneg ha₁ ha₁₂ ha₂₃ hr]
    exact (hOdd_strictMono ha₁ ha₁₂ ha₂₃).injective.eq_iff

  have hOdd_abs_le_a3 : ∀ {a₁ a₂ a₃ w : ℝ}, 0 < a₁ → a₁ < a₂ → a₂ < a₃ →
      (|emdPl3Odd a₁ a₂ a₃ w| ≤ a₃ ↔ |w| ≤ 1) := by
    intro a₁ a₂ a₃ w ha₁ ha₁₂ ha₂₃
    have h := hOdd_abs_le_iff 1 (w := w) ha₁ ha₁₂ ha₂₃ (by norm_num)
    rwa [hPos_1 ha₁ ha₁₂ ha₂₃] at h

  have hOdd_abs_eq_a3 : ∀ {a₁ a₂ a₃ w : ℝ}, 0 < a₁ → a₁ < a₂ → a₂ < a₃ →
      (|emdPl3Odd a₁ a₂ a₃ w| = a₃ ↔ |w| = 1) := by
    intro a₁ a₂ a₃ w ha₁ ha₁₂ ha₂₃
    have h := hOdd_abs_eq_iff 1 (w := w) ha₁ ha₁₂ ha₂₃ (by norm_num)
    rwa [hPos_1 ha₁ ha₁₂ ha₂₃] at h

  have hOdd_abs_le_a2 : ∀ {a₁ a₂ a₃ w : ℝ}, 0 < a₁ → a₁ < a₂ → a₂ < a₃ →
      (|emdPl3Odd a₁ a₂ a₃ w| ≤ a₂ ↔ |w| ≤ 1 / 2) := by
    intro a₁ a₂ a₃ w ha₁ ha₁₂ ha₂₃
    have h := hOdd_abs_le_iff (1 / 2) (w := w) ha₁ ha₁₂ ha₂₃ (by norm_num)
    rwa [hPos_12 ha₁ ha₁₂ ha₂₃] at h

  have hOdd_abs_ge_a1 : ∀ {a₁ a₂ a₃ w : ℝ}, 0 < a₁ → a₁ < a₂ → a₂ < a₃ →
      (a₁ ≤ |emdPl3Odd a₁ a₂ a₃ w| ↔ 3 / 8 ≤ |w|) := by
    intro a₁ a₂ a₃ w ha₁ ha₁₂ ha₂₃
    have h := hOdd_abs_ge_iff (3 / 8) (w := w) ha₁ ha₁₂ ha₂₃ (by norm_num)
    rwa [hPos_38 ha₁ ha₁₂ ha₂₃] at h

  
  obtain ⟨hGPA_aff, hGPA_smul, hGPA_bin, _⟩ := hLat
  have hInnerMk : ∀ (d₀ d₁ d₂ : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 d₀ d₁ d₂) x = d₀ * x 0 + d₁ * x 1 + d₂ * x 2 := by
    intro d₀ d₁ d₂ x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change x 0 * d₀ + x 1 * d₁ + x 2 * d₂ = d₀ * x 0 + d₁ * x 1 + d₂ * x 2
    ring
  have hGPA_const : ∀ c : ℝ, IsGlobalPA (fun _ : R3 => c) := by
    intro c
    simpa only [inner_zero_left, zero_add] using hGPA_aff 0 c
  have hGPA_coord : ∀ i : Fin 3, IsGlobalPA (fun x : R3 => x i) := by
    intro i; fin_cases i
    · change IsGlobalPA (fun x : R3 => x 0)
      simpa only [hInnerMk, one_mul, zero_mul, add_zero, zero_add] using
        hGPA_aff (BraidClosure.mkR3 1 0 0) 0
    · change IsGlobalPA (fun x : R3 => x 1)
      simpa only [hInnerMk, one_mul, zero_mul, add_zero, zero_add] using
        hGPA_aff (BraidClosure.mkR3 0 1 0) 0
    · change IsGlobalPA (fun x : R3 => x 2)
      simpa only [hInnerMk, one_mul, zero_mul, add_zero, zero_add] using
        hGPA_aff (BraidClosure.mkR3 0 0 1) 0
  have hGPA_neg : ∀ {f : R3 → ℝ}, IsGlobalPA f → IsGlobalPA (fun x => -f x) := by
    intro f hf; simpa only [neg_one_mul] using hGPA_smul (-1) f hf
  have hGPA_pos3 : ∀ (a₁ a₂ a₃ : ℝ) {f : R3 → ℝ},
      IsGlobalPA f → IsGlobalPA (fun x => emdPl3Pos a₁ a₂ a₃ (f x)) := by
    intro a₁ a₂ a₃ f hf
    have h1 : IsGlobalPA (fun x => min a₁ ((8 / 3 : ℝ) * a₁ * f x)) :=
      (hGPA_bin _ _ (hGPA_const a₁) (hGPA_smul ((8 / 3 : ℝ) * a₁) f hf)).2.2.2
    have h2_in : IsGlobalPA (fun x => 8 * (a₂ - a₁) * (f x - 3 / 8)) :=
      hGPA_smul (8 * (a₂ - a₁)) _ ((hGPA_bin _ _ hf (hGPA_const (3 / 8))).2.1)
    have h2 : IsGlobalPA (fun x => min (a₂ - a₁) (max 0 (8 * (a₂ - a₁) * (f x - 3 / 8)))) :=
      (hGPA_bin _ _ (hGPA_const (a₂ - a₁)) ((hGPA_bin _ _ (hGPA_const 0) h2_in).2.2.1)).2.2.2
    have h3_in : IsGlobalPA (fun x => 2 * (a₃ - a₂) * (f x - 1 / 2)) :=
      hGPA_smul (2 * (a₃ - a₂)) _ ((hGPA_bin _ _ hf (hGPA_const (1 / 2))).2.1)
    have h3 : IsGlobalPA (fun x => max 0 (2 * (a₃ - a₂) * (f x - 1 / 2))) :=
      (hGPA_bin _ _ (hGPA_const 0) h3_in).2.2.1
    exact (hGPA_bin _ _ (hGPA_bin _ _ h1 h2).1 h3).1
  have hGPA_invPos3 : ∀ (a₁ a₂ a₃ : ℝ) {f : R3 → ℝ},
      IsGlobalPA f → IsGlobalPA (fun x => emdPl3InvPos a₁ a₂ a₃ (f x)) := by
    intro a₁ a₂ a₃ f hf
    have hEq : (fun x => emdPl3InvPos a₁ a₂ a₃ (f x)) = fun x =>
        min (3 / 8) (((3 / 8 : ℝ) / a₁) * f x) +
        min (1 / 8) (max 0 ((8 * (a₂ - a₁))⁻¹ * (f x - a₁))) +
        max 0 ((2 * (a₃ - a₂))⁻¹ * (f x - a₂)) := by
      funext x; dsimp only [emdPl3InvPos]; ring
    rw [hEq]
    have h1 := (hGPA_bin _ _ (hGPA_const (3 / 8))
      (hGPA_smul ((3 / 8 : ℝ) / a₁) f hf)).2.2.2
    have h2_in := hGPA_smul (8 * (a₂ - a₁))⁻¹ _ ((hGPA_bin _ _ hf (hGPA_const a₁)).2.1)
    have h2 := (hGPA_bin _ _ (hGPA_const (1 / 8))
      ((hGPA_bin _ _ (hGPA_const 0) h2_in).2.2.1)).2.2.2
    have h3_in := hGPA_smul (2 * (a₃ - a₂))⁻¹ _ ((hGPA_bin _ _ hf (hGPA_const a₂)).2.1)
    have h3 := (hGPA_bin _ _ (hGPA_const 0) h3_in).2.2.1
    exact (hGPA_bin _ _ (hGPA_bin _ _ h1 h2).1 h3).1
  have hGPA_odd3 : ∀ (a₁ a₂ a₃ : ℝ) {f : R3 → ℝ},
      IsGlobalPA f → IsGlobalPA (fun x => emdPl3Odd a₁ a₂ a₃ (f x)) := by
    intro a₁ a₂ a₃ f hf
    exact (hGPA_bin _ _
      (hGPA_pos3 a₁ a₂ a₃ ((hGPA_bin _ _ (hGPA_const 0) hf).2.2.1))
      (hGPA_pos3 a₁ a₂ a₃ ((hGPA_bin _ _ (hGPA_const 0) (hGPA_neg hf)).2.2.1))).2.1
  have hGPA_invOdd3 : ∀ (a₁ a₂ a₃ : ℝ) {f : R3 → ℝ},
      IsGlobalPA f → IsGlobalPA (fun x => emdPl3InvOdd a₁ a₂ a₃ (f x)) := by
    intro a₁ a₂ a₃ f hf
    exact (hGPA_bin _ _
      (hGPA_invPos3 a₁ a₂ a₃ ((hGPA_bin _ _ (hGPA_const 0) hf).2.2.1))
      (hGPA_invPos3 a₁ a₂ a₃ ((hGPA_bin _ _ (hGPA_const 0) (hGPA_neg hf)).2.2.1))).2.1

  have hGPA_Θ : ∀ i : Fin 3, IsGlobalPA (fun w => Θ w i) ∧ IsGlobalPA (fun x => Θ_inv x i) := by
    intro i; fin_cases i
    · refine ⟨?_, ?_⟩
      · change IsGlobalPA (fun w => (Θ w) 0)
        simpa only [Θ, emdTroughFwd, hMk0] using
          hGPA_odd3 (c₁ - δ_x / 2) (c₁ - δ_x / 4) c₁ (hGPA_coord 0)
      · change IsGlobalPA (fun x => (Θ_inv x) 0)
        simpa only [Θ_inv, emdTroughInv, hMk0] using
          hGPA_invOdd3 (c₁ - δ_x / 2) (c₁ - δ_x / 4) c₁ (hGPA_coord 0)
    · refine ⟨?_, ?_⟩
      · change IsGlobalPA (fun w => (Θ w) 1)
        simpa only [Θ, emdTroughFwd, hMk1] using
          (hGPA_bin _ _ (hGPA_const (Rm + 2))
            (hGPA_odd3 (31 / 16) (63 / 32) 2 (hGPA_coord 1))).1
      · change IsGlobalPA (fun x => (Θ_inv x) 1)
        simpa only [Θ_inv, emdTroughInv, hMk1] using
          hGPA_invOdd3 (31 / 16) (63 / 32) 2
            ((hGPA_bin _ _ (hGPA_coord 1) (hGPA_const (Rm + 2))).2.1)
    · refine ⟨?_, ?_⟩
      · change IsGlobalPA (fun w => (Θ w) 2)
        simpa only [Θ, emdTroughFwd, hMk2] using
          (hGPA_bin _ _ (hGPA_const cj) (hGPA_coord 2)).1
      · change IsGlobalPA (fun x => (Θ_inv x) 2)
        simpa only [Θ_inv, emdTroughInv, hMk2] using
          (hGPA_bin _ _ (hGPA_coord 2) (hGPA_const cj)).2.1

  have h1_a1 : (0 : ℝ) < 31 / 16 := by norm_num
  have h1_a12 : (31 / 16 : ℝ) < 63 / 32 := by norm_num
  have h1_a23 : (63 / 32 : ℝ) < 2 := by norm_num

  have hLeft_Θ : ∀ w : R3, Θ_inv (Θ w) = w := by
    intro w
    ext i; fin_cases i
    · change (Θ_inv (Θ w)) 0 = w 0
      dsimp only [Θ, Θ_inv, emdTroughFwd, emdTroughInv]
      rw [hMk0, hMk0, hOdd_leftInv ha10_pos ha12_lt ha23_lt]
    · change (Θ_inv (Θ w)) 1 = w 1
      dsimp only [Θ, Θ_inv, emdTroughFwd, emdTroughInv]
      rw [hMk1, hMk1, add_sub_cancel_left, hOdd_leftInv h1_a1 h1_a12 h1_a23]
    · change (Θ_inv (Θ w)) 2 = w 2
      dsimp only [Θ, Θ_inv, emdTroughFwd, emdTroughInv]
      rw [hMk2, hMk2]; ring

  have hRight_Θ : ∀ x : R3, Θ (Θ_inv x) = x := by
    intro x
    ext i; fin_cases i
    · change (Θ (Θ_inv x)) 0 = x 0
      dsimp only [Θ, Θ_inv, emdTroughFwd, emdTroughInv]
      rw [hMk0, hMk0, hOdd_rightInv ha10_pos ha12_lt ha23_lt]
    · change (Θ (Θ_inv x)) 1 = x 1
      dsimp only [Θ, Θ_inv, emdTroughFwd, emdTroughInv]
      rw [hMk1, hMk1, hOdd_rightInv h1_a1 h1_a12 h1_a23]; ring
    · change (Θ (Θ_inv x)) 2 = x 2
      dsimp only [Θ, Θ_inv, emdTroughFwd, emdTroughInv]
      rw [hMk2, hMk2]; ring

  have hMaps_Θinv : Set.MapsTo Θ_inv (eastMeridSlabDom c₁ Rm cj (5 / 32)) cubeBox532 := by
    intro x ⟨hx0, hx1_lo, hx1_hi, hx2⟩
    let w := Θ_inv x
    have hΘw : Θ w = x := hRight_Θ x
    have hw0 : |w 0| ≤ 1 := by
      have h0 : |emdPl3Odd (c₁ - δ_x / 2) (c₁ - δ_x / 4) c₁ (w 0)| ≤ c₁ := by
        change |(Θ w) 0| ≤ c₁; rw [hΘw]; exact hx0
      exact (hOdd_abs_le_a3 ha10_pos ha12_lt ha23_lt).mp h0
    have hw1 : |w 1| ≤ 1 := by
      have h1 : |emdPl3Odd (31 / 16) (63 / 32) 2 (w 1)| ≤ 2 := by
        have hΘ1 : (Θ w) 1 = Rm + 2 + emdPl3Odd (31 / 16) (63 / 32) 2 (w 1) := rfl
        rw [hΘw] at hΘ1
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      exact (hOdd_abs_le_a3 h1_a1 h1_a12 h1_a23).mp h1
    have hw2 : |w 2| ≤ 5 / 32 := by
      change |x 2 - cj| ≤ 5 / 32
      exact hx2
    exact ⟨max_le hw0 hw1, hw2⟩

  have hTrough_in : ∀ w : R3, 3 / 8 ≤ max (|w 0|) (|w 1|) → max (|w 0|) (|w 1|) ≤ 1 →
      |w 2| ≤ 3 / 16 →
      Θ w ∈ shellCollarInnerDom c₁ δ_x Rm ∧
      max (|(Θ w) 1|) (|(Θ w) 2|) = (Θ w) 1 ∧
      (max (|w 0|) (|w 1|) = 1 ↔
        (|(Θ w) 0| = c₁ ∨ (Θ w) 1 = Rm ∨ (Θ w) 1 = Rm + 4)) := by
    intro w hmax_lo hmax_hi hw2
    have hw0_le1 : |w 0| ≤ 1 := le_trans (le_max_left _ _) hmax_hi
    have hw1_le1 : |w 1| ≤ 1 := le_trans (le_max_right _ _) hmax_hi
    have hΘ0_le : |(Θ w) 0| ≤ c₁ :=
      (hOdd_abs_le_a3 ha10_pos ha12_lt ha23_lt).mpr hw0_le1
    have hOdd1_le2 : |emdPl3Odd (31 / 16) (63 / 32) 2 (w 1)| ≤ 2 :=
      (hOdd_abs_le_a3 h1_a1 h1_a12 h1_a23).mpr hw1_le1
    have hΘ1_def : (Θ w) 1 = Rm + 2 + emdPl3Odd (31 / 16) (63 / 32) 2 (w 1) := rfl
    have hΘ1_lo : Rm ≤ (Θ w) 1 := by linarith [(abs_le.mp hOdd1_le2).1]
    have hΘ1_hi : (Θ w) 1 ≤ Rm + 4 := by linarith [(abs_le.mp hOdd1_le2).2]
    have hΘ1_abs : |(Θ w) 1| = (Θ w) 1 := abs_of_nonneg (by linarith)
    have hΘ2_def : (Θ w) 2 = cj + w 2 := rfl
    have hΘ2_abs_lt : |(Θ w) 2| < Rm := by
      rw [hΘ2_def]
      rcases abs_le.mp hw2 with ⟨hw2_lo, hw2_hi⟩
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hMax12 : max (|(Θ w) 1|) (|(Θ w) 2|) = (Θ w) 1 := by
      rw [hΘ1_abs]
      exact max_eq_left (by linarith)
    have hCol_in : Θ w ∈ shellCollarInnerDom c₁ δ_x Rm := by
      refine ⟨⟨hΘ0_le, by rw [hMax12]; exact hΘ1_lo, by rw [hMax12]; exact hΘ1_hi⟩, ?_⟩
      rcases le_max_iff.mp hmax_lo with hw0_38 | hw1_38
      · exact Or.inl ((hOdd_abs_ge_a1 ha10_pos ha12_lt ha23_lt).mpr hw0_38)
      · right
        rw [hMax12]
        have h31 : (31 / 16 : ℝ) ≤ |emdPl3Odd (31 / 16) (63 / 32) 2 (w 1)| :=
          (hOdd_abs_ge_a1 h1_a1 h1_a12 h1_a23).mpr hw1_38
        rcases le_abs.mp h31 with hpos | hneg
        · right; linarith
        · left; linarith
    have hRim_iff : max (|w 0|) (|w 1|) = 1 ↔
        (|(Θ w) 0| = c₁ ∨ (Θ w) 1 = Rm ∨ (Θ w) 1 = Rm + 4) := by
      have h0_iff : |(Θ w) 0| = c₁ ↔ |w 0| = 1 :=
        hOdd_abs_eq_a3 ha10_pos ha12_lt ha23_lt
      have h1_neg1 : emdPl3Odd (31 / 16) (63 / 32) 2 (-1) = -2 := by
        rw [hOdd_of_nonpos h1_a1 h1_a12 h1_a23 (by norm_num), neg_neg,
          hPos_1 h1_a1 h1_a12 h1_a23]
      have h1_pos1 : emdPl3Odd (31 / 16) (63 / 32) 2 1 = 2 := by
        rw [hOdd_of_nonneg h1_a1 h1_a12 h1_a23 (by norm_num),
          hPos_1 h1_a1 h1_a12 h1_a23]
      have h1_Rm_iff : (Θ w) 1 = Rm ↔ w 1 = -1 := by
        rw [hΘ1_def]
        constructor
        · intro h
          have heq : emdPl3Odd (31 / 16) (63 / 32) 2 (w 1) =
              emdPl3Odd (31 / 16) (63 / 32) 2 (-1) := by linarith
          exact (hOdd_strictMono h1_a1 h1_a12 h1_a23).injective heq
        · intro hw1; rw [hw1]; linarith
      have h1_Rm4_iff : (Θ w) 1 = Rm + 4 ↔ w 1 = 1 := by
        rw [hΘ1_def]
        constructor
        · intro h
          have heq : emdPl3Odd (31 / 16) (63 / 32) 2 (w 1) =
              emdPl3Odd (31 / 16) (63 / 32) 2 1 := by linarith
          exact (hOdd_strictMono h1_a1 h1_a12 h1_a23).injective heq
        · intro hw1; rw [hw1]; linarith
      rw [h0_iff, h1_Rm_iff, h1_Rm4_iff]
      constructor
      · intro hm1
        by_cases h0 : |w 0| = 1
        · exact Or.inl h0
        · have h0_lt : |w 0| < 1 := lt_of_le_of_ne hw0_le1 h0
          have h1_eq : |w 1| = 1 := by
            rcases max_choice (|w 0|) (|w 1|) with hmx | hmx <;> linarith
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h1_eq with hw1_p | hw1_n
          · exact Or.inr (Or.inr hw1_p)
          · exact Or.inr (Or.inl hw1_n)
      · rintro (h0 | hw1_n | hw1_p)
        · exact le_antisymm hmax_hi (by rw [← h0]; exact le_max_left _ _)
        · have h1 : |w 1| = 1 := by rw [hw1_n]; norm_num
          exact le_antisymm hmax_hi (by rw [← h1]; exact le_max_right _ _)
        · have h1 : |w 1| = 1 := by rw [hw1_p]; norm_num
          exact le_antisymm hmax_hi (by rw [← h1]; exact le_max_right _ _)
    exact ⟨hCol_in, hMax12, hRim_iff⟩

  have hSlab_bdry : ∀ x ∈ eastMeridSlabDom c₁ Rm cj (5 / 32),
      (|x 0| = c₁ → |(Θ_inv x) 0| = 1) ∧
      (x 1 = Rm → (Θ_inv x) 1 = -1) ∧
      (x 1 = Rm + 4 → (Θ_inv x) 1 = 1) := by
    intro x _
    let w := Θ_inv x
    have hΘw : Θ w = x := hRight_Θ x
    refine ⟨?_, ?_, ?_⟩
    · intro hx0
      have h0 : |emdPl3Odd (c₁ - δ_x / 2) (c₁ - δ_x / 4) c₁ (w 0)| = c₁ := by
        change |(Θ w) 0| = c₁; rw [hΘw]; exact hx0
      exact (hOdd_abs_eq_a3 ha10_pos ha12_lt ha23_lt).mp h0
    · intro hx1
      have hΘ1 : Rm + 2 + emdPl3Odd (31 / 16) (63 / 32) 2 (w 1) = Rm := by
        change (Θ w) 1 = Rm; rw [hΘw]; exact hx1
      have h1_neg1 : emdPl3Odd (31 / 16) (63 / 32) 2 (-1) = -2 := by
        rw [hOdd_of_nonpos h1_a1 h1_a12 h1_a23 (by norm_num), neg_neg,
          hPos_1 h1_a1 h1_a12 h1_a23]
      exact (hOdd_strictMono h1_a1 h1_a12 h1_a23).injective (by linarith)
    · intro hx1
      have hΘ1 : Rm + 2 + emdPl3Odd (31 / 16) (63 / 32) 2 (w 1) = Rm + 4 := by
        change (Θ w) 1 = Rm + 4; rw [hΘw]; exact hx1
      have h1_pos1 : emdPl3Odd (31 / 16) (63 / 32) 2 1 = 2 := by
        rw [hOdd_of_nonneg h1_a1 h1_a12 h1_a23 (by norm_num),
          hPos_1 h1_a1 h1_a12 h1_a23]
      exact (hOdd_strictMono h1_a1 h1_a12 h1_a23).injective (by linarith)

  have hTrough_waist : ∀ w : R3,
      (|(Θ w) 0| ≤ c₁ - δ_x / 4 ∧ Rm + 1 / 32 ≤ (Θ w) 1 ∧ (Θ w) 1 ≤ Rm + 4 - 1 / 32) ↔
        max (|w 0|) (|w 1|) ≤ 1 / 2 := by
    intro w
    have h0_iff : |(Θ w) 0| ≤ c₁ - δ_x / 4 ↔ |w 0| ≤ 1 / 2 :=
      hOdd_abs_le_a2 ha10_pos ha12_lt ha23_lt
    have h1_iff : (Rm + 1 / 32 ≤ (Θ w) 1 ∧ (Θ w) 1 ≤ Rm + 4 - 1 / 32) ↔ |w 1| ≤ 1 / 2 := by
      have hΘ1_def : (Θ w) 1 = Rm + 2 + emdPl3Odd (31 / 16) (63 / 32) 2 (w 1) := rfl
      rw [hΘ1_def]
      have hAbs : (Rm + 1 / 32 ≤ Rm + 2 + emdPl3Odd (31 / 16) (63 / 32) 2 (w 1) ∧
          Rm + 2 + emdPl3Odd (31 / 16) (63 / 32) 2 (w 1) ≤ Rm + 4 - 1 / 32) ↔
          |emdPl3Odd (31 / 16) (63 / 32) 2 (w 1)| ≤ 63 / 32 := by
        rw [abs_le]
        constructor <;> intro h <;> exact ⟨by linarith, by linarith⟩
      exact hAbs.trans (hOdd_abs_le_a2 h1_a1 h1_a12 h1_a23)
    rw [h0_iff, h1_iff, max_le_iff]

  
  
  
  have hCont_Θ : Continuous Θ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (continuous_pi fun i => (hGPA_Θ i).1.1)
  have hCont_Θinv : Continuous Θ_inv :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (continuous_pi fun i => (hGPA_Θ i).2.1)

  let C_in : Set R3 := shellCollarInnerDom c₁ δ_x Rm
  let C_sh : Set R3 := shellCollarDom c₁ δ_x Rm
  let C_two : Set R3 := shellCollarTwoDom c₁ δ_x Rm
  let K_peel : Set R3 := emdPeelDom c₁ δ_x Rm

  have hSub_in_sh : C_in ⊆ C_sh := by
    rintro x ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rcases h2 with h2a | h2b | h2c
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))

  have hSub_sh_two : C_sh ⊆ C_two := by
    rintro x ⟨⟨hx0, hlo, hhi⟩, h2⟩
    exact ⟨by linarith, by linarith, by linarith, h2⟩

  have hSub_peel_two : K_peel ⊆ C_two := by
    rintro x ⟨hx0, hlo, hhi, h2⟩
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    rcases h2 with h2a | h2b | h2c
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))

  have hCont_M12 : Continuous (fun x : R3 => max (|x 1|) (|x 2|)) :=
    (hCont_coord 1).abs.max (hCont_coord 2).abs
  have hCont_M01 : Continuous (fun w : R3 => max (|w 0|) (|w 1|)) :=
    (hCont_coord 0).abs.max (hCont_coord 1).abs

  have hComp_Ctwo : IsCompact C_two := by
    have hClosed : IsClosed C_two := by
      have hEq : C_two =
          {x : R3 | |x 0| ≤ c₁ + δ_x} ∩
          {x : R3 | Rm - 1 / 8 ≤ max (|x 1|) (|x 2|)} ∩
          {x : R3 | max (|x 1|) (|x 2|) ≤ Rm + 4 + 1 / 8} ∩
          ({x : R3 | c₁ - δ_x ≤ |x 0|} ∪
            {x : R3 | max (|x 1|) (|x 2|) ≤ Rm + 1 / 8} ∪
            {x : R3 | Rm + 4 - 1 / 8 ≤ max (|x 1|) (|x 2|)}) := by
        ext x
        simp only [C_two, shellCollarTwoDom, Set.mem_inter_iff, Set.mem_union,
          Set.mem_ofPred_eq]
        tauto
      rw [hEq]
      exact (((isClosed_le (hCont_coord 0).abs continuous_const).inter
        (isClosed_le continuous_const hCont_M12)).inter
        (isClosed_le hCont_M12 continuous_const)).inter
        (((isClosed_le continuous_const (hCont_coord 0).abs).union
          (isClosed_le hCont_M12 continuous_const)).union
          (isClosed_le continuous_const hCont_M12))
    let B : ℝ := Rm + 5
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * B)) hClosed ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hBound : ∀ i : Fin 3, |x i| ≤ B := by
      intro i; fin_cases i
      · change |x 0| ≤ Rm + 5; linarith [hx.1]
      · change |x 1| ≤ Rm + 5; linarith [le_trans (le_max_left _ _) hx.2.2.1]
      · change |x 2| ≤ Rm + 5; linarith [le_trans (le_max_right _ _) hx.2.2.1]
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ B ^ 2 := by
      intro i; have hi := hBound i; have h0 := abs_nonneg (x i); nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nn : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith

  obtain ⟨_, _, _, _, hPL_Ctwo, _, _, hSub_βCsh_Wm, _, _, _, _, _, _, _, _, _, hPi_Cin, _⟩ :=
    hShell
  have hPA_β : IsPiecewiseAffineMapOn C_two β_sh := hPL_Ctwo.1
  have hCont_βinv : ContinuousOn β_sh_inv (β_sh '' C_two) := hPL_Ctwo.2.1.1
  have hLeft_β : ∀ x ∈ C_two, β_sh_inv (β_sh x) = x := hPL_Ctwo.2.2.2.2.1
  have hInj_β : Set.InjOn β_sh C_two := by
    intro x₁ hx₁ x₂ hx₂ hEq
    calc x₁ = β_sh_inv (β_sh x₁) := (hLeft_β x₁ hx₁).symm
      _ = β_sh_inv (β_sh x₂) := by rw [hEq]
      _ = x₂ := hLeft_β x₂ hx₂

  have hOpen_troughImg : ∀ (S : Set R3), IsOpen S →
      (∀ w ∈ S, 3 / 8 ≤ max (|w 0|) (|w 1|) ∧ max (|w 0|) (|w 1|) ≤ 1 ∧ |w 2| ≤ 3 / 16) →
      IsOpen (Θ '' S) ∧ Θ '' S ⊆ interior C_two ∧ IsOpen ((β_sh ∘ Θ) '' S) := by
    intro S hOpen_S hSub_S
    have hImg_eq : Θ '' S = Θ_inv ⁻¹' S := by
      ext x; constructor
      · rintro ⟨w, hw, rfl⟩; simp [hLeft_Θ w, hw]
      · intro hx; exact ⟨Θ_inv x, hx, hRight_Θ x⟩
    have hOpen_ΘS : IsOpen (Θ '' S) := by
      rw [hImg_eq]; exact hOpen_S.preimage hCont_Θinv
    have hSub_Ctwo : Θ '' S ⊆ C_two := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hSub_S w hw
      exact hSub_sh_two (hSub_in_sh (hTrough_in w h1 h2 h3).1)
    have hSub_int : Θ '' S ⊆ interior C_two := interior_maximal hSub_Ctwo hOpen_ΘS
    have hOpen_βΘS : IsOpen ((β_sh ∘ Θ) '' S) := by
      rw [Set.image_comp]
      exact _hTK.2.2.1 C_two (Θ '' S) β_sh hComp_Ctwo hPA_β hInj_β hOpen_ΘS hSub_int
    exact ⟨hOpen_ΘS, hSub_int, hOpen_βΘS⟩

  let U_core : Set R3 :=
    {w : R3 | 3 / 8 < max (|w 0|) (|w 1|) ∧ max (|w 0|) (|w 1|) < 1 ∧ |w 2| < 1 / 16}
  let U_trough : Set R3 :=
    {w : R3 | 3 / 8 < max (|w 0|) (|w 1|) ∧ max (|w 0|) (|w 1|) < 1 ∧ |w 2| < 3 / 16}
  let U_core_in : Set R3 :=
    {w : R3 | 3 / 8 < max (|w 0|) (|w 1|) ∧ max (|w 0|) (|w 1|) < 1 / 2 ∧ |w 2| < 1 / 16}

  have hOpen_box : ∀ (r_hi z_hi : ℝ),
      IsOpen {w : R3 | 3 / 8 < max (|w 0|) (|w 1|) ∧ max (|w 0|) (|w 1|) < r_hi ∧ |w 2| < z_hi} := by
    intro r_hi z_hi
    have hEq : {w : R3 | 3 / 8 < max (|w 0|) (|w 1|) ∧ max (|w 0|) (|w 1|) < r_hi ∧ |w 2| < z_hi} =
        {w : R3 | 3 / 8 < max (|w 0|) (|w 1|)} ∩
        ({w : R3 | max (|w 0|) (|w 1|) < r_hi} ∩ {w : R3 | |w 2| < z_hi}) := rfl
    rw [hEq]
    exact (isOpen_lt continuous_const hCont_M01).inter
      ((isOpen_lt hCont_M01 continuous_const).inter
        (isOpen_lt (hCont_coord 2).abs continuous_const))

  obtain ⟨_, hUcore_intCtwo, hOpen_OB⟩ := hOpen_troughImg U_core (hOpen_box 1 (1 / 16))
    (fun _ ⟨h1, h2, h3⟩ => ⟨le_of_lt h1, le_of_lt h2, by linarith⟩)
  obtain ⟨_, _, hOpen_Vtrough⟩ := hOpen_troughImg U_trough (hOpen_box 1 (3 / 16))
    (fun _ ⟨h1, h2, h3⟩ => ⟨le_of_lt h1, le_of_lt h2, le_of_lt h3⟩)
  obtain ⟨_, _, hOpen_OB_in⟩ := hOpen_troughImg U_core_in (hOpen_box (1 / 2) (1 / 16))
    (fun _ ⟨h1, h2, h3⟩ => ⟨le_of_lt h1, by linarith, by linarith⟩)

  have hOB_sub_V : O_B_core ⊆ V_trough := by
    exact Set.image_mono (fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, by linarith⟩)

  
  have hMem_slice_iff : ∀ w ∈ U_core,
      β_sh (Θ w) ∈ M_slice ↔ max (|w 0|) (|w 1|) ≤ 1 / 2 := by
    intro w ⟨hw_lo, hw_hi, hw2⟩
    let x := Θ w
    obtain ⟨hx_Cin, hx_max12, _⟩ := hTrough_in w (le_of_lt hw_lo) (le_of_lt hw_hi) (by linarith)
    have hx_Csh : x ∈ C_sh := hSub_in_sh hx_Cin
    have hx_Ctwo : x ∈ C_two := hSub_sh_two hx_Csh
    have hβx_Wm : β_sh x ∈ W_m := hSub_βCsh_Wm ⟨x, hx_Csh, rfl⟩
    have hPi_x : Pi_m (β_sh x) = (x 1, x 2) := hPi_Cin x hx_Cin
    have hx1_ge_Rm : Rm ≤ x 1 := by
      have := hx_Cin.1.2.1; rwa [hx_max12] at this
    have hx1_le_Rm4 : x 1 ≤ Rm + 4 := by
      have := hx_Cin.1.2.2; rwa [hx_max12] at this
    have hx2_eq : x 2 = cj + w 2 := rfl
    rcases abs_lt.mp hw2 with ⟨hw2_lo, hw2_hi⟩
    have hPi1_nn : 0 ≤ (Pi_m (β_sh x)).1 := by rw [hPi_x]; linarith
    have hPi2_lo : t_minus ≤ (Pi_m (β_sh x)).2 := by rw [hPi_x, hx2_eq]; linarith [ht_minus.2]
    have hPi2_hi : (Pi_m (β_sh x)).2 ≤ t_plus := by rw [hPi_x, hx2_eq]; linarith [ht_plus.1]
    have hSlice_peel : β_sh x ∈ M_slice ↔ x ∉ interior K_peel := by
      dsimp only [M_slice, emdSliceSet]
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, hβx_Wm, hPi1_nn, hPi2_lo, hPi2_hi,
        true_and, and_true]
      apply not_iff_not.mpr
      constructor
      · rintro ⟨u, hu_int, hEq⟩
        have hu_Ctwo : u ∈ C_two := hSub_peel_two (interior_subset hu_int)
        have hux : u = x := hInj_β hu_Ctwo hx_Ctwo hEq
        rwa [← hux]
      · intro hx_int
        exact ⟨x, hx_int, rfl⟩
    rw [hSlice_peel]
    constructor
    · intro hx_not_int
      by_contra h_gt
      rw [not_le] at h_gt
      let U_peel : Set R3 :=
        {u : R3 | |u 0| < c₁ + δ_x / 2 ∧
          Rm - 1 / 16 < max (|u 1|) (|u 2|) ∧
          max (|u 1|) (|u 2|) < Rm + 4 + 1 / 16 ∧
          (c₁ - δ_x / 4 < |u 0| ∨ max (|u 1|) (|u 2|) < Rm + 1 / 32 ∨
            Rm + 4 - 1 / 32 < max (|u 1|) (|u 2|))}
      have hOpen_Upeel : IsOpen U_peel := by
        have hEq : U_peel =
            {u : R3 | |u 0| < c₁ + δ_x / 2} ∩
            {u : R3 | Rm - 1 / 16 < max (|u 1|) (|u 2|)} ∩
            {u : R3 | max (|u 1|) (|u 2|) < Rm + 4 + 1 / 16} ∩
            ({u : R3 | c₁ - δ_x / 4 < |u 0|} ∪
              {u : R3 | max (|u 1|) (|u 2|) < Rm + 1 / 32} ∪
              {u : R3 | Rm + 4 - 1 / 32 < max (|u 1|) (|u 2|)}) := by
          ext u
          simp only [U_peel, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
          tauto
        rw [hEq]
        exact (((isOpen_lt (hCont_coord 0).abs continuous_const).inter
          (isOpen_lt continuous_const hCont_M12)).inter
          (isOpen_lt hCont_M12 continuous_const)).inter
          (((isOpen_lt continuous_const (hCont_coord 0).abs).union
            (isOpen_lt hCont_M12 continuous_const)).union
            (isOpen_lt continuous_const hCont_M12))
      have hSub_Upeel : U_peel ⊆ K_peel := by
        rintro u ⟨hu0, hlo, hhi, hdisj⟩
        refine ⟨le_of_lt hu0, le_of_lt hlo, le_of_lt hhi, ?_⟩
        rcases hdisj with h1 | h2 | h3
        · exact Or.inl (le_of_lt h1)
        · exact Or.inr (Or.inl (le_of_lt h2))
        · exact Or.inr (Or.inr (le_of_lt h3))
      have hx_Upeel : x ∈ U_peel := by
        have h_not_waist : ¬ (|x 0| ≤ c₁ - δ_x / 4 ∧ Rm + 1 / 32 ≤ x 1 ∧ x 1 ≤ Rm + 4 - 1 / 32) :=
          fun hw_ok => (not_le_of_gt h_gt) ((hTrough_waist w).mp hw_ok)
        refine ⟨by linarith [hx_Cin.1.1], by rw [hx_max12]; linarith,
          by rw [hx_max12]; linarith, ?_⟩
        rw [hx_max12]
        by_contra h_none
        exact h_not_waist ⟨not_lt.mp fun h => h_none (Or.inl h),
          not_lt.mp fun h => h_none (Or.inr (Or.inl h)),
          not_lt.mp fun h => h_none (Or.inr (Or.inr h))⟩
      exact hx_not_int (interior_maximal hSub_Upeel hOpen_Upeel hx_Upeel)
    · intro hmax_le hx_int
      obtain ⟨hx0_waist, hx1_waist_lo, hx1_waist_hi⟩ := (hTrough_waist w).mpr hmax_le
      obtain ⟨ε, hε_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
      let x_star : R3 := BraidClosure.mkR3 0 (Rm + 2) (x 2)
      let D : ℝ := ‖x_star - x‖
      have hD_nn : 0 ≤ D := norm_nonneg _
      have hDen_pos : 0 < 2 * (D + 1) := by linarith
      let τ : ℝ := min (1 / 2) (ε / (2 * (D + 1)))
      have hτ_pos : 0 < τ := lt_min (by norm_num) (div_pos hε_pos hDen_pos)
      have hτ_le_half : τ ≤ 1 / 2 := min_le_left _ _
      have hτ_le_div : τ ≤ ε / (2 * (D + 1)) := min_le_right _ _
      have hτ_mul : τ * (2 * (D + 1)) ≤ ε := (le_div_iff₀ hDen_pos).mp hτ_le_div
      let x_τ : R3 := (1 - τ) • x + τ • x_star
      have hDiff_τ : x_τ - x = τ • (x_star - x) := by dsimp [x_τ]; module
      have hDist_lt : dist x_τ x < ε := by
        rw [dist_eq_norm, hDiff_τ, norm_smul, Real.norm_of_nonneg (le_of_lt hτ_pos)]
        change τ * D < ε
        nlinarith
      have hxτ_peel : x_τ ∈ K_peel := interior_subset (hBall hDist_lt)
      have hxτ0 : x_τ 0 = (1 - τ) * x 0 := by
        change (1 - τ) * x 0 + τ * (x_star 0) = (1 - τ) * x 0
        rw [hMk0]; ring
      have hxτ1 : x_τ 1 = (1 - τ) * x 1 + τ * (Rm + 2) := by
        change (1 - τ) * x 1 + τ * (x_star 1) = (1 - τ) * x 1 + τ * (Rm + 2)
        rw [hMk1]
      have hxτ2 : x_τ 2 = x 2 := by
        change (1 - τ) * x 2 + τ * (x_star 2) = x 2
        rw [hMk2]; ring
      have hxτ0_abs_lt : |x_τ 0| < c₁ - δ_x / 4 := by
        rw [hxτ0, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - τ)]
        have h1 : (1 - τ) * |x 0| ≤ (1 - τ) * (c₁ - δ_x / 4) :=
          mul_le_mul_of_nonneg_left hx0_waist (by linarith)
        have h2 : 0 < c₁ - δ_x / 4 := by linarith
        nlinarith
      have hxτ1_lo : Rm + 1 / 32 < x_τ 1 := by rw [hxτ1]; nlinarith
      have hxτ1_hi : x_τ 1 < Rm + 4 - 1 / 32 := by rw [hxτ1]; nlinarith
      have hx2_abs_lt : |x 2| < Rm := by
        rw [hx2_eq]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have hxτ1_abs : |x_τ 1| = x_τ 1 := abs_of_nonneg (by linarith)
      have hxτ_max : max (|x_τ 1|) (|x_τ 2|) = x_τ 1 := by
        rw [hxτ1_abs, hxτ2]
        exact max_eq_left (by linarith)
      rcases hxτ_peel.2.2.2 with h1 | h2 | h3
      · linarith
      · rw [hxτ_max] at h2; linarith
      · rw [hxτ_max] at h3; linarith

  
  have hSub_OBin_slice : (β_sh ∘ Θ) '' U_core_in ⊆ M_slice := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hMem_slice_iff w ⟨hw.1, by linarith [hw.2.1], hw.2.2⟩).mpr (le_of_lt hw.2.1)

  have hSub_OBin_int : (β_sh ∘ Θ) '' U_core_in ⊆ interior M_slice :=
    interior_maximal hSub_OBin_slice hOpen_OB_in

  have hStrip_eq : O_B_core ∩ (M_slice \ interior M_slice) = ι_strip '' cylStrip116 := by
    ext y
    constructor
    · rintro ⟨⟨w, hw_core, rfl⟩, hy_slice, hy_not_int⟩
      change β_sh (Θ w) ∈ M_slice at hy_slice
      change β_sh (Θ w) ∉ interior M_slice at hy_not_int
      have hmax_le : max (|w 0|) (|w 1|) ≤ 1 / 2 := (hMem_slice_iff w hw_core).mp hy_slice
      have hmax_ge : 1 / 2 ≤ max (|w 0|) (|w 1|) := by
        by_contra h_lt
        rw [not_le] at h_lt
        exact hy_not_int (hSub_OBin_int ⟨w, ⟨hw_core.1, h_lt, hw_core.2.2⟩, rfl⟩)
      have hmax_eq : max (|w 0|) (|w 1|) = 1 / 2 := le_antisymm hmax_le hmax_ge
      let z : R3 := BraidClosure.mkR3 (2 * w 0) (2 * w 1) (w 2)
      refine ⟨z, ?_, ?_⟩
      · refine ⟨?_, by simpa only [z, hMk2] using hw_core.2.2⟩
        simp only [z, hMk0, hMk1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have : max (2 * |w 0|) (2 * |w 1|) = 2 * max (|w 0|) (|w 1|) :=
          (mul_max_of_nonneg (|w 0|) (|w 1|) (by norm_num : (0 : ℝ) ≤ 2)).symm
        rw [this, hmax_eq]; norm_num
      · dsimp only [ι_strip]
        congr 1; congr 1
        ext i; fin_cases i
        · change (2 * w 0) / 2 = w 0; ring
        · change (2 * w 1) / 2 = w 1; ring
        · change w 2 = w 2; rfl
    · rintro ⟨z, ⟨hz_max, hz2⟩, rfl⟩
      let w : R3 := BraidClosure.mkR3 (z 0 / 2) (z 1 / 2) (z 2)
      have hw_max : max (|w 0|) (|w 1|) = 1 / 2 := by
        simp only [w, hMk0, hMk1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have : max (|z 0| / 2) (|z 1| / 2) = max (|z 0|) (|z 1|) / 2 := by
          rw [div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul,
            ← mul_max_of_nonneg (|z 0|) (|z 1|) (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
        rw [this, hz_max]
      have hw_core : w ∈ U_core :=
        ⟨by rw [hw_max]; norm_num, by rw [hw_max]; norm_num, by simpa [w, hMk2] using hz2⟩
      have hy_OB : β_sh (Θ w) ∈ O_B_core := ⟨w, hw_core, rfl⟩
      have hy_slice : β_sh (Θ w) ∈ M_slice :=
        (hMem_slice_iff w hw_core).mpr (le_of_eq hw_max)
      refine ⟨hy_OB, hy_slice, fun hy_int => ?_⟩
      let γ_rad : ℝ → R3 := fun s => BraidClosure.mkR3 ((1 + s) * w 0) ((1 + s) * w 1) (w 2)
      have hγ0 : γ_rad 0 = w := by
        ext i; fin_cases i <;> simp [γ_rad, BraidClosure.mkR3]
      have hCont_γrad : Continuous γ_rad := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact ((continuous_const.add continuous_id).mul continuous_const)
        · exact ((continuous_const.add continuous_id).mul continuous_const)
        · exact continuous_const
      have hΘw_int : Θ w ∈ interior C_two := hUcore_intCtwo ⟨w, hw_core, rfl⟩
      have hContAt_β : ContinuousAt β_sh (Θ w) :=
        hPA_β.1.continuousAt (mem_interior_iff_mem_nhds.mp hΘw_int)
      let g_rad : ℝ → R3 := fun s => β_sh (Θ (γ_rad s))
      have hContAt_g : ContinuousAt g_rad 0 := by
        have hContAt_β' : ContinuousAt β_sh (Θ (γ_rad 0)) := by rwa [hγ0]
        exact ContinuousAt.comp hContAt_β' (hCont_Θ.comp hCont_γrad).continuousAt
      have hg0_int : g_rad 0 ∈ interior M_slice := by
        dsimp [g_rad]; rwa [hγ0]
      have hNhds := hContAt_g.preimage_mem_nhds (isOpen_interior.mem_nhds hg0_int)
      obtain ⟨δ, hδ_pos, hBall_δ⟩ := Metric.mem_nhds_iff.mp hNhds
      let s₀ : ℝ := min (1 / 4) (δ / 2)
      have hs₀_pos : 0 < s₀ := lt_min (by norm_num) (by linarith)
      have hs₀_le : s₀ ≤ 1 / 4 := min_le_left _ _
      have hs₀_lt_δ : dist s₀ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs₀_pos]
        exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hg_s₀_slice : g_rad s₀ ∈ M_slice := interior_subset (hBall_δ hs₀_lt_δ)
      have hw_s₀_max : max (|(γ_rad s₀) 0|) (|(γ_rad s₀) 1|) = (1 + s₀) * (1 / 2) := by
        simp only [γ_rad, hMk0, hMk1, abs_mul, abs_of_pos (by linarith : 0 < 1 + s₀)]
        rw [← mul_max_of_nonneg (|w 0|) (|w 1|) (by linarith : 0 ≤ 1 + s₀), hw_max]
      have hw_s₀_core : γ_rad s₀ ∈ U_core :=
        ⟨by rw [hw_s₀_max]; linarith, by rw [hw_s₀_max]; linarith,
          by simpa [γ_rad, hMk2] using hw_core.2.2⟩
      have h_le_half := (hMem_slice_iff (γ_rad s₀) hw_s₀_core).mp hg_s₀_slice
      rw [hw_s₀_max] at h_le_half
      linarith

  
  
  
  let emdCylCoreLoop : ℝ → R3 := fun t =>
    let p := sqPerimParam 1 (8 * t)
    BraidClosure.mkR3 p.1 p.2 0

  have hSqPerim_Ico : ∀ t : ℝ, 0 ≤ t → t < 1 →
      sqPerimParam 1 (8 * t) =
        if 8 * t < 2 then (1, -1 + 8 * t)
        else if 8 * t < 4 then (3 - 8 * t, 1)
        else if 8 * t < 6 then (-1, 5 - 8 * t)
        else (-7 + 8 * t, -1) := by
    intro t ht0 ht1
    have hdiv : 8 * t / 8 = t := by ring
    have hfl : Int.floor t = 0 := by
      rw [Int.floor_eq_iff]; norm_num; exact ⟨ht0, ht1⟩
    have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    simp only [sqPerimParam, hr, ↓reduceIte, mul_one]
    rw [hdiv, hfl]
    simp only [Int.cast_zero, mul_zero, sub_zero]

  have hSqPerim_0 : sqPerimParam 1 (8 * 0) = (1, -1) := by
    rw [hSqPerim_Ico 0 le_rfl (by norm_num)]; norm_num
  have hSqPerim_1 : sqPerimParam 1 (8 * 1) = (1, -1) := by
    have hfl : Int.floor ((8 * (1 : ℝ)) / (8 * (1 : ℝ))) = 1 := by
      rw [show (8 * (1 : ℝ)) / (8 * (1 : ℝ)) = 1 by ring]; exact Int.floor_one
    have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    simp only [sqPerimParam, hr, ↓reduceIte, hfl]; norm_num

  have hLoop_cyl : emdCylCoreLoop 0 = emdCylCoreLoop 1 := by
    dsimp only [emdCylCoreLoop]; rw [hSqPerim_0, hSqPerim_1]

  have hSeg1 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), sqPerimParam 1 (8 * t) = (1, -1 + 8 * t) := by
    intro t ⟨ht0, ht14⟩
    rw [hSqPerim_Ico t ht0 (by linarith)]
    rcases lt_or_eq_of_le ht14 with hlt | rfl
    · split_ifs with h1 h2 h3
      · rfl
      · exfalso; linarith
      · exfalso; linarith
      · exfalso; linarith
    · norm_num
  have hSeg2 : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2), sqPerimParam 1 (8 * t) = (3 - 8 * t, 1) := by
    intro t ⟨ht14, ht12⟩
    rw [hSqPerim_Ico t (by linarith) (by linarith)]
    rcases lt_or_eq_of_le ht12 with hlt | rfl
    · split_ifs with h1 h2 h3
      · exfalso; linarith
      · rfl
      · exfalso; linarith
      · exfalso; linarith
    · norm_num
  have hSeg3 : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (3 / 4), sqPerimParam 1 (8 * t) = (-1, 5 - 8 * t) := by
    intro t ⟨ht12, ht34⟩
    rw [hSqPerim_Ico t (by linarith) (by linarith)]
    rcases lt_or_eq_of_le ht34 with hlt | rfl
    · split_ifs with h1 h2 h3
      · exfalso; linarith
      · exfalso; linarith
      · rfl
      · exfalso; linarith
    · norm_num
  have hSeg4 : ∀ t ∈ Set.Icc (3 / 4 : ℝ) 1, sqPerimParam 1 (8 * t) = (-7 + 8 * t, -1) := by
    intro t ⟨ht34, ht1⟩
    rcases lt_or_eq_of_le ht1 with hlt | rfl
    · rw [hSqPerim_Ico t (by linarith) hlt]
      split_ifs with h1 h2 h3
      · exfalso; linarith
      · exfalso; linarith
      · exfalso; linarith
      · rfl
    · rw [hSqPerim_1]; norm_num

  have hCont_affR3 : ∀ (f₀ f₁ : ℝ → ℝ), Continuous f₀ → Continuous f₁ →
      Continuous (fun t => BraidClosure.mkR3 (f₀ t) (f₁ t) 0) := by
    intro f₀ f₁ hc₀ hc₁
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact hc₀
    · exact hc₁
    · exact continuous_const

  have hCont_cyl : ContinuousOn emdCylCoreLoop (Set.Icc (0 : ℝ) 1) := by
    have hC1 : ContinuousOn emdCylCoreLoop (Set.Icc (0 : ℝ) (1 / 4)) :=
      (hCont_affR3 (fun _ => 1) (fun t => -1 + 8 * t) continuous_const
        (continuous_const.add (continuous_const.mul continuous_id))).continuousOn.congr
        (fun t ht => by dsimp only [emdCylCoreLoop]; rw [hSeg1 t ht])
    have hC2 : ContinuousOn emdCylCoreLoop (Set.Icc (1 / 4 : ℝ) (1 / 2)) :=
      (hCont_affR3 (fun t => 3 - 8 * t) (fun _ => 1)
        (continuous_const.sub (continuous_const.mul continuous_id))
        continuous_const).continuousOn.congr
        (fun t ht => by dsimp only [emdCylCoreLoop]; rw [hSeg2 t ht])
    have hC3 : ContinuousOn emdCylCoreLoop (Set.Icc (1 / 2 : ℝ) (3 / 4)) :=
      (hCont_affR3 (fun _ => -1) (fun t => 5 - 8 * t) continuous_const
        (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn.congr
        (fun t ht => by dsimp only [emdCylCoreLoop]; rw [hSeg3 t ht])
    have hC4 : ContinuousOn emdCylCoreLoop (Set.Icc (3 / 4 : ℝ) 1) :=
      (hCont_affR3 (fun t => -7 + 8 * t) (fun _ => -1)
        (continuous_const.add (continuous_const.mul continuous_id))
        continuous_const).continuousOn.congr
        (fun t ht => by dsimp only [emdCylCoreLoop]; rw [hSeg4 t ht])
    have hC12 := hC1.union_of_isClosed hC2 isClosed_Icc isClosed_Icc
    have hC34 := hC3.union_of_isClosed hC4 isClosed_Icc isClosed_Icc
    have hC1234 := hC12.union_of_isClosed hC34
      (isClosed_Icc.union isClosed_Icc) (isClosed_Icc.union isClosed_Icc)
    refine hC1234.mono ?_
    intro t ⟨ht0, ht1⟩
    rcases le_total t (1 / 2) with h12 | h12
    · left
      rcases le_total t (1 / 4) with h14 | h14
      · exact Or.inl ⟨ht0, h14⟩
      · exact Or.inr ⟨h14, h12⟩
    · right
      rcases le_total t (3 / 4) with h34 | h34
      · exact Or.inl ⟨h12, h34⟩
      · exact Or.inr ⟨h34, ht1⟩

  have hMaps_cyl : Set.MapsTo emdCylCoreLoop (Set.Icc (0 : ℝ) 1) cylStrip116 := by
    intro t ⟨ht0, ht1⟩
    refine ⟨?_, by simp [emdCylCoreLoop, hMk2]⟩
    dsimp only [emdCylCoreLoop]
    rw [hMk0, hMk1]
    rcases le_total t (1 / 4) with h14 | h14
    · rw [hSeg1 t ⟨ht0, h14⟩]; dsimp
      rw [abs_one, max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]
    · rcases le_total t (1 / 2) with h12 | h12
      · rw [hSeg2 t ⟨h14, h12⟩]; dsimp
        rw [abs_one, max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]
      · rcases le_total t (3 / 4) with h34 | h34
        · rw [hSeg3 t ⟨h12, h34⟩]; dsimp
          rw [show |(-1 : ℝ)| = 1 by norm_num,
            max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]
        · rw [hSeg4 t ⟨h34, ht1⟩]; dsimp
          rw [show |(-1 : ℝ)| = 1 by norm_num,
            max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]

  
  let Φ_tor : R3 → R3 := fun v =>
    BraidClosure.mkR3 ((9 / 4 : ℝ) * v 0) ((9 / 4 : ℝ) * v 1) 0
  let π_S1 : R3 → AddCircle (1 : ℝ) := fun v => modelLonProj (Φ_tor v)

  have hCont_Φtor : Continuous Φ_tor := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const.mul (hCont_coord 0)
    · exact continuous_const.mul (hCont_coord 1)
    · exact continuous_const

  have hMaps_Φtor : Set.MapsTo Φ_tor cylStrip116 (plSolidTorus (1 / 2)) := by
    intro v ⟨hv_max, _⟩
    change max (|max (|(Φ_tor v) 0|) (|(Φ_tor v) 1|) - 2|) (|(Φ_tor v) 2|) ≤ 1 / 2
    simp only [Φ_tor, hMk0, hMk1, hMk2, abs_zero, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 9 / 4)]
    rw [← mul_max_of_nonneg (|v 0|) (|v 1|) (by norm_num : (0 : ℝ) ≤ 9 / 4), hv_max]
    norm_num

  have hCont_πS1 : ContinuousOn π_S1 cylStrip116 :=
    hLonCont.comp hCont_Φtor.continuousOn hMaps_Φtor

  have _hFact1 : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hSqCir_Ico : ∀ s : ℝ, s ∈ Set.Ico (0 : ℝ) 1 →
      sqCircleMap (s : AddCircle (1 : ℝ)) = sqPerimParam 1 (8 * s) := by
    intro s hs
    unfold sqCircleMap
    exact AddCircle.liftIco_zero_coe_apply hs

  let z₂ : AddCircle (1 : ℝ) := ((1 / 8 : ℝ) : AddCircle (1 : ℝ))
  have hz₂_eval : sqCircleMap z₂ = (1, 0) := by
    dsimp only [z₂]
    rw [hSqCir_Ico (1 / 8) ⟨by norm_num, by norm_num⟩,
      hSeg1 (1 / 8) ⟨by norm_num, by norm_num⟩]
    norm_num

  have hπ_loop : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      π_S1 (emdCylCoreLoop t) = (t : AddCircle (1 : ℝ)) := by
    intro t ⟨ht0, ht1⟩
    rcases lt_or_eq_of_le ht1 with hlt | rfl
    · have hEqParam : Φ_tor (emdCylCoreLoop t) =
          modelTorusParam (1 / 4) ((t : AddCircle (1 : ℝ)), z₂) := by
        dsimp only [Φ_tor, emdCylCoreLoop, modelTorusParam]
        rw [hz₂_eval, hSqCir_Ico t ⟨ht0, hlt⟩, hMk0, hMk1]
        ext i; fin_cases i <;> dsimp [BraidClosure.mkR3] <;> ring
      dsimp only [π_S1]
      rw [hEqParam]
      exact congrArg Prod.fst
        (hProjParam (1 / 4) ⟨by norm_num, by norm_num⟩ ((t : AddCircle (1 : ℝ)), z₂))
    · rw [← hLoop_cyl]
      have h0 : π_S1 (emdCylCoreLoop 0) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
        have hEqParam : Φ_tor (emdCylCoreLoop 0) =
            modelTorusParam (1 / 4) (((0 : ℝ) : AddCircle (1 : ℝ)), z₂) := by
          dsimp only [Φ_tor, emdCylCoreLoop, modelTorusParam]
          rw [hz₂_eval, hSqCir_Ico 0 ⟨le_rfl, by norm_num⟩, hMk0, hMk1]
          ext i; fin_cases i <;> dsimp [BraidClosure.mkR3] <;> ring
        dsimp only [π_S1]
        rw [hEqParam]
        exact congrArg Prod.fst
          (hProjParam (1 / 4) ⟨by norm_num, by norm_num⟩ (((0 : ℝ) : AddCircle (1 : ℝ)), z₂))
      rw [h0]
      exact (AddCircle.coe_period (1 : ℝ)).symm

  have hNotNull_cyl : ¬ IsNullhomotopicLoopIn cylStrip116 emdCylCoreLoop := by
    rintro ⟨H, hContH, hMapsH, hEndH, hLoopH⟩
    let incl : ↥unitInterval × ↥unitInterval → ℝ × ℝ := fun q => (q.1.1, q.2.1)
    have hCont_incl : Continuous incl :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)
    have hMaps_incl : ∀ q : ↥unitInterval × ↥unitInterval,
        incl q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
      fun q => ⟨q.1.2, q.2.2⟩
    have hCont_HI : Continuous (fun q : ↥unitInterval × ↥unitInterval => H (incl q)) :=
      hContH.comp_continuous hCont_incl hMaps_incl
    have hCont_Hbar : Continuous (fun q : ↥unitInterval × ↥unitInterval => π_S1 (H (incl q))) :=
      hCont_πS1.comp_continuous hCont_HI (fun q => hMapsH q.1.1 q.1.2 q.2.1 q.2.2)
    let H_bar : C(↥unitInterval × ↥unitInterval, AddCircle (1 : ℝ)) :=
      ⟨fun q => π_S1 (H (incl q)), hCont_Hbar⟩
    let f₀ : C(↥unitInterval, ℝ) := ⟨fun t => t.1, continuous_subtype_val⟩
    have hf₀ : ∀ t : ↥unitInterval, H_bar (0, t) = (f₀ t : AddCircle (1 : ℝ)) := by
      intro t
      change π_S1 (H (0, t.1)) = (t.1 : AddCircle (1 : ℝ))
      rw [(hEndH t.1 t.2).1]
      exact hπ_loop t.1 t.2
    have hcov : IsCoveringMap (fun x : ℝ => (x : AddCircle (1 : ℝ))) :=
      AddCircle.isCoveringMap_coe (1 : ℝ)
    let H_lift := hcov.liftHomotopy H_bar f₀ hf₀
    have hL00 : H_lift (0, 0) = 0 := hcov.liftHomotopy_zero H_bar f₀ hf₀ 0
    have hL01 : H_lift (0, 1) = 1 := hcov.liftHomotopy_zero H_bar f₀ hf₀ 1
    have hLifts : ∀ q : ↥unitInterval × ↥unitInterval,
        (H_lift q : AddCircle (1 : ℝ)) = H_bar q :=
      fun q => congrFun (hcov.liftHomotopy_lifts H_bar f₀ hf₀) q
    let g_diff : ↥unitInterval → ℝ := fun s => H_lift (s, 1) - H_lift (s, 0)
    have hCont_diff : Continuous g_diff :=
      (H_lift.continuous.comp (continuous_id.prodMk continuous_const)).sub
        (H_lift.continuous.comp (continuous_id.prodMk continuous_const))
    have hComp_diff : ∀ s u : ↥unitInterval,
        ((g_diff s : ℝ) : AddCircle (1 : ℝ)) = ((g_diff u : ℝ) : AddCircle (1 : ℝ)) := by
      have hZero : ∀ s : ↥unitInterval, ((g_diff s : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        intro s
        change (((H_lift (s, 1) - H_lift (s, 0) : ℝ)) : AddCircle (1 : ℝ)) = 0
        rw [QuotientAddGroup.mk_sub, hLifts (s, 1), hLifts (s, 0)]
        change π_S1 (H (s.1, 1)) - π_S1 (H (s.1, 0)) = 0
        rw [hLoopH s.1 s.2, sub_self]
      intro s u; rw [hZero s, hZero u]
    have hDiff01 : g_diff 0 = g_diff 1 := hcov.const_of_comp hCont_diff hComp_diff 0 1
    let g_top : ↥unitInterval → ℝ := fun t => H_lift (1, t)
    have hCont_top : Continuous g_top :=
      H_lift.continuous.comp (continuous_const.prodMk continuous_id)
    have hComp_top : ∀ t u : ↥unitInterval,
        ((g_top t : ℝ) : AddCircle (1 : ℝ)) = ((g_top u : ℝ) : AddCircle (1 : ℝ)) := by
      intro t u
      change (H_lift (1, t) : AddCircle (1 : ℝ)) = (H_lift (1, u) : AddCircle (1 : ℝ))
      rw [hLifts (1, t), hLifts (1, u)]
      change π_S1 (H (1, t.1)) = π_S1 (H (1, u.1))
      rw [(hEndH t.1 t.2).2, (hEndH u.1 u.2).2]
    have hTop01 : g_top 0 = g_top 1 := hcov.const_of_comp hCont_top hComp_top 0 1
    dsimp only [g_diff, g_top] at hDiff01 hTop01
    linarith

  
  let halfXY : R3 → R3 := fun z => BraidClosure.mkR3 (z 0 / 2) (z 1 / 2) (z 2)
  have hCont_halfXY : Continuous halfXY := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (hCont_coord 0).div_const 2
    · exact (hCont_coord 1).div_const 2
    · exact hCont_coord 2

  have hΘhalf_Ctwo : ∀ z ∈ cylStrip116, Θ (halfXY z) ∈ C_two := by
    intro z ⟨hz_max, hz2⟩
    have hw_max : max (|(halfXY z) 0|) (|(halfXY z) 1|) = 1 / 2 := by
      simp only [halfXY, hMk0, hMk1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [div_eq_inv_mul, div_eq_inv_mul,
        ← mul_max_of_nonneg (|z 0|) (|z 1|) (by norm_num : (0 : ℝ) ≤ 2⁻¹), hz_max]
      norm_num
    exact hSub_sh_two (hSub_in_sh
      (hTrough_in (halfXY z) (by rw [hw_max]; norm_num) (by rw [hw_max]; norm_num)
        (by dsimp [halfXY]; rw [hMk2]; linarith)).1)

  have hCont_ι : ContinuousOn ι_strip cylStrip116 :=
    hPA_β.1.comp (hCont_Θ.comp hCont_halfXY).continuousOn hΘhalf_Ctwo

  have hγ_eq : ∀ t : ℝ, γ_core t = ι_strip (emdCylCoreLoop t) := by
    intro t
    dsimp only [γ_core, emdCoreStripLoop, ι_strip, emdCylCoreLoop]
    rw [hMk0, hMk1, hMk2]

  have hCont_γ : ContinuousOn γ_core (Set.Icc (0 : ℝ) 1) :=
    (hCont_ι.comp hCont_cyl hMaps_cyl).congr (fun t _ => hγ_eq t)

  have hLoop_γ : γ_core 0 = γ_core 1 := by
    rw [hγ_eq 0, hγ_eq 1, hLoop_cyl]

  have hMaps_γ : Set.MapsTo γ_core (Set.Icc (0 : ℝ) 1)
      (O_B_core ∩ (M_slice \ interior M_slice)) := by
    intro t ht
    rw [hStrip_eq, hγ_eq t]
    exact ⟨emdCylCoreLoop t, hMaps_cyl ht, rfl⟩

  let ι_strip_inv : R3 → R3 := fun y =>
    let w := Θ_inv (β_sh_inv y)
    BraidClosure.mkR3 (2 * w 0) (2 * w 1) (w 2)

  have hCont_dblXY : Continuous (fun w : R3 => BraidClosure.mkR3 (2 * w 0) (2 * w 1) (w 2)) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const.mul (hCont_coord 0)
    · exact continuous_const.mul (hCont_coord 1)
    · exact hCont_coord 2

  have hLeft_ι : ∀ z ∈ cylStrip116, ι_strip_inv (ι_strip z) = z := by
    intro z hz
    dsimp only [ι_strip_inv, ι_strip]
    change (let w := Θ_inv (β_sh_inv (β_sh (Θ (halfXY z))));
      BraidClosure.mkR3 (2 * w 0) (2 * w 1) (w 2)) = z
    rw [hLeft_β (Θ (halfXY z)) (hΘhalf_Ctwo z hz), hLeft_Θ (halfXY z)]
    ext i; fin_cases i
    · change 2 * (z 0 / 2) = z 0; ring
    · change 2 * (z 1 / 2) = z 1; ring
    · change z 2 = z 2; rfl

  have hNotNull_bdry : ¬ IsNullhomotopicLoopIn
      (O_B_core ∩ (M_slice \ interior M_slice)) γ_core := by
    rintro ⟨H, hContH, hMapsH, hEndH, hLoopH⟩
    have hSub_bdry_βCtwo : O_B_core ∩ (M_slice \ interior M_slice) ⊆ β_sh '' C_two := by
      rw [hStrip_eq]
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨Θ (halfXY z), hΘhalf_Ctwo z hz, rfl⟩
    have hCont_ιinv : ContinuousOn ι_strip_inv (O_B_core ∩ (M_slice \ interior M_slice)) := by
      have hEq : ι_strip_inv =
          ((fun w : R3 => BraidClosure.mkR3 (2 * w 0) (2 * w 1) (w 2)) ∘ Θ_inv) ∘ β_sh_inv := rfl
      rw [hEq]
      exact (hCont_dblXY.comp hCont_Θinv).comp_continuousOn (hCont_βinv.mono hSub_bdry_βCtwo)
    refine hNotNull_cyl ⟨fun q => ι_strip_inv (H q), ?_, ?_, ?_, ?_⟩
    · exact hCont_ιinv.comp hContH (fun q hq => hMapsH q.1 hq.1 q.2 hq.2)
    · intro s hs t ht
      dsimp only
      have hMem := hMapsH s hs t ht
      rw [hStrip_eq] at hMem
      rcases hMem with ⟨z, hz, hEq⟩
      rw [← hEq, hLeft_ι z hz]
      exact hz
    · intro t ht
      obtain ⟨h0, h1⟩ := hEndH t ht
      refine ⟨?_, ?_⟩
      · dsimp only; rw [h0, hγ_eq t, hLeft_ι _ (hMaps_cyl ht)]
      · dsimp only; rw [h1, hγ_eq 0, hLeft_ι _ (hMaps_cyl ⟨le_rfl, zero_le_one⟩)]
    · intro s hs
      dsimp only
      rw [hLoopH s hs]

  exact ⟨hGPA_Θ, hLeft_Θ, hRight_Θ, hMaps_Θinv, hTrough_in, hSlab_bdry,
    hOpen_OB, hOpen_Vtrough, hOB_sub_V, hStrip_eq,
    hCont_γ, hLoop_γ, hMaps_γ, hNotNull_bdry⟩


theorem east_meridional_loop_nullhomotopic_in_slice (_hTK : PAOrientedToolkitProp)
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h_tilde h_tilde_inv : R3 → R3)
    (hCont_ht : Continuous h_tilde)
    (hCont_inv : ContinuousOn h_tilde_inv (h_tilde '' Set.univ))
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (m : ℕ) (hm : 1 ≤ m)
    (B_m B_m1 : Set R3) (cells_Bm cells_Bm1 cells_Wm : List PolyCell3)
    (α_m α_m_inv α_m1 α_m1_inv β_sh β_sh_inv : R3 → R3)
    (Pi_m : R3 → ℝ × ℝ) (cj t_minus t_plus : ℝ)
    (hCut_m : IsOneHandleTightAnnulusCut η h_tilde h_tilde_inv m B_m cells_Bm α_m α_m_inv)
    (hCut_m1 : IsOneHandleTightAnnulusCut η h_tilde h_tilde_inv (m + 1) B_m1 cells_Bm1 α_m1 α_m1_inv)
    (hShell : IsShellCollarAndClampedPA η h_tilde h_tilde_inv m B_m B_m1 α_m α_m1
      cells_Wm β_sh β_sh_inv Pi_m)
    (hcj : |cj| ≤ (4 * m : ℝ) - 2)
    (ht_minus : t_minus ∈ Set.Ioo (cj - 5 / 8) (cj - 9 / 16))
    (ht_plus : t_plus ∈ Set.Ioo (cj + 9 / 16) (cj + 5 / 8)) :
    let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
    let δ_x : ℝ := η / 16
    let Rm : ℝ := (4 * m : ℝ)
    let W_m : Set R3 := B_m1 \ (interior B_m ∪
      h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1|) (|x 2|) < Rm})
    let M_slice := emdSliceSet c₁ δ_x Rm W_m β_sh Pi_m t_minus t_plus
    let γ_core := emdCoreStripLoop c₁ δ_x Rm cj β_sh
    IsNullhomotopicLoopIn M_slice γ_core :=
by
  classical
  let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
  let δ_x : ℝ := η / 16
  let Rm : ℝ := (4 * m : ℝ)
  let W_m : Set R3 := B_m1 \ (interior B_m ∪
    h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1|) (|x 2|) < Rm})
  let M_slice : Set R3 := emdSliceSet c₁ δ_x Rm W_m β_sh Pi_m t_minus t_plus
  let γ_core : ℝ → R3 := emdCoreStripLoop c₁ δ_x Rm cj β_sh
  change IsNullhomotopicLoopIn M_slice γ_core

  let W_slice : Set R3 :=
    {z : R3 | z ∈ W_m ∧ 0 ≤ (Pi_m z).1 ∧ t_minus ≤ (Pi_m z).2 ∧ (Pi_m z).2 ≤ t_plus}
  let sqDom : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
  let sqBdry : Set (ℝ × ℝ) := {q : ℝ × ℝ | q ∈ sqDom ∧ max (|q.1|) (|q.2|) = 1}
  let g_bdry : ℝ × ℝ → R3 := fun q =>
    β_sh (emdTroughFwd c₁ δ_x Rm cj (BraidClosure.mkR3 q.1 q.2 0))

  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2
  have hδx_pos : 0 < δ_x := by dsimp [δ_x]; linarith
  have hδx_lt : δ_x < 1 / 32 := by dsimp [δ_x]; linarith
  have hc₁_eq : c₁ = 1 - 12 * δ_x := by dsimp [c₁, δ_x]; ring
  have hc₁_gt : 5 / 8 < c₁ := by dsimp [c₁]; linarith
  have hc₁_pos : 0 < c₁ := by linarith
  have hc₁_lt : c₁ < 1 := by dsimp [c₁]; linarith
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hRm_ge4 : 4 ≤ Rm := by dsimp [Rm]; linarith
  have hRm_pos : 0 < Rm := by linarith
  have hRm1_eq : (4 * ((m + 1 : ℕ) : ℝ)) = Rm + 4 := by dsimp [Rm]; push_cast; ring

  let c_core : ℝ := c₁ - δ_x / 4
  let R_in_core : ℝ := Rm + 1 / 32
  let R_out_core : ℝ := Rm + 4 - 1 / 32
  have hc_core_pos : 0 < c_core := by dsimp [c_core]; linarith

  have hz2_abs_lt : ∀ {z₂ : ℝ}, t_minus ≤ z₂ → z₂ ≤ t_plus → |z₂| < Rm - 1 := by
    intro z₂ hlo hhi
    rcases abs_le.mp hcj with ⟨hcj_lo, hcj_hi⟩
    exact abs_lt.mpr ⟨by linarith [ht_minus.1], by linarith [ht_plus.2]⟩

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  let M_yz : R3 → ℝ := fun x => max (|x 1|) (|x 2|)
  have hCont_Myz : Continuous M_yz :=
    (hCont_coord 1).abs.max (hCont_coord 2).abs

  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl

  have hCont_mkR3 : ∀ {α : Type} [TopologicalSpace α] {f₀ f₁ f₂ : α → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun a => BraidClosure.mkR3 (f₀ a) (f₁ a) (f₂ a)) := by
    intro α _ f₀ f₁ f₂ hf0 hf1 hf2
    unfold BraidClosure.mkR3
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp [hf0, hf1, hf2]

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

  have hCompactCube : ∀ B : ℝ, 0 ≤ B → IsCompact (closedCube3 B) := by
    intro B hB
    have hClosedCube : IsClosed (closedCube3 B) := by
      have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by
        ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * B)) hClosedCube ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hNorm_le_two_sup x B hB hx

  let C_two : Set R3 := shellCollarTwoDom c₁ δ_x Rm
  let C_sh : Set R3 := shellCollarDom c₁ δ_x Rm
  let C_in : Set R3 := shellCollarInnerDom c₁ δ_x Rm

  obtain ⟨hs1, _hs2, _hs3, _hs4, hs5, _hs6, hs7, hs8, _hs9, _hs10, _hs11,
      hs12, hs13, hs14, _hs15, hs16, hs17, hs18, hs19⟩ := hShell

  have hs_cont_β : ContinuousOn β_sh C_two := hs5.1.1
  have hs_cont_βinv : ContinuousOn β_sh_inv (β_sh '' C_two) := hs5.2.1.1
  have hs_left_β : ∀ x ∈ C_two, β_sh_inv (β_sh x) = x := hs5.2.2.2.2.1
  have hs_inj_β : Set.InjOn β_sh C_two := by
    intro x₁ hx₁ x₂ hx₂ hEq
    calc x₁ = β_sh_inv (β_sh x₁) := (hs_left_β x₁ hx₁).symm
      _ = β_sh_inv (β_sh x₂) := by rw [hEq]
      _ = x₂ := hs_left_β x₂ hx₂

  have hSub_in_sh : C_in ⊆ C_sh := by
    rintro x ⟨hx_sh, hcol⟩
    refine ⟨hx_sh, ?_⟩
    rcases hcol with h0 | h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))

  have hSub_sh_two : C_sh ⊆ C_two := by
    rintro x ⟨⟨hx0, hlo, hhi⟩, hcol⟩
    exact ⟨by linarith, by linarith, by linarith, hcol⟩

  have hSub_in_two : C_in ⊆ C_two := Set.Subset.trans hSub_in_sh hSub_sh_two

  have hSub_peel_two : emdPeelDom c₁ δ_x Rm ⊆ C_two := by
    rintro x ⟨hx0, hlo, hhi, hcol⟩
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    rcases hcol with h0 | h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))

  
  have hNotIntPeel : ∀ y : R3,
      |y 0| ≤ c_core → R_in_core ≤ y 1 → y 1 ≤ R_out_core → |y 2| < Rm →
      y ∉ interior (emdPeelDom c₁ δ_x Rm) := by
    intro y hy0 hy1_lo hy1_hi hy2 hy_int
    obtain ⟨ε, hε_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior y hy_int
    let s : ℝ := min (1 / 2) (ε / 16)
    have hs_pos : 0 < s := lt_min (by norm_num) (by linarith)
    have hs_half : s ≤ 1 / 2 := min_le_left _ _
    have hs_eps : s ≤ ε / 16 := min_le_right _ _
    have h1ms_pos : 0 < 1 - s := by linarith
    let y_s : R3 := BraidClosure.mkR3 ((1 - s) * y 0) ((1 - s) * y 1 + s * (Rm + 2)) (y 2)
    have hy_norm : ‖y_s - y‖ < ε := by
      have hle : ‖y_s - y‖ ≤ 2 * (2 * s) := by
        refine hNorm_le_two_sup (y_s - y) (2 * s) (by linarith) (fun i => ?_)
        fin_cases i
        · change |(1 - s) * y 0 - y 0| ≤ 2 * s
          rw [show (1 - s) * y 0 - y 0 = -s * y 0 by ring, abs_mul, abs_neg, abs_of_pos hs_pos]
          have hy0_lt1 : |y 0| ≤ 1 := by dsimp [c_core] at hy0; linarith
          nlinarith
        · change |((1 - s) * y 1 + s * (Rm + 2)) - y 1| ≤ 2 * s
          rw [show ((1 - s) * y 1 + s * (Rm + 2)) - y 1 = s * (Rm + 2 - y 1) by ring,
            abs_mul, abs_of_pos hs_pos]
          have hdiff : |Rm + 2 - y 1| ≤ 2 := abs_le.mpr ⟨by dsimp [R_out_core] at hy1_hi; linarith,
            by dsimp [R_in_core] at hy1_lo; linarith⟩
          nlinarith
        · change |y 2 - y 2| ≤ 2 * s
          rw [sub_self, abs_zero]; linarith
      linarith
    have hys_peel : y_s ∈ emdPeelDom c₁ δ_x Rm :=
      interior_subset (hBall (by rw [Metric.mem_ball, dist_eq_norm]; exact hy_norm))
    have hys0_lt : |y_s 0| < c_core := by
      rw [hMk0, abs_mul, abs_of_pos h1ms_pos]
      have hsc_pos : 0 < s * c_core := mul_pos hs_pos hc_core_pos
      nlinarith
    have hys1_lo : R_in_core < y_s 1 := by
      rw [hMk1]; dsimp [R_in_core] at hy1_lo ⊢; nlinarith
    have hys1_hi : y_s 1 < R_out_core := by
      rw [hMk1]; dsimp [R_out_core] at hy1_hi ⊢; nlinarith
    have hys_max : max (|y_s 1|) (|y_s 2|) = y_s 1 := by
      rw [hMk2, abs_of_pos (by dsimp [R_in_core] at hys1_lo; linarith)]
      exact max_eq_left (by dsimp [R_in_core] at hys1_lo; linarith)
    rcases hys_peel.2.2.2 with hc0 | hc1 | hc2
    · change c_core ≤ |y_s 0| at hc0; linarith
    · rw [hys_max] at hc1; change y_s 1 ≤ R_in_core at hc1; linarith
    · rw [hys_max] at hc2; change R_out_core ≤ y_s 1 at hc2; linarith

  
  
  
  have hPillar1 : ∃ R_east : R3 → R3,
      ContinuousOn R_east W_slice ∧
      Set.MapsTo R_east W_slice M_slice ∧
      (∀ z ∈ M_slice, R_east z = z) ∧
      R_east (β_sh (BraidClosure.mkR3 c₁ Rm cj)) =
        β_sh (BraidClosure.mkR3 (c₁ - δ_x / 4) (Rm + 1 / 32) cj) := by
    let clamp1 : ℝ → ℝ → ℝ → ℝ := fun lo hi u => max lo (min hi u)
    have hClamp_bd : ∀ {lo hi : ℝ} (u : ℝ), lo ≤ hi →
        lo ≤ clamp1 lo hi u ∧ clamp1 lo hi u ≤ hi :=
      fun u hle => ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩
    have hClamp_id : ∀ {lo hi u : ℝ}, lo ≤ u → u ≤ hi → clamp1 lo hi u = u := by
      intro lo hi u hlo hhi
      dsimp [clamp1]; rw [min_eq_right hhi, max_eq_right hlo]
    have hClamp_symm_ge : ∀ {c a u : ℝ}, 0 ≤ a → a ≤ c → a ≤ |u| →
        a ≤ |clamp1 (-c) c u| := by
      intro c a u ha0 hac hau
      dsimp [clamp1]
      rcases le_abs.mp hau with hpos | hneg
      · have h1 : a ≤ min c u := le_min hac hpos
        have h2 : a ≤ max (-c) (min c u) := le_trans h1 (le_max_right _ _)
        exact le_trans h2 (le_abs_self _)
      · have hu_le : u ≤ -a := by linarith
        have hmin : min c u = u := min_eq_right (by linarith)
        rw [hmin]
        have hmax : max (-c) u ≤ -a := max_le (by linarith) hu_le
        linarith [neg_le_abs (max (-c) u)]

    let ρ_east : R3 → R3 := fun x =>
      BraidClosure.mkR3
        (clamp1 (-c_core) c_core (x 0))
        (clamp1 R_in_core R_out_core (x 1))
        (x 2)
    have hCont_ρ : Continuous ρ_east :=
      hCont_mkR3
        (continuous_const.max (continuous_const.min (hCont_coord 0)))
        (continuous_const.max (continuous_const.min (hCont_coord 1)))
        (hCont_coord 2)

    let R_east : R3 → R3 := fun z =>
      if z ∈ β_sh '' C_in then β_sh (ρ_east (β_sh_inv z)) else z

    have hClosed_Ctwo : IsClosed C_two := by
      have h1 : IsClosed {x : R3 | |x 0| ≤ c₁ + δ_x} :=
        isClosed_le (hCont_coord 0).abs continuous_const
      have h2 : IsClosed {x : R3 | Rm - 1 / 8 ≤ M_yz x} :=
        isClosed_le continuous_const hCont_Myz
      have h3 : IsClosed {x : R3 | M_yz x ≤ Rm + 4 + 1 / 8} :=
        isClosed_le hCont_Myz continuous_const
      have h4 : IsClosed {x : R3 | c₁ - δ_x ≤ |x 0|} :=
        isClosed_le continuous_const (hCont_coord 0).abs
      have h5 : IsClosed {x : R3 | M_yz x ≤ Rm + 1 / 8} :=
        isClosed_le hCont_Myz continuous_const
      have h6 : IsClosed {x : R3 | Rm + 4 - 1 / 8 ≤ M_yz x} :=
        isClosed_le continuous_const hCont_Myz
      exact h1.inter (h2.inter (h3.inter (h4.union (h5.union h6))))

    have hClosed_Cin : IsClosed C_in := by
      have h1 : IsClosed {x : R3 | |x 0| ≤ c₁} :=
        isClosed_le (hCont_coord 0).abs continuous_const
      have h2 : IsClosed {x : R3 | Rm ≤ M_yz x} :=
        isClosed_le continuous_const hCont_Myz
      have h3 : IsClosed {x : R3 | M_yz x ≤ Rm + 4} :=
        isClosed_le hCont_Myz continuous_const
      have h4 : IsClosed {x : R3 | c₁ - δ_x / 2 ≤ |x 0|} :=
        isClosed_le continuous_const (hCont_coord 0).abs
      have h5 : IsClosed {x : R3 | M_yz x ≤ Rm + 1 / 16} :=
        isClosed_le hCont_Myz continuous_const
      have h6 : IsClosed {x : R3 | Rm + 4 - 1 / 16 ≤ M_yz x} :=
        isClosed_le continuous_const hCont_Myz
      exact (h1.inter (h2.inter h3)).inter (h4.union (h5.union h6))

    have hComp_Ctwo : IsCompact C_two := by
      refine IsCompact.of_isClosed_subset (hCompactCube (Rm + 5) (by linarith)) hClosed_Ctwo ?_
      intro x hx i
      fin_cases i
      · change |x 0| ≤ Rm + 5; linarith [hx.1]
      · change |x 1| ≤ Rm + 5; linarith [le_trans (le_max_left (|x 1|) (|x 2|)) hx.2.2.1]
      · change |x 2| ≤ Rm + 5; linarith [le_trans (le_max_right (|x 1|) (|x 2|)) hx.2.2.1]

    have hComp_Cin : IsCompact C_in :=
      IsCompact.of_isClosed_subset hComp_Ctwo hClosed_Cin hSub_in_two

    have hClosed_img_Cin : IsClosed (β_sh '' C_in) :=
      (hComp_Cin.image_of_continuousOn (hs_cont_β.mono hSub_in_two)).isClosed

    have hClosed_Wslice : IsClosed W_slice :=
      hs1.isClosed.inter ((isClosed_le continuous_const hs16.1).inter
        ((isClosed_le continuous_const hs17.1).inter (isClosed_le hs17.1 continuous_const)))

    let U_two_open : Set R3 :=
      {y : R3 | |y 0| < c₁ + δ_x ∧ Rm - 1 / 8 < M_yz y ∧ M_yz y < Rm + 4 + 1 / 8 ∧
        (c₁ - δ_x < |y 0| ∨ M_yz y < Rm + 1 / 8 ∨ Rm + 4 - 1 / 8 < M_yz y)}
    let U_peel_mid : Set R3 :=
      {y : R3 | |y 0| < c₁ + δ_x ∧ Rm - 1 / 8 < M_yz y ∧ M_yz y < Rm + 4 + 1 / 8 ∧
        (c₁ - 3 * δ_x / 8 < |y 0| ∨ M_yz y < Rm + 3 / 64 ∨ Rm + 4 - 3 / 64 < M_yz y)}

    have hOpen_Utwo : IsOpen U_two_open :=
      (isOpen_lt (hCont_coord 0).abs continuous_const).inter
        ((isOpen_lt continuous_const hCont_Myz).inter
          ((isOpen_lt hCont_Myz continuous_const).inter
            ((isOpen_lt continuous_const (hCont_coord 0).abs).union
              ((isOpen_lt hCont_Myz continuous_const).union
                (isOpen_lt continuous_const hCont_Myz)))))

    have hOpen_Umid : IsOpen U_peel_mid :=
      (isOpen_lt (hCont_coord 0).abs continuous_const).inter
        ((isOpen_lt continuous_const hCont_Myz).inter
          ((isOpen_lt hCont_Myz continuous_const).inter
            ((isOpen_lt continuous_const (hCont_coord 0).abs).union
              ((isOpen_lt hCont_Myz continuous_const).union
                (isOpen_lt continuous_const hCont_Myz)))))

    have hUtwo_sub_int : U_two_open ⊆ interior C_two := by
      refine interior_maximal ?_ hOpen_Utwo
      rintro y ⟨h0, h1, h2, hcol⟩
      refine ⟨le_of_lt h0, le_of_lt h1, le_of_lt h2, ?_⟩
      rcases hcol with c0 | c1 | c2
      · exact Or.inl (le_of_lt c0)
      · exact Or.inr (Or.inl (le_of_lt c1))
      · exact Or.inr (Or.inr (le_of_lt c2))

    have hUmid_sub_Utwo : U_peel_mid ⊆ U_two_open := by
      rintro y ⟨h0, h1, h2, hcol⟩
      refine ⟨h0, h1, h2, ?_⟩
      rcases hcol with c0 | c1 | c2
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))

    have hOpen_img_Umid : IsOpen (β_sh '' U_peel_mid) :=
      _hTK.2.2.1 C_two U_peel_mid β_sh hComp_Ctwo hs5.1 hs_inj_β hOpen_Umid
        (Set.Subset.trans hUmid_sub_Utwo hUtwo_sub_int)

    have hCin_east_props : ∀ x ∈ C_in, β_sh x ∈ W_slice →
        x 1 = M_yz x ∧ Rm ≤ x 1 ∧ x 1 ≤ Rm + 4 ∧ |x 2| < Rm - 1 ∧
        ρ_east x ∈ C_in ∧ β_sh (ρ_east x) ∈ M_slice := by
      intro x hx hβx
      have hPi : Pi_m (β_sh x) = (x 1, x 2) := hs18 x hx
      have hx1_nonneg : 0 ≤ x 1 := by have := hβx.2.1; rwa [hPi] at this
      have hx2_lo : t_minus ≤ x 2 := by have := hβx.2.2.1; rwa [hPi] at this
      have hx2_hi : x 2 ≤ t_plus := by have := hβx.2.2.2; rwa [hPi] at this
      have hx2_abs : |x 2| < Rm - 1 := hz2_abs_lt hx2_lo hx2_hi
      have hM_lo : Rm ≤ M_yz x := hx.1.2.1
      have hM_hi : M_yz x ≤ Rm + 4 := hx.1.2.2
      have hx1_eq_M : x 1 = M_yz x := by
        have habs_eq : |x 1| = M_yz x := by
          rcases max_choice (|x 1|) (|x 2|) with h1 | h2
          · exact h1.symm
          · exfalso; change Rm ≤ max (|x 1|) (|x 2|) at hM_lo; rw [h2] at hM_lo; linarith
        linarith [abs_of_nonneg hx1_nonneg]
      have hx1_lo : Rm ≤ x 1 := by linarith
      have hx1_hi : x 1 ≤ Rm + 4 := by linarith
      let x' := ρ_east x
      have hx'0_bd := hClamp_bd (x 0) (show -c_core ≤ c_core by linarith)
      have hx'0_abs : |x' 0| ≤ c_core := by
        rw [hMk0]; exact abs_le.mpr hx'0_bd
      have hx'1_bd := hClamp_bd (x 1) (show R_in_core ≤ R_out_core by dsimp [R_in_core, R_out_core]; linarith)
      have hx'1_lo : R_in_core ≤ x' 1 := by rw [hMk1]; exact hx'1_bd.1
      have hx'1_hi : x' 1 ≤ R_out_core := by rw [hMk1]; exact hx'1_bd.2
      have hx'2_eq : x' 2 = x 2 := hMk2 _ _ _
      have hx'1_pos : 0 < x' 1 := by dsimp [R_in_core] at hx'1_lo; linarith
      have hx'_Myz : M_yz x' = x' 1 := by
        dsimp [M_yz]
        rw [hx'2_eq, abs_of_pos hx'1_pos]
        exact max_eq_left (by dsimp [R_in_core] at hx'1_lo; linarith)
      have hx'_Cin : x' ∈ C_in := by
        refine ⟨⟨by dsimp [c_core] at hx'0_abs; linarith,
          by change Rm ≤ M_yz x'; rw [hx'_Myz]; dsimp [R_in_core] at hx'1_lo; linarith,
          by change M_yz x' ≤ Rm + 4; rw [hx'_Myz]; dsimp [R_out_core] at hx'1_hi; linarith⟩, ?_⟩
        rcases hx.2 with hc0 | hc1 | hc2
        · left
          rw [hMk0]
          exact hClamp_symm_ge (by linarith) (by dsimp [c_core]; linarith) hc0
        · right; left
          change M_yz x' ≤ Rm + 1 / 16
          rw [hx'_Myz, hMk1]
          have hx1_le : x 1 ≤ Rm + 1 / 16 := by change M_yz x ≤ Rm + 1 / 16 at hc1; linarith
          exact max_le (by dsimp [R_in_core]; linarith) (le_trans (min_le_right _ _) hx1_le)
        · right; right
          change Rm + 4 - 1 / 16 ≤ M_yz x'
          rw [hx'_Myz, hMk1]
          have hx1_ge : Rm + 4 - 1 / 16 ≤ x 1 := by change Rm + 4 - 1 / 16 ≤ M_yz x at hc2; linarith
          exact le_trans (le_min (by dsimp [R_out_core]; linarith) hx1_ge) (le_max_right _ _)
      have hβx'_Wm : β_sh x' ∈ W_m := hs8 ⟨x', hSub_in_sh hx'_Cin, rfl⟩
      have hβx'_not_peel : β_sh x' ∉ β_sh '' interior (emdPeelDom c₁ δ_x Rm) := by
        rintro ⟨w, hw_int, hw_eq⟩
        have hw_Ctwo : w ∈ C_two := hSub_peel_two (interior_subset hw_int)
        have hwx' : w = x' := hs_inj_β hw_Ctwo (hSub_in_two hx'_Cin) hw_eq
        rw [hwx'] at hw_int
        exact hNotIntPeel x' hx'0_abs hx'1_lo hx'1_hi (by rw [hx'2_eq]; linarith) hw_int
      have hPi' : Pi_m (β_sh x') = (x' 1, x' 2) := hs18 x' hx'_Cin
      refine ⟨hx1_eq_M, hx1_lo, hx1_hi, hx2_abs, hx'_Cin,
        ⟨hβx'_Wm, hβx'_not_peel⟩, ?_, ?_, ?_⟩
      · rw [hPi']; linarith
      · rw [hPi', hx'2_eq]; exact hx2_lo
      · rw [hPi', hx'2_eq]; exact hx2_hi

    let A₁ : Set R3 := W_slice ∩ (β_sh '' C_in)
    let A₂ : Set R3 := W_slice \ (β_sh '' U_peel_mid)
    have hClosed_A₁ : IsClosed A₁ := hClosed_Wslice.inter hClosed_img_Cin
    have hClosed_A₂ : IsClosed A₂ := by
      rw [show A₂ = W_slice ∩ (β_sh '' U_peel_mid)ᶜ from Set.diff_eq W_slice (β_sh '' U_peel_mid)]
      exact hClosed_Wslice.inter hOpen_img_Umid.isClosed_compl

    have hCover_Wslice : W_slice = A₁ ∪ A₂ := by
      ext z
      constructor
      · intro hz
        by_cases hz_mid : z ∈ β_sh '' U_peel_mid
        · left
          refine ⟨hz, ?_⟩
          rcases hz_mid with ⟨y, hy_mid, rfl⟩
          have hy_Ctwo : y ∈ C_two := interior_subset (hUtwo_sub_int (hUmid_sub_Utwo hy_mid))
          have hz_sh : β_sh y ∈ β_sh '' C_sh := by
            rw [← hs7]; exact ⟨hz.1, ⟨y, hy_Ctwo, rfl⟩⟩
          rcases hz_sh with ⟨y', hy'_sh, hy'_eq⟩
          have hy_eq : y = y' := hs_inj_β hy_Ctwo (hSub_sh_two hy'_sh) hy'_eq.symm
          rw [← hy_eq] at hy'_sh
          refine ⟨y, ⟨hy'_sh.1, ?_⟩, rfl⟩
          rcases hy_mid.2.2.2 with c0 | c1 | c2
          · exact Or.inl (by linarith)
          · exact Or.inr (Or.inl (by linarith))
          · exact Or.inr (Or.inr (by linarith))
        · exact Or.inr ⟨hz, hz_mid⟩
      · rintro (h1 | h2)
        · exact h1.1
        · exact h2.1

    have hCont_A₁ : ContinuousOn R_east A₁ := by
      have hEq_A₁ : Set.EqOn R_east (fun z => β_sh (ρ_east (β_sh_inv z))) A₁ := by
        intro z hz; dsimp [R_east]; simp [hz.2]
      refine (hs_cont_β.comp (hCont_ρ.comp_continuousOn (hs_cont_βinv.mono ?_)) ?_).congr hEq_A₁
      · intro z hz; exact Set.image_mono hSub_in_two hz.2
      · rintro z ⟨hz_ws, x, hx_in, rfl⟩
        change ρ_east (β_sh_inv (β_sh x)) ∈ C_two
        rw [hs_left_β x (hSub_in_two hx_in)]
        exact hSub_in_two (hCin_east_props x hx_in hz_ws).2.2.2.2.1

    have hCont_A₂ : ContinuousOn R_east A₂ := by
      refine continuousOn_id.congr (fun z ⟨hz_ws, hz_not_mid⟩ => ?_)
      by_cases hz_in : z ∈ β_sh '' C_in
      · dsimp [R_east]; simp only [hz_in, ↓reduceIte]
        rcases hz_in with ⟨x, hx_in, rfl⟩
        rw [hs_left_β x (hSub_in_two hx_in)]
        obtain ⟨hx1_M, hx1_lo, hx1_hi, _, _, _⟩ := hCin_east_props x hx_in hz_ws
        have hx_not_mid : x ∉ U_peel_mid := fun hx_mid => hz_not_mid ⟨x, hx_mid, rfl⟩
        have hx0_lt : |x 0| < c₁ + δ_x := by linarith [hx_in.1.1]
        have hM_gt : Rm - 1 / 8 < M_yz x := by linarith [hx_in.1.2.1]
        have hM_lt : M_yz x < Rm + 4 + 1 / 8 := by linarith [hx_in.1.2.2]
        have hNotCol : ¬ (c₁ - 3 * δ_x / 8 < |x 0| ∨ M_yz x < Rm + 3 / 64 ∨ Rm + 4 - 3 / 64 < M_yz x) :=
          fun hcol => hx_not_mid ⟨hx0_lt, hM_gt, hM_lt, hcol⟩
        push_neg at hNotCol
        have hc0_id : clamp1 (-c_core) c_core (x 0) = x 0 := by
          rcases abs_le.mp hNotCol.1 with ⟨h0a, h0b⟩
          exact hClamp_id (by dsimp [c_core]; linarith) (by dsimp [c_core]; linarith)
        have hc1_id : clamp1 R_in_core R_out_core (x 1) = x 1 :=
          hClamp_id (by dsimp [R_in_core]; linarith [hNotCol.2.1])
            (by dsimp [R_out_core]; linarith [hNotCol.2.2])
        have hρ_id : ρ_east x = x := by
          ext i; fin_cases i
          · change clamp1 (-c_core) c_core (x 0) = x 0; exact hc0_id
          · change clamp1 R_in_core R_out_core (x 1) = x 1; exact hc1_id
          · rfl
        rw [hρ_id]
      · dsimp [R_east]; simp [hz_in]

    have hCont_Reast : ContinuousOn R_east W_slice := by
      rw [hCover_Wslice]
      exact hCont_A₁.union_of_isClosed hCont_A₂ hClosed_A₁ hClosed_A₂

    have hMaps_Reast : Set.MapsTo R_east W_slice M_slice := by
      intro z hz
      by_cases hz_in : z ∈ β_sh '' C_in
      · dsimp [R_east]; simp only [hz_in, ↓reduceIte]
        rcases hz_in with ⟨x, hx_in, rfl⟩
        rw [hs_left_β x (hSub_in_two hx_in)]
        exact (hCin_east_props x hx_in hz).2.2.2.2.2
      · dsimp [R_east]; simp only [hz_in, ↓reduceIte]
        refine ⟨⟨hz.1, ?_⟩, hz.2.1, hz.2.2.1, hz.2.2.2⟩
        rintro ⟨w, hw_int, rfl⟩
        have hw_peel : w ∈ emdPeelDom c₁ δ_x Rm := interior_subset hw_int
        have hw_Ctwo : w ∈ C_two := hSub_peel_two hw_peel
        have hz_sh : β_sh w ∈ β_sh '' C_sh := by
          rw [← hs7]; exact ⟨hz.1, ⟨w, hw_Ctwo, rfl⟩⟩
        rcases hz_sh with ⟨w', hw'_sh, hw'_eq⟩
        have hw_eq : w = w' := hs_inj_β hw_Ctwo (hSub_sh_two hw'_sh) hw'_eq.symm
        rw [← hw_eq] at hw'_sh
        refine hz_in ⟨w, ⟨hw'_sh.1, ?_⟩, rfl⟩
        rcases hw_peel.2.2.2 with c0 | c1 | c2
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inr (Or.inr (by linarith))

    let U_peel_open : Set R3 :=
      {y : R3 | |y 0| < c₁ + δ_x / 2 ∧ Rm - 1 / 16 < M_yz y ∧ M_yz y < Rm + 4 + 1 / 16 ∧
        (c_core < |y 0| ∨ M_yz y < R_in_core ∨ R_out_core < M_yz y)}
    have hOpen_Upeel : IsOpen U_peel_open :=
      (isOpen_lt (hCont_coord 0).abs continuous_const).inter
        ((isOpen_lt continuous_const hCont_Myz).inter
          ((isOpen_lt hCont_Myz continuous_const).inter
            ((isOpen_lt continuous_const (hCont_coord 0).abs).union
              ((isOpen_lt hCont_Myz continuous_const).union
                (isOpen_lt continuous_const hCont_Myz)))))
    have hUpeel_sub_int : U_peel_open ⊆ interior (emdPeelDom c₁ δ_x Rm) := by
      refine interior_maximal ?_ hOpen_Upeel
      rintro y ⟨h0, h1, h2, hcol⟩
      refine ⟨le_of_lt h0, le_of_lt h1, le_of_lt h2, ?_⟩
      rcases hcol with c0 | c1 | c2
      · exact Or.inl (le_of_lt c0)
      · exact Or.inr (Or.inl (le_of_lt c1))
      · exact Or.inr (Or.inr (le_of_lt c2))

    have hId_Reast : ∀ z ∈ M_slice, R_east z = z := by
      intro z hz
      have hz_ws : z ∈ W_slice := ⟨hz.1.1, hz.2.1, hz.2.2.1, hz.2.2.2⟩
      by_cases hz_in : z ∈ β_sh '' C_in
      · dsimp [R_east]; simp only [hz_in, ↓reduceIte]
        rcases hz_in with ⟨x, hx_in, rfl⟩
        rw [hs_left_β x (hSub_in_two hx_in)]
        obtain ⟨hx1_M, hx1_lo, hx1_hi, _, _, _⟩ := hCin_east_props x hx_in hz_ws
        have hx_not_open : x ∉ U_peel_open :=
          fun hx_op => hz.1.2 ⟨x, hUpeel_sub_int hx_op, rfl⟩
        have hx0_lt : |x 0| < c₁ + δ_x / 2 := by linarith [hx_in.1.1]
        have hM_gt : Rm - 1 / 16 < M_yz x := by linarith [hx_in.1.2.1]
        have hM_lt : M_yz x < Rm + 4 + 1 / 16 := by linarith [hx_in.1.2.2]
        have hNotCol : ¬ (c_core < |x 0| ∨ M_yz x < R_in_core ∨ R_out_core < M_yz x) :=
          fun hcol => hx_not_open ⟨hx0_lt, hM_gt, hM_lt, hcol⟩
        push_neg at hNotCol
        have hc0_id : clamp1 (-c_core) c_core (x 0) = x 0 := by
          rcases abs_le.mp hNotCol.1 with ⟨h0a, h0b⟩
          exact hClamp_id h0a h0b
        have hc1_id : clamp1 R_in_core R_out_core (x 1) = x 1 :=
          hClamp_id (by linarith [hNotCol.2.1]) (by linarith [hNotCol.2.2])
        have hρ_id : ρ_east x = x := by
          ext i; fin_cases i
          · change clamp1 (-c_core) c_core (x 0) = x 0; exact hc0_id
          · change clamp1 R_in_core R_out_core (x 1) = x 1; exact hc1_id
          · rfl
        rw [hρ_id]
      · dsimp [R_east]; simp [hz_in]

    have hCorner_Reast : R_east (β_sh (BraidClosure.mkR3 c₁ Rm cj)) =
        β_sh (BraidClosure.mkR3 (c₁ - δ_x / 4) (Rm + 1 / 32) cj) := by
      let x_c := BraidClosure.mkR3 c₁ Rm cj
      have hxc_Myz : max (|x_c 1|) (|x_c 2|) = Rm := by
        dsimp [x_c]; rw [hMk1, hMk2, abs_of_pos hRm_pos]
        exact max_eq_left (by linarith)
      have hxc_in : x_c ∈ C_in := by
        refine ⟨⟨by dsimp [x_c]; rw [hMk0, abs_of_pos hc₁_pos],
          by rw [hxc_Myz], by rw [hxc_Myz]; linarith⟩,
          Or.inl (by dsimp [x_c]; rw [hMk0, abs_of_pos hc₁_pos]; linarith)⟩
      have hβxc_in : β_sh x_c ∈ β_sh '' C_in := ⟨x_c, hxc_in, rfl⟩
      change (if β_sh x_c ∈ β_sh '' C_in then β_sh (ρ_east (β_sh_inv (β_sh x_c))) else β_sh x_c) =
        β_sh (BraidClosure.mkR3 c_core R_in_core cj)
      rw [if_pos hβxc_in, hs_left_β x_c (hSub_in_two hxc_in)]
      have hρ_xc : ρ_east x_c = BraidClosure.mkR3 c_core R_in_core cj := by
        dsimp [ρ_east, x_c, clamp1]
        rw [hMk0, hMk1, hMk2,
          min_eq_left (by dsimp [c_core]; linarith),
          max_eq_right (by linarith),
          min_eq_right (by dsimp [R_out_core]; linarith),
          max_eq_left (by dsimp [R_in_core]; linarith)]
      rw [hρ_xc]

    exact ⟨R_east, hCont_Reast, hMaps_Reast, hId_Reast, hCorner_Reast⟩

  
  
  
  have hPillar2 :
      ContinuousOn (fun t : ℝ => sqPerimParam 1 (8 * t)) (Set.Icc (0 : ℝ) 1) ∧
      sqPerimParam 1 (8 * 0) = (1, -1) ∧
      sqPerimParam 1 (8 * 1) = (1, -1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, sqPerimParam 1 (8 * t) ∈ sqBdry) ∧
      γ_core 0 = β_sh (BraidClosure.mkR3 (c₁ - δ_x / 4) (Rm + 1 / 32) cj) ∧
      Set.MapsTo γ_core (Set.Icc (0 : ℝ) 1) M_slice ∧
      ContinuousOn g_bdry sqBdry ∧
      Set.MapsTo g_bdry sqBdry W_slice ∧
      g_bdry (1, -1) = β_sh (BraidClosure.mkR3 c₁ Rm cj) ∧
      (∀ q ∈ sqBdry, |q.1| = 1 →
        ∃ y₁ ∈ Set.Icc Rm (Rm + 4),
          (|q.2| < 1 → y₁ ∈ Set.Ioo Rm (Rm + 4)) ∧
          (q.2 = -1 → y₁ = Rm) ∧
          (q.2 = 1 → y₁ = Rm + 4) ∧
          g_bdry q = h_tilde (BraidClosure.mkR3 (q.1 * c₁) y₁ cj)) ∧
      (∀ q ∈ sqBdry, q.2 = -1 →
        ∃ x₀ ∈ Set.Icc (-c₁) c₁,
          (|q.1| < 1 → |x₀| < c₁) ∧
          g_bdry q = α_m (BraidClosure.mkR3 x₀ Rm cj)) ∧
      (∀ q ∈ sqBdry, q.2 = 1 →
        ∃ x₀ ∈ Set.Icc (-c₁) c₁,
          (|q.1| < 1 → |x₀| < c₁) ∧
          g_bdry q = α_m1 (BraidClosure.mkR3 x₀ (Rm + 4) cj)) ∧
      ∃ H_col : ℝ × ℝ → R3,
        ContinuousOn H_col (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ t ∈ Set.Icc (0 : ℝ) 1, H_col (s, t) ∈ W_slice) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          H_col (0, t) = γ_core t ∧ H_col (1 / 2, t) = g_bdry (sqPerimParam 1 (8 * t))) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), H_col (s, 0) = H_col (s, 1)) := by
    have hSq_lt1 : ∀ {t : ℝ}, 0 ≤ t → t < 1 →
        sqPerimParam 1 (8 * t) =
          if 8 * t < 2 then (1, -1 + 8 * t)
          else if 8 * t < 4 then (3 - 8 * t, 1)
          else if 8 * t < 6 then (-1, 5 - 8 * t)
          else (-7 + 8 * t, -1) := by
      intro t ht0 ht1
      unfold sqPerimParam
      have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
      have hfl : Int.floor ((8 * t) / 8) = 0 := by
        rw [show (8 * t) / 8 = t by ring, Int.floor_eq_iff]
        exact ⟨by simpa using ht0, by simpa using ht1⟩
      simp only [hr, ↓reduceIte, mul_one, hfl, Int.cast_zero, mul_zero, sub_zero]

    have hSq_at0 : sqPerimParam 1 (8 * 0) = (1, -1) := by
      rw [hSq_lt1 le_rfl (by norm_num)]; norm_num

    have hSq_at1 : sqPerimParam 1 (8 * 1) = (1, -1) := by
      unfold sqPerimParam
      norm_num

    have hSq_seg1 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), sqPerimParam 1 (8 * t) = (1, -1 + 8 * t) := by
      intro t ⟨ht0, ht1⟩
      rw [hSq_lt1 ht0 (by linarith)]
      rcases lt_or_eq_of_le ht1 with hlt | rfl
      · rw [if_pos (by linarith)]
      · norm_num

    have hSq_seg2 : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2), sqPerimParam 1 (8 * t) = (3 - 8 * t, 1) := by
      intro t ⟨ht0, ht1⟩
      rw [hSq_lt1 (by linarith) (by linarith)]
      rw [if_neg (by linarith)]
      rcases lt_or_eq_of_le ht1 with hlt | rfl
      · rw [if_pos (by linarith)]
      · norm_num

    have hSq_seg3 : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (3 / 4), sqPerimParam 1 (8 * t) = (-1, 5 - 8 * t) := by
      intro t ⟨ht0, ht1⟩
      rw [hSq_lt1 (by linarith) (by linarith)]
      rw [if_neg (by linarith), if_neg (by linarith)]
      rcases lt_or_eq_of_le ht1 with hlt | rfl
      · rw [if_pos (by linarith)]
      · norm_num

    have hSq_seg4 : ∀ t ∈ Set.Icc (3 / 4 : ℝ) 1, sqPerimParam 1 (8 * t) = (-7 + 8 * t, -1) := by
      intro t ⟨ht0, ht1⟩
      rcases lt_or_eq_of_le ht1 with hlt | rfl
      · rw [hSq_lt1 (by linarith) hlt, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
      · rw [hSq_at1]; norm_num

    have hIcc_split : Set.Icc (0 : ℝ) 1 =
        ((Set.Icc 0 (1 / 4) ∪ Set.Icc (1 / 4) (1 / 2)) ∪ Set.Icc (1 / 2) (3 / 4)) ∪
          Set.Icc (3 / 4) 1 := by
      ext t; simp only [Set.mem_Icc, Set.mem_union]
      constructor
      · rintro ⟨h0, h1⟩
        rcases le_total t (1 / 4) with c1 | c1
        · left; left; left; exact ⟨h0, c1⟩
        · rcases le_total t (1 / 2) with c2 | c2
          · left; left; right; exact ⟨c1, c2⟩
          · rcases le_total t (3 / 4) with c3 | c3
            · left; right; exact ⟨c2, c3⟩
            · right; exact ⟨c3, h1⟩
      · rintro (((⟨h0, h1⟩ | ⟨h0, h1⟩) | ⟨h0, h1⟩) | ⟨h0, h1⟩) <;>
          exact ⟨by linarith, by linarith⟩

    have hCont_sq : ContinuousOn (fun t : ℝ => sqPerimParam 1 (8 * t)) (Set.Icc (0 : ℝ) 1) := by
      have hc1 : ContinuousOn (fun t : ℝ => sqPerimParam 1 (8 * t)) (Set.Icc 0 (1 / 4)) :=
        (continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id))).continuousOn.congr
          hSq_seg1
      have hc2 : ContinuousOn (fun t : ℝ => sqPerimParam 1 (8 * t)) (Set.Icc (1 / 4) (1 / 2)) :=
        ((continuous_const.sub (continuous_const.mul continuous_id)).prodMk continuous_const).continuousOn.congr
          hSq_seg2
      have hc3 : ContinuousOn (fun t : ℝ => sqPerimParam 1 (8 * t)) (Set.Icc (1 / 2) (3 / 4)) :=
        (continuous_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn.congr
          hSq_seg3
      have hc4 : ContinuousOn (fun t : ℝ => sqPerimParam 1 (8 * t)) (Set.Icc (3 / 4) 1) :=
        ((continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_const).continuousOn.congr
          hSq_seg4
      rw [hIcc_split]
      exact ((hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc).union_of_isClosed
        hc3 (isClosed_Icc.union isClosed_Icc) isClosed_Icc).union_of_isClosed
        hc4 ((isClosed_Icc.union isClosed_Icc).union isClosed_Icc) isClosed_Icc

    have hMem_sqBdry : ∀ t ∈ Set.Icc (0 : ℝ) 1, sqPerimParam 1 (8 * t) ∈ sqBdry := by
      intro t ht
      rw [hIcc_split] at ht
      rcases ht with (((h1 | h2) | h3) | h4)
      · rw [hSq_seg1 t h1]
        have hy : |-1 + 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
        refine ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by linarith [h1.1], by linarith [h1.2]⟩⟩, ?_⟩
        dsimp; rw [abs_one, max_eq_left hy]
      · rw [hSq_seg2 t h2]
        have hx : |3 - 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith [h2.2], by linarith [h2.1]⟩
        refine ⟨⟨⟨by linarith [h2.2], by linarith [h2.1]⟩, ⟨by norm_num, by norm_num⟩⟩, ?_⟩
        dsimp; rw [abs_one, max_eq_right hx]
      · rw [hSq_seg3 t h3]
        have hy : |5 - 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith [h3.2], by linarith [h3.1]⟩
        refine ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by linarith [h3.2], by linarith [h3.1]⟩⟩, ?_⟩
        dsimp; rw [abs_neg, abs_one, max_eq_left hy]
      · rw [hSq_seg4 t h4]
        have hx : |-7 + 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith [h4.1], by linarith [h4.2]⟩
        refine ⟨⟨⟨by linarith [h4.1], by linarith [h4.2]⟩, ⟨by norm_num, by norm_num⟩⟩, ?_⟩
        dsimp; rw [abs_neg, abs_one, max_eq_right hx]

    
    have hPl3Pos_props : ∀ {a₁ a₂ a₃ : ℝ}, 0 < a₁ → a₁ < a₂ → a₂ < a₃ →
        Continuous (emdPl3Pos a₁ a₂ a₃) ∧
        emdPl3Pos a₁ a₂ a₃ 0 = 0 ∧
        (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ emdPl3Pos a₁ a₂ a₃ u ∧ emdPl3Pos a₁ a₂ a₃ u ≤ a₃) ∧
        (∀ u ∈ Set.Ico (0 : ℝ) 1, emdPl3Pos a₁ a₂ a₃ u < a₃) ∧
        (∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), emdPl3Pos a₁ a₂ a₃ u ≤ a₂) ∧
        (∀ u : ℝ, 1 / 2 ≤ u →
          emdPl3Pos a₁ a₂ a₃ u = a₂ + max 0 (2 * (a₃ - a₂) * (u - 1 / 2))) := by
      intro a₁ a₂ a₃ ha1 ha12 ha23
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · unfold emdPl3Pos
        exact ((continuous_const.min (continuous_const.mul continuous_id)).add
          (continuous_const.min (continuous_const.max
            (continuous_const.mul (continuous_id.sub continuous_const))))).add
          (continuous_const.max (continuous_const.mul (continuous_id.sub continuous_const)))
      · unfold emdPl3Pos
        rw [mul_zero, min_eq_right (le_of_lt ha1),
          max_eq_left (by nlinarith : 8 * (a₂ - a₁) * ((0 : ℝ) - 3 / 8) ≤ 0),
          min_eq_right (by linarith),
          max_eq_left (by nlinarith : 2 * (a₃ - a₂) * ((0 : ℝ) - 1 / 2) ≤ 0)]
        norm_num
      · rintro u ⟨hu0, hu1⟩
        unfold emdPl3Pos
        have t1_lo : 0 ≤ min a₁ ((8 / 3 : ℝ) * a₁ * u) := le_min (le_of_lt ha1) (by nlinarith)
        have t1_hi : min a₁ ((8 / 3 : ℝ) * a₁ * u) ≤ a₁ := min_le_left _ _
        have t2_lo : 0 ≤ min (a₂ - a₁) (max 0 (8 * (a₂ - a₁) * (u - 3 / 8))) :=
          le_min (by linarith) (le_max_left _ _)
        have t2_hi : min (a₂ - a₁) (max 0 (8 * (a₂ - a₁) * (u - 3 / 8))) ≤ a₂ - a₁ := min_le_left _ _
        have t3_lo : 0 ≤ max 0 (2 * (a₃ - a₂) * (u - 1 / 2)) := le_max_left _ _
        have t3_hi : max 0 (2 * (a₃ - a₂) * (u - 1 / 2)) ≤ a₃ - a₂ :=
          max_le (by linarith) (by nlinarith)
        exact ⟨by linarith, by linarith⟩
      · rintro u ⟨_, hu1⟩
        unfold emdPl3Pos
        have t1_hi : min a₁ ((8 / 3 : ℝ) * a₁ * u) ≤ a₁ := min_le_left _ _
        have t2_hi : min (a₂ - a₁) (max 0 (8 * (a₂ - a₁) * (u - 3 / 8))) ≤ a₂ - a₁ := min_le_left _ _
        have t3_lt : max 0 (2 * (a₃ - a₂) * (u - 1 / 2)) < a₃ - a₂ :=
          max_lt (by linarith) (by nlinarith)
        linarith
      · rintro u ⟨_, hu12⟩
        unfold emdPl3Pos
        have t1_hi : min a₁ ((8 / 3 : ℝ) * a₁ * u) ≤ a₁ := min_le_left _ _
        have t2_hi : min (a₂ - a₁) (max 0 (8 * (a₂ - a₁) * (u - 3 / 8))) ≤ a₂ - a₁ := min_le_left _ _
        have t3_eq : max 0 (2 * (a₃ - a₂) * (u - 1 / 2)) = 0 := max_eq_left (by nlinarith)
        linarith
      · intro u hu12
        unfold emdPl3Pos
        have t1_eq : min a₁ ((8 / 3 : ℝ) * a₁ * u) = a₁ := min_eq_left (by nlinarith)
        have t2_eq : min (a₂ - a₁) (max 0 (8 * (a₂ - a₁) * (u - 3 / 8))) = a₂ - a₁ :=
          min_eq_left (le_trans (by nlinarith) (le_max_right _ _))
        rw [t1_eq, t2_eq]
        ring

    have hPl3Odd_props : ∀ {a₁ a₂ a₃ : ℝ}, 0 < a₁ → a₁ < a₂ → a₂ < a₃ →
        Continuous (emdPl3Odd a₁ a₂ a₃) ∧
        emdPl3Odd a₁ a₂ a₃ 1 = a₃ ∧
        emdPl3Odd a₁ a₂ a₃ (-1) = -a₃ ∧
        emdPl3Odd a₁ a₂ a₃ (1 / 2) = a₂ ∧
        emdPl3Odd a₁ a₂ a₃ (-(1 / 2)) = -a₂ ∧
        (∀ w : ℝ, |w| ≤ 1 → |emdPl3Odd a₁ a₂ a₃ w| ≤ a₃) ∧
        (∀ w : ℝ, |w| < 1 → |emdPl3Odd a₁ a₂ a₃ w| < a₃) ∧
        (∀ w : ℝ, |w| ≤ 1 / 2 → |emdPl3Odd a₁ a₂ a₃ w| ≤ a₂) ∧
        (∀ w : ℝ, 1 / 2 ≤ |w| → |w| ≤ 1 → a₂ ≤ |emdPl3Odd a₁ a₂ a₃ w|) := by
      intro a₁ a₂ a₃ ha1 ha12 ha23
      obtain ⟨hC, h0, hBd, hLt, hLe12, hGe12⟩ := hPl3Pos_props ha1 ha12 ha23
      have hVal_pos : ∀ {w : ℝ}, 0 ≤ w → emdPl3Odd a₁ a₂ a₃ w = emdPl3Pos a₁ a₂ a₃ w := by
        intro w hw
        unfold emdPl3Odd
        rw [max_eq_right hw, max_eq_left (by linarith), h0, sub_zero]
      have hVal_neg : ∀ {w : ℝ}, w ≤ 0 → emdPl3Odd a₁ a₂ a₃ w = -emdPl3Pos a₁ a₂ a₃ (-w) := by
        intro w hw
        unfold emdPl3Odd
        rw [max_eq_left hw, max_eq_right (by linarith), h0, zero_sub]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · unfold emdPl3Odd
        exact (hC.comp (continuous_const.max continuous_id)).sub
          (hC.comp (continuous_const.max continuous_id.neg))
      · rw [hVal_pos (by norm_num), hGe12 1 (by norm_num),
          max_eq_right (by linarith)]; ring
      · rw [hVal_neg (by norm_num), neg_neg, hGe12 1 (by norm_num),
          max_eq_right (by linarith)]; ring
      · rw [hVal_pos (by norm_num), hGe12 (1 / 2) le_rfl]; norm_num
      · rw [hVal_neg (by norm_num), neg_neg, hGe12 (1 / 2) le_rfl]; norm_num
      · intro w hw
        rcases le_total 0 w with hw0 | hw0
        · rw [hVal_pos hw0]
          have h := hBd w ⟨hw0, (abs_le.mp hw).2⟩
          rw [abs_of_nonneg h.1]; exact h.2
        · rw [hVal_neg hw0, abs_neg]
          have h := hBd (-w) ⟨by linarith, by linarith [(abs_le.mp hw).1]⟩
          rw [abs_of_nonneg h.1]; exact h.2
      · intro w hw
        rcases le_total 0 w with hw0 | hw0
        · rw [hVal_pos hw0]
          have h1 := (hBd w ⟨hw0, le_of_lt (abs_lt.mp hw).2⟩).1
          rw [abs_of_nonneg h1]
          exact hLt w ⟨hw0, (abs_lt.mp hw).2⟩
        · rw [hVal_neg hw0, abs_neg]
          have h1 := (hBd (-w) ⟨by linarith, le_of_lt (by linarith [(abs_lt.mp hw).1])⟩).1
          rw [abs_of_nonneg h1]
          exact hLt (-w) ⟨by linarith, by linarith [(abs_lt.mp hw).1]⟩
      · intro w hw
        rcases le_total 0 w with hw0 | hw0
        · rw [hVal_pos hw0]
          have h1 := (hBd w ⟨hw0, by linarith [(abs_le.mp hw).2]⟩).1
          rw [abs_of_nonneg h1]
          exact hLe12 w ⟨hw0, (abs_le.mp hw).2⟩
        · rw [hVal_neg hw0, abs_neg]
          have h1 := (hBd (-w) ⟨by linarith, by linarith [(abs_le.mp hw).1]⟩).1
          rw [abs_of_nonneg h1]
          exact hLe12 (-w) ⟨by linarith, by linarith [(abs_le.mp hw).1]⟩
      · intro w hw12 hw1
        rcases le_total 0 w with hw0 | hw0
        · rw [abs_of_nonneg hw0] at hw12 hw1
          rw [hVal_pos hw0, abs_of_nonneg (hBd w ⟨hw0, hw1⟩).1, hGe12 w hw12]
          linarith [le_max_left 0 (2 * (a₃ - a₂) * (w - 1 / 2))]
        · rw [abs_of_nonpos hw0] at hw12 hw1
          rw [hVal_neg hw0, abs_neg, abs_of_nonneg (hBd (-w) ⟨by linarith, hw1⟩).1, hGe12 (-w) hw12]
          linarith [le_max_left 0 (2 * (a₃ - a₂) * (-w - 1 / 2))]

    obtain ⟨hC_x0, hx0_1, hx0_m1, hx0_h, hx0_mh, hx0_bd1, hx0_lt1, hx0_bdh, hx0_ge_h⟩ :=
      hPl3Odd_props (a₁ := c₁ - δ_x / 2) (a₂ := c₁ - δ_x / 4) (a₃ := c₁)
        (by linarith) (by linarith) (by linarith)
    obtain ⟨hC_x1, hx1_1, hx1_m1, hx1_h, hx1_mh, hx1_bd1, hx1_lt1, hx1_bdh, hx1_ge_h⟩ :=
      hPl3Odd_props (a₁ := 31 / 16) (a₂ := 63 / 32) (a₃ := 2)
        (by norm_num) (by norm_num) (by norm_num)

    have hCont_trough : Continuous (emdTroughFwd c₁ δ_x Rm cj) := by
      unfold emdTroughFwd
      exact hCont_mkR3
        (hC_x0.comp (hCont_coord 0))
        (continuous_const.add (hC_x1.comp (hCont_coord 1)))
        (continuous_const.add (hCont_coord 2))

    have hTrough_Cin : ∀ (u v : ℝ), 1 / 2 ≤ max (|u|) (|v|) → max (|u|) (|v|) ≤ 1 →
        let x := emdTroughFwd c₁ δ_x Rm cj (BraidClosure.mkR3 u v 0)
        x ∈ C_in ∧ M_yz x = x 1 ∧ β_sh x ∈ W_slice := by
      intro u v hlo hhi
      let x := emdTroughFwd c₁ δ_x Rm cj (BraidClosure.mkR3 u v 0)
      have hu1 : |u| ≤ 1 := le_trans (le_max_left _ _) hhi
      have hv1 : |v| ≤ 1 := le_trans (le_max_right _ _) hhi
      have hx0_le : |x 0| ≤ c₁ := by
        dsimp [x, emdTroughFwd]; rw [hMk0, hMk0]; exact hx0_bd1 u hu1
      have hv_bd : |emdPl3Odd (31 / 16) (63 / 32) 2 v| ≤ 2 := hx1_bd1 v hv1
      have hx1_lo : Rm ≤ x 1 := by
        dsimp [x, emdTroughFwd]; rw [hMk1, hMk1]; linarith [(abs_le.mp hv_bd).1]
      have hx1_hi : x 1 ≤ Rm + 4 := by
        dsimp [x, emdTroughFwd]; rw [hMk1, hMk1]; linarith [(abs_le.mp hv_bd).2]
      have hx2_eq : x 2 = cj := by
        dsimp [x, emdTroughFwd]; rw [hMk2, hMk2, add_zero]
      have hx_Myz : M_yz x = x 1 := by
        dsimp [M_yz]
        rw [hx2_eq, abs_of_pos (by linarith)]
        exact max_eq_left (by linarith)
      have hx_Cin : x ∈ C_in := by
        refine ⟨⟨hx0_le, by change Rm ≤ M_yz x; linarith, by change M_yz x ≤ Rm + 4; linarith⟩, ?_⟩
        rcases le_max_iff.mp hlo with hu_ge | hv_ge
        · left
          have := hx0_ge_h u hu_ge hu1
          dsimp [x, emdTroughFwd] at ⊢
          rw [hMk0, hMk0]; linarith
        · right
          have hge := hx1_ge_h v hv_ge hv1
          rcases le_abs.mp hge with hvp | hvn
          · right
            change Rm + 4 - 1 / 16 ≤ M_yz x
            rw [hx_Myz]; dsimp [x, emdTroughFwd]; rw [hMk1, hMk1]; linarith
          · left
            change M_yz x ≤ Rm + 1 / 16
            rw [hx_Myz]; dsimp [x, emdTroughFwd]; rw [hMk1, hMk1]; linarith
      have hβ_Wm : β_sh x ∈ W_m := hs8 ⟨x, hSub_in_sh hx_Cin, rfl⟩
      have hPi : Pi_m (β_sh x) = (x 1, cj) := by
        have := hs18 x hx_Cin; rwa [hx2_eq] at this
      refine ⟨hx_Cin, hx_Myz, hβ_Wm, ?_, ?_, ?_⟩
      · rw [hPi]; linarith
      · rw [hPi]; linarith [ht_minus.2]
      · rw [hPi]; linarith [ht_plus.1]

    have hγ_at0 : γ_core 0 = β_sh (BraidClosure.mkR3 (c₁ - δ_x / 4) (Rm + 1 / 32) cj) := by
      dsimp [γ_core, emdCoreStripLoop]
      rw [hSq_at0]
      dsimp [emdTroughFwd]
      rw [hMk0, hMk1, hMk2, show (-1 : ℝ) / 2 = -(1 / 2) by norm_num, hx0_h, hx1_mh]
      congr 1
      ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring

    have hMaps_γ : Set.MapsTo γ_core (Set.Icc (0 : ℝ) 1) M_slice := by
      intro t ht
      let p := sqPerimParam 1 (8 * t)
      have hp_bdry : p ∈ sqBdry := hMem_sqBdry t ht
      have hmax_half : max (|p.1 / 2|) (|p.2 / 2|) = 1 / 2 := by
        have h1 : |p.1 / 2| = |p.1| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h2 : |p.2 / 2| = |p.2| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [h1, h2]
        rcases max_choice (|p.1|) (|p.2|) with hm1 | hm2
        · have hp1 : |p.1| = 1 := by have := hp_bdry.2; rwa [hm1] at this
          have hp2 : |p.2| ≤ 1 := abs_le.mpr hp_bdry.1.2
          rw [hp1, max_eq_left (by linarith)]
        · have hp2 : |p.2| = 1 := by have := hp_bdry.2; rwa [hm2] at this
          have hp1 : |p.1| ≤ 1 := abs_le.mpr hp_bdry.1.1
          rw [hp2, max_eq_right (by linarith)]
      obtain ⟨hx_Cin, _, hβ_ws⟩ :=
        hTrough_Cin (p.1 / 2) (p.2 / 2) (by linarith) (by linarith)
      let x := emdTroughFwd c₁ δ_x Rm cj (BraidClosure.mkR3 (p.1 / 2) (p.2 / 2) 0)
      change β_sh x ∈ M_slice
      refine ⟨⟨hβ_ws.1, ?_⟩, hβ_ws.2.1, hβ_ws.2.2.1, hβ_ws.2.2.2⟩
      rintro ⟨w, hw_int, hw_eq⟩
      have hwx : w = x :=
        hs_inj_β (hSub_peel_two (interior_subset hw_int)) (hSub_in_two hx_Cin) hw_eq
      rw [hwx] at hw_int
      have hx0_le : |x 0| ≤ c_core := by
        dsimp [x, emdTroughFwd]; rw [hMk0, hMk0]
        exact hx0_bdh (p.1 / 2) (le_trans (le_max_left _ _) (le_of_eq hmax_half))
      have hv_bd : |emdPl3Odd (31 / 16) (63 / 32) 2 (p.2 / 2)| ≤ 63 / 32 :=
        hx1_bdh (p.2 / 2) (le_trans (le_max_right _ _) (le_of_eq hmax_half))
      have hx1_lo : R_in_core ≤ x 1 := by
        dsimp [x, emdTroughFwd, R_in_core]; rw [hMk1, hMk1]; linarith [(abs_le.mp hv_bd).1]
      have hx1_hi : x 1 ≤ R_out_core := by
        dsimp [x, emdTroughFwd, R_out_core]; rw [hMk1, hMk1]; linarith [(abs_le.mp hv_bd).2]
      have hx2_lt : |x 2| < Rm := by
        dsimp [x, emdTroughFwd]; rw [hMk2, hMk2, add_zero]; linarith
      exact hNotIntPeel x hx0_le hx1_lo hx1_hi hx2_lt hw_int

    have hCont_g : ContinuousOn g_bdry sqBdry := by
      refine hs_cont_β.comp (hCont_trough.comp
        (hCont_mkR3 continuous_fst continuous_snd continuous_const)).continuousOn ?_
      intro q hq
      exact hSub_in_two (hTrough_Cin q.1 q.2 (by linarith [hq.2]) (by linarith [hq.2])).1

    have hMaps_g : Set.MapsTo g_bdry sqBdry W_slice :=
      fun q hq => (hTrough_Cin q.1 q.2 (by linarith [hq.2]) (by linarith [hq.2])).2.2

    have hg_corner : g_bdry (1, -1) = β_sh (BraidClosure.mkR3 c₁ Rm cj) := by
      dsimp [g_bdry, emdTroughFwd]
      rw [hMk0, hMk1, hMk2, hx0_1, hx1_m1]
      congr 1
      ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring

    have hg_vert : ∀ q ∈ sqBdry, |q.1| = 1 →
        ∃ y₁ ∈ Set.Icc Rm (Rm + 4),
          (|q.2| < 1 → y₁ ∈ Set.Ioo Rm (Rm + 4)) ∧
          (q.2 = -1 → y₁ = Rm) ∧
          (q.2 = 1 → y₁ = Rm + 4) ∧
          g_bdry q = h_tilde (BraidClosure.mkR3 (q.1 * c₁) y₁ cj) := by
      intro q hq hq1
      let y₁ : ℝ := Rm + 2 + emdPl3Odd (31 / 16) (63 / 32) 2 q.2
      have hq2_le : |q.2| ≤ 1 := abs_le.mpr hq.1.2
      have hv_bd : |emdPl3Odd (31 / 16) (63 / 32) 2 q.2| ≤ 2 := hx1_bd1 q.2 hq2_le
      refine ⟨y₁, ⟨by dsimp [y₁]; linarith [(abs_le.mp hv_bd).1],
        by dsimp [y₁]; linarith [(abs_le.mp hv_bd).2]⟩, ?_, ?_, ?_, ?_⟩
      · intro hq2_lt
        have hv_lt := abs_lt.mp (hx1_lt1 q.2 hq2_lt)
        exact ⟨by dsimp [y₁]; linarith [hv_lt.1], by dsimp [y₁]; linarith [hv_lt.2]⟩
      · intro hq2_m1; dsimp [y₁]; rw [hq2_m1, hx1_m1]; ring
      · intro hq2_1; dsimp [y₁]; rw [hq2_1, hx1_1]; ring
      · have hx0_val : emdPl3Odd (c₁ - δ_x / 2) (c₁ - δ_x / 4) c₁ q.1 = q.1 * c₁ := by
          rcases eq_or_eq_neg_of_abs_eq hq1 with hp | hn
          · rw [hp, hx0_1, one_mul]
          · rw [hn, hx0_m1]; ring
        let x := emdTroughFwd c₁ δ_x Rm cj (BraidClosure.mkR3 q.1 q.2 0)
        have hx_eq : x = BraidClosure.mkR3 (q.1 * c₁) y₁ cj := by
          dsimp [x, emdTroughFwd, y₁]
          rw [hMk0, hMk1, hMk2, hx0_val, add_zero]
        have hx_sh : x ∈ C_sh :=
          hSub_in_sh (hTrough_Cin q.1 q.2 (by linarith [hq.2]) (by linarith [hq.2])).1
        change β_sh x = h_tilde (BraidClosure.mkR3 (q.1 * c₁) y₁ cj)
        rw [hs12 x hx_sh (by rw [hx_eq, hMk0, abs_mul, hq1, one_mul, abs_of_pos hc₁_pos]), hx_eq]

    have hg_bot : ∀ q ∈ sqBdry, q.2 = -1 →
        ∃ x₀ ∈ Set.Icc (-c₁) c₁,
          (|q.1| < 1 → |x₀| < c₁) ∧
          g_bdry q = α_m (BraidClosure.mkR3 x₀ Rm cj) := by
      intro q hq hq2
      let x₀ : ℝ := emdPl3Odd (c₁ - δ_x / 2) (c₁ - δ_x / 4) c₁ q.1
      have hx₀_bd := abs_le.mp (hx0_bd1 q.1 (abs_le.mpr hq.1.1))
      refine ⟨x₀, ⟨hx₀_bd.1, hx₀_bd.2⟩, fun hq1_lt => hx0_lt1 q.1 hq1_lt, ?_⟩
      obtain ⟨hx_Cin, hx_Myz, _⟩ :=
        hTrough_Cin q.1 q.2 (by linarith [hq.2]) (by linarith [hq.2])
      let x := emdTroughFwd c₁ δ_x Rm cj (BraidClosure.mkR3 q.1 q.2 0)
      have hx_eq : x = BraidClosure.mkR3 x₀ Rm cj := by
        dsimp [x, emdTroughFwd, x₀]
        rw [hMk0, hMk1, hMk2, hq2, hx1_m1, add_zero]
        congr 1; ring
      have hx_M : max (|x 1|) (|x 2|) = Rm := by
        change M_yz x = x 1 at hx_Myz
        change M_yz x = Rm
        rw [hx_Myz, hx_eq, hMk1]
      change β_sh x = α_m (BraidClosure.mkR3 x₀ Rm cj)
      rw [hs13 x (hSub_in_sh hx_Cin) hx_M, hx_eq]

    have hg_top : ∀ q ∈ sqBdry, q.2 = 1 →
        ∃ x₀ ∈ Set.Icc (-c₁) c₁,
          (|q.1| < 1 → |x₀| < c₁) ∧
          g_bdry q = α_m1 (BraidClosure.mkR3 x₀ (Rm + 4) cj) := by
      intro q hq hq2
      let x₀ : ℝ := emdPl3Odd (c₁ - δ_x / 2) (c₁ - δ_x / 4) c₁ q.1
      have hx₀_bd := abs_le.mp (hx0_bd1 q.1 (abs_le.mpr hq.1.1))
      refine ⟨x₀, ⟨hx₀_bd.1, hx₀_bd.2⟩, fun hq1_lt => hx0_lt1 q.1 hq1_lt, ?_⟩
      obtain ⟨hx_Cin, hx_Myz, _⟩ :=
        hTrough_Cin q.1 q.2 (by linarith [hq.2]) (by linarith [hq.2])
      let x := emdTroughFwd c₁ δ_x Rm cj (BraidClosure.mkR3 q.1 q.2 0)
      have hx_eq : x = BraidClosure.mkR3 x₀ (Rm + 4) cj := by
        dsimp [x, emdTroughFwd, x₀]
        rw [hMk0, hMk1, hMk2, hq2, hx1_1, add_zero]
        congr 1; ring
      have hx_M : max (|x 1|) (|x 2|) = Rm + 4 := by
        change M_yz x = x 1 at hx_Myz
        change M_yz x = Rm + 4
        rw [hx_Myz, hx_eq, hMk1]
      change β_sh x = α_m1 (BraidClosure.mkR3 x₀ (Rm + 4) cj)
      rw [hs14 x (hSub_in_sh hx_Cin) hx_M, hx_eq]

    let H_col : ℝ × ℝ → R3 := fun st =>
      let p := sqPerimParam 1 (8 * st.2)
      let lam := (1 / 2 : ℝ) + st.1
      β_sh (emdTroughFwd c₁ δ_x Rm cj (BraidClosure.mkR3 (lam * p.1) (lam * p.2) 0))

    have hCol_max : ∀ {s t : ℝ}, s ∈ Set.Icc (0 : ℝ) (1 / 2) → t ∈ Set.Icc (0 : ℝ) 1 →
        max (|((1 / 2 : ℝ) + s) * (sqPerimParam 1 (8 * t)).1|)
            (|((1 / 2 : ℝ) + s) * (sqPerimParam 1 (8 * t)).2|) = (1 / 2 : ℝ) + s := by
      intro s t hs ht
      let p := sqPerimParam 1 (8 * t)
      have hp : p ∈ sqBdry := hMem_sqBdry t ht
      have hlam_pos : 0 < (1 / 2 : ℝ) + s := by linarith [hs.1]
      rw [abs_mul, abs_mul, abs_of_pos hlam_pos]
      rcases max_choice (|p.1|) (|p.2|) with hm1 | hm2
      · have hp1 : |p.1| = 1 := by have := hp.2; rwa [hm1] at this
        have hp2 : |p.2| ≤ 1 := abs_le.mpr hp.1.2
        rw [hp1, mul_one, max_eq_left (by nlinarith)]
      · have hp2 : |p.2| = 1 := by have := hp.2; rwa [hm2] at this
        have hp1 : |p.1| ≤ 1 := abs_le.mpr hp.1.1
        rw [hp2, mul_one, max_eq_right (by nlinarith)]

    have hCont_Hcol : ContinuousOn H_col (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1) := by
      let inner_col : ℝ × ℝ → R3 := fun st =>
        let p := sqPerimParam 1 (8 * st.2)
        let lam := (1 / 2 : ℝ) + st.1
        emdTroughFwd c₁ δ_x Rm cj (BraidClosure.mkR3 (lam * p.1) (lam * p.2) 0)
      have hCont_p2 : ContinuousOn (fun st : ℝ × ℝ => sqPerimParam 1 (8 * st.2))
          (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1) :=
        hCont_sq.comp continuous_snd.continuousOn (fun _ h => h.2)
      have hCont_lam : ContinuousOn (fun st : ℝ × ℝ => (1 / 2 : ℝ) + st.1)
          (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1) :=
        (continuous_const.add continuous_fst).continuousOn
      have hCont_mk_col : ContinuousOn
          (fun st : ℝ × ℝ =>
            let p := sqPerimParam 1 (8 * st.2)
            let lam := (1 / 2 : ℝ) + st.1
            BraidClosure.mkR3 (lam * p.1) (lam * p.2) 0)
          (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1) := by
        have hEq : (fun st : ℝ × ℝ =>
            let p := sqPerimParam 1 (8 * st.2)
            let lam := (1 / 2 : ℝ) + st.1
            BraidClosure.mkR3 (lam * p.1) (lam * p.2) 0) =
          (fun q : ℝ × ℝ => BraidClosure.mkR3 q.1 q.2 0) ∘
            (fun st : ℝ × ℝ =>
              (((1 / 2 : ℝ) + st.1) * (sqPerimParam 1 (8 * st.2)).1,
               ((1 / 2 : ℝ) + st.1) * (sqPerimParam 1 (8 * st.2)).2)) := rfl
        rw [hEq]
        exact (hCont_mkR3 continuous_fst continuous_snd continuous_const).comp_continuousOn
          ((hCont_lam.mul (continuous_fst.comp_continuousOn hCont_p2)).prodMk
           (hCont_lam.mul (continuous_snd.comp_continuousOn hCont_p2)))
      have hCont_in : ContinuousOn inner_col (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1) :=
        hCont_trough.comp_continuousOn hCont_mk_col
      refine hs_cont_β.comp hCont_in ?_
      rintro ⟨s, t⟩ ⟨hs, ht⟩
      have hm := hCol_max hs ht
      exact hSub_in_two (hTrough_Cin _ _ (by rw [hm]; linarith [hs.1]) (by rw [hm]; linarith [hs.2])).1

    have hMaps_Hcol : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ t ∈ Set.Icc (0 : ℝ) 1,
        H_col (s, t) ∈ W_slice := by
      intro s hs t ht
      have hm := hCol_max hs ht
      exact (hTrough_Cin _ _ (by rw [hm]; linarith [hs.1]) (by rw [hm]; linarith [hs.2])).2.2

    have hEnd_Hcol : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        H_col (0, t) = γ_core t ∧ H_col (1 / 2, t) = g_bdry (sqPerimParam 1 (8 * t)) := by
      intro t _
      constructor
      · dsimp [H_col, γ_core, emdCoreStripLoop]
        rw [add_zero, show (1 / 2 : ℝ) * (sqPerimParam 1 (8 * t)).1 = (sqPerimParam 1 (8 * t)).1 / 2 by ring,
          show (1 / 2 : ℝ) * (sqPerimParam 1 (8 * t)).2 = (sqPerimParam 1 (8 * t)).2 / 2 by ring]
      · dsimp [H_col, g_bdry]
        norm_num

    have hLoop_Hcol : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), H_col (s, 0) = H_col (s, 1) := by
      intro s _
      dsimp [H_col]
      rw [hSq_at0, hSq_at1]

    exact ⟨hCont_sq, hSq_at0, hSq_at1, hMem_sqBdry, hγ_at0, hMaps_γ,
      hCont_g, hMaps_g, hg_corner, hg_vert, hg_bot, hg_top,
      H_col, hCont_Hcol, hMaps_Hcol, hEnd_Hcol, hLoop_Hcol⟩

  obtain ⟨R_east, hCont_Reast, hMaps_Reast, hId_Reast, hCorner_Reast⟩ := hPillar1
  obtain ⟨hCont_sq, hSq_at0, hSq_at1, hMem_sqBdry, hγ_at0, hMaps_γ,
    hCont_g, hMaps_g, hg_corner, hg_vert, hg_bot, hg_top,
    H_col, hCont_Hcol, hMaps_Hcol, hEnd_Hcol, hLoop_Hcol⟩ := hPillar2

  
  
  
  have hPillar3 : ∃ f_1 : ℝ × ℝ → R3,
      ContinuousOn f_1 sqDom ∧
      Set.MapsTo f_1 sqDom W_slice ∧
      (∀ q ∈ sqBdry, f_1 q = g_bdry q) := by
    obtain ⟨hc1_m, _hc2_m, _hc3_m, hc4_m, _hc5_m, _hc6_m, hc7_m, _hc8_m, hc9_m, _hc10_m,
        _hc11_m, _hc12_m, hc13_m, _hc14_m, _hc15_m, _hc16_m, hc17_m, hc18_m⟩ := hCut_m
    obtain ⟨hc1_m1, _hc2_m1, hc3_m1, hc4_m1, _hc5_m1, _hc6_m1, hc7_m1, _hc8_m1, hc9_m1, _hc10_m1,
        _hc11_m1, _hc12_m1, hc13_m1, _hc14_m1, _hc15_m1, _hc16_m1, hc17_m1, hc18_m1⟩ := hCut_m1

    let C_ann_m : Set R3 := oneHandleAnnCollarDom c₁ δ_x Rm (1 / 8)
    let C_ann_m1 : Set R3 := oneHandleAnnCollarDom c₁ δ_x (4 * ((m + 1 : ℕ) : ℝ)) (1 / 8)

    have hInj_ht : Function.Injective h_tilde :=
      Function.LeftInverse.injective hLeft_ht

    have hSub_Bm1_univ : B_m1 ⊆ h_tilde '' Set.univ := by
      intro z hz
      obtain ⟨u, _, rfl⟩ := hc4_m1 hz
      exact ⟨u, Set.mem_univ u, rfl⟩

    have hRight_Bm1 : ∀ z ∈ B_m1, h_tilde (h_tilde_inv z) = z := by
      intro z hz
      obtain ⟨u, _, rfl⟩ := hc4_m1 hz
      rw [hLeft_ht]

    let u_bdry : ℝ × ℝ → R3 := fun q => h_tilde_inv (g_bdry q)
    have hCont_ubdry : ContinuousOn u_bdry sqBdry :=
      hCont_inv.comp hCont_g (fun _ hq => hSub_Bm1_univ (hMaps_g hq).1.1)
    have hubdry_right : ∀ q ∈ sqBdry, h_tilde (u_bdry q) = g_bdry q :=
      fun _ hq => hRight_Bm1 _ (hMaps_g hq).1.1

    have hubdry_props : ∀ q ∈ sqBdry,
        |u_bdry q 0| ≤ c₁ ∧
        (|q.1| < 1 → |u_bdry q 0| < c₁) ∧
        Rm - 1 / 4 ≤ u_bdry q 1 ∧ u_bdry q 1 ≤ Rm + 17 / 4 ∧
        |u_bdry q 2 - cj| ≤ 1 / 4 := by
      intro q hq
      have hq1_le : |q.1| ≤ 1 := abs_le.mpr hq.1.1
      rcases lt_or_eq_of_le hq1_le with hq1_lt | hq1_eq
      · have hq2_abs : |q.2| = 1 := by
          have hm := hq.2
          rcases max_choice (|q.1|) (|q.2|) with hm1 | hm2
          · exfalso; rw [hm1] at hm; linarith
          · rwa [hm2] at hm
        rcases eq_or_eq_neg_of_abs_eq hq2_abs with hq2_1 | hq2_m1
        · obtain ⟨x₀, ⟨hx₀_lo, hx₀_hi⟩, hx₀_lt_imp, hg_eq⟩ := hg_top q hq hq2_1
          let x := BraidClosure.mkR3 x₀ (Rm + 4) cj
          have hx_M : max (|x 1|) (|x 2|) = Rm + 4 := by
            dsimp [x]; rw [hMk1, hMk2, abs_of_pos (by linarith)]
            exact max_eq_left (by linarith)
          have hx_Cann : x ∈ C_ann_m1 := by
            refine ⟨by dsimp [x]; rw [hMk0]; linarith [abs_le.mpr ⟨hx₀_lo, hx₀_hi⟩], ?_, ?_⟩
            · rw [hx_M, hRm1_eq]; linarith
            · rw [hx_M, hRm1_eq]; linarith
          have hub_eq : u_bdry q = h_tilde_inv (α_m1 x) := by dsimp [u_bdry]; rw [hg_eq]
          have hu0_lt : |u_bdry q 0| < c₁ := by
            rw [hub_eq]
            exact hc13_m1 x hx_Cann (by dsimp [x]; rw [hMk0]; exact hx₀_lt_imp hq1_lt)
          have hd := hc18_m1 x hx_Cann
          rw [← hub_eq] at hd
          have hd1 := abs_le.mp hd.2.1
          have hd2 := hd.2.2
          dsimp [x] at hd1 hd2
          rw [hMk1] at hd1; rw [hMk2] at hd2
          exact ⟨le_of_lt hu0_lt, fun _ => hu0_lt, by linarith, by linarith, hd2⟩
        · obtain ⟨x₀, ⟨hx₀_lo, hx₀_hi⟩, hx₀_lt_imp, hg_eq⟩ := hg_bot q hq hq2_m1
          let x := BraidClosure.mkR3 x₀ Rm cj
          have hx_M : max (|x 1|) (|x 2|) = Rm := by
            dsimp [x]; rw [hMk1, hMk2, abs_of_pos hRm_pos]
            exact max_eq_left (by linarith)
          have hx_Cann : x ∈ C_ann_m := by
            refine ⟨by dsimp [x]; rw [hMk0]; linarith [abs_le.mpr ⟨hx₀_lo, hx₀_hi⟩], ?_, ?_⟩
            · rw [hx_M]; linarith
            · rw [hx_M]; linarith
          have hub_eq : u_bdry q = h_tilde_inv (α_m x) := by dsimp [u_bdry]; rw [hg_eq]
          have hu0_lt : |u_bdry q 0| < c₁ := by
            rw [hub_eq]
            exact hc13_m x hx_Cann (by dsimp [x]; rw [hMk0]; exact hx₀_lt_imp hq1_lt)
          have hd := hc18_m x hx_Cann
          rw [← hub_eq] at hd
          have hd1 := abs_le.mp hd.2.1
          have hd2 := hd.2.2
          dsimp [x] at hd1 hd2
          rw [hMk1] at hd1; rw [hMk2] at hd2
          exact ⟨le_of_lt hu0_lt, fun _ => hu0_lt, by linarith, by linarith, hd2⟩
      · obtain ⟨y₁, ⟨hy₁_lo, hy₁_hi⟩, _, _, _, hg_eq⟩ := hg_vert q hq hq1_eq
        have hub_eq : u_bdry q = BraidClosure.mkR3 (q.1 * c₁) y₁ cj := by
          dsimp [u_bdry]; rw [hg_eq, hLeft_ht]
        rw [hub_eq, hMk0, hMk1, hMk2, abs_mul, hq1_eq, one_mul, abs_of_pos hc₁_pos,
          sub_self, abs_zero]
        exact ⟨le_rfl, fun hlt => False.elim (by linarith), by linarith, by linarith, by norm_num⟩

    let u_star : R3 := BraidClosure.mkR3 0 (Rm + 2) cj
    let r_sq : ℝ × ℝ → ℝ := fun q => max (|q.1|) (|q.2|)
    let π_sq : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 / r_sq q, q.2 / r_sq q)
    let u_0 : ℝ × ℝ → R3 := fun q =>
      if r_sq q = 0 then u_star
      else (1 - r_sq q) • u_star + (r_sq q) • u_bdry (π_sq q)
    let f_0 : ℝ × ℝ → R3 := fun q => h_tilde (u_0 q)

    have hrsq_nonneg : ∀ q : ℝ × ℝ, 0 ≤ r_sq q :=
      fun q => le_trans (abs_nonneg _) (le_max_left _ _)

    have hπ_bdry : ∀ {q : ℝ × ℝ}, 0 < r_sq q → π_sq q ∈ sqBdry := by
      intro q hr
      have h1_abs : |(π_sq q).1| ≤ 1 := by
        dsimp [π_sq]; rw [abs_div, abs_of_pos hr]
        exact div_le_one_of_le₀ (le_max_left _ _) (le_of_lt hr)
      have h2_abs : |(π_sq q).2| ≤ 1 := by
        dsimp [π_sq]; rw [abs_div, abs_of_pos hr]
        exact div_le_one_of_le₀ (le_max_right _ _) (le_of_lt hr)
      refine ⟨⟨abs_le.mp h1_abs, abs_le.mp h2_abs⟩, ?_⟩
      rcases max_choice (|q.1|) (|q.2|) with hm1 | hm2
      · have hp1 : |(π_sq q).1| = 1 := by
          dsimp [π_sq]; rw [abs_div, abs_of_pos hr]
          have hr_eq : r_sq q = |q.1| := hm1
          rw [hr_eq, div_self (by rw [← hr_eq]; exact ne_of_gt hr)]
        rw [hp1, max_eq_left h2_abs]
      · have hp2 : |(π_sq q).2| = 1 := by
          dsimp [π_sq]; rw [abs_div, abs_of_pos hr]
          have hr_eq : r_sq q = |q.2| := hm2
          rw [hr_eq, div_self (by rw [← hr_eq]; exact ne_of_gt hr)]
        rw [hp2, max_eq_right h1_abs]

    have hu0_dist_star : ∀ q ∈ sqDom, ‖u_0 q - u_star‖ ≤ 6 * r_sq q := by
      intro q _
      by_cases hr0 : r_sq q = 0
      · dsimp [u_0]; rw [if_pos hr0, sub_self, norm_zero, hr0]; norm_num
      · have hr_pos : 0 < r_sq q := lt_of_le_of_ne (hrsq_nonneg q) (Ne.symm hr0)
        have hp : π_sq q ∈ sqBdry := hπ_bdry hr_pos
        obtain ⟨hb0, _, hb1_lo, hb1_hi, hb2⟩ := hubdry_props (π_sq q) hp
        have hle : ‖u_0 q - u_star‖ ≤ 2 * (3 * r_sq q) := by
          refine hNorm_le_two_sup (u_0 q - u_star) (3 * r_sq q) (by linarith) (fun i => ?_)
          have hcoord_eq : (u_0 q - u_star) i = r_sq q * (u_bdry (π_sq q) i - u_star i) := by
            dsimp [u_0]; rw [if_neg hr0]
            simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          rw [hcoord_eq, abs_mul, abs_of_pos hr_pos]
          have hbi : |u_bdry (π_sq q) i - u_star i| ≤ 3 := by
            fin_cases i
            · dsimp [u_star]; rw [hMk0, sub_zero]; linarith
            · dsimp [u_star]; rw [hMk1]; exact abs_le.mpr ⟨by linarith, by linarith⟩
            · dsimp [u_star]; rw [hMk2]; linarith
          nlinarith
        linarith

    have hCont_u0 : ContinuousOn u_0 sqDom := by
      intro q₀ hq₀
      by_cases hr0 : r_sq q₀ = 0
      · have hq0_zero : q₀ = (0, 0) := by
          have h1 : |q₀.1| ≤ 0 := by linarith [le_max_left (|q₀.1|) (|q₀.2|)]
          have h2 : |q₀.2| ≤ 0 := by linarith [le_max_right (|q₀.1|) (|q₀.2|)]
          exact Prod.ext (abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _)))
            (abs_eq_zero.mp (le_antisymm h2 (abs_nonneg _)))
        refine Metric.continuousWithinAt_iff.mpr (fun ε hε => ?_)
        refine ⟨ε / 7, by linarith, fun q hq hdist => ?_⟩
        rw [hq0_zero] at hdist ⊢
        have hr_dist : r_sq q = dist q (0, 0) := by dsimp [r_sq]; simp [Prod.dist_eq]
        have hr_lt : r_sq q < ε / 7 := by rwa [hr_dist]
        have hu00 : u_0 (0, 0) = u_star := by
          dsimp [u_0]; rw [if_pos (by dsimp [r_sq]; norm_num)]
        rw [hu00, dist_eq_norm]
        linarith [hu0_dist_star q hq]
      · have hr_pos : 0 < r_sq q₀ := lt_of_le_of_ne (hrsq_nonneg q₀) (Ne.symm hr0)
        let V_nz : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < r_sq q}
        have hCont_rsq : Continuous r_sq := continuous_fst.abs.max continuous_snd.abs
        have hOpen_Vnz : IsOpen V_nz := isOpen_lt continuous_const hCont_rsq
        let g_cone : ℝ × ℝ → R3 := fun q => (1 - r_sq q) • u_star + (r_sq q) • u_bdry (π_sq q)
        have hCont_π : ContinuousOn π_sq V_nz :=
          (continuousOn_fst.div hCont_rsq.continuousOn (fun _ h => ne_of_gt h)).prodMk
            (continuousOn_snd.div hCont_rsq.continuousOn (fun _ h => ne_of_gt h))
        have hCont_ub_π : ContinuousOn (fun q => u_bdry (π_sq q)) V_nz :=
          hCont_ubdry.comp hCont_π (fun _ h => hπ_bdry h)
        have hCont_gcone : ContinuousOn g_cone V_nz :=
          ((continuous_const.sub hCont_rsq).continuousOn.smul continuousOn_const).add
            (hCont_rsq.continuousOn.smul hCont_ub_π)
        have hEq_nz : Set.EqOn u_0 g_cone V_nz := by
          intro q hq; dsimp [u_0]; rw [if_neg (ne_of_gt hq)]
        have hCont_u0_nz : ContinuousOn u_0 V_nz := hCont_gcone.congr hEq_nz
        exact (hCont_u0_nz.continuousWithinAt hr_pos).mono_of_mem_nhdsWithin
          (nhdsWithin_le_nhds (hOpen_Vnz.mem_nhds hr_pos))

    have hCont_f0 : ContinuousOn f_0 sqDom := hCont_ht.comp_continuousOn hCont_u0

    have hf0_bdry : ∀ q ∈ sqBdry, u_0 q = u_bdry q ∧ f_0 q = g_bdry q := by
      intro q hq
      have hr1 : r_sq q = 1 := hq.2
      have hπ_id : π_sq q = q := by dsimp [π_sq]; rw [hr1]; ext <;> ring
      have hu0_eq : u_0 q = u_bdry q := by
        dsimp [u_0]; rw [hr1, if_neg one_ne_zero, hπ_id, sub_self, zero_smul, one_smul, zero_add]
      exact ⟨hu0_eq, by dsimp [f_0]; rw [hu0_eq, hubdry_right q hq]⟩

    have hu0_bounds : ∀ q ∈ sqDom,
        |u_0 q 0| ≤ c₁ ∧
        (|q.1| < 1 → |u_0 q 0| < c₁) ∧
        Rm - 1 / 4 ≤ u_0 q 1 ∧ u_0 q 1 ≤ Rm + 17 / 4 ∧
        |u_0 q 2 - cj| ≤ 1 / 4 ∧
        M_yz (u_0 q) = u_0 q 1 := by
      intro q hq
      have hr_le1 : r_sq q ≤ 1 := max_le (abs_le.mpr hq.1) (abs_le.mpr hq.2)
      have hMain : |u_0 q 0| ≤ c₁ ∧ (|q.1| < 1 → |u_0 q 0| < c₁) ∧
          Rm - 1 / 4 ≤ u_0 q 1 ∧ u_0 q 1 ≤ Rm + 17 / 4 ∧ |u_0 q 2 - cj| ≤ 1 / 4 := by
        by_cases hr0 : r_sq q = 0
        · have hu0_eq : u_0 q = u_star := by dsimp [u_0]; rw [if_pos hr0]
          rw [hu0_eq]
          dsimp [u_star]
          rw [hMk0, hMk1, hMk2, abs_zero, sub_self, abs_zero]
          exact ⟨le_of_lt hc₁_pos, fun _ => hc₁_pos, by linarith, by linarith, by norm_num⟩
        · have hr_pos : 0 < r_sq q := lt_of_le_of_ne (hrsq_nonneg q) (Ne.symm hr0)
          have hp : π_sq q ∈ sqBdry := hπ_bdry hr_pos
          obtain ⟨hb0, hb0_lt, hb1_lo, hb1_hi, hb2⟩ := hubdry_props (π_sq q) hp
          have hu0_c0 : u_0 q 0 = r_sq q * u_bdry (π_sq q) 0 := by
            dsimp [u_0, u_star]; rw [if_neg hr0]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk0]; ring
          have hu0_c1 : u_0 q 1 = (1 - r_sq q) * (Rm + 2) + r_sq q * u_bdry (π_sq q) 1 := by
            dsimp [u_0, u_star]; rw [if_neg hr0]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk1]
          have hu0_c2 : u_0 q 2 - cj = r_sq q * (u_bdry (π_sq q) 2 - cj) := by
            dsimp [u_0, u_star]; rw [if_neg hr0]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk2]; ring
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [hu0_c0, abs_mul, abs_of_pos hr_pos]; nlinarith
          · intro hq1_lt
            rw [hu0_c0, abs_mul, abs_of_pos hr_pos]
            rcases lt_or_eq_of_le hr_le1 with hr_lt1 | hr_eq1
            · nlinarith
            · have hp1_lt : |(π_sq q).1| < 1 := by
                dsimp [π_sq]; rw [hr_eq1, div_one]; exact hq1_lt
              have := hb0_lt hp1_lt
              nlinarith
          · rw [hu0_c1]; nlinarith
          · rw [hu0_c1]; nlinarith
          · rw [hu0_c2, abs_mul, abs_of_pos hr_pos]; nlinarith
      refine ⟨hMain.1, hMain.2.1, hMain.2.2.1, hMain.2.2.2.1, hMain.2.2.2.2, ?_⟩
      dsimp [M_yz]
      have h1_pos : 0 < u_0 q 1 := by linarith [hMain.2.2.1]
      have h2_abs : |u_0 q 2| ≤ Rm - 7 / 4 := by
        rcases abs_le.mp hcj with ⟨_, _⟩
        rcases abs_le.mp hMain.2.2.2.2 with ⟨_, _⟩
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_of_pos h1_pos]
      exact max_eq_left (by linarith [hMain.2.2.1])

    have hf0_not_cap : ∀ q ∈ sqDom,
        f_0 q ∉ h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1|) (|x 2|) < Rm} := by
      rintro q hq ⟨x, ⟨hx0, hxr⟩, hEq⟩
      have hu_eq : u_0 q = x := hInj_ht hEq.symm
      rw [← hu_eq] at hx0 hxr
      have hq1_le : |q.1| ≤ 1 := abs_le.mpr hq.1
      rcases lt_or_eq_of_le hq1_le with hq1_lt | hq1_eq
      · linarith [(hu0_bounds q hq).2.1 hq1_lt]
      · have hr1 : r_sq q = 1 :=
          le_antisymm (max_le hq1_le (abs_le.mpr hq.2)) (by rw [← hq1_eq]; exact le_max_left _ _)
        have hq_bdry : q ∈ sqBdry := ⟨hq, hr1⟩
        obtain ⟨y₁, ⟨hy₁_lo, _⟩, _, _, _, hg_eq⟩ := hg_vert q hq_bdry hq1_eq
        have hub_eq : u_0 q = BraidClosure.mkR3 (q.1 * c₁) y₁ cj := by
          rw [(hf0_bdry q hq_bdry).1]
          dsimp [u_bdry]; rw [hg_eq, hLeft_ht]
        have h1_ge : Rm ≤ max (|u_0 q 1|) (|u_0 q 2|) := by
          rw [hub_eq, hMk1]
          exact le_trans hy₁_lo (le_trans (le_abs_self _) (le_max_left _ _))
        linarith

    
    let f0_sub : ↥sqDom → R3 := sqDom.domRestrict f_0
    let u0_sub : ↥sqDom → R3 := sqDom.domRestrict u_0
    have hCont_f0_sub : Continuous f0_sub := hCont_f0.domRestrict
    have hCont_u0_sub : Continuous u0_sub := hCont_u0.domRestrict

    let U_in : Set ↥sqDom := {q_hat | f0_sub q_hat ∈ interior B_m}
    let U_out : Set ↥sqDom := {q_hat | f0_sub q_hat ∉ B_m1}
    let F_in : Set ↥sqDom := closure U_in
    let F_out : Set ↥sqDom := closure U_out
    let S_in : Set ↥sqDom := F_in \ U_in
    let S_out : Set ↥sqDom := F_out \ U_out

    have hOpen_Uin : IsOpen U_in := isOpen_interior.preimage hCont_f0_sub
    have hOpen_Uout : IsOpen U_out := hc1_m1.isClosed.isOpen_compl.preimage hCont_f0_sub
    have hClosed_Fin : IsClosed F_in := isClosed_closure
    have hClosed_Fout : IsClosed F_out := isClosed_closure
    have hClosed_Sin : IsClosed S_in := by
      rw [show S_in = F_in ∩ U_inᶜ from Set.diff_eq F_in U_in]
      exact hClosed_Fin.inter hOpen_Uin.isClosed_compl
    have hClosed_Sout : IsClosed S_out := by
      rw [show S_out = F_out ∩ U_outᶜ from Set.diff_eq F_out U_out]
      exact hClosed_Fout.inter hOpen_Uout.isClosed_compl

    have hFin_u1 : ∀ q_hat ∈ F_in, u_0 q_hat.1 1 ≤ Rm + 1 / 4 := by
      have hSub : F_in ⊆ {q_hat : ↥sqDom | u0_sub q_hat 1 ≤ Rm + 1 / 4} := by
        refine closure_minimal ?_ (isClosed_le ((hCont_coord 1).comp hCont_u0_sub) continuous_const)
        intro q_hat hq_in
        obtain ⟨u, ⟨_, hur⟩, hu_eq⟩ := hc4_m (interior_subset hq_in)
        have hu_u0 : u = u_0 q_hat.1 := hInj_ht hu_eq
        rw [hu_u0] at hur
        exact le_trans (le_trans (le_abs_self _) (le_max_left _ _)) hur
      exact fun q_hat hq => hSub hq

    have hFout_u1 : ∀ q_hat ∈ F_out, Rm + 63 / 16 ≤ u_0 q_hat.1 1 := by
      have hSub : F_out ⊆ {q_hat : ↥sqDom | Rm + 63 / 16 ≤ u0_sub q_hat 1} := by
        refine closure_minimal ?_ (isClosed_le continuous_const ((hCont_coord 1).comp hCont_u0_sub))
        intro q_hat hq_out
        by_contra hlt
        change ¬ (Rm + 63 / 16 ≤ u_0 q_hat.1 1) at hlt
        rw [not_le] at hlt
        have hb := hu0_bounds q_hat.1 q_hat.2
        have hCore : u_0 q_hat.1 ∈ oneHandleCoreDom c₁ ((4 * ((m + 1 : ℕ) : ℝ)) - 1 / 16) := by
          refine ⟨hb.1, ?_⟩
          rw [show max (|u_0 q_hat.1 1|) (|u_0 q_hat.1 2|) = M_yz (u_0 q_hat.1) from rfl,
            hb.2.2.2.2.2, hRm1_eq]
          linarith
        exact hq_out (hc3_m1 ⟨u_0 q_hat.1, hCore, rfl⟩)
      exact fun q_hat hq => hSub hq

    have hDisj_Fin_Fout : Disjoint F_in F_out := by
      rw [Set.disjoint_left]
      intro q_hat h1 h2
      linarith [hFin_u1 q_hat h1, hFout_u1 q_hat h2]

    
    let V_vert : Set ↥sqDom :=
      {q_hat | |q_hat.1.2| < |q_hat.1.1| ∧ 1 - δ_x / c₁ < |q_hat.1.1|}
    have hOpen_Vvert : IsOpen V_vert :=
      (isOpen_lt (continuous_snd.comp continuous_subtype_val).abs
        (continuous_fst.comp continuous_subtype_val).abs).inter
        (isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val).abs)

    have hVvert_shell : ∀ q_hat ∈ V_vert, f_0 q_hat.1 ∈ B_m1 ∧ f_0 q_hat.1 ∉ B_m := by
      rintro q_hat ⟨hq2_lt, hq1_gt⟩
      have hδc_lt1 : δ_x / c₁ < 1 := (div_lt_one hc₁_pos).mpr (by linarith)
      have hr_eq : r_sq q_hat.1 = |q_hat.1.1| := max_eq_left (le_of_lt hq2_lt)
      have hr_pos : 0 < r_sq q_hat.1 := by rw [hr_eq]; linarith
      have hr_le1 : r_sq q_hat.1 ≤ 1 := by rw [hr_eq]; exact abs_le.mpr q_hat.2.1
      let p := π_sq q_hat.1
      have hp : p ∈ sqBdry := hπ_bdry hr_pos
      have hp1 : |p.1| = 1 := by
        dsimp [p, π_sq]; rw [abs_div, abs_of_pos hr_pos, hr_eq, div_self (ne_of_gt (by linarith))]
      have hp2_lt : |p.2| < 1 := by
        dsimp [p, π_sq]; rw [abs_div, abs_of_pos hr_pos, hr_eq]
        exact (div_lt_one (by linarith)).mpr hq2_lt
      obtain ⟨y₁, _, hy₁_oo_imp, _, _, hg_eq⟩ := hg_vert p hp hp1
      obtain ⟨hy₁_gt, hy₁_lt⟩ := hy₁_oo_imp hp2_lt
      have hub_p : u_bdry p = BraidClosure.mkR3 (p.1 * c₁) y₁ cj := by
        dsimp [u_bdry]; rw [hg_eq, hLeft_ht]
      have hub_π : u_bdry (π_sq q_hat.1) = BraidClosure.mkR3 (p.1 * c₁) y₁ cj := hub_p
      have hu0_0_abs : |u_0 q_hat.1 0| = r_sq q_hat.1 * c₁ := by
        have hu0_0 : u_0 q_hat.1 0 = r_sq q_hat.1 * (p.1 * c₁) := by
          dsimp [u_0, u_star]; rw [if_neg (ne_of_gt hr_pos)]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk0, hub_π]; ring
        rw [hu0_0, abs_mul, abs_mul, abs_of_pos hr_pos, hp1, one_mul, abs_of_pos hc₁_pos]
      have hc_col_lo : c₁ - δ_x ≤ |u_0 q_hat.1 0| := by
        rw [hu0_0_abs, hr_eq]
        have hmul := mul_lt_mul_of_pos_right hq1_gt hc₁_pos
        have hsub : (1 - δ_x / c₁) * c₁ = c₁ - δ_x := by field_simp [ne_of_gt hc₁_pos]
        linarith
      have hc_col_hi : |u_0 q_hat.1 0| ≤ c₁ := (hu0_bounds q_hat.1 q_hat.2).1
      have hu0_1 : u_0 q_hat.1 1 = (1 - r_sq q_hat.1) * (Rm + 2) + r_sq q_hat.1 * y₁ := by
        dsimp [u_0, u_star]; rw [if_neg (ne_of_gt hr_pos)]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk1, hub_π]
      have hu1_gt : Rm < u_0 q_hat.1 1 := by rw [hu0_1]; nlinarith
      have hu1_lt : u_0 q_hat.1 1 < Rm + 4 := by rw [hu0_1]; nlinarith
      have hMyz_eq : max (|u_0 q_hat.1 1|) (|u_0 q_hat.1 2|) = u_0 q_hat.1 1 :=
        (hu0_bounds q_hat.1 q_hat.2).2.2.2.2.2
      constructor
      · exact (hc7_m1 (u_0 q_hat.1) hc_col_lo hc_col_hi).mpr
          (by rw [hMyz_eq, hRm1_eq]; linarith)
      · intro hBm
        have hle := (hc7_m (u_0 q_hat.1) hc_col_lo hc_col_hi).mp hBm
        rw [hMyz_eq] at hle; linarith

    have hDisj_Fin_V : Disjoint F_in V_vert := by
      refine Disjoint.closure_left ?_ hOpen_Vvert
      rw [Set.disjoint_left]
      intro q_hat hq_in hq_v
      exact (hVvert_shell q_hat hq_v).2 (interior_subset hq_in)

    have hDisj_Fout_V : Disjoint F_out V_vert := by
      refine Disjoint.closure_left ?_ hOpen_Vvert
      rw [Set.disjoint_left]
      intro q_hat hq_out hq_v
      exact hq_out (hVvert_shell q_hat hq_v).1

    
    have hSin_props : ∀ q_hat ∈ S_in,
        f0_sub q_hat ∈ α_m '' C_ann_m ∧
        let x := α_m_inv (f0_sub q_hat)
        α_m x = f0_sub q_hat ∧
        x 0 ∈ Set.Icc (-c₁) c₁ ∧
        x 1 = Rm ∧
        x 2 ∈ Set.Icc (cj - 1 / 2) (cj + 1 / 2) := by
      intro q_hat ⟨hq_Fin, hq_not_Uin⟩
      have hSub_Fin_Bm : F_in ⊆ {p : ↥sqDom | f0_sub p ∈ B_m} := by
        refine closure_minimal ?_ (hc1_m.isClosed.preimage hCont_f0_sub)
        intro p hp
        exact interior_subset (s := B_m) hp
      have hf_bdry : f_0 q_hat.1 ∈ B_m \ interior B_m := ⟨hSub_Fin_Bm hq_Fin, hq_not_Uin⟩
      have hf_ann_img : f_0 q_hat.1 ∈ α_m '' {x : R3 | |x 0| ≤ c₁ ∧ max (|x 1|) (|x 2|) = Rm} := by
        have hq1_le : |q_hat.1.1| ≤ 1 := abs_le.mpr q_hat.2.1
        rcases lt_or_eq_of_le hq1_le with hq1_lt | hq1_eq
        · rw [hc17_m] at hf_bdry
          rcases hf_bdry with h_left | ⟨w, ⟨hw0, _⟩, hw_eq⟩
          · exact h_left
          · exfalso
            have hw_u0 : w = u_0 q_hat.1 := hInj_ht hw_eq
            rw [hw_u0] at hw0
            change |u_0 q_hat.1 0| = c₁ at hw0
            linarith [(hu0_bounds q_hat.1 q_hat.2).2.1 hq1_lt]
        · have hnot_V : q_hat ∉ V_vert := Set.disjoint_left.mp hDisj_Fin_V hq_Fin
          have h1_gt : 1 - δ_x / c₁ < |q_hat.1.1| := by
            rw [hq1_eq]
            have : 0 < δ_x / c₁ := div_pos hδx_pos hc₁_pos
            linarith
          have hq2_ge1 : 1 ≤ |q_hat.1.2| := by
            by_contra hlt; rw [not_le] at hlt; rw [← hq1_eq] at hlt; exact hnot_V ⟨hlt, h1_gt⟩
          have hq2_abs : |q_hat.1.2| = 1 := le_antisymm (abs_le.mpr q_hat.2.2) hq2_ge1
          have hq_sqB : q_hat.1 ∈ sqBdry := ⟨q_hat.2, by rw [hq1_eq, hq2_abs, max_self]⟩
          rcases eq_or_eq_neg_of_abs_eq hq2_abs with hq2_1 | hq2_m1
          · exfalso
            obtain ⟨y₁, _, _, _, hy₁_1, hg_eq⟩ := hg_vert q_hat.1 hq_sqB hq1_eq
            have hu1_eq : u_0 q_hat.1 1 = Rm + 4 := by
              rw [(hf0_bdry q_hat.1 hq_sqB).1]
              dsimp [u_bdry]; rw [hg_eq, hLeft_ht, hMk1, hy₁_1 hq2_1]
            linarith [hFin_u1 q_hat hq_Fin]
          · obtain ⟨x₀, ⟨hx₀_lo, hx₀_hi⟩, _, hg_eq⟩ := hg_bot q_hat.1 hq_sqB hq2_m1
            rw [(hf0_bdry q_hat.1 hq_sqB).2, hg_eq]
            refine ⟨BraidClosure.mkR3 x₀ Rm cj, ⟨?_, ?_⟩, rfl⟩
            · rw [hMk0]; exact abs_le.mpr ⟨hx₀_lo, hx₀_hi⟩
            · rw [hMk1, hMk2, abs_of_pos hRm_pos]; exact max_eq_left (by linarith)
      rcases hf_ann_img with ⟨x_src, ⟨hx0_src, hxM_src⟩, hx_eq⟩
      have hx_src_Cann : x_src ∈ C_ann_m := ⟨by linarith, by linarith, by linarith⟩
      let x := α_m_inv (f0_sub q_hat)
      have hx_is_src : x = x_src := by
        dsimp [x, f0_sub, Set.domRestrict]; rw [← hx_eq]
        exact hc9_m.2.2.2.2.1 x_src hx_src_Cann
      have hαx : α_m x = f_0 q_hat.1 := by rw [hx_is_src]; exact hx_eq
      have hht_x : h_tilde_inv (α_m x) = u_0 q_hat.1 := by
        rw [hαx]; dsimp [f_0]; rw [hLeft_ht]
      have hd := hc18_m x (by rwa [hx_is_src])
      rw [hht_x] at hd
      have hb := hu0_bounds q_hat.1 q_hat.2
      have hx2_cj : |x 2 - cj| ≤ 1 / 2 := by
        rcases abs_le.mp hd.2.2 with ⟨_, _⟩
        rcases abs_le.mp hb.2.2.2.2.1 with ⟨_, _⟩
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hx1_pos : 0 < x 1 := by
        rcases abs_le.mp hd.2.1 with ⟨_, _⟩
        linarith [hb.2.2.1]
      have hx2_lt_Rm : |x 2| < Rm := by
        rcases abs_le.mp hcj with ⟨_, _⟩
        rcases abs_le.mp hx2_cj with ⟨_, _⟩
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have hx1_eq_Rm : x 1 = Rm := by
        have hxM : max (|x 1|) (|x 2|) = Rm := by rwa [hx_is_src]
        have habs1 : |x 1| = Rm := by
          rcases max_choice (|x 1|) (|x 2|) with hm1 | hm2
          · rwa [hm1] at hxM
          · exfalso; rw [hm2] at hxM; linarith
        linarith [abs_of_pos hx1_pos]
      have hx0_abs : |x 0| ≤ c₁ := by rwa [hx_is_src]
      exact ⟨⟨x_src, hx_src_Cann, hx_eq⟩, hαx, abs_le.mp hx0_abs, hx1_eq_Rm,
        ⟨by linarith [(abs_le.mp hx2_cj).1], by linarith [(abs_le.mp hx2_cj).2]⟩⟩

    have hSout_props : ∀ q_hat ∈ S_out,
        f0_sub q_hat ∈ α_m1 '' C_ann_m1 ∧
        let x := α_m1_inv (f0_sub q_hat)
        α_m1 x = f0_sub q_hat ∧
        x 0 ∈ Set.Icc (-c₁) c₁ ∧
        x 1 = Rm + 4 ∧
        x 2 ∈ Set.Icc (cj - 1 / 2) (cj + 1 / 2) := by
      intro q_hat ⟨hq_Fout, hq_not_Uout⟩
      have hf_in_Bm1 : f_0 q_hat.1 ∈ B_m1 := Classical.not_not.mp hq_not_Uout
      have hf_not_int : f_0 q_hat.1 ∉ interior B_m1 := by
        have hOpen_int1 : IsOpen {p : ↥sqDom | f0_sub p ∈ interior B_m1} :=
          isOpen_interior.preimage hCont_f0_sub
        have hDisj_int1 : Disjoint F_out {p : ↥sqDom | f0_sub p ∈ interior B_m1} := by
          refine Disjoint.closure_left ?_ hOpen_int1
          rw [Set.disjoint_left]
          intro p hp_out hp_int
          exact hp_out (interior_subset hp_int)
        exact Set.disjoint_left.mp hDisj_int1 hq_Fout
      have hf_bdry : f_0 q_hat.1 ∈ B_m1 \ interior B_m1 := ⟨hf_in_Bm1, hf_not_int⟩
      have hf_ann_img : f_0 q_hat.1 ∈
          α_m1 '' {x : R3 | |x 0| ≤ c₁ ∧ max (|x 1|) (|x 2|) = Rm + 4} := by
        have hq1_le : |q_hat.1.1| ≤ 1 := abs_le.mpr q_hat.2.1
        rcases lt_or_eq_of_le hq1_le with hq1_lt | hq1_eq
        · rw [hc17_m1, hRm1_eq] at hf_bdry
          rcases hf_bdry with h_left | ⟨w, ⟨hw0, _⟩, hw_eq⟩
          · exact h_left
          · exfalso
            have hw_u0 : w = u_0 q_hat.1 := hInj_ht hw_eq
            rw [hw_u0] at hw0
            change |u_0 q_hat.1 0| = c₁ at hw0
            linarith [(hu0_bounds q_hat.1 q_hat.2).2.1 hq1_lt]
        · have hnot_V : q_hat ∉ V_vert := Set.disjoint_left.mp hDisj_Fout_V hq_Fout
          have h1_gt : 1 - δ_x / c₁ < |q_hat.1.1| := by
            rw [hq1_eq]
            have : 0 < δ_x / c₁ := div_pos hδx_pos hc₁_pos
            linarith
          have hq2_ge1 : 1 ≤ |q_hat.1.2| := by
            by_contra hlt; rw [not_le] at hlt; rw [← hq1_eq] at hlt; exact hnot_V ⟨hlt, h1_gt⟩
          have hq2_abs : |q_hat.1.2| = 1 := le_antisymm (abs_le.mpr q_hat.2.2) hq2_ge1
          have hq_sqB : q_hat.1 ∈ sqBdry := ⟨q_hat.2, by rw [hq1_eq, hq2_abs, max_self]⟩
          rcases eq_or_eq_neg_of_abs_eq hq2_abs with hq2_1 | hq2_m1
          · obtain ⟨x₀, ⟨hx₀_lo, hx₀_hi⟩, _, hg_eq⟩ := hg_top q_hat.1 hq_sqB hq2_1
            rw [(hf0_bdry q_hat.1 hq_sqB).2, hg_eq]
            refine ⟨BraidClosure.mkR3 x₀ (Rm + 4) cj, ⟨?_, ?_⟩, rfl⟩
            · rw [hMk0]; exact abs_le.mpr ⟨hx₀_lo, hx₀_hi⟩
            · rw [hMk1, hMk2, abs_of_pos (by linarith)]; exact max_eq_left (by linarith)
          · exfalso
            obtain ⟨y₁, _, _, hy₁_m1, _, hg_eq⟩ := hg_vert q_hat.1 hq_sqB hq1_eq
            have hu1_eq : u_0 q_hat.1 1 = Rm := by
              rw [(hf0_bdry q_hat.1 hq_sqB).1]
              dsimp [u_bdry]; rw [hg_eq, hLeft_ht, hMk1, hy₁_m1 hq2_m1]
            linarith [hFout_u1 q_hat hq_Fout]
      rcases hf_ann_img with ⟨x_src, ⟨hx0_src, hxM_src⟩, hx_eq⟩
      have hx_src_Cann : x_src ∈ C_ann_m1 :=
        ⟨by linarith, by rw [hRm1_eq, hxM_src]; linarith, by rw [hRm1_eq, hxM_src]; linarith⟩
      let x := α_m1_inv (f0_sub q_hat)
      have hx_is_src : x = x_src := by
        dsimp [x, f0_sub, Set.domRestrict]; rw [← hx_eq]
        exact hc9_m1.2.2.2.2.1 x_src hx_src_Cann
      have hαx : α_m1 x = f_0 q_hat.1 := by rw [hx_is_src]; exact hx_eq
      have hht_x : h_tilde_inv (α_m1 x) = u_0 q_hat.1 := by
        rw [hαx]; dsimp [f_0]; rw [hLeft_ht]
      have hd := hc18_m1 x (by rwa [hx_is_src])
      rw [hht_x] at hd
      have hb := hu0_bounds q_hat.1 q_hat.2
      have hx2_cj : |x 2 - cj| ≤ 1 / 2 := by
        rcases abs_le.mp hd.2.2 with ⟨_, _⟩
        rcases abs_le.mp hb.2.2.2.2.1 with ⟨_, _⟩
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hx1_pos : 0 < x 1 := by
        rcases abs_le.mp hd.2.1 with ⟨_, _⟩
        linarith [hb.2.2.1]
      have hx2_lt : |x 2| < Rm + 4 := by
        rcases abs_le.mp hcj with ⟨_, _⟩
        rcases abs_le.mp hx2_cj with ⟨_, _⟩
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have hx1_eq : x 1 = Rm + 4 := by
        have hxM : max (|x 1|) (|x 2|) = Rm + 4 := by rwa [hx_is_src]
        have habs1 : |x 1| = Rm + 4 := by
          rcases max_choice (|x 1|) (|x 2|) with hm1 | hm2
          · rwa [hm1] at hxM
          · exfalso; rw [hm2] at hxM; linarith
        linarith [abs_of_pos hx1_pos]
      have hx0_abs : |x 0| ≤ c₁ := by rwa [hx_is_src]
      exact ⟨⟨x_src, hx_src_Cann, hx_eq⟩, hαx, abs_le.mp hx0_abs, hx1_eq,
        ⟨by linarith [(abs_le.mp hx2_cj).1], by linarith [(abs_le.mp hx2_cj).2]⟩⟩

    
    have hTietze : ∀ (S : Set ↥sqDom), IsClosed S →
        ∀ (φ : ↥sqDom → ℝ), ContinuousOn φ S →
        ∀ (a b : ℝ), a ≤ b → (∀ x ∈ S, φ x ∈ Set.Icc a b) →
        ∃ ξ : C(↥sqDom, ℝ), (∀ y : ↥sqDom, ξ y ∈ Set.Icc a b) ∧ (∀ x ∈ S, ξ x = φ x) := by
      intro S hCl φ hContφ a b hab hMem
      let f_map : C(↥S, ℝ) := ⟨S.domRestrict φ, hContφ.domRestrict⟩
      obtain ⟨ξ, hξ_mem, hξ_ext⟩ :=
        ContinuousMap.exists_extension_forall_mem_of_isClosedEmbedding f_map
          (t := Set.Icc a b)
          (fun x => hMem x.1 x.2)
          ⟨a, Set.left_mem_Icc.mpr hab⟩
          hCl.isClosedEmbedding_subtypeVal
      exact ⟨ξ, hξ_mem, fun x hx => congrFun hξ_ext ⟨x, hx⟩⟩

    have hCont_αminv_Sin : ContinuousOn (fun q_hat : ↥sqDom => α_m_inv (f0_sub q_hat)) S_in :=
      hc9_m.2.1.1.comp hCont_f0_sub.continuousOn (fun q_hat hq => (hSin_props q_hat hq).1)

    have hCont_αm1inv_Sout : ContinuousOn (fun q_hat : ↥sqDom => α_m1_inv (f0_sub q_hat)) S_out :=
      hc9_m1.2.1.1.comp hCont_f0_sub.continuousOn (fun q_hat hq => (hSout_props q_hat hq).1)

    obtain ⟨ξ_in0, hξ_in0_mem, hξ_in0_ext⟩ :=
      hTietze S_in hClosed_Sin (fun q_hat => α_m_inv (f0_sub q_hat) 0)
        ((hCont_coord 0).comp_continuousOn hCont_αminv_Sin)
        (-c₁) c₁ (by linarith) (fun q_hat hq => (hSin_props q_hat hq).2.2.1)

    obtain ⟨ξ_in2, hξ_in2_mem, hξ_in2_ext⟩ :=
      hTietze S_in hClosed_Sin (fun q_hat => α_m_inv (f0_sub q_hat) 2)
        ((hCont_coord 2).comp_continuousOn hCont_αminv_Sin)
        (cj - 1 / 2) (cj + 1 / 2) (by linarith) (fun q_hat hq => (hSin_props q_hat hq).2.2.2.2)

    obtain ⟨ξ_out0, hξ_out0_mem, hξ_out0_ext⟩ :=
      hTietze S_out hClosed_Sout (fun q_hat => α_m1_inv (f0_sub q_hat) 0)
        ((hCont_coord 0).comp_continuousOn hCont_αm1inv_Sout)
        (-c₁) c₁ (by linarith) (fun q_hat hq => (hSout_props q_hat hq).2.2.1)

    obtain ⟨ξ_out2, hξ_out2_mem, hξ_out2_ext⟩ :=
      hTietze S_out hClosed_Sout (fun q_hat => α_m1_inv (f0_sub q_hat) 2)
        ((hCont_coord 2).comp_continuousOn hCont_αm1inv_Sout)
        (cj - 1 / 2) (cj + 1 / 2) (by linarith) (fun q_hat hq => (hSout_props q_hat hq).2.2.2.2)

    let ξ_in : ↥sqDom → R3 := fun q_hat => BraidClosure.mkR3 (ξ_in0 q_hat) Rm (ξ_in2 q_hat)
    let ξ_out : ↥sqDom → R3 := fun q_hat => BraidClosure.mkR3 (ξ_out0 q_hat) (Rm + 4) (ξ_out2 q_hat)
    have hCont_ξin : Continuous ξ_in := hCont_mkR3 ξ_in0.continuous continuous_const ξ_in2.continuous
    have hCont_ξout : Continuous ξ_out := hCont_mkR3 ξ_out0.continuous continuous_const ξ_out2.continuous

    have hξin_props : ∀ q_hat : ↥sqDom,
        ξ_in q_hat ∈ C_ann_m ∧ ξ_in q_hat ∈ C_in ∧
        max (|(ξ_in q_hat) 1|) (|(ξ_in q_hat) 2|) = Rm ∧
        α_m (ξ_in q_hat) ∈ W_slice := by
      intro q_hat
      have h0 := abs_le.mpr (hξ_in0_mem q_hat)
      have h2_mem := hξ_in2_mem q_hat
      have h2_abs : |ξ_in2 q_hat| < Rm := by
        rcases abs_le.mp hcj with ⟨_, _⟩
        exact abs_lt.mpr ⟨by linarith [h2_mem.1], by linarith [h2_mem.2]⟩
      have hM : max (|(ξ_in q_hat) 1|) (|(ξ_in q_hat) 2|) = Rm := by
        dsimp [ξ_in]; rw [hMk1, hMk2, abs_of_pos hRm_pos]
        exact max_eq_left (le_of_lt h2_abs)
      have hCann : ξ_in q_hat ∈ C_ann_m :=
        ⟨by dsimp [ξ_in]; rw [hMk0]; linarith, by rw [hM]; linarith, by rw [hM]; linarith⟩
      have hCin : ξ_in q_hat ∈ C_in :=
        ⟨⟨by dsimp [ξ_in]; rw [hMk0]; exact h0, by rw [hM], by rw [hM]; linarith⟩,
          Or.inr (Or.inl (by rw [hM]; linarith))⟩
      have hα_eq_β : α_m (ξ_in q_hat) = β_sh (ξ_in q_hat) :=
        (hs13 (ξ_in q_hat) (hSub_in_sh hCin) hM).symm
      have hPi : Pi_m (α_m (ξ_in q_hat)) = (Rm, ξ_in2 q_hat) := by
        rw [hα_eq_β, hs18 (ξ_in q_hat) hCin]; dsimp [ξ_in]; rw [hMk1, hMk2]
      refine ⟨hCann, hCin, hM, ?_, ?_, ?_, ?_⟩
      · rw [hα_eq_β]; exact hs8 ⟨ξ_in q_hat, hSub_in_sh hCin, rfl⟩
      · rw [hPi]; linarith
      · rw [hPi]; linarith [ht_minus.2, h2_mem.1]
      · rw [hPi]; linarith [ht_plus.1, h2_mem.2]

    have hξout_props : ∀ q_hat : ↥sqDom,
        ξ_out q_hat ∈ C_ann_m1 ∧ ξ_out q_hat ∈ C_in ∧
        max (|(ξ_out q_hat) 1|) (|(ξ_out q_hat) 2|) = Rm + 4 ∧
        α_m1 (ξ_out q_hat) ∈ W_slice := by
      intro q_hat
      have h0 := abs_le.mpr (hξ_out0_mem q_hat)
      have h2_mem := hξ_out2_mem q_hat
      have h2_abs : |ξ_out2 q_hat| < Rm + 4 := by
        rcases abs_le.mp hcj with ⟨_, _⟩
        exact abs_lt.mpr ⟨by linarith [h2_mem.1], by linarith [h2_mem.2]⟩
      have hM : max (|(ξ_out q_hat) 1|) (|(ξ_out q_hat) 2|) = Rm + 4 := by
        dsimp [ξ_out]; rw [hMk1, hMk2, abs_of_pos (by linarith)]
        exact max_eq_left (le_of_lt h2_abs)
      have hCann : ξ_out q_hat ∈ C_ann_m1 :=
        ⟨by dsimp [ξ_out]; rw [hMk0]; linarith,
         by rw [hM, hRm1_eq]; linarith, by rw [hM, hRm1_eq]; linarith⟩
      have hCin : ξ_out q_hat ∈ C_in :=
        ⟨⟨by dsimp [ξ_out]; rw [hMk0]; exact h0, by rw [hM]; linarith, by rw [hM]⟩,
          Or.inr (Or.inr (by rw [hM]; linarith))⟩
      have hα_eq_β : α_m1 (ξ_out q_hat) = β_sh (ξ_out q_hat) :=
        (hs14 (ξ_out q_hat) (hSub_in_sh hCin) hM).symm
      have hPi : Pi_m (α_m1 (ξ_out q_hat)) = (Rm + 4, ξ_out2 q_hat) := by
        rw [hα_eq_β, hs18 (ξ_out q_hat) hCin]; dsimp [ξ_out]; rw [hMk1, hMk2]
      refine ⟨hCann, hCin, hM, ?_, ?_, ?_, ?_⟩
      · rw [hα_eq_β]; exact hs8 ⟨ξ_out q_hat, hSub_in_sh hCin, rfl⟩
      · rw [hPi]; linarith
      · rw [hPi]; linarith [ht_minus.2, h2_mem.1]
      · rw [hPi]; linarith [ht_plus.1, h2_mem.2]

    
    let K_mid : Set ↥sqDom := (U_in ∪ U_out)ᶜ
    have hClosed_Kmid : IsClosed K_mid := (hOpen_Uin.union hOpen_Uout).isClosed_compl
    have hCover_Qsub : (F_in ∪ F_out) ∪ K_mid = Set.univ := by
      ext q_hat
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      by_cases h : q_hat ∈ U_in ∪ U_out
      · left
        rcases h with h1 | h2
        · exact Or.inl (subset_closure h1)
        · exact Or.inr (subset_closure h2)
      · exact Or.inr h

    let f1_sub : ↥sqDom → R3 := fun q_hat =>
      if q_hat ∈ F_in then α_m (ξ_in q_hat)
      else if q_hat ∈ F_out then α_m1 (ξ_out q_hat)
      else f0_sub q_hat

    have hEq_Fin : Set.EqOn f1_sub (fun q_hat => α_m (ξ_in q_hat)) F_in := by
      intro q_hat hq; dsimp [f1_sub]; rw [if_pos hq]

    have hEq_Fout : Set.EqOn f1_sub (fun q_hat => α_m1 (ξ_out q_hat)) F_out := by
      intro q_hat hq
      have hnot_in : q_hat ∉ F_in := Set.disjoint_right.mp hDisj_Fin_Fout hq
      dsimp [f1_sub]; rw [if_neg hnot_in, if_pos hq]

    have hEq_Kmid : Set.EqOn f1_sub f0_sub K_mid := by
      intro q_hat hq_mid
      have hnot_Uin : q_hat ∉ U_in := fun h => hq_mid (Or.inl h)
      have hnot_Uout : q_hat ∉ U_out := fun h => hq_mid (Or.inr h)
      dsimp [f1_sub]
      by_cases h1 : q_hat ∈ F_in
      · rw [if_pos h1]
        have hSin : q_hat ∈ S_in := ⟨h1, hnot_Uin⟩
        obtain ⟨_, hα_inv, _, hx1_Rm, _⟩ := hSin_props q_hat hSin
        have hξ_eq : ξ_in q_hat = α_m_inv (f0_sub q_hat) := by
          ext i; fin_cases i
          · dsimp [ξ_in]; rw [hMk0, hξ_in0_ext q_hat hSin]
          · dsimp [ξ_in]; rw [hMk1, hx1_Rm]
          · dsimp [ξ_in]; rw [hMk2, hξ_in2_ext q_hat hSin]
        rw [hξ_eq, hα_inv]
      · rw [if_neg h1]
        by_cases h2 : q_hat ∈ F_out
        · rw [if_pos h2]
          have hSout : q_hat ∈ S_out := ⟨h2, hnot_Uout⟩
          obtain ⟨_, hα_inv, _, hx1_Rm4, _⟩ := hSout_props q_hat hSout
          have hξ_eq : ξ_out q_hat = α_m1_inv (f0_sub q_hat) := by
            ext i; fin_cases i
            · dsimp [ξ_out]; rw [hMk0, hξ_out0_ext q_hat hSout]
            · dsimp [ξ_out]; rw [hMk1, hx1_Rm4]
            · dsimp [ξ_out]; rw [hMk2, hξ_out2_ext q_hat hSout]
          rw [hξ_eq, hα_inv]
        · rw [if_neg h2]

    have hCont_f1_Fin : ContinuousOn f1_sub F_in :=
      (hc9_m.1.1.comp hCont_ξin.continuousOn (fun q_hat _ => (hξin_props q_hat).1)).congr hEq_Fin
    have hCont_f1_Fout : ContinuousOn f1_sub F_out :=
      (hc9_m1.1.1.comp hCont_ξout.continuousOn (fun q_hat _ => (hξout_props q_hat).1)).congr hEq_Fout
    have hCont_f1_Kmid : ContinuousOn f1_sub K_mid :=
      hCont_f0_sub.continuousOn.congr hEq_Kmid

    have hCont_f1_sub : Continuous f1_sub := by
      rw [← continuousOn_univ, ← hCover_Qsub]
      exact (hCont_f1_Fin.union_of_isClosed hCont_f1_Fout hClosed_Fin hClosed_Fout).union_of_isClosed
        hCont_f1_Kmid (hClosed_Fin.union hClosed_Fout) hClosed_Kmid

    have hf1_sub_Wslice : ∀ q_hat : ↥sqDom, f1_sub q_hat ∈ W_slice := by
      intro q_hat
      by_cases h1 : q_hat ∈ F_in
      · rw [hEq_Fin h1]; exact (hξin_props q_hat).2.2.2
      · by_cases h2 : q_hat ∈ F_out
        · rw [hEq_Fout h2]; exact (hξout_props q_hat).2.2.2
        · have hmid : q_hat ∈ K_mid := by
            rintro (hu1 | hu2)
            · exact h1 (subset_closure hu1)
            · exact h2 (subset_closure hu2)
          rw [hEq_Kmid hmid]
          have hf_Bm1 : f_0 q_hat.1 ∈ B_m1 :=
            Classical.not_not.mp (fun hout => hmid (Or.inr hout))
          have hf_not_intBm : f_0 q_hat.1 ∉ interior B_m :=
            fun hin => hmid (Or.inl hin)
          have hf_Wm : f_0 q_hat.1 ∈ W_m :=
            ⟨hf_Bm1, fun h_or => h_or.elim hf_not_intBm (hf0_not_cap q_hat.1 q_hat.2)⟩
          have hd_Pi := hs19 (f_0 q_hat.1) hf_Wm
          have hht_f0 : h_tilde_inv (f_0 q_hat.1) = u_0 q_hat.1 := by dsimp [f_0]; rw [hLeft_ht]
          rw [hht_f0] at hd_Pi
          have hb := hu0_bounds q_hat.1 q_hat.2
          rcases abs_le.mp hd_Pi.1 with ⟨_, _⟩
          rcases abs_le.mp hd_Pi.2 with ⟨_, _⟩
          rcases abs_le.mp hb.2.2.2.2.1 with ⟨_, _⟩
          change f_0 q_hat.1 ∈ W_slice
          exact ⟨hf_Wm, by linarith [hb.2.2.1], by linarith [ht_minus.2], by linarith [ht_plus.1]⟩

    
    let clampSq : ℝ × ℝ → ↥sqDom := fun q =>
      ⟨(max (-1) (min 1 q.1), max (-1) (min 1 q.2)),
        ⟨⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩,
         ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩⟩
    have hCont_clampSq : Continuous clampSq :=
      ((continuous_const.max (continuous_const.min continuous_fst)).prodMk
        (continuous_const.max (continuous_const.min continuous_snd))).subtype_mk _

    let f_1 : ℝ × ℝ → R3 := fun q => f1_sub (clampSq q)
    have hCont_f1 : Continuous f_1 := hCont_f1_sub.comp hCont_clampSq

    refine ⟨f_1, hCont_f1.continuousOn, fun q _ => hf1_sub_Wslice (clampSq q), ?_⟩
    intro q hq
    have hclamp_id : clampSq q = ⟨q, hq.1⟩ := by
      ext <;> dsimp [clampSq]
      · rw [min_eq_right hq.1.1.2, max_eq_right hq.1.1.1]
      · rw [min_eq_right hq.1.2.2, max_eq_right hq.1.2.1]
    dsimp [f_1]
    rw [hclamp_id]
    have hgb_Wm : g_bdry q ∈ W_m := (hMaps_g hq).1
    have hf0_eq_g : f_0 q = g_bdry q := (hf0_bdry q hq).2
    have hq_mid : (⟨q, hq.1⟩ : ↥sqDom) ∈ K_mid := by
      rintro (hu1 | hu2)
      · change f_0 q ∈ interior B_m at hu1
        rw [hf0_eq_g] at hu1
        exact hgb_Wm.2 (Or.inl hu1)
      · change f_0 q ∉ B_m1 at hu2
        rw [hf0_eq_g] at hu2
        exact hu2 hgb_Wm.1
    rw [hEq_Kmid hq_mid]
    exact hf0_eq_g

  obtain ⟨f_1, hCont_f1, hMaps_f1, hf1_bdry⟩ := hPillar3

  
  
  
  let Φ_conv : ℝ × ℝ → ℝ × ℝ := fun st =>
    let p := sqPerimParam 1 (8 * st.2)
    ((2 - 2 * st.1) * p.1 + (2 * st.1 - 1),
     (2 - 2 * st.1) * p.2 - (2 * st.1 - 1))

  let H_raw : ℝ × ℝ → R3 := fun st =>
    if st.1 ≤ (1 / 2 : ℝ) then H_col st else f_1 (Φ_conv st)

  let H : ℝ × ℝ → R3 := fun st => R_east (H_raw st)

  let D₁ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1
  let D₂ : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hClosed_D₁ : IsClosed D₁ := isClosed_Icc.prod isClosed_Icc
  have hClosed_D₂ : IsClosed D₂ := isClosed_Icc.prod isClosed_Icc
  have hDom_union : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 = D₁ ∪ D₂ := by
    ext ⟨s, t⟩
    simp only [D₁, D₂, Set.mem_prod, Set.mem_Icc, Set.mem_union]
    constructor
    · rintro ⟨⟨hs0, hs1⟩, ht⟩
      rcases le_total s (1 / 2) with hle | hge
      · exact Or.inl ⟨⟨hs0, hle⟩, ht⟩
      · exact Or.inr ⟨⟨hge, hs1⟩, ht⟩
    · rintro (⟨⟨hs0, hs1⟩, ht⟩ | ⟨⟨hs0, hs1⟩, ht⟩) <;>
        exact ⟨⟨by linarith, by linarith⟩, ht⟩

  have hMaps_Φconv : Set.MapsTo Φ_conv D₂ sqDom := by
    rintro ⟨s, t⟩ ⟨⟨hs_lo, hs_hi⟩, ht⟩
    have hp := (hMem_sqBdry t ht).1
    have ha : 0 ≤ 2 - 2 * s := by linarith
    have hb : 0 ≤ 2 * s - 1 := by linarith
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp [Φ_conv]
    · nlinarith [hp.1.1]
    · nlinarith [hp.1.2]
    · nlinarith [hp.2.1]
    · nlinarith [hp.2.2]

  have hCont_Φconv : ContinuousOn Φ_conv D₂ := by
    have hCont_p2 : ContinuousOn (fun st : ℝ × ℝ => sqPerimParam 1 (8 * st.2)) D₂ :=
      hCont_sq.comp continuous_snd.continuousOn (fun _ h => h.2)
    have hCont_a : ContinuousOn (fun st : ℝ × ℝ => 2 - 2 * st.1) D₂ :=
      (continuous_const.sub (continuous_const.mul continuous_fst)).continuousOn
    have hCont_b : ContinuousOn (fun st : ℝ × ℝ => 2 * st.1 - 1) D₂ :=
      ((continuous_const.mul continuous_fst).sub continuous_const).continuousOn
    exact ((hCont_a.mul (continuous_fst.comp_continuousOn hCont_p2)).add hCont_b).prodMk
      ((hCont_a.mul (continuous_snd.comp_continuousOn hCont_p2)).sub hCont_b)

  have hEq_D₁ : Set.EqOn H_raw H_col D₁ := by
    rintro ⟨s, t⟩ ⟨⟨_, hs1⟩, _⟩
    dsimp [H_raw]
    exact if_pos hs1

  have hEq_D₂ : Set.EqOn H_raw (fun st => f_1 (Φ_conv st)) D₂ := by
    rintro ⟨s, t⟩ ⟨⟨hs0, _⟩, ht⟩
    rcases lt_or_eq_of_le hs0 with hlt | rfl
    · have hnot : ¬ (s ≤ (1 / 2 : ℝ)) := by linarith
      dsimp [H_raw]
      exact if_neg hnot
    · dsimp [H_raw]
      rw [if_pos (le_rfl : (1 / 2 : ℝ) ≤ 1 / 2)]
      have hΦ_half : Φ_conv (1 / 2, t) = sqPerimParam 1 (8 * t) := by
        dsimp [Φ_conv]; ext <;> ring
      rw [hΦ_half, hf1_bdry _ (hMem_sqBdry t ht), (hEnd_Hcol t ht).2]

  have hCont_Hraw : ContinuousOn H_raw (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    rw [hDom_union]
    exact (hCont_Hcol.congr hEq_D₁).union_of_isClosed
      ((hCont_f1.comp hCont_Φconv hMaps_Φconv).congr hEq_D₂) hClosed_D₁ hClosed_D₂

  have hMaps_Hraw : Set.MapsTo H_raw (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) W_slice := by
    rw [hDom_union]
    rintro ⟨s, t⟩ (h1 | h2)
    · rw [hEq_D₁ h1]; exact hMaps_Hcol s h1.1 t h1.2
    · rw [hEq_D₂ h2]; exact hMaps_f1 (hMaps_Φconv h2)

  refine ⟨H, hCont_Reast.comp hCont_Hraw hMaps_Hraw, ?_, ?_, ?_⟩
  · intro s hs t ht
    exact hMaps_Reast (hMaps_Hraw ⟨hs, ht⟩)
  · intro t ht
    constructor
    · dsimp [H, H_raw]
      rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2), (hEnd_Hcol t ht).1]
      exact hId_Reast (γ_core t) (hMaps_γ ht)
    · dsimp [H, H_raw]
      rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2))]
      have hΦ1 : Φ_conv (1, t) = (1, -1) := by dsimp [Φ_conv]; ext <;> ring
      have h1m1_bdry : ((1 : ℝ), (-1 : ℝ)) ∈ sqBdry := by
        refine ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_⟩
        dsimp; norm_num
      rw [hΦ1, hf1_bdry (1, -1) h1m1_bdry, hg_corner, hCorner_Reast, hγ_at0]
  · intro s hs_mem
    dsimp [H, H_raw]
    by_cases hs : s ≤ (1 / 2 : ℝ)
    · simp only [hs, ↓reduceIte]
      rw [hLoop_Hcol s ⟨hs_mem.1, hs⟩]
    · simp only [hs, ↓reduceIte]
      dsimp [Φ_conv]
      rw [hSq_at0, hSq_at1]

