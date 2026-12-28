import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part99
import Submission.ConwayDiagram.OneHandle.Part38
import Submission.ConwayDiagram.OneHandle.Part40

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem shell_eight_m_blocks_and_lhex_collar_charts (hLat : pcut_GlobalPALatticeSpec)
    (_hTK : PAOrientedToolkitProp)
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (m : ℕ) (hm : 1 ≤ m) :
    let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
    let δ_x : ℝ := η / 16
    let Rm : ℝ := (4 * m : ℝ)
    let D_m : Set R3 := oneHandleShellDom c₁ Rm (Rm + 4)
    let U_all : Set R3 := ⋃ (s : Fin 4) (j : Fin (2 * m)), spcOpenNarSlabDom c₁ Rm s j
    let D_nar_all : Set R3 := ⋃ (s : Fin 4) (j : Fin (2 * m)), spcNarSlabDom c₁ Rm s j
    let P : Fin 4 → Fin (2 * m) → Set R3 :=
      fun s k => spcBlockChartFwd m c₁ δ_x Rm s k '' closedCube3 1
    let P_bdry : Fin 4 → Fin (2 * m) → Set R3 :=
      fun s k => spcBlockChartFwd m c₁ δ_x Rm s k '' plCubeBdry 1
    (∀ (s : Fin 4) (k : Fin (2 * m)),
      IsPiecewiseAffineMapOn (closedCube3 (9 / 8)) (spcBlockChartFwd m c₁ δ_x Rm s k) ∧
      IsPiecewiseAffineMapOn (closedCube3 (9 / 8) \ openCube3 1) (spcBlockChartFwd m c₁ δ_x Rm s k) ∧
      IsPiecewiseAffineMapOn (P s k) (spcBlockChartInv m c₁ δ_x Rm s k) ∧
      IsClosed (P s k) ∧
      (∀ u ∈ closedCube3 (9 / 8),
        spcBlockChartInv m c₁ δ_x Rm s k (spcBlockChartFwd m c₁ δ_x Rm s k u) = u) ∧
      (∀ x ∈ P s k,
        spcBlockChartInv m c₁ δ_x Rm s k x ∈ closedCube3 1 ∧
        spcBlockChartFwd m c₁ δ_x Rm s k (spcBlockChartInv m c₁ δ_x Rm s k x) = x) ∧
      (∀ u ∈ closedCube3 (9 / 8) \ openCube3 1,
        spcBlockChartFwd m c₁ δ_x Rm s k u ∈ spcExtCollarDom m c₁ δ_x Rm) ∧
      (∀ u ∈ closedCube3 (9 / 8) \ closedCube3 1,
        spcBlockChartFwd m c₁ δ_x Rm s k u ∉ D_m \ U_all)) ∧
    (∀ (s₁ s₂ : Fin 4) (k₁ k₂ : Fin (2 * m)), (s₁, k₁) ≠ (s₂, k₂) →
      Disjoint (P s₁ k₁) (P s₂ k₂)) ∧
    (∀ (s₁ s₂ : Fin 4) (j₁ j₂ : Fin (2 * m)), (s₁, j₁) ≠ (s₂, j₂) →
      Disjoint (spcNarSlabDom c₁ Rm s₁ j₁) (spcNarSlabDom c₁ Rm s₂ j₂)) ∧
    (∀ (s : Fin 4) (k : Fin (2 * m)) (s' : Fin 4) (j' : Fin (2 * m)),
      Disjoint (interior (P s k)) (interior (spcNarSlabDom c₁ Rm s' j')) ∧
      P s k ∩ spcNarSlabDom c₁ Rm s' j' ⊆ P_bdry s k) ∧
    D_m \ U_all = ⋃ (s : Fin 4) (k : Fin (2 * m)), P s k ∧
    D_m = (⋃ (s : Fin 4) (j : Fin (2 * m)), spcNarSlabDom c₁ Rm s j) ∪
          (⋃ (s : Fin 4) (k : Fin (2 * m)), P s k) ∧
    (spcShellOuterBdry c₁ Rm \ U_all) ∪ (D_nar_all \ U_all) =
      ⋃ (s : Fin 4) (k : Fin (2 * m)), P_bdry s k ∧
    (∀ (s : Fin 4) (k : Fin (2 * m)),
      IsCompact (spcBlockEnclDom m c₁ Rm s k) ∧
      spcBlockStarCenter m Rm s k ∈ spcBlockEnclDom m c₁ Rm s k ∧
      (∀ w ∈ spcBlockEnclDom m c₁ Rm s k, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - t) • spcBlockStarCenter m Rm s k + t • w ∈ spcBlockEnclDom m c₁ Rm s k) ∧
      c₁ < |(spcBlockChartFwd m c₁ δ_x Rm s k (BraidClosure.mkR3 (17 / 16) 0 0)) 0| ∧
      |(spcBlockChartFwd m c₁ δ_x Rm s k (BraidClosure.mkR3 1 0 0)) 0| = c₁ ∧
      spcBlockChartFwd m c₁ δ_x Rm s k (BraidClosure.mkR3 1 0 0) ∈ spcBlockEnclDom m c₁ Rm s k ∧
      (∀ (s₂ : Fin 4) (k₂ : Fin (2 * m)), (s, k) ≠ (s₂, k₂) →
        spcBlockChartFwd m c₁ δ_x Rm s₂ k₂ (BraidClosure.mkR3 1 0 0) ∉ spcBlockEnclDom m c₁ Rm s k) ∧
      (∀ x ∈ P_bdry s k,
        (|x 0| = c₁ ∧ x ∈ spcBlockEnclDom m c₁ Rm s k) ∨
        (|x 0| ≤ c₁ ∧ max (|x 1|) (|x 2|) = Rm ∧
          ∀ w : R3, |w 0| ≤ c₁ → |w 1 - x 1| ≤ 1 / 4 → |w 2 - x 2| ≤ 1 / 4 →
            w ∈ spcBlockEnclDom m c₁ Rm s k) ∨
        (|x 0| ≤ c₁ ∧ max (|x 1|) (|x 2|) = Rm + 4 ∧
          ∀ w : R3, |w 0| ≤ c₁ → |w 1 - x 1| ≤ 1 / 4 → |w 2 - x 2| ≤ 1 / 4 →
            w ∈ spcBlockEnclDom m c₁ Rm s k) ∨
        (∃ (s' : Fin 4) (j' : Fin (2 * m)),
          x ∈ spcNarSlabDom c₁ Rm s' j' ∧
          spcSlabEnclDom c₁ Rm s' j' ⊆ spcBlockEnclDom m c₁ Rm s k)) ∧
      (∀ x ∈ P s k, ∀ w ∈ spcBlockEnclDom m c₁ Rm s k, ∀ i : Fin 3, |x i - w i| ≤ 55 / 8)) ∧
    (∀ (s : Fin 4) (j : Fin (2 * m)),
      ∀ x ∈ spcNarSlabDom c₁ Rm s j, ∀ w ∈ spcSlabEnclDom c₁ Rm s j, ∀ i : Fin 3,
        |x i - w i| ≤ 17 / 4) :=
by
  classical
  intro c₁ δ_x Rm D_m U_all D_nar_all P P_bdry
  have hc₁_def : c₁ = 1 - (3 / 4 : ℝ) * η := rfl
  have hδx_def : δ_x = η / 16 := rfl
  have hRm_def : Rm = (4 * m : ℝ) := rfl
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2
  have hc₁_pos : 0 < c₁ := by rw [hc₁_def]; linarith
  have hc₁_gt58 : (5 / 8 : ℝ) < c₁ := by rw [hc₁_def]; linarith
  have hc₁_lt1 : c₁ < 1 := by rw [hc₁_def]; linarith
  have hδx_pos : 0 < δ_x := by rw [hδx_def]; linarith
  have hδx_lt : δ_x < 1 / 32 := by rw [hδx_def]; linarith
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hRm_ge4 : (4 : ℝ) ≤ Rm := by rw [hRm_def]; linarith

  obtain ⟨hGPA_aff, hGPA_smul, hGPA_bin, hGPA_mk⟩ := hLat

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl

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
    intro i
    fin_cases i
    · change IsGlobalPA (fun x : R3 => x 0)
      have h := hGPA_aff (BraidClosure.mkR3 1 0 0) 0
      simpa only [hInnerMk, one_mul, zero_mul, add_zero, zero_add] using h
    · change IsGlobalPA (fun x : R3 => x 1)
      have h := hGPA_aff (BraidClosure.mkR3 0 1 0) 0
      simpa only [hInnerMk, one_mul, zero_mul, add_zero, zero_add] using h
    · change IsGlobalPA (fun x : R3 => x 2)
      have h := hGPA_aff (BraidClosure.mkR3 0 0 1) 0
      simpa only [hInnerMk, one_mul, zero_mul, add_zero, zero_add] using h

  have hGPA_neg : ∀ {f : R3 → ℝ}, IsGlobalPA f → IsGlobalPA (fun x => -f x) := by
    intro f hf
    simpa only [neg_one_mul] using hGPA_smul (-1) f hf

  have hGPA_add : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g → IsGlobalPA (fun x => f x + g x) :=
    fun hf hg => (hGPA_bin _ _ hf hg).1
  have hGPA_sub : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g → IsGlobalPA (fun x => f x - g x) :=
    fun hf hg => (hGPA_bin _ _ hf hg).2.1
  have hGPA_max : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g → IsGlobalPA (fun x => max (f x) (g x)) :=
    fun hf hg => (hGPA_bin _ _ hf hg).2.2.1
  have hGPA_min : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g → IsGlobalPA (fun x => min (f x) (g x)) :=
    fun hf hg => (hGPA_bin _ _ hf hg).2.2.2

  have hGPA_div : ∀ {f : R3 → ℝ} (d : ℝ), IsGlobalPA f → IsGlobalPA (fun x => f x / d) := by
    intro f d hf
    have h := hGPA_smul d⁻¹ f hf
    have hEq : (fun x => d⁻¹ * f x) = (fun x => f x / d) := by funext x; ring
    rwa [hEq] at h

  have hGPA_sScalePos : ∀ (L δ : ℝ) {f : R3 → ℝ},
      IsGlobalPA f → IsGlobalPA (fun x => sScalePos L δ (f x)) := by
    intro L δ f hf
    exact hGPA_add (hGPA_min (hGPA_smul L f hf) (hGPA_const L))
      (hGPA_smul (8 * δ) _ (hGPA_max (hGPA_const 0) (hGPA_sub hf (hGPA_const 1))))

  have hGPA_sScaleCoord : ∀ (L δ : ℝ) {f : R3 → ℝ},
      IsGlobalPA f → IsGlobalPA (fun x => sScaleCoord L δ (f x)) := by
    intro L δ f hf
    exact hGPA_sub (hGPA_sScalePos L δ (hGPA_max (hGPA_const 0) hf))
      (hGPA_sScalePos L δ (hGPA_max (hGPA_const 0) (hGPA_neg hf)))

  have hGPA_sScaleInvPos : ∀ (L δ : ℝ) {f : R3 → ℝ},
      IsGlobalPA f → IsGlobalPA (fun x => sScaleInvPos L δ (f x)) := by
    intro L δ f hf
    exact hGPA_add (hGPA_min (hGPA_div L hf) (hGPA_const 1))
      (hGPA_div (8 * δ) (hGPA_max (hGPA_const 0) (hGPA_sub hf (hGPA_const L))))

  have hGPA_sScaleCoordInv : ∀ (L δ : ℝ) {f : R3 → ℝ},
      IsGlobalPA f → IsGlobalPA (fun x => sScaleCoordInv L δ (f x)) := by
    intro L δ f hf
    exact hGPA_sub (hGPA_sScaleInvPos L δ (hGPA_max (hGPA_const 0) hf))
      (hGPA_sScaleInvPos L δ (hGPA_max (hGPA_const 0) (hGPA_neg hf)))

  have hGPA_lHexRadFwd : ∀ {f : R3 → ℝ},
      IsGlobalPA f → IsGlobalPA (fun x => lHexRadFwd (f x)) := by
    intro f hf
    have hp1 := hGPA_add hf (hGPA_const 1)
    exact hGPA_add
      (hGPA_add (hGPA_min (hGPA_const 0) hp1)
        (hGPA_min (hGPA_const 4) (hGPA_max (hGPA_const 0) (hGPA_smul 2 _ hp1))))
      (hGPA_max (hGPA_const 0) (hGPA_sub hf (hGPA_const 1)))

  have hGPA_lHexRadInv : ∀ {f : R3 → ℝ},
      IsGlobalPA f → IsGlobalPA (fun x => lHexRadInv (f x)) := by
    intro f hf
    exact hGPA_add
      (hGPA_add (hGPA_min (hGPA_const (-1)) (hGPA_sub hf (hGPA_const 1)))
        (hGPA_min (hGPA_const 2) (hGPA_max (hGPA_const 0) (hGPA_div 2 hf))))
      (hGPA_max (hGPA_const 0) (hGPA_sub hf (hGPA_const 4)))

  have hGPA_lHexPsiFwd : ∀ {g s : R3 → ℝ},
      IsGlobalPA g → IsGlobalPA s → IsGlobalPA (fun x => lHexPsiFwd (g x) (s x)) := by
    intro g s hg hs
    exact hGPA_add
      (hGPA_min (hGPA_const 0) (hGPA_smul (-(1 / 4 : ℝ)) _ (hGPA_sub hs (hGPA_const 1))))
      (hGPA_max (hGPA_const 0)
        (hGPA_max (hGPA_sub (hGPA_const 1) hs) (hGPA_sub hg (hGPA_smul 7 _ hs))))

  have hGPA_lHexPsiInv : ∀ {g ψ : R3 → ℝ},
      IsGlobalPA g → IsGlobalPA ψ → IsGlobalPA (fun x => lHexPsiInv (g x) (ψ x)) := by
    intro g ψ hg hψ
    exact hGPA_max (hGPA_sub (hGPA_const 1) (hGPA_smul 4 _ hψ))
      (hGPA_max (hGPA_sub (hGPA_const 1) hψ) (hGPA_div 7 (hGPA_sub hg hψ)))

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
    have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const

  have hCompactCube : ∀ B : ℝ, 0 ≤ B → IsCompact (closedCube3 B) := by
    intro B hB
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * B))
      (hClosedCube B) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hNorm_le_two_sup x B hB hx

  have hBoxCellSet : ∀ a b : R3, polyCellSet (boxPolyCell a b) = closedBox3 a b := by
    intro a b
    ext x
    simp only [polyCellSet, boxPolyCell, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, closedBox3, Set.mem_setOf_eq, hInnerMk]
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
      simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_append, hP₁.2.2, hP₂.2.2]
      constructor
      · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
        · exact ⟨H, Or.inl hH, hx⟩
        · exact ⟨H, Or.inr hH, hx⟩
      · rintro ⟨H, hH | hH, hx⟩
        · exact Or.inl ⟨H, hH, hx⟩
        · exact Or.inr ⟨H, hH, hx⟩

  have hPart_Cube98 : IsPolyCellPartition (closedCube3 (9 / 8))
      [boxPolyCell (BraidClosure.mkR3 (-(9 / 8)) (-(9 / 8)) (-(9 / 8)))
                   (BraidClosure.mkR3 (9 / 8) (9 / 8) (9 / 8))] := by
    have hEq : closedCube3 (9 / 8) =
        closedBox3 (BraidClosure.mkR3 (-(9 / 8)) (-(9 / 8)) (-(9 / 8)))
                   (BraidClosure.mkR3 (9 / 8) (9 / 8) (9 / 8)) := by
      ext x
      simp only [closedCube3, closedBox3, Set.mem_setOf_eq]
      constructor
      · intro h i
        have hi := abs_le.mp (h i)
        fin_cases i <;> simp [BraidClosure.mkR3] <;> exact hi
      · intro h i
        have hi := h i
        fin_cases i <;> (change -(9 / 8) ≤ x _ ∧ x _ ≤ 9 / 8 at hi; exact abs_le.mpr hi)
    rw [hEq]
    refine hSingleBoxPart _ _ (fun i => ?_)
    fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num

  have hPart_Collar98 : ∃ cells_col : List PolyCell3,
      IsPolyCellPartition (closedCube3 (9 / 8) \ openCube3 1) cells_col := by
    let B₁ := closedBox3 (BraidClosure.mkR3 1 (-(9 / 8)) (-(9 / 8))) (BraidClosure.mkR3 (9 / 8) (9 / 8) (9 / 8))
    let B₂ := closedBox3 (BraidClosure.mkR3 (-(9 / 8)) (-(9 / 8)) (-(9 / 8))) (BraidClosure.mkR3 (-1) (9 / 8) (9 / 8))
    let B₃ := closedBox3 (BraidClosure.mkR3 (-1) 1 (-(9 / 8))) (BraidClosure.mkR3 1 (9 / 8) (9 / 8))
    let B₄ := closedBox3 (BraidClosure.mkR3 (-1) (-(9 / 8)) (-(9 / 8))) (BraidClosure.mkR3 1 (-1) (9 / 8))
    let B₅ := closedBox3 (BraidClosure.mkR3 (-1) (-1) 1) (BraidClosure.mkR3 1 1 (9 / 8))
    let B₆ := closedBox3 (BraidClosure.mkR3 (-1) (-1) (-(9 / 8))) (BraidClosure.mkR3 1 1 (-1))
    have hLt₁ : ∀ i : Fin 3, (BraidClosure.mkR3 1 (-(9 / 8)) (-(9 / 8))) i < (BraidClosure.mkR3 (9 / 8) (9 / 8) (9 / 8)) i := by
      intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num
    have hLt₂ : ∀ i : Fin 3, (BraidClosure.mkR3 (-(9 / 8)) (-(9 / 8)) (-(9 / 8))) i < (BraidClosure.mkR3 (-1) (9 / 8) (9 / 8)) i := by
      intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num
    have hLt₃ : ∀ i : Fin 3, (BraidClosure.mkR3 (-1) 1 (-(9 / 8))) i < (BraidClosure.mkR3 1 (9 / 8) (9 / 8)) i := by
      intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num
    have hLt₄ : ∀ i : Fin 3, (BraidClosure.mkR3 (-1) (-(9 / 8)) (-(9 / 8))) i < (BraidClosure.mkR3 1 (-1) (9 / 8)) i := by
      intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num
    have hLt₅ : ∀ i : Fin 3, (BraidClosure.mkR3 (-1) (-1) 1) i < (BraidClosure.mkR3 1 1 (9 / 8)) i := by
      intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num
    have hLt₆ : ∀ i : Fin 3, (BraidClosure.mkR3 (-1) (-1) (-(9 / 8))) i < (BraidClosure.mkR3 1 1 (-1)) i := by
      intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num
    have hDisj₁₂ : Disjoint (interior B₁) (interior B₂) := by
      rw [(hIntBox _ _ hLt₂).1, Set.disjoint_left]; intro x hx₁ hx₂
      have h1 : 1 ≤ x 0 := ((interior_subset hx₁) 0).1
      have h2 : x 0 < -1 := (hx₂ 0).2; linarith
    have hDisj₁₂_₃ : Disjoint (interior (B₁ ∪ B₂)) (interior B₃) := by
      rw [(hIntBox _ _ hLt₃).1, Set.disjoint_left]; intro x hx₁₂ hx₃
      have h3 : -1 < x 0 ∧ x 0 < 1 := hx₃ 0
      rcases interior_subset hx₁₂ with h1 | h2
      · have : 1 ≤ x 0 := (h1 0).1; linarith
      · have : x 0 ≤ -1 := (h2 0).2; linarith
    have hDisj₁₂₃_₄ : Disjoint (interior ((B₁ ∪ B₂) ∪ B₃)) (interior B₄) := by
      rw [(hIntBox _ _ hLt₄).1, Set.disjoint_left]; intro x hx₁₂₃ hx₄
      have h40 : -1 < x 0 ∧ x 0 < 1 := hx₄ 0
      have h41 : x 1 < -1 := (hx₄ 1).2
      rcases interior_subset hx₁₂₃ with (h1 | h2) | h3
      · have : 1 ≤ x 0 := (h1 0).1; linarith
      · have : x 0 ≤ -1 := (h2 0).2; linarith
      · have : 1 ≤ x 1 := (h3 1).1; linarith
    have hDisj₁₂₃₄_₅ : Disjoint (interior (((B₁ ∪ B₂) ∪ B₃) ∪ B₄)) (interior B₅) := by
      rw [(hIntBox _ _ hLt₅).1, Set.disjoint_left]; intro x hx₁₂₃₄ hx₅
      have h50 : -1 < x 0 ∧ x 0 < 1 := hx₅ 0
      have h51 : -1 < x 1 ∧ x 1 < 1 := hx₅ 1
      rcases interior_subset hx₁₂₃₄ with ((h1 | h2) | h3) | h4
      · have : 1 ≤ x 0 := (h1 0).1; linarith
      · have : x 0 ≤ -1 := (h2 0).2; linarith
      · have : 1 ≤ x 1 := (h3 1).1; linarith
      · have : x 1 ≤ -1 := (h4 1).2; linarith
    have hDisj₁₂₃₄₅_₆ : Disjoint (interior ((((B₁ ∪ B₂) ∪ B₃) ∪ B₄) ∪ B₅)) (interior B₆) := by
      rw [(hIntBox _ _ hLt₆).1, Set.disjoint_left]; intro x hx₁₂₃₄₅ hx₆
      have h60 : -1 < x 0 ∧ x 0 < 1 := hx₆ 0
      have h61 : -1 < x 1 ∧ x 1 < 1 := hx₆ 1
      have h62 : x 2 < -1 := (hx₆ 2).2
      rcases interior_subset hx₁₂₃₄₅ with (((h1 | h2) | h3) | h4) | h5
      · have : 1 ≤ x 0 := (h1 0).1; linarith
      · have : x 0 ≤ -1 := (h2 0).2; linarith
      · have : 1 ≤ x 1 := (h3 1).1; linarith
      · have : x 1 ≤ -1 := (h4 1).2; linarith
      · have : 1 ≤ x 2 := (h5 2).1; linarith
    have hUnionEq : closedCube3 (9 / 8) \ openCube3 1 = ((((B₁ ∪ B₂) ∪ B₃) ∪ B₄) ∪ B₅) ∪ B₆ := by
      ext x
      simp only [Set.mem_diff, closedCube3, openCube3, Set.mem_setOf_eq, Set.mem_union]
      constructor
      · rintro ⟨hcl, hnop⟩
        rcases abs_le.mp (hcl 0) with ⟨h0a, h0b⟩
        rcases abs_le.mp (hcl 1) with ⟨h1a, h1b⟩
        rcases abs_le.mp (hcl 2) with ⟨h2a, h2b⟩
        by_cases hc0 : 1 ≤ |x 0|
        · rcases le_abs.mp hc0 with hp0 | hn0
          · left; left; left; left; left
            intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
          · left; left; left; left; right
            intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
        · rcases abs_lt.mp (lt_of_not_ge hc0) with ⟨hx0_lo, hx0_hi⟩
          by_cases hc1 : 1 ≤ |x 1|
          · rcases le_abs.mp hc1 with hp1 | hn1
            · left; left; left; right
              intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
            · left; left; right
              intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
          · rcases abs_lt.mp (lt_of_not_ge hc1) with ⟨hx1_lo, hx1_hi⟩
            have hc2 : 1 ≤ |x 2| := by
              by_contra hlt2
              apply hnop
              intro i; fin_cases i
              · exact lt_of_not_ge hc0
              · exact lt_of_not_ge hc1
              · exact lt_of_not_ge hlt2
            rcases le_abs.mp hc2 with hp2 | hn2
            · left; right
              intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
            · right
              intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
      · have hBoxSub : ∀ {p q : R3}, -(9 / 8) ≤ p 0 → q 0 ≤ 9 / 8 →
            -(9 / 8) ≤ p 1 → q 1 ≤ 9 / 8 → -(9 / 8) ≤ p 2 → q 2 ≤ 9 / 8 →
            (1 ≤ p 0 ∨ q 0 ≤ -1 ∨ 1 ≤ p 1 ∨ q 1 ≤ -1 ∨ 1 ≤ p 2 ∨ q 2 ≤ -1) →
            ∀ y ∈ closedBox3 p q, (∀ i : Fin 3, |y i| ≤ 9 / 8) ∧ ¬ (∀ i : Fin 3, |y i| < 1) := by
          intro p q hp0 hq0 hp1 hq1 hp2 hq2 hside y hy
          have y0 := hy 0; have y1 := hy 1; have y2 := hy 2
          refine ⟨fun i => ?_, fun hop => ?_⟩
          · fin_cases i
            · change |y 0| ≤ 9 / 8; exact abs_le.mpr ⟨by linarith [y0.1], by linarith [y0.2]⟩
            · change |y 1| ≤ 9 / 8; exact abs_le.mpr ⟨by linarith [y1.1], by linarith [y1.2]⟩
            · change |y 2| ≤ 9 / 8; exact abs_le.mpr ⟨by linarith [y2.1], by linarith [y2.2]⟩
          · have o0 := hop 0; have o1 := hop 1; have o2 := hop 2
            rcases hside with hs | hs | hs | hs | hs | hs
            · linarith [le_abs_self (y 0), y0.1]
            · linarith [neg_le_abs (y 0), y0.2]
            · linarith [le_abs_self (y 1), y1.1]
            · linarith [neg_le_abs (y 1), y1.2]
            · linarith [le_abs_self (y 2), y2.1]
            · linarith [neg_le_abs (y 2), y2.2]
        rintro (((((h1 | h2) | h3) | h4) | h5) | h6)
        · exact hBoxSub (by simp [BraidClosure.mkR3]; norm_num) (by simp [BraidClosure.mkR3])
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (Or.inl (by simp [BraidClosure.mkR3])) x h1
        · exact hBoxSub (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3]; norm_num)
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (Or.inr (Or.inl (by simp [BraidClosure.mkR3]))) x h2
        · exact hBoxSub (by simp [BraidClosure.mkR3]; norm_num) (by simp [BraidClosure.mkR3]; norm_num)
            (by simp [BraidClosure.mkR3]; norm_num) (by simp [BraidClosure.mkR3])
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (Or.inr (Or.inr (Or.inl (by simp [BraidClosure.mkR3])))) x h3
        · exact hBoxSub (by simp [BraidClosure.mkR3]; norm_num) (by simp [BraidClosure.mkR3]; norm_num)
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3]; norm_num)
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (Or.inr (Or.inr (Or.inr (Or.inl (by simp [BraidClosure.mkR3]))))) x h4
        · exact hBoxSub (by simp [BraidClosure.mkR3]; norm_num) (by simp [BraidClosure.mkR3]; norm_num)
            (by simp [BraidClosure.mkR3]; norm_num) (by simp [BraidClosure.mkR3]; norm_num)
            (by simp [BraidClosure.mkR3]; norm_num) (by simp [BraidClosure.mkR3])
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [BraidClosure.mkR3])))))) x h5
        · exact hBoxSub (by simp [BraidClosure.mkR3]; norm_num) (by simp [BraidClosure.mkR3]; norm_num)
            (by simp [BraidClosure.mkR3]; norm_num) (by simp [BraidClosure.mkR3]; norm_num)
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3]; norm_num)
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [BraidClosure.mkR3])))))) x h6
    rw [hUnionEq]
    exact ⟨_, hAppendPart hDisj₁₂₃₄₅_₆
      (hAppendPart hDisj₁₂₃₄_₅
        (hAppendPart hDisj₁₂₃_₄
          (hAppendPart hDisj₁₂_₃
            (hAppendPart hDisj₁₂ (hSingleBoxPart _ _ hLt₁) (hSingleBoxPart _ _ hLt₂))
            (hSingleBoxPart _ _ hLt₃))
          (hSingleBoxPart _ _ hLt₄))
        (hSingleBoxPart _ _ hLt₅))
      (hSingleBoxPart _ _ hLt₆)⟩

  have hPA_congr : ∀ {X : Set R3} {f g : R3 → R3},
      Set.EqOn g f X → IsPiecewiseAffineMapOn X f → IsPiecewiseAffineMapOn X g := by
    intro X f g hEq ⟨hCont, cells, hPart, hAff⟩
    refine ⟨hCont.congr hEq, cells, hPart, fun H hH => ?_⟩
    obtain ⟨A, hA⟩ := hAff H hH
    refine ⟨A, (hEq.mono ?_).trans hA⟩
    intro x hx
    rw [hPart.2.2]
    exact ⟨H, hH, hx⟩

  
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

  have hRot_cont : ∀ k : ℕ, Continuous (rot90XY k) := by
    intro k
    have hEq : rot90XY k = ⇑(rot90Aff k) := by funext x; exact (hRotAff_eq k x).symm
    rw [hEq]
    exact (rot90Aff k).continuous_of_finiteDimensional

  have hPostcompPA : ∀ (k : ℕ) {Y : Set R3} {G : R3 → R3},
      IsPiecewiseAffineMapOn Y G →
      IsPiecewiseAffineMapOn Y (rot90XY k ∘ G) := by
    intro k Y G ⟨hCont, cells, hPart, hAff⟩
    refine ⟨(hRot_cont k).comp_continuousOn hCont, cells, hPart, fun H hH => ?_⟩
    obtain ⟨A_H, hEq⟩ := hAff H hH
    refine ⟨(rot90Aff k).comp A_H, fun y hy => ?_⟩
    change rot90XY k (G y) = (rot90Aff k) (A_H y)
    rw [hEq hy, hRotAff_eq]

  have hRot_iter : ∀ (n : ℕ) (x : R3), (rot90Once^[n]) x = rot90XY n x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x
      by_cases hn : n < 4
      · dsimp only [rot90XY]; rw [Nat.mod_eq_of_lt hn]
      · obtain ⟨m', rfl⟩ : ∃ m', n = m' + 4 := ⟨n - 4, by omega⟩
        rw [Function.iterate_add_apply, ih m' (by omega)]
        have h4 : (rot90Once^[4]) x = x := by
          ext i; fin_cases i <;>
            dsimp [Function.iterate_succ_apply', rot90Once, BraidClosure.mkR3] <;> ring
        rw [h4]
        dsimp only [rot90XY]
        rw [Nat.add_mod_right]

  have hRot_add : ∀ (a b : ℕ) (x : R3), rot90XY a (rot90XY b x) = rot90XY (a + b) x := by
    intro a b x
    rw [← hRot_iter a, ← hRot_iter b, ← Function.iterate_add_apply, hRot_iter]

  have hRot_mod : ∀ (k : ℕ) (x : R3), rot90XY (k % 4) x = rot90XY k x := by
    intro k x; dsimp only [rot90XY]; rw [Nat.mod_mod]

  have hRot_zero : ∀ x : R3, rot90XY 0 x = x := fun _ => rfl

  have hRot_left : ∀ (k : ℕ) (x : R3), rot90XY (4 - k % 4) (rot90XY k x) = x := by
    intro k x
    rw [hRot_add, ← hRot_mod]
    have h0 : (4 - k % 4 + k) % 4 = 0 := by omega
    rw [h0]; rfl

  have hRot_right : ∀ (k : ℕ) (x : R3), rot90XY k (rot90XY (4 - k % 4) x) = x := by
    intro k x
    rw [hRot_add, ← hRot_mod]
    have h0 : (k + (4 - k % 4)) % 4 = 0 := by omega
    rw [h0]; rfl

  let rot90Homeo : ℕ → (R3 ≃ₜ R3) := fun r => {
    toFun := rot90XY r
    invFun := rot90XY (4 - r % 4)
    left_inv := hRot_left r
    right_inv := hRot_right r
    continuous_toFun := hRot_cont r
    continuous_invFun := hRot_cont (4 - r % 4)
  }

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

  have hRot_min : ∀ (k : ℕ) (x : R3),
      min (|(rot90XY k x) 1|) (|(rot90XY k x) 2|) = min (|x 1|) (|x 2|) := by
    intro k x
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · dsimp only [rot90XY]; rw [h, hRotXY_0]
    · dsimp only [rot90XY]; rw [h, hRotXY_1]; dsimp [rot90Once, BraidClosure.mkR3]
      rw [abs_neg, min_comm]
    · dsimp only [rot90XY]; rw [h, hRotXY_2]; dsimp [rot90Once, BraidClosure.mkR3]
      rw [abs_neg, abs_neg]
    · dsimp only [rot90XY]; rw [h, hRotXY_3]; dsimp [rot90Once, BraidClosure.mkR3]
      rw [neg_neg, abs_neg, min_comm]

  have hRot_comb : ∀ (r : ℕ) (a b : ℝ) (x y : R3),
      a • rot90XY r x + b • rot90XY r y = rot90XY r (a • x + b • y) := by
    intro r a b x y
    have hmod : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
    rcases hmod with h | h | h | h <;>
      (dsimp only [rot90XY]; rw [h];
       ext i; fin_cases i <;>
         simp [hRotXY_0, hRotXY_1, hRotXY_2, hRotXY_3, rot90Once, BraidClosure.mkR3,
           PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring)

  have hRot_diff12 : ∀ (r : ℕ) (x y : R3) {B : ℝ},
      |x 1 - y 1| ≤ B → |x 2 - y 2| ≤ B →
      |(rot90XY r x) 1 - (rot90XY r y) 1| ≤ B ∧ |(rot90XY r x) 2 - (rot90XY r y) 2| ≤ B := by
    intro r x y B h1 h2
    have hn1 : |-x 1 - -y 1| = |x 1 - y 1| := by
      have : -x 1 - -y 1 = -(x 1 - y 1) := by ring
      rw [this, abs_neg]
    have hn2 : |-x 2 - -y 2| = |x 2 - y 2| := by
      have : -x 2 - -y 2 = -(x 2 - y 2) := by ring
      rw [this, abs_neg]
    have hmod : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · dsimp only [rot90XY]; rw [h, hRotXY_0, hRotXY_0]; exact ⟨h1, h2⟩
    · dsimp only [rot90XY]; rw [h, hRotXY_1, hRotXY_1]; dsimp [rot90Once, BraidClosure.mkR3]
      exact ⟨by linarith [hn2], h1⟩
    · dsimp only [rot90XY]; rw [h, hRotXY_2, hRotXY_2]; dsimp [rot90Once, BraidClosure.mkR3]
      exact ⟨by linarith [hn1], by linarith [hn2]⟩
    · dsimp only [rot90XY]; rw [h, hRotXY_3, hRotXY_3]; dsimp [rot90Once, BraidClosure.mkR3]
      rw [neg_neg, neg_neg]
      exact ⟨h2, by linarith [hn1]⟩

  have hRot_diff_all : ∀ (r : ℕ) (x y : R3) {B : ℝ},
      (∀ i : Fin 3, |x i - y i| ≤ B) → ∀ i : Fin 3, |(rot90XY r x) i - (rot90XY r y) i| ≤ B := by
    intro r x y B h i
    have h12 := hRot_diff12 r x y (h 1) (h 2)
    fin_cases i
    · change |(rot90XY r x) 0 - (rot90XY r y) 0| ≤ B
      rw [hRot_0, hRot_0]; exact h 0
    · exact h12.1
    · exact h12.2

  
  have hScalePos_zero : ∀ {L δ : ℝ}, 0 < L → sScalePos L δ 0 = 0 := by
    intro L δ hL
    simp [sScalePos, min_eq_left (le_of_lt hL)]

  have hScaleInvPos_zero : ∀ {L δ : ℝ}, 0 < L → sScaleInvPos L δ 0 = 0 := by
    intro L δ hL
    have hmax : max 0 (0 - L) = 0 := max_eq_left (by linarith)
    dsimp only [sScaleInvPos]
    rw [zero_div, min_eq_left (by norm_num : (0 : ℝ) ≤ 1), hmax, zero_div, add_zero]

  have hScalePos_nonneg : ∀ {L δ u : ℝ}, 0 < L → 0 < δ → 0 ≤ u → 0 ≤ sScalePos L δ u := by
    intro L δ u hL hδ hu
    have h1 : 0 ≤ min (L * u) L := le_min (mul_nonneg (le_of_lt hL) hu) (le_of_lt hL)
    have h2 : 0 ≤ max 0 (u - 1) := le_max_left _ _
    dsimp only [sScalePos]; nlinarith

  have hScaleInvPos_nonneg : ∀ {L δ v : ℝ}, 0 < L → 0 < δ → 0 ≤ v → 0 ≤ sScaleInvPos L δ v := by
    intro L δ v hL hδ hv
    have h1 : 0 ≤ min (v / L) 1 := le_min (div_nonneg hv (le_of_lt hL)) (by norm_num)
    have h2 : 0 ≤ max 0 (v - L) / (8 * δ) := div_nonneg (le_max_left _ _) (by linarith)
    dsimp only [sScaleInvPos]; linarith

  have hScalePos_left : ∀ {L δ u : ℝ}, 0 < L → 0 < δ → 0 ≤ u →
      sScaleInvPos L δ (sScalePos L δ u) = u := by
    intro L δ u hL hδ hu
    rcases le_total u 1 with hu1 | hu1
    · have hmin : min (L * u) L = L * u := min_eq_left (by nlinarith)
      have hmax : max 0 (u - 1) = 0 := max_eq_left (by linarith)
      have hv : sScalePos L δ u = L * u := by dsimp only [sScalePos]; rw [hmin, hmax]; ring
      rw [hv]
      have hdiv : L * u / L = u := by field_simp [ne_of_gt hL]
      have hmin2 : min (L * u / L) 1 = u := by rw [hdiv]; exact min_eq_left hu1
      have hmax2 : max 0 (L * u - L) = 0 := max_eq_left (by nlinarith)
      dsimp only [sScaleInvPos]; rw [hmin2, hmax2]; ring
    · have hmin : min (L * u) L = L := min_eq_right (by nlinarith)
      have hmax : max 0 (u - 1) = u - 1 := max_eq_right (by linarith)
      have hv : sScalePos L δ u = L + 8 * δ * (u - 1) := by
        dsimp only [sScalePos]; rw [hmin, hmax]
      rw [hv]
      have hdiv1 : (L + 8 * δ * (u - 1)) / L = 1 + (8 * δ * (u - 1)) / L := by
        field_simp [ne_of_gt hL]
      have hnonneg : 0 ≤ (8 * δ * (u - 1)) / L := div_nonneg (by nlinarith) (le_of_lt hL)
      have hmin2 : min ((L + 8 * δ * (u - 1)) / L) 1 = 1 := min_eq_right (by linarith)
      have hsub : L + 8 * δ * (u - 1) - L = 8 * δ * (u - 1) := by ring
      have hmax2 : max 0 (L + 8 * δ * (u - 1) - L) = 8 * δ * (u - 1) := by
        rw [hsub]; exact max_eq_right (by nlinarith)
      dsimp only [sScaleInvPos]; rw [hmin2, hmax2]
      have hdiv2 : 8 * δ * (u - 1) / (8 * δ) = u - 1 := by field_simp [ne_of_gt hδ]
      rw [hdiv2]; ring

  have hScalePos_right : ∀ {L δ v : ℝ}, 0 < L → 0 < δ → 0 ≤ v →
      sScalePos L δ (sScaleInvPos L δ v) = v ∧ (v ≤ L → sScaleInvPos L δ v ≤ 1) := by
    intro L δ v hL hδ hv
    rcases le_total v L with hvL | hvL
    · have hdiv_id : v / L = 1 - (L - v) / L := by field_simp [ne_of_gt hL]; ring
      have hrem : 0 ≤ (L - v) / L := div_nonneg (by linarith) (le_of_lt hL)
      have hv1 : v / L ≤ 1 := by linarith
      have hmin : min (v / L) 1 = v / L := min_eq_left hv1
      have hmax : max 0 (v - L) = 0 := max_eq_left (by linarith)
      have hu : sScaleInvPos L δ v = v / L := by dsimp only [sScaleInvPos]; rw [hmin, hmax]; ring
      rw [hu]
      refine ⟨?_, fun _ => hv1⟩
      have hmul : L * (v / L) = v := by field_simp [ne_of_gt hL]
      have hmin2 : min (L * (v / L)) L = v := by rw [hmul]; exact min_eq_left hvL
      have hmax2 : max 0 (v / L - 1) = 0 := max_eq_left (by linarith)
      dsimp only [sScalePos]; rw [hmin2, hmax2]; ring
    · refine ⟨?_, fun hv_le => ?_⟩
      · have hdiv_id : v / L = 1 + (v - L) / L := by field_simp [ne_of_gt hL]; ring
        have hrem : 0 ≤ (v - L) / L := div_nonneg (by linarith) (le_of_lt hL)
        have hmin : min (v / L) 1 = 1 := min_eq_right (by linarith)
        have hmax : max 0 (v - L) = v - L := max_eq_right (by linarith)
        have hu : sScaleInvPos L δ v = 1 + (v - L) / (8 * δ) := by
          dsimp only [sScaleInvPos]; rw [hmin, hmax]
        rw [hu]
        have hrem2 : 0 ≤ (v - L) / (8 * δ) := div_nonneg (by linarith) (by linarith)
        have hmin2 : min (L * (1 + (v - L) / (8 * δ))) L = L := min_eq_right (by nlinarith)
        have hsub : 1 + (v - L) / (8 * δ) - 1 = (v - L) / (8 * δ) := by ring
        have hmax2 : max 0 (1 + (v - L) / (8 * δ) - 1) = (v - L) / (8 * δ) := by
          rw [hsub]; exact max_eq_right hrem2
        dsimp only [sScalePos]; rw [hmin2, hmax2]
        field_simp [ne_of_gt hδ]; ring
      · have hv_eq : v = L := le_antisymm hv_le hvL
        rw [hv_eq]
        have hdiv : L / L = 1 := div_self (ne_of_gt hL)
        simp [sScaleInvPos, hdiv]

  have hScale_left : ∀ {L δ : ℝ} (t : ℝ), 0 < L → 0 < δ →
      sScaleCoordInv L δ (sScaleCoord L δ t) = t := by
    intro L δ t hL hδ
    rcases le_total 0 t with ht | ht
    · have hm1 : max 0 t = t := max_eq_right ht
      have hm2 : max 0 (-t) = 0 := max_eq_left (by linarith)
      have hy : sScaleCoord L δ t = sScalePos L δ t := by
        simp [sScaleCoord, hm1, hm2, hScalePos_zero hL]
      have hy0 : 0 ≤ sScalePos L δ t := hScalePos_nonneg hL hδ ht
      rw [hy, sScaleCoordInv, max_eq_right hy0, max_eq_left (by linarith),
          hScaleInvPos_zero hL, sub_zero]
      exact hScalePos_left hL hδ ht
    · have hmt : 0 ≤ -t := by linarith
      have hm1 : max 0 t = 0 := max_eq_left ht
      have hm2 : max 0 (-t) = -t := max_eq_right hmt
      have hy : sScaleCoord L δ t = -sScalePos L δ (-t) := by
        simp [sScaleCoord, hm1, hm2, hScalePos_zero hL]
      have hy0 : 0 ≤ sScalePos L δ (-t) := hScalePos_nonneg hL hδ hmt
      rw [hy, sScaleCoordInv, max_eq_left (by linarith), neg_neg, max_eq_right hy0,
          hScaleInvPos_zero hL, zero_sub, hScalePos_left hL hδ hmt, neg_neg]

  have hScale_right : ∀ {L δ : ℝ} (y : ℝ), 0 < L → 0 < δ →
      sScaleCoord L δ (sScaleCoordInv L δ y) = y ∧ (|y| ≤ L → |sScaleCoordInv L δ y| ≤ 1) := by
    intro L δ y hL hδ
    rcases le_total 0 y with hy | hy
    · have hm1 : max 0 y = y := max_eq_right hy
      have hm2 : max 0 (-y) = 0 := max_eq_left (by linarith)
      have hu : sScaleCoordInv L δ y = sScaleInvPos L δ y := by
        simp [sScaleCoordInv, hm1, hm2, hScaleInvPos_zero hL]
      have hu0 : 0 ≤ sScaleInvPos L δ y := hScaleInvPos_nonneg hL hδ hy
      obtain ⟨h_inv, h_le1⟩ := hScalePos_right hL hδ hy
      rw [hu, sScaleCoord, max_eq_right hu0, max_eq_left (by linarith),
          hScalePos_zero hL, sub_zero]
      refine ⟨h_inv, fun hyL => ?_⟩
      rw [abs_of_nonneg hu0]; exact h_le1 (abs_le.mp hyL).2
    · have hmy : 0 ≤ -y := by linarith
      have hm1 : max 0 y = 0 := max_eq_left hy
      have hm2 : max 0 (-y) = -y := max_eq_right hmy
      have hu : sScaleCoordInv L δ y = -sScaleInvPos L δ (-y) := by
        simp [sScaleCoordInv, hm1, hm2, hScaleInvPos_zero hL]
      have hu0 : 0 ≤ sScaleInvPos L δ (-y) := hScaleInvPos_nonneg hL hδ hmy
      obtain ⟨h_inv, h_le1⟩ := hScalePos_right hL hδ hmy
      rw [hu, sScaleCoord, max_eq_left (by linarith), neg_neg, max_eq_right hu0,
          hScalePos_zero hL, zero_sub, h_inv, neg_neg]
      refine ⟨rfl, fun hyL => ?_⟩
      rw [abs_neg, abs_of_nonneg hu0]; exact h_le1 (by linarith [(abs_le.mp hyL).1])

  have hScale_id : ∀ {L δ t : ℝ}, 0 < L → |t| ≤ 1 → sScaleCoord L δ t = L * t := by
    intro L δ t hL ht
    rcases le_total 0 t with ht0 | ht0
    · have ht1 : t ≤ 1 := (abs_le.mp ht).2
      rw [sScaleCoord, max_eq_right ht0, max_eq_left (by linarith), hScalePos_zero hL]
      dsimp only [sScalePos]
      rw [min_eq_left (by nlinarith), max_eq_left (by linarith)]; ring
    · have hmt0 : 0 ≤ -t := by linarith
      have hmt1 : -t ≤ 1 := by linarith [(abs_le.mp ht).1]
      rw [sScaleCoord, max_eq_left ht0, max_eq_right hmt0, hScalePos_zero hL]
      dsimp only [sScalePos]
      rw [min_eq_left (by nlinarith), max_eq_left (by linarith)]; ring

  have hScale_collar : ∀ {L δ t : ℝ}, 0 < L → 0 < δ → |t| ≤ 9 / 8 →
      |sScaleCoord L δ t| ≤ L + δ ∧
      (1 ≤ t → L ≤ sScaleCoord L δ t ∧ sScaleCoord L δ t ≤ L + δ) ∧
      (1 < t → L < sScaleCoord L δ t) ∧
      (t ≤ -1 → -(L + δ) ≤ sScaleCoord L δ t ∧ sScaleCoord L δ t ≤ -L) ∧
      (t < -1 → sScaleCoord L δ t < -L) := by
    intro L δ t hL hδ ht
    have hPos : ∀ {u : ℝ}, 0 ≤ u → u ≤ 9 / 8 →
        0 ≤ sScalePos L δ u ∧ sScalePos L δ u ≤ L + δ ∧
        (1 ≤ u → L ≤ sScalePos L δ u) ∧ (1 < u → L < sScalePos L δ u) := by
      intro u hu0 hu98
      have hmin_lo : 0 ≤ min (L * u) L := le_min (mul_nonneg (le_of_lt hL) hu0) (le_of_lt hL)
      have hmin_hi : min (L * u) L ≤ L := min_le_right _ _
      have hmax_lo : 0 ≤ max 0 (u - 1) := le_max_left _ _
      have hmax_hi : max 0 (u - 1) ≤ 1 / 8 := max_le (by norm_num) (by linarith)
      refine ⟨by dsimp [sScalePos]; nlinarith, by dsimp [sScalePos]; nlinarith,
        fun hu1 => ?_, fun hu1 => ?_⟩
      · dsimp [sScalePos]; rw [min_eq_right (by nlinarith)]; nlinarith
      · dsimp [sScalePos]; rw [min_eq_right (by nlinarith), max_eq_right (by linarith)]; nlinarith
    rcases le_total 0 t with ht0 | ht0
    · have ht98 : t ≤ 9 / 8 := (abs_le.mp ht).2
      have hm1 : max 0 t = t := max_eq_right ht0
      have hm2 : max 0 (-t) = 0 := max_eq_left (by linarith)
      have heq : sScaleCoord L δ t = sScalePos L δ t := by
        rw [sScaleCoord, hm1, hm2, hScalePos_zero hL, sub_zero]
      obtain ⟨hlo, hhi, hge1, hgt1⟩ := hPos ht0 ht98
      rw [heq]
      refine ⟨abs_le.mpr ⟨by linarith, hhi⟩, fun h1 => ⟨hge1 h1, hhi⟩, hgt1,
        fun h => by linarith, fun h => by linarith⟩
    · have hmt0 : 0 ≤ -t := by linarith
      have hmt98 : -t ≤ 9 / 8 := by linarith [(abs_le.mp ht).1]
      have heq : sScaleCoord L δ t = -sScalePos L δ (-t) := by
        simp [sScaleCoord, max_eq_left ht0, max_eq_right hmt0, hScalePos_zero hL]
      obtain ⟨hlo, hhi, hge1, hgt1⟩ := hPos hmt0 hmt98
      rw [heq]
      refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, fun h => by linarith, fun h => by linarith,
        fun h1 => ⟨by linarith, by linarith [hge1 (by linarith)]⟩,
        fun h1 => by linarith [hgt1 (by linarith)]⟩

  have hScale_at_1716 : ∀ {L δ : ℝ}, 0 < L → 0 < δ →
      sScaleCoord L δ (17 / 16) = L + δ / 2 := by
    intro L δ hL _
    rw [sScaleCoord, max_eq_right (by norm_num : (0 : ℝ) ≤ 17 / 16),
        max_eq_left (by norm_num : -(17 / 16 : ℝ) ≤ 0), hScalePos_zero hL]
    dsimp only [sScalePos]
    rw [min_eq_right (by linarith : L ≤ L * (17 / 16)),
        max_eq_right (by norm_num : (0 : ℝ) ≤ 17 / 16 - 1)]
    ring

  
  have hlHexRadFwd_neg : ∀ {u₁ : ℝ}, u₁ ≤ -1 → lHexRadFwd u₁ = u₁ + 1 := by
    intro u₁ hu
    dsimp only [lHexRadFwd]
    rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_right (by norm_num),
        max_eq_left (by linarith)]
    ring

  have hlHexRadFwd_mid : ∀ {u₁ : ℝ}, -1 ≤ u₁ → u₁ ≤ 1 → lHexRadFwd u₁ = 2 * (u₁ + 1) := by
    intro u₁ hlo hhi
    dsimp only [lHexRadFwd]
    rw [min_eq_left (by linarith), max_eq_right (by linarith), min_eq_right (by linarith),
        max_eq_left (by linarith)]
    ring

  have hlHexRadFwd_pos : ∀ {u₁ : ℝ}, 1 ≤ u₁ → lHexRadFwd u₁ = u₁ + 3 := by
    intro u₁ hu
    dsimp only [lHexRadFwd]
    rw [min_eq_left (by linarith), max_eq_right (by linarith), min_eq_left (by linarith),
        max_eq_right (by linarith)]
    ring

  have hlHexRadInv_neg : ∀ {R : ℝ}, R ≤ 0 → lHexRadInv R = R - 1 := by
    intro R hR
    dsimp only [lHexRadInv]
    rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_right (by norm_num),
        max_eq_left (by linarith)]
    ring

  have hlHexRadInv_mid : ∀ {R : ℝ}, 0 ≤ R → R ≤ 4 → lHexRadInv R = R / 2 - 1 := by
    intro R hlo hhi
    dsimp only [lHexRadInv]
    rw [min_eq_left (by linarith), max_eq_right (by linarith), min_eq_right (by linarith),
        max_eq_left (by linarith)]
    ring

  have hlHexRadInv_pos : ∀ {R : ℝ}, 4 ≤ R → lHexRadInv R = R - 3 := by
    intro R hR
    dsimp only [lHexRadInv]
    rw [min_eq_left (by linarith), max_eq_right (by linarith), min_eq_left (by linarith),
        max_eq_right (by linarith)]
    ring

  have hlHexRad_left : ∀ u₁ : ℝ, lHexRadInv (lHexRadFwd u₁) = u₁ := by
    intro u₁
    rcases le_total u₁ (-1) with h1 | h1
    · rw [hlHexRadFwd_neg h1, hlHexRadInv_neg (by linarith)]; ring
    · rcases le_total u₁ 1 with h2 | h2
      · rw [hlHexRadFwd_mid h1 h2, hlHexRadInv_mid (by linarith) (by linarith)]; ring
      · rw [hlHexRadFwd_pos h2, hlHexRadInv_pos (by linarith)]; ring

  have hlHexRad_right : ∀ R : ℝ, lHexRadFwd (lHexRadInv R) = R := by
    intro R
    rcases le_total R 0 with h1 | h1
    · rw [hlHexRadInv_neg h1, hlHexRadFwd_neg (by linarith)]; ring
    · rcases le_total R 4 with h2 | h2
      · rw [hlHexRadInv_mid h1 h2, hlHexRadFwd_mid (by linarith) (by linarith)]; ring
      · rw [hlHexRadInv_pos h2, hlHexRadFwd_pos (by linarith)]; ring

  have hlHexRad_bounds : ∀ u₁ : ℝ,
      (|u₁| ≤ 1 → 0 ≤ lHexRadFwd u₁ ∧ lHexRadFwd u₁ ≤ 4) ∧
      (|u₁| < 1 → 0 < lHexRadFwd u₁ ∧ lHexRadFwd u₁ < 4) ∧
      (|u₁| ≤ 9 / 8 → -1 / 8 ≤ lHexRadFwd u₁ ∧ lHexRadFwd u₁ ≤ 33 / 8) ∧
      (u₁ ≤ -1 → lHexRadFwd u₁ ≤ 0) ∧
      (u₁ < -1 → lHexRadFwd u₁ < 0) ∧
      (1 ≤ u₁ → 4 ≤ lHexRadFwd u₁) ∧
      (1 < u₁ → 4 < lHexRadFwd u₁) := by
    intro u₁
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_,
      fun h => by rw [hlHexRadFwd_neg h]; linarith,
      fun h => by rw [hlHexRadFwd_neg (le_of_lt h)]; linarith,
      fun h => by rw [hlHexRadFwd_pos h]; linarith,
      fun h => by rw [hlHexRadFwd_pos (le_of_lt h)]; linarith⟩
    · rcases abs_le.mp h with ⟨hlo, hhi⟩
      rw [hlHexRadFwd_mid hlo hhi]; exact ⟨by linarith, by linarith⟩
    · rcases abs_lt.mp h with ⟨hlo, hhi⟩
      rw [hlHexRadFwd_mid (le_of_lt hlo) (le_of_lt hhi)]; exact ⟨by linarith, by linarith⟩
    · rcases abs_le.mp h with ⟨hlo, hhi⟩
      rcases le_total u₁ (-1) with c1 | c1
      · rw [hlHexRadFwd_neg c1]; exact ⟨by linarith, by linarith⟩
      · rcases le_total u₁ 1 with c2 | c2
        · rw [hlHexRadFwd_mid c1 c2]; exact ⟨by linarith, by linarith⟩
        · rw [hlHexRadFwd_pos c2]; exact ⟨by linarith, by linarith⟩

  have hlHexRadInv_cube : ∀ {R : ℝ}, 0 ≤ R → R ≤ 4 → |lHexRadInv R| ≤ 1 := by
    intro R hlo hhi
    rw [hlHexRadInv_mid hlo hhi]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

  
  have hlHexPsiFwd_seg1 : ∀ {G s : ℝ}, 1 < G → G < 7 → 0 ≤ s → s ≤ (G - 1) / 6 →
      lHexPsiFwd G s = G - 7 * s := by
    intro G s hG1 hG7 _ hs
    dsimp only [lHexPsiFwd]
    rw [min_eq_left (by linarith), max_eq_right (by linarith : 1 - s ≤ G - 7 * s),
        max_eq_right (by linarith : 0 ≤ G - 7 * s)]
    ring

  have hlHexPsiFwd_seg2 : ∀ {G s : ℝ}, 1 < G → G < 7 → (G - 1) / 6 ≤ s → s ≤ 1 →
      lHexPsiFwd G s = 1 - s := by
    intro G s _ _ hs1 hs2
    dsimp only [lHexPsiFwd]
    rw [min_eq_left (by linarith), max_eq_left (by linarith : G - 7 * s ≤ 1 - s),
        max_eq_right (by linarith : 0 ≤ 1 - s)]
    ring

  have hlHexPsiFwd_seg3 : ∀ {G s : ℝ}, 1 < G → G < 7 → 1 ≤ s →
      lHexPsiFwd G s = -(1 / 4 : ℝ) * (s - 1) := by
    intro G s _ hG7 hs
    dsimp only [lHexPsiFwd]
    rw [min_eq_right (by linarith),
        max_eq_left (max_le (by linarith) (by linarith))]
    ring

  have hlHexPsi_props : ∀ {G : ℝ}, 1 < G → G < 7 →
      lHexPsiFwd G 0 = G ∧
      lHexPsiInv G G = 0 ∧
      (∀ s : ℝ, 0 ≤ s →
        lHexPsiFwd G s ≤ G ∧
        lHexPsiInv G (lHexPsiFwd G s) = s ∧
        (s ≤ 1 → 0 ≤ lHexPsiFwd G s) ∧
        (s < 1 → 0 < lHexPsiFwd G s) ∧
        (1 ≤ s → s ≤ 9 / 8 → -1 / 32 ≤ lHexPsiFwd G s ∧ lHexPsiFwd G s ≤ 0) ∧
        (1 < s → lHexPsiFwd G s < 0)) ∧
      (∀ ψ : ℝ, 0 ≤ ψ → ψ ≤ G →
        0 ≤ lHexPsiInv G ψ ∧ lHexPsiInv G ψ ≤ 1 ∧ lHexPsiFwd G (lHexPsiInv G ψ) = ψ) := by
    intro G hG1 hG7
    have h0 : lHexPsiFwd G 0 = G := by
      rw [hlHexPsiFwd_seg1 hG1 hG7 (le_refl 0) (by linarith)]; ring
    have hInvG : lHexPsiInv G G = 0 := by
      dsimp only [lHexPsiInv]
      have hdiv : (G - G) / 7 = 0 := by ring
      have hm_in : max (1 - G) 0 = 0 := max_eq_right (by linarith)
      rw [hdiv, hm_in, max_eq_right (by linarith)]
    have hLeft : ∀ s : ℝ, 0 ≤ s →
        lHexPsiFwd G s ≤ G ∧
        lHexPsiInv G (lHexPsiFwd G s) = s ∧
        (s ≤ 1 → 0 ≤ lHexPsiFwd G s) ∧
        (s < 1 → 0 < lHexPsiFwd G s) ∧
        (1 ≤ s → s ≤ 9 / 8 → -1 / 32 ≤ lHexPsiFwd G s ∧ lHexPsiFwd G s ≤ 0) ∧
        (1 < s → lHexPsiFwd G s < 0) := by
      intro s hs0
      rcases le_total s ((G - 1) / 6) with hc1 | hc1
      · have hval := hlHexPsiFwd_seg1 hG1 hG7 hs0 hc1
        rw [hval]
        refine ⟨by linarith, ?_, fun _ => by linarith, fun _ => by linarith,
          fun h1 _ => by linarith, fun h1 => by linarith⟩
        dsimp only [lHexPsiInv]
        have hdiv : (G - (G - 7 * s)) / 7 = s := by ring
        have hm_in : max (1 - (G - 7 * s)) s = s := max_eq_right (by linarith)
        rw [hdiv, hm_in, max_eq_right (by linarith)]
      · rcases le_total s 1 with hc2 | hc2
        · have hval := hlHexPsiFwd_seg2 hG1 hG7 hc1 hc2
          rw [hval]
          refine ⟨by linarith, ?_, fun _ => by linarith, fun hlt => by linarith,
            fun h1 _ => ?_, fun h1 => by linarith⟩
          · dsimp only [lHexPsiInv]
            have hsub : 1 - (1 - s) = s := by ring
            have hm_in : max s ((G - (1 - s)) / 7) = s := max_eq_left (by linarith)
            rw [hsub, hm_in, max_eq_right (by linarith)]
          · have hs1 : s = 1 := le_antisymm hc2 h1
            rw [hs1]; exact ⟨by norm_num, by norm_num⟩
        · have hval := hlHexPsiFwd_seg3 hG1 hG7 hc2
          rw [hval]
          refine ⟨by linarith, ?_, fun h1 => ?_, fun h1 => by linarith,
            fun _ h98 => ⟨by linarith, by linarith⟩, fun h1 => by linarith⟩
          · dsimp only [lHexPsiInv]
            have hlin : 1 - 4 * (-(1 / 4 : ℝ) * (s - 1)) = s := by ring
            rw [hlin, max_eq_left (max_le (by linarith) (by linarith))]
          · have hs1 : s = 1 := le_antisymm h1 hc2
            rw [hs1]; norm_num
    refine ⟨h0, hInvG, hLeft, fun ψ hψ0 hψG => ?_⟩
    rcases le_total ψ ((7 - G) / 6) with hψ_mid | hψ_mid
    · let s : ℝ := 1 - ψ
      have hs0 : 0 ≤ s := by dsimp [s]; linarith
      have hs1 : s ≤ 1 := by dsimp [s]; linarith
      have hs_lo : (G - 1) / 6 ≤ s := by dsimp [s]; linarith
      have hfs : lHexPsiFwd G s = ψ := by
        rw [hlHexPsiFwd_seg2 hG1 hG7 hs_lo hs1]; dsimp [s]; ring
      have hinv_s : lHexPsiInv G ψ = s := by rw [← hfs]; exact (hLeft s hs0).2.1
      rw [hinv_s]; exact ⟨hs0, hs1, hfs⟩
    · let s : ℝ := (G - ψ) / 7
      have hs0 : 0 ≤ s := by dsimp [s]; linarith
      have hs_hi : s ≤ (G - 1) / 6 := by dsimp [s]; linarith
      have hs1 : s ≤ 1 := by linarith
      have hfs : lHexPsiFwd G s = ψ := by
        rw [hlHexPsiFwd_seg1 hG1 hG7 hs0 hs_hi]; dsimp [s]; ring
      have hinv_s : lHexPsiInv G ψ = s := by rw [← hfs]; exact (hLeft s hs0).2.1
      rw [hinv_s]; exact ⟨hs0, hs1, hfs⟩

  have hlHex2D_fwd_props : ∀ {u₁ u₂ : ℝ}, |u₁| ≤ 9 / 8 →
      let p := lHexFwd2D Rm u₁ u₂
      let R := lHexRadFwd u₁
      max p.1 p.2 = Rm + R ∧
      lHexInv2D Rm p.1 p.2 = (u₁, u₂) ∧
      (|u₂| ≤ 1 → Rm - 15 / 8 ≤ p.1 ∧ Rm - 15 / 8 ≤ p.2) ∧
      (|u₂| < 1 → Rm - 15 / 8 < p.1 ∧ Rm - 15 / 8 < p.2) ∧
      (|u₂| ≤ 9 / 8 → Rm - 61 / 32 ≤ p.1 ∧ Rm - 61 / 32 ≤ p.2) ∧
      (1 ≤ u₂ → u₂ ≤ 9 / 8 → Rm - 61 / 32 ≤ p.1 ∧ p.1 ≤ Rm - 15 / 8 ∧ p.2 = Rm + R) ∧
      (1 < u₂ → p.1 < Rm - 15 / 8 ∧ p.2 = Rm + R) ∧
      (-9 / 8 ≤ u₂ → u₂ ≤ -1 → Rm - 61 / 32 ≤ p.2 ∧ p.2 ≤ Rm - 15 / 8 ∧ p.1 = Rm + R) ∧
      (u₂ < -1 → p.2 < Rm - 15 / 8 ∧ p.1 = Rm + R) := by
    intro u₁ u₂ hu₁ p R
    have hR_bd := (hlHexRad_bounds u₁).2.2.1 hu₁
    let G : ℝ := R + 15 / 8
    have hG1 : 1 < G := by dsimp [G]; linarith [hR_bd.1]
    have hG7 : G < 7 := by dsimp [G]; linarith [hR_bd.2]
    obtain ⟨hPsi0, hPsiInvG, hPsiLeft, _⟩ := hlHexPsi_props hG1 hG7
    have hp_def : p = (Rm - 15 / 8 + lHexPsiFwd G (max 0 u₂),
                       Rm - 15 / 8 + lHexPsiFwd G (max 0 (-u₂))) := rfl
    have hm_p_nonneg : 0 ≤ max 0 u₂ := le_max_left _ _
    have hm_m_nonneg : 0 ≤ max 0 (-u₂) := le_max_left _ _
    have hLp := hPsiLeft (max 0 u₂) hm_p_nonneg
    have hLm := hPsiLeft (max 0 (-u₂)) hm_m_nonneg
    have hMax_and_Inv : max p.1 p.2 = Rm + R ∧ lHexInv2D Rm p.1 p.2 = (u₁, u₂) := by
      rcases le_total 0 u₂ with hu₂ | hu₂
      · have hp1 : p.1 = Rm - 15 / 8 + lHexPsiFwd G u₂ := by
          rw [hp_def]; dsimp; rw [max_eq_right hu₂]
        have hp2 : p.2 = Rm + R := by
          rw [hp_def]; dsimp; rw [max_eq_left (by linarith : -u₂ ≤ 0), hPsi0]; dsimp [G]; ring
        have hG_def : G = R + 15 / 8 := rfl
        have hpsi_le : lHexPsiFwd G u₂ ≤ G := (hPsiLeft u₂ hu₂).1
        have hle : p.1 ≤ p.2 := by rw [hp1, hp2]; linarith [hpsi_le, hG_def]
        have hmax_p : max p.1 p.2 = Rm + R := by rw [max_eq_right hle, hp2]
        refine ⟨hmax_p, ?_⟩
        dsimp only [lHexInv2D]
        have hmaxX : max (p.1 - Rm) (p.2 - Rm) = R := by
          rw [max_eq_right (by linarith : p.1 - Rm ≤ p.2 - Rm), hp2]; ring
        have hX1 : p.1 - Rm + 15 / 8 = lHexPsiFwd G u₂ := by rw [hp1]; ring
        have hX2 : p.2 - Rm + 15 / 8 = G := by rw [hp2]; dsimp [G]; ring
        rw [hmaxX, hlHexRad_left, hX1, hX2]
        change (u₁, max 0 (lHexPsiInv G (lHexPsiFwd G u₂)) - max 0 (lHexPsiInv G G)) = (u₁, u₂)
        rw [(hPsiLeft u₂ hu₂).2.1, hPsiInvG, max_eq_right hu₂, max_eq_left (le_refl 0), sub_zero]
      · have hmu₂ : 0 ≤ -u₂ := by linarith
        have hp1 : p.1 = Rm + R := by
          rw [hp_def]; dsimp; rw [max_eq_left hu₂, hPsi0]; dsimp [G]; ring
        have hp2 : p.2 = Rm - 15 / 8 + lHexPsiFwd G (-u₂) := by
          rw [hp_def]; dsimp; rw [max_eq_right hmu₂]
        have hG_def : G = R + 15 / 8 := rfl
        have hpsi_le : lHexPsiFwd G (-u₂) ≤ G := (hPsiLeft (-u₂) hmu₂).1
        have hle : p.2 ≤ p.1 := by rw [hp1, hp2]; linarith [hpsi_le, hG_def]
        have hmax_p : max p.1 p.2 = Rm + R := by rw [max_eq_left hle, hp1]
        refine ⟨hmax_p, ?_⟩
        dsimp only [lHexInv2D]
        have hmaxX : max (p.1 - Rm) (p.2 - Rm) = R := by
          rw [max_eq_left (by linarith : p.2 - Rm ≤ p.1 - Rm), hp1]; ring
        have hX1 : p.1 - Rm + 15 / 8 = G := by rw [hp1]; dsimp [G]; ring
        have hX2 : p.2 - Rm + 15 / 8 = lHexPsiFwd G (-u₂) := by rw [hp2]; ring
        rw [hmaxX, hlHexRad_left, hX1, hX2]
        change (u₁, max 0 (lHexPsiInv G G) - max 0 (lHexPsiInv G (lHexPsiFwd G (-u₂)))) = (u₁, u₂)
        rw [hPsiInvG, (hPsiLeft (-u₂) hmu₂).2.1, max_eq_left (le_refl 0), max_eq_right hmu₂]; ext <;> ring
    refine ⟨hMax_and_Inv.1, hMax_and_Inv.2,
      fun h => ?_, fun h => ?_, fun h => ?_,
      fun h1 h98 => ?_, fun h1 => ?_, fun h98 h1 => ?_, fun h1 => ?_⟩
    · rcases abs_le.mp h with ⟨hlo, hhi⟩
      have h1 := hLp.2.2.1 (max_le (by norm_num) hhi)
      have h2 := hLm.2.2.1 (max_le (by norm_num) (by linarith))
      rw [hp_def]; exact ⟨by dsimp; linarith, by dsimp; linarith⟩
    · rcases abs_lt.mp h with ⟨hlo, hhi⟩
      have h1 := hLp.2.2.2.1 (max_lt (by norm_num) hhi)
      have h2 := hLm.2.2.2.1 (max_lt (by norm_num) (by linarith))
      rw [hp_def]; exact ⟨by dsimp; linarith, by dsimp; linarith⟩
    · rcases abs_le.mp h with ⟨hlo, hhi⟩
      have hb_p : -1 / 32 ≤ lHexPsiFwd G (max 0 u₂) := by
        rcases le_total (max 0 u₂) 1 with c | c
        · linarith [hLp.2.2.1 c]
        · exact (hLp.2.2.2.2.1 c (max_le (by norm_num) hhi)).1
      have hb_m : -1 / 32 ≤ lHexPsiFwd G (max 0 (-u₂)) := by
        rcases le_total (max 0 (-u₂)) 1 with c | c
        · linarith [hLm.2.2.1 c]
        · exact (hLm.2.2.2.2.1 c (max_le (by norm_num) (by linarith))).1
      rw [hp_def]; exact ⟨by dsimp; linarith, by dsimp; linarith⟩
    · have hm1 : max 0 u₂ = u₂ := max_eq_right (by linarith)
      have hm2 : max 0 (-u₂) = 0 := max_eq_left (by linarith)
      have hb := (hPsiLeft u₂ (by linarith)).2.2.2.2.1 h1 h98
      rw [hp_def]; dsimp; rw [hm1, hm2, hPsi0]
      exact ⟨by linarith [hb.1], by linarith [hb.2], by dsimp [G]; ring⟩
    · have hm1 : max 0 u₂ = u₂ := max_eq_right (by linarith)
      have hm2 : max 0 (-u₂) = 0 := max_eq_left (by linarith)
      have hb := (hPsiLeft u₂ (by linarith)).2.2.2.2.2 h1
      rw [hp_def]; dsimp; rw [hm1, hm2, hPsi0]
      exact ⟨by linarith, by dsimp [G]; ring⟩
    · have hm1 : max 0 u₂ = 0 := max_eq_left (by linarith)
      have hm2 : max 0 (-u₂) = -u₂ := max_eq_right (by linarith)
      have hb := (hPsiLeft (-u₂) (by linarith)).2.2.2.2.1 (by linarith) (by linarith)
      rw [hp_def]; dsimp; rw [hm1, hm2, hPsi0]
      exact ⟨by linarith [hb.1], by linarith [hb.2], by dsimp [G]; ring⟩
    · have hm1 : max 0 u₂ = 0 := max_eq_left (by linarith)
      have hm2 : max 0 (-u₂) = -u₂ := max_eq_right (by linarith)
      have hb := (hPsiLeft (-u₂) (by linarith)).2.2.2.2.2 (by linarith)
      rw [hp_def]; dsimp; rw [hm1, hm2, hPsi0]
      exact ⟨by linarith, by dsimp [G]; ring⟩

  have hlHex2D_right : ∀ {y₁ y₂ : ℝ},
      Rm - 15 / 8 ≤ y₁ → Rm - 15 / 8 ≤ y₂ → Rm ≤ max y₁ y₂ → max y₁ y₂ ≤ Rm + 4 →
      let q := lHexInv2D Rm y₁ y₂
      |q.1| ≤ 1 ∧ |q.2| ≤ 1 ∧ lHexFwd2D Rm q.1 q.2 = (y₁, y₂) := by
    intro y₁ y₂ hy₁ hy₂ hmax_lo hmax_hi q
    let X₁ : ℝ := y₁ - Rm
    let X₂ : ℝ := y₂ - Rm
    let R : ℝ := max X₁ X₂
    have hR_eq : max y₁ y₂ - Rm = R := by
      rcases le_total y₁ y₂ with hle | hle
      · rw [max_eq_right hle]; dsimp [R, X₁, X₂]; rw [max_eq_right (by linarith)]
      · rw [max_eq_left hle]; dsimp [R, X₁, X₂]; rw [max_eq_left (by linarith)]
    have hR0 : 0 ≤ R := by linarith
    have hR4 : R ≤ 4 := by linarith
    let G : ℝ := R + 15 / 8
    have hG1 : 1 < G := by dsimp [G]; linarith
    have hG7 : G < 7 := by dsimp [G]; linarith
    obtain ⟨hPsi0, hPsiInvG, _, hPsiRight⟩ := hlHexPsi_props hG1 hG7
    have hq1_cube : |q.1| ≤ 1 := hlHexRadInv_cube hR0 hR4
    have hq1_fwd : lHexRadFwd q.1 = R := hlHexRad_right R
    rcases le_total y₁ y₂ with hle | hle
    · have hR_X2 : R = X₂ := max_eq_right (by dsimp [X₁, X₂]; linarith)
      have hψ1_0 : 0 ≤ X₁ + 15 / 8 := by dsimp [X₁]; linarith
      have hψ1_G : X₁ + 15 / 8 ≤ G := by dsimp [G]; rw [hR_X2]; dsimp [X₁, X₂]; linarith
      have hψ2_G : X₂ + 15 / 8 = G := by dsimp [G]; rw [hR_X2]
      obtain ⟨hs1_0, hs1_1, hs1_fwd⟩ := hPsiRight (X₁ + 15 / 8) hψ1_0 hψ1_G
      have hq2_eq : q.2 = lHexPsiInv G (X₁ + 15 / 8) := by
        dsimp only [q, lHexInv2D]
        change max 0 (lHexPsiInv G (X₁ + 15 / 8)) - max 0 (lHexPsiInv G (X₂ + 15 / 8)) = _
        rw [hψ2_G, hPsiInvG, max_eq_right hs1_0, max_eq_left (le_refl 0), sub_zero]
      refine ⟨hq1_cube, ?_, ?_⟩
      · rw [hq2_eq]; exact abs_le.mpr ⟨by linarith, hs1_1⟩
      · dsimp only [lHexFwd2D]
        rw [hq1_fwd, hq2_eq, max_eq_right hs1_0, max_eq_left (by linarith : -lHexPsiInv G (X₁ + 15 / 8) ≤ 0)]
        change (Rm - 15 / 8 + lHexPsiFwd G (lHexPsiInv G (X₁ + 15 / 8)),
                Rm - 15 / 8 + lHexPsiFwd G 0) = (y₁, y₂)
        rw [hs1_fwd, hPsi0]; dsimp [X₁, G]; rw [hR_X2]; dsimp [X₂]; ext <;> ring
    · have hR_X1 : R = X₁ := max_eq_left (by dsimp [X₁, X₂]; linarith)
      have hψ2_0 : 0 ≤ X₂ + 15 / 8 := by dsimp [X₂]; linarith
      have hψ2_G : X₂ + 15 / 8 ≤ G := by dsimp [G]; rw [hR_X1]; dsimp [X₁, X₂]; linarith
      have hψ1_G : X₁ + 15 / 8 = G := by dsimp [G]; rw [hR_X1]
      obtain ⟨hs2_0, hs2_1, hs2_fwd⟩ := hPsiRight (X₂ + 15 / 8) hψ2_0 hψ2_G
      have hq2_eq : q.2 = -lHexPsiInv G (X₂ + 15 / 8) := by
        dsimp only [q, lHexInv2D]
        change max 0 (lHexPsiInv G (X₁ + 15 / 8)) - max 0 (lHexPsiInv G (X₂ + 15 / 8)) = _
        rw [hψ1_G, hPsiInvG, max_eq_left (le_refl 0), max_eq_right hs2_0, zero_sub]
      refine ⟨hq1_cube, ?_, ?_⟩
      · rw [hq2_eq, abs_neg]; exact abs_le.mpr ⟨by linarith, hs2_1⟩
      · dsimp only [lHexFwd2D]
        rw [hq1_fwd, hq2_eq, max_eq_left (by linarith : -lHexPsiInv G (X₂ + 15 / 8) ≤ 0),
            neg_neg, max_eq_right hs2_0]
        change (Rm - 15 / 8 + lHexPsiFwd G 0,
                Rm - 15 / 8 + lHexPsiFwd G (lHexPsiInv G (X₂ + 15 / 8))) = (y₁, y₂)
        rw [hPsi0, hs2_fwd]; dsimp [X₂, G]; rw [hR_X1]; dsimp [X₁]; ext <;> ring

  
  let UnrotBlk : Fin (2 * m) → Set R3 := fun k =>
    if k.val + 1 < 2 * m then
      let ck : ℝ := -Rm + (4 * k.val : ℝ) + 2
      {y : R3 | |y 0| ≤ c₁ ∧ Rm ≤ y 1 ∧ y 1 ≤ Rm + 4 ∧ ck + 1 / 8 ≤ y 2 ∧ y 2 ≤ ck + 31 / 8}
    else
      {y : R3 | |y 0| ≤ c₁ ∧ Rm - 15 / 8 ≤ y 1 ∧ Rm - 15 / 8 ≤ y 2 ∧
        Rm ≤ max (y 1) (y 2) ∧ max (y 1) (y 2) ≤ Rm + 4}

  let UnrotOpenBlk : Fin (2 * m) → Set R3 := fun k =>
    if k.val + 1 < 2 * m then
      let ck : ℝ := -Rm + (4 * k.val : ℝ) + 2
      {y : R3 | |y 0| < c₁ ∧ Rm < y 1 ∧ y 1 < Rm + 4 ∧ ck + 1 / 8 < y 2 ∧ y 2 < ck + 31 / 8}
    else
      {y : R3 | |y 0| < c₁ ∧ Rm - 15 / 8 < y 1 ∧ Rm - 15 / 8 < y 2 ∧
        Rm < max (y 1) (y 2) ∧ max (y 1) (y 2) < Rm + 4}

  have hck_bounds : ∀ k : Fin (2 * m),
      -Rm + 2 ≤ -Rm + (4 * k.val : ℝ) + 2 ∧
      -Rm + (4 * k.val : ℝ) + 2 ≤ Rm - 2 ∧
      (k.val + 1 < 2 * m → -Rm + (4 * k.val : ℝ) + 2 ≤ Rm - 6) ∧
      (¬ (k.val + 1 < 2 * m) → -Rm + (4 * k.val : ℝ) + 2 = Rm - 2) := by
    intro k
    have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
    have hk_top : ((k.val + 1 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k.val + 1 ≤ 2 * m)
    push_cast at hk_top
    refine ⟨by linarith, by rw [hRm_def] at *; linarith, fun hlt => ?_, fun hnlt => ?_⟩
    · have hk_lt : ((k.val + 2 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k.val + 2 ≤ 2 * m)
      push_cast at hk_lt
      rw [hRm_def] at *; linarith
    · have hk_eq : k.val + 1 = 2 * m := by omega
      have hk_eqR : ((k.val + 1 : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) := by exact_mod_cast hk_eq
      push_cast at hk_eqR
      rw [hRm_def] at *; linarith

  have hPart_UnrotBlk : ∀ k : Fin (2 * m), ∃ cells_k : List PolyCell3,
      IsPolyCellPartition (UnrotBlk k) cells_k := by
    intro k
    by_cases hk : k.val + 1 < 2 * m
    · let ck : ℝ := -Rm + (4 * k.val : ℝ) + 2
      let a : R3 := BraidClosure.mkR3 (-c₁) Rm (ck + 1 / 8)
      let b : R3 := BraidClosure.mkR3 c₁ (Rm + 4) (ck + 31 / 8)
      have hLt : ∀ i : Fin 3, a i < b i := by
        intro i; fin_cases i <;> simp [a, b, BraidClosure.mkR3] <;> linarith
      have hEq : UnrotBlk k = closedBox3 a b := by
        dsimp only [UnrotBlk]; rw [if_pos hk]
        ext y
        simp only [closedBox3, Set.mem_setOf_eq]
        constructor
        · rintro ⟨hy0, hy1a, hy1b, hy2a, hy2b⟩ i
          rcases abs_le.mp hy0 with ⟨h0a, h0b⟩
          fin_cases i <;> simp [a, b, ck, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
        · intro h
          have h0 := h 0; have h1 := h 1; have h2 := h 2
          change -c₁ ≤ y 0 ∧ y 0 ≤ c₁ at h0
          change Rm ≤ y 1 ∧ y 1 ≤ Rm + 4 at h1
          change ck + 1 / 8 ≤ y 2 ∧ y 2 ≤ ck + 31 / 8 at h2
          exact ⟨abs_le.mpr h0, h1.1, h1.2, h2.1, h2.2⟩
      rw [hEq]
      exact ⟨_, hSingleBoxPart a b hLt⟩
    · let B₁ : Set R3 := closedBox3 (BraidClosure.mkR3 (-c₁) Rm (Rm - 15 / 8))
                                    (BraidClosure.mkR3 c₁ (Rm + 4) (Rm + 4))
      let B₂ : Set R3 := closedBox3 (BraidClosure.mkR3 (-c₁) (Rm - 15 / 8) Rm)
                                    (BraidClosure.mkR3 c₁ Rm (Rm + 4))
      have hLt₁ : ∀ i : Fin 3,
          (BraidClosure.mkR3 (-c₁) Rm (Rm - 15 / 8)) i < (BraidClosure.mkR3 c₁ (Rm + 4) (Rm + 4)) i := by
        intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> linarith
      have hLt₂ : ∀ i : Fin 3,
          (BraidClosure.mkR3 (-c₁) (Rm - 15 / 8) Rm) i < (BraidClosure.mkR3 c₁ Rm (Rm + 4)) i := by
        intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> linarith
      have hDisj : Disjoint (interior B₁) (interior B₂) := by
        rw [(hIntBox _ _ hLt₂).1, Set.disjoint_left]
        intro y hy₁ hy₂
        have h1 : Rm ≤ y 1 := ((interior_subset hy₁) 1).1
        have h2 : y 1 < Rm := (hy₂ 1).2
        linarith
      have hEq : UnrotBlk k = B₁ ∪ B₂ := by
        dsimp only [UnrotBlk]; rw [if_neg hk]
        ext y
        simp only [Set.mem_setOf_eq, Set.mem_union, B₁, B₂, closedBox3]
        constructor
        · rintro ⟨hy0, hy1, hy2, hmax_lo, hmax_hi⟩
          rcases abs_le.mp hy0 with ⟨h0a, h0b⟩
          have hy1_hi : y 1 ≤ Rm + 4 := le_trans (le_max_left _ _) hmax_hi
          have hy2_hi : y 2 ≤ Rm + 4 := le_trans (le_max_right _ _) hmax_hi
          by_cases hc1 : Rm ≤ y 1
          · left
            intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
          · right
            have hy2_lo : Rm ≤ y 2 := (le_max_iff.mp hmax_lo).resolve_left hc1
            intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
        · rintro (h1 | h2)
          · have p0 := h1 0; have p1 := h1 1; have p2 := h1 2
            change -c₁ ≤ y 0 ∧ y 0 ≤ c₁ at p0
            change Rm ≤ y 1 ∧ y 1 ≤ Rm + 4 at p1
            change Rm - 15 / 8 ≤ y 2 ∧ y 2 ≤ Rm + 4 at p2
            exact ⟨abs_le.mpr p0, by linarith, p2.1,
              le_trans p1.1 (le_max_left _ _), max_le p1.2 p2.2⟩
          · have p0 := h2 0; have p1 := h2 1; have p2 := h2 2
            change -c₁ ≤ y 0 ∧ y 0 ≤ c₁ at p0
            change Rm - 15 / 8 ≤ y 1 ∧ y 1 ≤ Rm at p1
            change Rm ≤ y 2 ∧ y 2 ≤ Rm + 4 at p2
            exact ⟨abs_le.mpr p0, p1.1, by linarith,
              le_trans p2.1 (le_max_right _ _), max_le (by linarith) p2.2⟩
      rw [hEq]
      exact ⟨_, hAppendPart hDisj (hSingleBoxPart _ _ hLt₁) (hSingleBoxPart _ _ hLt₂)⟩

  
  have hChart_left_98 : ∀ (s : Fin 4) (k : Fin (2 * m)) (u : R3),
      u ∈ closedCube3 (9 / 8) →
      spcBlockChartInv m c₁ δ_x Rm s k (spcBlockChartFwd m c₁ δ_x Rm s k u) = u := by
    intro s k u hu
    have hu0 : |u 0| ≤ 9 / 8 := hu 0
    have hu1 : |u 1| ≤ 9 / 8 := hu 1
    by_cases hk : k.val + 1 < 2 * m
    · dsimp only [spcBlockChartFwd, spcBlockChartInv]
      rw [if_pos hk, if_pos hk, hRot_left]
      ext i; fin_cases i <;> dsimp [BraidClosure.mkR3]
      · exact hScale_left (u 0) hc₁_pos hδx_pos
      · have hsub : Rm + lHexRadFwd (u 1) - Rm = lHexRadFwd (u 1) := by ring
        rw [hsub, hlHexRad_left]
      · have hsub : -Rm + (4 * k.val : ℝ) + 2 + 2 + sScaleCoord (15 / 8) (1 / 32) (u 2) -
            (-Rm + (4 * k.val : ℝ) + 2 + 2) = sScaleCoord (15 / 8) (1 / 32) (u 2) := by ring
        rw [hsub]
        exact hScale_left (u 2) (by norm_num) (by norm_num)
    · dsimp only [spcBlockChartFwd, spcBlockChartInv]
      rw [if_neg hk, if_neg hk, hRot_left]
      have h2d := (hlHex2D_fwd_props hu1 (u₂ := u 2)).2.1
      ext i; fin_cases i <;> dsimp [BraidClosure.mkR3]
      · exact hScale_left (u 0) hc₁_pos hδx_pos
      · exact congrArg Prod.fst h2d
      · exact congrArg Prod.snd h2d

  have hChart_fwd_cube1 : ∀ (s : Fin 4) (k : Fin (2 * m)) (u : R3),
      u ∈ closedCube3 1 → spcBlockChartFwd m c₁ δ_x Rm s k u ∈ rot90XY s.val '' UnrotBlk k := by
    intro s k u hu
    have hu0 : |u 0| ≤ 1 := hu 0
    have hu1 : |u 1| ≤ 1 := hu 1
    have hu2 : |u 2| ≤ 1 := hu 2
    have hx0 : |sScaleCoord c₁ δ_x (u 0)| ≤ c₁ := by
      rw [hScale_id hc₁_pos hu0, abs_mul, abs_of_pos hc₁_pos]; nlinarith [abs_nonneg (u 0)]
    have hR := (hlHexRad_bounds (u 1)).1 hu1
    by_cases hk : k.val + 1 < 2 * m
    · dsimp only [spcBlockChartFwd, UnrotBlk]; rw [if_pos hk, if_pos hk]
      refine ⟨_, ?_, rfl⟩
      have hs2 : |sScaleCoord (15 / 8) (1 / 32) (u 2)| ≤ 15 / 8 := by
        rw [hScale_id (by norm_num) hu2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 8)]
        nlinarith [abs_nonneg (u 2)]
      rcases abs_le.mp hs2 with ⟨hs2a, hs2b⟩
      dsimp [BraidClosure.mkR3]
      exact ⟨hx0, by linarith, by linarith, by linarith, by linarith⟩
    · dsimp only [spcBlockChartFwd, UnrotBlk]; rw [if_neg hk, if_neg hk]
      refine ⟨_, ?_, rfl⟩
      have hu1_98 : |u 1| ≤ 9 / 8 := le_trans hu1 (by norm_num)
      have h2d := hlHex2D_fwd_props hu1_98 (u₂ := u 2)
      have hp_lo := h2d.2.2.1 hu2
      dsimp [BraidClosure.mkR3]
      exact ⟨hx0, hp_lo.1, hp_lo.2, by rw [h2d.1]; linarith, by rw [h2d.1]; linarith⟩

  have hChart_right_Unrot : ∀ (s : Fin 4) (k : Fin (2 * m)) (y : R3),
      y ∈ UnrotBlk k →
      let x := rot90XY s.val y
      spcBlockChartInv m c₁ δ_x Rm s k x ∈ closedCube3 1 ∧
      spcBlockChartFwd m c₁ δ_x Rm s k (spcBlockChartInv m c₁ δ_x Rm s k x) = x := by
    intro s k y hy x
    by_cases hk : k.val + 1 < 2 * m
    · dsimp only [UnrotBlk] at hy; rw [if_pos hk] at hy
      rcases hy with ⟨hy0, hy1a, hy1b, hy2a, hy2b⟩
      let ck : ℝ := -Rm + (4 * k.val : ℝ) + 2
      have h0 := hScale_right (y 0) hc₁_pos hδx_pos
      have hy2_abs : |y 2 - (ck + 2)| ≤ 15 / 8 := abs_le.mpr ⟨by dsimp [ck]; linarith, by dsimp [ck]; linarith⟩
      have h2 := hScale_right (L := 15 / 8) (δ := 1 / 32) (y 2 - (ck + 2)) (by norm_num) (by norm_num)
      have hu_eq : spcBlockChartInv m c₁ δ_x Rm s k x =
          BraidClosure.mkR3 (sScaleCoordInv c₁ δ_x (y 0))
            (lHexRadInv (y 1 - Rm))
            (sScaleCoordInv (15 / 8) (1 / 32) (y 2 - (ck + 2))) := by
        dsimp only [spcBlockChartInv, x]; rw [hRot_left, if_pos hk]
      rw [hu_eq]
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i <;> dsimp [BraidClosure.mkR3]
        · exact h0.2 hy0
        · exact hlHexRadInv_cube (by linarith) (by linarith)
        · exact h2.2 hy2_abs
      · dsimp only [spcBlockChartFwd]; rw [if_pos hk]
        dsimp only [x]
        congr 1
        ext i; fin_cases i <;> dsimp [BraidClosure.mkR3]
        · exact h0.1
        · rw [hlHexRad_right]; ring
        · change ck + 2 + sScaleCoord (15 / 8) (1 / 32)
            (sScaleCoordInv (15 / 8) (1 / 32) (y 2 - (ck + 2))) = y 2
          rw [h2.1]; ring
    · dsimp only [UnrotBlk] at hy; rw [if_neg hk] at hy
      rcases hy with ⟨hy0, hy1, hy2, hmax_lo, hmax_hi⟩
      have h0 := hScale_right (y 0) hc₁_pos hδx_pos
      have h2d := hlHex2D_right hy1 hy2 hmax_lo hmax_hi
      have hu_eq : spcBlockChartInv m c₁ δ_x Rm s k x =
          BraidClosure.mkR3 (sScaleCoordInv c₁ δ_x (y 0))
            (lHexInv2D Rm (y 1) (y 2)).1 (lHexInv2D Rm (y 1) (y 2)).2 := by
        dsimp only [spcBlockChartInv, x]; rw [hRot_left, if_neg hk]
      rw [hu_eq]
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i <;> dsimp [BraidClosure.mkR3]
        · exact h0.2 hy0
        · exact h2d.1
        · exact h2d.2.1
      · dsimp only [spcBlockChartFwd]; rw [if_neg hk]
        dsimp only [x]
        congr 1
        ext i; fin_cases i <;> dsimp [BraidClosure.mkR3]
        · exact h0.1
        · exact congrArg Prod.fst h2d.2.2
        · exact congrArg Prod.snd h2d.2.2

  have hP_eq_Unrot : ∀ (s : Fin 4) (k : Fin (2 * m)),
      P s k = rot90XY s.val '' UnrotBlk k := by
    intro s k
    apply Set.Subset.antisymm
    · rintro _ ⟨u, hu, rfl⟩
      exact hChart_fwd_cube1 s k u hu
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨hu1, hfwd⟩ := hChart_right_Unrot s k y hy
      exact ⟨_, hu1, hfwd⟩

  have hChart_open1_iff : ∀ (s : Fin 4) (k : Fin (2 * m)) (u : R3),
      u ∈ closedCube3 1 →
      (u ∈ openCube3 1 ↔ spcBlockChartFwd m c₁ δ_x Rm s k u ∈ rot90XY s.val '' UnrotOpenBlk k) := by
    intro s k u hu
    have hu0 : |u 0| ≤ 1 := hu 0
    have hu1 : |u 1| ≤ 1 := hu 1
    have hu2 : |u 2| ≤ 1 := hu 2
    have hu1_98 : |u 1| ≤ 9 / 8 := le_trans hu1 (by norm_num)
    constructor
    · intro hop
      have o0 : |u 0| < 1 := hop 0
      have o1 : |u 1| < 1 := hop 1
      have o2 : |u 2| < 1 := hop 2
      have hx0 : |sScaleCoord c₁ δ_x (u 0)| < c₁ := by
        rw [hScale_id hc₁_pos hu0, abs_mul, abs_of_pos hc₁_pos]; nlinarith [abs_nonneg (u 0)]
      have hR := (hlHexRad_bounds (u 1)).2.1 o1
      by_cases hk : k.val + 1 < 2 * m
      · dsimp only [spcBlockChartFwd, UnrotOpenBlk]; rw [if_pos hk, if_pos hk]
        refine ⟨_, ?_, rfl⟩
        have hs2 : |sScaleCoord (15 / 8) (1 / 32) (u 2)| < 15 / 8 := by
          rw [hScale_id (by norm_num) hu2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 8)]
          nlinarith [abs_nonneg (u 2)]
        rcases abs_lt.mp hs2 with ⟨hs2a, hs2b⟩
        dsimp [BraidClosure.mkR3]
        exact ⟨hx0, by linarith, by linarith, by linarith, by linarith⟩
      · dsimp only [spcBlockChartFwd, UnrotOpenBlk]; rw [if_neg hk, if_neg hk]
        refine ⟨_, ?_, rfl⟩
        have h2d := hlHex2D_fwd_props hu1_98 (u₂ := u 2)
        have hp_lt := h2d.2.2.2.1 o2
        dsimp [BraidClosure.mkR3]
        exact ⟨hx0, hp_lt.1, hp_lt.2, by rw [h2d.1]; linarith, by rw [h2d.1]; linarith⟩
    · rintro ⟨y, hy_open, hy_eq⟩
      by_cases hk : k.val + 1 < 2 * m
      · dsimp only [spcBlockChartFwd] at hy_eq; rw [if_pos hk] at hy_eq
        have hy_mk := congrArg (rot90XY (4 - s.val % 4)) hy_eq
        rw [hRot_left, hRot_left] at hy_mk
        dsimp only [UnrotOpenBlk] at hy_open; rw [if_pos hk] at hy_open
        rcases hy_open with ⟨hy0, hy1a, hy1b, hy2a, hy2b⟩
        rw [hy_mk] at hy0 hy1a hy1b hy2a hy2b
        dsimp [BraidClosure.mkR3] at hy0 hy1a hy1b hy2a hy2b
        intro i; fin_cases i
        · change |u 0| < 1
          rw [hScale_id hc₁_pos hu0, abs_mul, abs_of_pos hc₁_pos] at hy0
          nlinarith [abs_nonneg (u 0)]
        · change |u 1| < 1
          rcases abs_le.mp hu1 with ⟨hlo, hhi⟩
          rw [hlHexRadFwd_mid hlo hhi] at hy1a hy1b
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
        · change |u 2| < 1
          rw [hScale_id (by norm_num) hu2] at hy2a hy2b
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · dsimp only [spcBlockChartFwd] at hy_eq; rw [if_neg hk] at hy_eq
        have hy_mk := congrArg (rot90XY (4 - s.val % 4)) hy_eq
        rw [hRot_left, hRot_left] at hy_mk
        dsimp only [UnrotOpenBlk] at hy_open; rw [if_neg hk] at hy_open
        rcases hy_open with ⟨hy0, hy1, hy2, hmax_lo, hmax_hi⟩
        rw [hy_mk] at hy0 hy1 hy2 hmax_lo hmax_hi
        dsimp [BraidClosure.mkR3] at hy0 hy1 hy2 hmax_lo hmax_hi
        have h2d := hlHex2D_fwd_props hu1_98 (u₂ := u 2)
        rw [h2d.1] at hmax_lo hmax_hi
        intro i; fin_cases i
        · change |u 0| < 1
          rw [hScale_id hc₁_pos hu0, abs_mul, abs_of_pos hc₁_pos] at hy0
          nlinarith [abs_nonneg (u 0)]
        · change |u 1| < 1
          rcases abs_le.mp hu1 with ⟨hlo, hhi⟩
          rw [hlHexRadFwd_mid hlo hhi] at hmax_lo hmax_hi
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
        · change |u 2| < 1
          by_contra hnot
          have habs1 : |u 2| = 1 := le_antisymm hu2 (not_lt.mp hnot)
          rcases eq_or_eq_neg_of_abs_eq habs1 with hp | hn
          · have hb := h2d.2.2.2.2.2.1 (by linarith) (by linarith)
            linarith [hb.2.1]
          · have hb := h2d.2.2.2.2.2.2.2.1 (by linarith) (by linarith)
            linarith [hb.2.1]

  have hPbdry_eq_Unrot : ∀ (s : Fin 4) (k : Fin (2 * m)),
      P_bdry s k = rot90XY s.val '' (UnrotBlk k \ UnrotOpenBlk k) := by
    intro s k
    apply Set.Subset.antisymm
    · rintro _ ⟨u, ⟨hu_cl, hu_nop⟩, rfl⟩
      obtain ⟨y, hy_blk, hy_eq⟩ := hChart_fwd_cube1 s k u hu_cl
      refine ⟨y, ⟨hy_blk, fun hy_open => hu_nop ?_⟩, hy_eq⟩
      exact (hChart_open1_iff s k u hu_cl).mpr ⟨y, hy_open, hy_eq⟩
    · rintro _ ⟨y, ⟨hy_blk, hy_nop⟩, rfl⟩
      obtain ⟨hu_cl, hfwd⟩ := hChart_right_Unrot s k y hy_blk
      refine ⟨_, ⟨hu_cl, fun hu_op => ?_⟩, hfwd⟩
      obtain ⟨y', hy'_op, hy'_eq⟩ := (hChart_open1_iff s k _ hu_cl).mp hu_op
      rw [hfwd] at hy'_eq
      have hyy' : y = y' := by
        have h := congrArg (rot90XY (4 - s.val % 4)) hy'_eq
        rw [hRot_left, hRot_left] at h
        exact h.symm
      exact hy_nop (hyy' ▸ hy'_op)

  have hConj1 : ∀ (s : Fin 4) (k : Fin (2 * m)),
      IsPiecewiseAffineMapOn (closedCube3 (9 / 8)) (spcBlockChartFwd m c₁ δ_x Rm s k) ∧
      IsPiecewiseAffineMapOn (closedCube3 (9 / 8) \ openCube3 1) (spcBlockChartFwd m c₁ δ_x Rm s k) ∧
      IsPiecewiseAffineMapOn (P s k) (spcBlockChartInv m c₁ δ_x Rm s k) ∧
      IsClosed (P s k) ∧
      (∀ u ∈ closedCube3 (9 / 8),
        spcBlockChartInv m c₁ δ_x Rm s k (spcBlockChartFwd m c₁ δ_x Rm s k u) = u) ∧
      (∀ x ∈ P s k,
        spcBlockChartInv m c₁ δ_x Rm s k x ∈ closedCube3 1 ∧
        spcBlockChartFwd m c₁ δ_x Rm s k (spcBlockChartInv m c₁ δ_x Rm s k x) = x) ∧
      (∀ u ∈ closedCube3 (9 / 8) \ openCube3 1,
        spcBlockChartFwd m c₁ δ_x Rm s k u ∈ spcExtCollarDom m c₁ δ_x Rm) ∧
      (∀ u ∈ closedCube3 (9 / 8) \ closedCube3 1,
        spcBlockChartFwd m c₁ δ_x Rm s k u ∉ D_m \ U_all) := by
    intro s k
    
    have hPA_fwd_X : ∀ {X : Set R3} {cells_X : List PolyCell3},
        IsPolyCellPartition X cells_X →
        IsPiecewiseAffineMapOn X (spcBlockChartFwd m c₁ δ_x Rm s k) := by
      intro X cells_X hPartX
      have hg0 : IsGlobalPA (fun u : R3 => sScaleCoord c₁ δ_x (u 0)) :=
        hGPA_sScaleCoord c₁ δ_x (hGPA_coord 0)
      by_cases hk : k.val + 1 < 2 * m
      · let ck : ℝ := -Rm + (4 * k.val : ℝ) + 2
        have hg1 : IsGlobalPA (fun u : R3 => Rm + lHexRadFwd (u 1)) :=
          hGPA_add (hGPA_const Rm) (hGPA_lHexRadFwd (hGPA_coord 1))
        have hg2 : IsGlobalPA (fun u : R3 => ck + 2 + sScaleCoord (15 / 8) (1 / 32) (u 2)) :=
          hGPA_add (hGPA_const (ck + 2)) (hGPA_sScaleCoord (15 / 8) (1 / 32) (hGPA_coord 2))
        have hUnrot := hGPA_mk X cells_X _ _ _ hPartX hg0 hg1 hg2
        have hRot := hPostcompPA s.val hUnrot
        refine hPA_congr (fun u _ => ?_) hRot
        dsimp only [spcBlockChartFwd, Function.comp_apply]; rw [if_pos hk]
      · let gG : R3 → ℝ := fun u => lHexRadFwd (u 1) + 15 / 8
        have hgG : IsGlobalPA gG := hGPA_add (hGPA_lHexRadFwd (hGPA_coord 1)) (hGPA_const (15 / 8))
        have hg1 : IsGlobalPA (fun u : R3 => Rm - 15 / 8 + lHexPsiFwd (gG u) (max 0 (u 2))) :=
          hGPA_add (hGPA_const (Rm - 15 / 8))
            (hGPA_lHexPsiFwd hgG (hGPA_max (hGPA_const 0) (hGPA_coord 2)))
        have hg2 : IsGlobalPA (fun u : R3 => Rm - 15 / 8 + lHexPsiFwd (gG u) (max 0 (-u 2))) :=
          hGPA_add (hGPA_const (Rm - 15 / 8))
            (hGPA_lHexPsiFwd hgG (hGPA_max (hGPA_const 0) (hGPA_neg (hGPA_coord 2))))
        have hUnrot := hGPA_mk X cells_X _ _ _ hPartX hg0 hg1 hg2
        have hRot := hPostcompPA s.val hUnrot
        refine hPA_congr (fun u _ => ?_) hRot
        dsimp only [spcBlockChartFwd, Function.comp_apply]; rw [if_neg hk]; rfl
    have hPA_98 : IsPiecewiseAffineMapOn (closedCube3 (9 / 8)) (spcBlockChartFwd m c₁ δ_x Rm s k) :=
      hPA_fwd_X hPart_Cube98
    obtain ⟨cells_col, hPart_col⟩ := hPart_Collar98
    have hPA_col : IsPiecewiseAffineMapOn (closedCube3 (9 / 8) \ openCube3 1)
        (spcBlockChartFwd m c₁ δ_x Rm s k) := hPA_fwd_X hPart_col
    have hPA_inv : IsPiecewiseAffineMapOn (P s k) (spcBlockChartInv m c₁ δ_x Rm s k) := by
      have hRot_inner : ∀ (r : ℕ) (p x : R3),
          inner ℝ (rot90XY r p) x = inner ℝ p (rot90XY (4 - r % 4) x) := by
        intro r p x
        rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
        have hmod : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
        rcases hmod with h | h | h | h
        · have h' : (4 - r % 4) % 4 = 0 := by omega
          dsimp only [rot90XY]; rw [h', h, hRotXY_0, hRotXY_0]
        · have h' : (4 - r % 4) % 4 = 3 := by omega
          dsimp only [rot90XY]; rw [h', h, hRotXY_1, hRotXY_3]
          simp [rot90Once, BraidClosure.mkR3]; ring
        · have h' : (4 - r % 4) % 4 = 2 := by omega
          dsimp only [rot90XY]; rw [h', h, hRotXY_2, hRotXY_2]
          simp [rot90Once, BraidClosure.mkR3]
        · have h' : (4 - r % 4) % 4 = 1 := by omega
          dsimp only [rot90XY]; rw [h', h, hRotXY_3, hRotXY_1]
          simp [rot90Once, BraidClosure.mkR3]; ring
      have hRotCellSet : ∀ (r : ℕ) (H : PolyCell3),
          polyCellSet (H.map (fun q => (rot90XY r q.1, q.2))) = rot90XY r '' polyCellSet H := by
        intro r H
        ext x
        constructor
        · intro hx
          refine ⟨rot90XY (4 - r % 4) x, fun q hq => ?_, hRot_right r x⟩
          rw [← hRot_inner r q.1 x]
          exact hx (rot90XY r q.1, q.2) (List.mem_map.mpr ⟨q, hq, rfl⟩)
        · rintro ⟨y, hy, rfl⟩ p hp
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          dsimp only
          rw [hRot_inner r q.1 (rot90XY r y), hRot_left r y]
          exact hy q hq
      have hRotCellInt : ∀ (r : ℕ) (H : PolyCell3),
          interior (polyCellSet (H.map (fun q => (rot90XY r q.1, q.2)))) =
          rot90XY r '' interior (polyCellSet H) := by
        intro r H
        rw [hRotCellSet r H]
        have hHomeoEq : ∀ S : Set R3, rot90XY r '' S = ⇑(rot90Homeo r) '' S := fun _ => rfl
        rw [hHomeoEq, hHomeoEq, (rot90Homeo r).image_interior]
      obtain ⟨cells_k, hNonemp, hDisj, hUnion⟩ := hPart_UnrotBlk k
      let cells_P : List PolyCell3 :=
        cells_k.map (fun H => H.map (fun q => (rot90XY s.val q.1, q.2)))
      have hPart_P : IsPolyCellPartition (P s k) cells_P := by
        rw [hP_eq_Unrot]
        refine ⟨?_, ?_, ?_⟩
        · intro H' hH'
          obtain ⟨H, hH, rfl⟩ := List.mem_map.mp hH'
          rw [hRotCellInt]
          exact (hNonemp H hH).image _
        · intro i j hij
          have hi_lt : i.val < cells_k.length := by
            simpa [cells_P] using i.isLt
          have hj_lt : j.val < cells_k.length := by
            simpa [cells_P] using j.isLt
          have hij' : (⟨i.val, hi_lt⟩ : Fin cells_k.length) ≠ ⟨j.val, hj_lt⟩ := by
            intro heq
            exact hij (Fin.ext (Fin.mk.inj heq))
          change Disjoint (interior (polyCellSet (cells_P[i.val]'i.isLt)))
            (interior (polyCellSet (cells_P[j.val]'j.isLt)))
          dsimp only [cells_P]
          rw [List.getElem_map, List.getElem_map, hRotCellInt, hRotCellInt, Set.disjoint_left]
          rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hEq⟩
          have hy12 : y₁ = y₂ := by
            have h := congrArg (rot90XY (4 - s.val % 4)) hEq
            rw [hRot_left, hRot_left] at h
            exact h.symm
          subst hy12
          exact Set.disjoint_left.mp (hDisj ⟨i.val, hi_lt⟩ ⟨j.val, hj_lt⟩ hij') hy₁ hy₂
        · ext x
          constructor
          · rintro ⟨y, hy, rfl⟩
            rw [hUnion] at hy
            rcases hy with ⟨H, hH, hyH⟩
            refine ⟨H.map (fun q => (rot90XY s.val q.1, q.2)),
              List.mem_map.mpr ⟨H, hH, rfl⟩, ?_⟩
            rw [hRotCellSet]
            exact ⟨y, hyH, rfl⟩
          · rintro ⟨H', hH', hxH'⟩
            obtain ⟨H, hH, rfl⟩ := List.mem_map.mp hH'
            rw [hRotCellSet] at hxH'
            rcases hxH' with ⟨y, hyH, rfl⟩
            refine ⟨y, ?_, rfl⟩
            rw [hUnion]
            exact ⟨H, hH, hyH⟩
      let r_inv : ℕ := 4 - s.val % 4
      have hGPA_rot : ∀ i : Fin 3, IsGlobalPA (fun x : R3 => (rot90XY r_inv x) i) := by
        intro i
        have hmod : r_inv % 4 = 0 ∨ r_inv % 4 = 1 ∨ r_inv % 4 = 2 ∨ r_inv % 4 = 3 := by omega
        rcases hmod with h | h | h | h
        · have hEq : (fun x : R3 => (rot90XY r_inv x) i) = (fun x : R3 => x i) := by
            funext x; dsimp only [rot90XY]; rw [h]; rfl
          rw [hEq]; exact hGPA_coord i
        · fin_cases i
          · change IsGlobalPA (fun x : R3 => (rot90XY r_inv x) 0)
            have hEq : (fun x : R3 => (rot90XY r_inv x) 0) = (fun x : R3 => x 0) :=
              funext (hRot_0 r_inv)
            rw [hEq]; exact hGPA_coord 0
          · change IsGlobalPA (fun x : R3 => (rot90XY r_inv x) 1)
            have hEq : (fun x : R3 => (rot90XY r_inv x) 1) = (fun x : R3 => -x 2) := by
              funext x; dsimp only [rot90XY]; rw [h, hRotXY_1]; rfl
            rw [hEq]; exact hGPA_neg (hGPA_coord 2)
          · change IsGlobalPA (fun x : R3 => (rot90XY r_inv x) 2)
            have hEq : (fun x : R3 => (rot90XY r_inv x) 2) = (fun x : R3 => x 1) := by
              funext x; dsimp only [rot90XY]; rw [h, hRotXY_1]; rfl
            rw [hEq]; exact hGPA_coord 1
        · fin_cases i
          · change IsGlobalPA (fun x : R3 => (rot90XY r_inv x) 0)
            have hEq : (fun x : R3 => (rot90XY r_inv x) 0) = (fun x : R3 => x 0) :=
              funext (hRot_0 r_inv)
            rw [hEq]; exact hGPA_coord 0
          · change IsGlobalPA (fun x : R3 => (rot90XY r_inv x) 1)
            have hEq : (fun x : R3 => (rot90XY r_inv x) 1) = (fun x : R3 => -x 1) := by
              funext x; dsimp only [rot90XY]; rw [h, hRotXY_2]; rfl
            rw [hEq]; exact hGPA_neg (hGPA_coord 1)
          · change IsGlobalPA (fun x : R3 => (rot90XY r_inv x) 2)
            have hEq : (fun x : R3 => (rot90XY r_inv x) 2) = (fun x : R3 => -x 2) := by
              funext x; dsimp only [rot90XY]; rw [h, hRotXY_2]; rfl
            rw [hEq]; exact hGPA_neg (hGPA_coord 2)
        · fin_cases i
          · change IsGlobalPA (fun x : R3 => (rot90XY r_inv x) 0)
            have hEq : (fun x : R3 => (rot90XY r_inv x) 0) = (fun x : R3 => x 0) :=
              funext (hRot_0 r_inv)
            rw [hEq]; exact hGPA_coord 0
          · change IsGlobalPA (fun x : R3 => (rot90XY r_inv x) 1)
            have hEq : (fun x : R3 => (rot90XY r_inv x) 1) = (fun x : R3 => x 2) := by
              funext x; dsimp only [rot90XY]; rw [h, hRotXY_3]
              dsimp [rot90Once, BraidClosure.mkR3]; ring
            rw [hEq]; exact hGPA_coord 2
          · change IsGlobalPA (fun x : R3 => (rot90XY r_inv x) 2)
            have hEq : (fun x : R3 => (rot90XY r_inv x) 2) = (fun x : R3 => -x 1) := by
              funext x; dsimp only [rot90XY]; rw [h, hRotXY_3]; rfl
            rw [hEq]; exact hGPA_neg (hGPA_coord 1)
      have hi0 : IsGlobalPA (fun x : R3 => sScaleCoordInv c₁ δ_x ((rot90XY r_inv x) 0)) :=
        hGPA_sScaleCoordInv c₁ δ_x (hGPA_rot 0)
      by_cases hk : k.val + 1 < 2 * m
      · let ck : ℝ := -Rm + (4 * k.val : ℝ) + 2
        have hi1 : IsGlobalPA (fun x : R3 => lHexRadInv ((rot90XY r_inv x) 1 - Rm)) :=
          hGPA_lHexRadInv (hGPA_sub (hGPA_rot 1) (hGPA_const Rm))
        have hi2 : IsGlobalPA (fun x : R3 =>
            sScaleCoordInv (15 / 8) (1 / 32) ((rot90XY r_inv x) 2 - (ck + 2))) :=
          hGPA_sScaleCoordInv (15 / 8) (1 / 32) (hGPA_sub (hGPA_rot 2) (hGPA_const (ck + 2)))
        have hInvPA := hGPA_mk (P s k) cells_P _ _ _ hPart_P hi0 hi1 hi2
        refine hPA_congr (fun x _ => ?_) hInvPA
        dsimp only [spcBlockChartInv, r_inv]; rw [if_pos hk]
      · let gX₁ : R3 → ℝ := fun x => (rot90XY r_inv x) 1 - Rm
        let gX₂ : R3 → ℝ := fun x => (rot90XY r_inv x) 2 - Rm
        let gR : R3 → ℝ := fun x => max (gX₁ x) (gX₂ x)
        let gG : R3 → ℝ := fun x => gR x + 15 / 8
        have hgX₁ : IsGlobalPA gX₁ := hGPA_sub (hGPA_rot 1) (hGPA_const Rm)
        have hgX₂ : IsGlobalPA gX₂ := hGPA_sub (hGPA_rot 2) (hGPA_const Rm)
        have hgR : IsGlobalPA gR := hGPA_max hgX₁ hgX₂
        have hgG : IsGlobalPA gG := hGPA_add hgR (hGPA_const (15 / 8))
        have hi1 : IsGlobalPA (fun x : R3 => lHexRadInv (gR x)) := hGPA_lHexRadInv hgR
        have hi2 : IsGlobalPA (fun x : R3 =>
            max 0 (lHexPsiInv (gG x) (gX₁ x + 15 / 8)) -
            max 0 (lHexPsiInv (gG x) (gX₂ x + 15 / 8))) :=
          hGPA_sub
            (hGPA_max (hGPA_const 0) (hGPA_lHexPsiInv hgG (hGPA_add hgX₁ (hGPA_const (15 / 8)))))
            (hGPA_max (hGPA_const 0) (hGPA_lHexPsiInv hgG (hGPA_add hgX₂ (hGPA_const (15 / 8)))))
        have hInvPA := hGPA_mk (P s k) cells_P _ _ _ hPart_P hi0 hi1 hi2
        refine hPA_congr (fun x _ => ?_) hInvPA
        dsimp only [spcBlockChartInv, r_inv]; rw [if_neg hk]; rfl
    have hClosed_P : IsClosed (P s k) := by
      have hSub1 : closedCube3 1 ⊆ closedCube3 (9 / 8) :=
        fun u hu i => le_trans (hu i) (by norm_num)
      exact ((hCompactCube 1 (by norm_num)).image_of_continuousOn (hPA_98.1.mono hSub1)).isClosed
    have hRight_P : ∀ x ∈ P s k,
        spcBlockChartInv m c₁ δ_x Rm s k x ∈ closedCube3 1 ∧
        spcBlockChartFwd m c₁ δ_x Rm s k (spcBlockChartInv m c₁ δ_x Rm s k x) = x := by
      intro x hx
      rw [hP_eq_Unrot] at hx
      rcases hx with ⟨y, hy, rfl⟩
      exact hChart_right_Unrot s k y hy
    
    have hRad_98 : ∀ u ∈ closedCube3 (9 / 8),
        let x := spcBlockChartFwd m c₁ δ_x Rm s k u
        x 0 = sScaleCoord c₁ δ_x (u 0) ∧
        max (|x 1|) (|x 2|) = Rm + lHexRadFwd (u 1) := by
      intro u hu x
      have hu1 : |u 1| ≤ 9 / 8 := hu 1
      have hu2 : |u 2| ≤ 9 / 8 := hu 2
      have hR_bd := (hlHexRad_bounds (u 1)).2.2.1 hu1
      by_cases hk : k.val + 1 < 2 * m
      · dsimp only [x, spcBlockChartFwd]; rw [if_pos hk]
        refine ⟨by rw [hRot_0, hMk0], ?_⟩
        rw [hRot_max]; dsimp [BraidClosure.mkR3]
        have hck := hck_bounds k
        have hck_lo : -Rm + 2 ≤ -Rm + (4 * k.val : ℝ) + 2 := hck.1
        have hck_hi : -Rm + (4 * k.val : ℝ) + 2 ≤ Rm - 6 := hck.2.2.1 hk
        have hs2 : |sScaleCoord (15 / 8) (1 / 32) (u 2)| ≤ 15 / 8 + 1 / 32 :=
          (hScale_collar (by norm_num) (by norm_num) hu2).1
        rcases abs_le.mp hs2 with ⟨hs2a, hs2b⟩
        have hy2_abs : |-Rm + (4 * k.val : ℝ) + 2 + 2 + sScaleCoord (15 / 8) (1 / 32) (u 2)| ≤
            Rm - 1 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hy1_pos : 0 ≤ Rm + lHexRadFwd (u 1) := by linarith [hR_bd.1]
        rw [abs_of_nonneg hy1_pos]
        exact max_eq_left (by linarith [hR_bd.1])
      · dsimp only [x, spcBlockChartFwd]; rw [if_neg hk]
        refine ⟨by rw [hRot_0, hMk0], ?_⟩
        rw [hRot_max]; dsimp [BraidClosure.mkR3]
        have h2d := hlHex2D_fwd_props hu1 (u₂ := u 2)
        have hp_pos := h2d.2.2.2.2.1 hu2
        rw [abs_of_nonneg (by linarith [hp_pos.1]), abs_of_nonneg (by linarith [hp_pos.2])]
        exact h2d.1
    
    have hU2_slab : ∀ u : R3, |u 0| ≤ 1 → |u 1| ≤ 1 → |u 2| ≤ 9 / 8 →
        (1 ≤ |u 2| → ∃ (s' : Fin 4) (j' : Fin (2 * m)),
          spcBlockChartFwd m c₁ δ_x Rm s k u ∈ spcNarSlabDom c₁ Rm s' j') ∧
        (1 < |u 2| → ∃ (s' : Fin 4) (j' : Fin (2 * m)),
          spcBlockChartFwd m c₁ δ_x Rm s k u ∈ spcOpenNarSlabDom c₁ Rm s' j') := by
      intro u hu0 hu1 hu2
      have hx0_abs : |sScaleCoord c₁ δ_x (u 0)| ≤ c₁ := by
        rw [hScale_id hc₁_pos hu0, abs_mul, abs_of_pos hc₁_pos]; nlinarith [abs_nonneg (u 0)]
      have hR := (hlHexRad_bounds (u 1)).1 hu1
      have hu1_98 : |u 1| ≤ 9 / 8 := le_trans hu1 (by norm_num)
      by_cases hk : k.val + 1 < 2 * m
      · have hs2_col := hScale_collar (L := 15 / 8) (δ := 1 / 32) (by norm_num) (by norm_num) hu2
        refine ⟨fun hge => ?_, fun hgt => ?_⟩
        · rcases le_abs.mp hge with hp2 | hn2
          · let j' : Fin (2 * m) := ⟨k.val + 1, hk⟩
            refine ⟨s, j', ?_⟩
            dsimp only [spcBlockChartFwd, spcNarSlabDom, eastMeridSlabDom]; rw [if_pos hk]
            refine ⟨_, ?_, rfl⟩
            have hb := hs2_col.2.1 hp2
            have hcj' : -Rm + (4 * j'.val : ℝ) + 2 = -Rm + (4 * k.val : ℝ) + 2 + 4 := by
              dsimp [j']; push_cast; ring
            dsimp [BraidClosure.mkR3]; rw [hcj']
            exact ⟨hx0_abs, by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
          · refine ⟨s, k, ?_⟩
            dsimp only [spcBlockChartFwd, spcNarSlabDom, eastMeridSlabDom]; rw [if_pos hk]
            refine ⟨_, ?_, rfl⟩
            have hb := hs2_col.2.2.2.1 (by linarith)
            dsimp [BraidClosure.mkR3]
            exact ⟨hx0_abs, by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
        · rcases lt_abs.mp hgt with hp2 | hn2
          · let j' : Fin (2 * m) := ⟨k.val + 1, hk⟩
            refine ⟨s, j', ?_⟩
            dsimp only [spcBlockChartFwd, spcOpenNarSlabDom]; rw [if_pos hk]
            refine ⟨_, ?_, rfl⟩
            have hb1 := hs2_col.2.1 (le_of_lt hp2)
            have hb2 := hs2_col.2.2.1 hp2
            have hcj' : -Rm + (4 * j'.val : ℝ) + 2 = -Rm + (4 * k.val : ℝ) + 2 + 4 := by
              dsimp [j']; push_cast; ring
            dsimp [BraidClosure.mkR3]; rw [hcj']
            exact ⟨hx0_abs, by linarith, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
          · refine ⟨s, k, ?_⟩
            dsimp only [spcBlockChartFwd, spcOpenNarSlabDom]; rw [if_pos hk]
            refine ⟨_, ?_, rfl⟩
            have hb1 := hs2_col.2.2.2.1 (by linarith)
            have hb2 := hs2_col.2.2.2.2 (by linarith)
            dsimp [BraidClosure.mkR3]
            exact ⟨hx0_abs, by linarith, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      · have hck_eq : -Rm + (4 * k.val : ℝ) + 2 = Rm - 2 := (hck_bounds k).2.2.2 hk
        have h2d := hlHex2D_fwd_props hu1_98 (u₂ := u 2)
        let s_next : Fin 4 := ⟨(s.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
        let j0 : Fin (2 * m) := ⟨0, by omega⟩
        have hRot_next : ∀ (x₀ p₁ p₂ : ℝ),
            rot90XY s.val (BraidClosure.mkR3 x₀ p₁ p₂) =
            rot90XY s_next.val (BraidClosure.mkR3 x₀ p₂ (-p₁)) := by
          intro x₀ p₁ p₂
          have h1 : BraidClosure.mkR3 x₀ p₁ p₂ = rot90XY 1 (BraidClosure.mkR3 x₀ p₂ (-p₁)) := by
            dsimp only [rot90XY]
            have hm1 : 1 % 4 = 1 := rfl
            rw [hm1, hRotXY_1]
            ext i; fin_cases i <;> dsimp [rot90Once, BraidClosure.mkR3] <;> ring
          rw [h1, hRot_add]
          dsimp only [s_next]
          rw [hRot_mod]
        refine ⟨fun hge => ?_, fun hgt => ?_⟩
        · rcases le_abs.mp hge with hp2 | hn2
          · refine ⟨s_next, j0, ?_⟩
            dsimp only [spcBlockChartFwd, spcNarSlabDom, eastMeridSlabDom]; rw [if_neg hk, hRot_next]
            refine ⟨_, ?_, rfl⟩
            have hb := h2d.2.2.2.2.2.1 hp2 (abs_le.mp hu2).2
            dsimp [BraidClosure.mkR3, j0]
            rw [hb.2.2]
            exact ⟨hx0_abs, by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
          · refine ⟨s, k, ?_⟩
            dsimp only [spcBlockChartFwd, spcNarSlabDom, eastMeridSlabDom]; rw [if_neg hk]
            refine ⟨_, ?_, rfl⟩
            have hb := h2d.2.2.2.2.2.2.2.1 (by linarith [(abs_le.mp hu2).1]) (by linarith)
            dsimp [BraidClosure.mkR3]; rw [hck_eq, hb.2.2]
            exact ⟨hx0_abs, by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
        · rcases lt_abs.mp hgt with hp2 | hn2
          · refine ⟨s_next, j0, ?_⟩
            dsimp only [spcBlockChartFwd, spcOpenNarSlabDom]; rw [if_neg hk, hRot_next]
            refine ⟨_, ?_, rfl⟩
            have hb1 := h2d.2.2.2.2.2.1 (le_of_lt hp2) (abs_le.mp hu2).2
            have hb2 := h2d.2.2.2.2.2.2.1 hp2
            dsimp [BraidClosure.mkR3, j0]
            rw [hb1.2.2]
            exact ⟨hx0_abs, by linarith, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
          · refine ⟨s, k, ?_⟩
            dsimp only [spcBlockChartFwd, spcOpenNarSlabDom]; rw [if_neg hk]
            refine ⟨_, ?_, rfl⟩
            have hb1 := h2d.2.2.2.2.2.2.2.1 (by linarith [(abs_le.mp hu2).1]) (by linarith)
            have hb2 := h2d.2.2.2.2.2.2.2.2 (by linarith)
            dsimp [BraidClosure.mkR3]; rw [hck_eq, hb1.2.2]
            exact ⟨hx0_abs, by linarith, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    
    have hLand_ext : ∀ u ∈ closedCube3 (9 / 8) \ openCube3 1,
        spcBlockChartFwd m c₁ δ_x Rm s k u ∈ spcExtCollarDom m c₁ δ_x Rm := by
      rintro u ⟨hu_cl, hu_nop⟩
      obtain ⟨hx0_eq, hmax_eq⟩ := hRad_98 u hu_cl
      have hx0_col := hScale_collar hc₁_pos hδx_pos (hu_cl 0)
      have hR_bd := (hlHexRad_bounds (u 1)).2.2.1 (hu_cl 1)
      refine ⟨by rw [hx0_eq]; exact hx0_col.1,
              by rw [hmax_eq]; linarith [hR_bd.1],
              by rw [hmax_eq]; linarith [hR_bd.2], ?_⟩
      by_cases hc0 : 1 ≤ |u 0|
      · left
        rw [hx0_eq]
        rcases le_abs.mp hc0 with hp | hn
        · linarith [(hx0_col.2.1 hp).1, le_abs_self (sScaleCoord c₁ δ_x (u 0))]
        · linarith [(hx0_col.2.2.2.1 (by linarith)).2, neg_le_abs (sScaleCoord c₁ δ_x (u 0))]
      · by_cases hc1_lo : u 1 ≤ -1
        · right; left; rw [hmax_eq]; linarith [(hlHexRad_bounds (u 1)).2.2.2.1 hc1_lo]
        · by_cases hc1_hi : 1 ≤ u 1
          · right; right; left; rw [hmax_eq]; linarith [(hlHexRad_bounds (u 1)).2.2.2.2.2.1 hc1_hi]
          · right; right; right
            have hu0_le1 : |u 0| ≤ 1 := le_of_not_ge hc0
            have hu1_lt1 : |u 1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
            have hu1_le1 : |u 1| ≤ 1 := le_of_lt hu1_lt1
            have hc2 : 1 ≤ |u 2| := by
              by_contra hlt2
              apply hu_nop
              intro i; fin_cases i
              · exact lt_of_not_ge hc0
              · exact hu1_lt1
              · exact lt_of_not_ge hlt2
            exact (hU2_slab u hu0_le1 hu1_le1 (hu_cl 2)).1 hc2
    
    have hExit_Dm : ∀ u ∈ closedCube3 (9 / 8) \ closedCube3 1,
        spcBlockChartFwd m c₁ δ_x Rm s k u ∉ D_m \ U_all := by
      rintro u ⟨hu_98, hu_ncl⟩ ⟨hDm, hNotU⟩
      obtain ⟨hx0_eq, hmax_eq⟩ := hRad_98 u hu_98
      have hx0_col := hScale_collar hc₁_pos hδx_pos (hu_98 0)
      rcases hDm with ⟨hDm0, hDm_lo, hDm_hi⟩
      by_cases hc0 : 1 < |u 0|
      · rw [hx0_eq] at hDm0
        rcases lt_abs.mp hc0 with hp | hn
        · linarith [hx0_col.2.2.1 hp, le_abs_self (sScaleCoord c₁ δ_x (u 0))]
        · linarith [hx0_col.2.2.2.2 (by linarith), neg_le_abs (sScaleCoord c₁ δ_x (u 0))]
      · by_cases hc1_lo : u 1 < -1
        · rw [hmax_eq] at hDm_lo
          linarith [(hlHexRad_bounds (u 1)).2.2.2.2.1 hc1_lo]
        · by_cases hc1_hi : 1 < u 1
          · rw [hmax_eq] at hDm_hi
            linarith [(hlHexRad_bounds (u 1)).2.2.2.2.2.2 hc1_hi]
          · have hu0_le1 : |u 0| ≤ 1 := not_lt.mp hc0
            have hu1_le1 : |u 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
            have hc2 : 1 < |u 2| := by
              by_contra hle2
              apply hu_ncl
              intro i; fin_cases i
              · exact hu0_le1
              · exact hu1_le1
              · exact not_lt.mp hle2
            obtain ⟨s', j', hmem⟩ := (hU2_slab u hu0_le1 hu1_le1 (hu_98 2)).2 hc2
            exact hNotU (Set.mem_iUnion₂.mpr ⟨s', j', hmem⟩)
    exact ⟨hPA_98, hPA_col, hPA_inv, hClosed_P, hChart_left_98 s k, hRight_P, hLand_ext, hExit_Dm⟩

  
  have hSameSector : ∀ (s₁ s₂ : Fin 4) (y z : R3),
      Rm ≤ y 1 → Rm ≤ z 1 → |z 2| < Rm →
      rot90XY s₁.val y = rot90XY s₂.val z → s₁ = s₂ ∧ y = z := by
    intro s₁ s₂ y z hy1 hz1 hz2 hEq
    have hyz : y = rot90XY (4 - s₁.val % 4 + s₂.val) z := by
      have h := congrArg (rot90XY (4 - s₁.val % 4)) hEq
      rwa [hRot_left, hRot_add] at h
    rcases abs_lt.mp hz2 with ⟨hz2_lo, hz2_hi⟩
    have hd : (4 - s₁.val % 4 + s₂.val) % 4 = 0 ∨
        (4 - s₁.val % 4 + s₂.val) % 4 = 1 ∨
        (4 - s₁.val % 4 + s₂.val) % 4 = 2 ∨
        (4 - s₁.val % 4 + s₂.val) % 4 = 3 := by omega
    rcases hd with h0 | h1 | h2 | h3
    · have hs_eq : s₁ = s₂ := by
        have hs1_lt := s₁.isLt; have hs2_lt := s₂.isLt
        exact Fin.ext (by omega)
      refine ⟨hs_eq, ?_⟩
      rw [hyz]; dsimp only [rot90XY]; rw [h0]; rfl
    · exfalso
      have hy1_eq : y 1 = -z 2 := by
        rw [hyz]; dsimp only [rot90XY]; rw [h1, hRotXY_1]; dsimp [rot90Once, BraidClosure.mkR3]
      linarith
    · exfalso
      have hy1_eq : y 1 = -z 1 := by
        rw [hyz]; dsimp only [rot90XY]; rw [h2, hRotXY_2]; dsimp [rot90Once, BraidClosure.mkR3]
      linarith
    · exfalso
      have hy1_eq : y 1 = z 2 := by
        rw [hyz]; dsimp only [rot90XY]; rw [h3, hRotXY_3]; dsimp [rot90Once, BraidClosure.mkR3]; ring
      linarith

  have hNar_unrot_props : ∀ (s : Fin 4) (j : Fin (2 * m)) (z : R3),
      z ∈ eastMeridSlabDom c₁ Rm (-Rm + (4 * j.val : ℝ) + 2) (1 / 8) →
      let x := rot90XY s.val z
      x ∈ D_m ∧ |z 2| ≤ Rm - 15 / 8 ∧ min (|x 1|) (|x 2|) ≤ Rm - 15 / 8 := by
    intro s j z ⟨hz0, hz1a, hz1b, hz2⟩ x
    have hcj := hck_bounds j
    rcases abs_le.mp hz2 with ⟨h2a, h2b⟩
    have hz2_abs : |z 2| ≤ Rm - 15 / 8 := abs_le.mpr ⟨by linarith [hcj.1], by linarith [hcj.2.1]⟩
    have hz1_abs : |z 1| = z 1 := abs_of_nonneg (by linarith)
    refine ⟨⟨?_, ?_, ?_⟩, hz2_abs, ?_⟩
    · dsimp [x]; rw [hRot_0]; exact hz0
    · dsimp [x]; rw [hRot_max, hz1_abs]; exact le_trans hz1a (le_max_left _ _)
    · dsimp [x]; rw [hRot_max, hz1_abs]; exact max_le hz1b (by linarith)
    · dsimp [x]; rw [hRot_min]; exact le_trans (min_le_right _ _) hz2_abs

  have hOpenNar_unrot_props : ∀ (s : Fin 4) (j : Fin (2 * m)) (z : R3),
      (|z 0| ≤ c₁ ∧ Rm ≤ z 1 ∧ z 1 ≤ Rm + 4 ∧ |z 2 - (-Rm + (4 * j.val : ℝ) + 2)| < 1 / 8) →
      let x := rot90XY s.val z
      x ∈ spcNarSlabDom c₁ Rm s j ∧ |z 2| < Rm - 15 / 8 ∧ min (|x 1|) (|x 2|) < Rm - 15 / 8 := by
    intro s j z ⟨hz0, hz1a, hz1b, hz2⟩ x
    have hcj := hck_bounds j
    rcases abs_lt.mp hz2 with ⟨h2a, h2b⟩
    have hz2_abs : |z 2| < Rm - 15 / 8 := abs_lt.mpr ⟨by linarith [hcj.1], by linarith [hcj.2.1]⟩
    refine ⟨⟨z, ⟨hz0, hz1a, hz1b, le_of_lt hz2⟩, rfl⟩, hz2_abs, ?_⟩
    dsimp [x]; rw [hRot_min]; exact lt_of_le_of_lt (min_le_right _ _) hz2_abs

  have hBlk_unrot_props : ∀ (s : Fin 4) (k : Fin (2 * m)) (y : R3),
      y ∈ UnrotBlk k →
      let x := rot90XY s.val y
      x ∈ D_m ∧
      (k.val + 1 < 2 * m → |y 2| ≤ Rm - 17 / 8 ∧ min (|x 1|) (|x 2|) ≤ Rm - 17 / 8) ∧
      (¬ (k.val + 1 < 2 * m) → Rm - 15 / 8 ≤ min (|x 1|) (|x 2|)) := by
    intro s k y hy x
    by_cases hk : k.val + 1 < 2 * m
    · dsimp only [UnrotBlk] at hy; rw [if_pos hk] at hy
      rcases hy with ⟨hy0, hy1a, hy1b, hy2a, hy2b⟩
      have hck := hck_bounds k
      have hck_lo := hck.1
      have hck_hi := hck.2.2.1 hk
      have hy2_abs : |y 2| ≤ Rm - 17 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hy1_abs : |y 1| = y 1 := abs_of_nonneg (by linarith)
      refine ⟨⟨?_, ?_, ?_⟩, fun _ => ⟨hy2_abs, ?_⟩, fun h => False.elim (h hk)⟩
      · dsimp [x]; rw [hRot_0]; exact hy0
      · dsimp [x]; rw [hRot_max, hy1_abs]; exact le_trans hy1a (le_max_left _ _)
      · dsimp [x]; rw [hRot_max, hy1_abs]; exact max_le hy1b (by linarith)
      · dsimp [x]; rw [hRot_min]; exact le_trans (min_le_right _ _) hy2_abs
    · dsimp only [UnrotBlk] at hy; rw [if_neg hk] at hy
      rcases hy with ⟨hy0, hy1, hy2, hmax_lo, hmax_hi⟩
      have hy1_abs : |y 1| = y 1 := abs_of_nonneg (by linarith)
      have hy2_abs : |y 2| = y 2 := abs_of_nonneg (by linarith)
      refine ⟨⟨?_, ?_, ?_⟩, fun h => False.elim (hk h), fun _ => ?_⟩
      · dsimp [x]; rw [hRot_0]; exact hy0
      · dsimp [x]; rw [hRot_max, hy1_abs, hy2_abs]; exact hmax_lo
      · dsimp [x]; rw [hRot_max, hy1_abs, hy2_abs]; exact hmax_hi
      · dsimp [x]; rw [hRot_min, hy1_abs, hy2_abs]; exact le_min hy1 hy2

  
  have hConj3 : ∀ (s₁ s₂ : Fin 4) (j₁ j₂ : Fin (2 * m)), (s₁, j₁) ≠ (s₂, j₂) →
      Disjoint (spcNarSlabDom c₁ Rm s₁ j₁) (spcNarSlabDom c₁ Rm s₂ j₂) := by
    intro s₁ s₂ j₁ j₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have hp₂ := hNar_unrot_props s₂ j₂ z₂ hz₂
    obtain ⟨rfl, rfl⟩ := hSameSector s₁ s₂ z₁ z₂ hz₁.2.1 hz₂.2.1
      (lt_of_le_of_lt hp₂.2.1 (by linarith)) hEq.symm
    have hj_ne : j₁ ≠ j₂ := fun hj => hne (Prod.ext rfl hj)
    have hval_ne : j₁.val ≠ j₂.val := fun hv => hj_ne (Fin.ext hv)
    rcases abs_le.mp hz₁.2.2.2 with ⟨a₁, b₁⟩
    rcases abs_le.mp hz₂.2.2.2 with ⟨a₂, b₂⟩
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hle : ((j₁.val + 1 : ℕ) : ℝ) ≤ (j₂.val : ℝ) := by exact_mod_cast hlt
      push_cast at hle; linarith
    · have hle : ((j₂.val + 1 : ℕ) : ℝ) ≤ (j₁.val : ℝ) := by exact_mod_cast hgt
      push_cast at hle; linarith

  
  have hConj2 : ∀ (s₁ s₂ : Fin 4) (k₁ k₂ : Fin (2 * m)), (s₁, k₁) ≠ (s₂, k₂) →
      Disjoint (P s₁ k₁) (P s₂ k₂) := by
    intro s₁ s₂ k₁ k₂ hne
    rw [hP_eq_Unrot, hP_eq_Unrot, Set.disjoint_left]
    rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hEq⟩
    have hp₁ := hBlk_unrot_props s₁ k₁ y₁ hy₁
    have hp₂ := hBlk_unrot_props s₂ k₂ y₂ hy₂
    by_cases hk₁ : k₁.val + 1 < 2 * m <;> by_cases hk₂ : k₂.val + 1 < 2 * m
    · dsimp only [UnrotBlk] at hy₁ hy₂; rw [if_pos hk₁] at hy₁; rw [if_pos hk₂] at hy₂
      obtain ⟨rfl, rfl⟩ := hSameSector s₁ s₂ y₁ y₂ hy₁.2.1 hy₂.2.1
        (lt_of_le_of_lt (hp₂.2.1 hk₂).1 (by linarith)) hEq.symm
      have hk_ne : k₁ ≠ k₂ := fun hk => hne (Prod.ext rfl hk)
      have hval_ne : k₁.val ≠ k₂.val := fun hv => hk_ne (Fin.ext hv)
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have hle : ((k₁.val + 1 : ℕ) : ℝ) ≤ (k₂.val : ℝ) := by exact_mod_cast hlt
        push_cast at hle; linarith [hy₁.2.2.2.2, hy₂.2.2.2.1]
      · have hle : ((k₂.val + 1 : ℕ) : ℝ) ≤ (k₁.val : ℝ) := by exact_mod_cast hgt
        push_cast at hle; linarith [hy₂.2.2.2.2, hy₁.2.2.2.1]
    · have hmin₁ := (hp₁.2.1 hk₁).2
      have hmin₂ := hp₂.2.2 hk₂
      rw [← hEq] at hmin₁
      linarith
    · have hmin₁ := hp₁.2.2 hk₁
      have hmin₂ := (hp₂.2.1 hk₂).2
      rw [← hEq] at hmin₁
      linarith
    · have hk_eq : k₁ = k₂ := by
        have := k₁.isLt; have := k₂.isLt; exact Fin.ext (by omega)
      have hs_ne : s₁ ≠ s₂ := fun hs => hne (Prod.ext hs hk_eq)
      dsimp only [UnrotBlk] at hy₁ hy₂; rw [if_neg hk₁] at hy₁; rw [if_neg hk₂] at hy₂
      have hyz : y₁ = rot90XY (4 - s₁.val % 4 + s₂.val) y₂ := by
        have h := congrArg (rot90XY (4 - s₁.val % 4)) hEq.symm
        rwa [hRot_left, hRot_add] at h
      have hd : (4 - s₁.val % 4 + s₂.val) % 4 = 0 ∨
          (4 - s₁.val % 4 + s₂.val) % 4 = 1 ∨
          (4 - s₁.val % 4 + s₂.val) % 4 = 2 ∨
          (4 - s₁.val % 4 + s₂.val) % 4 = 3 := by omega
      rcases hd with h0 | h1 | h2 | h3
      · have : s₁ = s₂ := by
          have := s₁.isLt; have := s₂.isLt; exact Fin.ext (by omega)
        exact hs_ne this
      · have h_coord : y₁ 1 = -y₂ 2 := by
          rw [hyz]; dsimp only [rot90XY]; rw [h1, hRotXY_1]; dsimp [rot90Once, BraidClosure.mkR3]
        linarith [hy₁.2.1, hy₂.2.2.1]
      · have h_coord : y₁ 1 = -y₂ 1 := by
          rw [hyz]; dsimp only [rot90XY]; rw [h2, hRotXY_2]; dsimp [rot90Once, BraidClosure.mkR3]
        linarith [hy₁.2.1, hy₂.2.1]
      · have h_coord : y₁ 2 = -y₂ 1 := by
          rw [hyz]; dsimp only [rot90XY]; rw [h3, hRotXY_3]; dsimp [rot90Once, BraidClosure.mkR3]
        linarith [hy₁.2.2.1, hy₂.2.1]

  
  have hConj5 : D_m \ U_all = ⋃ (s : Fin 4) (k : Fin (2 * m)), P s k := by
    apply Set.Subset.antisymm
    · rintro x ⟨⟨hx0, hx_lo, hx_hi⟩, hNotU⟩
      by_cases hCorner : Rm - 15 / 8 ≤ min (|x 1|) (|x 2|)
      · have hx1_abs : Rm - 15 / 8 ≤ |x 1| := le_trans hCorner (min_le_left _ _)
        have hx2_abs : Rm - 15 / 8 ≤ |x 2| := le_trans hCorner (min_le_right _ _)
        let k_top : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
        have hk_top_neg : ¬ (k_top.val + 1 < 2 * m) := by dsimp [k_top]; omega
        have hPutCorner : ∀ (s : Fin 4) (y : R3),
            x = rot90XY s.val y → y 0 = x 0 →
            Rm - 15 / 8 ≤ y 1 → Rm - 15 / 8 ≤ y 2 →
            x ∈ ⋃ (s : Fin 4) (k : Fin (2 * m)), P s k := by
          intro s y hxy hy0 hy1 hy2
          refine Set.mem_iUnion₂.mpr ⟨s, k_top, ?_⟩
          rw [hP_eq_Unrot]
          refine ⟨y, ?_, hxy.symm⟩
          dsimp only [UnrotBlk]; rw [if_neg hk_top_neg]
          have hy1_pos : |y 1| = y 1 := abs_of_nonneg (by linarith)
          have hy2_pos : |y 2| = y 2 := abs_of_nonneg (by linarith)
          have hmax_y : max (y 1) (y 2) = max (|x 1|) (|x 2|) := by
            rw [← hy1_pos, ← hy2_pos, ← hRot_max s.val y, ← hxy]
          exact ⟨by rw [hy0]; exact hx0, hy1, hy2, by linarith, by linarith⟩
        rcases le_total 0 (x 1) with hs1 | hs1 <;> rcases le_total 0 (x 2) with hs2 | hs2
        · rw [abs_of_nonneg hs1] at hx1_abs; rw [abs_of_nonneg hs2] at hx2_abs
          exact hPutCorner ⟨0, by omega⟩ x rfl rfl hx1_abs hx2_abs
        · rw [abs_of_nonneg hs1] at hx1_abs; rw [abs_of_nonpos hs2] at hx2_abs
          refine hPutCorner ⟨3, by omega⟩ (BraidClosure.mkR3 (x 0) (-x 2) (x 1)) ?_ rfl hx2_abs hx1_abs
          dsimp only [rot90XY]
          have hm3 : 3 % 4 = 3 := rfl
          rw [hm3, hRotXY_3]
          ext i; fin_cases i <;> dsimp [rot90Once, BraidClosure.mkR3] <;> ring
        · rw [abs_of_nonpos hs1] at hx1_abs; rw [abs_of_nonneg hs2] at hx2_abs
          refine hPutCorner ⟨1, by omega⟩ (BraidClosure.mkR3 (x 0) (x 2) (-x 1)) ?_ rfl hx2_abs hx1_abs
          dsimp only [rot90XY]
          have hm1 : 1 % 4 = 1 := rfl
          rw [hm1, hRotXY_1]
          ext i; fin_cases i <;> dsimp [rot90Once, BraidClosure.mkR3] <;> ring
        · rw [abs_of_nonpos hs1] at hx1_abs; rw [abs_of_nonpos hs2] at hx2_abs
          refine hPutCorner ⟨2, by omega⟩ (BraidClosure.mkR3 (x 0) (-x 1) (-x 2)) ?_ rfl hx1_abs hx2_abs
          dsimp only [rot90XY]
          have hm2 : 2 % 4 = 2 := rfl
          rw [hm2, hRotXY_2]
          ext i; fin_cases i <;> dsimp [rot90Once, BraidClosure.mkR3] <;> ring
      · have hmin_lt : min (|x 1|) (|x 2|) < Rm - 15 / 8 := lt_of_not_ge hCorner
        have hRotStraight : ∃ (s : Fin 4) (y : R3),
            x = rot90XY s.val y ∧ |y 0| ≤ c₁ ∧ Rm ≤ y 1 ∧ y 1 ≤ Rm + 4 ∧ |y 2| < Rm - 15 / 8 := by
          by_cases hc1 : Rm ≤ |x 1|
          · have hx1_hi : |x 1| ≤ Rm + 4 := le_trans (le_max_left _ _) hx_hi
            have hx2_lt : |x 2| < Rm - 15 / 8 := by
              rcases min_cases (|x 1|) (|x 2|) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
            rcases le_total 0 (x 1) with hs1 | hs1
            · rw [abs_of_nonneg hs1] at hc1 hx1_hi
              exact ⟨⟨0, by omega⟩, x, rfl, hx0, hc1, hx1_hi, hx2_lt⟩
            · rw [abs_of_nonpos hs1] at hc1 hx1_hi
              refine ⟨⟨2, by omega⟩, BraidClosure.mkR3 (x 0) (-x 1) (-x 2), ?_, hx0, hc1, hx1_hi, ?_⟩
              · dsimp only [rot90XY]; have hm2 : 2 % 4 = 2 := rfl; rw [hm2, hRotXY_2]
                ext i; fin_cases i <;> dsimp [rot90Once, BraidClosure.mkR3] <;> ring
              · dsimp [BraidClosure.mkR3]; rwa [abs_neg]
          · have hx1_lt_Rm : |x 1| < Rm := lt_of_not_ge hc1
            have hc2 : Rm ≤ |x 2| := (le_max_iff.mp hx_lo).resolve_left hc1
            have hx2_hi : |x 2| ≤ Rm + 4 := le_trans (le_max_right _ _) hx_hi
            have hx1_lt : |x 1| < Rm - 15 / 8 := by
              rcases min_cases (|x 1|) (|x 2|) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
            rcases le_total 0 (x 2) with hs2 | hs2
            · rw [abs_of_nonneg hs2] at hc2 hx2_hi
              refine ⟨⟨1, by omega⟩, BraidClosure.mkR3 (x 0) (x 2) (-x 1), ?_, hx0, hc2, hx2_hi, ?_⟩
              · dsimp only [rot90XY]; have hm1 : 1 % 4 = 1 := rfl; rw [hm1, hRotXY_1]
                ext i; fin_cases i <;> dsimp [rot90Once, BraidClosure.mkR3] <;> ring
              · dsimp [BraidClosure.mkR3]; rwa [abs_neg]
            · rw [abs_of_nonpos hs2] at hc2 hx2_hi
              refine ⟨⟨3, by omega⟩, BraidClosure.mkR3 (x 0) (-x 2) (x 1), ?_, hx0, hc2, hx2_hi, hx1_lt⟩
              dsimp only [rot90XY]; have hm3 : 3 % 4 = 3 := rfl; rw [hm3, hRotXY_3]
              ext i; fin_cases i <;> dsimp [rot90Once, BraidClosure.mkR3] <;> ring
        obtain ⟨s, y, hxy, hy0, hy1a, hy1b, hy2_lt⟩ := hRotStraight
        rcases abs_lt.mp hy2_lt with ⟨hy2_lo, hy2_hi⟩
        let t : ℝ := (y 2 + Rm - 15 / 8) / 4
        have ht_pos : 0 < t := by dsimp [t]; linarith
        have ht_hi : t < ((2 * m : ℕ) : ℝ) := by
          dsimp [t]; push_cast; rw [hRm_def] at *; linarith
        have hfl_nonneg : 0 ≤ Int.floor t := Int.floor_nonneg.mpr (le_of_lt ht_pos)
        let j₀ : ℕ := (Int.floor t).toNat
        have hj₀_int : (j₀ : ℤ) = Int.floor t := Int.toNat_of_nonneg hfl_nonneg
        have hj₀_real : (j₀ : ℝ) = (Int.floor t : ℝ) := by exact_mod_cast hj₀_int
        have hj₀_le_t : (j₀ : ℝ) ≤ t := by rw [hj₀_real]; exact Int.floor_le t
        have ht_lt_succ : t < (j₀ : ℝ) + 1 := by rw [hj₀_real]; exact Int.lt_floor_add_one t
        have hj₀_lt_2m : j₀ < 2 * m := by
          have hltR : (j₀ : ℝ) < ((2 * m : ℕ) : ℝ) := lt_of_le_of_lt hj₀_le_t ht_hi
          exact_mod_cast hltR
        let cj₀ : ℝ := -Rm + (4 * j₀ : ℝ) + 2
        have hy2_ge_cj : cj₀ - 1 / 8 ≤ y 2 := by dsimp [cj₀, t] at *; linarith
        have hy2_lt_cj : y 2 < cj₀ + 31 / 8 := by dsimp [cj₀, t] at *; linarith
        by_cases hlow : y 2 < cj₀ + 1 / 8
        · have hy2_eq : y 2 = cj₀ - 1 / 8 := by
            by_contra hne_lo
            have hgt_lo : cj₀ - 1 / 8 < y 2 := lt_of_le_of_ne hy2_ge_cj (Ne.symm hne_lo)
            apply hNotU
            refine Set.mem_iUnion₂.mpr ⟨s, ⟨j₀, hj₀_lt_2m⟩, y, ?_, hxy.symm⟩
            exact ⟨hy0, hy1a, hy1b, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
          have hj₀_pos : 1 ≤ j₀ := by
            by_contra hj0_zero
            have hj0_eq : j₀ = 0 := by omega
            have hcj0 : cj₀ = -Rm + 2 := by dsimp [cj₀]; rw [hj0_eq]; norm_num
            linarith
          let k : Fin (2 * m) := ⟨j₀ - 1, by omega⟩
          have hk_lt : k.val + 1 < 2 * m := by dsimp [k]; omega
          have hck_eq : -Rm + (4 * k.val : ℝ) + 2 = cj₀ - 4 := by
            dsimp [k, cj₀]
            have hcast : ((j₀ - 1 : ℕ) : ℝ) = (j₀ : ℝ) - 1 := by
              have h1 : ((j₀ - 1 + 1 : ℕ) : ℝ) = (j₀ : ℝ) := by
                congr 1; omega
              push_cast at h1; linarith
            rw [hcast]; ring
          refine Set.mem_iUnion₂.mpr ⟨s, k, ?_⟩
          rw [hP_eq_Unrot]
          refine ⟨y, ?_, hxy.symm⟩
          dsimp only [UnrotBlk]; rw [if_pos hk_lt]
          exact ⟨hy0, hy1a, hy1b, by linarith, by linarith⟩
        · have hy2_ge_18 : cj₀ + 1 / 8 ≤ y 2 := not_lt.mp hlow
          have hj₀_lt_last : j₀ + 1 < 2 * m := by
            by_contra htop
            have hj0_eq : j₀ + 1 = 2 * m := by omega
            have hj0_R : ((j₀ + 1 : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) := by exact_mod_cast hj0_eq
            push_cast at hj0_R
            have hcj0 : cj₀ = Rm - 2 := by dsimp [cj₀]; rw [hRm_def] at *; linarith
            linarith
          let k : Fin (2 * m) := ⟨j₀, hj₀_lt_2m⟩
          refine Set.mem_iUnion₂.mpr ⟨s, k, ?_⟩
          rw [hP_eq_Unrot]
          refine ⟨y, ?_, hxy.symm⟩
          dsimp only [UnrotBlk]; rw [if_pos hj₀_lt_last]
          exact ⟨hy0, hy1a, hy1b, hy2_ge_18, le_of_lt hy2_lt_cj⟩
    · intro x hx
      obtain ⟨s, k, hxP⟩ := Set.mem_iUnion₂.mp hx
      rw [hP_eq_Unrot] at hxP
      rcases hxP with ⟨y, hy, rfl⟩
      have hp := hBlk_unrot_props s k y hy
      refine ⟨hp.1, fun hU => ?_⟩
      obtain ⟨s', j', z, hz, hEq⟩ := Set.mem_iUnion₂.mp hU
      have hpU := hOpenNar_unrot_props s' j' z hz
      by_cases hk : k.val + 1 < 2 * m
      · dsimp only [UnrotBlk] at hy; rw [if_pos hk] at hy
        obtain ⟨rfl, rfl⟩ := hSameSector s s' y z hy.2.1 hz.2.1
          (lt_of_lt_of_le hpU.2.1 (by linarith)) hEq.symm
        rcases abs_lt.mp hz.2.2.2 with ⟨za, zb⟩
        have hval : j'.val ≤ k.val ∨ k.val + 1 ≤ j'.val := by omega
        rcases hval with hle | hge
        · have hR : (j'.val : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hle
          linarith [hy.2.2.2.1]
        · have hR : ((k.val + 1 : ℕ) : ℝ) ≤ (j'.val : ℝ) := by exact_mod_cast hge
          push_cast at hR; linarith [hy.2.2.2.2]
      · have hmin_ge := hp.2.2 hk
        have hmin_lt := hpU.2.2
        rw [hEq] at hmin_lt
        linarith

  have hConj6 : D_m = (⋃ (s : Fin 4) (j : Fin (2 * m)), spcNarSlabDom c₁ Rm s j) ∪
      (⋃ (s : Fin 4) (k : Fin (2 * m)), P s k) := by
    rw [← hConj5]
    apply Set.Subset.antisymm
    · intro x hx
      by_cases hxU : x ∈ U_all
      · left
        obtain ⟨s, j, z, hz, rfl⟩ := Set.mem_iUnion₂.mp hxU
        exact Set.mem_iUnion₂.mpr ⟨s, j, (hOpenNar_unrot_props s j z hz).1⟩
      · exact Or.inr ⟨hx, hxU⟩
    · rintro x (hxNar | ⟨hxDm, _⟩)
      · obtain ⟨s, j, z, hz, rfl⟩ := Set.mem_iUnion₂.mp hxNar
        exact (hNar_unrot_props s j z hz).1
      · exact hxDm

  
  have hConj4 : ∀ (s : Fin 4) (k : Fin (2 * m)) (s' : Fin 4) (j' : Fin (2 * m)),
      Disjoint (interior (P s k)) (interior (spcNarSlabDom c₁ Rm s' j')) ∧
      P s k ∩ spcNarSlabDom c₁ Rm s' j' ⊆ P_bdry s k := by
    intro s k s' j'
    refine ⟨?_, ?_⟩
    · have hIntSub : interior (spcNarSlabDom c₁ Rm s' j') ⊆ U_all := by
        let cj : ℝ := -Rm + (4 * j'.val : ℝ) + 2
        let a : R3 := BraidClosure.mkR3 (-c₁) Rm (cj - 1 / 8)
        let b : R3 := BraidClosure.mkR3 c₁ (Rm + 4) (cj + 1 / 8)
        have hLt : ∀ i : Fin 3, a i < b i := by
          intro i; fin_cases i <;> simp [a, b, BraidClosure.mkR3] <;> linarith
        have hBoxEq : eastMeridSlabDom c₁ Rm cj (1 / 8) = closedBox3 a b := by
          ext z
          simp only [eastMeridSlabDom, closedBox3, Set.mem_setOf_eq]
          constructor
          · rintro ⟨hz0, hz1a, hz1b, hz2⟩ i
            rcases abs_le.mp hz0 with ⟨h0a, h0b⟩
            rcases abs_le.mp hz2 with ⟨h2a, h2b⟩
            fin_cases i <;> simp [a, b, cj, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
          · intro h
            have h0 := h 0; have h1 := h 1; have h2 := h 2
            change -c₁ ≤ z 0 ∧ z 0 ≤ c₁ at h0
            change Rm ≤ z 1 ∧ z 1 ≤ Rm + 4 at h1
            change cj - 1 / 8 ≤ z 2 ∧ z 2 ≤ cj + 1 / 8 at h2
            exact ⟨abs_le.mpr h0, h1.1, h1.2, abs_le.mpr ⟨by linarith, by linarith⟩⟩
        have hNarEq : spcNarSlabDom c₁ Rm s' j' = ⇑(rot90Homeo s'.val) '' closedBox3 a b := by
          dsimp only [spcNarSlabDom, rot90Homeo]; rw [hBoxEq]; rfl
        rw [hNarEq, ← (rot90Homeo s'.val).image_interior, (hIntBox a b hLt).1]
        rintro _ ⟨z, hz, rfl⟩
        have h0 := hz 0; have h1 := hz 1; have h2 := hz 2
        change -c₁ < z 0 ∧ z 0 < c₁ at h0
        change Rm < z 1 ∧ z 1 < Rm + 4 at h1
        change cj - 1 / 8 < z 2 ∧ z 2 < cj + 1 / 8 at h2
        refine Set.mem_iUnion₂.mpr ⟨s', j', z, ?_, rfl⟩
        exact ⟨le_of_lt (abs_lt.mpr h0), le_of_lt h1.1, le_of_lt h1.2,
          abs_lt.mpr ⟨by dsimp [cj] at h2; linarith, by dsimp [cj] at h2; linarith⟩⟩
      rw [Set.disjoint_left]
      intro x hxP hxNar
      have hx_in_P : x ∈ P s k := interior_subset hxP
      have hx_in_DmU : x ∈ D_m \ U_all := by
        rw [hConj5]; exact Set.mem_iUnion₂.mpr ⟨s, k, hx_in_P⟩
      exact hx_in_DmU.2 (hIntSub hxNar)
    · rintro x ⟨hxP, hxNar⟩
      rw [hP_eq_Unrot] at hxP
      rcases hxP with ⟨y, hy, rfl⟩
      rw [hPbdry_eq_Unrot]
      refine ⟨y, ⟨hy, fun hy_open => ?_⟩, rfl⟩
      rcases hxNar with ⟨z, hz, hEq⟩
      have hpNar := hNar_unrot_props s' j' z hz
      by_cases hk : k.val + 1 < 2 * m
      · dsimp only [UnrotOpenBlk] at hy_open; rw [if_pos hk] at hy_open
        obtain ⟨rfl, rfl⟩ := hSameSector s s' y z (le_of_lt hy_open.2.1) hz.2.1
          (lt_of_le_of_lt hpNar.2.1 (by linarith)) hEq.symm
        rcases abs_le.mp hz.2.2.2 with ⟨za, zb⟩
        have hval : j'.val ≤ k.val ∨ k.val + 1 ≤ j'.val := by omega
        rcases hval with hle | hge
        · have hR : (j'.val : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hle
          linarith [hy_open.2.2.2.1]
        · have hR : ((k.val + 1 : ℕ) : ℝ) ≤ (j'.val : ℝ) := by exact_mod_cast hge
          push_cast at hR; linarith [hy_open.2.2.2.2]
      · dsimp only [UnrotOpenBlk] at hy_open; rw [if_neg hk] at hy_open
        have hy1_abs : |y 1| = y 1 := abs_of_nonneg (by linarith [hy_open.2.1])
        have hy2_abs : |y 2| = y 2 := abs_of_nonneg (by linarith [hy_open.2.2.1])
        have hmin_gt : Rm - 15 / 8 < min (|(rot90XY s.val y) 1|) (|(rot90XY s.val y) 2|) := by
          rw [hRot_min, hy1_abs, hy2_abs]; exact lt_min hy_open.2.1 hy_open.2.2.1
        have hmin_le := hpNar.2.2
        rw [hEq] at hmin_le
        linarith

  
  have hSlitSeam : ∀ (s : Fin 4) (k : Fin (2 * m)) (x : R3),
      x ∈ P_bdry s k →
      |x 0| < c₁ → Rm < max (|x 1|) (|x 2|) → max (|x 1|) (|x 2|) < Rm + 4 →
      ∃ (s' : Fin 4) (j' : Fin (2 * m)),
        x ∈ spcNarSlabDom c₁ Rm s' j' ∧
        spcSlabEnclDom c₁ Rm s' j' ⊆ spcBlockEnclDom m c₁ Rm s k := by
    intro s k x hxB hx0_lt hmax_gt hmax_lt
    rw [hPbdry_eq_Unrot] at hxB
    rcases hxB with ⟨y, ⟨hy_blk, hy_nop⟩, rfl⟩
    rw [hRot_0] at hx0_lt
    rw [hRot_max] at hmax_gt hmax_lt
    by_cases hk : k.val + 1 < 2 * m
    · dsimp only [UnrotBlk, UnrotOpenBlk] at hy_blk hy_nop
      rw [if_pos hk] at hy_blk hy_nop
      rcases hy_blk with ⟨hy0, hy1a, hy1b, hy2a, hy2b⟩
      have hy2_abs_le : |y 2| ≤ Rm - 17 / 8 :=
        ((hBlk_unrot_props s k y (by dsimp [UnrotBlk]; rw [if_pos hk]; exact ⟨hy0, hy1a, hy1b, hy2a, hy2b⟩)).2.1 hk).1
      have hmax_y1 : max (|y 1|) (|y 2|) = y 1 := by
        rw [abs_of_nonneg (by linarith)]; exact max_eq_left (by linarith)
      rw [hmax_y1] at hmax_gt hmax_lt
      have hy2_end : y 2 = -Rm + (4 * k.val : ℝ) + 2 + 1 / 8 ∨
          y 2 = -Rm + (4 * k.val : ℝ) + 2 + 31 / 8 := by
        by_contra hboth
        push_neg at hboth
        exact hy_nop ⟨hx0_lt, hmax_gt, hmax_lt,
          lt_of_le_of_ne hy2a hboth.1.symm, lt_of_le_of_ne hy2b hboth.2⟩
      rcases hy2_end with h_lo | h_hi
      · refine ⟨s, k, ⟨y, ⟨hy0, hy1a, hy1b, abs_le.mpr ⟨by linarith, by linarith⟩⟩, rfl⟩, ?_⟩
        dsimp only [spcSlabEnclDom, spcBlockEnclDom]; rw [if_pos hk]
        rintro _ ⟨u, ⟨hu0, hu1a, hu1b, hu2⟩, rfl⟩
        rcases abs_lt.mp hu2 with ⟨u2a, u2b⟩
        exact ⟨u, ⟨hu0, by linarith, hu1b, by linarith, by linarith⟩, rfl⟩
      · let j' : Fin (2 * m) := ⟨k.val + 1, hk⟩
        have hcj' : -Rm + (4 * j'.val : ℝ) + 2 = -Rm + (4 * k.val : ℝ) + 2 + 4 := by
          dsimp [j']; push_cast; ring
        refine ⟨s, j', ⟨y, ⟨hy0, hy1a, hy1b, ?_⟩, rfl⟩, ?_⟩
        · rw [hcj']; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · dsimp only [spcSlabEnclDom, spcBlockEnclDom]; rw [if_pos hk]
          rintro _ ⟨u, ⟨hu0, hu1a, hu1b, hu2⟩, rfl⟩
          rw [hcj'] at hu2
          rcases abs_lt.mp hu2 with ⟨u2a, u2b⟩
          exact ⟨u, ⟨hu0, by linarith, hu1b, by linarith, by linarith⟩, rfl⟩
    · dsimp only [UnrotBlk, UnrotOpenBlk] at hy_blk hy_nop
      rw [if_neg hk] at hy_blk hy_nop
      rcases hy_blk with ⟨hy0, hy1, hy2, hmax_lo, hmax_hi⟩
      have hck_eq : -Rm + (4 * k.val : ℝ) + 2 = Rm - 2 := (hck_bounds k).2.2.2 hk
      have hmax_pos : max (|y 1|) (|y 2|) = max (y 1) (y 2) := by
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      rw [hmax_pos] at hmax_gt hmax_lt
      have hy_end : y 1 = Rm - 15 / 8 ∨ y 2 = Rm - 15 / 8 := by
        by_contra hboth
        push_neg at hboth
        exact hy_nop ⟨hx0_lt, lt_of_le_of_ne hy1 hboth.1.symm,
          lt_of_le_of_ne hy2 hboth.2.symm, hmax_gt, hmax_lt⟩
      rcases hy_end with hy1_eq | hy2_eq
      · let s_next : Fin 4 := ⟨(s.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
        let j0 : Fin (2 * m) := ⟨0, by omega⟩
        have hy2_max : max (y 1) (y 2) = y 2 := by
          by_contra hne
          have hle : y 2 ≤ y 1 := le_of_not_gt (fun hgt => hne (max_eq_right (le_of_lt hgt)))
          have : max (y 1) (y 2) = y 1 := max_eq_left hle
          linarith
        rw [hy2_max] at hmax_gt hmax_lt
        let z : R3 := BraidClosure.mkR3 (y 0) (y 2) (-y 1)
        have hRot_zy : rot90XY s.val y = rot90XY s_next.val z := by
          have h1 : y = rot90XY 1 z := by
            dsimp only [rot90XY]; have hm1 : 1 % 4 = 1 := rfl; rw [hm1, hRotXY_1]
            ext i; fin_cases i <;> dsimp [z, rot90Once, BraidClosure.mkR3] <;> ring
          conv_lhs => rw [h1]
          rw [hRot_add]; dsimp only [s_next]; rw [hRot_mod]
        refine ⟨s_next, j0, ?_, ?_⟩
        · rw [hRot_zy]
          refine ⟨z, ?_, rfl⟩
          have hz0 : z 0 = y 0 := rfl
          have hz1 : z 1 = y 2 := rfl
          have hz2 : z 2 = -y 1 := rfl
          have hj0_val : (j0.val : ℝ) = 0 := by dsimp [j0]; norm_num
          change |z 0| ≤ c₁ ∧ Rm ≤ z 1 ∧ z 1 ≤ Rm + 4 ∧ |z 2 - (-Rm + (4 * j0.val : ℝ) + 2)| ≤ 1 / 8
          rw [hz0, hz1, hz2, hj0_val]
          exact ⟨hy0, le_of_lt hmax_gt, le_of_lt hmax_lt, abs_le.mpr ⟨by linarith, by linarith⟩⟩
        · dsimp only [spcSlabEnclDom, spcBlockEnclDom]; rw [if_neg hk]
          rintro _ ⟨u, ⟨hu0, hu1a, hu1b, hu2⟩, rfl⟩
          have hj0_val : (j0.val : ℝ) = 0 := by dsimp [j0]; norm_num
          rw [hj0_val] at hu2
          rcases abs_lt.mp hu2 with ⟨u2a, u2b⟩
          let w : R3 := rot90XY 1 u
          have hRot_uw : rot90XY s_next.val u = rot90XY s.val w := by
            dsimp only [s_next]; rw [hRot_mod, ← hRot_add]
          rw [hRot_uw]
          refine ⟨w, ?_, rfl⟩
          have hw0 : w 0 = u 0 := hRot_0 1 u
          have hw1 : w 1 = -u 2 := by
            dsimp only [w, rot90XY]; have hm1 : 1 % 4 = 1 := rfl; rw [hm1, hRotXY_1]
            dsimp [rot90Once, BraidClosure.mkR3]
          have hw2 : w 2 = u 1 := by
            dsimp only [w, rot90XY]; have hm1 : 1 % 4 = 1 := rfl; rw [hm1, hRotXY_1]
            dsimp [rot90Once, BraidClosure.mkR3]
          simp only [Set.mem_setOf_eq]
          rw [hw0, hw1, hw2]
          exact ⟨hu0, by linarith, by linarith,
            le_trans (by linarith) (le_max_right _ _), max_le (by linarith) hu1b⟩
      · have hy1_max : max (y 1) (y 2) = y 1 := by
          by_contra hne
          have hle : y 1 ≤ y 2 := le_of_not_gt (fun hgt => hne (max_eq_left (le_of_lt hgt)))
          have : max (y 1) (y 2) = y 2 := max_eq_right hle
          linarith
        rw [hy1_max] at hmax_gt hmax_lt
        refine ⟨s, k, ⟨y, ?_, rfl⟩, ?_⟩
        · rw [hck_eq]
          exact ⟨hy0, le_of_lt hmax_gt, le_of_lt hmax_lt, abs_le.mpr ⟨by linarith, by linarith⟩⟩
        · dsimp only [spcSlabEnclDom, spcBlockEnclDom]; rw [if_neg hk]
          rintro _ ⟨u, ⟨hu0, hu1a, hu1b, hu2⟩, rfl⟩
          rw [hck_eq] at hu2
          rcases abs_lt.mp hu2 with ⟨u2a, u2b⟩
          exact ⟨u, ⟨hu0, by linarith, by linarith,
            le_trans (by linarith) (le_max_left _ _), max_le hu1b (by linarith)⟩, rfl⟩

  
  have hConj7 : (spcShellOuterBdry c₁ Rm \ U_all) ∪ (D_nar_all \ U_all) =
      ⋃ (s : Fin 4) (k : Fin (2 * m)), P_bdry s k := by
    apply Set.Subset.antisymm
    · rintro x (⟨⟨hxDm, hOut⟩, hxNotU⟩ | ⟨hxNarAll, hxNotU⟩)
      · have hxInP : x ∈ ⋃ (s : Fin 4) (k : Fin (2 * m)), P s k := by
          rw [← hConj5]; exact ⟨hxDm, hxNotU⟩
        obtain ⟨s, k, hxP⟩ := Set.mem_iUnion₂.mp hxInP
        rw [hP_eq_Unrot] at hxP
        rcases hxP with ⟨y, hy, rfl⟩
        refine Set.mem_iUnion₂.mpr ⟨s, k, ?_⟩
        rw [hPbdry_eq_Unrot]
        refine ⟨y, ⟨hy, fun hy_open => ?_⟩, rfl⟩
        rw [hRot_0, hRot_max] at hOut
        by_cases hk : k.val + 1 < 2 * m
        · dsimp only [UnrotOpenBlk] at hy_open; rw [if_pos hk] at hy_open
          have hy2_abs := ((hBlk_unrot_props s k y hy).2.1 hk).1
          have hmax_y : max (|y 1|) (|y 2|) = y 1 := by
            rw [abs_of_nonneg (by linarith [hy_open.2.1])]
            exact max_eq_left (by linarith [hy_open.2.1])
          rw [hmax_y] at hOut
          rcases hOut with h0 | h1 | h2 <;> linarith [hy_open.1, hy_open.2.1, hy_open.2.2.1]
        · dsimp only [UnrotOpenBlk] at hy_open; rw [if_neg hk] at hy_open
          have hmax_y : max (|y 1|) (|y 2|) = max (y 1) (y 2) := by
            rw [abs_of_nonneg (by linarith [hy_open.2.1]),
                abs_of_nonneg (by linarith [hy_open.2.2.1])]
          rw [hmax_y] at hOut
          rcases hOut with h0 | h1 | h2 <;> linarith [hy_open.1, hy_open.2.2.2.1, hy_open.2.2.2.2]
      · obtain ⟨s', j', hxNar⟩ := Set.mem_iUnion₂.mp hxNarAll
        rcases hxNar with ⟨z, hz, rfl⟩
        have hxDm : rot90XY s'.val z ∈ D_m := (hNar_unrot_props s' j' z hz).1
        have hxInP : rot90XY s'.val z ∈ ⋃ (s : Fin 4) (k : Fin (2 * m)), P s k := by
          rw [← hConj5]; exact ⟨hxDm, hxNotU⟩
        obtain ⟨s, k, hxP⟩ := Set.mem_iUnion₂.mp hxInP
        exact Set.mem_iUnion₂.mpr ⟨s, k, (hConj4 s k s' j').2 ⟨hxP, ⟨z, hz, rfl⟩⟩⟩
    · intro x hx
      obtain ⟨s, k, hxB⟩ := Set.mem_iUnion₂.mp hx
      have hxP : x ∈ P s k := by
        rcases hxB with ⟨u, ⟨hu_cl, _⟩, rfl⟩; exact ⟨u, hu_cl, rfl⟩
      have hxDmU : x ∈ D_m \ U_all := by
        rw [hConj5]; exact Set.mem_iUnion₂.mpr ⟨s, k, hxP⟩
      rcases hxDmU with ⟨⟨hx0, hx_lo, hx_hi⟩, hxNotU⟩
      by_cases hOut : |x 0| = c₁ ∨ max (|x 1|) (|x 2|) = Rm ∨ max (|x 1|) (|x 2|) = Rm + 4
      · exact Or.inl ⟨⟨⟨hx0, hx_lo, hx_hi⟩, hOut⟩, hxNotU⟩
      · push_neg at hOut
        obtain ⟨s', j', hxNar, _⟩ := hSlitSeam s k x hxB
          (lt_of_le_of_ne hx0 hOut.1)
          (lt_of_le_of_ne hx_lo hOut.2.1.symm)
          (lt_of_le_of_ne hx_hi hOut.2.2)
        exact Or.inr ⟨Set.mem_iUnion₂.mpr ⟨s', j', hxNar⟩, hxNotU⟩

  
  let UnrotEncl : Fin (2 * m) → Set R3 := fun k =>
    if k.val + 1 < 2 * m then
      let ck : ℝ := -Rm + (4 * k.val : ℝ) + 2
      {w : R3 | |w 0| ≤ c₁ ∧ Rm - 1 / 4 ≤ w 1 ∧ w 1 ≤ Rm + 17 / 4 ∧
        ck - 7 / 8 ≤ w 2 ∧ w 2 ≤ ck + 39 / 8}
    else
      {w : R3 | |w 0| ≤ c₁ ∧ Rm - 23 / 8 ≤ w 1 ∧ Rm - 23 / 8 ≤ w 2 ∧
        Rm - 1 / 4 ≤ max (w 1) (w 2) ∧ max (w 1) (w 2) ≤ Rm + 17 / 4}

  have hEncl_eq_Unrot : ∀ (s : Fin 4) (k : Fin (2 * m)),
      spcBlockEnclDom m c₁ Rm s k = rot90XY s.val '' UnrotEncl k := by
    intro s k
    by_cases hk : k.val + 1 < 2 * m
    · dsimp only [spcBlockEnclDom, UnrotEncl]; rw [if_pos hk, if_pos hk]
    · dsimp only [spcBlockEnclDom, UnrotEncl]; rw [if_neg hk, if_neg hk]

  let qCoord : Fin (2 * m) → ℝ := fun k =>
    if k.val + 1 < 2 * m then -Rm + (4 * k.val : ℝ) + 4 else Rm + 2

  have hCap1_eval : ∀ (s : Fin 4) (k : Fin (2 * m)),
      spcBlockChartFwd m c₁ δ_x Rm s k (BraidClosure.mkR3 1 0 0) =
      rot90XY s.val (BraidClosure.mkR3 c₁ (Rm + 2) (qCoord k)) := by
    intro s k
    have hs0_1 : sScaleCoord c₁ δ_x 1 = c₁ := by
      rw [hScale_id hc₁_pos (by norm_num : |(1 : ℝ)| ≤ 1)]; ring
    have hR0 : lHexRadFwd 0 = 2 := by
      rw [hlHexRadFwd_mid (by norm_num) (by norm_num)]; ring
    by_cases hk : k.val + 1 < 2 * m
    · dsimp only [spcBlockChartFwd, qCoord]; rw [if_pos hk, if_pos hk]
      have hs2_0 : sScaleCoord (15 / 8) (1 / 32) 0 = 0 := by
        rw [hScale_id (by norm_num) (by norm_num : |(0 : ℝ)| ≤ 1)]; ring
      congr 1; ext i; fin_cases i <;> dsimp [BraidClosure.mkR3]
      · exact hs0_1
      · rw [hR0]
      · rw [hs2_0]; ring
    · dsimp only [spcBlockChartFwd, qCoord]; rw [if_neg hk, if_neg hk]
      have hG1 : (1 : ℝ) < 2 + 15 / 8 := by norm_num
      have hG7 : (2 : ℝ) + 15 / 8 < 7 := by norm_num
      have hPsi0 := (hlHexPsi_props hG1 hG7).1
      congr 1; ext i; fin_cases i <;> dsimp [BraidClosure.mkR3, lHexFwd2D]
      · exact hs0_1
      · rw [hR0, max_eq_left (le_refl 0), hPsi0]; ring
      · rw [hR0, neg_zero, max_eq_left (le_refl 0), hPsi0]; ring

  have hqCoord_bounds : ∀ k : Fin (2 * m),
      -Rm + 4 ≤ qCoord k ∧ qCoord k ≤ Rm + 2 ∧
      (k.val + 1 < 2 * m → qCoord k ≤ Rm - 4) := by
    intro k
    have hck := hck_bounds k
    by_cases hk : k.val + 1 < 2 * m
    · dsimp only [qCoord]; rw [if_pos hk]
      exact ⟨by linarith [hck.1], by linarith [hck.2.2.1 hk], fun _ => by linarith [hck.2.2.1 hk]⟩
    · dsimp only [qCoord]; rw [if_neg hk]
      exact ⟨by linarith, le_refl _, fun h => False.elim (hk h)⟩

  have hQuarterFat : ∀ (s : Fin 4) (k : Fin (2 * m)) (x : R3),
      x ∈ P s k → ∀ w : R3, |w 0| ≤ c₁ → |w 1 - x 1| ≤ 1 / 4 → |w 2 - x 2| ≤ 1 / 4 →
        w ∈ spcBlockEnclDom m c₁ Rm s k := by
    intro s k x hxP w hw0 hw1 hw2
    rw [hP_eq_Unrot] at hxP
    rcases hxP with ⟨y, hy, rfl⟩
    let v : R3 := rot90XY (4 - s.val % 4) w
    have hw_eq : w = rot90XY s.val v := (hRot_right s.val w).symm
    have hdiff := hRot_diff12 (4 - s.val % 4) w (rot90XY s.val y) hw1 hw2
    rw [hRot_left] at hdiff
    change |v 1 - y 1| ≤ 1 / 4 ∧ |v 2 - y 2| ≤ 1 / 4 at hdiff
    rcases abs_le.mp hdiff.1 with ⟨v1a, v1b⟩
    rcases abs_le.mp hdiff.2 with ⟨v2a, v2b⟩
    have hv0 : |v 0| ≤ c₁ := by dsimp [v]; rw [hRot_0]; exact hw0
    rw [hEncl_eq_Unrot, hw_eq]
    refine ⟨v, ?_, rfl⟩
    by_cases hk : k.val + 1 < 2 * m
    · dsimp only [UnrotBlk] at hy; rw [if_pos hk] at hy
      rcases hy with ⟨_, hy1a, hy1b, hy2a, hy2b⟩
      dsimp only [UnrotEncl]; rw [if_pos hk]
      exact ⟨hv0, by linarith, by linarith, by linarith, by linarith⟩
    · dsimp only [UnrotBlk] at hy; rw [if_neg hk] at hy
      rcases hy with ⟨_, hy1, hy2, hmax_lo, hmax_hi⟩
      have hy1_hi : y 1 ≤ Rm + 4 := le_trans (le_max_left _ _) hmax_hi
      have hy2_hi : y 2 ≤ Rm + 4 := le_trans (le_max_right _ _) hmax_hi
      dsimp only [UnrotEncl]; rw [if_neg hk]
      refine ⟨hv0, by linarith, by linarith, ?_, max_le (by linarith) (by linarith)⟩
      rcases le_max_iff.mp hmax_lo with h1 | h2
      · exact le_trans (by linarith) (le_max_left _ _)
      · exact le_trans (by linarith) (le_max_right _ _)

  have hConj8 : ∀ (s : Fin 4) (k : Fin (2 * m)),
      IsCompact (spcBlockEnclDom m c₁ Rm s k) ∧
      spcBlockStarCenter m Rm s k ∈ spcBlockEnclDom m c₁ Rm s k ∧
      (∀ w ∈ spcBlockEnclDom m c₁ Rm s k, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - t) • spcBlockStarCenter m Rm s k + t • w ∈ spcBlockEnclDom m c₁ Rm s k) ∧
      c₁ < |(spcBlockChartFwd m c₁ δ_x Rm s k (BraidClosure.mkR3 (17 / 16) 0 0)) 0| ∧
      |(spcBlockChartFwd m c₁ δ_x Rm s k (BraidClosure.mkR3 1 0 0)) 0| = c₁ ∧
      spcBlockChartFwd m c₁ δ_x Rm s k (BraidClosure.mkR3 1 0 0) ∈ spcBlockEnclDom m c₁ Rm s k ∧
      (∀ (s₂ : Fin 4) (k₂ : Fin (2 * m)), (s, k) ≠ (s₂, k₂) →
        spcBlockChartFwd m c₁ δ_x Rm s₂ k₂ (BraidClosure.mkR3 1 0 0) ∉ spcBlockEnclDom m c₁ Rm s k) ∧
      (∀ x ∈ P_bdry s k,
        (|x 0| = c₁ ∧ x ∈ spcBlockEnclDom m c₁ Rm s k) ∨
        (|x 0| ≤ c₁ ∧ max (|x 1|) (|x 2|) = Rm ∧
          ∀ w : R3, |w 0| ≤ c₁ → |w 1 - x 1| ≤ 1 / 4 → |w 2 - x 2| ≤ 1 / 4 →
            w ∈ spcBlockEnclDom m c₁ Rm s k) ∨
        (|x 0| ≤ c₁ ∧ max (|x 1|) (|x 2|) = Rm + 4 ∧
          ∀ w : R3, |w 0| ≤ c₁ → |w 1 - x 1| ≤ 1 / 4 → |w 2 - x 2| ≤ 1 / 4 →
            w ∈ spcBlockEnclDom m c₁ Rm s k) ∨
        (∃ (s' : Fin 4) (j' : Fin (2 * m)),
          x ∈ spcNarSlabDom c₁ Rm s' j' ∧
          spcSlabEnclDom c₁ Rm s' j' ⊆ spcBlockEnclDom m c₁ Rm s k)) ∧
      (∀ x ∈ P s k, ∀ w ∈ spcBlockEnclDom m c₁ Rm s k, ∀ i : Fin 3, |x i - w i| ≤ 55 / 8) := by
    intro s k
    
    have hComp_encl : IsCompact (spcBlockEnclDom m c₁ Rm s k) := by
      rw [hEncl_eq_Unrot]
      have hComp_U : IsCompact (UnrotEncl k) := by
        refine IsCompact.of_isClosed_subset (hCompactCube (Rm + 6) (by linarith)) ?_ ?_
        · by_cases hk : k.val + 1 < 2 * m
          · dsimp only [UnrotEncl]; rw [if_pos hk]
            let ck : ℝ := -Rm + (4 * k.val : ℝ) + 2
            have hEq : {w : R3 | |w 0| ≤ c₁ ∧ Rm - 1 / 4 ≤ w 1 ∧ w 1 ≤ Rm + 17 / 4 ∧
                ck - 7 / 8 ≤ w 2 ∧ w 2 ≤ ck + 39 / 8} =
                {w : R3 | |w 0| ≤ c₁} ∩ {w : R3 | Rm - 1 / 4 ≤ w 1} ∩
                {w : R3 | w 1 ≤ Rm + 17 / 4} ∩ {w : R3 | ck - 7 / 8 ≤ w 2} ∩
                {w : R3 | w 2 ≤ ck + 39 / 8} := by
              ext w; simp only [Set.mem_setOf_eq, Set.mem_inter_iff]; tauto
            rw [hEq]
            exact ((((isClosed_le (hCont_coord 0).abs continuous_const).inter
              (isClosed_le continuous_const (hCont_coord 1))).inter
              (isClosed_le (hCont_coord 1) continuous_const)).inter
              (isClosed_le continuous_const (hCont_coord 2))).inter
              (isClosed_le (hCont_coord 2) continuous_const)
          · dsimp only [UnrotEncl]; rw [if_neg hk]
            have hContMax : Continuous (fun w : R3 => max (w 1) (w 2)) :=
              (hCont_coord 1).max (hCont_coord 2)
            have hEq : {w : R3 | |w 0| ≤ c₁ ∧ Rm - 23 / 8 ≤ w 1 ∧ Rm - 23 / 8 ≤ w 2 ∧
                Rm - 1 / 4 ≤ max (w 1) (w 2) ∧ max (w 1) (w 2) ≤ Rm + 17 / 4} =
                {w : R3 | |w 0| ≤ c₁} ∩ {w : R3 | Rm - 23 / 8 ≤ w 1} ∩
                {w : R3 | Rm - 23 / 8 ≤ w 2} ∩ {w : R3 | Rm - 1 / 4 ≤ max (w 1) (w 2)} ∩
                {w : R3 | max (w 1) (w 2) ≤ Rm + 17 / 4} := by
              ext w; simp only [Set.mem_setOf_eq, Set.mem_inter_iff]; tauto
            rw [hEq]
            exact ((((isClosed_le (hCont_coord 0).abs continuous_const).inter
              (isClosed_le continuous_const (hCont_coord 1))).inter
              (isClosed_le continuous_const (hCont_coord 2))).inter
              (isClosed_le continuous_const hContMax)).inter
              (isClosed_le hContMax continuous_const)
        · intro w hw i
          by_cases hk : k.val + 1 < 2 * m
          · dsimp only [UnrotEncl] at hw; rw [if_pos hk] at hw
            rcases hw with ⟨hw0, hw1a, hw1b, hw2a, hw2b⟩
            have hck := hck_bounds k
            have hck_lo := hck.1; have hck_hi := hck.2.2.1 hk
            fin_cases i
            · change |w 0| ≤ Rm + 6; linarith
            · change |w 1| ≤ Rm + 6; exact abs_le.mpr ⟨by linarith, by linarith⟩
            · change |w 2| ≤ Rm + 6; exact abs_le.mpr ⟨by linarith, by linarith⟩
          · dsimp only [UnrotEncl] at hw; rw [if_neg hk] at hw
            rcases hw with ⟨hw0, hw1, hw2, _, hmax_hi⟩
            have hw1_hi : w 1 ≤ Rm + 17 / 4 := le_trans (le_max_left _ _) hmax_hi
            have hw2_hi : w 2 ≤ Rm + 17 / 4 := le_trans (le_max_right _ _) hmax_hi
            fin_cases i
            · change |w 0| ≤ Rm + 6; linarith
            · change |w 1| ≤ Rm + 6; exact abs_le.mpr ⟨by linarith, by linarith⟩
            · change |w 2| ≤ Rm + 6; exact abs_le.mpr ⟨by linarith, by linarith⟩
      exact hComp_U.image (hRot_cont s.val)
    
    have hStar_mem : spcBlockStarCenter m Rm s k ∈ spcBlockEnclDom m c₁ Rm s k := by
      rw [hEncl_eq_Unrot]
      by_cases hk : k.val + 1 < 2 * m
      · dsimp only [spcBlockStarCenter, UnrotEncl]; rw [if_pos hk, if_pos hk]
        refine ⟨_, ?_, rfl⟩
        dsimp [BraidClosure.mkR3]
        exact ⟨by rw [abs_zero]; linarith, by linarith, by linarith, by linarith, by linarith⟩
      · dsimp only [spcBlockStarCenter, UnrotEncl]; rw [if_neg hk, if_neg hk]
        refine ⟨_, ?_, rfl⟩
        dsimp [BraidClosure.mkR3]; rw [max_self]
        exact ⟨by rw [abs_zero]; linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hStar_seg : ∀ w ∈ spcBlockEnclDom m c₁ Rm s k, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - t) • spcBlockStarCenter m Rm s k + t • w ∈ spcBlockEnclDom m c₁ Rm s k := by
      intro w hw t ⟨ht0, ht1⟩
      rw [hEncl_eq_Unrot] at hw ⊢
      rcases hw with ⟨v, hv, rfl⟩
      by_cases hk : k.val + 1 < 2 * m
      · dsimp only [spcBlockStarCenter]; rw [if_pos hk, hRot_comb]
        dsimp only [UnrotEncl] at hv ⊢; rw [if_pos hk] at hv ⊢
        rcases hv with ⟨hv0, hv1a, hv1b, hv2a, hv2b⟩
        refine ⟨_, ?_, rfl⟩
        dsimp [BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hz0 : |(1 - t) * 0 + t * v 0| ≤ c₁ := by
          rw [mul_zero, zero_add, abs_mul, abs_of_nonneg ht0]; nlinarith [abs_nonneg (v 0)]
        exact ⟨hz0, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
      · dsimp only [spcBlockStarCenter]; rw [if_neg hk, hRot_comb]
        dsimp only [UnrotEncl] at hv ⊢; rw [if_neg hk] at hv ⊢
        rcases hv with ⟨hv0, hv1, hv2, hmax_lo, hmax_hi⟩
        have hv1_hi : v 1 ≤ Rm + 17 / 4 := le_trans (le_max_left _ _) hmax_hi
        have hv2_hi : v 2 ≤ Rm + 17 / 4 := le_trans (le_max_right _ _) hmax_hi
        refine ⟨_, ?_, rfl⟩
        dsimp [BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hz0 : |(1 - t) * 0 + t * v 0| ≤ c₁ := by
          rw [mul_zero, zero_add, abs_mul, abs_of_nonneg ht0]; nlinarith [abs_nonneg (v 0)]
        refine ⟨hz0, by nlinarith, by nlinarith, ?_, max_le (by nlinarith) (by nlinarith)⟩
        rcases le_max_iff.mp hmax_lo with h1 | h2
        · exact le_trans (by nlinarith) (le_max_left _ _)
        · exact le_trans (by nlinarith) (le_max_right _ _)
    
    have hCap_out : c₁ < |(spcBlockChartFwd m c₁ δ_x Rm s k (BraidClosure.mkR3 (17 / 16) 0 0)) 0| := by
      have hx0 : (spcBlockChartFwd m c₁ δ_x Rm s k (BraidClosure.mkR3 (17 / 16) 0 0)) 0 =
          sScaleCoord c₁ δ_x (17 / 16) := by
        by_cases hk : k.val + 1 < 2 * m
        · dsimp only [spcBlockChartFwd]; rw [if_pos hk, hRot_0, hMk0, hMk0]
        · dsimp only [spcBlockChartFwd]; rw [if_neg hk, hRot_0, hMk0, hMk0]
      rw [hx0, hScale_at_1716 hc₁_pos hδx_pos, abs_of_pos (by linarith)]
      linarith
    have hCap_c1 : |(spcBlockChartFwd m c₁ δ_x Rm s k (BraidClosure.mkR3 1 0 0)) 0| = c₁ := by
      rw [hCap1_eval, hRot_0, hMk0, abs_of_pos hc₁_pos]
    have hCap_in_encl : spcBlockChartFwd m c₁ δ_x Rm s k (BraidClosure.mkR3 1 0 0) ∈
        spcBlockEnclDom m c₁ Rm s k := by
      rw [hCap1_eval, hEncl_eq_Unrot]
      refine ⟨_, ?_, rfl⟩
      by_cases hk : k.val + 1 < 2 * m
      · dsimp only [UnrotEncl, qCoord]; rw [if_pos hk, if_pos hk]
        dsimp [BraidClosure.mkR3]
        exact ⟨le_of_eq (abs_of_pos hc₁_pos), by linarith, by linarith, by linarith, by linarith⟩
      · dsimp only [UnrotEncl, qCoord]; rw [if_neg hk, if_neg hk]
        dsimp [BraidClosure.mkR3]; rw [max_self]
        exact ⟨le_of_eq (abs_of_pos hc₁_pos), by linarith, by linarith, by linarith, by linarith⟩
    
    have hCap_sep : ∀ (s₂ : Fin 4) (k₂ : Fin (2 * m)), (s, k) ≠ (s₂, k₂) →
        spcBlockChartFwd m c₁ δ_x Rm s₂ k₂ (BraidClosure.mkR3 1 0 0) ∉
          spcBlockEnclDom m c₁ Rm s k := by
      intro s₂ k₂ hne hmem
      rw [hCap1_eval, hEncl_eq_Unrot] at hmem
      rcases hmem with ⟨w, hw, hEq⟩
      let q₂ : R3 := BraidClosure.mkR3 c₁ (Rm + 2) (qCoord k₂)
      have hw_eq : w = rot90XY (4 - s.val % 4 + s₂.val) q₂ := by
        have h := congrArg (rot90XY (4 - s.val % 4)) hEq
        rwa [hRot_left, hRot_add] at h
      have hq2_bd := hqCoord_bounds k₂
      have hw1_lo : Rm - 23 / 8 ≤ w 1 := by
        by_cases hk : k.val + 1 < 2 * m
        · dsimp only [UnrotEncl] at hw; rw [if_pos hk] at hw; linarith [hw.2.1]
        · dsimp only [UnrotEncl] at hw; rw [if_neg hk] at hw; exact hw.2.1
      have hw2_lo_all : -Rm + 9 / 8 ≤ w 2 := by
        by_cases hk : k.val + 1 < 2 * m
        · dsimp only [UnrotEncl] at hw; rw [if_pos hk] at hw
          linarith [(hck_bounds k).1, hw.2.2.2.1]
        · dsimp only [UnrotEncl] at hw; rw [if_neg hk] at hw
          linarith [hw.2.2.1]
      have hd : (4 - s.val % 4 + s₂.val) % 4 = 0 ∨
          (4 - s.val % 4 + s₂.val) % 4 = 1 ∨
          (4 - s.val % 4 + s₂.val) % 4 = 2 ∨
          (4 - s.val % 4 + s₂.val) % 4 = 3 := by omega
      rcases hd with h0 | h1 | h2 | h3
      · have hs_eq : s = s₂ := by
          have := s.isLt; have := s₂.isLt; exact Fin.ext (by omega)
        have hk_ne : k ≠ k₂ := fun hk_eq => hne (Prod.ext hs_eq hk_eq)
        have hval_ne : k.val ≠ k₂.val := fun hv => hk_ne (Fin.ext hv)
        have hw_q : w = q₂ := by rw [hw_eq]; dsimp only [rot90XY]; rw [h0]; rfl
        have hw2_q : w 2 = qCoord k₂ := by rw [hw_q]; rfl
        by_cases hk : k.val + 1 < 2 * m <;> by_cases hk₂ : k₂.val + 1 < 2 * m
        · dsimp only [UnrotEncl] at hw; rw [if_pos hk] at hw
          dsimp only [qCoord] at hw2_q; rw [if_pos hk₂] at hw2_q
          rcases lt_or_gt_of_ne hval_ne with hlt | hgt
          · have hR : ((k.val + 1 : ℕ) : ℝ) ≤ (k₂.val : ℝ) := by exact_mod_cast hlt
            push_cast at hR; linarith [hw.2.2.2.2]
          · have hR : ((k₂.val + 1 : ℕ) : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hgt
            push_cast at hR; linarith [hw.2.2.2.1]
        · dsimp only [UnrotEncl] at hw; rw [if_pos hk] at hw
          dsimp only [qCoord] at hw2_q; rw [if_neg hk₂] at hw2_q
          linarith [(hck_bounds k).2.2.1 hk, hw.2.2.2.2]
        · dsimp only [UnrotEncl] at hw; rw [if_neg hk] at hw
          have hq_le := hq2_bd.2.2 hk₂
          linarith [hw.2.2.1]
        · have := k.isLt; have := k₂.isLt; omega
      · have hw1_val : w 1 = -qCoord k₂ := by
          rw [hw_eq]; dsimp only [rot90XY]; rw [h1, hRotXY_1]; dsimp [q₂, rot90Once, BraidClosure.mkR3]
        linarith [hq2_bd.1]
      · have hw1_val : w 1 = -(Rm + 2) := by
          rw [hw_eq]; dsimp only [rot90XY]; rw [h2, hRotXY_2]; dsimp [q₂, rot90Once, BraidClosure.mkR3]
        linarith
      · have hw2_val : w 2 = -(Rm + 2) := by
          rw [hw_eq]; dsimp only [rot90XY]; rw [h3, hRotXY_3]
          dsimp [q₂, rot90Once, BraidClosure.mkR3]
        linarith
    
    have hBdry_4way : ∀ x ∈ P_bdry s k,
        (|x 0| = c₁ ∧ x ∈ spcBlockEnclDom m c₁ Rm s k) ∨
        (|x 0| ≤ c₁ ∧ max (|x 1|) (|x 2|) = Rm ∧
          ∀ w : R3, |w 0| ≤ c₁ → |w 1 - x 1| ≤ 1 / 4 → |w 2 - x 2| ≤ 1 / 4 →
            w ∈ spcBlockEnclDom m c₁ Rm s k) ∨
        (|x 0| ≤ c₁ ∧ max (|x 1|) (|x 2|) = Rm + 4 ∧
          ∀ w : R3, |w 0| ≤ c₁ → |w 1 - x 1| ≤ 1 / 4 → |w 2 - x 2| ≤ 1 / 4 →
            w ∈ spcBlockEnclDom m c₁ Rm s k) ∨
        (∃ (s' : Fin 4) (j' : Fin (2 * m)),
          x ∈ spcNarSlabDom c₁ Rm s' j' ∧
          spcSlabEnclDom c₁ Rm s' j' ⊆ spcBlockEnclDom m c₁ Rm s k) := by
      intro x hxB
      have hxP : x ∈ P s k := by
        rcases hxB with ⟨u, ⟨hu_cl, _⟩, rfl⟩; exact ⟨u, hu_cl, rfl⟩
      have hxDm : x ∈ D_m := by
        have h : x ∈ D_m \ U_all := by
          rw [hConj5]; exact Set.mem_iUnion₂.mpr ⟨s, k, hxP⟩
        exact h.1
      rcases hxDm with ⟨hx0, hx_lo, hx_hi⟩
      by_cases hc0 : |x 0| = c₁
      · exact Or.inl ⟨hc0, hQuarterFat s k x hxP x hx0
          (by rw [sub_self, abs_zero]; norm_num) (by rw [sub_self, abs_zero]; norm_num)⟩
      · by_cases hc1 : max (|x 1|) (|x 2|) = Rm
        · exact Or.inr (Or.inl ⟨hx0, hc1, hQuarterFat s k x hxP⟩)
        · by_cases hc2 : max (|x 1|) (|x 2|) = Rm + 4
          · exact Or.inr (Or.inr (Or.inl ⟨hx0, hc2, hQuarterFat s k x hxP⟩))
          · exact Or.inr (Or.inr (Or.inr (hSlitSeam s k x hxB
              (lt_of_le_of_ne hx0 hc0)
              (lt_of_le_of_ne hx_lo (Ne.symm hc1))
              (lt_of_le_of_ne hx_hi hc2))))
    
    have hBlk_drift : ∀ x ∈ P s k, ∀ w ∈ spcBlockEnclDom m c₁ Rm s k, ∀ i : Fin 3,
        |x i - w i| ≤ 55 / 8 := by
      intro x hxP w hwE
      rw [hP_eq_Unrot] at hxP
      rw [hEncl_eq_Unrot] at hwE
      rcases hxP with ⟨y, hy, rfl⟩
      rcases hwE with ⟨v, hv, rfl⟩
      refine hRot_diff_all s.val y v (fun i => ?_)
      by_cases hk : k.val + 1 < 2 * m
      · dsimp only [UnrotBlk] at hy; rw [if_pos hk] at hy
        dsimp only [UnrotEncl] at hv; rw [if_pos hk] at hv
        rcases hy with ⟨hy0, hy1a, hy1b, hy2a, hy2b⟩
        rcases hv with ⟨hv0, hv1a, hv1b, hv2a, hv2b⟩
        rcases abs_le.mp hy0 with ⟨y0a, y0b⟩
        rcases abs_le.mp hv0 with ⟨v0a, v0b⟩
        fin_cases i
        · change |y 0 - v 0| ≤ 55 / 8; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · change |y 1 - v 1| ≤ 55 / 8; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · change |y 2 - v 2| ≤ 55 / 8; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · dsimp only [UnrotBlk] at hy; rw [if_neg hk] at hy
        dsimp only [UnrotEncl] at hv; rw [if_neg hk] at hv
        rcases hy with ⟨hy0, hy1, hy2, _, hy_max⟩
        rcases hv with ⟨hv0, hv1, hv2, _, hv_max⟩
        have hy1_hi : y 1 ≤ Rm + 4 := le_trans (le_max_left _ _) hy_max
        have hy2_hi : y 2 ≤ Rm + 4 := le_trans (le_max_right _ _) hy_max
        have hv1_hi : v 1 ≤ Rm + 17 / 4 := le_trans (le_max_left _ _) hv_max
        have hv2_hi : v 2 ≤ Rm + 17 / 4 := le_trans (le_max_right _ _) hv_max
        rcases abs_le.mp hy0 with ⟨y0a, y0b⟩
        rcases abs_le.mp hv0 with ⟨v0a, v0b⟩
        fin_cases i
        · change |y 0 - v 0| ≤ 55 / 8; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · change |y 1 - v 1| ≤ 55 / 8; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · change |y 2 - v 2| ≤ 55 / 8; exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨hComp_encl, hStar_mem, hStar_seg, hCap_out, hCap_c1, hCap_in_encl,
      hCap_sep, hBdry_4way, hBlk_drift⟩

  
  have hConj9 : ∀ (s : Fin 4) (j : Fin (2 * m)),
      ∀ x ∈ spcNarSlabDom c₁ Rm s j, ∀ w ∈ spcSlabEnclDom c₁ Rm s j, ∀ i : Fin 3,
        |x i - w i| ≤ 17 / 4 := by
    intro s j x hxN w hwE
    rcases hxN with ⟨y, ⟨hy0, hy1a, hy1b, hy2⟩, rfl⟩
    rcases hwE with ⟨v, ⟨hv0, hv1a, hv1b, hv2⟩, rfl⟩
    rcases abs_le.mp hy0 with ⟨y0a, y0b⟩
    rcases abs_le.mp hv0 with ⟨v0a, v0b⟩
    rcases abs_le.mp hy2 with ⟨y2a, y2b⟩
    rcases abs_lt.mp hv2 with ⟨v2a, v2b⟩
    refine hRot_diff_all s.val y v (fun i => ?_)
    fin_cases i
    · change |y 0 - v 0| ≤ 17 / 4; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · change |y 1 - v 1| ≤ 17 / 4; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · change |y 2 - v 2| ≤ 17 / 4; exact abs_le.mpr ⟨by linarith, by linarith⟩

  exact ⟨hConj1, hConj2, hConj3, hConj4, hConj5, hConj6, hConj7, hConj8, hConj9⟩


theorem polyhedral_collar_sphere_jordan_enclosure (hCubeTri : ∀ (planes : List (R3 × ℝ)),
      ∃ tris : List (R3 × R3 × R3),
        IsConformingTriList tris ∧
        surfCarrier tris = plCubeBdry 1 ∧
        (∀ d ∈ tris, ∃ k : Fin 3, ∃ σ : ℝ,
          (σ = 1 ∨ σ = -1) ∧ ∀ v ∈ surfTriVerts d, v ∈ closedCube3 1 ∧ v k = σ) ∧
        (∀ d ∈ tris, ∀ p ∈ planes,
          (∀ x ∈ surfTriHull d, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ surfTriHull d, p.2 ≤ inner ℝ p.1 x)))
    (b_collar : R3 → R3)
    (hPA_col : IsPiecewiseAffineMapOn (closedCube3 (9 / 8) \ openCube3 1) b_collar)
    (hInj_bdry : Set.InjOn b_collar (plCubeBdry 1)) :
    ∃ B : Set R3,
      IsCompact B ∧
      B \ interior B = b_collar '' plCubeBdry 1 ∧
      closure (interior B) = B ∧
      (∀ (p₀ : R3) (g_top : R3 → R3),
        ContinuousOn g_top (closedCube3 1) →
        (∀ u ∈ plCubeBdry 1, g_top u = b_collar u) →
        (∀ z ∈ closedCube3 1, g_top z ≠ p₀) →
        p₀ ∉ B) :=
by
  
  obtain ⟨K₀, hSphere, hSurf⟩ :=
    (collar_boundary_triangulation_and_cone_matching.2 b_collar hPA_col hInj_bdry).1
  have hConf : IsConformingTriList K₀ := hSphere.1
  have hMan : PolySphereManifoldSpec K₀ := poly_sphere_connected_and_vertex_links K₀ hSphere
  have hNodup : K₀.Nodup := hMan.2.1
  have hVertsUniq : ∀ t₁ ∈ K₀, ∀ t₂ ∈ K₀, surfTriVerts t₁ = surfTriVerts t₂ → t₁ = t₂ :=
    hMan.2.2.2.1
  have hLoc : senc_LocalRayParityToolkitProp := generic_ray_tet_and_subdiv_parity
  obtain ⟨Ω_par, hΩ_eq, hOpen0, hOpen1, hExt, _, hNull⟩ :=
    poly_sphere_ray_parity_invariance_and_nullhomotopy hLoc K₀ hConf hMan
  have hCont_col : ContinuousOn b_collar (closedCube3 (9 / 8) \ openCube3 1) := hPA_col.1

  have hZ2_zero_ne_one : (0 : ZMod 2) ≠ 1 := by decide
  have hZ2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by
    intro a
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hZ2_jump : ∀ a b : ZMod 2, a = b + 1 → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
    intro a b h
    fin_cases b
    · right
      refine ⟨?_, rfl⟩
      rw [h]; rfl
    · left
      refine ⟨?_, rfl⟩
      rw [h]; rfl
  classical
  let S_surf : Set R3 := surfCarrier K₀
  let O₀ : Set R3 := {y : R3 | y ∉ S_surf ∧ Ω_par y = 0}
  let O₁ : Set R3 := {y : R3 | y ∉ S_surf ∧ Ω_par y = 1}
  let B : Set R3 := S_surf ∪ O₁

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hNorm_le_two_sup : ∀ (u : R3) (R : ℝ), 0 ≤ R → (∀ i : Fin 3, |u i| ≤ R) → ‖u‖ ≤ 2 * R := by
    intro u R _ hle
    have hsq : ∀ i : Fin 3, |u i| ^ 2 ≤ R ^ 2 := by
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

  have hClosedCube : ∀ R : ℝ, IsClosed (closedCube3 R) := by
    intro R
    have hEq : closedCube3 R = ⋂ i : Fin 3, {x : R3 | |x i| ≤ R} := by ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const

  have hOpenCube : ∀ R : ℝ, IsOpen (openCube3 R) := by
    intro R
    have hEq : openCube3 R = ⋂ i : Fin 3, {x : R3 | |x i| < R} := by ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const

  have hCompactCube : ∀ R : ℝ, 0 ≤ R → IsCompact (closedCube3 R) := by
    intro R hR
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * R))
      (hClosedCube R) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hNorm_le_two_sup x R hR hx

  
  have hCompl_B : Bᶜ = O₀ := by
    ext y
    simp only [B, O₀, O₁, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_and]
    constructor
    · rintro ⟨hy_not, hne1⟩
      refine ⟨hy_not, ?_⟩
      rcases hZ2_cases (Ω_par y) with h0 | h1
      · exact h0
      · exact False.elim (hne1 hy_not h1)
    · rintro ⟨hy_not, h0⟩
      refine ⟨hy_not, fun _ h1 => ?_⟩
      rw [h0] at h1
      exact hZ2_zero_ne_one h1

  have hClosed_B : IsClosed B := by
    rw [← isOpen_compl_iff, hCompl_B]
    exact hOpen0

  have hCompact_B : IsCompact B := by
    obtain ⟨R_ext, hR_pos, hOut⟩ := hExt
    refine IsCompact.of_isClosed_subset (hCompactCube R_ext (le_of_lt hR_pos)) hClosed_B ?_
    intro y hyB
    by_contra hy_out
    have hy_O0 : y ∈ O₀ := hOut y hy_out
    rw [← hCompl_B] at hy_O0
    exact hy_O0 hyB

  
  have hCrossInnerDet : ∀ u v w : R3, inner ℝ (crossR3 u v) w = det3Vec u v w := by
    intro u v w
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [crossR3, BraidClosure.mkR3, det3Vec]
    ring

  have hNonColDistinct : ∀ a b c : R3, ¬ Collinear ℝ ({a, b, c} : Set R3) →
      a ≠ b ∧ b ≠ c ∧ c ≠ a := by
    intro a b c h
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl; apply h
      have hEq : ({a, a, c} : Set R3) = {a, c} := by ext x; simp
      rw [hEq]; exact collinear_pair ℝ a c
    · rintro rfl; apply h
      have hEq : ({a, b, b} : Set R3) = {a, b} := by ext x; simp
      rw [hEq]; exact collinear_pair ℝ a b
    · rintro rfl; apply h
      have hEq : ({c, b, c} : Set R3) = {c, b} := by ext x; simp; tauto
      rw [hEq]; exact collinear_pair ℝ c b

  have hCrossNeZero : ∀ t : R3 × R3 × R3, ¬ Collinear ℝ (surfTriVerts t) →
      crossR3 (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 := by
    intro t h h0
    set a := t.1
    set b := t.2.1
    set c := t.2.2
    have hnc : ¬ Collinear ℝ ({a, b, c} : Set R3) := h
    have hab : a ≠ b := (hNonColDistinct a b c hnc).1
    set u : R3 := b - a
    set v : R3 := c - a
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr hab.symm
    have hex_i : ∃ i : Fin 3, u i ≠ 0 := by
      by_contra hall
      apply hu_ne
      ext i
      by_contra hi
      exact hall ⟨i, hi⟩
    have hcr0 : u 1 * v 2 - u 2 * v 1 = 0 := by
      have := congr_arg (fun x : R3 => x 0) h0
      simpa [crossR3, BraidClosure.mkR3] using this
    have hcr1 : u 2 * v 0 - u 0 * v 2 = 0 := by
      have := congr_arg (fun x : R3 => x 1) h0
      simpa [crossR3, BraidClosure.mkR3] using this
    have hcr2 : u 0 * v 1 - u 1 * v 0 = 0 := by
      have := congr_arg (fun x : R3 => x 2) h0
      simpa [crossR3, BraidClosure.mkR3] using this
    have hprop : ∀ i j : Fin 3, u i * v j = v i * u j := by
      intro i j
      fin_cases i <;> fin_cases j
      · ring
      · change u 0 * v 1 = v 0 * u 1; linarith
      · change u 0 * v 2 = v 0 * u 2; linarith
      · change u 1 * v 0 = v 1 * u 0; linarith
      · ring
      · change u 1 * v 2 = v 1 * u 2; linarith
      · change u 2 * v 0 = v 2 * u 0; linarith
      · change u 2 * v 1 = v 2 * u 1; linarith
      · ring
    rcases hex_i with ⟨i, hui⟩
    let r : ℝ := v i / u i
    have hc_eq : c = r • u + a := by
      ext j
      have hij := hprop i j
      have hmul : (v j - r * u j) * u i = 0 := by
        have h1 : r * u i = v i := div_mul_cancel₀ (v i) hui
        calc (v j - r * u j) * u i
            = u i * v j - (r * u i) * u j := by ring
          _ = u i * v j - v i * u j := by rw [h1]
          _ = 0 := sub_eq_zero.mpr hij
      have hzero : v j - r * u j = 0 := (mul_eq_zero.mp hmul).resolve_right hui
      have hv_j : v j = c j - a j := rfl
      rw [hv_j] at hzero
      change c j = r * u j + a j
      linarith
    apply hnc
    rw [collinear_iff_of_mem (p₀ := a) (by simp)]
    refine ⟨u, ?_⟩
    intro p hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [u, vadd_eq_add]⟩
    · exact ⟨r, by simpa [vadd_eq_add] using hc_eq⟩

  have hHullOrth : ∀ t : R3 × R3 × R3, ∀ w ∈ surfTriHull t,
      inner ℝ (crossR3 (t.2.1 - t.1) (t.2.2 - t.1)) (w - t.1) = 0 := by
    intro t
    set ν : R3 := crossR3 (t.2.1 - t.1) (t.2.2 - t.1)
    let P : Set R3 := {w : R3 | inner ℝ ν (w - t.1) = 0}
    have hSub : surfTriVerts t ⊆ P := by
      intro w hw
      rcases hw with rfl | rfl | rfl
      · change inner ℝ ν (t.1 - t.1) = 0
        rw [sub_self, inner_zero_right]
      · change inner ℝ ν (t.2.1 - t.1) = 0
        rw [hCrossInnerDet]
        unfold det3Vec; ring
      · change inner ℝ ν (t.2.2 - t.1) = 0
        rw [hCrossInnerDet]
        unfold det3Vec; ring
    have hConvP : Convex ℝ P := by
      intro x hx y hy α β _ _ hαβ
      change inner ℝ ν ((α • x + β • y) - t.1) = 0
      have hrew : (α • x + β • y) - t.1 = α • (x - t.1) + β • (y - t.1) := by
        calc (α • x + β • y) - t.1
            = (α • x + β • y) - (α + β) • t.1 := by rw [hαβ, one_smul]
          _ = α • (x - t.1) + β • (y - t.1) := by module
      have hx' : inner ℝ ν (x - t.1) = 0 := hx
      have hy' : inner ℝ ν (y - t.1) = 0 := hy
      rw [hrew, inner_add_right, inner_smul_right, inner_smul_right, hx', hy']
      ring
    exact convexHull_min hSub hConvP

  have hHullBary : ∀ t : R3 × R3 × R3, ∀ w : R3,
      w ∈ surfTriHull t ↔
        ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          w = α₀ • t.1 + α₁ • t.2.1 + α₂ • t.2.2 := by
    intro t
    let Bset : Set R3 := {w : R3 | ∃ α₀ α₁ α₂ : ℝ,
      0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
      w = α₀ • t.1 + α₁ • t.2.1 + α₂ • t.2.2}
    have hVertsSub : surfTriVerts t ⊆ Bset := by
      intro w hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
    have hConvBset : Convex ℝ Bset := by
      rintro x ⟨α₀, α₁, α₂, hα0, hα1, hα2, hαs, rfl⟩
        y ⟨β₀, β₁, β₂, hβ0, hβ1, hβ2, hβs, rfl⟩ p q hp hq hpq
      refine ⟨p * α₀ + q * β₀, p * α₁ + q * β₁, p * α₂ + q * β₂,
        by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
      module
    have hFwd : surfTriHull t ⊆ Bset := convexHull_min hVertsSub hConvBset
    intro w
    constructor
    · exact fun hw => hFwd hw
    · rintro ⟨α₀, α₁, α₂, hα0, hα1, hα2, hαs, rfl⟩
      have ha : t.1 ∈ surfTriHull t := subset_convexHull ℝ _ (by simp [surfTriVerts])
      have hb : t.2.1 ∈ surfTriHull t := subset_convexHull ℝ _ (by simp [surfTriVerts])
      have hc : t.2.2 ∈ surfTriHull t := subset_convexHull ℝ _ (by simp [surfTriVerts])
      have hConvH : Convex ℝ (surfTriHull t) := convex_convexHull ℝ (surfTriVerts t)
      rcases eq_or_lt_of_le (add_nonneg hα1 hα2) with hsum0 | hsum_pos
      · have h1 : α₁ = 0 := by linarith
        have h2 : α₂ = 0 := by linarith
        have h0 : α₀ = 1 := by linarith
        rw [h0, h1, h2]
        simpa using ha
      · let s12 : ℝ := α₁ + α₂
        have hs12_ne : s12 ≠ 0 := ne_of_gt hsum_pos
        let q : R3 := (α₁ / s12) • t.2.1 + (α₂ / s12) • t.2.2
        have hq_mem : q ∈ surfTriHull t := by
          refine hConvH hb hc (div_nonneg hα1 (le_of_lt hsum_pos))
            (div_nonneg hα2 (le_of_lt hsum_pos)) ?_
          dsimp only [s12]
          field_simp
        have hcomb : α₀ • t.1 + s12 • q ∈ surfTriHull t :=
          hConvH ha hq_mem hα0 (le_of_lt hsum_pos) (by dsimp only [s12]; linarith)
        have hEq_w : α₀ • t.1 + s12 • q = α₀ • t.1 + α₁ • t.2.1 + α₂ • t.2.2 := by
          dsimp only [q]
          rw [smul_add, smul_smul, smul_smul,
            mul_div_cancel₀ α₁ hs12_ne, mul_div_cancel₀ α₂ hs12_ne, add_assoc]
        rwa [← hEq_w]

  have hNotMemSeg : ∀ (u v w : R3) (γ₀ γ₁ γ₂ : ℝ),
      ¬ Collinear ℝ ({u, v, w} : Set R3) →
      γ₀ + γ₁ + γ₂ = 1 → 0 < γ₂ →
      γ₀ • u + γ₁ • v + γ₂ • w ∉ segment ℝ u v := by
    intro u v w γ₀ γ₁ γ₂ hnc hsum hγ2 hseg
    rw [segment_eq_image] at hseg
    rcases hseg with ⟨θ, _, hθ_eq⟩
    let r : ℝ := (θ - γ₁) / γ₂
    have hγ2_ne : γ₂ ≠ 0 := ne_of_gt hγ2
    have hw_eq : w = r • (v - u) + u := by
      have hsmul0 : γ₂ • (w - (r • (v - u) + u)) = 0 := by
        have hr_mul : γ₂ * r = θ - γ₁ := mul_div_cancel₀ (θ - γ₁) hγ2_ne
        have hγ0_eq : γ₀ = 1 - γ₁ - γ₂ := by linarith
        calc γ₂ • (w - (r • (v - u) + u))
            = γ₂ • w - (γ₂ * r) • (v - u) - γ₂ • u := by module
          _ = γ₂ • w - (θ - γ₁) • (v - u) - γ₂ • u := by rw [hr_mul]
          _ = ((1 - γ₁ - γ₂) • u + γ₁ • v + γ₂ • w) - ((1 - θ) • u + θ • v) := by module
          _ = (γ₀ • u + γ₁ • v + γ₂ • w) - ((1 - θ) • u + θ • v) := by rw [← hγ0_eq]
          _ = 0 := sub_eq_zero.mpr hθ_eq.symm
      have hsub0 : w - (r • (v - u) + u) = 0 :=
        (smul_eq_zero.mp hsmul0).resolve_left hγ2_ne
      exact sub_eq_zero.mp hsub0
    apply hnc
    rw [collinear_iff_of_mem (p₀ := u) (by simp)]
    refine ⟨v - u, ?_⟩
    intro p hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [vadd_eq_add]⟩
    · exact ⟨r, by simpa [vadd_eq_add] using hw_eq⟩

  have hPosBaryOpen : ∀ (t : R3 × R3 × R3) (β₀ β₁ β₂ : ℝ),
      ¬ Collinear ℝ (surfTriVerts t) →
      0 < β₀ → 0 < β₁ → 0 < β₂ → β₀ + β₁ + β₂ = 1 →
      β₀ • t.1 + β₁ • t.2.1 + β₂ • t.2.2 ∈ surfTriOpen t := by
    intro t β₀ β₁ β₂ hnc hβ0 hβ1 hβ2 hβs
    refine ⟨(hHullBary t _).mpr ⟨β₀, β₁, β₂, le_of_lt hβ0, le_of_lt hβ1, le_of_lt hβ2, hβs, rfl⟩, ?_⟩
    rintro ((h12 | h23) | h31)
    · exact hNotMemSeg t.1 t.2.1 t.2.2 β₀ β₁ β₂ hnc hβs hβ2 h12
    · have hnc' : ¬ Collinear ℝ ({t.2.1, t.2.2, t.1} : Set R3) := by
        have hEq : ({t.2.1, t.2.2, t.1} : Set R3) = surfTriVerts t := by
          ext x; simp [surfTriVerts]; tauto
        rwa [hEq]
      have hrew : β₀ • t.1 + β₁ • t.2.1 + β₂ • t.2.2 =
          β₁ • t.2.1 + β₂ • t.2.2 + β₀ • t.1 := by module
      rw [hrew] at h23
      exact hNotMemSeg t.2.1 t.2.2 t.1 β₁ β₂ β₀ hnc' (by linarith) hβ0 h23
    · have hnc' : ¬ Collinear ℝ ({t.2.2, t.1, t.2.1} : Set R3) := by
        have hEq : ({t.2.2, t.1, t.2.1} : Set R3) = surfTriVerts t := by
          ext x; simp [surfTriVerts]; tauto
        rwa [hEq]
      have hrew : β₀ • t.1 + β₁ • t.2.1 + β₂ • t.2.2 =
          β₂ • t.2.2 + β₀ • t.1 + β₁ • t.2.1 := by module
      rw [hrew] at h31
      exact hNotMemSeg t.2.2 t.1 t.2.1 β₂ β₀ β₁ hnc' (by linarith) hβ1 h31

  have hHullSubClosOpen : ∀ t ∈ K₀, surfTriHull t ⊆ closure (surfTriOpen t) := by
    intro t ht x hx
    have hnc : ¬ Collinear ℝ (surfTriVerts t) := hConf.2.1 t ht
    obtain ⟨α₀, α₁, α₂, hα0, hα1, hα2, hαs, rfl⟩ := (hHullBary t x).mp hx
    let x₀ : R3 := α₀ • t.1 + α₁ • t.2.1 + α₂ • t.2.2
    let z_star : R3 := (1 / 3 : ℝ) • t.1 + (1 / 3 : ℝ) • t.2.1 + (1 / 3 : ℝ) • t.2.2
    rw [Metric.mem_closure_iff]
    intro ε hε
    let D : ℝ := ‖x₀ - z_star‖ + 1
    have hD_pos : 0 < D := by dsimp only [D]; linarith [norm_nonneg (x₀ - z_star)]
    let s : ℝ := min 1 (ε / (2 * D))
    have hs_pos : 0 < s := lt_min zero_lt_one (div_pos hε (by linarith))
    have hs_le1 : s ≤ 1 := min_le_left _ _
    have hs_le_div : s ≤ ε / (2 * D) := min_le_right _ _
    have h1s_nn : 0 ≤ 1 - s := by linarith
    let x_s : R3 := ((1 - s) * α₀ + s / 3) • t.1 +
      ((1 - s) * α₁ + s / 3) • t.2.1 + ((1 - s) * α₂ + s / 3) • t.2.2
    have hxs_open : x_s ∈ surfTriOpen t :=
      hPosBaryOpen t ((1 - s) * α₀ + s / 3) ((1 - s) * α₁ + s / 3) ((1 - s) * α₂ + s / 3) hnc
        (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
    refine ⟨x_s, hxs_open, ?_⟩
    have hdiff : x₀ - x_s = s • (x₀ - z_star) := by
      dsimp only [x₀, x_s, z_star]
      module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
    have hsD : s * (2 * D) ≤ ε := (le_div_iff₀ (by linarith)).mp hs_le_div
    have hnorm_lt : ‖x₀ - z_star‖ < D := by dsimp only [D]; linarith
    nlinarith [norm_nonneg (x₀ - z_star)]

  have hClosedSeg : ∀ p q : R3, IsClosed (segment ℝ p q) := by
    intro p q
    rw [← convexHull_pair]
    exact (((Set.finite_singleton q).insert p).isCompact_convexHull ℝ).isClosed

  have hClosedHull : ∀ t : R3 × R3 × R3, IsClosed (surfTriHull t) := by
    intro t
    exact ((((Set.finite_singleton t.2.2).insert t.2.1).insert t.1).isCompact_convexHull ℝ).isClosed

  have hEdgesSubHull : ∀ t : R3 × R3 × R3, surfTriEdges t ⊆ surfTriHull t := by
    intro t w hw
    rcases hw with (h12 | h23) | h31
    · rw [← convexHull_pair] at h12
      exact convexHull_mono (by
        intro u hu
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto) h12
    · rw [← convexHull_pair] at h23
      exact convexHull_mono (by
        intro u hu
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto) h23
    · rw [← convexHull_pair] at h31
      exact convexHull_mono (by
        intro u hu
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto) h31

  
  have hOpenSubClosChambers : ∀ t₀ ∈ K₀,
      surfTriOpen t₀ ⊆ closure O₀ ∧ surfTriOpen t₀ ⊆ closure O₁ := by
    intro t₀ ht₀
    have hSubBoth : ∀ z ∈ surfTriOpen t₀, z ∈ closure O₀ ∧ z ∈ closure O₁ := by
      intro z hz
      have hz_hull : z ∈ surfTriHull t₀ := hz.1
      have hz_not_edges0 : z ∉ surfTriEdges t₀ := hz.2
      have hnc0 : ¬ Collinear ℝ (surfTriVerts t₀) := hConf.2.1 t₀ ht₀
      obtain ⟨hab0, hbc0, hca0⟩ := hNonColDistinct t₀.1 t₀.2.1 t₀.2.2 hnc0

      have hz_not_other : ∀ t ∈ K₀, t ≠ t₀ → z ∉ surfTriHull t := by
        intro t ht hne hz_t
        have hz_inter : z ∈ surfTriHull t₀ ∩ surfTriHull t := ⟨hz_hull, hz_t⟩
        rw [hConf.2.2.2 t₀ ht₀ t ht] at hz_inter
        by_cases hv1 : t₀.1 ∈ surfTriVerts t
        · by_cases hv2 : t₀.2.1 ∈ surfTriVerts t
          · by_cases hv3 : t₀.2.2 ∈ surfTriVerts t
            · have hVertsEq : surfTriVerts t₀ = surfTriVerts t := by
                simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hv1 hv2 hv3
                rcases hv1 with h1 | h1 | h1 <;>
                  rcases hv2 with h2 | h2 | h2 <;>
                  rcases hv3 with h3 | h3 | h3
                all_goals try exact False.elim (hab0 (h1.trans h2.symm))
                all_goals try exact False.elim (hbc0 (h2.trans h3.symm))
                all_goals try exact False.elim (hca0 (h3.trans h1.symm))
                all_goals
                  unfold surfTriVerts
                  ext w
                  rw [h1, h2, h3]
                  try (constructor <;> (rintro (rfl | rfl | rfl) <;> simp))
              exact hne (hVertsUniq t ht t₀ ht₀ hVertsEq.symm)
            · have hSub12 : surfTriVerts t₀ ∩ surfTriVerts t ⊆ {t₀.1, t₀.2.1} := by
                rintro w ⟨hw0, hwt⟩
                rcases hw0 with rfl | rfl | rfl
                · simp
                · simp
                · exact False.elim (hv3 hwt)
              have hz_seg : z ∈ segment ℝ t₀.1 t₀.2.1 := by
                rw [← convexHull_pair]
                exact convexHull_mono hSub12 hz_inter
              exact hz_not_edges0 (Or.inl (Or.inl hz_seg))
          · have hSub31 : surfTriVerts t₀ ∩ surfTriVerts t ⊆ {t₀.2.2, t₀.1} := by
              rintro w ⟨hw0, hwt⟩
              rcases hw0 with rfl | rfl | rfl
              · simp
              · exact False.elim (hv2 hwt)
              · simp
            have hz_seg : z ∈ segment ℝ t₀.2.2 t₀.1 := by
              rw [← convexHull_pair]
              exact convexHull_mono hSub31 hz_inter
            exact hz_not_edges0 (Or.inr hz_seg)
        · have hSub23 : surfTriVerts t₀ ∩ surfTriVerts t ⊆ {t₀.2.1, t₀.2.2} := by
            rintro w ⟨hw0, hwt⟩
            rcases hw0 with rfl | rfl | rfl
            · exact False.elim (hv1 hwt)
            · simp
            · simp
          have hz_seg : z ∈ segment ℝ t₀.2.1 t₀.2.2 := by
            rw [← convexHull_pair]
            exact convexHull_mono hSub23 hz_inter
          exact hz_not_edges0 (Or.inl (Or.inr hz_seg))

      have hz_not_any_edge : ∀ t ∈ K₀, z ∉ surfTriEdges t := by
        intro t ht hze
        by_cases hEq : t = t₀
        · subst hEq; exact hz_not_edges0 hze
        · exact hz_not_other t ht hEq (hEdgesSubHull t hze)

      let C_other : Set R3 := {w : R3 | ∃ t ∈ K₀, t ≠ t₀ ∧ w ∈ surfTriHull t}
      have hClosed_other : IsClosed C_other := by
        have hAux : ∀ L : List (R3 × R3 × R3),
            IsClosed {w : R3 | ∃ t ∈ L, t ≠ t₀ ∧ w ∈ surfTriHull t} := by
          intro L
          induction L with
          | nil =>
            convert isClosed_empty
            ext w; simp
          | cons hd tl ih =>
            by_cases hhd : hd = t₀
            · subst hhd
              have hEq : {w : R3 | ∃ t ∈ hd :: tl, t ≠ hd ∧ w ∈ surfTriHull t} =
                  {w : R3 | ∃ t ∈ tl, t ≠ hd ∧ w ∈ surfTriHull t} := by
                ext w
                simp only [Set.mem_ofPred_eq, List.mem_cons]
                constructor
                · rintro ⟨t, rfl | htl, hne, hw⟩
                  · exact False.elim (hne rfl)
                  · exact ⟨t, htl, hne, hw⟩
                · rintro ⟨t, htl, hne, hw⟩
                  exact ⟨t, Or.inr htl, hne, hw⟩
              rw [hEq]
              exact ih
            · have hEq : {w : R3 | ∃ t ∈ hd :: tl, t ≠ t₀ ∧ w ∈ surfTriHull t} =
                  surfTriHull hd ∪ {w : R3 | ∃ t ∈ tl, t ≠ t₀ ∧ w ∈ surfTriHull t} := by
                ext w
                simp only [Set.mem_ofPred_eq, List.mem_cons, Set.mem_union]
                constructor
                · rintro ⟨t, rfl | htl, hne, hw⟩
                  · exact Or.inl hw
                  · exact Or.inr ⟨t, htl, hne, hw⟩
                · rintro (hw | ⟨t, htl, hne, hw⟩)
                  · exact ⟨hd, Or.inl rfl, hhd, hw⟩
                  · exact ⟨t, Or.inr htl, hne, hw⟩
              rw [hEq]
              exact (hClosedHull hd).union ih
        exact hAux K₀

      let C_bad : Set R3 := surfTriEdges t₀ ∪ C_other
      have hClosed_edges0 : IsClosed (surfTriEdges t₀) :=
        ((hClosedSeg t₀.1 t₀.2.1).union (hClosedSeg t₀.2.1 t₀.2.2)).union (hClosedSeg t₀.2.2 t₀.1)
      have hOpen_good : IsOpen C_badᶜ := isOpen_compl_iff.mpr (hClosed_edges0.union hClosed_other)
      have hz_good : z ∈ C_badᶜ := by
        rintro (hze | ⟨t, ht, hne, hzt⟩)
        · exact hz_not_edges0 hze
        · exact hz_not_other t ht hne hzt
      obtain ⟨r_sep, hr_sep, hBall_sep⟩ := Metric.isOpen_iff.mp hOpen_good z hz_good

      let normals : List R3 := K₀.map (fun t => crossR3 (t.2.1 - t.1) (t.2.2 - t.1))
      let segs : List (R3 × R3) := K₀.flatMap (fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)])
      have hNormals_ne : ∀ n ∈ normals, n ≠ 0 := by
        intro n hn
        rcases List.mem_map.mp hn with ⟨t, ht, rfl⟩
        exact hCrossNeZero t (hConf.2.1 t ht)
      have hSegs_miss : ∀ s ∈ segs, z ∉ segment ℝ s.1 s.2 := by
        intro s hs hzs
        rcases List.mem_flatMap.mp hs with ⟨t, ht, hs_t⟩
        apply hz_not_any_edge t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_t
        rcases hs_t with rfl | rfl | rfl
        · exact Or.inl (Or.inl hzs)
        · exact Or.inl (Or.inr hzs)
        · exact Or.inr hzs

      obtain ⟨v, hv_ball, hv_ne, hv_normals, hv_segs⟩ :=
        hLoc.1 normals segs z 0 1 hNormals_ne hSegs_miss zero_lt_one
      have hv_norm_lt1 : ‖v‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hv_ball
      have hv_det : ∀ t ∈ K₀, det3Vec (t.2.1 - t.1) (t.2.2 - t.1) v ≠ 0 := by
        intro t ht
        rw [← hCrossInnerDet]
        exact hv_normals _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
      have hv_line_edges : ∀ t ∈ K₀, ∀ μ : ℝ, z + μ • v ∉ surfTriEdges t := by
        intro t ht μ hmem
        rcases hmem with (h12 | h23) | h31
        · exact hv_segs (t.1, t.2.1)
            (List.mem_flatMap.mpr ⟨t, ht, by simp⟩) μ h12
        · exact hv_segs (t.2.1, t.2.2)
            (List.mem_flatMap.mpr ⟨t, ht, by simp⟩) μ h23
        · exact hv_segs (t.2.2, t.1)
            (List.mem_flatMap.mpr ⟨t, ht, by simp⟩) μ h31

      have ht₀_line_zero : ∀ μ : ℝ, z + μ • v ∈ surfTriHull t₀ → μ = 0 := by
        intro μ hmem
        set ν₀ : R3 := crossR3 (t₀.2.1 - t₀.1) (t₀.2.2 - t₀.1)
        have h1 : inner ℝ ν₀ ((z + μ • v) - t₀.1) = 0 := hHullOrth t₀ (z + μ • v) hmem
        have h2 : inner ℝ ν₀ (z - t₀.1) = 0 := hHullOrth t₀ z hz_hull
        have hrew : (z + μ • v) - t₀.1 = (z - t₀.1) + μ • v := by abel
        rw [hrew, inner_add_right, h2, zero_add, inner_smul_right] at h1
        have hνv : inner ℝ ν₀ v ≠ 0 := by
          rw [hCrossInnerDet]; exact hv_det t₀ ht₀
        exact (mul_eq_zero.mp h1).resolve_right hνv

      have hOther_line_sep : ∀ t ∈ K₀, t ≠ t₀ → ∀ μ : ℝ, z + μ • v ∈ surfTriHull t → r_sep ≤ |μ| := by
        intro t ht hne μ hmem
        have hnot_ball : z + μ • v ∉ Metric.ball z r_sep := by
          intro hball
          exact hBall_sep hball (Or.inr ⟨t, ht, hne, hmem⟩)
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, not_lt] at hnot_ball
        have hv_le1 : ‖v‖ ≤ 1 := le_of_lt hv_norm_lt1
        nlinarith [abs_nonneg μ, norm_nonneg v]

      have hBothBalls : ∀ ε : ℝ, 0 < ε →
          (∃ b₀ ∈ O₀, dist z b₀ < ε) ∧ (∃ b₁ ∈ O₁, dist z b₁ < ε) := by
        intro ε hε
        have hmin_pos : 0 < min ε r_sep := lt_min hε hr_sep
        let s₀ : ℝ := min ε r_sep / 4
        have hs₀_pos : 0 < s₀ := div_pos hmin_pos (by norm_num)
        have hs₀_lt_eps : s₀ < ε := by
          dsimp only [s₀]; linarith [min_le_left ε r_sep]
        have hs₀_lt_sep : s₀ < r_sep := by
          dsimp only [s₀]; linarith [min_le_right ε r_sep]
        let q_minus : R3 := z - s₀ • v
        let q_plus : R3 := z + s₀ • v

        have hdist_qm : dist z q_minus < min ε r_sep := by
          rw [dist_comm, dist_eq_norm]
          have hsub : q_minus - z = (-s₀) • v := by dsimp only [q_minus]; module
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hs₀_pos]
          dsimp only [s₀]
          nlinarith [norm_nonneg v, hv_norm_lt1, hmin_pos]
        have hdist_qp : dist z q_plus < min ε r_sep := by
          rw [dist_comm, dist_eq_norm]
          have hsub : q_plus - z = s₀ • v := by dsimp only [q_plus]; module
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hs₀_pos]
          dsimp only [s₀]
          nlinarith [norm_nonneg v, hv_norm_lt1, hmin_pos]

        have hqm_not_surf : q_minus ∉ S_surf := by
          intro hmem
          simp only [S_surf, surfCarrier, Set.mem_iUnion] at hmem
          rcases hmem with ⟨t, ht, hqt⟩
          by_cases hEq : t = t₀
          · subst hEq
            have hrew : q_minus = z + (-s₀) • v := by dsimp only [q_minus]; module
            rw [hrew] at hqt
            have h0 := ht₀_line_zero (-s₀) hqt
            linarith
          · have hball : q_minus ∈ Metric.ball z r_sep := by
              rw [Metric.mem_ball, dist_comm]
              exact lt_of_lt_of_le hdist_qm (min_le_right _ _)
            exact hBall_sep hball (Or.inr ⟨t, ht, hEq, hqt⟩)

        have hqp_not_surf : q_plus ∉ S_surf := by
          intro hmem
          simp only [S_surf, surfCarrier, Set.mem_iUnion] at hmem
          rcases hmem with ⟨t, ht, hqt⟩
          by_cases hEq : t = t₀
          · subst hEq
            have h0 := ht₀_line_zero s₀ hqt
            linarith
          · have hball : q_plus ∈ Metric.ball z r_sep := by
              rw [Metric.mem_ball, dist_comm]
              exact lt_of_lt_of_le hdist_qp (min_le_right _ _)
            exact hBall_sep hball (Or.inr ⟨t, ht, hEq, hqt⟩)

        have hGen_qm : senc_isGenericRayDir K₀ q_minus v := by
          refine ⟨hv_ne, hv_det, ?_⟩
          intro t ht lam _ hmem
          have hrew : q_minus + lam • v = z + (lam - s₀) • v := by dsimp only [q_minus]; module
          rw [hrew] at hmem
          exact hv_line_edges t ht (lam - s₀) hmem

        have hGen_qp : senc_isGenericRayDir K₀ q_plus v := by
          refine ⟨hv_ne, hv_det, ?_⟩
          intro t ht lam _ hmem
          have hrew : q_plus + lam • v = z + (lam + s₀) • v := by dsimp only [q_plus]; module
          rw [hrew] at hmem
          exact hv_line_edges t ht (lam + s₀) hmem

        have hHit_t₀_qm : senc_rayHitZ2 t₀ q_minus v = 1 := by
          unfold senc_rayHitZ2
          have hEx : ∃ lam : ℝ, 0 < lam ∧ q_minus + lam • v ∈ surfTriHull t₀ := by
            refine ⟨s₀, hs₀_pos, ?_⟩
            have hrew : q_minus + s₀ • v = z := by dsimp only [q_minus]; abel
            rw [hrew]; exact hz_hull
          simp [hEx]

        have hHit_t₀_qp : senc_rayHitZ2 t₀ q_plus v = 0 := by
          unfold senc_rayHitZ2
          have hNo : ¬ (∃ lam : ℝ, 0 < lam ∧ q_plus + lam • v ∈ surfTriHull t₀) := by
            rintro ⟨lam, hlam, hmem⟩
            have hrew : q_plus + lam • v = z + (s₀ + lam) • v := by dsimp only [q_plus]; module
            rw [hrew] at hmem
            have h0 := ht₀_line_zero (s₀ + lam) hmem
            linarith
          simp [hNo]

        have hHit_other : ∀ t ∈ K₀, t ≠ t₀ → senc_rayHitZ2 t q_minus v = senc_rayHitZ2 t q_plus v := by
          intro t ht hne
          have hIff : (∃ lam : ℝ, 0 < lam ∧ q_minus + lam • v ∈ surfTriHull t) ↔
              (∃ lam' : ℝ, 0 < lam' ∧ q_plus + lam' • v ∈ surfTriHull t) := by
            constructor
            · rintro ⟨lam, hlam, hmem⟩
              have hrew : q_minus + lam • v = z + (lam - s₀) • v := by dsimp only [q_minus]; module
              rw [hrew] at hmem
              have habs : r_sep ≤ |lam - s₀| := hOther_line_sep t ht hne (lam - s₀) hmem
              have hgt : s₀ < lam - s₀ := by
                rcases le_or_gt 0 (lam - s₀) with hnn | hneg
                · rw [abs_of_nonneg hnn] at habs; linarith
                · rw [abs_of_neg hneg] at habs; linarith
              refine ⟨lam - 2 * s₀, by linarith, ?_⟩
              have hrew2 : q_plus + (lam - 2 * s₀) • v = z + (lam - s₀) • v := by
                dsimp only [q_plus]; module
              rw [hrew2]; exact hmem
            · rintro ⟨lam', hlam', hmem⟩
              refine ⟨lam' + 2 * s₀, by linarith, ?_⟩
              have hrew : q_minus + (lam' + 2 * s₀) • v = q_plus + lam' • v := by
                dsimp only [q_minus, q_plus]; module
              rw [hrew]; exact hmem
          unfold senc_rayHitZ2
          by_cases hL : ∃ lam : ℝ, 0 < lam ∧ q_minus + lam • v ∈ surfTriHull t
          · have hR := hIff.mp hL
            simp [hL, hR]
          · have hR : ¬ (∃ lam' : ℝ, 0 < lam' ∧ q_plus + lam' • v ∈ surfTriHull t) :=
              fun hR => hL (hIff.mpr hR)
            simp [hL, hR]

        have hListJump : ∀ (L : List (R3 × R3 × R3)), L.Nodup → t₀ ∈ L →
            (∀ t ∈ L, t ≠ t₀ → senc_rayHitZ2 t q_minus v = senc_rayHitZ2 t q_plus v) →
            (L.map (fun t => senc_rayHitZ2 t q_minus v)).sum =
              (L.map (fun t => senc_rayHitZ2 t q_plus v)).sum + 1 := by
          intro L hNd hMem hOth
          induction L with
          | nil => cases hMem
          | cons hd tl ih =>
            rw [List.nodup_cons] at hNd
            rcases hNd with ⟨hhd_not_tl, htl_nd⟩
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hMem with rfl | htl_mem
            · have hmap_eq : tl.map (fun t => senc_rayHitZ2 t q_minus v) =
                  tl.map (fun t => senc_rayHitZ2 t q_plus v) := by
                apply List.map_congr_left
                intro t ht
                apply hOth t (List.mem_cons_of_mem _ ht)
                intro hEq; subst hEq; exact hhd_not_tl ht
              rw [hHit_t₀_qm, hHit_t₀_qp, hmap_eq]
              ring
            · have hne : hd ≠ t₀ := by
                intro hEq; subst hEq; exact hhd_not_tl htl_mem
              have hhd_eq : senc_rayHitZ2 hd q_minus v = senc_rayHitZ2 hd q_plus v :=
                hOth hd List.mem_cons_self hne
              have htl_sum := ih htl_nd htl_mem
                (fun t ht hne' => hOth t (List.mem_cons_of_mem _ ht) hne')
              rw [hhd_eq, htl_sum]
              ring

        have hParJump : senc_rayParity K₀ q_minus v = senc_rayParity K₀ q_plus v + 1 :=
          hListJump K₀ hNodup ht₀ hHit_other
        have hΩ_qm : Ω_par q_minus = senc_rayParity K₀ q_minus v := hΩ_eq q_minus hqm_not_surf v hGen_qm
        have hΩ_qp : Ω_par q_plus = senc_rayParity K₀ q_plus v := hΩ_eq q_plus hqp_not_surf v hGen_qp
        have hΩ_jump : Ω_par q_minus = Ω_par q_plus + 1 := by
          rw [hΩ_qm, hΩ_qp, hParJump]

        have hd_qm_eps : dist z q_minus < ε := lt_of_lt_of_le hdist_qm (min_le_left _ _)
        have hd_qp_eps : dist z q_plus < ε := lt_of_lt_of_le hdist_qp (min_le_left _ _)

        rcases hZ2_jump (Ω_par q_minus) (Ω_par q_plus) hΩ_jump with ⟨hm0, hp1⟩ | ⟨hm1, hp0⟩
        · exact ⟨⟨q_minus, ⟨hqm_not_surf, hm0⟩, hd_qm_eps⟩,
                 ⟨q_plus, ⟨hqp_not_surf, hp1⟩, hd_qp_eps⟩⟩
        · exact ⟨⟨q_plus, ⟨hqp_not_surf, hp0⟩, hd_qp_eps⟩,
                 ⟨q_minus, ⟨hqm_not_surf, hm1⟩, hd_qm_eps⟩⟩

      exact ⟨Metric.mem_closure_iff.mpr fun ε hε => (hBothBalls ε hε).1,
             Metric.mem_closure_iff.mpr fun ε hε => (hBothBalls ε hε).2⟩

    exact ⟨fun z hz => (hSubBoth z hz).1, fun z hz => (hSubBoth z hz).2⟩

  
  have hS_sub_clos0 : S_surf ⊆ closure O₀ := by
    intro x hx
    simp only [S_surf, surfCarrier, Set.mem_iUnion] at hx
    rcases hx with ⟨t, ht, hxt⟩
    exact closure_minimal (hOpenSubClosChambers t ht).1 isClosed_closure (hHullSubClosOpen t ht hxt)

  have hS_sub_clos1 : S_surf ⊆ closure O₁ := by
    intro x hx
    simp only [S_surf, surfCarrier, Set.mem_iUnion] at hx
    rcases hx with ⟨t, ht, hxt⟩
    exact closure_minimal (hOpenSubClosChambers t ht).2 isClosed_closure (hHullSubClosOpen t ht hxt)

  have hInt_B : interior B = O₁ := by
    apply Set.Subset.antisymm
    · intro x hx
      have hxB : x ∈ B := interior_subset hx
      rcases hxB with hxS | hxO1
      · exfalso
        have hx_clos0 : x ∈ closure O₀ := hS_sub_clos0 hxS
        obtain ⟨w, hw_int, hw_O0⟩ := (mem_closure_iff.mp hx_clos0) (interior B) isOpen_interior hx
        rw [← hCompl_B] at hw_O0
        exact hw_O0 (interior_subset hw_int)
      · exact hxO1
    · exact interior_maximal Set.subset_union_right hOpen1

  have hBdry_B : B \ interior B = b_collar '' plCubeBdry 1 := by
    rw [hInt_B, ← hSurf]
    ext y
    simp only [B, S_surf, O₁, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hyS | hy1, hnot1⟩
      · exact hyS
      · exact False.elim (hnot1 hy1)
    · intro hyS
      exact ⟨Or.inl hyS, fun h1 => h1.1 hyS⟩

  have hReg_B : closure (interior B) = B := by
    apply Set.Subset.antisymm
    · calc closure (interior B)
          ⊆ closure B := closure_mono interior_subset
        _ = B := hClosed_B.closure_eq
    · rw [hInt_B]
      rintro y (hyS | hyO1)
      · exact hS_sub_clos1 hyS
      · exact subset_closure hyO1

  
  have hCompact_bdry1 : IsCompact (plCubeBdry 1) :=
    (hCompactCube 1 zero_le_one).diff (hOpenCube 1)

  have hBdry1_sub_col : plCubeBdry 1 ⊆ closedCube3 (9 / 8) \ openCube3 1 :=
    fun _ ⟨hcl, hnop⟩ => ⟨fun i => le_trans (hcl i) (by norm_num), hnop⟩

  have hCont_b_bdry : ContinuousOn b_collar (plCubeBdry 1) :=
    hCont_col.mono hBdry1_sub_col

  let S_bdry : Set R3 := plCubeBdry 1
  let S_img : Set R3 := b_collar '' S_bdry
  let b_inv : R3 → R3 := Function.invFunOn b_collar S_bdry

  have hBinv_mem : ∀ z ∈ S_img, b_inv z ∈ S_bdry := by
    rintro z ⟨u, hu, rfl⟩
    exact Function.invFunOn_mem ⟨u, hu, rfl⟩

  have hBinv_right : ∀ z ∈ S_img, b_collar (b_inv z) = z := by
    rintro z ⟨u, hu, rfl⟩
    exact Function.invFunOn_eq ⟨u, hu, rfl⟩

  have hBinv_left : ∀ u ∈ S_bdry, b_inv (b_collar u) = u := by
    intro u hu
    have hz : b_collar u ∈ S_img := ⟨u, hu, rfl⟩
    exact hInj_bdry (hBinv_mem _ hz) hu (hBinv_right _ hz)

  have hCont_binv : ContinuousOn b_inv S_img := by
    rw [continuousOn_iff_isClosed]
    intro F hF
    let U_cl : Set R3 := b_collar '' (S_bdry ∩ F)
    have hComp_U : IsCompact U_cl :=
      (hCompact_bdry1.inter_right hF).image_of_continuousOn
        (hCont_b_bdry.mono Set.inter_subset_left)
    refine ⟨U_cl, hComp_U.isClosed, ?_⟩
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨hzF, hzS⟩
      refine ⟨⟨b_inv z, ⟨hBinv_mem z hzS, hzF⟩, hBinv_right z hzS⟩, hzS⟩
    · rintro ⟨⟨u, ⟨huS, huF⟩, rfl⟩, hzS⟩
      rw [hBinv_left u huS]
      exact ⟨huF, hzS⟩

  refine ⟨B, hCompact_B, hBdry_B, hReg_B, ?_⟩
  intro p₀ g_top hCont_g hBdry_g hAvoid_g
  let Φ_rad : ℝ × R3 → R3 := fun p => (1 - p.1) • b_inv p.2
  let H_con : ℝ × R3 → R3 := fun p => g_top (Φ_rad p)
  let W_dom : Set (ℝ × R3) := Set.Icc (0 : ℝ) 1 ×ˢ S_surf

  have hS_eq : S_surf = S_img := hSurf
  have hMaps_snd : Set.MapsTo Prod.snd W_dom S_img := by
    intro p hp
    rw [← hS_eq]
    exact hp.2

  have hCont_binv_snd : ContinuousOn (fun p : ℝ × R3 => b_inv p.2) W_dom :=
    hCont_binv.comp continuous_snd.continuousOn hMaps_snd

  have hCont_Φ : ContinuousOn Φ_rad W_dom :=
    ((continuous_const.sub continuous_fst).continuousOn).smul hCont_binv_snd

  have hMaps_Φ : Set.MapsTo Φ_rad W_dom (closedCube3 1) := by
    intro p ⟨hs, hz⟩ i
    have hs0 : 0 ≤ p.1 := hs.1
    have hs1 : p.1 ≤ 1 := hs.2
    have h1s_nn : 0 ≤ 1 - p.1 := by linarith
    have hu_mem : b_inv p.2 ∈ S_bdry := hBinv_mem p.2 (hS_eq ▸ hz)
    have hui : |(b_inv p.2) i| ≤ 1 := hu_mem.1 i
    change |(1 - p.1) * (b_inv p.2) i| ≤ 1
    rw [abs_mul, abs_of_nonneg h1s_nn]
    nlinarith [abs_nonneg ((b_inv p.2) i)]

  have hCont_H : ContinuousOn H_con W_dom :=
    hCont_g.comp hCont_Φ hMaps_Φ

  have hAvoid_H : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ S_surf, H_con (s, z) ≠ p₀ :=
    fun s hs z hz => hAvoid_g (Φ_rad (s, z)) (hMaps_Φ ⟨hs, hz⟩)

  have hH0 : ∀ z ∈ S_surf, H_con (0, z) = z := by
    intro z hz
    have hz_img : z ∈ S_img := hS_eq ▸ hz
    change g_top ((1 - (0 : ℝ)) • b_inv z) = z
    rw [sub_zero, one_smul, hBdry_g (b_inv z) (hBinv_mem z hz_img), hBinv_right z hz_img]

  have hH1 : ∀ z ∈ S_surf, H_con (1, z) = g_top 0 := by
    intro z _
    change g_top ((1 - (1 : ℝ)) • b_inv z) = g_top 0
    rw [sub_self, zero_smul]

  obtain ⟨hp₀_not_S, hp₀_zero⟩ := hNull p₀ (g_top 0) H_con hCont_H hAvoid_H hH0 hH1
  rintro (h_in_S | ⟨_, h_one⟩)
  · exact hp₀_not_S h_in_S
  · rw [hp₀_zero] at h_one
    exact hZ2_zero_ne_one h_one


theorem clopen_ball_family_partition_of_polyhedron {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : Set R3) (cells_W : List PolyCell3)
    (S_bdry B : ι → Set R3)
    (hComp_W : IsCompact W)
    (hPart_W : IsPolyCellPartition W cells_W)
    (hBdry_W : W \ interior W = ⋃ i : ι, S_bdry i)
    (hConn_S : ∀ i : ι, IsPreconnected (S_bdry i))
    (hDisj_S : ∀ i j : ι, i ≠ j → Disjoint (S_bdry i) (S_bdry j))
    (hBall_B : ∀ i : ι, IsCompact (B i) ∧ B i \ interior (B i) = S_bdry i ∧ closure (interior (B i)) = B i)
    (hSep_wit : ∀ i j : ι, i ≠ j → ∃ p ∈ S_bdry j, p ∉ B i)
    (hLoc_chart : ∀ (i : ι), ∀ z ∈ S_bdry i,
      ∃ V O_in : Set R3,
        IsOpen V ∧ z ∈ V ∧ IsOpen O_in ∧ O_in ⊆ V ∧
        O_in.Nonempty ∧ IsPreconnected O_in ∧ Disjoint O_in (S_bdry i) ∧
        Disjoint (V \ W) (B i) ∧ V ∩ W ⊆ S_bdry i ∪ O_in) :
    (∀ i : ι, B i ⊆ W) ∧
    (∀ i j : ι, i ≠ j → Disjoint (B i) (B j)) ∧
    (⋃ i : ι, B i) = W ∧
    (∀ i : ι, ∃ cells_i : List PolyCell3, IsPolyCellPartition (B i) cells_i) :=
by
  classical
  have hEmpty_of_comp_open : ∀ {U : Set R3}, IsCompact U → IsOpen U → U = ∅ := by
    intro U hComp hOpen
    have hClopen : IsClopen U := ⟨hComp.isClosed, hOpen⟩
    rcases isClopen_iff.mp hClopen with hEmpty | hUniv
    · exact hEmpty
    · exfalso
      rw [hUniv] at hComp
      exact noncompact_univ (X := R3) hComp
  have hClosed_W : IsClosed W := hComp_W.isClosed
  have hClosed_B : ∀ i : ι, IsClosed (B i) := fun i => (hBall_B i).1.isClosed
  have hS_sub_B : ∀ i : ι, S_bdry i ⊆ B i := by
    intro i x hx
    rw [← (hBall_B i).2.1] at hx
    exact hx.1
  have hS_not_intB : ∀ i : ι, ∀ x ∈ S_bdry i, x ∉ interior (B i) := by
    intro i x hx
    rw [← (hBall_B i).2.1] at hx
    exact hx.2
  have hS_sub_W : ∀ i : ι, S_bdry i ⊆ W := by
    intro i x hx
    have hxU : x ∈ ⋃ j : ι, S_bdry j := Set.mem_iUnion.mpr ⟨i, hx⟩
    rw [← hBdry_W] at hxU
    exact hxU.1
  have hB_decomp : ∀ i : ι, B i = S_bdry i ∪ interior (B i) := by
    intro i
    ext x
    constructor
    · intro hx
      by_cases h_int : x ∈ interior (B i)
      · exact Or.inr h_int
      · left
        rw [← (hBall_B i).2.1]
        exact ⟨hx, h_int⟩
    · rintro (hxS | hxI)
      · exact hS_sub_B i hxS
      · exact interior_subset hxI
  have hDisj_int_compl : ∀ i : ι, Disjoint (interior (B i)) (B i)ᶜ := by
    intro i
    rw [Set.disjoint_left]
    intro x hx_int hx_compl
    exact hx_compl (interior_subset hx_int)
  have hCompl_S_eq : ∀ i : ι, (S_bdry i)ᶜ = interior (B i) ∪ (B i)ᶜ := by
    intro i
    ext x
    constructor
    · intro hx_notS
      by_cases hxB : x ∈ B i
      · left
        by_contra h_nint
        apply hx_notS
        rw [← (hBall_B i).2.1]
        exact ⟨hxB, h_nint⟩
      · exact Or.inr hxB
    · rintro (hx_int | hx_compl) hxS
      · exact hS_not_intB i x hxS hx_int
      · exact hx_compl (hS_sub_B i hxS)
  have hDisj_SB : ∀ i j : ι, i ≠ j → Disjoint (S_bdry j) (B i) := by
    intro i j hij
    have hSub_union : S_bdry j ⊆ interior (B i) ∪ (B i)ᶜ := by
      rw [← hCompl_S_eq i]
      intro x hx_Sj hx_Si
      exact Set.disjoint_left.mp (hDisj_S j i hij.symm) hx_Sj hx_Si
    obtain ⟨p, hp_Sj, hp_notBi⟩ := hSep_wit i j hij
    have hMeet : (S_bdry j ∩ (B i)ᶜ).Nonempty := ⟨p, hp_Sj, hp_notBi⟩
    have hSub_compl : S_bdry j ⊆ (B i)ᶜ :=
      (hConn_S j).subset_right_of_subset_union isOpen_interior (hClosed_B i).isOpen_compl
        (hDisj_int_compl i) hSub_union hMeet
    exact Set.disjoint_left.mpr hSub_compl
  have hLoc_Bi : ∀ (i : ι), ∀ z ∈ S_bdry i,
      ∃ V : Set R3, IsOpen V ∧ z ∈ V ∧ Disjoint (V \ W) (B i) ∧ V ∩ W ⊆ B i := by
    intro i z hz
    obtain ⟨V, O_in, hOpen_V, hz_V, hOpen_Oin, hOV, hNe_Oin, hConn_Oin,
      hDisj_OS, hDisj_VWB, hVW_sub⟩ := hLoc_chart i z hz
    have hOin_union : O_in ⊆ interior (B i) ∪ (B i)ᶜ := by
      rw [← hCompl_S_eq i]
      intro y hy_O hy_S
      exact Set.disjoint_left.mp hDisj_OS hy_O hy_S
    have hOin_sub_int : O_in ⊆ interior (B i) := by
      rcases hConn_Oin.subset_or_subset isOpen_interior (hClosed_B i).isOpen_compl
          (hDisj_int_compl i) hOin_union with hIn | hOut
      · exact hIn
      · exfalso
        have hz_cl : z ∈ closure (interior (B i)) := by
          rw [(hBall_B i).2.2]
          exact hS_sub_B i hz
        obtain ⟨y, hy_V, hy_int⟩ := mem_closure_iff.mp hz_cl V hOpen_V hz_V
        have hy_B : y ∈ B i := interior_subset hy_int
        have hy_W : y ∈ W := by
          by_contra hy_notW
          exact Set.disjoint_left.mp hDisj_VWB ⟨hy_V, hy_notW⟩ hy_B
        rcases hVW_sub ⟨hy_V, hy_W⟩ with hy_S | hy_O
        · exact hS_not_intB i y hy_S hy_int
        · exact hOut hy_O hy_B
    refine ⟨V, hOpen_V, hz_V, hDisj_VWB, ?_⟩
    intro y hy_VW
    rcases hVW_sub hy_VW with hy_S | hy_O
    · exact hS_sub_B i hy_S
    · exact interior_subset (hOin_sub_int hy_O)
  have hSub_BW : ∀ i : ι, B i ⊆ W := by
    intro i
    let O_bad : Set R3 := interior (B i) \ W
    have hOpen_Obad : IsOpen O_bad := isOpen_interior.sdiff hClosed_W
    have hClosed_Obad : IsClosed O_bad := by
      refine isClosed_of_closure_subset ?_
      intro z hz
      have hz_B : z ∈ B i :=
        closure_minimal (fun x hx => interior_subset hx.1) (hClosed_B i) hz
      have hz_intB : z ∈ interior (B i) := by
        have hz_dec : z ∈ S_bdry i ∪ interior (B i) := by rwa [← hB_decomp i]
        rcases hz_dec with hz_S | hz_int
        · exfalso
          obtain ⟨V, hOpen_V, hz_V, hDisj_VWB, _⟩ := hLoc_Bi i z hz_S
          obtain ⟨y, hy_V, hy_Obad⟩ := mem_closure_iff.mp hz V hOpen_V hz_V
          exact Set.disjoint_left.mp hDisj_VWB ⟨hy_V, hy_Obad.2⟩ (interior_subset hy_Obad.1)
        · exact hz_int
      have hz_notW : z ∉ W := by
        intro hz_W
        by_cases hz_intW : z ∈ interior W
        · obtain ⟨y, hy_intW, hy_Obad⟩ :=
            mem_closure_iff.mp hz (interior W) isOpen_interior hz_intW
          exact hy_Obad.2 (interior_subset hy_intW)
        · have hz_bdryW : z ∈ W \ interior W := ⟨hz_W, hz_intW⟩
          rw [hBdry_W] at hz_bdryW
          rcases Set.mem_iUnion.mp hz_bdryW with ⟨j, hz_Sj⟩
          by_cases hji : j = i
          · subst hji
            exact hS_not_intB j z hz_Sj hz_intB
          · exact Set.disjoint_left.mp (hDisj_SB i j (Ne.symm hji)) hz_Sj
              (interior_subset hz_intB)
      exact ⟨hz_intB, hz_notW⟩
    have hComp_Obad : IsCompact O_bad :=
      IsCompact.of_isClosed_subset (hBall_B i).1 hClosed_Obad (fun x hx => interior_subset hx.1)
    have hObad_empty : O_bad = ∅ := hEmpty_of_comp_open hComp_Obad hOpen_Obad
    rw [hB_decomp i]
    rintro x (hx_S | hx_int)
    · exact hS_sub_W i hx_S
    · by_contra hx_notW
      have hx_bad : x ∈ O_bad := ⟨hx_int, hx_notW⟩
      rw [hObad_empty] at hx_bad
      exact hx_bad
  have hDisj_B : ∀ i j : ι, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    rw [Set.disjoint_iff_inter_eq_empty]
    have hInter_eq : B i ∩ B j = interior (B i) ∩ interior (B j) := by
      apply Set.Subset.antisymm
      · rintro x ⟨hx_i, hx_j⟩
        have hx_int_i : x ∈ interior (B i) := by
          have hx_dec : x ∈ S_bdry i ∪ interior (B i) := by rwa [← hB_decomp i]
          rcases hx_dec with hx_Si | hx_int
          · exfalso
            exact Set.disjoint_left.mp (hDisj_SB j i hij.symm) hx_Si hx_j
          · exact hx_int
        have hx_int_j : x ∈ interior (B j) := by
          have hx_dec : x ∈ S_bdry j ∪ interior (B j) := by rwa [← hB_decomp j]
          rcases hx_dec with hx_Sj | hx_int
          · exfalso
            exact Set.disjoint_left.mp (hDisj_SB i j hij) hx_Sj hx_i
          · exact hx_int
        exact ⟨hx_int_i, hx_int_j⟩
      · exact fun x ⟨h1, h2⟩ => ⟨interior_subset h1, interior_subset h2⟩
    have hOpen_inter : IsOpen (B i ∩ B j) := by
      rw [hInter_eq]
      exact isOpen_interior.inter isOpen_interior
    have hComp_inter : IsCompact (B i ∩ B j) :=
      (hBall_B i).1.inter_right (hClosed_B j)
    exact hEmpty_of_comp_open hComp_inter hOpen_inter
  have hUnion_B : (⋃ i : ι, B i) = W := by
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset hSub_BW
    · let U_rem : Set R3 := W \ (⋃ i : ι, B i)
      have hUrem_int : U_rem = interior W \ (⋃ i : ι, B i) := by
        ext y
        constructor
        · rintro ⟨hyW, hy_notB⟩
          refine ⟨?_, hy_notB⟩
          by_contra hy_nint
          have hy_bdry : y ∈ W \ interior W := ⟨hyW, hy_nint⟩
          rw [hBdry_W] at hy_bdry
          rcases Set.mem_iUnion.mp hy_bdry with ⟨i, hy_Si⟩
          exact hy_notB (Set.mem_iUnion.mpr ⟨i, hS_sub_B i hy_Si⟩)
        · exact fun ⟨hy_int, hy_notB⟩ => ⟨interior_subset hy_int, hy_notB⟩
      have hClosed_union : IsClosed (⋃ i : ι, B i) :=
        isClosed_iUnion_of_finite hClosed_B
      have hOpen_Urem : IsOpen U_rem := by
        rw [hUrem_int]
        exact isOpen_interior.sdiff hClosed_union
      let G_all : Set R3 :=
        {y : R3 | ∃ (i : ι) (V : Set R3), IsOpen V ∧ V ∩ W ⊆ B i ∧ y ∈ V}
      have hOpen_Gall : IsOpen G_all := by
        rw [isOpen_iff_forall_mem_open]
        rintro y ⟨i, V, hOpen_V, hVW, hy_V⟩
        exact ⟨V, fun y' hy' => ⟨i, V, hOpen_V, hVW, hy'⟩, hOpen_V, hy_V⟩
      have hUnion_sub_Gall : (⋃ i : ι, B i) ⊆ G_all := by
        intro y hy_U
        rcases Set.mem_iUnion.mp hy_U with ⟨i, hy_Bi⟩
        rw [hB_decomp i] at hy_Bi
        rcases hy_Bi with hy_Si | hy_int
        · obtain ⟨V, hOpen_V, hy_V, _, hVW⟩ := hLoc_Bi i y hy_Si
          exact ⟨i, V, hOpen_V, hVW, hy_V⟩
        · exact ⟨i, interior (B i), isOpen_interior, fun z hz => interior_subset hz.1, hy_int⟩
      have hUrem_eq_diff : U_rem = W \ G_all := by
        ext y
        constructor
        · rintro ⟨hyW, hy_notB⟩
          refine ⟨hyW, ?_⟩
          rintro ⟨i, V, _, hVW, hyV⟩
          exact hy_notB (Set.mem_iUnion.mpr ⟨i, hVW ⟨hyV, hyW⟩⟩)
        · rintro ⟨hyW, hy_notG⟩
          exact ⟨hyW, fun hyB => hy_notG (hUnion_sub_Gall hyB)⟩
      have hComp_Urem : IsCompact U_rem := by
        rw [hUrem_eq_diff]
        exact hComp_W.diff hOpen_Gall
      have hUrem_empty : U_rem = ∅ := hEmpty_of_comp_open hComp_Urem hOpen_Urem
      intro y hyW
      by_contra hy_notB
      have hy_rem : y ∈ U_rem := ⟨hyW, hy_notB⟩
      rw [hUrem_empty] at hy_rem
      exact hy_rem
  have hConvCell : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    calc inner ℝ p.1 (a • x + b • y)
        = a * inner ℝ p.1 x + b * inner ℝ p.1 y := by simp [inner_add_right, inner_smul_right]
      _ ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
            (mul_le_mul_of_nonneg_left (hy p hp) hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]
  have hPreCell : ∀ H : PolyCell3, IsPreconnected (polyCellSet H) :=
    fun H => (hConvCell H).isPreconnected
  have hCell_sub_W : ∀ H ∈ cells_W, polyCellSet H ⊆ W := by
    intro H hH x hx
    rw [hPart_W.2.2]
    exact ⟨H, hH, hx⟩
  have hNodup_W : cells_W.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro a b hEq
    by_contra hne
    have hMem_a : cells_W[a] ∈ cells_W := List.getElem_mem a.isLt
    obtain ⟨x, hx⟩ := hPart_W.1 (cells_W[a]) hMem_a
    have hDisj_ab := hPart_W.2.1 a b hne
    have hEq' : cells_W[a] = cells_W[b] := hEq
    have hx_b : x ∈ interior (polyCellSet cells_W[b]) := by rwa [← hEq']
    exact Set.disjoint_left.mp hDisj_ab hx hx_b
  have hDisj_cellsW_val : ∀ H₁ ∈ cells_W, ∀ H₂ ∈ cells_W, H₁ ≠ H₂ →
      Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂)) := by
    intro H₁ hH₁ H₂ hH₂ hne
    obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp hH₁
    obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hH₂
    have hFin_ne : (⟨i₁, hi₁⟩ : Fin cells_W.length) ≠ ⟨i₂, hi₂⟩ := by
      intro hEq
      have hi_eq : i₁ = i₂ := Fin.mk.inj_iff.mp hEq
      subst hi_eq
      exact hne rfl
    exact hPart_W.2.1 ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hFin_ne
  refine ⟨hSub_BW, hDisj_B, hUnion_B, ?_⟩
  intro i
  let C_other : Set R3 := ⋃ j ∈ ({j : ι | j ≠ i} : Set ι), B j
  have hClosed_Cother : IsClosed C_other :=
    (Set.toFinite {j : ι | j ≠ i}).isClosed_biUnion (fun j _ => hClosed_B j)
  have hW_sub_split : W ⊆ B i ∪ C_other := by
    intro x hxW
    rw [← hUnion_B] at hxW
    rcases Set.mem_iUnion.mp hxW with ⟨j, hxj⟩
    by_cases hji : j = i
    · subst hji
      exact Or.inl hxj
    · exact Or.inr (Set.mem_biUnion hji hxj)
  have hDisj_split : B i ∩ C_other = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxi, hxc⟩
    rcases Set.mem_iUnion₂.mp hxc with ⟨j, hji, hxj⟩
    exact Set.disjoint_left.mp (hDisj_B i j (Ne.symm hji)) hxi hxj
  have hCell_in_Bi : ∀ H ∈ cells_W, (polyCellSet H ∩ B i).Nonempty → polyCellSet H ⊆ B i := by
    intro H hH hNe
    obtain ⟨x₀, hx₀_H, hx₀_Bi⟩ := hNe
    have hH_union : polyCellSet H ⊆ B i ∪ C_other :=
      (hCell_sub_W H hH).trans hW_sub_split
    have hH_disj : polyCellSet H ∩ (B i ∩ C_other) = ∅ := by
      rw [hDisj_split, Set.inter_empty]
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp (hPreCell H) (B i) C_other
        (hClosed_B i) hClosed_Cother hH_union hH_disj with hSub_i | hSub_other
    · exact hSub_i
    · exfalso
      have hx₀_inter : x₀ ∈ B i ∩ C_other := ⟨hx₀_Bi, hSub_other hx₀_H⟩
      rw [hDisj_split] at hx₀_inter
      exact hx₀_inter
  let pred_i : PolyCell3 → Bool := fun H => decide (polyCellSet H ∩ B i).Nonempty
  let cells_i : List PolyCell3 := cells_W.filter pred_i
  have hNodup_i : cells_i.Nodup := hNodup_W.filter pred_i
  refine ⟨cells_i, ?_, ?_, ?_⟩
  · intro H hH
    exact hPart_W.1 H (List.mem_filter.mp hH).1
  · intro a b hab
    have ha_mem : cells_i[a] ∈ cells_W :=
      (List.mem_filter.mp (List.getElem_mem a.isLt)).1
    have hb_mem : cells_i[b] ∈ cells_W :=
      (List.mem_filter.mp (List.getElem_mem b.isLt)).1
    have hVal_ne : cells_i[a] ≠ cells_i[b] := by
      intro hEq
      have hIdx_eq : a.val = b.val := (List.Nodup.getElem_inj_iff hNodup_i).mp hEq
      exact hab (Fin.ext hIdx_eq)
    exact hDisj_cellsW_val (cells_i[a]) ha_mem (cells_i[b]) hb_mem hVal_ne
  · ext x
    constructor
    · intro hx_Bi
      have hx_W : x ∈ W := hSub_BW i hx_Bi
      rw [hPart_W.2.2] at hx_W
      rcases hx_W with ⟨H, hH_W, hx_H⟩
      have hNe : (polyCellSet H ∩ B i).Nonempty := ⟨x, hx_H, hx_Bi⟩
      have hH_i : H ∈ cells_i :=
        List.mem_filter.mpr ⟨hH_W, decide_eq_true hNe⟩
      exact ⟨H, hH_i, hx_H⟩
    · rintro ⟨H, hH_i, hx_H⟩
      obtain ⟨hH_W, hDec⟩ := List.mem_filter.mp hH_i
      have hNe : (polyCellSet H ∩ B i).Nonempty := of_decide_eq_true hDec
      exact hCell_in_Bi H hH_W hNe hx_H


theorem shell_post_cut_eight_m_balls_schoenflies_fill (_hSchoenflies : ∀ (W_ball : Set R3) (cells_B : List PolyCell3) (b_collar : R3 → R3),
      IsCompact W_ball → IsPolyCellPartition W_ball cells_B →
      IsPiecewiseAffineMapOn (closedCube3 (9 / 8) \ openCube3 1) b_collar →
      Set.InjOn b_collar (plCubeBdry 1) →
      b_collar '' plCubeBdry 1 = W_ball \ interior W_ball →
      ∃ G_cube : R3 → R3,
        IsPiecewiseAffineMapOn (closedCube3 1) G_cube ∧
        Set.InjOn G_cube (closedCube3 1) ∧
        G_cube '' closedCube3 1 = W_ball ∧
        (∀ x ∈ plCubeBdry 1, G_cube x = b_collar x))
    (_hPAOpen : PAOpenAndSubPartitionProp)
    (_hTK : PAOrientedToolkitProp)
    (hLat : pcut_GlobalPALatticeSpec)
    (hPAInv : ∀ (X : Set R3) (b : R3 → R3),
      IsCompact X → IsPiecewiseAffineMapOn X b → Set.InjOn b X →
      ∃ b_inv : R3 → R3,
        IsPiecewiseAffineMapOn (b '' X) b_inv ∧
        (∀ u ∈ X, b_inv (b u) = u) ∧
        (∀ y ∈ b '' X, b (b_inv y) = y))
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
      let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
      let Rm : ℝ := (4 * m : ℝ)
      let W_m : Set R3 := B_m1 \ (interior B_m ∪
        h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1|) (|x 2|) < Rm})
      IsEastMeridionalWideSlab η (h_tilde ∘ rot90XY s.val) m W_m
        (α_m ∘ rot90XY s.val) (α_m1 ∘ rot90XY s.val)
        (-Rm + (4 * j.val : ℝ) + 2)
        (fun x => G_slab s j (rot90XY s.val x))) :
    let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
    let Rm : ℝ := (4 * m : ℝ)
    let W_m : Set R3 := B_m1 \ (interior B_m ∪
      h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1|) (|x 2|) < Rm})
    ∃ F_m F_m_inv : R3 → R3,
      IsPLHomeoOn (oneHandleShellDom c₁ Rm (Rm + 4)) W_m F_m F_m_inv ∧
      (∀ x ∈ oneHandleShellDom c₁ Rm (Rm + 4), |x 0| = c₁ → F_m x = h_tilde x) ∧
      (∀ x ∈ oneHandleShellDom c₁ Rm (Rm + 4), max (|x 1|) (|x 2|) = Rm → F_m x = α_m x) ∧
      (∀ x ∈ oneHandleShellDom c₁ Rm (Rm + 4), max (|x 1|) (|x 2|) = Rm + 4 → F_m x = α_m1 x) ∧
      (∀ y ∈ W_m, ∀ i : Fin 3, |F_m_inv y i - h_tilde_inv y i| ≤ 12) :=
by
  classical
  intro c₁ Rm W_m
  have hc₁_def : c₁ = 1 - (3 / 4 : ℝ) * η := rfl
  have hRm_def : Rm = (4 * m : ℝ) := rfl
  let δ_x : ℝ := η / 16
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2
  have hc₁_pos : 0 < c₁ := by rw [hc₁_def]; linarith
  have hδx_pos : 0 < δ_x := by dsimp [δ_x]; linarith
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hRm_ge4 : (4 : ℝ) ≤ Rm := by rw [hRm_def]; linarith

  let D_m : Set R3 := oneHandleShellDom c₁ Rm (Rm + 4)
  let U_all : Set R3 := ⋃ (s : Fin 4) (j : Fin (2 * m)), spcOpenNarSlabDom c₁ Rm s j
  let D_nar_all : Set R3 := ⋃ (s : Fin 4) (j : Fin (2 * m)), spcNarSlabDom c₁ Rm s j
  let W_rem : Set R3 :=
    W_m \ ⋃ (s : Fin 4) (j : Fin (2 * m)), G_slab s j '' spcOpenNarSlabDom c₁ Rm s j
  let P : Fin 4 → Fin (2 * m) → Set R3 :=
    fun s k => spcBlockChartFwd m c₁ δ_x Rm s k '' closedCube3 1
  let P_bdry : Fin 4 → Fin (2 * m) → Set R3 :=
    fun s k => spcBlockChartFwd m c₁ δ_x Rm s k '' plCubeBdry 1

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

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
    have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const

  have hOpenCube : ∀ B : ℝ, IsOpen (openCube3 B) := by
    intro B
    have hEq : openCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| < B} := by ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const

  have hCompactCube : ∀ B : ℝ, 0 ≤ B → IsCompact (closedCube3 B) := by
    intro B hB
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * B))
      (hClosedCube B) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hNorm_le_two_sup x B hB hx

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

  have hConvClosedBox : ∀ a b : R3, Convex ℝ (closedBox3 a b) := by
    intro a b x hx y hy α β hα hβ hαβ i
    have hx_i := hx i
    have hy_i := hy i
    change a i ≤ α * x i + β * y i ∧ α * x i + β * y i ≤ b i
    refine ⟨?_, ?_⟩
    · calc a i = (α + β) * a i := by rw [hαβ, one_mul]
        _ = α * a i + β * a i := by ring
        _ ≤ α * x i + β * y i :=
            add_le_add (mul_le_mul_of_nonneg_left hx_i.1 hα) (mul_le_mul_of_nonneg_left hy_i.1 hβ)
    · calc α * x i + β * y i ≤ α * b i + β * b i :=
            add_le_add (mul_le_mul_of_nonneg_left hx_i.2 hα) (mul_le_mul_of_nonneg_left hy_i.2 hβ)
        _ = (α + β) * b i := by ring
        _ = b i := by rw [hαβ, one_mul]

  have hConvOpenBox : ∀ a b : R3, Convex ℝ (openBox3 a b) := by
    intro a b x hx y hy α β hα hβ hαβ i
    have hx_i := hx i
    have hy_i := hy i
    change a i < α * x i + β * y i ∧ α * x i + β * y i < b i
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hβ1 : β = 1 := by linarith
      rw [hβ1]; simp only [zero_mul, one_mul, zero_add]; exact hy_i
    · refine ⟨?_, ?_⟩
      · calc a i = (α + β) * a i := by rw [hαβ, one_mul]
          _ = α * a i + β * a i := by ring
          _ < α * x i + β * y i :=
              add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx_i.1 hα_pos)
                (mul_le_mul_of_nonneg_left (le_of_lt hy_i.1) hβ)
      · calc α * x i + β * y i < α * b i + β * b i :=
              add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx_i.2 hα_pos)
                (mul_le_mul_of_nonneg_left (le_of_lt hy_i.2) hβ)
          _ = (α + β) * b i := by ring
          _ = b i := by rw [hαβ, one_mul]

  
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

  have hRot_cont : ∀ k : ℕ, Continuous (rot90XY k) := by
    intro k
    have hEq : rot90XY k = ⇑(rot90Aff k) := by funext x; exact (hRotAff_eq k x).symm
    rw [hEq]
    exact (rot90Aff k).continuous_of_finiteDimensional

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

  
  have hPreconn_bdry1 : IsPreconnected (plCubeBdry 1) := by
    let F_xp := closedBox3 (BraidClosure.mkR3 1 (-1) (-1)) (BraidClosure.mkR3 1 1 1)
    let F_yp := closedBox3 (BraidClosure.mkR3 (-1) 1 (-1)) (BraidClosure.mkR3 1 1 1)
    let F_zp := closedBox3 (BraidClosure.mkR3 (-1) (-1) 1) (BraidClosure.mkR3 1 1 1)
    let F_zm := closedBox3 (BraidClosure.mkR3 (-1) (-1) (-1)) (BraidClosure.mkR3 1 1 (-1))
    let F_xm := closedBox3 (BraidClosure.mkR3 (-1) (-1) (-1)) (BraidClosure.mkR3 (-1) 1 1)
    let F_ym := closedBox3 (BraidClosure.mkR3 (-1) (-1) (-1)) (BraidClosure.mkR3 1 (-1) 1)
    have h12 : IsPreconnected (F_xp ∪ F_yp) := by
      refine (hConvClosedBox _ _).isPreconnected.union (BraidClosure.mkR3 1 1 1) ?_ ?_
        (hConvClosedBox _ _).isPreconnected
      · intro i; fin_cases i <;> simp [BraidClosure.mkR3]
      · intro i; fin_cases i <;> simp [BraidClosure.mkR3]
    have h123 : IsPreconnected ((F_xp ∪ F_yp) ∪ F_zp) := by
      refine h12.union (BraidClosure.mkR3 1 1 1) ?_ ?_ (hConvClosedBox _ _).isPreconnected
      · left; intro i; fin_cases i <;> simp [BraidClosure.mkR3]
      · intro i; fin_cases i <;> simp [BraidClosure.mkR3]
    have h1234 : IsPreconnected (((F_xp ∪ F_yp) ∪ F_zp) ∪ F_zm) := by
      refine h123.union (BraidClosure.mkR3 1 (-1) (-1)) ?_ ?_ (hConvClosedBox _ _).isPreconnected
      · left; left; intro i; fin_cases i <;> simp [BraidClosure.mkR3]
      · intro i; fin_cases i <;> simp [BraidClosure.mkR3]
    have h12345 : IsPreconnected ((((F_xp ∪ F_yp) ∪ F_zp) ∪ F_zm) ∪ F_xm) := by
      refine h1234.union (BraidClosure.mkR3 (-1) (-1) (-1)) ?_ ?_
        (hConvClosedBox _ _).isPreconnected
      · right; intro i; fin_cases i <;> simp [BraidClosure.mkR3]
      · intro i; fin_cases i <;> simp [BraidClosure.mkR3]
    have hAll : IsPreconnected (((((F_xp ∪ F_yp) ∪ F_zp) ∪ F_zm) ∪ F_xm) ∪ F_ym) := by
      refine h12345.union (BraidClosure.mkR3 (-1) (-1) (-1)) ?_ ?_
        (hConvClosedBox _ _).isPreconnected
      · right; intro i; fin_cases i <;> simp [BraidClosure.mkR3]
      · intro i; fin_cases i <;> simp [BraidClosure.mkR3]
    have hEq : plCubeBdry 1 = (((((F_xp ∪ F_yp) ∪ F_zp) ∪ F_zm) ∪ F_xm) ∪ F_ym) := by
      ext u
      simp only [plCubeBdry, Set.mem_diff, closedCube3, openCube3, Set.mem_setOf_eq, Set.mem_union]
      constructor
      · rintro ⟨hcl, hnop⟩
        have h0 := abs_le.mp (hcl 0)
        have h1 := abs_le.mp (hcl 1)
        have h2 := abs_le.mp (hcl 2)
        by_cases hc0 : |u 0| = 1
        · rcases eq_or_eq_neg_of_abs_eq hc0 with hp | hn
          · left; left; left; left; left
            intro i; fin_cases i <;> simp [BraidClosure.mkR3, hp] <;> exact ⟨by linarith, by linarith⟩
          · left; right
            intro i; fin_cases i <;> simp [BraidClosure.mkR3, hn] <;> exact ⟨by linarith, by linarith⟩
        · by_cases hc1 : |u 1| = 1
          · rcases eq_or_eq_neg_of_abs_eq hc1 with hp | hn
            · left; left; left; left; right
              intro i; fin_cases i <;> simp [BraidClosure.mkR3, hp] <;> exact ⟨by linarith, by linarith⟩
            · right
              intro i; fin_cases i <;> simp [BraidClosure.mkR3, hn] <;> exact ⟨by linarith, by linarith⟩
          · have hc2 : |u 2| = 1 := by
              apply le_antisymm (hcl 2)
              by_contra hlt2
              apply hnop
              intro i; fin_cases i
              · exact lt_of_le_of_ne (hcl 0) hc0
              · exact lt_of_le_of_ne (hcl 1) hc1
              · exact not_le.mp hlt2
            rcases eq_or_eq_neg_of_abs_eq hc2 with hp | hn
            · left; left; left; right
              intro i; fin_cases i <;> simp [BraidClosure.mkR3, hp] <;> exact ⟨by linarith, by linarith⟩
            · left; left; right
              intro i; fin_cases i <;> simp [BraidClosure.mkR3, hn] <;> exact ⟨by linarith, by linarith⟩
      · have hSub : ∀ {a b : R3}, -1 ≤ a 0 → b 0 ≤ 1 → -1 ≤ a 1 → b 1 ≤ 1 → -1 ≤ a 2 → b 2 ≤ 1 →
            (a 0 = 1 ∨ b 0 = -1 ∨ a 1 = 1 ∨ b 1 = -1 ∨ a 2 = 1 ∨ b 2 = -1) →
            ∀ x ∈ closedBox3 a b, (∀ i : Fin 3, |x i| ≤ 1) ∧ ¬ (∀ i : Fin 3, |x i| < 1) := by
          intro a b ha0 hb0 ha1 hb1 ha2 hb2 hside x hx
          have x0 := hx 0; have x1 := hx 1; have x2 := hx 2
          refine ⟨fun i => ?_, fun hop => ?_⟩
          · fin_cases i
            · change |x 0| ≤ 1; exact abs_le.mpr ⟨by linarith [x0.1], by linarith [x0.2]⟩
            · change |x 1| ≤ 1; exact abs_le.mpr ⟨by linarith [x1.1], by linarith [x1.2]⟩
            · change |x 2| ≤ 1; exact abs_le.mpr ⟨by linarith [x2.1], by linarith [x2.2]⟩
          · have o0 := hop 0; have o1 := hop 1; have o2 := hop 2
            rcases hside with hs | hs | hs | hs | hs | hs
            · linarith [le_abs_self (x 0), x0.1]
            · linarith [neg_le_abs (x 0), x0.2]
            · linarith [le_abs_self (x 1), x1.1]
            · linarith [neg_le_abs (x 1), x1.2]
            · linarith [le_abs_self (x 2), x2.1]
            · linarith [neg_le_abs (x 2), x2.2]
        rintro (((((h1 | h2) | h3) | h4) | h5) | h6)
        · exact hSub (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (Or.inl (by simp [BraidClosure.mkR3])) u h1
        · exact hSub (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (Or.inr (Or.inr (Or.inl (by simp [BraidClosure.mkR3])))) u h2
        · exact hSub (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [BraidClosure.mkR3])))))) u h3
        · exact hSub (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [BraidClosure.mkR3])))))) u h4
        · exact hSub (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (Or.inr (Or.inl (by simp [BraidClosure.mkR3]))) u h5
        · exact hSub (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (Or.inr (Or.inr (Or.inr (Or.inl (by simp [BraidClosure.mkR3]))))) u h6
    rw [hEq]
    exact hAll

  have hPreconn_extDom : IsPreconnected (openCube3 (9 / 8) \ closedCube3 1) := by
    let O_xp := openBox3 (BraidClosure.mkR3 1 (-(9 / 8)) (-(9 / 8)))
      (BraidClosure.mkR3 (9 / 8) (9 / 8) (9 / 8))
    let O_yp := openBox3 (BraidClosure.mkR3 (-(9 / 8)) 1 (-(9 / 8)))
      (BraidClosure.mkR3 (9 / 8) (9 / 8) (9 / 8))
    let O_zp := openBox3 (BraidClosure.mkR3 (-(9 / 8)) (-(9 / 8)) 1)
      (BraidClosure.mkR3 (9 / 8) (9 / 8) (9 / 8))
    let O_zm := openBox3 (BraidClosure.mkR3 (-(9 / 8)) (-(9 / 8)) (-(9 / 8)))
      (BraidClosure.mkR3 (9 / 8) (9 / 8) (-1))
    let O_xm := openBox3 (BraidClosure.mkR3 (-(9 / 8)) (-(9 / 8)) (-(9 / 8)))
      (BraidClosure.mkR3 (-1) (9 / 8) (9 / 8))
    let O_ym := openBox3 (BraidClosure.mkR3 (-(9 / 8)) (-(9 / 8)) (-(9 / 8)))
      (BraidClosure.mkR3 (9 / 8) (-1) (9 / 8))
    have h12 : IsPreconnected (O_xp ∪ O_yp) := by
      refine (hConvOpenBox _ _).isPreconnected.union
        (BraidClosure.mkR3 (17 / 16) (17 / 16) (17 / 16)) ?_ ?_
        (hConvOpenBox _ _).isPreconnected
      · intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num
      · intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num
    have h123 : IsPreconnected ((O_xp ∪ O_yp) ∪ O_zp) := by
      refine h12.union (BraidClosure.mkR3 (17 / 16) (17 / 16) (17 / 16)) ?_ ?_
        (hConvOpenBox _ _).isPreconnected
      · left; intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num
      · intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num
    have h1234 : IsPreconnected (((O_xp ∪ O_yp) ∪ O_zp) ∪ O_zm) := by
      refine h123.union (BraidClosure.mkR3 (17 / 16) 0 (-(17 / 16))) ?_ ?_
        (hConvOpenBox _ _).isPreconnected
      · left; left; intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num
      · intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num
    have h12345 : IsPreconnected ((((O_xp ∪ O_yp) ∪ O_zp) ∪ O_zm) ∪ O_xm) := by
      refine h1234.union (BraidClosure.mkR3 (-(17 / 16)) (-(17 / 16)) (-(17 / 16))) ?_ ?_
        (hConvOpenBox _ _).isPreconnected
      · right; intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num
      · intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num
    have hAll : IsPreconnected (((((O_xp ∪ O_yp) ∪ O_zp) ∪ O_zm) ∪ O_xm) ∪ O_ym) := by
      refine h12345.union (BraidClosure.mkR3 (-(17 / 16)) (-(17 / 16)) (-(17 / 16))) ?_ ?_
        (hConvOpenBox _ _).isPreconnected
      · right; intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num
      · intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num
    have hEq : openCube3 (9 / 8) \ closedCube3 1 =
        (((((O_xp ∪ O_yp) ∪ O_zp) ∪ O_zm) ∪ O_xm) ∪ O_ym) := by
      ext u
      simp only [Set.mem_diff, openCube3, closedCube3, Set.mem_setOf_eq, Set.mem_union]
      constructor
      · rintro ⟨hop, hncl⟩
        have h0 := abs_lt.mp (hop 0)
        have h1 := abs_lt.mp (hop 1)
        have h2 := abs_lt.mp (hop 2)
        by_cases hc0 : 1 < |u 0|
        · rcases lt_abs.mp hc0 with hp | hn
          · left; left; left; left; left
            intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
          · left; right
            intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
        · by_cases hc1 : 1 < |u 1|
          · rcases lt_abs.mp hc1 with hp | hn
            · left; left; left; left; right
              intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
            · right
              intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
          · have hc2 : 1 < |u 2| := by
              by_contra hle2
              apply hncl
              intro i; fin_cases i
              · exact not_lt.mp hc0
              · exact not_lt.mp hc1
              · exact not_lt.mp hle2
            rcases lt_abs.mp hc2 with hp | hn
            · left; left; left; right
              intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
            · left; left; right
              intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
      · have hSub : ∀ {a b : R3}, -(9 / 8) ≤ a 0 → b 0 ≤ 9 / 8 →
            -(9 / 8) ≤ a 1 → b 1 ≤ 9 / 8 → -(9 / 8) ≤ a 2 → b 2 ≤ 9 / 8 →
            (1 ≤ a 0 ∨ b 0 ≤ -1 ∨ 1 ≤ a 1 ∨ b 1 ≤ -1 ∨ 1 ≤ a 2 ∨ b 2 ≤ -1) →
            ∀ x ∈ openBox3 a b, (∀ i : Fin 3, |x i| < 9 / 8) ∧ ¬ (∀ i : Fin 3, |x i| ≤ 1) := by
          intro a b ha0 hb0 ha1 hb1 ha2 hb2 hside x hx
          have x0 := hx 0; have x1 := hx 1; have x2 := hx 2
          refine ⟨fun i => ?_, fun hcl => ?_⟩
          · fin_cases i
            · change |x 0| < 9 / 8; exact abs_lt.mpr ⟨by linarith [x0.1], by linarith [x0.2]⟩
            · change |x 1| < 9 / 8; exact abs_lt.mpr ⟨by linarith [x1.1], by linarith [x1.2]⟩
            · change |x 2| < 9 / 8; exact abs_lt.mpr ⟨by linarith [x2.1], by linarith [x2.2]⟩
          · have c0 := hcl 0; have c1 := hcl 1; have c2 := hcl 2
            rcases hside with hs | hs | hs | hs | hs | hs
            · linarith [le_abs_self (x 0), x0.1]
            · linarith [neg_le_abs (x 0), x0.2]
            · linarith [le_abs_self (x 1), x1.1]
            · linarith [neg_le_abs (x 1), x1.2]
            · linarith [le_abs_self (x 2), x2.1]
            · linarith [neg_le_abs (x 2), x2.2]
        rintro (((((h1 | h2) | h3) | h4) | h5) | h6)
        · exact hSub (by simp [BraidClosure.mkR3]; norm_num) (by simp [BraidClosure.mkR3])
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (Or.inl (by simp [BraidClosure.mkR3])) u h1
        · exact hSub (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (by simp [BraidClosure.mkR3]; norm_num) (by simp [BraidClosure.mkR3])
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (Or.inr (Or.inr (Or.inl (by simp [BraidClosure.mkR3])))) u h2
        · exact hSub (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (by simp [BraidClosure.mkR3]; norm_num) (by simp [BraidClosure.mkR3])
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [BraidClosure.mkR3])))))) u h3
        · exact hSub (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3]; norm_num)
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [BraidClosure.mkR3])))))) u h4
        · exact hSub (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3]; norm_num)
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (Or.inr (Or.inl (by simp [BraidClosure.mkR3]))) u h5
        · exact hSub (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3]; norm_num)
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (Or.inr (Or.inr (Or.inr (Or.inl (by simp [BraidClosure.mkR3]))))) u h6
    rw [hEq]
    exact hAll

  have hCompact_bdry1 : IsCompact (plCubeBdry 1) :=
    (hCompactCube 1 (by norm_num)).diff (hOpenCube 1)

  have hBdry1_sub_col : plCubeBdry 1 ⊆ closedCube3 (9 / 8) \ openCube3 1 :=
    fun _ ⟨hcl, hnop⟩ => ⟨fun i => le_trans (hcl i) (by norm_num), hnop⟩

  
  obtain ⟨_, hSlab_nar_encl, B_ext, cells_rem, hPA_Bext, hInj_Bext, hBext_ht, hBext_αm,
      hBext_αm1, hBext_slab, hBext_Wrem, hComp_Wrem, hPart_Wrem, _, hBdry_Wrem, hLoc_ext⟩ :=
    post_cut_four_stratum_map_and_residual_polyhedron _hPAOpen _hTK η hη
      h_tilde h_tilde_inv hCont_ht hOpen_ht hCont_inv hLeft_ht hPA_ht
      m hm B_m B_m1 cells_Bm cells_Bm1 cells_Wm
      α_m α_m_inv α_m1 α_m1_inv β_sh β_sh_inv Pi_m G_slab
      hCut_m hCut_m1 hShell hSlabs

  obtain ⟨hCharts, hDisj_P, hDisj_Nar, hDisj_PNar, hDm_diff_eq, hDm_union_eq,
      hPostBdry_eq, hEncl_props, hSlab_drift⟩ :=
    shell_eight_m_blocks_and_lhex_collar_charts hLat _hTK η hη m hm

  
  have hOpenSubNar : ∀ (s : Fin 4) (j : Fin (2 * m)),
      spcOpenNarSlabDom c₁ Rm s j ⊆ spcNarSlabDom c₁ Rm s j := by
    rintro s j _ ⟨u, ⟨hu0, hu1a, hu1b, hu2⟩, rfl⟩
    exact ⟨u, ⟨hu0, hu1a, hu1b, le_of_lt hu2⟩, rfl⟩

  have hNarSubWide : ∀ (s : Fin 4) (j : Fin (2 * m)),
      spcNarSlabDom c₁ Rm s j ⊆ spcWideSlabDom c₁ Rm s j := by
    rintro s j _ ⟨u, ⟨hu0, hu1a, hu1b, hu2⟩, rfl⟩
    exact ⟨u, ⟨hu0, hu1a, hu1b, le_trans hu2 (by norm_num)⟩, rfl⟩

  have hNarSubExt : ∀ (s : Fin 4) (j : Fin (2 * m)),
      spcNarSlabDom c₁ Rm s j ⊆ spcExtCollarDom m c₁ δ_x Rm := by
    rintro s j _ ⟨u, ⟨hu0, hu1a, hu1b, hu2⟩, rfl⟩
    have hj_lo : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
    have hj_hi : ((j.val + 1 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
      exact_mod_cast (by omega : j.val + 1 ≤ 2 * m)
    push_cast at hj_hi
    have hcj : |-Rm + (4 * j.val : ℝ) + 2| ≤ Rm - 2 := by
      rw [hRm_def] at *; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hu2_abs : |u 2| ≤ Rm - 15 / 8 := by
      have h1 := (abs_le.mp hu2).1
      have h2 := (abs_le.mp hu2).2
      have hc1 := (abs_le.mp hcj).1
      have hc2 := (abs_le.mp hcj).2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hu1_pos : 0 ≤ u 1 := by linarith
    have hu1_abs : |u 1| = u 1 := abs_of_nonneg hu1_pos
    have hmax_u : max (|u 1|) (|u 2|) = u 1 := by
      rw [hu1_abs]; exact max_eq_left (by linarith)
    refine ⟨?_, ?_, ?_, Or.inr (Or.inr (Or.inr ⟨s, j, ⟨u, ⟨hu0, hu1a, hu1b, hu2⟩, rfl⟩⟩))⟩
    · rw [hRot_0]; linarith
    · rw [hRot_max, hmax_u]; linarith
    · rw [hRot_max, hmax_u]; linarith

  have hComp_Nar : ∀ (s : Fin 4) (j : Fin (2 * m)), IsCompact (spcNarSlabDom c₁ Rm s j) := by
    intro s j
    let cj : ℝ := -Rm + (4 * j.val : ℝ) + 2
    let a : R3 := BraidClosure.mkR3 (-c₁) Rm (cj - 1 / 8)
    let b : R3 := BraidClosure.mkR3 c₁ (Rm + 4) (cj + 1 / 8)
    have hEqBox : eastMeridSlabDom c₁ Rm cj (1 / 8) = closedBox3 a b := by
      ext u
      simp only [eastMeridSlabDom, closedBox3, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hu0, hu1a, hu1b, hu2⟩ i
        rcases abs_le.mp hu0 with ⟨h0a, h0b⟩
        rcases abs_le.mp hu2 with ⟨h2a, h2b⟩
        fin_cases i <;> simp [a, b, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
      · intro h
        have h0 := h 0; have h1 := h 1; have h2 := h 2
        change -c₁ ≤ u 0 ∧ u 0 ≤ c₁ at h0
        change Rm ≤ u 1 ∧ u 1 ≤ Rm + 4 at h1
        change cj - 1 / 8 ≤ u 2 ∧ u 2 ≤ cj + 1 / 8 at h2
        exact ⟨abs_le.mpr h0, h1.1, h1.2, abs_le.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
    have hComp_east : IsCompact (eastMeridSlabDom c₁ Rm cj (1 / 8)) := by
      rw [hEqBox]
      let B_max : ℝ := max c₁ (max (Rm + 4) (|cj| + 1))
      have hB_nonneg : 0 ≤ B_max := le_trans (le_of_lt hc₁_pos) (le_max_left _ _)
      refine IsCompact.of_isClosed_subset (hCompactCube B_max hB_nonneg) (hClosedBox a b) ?_
      intro u hu i
      have h0 := hu 0; have h1 := hu 1; have h2 := hu 2
      change -c₁ ≤ u 0 ∧ u 0 ≤ c₁ at h0
      change Rm ≤ u 1 ∧ u 1 ≤ Rm + 4 at h1
      change cj - 1 / 8 ≤ u 2 ∧ u 2 ≤ cj + 1 / 8 at h2
      fin_cases i
      · change |u 0| ≤ B_max
        exact le_trans (abs_le.mpr h0) (le_max_left _ _)
      · change |u 1| ≤ B_max
        have hu1 : |u 1| ≤ Rm + 4 := abs_le.mpr ⟨by linarith [h1.1], h1.2⟩
        exact le_trans hu1 (le_trans (le_max_left _ _) (le_max_right _ _))
      · change |u 2| ≤ B_max
        have hu2 : |u 2| ≤ |cj| + 1 := abs_le.mpr
          ⟨by linarith [neg_le_abs cj, h2.1], by linarith [le_abs_self cj, h2.2]⟩
        exact le_trans hu2 (le_trans (le_max_right _ _) (le_max_right _ _))
    exact hComp_east.image (hRot_cont s.val)

  have hSlab_in_Wm : ∀ (s : Fin 4) (j : Fin (2 * m)),
      G_slab s j '' spcNarSlabDom c₁ Rm s j ⊆ W_m := by
    intro s j
    have hWide : G_slab s j '' spcWideSlabDom c₁ Rm s j ⊆ W_m := by
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact (hSlabs s j).2.2.1 ⟨u, hu, rfl⟩
    exact Set.Subset.trans (Set.image_mono (hNarSubWide s j)) hWide

  
  let Idx : Type := Fin 4 × Fin (2 * m)
  let Phi : Idx → R3 → R3 := fun p => spcBlockChartFwd m c₁ δ_x Rm p.1 p.2
  let Phi_inv : Idx → R3 → R3 := fun p => spcBlockChartInv m c₁ δ_x Rm p.1 p.2
  let b_collar : Idx → R3 → R3 := fun p u => B_ext (Phi p u)
  let S_blk : Idx → Set R3 := fun p => b_collar p '' plCubeBdry 1

  have hInj_Phi : ∀ p : Idx, Set.InjOn (Phi p) (closedCube3 (9 / 8)) := by
    intro p u₁ hu₁ u₂ hu₂ hEq
    calc u₁ = Phi_inv p (Phi p u₁) := ((hCharts p.1 p.2).2.2.2.2.1 u₁ hu₁).symm
      _ = Phi_inv p (Phi p u₂) := by rw [hEq]
      _ = u₂ := (hCharts p.1 p.2).2.2.2.2.1 u₂ hu₂

  have hPA_bcol : ∀ p : Idx,
      IsPiecewiseAffineMapOn (closedCube3 (9 / 8) \ openCube3 1) (b_collar p) :=
    fun p => _hTK.1 (closedCube3 (9 / 8) \ openCube3 1) (spcExtCollarDom m c₁ δ_x Rm)
      (Phi p) B_ext (hCharts p.1 p.2).2.1 (hCharts p.1 p.2).2.2.2.2.2.2.1 hPA_Bext

  have hInj_bcol_col : ∀ p : Idx, Set.InjOn (b_collar p) (closedCube3 (9 / 8) \ openCube3 1) := by
    intro p u₁ hu₁ u₂ hu₂ hEq
    have hPhiEq : Phi p u₁ = Phi p u₂ :=
      hInj_Bext ((hCharts p.1 p.2).2.2.2.2.2.2.1 u₁ hu₁)
        ((hCharts p.1 p.2).2.2.2.2.2.2.1 u₂ hu₂) hEq
    exact hInj_Phi p hu₁.1 hu₂.1 hPhiEq

  have hInj_bcol_bdry : ∀ p : Idx, Set.InjOn (b_collar p) (plCubeBdry 1) :=
    fun p => (hInj_bcol_col p).mono hBdry1_sub_col

  have hS_eq_Pbdry : ∀ p : Idx, S_blk p = B_ext '' P_bdry p.1 p.2 := by
    intro p
    dsimp only [S_blk, b_collar, P_bdry, Phi]
    rw [Set.image_image]

  
  have hRm4_eq : (4 * (m + 1 : ℕ) : ℝ) = Rm + 4 := by rw [hRm_def]; push_cast; ring

  have hS_sub_encl : ∀ p : Idx,
      S_blk p ⊆ h_tilde '' spcBlockEnclDom m c₁ Rm p.1 p.2 := by
    intro p
    rw [hS_eq_Pbdry p]
    rintro _ ⟨x, hx_bdry, rfl⟩
    have hx_ext : x ∈ spcExtCollarDom m c₁ δ_x Rm := by
      rcases hx_bdry with ⟨u, hu, rfl⟩
      exact (hCharts p.1 p.2).2.2.2.2.2.2.1 u (hBdry1_sub_col hu)
    rcases (hEncl_props p.1 p.2).2.2.2.2.2.2.2.1 x hx_bdry with
      ⟨hx0_eq, hx_encl⟩ | ⟨hx0_le, hxr_eq, hw_prop⟩ | ⟨hx0_le, hxr_eq, hw_prop⟩ |
      ⟨s', j', hx_nar, hSub_encl⟩
    · rw [hBext_ht x hx_ext (le_of_eq hx0_eq.symm)]
      exact ⟨x, hx_encl, rfl⟩
    · rw [hBext_αm x hx_ext hx0_le (le_of_eq hxr_eq)]
      have hx_Cann : x ∈ oneHandleAnnCollarDom c₁ δ_x Rm (1 / 8) :=
        ⟨by linarith [hx0_le], by linarith [hxr_eq], by linarith [hxr_eq]⟩
      have hα_Bm : α_m x ∈ B_m :=
        (hCut_m.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx_Cann hx0_le).mpr (le_of_eq hxr_eq)
      rcases hCut_m.2.2.2.1 hα_Bm with ⟨w, hw_core, hEq_w⟩
      have hwinv : h_tilde_inv (α_m x) = w := by rw [← hEq_w, hLeft_ht]
      have hdr := hCut_m.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx_Cann
      rw [hwinv] at hdr
      exact ⟨w, hw_prop w hw_core.1 hdr.2.1 hdr.2.2, hEq_w⟩
    · rw [hBext_αm1 x hx_ext hx0_le (le_of_eq hxr_eq.symm)]
      have hx_Cann1 : x ∈ oneHandleAnnCollarDom c₁ δ_x (4 * (m + 1 : ℕ) : ℝ) (1 / 8) := by
        rw [hRm4_eq]
        exact ⟨by linarith [hx0_le], by linarith [hxr_eq], by linarith [hxr_eq]⟩
      have hα_Bm1 : α_m1 x ∈ B_m1 :=
        (hCut_m1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx_Cann1 hx0_le).mpr
          (by rw [hRm4_eq]; exact le_of_eq hxr_eq)
      rcases hCut_m1.2.2.2.1 hα_Bm1 with ⟨w, hw_core, hEq_w⟩
      have hwinv : h_tilde_inv (α_m1 x) = w := by rw [← hEq_w, hLeft_ht]
      have hdr := hCut_m1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx_Cann1
      rw [hwinv] at hdr
      exact ⟨w, hw_prop w hw_core.1 hdr.2.1 hdr.2.2, hEq_w⟩
    · rw [hBext_slab s' j' x hx_nar]
      have hmem : G_slab s' j' x ∈ G_slab s' j' '' spcWideSlabDom c₁ Rm s' j' :=
        ⟨x, hNarSubWide s' j' hx_nar, rfl⟩
      exact Set.image_mono hSub_encl ((hSlab_nar_encl s' j').2 hmem)

  
  choose B_blk hB_blk using fun p : Idx =>
    polyhedral_collar_sphere_jordan_enclosure
      cube_bdry_sign_definite_conforming_triangulation
      (b_collar p) (hPA_bcol p) (hInj_bcol_bdry p)

  
  let r_inf : R3 → ℝ := fun z => max (|z 0|) (max (|z 1|) (|z 2|))
  have hCont_rinf : Continuous r_inf :=
    (hCont_coord 0).abs.max ((hCont_coord 1).abs.max (hCont_coord 2).abs)

  have hrinf_nonneg : ∀ z : R3, 0 ≤ r_inf z :=
    fun z => le_trans (abs_nonneg (z 0)) (le_max_left _ _)

  have hrinf_le_norm : ∀ z : R3, r_inf z ≤ ‖z‖ := by
    intro z
    have h0 : |z 0| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z 0
    have h1 : |z 1| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z 1
    have h2 : |z 2| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z 2
    exact max_le h0 (max_le h1 h2)

  have hrinf_pos_of_ne : ∀ {z : R3}, z ≠ 0 → 0 < r_inf z := by
    intro z hz
    rcases lt_or_eq_of_le (hrinf_nonneg z) with hpos | hzero
    · exact hpos
    · exfalso
      apply hz
      ext i
      have hle : |z i| ≤ 0 := by
        fin_cases i
        · exact le_trans (le_max_left _ _) (le_of_eq hzero.symm)
        · exact le_trans (le_max_left _ _)
            (le_trans (le_max_right _ _) (le_of_eq hzero.symm))
        · exact le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_of_eq hzero.symm))
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))

  have hrinf_cube1 : ∀ z : R3, z ∈ closedCube3 1 ↔ r_inf z ≤ 1 := by
    intro z
    constructor
    · intro hz; exact max_le (hz 0) (max_le (hz 1) (hz 2))
    · intro hr i
      fin_cases i
      · exact le_trans (le_max_left _ _) hr
      · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hr)
      · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hr)

  have hrinf_bdry1 : ∀ z : R3, z ∈ plCubeBdry 1 ↔ r_inf z = 1 := by
    intro z
    simp only [plCubeBdry, Set.mem_diff]
    rw [hrinf_cube1]
    have hop_iff : z ∈ openCube3 1 ↔ r_inf z < 1 := by
      constructor
      · intro hz; exact max_lt (hz 0) (max_lt (hz 1) (hz 2))
      · intro hr i
        fin_cases i
        · exact lt_of_le_of_lt (le_max_left _ _) hr
        · exact lt_of_le_of_lt (le_max_left _ _) (lt_of_le_of_lt (le_max_right _ _) hr)
        · exact lt_of_le_of_lt (le_max_right _ _) (lt_of_le_of_lt (le_max_right _ _) hr)
    rw [hop_iff]
    exact ⟨fun ⟨hle, hnlt⟩ => le_antisymm hle (not_lt.mp hnlt),
      fun heq => ⟨le_of_eq heq, by linarith⟩⟩

  have hrinf_smul_pos : ∀ {c : ℝ} (hc : 0 < c) (z : R3), r_inf (c • z) = c * r_inf z := by
    intro c hc z
    have h0 : |(c • z) 0| = c * |z 0| := by
      change |c * z 0| = c * |z 0|; rw [abs_mul, abs_of_pos hc]
    have h1 : |(c • z) 1| = c * |z 1| := by
      change |c * z 1| = c * |z 1|; rw [abs_mul, abs_of_pos hc]
    have h2 : |(c • z) 2| = c * |z 2| := by
      change |c * z 2| = c * |z 2|; rw [abs_mul, abs_of_pos hc]
    dsimp only [r_inf]
    rw [h0, h1, h2, ← mul_max_of_nonneg _ _ (le_of_lt hc), ← mul_max_of_nonneg _ _ (le_of_lt hc)]

  let u_cap : R3 := BraidClosure.mkR3 1 0 0
  have hu_cap_bdry : u_cap ∈ plCubeBdry 1 := by
    rw [hrinf_bdry1]
    dsimp [u_cap, r_inf, BraidClosure.mkR3]
    norm_num

  have hB_sub_encl : ∀ p : Idx,
      B_blk p ⊆ h_tilde '' spcBlockEnclDom m c₁ Rm p.1 p.2 := by
    intro p p₀ hp₀
    by_contra hp₀_out
    let Omega_blk := spcBlockEnclDom m c₁ Rm p.1 p.2
    let u_star := spcBlockStarCenter m Rm p.1 p.2
    let φ_bdry : R3 → R3 := fun u => h_tilde_inv (b_collar p u)
    have hφ_props : ∀ u ∈ plCubeBdry 1, φ_bdry u ∈ Omega_blk ∧ h_tilde (φ_bdry u) = b_collar p u := by
      intro u hu
      rcases hS_sub_encl p ⟨u, hu, rfl⟩ with ⟨w, hw, hEq⟩
      dsimp only [φ_bdry]
      rw [← hEq, hLeft_ht]
      exact ⟨hw, rfl⟩
    have hCont_φ : ContinuousOn φ_bdry (plCubeBdry 1) := by
      refine hCont_inv.comp ((hPA_bcol p).1.mono hBdry1_sub_col) ?_
      intro u hu
      rcases hS_sub_encl p ⟨u, hu, rfl⟩ with ⟨w, _, hEq⟩
      exact ⟨w, Set.mem_univ w, hEq⟩
    obtain ⟨u_max, _, hu_max⟩ :=
      hCompact_bdry1.exists_isMaxOn ⟨u_cap, hu_cap_bdry⟩
        (continuous_norm.comp_continuousOn (hCont_φ.sub continuousOn_const))
    let M_bd : ℝ := ‖φ_bdry u_max - u_star‖ + 1
    have hM_pos : 0 < M_bd := by dsimp [M_bd]; linarith [norm_nonneg (φ_bdry u_max - u_star)]
    have hφ_bound : ∀ u ∈ plCubeBdry 1, ‖φ_bdry u - u_star‖ ≤ M_bd := by
      intro u hu
      have hle : ‖φ_bdry u - u_star‖ ≤ ‖φ_bdry u_max - u_star‖ := isMaxOn_iff.mp hu_max u hu
      dsimp [M_bd]; linarith
    let ψ_cone : R3 → R3 := fun z =>
      if z = 0 then u_star
      else (1 - r_inf z) • u_star + (r_inf z) • φ_bdry ((r_inf z)⁻¹ • z)
    let g_top : R3 → R3 := fun z => h_tilde (ψ_cone z)
    have hq_bdry : ∀ {z : R3}, z ≠ 0 → (r_inf z)⁻¹ • z ∈ plCubeBdry 1 := by
      intro z hz
      have hr_pos : 0 < r_inf z := hrinf_pos_of_ne hz
      rw [hrinf_bdry1, hrinf_smul_pos (inv_pos.mpr hr_pos) z]
      exact inv_mul_cancel₀ (ne_of_gt hr_pos)
    have hContAt0 : ContinuousAt ψ_cone 0 := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε / M_bd, div_pos hε hM_pos, fun z hz => ?_⟩
      have hψ0 : ψ_cone 0 = u_star := by simp [ψ_cone]
      rw [hψ0, dist_eq_norm]
      rw [dist_zero_right] at hz
      by_cases hzz : z = 0
      · subst hzz; simp [ψ_cone, hε]
      · have hdiff : ψ_cone z - u_star =
            (r_inf z) • (φ_bdry ((r_inf z)⁻¹ • z) - u_star) := by
          dsimp only [ψ_cone]
          rw [if_neg hzz, sub_smul, one_smul, smul_sub]
          abel
        rw [hdiff, norm_smul, Real.norm_of_nonneg (hrinf_nonneg z)]
        have h1 : r_inf z * ‖φ_bdry ((r_inf z)⁻¹ • z) - u_star‖ ≤ r_inf z * M_bd :=
          mul_le_mul_of_nonneg_left (hφ_bound _ (hq_bdry hzz)) (hrinf_nonneg z)
        have h2 : r_inf z * M_bd ≤ ‖z‖ * M_bd :=
          mul_le_mul_of_nonneg_right (hrinf_le_norm z) (le_of_lt hM_pos)
        have h3 : ‖z‖ * M_bd < (ε / M_bd) * M_bd :=
          mul_lt_mul_of_pos_right hz hM_pos
        rw [div_mul_cancel₀ ε (ne_of_gt hM_pos)] at h3
        linarith
    let S_nz : Set R3 := closedCube3 1 \ {0}
    have hCont_Snz : ContinuousOn ψ_cone S_nz := by
      have hCont_inv_r : ContinuousOn (fun z : R3 => (r_inf z)⁻¹) S_nz :=
        hCont_rinf.continuousOn.inv₀ (fun z hz => ne_of_gt (hrinf_pos_of_ne hz.2))
      have hCont_q : ContinuousOn (fun z : R3 => (r_inf z)⁻¹ • z) S_nz :=
        hCont_inv_r.smul continuousOn_id
      have hCont_φq : ContinuousOn (fun z : R3 => φ_bdry ((r_inf z)⁻¹ • z)) S_nz :=
        hCont_φ.comp hCont_q (fun z hz => hq_bdry hz.2)
      have hCont_raw : ContinuousOn
          (fun z : R3 => (1 - r_inf z) • u_star + (r_inf z) • φ_bdry ((r_inf z)⁻¹ • z)) S_nz :=
        ((continuousOn_const.sub hCont_rinf.continuousOn).smul continuousOn_const).add
          (hCont_rinf.continuousOn.smul hCont_φq)
      refine hCont_raw.congr (fun z hz => ?_)
      dsimp only [ψ_cone]
      exact if_neg hz.2
    have hCont_ψ : ContinuousOn ψ_cone (closedCube3 1) := by
      intro z₀ hz₀
      by_cases hz₀_zero : z₀ = 0
      · subst hz₀_zero
        exact hContAt0.continuousWithinAt
      · have hz₀_Snz : z₀ ∈ S_nz := ⟨hz₀, hz₀_zero⟩
        have hMem : S_nz ∈ nhdsWithin z₀ (closedCube3 1) :=
          inter_mem_nhdsWithin (closedCube3 1) (isOpen_compl_singleton.mem_nhds hz₀_zero)
        exact (hCont_Snz.continuousWithinAt hz₀_Snz).mono_of_mem_nhdsWithin hMem
    have hCont_g : ContinuousOn g_top (closedCube3 1) :=
      hCont_ht.comp_continuousOn hCont_ψ
    have hBdry_g : ∀ u ∈ plCubeBdry 1, g_top u = b_collar p u := by
      intro u hu
      have hru : r_inf u = 1 := (hrinf_bdry1 u).mp hu
      have hu_ne : u ≠ 0 := by intro h0; subst h0; simp [r_inf] at hru
      dsimp only [g_top, ψ_cone]
      rw [if_neg hu_ne, hru]
      simp only [sub_self, zero_smul, inv_one, one_smul, zero_add]
      exact (hφ_props u hu).2
    have hAvoid_g : ∀ z ∈ closedCube3 1, g_top z ≠ p₀ := by
      intro z hz hEq
      apply hp₀_out
      rw [← hEq]
      refine ⟨ψ_cone z, ?_, rfl⟩
      by_cases hzz : z = 0
      · dsimp only [ψ_cone]; rw [if_pos hzz]; exact (hEncl_props p.1 p.2).2.1
      · dsimp only [ψ_cone]; rw [if_neg hzz]
        exact (hEncl_props p.1 p.2).2.2.1 _ (hφ_props _ (hq_bdry hzz)).1
          (r_inf z) ⟨hrinf_nonneg z, (hrinf_cube1 z).mp hz⟩
    exact (hB_blk p).2.2.2 p₀ g_top hCont_g hBdry_g hAvoid_g hp₀

  
  have hEncl_x0 : ∀ (p : Idx) {w : R3},
      w ∈ spcBlockEnclDom m c₁ Rm p.1 p.2 → |w 0| ≤ c₁ := by
    intro p w hw
    dsimp only [spcBlockEnclDom] at hw
    split_ifs at hw with hk
    · rcases hw with ⟨u, hu, rfl⟩; rw [hRot_0]; exact hu.1
    · rcases hw with ⟨u, hu, rfl⟩; rw [hRot_0]; exact hu.1

  let U_dom : Set R3 := openCube3 (9 / 8) \ closedCube3 1
  have hUdom_sub_col : U_dom ⊆ closedCube3 (9 / 8) \ openCube3 1 :=
    fun _ ⟨hop, hncl⟩ => ⟨fun i => le_of_lt (hop i),
      fun hop1 => hncl (fun i => le_of_lt (hop1 i))⟩

  have hDisj_Uext_B : ∀ p : Idx, Disjoint (b_collar p '' U_dom) (B_blk p) := by
    intro p
    let U_ext : Set R3 := b_collar p '' U_dom
    have hPre_Uext : IsPreconnected U_ext :=
      hPreconn_extDom.image (b_collar p) ((hPA_bcol p).1.mono hUdom_sub_col)
    have hOpen_intB : IsOpen (interior (B_blk p)) := isOpen_interior
    have hOpen_complB : IsOpen (B_blk p)ᶜ := (hB_blk p).1.isClosed.isOpen_compl
    have hDisj_Bparts : Disjoint (interior (B_blk p)) (B_blk p)ᶜ :=
      Set.disjoint_left.mpr (fun _ hy hc => hc (interior_subset hy))
    have hSub_union : U_ext ⊆ interior (B_blk p) ∪ (B_blk p)ᶜ := by
      rintro _ ⟨u, hu_dom, rfl⟩
      by_cases hmem : b_collar p u ∈ B_blk p
      · left
        by_contra hnint
        have hbd : b_collar p u ∈ B_blk p \ interior (B_blk p) := ⟨hmem, hnint⟩
        rw [(hB_blk p).2.1] at hbd
        rcases hbd with ⟨u', hu'_bdry, hEq⟩
        have hu_eq : u = u' := hInj_bcol_col p (hUdom_sub_col hu_dom) (hBdry1_sub_col hu'_bdry) hEq.symm
        exact hu_dom.2 (hu_eq ▸ hu'_bdry.1)
      · exact Or.inr hmem
    let u_top : R3 := BraidClosure.mkR3 (17 / 16) 0 0
    have hu_top_dom : u_top ∈ U_dom := by
      refine ⟨fun i => ?_, fun hcl => ?_⟩
      · fin_cases i <;> simp [u_top, BraidClosure.mkR3] <;> norm_num
      · have h0 := hcl 0; simp [u_top, BraidClosure.mkR3] at h0; linarith
    have hy_top_notB : b_collar p u_top ∉ B_blk p := by
      intro hmem
      have hgt : c₁ < |(Phi p u_top) 0| := (hEncl_props p.1 p.2).2.2.2.1
      have hx_ext : Phi p u_top ∈ spcExtCollarDom m c₁ δ_x Rm :=
        (hCharts p.1 p.2).2.2.2.2.2.2.1 u_top (hUdom_sub_col hu_top_dom)
      have hb_eq : b_collar p u_top = h_tilde (Phi p u_top) :=
        hBext_ht (Phi p u_top) hx_ext (le_of_lt hgt)
      rcases hB_sub_encl p hmem with ⟨w, hw_encl, hEq⟩
      rw [hb_eq] at hEq
      have hw_eq : Phi p u_top = w := by
        calc Phi p u_top = h_tilde_inv (h_tilde (Phi p u_top)) := (hLeft_ht _).symm
          _ = h_tilde_inv (h_tilde w) := by rw [hEq]
          _ = w := hLeft_ht w
      linarith [hEncl_x0 p (hw_eq ▸ hw_encl)]
    have hMeet_compl : (U_ext ∩ (B_blk p)ᶜ).Nonempty :=
      ⟨b_collar p u_top, ⟨u_top, hu_top_dom, rfl⟩, hy_top_notB⟩
    have hSub_compl : U_ext ⊆ (B_blk p)ᶜ :=
      hPre_Uext.subset_right_of_subset_union hOpen_intB hOpen_complB
        hDisj_Bparts hSub_union hMeet_compl
    exact Set.disjoint_left.mpr (fun _ hy => hSub_compl hy)

  
  have hBdry_Wrem_idx : W_rem \ interior W_rem = ⋃ p : Idx, S_blk p := by
    dsimp only [W_rem, W_m, Rm, c₁, U_all, D_nar_all]
    rw [hBdry_Wrem, hPostBdry_eq]
    ext y
    simp only [Set.mem_image, Set.mem_iUnion, hS_eq_Pbdry]
    constructor
    · rintro ⟨x, ⟨s, k, hx⟩, rfl⟩
      exact ⟨(s, k), x, hx, rfl⟩
    · rintro ⟨⟨s, k⟩, x, hx, rfl⟩
      exact ⟨x, ⟨s, k, hx⟩, rfl⟩

  have hConn_S : ∀ p : Idx, IsPreconnected (S_blk p) :=
    fun p => hPreconn_bdry1.image (b_collar p) ((hPA_bcol p).1.mono hBdry1_sub_col)

  have hDisj_S : ∀ p₁ p₂ : Idx, p₁ ≠ p₂ → Disjoint (S_blk p₁) (S_blk p₂) := by
    intro p₁ p₂ hne
    rw [hS_eq_Pbdry p₁, hS_eq_Pbdry p₂, Set.disjoint_left]
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
    rcases hx₁ with ⟨u₁, hu₁, rfl⟩
    rcases hx₂ with ⟨u₂, hu₂, rfl⟩
    have hx_eq : Phi p₁ u₁ = Phi p₂ u₂ :=
      hInj_Bext ((hCharts p₁.1 p₁.2).2.2.2.2.2.2.1 u₁ (hBdry1_sub_col hu₁))
        ((hCharts p₂.1 p₂.2).2.2.2.2.2.2.1 u₂ (hBdry1_sub_col hu₂)) hEq.symm
    exact Set.disjoint_left.mp (hDisj_P p₁.1 p₂.1 p₁.2 p₂.2 hne)
      ⟨u₁, hu₁.1, rfl⟩ ⟨u₂, hu₂.1, hx_eq.symm⟩

  have hSep_wit : ∀ p₁ p₂ : Idx, p₁ ≠ p₂ → ∃ q ∈ S_blk p₂, q ∉ B_blk p₁ := by
    intro p₁ p₂ hne
    refine ⟨b_collar p₂ u_cap, ⟨u_cap, hu_cap_bdry, rfl⟩, fun hmem => ?_⟩
    have hx_ext : Phi p₂ u_cap ∈ spcExtCollarDom m c₁ δ_x Rm :=
      (hCharts p₂.1 p₂.2).2.2.2.2.2.2.1 u_cap (hBdry1_sub_col hu_cap_bdry)
    have hx0_eq : |(Phi p₂ u_cap) 0| = c₁ := (hEncl_props p₂.1 p₂.2).2.2.2.2.1
    have hb_eq : b_collar p₂ u_cap = h_tilde (Phi p₂ u_cap) :=
      hBext_ht (Phi p₂ u_cap) hx_ext (le_of_eq hx0_eq.symm)
    rcases hB_sub_encl p₁ hmem with ⟨w, hw_encl, hEq⟩
    rw [hb_eq] at hEq
    have hw_eq : Phi p₂ u_cap = w := by
      calc Phi p₂ u_cap = h_tilde_inv (h_tilde (Phi p₂ u_cap)) := (hLeft_ht _).symm
        _ = h_tilde_inv (h_tilde w) := by rw [hEq]
        _ = w := hLeft_ht w
    rw [← hw_eq] at hw_encl
    exact (hEncl_props p₁.1 p₁.2).2.2.2.2.2.2.1 p₂.1 p₂.2 hne hw_encl

  have hLoc_chart : ∀ (p : Idx), ∀ z ∈ S_blk p,
      ∃ V O_in : Set R3,
        IsOpen V ∧ z ∈ V ∧ IsOpen O_in ∧ O_in ⊆ V ∧
        O_in.Nonempty ∧ IsPreconnected O_in ∧ Disjoint O_in (S_blk p) ∧
        Disjoint (V \ W_rem) (B_blk p) ∧ V ∩ W_rem ⊆ S_blk p ∪ O_in := by
    rintro p _ ⟨u_star, hu_bdry, rfl⟩
    let x_star : R3 := Phi p u_star
    have hx_post : x_star ∈ (spcShellOuterBdry c₁ Rm \ U_all) ∪ (D_nar_all \ U_all) := by
      rw [hPostBdry_eq]
      exact Set.mem_iUnion.mpr ⟨p.1, Set.mem_iUnion.mpr ⟨p.2, ⟨u_star, hu_bdry, rfl⟩⟩⟩
    obtain ⟨r, K_loc, F_loc, hr_pos, hComp_Kloc, hPA_Floc, hInj_Floc,
        hBall_Kloc, hFloc_eq, hFloc_Wrem⟩ := hLoc_ext x_star hx_post
    have hu_in_98 : u_star ∈ closedCube3 (9 / 8) :=
      fun i => le_trans (hu_bdry.1 i) (by norm_num)
    obtain ⟨δ₁, hδ₁_pos, hCont_δ₁⟩ :=
      Metric.continuousOn_iff.mp (hCharts p.1 p.2).1.1 u_star hu_in_98 r hr_pos
    let δ : ℝ := min (1 / 16) (δ₁ / 4)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ_le16 : δ ≤ 1 / 16 := min_le_left _ _
    have hδ_le4 : δ ≤ δ₁ / 4 := min_le_right _ _
    let a_q : R3 := WithLp.toLp 2 (fun i : Fin 3 => u_star i - δ)
    let b_q : R3 := WithLp.toLp 2 (fun i : Fin 3 => u_star i + δ)
    let Q_δ : Set R3 := openBox3 a_q b_q
    have hOpen_Q : IsOpen Q_δ := hOpenBox a_q b_q
    have hu_in_Q : u_star ∈ Q_δ := by
      intro i
      change u_star i - δ < u_star i ∧ u_star i < u_star i + δ
      exact ⟨by linarith, by linarith⟩
    have hQ_sub_open98 : Q_δ ⊆ openCube3 (9 / 8) := by
      intro u hu i
      have hi : u_star i - δ < u i ∧ u i < u_star i + δ := hu i
      have hst := abs_le.mp (hu_bdry.1 i)
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hOpen98_sub_int : openCube3 (9 / 8) ⊆ interior (closedCube3 (9 / 8)) :=
      interior_maximal (fun u hu i => le_of_lt (hu i)) (hOpenCube (9 / 8))
    have hQ_sub_int98 : Q_δ ⊆ interior (closedCube3 (9 / 8)) :=
      Set.Subset.trans hQ_sub_open98 hOpen98_sub_int
    have hPhiQ_ball : Phi p '' Q_δ ⊆ Metric.ball x_star r := by
      rintro _ ⟨u, hu, rfl⟩
      have hu98 : u ∈ closedCube3 (9 / 8) := interior_subset (hQ_sub_int98 hu)
      have hdist : dist u u_star < δ₁ := by
        rw [dist_eq_norm]
        have hle : ‖u - u_star‖ ≤ 2 * δ := by
          refine hNorm_le_two_sup (u - u_star) δ (le_of_lt hδ_pos) (fun i => ?_)
          have hi : u_star i - δ < u i ∧ u i < u_star i + δ := hu i
          change |u i - u_star i| ≤ δ
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      exact hCont_δ₁ u hu98 hdist
    let U₁ : Set R3 := Phi p '' Q_δ
    let U₂ : Set R3 := Phi p '' (Q_δ ∩ openCube3 1)
    have hOpen_U₁ : IsOpen U₁ :=
      _hTK.2.2.1 (closedCube3 (9 / 8)) Q_δ (Phi p)
        (hCompactCube (9 / 8) (by norm_num)) (hCharts p.1 p.2).1 (hInj_Phi p)
        hOpen_Q hQ_sub_int98
    have hOpen_U₂ : IsOpen U₂ :=
      _hTK.2.2.1 (closedCube3 (9 / 8)) (Q_δ ∩ openCube3 1) (Phi p)
        (hCompactCube (9 / 8) (by norm_num)) (hCharts p.1 p.2).1 (hInj_Phi p)
        (hOpen_Q.inter (hOpenCube 1)) (Set.Subset.trans Set.inter_subset_left hQ_sub_int98)
    have hU₁_sub_intK : U₁ ⊆ interior K_loc := Set.Subset.trans hPhiQ_ball hBall_Kloc
    have hU₂_sub_intK : U₂ ⊆ interior K_loc :=
      Set.Subset.trans (Set.image_mono Set.inter_subset_left) hU₁_sub_intK
    let V : Set R3 := F_loc '' U₁
    let O_in : Set R3 := F_loc '' U₂
    have hOpen_V : IsOpen V :=
      _hTK.2.2.1 K_loc U₁ F_loc hComp_Kloc hPA_Floc hInj_Floc hOpen_U₁ hU₁_sub_intK
    have hOpen_Oin : IsOpen O_in :=
      _hTK.2.2.1 K_loc U₂ F_loc hComp_Kloc hPA_Floc hInj_Floc hOpen_U₂ hU₂_sub_intK
    have hz_in_V : b_collar p u_star ∈ V := by
      have hx_U₁ : x_star ∈ U₁ := ⟨u_star, hu_in_Q, rfl⟩
      have hx_ext : x_star ∈ spcExtCollarDom m c₁ δ_x Rm :=
        (hCharts p.1 p.2).2.2.2.2.2.2.1 u_star (hBdry1_sub_col hu_bdry)
      have hEq : F_loc x_star = b_collar p u_star :=
        hFloc_eq x_star ⟨Metric.mem_ball_self hr_pos, hx_ext⟩
      exact ⟨x_star, hx_U₁, hEq⟩
    have hOin_sub_V : O_in ⊆ V :=
      Set.image_mono (Set.image_mono Set.inter_subset_left)
    let u_in : R3 := (1 - δ / 2) • u_star
    have hu_in_mem : u_in ∈ Q_δ ∩ openCube3 1 := by
      have h1d_pos : 0 < 1 - δ / 2 := by linarith
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have hdiff : u_in i - u_star i = -(δ / 2) * u_star i := by
          change (1 - δ / 2) * u_star i - u_star i = -(δ / 2) * u_star i; ring
        have hbd : |u_in i - u_star i| ≤ δ / 2 := by
          rw [hdiff, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < δ / 2)]
          nlinarith [hu_bdry.1 i]
        rcases abs_le.mp hbd with ⟨hlo, hhi⟩
        change u_star i - δ < u_in i ∧ u_in i < u_star i + δ
        exact ⟨by linarith, by linarith⟩
      · change |(1 - δ / 2) * u_star i| < 1
        rw [abs_mul, abs_of_pos h1d_pos]
        nlinarith [hu_bdry.1 i, abs_nonneg (u_star i)]
    have hOin_ne : O_in.Nonempty := ⟨F_loc (Phi p u_in), ⟨Phi p u_in, ⟨u_in, hu_in_mem, rfl⟩, rfl⟩⟩
    have hConv_Qcap : Convex ℝ (Q_δ ∩ openCube3 1) := by
      refine (hConvOpenBox a_q b_q).inter ?_
      have hEq1 : openCube3 1 = openBox3 (WithLp.toLp 2 (fun _ : Fin 3 => (-1 : ℝ)))
          (WithLp.toLp 2 (fun _ : Fin 3 => (1 : ℝ))) := by
        ext w; simp only [openCube3, openBox3, Set.mem_setOf_eq]
        exact ⟨fun hw i => abs_lt.mp (hw i), fun hw i => abs_lt.mpr (hw i)⟩
      rw [hEq1]
      exact hConvOpenBox _ _
    have hPre_Oin : IsPreconnected O_in := by
      have hPre_U₂ : IsPreconnected U₂ :=
        hConv_Qcap.isPreconnected.image (Phi p)
          ((hCharts p.1 p.2).1.1.mono (Set.Subset.trans Set.inter_subset_left
            (Set.Subset.trans hQ_sub_int98 interior_subset)))
      exact hPre_U₂.image F_loc (hPA_Floc.1.mono (Set.Subset.trans hU₂_sub_intK interior_subset))
    have hOin_sub_Wrem : O_in ⊆ W_rem := by
      rintro _ ⟨_, ⟨u, ⟨huQ, hu1⟩, rfl⟩, rfl⟩
      have hx_ball : Phi p u ∈ Metric.ball x_star r := hPhiQ_ball ⟨u, huQ, rfl⟩
      have hx_Dm : Phi p u ∈ D_m \ U_all := by
        rw [hDm_diff_eq]
        exact Set.mem_iUnion.mpr ⟨p.1, Set.mem_iUnion.mpr
          ⟨p.2, ⟨u, fun i => le_of_lt (hu1 i), rfl⟩⟩⟩
      exact (hFloc_Wrem (Phi p u) hx_ball).mpr hx_Dm
    have hOin_sub_intWrem : O_in ⊆ interior W_rem :=
      interior_maximal hOin_sub_Wrem hOpen_Oin
    have hDisj_Oin_S : Disjoint O_in (S_blk p) := by
      rw [Set.disjoint_left]
      intro y hy_in hy_S
      have hy_int : y ∈ interior W_rem := hOin_sub_intWrem hy_in
      have hy_bdry : y ∈ W_rem \ interior W_rem := by
        rw [hBdry_Wrem_idx]; exact Set.mem_iUnion.mpr ⟨p, hy_S⟩
      exact hy_bdry.2 hy_int
    have hDisj_VW_B : Disjoint (V \ W_rem) (B_blk p) := by
      rw [Set.disjoint_left]
      rintro _ ⟨⟨_, ⟨u, huQ, rfl⟩, rfl⟩, hnotW⟩ hmemB
      have hx_ball : Phi p u ∈ Metric.ball x_star r := hPhiQ_ball ⟨u, huQ, rfl⟩
      have hx_notDm : Phi p u ∉ D_m \ U_all :=
        fun hDm => hnotW ((hFloc_Wrem (Phi p u) hx_ball).mpr hDm)
      have hu_not_cl1 : u ∉ closedCube3 1 := by
        intro hu1
        apply hx_notDm
        rw [hDm_diff_eq]
        exact Set.mem_iUnion.mpr ⟨p.1, Set.mem_iUnion.mpr ⟨p.2, ⟨u, hu1, rfl⟩⟩⟩
      have hu_dom : u ∈ U_dom := ⟨hQ_sub_open98 huQ, hu_not_cl1⟩
      have hx_ext : Phi p u ∈ spcExtCollarDom m c₁ δ_x Rm :=
        (hCharts p.1 p.2).2.2.2.2.2.2.1 u (hUdom_sub_col hu_dom)
      have hEq : F_loc (Phi p u) = b_collar p u := hFloc_eq (Phi p u) ⟨hx_ball, hx_ext⟩
      exact Set.disjoint_left.mp (hDisj_Uext_B p) ⟨u, hu_dom, hEq.symm⟩ hmemB
    have hVW_sub : V ∩ W_rem ⊆ S_blk p ∪ O_in := by
      rintro _ ⟨⟨_, ⟨u, huQ, rfl⟩, rfl⟩, hyW⟩
      have hx_ball : Phi p u ∈ Metric.ball x_star r := hPhiQ_ball ⟨u, huQ, rfl⟩
      have hx_Dm : Phi p u ∈ D_m \ U_all := (hFloc_Wrem (Phi p u) hx_ball).mp hyW
      have hu98 : u ∈ closedCube3 (9 / 8) := interior_subset (hQ_sub_int98 huQ)
      have hu_cl1 : u ∈ closedCube3 1 := by
        by_contra hnot1
        exact (hCharts p.1 p.2).2.2.2.2.2.2.2 u ⟨hu98, hnot1⟩ hx_Dm
      by_cases hu_op1 : u ∈ openCube3 1
      · exact Or.inr ⟨Phi p u, ⟨u, ⟨huQ, hu_op1⟩, rfl⟩, rfl⟩
      · left
        have hu_bd : u ∈ plCubeBdry 1 := ⟨hu_cl1, hu_op1⟩
        have hx_ext : Phi p u ∈ spcExtCollarDom m c₁ δ_x Rm :=
          (hCharts p.1 p.2).2.2.2.2.2.2.1 u (hBdry1_sub_col hu_bd)
        rw [hFloc_eq (Phi p u) ⟨hx_ball, hx_ext⟩]
        exact ⟨u, hu_bd, rfl⟩
    exact ⟨V, O_in, hOpen_V, hz_in_V, hOpen_Oin, hOin_sub_V, hOin_ne, hPre_Oin,
      hDisj_Oin_S, hDisj_VW_B, hVW_sub⟩

  obtain ⟨hB_sub_Wrem, hDisj_B, hUnion_B, hCells_B_ex⟩ :=
    clopen_ball_family_partition_of_polyhedron W_rem cells_rem S_blk B_blk
      hComp_Wrem hPart_Wrem hBdry_Wrem_idx hConn_S hDisj_S
      (fun p => ⟨(hB_blk p).1, (hB_blk p).2.1, (hB_blk p).2.2.1⟩)
      hSep_wit hLoc_chart
  choose cells_B hPart_B using hCells_B_ex

  
  choose G_cube hG_cube using fun p : Idx =>
    _hSchoenflies (B_blk p) (cells_B p) (b_collar p)
      (hB_blk p).1 (hPart_B p) (hPA_bcol p) (hInj_bcol_bdry p) ((hB_blk p).2.1).symm

  let F_blk : Idx → R3 → R3 := fun p x => G_cube p (Phi_inv p x)

  have hPA_Fblk : ∀ p : Idx, IsPiecewiseAffineMapOn (P p.1 p.2) (F_blk p) :=
    fun p => _hTK.1 (P p.1 p.2) (closedCube3 1) (Phi_inv p) (G_cube p)
      (hCharts p.1 p.2).2.2.1 (fun x hx => ((hCharts p.1 p.2).2.2.2.2.2.1 x hx).1)
      (hG_cube p).1

  have hInj_Fblk : ∀ p : Idx, Set.InjOn (F_blk p) (P p.1 p.2) := by
    intro p x₁ hx₁ x₂ hx₂ hEq
    have hu_eq : Phi_inv p x₁ = Phi_inv p x₂ :=
      (hG_cube p).2.1 ((hCharts p.1 p.2).2.2.2.2.2.1 x₁ hx₁).1
        ((hCharts p.1 p.2).2.2.2.2.2.1 x₂ hx₂).1 hEq
    calc x₁ = Phi p (Phi_inv p x₁) := ((hCharts p.1 p.2).2.2.2.2.2.1 x₁ hx₁).2.symm
      _ = Phi p (Phi_inv p x₂) := by rw [hu_eq]
      _ = x₂ := ((hCharts p.1 p.2).2.2.2.2.2.1 x₂ hx₂).2

  have hImg_Fblk : ∀ p : Idx, F_blk p '' P p.1 p.2 = B_blk p := by
    intro p
    have hCompEq : F_blk p '' P p.1 p.2 = G_cube p '' closedCube3 1 := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨Phi_inv p x, ((hCharts p.1 p.2).2.2.2.2.2.1 x hx).1, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        have hu98 : u ∈ closedCube3 (9 / 8) := fun i => le_trans (hu i) (by norm_num)
        refine ⟨Phi p u, ⟨u, hu, rfl⟩, ?_⟩
        dsimp only [F_blk, Phi, Phi_inv, c₁, δ_x, Rm]
        rw [(hCharts p.1 p.2).2.2.2.2.1 u hu98]
    rw [hCompEq, (hG_cube p).2.2.1]

  have hBdry_Fblk : ∀ p : Idx, ∀ x ∈ P_bdry p.1 p.2, F_blk p x = B_ext x := by
    rintro p _ ⟨u, hu, rfl⟩
    have hu98 : u ∈ closedCube3 (9 / 8) := fun i => le_trans (hu.1 i) (by norm_num)
    dsimp only [F_blk, Phi, Phi_inv, c₁, δ_x, Rm]
    rw [(hCharts p.1 p.2).2.2.2.2.1 u hu98, (hG_cube p).2.2.2 u hu]

  
  let F_m : R3 → R3 := fun x =>
    if h1 : ∃ p : Idx, x ∈ P p.1 p.2 then
      let p := Classical.choose h1
      F_blk p x
    else if h2 : ∃ q : Idx, x ∈ spcNarSlabDom c₁ Rm q.1 q.2 then
      let q := Classical.choose h2
      G_slab q.1 q.2 x
    else
      0

  have hFm_on_P : ∀ p : Idx, Set.EqOn F_m (F_blk p) (P p.1 p.2) := by
    intro p x hx
    have h1 : ∃ p' : Idx, x ∈ P p'.1 p'.2 := ⟨p, hx⟩
    dsimp only [F_m]
    rw [dif_pos h1]
    let p' := Classical.choose h1
    have hx' : x ∈ P p'.1 p'.2 := Classical.choose_spec h1
    have hp_eq : p' = p := by
      by_contra hne
      exact Set.disjoint_left.mp (hDisj_P p'.1 p.1 p'.2 p.2 hne) hx' hx
    change F_blk p' x = F_blk p x
    rw [hp_eq]

  have hFm_on_Nar : ∀ q : Idx, Set.EqOn F_m (G_slab q.1 q.2) (spcNarSlabDom c₁ Rm q.1 q.2) := by
    intro q x hx
    by_cases h1 : ∃ p : Idx, x ∈ P p.1 p.2
    · let p := Classical.choose h1
      have hxp : x ∈ P p.1 p.2 := Classical.choose_spec h1
      rw [hFm_on_P p hxp]
      have hx_bd : x ∈ P_bdry p.1 p.2 := (hDisj_PNar p.1 p.2 q.1 q.2).2 ⟨hxp, hx⟩
      rw [hBdry_Fblk p x hx_bd, hBext_slab q.1 q.2 x hx]
    · have h2 : ∃ q' : Idx, x ∈ spcNarSlabDom c₁ Rm q'.1 q'.2 := ⟨q, hx⟩
      dsimp only [F_m]
      rw [dif_neg h1, dif_pos h2]
      let q' := Classical.choose h2
      have hx' : x ∈ spcNarSlabDom c₁ Rm q'.1 q'.2 := Classical.choose_spec h2
      have hq_eq : q' = q := by
        by_contra hne
        exact Set.disjoint_left.mp (hDisj_Nar q'.1 q.1 q'.2 q.2 hne) hx' hx
      change G_slab q'.1 q'.2 x = G_slab q.1 q.2 x
      rw [hq_eq]

  
  have hPA_empty : IsPiecewiseAffineMapOn (∅ : Set R3) F_m := by
    refine ⟨continuousOn_empty F_m, [], ⟨?_, ?_, ?_⟩, ?_⟩
    · intro _ h; exact False.elim (List.not_mem_nil h)
    · intro i; exact Fin.elim0 i
    · ext x; simp
    · intro _ h; exact False.elim (List.not_mem_nil h)

  have hPasteDisjList : ∀ (A : Idx → Set R3) (L : List Idx),
      L.Nodup →
      (∀ p ∈ L, IsClosed (A p)) →
      (∀ p ∈ L, ∀ q ∈ L, p ≠ q → Disjoint (A p) (A q)) →
      (∀ p ∈ L, IsPiecewiseAffineMapOn (A p) F_m) →
      IsClosed (⋃ p ∈ L, A p) ∧ IsPiecewiseAffineMapOn (⋃ p ∈ L, A p) F_m := by
    intro A L
    induction L with
    | nil =>
      intro _ _ _ _
      have hEq : (⋃ p ∈ ([] : List Idx), A p) = ∅ := by ext x; simp
      rw [hEq]
      exact ⟨isClosed_empty, hPA_empty⟩
    | cons p₀ rest ih =>
      intro hNodup hCl hDisj hPA
      obtain ⟨hp₀_not_mem, hNodup_rest⟩ := List.nodup_cons.mp hNodup
      obtain ⟨hCl_rest, hPA_rest⟩ := ih hNodup_rest
        (fun p hp => hCl p (List.mem_cons_of_mem _ hp))
        (fun p hp q hq hne => hDisj p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq) hne)
        (fun p hp => hPA p (List.mem_cons_of_mem _ hp))
      have hCl₀ : IsClosed (A p₀) := hCl p₀ List.mem_cons_self
      have hPA₀ : IsPiecewiseAffineMapOn (A p₀) F_m := hPA p₀ List.mem_cons_self
      have hDisj₀ : Disjoint (A p₀) (⋃ p ∈ rest, A p) := by
        rw [Set.disjoint_left]
        intro x hx₀ hx_rest
        simp only [Set.mem_iUnion] at hx_rest
        rcases hx_rest with ⟨q, hq_mem, hxq⟩
        have hne : p₀ ≠ q := fun heq => hp₀_not_mem (heq ▸ hq_mem)
        exact Set.disjoint_left.mp
          (hDisj p₀ List.mem_cons_self q (List.mem_cons_of_mem _ hq_mem) hne) hx₀ hxq
      have hEq : (⋃ p ∈ p₀ :: rest, A p) = A p₀ ∪ (⋃ p ∈ rest, A p) := by ext x; simp
      rw [hEq]
      exact ⟨hCl₀.union hCl_rest,
        _hTK.2.1 (A p₀) (⋃ p ∈ rest, A p) F_m F_m F_m hCl₀ hCl_rest
          (hDisj₀.mono interior_subset interior_subset) hPA₀ hPA_rest
          (Set.eqOn_refl F_m _) (Set.eqOn_refl F_m _)⟩

  have hPasteDisjIdx : ∀ (A : Idx → Set R3),
      (∀ p : Idx, IsClosed (A p)) →
      (∀ p q : Idx, p ≠ q → Disjoint (A p) (A q)) →
      (∀ p : Idx, IsPiecewiseAffineMapOn (A p) F_m) →
      IsClosed (⋃ p : Idx, A p) ∧
      IsPiecewiseAffineMapOn (⋃ p : Idx, A p) F_m ∧
      interior (⋃ p : Idx, A p) ⊆ ⋃ p : Idx, interior (A p) := by
    intro A hCl hDisj hPA
    let L_all : List Idx := (Finset.univ : Finset Idx).toList
    have hEqL : (⋃ p ∈ L_all, A p) = ⋃ p : Idx, A p := by
      ext x
      simp [L_all]
    obtain ⟨hClU, hPAU⟩ := hPasteDisjList A L_all (Finset.nodup_toList _)
      (fun p _ => hCl p) (fun p _ q _ hne => hDisj p q hne) (fun p _ => hPA p)
    rw [hEqL] at hClU hPAU
    refine ⟨hClU, hPAU, ?_⟩
    intro x hx_int
    rcases Set.mem_iUnion.mp (interior_subset hx_int) with ⟨p₀, hxp₀⟩
    let S_other : Set Idx := {q : Idx | q ≠ p₀}
    let C_other : Set R3 := ⋃ q ∈ S_other, A q
    have hCl_other : IsClosed C_other :=
      (Set.toFinite S_other).isClosed_biUnion (fun q _ => hCl q)
    have hx_not_other : x ∉ C_other := by
      intro hmem
      simp only [C_other, Set.mem_iUnion] at hmem
      rcases hmem with ⟨q, hq_ne, hxq⟩
      exact Set.disjoint_left.mp (hDisj p₀ q (Ne.symm hq_ne)) hxp₀ hxq
    let O : Set R3 := interior (⋃ p : Idx, A p) ∩ C_otherᶜ
    have hOpen_O : IsOpen O := isOpen_interior.inter hCl_other.isOpen_compl
    have hx_O : x ∈ O := ⟨hx_int, hx_not_other⟩
    have hO_sub : O ⊆ A p₀ := by
      rintro y ⟨hy_int, hy_not⟩
      rcases Set.mem_iUnion.mp (interior_subset hy_int) with ⟨q, hyq⟩
      by_cases hqp : q = p₀
      · rwa [← hqp]
      · exfalso; exact hy_not (Set.mem_biUnion hqp hyq)
    exact Set.mem_iUnion.mpr ⟨p₀, interior_maximal hO_sub hOpen_O hx_O⟩

  have hPA_congr : ∀ {X : Set R3} {f g : R3 → R3},
      Set.EqOn g f X → IsPiecewiseAffineMapOn X f → IsPiecewiseAffineMapOn X g := by
    intro X f g hEq ⟨hCont, cells, hPart, hAff⟩
    refine ⟨hCont.congr hEq, cells, hPart, fun H hH => ?_⟩
    obtain ⟨A_H, hA⟩ := hAff H hH
    refine ⟨A_H, (hEq.mono ?_).trans hA⟩
    intro x hx; rw [hPart.2.2]; exact ⟨H, hH, hx⟩

  obtain ⟨hCl_NarAll, hPA_NarAll, hInt_NarAll⟩ :=
    hPasteDisjIdx (fun q => spcNarSlabDom c₁ Rm q.1 q.2)
      (fun q => (hComp_Nar q.1 q.2).isClosed)
      (fun q₁ q₂ hne => hDisj_Nar q₁.1 q₂.1 q₁.2 q₂.2 hne)
      (fun q => hPA_congr (hFm_on_Nar q) (hSlab_nar_encl q.1 q.2).1)

  obtain ⟨hCl_PAll, hPA_PAll, hInt_PAll⟩ :=
    hPasteDisjIdx (fun p => P p.1 p.2)
      (fun p => (hCharts p.1 p.2).2.2.2.1)
      (fun p₁ p₂ hne => hDisj_P p₁.1 p₂.1 p₁.2 p₂.2 hne)
      (fun p => hPA_congr (hFm_on_P p) (hPA_Fblk p))

  have hDm_idx_eq : D_m = (⋃ q : Idx, spcNarSlabDom c₁ Rm q.1 q.2) ∪ (⋃ p : Idx, P p.1 p.2) := by
    dsimp only [D_m, P, c₁, δ_x, Rm]
    rw [hDm_union_eq]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    exact ⟨fun h => h.imp (fun ⟨s, j, hx⟩ => ⟨(s, j), hx⟩) (fun ⟨s, k, hx⟩ => ⟨(s, k), hx⟩),
      fun h => h.imp (fun ⟨⟨s, j⟩, hx⟩ => ⟨s, j, hx⟩) (fun ⟨⟨s, k⟩, hx⟩ => ⟨s, k, hx⟩)⟩

  have hDisj_Int_Nar_P :
      Disjoint (interior (⋃ q : Idx, spcNarSlabDom c₁ Rm q.1 q.2))
               (interior (⋃ p : Idx, P p.1 p.2)) := by
    refine Disjoint.mono hInt_NarAll hInt_PAll ?_
    rw [Set.disjoint_left]
    intro x hx_nar hx_p
    rcases Set.mem_iUnion.mp hx_nar with ⟨q, hxq⟩
    rcases Set.mem_iUnion.mp hx_p with ⟨p, hxp⟩
    exact Set.disjoint_left.mp (hDisj_PNar p.1 p.2 q.1 q.2).1 hxp hxq

  have hPA_Fm : IsPiecewiseAffineMapOn D_m F_m := by
    rw [hDm_idx_eq]
    exact _hTK.2.1 _ _ F_m F_m F_m hCl_NarAll hCl_PAll hDisj_Int_Nar_P
      hPA_NarAll hPA_PAll (Set.eqOn_refl F_m _) (Set.eqOn_refl F_m _)

  have hComp_P : ∀ p : Idx, IsCompact (P p.1 p.2) := by
    intro p
    refine (hCompactCube 1 (by norm_num)).image_of_continuousOn ?_
    exact (hCharts p.1 p.2).1.1.mono (fun u hu i => le_trans (hu i) (by norm_num))

  have hComp_Dm : IsCompact D_m := by
    rw [hDm_idx_eq]
    exact (isCompact_iUnion (fun q : Idx => hComp_Nar q.1 q.2)).union
      (isCompact_iUnion (fun p : Idx => hComp_P p))

  
  have hCrossInj : ∀ (p q : Idx) {x₁ x₂ : R3},
      x₁ ∈ P p.1 p.2 → x₂ ∈ spcNarSlabDom c₁ Rm q.1 q.2 → F_m x₁ = F_m x₂ → x₁ = x₂ := by
    intro p q x₁ x₂ hx₁ hx₂ hEq
    have hy_P : F_m x₁ = F_blk p x₁ := hFm_on_P p hx₁
    have hy_B : F_blk p x₁ ∈ B_blk p := by
      rw [← hImg_Fblk p]; exact ⟨x₁, hx₁, rfl⟩
    have hy_Wrem : F_m x₂ ∈ W_rem := by
      rw [← hEq, hy_P]; exact hB_sub_Wrem p hy_B
    have hFm_x2_Bext : F_m x₂ = B_ext x₂ := by
      rw [hFm_on_Nar q hx₂, hBext_slab q.1 q.2 x₂ hx₂]
    have hx₂_Dm_diff : x₂ ∈ D_m \ U_all :=
      (hBext_Wrem x₂ (hNarSubExt q.1 q.2 hx₂)).mp (hFm_x2_Bext ▸ hy_Wrem)
    rw [hDm_diff_eq] at hx₂_Dm_diff
    rcases Set.mem_iUnion.mp hx₂_Dm_diff with ⟨s₂, hx₂_s⟩
    rcases Set.mem_iUnion.mp hx₂_s with ⟨k₂, hx₂_P2⟩
    let p₂ : Idx := (s₂, k₂)
    have hy_P2 : F_m x₂ = F_blk p₂ x₂ := hFm_on_P p₂ hx₂_P2
    have hy_B2 : F_blk p₂ x₂ ∈ B_blk p₂ := by
      rw [← hImg_Fblk p₂]; exact ⟨x₂, hx₂_P2, rfl⟩
    have hp_eq : p = p₂ := by
      by_contra hne
      apply Set.disjoint_left.mp (hDisj_B p p₂ hne) hy_B
      rw [← hy_P, hEq, hy_P2]
      exact hy_B2
    rw [hp_eq] at hx₁ hy_P
    exact hInj_Fblk p₂ hx₁ hx₂_P2 (by rw [← hy_P, hEq, hy_P2])

  have hInj_Fm : Set.InjOn F_m D_m := by
    intro x₁ hx₁ x₂ hx₂ hEq
    rw [hDm_idx_eq] at hx₁ hx₂
    rcases hx₁ with hx₁_nar | hx₁_P <;> rcases hx₂ with hx₂_nar | hx₂_P
    · rcases Set.mem_iUnion.mp hx₁_nar with ⟨q₁, hxq₁⟩
      rcases Set.mem_iUnion.mp hx₂_nar with ⟨q₂, hxq₂⟩
      have hB1 : F_m x₁ = B_ext x₁ := by
        rw [hFm_on_Nar q₁ hxq₁, hBext_slab q₁.1 q₁.2 x₁ hxq₁]
      have hB2 : F_m x₂ = B_ext x₂ := by
        rw [hFm_on_Nar q₂ hxq₂, hBext_slab q₂.1 q₂.2 x₂ hxq₂]
      exact hInj_Bext (hNarSubExt q₁.1 q₁.2 hxq₁) (hNarSubExt q₂.1 q₂.2 hxq₂)
        (by rw [← hB1, hEq, hB2])
    · rcases Set.mem_iUnion.mp hx₁_nar with ⟨q₁, hxq₁⟩
      rcases Set.mem_iUnion.mp hx₂_P with ⟨p₂, hxp₂⟩
      exact (hCrossInj p₂ q₁ hxp₂ hxq₁ hEq.symm).symm
    · rcases Set.mem_iUnion.mp hx₁_P with ⟨p₁, hxp₁⟩
      rcases Set.mem_iUnion.mp hx₂_nar with ⟨q₂, hxq₂⟩
      exact hCrossInj p₁ q₂ hxp₁ hxq₂ hEq
    · rcases Set.mem_iUnion.mp hx₁_P with ⟨p₁, hxp₁⟩
      rcases Set.mem_iUnion.mp hx₂_P with ⟨p₂, hxp₂⟩
      have h1 : F_m x₁ = F_blk p₁ x₁ := hFm_on_P p₁ hxp₁
      have h2 : F_m x₂ = F_blk p₂ x₂ := hFm_on_P p₂ hxp₂
      have hy1 : F_blk p₁ x₁ ∈ B_blk p₁ := by rw [← hImg_Fblk p₁]; exact ⟨x₁, hxp₁, rfl⟩
      have hy2 : F_blk p₂ x₂ ∈ B_blk p₂ := by rw [← hImg_Fblk p₂]; exact ⟨x₂, hxp₂, rfl⟩
      have hp_eq : p₁ = p₂ := by
        by_contra hne
        apply Set.disjoint_left.mp (hDisj_B p₁ p₂ hne) hy1
        rw [← h1, hEq, h2]
        exact hy2
      subst hp_eq
      exact hInj_Fblk p₁ hxp₁ hxp₂ (by rw [← h1, hEq, h2])

  have hImg_Fm : F_m '' D_m = W_m := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [hDm_idx_eq] at hx
      rcases hx with hx_nar | hx_P
      · rcases Set.mem_iUnion.mp hx_nar with ⟨q, hxq⟩
        rw [hFm_on_Nar q hxq]
        exact hSlab_in_Wm q.1 q.2 ⟨x, hxq, rfl⟩
      · rcases Set.mem_iUnion.mp hx_P with ⟨p, hxp⟩
        rw [hFm_on_P p hxp]
        have hy_B : F_blk p x ∈ B_blk p := by rw [← hImg_Fblk p]; exact ⟨x, hxp, rfl⟩
        exact (hB_sub_Wrem p hy_B).1
    · intro y hy
      by_cases hy_open : y ∈ ⋃ (s : Fin 4) (j : Fin (2 * m)),
          G_slab s j '' spcOpenNarSlabDom c₁ Rm s j
      · simp only [Set.mem_iUnion] at hy_open
        rcases hy_open with ⟨s, j, x, hx_op, rfl⟩
        have hx_nar : x ∈ spcNarSlabDom c₁ Rm s j := hOpenSubNar s j hx_op
        have hx_Dm : x ∈ D_m := by
          rw [hDm_idx_eq]; left; exact Set.mem_iUnion.mpr ⟨(s, j), hx_nar⟩
        refine ⟨x, hx_Dm, ?_⟩
        exact hFm_on_Nar (s, j) hx_nar
      · have hy_Wrem : y ∈ W_rem := ⟨hy, hy_open⟩
        rw [← hUnion_B] at hy_Wrem
        rcases Set.mem_iUnion.mp hy_Wrem with ⟨p, hyp⟩
        rw [← hImg_Fblk p] at hyp
        rcases hyp with ⟨x, hxp, rfl⟩
        have hx_Dm : x ∈ D_m := by
          rw [hDm_idx_eq]; right; exact Set.mem_iUnion.mpr ⟨p, hxp⟩
        exact ⟨x, hx_Dm, hFm_on_P p hxp⟩

  
  obtain ⟨F_m_inv, hPA_Fm_inv, hLeft_Fm, hRight_Fm⟩ :=
    hPAInv D_m F_m hComp_Dm hPA_Fm hInj_Fm
  rw [hImg_Fm] at hPA_Fm_inv hRight_Fm

  have hPL_Fm : IsPLHomeoOn D_m W_m F_m F_m_inv := by
    refine ⟨hPA_Fm, hPA_Fm_inv, ?_, ?_, hLeft_Fm, hRight_Fm⟩
    · intro x hx; rw [← hImg_Fm]; exact ⟨x, hx, rfl⟩
    · intro y hy
      rw [← hImg_Fm] at hy
      rcases hy with ⟨x, hx, rfl⟩
      rw [hLeft_Fm x hx]
      exact hx

  
  have hFm_outer : ∀ x ∈ spcShellOuterBdry c₁ Rm,
      x ∈ spcExtCollarDom m c₁ δ_x Rm ∧ F_m x = B_ext x := by
    intro x hx_out
    by_cases hx_nar : ∃ q : Idx, x ∈ spcNarSlabDom c₁ Rm q.1 q.2
    · rcases hx_nar with ⟨q, hxq⟩
      exact ⟨hNarSubExt q.1 q.2 hxq,
        (hFm_on_Nar q hxq).trans (hBext_slab q.1 q.2 x hxq).symm⟩
    · have hx_notU : x ∉ U_all := by
        intro hxU
        simp only [U_all, Set.mem_iUnion] at hxU
        rcases hxU with ⟨s, j, hxo⟩
        exact hx_nar ⟨(s, j), hOpenSubNar s j hxo⟩
      have hx_post : x ∈ (spcShellOuterBdry c₁ Rm \ U_all) ∪ (D_nar_all \ U_all) :=
        Or.inl ⟨hx_out, hx_notU⟩
      rw [hPostBdry_eq] at hx_post
      rcases Set.mem_iUnion.mp hx_post with ⟨s, hxs⟩
      rcases Set.mem_iUnion.mp hxs with ⟨k, hx_bd⟩
      let p : Idx := (s, k)
      have hx_P : x ∈ P p.1 p.2 := by
        rcases hx_bd with ⟨u, hu, rfl⟩; exact ⟨u, hu.1, rfl⟩
      have hx_ext : x ∈ spcExtCollarDom m c₁ δ_x Rm := by
        rcases hx_bd with ⟨u, hu, rfl⟩
        exact (hCharts p.1 p.2).2.2.2.2.2.2.1 u (hBdry1_sub_col hu)
      exact ⟨hx_ext, (hFm_on_P p hx_P).trans (hBdry_Fblk p x hx_bd)⟩

  refine ⟨F_m, F_m_inv, hPL_Fm, ?_, ?_, ?_, ?_⟩
  · intro x hx hx0
    obtain ⟨hx_ext, hEq⟩ := hFm_outer x ⟨hx, Or.inl hx0⟩
    exact hEq.trans (hBext_ht x hx_ext (le_of_eq hx0.symm))
  · intro x hx hxr
    obtain ⟨hx_ext, hEq⟩ := hFm_outer x ⟨hx, Or.inr (Or.inl hxr)⟩
    exact hEq.trans (hBext_αm x hx_ext hx.1 (le_of_eq hxr))
  · intro x hx hxr
    obtain ⟨hx_ext, hEq⟩ := hFm_outer x ⟨hx, Or.inr (Or.inr hxr)⟩
    exact hEq.trans (hBext_αm1 x hx_ext hx.1 (le_of_eq hxr.symm))
  · intro y hy i
    let x : R3 := F_m_inv y
    have hx_Dm : x ∈ D_m := hPL_Fm.2.2.2.1 hy
    have hFx_eq : F_m x = y := hRight_Fm y hy
    rw [hDm_idx_eq] at hx_Dm
    rcases hx_Dm with hx_nar | hx_P
    · rcases Set.mem_iUnion.mp hx_nar with ⟨q, hxq⟩
      have hy_eq : y = G_slab q.1 q.2 x := by rw [← hFx_eq, hFm_on_Nar q hxq]
      have hy_encl : y ∈ h_tilde '' spcSlabEnclDom c₁ Rm q.1 q.2 := by
        rw [hy_eq]
        exact (hSlab_nar_encl q.1 q.2).2 ⟨x, hNarSubWide q.1 q.2 hxq, rfl⟩
      rcases hy_encl with ⟨w, hw, rfl⟩
      change |x i - h_tilde_inv (h_tilde w) i| ≤ 12
      rw [hLeft_ht]
      linarith [hSlab_drift q.1 q.2 x hxq w hw i]
    · rcases Set.mem_iUnion.mp hx_P with ⟨p, hxp⟩
      have hy_B : y ∈ B_blk p := by
        rw [← hFx_eq, hFm_on_P p hxp, ← hImg_Fblk p]
        exact ⟨x, hxp, rfl⟩
      rcases hB_sub_encl p hy_B with ⟨w, hw, rfl⟩
      change |x i - h_tilde_inv (h_tilde w) i| ≤ 12
      rw [hLeft_ht]
      linarith [(hEncl_props p.1 p.2).2.2.2.2.2.2.2.2 x hxp w hw i]


theorem one_handle_core_and_tight_shell_fill (_hLoop : StallingsLoopDiskProp)
    (_hSchoenflies : ∀ (W_ball : Set R3) (cells_B : List PolyCell3) (b_collar : R3 → R3),
      IsCompact W_ball → IsPolyCellPartition W_ball cells_B →
      IsPiecewiseAffineMapOn (closedCube3 (9 / 8) \ openCube3 1) b_collar →
      Set.InjOn b_collar (plCubeBdry 1) →
      b_collar '' plCubeBdry 1 = W_ball \ interior W_ball →
      ∃ G_cube : R3 → R3,
        IsPiecewiseAffineMapOn (closedCube3 1) G_cube ∧
        Set.InjOn G_cube (closedCube3 1) ∧
        G_cube '' closedCube3 1 = W_ball ∧
        (∀ x ∈ plCubeBdry 1, G_cube x = b_collar x))
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h_tilde h_tilde_inv : R3 → R3)
    (hCont_ht : Continuous h_tilde)
    (hOpen_ht : IsOpen (h_tilde '' Set.univ))
    (hCont_inv : ContinuousOn h_tilde_inv (h_tilde '' Set.univ))
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hPA_ht : ∀ N : ℕ, 1 ≤ N →
      IsPiecewiseAffineMapOn
        {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N : ℝ) ∧ |x 2| ≤ (N : ℝ)} h_tilde) :
    (∀ (B₁ : Set R3) (cells_B1 : List PolyCell3) (α₁ α₁_inv : R3 → R3),
      IsOneHandleTightAnnulusCut η h_tilde h_tilde_inv 1 B₁ cells_B1 α₁ α₁_inv →
      ∃ F₀ F₀_inv : R3 → R3,
        IsPLHomeoOn (oneHandleCoreDom (1 - (3 / 4 : ℝ) * η) 4) B₁ F₀ F₀_inv ∧
        (∀ x ∈ oneHandleCoreDom (1 - (3 / 4 : ℝ) * η) 4,
          |x 0| = 1 - (3 / 4 : ℝ) * η → F₀ x = h_tilde x) ∧
        (∀ x ∈ oneHandleCoreDom (1 - (3 / 4 : ℝ) * η) 4,
          max (|x 1|) (|x 2|) = 4 → F₀ x = α₁ x) ∧
        (∀ y ∈ B₁, ∀ i : Fin 3, |F₀_inv y i - h_tilde_inv y i| ≤ 12)) ∧
    (∀ (m : ℕ), 1 ≤ m →
      ∀ (B_m B_m1 : Set R3) (cells_Bm cells_Bm1 : List PolyCell3)
        (α_m α_m_inv α_m1 α_m1_inv : R3 → R3),
        IsOneHandleTightAnnulusCut η h_tilde h_tilde_inv m B_m cells_Bm α_m α_m_inv →
        IsOneHandleTightAnnulusCut η h_tilde h_tilde_inv (m + 1) B_m1 cells_Bm1 α_m1 α_m1_inv →
        let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
        let W_m : Set R3 := B_m1 \ (interior B_m ∪
          h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1|) (|x 2|) < (4 * m : ℝ)})
        IsCompact W_m ∧
        B_m ⊆ B_m1 ∧
        B_m ∪ W_m = B_m1 ∧
        B_m ∩ W_m = α_m '' {x : R3 | |x 0| ≤ c₁ ∧ max (|x 1|) (|x 2|) = (4 * m : ℝ)} ∧
        ∃ F_m F_m_inv : R3 → R3,
          IsPLHomeoOn (oneHandleShellDom c₁ (4 * m : ℝ) (4 * (m + 1) : ℝ)) W_m F_m F_m_inv ∧
          (∀ x ∈ oneHandleShellDom c₁ (4 * m : ℝ) (4 * (m + 1) : ℝ),
            |x 0| = c₁ → F_m x = h_tilde x) ∧
          (∀ x ∈ oneHandleShellDom c₁ (4 * m : ℝ) (4 * (m + 1) : ℝ),
            max (|x 1|) (|x 2|) = (4 * m : ℝ) → F_m x = α_m x) ∧
          (∀ x ∈ oneHandleShellDom c₁ (4 * m : ℝ) (4 * (m + 1) : ℝ),
            max (|x 1|) (|x 2|) = (4 * (m + 1) : ℝ) → F_m x = α_m1 x) ∧
          (∀ y ∈ W_m, ∀ i : Fin 3, |F_m_inv y i - h_tilde_inv y i| ≤ 12)) :=
by
  classical
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2
  let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
  let δ_x : ℝ := η / 16
  have hc₁_def : c₁ = 1 - (3 / 4 : ℝ) * η := rfl
  have hδx_def : δ_x = η / 16 := rfl
  have hc₁_pos : 0 < c₁ := by linarith
  have hc₁_lt : c₁ < 1 := by linarith
  have hδx_pos : 0 < δ_x := by linarith
  have hc₁_sub_pos : 0 < c₁ - δ_x := by linarith
  have hc₁_add_lt : c₁ + δ_x < 1 := by linarith
  have h1mη_le : 1 - η ≤ c₁ - δ_x := by linarith

  obtain ⟨hGPA_aff, hGPA_smul, hGPA_bin, hGPA_vec, hMcShane⟩ :=
    global_pa_lattice_and_mcshane_approx
  have hLat : pcut_GlobalPALatticeSpec := ⟨hGPA_aff, hGPA_smul, hGPA_bin, hGPA_vec⟩
  have hFarkas := farkas_pa_extension_and_collar_inverse
  have hPAOpen : PAOpenAndSubPartitionProp := pa_open_image_and_sub_partition
  have hTK : PAOrientedToolkitProp := pa_oriented_open_map_and_chamber_toolkit
  have hBandConc := cylinder_essential_band_pl_concordance hPAOpen

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl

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
    intro i
    fin_cases i
    · change IsGlobalPA (fun x : R3 => x 0)
      have h := hGPA_aff (BraidClosure.mkR3 1 0 0) 0
      simpa only [hInnerMk, one_mul, zero_mul, add_zero, zero_add] using h
    · change IsGlobalPA (fun x : R3 => x 1)
      have h := hGPA_aff (BraidClosure.mkR3 0 1 0) 0
      simpa only [hInnerMk, one_mul, zero_mul, add_zero, zero_add] using h
    · change IsGlobalPA (fun x : R3 => x 2)
      have h := hGPA_aff (BraidClosure.mkR3 0 0 1) 0
      simpa only [hInnerMk, one_mul, zero_mul, add_zero, zero_add] using h

  have hGPA_neg : ∀ {f : R3 → ℝ}, IsGlobalPA f → IsGlobalPA (fun x => -f x) := by
    intro f hf
    have h := hGPA_smul (-1) f hf
    simpa only [neg_one_mul] using h

  have hGPA_sScalePos : ∀ (L δ : ℝ) {f : R3 → ℝ},
      IsGlobalPA f → IsGlobalPA (fun x => sScalePos L δ (f x)) := by
    intro L δ f hf
    have h1 : IsGlobalPA (fun x => min (L * f x) L) :=
      (hGPA_bin _ _ (hGPA_smul L f hf) (hGPA_const L)).2.2.2
    have h2 : IsGlobalPA (fun x => max 0 (f x - 1)) :=
      (hGPA_bin _ _ (hGPA_const 0) ((hGPA_bin _ _ hf (hGPA_const 1)).2.1)).2.2.1
    exact (hGPA_bin _ _ h1 (hGPA_smul (8 * δ) _ h2)).1

  have hGPA_sScaleCoord : ∀ (L δ : ℝ) {f : R3 → ℝ},
      IsGlobalPA f → IsGlobalPA (fun x => sScaleCoord L δ (f x)) := by
    intro L δ f hf
    have hp : IsGlobalPA (fun x => max 0 (f x)) := (hGPA_bin _ _ (hGPA_const 0) hf).2.2.1
    have hm : IsGlobalPA (fun x => max 0 (-f x)) :=
      (hGPA_bin _ _ (hGPA_const 0) (hGPA_neg hf)).2.2.1
    exact (hGPA_bin _ _ (hGPA_sScalePos L δ hp) (hGPA_sScalePos L δ hm)).2.1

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

  have hSixBoxCollar : ∀ (a₀ b₀ a₁ b₁ : ℝ),
      0 < a₀ → a₀ < b₀ → 0 < a₁ → a₁ < b₁ →
      let S : Set R3 := {x : R3 | |x 0| ≤ b₀ ∧ max (|x 1|) (|x 2|) ≤ b₁ ∧
        (a₀ ≤ |x 0| ∨ a₁ ≤ max (|x 1|) (|x 2|))}
      let B₁ := closedBox3 (BraidClosure.mkR3 a₀ (-b₁) (-b₁)) (BraidClosure.mkR3 b₀ b₁ b₁)
      let B₂ := closedBox3 (BraidClosure.mkR3 (-b₀) (-b₁) (-b₁)) (BraidClosure.mkR3 (-a₀) b₁ b₁)
      let B₃ := closedBox3 (BraidClosure.mkR3 (-a₀) a₁ (-b₁)) (BraidClosure.mkR3 a₀ b₁ b₁)
      let B₄ := closedBox3 (BraidClosure.mkR3 (-a₀) (-b₁) (-b₁)) (BraidClosure.mkR3 a₀ (-a₁) b₁)
      let B₅ := closedBox3 (BraidClosure.mkR3 (-a₀) (-a₁) a₁) (BraidClosure.mkR3 a₀ a₁ b₁)
      let B₆ := closedBox3 (BraidClosure.mkR3 (-a₀) (-a₁) (-b₁)) (BraidClosure.mkR3 a₀ a₁ (-a₁))
      (∃ cells_S : List PolyCell3, IsPolyCellPartition S cells_S) ∧
      (∀ (f : R3 → R3),
        IsPiecewiseAffineMapOn B₁ f →
        IsPiecewiseAffineMapOn B₂ f →
        IsPiecewiseAffineMapOn B₃ f →
        IsPiecewiseAffineMapOn B₄ f →
        IsPiecewiseAffineMapOn B₅ f →
        IsPiecewiseAffineMapOn B₆ f →
        IsPiecewiseAffineMapOn S f) := by
    intro a₀ b₀ a₁ b₁ ha₀ hab₀ ha₁ hab₁ S B₁ B₂ B₃ B₄ B₅ B₆
    have hLt₁ : ∀ i : Fin 3,
        (BraidClosure.mkR3 a₀ (-b₁) (-b₁)) i < (BraidClosure.mkR3 b₀ b₁ b₁) i := by
      intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> linarith
    have hLt₂ : ∀ i : Fin 3,
        (BraidClosure.mkR3 (-b₀) (-b₁) (-b₁)) i < (BraidClosure.mkR3 (-a₀) b₁ b₁) i := by
      intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> linarith
    have hLt₃ : ∀ i : Fin 3,
        (BraidClosure.mkR3 (-a₀) a₁ (-b₁)) i < (BraidClosure.mkR3 a₀ b₁ b₁) i := by
      intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> linarith
    have hLt₄ : ∀ i : Fin 3,
        (BraidClosure.mkR3 (-a₀) (-b₁) (-b₁)) i < (BraidClosure.mkR3 a₀ (-a₁) b₁) i := by
      intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> linarith
    have hLt₅ : ∀ i : Fin 3,
        (BraidClosure.mkR3 (-a₀) (-a₁) a₁) i < (BraidClosure.mkR3 a₀ a₁ b₁) i := by
      intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> linarith
    have hLt₆ : ∀ i : Fin 3,
        (BraidClosure.mkR3 (-a₀) (-a₁) (-b₁)) i < (BraidClosure.mkR3 a₀ a₁ (-a₁)) i := by
      intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> linarith
    have hDisj₁₂ : Disjoint (interior B₁) (interior B₂) := by
      rw [(hIntBox _ _ hLt₂).1, Set.disjoint_left]
      intro x hx₁ hx₂
      have h1 : a₀ ≤ x 0 := ((interior_subset hx₁) 0).1
      have h2 : x 0 < -a₀ := (hx₂ 0).2
      linarith
    have hDisj₁₂_₃ : Disjoint (interior (B₁ ∪ B₂)) (interior B₃) := by
      rw [(hIntBox _ _ hLt₃).1, Set.disjoint_left]
      intro x hx₁₂ hx₃
      have h3 : -a₀ < x 0 ∧ x 0 < a₀ := hx₃ 0
      rcases interior_subset hx₁₂ with h1 | h2
      · have : a₀ ≤ x 0 := (h1 0).1; linarith
      · have : x 0 ≤ -a₀ := (h2 0).2; linarith
    have hDisj₁₂₃_₄ : Disjoint (interior ((B₁ ∪ B₂) ∪ B₃)) (interior B₄) := by
      rw [(hIntBox _ _ hLt₄).1, Set.disjoint_left]
      intro x hx₁₂₃ hx₄
      have h40 : -a₀ < x 0 ∧ x 0 < a₀ := hx₄ 0
      have h41 : x 1 < -a₁ := (hx₄ 1).2
      rcases interior_subset hx₁₂₃ with (h1 | h2) | h3
      · have : a₀ ≤ x 0 := (h1 0).1; linarith
      · have : x 0 ≤ -a₀ := (h2 0).2; linarith
      · have : a₁ ≤ x 1 := (h3 1).1; linarith
    have hDisj₁₂₃₄_₅ : Disjoint (interior (((B₁ ∪ B₂) ∪ B₃) ∪ B₄)) (interior B₅) := by
      rw [(hIntBox _ _ hLt₅).1, Set.disjoint_left]
      intro x hx₁₂₃₄ hx₅
      have h50 : -a₀ < x 0 ∧ x 0 < a₀ := hx₅ 0
      have h51 : -a₁ < x 1 ∧ x 1 < a₁ := hx₅ 1
      rcases interior_subset hx₁₂₃₄ with ((h1 | h2) | h3) | h4
      · have : a₀ ≤ x 0 := (h1 0).1; linarith
      · have : x 0 ≤ -a₀ := (h2 0).2; linarith
      · have : a₁ ≤ x 1 := (h3 1).1; linarith
      · have : x 1 ≤ -a₁ := (h4 1).2; linarith
    have hDisj₁₂₃₄₅_₆ : Disjoint (interior ((((B₁ ∪ B₂) ∪ B₃) ∪ B₄) ∪ B₅)) (interior B₆) := by
      rw [(hIntBox _ _ hLt₆).1, Set.disjoint_left]
      intro x hx₁₂₃₄₅ hx₆
      have h60 : -a₀ < x 0 ∧ x 0 < a₀ := hx₆ 0
      have h61 : -a₁ < x 1 ∧ x 1 < a₁ := hx₆ 1
      have h62 : x 2 < -a₁ := (hx₆ 2).2
      rcases interior_subset hx₁₂₃₄₅ with (((h1 | h2) | h3) | h4) | h5
      · have : a₀ ≤ x 0 := (h1 0).1; linarith
      · have : x 0 ≤ -a₀ := (h2 0).2; linarith
      · have : a₁ ≤ x 1 := (h3 1).1; linarith
      · have : x 1 ≤ -a₁ := (h4 1).2; linarith
      · have : a₁ ≤ x 2 := (h5 2).1; linarith
    have hUnionEq : S = ((((B₁ ∪ B₂) ∪ B₃) ∪ B₄) ∪ B₅) ∪ B₆ := by
      ext x
      simp only [S, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨hx0, hxr, hcol⟩
        rcases abs_le.mp hx0 with ⟨h0a, h0b⟩
        rcases abs_le.mp (le_trans (le_max_left _ _) hxr) with ⟨h1a, h1b⟩
        rcases abs_le.mp (le_trans (le_max_right _ _) hxr) with ⟨h2a, h2b⟩
        by_cases hc0 : a₀ ≤ |x 0|
        · rcases le_abs.mp hc0 with hp0 | hn0
          · left; left; left; left; left
            intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
          · left; left; left; left; right
            intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
        · have hx0_lt : |x 0| < a₀ := lt_of_not_ge hc0
          rcases abs_lt.mp hx0_lt with ⟨hx0_lo, hx0_hi⟩
          have hc12 : a₁ ≤ max (|x 1|) (|x 2|) := hcol.resolve_left hc0
          by_cases hc1 : a₁ ≤ |x 1|
          · rcases le_abs.mp hc1 with hp1 | hn1
            · left; left; left; right
              intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
            · left; left; right
              intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
          · have hx1_lt : |x 1| < a₁ := lt_of_not_ge hc1
            rcases abs_lt.mp hx1_lt with ⟨hx1_lo, hx1_hi⟩
            have hc2 : a₁ ≤ |x 2| := (le_max_iff.mp hc12).resolve_left hc1
            rcases le_abs.mp hc2 with hp2 | hn2
            · left; right
              intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
            · right
              intro i; fin_cases i <;> simp [BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
      · have hBoxSub : ∀ {p q : R3}, -b₀ ≤ p 0 → q 0 ≤ b₀ → -b₁ ≤ p 1 → q 1 ≤ b₁ →
            -b₁ ≤ p 2 → q 2 ≤ b₁ → (a₀ ≤ p 0 ∨ q 0 ≤ -a₀ ∨ a₁ ≤ p 1 ∨ q 1 ≤ -a₁ ∨ a₁ ≤ p 2 ∨ q 2 ≤ -a₁) →
            ∀ y ∈ closedBox3 p q, y ∈ S := by
          intro p q hp0 hq0 hp1 hq1 hp2 hq2 hside y hy
          have y0 := hy 0; have y1 := hy 1; have y2 := hy 2
          have hy0 : |y 0| ≤ b₀ := abs_le.mpr ⟨by linarith, by linarith⟩
          have hy1 : |y 1| ≤ b₁ := abs_le.mpr ⟨by linarith, by linarith⟩
          have hy2 : |y 2| ≤ b₁ := abs_le.mpr ⟨by linarith, by linarith⟩
          refine ⟨hy0, max_le hy1 hy2, ?_⟩
          rcases hside with hs | hs | hs | hs | hs | hs
          · left; linarith [le_abs_self (y 0)]
          · left; linarith [neg_le_abs (y 0)]
          · right; exact le_trans (by linarith [le_abs_self (y 1)]) (le_max_left _ _)
          · right; exact le_trans (by linarith [neg_le_abs (y 1)]) (le_max_left _ _)
          · right; exact le_trans (by linarith [le_abs_self (y 2)]) (le_max_right _ _)
          · right; exact le_trans (by linarith [neg_le_abs (y 2)]) (le_max_right _ _)
        rintro (((((h1 | h2) | h3) | h4) | h5) | h6)
        · exact hBoxSub (by simp [BraidClosure.mkR3]; linarith) (by simp [BraidClosure.mkR3])
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (Or.inl (by simp [BraidClosure.mkR3])) x h1
        · exact hBoxSub (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3]; linarith)
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (Or.inr (Or.inl (by simp [BraidClosure.mkR3]))) x h2
        · exact hBoxSub (by simp [BraidClosure.mkR3]; linarith) (by simp [BraidClosure.mkR3]; linarith)
            (by simp [BraidClosure.mkR3]; linarith) (by simp [BraidClosure.mkR3])
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (Or.inr (Or.inr (Or.inl (by simp [BraidClosure.mkR3])))) x h3
        · exact hBoxSub (by simp [BraidClosure.mkR3]; linarith) (by simp [BraidClosure.mkR3]; linarith)
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3]; linarith)
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3])
            (Or.inr (Or.inr (Or.inr (Or.inl (by simp [BraidClosure.mkR3]))))) x h4
        · exact hBoxSub (by simp [BraidClosure.mkR3]; linarith) (by simp [BraidClosure.mkR3]; linarith)
            (by simp [BraidClosure.mkR3]; linarith) (by simp [BraidClosure.mkR3]; linarith)
            (by simp [BraidClosure.mkR3]; linarith) (by simp [BraidClosure.mkR3])
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [BraidClosure.mkR3])))))) x h5
        · exact hBoxSub (by simp [BraidClosure.mkR3]; linarith) (by simp [BraidClosure.mkR3]; linarith)
            (by simp [BraidClosure.mkR3]; linarith) (by simp [BraidClosure.mkR3]; linarith)
            (by simp [BraidClosure.mkR3]) (by simp [BraidClosure.mkR3]; linarith)
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [BraidClosure.mkR3])))))) x h6
    have hCl₁ : IsClosed B₁ := hClosedBox _ _
    have hCl₂ : IsClosed B₂ := hClosedBox _ _
    have hCl₃ : IsClosed B₃ := hClosedBox _ _
    have hCl₄ : IsClosed B₄ := hClosedBox _ _
    have hCl₅ : IsClosed B₅ := hClosedBox _ _
    have hCl₆ : IsClosed B₆ := hClosedBox _ _
    refine ⟨?_, ?_⟩
    · rw [hUnionEq]
      exact ⟨_, hAppendPart hDisj₁₂₃₄₅_₆
        (hAppendPart hDisj₁₂₃₄_₅
          (hAppendPart hDisj₁₂₃_₄
            (hAppendPart hDisj₁₂_₃
              (hAppendPart hDisj₁₂ (hSingleBoxPart _ _ hLt₁) (hSingleBoxPart _ _ hLt₂))
              (hSingleBoxPart _ _ hLt₃))
            (hSingleBoxPart _ _ hLt₄))
          (hSingleBoxPart _ _ hLt₅))
        (hSingleBoxPart _ _ hLt₆)⟩
    · intro f hPA₁ hPA₂ hPA₃ hPA₄ hPA₅ hPA₆
      rw [hUnionEq]
      have hPA₁₂ := hTK.2.1 B₁ B₂ f f f hCl₁ hCl₂ hDisj₁₂ hPA₁ hPA₂ (Set.eqOn_refl f _) (Set.eqOn_refl f _)
      have hCl₁₂ := hCl₁.union hCl₂
      have hPA₁₂₃ := hTK.2.1 (B₁ ∪ B₂) B₃ f f f hCl₁₂ hCl₃ hDisj₁₂_₃ hPA₁₂ hPA₃ (Set.eqOn_refl f _) (Set.eqOn_refl f _)
      have hCl₁₂₃ := hCl₁₂.union hCl₃
      have hPA₁₂₃₄ := hTK.2.1 _ B₄ f f f hCl₁₂₃ hCl₄ hDisj₁₂₃_₄ hPA₁₂₃ hPA₄ (Set.eqOn_refl f _) (Set.eqOn_refl f _)
      have hCl₁₂₃₄ := hCl₁₂₃.union hCl₄
      have hPA₁₂₃₄₅ := hTK.2.1 _ B₅ f f f hCl₁₂₃₄ hCl₅ hDisj₁₂₃₄_₅ hPA₁₂₃₄ hPA₅ (Set.eqOn_refl f _) (Set.eqOn_refl f _)
      have hCl₁₂₃₄₅ := hCl₁₂₃₄.union hCl₅
      exact hTK.2.1 _ B₆ f f f hCl₁₂₃₄₅ hCl₆ hDisj₁₂₃₄₅_₆ hPA₁₂₃₄₅ hPA₆ (Set.eqOn_refl f _) (Set.eqOn_refl f _)

  have hPA_congr : ∀ {X : Set R3} {f g : R3 → R3},
      Set.EqOn g f X → IsPiecewiseAffineMapOn X f → IsPiecewiseAffineMapOn X g := by
    intro X f g hEq ⟨hCont, cells, hPart, hAff⟩
    refine ⟨hCont.congr hEq, cells, hPart, fun H hH => ?_⟩
    obtain ⟨A, hA⟩ := hAff H hH
    refine ⟨A, (hEq.mono ?_).trans hA⟩
    intro x hx
    rw [hPart.2.2]
    exact ⟨H, hH, hx⟩

  have hScale_id : ∀ {L δ t : ℝ}, 0 < L → |t| ≤ 1 → sScaleCoord L δ t = L * t := by
    intro L δ t hL ht
    have h0_pos : sScalePos L δ 0 = 0 := by
      simp [sScalePos, min_eq_left (le_of_lt hL)]
    rcases le_total 0 t with ht0 | ht0
    · have ht1 : t ≤ 1 := (abs_le.mp ht).2
      have hmax_p : max 0 t = t := max_eq_right ht0
      have hmax_m : max 0 (-t) = 0 := max_eq_left (by linarith)
      have hmin_L : min (L * t) L = L * t :=
        min_eq_left (by nlinarith)
      have hmax_u1 : max 0 (t - 1) = 0 := max_eq_left (by linarith)
      rw [sScaleCoord, hmax_p, hmax_m, h0_pos]
      dsimp only [sScalePos]
      rw [hmin_L, hmax_u1]
      ring
    · have hmt0 : 0 ≤ -t := by linarith
      have hmt1 : -t ≤ 1 := by linarith [(abs_le.mp ht).1]
      have hmax_p : max 0 t = 0 := max_eq_left ht0
      have hmax_m : max 0 (-t) = -t := max_eq_right hmt0
      have hmin_L : min (L * (-t)) L = L * (-t) :=
        min_eq_left (by nlinarith)
      have hmax_u1 : max 0 (-t - 1) = 0 := max_eq_left (by linarith)
      rw [sScaleCoord, hmax_p, hmax_m, h0_pos]
      dsimp only [sScalePos]
      rw [hmin_L, hmax_u1]
      ring

  have hScale_bounds : ∀ {L δ t : ℝ}, 0 < L → 0 < δ → |t| ≤ 9 / 8 →
      |sScaleCoord L δ t| ≤ L + δ ∧ (1 ≤ |t| → L ≤ |sScaleCoord L δ t|) := by
    intro L δ t hL hδ ht
    have h0_pos : sScalePos L δ 0 = 0 := by
      simp [sScalePos, min_eq_left (le_of_lt hL)]
    have hPos_bd : ∀ {u : ℝ}, 0 ≤ u → u ≤ 9 / 8 →
        0 ≤ sScalePos L δ u ∧ sScalePos L δ u ≤ L + δ ∧ (1 ≤ u → L ≤ sScalePos L δ u) := by
      intro u hu0 hu98
      have hmin_nonneg : 0 ≤ min (L * u) L := le_min (mul_nonneg (le_of_lt hL) hu0) (le_of_lt hL)
      have hmin_le : min (L * u) L ≤ L := min_le_right _ _
      have hmax_nonneg : 0 ≤ max 0 (u - 1) := le_max_left _ _
      have hmax_le : max 0 (u - 1) ≤ 1 / 8 := max_le (by norm_num) (by linarith)
      refine ⟨by dsimp [sScalePos]; nlinarith, by dsimp [sScalePos]; nlinarith, fun hu1 => ?_⟩
      have hmin_eq : min (L * u) L = L := min_eq_right (by nlinarith)
      dsimp [sScalePos]
      rw [hmin_eq]
      nlinarith
    rcases le_total 0 t with ht0 | ht0
    · have ht98 : t ≤ 9 / 8 := (abs_le.mp ht).2
      have hmax_p : max 0 t = t := max_eq_right ht0
      have hmax_m : max 0 (-t) = 0 := max_eq_left (by linarith)
      have h_eq : sScaleCoord L δ t = sScalePos L δ t := by
        simp [sScaleCoord, hmax_p, hmax_m, h0_pos]
      obtain ⟨h_lo, h_hi, h_ge1⟩ := hPos_bd ht0 ht98
      rw [h_eq, abs_of_nonneg h_lo, abs_of_nonneg ht0]
      exact ⟨h_hi, h_ge1⟩
    · have hmt0 : 0 ≤ -t := by linarith
      have hmt98 : -t ≤ 9 / 8 := by linarith [(abs_le.mp ht).1]
      have hmax_p : max 0 t = 0 := max_eq_left ht0
      have hmax_m : max 0 (-t) = -t := max_eq_right hmt0
      have h_eq : sScaleCoord L δ t = -sScalePos L δ (-t) := by
        simp [sScaleCoord, hmax_p, hmax_m, h0_pos]
      obtain ⟨h_lo, h_hi, h_ge1⟩ := hPos_bd hmt0 hmt98
      rw [h_eq, abs_neg, abs_of_nonneg h_lo, abs_of_nonpos ht0]
      exact ⟨h_hi, h_ge1⟩

  refine ⟨?_, ?_⟩
  · 
    intro B₁ cells_B1 α₁ α₁_inv hCut₁
    have hComp_B₁ := hCut₁.1
    have hPart_B₁ := hCut₁.2.1
    have hSub_core_B₁ := hCut₁.2.2.2.1
    have hPL_α₁ := hCut₁.2.2.2.2.2.2.2.2.1
    have hSeam_α₁ := hCut₁.2.2.2.2.2.2.2.2.2.2.1
    have hGuard_α₁ := hCut₁.2.2.2.2.2.2.2.2.2.2.2.1
    have hBdry_B₁ := hCut₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

    let C_ann1 : Set R3 := oneHandleAnnCollarDom c₁ δ_x (4 * (1 : ℕ) : ℝ) (1 / 8)
    let C_core : Set R3 := {x : R3 | |x 0| ≤ c₁ + δ_x ∧ max (|x 1|) (|x 2|) ≤ 33 / 8 ∧
      (c₁ - δ_x ≤ |x 0| ∨ 31 / 8 ≤ max (|x 1|) (|x 2|))}
    let β_core : R3 → R3 := fun x => if c₁ - δ_x ≤ |x 0| then h_tilde x else α₁ x

    have hβ_on_ht : ∀ x : R3, c₁ - δ_x ≤ |x 0| → β_core x = h_tilde x := by
      intro x hx; dsimp [β_core]; simp [hx]

    have hβ_on_ann : ∀ x ∈ C_ann1, β_core x = α₁ x := by
      intro x hx
      by_cases hc : c₁ - δ_x ≤ |x 0|
      · rw [hβ_on_ht x hc, hSeam_α₁ x hx hc]
      · dsimp [β_core]; simp [hc]

    have hSub_end5 : ∀ (a b : R3),
        c₁ - δ_x ≤ a 0 ∨ b 0 ≤ -(c₁ - δ_x) →
        -(c₁ + δ_x) ≤ a 0 → b 0 ≤ c₁ + δ_x →
        a 1 = -(33 / 8) → b 1 = 33 / 8 → a 2 = -(33 / 8) → b 2 = 33 / 8 →
        closedBox3 a b ⊆
          {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ ((5 : ℕ) : ℝ) ∧ |x 2| ≤ ((5 : ℕ) : ℝ)} := by
      intro a b hside ha0 hb0 ha1 hb1 ha2 hb2 x hx
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      rw [ha1, hb1] at h1; rw [ha2, hb2] at h2
      push_cast
      refine ⟨?_, abs_le.mpr ⟨by linarith, by linarith⟩,
        abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      rcases hside with hp | hn
      · linarith [le_abs_self (x 0)]
      · linarith [neg_le_abs (x 0)]

    have hSub_lat_ann : ∀ (a b : R3),
        a 0 = -(c₁ - δ_x) → b 0 = c₁ - δ_x →
        -(33 / 8) ≤ a 1 → b 1 ≤ 33 / 8 → -(33 / 8) ≤ a 2 → b 2 ≤ 33 / 8 →
        (31 / 8 ≤ a 1 ∨ b 1 ≤ -(31 / 8) ∨ 31 / 8 ≤ a 2 ∨ b 2 ≤ -(31 / 8)) →
        closedBox3 a b ⊆ C_ann1 := by
      intro a b ha0 hb0 ha1 hb1 ha2 hb2 hlat x hx
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      rw [ha0, hb0] at h0
      dsimp [C_ann1, oneHandleAnnCollarDom]
      push_cast
      have hx0 : |x 0| ≤ c₁ + δ_x := abs_le.mpr ⟨by linarith, by linarith⟩
      have hx1 : |x 1| ≤ 33 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hx2 : |x 2| ≤ 33 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
      refine ⟨hx0, ?_, by linarith [max_le hx1 hx2]⟩
      have h31 : (4 * 1 - 1 / 8 : ℝ) = 31 / 8 := by norm_num
      rw [h31]
      rcases hlat with hs | hs | hs | hs
      · exact le_trans (by linarith [le_abs_self (x 1)]) (le_max_left _ _)
      · exact le_trans (by linarith [neg_le_abs (x 1)]) (le_max_left _ _)
      · exact le_trans (by linarith [le_abs_self (x 2)]) (le_max_right _ _)
      · exact le_trans (by linarith [neg_le_abs (x 2)]) (le_max_right _ _)

    have hPA_Ccore : IsPiecewiseAffineMapOn C_core β_core := by
      have h6 := (hSixBoxCollar (c₁ - δ_x) (c₁ + δ_x) (31 / 8) (33 / 8)
        hc₁_sub_pos (by linarith) (by norm_num) (by norm_num)).2
      refine h6 β_core ?_ ?_ ?_ ?_ ?_ ?_
      · let a := BraidClosure.mkR3 (c₁ - δ_x) (-(33 / 8)) (-(33 / 8))
        let b := BraidClosure.mkR3 (c₁ + δ_x) (33 / 8) (33 / 8)
        have hLt : ∀ i : Fin 3, a i < b i := by
          intro i; fin_cases i <;> simp [a, b, BraidClosure.mkR3] <;> linarith
        have hSub := hSub_end5 a b (Or.inl le_rfl)
          (by change -(c₁ + δ_x) ≤ c₁ - δ_x; linarith) le_rfl
          rfl rfl rfl rfl
        exact hPA_congr (fun x hx => hβ_on_ht x (by
            have h0 : c₁ - δ_x ≤ x 0 := (hx 0).1; linarith [le_abs_self (x 0)]))
          (poly_cell_partition_restriction_and_pullback.1 _ _ _ h_tilde
            (hSingleBoxPart a b hLt) hSub (hPA_ht 5 (by omega)))
      · let a := BraidClosure.mkR3 (-(c₁ + δ_x)) (-(33 / 8)) (-(33 / 8))
        let b := BraidClosure.mkR3 (-(c₁ - δ_x)) (33 / 8) (33 / 8)
        have hLt : ∀ i : Fin 3, a i < b i := by
          intro i; fin_cases i <;> simp [a, b, BraidClosure.mkR3] <;> linarith
        have hSub := hSub_end5 a b (Or.inr le_rfl)
          le_rfl (by change -(c₁ - δ_x) ≤ c₁ + δ_x; linarith)
          rfl rfl rfl rfl
        exact hPA_congr (fun x hx => hβ_on_ht x (by
            have h0 : x 0 ≤ -(c₁ - δ_x) := (hx 0).2; linarith [neg_le_abs (x 0)]))
          (poly_cell_partition_restriction_and_pullback.1 _ _ _ h_tilde
            (hSingleBoxPart a b hLt) hSub (hPA_ht 5 (by omega)))
      · let a := BraidClosure.mkR3 (-(c₁ - δ_x)) (31 / 8) (-(33 / 8))
        let b := BraidClosure.mkR3 (c₁ - δ_x) (33 / 8) (33 / 8)
        have hLt : ∀ i : Fin 3, a i < b i := by
          intro i; fin_cases i <;> simp [a, b, BraidClosure.mkR3] <;> linarith
        have hSub := hSub_lat_ann a b rfl rfl
          (by change -(33 / 8 : ℝ) ≤ 31 / 8; norm_num) le_rfl le_rfl le_rfl
          (Or.inl le_rfl)
        exact hPA_congr (fun x hx => hβ_on_ann x (hSub hx))
          (poly_cell_partition_restriction_and_pullback.1 _ _ _ α₁
            (hSingleBoxPart a b hLt) hSub hPL_α₁.1)
      · let a := BraidClosure.mkR3 (-(c₁ - δ_x)) (-(33 / 8)) (-(33 / 8))
        let b := BraidClosure.mkR3 (c₁ - δ_x) (-(31 / 8)) (33 / 8)
        have hLt : ∀ i : Fin 3, a i < b i := by
          intro i; fin_cases i <;> simp [a, b, BraidClosure.mkR3] <;> linarith
        have hSub := hSub_lat_ann a b rfl rfl
          le_rfl (by change -(31 / 8 : ℝ) ≤ 33 / 8; norm_num) le_rfl le_rfl
          (Or.inr (Or.inl le_rfl))
        exact hPA_congr (fun x hx => hβ_on_ann x (hSub hx))
          (poly_cell_partition_restriction_and_pullback.1 _ _ _ α₁
            (hSingleBoxPart a b hLt) hSub hPL_α₁.1)
      · let a := BraidClosure.mkR3 (-(c₁ - δ_x)) (-(31 / 8)) (31 / 8)
        let b := BraidClosure.mkR3 (c₁ - δ_x) (31 / 8) (33 / 8)
        have hLt : ∀ i : Fin 3, a i < b i := by
          intro i; fin_cases i <;> simp [a, b, BraidClosure.mkR3] <;> linarith
        have hSub := hSub_lat_ann a b rfl rfl
          (by change -(33 / 8 : ℝ) ≤ -(31 / 8); norm_num)
          (by change (31 / 8 : ℝ) ≤ 33 / 8; norm_num)
          (by change -(33 / 8 : ℝ) ≤ 31 / 8; norm_num)
          le_rfl
          (Or.inr (Or.inr (Or.inl le_rfl)))
        exact hPA_congr (fun x hx => hβ_on_ann x (hSub hx))
          (poly_cell_partition_restriction_and_pullback.1 _ _ _ α₁
            (hSingleBoxPart a b hLt) hSub hPL_α₁.1)
      · let a := BraidClosure.mkR3 (-(c₁ - δ_x)) (-(31 / 8)) (-(33 / 8))
        let b := BraidClosure.mkR3 (c₁ - δ_x) (31 / 8) (-(31 / 8))
        have hLt : ∀ i : Fin 3, a i < b i := by
          intro i; fin_cases i <;> simp [a, b, BraidClosure.mkR3] <;> linarith
        have hSub := hSub_lat_ann a b rfl rfl
          (by change -(33 / 8 : ℝ) ≤ -(31 / 8); norm_num)
          (by change (31 / 8 : ℝ) ≤ 33 / 8; norm_num)
          le_rfl
          (by change -(31 / 8 : ℝ) ≤ 33 / 8; norm_num)
          (Or.inr (Or.inr (Or.inr le_rfl)))
        exact hPA_congr (fun x hx => hβ_on_ann x (hSub hx))
          (poly_cell_partition_restriction_and_pullback.1 _ _ _ α₁
            (hSingleBoxPart a b hLt) hSub hPL_α₁.1)

    have hInj_βcore : Set.InjOn β_core C_core := by
      intro x hx y hy hEq
      have hMem_ann : ∀ {z : R3}, z ∈ C_core → ¬ (c₁ - δ_x ≤ |z 0|) → z ∈ C_ann1 := by
        intro z hz hnz
        have h31 : 31 / 8 ≤ max (|z 1|) (|z 2|) := hz.2.2.resolve_left hnz
        dsimp [C_ann1, oneHandleAnnCollarDom]
        push_cast
        exact ⟨hz.1, by linarith, by linarith [hz.2.1]⟩
      by_cases hcx : c₁ - δ_x ≤ |x 0| <;> by_cases hcy : c₁ - δ_x ≤ |y 0|
      · rw [hβ_on_ht x hcx, hβ_on_ht y hcy] at hEq
        calc x = h_tilde_inv (h_tilde x) := (hLeft_ht x).symm
          _ = h_tilde_inv (h_tilde y) := by rw [hEq]
          _ = y := hLeft_ht y
      · exfalso
        have hy_ann : y ∈ C_ann1 := hMem_ann hy hcy
        rw [hβ_on_ht x hcx, hβ_on_ann y hy_ann] at hEq
        have hlt := hGuard_α₁ y hy_ann (lt_of_not_ge hcy)
        rw [← hEq, hLeft_ht x] at hlt
        linarith
      · exfalso
        have hx_ann : x ∈ C_ann1 := hMem_ann hx hcx
        rw [hβ_on_ann x hx_ann, hβ_on_ht y hcy] at hEq
        have hlt := hGuard_α₁ x hx_ann (lt_of_not_ge hcx)
        rw [hEq, hLeft_ht y] at hlt
        linarith
      · have hx_ann : x ∈ C_ann1 := hMem_ann hx hcx
        have hy_ann : y ∈ C_ann1 := hMem_ann hy hcy
        rw [hβ_on_ann x hx_ann, hβ_on_ann y hy_ann] at hEq
        calc x = α₁_inv (α₁ x) := (hPL_α₁.2.2.2.2.1 x hx_ann).symm
          _ = α₁_inv (α₁ y) := by rw [hEq]
          _ = y := hPL_α₁.2.2.2.2.1 y hy_ann

    let K_col0 : Set R3 := closedCube3 (9 / 8) \ openCube3 1
    have hKcol0_eq : K_col0 = {u : R3 | |u 0| ≤ 9 / 8 ∧ max (|u 1|) (|u 2|) ≤ 9 / 8 ∧
        (1 ≤ |u 0| ∨ 1 ≤ max (|u 1|) (|u 2|))} := by
      ext u
      simp only [K_col0, Set.mem_diff, closedCube3, openCube3, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hu_cl, hu_nop⟩
        refine ⟨hu_cl 0, max_le (hu_cl 1) (hu_cl 2), ?_⟩
        by_contra hnone
        push_neg at hnone
        apply hu_nop
        intro i; fin_cases i
        · exact hnone.1
        · exact lt_of_le_of_lt (le_max_left _ _) hnone.2
        · exact lt_of_le_of_lt (le_max_right _ _) hnone.2
      · rintro ⟨hu0, hur, hcol⟩
        refine ⟨fun i => by
            fin_cases i
            · exact hu0
            · exact le_trans (le_max_left _ _) hur
            · exact le_trans (le_max_right _ _) hur,
          fun hu_op => ?_⟩
        have h0 := hu_op 0; have h1 := hu_op 1; have h2 := hu_op 2
        rcases hcol with hc0 | hc12
        · linarith
        · rcases le_max_iff.mp hc12 with hc1 | hc2 <;> linarith

    obtain ⟨cells_Kcol0, hPart_Kcol0⟩ : ∃ cells_Kcol0 : List PolyCell3,
        IsPolyCellPartition K_col0 cells_Kcol0 := by
      rw [hKcol0_eq]
      exact (hSixBoxCollar 1 (9 / 8) 1 (9 / 8) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).1

    let Φ₀ : R3 → R3 := fun u =>
      BraidClosure.mkR3
        (sScaleCoord c₁ δ_x (u 0))
        (sScaleCoord 4 (1 / 8) (u 1))
        (sScaleCoord 4 (1 / 8) (u 2))

    have hPA_Φ₀ : IsPiecewiseAffineMapOn K_col0 Φ₀ :=
      hGPA_vec K_col0 cells_Kcol0 _ _ _ hPart_Kcol0
        (hGPA_sScaleCoord c₁ δ_x (hGPA_coord 0))
        (hGPA_sScaleCoord 4 (1 / 8) (hGPA_coord 1))
        (hGPA_sScaleCoord 4 (1 / 8) (hGPA_coord 2))

    have hMaps_Φ₀ : Set.MapsTo Φ₀ K_col0 C_core := by
      intro u hu
      rw [hKcol0_eq] at hu
      rcases hu with ⟨hu0, hur, hcol⟩
      have hu1 : |u 1| ≤ 9 / 8 := le_trans (le_max_left _ _) hur
      have hu2 : |u 2| ≤ 9 / 8 := le_trans (le_max_right _ _) hur
      have hb0 := hScale_bounds hc₁_pos hδx_pos hu0
      have hb1 := hScale_bounds (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 1 / 8) hu1
      have hb2 := hScale_bounds (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 1 / 8) hu2
      dsimp [Φ₀, C_core]
      rw [hMk0, hMk1, hMk2]
      refine ⟨hb0.1, max_le (by linarith [hb1.1]) (by linarith [hb2.1]), ?_⟩
      rcases hcol with hc0 | hc12
      · left; linarith [hb0.2 hc0]
      · right
        rcases le_max_iff.mp hc12 with hc1 | hc2
        · exact le_trans (by linarith [hb1.2 hc1]) (le_max_left _ _)
        · exact le_trans (by linarith [hb2.2 hc2]) (le_max_right _ _)

    let b_collar₀ : R3 → R3 := fun u => β_core (Φ₀ u)
    have hPA_bcol₀ : IsPiecewiseAffineMapOn (closedCube3 (9 / 8) \ openCube3 1) b_collar₀ :=
      hTK.1 K_col0 C_core Φ₀ β_core hPA_Φ₀ hMaps_Φ₀ hPA_Ccore

    let A₀_lin : R3 →ₗ[ℝ] R3 := {
      toFun := fun u => BraidClosure.mkR3 (c₁ * u 0) (4 * u 1) (4 * u 2)
      map_add' := fun u v => by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.add_apply] <;> ring
      map_smul' := fun r u => by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul] <;> ring
    }
    let A₀_inv_lin : R3 →ₗ[ℝ] R3 := {
      toFun := fun x => BraidClosure.mkR3 (x 0 / c₁) (x 1 / 4) (x 2 / 4)
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.add_apply] <;> ring
      map_smul' := fun r x => by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul] <;> ring
    }
    have hc₁_ne : c₁ ≠ 0 := ne_of_gt hc₁_pos
    have hA₀_left : ∀ u : R3, A₀_inv_lin (A₀_lin u) = u := by
      intro u; ext i; fin_cases i
      · change (c₁ * u 0) / c₁ = u 0; exact mul_div_cancel_left₀ (u 0) hc₁_ne
      · change (4 * u 1) / 4 = u 1; ring
      · change (4 * u 2) / 4 = u 2; ring
    have hA₀_right : ∀ x : R3, A₀_lin (A₀_inv_lin x) = x := by
      intro x; ext i; fin_cases i
      · change c₁ * (x 0 / c₁) = x 0; exact mul_div_cancel₀ (x 0) hc₁_ne
      · change 4 * (x 1 / 4) = x 1; ring
      · change 4 * (x 2 / 4) = x 2; ring

    have hΦ₀_eq_A₀ : ∀ u ∈ closedCube3 1, Φ₀ u = A₀_lin u := by
      intro u hu
      dsimp [Φ₀, A₀_lin]
      rw [hScale_id hc₁_pos (hu 0), hScale_id (by norm_num) (hu 1), hScale_id (by norm_num) (hu 2)]

    let D₀ : Set R3 := oneHandleCoreDom c₁ 4
    have hA₀_img_cube : A₀_lin '' closedCube3 1 = D₀ := by
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        change |c₁ * u 0| ≤ c₁ ∧ max (|4 * u 1|) (|4 * u 2|) ≤ 4
        have h0 : |c₁ * u 0| ≤ c₁ := by
          rw [abs_mul, abs_of_pos hc₁_pos]
          exact mul_le_of_le_one_right (le_of_lt hc₁_pos) (hu 0)
        have h1 : |4 * u 1| ≤ 4 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith [hu 1]
        have h2 : |4 * u 2| ≤ 4 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith [hu 2]
        exact ⟨h0, max_le h1 h2⟩
      · intro hx
        refine ⟨A₀_inv_lin x, fun i => ?_, hA₀_right x⟩
        fin_cases i
        · change |x 0 / c₁| ≤ 1
          rw [abs_div, abs_of_pos hc₁_pos]
          exact (div_le_one hc₁_pos).mpr hx.1
        · change |x 1 / 4| ≤ 1
          have h1 : |x 1| ≤ 4 := le_trans (le_max_left _ _) hx.2
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith
        · change |x 2 / 4| ≤ 1
          have h2 : |x 2| ≤ 4 := le_trans (le_max_right _ _) hx.2
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith

    have hBdry1_sub_Kcol0 : plCubeBdry 1 ⊆ K_col0 := by
      intro u ⟨hu_cl, hu_nop⟩
      exact ⟨fun i => le_trans (hu_cl i) (by norm_num), hu_nop⟩

    have hInj_bcol₀ : Set.InjOn b_collar₀ (plCubeBdry 1) := by
      intro u₁ hu₁ u₂ hu₂ hEq
      have hΦ_eq : Φ₀ u₁ = Φ₀ u₂ :=
        hInj_βcore (hMaps_Φ₀ (hBdry1_sub_Kcol0 hu₁)) (hMaps_Φ₀ (hBdry1_sub_Kcol0 hu₂)) hEq
      rw [hΦ₀_eq_A₀ u₁ hu₁.1, hΦ₀_eq_A₀ u₂ hu₂.1] at hΦ_eq
      calc u₁ = A₀_inv_lin (A₀_lin u₁) := (hA₀_left u₁).symm
        _ = A₀_inv_lin (A₀_lin u₂) := by rw [hΦ_eq]
        _ = u₂ := hA₀_left u₂

    have hImg_bcol₀ : b_collar₀ '' plCubeBdry 1 = B₁ \ interior B₁ := by
      rw [hBdry_B₁]
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hΦu : Φ₀ u = A₀_lin u := hΦ₀_eq_A₀ u hu.1
        dsimp [b_collar₀]
        rw [hΦu]
        have hx_D0 : A₀_lin u ∈ D₀ := by
          rw [← hA₀_img_cube]; exact ⟨u, hu.1, rfl⟩
        by_cases h_cap : |(A₀_lin u) 0| = c₁
        · right
          rw [hβ_on_ht (A₀_lin u) (by linarith)]
          exact ⟨A₀_lin u, ⟨h_cap, by simpa using hx_D0.2⟩, rfl⟩
        · left
          have h0_lt : |(A₀_lin u) 0| < c₁ := lt_of_le_of_ne hx_D0.1 h_cap
          have hu0_lt : |u 0| < 1 := by
            change |c₁ * u 0| < c₁ at h0_lt
            rw [abs_mul, abs_of_pos hc₁_pos] at h0_lt
            nlinarith
          have h_lat : max (|(A₀_lin u) 1|) (|(A₀_lin u) 2|) = 4 := by
            apply le_antisymm hx_D0.2
            by_contra hlt4
            rw [not_le] at hlt4
            apply hu.2
            intro i; fin_cases i
            · exact hu0_lt
            · have h1 : |4 * u 1| < 4 := lt_of_le_of_lt (le_max_left _ _) hlt4
              rw [abs_mul] at h1; norm_num at h1; exact h1
            · have h2 : |4 * u 2| < 4 := lt_of_le_of_lt (le_max_right _ _) hlt4
              rw [abs_mul] at h2; norm_num at h2; exact h2
          have hx_ann : A₀_lin u ∈ C_ann1 := by
            dsimp [C_ann1, oneHandleAnnCollarDom]
            push_cast
            exact ⟨by linarith [hx_D0.1], by linarith, by linarith⟩
          rw [hβ_on_ann (A₀_lin u) hx_ann]
          exact ⟨A₀_lin u, ⟨hx_D0.1, by simpa using h_lat⟩, rfl⟩
      · rintro (⟨x, ⟨hx0, hxr⟩, rfl⟩ | ⟨x, ⟨hx0, hxr⟩, rfl⟩)
        · have hxr4 : max (|x 1|) (|x 2|) = 4 := by norm_num at hxr; exact hxr
          have hx_D0 : x ∈ D₀ := ⟨hx0, le_of_eq hxr4⟩
          rw [← hA₀_img_cube] at hx_D0
          rcases hx_D0 with ⟨u, hu_cl, rfl⟩
          have hu_bdry : u ∈ plCubeBdry 1 := by
            refine ⟨hu_cl, fun hu_op => ?_⟩
            have h1 := hu_op 1; have h2 := hu_op 2
            have hlt : max (|4 * u 1|) (|4 * u 2|) < 4 := by
              rw [abs_mul, abs_mul]; norm_num; exact ⟨h1, h2⟩
            change max (|(A₀_lin u) 1|) (|(A₀_lin u) 2|) < 4 at hlt
            linarith
          have hx_ann : A₀_lin u ∈ C_ann1 := by
            dsimp [C_ann1, oneHandleAnnCollarDom]
            push_cast
            exact ⟨by linarith [hx0], by linarith [hxr4], by linarith [hxr4]⟩
          refine ⟨u, hu_bdry, ?_⟩
          dsimp [b_collar₀]
          rw [hΦ₀_eq_A₀ u hu_cl, hβ_on_ann (A₀_lin u) hx_ann]
        · have hxr4 : max (|x 1|) (|x 2|) ≤ 4 := by norm_num at hxr; exact max_le hxr.1 hxr.2
          have hx_D0 : x ∈ D₀ := ⟨le_of_eq hx0, hxr4⟩
          rw [← hA₀_img_cube] at hx_D0
          rcases hx_D0 with ⟨u, hu_cl, rfl⟩
          have hu_bdry : u ∈ plCubeBdry 1 := by
            refine ⟨hu_cl, fun hu_op => ?_⟩
            have h0 : |u 0| < 1 := hu_op 0
            have hlt : |c₁ * u 0| < c₁ := by
              rw [abs_mul, abs_of_pos hc₁_pos]; nlinarith
            change |(A₀_lin u) 0| < c₁ at hlt
            linarith
          refine ⟨u, hu_bdry, ?_⟩
          dsimp [b_collar₀]
          rw [hΦ₀_eq_A₀ u hu_cl, hβ_on_ht (A₀_lin u) (by linarith)]

    obtain ⟨G_cube, hPA_G, hInj_G, hImg_G, hBdry_G⟩ :=
      _hSchoenflies B₁ cells_B1 b_collar₀ hComp_B₁ hPart_B₁ hPA_bcol₀ hInj_bcol₀ hImg_bcol₀

    let F₀ : R3 → R3 := fun x => G_cube (A₀_inv_lin x)
    have hPA_F₀ : IsPiecewiseAffineMapOn D₀ F₀ := by
      rw [← hA₀_img_cube]
      refine poly_cell_partition_restriction_and_pullback.2 (closedCube3 1)
        A₀_lin.toAffineMap A₀_inv_lin.toAffineMap F₀ hA₀_left hA₀_right ?_
      refine hPA_congr (fun u _ => ?_) hPA_G
      change G_cube (A₀_inv_lin (A₀_lin u)) = G_cube u
      rw [hA₀_left]

    have hInj_F₀ : Set.InjOn F₀ D₀ := by
      rw [← hA₀_img_cube]
      rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hEq
      dsimp [F₀] at hEq
      rw [hA₀_left, hA₀_left] at hEq
      rw [hInj_G hu₁ hu₂ hEq]

    have hImg_F₀ : F₀ '' D₀ = B₁ := by
      rw [← hA₀_img_cube, ← Set.image_comp]
      have hCompEq : (F₀ ∘ A₀_lin) = G_cube := by
        funext u; dsimp [F₀]; rw [hA₀_left]
      rw [hCompEq, hImg_G]

    have hComp_D₀ : IsCompact D₀ := by
      rw [← hA₀_img_cube]
      exact (hCompactCube 1 (by norm_num)).image A₀_lin.toAffineMap.continuous_of_finiteDimensional

    obtain ⟨F₀_inv, hPL_F₀⟩ := (hPAOpen.1 D₀ F₀ hComp_D₀ hPA_F₀ hInj_F₀).2
    rw [hImg_F₀] at hPL_F₀

    refine ⟨F₀, F₀_inv, hPL_F₀, ?_, ?_, ?_⟩
    · intro x hx hx0
      have hx' : x ∈ A₀_lin '' closedCube3 1 := by rwa [hA₀_img_cube]
      rcases hx' with ⟨u, hu_cl, rfl⟩
      have hu_eq : A₀_inv_lin (A₀_lin u) = u := hA₀_left u
      have hu_bdry : u ∈ plCubeBdry 1 := by
        refine ⟨hu_cl, fun hu_op => ?_⟩
        have hlt : |c₁ * u 0| < c₁ := by
          rw [abs_mul, abs_of_pos hc₁_pos]; nlinarith [hu_op 0]
        change |(A₀_lin u) 0| < c₁ at hlt
        linarith
      dsimp [F₀]
      rw [hu_eq, hBdry_G u hu_bdry]
      dsimp [b_collar₀]
      rw [hΦ₀_eq_A₀ u hu_cl, hβ_on_ht (A₀_lin u) (by linarith)]
    · intro x hx hxr
      have hx' : x ∈ A₀_lin '' closedCube3 1 := by rwa [hA₀_img_cube]
      rcases hx' with ⟨u, hu_cl, rfl⟩
      have hu_eq : A₀_inv_lin (A₀_lin u) = u := hA₀_left u
      have hu_bdry : u ∈ plCubeBdry 1 := by
        refine ⟨hu_cl, fun hu_op => ?_⟩
        have hlt : max (|4 * u 1|) (|4 * u 2|) < 4 := by
          rw [abs_mul, abs_mul]; norm_num; exact ⟨hu_op 1, hu_op 2⟩
        change max (|(A₀_lin u) 1|) (|(A₀_lin u) 2|) < 4 at hlt
        linarith
      have hx_ann : A₀_lin u ∈ C_ann1 := by
        dsimp [C_ann1, oneHandleAnnCollarDom]
        push_cast
        exact ⟨by linarith [hx.1], by linarith [hxr], by linarith [hxr]⟩
      dsimp [F₀]
      rw [hu_eq, hBdry_G u hu_bdry]
      dsimp [b_collar₀]
      rw [hΦ₀_eq_A₀ u hu_cl, hβ_on_ann (A₀_lin u) hx_ann]
    · intro y hy i
      have hFinv_mem : F₀_inv y ∈ D₀ := hPL_F₀.2.2.2.1 hy
      have hFinv_bd : |F₀_inv y i| ≤ 4 := by
        fin_cases i
        · change |F₀_inv y 0| ≤ 4; linarith [hFinv_mem.1]
        · change |F₀_inv y 1| ≤ 4; exact le_trans (le_max_left _ _) hFinv_mem.2
        · change |F₀_inv y 2| ≤ 4; exact le_trans (le_max_right _ _) hFinv_mem.2
      rcases hSub_core_B₁ hy with ⟨w, hw, rfl⟩
      rw [hLeft_ht]
      have hw_bd : |w i| ≤ 17 / 4 := by
        have hwr : max (|w 1|) (|w 2|) ≤ 17 / 4 := by
          have := hw.2; norm_num at this; exact max_le this.1 this.2
        fin_cases i
        · change |w 0| ≤ 17 / 4; linarith [hw.1]
        · change |w 1| ≤ 17 / 4; exact le_trans (le_max_left _ _) hwr
        · change |w 2| ≤ 17 / 4; exact le_trans (le_max_right _ _) hwr
      have htri : |F₀_inv (h_tilde w) i - w i| ≤ |F₀_inv (h_tilde w) i| + |w i| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (F₀_inv (h_tilde w) i) (w i)
      linarith

  · 
    intro m hm B_m B_m1 cells_Bm cells_Bm1 α_m α_m_inv α_m1 α_m1_inv hCut_m hCut_m1
    intro c₁' W_m
    have hc₁'_eq : c₁' = c₁ := rfl
    let Rm : ℝ := (4 * m : ℝ)

    obtain ⟨hSub_Bm, hUnion_Bm, hInter_Bm, cells_Wm, β_sh, β_sh_inv, Pi_m, hShell⟩ :=
      shell_topology_collar_and_clamped_pa hTK hLat hMcShane hFarkas η hη
        h_tilde h_tilde_inv hCont_ht hOpen_ht hCont_inv hLeft_ht hPA_ht
        m hm B_m B_m1 cells_Bm cells_Bm1 α_m α_m_inv α_m1 α_m1_inv hCut_m hCut_m1

    have hRotXY_0 : ∀ x : R3, Nat.iterate rot90Once 0 x = x := fun _ => rfl
    have hRotXY_1 : ∀ x : R3, Nat.iterate rot90Once 1 x = rot90Once x := fun _ => rfl
    have hRotXY_2 : ∀ x : R3, Nat.iterate rot90Once 2 x = rot90Once (rot90Once x) := fun _ => rfl
    have hRotXY_3 : ∀ x : R3,
        Nat.iterate rot90Once 3 x = rot90Once (rot90Once (rot90Once x)) := fun _ => rfl
    have hRot2D_0 : ∀ p : ℝ × ℝ, Nat.iterate rot2DOnce 0 p = p := fun _ => rfl
    have hRot2D_1 : ∀ p : ℝ × ℝ, Nat.iterate rot2DOnce 1 p = rot2DOnce p := fun _ => rfl
    have hRot2D_2 : ∀ p : ℝ × ℝ, Nat.iterate rot2DOnce 2 p = rot2DOnce (rot2DOnce p) := fun _ => rfl
    have hRot2D_3 : ∀ p : ℝ × ℝ,
        Nat.iterate rot2DOnce 3 p = rot2DOnce (rot2DOnce (rot2DOnce p)) := fun _ => rfl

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
        (dsimp only [rot90Aff, rot90XY]; rw [h]; simp [rot90OnceLin, hRotXY_0, hRotXY_1, hRotXY_2, hRotXY_3])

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

    have hRot2D_left : ∀ (k : ℕ) (p : ℝ × ℝ), rot2DXY (4 - k % 4) (rot2DXY k p) = p := by
      intro k p
      have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hmod with h | h | h | h
      · have h' : (4 - k % 4) % 4 = 0 := by omega
        dsimp only [rot2DXY]; rw [h', h, hRot2D_0, hRot2D_0]
      · have h' : (4 - k % 4) % 4 = 3 := by omega
        dsimp only [rot2DXY]; rw [h', h, hRot2D_1, hRot2D_3]
        ext <;> dsimp [rot2DOnce] <;> ring
      · have h' : (4 - k % 4) % 4 = 2 := by omega
        dsimp only [rot2DXY]; rw [h', h, hRot2D_2, hRot2D_2]
        ext <;> dsimp [rot2DOnce] <;> ring
      · have h' : (4 - k % 4) % 4 = 1 := by omega
        dsimp only [rot2DXY]; rw [h', h, hRot2D_3, hRot2D_1]
        ext <;> dsimp [rot2DOnce] <;> ring

    have hRot_12 : ∀ (k : ℕ) (x : R3),
        ((rot90XY k x) 1, (rot90XY k x) 2) = rot2DXY k (x 1, x 2) := by
      intro k x
      have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hmod with h | h | h | h <;>
        (dsimp only [rot90XY, rot2DXY]; rw [h];
         simp [hRotXY_0, hRotXY_1, hRotXY_2, hRotXY_3, hRot2D_0, hRot2D_1, hRot2D_2, hRot2D_3,
           rot90Once, rot2DOnce, BraidClosure.mkR3])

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

    have hRot2D_diff : ∀ (k : ℕ) (p q : ℝ × ℝ) {b : ℝ},
        |p.1 - q.1| ≤ b → |p.2 - q.2| ≤ b →
        |(rot2DXY k p).1 - (rot2DXY k q).1| ≤ b ∧ |(rot2DXY k p).2 - (rot2DXY k q).2| ≤ b := by
      intro k p q b h1 h2
      have hneg1 : |-p.1 - -q.1| = |p.1 - q.1| := by
        have : -p.1 - -q.1 = -(p.1 - q.1) := by ring
        rw [this, abs_neg]
      have hneg2 : |-p.2 - -q.2| = |p.2 - q.2| := by
        have : -p.2 - -q.2 = -(p.2 - q.2) := by ring
        rw [this, abs_neg]
      have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hmod with h | h | h | h
      · dsimp only [rot2DXY]; rw [h, hRot2D_0, hRot2D_0]; exact ⟨h1, h2⟩
      · dsimp only [rot2DXY]; rw [h, hRot2D_1, hRot2D_1]; dsimp [rot2DOnce]
        exact ⟨by linarith [hneg2], h1⟩
      · dsimp only [rot2DXY]; rw [h, hRot2D_2, hRot2D_2]; dsimp [rot2DOnce]
        exact ⟨by linarith [hneg1], by linarith [hneg2]⟩
      · dsimp only [rot2DXY]; rw [h, hRot2D_3, hRot2D_3]; dsimp [rot2DOnce]
        rw [neg_neg, neg_neg]
        exact ⟨h2, by linarith [hneg1]⟩

    have hRot_cont : ∀ k : ℕ, Continuous (rot90XY k) := by
      intro k
      have hEq : rot90XY k = ⇑(rot90Aff k) := by funext x; exact (hRotAff_eq k x).symm
      rw [hEq]
      exact (rot90Aff k).continuous_of_finiteDimensional

    have hRotInv_img : ∀ (k : ℕ) {S : Set R3},
        (∀ k' : ℕ, ∀ x : R3, x ∈ S → rot90XY k' x ∈ S) →
        rot90XY k '' S = S := by
      intro k S hInv
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hInv k x hx
      · intro hy; exact ⟨rot90XY (4 - k % 4) y, hInv _ y hy, hRot_right k y⟩

    have hPrecompPA : ∀ (k : ℕ) {X : Set R3} {F : R3 → R3},
        (∀ k' : ℕ, ∀ x : R3, x ∈ X → rot90XY k' x ∈ X) →
        IsPiecewiseAffineMapOn X F →
        IsPiecewiseAffineMapOn X (F ∘ rot90XY k) := by
      intro k X F hInv hPA
      have hImg : (rot90Aff (4 - k % 4)) '' X = X := by
        have hEq : ⇑(rot90Aff (4 - k % 4)) = rot90XY (4 - k % 4) := funext (hRotAff_eq _)
        rw [hEq]
        exact hRotInv_img (4 - k % 4) hInv
      rw [← hImg]
      refine poly_cell_partition_restriction_and_pullback.2 X
        (rot90Aff (4 - k % 4)) (rot90Aff k) (F ∘ rot90XY k)
        (fun x => by rw [hRotAff_eq, hRotAff_eq]; exact hRot_right k x)
        (fun y => by rw [hRotAff_eq, hRotAff_eq]; exact hRot_left k y) ?_
      refine hPA_congr (fun x _ => ?_) hPA
      change F (rot90XY k (rot90Aff (4 - k % 4) x)) = F x
      rw [hRotAff_eq, hRot_right]

    have hPostcompPA : ∀ (k : ℕ) {Y : Set R3} {G : R3 → R3},
        IsPiecewiseAffineMapOn Y G →
        IsPiecewiseAffineMapOn Y (rot90XY k ∘ G) := by
      intro k Y G ⟨hCont, cells, hPart, hAff⟩
      refine ⟨(hRot_cont k).comp_continuousOn hCont, cells, hPart, fun H hH => ?_⟩
      obtain ⟨A_H, hEq⟩ := hAff H hH
      refine ⟨(rot90Aff k).comp A_H, fun y hy => ?_⟩
      change rot90XY k (G y) = (rot90Aff k) (A_H y)
      rw [hEq hy, hRotAff_eq]

    have hConjPLHomeo : ∀ (k : ℕ) {X : Set R3} {F F_inv : R3 → R3},
        (∀ k' : ℕ, ∀ x : R3, x ∈ X → rot90XY k' x ∈ X) →
        IsPLHomeoOn X (F '' X) F F_inv →
        IsPLHomeoOn X ((F ∘ rot90XY k) '' X) (F ∘ rot90XY k) (rot90XY (4 - k % 4) ∘ F_inv) := by
      intro k X F F_inv hInv hPL
      have hImg : (F ∘ rot90XY k) '' X = F '' X := by
        rw [Set.image_comp, hRotInv_img k hInv]
      rw [hImg]
      refine ⟨hPrecompPA k hInv hPL.1, hPostcompPA (4 - k % 4) hPL.2.1, ?_, ?_, ?_, ?_⟩
      · intro x hx
        exact hPL.2.2.1 (hInv k x hx)
      · intro y hy
        exact hInv (4 - k % 4) (F_inv y) (hPL.2.2.2.1 hy)
      · intro x hx
        change rot90XY (4 - k % 4) (F_inv (F (rot90XY k x))) = x
        rw [hPL.2.2.2.2.1 (rot90XY k x) (hInv k x hx), hRot_left]
      · intro y hy
        change F (rot90XY k (rot90XY (4 - k % 4) (F_inv y))) = y
        rw [hRot_right, hPL.2.2.2.2.2 y hy]

    have hCut_rot : ∀ (k : ℕ) (M : ℕ) (B : Set R3) (cells : List PolyCell3) (α α_inv : R3 → R3),
        IsOneHandleTightAnnulusCut η h_tilde h_tilde_inv M B cells α α_inv →
        IsOneHandleTightAnnulusCut η (h_tilde ∘ rot90XY k) (rot90XY (4 - k % 4) ∘ h_tilde_inv)
          M B cells (α ∘ rot90XY k) (rot90XY (4 - k % 4) ∘ α_inv) := by
      intro k M B cells α α_inv hC
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hC
      have hInv_core : ∀ R : ℝ, ∀ k' : ℕ, ∀ x : R3,
          x ∈ oneHandleCoreDom c₁ R → rot90XY k' x ∈ oneHandleCoreDom c₁ R := by
        intro R k' x ⟨hx0, hxr⟩
        exact ⟨by rw [hRot_0]; exact hx0, by rw [hRot_max]; exact hxr⟩
      have hInv_ann : ∀ k' : ℕ, ∀ x : R3,
          x ∈ oneHandleAnnCollarDom c₁ δ_x (4 * M : ℝ) (1 / 8) →
          rot90XY k' x ∈ oneHandleAnnCollarDom c₁ δ_x (4 * M : ℝ) (1 / 8) := by
        intro k' x ⟨hx0, hlo, hhi⟩
        exact ⟨by rw [hRot_0]; exact hx0, by rw [hRot_max]; exact hlo, by rw [hRot_max]; exact hhi⟩
      dsimp only [IsOneHandleTightAnnulusCut]
      refine ⟨h1, h2, ?_, ?_, ?_, ?_, ?_, ?_,
        hConjPLHomeo k hInv_ann h9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Set.image_comp, hRotInv_img k (hInv_core _)]; exact h3
      · rw [Set.image_comp, hRotInv_img k (hInv_core _)]; exact h4
      · rw [Set.image_comp, hRotInv_img k]
        · exact h5
        · rintro k' x ⟨hx0, hxr⟩
          exact ⟨by rwa [hRot_0], by rwa [hRot_max]⟩
      · intro x hx0a hx0b hxr
        exact h6 (rot90XY k x) (by rwa [hRot_0]) (by rwa [hRot_0]) (by rwa [hRot_max])
      · intro x hx0a hx0b
        have h := h7 (rot90XY k x) (by rwa [hRot_0]) (by rwa [hRot_0])
        rwa [hRot_max] at h
      · intro y hy hc
        change c₁ - δ_x ≤ |(rot90XY (4 - k % 4) (h_tilde_inv y)) 0| at hc
        rw [hRot_0] at hc
        change max (|(rot90XY (4 - k % 4) (h_tilde_inv y)) 1|)
          (|(rot90XY (4 - k % 4) (h_tilde_inv y)) 2|) ≤ (4 * M : ℝ)
        rw [hRot_max]
        exact h8 y hy hc
      · rw [Set.image_comp, hRotInv_img k hInv_ann, Set.image_comp, hRotInv_img k]
        · exact h10
        · rintro k' x ⟨hx0, hlo, hhi⟩
          exact ⟨by rwa [hRot_0], by rwa [hRot_max], by rwa [hRot_max]⟩
      · intro x hx hc
        exact h11 (rot90XY k x) (hInv_ann k x hx) (by rwa [hRot_0])
      · intro x hx hc
        change |(rot90XY (4 - k % 4) (h_tilde_inv (α (rot90XY k x)))) 0| < c₁ - δ_x
        rw [hRot_0]
        exact h12 (rot90XY k x) (hInv_ann k x hx) (by rwa [hRot_0])
      · intro x hx hc
        change |(rot90XY (4 - k % 4) (h_tilde_inv (α (rot90XY k x)))) 0| < c₁
        rw [hRot_0]
        exact h13 (rot90XY k x) (hInv_ann k x hx) (by rwa [hRot_0])
      · intro x hx hc
        have h := h14 (rot90XY k x) (hInv_ann k x hx) (by rwa [hRot_0])
        rwa [hRot_max] at h
      · intro x hx hc hxr
        exact h15 (rot90XY k x) (hInv_ann k x hx) (by rwa [hRot_0]) (by rwa [hRot_max])
      · intro x hx hc
        exact h16 (rot90XY k x) (hInv_ann k x hx) (by rwa [hRot_0])
      · rw [Set.image_comp, hRotInv_img k]
        · rw [Set.image_comp, hRotInv_img k]
          · exact h17
          · rintro k' x ⟨hx0, hxr⟩
            exact ⟨by rwa [hRot_0], by rwa [hRot_max]⟩
        · rintro k' x ⟨hx0, hxr⟩
          exact ⟨by rwa [hRot_0], by rwa [hRot_max]⟩
      · intro x hx
        have hu := h18 (rot90XY k x) (hInv_ann k x hx)
        let w := h_tilde_inv (α (rot90XY k x))
        let u := rot90XY k x
        have hx_eq : x = rot90XY (4 - k % 4) u := (hRot_left k x).symm
        change |(rot90XY (4 - k % 4) w) 0 - x 0| ≤ 2 ∧
          |(rot90XY (4 - k % 4) w) 1 - x 1| ≤ 1 / 4 ∧
          |(rot90XY (4 - k % 4) w) 2 - x 2| ≤ 1 / 4
        have h0_eq : (rot90XY (4 - k % 4) w) 0 = w 0 := hRot_0 _ w
        have xu0_eq : x 0 = u 0 := by rw [hx_eq, hRot_0]
        rw [h0_eq, xu0_eq]
        have hd := hRot2D_diff (4 - k % 4) (w 1, w 2) (u 1, u 2) hu.2.1 hu.2.2
        have hw12 := hRot_12 (4 - k % 4) w
        have hu12 := hRot_12 (4 - k % 4) u
        rw [← hx_eq] at hu12
        have hw1 : (rot2DXY (4 - k % 4) (w 1, w 2)).1 = (rot90XY (4 - k % 4) w) 1 :=
          (congrArg Prod.fst hw12).symm
        have hw2 : (rot2DXY (4 - k % 4) (w 1, w 2)).2 = (rot90XY (4 - k % 4) w) 2 :=
          (congrArg Prod.snd hw12).symm
        have hx1 : (rot2DXY (4 - k % 4) (u 1, u 2)).1 = x 1 :=
          (congrArg Prod.fst hu12).symm
        have hx2 : (rot2DXY (4 - k % 4) (u 1, u 2)).2 = x 2 :=
          (congrArg Prod.snd hu12).symm
        rw [hw1, hx1] at hd
        rw [hw2, hx2] at hd
        exact ⟨hu.1, hd.1, hd.2⟩

    have hWm_rot_eq : ∀ k : ℕ,
        B_m1 \ (interior B_m ∪
          (h_tilde ∘ rot90XY k) '' {x : R3 | |x 0| = c₁ ∧ max (|x 1|) (|x 2|) < Rm}) = W_m := by
      intro k
      dsimp only [W_m, hc₁'_eq, Rm]
      rw [Set.image_comp, hRotInv_img k]
      rintro k' x ⟨hx0, hxr⟩
      exact ⟨by rwa [hRot_0], by rwa [hRot_max]⟩

    have hShell_rot : ∀ k : ℕ,
        IsShellCollarAndClampedPA η (h_tilde ∘ rot90XY k) (rot90XY (4 - k % 4) ∘ h_tilde_inv)
          m B_m B_m1 (α_m ∘ rot90XY k) (α_m1 ∘ rot90XY k) cells_Wm
          (β_sh ∘ rot90XY k) (rot90XY (4 - k % 4) ∘ β_sh_inv)
          (rot2DXY (4 - k % 4) ∘ Pi_m) := by
      intro k
      obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14,
          hs15, hs16, hs17, hs18, hs19⟩ := hShell
      have hInv_two : ∀ k' : ℕ, ∀ x : R3,
          x ∈ shellCollarTwoDom c₁ δ_x Rm → rot90XY k' x ∈ shellCollarTwoDom c₁ δ_x Rm := by
        intro k' x ⟨h0, h1, h2, h3⟩
        refine ⟨by rwa [hRot_0], by rwa [hRot_max], by rwa [hRot_max], ?_⟩
        simpa only [hRot_0, hRot_max] using h3
      have hInv_sh : ∀ k' : ℕ, ∀ x : R3,
          x ∈ shellCollarDom c₁ δ_x Rm → rot90XY k' x ∈ shellCollarDom c₁ δ_x Rm := by
        intro k' x ⟨⟨h0, h1, h2⟩, h3⟩
        refine ⟨⟨by rwa [hRot_0], by rwa [hRot_max], by rwa [hRot_max]⟩, ?_⟩
        simpa only [hRot_0, hRot_max] using h3
      have hInv_in : ∀ k' : ℕ, ∀ x : R3,
          x ∈ shellCollarInnerDom c₁ δ_x Rm → rot90XY k' x ∈ shellCollarInnerDom c₁ δ_x Rm := by
        intro k' x ⟨⟨h0, h1, h2⟩, h3⟩
        refine ⟨⟨by rwa [hRot_0], by rwa [hRot_max], by rwa [hRot_max]⟩, ?_⟩
        simpa only [hRot_0, hRot_max] using h3
      dsimp only [IsShellCollarAndClampedPA]
      rw [hWm_rot_eq k]
      have hImg_two : (β_sh ∘ rot90XY k) '' shellCollarTwoDom c₁ δ_x Rm =
          β_sh '' shellCollarTwoDom c₁ δ_x Rm := by
        rw [Set.image_comp, hRotInv_img k hInv_two]
      have hImg_sh : (β_sh ∘ rot90XY k) '' shellCollarDom c₁ δ_x Rm =
          β_sh '' shellCollarDom c₁ δ_x Rm := by
        rw [Set.image_comp, hRotInv_img k hInv_sh]
      refine ⟨hs1, hs2, hs3, ?_, hConjPLHomeo k hInv_two hs5, hConjPLHomeo k hInv_sh hs6,
        by rw [hImg_two, hImg_sh]; exact hs7,
        by rw [hImg_sh]; exact hs8,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Set.image_comp, hRotInv_img k]
        · rw [Set.image_comp, hRotInv_img k]
          · rw [Set.image_comp, hRotInv_img k]
            · exact hs4
            · rintro k' x ⟨hx0, hlo, hhi⟩
              exact ⟨by rwa [hRot_0], by rwa [hRot_max], by rwa [hRot_max]⟩
          · rintro k' x ⟨hx0, hxr⟩
            exact ⟨by rwa [hRot_0], by rwa [hRot_max]⟩
        · rintro k' x ⟨hx0, hxr⟩
          exact ⟨by rwa [hRot_0], by rwa [hRot_max]⟩
      · intro x hx hc
        exact hs9 (rot90XY k x) (hInv_two k x hx) (by rwa [hRot_0])
      · intro x hx hc hxr
        exact hs10 (rot90XY k x) (hInv_two k x hx) (by rwa [hRot_0]) (by rwa [hRot_max])
      · intro x hx hc hxr
        exact hs11 (rot90XY k x) (hInv_two k x hx) (by rwa [hRot_0]) (by rwa [hRot_max])
      · intro x hx hc
        exact hs12 (rot90XY k x) (hInv_sh k x hx) (by rwa [hRot_0])
      · intro x hx hxr
        exact hs13 (rot90XY k x) (hInv_sh k x hx) (by rwa [hRot_max])
      · intro x hx hxr
        exact hs14 (rot90XY k x) (hInv_sh k x hx) (by rwa [hRot_max])
      · intro x hx
        have h := hs15 (rot90XY k x) (hInv_sh k x hx)
        rw [hRot_0, hRot_max] at h
        exact h
      · have hr : (4 - k % 4) % 4 = 0 ∨ (4 - k % 4) % 4 = 1 ∨
            (4 - k % 4) % 4 = 2 ∨ (4 - k % 4) % 4 = 3 := by omega
        rcases hr with hr | hr | hr | hr
        · simp only [Function.comp_apply, rot2DXY, hr, hRot2D_0]; exact hs16
        · simp only [Function.comp_apply, rot2DXY, hr, hRot2D_1, rot2DOnce]; exact hGPA_neg hs17
        · simp only [Function.comp_apply, rot2DXY, hr, hRot2D_2, rot2DOnce]; exact hGPA_neg hs16
        · simp only [Function.comp_apply, rot2DXY, hr, hRot2D_3, rot2DOnce, neg_neg]; exact hs17
      · have hr : (4 - k % 4) % 4 = 0 ∨ (4 - k % 4) % 4 = 1 ∨
            (4 - k % 4) % 4 = 2 ∨ (4 - k % 4) % 4 = 3 := by omega
        rcases hr with hr | hr | hr | hr
        · simp only [Function.comp_apply, rot2DXY, hr, hRot2D_0]; exact hs17
        · simp only [Function.comp_apply, rot2DXY, hr, hRot2D_1, rot2DOnce]; exact hs16
        · simp only [Function.comp_apply, rot2DXY, hr, hRot2D_2, rot2DOnce]; exact hGPA_neg hs17
        · simp only [Function.comp_apply, rot2DXY, hr, hRot2D_3, rot2DOnce, neg_neg]
          exact hGPA_neg hs16
      · intro x hx
        change rot2DXY (4 - k % 4) (Pi_m (β_sh (rot90XY k x))) = (x 1, x 2)
        rw [hs18 (rot90XY k x) (hInv_in k x hx), hRot_12 k x, hRot2D_left]
      · intro z hz
        obtain ⟨hd1, hd2⟩ := hs19 z hz
        let w := h_tilde_inv z
        have hd := hRot2D_diff (4 - k % 4) (Pi_m z) (w 1, w 2) hd1 hd2
        have hw12 := hRot_12 (4 - k % 4) w
        have hw1 : (rot2DXY (4 - k % 4) (w 1, w 2)).1 = (rot90XY (4 - k % 4) w) 1 :=
          (congrArg Prod.fst hw12).symm
        have hw2 : (rot2DXY (4 - k % 4) (w 1, w 2)).2 = (rot90XY (4 - k % 4) w) 2 :=
          (congrArg Prod.snd hw12).symm
        rw [hw1, hw2] at hd
        exact hd

    have hSlab_each : ∀ (s : Fin 4) (j : Fin (2 * m)),
        ∃ G_east : R3 → R3,
          IsEastMeridionalWideSlab η (h_tilde ∘ rot90XY s.val) m W_m
            (α_m ∘ rot90XY s.val) (α_m1 ∘ rot90XY s.val)
            (-Rm + (4 * j.val : ℝ) + 2) G_east := by
      intro s j
      have hUniv_s : (h_tilde ∘ rot90XY s.val) '' Set.univ = h_tilde '' Set.univ := by
        rw [Set.image_comp, hRotInv_img s.val (fun _ _ _ => Set.mem_univ _)]
      have hOpen_s : IsOpen ((h_tilde ∘ rot90XY s.val) '' Set.univ) := by
        rw [hUniv_s]; exact hOpen_ht
      have hContInv_s : ContinuousOn (rot90XY (4 - s.val % 4) ∘ h_tilde_inv)
          ((h_tilde ∘ rot90XY s.val) '' Set.univ) := by
        rw [hUniv_s]
        exact (hRot_cont _).comp_continuousOn hCont_inv
      have hLeft_s : ∀ x : R3,
          (rot90XY (4 - s.val % 4) ∘ h_tilde_inv) ((h_tilde ∘ rot90XY s.val) x) = x := by
        intro x
        change rot90XY (4 - s.val % 4) (h_tilde_inv (h_tilde (rot90XY s.val x))) = x
        rw [hLeft_ht, hRot_left]
      have hPA_ht_s : ∀ N : ℕ, 1 ≤ N →
          IsPiecewiseAffineMapOn
            {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N : ℝ) ∧ |x 2| ≤ (N : ℝ)}
            (h_tilde ∘ rot90XY s.val) := by
        intro N hN
        refine hPrecompPA s.val (fun k' x ⟨h0a, h0b, h1, h2⟩ => ?_) (hPA_ht N hN)
        exact ⟨by rwa [hRot_0], by rwa [hRot_0],
          max_le_iff.mp (by rw [hRot_max]; exact max_le h1 h2)⟩
      have hj_lo : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
      have hj_hi : ((j.val + 1 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
        exact_mod_cast (by omega : j.val + 1 ≤ 2 * m)
      push_cast at hj_hi
      have hcj : |-Rm + (4 * j.val : ℝ) + 2| ≤ (4 * m : ℝ) - 2 := by
        dsimp [Rm]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hRes := east_meridional_dehn_slab_cut _hLoop hPAOpen hTK hLat hBandConc
        η hη (h_tilde ∘ rot90XY s.val) (rot90XY (4 - s.val % 4) ∘ h_tilde_inv)
        (hCont_ht.comp (hRot_cont s.val)) hOpen_s hContInv_s hLeft_s hPA_ht_s
        m hm B_m B_m1 cells_Bm cells_Bm1 cells_Wm
        (α_m ∘ rot90XY s.val) (rot90XY (4 - s.val % 4) ∘ α_m_inv)
        (α_m1 ∘ rot90XY s.val) (rot90XY (4 - s.val % 4) ∘ α_m1_inv)
        (β_sh ∘ rot90XY s.val) (rot90XY (4 - s.val % 4) ∘ β_sh_inv)
        (rot2DXY (4 - s.val % 4) ∘ Pi_m)
        (-Rm + (4 * j.val : ℝ) + 2)
        (hCut_rot s.val m B_m cells_Bm α_m α_m_inv hCut_m)
        (hCut_rot s.val (m + 1) B_m1 cells_Bm1 α_m1 α_m1_inv hCut_m1)
        (hShell_rot s.val) hcj
      dsimp only at hRes
      rwa [hWm_rot_eq s.val] at hRes

    choose G_east hG_east using hSlab_each
    let G_slab : Fin 4 → Fin (2 * m) → R3 → R3 :=
      fun s j y => G_east s j (rot90XY (4 - s.val % 4) y)

    have hSlabs : ∀ (s : Fin 4) (j : Fin (2 * m)),
        IsEastMeridionalWideSlab η (h_tilde ∘ rot90XY s.val) m W_m
          (α_m ∘ rot90XY s.val) (α_m1 ∘ rot90XY s.val)
          (-Rm + (4 * j.val : ℝ) + 2)
          (fun x => G_slab s j (rot90XY s.val x)) := by
      intro s j
      have hFunEq : (fun x => G_slab s j (rot90XY s.val x)) = G_east s j := by
        funext x
        dsimp [G_slab]
        rw [hRot_left]
      rw [hFunEq]
      exact hG_east s j

    obtain ⟨F_m, F_m_inv, hPL_Fm, hEnd_Fm, hIn_Fm, hOut_Fm, hDrift_Fm⟩ :=
      shell_post_cut_eight_m_balls_schoenflies_fill _hSchoenflies hPAOpen hTK hLat hFarkas.1
        η hη h_tilde h_tilde_inv hCont_ht hOpen_ht hCont_inv hLeft_ht hPA_ht
        m hm B_m B_m1 cells_Bm cells_Bm1 cells_Wm
        α_m α_m_inv α_m1 α_m1_inv β_sh β_sh_inv Pi_m G_slab
        hCut_m hCut_m1 hShell hSlabs

    have hRm4 : (4 * (m + 1) : ℝ) = Rm + 4 := by dsimp [Rm]; push_cast; ring
    refine ⟨hShell.1, hSub_Bm, hUnion_Bm, hInter_Bm, F_m, F_m_inv, ?_, ?_, ?_, ?_, hDrift_Fm⟩
    · rw [hc₁'_eq, hRm4]; exact hPL_Fm
    · intro x hx hx0
      rw [hc₁'_eq, hRm4] at hx
      exact hEnd_Fm x hx hx0
    · intro x hx hxr
      rw [hc₁'_eq, hRm4] at hx
      exact hIn_Fm x hx hxr
    · intro x hx hxr
      rw [hc₁'_eq, hRm4] at hx
      rw [hRm4] at hxr
      exact hOut_Fm x hx hxr


theorem one_handle_pl_straightening : ∀ (η : ℝ), η ∈ Set.Ioo (0 : ℝ) (1 / 2) →
    ∀ (h h_inv : R3 → R3),
      Continuous h →
      Continuous h_inv →
      (∀ x : R3, h_inv (h x) = x) →
      (∀ y : R3, h (h_inv y) = y) →
      IsPiecewiseAffineMapOn (oneHandleEndCollar η 2) h →
      ∃ (h' h'_inv : R3 → R3) (E : ℝ × R3 → R3),
        Continuous h' ∧
        Continuous h'_inv ∧
        (∀ x : R3, h'_inv (h' x) = x) ∧
        (∀ y : R3, h' (h'_inv y) = y) ∧
        (∀ x : R3, x ∉ oneHandleOpen (1 - η / 2) 2 → h' x = h x) ∧
        IsPiecewiseAffineMapOn (oneHandleBox 1 1) h' ∧
        Continuous E ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, Function.Injective (fun x => E (s, x))) ∧
        (∀ x : R3, E (0, x) = h x) ∧
        (∀ x : R3, E (1, x) = h' x) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : R3, x ∉ oneHandleOpen (1 - η / 2) 2 → E (s, x) = h x) :=
by
  classical
  intro η hη h h_inv hCont_h hCont_hinv hLeft_h hRight_h hPA_collar
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2
  let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
  let δ_x : ℝ := η / 16
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; linarith
  have hc₁_lt : c₁ < 1 := by dsimp [c₁]; linarith
  have hδx_pos : 0 < δ_x := by dsimp [δ_x]; linarith

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  let r_xy : R3 → ℝ := fun x => max (|x 1|) (|x 2|)
  have hCont_rxy : Continuous r_xy :=
    (hCont_coord 1).abs.max (hCont_coord 2).abs
  have hrxy_nonneg : ∀ x : R3, 0 ≤ r_xy x :=
    fun x => le_trans (abs_nonneg _) (le_max_left _ _)

  obtain ⟨Ψ_rad, Ψ_rad_inv, hCont_Ψ, hContOn_Ψinv, hRange_Ψ, hCoord_Ψ,
      hLeft_Ψ, hRight_Ψ, _hId_Ψ, hPA_ht, hClose⟩ :=
    one_handle_dyadic_reparam_and_pinched_squeeze η hη h h_inv hCont_h hCont_hinv
      hLeft_h hRight_h hPA_collar

  let h_tilde : R3 → R3 := h ∘ Ψ_rad
  let h_tilde_inv : R3 → R3 := Ψ_rad_inv ∘ h_inv
  have hCont_ht : Continuous h_tilde := hCont_h.comp hCont_Ψ
  have hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x := by
    intro x
    change Ψ_rad_inv (h_inv (h (Ψ_rad x))) = x
    rw [hLeft_h, hLeft_Ψ]
  have hInj_ht : Function.Injective h_tilde :=
    Function.LeftInverse.injective hLeft_ht

  let W_tube : Set R3 := {w : R3 | |w 1| < 2 ∧ |w 2| < 2}
  have hOpen_Wtube : IsOpen W_tube :=
    (isOpen_lt (hCont_coord 1).abs continuous_const).inter
      (isOpen_lt (hCont_coord 2).abs continuous_const)
  let hHomeo : R3 ≃ₜ R3 := {
    toFun := h
    invFun := h_inv
    left_inv := hLeft_h
    right_inv := hRight_h
    continuous_toFun := hCont_h
    continuous_invFun := hCont_hinv
  }
  have hRange_ht : h_tilde '' Set.univ = h '' W_tube := by
    dsimp [h_tilde]
    rw [Set.image_comp, hRange_Ψ]
  have hOpen_ht : IsOpen (h_tilde '' Set.univ) := by
    rw [hRange_ht]
    exact hHomeo.isOpenMap W_tube hOpen_Wtube
  have hMaps_hinv_ht : Set.MapsTo h_inv (h_tilde '' Set.univ) W_tube := by
    rintro y ⟨x, _, rfl⟩
    change |(h_inv (h (Ψ_rad x))) 1| < 2 ∧ |(h_inv (h (Ψ_rad x))) 2| < 2
    rw [hLeft_h]
    exact ⟨(hCoord_Ψ x).1, (hCoord_Ψ x).2.1⟩
  have hCont_inv : ContinuousOn h_tilde_inv (h_tilde '' Set.univ) :=
    hContOn_Ψinv.comp hCont_hinv.continuousOn hMaps_hinv_ht
  have hRight_ht : ∀ y ∈ h_tilde '' Set.univ, h_tilde (h_tilde_inv y) = y := by
    intro y hy
    have hw : h_inv y ∈ W_tube := hMaps_hinv_ht hy
    change h (Ψ_rad (Ψ_rad_inv (h_inv y))) = y
    rw [hRight_Ψ (h_inv y) hw.1 hw.2, hRight_h]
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

  have hLoop : StallingsLoopDiskProp := stallings_pl_loop_thickened_disk
  have hSchoen := alexander_pl_schoenflies_ball_fill

  choose B_cut cells_cut α_cut α_cut_inv hCut_raw using
    fun m : ℕ =>
      one_handle_tight_annulus_cut hLoop η hη h_tilde h_tilde_inv
        hCont_ht hOpen_ht hCont_inv hLeft_ht hPA_ht (max m 1) (le_max_right m 1)
  have hCut : ∀ m : ℕ, 1 ≤ m →
      IsOneHandleTightAnnulusCut η h_tilde h_tilde_inv m
        (B_cut m) (cells_cut m) (α_cut m) (α_cut_inv m) := by
    intro m hm
    simpa only [max_eq_left hm] using hCut_raw m

  obtain ⟨hCoreFill_all, hShellFill_all⟩ :=
    one_handle_core_and_tight_shell_fill hLoop hSchoen η hη h_tilde h_tilde_inv
      hCont_ht hOpen_ht hCont_inv hLeft_ht hPA_ht

  let D₀ : Set R3 := oneHandleCoreDom c₁ 4
  obtain ⟨F₀, F₀_inv, hPL₀, hEnd₀, hOut₀, hDrift₀⟩ :=
    hCoreFill_all (B_cut 1) (cells_cut 1) (α_cut 1) (α_cut_inv 1) (hCut 1 le_rfl)

  let W_shell : ℕ → Set R3 := fun m =>
    B_cut (m + 1) \ (interior (B_cut m) ∪
      h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1|) (|x 2|) < (4 * m : ℝ)})
  let D_shell : ℕ → Set R3 := fun m =>
    oneHandleShellDom c₁ (4 * m : ℝ) (4 * (m + 1) : ℝ)

  have hShell_props : ∀ m : ℕ,
      let m₀ := max m 1
      IsCompact (W_shell m₀) ∧
      B_cut m₀ ⊆ B_cut (m₀ + 1) ∧
      B_cut m₀ ∪ W_shell m₀ = B_cut (m₀ + 1) ∧
      B_cut m₀ ∩ W_shell m₀ =
        α_cut m₀ '' {x : R3 | |x 0| ≤ c₁ ∧ max (|x 1|) (|x 2|) = (4 * m₀ : ℝ)} ∧
      ∃ F_m F_m_inv : R3 → R3,
        IsPLHomeoOn (D_shell m₀) (W_shell m₀) F_m F_m_inv ∧
        (∀ x ∈ D_shell m₀, |x 0| = c₁ → F_m x = h_tilde x) ∧
        (∀ x ∈ D_shell m₀, max (|x 1|) (|x 2|) = (4 * m₀ : ℝ) → F_m x = α_cut m₀ x) ∧
        (∀ x ∈ D_shell m₀, max (|x 1|) (|x 2|) = (4 * (m₀ + 1) : ℝ) → F_m x = α_cut (m₀ + 1) x) ∧
        (∀ y ∈ W_shell m₀, ∀ i : Fin 3, |F_m_inv y i - h_tilde_inv y i| ≤ 12) := by
    intro m
    exact hShellFill_all (max m 1) (le_max_right m 1)
      (B_cut (max m 1)) (B_cut (max m 1 + 1))
      (cells_cut (max m 1)) (cells_cut (max m 1 + 1))
      (α_cut (max m 1)) (α_cut_inv (max m 1))
      (α_cut (max m 1 + 1)) (α_cut_inv (max m 1 + 1))
      (hCut (max m 1) (le_max_right m 1))
      (hCut (max m 1 + 1) (by omega))

  choose F_sh F_sh_inv hShell_F using fun m : ℕ => (hShell_props m).2.2.2.2

  have hShell_clean : ∀ m : ℕ, 1 ≤ m →
      IsCompact (W_shell m) ∧
      B_cut m ⊆ B_cut (m + 1) ∧
      B_cut m ∪ W_shell m = B_cut (m + 1) ∧
      B_cut m ∩ W_shell m =
        α_cut m '' {x : R3 | |x 0| ≤ c₁ ∧ max (|x 1|) (|x 2|) = (4 * m : ℝ)} ∧
      IsPLHomeoOn (D_shell m) (W_shell m) (F_sh m) (F_sh_inv m) ∧
      (∀ x ∈ D_shell m, |x 0| = c₁ → F_sh m x = h_tilde x) ∧
      (∀ x ∈ D_shell m, max (|x 1|) (|x 2|) = (4 * m : ℝ) → F_sh m x = α_cut m x) ∧
      (∀ x ∈ D_shell m, max (|x 1|) (|x 2|) = (4 * (m + 1) : ℝ) → F_sh m x = α_cut (m + 1) x) ∧
      (∀ y ∈ W_shell m, ∀ i : Fin 3, |F_sh_inv m y i - h_tilde_inv y i| ≤ 12) := by
    intro m hm
    have h1 := (hShell_props m).1
    have h2 := (hShell_props m).2.1
    have h3 := (hShell_props m).2.2.1
    have h4 := (hShell_props m).2.2.2.1
    have h5 := hShell_F m
    simp only [max_eq_left hm] at h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2⟩

  have hMono_B : ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → m₁ ≤ m₂ → B_cut m₁ ⊆ B_cut m₂ := by
    intro m₁ m₂ hm₁ hle
    induction hle with
    | refl => exact Set.Subset.rfl
    | @step k hmk ih =>
      exact Set.Subset.trans ih (hShell_clean k (le_trans hm₁ hmk)).2.1

  have hDisj_BW : ∀ m : ℕ, 2 ≤ m → Disjoint (B_cut (m - 1)) (W_shell m) := by
    intro m hm2
    rw [Set.disjoint_left]
    intro y hy_prev hy_W
    have hm1 : 1 ≤ m - 1 := by omega
    have hm : 1 ≤ m := by omega
    have hy_core : y ∈ h_tilde '' oneHandleCoreDom c₁ ((4 * (m - 1 : ℕ) : ℝ) + 1 / 4) :=
      (hCut (m - 1) hm1).2.2.2.1 hy_prev
    rcases hy_core with ⟨x, ⟨hx0, hxr⟩, rfl⟩
    have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      have h_add : (m - 1 : ℕ) + 1 = m := by omega
      have h_real : (((m - 1 : ℕ) + 1 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast h_add
      push_cast at h_real
      linarith
    have hxr_lt : max (|x 1|) (|x 2|) < (4 * m : ℝ) - 1 / 16 := by
      rw [hm_cast] at hxr
      linarith
    rcases lt_or_eq_of_le hx0 with hx0_lt | hx0_eq
    · have hy_int : h_tilde x ∈ interior (B_cut m) :=
        (hCut m hm).2.2.2.2.1 ⟨x, ⟨hx0_lt, hxr_lt⟩, rfl⟩
      exact hy_W.2 (Or.inl hy_int)
    · have hy_cap : h_tilde x ∈
          h_tilde '' {u : R3 | |u 0| = c₁ ∧ max (|u 1|) (|u 2|) < (4 * m : ℝ)} :=
        ⟨x, ⟨hx0_eq, by linarith⟩, rfl⟩
      exact hy_W.2 (Or.inr hy_cap)

  have hAgree_B1_W1 : ∀ y ∈ B_cut 1 ∩ W_shell 1, F₀_inv y = F_sh_inv 1 y := by
    intro y hy
    have hy_inter : y ∈ α_cut 1 '' {x : R3 | |x 0| ≤ c₁ ∧ max (|x 1|) (|x 2|) = (4 * (1 : ℕ) : ℝ)} := by
      rwa [← (hShell_clean 1 le_rfl).2.2.2.1]
    rcases hy_inter with ⟨x, ⟨hx0, hxr⟩, rfl⟩
    have hxr4 : max (|x 1|) (|x 2|) = 4 := by norm_num at hxr; exact hxr
    have hx_D0 : x ∈ D₀ := ⟨hx0, le_of_eq hxr4⟩
    have hx_D1 : x ∈ D_shell 1 := ⟨hx0, by norm_num [hxr4], by norm_num [hxr4]⟩
    have hF0_eq : F₀ x = α_cut 1 x := hOut₀ x hx_D0 hxr4
    have hF1_eq : F_sh 1 x = α_cut 1 x := (hShell_clean 1 le_rfl).2.2.2.2.2.2.1 x hx_D1 hxr
    calc F₀_inv (α_cut 1 x) = F₀_inv (F₀ x) := by rw [hF0_eq]
      _ = x := hPL₀.2.2.2.2.1 x hx_D0
      _ = F_sh_inv 1 (F_sh 1 x) := ((hShell_clean 1 le_rfl).2.2.2.2.1.2.2.2.2.1 x hx_D1).symm
      _ = F_sh_inv 1 (α_cut 1 x) := by rw [hF1_eq]

  have hAgree_Wm_Wm1 : ∀ m : ℕ, 1 ≤ m → ∀ y ∈ W_shell m ∩ W_shell (m + 1),
      F_sh_inv m y = F_sh_inv (m + 1) y := by
    intro m hm y ⟨hy_m, hy_m1⟩
    have hm1 : 1 ≤ m + 1 := by omega
    have hy_Bm1 : y ∈ B_cut (m + 1) := hy_m.1
    have hy_inter : y ∈ α_cut (m + 1) ''
        {x : R3 | |x 0| ≤ c₁ ∧ max (|x 1|) (|x 2|) = (4 * (m + 1 : ℕ) : ℝ)} := by
      rw [← (hShell_clean (m + 1) hm1).2.2.2.1]
      exact ⟨hy_Bm1, hy_m1⟩
    rcases hy_inter with ⟨x, ⟨hx0, hxr⟩, rfl⟩
    have hxr' : max (|x 1|) (|x 2|) = (4 * (m + 1) : ℝ) := by push_cast at hxr; exact hxr
    have hx_Dm : x ∈ D_shell m := ⟨hx0, by linarith, le_of_eq hxr'⟩
    have hx_Dm1 : x ∈ D_shell (m + 1) := ⟨hx0, le_of_eq hxr.symm, by push_cast; linarith⟩
    have hFm_eq : F_sh m x = α_cut (m + 1) x :=
      (hShell_clean m hm).2.2.2.2.2.2.2.1 x hx_Dm hxr'
    have hFm1_eq : F_sh (m + 1) x = α_cut (m + 1) x :=
      (hShell_clean (m + 1) hm1).2.2.2.2.2.2.1 x hx_Dm1 hxr
    calc F_sh_inv m (α_cut (m + 1) x) = F_sh_inv m (F_sh m x) := by rw [hFm_eq]
      _ = x := (hShell_clean m hm).2.2.2.2.1.2.2.2.2.1 x hx_Dm
      _ = F_sh_inv (m + 1) (F_sh (m + 1) x) :=
          ((hShell_clean (m + 1) hm1).2.2.2.2.1.2.2.2.2.1 x hx_Dm1).symm
      _ = F_sh_inv (m + 1) (α_cut (m + 1) x) := by rw [hFm1_eq]

  have hB_end_seam : ∀ M : ℕ, 1 ≤ M → ∀ y ∈ B_cut M, c₁ ≤ |h_tilde_inv y 0| →
      h_tilde (h_tilde_inv y) = y ∧ |h_tilde_inv y 0| = c₁ ∧
      max (|h_tilde_inv y 1|) (|h_tilde_inv y 2|) ≤ (4 * M : ℝ) := by
    intro M hM y hy hge
    have hy_core : y ∈ h_tilde '' oneHandleCoreDom c₁ ((4 * M : ℝ) + 1 / 4) :=
      (hCut M hM).2.2.2.1 hy
    rcases hy_core with ⟨u, ⟨hu0, _⟩, rfl⟩
    rw [hLeft_ht] at hge ⊢
    have hu0_eq : |u 0| = c₁ := le_antisymm hu0 hge
    have hcol : c₁ - δ_x ≤ |h_tilde_inv (h_tilde u) 0| := by
      rw [hLeft_ht, hu0_eq]; linarith
    have hur : max (|h_tilde_inv (h_tilde u) 1|) (|h_tilde_inv (h_tilde u) 2|) ≤ (4 * M : ℝ) :=
      (hCut M hM).2.2.2.2.2.2.2.1 (h_tilde u) hy hcol
    rw [hLeft_ht] at hur
    exact ⟨rfl, hu0_eq, hur⟩

  have hAgree_B1_end : ∀ y ∈ B_cut 1, c₁ ≤ |h_tilde_inv y 0| → F₀_inv y = h_tilde_inv y := by
    intro y hy hge
    obtain ⟨hy_eq, hu0_eq, hur⟩ := hB_end_seam 1 le_rfl y hy hge
    have hur4 : max (|h_tilde_inv y 1|) (|h_tilde_inv y 2|) ≤ 4 := by push_cast at hur; linarith
    have hu_D0 : h_tilde_inv y ∈ D₀ := ⟨le_of_eq hu0_eq, hur4⟩
    have hF0_u : F₀ (h_tilde_inv y) = y := (hEnd₀ _ hu_D0 hu0_eq).trans hy_eq
    calc F₀_inv y = F₀_inv (F₀ (h_tilde_inv y)) := by rw [hF0_u]
      _ = h_tilde_inv y := hPL₀.2.2.2.2.1 _ hu_D0

  have hAgree_Wm_end : ∀ m : ℕ, 1 ≤ m → ∀ y ∈ W_shell m, c₁ ≤ |h_tilde_inv y 0| →
      F_sh_inv m y = h_tilde_inv y := by
    intro m hm y hy hge
    have hm1 : 1 ≤ m + 1 := by omega
    obtain ⟨hy_eq, hu0_eq, hur⟩ := hB_end_seam (m + 1) hm1 y hy.1 hge
    have hur_hi : max (|h_tilde_inv y 1|) (|h_tilde_inv y 2|) ≤ (4 * (m + 1) : ℝ) := by
      push_cast at hur; exact hur
    have hur_lo : (4 * m : ℝ) ≤ max (|h_tilde_inv y 1|) (|h_tilde_inv y 2|) := by
      by_contra hlt
      rw [not_le] at hlt
      exact hy.2 (Or.inr ⟨h_tilde_inv y, ⟨hu0_eq, hlt⟩, hy_eq⟩)
    have hu_Dm : h_tilde_inv y ∈ D_shell m := ⟨le_of_eq hu0_eq, hur_lo, hur_hi⟩
    have hFm_u : F_sh m (h_tilde_inv y) = y :=
      ((hShell_clean m hm).2.2.2.2.2.1 _ hu_Dm hu0_eq).trans hy_eq
    calc F_sh_inv m y = F_sh_inv m (F_sh m (h_tilde_inv y)) := by rw [hFm_u]
      _ = h_tilde_inv y := (hShell_clean m hm).2.2.2.2.1.2.2.2.2.1 _ hu_Dm

  let m_idx : R3 → ℕ := fun x => (Int.floor (r_xy x / 4)).toNat
  let F₁ : R3 → R3 := fun x =>
    if c₁ ≤ |x 0| then h_tilde x
    else if r_xy x ≤ 4 then F₀ x
    else F_sh (m_idx x) x

  let F₁_inv : R3 → R3 := fun y =>
    if c₁ ≤ |h_tilde_inv y 0| then h_tilde_inv y
    else if hEx : ∃ m : ℕ, 1 ≤ m ∧ y ∈ B_cut m then
      let m_star := Nat.find hEx
      if m_star = 1 then F₀_inv y
      else F_sh_inv (m_star - 1) y
    else h_tilde_inv y

  have hF1_on_E : ∀ x : R3, c₁ ≤ |x 0| → F₁ x = h_tilde x := by
    intro x hx
    dsimp only [F₁]
    simp only [hx, ↓reduceIte]

  have hF1_on_D0 : ∀ x ∈ D₀, F₁ x = F₀ x := by
    intro x hx
    by_cases hc : c₁ ≤ |x 0|
    · rw [hF1_on_E x hc]
      exact (hEnd₀ x hx (le_antisymm hx.1 hc)).symm
    · have hr4 : r_xy x ≤ 4 := hx.2
      dsimp only [F₁]
      simp only [hc, hr4, ↓reduceIte]

  have hF1_on_Dsh : ∀ m : ℕ, 1 ≤ m → ∀ x ∈ D_shell m, F₁ x = F_sh m x := by
    intro m hm x hx
    rcases hx with ⟨hx0, hlo, hhi⟩
    by_cases hc : c₁ ≤ |x 0|
    · rw [hF1_on_E x hc]
      exact ((hShell_clean m hm).2.2.2.2.2.1 x ⟨hx0, hlo, hhi⟩ (le_antisymm hx0 hc)).symm
    · by_cases hr4 : r_xy x ≤ 4
      · have hm_le1 : (m : ℝ) ≤ 1 := by linarith
        have hm_eq1 : m = 1 := by exact_mod_cast le_antisymm (by exact_mod_cast hm_le1) hm
        subst hm_eq1
        have hxr_eq4 : max (|x 1|) (|x 2|) = 4 := le_antisymm hr4 (by push_cast at hlo; linarith)
        have hxr_eq4' : max (|x 1|) (|x 2|) = (4 * (1 : ℕ) : ℝ) := by norm_num [hxr_eq4]
        have hx_D0 : x ∈ D₀ := ⟨hx0, hr4⟩
        rw [hF1_on_D0 x hx_D0, hOut₀ x hx_D0 hxr_eq4,
          (hShell_clean 1 le_rfl).2.2.2.2.2.2.1 x ⟨hx0, hlo, hhi⟩ hxr_eq4']
      · dsimp only [F₁]
        simp only [hc, hr4, ↓reduceIte]
        rcases lt_or_eq_of_le hhi with hlt | heq
        · have hfl : Int.floor (r_xy x / 4) = (m : ℤ) := by
            rw [Int.floor_eq_iff]
            dsimp [r_xy]
            push_cast
            exact ⟨by linarith, by linarith⟩
          have hmidx : m_idx x = m := by
            dsimp [m_idx]; rw [hfl]; omega
          rw [hmidx]
        · have hfl : Int.floor (r_xy x / 4) = ((m + 1 : ℕ) : ℤ) := by
            rw [Int.floor_eq_iff]
            have hr_eq : r_xy x = (4 * (m + 1) : ℝ) := heq
            rw [hr_eq]
            push_cast
            exact ⟨by linarith, by linarith⟩
          have hmidx : m_idx x = m + 1 := by
            dsimp [m_idx]; rw [hfl]; omega
          rw [hmidx]
          have hm1 : 1 ≤ m + 1 := by omega
          have heq_cast : max (|x 1|) (|x 2|) = (4 * (m + 1 : ℕ) : ℝ) := by push_cast; exact heq
          have hx_Dm1 : x ∈ D_shell (m + 1) := ⟨hx0, le_of_eq heq_cast.symm, by push_cast; linarith⟩
          rw [(hShell_clean (m + 1) hm1).2.2.2.2.2.2.1 x hx_Dm1 heq_cast,
            (hShell_clean m hm).2.2.2.2.2.2.2.1 x ⟨hx0, hlo, hhi⟩ heq]

  have hF1inv_on_E : ∀ y : R3, c₁ ≤ |h_tilde_inv y 0| → F₁_inv y = h_tilde_inv y := by
    intro y hc
    dsimp only [F₁_inv]
    simp only [hc, ↓reduceIte]

  have hF1inv_on_B1 : ∀ y ∈ B_cut 1, F₁_inv y = F₀_inv y := by
    intro y hy
    by_cases hc : c₁ ≤ |h_tilde_inv y 0|
    · rw [hF1inv_on_E y hc, hAgree_B1_end y hy hc]
    · have hEx : ∃ m : ℕ, 1 ≤ m ∧ y ∈ B_cut m := ⟨1, le_rfl, hy⟩
      have hm_lo : 1 ≤ Nat.find hEx := (Nat.find_spec hEx).1
      have hm_hi : Nat.find hEx ≤ 1 := Nat.find_min' hEx ⟨le_rfl, hy⟩
      have hm_eq : Nat.find hEx = 1 := le_antisymm hm_hi hm_lo
      dsimp only [F₁_inv]
      simp only [hc, hEx, ↓reduceDIte, ↓reduceIte, hm_eq]

  have hF1inv_on_Wsh : ∀ m : ℕ, 1 ≤ m → ∀ y ∈ W_shell m, F₁_inv y = F_sh_inv m y := by
    intro m hm y hy
    by_cases hc : c₁ ≤ |h_tilde_inv y 0|
    · rw [hF1inv_on_E y hc, hAgree_Wm_end m hm y hy hc]
    · have hm1 : 1 ≤ m + 1 := by omega
      have hEx : ∃ k : ℕ, 1 ≤ k ∧ y ∈ B_cut k := ⟨m + 1, hm1, hy.1⟩
      let m_star := Nat.find hEx
      have hm_spec : 1 ≤ m_star ∧ y ∈ B_cut m_star := Nat.find_spec hEx
      have hm_hi : m_star ≤ m + 1 := Nat.find_min' hEx ⟨hm1, hy.1⟩
      have hm_lo : m ≤ m_star := by
        by_contra hlt
        rw [not_le] at hlt
        have hm2 : 2 ≤ m := by omega
        have hle_prev : m_star ≤ m - 1 := by omega
        have hy_prev : y ∈ B_cut (m - 1) := hMono_B m_star (m - 1) hm_spec.1 hle_prev hm_spec.2
        exact Set.disjoint_left.mp (hDisj_BW m hm2) hy_prev hy
      have hEval : (if m_star = 1 then F₀_inv y else F_sh_inv (m_star - 1) y) = F_sh_inv m y := by
        rcases eq_or_lt_of_le hm_hi with heq_m1 | hlt_m1
        · have hne1 : m_star ≠ 1 := by omega
          have hsub : m_star - 1 = m := by omega
          simp only [hne1, ↓reduceIte, hsub]
        · have heq_m : m_star = m := by omega
          by_cases hm_is_1 : m = 1
          · have hms1 : m_star = 1 := by omega
            simp only [hms1, ↓reduceIte]
            subst hm_is_1
            have hy_B1 : y ∈ B_cut 1 := by simpa only [heq_m] using hm_spec.2
            exact hAgree_B1_W1 y ⟨hy_B1, hy⟩
          · simp only [heq_m, hm_is_1, ↓reduceIte]
            have hlt_find : m - 1 < m_star := by omega
            have hnot_prev : ¬ (1 ≤ m - 1 ∧ y ∈ B_cut (m - 1)) := Nat.find_min hEx hlt_find
            have hy_not_prev : y ∉ B_cut (m - 1) := fun hyp => hnot_prev ⟨by omega, hyp⟩
            have hy_Bm : y ∈ B_cut m := by simpa only [heq_m] using hm_spec.2
            have hy_union : y ∈ B_cut (m - 1) ∪ W_shell (m - 1) := by
              have hU := (hShell_clean (m - 1) (by omega)).2.2.1
              have h_add : m - 1 + 1 = m := by omega
              rw [h_add] at hU
              rwa [hU]
            have hy_Wprev : y ∈ W_shell (m - 1) := by
              rcases hy_union with h1 | h2
              · exact False.elim (hy_not_prev h1)
              · exact h2
            have hAg := hAgree_Wm_Wm1 (m - 1) (by omega) y
              ⟨hy_Wprev, by simpa only [show m - 1 + 1 = m by omega] using hy⟩
            simpa only [show m - 1 + 1 = m by omega] using hAg
      dsimp only [F₁_inv]
      simp only [hc, hEx, ↓reduceDIte]
      exact hEval

  have hDom_cases : ∀ x ∈ oneHandleSlab 1,
      c₁ ≤ |x 0| ∨ x ∈ D₀ ∨ ∃ m : ℕ, 1 ≤ m ∧ x ∈ D_shell m := by
    intro x hx
    by_cases hc : c₁ ≤ |x 0|
    · exact Or.inl hc
    · have hx0 : |x 0| ≤ c₁ := le_of_not_ge hc
      by_cases hr4 : r_xy x ≤ 4
      · exact Or.inr (Or.inl ⟨hx0, hr4⟩)
      · right; right
        rw [not_le] at hr4
        let m : ℕ := m_idx x
        have hdiv_gt1 : 1 < r_xy x / 4 := by linarith
        have hfl_ge1 : (1 : ℤ) ≤ Int.floor (r_xy x / 4) :=
          Int.le_floor.mpr (by norm_num; linarith)
        have hfl_nonneg : 0 ≤ Int.floor (r_xy x / 4) := by omega
        have hm_int : (m : ℤ) = Int.floor (r_xy x / 4) := Int.toNat_of_nonneg hfl_nonneg
        have hm_ge1 : 1 ≤ m := by omega
        have hm_real : (m : ℝ) = (Int.floor (r_xy x / 4) : ℝ) := by exact_mod_cast hm_int
        have hlo : (4 * m : ℝ) ≤ r_xy x := by
          have := Int.floor_le (r_xy x / 4)
          rw [← hm_real] at this
          linarith
        have hhi : r_xy x ≤ (4 * (m + 1) : ℝ) := by
          have := Int.lt_floor_add_one (r_xy x / 4)
          rw [← hm_real] at this
          linarith
        exact ⟨m, hm_ge1, ⟨hx0, hlo, hhi⟩⟩

  have hB_decomp : ∀ M : ℕ, 1 ≤ M → ∀ y ∈ B_cut M,
      y ∈ B_cut 1 ∨ ∃ m : ℕ, 1 ≤ m ∧ m < M ∧ y ∈ W_shell m := by
    intro M hM
    induction hM with
    | refl =>
      intro y hy; exact Or.inl hy
    | @step k hk ih =>
      intro y hy
      rw [← (hShell_clean k hk).2.2.1] at hy
      rcases hy with hy_k | hy_Wk
      · rcases ih y hy_k with hB1 | ⟨m, hm1, hmk, hy_Wm⟩
        · exact Or.inl hB1
        · exact Or.inr ⟨m, hm1, by omega, hy_Wm⟩
      · exact Or.inr ⟨k, hk, by omega, hy_Wk⟩

  have hImg_cases : ∀ y ∈ h_tilde '' oneHandleSlab 1,
      c₁ ≤ |h_tilde_inv y 0| ∨ y ∈ B_cut 1 ∨ ∃ m : ℕ, 1 ≤ m ∧ y ∈ W_shell m := by
    rintro y ⟨x, hx, rfl⟩
    by_cases hc : c₁ ≤ |x 0|
    · left; rwa [hLeft_ht]
    · right
      have hx0 : |x 0| ≤ c₁ := le_of_not_ge hc
      let M₀ : ℕ := (Int.floor (r_xy x)).toNat + 1
      have hM₀_ge1 : 1 ≤ M₀ := by omega
      have hfl_nonneg : 0 ≤ Int.floor (r_xy x) := Int.floor_nonneg.mpr (hrxy_nonneg x)
      have htoNat_real : (((Int.floor (r_xy x)).toNat : ℕ) : ℝ) = (Int.floor (r_xy x) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hfl_nonneg
      have hr_lt_M0 : r_xy x < (M₀ : ℝ) := by
        dsimp [M₀]; push_cast; rw [htoNat_real]
        exact Int.lt_floor_add_one (r_xy x)
      have hM₀_real_ge1 : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_ge1
      have hr_le : max (|x 1|) (|x 2|) ≤ (4 * M₀ : ℝ) - 1 / 16 := by
        change r_xy x ≤ (4 * M₀ : ℝ) - 1 / 16
        linarith
      have hy_BM : h_tilde x ∈ B_cut M₀ :=
        (hCut M₀ hM₀_ge1).2.2.1 ⟨x, ⟨hx0, hr_le⟩, rfl⟩
      rcases hB_decomp M₀ hM₀_ge1 (h_tilde x) hy_BM with hB1 | ⟨m, hm1, _, hy_Wm⟩
      · exact Or.inl hB1
      · exact Or.inr ⟨m, hm1, hy_Wm⟩

  have hB_sub_img : ∀ M : ℕ, 1 ≤ M → B_cut M ⊆ h_tilde '' oneHandleSlab 1 := by
    intro M hM y hy
    rcases (hCut M hM).2.2.2.1 hy with ⟨u, ⟨hu0, _⟩, rfl⟩
    exact ⟨u, show |u 0| ≤ 1 by linarith, rfl⟩

  have hMaps_F₁ : Set.MapsTo F₁ (oneHandleSlab 1) (h_tilde '' oneHandleSlab 1) := by
    intro x hx
    rcases hDom_cases x hx with hc | hx0 | ⟨m, hm, hxm⟩
    · rw [hF1_on_E x hc]
      exact ⟨x, hx, rfl⟩
    · rw [hF1_on_D0 x hx0]
      exact hB_sub_img 1 le_rfl (hPL₀.2.2.1 hx0)
    · rw [hF1_on_Dsh m hm x hxm]
      exact hB_sub_img (m + 1) (by omega) (((hShell_clean m hm).2.2.2.2.1.2.2.1 hxm).1)

  have hMaps_F₁_inv : Set.MapsTo F₁_inv (h_tilde '' oneHandleSlab 1) (oneHandleSlab 1) := by
    intro y hy
    rcases hImg_cases y hy with hc | hyB1 | ⟨m, hm, hyWm⟩
    · rw [hF1inv_on_E y hc]
      rcases hy with ⟨x, hx, rfl⟩
      rwa [hLeft_ht]
    · rw [hF1inv_on_B1 y hyB1]
      have hmem : F₀_inv y ∈ D₀ := hPL₀.2.2.2.1 hyB1
      change |F₀_inv y 0| ≤ 1
      linarith [hmem.1]
    · rw [hF1inv_on_Wsh m hm y hyWm]
      have hmem : F_sh_inv m y ∈ D_shell m := (hShell_clean m hm).2.2.2.2.1.2.2.2.1 hyWm
      change |F_sh_inv m y 0| ≤ 1
      linarith [hmem.1]

  have hLeft_F₁ : ∀ x ∈ oneHandleSlab 1, F₁_inv (F₁ x) = x := by
    intro x hx
    rcases hDom_cases x hx with hc | hx0 | ⟨m, hm, hxm⟩
    · rw [hF1_on_E x hc]
      have hc' : c₁ ≤ |h_tilde_inv (h_tilde x) 0| := by rwa [hLeft_ht]
      rw [hF1inv_on_E _ hc', hLeft_ht]
    · rw [hF1_on_D0 x hx0, hF1inv_on_B1 _ (hPL₀.2.2.1 hx0)]
      exact hPL₀.2.2.2.2.1 x hx0
    · rw [hF1_on_Dsh m hm x hxm,
        hF1inv_on_Wsh m hm _ ((hShell_clean m hm).2.2.2.2.1.2.2.1 hxm)]
      exact (hShell_clean m hm).2.2.2.2.1.2.2.2.2.1 x hxm

  have hRight_F₁ : ∀ y ∈ h_tilde '' oneHandleSlab 1, F₁ (F₁_inv y) = y := by
    intro y hy
    rcases hImg_cases y hy with hc | hyB1 | ⟨m, hm, hyWm⟩
    · rw [hF1inv_on_E y hc, hF1_on_E _ hc]
      rcases hy with ⟨x, _, rfl⟩
      rw [hLeft_ht]
    · rw [hF1inv_on_B1 y hyB1, hF1_on_D0 _ (hPL₀.2.2.2.1 hyB1)]
      exact hPL₀.2.2.2.2.2 y hyB1
    · rw [hF1inv_on_Wsh m hm y hyWm,
        hF1_on_Dsh m hm _ ((hShell_clean m hm).2.2.2.2.1.2.2.2.1 hyWm)]
      exact (hShell_clean m hm).2.2.2.2.1.2.2.2.2.2 y hyWm

  have hEnd_F₁ : ∀ x ∈ oneHandleSlab 1, 1 - (3 / 4 : ℝ) * η ≤ |x 0| → F₁ x = h (Ψ_rad x) := by
    intro x _ hx0
    exact hF1_on_E x hx0

  have hDrift_F₁ : ∀ x ∈ oneHandleSlab 1, ∀ i : Fin 3,
      |F₁_inv (h (Ψ_rad x)) i - x i| ≤ 12 := by
    intro x hx i
    change |F₁_inv (h_tilde x) i - x i| ≤ 12
    have hy : h_tilde x ∈ h_tilde '' oneHandleSlab 1 := ⟨x, hx, rfl⟩
    rcases hImg_cases (h_tilde x) hy with hc | hyB1 | ⟨m, hm, hyWm⟩
    · rw [hF1inv_on_E _ hc, hLeft_ht, sub_self, abs_zero]
      norm_num
    · rw [hF1inv_on_B1 _ hyB1]
      simpa only [hLeft_ht] using hDrift₀ (h_tilde x) hyB1 i
    · rw [hF1inv_on_Wsh m hm _ hyWm]
      simpa only [hLeft_ht] using (hShell_clean m hm).2.2.2.2.2.2.2.2 (h_tilde x) hyWm i

  have hClosed_coreDom : ∀ R : ℝ, IsClosed (oneHandleCoreDom c₁ R) := by
    intro R
    exact (isClosed_le (hCont_coord 0).abs continuous_const).inter
      (isClosed_le hCont_rxy continuous_const)
  have hClosed_shellDom : ∀ m : ℕ, IsClosed (D_shell m) := by
    intro m
    exact (isClosed_le (hCont_coord 0).abs continuous_const).inter
      ((isClosed_le continuous_const hCont_rxy).inter
        (isClosed_le hCont_rxy continuous_const))

  have hContOn_coreDom : ∀ k : ℕ, ContinuousOn F₁ (oneHandleCoreDom c₁ (4 * (k + 1 : ℕ) : ℝ)) := by
    intro k
    induction k with
    | zero =>
      have hEq : oneHandleCoreDom c₁ (4 * (0 + 1 : ℕ) : ℝ) = D₀ := by
        dsimp [D₀]; norm_num
      rw [hEq]
      exact hPL₀.1.1.congr hF1_on_D0
    | succ k ih =>
      have hUnion : oneHandleCoreDom c₁ (4 * (k + 1 + 1 : ℕ) : ℝ) =
          oneHandleCoreDom c₁ (4 * (k + 1 : ℕ) : ℝ) ∪ D_shell (k + 1) := by
        ext x
        simp only [oneHandleCoreDom, D_shell, oneHandleShellDom, Set.mem_ofPred_eq, Set.mem_union]
        have hcast : (4 * (k + 1 + 1 : ℕ) : ℝ) = (4 * ((k + 1 : ℕ) + 1) : ℝ) := by push_cast; ring
        rw [hcast]
        constructor
        · rintro ⟨hx0, hxr⟩
          rcases le_total (max (|x 1|) (|x 2|)) (4 * (k + 1 : ℕ) : ℝ) with hle | hge
          · exact Or.inl ⟨hx0, hle⟩
          · exact Or.inr ⟨hx0, hge, hxr⟩
        · rintro (⟨hx0, h1⟩ | ⟨hx0, _, h2⟩)
          · exact ⟨hx0, by push_cast at h1 ⊢; linarith⟩
          · exact ⟨hx0, h2⟩
      rw [hUnion]
      have hCont_sh : ContinuousOn F₁ (D_shell (k + 1)) :=
        (hShell_clean (k + 1) (by omega)).2.2.2.2.1.1.1.congr (hF1_on_Dsh (k + 1) (by omega))
      exact ih.union_of_isClosed hCont_sh (hClosed_coreDom _) (hClosed_shellDom (k + 1))

  let E_all : Set R3 := {x : R3 | c₁ ≤ |x 0| ∧ |x 0| ≤ 1}
  have hClosed_Eall : IsClosed E_all :=
    (isClosed_le continuous_const (hCont_coord 0).abs).inter
      (isClosed_le (hCont_coord 0).abs continuous_const)
  have hContOn_Eall : ContinuousOn F₁ E_all :=
    hCont_ht.continuousOn.congr (fun x hx => hF1_on_E x hx.1)

  have hContOn_F₁ : ContinuousOn F₁ (oneHandleSlab 1) := by
    intro x₀ hx₀
    let k : ℕ := (Int.floor (r_xy x₀)).toNat
    let K_dom : Set R3 := oneHandleCoreDom c₁ (4 * (k + 1 : ℕ) : ℝ) ∪ E_all
    have hCont_K : ContinuousOn F₁ K_dom :=
      (hContOn_coreDom k).union_of_isClosed hContOn_Eall (hClosed_coreDom _) hClosed_Eall
    let U_open : Set R3 := {x : R3 | r_xy x < (4 * (k + 1 : ℕ) : ℝ)}
    have hOpen_U : IsOpen U_open := isOpen_lt hCont_rxy continuous_const
    have hk_real : (k : ℝ) = (Int.floor (r_xy x₀) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (hrxy_nonneg x₀))
    have hx₀_U : x₀ ∈ U_open := by
      change r_xy x₀ < (4 * (k + 1 : ℕ) : ℝ)
      have hlt1 := Int.lt_floor_add_one (r_xy x₀)
      rw [← hk_real] at hlt1
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast
      linarith
    have hSub_K : oneHandleSlab 1 ∩ U_open ⊆ K_dom := by
      rintro x ⟨hx_slab, hx_u⟩
      have hx0_le1 : |x 0| ≤ 1 := hx_slab
      have hxr_le : max (|x 1|) (|x 2|) ≤ (4 * (k + 1 : ℕ) : ℝ) := le_of_lt hx_u
      rcases le_total (|x 0|) c₁ with hle | hge
      · exact Or.inl ⟨hle, hxr_le⟩
      · exact Or.inr ⟨hge, hx0_le1⟩
    have hx₀_K : x₀ ∈ K_dom := hSub_K ⟨hx₀, hx₀_U⟩
    have hMem_nhds : K_dom ∈ nhdsWithin x₀ (oneHandleSlab 1) :=
      Filter.mem_of_superset (inter_mem_nhdsWithin (oneHandleSlab 1) (hOpen_U.mem_nhds hx₀_U)) hSub_K
    exact (hCont_K.continuousWithinAt hx₀_K).mono_of_mem_nhdsWithin hMem_nhds

  have hContOn_Bcut : ∀ k : ℕ, ContinuousOn F₁_inv (B_cut (k + 1)) := by
    intro k
    induction k with
    | zero =>
      exact hPL₀.2.1.1.congr hF1inv_on_B1
    | succ k ih =>
      rw [← (hShell_clean (k + 1) (by omega)).2.2.1]
      have hCont_W : ContinuousOn F₁_inv (W_shell (k + 1)) :=
        (hShell_clean (k + 1) (by omega)).2.2.2.2.1.2.1.1.congr (hF1inv_on_Wsh (k + 1) (by omega))
      exact ih.union_of_isClosed hCont_W
        (hCut (k + 1) (by omega)).1.isClosed
        (hShell_clean (k + 1) (by omega)).1.isClosed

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

  have hCompactCube : ∀ B : ℝ, 0 ≤ B → IsCompact (closedCube3 B) := by
    intro B hB
    have hClosedCube : IsClosed (closedCube3 B) := by
      have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * B)) hClosedCube ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hNorm_le_two_sup x B hB hx

  have hContOn_F₁_inv : ContinuousOn F₁_inv (h_tilde '' oneHandleSlab 1) := by
    intro y₀ hy₀
    rcases hy₀ with ⟨x₀, hx₀, rfl⟩
    let k : ℕ := (Int.floor (r_xy x₀)).toNat + 1
    let R_k : ℝ := (4 * (k + 1 : ℕ) : ℝ)
    have hRk_ge4 : (4 : ℝ) ≤ R_k := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      dsimp [R_k]; push_cast; linarith
    let E_box : Set R3 := {x : R3 | c₁ ≤ |x 0| ∧ |x 0| ≤ 1 ∧ r_xy x ≤ R_k}
    have hClosed_Ebox : IsClosed E_box :=
      (isClosed_le continuous_const (hCont_coord 0).abs).inter
        ((isClosed_le (hCont_coord 0).abs continuous_const).inter
          (isClosed_le hCont_rxy continuous_const))
    have hComp_Ebox : IsCompact E_box := by
      refine IsCompact.of_isClosed_subset (hCompactCube R_k (by linarith)) hClosed_Ebox ?_
      intro x hx i
      fin_cases i
      · change |x 0| ≤ R_k; linarith [hx.2.1]
      · change |x 1| ≤ R_k; exact le_trans (le_max_left _ _) hx.2.2
      · change |x 2| ≤ R_k; exact le_trans (le_max_right _ _) hx.2.2
    let E_img : Set R3 := h_tilde '' E_box
    have hClosed_Eimg : IsClosed E_img := (hComp_Ebox.image hCont_ht).isClosed
    have hCont_Eimg : ContinuousOn F₁_inv E_img := by
      refine (hCont_inv.mono ?_).congr ?_
      · rintro y ⟨x, _, rfl⟩; exact ⟨x, Set.mem_univ x, rfl⟩
      · rintro y ⟨x, hx, rfl⟩
        exact hF1inv_on_E (h_tilde x) (by rw [hLeft_ht]; exact hx.1)
    let K_img : Set R3 := B_cut (k + 1) ∪ E_img
    have hCont_Kimg : ContinuousOn F₁_inv K_img :=
      (hContOn_Bcut k).union_of_isClosed hCont_Eimg
        (hCut (k + 1) (by omega)).1.isClosed hClosed_Eimg
    let U_dom : Set R3 := {x : R3 | r_xy x < R_k - 1 / 16}
    have hOpen_V : IsOpen (h_tilde '' U_dom) :=
      hOpenMap_ht U_dom (isOpen_lt hCont_rxy continuous_const)
    have htoNat_real : (((Int.floor (r_xy x₀)).toNat : ℕ) : ℝ) = (Int.floor (r_xy x₀) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (hrxy_nonneg x₀))
    have hx₀_U : x₀ ∈ U_dom := by
      change r_xy x₀ < (4 * (k + 1 : ℕ) : ℝ) - 1 / 16
      have hlt1 := Int.lt_floor_add_one (r_xy x₀)
      have hk_cast : (k : ℝ) = (Int.floor (r_xy x₀) : ℝ) + 1 := by
        dsimp [k]; push_cast; rw [htoNat_real]
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by dsimp [k]; exact_mod_cast (by omega : 1 ≤ k)
      push_cast
      linarith
    have hy₀_V : h_tilde x₀ ∈ h_tilde '' U_dom := ⟨x₀, hx₀_U, rfl⟩
    have hSub_Kimg : (h_tilde '' oneHandleSlab 1) ∩ (h_tilde '' U_dom) ⊆ K_img := by
      rintro y ⟨⟨x₁, hx₁_slab, rfl⟩, ⟨x₂, hx₂_u, hEq⟩⟩
      have hx_eq : x₂ = x₁ := hInj_ht hEq
      rw [hx_eq] at hx₂_u
      have hx₁_0 : |x₁ 0| ≤ 1 := hx₁_slab
      have hx₁_r : r_xy x₁ < R_k - 1 / 16 := hx₂_u
      rcases le_total (|x₁ 0|) c₁ with hle | hge
      · left
        exact (hCut (k + 1) (by omega)).2.2.1 ⟨x₁, ⟨hle, le_of_lt hx₁_r⟩, rfl⟩
      · right
        exact ⟨x₁, ⟨hge, hx₁_0, by linarith⟩, rfl⟩
    have hy₀_Kimg : h_tilde x₀ ∈ K_img := hSub_Kimg ⟨⟨x₀, hx₀, rfl⟩, hy₀_V⟩
    have hMem_nhds : K_img ∈ nhdsWithin (h_tilde x₀) (h_tilde '' oneHandleSlab 1) :=
      Filter.mem_of_superset
        (inter_mem_nhdsWithin (h_tilde '' oneHandleSlab 1) (hOpen_V.mem_nhds hy₀_V)) hSub_Kimg
    exact (hCont_Kimg.continuousWithinAt hy₀_Kimg).mono_of_mem_nhdsWithin hMem_nhds

  have hBoxCellSet : ∀ a b : R3, polyCellSet (boxPolyCell a b) = closedBox3 a b := by
    intro a b
    ext x
    simp only [polyCellSet, boxPolyCell, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, closedBox3, Set.mem_ofPred_eq]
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

  have hPA_congr : ∀ {X : Set R3} {f g : R3 → R3},
      Set.EqOn g f X → IsPiecewiseAffineMapOn X f → IsPiecewiseAffineMapOn X g := by
    intro X f g hEq ⟨hCont, cells, hPart, hAff⟩
    refine ⟨hCont.congr hEq, cells, hPart, fun H hH => ?_⟩
    obtain ⟨A, hA⟩ := hAff H hH
    refine ⟨A, (hEq.mono ?_).trans hA⟩
    intro x hx
    rw [hPart.2.2]
    exact ⟨H, hH, hx⟩

  have hAppendPA : ∀ {X₁ X₂ : Set R3} (f : R3 → R3),
      IsClosed X₁ → IsClosed X₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPiecewiseAffineMapOn X₁ f →
      IsPiecewiseAffineMapOn X₂ f →
      IsPiecewiseAffineMapOn (X₁ ∪ X₂) f := by
    intro X₁ X₂ f hCl₁ hCl₂ hDisj ⟨hC₁, L₁, hP₁, hA₁⟩ ⟨hC₂, L₂, hP₂, hA₂⟩
    have hSub₁ : ∀ H ∈ L₁, polyCellSet H ⊆ X₁ := fun H hH x hx => by
      rw [hP₁.2.2]; exact ⟨H, hH, hx⟩
    have hSub₂ : ∀ H ∈ L₂, polyCellSet H ⊆ X₂ := fun H hH x hx => by
      rw [hP₂.2.2]; exact ⟨H, hH, hx⟩
    refine ⟨hC₁.union_of_isClosed hC₂ hCl₁ hCl₂, L₁ ++ L₂, ⟨?_, ?_, ?_⟩, ?_⟩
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
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · exact hA₁ H h1
      · exact hA₂ H h2

  let a_bot : R3 := BraidClosure.mkR3 (-1) (-1) (-1)
  let b_bot : R3 := BraidClosure.mkR3 (-c₁) 1 1
  let a_mid : R3 := BraidClosure.mkR3 (-c₁) (-1) (-1)
  let b_mid : R3 := BraidClosure.mkR3 c₁ 1 1
  let a_top : R3 := BraidClosure.mkR3 c₁ (-1) (-1)
  let b_top : R3 := BraidClosure.mkR3 1 1 1
  let B_bot : Set R3 := closedBox3 a_bot b_bot
  let B_mid : Set R3 := closedBox3 a_mid b_mid
  let B_top : Set R3 := closedBox3 a_top b_top

  have hLt_bot : ∀ i : Fin 3, a_bot i < b_bot i := by
    intro i; fin_cases i <;> simp [a_bot, b_bot, BraidClosure.mkR3] <;> linarith
  have hLt_mid : ∀ i : Fin 3, a_mid i < b_mid i := by
    intro i; fin_cases i <;> simp [a_mid, b_mid, BraidClosure.mkR3] <;> linarith
  have hLt_top : ∀ i : Fin 3, a_top i < b_top i := by
    intro i; fin_cases i <;> simp [a_top, b_top, BraidClosure.mkR3] <;> linarith

  have hPA_bot : IsPiecewiseAffineMapOn B_bot F₁ := by
    have hSub : B_bot ⊆
        {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ ((1 : ℕ) : ℝ) ∧ |x 2| ≤ ((1 : ℕ) : ℝ)} := by
      intro x hx
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      simp only [a_bot, b_bot, BraidClosure.mkR3] at h0 h1 h2
      change -1 ≤ x 0 ∧ x 0 ≤ -c₁ at h0
      change -1 ≤ x 1 ∧ x 1 ≤ 1 at h1
      change -1 ≤ x 2 ∧ x 2 ≤ 1 at h2
      have hx0_abs : |x 0| = -x 0 := abs_of_neg (by linarith)
      push_cast
      refine ⟨?_, ?_, abs_le.mpr h1, abs_le.mpr h2⟩
      · rw [hx0_abs]; dsimp [c₁] at h0; linarith
      · rw [hx0_abs]; linarith
    have hPA_ht_bot : IsPiecewiseAffineMapOn B_bot h_tilde :=
      poly_cell_partition_restriction_and_pullback.1 B_bot _ [boxPolyCell a_bot b_bot] h_tilde
        (hSingleBoxPart a_bot b_bot hLt_bot) hSub (hPA_ht 1 le_rfl)
    refine hPA_congr (fun x hx => ?_) hPA_ht_bot
    have h0 := hx 0; simp only [a_bot, b_bot, BraidClosure.mkR3] at h0
    change -1 ≤ x 0 ∧ x 0 ≤ -c₁ at h0
    exact hF1_on_E x (by linarith [neg_le_abs (x 0)])

  have hPA_top : IsPiecewiseAffineMapOn B_top F₁ := by
    have hSub : B_top ⊆
        {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ ((1 : ℕ) : ℝ) ∧ |x 2| ≤ ((1 : ℕ) : ℝ)} := by
      intro x hx
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      simp only [a_top, b_top, BraidClosure.mkR3] at h0 h1 h2
      change c₁ ≤ x 0 ∧ x 0 ≤ 1 at h0
      change -1 ≤ x 1 ∧ x 1 ≤ 1 at h1
      change -1 ≤ x 2 ∧ x 2 ≤ 1 at h2
      have hx0_abs : |x 0| = x 0 := abs_of_pos (by linarith)
      push_cast
      refine ⟨?_, ?_, abs_le.mpr h1, abs_le.mpr h2⟩
      · rw [hx0_abs]; dsimp [c₁] at h0; linarith
      · rw [hx0_abs]; exact h0.2
    have hPA_ht_top : IsPiecewiseAffineMapOn B_top h_tilde :=
      poly_cell_partition_restriction_and_pullback.1 B_top _ [boxPolyCell a_top b_top] h_tilde
        (hSingleBoxPart a_top b_top hLt_top) hSub (hPA_ht 1 le_rfl)
    refine hPA_congr (fun x hx => ?_) hPA_ht_top
    have h0 := hx 0; simp only [a_top, b_top, BraidClosure.mkR3] at h0
    change c₁ ≤ x 0 ∧ x 0 ≤ 1 at h0
    exact hF1_on_E x (by linarith [le_abs_self (x 0)])

  have hPA_mid : IsPiecewiseAffineMapOn B_mid F₁ := by
    have hSub : B_mid ⊆ D₀ := by
      intro x hx
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      simp only [a_mid, b_mid, BraidClosure.mkR3] at h0 h1 h2
      change -c₁ ≤ x 0 ∧ x 0 ≤ c₁ at h0
      change -1 ≤ x 1 ∧ x 1 ≤ 1 at h1
      change -1 ≤ x 2 ∧ x 2 ≤ 1 at h2
      exact ⟨abs_le.mpr h0, max_le (by linarith [abs_le.mpr h1]) (by linarith [abs_le.mpr h2])⟩
    have hPA_F0_mid : IsPiecewiseAffineMapOn B_mid F₀ :=
      poly_cell_partition_restriction_and_pullback.1 B_mid D₀ [boxPolyCell a_mid b_mid] F₀
        (hSingleBoxPart a_mid b_mid hLt_mid) hSub hPL₀.1
    exact hPA_congr (fun x hx => hF1_on_D0 x (hSub hx)) hPA_F0_mid

  have hDisj_bot_mid : Disjoint (interior B_bot) (interior B_mid) := by
    rw [(hIntBox a_bot b_bot hLt_bot).1, (hIntBox a_mid b_mid hLt_mid).1, Set.disjoint_left]
    intro x hxb hxm
    have h1 := (hxb 0).2; have h2 := (hxm 0).1
    change x 0 < -c₁ at h1; change -c₁ < x 0 at h2
    linarith

  have hDisj_bm_top : Disjoint (interior (B_bot ∪ B_mid)) (interior B_top) := by
    rw [(hIntBox a_top b_top hLt_top).1, Set.disjoint_left]
    intro x hxbm hxt
    have hx_in : x ∈ B_bot ∪ B_mid := interior_subset hxbm
    have h_hi : x 0 ≤ c₁ := by
      rcases hx_in with h1 | h2
      · have h0 := (h1 0).2; change x 0 ≤ -c₁ at h0; linarith
      · have h0 := (h2 0).2; change x 0 ≤ c₁ at h0; exact h0
    have h_lo : c₁ < x 0 := (hxt 0).1
    linarith

  have hBoxUnion : oneHandleBox 1 1 = (B_bot ∪ B_mid) ∪ B_top := by
    ext x
    simp only [oneHandleBox, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨hx0, hx1, hx2⟩
      rcases abs_le.mp hx0 with ⟨h0a, h0b⟩
      rcases abs_le.mp hx1 with ⟨h1a, h1b⟩
      rcases abs_le.mp hx2 with ⟨h2a, h2b⟩
      rcases le_total (x 0) (-c₁) with hle_neg | hge_neg
      · left; left
        intro i; fin_cases i <;> simp [a_bot, b_bot, BraidClosure.mkR3] <;> exact ⟨by assumption, by assumption⟩
      · rcases le_total (x 0) c₁ with hle_pos | hge_pos
        · left; right
          intro i; fin_cases i <;> simp [a_mid, b_mid, BraidClosure.mkR3] <;> exact ⟨by assumption, by assumption⟩
        · right
          intro i; fin_cases i <;> simp [a_top, b_top, BraidClosure.mkR3] <;> exact ⟨by assumption, by assumption⟩
    · have hSubBox : ∀ {a b : R3}, -1 ≤ a 0 → b 0 ≤ 1 → a 1 = -1 → b 1 = 1 → a 2 = -1 → b 2 = 1 →
          ∀ y ∈ closedBox3 a b, |y 0| ≤ 1 ∧ |y 1| ≤ 1 ∧ |y 2| ≤ 1 := by
        intro a b ha0 hb0 ha1 hb1 ha2 hb2 y hy
        have h0 := hy 0; have h1 := hy 1; have h2 := hy 2
        rw [ha1, hb1] at h1; rw [ha2, hb2] at h2
        exact ⟨abs_le.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩,
          abs_le.mpr h1, abs_le.mpr h2⟩
      rintro ((hbot | hmid) | htop)
      · exact hSubBox (by show -1 ≤ (-1 : ℝ); linarith) (by show -c₁ ≤ 1; linarith) rfl rfl rfl rfl x hbot
      · exact hSubBox (by show -1 ≤ -c₁; linarith) (by show c₁ ≤ 1; linarith) rfl rfl rfl rfl x hmid
      · exact hSubBox (by show -1 ≤ c₁; linarith) (by show (1 : ℝ) ≤ 1; linarith) rfl rfl rfl rfl x htop

  have hPA_box_F₁ : IsPiecewiseAffineMapOn (oneHandleBox 1 1) F₁ := by
    rw [hBoxUnion]
    exact hAppendPA F₁
      ((hClosedBox a_bot b_bot).union (hClosedBox a_mid b_mid))
      (hClosedBox a_top b_top)
      hDisj_bm_top
      (hAppendPA F₁ (hClosedBox a_bot b_bot) (hClosedBox a_mid b_mid) hDisj_bot_mid hPA_bot hPA_mid)
      hPA_top

  exact hClose F₁ F₁_inv 12 (by norm_num)
    hContOn_F₁ hContOn_F₁_inv hMaps_F₁ hMaps_F₁_inv
    hLeft_F₁ hRight_F₁ hEnd_F₁ hPA_box_F₁ hDrift_F₁

