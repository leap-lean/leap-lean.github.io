import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.OneHandle.Part21

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem square_tube_incompressible_pl_annulus (_hLoop : StallingsLoopDiskProp)
    (_hTK : PAOrientedToolkitProp)
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h_tilde h_tilde_inv Φ_m : R3 → R3)
    (Y_m : Set R3) (cells_Ym : List PolyCell3)
    (p : ℝ × ℝ) (r₀ δ_r : ℝ)
    (hCont_ht : Continuous h_tilde)
    (hOpen_ht : IsOpen (h_tilde '' Set.univ))
    (hCont_inv : ContinuousOn h_tilde_inv (h_tilde '' Set.univ))
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hPA_ht : ∀ N : ℕ, 1 ≤ N →
      IsPiecewiseAffineMapOn
        {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N : ℝ) ∧ |x 2| ≤ (N : ℝ)} h_tilde)
    (hComp_Y : IsCompact Y_m)
    (hPart_Y : IsPolyCellPartition Y_m cells_Ym)
    (hSub_Y : Y_m ⊆ h_tilde '' Set.univ)
    (hGPA_Φ : ∀ i : Fin 3, IsGlobalPA (fun z => Φ_m z i))
    (hδ_pos : 0 < δ_r)
    (hr₀_ge : 4 * δ_r ≤ r₀)
    (hRing_in_Y :
      let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
      let δ_x : ℝ := η / 16
      h_tilde '' {x : R3 | |x 0| ≤ c₁ + 2 * δ_x ∧
        r₀ - 2 * δ_r ≤ max (|x 1 - p.1|) (|x 2 - p.2|) ∧
        max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + 2 * δ_r} ⊆ interior Y_m)
    (hΦ_collar :
      let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
      let δ_x : ℝ := η / 16
      ∀ x : R3, c₁ - 2 * δ_x ≤ |x 0| → |x 0| ≤ c₁ + 2 * δ_x →
        r₀ - 2 * δ_r ≤ max (|x 1 - p.1|) (|x 2 - p.2|) →
        max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + 2 * δ_r →
        Φ_m (h_tilde x) = x)
    (hΦ_err : ∀ z ∈ Y_m, ∀ i : Fin 3,
      |Φ_m z i - h_tilde_inv z i| < min (η / 64) (δ_r / 4)) :
    let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
    let δ_x : ℝ := η / 16
    ∃ K : List AnnTri3,
      IsSquareTubeAnnulus h_tilde h_tilde_inv
        c₁ (c₁ - (7 / 4 : ℝ) * δ_x) (c₁ - (3 / 2 : ℝ) * δ_x) p r₀ δ_r K :=
by
  classical
  intro c₁ δ_x
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2
  let c_a : ℝ := c₁ - (7 / 4 : ℝ) * δ_x
  let c_b : ℝ := c₁ - (3 / 2 : ℝ) * δ_x
  have hδx_pos : 0 < δ_x := by dsimp [δ_x]; linarith
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; linarith
  have hr₀_pos : 0 < r₀ := by linarith
  have hc3_pos : 0 < c₁ - 3 * δ_x := by dsimp [c₁, δ_x]; linarith

  obtain ⟨hRestrPA, _⟩ := poly_cell_partition_restriction_and_pullback
  obtain ⟨hGPA_aff, hGPA_smul, hGPA_bin, _, hMcShane⟩ :=
    global_pa_lattice_and_mcshane_approx
  obtain ⟨hCollarInv, hFarkasDom⟩ := farkas_pa_extension_and_collar_inverse

  have hInj_ht : Function.Injective h_tilde := Function.LeftInverse.injective hLeft_ht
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
    rw [hEq]; exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCompactCube : ∀ B : ℝ, IsCompact (closedCube3 B) := by
    intro B; let M : ℝ := max B 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M)) (hClosedCube B) ?_
    intro x hx; rw [Metric.mem_closedBall, dist_zero_right]
    exact hNorm_le_two_sup x M (le_max_right B 0) (fun i => le_trans (hx i) (le_max_left B 0))
  have hClosedBox : ∀ a b : R3, IsClosed (closedBox3 a b) := by
    intro a b
    have hEq : closedBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i ≤ x i} ∩ {x : R3 | x i ≤ b i}) := by
      ext x; simp [closedBox3]
    rw [hEq]; exact isClosed_iInter fun i =>
      (isClosed_le continuous_const (hCont_coord i)).inter (isClosed_le (hCont_coord i) continuous_const)
  have hOpenBox : ∀ a b : R3, IsOpen (openBox3 a b) := by
    intro a b
    have hEq : openBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i < x i} ∩ {x : R3 | x i < b i}) := by
      ext x; simp [openBox3]
    rw [hEq]; exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (hCont_coord i)).inter (isOpen_lt (hCont_coord i) continuous_const)
  have hCompactBox : ∀ a b : R3, IsCompact (closedBox3 a b) := by
    intro a b
    let B : ℝ := max (max (|a 0|) (|b 0|)) (max (max (|a 1|) (|b 1|)) (max (|a 2|) (|b 2|)))
    refine IsCompact.of_isClosed_subset (hCompactCube B) (hClosedBox a b) ?_
    intro x hx i; have hxi := hx i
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
    intro a b; ext x
    simp only [polyCellSet, boxPolyCell, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, closedBox3, Set.mem_ofPred_eq]
    have hInner : ∀ (d₀ d₁ d₂ : ℝ),
        inner ℝ (BraidClosure.mkR3 d₀ d₁ d₂) x = d₀ * x 0 + d₁ * x 1 + d₂ * x 2 := by
      intro d₀ d₁ d₂; rw [PiLp.inner_apply, Fin.sum_univ_three]
      change x 0 * d₀ + x 1 * d₁ + x 2 * d₂ = d₀ * x 0 + d₁ * x 1 + d₂ * x 2; ring
    simp only [hInner]
    constructor
    · rintro ⟨h0b, h0a, h1b, h1a, h2b, h2a⟩ i; fin_cases i <;> dsimp <;> constructor <;> linarith
    · intro h; have h0 := h 0; have h1 := h 1; have h2 := h 2
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hIntBox : ∀ a b : R3, (∀ i : Fin 3, a i < b i) →
      interior (closedBox3 a b) = openBox3 a b ∧ (openBox3 a b).Nonempty := by
    intro a b hab; refine ⟨?_, ?_⟩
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
          interior_subset (hBall (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv_norm))
        have h_minus : x - v ∈ closedBox3 a b :=
          interior_subset (hBall (by rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hv_norm))
        have hvi : v i = ε / 4 := by change (if i = i then ε / 4 else 0) = ε / 4; simp
        have h1 : a i ≤ (x - v) i := (h_minus i).1
        have h2 : (x + v) i ≤ b i := (h_plus i).2
        change a i ≤ x i - v i at h1; change x i + v i ≤ b i at h2
        rw [hvi] at h1 h2; exact ⟨by linarith, by linarith⟩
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
        have hEq : {x : R3 | ∃ a ∈ ([] : List α), x ∈ closedBox3 (lo a) (hi a)} = ∅ := by ext x; simp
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
      rw [hBoxCellSet]; obtain ⟨hIntEq, hNe⟩ := hIntBox (lo a) (hi a) (hLt a ha); rwa [hIntEq]
    · intro i j hij
      have hiL : i.val < L.length := by simpa using i.isLt
      have hjL : j.val < L.length := by simpa using j.isLt
      change Disjoint
        (interior (polyCellSet ((L.map (fun a => boxPolyCell (lo a) (hi a)))[i.val]'i.isLt)))
        (interior (polyCellSet ((L.map (fun a => boxPolyCell (lo a) (hi a)))[j.val]'j.isLt)))
      rw [List.getElem_map, List.getElem_map, hBoxCellSet, hBoxCellSet]
      rw [(hIntBox _ _ (hLt _ (List.getElem_mem hiL))).1, (hIntBox _ _ (hLt _ (List.getElem_mem hjL))).1]
      exact hDisj _ (List.getElem_mem hiL) _ (List.getElem_mem hjL)
        (fun hEq => hij (Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp hEq)))
    · ext x; simp only [List.mem_map]; constructor
      · rintro ⟨a, ha, hx⟩; exact ⟨boxPolyCell (lo a) (hi a), ⟨a, ha, rfl⟩, by rwa [hBoxCellSet]⟩
      · rintro ⟨H, ⟨a, ha, rfl⟩, hx⟩; exact ⟨a, ha, by rwa [← hBoxCellSet]⟩
  have hAppendPart : ∀ {X₁ X₂ : Set R3} {L₁ L₂ : List PolyCell3},
      IsPolyCellPartition X₁ L₁ → IsPolyCellPartition X₂ L₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPolyCellPartition (X₁ ∪ X₂) (L₁ ++ L₂) := by
    intro X₁ X₂ L₁ L₂ hP₁ hP₂ hDisjInt
    have hSub₁ : ∀ H ∈ L₁, polyCellSet H ⊆ X₁ := fun H hH x hx => by rw [hP₁.2.2]; exact ⟨H, hH, hx⟩
    have hSub₂ : ∀ H ∈ L₂, polyCellSet H ⊆ X₂ := fun H hH x hx => by rw [hP₂.2.2]; exact ⟨H, hH, hx⟩
    refine ⟨?_, ?_, ?_⟩
    · intro H hH; rcases List.mem_append.mp hH with h1 | h2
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
    · ext x; simp only [Set.mem_union, List.mem_append, hP₁.2.2, hP₂.2.2]
      constructor
      · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
        · exact ⟨H, Or.inl hH, hx⟩
        · exact ⟨H, Or.inr hH, hx⟩
      · rintro ⟨H, hH | hH, hx⟩
        · exact Or.inl ⟨H, hH, hx⟩
        · exact Or.inr ⟨H, hH, hx⟩

  have hFrameSlab : ∀ (a₀ b₀ : ℝ) (r₁ r₂ : ℝ),
      a₀ < b₀ → 0 < r₁ → r₁ < r₂ →
      let S := {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧
        r₁ ≤ max (|x 1 - p.1|) (|x 2 - p.2|) ∧
        max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₂}
      IsCompact S ∧ ∃ cells : List PolyCell3, IsPolyCellPartition S cells := by
    intro a₀ b₀ r₁ r₂ hab hr₁ hr₁₂
    let loF : Fin 4 → R3 := fun k =>
      match k.val with
      | 0 => BraidClosure.mkR3 a₀ (p.1 + r₁) (p.2 - r₂)
      | 1 => BraidClosure.mkR3 a₀ (p.1 - r₂) (p.2 - r₂)
      | 2 => BraidClosure.mkR3 a₀ (p.1 - r₁) (p.2 + r₁)
      | _ => BraidClosure.mkR3 a₀ (p.1 - r₁) (p.2 - r₂)
    let hiF : Fin 4 → R3 := fun k =>
      match k.val with
      | 0 => BraidClosure.mkR3 b₀ (p.1 + r₂) (p.2 + r₂)
      | 1 => BraidClosure.mkR3 b₀ (p.1 - r₁) (p.2 + r₂)
      | 2 => BraidClosure.mkR3 b₀ (p.1 + r₁) (p.2 + r₂)
      | _ => BraidClosure.mkR3 b₀ (p.1 + r₁) (p.2 - r₁)
    obtain ⟨hCompF, hPartF⟩ := hBoxListPart (List.finRange 4) loF hiF (List.nodup_finRange 4)
      (by intro k _ i; fin_cases k <;> fin_cases i <;> simp [loF, hiF, BraidClosure.mkR3] <;> linarith)
      (by
        intro k₁ _ k₂ _ hne; rw [Set.disjoint_left]; intro x hx₁ hx₂
        have hx1_1 := hx₁ 1; have hx1_2 := hx₁ 2; have hx2_1 := hx₂ 1; have hx2_2 := hx₂ 2
        fin_cases k₁ <;> fin_cases k₂ <;>
          simp [loF, hiF, BraidClosure.mkR3] at hne hx1_1 hx1_2 hx2_1 hx2_2 <;> linarith)
    have hSetEq : {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧
        r₁ ≤ max (|x 1 - p.1|) (|x 2 - p.2|) ∧
        max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₂} =
        {x : R3 | ∃ k ∈ List.finRange 4, x ∈ closedBox3 (loF k) (hiF k)} := by
      ext x; simp only [List.mem_finRange, true_and]; constructor
      · rintro ⟨hx0a, hx0b, hM_lo, hM_hi⟩
        have hx1_abs : |x 1 - p.1| ≤ r₂ := le_trans (le_max_left _ _) hM_hi
        have hx2_abs : |x 2 - p.2| ≤ r₂ := le_trans (le_max_right _ _) hM_hi
        rcases abs_le.mp hx1_abs with ⟨hx1_lo, hx1_hi⟩
        rcases abs_le.mp hx2_abs with ⟨hx2_lo, hx2_hi⟩
        by_cases hE : p.1 + r₁ ≤ x 1
        · refine ⟨⟨0, by decide⟩, fun i => ?_⟩
          fin_cases i <;> simp [loF, hiF, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
        · by_cases hW : x 1 ≤ p.1 - r₁
          · refine ⟨⟨1, by decide⟩, fun i => ?_⟩
            fin_cases i <;> simp [loF, hiF, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
          · have hx2_big : r₁ ≤ |x 2 - p.2| := by
              rcases le_max_iff.mp hM_lo with h1 | h2
              · have : |x 1 - p.1| < r₁ := abs_lt.mpr ⟨by linarith, by linarith⟩; linarith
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
            le_trans (by linarith : r₁ ≤ x 1 - p.1) (le_trans (le_abs_self _) (le_max_left _ _)),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
        · exact ⟨h0.1, h0.2,
            le_trans (by linarith : r₁ ≤ -(x 1 - p.1)) (le_trans (neg_le_abs _) (le_max_left _ _)),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
        · exact ⟨h0.1, h0.2,
            le_trans (by linarith : r₁ ≤ x 2 - p.2) (le_trans (le_abs_self _) (le_max_right _ _)),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
        · exact ⟨h0.1, h0.2,
            le_trans (by linarith : r₁ ≤ -(x 2 - p.2)) (le_trans (neg_le_abs _) (le_max_right _ _)),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
    rw [hSetEq]; exact ⟨hCompF, _, hPartF⟩

  let X_col_3 : Set R3 :=
    {x : R3 | c₁ - 3 * δ_x ≤ |x 0| ∧ |x 0| ≤ c₁ + 2 * δ_x ∧
      r₀ - 2 * δ_r ≤ max (|x 1 - p.1|) (|x 2 - p.2|) ∧
      max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + 2 * δ_r}
  have hCompPart_Xcol3 : IsCompact X_col_3 ∧
      ∃ cells : List PolyCell3, IsPolyCellPartition X_col_3 cells := by
    let S_neg := {x : R3 | -(c₁ + 2 * δ_x) ≤ x 0 ∧ x 0 ≤ -(c₁ - 3 * δ_x) ∧
      r₀ - 2 * δ_r ≤ max (|x 1 - p.1|) (|x 2 - p.2|) ∧
      max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + 2 * δ_r}
    let S_pos := {x : R3 | c₁ - 3 * δ_x ≤ x 0 ∧ x 0 ≤ c₁ + 2 * δ_x ∧
      r₀ - 2 * δ_r ≤ max (|x 1 - p.1|) (|x 2 - p.2|) ∧
      max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + 2 * δ_r}
    obtain ⟨hComp_neg, cells_neg, hPart_neg⟩ :=
      hFrameSlab (-(c₁ + 2 * δ_x)) (-(c₁ - 3 * δ_x)) (r₀ - 2 * δ_r) (r₀ + 2 * δ_r)
        (by dsimp [c₁, δ_x]; linarith) (by linarith) (by linarith)
    obtain ⟨hComp_pos, cells_pos, hPart_pos⟩ :=
      hFrameSlab (c₁ - 3 * δ_x) (c₁ + 2 * δ_x) (r₀ - 2 * δ_r) (r₀ + 2 * δ_r)
        (by dsimp [c₁, δ_x]; linarith) (by linarith) (by linarith)
    have hDisj_np : Disjoint S_neg S_pos := by
      rw [Set.disjoint_left]; intro y hneg hpos; linarith [hneg.2.1, hpos.1, hc3_pos]
    have hEq_Xcol3 : X_col_3 = S_neg ∪ S_pos := by
      ext y; simp only [X_col_3, S_neg, S_pos, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hy0_lo, hy0_hi, hr_lo, hr_hi⟩
        rcases abs_le.mp hy0_hi with ⟨h0a, h0b⟩
        rcases le_abs.mp hy0_lo with hpos | hneg
        · exact Or.inr ⟨hpos, h0b, hr_lo, hr_hi⟩
        · exact Or.inl ⟨h0a, by linarith, hr_lo, hr_hi⟩
      · rintro (⟨h0a, h0b, hr_lo, hr_hi⟩ | ⟨h0a, h0b, hr_lo, hr_hi⟩)
        · exact ⟨le_trans (by linarith) (neg_le_abs (y 0)),
            abs_le.mpr ⟨h0a, by linarith⟩, hr_lo, hr_hi⟩
        · exact ⟨le_trans h0a (le_abs_self (y 0)),
            abs_le.mpr ⟨by linarith, h0b⟩, hr_lo, hr_hi⟩
    rw [hEq_Xcol3]
    exact ⟨hComp_neg.union hComp_pos, cells_neg ++ cells_pos,
      hAppendPart hPart_neg hPart_pos (hDisj_np.mono interior_subset interior_subset)⟩
  obtain ⟨hComp_Xcol3, cells_Xcol3, hPart_Xcol3⟩ := hCompPart_Xcol3

  let B_col : ℝ := |p.1| + |p.2| + r₀ + 2 * δ_r
  have hBcol_nonneg : 0 ≤ B_col := by
    dsimp [B_col]; linarith [abs_nonneg p.1, abs_nonneg p.2]
  let N_col : ℕ := (Int.ceil B_col).toNat + 1
  have hNcol_ge1 : 1 ≤ N_col := by omega
  have hBcol_le_Ncol : B_col ≤ (N_col : ℝ) := by
    have hceil_nn : 0 ≤ Int.ceil B_col := Int.ceil_nonneg hBcol_nonneg
    have h1 : B_col ≤ (Int.ceil B_col : ℝ) := Int.le_ceil B_col
    have h2 : ((Int.ceil B_col).toNat : ℤ) = Int.ceil B_col := Int.toNat_of_nonneg hceil_nn
    have h3 : (N_col : ℝ) = (Int.ceil B_col : ℝ) + 1 := by
      dsimp [N_col]; exact_mod_cast congrArg (· + 1) h2
    linarith

  have hPA_Xcol3 : IsPiecewiseAffineMapOn X_col_3 h_tilde := by
    refine hRestrPA X_col_3
      {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N_col : ℝ) ∧ |x 2| ≤ (N_col : ℝ)}
      cells_Xcol3 h_tilde hPart_Xcol3 ?_ (hPA_ht N_col hNcol_ge1)
    rintro x ⟨h0lo, h0hi, _, hr_hi⟩
    rcases max_le_iff.mp hr_hi with ⟨h1, h2⟩
    have hx1 : |x 1| ≤ B_col := by
      have htri : |x 1| ≤ |x 1 - p.1| + |p.1| := by
        calc |x 1| = |(x 1 - p.1) + p.1| := by ring_nf
          _ ≤ |x 1 - p.1| + |p.1| := abs_add_le _ _
      dsimp [B_col]; linarith [abs_nonneg p.2]
    have hx2 : |x 2| ≤ B_col := by
      have htri : |x 2| ≤ |x 2 - p.2| + |p.2| := by
        calc |x 2| = |(x 2 - p.2) + p.2| := by ring_nf
          _ ≤ |x 2 - p.2| + |p.2| := abs_add_le _ _
      dsimp [B_col]; linarith [abs_nonneg p.1]
    exact ⟨by dsimp [c₁, δ_x] at h0lo; linarith,
      by dsimp [c₁, δ_x] at h0hi; linarith,
      le_trans hx1 hBcol_le_Ncol, le_trans hx2 hBcol_le_Ncol⟩

  let E_col_3 : Set R3 := h_tilde '' X_col_3
  have hComp_Ecol3 : IsCompact E_col_3 := hComp_Xcol3.image hCont_ht
  have hNe_Ecol3 : E_col_3.Nonempty := by
    refine ⟨h_tilde (BraidClosure.mkR3 c₁ (p.1 + r₀) p.2), BraidClosure.mkR3 c₁ (p.1 + r₀) p.2, ?_, rfl⟩
    change c₁ - 3 * δ_x ≤ |c₁| ∧ |c₁| ≤ c₁ + 2 * δ_x ∧
      r₀ - 2 * δ_r ≤ max (|p.1 + r₀ - p.1|) (|p.2 - p.2|) ∧
      max (|p.1 + r₀ - p.1|) (|p.2 - p.2|) ≤ r₀ + 2 * δ_r
    rw [abs_of_pos hc₁_pos, add_sub_cancel_left, sub_self, abs_of_pos hr₀_pos, abs_zero,
      max_eq_left (le_of_lt hr₀_pos)]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

  have hGPA_const : ∀ c : ℝ, IsGlobalPA (fun _ => c) := by
    intro c; simpa only [inner_zero_left, zero_add] using hGPA_aff 0 c
  have hGPA_add : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g → IsGlobalPA (fun x => f x + g x) :=
    fun hf hg => (hGPA_bin _ _ hf hg).1
  have hGPA_sub : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g → IsGlobalPA (fun x => f x - g x) :=
    fun hf hg => (hGPA_bin _ _ hf hg).2.1
  have hGPA_max : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g → IsGlobalPA (fun x => max (f x) (g x)) :=
    fun hf hg => (hGPA_bin _ _ hf hg).2.2.1
  have hGPA_min : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g → IsGlobalPA (fun x => min (f x) (g x)) :=
    fun hf hg => (hGPA_bin _ _ hf hg).2.2.2

  have hCellDist : ∀ H : PolyCell3,
      IsGlobalPA (cellDist H) ∧ (∀ x : R3, 0 ≤ cellDist H x) ∧
      (∀ x : R3, cellDist H x = 0 ↔ x ∈ polyCellSet H) := by
    intro H; induction H with
    | nil => refine ⟨hGPA_const 0, fun _ => le_rfl, fun x => by simp [cellDist, polyCellSet]⟩
    | cons q qs ih =>
      have hq_aff : IsGlobalPA (fun x : R3 => inner ℝ q.1 x - q.2) := by
        simpa only [sub_eq_add_neg] using hGPA_aff q.1 (-q.2)
      refine ⟨hGPA_max hq_aff ih.1, fun x => le_trans (ih.2.1 x) (le_max_right _ _), fun x => ?_⟩
      change max (inner ℝ q.1 x - q.2) (cellDist qs x) = 0 ↔ x ∈ polyCellSet (q :: qs)
      constructor
      · intro h0 r hr
        have hq_le : inner ℝ q.1 x - q.2 ≤ 0 := by linarith [le_max_left (inner ℝ q.1 x - q.2) (cellDist qs x)]
        have hqs_le : cellDist qs x ≤ 0 := by linarith [le_max_right (inner ℝ q.1 x - q.2) (cellDist qs x)]
        have hqs_zero : cellDist qs x = 0 := le_antisymm hqs_le (ih.2.1 x)
        rcases List.mem_cons.mp hr with rfl | hr_qs
        · linarith
        · exact (ih.2.2 x).mp hqs_zero r hr_qs
      · intro hx
        have hq_le : inner ℝ q.1 x - q.2 ≤ 0 := by linarith [hx q List.mem_cons_self]
        have hqs_mem : x ∈ polyCellSet qs := fun r hr => hx r (List.mem_cons_of_mem _ hr)
        rw [(ih.2.2 x).mpr hqs_mem]; exact max_eq_right hq_le

  have hFoldMin : ∀ {α : Type} (g : α → R3 → ℝ) (a₀ : α) (as : List α),
      (∀ a ∈ a₀ :: as, IsGlobalPA (g a)) →
      let m_fn : R3 → ℝ := as.foldr (fun a acc x => min (g a x) (acc x)) (g a₀)
      IsGlobalPA m_fn ∧ (∀ x : R3, ∀ a ∈ a₀ :: as, m_fn x ≤ g a x) ∧
      (∀ x : R3, ∃ a ∈ a₀ :: as, m_fn x = g a x) := by
    intro α g a₀ as; induction as with
    | nil =>
      intro hg; refine ⟨hg a₀ List.mem_cons_self, ?_, fun x => ⟨a₀, List.mem_cons_self, rfl⟩⟩
      intro x a ha; rcases List.mem_singleton.mp ha with rfl; exact le_rfl
    | cons a₁ tail ih =>
      intro hg
      have hg_sub : ∀ a ∈ a₀ :: tail, IsGlobalPA (g a) := by
        intro a ha; rcases List.mem_cons.mp ha with h_eq | htail
        · rw [h_eq]; exact hg a₀ List.mem_cons_self
        · exact hg a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htail))
      obtain ⟨hGPA_tail, hLe_tail, hEx_tail⟩ := ih hg_sub
      have ha₁_mem : a₁ ∈ a₀ :: a₁ :: tail := List.mem_cons_of_mem _ List.mem_cons_self
      refine ⟨hGPA_min (hg a₁ ha₁_mem) hGPA_tail, ?_, ?_⟩
      · intro x a ha
        change min (g a₁ x) (tail.foldr (fun b acc y => min (g b y) (acc y)) (g a₀) x) ≤ g a x
        rcases List.mem_cons.mp ha with h_eq | ha_rest
        · rw [h_eq]; exact le_trans (min_le_right _ _) (hLe_tail x a₀ List.mem_cons_self)
        · rcases List.mem_cons.mp ha_rest with h_eq1 | ha_tail
          · rw [h_eq1]; exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (hLe_tail x a (List.mem_cons_of_mem _ ha_tail))
      · intro x
        let m_tail := tail.foldr (fun b acc y => min (g b y) (acc y)) (g a₀)
        change ∃ a ∈ a₀ :: a₁ :: tail, min (g a₁ x) (m_tail x) = g a x
        rcases min_choice (g a₁ x) (m_tail x) with hmin₁ | hmin₂
        · exact ⟨a₁, ha₁_mem, hmin₁⟩
        · obtain ⟨a, ha, ha_eq⟩ := hEx_tail x
          have ha_full : a ∈ a₀ :: a₁ :: tail := by
            rcases List.mem_cons.mp ha with rfl | htail
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htail)
          exact ⟨a, ha_full, hmin₂.trans ha_eq⟩

  obtain ⟨ht_col_inv, hPA_Ecol3, hLeft_Ecol3, _⟩ :=
    hCollarInv X_col_3 h_tilde hComp_Xcol3 hPA_Xcol3 hInj_ht.injOn
  obtain ⟨cells_b, M_pen, w_pen, c_pen, hNe_cells_b, _, hEcol3_eq, hFarkas⟩ :=
    hFarkasDom E_col_3 ht_col_inv hComp_Ecol3 hNe_Ecol3 hPA_Ecol3

  have hExists_din_b : ∃ (d_in b₀ b₁ b₂ : R3 → ℝ),
      IsGlobalPA d_in ∧ IsGlobalPA b₀ ∧ IsGlobalPA b₁ ∧ IsGlobalPA b₂ ∧
      (∀ z : R3, 0 ≤ d_in z) ∧ (∀ z : R3, d_in z = 0 ↔ z ∈ E_col_3) ∧
      (∀ y ∈ E_col_3, BraidClosure.mkR3 (b₀ y) (b₁ y) (b₂ y) = ht_col_inv y) := by
    cases cells_b with
    | nil => exact absurd rfl hNe_cells_b
    | cons H_hd H_tl =>
      let d_in : R3 → ℝ := H_tl.foldr (fun H acc x => min (cellDist H x) (acc x)) (cellDist H_hd)
      obtain ⟨hGPA_dK, hLe_dK, hEx_dK⟩ := hFoldMin cellDist H_hd H_tl (fun H _ => (hCellDist H).1)
      let g_pen : Fin 3 → PolyCell3 → R3 → ℝ :=
        fun i H x => inner ℝ (w_pen i H) x + c_pen i H + M_pen * cellDist H x
      have hGPA_gpen : ∀ (i : Fin 3) (H : PolyCell3), IsGlobalPA (g_pen i H) :=
        fun i H => hGPA_add (hGPA_aff (w_pen i H) (c_pen i H)) (hGPA_smul M_pen _ (hCellDist H).1)
      let f_ext : Fin 3 → R3 → ℝ :=
        fun i => H_tl.foldr (fun H acc x => min (g_pen i H x) (acc x)) (g_pen i H_hd)
      have hFold_f : ∀ i : Fin 3,
          IsGlobalPA (f_ext i) ∧ (∀ x : R3, ∀ H ∈ H_hd :: H_tl, f_ext i x ≤ g_pen i H x) ∧
          (∀ x : R3, ∃ H ∈ H_hd :: H_tl, f_ext i x = g_pen i H x) :=
        fun i => hFoldMin (g_pen i) H_hd H_tl (fun H _ => hGPA_gpen i H)
      refine ⟨d_in, f_ext 0, f_ext 1, f_ext 2,
        hGPA_dK, (hFold_f 0).1, (hFold_f 1).1, (hFold_f 2).1, ?_, ?_, ?_⟩
      · intro x; obtain ⟨H, _, hEq⟩ := hEx_dK x
        dsimp only [d_in]; rw [hEq]; exact (hCellDist H).2.1 x
      · intro x; constructor
        · intro hd0; obtain ⟨H, hH, hEq⟩ := hEx_dK x; rw [hEcol3_eq]
          exact ⟨H, hH, ((hCellDist H).2.2 x).mp (hEq.symm.trans hd0)⟩
        · intro hxK; rw [hEcol3_eq] at hxK; rcases hxK with ⟨H, hH, hxH⟩
          have hcd0 : cellDist H x = 0 := ((hCellDist H).2.2 x).mpr hxH
          have hle : d_in x ≤ 0 := hcd0 ▸ hLe_dK x H hH
          obtain ⟨H', _, hEq'⟩ := hEx_dK x
          have hge : 0 ≤ d_in x := by dsimp only [d_in]; rw [hEq']; exact (hCellDist H').2.1 x
          exact le_antisymm hle hge
      · intro y hyK
        have hCoord : ∀ i : Fin 3, f_ext i y = ht_col_inv y i := by
          intro i
          obtain ⟨hDom, H₀, hH₀, hcd0, hEq0⟩ := hFarkas i y hyK
          obtain ⟨H₁, hH₁, hEx₁⟩ := (hFold_f i).2.2 y
          have hlo : ht_col_inv y i ≤ f_ext i y := hEx₁ ▸ hDom H₁ hH₁
          have hhi : f_ext i y ≤ ht_col_inv y i := by
            calc f_ext i y ≤ g_pen i H₀ y := (hFold_f i).2.1 y H₀ hH₀
              _ = inner ℝ (w_pen i H₀) y + c_pen i H₀ + M_pen * 0 := by rw [← hcd0]
              _ = ht_col_inv y i := by rw [mul_zero, add_zero, hEq0]
          exact le_antisymm hhi hlo
        ext i; fin_cases i
        · exact hCoord 0
        · exact hCoord 1
        · exact hCoord 2
  obtain ⟨d_in, b₀, b₁, b₂, hGPA_din, hGPA_b0, hGPA_b1, hGPA_b2,
      hNonneg_din, hZero_din, hEq_Bhat_Ecol3⟩ := hExists_din_b

  have hNe_Ym : Y_m.Nonempty := by
    let x_ring : R3 := BraidClosure.mkR3 0 (p.1 + r₀) p.2
    have hx_ring : h_tilde x_ring ∈ interior Y_m := by
      apply hRing_in_Y
      refine ⟨x_ring, ?_, rfl⟩
      change |(0 : ℝ)| ≤ c₁ + 2 * δ_x ∧
        r₀ - 2 * δ_r ≤ max (|p.1 + r₀ - p.1|) (|p.2 - p.2|) ∧
        max (|p.1 + r₀ - p.1|) (|p.2 - p.2|) ≤ r₀ + 2 * δ_r
      rw [abs_zero, add_sub_cancel_left, sub_self, abs_of_pos hr₀_pos, abs_zero,
        max_eq_left (le_of_lt hr₀_pos)]
      exact ⟨by linarith, by linarith, by linarith⟩
    exact ⟨h_tilde x_ring, interior_subset hx_ring⟩

  have hContOn_inv_Y : ContinuousOn h_tilde_inv Y_m := hCont_inv.mono hSub_Y
  let err_in : R3 → ℝ := fun z =>
    max (|b₀ z - h_tilde_inv z 0|) (max (|b₁ z - h_tilde_inv z 1|) (|b₂ z - h_tilde_inv z 2|))
  have hCont_err_in : ContinuousOn err_in Y_m := by
    have hc0 : ContinuousOn (fun z => |b₀ z - h_tilde_inv z 0|) Y_m :=
      (hGPA_b0.1.continuousOn.sub ((hCont_coord 0).comp_continuousOn hContOn_inv_Y)).abs
    have hc1 : ContinuousOn (fun z => |b₁ z - h_tilde_inv z 1|) Y_m :=
      (hGPA_b1.1.continuousOn.sub ((hCont_coord 1).comp_continuousOn hContOn_inv_Y)).abs
    have hc2 : ContinuousOn (fun z => |b₂ z - h_tilde_inv z 2|) Y_m :=
      (hGPA_b2.1.continuousOn.sub ((hCont_coord 2).comp_continuousOn hContOn_inv_Y)).abs
    have hc12 : ContinuousOn (fun z => max (|b₁ z - h_tilde_inv z 1|) (|b₂ z - h_tilde_inv z 2|)) Y_m :=
      (continuous_fst.max continuous_snd).comp_continuousOn (hc1.prodMk hc2)
    exact (continuous_fst.max continuous_snd).comp_continuousOn (hc0.prodMk hc12)

  have hMakePhi : ∀ ε : ℝ, 0 < ε →
      ∃ Φ_ε : R3 → R3,
        (∀ i : Fin 3, IsGlobalPA (fun z => Φ_ε z i)) ∧
        (∀ x : R3, c₁ - 3 * δ_x ≤ |x 0| → |x 0| ≤ c₁ + 2 * δ_x →
          r₀ - 2 * δ_r ≤ max (|x 1 - p.1|) (|x 2 - p.2|) →
          max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + 2 * δ_r →
          Φ_ε (h_tilde x) = x) ∧
        (∀ z ∈ Y_m, ∀ i : Fin 3, |Φ_ε z i - h_tilde_inv z i| < ε) := by
    intro ε hε_pos
    let K_far : Set R3 := {z ∈ Y_m | ε ≤ err_in z}
    have hComp_Kfar : IsCompact K_far := by
      have : CompactSpace Y_m := isCompact_iff_compactSpace.mp hComp_Y
      let S_sub : Set Y_m := {q : Y_m | ε ≤ err_in q.val}
      have hCont_sub : Continuous (fun q : Y_m => err_in q.val) :=
        hCont_err_in.comp_continuous continuous_subtype_val (fun q => q.2)
      have hClosed_sub : IsClosed S_sub := isClosed_le continuous_const hCont_sub
      have hEq_Kfar : K_far = Subtype.val '' S_sub := by
        ext z; simp only [K_far, S_sub, Set.mem_image, Subtype.exists]
        exact ⟨fun ⟨hzY, herr⟩ => ⟨z, hzY, herr, rfl⟩, fun ⟨_, hzY, herr, rfl⟩ => ⟨hzY, herr⟩⟩
      rw [hEq_Kfar]; exact hClosed_sub.isCompact.image continuous_subtype_val
    have hExists_μ₀ : ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ z ∈ Y_m, d_in z < μ₀ → err_in z < ε := by
      by_cases hNe_far : K_far.Nonempty
      · obtain ⟨z_min, hz_min, hMin⟩ := hComp_Kfar.exists_isMinOn hNe_far hGPA_din.1.continuousOn
        have hMin' : ∀ z ∈ K_far, d_in z_min ≤ d_in z := isMinOn_iff.mp hMin
        have hPos_min : 0 < d_in z_min := by
          rcases lt_or_eq_of_le (hNonneg_din z_min) with hpos | hzero
          · exact hpos
          · exfalso
            rcases (hZero_din z_min).mp hzero.symm with ⟨x, hx_in, rfl⟩
            have hBeq : BraidClosure.mkR3 (b₀ (h_tilde x)) (b₁ (h_tilde x)) (b₂ (h_tilde x)) = x := by
              rw [hEq_Bhat_Ecol3 (h_tilde x) ⟨x, hx_in, rfl⟩, hLeft_Ecol3 x hx_in]
            have hb0 : b₀ (h_tilde x) = x 0 := congrArg (fun v : R3 => v 0) hBeq
            have hb1 : b₁ (h_tilde x) = x 1 := congrArg (fun v : R3 => v 1) hBeq
            have hb2 : b₂ (h_tilde x) = x 2 := congrArg (fun v : R3 => v 2) hBeq
            have herr0 : err_in (h_tilde x) = 0 := by
              dsimp only [err_in]; rw [hLeft_ht, hb0, hb1, hb2]; simp
            have hge : ε ≤ err_in (h_tilde x) := hz_min.2
            linarith
        refine ⟨d_in z_min, hPos_min, fun z hzY hd_lt => ?_⟩
        by_contra hge; linarith [hMin' z ⟨hzY, not_lt.mp hge⟩]
      · refine ⟨1, zero_lt_one, fun z hzY _ => ?_⟩
        by_contra hge; exact hNe_far ⟨z, hzY, not_lt.mp hge⟩
    obtain ⟨μ₀, hμ₀_pos, hμ₀_margin⟩ := hExists_μ₀
    obtain ⟨ψ₀, ψ₁, ψ₂, hGPA_ψ0, hGPA_ψ1, hGPA_ψ2, hClose_ψ⟩ :=
      hMcShane Y_m h_tilde_inv ε hComp_Y hContOn_inv_Y hε_pos
    let diff_ψb : R3 → ℝ := fun z =>
      max (|ψ₀ z - b₀ z|) (max (|ψ₁ z - b₁ z|) (|ψ₂ z - b₂ z|))
    have hCont_diff : Continuous diff_ψb :=
      (hGPA_ψ0.1.sub hGPA_b0.1).abs.max
        ((hGPA_ψ1.1.sub hGPA_b1.1).abs.max (hGPA_ψ2.1.sub hGPA_b2.1).abs)
    obtain ⟨z_max_d, _, hMax_diff⟩ := hComp_Y.exists_isMaxOn hNe_Ym hCont_diff.continuousOn
    let M_diff : ℝ := max 0 (diff_ψb z_max_d)
    have hMdiff_nonneg : 0 ≤ M_diff := le_max_left _ _
    have hMdiff_bound : ∀ z ∈ Y_m, diff_ψb z ≤ M_diff :=
      fun z hz => le_trans (isMaxOn_iff.mp hMax_diff z hz) (le_max_right _ _)
    let C_lip : ℝ := 2 * (M_diff + 1) / μ₀
    have hClip_pos : 0 < C_lip := div_pos (by linarith) hμ₀_pos
    have hClip_nonneg : 0 ≤ C_lip := le_of_lt hClip_pos
    let clampFn : (R3 → ℝ) → (R3 → ℝ) → R3 → ℝ := fun bk ψk z =>
      max (bk z - C_lip * d_in z) (min (bk z + C_lip * d_in z) (ψk z))
    let Φ_ε : R3 → R3 := fun z =>
      BraidClosure.mkR3 (clampFn b₀ ψ₀ z) (clampFn b₁ ψ₁ z) (clampFn b₂ ψ₂ z)
    have hGPA_clamp : ∀ {bk ψk : R3 → ℝ}, IsGlobalPA bk → IsGlobalPA ψk →
        IsGlobalPA (clampFn bk ψk) := fun hbk hψk =>
      hGPA_max (hGPA_sub hbk (hGPA_smul C_lip _ hGPA_din))
        (hGPA_min (hGPA_add hbk (hGPA_smul C_lip _ hGPA_din)) hψk)
    refine ⟨Φ_ε, ?_, ?_, ?_⟩
    · intro i; fin_cases i
      · exact hGPA_clamp hGPA_b0 hGPA_ψ0
      · exact hGPA_clamp hGPA_b1 hGPA_ψ1
      · exact hGPA_clamp hGPA_b2 hGPA_ψ2
    · intro x h0lo h0hi hrlo hrhi
      have hx_mem : x ∈ X_col_3 := ⟨h0lo, h0hi, hrlo, hrhi⟩
      have hd0 : d_in (h_tilde x) = 0 := (hZero_din (h_tilde x)).mpr ⟨x, hx_mem, rfl⟩
      have hBeq : BraidClosure.mkR3 (b₀ (h_tilde x)) (b₁ (h_tilde x)) (b₂ (h_tilde x)) = x := by
        rw [hEq_Bhat_Ecol3 (h_tilde x) ⟨x, hx_mem, rfl⟩, hLeft_Ecol3 x hx_mem]
      have hClamp0 : ∀ b ψ : ℝ, max (b - 0) (min (b + 0) ψ) = b := by
        intro b ψ; rw [sub_zero, add_zero]; exact max_eq_left (min_le_left b ψ)
      ext i; fin_cases i
      · change max (b₀ (h_tilde x) - C_lip * d_in (h_tilde x))
          (min (b₀ (h_tilde x) + C_lip * d_in (h_tilde x)) (ψ₀ (h_tilde x))) = x 0
        rw [hd0, mul_zero, hClamp0]; exact congrArg (fun v : R3 => v 0) hBeq
      · change max (b₁ (h_tilde x) - C_lip * d_in (h_tilde x))
          (min (b₁ (h_tilde x) + C_lip * d_in (h_tilde x)) (ψ₁ (h_tilde x))) = x 1
        rw [hd0, mul_zero, hClamp0]; exact congrArg (fun v : R3 => v 1) hBeq
      · change max (b₂ (h_tilde x) - C_lip * d_in (h_tilde x))
          (min (b₂ (h_tilde x) + C_lip * d_in (h_tilde x)) (ψ₂ (h_tilde x))) = x 2
        rw [hd0, mul_zero, hClamp0]; exact congrArg (fun v : R3 => v 2) hBeq
    · intro z hzY i
      have hr_nonneg : 0 ≤ C_lip * d_in z := mul_nonneg hClip_nonneg (hNonneg_din z)
      have hClamp_between : ∀ (b ψ r : ℝ), 0 ≤ r →
          min b ψ ≤ max (b - r) (min (b + r) ψ) ∧ max (b - r) (min (b + r) ψ) ≤ max b ψ := by
        intro b ψ r hr; refine ⟨?_, ?_⟩
        · rcases le_total (b + r) ψ with hle | hge
          · rw [min_eq_left hle]; exact le_trans (min_le_left b ψ) (le_trans (by linarith) (le_max_right _ _))
          · rw [min_eq_right hge]; exact le_trans (min_le_right b ψ) (le_max_right _ _)
        · exact max_le (le_trans (by linarith) (le_max_left b ψ))
            (le_trans (min_le_right _ _) (le_max_right b ψ))
      have hCoord : ∀ (b ψ φ : ℝ), |ψ - φ| < ε → |ψ - b| ≤ M_diff →
          (d_in z < μ₀ → |b - φ| < ε) →
          |max (b - C_lip * d_in z) (min (b + C_lip * d_in z) ψ) - φ| < ε := by
        intro b ψ φ hψφ hψb hbφ_near
        by_cases hnear : d_in z < μ₀ / 2
        · have hbφ : |b - φ| < ε := hbφ_near (by linarith)
          obtain ⟨hlo_c, hhi_c⟩ := hClamp_between b ψ (C_lip * d_in z) hr_nonneg
          rcases abs_lt.mp hbφ with ⟨hb_lo, hb_hi⟩
          rcases abs_lt.mp hψφ with ⟨hψ_lo, hψ_hi⟩
          have hmin_gt : φ - ε < min b ψ := lt_min (by linarith) (by linarith)
          have hmax_lt : max b ψ < φ + ε := max_lt (by linarith) (by linarith)
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
        · have hd_ge : μ₀ / 2 ≤ d_in z := not_lt.mp hnear
          have hprod_ge : M_diff + 1 ≤ C_lip * d_in z := by
            have hμ_ne : μ₀ ≠ 0 := ne_of_gt hμ₀_pos
            calc M_diff + 1 = (2 * (M_diff + 1) / μ₀) * (μ₀ / 2) := by field_simp [hμ_ne]
              _ ≤ C_lip * d_in z := mul_le_mul_of_nonneg_left hd_ge hClip_nonneg
          rcases abs_le.mp (show |ψ - b| ≤ C_lip * d_in z by linarith) with ⟨hlo, hhi⟩
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]
          exact hψφ
      have hdiff_le : diff_ψb z ≤ M_diff := hMdiff_bound z hzY
      have hd0_le : |ψ₀ z - b₀ z| ≤ M_diff := le_trans (le_max_left _ _) hdiff_le
      have hd1_le : |ψ₁ z - b₁ z| ≤ M_diff :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hdiff_le)
      have hd2_le : |ψ₂ z - b₂ z| ≤ M_diff :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hdiff_le)
      fin_cases i
      · exact hCoord (b₀ z) (ψ₀ z) (h_tilde_inv z 0) (hClose_ψ z hzY 0) hd0_le
          (fun hd => lt_of_le_of_lt (le_max_left _ _) (hμ₀_margin z hzY hd))
      · exact hCoord (b₁ z) (ψ₁ z) (h_tilde_inv z 1) (hClose_ψ z hzY 1) hd1_le
          (fun hd => lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _))
            (hμ₀_margin z hzY hd))
      · exact hCoord (b₂ z) (ψ₂ z) (h_tilde_inv z 2) (hClose_ψ z hzY 2) hd2_le
          (fun hd => lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _))
            (hμ₀_margin z hzY hd))

  
  have hBoxConv : ∀ (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ),
      Convex ℝ {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧ a₁ ≤ x 1 ∧ x 1 ≤ b₁ ∧ a₂ ≤ x 2 ∧ x 2 ≤ b₂} := by
    intro a₀ b₀ a₁ b₁ a₂ b₂ x hx y hy α β hα hβ hαβ
    have hLo : ∀ {a c d : ℝ}, a ≤ c → a ≤ d → a ≤ α * c + β * d := by
      intro a c d hc hd
      calc a = (α + β) * a := by rw [hαβ, one_mul]
        _ = α * a + β * a := by ring
        _ ≤ α * c + β * d := add_le_add (mul_le_mul_of_nonneg_left hc hα) (mul_le_mul_of_nonneg_left hd hβ)
    have hHi : ∀ {b c d : ℝ}, c ≤ b → d ≤ b → α * c + β * d ≤ b := by
      intro b c d hc hd
      calc α * c + β * d
          ≤ α * b + β * b := add_le_add (mul_le_mul_of_nonneg_left hc hα) (mul_le_mul_of_nonneg_left hd hβ)
        _ = (α + β) * b := by ring
        _ = b := by rw [hαβ, one_mul]
    rcases hx with ⟨hx0a, hx0b, hx1a, hx1b, hx2a, hx2b⟩
    rcases hy with ⟨hy0a, hy0b, hy1a, hy1b, hy2a, hy2b⟩
    exact ⟨hLo hx0a hy0a, hHi hx0b hy0b, hLo hx1a hy1a, hHi hx1b hy1b, hLo hx2a hy2a, hHi hx2b hy2b⟩

  have hDomSqProps : ∀ s : ℝ,
      let Q := {x : R3 | x 0 = s ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀}
      IsCompact Q ∧ Q.Nonempty ∧ IsPreconnected Q := by
    intro s; dsimp only
    let Q := {x : R3 | x 0 = s ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀}
    have hClosedQ : IsClosed Q :=
      (isClosed_eq (hCont_coord 0) continuous_const).inter
        (isClosed_eq (((hCont_coord 1).sub continuous_const).abs.max
          ((hCont_coord 2).sub continuous_const).abs) continuous_const)
    let B : ℝ := |s| + |p.1| + |p.2| + r₀
    have hCompQ : IsCompact Q := by
      refine IsCompact.of_isClosed_subset (hCompactCube B) hClosedQ ?_
      rintro x ⟨hx0, hxm⟩ i
      have h1 : |x 1 - p.1| ≤ r₀ := by rw [← hxm]; exact le_max_left _ _
      have h2 : |x 2 - p.2| ≤ r₀ := by rw [← hxm]; exact le_max_right _ _
      fin_cases i
      · change |x 0| ≤ B; rw [hx0]; dsimp [B]; linarith [abs_nonneg p.1, abs_nonneg p.2]
      · change |x 1| ≤ B
        have : |x 1| ≤ |x 1 - p.1| + |p.1| := by
          calc |x 1| = |(x 1 - p.1) + p.1| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        dsimp [B]; linarith [abs_nonneg s, abs_nonneg p.2]
      · change |x 2| ≤ B
        have : |x 2| ≤ |x 2 - p.2| + |p.2| := by
          calc |x 2| = |(x 2 - p.2) + p.2| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        dsimp [B]; linarith [abs_nonneg s, abs_nonneg p.1]
    have hNeQ : Q.Nonempty := by
      refine ⟨BraidClosure.mkR3 s (p.1 + r₀) (p.2 + r₀), rfl, ?_⟩
      change max (|p.1 + r₀ - p.1|) (|p.2 + r₀ - p.2|) = r₀
      rw [add_sub_cancel_left, add_sub_cancel_left, abs_of_pos hr₀_pos, max_self]
    let E₁ : Set R3 := {x | s ≤ x 0 ∧ x 0 ≤ s ∧ p.1 + r₀ ≤ x 1 ∧ x 1 ≤ p.1 + r₀ ∧ p.2 - r₀ ≤ x 2 ∧ x 2 ≤ p.2 + r₀}
    let E₂ : Set R3 := {x | s ≤ x 0 ∧ x 0 ≤ s ∧ p.1 - r₀ ≤ x 1 ∧ x 1 ≤ p.1 + r₀ ∧ p.2 + r₀ ≤ x 2 ∧ x 2 ≤ p.2 + r₀}
    let E₃ : Set R3 := {x | s ≤ x 0 ∧ x 0 ≤ s ∧ p.1 - r₀ ≤ x 1 ∧ x 1 ≤ p.1 - r₀ ∧ p.2 - r₀ ≤ x 2 ∧ x 2 ≤ p.2 + r₀}
    let E₄ : Set R3 := {x | s ≤ x 0 ∧ x 0 ≤ s ∧ p.1 - r₀ ≤ x 1 ∧ x 1 ≤ p.1 + r₀ ∧ p.2 - r₀ ≤ x 2 ∧ x 2 ≤ p.2 - r₀}
    have hP1 : IsPreconnected E₁ := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hP2 : IsPreconnected E₂ := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hP3 : IsPreconnected E₃ := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hP4 : IsPreconnected E₄ := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hP12 : IsPreconnected (E₁ ∪ E₂) := by
      refine hP1.union (BraidClosure.mkR3 s (p.1 + r₀) (p.2 + r₀)) ?_ ?_ hP2
      · simp [E₁, BraidClosure.mkR3]; linarith
      · simp [E₂, BraidClosure.mkR3]; linarith
    have hP123 : IsPreconnected ((E₁ ∪ E₂) ∪ E₃) := by
      refine hP12.union (BraidClosure.mkR3 s (p.1 - r₀) (p.2 + r₀)) ?_ ?_ hP3
      · right; simp [E₂, BraidClosure.mkR3]; linarith
      · simp [E₃, BraidClosure.mkR3]; linarith
    have hP1234 : IsPreconnected (((E₁ ∪ E₂) ∪ E₃) ∪ E₄) := by
      refine hP123.union (BraidClosure.mkR3 s (p.1 - r₀) (p.2 - r₀)) ?_ ?_ hP4
      · right; simp [E₃, BraidClosure.mkR3]; linarith
      · simp [E₄, BraidClosure.mkR3]; linarith
    have hEqE : Q = (((E₁ ∪ E₂) ∪ E₃) ∪ E₄) := by
      ext x; simp only [Q, E₁, E₂, E₃, E₄, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hx0, hxm⟩
        have h1_abs : |x 1 - p.1| ≤ r₀ := by rw [← hxm]; exact le_max_left _ _
        have h2_abs : |x 2 - p.2| ≤ r₀ := by rw [← hxm]; exact le_max_right _ _
        rcases abs_le.mp h1_abs with ⟨h1a, h1b⟩
        rcases abs_le.mp h2_abs with ⟨h2a, h2b⟩
        rcases max_choice (|x 1 - p.1|) (|x 2 - p.2|) with hm1 | hm2
        · rw [hm1] at hxm
          rcases abs_eq (le_of_lt hr₀_pos) |>.mp hxm with hp1 | hn1
          · left; left; left; exact ⟨le_of_eq hx0.symm, le_of_eq hx0, by linarith, by linarith, by linarith, by linarith⟩
          · left; right; exact ⟨le_of_eq hx0.symm, le_of_eq hx0, by linarith, by linarith, by linarith, by linarith⟩
        · rw [hm2] at hxm
          rcases abs_eq (le_of_lt hr₀_pos) |>.mp hxm with hp2 | hn2
          · left; left; right; exact ⟨le_of_eq hx0.symm, le_of_eq hx0, by linarith, by linarith, by linarith, by linarith⟩
          · right; exact ⟨le_of_eq hx0.symm, le_of_eq hx0, by linarith, by linarith, by linarith, by linarith⟩
      · rintro (((h | h) | h) | h) <;> rcases h with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
        · refine ⟨by linarith, le_antisymm (max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)) ?_⟩
          exact le_trans (by linarith) (le_trans (le_abs_self (x 1 - p.1)) (le_max_left _ _))
        · refine ⟨by linarith, le_antisymm (max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)) ?_⟩
          exact le_trans (by linarith) (le_trans (le_abs_self (x 2 - p.2)) (le_max_right _ _))
        · refine ⟨by linarith, le_antisymm (max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)) ?_⟩
          exact le_trans (by linarith) (le_trans (neg_le_abs (x 1 - p.1)) (le_max_left _ _))
        · refine ⟨by linarith, le_antisymm (max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)) ?_⟩
          exact le_trans (by linarith) (le_trans (neg_le_abs (x 2 - p.2)) (le_max_right _ _))
    refine ⟨hCompQ, hNeQ, ?_⟩
    change IsPreconnected Q; rw [hEqE]; exact hP1234

  obtain ⟨hComp_Qp, hNe_Qp, hPre_Qp⟩ := hDomSqProps c₁
  obtain ⟨hComp_Qm, hNe_Qm, hPre_Qm⟩ := hDomSqProps (-c₁)
  let C_pos : Set R3 := h_tilde '' {x : R3 | x 0 = c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀}
  let C_neg : Set R3 := h_tilde '' {x : R3 | x 0 = -c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀}
  have hClosed_Cp : IsClosed C_pos := (hComp_Qp.image hCont_ht).isClosed
  have hClosed_Cm : IsClosed C_neg := (hComp_Qm.image hCont_ht).isClosed
  have hNe_Cp : C_pos.Nonempty := hNe_Qp.image h_tilde
  have hNe_Cm : C_neg.Nonempty := hNe_Qm.image h_tilde
  have hPre_Cp : IsPreconnected C_pos := hPre_Qp.image h_tilde hCont_ht.continuousOn
  have hPre_Cm : IsPreconnected C_neg := hPre_Qm.image h_tilde hCont_ht.continuousOn
  have hDisj_Cpm : Disjoint C_pos C_neg := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
    have hxy : x = y := hInj_ht hEq.symm
    have hx0 := hx.1; have hy0 := hy.1; rw [hxy] at hx0; linarith
  have hBdry_union :
      h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} =
        C_pos ∪ C_neg := by
    ext z; simp only [C_pos, C_neg, Set.mem_image, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨hx0, hxm⟩, rfl⟩
      rcases abs_eq (le_of_lt hc₁_pos) |>.mp hx0 with hp | hn
      · exact Or.inl ⟨x, ⟨hp, hxm⟩, rfl⟩
      · exact Or.inr ⟨x, ⟨hn, hxm⟩, rfl⟩
    · rintro (⟨x, ⟨hp, hxm⟩, rfl⟩ | ⟨x, ⟨hn, hxm⟩, rfl⟩)
      · exact ⟨x, ⟨by rw [hp, abs_of_pos hc₁_pos], hxm⟩, rfl⟩
      · exact ⟨x, ⟨by rw [hn, abs_neg, abs_of_pos hc₁_pos], hxm⟩, rfl⟩

  have hSurfCompNe : ∀ K : List AnnTri3,
      IsCompact (annSurfCarrier K) ∧ (K ≠ [] → (annSurfCarrier K).Nonempty) := by
    intro K; refine ⟨?_, ?_⟩
    · induction K with
      | nil =>
        have hEmpty : annSurfCarrier [] = ∅ := by ext y; simp [annSurfCarrier]
        rw [hEmpty]; exact isCompact_empty
      | cons t ts ih =>
        have hUnion : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
          ext y; simp [annSurfCarrier]
        rw [hUnion]
        have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite := by simp
        exact (hFin.isCompact_convexHull (𝕜 := ℝ)).union ih
    · intro hNe; cases K with
      | nil => exact absurd rfl hNe
      | cons t _ => exact ⟨t.1, t, List.mem_cons_self, subset_convexHull ℝ _ (by simp)⟩

  have hGenusOf : ∀ K : List AnnTri3,
      IsCollarSquareTubeSurf h_tilde h_tilde_inv c₁ c_a p r₀ δ_r K →
      ∃ g : ℕ, annNegTwoChi K = 4 * (g : ℤ) := by
    intro K hCol
    exact oriented_tri_surf_bdry_cycles_and_genus_parity K C_pos C_neg
      hCol.1 hCol.2.1 hCol.2.2.1
      hClosed_Cp hClosed_Cm hNe_Cp hNe_Cm hPre_Cp hPre_Cm hDisj_Cpm
      (hCol.2.2.2.2.1.trans hBdry_union)

  
  
  
  obtain ⟨Φ_init, hGPA_Φinit, hΦinit_col, hΦinit_err⟩ :=
    hMakePhi (min (δ_x / 64) (δ_r / 64)) (lt_min (by linarith) (by linarith))
  obtain ⟨K₀, hK₀_col⟩ :=
    initial_square_tube_collar_aligned_surface _hTK
      convex_slice_polygon_centroid_triangulation
      w_ray_engine_and_triangle
      cut_surf_by_planes_preserves_surf_and_chi
      η hη h_tilde h_tilde_inv Φ_init Y_m cells_Ym p r₀ δ_r
      hCont_ht hOpen_ht hCont_inv hLeft_ht hPA_ht
      hComp_Y hPart_Y hSub_Y hδ_pos hr₀_ge hRing_in_Y
      hGPA_Φinit hΦinit_col hΦinit_err
  obtain ⟨g₀, hg₀⟩ := hGenusOf K₀ hK₀_col

  have hInduct : ∀ g : ℕ,
      ∀ K : List AnnTri3,
        IsCollarSquareTubeSurf h_tilde h_tilde_inv c₁ c_a p r₀ δ_r K →
        annNegTwoChi K = 4 * (g : ℤ) →
        ∃ K_fin : List AnnTri3,
          IsSquareTubeAnnulus h_tilde h_tilde_inv c₁ c_a c_b p r₀ δ_r K_fin := by
    intro g
    refine Nat.strong_induction_on g (fun g ih K hColSurf hChi_eq => ?_)
    by_cases hg0 : g = 0
    · 
      have hChi0 : annNegTwoChi K = 0 := by rw [hChi_eq, hg0]; norm_num
      obtain ⟨hK_ne, hK_ori, hK_conn, hK_rad, hK_bdry, δ_col, hδ_col_pos, _, hK_col⟩ := hColSurf
      have hCol_ca :
          {z : R3 | z ∈ annSurfCarrier K ∧ c_a ≤ |h_tilde_inv z 0|} =
            h_tilde '' {x : R3 | c_a ≤ |x 0| ∧ |x 0| ≤ c₁ ∧
              max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} := by
        ext z; constructor
        · rintro ⟨hzK, hz0_ge⟩
          have hmem : z ∈ {w : R3 | w ∈ annSurfCarrier K ∧ c_a - δ_col ≤ |h_tilde_inv w 0|} :=
            ⟨hzK, by linarith⟩
          rw [hK_col] at hmem
          rcases hmem with ⟨x, ⟨_, hx0_hi, hxm⟩, rfl⟩
          rw [hLeft_ht] at hz0_ge
          exact ⟨x, ⟨hz0_ge, hx0_hi, hxm⟩, rfl⟩
        · rintro ⟨x, ⟨hx0_lo, hx0_hi, hxm⟩, rfl⟩
          have hmem : h_tilde x ∈ h_tilde '' {u : R3 | c_a - δ_col ≤ |u 0| ∧ |u 0| ≤ c₁ ∧
              max (|u 1 - p.1|) (|u 2 - p.2|) = r₀} :=
            ⟨x, ⟨by linarith, hx0_hi, hxm⟩, rfl⟩
          rw [← hK_col] at hmem
          exact ⟨hmem.1, by rw [hLeft_ht]; exact hx0_lo⟩
      refine ⟨K, hK_ne, hK_ori, hK_conn, hChi0, hK_rad, ?_, hCol_ca, hK_bdry⟩
      intro z hzK
      rcases lt_or_ge (|h_tilde_inv z 0|) c_a with hlt | hge
      · exact Or.inl (lt_trans hlt (by dsimp [c_a, c_b, δ_x]; linarith))
      · right
        have hmem : z ∈ {w : R3 | w ∈ annSurfCarrier K ∧ c_a ≤ |h_tilde_inv w 0|} := ⟨hzK, hge⟩
        rw [hCol_ca] at hmem
        rcases hmem with ⟨x, ⟨_, _, hxm⟩, rfl⟩
        rw [hLeft_ht] at hge ⊢
        exact ⟨hge, hxm⟩
    · 
      have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero hg0
      have hChi_ge4 : 4 ≤ annNegTwoChi K := by rw [hChi_eq]; omega
      have ⟨hK_ne, hK_ori, hK_conn, hK_rad, hK_bdry, δ_col, hδ_col_pos, hδ_col_le, hK_col⟩ :=
        hColSurf
      obtain ⟨hComp_K, hNe_K_imp⟩ := hSurfCompNe K
      have hNe_K : (annSurfCarrier K).Nonempty := hNe_K_imp hK_ne

      have hK_in_intY : annSurfCarrier K ⊆ interior Y_m := by
        intro z hz
        rcases hK_rad hz with ⟨x, ⟨hx0, hlo, hhi⟩, rfl⟩
        exact hRing_in_Y ⟨x, ⟨by dsimp [c₁, δ_x] at hx0 ⊢; linarith, by linarith, by linarith⟩, rfl⟩
      have hK_in_Y : annSurfCarrier K ⊆ Y_m := fun z hz => interior_subset (hK_in_intY hz)

      let radDev : R3 → ℝ := fun z =>
        |max (|h_tilde_inv z 1 - p.1|) (|h_tilde_inv z 2 - p.2|) - r₀|
      have hContOn_inv_K : ContinuousOn h_tilde_inv (annSurfCarrier K) :=
        hCont_inv.mono (hK_in_Y.trans hSub_Y)
      have hCont_radDev : ContinuousOn radDev (annSurfCarrier K) := by
        have hc1 : ContinuousOn (fun z => |h_tilde_inv z 1 - p.1|) (annSurfCarrier K) :=
          (((hCont_coord 1).comp_continuousOn hContOn_inv_K).sub continuousOn_const).abs
        have hc2 : ContinuousOn (fun z => |h_tilde_inv z 2 - p.2|) (annSurfCarrier K) :=
          (((hCont_coord 2).comp_continuousOn hContOn_inv_K).sub continuousOn_const).abs
        have hcm : ContinuousOn (fun z => max (|h_tilde_inv z 1 - p.1|) (|h_tilde_inv z 2 - p.2|))
            (annSurfCarrier K) :=
          (continuous_fst.max continuous_snd).comp_continuousOn (hc1.prodMk hc2)
        exact (hcm.sub continuousOn_const).abs

      obtain ⟨z_star, hz_star, hMax_rad⟩ := hComp_K.exists_isMaxOn hNe_K hCont_radDev
      have hz_star_lt : radDev z_star < δ_r := by
        rcases hK_rad hz_star with ⟨x, ⟨_, hlo, hhi⟩, rfl⟩
        dsimp only [radDev]; rw [hLeft_ht]
        exact abs_lt.mpr ⟨by linarith, by linarith⟩

      let μ_r : ℝ := min (δ_r / 2) ((δ_r - radDev z_star) / 2)
      have hμ_pos : 0 < μ_r := lt_min (by linarith) (by linarith)
      have hμ_le : 2 * μ_r ≤ δ_r := by
        have : μ_r ≤ δ_r / 2 := min_le_left _ _; linarith
      have hK_rad_margin : ∀ z ∈ annSurfCarrier K, radDev z ≤ δ_r - 2 * μ_r := by
        intro z hz
        have h1 : radDev z ≤ radDev z_star := isMaxOn_iff.mp hMax_rad z hz
        have h2 : μ_r ≤ (δ_r - radDev z_star) / 2 := min_le_right _ _
        linarith

      obtain ⟨Φ_step, hGPA_Φstep, hΦstep_col, hΦstep_err⟩ :=
        hMakePhi (min (δ_col / 16) (μ_r / 8)) (lt_min (by linarith) (by linarith))

      let ℓ_trim : ℝ := c_a - (14 / 16 : ℝ) * δ_col
      let ℓ₁' : ℝ := c_a - (8 / 16 : ℝ) * δ_col
      let ℓ₂ : ℝ := c_a - (6 / 16 : ℝ) * δ_col
      let ℓ₃ : ℝ := c_a - (4 / 16 : ℝ) * δ_col
      let ρ_step : R3 → ℝ := fun z => max (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|)
      let F_open : Set R3 := {z : R3 | z ∈ annSurfCarrier K ∧ |Φ_step z 0| < ℓ₁'}
      let F_core : Set R3 := {z : R3 | z ∈ annSurfCarrier K ∧ |Φ_step z 0| ≤ ℓ₂}
      let U_tube : Set R3 :=
        h_tilde '' {x : R3 | |x 0| < ℓ₁' ∧
          |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| < δ_r - (3 / 2 : ℝ) * μ_r}
      let U_win : Set R3 :=
        {z : R3 | z ∈ interior Y_m ∧ |Φ_step z 0| < ℓ₁' ∧
          |ρ_step z - r₀| < δ_r - (11 / 8 : ℝ) * μ_r}

      obtain ⟨γ₀, hCont_γ₀, hLoop_γ₀, hMaps_γ₀, hEss_Fopen, hNull_Utube⟩ :=
        high_genus_square_tube_essential_loop
          cut_surf_by_planes_preserves_surf_and_chi
          planar_square_frame_tri_surf_zero_chi
          high_genus_torus_winding_kernel_loop
          η hη h_tilde h_tilde_inv Φ_step Y_m p r₀ δ_r δ_col μ_r K
          hCont_ht hCont_inv hLeft_ht hPA_ht hSub_Y hK_in_Y hδ_pos hr₀_ge hμ_pos hμ_le
          hGPA_Φstep hΦstep_col hΦstep_err
          ⟨hColSurf, hδ_col_pos, hδ_col_le, hK_col, hK_rad_margin, hChi_ge4⟩

      obtain ⟨c_shell, c_slit, Ψ_K, Φ_bic, π₀, ρ_out, cells_core, cells_MK,
          O_Bp, O_Bm, S_pos, K_ext_pos, S_neg, K_ext_neg,
          hc_shell, hc_slit, hComp_W, hPart_W, hSub_UW, hSub_FW, hW_in_tube,
          hCont_Ψ, hNonneg_Ψ, hAff_Ψ, hZero_Ψ, hCont_bic, hAbs_bic,
          hComp_MK, hPart_MK, hMan3_MK, hInt_MK_lt, hOpen_OBp, hOpen_OBm, hOBp_eq, hOBm_eq,
          hCont_π, hMaps_π, hId_π, hCont_ρ, hMaps_ρ, hId_ρ, hPos_ρ, hNeg_ρ,
          hOri_Sp, hOri_Kep, hCar_Sp, hSp_in_bdry, hKep_ge, hInter_Sp, hBdry_Sp_eq,
          hClopen_Kep, hCol_Sp, hCol_ℓ3_Sp, hChi_Sp, hLift_Bp,
          hOri_Sm, hOri_Kem, hCar_Sm, hSm_in_bdry, hKem_ge, hInter_Sm, hBdry_Sm_eq,
          hClopen_Kem, hCol_Sm, hCol_ℓ3_Sm, hChi_Sm, hLift_Bm⟩ :=
        square_tube_core_unsigned_slit_manifold _hTK
          arrangement_face_poset_barycenters_and_carrier_bij
          cut_surf_by_planes_preserves_surf_and_chi
          η hη h_tilde h_tilde_inv Φ_step Y_m cells_Ym p r₀ δ_r δ_col μ_r K
          hCont_ht hOpen_ht hCont_inv hLeft_ht hPA_ht
          hComp_Y hPart_Y hSub_Y hδ_pos hr₀_ge hμ_pos hμ_le hRing_in_Y
          hGPA_Φstep hΦstep_col hΦstep_err
          ⟨hColSurf, hδ_col_pos, hδ_col_le, hK_col, hK_rad_margin⟩

      let W_core : Set R3 := {z : R3 | z ∈ Y_m ∧ |Φ_step z 0| ≤ ℓ₂ ∧ |ρ_step z - r₀| ≤ c_shell}
      let M_K : Set R3 := {z : R3 | z ∈ W_core ∧ c_slit ≤ Ψ_K z}

      have hCont_Φ0 : Continuous (fun z => Φ_step z 0) := (hGPA_Φstep 0).1
      have hCont_Φ1 : Continuous (fun z => Φ_step z 1) := (hGPA_Φstep 1).1
      have hCont_Φ2 : Continuous (fun z => Φ_step z 2) := (hGPA_Φstep 2).1
      have hCont_ρs : Continuous ρ_step :=
        ((hCont_Φ1.sub continuous_const).abs).max ((hCont_Φ2.sub continuous_const).abs)
      have hOpen_Uwin : IsOpen U_win :=
        isOpen_interior.inter
          ((isOpen_lt hCont_Φ0.abs continuous_const).inter
            (isOpen_lt (hCont_ρs.sub continuous_const).abs continuous_const))

      have hRho_diff : ∀ z ∈ Y_m,
          |ρ_step z - max (|h_tilde_inv z 1 - p.1|) (|h_tilde_inv z 2 - p.2|)| < μ_r / 8 := by
        intro z hzY
        have hd1 : |Φ_step z 1 - h_tilde_inv z 1| < μ_r / 8 :=
          lt_of_lt_of_le (hΦstep_err z hzY 1) (min_le_right _ _)
        have hd2 : |Φ_step z 2 - h_tilde_inv z 2| < μ_r / 8 :=
          lt_of_lt_of_le (hΦstep_err z hzY 2) (min_le_right _ _)
        have ha1 : |(|Φ_step z 1 - p.1| - |h_tilde_inv z 1 - p.1|)| < μ_r / 8 := by
          refine lt_of_le_of_lt ?_ hd1
          calc |(|Φ_step z 1 - p.1| - |h_tilde_inv z 1 - p.1|)|
              ≤ |(Φ_step z 1 - p.1) - (h_tilde_inv z 1 - p.1)| := abs_abs_sub_abs_le_abs_sub _ _
            _ = |Φ_step z 1 - h_tilde_inv z 1| := by ring_nf
        have ha2 : |(|Φ_step z 2 - p.2| - |h_tilde_inv z 2 - p.2|)| < μ_r / 8 := by
          refine lt_of_le_of_lt ?_ hd2
          calc |(|Φ_step z 2 - p.2| - |h_tilde_inv z 2 - p.2|)|
              ≤ |(Φ_step z 2 - p.2) - (h_tilde_inv z 2 - p.2)| := abs_abs_sub_abs_le_abs_sub _ _
            _ = |Φ_step z 2 - h_tilde_inv z 2| := by ring_nf
        rcases abs_lt.mp ha1 with ⟨h1lo, h1hi⟩
        rcases abs_lt.mp ha2 with ⟨h2lo, h2hi⟩
        dsimp only [ρ_step]; rw [abs_lt]; refine ⟨?_, ?_⟩
        · have hm_le : max (|h_tilde_inv z 1 - p.1|) (|h_tilde_inv z 2 - p.2|) <
              max (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|) + μ_r / 8 :=
            max_lt (by linarith [le_max_left (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|)])
                   (by linarith [le_max_right (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|)])
          linarith
        · have hm_hi : max (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|) <
              max (|h_tilde_inv z 1 - p.1|) (|h_tilde_inv z 2 - p.2|) + μ_r / 8 :=
            max_lt (by linarith [le_max_left (|h_tilde_inv z 1 - p.1|) (|h_tilde_inv z 2 - p.2|)])
                   (by linarith [le_max_right (|h_tilde_inv z 1 - p.1|) (|h_tilde_inv z 2 - p.2|)])
          linarith

      have hUtube_sub_Uwin : U_tube ⊆ U_win := by
        rintro z ⟨x, ⟨hx0_lt, hxm_lt⟩, rfl⟩
        have hz_intY : h_tilde x ∈ interior Y_m := by
          apply hRing_in_Y
          refine ⟨x, ⟨?_, ?_, ?_⟩, rfl⟩
          · dsimp [ℓ₁', c_a, c₁, δ_x] at hx0_lt hδ_col_le ⊢; linarith
          · linarith [(abs_lt.mp hxm_lt).1]
          · linarith [(abs_lt.mp hxm_lt).2]
        have hzY : h_tilde x ∈ Y_m := interior_subset hz_intY
        have hρ_lt : |ρ_step (h_tilde x) - r₀| < δ_r - (11 / 8 : ℝ) * μ_r := by
          have hd := hRho_diff (h_tilde x) hzY
          rw [hLeft_ht] at hd
          have htri : |ρ_step (h_tilde x) - r₀| ≤
              |ρ_step (h_tilde x) - max (|x 1 - p.1|) (|x 2 - p.2|)| +
              |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| := by
            calc |ρ_step (h_tilde x) - r₀|
                = |(ρ_step (h_tilde x) - max (|x 1 - p.1|) (|x 2 - p.2|)) +
                   (max (|x 1 - p.1|) (|x 2 - p.2|) - r₀)| := by ring_nf
              _ ≤ _ := abs_add_le _ _
          linarith
        have hΦ0_lt : |Φ_step (h_tilde x) 0| < ℓ₁' := by
          by_cases hnear : |x 0| ≤ ℓ₁' - δ_col / 16
          · have hd0 : |Φ_step (h_tilde x) 0 - x 0| < δ_col / 16 := by
              have h := lt_of_lt_of_le (hΦstep_err (h_tilde x) hzY 0) (min_le_left _ _)
              rwa [hLeft_ht] at h
            have htri : |Φ_step (h_tilde x) 0| ≤ |x 0| + |Φ_step (h_tilde x) 0 - x 0| := by
              calc |Φ_step (h_tilde x) 0| = |x 0 + (Φ_step (h_tilde x) 0 - x 0)| := by ring_nf
                _ ≤ _ := abs_add_le _ _
            linarith
          · have hx0_gt : ℓ₁' - δ_col / 16 < |x 0| := not_le.mp hnear
            have hEq_col : Φ_step (h_tilde x) = x := by
              apply hΦstep_col x
              · dsimp [ℓ₁', c_a, c₁, δ_x] at hx0_gt hδ_col_le ⊢; linarith
              · dsimp [ℓ₁', c_a, c₁, δ_x] at hx0_lt hδ_col_le ⊢; linarith
              · linarith [(abs_lt.mp hxm_lt).1]
              · linarith [(abs_lt.mp hxm_lt).2]
            rw [hEq_col]; exact hx0_lt
        exact ⟨hz_intY, hΦ0_lt, hρ_lt⟩

      have hNull_Uwin : IsNullhomotopicLoopIn U_win γ₀ := by
        rcases hNull_Utube with ⟨H, hContH, hMapsH, hEndH, hPerH⟩
        exact ⟨H, hContH, fun s hs t ht => hUtube_sub_Uwin (hMapsH s hs t ht), hEndH, hPerH⟩

      have hMaps_γ₀_win_core : Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (U_win ∩ F_core) := by
        intro t ht
        obtain ⟨hzK, hz0_le⟩ := hMaps_γ₀ ht
        have hz_intY : γ₀ t ∈ interior Y_m := hK_in_intY hzK
        have hzY : γ₀ t ∈ Y_m := interior_subset hz_intY
        have hd := hRho_diff (γ₀ t) hzY
        have hm := hK_rad_margin (γ₀ t) hzK
        have hρ_lt : |ρ_step (γ₀ t) - r₀| < δ_r - (11 / 8 : ℝ) * μ_r := by
          have htri : |ρ_step (γ₀ t) - r₀| ≤
              |ρ_step (γ₀ t) - max (|h_tilde_inv (γ₀ t) 1 - p.1|) (|h_tilde_inv (γ₀ t) 2 - p.2|)| +
              radDev (γ₀ t) := by
            dsimp only [radDev]
            calc |ρ_step (γ₀ t) - r₀|
                = |(ρ_step (γ₀ t) - max (|h_tilde_inv (γ₀ t) 1 - p.1|) (|h_tilde_inv (γ₀ t) 2 - p.2|)) +
                   (max (|h_tilde_inv (γ₀ t) 1 - p.1|) (|h_tilde_inv (γ₀ t) 2 - p.2|) - r₀)| := by ring_nf
              _ ≤ _ := abs_add_le _ _
          linarith
        exact ⟨⟨hz_intY, by dsimp [ℓ_trim, ℓ₁', c_a, c₁, δ_x] at hz0_le ⊢; linarith, hρ_lt⟩,
          ⟨hzK, by dsimp [ℓ_trim, ℓ₂, c_a, c₁, δ_x] at hz0_le ⊢; linarith⟩⟩

      have hEss_Fcore : ¬ IsNullhomotopicLoopIn F_core γ₀ := by
        intro hNull_fc
        let clamp_trim : ℝ → ℝ := fun s => max (-ℓ_trim) (min ℓ_trim s)
        let g_hi : R3 → R3 := fun z =>
          h_tilde (BraidClosure.mkR3 (clamp_trim (Φ_step z 0)) (Φ_step z 1) (Φ_step z 2))
        let ρ_fc : R3 → R3 := fun z =>
          if |Φ_step z 0| ≤ ℓ_trim then z else g_hi z
        have hCont_ghi : Continuous g_hi := by
          refine hCont_ht.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_))
          fin_cases i <;> dsimp [BraidClosure.mkR3, clamp_trim]
          · exact continuous_const.max (continuous_const.min hCont_Φ0)
          · exact hCont_Φ1
          · exact hCont_Φ2
        have hClosed_K : IsClosed (annSurfCarrier K) := hComp_K.isClosed
        have hClosed_Fcore : IsClosed F_core :=
          hClosed_K.inter (isClosed_le hCont_Φ0.abs continuous_const)
        let F_lo : Set R3 := {z : R3 | z ∈ F_core ∧ |Φ_step z 0| ≤ ℓ_trim}
        let F_hi : Set R3 := {z : R3 | z ∈ F_core ∧ ℓ_trim ≤ |Φ_step z 0|}
        have hClosed_Flo : IsClosed F_lo :=
          hClosed_Fcore.inter (isClosed_le hCont_Φ0.abs continuous_const)
        have hClosed_Fhi : IsClosed F_hi :=
          hClosed_Fcore.inter (isClosed_le continuous_const hCont_Φ0.abs)
        have hFcore_union : F_core = F_lo ∪ F_hi := by
          ext z; constructor
          · intro hz; rcases le_total (|Φ_step z 0|) ℓ_trim with hle | hge
            · exact Or.inl ⟨hz, hle⟩
            · exact Or.inr ⟨hz, hge⟩
          · rintro (h | h) <;> exact h.1
        have hℓ_trim_pos : 0 < ℓ_trim := by
          dsimp [ℓ_trim, c_a, c₁, δ_x] at hδ_col_le ⊢; linarith
        have hFhi_collar : ∀ z ∈ F_hi,
            ∃ x : R3, c_a - δ_col ≤ |x 0| ∧ |x 0| ≤ c₁ ∧
              max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ ∧ z = h_tilde x ∧ Φ_step z = x := by
          rintro z ⟨⟨hzK, _⟩, hz_ge⟩
          have hzY : z ∈ Y_m := hK_in_Y hzK
          have hd0 : |Φ_step z 0 - h_tilde_inv z 0| < δ_col / 16 :=
            lt_of_lt_of_le (hΦstep_err z hzY 0) (min_le_left _ _)
          have hinv0_ge : c_a - δ_col ≤ |h_tilde_inv z 0| := by
            have htri : |Φ_step z 0| ≤ |h_tilde_inv z 0| + |Φ_step z 0 - h_tilde_inv z 0| := by
              calc |Φ_step z 0| = |h_tilde_inv z 0 + (Φ_step z 0 - h_tilde_inv z 0)| := by ring_nf
                _ ≤ _ := abs_add_le _ _
            dsimp [ℓ_trim] at hz_ge; linarith
          have hmem : z ∈ {w : R3 | w ∈ annSurfCarrier K ∧ c_a - δ_col ≤ |h_tilde_inv w 0|} :=
            ⟨hzK, hinv0_ge⟩
          rw [hK_col] at hmem
          rcases hmem with ⟨x, ⟨hx0_lo, hx0_hi, hxm⟩, rfl⟩
          have hΦx : Φ_step (h_tilde x) = x := by
            apply hΦstep_col x
            · dsimp [c_a, c₁, δ_x] at hδ_col_le hx0_lo ⊢; linarith
            · dsimp [c₁, δ_x] at hx0_hi ⊢; linarith
            · rw [hxm]; linarith
            · rw [hxm]; linarith
          exact ⟨x, hx0_lo, hx0_hi, hxm, rfl, hΦx⟩
        have hEqOn_Flo : Set.EqOn ρ_fc id F_lo := by
          rintro z ⟨_, hle⟩; dsimp only [ρ_fc]; simp only [hle, ↓reduceIte, id_eq]
        have hEqOn_Fhi : Set.EqOn ρ_fc g_hi F_hi := by
          intro z hz
          by_cases hle : |Φ_step z 0| ≤ ℓ_trim
          · dsimp only [ρ_fc]; simp only [hle, ↓reduceIte]
            obtain ⟨x, _, _, _, rfl, hΦx⟩ := hFhi_collar z hz
            have hx_abs : |x 0| = ℓ_trim := le_antisymm (hΦx ▸ hle) (hΦx ▸ hz.2)
            rcases abs_le.mp (le_of_eq hx_abs) with ⟨hx_lo, hx_hi⟩
            have hcl : clamp_trim (x 0) = x 0 := by
              dsimp only [clamp_trim]; rw [min_eq_right hx_hi, max_eq_right hx_lo]
            have hmk : BraidClosure.mkR3 (clamp_trim (Φ_step (h_tilde x) 0))
                (Φ_step (h_tilde x) 1) (Φ_step (h_tilde x) 2) = x := by
              rw [hΦx, hcl]; ext i; fin_cases i <;> rfl
            dsimp only [g_hi]; rw [hmk]
          · dsimp only [ρ_fc]; simp only [hle, ↓reduceIte]
        have hCont_ρfc : ContinuousOn ρ_fc F_core := by
          rw [hFcore_union]
          exact (continuousOn_id.congr hEqOn_Flo).union_of_isClosed
            (hCont_ghi.continuousOn.congr hEqOn_Fhi) hClosed_Flo hClosed_Fhi
        have hMaps_ρfc : Set.MapsTo ρ_fc F_core F_open := by
          intro z hz; rw [hFcore_union] at hz
          rcases hz with hlo | hhi
          · rw [hEqOn_Flo hlo]
            exact ⟨hlo.1.1, lt_of_le_of_lt hlo.2 (by dsimp [ℓ_trim, ℓ₁']; linarith)⟩
          · rw [hEqOn_Fhi hhi]
            obtain ⟨x, _, _, hxm, rfl, hΦx⟩ := hFhi_collar z hhi
            have hx0_ge : ℓ_trim ≤ |x 0| := hΦx ▸ hhi.2
            have hcl_abs : |clamp_trim (x 0)| = ℓ_trim := by
              dsimp only [clamp_trim]
              rcases le_abs.mp hx0_ge with hpos | hneg
              · rw [min_eq_left hpos, max_eq_right (by linarith), abs_of_pos hℓ_trim_pos]
              · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_neg, abs_of_pos hℓ_trim_pos]
            let x' : R3 := BraidClosure.mkR3 (clamp_trim (x 0)) (x 1) (x 2)
            have hghi_eq : g_hi (h_tilde x) = h_tilde x' := by dsimp [g_hi, x']; rw [hΦx]
            rw [hghi_eq]
            have hx'0 : x' 0 = clamp_trim (x 0) := rfl
            have hx'1 : x' 1 = x 1 := rfl
            have hx'2 : x' 2 = x 2 := rfl
            have hx'_col_mem : h_tilde x' ∈
                h_tilde '' {u : R3 | c_a - δ_col ≤ |u 0| ∧ |u 0| ≤ c₁ ∧
                  max (|u 1 - p.1|) (|u 2 - p.2|) = r₀} := by
              refine ⟨x', ⟨?_, ?_, ?_⟩, rfl⟩
              · rw [hx'0, hcl_abs]; dsimp [ℓ_trim]; linarith
              · rw [hx'0, hcl_abs]; dsimp [ℓ_trim, c_a, c₁, δ_x] at hδ_col_le ⊢; linarith
              · rw [hx'1, hx'2]; exact hxm
            rw [← hK_col] at hx'_col_mem
            have hΦx' : Φ_step (h_tilde x') = x' := by
              apply hΦstep_col x'
              · rw [hx'0, hcl_abs]; dsimp [ℓ_trim, c_a, c₁, δ_x] at hδ_col_le ⊢; linarith
              · rw [hx'0, hcl_abs]; dsimp [ℓ_trim, c_a, c₁, δ_x] at hδ_col_le ⊢; linarith
              · rw [hx'1, hx'2, hxm]; linarith
              · rw [hx'1, hx'2, hxm]; linarith
            refine ⟨hx'_col_mem.1, ?_⟩
            rw [hΦx', hx'0, hcl_abs]; dsimp [ℓ_trim, ℓ₁']; linarith
        rcases hNull_fc with ⟨H, hContH, hMapsH, hEndH, hPerH⟩
        apply hEss_Fopen
        refine ⟨ρ_fc ∘ H, hCont_ρfc.comp hContH (fun q hq => hMapsH q.1 hq.1 q.2 hq.2),
          fun s hs t ht => hMaps_ρfc (hMapsH s hs t ht), ?_,
          fun s hs => by simp only [Function.comp_apply, hPerH s hs]⟩
        intro t ht
        have hγt_lo : |Φ_step (γ₀ t) 0| ≤ ℓ_trim := (hMaps_γ₀ ht).2
        have hγ0_lo : |Φ_step (γ₀ 0) 0| ≤ ℓ_trim := (hMaps_γ₀ ⟨le_rfl, zero_le_one⟩).2
        simp only [Function.comp_apply, (hEndH t ht).1, (hEndH t ht).2]
        dsimp only [ρ_fc]
        simp only [hγt_lo, hγ0_lo, ↓reduceIte, and_self]

      obtain ⟨γ_star, hCont_γs, hLoop_γs, hNull_MK_γs, hBranch_γs⟩ :=
        nullhomotopy_unsigned_level_cut_innermost_loop
          W_core U_win F_core M_K (O_Bp ∩ (M_K \ interior M_K)) (O_Bm ∩ (M_K \ interior M_K))
          cells_core c_slit Ψ_K Φ_bic π₀ ρ_out γ₀
          ⟨by linarith [hc_slit.1], by linarith [hc_slit.2]⟩
          hComp_W hPart_W hOpen_Uwin hSub_UW hSub_FW rfl hOBp_eq hOBm_eq
          hCont_Ψ hNonneg_Ψ hAff_Ψ hZero_Ψ hCont_bic hAbs_bic
          hCont_π hMaps_π hId_π hCont_ρ hMaps_ρ hId_ρ hPos_ρ hNeg_ρ
          (fun α h1 h2 h3 => (hLift_Bp α h1 h2 h3).1)
          (fun α h1 h2 h3 => (hLift_Bm α h1 h2 h3).1)
          hCont_γ₀ hLoop_γ₀ hMaps_γ₀_win_core hEss_Fcore hNull_Uwin

      have hNextSurf : ∃ K' : List AnnTri3,
          IsCollarSquareTubeSurf h_tilde h_tilde_inv c₁ c_a p r₀ δ_r K' ∧
          annNegTwoChi K' + 4 ≤ annNegTwoChi K := by
        rcases hBranch_γs with ⟨hMaps_γs, hEss_γs⟩ | ⟨hMaps_γs, hEss_γs⟩
        · obtain ⟨E_Δ, hPA_E, hInj_E, hSub_E, hBdry_E, hRim_E, hEss_rim⟩ :=
            _hLoop M_K cells_MK O_Bp γ_star
              hComp_MK hPart_MK hMan3_MK hOpen_OBp
              hCont_γs hLoop_γs hMaps_γs hNull_MK_γs hEss_γs
          obtain ⟨K', hCol_K', hChi_K'⟩ :=
            square_tube_handle_excision_and_cap_surgery w_ray_engine_and_triangle
              η hη h_tilde h_tilde_inv Φ_step E_Δ p r₀ δ_r δ_col
              S_pos K_ext_pos W_core M_K O_Bp
              hCont_ht hCont_inv hLeft_ht hδ_pos hr₀_ge hGPA_Φstep
              ⟨hδ_col_pos, hδ_col_le, hΦstep_col, hW_in_tube, hOri_Sp, hOri_Kep,
               by rw [hCar_Sp]; exact fun _ hy => hy.1,
               hSp_in_bdry, hKep_ge, hInter_Sp, hBdry_Sp_eq, hClopen_Kep,
               hCol_Sp, hCol_ℓ3_Sp, fun _ hy => hy.1, hInt_MK_lt,
               by
                 intro y hy
                 rw [hOBp_eq] at hy
                 rw [hCar_Sp]
                 exact ⟨⟨hSub_UW hy.1, hy.2.1, hy.2.2⟩, hy.1.2.1⟩,
               fun α h1 h2 h3 => (hLift_Bp α h1 h2 h3).2,
               hPA_E, hInj_E, hSub_E, hBdry_E, hRim_E, hEss_rim⟩
          exact ⟨K', hCol_K', by linarith [hChi_K', hChi_Sp]⟩
        · obtain ⟨E_Δ, hPA_E, hInj_E, hSub_E, hBdry_E, hRim_E, hEss_rim⟩ :=
            _hLoop M_K cells_MK O_Bm γ_star
              hComp_MK hPart_MK hMan3_MK hOpen_OBm
              hCont_γs hLoop_γs hMaps_γs hNull_MK_γs hEss_γs
          obtain ⟨K', hCol_K', hChi_K'⟩ :=
            square_tube_handle_excision_and_cap_surgery w_ray_engine_and_triangle
              η hη h_tilde h_tilde_inv Φ_step E_Δ p r₀ δ_r δ_col
              S_neg K_ext_neg W_core M_K O_Bm
              hCont_ht hCont_inv hLeft_ht hδ_pos hr₀_ge hGPA_Φstep
              ⟨hδ_col_pos, hδ_col_le, hΦstep_col, hW_in_tube, hOri_Sm, hOri_Kem,
               by rw [hCar_Sm]; exact fun _ hy => hy.1,
               hSm_in_bdry, hKem_ge, hInter_Sm, hBdry_Sm_eq, hClopen_Kem,
               hCol_Sm, hCol_ℓ3_Sm, fun _ hy => hy.1, hInt_MK_lt,
               by
                 intro y hy
                 rw [hOBm_eq] at hy
                 rw [hCar_Sm]
                 exact ⟨⟨hSub_UW hy.1, hy.2.1, hy.2.2⟩, hy.1.2.1⟩,
               fun α h1 h2 h3 => (hLift_Bm α h1 h2 h3).2,
               hPA_E, hInj_E, hSub_E, hBdry_E, hRim_E, hEss_rim⟩
          exact ⟨K', hCol_K', by linarith [hChi_K', hChi_Sm]⟩

      obtain ⟨K', hCol_K', hChi_drop⟩ := hNextSurf
      obtain ⟨g', hg'⟩ := hGenusOf K' hCol_K'
      have hg'_lt : g' < g := by omega
      exact ih g' hg'_lt K' hCol_K' hg'

  exact hInduct g₀ K₀ hK₀_col hg₀


theorem collar_aligned_annulus_bdry_invariance (_hTK : PAOrientedToolkitProp)
    (hWind : WindingEngineSpec)
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h_tilde h_tilde_inv : R3 → R3)
    (c_in : ℝ) (p : ℝ × ℝ) (r₀ : ℝ)
    (K domTris : List AnnTri3) (f_A : R3 → R3)
    (hCont_ht : Continuous h_tilde)
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hPA_ht : ∀ N : ℕ, 1 ≤ N →
      IsPiecewiseAffineMapOn
        {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N : ℝ) ∧ |x 2| ≤ (N : ℝ)} h_tilde)
    (hcin_lo : 1 - η < c_in)
    (hcin_hi : c_in < 1 - (3 / 4 : ℝ) * η)
    (hr₀_pos : 0 < r₀)
    (hK_ne : K ≠ [])
    (hOri_K : IsOrientedTriSurf2 K)
    (hPA_f : IsPAOnTriSurf domTris (sqTubeDom (1 - (3 / 4 : ℝ) * η) p r₀) f_A)
    (hInj_f : Set.InjOn f_A (sqTubeDom (1 - (3 / 4 : ℝ) * η) p r₀))
    (hImg_f : f_A '' sqTubeDom (1 - (3 / 4 : ℝ) * η) p r₀ = annSurfCarrier K)
    (hCol_f : ∀ x ∈ sqTubeDom (1 - (3 / 4 : ℝ) * η) p r₀, c_in ≤ |x 0| → f_A x = h_tilde x) :
    annBdryCarrier K =
      h_tilde '' {x : R3 | |x 0| = 1 - (3 / 4 : ℝ) * η ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} :=
by
  
  have hNormSq : ∀ u : R3, ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    intro u
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]

  have hInnerApply : ∀ u v : R3, inner ℝ u v = v 0 * u 0 + v 1 * u 1 + v 2 * u 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp

  have hBaryIff : ∀ (p₀ p₁ p₂ y : R3),
      y ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) ↔
        ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          y = α₀ • p₀ + α₁ • p₁ + α₂ • p₂ := by
    intro p₀ p₁ p₂ y
    constructor
    · intro hy
      have hne : ({p₁, p₂} : Set R3).Nonempty := ⟨p₁, Set.mem_insert _ _⟩
      rw [convexHull_insert hne, convexHull_pair, mem_convexJoin] at hy
      rcases hy with ⟨a, ha, b, hb, hy_ab⟩
      rw [Set.mem_singleton_iff] at ha
      subst ha
      rw [segment_eq_image] at hb hy_ab
      rcases hb with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      rcases hy_ab with ⟨s, ⟨hs0, hs1⟩, rfl⟩
      refine ⟨1 - s, s * (1 - t), s * t, by linarith,
        mul_nonneg hs0 (by linarith), mul_nonneg hs0 ht0, by ring, ?_⟩
      ext i; simp; ring
    · rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum, rfl⟩
      by_cases h12 : α₁ + α₂ = 0
      · have h1 : α₁ = 0 := by linarith
        have h2 : α₂ = 0 := by linarith
        have h0 : α₀ = 1 := by linarith
        rw [h0, h1, h2]
        simp only [one_smul, zero_smul, add_zero]
        exact subset_convexHull ℝ ({p₀, p₁, p₂} : Set R3) (by simp)
      · have h12_pos : 0 < α₁ + α₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        have hq : (α₁ / (α₁ + α₂)) • p₁ + (α₂ / (α₁ + α₂)) • p₂ ∈
            convexHull ℝ ({p₀, p₁, p₂} : Set R3) :=
          convex_convexHull ℝ ({p₀, p₁, p₂} : Set R3)
            (subset_convexHull ℝ ({p₀, p₁, p₂} : Set R3) (by simp))
            (subset_convexHull ℝ ({p₀, p₁, p₂} : Set R3) (by simp))
            (div_nonneg hα₁ (le_of_lt h12_pos))
            (div_nonneg hα₂ (le_of_lt h12_pos))
            (by field_simp [h12])
        have hy' : α₀ • p₀ + (α₁ + α₂) • ((α₁ / (α₁ + α₂)) • p₁ + (α₂ / (α₁ + α₂)) • p₂) ∈
            convexHull ℝ ({p₀, p₁, p₂} : Set R3) :=
          convex_convexHull ℝ ({p₀, p₁, p₂} : Set R3)
            (subset_convexHull ℝ ({p₀, p₁, p₂} : Set R3) (by simp)) hq
            hα₀ (le_of_lt h12_pos) (by linarith)
        convert hy' using 1
        ext i; simp; field_simp [h12]; ring

  have hOpenBaryPos : ∀ (p₀ p₁ p₂ y : R3),
      y ∉ surfTriEdges (p₀, p₁, p₂) →
      ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
        y = α₀ • p₀ + α₁ • p₁ + α₂ • p₂ →
        0 < α₀ ∧ 0 < α₁ ∧ 0 < α₂ := by
    intro p₀ p₁ p₂ y hnot α₀ α₁ α₂ h0 h1 h2 hsum hy
    refine ⟨?_, ?_, ?_⟩
    · rcases eq_or_lt_of_le h0 with rfl | hpos
      · exfalso; apply hnot; left; right
        rw [segment_eq_image]
        refine ⟨α₂, ⟨h2, by linarith⟩, ?_⟩
        have h1' : α₁ = 1 - α₂ := by linarith
        rw [hy, h1']; ext i; simp
      · exact hpos
    · rcases eq_or_lt_of_le h1 with rfl | hpos
      · exfalso; apply hnot; right
        rw [segment_eq_image]
        refine ⟨α₀, ⟨h0, by linarith⟩, ?_⟩
        have h2' : α₂ = 1 - α₀ := by linarith
        rw [hy, h2']; ext i; simp; ring
      · exact hpos
    · rcases eq_or_lt_of_le h2 with rfl | hpos
      · exfalso; apply hnot; left; left
        rw [segment_eq_image]
        refine ⟨α₁, ⟨h1, by linarith⟩, ?_⟩
        have h0' : α₀ = 1 - α₁ := by linarith
        rw [hy, h0']; ext i; simp
      · exact hpos

  have hClosedSeg : ∀ u v : R3, IsClosed (segment ℝ u v) := by
    intro u v
    rw [← convexHull_pair]
    exact (((Set.finite_singleton v).insert u).isCompact_convexHull ℝ).isClosed

  have hClosedTri : ∀ t : AnnTri3, IsClosed (annTriSet t) := by
    intro t
    exact ((((Set.finite_singleton t.2.2).insert t.2.1).insert t.1).isCompact_convexHull ℝ).isClosed

  have hClosedBdry : ∀ S : List AnnTri3, IsClosed (annBdryCarrier S) := by
    intro S
    have hEq : annBdryCarrier S = ⋃ e ∈ {e : R3 × R3 | e ∈ annBdryEdges S}, segment ℝ e.1 e.2 := by
      ext y; simp [annBdryCarrier]
    rw [hEq]
    exact Set.Finite.isClosed_biUnion (List.finite_toSet (annBdryEdges S))
      (fun e _ => hClosedSeg e.1 e.2)

  have hAvoidListOnLine : ∀ (p₀ v : R3), v ≠ 0 →
      ∀ (t_lo t_hi : ℝ), t_lo < t_hi →
      ∀ (L : List R3), ∃ t_star : ℝ, t_lo < t_star ∧ t_star < t_hi ∧ p₀ + t_star • v ∉ L := by
    intro p₀ v hv t_lo t_hi hlt L
    let N : ℕ := L.length
    let τ : Fin (N + 1) → ℝ := fun k =>
      t_lo + ((k.val : ℝ) + 1) / ((N : ℝ) + 2) * (t_hi - t_lo)
    have hτ_mem : ∀ k : Fin (N + 1), t_lo < τ k ∧ τ k < t_hi := by
      intro k
      have hk_lt : (k.val : ℝ) < (N : ℝ) + 1 := by exact_mod_cast k.isLt
      have hk_nn : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
      have hden : (0 : ℝ) < (N : ℝ) + 2 := by linarith
      have hdiv0 : 0 < ((k.val : ℝ) + 1) / ((N : ℝ) + 2) := div_pos (by linarith) hden
      have hdiv1 : ((k.val : ℝ) + 1) / ((N : ℝ) + 2) < 1 := (div_lt_one hden).mpr (by linarith)
      have hdiff : 0 < t_hi - t_lo := by linarith
      have hp1 : 0 < ((k.val : ℝ) + 1) / ((N : ℝ) + 2) * (t_hi - t_lo) := mul_pos hdiv0 hdiff
      have hp2 : ((k.val : ℝ) + 1) / ((N : ℝ) + 2) * (t_hi - t_lo) < 1 * (t_hi - t_lo) :=
        mul_lt_mul_of_pos_right hdiv1 hdiff
      exact ⟨by dsimp [τ]; linarith, by dsimp [τ]; linarith⟩
    by_contra hnone
    have hall : ∀ k : Fin (N + 1), p₀ + (τ k) • v ∈ L := by
      intro k
      by_contra hk_not
      exact hnone ⟨τ k, (hτ_mem k).1, (hτ_mem k).2, hk_not⟩
    let idx : Fin (N + 1) → Fin L.length :=
      fun k => Classical.choose (List.mem_iff_get.mp (hall k))
    have hidx : ∀ k : Fin (N + 1), L.get (idx k) = p₀ + (τ k) • v :=
      fun k => Classical.choose_spec (List.mem_iff_get.mp (hall k))
    have hinj : Function.Injective idx := by
      intro k₁ k₂ heq
      have hget : p₀ + (τ k₁) • v = p₀ + (τ k₂) • v := by
        rw [← hidx k₁, ← hidx k₂, heq]
      have hsmul : (τ k₁ - τ k₂) • v = 0 := by
        calc (τ k₁ - τ k₂) • v = (p₀ + (τ k₁) • v) - (p₀ + (τ k₂) • v) := by
              ext i; simp; ring
          _ = 0 := sub_eq_zero.mpr hget
      have hτ_eq : τ k₁ = τ k₂ := sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_right hv)
      have hden_ne : ((N : ℝ) + 2) ≠ 0 := by positivity
      have hdiff_ne : t_hi - t_lo ≠ 0 := by linarith
      dsimp [τ] at hτ_eq
      have hdiv_eq : ((k₁.val : ℝ) + 1) / ((N : ℝ) + 2) =
          ((k₂.val : ℝ) + 1) / ((N : ℝ) + 2) :=
        mul_right_cancel₀ hdiff_ne (add_left_cancel hτ_eq)
      have hnum_eq : (k₁.val : ℝ) + 1 = (k₂.val : ℝ) + 1 := by
        calc (k₁.val : ℝ) + 1
            = (((k₁.val : ℝ) + 1) / ((N : ℝ) + 2)) * ((N : ℝ) + 2) :=
              (div_mul_cancel₀ _ hden_ne).symm
          _ = (((k₂.val : ℝ) + 1) / ((N : ℝ) + 2)) * ((N : ℝ) + 2) := by rw [hdiv_eq]
          _ = (k₂.val : ℝ) + 1 := div_mul_cancel₀ _ hden_ne
      have hcast_eq : (k₁.val : ℝ) = (k₂.val : ℝ) := by linarith
      exact Fin.ext (Nat.cast_inj.mp hcast_eq)
    have hcard := Fintype.card_le_of_injective idx hinj
    simp only [Fintype.card_fin] at hcard
    dsimp [N] at hcard
    omega

  
  have hDistinctVerts : ∀ t : AnnTri3, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    rintro ⟨a, b, c⟩ hNC
    dsimp only at hNC ⊢
    refine ⟨?_, ?_, ?_⟩
    · intro h; rw [h] at hNC
      exact hNC (by
        have hEq : ({b, b, c} : Set R3) = {b, c} := by ext z; simp
        rw [hEq]; exact collinear_pair ℝ b c)
    · intro h; rw [h] at hNC
      exact hNC (by
        have hEq : ({a, c, c} : Set R3) = {a, c} := by ext z; simp
        rw [hEq]; exact collinear_pair ℝ a c)
    · intro h; rw [h] at hNC
      exact hNC (by
        have hEq : ({a, b, a} : Set R3) = {a, b} := by ext z; simp; tauto
        rw [hEq]; exact collinear_pair ℝ a b)

  have hDisjEdges : ∀ (S : List AnnTri3), S.Nodup → (annDirEdges S).Nodup →
      ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ →
        ∀ e ∈ [(t₁.1, t₁.2.1), (t₁.2.1, t₁.2.2), (t₁.2.2, t₁.1)],
          e ∉ [(t₂.1, t₂.2.1), (t₂.2.1, t₂.2.2), (t₂.2.2, t₂.1)] := by
    intro S hNdS hNdE
    induction S with
    | nil => simp
    | cons u us ih =>
      rcases List.nodup_cons.mp hNdS with ⟨_, hus_nd⟩
      change ([(u.1, u.2.1), (u.2.1, u.2.2), (u.2.2, u.1)] ++ annDirEdges us).Nodup at hNdE
      rcases List.nodup_append.mp hNdE with ⟨_, hus_ndE, hdisj⟩
      intro t₁ ht₁ t₂ ht₂ hne e he₁ he₂
      rcases List.mem_cons.mp ht₁ with rfl | ht₁'
      · rcases List.mem_cons.mp ht₂ with rfl | ht₂'
        · exact hne rfl
        · exact hdisj e he₁ e (List.mem_flatMap.mpr ⟨t₂, ht₂', he₂⟩) rfl
      · rcases List.mem_cons.mp ht₂ with rfl | ht₂'
        · exact hdisj e he₂ e (List.mem_flatMap.mpr ⟨t₁, ht₁', he₁⟩) rfl
        · exact ih hus_nd hus_ndE t₁ ht₁' t₂ ht₂' hne e he₁ he₂

  have hNoOppFan : ∀ (v b c : R3) (arrows : List (R3 × R3)),
      IsValidVertexFan arrows v → (b, c) ∈ arrows → (c, b) ∈ arrows → False := by
    rintro v b c arrows ⟨us, hus_nd, _, hFan⟩ hbc hcb
    rcases hFan with ⟨h3, hPerm⟩ | ⟨h2, hPerm⟩
    · rcases List.mem_map.mp (hPerm.subset hbc) with ⟨i, _, hi⟩
      rcases List.mem_map.mp (hPerm.subset hcb) with ⟨j, _, hj⟩
      rcases Prod.mk.inj hi with ⟨hib, hic⟩
      rcases Prod.mk.inj hj with ⟨hjc, hjb⟩
      have hji : j.val = (i.val + 1) % us.length :=
        (hus_nd.getElem_inj_iff).mp (hjc.trans hic.symm)
      have hij : (j.val + 1) % us.length = i.val :=
        (hus_nd.getElem_inj_iff).mp (hjb.trans hib.symm)
      have hi_lt : i.val < us.length := i.isLt
      have hj_lt : j.val < us.length := j.isLt
      by_cases hi1 : i.val + 1 < us.length <;> by_cases hj1 : j.val + 1 < us.length
      · rw [Nat.mod_eq_of_lt hi1] at hji; rw [Nat.mod_eq_of_lt hj1] at hij; omega
      · rw [Nat.mod_eq_of_lt hi1] at hji
        have hj_eq : j.val + 1 = us.length := by omega
        rw [hj_eq, Nat.mod_self] at hij; omega
      · have hi_eq : i.val + 1 = us.length := by omega
        rw [hi_eq, Nat.mod_self] at hji; rw [Nat.mod_eq_of_lt hj1] at hij; omega
      · have hi_eq : i.val + 1 = us.length := by omega
        rw [hi_eq, Nat.mod_self] at hji; omega
    · rcases List.mem_map.mp (hPerm.subset hbc) with ⟨i, _, hi⟩
      rcases List.mem_map.mp (hPerm.subset hcb) with ⟨j, _, hj⟩
      rcases Prod.mk.inj hi with ⟨hib, hic⟩
      rcases Prod.mk.inj hj with ⟨hjc, hjb⟩
      have hji : j.val = i.val + 1 := (hus_nd.getElem_inj_iff).mp (hjc.trans hic.symm)
      have hij : j.val + 1 = i.val := (hus_nd.getElem_inj_iff).mp (hjb.trans hib.symm)
      omega

  have hNoSameVerts : ∀ (S : List AnnTri3), IsOrientedTriSurf2 S →
      ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ →
        ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ≠ {t₂.1, t₂.2.1, t₂.2.2} := by
    rintro S hOri ⟨a, b, c⟩ ht₁ ⟨x, y, z⟩ ht₂ hne hSetEq
    obtain ⟨hab, _, hca⟩ := hDistinctVerts (a, b, c) (hOri.2.2.1 (a, b, c) ht₁)
    obtain ⟨hxy, hyz, hzx⟩ := hDistinctVerts (x, y, z) (hOri.2.2.1 (x, y, z) ht₂)
    dsimp only at hSetEq
    have hx_mem : x = a ∨ x = b ∨ x = c := by
      have h : x ∈ ({x, y, z} : Set R3) := by simp
      rw [← hSetEq] at h; simpa using h
    have hy_mem : y = a ∨ y = b ∨ y = c := by
      have h : y ∈ ({x, y, z} : Set R3) := by simp
      rw [← hSetEq] at h; simpa using h
    have hz_mem : z = a ∨ z = b ∨ z = c := by
      have h : z ∈ ({x, y, z} : Set R3) := by simp
      rw [← hSetEq] at h; simpa using h
    have ha_verts : a ∈ annSurfVerts S := by
      let _ : DecidableEq R3 := Classical.decEq R3
      exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨(a, b, c), ht₁, by simp⟩)
    have hFan_a := hOri.2.2.2.2 a ha_verts
    have hbc_arr : (b, c) ∈ annLinkArrows S a := by
      unfold annLinkArrows
      exact List.mem_filterMap.mpr ⟨(a, b, c), ht₁, by simp⟩
    have ha_ne_b : a ≠ b := hab
    have ha_ne_c : a ≠ c := hca.symm
    rcases hx_mem with hx | hx | hx <;>
      rcases hy_mem with hy | hy | hy <;>
      rcases hz_mem with hz | hz | hz
    all_goals rw [hx, hy, hz] at ht₂ hne hxy hyz hzx
    all_goals try exact absurd rfl hxy
    all_goals try exact absurd rfl hyz
    all_goals try exact absurd rfl hzx
    · exact hne rfl
    · refine hNoOppFan a b c (annLinkArrows S a) hFan_a hbc_arr ?_
      unfold annLinkArrows
      exact List.mem_filterMap.mpr ⟨(a, c, b), ht₂, by simp⟩
    · refine hNoOppFan a b c (annLinkArrows S a) hFan_a hbc_arr ?_
      unfold annLinkArrows
      exact List.mem_filterMap.mpr ⟨(b, a, c), ht₂, by simp [hab]⟩
    · exact hDisjEdges S hOri.1 hOri.2.1 (a, b, c) ht₁ (b, c, a) ht₂ hne
        (a, b) (by simp) (by simp)
    · exact hDisjEdges S hOri.1 hOri.2.1 (a, b, c) ht₁ (c, a, b) ht₂ hne
        (a, b) (by simp) (by simp)
    · refine hNoOppFan a b c (annLinkArrows S a) hFan_a hbc_arr ?_
      unfold annLinkArrows
      exact List.mem_filterMap.mpr ⟨(c, b, a), ht₂, by simp [ha_ne_c, ha_ne_b]⟩

  have hSharedEdgeInter : ∀ (S : List AnnTri3), IsOrientedTriSurf2 S →
      ∀ τ₁ ∈ S, ∀ τ₂ ∈ S, ∀ u₀ u₁ q₁ q₂ : R3,
        (u₀, u₁) ∈ [(τ₁.1, τ₁.2.1), (τ₁.2.1, τ₁.2.2), (τ₁.2.2, τ₁.1)] →
        ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) = {u₀, u₁, q₁} →
        (u₁, u₀) ∈ [(τ₂.1, τ₂.2.1), (τ₂.2.1, τ₂.2.2), (τ₂.2.2, τ₂.1)] →
        ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3) = {u₀, u₁, q₂} →
        annTriSet τ₁ ∩ annTriSet τ₂ = segment ℝ u₀ u₁ := by
    intro S hOri τ₁ hτ₁ τ₂ hτ₂ u₀ u₁ q₁ q₂ he₁ hV₁ he₂ hV₂
    have hNC₁ : ¬ Collinear ℝ ({u₀, u₁, q₁} : Set R3) := by
      have h := hOri.2.2.1 τ₁ hτ₁; rwa [hV₁] at h
    have hNC₂ : ¬ Collinear ℝ ({u₀, u₁, q₂} : Set R3) := by
      have h := hOri.2.2.1 τ₂ hτ₂; rwa [hV₂] at h
    obtain ⟨hu01, hu1q1, hq1u0⟩ := hDistinctVerts (u₀, u₁, q₁) hNC₁
    have hne_τ : τ₁ ≠ τ₂ := by
      rintro rfl
      rcases τ₁ with ⟨x, y, z⟩
      obtain ⟨hd12, hd23, hd31⟩ := hDistinctVerts (x, y, z) (hOri.2.2.1 (x, y, z) hτ₁)
      dsimp only at hd12 hd23 hd31 he₁ he₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he₁ he₂
      rcases he₁ with h1 | h1 | h1 <;> rcases he₂ with h2 | h2 | h2
      all_goals
        rcases Prod.mk.inj h1 with ⟨hu0, hu1⟩
        rcases Prod.mk.inj h2 with ⟨hv1, hv0⟩
      · exact hd12 (hv1.symm.trans hu1)
      · exact hd31 (hv0.symm.trans hu0)
      · exact hd23 (hu1.symm.trans hv1)
      · exact hd31 (hu1.symm.trans hv1)
      · exact hd23 (hv1.symm.trans hu1)
      · exact hd12 (hv0.symm.trans hu0)
      · exact hd23 (hv0.symm.trans hu0)
      · exact hd12 (hu1.symm.trans hv1)
      · exact hd31 (hv1.symm.trans hu1)
    have hq_ne : q₁ ≠ q₂ := by
      intro hqq
      apply hNoSameVerts S hOri τ₁ hτ₁ τ₂ hτ₂ hne_τ
      rw [hV₁, hV₂, hqq]
    have hInterV : ({u₀, u₁, q₁} : Set R3) ∩ {u₀, u₁, q₂} = {u₀, u₁} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, h2⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rcases h2 with h | h | h
          · exact absurd h hq1u0
          · exact absurd h hu1q1.symm
          · exact absurd h hq_ne
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, Or.inl rfl⟩
        · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
    rw [hOri.2.2.2.1 τ₁ hτ₁ τ₂ hτ₂, hV₁, hV₂, hInterV, convexHull_pair]

  have hBdryEdgeIsol : ∀ (S : List AnnTri3), IsOrientedTriSurf2 S →
      ∀ a b : R3, (a, b) ∈ annBdryEdges S →
      ∀ θ : ℝ, 0 < θ → θ < 1 →
        ∃ t₀ ∈ S, ∃ c : R3, ∃ δ : ℝ, 0 < δ ∧
          ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) = {a, b, c} ∧
          ¬ Collinear ℝ ({a, b, c} : Set R3) ∧
          ∀ x ∈ Metric.ball ((1 - θ) • a + θ • b) δ,
            x ∈ annSurfCarrier S → x ∈ annTriSet t₀ := by
    intro S hOri a b hab_bdry θ hθ0 hθ1
    have hmem_filt := List.mem_filter.mp hab_bdry
    have hab_dir : (a, b) ∈ annDirEdges S := hmem_filt.1
    have hba_not : (b, a) ∉ annDirEdges S :=
      (@decide_eq_true_eq ((b, a) ∉ annDirEdges S) (Classical.propDecidable _)).mp hmem_filt.2
    rcases List.mem_flatMap.mp hab_dir with ⟨t₀, ht₀, hab_t₀⟩
    have hex_c : ∃ c : R3, ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) = {a, b, c} := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hab_t₀
      rcases hab_t₀ with h | h | h
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨t₀.2.2, rfl⟩
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        refine ⟨t₀.1, ?_⟩; ext z; simp; tauto
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        refine ⟨t₀.2.1, ?_⟩; ext z; simp; tauto
    rcases hex_c with ⟨c, hV₀⟩
    have hNC : ¬ Collinear ℝ ({a, b, c} : Set R3) := by
      have h := hOri.2.2.1 t₀ ht₀; rwa [hV₀] at h
    obtain ⟨hab_ne, _, _⟩ := hDistinctVerts (a, b, c) hNC
    dsimp only at hab_ne
    set z_star : R3 := (1 - θ) • a + θ • b
    have hz_in_t₀ : z_star ∈ annTriSet t₀ := by
      unfold annTriSet; rw [hV₀]
      exact (hBaryIff a b c z_star).mpr
        ⟨1 - θ, θ, 0, by linarith, le_of_lt hθ0, le_rfl, by ring, by simp [z_star]⟩
    have hz_not_other : ∀ t ∈ S, t ≠ t₀ → z_star ∉ annTriSet t := by
      intro t ht hne hmem_t
      have hInter : z_star ∈ convexHull ℝ (({a, b, c} : Set R3) ∩ {t.1, t.2.1, t.2.2}) := by
        rw [← hV₀, ← hOri.2.2.2.1 t₀ ht₀ t ht]
        exact ⟨hz_in_t₀, hmem_t⟩
      have hnot_ab : ¬ (a ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧ b ∈ ({t.1, t.2.1, t.2.2} : Set R3)) := by
        rintro ⟨ha_t, hb_t⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha_t hb_t
        rcases ha_t with ha | ha | ha <;> rcases hb_t with hb | hb | hb
        · exact hab_ne (ha.trans hb.symm)
        · exact hDisjEdges S hOri.1 hOri.2.1 t₀ ht₀ t ht hne.symm (a, b) hab_t₀ (by simp [ha, hb])
        · exact hba_not (List.mem_flatMap.mpr ⟨t, ht, by simp [ha, hb]⟩)
        · exact hba_not (List.mem_flatMap.mpr ⟨t, ht, by simp [ha, hb]⟩)
        · exact hab_ne (ha.trans hb.symm)
        · exact hDisjEdges S hOri.1 hOri.2.1 t₀ ht₀ t ht hne.symm (a, b) hab_t₀ (by simp [ha, hb])
        · exact hDisjEdges S hOri.1 hOri.2.1 t₀ ht₀ t ht hne.symm (a, b) hab_t₀ (by simp [ha, hb])
        · exact hba_not (List.mem_flatMap.mpr ⟨t, ht, by simp [ha, hb]⟩)
        · exact hab_ne (ha.trans hb.symm)
      by_cases ha_in : a ∈ ({t.1, t.2.1, t.2.2} : Set R3)
      · have hb_not : b ∉ ({t.1, t.2.1, t.2.2} : Set R3) := fun hb => hnot_ab ⟨ha_in, hb⟩
        have hSub : ({a, b, c} : Set R3) ∩ {t.1, t.2.1, t.2.2} ⊆ {a, c} := by
          rintro q ⟨rfl | rfl | rfl, hqt⟩
          · simp
          · exact False.elim (hb_not hqt)
          · simp
        have hseg : z_star ∈ segment ℝ a c := by
          rw [← convexHull_pair]; exact convexHull_mono hSub hInter
        rw [segment_eq_image] at hseg
        rcases hseg with ⟨s, ⟨hs0, _⟩, hs_eq⟩
        dsimp only at hs_eq
        rcases eq_or_lt_of_le hs0 with rfl | hs_pos
        · simp only [sub_zero, one_smul, zero_smul, add_zero] at hs_eq
          have hsmul : θ • (b - a) = 0 := by
            calc θ • (b - a) = z_star - a := by dsimp [z_star]; ext i; simp; ring
              _ = 0 := sub_eq_zero.mpr hs_eq.symm
          exact hab_ne (sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_left (ne_of_gt hθ0))).symm
        · have hc_eq : c = (θ / s) • (b - a) + a := by
            have hs_ne : s ≠ 0 := ne_of_gt hs_pos
            ext i
            have hi := congrArg (fun x : R3 => x i) hs_eq
            dsimp [z_star] at hi
            change c i = (θ / s) * (b i - a i) + a i
            change (1 - s) * a i + s * c i = (1 - θ) * a i + θ * b i at hi
            field_simp [hs_ne]; linarith
          apply hNC
          rw [collinear_iff_exists_forall_eq_smul_vadd]
          refine ⟨a, b - a, fun q hq => ?_⟩
          rcases hq with hq | hq | hq <;> rw [hq]
          · exact ⟨0, by simp⟩
          · exact ⟨1, by simp⟩
          · exact ⟨θ / s, hc_eq⟩
      · have hSub : ({a, b, c} : Set R3) ∩ {t.1, t.2.1, t.2.2} ⊆ {b, c} := by
          rintro q ⟨rfl | rfl | rfl, hqt⟩
          · exact False.elim (ha_in hqt)
          · simp
          · simp
        have hseg : z_star ∈ segment ℝ b c := by
          rw [← convexHull_pair]; exact convexHull_mono hSub hInter
        rw [segment_eq_image] at hseg
        rcases hseg with ⟨s, ⟨hs0, _⟩, hs_eq⟩
        dsimp only at hs_eq
        rcases eq_or_lt_of_le hs0 with rfl | hs_pos
        · simp only [sub_zero, one_smul, zero_smul, add_zero] at hs_eq
          have hsmul : (1 - θ) • (a - b) = 0 := by
            calc (1 - θ) • (a - b) = z_star - b := by dsimp [z_star]; ext i; simp; ring
              _ = 0 := sub_eq_zero.mpr hs_eq.symm
          exact hab_ne (sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_left (by linarith)))
        · have hc_eq : c = ((1 - θ) / s) • (a - b) + b := by
            have hs_ne : s ≠ 0 := ne_of_gt hs_pos
            ext i
            have hi := congrArg (fun x : R3 => x i) hs_eq
            dsimp [z_star] at hi
            change c i = ((1 - θ) / s) * (a i - b i) + b i
            change (1 - s) * b i + s * c i = (1 - θ) * a i + θ * b i at hi
            field_simp [hs_ne]; linarith
          apply hNC
          rw [collinear_iff_exists_forall_eq_smul_vadd]
          refine ⟨b, a - b, fun q hq => ?_⟩
          rcases hq with hq | hq | hq <;> rw [hq]
          · exact ⟨1, by simp⟩
          · exact ⟨0, by simp⟩
          · exact ⟨(1 - θ) / s, hc_eq⟩
    let F_other : Set R3 := ⋃ t ∈ ({t : AnnTri3 | t ∈ S} \ {t₀}), annTriSet t
    have hFin_other : ({t : AnnTri3 | t ∈ S} \ {t₀}).Finite :=
      (List.finite_toSet S).sdiff
    have hClosed_other : IsClosed F_other :=
      Set.Finite.isClosed_biUnion hFin_other (fun t _ => hClosedTri t)
    have hz_not_F : z_star ∉ F_other := by
      intro hmemF
      rcases Set.mem_iUnion₂.mp hmemF with ⟨t, ⟨ht, hne⟩, hmem⟩
      exact hz_not_other t ht hne hmem
    obtain ⟨δ, hδ_pos, hBall⟩ :=
      Metric.isOpen_iff.mp (isOpen_compl_iff.mpr hClosed_other) z_star hz_not_F
    refine ⟨t₀, ht₀, c, δ, hδ_pos, hV₀, hNC, ?_⟩
    rintro x hx_ball ⟨t, ht, hxt⟩
    by_cases hteq : t = t₀
    · rwa [← hteq]
    · exfalso
      exact hBall hx_ball (Set.mem_iUnion₂.mpr ⟨t, ⟨ht, hteq⟩, hxt⟩)

  have hCrossNe : ∀ u v w : R3, ¬ Collinear ℝ ({u, v, w} : Set R3) →
      0 < ‖crossR3 (v - u) (w - u)‖ ^ 2 := by
    intro u v w hnc
    by_contra hle
    have hnorm0 : ‖crossR3 (v - u) (w - u)‖ = 0 := by
      have hsq : ‖crossR3 (v - u) (w - u)‖ ^ 2 ≤ 0 := le_of_not_gt hle
      have hnn : 0 ≤ ‖crossR3 (v - u) (w - u)‖ ^ 2 := sq_nonneg _
      exact sq_eq_zero_iff.mp (le_antisymm hsq hnn)
    have hc0 : crossR3 (v - u) (w - u) = 0 := norm_eq_zero.mp hnorm0
    have hc0_0 : (v 1 - u 1) * (w 2 - u 2) - (v 2 - u 2) * (w 1 - u 1) = 0 := by
      simpa [crossR3, BraidClosure.mkR3] using congrArg (fun x : R3 => x 0) hc0
    have hc0_1 : (v 2 - u 2) * (w 0 - u 0) - (v 0 - u 0) * (w 2 - u 2) = 0 := by
      simpa [crossR3, BraidClosure.mkR3] using congrArg (fun x : R3 => x 1) hc0
    have hc0_2 : (v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0) = 0 := by
      simpa [crossR3, BraidClosure.mkR3] using congrArg (fun x : R3 => x 2) hc0
    apply hnc
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    by_cases hvu : v = u
    · refine ⟨u, w - u, fun q hq => ?_⟩
      rcases hq with hq | hq | hq <;> rw [hq]
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp [hvu]⟩
      · exact ⟨1, by simp⟩
    · refine ⟨u, v - u, ?_⟩
      have hex_i : ∃ i : Fin 3, v i - u i ≠ 0 := by
        by_contra hall
        apply hvu; ext i
        have hi : ¬ (v i - u i ≠ 0) := fun hne => hall ⟨i, hne⟩
        linarith [not_not.mp hi]
      rcases hex_i with ⟨i₀, hi₀⟩
      let lam : ℝ := (w i₀ - u i₀) / (v i₀ - u i₀)
      have hw_eq : w = lam • (v - u) + u := by
        ext j
        change w j = lam * (v j - u j) + u j
        have hmul : (v i₀ - u i₀) * ((w j - u j) - lam * (v j - u j)) = 0 := by
          dsimp [lam]
          have hdiv : (v i₀ - u i₀) * ((w i₀ - u i₀) / (v i₀ - u i₀) * (v j - u j)) =
              (w i₀ - u i₀) * (v j - u j) := by field_simp [hi₀]
          rw [mul_sub, hdiv]
          fin_cases i₀ <;> fin_cases j <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
        rcases mul_eq_zero.mp hmul with h0 | h0
        · exact absurd h0 hi₀
        · linarith
      intro q hq
      rcases hq with hq | hq | hq <;> rw [hq]
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨lam, hw_eq⟩

  have hOrthoBasis : ∀ (n w : R3), inner ℝ n w = 0 → 0 < ‖n‖ ^ 2 → 0 < ‖w‖ ^ 2 →
      let d := crossR3 n w
      0 < ‖d‖ ^ 2 ∧
      ∀ u : R3, u = (inner ℝ n u / ‖n‖ ^ 2) • n + (inner ℝ w u / ‖w‖ ^ 2) • w +
        (inner ℝ d u / ‖d‖ ^ 2) • d := by
    intro n w hnw hn hw d
    have hS : w 0 * n 0 + w 1 * n 1 + w 2 * n 2 = 0 := by rwa [hInnerApply] at hnw
    have hd0 : d 0 = n 1 * w 2 - n 2 * w 1 := rfl
    have hd1 : d 1 = n 2 * w 0 - n 0 * w 2 := rfl
    have hd2 : d 2 = n 0 * w 1 - n 1 * w 0 := rfl
    have hd_sq : ‖d‖ ^ 2 = ‖n‖ ^ 2 * ‖w‖ ^ 2 := by
      rw [hNormSq d, hNormSq n, hNormSq w, hd0, hd1, hd2]
      calc (n 1 * w 2 - n 2 * w 1) ^ 2 + (n 2 * w 0 - n 0 * w 2) ^ 2 +
             (n 0 * w 1 - n 1 * w 0) ^ 2
          = (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) -
              (w 0 * n 0 + w 1 * n 1 + w 2 * n 2) ^ 2 := by ring
        _ = (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by
              rw [hS]; ring
    have hd_pos : 0 < ‖d‖ ^ 2 := by rw [hd_sq]; exact mul_pos hn hw
    refine ⟨hd_pos, fun u => ?_⟩
    have hn_ne : ‖n‖ ^ 2 ≠ 0 := ne_of_gt hn
    have hw_ne : ‖w‖ ^ 2 ≠ 0 := ne_of_gt hw
    have hn0 : ‖n‖ ≠ 0 := fun h => hn_ne (by rw [h]; norm_num)
    have hw0 : ‖w‖ ≠ 0 := fun h => hw_ne (by rw [h]; norm_num)
    ext i
    change u i = (inner ℝ n u / ‖n‖ ^ 2) * n i + (inner ℝ w u / ‖w‖ ^ 2) * w i +
      (inner ℝ d u / ‖d‖ ^ 2) * d i
    rw [hd_sq]
    have hmul : ‖n‖ ^ 2 * ‖w‖ ^ 2 *
        ((inner ℝ n u / ‖n‖ ^ 2) * n i + (inner ℝ w u / ‖w‖ ^ 2) * w i +
         (inner ℝ d u / (‖n‖ ^ 2 * ‖w‖ ^ 2)) * d i) =
        inner ℝ n u * ‖w‖ ^ 2 * n i + inner ℝ w u * ‖n‖ ^ 2 * w i + inner ℝ d u * d i := by
      field_simp [hn0, hw0]
    suffices hpoly : inner ℝ n u * ‖w‖ ^ 2 * n i + inner ℝ w u * ‖n‖ ^ 2 * w i +
        inner ℝ d u * d i = ‖n‖ ^ 2 * ‖w‖ ^ 2 * u i by
      have hne_prod : ‖n‖ ^ 2 * ‖w‖ ^ 2 ≠ 0 := mul_ne_zero hn_ne hw_ne
      exact mul_left_cancel₀ hne_prod (by linarith)
    rw [hInnerApply n u, hInnerApply w u, hInnerApply d u, hNormSq n, hNormSq w]
    fin_cases i
    · simp only [Fin.zero_eta, hd0, hd1, hd2]
      calc (u 0 * n 0 + u 1 * n 1 + u 2 * n 2) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * n 0 +
             (u 0 * w 0 + u 1 * w 1 + u 2 * w 2) * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * w 0 +
             (u 0 * (n 1 * w 2 - n 2 * w 1) + u 1 * (n 2 * w 0 - n 0 * w 2) +
               u 2 * (n 0 * w 1 - n 1 * w 0)) * (n 1 * w 2 - n 2 * w 1)
          = (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * u 0 +
              (w 0 * n 0 + w 1 * n 1 + w 2 * n 2) *
                ((2 * n 0 * w 0 - (w 0 * n 0 + w 1 * n 1 + w 2 * n 2)) * u 0 +
                 (n 1 * w 0 + n 0 * w 1) * u 1 + (n 2 * w 0 + n 0 * w 2) * u 2) := by ring
        _ = (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * u 0 := by
              rw [hS]; ring
    · simp only [Fin.mk_one, hd0, hd1, hd2]
      calc (u 0 * n 0 + u 1 * n 1 + u 2 * n 2) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * n 1 +
             (u 0 * w 0 + u 1 * w 1 + u 2 * w 2) * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * w 1 +
             (u 0 * (n 1 * w 2 - n 2 * w 1) + u 1 * (n 2 * w 0 - n 0 * w 2) +
               u 2 * (n 0 * w 1 - n 1 * w 0)) * (n 2 * w 0 - n 0 * w 2)
          = (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * u 1 +
              (w 0 * n 0 + w 1 * n 1 + w 2 * n 2) *
                ((n 1 * w 0 + n 0 * w 1) * u 0 +
                 (2 * n 1 * w 1 - (w 0 * n 0 + w 1 * n 1 + w 2 * n 2)) * u 1 +
                 (n 2 * w 1 + n 1 * w 2) * u 2) := by ring
        _ = (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * u 1 := by
              rw [hS]; ring
    · simp only [Fin.reduceFinMk, hd0, hd1, hd2]
      calc (u 0 * n 0 + u 1 * n 1 + u 2 * n 2) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * n 2 +
             (u 0 * w 0 + u 1 * w 1 + u 2 * w 2) * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * w 2 +
             (u 0 * (n 1 * w 2 - n 2 * w 1) + u 1 * (n 2 * w 0 - n 0 * w 2) +
               u 2 * (n 0 * w 1 - n 1 * w 0)) * (n 0 * w 1 - n 1 * w 0)
          = (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * u 2 +
              (w 0 * n 0 + w 1 * n 1 + w 2 * n 2) *
                ((n 2 * w 0 + n 0 * w 2) * u 0 + (n 2 * w 1 + n 1 * w 2) * u 1 +
                 (2 * n 2 * w 2 - (w 0 * n 0 + w 1 * n 1 + w 2 * n 2)) * u 2) := by ring
        _ = (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * u 2 := by
              rw [hS]; ring

  
  have hStepPush : ∀ (X : Set R3) (f : R3 → R3),
      IsPAOnTriSurf domTris X f → Set.InjOn f X →
      let K_push := domTris.map (fun d => (f d.1, f d.2.1, f d.2.2))
      IsOrientedTriSurf2 K_push ∧
      annSurfCarrier K_push = f '' X ∧
      annBdryCarrier K_push = f '' annBdryCarrier domTris := by
    intro X f hPA hInj K_push
    let φ : AnnTri3 → AnnTri3 := fun d => (f d.1, f d.2.1, f d.2.2)
    let ψ : R3 × R3 → R3 × R3 := fun e => (f e.1, f e.2)
    change IsOrientedTriSurf2 (domTris.map φ) ∧
      annSurfCarrier (domTris.map φ) = f '' X ∧
      annBdryCarrier (domTris.map φ) = f '' annBdryCarrier domTris
    rcases hPA with ⟨hOri_dom, hDom_eq, _, hAff_dom⟩

    have hTriSubDom : ∀ d ∈ domTris, annTriSet d ⊆ X := by
      intro d hd y hy; rw [← hDom_eq]; exact ⟨d, hd, hy⟩

    have hVertInDom : ∀ d ∈ domTris, d.1 ∈ X ∧ d.2.1 ∈ X ∧ d.2.2 ∈ X := by
      intro d hd
      exact ⟨hTriSubDom d hd (subset_convexHull ℝ ({d.1, d.2.1, d.2.2} : Set R3) (by simp)),
             hTriSubDom d hd (subset_convexHull ℝ ({d.1, d.2.1, d.2.2} : Set R3) (by simp)),
             hTriSubDom d hd (subset_convexHull ℝ ({d.1, d.2.1, d.2.2} : Set R3) (by simp))⟩

    have hPushHull : ∀ d ∈ domTris, ∀ S : Set R3, S ⊆ ({d.1, d.2.1, d.2.2} : Set R3) →
        f '' convexHull ℝ S = convexHull ℝ (f '' S) := by
      intro d hd S hS
      obtain ⟨A, hEqA⟩ := hAff_dom d hd
      have hSubTri : S ⊆ annTriSet d :=
        Set.Subset.trans hS (subset_convexHull ℝ ({d.1, d.2.1, d.2.2} : Set R3))
      have hHullSub : convexHull ℝ S ⊆ annTriSet d :=
        convexHull_min hSubTri (convex_convexHull ℝ ({d.1, d.2.1, d.2.2} : Set R3))
      rw [(hEqA.mono hHullSub).image_eq, AffineMap.image_convexHull,
          (hEqA.mono hSubTri).image_eq.symm]

    have hPushTriSet : ∀ d ∈ domTris, annTriSet (φ d) = f '' annTriSet d := by
      intro d hd; unfold annTriSet
      rw [hPushHull d hd _ Set.Subset.rfl]
      simp [φ, Set.image_insert_eq]

    have hPushSeg : ∀ d ∈ domTris,
        ∀ u ∈ ({d.1, d.2.1, d.2.2} : Set R3), ∀ v ∈ ({d.1, d.2.1, d.2.2} : Set R3),
          segment ℝ (f u) (f v) = f '' segment ℝ u v := by
      intro d hd u hu v hv
      rw [← convexHull_pair, ← convexHull_pair, hPushHull d hd {u, v} (by
        intro q hq; rcases hq with rfl | rfl <;> assumption)]
      simp [Set.image_insert_eq]

    have hSurf_push : annSurfCarrier (domTris.map φ) = f '' X := by
      ext y
      constructor
      · rintro ⟨t, ht, hyt⟩
        rcases List.mem_map.mp ht with ⟨d, hd, rfl⟩
        rw [hPushTriSet d hd] at hyt
        rcases hyt with ⟨x, hxd, rfl⟩
        exact ⟨x, hTriSubDom d hd hxd, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        rw [← hDom_eq] at hx
        rcases hx with ⟨d, hd, hxd⟩
        refine ⟨φ d, List.mem_map_of_mem hd, ?_⟩
        rw [hPushTriSet d hd]
        exact ⟨x, hxd, rfl⟩

    have hDirEdges_map : ∀ L : List AnnTri3,
        annDirEdges (L.map φ) = (annDirEdges L).map ψ := by
      intro L
      induction L with
      | nil => rfl
      | cons d ds ih =>
        change [(f d.1, f d.2.1), (f d.2.1, f d.2.2), (f d.2.2, f d.1)] ++
            annDirEdges (ds.map φ) =
          ([(d.1, d.2.1), (d.2.1, d.2.2), (d.2.2, d.1)] ++ annDirEdges ds).map ψ
        rw [List.map_append, ih]
        rfl

    have hDirEdges_push : annDirEdges (domTris.map φ) = (annDirEdges domTris).map ψ :=
      hDirEdges_map domTris

    have hDirEdgeData : ∀ e ∈ annDirEdges domTris,
        e.1 ∈ X ∧ e.2 ∈ X ∧ segment ℝ (f e.1) (f e.2) = f '' segment ℝ e.1 e.2 := by
      intro e he
      rcases List.mem_flatMap.mp he with ⟨d, hd, hed⟩
      obtain ⟨hv1, hv2, hv3⟩ := hVertInDom d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hed
      rcases hed with rfl | rfl | rfl
      · exact ⟨hv1, hv2, hPushSeg d hd d.1 (by simp) d.2.1 (by simp)⟩
      · exact ⟨hv2, hv3, hPushSeg d hd d.2.1 (by simp) d.2.2 (by simp)⟩
      · exact ⟨hv3, hv1, hPushSeg d hd d.2.2 (by simp) d.1 (by simp)⟩

    have hDirEdge_iff : ∀ u ∈ X, ∀ v ∈ X,
        (f u, f v) ∈ annDirEdges (domTris.map φ) ↔ (u, v) ∈ annDirEdges domTris := by
      intro u hu v hv
      rw [hDirEdges_push, List.mem_map]
      constructor
      · rintro ⟨e, he, heq⟩
        obtain ⟨he1, he2, _⟩ := hDirEdgeData e he
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        have he_eq : e = (u, v) := Prod.ext (hInj he1 hu h1) (hInj he2 hv h2)
        rwa [← he_eq]
      · intro huv; exact ⟨(u, v), huv, rfl⟩

    have hBdryEdges_iff : ∀ e' : R3 × R3,
        e' ∈ annBdryEdges (domTris.map φ) ↔ ∃ e ∈ annBdryEdges domTris, ψ e = e' := by
      intro e'
      unfold annBdryEdges
      rw [List.mem_filter]
      constructor
      · rintro ⟨he'_dir, hdec⟩
        rw [hDirEdges_push, List.mem_map] at he'_dir
        rcases he'_dir with ⟨e, he, rfl⟩
        have hnot_push : (f e.2, f e.1) ∉ annDirEdges (domTris.map φ) :=
          (@decide_eq_true_eq ((f e.2, f e.1) ∉ annDirEdges (domTris.map φ))
            (Classical.propDecidable _)).mp hdec
        obtain ⟨he1, he2, _⟩ := hDirEdgeData e he
        have hnot_dom : (e.2, e.1) ∉ annDirEdges domTris :=
          fun hrev => hnot_push ((hDirEdge_iff e.2 he2 e.1 he1).mpr hrev)
        refine ⟨e, List.mem_filter.mpr ⟨he, ?_⟩, rfl⟩
        exact (@decide_eq_true_eq ((e.2, e.1) ∉ annDirEdges domTris)
          (Classical.propDecidable _)).mpr hnot_dom
      · rintro ⟨e, he_filt, rfl⟩
        rcases List.mem_filter.mp he_filt with ⟨he, hdec⟩
        have hnot_dom : (e.2, e.1) ∉ annDirEdges domTris :=
          (@decide_eq_true_eq ((e.2, e.1) ∉ annDirEdges domTris)
            (Classical.propDecidable _)).mp hdec
        obtain ⟨he1, he2, _⟩ := hDirEdgeData e he
        have hnot_push : (f e.2, f e.1) ∉ annDirEdges (domTris.map φ) :=
          fun hrev => hnot_dom ((hDirEdge_iff e.2 he2 e.1 he1).mp hrev)
        refine ⟨by rw [hDirEdges_push]; exact List.mem_map_of_mem he, ?_⟩
        exact (@decide_eq_true_eq ((f e.2, f e.1) ∉ annDirEdges (domTris.map φ))
          (Classical.propDecidable _)).mpr hnot_push

    have hBdry_push : annBdryCarrier (domTris.map φ) = f '' annBdryCarrier domTris := by
      ext y
      constructor
      · rintro ⟨e', he'_bdry, hy_seg⟩
        rcases (hBdryEdges_iff e').mp he'_bdry with ⟨e, he_bdry, rfl⟩
        have he_dir : e ∈ annDirEdges domTris := (List.mem_filter.mp he_bdry).1
        obtain ⟨_, _, hseg_eq⟩ := hDirEdgeData e he_dir
        change y ∈ segment ℝ (f e.1) (f e.2) at hy_seg
        rw [hseg_eq] at hy_seg
        rcases hy_seg with ⟨x, hx_seg, rfl⟩
        exact ⟨x, ⟨e, he_bdry, hx_seg⟩, rfl⟩
      · rintro ⟨x, ⟨e, he_bdry, hx_seg⟩, rfl⟩
        have he_dir : e ∈ annDirEdges domTris := (List.mem_filter.mp he_bdry).1
        obtain ⟨_, _, hseg_eq⟩ := hDirEdgeData e he_dir
        refine ⟨ψ e, (hBdryEdges_iff (ψ e)).mpr ⟨e, he_bdry, rfl⟩, ?_⟩
        change f x ∈ segment ℝ (f e.1) (f e.2)
        rw [hseg_eq]
        exact ⟨x, hx_seg, rfl⟩

    have hOri_push : IsOrientedTriSurf2 (domTris.map φ) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · refine hOri_dom.1.map_on ?_
        intro d₁ hd₁ d₂ hd₂ heq
        obtain ⟨h1a, h1b, h1c⟩ := hVertInDom d₁ hd₁
        obtain ⟨h2a, h2b, h2c⟩ := hVertInDom d₂ hd₂
        rcases Prod.mk.inj heq with ⟨eq1, eq23⟩
        rcases Prod.mk.inj eq23 with ⟨eq2, eq3⟩
        exact Prod.ext (hInj h1a h2a eq1)
          (Prod.ext (hInj h1b h2b eq2) (hInj h1c h2c eq3))
      · rw [hDirEdges_push]
        refine hOri_dom.2.1.map_on ?_
        intro e₁ he₁ e₂ he₂ heq
        obtain ⟨h1a, h1b, _⟩ := hDirEdgeData e₁ he₁
        obtain ⟨h2a, h2b, _⟩ := hDirEdgeData e₂ he₂
        rcases Prod.mk.inj heq with ⟨eq1, eq2⟩
        exact Prod.ext (hInj h1a h2a eq1) (hInj h1b h2b eq2)
      · intro t ht hCol_t
        rcases List.mem_map.mp ht with ⟨d, hd, rfl⟩
        obtain ⟨A, hEqA⟩ := hAff_dom d hd
        have hNC_d : ¬ Collinear ℝ ({d.1, d.2.1, d.2.2} : Set R3) := hOri_dom.2.2.1 d hd
        obtain ⟨hd12, _, _⟩ := hDistinctVerts d hNC_d
        obtain ⟨hv1, hv2, hv3⟩ := hVertInDom d hd
        have hq0_A : f d.1 = A d.1 :=
          hEqA (subset_convexHull ℝ ({d.1, d.2.1, d.2.2} : Set R3) (by simp))
        have hq1_A : f d.2.1 = A d.2.1 :=
          hEqA (subset_convexHull ℝ ({d.1, d.2.1, d.2.2} : Set R3) (by simp))
        have hq2_A : f d.2.2 = A d.2.2 :=
          hEqA (subset_convexHull ℝ ({d.1, d.2.1, d.2.2} : Set R3) (by simp))
        have hq01_ne : f d.1 ≠ f d.2.1 := fun h => hd12 (hInj hv1 hv2 h)
        rw [collinear_iff_exists_forall_eq_smul_vadd] at hCol_t
        rcases hCol_t with ⟨p_star, v_star, hCol_pts⟩
        obtain ⟨r₀_sc, hr₀⟩ := hCol_pts (f d.1) (by simp [φ])
        obtain ⟨r₁_sc, hr₁⟩ := hCol_pts (f d.2.1) (by simp [φ])
        obtain ⟨r₂_sc, hr₂⟩ := hCol_pts (f d.2.2) (by simp [φ])
        have hr01_ne : r₁_sc - r₀_sc ≠ 0 := by
          intro hsub; apply hq01_ne
          have hr_eq : r₀_sc = r₁_sc := by linarith
          rw [hr₀, hr₁, hr_eq]
        let c_sc : ℝ := (r₂_sc - r₀_sc) / (r₁_sc - r₀_sc)
        have hq2_comb : f d.2.2 = (1 - c_sc) • f d.1 + c_sc • f d.2.1 := by
          ext i
          have h0i := congrArg (fun x : R3 => x i) hr₀
          have h1i := congrArg (fun x : R3 => x i) hr₁
          have h2i := congrArg (fun x : R3 => x i) hr₂
          change f d.2.2 i = (1 - c_sc) * f d.1 i + c_sc * f d.2.1 i
          change f d.1 i = r₀_sc * v_star i + p_star i at h0i
          change f d.2.1 i = r₁_sc * v_star i + p_star i at h1i
          change f d.2.2 i = r₂_sc * v_star i + p_star i at h2i
          rw [h0i, h1i, h2i]; dsimp [c_sc]; field_simp [hr01_ne]; ring
        have hAff_comb : ∀ (α β γ : ℝ), α + β + γ = 1 →
            A (α • d.1 + β • d.2.1 + γ • d.2.2) =
              α • f d.1 + β • f d.2.1 + γ • f d.2.2 := by
          intro α β γ hsum
          have hsub : α • d.1 + β • d.2.1 + γ • d.2.2 =
              (β • (d.2.1 -ᵥ d.1) + γ • (d.2.2 -ᵥ d.1)) +ᵥ d.1 := by
            ext i
            change α * d.1 i + β * d.2.1 i + γ * d.2.2 i =
              (β * (d.2.1 i - d.1 i) + γ * (d.2.2 i - d.1 i)) + d.1 i
            have hα : α = 1 - β - γ := by linarith
            rw [hα]; ring
          rw [hsub, AffineMap.map_vadd, map_add, map_smul, map_smul,
              AffineMap.linear_apply_vsub, AffineMap.linear_apply_vsub,
              ← hq0_A, ← hq1_A, ← hq2_A]
          ext i
          change (β * (f d.2.1 i - f d.1 i) + γ * (f d.2.2 i - f d.1 i)) + f d.1 i =
            α * f d.1 i + β * f d.2.1 i + γ * f d.2.2 i
          have hα : α = 1 - β - γ := by linarith
          rw [hα]; ring
        have hd_comb : d.2.2 = (1 - c_sc) • d.1 + c_sc • d.2.1 := by
          by_cases hc0 : 0 ≤ c_sc
          · by_cases hc1 : c_sc ≤ 1
            · let xA : R3 := (1 - c_sc) • d.1 + c_sc • d.2.1 + (0 : ℝ) • d.2.2
              have hxA_tri : xA ∈ annTriSet d :=
                (hBaryIff d.1 d.2.1 d.2.2 xA).mpr
                  ⟨1 - c_sc, c_sc, 0, by linarith, hc0, le_rfl, by ring, rfl⟩
              have hfxA : f xA = f d.2.2 := by
                rw [hEqA hxA_tri, hAff_comb (1 - c_sc) c_sc 0 (by ring), zero_smul, add_zero, hq2_comb]
              have hxA_eq : xA = d.2.2 := hInj (hTriSubDom d hd hxA_tri) hv3 hfxA
              simpa [xA] using hxA_eq.symm
            · have hc_gt1 : 1 < c_sc := lt_of_not_ge hc1
              have hc_pos : 0 < c_sc := by linarith
              let θ : ℝ := 1 / c_sc
              have hθ0 : 0 ≤ θ := div_nonneg zero_le_one (le_of_lt hc_pos)
              have hθ1 : θ ≤ 1 := le_of_lt ((div_lt_one hc_pos).mpr hc_gt1)
              let xA : R3 := (1 - θ) • d.1 + (0 : ℝ) • d.2.1 + θ • d.2.2
              have hxA_tri : xA ∈ annTriSet d :=
                (hBaryIff d.1 d.2.1 d.2.2 xA).mpr
                  ⟨1 - θ, 0, θ, by linarith, le_rfl, hθ0, by ring, rfl⟩
              have hfxA : f xA = f d.2.1 := by
                rw [hEqA hxA_tri, hAff_comb (1 - θ) 0 θ (by ring), hq2_comb]
                have hc_ne : c_sc ≠ 0 := ne_of_gt hc_pos
                ext i; dsimp [θ]; simp; field_simp [hc_ne]; ring
              have hxA_eq : xA = d.2.1 := hInj (hTriSubDom d hd hxA_tri) hv2 hfxA
              have hc_ne : c_sc ≠ 0 := ne_of_gt hc_pos
              ext i
              have hi := congrArg (fun x : R3 => x i) hxA_eq
              dsimp [xA, θ] at hi
              change d.2.2 i = (1 - c_sc) * d.1 i + c_sc * d.2.1 i
              change (1 - 1 / c_sc) * d.1 i + 0 * d.2.1 i + 1 / c_sc * d.2.2 i = d.2.1 i at hi
              field_simp [hc_ne] at hi ⊢; linarith
          · have hc_neg : c_sc < 0 := lt_of_not_ge hc0
            have h1mc_pos : 0 < 1 - c_sc := by linarith
            let θ : ℝ := (-c_sc) / (1 - c_sc)
            have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (le_of_lt h1mc_pos)
            have hθ1 : θ ≤ 1 := le_of_lt ((div_lt_one h1mc_pos).mpr (by linarith))
            let xA : R3 := (0 : ℝ) • d.1 + θ • d.2.1 + (1 - θ) • d.2.2
            have hxA_tri : xA ∈ annTriSet d :=
              (hBaryIff d.1 d.2.1 d.2.2 xA).mpr
                ⟨0, θ, 1 - θ, le_rfl, hθ0, by linarith, by ring, rfl⟩
            have hfxA : f xA = f d.1 := by
              rw [hEqA hxA_tri, hAff_comb 0 θ (1 - θ) (by ring), hq2_comb]
              have h1mc_ne : 1 - c_sc ≠ 0 := ne_of_gt h1mc_pos
              ext i; dsimp [θ]; simp; field_simp [h1mc_ne]; ring
            have hxA_eq : xA = d.1 := hInj (hTriSubDom d hd hxA_tri) hv1 hfxA
            have h1mc_ne : 1 - c_sc ≠ 0 := ne_of_gt h1mc_pos
            ext i
            have hi := congrArg (fun x : R3 => x i) hxA_eq
            dsimp [xA, θ] at hi
            change d.2.2 i = (1 - c_sc) * d.1 i + c_sc * d.2.1 i
            change 0 * d.1 i + -c_sc / (1 - c_sc) * d.2.1 i +
              (1 - -c_sc / (1 - c_sc)) * d.2.2 i = d.1 i at hi
            field_simp [h1mc_ne] at hi ⊢; linarith
        apply hNC_d
        rw [collinear_iff_exists_forall_eq_smul_vadd]
        refine ⟨d.1, d.2.1 - d.1, fun q hq => ?_⟩
        rcases hq with hq | hq | hq <;> rw [hq]
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · refine ⟨c_sc, ?_⟩; rw [hd_comb]; ext i; simp; ring
      · intro t₁ ht₁ t₂ ht₂
        rcases List.mem_map.mp ht₁ with ⟨d₁, hd₁, rfl⟩
        rcases List.mem_map.mp ht₂ with ⟨d₂, hd₂, rfl⟩
        have hV₁_sub : ({d₁.1, d₁.2.1, d₁.2.2} : Set R3) ⊆ X :=
          Set.Subset.trans (subset_convexHull ℝ ({d₁.1, d₁.2.1, d₁.2.2} : Set R3)) (hTriSubDom d₁ hd₁)
        have hV₂_sub : ({d₂.1, d₂.2.1, d₂.2.2} : Set R3) ⊆ X :=
          Set.Subset.trans (subset_convexHull ℝ ({d₂.1, d₂.2.1, d₂.2.2} : Set R3)) (hTriSubDom d₂ hd₂)
        rw [hPushTriSet d₁ hd₁, hPushTriSet d₂ hd₂,
            ← hInj.image_inter (hTriSubDom d₁ hd₁) (hTriSubDom d₂ hd₂),
            hOri_dom.2.2.2.1 d₁ hd₁ d₂ hd₂,
            hPushHull d₁ hd₁ _ Set.inter_subset_left,
            hInj.image_inter hV₁_sub hV₂_sub]
        simp [φ, Set.image_insert_eq]
      · have hLinkMap : ∀ (L : List AnnTri3), (∀ d ∈ L, d ∈ domTris) →
            ∀ v ∈ X, annLinkArrows (L.map φ) (f v) = (annLinkArrows L v).map ψ := by
          intro L hL v hv
          induction L with
          | nil => rfl
          | cons d ds ih =>
            have hd_dom : d ∈ domTris := hL d (by simp)
            have hds_dom : ∀ d' ∈ ds, d' ∈ domTris := fun d' hd' => hL d' (by simp [hd'])
            obtain ⟨hd1, hd2, hd3⟩ := hVertInDom d hd_dom
            have heq1 : @decide (f v = f d.1) (Classical.propDecidable _) =
                @decide (v = d.1) (Classical.propDecidable _) :=
              decide_eq_decide.mpr ⟨hInj hv hd1, congrArg f⟩
            have heq2 : @decide (f v = f d.2.1) (Classical.propDecidable _) =
                @decide (v = d.2.1) (Classical.propDecidable _) :=
              decide_eq_decide.mpr ⟨hInj hv hd2, congrArg f⟩
            have heq3 : @decide (f v = f d.2.2) (Classical.propDecidable _) =
                @decide (v = d.2.2) (Classical.propDecidable _) :=
              decide_eq_decide.mpr ⟨hInj hv hd3, congrArg f⟩
            let g₁ : AnnTri3 → Option (R3 × R3) := fun t =>
              if @decide (f v = t.1) (Classical.propDecidable _) then some (t.2.1, t.2.2)
              else if @decide (f v = t.2.1) (Classical.propDecidable _) then some (t.2.2, t.1)
              else if @decide (f v = t.2.2) (Classical.propDecidable _) then some (t.1, t.2.1)
              else none
            let g₂ : AnnTri3 → Option (R3 × R3) := fun t =>
              if @decide (v = t.1) (Classical.propDecidable _) then some (t.2.1, t.2.2)
              else if @decide (v = t.2.1) (Classical.propDecidable _) then some (t.2.2, t.1)
              else if @decide (v = t.2.2) (Classical.propDecidable _) then some (t.1, t.2.1)
              else none
            have hg1_d : g₁ (φ d) = (g₂ d).map ψ := by
              dsimp only [g₁, g₂, φ, ψ]
              rw [heq1, heq2, heq3]
              cases @decide (v = d.1) (Classical.propDecidable _) <;>
                cases @decide (v = d.2.1) (Classical.propDecidable _) <;>
                cases @decide (v = d.2.2) (Classical.propDecidable _) <;> rfl
            change List.filterMap g₁ (φ d :: ds.map φ) = List.map ψ (List.filterMap g₂ (d :: ds))
            cases hgd : g₂ d with
            | none =>
              have hg1_none : g₁ (φ d) = none := by rw [hg1_d, hgd]; rfl
              rw [List.filterMap_cons_none hg1_none, List.filterMap_cons_none hgd]
              exact ih hds_dom
            | some e =>
              have hg1_some : g₁ (φ d) = some (ψ e) := by rw [hg1_d, hgd]; rfl
              rw [List.filterMap_cons_some hg1_some, List.filterMap_cons_some hgd, List.map_cons]
              exact congrArg (ψ e :: ·) (ih hds_dom)
        have hArrowDom : ∀ v : R3, ∀ e ∈ annLinkArrows domTris v, e.1 ∈ X ∧ e.2 ∈ X := by
          intro v e he
          unfold annLinkArrows at he
          rcases List.mem_filterMap.mp he with ⟨d, hd, hopt⟩
          obtain ⟨hd1, hd2, hd3⟩ := hVertInDom d hd
          split_ifs at hopt
          · injection hopt with hopt; rw [← hopt]; exact ⟨hd2, hd3⟩
          · injection hopt with hopt; rw [← hopt]; exact ⟨hd3, hd1⟩
          · injection hopt with hopt; rw [← hopt]; exact ⟨hd1, hd2⟩
        intro w hw
        have hw_vert : ∃ v ∈ annSurfVerts domTris, v ∈ X ∧ f v = w := by
          let _ : DecidableEq R3 := Classical.decEq R3
          have hw_flat := List.mem_dedup.mp hw
          rcases List.mem_flatMap.mp hw_flat with ⟨t, ht, hwt⟩
          rcases List.mem_map.mp ht with ⟨d, hd, rfl⟩
          obtain ⟨hd1, hd2, hd3⟩ := hVertInDom d hd
          simp only [φ, List.mem_cons, List.not_mem_nil, or_false] at hwt
          rcases hwt with rfl | rfl | rfl
          · exact ⟨d.1, List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨d, hd, by simp⟩), hd1, rfl⟩
          · exact ⟨d.2.1, List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨d, hd, by simp⟩), hd2, rfl⟩
          · exact ⟨d.2.2, List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨d, hd, by simp⟩), hd3, rfl⟩
        rcases hw_vert with ⟨v, hv_verts, hv_X, rfl⟩
        rw [hLinkMap domTris (fun _ h => h) v hv_X]
        rcases hOri_dom.2.2.2.2 v hv_verts with ⟨us, hus_nd, hv_not_us, hFan⟩
        rcases hFan with ⟨h3, hPerm⟩ | ⟨h2, hPerm⟩
        · have hus_X : ∀ u ∈ us, u ∈ X := by
            intro u hu
            rcases List.mem_iff_getElem.mp hu with ⟨k, hk, rfl⟩
            let ik : Fin us.length := ⟨k, hk⟩
            have hmem_map : (us[k]'hk, us[(k + 1) % us.length]'(Nat.mod_lt _ (by omega))) ∈
                (List.finRange us.length).map (fun i =>
                  (us[i.val]'i.isLt,
                   us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) :=
              List.mem_map.mpr ⟨ik, List.mem_finRange ik, rfl⟩
            exact (hArrowDom v _ (hPerm.symm.subset hmem_map)).1
          refine ⟨us.map f,
            hus_nd.map_on (fun x hx y hy hxy => hInj (hus_X x hx) (hus_X y hy) hxy),
            ?_, Or.inl ⟨by simp [h3], ?_⟩⟩
          · intro hfv_mem
            rcases List.mem_map.mp hfv_mem with ⟨u, hu, hfuv⟩
            exact hv_not_us (hInj (hus_X u hu) hv_X hfuv ▸ hu)
          · have hPerm_map := hPerm.map ψ
            have hListEq : ((List.finRange us.length).map (fun i =>
                (us[i.val]'i.isLt,
                 us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))).map ψ =
              (List.finRange (us.map f).length).map (fun i =>
                ((us.map f)[i.val]'i.isLt,
                 (us.map f)[(i.val + 1) % (us.map f).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) :=
              List.ext_getElem (by simp) (fun k hk1 hk2 => by simp [ψ, List.getElem_finRange])
            rwa [hListEq] at hPerm_map
        · have hus_X : ∀ u ∈ us, u ∈ X := by
            intro u hu
            rcases List.mem_iff_getElem.mp hu with ⟨k, hk, rfl⟩
            by_cases hk_lt : k < us.length - 1
            · let ik : Fin (us.length - 1) := ⟨k, hk_lt⟩
              have hmem_map : (us[k]'hk, us[k + 1]'(by omega)) ∈
                  (List.finRange (us.length - 1)).map (fun i =>
                    (us[i.val]'(by omega), us[i.val + 1]'(by omega))) :=
                List.mem_map.mpr ⟨ik, List.mem_finRange ik, rfl⟩
              exact (hArrowDom v _ (hPerm.symm.subset hmem_map)).1
            · have hk_eq : k = us.length - 1 := by omega
              let ik : Fin (us.length - 1) := ⟨us.length - 2, by omega⟩
              have hmem_map : (us[us.length - 2]'(by omega), us[us.length - 2 + 1]'(by omega)) ∈
                  (List.finRange (us.length - 1)).map (fun i =>
                    (us[i.val]'(by omega), us[i.val + 1]'(by omega))) :=
                List.mem_map.mpr ⟨ik, List.mem_finRange ik, rfl⟩
              have hidx_eq : us.length - 2 + 1 = k := by omega
              have h2_in := (hArrowDom v _ (hPerm.symm.subset hmem_map)).2
              simpa [hidx_eq] using h2_in
          refine ⟨us.map f,
            hus_nd.map_on (fun x hx y hy hxy => hInj (hus_X x hx) (hus_X y hy) hxy),
            ?_, Or.inr ⟨by simp [h2], ?_⟩⟩
          · intro hfv_mem
            rcases List.mem_map.mp hfv_mem with ⟨u, hu, hfuv⟩
            exact hv_not_us (hInj (hus_X u hu) hv_X hfuv ▸ hu)
          · have hPerm_map := hPerm.map ψ
            have hListEq : ((List.finRange (us.length - 1)).map (fun i =>
                (us[i.val]'(by omega), us[i.val + 1]'(by omega)))).map ψ =
              (List.finRange ((us.map f).length - 1)).map (fun i =>
                ((us.map f)[i.val]'(by omega), (us.map f)[i.val + 1]'(by omega))) :=
              List.ext_getElem (by simp) (fun k hk1 hk2 => by simp [ψ, List.getElem_finRange])
            rwa [hListEq] at hPerm_map

    exact ⟨hOri_push, hSurf_push, hBdry_push⟩

  
  have hBdrySub : ∀ (S₁ S₂ : List AnnTri3),
      IsOrientedTriSurf2 S₁ → IsOrientedTriSurf2 S₂ →
      annSurfCarrier S₁ = annSurfCarrier S₂ →
      annBdryCarrier S₁ ⊆ annBdryCarrier S₂ := by
    intro S₁ S₂ hOri₁ hOri₂ hSurfEq y₀ hy₀_S1
    by_contra hy₀_not
    rcases hy₀_S1 with ⟨⟨a, b⟩, hab_bdry, hy₀_seg⟩
    dsimp only at hy₀_seg
    rw [segment_eq_image] at hy₀_seg
    rcases hy₀_seg with ⟨θ₀, ⟨hθ₀_lo, hθ₀_hi⟩, hy₀_eq⟩
    dsimp only at hy₀_eq
    have hab_dir : (a, b) ∈ annDirEdges S₁ := (List.mem_filter.mp hab_bdry).1
    have hab_ne : b - a ≠ 0 := by
      rcases List.mem_flatMap.mp hab_dir with ⟨t, ht, het⟩
      obtain ⟨h12, h23, h31⟩ := hDistinctVerts t (hOri₁.2.2.1 t ht)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at het
      rcases het with h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      · exact sub_ne_zero.mpr h12.symm
      · exact sub_ne_zero.mpr h23.symm
      · exact sub_ne_zero.mpr h31.symm
    let γ_seg : ℝ → R3 := fun θ => a + θ • (b - a)
    have hγ_eq : ∀ θ : ℝ, γ_seg θ = (1 - θ) • a + θ • b := by
      intro θ; dsimp [γ_seg]; ext i; simp; ring
    have hCont_γ : Continuous γ_seg :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hOpen_pre : IsOpen (γ_seg ⁻¹' (annBdryCarrier S₂)ᶜ) :=
      (isOpen_compl_iff.mpr (hClosedBdry S₂)).preimage hCont_γ
    have hθ₀_pre : θ₀ ∈ γ_seg ⁻¹' (annBdryCarrier S₂)ᶜ := by
      change γ_seg θ₀ ∉ annBdryCarrier S₂
      rw [hγ_eq θ₀, hy₀_eq]
      exact hy₀_not
    obtain ⟨η₀, hη₀_pos, hBall_θ⟩ := Metric.isOpen_iff.mp hOpen_pre θ₀ hθ₀_pre
    let θ_lo : ℝ := max 0 (θ₀ - η₀ / 2)
    let θ_hi : ℝ := min 1 (θ₀ + η₀ / 2)
    have hθ_lt : θ_lo < θ_hi :=
      max_lt (lt_min zero_lt_one (by linarith)) (lt_min (by linarith) (by linarith))
    obtain ⟨θ_star, hθs_lo, hθs_hi, hz_not_verts⟩ :=
      hAvoidListOnLine a (b - a) hab_ne θ_lo θ_hi hθ_lt
        (S₂.flatMap fun t => [t.1, t.2.1, t.2.2])
    have hθs_0 : 0 < θ_star := lt_of_le_of_lt (le_max_left _ _) hθs_lo
    have hθs_1 : θ_star < 1 := lt_of_lt_of_le hθs_hi (min_le_left _ _)
    set z_star : R3 := (1 - θ_star) • a + θ_star • b
    have hz_eq_γ : z_star = a + θ_star • (b - a) := (hγ_eq θ_star).symm
    have hz_not_bdry₂ : z_star ∉ annBdryCarrier S₂ := by
      rw [hz_eq_γ]
      apply hBall_θ
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : θ₀ - η₀ / 2 ≤ θ_lo := le_max_right _ _
      have h2 : θ_hi ≤ θ₀ + η₀ / 2 := min_le_right _ _
      exact ⟨by linarith, by linarith⟩
    have hz_not_V₂ : ∀ τ ∈ S₂, z_star ∉ ({τ.1, τ.2.1, τ.2.2} : Set R3) := by
      intro τ hτ hmem
      apply hz_not_verts
      rw [← hz_eq_γ]
      refine List.mem_flatMap.mpr ⟨τ, hτ, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h | h | h <;> simp [h]

    obtain ⟨t₀, ht₀, c, δ, hδ_pos, hV₀, hNC₀, hIsol⟩ :=
      hBdryEdgeIsol S₁ hOri₁ a b hab_bdry θ_star hθs_0 hθs_1
    set d₁ : R3 := b - a
    set d₂ : R3 := c - a
    set n : R3 := crossR3 d₁ d₂
    set w : R3 := crossR3 n d₁
    have hn_pos : 0 < ‖n‖ ^ 2 := hCrossNe a b c hNC₀
    have hnd1 : inner ℝ n d₁ = 0 := by
      rw [hInnerApply]; change d₁ 0 * (d₁ 1 * d₂ 2 - d₁ 2 * d₂ 1) +
        d₁ 1 * (d₁ 2 * d₂ 0 - d₁ 0 * d₂ 2) + d₁ 2 * (d₁ 0 * d₂ 1 - d₁ 1 * d₂ 0) = 0; ring
    have hnd2 : inner ℝ n d₂ = 0 := by
      rw [hInnerApply]; change d₂ 0 * (d₁ 1 * d₂ 2 - d₁ 2 * d₂ 1) +
        d₂ 1 * (d₁ 2 * d₂ 0 - d₁ 0 * d₂ 2) + d₂ 2 * (d₁ 0 * d₂ 1 - d₁ 1 * d₂ 0) = 0; ring
    have hnw : inner ℝ n w = 0 := by
      rw [hInnerApply]; change (n 1 * d₁ 2 - n 2 * d₁ 1) * n 0 +
        (n 2 * d₁ 0 - n 0 * d₁ 2) * n 1 + (n 0 * d₁ 1 - n 1 * d₁ 0) * n 2 = 0; ring
    have hwd1 : inner ℝ w d₁ = 0 := by
      rw [hInnerApply]; change d₁ 0 * (n 1 * d₁ 2 - n 2 * d₁ 1) +
        d₁ 1 * (n 2 * d₁ 0 - n 0 * d₁ 2) + d₁ 2 * (n 0 * d₁ 1 - n 1 * d₁ 0) = 0; ring
    have hwd2 : inner ℝ w d₂ = ‖n‖ ^ 2 := by
      rw [hInnerApply, hNormSq]
      have hn0 : n 0 = d₁ 1 * d₂ 2 - d₁ 2 * d₂ 1 := rfl
      have hn1 : n 1 = d₁ 2 * d₂ 0 - d₁ 0 * d₂ 2 := rfl
      have hn2 : n 2 = d₁ 0 * d₂ 1 - d₁ 1 * d₂ 0 := rfl
      change d₂ 0 * (n 1 * d₁ 2 - n 2 * d₁ 1) + d₂ 1 * (n 2 * d₁ 0 - n 0 * d₁ 2) +
        d₂ 2 * (n 0 * d₁ 1 - n 1 * d₁ 0) = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2
      rw [hn0, hn1, hn2]; ring
    have hw_pos : 0 < ‖w‖ ^ 2 := by
      by_contra hle
      have hsq : ‖w‖ ^ 2 ≤ 0 := le_of_not_gt hle
      have hw0 : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
      rw [hw0, inner_zero_left] at hwd2
      linarith
    obtain ⟨hd_pos, hExpand⟩ := hOrthoBasis n w hnw hn_pos hw_pos
    set d : R3 := crossR3 n w

    have hHalfPlane : ∀ x ∈ Metric.ball z_star δ, x ∈ annSurfCarrier S₂ →
        inner ℝ n (x - z_star) = 0 ∧ 0 ≤ inner ℝ w (x - z_star) := by
      intro x hx_ball hx_S2
      rw [← hSurfEq] at hx_S2
      have hx_t₀ : x ∈ annTriSet t₀ := hIsol x hx_ball hx_S2
      unfold annTriSet at hx_t₀
      rw [hV₀, hBaryIff] at hx_t₀
      rcases hx_t₀ with ⟨α₀, α₁, α₂, _, _, hα₂, hsum, rfl⟩
      have hdiff : (α₀ • a + α₁ • b + α₂ • c) - z_star =
          (α₁ - θ_star) • d₁ + α₂ • d₂ := by
        dsimp [z_star, d₁, d₂]
        have hα₀ : α₀ = 1 - α₁ - α₂ := by linarith
        rw [hα₀]; ext i; simp; ring
      rw [hdiff, inner_add_right, inner_smul_right, inner_smul_right,
          inner_add_right, inner_smul_right, inner_smul_right,
          hnd1, hnd2, hwd1, hwd2]
      have hpos_prod : 0 ≤ α₂ * ‖n‖ ^ 2 := mul_nonneg hα₂ (le_of_lt hn_pos)
      exact ⟨by ring, by linarith⟩

    have hz_in_S₂ : z_star ∈ annSurfCarrier S₂ := by
      rw [← hSurfEq]
      refine ⟨t₀, ht₀, ?_⟩
      unfold annTriSet; rw [hV₀]
      exact (hBaryIff a b c z_star).mpr
        ⟨1 - θ_star, θ_star, 0, by linarith, le_of_lt hθs_0, le_rfl, by ring, by simp [z_star]⟩
    rcases hz_in_S₂ with ⟨τ₁, hτ₁, hz_τ₁⟩

    by_cases hEdges : z_star ∈ surfTriEdges τ₁
    · 
      have hex_edge : ∃ u₀ u₁ q₁ : R3,
          (u₀, u₁) ∈ [(τ₁.1, τ₁.2.1), (τ₁.2.1, τ₁.2.2), (τ₁.2.2, τ₁.1)] ∧
          ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) = {u₀, u₁, q₁} ∧
          z_star ∈ segment ℝ u₀ u₁ := by
        rcases hEdges with (hseg | hseg) | hseg
        · exact ⟨τ₁.1, τ₁.2.1, τ₁.2.2, by simp, rfl, hseg⟩
        · refine ⟨τ₁.2.1, τ₁.2.2, τ₁.1, by simp, ?_, hseg⟩; ext q; simp; tauto
        · refine ⟨τ₁.2.2, τ₁.1, τ₁.2.1, by simp, ?_, hseg⟩; ext q; simp; tauto
      rcases hex_edge with ⟨u₀, u₁, q₁, he₁, hV₁, hz_seg⟩
      rw [segment_eq_image] at hz_seg
      rcases hz_seg with ⟨lam, ⟨hlam0, hlam1⟩, hlam_eq⟩
      dsimp only at hlam_eq
      have hlam_pos : 0 < lam := by
        rcases eq_or_lt_of_le hlam0 with rfl | hpos
        · exfalso; simp only [sub_zero, one_smul, zero_smul, add_zero] at hlam_eq
          exact hz_not_V₂ τ₁ hτ₁ (hV₁ ▸ (by simp [← hlam_eq]))
        · exact hpos
      have hlam_lt1 : lam < 1 := by
        rcases lt_or_eq_of_le hlam1 with hlt | rfl
        · exact hlt
        · exfalso; simp only [sub_self, zero_smul, one_smul, zero_add] at hlam_eq
          exact hz_not_V₂ τ₁ hτ₁ (hV₁ ▸ (by simp [← hlam_eq]))
      have hu01_dir : (u₀, u₁) ∈ annDirEdges S₂ := List.mem_flatMap.mpr ⟨τ₁, hτ₁, he₁⟩
      have hu10_dir : (u₁, u₀) ∈ annDirEdges S₂ := by
        by_contra hnot_rev
        apply hz_not_bdry₂
        refine ⟨(u₀, u₁), List.mem_filter.mpr ⟨hu01_dir, ?_⟩, ?_⟩
        · exact (@decide_eq_true_eq ((u₁, u₀) ∉ annDirEdges S₂)
            (Classical.propDecidable _)).mpr hnot_rev
        · rw [segment_eq_image]
          exact ⟨lam, ⟨le_of_lt hlam_pos, le_of_lt hlam_lt1⟩, hlam_eq⟩
      rcases List.mem_flatMap.mp hu10_dir with ⟨τ₂, hτ₂, he₂⟩
      have hex_q₂ : ∃ q₂ : R3, ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3) = {u₀, u₁, q₂} := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he₂
        rcases he₂ with h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        · refine ⟨τ₂.2.2, ?_⟩; ext q; simp; tauto
        · refine ⟨τ₂.1, ?_⟩; ext q; simp; tauto
        · refine ⟨τ₂.2.1, ?_⟩; ext q; simp; tauto
      rcases hex_q₂ with ⟨q₂, hV₂⟩
      have hInter_seg : annTriSet τ₁ ∩ annTriSet τ₂ = segment ℝ u₀ u₁ :=
        hSharedEdgeInter S₂ hOri₂ τ₁ hτ₁ τ₂ hτ₂ u₀ u₁ q₁ q₂ he₁ hV₁ he₂ hV₂

      have hNC₁ : ¬ Collinear ℝ ({u₀, u₁, q₁} : Set R3) := by
        have h := hOri₂.2.2.1 τ₁ hτ₁; rwa [hV₁] at h
      obtain ⟨hu01_ne, _, _⟩ := hDistinctVerts (u₀, u₁, q₁) hNC₁
      dsimp only at hu01_ne
      set v₀ : R3 := u₁ - u₀
      have hv₀_ne : v₀ ≠ 0 := sub_ne_zero.mpr hu01_ne.symm
      have hm_lam_pos : 0 < min lam (1 - lam) := lt_min hlam_pos (by linarith)
      let ε₁ : ℝ := min ((1 / 2 : ℝ) * min lam (1 - lam)) (δ / (2 * (‖v₀‖ + 1)))
      have hdenom_v0 : 0 < 2 * (‖v₀‖ + 1) := by linarith [norm_nonneg v₀]
      have hε₁_pos : 0 < ε₁ := lt_min (by linarith) (div_pos hδ_pos hdenom_v0)
      have hε₁_lam : ε₁ ≤ (1 / 2 : ℝ) * min lam (1 - lam) := min_le_left _ _
      have hε₁_le_l : ε₁ ≤ (1 / 2 : ℝ) * lam :=
        le_trans hε₁_lam (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
      have hε₁_le_1l : ε₁ ≤ (1 / 2 : ℝ) * (1 - lam) :=
        le_trans hε₁_lam (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
      have hε₁_norm : ε₁ * ‖v₀‖ < δ := by
        have hle : ε₁ ≤ δ / (2 * (‖v₀‖ + 1)) := min_le_right _ _
        have hmul : ε₁ * ‖v₀‖ ≤ (δ / (2 * (‖v₀‖ + 1))) * ‖v₀‖ :=
          mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        have hlt : (δ / (2 * (‖v₀‖ + 1))) * ‖v₀‖ < δ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hdenom_v0]
          have : 0 ≤ ‖v₀‖ := norm_nonneg v₀
          have : 0 < δ * (‖v₀‖ + 2) := mul_pos hδ_pos (by linarith)
          linarith
        linarith
      have hPlus_in : z_star + ε₁ • v₀ ∈ Metric.ball z_star δ ∧
          z_star + ε₁ • v₀ ∈ annSurfCarrier S₂ := by
        refine ⟨?_, τ₁, hτ₁, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
              norm_smul, Real.norm_eq_abs, abs_of_pos hε₁_pos]
          exact hε₁_norm
        · unfold annTriSet; rw [hV₁]
          refine (hBaryIff u₀ u₁ q₁ _).mpr ⟨1 - (lam + ε₁), lam + ε₁, 0,
            by linarith, by linarith, le_rfl, by ring, ?_⟩
          rw [← hlam_eq]; dsimp [v₀]; ext i; simp; ring
      have hMinus_in : z_star - ε₁ • v₀ ∈ Metric.ball z_star δ ∧
          z_star - ε₁ • v₀ ∈ annSurfCarrier S₂ := by
        refine ⟨?_, τ₁, hτ₁, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm]
          have hsub : (z_star - ε₁ • v₀) - z_star = -(ε₁ • v₀) := by abel
          rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hε₁_pos]
          exact hε₁_norm
        · unfold annTriSet; rw [hV₁]
          refine (hBaryIff u₀ u₁ q₁ _).mpr ⟨1 - (lam - ε₁), lam - ε₁, 0,
            by linarith, by linarith, le_rfl, by ring, ?_⟩
          rw [← hlam_eq]; dsimp [v₀]; ext i; simp; ring
      obtain ⟨hnp, hwp⟩ := hHalfPlane _ hPlus_in.1 hPlus_in.2
      obtain ⟨_, hwm⟩ := hHalfPlane _ hMinus_in.1 hMinus_in.2
      rw [add_sub_cancel_left, inner_smul_right] at hnp hwp
      have hsub_m : (z_star - ε₁ • v₀) - z_star = (-ε₁) • v₀ := by ext i; simp
      rw [hsub_m, inner_smul_right] at hwm
      have hnv₀ : inner ℝ n v₀ = 0 := (mul_eq_zero.mp hnp).resolve_left (ne_of_gt hε₁_pos)
      have hwv₀ : inner ℝ w v₀ = 0 := by
        have h1 : 0 ≤ inner ℝ w v₀ :=
          nonneg_of_mul_nonneg_right hwp hε₁_pos
        have h2 : inner ℝ w v₀ ≤ 0 := by
          have hnn : 0 ≤ ε₁ * (-inner ℝ w v₀) := by linarith
          have := nonneg_of_mul_nonneg_right hnn hε₁_pos
          linarith
        linarith
      let κ : ℝ := inner ℝ d v₀ / ‖d‖ ^ 2
      have hv₀_eq_d : v₀ = κ • d := by
        have hex := hExpand v₀
        rw [hnv₀, hwv₀, zero_div, zero_div, zero_smul, zero_smul, zero_add, zero_add] at hex
        exact hex
      have hκ_ne : κ ≠ 0 := by
        intro h0; apply hv₀_ne; rw [hv₀_eq_d, h0, zero_smul]
      have hd_eq_v₀ : d = κ⁻¹ • v₀ := by
        rw [hv₀_eq_d, smul_smul, inv_mul_cancel₀ hκ_ne, one_smul]

      have hApexDecomp : ∀ (τ : AnnTri3) (q : R3), τ ∈ S₂ →
          ({τ.1, τ.2.1, τ.2.2} : Set R3) = {u₀, u₁, q} →
          ∃ α β : ℝ, 0 < β ∧ q - u₀ = α • v₀ + β • w := by
        intro τ q hτ hV
        have hNC_q : ¬ Collinear ℝ ({u₀, u₁, q} : Set R3) := by
          have h := hOri₂.2.2.1 τ hτ; rwa [hV] at h
        let θ_q : ℝ := min (1 / 2 : ℝ) (δ / (2 * (‖q - z_star‖ + 1)))
        have hden_q : 0 < 2 * (‖q - z_star‖ + 1) := by linarith [norm_nonneg (q - z_star)]
        have hθq_pos : 0 < θ_q := lt_min (by norm_num) (div_pos hδ_pos hden_q)
        have hθq_le : θ_q ≤ 1 / 2 := min_le_left _ _
        let x_q : R3 := (1 - θ_q) • z_star + θ_q • q
        have hxq_ball : x_q ∈ Metric.ball z_star δ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : x_q - z_star = θ_q • (q - z_star) := by dsimp [x_q]; ext i; simp; ring
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hθq_pos]
          have hle : θ_q ≤ δ / (2 * (‖q - z_star‖ + 1)) := min_le_right _ _
          have hmul : θ_q * ‖q - z_star‖ ≤ (δ / (2 * (‖q - z_star‖ + 1))) * ‖q - z_star‖ :=
            mul_le_mul_of_nonneg_right hle (norm_nonneg _)
          have hlt : (δ / (2 * (‖q - z_star‖ + 1))) * ‖q - z_star‖ < δ := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ hden_q]
            have : 0 < δ * (‖q - z_star‖ + 2) :=
              mul_pos hδ_pos (by linarith [norm_nonneg (q - z_star)])
            linarith
          linarith
        have hxq_S2 : x_q ∈ annSurfCarrier S₂ := by
          refine ⟨τ, hτ, ?_⟩
          unfold annTriSet; rw [hV]
          refine (hBaryIff u₀ u₁ q _).mpr
            ⟨(1 - θ_q) * (1 - lam), (1 - θ_q) * lam, θ_q,
             mul_nonneg (by linarith) (by linarith),
             mul_nonneg (by linarith) (le_of_lt hlam_pos),
             le_of_lt hθq_pos, by ring, ?_⟩
          dsimp [x_q]; rw [← hlam_eq]; ext i; simp; ring
        obtain ⟨hn_xq, hw_xq⟩ := hHalfPlane x_q hxq_ball hxq_S2
        have hxq_sub : x_q - z_star = θ_q • ((q - u₀) - lam • v₀) := by
          dsimp [x_q, v₀]; rw [← hlam_eq]; ext i; simp; ring
        rw [hxq_sub, inner_smul_right, inner_sub_right, inner_smul_right, hnv₀,
            mul_zero, sub_zero] at hn_xq
        rw [hxq_sub, inner_smul_right, inner_sub_right, inner_smul_right, hwv₀,
            mul_zero, sub_zero] at hw_xq
        have hnq : inner ℝ n (q - u₀) = 0 :=
          (mul_eq_zero.mp hn_xq).resolve_left (ne_of_gt hθq_pos)
        have hwq_nn : 0 ≤ inner ℝ w (q - u₀) :=
          nonneg_of_mul_nonneg_right hw_xq hθq_pos
        have hwq_pos : 0 < inner ℝ w (q - u₀) := by
          rcases eq_or_lt_of_le hwq_nn with hzero | hpos
          · exfalso
            have hex_q := hExpand (q - u₀)
            rw [hnq, ← hzero, zero_div, zero_div, zero_smul, zero_smul,
                zero_add, zero_add] at hex_q
            apply hNC_q
            rw [collinear_iff_exists_forall_eq_smul_vadd]
            refine ⟨u₀, d, fun pt hpt => ?_⟩
            rcases hpt with hpt | hpt | hpt <;> rw [hpt]
            · exact ⟨0, by simp⟩
            · refine ⟨κ, ?_⟩
              calc u₁ = v₀ + u₀ := by dsimp [v₀]; abel
                _ = κ • d + u₀ := by rw [hv₀_eq_d]
            · refine ⟨inner ℝ d (q - u₀) / ‖d‖ ^ 2, ?_⟩
              calc q = (q - u₀) + u₀ := by abel
                _ = (inner ℝ d (q - u₀) / ‖d‖ ^ 2) • d + u₀ := by rw [← hex_q]
          · exact hpos
        refine ⟨(inner ℝ d (q - u₀) / ‖d‖ ^ 2) * κ⁻¹, inner ℝ w (q - u₀) / ‖w‖ ^ 2,
          div_pos hwq_pos hw_pos, ?_⟩
        calc q - u₀
            = (inner ℝ n (q - u₀) / ‖n‖ ^ 2) • n + (inner ℝ w (q - u₀) / ‖w‖ ^ 2) • w +
                (inner ℝ d (q - u₀) / ‖d‖ ^ 2) • d := hExpand (q - u₀)
          _ = ((inner ℝ d (q - u₀) / ‖d‖ ^ 2) * κ⁻¹) • v₀ +
                (inner ℝ w (q - u₀) / ‖w‖ ^ 2) • w := by
              rw [hnq, zero_div, zero_smul, zero_add, hd_eq_v₀, smul_smul, add_comm]

      obtain ⟨α₁, β₁, hβ₁_pos, hq₁_eq⟩ := hApexDecomp τ₁ q₁ hτ₁ hV₁
      obtain ⟨α₂, β₂, hβ₂_pos, hq₂_eq⟩ := hApexDecomp τ₂ q₂ hτ₂ hV₂
      let m_lam : ℝ := min lam (1 - lam)
      let s_step : ℝ := (1 / 2 : ℝ) * min (β₁ * m_lam / (|α₁| + 1)) (β₂ * m_lam / (|α₂| + 1))
      have hs_pos : 0 < s_step := by
        refine mul_pos (by norm_num) (lt_min ?_ ?_)
        · exact div_pos (mul_pos hβ₁_pos hm_lam_pos) (by positivity)
        · exact div_pos (mul_pos hβ₂_pos hm_lam_pos) (by positivity)

      have hInTri_s : ∀ (τ : AnnTri3) (q : R3) (α β : ℝ),
          ({τ.1, τ.2.1, τ.2.2} : Set R3) = {u₀, u₁, q} →
          0 < β → q - u₀ = α • v₀ + β • w →
          s_step ≤ (1 / 2 : ℝ) * (β * m_lam / (|α| + 1)) →
          z_star + s_step • w ∈ annTriSet τ := by
        intro τ q α β hV hβ hq_sub hs_le
        let c_w : ℝ := s_step / β
        let b_w : ℝ := lam - c_w * α
        let a_w : ℝ := 1 - b_w - c_w
        have hc_pos : 0 < c_w := div_pos hs_pos hβ
        have hden_a : 0 < |α| + 1 := by positivity
        have hc_bound : c_w * (|α| + 1) ≤ (1 / 2 : ℝ) * m_lam := by
          have hdiv_le : s_step / β ≤ (1 / 2 : ℝ) * m_lam / (|α| + 1) := by
            have h1 := div_le_div_of_nonneg_right hs_le (le_of_lt hβ)
            have h2 : (1 / 2 : ℝ) * (β * m_lam / (|α| + 1)) / β =
                (1 / 2 : ℝ) * m_lam / (|α| + 1) := by
              have hβ_ne : β ≠ 0 := ne_of_gt hβ
              field_simp [hβ_ne]
            rwa [h2] at h1
          calc c_w * (|α| + 1)
              ≤ ((1 / 2 : ℝ) * m_lam / (|α| + 1)) * (|α| + 1) :=
                mul_le_mul_of_nonneg_right hdiv_le (le_of_lt hden_a)
            _ = (1 / 2 : ℝ) * m_lam := div_mul_cancel₀ _ (ne_of_gt hden_a)
        have hca_le : c_w * α ≤ c_w * (|α| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [le_abs_self α]) (le_of_lt hc_pos)
        have hc1ma_le : c_w * (1 - α) ≤ c_w * (|α| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [neg_le_abs α]) (le_of_lt hc_pos)
        have hm_le1 : m_lam ≤ lam := min_le_left _ _
        have hm_le2 : m_lam ≤ 1 - lam := min_le_right _ _
        have hb_nn : 0 ≤ b_w := by dsimp [b_w]; linarith
        have ha_nn : 0 ≤ a_w := by
          have ha_eq : a_w = (1 - lam) - c_w * (1 - α) := by dsimp [a_w, b_w]; ring
          rw [ha_eq]; linarith
        unfold annTriSet; rw [hV]
        refine (hBaryIff u₀ u₁ q _).mpr ⟨a_w, b_w, c_w, ha_nn, hb_nn, le_of_lt hc_pos,
          by dsimp [a_w]; ring, ?_⟩
        have hq_val : q = u₀ + α • v₀ + β • w := by
          calc q = u₀ + (q - u₀) := by abel
            _ = u₀ + α • v₀ + β • w := by rw [hq_sub, add_assoc]
        have hcβ : c_w * β = s_step := div_mul_cancel₀ s_step (ne_of_gt hβ)
        rw [← hlam_eq, hq_val]
        dsimp [a_w, b_w, v₀]
        ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        calc (1 - lam) * u₀ i + lam * u₁ i + s_step * w i
            = (1 - (lam - c_w * α) - c_w) * u₀ i + (lam - c_w * α) * u₁ i +
                c_w * (u₀ i + α * (u₁ i - u₀ i)) + (c_w * β) * w i := by
              rw [hcβ]; ring
          _ = (1 - (lam - c_w * α) - c_w) * u₀ i + (lam - c_w * α) * u₁ i +
                c_w * (u₀ i + α * (u₁ i - u₀ i) + β * w i) := by ring

      have hz_s_1 : z_star + s_step • w ∈ annTriSet τ₁ :=
        hInTri_s τ₁ q₁ α₁ β₁ hV₁ hβ₁_pos hq₁_eq
          (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
      have hz_s_2 : z_star + s_step • w ∈ annTriSet τ₂ :=
        hInTri_s τ₂ q₂ α₂ β₂ hV₂ hβ₂_pos hq₂_eq
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
      have hz_s_seg : z_star + s_step • w ∈ segment ℝ u₀ u₁ := by
        rw [← hInter_seg]; exact ⟨hz_s_1, hz_s_2⟩
      rw [segment_eq_image] at hz_s_seg
      rcases hz_s_seg with ⟨t_seg, _, ht_seg⟩
      dsimp only at ht_seg
      have hvec_eq : t_seg • v₀ = lam • v₀ + s_step • w := by
        calc t_seg • v₀ = ((1 - t_seg) • u₀ + t_seg • u₁) - u₀ := by
              dsimp [v₀]; ext i; simp; ring
          _ = (z_star + s_step • w) - u₀ := by rw [ht_seg]
          _ = lam • v₀ + s_step • w := by
              rw [← hlam_eq]; dsimp [v₀]; ext i; simp; ring
      have hinner_eq := congrArg (inner ℝ w) hvec_eq
      simp only [inner_smul_right, inner_add_right, hwv₀, real_inner_self_eq_norm_sq,
          mul_zero, zero_add] at hinner_eq
      have hpos_rhs : 0 < s_step * ‖w‖ ^ 2 := mul_pos hs_pos hw_pos
      linarith

    · 
      rcases τ₁ with ⟨p₀, p₁, p₂⟩
      obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum, hz_bary⟩ :=
        (hBaryIff p₀ p₁ p₂ z_star).mp hz_τ₁
      obtain ⟨hα₀_pos, hα₁_pos, hα₂_pos⟩ :=
        hOpenBaryPos p₀ p₁ p₂ z_star hEdges α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum hz_bary
      let m_α : ℝ := min α₀ (min α₁ α₂)
      have hm_α_pos : 0 < m_α := lt_min hα₀_pos (lt_min hα₁_pos hα₂_pos)
      let D_norm : ℝ := 2 * (‖p₁ - p₀‖ + ‖p₂ - p₀‖ + 1)
      have hD_pos : 0 < D_norm := by
        dsimp [D_norm]; linarith [norm_nonneg (p₁ - p₀), norm_nonneg (p₂ - p₀)]
      let ε₀ : ℝ := min ((1 / 2 : ℝ) * m_α) (δ / D_norm)
      have hε₀_pos : 0 < ε₀ := lt_min (by linarith) (div_pos hδ_pos hD_pos)
      have hε₀_le_α₀ : ε₀ ≤ (1 / 2 : ℝ) * α₀ :=
        le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
      have hε₀_le_α₁ : ε₀ ≤ (1 / 2 : ℝ) * α₁ :=
        le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left
          (le_trans (min_le_right _ _) (min_le_left _ _)) (by norm_num))
      have hε₀_le_α₂ : ε₀ ≤ (1 / 2 : ℝ) * α₂ :=
        le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left
          (le_trans (min_le_right _ _) (min_le_right _ _)) (by norm_num))

      have hDirPerp : ∀ u : R3, ‖u‖ ≤ ‖p₁ - p₀‖ + ‖p₂ - p₀‖ →
          z_star + ε₀ • u ∈ annTriSet (p₀, p₁, p₂) →
          z_star - ε₀ • u ∈ annTriSet (p₀, p₁, p₂) →
          inner ℝ n u = 0 ∧ inner ℝ w u = 0 := by
        intro u hu_le h_plus h_minus
        have hεu_lt : ε₀ * ‖u‖ < δ := by
          have h1 : ε₀ ≤ δ / D_norm := min_le_right _ _
          have h2 : ε₀ * ‖u‖ ≤ (δ / D_norm) * (‖p₁ - p₀‖ + ‖p₂ - p₀‖) :=
            le_trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg u))
              (mul_le_mul_of_nonneg_left hu_le (le_of_lt (div_pos hδ_pos hD_pos)))
          have h3 : (δ / D_norm) * (‖p₁ - p₀‖ + ‖p₂ - p₀‖) < δ := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ hD_pos]
            dsimp [D_norm]
            have : 0 < δ * (‖p₁ - p₀‖ + ‖p₂ - p₀‖ + 2) :=
              mul_pos hδ_pos (by linarith [norm_nonneg (p₁ - p₀), norm_nonneg (p₂ - p₀)])
            linarith
          linarith
        have hb_p : z_star + ε₀ • u ∈ Metric.ball z_star δ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
              norm_smul, Real.norm_eq_abs, abs_of_pos hε₀_pos]
          exact hεu_lt
        have hb_m : z_star - ε₀ • u ∈ Metric.ball z_star δ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : (z_star - ε₀ • u) - z_star = -(ε₀ • u) := by abel
          rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hε₀_pos]
          exact hεu_lt
        obtain ⟨hnp, hwp⟩ := hHalfPlane _ hb_p ⟨(p₀, p₁, p₂), hτ₁, h_plus⟩
        obtain ⟨_, hwm⟩ := hHalfPlane _ hb_m ⟨(p₀, p₁, p₂), hτ₁, h_minus⟩
        rw [add_sub_cancel_left, inner_smul_right] at hnp hwp
        have hsub : (z_star - ε₀ • u) - z_star = (-ε₀) • u := by ext i; simp
        rw [hsub, inner_smul_right] at hwm
        refine ⟨(mul_eq_zero.mp hnp).resolve_left (ne_of_gt hε₀_pos), ?_⟩
        have h1 : 0 ≤ inner ℝ w u := nonneg_of_mul_nonneg_right hwp hε₀_pos
        have h2 : inner ℝ w u ≤ 0 := by
          have hnn : 0 ≤ ε₀ * (-inner ℝ w u) := by linarith
          have := nonneg_of_mul_nonneg_right hnn hε₀_pos
          linarith
        linarith

      obtain ⟨hn1, hw1⟩ := hDirPerp (p₁ - p₀) (le_add_of_nonneg_right (norm_nonneg _))
        ((hBaryIff p₀ p₁ p₂ _).mpr ⟨α₀ - ε₀, α₁ + ε₀, α₂, by linarith, by linarith, hα₂,
          by linarith, by rw [hz_bary]; ext i; simp; ring⟩)
        ((hBaryIff p₀ p₁ p₂ _).mpr ⟨α₀ + ε₀, α₁ - ε₀, α₂, by linarith, by linarith, hα₂,
          by linarith, by rw [hz_bary]; ext i; simp; ring⟩)
      obtain ⟨hn2, hw2⟩ := hDirPerp (p₂ - p₀) (le_add_of_nonneg_left (norm_nonneg _))
        ((hBaryIff p₀ p₁ p₂ _).mpr ⟨α₀ - ε₀, α₁, α₂ + ε₀, by linarith, hα₁, by linarith,
          by linarith, by rw [hz_bary]; ext i; simp; ring⟩)
        ((hBaryIff p₀ p₁ p₂ _).mpr ⟨α₀ + ε₀, α₁, α₂ - ε₀, by linarith, hα₁, by linarith,
          by linarith, by rw [hz_bary]; ext i; simp; ring⟩)
      have hex1 := hExpand (p₁ - p₀)
      rw [hn1, hw1, zero_div, zero_div, zero_smul, zero_smul, zero_add, zero_add] at hex1
      have hex2 := hExpand (p₂ - p₀)
      rw [hn2, hw2, zero_div, zero_div, zero_smul, zero_smul, zero_add, zero_add] at hex2
      apply hOri₂.2.2.1 (p₀, p₁, p₂) hτ₁
      dsimp only
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨p₀, d, fun q hq => ?_⟩
      rcases hq with hq | hq | hq <;> rw [hq]
      · exact ⟨0, by simp⟩
      · refine ⟨inner ℝ d (p₁ - p₀) / ‖d‖ ^ 2, ?_⟩
        calc p₁ = (p₁ - p₀) + p₀ := by abel
          _ = (inner ℝ d (p₁ - p₀) / ‖d‖ ^ 2) • d + p₀ := by rw [← hex1]
      · refine ⟨inner ℝ d (p₂ - p₀) / ‖d‖ ^ 2, ?_⟩
        calc p₂ = (p₂ - p₀) + p₀ := by abel
          _ = (inner ℝ d (p₂ - p₀) / ‖d‖ ^ 2) • d + p₀ := by rw [← hex2]

  
  have hStepTube : ∀ (c₁ : ℝ), 0 < c₁ →
      IsOrientedTriSurf2 domTris →
      annSurfCarrier domTris = sqTubeDom c₁ p r₀ →
      annBdryCarrier domTris =
        {x : R3 | |x 0| = c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} := by
    intro c₁ hc₁_pos hOri_dom hDom_eq
    let D₁ : Set R3 := sqTubeDom c₁ p r₀
    let B₁ : Set R3 := {x : R3 | |x 0| = c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀}
    change annSurfCarrier domTris = D₁ at hDom_eq
    have hTriSubDom : ∀ d ∈ domTris, annTriSet d ⊆ D₁ := by
      intro d hd y hy; rw [← hDom_eq]; exact ⟨d, hd, hy⟩
    have hVertInDom : ∀ d ∈ domTris, d.1 ∈ D₁ ∧ d.2.1 ∈ D₁ ∧ d.2.2 ∈ D₁ := by
      intro d hd
      exact ⟨hTriSubDom d hd (subset_convexHull ℝ ({d.1, d.2.1, d.2.2} : Set R3) (by simp)),
             hTriSubDom d hd (subset_convexHull ℝ ({d.1, d.2.1, d.2.2} : Set R3) (by simp)),
             hTriSubDom d hd (subset_convexHull ℝ ({d.1, d.2.1, d.2.2} : Set R3) (by simp))⟩

    have hCentroidWall : ∀ d ∈ domTris,
        ∃ (j k : Fin 3) (pj pk σ_j : ℝ),
          ((j = 1 ∧ k = 2 ∧ pj = p.1 ∧ pk = p.2) ∨
           (j = 2 ∧ k = 1 ∧ pj = p.2 ∧ pk = p.1)) ∧
          (σ_j = 1 ∨ σ_j = -1) ∧
          ∀ z ∈ annTriSet d, z j = pj + σ_j * r₀ := by
      intro d hd
      obtain ⟨hv0, hv1, hv2⟩ := hVertInDom d hd
      let g : R3 := (1 / 3 : ℝ) • d.1 + (1 / 3 : ℝ) • d.2.1 + (1 / 3 : ℝ) • d.2.2
      have hg_dom : g ∈ D₁ :=
        hTriSubDom d hd ((hBaryIff d.1 d.2.1 d.2.2 g).mpr
          ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩)
      have hWallFromCoord : ∀ (j k : Fin 3) (pj pk : ℝ),
          ((j = 1 ∧ k = 2 ∧ pj = p.1 ∧ pk = p.2) ∨
           (j = 2 ∧ k = 1 ∧ pj = p.2 ∧ pk = p.1)) →
          |g j - pj| = r₀ →
          |d.1 j - pj| ≤ r₀ → |d.2.1 j - pj| ≤ r₀ → |d.2.2 j - pj| ≤ r₀ →
          ∃ σ_j : ℝ, (σ_j = 1 ∨ σ_j = -1) ∧ ∀ z ∈ annTriSet d, z j = pj + σ_j * r₀ := by
        intro j k pj pk _ hgj hd1j hd2j hd3j
        have hσ_ex : ∃ σ_j : ℝ, (σ_j = 1 ∨ σ_j = -1) ∧ σ_j * (g j - pj) = r₀ := by
          by_cases hnn : 0 ≤ g j - pj
          · rw [abs_of_nonneg hnn] at hgj
            exact ⟨1, Or.inl rfl, by linarith⟩
          · rw [abs_of_neg (lt_of_not_ge hnn)] at hgj
            exact ⟨-1, Or.inr rfl, by linarith⟩
        rcases hσ_ex with ⟨σ_j, hσ_j, hg_eq⟩
        have hσ_sq : σ_j * σ_j = 1 := by rcases hσ_j with rfl | rfl <;> norm_num
        have hle_σ : ∀ a : ℝ, |a| ≤ r₀ → σ_j * a ≤ r₀ := by
          intro a ha
          rcases hσ_j with rfl | rfl
          · linarith [le_abs_self a]
          · linarith [neg_le_abs a]
        have h1_le : σ_j * (d.1 j - pj) ≤ r₀ := hle_σ _ hd1j
        have h2_le : σ_j * (d.2.1 j - pj) ≤ r₀ := hle_σ _ hd2j
        have h3_le : σ_j * (d.2.2 j - pj) ≤ r₀ := hle_σ _ hd3j
        have hg_expand : g j - pj =
            (1 / 3 : ℝ) * ((d.1 j - pj) + (d.2.1 j - pj) + (d.2.2 j - pj)) := by
          change (1 / 3 : ℝ) * d.1 j + (1 / 3 : ℝ) * d.2.1 j + (1 / 3 : ℝ) * d.2.2 j - pj = _
          ring
        rw [hg_expand] at hg_eq
        have hsum3 : σ_j * (d.1 j - pj) + σ_j * (d.2.1 j - pj) + σ_j * (d.2.2 j - pj) = 3 * r₀ := by
          linarith
        have hv1_eq : d.1 j = pj + σ_j * r₀ := by
          have h : σ_j * (d.1 j - pj) = r₀ := by linarith
          calc d.1 j = pj + (σ_j * σ_j) * (d.1 j - pj) := by rw [hσ_sq]; ring
            _ = pj + σ_j * (σ_j * (d.1 j - pj)) := by ring
            _ = pj + σ_j * r₀ := by rw [h]
        have hv2_eq : d.2.1 j = pj + σ_j * r₀ := by
          have h : σ_j * (d.2.1 j - pj) = r₀ := by linarith
          calc d.2.1 j = pj + (σ_j * σ_j) * (d.2.1 j - pj) := by rw [hσ_sq]; ring
            _ = pj + σ_j * (σ_j * (d.2.1 j - pj)) := by ring
            _ = pj + σ_j * r₀ := by rw [h]
        have hv3_eq : d.2.2 j = pj + σ_j * r₀ := by
          have h : σ_j * (d.2.2 j - pj) = r₀ := by linarith
          calc d.2.2 j = pj + (σ_j * σ_j) * (d.2.2 j - pj) := by rw [hσ_sq]; ring
            _ = pj + σ_j * (σ_j * (d.2.2 j - pj)) := by ring
            _ = pj + σ_j * r₀ := by rw [h]
        refine ⟨σ_j, hσ_j, fun z hz => ?_⟩
        rcases (hBaryIff d.1 d.2.1 d.2.2 z).mp hz with ⟨α₀, α₁, α₂, _, _, _, hsum, rfl⟩
        change α₀ * d.1 j + α₁ * d.2.1 j + α₂ * d.2.2 j = pj + σ_j * r₀
        rw [hv1_eq, hv2_eq, hv3_eq]
        calc α₀ * (pj + σ_j * r₀) + α₁ * (pj + σ_j * r₀) + α₂ * (pj + σ_j * r₀)
            = (α₀ + α₁ + α₂) * (pj + σ_j * r₀) := by ring
          _ = pj + σ_j * r₀ := by rw [hsum, one_mul]
      rcases max_choice (|g 1 - p.1|) (|g 2 - p.2|) with hmax1 | hmax2
      · have hg1 : |g 1 - p.1| = r₀ := hmax1.symm.trans hg_dom.2
        obtain ⟨σ_j, hσ_j, hz_eq⟩ := hWallFromCoord 1 2 p.1 p.2 (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hg1
          (le_trans (le_max_left _ _) (le_of_eq hv0.2))
          (le_trans (le_max_left _ _) (le_of_eq hv1.2))
          (le_trans (le_max_left _ _) (le_of_eq hv2.2))
        exact ⟨1, 2, p.1, p.2, σ_j, Or.inl ⟨rfl, rfl, rfl, rfl⟩, hσ_j, hz_eq⟩
      · have hg2 : |g 2 - p.2| = r₀ := hmax2.symm.trans hg_dom.2
        obtain ⟨σ_j, hσ_j, hz_eq⟩ := hWallFromCoord 2 1 p.2 p.1 (Or.inr ⟨rfl, rfl, rfl, rfl⟩) hg2
          (le_trans (le_max_right _ _) (le_of_eq hv0.2))
          (le_trans (le_max_right _ _) (le_of_eq hv1.2))
          (le_trans (le_max_right _ _) (le_of_eq hv2.2))
        exact ⟨2, 1, p.2, p.1, σ_j, Or.inr ⟨rfl, rfl, rfl, rfl⟩, hσ_j, hz_eq⟩

    have hColAlongOther : ∀ (j k : Fin 3), ((j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1)) →
        ∀ p₀ p₁ p₂ : R3,
          p₁ 0 = p₀ 0 → p₂ 0 = p₀ 0 → p₁ j = p₀ j → p₂ j = p₀ j →
          Collinear ℝ ({p₀, p₁, p₂} : Set R3) := by
      intro j k hjk p₀ p₁ p₂ h10 h20 h1j h2j
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      let ek : R3 := if j = 1 then BraidClosure.mkR3 0 0 1 else BraidClosure.mkR3 0 1 0
      refine ⟨p₀, ek, fun q hq => ?_⟩
      rcases hq with hq | hq | hq <;> rw [hq]
      · exact ⟨0, by simp⟩
      · refine ⟨p₁ k - p₀ k, ?_⟩
        ext m
        change p₁ m = (p₁ k - p₀ k) * ek m + p₀ m
        rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          fin_cases m <;> simp [ek, BraidClosure.mkR3, h10, h1j]
      · refine ⟨p₂ k - p₀ k, ?_⟩
        ext m
        change p₂ m = (p₂ k - p₀ k) * ek m + p₀ m
        rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          fin_cases m <;> simp [ek, BraidClosure.mkR3, h20, h2j]

    apply Set.Subset.antisymm
    · 
      rintro y ⟨⟨a, b⟩, hab_bdry, hy_seg⟩
      dsimp only at hy_seg
      obtain ⟨d₀, hd₀, c, δ, hδ_pos, hV₀, hNC₀, hIsol⟩ :=
        hBdryEdgeIsol domTris hOri_dom a b hab_bdry (1 / 2) (by norm_num) (by norm_num)
      have ha_dom : a ∈ D₁ :=
        hTriSubDom d₀ hd₀ (by
          unfold annTriSet; rw [hV₀]
          exact subset_convexHull ℝ ({a, b, c} : Set R3) (by simp))
      have hb_dom : b ∈ D₁ :=
        hTriSubDom d₀ hd₀ (by
          unfold annTriSet; rw [hV₀]
          exact subset_convexHull ℝ ({a, b, c} : Set R3) (by simp))
      rw [segment_eq_image] at hy_seg
      rcases hy_seg with ⟨θ_y, ⟨hθy0, hθy1⟩, rfl⟩
      have hy_dom : (1 - θ_y) • a + θ_y • b ∈ D₁ :=
        hTriSubDom d₀ hd₀ (by
          unfold annTriSet; rw [hV₀]
          exact (hBaryIff a b c _).mpr
            ⟨1 - θ_y, θ_y, 0, by linarith, hθy0, le_rfl, by ring, by simp⟩)
      set x' : R3 := (1 - (1 / 2 : ℝ)) • a + (1 / 2 : ℝ) • b
      have hx'_t₀ : x' ∈ annTriSet d₀ := by
        unfold annTriSet; rw [hV₀]
        exact (hBaryIff a b c x').mpr
          ⟨1 / 2, 1 / 2, 0, by norm_num, by norm_num, by norm_num, by norm_num,
           by dsimp [x']; norm_num⟩
      have hx'_dom : x' ∈ D₁ := hTriSubDom d₀ hd₀ hx'_t₀
      obtain ⟨j, k, pj, pk, σ_j, hjk, hσ_j, hWall₀⟩ := hCentroidWall d₀ hd₀
      have hσ_abs : ∀ r : ℝ, 0 ≤ r → |σ_j * r| = r := by
        intro r hr; rcases hσ_j with rfl | rfl <;> simp [abs_of_nonneg hr]

      have hx'0_eq : |x' 0| = c₁ := by
        rcases lt_or_eq_of_le hx'_dom.1 with hx'0_lt | hx'0_eq
        · exfalso
          have hx'_j : x' j = pj + σ_j * r₀ := hWall₀ x' hx'_t₀
          have hx'_k_le : |x' k - pk| ≤ r₀ := by
            rcases hjk with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
            · exact le_trans (le_max_right _ _) (le_of_eq hx'_dom.2)
            · exact le_trans (le_max_left _ _) (le_of_eq hx'_dom.2)
          rcases lt_or_eq_of_le hx'_k_le with hx'_k_lt | hx'_k_eq
          · 
            set n₀ : R3 := crossR3 (b - a) (c - a)
            set w₀ : R3 := crossR3 n₀ (b - a)
            have hn₀_pos : 0 < ‖n₀‖ ^ 2 := hCrossNe a b c hNC₀
            have hw₀_ba : inner ℝ w₀ (b - a) = 0 := by
              rw [hInnerApply]; change (b - a) 0 * (n₀ 1 * (b - a) 2 - n₀ 2 * (b - a) 1) +
                (b - a) 1 * (n₀ 2 * (b - a) 0 - n₀ 0 * (b - a) 2) +
                (b - a) 2 * (n₀ 0 * (b - a) 1 - n₀ 1 * (b - a) 0) = 0; ring
            have hw₀_ca : inner ℝ w₀ (c - a) = ‖n₀‖ ^ 2 := by
              rw [hInnerApply, hNormSq]
              have hn0 : n₀ 0 = (b - a) 1 * (c - a) 2 - (b - a) 2 * (c - a) 1 := rfl
              have hn1 : n₀ 1 = (b - a) 2 * (c - a) 0 - (b - a) 0 * (c - a) 2 := rfl
              have hn2 : n₀ 2 = (b - a) 0 * (c - a) 1 - (b - a) 1 * (c - a) 0 := rfl
              change (c - a) 0 * (n₀ 1 * (b - a) 2 - n₀ 2 * (b - a) 1) +
                (c - a) 1 * (n₀ 2 * (b - a) 0 - n₀ 0 * (b - a) 2) +
                (c - a) 2 * (n₀ 0 * (b - a) 1 - n₀ 1 * (b - a) 0) =
                n₀ 0 ^ 2 + n₀ 1 ^ 2 + n₀ 2 ^ 2
              rw [hn0, hn1, hn2]; ring
            have hw₀_pos : 0 < ‖w₀‖ ^ 2 := by
              by_contra hle
              have hsq : ‖w₀‖ ^ 2 ≤ 0 := le_of_not_gt hle
              have hw0_z : w₀ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
              rw [hw0_z, inner_zero_left] at hw₀_ca
              linarith
            have ha_j : a j = pj + σ_j * r₀ :=
              hWall₀ a (by
                unfold annTriSet; rw [hV₀]
                exact subset_convexHull ℝ ({a, b, c} : Set R3) (by simp))
            have hb_j : b j = pj + σ_j * r₀ :=
              hWall₀ b (by
                unfold annTriSet; rw [hV₀]
                exact subset_convexHull ℝ ({a, b, c} : Set R3) (by simp))
            have hc_j : c j = pj + σ_j * r₀ :=
              hWall₀ c (by
                unfold annTriSet; rw [hV₀]
                exact subset_convexHull ℝ ({a, b, c} : Set R3) (by simp))
            have hw₀_j : w₀ j = 0 := by
              rcases hjk with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
              · change ((b - a) 0 * (c - a) 1 - (b - a) 1 * (c - a) 0) * (b - a) 0 -
                  ((b - a) 1 * (c - a) 2 - (b - a) 2 * (c - a) 1) * (b - a) 2 = 0
                have hba1 : (b - a) 1 = 0 := by change b 1 - a 1 = 0; linarith
                have hca1 : (c - a) 1 = 0 := by change c 1 - a 1 = 0; linarith
                rw [hba1, hca1]; ring
              · change ((b - a) 1 * (c - a) 2 - (b - a) 2 * (c - a) 1) * (b - a) 1 -
                  ((b - a) 2 * (c - a) 0 - (b - a) 0 * (c - a) 2) * (b - a) 0 = 0
                have hba2 : (b - a) 2 = 0 := by change b 2 - a 2 = 0; linarith
                have hca2 : (c - a) 2 = 0 := by change c 2 - a 2 = 0; linarith
                rw [hba2, hca2]; ring
            let ε_w : ℝ := (1 / 2 : ℝ) * min (δ / (‖w₀‖ + 1))
              (min ((c₁ - |x' 0|) / (|w₀ 0| + 1)) ((r₀ - |x' k - pk|) / (|w₀ k| + 1)))
            have hεw_pos : 0 < ε_w := by
              refine mul_pos (by norm_num) (lt_min ?_ (lt_min ?_ ?_))
              · exact div_pos hδ_pos (by linarith [norm_nonneg w₀])
              · exact div_pos (by linarith) (by positivity)
              · exact div_pos (by linarith) (by positivity)
            let z_out : R3 := x' - ε_w • w₀
            have hz_ball : z_out ∈ Metric.ball x' δ := by
              rw [Metric.mem_ball, dist_eq_norm]
              have hsub : z_out - x' = -(ε_w • w₀) := by dsimp [z_out]; abel
              rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hεw_pos]
              have h1 : ε_w ≤ (1 / 2 : ℝ) * (δ / (‖w₀‖ + 1)) :=
                mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
              have hden : 0 < ‖w₀‖ + 1 := by linarith [norm_nonneg w₀]
              have h2 : ε_w * (‖w₀‖ + 1) ≤ (1 / 2 : ℝ) * δ := by
                calc ε_w * (‖w₀‖ + 1)
                    ≤ ((1 / 2 : ℝ) * (δ / (‖w₀‖ + 1))) * (‖w₀‖ + 1) :=
                      mul_le_mul_of_nonneg_right h1 (le_of_lt hden)
                  _ = (1 / 2 : ℝ) * δ := by
                      rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hden)]
              have h3 : ε_w * ‖w₀‖ ≤ ε_w * (‖w₀‖ + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hεw_pos)
              linarith
            have hz_0 : |z_out 0| ≤ c₁ := by
              have htri : |z_out 0| ≤ |x' 0| + ε_w * |w₀ 0| := by
                calc |z_out 0| = |x' 0 + (-(ε_w * w₀ 0))| := by
                      change |x' 0 - ε_w * w₀ 0| = _; ring_nf
                  _ ≤ |x' 0| + |-(ε_w * w₀ 0)| := abs_add_le _ _
                  _ = |x' 0| + ε_w * |w₀ 0| := by
                      rw [abs_neg, abs_mul, abs_of_pos hεw_pos]
              have h1 : ε_w ≤ (1 / 2 : ℝ) * ((c₁ - |x' 0|) / (|w₀ 0| + 1)) :=
                mul_le_mul_of_nonneg_left
                  (le_trans (min_le_right _ _) (min_le_left _ _)) (by norm_num)
              have hden : 0 < |w₀ 0| + 1 := by positivity
              have h2 : ε_w * (|w₀ 0| + 1) ≤ (1 / 2 : ℝ) * (c₁ - |x' 0|) := by
                calc ε_w * (|w₀ 0| + 1)
                    ≤ ((1 / 2 : ℝ) * ((c₁ - |x' 0|) / (|w₀ 0| + 1))) * (|w₀ 0| + 1) :=
                      mul_le_mul_of_nonneg_right h1 (le_of_lt hden)
                  _ = (1 / 2 : ℝ) * (c₁ - |x' 0|) := by
                      rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hden)]
              have h3 : ε_w * |w₀ 0| ≤ ε_w * (|w₀ 0| + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hεw_pos)
              linarith
            have hz_j : |z_out j - pj| = r₀ := by
              have hzj : z_out j = pj + σ_j * r₀ := by
                change x' j - ε_w * w₀ j = pj + σ_j * r₀
                rw [hx'_j, hw₀_j]; ring
              rw [hzj, add_sub_cancel_left, hσ_abs r₀ (le_of_lt hr₀_pos)]
            have hz_k : |z_out k - pk| ≤ r₀ := by
              have htri : |z_out k - pk| ≤ |x' k - pk| + ε_w * |w₀ k| := by
                calc |z_out k - pk| = |(x' k - pk) + (-(ε_w * w₀ k))| := by
                      change |(x' k - ε_w * w₀ k) - pk| = _; ring_nf
                  _ ≤ |x' k - pk| + |-(ε_w * w₀ k)| := abs_add_le _ _
                  _ = |x' k - pk| + ε_w * |w₀ k| := by
                      rw [abs_neg, abs_mul, abs_of_pos hεw_pos]
              have h1 : ε_w ≤ (1 / 2 : ℝ) * ((r₀ - |x' k - pk|) / (|w₀ k| + 1)) :=
                mul_le_mul_of_nonneg_left
                  (le_trans (min_le_right _ _) (min_le_right _ _)) (by norm_num)
              have hden : 0 < |w₀ k| + 1 := by positivity
              have h2 : ε_w * (|w₀ k| + 1) ≤ (1 / 2 : ℝ) * (r₀ - |x' k - pk|) := by
                calc ε_w * (|w₀ k| + 1)
                    ≤ ((1 / 2 : ℝ) * ((r₀ - |x' k - pk|) / (|w₀ k| + 1))) * (|w₀ k| + 1) :=
                      mul_le_mul_of_nonneg_right h1 (le_of_lt hden)
                  _ = (1 / 2 : ℝ) * (r₀ - |x' k - pk|) := by
                      rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hden)]
              have h3 : ε_w * |w₀ k| ≤ ε_w * (|w₀ k| + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hεw_pos)
              linarith
            have hz_dom : z_out ∈ D₁ := by
              refine ⟨hz_0, ?_⟩
              rcases hjk with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
              · rw [hz_j]; exact max_eq_left hz_k
              · rw [hz_j]; exact max_eq_right hz_k
            have hz_in_d₀ : z_out ∈ annTriSet d₀ :=
              hIsol z_out hz_ball (hDom_eq.symm ▸ hz_dom)
            unfold annTriSet at hz_in_d₀
            rw [hV₀, hBaryIff] at hz_in_d₀
            rcases hz_in_d₀ with ⟨α₀, α₁, α₂, _, _, hα₂, hsum, hz_bary⟩
            have hnn_in : 0 ≤ inner ℝ w₀ (z_out - x') := by
              have hdiff : z_out - x' = (α₁ - (1 / 2 : ℝ)) • (b - a) + α₂ • (c - a) := by
                rw [hz_bary]; dsimp [x']
                have hα₀ : α₀ = 1 - α₁ - α₂ := by linarith
                rw [hα₀]; ext i; simp; ring
              rw [hdiff, inner_add_right, inner_smul_right, inner_smul_right,
                  hw₀_ba, hw₀_ca, mul_zero, zero_add]
              exact mul_nonneg hα₂ (le_of_lt hn₀_pos)
            have hneg_in : inner ℝ w₀ (z_out - x') = -ε_w * ‖w₀‖ ^ 2 := by
              have hsub : z_out - x' = (-ε_w) • w₀ := by dsimp [z_out]; ext i; simp
              rw [hsub, inner_smul_right, real_inner_self_eq_norm_sq]
            have hpos_prod : 0 < ε_w * ‖w₀‖ ^ 2 := mul_pos hεw_pos hw₀_pos
            linarith
          · 
            let ej : R3 := if j = 1 then BraidClosure.mkR3 0 1 0 else BraidClosure.mkR3 0 0 1
            have hej_norm : ‖ej‖ ≤ 1 := by
              have hsq : ‖ej‖ ^ 2 = 1 := by
                rw [hNormSq ej]
                rcases hjk with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;> simp [ej, BraidClosure.mkR3]
              have hle_sq : ‖ej‖ ^ 2 ≤ 1 ^ 2 := by linarith
              simpa [abs_of_nonneg (norm_nonneg ej)] using sq_le_sq.mp hle_sq
            let ε_p : ℝ := (1 / 2 : ℝ) * min δ r₀
            have hεp_pos : 0 < ε_p := mul_pos (by norm_num) (lt_min hδ_pos hr₀_pos)
            have hεp_lt_δ : ε_p < δ := by
              have : min δ r₀ ≤ δ := min_le_left _ _
              dsimp [ε_p]; linarith
            have hεp_le_r : ε_p ≤ r₀ / 2 := by
              have : min δ r₀ ≤ r₀ := min_le_right _ _
              dsimp [ε_p]; linarith
            let z_perp : R3 := x' - (ε_p * σ_j) • ej
            have hz_ball : z_perp ∈ Metric.ball x' δ := by
              rw [Metric.mem_ball, dist_eq_norm]
              have hsub : z_perp - x' = -((ε_p * σ_j) • ej) := by dsimp [z_perp]; abel
              rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_mul,
                  abs_of_pos hεp_pos]
              have hσ1 : |σ_j| = 1 := by rcases hσ_j with rfl | rfl <;> norm_num
              rw [hσ1, mul_one]
              have : ε_p * ‖ej‖ ≤ ε_p * 1 :=
                mul_le_mul_of_nonneg_left hej_norm (le_of_lt hεp_pos)
              linarith
            have hz_0 : |z_perp 0| ≤ c₁ := by
              have h0 : z_perp 0 = x' 0 := by
                rcases hjk with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;> simp [z_perp, ej, BraidClosure.mkR3]
              rw [h0]; exact le_of_lt hx'0_lt
            have hz_k : |z_perp k - pk| = r₀ := by
              have hk : z_perp k = x' k := by
                rcases hjk with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;> simp [z_perp, ej, BraidClosure.mkR3]
              rw [hk]; exact hx'_k_eq
            have hz_j_val : z_perp j = pj + σ_j * (r₀ - ε_p) := by
              have hej_j : ej j = 1 := by
                rcases hjk with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;> simp [ej, BraidClosure.mkR3]
              change x' j - (ε_p * σ_j) * ej j = pj + σ_j * (r₀ - ε_p)
              rw [hx'_j, hej_j]; ring
            have hz_j_le : |z_perp j - pj| ≤ r₀ := by
              rw [hz_j_val, add_sub_cancel_left, hσ_abs (r₀ - ε_p) (by linarith)]
              linarith
            have hz_dom : z_perp ∈ D₁ := by
              refine ⟨hz_0, ?_⟩
              rcases hjk with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
              · rw [hz_k]; exact max_eq_right hz_j_le
              · rw [hz_k]; exact max_eq_left hz_j_le
            have hz_in_d₀ : z_perp ∈ annTriSet d₀ :=
              hIsol z_perp hz_ball (hDom_eq.symm ▸ hz_dom)
            have hz_wall := hWall₀ z_perp hz_in_d₀
            rw [hz_j_val] at hz_wall
            rcases hσ_j with rfl | rfl <;> linarith
        · exact hx'0_eq

      have ha0_bds := abs_le.mp ha_dom.1
      have hb0_bds := abs_le.mp hb_dom.1
      have hx'0_val : x' 0 = (1 / 2 : ℝ) * a 0 + (1 / 2 : ℝ) * b 0 := by
        dsimp [x']; change (1 - 1 / 2) * a 0 + 1 / 2 * b 0 = _; ring
      rw [hx'0_val] at hx'0_eq
      refine ⟨?_, hy_dom.2⟩
      by_cases hsum_nn : 0 ≤ (1 / 2 : ℝ) * a 0 + (1 / 2 : ℝ) * b 0
      · rw [abs_of_nonneg hsum_nn] at hx'0_eq
        have ha0 : a 0 = c₁ := by linarith
        have hb0 : b 0 = c₁ := by linarith
        have hy0 : ((1 - θ_y) • a + θ_y • b) 0 = c₁ := by
          change (1 - θ_y) * a 0 + θ_y * b 0 = c₁; rw [ha0, hb0]; ring
        rw [hy0, abs_of_pos hc₁_pos]
      · rw [abs_of_neg (lt_of_not_ge hsum_nn)] at hx'0_eq
        have ha0 : a 0 = -c₁ := by linarith
        have hb0 : b 0 = -c₁ := by linarith
        have hy0 : ((1 - θ_y) • a + θ_y • b) 0 = -c₁ := by
          change (1 - θ_y) * a 0 + θ_y * b 0 = -c₁; rw [ha0, hb0]; ring
        rw [hy0, abs_neg, abs_of_pos hc₁_pos]

    · 
      intro y₀ hy₀_B1
      by_contra hy₀_not
      obtain ⟨ρ, hρ_pos, hBall_ρ⟩ :=
        Metric.isOpen_iff.mp (isOpen_compl_iff.mpr (hClosedBdry domTris)) y₀ hy₀_not
      have hex_σ₀ : ∃ σ₀ : ℝ, (σ₀ = 1 ∨ σ₀ = -1) ∧ y₀ 0 = σ₀ * c₁ := by
        have habs : |y₀ 0| = c₁ := hy₀_B1.1
        by_cases hnn : 0 ≤ y₀ 0
        · rw [abs_of_nonneg hnn] at habs
          exact ⟨1, Or.inl rfl, by linarith⟩
        · rw [abs_of_neg (lt_of_not_ge hnn)] at habs
          exact ⟨-1, Or.inr rfl, by linarith⟩
      rcases hex_σ₀ with ⟨σ₀, hσ₀_cases, hy₀_0⟩
      have hσ₀_sq : σ₀ * σ₀ = 1 := by rcases hσ₀_cases with rfl | rfl <;> norm_num
      have hex_wall₀ : ∃ (j k : Fin 3) (pj pk σ_j : ℝ),
          ((j = 1 ∧ k = 2 ∧ pj = p.1 ∧ pk = p.2) ∨
           (j = 2 ∧ k = 1 ∧ pj = p.2 ∧ pk = p.1)) ∧
          (σ_j = 1 ∨ σ_j = -1) ∧
          y₀ j = pj + σ_j * r₀ ∧ |y₀ k - pk| ≤ r₀ := by
        rcases max_choice (|y₀ 1 - p.1|) (|y₀ 2 - p.2|) with hm1 | hm2
        · have hy1 : |y₀ 1 - p.1| = r₀ := hm1.symm.trans hy₀_B1.2
          have hy2 : |y₀ 2 - p.2| ≤ r₀ := le_trans (le_max_right _ _) (le_of_eq hy₀_B1.2)
          by_cases hnn : 0 ≤ y₀ 1 - p.1
          · rw [abs_of_nonneg hnn] at hy1
            exact ⟨1, 2, p.1, p.2, 1, Or.inl ⟨rfl, rfl, rfl, rfl⟩, Or.inl rfl, by linarith, hy2⟩
          · rw [abs_of_neg (lt_of_not_ge hnn)] at hy1
            exact ⟨1, 2, p.1, p.2, -1, Or.inl ⟨rfl, rfl, rfl, rfl⟩, Or.inr rfl, by linarith, hy2⟩
        · have hy2 : |y₀ 2 - p.2| = r₀ := hm2.symm.trans hy₀_B1.2
          have hy1 : |y₀ 1 - p.1| ≤ r₀ := le_trans (le_max_left _ _) (le_of_eq hy₀_B1.2)
          by_cases hnn : 0 ≤ y₀ 2 - p.2
          · rw [abs_of_nonneg hnn] at hy2
            exact ⟨2, 1, p.2, p.1, 1, Or.inr ⟨rfl, rfl, rfl, rfl⟩, Or.inl rfl, by linarith, hy1⟩
          · rw [abs_of_neg (lt_of_not_ge hnn)] at hy2
            exact ⟨2, 1, p.2, p.1, -1, Or.inr ⟨rfl, rfl, rfl, rfl⟩, Or.inr rfl, by linarith, hy1⟩
      rcases hex_wall₀ with ⟨j, k, pj, pk, σ_j, hjk, hσ_j, hy₀_j, hy₀_k_le⟩
      have hjk_pair : (j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1) := by
        rcases hjk with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
      let base : R3 :=
        if j = 1 then BraidClosure.mkR3 (σ₀ * c₁) (p.1 + σ_j * r₀) p.2
        else BraidClosure.mkR3 (σ₀ * c₁) p.1 (p.2 + σ_j * r₀)
      let ek : R3 := if j = 1 then BraidClosure.mkR3 0 0 1 else BraidClosure.mkR3 0 1 0
      have hek_ne : ek ≠ 0 := by
        intro h0
        have hk1 : ek k = 1 := by
          rcases hjk with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;> simp [ek, BraidClosure.mkR3]
        have hk0 : ek k = 0 := congrArg (fun x : R3 => x k) h0
        linarith
      have hek_norm : ‖ek‖ ≤ 1 := by
        have hsq : ‖ek‖ ^ 2 = 1 := by
          rw [hNormSq ek]
          rcases hjk with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;> simp [ek, BraidClosure.mkR3]
        have hle_sq : ‖ek‖ ^ 2 ≤ 1 ^ 2 := by linarith
        simpa [abs_of_nonneg (norm_nonneg ek)] using sq_le_sq.mp hle_sq
      let t₀ : ℝ := y₀ k - pk
      have ht₀_bds := abs_le.mp hy₀_k_le
      have hbase_t₀ : base + t₀ • ek = y₀ := by
        ext m
        change base m + t₀ * ek m = y₀ m
        rcases hjk with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
          fin_cases m <;> dsimp [base, ek, BraidClosure.mkR3, t₀]
        · simp [hy₀_0]
        · simp [hy₀_j]
        · ring
        · simp [hy₀_0]
        · ring
        · simp [hy₀_j]
      let t_lo : ℝ := max (-r₀) (t₀ - ρ / 2)
      let t_hi : ℝ := min r₀ (t₀ + ρ / 2)
      have ht_lt : t_lo < t_hi :=
        max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
      obtain ⟨t_star, hts_lo, hts_hi, hz_not_verts⟩ :=
        hAvoidListOnLine base ek hek_ne t_lo t_hi ht_lt
          (domTris.flatMap fun d => [d.1, d.2.1, d.2.2])
      set z_star : R3 := base + t_star • ek
      have hts_abs : |t_star| < r₀ := abs_lt.mpr
        ⟨lt_of_le_of_lt (le_max_left _ _) hts_lo, lt_of_lt_of_le hts_hi (min_le_left _ _)⟩
      have hz_not_bdry : z_star ∉ annBdryCarrier domTris := by
        apply hBall_ρ
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : z_star - y₀ = (t_star - t₀) • ek := by
          rw [← hbase_t₀]; dsimp [z_star]; ext m; simp; ring
        rw [hsub, norm_smul, Real.norm_eq_abs]
        have habs_lt : |t_star - t₀| < ρ / 2 := abs_lt.mpr
          ⟨by linarith [le_max_right (-r₀) (t₀ - ρ / 2)],
           by linarith [min_le_right r₀ (t₀ + ρ / 2)]⟩
        have hprod_le : |t_star - t₀| * ‖ek‖ ≤ |t_star - t₀| * 1 :=
          mul_le_mul_of_nonneg_left hek_norm (abs_nonneg _)
        linarith
      have hz_not_V : ∀ d ∈ domTris, z_star ∉ ({d.1, d.2.1, d.2.2} : Set R3) := by
        intro d hd hmem
        apply hz_not_verts
        refine List.mem_flatMap.mpr ⟨d, hd, ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with h | h | h <;> simp [h]
      have hz_0 : z_star 0 = σ₀ * c₁ := by
        rcases hjk with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;> simp [z_star, base, ek, BraidClosure.mkR3]
      have hz_j : z_star j = pj + σ_j * r₀ := by
        rcases hjk with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp [z_star, base, ek, BraidClosure.mkR3]
      have hz_k : z_star k = pk + t_star := by
        dsimp [z_star]
        rcases hjk with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
          (simp [base, ek, BraidClosure.mkR3])
      have hz_dom : z_star ∈ D₁ := by
        have h0_le : |z_star 0| ≤ c₁ := by
          rw [hz_0, abs_mul]
          have hσ0_abs : |σ₀| = 1 := by rcases hσ₀_cases with rfl | rfl <;> norm_num
          rw [hσ0_abs, one_mul, abs_of_pos hc₁_pos]
        have hj_eq : |z_star j - pj| = r₀ := by
          rw [hz_j, add_sub_cancel_left, abs_mul]
          have hσj_abs : |σ_j| = 1 := by rcases hσ_j with rfl | rfl <;> norm_num
          rw [hσj_abs, one_mul, abs_of_pos hr₀_pos]
        have hk_le : |z_star k - pk| ≤ r₀ := by
          rw [hz_k, add_sub_cancel_left]; exact le_of_lt hts_abs
        refine ⟨h0_le, ?_⟩
        rcases hjk with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · rw [hj_eq]; exact max_eq_left hk_le
        · rw [hj_eq]; exact max_eq_right hk_le

      have hz_same_wall : ∀ d ∈ domTris, z_star ∈ annTriSet d →
          ∀ z ∈ annTriSet d, z j = pj + σ_j * r₀ := by
        intro d hd hzd
        obtain ⟨j', k', pj', pk', σ', hjk', hσ', hWall'⟩ := hCentroidWall d hd
        have hzd' : z_star j' = pj' + σ' * r₀ := hWall' z_star hzd
        have hσ'_abs : |σ' * r₀| = r₀ := by
          rw [abs_mul]
          have : |σ'| = 1 := by rcases hσ' with rfl | rfl <;> norm_num
          rw [this, one_mul, abs_of_pos hr₀_pos]
        rcases hjk with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
          rcases hjk' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · have hσ_eq : σ' = σ_j := by
            rw [hz_j] at hzd'
            exact mul_right_cancel₀ (ne_of_gt hr₀_pos) (by linarith)
          rw [hσ_eq] at hWall'; exact hWall'
        · exfalso
          have hk_r0 : |z_star 2 - p.2| = r₀ := by
            rw [hzd', add_sub_cancel_left, hσ'_abs]
          rw [hz_k, add_sub_cancel_left] at hk_r0
          linarith [hts_abs]
        · exfalso
          have hk_r0 : |z_star 1 - p.1| = r₀ := by
            rw [hzd', add_sub_cancel_left, hσ'_abs]
          rw [hz_k, add_sub_cancel_left] at hk_r0
          linarith [hts_abs]
        · have hσ_eq : σ' = σ_j := by
            rw [hz_j] at hzd'
            exact mul_right_cancel₀ (ne_of_gt hr₀_pos) (by linarith)
          rw [hσ_eq] at hWall'; exact hWall'

      have hσ₀_le_c1 : ∀ x ∈ D₁, σ₀ * x 0 ≤ c₁ := by
        intro x hx
        rcases hσ₀_cases with rfl | rfl
        · linarith [le_abs_self (x 0), hx.1]
        · linarith [neg_le_abs (x 0), hx.1]

      have hz_in_surf : z_star ∈ annSurfCarrier domTris := hDom_eq.symm ▸ hz_dom
      rcases hz_in_surf with ⟨d₁, hd₁, hz_d₁⟩
      have hWall_d₁ := hz_same_wall d₁ hd₁ hz_d₁

      by_cases hEdges : z_star ∈ surfTriEdges d₁
      · 
        have hex_edge : ∃ u₀ u₁ q₁ : R3,
            (u₀, u₁) ∈ [(d₁.1, d₁.2.1), (d₁.2.1, d₁.2.2), (d₁.2.2, d₁.1)] ∧
            ({d₁.1, d₁.2.1, d₁.2.2} : Set R3) = {u₀, u₁, q₁} ∧
            z_star ∈ segment ℝ u₀ u₁ := by
          rcases hEdges with (hseg | hseg) | hseg
          · exact ⟨d₁.1, d₁.2.1, d₁.2.2, by simp, rfl, hseg⟩
          · refine ⟨d₁.2.1, d₁.2.2, d₁.1, by simp, ?_, hseg⟩; ext q; simp; tauto
          · refine ⟨d₁.2.2, d₁.1, d₁.2.1, by simp, ?_, hseg⟩; ext q; simp; tauto
        rcases hex_edge with ⟨u₀, u₁, q₁, he₁, hV₁, hz_seg⟩
        rw [segment_eq_image] at hz_seg
        rcases hz_seg with ⟨lam, ⟨hlam0, hlam1⟩, hlam_eq⟩
        dsimp only at hlam_eq
        have hlam_pos : 0 < lam := by
          rcases eq_or_lt_of_le hlam0 with rfl | hpos
          · exfalso; simp only [sub_zero, one_smul, zero_smul, add_zero] at hlam_eq
            exact hz_not_V d₁ hd₁ (hV₁ ▸ (by simp [← hlam_eq]))
          · exact hpos
        have hlam_lt1 : lam < 1 := by
          rcases lt_or_eq_of_le hlam1 with hlt | rfl
          · exact hlt
          · exfalso; simp only [sub_self, zero_smul, one_smul, zero_add] at hlam_eq
            exact hz_not_V d₁ hd₁ (hV₁ ▸ (by simp [← hlam_eq]))
        have hu01_dir : (u₀, u₁) ∈ annDirEdges domTris := List.mem_flatMap.mpr ⟨d₁, hd₁, he₁⟩
        have hu10_dir : (u₁, u₀) ∈ annDirEdges domTris := by
          by_contra hnot_rev
          apply hz_not_bdry
          refine ⟨(u₀, u₁), List.mem_filter.mpr ⟨hu01_dir, ?_⟩, ?_⟩
          · exact (@decide_eq_true_eq ((u₁, u₀) ∉ annDirEdges domTris)
              (Classical.propDecidable _)).mpr hnot_rev
          · rw [segment_eq_image]
            exact ⟨lam, ⟨le_of_lt hlam_pos, le_of_lt hlam_lt1⟩, hlam_eq⟩
        rcases List.mem_flatMap.mp hu10_dir with ⟨d₂, hd₂, he₂⟩
        have hex_q₂ : ∃ q₂ : R3, ({d₂.1, d₂.2.1, d₂.2.2} : Set R3) = {u₀, u₁, q₂} := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he₂
          rcases he₂ with h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          · refine ⟨d₂.2.2, ?_⟩; ext q; simp; tauto
          · refine ⟨d₂.1, ?_⟩; ext q; simp; tauto
          · refine ⟨d₂.2.1, ?_⟩; ext q; simp; tauto
        rcases hex_q₂ with ⟨q₂, hV₂⟩
        have hInter_seg : annTriSet d₁ ∩ annTriSet d₂ = segment ℝ u₀ u₁ :=
          hSharedEdgeInter domTris hOri_dom d₁ hd₁ d₂ hd₂ u₀ u₁ q₁ q₂ he₁ hV₁ he₂ hV₂
        have hz_d₂ : z_star ∈ annTriSet d₂ := by
          unfold annTriSet; rw [hV₂]
          exact (hBaryIff u₀ u₁ q₂ _).mpr
            ⟨1 - lam, lam, 0, by linarith, le_of_lt hlam_pos, le_rfl, by ring,
             by rw [← hlam_eq]; simp⟩
        have hWall_d₂ := hz_same_wall d₂ hd₂ hz_d₂
        have hu₀_t1 : u₀ ∈ annTriSet d₁ := by
          unfold annTriSet; rw [hV₁]
          exact subset_convexHull ℝ ({u₀, u₁, q₁} : Set R3) (by simp)
        have hu₁_t1 : u₁ ∈ annTriSet d₁ := by
          unfold annTriSet; rw [hV₁]
          exact subset_convexHull ℝ ({u₀, u₁, q₁} : Set R3) (by simp)
        have hq₁_t1 : q₁ ∈ annTriSet d₁ := by
          unfold annTriSet; rw [hV₁]
          exact subset_convexHull ℝ ({u₀, u₁, q₁} : Set R3) (by simp)
        have hq₂_t2 : q₂ ∈ annTriSet d₂ := by
          unfold annTriSet; rw [hV₂]
          exact subset_convexHull ℝ ({u₀, u₁, q₂} : Set R3) (by simp)
        have hu₀_j : u₀ j = pj + σ_j * r₀ := hWall_d₁ u₀ hu₀_t1
        have hu₁_j : u₁ j = pj + σ_j * r₀ := hWall_d₁ u₁ hu₁_t1
        have hq₁_j : q₁ j = pj + σ_j * r₀ := hWall_d₁ q₁ hq₁_t1
        have hq₂_j : q₂ j = pj + σ_j * r₀ := hWall_d₂ q₂ hq₂_t2
        have hu₀_c1 : σ₀ * u₀ 0 ≤ c₁ := hσ₀_le_c1 u₀ (hTriSubDom d₁ hd₁ hu₀_t1)
        have hu₁_c1 : σ₀ * u₁ 0 ≤ c₁ := hσ₀_le_c1 u₁ (hTriSubDom d₁ hd₁ hu₁_t1)
        have hz0_comb : (1 - lam) * (σ₀ * u₀ 0) + lam * (σ₀ * u₁ 0) = c₁ := by
          have h0 := congrArg (fun x : R3 => σ₀ * x 0) hlam_eq
          change σ₀ * ((1 - lam) * u₀ 0 + lam * u₁ 0) = σ₀ * z_star 0 at h0
          rw [hz_0] at h0
          calc (1 - lam) * (σ₀ * u₀ 0) + lam * (σ₀ * u₁ 0)
              = σ₀ * ((1 - lam) * u₀ 0 + lam * u₁ 0) := by ring
            _ = σ₀ * (σ₀ * c₁) := h0
            _ = (σ₀ * σ₀) * c₁ := by ring
            _ = c₁ := by rw [hσ₀_sq, one_mul]
        have hdef0 : 0 ≤ (1 - lam) * (c₁ - σ₀ * u₀ 0) :=
          mul_nonneg (by linarith) (by linarith)
        have hdef1 : 0 ≤ lam * (c₁ - σ₀ * u₁ 0) :=
          mul_nonneg (le_of_lt hlam_pos) (by linarith)
        have hsum_def : (1 - lam) * (c₁ - σ₀ * u₀ 0) + lam * (c₁ - σ₀ * u₁ 0) = 0 := by
          linarith
        have hu₀_0 : u₀ 0 = σ₀ * c₁ := by
          have hprod0 : (1 - lam) * (c₁ - σ₀ * u₀ 0) = 0 := by linarith
          have h : σ₀ * u₀ 0 = c₁ := by
            have := (mul_eq_zero.mp hprod0).resolve_left (by linarith)
            linarith
          calc u₀ 0 = (σ₀ * σ₀) * u₀ 0 := by rw [hσ₀_sq, one_mul]
            _ = σ₀ * (σ₀ * u₀ 0) := by ring
            _ = σ₀ * c₁ := by rw [h]
        have hu₁_0 : u₁ 0 = σ₀ * c₁ := by
          have hprod1 : lam * (c₁ - σ₀ * u₁ 0) = 0 := by linarith
          have h : σ₀ * u₁ 0 = c₁ := by
            have := (mul_eq_zero.mp hprod1).resolve_left (ne_of_gt hlam_pos)
            linarith
          calc u₁ 0 = (σ₀ * σ₀) * u₁ 0 := by rw [hσ₀_sq, one_mul]
            _ = σ₀ * (σ₀ * u₁ 0) := by ring
            _ = σ₀ * c₁ := by rw [h]
        have hNC₁ : ¬ Collinear ℝ ({u₀, u₁, q₁} : Set R3) := by
          have h := hOri_dom.2.2.1 d₁ hd₁; rwa [hV₁] at h
        have hNC₂ : ¬ Collinear ℝ ({u₀, u₁, q₂} : Set R3) := by
          have h := hOri_dom.2.2.1 d₂ hd₂; rwa [hV₂] at h
        obtain ⟨hu01_ne, _, _⟩ := hDistinctVerts (u₀, u₁, q₁) hNC₁
        dsimp only at hu01_ne
        have huk_ne : u₁ k - u₀ k ≠ 0 := by
          intro hsub
          apply hu01_ne; ext m
          rcases hjk with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;> fin_cases m <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
          · exact hu₀_0.trans hu₁_0.symm
          · exact hu₀_j.trans hu₁_j.symm
          · linarith
          · exact hu₀_0.trans hu₁_0.symm
          · linarith
          · exact hu₀_j.trans hu₁_j.symm
        let β₁ : ℝ := c₁ - σ₀ * q₁ 0
        let β₂ : ℝ := c₁ - σ₀ * q₂ 0
        have hβ₁_pos : 0 < β₁ := by
          have hle : σ₀ * q₁ 0 ≤ c₁ := hσ₀_le_c1 q₁ (hTriSubDom d₁ hd₁ hq₁_t1)
          rcases lt_or_eq_of_le hle with hlt | heq
          · dsimp [β₁]; linarith
          · exfalso
            have hq1_0 : q₁ 0 = σ₀ * c₁ := by
              calc q₁ 0 = (σ₀ * σ₀) * q₁ 0 := by rw [hσ₀_sq, one_mul]
                _ = σ₀ * (σ₀ * q₁ 0) := by ring
                _ = σ₀ * c₁ := by rw [heq]
            exact hNC₁ (hColAlongOther j k hjk_pair u₀ u₁ q₁
              (hu₁_0.trans hu₀_0.symm) (hq1_0.trans hu₀_0.symm)
              (hu₁_j.trans hu₀_j.symm) (hq₁_j.trans hu₀_j.symm))
        have hβ₂_pos : 0 < β₂ := by
          have hle : σ₀ * q₂ 0 ≤ c₁ := hσ₀_le_c1 q₂ (hTriSubDom d₂ hd₂ hq₂_t2)
          rcases lt_or_eq_of_le hle with hlt | heq
          · dsimp [β₂]; linarith
          · exfalso
            have hq2_0 : q₂ 0 = σ₀ * c₁ := by
              calc q₂ 0 = (σ₀ * σ₀) * q₂ 0 := by rw [hσ₀_sq, one_mul]
                _ = σ₀ * (σ₀ * q₂ 0) := by ring
                _ = σ₀ * c₁ := by rw [heq]
            exact hNC₂ (hColAlongOther j k hjk_pair u₀ u₁ q₂
              (hu₁_0.trans hu₀_0.symm) (hq2_0.trans hu₀_0.symm)
              (hu₁_j.trans hu₀_j.symm) (hq₂_j.trans hu₀_j.symm))
        let α₁ : ℝ := (q₁ k - u₀ k) / (u₁ k - u₀ k)
        let α₂ : ℝ := (q₂ k - u₀ k) / (u₁ k - u₀ k)
        let m_lam : ℝ := min lam (1 - lam)
        have hm_pos : 0 < m_lam := lt_min hlam_pos (by linarith)
        let s_in : ℝ := (1 / 2 : ℝ) * min (β₁ * m_lam / (|α₁| + 1)) (β₂ * m_lam / (|α₂| + 1))
        have hs_pos : 0 < s_in := by
          refine mul_pos (by norm_num) (lt_min ?_ ?_)
          · exact div_pos (mul_pos hβ₁_pos hm_pos) (by positivity)
          · exact div_pos (mul_pos hβ₂_pos hm_pos) (by positivity)
        let e₀ : R3 := BraidClosure.mkR3 1 0 0
        let z_in : R3 := z_star - (s_in * σ₀) • e₀

        have hInTri_in : ∀ (d : AnnTri3) (q : R3) (α β : ℝ),
            ({d.1, d.2.1, d.2.2} : Set R3) = {u₀, u₁, q} →
            q j = pj + σ_j * r₀ →
            0 < β → β = c₁ - σ₀ * q 0 →
            α = (q k - u₀ k) / (u₁ k - u₀ k) →
            s_in ≤ (1 / 2 : ℝ) * (β * m_lam / (|α| + 1)) →
            z_in ∈ annTriSet d := by
          intro d q α β hV hqj hβ hβ_def hα_def hs_le
          let c_w : ℝ := s_in / β
          let b_w : ℝ := lam - c_w * α
          let a_w : ℝ := 1 - b_w - c_w
          have hc_pos : 0 < c_w := div_pos hs_pos hβ
          have hden_a : 0 < |α| + 1 := by positivity
          have hc_bound : c_w * (|α| + 1) ≤ (1 / 2 : ℝ) * m_lam := by
            have hdiv_le : s_in / β ≤ (1 / 2 : ℝ) * m_lam / (|α| + 1) := by
              have h1 := div_le_div_of_nonneg_right hs_le (le_of_lt hβ)
              have h2 : (1 / 2 : ℝ) * (β * m_lam / (|α| + 1)) / β =
                  (1 / 2 : ℝ) * m_lam / (|α| + 1) := by
                have hβ_ne : β ≠ 0 := ne_of_gt hβ
                field_simp [hβ_ne]
              rwa [h2] at h1
            calc c_w * (|α| + 1)
                ≤ ((1 / 2 : ℝ) * m_lam / (|α| + 1)) * (|α| + 1) :=
                  mul_le_mul_of_nonneg_right hdiv_le (le_of_lt hden_a)
              _ = (1 / 2 : ℝ) * m_lam := div_mul_cancel₀ _ (ne_of_gt hden_a)
          have hca_le : c_w * α ≤ c_w * (|α| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [le_abs_self α]) (le_of_lt hc_pos)
          have hc1ma_le : c_w * (1 - α) ≤ c_w * (|α| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [neg_le_abs α]) (le_of_lt hc_pos)
          have hm_le1 : m_lam ≤ lam := min_le_left _ _
          have hm_le2 : m_lam ≤ 1 - lam := min_le_right _ _
          have hb_nn : 0 ≤ b_w := by dsimp [b_w]; linarith
          have ha_nn : 0 ≤ a_w := by
            have ha_eq : a_w = (1 - lam) - c_w * (1 - α) := by dsimp [a_w, b_w]; ring
            rw [ha_eq]; linarith
          unfold annTriSet; rw [hV]
          refine (hBaryIff u₀ u₁ q _).mpr ⟨a_w, b_w, c_w, ha_nn, hb_nn, le_of_lt hc_pos,
            by dsimp [a_w]; ring, ?_⟩
          have hcβ : c_w * β = s_in := div_mul_cancel₀ s_in (ne_of_gt hβ)
          have hq0_eq : q 0 = σ₀ * (c₁ - β) := by
            calc q 0 = (σ₀ * σ₀) * q 0 := by rw [hσ₀_sq, one_mul]
              _ = σ₀ * (c₁ - (c₁ - σ₀ * q 0)) := by ring
              _ = σ₀ * (c₁ - β) := by rw [← hβ_def]
          have hqk_eq : q k = u₀ k + α * (u₁ k - u₀ k) := by
            rw [hα_def, div_mul_cancel₀ _ huk_ne]; ring
          have hcoord0 : z_in 0 = a_w * u₀ 0 + b_w * u₁ 0 + c_w * q 0 := by
            change z_star 0 - (s_in * σ₀) * 1 = _
            rw [hz_0, hu₀_0, hu₁_0, hq0_eq]
            dsimp [a_w, b_w]
            calc σ₀ * c₁ - s_in * σ₀ * 1
                = σ₀ * (c₁ - c_w * β) := by rw [hcβ]; ring
              _ = (1 - (lam - c_w * α) - c_w) * (σ₀ * c₁) +
                    (lam - c_w * α) * (σ₀ * c₁) + c_w * (σ₀ * (c₁ - β)) := by ring
          have hcoordj : z_in j = a_w * u₀ j + b_w * u₁ j + c_w * q j := by
            have he0_j : e₀ j = 0 := by
              rcases hjk with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;> rfl
            change z_star j - (s_in * σ₀) * e₀ j = _
            rw [he0_j, hz_j, hu₀_j, hu₁_j, hqj]
            dsimp [a_w]; ring
          have hcoordk : z_in k = a_w * u₀ k + b_w * u₁ k + c_w * q k := by
            have he0_k : e₀ k = 0 := by
              rcases hjk with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;> rfl
            have hzk_lam : z_star k = (1 - lam) * u₀ k + lam * u₁ k := by
              simpa using (congrArg (fun x : R3 => x k) hlam_eq).symm
            change z_star k - (s_in * σ₀) * e₀ k = _
            rw [he0_k, hzk_lam, hqk_eq]
            dsimp [a_w, b_w]; ring
          ext m
          change z_in m = a_w * u₀ m + b_w * u₁ m + c_w * q m
          rcases hjk with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;> fin_cases m
          · exact hcoord0
          · exact hcoordj
          · exact hcoordk
          · exact hcoord0
          · exact hcoordk
          · exact hcoordj

        have hzin_1 : z_in ∈ annTriSet d₁ :=
          hInTri_in d₁ q₁ α₁ β₁ hV₁ hq₁_j hβ₁_pos rfl rfl
            (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
        have hzin_2 : z_in ∈ annTriSet d₂ :=
          hInTri_in d₂ q₂ α₂ β₂ hV₂ hq₂_j hβ₂_pos rfl rfl
            (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
        have hzin_seg : z_in ∈ segment ℝ u₀ u₁ := by
          rw [← hInter_seg]; exact ⟨hzin_1, hzin_2⟩
        rw [segment_eq_image] at hzin_seg
        rcases hzin_seg with ⟨t_s, _, hts_eq⟩
        dsimp only at hts_eq
        have h0_eq := congrArg (fun x : R3 => x 0) hts_eq
        change (1 - t_s) * u₀ 0 + t_s * u₁ 0 = z_star 0 - (s_in * σ₀) * 1 at h0_eq
        rw [hu₀_0, hu₁_0, hz_0] at h0_eq
        rcases hσ₀_cases with rfl | rfl <;> linarith

      · 
        rcases d₁ with ⟨p₀, p₁, p₂⟩
        obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum, hz_bary⟩ :=
          (hBaryIff p₀ p₁ p₂ z_star).mp hz_d₁
        obtain ⟨hα₀_pos, hα₁_pos, hα₂_pos⟩ :=
          hOpenBaryPos p₀ p₁ p₂ z_star hEdges α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum hz_bary
        obtain ⟨hp₀_dom, hp₁_dom, hp₂_dom⟩ := hVertInDom (p₀, p₁, p₂) hd₁
        have hp₀_c1 : σ₀ * p₀ 0 ≤ c₁ := hσ₀_le_c1 p₀ hp₀_dom
        have hp₁_c1 : σ₀ * p₁ 0 ≤ c₁ := hσ₀_le_c1 p₁ hp₁_dom
        have hp₂_c1 : σ₀ * p₂ 0 ≤ c₁ := hσ₀_le_c1 p₂ hp₂_dom
        have hz0_sum : α₀ * (σ₀ * p₀ 0) + α₁ * (σ₀ * p₁ 0) + α₂ * (σ₀ * p₂ 0) = c₁ := by
          have h0 := congrArg (fun x : R3 => σ₀ * x 0) hz_bary
          change σ₀ * z_star 0 = σ₀ * (α₀ * p₀ 0 + α₁ * p₁ 0 + α₂ * p₂ 0) at h0
          rw [hz_0] at h0
          calc α₀ * (σ₀ * p₀ 0) + α₁ * (σ₀ * p₁ 0) + α₂ * (σ₀ * p₂ 0)
              = σ₀ * (α₀ * p₀ 0 + α₁ * p₁ 0 + α₂ * p₂ 0) := by ring
            _ = σ₀ * (σ₀ * c₁) := h0.symm
            _ = (σ₀ * σ₀) * c₁ := by ring
            _ = c₁ := by rw [hσ₀_sq, one_mul]
        have hd0_nn : 0 ≤ α₀ * (c₁ - σ₀ * p₀ 0) := mul_nonneg hα₀ (by linarith)
        have hd1_nn : 0 ≤ α₁ * (c₁ - σ₀ * p₁ 0) := mul_nonneg hα₁ (by linarith)
        have hd2_nn : 0 ≤ α₂ * (c₁ - σ₀ * p₂ 0) := mul_nonneg hα₂ (by linarith)
        have hd_sum0 : α₀ * (c₁ - σ₀ * p₀ 0) + α₁ * (c₁ - σ₀ * p₁ 0) +
            α₂ * (c₁ - σ₀ * p₂ 0) = 0 := by
          calc α₀ * (c₁ - σ₀ * p₀ 0) + α₁ * (c₁ - σ₀ * p₁ 0) + α₂ * (c₁ - σ₀ * p₂ 0)
              = (α₀ + α₁ + α₂) * c₁ -
                  (α₀ * (σ₀ * p₀ 0) + α₁ * (σ₀ * p₁ 0) + α₂ * (σ₀ * p₂ 0)) := by ring
            _ = 1 * c₁ - c₁ := by rw [hsum, hz0_sum]
            _ = 0 := by ring
        have hp₀_0 : p₀ 0 = σ₀ * c₁ := by
          have hprod : α₀ * (c₁ - σ₀ * p₀ 0) = 0 := by linarith
          have h : σ₀ * p₀ 0 = c₁ := by
            have := (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hα₀_pos)
            linarith
          calc p₀ 0 = (σ₀ * σ₀) * p₀ 0 := by rw [hσ₀_sq, one_mul]
            _ = σ₀ * (σ₀ * p₀ 0) := by ring
            _ = σ₀ * c₁ := by rw [h]
        have hp₁_0 : p₁ 0 = σ₀ * c₁ := by
          have hprod : α₁ * (c₁ - σ₀ * p₁ 0) = 0 := by linarith
          have h : σ₀ * p₁ 0 = c₁ := by
            have := (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hα₁_pos)
            linarith
          calc p₁ 0 = (σ₀ * σ₀) * p₁ 0 := by rw [hσ₀_sq, one_mul]
            _ = σ₀ * (σ₀ * p₁ 0) := by ring
            _ = σ₀ * c₁ := by rw [h]
        have hp₂_0 : p₂ 0 = σ₀ * c₁ := by
          have hprod : α₂ * (c₁ - σ₀ * p₂ 0) = 0 := by linarith
          have h : σ₀ * p₂ 0 = c₁ := by
            have := (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hα₂_pos)
            linarith
          calc p₂ 0 = (σ₀ * σ₀) * p₂ 0 := by rw [hσ₀_sq, one_mul]
            _ = σ₀ * (σ₀ * p₂ 0) := by ring
            _ = σ₀ * c₁ := by rw [h]
        have hp₀_j : p₀ j = pj + σ_j * r₀ :=
          hWall_d₁ p₀ (subset_convexHull ℝ ({p₀, p₁, p₂} : Set R3) (by simp))
        have hp₁_j : p₁ j = pj + σ_j * r₀ :=
          hWall_d₁ p₁ (subset_convexHull ℝ ({p₀, p₁, p₂} : Set R3) (by simp))
        have hp₂_j : p₂ j = pj + σ_j * r₀ :=
          hWall_d₁ p₂ (subset_convexHull ℝ ({p₀, p₁, p₂} : Set R3) (by simp))
        exact hOri_dom.2.2.1 (p₀, p₁, p₂) hd₁
          (hColAlongOther j k hjk_pair p₀ p₁ p₂
            (hp₁_0.trans hp₀_0.symm) (hp₂_0.trans hp₀_0.symm)
            (hp₁_j.trans hp₀_j.symm) (hp₂_j.trans hp₀_j.symm))

  
  let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; linarith [hη.1, hη.2]
  obtain ⟨hOri_push, hSurf_push, hBdry_push⟩ :=
    hStepPush (sqTubeDom c₁ p r₀) f_A hPA_f hInj_f
  have hSurf_eq : annSurfCarrier K =
      annSurfCarrier (domTris.map (fun d => (f_A d.1, f_A d.2.1, f_A d.2.2))) :=
    hImg_f.symm.trans hSurf_push.symm
  have hBdry_K_eq_push : annBdryCarrier K =
      annBdryCarrier (domTris.map (fun d => (f_A d.1, f_A d.2.1, f_A d.2.2))) :=
    Set.Subset.antisymm
      (hBdrySub K _ hOri_K hOri_push hSurf_eq)
      (hBdrySub _ K hOri_push hOri_K hSurf_eq.symm)
  have hBdry_dom : annBdryCarrier domTris =
      {x : R3 | |x 0| = c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} :=
    hStepTube c₁ hc₁_pos hPA_f.1 hPA_f.2.1
  have hImg_B1 : f_A '' {x : R3 | |x 0| = c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} =
      h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} := by
    refine Set.EqOn.image_eq (fun x hx => ?_)
    have hx0 : |x 0| = 1 - (3 / 4 : ℝ) * η := hx.1
    exact hCol_f x ⟨le_of_eq hx0, hx.2⟩ (by linarith [hx0, hcin_hi])
  rw [hBdry_K_eq_push, hBdry_push, hBdry_dom, hImg_B1]

