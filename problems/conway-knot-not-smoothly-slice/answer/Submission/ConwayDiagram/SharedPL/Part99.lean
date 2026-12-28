import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part61
import Submission.ConwayDiagram.SharedPL.Part97
import Submission.ConwayDiagram.SharedPL.Part98

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem periodic_subslab_pad_and_unit_box_trapping : PAOpenAndSubPartitionProp →
    (∀ (a₀ x_L x_R : ℝ) (ψ ψ_inv : ℝ × ℝ → ℝ × ℝ) (H_loc H_loc_inv : R3 → R3),
      a₀ < x_L →
      x_L < x_R →
      x_R < a₀ + 1 →
      IsPLHomeoOn (stripSlab3 x_L x_R) (stripSlab3 x_L x_R)
        (liftStrip2D ψ) (liftStrip2D ψ_inv) →
      (∀ u ∈ zcsRectBdry2D x_L x_R, ψ u = u ∧ ψ_inv u = u) →
      IsRectSlabConePair x_L x_R ψ ψ_inv H_loc H_loc_inv →
      ∃ ψ_ext ψ_ext_inv : ℝ × ℝ → ℝ × ℝ,
        IsZEquivStripPL2D ψ_ext ψ_ext_inv ∧
        IsZEquivStripConcordant ψ_ext_inv ψ_ext ∧
        (∀ q ∈ zcsRect2D x_L x_R, ψ_ext q = ψ q)) ∧
    (∀ (ψ_ext ψ_ext_inv φ φ_inv : ℝ × ℝ → ℝ × ℝ),
      IsZEquivStripPL2D ψ_ext ψ_ext_inv →
      IsZEquivStripConcordant ψ_ext_inv ψ_ext →
      IsZEquivStripPL2D φ φ_inv →
      (∀ z : ℝ, |z| ≤ 3 / 16 → ψ_ext (φ (0, z)) = (0, z)) →
      let φ_box := compStrip2D ψ_ext φ
      let φ_box_inv := compStrip2D φ_inv ψ_ext_inv
      IsPLHomeoOn (stripSlab3 0 1) (stripSlab3 0 1)
        (liftStrip2D φ_box) (liftStrip2D φ_box_inv) ∧
      (∀ u ∈ zcsRectBdry2D 0 1, φ_box u = u) ∧
      (∀ H_01 H_01_inv : R3 → R3,
        IsRectSlabConePair 0 1 φ_box φ_box_inv H_01 H_01_inv →
        IsZEquivStripConcordant φ φ_inv)) :=
by
  intro hPAOpen
  classical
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
  have hMkEta : ∀ p : R3, BraidClosure.mkR3 (p 0) (p 1) (p 2) = p :=
    fun _ => hR3_ext rfl rfl rfl
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hInnerMk : ∀ (a b c : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 a b c) x = a * x 0 + b * x 1 + c * x 2 := by
    intro a b c x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    have h0 : (BraidClosure.mkR3 a b c).ofLp 0 = a := rfl
    have h1 : (BraidClosure.mkR3 a b c).ofLp 1 = b := rfl
    have h2 : (BraidClosure.mkR3 a b c).ofLp 2 = c := rfl
    have hx0 : x.ofLp 0 = x 0 := rfl
    have hx1 : x.ofLp 1 = x 1 := rfl
    have hx2 : x.ofLp 2 = x 2 := rfl
    rw [h0, h1, h2, hx0, hx1, hx2]
    simp only [RCLike.inner_apply, conj_trivial]
    ring

  let shVec : ℝ → R3 := fun δ => BraidClosure.mkR3 δ 0 0
  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  have hShAdd0 : ∀ (p : R3) (δ : ℝ), (p + shVec δ) 0 = p 0 + δ := fun _ _ => rfl
  have hShAdd1 : ∀ (p : R3) (δ : ℝ), (p + shVec δ) 1 = p 1 := fun p _ => by
    change p 1 + 0 = p 1; ring
  have hShAdd2 : ∀ (p : R3) (δ : ℝ), (p + shVec δ) 2 = p 2 := fun p _ => by
    change p 2 + 0 = p 2; ring
  have hShSub0 : ∀ (p : R3) (δ : ℝ), (p - shVec δ) 0 = p 0 - δ := fun _ _ => rfl
  have hShSub1 : ∀ (p : R3) (δ : ℝ), (p - shVec δ) 1 = p 1 := fun p _ => by
    change p 1 - 0 = p 1; ring
  have hShSub2 : ∀ (p : R3) (δ : ℝ), (p - shVec δ) 2 = p 2 := fun p _ => by
    change p 2 - 0 = p 2; ring
  have hShZero : shVec 0 = 0 := by
    apply hR3_ext <;> rfl
  have hShOne : shVec 1 = e₀ := rfl
  have hShSum : ∀ δ₁ δ₂ : ℝ, shVec (δ₁ + δ₂) = shVec δ₁ + shVec δ₂ := by
    intro δ₁ δ₂
    apply hR3_ext
    · rfl
    · change (0 : ℝ) = 0 + 0; ring
    · change (0 : ℝ) = 0 + 0; ring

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
    AffineMap.mk
      (fun x => BraidClosure.mkR3 (c * x 0 + d) (x 1) (x 2))
      (mkLin0 c)
      (fun p v => by
        rw [vadd_eq_add, vadd_eq_add]
        apply hR3_ext
        · change c * (v 0 + p 0) + d = c * v 0 + (c * p 0 + d); ring
        · rfl
        · rfl)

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

  have hPA_congr : ∀ {X : Set R3} {F₁ F₂ : R3 → R3},
      IsPiecewiseAffineMapOn X F₁ → Set.EqOn F₂ F₁ X → IsPiecewiseAffineMapOn X F₂ := by
    intro X F₁ F₂ hPA₁ hEq
    obtain ⟨cells, hPart, hAff⟩ := hPA₁.2
    refine ⟨hPA₁.1.congr hEq, cells, hPart, ?_⟩
    intro H hH
    obtain ⟨A, hA⟩ := hAff H hH
    refine ⟨A, (hEq.mono ?_).trans hA⟩
    intro x hx
    rw [hPart.2.2]
    exact ⟨H, hH, hx⟩

  have hClosed_slab : ∀ a b : ℝ, IsClosed (stripSlab3 a b) := by
    intro a b
    have hEq : stripSlab3 a b =
        {p : R3 | a ≤ p 0} ∩ ({p : R3 | p 0 ≤ b} ∩
          ({p : R3 | |p 1| ≤ 3 / 16} ∩ ({p : R3 | 0 ≤ p 2} ∩ {p : R3 | p 2 ≤ 1}))) := by
      ext p
      rfl
    rw [hEq]
    exact (isClosed_le continuous_const (hCont_coord 0)).inter
      ((isClosed_le (hCont_coord 0) continuous_const).inter
        ((isClosed_le (hCont_coord 1).abs continuous_const).inter
          ((isClosed_le continuous_const (hCont_coord 2)).inter
            (isClosed_le (hCont_coord 2) continuous_const))))

  have hComp_slab : ∀ a b : ℝ, IsCompact (stripSlab3 a b) := by
    intro a b
    let M : ℝ := max (|a|) (|b|)
    let R : ℝ := M + 2
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) R) (hClosed_slab a b) ?_
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right]
    have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg a) (le_max_left _ _)
    have hp0_abs : |p 0| ≤ M := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have ha : -M ≤ a := by linarith [neg_abs_le a, le_max_left (|a|) (|b|)]
        linarith [hp.1]
      · have hb : b ≤ M := le_trans (le_abs_self b) (le_max_right _ _)
        linarith [hp.2.1]
    have hp1_abs : |p 1| ≤ 1 := by linarith [hp.2.2.1]
    have hp2_abs : |p 2| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2.2.2.1], hp.2.2.2.2⟩
    have hsq0 : |p 0| ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg (p 0)]
    have hsq1 : |p 1| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (p 1)]
    have hsq2 : |p 2| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (p 2)]
    have hnorm_sq : ‖p‖ ^ 2 = ∑ i : Fin 3, ‖p.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) p
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖p.ofLp 0‖ ^ 2 = |p 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖p.ofLp 1‖ ^ 2 = |p 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖p.ofLp 2‖ ^ 2 = |p 2| ^ 2 := by simp [Real.norm_eq_abs]
    rw [h0', h1', h2'] at hnorm_sq
    dsimp only [R]
    nlinarith [norm_nonneg p]

  let slabCell : ℝ → ℝ → PolyCell3 := fun a b =>
    [(BraidClosure.mkR3 (-1) 0 0, -a),
     (BraidClosure.mkR3 1 0 0, b),
     (BraidClosure.mkR3 0 (-1) 0, 3 / 16),
     (BraidClosure.mkR3 0 1 0, 3 / 16),
     (BraidClosure.mkR3 0 0 (-1), 0),
     (BraidClosure.mkR3 0 0 1, 1)]

  have hCellEq : ∀ a b : ℝ, polyCellSet (slabCell a b) = stripSlab3 a b := by
    intro a b
    ext x
    change (∀ p ∈ slabCell a b, inner ℝ p.1 x ≤ p.2) ↔ x ∈ stripSlab3 a b
    constructor
    · intro h
      have h1 := h (BraidClosure.mkR3 (-1) 0 0, -a) (by simp [slabCell])
      have h2 := h (BraidClosure.mkR3 1 0 0, b) (by simp [slabCell])
      have h3 := h (BraidClosure.mkR3 0 (-1) 0, 3 / 16) (by simp [slabCell])
      have h4 := h (BraidClosure.mkR3 0 1 0, 3 / 16) (by simp [slabCell])
      have h5 := h (BraidClosure.mkR3 0 0 (-1), 0) (by simp [slabCell])
      have h6 := h (BraidClosure.mkR3 0 0 1, 1) (by simp [slabCell])
      dsimp only at h1 h2 h3 h4 h5 h6
      rw [hInnerMk] at h1 h2 h3 h4 h5 h6
      exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩,
        by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩ p hp
      rcases abs_le.mp h3 with ⟨h3a, h3b⟩
      simp [slabCell] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp only; rw [hInnerMk]; linarith
      · dsimp only; rw [hInnerMk]; linarith
      · dsimp only; rw [hInnerMk]; linarith
      · dsimp only; rw [hInnerMk]; linarith
      · dsimp only; rw [hInnerMk]; linarith
      · dsimp only; rw [hInnerMk]; linarith

  have hPart_slab : ∀ {a b : ℝ}, a < b → IsPolyCellPartition (stripSlab3 a b) [slabCell a b] := by
    intro a b hab
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rw [List.mem_singleton.mp hH, hCellEq]
      let U : Set R3 :=
        {x : R3 | a < x 0} ∩ ({x : R3 | x 0 < b} ∩
          ({x : R3 | -(3 / 16 : ℝ) < x 1} ∩ ({x : R3 | x 1 < 3 / 16} ∩
            ({x : R3 | 0 < x 2} ∩ {x : R3 | x 2 < 1}))))
      have hOpenU : IsOpen U :=
        (isOpen_lt continuous_const (hCont_coord 0)).inter
          ((isOpen_lt (hCont_coord 0) continuous_const).inter
            ((isOpen_lt continuous_const (hCont_coord 1)).inter
              ((isOpen_lt (hCont_coord 1) continuous_const).inter
                ((isOpen_lt continuous_const (hCont_coord 2)).inter
                  (isOpen_lt (hCont_coord 2) continuous_const)))))
      have hSubU : U ⊆ stripSlab3 a b := by
        rintro x ⟨h1, h2, h3, h4, h5, h6⟩
        exact ⟨le_of_lt h1, le_of_lt h2, abs_le.mpr ⟨le_of_lt h3, le_of_lt h4⟩,
          le_of_lt h5, le_of_lt h6⟩
      refine ⟨BraidClosure.mkR3 ((a + b) / 2) 0 (1 / 2), mem_interior.mpr ⟨U, hSubU, hOpenU, ?_⟩⟩
      simp only [U, Set.mem_inter_iff, Set.mem_setOf_eq, hMk0, hMk1, hMk2]
      exact ⟨by linarith, by linarith, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · intro i j hij
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      exact absurd (Fin.ext (by omega)) hij
    · ext x
      simp only [Set.mem_setOf_eq, List.mem_singleton, exists_eq_left, hCellEq]

  have hDisj_slab : ∀ c₁ c₂ c₃ : ℝ,
      Disjoint (interior (stripSlab3 c₁ c₂)) (interior (stripSlab3 c₂ c₃)) := by
    intro c₁ c₂ c₃
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hc₂ : c₂ ≤ x 0 := (interior_subset hx₂).1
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
    have hNhds : g ⁻¹' (interior (stripSlab3 c₁ c₂)) ∈ nhds (0 : ℝ) :=
      hCont_g.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (hg0.symm ▸ hx₁))
    obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
    have hInBall : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith
    have hMem₁ : g (ε / 2) ∈ stripSlab3 c₁ c₂ := interior_subset (hBall hInBall)
    have hle : x 0 + ε / 2 ≤ c₂ := hMem₁.2.1
    linarith

  have hUnion_slab : ∀ {c₁ c₂ c₃ : ℝ}, c₁ ≤ c₂ → c₂ ≤ c₃ →
      stripSlab3 c₁ c₂ ∪ stripSlab3 c₂ c₃ = stripSlab3 c₁ c₃ := by
    intro c₁ c₂ c₃ h12 h23
    ext p
    simp only [stripSlab3, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro (⟨h1, h2, hp⟩ | ⟨h1, h2, hp⟩)
      · exact ⟨h1, le_trans h2 h23, hp⟩
      · exact ⟨le_trans h12 h1, h2, hp⟩
    · rintro ⟨h1, h2, hp⟩
      rcases le_total (p 0) c₂ with hle | hge
      · exact Or.inl ⟨h1, hle, hp⟩
      · exact Or.inr ⟨hge, h2, hp⟩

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
      simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_append, hP₁.2.2, hP₂.2.2]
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
      intro x hx
      rw [hP₁.2.2]
      exact ⟨H, h1, hx⟩
    · obtain ⟨A, hA⟩ := hA₂ H h2
      refine ⟨A, (hEq₂.mono ?_).trans hA⟩
      intro x hx
      rw [hP₂.2.2]
      exact ⟨H, h2, hx⟩

  have hShiftEquivZ : ∀ {F : R3 → R3},
      (∀ p : R3, F (p + e₀) = F p + e₀) →
      ∀ (k : ℤ) (p : R3), F (p + shVec (k : ℝ)) = F p + shVec (k : ℝ) := by
    intro F hPer₁
    have hNat : ∀ (n : ℕ) (p : R3), F (p + shVec (n : ℝ)) = F p + shVec (n : ℝ) := by
      intro n
      induction n with
      | zero =>
        intro p
        simp only [Nat.cast_zero, hShZero, add_zero]
      | succ n ih =>
        intro p
        have hstep : p + shVec (((n + 1 : ℕ) : ℝ)) = (p + shVec (n : ℝ)) + e₀ := by
          push_cast
          rw [hShSum, add_assoc, hShOne]
        rw [hstep, hPer₁, ih p]
        push_cast
        rw [hShSum, ← add_assoc, hShOne]
    intro k p
    cases k with
    | ofNat n =>
      exact hNat n p
    | negSucc n =>
      let q : R3 := p + shVec ((Int.negSucc n : ℝ))
      have hqp : q + shVec (((n + 1 : ℕ) : ℝ)) = p := by
        dsimp only [q]
        rw [add_assoc, ← hShSum]
        have hsum : (Int.negSucc n : ℝ) + ((n + 1 : ℕ) : ℝ) = 0 := by
          push_cast
          ring
        rw [hsum, hShZero, add_zero]
      have hFq := hNat (n + 1) q
      rw [hqp] at hFq
      calc F q = (F q + shVec (((n + 1 : ℕ) : ℝ))) - shVec (((n + 1 : ℕ) : ℝ)) :=
              (add_sub_cancel_right _ _).symm
        _ = F p - shVec (((n + 1 : ℕ) : ℝ)) := by rw [← hFq]
        _ = F p + shVec ((Int.negSucc n : ℝ)) := by
            apply hR3_ext
            · change F p 0 - ((n + 1 : ℕ) : ℝ) = F p 0 + (Int.negSucc n : ℝ)
              push_cast
              ring
            · change F p 1 - 0 = F p 1 + 0; ring
            · change F p 2 - 0 = F p 2 + 0; ring

  have hSlabUpg : ∀ (a₀ : ℝ) (F : R3 → R3),
      IsPiecewiseAffineMapOn (stripSlab3 a₀ (a₀ + 1)) F →
      (∀ p : R3, F (p + e₀) = F p + e₀) →
      ∀ a b : ℝ, a < b → IsPiecewiseAffineMapOn (stripSlab3 a b) F := by
    intro a₀ F hPA₀ hPer₁
    have hUnit : ∀ k : ℤ,
        IsPiecewiseAffineMapOn (stripSlab3 (a₀ + (k : ℝ)) (a₀ + (k : ℝ) + 1)) F := by
      intro k
      let X_k : Set R3 := stripSlab3 (a₀ + (k : ℝ)) (a₀ + (k : ℝ) + 1)
      let T_neg : R3 →ᵃ[ℝ] R3 := mkAff0 1 (-(k : ℝ))
      let T_pos : R3 →ᵃ[ℝ] R3 := mkAff0 1 (k : ℝ)
      have hMaps : Set.MapsTo T_neg X_k (stripSlab3 a₀ (a₀ + 1)) := by
        rintro x ⟨h1, h2, h3, h4, h5⟩
        refine ⟨?_, ?_, h3, h4, h5⟩
        · change a₀ ≤ 1 * x 0 + -(k : ℝ); linarith
        · change 1 * x 0 + -(k : ℝ) ≤ a₀ + 1; linarith
      have hPA_Tneg : IsPiecewiseAffineMapOn X_k T_neg :=
        hSingleAffPA T_neg (hPart_slab (by linarith))
      have hPA_comp : IsPiecewiseAffineMapOn X_k (fun x => F (T_neg x)) :=
        hPAOpen.2.1 X_k (stripSlab3 a₀ (a₀ + 1)) T_neg F
          (hComp_slab _ _) (hComp_slab _ _) hMaps hPA_Tneg hPA₀
      have hPA_conj : IsPiecewiseAffineMapOn X_k (fun x => T_pos (F (T_neg x))) :=
        hCompAffLeft T_pos hPA_comp
      refine hPA_congr hPA_conj ?_
      intro x _
      have hx_eq : T_neg x + shVec (k : ℝ) = x := by
        apply hR3_ext
        · change (1 * x 0 + -(k : ℝ)) + (k : ℝ) = x 0; ring
        · change x 1 + 0 = x 1; ring
        · change x 2 + 0 = x 2; ring
      have hTpos_eq : ∀ y : R3, T_pos y = y + shVec (k : ℝ) := by
        intro y
        apply hR3_ext
        · change 1 * y 0 + (k : ℝ) = y 0 + (k : ℝ); ring
        · change y 1 = y 1 + 0; ring
        · change y 2 = y 2 + 0; ring
      dsimp only
      rw [hTpos_eq, ← hShiftEquivZ hPer₁ k (T_neg x), hx_eq]
    have hMulti : ∀ (k : ℤ) (N : ℕ),
        IsPiecewiseAffineMapOn (stripSlab3 (a₀ + (k : ℝ)) (a₀ + (k : ℝ) + ((N + 1 : ℕ) : ℝ))) F := by
      intro k N
      induction N with
      | zero =>
        simpa only [Nat.zero_add, Nat.cast_one] using hUnit k
      | succ N ih =>
        let c₁ : ℝ := a₀ + (k : ℝ)
        let c₂ : ℝ := a₀ + (k : ℝ) + ((N + 1 : ℕ) : ℝ)
        let c₃ : ℝ := a₀ + (k : ℝ) + ((N + 1 + 1 : ℕ) : ℝ)
        have hNext : IsPiecewiseAffineMapOn (stripSlab3 c₂ c₃) F := by
          have h := hUnit (k + ((N + 1 : ℕ) : ℤ))
          have heq₂ : a₀ + (((k + ((N + 1 : ℕ) : ℤ)) : ℤ) : ℝ) = c₂ := by
            dsimp only [c₂]; push_cast; ring
          have heq₃ : c₂ + 1 = c₃ := by
            dsimp only [c₂, c₃]; push_cast; ring
          rwa [heq₂, heq₃] at h
        have hc12 : c₁ ≤ c₂ := by
          have hpos : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          dsimp only [c₁, c₂]; linarith
        have hc23 : c₂ ≤ c₃ := by dsimp only [c₂, c₃]; push_cast; linarith
        rw [← hUnion_slab hc12 hc23]
        exact hPastePA (hClosed_slab c₁ c₂) (hClosed_slab c₂ c₃) (hDisj_slab c₁ c₂ c₃)
          ih hNext (Set.eqOn_refl F _) (Set.eqOn_refl F _)
    intro a b hab
    let k_min : ℤ := Int.floor (a - a₀)
    let k_max : ℤ := Int.floor (b - a₀)
    have hk_le_a : (k_min : ℝ) ≤ a - a₀ := Int.floor_le (a - a₀)
    have hb_lt_k : b - a₀ < (k_max : ℝ) + 1 := Int.lt_floor_add_one (b - a₀)
    have hk_lt_real : (k_min : ℝ) < (k_max : ℝ) + 1 := by linarith
    have hk_lt_int : k_min < k_max + 1 := by exact_mod_cast hk_lt_real
    have hk_nonneg : 0 ≤ k_max - k_min := by omega
    let N : ℕ := (k_max - k_min).toNat
    have hN_int : (N : ℤ) = k_max - k_min := Int.toNat_of_nonneg hk_nonneg
    have hN_real : (N : ℝ) = (k_max : ℝ) - (k_min : ℝ) := by exact_mod_cast hN_int
    have hSub : stripSlab3 a b ⊆
        stripSlab3 (a₀ + (k_min : ℝ)) (a₀ + (k_min : ℝ) + ((N + 1 : ℕ) : ℝ)) := by
      rintro p ⟨hp1, hp2, hp3⟩
      refine ⟨by linarith, ?_, hp3⟩
      push_cast
      linarith
    exact hPAOpen.2.2.1 _ (stripSlab3 a b) [slabCell a b] F
      (hMulti k_min N) hSub (hPart_slab hab)

  have hMapsToSlab : ∀ {a b : ℝ}, a < b → ∀ {G : R3 → R3},
      ContinuousOn G (stripSlab3 a b) →
      (∀ p ∈ stripSlab3 a b, |(G p) 1| ≤ 3 / 16 ∧ (G p) 2 ∈ Set.Icc (0 : ℝ) 1) →
      ∃ M : ℝ, 0 < M ∧ Set.MapsTo G (stripSlab3 a b) (stripSlab3 (-M) M) := by
    intro a b hab G hCont hStrip
    have hNe : (stripSlab3 a b).Nonempty :=
      ⟨BraidClosure.mkR3 a 0 0,
        ⟨le_rfl, le_of_lt hab, by change |(0 : ℝ)| ≤ 3 / 16; norm_num, le_rfl, zero_le_one⟩⟩
    have hContAbs : ContinuousOn (fun p : R3 => |(G p) 0|) (stripSlab3 a b) :=
      (hCont_coord 0).abs.comp_continuousOn hCont
    obtain ⟨p_max, _, hMax⟩ := (hComp_slab a b).exists_isMaxOn hNe hContAbs
    have hMax' : ∀ p ∈ stripSlab3 a b, |(G p) 0| ≤ |(G p_max) 0| := isMaxOn_iff.mp hMax
    let M : ℝ := |(G p_max) 0| + 1
    refine ⟨M, by dsimp only [M]; linarith [abs_nonneg ((G p_max) 0)], ?_⟩
    intro p hp
    have habs : |(G p) 0| ≤ M := by
      have hle := hMax' p hp
      dsimp only [M]
      linarith
    rcases abs_le.mp habs with ⟨hlo, hhi⟩
    obtain ⟨h1, h20, h21⟩ := hStrip p hp
    exact ⟨hlo, hhi, h1, h20, h21⟩

  refine ⟨?_, ?_⟩
  · 
    intro a₀ x_L x_R ψ ψ_inv H_loc H_loc_inv ha₀L hxLR hxR1 hHomeo_ψ hBdry_ψ hCone_loc
    let pad3D : (R3 → R3) → R3 → R3 := fun K p =>
      let k : ℤ := Int.floor (p 0 - a₀)
      let q : R3 := p - shVec (k : ℝ)
      if q ∈ stripSlab3 x_L x_R then K q + shVec (k : ℝ) else p

    have hPad3D_per : ∀ (K : R3 → R3) (p : R3), pad3D K (p + e₀) = pad3D K p + e₀ := by
      intro K p
      have hp0_eq : (p + e₀) 0 - a₀ = (p 0 - a₀) + 1 := by
        change (p 0 + 1) - a₀ = (p 0 - a₀) + 1; ring
      have hfl : Int.floor ((p + e₀) 0 - a₀) = Int.floor (p 0 - a₀) + 1 := by
        rw [hp0_eq, Int.floor_add_one]
      let k : ℤ := Int.floor (p 0 - a₀)
      have hq_eq : (p + e₀) - shVec (((k + 1 : ℤ) : ℝ)) = p - shVec (k : ℝ) := by
        apply hR3_ext
        · change (p 0 + 1) - (((k + 1 : ℤ) : ℝ)) = p 0 - (k : ℝ); push_cast; ring
        · change (p 1 + 0) - 0 = p 1 - 0; ring
        · change (p 2 + 0) - 0 = p 2 - 0; ring
      dsimp only [pad3D]
      rw [hfl]
      dsimp only
      rw [hq_eq]
      by_cases hq : p - shVec (k : ℝ) ∈ stripSlab3 x_L x_R
      · rw [if_pos hq, if_pos hq]
        apply hR3_ext
        · change (K (p - shVec (k : ℝ))) 0 + (((k + 1 : ℤ) : ℝ)) =
            ((K (p - shVec (k : ℝ))) 0 + (k : ℝ)) + 1
          push_cast; ring
        · change (K (p - shVec (k : ℝ))) 1 + 0 = ((K (p - shVec (k : ℝ))) 1 + 0) + 0; ring
        · change (K (p - shVec (k : ℝ))) 2 + 0 = ((K (p - shVec (k : ℝ))) 2 + 0) + 0; ring
      · rw [if_neg hq, if_neg hq]

    have hPad3D_PA : ∀ (K : R3 → R3),
        IsPiecewiseAffineMapOn (stripSlab3 x_L x_R) K →
        (∀ q ∈ stripSlab3 x_L x_R, (q 0, q 1) ∈ zcsRectBdry2D x_L x_R → K q = q) →
        ∀ a b : ℝ, a < b → IsPiecewiseAffineMapOn (stripSlab3 a b) (pad3D K) := by
      intro K hPA_K hFix_K
      have hFloor0 : ∀ {x : ℝ}, a₀ ≤ x → x < a₀ + 1 → Int.floor (x - a₀) = 0 := by
        intro x hlo hhi
        rw [Int.floor_eq_iff]
        push_cast
        exact ⟨by linarith, by linarith⟩
      have hEq_L : Set.EqOn (pad3D K) (AffineMap.id ℝ R3) (stripSlab3 a₀ x_L) := by
        intro p hp
        have hfl : Int.floor (p 0 - a₀) = 0 := hFloor0 hp.1 (by linarith [hp.2.1])
        dsimp only [pad3D, AffineMap.id_apply]
        rw [hfl]
        simp only [Int.cast_zero, hShZero, sub_zero, add_zero]
        by_cases hq : p ∈ stripSlab3 x_L x_R
        · rw [if_pos hq]
          have hp0_eq : p 0 = x_L := le_antisymm hp.2.1 hq.1
          exact hFix_K p hq ⟨⟨hq.1, hq.2.1, hq.2.2.1⟩, Or.inl hp0_eq⟩
        · rw [if_neg hq]
      have hEq_M : Set.EqOn (pad3D K) K (stripSlab3 x_L x_R) := by
        intro p hp
        have hfl : Int.floor (p 0 - a₀) = 0 := hFloor0 (by linarith [hp.1]) (by linarith [hp.2.1])
        dsimp only [pad3D]
        rw [hfl]
        simp only [Int.cast_zero, hShZero, sub_zero, add_zero]
        exact if_pos hp
      have hEq_R : Set.EqOn (pad3D K) (AffineMap.id ℝ R3) (stripSlab3 x_R (a₀ + 1)) := by
        intro p hp
        dsimp only [pad3D, AffineMap.id_apply]
        rcases lt_or_eq_of_le hp.2.1 with hlt | heq
        · have hfl : Int.floor (p 0 - a₀) = 0 := hFloor0 (by linarith [hp.1]) hlt
          rw [hfl]
          simp only [Int.cast_zero, hShZero, sub_zero, add_zero]
          by_cases hq : p ∈ stripSlab3 x_L x_R
          · rw [if_pos hq]
            have hp0_eq : p 0 = x_R := le_antisymm hq.2.1 hp.1
            exact hFix_K p hq ⟨⟨hq.1, hq.2.1, hq.2.2.1⟩, Or.inr (Or.inl hp0_eq)⟩
          · rw [if_neg hq]
        · have hfl : Int.floor (p 0 - a₀) = 1 := by
            rw [heq, show (a₀ + 1) - a₀ = 1 by ring, Int.floor_one]
          rw [hfl]
          have hnot : p - shVec ((1 : ℤ) : ℝ) ∉ stripSlab3 x_L x_R := by
            intro hmem
            have hq0 : (p - shVec ((1 : ℤ) : ℝ)) 0 = a₀ := by
              rw [hShSub0, heq]; push_cast; ring
            have hge : x_L ≤ (p - shVec ((1 : ℤ) : ℝ)) 0 := hmem.1
            linarith
          exact if_neg hnot
      have hPA_L : IsPiecewiseAffineMapOn (stripSlab3 a₀ x_L) (pad3D K) :=
        hPA_congr (hSingleAffPA (AffineMap.id ℝ R3) (hPart_slab ha₀L)) hEq_L
      have hPA_M : IsPiecewiseAffineMapOn (stripSlab3 x_L x_R) (pad3D K) :=
        hPA_congr hPA_K hEq_M
      have hPA_R : IsPiecewiseAffineMapOn (stripSlab3 x_R (a₀ + 1)) (pad3D K) :=
        hPA_congr (hSingleAffPA (AffineMap.id ℝ R3) (hPart_slab hxR1)) hEq_R
      have hPA_LM : IsPiecewiseAffineMapOn (stripSlab3 a₀ x_R) (pad3D K) := by
        rw [← hUnion_slab (le_of_lt ha₀L) (le_of_lt hxLR)]
        exact hPastePA (hClosed_slab a₀ x_L) (hClosed_slab x_L x_R) (hDisj_slab a₀ x_L x_R)
          hPA_L hPA_M (Set.eqOn_refl _ _) (Set.eqOn_refl _ _)
      have hPA_unit : IsPiecewiseAffineMapOn (stripSlab3 a₀ (a₀ + 1)) (pad3D K) := by
        rw [← hUnion_slab (le_of_lt (lt_trans ha₀L hxLR)) (le_of_lt hxR1)]
        exact hPastePA (hClosed_slab a₀ x_R) (hClosed_slab x_R (a₀ + 1))
          (hDisj_slab a₀ x_R (a₀ + 1)) hPA_LM hPA_R (Set.eqOn_refl _ _) (Set.eqOn_refl _ _)
      exact hSlabUpg a₀ (pad3D K) hPA_unit (hPad3D_per K)

    have hPad3D_inv : ∀ (K K_inv : R3 → R3),
        Set.MapsTo K (stripSlab3 x_L x_R) (stripSlab3 x_L x_R) →
        (∀ q ∈ stripSlab3 x_L x_R, K_inv (K q) = q) →
        ∀ p : R3, pad3D K_inv (pad3D K p) = p := by
      intro K K_inv hMaps_K hLeft_K p
      let k : ℤ := Int.floor (p 0 - a₀)
      let q : R3 := p - shVec (k : ℝ)
      have hpad_eq : pad3D K p =
          if q ∈ stripSlab3 x_L x_R then K q + shVec (k : ℝ) else p := rfl
      rw [hpad_eq]
      by_cases hq : q ∈ stripSlab3 x_L x_R
      · rw [if_pos hq]
        have hKq : K q ∈ stripSlab3 x_L x_R := hMaps_K hq
        have hfl_out : Int.floor ((K q + shVec (k : ℝ)) 0 - a₀) = k := by
          rw [Int.floor_eq_iff, hShAdd0]
          exact ⟨by linarith [hKq.1], by linarith [hKq.2.1]⟩
        dsimp only [pad3D]
        rw [hfl_out]
        rw [add_sub_cancel_right (K q) (shVec (k : ℝ)), if_pos hKq, hLeft_K q hq]
        exact sub_add_cancel p (shVec (k : ℝ))
      · rw [if_neg hq]
        dsimp only [pad3D]
        exact if_neg hq

    have hPad3D_lvl : ∀ (K : R3 → R3),
        Set.MapsTo K (stripSlab3 x_L x_R) (stripSlab3 x_L x_R) →
        (∀ q ∈ stripSlab3 x_L x_R, (K q) 2 = q 2) →
        ∀ p : R3, (pad3D K p) 2 = p 2 ∧ (|p 1| ≤ 3 / 16 → |(pad3D K p) 1| ≤ 3 / 16) := by
      intro K hMaps_K hLvl_K p
      let k : ℤ := Int.floor (p 0 - a₀)
      let q : R3 := p - shVec (k : ℝ)
      have hpad_eq : pad3D K p =
          if q ∈ stripSlab3 x_L x_R then K q + shVec (k : ℝ) else p := rfl
      rw [hpad_eq]
      by_cases hq : q ∈ stripSlab3 x_L x_R
      · rw [if_pos hq]
        have hKq : K q ∈ stripSlab3 x_L x_R := hMaps_K hq
        refine ⟨?_, fun _ => ?_⟩
        · rw [hShAdd2, hLvl_K q hq]; exact hShSub2 p (k : ℝ)
        · rw [hShAdd1]; exact hKq.2.2.1
      · rw [if_neg hq]
        exact ⟨rfl, fun h => h⟩

    let ψ_ext : ℝ × ℝ → ℝ × ℝ := fun u =>
      let r := pad3D (liftStrip2D ψ) (BraidClosure.mkR3 u.1 u.2 0)
      (r 0, r 1)
    let ψ_ext_inv : ℝ × ℝ → ℝ × ℝ := fun u =>
      let r := pad3D (liftStrip2D ψ_inv) (BraidClosure.mkR3 u.1 u.2 0)
      (r 0, r 1)

    have hLiftPad : ∀ (g : ℝ × ℝ → ℝ × ℝ) (p : R3), p 2 ∈ Set.Icc (0 : ℝ) 1 →
        liftStrip2D (fun u =>
          let r := pad3D (liftStrip2D g) (BraidClosure.mkR3 u.1 u.2 0)
          (r 0, r 1)) p = pad3D (liftStrip2D g) p := by
      intro g p hp2
      let p₀ : R3 := BraidClosure.mkR3 (p 0) (p 1) 0
      let k : ℤ := Int.floor (p 0 - a₀)
      have hk0 : Int.floor (p₀ 0 - a₀) = k := rfl
      let q : R3 := p - shVec (k : ℝ)
      let q₀ : R3 := p₀ - shVec (k : ℝ)
      have hq0_0 : q₀ 0 = q 0 := rfl
      have hq0_1 : q₀ 1 = q 1 := rfl
      have hq0_2 : q₀ 2 = 0 := hShSub2 p₀ (k : ℝ)
      have hq_2 : q 2 = p 2 := hShSub2 p (k : ℝ)
      have hMemIff : q₀ ∈ stripSlab3 x_L x_R ↔ q ∈ stripSlab3 x_L x_R := by
        simp only [stripSlab3, Set.mem_setOf_eq, hq0_0, hq0_1, hq0_2, hq_2]
        exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, hp2.1, hp2.2⟩,
          fun h => ⟨h.1, h.2.1, h.2.2.1, le_rfl, zero_le_one⟩⟩
      unfold liftStrip2D
      dsimp only
      change BraidClosure.mkR3
          ((if q₀ ∈ stripSlab3 x_L x_R then liftStrip2D g q₀ + shVec (k : ℝ) else p₀) 0)
          ((if q₀ ∈ stripSlab3 x_L x_R then liftStrip2D g q₀ + shVec (k : ℝ) else p₀) 1)
          (p 2) =
        if q ∈ stripSlab3 x_L x_R then liftStrip2D g q + shVec (k : ℝ) else p
      by_cases hq : q ∈ stripSlab3 x_L x_R
      · have hq₀ : q₀ ∈ stripSlab3 x_L x_R := hMemIff.mpr hq
        rw [if_pos hq₀, if_pos hq]
        apply hR3_ext
        · rw [hMk0, hShAdd0, hShAdd0]; unfold liftStrip2D; rw [hMk0, hMk0, hq0_0, hq0_1]
        · rw [hMk1, hShAdd1, hShAdd1]; unfold liftStrip2D; rw [hMk1, hMk1, hq0_0, hq0_1]
        · rw [hMk2, hShAdd2]; unfold liftStrip2D; rw [hMk2, hq_2]
      · have hq₀ : q₀ ∉ stripSlab3 x_L x_R := fun h => hq (hMemIff.mp h)
        rw [if_neg hq₀, if_neg hq]
        exact hMkEta p

    have hFix_liftψ : ∀ q ∈ stripSlab3 x_L x_R, (q 0, q 1) ∈ zcsRectBdry2D x_L x_R →
        liftStrip2D ψ q = q := by
      intro q _ hbdry
      unfold liftStrip2D
      rw [(hBdry_ψ (q 0, q 1) hbdry).1]
      exact hMkEta q

    have hFix_liftψinv : ∀ q ∈ stripSlab3 x_L x_R, (q 0, q 1) ∈ zcsRectBdry2D x_L x_R →
        liftStrip2D ψ_inv q = q := by
      intro q _ hbdry
      unfold liftStrip2D
      rw [(hBdry_ψ (q 0, q 1) hbdry).2]
      exact hMkEta q

    refine ⟨ψ_ext, ψ_ext_inv, ?_, ?_, ?_⟩
    · 
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro θ z hz
        exact (hPad3D_lvl (liftStrip2D ψ) hHomeo_ψ.2.2.1 (fun _ _ => rfl)
          (BraidClosure.mkR3 θ z 0)).2 hz
      · intro θ z hz
        exact (hPad3D_lvl (liftStrip2D ψ_inv) hHomeo_ψ.2.2.2.1 (fun _ _ => rfl)
          (BraidClosure.mkR3 θ z 0)).2 hz
      · intro θ z _
        let p₀ : R3 := BraidClosure.mkR3 θ z 0
        let r : R3 := pad3D (liftStrip2D ψ) p₀
        have hr2 : r 2 = 0 :=
          (hPad3D_lvl (liftStrip2D ψ) hHomeo_ψ.2.2.1 (fun _ _ => rfl) p₀).1
        have hr_mk : BraidClosure.mkR3 (r 0) (r 1) 0 = r := by
          rw [← hr2]; exact hMkEta r
        dsimp only [ψ_ext, ψ_ext_inv]
        change (let r' := pad3D (liftStrip2D ψ_inv) (BraidClosure.mkR3 (r 0) (r 1) 0); (r' 0, r' 1)) =
          (θ, z)
        rw [hr_mk, hPad3D_inv (liftStrip2D ψ) (liftStrip2D ψ_inv) hHomeo_ψ.2.2.1
          hHomeo_ψ.2.2.2.2.1 p₀]
        rfl
      · intro θ z _
        let p₀ : R3 := BraidClosure.mkR3 θ z 0
        let r : R3 := pad3D (liftStrip2D ψ_inv) p₀
        have hr2 : r 2 = 0 :=
          (hPad3D_lvl (liftStrip2D ψ_inv) hHomeo_ψ.2.2.2.1 (fun _ _ => rfl) p₀).1
        have hr_mk : BraidClosure.mkR3 (r 0) (r 1) 0 = r := by
          rw [← hr2]; exact hMkEta r
        dsimp only [ψ_ext, ψ_ext_inv]
        change (let r' := pad3D (liftStrip2D ψ) (BraidClosure.mkR3 (r 0) (r 1) 0); (r' 0, r' 1)) =
          (θ, z)
        rw [hr_mk, hPad3D_inv (liftStrip2D ψ_inv) (liftStrip2D ψ) hHomeo_ψ.2.2.2.1
          hHomeo_ψ.2.2.2.2.2 p₀]
        rfl
      · intro θ z
        have hmk_add : BraidClosure.mkR3 (θ + 1) z 0 = BraidClosure.mkR3 θ z 0 + e₀ := by
          apply hR3_ext
          · rfl
          · change z = z + 0; ring
          · change (0 : ℝ) = 0 + 0; ring
        dsimp only [ψ_ext]
        rw [hmk_add, hPad3D_per (liftStrip2D ψ) (BraidClosure.mkR3 θ z 0)]
        exact Prod.ext rfl (hShAdd1 _ 1)
      · intro θ z
        have hmk_add : BraidClosure.mkR3 (θ + 1) z 0 = BraidClosure.mkR3 θ z 0 + e₀ := by
          apply hR3_ext
          · rfl
          · change z = z + 0; ring
          · change (0 : ℝ) = 0 + 0; ring
        dsimp only [ψ_ext_inv]
        rw [hmk_add, hPad3D_per (liftStrip2D ψ_inv) (BraidClosure.mkR3 θ z 0)]
        exact Prod.ext rfl (hShAdd1 _ 1)
      · intro θ
        have hLid : ∀ z₀ : ℝ, |z₀| = 3 / 16 → ψ_ext (θ, z₀) = (θ, z₀) := by
          intro z₀ hz₀
          let p₀ : R3 := BraidClosure.mkR3 θ z₀ 0
          let k : ℤ := Int.floor (p₀ 0 - a₀)
          let q : R3 := p₀ - shVec (k : ℝ)
          have hpad : pad3D (liftStrip2D ψ) p₀ = p₀ := by
            dsimp only [pad3D]
            by_cases hq : q ∈ stripSlab3 x_L x_R
            · rw [if_pos hq]
              have hq1 : |q 1| = 3 / 16 := by
                rw [show q 1 = z₀ from hShSub1 p₀ (k : ℝ), hz₀]
              rw [hFix_liftψ q hq ⟨⟨hq.1, hq.2.1, hq.2.2.1⟩, Or.inr (Or.inr hq1)⟩]
              exact sub_add_cancel p₀ (shVec (k : ℝ))
            · exact if_neg hq
          dsimp only [ψ_ext]
          change ((pad3D (liftStrip2D ψ) p₀) 0, (pad3D (liftStrip2D ψ) p₀) 1) = (θ, z₀)
          rw [hpad]
          rfl
        exact ⟨hLid (-(3 / 16)) (by norm_num), hLid (3 / 16) (by norm_num)⟩
      · refine hPA_congr (hPad3D_PA (liftStrip2D ψ) hHomeo_ψ.1 hFix_liftψ 0 1 zero_lt_one) ?_
        intro p hp
        exact hLiftPad ψ p hp.2.2.2
      · refine hPA_congr (hPad3D_PA (liftStrip2D ψ_inv) hHomeo_ψ.2.1 hFix_liftψinv 0 1 zero_lt_one) ?_
        intro p hp
        exact hLiftPad ψ_inv p hp.2.2.2
    · 
      refine ⟨pad3D H_loc_inv, pad3D H_loc, ?_, ?_, ?_, ?_, ?_⟩
      · intro a b hab
        exact ⟨hPad3D_PA H_loc_inv hCone_loc.1.2.1
            (fun q hq hb => (hCone_loc.2.2.1 q hq hb).2) a b hab,
          hPad3D_PA H_loc hCone_loc.1.1
            (fun q hq hb => (hCone_loc.2.2.1 q hq hb).1) a b hab⟩
      · intro p hp1 _
        obtain ⟨hLvl_inv, hBnd_inv⟩ :=
          hPad3D_lvl H_loc_inv hCone_loc.1.2.2.2.1 (fun q hq => (hCone_loc.2.1 q hq).2) p
        obtain ⟨hLvl_fwd, hBnd_fwd⟩ :=
          hPad3D_lvl H_loc hCone_loc.1.2.2.1 (fun q hq => (hCone_loc.2.1 q hq).1) p
        exact ⟨hBnd_inv hp1, hLvl_inv, hBnd_fwd hp1, hLvl_fwd,
          hPad3D_inv H_loc_inv H_loc hCone_loc.1.2.2.2.1 hCone_loc.1.2.2.2.2.2 p,
          hPad3D_inv H_loc H_loc_inv hCone_loc.1.2.2.1 hCone_loc.1.2.2.2.2.1 p⟩
      · intro p
        exact ⟨hPad3D_per H_loc_inv p, hPad3D_per H_loc p⟩
      · intro θ s hs
        have hLidH : ∀ z₀ : ℝ, |z₀| = 3 / 16 →
            pad3D H_loc_inv (BraidClosure.mkR3 θ z₀ s) = BraidClosure.mkR3 θ z₀ s := by
          intro z₀ hz₀
          let p_s : R3 := BraidClosure.mkR3 θ z₀ s
          let k : ℤ := Int.floor (p_s 0 - a₀)
          let q : R3 := p_s - shVec (k : ℝ)
          dsimp only [pad3D]
          by_cases hq : q ∈ stripSlab3 x_L x_R
          · rw [if_pos hq]
            have hq1 : |q 1| = 3 / 16 := by
              rw [show q 1 = z₀ from hShSub1 p_s (k : ℝ), hz₀]
            rw [(hCone_loc.2.2.1 q hq ⟨⟨hq.1, hq.2.1, hq.2.2.1⟩, Or.inr (Or.inr hq1)⟩).2]
            exact sub_add_cancel p_s (shVec (k : ℝ))
          · exact if_neg hq
        exact ⟨hLidH (-(3 / 16)) (by norm_num), hLidH (3 / 16) (by norm_num)⟩
      · intro θ z hz
        refine ⟨?_, ?_⟩
        · let p₀ : R3 := BraidClosure.mkR3 θ z 0
          rw [hLiftPad ψ_inv p₀ ⟨le_rfl, zero_le_one⟩]
          let k : ℤ := Int.floor (p₀ 0 - a₀)
          let q₀ : R3 := p₀ - shVec (k : ℝ)
          dsimp only [pad3D]
          by_cases hq : q₀ ∈ stripSlab3 x_L x_R
          · rw [if_pos hq, if_pos hq]
            change H_loc_inv q₀ + shVec (k : ℝ) = liftStrip2D ψ_inv q₀ + shVec (k : ℝ)
            have hq_mk : q₀ = BraidClosure.mkR3 (θ - (k : ℝ)) z 0 := by
              apply hR3_ext
              · exact hShSub0 p₀ (k : ℝ)
              · exact hShSub1 p₀ (k : ℝ)
              · exact hShSub2 p₀ (k : ℝ)
            have h_rect : (θ - (k : ℝ), z) ∈ zcsRect2D x_L x_R := by
              have h1 : x_L ≤ q₀ 0 := hq.1
              have h2 : q₀ 0 ≤ x_R := hq.2.1
              rw [show q₀ 0 = θ - (k : ℝ) from hShSub0 p₀ (k : ℝ)] at h1 h2
              exact ⟨h1, h2, hz⟩
            have hEnd0 := (hCone_loc.2.2.2 (θ - (k : ℝ), z) h_rect).2.1
            dsimp only at hEnd0
            rw [hq_mk, hEnd0]
          · rw [if_neg hq, if_neg hq]
        · let p₁ : R3 := BraidClosure.mkR3 θ z 1
          let k : ℤ := Int.floor (p₁ 0 - a₀)
          let q₁ : R3 := p₁ - shVec (k : ℝ)
          dsimp only [pad3D]
          by_cases hq : q₁ ∈ stripSlab3 x_L x_R
          · rw [if_pos hq]
            change H_loc_inv q₁ + shVec (k : ℝ) = p₁
            have hq_mk : q₁ = BraidClosure.mkR3 (θ - (k : ℝ)) z 1 := by
              apply hR3_ext
              · exact hShSub0 p₁ (k : ℝ)
              · exact hShSub1 p₁ (k : ℝ)
              · exact hShSub2 p₁ (k : ℝ)
            have h_rect : (θ - (k : ℝ), z) ∈ zcsRect2D x_L x_R := by
              have h1 : x_L ≤ q₁ 0 := hq.1
              have h2 : q₁ 0 ≤ x_R := hq.2.1
              rw [show q₁ 0 = θ - (k : ℝ) from hShSub0 p₁ (k : ℝ)] at h1 h2
              exact ⟨h1, h2, hz⟩
            have hEnd1 := (hCone_loc.2.2.2 (θ - (k : ℝ), z) h_rect).2.2.2
            dsimp only at hEnd1
            rw [hq_mk, hEnd1, ← hq_mk]
            exact sub_add_cancel p₁ (shVec (k : ℝ))
          · exact if_neg hq
    · 
      intro q hq
      have hfl : Int.floor (q.1 - a₀) = 0 := by
        rw [Int.floor_eq_iff]
        push_cast
        exact ⟨by linarith [hq.1], by linarith [hq.2.1]⟩
      have hmem : BraidClosure.mkR3 q.1 q.2 0 ∈ stripSlab3 x_L x_R :=
        ⟨hq.1, hq.2.1, hq.2.2, le_rfl, zero_le_one⟩
      dsimp only [ψ_ext, pad3D]
      rw [show (BraidClosure.mkR3 q.1 q.2 0) 0 = q.1 from rfl, hfl]
      simp only [Int.cast_zero, hShZero, sub_zero, add_zero, if_pos hmem]
      unfold liftStrip2D
      dsimp only
      exact Prod.mk.eta
  · 
    intro ψ_ext ψ_ext_inv φ φ_inv hPL_ψ hConc_ψinv hPL_φ hAlign0
    dsimp only
    let φ_box : ℝ × ℝ → ℝ × ℝ := compStrip2D ψ_ext φ
    let φ_box_inv : ℝ × ℝ → ℝ × ℝ := compStrip2D φ_inv ψ_ext_inv

    have hBox_z : ∀ θ z : ℝ, |z| ≤ 3 / 16 → |(φ_box (θ, z)).2| ≤ 3 / 16 := by
      intro θ z hz
      unfold φ_box compStrip2D
      exact hPL_ψ.1 (φ (θ, z)).1 (φ (θ, z)).2 (hPL_φ.1 θ z hz)
    have hBoxInv_z : ∀ θ z : ℝ, |z| ≤ 3 / 16 → |(φ_box_inv (θ, z)).2| ≤ 3 / 16 := by
      intro θ z hz
      unfold φ_box_inv compStrip2D
      exact hPL_φ.2.1 (ψ_ext_inv (θ, z)).1 (ψ_ext_inv (θ, z)).2 (hPL_ψ.2.1 θ z hz)
    have hBox_left : ∀ θ z : ℝ, |z| ≤ 3 / 16 → φ_box_inv (φ_box (θ, z)) = (θ, z) := by
      intro θ z hz
      unfold φ_box φ_box_inv compStrip2D
      have h1 : ψ_ext_inv (ψ_ext (φ (θ, z))) = φ (θ, z) := by
        simpa only [Prod.mk.eta] using hPL_ψ.2.2.1 (φ (θ, z)).1 (φ (θ, z)).2 (hPL_φ.1 θ z hz)
      rw [h1]
      exact hPL_φ.2.2.1 θ z hz
    have hBox_right : ∀ θ z : ℝ, |z| ≤ 3 / 16 → φ_box (φ_box_inv (θ, z)) = (θ, z) := by
      intro θ z hz
      unfold φ_box φ_box_inv compStrip2D
      have h1 : φ (φ_inv (ψ_ext_inv (θ, z))) = ψ_ext_inv (θ, z) := by
        simpa only [Prod.mk.eta] using
          hPL_φ.2.2.2.1 (ψ_ext_inv (θ, z)).1 (ψ_ext_inv (θ, z)).2 (hPL_ψ.2.1 θ z hz)
      rw [h1]
      exact hPL_ψ.2.2.2.1 θ z hz
    have hBox_per : ∀ θ z : ℝ,
        φ_box (θ + 1, z) = ((φ_box (θ, z)).1 + 1, (φ_box (θ, z)).2) := by
      intro θ z
      unfold φ_box compStrip2D
      rw [hPL_φ.2.2.2.2.1 θ z, hPL_ψ.2.2.2.2.1 (φ (θ, z)).1 (φ (θ, z)).2]
    have hBox_lids : ∀ θ : ℝ,
        φ_box (θ, -(3 / 16)) = (θ, -(3 / 16)) ∧ φ_box (θ, 3 / 16) = (θ, 3 / 16) := by
      intro θ
      unfold φ_box compStrip2D
      rw [(hPL_φ.2.2.2.2.2.2.1 θ).1, (hPL_ψ.2.2.2.2.2.2.1 θ).1,
          (hPL_φ.2.2.2.2.2.2.1 θ).2, (hPL_ψ.2.2.2.2.2.2.1 θ).2]
      exact ⟨rfl, rfl⟩

    have hLiftPer : ∀ {g : ℝ × ℝ → ℝ × ℝ},
        (∀ θ z : ℝ, g (θ + 1, z) = ((g (θ, z)).1 + 1, (g (θ, z)).2)) →
        ∀ p : R3, liftStrip2D g (p + e₀) = liftStrip2D g p + e₀ := by
      intro g hPer p
      unfold liftStrip2D
      rw [show (p + e₀) 0 = p 0 + 1 from rfl, hShAdd1, hShAdd2, hPer (p 0) (p 1)]
      apply hR3_ext
      · rfl
      · change (g (p 0, p 1)).2 = (g (p 0, p 1)).2 + 0; ring
      · change p 2 = p 2 + 0; ring

    have hLiftComp : ∀ (f g : ℝ × ℝ → ℝ × ℝ) (p : R3),
        liftStrip2D (compStrip2D f g) p = liftStrip2D f (liftStrip2D g p) := by
      intro f g p
      unfold liftStrip2D compStrip2D
      dsimp only
      rw [hMk0, hMk1, hMk2, Prod.mk.eta]

    have hCompSlabPA : ∀ {f g : ℝ × ℝ → ℝ × ℝ},
        IsPiecewiseAffineMapOn (stripSlab3 0 1) (liftStrip2D f) →
        (∀ θ z : ℝ, f (θ + 1, z) = ((f (θ, z)).1 + 1, (f (θ, z)).2)) →
        IsPiecewiseAffineMapOn (stripSlab3 0 1) (liftStrip2D g) →
        (∀ θ z : ℝ, |z| ≤ 3 / 16 → |(g (θ, z)).2| ≤ 3 / 16) →
        IsPiecewiseAffineMapOn (stripSlab3 0 1) (liftStrip2D (compStrip2D f g)) := by
      intro f g hPA_f hPer_f hPA_g hZ_g
      obtain ⟨M, hM_pos, hMaps_g⟩ := hMapsToSlab zero_lt_one hPA_g.1
        (fun p hp => ⟨hZ_g (p 0) (p 1) hp.2.2.1, hp.2.2.2⟩)
      have hPA_fM : IsPiecewiseAffineMapOn (stripSlab3 (-M) M) (liftStrip2D f) :=
        hSlabUpg 0 (liftStrip2D f) (by simpa only [zero_add] using hPA_f)
          (hLiftPer hPer_f) (-M) M (by linarith)
      have hPA_raw := hPAOpen.2.1 (stripSlab3 0 1) (stripSlab3 (-M) M)
        (liftStrip2D g) (liftStrip2D f)
        (hComp_slab 0 1) (hComp_slab (-M) M) hMaps_g hPA_g hPA_fM
      exact hPA_congr hPA_raw (fun p _ => hLiftComp f g p)

    have hPA_box : IsPiecewiseAffineMapOn (stripSlab3 0 1) (liftStrip2D φ_box) :=
      hCompSlabPA hPL_ψ.2.2.2.2.2.2.2.1 hPL_ψ.2.2.2.2.1 hPL_φ.2.2.2.2.2.2.2.1 hPL_φ.1
    have hPA_box_inv : IsPiecewiseAffineMapOn (stripSlab3 0 1) (liftStrip2D φ_box_inv) :=
      hCompSlabPA hPL_φ.2.2.2.2.2.2.2.2 hPL_φ.2.2.2.2.2.1 hPL_ψ.2.2.2.2.2.2.2.2 hPL_ψ.2.1

    have hSide0 : ∀ z : ℝ, |z| ≤ 3 / 16 → φ_box (0, z) = (0, z) := hAlign0
    have hSide1 : ∀ z : ℝ, |z| ≤ 3 / 16 → φ_box (1, z) = (1, z) := by
      intro z hz
      have h1 : (1 : ℝ) = 0 + 1 := by ring
      rw [h1, hBox_per 0 z, hSide0 z hz]

    have hBdry01 : ∀ u ∈ zcsRectBdry2D 0 1, φ_box u = u := by
      intro u hu
      have hz : |u.2| ≤ 3 / 16 := hu.1.2.2
      rcases hu.2 with hu0 | hu1 | hu2
      · rw [← Prod.mk.eta (p := u), hu0]
        exact hSide0 u.2 hz
      · rw [← Prod.mk.eta (p := u), hu1]
        exact hSide1 u.2 hz
      · rw [← Prod.mk.eta (p := u)]
        rcases le_or_gt 0 u.2 with hge | hlt
        · have heq : u.2 = 3 / 16 := by linarith [abs_of_nonneg hge]
          rw [heq]
          exact (hBox_lids u.1).2
        · have heq : u.2 = -(3 / 16) := by linarith [abs_of_neg hlt]
          rw [heq]
          exact (hBox_lids u.1).1

    have hSide0_inv : ∀ z : ℝ, |z| ≤ 3 / 16 → φ_box_inv (0, z) = (0, z) := by
      intro z hz
      calc φ_box_inv (0, z) = φ_box_inv (φ_box (0, z)) := by rw [hSide0 z hz]
        _ = (0, z) := hBox_left 0 z hz
    have hSide1_inv : ∀ z : ℝ, |z| ≤ 3 / 16 → φ_box_inv (1, z) = (1, z) := by
      intro z hz
      calc φ_box_inv (1, z) = φ_box_inv (φ_box (1, z)) := by rw [hSide1 z hz]
        _ = (1, z) := hBox_left 1 z hz

    have hTrap01 : ∀ {g g_inv : ℝ × ℝ → ℝ × ℝ},
        ContinuousOn (liftStrip2D g) (stripSlab3 0 1) →
        (∀ θ z : ℝ, |z| ≤ 3 / 16 → |(g (θ, z)).2| ≤ 3 / 16) →
        (∀ θ z : ℝ, |z| ≤ 3 / 16 → g_inv (g (θ, z)) = (θ, z)) →
        (∀ z : ℝ, |z| ≤ 3 / 16 → g (0, z) = (0, z)) →
        (∀ z : ℝ, |z| ≤ 3 / 16 → g (1, z) = (1, z)) →
        Set.MapsTo (liftStrip2D g) (stripSlab3 0 1) (stripSlab3 0 1) := by
      intro g g_inv hCont hZ hLeft hS0 hS1 p hp
      let θ₀ : ℝ := p 0
      let z : ℝ := p 1
      have hθ0 : 0 ≤ θ₀ := hp.1
      have hθ1 : θ₀ ≤ 1 := hp.2.1
      have hz : |z| ≤ 3 / 16 := hp.2.2.1
      let ι : ℝ → R3 := fun t => BraidClosure.mkR3 t z 0
      have hCont_ι : Continuous ι := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
        fin_cases i <;> dsimp [ι, BraidClosure.mkR3]
        · exact continuous_id
        · exact continuous_const
        · exact continuous_const
      have hMaps_ι : Set.MapsTo ι (Set.Icc (0 : ℝ) 1) (stripSlab3 0 1) :=
        fun _ ht => ⟨ht.1, ht.2, hz, le_rfl, zero_le_one⟩
      let f : ℝ → ℝ := fun t => (g (t, z)).1
      have hCont_f : ContinuousOn f (Set.Icc (0 : ℝ) 1) :=
        (hCont_coord 0).comp_continuousOn (hCont.comp hCont_ι.continuousOn hMaps_ι)
      have hf0 : f 0 = 0 := by dsimp only [f]; rw [hS0 z hz]
      have hf1 : f 1 = 1 := by dsimp only [f]; rw [hS1 z hz]
      have hPin : ∀ c t : ℝ, (∀ w : ℝ, |w| ≤ 3 / 16 → g (c, w) = (c, w)) → f t = c → t = c := by
        intro c t hSc hft
        let w : ℝ := (g (t, z)).2
        have hw : |w| ≤ 3 / 16 := hZ t z hz
        have hgt : g (t, z) = g (c, w) := by
          rw [hSc w hw]
          exact Prod.ext hft rfl
        have hEq : (t, z) = (c, w) := by
          calc (t, z) = g_inv (g (t, z)) := (hLeft t z hz).symm
            _ = g_inv (g (c, w)) := by rw [hgt]
            _ = (c, w) := hLeft c w hw
        exact congrArg Prod.fst hEq
      have hlo : 0 ≤ f θ₀ := by
        by_contra hlt
        push_neg at hlt
        have hCont_sub : ContinuousOn f (Set.Icc θ₀ 1) :=
          hCont_f.mono (Set.Icc_subset_Icc hθ0 le_rfl)
        have h0_mem : (0 : ℝ) ∈ Set.Icc (f θ₀) (f 1) :=
          ⟨le_of_lt hlt, by rw [hf1]; exact zero_le_one⟩
        obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hθ1 hCont_sub h0_mem
        have hc0 : c = 0 := hPin 0 c hS0 hfc
        have hθ_eq0 : θ₀ = 0 := le_antisymm (hc0 ▸ hc.1) hθ0
        rw [hθ_eq0, hf0] at hlt
        exact lt_irrefl 0 hlt
      have hhi : f θ₀ ≤ 1 := by
        by_contra hgt
        push_neg at hgt
        have hCont_sub : ContinuousOn f (Set.Icc 0 θ₀) :=
          hCont_f.mono (Set.Icc_subset_Icc le_rfl hθ1)
        have h1_mem : (1 : ℝ) ∈ Set.Icc (f 0) (f θ₀) :=
          ⟨by rw [hf0]; exact zero_le_one, le_of_lt hgt⟩
        obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hθ0 hCont_sub h1_mem
        have hc1 : c = 1 := hPin 1 c hS1 hfc
        have hθ_eq1 : θ₀ = 1 := le_antisymm hθ1 (hc1 ▸ hc.2)
        rw [hθ_eq1, hf1] at hgt
        exact lt_irrefl 1 hgt
      exact ⟨hlo, hhi, hZ θ₀ z hz, hp.2.2.2.1, hp.2.2.2.2⟩

    have hHomeo01 : IsPLHomeoOn (stripSlab3 0 1) (stripSlab3 0 1)
        (liftStrip2D φ_box) (liftStrip2D φ_box_inv) := by
      refine ⟨hPA_box, hPA_box_inv,
        hTrap01 hPA_box.1 hBox_z hBox_left hSide0 hSide1,
        hTrap01 hPA_box_inv.1 hBoxInv_z hBox_right hSide0_inv hSide1_inv,
        ?_, ?_⟩
      · intro x hx
        rw [← hLiftComp φ_box_inv φ_box x]
        unfold liftStrip2D compStrip2D
        dsimp only
        rw [hBox_left (x 0) (x 1) hx.2.2.1]
        exact hMkEta x
      · intro y hy
        rw [← hLiftComp φ_box φ_box_inv y]
        unfold liftStrip2D compStrip2D
        dsimp only
        rw [hBox_right (y 0) (y 1) hy.2.2.1]
        exact hMkEta y

    refine ⟨hHomeo01, hBdry01, ?_⟩
    intro H_01 H_01_inv hCone01
    obtain ⟨H_ai, H_ai_inv, hPA_ai, hDom_ai, hPer_ai, hLids_ai, hEnds_ai⟩ := hConc_ψinv

    let extUnit3D : (R3 → R3) → R3 → R3 := fun K p =>
      if |p 1| ≤ 3 / 16 ∧ p 2 ∈ Set.Icc (0 : ℝ) 1 then
        let k : ℤ := Int.floor (p 0)
        K (p - shVec (k : ℝ)) + shVec (k : ℝ)
      else p

    have hExt_per : ∀ (K : R3 → R3) (p : R3),
        extUnit3D K (p + e₀) = extUnit3D K p + e₀ := by
      intro K p
      have hp1 : |(p + e₀) 1| = |p 1| := by rw [hShAdd1]
      have hp2 : (p + e₀) 2 = p 2 := hShAdd2 p 1
      have hfl : Int.floor ((p + e₀) 0) = Int.floor (p 0) + 1 := Int.floor_add_one (p 0)
      let k : ℤ := Int.floor (p 0)
      have hq_eq : (p + e₀) - shVec (((k + 1 : ℤ) : ℝ)) = p - shVec (k : ℝ) := by
        apply hR3_ext
        · change (p 0 + 1) - (((k + 1 : ℤ) : ℝ)) = p 0 - (k : ℝ); push_cast; ring
        · change (p 1 + 0) - 0 = p 1 - 0; ring
        · change (p 2 + 0) - 0 = p 2 - 0; ring
      dsimp only [extUnit3D]
      rw [hp1, hp2]
      by_cases hdom : |p 1| ≤ 3 / 16 ∧ p 2 ∈ Set.Icc (0 : ℝ) 1
      · rw [if_pos hdom, if_pos hdom, hfl]
        dsimp only
        rw [hq_eq]
        apply hR3_ext
        · change (K (p - shVec (k : ℝ))) 0 + (((k + 1 : ℤ) : ℝ)) =
            ((K (p - shVec (k : ℝ))) 0 + (k : ℝ)) + 1
          push_cast; ring
        · change (K (p - shVec (k : ℝ))) 1 + 0 = ((K (p - shVec (k : ℝ))) 1 + 0) + 0; ring
        · change (K (p - shVec (k : ℝ))) 2 + 0 = ((K (p - shVec (k : ℝ))) 2 + 0) + 0; ring
      · rw [if_neg hdom, if_neg hdom]

    have hExt_PA : ∀ (K : R3 → R3),
        IsPiecewiseAffineMapOn (stripSlab3 0 1) K →
        (∀ q ∈ stripSlab3 0 1, (q 0, q 1) ∈ zcsRectBdry2D 0 1 → K q = q) →
        ∀ a b : ℝ, a < b → IsPiecewiseAffineMapOn (stripSlab3 a b) (extUnit3D K) := by
      intro K hPA_K hFix_K
      have hEq01 : Set.EqOn (extUnit3D K) K (stripSlab3 0 1) := by
        intro p hp
        have hdom : |p 1| ≤ 3 / 16 ∧ p 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.2.2.1, hp.2.2.2⟩
        dsimp only [extUnit3D]
        rw [if_pos hdom]
        rcases lt_or_eq_of_le hp.2.1 with hlt | heq
        · have hfl : Int.floor (p 0) = 0 := by
            rw [Int.floor_eq_iff]
            push_cast
            exact ⟨hp.1, by linarith⟩
          rw [hfl]
          simp only [Int.cast_zero, hShZero, sub_zero, add_zero]
        · have hfl : Int.floor (p 0) = 1 := by rw [heq, Int.floor_one]
          rw [hfl]
          let q : R3 := p - shVec ((1 : ℤ) : ℝ)
          have hq0 : q 0 = 0 := by
            dsimp only [q]; rw [hShSub0, heq]; push_cast; ring
          have hq : q ∈ stripSlab3 0 1 := by
            refine ⟨le_of_eq hq0.symm, by linarith, ?_, ?_⟩
            · dsimp only [q]; rw [hShSub1]; exact hp.2.2.1
            · dsimp only [q]; rw [hShSub2]; exact hp.2.2.2
          have hKq : K q = q := hFix_K q hq ⟨⟨hq.1, hq.2.1, hq.2.2.1⟩, Or.inl hq0⟩
          have hKp : K p = p := hFix_K p hp ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, Or.inr (Or.inl heq)⟩
          change K q + shVec ((1 : ℤ) : ℝ) = K p
          rw [hKq, sub_add_cancel p _, hKp]
      have hPA01 : IsPiecewiseAffineMapOn (stripSlab3 0 (0 + 1)) (extUnit3D K) := by
        simpa only [zero_add] using hPA_congr hPA_K hEq01
      exact hSlabUpg 0 (extUnit3D K) hPA01 (hExt_per K)

    have hExt_props : ∀ (K K_inv : R3 → R3),
        Set.MapsTo K (stripSlab3 0 1) (stripSlab3 0 1) →
        (∀ q ∈ stripSlab3 0 1, (K q) 2 = q 2) →
        (∀ q ∈ stripSlab3 0 1, K_inv (K q) = q) →
        (∀ r ∈ stripSlab3 0 1, (r 0, r 1) ∈ zcsRectBdry2D 0 1 → K_inv r = r) →
        ∀ p : R3, |p 1| ≤ 3 / 16 → p 2 ∈ Set.Icc (0 : ℝ) 1 →
          |(extUnit3D K p) 1| ≤ 3 / 16 ∧
          (extUnit3D K p) 2 = p 2 ∧
          extUnit3D K_inv (extUnit3D K p) = p := by
      intro K K_inv hMaps_K hLvl_K hLeft_K hFix_Kinv p hp1 hp2
      have hdom : |p 1| ≤ 3 / 16 ∧ p 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨hp1, hp2⟩
      let k : ℤ := Int.floor (p 0)
      let q : R3 := p - shVec (k : ℝ)
      have hq0_lo : 0 ≤ q 0 := by
        dsimp only [q]; rw [hShSub0]; linarith [Int.floor_le (p 0)]
      have hq0_lt : q 0 < 1 := by
        dsimp only [q]; rw [hShSub0]; linarith [Int.lt_floor_add_one (p 0)]
      have hq : q ∈ stripSlab3 0 1 := by
        refine ⟨hq0_lo, le_of_lt hq0_lt, ?_, ?_⟩
        · dsimp only [q]; rw [hShSub1]; exact hp1
        · dsimp only [q]; rw [hShSub2]; exact hp2
      have hKq : K q ∈ stripSlab3 0 1 := hMaps_K hq
      have hKq0_lt : (K q) 0 < 1 := by
        rcases lt_or_eq_of_le hKq.2.1 with hlt | heq
        · exact hlt
        · exfalso
          have hFix := hFix_Kinv (K q) hKq ⟨⟨hKq.1, hKq.2.1, hKq.2.2.1⟩, Or.inr (Or.inl heq)⟩
          have hLeft := hLeft_K q hq
          have hq_eq : q = K q := hLeft.symm.trans hFix
          have hq0_eq1 : q 0 = 1 := by rw [hq_eq, heq]
          linarith
      have hOut_eq : extUnit3D K p = K q + shVec (k : ℝ) := by
        dsimp only [extUnit3D]
        exact if_pos hdom
      have hOut_1 : |(extUnit3D K p) 1| ≤ 3 / 16 := by
        rw [hOut_eq, hShAdd1]
        exact hKq.2.2.1
      have hOut_2 : (extUnit3D K p) 2 = p 2 := by
        rw [hOut_eq, hShAdd2, hLvl_K q hq]
        exact hShSub2 p (k : ℝ)
      refine ⟨hOut_1, hOut_2, ?_⟩
      have hdom_out : |(extUnit3D K p) 1| ≤ 3 / 16 ∧ (extUnit3D K p) 2 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨hOut_1, hOut_2 ▸ hp2⟩
      have hfl_out : Int.floor ((extUnit3D K p) 0) = k := by
        rw [hOut_eq, hShAdd0, Int.floor_eq_iff]
        exact ⟨by linarith [hKq.1], by linarith [hKq0_lt]⟩
      dsimp only [extUnit3D] at *
      rw [if_pos hdom_out, hfl_out]
      rw [if_pos hdom]
      rw [add_sub_cancel_right (K q) (shVec (k : ℝ)), hLeft_K q hq]
      exact sub_add_cancel p (shVec (k : ℝ))

    let H_box : R3 → R3 := extUnit3D H_01
    let H_box_inv : R3 → R3 := extUnit3D H_01_inv
    have hPA_Hbox := hExt_PA H_01 hCone01.1.1 (fun q hq hb => (hCone01.2.2.1 q hq hb).1)
    have hPA_Hbox_inv := hExt_PA H_01_inv hCone01.1.2.1 (fun q hq hb => (hCone01.2.2.1 q hq hb).2)
    have hProps_fwd := hExt_props H_01 H_01_inv hCone01.1.2.2.1
      (fun q hq => (hCone01.2.1 q hq).1) hCone01.1.2.2.2.2.1
      (fun r hr hb => (hCone01.2.2.1 r hr hb).2)
    have hProps_inv := hExt_props H_01_inv H_01 hCone01.1.2.2.2.1
      (fun q hq => (hCone01.2.1 q hq).2) hCone01.1.2.2.2.2.2
      (fun r hr hb => (hCone01.2.2.1 r hr hb).1)

    refine ⟨fun p => H_ai (H_box p), fun p => H_box_inv (H_ai_inv p), ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      refine ⟨?_, ?_⟩
      · obtain ⟨M₁, hM₁, hMaps₁⟩ := hMapsToSlab hab (hPA_Hbox a b hab).1
          (fun p hp => ⟨(hProps_fwd p hp.2.2.1 hp.2.2.2).1,
            (hProps_fwd p hp.2.2.1 hp.2.2.2).2.1 ▸ hp.2.2.2⟩)
        exact hPAOpen.2.1 (stripSlab3 a b) (stripSlab3 (-M₁) M₁) H_box H_ai
          (hComp_slab a b) (hComp_slab (-M₁) M₁) hMaps₁
          (hPA_Hbox a b hab) (hPA_ai (-M₁) M₁ (by linarith)).1
      · obtain ⟨M₂, hM₂, hMaps₂⟩ := hMapsToSlab hab (hPA_ai a b hab).2.1
          (fun p hp => ⟨(hDom_ai p hp.2.2.1 hp.2.2.2).2.2.1,
            (hDom_ai p hp.2.2.1 hp.2.2.2).2.2.2.1 ▸ hp.2.2.2⟩)
        exact hPAOpen.2.1 (stripSlab3 a b) (stripSlab3 (-M₂) M₂) H_ai_inv H_box_inv
          (hComp_slab a b) (hComp_slab (-M₂) M₂) hMaps₂
          (hPA_ai a b hab).2 (hPA_Hbox_inv (-M₂) M₂ (by linarith))
    · intro p hp1 hp2
      obtain ⟨hb1, hb2, hb_left⟩ := hProps_fwd p hp1 hp2
      obtain ⟨hai1, hai2, _, _, hai_left, _⟩ := hDom_ai (H_box p) hb1 (hb2 ▸ hp2)
      obtain ⟨_, _, hai_inv1, hai_inv2, _, hai_right⟩ := hDom_ai p hp1 hp2
      obtain ⟨hbinv1, hbinv2, hb_right⟩ := hProps_inv (H_ai_inv p) hai_inv1 (hai_inv2 ▸ hp2)
      refine ⟨hai1, hai2.trans hb2, hbinv1, hbinv2.trans hai_inv2, ?_, ?_⟩
      · dsimp only
        rw [hai_left]
        exact hb_left
      · dsimp only [H_box, H_box_inv]
        rw [hb_right, hai_right]
    · intro p
      dsimp only [H_box, H_box_inv, e₀]
      refine ⟨?_, ?_⟩
      · have h1 : extUnit3D H_01 (p + BraidClosure.mkR3 1 0 0) =
            extUnit3D H_01 p + BraidClosure.mkR3 1 0 0 := hExt_per H_01 p
        rw [h1, (hPer_ai (extUnit3D H_01 p)).1]
      · have h2 : extUnit3D H_01_inv (H_ai_inv p + BraidClosure.mkR3 1 0 0) =
            extUnit3D H_01_inv (H_ai_inv p) + BraidClosure.mkR3 1 0 0 :=
          hExt_per H_01_inv (H_ai_inv p)
        rw [(hPer_ai p).2, h2]
    · intro θ s hs
      have hBoxLid : ∀ z₀ : ℝ, |z₀| = 3 / 16 →
          H_box (BraidClosure.mkR3 θ z₀ s) = BraidClosure.mkR3 θ z₀ s := by
        intro z₀ hz₀
        let p_s : R3 := BraidClosure.mkR3 θ z₀ s
        have hdom : |p_s 1| ≤ 3 / 16 ∧ p_s 2 ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_of_eq hz₀, hs⟩
        let k : ℤ := Int.floor (p_s 0)
        let q : R3 := p_s - shVec (k : ℝ)
        have hq0_lo : 0 ≤ q 0 := by
          dsimp only [q]; rw [hShSub0]; linarith [Int.floor_le (p_s 0)]
        have hq0_lt : q 0 < 1 := by
          dsimp only [q]; rw [hShSub0]; linarith [Int.lt_floor_add_one (p_s 0)]
        have hq1 : |q 1| = 3 / 16 := by
          dsimp only [q]; rw [hShSub1]; exact hz₀
        have hq : q ∈ stripSlab3 0 1 := by
          refine ⟨hq0_lo, le_of_lt hq0_lt, le_of_eq hq1, ?_⟩
          dsimp only [q]; rw [hShSub2]; exact hs
        dsimp only [H_box, extUnit3D]
        rw [if_pos hdom]
        rw [(hCone01.2.2.1 q hq ⟨⟨hq.1, hq.2.1, hq.2.2.1⟩, Or.inr (Or.inr hq1)⟩).1]
        exact sub_add_cancel p_s (shVec (k : ℝ))
      dsimp only
      exact ⟨by rw [hBoxLid (-(3 / 16)) (by norm_num), (hLids_ai θ s hs).1],
        by rw [hBoxLid (3 / 16) (by norm_num), (hLids_ai θ s hs).2]⟩
    · intro θ z hz
      dsimp only
      refine ⟨?_, ?_⟩
      · let p₀ : R3 := BraidClosure.mkR3 θ z 0
        have hdom : |p₀ 1| ≤ 3 / 16 ∧ p₀ 2 ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨hz, le_rfl, zero_le_one⟩
        let k : ℤ := Int.floor θ
        let q₀ : R3 := BraidClosure.mkR3 (θ - (k : ℝ)) z 0
        have hq₀_eq : p₀ - shVec (k : ℝ) = q₀ := by
          apply hR3_ext
          · exact hShSub0 p₀ (k : ℝ)
          · exact hShSub1 p₀ (k : ℝ)
          · exact hShSub2 p₀ (k : ℝ)
        have h_rect : (θ - (k : ℝ), z) ∈ zcsRect2D 0 1 :=
          ⟨by linarith [Int.floor_le θ], by linarith [Int.lt_floor_add_one θ], hz⟩
        have hBox_p0 : H_box p₀ = liftStrip2D φ_box p₀ := by
          dsimp only [H_box, extUnit3D]
          rw [if_pos hdom]
          change H_01 (p₀ - shVec (k : ℝ)) + shVec (k : ℝ) = liftStrip2D φ_box p₀
          rw [hq₀_eq, (hCone01.2.2.2 (θ - (k : ℝ), z) h_rect).1,
            ← hShiftEquivZ (hLiftPer hBox_per) k q₀, ← hq₀_eq, sub_add_cancel]
        rw [hBox_p0]
        have hLift_mk : liftStrip2D φ_box p₀ =
            BraidClosure.mkR3 (φ_box (θ, z)).1 (φ_box (θ, z)).2 0 := rfl
        rw [hLift_mk, (hEnds_ai (φ_box (θ, z)).1 (φ_box (θ, z)).2 (hBox_z θ z hz)).1]
        unfold liftStrip2D φ_box compStrip2D
        dsimp only
        rw [hMk0, hMk1, hMk2, Prod.mk.eta,
          hPL_ψ.2.2.1 (φ (θ, z)).1 (φ (θ, z)).2 (hPL_φ.1 θ z hz)]
        rfl
      · let p₁ : R3 := BraidClosure.mkR3 θ z 1
        have hdom : |p₁ 1| ≤ 3 / 16 ∧ p₁ 2 ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨hz, zero_le_one, le_rfl⟩
        let k : ℤ := Int.floor θ
        let q₁ : R3 := BraidClosure.mkR3 (θ - (k : ℝ)) z 1
        have hq₁_eq : p₁ - shVec (k : ℝ) = q₁ := by
          apply hR3_ext
          · exact hShSub0 p₁ (k : ℝ)
          · exact hShSub1 p₁ (k : ℝ)
          · exact hShSub2 p₁ (k : ℝ)
        have h_rect : (θ - (k : ℝ), z) ∈ zcsRect2D 0 1 :=
          ⟨by linarith [Int.floor_le θ], by linarith [Int.lt_floor_add_one θ], hz⟩
        have hBox_p1 : H_box p₁ = p₁ := by
          dsimp only [H_box, extUnit3D]
          rw [if_pos hdom]
          change H_01 (p₁ - shVec (k : ℝ)) + shVec (k : ℝ) = p₁
          have hEnd1 := (hCone01.2.2.2 (θ - (k : ℝ), z) h_rect).2.2.1
          dsimp only at hEnd1
          rw [hq₁_eq, hEnd1]
          change q₁ + shVec (k : ℝ) = p₁
          rw [← hq₁_eq]
          exact sub_add_cancel p₁ (shVec (k : ℝ))
        rw [hBox_p1]
        exact (hEnds_ai θ z hz).2


theorem zero_crossing_strip_align_and_box_cone : PAOpenAndSubPartitionProp →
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
    ∀ (a_star : ℝ) (φ φ_inv : ℝ × ℝ → ℝ × ℝ) (ts : List ℝ),
      IsZEquivStripPL2D φ φ_inv →
      IsTransverseStripTrace a_star φ ts →
      traceGridCrossings a_star φ ts = 0 →
      IsZEquivStripConcordant φ φ_inv :=
by
  intro hPAOpen hWind hMeisters _hAffPA _hSmulPA _hLatPA _hMkPA a_star φ φ_inv ts hPL hTrans hZero
  obtain ⟨_ha, hlen, h0_ts, hL_ts, hmono_ts, haff_ts, _hgrid_ts⟩ := hTrans
  obtain ⟨x_L, x_R, hxL_lo, hxL_neg, hxR_pos, hxR_hi, hSplit⟩ :=
    zero_crossing_chain_and_rect_split hWind hMeisters a_star φ φ_inv ts hPL
      ⟨_ha, hlen, h0_ts, hL_ts, hmono_ts, haff_ts, _hgrid_ts⟩ hZero
  let V_list : List (ℝ × ℝ) := ts.map (stripMeridianPt φ)
  let Z_list : List (ℝ × ℝ) := ts.map (fun t => (0, -(3 / 16) + (3 / 8) * t))
  obtain ⟨tris_VL, tris_VR, hSimp_VL, hSimp_VR, hTri_VL, hTri_VR, hCl_VL, hCl_VR, hUnion_V, hInter_V⟩ :=
    hSplit V_list (by simp [V_list])
  obtain ⟨tris_ZL, tris_ZR, hSimp_ZL, hSimp_ZR, hTri_ZL, hTri_ZR, hCl_ZL, hCl_ZR, hUnion_Z, hInter_Z⟩ :=
    hSplit Z_list (by simp [Z_list])
  have hts0 : 0 < ts.length := by omega
  have htsL : ts.length - 1 < ts.length := by omega
  have hV_len : 2 ≤ V_list.length := by simp [V_list]; omega
  have hVZ_len : V_list.length = Z_list.length := by simp [V_list, Z_list]
  have hEnds : ∀ (h10 : 0 < V_list.length) (h1L : V_list.length - 1 < V_list.length)
      (h20 : 0 < Z_list.length) (h2L : Z_list.length - 1 < Z_list.length),
      V_list[0]'h10 = (0, -(3 / 16)) ∧
      V_list[V_list.length - 1]'h1L = (0, 3 / 16) ∧
      Z_list[0]'h20 = (0, -(3 / 16)) ∧
      Z_list[Z_list.length - 1]'h2L = (0, 3 / 16) := by
    intro h10 h1L h20 h2L
    have hV0_idx : ts[0]'hts0 = 0 := h0_ts hts0
    have hVL_idx : ts[V_list.length - 1]'(by simpa [V_list] using h1L) = 1 := by
      simp only [V_list, List.length_map]
      exact hL_ts htsL
    have hZL_idx : ts[Z_list.length - 1]'(by simpa [Z_list] using h2L) = 1 := by
      simp only [Z_list, List.length_map]
      exact hL_ts htsL
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [V_list, List.getElem_map, hV0_idx, stripMeridianPt]
      rw [show (-(3 / 16 : ℝ) + (3 / 8) * 0) = -(3 / 16) by ring]
      exact (hPL.2.2.2.2.2.2.1 0).1
    · simp only [V_list, List.getElem_map]
      rw [hVL_idx]
      unfold stripMeridianPt
      rw [show (-(3 / 16 : ℝ) + (3 / 8) * 1) = 3 / 16 by ring]
      exact (hPL.2.2.2.2.2.2.1 0).2
    · simp only [Z_list, List.getElem_map, hV0_idx]
      ext <;> ring
    · simp only [Z_list, List.getElem_map]
      rw [hZL_idx]
      ext <;> ring
  obtain ⟨ψ_align, ψ_align_inv, hHomeo_align, hBdry_align, hSeg_align⟩ :=
    parabola_prism_pair_and_rect_align_homeo hPAOpen hMeisters x_L x_R V_list Z_list
      tris_VL tris_VR tris_ZL tris_ZR hxL_neg hxR_pos hV_len hVZ_len hEnds
      hSimp_VL hSimp_VR hSimp_ZL hSimp_ZR hTri_VL hTri_VR hTri_ZL hTri_ZR
      hCl_VL hCl_VR hCl_ZL hCl_ZR hUnion_V hUnion_Z hInter_V hInter_Z
  have hxLR : x_L < x_R := by linarith
  obtain ⟨H_loc, H_loc_inv, hCone_loc⟩ :=
    rect_slab_alexander_cone_homeo hPAOpen x_L x_R ψ_align ψ_align_inv hxLR hHomeo_align
      (fun u hu => (hBdry_align u hu).1)
  obtain ⟨hPadSub, hTrapUnit⟩ := periodic_subslab_pad_and_unit_box_trapping hPAOpen
  obtain ⟨ψ_ext, ψ_ext_inv, hPL_ψext, hConc_ψinv, hEval_rect⟩ :=
    hPadSub (a_star - 1) x_L x_R ψ_align ψ_align_inv H_loc H_loc_inv
      hxL_lo hxLR (by linarith [hxR_hi]) hHomeo_align hBdry_align hCone_loc
  have hAlign0 : ∀ z : ℝ, |z| ≤ 3 / 16 → ψ_ext (φ (0, z)) = (0, z) := by
    intro z hz
    rcases abs_le.mp hz with ⟨hz_lo, hz_hi⟩
    let t : ℝ := (z + 3 / 16) / (3 / 8)
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith
    have ht1 : t ≤ 1 := by dsimp only [t]; linarith
    have hzt : -(3 / 16 : ℝ) + (3 / 8) * t = z := by dsimp only [t]; ring
    have hCover : ∀ (m : ℕ) (hm : m < ts.length), 0 < m →
        t ∈ Set.Icc (ts[0]'hts0) (ts[m]'hm) →
        ∃ (k : ℕ) (hk : k + 1 < ts.length) (α : ℝ),
          α ∈ Set.Icc (0 : ℝ) 1 ∧
          t = (1 - α) * (ts[k]'(Nat.lt_of_succ_lt hk)) + α * (ts[k + 1]'hk) := by
      intro m
      induction m with
      | zero =>
        intro _ hpos
        omega
      | succ m ih =>
        intro hm1 _ ht_mem
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · have hlt : ts[0]'hts0 < ts[1]'hm1 := hmono_ts 0 hm1
          let α : ℝ := (t - ts[0]'hts0) / (ts[1]'hm1 - ts[0]'hts0)
          have hden : (0 : ℝ) < ts[1]'hm1 - ts[0]'hts0 := sub_pos.mpr hlt
          refine ⟨0, hm1, α, ⟨div_nonneg (sub_nonneg.mpr ht_mem.1) (le_of_lt hden),
            (div_le_one hden).mpr (sub_le_sub_right ht_mem.2 _)⟩, ?_⟩
          dsimp only [α]
          have hne : ts[1]'hm1 - ts[0]'hts0 ≠ 0 := ne_of_gt hden
          field_simp [hne]
          ring
        · have hm_lt : m < ts.length := Nat.lt_of_succ_lt hm1
          rcases le_or_gt t (ts[m]'hm_lt) with hle | hgt
          · exact ih hm_lt hm_pos ⟨ht_mem.1, hle⟩
          · have hlt : ts[m]'hm_lt < ts[m + 1]'hm1 := hmono_ts m hm1
            let α : ℝ := (t - ts[m]'hm_lt) / (ts[m + 1]'hm1 - ts[m]'hm_lt)
            have hden : (0 : ℝ) < ts[m + 1]'hm1 - ts[m]'hm_lt := sub_pos.mpr hlt
            refine ⟨m, hm1, α, ⟨div_nonneg (sub_nonneg.mpr (le_of_lt hgt)) (le_of_lt hden),
              (div_le_one hden).mpr (sub_le_sub_right ht_mem.2 _)⟩, ?_⟩
            dsimp only [α]
            have hne : ts[m + 1]'hm1 - ts[m]'hm_lt ≠ 0 := ne_of_gt hden
            field_simp [hne]
            ring
    have ht_in_ts : t ∈ Set.Icc (ts[0]'hts0) (ts[ts.length - 1]'htsL) := by
      rw [h0_ts hts0, hL_ts htsL]
      exact ⟨ht0, ht1⟩
    obtain ⟨k, hk, α, hα, ht_eq⟩ := hCover (ts.length - 1) htsL (by omega) ht_in_ts
    have hk_V1 : k + 1 < V_list.length := by simp [V_list, hk]
    have hk_Z1 : k + 1 < Z_list.length := by simp [Z_list, hk]
    have hφ_eq : φ (0, z) =
        (1 - α) • (V_list[k]'(Nat.lt_of_succ_lt hk_V1)) + α • (V_list[k + 1]'hk_V1) := by
      have hz_pt : φ (0, z) = stripMeridianPt φ t := by
        unfold stripMeridianPt
        rw [hzt]
      rw [hz_pt, ht_eq, haff_ts k hk α hα]
      simp only [V_list, List.getElem_map]
    have hMem_chain : φ (0, z) ∈ polyChainSet2D V_list := by
      rw [hφ_eq, polyChainSet2D, Set.mem_iUnion]
      refine ⟨⟨k, Nat.lt_sub_of_add_lt hk_V1⟩, ?_⟩
      exact ⟨1 - α, α, sub_nonneg.mpr hα.2, hα.1, sub_add_cancel 1 α, rfl⟩
    have hMem_rect : φ (0, z) ∈ zcsRect2D x_L x_R := by
      rw [← hUnion_V]
      have hMem_inter : φ (0, z) ∈ filledPoly2D (zcsLeftPoly2D x_L V_list) ∩
          filledPoly2D (zcsRightPoly2D x_R V_list) := by
        rwa [hInter_V]
      exact Or.inl hMem_inter.1
    rw [hEval_rect (φ (0, z)) hMem_rect, hφ_eq, hSeg_align k hk_V1 hk_Z1 α hα]
    simp only [Z_list, List.getElem_map]
    ext
    · dsimp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
      ring
    · dsimp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      have hlin : (1 - α) * (-(3 / 16 : ℝ) + (3 / 8) * (ts[k]'(Nat.lt_of_succ_lt hk))) +
          α * (-(3 / 16 : ℝ) + (3 / 8) * (ts[k + 1]'hk)) =
          -(3 / 16 : ℝ) + (3 / 8) * ((1 - α) * (ts[k]'(Nat.lt_of_succ_lt hk)) +
            α * (ts[k + 1]'hk)) := by ring
      rw [hlin, ← ht_eq, hzt]
  obtain ⟨hHomeo_01, hBdry_01, hClose⟩ :=
    hTrapUnit ψ_ext ψ_ext_inv φ φ_inv hPL_ψext hConc_ψinv hPL hAlign0
  obtain ⟨H_01, H_01_inv, hCone_01⟩ :=
    rect_slab_alexander_cone_homeo hPAOpen 0 1 (compStrip2D ψ_ext φ)
      (compStrip2D φ_inv ψ_ext_inv) (by norm_num) hHomeo_01 hBdry_01
  exact hClose H_01 H_01_inv hCone_01


theorem z_equiv_strip_cap_unwrap_concordance : PAOpenAndSubPartitionProp →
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
    ∀ φ₀ φ₀_inv : ℝ × ℝ → ℝ × ℝ,
      IsZEquivStripPL2D φ₀ φ₀_inv →
      IsZEquivStripConcordant φ₀ φ₀_inv :=
by
  intro hPAOpen hWind hMeisters hAffPA hSmulPA hLatPA hMkPA φ₀ φ₀_inv hPL₀
  obtain ⟨hCompPL, hReflPL, hInvConc, hCompConc, hReflConc, hDiskCone⟩ :=
    concordant_group_and_interior_disk_coning hPAOpen hWind hMeisters hAffPA hSmulPA hLatPA hMkPA
  have hCapPush := clamped_cap_miter_polygon_push_homeo hPAOpen hWind hMeisters
  obtain ⟨hInitTrace, hRightStep⟩ :=
    transverse_grid_trace_and_minimal_subcap hPAOpen hWind hMeisters
  have hZeroBase :=
    zero_crossing_strip_align_and_box_cone hPAOpen hWind hMeisters hAffPA hSmulPA hLatPA hMkPA

  have hConcEqOn : ∀ {φ₁ φ₁_inv φ₂ φ₂_inv : ℝ × ℝ → ℝ × ℝ},
      IsZEquivStripConcordant φ₁ φ₁_inv →
      (∀ θ z : ℝ, |z| ≤ 3 / 16 → φ₁ (θ, z) = φ₂ (θ, z)) →
      IsZEquivStripConcordant φ₂ φ₂_inv := by
    rintro φ₁ φ₁_inv φ₂ φ₂_inv ⟨H, H_inv, hPA_H, hSlice_H, hPer_H, hBdry_H, hEnd_H⟩ hEq
    refine ⟨H, H_inv, hPA_H, hSlice_H, hPer_H, hBdry_H, ?_⟩
    intro θ z hz
    obtain ⟨h0, h1⟩ := hEnd_H θ z hz
    refine ⟨?_, h1⟩
    rw [h0]
    have hp01 : ((BraidClosure.mkR3 θ z 0) 0, (BraidClosure.mkR3 θ z 0) 1) = (θ, z) := rfl
    unfold liftStrip2D
    rw [hp01, hEq θ z hz]

  have hMeridRefl : ∀ (φ : ℝ × ℝ → ℝ × ℝ) (t : ℝ),
      stripMeridianPt (reflectStrip2D φ) t =
        (-(stripMeridianPt φ t).1, (stripMeridianPt φ t).2) := by
    intro φ t
    unfold stripMeridianPt reflectStrip2D
    dsimp only
    rw [neg_zero]

  have hFloorRefl : ∀ (a_star x : ℝ),
      (∀ k : ℤ, x ≠ (k : ℝ) + a_star) →
      Int.floor (-x - (1 - a_star)) = -Int.floor (x - a_star) - 2 := by
    intro a_star x hne
    let m : ℤ := Int.floor (x - a_star)
    have hm_le : (m : ℝ) ≤ x - a_star := Int.floor_le (x - a_star)
    have hm_lt1 : x - a_star < (m : ℝ) + 1 := Int.lt_floor_add_one (x - a_star)
    have hm_ne : (m : ℝ) ≠ x - a_star := by
      intro hEq
      apply hne m
      linarith
    have hm_lt : (m : ℝ) < x - a_star := lt_of_le_of_ne hm_le hm_ne
    rw [Int.floor_eq_iff]
    refine ⟨?_, ?_⟩
    · push_cast
      linarith
    · push_cast
      linarith

  have hSegRefl : ∀ (a_star x₀ x₁ : ℝ),
      (∀ k : ℤ, x₀ ≠ (k : ℝ) + a_star) →
      (∀ k : ℤ, x₁ ≠ (k : ℝ) + a_star) →
      segGridCrossings (1 - a_star) (-x₀) (-x₁) = segGridCrossings a_star x₀ x₁ := by
    intro a_star x₀ x₁ hne₀ hne₁
    unfold segGridCrossings
    rw [hFloorRefl a_star x₀ hne₀, hFloorRefl a_star x₁ hne₁]
    have hsub : (-Int.floor (x₁ - a_star) - 2) - (-Int.floor (x₀ - a_star) - 2) =
        -(Int.floor (x₁ - a_star) - Int.floor (x₀ - a_star)) := by ring
    rw [hsub, Int.natAbs_neg]

  have hReflTrace : ∀ {a_star : ℝ} {φ : ℝ × ℝ → ℝ × ℝ} {ts : List ℝ},
      IsTransverseStripTrace a_star φ ts →
      IsTransverseStripTrace (1 - a_star) (reflectStrip2D φ) ts ∧
        traceGridCrossings (1 - a_star) (reflectStrip2D φ) ts =
          traceGridCrossings a_star φ ts := by
    rintro a_star φ ts ⟨ha, hlen, h0, hL, hmono, haff, hgrid⟩
    refine ⟨⟨⟨by linarith [ha.2], by linarith [ha.1]⟩, hlen, h0, hL, hmono, ?_, ?_⟩, ?_⟩
    · intro i hi α hα
      dsimp only
      let t₀ := ts[i]'(Nat.lt_of_succ_lt hi)
      let t₁ := ts[i + 1]'hi
      rw [hMeridRefl φ ((1 - α) * t₀ + α * t₁), hMeridRefl φ t₀, hMeridRefl φ t₁,
        haff i hi α hα]
      refine Prod.ext ?_ ?_
      · dsimp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
        ring
      · dsimp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
    · intro t ht k hEq
      rw [hMeridRefl φ t] at hEq
      dsimp only at hEq
      apply hgrid t ht (-k - 1)
      push_cast
      linarith
    · unfold traceGridCrossings
      congr 1
      refine List.map_congr_left ?_
      intro i _
      have ht₀_mem : ts[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) ∈ ts :=
        List.getElem_mem _
      have ht₁_mem : ts[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) ∈ ts :=
        List.getElem_mem _
      dsimp only
      rw [hMeridRefl φ _, hMeridRefl φ _]
      exact hSegRefl a_star _ _ (hgrid _ ht₀_mem) (hgrid _ ht₁_mem)

  have hDichotomy : ∀ {a_star : ℝ} {φ : ℝ × ℝ → ℝ × ℝ} {ts : List ℝ},
      IsTransverseStripTrace a_star φ ts →
      0 < traceGridCrossings a_star φ ts →
      (∃ t ∈ ts, a_star < (stripMeridianPt φ t).1) ∨
        (∃ t ∈ ts, (stripMeridianPt φ t).1 < a_star - 1) := by
    intro a_star φ ts hTrans hPos
    by_contra hNot
    rcases not_or.mp hNot with ⟨hNoRight, hNoLeft⟩
    have hgrid := hTrans.2.2.2.2.2.2
    have hFloorNegOne : ∀ t ∈ ts, Int.floor ((stripMeridianPt φ t).1 - a_star) = -1 := by
      intro t ht
      have hle : (stripMeridianPt φ t).1 ≤ a_star :=
        not_lt.mp (fun hgt => hNoRight ⟨t, ht, hgt⟩)
      have hge : a_star - 1 ≤ (stripMeridianPt φ t).1 :=
        not_lt.mp (fun hlt => hNoLeft ⟨t, ht, hlt⟩)
      have hne0 : (stripMeridianPt φ t).1 ≠ a_star := by
        intro hEq
        apply hgrid t ht 0
        push_cast
        linarith
      have hne1 : (stripMeridianPt φ t).1 ≠ a_star - 1 := by
        intro hEq
        apply hgrid t ht (-1)
        push_cast
        linarith
      have hlt : (stripMeridianPt φ t).1 < a_star := lt_of_le_of_ne hle hne0
      have hgt : a_star - 1 < (stripMeridianPt φ t).1 := lt_of_le_of_ne hge hne1.symm
      rw [Int.floor_eq_iff]
      refine ⟨?_, ?_⟩
      · push_cast
        linarith
      · push_cast
        linarith
    have hSumZero : traceGridCrossings a_star φ ts = 0 := by
      unfold traceGridCrossings
      apply List.sum_eq_zero
      intro x hx
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      have ht₀_mem : ts[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) ∈ ts :=
        List.getElem_mem _
      have ht₁_mem : ts[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) ∈ ts :=
        List.getElem_mem _
      dsimp only [segGridCrossings]
      rw [hFloorNegOne _ ht₀_mem, hFloorNegOne _ ht₁_mem]
      rfl
    omega

  let P : ℕ → Prop := fun r =>
    ∀ (a_star : ℝ) (φ φ_inv : ℝ × ℝ → ℝ × ℝ) (ts : List ℝ),
      IsZEquivStripPL2D φ φ_inv →
      IsTransverseStripTrace a_star φ ts →
      traceGridCrossings a_star φ ts = r →
      IsZEquivStripConcordant φ φ_inv

  have hMain : ∀ r : ℕ, P r := by
    intro r
    refine @WellFounded.induction ℕ (· < ·) Nat.lt_wfRel.wf P r ?_
    intro r ih a_star φ φ_inv ts hPL hTrans hr
    have hStepRight : ∀ (a_s : ℝ) (φ_s φ_s_inv : ℝ × ℝ → ℝ × ℝ) (ts_s : List ℝ),
        IsZEquivStripPL2D φ_s φ_s_inv →
        IsTransverseStripTrace a_s φ_s ts_s →
        traceGridCrossings a_s φ_s ts_s = r →
        (∃ t ∈ ts_s, a_s < (stripMeridianPt φ_s t).1) →
        IsZEquivStripConcordant φ_s φ_s_inv := by
      intro a_s φ_s φ_s_inv ts_s hPL_s hTrans_s hr_s hex_s
      obtain ⟨k_star, δ, ε_clear, A, hε_pos, hValidCap, hProgress⟩ :=
        hRightStep a_s φ_s φ_s_inv ts_s hPL_s hTrans_s hex_s
      let c_star : ℝ := (k_star : ℝ) + a_s
      have hδ_pos : 0 < δ := hValidCap.1
      obtain ⟨Q_outer, tris_out, ψ, ψ_inv, hSimp_Q, hTri_Q, hQ_bnds, hQ_close,
          hPdom_sub, hPL_ψ_loc, hFix_Q, hLen_eq, hAff_seg⟩ :=
        hCapPush c_star δ ε_clear A hε_pos hValidCap
      let a₀ : ℝ := c_star - (5 / 2) * δ
      have hQ_in_unit : ∀ q ∈ Q_outer, a₀ < q.1 ∧ q.1 < a₀ + 1 ∧ |q.2| < 3 / 16 := by
        intro q hq
        obtain ⟨hlo, hhi, hz⟩ := hQ_bnds q hq
        exact ⟨by dsimp only [a₀]; linarith, by dsimp only [a₀]; linarith, hz⟩
      obtain ⟨ψ_ext, ψ_ext_inv, hPL_ψext, hConc_ψext, hEval_in, hEval_out⟩ :=
        hDiskCone a₀ Q_outer tris_out ψ ψ_inv hSimp_Q hTri_Q hQ_in_unit hPL_ψ_loc hFix_Q
      obtain ⟨ts', hTrans', hDrop⟩ :=
        hProgress Q_outer tris_out ψ ψ_ext hSimp_Q hTri_Q
          (fun q hq => ⟨(hQ_bnds q hq).1, (hQ_bnds q hq).2.2⟩)
          hQ_close hPdom_sub hLen_eq hAff_seg hEval_in hEval_out
      let r' : ℕ := traceGridCrossings a_s (compStrip2D ψ_ext φ_s) ts'
      have hr'_lt : r' < r := by
        have hEq : r' + 2 = r := hDrop.trans hr_s
        omega
      have hPL_comp :
          IsZEquivStripPL2D (compStrip2D ψ_ext φ_s) (compStrip2D φ_s_inv ψ_ext_inv) :=
        hCompPL ψ_ext ψ_ext_inv φ_s φ_s_inv hPL_ψext hPL_s
      have hConc_comp :
          IsZEquivStripConcordant (compStrip2D ψ_ext φ_s) (compStrip2D φ_s_inv ψ_ext_inv) :=
        ih r' hr'_lt a_s (compStrip2D ψ_ext φ_s) (compStrip2D φ_s_inv ψ_ext_inv)
          ts' hPL_comp hTrans' rfl
      have hConc_ψinv : IsZEquivStripConcordant ψ_ext_inv ψ_ext :=
        hInvConc ψ_ext ψ_ext_inv hPL_ψext hConc_ψext
      have hConc_round :
          IsZEquivStripConcordant (compStrip2D ψ_ext_inv (compStrip2D ψ_ext φ_s))
            (compStrip2D (compStrip2D φ_s_inv ψ_ext_inv) ψ_ext) :=
        hCompConc ψ_ext_inv ψ_ext (compStrip2D ψ_ext φ_s) (compStrip2D φ_s_inv ψ_ext_inv)
          hConc_ψinv hConc_comp
      refine hConcEqOn hConc_round ?_
      intro θ z hz
      unfold compStrip2D
      have hφ_z : |(φ_s (θ, z)).2| ≤ 3 / 16 := hPL_s.1 θ z hz
      have hleft := hPL_ψext.2.2.1 (φ_s (θ, z)).1 (φ_s (θ, z)).2 hφ_z
      simpa only [Prod.mk.eta] using hleft
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · exact hZeroBase a_star φ φ_inv ts hPL hTrans hr
    · have hPos_cross : 0 < traceGridCrossings a_star φ ts := hr ▸ hr_pos
      rcases hDichotomy hTrans hPos_cross with hexRight | ⟨t, ht_mem, ht_lt⟩
      · exact hStepRight a_star φ φ_inv ts hPL hTrans hr hexRight
      · have hPL_refl : IsZEquivStripPL2D (reflectStrip2D φ) (reflectStrip2D φ_inv) :=
          hReflPL φ φ_inv hPL
        obtain ⟨hTrans_refl, hCross_refl⟩ := hReflTrace hTrans
        have hexRight_refl :
            ∃ t ∈ ts, 1 - a_star < (stripMeridianPt (reflectStrip2D φ) t).1 := by
          refine ⟨t, ht_mem, ?_⟩
          rw [hMeridRefl φ t]
          dsimp only
          linarith
        have hConc_refl :
            IsZEquivStripConcordant (reflectStrip2D φ) (reflectStrip2D φ_inv) :=
          hStepRight (1 - a_star) (reflectStrip2D φ) (reflectStrip2D φ_inv) ts
            hPL_refl hTrans_refl (hCross_refl.trans hr) hexRight_refl
        exact hReflConc φ φ_inv hConc_refl

  obtain ⟨a_star, ts₀, hTrans₀⟩ := hInitTrace φ₀ φ₀_inv hPL₀
  exact hMain (traceGridCrossings a_star φ₀ ts₀) a_star φ₀ φ₀_inv ts₀ hPL₀ hTrans₀ rfl


theorem frame_radial_chart_pushforward_concordance : PAOpenAndSubPartitionProp →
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
    ∀ φ₀ φ₀_inv : ℝ × ℝ → ℝ × ℝ,
      IsZEquivStripConcordant φ₀ φ₀_inv →
      ∃ Ψ_frame Ψ_frame_inv : R3 → R3,
        IsPLHomeoOn cubeFrame316 cubeFrame316 Ψ_frame Ψ_frame_inv ∧
        IsPiecewiseAffineMapOn (cubeFrame316 ∩ cubeBox532) Ψ_frame ∧
        (∀ w ∈ cubeFrame316, max (|w 0|) (|w 1|) = 1 → Ψ_frame w = w) ∧
        (∀ w ∈ cubeFrame316, |w 2| = 3 / 16 → Ψ_frame w = w) ∧
        (∀ w ∈ cubeFrame316,
          max (|(Ψ_frame w) 0|) (|(Ψ_frame w) 1|) = max (|w 0|) (|w 1|)) ∧
        (∀ θ z : ℝ, |z| ≤ 3 / 16 →
          let p_in := sqPerimParam 1 (8 * θ)
          let q_out := sqPerimParam 1 (8 * (φ₀ (θ, z)).1)
          Ψ_frame (BraidClosure.mkR3 (p_in.1 / 2) (p_in.2 / 2) z) =
            BraidClosure.mkR3 (q_out.1 / 2) (q_out.2 / 2) (φ₀ (θ, z)).2) :=
by
  intro hPAOpen hAffPA hSmulPA hLatPA hMkPA φ₀ φ₀_inv hConc

  
  have hR3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hInner_mk : ∀ a b c : ℝ, ∀ x : R3,
      inner ℝ (BraidClosure.mkR3 a b c) x = a * x 0 + b * x 1 + c * x 2 := by
    intro a b c x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change inner ℝ ((BraidClosure.mkR3 a b c) 0) (x 0) +
      inner ℝ ((BraidClosure.mkR3 a b c) 1) (x 1) +
      inner ℝ ((BraidClosure.mkR3 a b c) 2) (x 2) = a * x 0 + b * x 1 + c * x 2
    simp [BraidClosure.mkR3]
    ring

  let tc : ℝ → ℝ → ℝ := fun u r =>
    let d : ℝ := r - 1 / 2
    max (u / 2 - d) (min u (u / 2 + d))
  let tcInv : ℝ → ℝ → ℝ := fun y r =>
    let d : ℝ := r - 1 / 2
    min (2 * (y + d)) (max y (2 * (y - d)))

  have hConstPA : ∀ c : ℝ, IsGlobalPA (fun _ => c) := by
    intro c
    have h := hAffPA 0 c
    have hEq : (fun x : R3 => inner ℝ (0 : R3) x + c) = (fun _ => c) := by
      funext x
      simp
    rwa [hEq] at h
  have hCoordPA0 : IsGlobalPA (fun x : R3 => x 0) := by
    have h := hAffPA (BraidClosure.mkR3 1 0 0) 0
    have hEq : (fun x : R3 => inner ℝ (BraidClosure.mkR3 1 0 0) x + 0) = (fun x => x 0) := by
      funext x; rw [hInner_mk]; ring
    rwa [hEq] at h
  have hCoordPA1 : IsGlobalPA (fun x : R3 => x 1) := by
    have h := hAffPA (BraidClosure.mkR3 0 1 0) 0
    have hEq : (fun x : R3 => inner ℝ (BraidClosure.mkR3 0 1 0) x + 0) = (fun x => x 1) := by
      funext x; rw [hInner_mk]; ring
    rwa [hEq] at h
  have hCoordPA2 : IsGlobalPA (fun x : R3 => x 2) := by
    have h := hAffPA (BraidClosure.mkR3 0 0 1) 0
    have hEq : (fun x : R3 => inner ℝ (BraidClosure.mkR3 0 0 1) x + 0) = (fun x => x 2) := by
      funext x; rw [hInner_mk]; ring
    rwa [hEq] at h
  have hAddPA : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g → IsGlobalPA (fun x => f x + g x) :=
    fun hf hg => (hLatPA _ _ hf hg).1
  have hSubPA : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g → IsGlobalPA (fun x => f x - g x) :=
    fun hf hg => (hLatPA _ _ hf hg).2.1
  have hMaxPA : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g → IsGlobalPA (fun x => max (f x) (g x)) :=
    fun hf hg => (hLatPA _ _ hf hg).2.2.1
  have hMinPA : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g → IsGlobalPA (fun x => min (f x) (g x)) :=
    fun hf hg => (hLatPA _ _ hf hg).2.2.2
  have hNegPA : ∀ {f : R3 → ℝ}, IsGlobalPA f → IsGlobalPA (fun x => -f x) := by
    intro f hf
    have h := hSmulPA (-1) f hf
    have hEq : (fun x : R3 => (-1 : ℝ) * f x) = (fun x => -f x) := by funext x; ring
    rwa [hEq] at h
  have hDivPA : ∀ (c : ℝ) {f : R3 → ℝ}, IsGlobalPA f → IsGlobalPA (fun x => f x / c) := by
    intro c f hf
    have h := hSmulPA c⁻¹ f hf
    have hEq : (fun x : R3 => c⁻¹ * f x) = (fun x => f x / c) := by funext x; ring
    rwa [hEq] at h
  have hTcPA : ∀ {u r : R3 → ℝ}, IsGlobalPA u → IsGlobalPA r →
      IsGlobalPA (fun x => tc (u x) (r x)) := by
    intro u r hu hr
    have hd : IsGlobalPA (fun x => r x - 1 / 2) := hSubPA hr (hConstPA (1 / 2))
    have hu2 : IsGlobalPA (fun x => u x / 2) := hDivPA 2 hu
    exact hMaxPA (hSubPA hu2 hd) (hMinPA hu (hAddPA hu2 hd))
  have hTcInvPA : ∀ {y r : R3 → ℝ}, IsGlobalPA y → IsGlobalPA r →
      IsGlobalPA (fun x => tcInv (y x) (r x)) := by
    intro y r hy hr
    have hd : IsGlobalPA (fun x => r x - 1 / 2) := hSubPA hr (hConstPA (1 / 2))
    exact hMinPA (hSmulPA 2 _ (hAddPA hy hd))
      (hMaxPA hy (hSmulPA 2 _ (hSubPA hy hd)))

  
  have hTc_zones : ∀ u r : ℝ, 1 / 2 ≤ r →
      (u ≤ -2 * (r - 1 / 2) → tc u r = u / 2 - (r - 1 / 2)) ∧
      (-2 * (r - 1 / 2) ≤ u → u ≤ 2 * (r - 1 / 2) → tc u r = u) ∧
      (2 * (r - 1 / 2) ≤ u → tc u r = u / 2 + (r - 1 / 2)) := by
    intro u r hr
    refine ⟨?_, ?_, ?_⟩
    · intro hu
      dsimp only [tc]
      rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    · intro hu1 hu2
      dsimp only [tc]
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    · intro hu
      dsimp only [tc]
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]

  have hTcInv_zones : ∀ y r : ℝ, 1 / 2 ≤ r →
      (y ≤ -2 * (r - 1 / 2) → tcInv y r = 2 * (y + (r - 1 / 2))) ∧
      (-2 * (r - 1 / 2) ≤ y → y ≤ 2 * (r - 1 / 2) → tcInv y r = y) ∧
      (2 * (r - 1 / 2) ≤ y → tcInv y r = 2 * (y - (r - 1 / 2))) := by
    intro y r hr
    refine ⟨?_, ?_, ?_⟩
    · intro hy
      dsimp only [tcInv]
      rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    · intro hy1 hy2
      dsimp only [tcInv]
      rw [max_eq_left (by linarith), min_eq_right (by linarith)]
    · intro hy
      dsimp only [tcInv]
      rw [max_eq_right (by linarith), min_eq_right (by linarith)]

  have hTc_left : ∀ u r : ℝ, 1 / 2 ≤ r → tcInv (tc u r) r = u := by
    intro u r hr
    obtain ⟨hz1, hz2, hz3⟩ := hTc_zones u r hr
    rcases le_total u (-2 * (r - 1 / 2)) with h1 | h1
    · rw [hz1 h1, (hTcInv_zones _ r hr).1 (by linarith)]
      ring
    · rcases le_total u (2 * (r - 1 / 2)) with h2 | h2
      · rw [hz2 h1 h2, (hTcInv_zones _ r hr).2.1 h1 h2]
      · rw [hz3 h2, (hTcInv_zones _ r hr).2.2 (by linarith)]
        ring

  have hTc_right : ∀ y r : ℝ, 1 / 2 ≤ r → tc (tcInv y r) r = y := by
    intro y r hr
    obtain ⟨hz1, hz2, hz3⟩ := hTcInv_zones y r hr
    rcases le_total y (-2 * (r - 1 / 2)) with h1 | h1
    · rw [hz1 h1, (hTc_zones _ r hr).1 (by linarith)]
      ring
    · rcases le_total y (2 * (r - 1 / 2)) with h2 | h2
      · rw [hz2 h1 h2, (hTc_zones _ r hr).2.1 h1 h2]
      · rw [hz3 h2, (hTc_zones _ r hr).2.2 (by linarith)]
        ring

  have hTc_bound : ∀ u r : ℝ, |u| ≤ 1 → r ∈ Set.Icc (1 / 2 : ℝ) 1 → |tc u r| ≤ r := by
    intro u r hu hr
    rcases abs_le.mp hu with ⟨hu_lo, hu_hi⟩
    rcases hr with ⟨hr_lo, hr_hi⟩
    obtain ⟨hz1, hz2, hz3⟩ := hTc_zones u r hr_lo
    rcases le_total u (-2 * (r - 1 / 2)) with h1 | h1
    · rw [hz1 h1]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rcases le_total u (2 * (r - 1 / 2)) with h2 | h2
      · rw [hz2 h1 h2]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rw [hz3 h2]; exact abs_le.mpr ⟨by linarith, by linarith⟩

  have hTcInv_bound : ∀ y r : ℝ, |y| ≤ r → r ∈ Set.Icc (1 / 2 : ℝ) 1 → |tcInv y r| ≤ 1 := by
    intro y r hy hr
    rcases abs_le.mp hy with ⟨hy_lo, hy_hi⟩
    rcases hr with ⟨hr_lo, hr_hi⟩
    obtain ⟨hz1, hz2, hz3⟩ := hTcInv_zones y r hr_lo
    rcases le_total y (-2 * (r - 1 / 2)) with h1 | h1
    · rw [hz1 h1]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rcases le_total y (2 * (r - 1 / 2)) with h2 | h2
      · rw [hz2 h1 h2]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rw [hz3 h2]; exact abs_le.mpr ⟨by linarith, by linarith⟩

  have hTc_end : ∀ r : ℝ, r ∈ Set.Icc (1 / 2 : ℝ) 1 →
      tc (-1) r = -r ∧ tc 1 r = r ∧ tcInv (-r) r = -1 ∧ tcInv r r = 1 := by
    intro r ⟨hr_lo, hr_hi⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [(hTc_zones (-1) r hr_lo).1 (by linarith)]; ring
    · rw [(hTc_zones 1 r hr_lo).2.2 (by linarith)]; ring
    · rw [(hTcInv_zones (-r) r hr_lo).1 (by linarith)]; ring
    · rw [(hTcInv_zones r r hr_lo).2.2 (by linarith)]; ring

  have hTc_half : ∀ u : ℝ, tc u (1 / 2) = u / 2 := by
    intro u
    dsimp only [tc]
    have h0 : (1 / 2 : ℝ) - 1 / 2 = 0 := by ring
    rw [h0, sub_zero, add_zero]
    exact max_eq_left (min_le_right u (u / 2))

  
  have hCompactOfBound : ∀ {S : Set R3} (B : ℝ),
      0 ≤ B → IsClosed S →
      (∀ x ∈ S, |x 0| ≤ B ∧ |x 1| ≤ B ∧ |x 2| ≤ B) → IsCompact S := by
    intro S B hB hClosed hBound
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * B)) hClosed ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases hBound x hx with ⟨h0, h1, h2⟩
    have hsq0 : |x 0| ^ 2 ≤ B ^ 2 := by nlinarith [abs_nonneg (x 0)]
    have hsq1 : |x 1| ^ 2 ≤ B ^ 2 := by nlinarith [abs_nonneg (x 1)]
    have hsq2 : |x 2| ^ 2 ≤ B ^ 2 := by nlinarith [abs_nonneg (x 2)]
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg x]

  have hOpenStrictCell : ∀ H : PolyCell3,
      IsOpen {x : R3 | ∀ p ∈ H, inner ℝ p.1 x < p.2} := by
    intro H
    induction H with
    | nil =>
        have hEq : {x : R3 | ∀ p ∈ ([] : PolyCell3), inner ℝ p.1 x < p.2} = Set.univ := by
          ext x; simp
        rw [hEq]
        exact isOpen_univ
    | cons p tl ih =>
        have hEq : {x : R3 | ∀ q ∈ p :: tl, inner ℝ q.1 x < q.2} =
            {x : R3 | inner ℝ p.1 x < p.2} ∩ {x : R3 | ∀ q ∈ tl, inner ℝ q.1 x < q.2} := by
          ext x; simp
        rw [hEq]
        exact (isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter ih

  have hSingleCellPart : ∀ {X : Set R3} (H : PolyCell3) (x₀ : R3),
      polyCellSet H = X →
      (∀ p ∈ H, inner ℝ p.1 x₀ < p.2) →
      IsPolyCellPartition X [H] := by
    intro X H x₀ hSet hx₀
    have hx₀_int : x₀ ∈ interior (polyCellSet H) :=
      mem_interior.mpr ⟨{x : R3 | ∀ p ∈ H, inner ℝ p.1 x < p.2},
        fun x hx p hp => le_of_lt (hx p hp),
        hOpenStrictCell H, hx₀⟩
    refine ⟨?_, ?_, ?_⟩
    · intro C hC
      rcases List.mem_singleton.mp hC with rfl
      exact ⟨x₀, hx₀_int⟩
    · intro i j hij
      exfalso
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      exact hij (Fin.ext (by omega))
    · ext x
      simp [← hSet]

  have hDisjHalfspace : ∀ {A B : Set R3} (v : R3) (c : ℝ),
      v ≠ 0 →
      (∀ x ∈ A, c ≤ inner ℝ v x) →
      (∀ x ∈ B, inner ℝ v x ≤ c) →
      Disjoint (interior A) (interior B) := by
    intro A B v c hv hA hB
    rw [Set.disjoint_left]
    intro x hxA hxB
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hxA
    have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let t : ℝ := ε / (2 * ‖v‖)
    have ht_pos : 0 < t := div_pos hε (by linarith)
    have hy_ball : x - t • v ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm, show x - t • v - x = -(t • v) by abel,
        norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
      have hmul : t * ‖v‖ = ε / 2 := by
        dsimp only [t]
        field_simp [ne_of_gt hnorm]
      linarith
    have hyA : c ≤ inner ℝ v (x - t • v) := hA _ (interior_subset (hBall hy_ball))
    have hxB' : inner ℝ v x ≤ c := hB x (interior_subset hxB)
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at hyA
    have hpos_prod : 0 < t * ‖v‖ ^ 2 := mul_pos ht_pos (pow_pos hnorm 2)
    linarith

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
        refine hP₁.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ ?_
        intro h; exact hij (Fin.ext (Fin.mk.inj h))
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
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append, hP₁.2.2, hP₂.2.2]
      constructor
      · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
        · exact ⟨H, Or.inl hH, hx⟩
        · exact ⟨H, Or.inr hH, hx⟩
      · rintro ⟨H, hH | hH, hx⟩
        · exact Or.inl ⟨H, hH, hx⟩
        · exact Or.inr ⟨H, hH, hx⟩

  have hPA_congr : ∀ {X : Set R3} {F G : R3 → R3},
      IsPiecewiseAffineMapOn X F → Set.EqOn G F X → IsPiecewiseAffineMapOn X G := by
    intro X F G hPA hEq
    obtain ⟨L, hP, hA⟩ := hPA.2
    refine ⟨hPA.1.congr hEq, L, hP, ?_⟩
    intro H hH
    obtain ⟨A, hAH⟩ := hA H hH
    refine ⟨A, (hEq.mono ?_).trans hAH⟩
    intro x hx
    rw [hP.2.2]
    exact ⟨H, hH, hx⟩

  have hPastePA : ∀ {X₁ X₂ : Set R3} {F F₁ F₂ : R3 → R3},
      IsClosed X₁ → IsClosed X₂ →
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

  
  let periodicFrameMap : R3 → R3 := fun p =>
    let r : ℝ := 1 / 2 + (1 / 2) * p 2
    let t : ℝ := p 0 - (Int.floor (p 0) : ℝ)
    if t < 1 / 4 then
      BraidClosure.mkR3 r (tc (-1 + 8 * t) r) (p 1)
    else if t < 1 / 2 then
      BraidClosure.mkR3 (tc (3 - 8 * t) r) r (p 1)
    else if t < 3 / 4 then
      BraidClosure.mkR3 (-r) (tc (5 - 8 * t) r) (p 1)
    else
      BraidClosure.mkR3 (tc (-7 + 8 * t) r) (-r) (p 1)

  let quarterFrameMap : ℤ → Fin 4 → R3 → R3 := fun k j p =>
    let r : ℝ := 1 / 2 + (1 / 2) * p 2
    let τ : ℝ := p 0 - (k : ℝ)
    if j.val = 0 then
      BraidClosure.mkR3 r (tc (-1 + 8 * τ) r) (p 1)
    else if j.val = 1 then
      BraidClosure.mkR3 (tc (3 - 8 * τ) r) r (p 1)
    else if j.val = 2 then
      BraidClosure.mkR3 (-r) (tc (5 - 8 * τ) r) (p 1)
    else
      BraidClosure.mkR3 (tc (-7 + 8 * τ) r) (-r) (p 1)

  have hPer_shift : ∀ p : R3, ∀ m : ℤ,
      periodicFrameMap (p + BraidClosure.mkR3 (m : ℝ) 0 0) = periodicFrameMap p := by
    intro p m
    let p' : R3 := p + BraidClosure.mkR3 (m : ℝ) 0 0
    have hp0 : p' 0 = p 0 + (m : ℝ) := rfl
    have hp1 : p' 1 = p 1 := by change p 1 + 0 = p 1; ring
    have hp2 : p' 2 = p 2 := by change p 2 + 0 = p 2; ring
    have ht : p' 0 - (Int.floor (p' 0) : ℝ) = p 0 - (Int.floor (p 0) : ℝ) := by
      rw [hp0, Int.floor_add_intCast, Int.cast_add]
      ring
    dsimp only [periodicFrameMap]
    rw [hp1, hp2, ht]

  have hPer_img : ∀ p : R3, |p 1| ≤ 3 / 16 → p 2 ∈ Set.Icc (0 : ℝ) 1 →
      periodicFrameMap p ∈ cubeFrame316 ∧
      max (|(periodicFrameMap p) 0|) (|(periodicFrameMap p) 1|) = 1 / 2 + (1 / 2) * p 2 := by
    intro p hp1 hp2
    rcases hp2 with ⟨hp2_lo, hp2_hi⟩
    let r : ℝ := 1 / 2 + (1 / 2) * p 2
    have hr_mem : r ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by dsimp only [r]; linarith, by dsimp only [r]; linarith⟩
    have hr_pos : 0 < r := by linarith [hr_mem.1]
    let t : ℝ := p 0 - (Int.floor (p 0) : ℝ)
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith [Int.floor_le (p 0)]
    have ht1 : t < 1 := by dsimp only [t]; linarith [Int.lt_floor_add_one (p 0)]
    have hMaxEq : max (|(periodicFrameMap p) 0|) (|(periodicFrameMap p) 1|) = r ∧
        |(periodicFrameMap p) 2| = |p 1| := by
      dsimp only [periodicFrameMap]
      change max (|(if t < 1 / 4 then BraidClosure.mkR3 r (tc (-1 + 8 * t) r) (p 1)
          else if t < 1 / 2 then BraidClosure.mkR3 (tc (3 - 8 * t) r) r (p 1)
          else if t < 3 / 4 then BraidClosure.mkR3 (-r) (tc (5 - 8 * t) r) (p 1)
          else BraidClosure.mkR3 (tc (-7 + 8 * t) r) (-r) (p 1)) 0|)
        (|(if t < 1 / 4 then BraidClosure.mkR3 r (tc (-1 + 8 * t) r) (p 1)
          else if t < 1 / 2 then BraidClosure.mkR3 (tc (3 - 8 * t) r) r (p 1)
          else if t < 3 / 4 then BraidClosure.mkR3 (-r) (tc (5 - 8 * t) r) (p 1)
          else BraidClosure.mkR3 (tc (-7 + 8 * t) r) (-r) (p 1)) 1|) = r ∧ _
      split_ifs with h14 h12 h34
      · refine ⟨?_, rfl⟩
        change max (|r|) (|tc (-1 + 8 * t) r|) = r
        rw [abs_of_pos hr_pos]
        exact max_eq_left (hTc_bound _ r (abs_le.mpr ⟨by linarith, by linarith⟩) hr_mem)
      · refine ⟨?_, rfl⟩
        change max (|tc (3 - 8 * t) r|) (|r|) = r
        rw [abs_of_pos hr_pos]
        exact max_eq_right (hTc_bound _ r (abs_le.mpr ⟨by linarith, by linarith⟩) hr_mem)
      · refine ⟨?_, rfl⟩
        change max (|-r|) (|tc (5 - 8 * t) r|) = r
        rw [abs_neg, abs_of_pos hr_pos]
        exact max_eq_left (hTc_bound _ r (abs_le.mpr ⟨by linarith, by linarith⟩) hr_mem)
      · refine ⟨?_, rfl⟩
        change max (|tc (-7 + 8 * t) r|) (|-r|) = r
        rw [abs_neg, abs_of_pos hr_pos]
        exact max_eq_right (hTc_bound _ r (abs_le.mpr ⟨by linarith, by linarith⟩) hr_mem)
    exact ⟨⟨by rw [hMaxEq.1]; exact hr_mem.1, by rw [hMaxEq.1]; exact hr_mem.2,
      by rw [hMaxEq.2]; exact hp1⟩, hMaxEq.1⟩

  have hPer_waist : ∀ α z : ℝ,
      periodicFrameMap (BraidClosure.mkR3 α z 0) =
        let q := sqPerimParam 1 (8 * α)
        BraidClosure.mkR3 (q.1 / 2) (q.2 / 2) z := by
    intro α z
    let t : ℝ := α - (Int.floor α : ℝ)
    have hdiv8 : (8 * α) / (8 * (1 : ℝ)) = α := by ring
    have hu_eq : 8 * α - (8 * (1 : ℝ)) * (Int.floor ((8 * α) / (8 * (1 : ℝ))) : ℝ) = 8 * t := by
      rw [hdiv8]; dsimp only [t]; ring
    have hc1 : (8 * t < 2) ↔ (t < 1 / 4) := by constructor <;> intro h <;> linarith
    have hc2 : (8 * t < 4) ↔ (t < 1 / 2) := by constructor <;> intro h <;> linarith
    have hc3 : (8 * t < 6) ↔ (t < 3 / 4) := by constructor <;> intro h <;> linarith
    have hsq : sqPerimParam 1 (8 * α) =
        if t < 1 / 4 then (1, -1 + 8 * t)
        else if t < 1 / 2 then (3 - 8 * t, 1)
        else if t < 3 / 4 then (-1, 5 - 8 * t)
        else (-7 + 8 * t, -1) := by
      unfold sqPerimParam
      rw [ite_eq_right (by norm_num : ¬ ((1 : ℝ) ≤ 0))]
      dsimp only
      rw [hu_eq]
      simp only [mul_one, hc1, hc2, hc3]
    dsimp only [periodicFrameMap]
    change (let r : ℝ := 1 / 2 + (1 / 2) * (0 : ℝ)
      if t < 1 / 4 then BraidClosure.mkR3 r (tc (-1 + 8 * t) r) z
      else if t < 1 / 2 then BraidClosure.mkR3 (tc (3 - 8 * t) r) r z
      else if t < 3 / 4 then BraidClosure.mkR3 (-r) (tc (5 - 8 * t) r) z
      else BraidClosure.mkR3 (tc (-7 + 8 * t) r) (-r) z) = _
    rw [show (1 / 2 : ℝ) + (1 / 2) * (0 : ℝ) = 1 / 2 by ring, hsq]
    simp only [hTc_half]
    split_ifs <;> (apply hR3_ext <;> first | rfl | (simp only [hMk0, hMk1, hMk2]; ring))

  have hQuarterEq : ∀ (k : ℤ) (j : Fin 4) (p : R3),
      p 2 ∈ Set.Icc (0 : ℝ) 1 →
      (k : ℝ) + (j.val : ℝ) / 4 ≤ p 0 →
      p 0 ≤ (k : ℝ) + ((j.val : ℝ) + 1) / 4 →
      periodicFrameMap p = quarterFrameMap k j p := by
    intro k j p hp2 hlo hhi
    let r : ℝ := 1 / 2 + (1 / 2) * p 2
    have hr_mem : r ∈ Set.Icc (1 / 2 : ℝ) 1 :=
      ⟨by dsimp only [r]; linarith [hp2.1], by dsimp only [r]; linarith [hp2.2]⟩
    obtain ⟨hTc_m1, hTc_p1, _, _⟩ := hTc_end r hr_mem
    rcases lt_or_eq_of_le hhi with hlt | heq
    · have hj_le : (j.val : ℝ) ≤ 3 := by
        have := j.isLt
        exact_mod_cast (by omega : j.val ≤ 3)
      have hj_nonneg : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
      have hfl : Int.floor (p 0) = k := by
        rw [Int.floor_eq_iff]
        exact ⟨by linarith, by linarith⟩
      dsimp only [periodicFrameMap, quarterFrameMap]
      rw [hfl]
      fin_cases j
      · change _ = if (0 : ℕ) = 0 then _ else _
        simp only [↓reduceIte]
        have hlt' : p 0 - (k : ℝ) < 1 / 4 := by norm_num at hlt; linarith
        rw [ite_eq_left hlt']
      · change _ = if (1 : ℕ) = 0 then _ else if (1 : ℕ) = 1 then _ else _
        simp only [one_ne_zero, ↓reduceIte]
        have hge' : ¬ (p 0 - (k : ℝ) < 1 / 4) := by norm_num at hlo; linarith
        have hlt' : p 0 - (k : ℝ) < 1 / 2 := by norm_num at hlt; linarith
        rw [ite_eq_right hge', ite_eq_left hlt']
      · change _ = if (2 : ℕ) = 0 then _ else if (2 : ℕ) = 1 then _ else if (2 : ℕ) = 2 then _ else _
        simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
        have hge1 : ¬ (p 0 - (k : ℝ) < 1 / 4) := by norm_num at hlo; linarith
        have hge2 : ¬ (p 0 - (k : ℝ) < 1 / 2) := by norm_num at hlo; linarith
        have hlt' : p 0 - (k : ℝ) < 3 / 4 := by norm_num at hlt; linarith
        rw [ite_eq_right hge1, ite_eq_right hge2, ite_eq_left hlt']
      · change _ = if (3 : ℕ) = 0 then _ else if (3 : ℕ) = 1 then _ else if (3 : ℕ) = 2 then _ else _
        simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
        have hge1 : ¬ (p 0 - (k : ℝ) < 1 / 4) := by norm_num at hlo; linarith
        have hge2 : ¬ (p 0 - (k : ℝ) < 1 / 2) := by norm_num at hlo; linarith
        have hge3 : ¬ (p 0 - (k : ℝ) < 3 / 4) := by norm_num at hlo; linarith
        rw [ite_eq_right hge1, ite_eq_right hge2, ite_eq_right hge3]
    · fin_cases j
      · have hp0 : p 0 = (k : ℝ) + 1 / 4 := by norm_num at heq; exact heq
        have hfl : Int.floor (p 0) = k := by
          rw [hp0, Int.floor_eq_iff]; constructor <;> linarith
        dsimp only [periodicFrameMap, quarterFrameMap]
        rw [hfl, hp0]
        have hsub : (k : ℝ) + 1 / 4 - (k : ℝ) = 1 / 4 := by ring
        rw [hsub, ite_eq_right (by norm_num : ¬ ((1 / 4 : ℝ) < 1 / 4)),
          ite_eq_left (by norm_num : (1 / 4 : ℝ) < 1 / 2)]
        change BraidClosure.mkR3 (tc (3 - 8 * (1 / 4)) r) r (p 1) =
          if (0 : ℕ) = 0 then BraidClosure.mkR3 r (tc (-1 + 8 * (1 / 4)) r) (p 1) else _
        rw [ite_eq_left rfl, show (3 : ℝ) - 8 * (1 / 4) = 1 by ring,
          show (-1 : ℝ) + 8 * (1 / 4) = 1 by ring, hTc_p1]
      · have hp0 : p 0 = (k : ℝ) + 1 / 2 := by norm_num at heq; linarith
        have hfl : Int.floor (p 0) = k := by
          rw [hp0, Int.floor_eq_iff]; constructor <;> linarith
        dsimp only [periodicFrameMap, quarterFrameMap]
        rw [hfl, hp0]
        have hsub : (k : ℝ) + 1 / 2 - (k : ℝ) = 1 / 2 := by ring
        rw [hsub, ite_eq_right (by norm_num : ¬ ((1 / 2 : ℝ) < 1 / 4)),
          ite_eq_right (by norm_num : ¬ ((1 / 2 : ℝ) < 1 / 2)),
          ite_eq_left (by norm_num : (1 / 2 : ℝ) < 3 / 4)]
        change BraidClosure.mkR3 (-(1 / 2 + (1 / 2) * p 2)) (tc (5 - 8 * (1 / 2)) (1 / 2 + (1 / 2) * p 2)) (p 1) =
          if (1 : ℕ) = 0 then _ else if (1 : ℕ) = 1 then
            BraidClosure.mkR3 (tc (3 - 8 * (1 / 2)) (1 / 2 + (1 / 2) * p 2)) (1 / 2 + (1 / 2) * p 2) (p 1) else _
        rw [ite_eq_right one_ne_zero, ite_eq_left rfl, show (5 : ℝ) - 8 * (1 / 2) = 1 by ring,
          show (3 : ℝ) - 8 * (1 / 2) = -1 by ring,
          show (1 / 2 : ℝ) + (1 / 2) * p 2 = r from rfl, hTc_p1, hTc_m1]
      · have hp0 : p 0 = (k : ℝ) + 3 / 4 := by norm_num at heq; linarith
        have hfl : Int.floor (p 0) = k := by
          rw [hp0, Int.floor_eq_iff]; constructor <;> linarith
        dsimp only [periodicFrameMap, quarterFrameMap]
        rw [hfl, hp0]
        have hsub : (k : ℝ) + 3 / 4 - (k : ℝ) = 3 / 4 := by ring
        rw [hsub, ite_eq_right (by norm_num : ¬ ((3 / 4 : ℝ) < 1 / 4)),
          ite_eq_right (by norm_num : ¬ ((3 / 4 : ℝ) < 1 / 2)),
          ite_eq_right (by norm_num : ¬ ((3 / 4 : ℝ) < 3 / 4))]
        change BraidClosure.mkR3 (tc (-7 + 8 * (3 / 4)) (1 / 2 + (1 / 2) * p 2)) (-(1 / 2 + (1 / 2) * p 2)) (p 1) =
          if (2 : ℕ) = 0 then _ else if (2 : ℕ) = 1 then _ else if (2 : ℕ) = 2 then
            BraidClosure.mkR3 (-(1 / 2 + (1 / 2) * p 2)) (tc (5 - 8 * (3 / 4)) (1 / 2 + (1 / 2) * p 2)) (p 1) else _
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl,
          show (-7 : ℝ) + 8 * (3 / 4) = -1 by ring,
          show (5 : ℝ) - 8 * (3 / 4) = -1 by ring,
          show (1 / 2 : ℝ) + (1 / 2) * p 2 = r from rfl, hTc_m1]
      · have hp0 : p 0 = (k : ℝ) + 1 := by norm_num at heq; linarith
        have hfl : Int.floor (p 0) = k + 1 := by
          rw [hp0, Int.floor_eq_iff]; push_cast; constructor <;> linarith
        dsimp only [periodicFrameMap, quarterFrameMap]
        rw [hfl, hp0, Int.cast_add, Int.cast_one]
        have hsub1 : (k : ℝ) + 1 - ((k : ℝ) + 1) = 0 := by ring
        have hsub2 : (k : ℝ) + 1 - (k : ℝ) = 1 := by ring
        rw [hsub1, hsub2, ite_eq_left (by norm_num : (0 : ℝ) < 1 / 4)]
        change BraidClosure.mkR3 (1 / 2 + (1 / 2) * p 2) (tc (-1 + 8 * 0) (1 / 2 + (1 / 2) * p 2)) (p 1) =
          if (3 : ℕ) = 0 then _ else if (3 : ℕ) = 1 then _ else if (3 : ℕ) = 2 then _ else
            BraidClosure.mkR3 (tc (-7 + 8 * 1) (1 / 2 + (1 / 2) * p 2)) (-(1 / 2 + (1 / 2) * p 2)) (p 1)
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          show (-1 : ℝ) + 8 * 0 = -1 by ring,
          show (-7 : ℝ) + 8 * 1 = 1 by ring,
          show (1 / 2 : ℝ) + (1 / 2) * p 2 = r from rfl, hTc_m1, hTc_p1]

  have hClosedSlab : ∀ a b : ℝ, IsClosed (stripSlab3 a b) := by
    intro a b
    unfold stripSlab3
    exact (isClosed_le continuous_const (hCont_coord 0)).inter
      ((isClosed_le (hCont_coord 0) continuous_const).inter
        ((isClosed_le (hCont_coord 1).abs continuous_const).inter
          ((isClosed_le continuous_const (hCont_coord 2)).inter
            (isClosed_le (hCont_coord 2) continuous_const))))

  have hCompSlab : ∀ a b : ℝ, IsCompact (stripSlab3 a b) := by
    intro a b
    let B : ℝ := max (max (|a|) (|b|)) 1
    have hB0 : 0 ≤ B := le_trans zero_le_one (le_max_right _ _)
    refine hCompactOfBound B hB0 (hClosedSlab a b) ?_
    intro p hp
    have haB : |a| ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
    have hbB : |b| ≤ B := le_trans (le_max_right _ _) (le_max_left _ _)
    have h1B : (1 : ℝ) ≤ B := le_max_right _ _
    have ha_lo : -B ≤ a := by linarith [(abs_le.mp haB).1]
    have hb_hi : b ≤ B := by linarith [(abs_le.mp hbB).2]
    exact ⟨abs_le.mpr ⟨by linarith [hp.1], by linarith [hp.2.1]⟩,
      by linarith [hp.2.2.1],
      abs_le.mpr ⟨by linarith [hp.2.2.2.1], by linarith [hp.2.2.2.2]⟩⟩

  let slabCell : ℝ → ℝ → PolyCell3 := fun a b =>
    [(BraidClosure.mkR3 (-1) 0 0, -a), (BraidClosure.mkR3 1 0 0, b),
     (BraidClosure.mkR3 0 1 0, 3 / 16), (BraidClosure.mkR3 0 (-1) 0, 3 / 16),
     (BraidClosure.mkR3 0 0 (-1), 0), (BraidClosure.mkR3 0 0 1, 1)]

  have hPartSlab : ∀ a b : ℝ, a < b → IsPolyCellPartition (stripSlab3 a b) [slabCell a b] := by
    intro a b hab
    refine hSingleCellPart (slabCell a b) (BraidClosure.mkR3 ((a + b) / 2) 0 (1 / 2)) ?_ ?_
    · ext x
      simp only [polyCellSet, slabCell, stripSlab3, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Set.mem_ofPred_eq, hInner_mk]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩,
          by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3, h4, h5⟩
        rcases abs_le.mp h3 with ⟨h3a, h3b⟩
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · simp only [slabCell, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        hInner_mk]
      change (-1 : ℝ) * ((a + b) / 2) + 0 * 0 + 0 * (1 / 2) < -a ∧
        1 * ((a + b) / 2) + 0 * 0 + 0 * (1 / 2) < b ∧
        0 * ((a + b) / 2) + 1 * 0 + 0 * (1 / 2) < 3 / 16 ∧
        0 * ((a + b) / 2) + (-1) * 0 + 0 * (1 / 2) < 3 / 16 ∧
        0 * ((a + b) / 2) + 0 * 0 + (-1) * (1 / 2) < 0 ∧
        0 * ((a + b) / 2) + 0 * 0 + 1 * (1 / 2) < 1
      refine ⟨by linarith, by linarith, by norm_num, by norm_num, by norm_num, by norm_num⟩

  have hQuarterPA : ∀ (k : ℤ) (j : Fin 4),
      IsPiecewiseAffineMapOn
        (stripSlab3 ((k : ℝ) + (j.val : ℝ) / 4) ((k : ℝ) + ((j.val : ℝ) + 1) / 4))
        periodicFrameMap := by
    intro k j
    let a : ℝ := (k : ℝ) + (j.val : ℝ) / 4
    let b : ℝ := (k : ℝ) + ((j.val : ℝ) + 1) / 4
    have hab : a < b := by dsimp only [a, b]; linarith
    have hPart := hPartSlab a b hab
    have hrPA : IsGlobalPA (fun p : R3 => 1 / 2 + (1 / 2) * p 2) :=
      hAddPA (hConstPA (1 / 2)) (hSmulPA (1 / 2) _ hCoordPA2)
    have hτPA : IsGlobalPA (fun p : R3 => p 0 - (k : ℝ)) :=
      hSubPA hCoordPA0 (hConstPA (k : ℝ))
    have hPA_q : IsPiecewiseAffineMapOn (stripSlab3 a b) (quarterFrameMap k j) := by
      fin_cases j
      · exact hMkPA _ _ _ _ _ hPart hrPA
          (hTcPA (hAddPA (hConstPA (-1)) (hSmulPA 8 _ hτPA)) hrPA) hCoordPA1
      · exact hMkPA _ _ _ _ _ hPart
          (hTcPA (hSubPA (hConstPA 3) (hSmulPA 8 _ hτPA)) hrPA) hrPA hCoordPA1
      · exact hMkPA _ _ _ _ _ hPart (hNegPA hrPA)
          (hTcPA (hSubPA (hConstPA 5) (hSmulPA 8 _ hτPA)) hrPA) hCoordPA1
      · exact hMkPA _ _ _ _ _ hPart
          (hTcPA (hAddPA (hConstPA (-7)) (hSmulPA 8 _ hτPA)) hrPA) (hNegPA hrPA) hCoordPA1
    refine hPA_congr hPA_q ?_
    intro p hp
    exact hQuarterEq k j p ⟨hp.2.2.2.1, hp.2.2.2.2⟩ hp.1 hp.2.1

  have hPerSlabPA : ∀ M : ℕ, 1 ≤ M →
      IsPiecewiseAffineMapOn (stripSlab3 (-(M : ℝ)) (M : ℝ)) periodicFrameMap := by
    intro M hM
    let m₀ : ℤ := -(M : ℤ)
    have hSingleStep : ∀ n : ℕ,
        IsPiecewiseAffineMapOn
          (stripSlab3 ((m₀ : ℝ) + (n : ℝ) / 4) ((m₀ : ℝ) + ((n + 1 : ℕ) : ℝ) / 4))
          periodicFrameMap := by
      intro n
      let k : ℤ := m₀ + (n / 4 : ℕ)
      let j : Fin 4 := ⟨n % 4, Nat.mod_lt n (by norm_num)⟩
      have hdiv : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
      have hdiv_r : (4 : ℝ) * ((n / 4 : ℕ) : ℝ) + ((n % 4 : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast hdiv
      have ha_eq : (m₀ : ℝ) + (n : ℝ) / 4 = (k : ℝ) + (j.val : ℝ) / 4 := by
        dsimp only [k, j]
        rw [Int.cast_add, Int.cast_natCast]
        linarith
      have hb_eq : (m₀ : ℝ) + ((n + 1 : ℕ) : ℝ) / 4 = (k : ℝ) + ((j.val : ℝ) + 1) / 4 := by
        dsimp only [k, j]
        rw [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_natCast]
        linarith
      rw [ha_eq, hb_eq]
      exact hQuarterPA k j
    have hUnionSlab : ∀ a b c : ℝ, a ≤ b → b ≤ c →
        stripSlab3 a b ∪ stripSlab3 b c = stripSlab3 a c := by
      intro a b c hab hbc
      ext p
      simp only [stripSlab3, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (hp | hp)
        · exact ⟨hp.1, le_trans hp.2.1 hbc, hp.2.2⟩
        · exact ⟨le_trans hab hp.1, hp.2.1, hp.2.2⟩
      · intro hp
        rcases le_total (p 0) b with hle | hge
        · exact Or.inl ⟨hp.1, hle, hp.2.2⟩
        · exact Or.inr ⟨hge, hp.2.1, hp.2.2⟩
    have hDisjSlab : ∀ a b c : ℝ,
        Disjoint (interior (stripSlab3 a b)) (interior (stripSlab3 b c)) := by
      intro a b c
      refine (hDisjHalfspace (BraidClosure.mkR3 1 0 0) b ?_ ?_ ?_).symm
      · intro h0
        have : (BraidClosure.mkR3 1 0 0) 0 = (0 : R3) 0 := congrArg (fun x : R3 => x 0) h0
        change (1 : ℝ) = 0 at this
        norm_num at this
      · intro x hx; rw [hInner_mk]; linarith [hx.1]
      · intro x hx; rw [hInner_mk]; linarith [hx.2.1]
    have hInd : ∀ t : ℕ,
        IsPiecewiseAffineMapOn
          (stripSlab3 (m₀ : ℝ) ((m₀ : ℝ) + ((t + 1 : ℕ) : ℝ) / 4))
          periodicFrameMap := by
      intro t
      induction t with
      | zero =>
          simpa only [Nat.cast_zero, zero_div, add_zero] using hSingleStep 0
      | succ t ih =>
          let a : ℝ := (m₀ : ℝ)
          let b : ℝ := (m₀ : ℝ) + ((t + 1 : ℕ) : ℝ) / 4
          let c : ℝ := (m₀ : ℝ) + ((t + 1 + 1 : ℕ) : ℝ) / 4
          have hab : a ≤ b := by
            dsimp only [a, b]
            have : (0 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            linarith
          have hbc : b ≤ c := by
            dsimp only [b, c]; push_cast; linarith
          rw [← hUnionSlab a b c hab hbc]
          exact hPastePA (hClosedSlab a b) (hClosedSlab b c) (hDisjSlab a b c)
            ih (hSingleStep (t + 1)) (Set.eqOn_refl _ _) (Set.eqOn_refl _ _)
    have hInst := hInd (8 * M - 1)
    have ht_add : 8 * M - 1 + 1 = 8 * M := by omega
    rw [ht_add] at hInst
    have hm₀_eq : (m₀ : ℝ) = -(M : ℝ) := by dsimp only [m₀]; push_cast; ring
    have htop_eq : -(M : ℝ) + ((8 * M : ℕ) : ℝ) / 4 = (M : ℝ) := by
      push_cast; ring
    rw [hm₀_eq] at hInst
    rwa [htop_eq] at hInst

  
  let framePrismE : ℝ → Set R3 := fun ζ =>
    {w : R3 | 1 / 2 ≤ w 0 ∧ w 0 ≤ 1 ∧ -w 0 ≤ w 1 ∧ w 1 ≤ w 0 ∧ |w 2| ≤ ζ}
  let framePrismN : ℝ → Set R3 := fun ζ =>
    {w : R3 | 1 / 2 ≤ w 1 ∧ w 1 ≤ 1 ∧ -w 1 ≤ w 0 ∧ w 0 ≤ w 1 ∧ |w 2| ≤ ζ}
  let framePrismW : ℝ → Set R3 := fun ζ =>
    {w : R3 | -1 ≤ w 0 ∧ w 0 ≤ -(1 / 2) ∧ w 0 ≤ w 1 ∧ w 1 ≤ -w 0 ∧ |w 2| ≤ ζ}
  let framePrismS : ℝ → Set R3 := fun ζ =>
    {w : R3 | -1 ≤ w 1 ∧ w 1 ≤ -(1 / 2) ∧ w 1 ≤ w 0 ∧ w 0 ≤ -w 1 ∧ |w 2| ≤ ζ}

  let cellFrameE : ℝ → PolyCell3 := fun ζ =>
    [(BraidClosure.mkR3 (-1) 0 0, -(1 / 2)), (BraidClosure.mkR3 1 0 0, 1),
     (BraidClosure.mkR3 (-1) (-1) 0, 0), (BraidClosure.mkR3 (-1) 1 0, 0),
     (BraidClosure.mkR3 0 0 1, ζ), (BraidClosure.mkR3 0 0 (-1), ζ)]
  let cellFrameN : ℝ → PolyCell3 := fun ζ =>
    [(BraidClosure.mkR3 0 (-1) 0, -(1 / 2)), (BraidClosure.mkR3 0 1 0, 1),
     (BraidClosure.mkR3 (-1) (-1) 0, 0), (BraidClosure.mkR3 1 (-1) 0, 0),
     (BraidClosure.mkR3 0 0 1, ζ), (BraidClosure.mkR3 0 0 (-1), ζ)]
  let cellFrameW : ℝ → PolyCell3 := fun ζ =>
    [(BraidClosure.mkR3 (-1) 0 0, 1), (BraidClosure.mkR3 1 0 0, -(1 / 2)),
     (BraidClosure.mkR3 1 (-1) 0, 0), (BraidClosure.mkR3 1 1 0, 0),
     (BraidClosure.mkR3 0 0 1, ζ), (BraidClosure.mkR3 0 0 (-1), ζ)]
  let cellFrameS : ℝ → PolyCell3 := fun ζ =>
    [(BraidClosure.mkR3 0 (-1) 0, 1), (BraidClosure.mkR3 0 1 0, -(1 / 2)),
     (BraidClosure.mkR3 (-1) 1 0, 0), (BraidClosure.mkR3 1 1 0, 0),
     (BraidClosure.mkR3 0 0 1, ζ), (BraidClosure.mkR3 0 0 (-1), ζ)]

  have hPartPrismE : ∀ ζ : ℝ, 0 < ζ → IsPolyCellPartition (framePrismE ζ) [cellFrameE ζ] := by
    intro ζ hζ
    refine hSingleCellPart (cellFrameE ζ) (BraidClosure.mkR3 (3 / 4) 0 0) ?_ ?_
    · ext w
      simp only [polyCellSet, cellFrameE, framePrismE, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Set.mem_ofPred_eq, hInner_mk]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        exact ⟨by linarith, by linarith, by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · rintro ⟨h1, h2, h3, h4, h5⟩
        rcases abs_le.mp h5 with ⟨h5a, h5b⟩
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · simp only [cellFrameE, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        hInner_mk]
      change (-1 : ℝ) * (3 / 4) + 0 * 0 + 0 * 0 < -(1 / 2) ∧
        1 * (3 / 4) + 0 * 0 + 0 * 0 < 1 ∧
        (-1) * (3 / 4) + (-1) * 0 + 0 * 0 < 0 ∧
        (-1) * (3 / 4) + 1 * 0 + 0 * 0 < 0 ∧
        0 * (3 / 4) + 0 * 0 + 1 * 0 < ζ ∧
        0 * (3 / 4) + 0 * 0 + (-1) * 0 < ζ
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by linarith, by linarith⟩

  have hPartPrismN : ∀ ζ : ℝ, 0 < ζ → IsPolyCellPartition (framePrismN ζ) [cellFrameN ζ] := by
    intro ζ hζ
    refine hSingleCellPart (cellFrameN ζ) (BraidClosure.mkR3 0 (3 / 4) 0) ?_ ?_
    · ext w
      simp only [polyCellSet, cellFrameN, framePrismN, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Set.mem_ofPred_eq, hInner_mk]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        exact ⟨by linarith, by linarith, by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · rintro ⟨h1, h2, h3, h4, h5⟩
        rcases abs_le.mp h5 with ⟨h5a, h5b⟩
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · simp only [cellFrameN, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        hInner_mk]
      change (0 : ℝ) * 0 + (-1) * (3 / 4) + 0 * 0 < -(1 / 2) ∧
        0 * 0 + 1 * (3 / 4) + 0 * 0 < 1 ∧
        (-1) * 0 + (-1) * (3 / 4) + 0 * 0 < 0 ∧
        1 * 0 + (-1) * (3 / 4) + 0 * 0 < 0 ∧
        0 * 0 + 0 * (3 / 4) + 1 * 0 < ζ ∧
        0 * 0 + 0 * (3 / 4) + (-1) * 0 < ζ
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by linarith, by linarith⟩

  have hPartPrismW : ∀ ζ : ℝ, 0 < ζ → IsPolyCellPartition (framePrismW ζ) [cellFrameW ζ] := by
    intro ζ hζ
    refine hSingleCellPart (cellFrameW ζ) (BraidClosure.mkR3 (-(3 / 4)) 0 0) ?_ ?_
    · ext w
      simp only [polyCellSet, cellFrameW, framePrismW, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Set.mem_ofPred_eq, hInner_mk]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        exact ⟨by linarith, by linarith, by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · rintro ⟨h1, h2, h3, h4, h5⟩
        rcases abs_le.mp h5 with ⟨h5a, h5b⟩
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · simp only [cellFrameW, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        hInner_mk]
      change (-1 : ℝ) * (-(3 / 4)) + 0 * 0 + 0 * 0 < 1 ∧
        1 * (-(3 / 4)) + 0 * 0 + 0 * 0 < -(1 / 2) ∧
        1 * (-(3 / 4)) + (-1) * 0 + 0 * 0 < 0 ∧
        1 * (-(3 / 4)) + 1 * 0 + 0 * 0 < 0 ∧
        0 * (-(3 / 4)) + 0 * 0 + 1 * 0 < ζ ∧
        0 * (-(3 / 4)) + 0 * 0 + (-1) * 0 < ζ
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by linarith, by linarith⟩

  have hPartPrismS : ∀ ζ : ℝ, 0 < ζ → IsPolyCellPartition (framePrismS ζ) [cellFrameS ζ] := by
    intro ζ hζ
    refine hSingleCellPart (cellFrameS ζ) (BraidClosure.mkR3 0 (-(3 / 4)) 0) ?_ ?_
    · ext w
      simp only [polyCellSet, cellFrameS, framePrismS, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Set.mem_ofPred_eq, hInner_mk]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        exact ⟨by linarith, by linarith, by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · rintro ⟨h1, h2, h3, h4, h5⟩
        rcases abs_le.mp h5 with ⟨h5a, h5b⟩
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · simp only [cellFrameS, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        hInner_mk]
      change (0 : ℝ) * 0 + (-1) * (-(3 / 4)) + 0 * 0 < 1 ∧
        0 * 0 + 1 * (-(3 / 4)) + 0 * 0 < -(1 / 2) ∧
        (-1) * 0 + 1 * (-(3 / 4)) + 0 * 0 < 0 ∧
        1 * 0 + 1 * (-(3 / 4)) + 0 * 0 < 0 ∧
        0 * 0 + 0 * (-(3 / 4)) + 1 * 0 < ζ ∧
        0 * 0 + 0 * (-(3 / 4)) + (-1) * 0 < ζ
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by linarith, by linarith⟩

  have hDisjEN : ∀ ζ : ℝ, Disjoint (interior (framePrismE ζ)) (interior (framePrismN ζ)) := by
    intro ζ
    refine hDisjHalfspace (BraidClosure.mkR3 1 (-1) 0) 0 ?_ ?_ ?_
    · intro h0
      have : (BraidClosure.mkR3 1 (-1) 0) 0 = (0 : R3) 0 := congrArg (fun x : R3 => x 0) h0
      change (1 : ℝ) = 0 at this; norm_num at this
    · intro w hw; rw [hInner_mk]; linarith [hw.2.2.2.1]
    · intro w hw; rw [hInner_mk]; linarith [hw.2.2.2.1]

  have hDisjWS : ∀ ζ : ℝ, Disjoint (interior (framePrismW ζ)) (interior (framePrismS ζ)) := by
    intro ζ
    refine hDisjHalfspace (BraidClosure.mkR3 (-1) 1 0) 0 ?_ ?_ ?_
    · intro h0
      have : (BraidClosure.mkR3 (-1) 1 0) 0 = (0 : R3) 0 := congrArg (fun x : R3 => x 0) h0
      change (-1 : ℝ) = 0 at this; norm_num at this
    · intro w hw; rw [hInner_mk]; linarith [hw.2.2.1]
    · intro w hw; rw [hInner_mk]; linarith [hw.2.2.1]

  have hDisjEN_WS : ∀ ζ : ℝ,
      Disjoint (interior (framePrismE ζ ∪ framePrismN ζ))
        (interior (framePrismW ζ ∪ framePrismS ζ)) := by
    intro ζ
    refine hDisjHalfspace (BraidClosure.mkR3 1 1 0) 0 ?_ ?_ ?_
    · intro h0
      have : (BraidClosure.mkR3 1 1 0) 0 = (0 : R3) 0 := congrArg (fun x : R3 => x 0) h0
      change (1 : ℝ) = 0 at this; norm_num at this
    · rintro w (hw | hw) <;> rw [hInner_mk] <;> linarith [hw.2.2.1]
    · rintro w (hw | hw) <;> rw [hInner_mk] <;> linarith [hw.2.2.2.1]

  have hPrismMax : ∀ ζ : ℝ, ∀ w : R3,
      (w ∈ framePrismE ζ → max (|w 0|) (|w 1|) = w 0) ∧
      (w ∈ framePrismN ζ → max (|w 0|) (|w 1|) = w 1) ∧
      (w ∈ framePrismW ζ → max (|w 0|) (|w 1|) = -w 0) ∧
      (w ∈ framePrismS ζ → max (|w 0|) (|w 1|) = -w 1) := by
    intro ζ w
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hw
      have h0 : |w 0| = w 0 := abs_of_nonneg (by linarith [hw.1])
      rw [h0]
      exact max_eq_left (abs_le.mpr ⟨hw.2.2.1, hw.2.2.2.1⟩)
    · intro hw
      have h1 : |w 1| = w 1 := abs_of_nonneg (by linarith [hw.1])
      rw [h1]
      exact max_eq_right (abs_le.mpr ⟨hw.2.2.1, hw.2.2.2.1⟩)
    · intro hw
      have h0 : |w 0| = -w 0 := abs_of_nonpos (by linarith [hw.2.1])
      rw [h0]
      exact max_eq_left (abs_le.mpr ⟨by linarith [hw.2.2.1], hw.2.2.2.1⟩)
    · intro hw
      have h1 : |w 1| = -w 1 := abs_of_nonpos (by linarith [hw.2.1])
      rw [h1]
      exact max_eq_right (abs_le.mpr ⟨by linarith [hw.2.2.1], hw.2.2.2.1⟩)

  have hUnionPrisms : ∀ ζ : ℝ,
      (framePrismE ζ ∪ framePrismN ζ) ∪ (framePrismW ζ ∪ framePrismS ζ) =
        {w : R3 | 1 / 2 ≤ max (|w 0|) (|w 1|) ∧ max (|w 0|) (|w 1|) ≤ 1 ∧ |w 2| ≤ ζ} := by
    intro ζ
    ext w
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ((hw | hw) | (hw | hw))
      · rw [(hPrismMax ζ w).1 hw]; exact ⟨hw.1, hw.2.1, hw.2.2.2.2⟩
      · rw [(hPrismMax ζ w).2.1 hw]; exact ⟨hw.1, hw.2.1, hw.2.2.2.2⟩
      · rw [(hPrismMax ζ w).2.2.1 hw]; exact ⟨by linarith [hw.2.1], by linarith [hw.1], hw.2.2.2.2⟩
      · rw [(hPrismMax ζ w).2.2.2 hw]; exact ⟨by linarith [hw.2.1], by linarith [hw.1], hw.2.2.2.2⟩
    · rintro ⟨hlo, hhi, hz⟩
      rcases le_total (|w 1|) (|w 0|) with h0 | h1
      · have hmax : max (|w 0|) (|w 1|) = |w 0| := max_eq_left h0
        rw [hmax] at hlo hhi
        rcases le_or_gt 0 (w 0) with hp | hn
        · rw [abs_of_nonneg hp] at hlo hhi h0
          rcases abs_le.mp h0 with ⟨h1a, h1b⟩
          exact Or.inl (Or.inl ⟨hlo, hhi, h1a, h1b, hz⟩)
        · rw [abs_of_neg hn] at hlo hhi h0
          rcases abs_le.mp h0 with ⟨h1a, h1b⟩
          exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, h1b, hz⟩)
      · have hmax : max (|w 0|) (|w 1|) = |w 1| := max_eq_right h1
        rw [hmax] at hlo hhi
        rcases le_or_gt 0 (w 1) with hp | hn
        · rw [abs_of_nonneg hp] at hlo hhi h1
          rcases abs_le.mp h1 with ⟨h0a, h0b⟩
          exact Or.inl (Or.inr ⟨hlo, hhi, h0a, h0b, hz⟩)
        · rw [abs_of_neg hn] at hlo hhi h1
          rcases abs_le.mp h1 with ⟨h0a, h0b⟩
          exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith, h0b, hz⟩)

  have hPart532 : ∃ cells_532 : List PolyCell3,
      IsPolyCellPartition (cubeFrame316 ∩ cubeBox532) cells_532 := by
    have hSet532 : cubeFrame316 ∩ cubeBox532 =
        (framePrismE (5 / 32) ∪ framePrismN (5 / 32)) ∪
          (framePrismW (5 / 32) ∪ framePrismS (5 / 32)) := by
      rw [hUnionPrisms (5 / 32)]
      ext w
      simp only [cubeFrame316, cubeBox532, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨h1, h2, _⟩, ⟨_, h4⟩⟩
        exact ⟨h1, h2, h4⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h2, by linarith⟩, ⟨h2, h3⟩⟩
    refine ⟨([cellFrameE (5 / 32)] ++ [cellFrameN (5 / 32)]) ++
      ([cellFrameW (5 / 32)] ++ [cellFrameS (5 / 32)]), ?_⟩
    rw [hSet532]
    exact hAppendPart
      (hAppendPart (hPartPrismE _ (by norm_num)) (hPartPrismN _ (by norm_num)) (hDisjEN _))
      (hAppendPart (hPartPrismW _ (by norm_num)) (hPartPrismS _ (by norm_num)) (hDisjWS _))
      (hDisjEN_WS _)

  have hClosedPrismE : IsClosed (framePrismE (3 / 16)) :=
    (isClosed_le continuous_const (hCont_coord 0)).inter
      ((isClosed_le (hCont_coord 0) continuous_const).inter
        ((isClosed_le (hCont_coord 0).neg (hCont_coord 1)).inter
          ((isClosed_le (hCont_coord 1) (hCont_coord 0)).inter
            (isClosed_le (hCont_coord 2).abs continuous_const))))
  have hClosedPrismN : IsClosed (framePrismN (3 / 16)) :=
    (isClosed_le continuous_const (hCont_coord 1)).inter
      ((isClosed_le (hCont_coord 1) continuous_const).inter
        ((isClosed_le (hCont_coord 1).neg (hCont_coord 0)).inter
          ((isClosed_le (hCont_coord 0) (hCont_coord 1)).inter
            (isClosed_le (hCont_coord 2).abs continuous_const))))
  have hClosedPrismW : IsClosed (framePrismW (3 / 16)) :=
    (isClosed_le continuous_const (hCont_coord 0)).inter
      ((isClosed_le (hCont_coord 0) continuous_const).inter
        ((isClosed_le (hCont_coord 0) (hCont_coord 1)).inter
          ((isClosed_le (hCont_coord 1) (hCont_coord 0).neg).inter
            (isClosed_le (hCont_coord 2).abs continuous_const))))
  have hClosedPrismS : IsClosed (framePrismS (3 / 16)) :=
    (isClosed_le continuous_const (hCont_coord 1)).inter
      ((isClosed_le (hCont_coord 1) continuous_const).inter
        ((isClosed_le (hCont_coord 1) (hCont_coord 0)).inter
          ((isClosed_le (hCont_coord 0) (hCont_coord 1).neg).inter
            (isClosed_le (hCont_coord 2).abs continuous_const))))
  have hClosedFrame316 : IsClosed cubeFrame316 := by
    rw [show cubeFrame316 = (framePrismE (3 / 16) ∪ framePrismN (3 / 16)) ∪
      (framePrismW (3 / 16) ∪ framePrismS (3 / 16)) from (hUnionPrisms (3 / 16)).symm]
    exact (hClosedPrismE.union hClosedPrismN).union (hClosedPrismW.union hClosedPrismS)

  have hCompFrame316 : IsCompact cubeFrame316 := by
    refine hCompactOfBound 1 zero_le_one hClosedFrame316 ?_
    intro w hw
    exact ⟨le_trans (le_max_left _ _) hw.2.1,
      le_trans (le_max_right _ _) hw.2.1,
      by linarith [hw.2.2]⟩
  have hSubPrismFrame : ∀ {P : Set R3}, P ⊆ cubeFrame316 → IsClosed P → IsCompact P :=
    fun hSub hCl => IsCompact.of_isClosed_subset hCompFrame316 hCl hSub
  have hSubE : framePrismE (3 / 16) ⊆ cubeFrame316 := by
    rw [show cubeFrame316 = _ from (hUnionPrisms (3 / 16)).symm]
    exact fun _ hw => Or.inl (Or.inl hw)
  have hSubN : framePrismN (3 / 16) ⊆ cubeFrame316 := by
    rw [show cubeFrame316 = _ from (hUnionPrisms (3 / 16)).symm]
    exact fun _ hw => Or.inl (Or.inr hw)
  have hSubW : framePrismW (3 / 16) ⊆ cubeFrame316 := by
    rw [show cubeFrame316 = _ from (hUnionPrisms (3 / 16)).symm]
    exact fun _ hw => Or.inr (Or.inl hw)
  have hSubS : framePrismS (3 / 16) ⊆ cubeFrame316 := by
    rw [show cubeFrame316 = _ from (hUnionPrisms (3 / 16)).symm]
    exact fun _ hw => Or.inr (Or.inr hw)
  have hCompPrismE : IsCompact (framePrismE (3 / 16)) := hSubPrismFrame hSubE hClosedPrismE
  have hCompPrismN : IsCompact (framePrismN (3 / 16)) := hSubPrismFrame hSubN hClosedPrismN
  have hCompPrismW : IsCompact (framePrismW (3 / 16)) := hSubPrismFrame hSubW hClosedPrismW
  have hCompPrismS : IsCompact (framePrismS (3 / 16)) := hSubPrismFrame hSubS hClosedPrismS

  let liftPrismE : R3 → R3 := fun w =>
    BraidClosure.mkR3 ((1 + tcInv (w 1) (w 0)) / 8) (w 2) (2 * w 0 - 1)
  let liftPrismN : R3 → R3 := fun w =>
    BraidClosure.mkR3 ((3 - tcInv (w 0) (w 1)) / 8) (w 2) (2 * w 1 - 1)
  let liftPrismW : R3 → R3 := fun w =>
    BraidClosure.mkR3 ((5 - tcInv (w 1) (-w 0)) / 8) (w 2) (-2 * w 0 - 1)
  let liftPrismS : R3 → R3 := fun w =>
    BraidClosure.mkR3 ((7 + tcInv (w 0) (-w 1)) / 8) (w 2) (-2 * w 1 - 1)

  let frameLiftCanon : R3 → R3 := fun w =>
    if 1 / 2 ≤ w 0 ∧ -w 0 ≤ w 1 ∧ w 1 ≤ w 0 then liftPrismE w
    else if 1 / 2 ≤ w 1 ∧ -w 1 ≤ w 0 ∧ w 0 ≤ w 1 then liftPrismN w
    else if w 0 ≤ -(1 / 2) ∧ w 0 ≤ w 1 ∧ w 1 ≤ -w 0 then liftPrismW w
    else liftPrismS w

  let pushFrameMap : (R3 → R3) → R3 → R3 := fun F w =>
    periodicFrameMap (F (frameLiftCanon w))

  have hPA_liftE : IsPiecewiseAffineMapOn (framePrismE (3 / 16)) liftPrismE :=
    hMkPA _ _ _ _ _ (hPartPrismE _ (by norm_num))
      (hDivPA 8 (hAddPA (hConstPA 1) (hTcInvPA hCoordPA1 hCoordPA0)))
      hCoordPA2
      (hSubPA (hSmulPA 2 _ hCoordPA0) (hConstPA 1))
  have hPA_liftN : IsPiecewiseAffineMapOn (framePrismN (3 / 16)) liftPrismN :=
    hMkPA _ _ _ _ _ (hPartPrismN _ (by norm_num))
      (hDivPA 8 (hSubPA (hConstPA 3) (hTcInvPA hCoordPA0 hCoordPA1)))
      hCoordPA2
      (hSubPA (hSmulPA 2 _ hCoordPA1) (hConstPA 1))
  have hPA_liftW : IsPiecewiseAffineMapOn (framePrismW (3 / 16)) liftPrismW :=
    hMkPA _ _ _ _ _ (hPartPrismW _ (by norm_num))
      (hDivPA 8 (hSubPA (hConstPA 5) (hTcInvPA hCoordPA1 (hNegPA hCoordPA0))))
      hCoordPA2
      (hSubPA (hSmulPA (-2) _ hCoordPA0) (hConstPA 1))
  have hPA_liftS : IsPiecewiseAffineMapOn (framePrismS (3 / 16)) liftPrismS :=
    hMkPA _ _ _ _ _ (hPartPrismS _ (by norm_num))
      (hDivPA 8 (hAddPA (hConstPA 7) (hTcInvPA hCoordPA0 (hNegPA hCoordPA1))))
      hCoordPA2
      (hSubPA (hSmulPA (-2) _ hCoordPA1) (hConstPA 1))

  have hLiftE_props : ∀ w ∈ framePrismE (3 / 16),
      liftPrismE w ∈ stripSlab3 0 1 ∧
      (liftPrismE w) 1 = w 2 ∧
      (liftPrismE w) 2 = 2 * max (|w 0|) (|w 1|) - 1 ∧
      periodicFrameMap (liftPrismE w) = w := by
    intro w hw
    have hr_mem : w 0 ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨hw.1, hw.2.1⟩
    have hu_bd : |tcInv (w 1) (w 0)| ≤ 1 :=
      hTcInv_bound (w 1) (w 0) (abs_le.mpr ⟨hw.2.2.1, hw.2.2.2.1⟩) hr_mem
    rcases abs_le.mp hu_bd with ⟨hu_lo, hu_hi⟩
    have hp0_lo : (0 : ℝ) ≤ (liftPrismE w) 0 := by change 0 ≤ (1 + tcInv (w 1) (w 0)) / 8; linarith
    have hp0_14 : (liftPrismE w) 0 ≤ 1 / 4 := by change (1 + tcInv (w 1) (w 0)) / 8 ≤ 1 / 4; linarith
    have hp2_mem : (liftPrismE w) 2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by change 0 ≤ 2 * w 0 - 1; linarith [hw.1], by change 2 * w 0 - 1 ≤ 1; linarith [hw.2.1]⟩
    refine ⟨⟨hp0_lo, by linarith, hw.2.2.2.2, hp2_mem.1, hp2_mem.2⟩, rfl, ?_, ?_⟩
    · rw [(hPrismMax (3 / 16) w).1 hw]; rfl
    · rw [hQuarterEq 0 0 (liftPrismE w) hp2_mem (by norm_num; exact hp0_lo) (by norm_num; exact hp0_14)]
      dsimp only [quarterFrameMap, liftPrismE]
      apply hR3_ext
      · change 1 / 2 + (1 / 2) * (2 * w 0 - 1) = w 0; ring
      · change tc (-1 + 8 * ((1 + tcInv (w 1) (w 0)) / 8 - (0 : ℤ)))
          (1 / 2 + (1 / 2) * (2 * w 0 - 1)) = w 1
        rw [Int.cast_zero, show -1 + 8 * ((1 + tcInv (w 1) (w 0)) / 8 - 0) = tcInv (w 1) (w 0) by ring,
          show 1 / 2 + (1 / 2) * (2 * w 0 - 1) = w 0 by ring]
        exact hTc_right (w 1) (w 0) hw.1
      · rfl

  have hLiftN_props : ∀ w ∈ framePrismN (3 / 16),
      liftPrismN w ∈ stripSlab3 0 1 ∧
      (liftPrismN w) 1 = w 2 ∧
      (liftPrismN w) 2 = 2 * max (|w 0|) (|w 1|) - 1 ∧
      periodicFrameMap (liftPrismN w) = w := by
    intro w hw
    have hr_mem : w 1 ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨hw.1, hw.2.1⟩
    have hu_bd : |tcInv (w 0) (w 1)| ≤ 1 :=
      hTcInv_bound (w 0) (w 1) (abs_le.mpr ⟨hw.2.2.1, hw.2.2.2.1⟩) hr_mem
    rcases abs_le.mp hu_bd with ⟨hu_lo, hu_hi⟩
    have hp0_14 : (1 / 4 : ℝ) ≤ (liftPrismN w) 0 := by change 1 / 4 ≤ (3 - tcInv (w 0) (w 1)) / 8; linarith
    have hp0_12 : (liftPrismN w) 0 ≤ 1 / 2 := by change (3 - tcInv (w 0) (w 1)) / 8 ≤ 1 / 2; linarith
    have hp2_mem : (liftPrismN w) 2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by change 0 ≤ 2 * w 1 - 1; linarith [hw.1], by change 2 * w 1 - 1 ≤ 1; linarith [hw.2.1]⟩
    refine ⟨⟨by linarith, by linarith, hw.2.2.2.2, hp2_mem.1, hp2_mem.2⟩, rfl, ?_, ?_⟩
    · rw [(hPrismMax (3 / 16) w).2.1 hw]; rfl
    · rw [hQuarterEq 0 1 (liftPrismN w) hp2_mem (by norm_num; exact hp0_14) (by norm_num; linarith)]
      dsimp only [quarterFrameMap, liftPrismN]
      change (if (1 : ℕ) = 0 then _ else if (1 : ℕ) = 1 then _ else _) = w
      simp only [one_ne_zero, ↓reduceIte]
      apply hR3_ext
      · change tc (3 - 8 * ((3 - tcInv (w 0) (w 1)) / 8 - (0 : ℤ)))
          (1 / 2 + (1 / 2) * (2 * w 1 - 1)) = w 0
        rw [Int.cast_zero, show 3 - 8 * ((3 - tcInv (w 0) (w 1)) / 8 - 0) = tcInv (w 0) (w 1) by ring,
          show 1 / 2 + (1 / 2) * (2 * w 1 - 1) = w 1 by ring]
        exact hTc_right (w 0) (w 1) hw.1
      · change 1 / 2 + (1 / 2) * (2 * w 1 - 1) = w 1; ring
      · rfl

  have hLiftW_props : ∀ w ∈ framePrismW (3 / 16),
      liftPrismW w ∈ stripSlab3 0 1 ∧
      (liftPrismW w) 1 = w 2 ∧
      (liftPrismW w) 2 = 2 * max (|w 0|) (|w 1|) - 1 ∧
      periodicFrameMap (liftPrismW w) = w := by
    intro w hw
    have hr_mem : -w 0 ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hw.2.1], by linarith [hw.1]⟩
    have hu_bd : |tcInv (w 1) (-w 0)| ≤ 1 :=
      hTcInv_bound (w 1) (-w 0) (abs_le.mpr ⟨by linarith [hw.2.2.1], hw.2.2.2.1⟩) hr_mem
    rcases abs_le.mp hu_bd with ⟨hu_lo, hu_hi⟩
    have hp0_12 : (1 / 2 : ℝ) ≤ (liftPrismW w) 0 := by change 1 / 2 ≤ (5 - tcInv (w 1) (-w 0)) / 8; linarith
    have hp0_34 : (liftPrismW w) 0 ≤ 3 / 4 := by change (5 - tcInv (w 1) (-w 0)) / 8 ≤ 3 / 4; linarith
    have hp2_mem : (liftPrismW w) 2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by change 0 ≤ -2 * w 0 - 1; linarith [hw.2.1], by change -2 * w 0 - 1 ≤ 1; linarith [hw.1]⟩
    refine ⟨⟨by linarith, by linarith, hw.2.2.2.2, hp2_mem.1, hp2_mem.2⟩, rfl, ?_, ?_⟩
    · rw [(hPrismMax (3 / 16) w).2.2.1 hw]; change -2 * w 0 - 1 = 2 * (-w 0) - 1; ring
    · rw [hQuarterEq 0 2 (liftPrismW w) hp2_mem (by norm_num; linarith) (by norm_num; linarith)]
      dsimp only [quarterFrameMap, liftPrismW]
      change (if (2 : ℕ) = 0 then _ else if (2 : ℕ) = 1 then _ else if (2 : ℕ) = 2 then _ else _) = w
      simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
      apply hR3_ext
      · change -(1 / 2 + (1 / 2) * (-2 * w 0 - 1)) = w 0; ring
      · change tc (5 - 8 * ((5 - tcInv (w 1) (-w 0)) / 8 - (0 : ℤ)))
          (1 / 2 + (1 / 2) * (-2 * w 0 - 1)) = w 1
        rw [Int.cast_zero, show 5 - 8 * ((5 - tcInv (w 1) (-w 0)) / 8 - 0) = tcInv (w 1) (-w 0) by ring,
          show 1 / 2 + (1 / 2) * (-2 * w 0 - 1) = -w 0 by ring]
        exact hTc_right (w 1) (-w 0) hr_mem.1
      · rfl

  have hLiftS_props : ∀ w ∈ framePrismS (3 / 16),
      liftPrismS w ∈ stripSlab3 0 1 ∧
      (liftPrismS w) 1 = w 2 ∧
      (liftPrismS w) 2 = 2 * max (|w 0|) (|w 1|) - 1 ∧
      periodicFrameMap (liftPrismS w) = w := by
    intro w hw
    have hr_mem : -w 1 ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hw.2.1], by linarith [hw.1]⟩
    have hu_bd : |tcInv (w 0) (-w 1)| ≤ 1 :=
      hTcInv_bound (w 0) (-w 1) (abs_le.mpr ⟨by linarith [hw.2.2.1], hw.2.2.2.1⟩) hr_mem
    rcases abs_le.mp hu_bd with ⟨hu_lo, hu_hi⟩
    have hp0_34 : (3 / 4 : ℝ) ≤ (liftPrismS w) 0 := by change 3 / 4 ≤ (7 + tcInv (w 0) (-w 1)) / 8; linarith
    have hp0_1 : (liftPrismS w) 0 ≤ 1 := by change (7 + tcInv (w 0) (-w 1)) / 8 ≤ 1; linarith
    have hp2_mem : (liftPrismS w) 2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by change 0 ≤ -2 * w 1 - 1; linarith [hw.2.1], by change -2 * w 1 - 1 ≤ 1; linarith [hw.1]⟩
    refine ⟨⟨by linarith, hp0_1, hw.2.2.2.2, hp2_mem.1, hp2_mem.2⟩, rfl, ?_, ?_⟩
    · rw [(hPrismMax (3 / 16) w).2.2.2 hw]; change -2 * w 1 - 1 = 2 * (-w 1) - 1; ring
    · rw [hQuarterEq 0 3 (liftPrismS w) hp2_mem (by norm_num; linarith) (by norm_num; linarith)]
      dsimp only [quarterFrameMap, liftPrismS]
      change (if (3 : ℕ) = 0 then _ else if (3 : ℕ) = 1 then _ else if (3 : ℕ) = 2 then _ else _) = w
      simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
      apply hR3_ext
      · change tc (-7 + 8 * ((7 + tcInv (w 0) (-w 1)) / 8 - (0 : ℤ)))
          (1 / 2 + (1 / 2) * (-2 * w 1 - 1)) = w 0
        rw [Int.cast_zero, show -7 + 8 * ((7 + tcInv (w 0) (-w 1)) / 8 - 0) = tcInv (w 0) (-w 1) by ring,
          show 1 / 2 + (1 / 2) * (-2 * w 1 - 1) = -w 1 by ring]
        exact hTc_right (w 0) (-w 1) hr_mem.1
      · change -(1 / 2 + (1 / 2) * (-2 * w 1 - 1)) = w 1; ring
      · rfl

  have hCanonOnE : ∀ w ∈ framePrismE (3 / 16), frameLiftCanon w = liftPrismE w := by
    intro w hw
    dsimp only [frameLiftCanon]
    exact ite_eq_left ⟨hw.1, hw.2.2.1, hw.2.2.2.1⟩

  have hCanonOnN : ∀ w ∈ framePrismN (3 / 16), frameLiftCanon w = liftPrismN w := by
    intro w hw
    dsimp only [frameLiftCanon]
    by_cases hE : 1 / 2 ≤ w 0 ∧ -w 0 ≤ w 1 ∧ w 1 ≤ w 0
    · rw [ite_eq_left hE]
      have heq : w 0 = w 1 := le_antisymm hw.2.2.2.1 hE.2.2
      have hr : w 1 ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨hw.1, hw.2.1⟩
      have h1 : tcInv (w 1) (w 1) = 1 := (hTc_end (w 1) hr).2.2.2
      dsimp only [liftPrismE, liftPrismN]
      rw [heq, h1]
      apply hR3_ext
      · simp only [hMk0]; ring
      · rfl
      · rfl
    · rw [ite_eq_right hE, ite_eq_left ⟨hw.1, hw.2.2.1, hw.2.2.2.1⟩]

  have hCanonOnW : ∀ w ∈ framePrismW (3 / 16), frameLiftCanon w = liftPrismW w := by
    intro w hw
    dsimp only [frameLiftCanon]
    have hnE : ¬ (1 / 2 ≤ w 0 ∧ -w 0 ≤ w 1 ∧ w 1 ≤ w 0) := by
      intro hE; linarith [hw.2.1, hE.1]
    rw [ite_eq_right hnE]
    by_cases hN : 1 / 2 ≤ w 1 ∧ -w 1 ≤ w 0 ∧ w 0 ≤ w 1
    · rw [ite_eq_left hN]
      have heq : w 0 = -w 1 := le_antisymm (by linarith [hw.2.2.2.1]) hN.2.1
      have hr : w 1 ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨hN.1, by linarith [hw.1, heq]⟩
      obtain ⟨_, _, hm1, hp1⟩ := hTc_end (w 1) hr
      dsimp only [liftPrismN, liftPrismW]
      rw [heq, neg_neg, hm1, hp1]
      apply hR3_ext
      · simp only [hMk0]; ring
      · rfl
      · simp only [hMk2]; ring
    · rw [ite_eq_right hN, ite_eq_left ⟨hw.2.1, hw.2.2.1, hw.2.2.2.1⟩]

  have hCanonOnS : ∀ w ∈ framePrismS (3 / 16),
      frameLiftCanon w = liftPrismS w ∨
      (w ∈ framePrismE (3 / 16) ∧ liftPrismS w = frameLiftCanon w + BraidClosure.mkR3 1 0 0) := by
    intro w hw
    dsimp only [frameLiftCanon]
    have hnN : ¬ (1 / 2 ≤ w 1 ∧ -w 1 ≤ w 0 ∧ w 0 ≤ w 1) := by
      intro hN; linarith [hw.2.1, hN.1]
    by_cases hE : 1 / 2 ≤ w 0 ∧ -w 0 ≤ w 1 ∧ w 1 ≤ w 0
    · right
      rw [ite_eq_left hE]
      have hw0_le : w 0 ≤ 1 := by linarith [hw.1, hw.2.2.2.1]
      have hwE : w ∈ framePrismE (3 / 16) := ⟨hE.1, hw0_le, hE.2.1, hE.2.2, hw.2.2.2.2⟩
      have heq : w 1 = -w 0 := le_antisymm (by linarith [hw.2.2.2.1]) hE.2.1
      have hr : w 0 ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨hE.1, hw0_le⟩
      obtain ⟨_, _, hm1, hp1⟩ := hTc_end (w 0) hr
      refine ⟨hwE, ?_⟩
      dsimp only [liftPrismE, liftPrismS]
      rw [heq, neg_neg, hm1, hp1]
      apply hR3_ext
      · change (7 + 1 : ℝ) / 8 = (1 + -1) / 8 + 1; ring
      · change w 2 = w 2 + 0; ring
      · change -2 * -w 0 - 1 = (2 * w 0 - 1) + 0; ring
    · left
      rw [ite_eq_right hE, ite_eq_right hnN]
      by_cases hW : w 0 ≤ -(1 / 2) ∧ w 0 ≤ w 1 ∧ w 1 ≤ -w 0
      · rw [ite_eq_left hW]
        have heq : w 0 = w 1 := le_antisymm hW.2.1 hw.2.2.1
        have hr : -w 1 ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hw.2.1], by linarith [hw.1]⟩
        have hm1 : tcInv (w 1) (-w 1) = -1 := by
          simpa only [neg_neg] using (hTc_end (-w 1) hr).2.2.1
        dsimp only [liftPrismW, liftPrismS]
        rw [heq, hm1]
        apply hR3_ext
        · simp only [hMk0]; ring
        · rfl
        · rfl
      · rw [ite_eq_right hW]

  have hCanon_props : ∀ w ∈ cubeFrame316,
      frameLiftCanon w ∈ stripSlab3 0 1 ∧
      (frameLiftCanon w) 1 = w 2 ∧
      (frameLiftCanon w) 2 = 2 * max (|w 0|) (|w 1|) - 1 ∧
      periodicFrameMap (frameLiftCanon w) = w := by
    intro w hw
    rw [show cubeFrame316 = _ from (hUnionPrisms (3 / 16)).symm] at hw
    rcases hw with (hwE | hwN) | (hwW | hwS)
    · rw [hCanonOnE w hwE]; exact hLiftE_props w hwE
    · rw [hCanonOnN w hwN]; exact hLiftN_props w hwN
    · rw [hCanonOnW w hwW]; exact hLiftW_props w hwW
    · rcases hCanonOnS w hwS with hEqS | ⟨hwE, _⟩
      · rw [hEqS]; exact hLiftS_props w hwS
      · rw [hCanonOnE w hwE]; exact hLiftE_props w hwE

  have hMaster : ∀ F : R3 → R3,
      (∀ p : R3, F (p + BraidClosure.mkR3 1 0 0) = F p + BraidClosure.mkR3 1 0 0) →
      (∀ w ∈ framePrismE (3 / 16), pushFrameMap F w = periodicFrameMap (F (liftPrismE w))) ∧
      (∀ w ∈ framePrismN (3 / 16), pushFrameMap F w = periodicFrameMap (F (liftPrismN w))) ∧
      (∀ w ∈ framePrismW (3 / 16), pushFrameMap F w = periodicFrameMap (F (liftPrismW w))) ∧
      (∀ w ∈ framePrismS (3 / 16), pushFrameMap F w = periodicFrameMap (F (liftPrismS w))) ∧
      (∀ p : R3, |p 1| ≤ 3 / 16 → p 2 ∈ Set.Icc (0 : ℝ) 1 →
        pushFrameMap F (periodicFrameMap p) = periodicFrameMap (F p)) := by
    intro F hEq1
    have hEqNat : ∀ (n : ℕ) (p : R3),
        F (p + BraidClosure.mkR3 (n : ℝ) 0 0) = F p + BraidClosure.mkR3 (n : ℝ) 0 0 := by
      intro n
      induction n with
      | zero =>
          intro p
          have h0 : BraidClosure.mkR3 ((0 : ℕ) : ℝ) 0 0 = 0 := by
            apply hR3_ext <;> simp [BraidClosure.mkR3]
          rw [h0, add_zero, add_zero]
      | succ n ih =>
          intro p
          have hsplit : p + BraidClosure.mkR3 ((n + 1 : ℕ) : ℝ) 0 0 =
              (p + BraidClosure.mkR3 (n : ℝ) 0 0) + BraidClosure.mkR3 1 0 0 := by
            apply hR3_ext
            · change p 0 + ((n + 1 : ℕ) : ℝ) = (p 0 + (n : ℝ)) + 1; push_cast; ring
            · change p 1 + 0 = (p 1 + 0) + 0; ring
            · change p 2 + 0 = (p 2 + 0) + 0; ring
          rw [hsplit, hEq1, ih]
          apply hR3_ext
          · change (F p 0 + (n : ℝ)) + 1 = F p 0 + ((n + 1 : ℕ) : ℝ); push_cast; ring
          · change (F p 1 + 0) + 0 = F p 1 + 0; ring
          · change (F p 2 + 0) + 0 = F p 2 + 0; ring
    have hEqInt : ∀ (m : ℤ) (p : R3),
        F (p + BraidClosure.mkR3 (m : ℝ) 0 0) = F p + BraidClosure.mkR3 (m : ℝ) 0 0 := by
      intro m p
      cases m with
      | ofNat n =>
          simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using hEqNat n p
      | negSucc n =>
          let q : R3 := p + BraidClosure.mkR3 (Int.negSucc n : ℝ) 0 0
          have hqp : q + BraidClosure.mkR3 ((n + 1 : ℕ) : ℝ) 0 0 = p := by
            apply hR3_ext
            · change (p 0 + (Int.negSucc n : ℝ)) + ((n + 1 : ℕ) : ℝ) = p 0; push_cast; ring
            · change (p 1 + 0) + 0 = p 1; ring
            · change (p 2 + 0) + 0 = p 2; ring
          have hFq := hEqNat (n + 1) q
          rw [hqp] at hFq
          apply hR3_ext
          · have h0 := congrArg (fun x : R3 => x 0) hFq
            change F p 0 = F q 0 + ((n + 1 : ℕ) : ℝ) at h0
            change F q 0 = F p 0 + (Int.negSucc n : ℝ)
            push_cast at h0 ⊢; linarith
          · have h1 := congrArg (fun x : R3 => x 1) hFq
            change F p 1 = F q 1 + 0 at h1
            change F q 1 = F p 1 + 0; linarith
          · have h2 := congrArg (fun x : R3 => x 2) hFq
            change F p 2 = F q 2 + 0 at h2
            change F q 2 = F p 2 + 0; linarith
    have hOnE : ∀ w ∈ framePrismE (3 / 16),
        pushFrameMap F w = periodicFrameMap (F (liftPrismE w)) := by
      intro w hw; dsimp only [pushFrameMap]; rw [hCanonOnE w hw]
    have hOnN : ∀ w ∈ framePrismN (3 / 16),
        pushFrameMap F w = periodicFrameMap (F (liftPrismN w)) := by
      intro w hw; dsimp only [pushFrameMap]; rw [hCanonOnN w hw]
    have hOnW : ∀ w ∈ framePrismW (3 / 16),
        pushFrameMap F w = periodicFrameMap (F (liftPrismW w)) := by
      intro w hw; dsimp only [pushFrameMap]; rw [hCanonOnW w hw]
    have hOnS : ∀ w ∈ framePrismS (3 / 16),
        pushFrameMap F w = periodicFrameMap (F (liftPrismS w)) := by
      intro w hw
      dsimp only [pushFrameMap]
      rcases hCanonOnS w hw with hEq | ⟨_, hShift⟩
      · rw [hEq]
      · rw [hShift, hEq1]
        simpa only [Int.cast_one] using (hPer_shift (F (frameLiftCanon w)) 1).symm
    refine ⟨hOnE, hOnN, hOnW, hOnS, ?_⟩
    intro p hp1 hp2
    let k : ℤ := Int.floor (p 0)
    let t : ℝ := p 0 - (k : ℝ)
    let r : ℝ := 1 / 2 + (1 / 2) * p 2
    have hr_mem : r ∈ Set.Icc (1 / 2 : ℝ) 1 :=
      ⟨by dsimp only [r]; linarith [hp2.1], by dsimp only [r]; linarith [hp2.2]⟩
    have ht0 : 0 ≤ t := by dsimp only [t, k]; linarith [Int.floor_le (p 0)]
    have ht1 : t < 1 := by dsimp only [t, k]; linarith [Int.lt_floor_add_one (p 0)]
    have hpt_eq : BraidClosure.mkR3 t (p 1) (p 2) = p + BraidClosure.mkR3 ((-k : ℤ) : ℝ) 0 0 := by
      apply hR3_ext
      · change p 0 - (k : ℝ) = p 0 + ((-k : ℤ) : ℝ); rw [Int.cast_neg]; ring
      · change p 1 = p 1 + 0; ring
      · change p 2 = p 2 + 0; ring
    have hFinish : periodicFrameMap (F (BraidClosure.mkR3 t (p 1) (p 2))) = periodicFrameMap (F p) := by
      rw [hpt_eq, hEqInt (-k) p, hPer_shift (F p) (-k)]
    by_cases h14 : t < 1 / 4
    · have hy_eq : periodicFrameMap p = BraidClosure.mkR3 r (tc (-1 + 8 * t) r) (p 1) := by
        dsimp only [periodicFrameMap]; exact ite_eq_left h14
      have hbd : |tc (-1 + 8 * t) r| ≤ r :=
        hTc_bound _ r (abs_le.mpr ⟨by linarith, by linarith⟩) hr_mem
      rcases abs_le.mp hbd with ⟨hbd_lo, hbd_hi⟩
      have hy_mem : BraidClosure.mkR3 r (tc (-1 + 8 * t) r) (p 1) ∈ framePrismE (3 / 16) := by
        change 1 / 2 ≤ r ∧ r ≤ 1 ∧ -r ≤ tc (-1 + 8 * t) r ∧ tc (-1 + 8 * t) r ≤ r ∧ |p 1| ≤ 3 / 16
        exact ⟨hr_mem.1, hr_mem.2, hbd_lo, hbd_hi, hp1⟩
      have hLift_y : liftPrismE (BraidClosure.mkR3 r (tc (-1 + 8 * t) r) (p 1)) =
          BraidClosure.mkR3 t (p 1) (p 2) := by
        apply hR3_ext
        · change (1 + tcInv (tc (-1 + 8 * t) r) r) / 8 = t
          rw [hTc_left _ r hr_mem.1]; ring
        · rfl
        · change 2 * r - 1 = p 2; dsimp only [r]; ring
      rw [hy_eq, hOnE _ hy_mem, hLift_y, hFinish]
    · by_cases h12 : t < 1 / 2
      · have hy_eq : periodicFrameMap p = BraidClosure.mkR3 (tc (3 - 8 * t) r) r (p 1) := by
          dsimp only [periodicFrameMap]; rw [ite_eq_right h14, ite_eq_left h12]
        have hbd : |tc (3 - 8 * t) r| ≤ r :=
          hTc_bound _ r (abs_le.mpr ⟨by linarith, by linarith⟩) hr_mem
        rcases abs_le.mp hbd with ⟨hbd_lo, hbd_hi⟩
        have hy_mem : BraidClosure.mkR3 (tc (3 - 8 * t) r) r (p 1) ∈ framePrismN (3 / 16) := by
          change 1 / 2 ≤ r ∧ r ≤ 1 ∧ -r ≤ tc (3 - 8 * t) r ∧ tc (3 - 8 * t) r ≤ r ∧ |p 1| ≤ 3 / 16
          exact ⟨hr_mem.1, hr_mem.2, hbd_lo, hbd_hi, hp1⟩
        have hLift_y : liftPrismN (BraidClosure.mkR3 (tc (3 - 8 * t) r) r (p 1)) =
            BraidClosure.mkR3 t (p 1) (p 2) := by
          apply hR3_ext
          · change (3 - tcInv (tc (3 - 8 * t) r) r) / 8 = t
            rw [hTc_left _ r hr_mem.1]; ring
          · rfl
          · change 2 * r - 1 = p 2; dsimp only [r]; ring
        rw [hy_eq, hOnN _ hy_mem, hLift_y, hFinish]
      · by_cases h34 : t < 3 / 4
        · have hy_eq : periodicFrameMap p = BraidClosure.mkR3 (-r) (tc (5 - 8 * t) r) (p 1) := by
            dsimp only [periodicFrameMap]; rw [ite_eq_right h14, ite_eq_right h12, ite_eq_left h34]
          have hbd : |tc (5 - 8 * t) r| ≤ r :=
            hTc_bound _ r (abs_le.mpr ⟨by linarith, by linarith⟩) hr_mem
          rcases abs_le.mp hbd with ⟨hbd_lo, hbd_hi⟩
          have hy_mem : BraidClosure.mkR3 (-r) (tc (5 - 8 * t) r) (p 1) ∈ framePrismW (3 / 16) := by
            change -1 ≤ -r ∧ -r ≤ -(1 / 2) ∧ -r ≤ tc (5 - 8 * t) r ∧ tc (5 - 8 * t) r ≤ - -r ∧ |p 1| ≤ 3 / 16
            exact ⟨by linarith [hr_mem.2], by linarith [hr_mem.1], hbd_lo, by linarith, hp1⟩
          have hLift_y : liftPrismW (BraidClosure.mkR3 (-r) (tc (5 - 8 * t) r) (p 1)) =
              BraidClosure.mkR3 t (p 1) (p 2) := by
            apply hR3_ext
            · change (5 - tcInv (tc (5 - 8 * t) r) (- -r)) / 8 = t
              rw [neg_neg, hTc_left _ r hr_mem.1]; ring
            · rfl
            · change -2 * -r - 1 = p 2; dsimp only [r]; ring
          rw [hy_eq, hOnW _ hy_mem, hLift_y, hFinish]
        · have hy_eq : periodicFrameMap p = BraidClosure.mkR3 (tc (-7 + 8 * t) r) (-r) (p 1) := by
            dsimp only [periodicFrameMap]; rw [ite_eq_right h14, ite_eq_right h12, ite_eq_right h34]
          have hbd : |tc (-7 + 8 * t) r| ≤ r :=
            hTc_bound _ r (abs_le.mpr ⟨by linarith, by linarith⟩) hr_mem
          rcases abs_le.mp hbd with ⟨hbd_lo, hbd_hi⟩
          have hy_mem : BraidClosure.mkR3 (tc (-7 + 8 * t) r) (-r) (p 1) ∈ framePrismS (3 / 16) := by
            change -1 ≤ -r ∧ -r ≤ -(1 / 2) ∧ -r ≤ tc (-7 + 8 * t) r ∧ tc (-7 + 8 * t) r ≤ - -r ∧ |p 1| ≤ 3 / 16
            exact ⟨by linarith [hr_mem.2], by linarith [hr_mem.1], hbd_lo, by linarith, hp1⟩
          have hLift_y : liftPrismS (BraidClosure.mkR3 (tc (-7 + 8 * t) r) (-r) (p 1)) =
              BraidClosure.mkR3 t (p 1) (p 2) := by
            apply hR3_ext
            · change (7 + tcInv (tc (-7 + 8 * t) r) (- -r)) / 8 = t
              rw [neg_neg, hTc_left _ r hr_mem.1]; ring
            · rfl
            · change -2 * -r - 1 = p 2; dsimp only [r]; ring
          rw [hy_eq, hOnS _ hy_mem, hLift_y, hFinish]

  
  obtain ⟨H, H_inv, hPA_slab, hDom, hEquiv, hLids, hEnds⟩ := hConc
  let Ψ_frame : R3 → R3 := pushFrameMap H
  let Ψ_frame_inv : R3 → R3 := pushFrameMap H_inv

  have hPushPA : ∀ F : R3 → R3,
      (∀ a b : ℝ, a < b → IsPiecewiseAffineMapOn (stripSlab3 a b) F) →
      (∀ p : R3, |p 1| ≤ 3 / 16 → p 2 ∈ Set.Icc (0 : ℝ) 1 →
        |(F p) 1| ≤ 3 / 16 ∧ (F p) 2 = p 2) →
      (∀ p : R3, F (p + BraidClosure.mkR3 1 0 0) = F p + BraidClosure.mkR3 1 0 0) →
      IsPiecewiseAffineMapOn cubeFrame316 (pushFrameMap F) := by
    intro F hPA_F hDomF hEqF
    have hPA01 : IsPiecewiseAffineMapOn (stripSlab3 0 1) F := hPA_F 0 1 zero_lt_one
    have hNonempty01 : (stripSlab3 0 1).Nonempty :=
      ⟨BraidClosure.mkR3 0 0 0, by
        simp only [stripSlab3, Set.mem_ofPred_eq, hMk0, hMk1, hMk2]
        norm_num⟩
    have hCont_abs0 : ContinuousOn (fun p : R3 => |(F p) 0|) (stripSlab3 0 1) :=
      (hCont_coord 0).abs.comp_continuousOn hPA01.1
    obtain ⟨p_max, _, hMax⟩ := (hCompSlab 0 1).exists_isMaxOn hNonempty01 hCont_abs0
    have hMax' : ∀ p ∈ stripSlab3 0 1, |(F p) 0| ≤ |(F p_max) 0| := isMaxOn_iff.mp hMax
    let B₀ : ℝ := |(F p_max) 0|
    have hB₀_nonneg : 0 ≤ B₀ := abs_nonneg _
    let M : ℕ := (Int.floor B₀).toNat + 1
    have hM_ge1 : 1 ≤ M := by omega
    have hfl_nonneg : 0 ≤ Int.floor B₀ := Int.floor_nonneg.mpr hB₀_nonneg
    have htoNat : ((Int.floor B₀).toNat : ℤ) = Int.floor B₀ := Int.toNat_of_nonneg hfl_nonneg
    have hB₀_lt_M : B₀ < (M : ℝ) := by
      have hlt : B₀ < (Int.floor B₀ : ℝ) + 1 := Int.lt_floor_add_one B₀
      have hM_eq : (M : ℝ) = (Int.floor B₀ : ℝ) + 1 := by
        dsimp only [M]
        push_cast
        rw [show ((Int.floor B₀).toNat : ℝ) = (Int.floor B₀ : ℝ) by exact_mod_cast htoNat]
      linarith
    have hMapsF : Set.MapsTo F (stripSlab3 0 1) (stripSlab3 (-(M : ℝ)) (M : ℝ)) := by
      intro p hp
      have h0_le : |(F p) 0| ≤ (M : ℝ) := le_of_lt (lt_of_le_of_lt (hMax' p hp) hB₀_lt_M)
      rcases abs_le.mp h0_le with ⟨h0a, h0b⟩
      obtain ⟨hF1, hF2⟩ := hDomF p hp.2.2.1 ⟨hp.2.2.2.1, hp.2.2.2.2⟩
      exact ⟨h0a, h0b, hF1, by rw [hF2]; exact hp.2.2.2.1, by rw [hF2]; exact hp.2.2.2.2⟩
    have hPA_perF : IsPiecewiseAffineMapOn (stripSlab3 0 1) (fun p => periodicFrameMap (F p)) :=
      hPAOpen.2.1 (stripSlab3 0 1) (stripSlab3 (-(M : ℝ)) (M : ℝ)) F periodicFrameMap
        (hCompSlab 0 1) (hCompSlab _ _) hMapsF hPA01 (hPerSlabPA M hM_ge1)
    obtain ⟨hOnE, hOnN, hOnW, hOnS, _⟩ := hMaster F hEqF
    have hPA_E : IsPiecewiseAffineMapOn (framePrismE (3 / 16)) (pushFrameMap F) :=
      hPA_congr (hPAOpen.2.1 _ (stripSlab3 0 1) liftPrismE (fun p => periodicFrameMap (F p))
        hCompPrismE (hCompSlab 0 1) (fun w hw => (hLiftE_props w hw).1) hPA_liftE hPA_perF) hOnE
    have hPA_N : IsPiecewiseAffineMapOn (framePrismN (3 / 16)) (pushFrameMap F) :=
      hPA_congr (hPAOpen.2.1 _ (stripSlab3 0 1) liftPrismN (fun p => periodicFrameMap (F p))
        hCompPrismN (hCompSlab 0 1) (fun w hw => (hLiftN_props w hw).1) hPA_liftN hPA_perF) hOnN
    have hPA_W : IsPiecewiseAffineMapOn (framePrismW (3 / 16)) (pushFrameMap F) :=
      hPA_congr (hPAOpen.2.1 _ (stripSlab3 0 1) liftPrismW (fun p => periodicFrameMap (F p))
        hCompPrismW (hCompSlab 0 1) (fun w hw => (hLiftW_props w hw).1) hPA_liftW hPA_perF) hOnW
    have hPA_S : IsPiecewiseAffineMapOn (framePrismS (3 / 16)) (pushFrameMap F) :=
      hPA_congr (hPAOpen.2.1 _ (stripSlab3 0 1) liftPrismS (fun p => periodicFrameMap (F p))
        hCompPrismS (hCompSlab 0 1) (fun w hw => (hLiftS_props w hw).1) hPA_liftS hPA_perF) hOnS
    have hPA_EN : IsPiecewiseAffineMapOn (framePrismE (3 / 16) ∪ framePrismN (3 / 16))
        (pushFrameMap F) :=
      hPastePA hClosedPrismE hClosedPrismN (hDisjEN _) hPA_E hPA_N
        (Set.eqOn_refl _ _) (Set.eqOn_refl _ _)
    have hPA_WS : IsPiecewiseAffineMapOn (framePrismW (3 / 16) ∪ framePrismS (3 / 16))
        (pushFrameMap F) :=
      hPastePA hClosedPrismW hClosedPrismS (hDisjWS _) hPA_W hPA_S
        (Set.eqOn_refl _ _) (Set.eqOn_refl _ _)
    rw [show cubeFrame316 = _ from (hUnionPrisms (3 / 16)).symm]
    exact hPastePA (hClosedPrismE.union hClosedPrismN) (hClosedPrismW.union hClosedPrismS)
      (hDisjEN_WS _) hPA_EN hPA_WS (Set.eqOn_refl _ _) (Set.eqOn_refl _ _)

  have hPA_Ψ : IsPiecewiseAffineMapOn cubeFrame316 Ψ_frame :=
    hPushPA H (fun a b hab => (hPA_slab a b hab).1)
      (fun p hp1 hp2 => ⟨(hDom p hp1 hp2).1, (hDom p hp1 hp2).2.1⟩)
      (fun p => (hEquiv p).1)
  have hPA_Ψinv : IsPiecewiseAffineMapOn cubeFrame316 Ψ_frame_inv :=
    hPushPA H_inv (fun a b hab => (hPA_slab a b hab).2)
      (fun p hp1 hp2 => ⟨(hDom p hp1 hp2).2.2.1, (hDom p hp1 hp2).2.2.2.1⟩)
      (fun p => (hEquiv p).2)

  have hMaster_H := (hMaster H (fun p => (hEquiv p).1)).2.2.2.2
  have hMaster_Hinv := (hMaster H_inv (fun p => (hEquiv p).2)).2.2.2.2
  obtain ⟨cells_532, hPart532_spec⟩ := hPart532

  refine ⟨Ψ_frame, Ψ_frame_inv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · 
    refine ⟨hPA_Ψ, hPA_Ψinv, ?_, ?_, ?_, ?_⟩
    · intro w hw
      obtain ⟨hp_slab, _, _, _⟩ := hCanon_props w hw
      obtain ⟨hH1, hH2, _, _, _, _⟩ := hDom (frameLiftCanon w) hp_slab.2.2.1
        ⟨hp_slab.2.2.2.1, hp_slab.2.2.2.2⟩
      exact (hPer_img (H (frameLiftCanon w)) hH1 ⟨by rw [hH2]; exact hp_slab.2.2.2.1,
        by rw [hH2]; exact hp_slab.2.2.2.2⟩).1
    · intro w hw
      obtain ⟨hp_slab, _, _, _⟩ := hCanon_props w hw
      obtain ⟨_, _, hHi1, hHi2, _, _⟩ := hDom (frameLiftCanon w) hp_slab.2.2.1
        ⟨hp_slab.2.2.2.1, hp_slab.2.2.2.2⟩
      exact (hPer_img (H_inv (frameLiftCanon w)) hHi1 ⟨by rw [hHi2]; exact hp_slab.2.2.2.1,
        by rw [hHi2]; exact hp_slab.2.2.2.2⟩).1
    · intro w hw
      obtain ⟨hp_slab, _, _, hp_per⟩ := hCanon_props w hw
      obtain ⟨hH1, hH2, _, _, hLeft, _⟩ := hDom (frameLiftCanon w) hp_slab.2.2.1
        ⟨hp_slab.2.2.2.1, hp_slab.2.2.2.2⟩
      dsimp only [Ψ_frame, Ψ_frame_inv]
      rw [show pushFrameMap H w = periodicFrameMap (H (frameLiftCanon w)) from rfl,
        hMaster_Hinv (H (frameLiftCanon w)) hH1 ⟨by rw [hH2]; exact hp_slab.2.2.2.1,
          by rw [hH2]; exact hp_slab.2.2.2.2⟩,
        hLeft, hp_per]
    · intro w hw
      obtain ⟨hp_slab, _, _, hp_per⟩ := hCanon_props w hw
      obtain ⟨_, _, hHi1, hHi2, _, hRight⟩ := hDom (frameLiftCanon w) hp_slab.2.2.1
        ⟨hp_slab.2.2.2.1, hp_slab.2.2.2.2⟩
      dsimp only [Ψ_frame, Ψ_frame_inv]
      rw [show pushFrameMap H_inv w = periodicFrameMap (H_inv (frameLiftCanon w)) from rfl,
        hMaster_H (H_inv (frameLiftCanon w)) hHi1 ⟨by rw [hHi2]; exact hp_slab.2.2.2.1,
          by rw [hHi2]; exact hp_slab.2.2.2.2⟩,
        hRight, hp_per]
  · 
    exact hPAOpen.2.2.1 cubeFrame316 (cubeFrame316 ∩ cubeBox532) cells_532 Ψ_frame
      hPA_Ψ Set.inter_subset_left hPart532_spec
  · 
    intro w hw hmax1
    obtain ⟨hp_slab, _, hp2, hp_per⟩ := hCanon_props w hw
    have hp_mk : frameLiftCanon w =
        BraidClosure.mkR3 ((frameLiftCanon w) 0) ((frameLiftCanon w) 1) 1 := by
      apply hR3_ext
      · rfl
      · rfl
      · rw [hMk2, hp2, hmax1]; ring
    dsimp only [Ψ_frame, pushFrameMap]
    rw [hp_mk, (hEnds _ _ hp_slab.2.2.1).2, ← hp_mk, hp_per]
  · 
    intro w hw hw2
    obtain ⟨hp_slab, hp1, _, hp_per⟩ := hCanon_props w hw
    have hs_mem : (frameLiftCanon w) 2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hp_slab.2.2.2.1, hp_slab.2.2.2.2⟩
    have hw2_cases : w 2 = 3 / 16 ∨ w 2 = -(3 / 16) := by
      rcases le_or_gt 0 (w 2) with hpos | hneg
      · left; linarith [abs_of_nonneg hpos]
      · right; linarith [abs_of_neg hneg]
    rcases hw2_cases with hpos | hneg
    · have hp_mk : frameLiftCanon w =
          BraidClosure.mkR3 ((frameLiftCanon w) 0) (3 / 16) ((frameLiftCanon w) 2) :=
        hR3_ext rfl (hp1.trans hpos) rfl
      dsimp only [Ψ_frame, pushFrameMap]
      rw [hp_mk, (hLids _ _ hs_mem).2, ← hp_mk, hp_per]
    · have hp_mk : frameLiftCanon w =
          BraidClosure.mkR3 ((frameLiftCanon w) 0) (-(3 / 16)) ((frameLiftCanon w) 2) :=
        hR3_ext rfl (hp1.trans hneg) rfl
      dsimp only [Ψ_frame, pushFrameMap]
      rw [hp_mk, (hLids _ _ hs_mem).1, ← hp_mk, hp_per]
  · 
    intro w hw
    obtain ⟨hp_slab, _, hp2, _⟩ := hCanon_props w hw
    obtain ⟨hH1, hH2, _, _, _, _⟩ := hDom (frameLiftCanon w) hp_slab.2.2.1
      ⟨hp_slab.2.2.2.1, hp_slab.2.2.2.2⟩
    have hNorm := (hPer_img (H (frameLiftCanon w)) hH1
      ⟨by rw [hH2]; exact hp_slab.2.2.2.1, by rw [hH2]; exact hp_slab.2.2.2.2⟩).2
    dsimp only [Ψ_frame, pushFrameMap]
    rw [hNorm, hH2, hp2]
    ring
  · 
    intro θ z hz
    dsimp only
    let p₀ : R3 := BraidClosure.mkR3 θ z 0
    have hp₀_1 : |p₀ 1| ≤ 3 / 16 := hz
    have hp₀_2 : p₀ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    rw [← hPer_waist θ z]
    dsimp only [Ψ_frame]
    rw [hMaster_H p₀ hp₀_1 hp₀_2, (hEnds θ z hz).1]
    change periodicFrameMap (BraidClosure.mkR3 (φ₀ (θ, z)).1 (φ₀ (θ, z)).2 0) = _
    exact hPer_waist (φ₀ (θ, z)).1 (φ₀ (θ, z)).2


theorem cylinder_essential_band_pl_concordance (hPAOpen : PAOpenAndSubPartitionProp)
    (η_rim : ℝ) (α_rim : R3 → R3)
    (hη : η_rim ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hPA_α : IsPiecewiseAffineMapOn (cubeRimShell η_rim) α_rim)
    (hInj_α : Set.InjOn α_rim (cubeRimShell η_rim))
    (hMaps_α : Set.MapsTo α_rim cubeRim cylStrip116)
    (hEss_α : ¬ IsNullhomotopicLoopIn cylStrip116 (cubeRimLoop α_rim)) :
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
          BraidClosure.mkR3 (q 0 / 2) (q 1 / 2) (q 2)) :=
by
  have hR3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hPerimEval : ∀ s : ℝ, 0 ≤ s → s < 8 →
      sqPerimParam 1 s =
        if s < 2 then (1, -1 + s)
        else if s < 4 then (3 - s, 1)
        else if s < 6 then (-1, 5 - s)
        else (-7 + s, -1) := by
    intro s hs0 hs8
    have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    have hfl : Int.floor (s / (8 * (1 : ℝ))) = 0 := by
      rw [Int.floor_eq_iff]
      constructor <;> norm_num <;> linarith
    have hu : s - (8 * (1 : ℝ)) * (Int.floor (s / (8 * (1 : ℝ))) : ℝ) = s := by
      rw [hfl]
      ring
    unfold sqPerimParam
    rw [ite_eq_right hr]
    dsimp only
    rw [hu]
    have h2 : (2 : ℝ) * 1 = 2 := by ring
    have h3 : (3 : ℝ) * 1 = 3 := by ring
    have h4 : (4 : ℝ) * 1 = 4 := by ring
    have h5 : (5 : ℝ) * 1 = 5 := by ring
    have h6 : (6 : ℝ) * 1 = 6 := by ring
    have h7 : -(7 : ℝ) * 1 = -7 := by ring
    rw [h2, h3, h4, h5, h6, h7]

  have hPerimRoundtrip : ∀ a b : ℝ, max (|a|) (|b|) = 1 →
      sqPerimParam 1 (sqPerimCoord a b).2 = (a, b) := by
    intro a b hmax
    have ha_abs : |a| ≤ 1 := le_trans (le_max_left _ _) (le_of_eq hmax)
    have hb_abs : |b| ≤ 1 := le_trans (le_max_right _ _) (le_of_eq hmax)
    rcases abs_le.mp ha_abs with ⟨ha_lo, ha_hi⟩
    rcases abs_le.mp hb_abs with ⟨hb_lo, hb_hi⟩
    have hab_eq : |a| = 1 ∨ |b| = 1 := by
      rcases max_choice (|a|) (|b|) with h | h
      · left; linarith
      · right; linarith
    have ha_cases : |a| = 1 → a = 1 ∨ a = -1 := by
      intro ha1
      rcases le_or_gt 0 a with h0 | h0
      · left; linarith [abs_of_nonneg h0]
      · right; linarith [abs_of_neg h0]
    have hb_cases : |b| = 1 → b = 1 ∨ b = -1 := by
      intro hb1
      rcases le_or_gt 0 b with h0 | h0
      · left; linarith [abs_of_nonneg h0]
      · right; linarith [abs_of_neg h0]
    have hcoord : (sqPerimCoord a b).2 =
        if a = 1 ∧ b < 1 then 1 + b
        else if b = 1 ∧ -(1 : ℝ) < a then 3 * 1 - a
        else if a = -(1 : ℝ) ∧ -(1 : ℝ) < b then 5 * 1 - b
        else 7 * 1 + a := by
      unfold sqPerimCoord
      dsimp only
      rw [hmax, ite_eq_right (by norm_num : (1 : ℝ) ≠ 0)]
      split_ifs <;> rfl
    rw [hcoord]
    by_cases hc1 : a = 1 ∧ b < 1
    · rw [ite_eq_left hc1, hPerimEval (1 + b) (by linarith) (by linarith),
        ite_eq_left (by linarith [hc1.2] : 1 + b < 2)]
      ext <;> dsimp only <;> linarith [hc1.1]
    · rw [ite_eq_right hc1]
      by_cases hc2 : b = 1 ∧ -(1 : ℝ) < a
      · rw [ite_eq_left hc2, hPerimEval (3 * 1 - a) (by linarith) (by linarith),
          ite_eq_right (by linarith : ¬ (3 * 1 - a < 2)),
          ite_eq_left (by linarith [hc2.2] : 3 * 1 - a < 4)]
        ext <;> dsimp only <;> linarith [hc2.1]
      · rw [ite_eq_right hc2]
        by_cases hc3 : a = -(1 : ℝ) ∧ -(1 : ℝ) < b
        · rw [ite_eq_left hc3, hPerimEval (5 * 1 - b) (by linarith) (by linarith),
            ite_eq_right (by linarith : ¬ (5 * 1 - b < 2)),
            ite_eq_right (by linarith : ¬ (5 * 1 - b < 4)),
            ite_eq_left (by linarith [hc3.2] : 5 * 1 - b < 6)]
          ext <;> dsimp only <;> linarith [hc3.1]
        · rw [ite_eq_right hc3]
          have ha_lt1 : a < 1 := by
            rcases lt_or_eq_of_le ha_hi with hlt | rfl
            · exact hlt
            · exfalso
              have hb1 : b = 1 := by
                rcases lt_or_eq_of_le hb_hi with hblt | hbeq
                · exact absurd ⟨rfl, hblt⟩ hc1
                · exact hbeq
              exact hc2 ⟨hb1, by norm_num⟩
          have hb_ne1 : b ≠ 1 := by
            intro hb1
            have ha_neg1 : a = -1 := by
              rcases lt_or_eq_of_le ha_lo with halt | haeq
              · exact absurd ⟨hb1, halt⟩ hc2
              · exact haeq.symm
            exact hc3 ⟨ha_neg1, by linarith⟩
          have hb_neg1 : b = -1 := by
            rcases hab_eq with ha1 | hb1
            · rcases ha_cases ha1 with rfl | rfl
              · exfalso; linarith
              · rcases lt_or_eq_of_le hb_lo with hblt | hbeq
                · exact absurd ⟨rfl, hblt⟩ hc3
                · exact hbeq.symm
            · rcases hb_cases hb1 with hbp | hbn
              · exact absurd hbp hb_ne1
              · exact hbn
          rw [hPerimEval (7 * 1 + a) (by linarith) (by linarith),
            ite_eq_right (by linarith : ¬ (7 * 1 + a < 2)),
            ite_eq_right (by linarith : ¬ (7 * 1 + a < 4)),
            ite_eq_right (by linarith : ¬ (7 * 1 + a < 6))]
          ext <;> dsimp only <;> linarith

  obtain ⟨_, hCont_lon, _, _, _, hParam_proj, _, _⟩ :=
    model_torus_polar_coords_and_core_noncontractible
  obtain ⟨hAffPA, hSmulPA, hLatPA, hMkPA, _⟩ :=
    global_pa_lattice_and_mcshane_approx
  have hWind : WindingEngineSpec := w_ray_engine_and_triangle
  have hMeisters : MeistersParabolaProp :=
    fun Q hQ => meisters_polygon_triangulation_and_parabola_homeo hWind Q hQ

  obtain ⟨ε₀, ε₂, f_band, hε₀, hε₂, hBand, hBand_eq⟩ :=
    band_fat_shell_lift_and_sign_alignment hPAOpen hWind hMeisters
      hCont_lon hParam_proj η_rim α_rim hη hPA_α hInj_α hMaps_α hEss_α
  obtain ⟨φ₀, φ₀_inv, hStripPL, hφ₀_waist⟩ :=
    complementary_annuli_fill_and_dehn_untwist hPAOpen hWind hMeisters
      hAffPA hSmulPA hLatPA hMkPA f_band hBand
  have hConc : IsZEquivStripConcordant φ₀ φ₀_inv :=
    z_equiv_strip_cap_unwrap_concordance hPAOpen hWind hMeisters
      hAffPA hSmulPA hLatPA hMkPA φ₀ φ₀_inv hStripPL
  obtain ⟨Ψ_frame, Ψ_frame_inv, hPL_Ψ, hPA_532, hOut, hTopBot, hRadEq, hInner⟩ :=
    frame_radial_chart_pushforward_concordance hPAOpen
      hAffPA hSmulPA hLatPA hMkPA φ₀ φ₀_inv hConc

  refine ⟨ε₀, ε₂, Ψ_frame, Ψ_frame_inv, hε₀, hε₂, hPL_Ψ, hPA_532, hOut, hTopBot, ?_, ?_, ?_⟩
  · intro w hw
    rw [hRadEq w hw]
  · intro w hw
    rw [hRadEq w hw]
  · intro w hw hw_half hw_z
    let a : ℝ := 2 * w 0
    let b : ℝ := 2 * w 1
    have hab_max : max (|a|) (|b|) = 1 := by
      dsimp only [a, b]
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), hw_half]
      ring
    let θ : ℝ := (sqPerimCoord a b).2 / 8
    have h8θ : 8 * θ = (sqPerimCoord a b).2 := by
      dsimp only [θ]
      ring
    have hp_in : sqPerimParam 1 (8 * θ) = (a, b) := by
      rw [h8θ]
      exact hPerimRoundtrip a b hab_max
    have hw_mk : BraidClosure.mkR3 ((sqPerimParam 1 (8 * θ)).1 / 2)
        ((sqPerimParam 1 (8 * θ)).2 / 2) (w 2) = w := by
      rw [hp_in]
      apply hR3_ext
      · change (2 * w 0) / 2 = w 0; ring
      · change (2 * w 1) / 2 = w 1; ring
      · rfl
    have hw_z316 : |w 2| ≤ 3 / 16 := by linarith
    have hΨ_eq := hInner θ (w 2) hw_z316
    dsimp only at hΨ_eq
    rw [hw_mk, hφ₀_waist θ (w 2) hw_z] at hΨ_eq
    have hBand_w := hBand_eq θ (w 2) hw_z
    dsimp only at hBand_w
    have hArg_eq :
        BraidClosure.mkR3 (ε₀ * (sqPerimParam 1 (8 * θ)).1) (sqPerimParam 1 (8 * θ)).2
          (ε₂ * (32 / 5) * w 2) =
        BraidClosure.mkR3 (ε₀ * 2 * w 0) (2 * w 1) (ε₂ * (32 / 5) * w 2) := by
      rw [hp_in]
      apply hR3_ext
      · change ε₀ * (2 * w 0) = ε₀ * 2 * w 0; ring
      · rfl
      · rfl
    rw [hArg_eq] at hBand_w
    dsimp only
    rw [hΨ_eq, hBand_w]
    apply hR3_ext <;> rfl

