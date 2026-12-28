import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.TorusShell.Part37

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem mitered_sector_and_box_poly_partitions : (∀ (r_in r_out : ℝ),
      r_in ∈ Set.Ioo (1 / 4 : ℝ) (9 / 32) →
      r_out ∈ Set.Ioo (15 / 32 : ℝ) (1 / 2) →
      let r_in' : ℝ := (1 / 4 + r_in) / 2
      let r_out' : ℝ := (r_out + 1 / 2) / 2
      (∃ L_out : List PolyCell3, IsPolyCellPartition (tubeCollarOut r_out) L_out) ∧
      (∃ L_in : List PolyCell3, IsPolyCellPartition (tubeCollarIn r_in) L_in) ∧
      (∃ L_lat : List PolyCell3, IsPolyCellPartition (tubeCollarLatMid r_in r_out) L_lat) ∧
      (∃ L_sh_out : List PolyCell3, IsPolyCellPartition (plTorusShell (1 / 2) (9 / 16)) L_sh_out) ∧
      (∃ L_sh_in : List PolyCell3, IsPolyCellPartition (plTorusShell (3 / 16) (1 / 4)) L_sh_in) ∧
      (∃ L_peel : List PolyCell3, IsPolyCellPartition (tubePeelBlock r_in' r_out') L_peel)) ∧
    (let Ω_out : Set R3 := {u : R3 | u ∈ diskCutFatBox ∧ 1 / 2 ≤ u 2}
     let Ω_in : Set R3 := {u : R3 | u ∈ diskCutFatBox ∧ u 2 ≤ 1 / 4}
     let Ω_ann : Set R3 := {u : R3 | u ∈ diskCutFatBox ∧ 1 / 4 ≤ u 2 ∧ u 2 ≤ 1 / 2 ∧
       0 ≤ u 0 ∧ |u 1| ≤ 1 / 4}
     (∃ L_out : List PolyCell3, IsPolyCellPartition Ω_out L_out) ∧
     (∃ L_in : List PolyCell3, IsPolyCellPartition Ω_in L_in) ∧
     (∃ L_ann : List PolyCell3, IsPolyCellPartition Ω_ann L_ann) ∧
     (∃ L_disk : List PolyCell3, IsPolyCellPartition shellPieceDisk L_disk) ∧
     (∃ L_wide : List PolyCell3, IsPolyCellPartition shellPieceDiskWide L_wide) ∧
     (∃ L_slab0 : List PolyCell3, IsPolyCellPartition diskCutSlab0 L_slab0) ∧
     (∀ η ∈ Set.Ioo (0 : ℝ) (1 / 2),
       ∃ cells_rim : List PolyCell3, IsPolyCellPartition (cubeRimShell η) cells_rim) ∧
     (∃ cells_in532 : List PolyCell3,
       IsPolyCellPartition {w : R3 | w ∈ cubeBox532 ∧ max (|w 0|) (|w 1|) ≤ 1 / 2} cells_in532) ∧
     (∃ cells_fr38 : List PolyCell3,
       IsPolyCellPartition {w : R3 | w ∈ cubeBox316 ∧ 3 / 8 ≤ max (|w 0|) (|w 1|)} cells_fr38)) :=
by
  
  let mkHalf : ℝ → ℝ → ℝ → ℝ → R3 × ℝ :=
    fun w₀ w₁ w₂ c => (BraidClosure.mkR3 w₀ w₁ w₂, c)
  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hInnerMk : ∀ (w₀ w₁ w₂ : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 w₀ w₁ w₂) x = w₀ * x 0 + w₁ * x 1 + w₂ * x 2 := by
    intro w₀ w₁ w₂ x
    simp [PiLp.inner_apply, Fin.sum_univ_three, BraidClosure.mkR3]
    ring
  have hHalfLe : ∀ (w₀ w₁ w₂ c : ℝ) (x : R3),
      inner ℝ (mkHalf w₀ w₁ w₂ c).1 x ≤ (mkHalf w₀ w₁ w₂ c).2 ↔
        w₀ * x 0 + w₁ * x 1 + w₂ * x 2 ≤ c := by
    intro w₀ w₁ w₂ c x
    dsimp only [mkHalf]
    rw [hInnerMk]
  have hHalfLt : ∀ (w₀ w₁ w₂ c : ℝ) (x : R3),
      inner ℝ (mkHalf w₀ w₁ w₂ c).1 x < (mkHalf w₀ w₁ w₂ c).2 ↔
        w₀ * x 0 + w₁ * x 1 + w₂ * x 2 < c := by
    intro w₀ w₁ w₂ c x
    dsimp only [mkHalf]
    rw [hInnerMk]

  
  let HasPart : Set R3 → Prop := fun X => ∃ L : List PolyCell3, IsPolyCellPartition X L
  have hStrictOpen : ∀ H : PolyCell3, IsOpen {x : R3 | ∀ p ∈ H, inner ℝ p.1 x < p.2} := by
    intro H
    induction H with
    | nil =>
      have hEq : {x : R3 | ∀ p ∈ ([] : PolyCell3), inner ℝ p.1 x < p.2} = Set.univ := by
        ext x; simp
      rw [hEq]
      exact isOpen_univ
    | cons p ps ih =>
      have hEq : {x : R3 | ∀ q ∈ p :: ps, inner ℝ q.1 x < q.2} =
          {x : R3 | inner ℝ p.1 x < p.2} ∩ {x : R3 | ∀ q ∈ ps, inner ℝ q.1 x < q.2} := by
        ext x; simp
      rw [hEq]
      exact (isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter ih
  have hStrictIntNonempty : ∀ (H : PolyCell3) (x₀ : R3),
      (∀ p ∈ H, inner ℝ p.1 x₀ < p.2) → (interior (polyCellSet H)).Nonempty := by
    intro H x₀ hx₀
    refine ⟨x₀, interior_maximal ?_ (hStrictOpen H) hx₀⟩
    intro x hx p hp
    exact le_of_lt (hx p hp)
  have hSinglePart : ∀ {X : Set R3} (H : PolyCell3),
      (interior (polyCellSet H)).Nonempty → X = polyCellSet H → HasPart X := by
    intro X H hInt hX
    refine ⟨[H], ?_, ?_, ?_⟩
    · intro H' hH'
      rcases List.mem_singleton.mp hH' with rfl
      exact hInt
    · intro i j hij
      have hi : i.val < 1 := by simpa only [List.length_singleton] using i.isLt
      have hj : j.val < 1 := by simpa only [List.length_singleton] using j.isLt
      exact absurd (Fin.ext (by omega)) hij
    · ext x
      rw [hX]
      simp
  have hSepDisj : ∀ {X₁ X₂ : Set R3} (w₀ w₁ w₂ c : ℝ),
      0 < w₀ ^ 2 + w₁ ^ 2 + w₂ ^ 2 →
      (∀ x ∈ X₁, w₀ * x 0 + w₁ * x 1 + w₂ * x 2 ≤ c) →
      (∀ x ∈ X₂, c ≤ w₀ * x 0 + w₁ * x 1 + w₂ * x 2) →
      Disjoint (interior X₁) (interior X₂) := by
    intro X₁ X₂ w₀ w₁ w₂ c hw h₁ h₂
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    let w : R3 := BraidClosure.mkR3 w₀ w₁ w₂
    let g : ℝ → R3 := fun t => x + t • w
    have hg0 : g 0 = x := by simp [g]
    have hCont_g : Continuous g :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hNhds : g ⁻¹' (interior X₁) ∈ nhds (0 : ℝ) :=
      hCont_g.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (hg0.symm ▸ hx₁))
    obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
    let t₀ : ℝ := ε / 2
    have ht₀ : 0 < t₀ := by dsimp [t₀]; linarith
    have hInBall : t₀ ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀]
      dsimp [t₀]; linarith
    have hgt₀_X₁ : g t₀ ∈ X₁ := interior_subset (hBall hInBall)
    have hx_X₂ : x ∈ X₂ := interior_subset hx₂
    have hle_c : inner ℝ w (g t₀) ≤ c := by
      dsimp [w]; rw [hInnerMk]; exact h₁ (g t₀) hgt₀_X₁
    have hge_c : c ≤ inner ℝ w x := by
      dsimp [w]; rw [hInnerMk]; exact h₂ x hx_X₂
    have hww : inner ℝ w w = w₀ ^ 2 + w₁ ^ 2 + w₂ ^ 2 := by
      dsimp [w]; rw [hInnerMk, hMk0, hMk1, hMk2]; ring
    have hgt₀_inner : inner ℝ w (g t₀) = inner ℝ w x + t₀ * (w₀ ^ 2 + w₁ ^ 2 + w₂ ^ 2) := by
      dsimp [g]
      simp only [inner_add_right, inner_smul_right, hww]
    have hpos_step : 0 < t₀ * (w₀ ^ 2 + w₁ ^ 2 + w₂ ^ 2) := mul_pos ht₀ hw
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
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append, hP₁.2.2, hP₂.2.2]
      constructor
      · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
        · exact ⟨H, Or.inl hH, hx⟩
        · exact ⟨H, Or.inr hH, hx⟩
      · rintro ⟨H, hH | hH, hx⟩
        · exact Or.inl ⟨H, hH, hx⟩
        · exact Or.inr ⟨H, hH, hx⟩
  have hHasSepUnion : ∀ {X₁ X₂ : Set R3} (w₀ w₁ w₂ c : ℝ),
      0 < w₀ ^ 2 + w₁ ^ 2 + w₂ ^ 2 →
      (∀ x ∈ X₁, w₀ * x 0 + w₁ * x 1 + w₂ * x 2 ≤ c) →
      (∀ x ∈ X₂, c ≤ w₀ * x 0 + w₁ * x 1 + w₂ * x 2) →
      HasPart X₁ → HasPart X₂ → HasPart (X₁ ∪ X₂) := by
    rintro X₁ X₂ w₀ w₁ w₂ c hw h₁ h₂ ⟨L₁, hP₁⟩ ⟨L₂, hP₂⟩
    exact ⟨L₁ ++ L₂, hAppendPart hP₁ hP₂ (hSepDisj w₀ w₁ w₂ c hw h₁ h₂)⟩
  have hHasDisjUnion : ∀ {X₁ X₂ : Set R3},
      Disjoint X₁ X₂ → HasPart X₁ → HasPart X₂ → HasPart (X₁ ∪ X₂) := by
    rintro X₁ X₂ hDisj ⟨L₁, hP₁⟩ ⟨L₂, hP₂⟩
    exact ⟨L₁ ++ L₂, hAppendPart hP₁ hP₂ (hDisj.mono interior_subset interior_subset)⟩
  have hHasCongr : ∀ {X Y : Set R3}, X = Y → HasPart Y → HasPart X := by
    rintro X Y rfl h
    exact h

  
  let boxSet : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Set R3 :=
    fun a₀ b₀ a₁ b₁ a₂ b₂ =>
      {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧ a₁ ≤ x 1 ∧ x 1 ≤ b₁ ∧ a₂ ≤ x 2 ∧ x 2 ≤ b₂}
  have hBoxHasPart : ∀ (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ),
      a₀ < b₀ → a₁ < b₁ → a₂ < b₂ → HasPart (boxSet a₀ b₀ a₁ b₁ a₂ b₂) := by
    intro a₀ b₀ a₁ b₁ a₂ b₂ h0 h1 h2
    let H : PolyCell3 :=
      [mkHalf (-1) 0 0 (-a₀), mkHalf 1 0 0 b₀,
       mkHalf 0 (-1) 0 (-a₁), mkHalf 0 1 0 b₁,
       mkHalf 0 0 (-1) (-a₂), mkHalf 0 0 1 b₂]
    let xm : R3 := BraidClosure.mkR3 ((a₀ + b₀) / 2) ((a₁ + b₁) / 2) ((a₂ + b₂) / 2)
    have hInt : (interior (polyCellSet H)).Nonempty := by
      refine hStrictIntNonempty H xm ?_
      simp only [H, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, hHalfLt]
      dsimp only [xm]
      rw [hMk0, hMk1, hMk2]
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    refine hSinglePart H hInt ?_
    ext x
    simp only [boxSet, polyCellSet, Set.mem_ofPred_eq, H, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, hHalfLe]
    constructor <;> intro hx <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

  let frameSet : ℝ → ℝ → Set R3 :=
    fun c Z => {w : R3 | c ≤ max (|w 0|) (|w 1|) ∧ max (|w 0|) (|w 1|) ≤ 1 ∧ |w 2| ≤ Z}
  have hFrameHasPart : ∀ (c Z : ℝ), 0 < c → c < 1 → 0 < Z → HasPart (frameSet c Z) := by
    intro c Z hc0 hc1 hZ
    let BS := boxSet (-c) c (-1) (-c) (-Z) Z
    let BN := boxSet (-c) c c 1 (-Z) Z
    let BE := boxSet c 1 (-1) 1 (-Z) Z
    let BW := boxSet (-1) (-c) (-1) 1 (-Z) Z
    have hBS : HasPart BS := hBoxHasPart _ _ _ _ _ _ (by linarith) (by linarith) (by linarith)
    have hBN : HasPart BN := hBoxHasPart _ _ _ _ _ _ (by linarith) (by linarith) (by linarith)
    have hBE : HasPart BE := hBoxHasPart _ _ _ _ _ _ (by linarith) (by linarith) (by linarith)
    have hBW : HasPart BW := hBoxHasPart _ _ _ _ _ _ (by linarith) (by linarith) (by linarith)
    have hSN : HasPart (BS ∪ BN) := by
      refine hHasSepUnion 0 1 0 0 (by norm_num) ?_ ?_ hBS hBN
      · intro w hw; linarith [hw.2.2.2.1]
      · intro w hw; linarith [hw.2.2.1]
    have hSNE : HasPart ((BS ∪ BN) ∪ BE) := by
      refine hHasSepUnion 1 0 0 c (by norm_num) ?_ ?_ hSN hBE
      · rintro w (hw | hw) <;> linarith [hw.2.1]
      · intro w hw; linarith [hw.1]
    have hAll : HasPart (BW ∪ ((BS ∪ BN) ∪ BE)) := by
      refine hHasSepUnion 1 0 0 (-c) (by norm_num) ?_ ?_ hBW hSNE
      · intro w hw; linarith [hw.2.1]
      · rintro w ((hw | hw) | hw) <;> linarith [hw.1]
    refine hHasCongr ?_ hAll
    ext w
    simp only [frameSet, BS, BN, BE, BW, boxSet, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨hlo, hhi, hz⟩
      rcases max_le_iff.mp hhi with ⟨h0_1, h1_1⟩
      rcases abs_le.mp h0_1 with ⟨h0a, h0b⟩
      rcases abs_le.mp h1_1 with ⟨h1a, h1b⟩
      rcases abs_le.mp hz with ⟨hza, hzb⟩
      rcases le_or_gt c |w 0| with hc_w0 | hw0_lt
      · rcases le_abs.mp hc_w0 with hw0_pos | hw0_neg
        · exact Or.inr (Or.inr ⟨hw0_pos, h0b, h1a, h1b, hza, hzb⟩)
        · exact Or.inl ⟨h0a, by linarith, h1a, h1b, hza, hzb⟩
      · rcases abs_lt.mp hw0_lt with ⟨hw0a, hw0b⟩
        have hc_w1 : c ≤ |w 1| := by
          rcases le_max_iff.mp hlo with h | h
          · linarith
          · exact h
        rcases le_abs.mp hc_w1 with hw1_pos | hw1_neg
        · exact Or.inr (Or.inl (Or.inr ⟨le_of_lt hw0a, le_of_lt hw0b, hw1_pos, h1b, hza, hzb⟩))
        · exact Or.inr (Or.inl (Or.inl ⟨le_of_lt hw0a, le_of_lt hw0b, h1a, by linarith, hza, hzb⟩))
    · rintro (hw | ((hw | hw) | hw))
      · rcases hw with ⟨h0a, h0b, h1a, h1b, hza, hzb⟩
        exact ⟨le_trans (by linarith [neg_le_abs (w 0)]) (le_max_left _ _),
          max_le (abs_le.mpr ⟨h0a, by linarith⟩) (abs_le.mpr ⟨h1a, h1b⟩),
          abs_le.mpr ⟨hza, hzb⟩⟩
      · rcases hw with ⟨h0a, h0b, h1a, h1b, hza, hzb⟩
        exact ⟨le_trans (by linarith [neg_le_abs (w 1)]) (le_max_right _ _),
          max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨h1a, by linarith⟩),
          abs_le.mpr ⟨hza, hzb⟩⟩
      · rcases hw with ⟨h0a, h0b, h1a, h1b, hza, hzb⟩
        exact ⟨le_trans (by linarith [le_abs_self (w 1)]) (le_max_right _ _),
          max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, h1b⟩),
          abs_le.mpr ⟨hza, hzb⟩⟩
      · rcases hw with ⟨h0a, h0b, h1a, h1b, hza, hzb⟩
        exact ⟨le_trans (by linarith [le_abs_self (w 0)]) (le_max_left _ _),
          max_le (abs_le.mpr ⟨by linarith, h0b⟩) (abs_le.mpr ⟨h1a, h1b⟩),
          abs_le.mpr ⟨hza, hzb⟩⟩

  
  let IsMiterSector : PolyCell3 → ℝ → ℝ → Prop :=
    fun base v₀ v₁ =>
      (∀ u ∈ polyCellSet base, max (|u 0|) (|u 1|) = v₀ * u 0 + v₁ * u 1) ∧
      (∀ M : ℝ, 1 ≤ M → ∃ x₀ x₁ : ℝ, v₀ * x₀ + v₁ * x₁ = M ∧
        ∀ z : ℝ, ∀ p ∈ base, inner ℝ p.1 (BraidClosure.mkR3 x₀ x₁ z) < p.2)

  have hSectorSlabHasPart : ∀ {base : PolyCell3} {v₀ v₁ : ℝ},
      IsMiterSector base v₀ v₁ →
      ∀ (R_lo R_hi z_lo z_hi : ℝ), 1 ≤ R_lo → R_lo < R_hi → z_lo < z_hi →
      HasPart {u : R3 | u ∈ polyCellSet base ∧
        R_lo ≤ max (|u 0|) (|u 1|) ∧ max (|u 0|) (|u 1|) ≤ R_hi ∧
        z_lo ≤ u 2 ∧ u 2 ≤ z_hi} := by
    intro base v₀ v₁ hSec R_lo R_hi z_lo z_hi h1 hR hz
    let H : PolyCell3 :=
      base ++ [mkHalf (-v₀) (-v₁) 0 (-R_lo), mkHalf v₀ v₁ 0 R_hi,
               mkHalf 0 0 (-1) (-z_lo), mkHalf 0 0 1 z_hi]
    obtain ⟨x₀, x₁, hM_eq, hBaseStrict⟩ :=
      hSec.2 ((R_lo + R_hi) / 2) (by linarith)
    let xm : R3 := BraidClosure.mkR3 x₀ x₁ ((z_lo + z_hi) / 2)
    have hInt : (interior (polyCellSet H)).Nonempty := by
      refine hStrictIntNonempty H xm ?_
      intro p hp
      rcases List.mem_append.mp hp with hb | hs
      · exact hBaseStrict ((z_lo + z_hi) / 2) p hb
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl <;>
          rw [hHalfLt] <;> dsimp only [xm] <;> rw [hMk0, hMk1, hMk2] <;> linarith
    refine hSinglePart H hInt ?_
    ext u
    simp only [Set.mem_ofPred_eq, polyCellSet, H, List.mem_append, or_imp, forall_and,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq, hHalfLe]
    constructor
    · rintro ⟨hbase, hlo, hhi, hzlo, hzhi⟩
      have hm := hSec.1 u hbase
      exact ⟨hbase, by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨hbase, hlo, hhi, hzlo, hzhi⟩
      have hm := hSec.1 u hbase
      exact ⟨hbase, by linarith, by linarith, by linarith, by linarith⟩

  have hSectorShellHasPart : ∀ {base : PolyCell3} {v₀ v₁ : ℝ},
      IsMiterSector base v₀ v₁ →
      ∀ (r₁ r₂ : ℝ), 0 < r₁ → r₁ < r₂ → r₂ ≤ 9 / 16 →
      HasPart {u : R3 | u ∈ polyCellSet base ∧ u ∈ plTorusShell r₁ r₂} := by
    intro base v₀ v₁ hSec r₁ r₂ hr1 hr hr2
    let rm : ℝ := (r₁ + r₂) / 2
    let Q_posM : Set R3 := {u : R3 | u ∈ polyCellSet base ∧
      u 2 ≤ v₀ * u 0 + v₁ * u 1 - 2 ∧ -u 2 ≤ v₀ * u 0 + v₁ * u 1 - 2 ∧
      r₁ ≤ v₀ * u 0 + v₁ * u 1 - 2 ∧ v₀ * u 0 + v₁ * u 1 - 2 ≤ r₂}
    let Q_negM : Set R3 := {u : R3 | u ∈ polyCellSet base ∧
      v₀ * u 0 + v₁ * u 1 - 2 ≤ -u 2 ∧ v₀ * u 0 + v₁ * u 1 - 2 ≤ u 2 ∧
      r₁ ≤ -(v₀ * u 0 + v₁ * u 1 - 2) ∧ -(v₀ * u 0 + v₁ * u 1 - 2) ≤ r₂}
    let Q_posZ : Set R3 := {u : R3 | u ∈ polyCellSet base ∧
      v₀ * u 0 + v₁ * u 1 - 2 ≤ u 2 ∧ -(v₀ * u 0 + v₁ * u 1 - 2) ≤ u 2 ∧
      r₁ ≤ u 2 ∧ u 2 ≤ r₂}
    let Q_negZ : Set R3 := {u : R3 | u ∈ polyCellSet base ∧
      v₀ * u 0 + v₁ * u 1 - 2 ≤ -u 2 ∧ -(v₀ * u 0 + v₁ * u 1 - 2) ≤ -u 2 ∧
      r₁ ≤ -u 2 ∧ -u 2 ≤ r₂}
    have hQ_posM : HasPart Q_posM := by
      let H := base ++ [mkHalf (-v₀) (-v₁) 1 (-2), mkHalf (-v₀) (-v₁) (-1) (-2),
                        mkHalf (-v₀) (-v₁) 0 (-(2 + r₁)), mkHalf v₀ v₁ 0 (2 + r₂)]
      obtain ⟨x₀, x₁, hM_eq, hBaseStrict⟩ := hSec.2 (2 + rm) (by dsimp [rm]; linarith)
      refine hSinglePart H (hStrictIntNonempty H (BraidClosure.mkR3 x₀ x₁ 0) ?_) ?_
      · intro p hp
        rcases List.mem_append.mp hp with hb | hs
        · exact hBaseStrict 0 p hb
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl | rfl <;>
            rw [hHalfLt, hMk0, hMk1, hMk2] <;> dsimp [rm] at hM_eq ⊢ <;> linarith
      · ext u
        simp only [Q_posM, polyCellSet, Set.mem_ofPred_eq, H, List.mem_append, or_imp, forall_and,
          List.mem_cons, List.not_mem_nil, or_false, forall_eq, hHalfLe]
        constructor <;> rintro ⟨hb, h1, h2, h3, h4⟩ <;>
          exact ⟨hb, by linarith, by linarith, by linarith, by linarith⟩
    have hQ_negM : HasPart Q_negM := by
      let H := base ++ [mkHalf v₀ v₁ 1 2, mkHalf v₀ v₁ (-1) 2,
                        mkHalf v₀ v₁ 0 (2 - r₁), mkHalf (-v₀) (-v₁) 0 (-(2 - r₂))]
      obtain ⟨x₀, x₁, hM_eq, hBaseStrict⟩ := hSec.2 (2 - rm) (by dsimp [rm]; linarith)
      refine hSinglePart H (hStrictIntNonempty H (BraidClosure.mkR3 x₀ x₁ 0) ?_) ?_
      · intro p hp
        rcases List.mem_append.mp hp with hb | hs
        · exact hBaseStrict 0 p hb
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl | rfl <;>
            rw [hHalfLt, hMk0, hMk1, hMk2] <;> dsimp [rm] at hM_eq ⊢ <;> linarith
      · ext u
        simp only [Q_negM, polyCellSet, Set.mem_ofPred_eq, H, List.mem_append, or_imp, forall_and,
          List.mem_cons, List.not_mem_nil, or_false, forall_eq, hHalfLe]
        constructor <;> rintro ⟨hb, h1, h2, h3, h4⟩ <;>
          exact ⟨hb, by linarith, by linarith, by linarith, by linarith⟩
    have hQ_posZ : HasPart Q_posZ := by
      let H := base ++ [mkHalf v₀ v₁ (-1) 2, mkHalf (-v₀) (-v₁) (-1) (-2),
                        mkHalf 0 0 (-1) (-r₁), mkHalf 0 0 1 r₂]
      obtain ⟨x₀, x₁, hM_eq, hBaseStrict⟩ := hSec.2 2 (by norm_num)
      refine hSinglePart H (hStrictIntNonempty H (BraidClosure.mkR3 x₀ x₁ rm) ?_) ?_
      · intro p hp
        rcases List.mem_append.mp hp with hb | hs
        · exact hBaseStrict rm p hb
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl | rfl <;>
            rw [hHalfLt, hMk0, hMk1, hMk2] <;> dsimp [rm] <;> linarith
      · ext u
        simp only [Q_posZ, polyCellSet, Set.mem_ofPred_eq, H, List.mem_append, or_imp, forall_and,
          List.mem_cons, List.not_mem_nil, or_false, forall_eq, hHalfLe]
        constructor <;> rintro ⟨hb, h1, h2, h3, h4⟩ <;>
          exact ⟨hb, by linarith, by linarith, by linarith, by linarith⟩
    have hQ_negZ : HasPart Q_negZ := by
      let H := base ++ [mkHalf v₀ v₁ 1 2, mkHalf (-v₀) (-v₁) 1 (-2),
                        mkHalf 0 0 1 (-r₁), mkHalf 0 0 (-1) r₂]
      obtain ⟨x₀, x₁, hM_eq, hBaseStrict⟩ := hSec.2 2 (by norm_num)
      refine hSinglePart H (hStrictIntNonempty H (BraidClosure.mkR3 x₀ x₁ (-rm)) ?_) ?_
      · intro p hp
        rcases List.mem_append.mp hp with hb | hs
        · exact hBaseStrict (-rm) p hb
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl | rfl <;>
            rw [hHalfLt, hMk0, hMk1, hMk2] <;> dsimp [rm] <;> linarith
      · ext u
        simp only [Q_negZ, polyCellSet, Set.mem_ofPred_eq, H, List.mem_append, or_imp, forall_and,
          List.mem_cons, List.not_mem_nil, or_false, forall_eq, hHalfLe]
        constructor <;> rintro ⟨hb, h1, h2, h3, h4⟩ <;>
          exact ⟨hb, by linarith, by linarith, by linarith, by linarith⟩
    have hNormPos1 : 0 < v₀ ^ 2 + v₁ ^ 2 + (1 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg v₀, sq_nonneg v₁]
    have hNormPos2 : 0 < v₀ ^ 2 + v₁ ^ 2 + (-1 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg v₀, sq_nonneg v₁]
    have hP_ge : HasPart (Q_negZ ∪ Q_posM) := by
      refine hHasSepUnion v₀ v₁ 1 2 hNormPos1 ?_ ?_ hQ_negZ hQ_posM
      · intro u hu; linarith [hu.2.1]
      · intro u hu; linarith [hu.2.2.1]
    have hP_le : HasPart (Q_negM ∪ Q_posZ) := by
      refine hHasSepUnion v₀ v₁ 1 2 hNormPos1 ?_ ?_ hQ_negM hQ_posZ
      · intro u hu; linarith [hu.2.1]
      · intro u hu; linarith [hu.2.2.1]
    have hAll : HasPart ((Q_negM ∪ Q_posZ) ∪ (Q_negZ ∪ Q_posM)) := by
      refine hHasSepUnion v₀ v₁ (-1) 2 hNormPos2 ?_ ?_ hP_le hP_ge
      · rintro u (hu | hu)
        · linarith [hu.2.2.1]
        · linarith [hu.2.1]
      · rintro u (hu | hu)
        · linarith [hu.2.2.1]
        · linarith [hu.2.1]
    refine hHasCongr ?_ hAll
    ext u
    simp only [plTorusShell, plTorusDist, Q_posM, Q_negM, Q_posZ, Q_negZ,
      Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨hb, hd_lo, hd_hi⟩
      have hm := hSec.1 u hb
      rw [hm] at hd_lo hd_hi
      let q₁ : ℝ := v₀ * u 0 + v₁ * u 1 - 2
      have hq₁_hi : |q₁| ≤ r₂ := le_trans (le_max_left _ _) hd_hi
      have hq₂_hi : |u 2| ≤ r₂ := le_trans (le_max_right _ _) hd_hi
      rcases le_total |u 2| |q₁| with hq2_le | hq1_le
      · have hmax_eq : max (|q₁|) (|u 2|) = |q₁| := max_eq_left hq2_le
        have hq₁_lo : r₁ ≤ |q₁| := by dsimp [q₁] at hmax_eq ⊢; linarith
        rcases abs_le.mp hq₂_hi with ⟨_, _⟩
        rcases le_total 0 q₁ with hq1_pos | hq1_neg
        · have hq₁_abs : |q₁| = q₁ := abs_of_nonneg hq1_pos
          rw [hq₁_abs] at hq2_le hq₁_lo hq₁_hi
          rcases abs_le.mp hq2_le with ⟨ha, hb'⟩
          exact Or.inr (Or.inr ⟨hb, hb', by linarith, hq₁_lo, hq₁_hi⟩)
        · have hq₁_abs : |q₁| = -q₁ := abs_of_nonpos hq1_neg
          rw [hq₁_abs] at hq2_le hq₁_lo hq₁_hi
          rcases abs_le.mp hq2_le with ⟨ha, hb'⟩
          exact Or.inl (Or.inl ⟨hb, by linarith, by linarith, hq₁_lo, hq₁_hi⟩)
      · have hmax_eq : max (|q₁|) (|u 2|) = |u 2| := max_eq_right hq1_le
        have hq₂_lo : r₁ ≤ |u 2| := by dsimp [q₁] at hmax_eq; linarith
        rcases le_total 0 (u 2) with hu2_pos | hu2_neg
        · have hu2_abs : |u 2| = u 2 := abs_of_nonneg hu2_pos
          rw [hu2_abs] at hq1_le hq₂_lo hq₂_hi
          rcases abs_le.mp hq1_le with ⟨ha, hb'⟩
          exact Or.inl (Or.inr ⟨hb, hb', by linarith, hq₂_lo, hq₂_hi⟩)
        · have hu2_abs : |u 2| = -u 2 := abs_of_nonpos hu2_neg
          rw [hu2_abs] at hq1_le hq₂_lo hq₂_hi
          rcases abs_le.mp hq1_le with ⟨ha, hb'⟩
          exact Or.inr (Or.inl ⟨hb, hb', by linarith, hq₂_lo, hq₂_hi⟩)
    · rintro ((⟨hb, h1, h2, h3, h4⟩ | ⟨hb, h1, h2, h3, h4⟩) |
              (⟨hb, h1, h2, h3, h4⟩ | ⟨hb, h1, h2, h3, h4⟩))
      · rw [hSec.1 u hb]
        exact ⟨hb, le_trans (by linarith [neg_le_abs (v₀ * u 0 + v₁ * u 1 - 2)]) (le_max_left _ _),
          max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
      · rw [hSec.1 u hb]
        exact ⟨hb, le_trans (by linarith [le_abs_self (u 2)]) (le_max_right _ _),
          max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
      · rw [hSec.1 u hb]
        exact ⟨hb, le_trans (by linarith [neg_le_abs (u 2)]) (le_max_right _ _),
          max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
      · rw [hSec.1 u hb]
        exact ⟨hb, le_trans (by linarith [le_abs_self (v₀ * u 0 + v₁ * u 1 - 2)]) (le_max_left _ _),
          max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)⟩

  
  let secN : PolyCell3 := [mkHalf 1 (-1) 0 0, mkHalf (-1) (-1) 0 0]
  let secS : PolyCell3 := [mkHalf 1 1 0 0, mkHalf (-1) 1 0 0]
  let secW : PolyCell3 := [mkHalf 1 1 0 0, mkHalf 1 (-1) 0 0]
  let secE : PolyCell3 := [mkHalf (-1) 1 0 0, mkHalf (-1) (-1) 0 0]
  let secEPos : ℝ → PolyCell3 := fun b => [mkHalf (-1) 1 0 0, mkHalf 0 (-1) 0 (-b)]
  let secENeg : ℝ → PolyCell3 := fun b => [mkHalf (-1) (-1) 0 0, mkHalf 0 1 0 (-b)]
  let secEBand : ℝ → ℝ → PolyCell3 :=
    fun y₁ y₂ => [mkHalf (-1) 1 0 0, mkHalf (-1) (-1) 0 0,
                  mkHalf 0 (-1) 0 (-y₁), mkHalf 0 1 0 y₂]

  have hMemN : ∀ u : R3, u ∈ polyCellSet secN ↔ |u 0| ≤ u 1 := by
    intro u
    simp only [secN, polyCellSet, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, hHalfLe, abs_le]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
  have hMemS : ∀ u : R3, u ∈ polyCellSet secS ↔ |u 0| ≤ -u 1 := by
    intro u
    simp only [secS, polyCellSet, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, hHalfLe, abs_le]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
  have hMemW : ∀ u : R3, u ∈ polyCellSet secW ↔ |u 1| ≤ -u 0 := by
    intro u
    simp only [secW, polyCellSet, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, hHalfLe, abs_le]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
  have hMemE : ∀ u : R3, u ∈ polyCellSet secE ↔ |u 1| ≤ u 0 := by
    intro u
    simp only [secE, polyCellSet, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, hHalfLe, abs_le]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
  have hMemEPos : ∀ (b : ℝ) (u : R3), u ∈ polyCellSet (secEPos b) ↔ u 1 ≤ u 0 ∧ b ≤ u 1 := by
    intro b u
    simp only [secEPos, polyCellSet, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, hHalfLe]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
  have hMemENeg : ∀ (b : ℝ) (u : R3), u ∈ polyCellSet (secENeg b) ↔ -u 1 ≤ u 0 ∧ u 1 ≤ -b := by
    intro b u
    simp only [secENeg, polyCellSet, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, hHalfLe]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
  have hMemEBand : ∀ (y₁ y₂ : ℝ) (u : R3),
      u ∈ polyCellSet (secEBand y₁ y₂) ↔ |u 1| ≤ u 0 ∧ y₁ ≤ u 1 ∧ u 1 ≤ y₂ := by
    intro y₁ y₂ u
    simp only [secEBand, polyCellSet, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, hHalfLe, abs_le]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
      fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

  have hIsN : IsMiterSector secN 0 1 := by
    refine ⟨fun u hu => ?_, fun M hM => ⟨0, M, by ring, fun z => ?_⟩⟩
    · have h := (hMemN u).mp hu
      have hu1 : 0 ≤ u 1 := le_trans (abs_nonneg _) h
      rw [abs_of_nonneg hu1, max_eq_right h]; ring
    · simp only [secN, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, hHalfLt, hMk0, hMk1, hMk2]
      exact ⟨by linarith, by linarith⟩
  have hIsS : IsMiterSector secS 0 (-1) := by
    refine ⟨fun u hu => ?_, fun M hM => ⟨0, -M, by ring, fun z => ?_⟩⟩
    · have h := (hMemS u).mp hu
      have hu1 : u 1 ≤ 0 := by linarith [abs_nonneg (u 0)]
      rw [abs_of_nonpos hu1, max_eq_right h]; ring
    · simp only [secS, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, hHalfLt, hMk0, hMk1, hMk2]
      exact ⟨by linarith, by linarith⟩
  have hIsW : IsMiterSector secW (-1) 0 := by
    refine ⟨fun u hu => ?_, fun M hM => ⟨-M, 0, by ring, fun z => ?_⟩⟩
    · have h := (hMemW u).mp hu
      have hu0 : u 0 ≤ 0 := by linarith [abs_nonneg (u 1)]
      rw [abs_of_nonpos hu0, max_eq_left h]; ring
    · simp only [secW, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, hHalfLt, hMk0, hMk1, hMk2]
      exact ⟨by linarith, by linarith⟩
  have hIsE : IsMiterSector secE 1 0 := by
    refine ⟨fun u hu => ?_, fun M hM => ⟨M, 0, by ring, fun z => ?_⟩⟩
    · have h := (hMemE u).mp hu
      have hu0 : 0 ≤ u 0 := le_trans (abs_nonneg _) h
      rw [abs_of_nonneg hu0, max_eq_left h]; ring
    · simp only [secE, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, hHalfLt, hMk0, hMk1, hMk2]
      exact ⟨by linarith, by linarith⟩
  have hIsEPos : ∀ b : ℝ, 0 < b → b < 1 → IsMiterSector (secEPos b) 1 0 := by
    intro b hb0 hb1
    refine ⟨fun u hu => ?_, fun M hM => ⟨M, (b + M) / 2, by ring, fun z => ?_⟩⟩
    · rcases (hMemEPos b u).mp hu with ⟨hu10, hbu1⟩
      have hu1_pos : 0 ≤ u 1 := by linarith
      have hu0_pos : 0 ≤ u 0 := by linarith
      rw [abs_of_nonneg hu0_pos, abs_of_nonneg hu1_pos, max_eq_left hu10]; ring
    · simp only [secEPos, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, hHalfLt, hMk0, hMk1, hMk2]
      exact ⟨by linarith, by linarith⟩
  have hIsENeg : ∀ b : ℝ, 0 < b → b < 1 → IsMiterSector (secENeg b) 1 0 := by
    intro b hb0 hb1
    refine ⟨fun u hu => ?_, fun M hM => ⟨M, -(b + M) / 2, by ring, fun z => ?_⟩⟩
    · rcases (hMemENeg b u).mp hu with ⟨hu10, hbu1⟩
      have hu1_neg : u 1 ≤ 0 := by linarith
      have hu0_pos : 0 ≤ u 0 := by linarith
      rw [abs_of_nonneg hu0_pos, abs_of_nonpos hu1_neg, max_eq_left hu10]; ring
    · simp only [secENeg, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, hHalfLt, hMk0, hMk1, hMk2]
      exact ⟨by linarith, by linarith⟩
  have hIsEBand : ∀ y₁ y₂ : ℝ, -1 < y₁ → y₁ < y₂ → y₂ < 1 →
      IsMiterSector (secEBand y₁ y₂) 1 0 := by
    intro y₁ y₂ hy1 hy12 hy2
    refine ⟨fun u hu => ?_, fun M hM => ⟨M, (y₁ + y₂) / 2, by ring, fun z => ?_⟩⟩
    · rcases (hMemEBand y₁ y₂ u).mp hu with ⟨h, _, _⟩
      have hu0 : 0 ≤ u 0 := le_trans (abs_nonneg _) h
      rw [abs_of_nonneg hu0, max_eq_left h]; ring
    · simp only [secEBand, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, hHalfLt, hMk0, hMk1, hMk2]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

  
  have hCover4 : ∀ u : R3,
      (u ∈ polyCellSet secW ∨ u ∈ polyCellSet secN) ∨
      (u ∈ polyCellSet secS ∨ u ∈ polyCellSet secE) := by
    intro u
    rw [hMemW, hMemN, hMemS, hMemE]
    rcases le_total |u 1| |u 0| with h10 | h01
    · rcases le_total 0 (u 0) with hp | hn
      · rw [abs_of_nonneg hp] at h10; exact Or.inr (Or.inr h10)
      · rw [abs_of_nonpos hn] at h10; exact Or.inl (Or.inl h10)
    · rcases le_total 0 (u 1) with hp | hn
      · rw [abs_of_nonneg hp] at h01; exact Or.inl (Or.inr h01)
      · rw [abs_of_nonpos hn] at h01; exact Or.inr (Or.inl h01)

  have hJoin4Sectors : ∀ {X_W X_N X_S X_E : Set R3},
      X_W ⊆ polyCellSet secW → X_N ⊆ polyCellSet secN →
      X_S ⊆ polyCellSet secS → X_E ⊆ polyCellSet secE →
      HasPart X_W → HasPart X_N → HasPart X_S → HasPart X_E →
      HasPart ((X_W ∪ X_N) ∪ (X_S ∪ X_E)) := by
    intro X_W X_N X_S X_E hW hN hS hE pW pN pS pE
    have pWN : HasPart (X_W ∪ X_N) := by
      refine hHasSepUnion 1 1 0 0 (by norm_num) ?_ ?_ pW pN
      · intro u hu; have h := abs_le.mp ((hMemW u).mp (hW hu)); linarith
      · intro u hu; have h := abs_le.mp ((hMemN u).mp (hN hu)); linarith
    have pSE : HasPart (X_S ∪ X_E) := by
      refine hHasSepUnion 1 1 0 0 (by norm_num) ?_ ?_ pS pE
      · intro u hu; have h := abs_le.mp ((hMemS u).mp (hS hu)); linarith
      · intro u hu; have h := abs_le.mp ((hMemE u).mp (hE hu)); linarith
    refine hHasSepUnion 1 (-1) 0 0 (by norm_num) ?_ ?_ pWN pSE
    · rintro u (hu | hu)
      · have h := abs_le.mp ((hMemW u).mp (hW hu)); linarith
      · have h := abs_le.mp ((hMemN u).mp (hN hu)); linarith
    · rintro u (hu | hu)
      · have h := abs_le.mp ((hMemS u).mp (hS hu)); linarith
      · have h := abs_le.mp ((hMemE u).mp (hE hu)); linarith

  have hFullSlabHasPart : ∀ (R_lo R_hi z_lo z_hi : ℝ),
      1 ≤ R_lo → R_lo < R_hi → z_lo < z_hi →
      HasPart {u : R3 | R_lo ≤ max (|u 0|) (|u 1|) ∧ max (|u 0|) (|u 1|) ≤ R_hi ∧
        z_lo ≤ u 2 ∧ u 2 ≤ z_hi} := by
    intro R_lo R_hi z_lo z_hi h1 hR hz
    have hJoin := hJoin4Sectors
      (fun u hu => hu.1) (fun u hu => hu.1) (fun u hu => hu.1) (fun u hu => hu.1)
      (hSectorSlabHasPart hIsW R_lo R_hi z_lo z_hi h1 hR hz)
      (hSectorSlabHasPart hIsN R_lo R_hi z_lo z_hi h1 hR hz)
      (hSectorSlabHasPart hIsS R_lo R_hi z_lo z_hi h1 hR hz)
      (hSectorSlabHasPart hIsE R_lo R_hi z_lo z_hi h1 hR hz)
    refine hHasCongr ?_ hJoin
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro h
      rcases hCover4 u with (hu | hu) | (hu | hu)
      · exact Or.inl (Or.inl ⟨hu, h⟩)
      · exact Or.inl (Or.inr ⟨hu, h⟩)
      · exact Or.inr (Or.inl ⟨hu, h⟩)
      · exact Or.inr (Or.inr ⟨hu, h⟩)
    · rintro ((⟨_, h⟩ | ⟨_, h⟩) | (⟨_, h⟩ | ⟨_, h⟩)) <;> exact h

  have hTubeSlabHasPart : ∀ (R_lo R_hi : ℝ),
      1 ≤ R_lo → R_lo < R_hi →
      HasPart {u : R3 | R_lo ≤ max (|u 0|) (|u 1|) ∧ max (|u 0|) (|u 1|) ≤ R_hi ∧
        (u 0 ≤ 0 ∨ 1 / 4 ≤ |u 1|) ∧ 1 / 4 ≤ u 2 ∧ u 2 ≤ 1 / 2} := by
    intro R_lo R_hi h1 hR
    have hENeg := hSectorSlabHasPart (hIsENeg (1 / 4) (by norm_num) (by norm_num))
      R_lo R_hi (1 / 4) (1 / 2) h1 hR (by norm_num)
    have hEPos := hSectorSlabHasPart (hIsEPos (1 / 4) (by norm_num) (by norm_num))
      R_lo R_hi (1 / 4) (1 / 2) h1 hR (by norm_num)
    have hEBoth := hHasSepUnion 0 1 0 0 (by norm_num)
      (fun u hu => by have h := (hMemENeg (1 / 4) u).mp hu.1; linarith)
      (fun u hu => by have h := (hMemEPos (1 / 4) u).mp hu.1; linarith)
      hENeg hEPos
    have hSubE : ∀ u ∈ {u : R3 | u ∈ polyCellSet (secENeg (1 / 4)) ∧
          R_lo ≤ max (|u 0|) (|u 1|) ∧ max (|u 0|) (|u 1|) ≤ R_hi ∧ 1 / 4 ≤ u 2 ∧ u 2 ≤ 1 / 2} ∪
        {u : R3 | u ∈ polyCellSet (secEPos (1 / 4)) ∧
          R_lo ≤ max (|u 0|) (|u 1|) ∧ max (|u 0|) (|u 1|) ≤ R_hi ∧ 1 / 4 ≤ u 2 ∧ u 2 ≤ 1 / 2},
        u ∈ polyCellSet secE := by
      rintro u (hu | hu)
      · rcases (hMemENeg (1 / 4) u).mp hu.1 with ⟨h1', h2'⟩
        rw [hMemE, abs_of_nonpos (by linarith)]; exact h1'
      · rcases (hMemEPos (1 / 4) u).mp hu.1 with ⟨h1', h2'⟩
        rw [hMemE, abs_of_nonneg (by linarith)]; exact h1'
    have hJoin := hJoin4Sectors
      (fun u hu => hu.1) (fun u hu => hu.1) (fun u hu => hu.1) hSubE
      (hSectorSlabHasPart hIsW R_lo R_hi (1 / 4) (1 / 2) h1 hR (by norm_num))
      (hSectorSlabHasPart hIsN R_lo R_hi (1 / 4) (1 / 2) h1 hR (by norm_num))
      (hSectorSlabHasPart hIsS R_lo R_hi (1 / 4) (1 / 2) h1 hR (by norm_num))
      hEBoth
    refine hHasCongr ?_ hJoin
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨hlo, hhi, htube, hz1, hz2⟩
      rcases hCover4 u with (hu | hu) | (hu | hu)
      · exact Or.inl (Or.inl ⟨hu, hlo, hhi, hz1, hz2⟩)
      · exact Or.inl (Or.inr ⟨hu, hlo, hhi, hz1, hz2⟩)
      · exact Or.inr (Or.inl ⟨hu, hlo, hhi, hz1, hz2⟩)
      · have hu_e := (hMemE u).mp hu
        rcases le_or_gt (u 0) 0 with hu0_le | hu0_gt
        · refine Or.inl (Or.inl ⟨(hMemW u).mpr ?_, hlo, hhi, hz1, hz2⟩)
          linarith [abs_nonneg (u 1)]
        · have hy14 : 1 / 4 ≤ |u 1| := by
            rcases htube with h | h
            · linarith
            · exact h
          rcases abs_le.mp hu_e with ⟨he1, he2⟩
          rcases le_abs.mp hy14 with hy_pos | hy_neg
          · exact Or.inr (Or.inr (Or.inr
              ⟨(hMemEPos (1 / 4) u).mpr ⟨he2, hy_pos⟩, hlo, hhi, hz1, hz2⟩))
          · exact Or.inr (Or.inr (Or.inl
              ⟨(hMemENeg (1 / 4) u).mpr ⟨by linarith, by linarith⟩, hlo, hhi, hz1, hz2⟩))
    · rintro ((⟨hu, hlo, hhi, hz1, hz2⟩ | ⟨hu, hlo, hhi, hz1, hz2⟩) |
              (⟨hu, hlo, hhi, hz1, hz2⟩ |
               (⟨hu, hlo, hhi, hz1, hz2⟩ | ⟨hu, hlo, hhi, hz1, hz2⟩)))
      · have hw := (hMemW u).mp hu
        exact ⟨hlo, hhi, Or.inl (by linarith [abs_nonneg (u 1)]), hz1, hz2⟩
      · have hn := (hMemN u).mp hu
        have hm : max (|u 0|) (|u 1|) = |u 1| := by
          rw [abs_of_nonneg (le_trans (abs_nonneg _) hn), max_eq_right hn]
        exact ⟨hlo, hhi, Or.inr (by linarith), hz1, hz2⟩
      · have hs := (hMemS u).mp hu
        have hm : max (|u 0|) (|u 1|) = |u 1| := by
          have hu1 : u 1 ≤ 0 := by linarith [abs_nonneg (u 0)]
          rw [abs_of_nonpos hu1, max_eq_right hs]
        exact ⟨hlo, hhi, Or.inr (by linarith), hz1, hz2⟩
      · rcases (hMemENeg (1 / 4) u).mp hu with ⟨_, h2'⟩
        exact ⟨hlo, hhi, Or.inr (by linarith [neg_le_abs (u 1)]), hz1, hz2⟩
      · rcases (hMemEPos (1 / 4) u).mp hu with ⟨_, h2'⟩
        exact ⟨hlo, hhi, Or.inr (by linarith [le_abs_self (u 1)]), hz1, hz2⟩

  have hFullShellHasPart : ∀ (r₁ r₂ : ℝ),
      0 < r₁ → r₁ < r₂ → r₂ ≤ 9 / 16 → HasPart (plTorusShell r₁ r₂) := by
    intro r₁ r₂ hr1 hr hr2
    have hJoin := hJoin4Sectors
      (fun u hu => hu.1) (fun u hu => hu.1) (fun u hu => hu.1) (fun u hu => hu.1)
      (hSectorShellHasPart hIsW r₁ r₂ hr1 hr hr2)
      (hSectorShellHasPart hIsN r₁ r₂ hr1 hr hr2)
      (hSectorShellHasPart hIsS r₁ r₂ hr1 hr hr2)
      (hSectorShellHasPart hIsE r₁ r₂ hr1 hr hr2)
    refine hHasCongr ?_ hJoin
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro h
      rcases hCover4 u with (hu | hu) | (hu | hu)
      · exact Or.inl (Or.inl ⟨hu, h⟩)
      · exact Or.inl (Or.inr ⟨hu, h⟩)
      · exact Or.inr (Or.inl ⟨hu, h⟩)
      · exact Or.inr (Or.inr ⟨hu, h⟩)
    · rintro ((⟨_, h⟩ | ⟨_, h⟩) | (⟨_, h⟩ | ⟨_, h⟩)) <;> exact h

  have hTubeShellHasPart : ∀ (r₁ r₂ : ℝ),
      0 < r₁ → r₁ < r₂ → r₂ ≤ 9 / 16 →
      HasPart {u : R3 | u ∈ plTorusShell r₁ r₂ ∧ (u 0 ≤ 0 ∨ 1 / 4 ≤ |u 1|)} := by
    intro r₁ r₂ hr1 hr hr2
    have hENeg := hSectorShellHasPart (hIsENeg (1 / 4) (by norm_num) (by norm_num))
      r₁ r₂ hr1 hr hr2
    have hEPos := hSectorShellHasPart (hIsEPos (1 / 4) (by norm_num) (by norm_num))
      r₁ r₂ hr1 hr hr2
    have hEBoth := hHasSepUnion 0 1 0 0 (by norm_num)
      (fun u hu => by have h := (hMemENeg (1 / 4) u).mp hu.1; linarith)
      (fun u hu => by have h := (hMemEPos (1 / 4) u).mp hu.1; linarith)
      hENeg hEPos
    have hSubE : ∀ u ∈ {u : R3 | u ∈ polyCellSet (secENeg (1 / 4)) ∧ u ∈ plTorusShell r₁ r₂} ∪
        {u : R3 | u ∈ polyCellSet (secEPos (1 / 4)) ∧ u ∈ plTorusShell r₁ r₂},
        u ∈ polyCellSet secE := by
      rintro u (hu | hu)
      · rcases (hMemENeg (1 / 4) u).mp hu.1 with ⟨h1', h2'⟩
        rw [hMemE, abs_of_nonpos (by linarith)]; exact h1'
      · rcases (hMemEPos (1 / 4) u).mp hu.1 with ⟨h1', h2'⟩
        rw [hMemE, abs_of_nonneg (by linarith)]; exact h1'
    have hJoin := hJoin4Sectors
      (fun u hu => hu.1) (fun u hu => hu.1) (fun u hu => hu.1) hSubE
      (hSectorShellHasPart hIsW r₁ r₂ hr1 hr hr2)
      (hSectorShellHasPart hIsN r₁ r₂ hr1 hr hr2)
      (hSectorShellHasPart hIsS r₁ r₂ hr1 hr hr2)
      hEBoth
    refine hHasCongr ?_ hJoin
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨hsh, htube⟩
      rcases hCover4 u with (hu | hu) | (hu | hu)
      · exact Or.inl (Or.inl ⟨hu, hsh⟩)
      · exact Or.inl (Or.inr ⟨hu, hsh⟩)
      · exact Or.inr (Or.inl ⟨hu, hsh⟩)
      · have hu_e := (hMemE u).mp hu
        rcases le_or_gt (u 0) 0 with hu0_le | hu0_gt
        · refine Or.inl (Or.inl ⟨(hMemW u).mpr ?_, hsh⟩)
          linarith [abs_nonneg (u 1)]
        · have hy14 : 1 / 4 ≤ |u 1| := by
            rcases htube with h | h
            · linarith
            · exact h
          rcases abs_le.mp hu_e with ⟨he1, he2⟩
          rcases le_abs.mp hy14 with hy_pos | hy_neg
          · exact Or.inr (Or.inr (Or.inr ⟨(hMemEPos (1 / 4) u).mpr ⟨he2, hy_pos⟩, hsh⟩))
          · exact Or.inr (Or.inr (Or.inl
              ⟨(hMemENeg (1 / 4) u).mpr ⟨by linarith, by linarith⟩, hsh⟩))
    · rintro ((⟨hu, hsh⟩ | ⟨hu, hsh⟩) | (⟨hu, hsh⟩ | (⟨hu, hsh⟩ | ⟨hu, hsh⟩)))
      · have hw := (hMemW u).mp hu
        exact ⟨hsh, Or.inl (by linarith [abs_nonneg (u 1)])⟩
      · have hn := (hMemN u).mp hu
        have hm_rad : |max (|u 0|) (|u 1|) - 2| ≤ r₂ := le_trans (le_max_left _ _) hsh.2
        have hm_lo : 23 / 16 ≤ max (|u 0|) (|u 1|) := by linarith [(abs_le.mp hm_rad).1]
        have hm_eq : max (|u 0|) (|u 1|) = |u 1| := by
          rw [abs_of_nonneg (le_trans (abs_nonneg _) hn), max_eq_right hn]
        exact ⟨hsh, Or.inr (by linarith)⟩
      · have hs := (hMemS u).mp hu
        have hm_rad : |max (|u 0|) (|u 1|) - 2| ≤ r₂ := le_trans (le_max_left _ _) hsh.2
        have hm_lo : 23 / 16 ≤ max (|u 0|) (|u 1|) := by linarith [(abs_le.mp hm_rad).1]
        have hm_eq : max (|u 0|) (|u 1|) = |u 1| := by
          have hu1 : u 1 ≤ 0 := by linarith [abs_nonneg (u 0)]
          rw [abs_of_nonpos hu1, max_eq_right hs]
        exact ⟨hsh, Or.inr (by linarith)⟩
      · rcases (hMemENeg (1 / 4) u).mp hu with ⟨_, h2'⟩
        exact ⟨hsh, Or.inr (by linarith [neg_le_abs (u 1)])⟩
      · rcases (hMemEPos (1 / 4) u).mp hu with ⟨_, h2'⟩
        exact ⟨hsh, Or.inr (by linarith [le_abs_self (u 1)])⟩

  
  refine ⟨?_, ?_⟩
  · 
    intro r_in r_out hr_in hr_out r_in' r_out'
    have hr_in_lo : 1 / 4 < r_in := hr_in.1
    have hr_in_hi : r_in < 9 / 32 := hr_in.2
    have hr_out_lo : 15 / 32 < r_out := hr_out.1
    have hr_out_hi : r_out < 1 / 2 := hr_out.2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · 
      refine hHasCongr ?_ (hTubeShellHasPart r_out (1 / 2)
        (by linarith) (by linarith) (by norm_num))
      ext u
      simp only [tubeCollarOut, shellPieceTube, plTorusShell, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨⟨_, h2⟩, ht⟩, hro⟩ => ⟨⟨hro, h2⟩, ht⟩,
        fun ⟨⟨hro, h2⟩, ht⟩ => ⟨⟨⟨by linarith, h2⟩, ht⟩, hro⟩⟩
    · 
      refine hHasCongr ?_ (hTubeShellHasPart (1 / 4) r_in
        (by norm_num) (by linarith) (by linarith))
      ext u
      simp only [tubeCollarIn, shellPieceTube, plTorusShell, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨⟨h1, _⟩, ht⟩, hri⟩ => ⟨⟨h1, hri⟩, ht⟩,
        fun ⟨⟨h1, hri⟩, ht⟩ => ⟨⟨⟨h1, by linarith⟩, ht⟩, hri⟩⟩
    · 
      have hLatNeg := hSectorShellHasPart
        (hIsEBand (-(5 / 16)) (-(1 / 4)) (by norm_num) (by norm_num) (by norm_num))
        r_in r_out (by linarith) (by linarith) (by linarith)
      have hLatPos := hSectorShellHasPart
        (hIsEBand (1 / 4) (5 / 16) (by norm_num) (by norm_num) (by norm_num))
        r_in r_out (by linarith) (by linarith) (by linarith)
      refine hHasCongr ?_ (hHasSepUnion 0 1 0 0 (by norm_num)
        (fun u hu => by have h := (hMemEBand _ _ u).mp hu.1; linarith)
        (fun u hu => by have h := (hMemEBand _ _ u).mp hu.1; linarith)
        hLatNeg hLatPos)
      ext u
      simp only [tubeCollarLatMid, shellPieceAnnWide, shellPieceTube, plTorusShell,
        Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨⟨_, hu0_ge, hy_516⟩, ⟨_, htube⟩, hri, hro⟩
        have hm_rad : |max (|u 0|) (|u 1|) - 2| ≤ r_out := le_trans (le_max_left _ _) hro
        have hm_lo : 3 / 2 < max (|u 0|) (|u 1|) := by linarith [(abs_le.mp hm_rad).1]
        have hu0_abs : 3 / 2 < |u 0| := by
          rcases lt_max_iff.mp hm_lo with h | h
          · exact h
          · linarith
        have hu0_gt : 3 / 2 < u 0 := by rwa [abs_of_nonneg hu0_ge] at hu0_abs
        have hy_14 : 1 / 4 ≤ |u 1| := by
          rcases htube with h | h
          · linarith
          · exact h
        have hy_le_x : |u 1| ≤ u 0 := by linarith
        rcases abs_le.mp hy_516 with ⟨hy_lo, hy_hi⟩
        rcases le_abs.mp hy_14 with hy_pos | hy_neg
        · exact Or.inr ⟨(hMemEBand _ _ u).mpr ⟨hy_le_x, hy_pos, hy_hi⟩, hri, hro⟩
        · exact Or.inl ⟨(hMemEBand _ _ u).mpr ⟨hy_le_x, hy_lo, by linarith⟩, hri, hro⟩
      · rintro (⟨hb, hri, hro⟩ | ⟨hb, hri, hro⟩)
        · rcases (hMemEBand _ _ u).mp hb with ⟨hyx, hy1, hy2⟩
          have hu0_ge : 0 ≤ u 0 := le_trans (abs_nonneg _) hyx
          exact ⟨⟨⟨by linarith, by linarith⟩, hu0_ge, abs_le.mpr ⟨hy1, by linarith⟩⟩,
            ⟨⟨by linarith, by linarith⟩, Or.inr (by linarith [neg_le_abs (u 1)])⟩, hri, hro⟩
        · rcases (hMemEBand _ _ u).mp hb with ⟨hyx, hy1, hy2⟩
          have hu0_ge : 0 ≤ u 0 := le_trans (abs_nonneg _) hyx
          exact ⟨⟨⟨by linarith, by linarith⟩, hu0_ge, abs_le.mpr ⟨by linarith, hy2⟩⟩,
            ⟨⟨by linarith, by linarith⟩, Or.inr (by linarith [le_abs_self (u 1)])⟩, hri, hro⟩
    · 
      exact hFullShellHasPart (1 / 2) (9 / 16) (by norm_num) (by norm_num) (by norm_num)
    · 
      exact hFullShellHasPart (3 / 16) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
    · 
      have hrin'1 : 3 / 16 < r_in' := by dsimp [r_in']; linarith
      have hrin'2 : r_in' < 9 / 32 := by dsimp [r_in']; linarith
      have hrout'1 : 15 / 32 < r_out' := by dsimp [r_out']; linarith
      have hrout'2 : r_out' < 9 / 16 := by dsimp [r_out']; linarith
      let twoBands : PolyCell3 → Set R3 := fun base =>
        {u : R3 | u ∈ polyCellSet base ∧ u ∈ plTorusShell (3 / 16) r_in'} ∪
        {u : R3 | u ∈ polyCellSet base ∧ u ∈ plTorusShell r_out' (9 / 16)}
      have hTwoBands : ∀ {base : PolyCell3} {v₀ v₁ : ℝ},
          IsMiterSector base v₀ v₁ → HasPart (twoBands base) := by
        intro base v₀ v₁ hSec
        refine hHasDisjUnion ?_
          (hSectorShellHasPart hSec (3 / 16) r_in' (by norm_num) hrin'1 (by linarith))
          (hSectorShellHasPart hSec r_out' (9 / 16) (by linarith) hrout'2 (by norm_num))
        rw [Set.disjoint_left]
        intro u hu1 hu2
        have h1 : plTorusDist u ≤ r_in' := hu1.2.2
        have h2 : r_out' ≤ plTorusDist u := hu2.2.1
        linarith
      have hSubTwo : ∀ (base : PolyCell3), twoBands base ⊆ polyCellSet base := by
        rintro base u (hu | hu) <;> exact hu.1
      let E_mid : Set R3 :=
        {u : R3 | u ∈ polyCellSet (secEBand (-(9 / 32)) (9 / 32)) ∧
          u ∈ plTorusShell (3 / 16) (9 / 16)}
      let E_pos : Set R3 := twoBands (secEPos (9 / 32))
      let E_neg : Set R3 := twoBands (secENeg (9 / 32))
      have pEmid : HasPart E_mid :=
        hSectorShellHasPart (hIsEBand (-(9 / 32)) (9 / 32) (by norm_num) (by norm_num) (by norm_num))
          (3 / 16) (9 / 16) (by norm_num) (by norm_num) (by norm_num)
      have pEpos : HasPart E_pos :=
        hTwoBands (hIsEPos (9 / 32) (by norm_num) (by norm_num))
      have pEneg : HasPart E_neg :=
        hTwoBands (hIsENeg (9 / 32) (by norm_num) (by norm_num))
      have pEmidPos : HasPart (E_mid ∪ E_pos) := by
        refine hHasSepUnion 0 1 0 (9 / 32) (by norm_num) ?_ ?_ pEmid pEpos
        · intro u hu; have h := (hMemEBand _ _ u).mp hu.1; linarith
        · rintro u (hu | hu) <;> { have h := (hMemEPos (9 / 32) u).mp hu.1; linarith }
      have pEall : HasPart (E_neg ∪ (E_mid ∪ E_pos)) := by
        refine hHasSepUnion 0 1 0 (-(9 / 32)) (by norm_num) ?_ ?_ pEneg pEmidPos
        · rintro u (hu | hu) <;> { have h := (hMemENeg (9 / 32) u).mp hu.1; linarith }
        · rintro u (hu | (hu | hu))
          · have h := (hMemEBand _ _ u).mp hu.1; linarith
          · have h := (hMemEPos (9 / 32) u).mp hu.1; linarith
          · have h := (hMemEPos (9 / 32) u).mp hu.1; linarith
      have hSubEall : E_neg ∪ (E_mid ∪ E_pos) ⊆ polyCellSet secE := by
        rintro u ((hu | hu) | (hu | (hu | hu)))
        · rcases (hMemENeg (9 / 32) u).mp hu.1 with ⟨h1, h2⟩
          rw [hMemE, abs_of_nonpos (by linarith)]; exact h1
        · rcases (hMemENeg (9 / 32) u).mp hu.1 with ⟨h1, h2⟩
          rw [hMemE, abs_of_nonpos (by linarith)]; exact h1
        · exact (hMemE u).mpr ((hMemEBand _ _ u).mp hu.1).1
        · rcases (hMemEPos (9 / 32) u).mp hu.1 with ⟨h1, h2⟩
          rw [hMemE, abs_of_nonneg (by linarith)]; exact h1
        · rcases (hMemEPos (9 / 32) u).mp hu.1 with ⟨h1, h2⟩
          rw [hMemE, abs_of_nonneg (by linarith)]; exact h1
      have hJoin := hJoin4Sectors
        (hSubTwo secW) (hSubTwo secN) (hSubTwo secS) hSubEall
        (hTwoBands hIsW) (hTwoBands hIsN) (hTwoBands hIsS) pEall
      refine hHasCongr ?_ hJoin
      ext u
      simp only [tubePeelBlock, twoBands, E_mid, E_pos, E_neg, plTorusShell,
        Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨⟨hd_lo, hd_hi⟩, hcond⟩
        have hm_rad : |max (|u 0|) (|u 1|) - 2| ≤ 9 / 16 := le_trans (le_max_left _ _) hd_hi
        have hm_lo : 23 / 16 ≤ max (|u 0|) (|u 1|) := by linarith [(abs_le.mp hm_rad).1]
        rcases hcond with h_in | h_out | ⟨hu0_ge, hy_932⟩
        · rcases hCover4 u with (hu | hu) | (hu | hu)
          · exact Or.inl (Or.inl (Or.inl ⟨hu, hd_lo, h_in⟩))
          · exact Or.inl (Or.inr (Or.inl ⟨hu, hd_lo, h_in⟩))
          · exact Or.inr (Or.inl (Or.inl ⟨hu, hd_lo, h_in⟩))
          · rcases abs_le.mp ((hMemE u).mp hu) with ⟨he1, he2⟩
            rcases le_total (u 1) (-(9 / 32)) with hy_le | hy_ge
            · exact Or.inr (Or.inr (Or.inl (Or.inl
                ⟨(hMemENeg (9 / 32) u).mpr ⟨by linarith, hy_le⟩, hd_lo, h_in⟩)))
            · rcases le_total (9 / 32) (u 1) with hy_ge' | hy_le'
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨(hMemEPos (9 / 32) u).mpr ⟨he2, hy_ge'⟩, hd_lo, h_in⟩))))
              · exact Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨(hMemEBand _ _ u).mpr ⟨(hMemE u).mp hu, hy_ge, hy_le'⟩, hd_lo, hd_hi⟩)))
        · rcases hCover4 u with (hu | hu) | (hu | hu)
          · exact Or.inl (Or.inl (Or.inr ⟨hu, h_out, hd_hi⟩))
          · exact Or.inl (Or.inr (Or.inr ⟨hu, h_out, hd_hi⟩))
          · exact Or.inr (Or.inl (Or.inr ⟨hu, h_out, hd_hi⟩))
          · rcases abs_le.mp ((hMemE u).mp hu) with ⟨he1, he2⟩
            rcases le_total (u 1) (-(9 / 32)) with hy_le | hy_ge
            · exact Or.inr (Or.inr (Or.inl (Or.inr
                ⟨(hMemENeg (9 / 32) u).mpr ⟨by linarith, hy_le⟩, h_out, hd_hi⟩)))
            · rcases le_total (9 / 32) (u 1) with hy_ge' | hy_le'
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨(hMemEPos (9 / 32) u).mpr ⟨he2, hy_ge'⟩, h_out, hd_hi⟩))))
              · exact Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨(hMemEBand _ _ u).mpr ⟨(hMemE u).mp hu, hy_ge, hy_le'⟩, hd_lo, hd_hi⟩)))
        · have hu0_abs : 23 / 16 ≤ |u 0| := by
            rcases le_max_iff.mp hm_lo with h | h
            · exact h
            · linarith
          have hu0_big : 23 / 16 ≤ u 0 := by rwa [abs_of_nonneg hu0_ge] at hu0_abs
          rcases abs_le.mp hy_932 with ⟨hy1, hy2⟩
          exact Or.inr (Or.inr (Or.inr (Or.inl
            ⟨(hMemEBand _ _ u).mpr ⟨by linarith, hy1, hy2⟩, hd_lo, hd_hi⟩)))
      · rintro (((⟨_, hd1, hd2⟩ | ⟨_, hd1, hd2⟩) | (⟨_, hd1, hd2⟩ | ⟨_, hd1, hd2⟩)) |
                ((⟨_, hd1, hd2⟩ | ⟨_, hd1, hd2⟩) |
                 ((⟨_, hd1, hd2⟩ | ⟨_, hd1, hd2⟩) |
                  (⟨hb, hd1, hd2⟩ | (⟨_, hd1, hd2⟩ | ⟨_, hd1, hd2⟩)))))
        · exact ⟨⟨hd1, by linarith⟩, Or.inl hd2⟩
        · exact ⟨⟨by linarith, hd2⟩, Or.inr (Or.inl hd1)⟩
        · exact ⟨⟨hd1, by linarith⟩, Or.inl hd2⟩
        · exact ⟨⟨by linarith, hd2⟩, Or.inr (Or.inl hd1)⟩
        · exact ⟨⟨hd1, by linarith⟩, Or.inl hd2⟩
        · exact ⟨⟨by linarith, hd2⟩, Or.inr (Or.inl hd1)⟩
        · exact ⟨⟨hd1, by linarith⟩, Or.inl hd2⟩
        · exact ⟨⟨by linarith, hd2⟩, Or.inr (Or.inl hd1)⟩
        · rcases (hMemEBand _ _ u).mp hb with ⟨hyx, hy1, hy2⟩
          exact ⟨⟨hd1, hd2⟩, Or.inr (Or.inr ⟨le_trans (abs_nonneg _) hyx, abs_le.mpr ⟨hy1, hy2⟩⟩)⟩
        · exact ⟨⟨hd1, by linarith⟩, Or.inl hd2⟩
        · exact ⟨⟨by linarith, hd2⟩, Or.inr (Or.inl hd1)⟩

  · 
    intro Ω_out Ω_in Ω_ann
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · 
      refine hHasCongr ?_ (hFullSlabHasPart (59 / 32) (69 / 32) (1 / 2) (9 / 16)
        (by norm_num) (by norm_num) (by norm_num))
      ext u
      simp only [Ω_out, diskCutFatBox, Set.mem_ofPred_eq, abs_le]
      exact ⟨fun ⟨⟨⟨h1, h2⟩, _, hz2⟩, hz1⟩ => ⟨by linarith, by linarith, hz1, hz2⟩,
        fun ⟨h1, h2, hz1, hz2⟩ => ⟨⟨⟨by linarith, by linarith⟩, by linarith, hz2⟩, hz1⟩⟩
    · 
      refine hHasCongr ?_ (hFullSlabHasPart (59 / 32) (69 / 32) (3 / 16) (1 / 4)
        (by norm_num) (by norm_num) (by norm_num))
      ext u
      simp only [Ω_in, diskCutFatBox, Set.mem_ofPred_eq, abs_le]
      exact ⟨fun ⟨⟨⟨h1, h2⟩, hz1, _⟩, hz2⟩ => ⟨by linarith, by linarith, hz1, hz2⟩,
        fun ⟨h1, h2, hz1, hz2⟩ => ⟨⟨⟨by linarith, by linarith⟩, hz1, by linarith⟩, hz2⟩⟩
    · 
      refine hHasCongr ?_ (hBoxHasPart (59 / 32) (69 / 32) (-(1 / 4)) (1 / 4) (1 / 4) (1 / 2)
        (by norm_num) (by norm_num) (by norm_num))
      ext u
      simp only [Ω_ann, diskCutFatBox, boxSet, Set.mem_ofPred_eq, abs_le]
      constructor
      · rintro ⟨⟨⟨hr1, hr2⟩, _, _⟩, hz1, hz2, hu0, hy1, hy2⟩
        have hm_lo : 59 / 32 ≤ max (|u 0|) (|u 1|) := by linarith
        have hm_hi : max (|u 0|) (|u 1|) ≤ 69 / 32 := by linarith
        have hy_abs : |u 1| ≤ 1 / 4 := abs_le.mpr ⟨hy1, hy2⟩
        have hu0_abs_lo : 59 / 32 ≤ |u 0| := by
          rcases le_max_iff.mp hm_lo with h | h
          · exact h
          · linarith
        have hu0_abs_hi : |u 0| ≤ 69 / 32 := le_trans (le_max_left _ _) hm_hi
        rw [abs_of_nonneg hu0] at hu0_abs_lo hu0_abs_hi
        exact ⟨hu0_abs_lo, hu0_abs_hi, hy1, hy2, hz1, hz2⟩
      · rintro ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩
        have hu0 : 0 ≤ u 0 := by linarith
        have hy_abs : |u 1| ≤ 1 / 4 := abs_le.mpr ⟨hy1, hy2⟩
        have hm_eq : max (|u 0|) (|u 1|) = u 0 := by
          rw [abs_of_nonneg hu0]
          exact max_eq_left (by linarith)
        rw [hm_eq]
        exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
          hz1, hz2, hu0, hy1, hy2⟩
    · 
      refine hHasCongr ?_ (hTubeSlabHasPart (15 / 8) (17 / 8) (by norm_num) (by norm_num))
      ext u
      simp only [shellPieceDisk, shellPieceTube, plTorusShell, plTorusDist, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨⟨hd_lo, hd_hi⟩, ht⟩, hrad, hz0⟩
        rcases abs_le.mp hrad with ⟨hr1, hr2⟩
        have hz_hi : |u 2| ≤ 1 / 2 := le_trans (le_max_right _ _) hd_hi
        have hz_lo : 1 / 4 ≤ |u 2| := by
          rcases le_max_iff.mp hd_lo with h | h
          · linarith
          · exact h
        rw [abs_of_nonneg hz0] at hz_lo hz_hi
        exact ⟨by linarith, by linarith, ht, hz_lo, hz_hi⟩
      · rintro ⟨h1, h2, ht, hz1, hz2⟩
        have hrad : |max (|u 0|) (|u 1|) - 2| ≤ 1 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hz0 : 0 ≤ u 2 := by linarith
        have hu2_abs : |u 2| = u 2 := abs_of_nonneg hz0
        refine ⟨⟨⟨?_, ?_⟩, ht⟩, hrad, hz0⟩
        · exact le_trans (by linarith) (le_max_right _ _)
        · exact max_le (by linarith) (by linarith)
    · 
      refine hHasCongr ?_ (hTubeSlabHasPart (59 / 32) (69 / 32) (by norm_num) (by norm_num))
      ext u
      simp only [shellPieceDiskWide, shellPieceTube, plTorusShell, plTorusDist, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨⟨hd_lo, hd_hi⟩, ht⟩, hrad, hz0⟩
        rcases abs_le.mp hrad with ⟨hr1, hr2⟩
        have hz_hi : |u 2| ≤ 1 / 2 := le_trans (le_max_right _ _) hd_hi
        have hz_lo : 1 / 4 ≤ |u 2| := by
          rcases le_max_iff.mp hd_lo with h | h
          · linarith
          · exact h
        rw [abs_of_nonneg hz0] at hz_lo hz_hi
        exact ⟨by linarith, by linarith, ht, hz_lo, hz_hi⟩
      · rintro ⟨h1, h2, ht, hz1, hz2⟩
        have hrad : |max (|u 0|) (|u 1|) - 2| ≤ 5 / 32 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hz0 : 0 ≤ u 2 := by linarith
        have hu2_abs : |u 2| = u 2 := abs_of_nonneg hz0
        refine ⟨⟨⟨?_, ?_⟩, ht⟩, hrad, hz0⟩
        · exact le_trans (by linarith) (le_max_right _ _)
        · exact max_le (by linarith) (by linarith)
    · 
      refine hHasCongr ?_ (hFullSlabHasPart (15 / 8) (17 / 8) (7 / 32) (17 / 32)
        (by norm_num) (by norm_num) (by norm_num))
      ext u
      simp only [diskCutSlab0, Set.mem_ofPred_eq, abs_le]
      exact ⟨fun ⟨⟨h1, h2⟩, hz1, hz2⟩ => ⟨by linarith, by linarith, hz1, hz2⟩,
        fun ⟨h1, h2, hz1, hz2⟩ => ⟨⟨by linarith, by linarith⟩, hz1, hz2⟩⟩
    · 
      intro η hη
      refine hHasCongr ?_ (hFrameHasPart (1 - η) 1
        (by linarith [hη.2]) (by linarith [hη.1]) (by norm_num))
      ext x
      simp only [cubeRimShell, closedCube3, frameSet, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hc, hrim⟩
        exact ⟨hrim, max_le (hc 0) (hc 1), hc 2⟩
      · rintro ⟨hrim, hxy, hz⟩
        refine ⟨?_, hrim⟩
        intro i
        fin_cases i
        · exact le_trans (le_max_left _ _) hxy
        · exact le_trans (le_max_right _ _) hxy
        · exact hz
    · 
      refine hHasCongr ?_ (hBoxHasPart (-(1 / 2)) (1 / 2) (-(1 / 2)) (1 / 2) (-(5 / 32)) (5 / 32)
        (by norm_num) (by norm_num) (by norm_num))
      ext w
      simp only [cubeBox532, boxSet, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨_, hz⟩, hxy⟩
        rcases max_le_iff.mp hxy with ⟨h0, h1⟩
        rcases abs_le.mp h0 with ⟨h0a, h0b⟩
        rcases abs_le.mp h1 with ⟨h1a, h1b⟩
        rcases abs_le.mp hz with ⟨hza, hzb⟩
        exact ⟨h0a, h0b, h1a, h1b, hza, hzb⟩
      · rintro ⟨h0a, h0b, h1a, h1b, hza, hzb⟩
        have hxy : max (|w 0|) (|w 1|) ≤ 1 / 2 :=
          max_le (abs_le.mpr ⟨h0a, h0b⟩) (abs_le.mpr ⟨h1a, h1b⟩)
        exact ⟨⟨by linarith, abs_le.mpr ⟨hza, hzb⟩⟩, hxy⟩
    · 
      refine hHasCongr ?_ (hFrameHasPart (3 / 8) (3 / 16)
        (by norm_num) (by norm_num) (by norm_num))
      ext w
      simp only [cubeBox316, frameSet, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h3, h1, h2⟩,
        fun ⟨h3, h1, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩


theorem global_pa_trough_chart_bijection (hGPA_aff : ∀ (w : R3) (c : ℝ), IsGlobalPA (fun x => inner ℝ w x + c))
    (hGPA_smul : ∀ (a : ℝ) (f : R3 → ℝ), IsGlobalPA f → IsGlobalPA (fun x => a * f x))
    (hGPA_ops : ∀ f g : R3 → ℝ, IsGlobalPA f → IsGlobalPA g →
      IsGlobalPA (fun x => f x + g x) ∧
      IsGlobalPA (fun x => f x - g x) ∧
      IsGlobalPA (fun x => max (f x) (g x)) ∧
      IsGlobalPA (fun x => min (f x) (g x)))
    (hGPA_mk : ∀ (X : Set R3) (cells_X : List PolyCell3) (f₀ f₁ f₂ : R3 → ℝ),
      IsPolyCellPartition X cells_X →
      IsGlobalPA f₀ → IsGlobalPA f₁ → IsGlobalPA f₂ →
      IsPiecewiseAffineMapOn X (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)))
    (r_in r_out : ℝ)
    (hr_in : r_in ∈ Set.Ioo (1 / 4 : ℝ) (9 / 32))
    (hr_out : r_out ∈ Set.Ioo (15 / 32 : ℝ) (1 / 2)) :
    let r_in' : ℝ := (1 / 4 + r_in) / 2
    let r_out' : ℝ := (r_out + 1 / 2) / 2
    ∃ Θ_disk : R3 → R3,
      IsPiecewiseAffineMapOn cubeBox316 Θ_disk ∧
      Set.InjOn Θ_disk cubeBox316 ∧
      Θ_disk '' cubeBox316 = shellPieceDiskWide316 ∧
      (∀ w ∈ cubeBox316, max (|(Θ_disk w) 0|) (|(Θ_disk w) 1|) - 2 = w 2) ∧
      (∀ w ∈ cubeBox316, 3 / 8 ≤ max (|w 0|) (|w 1|) → Θ_disk w ∈ tubeCollarSet r_in r_out) ∧
      (∀ w ∈ cubeBox316, max (|w 0|) (|w 1|) ≤ 1 / 2 ↔ Θ_disk w ∈ tubeModelCore r_in' r_out') ∧
      (∀ w ∈ cubeBox316, max (|w 0|) (|w 1|) = 1 ↔
        Θ_disk w ∈ (plTorusBdry (1 / 2) ∪ plTorusBdry (1 / 4)) ∪ shellPieceAnn) ∧
      {u : R3 | u ∈ tubeModelCoreRelBdry r_in' r_out' ∧
        |max (|u 0|) (|u 1|) - 2| < 1 / 16 ∧ 0 < u 2} =
        (fun z : R3 => Θ_disk (BraidClosure.mkR3 (z 0 / 2) (z 1 / 2) (z 2))) '' cylStrip116 :=
by
  intro r_in' r_out'
  have hr_in_lo : 1 / 4 < r_in := hr_in.1
  have hr_in_hi : r_in < 9 / 32 := hr_in.2
  have hr_out_lo : 15 / 32 < r_out := hr_out.1
  have hr_out_hi : r_out < 1 / 2 := hr_out.2
  have hr_in'_lo : 1 / 4 < r_in' := by dsimp [r_in']; linarith
  have hr_in'_hi : r_in' < r_in := by dsimp [r_in']; linarith
  have hr_out'_lo : r_out < r_out' := by dsimp [r_out']; linarith
  have hr_out'_hi : r_out' < 1 / 2 := by dsimp [r_out']; linarith

  
  
  
  have hR3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hInner_mkR3 : ∀ (a b c : ℝ) (w : R3),
      inner ℝ (BraidClosure.mkR3 a b c) w = a * w 0 + b * w 1 + c * w 2 := by
    intro a b c w
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [BraidClosure.mkR3, WithLp.ofLp_toLp, Fin.val_zero, Fin.val_one, Fin.val_two,
      ↓reduceIte, Nat.succ_ne_self, OfNat.ofNat_ne_zero, RCLike.inner_apply, conj_trivial]
    ring

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hGPA_const : ∀ c : ℝ, IsGlobalPA (fun _ : R3 => c) := by
    intro c
    have hEq : (fun _ : R3 => c) = (fun x : R3 => inner ℝ (0 : R3) x + c) := by
      funext x
      rw [inner_zero_left, zero_add]
    rw [hEq]
    exact hGPA_aff 0 c

  have hGPA_coord0 : IsGlobalPA (fun x : R3 => x 0) := by
    have hEq : (fun x : R3 => x 0) =
        (fun x : R3 => inner ℝ (BraidClosure.mkR3 1 0 0) x + 0) := by
      funext x
      rw [hInner_mkR3]
      ring
    rw [hEq]
    exact hGPA_aff (BraidClosure.mkR3 1 0 0) 0

  have hGPA_coord1 : IsGlobalPA (fun x : R3 => x 1) := by
    have hEq : (fun x : R3 => x 1) =
        (fun x : R3 => inner ℝ (BraidClosure.mkR3 0 1 0) x + 0) := by
      funext x
      rw [hInner_mkR3]
      ring
    rw [hEq]
    exact hGPA_aff (BraidClosure.mkR3 0 1 0) 0

  have hGPA_coord2 : IsGlobalPA (fun x : R3 => x 2) := by
    have hEq : (fun x : R3 => x 2) =
        (fun x : R3 => inner ℝ (BraidClosure.mkR3 0 0 1) x + 0) := by
      funext x
      rw [hInner_mkR3]
      ring
    rw [hEq]
    exact hGPA_aff (BraidClosure.mkR3 0 0 1) 0

  
  
  
  let H₀ : PolyCell3 :=
    [(BraidClosure.mkR3 1 0 0, 1), (BraidClosure.mkR3 (-1) 0 0, 1),
     (BraidClosure.mkR3 0 1 0, 1), (BraidClosure.mkR3 0 (-1) 0, 1),
     (BraidClosure.mkR3 0 0 1, 3 / 16), (BraidClosure.mkR3 0 0 (-1), 3 / 16)]

  have hMem_H₀ : ∀ w : R3, w ∈ polyCellSet H₀ ↔
      (w 0 ≤ 1 ∧ -w 0 ≤ 1 ∧ w 1 ≤ 1 ∧ -w 1 ≤ 1 ∧ w 2 ≤ 3 / 16 ∧ -w 2 ≤ 3 / 16) := by
    intro w
    simp only [H₀, polyCellSet, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, hInner_mkR3]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

  have hEq_H₀ : ∀ w : R3, w ∈ polyCellSet H₀ ↔ w ∈ cubeBox316 := by
    intro w
    rw [hMem_H₀]
    dsimp only [cubeBox316]
    rw [Set.mem_setOf_eq, max_le_iff, abs_le, abs_le, abs_le]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨⟨⟨by linarith, h1⟩, ⟨by linarith, h3⟩⟩, ⟨by linarith, h5⟩⟩
    · rintro ⟨⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩, ⟨h2a, h2b⟩⟩
      exact ⟨h0b, by linarith, h1b, by linarith, h2b, by linarith⟩

  have hPart_box : IsPolyCellPartition cubeBox316 [H₀] := by
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      have rfl_H : H = H₀ := by simpa using hH
      rw [rfl_H]
      let U₀ : Set R3 := {w : R3 | |w 0| < 1 ∧ |w 1| < 1 ∧ |w 2| < 3 / 16}
      have hOpen_U₀ : IsOpen U₀ :=
        (isOpen_lt (hCont_coord 0).abs continuous_const).inter
          ((isOpen_lt (hCont_coord 1).abs continuous_const).inter
            (isOpen_lt (hCont_coord 2).abs continuous_const))
      have hSub_U₀ : U₀ ⊆ polyCellSet H₀ := by
        intro w hw
        rw [hEq_H₀]
        exact ⟨max_le (le_of_lt hw.1) (le_of_lt hw.2.1), le_of_lt hw.2.2⟩
      have hZero_U₀ : (0 : R3) ∈ U₀ := by
        change |(0 : R3) 0| < 1 ∧ |(0 : R3) 1| < 1 ∧ |(0 : R3) 2| < 3 / 16
        change |(0 : ℝ)| < 1 ∧ |(0 : ℝ)| < 1 ∧ |(0 : ℝ)| < 3 / 16
        norm_num
      exact ⟨0, interior_maximal hSub_U₀ hOpen_U₀ hZero_U₀⟩
    · intro i j hij
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      exfalso
      exact hij (Fin.ext (by omega))
    · ext w
      simp [hEq_H₀]

  have hDiskChar : ∀ u : R3, u ∈ shellPieceDiskWide316 ↔
      |max (|u 0|) (|u 1|) - 2| ≤ 3 / 16 ∧ 1 / 4 ≤ u 2 ∧ u 2 ≤ 1 / 2 ∧
      (u 0 ≤ 0 ∨ 1 / 4 ≤ |u 1|) := by
    intro u
    constructor
    · rintro ⟨⟨⟨hd_lo, hd_hi⟩, hTube⟩, hRad, hu2_nn⟩
      have hd_def : max (|max (|u 0|) (|u 1|) - 2|) (|u 2|) = plTorusDist u := rfl
      rw [← hd_def] at hd_lo hd_hi
      have hu2_abs_ge : 1 / 4 ≤ |u 2| := by
        rcases le_max_iff.mp hd_lo with h1 | h2
        · linarith
        · exact h2
      rw [abs_of_nonneg hu2_nn] at hu2_abs_ge
      have hu2_le : u 2 ≤ 1 / 2 := by
        have h := le_trans (le_max_right _ _) hd_hi
        rwa [abs_of_nonneg hu2_nn] at h
      exact ⟨hRad, hu2_abs_ge, hu2_le, hTube⟩
    · rintro ⟨hRad, hu2_lo, hu2_hi, hTube⟩
      have hu2_nn : 0 ≤ u 2 := by linarith
      have hd_eq : plTorusDist u = u 2 := by
        dsimp only [plTorusDist]
        rw [abs_of_nonneg hu2_nn]
        exact max_eq_right (by linarith)
      exact ⟨⟨⟨by rw [hd_eq]; exact hu2_lo, by rw [hd_eq]; exact hu2_hi⟩, hTube⟩, hRad, hu2_nn⟩

  have hDist_disk : ∀ u ∈ shellPieceDiskWide316, plTorusDist u = u 2 := by
    intro u hu
    obtain ⟨hRad, hu2_lo, _, _⟩ := (hDiskChar u).mp hu
    dsimp only [plTorusDist]
    rw [abs_of_nonneg (by linarith : 0 ≤ u 2)]
    exact max_eq_right (by linarith)

  have hColChar : ∀ u ∈ shellPieceDiskWide316,
      (u 2 ≤ r_in ∨ r_out ≤ u 2 ∨ (0 ≤ u 0 ∧ |u 1| ≤ 5 / 16)) →
      u ∈ tubeCollarSet r_in r_out := by
    intro u hu hCond
    have hd : plTorusDist u = u 2 := hDist_disk u hu
    by_cases hout : r_out ≤ u 2
    · exact Or.inl (Or.inl ⟨hu.1, by rw [hd]; exact hout⟩)
    · by_cases hin : u 2 ≤ r_in
      · exact Or.inl (Or.inr ⟨hu.1, by rw [hd]; exact hin⟩)
      · rcases hCond with hc1 | hc2 | ⟨hu0, hu1⟩
        · exact absurd hc1 hin
        · exact absurd hc2 hout
        · exact Or.inr ⟨⟨hu.1.1, hu0, hu1⟩, hu.1,
            by rw [hd]; linarith, by rw [hd]; linarith⟩

  have hCoreChar : ∀ u ∈ shellPieceDiskWide316,
      u ∈ tubeModelCore r_in' r_out' ↔
        r_in' ≤ u 2 ∧ u 2 ≤ r_out' ∧ (u 0 ≤ 0 ∨ 9 / 32 ≤ |u 1|) := by
    intro u hu
    dsimp only [tubeModelCore]
    rw [Set.mem_setOf_eq, hDist_disk u hu]

  have hRimChar : ∀ u ∈ shellPieceDiskWide316,
      u ∈ (plTorusBdry (1 / 2) ∪ plTorusBdry (1 / 4)) ∪ shellPieceAnn ↔
        (u 2 = 1 / 2 ∨ u 2 = 1 / 4 ∨ (0 ≤ u 0 ∧ |u 1| ≤ 1 / 4)) := by
    intro u hu
    have hd : plTorusDist u = u 2 := hDist_disk u hu
    have hsh : u ∈ plTorusShell (1 / 4) (1 / 2) := hu.1.1
    dsimp only [plTorusBdry, shellPieceAnn]
    simp only [Set.mem_union, Set.mem_setOf_eq, hd]
    constructor
    · rintro ((h1 | h2) | ⟨_, h3, h4⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨h3, h4⟩)
    · rintro (h1 | h2 | ⟨h3, h4⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨hsh, h3, h4⟩

  have hStripChar :
      {u : R3 | u ∈ tubeModelCoreRelBdry r_in' r_out' ∧
        |max (|u 0|) (|u 1|) - 2| < 1 / 16 ∧ 0 < u 2} =
      {u : R3 | u ∈ shellPieceDiskWide316 ∧
        |max (|u 0|) (|u 1|) - 2| < 1 / 16 ∧
        u ∈ tubeModelCore r_in' r_out' ∧
        (u 2 = r_in' ∨ u 2 = r_out' ∨ (0 < u 0 ∧ |u 1| = 9 / 32))} := by
    ext u
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨hu_core, hrel⟩, hrad, hu2_pos⟩
      rcases hu_core with ⟨hd_lo, hd_hi, h_or⟩
      have hd_eq : plTorusDist u = u 2 := by
        dsimp only [plTorusDist] at hd_lo ⊢
        rw [abs_of_pos hu2_pos] at hd_lo ⊢
        have hu2_ge : r_in' ≤ u 2 := by
          rcases le_max_iff.mp hd_lo with h1 | h2
          · linarith
          · exact h2
        exact max_eq_right (by linarith)
      have hu2_lo : 1 / 4 ≤ u 2 := by linarith
      have hu2_hi : u 2 ≤ 1 / 2 := by linarith
      have hTube : u 0 ≤ 0 ∨ 1 / 4 ≤ |u 1| := by
        rcases h_or with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (by linarith)
      have hu_disk : u ∈ shellPieceDiskWide316 :=
        (hDiskChar u).mpr ⟨by linarith, hu2_lo, hu2_hi, hTube⟩
      rw [hd_eq] at hrel
      exact ⟨hu_disk, hrad, ⟨hd_lo, hd_hi, h_or⟩, hrel⟩
    · rintro ⟨hu_disk, hrad, hu_core, hrel⟩
      obtain ⟨_, hu2_lo, _, _⟩ := (hDiskChar u).mp hu_disk
      have hd_eq : plTorusDist u = u 2 := hDist_disk u hu_disk
      exact ⟨⟨hu_core, by rwa [hd_eq]⟩, hrad, by linarith⟩

  
  
  
  let seg01 : ℝ → ℝ → ℝ → ℝ := fun s a b =>
    max (0 : ℝ) (min 1 ((1 / (b - a)) * (s - a)))

  have hGPA_seg01 : ∀ (a b : ℝ) {f : R3 → ℝ}, IsGlobalPA f →
      IsGlobalPA (fun x => seg01 (f x) a b) := by
    intro a b f hf
    have h1 : IsGlobalPA (fun x => f x - a) :=
      (hGPA_ops f (fun _ => a) hf (hGPA_const a)).2.1
    have h2 : IsGlobalPA (fun x => (1 / (b - a)) * (f x - a)) :=
      hGPA_smul (1 / (b - a)) _ h1
    have h3 : IsGlobalPA (fun x => min 1 ((1 / (b - a)) * (f x - a))) :=
      (hGPA_ops (fun _ => 1) _ (hGPA_const 1) h2).2.2.2
    exact (hGPA_ops (fun _ => 0) _ (hGPA_const 0) h3).2.2.1

  have hSeg01_cont : ∀ a b : ℝ, Continuous (fun s => seg01 s a b) := by
    intro a b
    exact continuous_const.max
      (continuous_const.min (continuous_const.mul (continuous_id.sub continuous_const)))

  have hSeg01_bounds : ∀ s a b : ℝ, 0 ≤ seg01 s a b ∧ seg01 s a b ≤ 1 := by
    intro s a b
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

  have hSeg01_le : ∀ {s a b : ℝ}, a < b → s ≤ a → seg01 s a b = 0 := by
    intro s a b hab hs
    dsimp only [seg01]
    have hinv : 0 ≤ 1 / (b - a) := le_of_lt (one_div_pos.mpr (sub_pos.mpr hab))
    have hprod : (1 / (b - a)) * (s - a) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hinv (sub_nonpos.mpr hs)
    rw [min_eq_right (by linarith), max_eq_left hprod]

  have hSeg01_ge : ∀ {s a b : ℝ}, a < b → b ≤ s → seg01 s a b = 1 := by
    intro s a b hab hs
    dsimp only [seg01]
    have hpos : 0 < b - a := sub_pos.mpr hab
    have hinv : 0 ≤ 1 / (b - a) := le_of_lt (one_div_pos.mpr hpos)
    have hprod : 1 ≤ (1 / (b - a)) * (s - a) := by
      calc (1 : ℝ) = (1 / (b - a)) * (b - a) := (one_div_mul_cancel (ne_of_gt hpos)).symm
        _ ≤ (1 / (b - a)) * (s - a) := mul_le_mul_of_nonneg_left (by linarith) hinv
    rw [min_eq_left hprod, max_eq_right (by norm_num)]

  have hSeg01_mem : ∀ {s a b : ℝ}, a < b → a ≤ s → s ≤ b →
      seg01 s a b = (1 / (b - a)) * (s - a) := by
    intro s a b hab ha hb
    dsimp only [seg01]
    have hpos : 0 < b - a := sub_pos.mpr hab
    have hinv : 0 ≤ 1 / (b - a) := le_of_lt (one_div_pos.mpr hpos)
    have h0 : 0 ≤ (1 / (b - a)) * (s - a) := mul_nonneg hinv (sub_nonneg.mpr ha)
    have h1 : (1 / (b - a)) * (s - a) ≤ 1 := by
      calc (1 / (b - a)) * (s - a)
          ≤ (1 / (b - a)) * (b - a) := mul_le_mul_of_nonneg_left (by linarith) hinv
        _ = 1 := one_div_mul_cancel (ne_of_gt hpos)
    rw [min_eq_right h1, max_eq_right h0]

  have hSeg01_mono : ∀ {a b : ℝ}, a < b → Monotone (fun s => seg01 s a b) := by
    intro a b hab x y hxy
    dsimp only [seg01]
    have hinv : 0 ≤ 1 / (b - a) := le_of_lt (one_div_pos.mpr (sub_pos.mpr hab))
    exact max_le_max_left 0
      (min_le_min_left 1 (mul_le_mul_of_nonneg_left (by linarith) hinv))

  have hSeg01_lt : ∀ {x y a b : ℝ}, a < b → a ≤ x → x < b → x < y →
      seg01 x a b < seg01 y a b := by
    intro x y a b hab ha hxb hxy
    rw [hSeg01_mem hab ha (le_of_lt hxb)]
    dsimp only [seg01]
    have hpos : 0 < b - a := sub_pos.mpr hab
    have hinv : 0 < 1 / (b - a) := one_div_pos.mpr hpos
    have hlt1 : (1 / (b - a)) * (x - a) < 1 := by
      calc (1 / (b - a)) * (x - a)
          < (1 / (b - a)) * (b - a) := mul_lt_mul_of_pos_left (by linarith) hinv
        _ = 1 := one_div_mul_cancel (ne_of_gt hpos)
    have hlt2 : (1 / (b - a)) * (x - a) < (1 / (b - a)) * (y - a) :=
      mul_lt_mul_of_pos_left (by linarith) hinv
    exact lt_of_lt_of_le (lt_min hlt1 hlt2) (le_max_right _ _)

  have hSeg01_strictMonoOn : ∀ {a b : ℝ}, a < b →
      StrictMonoOn (fun s => seg01 s a b) (Set.Icc a b) := by
    intro a b hab x hx y hy hxy
    exact hSeg01_lt hab hx.1 (lt_of_lt_of_le hxy hy.2) hxy

  let fwdMin : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun α β a₀ b₀ a₁ b₁ =>
    min ((1 - β) * a₀ + (β - α) * a₁ + α * b₁)
        ((1 - α) * a₀ + (α - β) * b₀ + β * b₁)

  have hGPA_fwdMin : ∀ (a₀ b₀ a₁ b₁ : ℝ) {fα fβ : R3 → ℝ},
      IsGlobalPA fα → IsGlobalPA fβ →
      IsGlobalPA (fun x => fwdMin (fα x) (fβ x) a₀ b₀ a₁ b₁) := by
    intro a₀ b₀ a₁ b₁ fα fβ hα hβ
    have hL₁_eq : (fun x => (1 - fβ x) * a₀ + (fβ x - fα x) * a₁ + fα x * b₁) =
        (fun x => (a₀ + (a₁ - a₀) * fβ x) + (b₁ - a₁) * fα x) := by
      funext x; ring
    have hL₂_eq : (fun x => (1 - fα x) * a₀ + (fα x - fβ x) * b₀ + fβ x * b₁) =
        (fun x => (a₀ + (b₀ - a₀) * fα x) + (b₁ - b₀) * fβ x) := by
      funext x; ring
    have hL₁ : IsGlobalPA (fun x => (1 - fβ x) * a₀ + (fβ x - fα x) * a₁ + fα x * b₁) := by
      rw [hL₁_eq]
      exact (hGPA_ops _ _
        ((hGPA_ops _ _ (hGPA_const a₀) (hGPA_smul (a₁ - a₀) fβ hβ)).1)
        (hGPA_smul (b₁ - a₁) fα hα)).1
    have hL₂ : IsGlobalPA (fun x => (1 - fα x) * a₀ + (fα x - fβ x) * b₀ + fβ x * b₁) := by
      rw [hL₂_eq]
      exact (hGPA_ops _ _
        ((hGPA_ops _ _ (hGPA_const a₀) (hGPA_smul (b₀ - a₀) fα hα)).1)
        (hGPA_smul (b₁ - b₀) fβ hβ)).1
    exact (hGPA_ops _ _ hL₁ hL₂).2.2.2

  have hFwdMin_le : ∀ {α β a₀ b₀ a₁ b₁ : ℝ},
      b₀ - a₀ ≤ b₁ - a₁ → α ≤ β →
      fwdMin α β a₀ b₀ a₁ b₁ = (1 - β) * a₀ + (β - α) * a₁ + α * b₁ := by
    intro α β a₀ b₀ a₁ b₁ hgap hαβ
    dsimp only [fwdMin]
    apply min_eq_left
    have hdiff : ((1 - β) * a₀ + (β - α) * a₁ + α * b₁) -
        ((1 - α) * a₀ + (α - β) * b₀ + β * b₁) =
        (β - α) * ((b₀ - a₀) - (b₁ - a₁)) := by ring
    have hnp : (β - α) * ((b₀ - a₀) - (b₁ - a₁)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith

  have hFwdMin_ge : ∀ {α β a₀ b₀ a₁ b₁ : ℝ},
      b₀ - a₀ ≤ b₁ - a₁ → β ≤ α →
      fwdMin α β a₀ b₀ a₁ b₁ = (1 - α) * a₀ + (α - β) * b₀ + β * b₁ := by
    intro α β a₀ b₀ a₁ b₁ hgap hβα
    dsimp only [fwdMin]
    apply min_eq_right
    have hdiff : ((1 - β) * a₀ + (β - α) * a₁ + α * b₁) -
        ((1 - α) * a₀ + (α - β) * b₀ + β * b₁) =
        (β - α) * ((b₀ - a₀) - (b₁ - a₁)) := by ring
    have hnn : 0 ≤ (β - α) * ((b₀ - a₀) - (b₁ - a₁)) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    linarith

  have hFwdMin_zero : ∀ {β a₀ b₀ a₁ b₁ : ℝ},
      b₀ - a₀ ≤ b₁ - a₁ → 0 ≤ β →
      fwdMin 0 β a₀ b₀ a₁ b₁ = (1 - β) * a₀ + β * a₁ := by
    intro β a₀ b₀ a₁ b₁ hgap hβ0
    rw [hFwdMin_le hgap hβ0]
    ring

  have hFwdMin_one : ∀ {β a₀ b₀ a₁ b₁ : ℝ},
      b₀ - a₀ ≤ b₁ - a₁ → β ≤ 1 →
      fwdMin 1 β a₀ b₀ a₁ b₁ = (1 - β) * b₀ + β * b₁ := by
    intro β a₀ b₀ a₁ b₁ hgap hβ1
    rw [hFwdMin_ge hgap hβ1]
    ring

  have hFwdMin_strictMonoOn : ∀ {β a₀ b₀ a₁ b₁ : ℝ},
      a₀ < b₀ → a₁ < b₁ → b₀ - a₀ ≤ b₁ - a₁ → 0 ≤ β → β ≤ 1 →
      StrictMonoOn (fun α => fwdMin α β a₀ b₀ a₁ b₁) (Set.Icc 0 1) := by
    intro β a₀ b₀ a₁ b₁ ha hb hgap hβ0 hβ1 x hx y hy hxy
    dsimp only
    rcases le_total y β with hyβ | hβy
    · rw [hFwdMin_le hgap (le_trans (le_of_lt hxy) hyβ), hFwdMin_le hgap hyβ]
      have hpos : 0 < (y - x) * (b₁ - a₁) := mul_pos (by linarith) (by linarith)
      linarith
    · rcases le_total β x with hβx | hxβ
      · rw [hFwdMin_ge hgap hβx, hFwdMin_ge hgap (le_trans hβx (le_of_lt hxy))]
        have hpos : 0 < (y - x) * (b₀ - a₀) := mul_pos (by linarith) (by linarith)
        linarith
      · rw [hFwdMin_le hgap hxβ, hFwdMin_ge hgap hβy]
        have h1 : 0 ≤ (β - x) * (b₁ - a₁) := mul_nonneg (by linarith) (by linarith)
        have h2 : 0 ≤ (y - β) * (b₀ - a₀) := mul_nonneg (by linarith) (by linarith)
        have h3 : 0 < (β - x) * (b₁ - a₁) + (y - β) * (b₀ - a₀) := by
          rcases lt_or_eq_of_le hxβ with hlt | heq
          · have hp : 0 < (β - x) * (b₁ - a₁) := mul_pos (by linarith) (by linarith)
            linarith
          · have hp : 0 < (y - β) * (b₀ - a₀) := mul_pos (by linarith) (by linarith)
            linarith
        have hId : ((1 - y) * a₀ + (y - β) * b₀ + β * b₁) -
            ((1 - β) * a₀ + (β - x) * a₁ + x * b₁) =
            (β - x) * (b₁ - a₁) + (y - β) * (b₀ - a₀) := by ring
        linarith

  have hStrictMonoOn_union : ∀ {f : ℝ → ℝ} {a b c : ℝ},
      StrictMonoOn f (Set.Icc a b) → StrictMonoOn f (Set.Icc b c) →
      StrictMonoOn f (Set.Icc a c) := by
    intro f a b c h₁ h₂ x hx y hy hxy
    rcases le_total y b with hyb | hby
    · exact h₁ ⟨hx.1, le_trans (le_of_lt hxy) hyb⟩ ⟨le_trans hx.1 (le_of_lt hxy), hyb⟩ hxy
    · rcases le_total b x with hbx | hxb
      · exact h₂ ⟨hbx, le_trans (le_of_lt hxy) hy.2⟩ ⟨le_trans hbx (le_of_lt hxy), hy.2⟩ hxy
      · rcases lt_or_eq_of_le hxb with hlt1 | rfl
        · rcases lt_or_eq_of_le hby with hlt2 | rfl
          · exact lt_trans
              (h₁ ⟨hx.1, hxb⟩ ⟨le_trans hx.1 hxb, le_rfl⟩ hlt1)
              (h₂ ⟨le_rfl, le_trans hby hy.2⟩ ⟨hby, hy.2⟩ hlt2)
          · exact h₁ ⟨hx.1, hxb⟩ ⟨le_trans hx.1 hxb, le_rfl⟩ hxy
        · exact h₂ ⟨le_rfl, le_trans hby hy.2⟩ ⟨hby, hy.2⟩ hxy

  
  
  
  let y_lo : ℝ := 1 / 4 + (3 / 4) * (r_in - 1 / 4)
  let y_hi : ℝ := 1 / 2 - (3 / 4) * (1 / 2 - r_out)
  let c_v0 : ℝ := y_lo - 1 / 4
  let c_v1 : ℝ := y_hi - y_lo
  let c_v2 : ℝ := 1 / 2 - y_hi
  let g₂ : ℝ → ℝ := fun s =>
    1 / 4 + c_v0 * seg01 s (-1) (-1 / 4) +
      c_v1 * seg01 s (-1 / 4) (1 / 4) +
      c_v2 * seg01 s (1 / 4) 1

  have hc_v0 : 0 < c_v0 := by dsimp [c_v0, y_lo]; linarith
  have hc_v1 : 0 < c_v1 := by dsimp [c_v1, y_lo, y_hi]; linarith
  have hc_v2 : 0 < c_v2 := by dsimp [c_v2, y_hi]; linarith

  have hGPA₂ : IsGlobalPA (fun w : R3 => g₂ (w 1)) := by
    have hs1 := hGPA_smul c_v0 _ (hGPA_seg01 (-1) (-1 / 4) hGPA_coord1)
    have hs2 := hGPA_smul c_v1 _ (hGPA_seg01 (-1 / 4) (1 / 4) hGPA_coord1)
    have hs3 := hGPA_smul c_v2 _ (hGPA_seg01 (1 / 4) 1 hGPA_coord1)
    have ha1 := (hGPA_ops _ _ (hGPA_const (1 / 4)) hs1).1
    have ha2 := (hGPA_ops _ _ ha1 hs2).1
    exact (hGPA_ops _ _ ha2 hs3).1

  have hCont_g₂ : Continuous g₂ := by
    dsimp only [g₂]
    exact ((continuous_const.add (continuous_const.mul (hSeg01_cont (-1) (-1 / 4)))).add
      (continuous_const.mul (hSeg01_cont (-1 / 4) (1 / 4)))).add
      (continuous_const.mul (hSeg01_cont (1 / 4) 1))

  have hg₂_m1 : g₂ (-1) = 1 / 4 := by
    dsimp only [g₂]
    rw [hSeg01_le (by norm_num) (by norm_num),
        hSeg01_le (by norm_num) (by norm_num),
        hSeg01_le (by norm_num) (by norm_num)]
    ring

  have hg₂_m12 : g₂ (-1 / 2) = r_in' := by
    dsimp only [g₂, c_v0, y_lo, r_in']
    rw [hSeg01_mem (by norm_num) (by norm_num) (by norm_num),
        hSeg01_le (by norm_num) (by norm_num),
        hSeg01_le (by norm_num) (by norm_num)]
    ring

  have hg₂_m38 : g₂ (-3 / 8) < r_in := by
    have hEq : g₂ (-3 / 8) = 1 / 4 + (5 / 8) * (r_in - 1 / 4) := by
      dsimp only [g₂, c_v0, y_lo]
      rw [hSeg01_mem (by norm_num) (by norm_num) (by norm_num),
          hSeg01_le (by norm_num) (by norm_num),
          hSeg01_le (by norm_num) (by norm_num)]
      ring
    linarith

  have hg₂_p38 : r_out < g₂ (3 / 8) := by
    have hEq : g₂ (3 / 8) = 1 / 2 - (5 / 8) * (1 / 2 - r_out) := by
      dsimp only [g₂, c_v0, c_v1, c_v2, y_lo, y_hi]
      rw [hSeg01_ge (by norm_num) (by norm_num),
          hSeg01_ge (by norm_num) (by norm_num),
          hSeg01_mem (by norm_num) (by norm_num) (by norm_num)]
      ring
    linarith

  have hg₂_p12 : g₂ (1 / 2) = r_out' := by
    dsimp only [g₂, c_v0, c_v1, c_v2, y_lo, y_hi, r_out']
    rw [hSeg01_ge (by norm_num) (by norm_num),
        hSeg01_ge (by norm_num) (by norm_num),
        hSeg01_mem (by norm_num) (by norm_num) (by norm_num)]
    ring

  have hg₂_p1 : g₂ 1 = 1 / 2 := by
    dsimp only [g₂, c_v0, c_v1, c_v2, y_lo, y_hi]
    rw [hSeg01_ge (by norm_num) (by norm_num),
        hSeg01_ge (by norm_num) (by norm_num),
        hSeg01_ge (by norm_num) (by norm_num)]
    ring

  have hSM₂ : StrictMonoOn g₂ (Set.Icc (-1 : ℝ) 1) := by
    intro x hx y hy hxy
    dsimp only [g₂]
    have hm0 : c_v0 * seg01 x (-1) (-1 / 4) ≤ c_v0 * seg01 y (-1) (-1 / 4) :=
      mul_le_mul_of_nonneg_left (hSeg01_mono (by norm_num) (le_of_lt hxy)) (le_of_lt hc_v0)
    have hm1 : c_v1 * seg01 x (-1 / 4) (1 / 4) ≤ c_v1 * seg01 y (-1 / 4) (1 / 4) :=
      mul_le_mul_of_nonneg_left (hSeg01_mono (by norm_num) (le_of_lt hxy)) (le_of_lt hc_v1)
    have hm2 : c_v2 * seg01 x (1 / 4) 1 ≤ c_v2 * seg01 y (1 / 4) 1 :=
      mul_le_mul_of_nonneg_left (hSeg01_mono (by norm_num) (le_of_lt hxy)) (le_of_lt hc_v2)
    by_cases h1 : x < -1 / 4
    · have hs0 : c_v0 * seg01 x (-1) (-1 / 4) < c_v0 * seg01 y (-1) (-1 / 4) :=
        mul_lt_mul_of_pos_left (hSeg01_lt (by norm_num) hx.1 h1 hxy) hc_v0
      linarith
    · by_cases h2 : x < 1 / 4
      · have hs1 : c_v1 * seg01 x (-1 / 4) (1 / 4) < c_v1 * seg01 y (-1 / 4) (1 / 4) :=
          mul_lt_mul_of_pos_left (hSeg01_lt (by norm_num) (not_lt.mp h1) h2 hxy) hc_v1
        linarith
      · have hx_lt1 : x < 1 := lt_of_lt_of_le hxy hy.2
        have hs2 : c_v2 * seg01 x (1 / 4) 1 < c_v2 * seg01 y (1 / 4) 1 :=
          mul_lt_mul_of_pos_left (hSeg01_lt (by norm_num) (not_lt.mp h2) hx_lt1 hxy) hc_v2
        linarith

  have hInj₂ : Set.InjOn g₂ (Set.Icc (-1 : ℝ) 1) := hSM₂.injOn

  have hImg₂ : g₂ '' Set.Icc (-1 : ℝ) 1 = Set.Icc (1 / 4 : ℝ) (1 / 2) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨hg₂_m1 ▸ hSM₂.monotoneOn ⟨le_rfl, by norm_num⟩ hs hs.1,
             hg₂_p1 ▸ hSM₂.monotoneOn hs ⟨by norm_num, le_rfl⟩ hs.2⟩
    · rw [← hg₂_m1, ← hg₂_p1]
      exact intermediate_value_Icc (by norm_num) hCont_g₂.continuousOn

  have hThr₂ : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      (s ≤ -3 / 8 → g₂ s ≤ r_in) ∧
      (3 / 8 ≤ s → r_out ≤ g₂ s) ∧
      (|s| ≤ 1 / 2 ↔ r_in' ≤ g₂ s ∧ g₂ s ≤ r_out') ∧
      (|s| = 1 / 2 ↔ (g₂ s = r_in' ∨ g₂ s = r_out')) ∧
      (|s| = 1 ↔ (g₂ s = 1 / 2 ∨ g₂ s = 1 / 4)) := by
    intro s hs
    have hm1_mem : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hm12_mem : (-1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hm38_mem : (-3 / 8 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hp38_mem : (3 / 8 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hp12_mem : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hp1_mem : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hle
      exact le_of_lt (lt_of_le_of_lt (hSM₂.monotoneOn hs hm38_mem hle) hg₂_m38)
    · intro hge
      exact le_of_lt (lt_of_lt_of_le hg₂_p38 (hSM₂.monotoneOn hp38_mem hs hge))
    · rw [abs_le, ← hg₂_m12, ← hg₂_p12,
          hSM₂.le_iff_le hm12_mem hs, hSM₂.le_iff_le hs hp12_mem]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    · have hAbsHalf : |s| = 1 / 2 ↔ (s = -1 / 2 ∨ s = 1 / 2) := by
        constructor
        · intro h
          rcases le_total 0 s with h0 | h0
          · rw [abs_of_nonneg h0] at h; exact Or.inr h
          · rw [abs_of_nonpos h0] at h; exact Or.inl (by linarith)
        · rintro (rfl | rfl) <;> norm_num
      rw [hAbsHalf, ← hg₂_m12, ← hg₂_p12,
          hSM₂.eq_iff_eq hs hm12_mem, hSM₂.eq_iff_eq hs hp12_mem]
    · have hAbsOne : |s| = 1 ↔ (s = 1 ∨ s = -1) := by
        constructor
        · intro h
          rcases le_total 0 s with h0 | h0
          · rw [abs_of_nonneg h0] at h; exact Or.inl h
          · rw [abs_of_nonpos h0] at h; exact Or.inr (by linarith)
        · rintro (rfl | rfl) <;> norm_num
      rw [hAbsOne, ← hg₂_p1, ← hg₂_m1,
          hSM₂.eq_iff_eq hs hp1_mem, hSM₂.eq_iff_eq hs hm1_mem]

  
  
  
  let R₀ : ℝ := 29 / 16
  let R₁ : ℝ := 35 / 16
  let Y₃₇ : ℝ := 37 / 128

  let g₀ : ℝ × ℝ → ℝ := fun p =>
    let t := p.1
    let m := p.2
    let R := 2 + m
    let β := (8 / 3 : ℝ) * m + 1 / 2
    R - (fwdMin (seg01 t (-1 / 4) (-1 / 8)) β (-R₀) R₀ (-R₁) R₁ + R) +
        (fwdMin (seg01 t (1 / 8) (1 / 4)) β (-R₀) R₀ (-R₁) R₁ + R)

  let g₁ : ℝ × ℝ → ℝ := fun p =>
    let t := p.1
    let m := p.2
    let R := 2 + m
    let β := (8 / 3 : ℝ) * m + 1 / 2
    (1 / 4 : ℝ) + (5 / 128 : ℝ) * seg01 t (-1) (-3 / 8) +
      (fwdMin (seg01 t (-3 / 8) (-1 / 4)) β Y₃₇ R₀ Y₃₇ R₁ - Y₃₇) -
      (fwdMin (seg01 t (-1 / 8) (1 / 8)) β (-R₀) R₀ (-R₁) R₁ + R) +
      (fwdMin (seg01 t (1 / 4) (3 / 8)) β (-R₀) (-Y₃₇) (-R₁) (-Y₃₇) + R) +
      (5 / 128 : ℝ) * seg01 t (3 / 8) 1

  have hGPA_R : IsGlobalPA (fun w : R3 => 2 + w 2) :=
    (hGPA_ops _ _ (hGPA_const 2) hGPA_coord2).1
  have hGPA_β : IsGlobalPA (fun w : R3 => (8 / 3 : ℝ) * w 2 + 1 / 2) :=
    (hGPA_ops _ _ (hGPA_smul (8 / 3) _ hGPA_coord2) (hGPA_const (1 / 2))).1

  have hGPA₀ : IsGlobalPA (fun w : R3 => g₀ (w 0, w 2)) := by
    have hf2 := hGPA_fwdMin (-R₀) R₀ (-R₁) R₁ (hGPA_seg01 (-1 / 4) (-1 / 8) hGPA_coord0) hGPA_β
    have hf4 := hGPA_fwdMin (-R₀) R₀ (-R₁) R₁ (hGPA_seg01 (1 / 8) (1 / 4) hGPA_coord0) hGPA_β
    have ht2 := (hGPA_ops _ _ hf2 hGPA_R).1
    have ht4 := (hGPA_ops _ _ hf4 hGPA_R).1
    exact (hGPA_ops _ _ ((hGPA_ops _ _ hGPA_R ht2).2.1) ht4).1

  have hGPA₁ : IsGlobalPA (fun w : R3 => g₁ (w 0, w 2)) := by
    have hs0 := hGPA_smul (5 / 128) _ (hGPA_seg01 (-1) (-3 / 8) hGPA_coord0)
    have hf1 := (hGPA_ops _ _
      (hGPA_fwdMin Y₃₇ R₀ Y₃₇ R₁ (hGPA_seg01 (-3 / 8) (-1 / 4) hGPA_coord0) hGPA_β)
      (hGPA_const Y₃₇)).2.1
    have hf3 := (hGPA_ops _ _
      (hGPA_fwdMin (-R₀) R₀ (-R₁) R₁ (hGPA_seg01 (-1 / 8) (1 / 8) hGPA_coord0) hGPA_β)
      hGPA_R).1
    have hf5 := (hGPA_ops _ _
      (hGPA_fwdMin (-R₀) (-Y₃₇) (-R₁) (-Y₃₇) (hGPA_seg01 (1 / 4) (3 / 8) hGPA_coord0) hGPA_β)
      hGPA_R).1
    have hs6 := hGPA_smul (5 / 128) _ (hGPA_seg01 (3 / 8) 1 hGPA_coord0)
    have ha1 := (hGPA_ops _ _ (hGPA_const (1 / 4)) hs0).1
    have ha2 := (hGPA_ops _ _ ha1 hf1).1
    have ha3 := (hGPA_ops _ _ ha2 hf3).2.1
    have ha4 := (hGPA_ops _ _ ha3 hf5).1
    exact (hGPA_ops _ _ ha4 hs6).1

  have hCurve : ∀ m ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16),
      (∀ t ∈ Set.Icc (-1 : ℝ) 1,
        max (|g₀ (t, m)|) (|g₁ (t, m)|) = 2 + m ∧
        (g₀ (t, m) ≤ 0 ∨ 1 / 4 ≤ |g₁ (t, m)|)) ∧
      Set.InjOn (fun t : ℝ => (g₀ (t, m), g₁ (t, m))) (Set.Icc (-1 : ℝ) 1) ∧
      (∀ x y : ℝ, max (|x|) (|y|) = 2 + m → (x ≤ 0 ∨ 1 / 4 ≤ |y|) →
        ∃ t ∈ Set.Icc (-1 : ℝ) 1, g₀ (t, m) = x ∧ g₁ (t, m) = y) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1,
        (3 / 8 ≤ |t| → 0 ≤ g₀ (t, m) ∧ |g₁ (t, m)| ≤ 5 / 16) ∧
        (|t| ≤ 1 / 2 ↔ (g₀ (t, m) ≤ 0 ∨ 9 / 32 ≤ |g₁ (t, m)|)) ∧
        (|t| = 1 / 2 ↔ (0 < g₀ (t, m) ∧ |g₁ (t, m)| = 9 / 32)) ∧
        (|t| = 1 ↔ (0 ≤ g₀ (t, m) ∧ |g₁ (t, m)| ≤ 1 / 4))) := by
    intro m hm
    let R : ℝ := 2 + m
    let β : ℝ := (8 / 3 : ℝ) * m + 1 / 2
    have hR_lo : 29 / 16 ≤ R := by dsimp [R]; linarith [hm.1]
    have hR_hi : R ≤ 35 / 16 := by dsimp [R]; linarith [hm.2]
    have hR_pos : 0 < R := by linarith
    have hβ0 : 0 ≤ β := by dsimp [β]; linarith [hm.1]
    have hβ1 : β ≤ 1 := by dsimp [β]; linarith [hm.2]

    have hComb_R : (1 - β) * R₀ + β * R₁ = R := by dsimp [β, R, R₀, R₁]; ring
    have hComb_mR : (1 - β) * (-R₀) + β * (-R₁) = -R := by dsimp [β, R, R₀, R₁]; ring
    have hComb_Y : (1 - β) * Y₃₇ + β * Y₃₇ = Y₃₇ := by ring
    have hComb_mY : (1 - β) * (-Y₃₇) + β * (-Y₃₇) = -Y₃₇ := by ring

    have hGap_sym : R₀ - (-R₀) ≤ R₁ - (-R₁) := by dsimp [R₀, R₁]; norm_num
    have hGap_up : R₀ - Y₃₇ ≤ R₁ - Y₃₇ := by dsimp [R₀, R₁, Y₃₇]; norm_num
    have hGap_dn : (-Y₃₇) - (-R₀) ≤ (-Y₃₇) - (-R₁) := by dsimp [R₀, R₁, Y₃₇]; norm_num

    have hFM_sym_0 : fwdMin 0 β (-R₀) R₀ (-R₁) R₁ = -R := by
      rw [hFwdMin_zero hGap_sym hβ0, hComb_mR]
    have hFM_sym_1 : fwdMin 1 β (-R₀) R₀ (-R₁) R₁ = R := by
      rw [hFwdMin_one hGap_sym hβ1, hComb_R]
    have hFM_up_0 : fwdMin 0 β Y₃₇ R₀ Y₃₇ R₁ = Y₃₇ := by
      rw [hFwdMin_zero hGap_up hβ0, hComb_Y]
    have hFM_up_1 : fwdMin 1 β Y₃₇ R₀ Y₃₇ R₁ = R := by
      rw [hFwdMin_one hGap_up hβ1, hComb_R]
    have hFM_dn_0 : fwdMin 0 β (-R₀) (-Y₃₇) (-R₁) (-Y₃₇) = -R := by
      rw [hFwdMin_zero hGap_dn hβ0, hComb_mR]
    have hFM_dn_1 : fwdMin 1 β (-R₀) (-Y₃₇) (-R₁) (-Y₃₇) = -Y₃₇ := by
      rw [hFwdMin_one hGap_dn hβ1, hComb_mY]

    have hCont_fwd : ∀ (c₀ c₁ a₀ b₀ a₁ b₁ : ℝ),
        Continuous (fun t : ℝ => fwdMin (seg01 t c₀ c₁) β a₀ b₀ a₁ b₁) := by
      intro c₀ c₁ a₀ b₀ a₁ b₁
      dsimp only [fwdMin]
      have hs := hSeg01_cont c₀ c₁
      exact ((continuous_const.add ((continuous_const.sub hs).mul continuous_const)).add
        (hs.mul continuous_const)).min
        (((continuous_const.sub hs).mul continuous_const).add
          ((hs.sub continuous_const).mul continuous_const) |>.add continuous_const)

    have hCont_g₀ : Continuous (fun t : ℝ => g₀ (t, m)) := by
      dsimp only [g₀]
      exact (continuous_const.sub ((hCont_fwd _ _ _ _ _ _).add continuous_const)).add
        ((hCont_fwd _ _ _ _ _ _).add continuous_const)

    have hCont_g₁ : Continuous (fun t : ℝ => g₁ (t, m)) := by
      dsimp only [g₁]
      exact (((((continuous_const.add (continuous_const.mul (hSeg01_cont _ _))).add
        ((hCont_fwd _ _ _ _ _ _).sub continuous_const)).sub
        ((hCont_fwd _ _ _ _ _ _).add continuous_const)).add
        ((hCont_fwd _ _ _ _ _ _).add continuous_const)).add
        (continuous_const.mul (hSeg01_cont _ _)))

    
    have hEU_g₀ : ∀ t ∈ Set.Icc (-1 : ℝ) (-1 / 4), g₀ (t, m) = R := by
      intro t ht
      change R - (fwdMin (seg01 t (-1 / 4) (-1 / 8)) β (-R₀) R₀ (-R₁) R₁ + R) +
          (fwdMin (seg01 t (1 / 8) (1 / 4)) β (-R₀) R₀ (-R₁) R₁ + R) = R
      rw [hSeg01_le (by norm_num) ht.2,
          hSeg01_le (by norm_num) (by linarith [ht.2]),
          hFM_sym_0]
      ring

    have hEU_leg0 : ∀ t ∈ Set.Icc (-1 : ℝ) (-3 / 8),
        g₁ (t, m) = (1 / 16 : ℝ) * t + 5 / 16 := by
      intro t ht
      change (1 / 4 : ℝ) + (5 / 128 : ℝ) * seg01 t (-1) (-3 / 8) +
          (fwdMin (seg01 t (-3 / 8) (-1 / 4)) β Y₃₇ R₀ Y₃₇ R₁ - Y₃₇) -
          (fwdMin (seg01 t (-1 / 8) (1 / 8)) β (-R₀) R₀ (-R₁) R₁ + R) +
          (fwdMin (seg01 t (1 / 4) (3 / 8)) β (-R₀) (-Y₃₇) (-R₁) (-Y₃₇) + R) +
          (5 / 128 : ℝ) * seg01 t (3 / 8) 1 = (1 / 16 : ℝ) * t + 5 / 16
      rw [hSeg01_mem (by norm_num) ht.1 ht.2,
          hSeg01_le (by norm_num) ht.2,
          hSeg01_le (by norm_num) (by linarith [ht.2]),
          hSeg01_le (by norm_num) (by linarith [ht.2]),
          hSeg01_le (by norm_num) (by linarith [ht.2]),
          hFM_up_0, hFM_sym_0, hFM_dn_0]
      ring

    have hEU_leg1 : ∀ t ∈ Set.Icc (-3 / 8 : ℝ) (-1 / 4),
        g₁ (t, m) = fwdMin (seg01 t (-3 / 8) (-1 / 4)) β Y₃₇ R₀ Y₃₇ R₁ := by
      intro t ht
      change (1 / 4 : ℝ) + (5 / 128 : ℝ) * seg01 t (-1) (-3 / 8) +
          (fwdMin (seg01 t (-3 / 8) (-1 / 4)) β Y₃₇ R₀ Y₃₇ R₁ - Y₃₇) -
          (fwdMin (seg01 t (-1 / 8) (1 / 8)) β (-R₀) R₀ (-R₁) R₁ + R) +
          (fwdMin (seg01 t (1 / 4) (3 / 8)) β (-R₀) (-Y₃₇) (-R₁) (-Y₃₇) + R) +
          (5 / 128 : ℝ) * seg01 t (3 / 8) 1 =
          fwdMin (seg01 t (-3 / 8) (-1 / 4)) β Y₃₇ R₀ Y₃₇ R₁
      rw [hSeg01_ge (by norm_num) ht.1,
          hSeg01_le (a := -1 / 8) (b := 1 / 8) (by norm_num) (by linarith [ht.2]),
          hSeg01_le (a := 1 / 4) (b := 3 / 8) (by norm_num) (by linarith [ht.2]),
          hSeg01_le (a := 3 / 8) (b := 1) (by norm_num) (by linarith [ht.2]),
          hFM_sym_0, hFM_dn_0]
      dsimp [Y₃₇]
      ring

    have hSM_EU : StrictMonoOn (fun t : ℝ => g₁ (t, m)) (Set.Icc (-1 : ℝ) (-1 / 4)) := by
      refine hStrictMonoOn_union (b := -3 / 8) ?_ ?_
      · intro x hx y hy hxy
        dsimp only
        rw [hEU_leg0 x hx, hEU_leg0 y hy]
        linarith
      · intro x hx y hy hxy
        dsimp only
        rw [hEU_leg1 x hx, hEU_leg1 y hy]
        exact hFwdMin_strictMonoOn (by dsimp [Y₃₇, R₀]; norm_num)
          (by dsimp [Y₃₇, R₁]; norm_num) hGap_up hβ0 hβ1
          (hSeg01_bounds x _ _) (hSeg01_bounds y _ _)
          (hSeg01_strictMonoOn (by norm_num) hx hy hxy)

    have hg₁_m1 : g₁ (-1, m) = 1 / 4 := by
      rw [hEU_leg0 (-1) ⟨by norm_num, by norm_num⟩]; ring
    have hg₁_m12 : g₁ (-1 / 2, m) = 9 / 32 := by
      rw [hEU_leg0 (-1 / 2) ⟨by norm_num, by norm_num⟩]; ring
    have hg₁_m38 : g₁ (-3 / 8, m) = 37 / 128 := by
      rw [hEU_leg0 (-3 / 8) ⟨by norm_num, by norm_num⟩]; ring
    have hg₁_m14 : g₁ (-1 / 4, m) = R := by
      rw [hEU_leg1 (-1 / 4) ⟨by norm_num, by norm_num⟩,
          hSeg01_ge (by norm_num) le_rfl, hFM_up_1]

    
    have hN_g₁ : ∀ t ∈ Set.Icc (-1 / 4 : ℝ) (-1 / 8), g₁ (t, m) = R := by
      intro t ht
      change (1 / 4 : ℝ) + (5 / 128 : ℝ) * seg01 t (-1) (-3 / 8) +
          (fwdMin (seg01 t (-3 / 8) (-1 / 4)) β Y₃₇ R₀ Y₃₇ R₁ - Y₃₇) -
          (fwdMin (seg01 t (-1 / 8) (1 / 8)) β (-R₀) R₀ (-R₁) R₁ + R) +
          (fwdMin (seg01 t (1 / 4) (3 / 8)) β (-R₀) (-Y₃₇) (-R₁) (-Y₃₇) + R) +
          (5 / 128 : ℝ) * seg01 t (3 / 8) 1 = R
      rw [hSeg01_ge (by norm_num) (by linarith [ht.1]),
          hSeg01_ge (by norm_num) ht.1,
          hSeg01_le (by norm_num) ht.2,
          hSeg01_le (by norm_num) (by linarith [ht.2]),
          hSeg01_le (by norm_num) (by linarith [ht.2]),
          hFM_up_1, hFM_sym_0, hFM_dn_0]
      dsimp [Y₃₇]
      ring

    have hN_g₀ : ∀ t ∈ Set.Icc (-1 / 4 : ℝ) (-1 / 8),
        g₀ (t, m) = -fwdMin (seg01 t (-1 / 4) (-1 / 8)) β (-R₀) R₀ (-R₁) R₁ := by
      intro t ht
      change R - (fwdMin (seg01 t (-1 / 4) (-1 / 8)) β (-R₀) R₀ (-R₁) R₁ + R) +
          (fwdMin (seg01 t (1 / 8) (1 / 4)) β (-R₀) R₀ (-R₁) R₁ + R) =
          -fwdMin (seg01 t (-1 / 4) (-1 / 8)) β (-R₀) R₀ (-R₁) R₁
      rw [hSeg01_le (a := 1 / 8) (b := 1 / 4) (by norm_num) (by linarith [ht.2]), hFM_sym_0]
      ring

    have hSA_N : StrictAntiOn (fun t : ℝ => g₀ (t, m)) (Set.Icc (-1 / 4 : ℝ) (-1 / 8)) := by
      intro x hx y hy hxy
      dsimp only
      rw [hN_g₀ x hx, hN_g₀ y hy]
      exact neg_lt_neg (hFwdMin_strictMonoOn (by dsimp [R₀]; norm_num)
        (by dsimp [R₁]; norm_num) hGap_sym hβ0 hβ1
        (hSeg01_bounds x _ _) (hSeg01_bounds y _ _)
        (hSeg01_strictMonoOn (by norm_num) hx hy hxy))

    have hg₀_m14 : g₀ (-1 / 4, m) = R := hEU_g₀ (-1 / 4) ⟨by norm_num, le_rfl⟩
    have hg₀_m18 : g₀ (-1 / 8, m) = -R := by
      rw [hN_g₀ (-1 / 8) ⟨by norm_num, le_rfl⟩, hSeg01_ge (by norm_num) le_rfl, hFM_sym_1]

    
    have hW_g₀ : ∀ t ∈ Set.Icc (-1 / 8 : ℝ) (1 / 8), g₀ (t, m) = -R := by
      intro t ht
      change R - (fwdMin (seg01 t (-1 / 4) (-1 / 8)) β (-R₀) R₀ (-R₁) R₁ + R) +
          (fwdMin (seg01 t (1 / 8) (1 / 4)) β (-R₀) R₀ (-R₁) R₁ + R) = -R
      rw [hSeg01_ge (by norm_num) ht.1,
          hSeg01_le (by norm_num) ht.2,
          hFM_sym_1, hFM_sym_0]
      ring

    have hW_g₁ : ∀ t ∈ Set.Icc (-1 / 8 : ℝ) (1 / 8),
        g₁ (t, m) = -fwdMin (seg01 t (-1 / 8) (1 / 8)) β (-R₀) R₀ (-R₁) R₁ := by
      intro t ht
      change (1 / 4 : ℝ) + (5 / 128 : ℝ) * seg01 t (-1) (-3 / 8) +
          (fwdMin (seg01 t (-3 / 8) (-1 / 4)) β Y₃₇ R₀ Y₃₇ R₁ - Y₃₇) -
          (fwdMin (seg01 t (-1 / 8) (1 / 8)) β (-R₀) R₀ (-R₁) R₁ + R) +
          (fwdMin (seg01 t (1 / 4) (3 / 8)) β (-R₀) (-Y₃₇) (-R₁) (-Y₃₇) + R) +
          (5 / 128 : ℝ) * seg01 t (3 / 8) 1 =
          -fwdMin (seg01 t (-1 / 8) (1 / 8)) β (-R₀) R₀ (-R₁) R₁
      rw [hSeg01_ge (by norm_num) (by linarith [ht.1]),
          hSeg01_ge (by norm_num) (by linarith [ht.1]),
          hSeg01_le (a := 1 / 4) (b := 3 / 8) (by norm_num) (by linarith [ht.2]),
          hSeg01_le (a := 3 / 8) (b := 1) (by norm_num) (by linarith [ht.2]),
          hFM_up_1, hFM_dn_0]
      dsimp [Y₃₇]
      ring

    have hSA_W : StrictAntiOn (fun t : ℝ => g₁ (t, m)) (Set.Icc (-1 / 8 : ℝ) (1 / 8)) := by
      intro x hx y hy hxy
      dsimp only
      rw [hW_g₁ x hx, hW_g₁ y hy]
      exact neg_lt_neg (hFwdMin_strictMonoOn (by dsimp [R₀]; norm_num)
        (by dsimp [R₁]; norm_num) hGap_sym hβ0 hβ1
        (hSeg01_bounds x _ _) (hSeg01_bounds y _ _)
        (hSeg01_strictMonoOn (by norm_num) hx hy hxy))

    have hg₁_m18 : g₁ (-1 / 8, m) = R := hN_g₁ (-1 / 8) ⟨by norm_num, le_rfl⟩
    have hg₁_p18 : g₁ (1 / 8, m) = -R := by
      rw [hW_g₁ (1 / 8) ⟨by norm_num, le_rfl⟩, hSeg01_ge (by norm_num) le_rfl, hFM_sym_1]

    
    have hS_g₁ : ∀ t ∈ Set.Icc (1 / 8 : ℝ) (1 / 4), g₁ (t, m) = -R := by
      intro t ht
      change (1 / 4 : ℝ) + (5 / 128 : ℝ) * seg01 t (-1) (-3 / 8) +
          (fwdMin (seg01 t (-3 / 8) (-1 / 4)) β Y₃₇ R₀ Y₃₇ R₁ - Y₃₇) -
          (fwdMin (seg01 t (-1 / 8) (1 / 8)) β (-R₀) R₀ (-R₁) R₁ + R) +
          (fwdMin (seg01 t (1 / 4) (3 / 8)) β (-R₀) (-Y₃₇) (-R₁) (-Y₃₇) + R) +
          (5 / 128 : ℝ) * seg01 t (3 / 8) 1 = -R
      rw [hSeg01_ge (by norm_num) (by linarith [ht.1]),
          hSeg01_ge (by norm_num) (by linarith [ht.1]),
          hSeg01_ge (by norm_num) ht.1,
          hSeg01_le (by norm_num) ht.2,
          hSeg01_le (by norm_num) (by linarith [ht.2]),
          hFM_up_1, hFM_sym_1, hFM_dn_0]
      dsimp [Y₃₇]
      ring

    have hS_g₀ : ∀ t ∈ Set.Icc (1 / 8 : ℝ) (1 / 4),
        g₀ (t, m) = fwdMin (seg01 t (1 / 8) (1 / 4)) β (-R₀) R₀ (-R₁) R₁ := by
      intro t ht
      change R - (fwdMin (seg01 t (-1 / 4) (-1 / 8)) β (-R₀) R₀ (-R₁) R₁ + R) +
          (fwdMin (seg01 t (1 / 8) (1 / 4)) β (-R₀) R₀ (-R₁) R₁ + R) =
          fwdMin (seg01 t (1 / 8) (1 / 4)) β (-R₀) R₀ (-R₁) R₁
      rw [hSeg01_ge (by norm_num) (by linarith [ht.1]), hFM_sym_1]
      ring

    have hSM_S : StrictMonoOn (fun t : ℝ => g₀ (t, m)) (Set.Icc (1 / 8 : ℝ) (1 / 4)) := by
      intro x hx y hy hxy
      dsimp only
      rw [hS_g₀ x hx, hS_g₀ y hy]
      exact hFwdMin_strictMonoOn (by dsimp [R₀]; norm_num)
        (by dsimp [R₁]; norm_num) hGap_sym hβ0 hβ1
        (hSeg01_bounds x _ _) (hSeg01_bounds y _ _)
        (hSeg01_strictMonoOn (by norm_num) hx hy hxy)

    have hg₀_p18 : g₀ (1 / 8, m) = -R := hW_g₀ (1 / 8) ⟨by norm_num, le_rfl⟩
    have hg₀_p14 : g₀ (1 / 4, m) = R := by
      rw [hS_g₀ (1 / 4) ⟨by norm_num, le_rfl⟩, hSeg01_ge (by norm_num) le_rfl, hFM_sym_1]

    
    have hEL_g₀ : ∀ t ∈ Set.Icc (1 / 4 : ℝ) 1, g₀ (t, m) = R := by
      intro t ht
      change R - (fwdMin (seg01 t (-1 / 4) (-1 / 8)) β (-R₀) R₀ (-R₁) R₁ + R) +
          (fwdMin (seg01 t (1 / 8) (1 / 4)) β (-R₀) R₀ (-R₁) R₁ + R) = R
      rw [hSeg01_ge (by norm_num) (by linarith [ht.1]),
          hSeg01_ge (by norm_num) ht.1,
          hFM_sym_1]
      ring

    have hEL_leg5 : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (3 / 8),
        g₁ (t, m) = fwdMin (seg01 t (1 / 4) (3 / 8)) β (-R₀) (-Y₃₇) (-R₁) (-Y₃₇) := by
      intro t ht
      change (1 / 4 : ℝ) + (5 / 128 : ℝ) * seg01 t (-1) (-3 / 8) +
          (fwdMin (seg01 t (-3 / 8) (-1 / 4)) β Y₃₇ R₀ Y₃₇ R₁ - Y₃₇) -
          (fwdMin (seg01 t (-1 / 8) (1 / 8)) β (-R₀) R₀ (-R₁) R₁ + R) +
          (fwdMin (seg01 t (1 / 4) (3 / 8)) β (-R₀) (-Y₃₇) (-R₁) (-Y₃₇) + R) +
          (5 / 128 : ℝ) * seg01 t (3 / 8) 1 =
          fwdMin (seg01 t (1 / 4) (3 / 8)) β (-R₀) (-Y₃₇) (-R₁) (-Y₃₇)
      rw [hSeg01_ge (by norm_num) (by linarith [ht.1]),
          hSeg01_ge (by norm_num) (by linarith [ht.1]),
          hSeg01_ge (by norm_num) (by linarith [ht.1]),
          hSeg01_le (by norm_num) ht.2,
          hFM_up_1, hFM_sym_1]
      dsimp [Y₃₇]
      ring

    have hEL_leg6 : ∀ t ∈ Set.Icc (3 / 8 : ℝ) 1,
        g₁ (t, m) = (1 / 16 : ℝ) * t - 5 / 16 := by
      intro t ht
      change (1 / 4 : ℝ) + (5 / 128 : ℝ) * seg01 t (-1) (-3 / 8) +
          (fwdMin (seg01 t (-3 / 8) (-1 / 4)) β Y₃₇ R₀ Y₃₇ R₁ - Y₃₇) -
          (fwdMin (seg01 t (-1 / 8) (1 / 8)) β (-R₀) R₀ (-R₁) R₁ + R) +
          (fwdMin (seg01 t (1 / 4) (3 / 8)) β (-R₀) (-Y₃₇) (-R₁) (-Y₃₇) + R) +
          (5 / 128 : ℝ) * seg01 t (3 / 8) 1 = (1 / 16 : ℝ) * t - 5 / 16
      rw [hSeg01_ge (by norm_num) (by linarith [ht.1]),
          hSeg01_ge (by norm_num) (by linarith [ht.1]),
          hSeg01_ge (by norm_num) (by linarith [ht.1]),
          hSeg01_ge (by norm_num) ht.1,
          hSeg01_mem (by norm_num) ht.1 ht.2,
          hFM_up_1, hFM_sym_1, hFM_dn_1]
      dsimp [Y₃₇]
      ring

    have hSM_EL : StrictMonoOn (fun t : ℝ => g₁ (t, m)) (Set.Icc (1 / 4 : ℝ) 1) := by
      refine hStrictMonoOn_union (b := 3 / 8) ?_ ?_
      · intro x hx y hy hxy
        dsimp only
        rw [hEL_leg5 x hx, hEL_leg5 y hy]
        exact hFwdMin_strictMonoOn (by dsimp [Y₃₇, R₀]; norm_num)
          (by dsimp [Y₃₇, R₁]; norm_num) hGap_dn hβ0 hβ1
          (hSeg01_bounds x _ _) (hSeg01_bounds y _ _)
          (hSeg01_strictMonoOn (by norm_num) hx hy hxy)
      · intro x hx y hy hxy
        dsimp only
        rw [hEL_leg6 x hx, hEL_leg6 y hy]
        linarith

    have hg₁_p14 : g₁ (1 / 4, m) = -R := hS_g₁ (1 / 4) ⟨by norm_num, le_rfl⟩
    have hg₁_p38 : g₁ (3 / 8, m) = -37 / 128 := by
      rw [hEL_leg6 (3 / 8) ⟨le_rfl, by norm_num⟩]; ring
    have hg₁_p12 : g₁ (1 / 2, m) = -9 / 32 := by
      rw [hEL_leg6 (1 / 2) ⟨by norm_num, by norm_num⟩]; ring
    have hg₁_p1 : g₁ (1, m) = -1 / 4 := by
      rw [hEL_leg6 1 ⟨by norm_num, le_rfl⟩]; ring

    refine ⟨?_, ?_, ?_, ?_⟩
    
    · intro t ht
      by_cases ht1 : t ≤ -1 / 4
      · have hmem : t ∈ Set.Icc (-1 : ℝ) (-1 / 4) := ⟨ht.1, ht1⟩
        have hu0 : g₀ (t, m) = R := hEU_g₀ t hmem
        have hu1_lo : 1 / 4 ≤ g₁ (t, m) :=
          hg₁_m1 ▸ hSM_EU.monotoneOn ⟨le_rfl, by norm_num⟩ hmem ht.1
        have hu1_hi : g₁ (t, m) ≤ R :=
          hg₁_m14 ▸ hSM_EU.monotoneOn hmem ⟨by norm_num, le_rfl⟩ ht1
        have ha0 : |g₀ (t, m)| = R := by rw [hu0, abs_of_pos hR_pos]
        have ha1 : |g₁ (t, m)| = g₁ (t, m) := abs_of_nonneg (by linarith)
        exact ⟨by rw [ha0, ha1, max_eq_left hu1_hi], Or.inr (by rw [ha1]; exact hu1_lo)⟩
      · by_cases ht2 : t ≤ -1 / 8
        · have hmem : t ∈ Set.Icc (-1 / 4 : ℝ) (-1 / 8) := ⟨le_of_lt (not_le.mp ht1), ht2⟩
          have hu1 : g₁ (t, m) = R := hN_g₁ t hmem
          have hu0_lo : -R ≤ g₀ (t, m) :=
            hg₀_m18 ▸ hSA_N.antitoneOn hmem ⟨by norm_num, le_rfl⟩ ht2
          have hu0_hi : g₀ (t, m) ≤ R :=
            hg₀_m14 ▸ hSA_N.antitoneOn ⟨le_rfl, by norm_num⟩ hmem hmem.1
          have ha0 : |g₀ (t, m)| ≤ R := abs_le.mpr ⟨hu0_lo, hu0_hi⟩
          have ha1 : |g₁ (t, m)| = R := by rw [hu1, abs_of_pos hR_pos]
          exact ⟨by rw [ha1, max_eq_right ha0], Or.inr (by rw [ha1]; linarith)⟩
        · by_cases ht3 : t ≤ 1 / 8
          · have hmem : t ∈ Set.Icc (-1 / 8 : ℝ) (1 / 8) := ⟨le_of_lt (not_le.mp ht2), ht3⟩
            have hu0 : g₀ (t, m) = -R := hW_g₀ t hmem
            have hu1_lo : -R ≤ g₁ (t, m) :=
              hg₁_p18 ▸ hSA_W.antitoneOn hmem ⟨by norm_num, le_rfl⟩ ht3
            have hu1_hi : g₁ (t, m) ≤ R :=
              hg₁_m18 ▸ hSA_W.antitoneOn ⟨le_rfl, by norm_num⟩ hmem hmem.1
            have ha0 : |g₀ (t, m)| = R := by rw [hu0, abs_neg, abs_of_pos hR_pos]
            have ha1 : |g₁ (t, m)| ≤ R := abs_le.mpr ⟨hu1_lo, hu1_hi⟩
            exact ⟨by rw [ha0, max_eq_left ha1], Or.inl (by linarith)⟩
          · by_cases ht4 : t ≤ 1 / 4
            · have hmem : t ∈ Set.Icc (1 / 8 : ℝ) (1 / 4) := ⟨le_of_lt (not_le.mp ht3), ht4⟩
              have hu1 : g₁ (t, m) = -R := hS_g₁ t hmem
              have hu0_lo : -R ≤ g₀ (t, m) :=
                hg₀_p18 ▸ hSM_S.monotoneOn ⟨le_rfl, by norm_num⟩ hmem hmem.1
              have hu0_hi : g₀ (t, m) ≤ R :=
                hg₀_p14 ▸ hSM_S.monotoneOn hmem ⟨by norm_num, le_rfl⟩ ht4
              have ha0 : |g₀ (t, m)| ≤ R := abs_le.mpr ⟨hu0_lo, hu0_hi⟩
              have ha1 : |g₁ (t, m)| = R := by rw [hu1, abs_neg, abs_of_pos hR_pos]
              exact ⟨by rw [ha1, max_eq_right ha0], Or.inr (by rw [ha1]; linarith)⟩
            · have hmem : t ∈ Set.Icc (1 / 4 : ℝ) 1 := ⟨le_of_lt (not_le.mp ht4), ht.2⟩
              have hu0 : g₀ (t, m) = R := hEL_g₀ t hmem
              have hu1_lo : -R ≤ g₁ (t, m) :=
                hg₁_p14 ▸ hSM_EL.monotoneOn ⟨le_rfl, by norm_num⟩ hmem hmem.1
              have hu1_hi : g₁ (t, m) ≤ -1 / 4 :=
                hg₁_p1 ▸ hSM_EL.monotoneOn hmem ⟨by norm_num, le_rfl⟩ ht.2
              have ha0 : |g₀ (t, m)| = R := by rw [hu0, abs_of_pos hR_pos]
              have ha1 : |g₁ (t, m)| = -g₁ (t, m) := abs_of_nonpos (by linarith)
              exact ⟨by rw [ha0, ha1, max_eq_left (by linarith)],
                     Or.inr (by rw [ha1]; linarith)⟩

    
    · classical
      let ptTag : ℝ → ℝ → ℕ := fun x y =>
        if y = R ∧ -R < x then 1
        else if x = -R ∧ -R < y then 2
        else if y = -R ∧ x < R then 3
        else if 0 < y then 0
        else 4
      have hTagEval : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
          (t < -1 / 4 → ptTag (g₀ (t, m)) (g₁ (t, m)) = 0) ∧
          (-1 / 4 ≤ t → t < -1 / 8 → ptTag (g₀ (t, m)) (g₁ (t, m)) = 1) ∧
          (-1 / 8 ≤ t → t < 1 / 8 → ptTag (g₀ (t, m)) (g₁ (t, m)) = 2) ∧
          (1 / 8 ≤ t → t < 1 / 4 → ptTag (g₀ (t, m)) (g₁ (t, m)) = 3) ∧
          (1 / 4 ≤ t → ptTag (g₀ (t, m)) (g₁ (t, m)) = 4) := by
        intro t ht
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro hlt
          have hmem : t ∈ Set.Icc (-1 : ℝ) (-1 / 4) := ⟨ht.1, le_of_lt hlt⟩
          have hx : g₀ (t, m) = R := hEU_g₀ t hmem
          have hy_lo : 1 / 4 ≤ g₁ (t, m) :=
            hg₁_m1 ▸ hSM_EU.monotoneOn ⟨le_rfl, by norm_num⟩ hmem ht.1
          have hy_hi : g₁ (t, m) < R :=
            hg₁_m14 ▸ hSM_EU hmem ⟨by norm_num, le_rfl⟩ hlt
          dsimp only [ptTag]
          rw [if_neg (by intro h; linarith [h.1]),
              if_neg (by intro h; linarith [h.1]),
              if_neg (by intro h; linarith [h.2]),
              if_pos (by linarith)]
        · intro hge hlt
          have hmem : t ∈ Set.Icc (-1 / 4 : ℝ) (-1 / 8) := ⟨hge, le_of_lt hlt⟩
          have hy : g₁ (t, m) = R := hN_g₁ t hmem
          have hx_gt : -R < g₀ (t, m) :=
            hg₀_m18 ▸ hSA_N hmem ⟨by norm_num, le_rfl⟩ hlt
          dsimp only [ptTag]
          rw [if_pos ⟨hy, hx_gt⟩]
        · intro hge hlt
          have hmem : t ∈ Set.Icc (-1 / 8 : ℝ) (1 / 8) := ⟨hge, le_of_lt hlt⟩
          have hx : g₀ (t, m) = -R := hW_g₀ t hmem
          have hy_gt : -R < g₁ (t, m) :=
            hg₁_p18 ▸ hSA_W hmem ⟨by norm_num, le_rfl⟩ hlt
          dsimp only [ptTag]
          rw [if_neg (by intro h; linarith [h.2]),
              if_pos ⟨hx, hy_gt⟩]
        · intro hge hlt
          have hmem : t ∈ Set.Icc (1 / 8 : ℝ) (1 / 4) := ⟨hge, le_of_lt hlt⟩
          have hy : g₁ (t, m) = -R := hS_g₁ t hmem
          have hx_lt : g₀ (t, m) < R :=
            hg₀_p14 ▸ hSM_S hmem ⟨by norm_num, le_rfl⟩ hlt
          dsimp only [ptTag]
          rw [if_neg (by intro h; linarith [h.1]),
              if_neg (by intro h; linarith [h.2]),
              if_pos ⟨hy, hx_lt⟩]
        · intro hge
          have hmem : t ∈ Set.Icc (1 / 4 : ℝ) 1 := ⟨hge, ht.2⟩
          have hx : g₀ (t, m) = R := hEL_g₀ t hmem
          have hy_hi : g₁ (t, m) ≤ -1 / 4 :=
            hg₁_p1 ▸ hSM_EL.monotoneOn hmem ⟨by norm_num, le_rfl⟩ ht.2
          dsimp only [ptTag]
          rw [if_neg (by intro h; linarith [h.1]),
              if_neg (by intro h; linarith [h.1]),
              if_neg (by intro h; linarith [h.2]),
              if_neg (by linarith)]
      intro t₁ ht₁ t₂ ht₂ hEq
      have hxEq : g₀ (t₁, m) = g₀ (t₂, m) := congrArg Prod.fst hEq
      have hyEq : g₁ (t₁, m) = g₁ (t₂, m) := congrArg Prod.snd hEq
      have hTagEq : ptTag (g₀ (t₁, m)) (g₁ (t₁, m)) = ptTag (g₀ (t₂, m)) (g₁ (t₂, m)) := by
        rw [hxEq, hyEq]
      obtain ⟨h10, h11, h12, h13, h14⟩ := hTagEval t₁ ht₁
      obtain ⟨h20, h21, h22, h23, h24⟩ := hTagEval t₂ ht₂
      by_cases a₁ : t₁ < -1 / 4
      · rw [h10 a₁] at hTagEq
        by_cases a₂ : t₂ < -1 / 4
        · exact hSM_EU.injOn ⟨ht₁.1, le_of_lt a₁⟩ ⟨ht₂.1, le_of_lt a₂⟩ hyEq
        · exfalso
          by_cases b₂ : t₂ < -1 / 8
          · rw [h21 (not_lt.mp a₂) b₂] at hTagEq; omega
          · by_cases c₂ : t₂ < 1 / 8
            · rw [h22 (not_lt.mp b₂) c₂] at hTagEq; omega
            · by_cases d₂ : t₂ < 1 / 4
              · rw [h23 (not_lt.mp c₂) d₂] at hTagEq; omega
              · rw [h24 (not_lt.mp d₂)] at hTagEq; omega
      · by_cases b₁ : t₁ < -1 / 8
        · rw [h11 (not_lt.mp a₁) b₁] at hTagEq
          by_cases a₂ : t₂ < -1 / 4
          · exfalso; rw [h20 a₂] at hTagEq; omega
          · by_cases b₂ : t₂ < -1 / 8
            · exact hSA_N.injOn ⟨not_lt.mp a₁, le_of_lt b₁⟩ ⟨not_lt.mp a₂, le_of_lt b₂⟩ hxEq
            · exfalso
              by_cases c₂ : t₂ < 1 / 8
              · rw [h22 (not_lt.mp b₂) c₂] at hTagEq; omega
              · by_cases d₂ : t₂ < 1 / 4
                · rw [h23 (not_lt.mp c₂) d₂] at hTagEq; omega
                · rw [h24 (not_lt.mp d₂)] at hTagEq; omega
        · by_cases c₁ : t₁ < 1 / 8
          · rw [h12 (not_lt.mp b₁) c₁] at hTagEq
            by_cases a₂ : t₂ < -1 / 4
            · exfalso; rw [h20 a₂] at hTagEq; omega
            · by_cases b₂ : t₂ < -1 / 8
              · exfalso; rw [h21 (not_lt.mp a₂) b₂] at hTagEq; omega
              · by_cases c₂ : t₂ < 1 / 8
                · exact hSA_W.injOn ⟨not_lt.mp b₁, le_of_lt c₁⟩ ⟨not_lt.mp b₂, le_of_lt c₂⟩ hyEq
                · exfalso
                  by_cases d₂ : t₂ < 1 / 4
                  · rw [h23 (not_lt.mp c₂) d₂] at hTagEq; omega
                  · rw [h24 (not_lt.mp d₂)] at hTagEq; omega
          · by_cases d₁ : t₁ < 1 / 4
            · rw [h13 (not_lt.mp c₁) d₁] at hTagEq
              by_cases a₂ : t₂ < -1 / 4
              · exfalso; rw [h20 a₂] at hTagEq; omega
              · by_cases b₂ : t₂ < -1 / 8
                · exfalso; rw [h21 (not_lt.mp a₂) b₂] at hTagEq; omega
                · by_cases c₂ : t₂ < 1 / 8
                  · exfalso; rw [h22 (not_lt.mp b₂) c₂] at hTagEq; omega
                  · by_cases d₂ : t₂ < 1 / 4
                    · exact hSM_S.injOn ⟨not_lt.mp c₁, le_of_lt d₁⟩ ⟨not_lt.mp c₂, le_of_lt d₂⟩ hxEq
                    · exfalso; rw [h24 (not_lt.mp d₂)] at hTagEq; omega
            · rw [h14 (not_lt.mp d₁)] at hTagEq
              by_cases a₂ : t₂ < -1 / 4
              · exfalso; rw [h20 a₂] at hTagEq; omega
              · by_cases b₂ : t₂ < -1 / 8
                · exfalso; rw [h21 (not_lt.mp a₂) b₂] at hTagEq; omega
                · by_cases c₂ : t₂ < 1 / 8
                  · exfalso; rw [h22 (not_lt.mp b₂) c₂] at hTagEq; omega
                  · by_cases d₂ : t₂ < 1 / 4
                    · exfalso; rw [h23 (not_lt.mp c₂) d₂] at hTagEq; omega
                    · exact hSM_EL.injOn ⟨not_lt.mp d₁, ht₁.2⟩ ⟨not_lt.mp d₂, ht₂.2⟩ hyEq

    
    · intro x y hmax harc
      have hx_abs : |x| ≤ R := le_trans (le_max_left _ _) (le_of_eq hmax)
      have hy_abs : |y| ≤ R := le_trans (le_max_right _ _) (le_of_eq hmax)
      rcases abs_le.mp hx_abs with ⟨hx_lo, hx_hi⟩
      rcases abs_le.mp hy_abs with ⟨hy_lo, hy_hi⟩
      by_cases hyR : y = R
      · have hmem : x ∈ Set.Icc (g₀ (-1 / 8, m)) (g₀ (-1 / 4, m)) := by
          rw [hg₀_m18, hg₀_m14]; exact ⟨hx_lo, hx_hi⟩
        obtain ⟨t, ht, ht_eq⟩ :=
          intermediate_value_Icc' (by norm_num : (-1 / 4 : ℝ) ≤ -1 / 8)
            hCont_g₀.continuousOn hmem
        exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ht_eq, by rw [hN_g₁ t ht, hyR]⟩
      · by_cases hymR : y = -R
        · have hmem : x ∈ Set.Icc (g₀ (1 / 8, m)) (g₀ (1 / 4, m)) := by
            rw [hg₀_p18, hg₀_p14]; exact ⟨hx_lo, hx_hi⟩
          obtain ⟨t, ht, ht_eq⟩ :=
            intermediate_value_Icc (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4)
              hCont_g₀.continuousOn hmem
          exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ht_eq, by rw [hS_g₁ t ht, hymR]⟩
        · by_cases hxmR : x = -R
          · have hmem : y ∈ Set.Icc (g₁ (1 / 8, m)) (g₁ (-1 / 8, m)) := by
              rw [hg₁_p18, hg₁_m18]; exact ⟨hy_lo, hy_hi⟩
            obtain ⟨t, ht, ht_eq⟩ :=
              intermediate_value_Icc' (by norm_num : (-1 / 8 : ℝ) ≤ 1 / 8)
                hCont_g₁.continuousOn hmem
            exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by rw [hW_g₀ t ht, hxmR], ht_eq⟩
          · have hy_abs_lt : |y| < R := by
              rcases lt_or_eq_of_le hy_abs with hlt | heq
              · exact hlt
              · exfalso
                rcases le_total 0 y with h0 | h0
                · rw [abs_of_nonneg h0] at heq; exact hyR heq
                · rw [abs_of_nonpos h0] at heq; exact hymR (by linarith)
            have hx_abs_eq : |x| = R := by
              rcases max_choice (|x|) (|y|) with h1 | h2
              · linarith
              · linarith
            have hxR : x = R := by
              rcases le_total 0 x with h0 | h0
              · rwa [abs_of_nonneg h0] at hx_abs_eq
              · exfalso
                rw [abs_of_nonpos h0] at hx_abs_eq
                exact hxmR (by linarith)
            have hy_ge14 : 1 / 4 ≤ |y| := by
              rcases harc with hx0 | hy14
              · linarith
              · exact hy14
            rcases le_total 0 y with hy0 | hy0
            · rw [abs_of_nonneg hy0] at hy_ge14
              have hmem : y ∈ Set.Icc (g₁ (-1, m)) (g₁ (-1 / 4, m)) := by
                rw [hg₁_m1, hg₁_m14]; exact ⟨hy_ge14, hy_hi⟩
              obtain ⟨t, ht, ht_eq⟩ :=
                intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ -1 / 4)
                  hCont_g₁.continuousOn hmem
              exact ⟨t, ⟨ht.1, by linarith [ht.2]⟩, by rw [hEU_g₀ t ht, hxR], ht_eq⟩
            · rw [abs_of_nonpos hy0] at hy_ge14
              have hmem : y ∈ Set.Icc (g₁ (1 / 4, m)) (g₁ (1, m)) := by
                rw [hg₁_p14, hg₁_p1]; exact ⟨hy_lo, by linarith⟩
              obtain ⟨t, ht, ht_eq⟩ :=
                intermediate_value_Icc (by norm_num : (1 / 4 : ℝ) ≤ 1)
                  hCont_g₁.continuousOn hmem
              exact ⟨t, ⟨by linarith [ht.1], ht.2⟩, by rw [hEL_g₀ t ht, hxR], ht_eq⟩

    
    · intro t ht
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h38
        rcases le_abs.mp h38 with hpos | hneg
        · have hmem : t ∈ Set.Icc (3 / 8 : ℝ) 1 := ⟨hpos, ht.2⟩
          rw [hEL_g₀ t ⟨by linarith, ht.2⟩, hEL_leg6 t hmem]
          exact ⟨by linarith, abs_le.mpr ⟨by linarith [ht.1, hpos], by linarith [ht.2]⟩⟩
        · have hmem : t ∈ Set.Icc (-1 : ℝ) (-3 / 8) := ⟨ht.1, by linarith⟩
          rw [hEU_g₀ t ⟨ht.1, by linarith⟩, hEU_leg0 t hmem]
          exact ⟨by linarith, abs_le.mpr ⟨by linarith [ht.1], by linarith [hmem.2]⟩⟩
      · by_cases hL : t ≤ -1 / 4
        · have hmem : t ∈ Set.Icc (-1 : ℝ) (-1 / 4) := ⟨ht.1, hL⟩
          have hu0 : g₀ (t, m) = R := hEU_g₀ t hmem
          have hu1_lo : 1 / 4 ≤ g₁ (t, m) :=
            hg₁_m1 ▸ hSM_EU.monotoneOn ⟨le_rfl, by norm_num⟩ hmem ht.1
          have ht_abs : |t| = -t := abs_of_nonpos (by linarith)
          have hu1_abs : |g₁ (t, m)| = g₁ (t, m) := abs_of_nonneg (by linarith)
          rw [ht_abs, hu0, hu1_abs]
          have hIff := hSM_EU.le_iff_le (a := -1 / 2) ⟨by norm_num, by norm_num⟩ hmem
          rw [hg₁_m12] at hIff
          constructor
          · intro h; exact Or.inr (hIff.mpr (by linarith))
          · rintro (h0 | h1)
            · linarith
            · have := hIff.mp h1; linarith
        · by_cases hR : 1 / 4 ≤ t
          · have hmem : t ∈ Set.Icc (1 / 4 : ℝ) 1 := ⟨hR, ht.2⟩
            have hu0 : g₀ (t, m) = R := hEL_g₀ t hmem
            have hu1_hi : g₁ (t, m) ≤ -1 / 4 :=
              hg₁_p1 ▸ hSM_EL.monotoneOn hmem ⟨by norm_num, le_rfl⟩ ht.2
            have ht_abs : |t| = t := abs_of_nonneg (by linarith)
            have hu1_abs : |g₁ (t, m)| = -g₁ (t, m) := abs_of_nonpos (by linarith)
            rw [ht_abs, hu0, hu1_abs]
            have hIff := hSM_EL.le_iff_le (b := 1 / 2) hmem ⟨by norm_num, by norm_num⟩
            rw [hg₁_p12] at hIff
            constructor
            · intro h
              have := hIff.mpr h
              exact Or.inr (by linarith)
            · rintro (h0 | h1)
              · linarith
              · exact hIff.mp (by linarith)
          · have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
            refine ⟨fun _ => ?_, fun _ => ht_abs⟩
            by_cases hm18 : t ≤ -1 / 8
            · rw [hN_g₁ t ⟨by linarith, hm18⟩, abs_of_pos hR_pos]
              exact Or.inr (by linarith)
            · by_cases hp18 : t ≤ 1 / 8
              · rw [hW_g₀ t ⟨by linarith, hp18⟩]
                exact Or.inl (by linarith)
              · rw [hS_g₁ t ⟨by linarith, by linarith⟩, abs_neg, abs_of_pos hR_pos]
                exact Or.inr (by linarith)
      · by_cases hL : t ≤ -1 / 4
        · have hmem : t ∈ Set.Icc (-1 : ℝ) (-1 / 4) := ⟨ht.1, hL⟩
          have hu0 : g₀ (t, m) = R := hEU_g₀ t hmem
          have hu1_lo : 1 / 4 ≤ g₁ (t, m) :=
            hg₁_m1 ▸ hSM_EU.monotoneOn ⟨le_rfl, by norm_num⟩ hmem ht.1
          rw [abs_of_nonpos (by linarith : t ≤ 0), hu0,
              abs_of_nonneg (by linarith : 0 ≤ g₁ (t, m))]
          have hIff := hSM_EU.eq_iff_eq (b := -1 / 2) hmem ⟨by norm_num, by norm_num⟩
          rw [hg₁_m12] at hIff
          constructor
          · intro h; exact ⟨hR_pos, hIff.mpr (by linarith)⟩
          · rintro ⟨_, h⟩; have := hIff.mp h; linarith
        · by_cases hR : 1 / 4 ≤ t
          · have hmem : t ∈ Set.Icc (1 / 4 : ℝ) 1 := ⟨hR, ht.2⟩
            have hu0 : g₀ (t, m) = R := hEL_g₀ t hmem
            have hu1_hi : g₁ (t, m) ≤ -1 / 4 :=
              hg₁_p1 ▸ hSM_EL.monotoneOn hmem ⟨by norm_num, le_rfl⟩ ht.2
            rw [abs_of_nonneg (by linarith : 0 ≤ t), hu0,
                abs_of_nonpos (by linarith : g₁ (t, m) ≤ 0)]
            have hIff := hSM_EL.eq_iff_eq (b := 1 / 2) hmem ⟨by norm_num, by norm_num⟩
            rw [hg₁_p12] at hIff
            constructor
            · intro h; have := hIff.mpr h; exact ⟨hR_pos, by linarith⟩
            · rintro ⟨_, h⟩; exact hIff.mp (by linarith)
          · have ht_lt : |t| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
            constructor
            · intro h; linarith
            · rintro ⟨h0, h1⟩
              exfalso
              by_cases hm18 : t ≤ -1 / 8
              · rw [hN_g₁ t ⟨by linarith, hm18⟩, abs_of_pos hR_pos] at h1; linarith
              · by_cases hp18 : t ≤ 1 / 8
                · rw [hW_g₀ t ⟨by linarith, hp18⟩] at h0; linarith
                · rw [hS_g₁ t ⟨by linarith, by linarith⟩, abs_neg, abs_of_pos hR_pos] at h1; linarith
      · by_cases hL : t ≤ -1 / 4
        · have hmem : t ∈ Set.Icc (-1 : ℝ) (-1 / 4) := ⟨ht.1, hL⟩
          have hu0 : g₀ (t, m) = R := hEU_g₀ t hmem
          have hu1_lo : 1 / 4 ≤ g₁ (t, m) :=
            hg₁_m1 ▸ hSM_EU.monotoneOn ⟨le_rfl, by norm_num⟩ hmem ht.1
          rw [abs_of_nonpos (by linarith : t ≤ 0), hu0,
              abs_of_nonneg (by linarith : 0 ≤ g₁ (t, m))]
          have hIff := hSM_EU.eq_iff_eq hmem ⟨le_rfl, by norm_num⟩
          rw [hg₁_m1] at hIff
          constructor
          · intro h; exact ⟨le_of_lt hR_pos, le_of_eq (hIff.mpr (by linarith))⟩
          · rintro ⟨_, h⟩
            have heq : g₁ (t, m) = 1 / 4 := le_antisymm h hu1_lo
            have := hIff.mp heq
            linarith
        · by_cases hR : 1 / 4 ≤ t
          · have hmem : t ∈ Set.Icc (1 / 4 : ℝ) 1 := ⟨hR, ht.2⟩
            have hu0 : g₀ (t, m) = R := hEL_g₀ t hmem
            have hu1_hi : g₁ (t, m) ≤ -1 / 4 :=
              hg₁_p1 ▸ hSM_EL.monotoneOn hmem ⟨by norm_num, le_rfl⟩ ht.2
            rw [abs_of_nonneg (by linarith : 0 ≤ t), hu0,
                abs_of_nonpos (by linarith : g₁ (t, m) ≤ 0)]
            have hIff := hSM_EL.eq_iff_eq hmem ⟨by norm_num, le_rfl⟩
            rw [hg₁_p1] at hIff
            constructor
            · intro h
              have := hIff.mpr h
              exact ⟨le_of_lt hR_pos, by linarith⟩
            · rintro ⟨_, h⟩
              have heq : g₁ (t, m) = -1 / 4 := le_antisymm hu1_hi (by linarith)
              exact hIff.mp heq
          · have ht_lt : |t| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
            constructor
            · intro h; linarith
            · rintro ⟨h0, h1⟩
              exfalso
              by_cases hm18 : t ≤ -1 / 8
              · rw [hN_g₁ t ⟨by linarith, hm18⟩, abs_of_pos hR_pos] at h1; linarith
              · by_cases hp18 : t ≤ 1 / 8
                · rw [hW_g₀ t ⟨by linarith, hp18⟩] at h0; linarith
                · rw [hS_g₁ t ⟨by linarith, by linarith⟩, abs_neg, abs_of_pos hR_pos] at h1; linarith

  
  
  
  let Θ_disk : R3 → R3 := fun w =>
    BraidClosure.mkR3 (g₀ (w 0, w 2)) (g₁ (w 0, w 2)) (g₂ (w 1))

  have hBoxCoord : ∀ {w : R3}, w ∈ cubeBox316 →
      w 0 ∈ Set.Icc (-1 : ℝ) 1 ∧
      w 1 ∈ Set.Icc (-1 : ℝ) 1 ∧
      w 2 ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16) := by
    intro w hw
    exact ⟨abs_le.mp (le_trans (le_max_left _ _) hw.1),
           abs_le.mp (le_trans (le_max_right _ _) hw.1),
           abs_le.mp hw.2⟩

  have hΘ_rad : ∀ w ∈ cubeBox316, max (|(Θ_disk w) 0|) (|(Θ_disk w) 1|) - 2 = w 2 := by
    intro w hw
    obtain ⟨hw0, _, hw2⟩ := hBoxCoord hw
    have hmax := ((hCurve (w 2) hw2).1 (w 0) hw0).1
    change max (|g₀ (w 0, w 2)|) (|g₁ (w 0, w 2)|) - 2 = w 2
    linarith

  have hΘ_maps : ∀ w ∈ cubeBox316, Θ_disk w ∈ shellPieceDiskWide316 := by
    intro w hw
    obtain ⟨hw0, hw1, hw2⟩ := hBoxCoord hw
    obtain ⟨hmax, harc⟩ := (hCurve (w 2) hw2).1 (w 0) hw0
    have hu2 : g₂ (w 1) ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := by
      rw [← hImg₂]
      exact Set.mem_image_of_mem g₂ hw1
    rw [hDiskChar]
    change |max (|g₀ (w 0, w 2)|) (|g₁ (w 0, w 2)|) - 2| ≤ 3 / 16 ∧
      1 / 4 ≤ g₂ (w 1) ∧ g₂ (w 1) ≤ 1 / 2 ∧
      (g₀ (w 0, w 2) ≤ 0 ∨ 1 / 4 ≤ |g₁ (w 0, w 2)|)
    refine ⟨?_, hu2.1, hu2.2, harc⟩
    rw [show max (|g₀ (w 0, w 2)|) (|g₁ (w 0, w 2)|) - 2 = w 2 by linarith]
    exact hw.2

  have hImg_Θ : Θ_disk '' cubeBox316 = shellPieceDiskWide316 := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      exact hΘ_maps w hw
    · intro u hu
      obtain ⟨hrad, hu2_lo, hu2_hi, harc⟩ := (hDiskChar u).mp hu
      let m : ℝ := max (|u 0|) (|u 1|) - 2
      have hm : m ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16) := abs_le.mp hrad
      have hu2_mem : u 2 ∈ g₂ '' Set.Icc (-1 : ℝ) 1 := by
        rw [hImg₂]
        exact ⟨hu2_lo, hu2_hi⟩
      rcases hu2_mem with ⟨w₁, hw₁, hw₁_eq⟩
      obtain ⟨w₀, hw₀, hw₀_eq0, hw₀_eq1⟩ :=
        (hCurve m hm).2.2.1 (u 0) (u 1) (by dsimp [m]; ring) harc
      let w : R3 := BraidClosure.mkR3 w₀ w₁ m
      have hw_box : w ∈ cubeBox316 := by
        refine ⟨max_le (abs_le.mpr hw₀) (abs_le.mpr hw₁), ?_⟩
        change |m| ≤ 3 / 16
        exact hrad
      refine ⟨w, hw_box, hR3_ext ?_ ?_ ?_⟩
      · exact hw₀_eq0
      · exact hw₀_eq1
      · exact hw₁_eq

  have hΘ_core : ∀ w ∈ cubeBox316,
      max (|w 0|) (|w 1|) ≤ 1 / 2 ↔ Θ_disk w ∈ tubeModelCore r_in' r_out' := by
    intro w hw
    obtain ⟨hw0, hw1, hw2⟩ := hBoxCoord hw
    rw [max_le_iff, hCoreChar (Θ_disk w) (hΘ_maps w hw)]
    have hc0 := ((hCurve (w 2) hw2).2.2.2 (w 0) hw0).2.1
    have hc1 := (hThr₂ (w 1) hw1).2.2.1
    change (|w 0| ≤ 1 / 2 ∧ |w 1| ≤ 1 / 2) ↔
      (r_in' ≤ g₂ (w 1) ∧ g₂ (w 1) ≤ r_out' ∧
        (g₀ (w 0, w 2) ≤ 0 ∨ 9 / 32 ≤ |g₁ (w 0, w 2)|))
    rw [hc0, hc1]
    tauto

  refine ⟨Θ_disk, ?_, ?_, hImg_Θ, hΘ_rad, ?_, hΘ_core, ?_, ?_⟩
  
  · exact hGPA_mk cubeBox316 [H₀] _ _ _ hPart_box hGPA₀ hGPA₁ hGPA₂

  
  · intro w₁ hw₁ w₂ hw₂ hEq
    obtain ⟨hw10, hw11, hw12⟩ := hBoxCoord hw₁
    obtain ⟨hw20, hw21, _⟩ := hBoxCoord hw₂
    have hm_eq : w₁ 2 = w₂ 2 := by
      rw [← hΘ_rad w₁ hw₁, ← hΘ_rad w₂ hw₂, hEq]
    have h1_eq : w₁ 1 = w₂ 1 :=
      hInj₂ hw11 hw21 (congrArg (fun u : R3 => u 2) hEq)
    have h0_eq : w₁ 0 = w₂ 0 := by
      have h0 : g₀ (w₁ 0, w₁ 2) = g₀ (w₂ 0, w₁ 2) := by
        have := congrArg (fun u : R3 => u 0) hEq
        change g₀ (w₁ 0, w₁ 2) = g₀ (w₂ 0, w₂ 2) at this
        rwa [← hm_eq] at this
      have h1 : g₁ (w₁ 0, w₁ 2) = g₁ (w₂ 0, w₁ 2) := by
        have := congrArg (fun u : R3 => u 1) hEq
        change g₁ (w₁ 0, w₁ 2) = g₁ (w₂ 0, w₂ 2) at this
        rwa [← hm_eq] at this
      exact (hCurve (w₁ 2) hw12).2.1 hw10 hw20 (Prod.ext h0 h1)
    exact hR3_ext h0_eq h1_eq hm_eq

  
  · intro w hw h38
    obtain ⟨hw0, hw1, hw2⟩ := hBoxCoord hw
    refine hColChar (Θ_disk w) (hΘ_maps w hw) ?_
    change g₂ (w 1) ≤ r_in ∨ r_out ≤ g₂ (w 1) ∨
      (0 ≤ g₀ (w 0, w 2) ∧ |g₁ (w 0, w 2)| ≤ 5 / 16)
    rcases le_max_iff.mp h38 with h0 | h1
    · exact Or.inr (Or.inr (((hCurve (w 2) hw2).2.2.2 (w 0) hw0).1 h0))
    · rcases le_abs.mp h1 with h1_pos | h1_neg
      · exact Or.inr (Or.inl ((hThr₂ (w 1) hw1).2.1 h1_pos))
      · exact Or.inl ((hThr₂ (w 1) hw1).1 (by linarith))

  
  · intro w hw
    obtain ⟨hw0, hw1, hw2⟩ := hBoxCoord hw
    rw [hRimChar (Θ_disk w) (hΘ_maps w hw)]
    have hw0_abs : |w 0| ≤ 1 := le_trans (le_max_left _ _) hw.1
    have hw1_abs : |w 1| ≤ 1 := le_trans (le_max_right _ _) hw.1
    have hMax1 : max (|w 0|) (|w 1|) = 1 ↔ (|w 1| = 1 ∨ |w 0| = 1) := by
      constructor
      · intro h
        rcases max_choice (|w 0|) (|w 1|) with hc | hc
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      · rintro (h1 | h0)
        · exact le_antisymm hw.1 (by rw [← h1]; exact le_max_right _ _)
        · exact le_antisymm hw.1 (by rw [← h0]; exact le_max_left _ _)
    have hr0 := ((hCurve (w 2) hw2).2.2.2 (w 0) hw0).2.2.2
    have hr1 := (hThr₂ (w 1) hw1).2.2.2.2
    change max (|w 0|) (|w 1|) = 1 ↔
      (g₂ (w 1) = 1 / 2 ∨ g₂ (w 1) = 1 / 4 ∨
        (0 ≤ g₀ (w 0, w 2) ∧ |g₁ (w 0, w 2)| ≤ 1 / 4))
    rw [hMax1, hr1, hr0, or_assoc]

  
  · rw [hStripChar]
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨hu_disk, hrad_lt, hu_core, hrel⟩
      have hu_img : u ∈ Θ_disk '' cubeBox316 := by rwa [hImg_Θ]
      rcases hu_img with ⟨w, hw, rfl⟩
      obtain ⟨hw0, hw1, hw2⟩ := hBoxCoord hw
      have hw_le_half : max (|w 0|) (|w 1|) ≤ 1 / 2 := (hΘ_core w hw).mpr hu_core
      have hw2_lt : |w 2| < 1 / 16 := by
        rwa [hΘ_rad w hw] at hrad_lt
      have hw_eq_half : max (|w 0|) (|w 1|) = 1 / 2 := by
        change g₂ (w 1) = r_in' ∨ g₂ (w 1) = r_out' ∨
          (0 < g₀ (w 0, w 2) ∧ |g₁ (w 0, w 2)| = 9 / 32) at hrel
        rcases hrel with hr1 | hr2 | hr0
        · have h1 : |w 1| = 1 / 2 := ((hThr₂ (w 1) hw1).2.2.2.1).mpr (Or.inl hr1)
          exact le_antisymm hw_le_half (by rw [← h1]; exact le_max_right _ _)
        · have h1 : |w 1| = 1 / 2 := ((hThr₂ (w 1) hw1).2.2.2.1).mpr (Or.inr hr2)
          exact le_antisymm hw_le_half (by rw [← h1]; exact le_max_right _ _)
        · have h0 : |w 0| = 1 / 2 := (((hCurve (w 2) hw2).2.2.2 (w 0) hw0).2.2.1).mpr hr0
          exact le_antisymm hw_le_half (by rw [← h0]; exact le_max_left _ _)
      let z : R3 := BraidClosure.mkR3 (2 * w 0) (2 * w 1) (w 2)
      have hz_strip : z ∈ cylStrip116 := by
        refine ⟨?_, hw2_lt⟩
        change max (|2 * w 0|) (|2 * w 1|) = 1
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), hw_eq_half]
        ring
      have hz_half : BraidClosure.mkR3 (z 0 / 2) (z 1 / 2) (z 2) = w := by
        apply hR3_ext
        · change (2 * w 0) / 2 = w 0; ring
        · change (2 * w 1) / 2 = w 1; ring
        · rfl
      exact ⟨z, hz_strip, by rw [hz_half]⟩
    · rintro ⟨z, hz, rfl⟩
      let w : R3 := BraidClosure.mkR3 (z 0 / 2) (z 1 / 2) (z 2)
      have hw_max : max (|w 0|) (|w 1|) = 1 / 2 := by
        change max (|z 0 / 2|) (|z 1 / 2|) = 1 / 2
        have h0 : |z 0 / 2| = (1 / 2) * |z 0| := by
          rw [show z 0 / 2 = (1 / 2) * z 0 by ring, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have h1 : |z 1 / 2| = (1 / 2) * |z 1| := by
          rw [show z 1 / 2 = (1 / 2) * z 1 by ring, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        rw [h0, h1, ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), hz.1]
        ring
      have hw_box : w ∈ cubeBox316 := ⟨by linarith, by change |z 2| ≤ 3 / 16; linarith [hz.2]⟩
      obtain ⟨hw0, hw1, hw2⟩ := hBoxCoord hw_box
      refine ⟨hΘ_maps w hw_box, ?_, (hΘ_core w hw_box).mp (le_of_eq hw_max), ?_⟩
      · rw [hΘ_rad w hw_box]
        exact hz.2
      · change g₂ (w 1) = r_in' ∨ g₂ (w 1) = r_out' ∨
          (0 < g₀ (w 0, w 2) ∧ |g₁ (w 0, w 2)| = 9 / 32)
        rcases max_choice (|w 0|) (|w 1|) with hc | hc
        · have h0 : |w 0| = 1 / 2 := by linarith
          exact Or.inr (Or.inr ((((hCurve (w 2) hw2).2.2.2 (w 0) hw0).2.2.1).mp h0))
        · have h1 : |w 1| = 1 / 2 := by linarith
          rcases ((hThr₂ (w 1) hw1).2.2.2.1).mp h1 with hr1 | hr2
          · exact Or.inl hr1
          · exact Or.inr (Or.inl hr2)


theorem core_rel_bdry_half_cube_charts (hPAOpen : PAOpenAndSubPartitionProp)
    (hGPA_aff : ∀ (w : R3) (c : ℝ), IsGlobalPA (fun x => inner ℝ w x + c))
    (hGPA_smul : ∀ (a : ℝ) (f : R3 → ℝ), IsGlobalPA f → IsGlobalPA (fun x => a * f x))
    (hGPA_ops : ∀ f g : R3 → ℝ, IsGlobalPA f → IsGlobalPA g →
      IsGlobalPA (fun x => f x + g x) ∧
      IsGlobalPA (fun x => f x - g x) ∧
      IsGlobalPA (fun x => max (f x) (g x)) ∧
      IsGlobalPA (fun x => min (f x) (g x)))
    (hGPA_mk : ∀ (X : Set R3) (cells_X : List PolyCell3) (f₀ f₁ f₂ : R3 → ℝ),
      IsPolyCellPartition X cells_X →
      IsGlobalPA f₀ → IsGlobalPA f₁ → IsGlobalPA f₂ →
      IsPiecewiseAffineMapOn X (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)))
    (r_in r_out : ℝ)
    (hr_in : r_in ∈ Set.Ioo (1 / 4 : ℝ) (9 / 32))
    (hr_out : r_out ∈ Set.Ioo (15 / 32 : ℝ) (1 / 2)) :
    let r_in' : ℝ := (1 / 4 + r_in) / 2
    let r_out' : ℝ := (r_out + 1 / 2) / 2
    ∀ u_star ∈ tubeModelCoreRelBdry r_in' r_out',
      ∃ (K : Set R3) (ψ ψ_inv : R3 → R3),
        IsCompact K ∧
        K ⊆ interior (tubeCollarSet r_in r_out) ∧
        u_star ∈ interior K ∧
        IsPLHomeoOn (closedCube3 1) K ψ ψ_inv ∧
        K ∩ tubeModelCore r_in' r_out' = ψ '' {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} :=
by
  dsimp only
  let r_in' : ℝ := (1 / 4 + r_in) / 2
  let r_out' : ℝ := (r_out + 1 / 2) / 2
  change ∀ u_star ∈ tubeModelCoreRelBdry r_in' r_out',
    ∃ (K : Set R3) (ψ ψ_inv : R3 → R3),
      IsCompact K ∧
      K ⊆ interior (tubeCollarSet r_in r_out) ∧
      u_star ∈ interior K ∧
      IsPLHomeoOn (closedCube3 1) K ψ ψ_inv ∧
      K ∩ tubeModelCore r_in' r_out' = ψ '' {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}

  
  
  
  have hR3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]
  have hZeroCoord : ∀ i : Fin 3, (0 : R3) i = 0 := fun _ => rfl
  have hInnerMk : ∀ (a b c : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 a b c) x = a * x 0 + b * x 1 + c * x 2 := by
    intro a b c x
    simp [PiLp.inner_apply, Fin.sum_univ_three, BraidClosure.mkR3]
    ring

  have hGPA_const : ∀ c : ℝ, IsGlobalPA (fun _ : R3 => c) := by
    intro c
    have h := hGPA_aff 0 c
    have hEq : (fun x : R3 => inner ℝ (0 : R3) x + c) = (fun _ : R3 => c) := by
      funext x; rw [inner_zero_left, zero_add]
    rwa [hEq] at h
  have hGPA_coord0 : IsGlobalPA (fun x : R3 => x 0) := by
    have h := hGPA_aff (BraidClosure.mkR3 1 0 0) 0
    have hEq : (fun x : R3 => inner ℝ (BraidClosure.mkR3 1 0 0) x + 0) = (fun x : R3 => x 0) := by
      funext x; rw [hInnerMk]; ring
    rwa [hEq] at h
  have hGPA_coord1 : IsGlobalPA (fun x : R3 => x 1) := by
    have h := hGPA_aff (BraidClosure.mkR3 0 1 0) 0
    have hEq : (fun x : R3 => inner ℝ (BraidClosure.mkR3 0 1 0) x + 0) = (fun x : R3 => x 1) := by
      funext x; rw [hInnerMk]; ring
    rwa [hEq] at h
  have hGPA_coord2 : IsGlobalPA (fun x : R3 => x 2) := by
    have h := hGPA_aff (BraidClosure.mkR3 0 0 1) 0
    have hEq : (fun x : R3 => inner ℝ (BraidClosure.mkR3 0 0 1) x + 0) = (fun x : R3 => x 2) := by
      funext x; rw [hInnerMk]; ring
    rwa [hEq] at h
  have hGPA_neg : ∀ {f : R3 → ℝ}, IsGlobalPA f → IsGlobalPA (fun x => -f x) := by
    intro f hf
    have h := hGPA_smul (-1) f hf
    have hEq : (fun x : R3 => (-1 : ℝ) * f x) = (fun x : R3 => -f x) := by
      funext x; ring
    rwa [hEq] at h
  have hGPA_add : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g → IsGlobalPA (fun x => f x + g x) :=
    fun hf hg => (hGPA_ops _ _ hf hg).1
  have hGPA_sub : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g → IsGlobalPA (fun x => f x - g x) :=
    fun hf hg => (hGPA_ops _ _ hf hg).2.1
  have hGPA_max : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g → IsGlobalPA (fun x => max (f x) (g x)) :=
    fun hf hg => (hGPA_ops _ _ hf hg).2.2.1
  have hGPA_min : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g → IsGlobalPA (fun x => min (f x) (g x)) :=
    fun hf hg => (hGPA_ops _ _ hf hg).2.2.2

  let seg01 : ℝ → ℝ → ℝ → ℝ := fun x a b => max 0 (min 1 ((b - a)⁻¹ * (x - a)))
  let fwdMin : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun α β a₀ b₀ a₁ b₁ =>
    min (a₀ + (a₁ - a₀) * β + (b₁ - a₁) * α) (a₀ + (b₀ - a₀) * α + (b₁ - b₀) * β)

  have hGPA_seg01 : ∀ (a b : ℝ) {f : R3 → ℝ}, IsGlobalPA f →
      IsGlobalPA (fun x => seg01 (f x) a b) := by
    intro a b f hf
    exact hGPA_max (hGPA_const 0)
      (hGPA_min (hGPA_const 1) (hGPA_smul (b - a)⁻¹ _ (hGPA_sub hf (hGPA_const a))))
  have hGPA_fwdMin : ∀ (a₀ b₀ a₁ b₁ : ℝ) {f_α f_β : R3 → ℝ},
      IsGlobalPA f_α → IsGlobalPA f_β →
      IsGlobalPA (fun x => fwdMin (f_α x) (f_β x) a₀ b₀ a₁ b₁) := by
    intro a₀ b₀ a₁ b₁ f_α f_β hα hβ
    exact hGPA_min
      (hGPA_add (hGPA_add (hGPA_const a₀) (hGPA_smul (a₁ - a₀) _ hβ)) (hGPA_smul (b₁ - a₁) _ hα))
      (hGPA_add (hGPA_add (hGPA_const a₀) (hGPA_smul (b₀ - a₀) _ hα)) (hGPA_smul (b₁ - b₀) _ hβ))

  have hSeg_Icc : ∀ x a b : ℝ, seg01 x a b ∈ Set.Icc (0 : ℝ) 1 := by
    intro x a b
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hSeg_zero : ∀ {x a b : ℝ}, a < b → x ≤ a → seg01 x a b = 0 := by
    intro x a b hab hx
    have hle : (b - a)⁻¹ * (x - a) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (by linarith)) (by linarith)
    dsimp only [seg01]
    rw [min_eq_right (by linarith), max_eq_left hle]
  have hSeg_one : ∀ {x a b : ℝ}, a < b → b ≤ x → seg01 x a b = 1 := by
    intro x a b hab hx
    have hpos : 0 < b - a := by linarith
    have hge : 1 ≤ (b - a)⁻¹ * (x - a) := by
      rw [← inv_mul_cancel₀ (ne_of_gt hpos)]
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (le_of_lt hpos))
    dsimp only [seg01]
    rw [min_eq_left hge, max_eq_right (by norm_num)]
  have hSeg_lin : ∀ {x a b : ℝ}, a < b → x ∈ Set.Icc a b →
      seg01 x a b = (b - a)⁻¹ * (x - a) := by
    intro x a b hab hx
    have hpos : 0 < b - a := by linarith
    have h0 : 0 ≤ (b - a)⁻¹ * (x - a) :=
      mul_nonneg (inv_nonneg.mpr (le_of_lt hpos)) (by linarith [hx.1])
    have h1 : (b - a)⁻¹ * (x - a) ≤ 1 := by
      rw [← inv_mul_cancel₀ (ne_of_gt hpos)]
      exact mul_le_mul_of_nonneg_left (by linarith [hx.2]) (inv_nonneg.mpr (le_of_lt hpos))
    dsimp only [seg01]
    rw [min_eq_right h1, max_eq_right h0]
  have hSeg_pos : ∀ {x a b : ℝ}, a < b → a < x → 0 < seg01 x a b := by
    intro x a b hab hx
    have h : 0 < (b - a)⁻¹ * (x - a) :=
      mul_pos (inv_pos.mpr (by linarith)) (by linarith)
    exact lt_max_of_lt_right (lt_min zero_lt_one h)
  have hSeg_lt_one : ∀ {x a b : ℝ}, a < b → x < b → seg01 x a b < 1 := by
    intro x a b hab hx
    have hpos : 0 < b - a := by linarith
    have h : (b - a)⁻¹ * (x - a) < 1 := by
      rw [← inv_mul_cancel₀ (ne_of_gt hpos)]
      exact mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hpos)
    exact max_lt zero_lt_one (min_lt_of_right_lt h)
  have hSeg_mono : ∀ {a b : ℝ}, a < b → Monotone (fun x => seg01 x a b) := by
    intro a b hab x₁ x₂ hle
    have h : (b - a)⁻¹ * (x₁ - a) ≤ (b - a)⁻¹ * (x₂ - a) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (by linarith))
    exact max_le_max_left 0 (min_le_min_left 1 h)
  have hSeg_strictMonoOn : ∀ {a b : ℝ}, a < b →
      StrictMonoOn (fun x => seg01 x a b) (Set.Icc a b) := by
    intro a b hab x₁ hx₁ x₂ hx₂ hlt
    dsimp only
    rw [hSeg_lin hab hx₁, hSeg_lin hab hx₂]
    exact mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr (by linarith))
  have hSeg_cont : ∀ a b : ℝ, Continuous (fun x => seg01 x a b) := by
    intro a b
    exact continuous_const.max
      (continuous_const.min (continuous_const.mul (continuous_id.sub continuous_const)))
  have hSeg_eq_of_lt : ∀ {x₁ x₂ a b : ℝ}, a < b → x₁ < x₂ →
      seg01 x₁ a b = seg01 x₂ a b → x₂ ≤ a ∨ b ≤ x₁ := by
    intro x₁ x₂ a b hab hlt hEq
    rcases le_or_gt x₂ a with hx₂a | hax₂
    · exact Or.inl hx₂a
    · rcases le_or_gt b x₁ with hbx₁ | hx₁b
      · exact Or.inr hbx₁
      · exfalso
        rcases le_or_gt x₁ a with hx₁a | hax₁
        · have h0 := hSeg_zero hab hx₁a
          have hp := hSeg_pos hab hax₂
          linarith
        · rcases le_or_gt b x₂ with hbx₂ | hx₂b
          · have hlt1 := hSeg_lt_one hab hx₁b
            have h1 := hSeg_one hab hbx₂
            linarith
          · have hsm := hSeg_strictMonoOn hab ⟨le_of_lt hax₁, le_of_lt hx₁b⟩
              ⟨le_of_lt hax₂, le_of_lt hx₂b⟩ hlt
            dsimp only at hsm
            linarith

  have hFwd_strictMono : ∀ {a₀ b₀ a₁ b₁ : ℝ} (β : ℝ), a₀ < b₀ → a₁ < b₁ →
      StrictMono (fun α => fwdMin α β a₀ b₀ a₁ b₁) := by
    intro a₀ b₀ a₁ b₁ β hab₀ hab₁ α₁ α₂ hlt
    dsimp only [fwdMin]
    exact lt_min
      (lt_of_le_of_lt (min_le_left _ _) (by nlinarith))
      (lt_of_le_of_lt (min_le_right _ _) (by nlinarith))
  have hFwd_cont : ∀ (β a₀ b₀ a₁ b₁ : ℝ),
      Continuous (fun α => fwdMin α β a₀ b₀ a₁ b₁) := by
    intro β a₀ b₀ a₁ b₁
    exact (continuous_const.add (continuous_const.mul continuous_id)).min
      ((continuous_const.add (continuous_const.mul continuous_id)).add continuous_const)
  have hFwd_zero : ∀ {β a₀ b₀ a₁ b₁ : ℝ}, b₀ - a₀ ≤ b₁ - a₁ → β ∈ Set.Icc (0 : ℝ) 1 →
      fwdMin 0 β a₀ b₀ a₁ b₁ = (1 - β) * a₀ + β * a₁ := by
    intro β a₀ b₀ a₁ b₁ hdiff hβ
    dsimp only [fwdMin]
    rw [min_eq_left (by nlinarith [hβ.1])]
    ring
  have hFwd_one : ∀ {β a₀ b₀ a₁ b₁ : ℝ}, b₀ - a₀ ≤ b₁ - a₁ → β ∈ Set.Icc (0 : ℝ) 1 →
      fwdMin 1 β a₀ b₀ a₁ b₁ = (1 - β) * b₀ + β * b₁ := by
    intro β a₀ b₀ a₁ b₁ hdiff hβ
    dsimp only [fwdMin]
    rw [min_eq_right (by nlinarith [hβ.2])]
    ring

  
  
  
  let β_r : ℝ → ℝ := fun r => (8 / 3 : ℝ) * (r - 3 / 16)
  let Φ_r : ℝ → ℝ → ℝ := fun α r =>
    fwdMin α (β_r r) (-(3 / 16)) (3 / 16) (-(9 / 16)) (9 / 16)
  let q1_fn : ℝ → ℝ → ℝ := fun t r =>
    -Φ_r (seg01 t (-(1 / 3)) (1 / 3)) r
  let w2_fn : ℝ → ℝ → ℝ := fun t r =>
    r - Φ_r (seg01 t (-1) (-(1 / 3))) r + Φ_r (seg01 t (1 / 3) 1) r

  have hGPA_cstrip : ∀ {f_t f_r : R3 → ℝ}, IsGlobalPA f_t → IsGlobalPA f_r →
      IsGlobalPA (fun x => q1_fn (f_t x) (f_r x)) ∧
      IsGlobalPA (fun x => w2_fn (f_t x) (f_r x)) := by
    intro f_t f_r hft hfr
    have hβ : IsGlobalPA (fun x => β_r (f_r x)) :=
      hGPA_smul (8 / 3) _ (hGPA_sub hfr (hGPA_const (3 / 16)))
    refine ⟨hGPA_neg (hGPA_fwdMin _ _ _ _ (hGPA_seg01 _ _ hft) hβ), ?_⟩
    exact hGPA_add
      (hGPA_sub hfr (hGPA_fwdMin _ _ _ _ (hGPA_seg01 _ _ hft) hβ))
      (hGPA_fwdMin _ _ _ _ (hGPA_seg01 _ _ hft) hβ)

  have hΦr_zero : ∀ {r : ℝ}, r ∈ Set.Icc (3 / 16 : ℝ) (9 / 16) → Φ_r 0 r = -r := by
    intro r hr
    have hβ : β_r r ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [β_r]; linarith [hr.1], by dsimp [β_r]; linarith [hr.2]⟩
    dsimp only [Φ_r]
    rw [hFwd_zero (by norm_num) hβ]
    dsimp only [β_r]; ring
  have hΦr_one : ∀ {r : ℝ}, r ∈ Set.Icc (3 / 16 : ℝ) (9 / 16) → Φ_r 1 r = r := by
    intro r hr
    have hβ : β_r r ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [β_r]; linarith [hr.1], by dsimp [β_r]; linarith [hr.2]⟩
    dsimp only [Φ_r]
    rw [hFwd_one (by norm_num) hβ]
    dsimp only [β_r]; ring
  have hΦr_sm : ∀ r : ℝ, StrictMono (fun α => Φ_r α r) :=
    fun r => hFwd_strictMono (β_r r) (by norm_num) (by norm_num)
  have hΦr_abs : ∀ {α r : ℝ}, α ∈ Set.Icc (0 : ℝ) 1 → r ∈ Set.Icc (3 / 16 : ℝ) (9 / 16) →
      |Φ_r α r| ≤ r := by
    intro α r hα hr
    have hlo : -r ≤ Φ_r α r := calc
      -r = Φ_r 0 r := (hΦr_zero hr).symm
      _ ≤ Φ_r α r := (hΦr_sm r).monotone hα.1
    have hhi : Φ_r α r ≤ r := calc
      Φ_r α r ≤ Φ_r 1 r := (hΦr_sm r).monotone hα.2
      _ = r := hΦr_one hr
    exact abs_le.mpr ⟨hlo, hhi⟩

  have hcS_leg0 : ∀ {t r : ℝ}, t ≤ -(1 / 3) → r ∈ Set.Icc (3 / 16 : ℝ) (9 / 16) →
      q1_fn t r = r ∧ w2_fn t r = -Φ_r (seg01 t (-1) (-(1 / 3))) r := by
    intro t r ht hr
    dsimp only [q1_fn, w2_fn]
    rw [hSeg_zero (by norm_num) ht, hSeg_zero (by norm_num) (by linarith : t ≤ 1 / 3), hΦr_zero hr]
    exact ⟨by ring, by ring⟩
  have hcS_leg1 : ∀ {t r : ℝ}, t ∈ Set.Icc (-(1 / 3 : ℝ)) (1 / 3) →
      r ∈ Set.Icc (3 / 16 : ℝ) (9 / 16) →
      q1_fn t r = -Φ_r (seg01 t (-(1 / 3)) (1 / 3)) r ∧ w2_fn t r = -r := by
    intro t r ht hr
    dsimp only [q1_fn, w2_fn]
    rw [hSeg_one (by norm_num) ht.1, hSeg_zero (by norm_num) ht.2, hΦr_one hr, hΦr_zero hr]
    exact ⟨rfl, by ring⟩
  have hcS_leg2 : ∀ {t r : ℝ}, 1 / 3 ≤ t → r ∈ Set.Icc (3 / 16 : ℝ) (9 / 16) →
      q1_fn t r = -r ∧ w2_fn t r = Φ_r (seg01 t (1 / 3) 1) r := by
    intro t r ht hr
    dsimp only [q1_fn, w2_fn]
    rw [hSeg_one (by norm_num) (by linarith : -(1 / 3 : ℝ) ≤ t),
      hSeg_one (by norm_num) ht, hΦr_one hr]
    exact ⟨rfl, by ring⟩

  have hcS_max : ∀ {t r : ℝ}, t ∈ Set.Icc (-1 : ℝ) 1 → r ∈ Set.Icc (3 / 16 : ℝ) (9 / 16) →
      max (|q1_fn t r|) (|w2_fn t r|) = r := by
    intro t r _ hr
    have hr_pos : 0 ≤ r := by linarith [hr.1]
    rcases le_total t (-(1 / 3)) with ht0 | ht0
    · obtain ⟨hq, hw⟩ := hcS_leg0 ht0 hr
      rw [hq, hw, abs_of_nonneg hr_pos, abs_neg]
      exact max_eq_left (hΦr_abs (hSeg_Icc _ _ _) hr)
    · rcases le_total t (1 / 3) with ht1 | ht2
      · obtain ⟨hq, hw⟩ := hcS_leg1 ⟨ht0, ht1⟩ hr
        rw [hq, hw, abs_neg, abs_neg, abs_of_nonneg hr_pos]
        exact max_eq_right (hΦr_abs (hSeg_Icc _ _ _) hr)
      · obtain ⟨hq, hw⟩ := hcS_leg2 ht2 hr
        rw [hq, hw, abs_neg, abs_of_nonneg hr_pos]
        exact max_eq_left (hΦr_abs (hSeg_Icc _ _ _) hr)

  have hcS_ne_of_lt : ∀ {t₁ t₂ r : ℝ}, -1 ≤ t₁ → t₁ < t₂ → t₂ ≤ 1 →
      r ∈ Set.Icc (3 / 16 : ℝ) (9 / 16) →
      ¬ (q1_fn t₁ r = q1_fn t₂ r ∧ w2_fn t₁ r = w2_fn t₂ r) := by
    intro t₁ t₂ r ht₁ hlt ht₂ hr ⟨hq, hw⟩
    have hΦeq : Φ_r (seg01 t₁ (-(1 / 3)) (1 / 3)) r = Φ_r (seg01 t₂ (-(1 / 3)) (1 / 3)) r := by
      dsimp only [q1_fn] at hq; linarith
    have hSegEq : seg01 t₁ (-(1 / 3)) (1 / 3) = seg01 t₂ (-(1 / 3)) (1 / 3) :=
      (hΦr_sm r).injective hΦeq
    rcases hSeg_eq_of_lt (by norm_num) hlt hSegEq with ht₂_lo | ht₁_hi
    · rw [(hcS_leg0 (by linarith) hr).2, (hcS_leg0 ht₂_lo hr).2] at hw
      have hlt_seg := hSeg_strictMonoOn (by norm_num : (-1 : ℝ) < -(1 / 3))
        ⟨ht₁, by linarith⟩ ⟨by linarith, ht₂_lo⟩ hlt
      have hlt_Φ := hΦr_sm r hlt_seg
      linarith
    · rw [(hcS_leg2 ht₁_hi hr).2, (hcS_leg2 (by linarith) hr).2] at hw
      have hlt_seg := hSeg_strictMonoOn (by norm_num : (1 / 3 : ℝ) < 1)
        ⟨ht₁_hi, by linarith⟩ ⟨by linarith, ht₂⟩ hlt
      have hlt_Φ := hΦr_sm r hlt_seg
      linarith

  have hcS_inj : ∀ {r : ℝ}, r ∈ Set.Icc (3 / 16 : ℝ) (9 / 16) →
      Set.InjOn (fun t => (q1_fn t r, w2_fn t r)) (Set.Icc (-1 : ℝ) 1) := by
    intro r hr t₁ ht₁ t₂ ht₂ hEq
    have hPair : q1_fn t₁ r = q1_fn t₂ r ∧ w2_fn t₁ r = w2_fn t₂ r := Prod.mk.inj hEq
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact False.elim (hcS_ne_of_lt ht₁.1 hlt ht₂.2 hr hPair)
    · rfl
    · exact False.elim (hcS_ne_of_lt ht₂.1 hgt ht₁.2 hr ⟨hPair.1.symm, hPair.2.symm⟩)

  have hcS_cont_q1 : ∀ r : ℝ, Continuous (fun t => q1_fn t r) := fun r =>
    ((hFwd_cont _ _ _ _ _).comp (hSeg_cont _ _)).neg
  have hcS_cont_w2 : ∀ r : ℝ, Continuous (fun t => w2_fn t r) := fun r =>
    (continuous_const.sub ((hFwd_cont _ _ _ _ _).comp (hSeg_cont _ _))).add
      ((hFwd_cont _ _ _ _ _).comp (hSeg_cont _ _))

  have hcS_surj : ∀ {r q1 w2 : ℝ}, r ∈ Set.Icc (3 / 16 : ℝ) (9 / 16) →
      max (|q1|) (|w2|) = r → w2 ≤ 0 →
      ∃ t_star ∈ Set.Ioo (-1 : ℝ) 1, q1_fn t_star r = q1 ∧ w2_fn t_star r = w2 := by
    intro r q1 w2 hr hmax hw2_nonpos
    have hr_pos : 0 < r := by linarith [hr.1]
    have hq1_abs : |q1| ≤ r := by rw [← hmax]; exact le_max_left _ _
    have hw2_abs : |w2| ≤ r := by rw [← hmax]; exact le_max_right _ _
    have hw2_bounds : -r ≤ w2 ∧ w2 ≤ r := abs_le.mp hw2_abs
    by_cases hq_pos : q1 = r
    · have hw_m1 : w2_fn (-1) r = r := by
        rw [(hcS_leg0 (by norm_num) hr).2, hSeg_zero (by norm_num) le_rfl, hΦr_zero hr, neg_neg]
      have hw_m13 : w2_fn (-(1 / 3)) r = -r := by
        rw [(hcS_leg0 le_rfl hr).2, hSeg_one (by norm_num) le_rfl, hΦr_one hr]
      have hmem : w2 ∈ Set.Icc (w2_fn (-(1 / 3)) r) (w2_fn (-1) r) := by
        rw [hw_m13, hw_m1]; exact hw2_bounds
      obtain ⟨t_star, ht_star, hwt⟩ :=
        intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ -(1 / 3))
          (hcS_cont_w2 r).continuousOn hmem
      dsimp only at hwt
      have hne : t_star ≠ -1 := by
        intro hEq; rw [hEq, hw_m1] at hwt; linarith
      exact ⟨t_star, ⟨lt_of_le_of_ne ht_star.1 hne.symm, by linarith [ht_star.2]⟩,
        (hcS_leg0 ht_star.2 hr).1.trans hq_pos.symm, hwt⟩
    · by_cases hq_neg : q1 = -r
      · have hw_13 : w2_fn (1 / 3) r = -r := by
          rw [(hcS_leg2 le_rfl hr).2, hSeg_zero (by norm_num) le_rfl, hΦr_zero hr]
        have hw_1 : w2_fn 1 r = r := by
          rw [(hcS_leg2 (by norm_num) hr).2, hSeg_one (by norm_num) le_rfl, hΦr_one hr]
        have hmem : w2 ∈ Set.Icc (w2_fn (1 / 3) r) (w2_fn 1 r) := by
          rw [hw_13, hw_1]; exact hw2_bounds
        obtain ⟨t_star, ht_star, hwt⟩ :=
          intermediate_value_Icc (by norm_num : (1 / 3 : ℝ) ≤ 1)
            (hcS_cont_w2 r).continuousOn hmem
        dsimp only at hwt
        have hne : t_star ≠ 1 := by
          intro hEq; rw [hEq, hw_1] at hwt; linarith
        exact ⟨t_star, ⟨by linarith [ht_star.1], lt_of_le_of_ne ht_star.2 hne⟩,
          (hcS_leg2 ht_star.1 hr).1.trans hq_neg.symm, hwt⟩
      · have hq1_lt : |q1| < r := by
          refine lt_of_le_of_ne hq1_abs ?_
          intro hEq
          rcases eq_or_eq_neg_of_abs_eq hEq with h1 | h2
          · exact hq_pos h1
          · exact hq_neg h2
        have hw2_abs_eq : |w2| = r := by
          rcases max_choice (|q1|) (|w2|) with hm | hm
          · rw [hm] at hmax; linarith
          · exact hm.symm.trans hmax
        have hw2_eq : w2 = -r := by
          rw [abs_of_nonpos hw2_nonpos] at hw2_abs_eq; linarith
        have hq_m13 : q1_fn (-(1 / 3)) r = r := (hcS_leg0 le_rfl hr).1
        have hq_13 : q1_fn (1 / 3) r = -r := (hcS_leg2 le_rfl hr).1
        have hmem : q1 ∈ Set.Icc (q1_fn (1 / 3) r) (q1_fn (-(1 / 3)) r) := by
          rw [hq_13, hq_m13]; exact abs_le.mp hq1_abs
        obtain ⟨t_star, ht_star, hqt⟩ :=
          intermediate_value_Icc' (by norm_num : (-(1 / 3 : ℝ)) ≤ 1 / 3)
            (hcS_cont_q1 r).continuousOn hmem
        dsimp only at hqt
        exact ⟨t_star, ⟨by linarith [ht_star.1], by linarith [ht_star.2]⟩,
          hqt, (hcS_leg1 ht_star hr).2.trans hw2_eq.symm⟩

  
  
  
  let β_M : ℝ → ℝ := fun M => (8 / 9 : ℝ) * (M - 23 / 16)
  let Φ_M : ℝ → ℝ → ℝ := fun α M =>
    fwdMin α (β_M M) (-(23 / 16)) (23 / 16) (-(41 / 16)) (41 / 16)
  let Ψ_pos : ℝ → ℝ → ℝ := fun α M =>
    fwdMin α (β_M M) (19 / 64) (23 / 16) (19 / 64) (41 / 16)
  let Ψ_neg : ℝ → ℝ → ℝ := fun α M =>
    fwdMin α (β_M M) (-(23 / 16)) (-(19 / 64)) (-(41 / 16)) (-(19 / 64))
  let u0_fn : ℝ → ℝ → ℝ := fun s M =>
    M - Φ_M (seg01 s (-(3 / 8)) (-(1 / 8))) M + Φ_M (seg01 s (1 / 8) (3 / 8)) M
  let u1_fn : ℝ → ℝ → ℝ := fun s M =>
    -(1 / 32) + (1 / 32) * seg01 s (-1) (-(1 / 2)) +
      Ψ_pos (seg01 s (-(1 / 2)) (-(3 / 8))) M -
      Φ_M (seg01 s (-(1 / 8)) (1 / 8)) M +
      Ψ_neg (seg01 s (3 / 8) (1 / 2)) M +
      (1 / 32) * seg01 s (1 / 2) 1

  have hGPA_lon : ∀ {f_s f_M : R3 → ℝ}, IsGlobalPA f_s → IsGlobalPA f_M →
      IsGlobalPA (fun x => u0_fn (f_s x) (f_M x)) ∧
      IsGlobalPA (fun x => u1_fn (f_s x) (f_M x)) := by
    intro f_s f_M hfs hfM
    have hβ : IsGlobalPA (fun x => β_M (f_M x)) :=
      hGPA_smul (8 / 9) _ (hGPA_sub hfM (hGPA_const (23 / 16)))
    refine ⟨hGPA_add
      (hGPA_sub hfM (hGPA_fwdMin _ _ _ _ (hGPA_seg01 _ _ hfs) hβ))
      (hGPA_fwdMin _ _ _ _ (hGPA_seg01 _ _ hfs) hβ), ?_⟩
    exact hGPA_add
      (hGPA_add
        (hGPA_sub
          (hGPA_add
            (hGPA_add (hGPA_const (-(1 / 32))) (hGPA_smul (1 / 32) _ (hGPA_seg01 _ _ hfs)))
            (hGPA_fwdMin _ _ _ _ (hGPA_seg01 _ _ hfs) hβ))
          (hGPA_fwdMin _ _ _ _ (hGPA_seg01 _ _ hfs) hβ))
        (hGPA_fwdMin _ _ _ _ (hGPA_seg01 _ _ hfs) hβ))
      (hGPA_smul (1 / 32) _ (hGPA_seg01 _ _ hfs))

  have hβM_Icc : ∀ {M : ℝ}, M ∈ Set.Icc (23 / 16 : ℝ) (41 / 16) → β_M M ∈ Set.Icc (0 : ℝ) 1 :=
    fun hM => ⟨by dsimp [β_M]; linarith [hM.1], by dsimp [β_M]; linarith [hM.2]⟩
  have hΦM_zero : ∀ {M : ℝ}, M ∈ Set.Icc (23 / 16 : ℝ) (41 / 16) → Φ_M 0 M = -M := by
    intro M hM; dsimp only [Φ_M]; rw [hFwd_zero (by norm_num) (hβM_Icc hM)]; dsimp [β_M]; ring
  have hΦM_one : ∀ {M : ℝ}, M ∈ Set.Icc (23 / 16 : ℝ) (41 / 16) → Φ_M 1 M = M := by
    intro M hM; dsimp only [Φ_M]; rw [hFwd_one (by norm_num) (hβM_Icc hM)]; dsimp [β_M]; ring
  have hΨp_zero : ∀ {M : ℝ}, M ∈ Set.Icc (23 / 16 : ℝ) (41 / 16) → Ψ_pos 0 M = 19 / 64 := by
    intro M hM; dsimp only [Ψ_pos]; rw [hFwd_zero (by norm_num) (hβM_Icc hM)]; ring
  have hΨp_one : ∀ {M : ℝ}, M ∈ Set.Icc (23 / 16 : ℝ) (41 / 16) → Ψ_pos 1 M = M := by
    intro M hM; dsimp only [Ψ_pos]; rw [hFwd_one (by norm_num) (hβM_Icc hM)]; dsimp [β_M]; ring
  have hΨn_zero : ∀ {M : ℝ}, M ∈ Set.Icc (23 / 16 : ℝ) (41 / 16) → Ψ_neg 0 M = -M := by
    intro M hM; dsimp only [Ψ_neg]; rw [hFwd_zero (by norm_num) (hβM_Icc hM)]; dsimp [β_M]; ring
  have hΨn_one : ∀ {M : ℝ}, M ∈ Set.Icc (23 / 16 : ℝ) (41 / 16) → Ψ_neg 1 M = -(19 / 64) := by
    intro M hM; dsimp only [Ψ_neg]; rw [hFwd_one (by norm_num) (hβM_Icc hM)]; ring
  have hΦM_sm : ∀ M : ℝ, StrictMono (fun α => Φ_M α M) :=
    fun M => hFwd_strictMono (β_M M) (by norm_num) (by norm_num)
  have hΨp_sm : ∀ M : ℝ, StrictMono (fun α => Ψ_pos α M) :=
    fun M => hFwd_strictMono (β_M M) (by norm_num) (by norm_num)
  have hΨn_sm : ∀ M : ℝ, StrictMono (fun α => Ψ_neg α M) :=
    fun M => hFwd_strictMono (β_M M) (by norm_num) (by norm_num)
  have hΦM_abs : ∀ {α M : ℝ}, α ∈ Set.Icc (0 : ℝ) 1 → M ∈ Set.Icc (23 / 16 : ℝ) (41 / 16) →
      |Φ_M α M| ≤ M := by
    intro α M hα hM
    have hlo : -M ≤ Φ_M α M := calc
      -M = Φ_M 0 M := (hΦM_zero hM).symm
      _ ≤ Φ_M α M := (hΦM_sm M).monotone hα.1
    have hhi : Φ_M α M ≤ M := calc
      Φ_M α M ≤ Φ_M 1 M := (hΦM_sm M).monotone hα.2
      _ = M := hΦM_one hM
    exact abs_le.mpr ⟨hlo, hhi⟩

  have hLon_cont_u0 : ∀ M : ℝ, Continuous (fun s => u0_fn s M) := fun M =>
    (continuous_const.sub ((hFwd_cont _ _ _ _ _).comp (hSeg_cont _ _))).add
      ((hFwd_cont _ _ _ _ _).comp (hSeg_cont _ _))
  have hLon_cont_u1 : ∀ M : ℝ, Continuous (fun s => u1_fn s M) := fun M =>
    (((((continuous_const.add (continuous_const.mul (hSeg_cont _ _))).add
      ((hFwd_cont _ _ _ _ _).comp (hSeg_cont _ _))).sub
      ((hFwd_cont _ _ _ _ _).comp (hSeg_cont _ _))).add
      ((hFwd_cont _ _ _ _ _).comp (hSeg_cont _ _))).add
      (continuous_const.mul (hSeg_cont _ _)))

  have hLon_A : ∀ {s M : ℝ}, s ≤ -(3 / 8) → M ∈ Set.Icc (23 / 16 : ℝ) (41 / 16) →
      u0_fn s M = M ∧
      u1_fn s M = -(1 / 32) + (1 / 32) * seg01 s (-1) (-(1 / 2)) +
        Ψ_pos (seg01 s (-(1 / 2)) (-(3 / 8))) M := by
    intro s M hs hM
    dsimp only [u0_fn, u1_fn]
    rw [hSeg_zero (by norm_num) hs,
      hSeg_zero (by norm_num) (by linarith : s ≤ -(1 / 8)),
      hSeg_zero (by norm_num) (by linarith : s ≤ 1 / 8),
      hSeg_zero (by norm_num) (by linarith : s ≤ 3 / 8),
      hSeg_zero (by norm_num) (by linarith : s ≤ 1 / 2),
      hΦM_zero hM, hΨn_zero hM]
    exact ⟨by ring, by ring⟩

  have hLon_B : ∀ {s M : ℝ}, s ∈ Set.Icc (-(3 / 8 : ℝ)) (-(1 / 8)) →
      M ∈ Set.Icc (23 / 16 : ℝ) (41 / 16) →
      u0_fn s M = -Φ_M (seg01 s (-(3 / 8)) (-(1 / 8))) M ∧ u1_fn s M = M := by
    intro s M hs hM
    dsimp only [u0_fn, u1_fn]
    rw [hSeg_one (by norm_num) (by linarith [hs.1] : -(1 / 2 : ℝ) ≤ s),
      hSeg_one (by norm_num) hs.1,
      hSeg_zero (by norm_num) hs.2,
      hSeg_zero (by norm_num) (by linarith [hs.2] : s ≤ 1 / 8),
      hSeg_zero (by norm_num) (by linarith [hs.2] : s ≤ 3 / 8),
      hSeg_zero (by norm_num) (by linarith [hs.2] : s ≤ 1 / 2),
      hΦM_zero hM, hΨp_one hM, hΨn_zero hM]
    exact ⟨by ring, by ring⟩

  have hLon_C : ∀ {s M : ℝ}, s ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) →
      M ∈ Set.Icc (23 / 16 : ℝ) (41 / 16) →
      u0_fn s M = -M ∧ u1_fn s M = -Φ_M (seg01 s (-(1 / 8)) (1 / 8)) M := by
    intro s M hs hM
    dsimp only [u0_fn, u1_fn]
    rw [hSeg_one (by norm_num) (by linarith [hs.1] : -(1 / 2 : ℝ) ≤ s),
      hSeg_one (by norm_num) (by linarith [hs.1] : -(3 / 8 : ℝ) ≤ s),
      hSeg_one (by norm_num) hs.1,
      hSeg_zero (by norm_num) hs.2,
      hSeg_zero (by norm_num) (by linarith [hs.2] : s ≤ 3 / 8),
      hSeg_zero (by norm_num) (by linarith [hs.2] : s ≤ 1 / 2),
      hΦM_one hM, hΦM_zero hM, hΨp_one hM, hΨn_zero hM]
    exact ⟨by ring, by ring⟩

  have hLon_D : ∀ {s M : ℝ}, s ∈ Set.Icc (1 / 8 : ℝ) (3 / 8) →
      M ∈ Set.Icc (23 / 16 : ℝ) (41 / 16) →
      u0_fn s M = Φ_M (seg01 s (1 / 8) (3 / 8)) M ∧ u1_fn s M = -M := by
    intro s M hs hM
    dsimp only [u0_fn, u1_fn]
    rw [hSeg_one (by norm_num) (by linarith [hs.1] : -(1 / 2 : ℝ) ≤ s),
      hSeg_one (by norm_num) (by linarith [hs.1] : -(3 / 8 : ℝ) ≤ s),
      hSeg_one (by norm_num) (by linarith [hs.1] : -(1 / 8 : ℝ) ≤ s),
      hSeg_one (by norm_num) hs.1,
      hSeg_zero (by norm_num) hs.2,
      hSeg_zero (by norm_num) (by linarith [hs.2] : s ≤ 1 / 2),
      hΦM_one hM, hΨp_one hM, hΨn_zero hM]
    exact ⟨by ring, by ring⟩

  have hLon_E : ∀ {s M : ℝ}, 3 / 8 ≤ s → M ∈ Set.Icc (23 / 16 : ℝ) (41 / 16) →
      u0_fn s M = M ∧
      u1_fn s M = Ψ_neg (seg01 s (3 / 8) (1 / 2)) M + (1 / 32) * seg01 s (1 / 2) 1 := by
    intro s M hs hM
    dsimp only [u0_fn, u1_fn]
    rw [hSeg_one (by norm_num) (by linarith : -(1 / 2 : ℝ) ≤ s),
      hSeg_one (by norm_num) (by linarith : -(3 / 8 : ℝ) ≤ s),
      hSeg_one (by norm_num) (by linarith : -(1 / 8 : ℝ) ≤ s),
      hSeg_one (by norm_num) (by linarith : (1 / 8 : ℝ) ≤ s),
      hSeg_one (by norm_num) hs,
      hΦM_one hM, hΨp_one hM]
    exact ⟨by ring, by ring⟩

  have hLon_lin_L : ∀ {s M : ℝ}, s ∈ Set.Icc (-1 : ℝ) (-(1 / 2)) →
      M ∈ Set.Icc (23 / 16 : ℝ) (41 / 16) →
      u0_fn s M = M ∧ u1_fn s M = 17 / 64 + (1 / 16) * (s + 1) := by
    intro s M hs hM
    have hsA : s ≤ -(3 / 8) := by linarith [hs.2]
    obtain ⟨h0, h1⟩ := hLon_A hsA hM
    rw [h1, hSeg_lin (by norm_num) hs, hSeg_zero (by norm_num) hs.2, hΨp_zero hM]
    exact ⟨h0, by ring⟩

  have hLon_lin_R : ∀ {s M : ℝ}, s ∈ Set.Icc (1 / 2 : ℝ) 1 →
      M ∈ Set.Icc (23 / 16 : ℝ) (41 / 16) →
      u0_fn s M = M ∧ u1_fn s M = -(19 / 64) + (1 / 16) * (s - 1 / 2) := by
    intro s M hs hM
    have hsE : 3 / 8 ≤ s := by linarith [hs.1]
    obtain ⟨h0, h1⟩ := hLon_E hsE hM
    rw [h1, hSeg_one (by norm_num) hs.1, hSeg_lin (by norm_num) hs, hΨn_one hM]
    exact ⟨h0, by ring⟩

  have hLon_sm_A : ∀ {M : ℝ}, M ∈ Set.Icc (23 / 16 : ℝ) (41 / 16) →
      StrictMonoOn (fun s => u1_fn s M) (Set.Icc (-1 : ℝ) (-(3 / 8))) := by
    intro M hM s₁ hs₁ s₂ hs₂ hlt
    dsimp only
    rw [(hLon_A hs₁.2 hM).2, (hLon_A hs₂.2 hM).2]
    rcases lt_or_ge s₁ (-(1 / 2)) with hs₁_lo | hs₁_hi
    · have hseg_lt : seg01 s₁ (-1) (-(1 / 2)) < seg01 s₂ (-1) (-(1 / 2)) := by
        rcases le_or_gt s₂ (-(1 / 2)) with hs₂_lo | hs₂_hi
        · exact hSeg_strictMonoOn (by norm_num) ⟨hs₁.1, le_of_lt hs₁_lo⟩ ⟨hs₂.1, hs₂_lo⟩ hlt
        · rw [hSeg_one (by norm_num) (le_of_lt hs₂_hi)]
          exact hSeg_lt_one (by norm_num) hs₁_lo
      have hΨ_le : Ψ_pos (seg01 s₁ (-(1 / 2)) (-(3 / 8))) M ≤
          Ψ_pos (seg01 s₂ (-(1 / 2)) (-(3 / 8))) M :=
        (hΨp_sm M).monotone (hSeg_mono (by norm_num) (le_of_lt hlt))
      linarith
    · have hseg_le : seg01 s₁ (-1) (-(1 / 2)) ≤ seg01 s₂ (-1) (-(1 / 2)) :=
        hSeg_mono (by norm_num) (le_of_lt hlt)
      have hΨ_lt : Ψ_pos (seg01 s₁ (-(1 / 2)) (-(3 / 8))) M <
          Ψ_pos (seg01 s₂ (-(1 / 2)) (-(3 / 8))) M :=
        hΨp_sm M (hSeg_strictMonoOn (by norm_num) ⟨hs₁_hi, hs₁.2⟩ ⟨by linarith, hs₂.2⟩ hlt)
      linarith

  have hLon_sm_E : ∀ {M : ℝ}, M ∈ Set.Icc (23 / 16 : ℝ) (41 / 16) →
      StrictMonoOn (fun s => u1_fn s M) (Set.Icc (3 / 8 : ℝ) 1) := by
    intro M hM s₁ hs₁ s₂ hs₂ hlt
    dsimp only
    rw [(hLon_E hs₁.1 hM).2, (hLon_E hs₂.1 hM).2]
    rcases lt_or_ge s₁ (1 / 2) with hs₁_lo | hs₁_hi
    · have hΨ_lt : Ψ_neg (seg01 s₁ (3 / 8) (1 / 2)) M <
          Ψ_neg (seg01 s₂ (3 / 8) (1 / 2)) M := by
        refine hΨn_sm M ?_
        rcases le_or_gt s₂ (1 / 2) with hs₂_lo | hs₂_hi
        · exact hSeg_strictMonoOn (by norm_num) ⟨hs₁.1, le_of_lt hs₁_lo⟩ ⟨hs₂.1, hs₂_lo⟩ hlt
        · rw [hSeg_one (by norm_num) (le_of_lt hs₂_hi)]
          exact hSeg_lt_one (by norm_num) hs₁_lo
      have hseg_le : seg01 s₁ (1 / 2) 1 ≤ seg01 s₂ (1 / 2) 1 :=
        hSeg_mono (by norm_num) (le_of_lt hlt)
      linarith
    · have hΨ_le : Ψ_neg (seg01 s₁ (3 / 8) (1 / 2)) M ≤
          Ψ_neg (seg01 s₂ (3 / 8) (1 / 2)) M :=
        (hΨn_sm M).monotone (hSeg_mono (by norm_num) (le_of_lt hlt))
      have hseg_lt : seg01 s₁ (1 / 2) 1 < seg01 s₂ (1 / 2) 1 :=
        hSeg_strictMonoOn (by norm_num) ⟨hs₁_hi, hs₁.2⟩ ⟨by linarith, hs₂.2⟩ hlt
      linarith

  have hLon_vals : ∀ {M : ℝ}, M ∈ Set.Icc (23 / 16 : ℝ) (41 / 16) →
      u1_fn (-1) M = 17 / 64 ∧
      u1_fn (-(3 / 4)) M = 9 / 32 ∧
      u1_fn (-(3 / 8)) M = M ∧
      u1_fn (3 / 8) M = -M ∧
      u1_fn (3 / 4) M = -(9 / 32) ∧
      u1_fn 1 M = -(17 / 64) := by
    intro M hM
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [(hLon_lin_L (⟨le_rfl, by norm_num⟩ : (-1 : ℝ) ∈ Set.Icc (-1) (-(1 / 2))) hM).2]; ring
    · rw [(hLon_lin_L (⟨by norm_num, by norm_num⟩ : (-(3 / 4 : ℝ)) ∈ Set.Icc (-1) (-(1 / 2))) hM).2]; ring
    · exact (hLon_B ⟨le_rfl, by norm_num⟩ hM).2
    · exact (hLon_D ⟨by norm_num, le_rfl⟩ hM).2
    · rw [(hLon_lin_R (⟨by norm_num, by norm_num⟩ : (3 / 4 : ℝ) ∈ Set.Icc (1 / 2) 1) hM).2]; ring
    · rw [(hLon_lin_R (⟨by norm_num, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc (1 / 2) 1) hM).2]; ring

  have hLon_max : ∀ {s M : ℝ}, s ∈ Set.Icc (-1 : ℝ) 1 → M ∈ Set.Icc (23 / 16 : ℝ) (41 / 16) →
      max (|u0_fn s M|) (|u1_fn s M|) = M := by
    intro s M hs hM
    have hM_nonneg : 0 ≤ M := by linarith [hM.1]
    obtain ⟨hv_m1, _, hv_m38, hv_38, _, hv_1⟩ := hLon_vals hM
    rcases le_total s (-(3 / 8)) with hsA | hsA
    · have hlo : 17 / 64 ≤ u1_fn s M := calc
        (17 / 64 : ℝ) = u1_fn (-1) M := hv_m1.symm
        _ ≤ u1_fn s M := (hLon_sm_A hM).monotoneOn ⟨le_rfl, by norm_num⟩ ⟨hs.1, hsA⟩ hs.1
      have hhi : u1_fn s M ≤ M := calc
        u1_fn s M ≤ u1_fn (-(3 / 8)) M :=
          (hLon_sm_A hM).monotoneOn ⟨hs.1, hsA⟩ ⟨by norm_num, le_rfl⟩ hsA
        _ = M := hv_m38
      rw [(hLon_A hsA hM).1, abs_of_nonneg hM_nonneg]
      exact max_eq_left (abs_le.mpr ⟨by linarith, hhi⟩)
    · rcases le_total s (-(1 / 8)) with hsB | hsB
      · obtain ⟨h0, h1⟩ := hLon_B ⟨hsA, hsB⟩ hM
        rw [h0, h1, abs_neg, abs_of_nonneg hM_nonneg]
        exact max_eq_right (hΦM_abs (hSeg_Icc _ _ _) hM)
      · rcases le_total s (1 / 8) with hsC | hsC
        · obtain ⟨h0, h1⟩ := hLon_C ⟨hsB, hsC⟩ hM
          rw [h0, h1, abs_neg, abs_neg, abs_of_nonneg hM_nonneg]
          exact max_eq_left (hΦM_abs (hSeg_Icc _ _ _) hM)
        · rcases le_total s (3 / 8) with hsD | hsE
          · obtain ⟨h0, h1⟩ := hLon_D ⟨hsC, hsD⟩ hM
            rw [h0, h1, abs_neg, abs_of_nonneg hM_nonneg]
            exact max_eq_right (hΦM_abs (hSeg_Icc _ _ _) hM)
          · have hlo : -M ≤ u1_fn s M := calc
              -M = u1_fn (3 / 8) M := hv_38.symm
              _ ≤ u1_fn s M := (hLon_sm_E hM).monotoneOn ⟨le_rfl, by norm_num⟩ ⟨hsE, hs.2⟩ hsE
            have hhi : u1_fn s M ≤ -(17 / 64) := calc
              u1_fn s M ≤ u1_fn 1 M := (hLon_sm_E hM).monotoneOn ⟨hsE, hs.2⟩ ⟨by norm_num, le_rfl⟩ hs.2
              _ = -(17 / 64) := hv_1
            rw [(hLon_E hsE hM).1, abs_of_nonneg hM_nonneg]
            exact max_eq_left (abs_le.mpr ⟨hlo, by linarith⟩)

  have hLon_tag : ∀ {s M : ℝ}, s ∈ Set.Icc (-1 : ℝ) 1 → M ∈ Set.Icc (23 / 16 : ℝ) (41 / 16) →
      (s < -(3 / 8) → u0_fn s M = M ∧ 0 < u1_fn s M ∧ u1_fn s M < M) ∧
      (-(3 / 8) ≤ s → s < -(1 / 8) → -M < u0_fn s M ∧ u1_fn s M = M) ∧
      (-(1 / 8) ≤ s → s < 1 / 8 → u0_fn s M = -M ∧ -M < u1_fn s M) ∧
      (1 / 8 ≤ s → s < 3 / 8 → u0_fn s M < M ∧ u1_fn s M = -M) ∧
      (3 / 8 ≤ s → u0_fn s M = M ∧ u1_fn s M < 0) := by
    intro s M hs hM
    obtain ⟨hv_m1, _, hv_m38, _, _, hv_1⟩ := hLon_vals hM
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hlt
      have hlo : 17 / 64 ≤ u1_fn s M := calc
        (17 / 64 : ℝ) = u1_fn (-1) M := hv_m1.symm
        _ ≤ u1_fn s M :=
          (hLon_sm_A hM).monotoneOn ⟨le_rfl, by norm_num⟩ ⟨hs.1, le_of_lt hlt⟩ hs.1
      have hhi : u1_fn s M < M := calc
        u1_fn s M < u1_fn (-(3 / 8)) M :=
          hLon_sm_A hM ⟨hs.1, le_of_lt hlt⟩ ⟨by norm_num, le_rfl⟩ hlt
        _ = M := hv_m38
      exact ⟨(hLon_A (le_of_lt hlt) hM).1, by linarith, hhi⟩
    · intro hlo hlt
      obtain ⟨h0, h1⟩ := hLon_B ⟨hlo, le_of_lt hlt⟩ hM
      have hΦlt : Φ_M (seg01 s (-(3 / 8)) (-(1 / 8))) M < M := calc
        Φ_M (seg01 s (-(3 / 8)) (-(1 / 8))) M < Φ_M 1 M :=
          hΦM_sm M (hSeg_lt_one (by norm_num : (-(3 / 8 : ℝ)) < -(1 / 8)) hlt)
        _ = M := hΦM_one hM
      exact ⟨by rw [h0]; linarith, h1⟩
    · intro hlo hlt
      obtain ⟨h0, h1⟩ := hLon_C ⟨hlo, le_of_lt hlt⟩ hM
      have hΦlt : Φ_M (seg01 s (-(1 / 8)) (1 / 8)) M < M := calc
        Φ_M (seg01 s (-(1 / 8)) (1 / 8)) M < Φ_M 1 M :=
          hΦM_sm M (hSeg_lt_one (by norm_num : (-(1 / 8 : ℝ)) < 1 / 8) hlt)
        _ = M := hΦM_one hM
      exact ⟨h0, by rw [h1]; linarith⟩
    · intro hlo hlt
      obtain ⟨h0, h1⟩ := hLon_D ⟨hlo, le_of_lt hlt⟩ hM
      have hΦlt : Φ_M (seg01 s (1 / 8) (3 / 8)) M < M := calc
        Φ_M (seg01 s (1 / 8) (3 / 8)) M < Φ_M 1 M :=
          hΦM_sm M (hSeg_lt_one (by norm_num : (1 / 8 : ℝ) < 3 / 8) hlt)
        _ = M := hΦM_one hM
      exact ⟨by rw [h0]; exact hΦlt, h1⟩
    · intro hlo
      have hhi : u1_fn s M ≤ -(17 / 64) := calc
        u1_fn s M ≤ u1_fn 1 M :=
          (hLon_sm_E hM).monotoneOn ⟨hlo, hs.2⟩ ⟨by norm_num, le_rfl⟩ hs.2
        _ = -(17 / 64) := hv_1
      exact ⟨(hLon_E hlo hM).1, by linarith⟩

  have hLon_ne_of_lt : ∀ {s₁ s₂ M : ℝ}, -1 ≤ s₁ → s₁ < s₂ → s₂ ≤ 1 →
      M ∈ Set.Icc (23 / 16 : ℝ) (41 / 16) →
      ¬ (u0_fn s₁ M = u0_fn s₂ M ∧ u1_fn s₁ M = u1_fn s₂ M) := by
    intro s₁ s₂ M hs₁ hlt hs₂ hM ⟨h0, h1⟩
    have hM_pos : 0 < M := by linarith [hM.1]
    have ht1 := hLon_tag ⟨hs₁, by linarith⟩ hM
    have ht2 := hLon_tag ⟨by linarith, hs₂⟩ hM
    rcases lt_or_ge s₁ (-(3 / 8)) with h1A | h1A
    · obtain ⟨q1_0, q1_pos, q1_lt⟩ := ht1.1 h1A
      rcases lt_or_ge s₂ (-(3 / 8)) with h2A | h2A
      · have := hLon_sm_A hM ⟨hs₁, le_of_lt h1A⟩ ⟨by linarith, le_of_lt h2A⟩ hlt
        dsimp only at this; linarith
      · rcases lt_or_ge s₂ (-(1 / 8)) with h2B | h2B
        · obtain ⟨_, q2_1⟩ := ht2.2.1 h2A h2B; linarith
        · rcases lt_or_ge s₂ (1 / 8) with h2C | h2C
          · obtain ⟨q2_0, _⟩ := ht2.2.2.1 h2B h2C; linarith
          · rcases lt_or_ge s₂ (3 / 8) with h2D | h2E
            · obtain ⟨_, q2_1⟩ := ht2.2.2.2.1 h2C h2D; linarith
            · obtain ⟨_, q2_neg⟩ := ht2.2.2.2.2 h2E; linarith
    · rcases lt_or_ge s₁ (-(1 / 8)) with h1B | h1B
      · obtain ⟨q1_gt, q1_1⟩ := ht1.2.1 h1A h1B
        rcases lt_or_ge s₂ (-(1 / 8)) with h2B | h2B
        · rw [(hLon_B ⟨h1A, le_of_lt h1B⟩ hM).1, (hLon_B ⟨by linarith, le_of_lt h2B⟩ hM).1] at h0
          have := hΦM_sm M (hSeg_strictMonoOn (by norm_num : (-(3 / 8 : ℝ)) < -(1 / 8))
            ⟨h1A, le_of_lt h1B⟩ ⟨by linarith, le_of_lt h2B⟩ hlt)
          linarith
        · rcases lt_or_ge s₂ (1 / 8) with h2C | h2C
          · obtain ⟨q2_0, _⟩ := ht2.2.2.1 h2B h2C; linarith
          · rcases lt_or_ge s₂ (3 / 8) with h2D | h2E
            · obtain ⟨_, q2_1⟩ := ht2.2.2.2.1 h2C h2D; linarith
            · obtain ⟨_, q2_neg⟩ := ht2.2.2.2.2 h2E; linarith
      · rcases lt_or_ge s₁ (1 / 8) with h1C | h1C
        · obtain ⟨q1_0, q1_gt⟩ := ht1.2.2.1 h1B h1C
          rcases lt_or_ge s₂ (1 / 8) with h2C | h2C
          · rw [(hLon_C ⟨h1B, le_of_lt h1C⟩ hM).2, (hLon_C ⟨by linarith, le_of_lt h2C⟩ hM).2] at h1
            have := hΦM_sm M (hSeg_strictMonoOn (by norm_num : (-(1 / 8 : ℝ)) < 1 / 8)
              ⟨h1B, le_of_lt h1C⟩ ⟨by linarith, le_of_lt h2C⟩ hlt)
            linarith
          · rcases lt_or_ge s₂ (3 / 8) with h2D | h2E
            · obtain ⟨_, q2_1⟩ := ht2.2.2.2.1 h2C h2D; linarith
            · obtain ⟨q2_0, _⟩ := ht2.2.2.2.2 h2E; linarith
        · rcases lt_or_ge s₁ (3 / 8) with h1D | h1E
          · obtain ⟨q1_lt, q1_1⟩ := ht1.2.2.2.1 h1C h1D
            rcases lt_or_ge s₂ (3 / 8) with h2D | h2E
            · rw [(hLon_D ⟨h1C, le_of_lt h1D⟩ hM).1, (hLon_D ⟨by linarith, le_of_lt h2D⟩ hM).1] at h0
              have := hΦM_sm M (hSeg_strictMonoOn (by norm_num : (1 / 8 : ℝ) < 3 / 8)
                ⟨h1C, le_of_lt h1D⟩ ⟨by linarith, le_of_lt h2D⟩ hlt)
              linarith
            · obtain ⟨q2_0, _⟩ := ht2.2.2.2.2 h2E; linarith
          · have := hLon_sm_E hM ⟨h1E, by linarith⟩ ⟨by linarith, hs₂⟩ hlt
            dsimp only at this; linarith

  have hLon_inj : ∀ {M : ℝ}, M ∈ Set.Icc (23 / 16 : ℝ) (41 / 16) →
      Set.InjOn (fun s => (u0_fn s M, u1_fn s M)) (Set.Icc (-1 : ℝ) 1) := by
    intro M hM s₁ hs₁ s₂ hs₂ hEq
    have hPair : u0_fn s₁ M = u0_fn s₂ M ∧ u1_fn s₁ M = u1_fn s₂ M := Prod.mk.inj hEq
    rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
    · exact False.elim (hLon_ne_of_lt hs₁.1 hlt hs₂.2 hM hPair)
    · rfl
    · exact False.elim (hLon_ne_of_lt hs₂.1 hgt hs₁.2 hM ⟨hPair.1.symm, hPair.2.symm⟩)

  have hLon_surj : ∀ {M u0 u1 : ℝ}, M ∈ Set.Icc (23 / 16 : ℝ) (41 / 16) →
      max (|u0|) (|u1|) = M → (u0 ≤ 0 ∨ 9 / 32 ≤ |u1|) →
      ∃ s_star ∈ Set.Icc (-(3 / 4 : ℝ)) (3 / 4), u0_fn s_star M = u0 ∧ u1_fn s_star M = u1 := by
    intro M u0 u1 hM hmax hcond
    have hM_pos : 0 < M := by linarith [hM.1]
    have hu0_abs : |u0| ≤ M := by rw [← hmax]; exact le_max_left _ _
    have hu1_abs : |u1| ≤ M := by rw [← hmax]; exact le_max_right _ _
    obtain ⟨_, hv_m34, hv_m38, hv_38, hv_34, _⟩ := hLon_vals hM
    by_cases hu0_negM : u0 = -M
    · have h_m18 : u1_fn (-(1 / 8)) M = M := (hLon_B ⟨by norm_num, le_rfl⟩ hM).2
      have h_18 : u1_fn (1 / 8) M = -M := (hLon_D ⟨le_rfl, by norm_num⟩ hM).2
      have hmem : u1 ∈ Set.Icc (u1_fn (1 / 8) M) (u1_fn (-(1 / 8)) M) := by
        rw [h_18, h_m18]; exact abs_le.mp hu1_abs
      obtain ⟨s_star, hs_star, hus⟩ :=
        intermediate_value_Icc' (by norm_num : (-(1 / 8 : ℝ)) ≤ 1 / 8)
          (hLon_cont_u1 M).continuousOn hmem
      dsimp only at hus
      exact ⟨s_star, ⟨by linarith [hs_star.1], by linarith [hs_star.2]⟩,
        (hLon_C hs_star hM).1.trans hu0_negM.symm, hus⟩
    · by_cases hu1_posM : u1 = M
      · have h_m38 : u0_fn (-(3 / 8)) M = M := (hLon_A le_rfl hM).1
        have h_m18 : u0_fn (-(1 / 8)) M = -M := (hLon_C ⟨le_rfl, by norm_num⟩ hM).1
        have hmem : u0 ∈ Set.Icc (u0_fn (-(1 / 8)) M) (u0_fn (-(3 / 8)) M) := by
          rw [h_m18, h_m38]; exact abs_le.mp hu0_abs
        obtain ⟨s_star, hs_star, hus⟩ :=
          intermediate_value_Icc' (by norm_num : (-(3 / 8 : ℝ)) ≤ -(1 / 8))
            (hLon_cont_u0 M).continuousOn hmem
        dsimp only at hus
        exact ⟨s_star, ⟨by linarith [hs_star.1], by linarith [hs_star.2]⟩,
          hus, (hLon_B hs_star hM).2.trans hu1_posM.symm⟩
      · by_cases hu1_negM : u1 = -M
        · have h_18 : u0_fn (1 / 8) M = -M := (hLon_C ⟨by norm_num, le_rfl⟩ hM).1
          have h_38 : u0_fn (3 / 8) M = M := (hLon_E le_rfl hM).1
          have hmem : u0 ∈ Set.Icc (u0_fn (1 / 8) M) (u0_fn (3 / 8) M) := by
            rw [h_18, h_38]; exact abs_le.mp hu0_abs
          obtain ⟨s_star, hs_star, hus⟩ :=
            intermediate_value_Icc (by norm_num : (1 / 8 : ℝ) ≤ 3 / 8)
              (hLon_cont_u0 M).continuousOn hmem
          dsimp only at hus
          exact ⟨s_star, ⟨by linarith [hs_star.1], by linarith [hs_star.2]⟩,
            hus, (hLon_D hs_star hM).2.trans hu1_negM.symm⟩
        · have hu1_lt : |u1| < M := by
            refine lt_of_le_of_ne hu1_abs ?_
            intro hEq
            rcases eq_or_eq_neg_of_abs_eq hEq with h1 | h2
            · exact hu1_posM h1
            · exact hu1_negM h2
          have hu0_abs_eq : |u0| = M := by
            rcases max_choice (|u0|) (|u1|) with hm | hm
            · exact hm.symm.trans hmax
            · rw [hm] at hmax; linarith
          have hu0_eq : u0 = M := by
            rcases eq_or_eq_neg_of_abs_eq hu0_abs_eq with h1 | h2
            · exact h1
            · exact False.elim (hu0_negM h2)
          have h932 : 9 / 32 ≤ |u1| := by
            rcases hcond with hle0 | hge
            · linarith
            · exact hge
          rcases le_abs.mp h932 with hu1_hi | hu1_lo
          · have hmem : u1 ∈ Set.Icc (u1_fn (-(3 / 4)) M) (u1_fn (-(3 / 8)) M) := by
              rw [hv_m34, hv_m38]; exact ⟨hu1_hi, (abs_le.mp hu1_abs).2⟩
            obtain ⟨s_star, hs_star, hus⟩ :=
              intermediate_value_Icc (by norm_num : (-(3 / 4 : ℝ)) ≤ -(3 / 8))
                (hLon_cont_u1 M).continuousOn hmem
            dsimp only at hus
            exact ⟨s_star, ⟨hs_star.1, by linarith [hs_star.2]⟩,
              (hLon_A hs_star.2 hM).1.trans hu0_eq.symm, hus⟩
          · have hmem : u1 ∈ Set.Icc (u1_fn (3 / 8) M) (u1_fn (3 / 4) M) := by
              rw [hv_38, hv_34]; exact ⟨(abs_le.mp hu1_abs).1, by linarith⟩
            obtain ⟨s_star, hs_star, hus⟩ :=
              intermediate_value_Icc (by norm_num : (3 / 8 : ℝ) ≤ 3 / 4)
                (hLon_cont_u1 M).continuousOn hmem
            dsimp only at hus
            exact ⟨s_star, ⟨by linarith [hs_star.1], hs_star.2⟩,
              (hLon_E hs_star.1 hM).1.trans hu0_eq.symm, hus⟩

  have hLon_core_iff : ∀ {s M : ℝ}, s ∈ Set.Icc (-1 : ℝ) 1 →
      M ∈ Set.Icc (23 / 16 : ℝ) (41 / 16) →
      ((u0_fn s M ≤ 0 ∨ 9 / 32 ≤ |u1_fn s M|) ↔ |s| ≤ 3 / 4) := by
    intro s M hs hM
    obtain ⟨_, hv_m34, _, _, hv_34, _⟩ := hLon_vals hM
    constructor
    · intro hcond
      by_contra hnot
      have habs : 3 / 4 < |s| := not_le.mp hnot
      rcases lt_abs.mp habs with hs_pos | hs_neg
      · have hs_mem : s ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith, hs.2⟩
        obtain ⟨h0, h1⟩ := hLon_lin_R hs_mem hM
        have hu1_abs : |u1_fn s M| < 9 / 32 := by
          rw [h1]; exact abs_lt.mpr ⟨by linarith, by linarith [hs.2]⟩
        rcases hcond with hle | hge <;> linarith [hM.1]
      · have hs_mem : s ∈ Set.Icc (-1 : ℝ) (-(1 / 2)) := ⟨hs.1, by linarith⟩
        obtain ⟨h0, h1⟩ := hLon_lin_L hs_mem hM
        have hu1_abs : |u1_fn s M| < 9 / 32 := by
          rw [h1]; exact abs_lt.mpr ⟨by linarith [hs.1], by linarith⟩
        rcases hcond with hle | hge <;> linarith [hM.1]
    · intro hs34
      rcases abs_le.mp hs34 with ⟨hslo, hshi⟩
      rcases le_total s (-(3 / 8)) with hsA | hsA
      · right
        have hge : 9 / 32 ≤ u1_fn s M := calc
          (9 / 32 : ℝ) = u1_fn (-(3 / 4)) M := hv_m34.symm
          _ ≤ u1_fn s M := (hLon_sm_A hM).monotoneOn ⟨by norm_num, by norm_num⟩ ⟨hs.1, hsA⟩ hslo
        exact le_trans hge (le_abs_self _)
      · rcases le_total s (-(1 / 8)) with hsB | hsB
        · right; rw [(hLon_B ⟨hsA, hsB⟩ hM).2]
          exact le_trans (by linarith [hM.1]) (le_abs_self _)
        · rcases le_total s (1 / 8) with hsC | hsC
          · left; rw [(hLon_C ⟨hsB, hsC⟩ hM).1]; linarith [hM.1]
          · rcases le_total s (3 / 8) with hsD | hsE
            · right; rw [(hLon_D ⟨hsC, hsD⟩ hM).2, abs_neg]
              exact le_trans (by linarith [hM.1]) (le_abs_self _)
            · right
              have hle : u1_fn s M ≤ -(9 / 32) := calc
                u1_fn s M ≤ u1_fn (3 / 4) M :=
                  (hLon_sm_E hM).monotoneOn ⟨hsE, hs.2⟩ ⟨by norm_num, by norm_num⟩ hshi
                _ = -(9 / 32) := hv_34
              exact le_trans (by linarith) (neg_le_abs _)

  have hLon_east_bdry : ∀ {s M : ℝ}, s ∈ Set.Icc (-(3 / 4 : ℝ)) (3 / 4) →
      M ∈ Set.Icc (23 / 16 : ℝ) (41 / 16) →
      0 < u0_fn s M → |u1_fn s M| = 9 / 32 → |s| = 3 / 4 := by
    intro s M hs hM hu0_pos hu1_eq
    obtain ⟨_, hv_m34, _, _, hv_34, _⟩ := hLon_vals hM
    by_contra hne
    have hlt34 : |s| < 3 / 4 := lt_of_le_of_ne (abs_le.mpr hs) hne
    rcases abs_lt.mp hlt34 with ⟨hslo, hshi⟩
    rcases le_total s (-(3 / 8)) with hsA | hsA
    · have hgt : 9 / 32 < u1_fn s M := calc
        (9 / 32 : ℝ) = u1_fn (-(3 / 4)) M := hv_m34.symm
        _ < u1_fn s M := hLon_sm_A hM ⟨by norm_num, by norm_num⟩ ⟨by linarith, hsA⟩ hslo
      linarith [le_abs_self (u1_fn s M)]
    · rcases le_total s (-(1 / 8)) with hsB | hsB
      · rw [(hLon_B ⟨hsA, hsB⟩ hM).2, abs_of_pos (by linarith [hM.1])] at hu1_eq
        linarith [hM.1]
      · rcases le_total s (1 / 8) with hsC | hsC
        · rw [(hLon_C ⟨hsB, hsC⟩ hM).1] at hu0_pos
          linarith [hM.1]
        · rcases le_total s (3 / 8) with hsD | hsE
          · rw [(hLon_D ⟨hsC, hsD⟩ hM).2, abs_neg, abs_of_pos (by linarith [hM.1])] at hu1_eq
            linarith [hM.1]
          · have hlt : u1_fn s M < -(9 / 32) := calc
              u1_fn s M < u1_fn (3 / 4) M :=
                hLon_sm_E hM ⟨hsE, by linarith⟩ ⟨by norm_num, by norm_num⟩ hshi
              _ = -(9 / 32) := hv_34
            linarith [neg_le_abs (u1_fn s M)]

  have hLon_tube_open : ∀ {s M : ℝ}, s ∈ Set.Icc (-1 : ℝ) 1 →
      M ∈ Set.Icc (23 / 16 : ℝ) (41 / 16) →
      u0_fn s M < 0 ∨ 1 / 4 < |u1_fn s M| := by
    intro s M hs hM
    obtain ⟨hv_m1, _, _, _, _, hv_1⟩ := hLon_vals hM
    rcases le_total s (-(3 / 8)) with hsA | hsA
    · right
      have hlo : 17 / 64 ≤ u1_fn s M := calc
        (17 / 64 : ℝ) = u1_fn (-1) M := hv_m1.symm
        _ ≤ u1_fn s M := (hLon_sm_A hM).monotoneOn ⟨le_rfl, by norm_num⟩ ⟨hs.1, hsA⟩ hs.1
      exact lt_of_lt_of_le (by norm_num : (1 / 4 : ℝ) < 17 / 64) (le_trans hlo (le_abs_self _))
    · rcases le_total s (-(1 / 8)) with hsB | hsB
      · right; rw [(hLon_B ⟨hsA, hsB⟩ hM).2]
        exact lt_of_lt_of_le (by linarith [hM.1]) (le_abs_self _)
      · rcases le_total s (1 / 8) with hsC | hsC
        · left; rw [(hLon_C ⟨hsB, hsC⟩ hM).1]; linarith [hM.1]
        · rcases le_total s (3 / 8) with hsD | hsE
          · right; rw [(hLon_D ⟨hsC, hsD⟩ hM).2, abs_neg]
            exact lt_of_lt_of_le (by linarith [hM.1]) (le_abs_self _)
          · right
            have hhi : u1_fn s M ≤ -(17 / 64) := calc
              u1_fn s M ≤ u1_fn 1 M :=
                (hLon_sm_E hM).monotoneOn ⟨hsE, hs.2⟩ ⟨by norm_num, le_rfl⟩ hs.2
              _ = -(17 / 64) := hv_1
            exact lt_of_lt_of_le (by norm_num : (1 / 4 : ℝ) < 17 / 64)
              (le_trans (by linarith) (neg_le_abs _))

  have hLon_lat_band : ∀ {s M : ℝ}, M ∈ Set.Icc (23 / 16 : ℝ) (41 / 16) →
      (|s + 3 / 4| < 1 / 4 ∨ |s - 3 / 4| < 1 / 4) →
      0 < u0_fn s M ∧ 1 / 4 < |u1_fn s M| ∧ |u1_fn s M| < 5 / 16 := by
    intro s M hM hband
    rcases hband with hL | hR
    · rcases abs_lt.mp hL with ⟨h1, h2⟩
      have hs_mem : s ∈ Set.Icc (-1 : ℝ) (-(1 / 2)) := ⟨by linarith, by linarith⟩
      obtain ⟨hu0, hu1⟩ := hLon_lin_L hs_mem hM
      have hu1_pos : 17 / 64 < u1_fn s M := by rw [hu1]; linarith
      have hu1_lt : u1_fn s M < 19 / 64 := by rw [hu1]; linarith
      rw [hu0, abs_of_pos (by linarith : 0 < u1_fn s M)]
      exact ⟨by linarith [hM.1], by linarith, by linarith⟩
    · rcases abs_lt.mp hR with ⟨h1, h2⟩
      have hs_mem : s ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith, by linarith⟩
      obtain ⟨hu0, hu1⟩ := hLon_lin_R hs_mem hM
      have hu1_gt : -(19 / 64) < u1_fn s M := by rw [hu1]; linarith
      have hu1_neg : u1_fn s M < -(17 / 64) := by rw [hu1]; linarith
      rw [hu0, abs_of_neg (by linarith : u1_fn s M < 0)]
      exact ⟨by linarith [hM.1], by linarith, by linarith⟩

  
  
  
  have hr_chain :
      1 / 4 < r_in' ∧ r_in' < r_in ∧ r_in < 9 / 32 ∧
      15 / 32 < r_out ∧ r_out < r_out' ∧ r_out' < 1 / 2 := by
    dsimp only [r_in', r_out']
    exact ⟨by linarith [hr_in.1], by linarith [hr_in.1], hr_in.2,
      hr_out.1, by linarith [hr_out.2], by linarith [hr_out.2]⟩

  let a_fn : R3 → ℝ := fun x => x 2 + max 0 (x 0)
  let b_fn : R3 → ℝ := fun x => x 2 + max 0 (-x 0)
  have hGPA_a : IsGlobalPA a_fn :=
    hGPA_add hGPA_coord2 (hGPA_max (hGPA_const 0) hGPA_coord0)
  have hGPA_b : IsGlobalPA b_fn :=
    hGPA_add hGPA_coord2 (hGPA_max (hGPA_const 0) (hGPA_neg hGPA_coord0))
  have hab_zero : a_fn 0 = 0 ∧ b_fn 0 = 0 := by
    dsimp only [a_fn, b_fn]; norm_num
  have hab_ident : ∀ x : R3, min (a_fn x) (b_fn x) = x 2 ∧ a_fn x - b_fn x = x 0 := by
    intro x
    dsimp only [a_fn, b_fn]
    rcases le_total (0 : ℝ) (x 0) with hx0 | hx0
    · rw [max_eq_right hx0, max_eq_left (by linarith : -x 0 ≤ 0), add_zero]
      exact ⟨min_eq_right (by linarith), by ring⟩
    · rw [max_eq_left hx0, max_eq_right (by linarith : 0 ≤ -x 0), add_zero]
      exact ⟨min_eq_left (by linarith), by ring⟩
  have hab_nonneg_iff : ∀ x : R3, (0 ≤ a_fn x ∧ 0 ≤ b_fn x) ↔ 0 ≤ x 2 := by
    intro x
    rw [← le_min_iff, (hab_ident x).1]
  have hab_bounds : ∀ {x : R3}, x ∈ closedCube3 1 → |a_fn x| ≤ 2 ∧ |b_fn x| ≤ 2 := by
    intro x hx
    rcases abs_le.mp (hx 0) with ⟨hx0_lo, hx0_hi⟩
    rcases abs_le.mp (hx 2) with ⟨hx2_lo, hx2_hi⟩
    have hm1 : 0 ≤ max (0 : ℝ) (x 0) ∧ max (0 : ℝ) (x 0) ≤ 1 :=
      ⟨le_max_left _ _, max_le (by norm_num) hx0_hi⟩
    have hm2 : 0 ≤ max (0 : ℝ) (-x 0) ∧ max (0 : ℝ) (-x 0) ≤ 1 :=
      ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
    dsimp only [a_fn, b_fn]
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

  have hSigmaS_props : ∀ {s_star u : ℝ}, |s_star| = 3 / 4 → |u| ≤ 1 / 8 →
      let σ_s : ℝ := if s_star < 0 then 1 else -1
      σ_s ≠ 0 ∧
      s_star + σ_s * u ∈ Set.Ioo (-1 : ℝ) 1 ∧
      (|(s_star + σ_s * u) + 3 / 4| < 1 / 4 ∨ |(s_star + σ_s * u) - 3 / 4| < 1 / 4) ∧
      (|s_star + σ_s * u| ≤ 3 / 4 ↔ 0 ≤ u) := by
    intro s_star u hs hu
    rcases abs_le.mp hu with ⟨hu_lo, hu_hi⟩
    rcases eq_or_eq_neg_of_abs_eq hs with rfl | rfl
    · have hnot : ¬ ((3 / 4 : ℝ) < 0) := by norm_num
      dsimp only
      simp only [hnot, ↓reduceIte]
      refine ⟨by norm_num, ⟨by linarith, by linarith⟩, Or.inr ?_, ?_⟩
      · rw [show (3 / 4 : ℝ) + (-1) * u - 3 / 4 = -u by ring, abs_neg]
        linarith
      · rw [abs_le]
        exact ⟨fun h => by linarith [h.2], fun h => ⟨by linarith, by linarith⟩⟩
    · have hlt : (-(3 / 4 : ℝ)) < 0 := by norm_num
      dsimp only
      simp only [hlt, ↓reduceIte]
      refine ⟨by norm_num, ⟨by linarith, by linarith⟩, Or.inl ?_, ?_⟩
      · rw [show -(3 / 4 : ℝ) + 1 * u + 3 / 4 = u by ring]
        linarith
      · rw [abs_le]
        exact ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, by linarith⟩⟩

  have hUnfold : ∀ {s_star t_star r_star : ℝ},
      |s_star| ≤ 3 / 4 →
      |t_star| < 1 →
      r_star ∈ Set.Icc r_in' r_out' →
      (r_star = r_in' ∨ r_star = r_out' ∨ |s_star| = 3 / 4) →
      ∃ f_s f_t f_r : R3 → ℝ,
        IsGlobalPA f_s ∧ IsGlobalPA f_t ∧ IsGlobalPA f_r ∧
        f_s 0 = s_star ∧ f_t 0 = t_star ∧ f_r 0 = r_star ∧
        (∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1,
          f_s x₁ = f_s x₂ → f_t x₁ = f_t x₂ → f_r x₁ = f_r x₂ → x₁ = x₂) ∧
        (∀ x ∈ closedCube3 1,
          f_s x ∈ Set.Ioo (-1 : ℝ) 1 ∧
          f_t x ∈ Set.Ioo (-1 : ℝ) 1 ∧
          f_r x ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2)) ∧
        (∀ x ∈ closedCube3 1,
          f_r x < r_in ∨ r_out < f_r x ∨
            |f_s x + 3 / 4| < 1 / 4 ∨ |f_s x - 3 / 4| < 1 / 4) ∧
        (∀ x ∈ closedCube3 1,
          (|f_s x| ≤ 3 / 4 ∧ r_in' ≤ f_r x ∧ f_r x ≤ r_out') ↔ 0 ≤ x 2) := by
    intro s_star t_star r_star hs_le ht_lt hr_mem hbdry
    obtain ⟨h_in_lo, h_in_hi, _, _, h_out_lo, h_out_hi⟩ := hr_chain
    have hr_gap : r_in' < r_out' := by linarith [hr_in.2, hr_out.1]
    have ht_shift_Ioo : ∀ {ρ c : ℝ}, 0 < ρ → ρ ≤ (1 / 4) * (1 - |t_star|) → |c| ≤ 1 →
        t_star + ρ * c ∈ Set.Ioo (-1 : ℝ) 1 := by
      intro ρ c hρ hρt hc
      rcases abs_le.mp hc with ⟨hclo, hchi⟩
      have hbd1 : -ρ ≤ ρ * c := by nlinarith
      have hbd2 : ρ * c ≤ ρ := by nlinarith
      exact ⟨by linarith [neg_le_abs t_star], by linarith [le_abs_self t_star]⟩
    have hs_shift_34 : ∀ {ρ c : ℝ}, 0 < ρ → ρ ≤ (1 / 4) * (3 / 4 - |s_star|) → |c| ≤ 1 →
        -(3 / 4) < s_star + ρ * c ∧ s_star + ρ * c < 3 / 4 := by
      intro ρ c hρ hρs hc
      rcases abs_le.mp hc with ⟨hclo, hchi⟩
      have hbd1 : -ρ ≤ ρ * c := by nlinarith
      have hbd2 : ρ * c ≤ ρ := by nlinarith
      exact ⟨by linarith [neg_le_abs s_star], by linarith [le_abs_self s_star]⟩
    by_cases hs_eq : |s_star| = 3 / 4
    · let σ_s : ℝ := if s_star < 0 then 1 else -1
      by_cases hr_eq : r_star = r_in' ∨ r_star = r_out'
      · 
        let σ_r : ℝ := if r_star = r_in' then 1 else -1
        let m₁ : ℝ := min (1 - |t_star|) (1 / 4)
        let m₂ : ℝ := min (r_in' - 1 / 4) (min (1 / 2 - r_out') ((r_out' - r_in') / 2))
        let ρ' : ℝ := (1 / 8) * min m₁ m₂
        have hm₁_pos : 0 < m₁ := lt_min (by linarith) (by norm_num)
        have hm₂_pos : 0 < m₂ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
        have hρ_pos : 0 < ρ' := mul_pos (by norm_num) (lt_min hm₁_pos hm₂_pos)
        have hρ_t : ρ' ≤ (1 / 8) * (1 - |t_star|) :=
          mul_le_mul_of_nonneg_left (le_trans (min_le_left _ _) (min_le_left _ _)) (by norm_num)
        have hρ_132 : ρ' ≤ 1 / 32 := by
          have : min m₁ m₂ ≤ 1 / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
          dsimp only [ρ']; linarith
        have hρ_rin : 2 * ρ' ≤ (1 / 4) * (r_in' - 1 / 4) := by
          have : min m₁ m₂ ≤ r_in' - 1 / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
          dsimp only [ρ']; linarith
        have hρ_rout : 2 * ρ' ≤ (1 / 4) * (1 / 2 - r_out') := by
          have : min m₁ m₂ ≤ 1 / 2 - r_out' :=
            le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
          dsimp only [ρ']; linarith
        have hρ_mid : 2 * ρ' ≤ (1 / 4) * ((r_out' - r_in') / 2) := by
          have : min m₁ m₂ ≤ (r_out' - r_in') / 2 :=
            le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
          dsimp only [ρ']; linarith
        let f_s : R3 → ℝ := fun x => s_star + (σ_s * ρ') * a_fn x
        let f_t : R3 → ℝ := fun x => t_star + ρ' * x 1
        let f_r : R3 → ℝ := fun x => r_star + (σ_r * ρ') * b_fn x
        have hσs_ne : σ_s ≠ 0 := (hSigmaS_props hs_eq (by norm_num : |(0 : ℝ)| ≤ 1 / 8)).1
        have hσr_ne : σ_r ≠ 0 := by dsimp [σ_r]; split_ifs <;> norm_num
        refine ⟨f_s, f_t, f_r,
          hGPA_add (hGPA_const s_star) (hGPA_smul (σ_s * ρ') _ hGPA_a),
          hGPA_add (hGPA_const t_star) (hGPA_smul ρ' _ hGPA_coord1),
          hGPA_add (hGPA_const r_star) (hGPA_smul (σ_r * ρ') _ hGPA_b),
          by dsimp [f_s]; rw [hab_zero.1]; ring,
          by dsimp [f_t]; ring,
          by dsimp [f_r]; rw [hab_zero.2]; ring,
          ?_, ?_, ?_, ?_⟩
        · intro x₁ _ x₂ _ hEqS hEqT hEqR
          have ha_eq : a_fn x₁ = a_fn x₂ :=
            mul_left_cancel₀ (mul_ne_zero hσs_ne (ne_of_gt hρ_pos))
              (by dsimp [f_s] at hEqS; linarith)
          have hb_eq : b_fn x₁ = b_fn x₂ :=
            mul_left_cancel₀ (mul_ne_zero hσr_ne (ne_of_gt hρ_pos))
              (by dsimp [f_r] at hEqR; linarith)
          have h1_eq : x₁ 1 = x₂ 1 :=
            mul_left_cancel₀ (ne_of_gt hρ_pos) (by dsimp [f_t] at hEqT; linarith)
          have h0_eq : x₁ 0 = x₂ 0 := by
            rw [← (hab_ident x₁).2, ← (hab_ident x₂).2, ha_eq, hb_eq]
          have h2_eq : x₁ 2 = x₂ 2 := by
            rw [← (hab_ident x₁).1, ← (hab_ident x₂).1, ha_eq, hb_eq]
          exact hR3_ext h0_eq h1_eq h2_eq
        · intro x hx
          obtain ⟨ha_bd, hb_bd⟩ := hab_bounds hx
          have hu_bd : |ρ' * a_fn x| ≤ 1 / 8 := by
            rw [abs_mul, abs_of_pos hρ_pos]; nlinarith
          obtain ⟨_, hs_Ioo, _, _⟩ := hSigmaS_props hs_eq hu_bd
          have hs_eq' : f_s x = s_star + σ_s * (ρ' * a_fn x) := by dsimp [f_s]; ring
          have ht_Ioo : f_t x ∈ Set.Ioo (-1 : ℝ) 1 :=
            ht_shift_Ioo hρ_pos (by linarith) (hx 1)
          have hr_Ioo : f_r x ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2) := by
            rcases abs_le.mp hb_bd with ⟨hb_lo, hb_hi⟩
            rcases hr_eq with hr_in_eq | hr_out_eq
            · have hσr : σ_r = 1 := by dsimp [σ_r]; simp only [hr_in_eq, ↓reduceIte]
              dsimp [f_r]; rw [hσr, hr_in_eq]
              constructor <;> nlinarith
            · have hne_in : r_star ≠ r_in' := by linarith
              have hσr : σ_r = -1 := by dsimp [σ_r]; simp only [hne_in, ↓reduceIte]
              dsimp [f_r]; rw [hσr, hr_out_eq]
              constructor <;> nlinarith
          rw [hs_eq']
          exact ⟨hs_Ioo, ht_Ioo, hr_Ioo⟩
        · intro x hx
          obtain ⟨ha_bd, _⟩ := hab_bounds hx
          have hu_bd : |ρ' * a_fn x| ≤ 1 / 8 := by
            rw [abs_mul, abs_of_pos hρ_pos]; nlinarith
          obtain ⟨_, _, hs_band, _⟩ := hSigmaS_props hs_eq hu_bd
          have hs_eq' : f_s x = s_star + σ_s * (ρ' * a_fn x) := by dsimp [f_s]; ring
          rw [hs_eq']
          rcases hs_band with hL | hR
          · exact Or.inr (Or.inr (Or.inl hL))
          · exact Or.inr (Or.inr (Or.inr hR))
        · intro x hx
          obtain ⟨ha_bd, hb_bd⟩ := hab_bounds hx
          rcases abs_le.mp hb_bd with ⟨hb_lo, hb_hi⟩
          have hu_bd : |ρ' * a_fn x| ≤ 1 / 8 := by
            rw [abs_mul, abs_of_pos hρ_pos]; nlinarith
          obtain ⟨_, _, _, hs_iff⟩ := hSigmaS_props hs_eq hu_bd
          have hs_eq' : f_s x = s_star + σ_s * (ρ' * a_fn x) := by dsimp [f_s]; ring
          have ha_iff : |f_s x| ≤ 3 / 4 ↔ 0 ≤ a_fn x := by
            rw [hs_eq', hs_iff]
            exact ⟨fun h => nonneg_of_mul_nonneg_right h hρ_pos,
              fun h => mul_nonneg (le_of_lt hρ_pos) h⟩
          have hb_iff : (r_in' ≤ f_r x ∧ f_r x ≤ r_out') ↔ 0 ≤ b_fn x := by
            rcases hr_eq with hr_in_eq | hr_out_eq
            · have hσr : σ_r = 1 := by dsimp [σ_r]; simp only [hr_in_eq, ↓reduceIte]
              dsimp [f_r]; rw [hσr, hr_in_eq]
              constructor
              · intro h; nlinarith [h.1]
              · intro h; exact ⟨by nlinarith, by nlinarith⟩
            · have hne_in : r_star ≠ r_in' := by linarith
              have hσr : σ_r = -1 := by dsimp [σ_r]; simp only [hne_in, ↓reduceIte]
              dsimp [f_r]; rw [hσr, hr_out_eq]
              constructor
              · intro h; nlinarith [h.2]
              · intro h; exact ⟨by nlinarith, by nlinarith⟩
          rw [ha_iff, hb_iff, hab_nonneg_iff x]
      · 
        have hr_ne_in : r_star ≠ r_in' := fun h => hr_eq (Or.inl h)
        have hr_ne_out : r_star ≠ r_out' := fun h => hr_eq (Or.inr h)
        have hr_gt : r_in' < r_star := lt_of_le_of_ne hr_mem.1 hr_ne_in.symm
        have hr_lt : r_star < r_out' := lt_of_le_of_ne hr_mem.2 hr_ne_out
        let m₁ : ℝ := min (1 - |t_star|) (1 / 4)
        let m₂ : ℝ := min (r_star - r_in') (r_out' - r_star)
        let ρ' : ℝ := (1 / 4) * min m₁ m₂
        have hρ_pos : 0 < ρ' :=
          mul_pos (by norm_num) (lt_min (lt_min (by linarith) (by norm_num))
            (lt_min (by linarith) (by linarith)))
        have hρ_t : ρ' ≤ (1 / 4) * (1 - |t_star|) :=
          mul_le_mul_of_nonneg_left (le_trans (min_le_left _ _) (min_le_left _ _)) (by norm_num)
        have hρ_116 : ρ' ≤ 1 / 16 := by
          have : min m₁ m₂ ≤ 1 / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
          dsimp only [ρ']; linarith
        have hρ_rin : ρ' ≤ (1 / 4) * (r_star - r_in') :=
          mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (min_le_left _ _)) (by norm_num)
        have hρ_rout : ρ' ≤ (1 / 4) * (r_out' - r_star) :=
          mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (min_le_right _ _)) (by norm_num)
        let f_s : R3 → ℝ := fun x => s_star + (σ_s * ρ') * x 2
        let f_t : R3 → ℝ := fun x => t_star + ρ' * x 1
        let f_r : R3 → ℝ := fun x => r_star + ρ' * x 0
        have hσs_ne : σ_s ≠ 0 := (hSigmaS_props hs_eq (by norm_num : |(0 : ℝ)| ≤ 1 / 8)).1
        refine ⟨f_s, f_t, f_r,
          hGPA_add (hGPA_const s_star) (hGPA_smul (σ_s * ρ') _ hGPA_coord2),
          hGPA_add (hGPA_const t_star) (hGPA_smul ρ' _ hGPA_coord1),
          hGPA_add (hGPA_const r_star) (hGPA_smul ρ' _ hGPA_coord0),
          by dsimp [f_s]; ring,
          by dsimp [f_t]; ring,
          by dsimp [f_r]; ring,
          ?_, ?_, ?_, ?_⟩
        · intro x₁ _ x₂ _ hEqS hEqT hEqR
          exact hR3_ext
            (mul_left_cancel₀ (ne_of_gt hρ_pos) (by dsimp [f_r] at hEqR; linarith))
            (mul_left_cancel₀ (ne_of_gt hρ_pos) (by dsimp [f_t] at hEqT; linarith))
            (mul_left_cancel₀ (mul_ne_zero hσs_ne (ne_of_gt hρ_pos))
              (by dsimp [f_s] at hEqS; linarith))
        · intro x hx
          have hu_bd : |ρ' * x 2| ≤ 1 / 8 := by
            rw [abs_mul, abs_of_pos hρ_pos]; nlinarith [hx 2]
          obtain ⟨_, hs_Ioo, _, _⟩ := hSigmaS_props hs_eq hu_bd
          have hs_eq' : f_s x = s_star + σ_s * (ρ' * x 2) := by dsimp [f_s]; ring
          rcases abs_le.mp (hx 0) with ⟨hx0_lo, hx0_hi⟩
          rw [hs_eq']
          refine ⟨hs_Ioo, ht_shift_Ioo hρ_pos hρ_t (hx 1), ?_⟩
          dsimp [f_r]; constructor <;> nlinarith
        · intro x hx
          have hu_bd : |ρ' * x 2| ≤ 1 / 8 := by
            rw [abs_mul, abs_of_pos hρ_pos]; nlinarith [hx 2]
          obtain ⟨_, _, hs_band, _⟩ := hSigmaS_props hs_eq hu_bd
          have hs_eq' : f_s x = s_star + σ_s * (ρ' * x 2) := by dsimp [f_s]; ring
          rw [hs_eq']
          rcases hs_band with hL | hR
          · exact Or.inr (Or.inr (Or.inl hL))
          · exact Or.inr (Or.inr (Or.inr hR))
        · intro x hx
          have hu_bd : |ρ' * x 2| ≤ 1 / 8 := by
            rw [abs_mul, abs_of_pos hρ_pos]; nlinarith [hx 2]
          obtain ⟨_, _, _, hs_iff⟩ := hSigmaS_props hs_eq hu_bd
          have hs_eq' : f_s x = s_star + σ_s * (ρ' * x 2) := by dsimp [f_s]; ring
          rcases abs_le.mp (hx 0) with ⟨hx0_lo, hx0_hi⟩
          have hr_in_core : r_in' ≤ f_r x ∧ f_r x ≤ r_out' := by
            dsimp [f_r]; constructor <;> nlinarith
          constructor
          · intro h
            rw [hs_eq', hs_iff] at h
            exact nonneg_of_mul_nonneg_right h.1 hρ_pos
          · intro hx2
            rw [hs_eq', hs_iff]
            exact ⟨mul_nonneg (le_of_lt hρ_pos) hx2, hr_in_core⟩
    · 
      have hs_lt : |s_star| < 3 / 4 := lt_of_le_of_ne hs_le hs_eq
      have hr_cases : r_star = r_in' ∨ r_star = r_out' := by
        rcases hbdry with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr h2
        · exact False.elim (hs_eq h3)
      rcases hr_cases with rfl | rfl
      · 
        let m₁ : ℝ := min (1 - |t_star|) (3 / 4 - |s_star|)
        let m₂ : ℝ := min (r_in' - 1 / 4) (r_in - r_in')
        let ρ' : ℝ := (1 / 4) * min m₁ m₂
        have hρ_pos : 0 < ρ' :=
          mul_pos (by norm_num) (lt_min (lt_min (by linarith) (by linarith))
            (lt_min (by linarith) (by linarith)))
        have hρ_t : ρ' ≤ (1 / 4) * (1 - |t_star|) :=
          mul_le_mul_of_nonneg_left (le_trans (min_le_left _ _) (min_le_left _ _)) (by norm_num)
        have hρ_s : ρ' ≤ (1 / 4) * (3 / 4 - |s_star|) :=
          mul_le_mul_of_nonneg_left (le_trans (min_le_left _ _) (min_le_right _ _)) (by norm_num)
        have hρ_r1 : ρ' ≤ (1 / 4) * (r_in' - 1 / 4) :=
          mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (min_le_left _ _)) (by norm_num)
        have hρ_r2 : ρ' ≤ (1 / 4) * (r_in - r_in') :=
          mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (min_le_right _ _)) (by norm_num)
        let f_s : R3 → ℝ := fun x => s_star + ρ' * x 0
        let f_t : R3 → ℝ := fun x => t_star + ρ' * x 1
        let f_r : R3 → ℝ := fun x => r_in' + ρ' * x 2
        refine ⟨f_s, f_t, f_r,
          hGPA_add (hGPA_const s_star) (hGPA_smul ρ' _ hGPA_coord0),
          hGPA_add (hGPA_const t_star) (hGPA_smul ρ' _ hGPA_coord1),
          hGPA_add (hGPA_const r_in') (hGPA_smul ρ' _ hGPA_coord2),
          by dsimp [f_s]; ring,
          by dsimp [f_t]; ring,
          by dsimp [f_r]; ring,
          ?_, ?_, ?_, ?_⟩
        · intro x₁ _ x₂ _ hEqS hEqT hEqR
          exact hR3_ext
            (mul_left_cancel₀ (ne_of_gt hρ_pos) (by dsimp [f_s] at hEqS; linarith))
            (mul_left_cancel₀ (ne_of_gt hρ_pos) (by dsimp [f_t] at hEqT; linarith))
            (mul_left_cancel₀ (ne_of_gt hρ_pos) (by dsimp [f_r] at hEqR; linarith))
        · intro x hx
          obtain ⟨hsx_lo, hsx_hi⟩ := hs_shift_34 hρ_pos hρ_s (hx 0)
          rcases abs_le.mp (hx 2) with ⟨hx2_lo, hx2_hi⟩
          refine ⟨⟨by dsimp [f_s]; linarith, by dsimp [f_s]; linarith⟩,
            ht_shift_Ioo hρ_pos hρ_t (hx 1), ?_⟩
          dsimp [f_r]; constructor <;> nlinarith
        · intro x hx
          rcases abs_le.mp (hx 2) with ⟨_, hx2_hi⟩
          left; dsimp [f_r]; nlinarith
        · intro x hx
          obtain ⟨hsx_lo, hsx_hi⟩ := hs_shift_34 hρ_pos hρ_s (hx 0)
          rcases abs_le.mp (hx 2) with ⟨hx2_lo, hx2_hi⟩
          have hs_in : |f_s x| ≤ 3 / 4 := by
            dsimp [f_s]; exact abs_le.mpr ⟨by linarith, by linarith⟩
          constructor
          · intro h; dsimp [f_r] at h; nlinarith [h.2.1]
          · intro hx2; exact ⟨hs_in, by dsimp [f_r]; nlinarith, by dsimp [f_r]; nlinarith⟩
      · 
        let m₁ : ℝ := min (1 - |t_star|) (3 / 4 - |s_star|)
        let m₂ : ℝ := min (r_out' - r_out) (1 / 2 - r_out')
        let ρ' : ℝ := (1 / 4) * min m₁ m₂
        have hρ_pos : 0 < ρ' :=
          mul_pos (by norm_num) (lt_min (lt_min (by linarith) (by linarith))
            (lt_min (by linarith) (by linarith)))
        have hρ_t : ρ' ≤ (1 / 4) * (1 - |t_star|) :=
          mul_le_mul_of_nonneg_left (le_trans (min_le_left _ _) (min_le_left _ _)) (by norm_num)
        have hρ_s : ρ' ≤ (1 / 4) * (3 / 4 - |s_star|) :=
          mul_le_mul_of_nonneg_left (le_trans (min_le_left _ _) (min_le_right _ _)) (by norm_num)
        have hρ_r1 : ρ' ≤ (1 / 4) * (r_out' - r_out) :=
          mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (min_le_left _ _)) (by norm_num)
        have hρ_r2 : ρ' ≤ (1 / 4) * (1 / 2 - r_out') :=
          mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (min_le_right _ _)) (by norm_num)
        let f_s : R3 → ℝ := fun x => s_star + ρ' * x 0
        let f_t : R3 → ℝ := fun x => t_star + ρ' * x 1
        let f_r : R3 → ℝ := fun x => r_out' + (-ρ') * x 2
        refine ⟨f_s, f_t, f_r,
          hGPA_add (hGPA_const s_star) (hGPA_smul ρ' _ hGPA_coord0),
          hGPA_add (hGPA_const t_star) (hGPA_smul ρ' _ hGPA_coord1),
          hGPA_add (hGPA_const r_out') (hGPA_smul (-ρ') _ hGPA_coord2),
          by dsimp [f_s]; ring,
          by dsimp [f_t]; ring,
          by dsimp [f_r]; ring,
          ?_, ?_, ?_, ?_⟩
        · intro x₁ _ x₂ _ hEqS hEqT hEqR
          exact hR3_ext
            (mul_left_cancel₀ (ne_of_gt hρ_pos) (by dsimp [f_s] at hEqS; linarith))
            (mul_left_cancel₀ (ne_of_gt hρ_pos) (by dsimp [f_t] at hEqT; linarith))
            (mul_left_cancel₀ (neg_ne_zero.mpr (ne_of_gt hρ_pos))
              (by dsimp [f_r] at hEqR; linarith))
        · intro x hx
          obtain ⟨hsx_lo, hsx_hi⟩ := hs_shift_34 hρ_pos hρ_s (hx 0)
          rcases abs_le.mp (hx 2) with ⟨hx2_lo, hx2_hi⟩
          refine ⟨⟨by dsimp [f_s]; linarith, by dsimp [f_s]; linarith⟩,
            ht_shift_Ioo hρ_pos hρ_t (hx 1), ?_⟩
          dsimp [f_r]; constructor <;> nlinarith
        · intro x hx
          rcases abs_le.mp (hx 2) with ⟨_, hx2_hi⟩
          exact Or.inr (Or.inl (by dsimp [f_r]; nlinarith))
        · intro x hx
          obtain ⟨hsx_lo, hsx_hi⟩ := hs_shift_34 hρ_pos hρ_s (hx 0)
          rcases abs_le.mp (hx 2) with ⟨hx2_lo, hx2_hi⟩
          have hs_in : |f_s x| ≤ 3 / 4 := by
            dsimp [f_s]; exact abs_le.mpr ⟨by linarith, by linarith⟩
          constructor
          · intro h; dsimp [f_r] at h; nlinarith [h.2.2]
          · intro hx2; exact ⟨hs_in, by dsimp [f_r]; nlinarith, by dsimp [f_r]; nlinarith⟩

  
  
  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)

  let V_all : Set R3 :=
    {u : R3 | 1 / 4 < plTorusDist u ∧ plTorusDist u < 1 / 2 ∧
      (((plTorusDist u < r_in ∨ r_out < plTorusDist u) ∧ (u 0 < 0 ∨ 1 / 4 < |u 1|)) ∨
       (0 < u 0 ∧ 1 / 4 < |u 1| ∧ |u 1| < 5 / 16))}
  have hOpen_Vall : IsOpen V_all :=
    (isOpen_lt continuous_const hCont_dist).inter
      ((isOpen_lt hCont_dist continuous_const).inter
        ((((isOpen_lt hCont_dist continuous_const).union
            (isOpen_lt continuous_const hCont_dist)).inter
          ((isOpen_lt (hCont_coord 0) continuous_const).union
            (isOpen_lt continuous_const (hCont_coord 1).abs))).union
         ((isOpen_lt continuous_const (hCont_coord 0)).inter
          ((isOpen_lt continuous_const (hCont_coord 1).abs).inter
            (isOpen_lt (hCont_coord 1).abs continuous_const)))))
  have hSub_Vall : V_all ⊆ tubeCollarSet r_in r_out := by
    intro u ⟨hd_lo, hd_hi, hcases⟩
    have hu_shell : u ∈ plTorusShell (1 / 4) (1 / 2) := ⟨le_of_lt hd_lo, le_of_lt hd_hi⟩
    rcases hcases with ⟨h_rad, h_lon⟩ | ⟨hu0_pos, hu1_lo, hu1_hi⟩
    · have hu_tube : u ∈ shellPieceTube :=
        ⟨hu_shell, h_lon.imp le_of_lt le_of_lt⟩
      rcases h_rad with hd_in | hd_out
      · exact Or.inl (Or.inr ⟨hu_tube, le_of_lt hd_in⟩)
      · exact Or.inl (Or.inl ⟨hu_tube, le_of_lt hd_out⟩)
    · have hu_tube : u ∈ shellPieceTube := ⟨hu_shell, Or.inr (le_of_lt hu1_lo)⟩
      have hu_ann : u ∈ shellPieceAnnWide := ⟨hu_shell, le_of_lt hu0_pos, le_of_lt hu1_hi⟩
      rcases le_total r_out (plTorusDist u) with hout | hout
      · exact Or.inl (Or.inl ⟨hu_tube, hout⟩)
      · rcases le_total (plTorusDist u) r_in with hin | hin
        · exact Or.inl (Or.inr ⟨hu_tube, hin⟩)
        · exact Or.inr ⟨hu_ann, hu_tube, hin, hout⟩
  have hVall_int : V_all ⊆ interior (tubeCollarSet r_in r_out) :=
    interior_maximal hSub_Vall hOpen_Vall

  have hClosed_cube1 : IsClosed (closedCube3 1) := by
    have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hComp_cube1 : IsCompact (closedCube3 1) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 5) hClosed_cube1 ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    have hsq0 : |x 0| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (x 0)]
    have hsq1 : |x 1| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (x 1)]
    have hsq2 : |x 2| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (x 2)]
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg x]
  have hOpen_cube1 : IsOpen (openCube3 1) := by
    have hEq : openCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| < 1} := by
      ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
  have hOpenSub_cube1 : openCube3 1 ⊆ closedCube3 1 := fun _ hx i => le_of_lt (hx i)
  have hZero_int_cube1 : (0 : R3) ∈ interior (closedCube3 1) := by
    refine interior_maximal hOpenSub_cube1 hOpen_cube1 ?_
    intro i; rw [hZeroCoord i]; norm_num

  let unitCubeCell : PolyCell3 :=
    [(BraidClosure.mkR3 1 0 0, 1), (BraidClosure.mkR3 (-1) 0 0, 1),
     (BraidClosure.mkR3 0 1 0, 1), (BraidClosure.mkR3 0 (-1) 0, 1),
     (BraidClosure.mkR3 0 0 1, 1), (BraidClosure.mkR3 0 0 (-1), 1)]
  have hUnitCell_eq : polyCellSet unitCubeCell = closedCube3 1 := by
    ext x
    simp only [polyCellSet, unitCubeCell, closedCube3, Set.mem_ofPred_eq,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hInnerMk]
    constructor
    · rintro ⟨h0p, h0n, h1p, h1n, h2p, h2n⟩ i
      fin_cases i
      · change |x 0| ≤ 1; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · change |x 1| ≤ 1; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · change |x 2| ≤ 1; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · intro hx
      rcases abs_le.mp (hx 0) with ⟨h0a, h0b⟩
      rcases abs_le.mp (hx 1) with ⟨h1a, h1b⟩
      rcases abs_le.mp (hx 2) with ⟨h2a, h2b⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hPart_unit : IsPolyCellPartition (closedCube3 1) [unitCubeCell] := by
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      simp only [List.mem_singleton] at hH
      rw [hH, hUnitCell_eq]
      exact ⟨0, hZero_int_cube1⟩
    · intro i j hij
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      exact False.elim (hij (Fin.ext (by omega)))
    · ext x
      simp [hUnitCell_eq]

  
  
  
  intro u_star hu_star
  rcases hu_star with ⟨⟨hr_star_lo, hr_star_hi, hu_star_core⟩, hu_star_bdry⟩
  obtain ⟨h_in_lo, _, _, _, _, h_out_hi⟩ := hr_chain
  let r_star : ℝ := plTorusDist u_star
  let M_star : ℝ := max (|u_star 0|) (|u_star 1|)
  let q1_star : ℝ := M_star - 2
  let q2_star : ℝ := u_star 2
  let σ : ℝ := if 0 ≤ q2_star then -1 else 1

  have hr_star_316 : r_star ∈ Set.Icc (3 / 16 : ℝ) (9 / 16) :=
    ⟨by dsimp [r_star]; linarith, by dsimp [r_star]; linarith⟩
  have hq1_star_abs : |q1_star| ≤ r_star := le_max_left (|M_star - 2|) (|u_star 2|)
  have hM_star_Icc : M_star ∈ Set.Icc (23 / 16 : ℝ) (41 / 16) := by
    rcases abs_le.mp hq1_star_abs with ⟨hlo, hhi⟩
    dsimp only [q1_star] at hlo hhi
    exact ⟨by linarith [hr_star_316.2], by linarith [hr_star_316.2]⟩
  have hσ_sq : σ * σ = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσq2_nonpos : σ * q2_star ≤ 0 := by
    dsimp [σ]; split_ifs with h <;> linarith
  have hmax_star_cs : max (|q1_star|) (|σ * q2_star|) = r_star := by
    rw [abs_mul, hσ_abs, one_mul]
    rfl

  obtain ⟨t_star, ht_star_Ioo, hq1_tstar, hw2_tstar⟩ :=
    hcS_surj hr_star_316 hmax_star_cs hσq2_nonpos
  obtain ⟨s_star, hs_star_Icc, hu0_sstar, hu1_sstar⟩ :=
    hLon_surj hM_star_Icc (rfl : max (|u_star 0|) (|u_star 1|) = M_star) hu_star_core

  have hs_star_abs : |s_star| ≤ 3 / 4 := abs_le.mpr hs_star_Icc
  have ht_star_abs : |t_star| < 1 := abs_lt.mpr ht_star_Ioo
  have hbdry_param : r_star = r_in' ∨ r_star = r_out' ∨ |s_star| = 3 / 4 := by
    rcases hu_star_bdry with h1 | h2 | ⟨hu0_pos, hu1_eq⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · rw [← hu0_sstar] at hu0_pos
      rw [← hu1_sstar] at hu1_eq
      exact Or.inr (Or.inr (hLon_east_bdry hs_star_Icc hM_star_Icc hu0_pos hu1_eq))

  obtain ⟨f_s, f_t, f_r, hGPA_fs, hGPA_ft, hGPA_fr,
      hfs0, hft0, hfr0, hInj_f, hBox_f, hCol_f, hCore_f⟩ :=
    hUnfold hs_star_abs ht_star_abs ⟨hr_star_lo, hr_star_hi⟩ hbdry_param

  let f_M : R3 → ℝ := fun x => 2 + q1_fn (f_t x) (f_r x)
  let f_0 : R3 → ℝ := fun x => u0_fn (f_s x) (f_M x)
  let f_1 : R3 → ℝ := fun x => u1_fn (f_s x) (f_M x)
  let f_2 : R3 → ℝ := fun x => σ * w2_fn (f_t x) (f_r x)
  let ψ : R3 → R3 := fun x => BraidClosure.mkR3 (f_0 x) (f_1 x) (f_2 x)
  let K : Set R3 := ψ '' closedCube3 1

  obtain ⟨hGPA_q1, hGPA_w2⟩ := hGPA_cstrip hGPA_ft hGPA_fr
  have hGPA_fM : IsGlobalPA f_M := hGPA_add (hGPA_const 2) hGPA_q1
  obtain ⟨hGPA_f0, hGPA_f1⟩ := hGPA_lon hGPA_fs hGPA_fM
  have hGPA_f2 : IsGlobalPA f_2 := hGPA_smul σ _ hGPA_w2
  have hPA_ψ : IsPiecewiseAffineMapOn (closedCube3 1) ψ :=
    hGPA_mk (closedCube3 1) [unitCubeCell] f_0 f_1 f_2 hPart_unit hGPA_f0 hGPA_f1 hGPA_f2

  have hψ_zero : ψ 0 = u_star := by
    have hfM0 : f_M 0 = M_star := by
      dsimp only [f_M, q1_star] at hq1_tstar ⊢
      rw [hft0, hfr0, hq1_tstar]; ring
    apply hR3_ext
    · dsimp only [ψ, f_0]; rw [hMk0, hfs0, hfM0, hu0_sstar]
    · dsimp only [ψ, f_1]; rw [hMk1, hfs0, hfM0, hu1_sstar]
    · dsimp only [ψ, f_2]; rw [hMk2, hft0, hfr0, hw2_tstar]
      calc σ * (σ * q2_star) = (σ * σ) * q2_star := by ring
        _ = u_star 2 := by rw [hσ_sq, one_mul]

  have hψ_geom : ∀ {x : R3}, x ∈ closedCube3 1 →
      f_s x ∈ Set.Icc (-1 : ℝ) 1 ∧
      f_t x ∈ Set.Icc (-1 : ℝ) 1 ∧
      f_r x ∈ Set.Icc (3 / 16 : ℝ) (9 / 16) ∧
      f_M x ∈ Set.Icc (23 / 16 : ℝ) (41 / 16) ∧
      max (|(ψ x) 0|) (|(ψ x) 1|) - 2 = q1_fn (f_t x) (f_r x) ∧
      plTorusDist (ψ x) = f_r x := by
    intro x hx
    obtain ⟨hfs_Ioo, hft_Ioo, hfr_Ioo⟩ := hBox_f x hx
    have hfs_Icc : f_s x ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_of_lt hfs_Ioo.1, le_of_lt hfs_Ioo.2⟩
    have hft_Icc : f_t x ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_of_lt hft_Ioo.1, le_of_lt hft_Ioo.2⟩
    have hfr_316 : f_r x ∈ Set.Icc (3 / 16 : ℝ) (9 / 16) :=
      ⟨by linarith [hfr_Ioo.1], by linarith [hfr_Ioo.2]⟩
    have hcs_max := hcS_max hft_Icc hfr_316
    have hq1_abs : |q1_fn (f_t x) (f_r x)| ≤ f_r x := calc
      |q1_fn (f_t x) (f_r x)| ≤ max (|q1_fn (f_t x) (f_r x)|) (|w2_fn (f_t x) (f_r x)|) :=
        le_max_left _ _
      _ = f_r x := hcs_max
    rcases abs_le.mp hq1_abs with ⟨hq1_lo, hq1_hi⟩
    have hfM_Icc : f_M x ∈ Set.Icc (23 / 16 : ℝ) (41 / 16) :=
      ⟨by dsimp [f_M]; linarith [hfr_316.2], by dsimp [f_M]; linarith [hfr_316.2]⟩
    have hmax_xy : max (|(ψ x) 0|) (|(ψ x) 1|) = f_M x := by
      dsimp only [ψ]; rw [hMk0, hMk1]; exact hLon_max hfs_Icc hfM_Icc
    have hrad_eq : max (|(ψ x) 0|) (|(ψ x) 1|) - 2 = q1_fn (f_t x) (f_r x) := by
      rw [hmax_xy]; dsimp only [f_M]; ring
    have hz_abs : |(ψ x) 2| = |w2_fn (f_t x) (f_r x)| := by
      dsimp only [ψ, f_2]; rw [hMk2, abs_mul, hσ_abs, one_mul]
    have hdist_eq : plTorusDist (ψ x) = f_r x := by
      unfold plTorusDist; rw [hrad_eq, hz_abs, hcs_max]
    exact ⟨hfs_Icc, hft_Icc, hfr_316, hfM_Icc, hrad_eq, hdist_eq⟩

  have hInj_ψ : Set.InjOn ψ (closedCube3 1) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    obtain ⟨hfs₁, hft₁, hfr₁, hfM₁, hrad₁, hdist₁⟩ := hψ_geom hx₁
    obtain ⟨hfs₂, hft₂, _, _, hrad₂, hdist₂⟩ := hψ_geom hx₂
    have hEq_r : f_r x₁ = f_r x₂ := by rw [← hdist₁, ← hdist₂, hEq]
    have hEq_q1 : q1_fn (f_t x₁) (f_r x₁) = q1_fn (f_t x₂) (f_r x₁) := by
      rw [← hrad₁, hEq, hrad₂, hEq_r]
    have hEq_w2 : w2_fn (f_t x₁) (f_r x₁) = w2_fn (f_t x₂) (f_r x₁) := by
      have h2 : (ψ x₁) 2 = (ψ x₂) 2 := congrArg (fun u : R3 => u 2) hEq
      dsimp only [ψ, f_2] at h2
      rw [hMk2, hMk2, ← hEq_r] at h2
      calc w2_fn (f_t x₁) (f_r x₁)
          = (σ * σ) * w2_fn (f_t x₁) (f_r x₁) := by rw [hσ_sq, one_mul]
        _ = σ * (σ * w2_fn (f_t x₁) (f_r x₁)) := by ring
        _ = σ * (σ * w2_fn (f_t x₂) (f_r x₁)) := by rw [h2]
        _ = (σ * σ) * w2_fn (f_t x₂) (f_r x₁) := by ring
        _ = w2_fn (f_t x₂) (f_r x₁) := by rw [hσ_sq, one_mul]
    have hEq_t : f_t x₁ = f_t x₂ :=
      hcS_inj hfr₁ hft₁ hft₂ (Prod.ext hEq_q1 hEq_w2)
    have hEq_M : f_M x₁ = f_M x₂ := by dsimp [f_M]; rw [hEq_t, hEq_r]
    have hEq_u0 : u0_fn (f_s x₁) (f_M x₁) = u0_fn (f_s x₂) (f_M x₁) := by
      have h0 : (ψ x₁) 0 = (ψ x₂) 0 := congrArg (fun u : R3 => u 0) hEq
      dsimp only [ψ, f_0] at h0; rwa [hMk0, hMk0, ← hEq_M] at h0
    have hEq_u1 : u1_fn (f_s x₁) (f_M x₁) = u1_fn (f_s x₂) (f_M x₁) := by
      have h1 : (ψ x₁) 1 = (ψ x₂) 1 := congrArg (fun u : R3 => u 1) hEq
      dsimp only [ψ, f_1] at h1; rwa [hMk1, hMk1, ← hEq_M] at h1
    have hEq_s : f_s x₁ = f_s x₂ :=
      hLon_inj hfM₁ hfs₁ hfs₂ (Prod.ext hEq_u0 hEq_u1)
    exact hInj_f x₁ hx₁ x₂ hx₂ hEq_s hEq_t hEq_r

  obtain ⟨hOpen_img, ⟨ψ_inv, hPL_ψ⟩⟩ :=
    hPAOpen.1 (closedCube3 1) ψ hComp_cube1 hPA_ψ hInj_ψ

  refine ⟨K, ψ, ψ_inv,
    hComp_cube1.image_of_continuousOn hPL_ψ.1.1,
    ?_, ?_, hPL_ψ, ?_⟩
  · 
    rintro _ ⟨x, hx, rfl⟩
    apply hVall_int
    obtain ⟨hfs_Icc, _, _, hfM_Icc, _, hdist_eq⟩ := hψ_geom hx
    obtain ⟨_, _, hfr_Ioo⟩ := hBox_f x hx
    have h0_eq : (ψ x) 0 = u0_fn (f_s x) (f_M x) := hMk0 _ _ _
    have h1_eq : (ψ x) 1 = u1_fn (f_s x) (f_M x) := hMk1 _ _ _
    refine ⟨by rw [hdist_eq]; exact hfr_Ioo.1, by rw [hdist_eq]; exact hfr_Ioo.2, ?_⟩
    rcases hCol_f x hx with h_in | h_out | h_latL | h_latR
    · left
      rw [hdist_eq, h0_eq, h1_eq]
      exact ⟨Or.inl h_in, hLon_tube_open hfs_Icc hfM_Icc⟩
    · left
      rw [hdist_eq, h0_eq, h1_eq]
      exact ⟨Or.inr h_out, hLon_tube_open hfs_Icc hfM_Icc⟩
    · right
      rw [h0_eq, h1_eq]
      exact hLon_lat_band hfM_Icc (Or.inl h_latL)
    · right
      rw [h0_eq, h1_eq]
      exact hLon_lat_band hfM_Icc (Or.inr h_latR)
  · 
    have hSub_int : ψ '' interior (closedCube3 1) ⊆ interior K :=
      interior_maximal (Set.image_mono interior_subset) hOpen_img
    rw [← hψ_zero]
    exact hSub_int (Set.mem_image_of_mem ψ hZero_int_cube1)
  · 
    have hCore_ψ_iff : ∀ {x : R3}, x ∈ closedCube3 1 →
        (ψ x ∈ tubeModelCore r_in' r_out' ↔ 0 ≤ x 2) := by
      intro x hx
      obtain ⟨hfs_Icc, _, _, hfM_Icc, _, hdist_eq⟩ := hψ_geom hx
      change (r_in' ≤ plTorusDist (ψ x) ∧ plTorusDist (ψ x) ≤ r_out' ∧
        ((ψ x) 0 ≤ 0 ∨ 9 / 32 ≤ |(ψ x) 1|)) ↔ 0 ≤ x 2
      rw [hdist_eq, show (ψ x) 0 = u0_fn (f_s x) (f_M x) from hMk0 _ _ _,
        show (ψ x) 1 = u1_fn (f_s x) (f_M x) from hMk1 _ _ _,
        hLon_core_iff hfs_Icc hfM_Icc]
      calc (r_in' ≤ f_r x ∧ f_r x ≤ r_out' ∧ |f_s x| ≤ 3 / 4)
          ↔ (|f_s x| ≤ 3 / 4 ∧ r_in' ≤ f_r x ∧ f_r x ≤ r_out') := by tauto
        _ ↔ 0 ≤ x 2 := hCore_f x hx
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy_core⟩
      exact ⟨x, ⟨hx, (hCore_ψ_iff hx).mp hy_core⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hx2⟩, rfl⟩
      exact ⟨Set.mem_image_of_mem ψ hx, (hCore_ψ_iff hx).mpr hx2⟩


theorem model_tube_trough_chart_and_poly_partitions (hPAOpen : PAOpenAndSubPartitionProp)
    (hGPA_aff : ∀ (w : R3) (c : ℝ), IsGlobalPA (fun x => inner ℝ w x + c))
    (hGPA_smul : ∀ (a : ℝ) (f : R3 → ℝ), IsGlobalPA f → IsGlobalPA (fun x => a * f x))
    (hGPA_ops : ∀ f g : R3 → ℝ, IsGlobalPA f → IsGlobalPA g →
      IsGlobalPA (fun x => f x + g x) ∧
      IsGlobalPA (fun x => f x - g x) ∧
      IsGlobalPA (fun x => max (f x) (g x)) ∧
      IsGlobalPA (fun x => min (f x) (g x)))
    (hGPA_mk : ∀ (X : Set R3) (cells_X : List PolyCell3) (f₀ f₁ f₂ : R3 → ℝ),
      IsPolyCellPartition X cells_X →
      IsGlobalPA f₀ → IsGlobalPA f₁ → IsGlobalPA f₂ →
      IsPiecewiseAffineMapOn X (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x))) :
    ModelPeelGeometryProp ∧
    StaticDiskCutPolyProp ∧
    ∀ (r_in r_out : ℝ),
      r_in ∈ Set.Ioo (1 / 4 : ℝ) (9 / 32) →
      r_out ∈ Set.Ioo (15 / 32 : ℝ) (1 / 2) →
      let r_in' : ℝ := (1 / 4 + r_in) / 2
      let r_out' : ℝ := (r_out + 1 / 2) / 2
      ∃ Θ_disk Θ_disk_inv : R3 → R3,
        IsPLHomeoOn cubeBox316 shellPieceDiskWide316 Θ_disk Θ_disk_inv ∧
        IsPiecewiseAffineMapOn shellPieceDiskWide Θ_disk_inv ∧
        (∀ w ∈ cubeBox316, max (|(Θ_disk w) 0|) (|(Θ_disk w) 1|) - 2 = w 2) ∧
        (∀ w ∈ cubeBox316, 3 / 8 ≤ max (|w 0|) (|w 1|) → Θ_disk w ∈ tubeCollarSet r_in r_out) ∧
        (∀ w ∈ cubeBox316, max (|w 0|) (|w 1|) ≤ 1 / 2 ↔ Θ_disk w ∈ tubeModelCore r_in' r_out') ∧
        (∀ u ∈ shellPieceDiskWide316,
          max (|(Θ_disk_inv u) 0|) (|(Θ_disk_inv u) 1|) = 1 ↔
            u ∈ (plTorusBdry (1 / 2) ∪ plTorusBdry (1 / 4)) ∪ shellPieceAnn) ∧
        {u : R3 | u ∈ tubeModelCoreRelBdry r_in' r_out' ∧
          |max (|u 0|) (|u 1|) - 2| < 1 / 16 ∧ 0 < u 2} =
          (fun z : R3 => Θ_disk (BraidClosure.mkR3 (z 0 / 2) (z 1 / 2) (z 2))) '' cylStrip116 :=
by
  obtain ⟨hSetPeel, hSetFat⟩ := peel_and_fatbox_set_and_interior_identities
  obtain ⟨hPartPeel, hPartFat⟩ := mitered_sector_and_box_poly_partitions
  have hPeelGeom : ModelPeelGeometryProp := by
    intro r_in r_out hr_in hr_out
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ :=
      hSetPeel r_in r_out hr_in hr_out
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ :=
      hPartPeel r_in r_out hr_in hr_out
    have hCharts :=
      core_rel_bdry_half_cube_charts hPAOpen hGPA_aff hGPA_smul hGPA_ops hGPA_mk
        r_in r_out hr_in hr_out
    exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, p1, p2, p3, p4, p5, p6, hCharts⟩
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := hSetFat
  have hStaticPoly : StaticDiskCutPolyProp := ⟨d1, d2, d3, d4, d5, d6, d7, hPartFat⟩
  obtain ⟨_, _, _, _, ⟨L_wide, hPart_wide⟩, _⟩ := hPartFat
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_maxXY : Continuous (fun x : R3 => max (|x 0|) (|x 1|)) :=
    (hCont_coord 0).abs.max (hCont_coord 1).abs
  have hClosed_box316 : IsClosed cubeBox316 :=
    (isClosed_le hCont_maxXY continuous_const).inter
      (isClosed_le (hCont_coord 2).abs continuous_const)
  have hComp_box316 : IsCompact cubeBox316 := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 5) hClosed_box316 ?_
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right]
    have hm : max (|w 0|) (|w 1|) ≤ 1 := hw.1
    have h0 : |w 0| ≤ 1 := le_trans (le_max_left _ _) hm
    have h1 : |w 1| ≤ 1 := le_trans (le_max_right _ _) hm
    have h2 : |w 2| ≤ 3 / 16 := hw.2
    have hsq0 : |w 0| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (w 0)]
    have hsq1 : |w 1| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (w 1)]
    have hsq2 : |w 2| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (w 2)]
    have hnorm_sq : ‖w‖ ^ 2 = ∑ i : Fin 3, ‖w.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) w
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖w.ofLp 0‖ ^ 2 = |w 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖w.ofLp 1‖ ^ 2 = |w 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖w.ofLp 2‖ ^ 2 = |w 2| ^ 2 := by simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg w]
  have hSub_wide_316 : shellPieceDiskWide ⊆ shellPieceDiskWide316 :=
    fun _ hu => ⟨hu.1, by linarith [hu.2.1], hu.2.2⟩
  refine ⟨hPeelGeom, hStaticPoly, ?_⟩
  intro r_in r_out hr_in hr_out
  obtain ⟨Θ_disk, hPA_Θ, hInj_Θ, hImg_Θ, hΘ_rad, hΘ_col, hΘ_core, hΘ_max1, hΘ_strip⟩ :=
    global_pa_trough_chart_bijection hGPA_aff hGPA_smul hGPA_ops hGPA_mk r_in r_out hr_in hr_out
  obtain ⟨Θ_disk_inv, hPL_Θ_raw⟩ :=
    (hPAOpen.1 cubeBox316 Θ_disk hComp_box316 hPA_Θ hInj_Θ).2
  have hPL_Θ : IsPLHomeoOn cubeBox316 shellPieceDiskWide316 Θ_disk Θ_disk_inv := by
    rwa [hImg_Θ] at hPL_Θ_raw
  have hPA_Θinv_wide : IsPiecewiseAffineMapOn shellPieceDiskWide Θ_disk_inv :=
    hPAOpen.2.2.1 shellPieceDiskWide316 shellPieceDiskWide L_wide Θ_disk_inv
      hPL_Θ.2.1 hSub_wide_316 hPart_wide
  refine ⟨Θ_disk, Θ_disk_inv, hPL_Θ, hPA_Θinv_wide, hΘ_rad, hΘ_col, hΘ_core, ?_, hΘ_strip⟩
  intro u hu
  have hw : Θ_disk_inv u ∈ cubeBox316 := hPL_Θ.2.2.2.1 hu
  have hRight : Θ_disk (Θ_disk_inv u) = u := hPL_Θ.2.2.2.2.2 u hu
  rw [hΘ_max1 (Θ_disk_inv u) hw, hRight]


theorem shrunk_tube_collar_and_peeled_core_manifold (hPAOpen : PAOpenAndSubPartitionProp)
    (hPeelGeom : ModelPeelGeometryProp)
    (V_out O_in N_in O_sub : Set R3)
    (b_out b_in : R3 → R3)
    (σ_ori : ℝ)
    (β_out β_in G_ann : R3 → R3)
    (cells_tube : List PolyCell3)
    (hComp_V : IsCompact V_out)
    (hOpen_Oin : IsOpen O_in)
    (hSub_Oin : O_in ⊆ V_out)
    (hInt_V : interior V_out = O_in)
    (hOpen_Osub : IsOpen O_sub)
    (hSub_Osub : O_sub ⊆ N_in)
    (hInt_N : interior N_in = O_sub)
    (hSub_Nin : N_in ⊆ O_in)
    (hPA_out : IsPiecewiseAffineMapOn (plTorusShell (1 / 2) (3 / 4)) b_out)
    (hInj_out : Set.InjOn b_out (plTorusShell (1 / 2) (3 / 4)))
    (hBdry_out : V_out \ O_in = b_out '' plTorusBdry (1 / 2))
    (hDisj_out : Disjoint V_out (b_out '' (plTorusShell (1 / 2) (3 / 4) \ plTorusBdry (1 / 2))))
    (hPA_in : IsPiecewiseAffineMapOn (plSolidTorus (1 / 4)) b_in)
    (hInj_in : Set.InjOn b_in (plSolidTorus (1 / 4)))
    (hImg_in : b_in '' plSolidTorus (1 / 4) = N_in)
    (hBdry_in : N_in \ O_sub = b_in '' plTorusBdry (1 / 4))
    (hOri_βout : HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out)
    (hInj_βout : Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)))
    (hMaps_βout : Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub))
    (hEq_βout : ∀ u ∈ plTorusBdry (1 / 2), β_out u = b_out u)
    (hProp_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), β_out u ∈ V_out \ O_in ↔ u ∈ plTorusBdry (1 / 2))
    (hAvoid_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), β_out u ∉ N_in)
    (hOri_βin : HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (5 / 16)) β_in)
    (hInj_βin : Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)))
    (hMaps_βin : Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub))
    (hEq_βin : ∀ v ∈ plTorusBdry (1 / 4), β_in v = b_in v)
    (hProp_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), β_in v ∈ N_in \ O_sub ↔ v ∈ plTorusBdry (1 / 4))
    (hInOin_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), β_in v ∈ O_in)
    (hDisj_β : Disjoint (β_out '' plTorusShell (7 / 16) (1 / 2)) (β_in '' plTorusShell (1 / 4) (5 / 16)))
    (hPA_ann : IsPiecewiseAffineMapOn shellPieceAnn G_ann)
    (hOri_ann : HasOrientedPAOn σ_ori shellPieceAnnWide G_ann)
    (hInj_ann_wide : Set.InjOn G_ann shellPieceAnnWide)
    (hImg_ann_wide : G_ann '' shellPieceAnnWide ⊆ V_out \ O_sub)
    (hProp_ann_out : ∀ u ∈ shellPieceAnnWide, G_ann u ∈ V_out \ O_in ↔ u ∈ plTorusBdry (1 / 2))
    (hProp_ann_in : ∀ u ∈ shellPieceAnnWide, G_ann u ∈ N_in \ O_sub ↔ u ∈ plTorusBdry (1 / 4))
    (hCol_ann_out : ∀ u ∈ shellPieceAnnWide, 15 / 32 ≤ plTorusDist u → G_ann u = β_out u)
    (hCol_ann_in : ∀ v ∈ shellPieceAnnWide, plTorusDist v ≤ 9 / 32 → G_ann v = β_in v)
    (hComp_tube : IsCompact
      ((V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})))
    (hPart_tube : IsPolyCellPartition
      ((V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})) cells_tube)
    (hInt_tube : interior
      ((V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})) =
      (O_in \ N_in) \ (G_ann '' shellPieceAnn))
    (hFr_tube :
      ((V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})) \
        interior ((V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})) =
      ((b_out '' (shellPieceTube ∩ plTorusBdry (1 / 2))) ∪
        (b_in '' (shellPieceTube ∩ plTorusBdry (1 / 4)))) ∪
      (G_ann '' (shellPieceAnn ∩ shellPieceTube))) :
    let W_tube : Set R3 :=
      (V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})
    ∃ (r_in r_out : ℝ) (β_tube β_tube_inv : R3 → R3)
      (M_core : Set R3) (cells_core : List PolyCell3),
      r_in ∈ Set.Ioo (1 / 4 : ℝ) (9 / 32) ∧
      r_out ∈ Set.Ioo (15 / 32 : ℝ) (1 / 2) ∧
      let r_in' : ℝ := (1 / 4 + r_in) / 2
      let r_out' : ℝ := (r_out + 1 / 2) / 2
      let C_col := tubeCollarSet r_in r_out
      let T_core := tubeModelCore r_in' r_out'
      IsPLHomeoOn C_col (β_tube '' C_col) β_tube β_tube_inv ∧
      β_tube '' C_col ⊆ W_tube ∧
      (∀ u ∈ C_col ∩ plTorusBdry (1 / 2), β_tube u = b_out u) ∧
      (∀ v ∈ C_col ∩ plTorusBdry (1 / 4), β_tube v = b_in v) ∧
      (∀ u ∈ shellPieceAnnWide ∩ C_col, β_tube u = G_ann u) ∧
      (∀ u ∈ C_col, β_tube u ∈ V_out \ O_in ↔ u ∈ plTorusBdry (1 / 2)) ∧
      (∀ u ∈ C_col, β_tube u ∈ N_in \ O_sub ↔ u ∈ plTorusBdry (1 / 4)) ∧
      (∀ u ∈ C_col,
        β_tube u ∈ G_ann '' (shellPieceAnn ∩ shellPieceTube) ↔ u ∈ shellPieceAnn) ∧
      M_core = W_tube \ (β_tube '' (shellPieceTube \ T_core)) ∧
      IsCompact M_core ∧
      IsPolyCellPartition M_core cells_core ∧
      IsPLManifoldWithBdry3 M_core ∧
      M_core ⊆ W_tube ∧
      (∀ y ∈ M_core,
        y ∉ V_out \ O_in ∧
        y ∉ N_in \ O_sub ∧
        y ∉ G_ann '' (shellPieceAnn ∩ shellPieceTube)) ∧
      M_core \ interior M_core = β_tube '' tubeModelCoreRelBdry r_in' r_out' :=
by
  classical
  
  have hR3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_maxXY : Continuous (fun x : R3 => max (|x 0|) (|x 1|)) :=
    (hCont_coord 0).abs.max (hCont_coord 1).abs
  have hCont_rad : Continuous (fun x : R3 => |max (|x 0|) (|x 1|) - 2|) :=
    (hCont_maxXY.sub continuous_const).abs
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact hCont_rad.max (hCont_coord 2).abs

  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
        have hEq : polyCellSet [] = Set.univ := by
          ext x
          simp [polyCellSet]
        rw [hEq]
        exact isClosed_univ
    | cons p ps ih =>
        have hEq : polyCellSet (p :: ps) =
            {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet ps := by
          ext x
          simp [polyCellSet, forall_eq_or_imp]
        rw [hEq]
        exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

  have hClosedUnionCells : ∀ L : List PolyCell3,
      IsClosed {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} := by
    intro L
    induction L with
    | nil =>
        have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
          ext x
          simp
        rw [hEq]
        exact isClosed_empty
    | cons H₀ rest ih =>
        have hEq : {x : R3 | ∃ H ∈ H₀ :: rest, x ∈ polyCellSet H} =
            polyCellSet H₀ ∪ {x : R3 | ∃ H ∈ rest, x ∈ polyCellSet H} := by
          ext x
          simp [or_and_right, exists_or]
        rw [hEq]
        exact (hClosedCell H₀).union ih

  have hClosedOfPart : ∀ {X : Set R3} {L : List PolyCell3},
      IsPolyCellPartition X L → IsClosed X := by
    intro X L hP
    rw [hP.2.2]
    exact hClosedUnionCells L

  have hCompactOfCubeBound : ∀ {S : Set R3}, IsClosed S →
      (∀ x ∈ S, |x 0| ≤ 5 / 2 ∧ |x 1| ≤ 5 / 2 ∧ |x 2| ≤ 5 / 2) → IsCompact S := by
    intro S hClosed hBound
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 5) hClosed ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases hBound x hx with ⟨h0, h1, h2⟩
    have hsq0 : |x 0| ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg (x 0)]
    have hsq1 : |x 1| ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg (x 1)]
    have hsq2 : |x 2| ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg (x 2)]
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg x]

  have hClosed_cube1 : IsClosed (closedCube3 1) := by
    have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
      ext x
      simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hComp_cube1 : IsCompact (closedCube3 1) := by
    refine hCompactOfCubeBound hClosed_cube1 ?_
    intro x hx
    exact ⟨by linarith [hx 0], by linarith [hx 1], by linarith [hx 2]⟩

  have hOpen_openCube1 : IsOpen (openCube3 1) := by
    have hEq : openCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| < 1} := by
      ext x
      simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const

  have hOpenSubCube1_in_openCube1 : ∀ {V : Set R3},
      IsOpen V → V ⊆ closedCube3 1 → V ⊆ openCube3 1 := by
    intro V hOpenV hSub x hx i
    let f : ℝ → R3 := fun t =>
      WithLp.toLp 2 (fun j : Fin 3 => if j = i then x j + t else x j)
    have hf0 : f 0 = x := by
      ext j
      change (if j = i then x j + 0 else x j) = x j
      split_ifs with h <;> linarith
    have hCont_f : Continuous f := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun j => ?_)
      dsimp only
      split_ifs
      · exact continuous_const.add continuous_id
      · exact continuous_const
    have hNhds : f ⁻¹' V ∈ nhds (0 : ℝ) :=
      hCont_f.continuousAt.preimage_mem_nhds (hOpenV.mem_nhds (hf0.symm ▸ hx))
    obtain ⟨η, hη, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
    have hpos_mem : η / 2 ∈ Metric.ball (0 : ℝ) η := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith
    have hneg_mem : -(η / 2) ∈ Metric.ball (0 : ℝ) η := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]
      linarith
    have h1 : |f (η / 2) i| ≤ 1 := hSub (hBall hpos_mem) i
    have h2 : |f (-(η / 2)) i| ≤ 1 := hSub (hBall hneg_mem) i
    have hf_pos : f (η / 2) i = x i + η / 2 := by
      change (if i = i then x i + η / 2 else x i) = x i + η / 2
      simp
    have hf_neg : f (-(η / 2)) i = x i + -(η / 2) := by
      change (if i = i then x i + -(η / 2) else x i) = x i + -(η / 2)
      simp
    rw [hf_pos] at h1
    rw [hf_neg] at h2
    exact abs_lt.mpr ⟨by linarith [(abs_le.mp h2).1], by linarith [(abs_le.mp h1).2]⟩

  have hInt_cube1 : interior (closedCube3 1) = openCube3 1 :=
    Set.Subset.antisymm
      (hOpenSubCube1_in_openCube1 isOpen_interior interior_subset)
      (interior_maximal (fun _ hx i => le_of_lt (hx i)) hOpen_openCube1)

  have hClosed_shell : ∀ r₁ r₂ : ℝ, IsClosed (plTorusShell r₁ r₂) :=
    fun _ _ => (isClosed_le continuous_const hCont_dist).inter (isClosed_le hCont_dist continuous_const)

  have hComp_shell_le_half : ∀ r₁ r₂ : ℝ, r₂ ≤ 1 / 2 → IsCompact (plTorusShell r₁ r₂) := by
    intro r₁ r₂ hr₂
    refine hCompactOfCubeBound (hClosed_shell r₁ r₂) ?_
    intro u hu
    have hd : plTorusDist u ≤ 1 / 2 := le_trans hu.2 hr₂
    have h1 : |max (|u 0|) (|u 1|) - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hd
    have h2 : |u 2| ≤ 1 / 2 := le_trans (le_max_right _ _) hd
    have hm : max (|u 0|) (|u 1|) ≤ 5 / 2 := by linarith [(abs_le.mp h1).2]
    exact ⟨le_trans (le_max_left _ _) hm, le_trans (le_max_right _ _) hm, by linarith⟩

  have hClosed_annWide : IsClosed shellPieceAnnWide :=
    (hClosed_shell (1 / 4) (1 / 2)).inter
      ((isClosed_le continuous_const (hCont_coord 0)).inter
        (isClosed_le (hCont_coord 1).abs continuous_const))
  have hComp_annWide : IsCompact shellPieceAnnWide :=
    IsCompact.of_isClosed_subset (hComp_shell_le_half (1 / 4) (1 / 2) le_rfl)
      hClosed_annWide (fun _ hu => hu.1)

  have hSub_ann_wide : shellPieceAnn ⊆ shellPieceAnnWide :=
    fun _ hu => ⟨hu.1, hu.2.1, by linarith [hu.2.2]⟩

  have hPA_of_Ori : ∀ {σ : ℝ} {X : Set R3} {F : R3 → R3},
      HasOrientedPAOn σ X F → IsPiecewiseAffineMapOn X F := by
    rintro σ X F ⟨hCont, cells, hPart, hAff⟩
    exact ⟨hCont, cells, hPart, fun H hH => let ⟨A, _, hEq⟩ := hAff H hH; ⟨A, hEq⟩⟩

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

  
  have hExists_rout : ∃ r_out ∈ Set.Ioo (15 / 32 : ℝ) (1 / 2),
      ∀ u ∈ plTorusShell r_out (1 / 2), ∀ w ∈ shellPieceAnnWide,
        β_out u = G_ann w → u = w := by
    let S_mid_out : Set R3 := {w : R3 | w ∈ shellPieceAnnWide ∧ plTorusDist w ≤ 15 / 32}
    have hClosed_S : IsClosed S_mid_out :=
      hClosed_annWide.inter (isClosed_le hCont_dist continuous_const)
    have hComp_S : IsCompact S_mid_out :=
      IsCompact.of_isClosed_subset hComp_annWide hClosed_S (fun _ hw => hw.1)
    let K_mid_out : Set R3 := G_ann '' S_mid_out
    have hComp_K : IsCompact K_mid_out :=
      hComp_S.image_of_continuousOn (hOri_ann.1.mono (fun _ hw => hw.1))
    have hSub_1532_716 : plTorusShell (15 / 32) (1 / 2) ⊆ plTorusShell (7 / 16) (1 / 2) :=
      fun _ hu => ⟨by linarith [hu.1], hu.2⟩
    let Q_out : Set R3 := plTorusShell (15 / 32) (1 / 2) ∩ β_out ⁻¹' K_mid_out
    have hClosed_Q : IsClosed Q_out :=
      (hOri_βout.1.mono hSub_1532_716).preimage_isClosed_of_isClosed
        (hClosed_shell (15 / 32) (1 / 2)) hComp_K.isClosed
    have hComp_Q : IsCompact Q_out :=
      IsCompact.of_isClosed_subset (hComp_shell_le_half (15 / 32) (1 / 2) le_rfl)
        hClosed_Q Set.inter_subset_left
    have hQ_lt_half : ∀ u ∈ Q_out, plTorusDist u < 1 / 2 := by
      intro u ⟨hu_sh, w, hw, hEq⟩
      rcases lt_or_eq_of_le hu_sh.2 with hlt | heq
      · exact hlt
      · exfalso
        have hy_bdry : β_out u ∈ V_out \ O_in :=
          (hProp_βout u (hSub_1532_716 hu_sh)).mpr heq
        rw [← hEq] at hy_bdry
        have hw_bdry : plTorusDist w = 1 / 2 := (hProp_ann_out w hw.1).mp hy_bdry
        linarith [hw.2]
    have hAvoid_Q : ∃ r_out ∈ Set.Ioo (15 / 32 : ℝ) (1 / 2),
        ∀ u ∈ plTorusShell r_out (1 / 2), β_out u ∉ K_mid_out := by
      by_cases hne : Q_out.Nonempty
      · obtain ⟨u_max, hu_max, hMax⟩ :=
          hComp_Q.exists_isMaxOn hne hCont_dist.continuousOn
        have hMax' : ∀ u ∈ Q_out, plTorusDist u ≤ plTorusDist u_max := isMaxOn_iff.mp hMax
        have hd_lt : plTorusDist u_max < 1 / 2 := hQ_lt_half u_max hu_max
        let r_out : ℝ := max (31 / 64) ((plTorusDist u_max + 1 / 2) / 2)
        have hr_lo : 15 / 32 < r_out := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
        have hr_hi : r_out < 1 / 2 := max_lt (by norm_num) (by linarith)
        refine ⟨r_out, ⟨hr_lo, hr_hi⟩, ?_⟩
        intro u hu hInK
        have hu_Q : u ∈ Q_out := ⟨⟨by linarith [hu.1], hu.2⟩, hInK⟩
        have hle : plTorusDist u ≤ plTorusDist u_max := hMax' u hu_Q
        have hge : (plTorusDist u_max + 1 / 2) / 2 ≤ r_out := le_max_right _ _
        linarith [hu.1]
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        refine ⟨31 / 64, ⟨by norm_num, by norm_num⟩, ?_⟩
        intro u hu hInK
        have hu_Q : u ∈ Q_out := ⟨⟨by linarith [hu.1], hu.2⟩, hInK⟩
        rw [hne] at hu_Q
        exact hu_Q
    obtain ⟨r_out, hr_out, hNotK⟩ := hAvoid_Q
    refine ⟨r_out, hr_out, ?_⟩
    intro u hu w hw hEq
    have hw_gt : 15 / 32 < plTorusDist w := by
      by_contra hle
      exact hNotK u hu ⟨w, ⟨hw, not_lt.mp hle⟩, hEq.symm⟩
    have hGw : G_ann w = β_out w := hCol_ann_out w hw (le_of_lt hw_gt)
    rw [hGw] at hEq
    exact hInj_βout ⟨by linarith [hu.1, hr_out.1], hu.2⟩ ⟨by linarith, hw.1.2⟩ hEq

  have hExists_rin : ∃ r_in ∈ Set.Ioo (1 / 4 : ℝ) (9 / 32),
      ∀ v ∈ plTorusShell (1 / 4) r_in, ∀ w ∈ shellPieceAnnWide,
        β_in v = G_ann w → v = w := by
    let S_mid_in : Set R3 := {w : R3 | w ∈ shellPieceAnnWide ∧ 9 / 32 ≤ plTorusDist w}
    have hClosed_S : IsClosed S_mid_in :=
      hClosed_annWide.inter (isClosed_le continuous_const hCont_dist)
    have hComp_S : IsCompact S_mid_in :=
      IsCompact.of_isClosed_subset hComp_annWide hClosed_S (fun _ hw => hw.1)
    let K_mid_in : Set R3 := G_ann '' S_mid_in
    have hComp_K : IsCompact K_mid_in :=
      hComp_S.image_of_continuousOn (hOri_ann.1.mono (fun _ hw => hw.1))
    have hSub_932_516 : plTorusShell (1 / 4) (9 / 32) ⊆ plTorusShell (1 / 4) (5 / 16) :=
      fun _ hv => ⟨hv.1, by linarith [hv.2]⟩
    let Q_in : Set R3 := plTorusShell (1 / 4) (9 / 32) ∩ β_in ⁻¹' K_mid_in
    have hClosed_Q : IsClosed Q_in :=
      (hOri_βin.1.mono hSub_932_516).preimage_isClosed_of_isClosed
        (hClosed_shell (1 / 4) (9 / 32)) hComp_K.isClosed
    have hComp_Q : IsCompact Q_in :=
      IsCompact.of_isClosed_subset (hComp_shell_le_half (1 / 4) (9 / 32) (by norm_num))
        hClosed_Q Set.inter_subset_left
    have hQ_gt_quarter : ∀ v ∈ Q_in, 1 / 4 < plTorusDist v := by
      intro v ⟨hv_sh, w, hw, hEq⟩
      rcases lt_or_eq_of_le hv_sh.1 with hlt | heq
      · exact hlt
      · exfalso
        have hy_bdry : β_in v ∈ N_in \ O_sub :=
          (hProp_βin v (hSub_932_516 hv_sh)).mpr heq.symm
        rw [← hEq] at hy_bdry
        have hw_bdry : plTorusDist w = 1 / 4 := (hProp_ann_in w hw.1).mp hy_bdry
        linarith [hw.2]
    have hAvoid_Q : ∃ r_in ∈ Set.Ioo (1 / 4 : ℝ) (9 / 32),
        ∀ v ∈ plTorusShell (1 / 4) r_in, β_in v ∉ K_mid_in := by
      by_cases hne : Q_in.Nonempty
      · obtain ⟨v_min, hv_min, hMin⟩ :=
          hComp_Q.exists_isMinOn hne hCont_dist.continuousOn
        have hMin' : ∀ v ∈ Q_in, plTorusDist v_min ≤ plTorusDist v := isMinOn_iff.mp hMin
        have hd_gt : 1 / 4 < plTorusDist v_min := hQ_gt_quarter v_min hv_min
        let r_in : ℝ := min (17 / 64) ((1 / 4 + plTorusDist v_min) / 2)
        have hr_lo : 1 / 4 < r_in := lt_min (by norm_num) (by linarith)
        have hr_hi : r_in < 9 / 32 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        refine ⟨r_in, ⟨hr_lo, hr_hi⟩, ?_⟩
        intro v hv hInK
        have hv_Q : v ∈ Q_in := ⟨⟨hv.1, by linarith [hv.2]⟩, hInK⟩
        have hge : plTorusDist v_min ≤ plTorusDist v := hMin' v hv_Q
        have hle : r_in ≤ (1 / 4 + plTorusDist v_min) / 2 := min_le_right _ _
        linarith [hv.2]
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        refine ⟨17 / 64, ⟨by norm_num, by norm_num⟩, ?_⟩
        intro v hv hInK
        have hv_Q : v ∈ Q_in := ⟨⟨hv.1, by linarith [hv.2]⟩, hInK⟩
        rw [hne] at hv_Q
        exact hv_Q
    obtain ⟨r_in, hr_in, hNotK⟩ := hAvoid_Q
    refine ⟨r_in, hr_in, ?_⟩
    intro v hv w hw hEq
    have hw_lt : plTorusDist w < 9 / 32 := by
      by_contra hge
      exact hNotK v hv ⟨w, ⟨hw, not_lt.mp hge⟩, hEq.symm⟩
    have hGw : G_ann w = β_in w := hCol_ann_in w hw (le_of_lt hw_lt)
    rw [hGw] at hEq
    exact hInj_βin ⟨hv.1, by linarith [hv.2, hr_in.2]⟩ ⟨hw.1.1, by linarith⟩ hEq

  obtain ⟨r_out, hr_out, hMatch_out_ann⟩ := hExists_rout
  obtain ⟨r_in, hr_in, hMatch_in_ann⟩ := hExists_rin

  let r_in' : ℝ := (1 / 4 + r_in) / 2
  let r_out' : ℝ := (r_out + 1 / 2) / 2
  let C_col : Set R3 := tubeCollarSet r_in r_out
  let T_core : Set R3 := tubeModelCore r_in' r_out'
  let K₀ : Set R3 := tubePeelBlock r_in' r_out'
  let W_tube : Set R3 :=
    (V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})

  have hr_ord : 1 / 4 < r_in' ∧ r_in' < r_in ∧ r_in < 9 / 32 ∧
      15 / 32 < r_out ∧ r_out < r_out' ∧ r_out' < 1 / 2 :=
    ⟨by dsimp [r_in']; linarith [hr_in.1],
     by dsimp [r_in']; linarith [hr_in.1],
     hr_in.2,
     hr_out.1,
     by dsimp [r_out']; linarith [hr_out.2],
     by dsimp [r_out']; linarith [hr_out.2]⟩

  obtain ⟨hComp_Ccol, hComp_extDom, hComp_K0, hK0_sub_extDom,
      hDiff_sub_Ccol, hIntK0_inter_tube, hIntK0_off_tube,
      hDisj_C1, hDisj_C2, hDisj_E1, hDisj_E2, hDisj_E3,
      ⟨L_out, hPart_Cout⟩, ⟨L_in, hPart_Cin⟩, ⟨L_lat, hPart_Clat⟩,
      ⟨L_sh_out, hPart_sh_out⟩, ⟨L_sh_in, hPart_sh_in⟩, ⟨L_peel, hPart_K0⟩,
      hModelCharts⟩ := hPeelGeom r_in r_out hr_in hr_out

  
  let β_tube : R3 → R3 := fun u =>
    if r_out ≤ plTorusDist u then β_out u
    else if plTorusDist u ≤ r_in then β_in u
    else G_ann u

  have hEq_βtube_wide : ∀ u ∈ shellPieceAnnWide, β_tube u = G_ann u := by
    intro u hu
    dsimp only [β_tube]
    split_ifs with h1 h2
    · exact (hCol_ann_out u hu (by linarith [hr_out.1])).symm
    · exact (hCol_ann_in u hu (by linarith [hr_in.2])).symm
    · rfl

  have hEq_βtube_Cout : Set.EqOn β_tube β_out (tubeCollarOut r_out) := by
    intro u hu
    dsimp only [β_tube]
    exact if_pos hu.2

  have hEq_βtube_Cin : Set.EqOn β_tube β_in (tubeCollarIn r_in) := by
    intro u hu
    dsimp only [β_tube]
    rw [if_neg (by linarith [hu.2, hr_in.2, hr_out.1]), if_pos hu.2]

  have hEq_βtube_Clat : Set.EqOn β_tube G_ann (tubeCollarLatMid r_in r_out) :=
    fun u hu => hEq_βtube_wide u hu.1

  have hSub_Cout_716 : tubeCollarOut r_out ⊆ plTorusShell (7 / 16) (1 / 2) :=
    fun _ hu => ⟨by linarith [hu.2, hr_out.1], hu.1.1.2⟩
  have hSub_Cin_516 : tubeCollarIn r_in ⊆ plTorusShell (1 / 4) (5 / 16) :=
    fun _ hu => ⟨hu.1.1.1, by linarith [hu.2, hr_in.2]⟩

  have hPA_Cout : IsPiecewiseAffineMapOn (tubeCollarOut r_out) β_out :=
    hPAOpen.2.2.1 (plTorusShell (7 / 16) (1 / 2)) (tubeCollarOut r_out) L_out β_out
      (hPA_of_Ori hOri_βout) hSub_Cout_716 hPart_Cout
  have hPA_Cin : IsPiecewiseAffineMapOn (tubeCollarIn r_in) β_in :=
    hPAOpen.2.2.1 (plTorusShell (1 / 4) (5 / 16)) (tubeCollarIn r_in) L_in β_in
      (hPA_of_Ori hOri_βin) hSub_Cin_516 hPart_Cin
  have hPA_Clat : IsPiecewiseAffineMapOn (tubeCollarLatMid r_in r_out) G_ann :=
    hPAOpen.2.2.1 shellPieceAnnWide (tubeCollarLatMid r_in r_out) L_lat G_ann
      (hPA_of_Ori hOri_ann) (fun _ hu => hu.1) hPart_Clat

  have hClosed_Cout : IsClosed (tubeCollarOut r_out) := hClosedOfPart hPart_Cout
  have hClosed_Cin : IsClosed (tubeCollarIn r_in) := hClosedOfPart hPart_Cin
  have hClosed_Clat : IsClosed (tubeCollarLatMid r_in r_out) := hClosedOfPart hPart_Clat

  have hPA_C1 : IsPiecewiseAffineMapOn (tubeCollarOut r_out ∪ tubeCollarIn r_in) β_tube :=
    hPastePA hClosed_Cout hClosed_Cin hDisj_C1 hPA_Cout hPA_Cin hEq_βtube_Cout hEq_βtube_Cin
  have hPA_βtube : IsPiecewiseAffineMapOn C_col β_tube :=
    hPastePA (hClosed_Cout.union hClosed_Cin) hClosed_Clat hDisj_C2
      hPA_C1 hPA_Clat (Set.eqOn_refl _ _) hEq_βtube_Clat

  have hCcol_sub_tube : C_col ⊆ shellPieceTube := by
    rintro u ((hu | hu) | hu)
    · exact hu.1
    · exact hu.1
    · exact hu.2.1

  have hCcol_mid_wide : ∀ {u : R3}, u ∈ C_col →
      ¬ (r_out ≤ plTorusDist u) → ¬ (plTorusDist u ≤ r_in) → u ∈ shellPieceAnnWide := by
    intro u hu hno hni
    rcases hu with (hu_out | hu_in) | hu_lat
    · exact absurd hu_out.2 hno
    · exact absurd hu_in.2 hni
    · exact hu_lat.1

  have hMatch_Ccol_ann : ∀ u ∈ C_col, ∀ w ∈ shellPieceAnnWide,
      β_tube u = G_ann w → u = w := by
    intro u hu w hw hEq
    have hu_tube : u ∈ shellPieceTube := hCcol_sub_tube hu
    dsimp only [β_tube] at hEq
    split_ifs at hEq with h1 h2
    · exact hMatch_out_ann u ⟨h1, hu_tube.1.2⟩ w hw hEq
    · exact hMatch_in_ann u ⟨hu_tube.1.1, h2⟩ w hw hEq
    · exact hInj_ann_wide (hCcol_mid_wide hu h1 h2) hw hEq

  have hInj_βtube : Set.InjOn β_tube C_col := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have ht₁ : u₁ ∈ shellPieceTube := hCcol_sub_tube hu₁
    have ht₂ : u₂ ∈ shellPieceTube := hCcol_sub_tube hu₂
    by_cases hm₁ : ¬ (r_out ≤ plTorusDist u₁) ∧ ¬ (plTorusDist u₁ ≤ r_in)
    · have hw₁ : u₁ ∈ shellPieceAnnWide := hCcol_mid_wide hu₁ hm₁.1 hm₁.2
      rw [hEq_βtube_wide u₁ hw₁] at hEq
      exact (hMatch_Ccol_ann u₂ hu₂ u₁ hw₁ hEq.symm).symm
    · by_cases hm₂ : ¬ (r_out ≤ plTorusDist u₂) ∧ ¬ (plTorusDist u₂ ≤ r_in)
      · have hw₂ : u₂ ∈ shellPieceAnnWide := hCcol_mid_wide hu₂ hm₂.1 hm₂.2
        rw [hEq_βtube_wide u₂ hw₂] at hEq
        exact hMatch_Ccol_ann u₁ hu₁ u₂ hw₂ hEq
      · have hor₁ : r_out ≤ plTorusDist u₁ ∨ plTorusDist u₁ ≤ r_in := by
          by_contra hc
          push_neg at hc
          exact hm₁ ⟨not_le.mpr hc.1, not_le.mpr hc.2⟩
        have hor₂ : r_out ≤ plTorusDist u₂ ∨ plTorusDist u₂ ≤ r_in := by
          by_contra hc
          push_neg at hc
          exact hm₂ ⟨not_le.mpr hc.1, not_le.mpr hc.2⟩
        rcases hor₁ with ho₁ | hi₁ <;> rcases hor₂ with ho₂ | hi₂
        · rw [hEq_βtube_Cout ⟨ht₁, ho₁⟩, hEq_βtube_Cout ⟨ht₂, ho₂⟩] at hEq
          exact hInj_βout (hSub_Cout_716 ⟨ht₁, ho₁⟩) (hSub_Cout_716 ⟨ht₂, ho₂⟩) hEq
        · rw [hEq_βtube_Cout ⟨ht₁, ho₁⟩, hEq_βtube_Cin ⟨ht₂, hi₂⟩] at hEq
          exfalso
          exact Set.disjoint_left.mp hDisj_β
            (Set.mem_image_of_mem β_out (hSub_Cout_716 ⟨ht₁, ho₁⟩))
            (hEq.symm ▸ Set.mem_image_of_mem β_in (hSub_Cin_516 ⟨ht₂, hi₂⟩))
        · rw [hEq_βtube_Cin ⟨ht₁, hi₁⟩, hEq_βtube_Cout ⟨ht₂, ho₂⟩] at hEq
          exfalso
          exact Set.disjoint_left.mp hDisj_β
            (Set.mem_image_of_mem β_out (hSub_Cout_716 ⟨ht₂, ho₂⟩))
            (hEq ▸ Set.mem_image_of_mem β_in (hSub_Cin_516 ⟨ht₁, hi₁⟩))
        · rw [hEq_βtube_Cin ⟨ht₁, hi₁⟩, hEq_βtube_Cin ⟨ht₂, hi₂⟩] at hEq
          exact hInj_βin (hSub_Cin_516 ⟨ht₁, hi₁⟩) (hSub_Cin_516 ⟨ht₂, hi₂⟩) hEq

  obtain ⟨_, β_tube_inv, hPL_βtube⟩ := hPAOpen.1 C_col β_tube hComp_Ccol hPA_βtube hInj_βtube

  have hImg_βtube : β_tube '' C_col ⊆ W_tube := by
    rintro _ ⟨u, hu, rfl⟩
    have ht : u ∈ shellPieceTube := hCcol_sub_tube hu
    refine ⟨?_, ?_⟩
    · dsimp only [β_tube]
      split_ifs with h1 h2
      · exact hMaps_βout (hSub_Cout_716 ⟨ht, h1⟩)
      · exact hMaps_βin (hSub_Cin_516 ⟨ht, h2⟩)
      · exact hImg_ann_wide (Set.mem_image_of_mem G_ann (hCcol_mid_wide hu h1 h2))
    · rintro ⟨w, ⟨hw_ann, hw_y⟩, hEq⟩
      have huw : u = w := hMatch_Ccol_ann u hu w (hSub_ann_wide hw_ann) hEq.symm
      rw [huw] at ht
      have hw0_pos : 0 < w 0 := by
        rcases ht.2 with hw0_le | hw1_ge
        · have hw0_eq : w 0 = 0 := le_antisymm hw0_le hw_ann.2.1
          have h1 : |max (|w 0|) (|w 1|) - 2| ≤ 1 / 2 :=
            le_trans (le_max_left _ _) hw_ann.1.2
          have hm : 3 / 2 ≤ max (|w 0|) (|w 1|) := by linarith [(abs_le.mp h1).1]
          rw [hw0_eq, abs_zero, max_eq_right (abs_nonneg _)] at hm
          linarith
        · linarith
      rcases ht.2 with hw0_le | hw1_ge <;> linarith

  have hβ_out : ∀ u ∈ C_col ∩ plTorusBdry (1 / 2), β_tube u = b_out u := by
    intro u ⟨hu_col, hu_bdry⟩
    have hd : plTorusDist u = 1 / 2 := hu_bdry
    rw [hEq_βtube_Cout ⟨hCcol_sub_tube hu_col, by linarith [hr_out.2]⟩]
    exact hEq_βout u hu_bdry

  have hβ_in : ∀ v ∈ C_col ∩ plTorusBdry (1 / 4), β_tube v = b_in v := by
    intro v ⟨hv_col, hv_bdry⟩
    have hd : plTorusDist v = 1 / 4 := hv_bdry
    rw [hEq_βtube_Cin ⟨hCcol_sub_tube hv_col, by linarith [hr_in.1]⟩]
    exact hEq_βin v hv_bdry

  have hβ_ann : ∀ u ∈ shellPieceAnnWide ∩ C_col, β_tube u = G_ann u :=
    fun u hu => hEq_βtube_wide u hu.1

  have hProp_C_out : ∀ u ∈ C_col, β_tube u ∈ V_out \ O_in ↔ u ∈ plTorusBdry (1 / 2) := by
    intro u hu
    have ht : u ∈ shellPieceTube := hCcol_sub_tube hu
    dsimp only [β_tube]
    split_ifs with h1 h2
    · exact hProp_βout u (hSub_Cout_716 ⟨ht, h1⟩)
    · constructor
      · intro hy
        exact absurd (hInOin_βin u (hSub_Cin_516 ⟨ht, h2⟩)) hy.2
      · intro hbdry
        have hd : plTorusDist u = 1 / 2 := hbdry
        linarith [hr_in.2]
    · exact hProp_ann_out u (hCcol_mid_wide hu h1 h2)

  have hProp_C_in : ∀ u ∈ C_col, β_tube u ∈ N_in \ O_sub ↔ u ∈ plTorusBdry (1 / 4) := by
    intro u hu
    have ht : u ∈ shellPieceTube := hCcol_sub_tube hu
    dsimp only [β_tube]
    split_ifs with h1 h2
    · constructor
      · intro hy
        exact absurd hy.1 (hAvoid_βout u (hSub_Cout_716 ⟨ht, h1⟩))
      · intro hbdry
        have hd : plTorusDist u = 1 / 4 := hbdry
        linarith [hr_out.1]
    · exact hProp_βin u (hSub_Cin_516 ⟨ht, h2⟩)
    · exact hProp_ann_in u (hCcol_mid_wide hu h1 h2)

  have hProp_C_ann : ∀ u ∈ C_col,
      β_tube u ∈ G_ann '' (shellPieceAnn ∩ shellPieceTube) ↔ u ∈ shellPieceAnn := by
    intro u hu
    constructor
    · rintro ⟨w, ⟨hw_ann, _⟩, hEq⟩
      have huw : u = w := hMatch_Ccol_ann u hu w (hSub_ann_wide hw_ann) hEq.symm
      rwa [huw]
    · intro hu_ann
      rw [hEq_βtube_wide u (hSub_ann_wide hu_ann)]
      exact Set.mem_image_of_mem G_ann ⟨hu_ann, hCcol_sub_tube hu⟩

  
  have hBdry_ann_out : ∀ u ∈ shellPieceAnn ∩ plTorusBdry (1 / 2), G_ann u = b_out u := by
    intro u ⟨hu_ann, hu_bdry⟩
    have hd : plTorusDist u = 1 / 2 := hu_bdry
    rw [hCol_ann_out u (hSub_ann_wide hu_ann) (by linarith), hEq_βout u hu_bdry]

  have hBdry_ann_in : ∀ v ∈ shellPieceAnn ∩ plTorusBdry (1 / 4), G_ann v = b_in v := by
    intro v ⟨hv_ann, hv_bdry⟩
    have hd : plTorusDist v = 1 / 4 := hv_bdry
    rw [hCol_ann_in v (hSub_ann_wide hv_ann) (by linarith), hEq_βin v hv_bdry]

  let β_ext : R3 → R3 := fun u =>
    if 1 / 2 ≤ plTorusDist u then b_out u
    else if plTorusDist u ≤ 1 / 4 then b_in u
    else if u ∈ shellPieceAnn then G_ann u
    else β_tube u

  have hEq_βext_Ccol : Set.EqOn β_ext β_tube C_col := by
    intro u hu
    have ht : u ∈ shellPieceTube := hCcol_sub_tube hu
    dsimp only [β_ext]
    split_ifs with h1 h2 h3
    · have hu_b : u ∈ plTorusBdry (1 / 2) := le_antisymm ht.1.2 h1
      exact (hβ_out u ⟨hu, hu_b⟩).symm
    · have hu_b : u ∈ plTorusBdry (1 / 4) := le_antisymm h2 ht.1.1
      exact (hβ_in u ⟨hu, hu_b⟩).symm
    · exact (hEq_βtube_wide u (hSub_ann_wide h3)).symm
    · rfl

  have hEq_βext_out : Set.EqOn β_ext b_out (plTorusShell (1 / 2) (9 / 16)) := by
    intro u hu
    dsimp only [β_ext]
    exact if_pos hu.1

  have hEq_βext_in : Set.EqOn β_ext b_in (plTorusShell (3 / 16) (1 / 4)) := by
    intro u hu
    dsimp only [β_ext]
    rw [if_neg (by linarith [hu.2]), if_pos hu.2]

  have hEq_βext_ann : Set.EqOn β_ext G_ann shellPieceAnn := by
    intro u hu
    dsimp only [β_ext]
    split_ifs with h1 h2
    · have hu_b : u ∈ plTorusBdry (1 / 2) := le_antisymm hu.1.2 h1
      exact (hBdry_ann_out u ⟨hu, hu_b⟩).symm
    · have hu_b : u ∈ plTorusBdry (1 / 4) := le_antisymm h2 hu.1.1
      exact (hBdry_ann_in u ⟨hu, hu_b⟩).symm
    · rfl

  have hPA_sh_out : IsPiecewiseAffineMapOn (plTorusShell (1 / 2) (9 / 16)) b_out :=
    hPAOpen.2.2.1 (plTorusShell (1 / 2) (3 / 4)) (plTorusShell (1 / 2) (9 / 16)) L_sh_out b_out
      hPA_out (fun _ hu => ⟨hu.1, by linarith [hu.2]⟩) hPart_sh_out
  have hPA_sh_in : IsPiecewiseAffineMapOn (plTorusShell (3 / 16) (1 / 4)) b_in :=
    hPAOpen.2.2.1 (plSolidTorus (1 / 4)) (plTorusShell (3 / 16) (1 / 4)) L_sh_in b_in
      hPA_in (fun _ hu => hu.2) hPart_sh_in

  have hClosed_Ccol : IsClosed C_col := hComp_Ccol.isClosed
  have hClosed_sh_out : IsClosed (plTorusShell (1 / 2) (9 / 16)) := hClosedOfPart hPart_sh_out
  have hClosed_sh_in : IsClosed (plTorusShell (3 / 16) (1 / 4)) := hClosedOfPart hPart_sh_in
  have hClosed_ann : IsClosed shellPieceAnn := by
    obtain ⟨L_ann, hPart_ann, _⟩ := hPA_ann.2
    exact hClosedOfPart hPart_ann

  have hPA_E1 : IsPiecewiseAffineMapOn (C_col ∪ plTorusShell (1 / 2) (9 / 16)) β_ext :=
    hPastePA hClosed_Ccol hClosed_sh_out hDisj_E1
      hPA_βtube hPA_sh_out hEq_βext_Ccol hEq_βext_out
  have hPA_E2 : IsPiecewiseAffineMapOn
      ((C_col ∪ plTorusShell (1 / 2) (9 / 16)) ∪ plTorusShell (3 / 16) (1 / 4)) β_ext :=
    hPastePA (hClosed_Ccol.union hClosed_sh_out) hClosed_sh_in hDisj_E2
      hPA_E1 hPA_sh_in (Set.eqOn_refl _ _) hEq_βext_in
  have hPA_βext : IsPiecewiseAffineMapOn (tubePeelExtDom r_in r_out) β_ext :=
    hPastePA ((hClosed_Ccol.union hClosed_sh_out).union hClosed_sh_in) hClosed_ann hDisj_E3
      hPA_E2 hPA_ann (Set.eqOn_refl _ _) hEq_βext_ann

  have hOpenTorus_in : b_in '' plOpenSolidTorus (1 / 4) ⊆ O_sub := by
    rintro y ⟨w, hw, rfl⟩
    have hd_lt : plTorusDist w < 1 / 4 := hw
    have hw_sol : w ∈ plSolidTorus (1 / 4) := le_of_lt hd_lt
    have hy_Nin : b_in w ∈ N_in := by
      rw [← hImg_in]
      exact Set.mem_image_of_mem b_in hw_sol
    by_contra hy_not_sub
    have hy_bdry : b_in w ∈ N_in \ O_sub := ⟨hy_Nin, hy_not_sub⟩
    rw [hBdry_in] at hy_bdry
    rcases hy_bdry with ⟨v, hv, hEq⟩
    have hd_eq : plTorusDist v = 1 / 4 := hv
    have hwv : w = v := hInj_in hw_sol (le_of_eq hd_eq) hEq.symm
    rw [hwv, hd_eq] at hd_lt
    linarith

  have hAnn_tube_in_Ccol : shellPieceAnn ∩ shellPieceTube ⊆ C_col := by
    intro u ⟨hu_ann, hu_tube⟩
    rcases le_total r_out (plTorusDist u) with ho | hlt_o
    · exact Or.inl (Or.inl ⟨hu_tube, ho⟩)
    · rcases le_total (plTorusDist u) r_in with hi | hgt_i
      · exact Or.inl (Or.inr ⟨hu_tube, hi⟩)
      · exact Or.inr ⟨hSub_ann_wide hu_ann, hu_tube, hgt_i, hlt_o⟩

  have hExtDom_bounds : ∀ {u : R3}, u ∈ tubePeelExtDom r_in r_out →
      3 / 16 ≤ plTorusDist u ∧ plTorusDist u ≤ 9 / 16 := by
    rintro u (((hu | hu) | hu) | hu)
    · have ht := hCcol_sub_tube hu
      exact ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩
    · exact ⟨by linarith [hu.1], hu.2⟩
    · exact ⟨hu.1, by linarith [hu.2]⟩
    · exact ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩

  have hExtDom_stratum : ∀ u ∈ tubePeelExtDom r_in r_out,
      (1 / 2 < plTorusDist u ∧ β_ext u = b_out u ∧ β_ext u ∉ V_out) ∨
      (plTorusDist u < 1 / 4 ∧ β_ext u = b_in u ∧ β_ext u ∈ O_sub) ∨
      (u ∈ shellPieceAnn ∧ |u 1| < 1 / 4 ∧ β_ext u = G_ann u ∧
        β_ext u ∈ V_out \ O_sub ∧ β_ext u ∉ W_tube) ∨
      (u ∈ C_col ∧ β_ext u = β_tube u ∧ β_ext u ∈ W_tube) := by
    intro u hu
    obtain ⟨hd_lo, hd_hi⟩ := hExtDom_bounds hu
    by_cases hgt : 1 / 2 < plTorusDist u
    · left
      have hu_sh : u ∈ plTorusShell (1 / 2) (9 / 16) := ⟨le_of_lt hgt, hd_hi⟩
      have heq : β_ext u = b_out u := hEq_βext_out hu_sh
      refine ⟨hgt, heq, ?_⟩
      rw [heq]
      intro hInV
      exact Set.disjoint_left.mp hDisj_out hInV
        (Set.mem_image_of_mem b_out ⟨⟨le_of_lt hgt, by linarith⟩, ne_of_gt hgt⟩)
    · by_cases hlt : plTorusDist u < 1 / 4
      · right; left
        have hu_sh : u ∈ plTorusShell (3 / 16) (1 / 4) := ⟨hd_lo, le_of_lt hlt⟩
        have heq : β_ext u = b_in u := hEq_βext_in hu_sh
        refine ⟨hlt, heq, ?_⟩
        rw [heq]
        exact hOpenTorus_in (Set.mem_image_of_mem b_in hlt)
      · by_cases hc : u ∈ C_col
        · right; right; right
          have heq : β_ext u = β_tube u := hEq_βext_Ccol hc
          exact ⟨hc, heq, heq ▸ hImg_βtube (Set.mem_image_of_mem β_tube hc)⟩
        · right; right; left
          have hu_sh : u ∈ plTorusShell (1 / 4) (1 / 2) := ⟨not_lt.mp hlt, not_lt.mp hgt⟩
          have hnot_tube : u ∉ shellPieceTube := by
            intro ht
            rcases hu with ((hu_c | hu_o) | hu_i) | hu_a
            · exact hc hu_c
            · have hd_eq : plTorusDist u = 1 / 2 := le_antisymm hu_sh.2 hu_o.1
              exact hc (Or.inl (Or.inl ⟨ht, by linarith [hr_out.2]⟩))
            · have hd_eq : plTorusDist u = 1 / 4 := le_antisymm hu_i.2 hu_sh.1
              exact hc (Or.inl (Or.inr ⟨ht, by linarith [hr_in.1]⟩))
            · exact hc (hAnn_tube_in_Ccol ⟨hu_a, ht⟩)
          have hnot_or : ¬ (u 0 ≤ 0 ∨ 1 / 4 ≤ |u 1|) := fun hor => hnot_tube ⟨hu_sh, hor⟩
          push_neg at hnot_or
          have hu_ann : u ∈ shellPieceAnn := ⟨hu_sh, le_of_lt hnot_or.1, le_of_lt hnot_or.2⟩
          have heq : β_ext u = G_ann u := hEq_βext_ann hu_ann
          refine ⟨hu_ann, hnot_or.2, heq, ?_, ?_⟩
          · rw [heq]
            exact hImg_ann_wide (Set.mem_image_of_mem G_ann (hSub_ann_wide hu_ann))
          · rw [heq]
            exact fun hW => hW.2 (Set.mem_image_of_mem G_ann ⟨hu_ann, hnot_or.2⟩)

  have hOsub_sub_Vout : O_sub ⊆ V_out :=
    Set.Subset.trans hSub_Osub (Set.Subset.trans hSub_Nin hSub_Oin)

  have hInj_βext : Set.InjOn β_ext (tubePeelExtDom r_in r_out) := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have hb₁ := hExtDom_bounds hu₁
    have hb₂ := hExtDom_bounds hu₂
    rcases hExtDom_stratum u₁ hu₁ with s₁_1 | s₁_2 | s₁_3 | s₁_4 <;>
      rcases hExtDom_stratum u₂ hu₂ with s₂_1 | s₂_2 | s₂_3 | s₂_4
    · rw [s₁_1.2.1, s₂_1.2.1] at hEq
      exact hInj_out ⟨le_of_lt s₁_1.1, by linarith [hb₁.2]⟩ ⟨le_of_lt s₂_1.1, by linarith [hb₂.2]⟩ hEq
    · exact absurd (hOsub_sub_Vout (hEq.symm ▸ s₂_2.2.2)) s₁_1.2.2
    · exact absurd (hEq.symm ▸ s₂_3.2.2.2.1).1 s₁_1.2.2
    · exact absurd (hEq.symm ▸ s₂_4.2.2).1.1 s₁_1.2.2
    · exact absurd (hOsub_sub_Vout (hEq ▸ s₁_2.2.2)) s₂_1.2.2
    · rw [s₁_2.2.1, s₂_2.2.1] at hEq
      exact hInj_in (le_of_lt s₁_2.1) (le_of_lt s₂_2.1) hEq
    · exact absurd (hEq ▸ s₁_2.2.2) s₂_3.2.2.2.1.2
    · exact absurd (hEq ▸ s₁_2.2.2) s₂_4.2.2.1.2
    · exact absurd (hEq ▸ s₁_3.2.2.2.1).1 s₂_1.2.2
    · exact absurd (hEq.symm ▸ s₂_2.2.2) s₁_3.2.2.2.1.2
    · rw [s₁_3.2.2.1, s₂_3.2.2.1] at hEq
      exact hInj_ann_wide (hSub_ann_wide s₁_3.1) (hSub_ann_wide s₂_3.1) hEq
    · exact absurd (hEq.symm ▸ s₂_4.2.2) s₁_3.2.2.2.2
    · exact absurd (hEq ▸ s₁_4.2.2).1.1 s₂_1.2.2
    · exact absurd (hEq.symm ▸ s₂_2.2.2) s₁_4.2.2.1.2
    · exact absurd (hEq ▸ s₁_4.2.2) s₂_3.2.2.2.2
    · rw [s₁_4.2.1, s₂_4.2.1] at hEq
      exact hInj_βtube s₁_4.1 s₂_4.1 hEq

  let M_core : Set R3 := W_tube \ (β_tube '' (shellPieceTube \ T_core))

  have hMcore_peel : M_core = W_tube \ (β_ext '' interior K₀) := by
    ext y
    constructor
    · rintro ⟨hy_W, hy_not⟩
      refine ⟨hy_W, ?_⟩
      rintro ⟨u, hu_intK0, rfl⟩
      have hu_ext : u ∈ tubePeelExtDom r_in r_out := hK0_sub_extDom (interior_subset hu_intK0)
      by_cases ht : u ∈ shellPieceTube
      · have hu_diff : u ∈ shellPieceTube \ T_core := by
          rw [← hIntK0_inter_tube]
          exact ⟨hu_intK0, ht⟩
        rw [hEq_βext_Ccol (hDiff_sub_Ccol hu_diff)] at hy_not
        exact hy_not (Set.mem_image_of_mem β_tube hu_diff)
      · rcases hIntK0_off_tube u hu_intK0 ht with hgt | hlt | ⟨hu_ann, hu_y⟩
        · have hu_sh : u ∈ plTorusShell (1 / 2) (9 / 16) :=
            ⟨le_of_lt hgt, (hExtDom_bounds hu_ext).2⟩
          have hInV : b_out u ∈ V_out := hEq_βext_out hu_sh ▸ hy_W.1.1
          exact Set.disjoint_left.mp hDisj_out hInV
            (Set.mem_image_of_mem b_out
              ⟨⟨le_of_lt hgt, by linarith [(hExtDom_bounds hu_ext).2]⟩, ne_of_gt hgt⟩)
        · have hu_sh : u ∈ plTorusShell (3 / 16) (1 / 4) :=
            ⟨(hExtDom_bounds hu_ext).1, le_of_lt hlt⟩
          have hInSub : b_in u ∈ O_sub := hOpenTorus_in (Set.mem_image_of_mem b_in hlt)
          exact hy_W.1.2 (hEq_βext_in hu_sh ▸ hInSub)
        · exact hy_W.2 (hEq_βext_ann hu_ann ▸ Set.mem_image_of_mem G_ann ⟨hu_ann, hu_y⟩)
    · rintro ⟨hy_W, hy_not⟩
      refine ⟨hy_W, ?_⟩
      rintro ⟨u, hu_diff, rfl⟩
      have hu_col : u ∈ C_col := hDiff_sub_Ccol hu_diff
      have hu_intK0 : u ∈ interior K₀ := by
        have h : u ∈ interior K₀ ∩ shellPieceTube := by
          rwa [hIntK0_inter_tube]
        exact h.1
      rw [← hEq_βext_Ccol hu_col] at hy_not
      exact hy_not (Set.mem_image_of_mem β_ext hu_intK0)

  have hSub_intW : M_core ⊆ interior W_tube := by
    intro y ⟨hy_W, hy_not⟩
    by_contra hnot_int
    have hy_fr : y ∈ W_tube \ interior W_tube := ⟨hy_W, hnot_int⟩
    rw [hFr_tube] at hy_fr
    rcases hy_fr with (⟨u, ⟨hu_t, hu_b⟩, rfl⟩ | ⟨v, ⟨hv_t, hv_b⟩, rfl⟩) | ⟨u, ⟨hu_a, hu_t⟩, rfl⟩
    · have hd : plTorusDist u = 1 / 2 := hu_b
      have hu_col : u ∈ C_col := Or.inl (Or.inl ⟨hu_t, by linarith [hr_out.2]⟩)
      have hu_not_core : u ∉ T_core := fun hc => by linarith [hc.2.1, hr_ord.2.2.2.2.2]
      rw [← hβ_out u ⟨hu_col, hu_b⟩] at hy_not
      exact hy_not (Set.mem_image_of_mem β_tube ⟨hu_t, hu_not_core⟩)
    · have hd : plTorusDist v = 1 / 4 := hv_b
      have hv_col : v ∈ C_col := Or.inl (Or.inr ⟨hv_t, by linarith [hr_in.1]⟩)
      have hv_not_core : v ∉ T_core := fun hc => by linarith [hc.1, hr_ord.1]
      rw [← hβ_in v ⟨hv_col, hv_b⟩] at hy_not
      exact hy_not (Set.mem_image_of_mem β_tube ⟨hv_t, hv_not_core⟩)
    · have hu_col : u ∈ C_col := hAnn_tube_in_Ccol ⟨hu_a, hu_t⟩
      have hu_not_core : u ∉ T_core := by
        intro hc
        have h1 : |max (|u 0|) (|u 1|) - 2| ≤ 1 / 2 :=
          le_trans (le_max_left _ _) hu_a.1.2
        have hm : 3 / 2 ≤ max (|u 0|) (|u 1|) := by linarith [(abs_le.mp h1).1]
        have hu0_pos : 0 < u 0 := by
          rcases le_max_iff.mp hm with h0_ge | h1_ge
          · have h0_nonneg : 0 ≤ u 0 := hu_a.2.1
            rw [abs_of_nonneg h0_nonneg] at h0_ge
            linarith
          · linarith [hu_a.2.2]
        rcases hc.2.2 with h0_le | h1_ge
        · linarith
        · linarith [hu_a.2.2]
      rw [← hEq_βtube_wide u (hSub_ann_wide hu_a)] at hy_not
      exact hy_not (Set.mem_image_of_mem β_tube ⟨hu_t, hu_not_core⟩)

  have hAvoid_Mcore : ∀ y ∈ M_core,
      y ∉ V_out \ O_in ∧
      y ∉ N_in \ O_sub ∧
      y ∉ G_ann '' (shellPieceAnn ∩ shellPieceTube) := by
    intro y hy
    have hy_int : y ∈ (O_in \ N_in) \ (G_ann '' shellPieceAnn) := by
      rw [← hInt_tube]
      exact hSub_intW hy
    exact ⟨fun h => h.2 hy_int.1.1,
           fun h => hy_int.1.2 h.1,
           fun h => hy_int.2 (Set.image_mono Set.inter_subset_left h)⟩

  
  let K_peel_col : Set R3 := C_col ∩ K₀
  have hComp_Kpeel : IsCompact K_peel_col :=
    IsCompact.of_isClosed_subset hComp_Ccol
      (hClosed_Ccol.inter hComp_K0.isClosed) Set.inter_subset_left
  let F_peel_col : Set R3 := β_tube '' K_peel_col
  have hClosed_Fpeel : IsClosed F_peel_col :=
    (hComp_Kpeel.image_of_continuousOn (hPA_βtube.1.mono Set.inter_subset_left)).isClosed

  have hOffFpeel_in_intMcore : M_core \ F_peel_col ⊆ interior M_core := by
    have hOpen_sub : IsOpen (interior W_tube \ F_peel_col) :=
      isOpen_interior.sdiff hClosed_Fpeel
    have hSub_M : interior W_tube \ F_peel_col ⊆ M_core := by
      rintro y ⟨hy_intW, hy_notF⟩
      refine ⟨interior_subset hy_intW, ?_⟩
      rintro ⟨u, hu_diff, rfl⟩
      have hu_intK0 : u ∈ interior K₀ := by
        have h : u ∈ interior K₀ ∩ shellPieceTube := by rwa [hIntK0_inter_tube]
        exact h.1
      exact hy_notF (Set.mem_image_of_mem β_tube ⟨hDiff_sub_Ccol hu_diff, interior_subset hu_intK0⟩)
    intro y ⟨hy_M, hy_notF⟩
    exact interior_maximal hSub_M hOpen_sub ⟨hSub_intW hy_M, hy_notF⟩

  have hKpeel_inter_Tcore : K_peel_col ∩ T_core = tubeModelCoreRelBdry r_in' r_out' := by
    ext u
    constructor
    · rintro ⟨⟨_, hu_K0⟩, hu_T⟩
      refine ⟨hu_T, ?_⟩
      rcases hu_K0.2 with hd_le | hd_ge | ⟨hu0_nonneg, hu1_le⟩
      · exact Or.inl (le_antisymm hd_le hu_T.1)
      · exact Or.inr (Or.inl (le_antisymm hu_T.2.1 hd_ge))
      · right; right
        have h1 : |max (|u 0|) (|u 1|) - 2| ≤ 9 / 16 :=
          le_trans (le_max_left _ _) hu_K0.1.2
        have hm : 23 / 16 ≤ max (|u 0|) (|u 1|) := by linarith [(abs_le.mp h1).1]
        have hu0_pos : 0 < u 0 := by
          rcases le_max_iff.mp hm with h0_ge | h1_ge
          · rw [abs_of_nonneg hu0_nonneg] at h0_ge
            linarith
          · linarith
        rcases hu_T.2.2 with hu0_le | hu1_ge
        · linarith
        · exact ⟨hu0_pos, le_antisymm hu1_le hu1_ge⟩
    · rintro ⟨hu_T, hrel⟩
      have hd_14 : 1 / 4 ≤ plTorusDist u := by linarith [hu_T.1, hr_ord.1]
      have hd_12 : plTorusDist u ≤ 1 / 2 := by linarith [hu_T.2.1, hr_ord.2.2.2.2.2]
      have hu_tube : u ∈ shellPieceTube := by
        refine ⟨⟨hd_14, hd_12⟩, ?_⟩
        rcases hu_T.2.2 with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (by linarith)
      have hu_sh916 : u ∈ plTorusShell (3 / 16) (9 / 16) := ⟨by linarith, by linarith⟩
      refine ⟨⟨?_, hu_sh916, ?_⟩, hu_T⟩
      · rcases hrel with hd_in | hd_out | ⟨hu0_pos, hu1_eq⟩
        · exact Or.inl (Or.inr ⟨hu_tube, by linarith [hd_in, hr_ord.2.1]⟩)
        · exact Or.inl (Or.inl ⟨hu_tube, by linarith [hd_out, hr_ord.2.2.2.2.1]⟩)
        · have hu_wide : u ∈ shellPieceAnnWide :=
            ⟨⟨hd_14, hd_12⟩, le_of_lt hu0_pos, by linarith⟩
          rcases le_total r_out (plTorusDist u) with ho | hlt_o
          · exact Or.inl (Or.inl ⟨hu_tube, ho⟩)
          · rcases le_total (plTorusDist u) r_in with hi | hgt_i
            · exact Or.inl (Or.inr ⟨hu_tube, hi⟩)
            · exact Or.inr ⟨hu_wide, hu_tube, hgt_i, hlt_o⟩
      · rcases hrel with hd_in | hd_out | ⟨hu0_pos, hu1_eq⟩
        · exact Or.inl (le_of_eq hd_in)
        · exact Or.inr (Or.inl (le_of_eq hd_out.symm))
        · exact Or.inr (Or.inr ⟨le_of_lt hu0_pos, le_of_eq hu1_eq⟩)

  have hMcore_inter_Fpeel : M_core ∩ F_peel_col = β_tube '' tubeModelCoreRelBdry r_in' r_out' := by
    rw [← hKpeel_inter_Tcore]
    ext y
    constructor
    · rintro ⟨hy_M, u, hu_Kp, rfl⟩
      have hu_T : u ∈ T_core := by
        by_contra hnot
        exact hy_M.2 (Set.mem_image_of_mem β_tube ⟨hCcol_sub_tube hu_Kp.1, hnot⟩)
      exact Set.mem_image_of_mem β_tube ⟨hu_Kp, hu_T⟩
    · rintro ⟨u, ⟨hu_Kp, hu_T⟩, rfl⟩
      refine ⟨⟨hImg_βtube (Set.mem_image_of_mem β_tube hu_Kp.1), ?_⟩,
        Set.mem_image_of_mem β_tube hu_Kp⟩
      rintro ⟨u', hu'_diff, hEq⟩
      have huu' : u = u' := hInj_βtube hu_Kp.1 (hDiff_sub_Ccol hu'_diff) hEq.symm
      exact hu'_diff.2 (huu' ▸ hu_T)

  let radialScale : R3 → ℝ → R3 := fun u lam =>
    let M : ℝ := max (|u 0|) (|u 1|)
    let c : ℝ := (2 + lam * (M - 2)) / M
    BraidClosure.mkR3 (c * u 0) (c * u 1) (lam * u 2)

  have hRadialProps : ∀ u : R3, plTorusDist u ≤ 1 / 2 →
      radialScale u 1 = u ∧
      Continuous (fun lam : ℝ => radialScale u lam) ∧
      (∀ lam ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
        plTorusDist (radialScale u lam) = lam * plTorusDist u) := by
    intro u hu
    let M : ℝ := max (|u 0|) (|u 1|)
    have h1 : |M - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hu
    have hM_lo : 3 / 2 ≤ M := by linarith [(abs_le.mp h1).1]
    have hM_pos : 0 < M := by linarith
    have hM_ne : M ≠ 0 := ne_of_gt hM_pos
    refine ⟨?_, ?_, ?_⟩
    · have hc1 : (2 + (1 : ℝ) * (M - 2)) / M = 1 := by
        rw [show 2 + (1 : ℝ) * (M - 2) = M by ring, div_self hM_ne]
      apply hR3_ext
      · change ((2 + (1 : ℝ) * (M - 2)) / M) * u 0 = u 0; rw [hc1, one_mul]
      · change ((2 + (1 : ℝ) * (M - 2)) / M) * u 1 = u 1; rw [hc1, one_mul]
      · change (1 : ℝ) * u 2 = u 2; rw [one_mul]
    · refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [radialScale, BraidClosure.mkR3]
      · exact (((continuous_const.add (continuous_id.mul continuous_const)).div_const M).mul
          continuous_const)
      · exact (((continuous_const.add (continuous_id.mul continuous_const)).div_const M).mul
          continuous_const)
      · exact continuous_id.mul continuous_const
    · intro lam ⟨hlam_lo, _⟩
      have hlam_nonneg : 0 ≤ lam := by linarith
      have hnum_pos : 0 < 2 + lam * (M - 2) := by
        have hM2_lo : -(1 / 2 : ℝ) ≤ M - 2 := by linarith [(abs_le.mp h1).1]
        nlinarith
      have hc_pos : 0 < (2 + lam * (M - 2)) / M := div_pos hnum_pos hM_pos
      have hc_nonneg : 0 ≤ (2 + lam * (M - 2)) / M := le_of_lt hc_pos
      let c : ℝ := (2 + lam * (M - 2)) / M
      have hr0 : (radialScale u lam) 0 = c * u 0 := rfl
      have hr1 : (radialScale u lam) 1 = c * u 1 := rfl
      have hr2 : (radialScale u lam) 2 = lam * u 2 := rfl
      have hmax_c : max (|c * u 0|) (|c * u 1|) = 2 + lam * (M - 2) := by
        rw [abs_mul, abs_mul, abs_of_pos hc_pos, ← mul_max_of_nonneg _ _ hc_nonneg]
        dsimp only [c, M]
        exact div_mul_cancel₀ _ hM_ne
      dsimp only [plTorusDist]
      rw [hr0, hr1, hr2, hmax_c]
      rw [show 2 + lam * (M - 2) - 2 = lam * (M - 2) by ring,
        abs_mul, abs_mul, abs_of_nonneg hlam_nonneg,
        ← mul_max_of_nonneg _ _ hlam_nonneg]

  have hRelBdry_not_intTcore : ∀ u_star ∈ tubeModelCoreRelBdry r_in' r_out',
      u_star ∉ interior T_core := by
    intro u_star ⟨hu_T, hrel⟩ hu_int
    have hd_12 : plTorusDist u_star ≤ 1 / 2 := by linarith [hu_T.2.1, hr_ord.2.2.2.2.2]
    rcases hrel with hd_in | hd_out | ⟨hu0_pos, hu1_eq⟩
    · obtain ⟨hRad1, hRadCont, hRadDist⟩ := hRadialProps u_star hd_12
      have hNhds : (fun lam : ℝ => radialScale u_star lam) ⁻¹' interior T_core ∈ nhds (1 : ℝ) :=
        hRadCont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (hRad1.symm ▸ hu_int))
      obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
      let δ : ℝ := min (ε / 2) (1 / 4)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
      have hδ_le1 : δ ≤ ε / 2 := min_le_left _ _
      have hδ_le2 : δ ≤ 1 / 4 := min_le_right _ _
      have hInBall : 1 - δ ∈ Metric.ball (1 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, show (1 : ℝ) - δ - 1 = -δ by ring,
          abs_neg, abs_of_pos hδ_pos]
        linarith
      have hMemT : radialScale u_star (1 - δ) ∈ T_core := interior_subset (hBall hInBall)
      have hd_scaled : plTorusDist (radialScale u_star (1 - δ)) = (1 - δ) * r_in' := by
        rw [hRadDist (1 - δ) ⟨by linarith, by linarith⟩, hd_in]
      have hge : r_in' ≤ plTorusDist (radialScale u_star (1 - δ)) := hMemT.1
      rw [hd_scaled] at hge
      nlinarith [hr_ord.1]
    · obtain ⟨hRad1, hRadCont, hRadDist⟩ := hRadialProps u_star hd_12
      have hNhds : (fun lam : ℝ => radialScale u_star lam) ⁻¹' interior T_core ∈ nhds (1 : ℝ) :=
        hRadCont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (hRad1.symm ▸ hu_int))
      obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
      let δ : ℝ := min (ε / 2) (1 / 4)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
      have hδ_le1 : δ ≤ ε / 2 := min_le_left _ _
      have hδ_le2 : δ ≤ 1 / 4 := min_le_right _ _
      have hInBall : 1 + δ ∈ Metric.ball (1 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, show (1 : ℝ) + δ - 1 = δ by ring, abs_of_pos hδ_pos]
        linarith
      have hMemT : radialScale u_star (1 + δ) ∈ T_core := interior_subset (hBall hInBall)
      have hd_scaled : plTorusDist (radialScale u_star (1 + δ)) = (1 + δ) * r_out' := by
        rw [hRadDist (1 + δ) ⟨by linarith, by linarith⟩, hd_out]
      have hle : plTorusDist (radialScale u_star (1 + δ)) ≤ r_out' := hMemT.2.1
      rw [hd_scaled] at hle
      nlinarith [hr_ord.2.2.2.1, hr_ord.2.2.2.2.1]
    · let g : ℝ → R3 := fun t => BraidClosure.mkR3 (u_star 0) (t * u_star 1) (u_star 2)
      have hg1 : g 1 = u_star := by
        apply hR3_ext
        · rfl
        · change (1 : ℝ) * u_star 1 = u_star 1; ring
        · rfl
      have hCont_g : Continuous g := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
        fin_cases i <;> dsimp [g, BraidClosure.mkR3]
        · exact continuous_const
        · exact continuous_id.mul continuous_const
        · exact continuous_const
      have hNhds : g ⁻¹' interior T_core ∈ nhds (1 : ℝ) :=
        hCont_g.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (hg1.symm ▸ hu_int))
      obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
      let δ : ℝ := min (ε / 2) (1 / 4)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
      have hδ_le1 : δ ≤ ε / 2 := min_le_left _ _
      have hδ_le2 : δ ≤ 1 / 4 := min_le_right _ _
      have hInBall : 1 - δ ∈ Metric.ball (1 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, show (1 : ℝ) - δ - 1 = -δ by ring,
          abs_neg, abs_of_pos hδ_pos]
        linarith
      have hMemT : g (1 - δ) ∈ T_core := interior_subset (hBall hInBall)
      have hg0 : (g (1 - δ)) 0 = u_star 0 := rfl
      have hg1_abs : |(g (1 - δ)) 1| = (1 - δ) * (9 / 32) := by
        change |(1 - δ) * u_star 1| = (1 - δ) * (9 / 32)
        rw [abs_mul, abs_of_pos (by linarith), hu1_eq]
      rcases hMemT.2.2 with h0_le | h1_ge
      · rw [hg0] at h0_le
        linarith
      · rw [hg1_abs] at h1_ge
        linarith

  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  have he0 : ∀ u : R3, inner ℝ e₀ u = u 0 := by
    intro u
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [e₀, BraidClosure.mkR3]
  have hne0 : ∀ u : R3, inner ℝ (-e₀) u = -u 0 := by
    intro u
    rw [inner_neg_left, he0]
  have he1 : ∀ u : R3, inner ℝ e₁ u = u 1 := by
    intro u
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [e₁, BraidClosure.mkR3]
  have hne1 : ∀ u : R3, inner ℝ (-e₁) u = -u 1 := by
    intro u
    rw [inner_neg_left, he1]
  have he2 : ∀ u : R3, inner ℝ e₂ u = u 2 := by
    intro u
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [e₂, BraidClosure.mkR3]
  have hne2 : ∀ u : R3, inner ℝ (-e₂) u = -u 2 := by
    intro u
    rw [inner_neg_left, he2]

  have hPushedChartAt : ∀ u_star ∈ tubeModelCoreRelBdry r_in' r_out',
      (β_tube u_star ∉ interior M_core ∧
       β_tube u_star ∈ closure (interior M_core)) ∧
      ∃ (U : Set R3) (φ φ_inv : R3 → R3),
        β_tube u_star ∈ interior U ∧
        IsPLHomeoOn (closedCube3 1) U φ φ_inv ∧
        U ∩ M_core = φ '' {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} := by
    intro u_star hu_star
    obtain ⟨K, ψ, ψ_inv, hComp_K, hK_sub_intC, hu_intK, hPL_ψ, hKT⟩ :=
      hModelCharts u_star hu_star
    have hK_sub_C : K ⊆ C_col := Set.Subset.trans hK_sub_intC interior_subset
    have hu_K : u_star ∈ K := interior_subset hu_intK
    have hInj_ψ : Set.InjOn ψ (closedCube3 1) := by
      intro x₁ hx₁ x₂ hx₂ hEq
      calc x₁ = ψ_inv (ψ x₁) := (hPL_ψ.2.2.2.2.1 x₁ hx₁).symm
        _ = ψ_inv (ψ x₂) := congrArg ψ_inv hEq
        _ = x₂ := hPL_ψ.2.2.2.2.1 x₂ hx₂
    have hInj_ψinv : Set.InjOn ψ_inv K := by
      intro u₁ hu₁ u₂ hu₂ hEq
      calc u₁ = ψ (ψ_inv u₁) := (hPL_ψ.2.2.2.2.2 u₁ hu₁).symm
        _ = ψ (ψ_inv u₂) := congrArg ψ hEq
        _ = u₂ := hPL_ψ.2.2.2.2.2 u₂ hu₂

    let x_star : R3 := ψ_inv u_star
    have hx_star_cube : x_star ∈ closedCube3 1 := hPL_ψ.2.2.2.1 hu_K
    have hψ_xstar : ψ x_star = u_star := hPL_ψ.2.2.2.2.2 u_star hu_K

    
    obtain ⟨ε_Q, hε_Q, hBall_K⟩ := Metric.isOpen_iff.mp isOpen_interior u_star hu_intK
    let δ_Q : ℝ := ε_Q / 4
    have hδ_Q : 0 < δ_Q := by dsimp [δ_Q]; linarith
    let Q₀ : Set R3 := {u : R3 | ∀ i : Fin 3, |u i - u_star i| ≤ δ_Q}
    let Q₀_open : Set R3 := {u : R3 | ∀ i : Fin 3, |u i - u_star i| < δ_Q}
    have hClosed_Q0 : IsClosed Q₀ := by
      have hEq : Q₀ = ⋂ i : Fin 3, {u : R3 | |u i - u_star i| ≤ δ_Q} := by
        ext u; simp [Q₀]
      rw [hEq]
      exact isClosed_iInter fun i =>
        isClosed_le ((hCont_coord i).sub continuous_const).abs continuous_const
    have hOpen_Q0open : IsOpen Q₀_open := by
      have hEq : Q₀_open = ⋂ i : Fin 3, {u : R3 | |u i - u_star i| < δ_Q} := by
        ext u; simp [Q₀_open]
      rw [hEq]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt ((hCont_coord i).sub continuous_const).abs continuous_const
    have hQ0_sub_K : Q₀ ⊆ K := by
      intro u hu
      apply interior_subset
      apply hBall_K
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ∀ i : Fin 3, |(u - u_star) i| ^ 2 ≤ δ_Q ^ 2 := by
        intro i
        have hi : |u i - u_star i| ≤ δ_Q := hu i
        have h0 : 0 ≤ |u i - u_star i| := abs_nonneg _
        change |u i - u_star i| ^ 2 ≤ δ_Q ^ 2
        nlinarith
      have hnorm_sq : ‖u - u_star‖ ^ 2 = ∑ i : Fin 3, ‖(u - u_star).ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (u - u_star)
      rw [Fin.sum_univ_three] at hnorm_sq
      have h0' : ‖(u - u_star).ofLp 0‖ ^ 2 = |(u - u_star) 0| ^ 2 := by simp [Real.norm_eq_abs]
      have h1' : ‖(u - u_star).ofLp 1‖ ^ 2 = |(u - u_star) 1| ^ 2 := by simp [Real.norm_eq_abs]
      have h2' : ‖(u - u_star).ofLp 2‖ ^ 2 = |(u - u_star) 2| ^ 2 := by simp [Real.norm_eq_abs]
      have hsq0 := hsq 0
      have hsq1 := hsq 1
      have hsq2 := hsq 2
      dsimp only [δ_Q] at hsq0 hsq1 hsq2
      nlinarith [norm_nonneg (u - u_star)]
    have hComp_Q0 : IsCompact Q₀ :=
      IsCompact.of_isClosed_subset hComp_K hClosed_Q0 hQ0_sub_K
    have hu_intQ0 : u_star ∈ interior Q₀ := by
      have hSub_Q0 : Q₀_open ⊆ Q₀ := fun _ hu i => le_of_lt (hu i)
      refine interior_maximal hSub_Q0 hOpen_Q0open ?_
      intro i
      simpa only [sub_self, abs_zero] using hδ_Q

    let cell_Q₀ : PolyCell3 :=
      [(e₀, u_star 0 + δ_Q), (-e₀, -u_star 0 + δ_Q),
       (e₁, u_star 1 + δ_Q), (-e₁, -u_star 1 + δ_Q),
       (e₂, u_star 2 + δ_Q), (-e₂, -u_star 2 + δ_Q)]
    have hCellQ0_eq : polyCellSet cell_Q₀ = Q₀ := by
      ext u
      constructor
      · intro h i
        have h0a := h (e₀, u_star 0 + δ_Q) (by simp [cell_Q₀])
        have h0b := h (-e₀, -u_star 0 + δ_Q) (by simp [cell_Q₀])
        have h1a := h (e₁, u_star 1 + δ_Q) (by simp [cell_Q₀])
        have h1b := h (-e₁, -u_star 1 + δ_Q) (by simp [cell_Q₀])
        have h2a := h (e₂, u_star 2 + δ_Q) (by simp [cell_Q₀])
        have h2b := h (-e₂, -u_star 2 + δ_Q) (by simp [cell_Q₀])
        dsimp only at h0a h0b h1a h1b h2a h2b
        rw [he0 u] at h0a; rw [hne0 u] at h0b
        rw [he1 u] at h1a; rw [hne1 u] at h1b
        rw [he2 u] at h2a; rw [hne2 u] at h2b
        fin_cases i
        · change |u 0 - u_star 0| ≤ δ_Q; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · change |u 1 - u_star 1| ≤ δ_Q; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · change |u 2 - u_star 2| ≤ δ_Q; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · intro h p hp
        have h0 := abs_le.mp (h 0)
        have h1 := abs_le.mp (h 1)
        have h2 := abs_le.mp (h 2)
        simp only [cell_Q₀, List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · dsimp only; rw [he0 u]; linarith
        · dsimp only; rw [hne0 u]; linarith
        · dsimp only; rw [he1 u]; linarith
        · dsimp only; rw [hne1 u]; linarith
        · dsimp only; rw [he2 u]; linarith
        · dsimp only; rw [hne2 u]; linarith

    have hPart_Q0 : IsPolyCellPartition Q₀ [cell_Q₀] := by
      refine ⟨?_, ?_, ?_⟩
      · intro H hH
        simp only [List.mem_singleton] at hH
        rw [hH, hCellQ0_eq]
        exact ⟨u_star, hu_intQ0⟩
      · intro i j hij
        have hi : i.val < 1 := i.isLt
        have hj : j.val < 1 := j.isLt
        exact absurd (Fin.ext (by omega)) hij
      · ext u
        simp [hCellQ0_eq]

    have hPA_ψinv_Q0 : IsPiecewiseAffineMapOn Q₀ ψ_inv :=
      hPAOpen.2.2.1 K Q₀ [cell_Q₀] ψ_inv hPL_ψ.2.1 hQ0_sub_K hPart_Q0
    have hOpen_ψinv_intQ0 : IsOpen (ψ_inv '' interior Q₀) :=
      (hPAOpen.1 Q₀ ψ_inv hComp_Q0 hPA_ψinv_Q0 (hInj_ψinv.mono hQ0_sub_K)).1
    have hSub_ψinv_intQ0 : ψ_inv '' interior Q₀ ⊆ closedCube3 1 := by
      rintro _ ⟨u, hu, rfl⟩
      exact hPL_ψ.2.2.2.1 (hQ0_sub_K (interior_subset hu))
    have hx_star_open : x_star ∈ openCube3 1 :=
      hOpenSubCube1_in_openCube1 hOpen_ψinv_intQ0 hSub_ψinv_intQ0
        (Set.mem_image_of_mem ψ_inv hu_intQ0)

    
    have hx_star_z_nonneg : 0 ≤ x_star 2 := by
      have hu_KT : u_star ∈ K ∩ T_core := ⟨hu_K, hu_star.1⟩
      rw [hKT] at hu_KT
      rcases hu_KT with ⟨x', ⟨hx'_c, hx'_z⟩, hEq⟩
      have hx_eq : x_star = x' := by
        dsimp only [x_star]
        rw [← hEq, hPL_ψ.2.2.2.2.1 x' hx'_c]
      rwa [hx_eq]

    have hx_star_z0 : x_star 2 = 0 := by
      rcases lt_or_eq_of_le hx_star_z_nonneg with hpos | hzero
      · exfalso
        have hOpen_Vψ : IsOpen (ψ '' openCube3 1) := by
          rw [← hInt_cube1]
          exact (hPAOpen.1 (closedCube3 1) ψ hComp_cube1 hPL_ψ.1 hInj_ψ).1
        have hSub_Vψ_K : ψ '' openCube3 1 ⊆ K := by
          rintro _ ⟨x, hx, rfl⟩
          exact hPL_ψ.2.2.1 (fun i => le_of_lt (hx i))
        have hCont_z_Vψ : ContinuousOn (fun u : R3 => (ψ_inv u) 2) (ψ '' openCube3 1) :=
          (hCont_coord 2).comp_continuousOn (hPL_ψ.2.1.1.mono hSub_Vψ_K)
        let V_pos : Set R3 := (ψ '' openCube3 1) ∩ (fun u : R3 => (ψ_inv u) 2) ⁻¹' Set.Ioi (0 : ℝ)
        have hOpen_Vpos : IsOpen V_pos :=
          hCont_z_Vψ.isOpen_inter_preimage hOpen_Vψ isOpen_Ioi
        have hSub_Vpos_T : V_pos ⊆ T_core := by
          rintro _ ⟨⟨x, hx_open, rfl⟩, hx_gt⟩
          have hx_c : x ∈ closedCube3 1 := fun i => le_of_lt (hx_open i)
          have hx_z : 0 < x 2 := by
            simpa only [Set.mem_preimage, Set.mem_Ioi, hPL_ψ.2.2.2.2.1 x hx_c] using hx_gt
          have hmem : ψ x ∈ K ∩ T_core := by
            rw [hKT]
            exact Set.mem_image_of_mem ψ ⟨hx_c, le_of_lt hx_z⟩
          exact hmem.2
        have hu_Vpos : u_star ∈ V_pos :=
          ⟨hψ_xstar ▸ Set.mem_image_of_mem ψ hx_star_open, hpos⟩
        exact hRelBdry_not_intTcore u_star hu_star
          (interior_maximal hSub_Vpos_T hOpen_Vpos hu_Vpos)
      · exact hzero.symm

    
    let U : Set R3 := β_tube '' K
    let φ : R3 → R3 := fun x => β_tube (ψ x)
    let φ_inv : R3 → R3 := fun y => ψ_inv (β_tube_inv y)

    obtain ⟨cells_K, hPart_K, _⟩ := hPL_ψ.2.1.2
    have hPA_β_K : IsPiecewiseAffineMapOn K β_tube :=
      hPAOpen.2.2.1 C_col K cells_K β_tube hPL_βtube.1 hK_sub_C hPart_K
    obtain ⟨hOpen_βintK, β_K_inv, hPL_βK⟩ :=
      hPAOpen.1 K β_tube hComp_K hPA_β_K (hInj_βtube.mono hK_sub_C)
    have hy_star_intU : β_tube u_star ∈ interior U :=
      interior_maximal (Set.image_mono interior_subset) hOpen_βintK
        (Set.mem_image_of_mem β_tube hu_intK)
    have hComp_U : IsCompact U := hComp_K.image_of_continuousOn hPA_β_K.1
    obtain ⟨cells_U, hPart_U, _⟩ := hPL_βK.2.1.2
    have hPA_βinv_U : IsPiecewiseAffineMapOn U β_tube_inv :=
      hPAOpen.2.2.1 (β_tube '' C_col) U cells_U β_tube_inv
        hPL_βtube.2.1 (Set.image_mono hK_sub_C) hPart_U

    have hPA_φ : IsPiecewiseAffineMapOn (closedCube3 1) φ :=
      hPAOpen.2.1 (closedCube3 1) K ψ β_tube hComp_cube1 hComp_K hPL_ψ.2.2.1 hPL_ψ.1 hPA_β_K
    have hMaps_βinv_UK : Set.MapsTo β_tube_inv U K := by
      rintro _ ⟨u, hu, rfl⟩
      rw [hPL_βtube.2.2.2.2.1 u (hK_sub_C hu)]
      exact hu
    have hPA_φinv : IsPiecewiseAffineMapOn U φ_inv :=
      hPAOpen.2.1 U K β_tube_inv ψ_inv hComp_U hComp_K hMaps_βinv_UK hPA_βinv_U hPL_ψ.2.1
    have hPL_φ : IsPLHomeoOn (closedCube3 1) U φ φ_inv := by
      refine ⟨hPA_φ, hPA_φinv, ?_, ?_, ?_, ?_⟩
      · intro x hx
        exact Set.mem_image_of_mem β_tube (hPL_ψ.2.2.1 hx)
      · intro y hy
        exact hPL_ψ.2.2.2.1 (hMaps_βinv_UK hy)
      · intro x hx
        dsimp only [φ, φ_inv]
        rw [hPL_βtube.2.2.2.2.1 (ψ x) (hK_sub_C (hPL_ψ.2.2.1 hx)), hPL_ψ.2.2.2.2.1 x hx]
      · rintro _ ⟨u, hu, rfl⟩
        dsimp only [φ, φ_inv]
        rw [hPL_βtube.2.2.2.2.1 u (hK_sub_C hu), hPL_ψ.2.2.2.2.2 u hu]

    have hUM : U ∩ M_core = φ '' {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} := by
      have hUK_M : U ∩ M_core = β_tube '' (K ∩ T_core) := by
        ext y
        constructor
        · rintro ⟨⟨u, hu_K', rfl⟩, hy_M⟩
          have hu_T : u ∈ T_core := by
            by_contra hnot
            exact hy_M.2 (Set.mem_image_of_mem β_tube ⟨hCcol_sub_tube (hK_sub_C hu_K'), hnot⟩)
          exact Set.mem_image_of_mem β_tube ⟨hu_K', hu_T⟩
        · rintro ⟨u, ⟨hu_K', hu_T⟩, rfl⟩
          refine ⟨Set.mem_image_of_mem β_tube hu_K',
            hImg_βtube (Set.mem_image_of_mem β_tube (hK_sub_C hu_K')), ?_⟩
          rintro ⟨u', hu'_diff, hEq⟩
          have huu' : u = u' := hInj_βtube (hK_sub_C hu_K') (hDiff_sub_Ccol hu'_diff) hEq.symm
          exact hu'_diff.2 (huu' ▸ hu_T)
      rw [hUK_M, hKT, Set.image_image]

    have hInj_φ : Set.InjOn φ (closedCube3 1) := by
      intro x₁ hx₁ x₂ hx₂ hEq
      calc x₁ = φ_inv (φ x₁) := (hPL_φ.2.2.2.2.1 x₁ hx₁).symm
        _ = φ_inv (φ x₂) := congrArg φ_inv hEq
        _ = x₂ := hPL_φ.2.2.2.2.1 x₂ hx₂

    have hOpen_φpos_in_intM : ∀ x ∈ openCube3 1, 0 < x 2 → φ x ∈ interior M_core := by
      have hOpen_Vφ : IsOpen (φ '' openCube3 1) := by
        rw [← hInt_cube1]
        exact (hPAOpen.1 (closedCube3 1) φ hComp_cube1 hPA_φ hInj_φ).1
      have hSub_Vφ_U : φ '' openCube3 1 ⊆ U := by
        rintro _ ⟨x, hx, rfl⟩
        exact hPL_φ.2.2.1 (fun i => le_of_lt (hx i))
      have hCont_z_Vφ : ContinuousOn (fun y : R3 => (φ_inv y) 2) (φ '' openCube3 1) :=
        (hCont_coord 2).comp_continuousOn (hPA_φinv.1.mono hSub_Vφ_U)
      let V_φpos : Set R3 := (φ '' openCube3 1) ∩ (fun y : R3 => (φ_inv y) 2) ⁻¹' Set.Ioi (0 : ℝ)
      have hOpen_Vφpos : IsOpen V_φpos :=
        hCont_z_Vφ.isOpen_inter_preimage hOpen_Vφ isOpen_Ioi
      have hSub_Vφpos_M : V_φpos ⊆ M_core := by
        rintro _ ⟨⟨x, hx_open, rfl⟩, hx_gt⟩
        have hx_c : x ∈ closedCube3 1 := fun i => le_of_lt (hx_open i)
        have hx_z : 0 < x 2 := by
          simpa only [Set.mem_preimage, Set.mem_Ioi, hPL_φ.2.2.2.2.1 x hx_c] using hx_gt
        have hmem : φ x ∈ U ∩ M_core := by
          rw [hUM]
          exact Set.mem_image_of_mem φ ⟨hx_c, le_of_lt hx_z⟩
        exact hmem.2
      intro x hx_open hx_pos
      have hx_c : x ∈ closedCube3 1 := fun i => le_of_lt (hx_open i)
      refine interior_maximal hSub_Vφpos_M hOpen_Vφpos ⟨Set.mem_image_of_mem φ hx_open, ?_⟩
      change 0 < (φ_inv (φ x)) 2
      rw [hPL_φ.2.2.2.2.1 x hx_c]
      exact hx_pos

    
    let γ_z : ℝ → R3 := fun t => BraidClosure.mkR3 (x_star 0) (x_star 1) t
    have hγ0 : γ_z 0 = x_star := by
      apply hR3_ext
      · rfl
      · rfl
      · exact hx_star_z0.symm
    have hφγ0 : φ (γ_z 0) = β_tube u_star := by
      rw [hγ0]
      dsimp only [φ]
      rw [hψ_xstar]
    have hCont_γz : Continuous γ_z := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [γ_z, BraidClosure.mkR3]
      · exact continuous_const
      · exact continuous_const
      · exact continuous_id
    have hγz_open : ∀ t : ℝ, |t| < 1 → γ_z t ∈ openCube3 1 := by
      intro t ht i
      fin_cases i
      · exact hx_star_open 0
      · exact hx_star_open 1
      · exact ht
    have hMaps_γz : Set.MapsTo γ_z (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) (closedCube3 1) := by
      intro t ht i
      exact le_of_lt (hγz_open t (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩) i)
    have hContAt_φγ : ContinuousAt (fun t : ℝ => φ (γ_z t)) 0 :=
      (hPA_φ.1.comp hCont_γz.continuousOn hMaps_γz).continuousAt
        (Icc_mem_nhds (by norm_num) (by norm_num))

    refine ⟨⟨?_, ?_⟩, U, φ, φ_inv, hy_star_intU, hPL_φ, hUM⟩
    · intro hy_intM
      have hNhds : (fun t : ℝ => φ (γ_z t)) ⁻¹' interior M_core ∈ nhds (0 : ℝ) :=
        hContAt_φγ.preimage_mem_nhds (isOpen_interior.mem_nhds (hφγ0.symm ▸ hy_intM))
      obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
      let δ : ℝ := min (ε / 2) (1 / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
      have hδ_le1 : δ ≤ ε / 2 := min_le_left _ _
      have hδ_le2 : δ ≤ 1 / 2 := min_le_right _ _
      have hInBall : -δ ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ_pos]
        linarith
      have hx_neg_c : γ_z (-δ) ∈ closedCube3 1 :=
        fun i => le_of_lt (hγz_open (-δ) (by rw [abs_neg, abs_of_pos hδ_pos]; linarith) i)
      have hy_UM : φ (γ_z (-δ)) ∈ U ∩ M_core :=
        ⟨hPL_φ.2.2.1 hx_neg_c, interior_subset (hBall hInBall)⟩
      rw [hUM] at hy_UM
      rcases hy_UM with ⟨x', ⟨hx'_c, hx'_z⟩, hEq⟩
      have hx'_eq : x' = γ_z (-δ) := hInj_φ hx'_c hx_neg_c hEq
      rw [hx'_eq] at hx'_z
      change 0 ≤ -δ at hx'_z
      linarith
    · rw [mem_closure_iff]
      intro O_nhd hOpen_O hy_O
      have hNhds : (fun t : ℝ => φ (γ_z t)) ⁻¹' O_nhd ∈ nhds (0 : ℝ) :=
        hContAt_φγ.preimage_mem_nhds (hOpen_O.mem_nhds (hφγ0.symm ▸ hy_O))
      obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
      let δ : ℝ := min (ε / 2) (1 / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
      have hδ_le1 : δ ≤ ε / 2 := min_le_left _ _
      have hδ_le2 : δ ≤ 1 / 2 := min_le_right _ _
      have hInBall : δ ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
        linarith
      have hx_pos_open : γ_z δ ∈ openCube3 1 :=
        hγz_open δ (by rw [abs_of_pos hδ_pos]; linarith)
      exact ⟨φ (γ_z δ), hBall hInBall, hOpen_φpos_in_intM (γ_z δ) hx_pos_open hδ_pos⟩

  have hFr_Mcore : M_core \ interior M_core = β_tube '' tubeModelCoreRelBdry r_in' r_out' := by
    refine Set.Subset.antisymm ?_ ?_
    · intro y ⟨hy_M, hy_not_int⟩
      have hy_F : y ∈ F_peel_col := by
        by_contra hnotF
        exact hy_not_int (hOffFpeel_in_intMcore ⟨hy_M, hnotF⟩)
      rw [← hMcore_inter_Fpeel]
      exact ⟨hy_M, hy_F⟩
    · rintro _ ⟨u_star, hu_star, rfl⟩
      have hy_MF : β_tube u_star ∈ M_core ∩ F_peel_col := by
        rw [hMcore_inter_Fpeel]
        exact Set.mem_image_of_mem β_tube hu_star
      exact ⟨hy_MF.1, (hPushedChartAt u_star hu_star).1.1⟩

  have hMan_Mcore : IsPLManifoldWithBdry3 M_core := by
    intro y hy
    rw [hFr_Mcore] at hy
    rcases hy with ⟨u_star, hu_star, rfl⟩
    exact (hPushedChartAt u_star hu_star).2

  have hRegClosed_Mcore : M_core ⊆ closure (interior M_core) := by
    intro y hy_M
    by_cases hy_int : y ∈ interior M_core
    · exact subset_closure hy_int
    · have hy_fr : y ∈ M_core \ interior M_core := ⟨hy_M, hy_int⟩
      rw [hFr_Mcore] at hy_fr
      rcases hy_fr with ⟨u_star, hu_star, rfl⟩
      exact (hPushedChartAt u_star hu_star).1.2

  
  have hRegClosed_peel :
      W_tube \ (β_ext '' interior K₀) ⊆ closure (interior (W_tube \ (β_ext '' interior K₀))) := by
    rwa [← hMcore_peel]

  obtain ⟨hComp_peel, cells_core, hPart_peel⟩ :=
    hPAOpen.2.2.2 W_tube (tubePeelExtDom r_in r_out) K₀ cells_tube L_peel β_ext
      hComp_tube hPart_tube hComp_extDom hPA_βext hInj_βext
      hComp_K0 hK0_sub_extDom hPart_K0 hRegClosed_peel

  have hComp_Mcore : IsCompact M_core := by rwa [hMcore_peel]
  have hPart_Mcore : IsPolyCellPartition M_core cells_core := by rwa [hMcore_peel]

  exact ⟨r_in, r_out, β_tube, β_tube_inv, M_core, cells_core,
    hr_in, hr_out,
    hPL_βtube, hImg_βtube,
    hβ_out, hβ_in, hβ_ann,
    hProp_C_out, hProp_C_in, hProp_C_ann,
    rfl, hComp_Mcore, hPart_Mcore, hMan_Mcore,
    Set.sdiff_subset, hAvoid_Mcore, hFr_Mcore⟩

