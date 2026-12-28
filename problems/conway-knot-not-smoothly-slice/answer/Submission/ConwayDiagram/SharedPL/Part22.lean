import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part02

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem bicollar_cap_and_rescale_cell_partition : ∀ (V : CombMan3) (F F' : R3 → (Fin V.n → ℝ)) (ε : ℝ)
      (D_hole W_keep : Set R3) (cells_F cells_hole cells_keep : List PolyCell3)
      (Ψ_cap : R3 → R3),
      ε ∈ Set.Ioo (0 : ℝ) 1 →
      ContinuousOn F' (closedCube3 1) →
      IsPolyCellPartition (closedCube3 1) cells_F →
      (∀ H ∈ cells_F,
        (∃ A : R3 →ᵃ[ℝ] (Fin V.n → ℝ), Set.EqOn F A (polyCellSet H)) ∧
        (∃ t ∈ V.tets, F '' (polyCellSet H) ⊆ simplexCarrier V.n (tetFinset t))) →
      D_hole ∪ W_keep = closedCube3 1 →
      Disjoint (interior D_hole) (interior W_keep) →
      IsPolyCellPartition D_hole cells_hole →
      IsPolyCellPartition W_keep cells_keep →
      IsPiecewiseAffineMapOn D_hole Ψ_cap →
      Set.MapsTo Ψ_cap D_hole (closedCube3 1) →
      Set.EqOn F' (fun x => F (Ψ_cap x)) D_hole →
      Set.EqOn F' (fun x => F (scaleZ3 ε x)) W_keep →
      ∃ cells' : List PolyCell3,
        IsPolyCellPartition (closedCube3 1) cells' ∧
        ∀ H ∈ cells',
          (∃ A : R3 →ᵃ[ℝ] (Fin V.n → ℝ), Set.EqOn F' A (polyCellSet H)) ∧
          (∃ t ∈ V.tets, F' '' (polyCellSet H) ⊆ simplexCarrier V.n (tetFinset t)) :=
by
  classical
  intro V F F' ε D_hole W_keep cells_F _cells_hole cells_keep Ψ_cap
    hε _hCont_F' hPart_F hAff_F hUnion hDisjInt _hPart_hole hPart_keep
    hPA_cap hMaps_cap hEq_hole hEq_keep

  let scaleZ3Lin : R3 →ₗ[ℝ] R3 := {
    toFun := scaleZ3 ε
    map_add' := fun x y => by
      ext i
      fin_cases i
      · simp [scaleZ3, BraidClosure.mkR3]
      · simp [scaleZ3, BraidClosure.mkR3]
      · simp [scaleZ3, BraidClosure.mkR3]; ring
    map_smul' := fun r x => by
      ext i
      fin_cases i
      · simp [scaleZ3, BraidClosure.mkR3]
      · simp [scaleZ3, BraidClosure.mkR3]
      · simp [scaleZ3, BraidClosure.mkR3]; ring
  }
  have hScale_maps : Set.MapsTo (scaleZ3 ε) W_keep (closedCube3 1) := by
    intro x hxW i
    have hx : x ∈ closedCube3 1 := by
      rw [← hUnion]
      exact Or.inr hxW
    fin_cases i
    · exact hx 0
    · exact hx 1
    · change |ε * x 2| ≤ 1
      rw [abs_mul, abs_of_pos hε.1]
      have hx2 : |x 2| ≤ 1 := hx 2
      have h0 : 0 ≤ |x 2| := abs_nonneg _
      nlinarith [hε.2]

  have hCellConvex : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab q hq
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * inner ℝ q.1 x + b * inner ℝ q.1 y
        ≤ a * q.2 + b * q.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx q hq) ha)
            (mul_le_mul_of_nonneg_left (hy q hq) hb)
      _ = (a + b) * q.2 := by ring
      _ = q.2 := by rw [hab, one_mul]

  have hIntStrictGt : ∀ (S : Set R3) (x₀ : R3) (n : R3) (c : ℝ),
      x₀ ∈ interior S → n ≠ 0 → (∀ z ∈ S, c ≤ inner ℝ n z) → c < inner ℝ n x₀ := by
    intro S x₀ n c hx₀ hn hGe
    obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
    have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn
    have hn_ne : ‖n‖ ≠ 0 := ne_of_gt hn_pos
    let t : ℝ := δ / (2 * ‖n‖)
    have ht_pos : 0 < t := div_pos hδ (by linarith)
    let z : R3 := x₀ - t • n
    have hz_ball : z ∈ Metric.ball x₀ δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z - x₀ = -(t • n) := by dsimp [z]; abel
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
      have hprod : t * ‖n‖ = δ / 2 := by
        dsimp [t]
        field_simp [hn_ne]
      rw [hprod]
      linarith
    have hz_S : z ∈ S := interior_subset (hBall hz_ball)
    have hle : c ≤ inner ℝ n z := hGe z hz_S
    dsimp [z] at hle
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at hle
    have hpos_term : 0 < t * ‖n‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hn_pos)
    linarith

  have hSepDisj : ∀ (n : R3) (c : ℝ) (S₁ S₂ : Set R3),
      n ≠ 0 →
      (∀ x ∈ S₁, inner ℝ n x ≤ c) →
      (∀ x ∈ S₂, c ≤ inner ℝ n x) →
      Disjoint (interior S₁) (interior S₂) := by
    intro n c S₁ S₂ hn hLe hGe
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hgt : c < inner ℝ n x := hIntStrictGt S₂ x n c hx₂ hn hGe
    have hle : inner ℝ n x ≤ c := hLe x (interior_subset hx₁)
    linarith

  have hHalfEmptyImpSub : ∀ (H : PolyCell3) (a : R3) (c : ℝ),
      (interior (polyCellSet H)).Nonempty →
      ¬ (interior (polyCellSet ((a, c) :: H))).Nonempty →
      ∀ y ∈ polyCellSet H, c ≤ inner ℝ a y := by
    intro H a c ⟨x₀, hx₀⟩ hEmp y hy
    by_contra hnot
    have hlt : inner ℝ a y < c := not_le.mp hnot
    obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
    let d : ℝ := c - inner ℝ a y
    have hd_pos : 0 < d := by dsimp [d]; linarith
    let M : ℝ := |inner ℝ a x₀ - inner ℝ a y| + 1
    have hM_pos : 0 < M := by dsimp [M]; positivity
    let t : ℝ := min (1 / 2) (d / (2 * M))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hd_pos (by linarith))
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_le_div : t ≤ d / (2 * M) := min_le_right _ _
    have ht_2M : t * (2 * M) ≤ d := (le_div_iff₀ (by linarith)).mp ht_le_div
    have hdiff_lt_M : inner ℝ a x₀ - inner ℝ a y < M := by
      dsimp [M]
      linarith [le_abs_self (inner ℝ a x₀ - inner ℝ a y)]
    have ht_diff_lt : t * (inner ℝ a x₀ - inner ℝ a y) < d := by
      have h1 : t * (inner ℝ a x₀ - inner ℝ a y) < t * M :=
        mul_lt_mul_of_pos_left hdiff_lt_M ht_pos
      linarith [mul_pos ht_pos hM_pos]
    let x_t : R3 := (1 - t) • y + t • x₀
    have hx_t_lt : inner ℝ a x_t < c := by
      dsimp [x_t]
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have hlin : (1 - t) * inner ℝ a y + t * inner ℝ a x₀ =
          inner ℝ a y + t * (inner ℝ a x₀ - inner ℝ a y) := by ring
      rw [hlin]
      dsimp [d] at ht_diff_lt
      linarith
    let U : Set R3 := Metric.ball x_t (t * δ) ∩ {w : R3 | inner ℝ a w < c}
    have hOpen_U : IsOpen U :=
      Metric.isOpen_ball.inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const)
    have hx_t_mem : x_t ∈ U := ⟨Metric.mem_ball_self (mul_pos ht_pos hδ), hx_t_lt⟩
    have hU_sub : U ⊆ polyCellSet ((a, c) :: H) := by
      intro w ⟨hw_ball, hw_lt⟩
      let z : R3 := x₀ + t⁻¹ • (w - x_t)
      have hz_ball : z ∈ Metric.ball x₀ δ := by
        rw [Metric.mem_ball, dist_eq_norm] at hw_ball ⊢
        have hsub : z - x₀ = t⁻¹ • (w - x_t) := by dsimp [z]; abel
        rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt ht_pos))]
        calc t⁻¹ * ‖w - x_t‖
            < t⁻¹ * (t * δ) := mul_lt_mul_of_pos_left hw_ball (inv_pos.mpr ht_pos)
          _ = δ := inv_mul_cancel_left₀ (ne_of_gt ht_pos) δ
      have hz_H : z ∈ polyCellSet H := interior_subset (hBall hz_ball)
      have hw_comb : (1 - t) • y + t • z = w := by
        dsimp [z, x_t]
        rw [smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt ht_pos), one_smul]
        abel
      have hw_H : w ∈ polyCellSet H := by
        rw [← hw_comb]
        exact hCellConvex H hy hz_H (by linarith) (le_of_lt ht_pos) (by ring)
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hqH
      · exact le_of_lt hw_lt
      · exact hw_H q hqH
    exact hEmp ⟨x_t, interior_maximal hU_sub hOpen_U hx_t_mem⟩

  let splitCellByPlane : R3 × ℝ → PolyCell3 → List PolyCell3 := fun p H =>
    if p.1 = 0 then [H]
    else if (interior (polyCellSet ((p.1, p.2) :: H))).Nonempty then
      if (interior (polyCellSet ((-p.1, -p.2) :: H))).Nonempty then
        [(p.1, p.2) :: H, (-p.1, -p.2) :: H]
      else
        [(p.1, p.2) :: H]
    else
      [(-p.1, -p.2) :: H]

  have hConsSub : ∀ (r : R3 × ℝ) (H : PolyCell3), polyCellSet (r :: H) ⊆ polyCellSet H :=
    fun _ _ _ hx q hq => hx q (List.mem_cons_of_mem _ hq)

  have hSplitCellProps : ∀ (p : R3 × ℝ) (H : PolyCell3),
      (interior (polyCellSet H)).Nonempty →
      (∀ Q ∈ splitCellByPlane p H, (interior (polyCellSet Q)).Nonempty) ∧
      (∀ Q ∈ splitCellByPlane p H, polyCellSet Q ⊆ polyCellSet H) ∧
      (∀ Q ∈ splitCellByPlane p H,
        (∀ x ∈ polyCellSet Q, inner ℝ p.1 x ≤ p.2) ∨
        (∀ x ∈ polyCellSet Q, p.2 ≤ inner ℝ p.1 x)) ∧
      (splitCellByPlane p H).Pairwise
        (fun Q₁ Q₂ => Disjoint (interior (polyCellSet Q₁)) (interior (polyCellSet Q₂))) ∧
      polyCellSet H = {x : R3 | ∃ Q ∈ splitCellByPlane p H, x ∈ polyCellSet Q} := by
    intro p H hIntH
    dsimp only [splitCellByPlane]
    by_cases hp0 : p.1 = 0
    · simp only [hp0, ↓reduceIte]
      refine ⟨?_, ?_, ?_, List.pairwise_singleton _ _, ?_⟩
      · intro Q hQ; rcases List.mem_singleton.mp hQ with rfl; exact hIntH
      · intro Q hQ; rcases List.mem_singleton.mp hQ with rfl; exact Set.Subset.rfl
      · intro Q _
        rcases le_total (0 : ℝ) p.2 with h0le | hle0
        · exact Or.inl fun x _ => by rw [inner_zero_left]; exact h0le
        · exact Or.inr fun x _ => by rw [inner_zero_left]; exact hle0
      · ext x; simp
    · simp only [hp0, ↓reduceIte]
      by_cases hne_le : (interior (polyCellSet ((p.1, p.2) :: H))).Nonempty
      · simp only [hne_le, ↓reduceIte]
        by_cases hne_ge : (interior (polyCellSet ((-p.1, -p.2) :: H))).Nonempty
        · simp only [hne_ge, ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro Q hQ
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
            rcases hQ with rfl | rfl
            · exact hne_le
            · exact hne_ge
          · intro Q hQ
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
            rcases hQ with rfl | rfl
            · exact hConsSub _ H
            · exact hConsSub _ H
          · intro Q hQ
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
            rcases hQ with rfl | rfl
            · exact Or.inl fun x hx => hx (p.1, p.2) List.mem_cons_self
            · refine Or.inr fun x hx => ?_
              have hneg : inner ℝ (-p.1) x ≤ -p.2 := hx (-p.1, -p.2) List.mem_cons_self
              rw [inner_neg_left] at hneg
              linarith
          · rw [List.pairwise_cons]
            refine ⟨?_, List.pairwise_singleton _ _⟩
            intro Q₂ hQ₂
            rcases List.mem_singleton.mp hQ₂ with rfl
            refine hSepDisj p.1 p.2 _ _ hp0
              (fun x hx => hx (p.1, p.2) List.mem_cons_self) ?_
            intro x hx
            have hneg : inner ℝ (-p.1) x ≤ -p.2 := hx (-p.1, -p.2) List.mem_cons_self
            rw [inner_neg_left] at hneg
            linarith
          · ext x
            constructor
            · intro hx
              rcases le_total (inner ℝ p.1 x) p.2 with hle | hge
              · refine ⟨(p.1, p.2) :: H, List.mem_cons_self, fun q hq => ?_⟩
                rcases List.mem_cons.mp hq with rfl | hqH
                · exact hle
                · exact hx q hqH
              · refine ⟨(-p.1, -p.2) :: H, List.mem_cons_of_mem _ List.mem_cons_self, fun q hq => ?_⟩
                rcases List.mem_cons.mp hq with rfl | hqH
                · change inner ℝ (-p.1) x ≤ -p.2
                  rw [inner_neg_left]; linarith
                · exact hx q hqH
            · rintro ⟨Q, hQ, hx⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
              rcases hQ with rfl | rfl
              · exact hConsSub _ H hx
              · exact hConsSub _ H hx
        · simp only [hne_ge, ↓reduceIte]
          have hAllLe : ∀ y ∈ polyCellSet H, inner ℝ p.1 y ≤ p.2 := by
            intro y hy
            have h := hHalfEmptyImpSub H (-p.1) (-p.2) hIntH hne_ge y hy
            rw [inner_neg_left] at h
            linarith
          have hSetEq : polyCellSet ((p.1, p.2) :: H) = polyCellSet H := by
            refine Set.Subset.antisymm (hConsSub _ H) ?_
            intro y hy q hq
            rcases List.mem_cons.mp hq with rfl | hqH
            · exact hAllLe y hy
            · exact hy q hqH
          refine ⟨?_, ?_, ?_, List.pairwise_singleton _ _, ?_⟩
          · intro Q hQ; rcases List.mem_singleton.mp hQ with rfl; exact hne_le
          · intro Q hQ; rcases List.mem_singleton.mp hQ with rfl; exact hConsSub _ H
          · intro Q hQ; rcases List.mem_singleton.mp hQ with rfl
            exact Or.inl fun x hx => hx (p.1, p.2) List.mem_cons_self
          · ext x; simp [hSetEq]
      · simp only [hne_le, ↓reduceIte]
        have hAllGe : ∀ y ∈ polyCellSet H, p.2 ≤ inner ℝ p.1 y :=
          hHalfEmptyImpSub H p.1 p.2 hIntH hne_le
        have hSetEq : polyCellSet ((-p.1, -p.2) :: H) = polyCellSet H := by
          refine Set.Subset.antisymm (hConsSub _ H) ?_
          intro y hy q hq
          rcases List.mem_cons.mp hq with rfl | hqH
          · change inner ℝ (-p.1) y ≤ -p.2
            rw [inner_neg_left]; linarith [hAllGe y hy]
          · exact hy q hqH
        refine ⟨?_, ?_, ?_, List.pairwise_singleton _ _, ?_⟩
        · intro Q hQ; rcases List.mem_singleton.mp hQ with rfl
          rwa [hSetEq]
        · intro Q hQ; rcases List.mem_singleton.mp hQ with rfl; exact hConsSub _ H
        · intro Q hQ; rcases List.mem_singleton.mp hQ with rfl
          refine Or.inr fun x hx => ?_
          have hneg : inner ℝ (-p.1) x ≤ -p.2 := hx (-p.1, -p.2) List.mem_cons_self
          rw [inner_neg_left] at hneg; linarith
        · ext x; simp [hSetEq]

  have hFlatSplit : ∀ (p : R3 × ℝ) (L : List PolyCell3),
      (∀ H ∈ L, (interior (polyCellSet H)).Nonempty) →
      L.Pairwise (fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))) →
      let L₁ := L.flatMap (splitCellByPlane p)
      (∀ Q ∈ L₁, (interior (polyCellSet Q)).Nonempty) ∧
      (∀ Q ∈ L₁, ∃ H ∈ L, polyCellSet Q ⊆ polyCellSet H) ∧
      (∀ Q ∈ L₁,
        (∀ x ∈ polyCellSet Q, inner ℝ p.1 x ≤ p.2) ∨
        (∀ x ∈ polyCellSet Q, p.2 ≤ inner ℝ p.1 x)) ∧
      L₁.Pairwise (fun Q₁ Q₂ => Disjoint (interior (polyCellSet Q₁)) (interior (polyCellSet Q₂))) ∧
      {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} = {x : R3 | ∃ Q ∈ L₁, x ∈ polyCellSet Q} := by
    intro p L
    induction L with
    | nil =>
      intro _ _
      refine ⟨?_, ?_, ?_, List.Pairwise.nil, rfl⟩
      · intro _ h; cases h
      · intro _ h; cases h
      · intro _ h; cases h
    | cons H tl ih =>
      intro hNe hPW
      rw [List.pairwise_cons] at hPW
      have hH_ne : (interior (polyCellSet H)).Nonempty := hNe H List.mem_cons_self
      have htl_ne : ∀ H' ∈ tl, (interior (polyCellSet H')).Nonempty :=
        fun H' hH' => hNe H' (List.mem_cons_of_mem _ hH')
      obtain ⟨hSp_ne, hSp_sub, hSp_side, hSp_pw, hSp_cov⟩ := hSplitCellProps p H hH_ne
      obtain ⟨hIH_ne, hIH_sub, hIH_side, hIH_pw, hIH_cov⟩ := ih htl_ne hPW.2
      dsimp only
      rw [List.flatMap_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro Q hQ
        rcases List.mem_append.mp hQ with h1 | h2
        · exact hSp_ne Q h1
        · exact hIH_ne Q h2
      · intro Q hQ
        rcases List.mem_append.mp hQ with h1 | h2
        · exact ⟨H, List.mem_cons_self, hSp_sub Q h1⟩
        · obtain ⟨H', hH', hSub'⟩ := hIH_sub Q h2
          exact ⟨H', List.mem_cons_of_mem _ hH', hSub'⟩
      · intro Q hQ
        rcases List.mem_append.mp hQ with h1 | h2
        · exact hSp_side Q h1
        · exact hIH_side Q h2
      · rw [List.pairwise_append]
        refine ⟨hSp_pw, hIH_pw, ?_⟩
        intro Q₁ hQ₁ Q₂ hQ₂
        obtain ⟨H₂, hH₂, hSub₂⟩ := hIH_sub Q₂ hQ₂
        exact (hPW.1 H₂ hH₂).mono (interior_mono (hSp_sub Q₁ hQ₁)) (interior_mono hSub₂)
      · ext x
        constructor
        · rintro ⟨H', hH', hx⟩
          rcases List.mem_cons.mp hH' with rfl | htl_mem
          · rw [hSp_cov] at hx
            rcases hx with ⟨Q, hQ, hxQ⟩
            exact ⟨Q, List.mem_append_left _ hQ, hxQ⟩
          · have hx_tl : x ∈ {y : R3 | ∃ H'' ∈ tl, y ∈ polyCellSet H''} := ⟨H', htl_mem, hx⟩
            rw [hIH_cov] at hx_tl
            rcases hx_tl with ⟨Q, hQ, hxQ⟩
            exact ⟨Q, List.mem_append_right _ hQ, hxQ⟩
        · rintro ⟨Q, hQ, hxQ⟩
          rcases List.mem_append.mp hQ with h1 | h2
          · exact ⟨H, List.mem_cons_self, hSp_sub Q h1 hxQ⟩
          · obtain ⟨H', hH', hSub'⟩ := hIH_sub Q h2
            exact ⟨H', List.mem_cons_of_mem _ hH', hSub' hxQ⟩

  let refineCellsByPlanes : List (R3 × ℝ) → List PolyCell3 → List PolyCell3 :=
    fun ps L => ps.foldl (fun acc p => acc.flatMap (splitCellByPlane p)) L

  have hRefineByPlanes : ∀ (ps : List (R3 × ℝ)) (L : List PolyCell3),
      (∀ H ∈ L, (interior (polyCellSet H)).Nonempty) →
      L.Pairwise (fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))) →
      let L' := refineCellsByPlanes ps L
      (∀ Q ∈ L', (interior (polyCellSet Q)).Nonempty) ∧
      (∀ Q ∈ L', ∃ H ∈ L, polyCellSet Q ⊆ polyCellSet H) ∧
      (∀ Q ∈ L', ∀ p ∈ ps,
        (∀ x ∈ polyCellSet Q, inner ℝ p.1 x ≤ p.2) ∨
        (∀ x ∈ polyCellSet Q, p.2 ≤ inner ℝ p.1 x)) ∧
      L'.Pairwise (fun Q₁ Q₂ => Disjoint (interior (polyCellSet Q₁)) (interior (polyCellSet Q₂))) ∧
      {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} = {x : R3 | ∃ Q ∈ L', x ∈ polyCellSet Q} := by
    intro ps
    induction ps with
    | nil =>
      intro L hNe hPW
      dsimp only [refineCellsByPlanes, List.foldl_nil]
      refine ⟨hNe, fun Q hQ => ⟨Q, hQ, Set.Subset.rfl⟩, ?_, hPW, rfl⟩
      intro _ _ _ hp; cases hp
    | cons p rest ih =>
      intro L hNe hPW
      obtain ⟨hNe₁, hSub₁, hSide₁, hPW₁, hCov₁⟩ := hFlatSplit p L hNe hPW
      obtain ⟨hNe₂, hSub₂, hSide₂, hPW₂, hCov₂⟩ :=
        ih (L.flatMap (splitCellByPlane p)) hNe₁ hPW₁
      dsimp only [refineCellsByPlanes, List.foldl_cons] at hNe₂ hSub₂ hSide₂ hPW₂ hCov₂ ⊢
      refine ⟨hNe₂, ?_, ?_, hPW₂, hCov₁.trans hCov₂⟩
      · intro Q hQ
        obtain ⟨Q₁, hQ₁, hSubQ₁⟩ := hSub₂ Q hQ
        obtain ⟨H, hH, hSubH⟩ := hSub₁ Q₁ hQ₁
        exact ⟨H, hH, Set.Subset.trans hSubQ₁ hSubH⟩
      · intro Q hQ r hr
        rcases List.mem_cons.mp hr with rfl | hrest
        · obtain ⟨Q₁, hQ₁, hSubQ₁⟩ := hSub₂ Q hQ
          rcases hSide₁ Q₁ hQ₁ with hLe | hGe
          · exact Or.inl fun x hx => hLe x (hSubQ₁ hx)
          · exact Or.inr fun x hx => hGe x (hSubQ₁ hx)
        · exact hSide₂ Q hQ r hrest

  have hPullPlaneIff : ∀ (B : R3 →ᵃ[ℝ] R3) (p : R3 × ℝ) (x : R3),
      inner ℝ (pullbackPlane3 B p).1 x ≤ (pullbackPlane3 B p).2 ↔
      inner ℝ p.1 (B x) ≤ p.2 := by
    intro B p x
    have hBx : B x = B.linear x + B 0 := by simpa using B.map_vadd 0 x
    dsimp only [pullbackPlane3]
    rw [LinearMap.adjoint_inner_left, hBx, inner_add_right]
    constructor <;> intro h <;> linarith

  have hRefineMapOn : ∀ (X : Set R3) (Φ : R3 → R3) (cells_X : List PolyCell3),
      IsPolyCellPartition X cells_X →
      (∀ H ∈ cells_X, ∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Φ B (polyCellSet H)) →
      Set.MapsTo Φ X (closedCube3 1) →
      Set.EqOn F' (fun x => F (Φ x)) X →
      ∃ cells_X' : List PolyCell3,
        IsPolyCellPartition X cells_X' ∧
        ∀ Q ∈ cells_X',
          (∃ A : R3 →ᵃ[ℝ] (Fin V.n → ℝ), Set.EqOn F' A (polyCellSet Q)) ∧
          (∃ t ∈ V.tets, F' '' (polyCellSet Q) ⊆ simplexCarrier V.n (tetFinset t)) := by
    intro X Φ cells_X hPart_X hAff_Φ hMaps_Φ hEq_F'
    let B_of : Fin cells_X.length → (R3 →ᵃ[ℝ] R3) := fun i =>
      Classical.choose (hAff_Φ (cells_X[i.val]'i.isLt) (List.getElem_mem _))
    have hEq_B : ∀ i : Fin cells_X.length,
        Set.EqOn Φ (B_of i) (polyCellSet (cells_X[i.val]'i.isLt)) := fun i =>
      Classical.choose_spec (hAff_Φ (cells_X[i.val]'i.isLt) (List.getElem_mem _))
    let ps_of : Fin cells_X.length → List (R3 × ℝ) := fun i =>
      cells_F.flatten.map (pullbackPlane3 (B_of i))
    let valid_of : Fin cells_X.length → List PolyCell3 := fun i =>
      refineCellsByPlanes (ps_of i) [cells_X[i.val]'i.isLt]
    have hValidProps : ∀ i : Fin cells_X.length,
        let H_i := cells_X[i.val]'i.isLt
        (∀ Q ∈ valid_of i, (interior (polyCellSet Q)).Nonempty) ∧
        (∀ Q ∈ valid_of i, polyCellSet Q ⊆ polyCellSet H_i) ∧
        (∀ Q ∈ valid_of i, ∀ q ∈ ps_of i,
          (∀ z ∈ polyCellSet Q, inner ℝ q.1 z ≤ q.2) ∨
          (∀ z ∈ polyCellSet Q, q.2 ≤ inner ℝ q.1 z)) ∧
        (valid_of i).Pairwise
          (fun Q₁ Q₂ => Disjoint (interior (polyCellSet Q₁)) (interior (polyCellSet Q₂))) ∧
        polyCellSet H_i = {x : R3 | ∃ Q ∈ valid_of i, x ∈ polyCellSet Q} := by
      intro i
      let H_i := cells_X[i.val]'i.isLt
      have hNe_single : ∀ H ∈ ([H_i] : List PolyCell3), (interior (polyCellSet H)).Nonempty := by
        intro H hH
        rcases List.mem_singleton.mp hH with rfl
        exact hPart_X.1 H_i (List.getElem_mem _)
      obtain ⟨h1, h2, h3, h4, h5⟩ :=
        hRefineByPlanes (ps_of i) [H_i] hNe_single (List.pairwise_singleton _ _)
      refine ⟨h1, ?_, h3, h4, ?_⟩
      · intro Q hQ
        obtain ⟨H, hH, hSub⟩ := h2 Q hQ
        rcases List.mem_singleton.mp hH with rfl
        exact hSub
      · ext x
        have hiff : x ∈ {y : R3 | ∃ H ∈ ([H_i] : List PolyCell3), y ∈ polyCellSet H} ↔
            x ∈ polyCellSet H_i := by simp
        rw [← hiff, h5]
    have hSubX_i : ∀ i : Fin cells_X.length, polyCellSet (cells_X[i.val]'i.isLt) ⊆ X := by
      intro i x hx
      rw [hPart_X.2.2]
      exact ⟨cells_X[i.val]'i.isLt, List.getElem_mem _, hx⟩
    have hQ_target : ∀ (i : Fin cells_X.length), ∀ Q ∈ valid_of i,
        (∃ A : R3 →ᵃ[ℝ] (Fin V.n → ℝ), Set.EqOn F' A (polyCellSet Q)) ∧
        (∃ t ∈ V.tets, F' '' (polyCellSet Q) ⊆ simplexCarrier V.n (tetFinset t)) := by
      intro i Q hQ
      obtain ⟨hNe_i, hSub_i, hSide_i, _, _⟩ := hValidProps i
      obtain ⟨x₀, hx₀_int⟩ := hNe_i Q hQ
      have hx₀_Q : x₀ ∈ polyCellSet Q := interior_subset hx₀_int
      have hx₀_Hi : x₀ ∈ polyCellSet (cells_X[i.val]'i.isLt) := hSub_i Q hQ hx₀_Q
      have hx₀_X : x₀ ∈ X := hSubX_i i hx₀_Hi
      have hBx₀_cube : B_of i x₀ ∈ closedCube3 1 := by
        rw [← hEq_B i hx₀_Hi]
        exact hMaps_Φ hx₀_X
      rw [hPart_F.2.2] at hBx₀_cube
      obtain ⟨K₀, hK₀_mem, hBx₀_K₀⟩ := hBx₀_cube
      have hImgInK₀ : ∀ x ∈ polyCellSet Q, B_of i x ∈ polyCellSet K₀ := by
        intro x hxQ p hp
        let q : R3 × ℝ := pullbackPlane3 (B_of i) p
        have hp_flat : p ∈ cells_F.flatten := List.mem_flatten.mpr ⟨K₀, hK₀_mem, hp⟩
        have hq_mem : q ∈ ps_of i := List.mem_map_of_mem hp_flat
        have hq_x₀ : inner ℝ q.1 x₀ ≤ q.2 :=
          (hPullPlaneIff (B_of i) p x₀).mpr (hBx₀_K₀ p hp)
        have hq_x : inner ℝ q.1 x ≤ q.2 := by
          rcases hSide_i Q hQ q hq_mem with hLe | hGe
          · exact hLe x hxQ
          · by_cases hq0 : q.1 = 0
            · rw [hq0, inner_zero_left] at hq_x₀ ⊢
              exact hq_x₀
            · exfalso
              have hgt : q.2 < inner ℝ q.1 x₀ :=
                hIntStrictGt (polyCellSet Q) x₀ q.1 q.2 hx₀_int hq0 hGe
              linarith
        exact (hPullPlaneIff (B_of i) p x).mp hq_x
      obtain ⟨⟨A_F, hEq_AF⟩, ⟨t, ht_mem, hSub_tet⟩⟩ := hAff_F K₀ hK₀_mem
      have hEqOn_FB : ∀ x ∈ polyCellSet Q, F' x = F (B_of i x) := by
        intro x hxQ
        have hxHi : x ∈ polyCellSet (cells_X[i.val]'i.isLt) := hSub_i Q hQ hxQ
        have hxX : x ∈ X := hSubX_i i hxHi
        exact (hEq_F' hxX).trans (congrArg F (hEq_B i hxHi))
      refine ⟨⟨A_F.comp (B_of i), ?_⟩, ⟨t, ht_mem, ?_⟩⟩
      · intro x hxQ
        rw [hEqOn_FB x hxQ, hEq_AF (hImgInK₀ x hxQ)]
        rfl
      · rintro w ⟨x, hxQ, rfl⟩
        rw [hEqOn_FB x hxQ]
        exact hSub_tet (Set.mem_image_of_mem _ (hImgInK₀ x hxQ))
    let cells_X' : List PolyCell3 := (List.finRange cells_X.length).flatMap valid_of
    have hPW_flat : ∀ L : List (Fin cells_X.length),
        L.Pairwise (· ≠ ·) →
        (L.flatMap valid_of).Pairwise
          (fun Q₁ Q₂ => Disjoint (interior (polyCellSet Q₁)) (interior (polyCellSet Q₂))) := by
      intro L
      induction L with
      | nil =>
        intro _
        exact List.Pairwise.nil
      | cons i tl ih =>
        intro hPW_L
        rw [List.pairwise_cons] at hPW_L
        rw [List.flatMap_cons, List.pairwise_append]
        refine ⟨(hValidProps i).2.2.2.1, ih hPW_L.2, ?_⟩
        intro Q₁ hQ₁ Q₂ hQ₂
        rcases List.mem_flatMap.mp hQ₂ with ⟨j, hj_tl, hQ₂_j⟩
        have hij : i ≠ j := hPW_L.1 j hj_tl
        have hSub₁ := (hValidProps i).2.1 Q₁ hQ₁
        have hSub₂ := (hValidProps j).2.1 Q₂ hQ₂_j
        exact (hPart_X.2.1 i j hij).mono (interior_mono hSub₁) (interior_mono hSub₂)
    have hPW_cells_X' : cells_X'.Pairwise
        (fun Q₁ Q₂ => Disjoint (interior (polyCellSet Q₁)) (interior (polyCellSet Q₂))) :=
      hPW_flat (List.finRange cells_X.length)
        (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange cells_X.length))
    refine ⟨cells_X', ⟨?_, ?_, ?_⟩, ?_⟩
    · intro Q hQ
      rcases List.mem_flatMap.mp hQ with ⟨i, _, hQi⟩
      exact (hValidProps i).1 Q hQi
    · intro a b hab
      have hGet := List.pairwise_iff_getElem.mp hPW_cells_X'
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · exact hGet a.val b.val a.isLt b.isLt hlt
      · exact (hGet b.val a.val b.isLt a.isLt hgt).symm
    · ext x
      rw [hPart_X.2.2]
      constructor
      · rintro ⟨H, hH, hxH⟩
        rcases List.mem_iff_getElem.mp hH with ⟨k, hk, rfl⟩
        let i : Fin cells_X.length := ⟨k, hk⟩
        have hx_i : x ∈ polyCellSet (cells_X[i.val]'i.isLt) := hxH
        rw [(hValidProps i).2.2.2.2] at hx_i
        rcases hx_i with ⟨Q, hQi, hxQ⟩
        exact ⟨Q, List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hQi⟩, hxQ⟩
      · rintro ⟨Q, hQ, hxQ⟩
        rcases List.mem_flatMap.mp hQ with ⟨i, _, hQi⟩
        exact ⟨cells_X[i.val]'i.isLt, List.getElem_mem _, (hValidProps i).2.1 Q hQi hxQ⟩
    · intro Q hQ
      rcases List.mem_flatMap.mp hQ with ⟨i, _, hQi⟩
      exact hQ_target i Q hQi

  have hAppendPart : ∀ {X₁ X₂ : Set R3} {L₁ L₂ : List PolyCell3},
      IsPolyCellPartition X₁ L₁ →
      IsPolyCellPartition X₂ L₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPolyCellPartition (X₁ ∪ X₂) (L₁ ++ L₂) := by
    intro X₁ X₂ L₁ L₂ hP₁ hP₂ hDisj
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
        exact hDisj.mono (interior_mono (hSub₁ _ (List.getElem_mem _)))
          (interior_mono (hSub₂ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
        exact hDisj.symm.mono (interior_mono (hSub₂ _ (List.getElem_mem _)))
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
      rw [Set.mem_union, hP₁.2.2, hP₂.2.2]
      constructor
      · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
        · exact ⟨H, List.mem_append_left _ hH, hx⟩
        · exact ⟨H, List.mem_append_right _ hH, hx⟩
      · rintro ⟨H, hH, hx⟩
        rcases List.mem_append.mp hH with h1 | h2
        · exact Or.inl ⟨H, h1, hx⟩
        · exact Or.inr ⟨H, h2, hx⟩

  obtain ⟨_hCont_cap, cells_cap, hPart_cap, hAff_cap⟩ := hPA_cap
  obtain ⟨cells_hole', hPart_hole', hProps_hole'⟩ :=
    hRefineMapOn D_hole Ψ_cap cells_cap hPart_cap hAff_cap hMaps_cap hEq_hole
  obtain ⟨cells_keep', hPart_keep', hProps_keep'⟩ :=
    hRefineMapOn W_keep (scaleZ3 ε) cells_keep hPart_keep
      (fun _ _ => ⟨scaleZ3Lin.toAffineMap, fun _ _ => rfl⟩) hScale_maps hEq_keep
  refine ⟨cells_hole' ++ cells_keep', ?_, ?_⟩
  · rw [← hUnion]
    exact hAppendPart hPart_hole' hPart_keep' hDisjInt
  · intro H hH
    rcases List.mem_append.mp hH with h1 | h2
    · exact hProps_hole' H h1
    · exact hProps_keep' H h2


theorem sq_perim_coord_and_bdry_chain_calculus (hWind : WindingEngineSpec) :
    (∀ s : ℝ,
      sqPerimParam 1 s ∈ closedSquare2 1 ∧
      max (|(sqPerimParam 1 s).1|) (|(sqPerimParam 1 s).2|) = 1) ∧
    (∀ s : ℝ, ∀ k : ℤ, sqPerimParam 1 (s + 8 * (k : ℝ)) = sqPerimParam 1 s) ∧
    (∀ u₀ : ℝ, Set.InjOn (sqPerimParam 1) (Set.Ico u₀ (u₀ + 8))) ∧
    (∀ u₀ : ℝ, ∀ p : ℝ × ℝ, max (|p.1|) (|p.2|) = 1 →
      ∃ s ∈ Set.Ico u₀ (u₀ + 8), sqPerimParam 1 s = p) ∧
    (∀ u₀ u₁ : ℝ, 0 ≤ u₀ → u₀ < u₁ → u₁ < u₀ + 8 → u₁ < 16 →
      4 ≤ (bdryChain2D u₀ u₁).length ∧
      IsSimpleChain2D (bdryChain2D u₀ u₁) ∧
      (∀ h0 : 0 < (bdryChain2D u₀ u₁).length,
        (bdryChain2D u₀ u₁)[0]'h0 = sqPerimParam 1 u₀ ∧
        (bdryChain2D u₀ u₁)[(bdryChain2D u₀ u₁).length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) =
          sqPerimParam 1 u₁) ∧
      polyArcSet2D (bdryChain2D u₀ u₁) = sqPerimParam 1 '' Set.Icc u₀ u₁) ∧
    (∀ u₀ u₁ u₂ : ℝ, 0 ≤ u₀ → u₀ < u₁ → u₁ < u₂ → u₂ < 16 →
      ∀ x : ℝ × ℝ,
        chainCrossInt (bdryChain2D u₀ u₁) x + chainCrossInt (bdryChain2D u₁ u₂) x =
          chainCrossInt (bdryChain2D u₀ u₂) x) ∧
    (∀ u₀ u₁ : ℝ, 0 ≤ u₀ → u₀ < 8 → u₀ < u₁ → u₁ < u₀ + 8 →
      ∀ x : ℝ × ℝ,
        chainCrossInt (bdryChain2D u₀ u₁) x + chainCrossInt (bdryChain2D u₁ (u₀ + 8)) x =
          wRay (squareLoop2D 1) x) :=
by
  let mod8 : ℝ → ℝ := fun s => s - 8 * (Int.floor (s / 8) : ℝ)
  let sqWave : ℝ → ℝ × ℝ := fun u =>
    if u < 2 then (1, -1 + u)
    else if u < 4 then (3 - u, 1)
    else if u < 6 then (-1, 5 - u)
    else (-7 + u, -1)
  have hParam_eq : ∀ s : ℝ, sqPerimParam 1 s = sqWave (mod8 s) := by
    intro s
    have h10 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    simp only [sqPerimParam, h10, ↓reduceIte, mul_one]
    rfl
  have hMod8_bounds : ∀ s : ℝ, 0 ≤ mod8 s ∧ mod8 s < 8 := by
    intro s
    have h1 : (Int.floor (s / 8) : ℝ) ≤ s / 8 := Int.floor_le (s / 8)
    have h2 : s / 8 < (Int.floor (s / 8) : ℝ) + 1 := Int.lt_floor_add_one (s / 8)
    dsimp only [mod8]
    constructor <;> linarith only [h1, h2]
  have hMod8_of_Ico : ∀ {s : ℝ}, 0 ≤ s → s < 8 → mod8 s = s := by
    intro s hs0 hs8
    have hf : Int.floor (s / 8) = 0 := by
      rw [Int.floor_eq_iff]
      norm_num
      exact ⟨by linarith only [hs0], by linarith only [hs8]⟩
    dsimp only [mod8]
    rw [hf]
    norm_num
  have hParam_of_Ico : ∀ {s : ℝ}, 0 ≤ s → s < 8 → sqPerimParam 1 s = sqWave s := by
    intro s hs0 hs8
    rw [hParam_eq s, hMod8_of_Ico hs0 hs8]

  have hWave_bdry : ∀ u : ℝ, 0 ≤ u → u < 8 →
      sqWave u ∈ closedSquare2 1 ∧ max (|(sqWave u).1|) (|(sqWave u).2|) = 1 := by
    intro u hu0 hu8
    dsimp only [sqWave, closedSquare2]
    split_ifs with h2 h4 h6
    · have habs : |-1 + u| ≤ 1 := abs_le.mpr ⟨by linarith only [hu0], by linarith only [h2]⟩
      refine ⟨⟨by norm_num, habs⟩, ?_⟩
      rw [abs_one]
      exact max_eq_left habs
    · have habs : |3 - u| ≤ 1 := abs_le.mpr ⟨by linarith only [h4], by linarith only [h2]⟩
      refine ⟨⟨habs, by norm_num⟩, ?_⟩
      rw [abs_one]
      exact max_eq_right habs
    · have habs : |5 - u| ≤ 1 := abs_le.mpr ⟨by linarith only [h6], by linarith only [h4]⟩
      refine ⟨⟨by norm_num, habs⟩, ?_⟩
      rw [show |(-1 : ℝ)| = 1 by norm_num]
      exact max_eq_left habs
    · have habs : |-7 + u| ≤ 1 := abs_le.mpr ⟨by linarith only [h6], by linarith only [hu8]⟩
      refine ⟨⟨habs, by norm_num⟩, ?_⟩
      rw [show |(-1 : ℝ)| = 1 by norm_num]
      exact max_eq_right habs

  have hBdry : ∀ s : ℝ,
      sqPerimParam 1 s ∈ closedSquare2 1 ∧
      max (|(sqPerimParam 1 s).1|) (|(sqPerimParam 1 s).2|) = 1 := by
    intro s
    rw [hParam_eq s]
    exact hWave_bdry (mod8 s) (hMod8_bounds s).1 (hMod8_bounds s).2

  have hPer : ∀ s : ℝ, ∀ k : ℤ, sqPerimParam 1 (s + 8 * (k : ℝ)) = sqPerimParam 1 s := by
    intro s k
    rw [hParam_eq, hParam_eq]
    congr 1
    dsimp only [mod8]
    have hdiv : (s + 8 * (k : ℝ)) / 8 = s / 8 + (k : ℝ) := by ring
    rw [hdiv, Int.floor_add_intCast, Int.cast_add]
    ring

  have hP0 : sqPerimParam 1 0 = (1, -1) := by
    rw [hParam_of_Ico (by norm_num) (by norm_num)]; dsimp only [sqWave]; norm_num
  have hP2 : sqPerimParam 1 2 = (1, 1) := by
    rw [hParam_of_Ico (by norm_num) (by norm_num)]; dsimp only [sqWave]; norm_num
  have hP4 : sqPerimParam 1 4 = (-1, 1) := by
    rw [hParam_of_Ico (by norm_num) (by norm_num)]; dsimp only [sqWave]; norm_num
  have hP6 : sqPerimParam 1 6 = (-1, -1) := by
    rw [hParam_of_Ico (by norm_num) (by norm_num)]; dsimp only [sqWave]; norm_num
  have hP8 : sqPerimParam 1 8 = (1, -1) := by
    have h := hPer 0 1
    norm_num at h
    rw [h, hP0]

  let inv0 : ℝ × ℝ → ℝ := fun p =>
    if p.1 = 1 ∧ p.2 < 1 then 1 + p.2
    else if p.2 = 1 ∧ -1 < p.1 then 3 - p.1
    else if p.1 = -1 ∧ -1 < p.2 then 5 - p.2
    else 7 + p.1

  have hLeftInv : ∀ u : ℝ, 0 ≤ u → u < 8 → inv0 (sqWave u) = u := by
    intro u hu0 hu8
    by_cases hu2 : u < 2
    · have c1 : -1 + u < 1 := by linarith only [hu2]
      simp only [sqWave, inv0, hu2, c1, and_self, ↓reduceIte]
      ring
    · by_cases hu4 : u < 4
      · have nc1 : ¬ (3 - u = 1 ∧ (1 : ℝ) < 1) := by norm_num
        have c2 : -1 < 3 - u := by linarith only [hu4]
        simp only [sqWave, inv0, hu2, hu4, nc1, c2, and_self, ↓reduceIte]
        ring
      · by_cases hu6 : u < 6
        · have nc1 : ¬ ((-1 : ℝ) = 1 ∧ 5 - u < 1) := by norm_num
          have nc2 : ¬ (5 - u = 1 ∧ -1 < (-1 : ℝ)) := by norm_num
          have c3 : -1 < 5 - u := by linarith only [hu6]
          simp only [sqWave, inv0, hu2, hu4, hu6, nc1, nc2, c3, and_self, ↓reduceIte]
          ring
        · have nc1 : ¬ (-7 + u = 1 ∧ (-1 : ℝ) < 1) := fun h => by linarith only [hu8, h.1]
          have nc2 : ¬ ((-1 : ℝ) = 1 ∧ -1 < -7 + u) := by norm_num
          have nc3 : ¬ (-7 + u = -1 ∧ -1 < (-1 : ℝ)) := by norm_num
          simp only [sqWave, inv0, hu2, hu4, hu6, nc1, nc2, nc3, ↓reduceIte]
          ring

  have hRightInv : ∀ p : ℝ × ℝ, max (|p.1|) (|p.2|) = 1 →
      (0 ≤ inv0 p ∧ inv0 p < 8) ∧ sqWave (inv0 p) = p := by
    intro p hp
    have hp1_abs : |p.1| ≤ 1 := le_trans (le_max_left _ _) (le_of_eq hp)
    have hp2_abs : |p.2| ≤ 1 := le_trans (le_max_right _ _) (le_of_eq hp)
    rcases abs_le.mp hp1_abs with ⟨hp1_lo, hp1_hi⟩
    rcases abs_le.mp hp2_abs with ⟨hp2_lo, hp2_hi⟩
    have hor_abs : |p.1| = 1 ∨ |p.2| = 1 := by
      rcases max_choice (|p.1|) (|p.2|) with h | h <;> rw [h] at hp
      · exact Or.inl hp
      · exact Or.inr hp
    by_cases hA : p.1 = 1 ∧ p.2 < 1
    · have hinv : inv0 p = 1 + p.2 := by dsimp only [inv0]; split_ifs; all_goals tauto
      rw [hinv]
      refine ⟨⟨by linarith only [hp2_lo], by linarith only [hp2_hi]⟩, ?_⟩
      have hu2 : 1 + p.2 < 2 := by linarith only [hA.2]
      simp only [sqWave, hu2, ↓reduceIte]
      ext <;> dsimp <;> linarith only [hA.1]
    · by_cases hB : p.2 = 1 ∧ -1 < p.1
      · have hinv : inv0 p = 3 - p.1 := by dsimp only [inv0]; split_ifs; all_goals tauto
        rw [hinv]
        refine ⟨⟨by linarith only [hp1_hi], by linarith only [hp1_lo]⟩, ?_⟩
        have hnu2 : ¬ (3 - p.1 < 2) := by linarith only [hp1_hi]
        have hu4 : 3 - p.1 < 4 := by linarith only [hB.2]
        simp only [sqWave, hnu2, hu4, ↓reduceIte]
        ext <;> dsimp <;> linarith only [hB.1]
      · by_cases hC : p.1 = -1 ∧ -1 < p.2
        · have hinv : inv0 p = 5 - p.2 := by dsimp only [inv0]; split_ifs; all_goals tauto
          rw [hinv]
          refine ⟨⟨by linarith only [hp2_hi], by linarith only [hp2_lo]⟩, ?_⟩
          have hnu2 : ¬ (5 - p.2 < 2) := by linarith only [hp2_hi]
          have hnu4 : ¬ (5 - p.2 < 4) := by linarith only [hp2_hi]
          have hu6 : 5 - p.2 < 6 := by linarith only [hC.2]
          simp only [sqWave, hnu2, hnu4, hu6, ↓reduceIte]
          ext <;> dsimp <;> linarith only [hC.1]
        · have hinv : inv0 p = 7 + p.1 := by dsimp only [inv0]; split_ifs; all_goals tauto
          have hp1_ne1 : p.1 ≠ 1 := by
            intro h1
            have hp2_eq1 : p.2 = 1 := by
              by_contra hne
              exact hA ⟨h1, lt_of_le_of_ne hp2_hi hne⟩
            exact hB ⟨hp2_eq1, by linarith only [h1]⟩
          have hp2_ne1 : p.2 ≠ 1 := by
            intro h2
            have hp1_eqm1 : p.1 = -1 := by
              by_contra hne
              exact hB ⟨h2, lt_of_le_of_ne hp1_lo (Ne.symm hne)⟩
            exact hC ⟨hp1_eqm1, by linarith only [h2]⟩
          have hp2_eqm1 : p.2 = -1 := by
            rcases hor_abs with ha1 | ha2
            · rcases eq_or_eq_neg_of_abs_eq ha1 with h1 | hm1
              · exact absurd h1 hp1_ne1
              · by_contra hne
                exact hC ⟨hm1, lt_of_le_of_ne hp2_lo (Ne.symm hne)⟩
            · rcases eq_or_eq_neg_of_abs_eq ha2 with h2 | hm2
              · exact absurd h2 hp2_ne1
              · exact hm2
          have hp1_lt1 : p.1 < 1 := lt_of_le_of_ne hp1_hi hp1_ne1
          rw [hinv]
          refine ⟨⟨by linarith only [hp1_lo], by linarith only [hp1_lt1]⟩, ?_⟩
          have hnu2 : ¬ (7 + p.1 < 2) := by linarith only [hp1_lo]
          have hnu4 : ¬ (7 + p.1 < 4) := by linarith only [hp1_lo]
          have hnu6 : ¬ (7 + p.1 < 6) := by linarith only [hp1_lo]
          simp only [sqWave, hnu2, hnu4, hnu6, ↓reduceIte]
          ext <;> dsimp <;> linarith only [hp2_eqm1]

  have hInj : ∀ u₀ : ℝ, Set.InjOn (sqPerimParam 1) (Set.Ico u₀ (u₀ + 8)) := by
    intro u₀ s₁ hs₁ s₂ hs₂ hEq
    rw [hParam_eq s₁, hParam_eq s₂] at hEq
    have hm : mod8 s₁ = mod8 s₂ := by
      rw [← hLeftInv (mod8 s₁) (hMod8_bounds s₁).1 (hMod8_bounds s₁).2,
          ← hLeftInv (mod8 s₂) (hMod8_bounds s₂).1 (hMod8_bounds s₂).2, hEq]
    let k₁ : ℤ := Int.floor (s₁ / 8)
    let k₂ : ℤ := Int.floor (s₂ / 8)
    change s₁ - 8 * (k₁ : ℝ) = s₂ - 8 * (k₂ : ℝ) at hm
    have hdiff : 8 * ((k₁ - k₂ : ℤ) : ℝ) = s₁ - s₂ := by
      push_cast
      linarith only [hm]
    rcases hs₁ with ⟨hs₁_lo, hs₁_hi⟩
    rcases hs₂ with ⟨hs₂_lo, hs₂_hi⟩
    have hlt_lo : (-1 : ℝ) < ((k₁ - k₂ : ℤ) : ℝ) := by linarith only [hdiff, hs₁_lo, hs₂_hi]
    have hlt_hi : ((k₁ - k₂ : ℤ) : ℝ) < (1 : ℝ) := by linarith only [hdiff, hs₁_hi, hs₂_lo]
    have hk_lo : (-1 : ℤ) < k₁ - k₂ := by exact_mod_cast hlt_lo
    have hk_hi : k₁ - k₂ < (1 : ℤ) := by exact_mod_cast hlt_hi
    have hk_eq : k₁ = k₂ := by omega
    have hk_eq_r : (k₁ : ℝ) = (k₂ : ℝ) := by rw [hk_eq]
    linarith only [hm, hk_eq_r]

  have hSurj : ∀ u₀ : ℝ, ∀ p : ℝ × ℝ, max (|p.1|) (|p.2|) = 1 →
      ∃ s ∈ Set.Ico u₀ (u₀ + 8), sqPerimParam 1 s = p := by
    intro u₀ p hp
    obtain ⟨⟨hr0, hr8⟩, hrWave⟩ := hRightInv p hp
    let r₀ : ℝ := inv0 p
    let k : ℤ := Int.floor ((r₀ - u₀) / 8)
    let s : ℝ := r₀ + 8 * ((-k : ℤ) : ℝ)
    have hk_le : 8 * (k : ℝ) ≤ r₀ - u₀ := by
      have h := Int.floor_le ((r₀ - u₀) / 8)
      dsimp only [k]; linarith only [h]
    have hk_lt : r₀ - u₀ < 8 * (k : ℝ) + 8 := by
      have h := Int.lt_floor_add_one ((r₀ - u₀) / 8)
      dsimp only [k]; linarith only [h]
    have hs_val : s = r₀ - 8 * (k : ℝ) := by
      dsimp only [s]; push_cast; ring
    refine ⟨s, ?_, ?_⟩
    · rw [hs_val]
      exact ⟨by linarith only [hk_le], by linarith only [hk_lt]⟩
    · dsimp only [s]
      rw [hPer r₀ (-k), hParam_of_Ico hr0 hr8]
      exact hrWave

  have hSideAff0 : ∀ (k : ℤ) (t : ℝ), 0 ≤ t → t ≤ 2 →
      sqPerimParam 1 (2 * (k : ℝ) + t) =
        (1 - t / 2) • sqPerimParam 1 (2 * (k : ℝ)) +
          (t / 2) • sqPerimParam 1 (2 * (k : ℝ) + 2) := by
    intro k t ht0 ht2
    obtain ⟨q, r, hkr_eq, hkr⟩ :
        ∃ q r : ℤ, k = 4 * q + r ∧ (r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) :=
      ⟨k / 4, k % 4, by omega, by omega⟩
    have hsh1 : sqPerimParam 1 (2 * (k : ℝ) + t) = sqPerimParam 1 (2 * (r : ℝ) + t) := by
      rw [show 2 * (k : ℝ) + t = (2 * (r : ℝ) + t) + 8 * (q : ℝ) by rw [hkr_eq]; push_cast; ring]
      exact hPer _ q
    have hsh0 : sqPerimParam 1 (2 * (k : ℝ)) = sqPerimParam 1 (2 * (r : ℝ)) := by
      rw [show (2 * (k : ℝ)) = 2 * (r : ℝ) + 8 * (q : ℝ) by rw [hkr_eq]; push_cast; ring]
      exact hPer _ q
    have hsh2 : sqPerimParam 1 (2 * (k : ℝ) + 2) = sqPerimParam 1 (2 * (r : ℝ) + 2) := by
      rw [show 2 * (k : ℝ) + 2 = (2 * (r : ℝ) + 2) + 8 * (q : ℝ) by rw [hkr_eq]; push_cast; ring]
      exact hPer _ q
    rw [hsh1, hsh0, hsh2]
    rcases lt_or_eq_of_le ht2 with hlt | rfl
    · rcases hkr with rfl | rfl | rfl | rfl
      · rw [show (2 * ((0 : ℤ) : ℝ)) = 0 by norm_num, zero_add, zero_add, hP0, hP2,
            hParam_of_Ico ht0 (by linarith only [hlt])]
        simp only [sqWave, hlt, ↓reduceIte]
        ext <;> (dsimp; ring)
      · rw [show (2 * ((1 : ℤ) : ℝ)) = 2 by norm_num,
            show (2 : ℝ) + 2 = 4 by norm_num, hP2, hP4,
            hParam_of_Ico (by linarith only [ht0]) (by linarith only [hlt])]
        have hn2 : ¬ (2 + t < 2) := by linarith only [ht0]
        have hy4 : 2 + t < 4 := by linarith only [hlt]
        simp only [sqWave, hn2, hy4, ↓reduceIte]
        ext <;> (dsimp; ring)
      · rw [show (2 * ((2 : ℤ) : ℝ)) = 4 by norm_num,
            show (4 : ℝ) + 2 = 6 by norm_num, hP4, hP6,
            hParam_of_Ico (by linarith only [ht0]) (by linarith only [hlt])]
        have hn2 : ¬ (4 + t < 2) := by linarith only [ht0]
        have hn4 : ¬ (4 + t < 4) := by linarith only [ht0]
        have hy6 : 4 + t < 6 := by linarith only [hlt]
        simp only [sqWave, hn2, hn4, hy6, ↓reduceIte]
        ext <;> (dsimp; ring)
      · rw [show (2 * ((3 : ℤ) : ℝ)) = 6 by norm_num,
            show (6 : ℝ) + 2 = 8 by norm_num, hP6, hP8,
            hParam_of_Ico (by linarith only [ht0]) (by linarith only [hlt])]
        have hn2 : ¬ (6 + t < 2) := by linarith only [ht0]
        have hn4 : ¬ (6 + t < 4) := by linarith only [ht0]
        have hn6 : ¬ (6 + t < 6) := by linarith only [ht0]
        simp only [sqWave, hn2, hn4, hn6, ↓reduceIte]
        ext <;> (dsimp; ring)
    · ext <;> (dsimp; ring)

  have hAff : ∀ (k : ℤ) (a b : ℝ),
      2 * (k : ℝ) ≤ a → a ≤ b → b ≤ 2 * (k : ℝ) + 2 →
      sqPerimParam 1 '' Set.Icc a b = segment ℝ (sqPerimParam 1 a) (sqPerimParam 1 b) := by
    intro k a b hka hab hbk
    have hLerp : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
        sqPerimParam 1 ((1 - θ) * a + θ * b) =
          (1 - θ) • sqPerimParam 1 a + θ • sqPerimParam 1 b := by
      intro θ hθ0 hθ1
      let ta : ℝ := a - 2 * (k : ℝ)
      let tb : ℝ := b - 2 * (k : ℝ)
      let tθ : ℝ := (1 - θ) * ta + θ * tb
      have hta0 : 0 ≤ ta := by dsimp only [ta]; linarith only [hka]
      have hta2 : ta ≤ 2 := by dsimp only [ta]; linarith only [hab, hbk]
      have htb0 : 0 ≤ tb := by dsimp only [tb]; linarith only [hka, hab]
      have htb2 : tb ≤ 2 := by dsimp only [tb]; linarith only [hbk]
      have htθ0 : 0 ≤ tθ := by dsimp only [tθ]; nlinarith only [hθ0, hθ1, hta0, htb0]
      have htθ2 : tθ ≤ 2 := by dsimp only [tθ]; nlinarith only [hθ0, hθ1, hta2, htb2]
      have heqθ : (1 - θ) * a + θ * b = 2 * (k : ℝ) + tθ := by dsimp only [tθ, ta, tb]; ring
      have heqa : a = 2 * (k : ℝ) + ta := by dsimp only [ta]; ring
      have heqb : b = 2 * (k : ℝ) + tb := by dsimp only [tb]; ring
      rw [heqθ, hSideAff0 k tθ htθ0 htθ2]
      conv_rhs => rw [heqa, heqb, hSideAff0 k ta hta0 hta2, hSideAff0 k tb htb0 htb2]
      ext <;> (dsimp [tθ]; ring)
    rw [segment_eq_image ℝ]
    ext p
    constructor
    · rintro ⟨s, ⟨hsa, hsb⟩, rfl⟩
      rcases eq_or_lt_of_le hab with rfl | hlt
      · have hs : s = a := le_antisymm hsb hsa
        subst hs
        refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
        simp
      · have hba : 0 < b - a := sub_pos.mpr hlt
        let θ : ℝ := (s - a) / (b - a)
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith only [hsa]) (le_of_lt hba)
        have hθ1 : θ ≤ 1 := (div_le_one hba).mpr (by linarith only [hsb])
        have hs_eq : (1 - θ) * a + θ * b = s := by
          dsimp only [θ]
          field_simp [ne_of_gt hba]
          ring
        refine ⟨θ, ⟨hθ0, hθ1⟩, ?_⟩
        dsimp only
        rw [← hLerp θ hθ0 hθ1, hs_eq]
    · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      exact ⟨(1 - θ) * a + θ * b,
        ⟨by nlinarith only [hab, hθ0, hθ1], by nlinarith only [hab, hθ0, hθ1]⟩,
        hLerp θ hθ0 hθ1⟩

  let E_all : List ℝ := [2, 4, 6, 8, 10, 12, 14]
  let evensIn : ℝ → ℝ → List ℝ := fun a b =>
    E_all.filter (fun e => @decide (a < e ∧ e < b) (Classical.propDecidable _))

  have hMem_evensIn : ∀ {a b e : ℝ}, e ∈ evensIn a b ↔ e ∈ E_all ∧ a < e ∧ e < b := by
    intro a b e
    simp only [evensIn, List.mem_filter, decide_eq_true_eq]

  have hPairwise_E : List.Pairwise (· < ·) E_all := by
    dsimp [E_all]; simp; norm_num

  have hPairwise_evensIn : ∀ a b : ℝ, List.Pairwise (· < ·) (evensIn a b) :=
    fun a b => hPairwise_E.filter _

  have hEven_in_E : ∀ m : ℤ, 0 < m → m < 8 → (2 * (m : ℝ)) ∈ E_all := by
    intro m hm0 hm8
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
    rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      { dsimp [E_all]; norm_num }

  have hEvenFree_side : ∀ {a b : ℝ},
      0 ≤ a → a ≤ b → b ≤ 16 →
      (∀ e ∈ E_all, ¬ (a < e ∧ e < b)) →
      2 * (Int.floor (a / 2) : ℝ) ≤ a ∧ b ≤ 2 * (Int.floor (a / 2) : ℝ) + 2 := by
    intro a b ha0 hab hb16 hNoE
    let k₀ : ℤ := Int.floor (a / 2)
    have hk_le : 2 * (k₀ : ℝ) ≤ a := by
      have h := Int.floor_le (a / 2)
      dsimp only [k₀]; linarith only [h]
    have hk_lt : a < 2 * (k₀ : ℝ) + 2 := by
      have h := Int.lt_floor_add_one (a / 2)
      dsimp only [k₀]; linarith only [h]
    refine ⟨hk_le, ?_⟩
    by_contra hgt
    have hgt' : 2 * (k₀ : ℝ) + 2 < b := lt_of_not_ge hgt
    let m : ℤ := k₀ + 1
    have hm_val : 2 * (m : ℝ) = 2 * (k₀ : ℝ) + 2 := by dsimp only [m]; push_cast; ring
    have hm_gt0 : (0 : ℝ) < (m : ℝ) := by linarith only [ha0, hk_lt, hm_val]
    have hm_lt8 : (m : ℝ) < (8 : ℝ) := by linarith only [hb16, hgt', hm_val]
    have hm0 : 0 < m := by exact_mod_cast hm_gt0
    have hm8 : m < 8 := by exact_mod_cast hm_lt8
    exact hNoE (2 * (m : ℝ)) (hEven_in_E m hm0 hm8)
      ⟨by linarith only [hk_lt, hm_val], by linarith only [hgt', hm_val]⟩

  have hTeleIcc : ∀ (L : List ℝ), 2 ≤ L.length → List.Pairwise (· < ·) L →
      ∀ (h0 : 0 < L.length),
        (⋃ i : Fin (L.length - 1),
          Set.Icc (L[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
                  (L[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))) =
        Set.Icc (L[0]'h0) (L[L.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one)) := by
    intro L hlen2 hpw h0
    have hMono : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length),
        i ≤ j → L[i]'hi ≤ L[j]'hj := by
      intro i j hi hj hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (List.pairwise_iff_getElem.mp hpw i j hi hj hlt)
    ext s
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hs_lo, hs_hi⟩
      exact ⟨le_trans (hMono h0 _ (Nat.zero_le _)) hs_lo,
             le_trans hs_hi (hMono _ _ (by omega))⟩
    · revert hlen2 hpw h0 hMono
      induction L with
      | nil => intro hlen2; simp at hlen2
      | cons a tail ih =>
        cases tail with
        | nil => intro hlen2; simp at hlen2
        | cons b rest =>
          cases rest with
          | nil =>
            intro _ _ _ _ hs
            refine ⟨⟨0, by simp⟩, ?_⟩
            simpa using hs
          | cons c rest2 =>
            intro _ hpw _ _ hs
            rcases hs with ⟨hsa, hs_last⟩
            by_cases hsb : s ≤ b
            · refine ⟨⟨0, by simp⟩, ?_⟩
              exact ⟨hsa, hsb⟩
            · have hbs : b ≤ s := le_of_not_ge hsb
              have hpw' : List.Pairwise (· < ·) (b :: c :: rest2) :=
                (List.pairwise_cons.mp hpw).2
              have hlen2' : 2 ≤ (b :: c :: rest2).length := by simp
              have h0' : 0 < (b :: c :: rest2).length := by simp
              have hMono' : ∀ {i j : ℕ} (hi : i < (b :: c :: rest2).length)
                  (hj : j < (b :: c :: rest2).length),
                  i ≤ j → (b :: c :: rest2)[i]'hi ≤ (b :: c :: rest2)[j]'hj := by
                intro i j hi hj hij
                rcases eq_or_lt_of_le hij with rfl | hlt
                · exact le_rfl
                · exact le_of_lt (List.pairwise_iff_getElem.mp hpw' i j hi hj hlt)
              have hs_in' : s ∈ Set.Icc ((b :: c :: rest2)[0]'h0')
                  ((b :: c :: rest2)[(b :: c :: rest2).length - 1]'(Nat.sub_lt h0' Nat.zero_lt_one)) :=
                ⟨hbs, hs_last⟩
              obtain ⟨j, hj_mem⟩ := ih hlen2' hpw' h0' hMono' hs_in'
              refine ⟨⟨j.val + 1, by simp; omega⟩, ?_⟩
              exact hj_mem

  have hGeom : ∀ u₀ u₁ : ℝ, 0 ≤ u₀ → u₀ < u₁ → u₁ < u₀ + 8 → u₁ < 16 →
      4 ≤ (bdryChain2D u₀ u₁).length ∧
      IsSimpleChain2D (bdryChain2D u₀ u₁) ∧
      (∀ h0 : 0 < (bdryChain2D u₀ u₁).length,
        (bdryChain2D u₀ u₁)[0]'h0 = sqPerimParam 1 u₀ ∧
        (bdryChain2D u₀ u₁)[(bdryChain2D u₀ u₁).length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) =
          sqPerimParam 1 u₁) ∧
      polyArcSet2D (bdryChain2D u₀ u₁) = sqPerimParam 1 '' Set.Icc u₀ u₁ := by
    intro u₀ u₁ hu0 hu01 hu18 hu16
    let us : List ℝ := bdryParamList u₀ u₁
    have hus_props :
        4 ≤ us.length ∧
        List.Pairwise (· < ·) us ∧
        (∀ h0 : 0 < us.length,
          us[0]'h0 = u₀ ∧ us[us.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) = u₁) ∧
        (∀ e ∈ evensIn u₀ u₁, e ∈ us) := by
      have hus_def : us = match evensIn u₀ u₁ with
        | [] => [u₀, u₀ + (u₁ - u₀) / 3, u₀ + 2 * (u₁ - u₀) / 3, u₁]
        | [e₁] => [u₀, (u₀ + e₁) / 2, e₁, u₁]
        | _ => [u₀] ++ evensIn u₀ u₁ ++ [u₁] := rfl
      cases hev : evensIn u₀ u₁ with
      | nil =>
        have hus_eq : us = [u₀, u₀ + (u₁ - u₀) / 3, u₀ + 2 * (u₁ - u₀) / 3, u₁] := by
          rw [hus_def, hev]
        rw [hus_eq]
        refine ⟨by simp, ?_, ?_, ?_⟩
        · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_
            (List.Pairwise.cons ?_ (List.pairwise_singleton _ _)))
          · intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> linarith only [hu01]
          · intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> linarith only [hu01]
          · intro x hx
            rw [List.mem_singleton.mp hx]
            linarith only [hu01]
        · intro _; simp
        · intro _ h; simp at h
      | cons e₁ tail_ev =>
        cases tail_ev with
        | nil =>
          have hus_eq : us = [u₀, (u₀ + e₁) / 2, e₁, u₁] := by
            rw [hus_def, hev]
          have he1_mem : e₁ ∈ evensIn u₀ u₁ := by rw [hev]; simp
          obtain ⟨_, hu0_e1, he1_u1⟩ := hMem_evensIn.mp he1_mem
          rw [hus_eq]
          refine ⟨by simp, ?_, ?_, ?_⟩
          · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_
              (List.Pairwise.cons ?_ (List.pairwise_singleton _ _)))
            · intro x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl <;> linarith only [hu0_e1, hu01]
            · intro x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl <;> linarith only [hu0_e1, he1_u1]
            · intro x hx
              rw [List.mem_singleton.mp hx]
              exact he1_u1
          · intro _; simp
          · intro e he
            rw [List.mem_singleton.mp he]
            simp
        | cons e₂ rest_ev =>
          let evL := e₁ :: e₂ :: rest_ev
          have hus_eq : us = [u₀] ++ evL ++ [u₁] := by
            rw [hus_def, hev]
          have hpw_ev : List.Pairwise (· < ·) evL := by
            dsimp only [evL]
            rw [← hev]
            exact hPairwise_evensIn u₀ u₁
          have hbounds_ev : ∀ e ∈ evL, u₀ < e ∧ e < u₁ := by
            intro e he
            have hmem : e ∈ evensIn u₀ u₁ := by rw [hev]; exact he
            exact (hMem_evensIn.mp hmem).2
          rw [hus_eq]
          refine ⟨by simp [evL], ?_, ?_, ?_⟩
          · rw [List.append_assoc]
            refine List.pairwise_append.mpr ⟨List.pairwise_singleton _ _, ?_, ?_⟩
            · refine List.pairwise_append.mpr ⟨hpw_ev, List.pairwise_singleton _ _, ?_⟩
              intro a ha b hb
              rw [List.mem_singleton.mp hb]
              exact (hbounds_ev a ha).2
            · intro a ha b hb
              rw [List.mem_singleton.mp ha]
              rcases List.mem_append.mp hb with hb1 | hb2
              · exact (hbounds_ev b hb1).1
              · rw [List.mem_singleton.mp hb2]; exact hu01
          · intro _
            constructor
            · simp
            · have hidx : ([u₀] ++ evL ++ [u₁]).length - 1 = ([u₀] ++ evL).length := by simp
              simp only [hidx]
              rw [List.getElem_append_right (le_refl _)]
              simp
          · intro e he
            exact List.mem_append_left _ (List.mem_append_right _ he)
    obtain ⟨hus_len4, hus_pw, hus_ends, hus_ev⟩ := hus_props
    have hus_pos : 0 < us.length := by omega
    obtain ⟨hus_0, hus_last⟩ := hus_ends hus_pos
    have hus_lt : ∀ {i j : ℕ} (hi : i < us.length) (hj : j < us.length),
        i < j → us[i]'hi < us[j]'hj :=
      fun hi hj hij => List.pairwise_iff_getElem.mp hus_pw _ _ hi hj hij
    have hus_le : ∀ {i j : ℕ} (hi : i < us.length) (hj : j < us.length),
        i ≤ j → us[i]'hi ≤ us[j]'hj := by
      intro i j hi hj hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (hus_lt hi hj hlt)
    have hus_in_Icc : ∀ (i : ℕ) (hi : i < us.length), us[i]'hi ∈ Set.Icc u₀ u₁ := by
      intro i hi
      refine ⟨?_, ?_⟩
      · rw [← hus_0]; exact hus_le hus_pos hi (Nat.zero_le _)
      · rw [← hus_last]; exact hus_le hi (Nat.sub_lt hus_pos Nat.zero_lt_one) (by omega)

    have hSeg_i : ∀ i : Fin (us.length - 1),
        segment ℝ ((bdryChain2D u₀ u₁)[i.val]'(by simp [bdryChain2D, us]; omega))
                  ((bdryChain2D u₀ u₁)[i.val + 1]'(by simp [bdryChain2D, us]; omega)) =
          sqPerimParam 1 '' Set.Icc
            (us[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
            (us[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)) := by
      intro i
      have hi0 : i.val < us.length := Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)
      have hi1 : i.val + 1 < us.length := Nat.add_lt_of_lt_sub i.isLt
      let a := us[i.val]'hi0
      let b := us[i.val + 1]'hi1
      have hab : a < b := hus_lt hi0 hi1 (Nat.lt_succ_self _)
      have ha_in := hus_in_Icc i.val hi0
      have hb_in := hus_in_Icc (i.val + 1) hi1
      have hNoE : ∀ e ∈ E_all, ¬ (a < e ∧ e < b) := by
        intro e he ⟨hae, heb⟩
        have he_ev : e ∈ evensIn u₀ u₁ :=
          hMem_evensIn.mpr ⟨he, lt_of_le_of_lt ha_in.1 hae, lt_of_lt_of_le heb hb_in.2⟩
        have he_us : e ∈ us := hus_ev e he_ev
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he_us
        by_cases hji : j ≤ i.val
        · have hle := hus_le hj hi0 hji; dsimp only [a] at hae; linarith only [hle, hae]
        · have hij1 : i.val + 1 ≤ j := by omega
          have hle := hus_le hi1 hj hij1; dsimp only [b] at heb; linarith only [hle, heb]
      obtain ⟨hk_lo, hk_hi⟩ :=
        hEvenFree_side (le_trans hu0 ha_in.1) (le_of_lt hab)
          (le_of_lt (lt_of_le_of_lt hb_in.2 hu16)) hNoE
      have hC0 : (bdryChain2D u₀ u₁)[i.val]'(by simp [bdryChain2D, us]; omega) = sqPerimParam 1 a := by
        simp [bdryChain2D, us, a]
      have hC1 : (bdryChain2D u₀ u₁)[i.val + 1]'(by simp [bdryChain2D, us]; omega) = sqPerimParam 1 b := by
        simp [bdryChain2D, us, b]
      rw [hC0, hC1]
      exact (hAff (Int.floor (a / 2)) a b hk_lo (le_of_lt hab) hk_hi).symm

    have hLen_C : (bdryChain2D u₀ u₁).length = us.length := by simp [bdryChain2D, us]
    have hEnds_C : ∀ h0 : 0 < (bdryChain2D u₀ u₁).length,
        (bdryChain2D u₀ u₁)[0]'h0 = sqPerimParam 1 u₀ ∧
        (bdryChain2D u₀ u₁)[(bdryChain2D u₀ u₁).length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) =
          sqPerimParam 1 u₁ := by
      intro h0
      constructor
      · simp [bdryChain2D, us, hus_0]
      · simp [bdryChain2D, us, hus_last]

    have hArc_eq : polyArcSet2D (bdryChain2D u₀ u₁) = sqPerimParam 1 '' Set.Icc u₀ u₁ := by
      unfold polyArcSet2D
      ext p
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨i, hp⟩
        have hi_us : i.val < us.length - 1 := by omega
        rw [hSeg_i ⟨i.val, hi_us⟩] at hp
        rcases hp with ⟨s, ⟨hsa, hsb⟩, rfl⟩
        have ha_in := hus_in_Icc i.val (by omega)
        have hb_in := hus_in_Icc (i.val + 1) (by omega)
        exact ⟨s, ⟨le_trans ha_in.1 hsa, le_trans hsb hb_in.2⟩, rfl⟩
      · intro hp
        have htele := hTeleIcc us (by omega) hus_pw hus_pos
        rw [hus_0, hus_last] at htele
        rw [← htele, Set.image_iUnion, Set.mem_iUnion] at hp
        rcases hp with ⟨i, hpi⟩
        refine ⟨⟨i.val, by omega⟩, ?_⟩
        rwa [hSeg_i i]

    have hInj_Icc : Set.InjOn (sqPerimParam 1) (Set.Icc u₀ u₁) := by
      refine (hInj u₀).mono ?_
      intro s ⟨hs0, hs1⟩
      exact ⟨hs0, lt_of_le_of_lt hs1 hu18⟩

    have hSimp_C : IsSimpleChain2D (bdryChain2D u₀ u₁) := by
      refine ⟨by omega, ?_, ?_, ?_⟩
      · rw [List.nodup_iff_injective_getElem]
        intro i j hEq
        have hi_us : i.val < us.length := by simpa [hLen_C] using i.isLt
        have hj_us : j.val < us.length := by simpa [hLen_C] using j.isLt
        have hEq' : sqPerimParam 1 (us[i.val]'hi_us) = sqPerimParam 1 (us[j.val]'hj_us) := by
          simpa [bdryChain2D, us] using hEq
        have hus_eq : us[i.val]'hi_us = us[j.val]'hj_us :=
          hInj_Icc (hus_in_Icc i.val hi_us) (hus_in_Icc j.val hj_us) hEq'
        apply Fin.ext
        rcases lt_trichotomy i.val j.val with hij | hij | hij
        · linarith only [hus_eq, hus_lt hi_us hj_us hij]
        · exact hij
        · linarith only [hus_eq, hus_lt hj_us hi_us hij]
      · intro i p ⟨hp1, hp2⟩
        have hi0 : i.val < us.length - 1 := by omega
        have hi1 : i.val + 1 < us.length - 1 := by omega
        rw [hSeg_i ⟨i.val, hi0⟩] at hp1
        rw [hSeg_i ⟨i.val + 1, hi1⟩] at hp2
        rcases hp1 with ⟨s₁, ⟨hs₁a, hs₁b⟩, rfl⟩
        rcases hp2 with ⟨s₂, ⟨hs₂a, hs₂b⟩, hEq⟩
        have hs₁_in : s₁ ∈ Set.Icc u₀ u₁ :=
          ⟨le_trans (hus_in_Icc i.val (by omega)).1 hs₁a,
           le_trans hs₁b (hus_in_Icc (i.val + 1) (by omega)).2⟩
        have hs₂_in : s₂ ∈ Set.Icc u₀ u₁ :=
          ⟨le_trans (hus_in_Icc (i.val + 1) (by omega)).1 hs₂a,
           le_trans hs₂b (hus_in_Icc (i.val + 2) (by omega)).2⟩
        have hs_eq : s₁ = s₂ := hInj_Icc hs₁_in hs₂_in hEq.symm
        have hs₁_val : s₁ = us[i.val + 1]'(by omega) := le_antisymm hs₁b (hs_eq ▸ hs₂a)
        rw [Set.mem_singleton_iff, hs₁_val]
        simp [bdryChain2D, us]
      · intro i j hij hij1 hji1
        rw [Set.disjoint_left]
        intro p hp1 hp2
        have hi_us : i.val < us.length - 1 := by omega
        have hj_us : j.val < us.length - 1 := by omega
        rw [hSeg_i ⟨i.val, hi_us⟩] at hp1
        rw [hSeg_i ⟨j.val, hj_us⟩] at hp2
        rcases hp1 with ⟨s₁, ⟨hs₁a, hs₁b⟩, rfl⟩
        rcases hp2 with ⟨s₂, ⟨hs₂a, hs₂b⟩, hEq⟩
        have hs₁_in : s₁ ∈ Set.Icc u₀ u₁ :=
          ⟨le_trans (hus_in_Icc i.val (by omega)).1 hs₁a,
           le_trans hs₁b (hus_in_Icc (i.val + 1) (by omega)).2⟩
        have hs₂_in : s₂ ∈ Set.Icc u₀ u₁ :=
          ⟨le_trans (hus_in_Icc j.val (by omega)).1 hs₂a,
           le_trans hs₂b (hus_in_Icc (j.val + 1) (by omega)).2⟩
        have hs_eq : s₁ = s₂ := hInj_Icc hs₁_in hs₂_in hEq.symm
        by_cases hlt : i.val < j.val
        · have hij_gt : i.val + 1 < j.val := by omega
          have h_strict := hus_lt (by omega) (by omega) hij_gt
          linarith only [hs_eq, hs₁b, hs₂a, h_strict]
        · have hji_gt : j.val + 1 < i.val := by omega
          have h_strict := hus_lt (by omega) (by omega) hji_gt
          linarith only [hs_eq, hs₁a, hs₂b, h_strict]

    exact ⟨by omega, hSimp_C, hEnds_C, hArc_eq⟩

  have hCrossSing : ∀ (p : ℝ × ℝ) (x : ℝ × ℝ), chainCrossInt [p] x = 0 := by
    intro p x; simp [chainCrossInt]

  have hConsCons : ∀ (p q : ℝ × ℝ) (rest : List (ℝ × ℝ)) (x : ℝ × ℝ),
      chainCrossInt (p :: q :: rest) x = edgeCrossInt p q x + chainCrossInt (q :: rest) x := by
    intro p q rest x
    change ((List.finRange (rest.length + 1)).map (fun i =>
      edgeCrossInt ((p :: q :: rest)[i.val]'(by dsimp; omega))
        ((p :: q :: rest)[i.val + 1]'(by dsimp; omega)) x)).sum =
      edgeCrossInt p q x +
        ((List.finRange rest.length).map (fun j =>
          edgeCrossInt ((q :: rest)[j.val]'(by dsimp; omega))
            ((q :: rest)[j.val + 1]'(by dsimp; omega)) x)).sum
    rw [List.finRange_succ, List.map_cons, List.map_map, List.sum_cons]
    rfl

  have hOverlap : ∀ (L₁ L₂ : List (ℝ × ℝ)) (p : ℝ × ℝ) (x : ℝ × ℝ),
      chainCrossInt (L₁ ++ p :: L₂) x =
        chainCrossInt (L₁ ++ [p]) x + chainCrossInt (p :: L₂) x := by
    intro L₁ L₂ p x
    induction L₁ with
    | nil =>
      simp [hCrossSing]
    | cons a tail ih =>
      cases tail with
      | nil =>
        simp only [List.singleton_append, hConsCons, hCrossSing, add_zero]
      | cons b rest =>
        simp only [List.cons_append] at ih ⊢
        rw [hConsCons a b (rest ++ p :: L₂) x, ih, hConsCons a b (rest ++ [p]) x]
        omega

  have hSubSeg : ∀ (a m b : ℝ) (x : ℝ × ℝ),
      0 ≤ a → a ≤ m → m ≤ b → b ≤ 16 →
      (∀ e ∈ E_all, ¬ (a < e ∧ e < b)) →
      edgeCrossInt (sqPerimParam 1 a) (sqPerimParam 1 m) x +
        edgeCrossInt (sqPerimParam 1 m) (sqPerimParam 1 b) x =
        edgeCrossInt (sqPerimParam 1 a) (sqPerimParam 1 b) x := by
    intro a m b x ha0 ham hmb hb16 hNoE
    obtain ⟨hk_lo, hk_hi⟩ := hEvenFree_side ha0 (le_trans ham hmb) hb16 hNoE
    have hseg := hAff (Int.floor (a / 2)) a b hk_lo (le_trans ham hmb) hk_hi
    have hm_mem : sqPerimParam 1 m ∈ segment ℝ (sqPerimParam 1 a) (sqPerimParam 1 b) := by
      rw [← hseg]
      exact ⟨m, ⟨ham, hmb⟩, rfl⟩
    exact hWind.2.1 (sqPerimParam 1 a) (sqPerimParam 1 b) (sqPerimParam 1 m) x hm_mem

  let rawPerimPts : ℝ → ℝ → List ℝ := fun a b => [a] ++ evensIn a b ++ [b]
  let rawChain2D : ℝ → ℝ → List (ℝ × ℝ) := fun a b => (rawPerimPts a b).map (sqPerimParam 1)
  let rawCross : ℝ → ℝ → (ℝ × ℝ) → ℤ := fun a b x => chainCrossInt (rawChain2D a b) x

  have hCollapse : ∀ {a b : ℝ} (x : ℝ × ℝ),
      0 ≤ a → a < b → b ≤ 16 →
      chainCrossInt (bdryChain2D a b) x = rawCross a b x := by
    intro a b x ha0 hab hb16
    have hb_def : bdryParamList a b = match evensIn a b with
      | [] => [a, a + (b - a) / 3, a + 2 * (b - a) / 3, b]
      | [e₁] => [a, (a + e₁) / 2, e₁, b]
      | _ => [a] ++ evensIn a b ++ [b] := rfl
    dsimp only [bdryChain2D, rawCross, rawChain2D, rawPerimPts]
    rw [hb_def]
    cases hev : evensIn a b with
    | nil =>
      have hNoE_ab : ∀ e ∈ E_all, ¬ (a < e ∧ e < b) := by
        intro e he h_in
        have hmem : e ∈ evensIn a b := hMem_evensIn.mpr ⟨he, h_in⟩
        rw [hev] at hmem; simp at hmem
      have hNoE_am2 : ∀ e ∈ E_all, ¬ (a < e ∧ e < a + 2 * (b - a) / 3) := by
        intro e he ⟨h1, h2⟩
        exact hNoE_ab e he ⟨h1, by linarith only [hab, h2]⟩
      simp only [List.map, List.singleton_append, hConsCons, hCrossSing, add_zero]
      have h1 := hSubSeg a (a + (b - a) / 3) (a + 2 * (b - a) / 3) x ha0
        (by linarith only [hab]) (by linarith only [hab]) (by linarith only [hab, hb16]) hNoE_am2
      have h2 := hSubSeg a (a + 2 * (b - a) / 3) b x ha0
        (by linarith only [hab]) (by linarith only [hab]) hb16 hNoE_ab
      omega
    | cons e₁ tail_ev =>
      cases tail_ev with
      | nil =>
        have he1_mem : e₁ ∈ evensIn a b := by rw [hev]; simp
        obtain ⟨_, ha_e1, he1_b⟩ := hMem_evensIn.mp he1_mem
        have hNoE_ae1 : ∀ e ∈ E_all, ¬ (a < e ∧ e < e₁) := by
          intro e he ⟨h1, h2⟩
          have hmem : e ∈ evensIn a b := hMem_evensIn.mpr ⟨he, h1, lt_trans h2 he1_b⟩
          rw [hev, List.mem_singleton] at hmem
          linarith only [h2, hmem]
        simp only [List.map, List.cons_append, List.nil_append, hConsCons, hCrossSing, add_zero]
        have h1 := hSubSeg a ((a + e₁) / 2) e₁ x ha0
          (by linarith only [ha_e1]) (by linarith only [ha_e1])
          (by linarith only [he1_b, hb16]) hNoE_ae1
        omega
      | cons e₂ rest_ev =>
        rfl

  have hFilterSplit : ∀ (L : List ℝ), List.Pairwise (· < ·) L →
      ∀ {a b c : ℝ}, a < b → b < c →
        L.filter (fun e => @decide (a < e ∧ e < c) (Classical.propDecidable _)) =
          L.filter (fun e => @decide (a < e ∧ e < b) (Classical.propDecidable _)) ++
          (if b ∈ L then [b] else []) ++
          L.filter (fun e => @decide (b < e ∧ e < c) (Classical.propDecidable _)) := by
    intro L hpw a b c hab hbc
    induction L with
    | nil => simp
    | cons e tail ih =>
      obtain ⟨he_lt, hpw_tail⟩ := List.pairwise_cons.mp hpw
      have ih_tail := ih hpw_tail
      rcases lt_trichotomy e b with heb | heq_eb | hbe
      · have hne : b ≠ e := ne_of_gt heb
        have hb_mem_iff : (b ∈ e :: tail) ↔ (b ∈ tail) := by simp [hne]
        have hdec_bc : @decide (b < e ∧ e < c) (Classical.propDecidable _) = false :=
          @decide_eq_false_iff_not _ (Classical.propDecidable _) |>.mpr (fun h => by linarith only [heb, h.1])
        by_cases hae : a < e
        · have hdec_ac : @decide (a < e ∧ e < c) (Classical.propDecidable _) = true :=
            @decide_eq_true_iff _ (Classical.propDecidable _) |>.mpr ⟨hae, lt_trans heb hbc⟩
          have hdec_ab : @decide (a < e ∧ e < b) (Classical.propDecidable _) = true :=
            @decide_eq_true_iff _ (Classical.propDecidable _) |>.mpr ⟨hae, heb⟩
          simp only [List.filter_cons, hdec_ac, hdec_ab, hdec_bc, Bool.false_eq_true, ↓reduceIte,
            hb_mem_iff, List.cons_append]
          rw [ih_tail]
        · have hdec_ac : @decide (a < e ∧ e < c) (Classical.propDecidable _) = false :=
            @decide_eq_false_iff_not _ (Classical.propDecidable _) |>.mpr (fun h => hae h.1)
          have hdec_ab : @decide (a < e ∧ e < b) (Classical.propDecidable _) = false :=
            @decide_eq_false_iff_not _ (Classical.propDecidable _) |>.mpr (fun h => hae h.1)
          simp only [List.filter_cons, hdec_ac, hdec_ab, hdec_bc, Bool.false_eq_true, ↓reduceIte,
            hb_mem_iff]
          exact ih_tail
      · subst heq_eb
        have h_ab_empty : tail.filter
            (fun y => @decide (a < y ∧ y < e) (Classical.propDecidable _)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy
          simp only [decide_eq_true_eq]
          rintro ⟨_, hye⟩
          exact lt_irrefl e (lt_trans (he_lt y hy) hye)
        have h_ac_eq_bc :
            tail.filter (fun y => @decide (a < y ∧ y < c) (Classical.propDecidable _)) =
            tail.filter (fun y => @decide (e < y ∧ y < c) (Classical.propDecidable _)) := by
          refine List.filter_congr ?_
          intro y hy
          have hby := he_lt y hy
          simp only [decide_eq_decide]
          exact ⟨fun h => ⟨hby, h.2⟩, fun h => ⟨lt_trans hab h.1, h.2⟩⟩
        have hdec_ac : @decide (a < e ∧ e < c) (Classical.propDecidable _) = true :=
          @decide_eq_true_iff _ (Classical.propDecidable _) |>.mpr ⟨hab, hbc⟩
        have hdec_ab : @decide (a < e ∧ e < e) (Classical.propDecidable _) = false :=
          @decide_eq_false_iff_not _ (Classical.propDecidable _) |>.mpr (fun h => lt_irrefl e h.2)
        have hdec_bc : @decide (e < e ∧ e < c) (Classical.propDecidable _) = false :=
          @decide_eq_false_iff_not _ (Classical.propDecidable _) |>.mpr (fun h => lt_irrefl e h.1)
        simp only [List.filter_cons, hdec_ac, hdec_ab, hdec_bc, Bool.false_eq_true, ↓reduceIte,
          List.mem_cons, true_or, h_ab_empty, h_ac_eq_bc, List.nil_append, List.singleton_append]
      · have hb_not_all : b ∉ e :: tail := by
          intro hm
          rcases List.mem_cons.mp hm with rfl | hmt
          · exact lt_irrefl b hbe
          · exact lt_irrefl b (lt_trans hbe (he_lt b hmt))
        have h_ab_empty : (e :: tail).filter
            (fun y => @decide (a < y ∧ y < b) (Classical.propDecidable _)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy
          simp only [decide_eq_true_eq]
          rintro ⟨_, hyb⟩
          rcases List.mem_cons.mp hy with rfl | hyt
          · exact lt_irrefl b (lt_trans hbe hyb)
          · exact lt_irrefl b (lt_trans (lt_trans hbe (he_lt y hyt)) hyb)
        have h_ac_eq_bc :
            (e :: tail).filter (fun y => @decide (a < y ∧ y < c) (Classical.propDecidable _)) =
            (e :: tail).filter (fun y => @decide (b < y ∧ y < c) (Classical.propDecidable _)) := by
          refine List.filter_congr ?_
          intro y hy
          have hby : b < y := by
            rcases List.mem_cons.mp hy with rfl | hyt
            · exact hbe
            · exact lt_trans hbe (he_lt y hyt)
          simp only [decide_eq_decide]
          exact ⟨fun h => ⟨hby, h.2⟩, fun h => ⟨lt_trans hab h.1, h.2⟩⟩
        simp only [h_ab_empty, hb_not_all, ↓reduceIte, h_ac_eq_bc, List.nil_append]

  have hRawAdd : ∀ {a b c : ℝ} (x : ℝ × ℝ),
      0 ≤ a → a < b → b < c → c ≤ 16 →
      rawCross a b x + rawCross b c x = rawCross a c x := by
    intro a b c x ha0 hab hbc hc16
    classical
    have hSplit := hFilterSplit E_all hPairwise_E hab hbc
    change evensIn a c = evensIn a b ++ (if b ∈ E_all then [b] else []) ++ evensIn b c at hSplit
    by_cases hbE : b ∈ E_all
    · simp only [hbE, ↓reduceIte] at hSplit
      have hPts : rawPerimPts a c = ([a] ++ evensIn a b) ++ b :: (evensIn b c ++ [c]) := by
        dsimp [rawPerimPts]
        rw [hSplit]
        simp [List.append_assoc]
      have hCh : rawChain2D a c =
          ([a] ++ evensIn a b).map (sqPerimParam 1) ++
          sqPerimParam 1 b :: (evensIn b c ++ [c]).map (sqPerimParam 1) := by
        dsimp [rawChain2D]
        rw [hPts]
        simp only [List.singleton_append, List.map_append, List.map_cons]
      have hAb : rawChain2D a b = ([a] ++ evensIn a b).map (sqPerimParam 1) ++ [sqPerimParam 1 b] := by
        dsimp [rawChain2D, rawPerimPts]
        simp
      have hBc : rawChain2D b c = sqPerimParam 1 b :: (evensIn b c ++ [c]).map (sqPerimParam 1) := by
        dsimp [rawChain2D, rawPerimPts]
        simp
      dsimp only [rawCross]
      rw [hCh, hOverlap, ← hAb, ← hBc]
    · simp only [hbE, ↓reduceIte, List.append_nil] at hSplit
      let L_left : List ℝ := a :: evensIn a b
      let L_right : List ℝ := evensIn b c ++ [c]
      have hneL : L_left ≠ [] := List.cons_ne_nil _ _
      let initL : List ℝ := L_left.dropLast
      let u_prev : ℝ := L_left.getLast hneL
      have hL_eq : initL ++ [u_prev] = L_left := List.dropLast_append_getLast hneL
      have hneR : L_right ≠ [] := by simp [L_right]
      cases hR_eq : L_right with
      | nil => exact absurd hR_eq hneR
      | cons u_next tailR =>
        have hpw_L : List.Pairwise (· < ·) L_left := by
          dsimp [L_left]
          rw [List.pairwise_cons]
          exact ⟨fun e he => (hMem_evensIn.mp he).2.1, hPairwise_evensIn a b⟩
        have hpw_R : List.Pairwise (· < ·) L_right := by
          dsimp [L_right]
          refine List.pairwise_append.mpr ⟨hPairwise_evensIn b c, List.pairwise_singleton _ _, ?_⟩
          intro e he y hy
          rw [List.mem_singleton.mp hy]
          exact (hMem_evensIn.mp he).2.2
        have hup_mem : u_prev ∈ L_left := by
          rw [← hL_eq]; simp
        have hun_mem : u_next ∈ L_right := by
          rw [hR_eq]; simp
        have hup_bounds : a ≤ u_prev ∧ u_prev < b := by
          rcases List.mem_cons.mp hup_mem with h_eq | hmem
          · rw [h_eq]; exact ⟨le_rfl, hab⟩
          · obtain ⟨_, h1, h2⟩ := hMem_evensIn.mp hmem
            exact ⟨le_of_lt h1, h2⟩
        have hun_bounds : b < u_next ∧ u_next ≤ c := by
          rcases List.mem_append.mp hun_mem with hmem | hsing
          · obtain ⟨_, h1, h2⟩ := hMem_evensIn.mp hmem
            exact ⟨h1, le_of_lt h2⟩
          · rw [List.mem_singleton.mp hsing]
            exact ⟨hbc, le_rfl⟩
        have hNoE_mid : ∀ e ∈ E_all, ¬ (u_prev < e ∧ e < u_next) := by
          intro e he ⟨h1, h2⟩
          have hae : a < e := lt_of_le_of_lt hup_bounds.1 h1
          have hec : e < c := lt_of_lt_of_le h2 hun_bounds.2
          have heb_ne : e ≠ b := by intro h_eq; rw [h_eq] at he; exact hbE he
          rcases lt_trichotomy e b with heb | h_eq | hbe
          · have he_ab : e ∈ L_left := List.mem_cons_of_mem a (hMem_evensIn.mpr ⟨he, hae, heb⟩)
            rw [← hL_eq] at he_ab hpw_L
            obtain ⟨_, _, hrelL⟩ := List.pairwise_append.mp hpw_L
            rcases List.mem_append.mp he_ab with h_in | h_last
            · linarith only [h1, hrelL e h_in u_prev (List.mem_singleton_self _)]
            · rw [List.mem_singleton.mp h_last] at h1; exact lt_irrefl _ h1
          · exact heb_ne h_eq
          · have he_bc : e ∈ L_right := List.mem_append_left _ (hMem_evensIn.mpr ⟨he, hbe, hec⟩)
            rw [hR_eq] at he_bc hpw_R
            obtain ⟨hrelR, _⟩ := List.pairwise_cons.mp hpw_R
            rcases List.mem_cons.mp he_bc with rfl | h_tail
            · exact lt_irrefl _ h2
            · linarith only [h2, hrelR e h_tail]
        have hPts_ab : rawPerimPts a b = initL ++ u_prev :: [b] := by
          calc rawPerimPts a b = L_left ++ [b] := by simp [rawPerimPts, L_left]
            _ = (initL ++ [u_prev]) ++ [b] := by rw [hL_eq]
            _ = initL ++ u_prev :: [b] := by simp [List.append_assoc]
        have hPts_bc : rawPerimPts b c = b :: u_next :: tailR := by
          calc rawPerimPts b c = b :: L_right := by simp [rawPerimPts, L_right]
            _ = b :: u_next :: tailR := by rw [hR_eq]
        have hPts_ac : rawPerimPts a c = initL ++ u_prev :: u_next :: tailR := by
          calc rawPerimPts a c = [a] ++ evensIn a c ++ [c] := rfl
            _ = L_left ++ L_right := by rw [hSplit]; simp [L_left, L_right, List.append_assoc]
            _ = (initL ++ [u_prev]) ++ (u_next :: tailR) := by rw [hL_eq, hR_eq]
            _ = initL ++ u_prev :: u_next :: tailR := by simp [List.append_assoc]
        have hCross_ab : rawCross a b x =
            chainCrossInt (initL.map (sqPerimParam 1) ++ [sqPerimParam 1 u_prev]) x +
              edgeCrossInt (sqPerimParam 1 u_prev) (sqPerimParam 1 b) x := by
          dsimp [rawCross, rawChain2D]
          rw [hPts_ab, List.map_append, List.map_cons, List.map_singleton,
              hOverlap, hConsCons, hCrossSing, add_zero]
        have hCross_bc : rawCross b c x =
            edgeCrossInt (sqPerimParam 1 b) (sqPerimParam 1 u_next) x +
              chainCrossInt (sqPerimParam 1 u_next :: tailR.map (sqPerimParam 1)) x := by
          dsimp [rawCross, rawChain2D]
          rw [hPts_bc, List.map_cons, List.map_cons, hConsCons]
        have hCross_ac : rawCross a c x =
            chainCrossInt (initL.map (sqPerimParam 1) ++ [sqPerimParam 1 u_prev]) x +
              (edgeCrossInt (sqPerimParam 1 u_prev) (sqPerimParam 1 u_next) x +
                chainCrossInt (sqPerimParam 1 u_next :: tailR.map (sqPerimParam 1)) x) := by
          dsimp [rawCross, rawChain2D]
          rw [hPts_ac, List.map_append, List.map_cons, List.map_cons, hOverlap, hConsCons]
        have hMid := hSubSeg u_prev b u_next x (le_trans ha0 hup_bounds.1) (le_of_lt hup_bounds.2)
          (le_of_lt hun_bounds.1) (le_trans hun_bounds.2 hc16) hNoE_mid
        rw [hCross_ab, hCross_bc, hCross_ac]
        omega

  have hCrossAdd : ∀ u₀ u₁ u₂ : ℝ, 0 ≤ u₀ → u₀ < u₁ → u₁ < u₂ → u₂ < 16 →
      ∀ x : ℝ × ℝ,
        chainCrossInt (bdryChain2D u₀ u₁) x + chainCrossInt (bdryChain2D u₁ u₂) x =
          chainCrossInt (bdryChain2D u₀ u₂) x := by
    intro u₀ u₁ u₂ hu0 hu01 hu12 hu2_16 x
    rw [hCollapse x hu0 hu01 (by linarith only [hu12, hu2_16]),
        hCollapse x (by linarith only [hu0, hu01]) hu12 (by linarith only [hu2_16]),
        hCollapse x hu0 (lt_trans hu01 hu12) (by linarith only [hu2_16])]
    exact hRawAdd x hu0 hu01 hu12 (le_of_lt hu2_16)

  have hRawLoop08 : ∀ x : ℝ × ℝ, rawCross 0 8 x = wRay (squareLoop2D 1) x := by
    intro x
    have hev08 : evensIn 0 8 = [2, 4, 6] := by
      dsimp [evensIn, E_all]
      simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
      norm_num
    have hCh08 : rawChain2D 0 8 = [(1, -1), (1, 1), (-1, 1), (-1, -1), (1, -1)] := by
      dsimp [rawChain2D, rawPerimPts]
      rw [hev08]
      simp [hP0, hP2, hP4, hP6, hP8]
    have hwRay : wRay (squareLoop2D 1) x =
        edgeCrossInt (1, -1) (1, 1) x +
          (edgeCrossInt (1, 1) (-1, 1) x +
            (edgeCrossInt (-1, 1) (-1, -1) x +
              edgeCrossInt (-1, -1) (1, -1) x)) := by
      unfold wRay squareLoop2D
      have hfr4 : List.finRange 4 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := by
        decide
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, hfr4, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rfl
    dsimp [rawCross]
    rw [hCh08, hwRay]
    simp only [hConsCons, hCrossSing, add_zero]

  have hCrossLoop : ∀ u₀ u₁ : ℝ, 0 ≤ u₀ → u₀ < 8 → u₀ < u₁ → u₁ < u₀ + 8 →
      ∀ x : ℝ × ℝ,
        chainCrossInt (bdryChain2D u₀ u₁) x + chainCrossInt (bdryChain2D u₁ (u₀ + 8)) x =
          wRay (squareLoop2D 1) x := by
    intro u₀ u₁ hu0 hu08 hu01 hu18 x
    rw [hCollapse x hu0 hu01 (by linarith only [hu08, hu18]),
        hCollapse x (by linarith only [hu0, hu01]) hu18 (by linarith only [hu08]),
        hRawAdd x hu0 hu01 hu18 (by linarith only [hu08])]
    rcases eq_or_lt_of_le hu0 with rfl | hu0_pos
    · simpa using hRawLoop08 x
    · have hev_shift : evensIn 8 (u₀ + 8) = (evensIn 0 u₀).map (fun t => t + 8) := by
        have hE_split1 : E_all = ([2, 4, 6] : List ℝ) ++ [8, 10, 12, 14] := rfl
        have hE_split2 : E_all = ([2, 4, 6, 8] : List ℝ) ++ [10, 12, 14] := rfl
        have h0u : evensIn 0 u₀ = ([2, 4, 6] : List ℝ).filter
            (fun e => @decide (0 < e ∧ e < u₀) (Classical.propDecidable _)) := by
          dsimp only [evensIn]
          rw [hE_split1, List.filter_append]
          have htail : ([8, 10, 12, 14] : List ℝ).filter
              (fun e => @decide (0 < e ∧ e < u₀) (Classical.propDecidable _)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro e he
            simp only [decide_eq_true_eq]
            rintro ⟨_, he_lt⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl <;> linarith only [hu08, he_lt]
          rw [htail, List.append_nil]
        have h8u : evensIn 8 (u₀ + 8) = ([10, 12, 14] : List ℝ).filter
            (fun e => @decide (8 < e ∧ e < u₀ + 8) (Classical.propDecidable _)) := by
          dsimp only [evensIn]
          rw [hE_split2, List.filter_append]
          have hhead : ([2, 4, 6, 8] : List ℝ).filter
              (fun e => @decide (8 < e ∧ e < u₀ + 8) (Classical.propDecidable _)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro e he
            simp only [decide_eq_true_eq]
            rintro ⟨he_gt, _⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl <;> norm_num at he_gt
          rw [hhead, List.nil_append]
        have hmap246 : ([10, 12, 14] : List ℝ) = ([2, 4, 6] : List ℝ).map (fun t => t + 8) := by
          norm_num
        rw [h0u, h8u, hmap246, List.filter_map]
        congr 1
        refine List.filter_congr ?_
        intro t _
        simp only [Function.comp_apply, decide_eq_decide]
        exact ⟨fun h => ⟨by linarith only [h.1], by linarith only [h.2]⟩,
               fun h => ⟨by linarith only [h.1], by linarith only [h.2]⟩⟩
      have hPts_shift : rawPerimPts 8 (u₀ + 8) = (rawPerimPts 0 u₀).map (fun t => t + 8) := by
        dsimp only [rawPerimPts]
        rw [hev_shift]
        simp only [List.cons_append, List.map_cons, List.map_append]
        norm_num
      have hCh_shift : rawChain2D 8 (u₀ + 8) = rawChain2D 0 u₀ := by
        dsimp only [rawChain2D]
        rw [hPts_shift, List.map_map]
        refine List.map_congr_left ?_
        intro t _
        simp only [Function.comp_apply]
        simpa using hPer t 1
      have hCr_shift : rawCross 8 (u₀ + 8) x = rawCross 0 u₀ x := by
        dsimp only [rawCross]; rw [hCh_shift]
      have hAdd1 := hRawAdd x (le_refl 0) hu0_pos
        (by linarith only [hu0_pos] : u₀ < u₀ + 8) (by linarith only [hu08])
      have hAdd2 := hRawAdd x (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) < 8)
        (by linarith only [hu0_pos] : 8 < u₀ + 8) (by linarith only [hu08])
      rw [hCr_shift, hRawLoop08 x] at hAdd2
      omega

  exact ⟨hBdry, hPer, hInj, hSurj, hGeom, hCrossAdd, hCrossLoop⟩


theorem simple_chain_concat_and_square_bdry_winding (hWind : WindingEngineSpec) :
    (∀ A : List (ℝ × ℝ), IsProperSimpleArc2D A →
      IsProperSimpleArc2D A.reverse ∧
      IsSimpleChain2D A ∧
      polyArcSet2D A.reverse = polyArcSet2D A ∧
      (∀ (h0 : 0 < A.length) (h1 : 1 < A.length),
        let m := (1 / 2 : ℝ) • (A[0]'h0) + (1 / 2 : ℝ) • (A[1]'h1)
        m ∈ polyArcSet2D A ∧ |m.1| < 1 ∧ |m.2| < 1)) ∧
    (∀ L : List (ℝ × ℝ), IsSimpleChain2D L →
      IsSimpleChain2D L.reverse ∧
      polyArcSet2D L.reverse = polyArcSet2D L ∧
      IsPreconnected (polyArcSet2D L) ∧
      IsClosed (polyArcSet2D L) ∧
      (∀ x : ℝ × ℝ, chainCrossInt L.reverse x = -chainCrossInt L x)) ∧
    (∀ L₁ L₂ : List (ℝ × ℝ),
      IsSimpleChain2D L₁ → IsSimpleChain2D L₂ →
      (∀ (h₁ : 0 < L₁.length) (h₂ : 0 < L₂.length),
        L₁[L₁.length - 1]'(Nat.sub_lt h₁ Nat.zero_lt_one) = L₂[0]'h₂ ∧
        L₁[0]'h₁ ≠ L₂[L₂.length - 1]'(Nat.sub_lt h₂ Nat.zero_lt_one) ∧
        polyArcSet2D L₁ ∩ polyArcSet2D L₂ ⊆ {L₂[0]'h₂}) →
      (L₁.dropLast ++ L₂).length = L₁.length + L₂.length - 1 ∧
      IsSimpleChain2D (L₁.dropLast ++ L₂) ∧
      (∀ (h₁ : 0 < L₁.length) (h₂ : 0 < L₂.length) (h : 0 < (L₁.dropLast ++ L₂).length),
        (L₁.dropLast ++ L₂)[0]'h = L₁[0]'h₁ ∧
        (L₁.dropLast ++ L₂)[(L₁.dropLast ++ L₂).length - 1]'(Nat.sub_lt h Nat.zero_lt_one) =
          L₂[L₂.length - 1]'(Nat.sub_lt h₂ Nat.zero_lt_one)) ∧
      polyArcSet2D (L₁.dropLast ++ L₂) = polyArcSet2D L₁ ∪ polyArcSet2D L₂ ∧
      (∀ x : ℝ × ℝ,
        chainCrossInt (L₁.dropLast ++ L₂) x = chainCrossInt L₁ x + chainCrossInt L₂ x)) ∧
    (∀ L₁ L₂ : List (ℝ × ℝ),
      3 ≤ L₁.length → IsSimpleChain2D L₁ → IsSimpleChain2D L₂ →
      (∀ (h₁ : 0 < L₁.length) (h₂ : 0 < L₂.length),
        L₁[L₁.length - 1]'(Nat.sub_lt h₁ Nat.zero_lt_one) = L₂[0]'h₂ ∧
        L₂[L₂.length - 1]'(Nat.sub_lt h₂ Nat.zero_lt_one) = L₁[0]'h₁ ∧
        polyArcSet2D L₁ ∩ polyArcSet2D L₂ ⊆ {L₁[0]'h₁, L₂[0]'h₂}) →
      IsSimplePoly2D (L₁.dropLast ++ L₂.dropLast) ∧
      polyEdgeSet2D (L₁.dropLast ++ L₂.dropLast) = polyArcSet2D L₁ ∪ polyArcSet2D L₂ ∧
      (∀ x : ℝ × ℝ,
        wRay (L₁.dropLast ++ L₂.dropLast) x = chainCrossInt L₁ x + chainCrossInt L₂ x) ∧
      (∀ h₂ : 1 < L₂.length,
        ∃ idx : Fin (L₁.dropLast ++ L₂.dropLast).length,
          (L₁.dropLast ++ L₂.dropLast)[idx.val]'idx.isLt = L₂[0]'(Nat.zero_lt_of_lt h₂) ∧
          (L₁.dropLast ++ L₂.dropLast)[(idx.val + 1) % (L₁.dropLast ++ L₂.dropLast).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)) = L₂[1]'h₂)) ∧
    (∀ Q : List (ℝ × ℝ), 3 ≤ Q.length → polyEdgeSet2D Q ⊆ closedSquare2 1 →
      IsClosed (polyEdgeSet2D Q) ∧
      (∀ x : ℝ × ℝ, max (|x.1|) (|x.2|) = 1 → x ∉ polyEdgeSet2D Q → wRay Q x = 0) ∧
      (∀ (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        PolyTriangulationData Q ε tris →
        let D := ⋃ t ∈ tris, triHull2D t
        IsClosed D ∧
        D ⊆ closedSquare2 1 ∧
        D ∩ {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1} =
          polyEdgeSet2D Q ∩ {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1})) :=
by
  
  
  
  have hGetEq : ∀ (L : List (ℝ × ℝ)) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    intro L a b ha hb hab
    simp [hab]

  have hVertMemChain : ∀ (L : List (ℝ × ℝ)), 2 ≤ L.length →
      ∀ (k : ℕ) (hk : k < L.length), L[k]'hk ∈ polyArcSet2D L := by
    intro L hL2 k hk
    unfold polyArcSet2D
    rw [Set.mem_iUnion]
    by_cases hk_lt : k < L.length - 1
    · refine ⟨⟨k, hk_lt⟩, ?_⟩
      exact left_mem_segment ℝ _ _
    · refine ⟨⟨L.length - 2, by omega⟩, ?_⟩
      rw [hGetEq L k (L.length - 2 + 1) hk (by omega) (by omega)]
      exact right_mem_segment ℝ _ _

  have hEndUniq : ∀ (L : List (ℝ × ℝ)), IsSimpleChain2D L →
      ∀ (h0 : 0 < L.length) (i : Fin (L.length - 1)),
        (L[0]'h0 ∈ segment ℝ (L[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
            (L[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)) → i.val = 0) ∧
        (L[L.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) ∈
            segment ℝ (L[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
              (L[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)) → i.val = L.length - 2) := by
    intro L hL h0 i
    have hL2 : 2 ≤ L.length := hL.1
    constructor
    · intro hMem
      by_cases hi0 : i.val = 0
      · exact hi0
      · by_cases hi1 : i.val = 1
        · exfalso
          let k : Fin (L.length - 2) := ⟨0, by omega⟩
          have hMem0 : L[0]'h0 ∈ segment ℝ (L[k.val]'(by dsimp [k]; omega))
              (L[k.val + 1]'(by dsimp [k]; omega)) := left_mem_segment ℝ _ _
          have hSegEq : segment ℝ (L[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
              (L[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)) =
              segment ℝ (L[k.val + 1]'(by dsimp [k]; omega))
                (L[k.val + 2]'(by dsimp [k]; omega)) := by
            rw [hGetEq L i.val (k.val + 1) _ _ (by dsimp [k]; omega),
                hGetEq L (i.val + 1) (k.val + 2) _ _ (by dsimp [k]; omega)]
          rw [hSegEq] at hMem
          have hSing := hL.2.2.1 k ⟨hMem0, hMem⟩
          rw [Set.mem_singleton_iff] at hSing
          have hIdx := (hL.2.1.getElem_inj_iff (hi := h0) (hj := _)).mp hSing
          dsimp [k] at hIdx
          omega
        · exfalso
          let i₀ : Fin (L.length - 1) := ⟨0, by omega⟩
          have hDisj := hL.2.2.2 i₀ i (by dsimp [i₀]; omega)
            (by dsimp [i₀]; omega) (by dsimp [i₀]; omega)
          have hMem0 : L[0]'h0 ∈ segment ℝ (L[i₀.val]'(by dsimp [i₀]; omega))
              (L[i₀.val + 1]'(by dsimp [i₀]; omega)) := left_mem_segment ℝ _ _
          exact Set.disjoint_left.mp hDisj hMem0 hMem
    · intro hMem
      by_cases hiL : i.val = L.length - 2
      · exact hiL
      · have hMemLast : L[L.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) ∈
            segment ℝ (L[L.length - 2]'(by omega)) (L[L.length - 2 + 1]'(by omega)) := by
          rw [hGetEq L (L.length - 1) (L.length - 2 + 1) _ _ (by omega)]
          exact right_mem_segment ℝ _ _
        by_cases hiPrev : i.val + 1 = L.length - 2
        · exfalso
          let k : Fin (L.length - 2) := ⟨i.val, by omega⟩
          have hSeg2 : segment ℝ (L[k.val + 1]'(by dsimp [k]; omega))
              (L[k.val + 2]'(by dsimp [k]; omega)) =
              segment ℝ (L[L.length - 2]'(by omega)) (L[L.length - 2 + 1]'(by omega)) := by
            rw [hGetEq L (k.val + 1) (L.length - 2) _ _ (by dsimp [k]; omega),
                hGetEq L (k.val + 2) (L.length - 2 + 1) _ _ (by dsimp [k]; omega)]
          have hSing := hL.2.2.1 k ⟨hMem, by rw [hSeg2]; exact hMemLast⟩
          rw [Set.mem_singleton_iff] at hSing
          have hIdx := (hL.2.1.getElem_inj_iff (hi := _) (hj := _)).mp hSing
          dsimp [k] at hIdx
          omega
        · exfalso
          let iL : Fin (L.length - 1) := ⟨L.length - 2, by omega⟩
          have hDisj := hL.2.2.2 i iL hiL hiPrev (by dsimp [iL]; omega)
          exact Set.disjoint_left.mp hDisj hMem hMemLast

  have hFinRangeRevNeg : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (f₁ : Fin m₁ → ℤ) (f₂ : Fin m₂ → ℤ),
      (∀ i : Fin m₁, f₁ i = - f₂ ⟨m₂ - 1 - i.val, by omega⟩) →
      ((List.finRange m₁).map f₁).sum = - ((List.finRange m₂).map f₂).sum := by
    intro m₁ m₂ hm f₁ f₂ hf
    subst hm
    let rev : Fin m₁ → Fin m₁ := fun i => ⟨m₁ - 1 - i.val, by omega⟩
    have hSumNeg : ∀ l : List ℤ, (l.map (fun z : ℤ => -z)).sum = - l.sum := by
      intro l; induction l with
      | nil => simp
      | cons a as ih => simp [ih]; omega
    have hMapEq : (List.finRange m₁).map f₁ =
        ((List.finRange m₁).map (f₂ ∘ rev)).map (fun z : ℤ => -z) := by
      rw [List.map_map]
      exact List.map_congr_left fun i _ => hf i
    have hRevFin : (List.finRange m₁).map rev = (List.finRange m₁).reverse := by
      refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
      simp [rev, List.getElem_reverse]
    rw [hMapEq, hSumNeg, ← List.map_map, hRevFin, List.map_reverse, List.sum_reverse]

  have hFinRangeSplit : ∀ (m n₁ n₂ : ℕ) (hm : m = n₁ + n₂) (f : Fin m → ℤ),
      ((List.finRange m).map f).sum =
        ((List.finRange n₁).map (fun i : Fin n₁ => f ⟨i.val, by omega⟩)).sum +
        ((List.finRange n₂).map (fun j : Fin n₂ => f ⟨n₁ + j.val, by omega⟩)).sum := by
    intro m n₁ n₂ hm f
    subst hm
    have hSplit : List.finRange (n₁ + n₂) =
        (List.finRange n₁).map (fun i : Fin n₁ => (⟨i.val, by omega⟩ : Fin (n₁ + n₂))) ++
        (List.finRange n₂).map (fun j : Fin n₂ => (⟨n₁ + j.val, by omega⟩ : Fin (n₁ + n₂))) := by
      refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
      by_cases hk : k < n₁
      · rw [List.getElem_append_left (by simp [hk])]
        simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp; omega
    rw [hSplit, List.map_append, List.sum_append, List.map_map, List.map_map]
    rfl

  have hPreconnChain : ∀ M : List (ℝ × ℝ), IsPreconnected (polyArcSet2D M) := by
    intro M
    induction M with
    | nil =>
      have hEmp : polyArcSet2D [] = ∅ := by ext p; simp [polyArcSet2D]
      rw [hEmp]; exact isPreconnected_empty
    | cons a rest ih =>
      cases rest with
      | nil =>
        have hEmp : polyArcSet2D [a] = ∅ := by ext p; simp [polyArcSet2D]
        rw [hEmp]; exact isPreconnected_empty
      | cons b rest' =>
        cases rest' with
        | nil =>
          have hEqSeg : polyArcSet2D [a, b] = segment ℝ a b := by
            ext p
            simp only [polyArcSet2D, Set.mem_iUnion]
            constructor
            · rintro ⟨⟨iv, hiv⟩, hp⟩
              cases iv with
              | zero => exact hp
              | succ k => simp at hiv
            · intro hp
              exact ⟨⟨0, by simp⟩, hp⟩
          rw [hEqSeg]
          have hConv : Convex ℝ (segment ℝ a b) := convex_segment a b
          exact hConv.isPreconnected
        | cons c rest'' =>
          let T : List (ℝ × ℝ) := b :: c :: rest''
          have hEqUnion : polyArcSet2D (a :: T) = segment ℝ a b ∪ polyArcSet2D T := by
            ext p
            simp only [polyArcSet2D, Set.mem_iUnion, Set.mem_union]
            constructor
            · rintro ⟨i, hp⟩
              rcases i with ⟨iv, hiv⟩
              cases iv with
              | zero =>
                left
                exact hp
              | succ k =>
                right
                have hk : k < T.length - 1 := by simp [T] at hiv ⊢; omega
                exact ⟨⟨k, hk⟩, hp⟩
            · rintro (hp | ⟨j, hp⟩)
              · exact ⟨⟨0, by simp [T]⟩, hp⟩
              · refine ⟨⟨j.val + 1, by simp [T]; omega⟩, ?_⟩
                exact hp
          rw [hEqUnion]
          have hb_left : b ∈ segment ℝ a b := right_mem_segment ℝ a b
          have hb_right : b ∈ polyArcSet2D T := by
            unfold polyArcSet2D
            rw [Set.mem_iUnion]
            exact ⟨⟨0, by simp [T]⟩, left_mem_segment ℝ b c⟩
          have hConv : Convex ℝ (segment ℝ a b) := convex_segment a b
          exact hConv.isPreconnected.union b hb_left hb_right ih

  
  
  
  have hConj2 : ∀ L : List (ℝ × ℝ), IsSimpleChain2D L →
      IsSimpleChain2D L.reverse ∧
      polyArcSet2D L.reverse = polyArcSet2D L ∧
      IsPreconnected (polyArcSet2D L) ∧
      IsClosed (polyArcSet2D L) ∧
      (∀ x : ℝ × ℝ, chainCrossInt L.reverse x = -chainCrossInt L x) := by
    intro L hL
    have hL2 : 2 ≤ L.length := hL.1
    have hLenRev : L.reverse.length = L.length := List.length_reverse

    have hRevPair : ∀ (k : ℕ) (hk : k < L.reverse.length - 1),
        L.reverse[k]'(Nat.lt_of_lt_of_le hk (Nat.sub_le _ _)) =
          L[(L.length - 2 - k) + 1]'(by omega) ∧
        L.reverse[k + 1]'(Nat.add_lt_of_lt_sub hk) =
          L[L.length - 2 - k]'(by omega) := by
      intro k hk
      constructor
      · rw [List.getElem_reverse]
        exact hGetEq L (L.length - 1 - k) ((L.length - 2 - k) + 1) _ _ (by omega)
      · rw [List.getElem_reverse]
        exact hGetEq L (L.length - 1 - (k + 1)) (L.length - 2 - k) _ _ (by omega)

    have hRevSeg : ∀ (k : ℕ) (hk : k < L.reverse.length - 1),
        segment ℝ (L.reverse[k]'(Nat.lt_of_lt_of_le hk (Nat.sub_le _ _)))
          (L.reverse[k + 1]'(Nat.add_lt_of_lt_sub hk)) =
        segment ℝ (L[L.length - 2 - k]'(by omega))
          (L[(L.length - 2 - k) + 1]'(by omega)) := by
      intro k hk
      obtain ⟨hA, hB⟩ := hRevPair k hk
      rw [hA, hB, segment_symm ℝ]

    have hArcEq : polyArcSet2D L.reverse = polyArcSet2D L := by
      ext p
      simp only [polyArcSet2D, Set.mem_iUnion]
      constructor
      · rintro ⟨i, hp⟩
        rw [hRevSeg i.val i.isLt] at hp
        exact ⟨⟨L.length - 2 - i.val, by omega⟩, hp⟩
      · rintro ⟨j, hp⟩
        let i : Fin (L.reverse.length - 1) := ⟨L.length - 2 - j.val, by omega⟩
        refine ⟨i, ?_⟩
        rw [hRevSeg i.val i.isLt]
        have hSegEq : segment ℝ (L[L.length - 2 - i.val]'(by omega))
            (L[(L.length - 2 - i.val) + 1]'(by omega)) =
            segment ℝ (L[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))
              (L[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)) := by
          rw [hGetEq L (L.length - 2 - i.val) j.val _ _ (by dsimp [i]; omega),
              hGetEq L ((L.length - 2 - i.val) + 1) (j.val + 1) _ _ (by dsimp [i]; omega)]
        rwa [hSegEq]

    have hRevChain : IsSimpleChain2D L.reverse := by
      refine ⟨by omega, List.nodup_reverse.mpr hL.2.1, ?_, ?_⟩
      · intro i
        let k : Fin (L.length - 2) := ⟨L.length - 3 - i.val, by omega⟩
        have h1 : segment ℝ (L.reverse[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
            (L.reverse[i.val + 1]'(by omega)) =
            segment ℝ (L[k.val + 1]'(by dsimp [k]; omega))
              (L[k.val + 2]'(by dsimp [k]; omega)) := by
          rw [hRevSeg i.val (by omega)]
          rw [hGetEq L (L.length - 2 - i.val) (k.val + 1) _ _ (by dsimp [k]; omega),
              hGetEq L ((L.length - 2 - i.val) + 1) (k.val + 2) _ _ (by dsimp [k]; omega)]
        have h2 : segment ℝ
            (L.reverse[i.val + 1]'(by omega))
            (L.reverse[i.val + 2]'(Nat.add_lt_of_lt_sub i.isLt)) =
            segment ℝ (L[k.val]'(by dsimp [k]; omega))
              (L[k.val + 1]'(by dsimp [k]; omega)) := by
          rw [hRevSeg (i.val + 1) (by omega)]
          rw [hGetEq L (L.length - 2 - (i.val + 1)) k.val _ _ (by dsimp [k]; omega),
              hGetEq L ((L.length - 2 - (i.val + 1)) + 1) (k.val + 1) _ _ (by dsimp [k]; omega)]
        have hMid : L.reverse[i.val + 1]'(by omega) =
            L[k.val + 1]'(by dsimp [k]; omega) := by
          rw [List.getElem_reverse]
          exact hGetEq L (L.length - 1 - (i.val + 1)) (k.val + 1) _ _ (by dsimp [k]; omega)
        rw [h1, h2, hMid, Set.inter_comm]
        exact hL.2.2.1 k
      · intro i j hij hij1 hji1
        let i' : Fin (L.length - 1) := ⟨L.length - 2 - i.val, by omega⟩
        let j' : Fin (L.length - 1) := ⟨L.length - 2 - j.val, by omega⟩
        rw [hRevSeg i.val i.isLt, hRevSeg j.val j.isLt]
        exact hL.2.2.2 i' j' (by dsimp [i', j']; omega)
          (by dsimp [i', j']; omega) (by dsimp [i', j']; omega)

    have hClosedArc : IsClosed (polyArcSet2D L) := by
      unfold polyArcSet2D
      refine isClosed_iUnion_of_finite fun i => ?_
      rw [← convexHull_pair (𝕜 := ℝ)]
      exact Set.Finite.isClosed_convexHull (𝕜 := ℝ)
        ({L[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
          L[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)} : Set (ℝ × ℝ)).toFinite

    have hCrossRev : ∀ x : ℝ × ℝ, chainCrossInt L.reverse x = -chainCrossInt L x := by
      intro x
      unfold chainCrossInt
      refine hFinRangeRevNeg (L.reverse.length - 1) (L.length - 1) (by omega) _ _ ?_
      intro i
      obtain ⟨hA, hB⟩ := hRevPair i.val i.isLt
      rw [hA, hB, hWind.1]
      congr 1

    exact ⟨hRevChain, hArcEq, hPreconnChain L, hClosedArc, hCrossRev⟩

  
  
  
  have hConj1 : ∀ A : List (ℝ × ℝ), IsProperSimpleArc2D A →
      IsProperSimpleArc2D A.reverse ∧
      IsSimpleChain2D A ∧
      polyArcSet2D A.reverse = polyArcSet2D A ∧
      (∀ (h0 : 0 < A.length) (h1 : 1 < A.length),
        let m := (1 / 2 : ℝ) • (A[0]'h0) + (1 / 2 : ℝ) • (A[1]'h1)
        m ∈ polyArcSet2D A ∧ |m.1| < 1 ∧ |m.2| < 1) := by
    intro A hA
    have hChainA : IsSimpleChain2D A := ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩
    obtain ⟨hChainRev, hSetRev, _, _, _⟩ := hConj2 A hChainA
    have h0A : 0 < A.length := by have := hA.1; omega
    have h0R : 0 < A.reverse.length := by rw [List.length_reverse]; exact h0A
    have hRev0 : A.reverse[0]'h0R = A[A.length - 1]'(Nat.sub_lt h0A Nat.zero_lt_one) := by
      rw [List.getElem_reverse]
      exact hGetEq A (A.length - 1 - 0) (A.length - 1) _ _ (by omega)
    have hRevL : A.reverse[A.reverse.length - 1]'(Nat.sub_lt h0R Nat.zero_lt_one) = A[0]'h0A := by
      rw [List.getElem_reverse]
      exact hGetEq A (A.length - 1 - (A.reverse.length - 1)) 0 _ _
        (by rw [List.length_reverse]; omega)
    have hPropRev : IsProperSimpleArc2D A.reverse := by
      refine ⟨hChainRev.1, hChainRev.2.1, hChainRev.2.2.1, hChainRev.2.2.2, ?_, ?_⟩
      · rw [hSetRev]; exact hA.2.2.2.2.1
      · intro p hp
        rw [hSetRev] at hp
        rw [hA.2.2.2.2.2 p hp]
        constructor
        · rintro ⟨_, hp0 | hpL⟩
          · exact ⟨h0R, Or.inr (hp0.trans hRevL.symm)⟩
          · exact ⟨h0R, Or.inl (hpL.trans hRev0.symm)⟩
        · rintro ⟨_, hp0 | hpL⟩
          · exact ⟨h0A, Or.inr (hp0.trans hRev0)⟩
          · exact ⟨h0A, Or.inl (hpL.trans hRevL)⟩
    refine ⟨hPropRev, hChainA, hSetRev, ?_⟩
    intro h0 h1
    let m : ℝ × ℝ := (1 / 2 : ℝ) • (A[0]'h0) + (1 / 2 : ℝ) • (A[1]'h1)
    have hm_seg : m ∈ segment ℝ (A[0]'h0) (A[1]'h1) := by
      rw [segment_eq_image]
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      ext <;> dsimp [m] <;> ring
    have hm_arc : m ∈ polyArcSet2D A := by
      unfold polyArcSet2D
      rw [Set.mem_iUnion]
      exact ⟨⟨0, by have := hA.1; omega⟩, hm_seg⟩
    have hm_sq : m ∈ closedSquare2 1 := hA.2.2.2.2.1 hm_arc
    have hMaxLe : max (|m.1|) (|m.2|) ≤ 1 := max_le hm_sq.1 hm_sq.2
    have hMaxNe : max (|m.1|) (|m.2|) ≠ 1 := by
      intro hMax1
      rcases (hA.2.2.2.2.2 m hm_arc).mp hMax1 with ⟨_, hm0 | hmL⟩
      · have hEq01 : A[0]'h0 = A[1]'h1 := by
          have hc1 : ((1 / 2 : ℝ) • (A[0]'h0) + (1 / 2 : ℝ) • (A[1]'h1)).1 = (A[0]'h0).1 :=
            congrArg Prod.fst hm0
          have hc2 : ((1 / 2 : ℝ) • (A[0]'h0) + (1 / 2 : ℝ) • (A[1]'h1)).2 = (A[0]'h0).2 :=
            congrArg Prod.snd hm0
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hc1 hc2
          exact Prod.ext (by linarith) (by linarith)
        have hIdx := (hA.2.1.getElem_inj_iff (hi := h0) (hj := h1)).mp hEq01
        omega
      · have hLastInSeg0 : A[A.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) ∈
            segment ℝ (A[0]'h0) (A[1]'h1) := hmL ▸ hm_seg
        have hLenEq2 : 0 = A.length - 2 :=
          (hEndUniq A hChainA h0 ⟨0, by have := hA.1; omega⟩).2 hLastInSeg0
        have hm1 : m = A[1]'h1 :=
          hmL.trans (hGetEq A (A.length - 1) 1 _ h1 (by have := hA.1; omega))
        have hEq01 : A[0]'h0 = A[1]'h1 := by
          have hc1 : ((1 / 2 : ℝ) • (A[0]'h0) + (1 / 2 : ℝ) • (A[1]'h1)).1 = (A[1]'h1).1 :=
            congrArg Prod.fst hm1
          have hc2 : ((1 / 2 : ℝ) • (A[0]'h0) + (1 / 2 : ℝ) • (A[1]'h1)).2 = (A[1]'h1).2 :=
            congrArg Prod.snd hm1
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hc1 hc2
          exact Prod.ext (by linarith) (by linarith)
        have hIdx := (hA.2.1.getElem_inj_iff (hi := h0) (hj := h1)).mp hEq01
        omega
    have hMaxLt : max (|m.1|) (|m.2|) < 1 := lt_of_le_of_ne hMaxLe hMaxNe
    exact ⟨hm_arc, lt_of_le_of_lt (le_max_left _ _) hMaxLt,
      lt_of_le_of_lt (le_max_right _ _) hMaxLt⟩

  
  
  
  have hConj3 : ∀ L₁ L₂ : List (ℝ × ℝ),
      IsSimpleChain2D L₁ → IsSimpleChain2D L₂ →
      (∀ (h₁ : 0 < L₁.length) (h₂ : 0 < L₂.length),
        L₁[L₁.length - 1]'(Nat.sub_lt h₁ Nat.zero_lt_one) = L₂[0]'h₂ ∧
        L₁[0]'h₁ ≠ L₂[L₂.length - 1]'(Nat.sub_lt h₂ Nat.zero_lt_one) ∧
        polyArcSet2D L₁ ∩ polyArcSet2D L₂ ⊆ {L₂[0]'h₂}) →
      (L₁.dropLast ++ L₂).length = L₁.length + L₂.length - 1 ∧
      IsSimpleChain2D (L₁.dropLast ++ L₂) ∧
      (∀ (h₁ : 0 < L₁.length) (h₂ : 0 < L₂.length) (h : 0 < (L₁.dropLast ++ L₂).length),
        (L₁.dropLast ++ L₂)[0]'h = L₁[0]'h₁ ∧
        (L₁.dropLast ++ L₂)[(L₁.dropLast ++ L₂).length - 1]'(Nat.sub_lt h Nat.zero_lt_one) =
          L₂[L₂.length - 1]'(Nat.sub_lt h₂ Nat.zero_lt_one)) ∧
      polyArcSet2D (L₁.dropLast ++ L₂) = polyArcSet2D L₁ ∪ polyArcSet2D L₂ ∧
      (∀ x : ℝ × ℝ,
        chainCrossInt (L₁.dropLast ++ L₂) x = chainCrossInt L₁ x + chainCrossInt L₂ x) := by
    intro L₁ L₂ hChain₁ hChain₂ hGlue
    have hN1 : 2 ≤ L₁.length := hChain₁.1
    have hN2 : 2 ≤ L₂.length := hChain₂.1
    have h₁ : 0 < L₁.length := by omega
    have h₂ : 0 < L₂.length := by omega
    obtain ⟨hJoin, _, hInterSub⟩ := hGlue h₁ h₂
    let n₁ : ℕ := L₁.length - 1
    let n₂ : ℕ := L₂.length - 1
    let C : List (ℝ × ℝ) := L₁.dropLast ++ L₂
    have hLenDL1 : L₁.dropLast.length = n₁ := List.length_dropLast
    have hLenC : C.length = L₁.length + L₂.length - 1 := by
      dsimp [C]
      rw [List.length_append, List.length_dropLast]
      omega

    have hGetLeft : ∀ (k : ℕ) (hk : k < C.length) (hkl : k < n₁),
        C[k]'hk = L₁[k]'(by omega) := by
      intro k hk hkl
      dsimp [C]
      rw [List.getElem_append_left (by rw [hLenDL1]; exact hkl), List.getElem_dropLast]

    have hGetRight : ∀ (k : ℕ) (hk : k < C.length) (hkr : n₁ ≤ k),
        C[k]'hk = L₂[k - n₁]'(by omega) := by
      intro k hk hkr
      dsimp [C]
      rw [List.getElem_append_right (by rw [hLenDL1]; exact hkr)]
      exact hGetEq L₂ (k - L₁.dropLast.length) (k - n₁) _ _ (by rw [hLenDL1])

    have hPairLeft : ∀ (k : ℕ) (hk : k < C.length - 1) (hkl : k < n₁),
        C[k]'(Nat.lt_of_lt_of_le hk (Nat.sub_le _ _)) = L₁[k]'(by omega) ∧
        C[k + 1]'(Nat.add_lt_of_lt_sub hk) = L₁[k + 1]'(by omega) := by
      intro k hk hkl
      refine ⟨hGetLeft k _ hkl, ?_⟩
      by_cases hk1 : k + 1 < n₁
      · exact hGetLeft (k + 1) _ hk1
      · rw [hGetRight (k + 1) _ (by omega)]
        have h0eq : L₂[(k + 1) - n₁]'(by omega) = L₂[0]'h₂ :=
          hGetEq L₂ ((k + 1) - n₁) 0 _ h₂ (by omega)
        have hLeq : L₁[L₁.length - 1]'(Nat.sub_lt h₁ Nat.zero_lt_one) = L₁[k + 1]'(by omega) :=
          hGetEq L₁ (L₁.length - 1) (k + 1) _ _ (by omega)
        exact h0eq.trans (hJoin.symm.trans hLeq)

    have hPairRight : ∀ (k : ℕ) (hk : k < C.length - 1) (hkr : n₁ ≤ k),
        C[k]'(Nat.lt_of_lt_of_le hk (Nat.sub_le _ _)) = L₂[k - n₁]'(by omega) ∧
        C[k + 1]'(Nat.add_lt_of_lt_sub hk) = L₂[(k - n₁) + 1]'(by omega) := by
      intro k hk hkr
      refine ⟨hGetRight k _ hkr, ?_⟩
      rw [hGetRight (k + 1) _ (by omega)]
      exact hGetEq L₂ ((k + 1) - n₁) ((k - n₁) + 1) _ _ (by omega)

    have hOuterEnds : ∀ (h₁' : 0 < L₁.length) (h₂' : 0 < L₂.length) (h : 0 < C.length),
        C[0]'h = L₁[0]'h₁' ∧
        C[C.length - 1]'(Nat.sub_lt h Nat.zero_lt_one) =
          L₂[L₂.length - 1]'(Nat.sub_lt h₂' Nat.zero_lt_one) := by
      intro h₁' h₂' h
      refine ⟨hGetLeft 0 h (by omega), ?_⟩
      rw [hGetRight (C.length - 1) _ (by omega)]
      exact hGetEq L₂ ((C.length - 1) - n₁) (L₂.length - 1) _ _ (by omega)

    have hArcUnion : polyArcSet2D C = polyArcSet2D L₁ ∪ polyArcSet2D L₂ := by
      ext p
      simp only [polyArcSet2D, Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨k, hp⟩
        by_cases hkl : k.val < n₁
        · left
          obtain ⟨hA, hB⟩ := hPairLeft k.val k.isLt hkl
          rw [hA, hB] at hp
          exact ⟨⟨k.val, hkl⟩, hp⟩
        · right
          obtain ⟨hA, hB⟩ := hPairRight k.val k.isLt (Nat.le_of_not_lt hkl)
          rw [hA, hB] at hp
          exact ⟨⟨k.val - n₁, by omega⟩, hp⟩
      · rintro (⟨i, hp⟩ | ⟨j, hp⟩)
        · let k : Fin (C.length - 1) := ⟨i.val, by omega⟩
          obtain ⟨hA, hB⟩ := hPairLeft k.val k.isLt i.isLt
          exact ⟨k, by rwa [hA, hB]⟩
        · let k : Fin (C.length - 1) := ⟨n₁ + j.val, by omega⟩
          obtain ⟨hA, hB⟩ := hPairRight k.val k.isLt (by dsimp [k]; omega)
          refine ⟨k, ?_⟩
          rw [hA, hB]
          have hSegEq : segment ℝ (L₂[(n₁ + j.val) - n₁]'(by omega))
              (L₂[((n₁ + j.val) - n₁) + 1]'(by omega)) =
              segment ℝ (L₂[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))
                (L₂[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)) := by
            rw [hGetEq L₂ ((n₁ + j.val) - n₁) j.val _ _ (by omega),
                hGetEq L₂ (((n₁ + j.val) - n₁) + 1) (j.val + 1) _ _ (by omega)]
          rwa [hSegEq]

    have hCrossAdd : ∀ x : ℝ × ℝ,
        chainCrossInt C x = chainCrossInt L₁ x + chainCrossInt L₂ x := by
      intro x
      unfold chainCrossInt
      rw [hFinRangeSplit (C.length - 1) n₁ n₂ (by omega)]
      congr 1
      · refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
        obtain ⟨hA, hB⟩ := hPairLeft i.val (by omega) i.isLt
        rw [hA, hB]
      · refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
        obtain ⟨hA, hB⟩ := hPairRight (n₁ + j.val) (by omega) (by omega)
        rw [hA, hB]
        rw [hGetEq L₂ ((n₁ + j.val) - n₁) j.val _ _ (by omega),
            hGetEq L₂ (((n₁ + j.val) - n₁) + 1) (j.val + 1) _ _ (by omega)]

    have hNodupC : C.Nodup := by
      dsimp [C]
      refine List.nodup_append.mpr ⟨?_, hChain₂.2.1, ?_⟩
      · rw [List.dropLast_eq_take]
        exact hChain₁.2.1.sublist (List.take_sublist _ _)
      · intro a ha b hb hab
        rcases List.mem_iff_getElem.mp ha with ⟨i, hi, rfl⟩
        rcases List.mem_iff_getElem.mp hb with ⟨j, hj, rfl⟩
        rw [List.getElem_dropLast] at hab
        have hi_lt : i < n₁ := by rwa [hLenDL1] at hi
        have hMem1 : L₁[i]'(by omega) ∈ polyArcSet2D L₁ := hVertMemChain L₁ hN1 i (by omega)
        have hMem2 : L₂[j]'hj ∈ polyArcSet2D L₂ := hVertMemChain L₂ hN2 j hj
        have hInSing : L₁[i]'(by omega) ∈ ({L₂[0]'h₂} : Set (ℝ × ℝ)) :=
          hInterSub ⟨hMem1, hab.symm ▸ hMem2⟩
        rw [Set.mem_singleton_iff, ← hJoin] at hInSing
        have hIdx := (hChain₁.2.1.getElem_inj_iff (hi := _) (hj := _)).mp hInSing
        omega

    have hCrossDisjOpen : ∀ (i : Fin n₁) (j : Fin n₂),
        i.val + 1 ≠ n₁ + j.val →
        Disjoint
          (segment ℝ (L₁[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
            (L₁[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)))
          (segment ℝ (L₂[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))
            (L₂[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt))) := by
      intro i j hne
      rw [Set.disjoint_left]
      intro z hz1 hz2
      have hzArc1 : z ∈ polyArcSet2D L₁ := by
        unfold polyArcSet2D; rw [Set.mem_iUnion]; exact ⟨i, hz1⟩
      have hzArc2 : z ∈ polyArcSet2D L₂ := by
        unfold polyArcSet2D; rw [Set.mem_iUnion]; exact ⟨j, hz2⟩
      have hzEq : z = L₂[0]'h₂ := Set.mem_singleton_iff.mp (hInterSub ⟨hzArc1, hzArc2⟩)
      have hi_eq : i.val = L₁.length - 2 :=
        (hEndUniq L₁ hChain₁ h₁ i).2 (by rwa [hJoin, ← hzEq])
      have hj_eq : j.val = 0 :=
        (hEndUniq L₂ hChain₂ h₂ j).1 (by rwa [← hzEq])
      omega

    have hChainC : IsSimpleChain2D C := by
      refine ⟨by omega, hNodupC, ?_, ?_⟩
      · intro k
        by_cases hk1 : k.val + 1 < n₁
        · obtain ⟨hA0, hA1⟩ := hPairLeft k.val (by omega) (by omega)
          obtain ⟨_, hA2⟩ := hPairLeft (k.val + 1) (by omega) hk1
          rw [hA0, hA1, hA2]
          exact hChain₁.2.2.1 ⟨k.val, by omega⟩
        · by_cases hk_eq : k.val + 1 = n₁
          · obtain ⟨hA0, hA1⟩ := hPairLeft k.val (by omega) (by omega)
            obtain ⟨hB1, hB2⟩ := hPairRight (k.val + 1) (by omega) (by omega)
            intro z ⟨hz1, hz2⟩
            rw [hA0, hA1] at hz1
            rw [hB1, hB2] at hz2
            have hzArc1 : z ∈ polyArcSet2D L₁ := by
              unfold polyArcSet2D; rw [Set.mem_iUnion]; exact ⟨⟨k.val, by omega⟩, hz1⟩
            have hzArc2 : z ∈ polyArcSet2D L₂ := by
              unfold polyArcSet2D; rw [Set.mem_iUnion]
              exact ⟨⟨(k.val + 1) - n₁, by omega⟩, hz2⟩
            have hzSing := hInterSub ⟨hzArc1, hzArc2⟩
            have hMidEq : C[k.val + 1]'(by omega) =
                L₂[0]'h₂ := by
              rw [hB1]
              exact hGetEq L₂ ((k.val + 1) - n₁) 0 _ h₂ (by omega)
            rwa [hMidEq]
          · have hkr : n₁ ≤ k.val := by omega
            obtain ⟨hB0, hB1⟩ := hPairRight k.val (by omega) hkr
            obtain ⟨_, hB2⟩ := hPairRight (k.val + 1) (by omega) (by omega)
            have hC2 : C[k.val + 2]'(Nat.add_lt_of_lt_sub k.isLt) =
                L₂[(k.val - n₁) + 2]'(by omega) :=
              hB2.trans (hGetEq L₂ (((k.val + 1) - n₁) + 1) ((k.val - n₁) + 2) _ _ (by omega))
            rw [hB0, hB1, hC2]
            exact hChain₂.2.2.1 ⟨k.val - n₁, by omega⟩
      · intro u v huv huv1 hvu1
        by_cases hu : u.val < n₁ <;> by_cases hv : v.val < n₁
        · obtain ⟨hu0, hu1⟩ := hPairLeft u.val u.isLt hu
          obtain ⟨hv0, hv1⟩ := hPairLeft v.val v.isLt hv
          rw [hu0, hu1, hv0, hv1]
          exact hChain₁.2.2.2 ⟨u.val, hu⟩ ⟨v.val, hv⟩ huv huv1 hvu1
        · obtain ⟨hu0, hu1⟩ := hPairLeft u.val u.isLt hu
          obtain ⟨hv0, hv1⟩ := hPairRight v.val v.isLt (Nat.le_of_not_lt hv)
          rw [hu0, hu1, hv0, hv1]
          exact hCrossDisjOpen ⟨u.val, hu⟩ ⟨v.val - n₁, by omega⟩ (by dsimp [n₁]; omega)
        · obtain ⟨hu0, hu1⟩ := hPairRight u.val u.isLt (Nat.le_of_not_lt hu)
          obtain ⟨hv0, hv1⟩ := hPairLeft v.val v.isLt hv
          rw [hu0, hu1, hv0, hv1]
          exact (hCrossDisjOpen ⟨v.val, hv⟩ ⟨u.val - n₁, by omega⟩ (by dsimp [n₁]; omega)).symm
        · obtain ⟨hu0, hu1⟩ := hPairRight u.val u.isLt (Nat.le_of_not_lt hu)
          obtain ⟨hv0, hv1⟩ := hPairRight v.val v.isLt (Nat.le_of_not_lt hv)
          rw [hu0, hu1, hv0, hv1]
          exact hChain₂.2.2.2 ⟨u.val - n₁, by omega⟩ ⟨v.val - n₁, by omega⟩
            (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)

    exact ⟨hLenC, hChainC, hOuterEnds, hArcUnion, hCrossAdd⟩

  
  
  
  have hConj4 : ∀ L₁ L₂ : List (ℝ × ℝ),
      3 ≤ L₁.length → IsSimpleChain2D L₁ → IsSimpleChain2D L₂ →
      (∀ (h₁ : 0 < L₁.length) (h₂ : 0 < L₂.length),
        L₁[L₁.length - 1]'(Nat.sub_lt h₁ Nat.zero_lt_one) = L₂[0]'h₂ ∧
        L₂[L₂.length - 1]'(Nat.sub_lt h₂ Nat.zero_lt_one) = L₁[0]'h₁ ∧
        polyArcSet2D L₁ ∩ polyArcSet2D L₂ ⊆ {L₁[0]'h₁, L₂[0]'h₂}) →
      IsSimplePoly2D (L₁.dropLast ++ L₂.dropLast) ∧
      polyEdgeSet2D (L₁.dropLast ++ L₂.dropLast) = polyArcSet2D L₁ ∪ polyArcSet2D L₂ ∧
      (∀ x : ℝ × ℝ,
        wRay (L₁.dropLast ++ L₂.dropLast) x = chainCrossInt L₁ x + chainCrossInt L₂ x) ∧
      (∀ h₂ : 1 < L₂.length,
        ∃ idx : Fin (L₁.dropLast ++ L₂.dropLast).length,
          (L₁.dropLast ++ L₂.dropLast)[idx.val]'idx.isLt = L₂[0]'(Nat.zero_lt_of_lt h₂) ∧
          (L₁.dropLast ++ L₂.dropLast)[(idx.val + 1) % (L₁.dropLast ++ L₂.dropLast).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)) = L₂[1]'h₂) := by
    intro L₁ L₂ hLen₁ hChain₁ hChain₂ hGlue
    have hN2 : 2 ≤ L₂.length := hChain₂.1
    have h₁ : 0 < L₁.length := by omega
    have h₂ : 0 < L₂.length := by omega
    obtain ⟨hJoin₁, hJoin₂, hInterSub⟩ := hGlue h₁ h₂
    let n₁ : ℕ := L₁.length - 1
    let n₂ : ℕ := L₂.length - 1
    let Q : List (ℝ × ℝ) := L₁.dropLast ++ L₂.dropLast
    let M : ℕ := Q.length
    have hLenDL1 : L₁.dropLast.length = n₁ := List.length_dropLast
    have hLenDL2 : L₂.dropLast.length = n₂ := List.length_dropLast
    have hLenQ : M = n₁ + n₂ := by
      dsimp [M, Q]
      rw [List.length_append, hLenDL1, hLenDL2]
    have hM3 : 3 ≤ M := by omega

    have hQLeft : ∀ (k : ℕ) (hk : k < M) (hkl : k < n₁),
        Q[k]'hk = L₁[k]'(by omega) := by
      intro k hk hkl
      dsimp [Q]
      rw [List.getElem_append_left (by rw [hLenDL1]; exact hkl), List.getElem_dropLast]

    have hQRight : ∀ (k : ℕ) (hk : k < M) (hkr : n₁ ≤ k),
        Q[k]'hk = L₂[k - n₁]'(by omega) := by
      intro k hk hkr
      dsimp [Q]
      rw [List.getElem_append_right (by rw [hLenDL1]; exact hkr), List.getElem_dropLast]
      exact hGetEq L₂ (k - L₁.dropLast.length) (k - n₁) _ _ (by rw [hLenDL1])

    have hCycLeft : ∀ (k : ℕ) (hk : k < M) (hkl : k < n₁),
        Q[k]'hk = L₁[k]'(by omega) ∧
        Q[(k + 1) % M]'(Nat.mod_lt _ (by omega)) = L₁[k + 1]'(by omega) := by
      intro k hk hkl
      refine ⟨hQLeft k hk hkl, ?_⟩
      have hMod : (k + 1) % M = k + 1 := Nat.mod_eq_of_lt (by omega)
      have hModGet : Q[(k + 1) % M]'(Nat.mod_lt _ (by omega)) = Q[k + 1]'(by omega) :=
        hGetEq Q ((k + 1) % M) (k + 1) _ _ hMod
      rw [hModGet]
      by_cases hk1 : k + 1 < n₁
      · exact hQLeft (k + 1) _ hk1
      · rw [hQRight (k + 1) _ (by omega)]
        have h0eq : L₂[(k + 1) - n₁]'(by omega) = L₂[0]'h₂ :=
          hGetEq L₂ ((k + 1) - n₁) 0 _ h₂ (by omega)
        have hLeq : L₁[L₁.length - 1]'(Nat.sub_lt h₁ Nat.zero_lt_one) = L₁[k + 1]'(by omega) :=
          hGetEq L₁ (L₁.length - 1) (k + 1) _ _ (by omega)
        exact h0eq.trans (hJoin₁.symm.trans hLeq)

    have hCycRight : ∀ (k : ℕ) (hk : k < M) (hkr : n₁ ≤ k),
        Q[k]'hk = L₂[k - n₁]'(by omega) ∧
        Q[(k + 1) % M]'(Nat.mod_lt _ (by omega)) = L₂[(k - n₁) + 1]'(by omega) := by
      intro k hk hkr
      refine ⟨hQRight k hk hkr, ?_⟩
      by_cases hk1 : k + 1 < M
      · have hMod : (k + 1) % M = k + 1 := Nat.mod_eq_of_lt hk1
        rw [hGetEq Q ((k + 1) % M) (k + 1) _ hk1 hMod, hQRight (k + 1) hk1 (by omega)]
        exact hGetEq L₂ ((k + 1) - n₁) ((k - n₁) + 1) _ _ (by omega)
      · have hkM : k + 1 = M := by omega
        have hMod0 : (k + 1) % M = 0 := by rw [hkM, Nat.mod_self]
        rw [hGetEq Q ((k + 1) % M) 0 _ (by omega) hMod0, hQLeft 0 (by omega) (by omega)]
        have hLeq : L₂[L₂.length - 1]'(Nat.sub_lt h₂ Nat.zero_lt_one) =
            L₂[(k - n₁) + 1]'(by omega) :=
          hGetEq L₂ (L₂.length - 1) ((k - n₁) + 1) _ _ (by omega)
        exact hJoin₂.symm.trans hLeq

    have hEdgeUnion : polyEdgeSet2D Q = polyArcSet2D L₁ ∪ polyArcSet2D L₂ := by
      ext p
      simp only [polyEdgeSet2D, polyArcSet2D, Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨k, hp⟩
        by_cases hkl : k.val < n₁
        · left
          obtain ⟨hA, hB⟩ := hCycLeft k.val k.isLt hkl
          rw [hA, hB] at hp
          exact ⟨⟨k.val, hkl⟩, hp⟩
        · right
          obtain ⟨hA, hB⟩ := hCycRight k.val k.isLt (Nat.le_of_not_lt hkl)
          rw [hA, hB] at hp
          exact ⟨⟨k.val - n₁, by omega⟩, hp⟩
      · rintro (⟨i, hp⟩ | ⟨j, hp⟩)
        · let k : Fin M := ⟨i.val, by omega⟩
          obtain ⟨hA, hB⟩ := hCycLeft k.val k.isLt i.isLt
          exact ⟨k, by rwa [hA, hB]⟩
        · let k : Fin M := ⟨n₁ + j.val, by omega⟩
          obtain ⟨hA, hB⟩ := hCycRight k.val k.isLt (by dsimp [k]; omega)
          refine ⟨k, ?_⟩
          rw [hA, hB]
          have hSegEq : segment ℝ (L₂[(n₁ + j.val) - n₁]'(by omega))
              (L₂[((n₁ + j.val) - n₁) + 1]'(by omega)) =
              segment ℝ (L₂[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))
                (L₂[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt)) := by
            rw [hGetEq L₂ ((n₁ + j.val) - n₁) j.val _ _ (by omega),
                hGetEq L₂ (((n₁ + j.val) - n₁) + 1) (j.val + 1) _ _ (by omega)]
          rwa [hSegEq]

    have hWRaySum : ∀ x : ℝ × ℝ, wRay Q x = chainCrossInt L₁ x + chainCrossInt L₂ x := by
      intro x
      unfold wRay chainCrossInt
      rw [hFinRangeSplit M n₁ n₂ hLenQ]
      congr 1
      · refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
        obtain ⟨hA, hB⟩ := hCycLeft i.val (by omega) i.isLt
        rw [hA, hB]
      · refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
        obtain ⟨hA, hB⟩ := hCycRight (n₁ + j.val) (by omega) (by omega)
        rw [hA, hB]
        rw [hGetEq L₂ ((n₁ + j.val) - n₁) j.val _ _ (by omega),
            hGetEq L₂ (((n₁ + j.val) - n₁) + 1) (j.val + 1) _ _ (by omega)]

    have hWitness : ∀ h₂' : 1 < L₂.length,
        ∃ idx : Fin M,
          Q[idx.val]'idx.isLt = L₂[0]'(Nat.zero_lt_of_lt h₂') ∧
          Q[(idx.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)) = L₂[1]'h₂' := by
      intro h₂'
      let idx : Fin M := ⟨n₁, by omega⟩
      obtain ⟨hA, hB⟩ := hCycRight idx.val idx.isLt (by dsimp [idx]; omega)
      refine ⟨idx, ?_, ?_⟩
      · exact hA.trans (hGetEq L₂ (n₁ - n₁) 0 _ _ (by omega))
      · exact hB.trans (hGetEq L₂ ((n₁ - n₁) + 1) 1 _ h₂' (by omega))

    have hCrossDisjClosed : ∀ (u v : Fin M),
        u.val < n₁ → n₁ ≤ v.val →
        (u.val + 1) % M ≠ v.val → (v.val + 1) % M ≠ u.val →
        Disjoint
          (segment ℝ (Q[u.val]'u.isLt)
            (Q[(u.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt u.isLt))))
          (segment ℝ (Q[v.val]'v.isLt)
            (Q[(v.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt v.isLt)))) := by
      intro u v hu hv huv1 hvu1
      obtain ⟨hu0, hu1⟩ := hCycLeft u.val u.isLt hu
      obtain ⟨hv0, hv1⟩ := hCycRight v.val v.isLt hv
      rw [hu0, hu1, hv0, hv1, Set.disjoint_left]
      intro z hz1 hz2
      have hzArc1 : z ∈ polyArcSet2D L₁ := by
        unfold polyArcSet2D; rw [Set.mem_iUnion]; exact ⟨⟨u.val, hu⟩, hz1⟩
      have hzArc2 : z ∈ polyArcSet2D L₂ := by
        unfold polyArcSet2D; rw [Set.mem_iUnion]; exact ⟨⟨v.val - n₁, by omega⟩, hz2⟩
      rcases hInterSub ⟨hzArc1, hzArc2⟩ with rfl | hz_q
      · have hu_eq : u.val = 0 := (hEndUniq L₁ hChain₁ h₁ ⟨u.val, hu⟩).1 hz1
        have hv_eq : v.val - n₁ = L₂.length - 2 :=
          (hEndUniq L₂ hChain₂ h₂ ⟨v.val - n₁, by omega⟩).2 (by rwa [hJoin₂])
        have hvM : v.val + 1 = M := by omega
        have hMod0 : (v.val + 1) % M = 0 := by rw [hvM, Nat.mod_self]
        exact hvu1 (hMod0.trans hu_eq.symm)
      · rw [Set.mem_singleton_iff] at hz_q
        have hu_eq : u.val = L₁.length - 2 :=
          (hEndUniq L₁ hChain₁ h₁ ⟨u.val, hu⟩).2 (by rwa [hJoin₁, ← hz_q])
        have hv_eq : v.val - n₁ = 0 :=
          (hEndUniq L₂ hChain₂ h₂ ⟨v.val - n₁, by omega⟩).1 (by rwa [← hz_q])
        have hMod : (u.val + 1) % M = v.val := by
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        exact huv1 hMod

    have hSimpleQ : IsSimplePoly2D Q := by
      refine ⟨hM3, ?_, ?_, ?_⟩
      · intro i hEq
        by_cases hi : i.val < n₁
        · obtain ⟨hA, hB⟩ := hCycLeft i.val i.isLt hi
          rw [hA, hB] at hEq
          have hIdx := (hChain₁.2.1.getElem_inj_iff (hi := _) (hj := _)).mp hEq
          omega
        · obtain ⟨hA, hB⟩ := hCycRight i.val i.isLt (Nat.le_of_not_lt hi)
          rw [hA, hB] at hEq
          have hIdx := (hChain₂.2.1.getElem_inj_iff (hi := _) (hj := _)).mp hEq
          omega
      · intro i
        let i₁ : ℕ := (i.val + 1) % M
        have hi₁_lt : i₁ < M := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
        have hModStep : (i.val + 2) % M = (i₁ + 1) % M := by
          dsimp [i₁]
          by_cases hi1M : i.val + 1 < M
          · rw [Nat.mod_eq_of_lt hi1M]
          · have hiM : i.val + 1 = M := by omega
            have hi2M : i.val + 2 = 1 + M := by omega
            rw [hiM, Nat.mod_self, hi2M, Nat.add_mod_right]
        have hSeg2Eq : segment ℝ (Q[i₁]'hi₁_lt)
            (Q[(i.val + 2) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
            segment ℝ (Q[i₁]'hi₁_lt) (Q[(i₁ + 1) % M]'(Nat.mod_lt _ (by omega))) := by
          rw [hGetEq Q ((i.val + 2) % M) ((i₁ + 1) % M) _ _ hModStep]
        change segment ℝ (Q[i.val]'i.isLt) (Q[i₁]'hi₁_lt) ∩
            segment ℝ (Q[i₁]'hi₁_lt)
              (Q[(i.val + 2) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ⊆
            {Q[i₁]'hi₁_lt}
        rw [hSeg2Eq]
        by_cases hi_in1 : i.val + 1 < n₁
        · have hi₁_eq : i₁ = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          obtain ⟨hA0, hA1⟩ := hCycLeft i.val i.isLt (by omega)
          obtain ⟨_, hB1⟩ := hCycLeft i₁ hi₁_lt (by omega)
          rw [hA0, hA1, hB1]
          have hSegSub := hChain₁.2.2.1 ⟨i.val, by omega⟩
          intro z ⟨hz1, hz2⟩
          have hz2' : z ∈ segment ℝ (L₁[i.val + 1]'(by omega)) (L₁[i.val + 2]'(by omega)) := by
            rwa [hGetEq L₁ (i₁ + 1) (i.val + 2) _ _ (by omega)] at hz2
          exact hSegSub ⟨hz1, hz2'⟩
        · by_cases hi_junc1 : i.val + 1 = n₁
          · have hi₁_eq : i₁ = n₁ := by dsimp [i₁]; rw [hi_junc1, Nat.mod_eq_of_lt (by omega)]
            obtain ⟨hA0, hA1⟩ := hCycLeft i.val i.isLt (by omega)
            obtain ⟨hB0, hB1⟩ := hCycRight i₁ hi₁_lt (by omega)
            intro z ⟨hz1, hz2⟩
            rw [hA0, hA1] at hz1
            rw [hB0, hB1] at hz2
            have hzArc1 : z ∈ polyArcSet2D L₁ := by
              unfold polyArcSet2D; rw [Set.mem_iUnion]; exact ⟨⟨i.val, by omega⟩, hz1⟩
            have hzArc2 : z ∈ polyArcSet2D L₂ := by
              unfold polyArcSet2D; rw [Set.mem_iUnion]; exact ⟨⟨i₁ - n₁, by omega⟩, hz2⟩
            rcases hInterSub ⟨hzArc1, hzArc2⟩ with rfl | hz_q
            · exfalso
              have hi0 := (hEndUniq L₁ hChain₁ h₁ ⟨i.val, by omega⟩).1 hz1
              dsimp [n₁] at hi0 hi_junc1
              omega
            · rw [hB0]
              rwa [hGetEq L₂ (i₁ - n₁) 0 _ h₂ (by omega)]
          · by_cases hi_in2 : i.val + 1 < M
            · have hi_ge : n₁ ≤ i.val := by omega
              have hi₁_eq : i₁ = i.val + 1 := Nat.mod_eq_of_lt hi_in2
              obtain ⟨hA0, hA1⟩ := hCycRight i.val i.isLt hi_ge
              obtain ⟨_, hB1⟩ := hCycRight i₁ hi₁_lt (by omega)
              rw [hA0, hA1, hB1]
              have hSegSub := hChain₂.2.2.1 ⟨i.val - n₁, by omega⟩
              intro z ⟨hz1, hz2⟩
              have hz2' : z ∈ segment ℝ (L₂[(i.val - n₁) + 1]'(by omega))
                  (L₂[(i.val - n₁) + 2]'(by omega)) := by
                rwa [hGetEq L₂ ((i₁ - n₁) + 1) ((i.val - n₁) + 2) _ _ (by omega)] at hz2
              exact hSegSub ⟨hz1, hz2'⟩
            · have hi_last : i.val + 1 = M := by omega
              have hi₁_eq : i₁ = 0 := by dsimp [i₁]; rw [hi_last, Nat.mod_self]
              obtain ⟨hA0, hA1⟩ := hCycRight i.val i.isLt (by omega)
              obtain ⟨hB0, hB1⟩ := hCycLeft i₁ hi₁_lt (by omega)
              intro z ⟨hz1, hz2⟩
              rw [hA0, hA1] at hz1
              rw [hB0, hB1] at hz2
              have hzArc2 : z ∈ polyArcSet2D L₂ := by
                unfold polyArcSet2D; rw [Set.mem_iUnion]; exact ⟨⟨i.val - n₁, by omega⟩, hz1⟩
              have hzArc1 : z ∈ polyArcSet2D L₁ := by
                unfold polyArcSet2D; rw [Set.mem_iUnion]; exact ⟨⟨i₁, by omega⟩, hz2⟩
              rcases hInterSub ⟨hzArc1, hzArc2⟩ with rfl | hz_q
              · rw [hB0, Set.mem_singleton_iff]
                exact (hGetEq L₁ i₁ 0 _ h₁ hi₁_eq).symm
              · exfalso
                rw [Set.mem_singleton_iff, ← hJoin₁] at hz_q
                have hi₁_last := (hEndUniq L₁ hChain₁ h₁ ⟨i₁, by omega⟩).2 (hz_q ▸ hz2)
                change i₁ = L₁.length - 2 at hi₁_last
                rw [hi₁_eq] at hi₁_last
                omega
      · intro u v huv huv1 hvu1
        by_cases hu : u.val < n₁ <;> by_cases hv : v.val < n₁
        · obtain ⟨hu0, hu1⟩ := hCycLeft u.val u.isLt hu
          obtain ⟨hv0, hv1⟩ := hCycLeft v.val v.isLt hv
          rw [hu0, hu1, hv0, hv1]
          have hmu : (u.val + 1) % M = u.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hmv : (v.val + 1) % M = v.val + 1 := Nat.mod_eq_of_lt (by omega)
          exact hChain₁.2.2.2 ⟨u.val, hu⟩ ⟨v.val, hv⟩ huv
            (by rw [← hmu]; exact huv1) (by rw [← hmv]; exact hvu1)
        · exact hCrossDisjClosed u v hu (Nat.le_of_not_lt hv) huv1 hvu1
        · exact (hCrossDisjClosed v u hv (Nat.le_of_not_lt hu) hvu1 huv1).symm
        · obtain ⟨hu0, hu1⟩ := hCycRight u.val u.isLt (Nat.le_of_not_lt hu)
          obtain ⟨hv0, hv1⟩ := hCycRight v.val v.isLt (Nat.le_of_not_lt hv)
          rw [hu0, hu1, hv0, hv1]
          have hju_ne : (u.val - n₁) + 1 ≠ v.val - n₁ := by
            intro hEq
            have hu1_lt : u.val + 1 < M := by omega
            have hMod : (u.val + 1) % M = v.val := by rw [Nat.mod_eq_of_lt hu1_lt]; omega
            exact huv1 hMod
          have hjv_ne : (v.val - n₁) + 1 ≠ u.val - n₁ := by
            intro hEq
            have hv1_lt : v.val + 1 < M := by omega
            have hMod : (v.val + 1) % M = u.val := by rw [Nat.mod_eq_of_lt hv1_lt]; omega
            exact hvu1 hMod
          exact hChain₂.2.2.2 ⟨u.val - n₁, by omega⟩ ⟨v.val - n₁, by omega⟩
            (by dsimp; omega) hju_ne hjv_ne

    exact ⟨hSimpleQ, hEdgeUnion, hWRaySum, hWitness⟩

  
  
  
  have hConj5 : ∀ Q : List (ℝ × ℝ), 3 ≤ Q.length → polyEdgeSet2D Q ⊆ closedSquare2 1 →
      IsClosed (polyEdgeSet2D Q) ∧
      (∀ x : ℝ × ℝ, max (|x.1|) (|x.2|) = 1 → x ∉ polyEdgeSet2D Q → wRay Q x = 0) ∧
      (∀ (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        PolyTriangulationData Q ε tris →
        let D := ⋃ t ∈ tris, triHull2D t
        IsClosed D ∧
        D ⊆ closedSquare2 1 ∧
        D ∩ {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1} =
          polyEdgeSet2D Q ∩ {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1}) := by
    intro Q hLenQ hSubSq
    have hClosedEdge : IsClosed (polyEdgeSet2D Q) := by
      unfold polyEdgeSet2D
      refine isClosed_iUnion_of_finite fun i => ?_
      rw [← convexHull_pair (𝕜 := ℝ)]
      exact Set.Finite.isClosed_convexHull (𝕜 := ℝ)
        ({Q[i.val]'i.isLt,
          Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))} :
          Set (ℝ × ℝ)).toFinite

    have hVertInSq : ∀ v ∈ Q, v ∈ closedSquare2 1 := by
      intro v hv
      rcases List.mem_iff_getElem.mp hv with ⟨i, hi, rfl⟩
      apply hSubSq
      unfold polyEdgeSet2D
      rw [Set.mem_iUnion]
      exact ⟨⟨i, hi⟩, left_mem_segment ℝ _ _⟩

    have hWRayHighY : ∀ y : ℝ × ℝ, |y.2| = 2 → wRay Q y = 0 := by
      intro y hy2
      unfold wRay
      refine List.sum_eq_zero fun c hc => ?_
      rcases List.mem_map.mp hc with ⟨i, _, rfl⟩
      let a := Q[i.val]'i.isLt
      let b := Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      have haSq : a ∈ closedSquare2 1 := hVertInSq a (List.getElem_mem _)
      have hbSq : b ∈ closedSquare2 1 := hVertInSq b (List.getElem_mem _)
      rcases abs_le.mp haSq.2 with ⟨ha_lo, ha_hi⟩
      rcases abs_le.mp hbSq.2 with ⟨hb_lo, hb_hi⟩
      change edgeCrossInt a b y = 0
      unfold edgeCrossInt
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).mp hy2 with hy_pos | hy_neg
      · have h1 : ¬ (a.2 ≤ y.2 ∧ y.2 < b.2) := by intro h; linarith
        have h2 : ¬ (b.2 ≤ y.2 ∧ y.2 < a.2) := by intro h; linarith
        simp [h1, h2]
      · have h1 : ¬ (a.2 ≤ y.2 ∧ y.2 < b.2) := by intro h; linarith
        have h2 : ¬ (b.2 ≤ y.2 ∧ y.2 < a.2) := by intro h; linarith
        simp [h1, h2]

    have hBdryWRay0 : ∀ x : ℝ × ℝ, max (|x.1|) (|x.2|) = 1 → x ∉ polyEdgeSet2D Q →
        wRay Q x = 0 := by
      intro x hMax hxNot
      let y₁ : ℝ × ℝ := (2 * x.1, 2 * x.2)
      have hDisj₁ : Disjoint (segment ℝ x y₁) (polyEdgeSet2D Q) := by
        rw [Set.disjoint_left]
        intro z hzSeg hzEdge
        rw [segment_eq_image] at hzSeg
        rcases hzSeg with ⟨α, ⟨hα0, hα1⟩, rfl⟩
        rcases eq_or_lt_of_le hα0 with rfl | hα_pos
        · simp only [sub_zero, one_smul, zero_smul, add_zero] at hzEdge
          exact hxNot hzEdge
        · have hzSq : ((1 - α) • x + α • y₁) ∈ closedSquare2 1 := hSubSq hzEdge
          have h1α_pos : 0 < 1 + α := by linarith
          have hz1_eq : ((1 - α) • x + α • y₁).1 = (1 + α) * x.1 := by dsimp [y₁]; ring
          have hz2_eq : ((1 - α) • x + α • y₁).2 = (1 + α) * x.2 := by dsimp [y₁]; ring
          rcases max_choice (|x.1|) (|x.2|) with hMaxL | hMaxR
          · have hx1 : |x.1| = 1 := hMaxL.symm.trans hMax
            have hz1_abs : |((1 - α) • x + α • y₁).1| = 1 + α := by
              rw [hz1_eq, abs_mul, abs_of_pos h1α_pos, hx1, mul_one]
            linarith [hzSq.1]
          · have hx2 : |x.2| = 1 := hMaxR.symm.trans hMax
            have hz2_abs : |((1 - α) • x + α • y₁).2| = 1 + α := by
              rw [hz2_eq, abs_mul, abs_of_pos h1α_pos, hx2, mul_one]
            linarith [hzSq.2]
      have hConv₁ : Convex ℝ (segment ℝ x y₁) := convex_segment x y₁
      have hw_xy1 : wRay Q x = wRay Q y₁ :=
        hWind.2.2.1 Q hLenQ (segment ℝ x y₁) hConv₁.isPreconnected hDisj₁
          x (left_mem_segment ℝ x y₁) y₁ (right_mem_segment ℝ x y₁)
      by_cases hx2 : |x.2| = 1
      · have hy1_abs : |y₁.2| = 2 := by
          dsimp [y₁]
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hx2, mul_one]
        exact hw_xy1.trans (hWRayHighY y₁ hy1_abs)
      · have hx1 : |x.1| = 1 := by
          rcases max_choice (|x.1|) (|x.2|) with hMaxL | hMaxR
          · exact hMaxL.symm.trans hMax
          · exact absurd (hMaxR.symm.trans hMax) hx2
        let y₂ : ℝ × ℝ := (2 * x.1, 2)
        have hDisj₂ : Disjoint (segment ℝ y₁ y₂) (polyEdgeSet2D Q) := by
          rw [Set.disjoint_left]
          intro z hzSeg hzEdge
          rw [segment_eq_image] at hzSeg
          rcases hzSeg with ⟨α, _, rfl⟩
          have hzSq : ((1 - α) • y₁ + α • y₂) ∈ closedSquare2 1 := hSubSq hzEdge
          have hz1_eq : ((1 - α) • y₁ + α • y₂).1 = 2 * x.1 := by dsimp [y₁, y₂]; ring
          have hz1_abs : |((1 - α) • y₁ + α • y₂).1| = 2 := by
            rw [hz1_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hx1, mul_one]
          linarith [hzSq.1]
        have hConv₂ : Convex ℝ (segment ℝ y₁ y₂) := convex_segment y₁ y₂
        have hw_y12 : wRay Q y₁ = wRay Q y₂ :=
          hWind.2.2.1 Q hLenQ (segment ℝ y₁ y₂) hConv₂.isPreconnected hDisj₂
            y₁ (left_mem_segment ℝ y₁ y₂) y₂ (right_mem_segment ℝ y₁ y₂)
        have hy2_abs : |y₂.2| = 2 := by dsimp [y₂]; norm_num
        exact hw_xy1.trans (hw_y12.trans (hWRayHighY y₂ hy2_abs))

    refine ⟨hClosedEdge, hBdryWRay0, ?_⟩
    intro ε tris hPT
    let D : Set (ℝ × ℝ) := ⋃ t ∈ tris, triHull2D t
    have hClosedD : IsClosed D := by
      refine tris.finite_toSet.isClosed_biUnion fun t _ => ?_
      unfold triHull2D
      exact Set.Finite.isClosed_convexHull (𝕜 := ℝ)
        ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)).toFinite

    have hConvSq : Convex ℝ (closedSquare2 1) := by
      intro p hp q hq a b ha hb hab
      constructor
      · change |a * p.1 + b * q.1| ≤ 1
        calc |a * p.1 + b * q.1|
            ≤ |a * p.1| + |b * q.1| := abs_add_le _ _
          _ = a * |p.1| + b * |q.1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hp.1 ha)
              (mul_le_mul_of_nonneg_left hq.1 hb)
          _ = 1 := by linarith
      · change |a * p.2 + b * q.2| ≤ 1
        calc |a * p.2 + b * q.2|
            ≤ |a * p.2| + |b * q.2| := abs_add_le _ _
          _ = a * |p.2| + b * |q.2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hp.2 ha)
              (mul_le_mul_of_nonneg_left hq.2 hb)
          _ = 1 := by linarith

    have hSubSqD : D ⊆ closedSquare2 1 := by
      refine Set.iUnion₂_subset fun t ht => ?_
      unfold triHull2D
      refine convexHull_min ?_ hConvSq
      obtain ⟨ht1, ht2, ht3, _⟩ := hPT.2.1 t ht
      rintro v (rfl | rfl | rfl)
      · exact hVertInSq _ ht1
      · exact hVertInSq _ ht2
      · exact hVertInSq _ ht3

    have hBdryEqD : D ∩ {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1} =
        polyEdgeSet2D Q ∩ {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1} := by
      ext x
      constructor
      · rintro ⟨hxD, hxBdry⟩
        refine ⟨?_, hxBdry⟩
        by_contra hxNot
        have hwε : wRay Q x = ε := (hPT.2.2.2.2.1 x hxNot).1.mp hxD
        have hw0 : wRay Q x = 0 := hBdryWRay0 x hxBdry hxNot
        rcases hPT.1 with rfl | rfl <;> omega
      · rintro ⟨hxEdge, hxBdry⟩
        exact ⟨hPT.2.2.2.1 hxEdge, hxBdry⟩

    exact ⟨hClosedD, hSubSqD, hBdryEqD⟩

  exact ⟨hConj1, hConj2, hConj3, hConj4, hConj5⟩


theorem outermost_arc_min_ccw_selection (arcPairs : List (List (ℝ × ℝ) × List (ℝ × ℝ)))
    (hNe : arcPairs ≠ [])
    (hProper : ∀ P ∈ arcPairs, IsProperSimpleArc2D P.1 ∧ IsProperSimpleArc2D P.2)
    (hDisj : List.Pairwise Disjoint
      (arcPairs.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2]))) :
    ∃ (idx_star : Fin arcPairs.length)
      (A₁ A₂ A₁_dir : List (ℝ × ℝ))
      (u_a1 u_b1 : ℝ),
      ((A₁, A₂) = arcPairs[idx_star.val]'idx_star.isLt ∨
       (A₂, A₁) = arcPairs[idx_star.val]'idx_star.isLt) ∧
      IsProperSimpleArc2D A₁ ∧
      IsProperSimpleArc2D A₂ ∧
      (A₁_dir = A₁ ∨ A₁_dir = A₁.reverse) ∧
      0 ≤ u_a1 ∧ u_a1 < 8 ∧ u_a1 < u_b1 ∧ u_b1 < u_a1 + 8 ∧
      (∀ h0 : 0 < A₁_dir.length,
        A₁_dir[0]'h0 = sqPerimParam 1 u_a1 ∧
        A₁_dir[A₁_dir.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) = sqPerimParam 1 u_b1) ∧
      Disjoint (polyArcSet2D A₂) (polyArcSet2D A₁) ∧
      (∀ idx : Fin arcPairs.length, idx ≠ idx_star →
        ∀ B : List (ℝ × ℝ),
          (B = (arcPairs[idx.val]'idx.isLt).1 ∨ B = (arcPairs[idx.val]'idx.isLt).2) →
          IsProperSimpleArc2D B ∧
          Disjoint (polyArcSet2D B) (polyArcSet2D A₁) ∧
          Disjoint (polyArcSet2D B) (polyArcSet2D A₂)) ∧
      (∀ B : List (ℝ × ℝ),
        (B = A₂ ∨ ∃ idx : Fin arcPairs.length, idx ≠ idx_star ∧
          (B = (arcPairs[idx.val]'idx.isLt).1 ∨ B = (arcPairs[idx.val]'idx.isLt).2)) →
        ¬ (∃ h0 : 0 < B.length,
          B[0]'h0 ∈ sqPerimParam 1 '' Set.Ioo u_a1 u_b1 ∧
          B[B.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) ∈ sqPerimParam 1 '' Set.Ioo u_a1 u_b1)) :=
by
  let perimCoord1 : ℝ × ℝ → ℝ := fun p => (sqPerimCoord p.1 p.2).2
  let ccwDist : ℝ × ℝ → ℝ × ℝ → ℝ := fun p q =>
    let u₀ := perimCoord1 p
    let v := perimCoord1 q
    (if v ≤ u₀ then v + 8 else v) - u₀

  have hSq1 : ∀ s : ℝ, sqPerimParam 1 s =
      let u : ℝ := s - 8 * (Int.floor (s / 8) : ℝ)
      if u < 2 then (1, -1 + u)
      else if u < 4 then (3 - u, 1)
      else if u < 6 then (-1, 5 - u)
      else (-7 + u, -1) := by
    intro s
    unfold sqPerimParam
    dsimp only
    norm_num

  have hSqAdd8 : ∀ s : ℝ, sqPerimParam 1 (s + 8) = sqPerimParam 1 s := by
    intro s
    rw [hSq1 (s + 8), hSq1 s]
    dsimp only
    have hdiv : (s + 8) / 8 = s / 8 + 1 := by ring
    have hrem : (s + 8) - 8 * (Int.floor ((s + 8) / 8) : ℝ) =
        s - 8 * (Int.floor (s / 8) : ℝ) := by
      rw [hdiv, Int.floor_add_one]
      push_cast
      ring
    rw [hrem]

  have hParamIco : ∀ s : ℝ, 0 ≤ s → s < 8 →
      sqPerimParam 1 s =
        if s < 2 then (1, -1 + s)
        else if s < 4 then (3 - s, 1)
        else if s < 6 then (-1, 5 - s)
        else (-7 + s, -1) := by
    intro s hs0 hs8
    rw [hSq1 s]
    dsimp only
    have hfl : Int.floor (s / 8) = 0 := by
      rw [Int.floor_eq_iff]
      norm_num
      exact ⟨by linarith, by linarith⟩
    have hrem : s - 8 * (Int.floor (s / 8) : ℝ) = s := by
      rw [hfl]
      norm_num
    rw [hrem]

  have hCoord1 : ∀ w₁ w₂ : ℝ, max (|w₁|) (|w₂|) = 1 →
      (sqPerimCoord w₁ w₂).2 =
        if w₁ = 1 ∧ w₂ < 1 then 1 + w₂
        else if w₂ = 1 ∧ -1 < w₁ then 3 - w₁
        else if w₁ = -1 ∧ -1 < w₂ then 5 - w₂
        else 7 + w₁ := by
    intro w₁ w₂ hmax
    unfold sqPerimCoord
    dsimp only
    rw [hmax]
    have h1ne0 : ¬ ((1 : ℝ) = 0) := one_ne_zero
    simp only [h1ne0, ↓reduceIte, mul_one]
    split_ifs <;> rfl

  have hLeftInv : ∀ s : ℝ, 0 ≤ s → s < 8 → perimCoord1 (sqPerimParam 1 s) = s := by
    intro s hs0 hs8
    dsimp only [perimCoord1]
    rw [hParamIco s hs0 hs8]
    by_cases h2 : s < 2
    · rw [if_pos h2]
      have hmax : max (|(1 : ℝ)|) (|-1 + s|) = 1 := by
        rw [abs_one, max_eq_left]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [hCoord1 1 (-1 + s) hmax]
      have hc1 : (1 : ℝ) = 1 ∧ -1 + s < 1 := ⟨rfl, by linarith⟩
      rw [if_pos hc1]
      ring
    · rw [if_neg h2]
      by_cases h4 : s < 4
      · rw [if_pos h4]
        have hmax : max (|3 - s|) (|(1 : ℝ)|) = 1 := by
          rw [abs_one, max_eq_right]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        rw [hCoord1 (3 - s) 1 hmax]
        have hc1 : ¬ (3 - s = 1 ∧ (1 : ℝ) < 1) := by intro h; linarith [h.2]
        have hc2 : (1 : ℝ) = 1 ∧ -1 < 3 - s := ⟨rfl, by linarith⟩
        rw [if_neg hc1, if_pos hc2]
        ring
      · rw [if_neg h4]
        by_cases h6 : s < 6
        · rw [if_pos h6]
          have hmax : max (|(-1 : ℝ)|) (|5 - s|) = 1 := by
            have habs1 : |(-1 : ℝ)| = 1 := by norm_num
            rw [habs1, max_eq_left]
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          rw [hCoord1 (-1) (5 - s) hmax]
          have hc1 : ¬ ((-1 : ℝ) = 1 ∧ 5 - s < 1) := by norm_num
          have hc2 : ¬ (5 - s = 1 ∧ (-1 : ℝ) < -1) := by intro h; linarith [h.2]
          have hc3 : (-1 : ℝ) = -1 ∧ -1 < 5 - s := ⟨rfl, by linarith⟩
          rw [if_neg hc1, if_neg hc2, if_pos hc3]
          ring
        · rw [if_neg h6]
          have hmax : max (|-7 + s|) (|(-1 : ℝ)|) = 1 := by
            have habs1 : |(-1 : ℝ)| = 1 := by norm_num
            rw [habs1, max_eq_right]
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          rw [hCoord1 (-7 + s) (-1) hmax]
          have hc1 : ¬ (-7 + s = 1 ∧ (-1 : ℝ) < 1) := by intro h; linarith [h.1]
          have hc2 : ¬ ((-1 : ℝ) = 1 ∧ -1 < -7 + s) := by norm_num
          have hc3 : ¬ (-7 + s = -1 ∧ (-1 : ℝ) < -1) := by intro h; linarith [h.2]
          rw [if_neg hc1, if_neg hc2, if_neg hc3]
          ring

  have hRightInv : ∀ p : ℝ × ℝ, max (|p.1|) (|p.2|) = 1 →
      0 ≤ perimCoord1 p ∧ perimCoord1 p < 8 ∧ sqPerimParam 1 (perimCoord1 p) = p := by
    intro p hmax
    have hp1_abs : |p.1| ≤ 1 := le_trans (le_max_left _ _) (le_of_eq hmax)
    have hp2_abs : |p.2| ≤ 1 := le_trans (le_max_right _ _) (le_of_eq hmax)
    rcases abs_le.mp hp1_abs with ⟨hp1_lo, hp1_hi⟩
    rcases abs_le.mp hp2_abs with ⟨hp2_lo, hp2_hi⟩
    have hEdge : (p.1 = 1 ∨ p.1 = -1) ∨ (p.2 = 1 ∨ p.2 = -1) := by
      rcases max_choice (|p.1|) (|p.2|) with hm1 | hm2
      · left
        exact (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (hm1.symm.trans hmax)
      · right
        exact (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (hm2.symm.trans hmax)
    have hC := hCoord1 p.1 p.2 hmax
    change 0 ≤ (sqPerimCoord p.1 p.2).2 ∧ (sqPerimCoord p.1 p.2).2 < 8 ∧
      sqPerimParam 1 (sqPerimCoord p.1 p.2).2 = p
    rw [hC]
    by_cases hB1 : p.1 = 1 ∧ p.2 < 1
    · rw [if_pos hB1]
      have hu0 : 0 ≤ 1 + p.2 := by linarith
      have hu2 : 1 + p.2 < 2 := by linarith
      have hu8 : 1 + p.2 < 8 := by linarith
      refine ⟨hu0, hu8, ?_⟩
      rw [hParamIco (1 + p.2) hu0 hu8, if_pos hu2]
      exact Prod.ext hB1.1.symm (by ring)
    · rw [if_neg hB1]
      by_cases hB2 : p.2 = 1 ∧ -1 < p.1
      · rw [if_pos hB2]
        have hu0 : 0 ≤ 3 - p.1 := by linarith
        have hnot2 : ¬ (3 - p.1 < 2) := by linarith
        have hu4 : 3 - p.1 < 4 := by linarith [hB2.2]
        have hu8 : 3 - p.1 < 8 := by linarith
        refine ⟨hu0, hu8, ?_⟩
        rw [hParamIco (3 - p.1) hu0 hu8, if_neg hnot2, if_pos hu4]
        exact Prod.ext (by ring) hB2.1.symm
      · rw [if_neg hB2]
        by_cases hB3 : p.1 = -1 ∧ -1 < p.2
        · rw [if_pos hB3]
          have hu0 : 0 ≤ 5 - p.2 := by linarith
          have hnot2 : ¬ (5 - p.2 < 2) := by linarith
          have hnot4 : ¬ (5 - p.2 < 4) := by linarith
          have hu6 : 5 - p.2 < 6 := by linarith [hB3.2]
          have hu8 : 5 - p.2 < 8 := by linarith
          refine ⟨hu0, hu8, ?_⟩
          rw [hParamIco (5 - p.2) hu0 hu8, if_neg hnot2, if_neg hnot4, if_pos hu6]
          exact Prod.ext hB3.1.symm (by ring)
        · rw [if_neg hB3]
          have hp1_lt1 : p.1 < 1 := by
            rcases lt_or_eq_of_le hp1_hi with hlt | heq
            · exact hlt
            · exfalso
              rcases lt_or_eq_of_le hp2_hi with hp2_lt | hp2_eq
              · exact hB1 ⟨heq, hp2_lt⟩
              · exact hB2 ⟨hp2_eq, by linarith⟩
          have hp2_ne1 : p.2 ≠ 1 := by
            intro hp2_eq
            rcases lt_or_eq_of_le hp1_lo with hp1_gt | hp1_eq
            · exact hB2 ⟨hp2_eq, hp1_gt⟩
            · exact hB3 ⟨hp1_eq.symm, by linarith⟩
          have hp2_eq_neg1 : p.2 = -1 := by
            rcases hEdge with (h1 | h1) | (h2 | h2)
            · linarith
            · rcases lt_or_eq_of_le hp2_lo with hp2_gt | hp2_eq
              · exact absurd ⟨h1, hp2_gt⟩ hB3
              · exact hp2_eq.symm
            · exact absurd h2 hp2_ne1
            · exact h2
          have hu0 : 0 ≤ 7 + p.1 := by linarith
          have hnot2 : ¬ (7 + p.1 < 2) := by linarith
          have hnot4 : ¬ (7 + p.1 < 4) := by linarith
          have hnot6 : ¬ (7 + p.1 < 6) := by linarith
          have hu8 : 7 + p.1 < 8 := by linarith
          refine ⟨hu0, hu8, ?_⟩
          rw [hParamIco (7 + p.1) hu0 hu8, if_neg hnot2, if_neg hnot4, if_neg hnot6]
          exact Prod.ext (by ring) hp2_eq_neg1.symm

  have hLift : ∀ p q : ℝ × ℝ,
      max (|p.1|) (|p.2|) = 1 →
      max (|q.1|) (|q.2|) = 1 →
      p ≠ q →
      ∃ u₀ u₁ : ℝ,
        0 ≤ u₀ ∧ u₀ < 8 ∧ u₀ < u₁ ∧ u₁ < u₀ + 8 ∧
        sqPerimParam 1 u₀ = p ∧
        sqPerimParam 1 u₁ = q ∧
        u₁ - u₀ = ccwDist p q := by
    intro p q hp hq hpq
    obtain ⟨hu₀0, hu₀8, hp_eq⟩ := hRightInv p hp
    obtain ⟨hv0, hv8, hq_eq⟩ := hRightInv q hq
    let u₀ := perimCoord1 p
    let v := perimCoord1 q
    have hv_ne : v ≠ u₀ := by
      intro heq
      apply hpq
      rw [← hp_eq, ← hq_eq]
      exact congrArg (sqPerimParam 1) heq.symm
    by_cases hle : v ≤ u₀
    · have hlt : v < u₀ := lt_of_le_of_ne hle hv_ne
      refine ⟨u₀, v + 8, hu₀0, hu₀8, by linarith, by linarith, hp_eq, ?_, ?_⟩
      · rw [hSqAdd8 v]
        exact hq_eq
      · change (v + 8) - u₀ = (if v ≤ u₀ then v + 8 else v) - u₀
        rw [if_pos hle]
    · refine ⟨u₀, v, hu₀0, hu₀8, by linarith, by linarith, hp_eq, hq_eq, ?_⟩
      change v - u₀ = (if v ≤ u₀ then v + 8 else v) - u₀
      rw [if_neg hle]

  have hLeftInv16 : ∀ x : ℝ, 8 ≤ x → x < 16 → perimCoord1 (sqPerimParam 1 x) = x - 8 := by
    intro x hx8 hx16
    have hsq : sqPerimParam 1 x = sqPerimParam 1 (x - 8) :=
      (congrArg (sqPerimParam 1) (by ring : x = (x - 8) + 8)).trans (hSqAdd8 (x - 8))
    rw [hsq]
    exact hLeftInv (x - 8) (by linarith) (by linarith)

  have hSubDist : ∀ v₀ v₁ : ℝ, 0 ≤ v₀ → v₀ < v₁ → v₁ < v₀ + 8 → v₁ < 16 →
      ccwDist (sqPerimParam 1 v₀) (sqPerimParam 1 v₁) = v₁ - v₀ := by
    intro v₀ v₁ hv₀0 hv₀1 hv₁_add hv₁16
    dsimp only [ccwDist]
    by_cases hv₁8 : v₁ < 8
    · rw [hLeftInv v₀ hv₀0 (by linarith), hLeftInv v₁ (by linarith) hv₁8]
      have hnot : ¬ (v₁ ≤ v₀) := by linarith
      simp only [hnot, ↓reduceIte]
    · by_cases hv₀8 : 8 ≤ v₀
      · rw [hLeftInv16 v₀ hv₀8 (by linarith), hLeftInv16 v₁ (by linarith) hv₁16]
        have hnot : ¬ (v₁ - 8 ≤ v₀ - 8) := by linarith
        simp only [hnot, ↓reduceIte]
        ring
      · rw [hLeftInv v₀ hv₀0 (by linarith), hLeftInv16 v₁ (by linarith) hv₁16]
        have hle : v₁ - 8 ≤ v₀ := by linarith
        simp only [hle, ↓reduceIte]
        ring

  have hSubLt : ∀ u₀ u₁ : ℝ, 0 ≤ u₀ → u₀ < 8 → u₀ < u₁ → u₁ < u₀ + 8 →
      ∀ p q : ℝ × ℝ, p ≠ q →
        p ∈ sqPerimParam 1 '' Set.Ioo u₀ u₁ →
        q ∈ sqPerimParam 1 '' Set.Ioo u₀ u₁ →
        ccwDist p q < u₁ - u₀ ∨ ccwDist q p < u₁ - u₀ := by
    intro u₀ u₁ hu₀0 hu₀8 hu₀1 hu₁_add p q hpq hp_in hq_in
    rcases hp_in with ⟨s_p, ⟨hsp_lo, hsp_hi⟩, rfl⟩
    rcases hq_in with ⟨s_q, ⟨hsq_lo, hsq_hi⟩, rfl⟩
    have hne_s : s_p ≠ s_q := fun heq => hpq (by rw [heq])
    rcases lt_or_gt_of_ne hne_s with hlt | hgt
    · left
      rw [hSubDist s_p s_q (by linarith) hlt (by linarith) (by linarith)]
      linarith
    · right
      rw [hSubDist s_q s_p (by linarith) hgt (by linarith) (by linarith)]
      linarith

  have hEnds : ∀ B : List (ℝ × ℝ), IsProperSimpleArc2D B →
      0 < B.length ∧
      ∀ h0 : 0 < B.length,
        max (|(B[0]'h0).1|) (|(B[0]'h0).2|) = 1 ∧
        max (|(B[B.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one)).1|)
            (|(B[B.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one)).2|) = 1 ∧
        B[0]'h0 ≠ B[B.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) := by
    intro B hB
    have hLen2 : 2 ≤ B.length := hB.1
    have hNodup : B.Nodup := hB.2.1
    have hBdryIff := hB.2.2.2.2.2
    refine ⟨by omega, fun h0 => ?_⟩
    have hMem0 : B[0]'h0 ∈ polyArcSet2D B := by
      unfold polyArcSet2D
      refine Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, ?_⟩
      exact left_mem_segment ℝ _ _
    have hMemL : B[B.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) ∈ polyArcSet2D B := by
      unfold polyArcSet2D
      refine Set.mem_iUnion.mpr ⟨⟨B.length - 2, by omega⟩, ?_⟩
      have hseg := right_mem_segment ℝ (B[B.length - 2]'(by omega)) (B[B.length - 2 + 1]'(by omega))
      have hk : B.length - 2 + 1 = B.length - 1 := by omega
      dsimp only
      simpa only [hk] using hseg
    have hMax0 : max (|(B[0]'h0).1|) (|(B[0]'h0).2|) = 1 :=
      (hBdryIff _ hMem0).mpr ⟨h0, Or.inl rfl⟩
    have hMaxL : max (|(B[B.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one)).1|)
        (|(B[B.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one)).2|) = 1 :=
      (hBdryIff _ hMemL).mpr ⟨h0, Or.inr rfl⟩
    have hNeEnds : B[0]'h0 ≠ B[B.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) := by
      intro heq
      have hinj : 0 = B.length - 1 := (hNodup.getElem_inj_iff).mp heq
      omega
    exact ⟨hMax0, hMaxL, hNeEnds⟩

  have hRev : ∀ (L : List (ℝ × ℝ)) (h0 : 0 < L.length) (h0r : 0 < L.reverse.length),
      L.reverse[0]'h0r = L[L.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) ∧
      L.reverse[L.reverse.length - 1]'(Nat.sub_lt h0r Nat.zero_lt_one) = L[0]'h0 := by
    intro L h0 h0r
    constructor
    · rw [List.getElem_reverse]
      simp only [Nat.sub_zero]
    · rw [List.getElem_reverse]
      have hk : L.length - 1 - (L.reverse.length - 1) = 0 := by
        rw [List.length_reverse]
        omega
      simp only [hk]

  have hPairDisj : ∀ (L : List (List (ℝ × ℝ) × List (ℝ × ℝ))),
      List.Pairwise Disjoint (L.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2])) →
      (∀ idx : Fin L.length,
        Disjoint (polyArcSet2D (L[idx.val]'idx.isLt).1)
                 (polyArcSet2D (L[idx.val]'idx.isLt).2)) ∧
      (∀ idx₁ idx₂ : Fin L.length, idx₁ ≠ idx₂ →
        ∀ A B : List (ℝ × ℝ),
          (A = (L[idx₁.val]'idx₁.isLt).1 ∨ A = (L[idx₁.val]'idx₁.isLt).2) →
          (B = (L[idx₂.val]'idx₂.isLt).1 ∨ B = (L[idx₂.val]'idx₂.isLt).2) →
          Disjoint (polyArcSet2D A) (polyArcSet2D B)) := by
    intro L
    induction L with
    | nil =>
      intro _
      exact ⟨fun idx => Fin.elim0 idx, fun idx₁ => Fin.elim0 idx₁⟩
    | cons P rest ih =>
      intro hPW
      rw [List.flatMap_cons] at hPW
      change List.Pairwise Disjoint
        (polyArcSet2D P.1 :: polyArcSet2D P.2 ::
          rest.flatMap (fun Q => [polyArcSet2D Q.1, polyArcSet2D Q.2])) at hPW
      obtain ⟨hP1, hPW1⟩ := List.pairwise_cons.mp hPW
      obtain ⟨hP2, hRest⟩ := List.pairwise_cons.mp hPW1
      obtain ⟨ihSame, ihDiff⟩ := ih hRest
      have hMemRest : ∀ (k : Fin rest.length) (C : List (ℝ × ℝ)),
          (C = (rest[k.val]'k.isLt).1 ∨ C = (rest[k.val]'k.isLt).2) →
          polyArcSet2D C ∈ rest.flatMap (fun Q => [polyArcSet2D Q.1, polyArcSet2D Q.2]) := by
        intro k C hC
        refine List.mem_flatMap.mpr ⟨rest[k.val]'k.isLt, List.getElem_mem _, ?_⟩
        rcases hC with rfl | rfl <;> simp
      refine ⟨?_, ?_⟩
      · intro idx
        cases idx using Fin.cases with
        | zero =>
          exact hP1 (polyArcSet2D P.2) (by simp)
        | succ k =>
          exact ihSame k
      · intro idx₁ idx₂ hNeIdx A B hA hB
        cases idx₁ using Fin.cases with
        | zero =>
          cases idx₂ using Fin.cases with
          | zero => exact absurd rfl hNeIdx
          | succ k₂ =>
            have hMemB := hMemRest k₂ B hB
            rcases hA with rfl | rfl
            · exact hP1 _ (by simp [hMemB])
            · exact hP2 _ hMemB
        | succ k₁ =>
          cases idx₂ using Fin.cases with
          | zero =>
            have hMemA := hMemRest k₁ A hA
            rcases hB with rfl | rfl
            · exact (hP1 _ (by simp [hMemA])).symm
            · exact (hP2 _ hMemA).symm
          | succ k₂ =>
            have hkNe : k₁ ≠ k₂ := fun h => hNeIdx (congrArg Fin.succ h)
            exact ihDiff k₁ k₂ hkNe A B hA hB

  obtain ⟨hSameDisj, hDiffDisj⟩ := hPairDisj arcPairs hDisj
  have hn_pos : 0 < arcPairs.length := List.length_pos_of_ne_nil hNe
  let baseArc (idx : Fin arcPairs.length) (side : Bool) : List (ℝ × ℝ) :=
    if side then (arcPairs[idx.val]'idx.isLt).2 else (arcPairs[idx.val]'idx.isLt).1
  have hBaseProp : ∀ idx side, IsProperSimpleArc2D (baseArc idx side) := by
    intro idx side
    have hP := hProper (arcPairs[idx.val]'idx.isLt) (List.getElem_mem _)
    cases side
    · exact hP.1
    · exact hP.2
  have hLenBase : ∀ idx side, 0 < (baseArc idx side).length :=
    fun idx side => (hEnds _ (hBaseProp idx side)).1

  let startPt (α : Fin arcPairs.length × Bool × Bool) : ℝ × ℝ :=
    let B := baseArc α.1 α.2.1
    let h0 := hLenBase α.1 α.2.1
    if α.2.2 then B[B.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) else B[0]'h0
  let endPt (α : Fin arcPairs.length × Bool × Bool) : ℝ × ℝ :=
    let B := baseArc α.1 α.2.1
    let h0 := hLenBase α.1 α.2.1
    if α.2.2 then B[0]'h0 else B[B.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one)

  have hCandBdry : ∀ α : Fin arcPairs.length × Bool × Bool,
      max (|(startPt α).1|) (|(startPt α).2|) = 1 ∧
      max (|(endPt α).1|) (|(endPt α).2|) = 1 ∧
      startPt α ≠ endPt α := by
    rintro ⟨idx, side, rev⟩
    obtain ⟨hm0, hmL, hne⟩ := (hEnds _ (hBaseProp idx side)).2 (hLenBase idx side)
    cases rev
    · exact ⟨hm0, hmL, hne⟩
    · exact ⟨hmL, hm0, hne.symm⟩

  let s_univ : Finset (Fin arcPairs.length × Bool × Bool) := Finset.univ
  have hUnivNe : s_univ.Nonempty := ⟨(⟨0, hn_pos⟩, false, false), Finset.mem_univ _⟩
  obtain ⟨α_star, _, hMin⟩ :=
    Finset.exists_min_image s_univ (fun α => ccwDist (startPt α) (endPt α)) hUnivNe
  rcases α_star with ⟨idx_star, side_star, rev_star⟩

  let A₁ : List (ℝ × ℝ) := baseArc idx_star side_star
  let A₂ : List (ℝ × ℝ) := baseArc idx_star (!side_star)
  let A₁_dir : List (ℝ × ℝ) := if rev_star then A₁.reverse else A₁

  obtain ⟨hStBdry, hEnBdry, hStNeEn⟩ := hCandBdry (idx_star, side_star, rev_star)
  obtain ⟨u_a1, u_b1, hu0, hu8, hub, hub8, hua_eq, hub_eq, hDist_star⟩ :=
    hLift (startPt (idx_star, side_star, rev_star)) (endPt (idx_star, side_star, rev_star))
      hStBdry hEnBdry hStNeEn

  refine ⟨idx_star, A₁, A₂, A₁_dir, u_a1, u_b1,
    ?_, hBaseProp idx_star side_star, hBaseProp idx_star (!side_star),
    ?_, hu0, hu8, hub, hub8, ?_, ?_, ?_, ?_⟩
  · cases side_star
    · left; exact Prod.ext rfl rfl
    · right; exact Prod.ext rfl rfl
  · cases rev_star
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro h0_dir
    cases rev_star
    · dsimp only [A₁_dir, startPt, endPt] at h0_dir hua_eq hub_eq ⊢
      exact ⟨hua_eq.symm, hub_eq.symm⟩
    · dsimp only [A₁_dir, startPt, endPt] at h0_dir hua_eq hub_eq ⊢
      obtain ⟨hRev0, hRevL⟩ := hRev A₁ (hLenBase idx_star side_star) h0_dir
      exact ⟨hRev0.trans hua_eq.symm, hRevL.trans hub_eq.symm⟩
  · cases side_star
    · exact (hSameDisj idx_star).symm
    · exact hSameDisj idx_star
  · intro idx hNeIdx B hB_mem
    have hPropB : IsProperSimpleArc2D B := by
      have hP := hProper (arcPairs[idx.val]'idx.isLt) (List.getElem_mem _)
      rcases hB_mem with rfl | rfl
      · exact hP.1
      · exact hP.2
    have hA1_mem : A₁ = (arcPairs[idx_star.val]'idx_star.isLt).1 ∨
        A₁ = (arcPairs[idx_star.val]'idx_star.isLt).2 := by
      cases side_star
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hA2_mem : A₂ = (arcPairs[idx_star.val]'idx_star.isLt).1 ∨
        A₂ = (arcPairs[idx_star.val]'idx_star.isLt).2 := by
      cases side_star
      · exact Or.inr rfl
      · exact Or.inl rfl
    exact ⟨hPropB,
      hDiffDisj idx idx_star hNeIdx B A₁ hB_mem hA1_mem,
      hDiffDisj idx idx_star hNeIdx B A₂ hB_mem hA2_mem⟩
  · intro B hB_src
    rintro ⟨h0B, hB0_in, hBL_in⟩
    have hB_realize : ∃ (idx_B : Fin arcPairs.length) (side_B : Bool),
        B = baseArc idx_B side_B := by
      rcases hB_src with rfl | ⟨idx, _, hB_mem⟩
      · exact ⟨idx_star, !side_star, rfl⟩
      · rcases hB_mem with rfl | rfl
        · exact ⟨idx, false, rfl⟩
        · exact ⟨idx, true, rfl⟩
    rcases hB_realize with ⟨idx_B, side_B, rfl⟩
    obtain ⟨_, _, hNeEndsB⟩ := (hEnds _ (hBaseProp idx_B side_B)).2 h0B
    rcases hSubLt u_a1 u_b1 hu0 hu8 hub hub8 _ _ hNeEndsB hB0_in hBL_in with hLtFwd | hLtRev
    · have hLe :
          ccwDist (startPt (idx_star, side_star, rev_star))
                  (endPt (idx_star, side_star, rev_star)) ≤
          ccwDist ((baseArc idx_B side_B)[0]'h0B)
                  ((baseArc idx_B side_B)[(baseArc idx_B side_B).length - 1]'(Nat.sub_lt h0B Nat.zero_lt_one)) :=
        hMin (idx_B, side_B, false) (Finset.mem_univ _)
      linarith
    · have hLe :
          ccwDist (startPt (idx_star, side_star, rev_star))
                  (endPt (idx_star, side_star, rev_star)) ≤
          ccwDist ((baseArc idx_B side_B)[(baseArc idx_B side_B).length - 1]'(Nat.sub_lt h0B Nat.zero_lt_one))
                  ((baseArc idx_B side_B)[0]'h0B) :=
        hMin (idx_B, side_B, true) (Finset.mem_univ _)
      linarith


theorem binary_polygon_winding_split (hWind : WindingEngineSpec)
    (hMeisters : MeistersParabolaProp)
    (Q₁ Q₂ A : List (ℝ × ℝ))
    (D₀ E₀ : Set (ℝ × ℝ))
    (w₀ : ℝ × ℝ → ℤ)
    (hSimp₁ : IsSimplePoly2D Q₁)
    (hSimp₂ : IsSimplePoly2D Q₂)
    (hSubSq₁ : polyEdgeSet2D Q₁ ⊆ closedSquare2 1)
    (hSubSq₂ : polyEdgeSet2D Q₂ ⊆ closedSquare2 1)
    (hPropA : IsProperSimpleArc2D A)
    (hD₀Sq : D₀ ⊆ closedSquare2 1)
    (hE₀SubD₀ : E₀ ⊆ D₀)
    (hAmbW : ∀ x ∈ closedSquare2 1 \ E₀, (x ∈ D₀ ↔ w₀ x = 1) ∧ (w₀ x = 0 ∨ w₀ x = 1))
    (hASubD₀ : polyArcSet2D A ⊆ D₀)
    (hASubE : polyArcSet2D A ⊆ polyEdgeSet2D Q₁ ∩ polyEdgeSet2D Q₂)
    (hIntE₁ : polyEdgeSet2D Q₁ \ {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1} ⊆ polyArcSet2D A ∪ E₀)
    (hIntE₂ : polyEdgeSet2D Q₂ \ {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1} ⊆ polyArcSet2D A ∪ E₀)
    (hBdryUnion :
      (polyEdgeSet2D Q₁ ∩ {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1}) ∪
      (polyEdgeSet2D Q₂ ∩ {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1}) =
      D₀ ∩ {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1})
    (hBdryInter :
      (polyEdgeSet2D Q₁ ∩ {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1}) ∩
      (polyEdgeSet2D Q₂ ∩ {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1}) ⊆ polyArcSet2D A)
    (hE₀SubU : E₀ ⊆ polyEdgeSet2D Q₁ ∪ polyEdgeSet2D Q₂)
    (hE₀Avoid₁ : ∀ z ∈ E₀ \ {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1},
      z ∉ polyEdgeSet2D Q₁ ∧ wRay Q₁ z = 0)
    (hDirEdge : ∀ h1 : 1 < A.length, ∃ idx : Fin Q₁.length,
      Q₁[idx.val]'idx.isLt = A[0]'(Nat.zero_lt_of_lt h1) ∧
      Q₁[(idx.val + 1) % Q₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)) = A[1]'h1)
    (hMidBall : ∀ (h0 : 0 < A.length) (h1 : 1 < A.length),
      let mid := (1 / 2 : ℝ) • (A[0]'h0) + (1 / 2 : ℝ) • (A[1]'h1)
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x ∈ Metric.ball mid r₀,
        |x.1| < 1 ∧ |x.2| < 1 ∧ x ∉ E₀ ∧ w₀ x = 1)
    (hWSum : ∀ x : ℝ × ℝ, wRay Q₁ x + wRay Q₂ x = w₀ x) :
    ∃ tris₁ tris₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      let D₁ := ⋃ t ∈ tris₁, triHull2D t
      let D₂ := ⋃ t ∈ tris₂, triHull2D t
      PolyTriangulationData Q₁ 1 tris₁ ∧
      PolyTriangulationData Q₂ 1 tris₂ ∧
      D₁ ∪ D₂ = D₀ ∧
      D₁ ∩ D₂ = polyArcSet2D A ∧
      Disjoint (E₀ \ {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1}) D₁ :=
by
  let bdrySq : Set (ℝ × ℝ) := {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1}
  have hConvSq : Convex ℝ (closedSquare2 1) := by
    intro p hp q hq a b ha hb hab
    rcases abs_le.mp hp.1 with ⟨hp1_lo, hp1_hi⟩
    rcases abs_le.mp hp.2 with ⟨hp2_lo, hp2_hi⟩
    rcases abs_le.mp hq.1 with ⟨hq1_lo, hq1_hi⟩
    rcases abs_le.mp hq.2 with ⟨hq2_lo, hq2_hi⟩
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
    · change -(1 : ℝ) ≤ a * p.1 + b * q.1; nlinarith
    · change a * p.1 + b * q.1 ≤ 1; nlinarith
    · change -(1 : ℝ) ≤ a * p.2 + b * q.2; nlinarith
    · change a * p.2 + b * q.2 ≤ 1; nlinarith
  have hVertEdge : ∀ (Q : List (ℝ × ℝ)) (v : ℝ × ℝ), v ∈ Q → v ∈ polyEdgeSet2D Q := by
    intro Q v hv
    rcases List.mem_iff_getElem.mp hv with ⟨i, hi, rfl⟩
    have hpos : 0 < Q.length := Nat.zero_lt_of_lt hi
    unfold polyEdgeSet2D
    rw [Set.mem_iUnion]
    exact ⟨⟨i, hi⟩, left_mem_segment ℝ (Q[i]'hi) (Q[(i + 1) % Q.length]'(Nat.mod_lt _ hpos))⟩
  have hHullSubSq : ∀ (Q : List (ℝ × ℝ)) (ε : ℤ)
      (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      polyEdgeSet2D Q ⊆ closedSquare2 1 →
      PolyTriangulationData Q ε tris →
      (⋃ t ∈ tris, triHull2D t) ⊆ closedSquare2 1 := by
    intro Q ε tris hSubSq hPT
    refine Set.iUnion₂_subset fun t ht => convexHull_min ?_ hConvSq
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    have htQ := hPT.2.1 t ht
    have hpQ : p ∈ Q := by
      rcases hp with rfl | rfl | rfl
      · exact htQ.1
      · exact htQ.2.1
      · exact htQ.2.2.1
    exact hSubSq (hVertEdge Q p hpQ)

  have hOutZero : ∀ (Q : List (ℝ × ℝ)),
      polyEdgeSet2D Q ⊆ closedSquare2 1 →
      ∀ y : ℝ × ℝ, 1 < |y.2| → wRay Q y = 0 := by
    intro Q hSubSq y hy
    unfold wRay
    refine List.sum_eq_zero fun c hc => ?_
    rcases List.mem_map.mp hc with ⟨i, _, rfl⟩
    let a := Q[i.val]'i.isLt
    let b := Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    have haSq : a ∈ closedSquare2 1 := hSubSq (hVertEdge Q a (List.getElem_mem _))
    have hbSq : b ∈ closedSquare2 1 := hSubSq (hVertEdge Q b (List.getElem_mem _))
    rcases abs_le.mp haSq.2 with ⟨ha_lo, ha_hi⟩
    rcases abs_le.mp hbSq.2 with ⟨hb_lo, hb_hi⟩
    have hN1 : ¬ (a.2 ≤ y.2 ∧ y.2 < b.2) := by
      rintro ⟨h1, h2⟩
      rcases lt_abs.mp hy with hy_pos | hy_neg <;> linarith
    have hN2 : ¬ (b.2 ≤ y.2 ∧ y.2 < a.2) := by
      rintro ⟨h1, h2⟩
      rcases lt_abs.mp hy with hy_pos | hy_neg <;> linarith
    change edgeCrossInt a b y = 0
    unfold edgeCrossInt
    simp only [hN1, hN2, ↓reduceIte]

  have hBdryWZero : ∀ (Q : List (ℝ × ℝ)),
      3 ≤ Q.length →
      polyEdgeSet2D Q ⊆ closedSquare2 1 →
      ∀ x ∈ bdrySq, x ∉ polyEdgeSet2D Q → wRay Q x = 0 := by
    intro Q hLen3 hSubSq x hxBdry hxNotQ
    have hxMax : max (|x.1|) (|x.2|) = 1 := hxBdry
    let y₁ : ℝ × ℝ := (2 * x.1, 2 * x.2)
    have hDisj₁ : Disjoint (segment ℝ x y₁) (polyEdgeSet2D Q) := by
      rw [Set.disjoint_left]
      intro z hzSeg hzQ
      rw [segment_eq_image] at hzSeg
      rcases hzSeg with ⟨θ, ⟨hθ0, _⟩, hzeq⟩
      by_cases hθ_zero : θ = 0
      · have hz_eq : z = x := by
          rw [← hzeq, hθ_zero]
          simp
        rw [hz_eq] at hzQ
        exact hxNotQ hzQ
      · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθ_zero)
        have h1θ_nonneg : 0 ≤ 1 + θ := by linarith
        have hzSq : z ∈ closedSquare2 1 := hSubSq hzQ
        have hz_le : max (|z.1|) (|z.2|) ≤ 1 := max_le hzSq.1 hzSq.2
        have hz1 : z.1 = (1 + θ) * x.1 := by
          rw [← hzeq]
          change (1 - θ) * x.1 + θ * (2 * x.1) = (1 + θ) * x.1
          ring
        have hz2 : z.2 = (1 + θ) * x.2 := by
          rw [← hzeq]
          change (1 - θ) * x.2 + θ * (2 * x.2) = (1 + θ) * x.2
          ring
        have hz_max : max (|z.1|) (|z.2|) = 1 + θ := by
          rw [hz1, hz2, abs_mul, abs_mul, abs_of_nonneg h1θ_nonneg,
            ← mul_max_of_nonneg _ _ h1θ_nonneg, hxMax, mul_one]
        linarith
    have hw₁ : wRay Q x = wRay Q y₁ :=
      hWind.2.2.1 Q hLen3 (segment ℝ x y₁) (convex_segment x y₁).isPreconnected hDisj₁
        x (left_mem_segment ℝ x y₁) y₁ (right_mem_segment ℝ x y₁)
    rcases max_eq_iff.mp hxMax with ⟨hx1, _⟩ | ⟨hx2, _⟩
    · let y₂ : ℝ × ℝ := (2 * x.1, 2)
      have hDisj₂ : Disjoint (segment ℝ y₁ y₂) (polyEdgeSet2D Q) := by
        rw [Set.disjoint_left]
        intro z hzSeg hzQ
        rw [segment_eq_image] at hzSeg
        rcases hzSeg with ⟨θ, _, hzeq⟩
        have hzSq : z ∈ closedSquare2 1 := hSubSq hzQ
        have hz1_le : |z.1| ≤ 1 := hzSq.1
        have hz1_eq : z.1 = 2 * x.1 := by
          rw [← hzeq]
          change (1 - θ) * (2 * x.1) + θ * (2 * x.1) = 2 * x.1
          ring
        have hz1_abs : |z.1| = 2 := by
          rw [hz1_eq, abs_mul, hx1]
          norm_num
        linarith
      have hw₂ : wRay Q y₁ = wRay Q y₂ :=
        hWind.2.2.1 Q hLen3 (segment ℝ y₁ y₂) (convex_segment y₁ y₂).isPreconnected hDisj₂
          y₁ (left_mem_segment ℝ y₁ y₂) y₂ (right_mem_segment ℝ y₁ y₂)
      have hy₂_out : 1 < |y₂.2| := by
        change 1 < |(2 : ℝ)|
        norm_num
      rw [hw₁, hw₂, hOutZero Q hSubSq y₂ hy₂_out]
    · have hy₁_out : 1 < |y₁.2| := by
        change 1 < |2 * x.2|
        rw [abs_mul, hx2]
        norm_num
      rw [hw₁, hOutZero Q hSubSq y₁ hy₁_out]

  have hHullBdry : ∀ (Q : List (ℝ × ℝ)) (ε : ℤ)
      (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      3 ≤ Q.length →
      polyEdgeSet2D Q ⊆ closedSquare2 1 →
      PolyTriangulationData Q ε tris →
      (⋃ t ∈ tris, triHull2D t) ∩ bdrySq = polyEdgeSet2D Q ∩ bdrySq := by
    intro Q ε tris hLen3 hSubSq hPT
    ext x
    constructor
    · rintro ⟨hxD, hxB⟩
      refine ⟨?_, hxB⟩
      by_contra hxNotQ
      have hw_eps : wRay Q x = ε := (hPT.2.2.2.2.1 x hxNotQ).1.mp hxD
      have hw_zero : wRay Q x = 0 := hBdryWZero Q hLen3 hSubSq x hxB hxNotQ
      rcases hPT.1 with h1 | hm1 <;> omega
    · rintro ⟨hxQ, hxB⟩
      exact ⟨hPT.2.2.2.1 hxQ, hxB⟩

  obtain ⟨ε₁, tris₁, hPT₁, _⟩ := hMeisters Q₁ hSimp₁
  obtain ⟨ε₂, tris₂, hPT₂, _⟩ := hMeisters Q₂ hSimp₂
  have h1 : 1 < A.length := by
    have h2 := hPropA.1
    omega
  let h0 : 0 < A.length := Nat.zero_lt_of_lt h1
  obtain ⟨idx, hQ₁_0, hQ₁_1⟩ := hDirEdge h1
  obtain ⟨r₀, hr₀, hBall⟩ := hMidBall h0 h1
  let aPt : ℝ × ℝ := A[0]'h0
  let bPt : ℝ × ℝ := A[1]'h1
  let mid : ℝ × ℝ := (1 / 2 : ℝ) • aPt + (1 / 2 : ℝ) • bPt
  let nL : ℝ × ℝ := (-(bPt.2 - aPt.2), bPt.1 - aPt.1)
  obtain ⟨δ₀, hδ₀, hJumpRaw⟩ := hWind.2.2.2.1 Q₁ hSimp₁ idx
  have hJump : ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      mid + δ • nL ∉ polyEdgeSet2D Q₁ ∧
      mid - δ • nL ∉ polyEdgeSet2D Q₁ ∧
      wRay Q₁ (mid + δ • nL) - wRay Q₁ (mid - δ • nL) = 1 := by
    simpa only [aPt, bPt, mid, nL, hQ₁_0, hQ₁_1] using hJumpRaw

  let Mn : ℝ := |nL.1| + |nL.2| + 1
  have hMn1 : 1 ≤ Mn := by
    dsimp only [Mn]
    linarith [abs_nonneg nL.1, abs_nonneg nL.2]
  have h2Mn_pos : 0 < 2 * Mn := by linarith
  let δ : ℝ := min (δ₀ / 2) (r₀ / (2 * Mn))
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (div_pos hr₀ h2Mn_pos)
  have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_2Mn : δ * (2 * Mn) ≤ r₀ := (le_div_iff₀ h2Mn_pos).mp (min_le_right _ _)
  have hδMn_pos : 0 < δ * Mn := mul_pos hδ_pos (by linarith)
  have hδMn_lt : δ * Mn < r₀ := by linarith
  have hδ_nL1 : δ * |nL.1| < r₀ := by
    have hle : |nL.1| ≤ Mn := by
      dsimp only [Mn]
      linarith [abs_nonneg nL.2]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (le_of_lt hδ_pos)) hδMn_lt
  have hδ_nL2 : δ * |nL.2| < r₀ := by
    have hle : |nL.2| ≤ Mn := by
      dsimp only [Mn]
      linarith [abs_nonneg nL.1]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (le_of_lt hδ_pos)) hδMn_lt

  let xp : ℝ × ℝ := mid + δ • nL
  let xm : ℝ × ℝ := mid - δ • nL
  have hxp_ball : xp ∈ Metric.ball mid r₀ := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hsub1 : xp.1 - mid.1 = δ * nL.1 := by
      change (mid.1 + δ * nL.1) - mid.1 = δ * nL.1
      ring
    have hsub2 : xp.2 - mid.2 = δ * nL.2 := by
      change (mid.2 + δ * nL.2) - mid.2 = δ * nL.2
      ring
    rw [hsub1, hsub2, abs_mul, abs_mul, abs_of_nonneg (le_of_lt hδ_pos)]
    exact max_lt hδ_nL1 hδ_nL2
  have hxm_ball : xm ∈ Metric.ball mid r₀ := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hsub1 : xm.1 - mid.1 = -(δ * nL.1) := by
      change (mid.1 - δ * nL.1) - mid.1 = -(δ * nL.1)
      ring
    have hsub2 : xm.2 - mid.2 = -(δ * nL.2) := by
      change (mid.2 - δ * nL.2) - mid.2 = -(δ * nL.2)
      ring
    rw [hsub1, hsub2, abs_neg, abs_neg, abs_mul, abs_mul, abs_of_nonneg (le_of_lt hδ_pos)]
    exact max_lt hδ_nL1 hδ_nL2

  have hBallOff₂ : ∀ x ∈ Metric.ball mid r₀, x ∉ polyEdgeSet2D Q₁ →
      x ∉ polyEdgeSet2D Q₂ ∧ wRay Q₁ x + wRay Q₂ x = 1 := by
    intro x hxBall hxNotQ₁
    obtain ⟨hx1, hx2, hxNotE₀, hw₀_x⟩ := hBall x hxBall
    have hxNotBdry : x ∉ bdrySq := by
      intro hxB
      have hlt : max (|x.1|) (|x.2|) < 1 := max_lt hx1 hx2
      change max (|x.1|) (|x.2|) = 1 at hxB
      linarith
    have hxNotQ₂ : x ∉ polyEdgeSet2D Q₂ := by
      intro hxQ₂
      rcases hIntE₂ ⟨hxQ₂, hxNotBdry⟩ with hxA | hxE₀
      · exact hxNotQ₁ (hASubE hxA).1
      · exact hxNotE₀ hxE₀
    refine ⟨hxNotQ₂, ?_⟩
    rw [hWSum x, hw₀_x]

  obtain ⟨hxpNotQ₁, hxmNotQ₁, hWJumpRaw⟩ := hJump δ hδ_pos hδ_lt_δ₀
  have hWJump : wRay Q₁ xp - wRay Q₁ xm = 1 := hWJumpRaw
  obtain ⟨_, hWSumP⟩ := hBallOff₂ xp hxp_ball hxpNotQ₁
  obtain ⟨hxmNotQ₂, hWSumM⟩ := hBallOff₂ xm hxm_ball hxmNotQ₁
  have hw₁_xp : wRay Q₁ xp = 0 ∨ wRay Q₁ xp = ε₁ := (hPT₁.2.2.2.2.1 xp hxpNotQ₁).2
  have hw₁_xm : wRay Q₁ xm = 0 ∨ wRay Q₁ xm = ε₁ := (hPT₁.2.2.2.2.1 xm hxmNotQ₁).2
  have hw₂_xm : wRay Q₂ xm = 0 ∨ wRay Q₂ xm = ε₂ := (hPT₂.2.2.2.2.1 xm hxmNotQ₂).2
  have hε₁_or : ε₁ = 1 ∨ ε₁ = -1 := hPT₁.1
  have hε₂_or : ε₂ = 1 ∨ ε₂ = -1 := hPT₂.1
  have hε_both : ε₁ = 1 ∧ ε₂ = 1 := by
    rcases hε₁_or with h1 | h1 <;> rcases hε₂_or with h2 | h2 <;>
      rcases hw₁_xp with hp1 | hp1 <;> rcases hw₁_xm with hm1 | hm1 <;>
      rcases hw₂_xm with hm2 | hm2 <;> omega
  rcases hε_both with ⟨rfl, rfl⟩

  let D₁ : Set (ℝ × ℝ) := ⋃ t ∈ tris₁, triHull2D t
  let D₂ : Set (ℝ × ℝ) := ⋃ t ∈ tris₂, triHull2D t
  have hD₁_sq : D₁ ⊆ closedSquare2 1 := hHullSubSq Q₁ 1 tris₁ hSubSq₁ hPT₁
  have hD₂_sq : D₂ ⊆ closedSquare2 1 := hHullSubSq Q₂ 1 tris₂ hSubSq₂ hPT₂
  have hD₁_bdry : D₁ ∩ bdrySq = polyEdgeSet2D Q₁ ∩ bdrySq :=
    hHullBdry Q₁ 1 tris₁ hSimp₁.1 hSubSq₁ hPT₁
  have hD₂_bdry : D₂ ∩ bdrySq = polyEdgeSet2D Q₂ ∩ bdrySq :=
    hHullBdry Q₂ 1 tris₂ hSimp₂.1 hSubSq₂ hPT₂
  have hE₁_sub : polyEdgeSet2D Q₁ ⊆ D₁ := hPT₁.2.2.2.1
  have hE₂_sub : polyEdgeSet2D Q₂ ⊆ D₂ := hPT₂.2.2.2.1
  have hOff₁ : ∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D Q₁ → (x ∈ D₁ ↔ wRay Q₁ x = 1) :=
    fun x hx => (hPT₁.2.2.2.2.1 x hx).1
  have hOff₂ : ∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D Q₂ → (x ∈ D₂ ↔ wRay Q₂ x = 1) :=
    fun x hx => (hPT₂.2.2.2.2.1 x hx).1
  have hAllW₁ : ∀ x : ℝ × ℝ, wRay Q₁ x = 0 ∨ wRay Q₁ x = 1 := hPT₁.2.2.2.2.2 rfl
  have hAllW₂ : ∀ x : ℝ × ℝ, wRay Q₂ x = 0 ∨ wRay Q₂ x = 1 := hPT₂.2.2.2.2.2 rfl

  have hDisjE₀ : Disjoint (E₀ \ bdrySq) D₁ := by
    rw [Set.disjoint_left]
    intro z hz hzD₁
    obtain ⟨hzNotQ₁, hw₁_0⟩ := hE₀Avoid₁ z hz
    have hw₁_1 : wRay Q₁ z = 1 := (hOff₁ z hzNotQ₁).mp hzD₁
    omega

  have hD₁_sub : D₁ ⊆ D₀ := by
    intro x hx
    have hx_sq : x ∈ closedSquare2 1 := hD₁_sq hx
    by_cases hxB : x ∈ bdrySq
    · have hxQ₁B : x ∈ polyEdgeSet2D Q₁ ∩ bdrySq := by
        rw [← hD₁_bdry]
        exact ⟨hx, hxB⟩
      have hxU : x ∈ (polyEdgeSet2D Q₁ ∩ bdrySq) ∪ (polyEdgeSet2D Q₂ ∩ bdrySq) := Or.inl hxQ₁B
      rw [hBdryUnion] at hxU
      exact hxU.1
    · by_cases hxE₀ : x ∈ E₀
      · exact hE₀SubD₀ hxE₀
      · by_cases hxQ₁ : x ∈ polyEdgeSet2D Q₁
        · rcases hIntE₁ ⟨hxQ₁, hxB⟩ with hxA | hxE
          · exact hASubD₀ hxA
          · exact absurd hxE hxE₀
        · have hw₁ : wRay Q₁ x = 1 := (hOff₁ x hxQ₁).mp hx
          have hw₂ := hAllW₂ x
          obtain ⟨hiff₀, hw₀_or⟩ := hAmbW x ⟨hx_sq, hxE₀⟩
          have hw_sum := hWSum x
          exact hiff₀.mpr (by omega)

  have hD₂_sub : D₂ ⊆ D₀ := by
    intro x hx
    have hx_sq : x ∈ closedSquare2 1 := hD₂_sq hx
    by_cases hxB : x ∈ bdrySq
    · have hxQ₂B : x ∈ polyEdgeSet2D Q₂ ∩ bdrySq := by
        rw [← hD₂_bdry]
        exact ⟨hx, hxB⟩
      have hxU : x ∈ (polyEdgeSet2D Q₁ ∩ bdrySq) ∪ (polyEdgeSet2D Q₂ ∩ bdrySq) := Or.inr hxQ₂B
      rw [hBdryUnion] at hxU
      exact hxU.1
    · by_cases hxE₀ : x ∈ E₀
      · exact hE₀SubD₀ hxE₀
      · by_cases hxQ₂ : x ∈ polyEdgeSet2D Q₂
        · rcases hIntE₂ ⟨hxQ₂, hxB⟩ with hxA | hxE
          · exact hASubD₀ hxA
          · exact absurd hxE hxE₀
        · have hw₂ : wRay Q₂ x = 1 := (hOff₂ x hxQ₂).mp hx
          have hw₁ := hAllW₁ x
          obtain ⟨hiff₀, hw₀_or⟩ := hAmbW x ⟨hx_sq, hxE₀⟩
          have hw_sum := hWSum x
          exact hiff₀.mpr (by omega)

  have hD₀_sub : D₀ ⊆ D₁ ∪ D₂ := by
    intro x hx
    have hx_sq : x ∈ closedSquare2 1 := hD₀Sq hx
    by_cases hxB : x ∈ bdrySq
    · have hxD₀B : x ∈ D₀ ∩ bdrySq := ⟨hx, hxB⟩
      rw [← hBdryUnion] at hxD₀B
      rcases hxD₀B with ⟨hxQ₁, _⟩ | ⟨hxQ₂, _⟩
      · exact Or.inl (hE₁_sub hxQ₁)
      · exact Or.inr (hE₂_sub hxQ₂)
    · by_cases hxE₀ : x ∈ E₀
      · rcases hE₀SubU hxE₀ with hxQ₁ | hxQ₂
        · exact Or.inl (hE₁_sub hxQ₁)
        · exact Or.inr (hE₂_sub hxQ₂)
      · by_cases hxQ₁ : x ∈ polyEdgeSet2D Q₁
        · exact Or.inl (hE₁_sub hxQ₁)
        · by_cases hxQ₂ : x ∈ polyEdgeSet2D Q₂
          · exact Or.inr (hE₂_sub hxQ₂)
          · have hw₀_1 : w₀ x = 1 := (hAmbW x ⟨hx_sq, hxE₀⟩).1.mp hx
            have hw₁ := hAllW₁ x
            have hw₂ := hAllW₂ x
            have hw_sum := hWSum x
            have h1_or_2 : wRay Q₁ x = 1 ∨ wRay Q₂ x = 1 := by omega
            rcases h1_or_2 with h1_eq | h2_eq
            · exact Or.inl ((hOff₁ x hxQ₁).mpr h1_eq)
            · exact Or.inr ((hOff₂ x hxQ₂).mpr h2_eq)

  have hUnion : D₁ ∪ D₂ = D₀ :=
    Set.Subset.antisymm (Set.union_subset hD₁_sub hD₂_sub) hD₀_sub

  have hInter : D₁ ∩ D₂ = polyArcSet2D A := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro x ⟨hx₁, hx₂⟩
      by_contra hxNotA
      by_cases hxB : x ∈ bdrySq
      · have hxQ₁B : x ∈ polyEdgeSet2D Q₁ ∩ bdrySq := by
          rw [← hD₁_bdry]
          exact ⟨hx₁, hxB⟩
        have hxQ₂B : x ∈ polyEdgeSet2D Q₂ ∩ bdrySq := by
          rw [← hD₂_bdry]
          exact ⟨hx₂, hxB⟩
        exact hxNotA (hBdryInter ⟨hxQ₁B, hxQ₂B⟩)
      · have hxNotE₀ : x ∉ E₀ := fun hxE₀ =>
          Set.disjoint_left.mp hDisjE₀ ⟨hxE₀, hxB⟩ hx₁
        have hxNotQ₁ : x ∉ polyEdgeSet2D Q₁ := by
          intro hxQ₁
          rcases hIntE₁ ⟨hxQ₁, hxB⟩ with hxA | hxE
          · exact hxNotA hxA
          · exact hxNotE₀ hxE
        have hxNotQ₂ : x ∉ polyEdgeSet2D Q₂ := by
          intro hxQ₂
          rcases hIntE₂ ⟨hxQ₂, hxB⟩ with hxA | hxE
          · exact hxNotA hxA
          · exact hxNotE₀ hxE
        have hw₁ : wRay Q₁ x = 1 := (hOff₁ x hxNotQ₁).mp hx₁
        have hw₂ : wRay Q₂ x = 1 := (hOff₂ x hxNotQ₂).mp hx₂
        have hw₀_or := (hAmbW x ⟨hD₁_sq hx₁, hxNotE₀⟩).2
        have hw_sum := hWSum x
        omega
    · intro x hxA
      obtain ⟨hxQ₁, hxQ₂⟩ := hASubE hxA
      exact ⟨hE₁_sub hxQ₁, hE₂_sub hxQ₂⟩

  exact ⟨tris₁, tris₂, hPT₁, hPT₂, hUnion, hInter, hDisjE₀⟩


theorem outermost_arc_three_region_jordan_partition (hWind : WindingEngineSpec)
    (hMeisters : MeistersParabolaProp)
    (arcPairs : List (List (ℝ × ℝ) × List (ℝ × ℝ)))
    (hNe : arcPairs ≠ [])
    (hProper : ∀ P ∈ arcPairs, IsProperSimpleArc2D P.1 ∧ IsProperSimpleArc2D P.2)
    (hDisj : List.Pairwise Disjoint
      (arcPairs.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2]))) :
    ∃ (idx_star : Fin arcPairs.length)
      (A₁ A₂ A₁_dir A₂_dir : List (ℝ × ℝ))
      (u_a1 u_b1 u_c2 u_d2 : ℝ)
      (tris_far tris_mid tris_clean : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      ((A₁, A₂) = arcPairs[idx_star.val]'idx_star.isLt ∨
       (A₂, A₁) = arcPairs[idx_star.val]'idx_star.isLt) ∧
      IsProperSimpleArc2D A₁_dir ∧
      IsProperSimpleArc2D A₂_dir ∧
      polyArcSet2D A₁_dir = polyArcSet2D A₁ ∧
      polyArcSet2D A₂_dir = polyArcSet2D A₂ ∧
      0 ≤ u_a1 ∧ u_a1 < 8 ∧
      u_a1 < u_b1 ∧ u_b1 < u_c2 ∧ u_c2 < u_d2 ∧ u_d2 < u_a1 + 8 ∧
      (∀ h0 : 0 < A₁_dir.length,
        A₁_dir[0]'h0 = sqPerimParam 1 u_a1 ∧
        A₁_dir[A₁_dir.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) = sqPerimParam 1 u_b1) ∧
      (∀ h0 : 0 < A₂_dir.length,
        A₂_dir[0]'h0 = sqPerimParam 1 u_d2 ∧
        A₂_dir[A₂_dir.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) = sqPerimParam 1 u_c2) ∧
      (let Q_far := slabTargetPolyFar u_c2 u_d2 A₂_dir
       let Q_mid := slabTargetPolyMid u_a1 u_b1 u_c2 u_d2 A₁_dir A₂_dir
       let Q_clean := slabTargetPolyClean u_a1 u_b1 A₁_dir
       let D_far := ⋃ t ∈ tris_far, triHull2D t
       let D_mid := ⋃ t ∈ tris_mid, triHull2D t
       let D_clean := ⋃ t ∈ tris_clean, triHull2D t
       IsSimplePoly2D Q_far ∧ PolyTriangulationData Q_far 1 tris_far ∧
       IsSimplePoly2D Q_mid ∧ PolyTriangulationData Q_mid 1 tris_mid ∧
       IsSimplePoly2D Q_clean ∧ PolyTriangulationData Q_clean 1 tris_clean ∧
       D_far ∪ D_mid ∪ D_clean = closedSquare2 1 ∧
       D_far ∩ D_mid = polyArcSet2D A₂_dir ∧
       D_mid ∩ D_clean = polyArcSet2D A₁_dir ∧
       Disjoint D_far D_clean ∧
       ∀ idx : Fin arcPairs.length, idx ≠ idx_star →
         ∀ B : List (ℝ × ℝ),
           (B = (arcPairs[idx.val]'idx.isLt).1 ∨ B = (arcPairs[idx.val]'idx.isLt).2) →
           (polyArcSet2D B ⊆ D_far \ polyArcSet2D A₂_dir ∨
            polyArcSet2D B ⊆ D_mid \ (polyArcSet2D A₁_dir ∪ polyArcSet2D A₂_dir))) :=
by
  classical
  let bdrySq : Set (ℝ × ℝ) := {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1}
  have hBdrySubSq : bdrySq ⊆ closedSquare2 1 := by
    intro p hp
    have hmax : max (|p.1|) (|p.2|) = 1 := hp
    exact ⟨le_trans (le_max_left _ _) (le_of_eq hmax),
      le_trans (le_max_right _ _) (le_of_eq hmax)⟩

  obtain ⟨hSqBdry, hSqPer, hSqInj, hSqSurj, hBdryChain, hCrossAdd, hCrossLoop⟩ :=
    sq_perim_coord_and_bdry_chain_calculus hWind
  obtain ⟨hArcProps, hChainRev, hConcatOpen, hConcatClosed, hPolyBdry⟩ :=
    simple_chain_concat_and_square_bdry_winding hWind

  have hSqAdd8 : ∀ s : ℝ, sqPerimParam 1 (s + 8) = sqPerimParam 1 s := by
    intro s
    simpa using hSqPer s 1

  have hProperEnds : ∀ B : List (ℝ × ℝ), IsProperSimpleArc2D B →
      0 < B.length ∧ 1 < B.length ∧
      ∀ h0 : 0 < B.length,
        B[0]'h0 ∈ polyArcSet2D B ∧
        B[B.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) ∈ polyArcSet2D B ∧
        B[0]'h0 ∈ bdrySq ∧
        B[B.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) ∈ bdrySq ∧
        B[0]'h0 ≠ B[B.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) := by
    intro B hB
    have hlen2 : 2 ≤ B.length := hB.1
    refine ⟨by omega, by omega, fun h0 => ?_⟩
    have hMem0 : B[0]'h0 ∈ polyArcSet2D B := by
      unfold polyArcSet2D
      rw [Set.mem_iUnion]
      refine ⟨⟨0, by omega⟩, ?_⟩
      simpa using left_mem_segment ℝ (B[0]'h0) (B[1]'(by omega))
    have hMemL : B[B.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) ∈ polyArcSet2D B := by
      unfold polyArcSet2D
      rw [Set.mem_iUnion]
      refine ⟨⟨B.length - 2, by omega⟩, ?_⟩
      have hidx : B.length - 2 + 1 = B.length - 1 := by omega
      have hseg := right_mem_segment ℝ (B[B.length - 2]'(by omega)) (B[B.length - 2 + 1]'(by omega))
      simpa [hidx] using hseg
    have hB0 : B[0]'h0 ∈ bdrySq :=
      (hB.2.2.2.2.2 _ hMem0).mpr ⟨h0, Or.inl rfl⟩
    have hBL : B[B.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) ∈ bdrySq :=
      (hB.2.2.2.2.2 _ hMemL).mpr ⟨h0, Or.inr rfl⟩
    have hNeEnds : B[0]'h0 ≠ B[B.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) := by
      intro hEq
      have hinj := (hB.2.1.getElem_inj_iff (hi := h0) (hj := Nat.sub_lt h0 Nat.zero_lt_one)).mp hEq
      omega
    exact ⟨hMem0, hMemL, hB0, hBL, hNeEnds⟩

  have hRevEnds : ∀ (L : List (ℝ × ℝ)) (h0 : 0 < L.length) (h0r : 0 < L.reverse.length),
      L.reverse[0]'h0r = L[L.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) ∧
      L.reverse[L.reverse.length - 1]'(Nat.sub_lt h0r Nat.zero_lt_one) = L[0]'h0 := by
    intro L h0 h0r
    constructor
    · rw [List.getElem_reverse]
      simp
    · rw [List.getElem_reverse]
      congr 1
      rw [List.length_reverse]
      omega

  have hBallInOpenSq : ∀ (m : ℝ × ℝ) (r : ℝ),
      |m.1| < 1 → |m.2| < 1 → r ≤ 1 - |m.1| → r ≤ 1 - |m.2| →
      ∀ x ∈ Metric.ball m r, |x.1| < 1 ∧ |x.2| < 1 ∧ x ∉ bdrySq := by
    intro m r hm1 hm2 hr1 hr2 x hx
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hx
    have hx1_lt : |x.1 - m.1| < r := lt_of_le_of_lt (le_max_left _ _) hx
    have hx2_lt : |x.2 - m.2| < r := lt_of_le_of_lt (le_max_right _ _) hx
    rcases abs_lt.mp hx1_lt with ⟨h1a, h1b⟩
    rcases abs_lt.mp hx2_lt with ⟨h2a, h2b⟩
    have hx1 : |x.1| < 1 := abs_lt.mpr
      ⟨by linarith [neg_le_abs m.1], by linarith [le_abs_self m.1]⟩
    have hx2 : |x.2| < 1 := abs_lt.mpr
      ⟨by linarith [neg_le_abs m.2], by linarith [le_abs_self m.2]⟩
    refine ⟨hx1, hx2, ?_⟩
    intro hmax
    have hlt : max (|x.1|) (|x.2|) < 1 := max_lt hx1 hx2
    change max (|x.1|) (|x.2|) = 1 at hmax
    linarith

  
  
  
  obtain ⟨idx_star, A₁, A₂, A₁_dir, u_a1, u_b1,
      hPair_star, hProp_A1_raw, hProp_A2_raw, hDir_A1,
      hu0, hu8, hub, hub8, hEnd_A1, hDisj_A2_A1, hOtherArcs, hNoSubArc⟩ :=
    outermost_arc_min_ccw_selection arcPairs hNe hProper hDisj

  have hPropSet_A1 : IsProperSimpleArc2D A₁_dir ∧ polyArcSet2D A₁_dir = polyArcSet2D A₁ := by
    rcases hDir_A1 with rfl | rfl
    · exact ⟨hProp_A1_raw, rfl⟩
    · exact ⟨(hArcProps A₁ hProp_A1_raw).1, (hArcProps A₁ hProp_A1_raw).2.2.1⟩
  have hProp_A1 : IsProperSimpleArc2D A₁_dir := hPropSet_A1.1
  have hSet_A1 : polyArcSet2D A₁_dir = polyArcSet2D A₁ := hPropSet_A1.2
  have hChain_A1 : IsSimpleChain2D A₁_dir := (hArcProps A₁_dir hProp_A1).2.1
  have hChain_A1_rev : IsSimpleChain2D A₁_dir.reverse := (hChainRev A₁_dir hChain_A1).1
  have hSet_A1_rev : polyArcSet2D A₁_dir.reverse = polyArcSet2D A₁_dir :=
    (hChainRev A₁_dir hChain_A1).2.1

  obtain ⟨hA1_len0, hA1_len1, hA1_ends⟩ := hProperEnds A₁_dir hProp_A1
  obtain ⟨hMem_a1, hMem_b1, _, _, _⟩ := hA1_ends hA1_len0
  have ha1_eq : A₁_dir[0]'hA1_len0 = sqPerimParam 1 u_a1 := (hEnd_A1 hA1_len0).1
  have hb1_eq :
      A₁_dir[A₁_dir.length - 1]'(Nat.sub_lt hA1_len0 Nat.zero_lt_one) = sqPerimParam 1 u_b1 :=
    (hEnd_A1 hA1_len0).2

  let B_clean : List (ℝ × ℝ) := bdryChain2D u_a1 u_b1
  let B_rest : List (ℝ × ℝ) := bdryChain2D u_b1 (u_a1 + 8)
  obtain ⟨hLen_Bc, hChain_Bc, hEnd_Bc, hSet_Bc⟩ :=
    hBdryChain u_a1 u_b1 hu0 hub hub8 (by linarith)
  obtain ⟨hLen_Br, hChain_Br, hEnd_Br, hSet_Br⟩ :=
    hBdryChain u_b1 (u_a1 + 8) (by linarith) hub8 (by linarith) (by linarith)

  have hSubBdry_Img : ∀ a b : ℝ, sqPerimParam 1 '' Set.Icc a b ⊆ bdrySq ∧
      sqPerimParam 1 '' Set.Icc a b ⊆ closedSquare2 1 := by
    intro a b
    constructor
    · rintro _ ⟨s, _, rfl⟩
      exact (hSqBdry s).2
    · rintro _ ⟨s, _, rfl⟩
      exact (hSqBdry s).1

  let Q_rest : List (ℝ × ℝ) := slabRestPoly u_a1 u_b1 A₁_dir
  let Q_clean : List (ℝ × ℝ) := slabTargetPolyClean u_a1 u_b1 A₁_dir

  obtain ⟨hSimp_rest, hEdge_rest, hWRay_rest, hDir_rest⟩ :=
    hConcatClosed B_rest A₁_dir (by dsimp [B_rest]; omega) hChain_Br hChain_A1 (by
      intro h₁ h₂
      have hBr0 := (hEnd_Br h₁).1
      have hBrL := (hEnd_Br h₁).2
      refine ⟨?_, ?_, ?_⟩
      · rw [hBrL, hSqAdd8 u_a1, ← (hEnd_A1 h₂).1]
      · rw [hBr0, (hEnd_A1 h₂).2]
      · rintro p ⟨hpBr, hpA1⟩
        have hp_bdry : max (|p.1|) (|p.2|) = 1 := by
          rw [hSet_Br] at hpBr
          exact (hSubBdry_Img u_b1 (u_a1 + 8)).1 hpBr
        rcases (hProp_A1.2.2.2.2.2 p hpA1).mp hp_bdry with ⟨h0', hp0 | hpL⟩
        · right; exact hp0
        · left; rw [hBr0, ← (hEnd_A1 h0').2]; exact hpL)

  obtain ⟨hSimp_clean, hEdge_clean_raw, hWRay_clean, _⟩ :=
    hConcatClosed B_clean A₁_dir.reverse (by dsimp [B_clean]; omega) hChain_Bc hChain_A1_rev (by
      intro h₁ h₂
      have h2orig : 0 < A₁_dir.length := by simpa using h₂
      obtain ⟨hRev0, hRevL⟩ := hRevEnds A₁_dir h2orig h₂
      have hBc0 := (hEnd_Bc h₁).1
      have hBcL := (hEnd_Bc h₁).2
      refine ⟨?_, ?_, ?_⟩
      · rw [hBcL, hRev0, (hEnd_A1 h2orig).2]
      · rw [hRevL, hBc0, (hEnd_A1 h2orig).1]
      · rintro p ⟨hpBc, hpA1r⟩
        rw [hSet_A1_rev] at hpA1r
        have hp_bdry : max (|p.1|) (|p.2|) = 1 := by
          rw [hSet_Bc] at hpBc
          exact (hSubBdry_Img u_a1 u_b1).1 hpBc
        rcases (hProp_A1.2.2.2.2.2 p hpA1r).mp hp_bdry with ⟨_, hp0 | hpL⟩
        · left
          rw [hBc0, ← (hEnd_A1 hA1_len0).1]
          exact hp0
        · right
          rw [Set.mem_singleton_iff, hRev0]
          exact hpL)

  have hEdge_clean : polyEdgeSet2D Q_clean = polyArcSet2D B_clean ∪ polyArcSet2D A₁_dir := by
    change polyEdgeSet2D (B_clean.dropLast ++ A₁_dir.reverse.dropLast) = _
    rw [hEdge_clean_raw, hSet_A1_rev]

  have hSubSq_rest : polyEdgeSet2D Q_rest ⊆ closedSquare2 1 := by
    change polyEdgeSet2D (B_rest.dropLast ++ A₁_dir.dropLast) ⊆ closedSquare2 1
    rw [hEdge_rest, hSet_Br]
    exact Set.union_subset (hSubBdry_Img _ _).2 hProp_A1.2.2.2.2.1

  have hSubSq_clean : polyEdgeSet2D Q_clean ⊆ closedSquare2 1 := by
    rw [hEdge_clean, hSet_Bc]
    exact Set.union_subset (hSubBdry_Img _ _).2 hProp_A1.2.2.2.2.1

  have hBdry_Qrest_eq : polyEdgeSet2D Q_rest ∩ bdrySq = polyArcSet2D B_rest := by
    ext p
    constructor
    · rintro ⟨hpE, hpB⟩
      change p ∈ polyEdgeSet2D (B_rest.dropLast ++ A₁_dir.dropLast) at hpE
      rw [hEdge_rest] at hpE
      rcases hpE with hpBr | hpA1
      · exact hpBr
      · rcases (hProp_A1.2.2.2.2.2 p hpA1).mp hpB with ⟨_, rfl | rfl⟩
        · rw [ha1_eq, ← hSqAdd8 u_a1, hSet_Br]
          exact ⟨u_a1 + 8, ⟨by linarith, le_rfl⟩, rfl⟩
        · rw [hb1_eq, hSet_Br]
          exact ⟨u_b1, ⟨le_rfl, by linarith⟩, rfl⟩
    · intro hpBr
      refine ⟨?_, ?_⟩
      · change p ∈ polyEdgeSet2D (B_rest.dropLast ++ A₁_dir.dropLast)
        rw [hEdge_rest]
        exact Or.inl hpBr
      · rw [hSet_Br] at hpBr
        exact (hSubBdry_Img _ _).1 hpBr

  have hBdry_Qclean_eq : polyEdgeSet2D Q_clean ∩ bdrySq = polyArcSet2D B_clean := by
    ext p
    constructor
    · rintro ⟨hpE, hpB⟩
      rw [hEdge_clean] at hpE
      rcases hpE with hpBc | hpA1
      · exact hpBc
      · rcases (hProp_A1.2.2.2.2.2 p hpA1).mp hpB with ⟨_, rfl | rfl⟩
        · rw [ha1_eq, hSet_Bc]
          exact ⟨u_a1, ⟨le_rfl, by linarith⟩, rfl⟩
        · rw [hb1_eq, hSet_Bc]
          exact ⟨u_b1, ⟨by linarith, le_rfl⟩, rfl⟩
    · intro hpBc
      refine ⟨?_, ?_⟩
      · rw [hEdge_clean]
        exact Or.inl hpBc
      · rw [hSet_Bc] at hpBc
        exact (hSubBdry_Img _ _).1 hpBc

  obtain ⟨tris_rest, tris_clean, hPT_rest, hPT_clean, hUnion_rc, hInter_rc, _⟩ :=
    binary_polygon_winding_split hWind hMeisters Q_rest Q_clean A₁_dir
      (closedSquare2 1) bdrySq (wRay (squareLoop2D 1))
      hSimp_rest hSimp_clean hSubSq_rest hSubSq_clean hProp_A1
      Set.Subset.rfl hBdrySubSq
      (by
        rintro x ⟨hxSq, hxNotBdry⟩
        have hle : max (|x.1|) (|x.2|) ≤ 1 := max_le hxSq.1 hxSq.2
        have hlt : max (|x.1|) (|x.2|) < 1 := lt_of_le_of_ne hle hxNotBdry
        have hw1 : wRay (squareLoop2D 1) x = 1 :=
          hWind.2.2.2.2.2 1 zero_lt_one x (lt_of_le_of_lt (le_max_left _ _) hlt)
            (lt_of_le_of_lt (le_max_right _ _) hlt)
        exact ⟨⟨fun _ => hw1, fun _ => hxSq⟩, Or.inr hw1⟩)
      hProp_A1.2.2.2.2.1
      (by
        intro p hp
        refine ⟨?_, ?_⟩
        · change p ∈ polyEdgeSet2D (B_rest.dropLast ++ A₁_dir.dropLast)
          rw [hEdge_rest]; exact Or.inr hp
        · rw [hEdge_clean]; exact Or.inr hp)
      (by
        rintro p ⟨hpE, hpNotB⟩
        change p ∈ polyEdgeSet2D (B_rest.dropLast ++ A₁_dir.dropLast) at hpE
        rw [hEdge_rest] at hpE
        rcases hpE with hpBr | hpA1
        · rw [hSet_Br] at hpBr
          exact absurd ((hSubBdry_Img _ _).1 hpBr) hpNotB
        · exact Or.inl hpA1)
      (by
        rintro p ⟨hpE, hpNotB⟩
        rw [hEdge_clean] at hpE
        rcases hpE with hpBc | hpA1
        · rw [hSet_Bc] at hpBc
          exact absurd ((hSubBdry_Img _ _).1 hpBc) hpNotB
        · exact Or.inl hpA1)
      (by
        rw [hBdry_Qrest_eq, hBdry_Qclean_eq, hSet_Br, hSet_Bc]
        ext p
        constructor
        · rintro (hp1 | hp2)
          · exact ⟨(hSubBdry_Img _ _).2 hp1, (hSubBdry_Img _ _).1 hp1⟩
          · exact ⟨(hSubBdry_Img _ _).2 hp2, (hSubBdry_Img _ _).1 hp2⟩
        · rintro ⟨_, hpB⟩
          obtain ⟨s, ⟨hs_lo, hs_hi⟩, rfl⟩ := hSqSurj u_a1 p hpB
          rcases le_or_gt s u_b1 with hs_le | hs_gt
          · exact Or.inr ⟨s, ⟨hs_lo, hs_le⟩, rfl⟩
          · exact Or.inl ⟨s, ⟨le_of_lt hs_gt, le_of_lt hs_hi⟩, rfl⟩)
      (by
        rw [hBdry_Qrest_eq, hBdry_Qclean_eq, hSet_Br, hSet_Bc]
        rintro p ⟨⟨s₁, ⟨hs₁_lo, hs₁_hi⟩, rfl⟩, ⟨s₂, ⟨hs₂_lo, hs₂_hi⟩, hEq⟩⟩
        rcases lt_or_eq_of_le hs₁_hi with hs₁_lt | rfl
        · have hs_eq : s₁ = s₂ :=
            hSqInj u_a1 ⟨by linarith, hs₁_lt⟩ ⟨hs₂_lo, by linarith⟩ hEq.symm
          have hs₁_b1 : s₁ = u_b1 := by linarith
          rw [hs₁_b1, ← hb1_eq]
          exact hMem_b1
        · rw [hSqAdd8 u_a1, ← ha1_eq]
          exact hMem_a1)
      (by
        intro p hpB
        obtain ⟨s, ⟨hs_lo, hs_hi⟩, rfl⟩ := hSqSurj u_a1 p hpB
        rcases le_or_gt s u_b1 with hs_le | hs_gt
        · right
          rw [hEdge_clean, hSet_Bc]
          exact Or.inl ⟨s, ⟨hs_lo, hs_le⟩, rfl⟩
        · left
          change sqPerimParam 1 s ∈ polyEdgeSet2D (B_rest.dropLast ++ A₁_dir.dropLast)
          rw [hEdge_rest, hSet_Br]
          exact Or.inl ⟨s, ⟨le_of_lt hs_gt, le_of_lt hs_hi⟩, rfl⟩)
      (by rintro z ⟨hz, hzNot⟩; exact absurd hz hzNot)
      hDir_rest
      (by
        intro h0 h1
        obtain ⟨_, hm1, hm2⟩ := (hArcProps A₁_dir hProp_A1).2.2.2 h0 h1
        let mid := (1 / 2 : ℝ) • (A₁_dir[0]'h0) + (1 / 2 : ℝ) • (A₁_dir[1]'h1)
        let r₀ : ℝ := min (1 - |mid.1|) (1 - |mid.2|)
        refine ⟨r₀, lt_min (by linarith) (by linarith), ?_⟩
        intro x hx
        obtain ⟨hx1, hx2, hxNotB⟩ :=
          hBallInOpenSq mid r₀ hm1 hm2 (min_le_left _ _) (min_le_right _ _) x hx
        exact ⟨hx1, hx2, hxNotB, hWind.2.2.2.2.2 1 zero_lt_one x hx1 hx2⟩)
      (by
        intro x
        change wRay (B_rest.dropLast ++ A₁_dir.dropLast) x +
            wRay (B_clean.dropLast ++ A₁_dir.reverse.dropLast) x =
          wRay (squareLoop2D 1) x
        rw [hWRay_rest x, hWRay_clean x, (hChainRev A₁_dir hChain_A1).2.2.2.2 x]
        have hLoop := hCrossLoop u_a1 u_b1 hu0 hu8 hub hub8 x
        change chainCrossInt B_clean x + chainCrossInt B_rest x = wRay (squareLoop2D 1) x at hLoop
        omega)

  let D_rest : Set (ℝ × ℝ) := ⋃ t ∈ tris_rest, triHull2D t
  let D_clean : Set (ℝ × ℝ) := ⋃ t ∈ tris_clean, triHull2D t

  obtain ⟨hCl_edge_rest, _, hPoly_Drest⟩ := hPolyBdry Q_rest hSimp_rest.1 hSubSq_rest
  obtain ⟨hCl_rest, hSubSq_Drest, hBdry_Drest⟩ := hPoly_Drest 1 tris_rest hPT_rest
  obtain ⟨_, _, hPoly_Dclean⟩ := hPolyBdry Q_clean hSimp_clean.1 hSubSq_clean
  obtain ⟨hCl_clean, _, hBdry_Dclean⟩ := hPoly_Dclean 1 tris_clean hPT_clean

  
  
  
  have hExcludeClean : ∀ B : List (ℝ × ℝ),
      IsProperSimpleArc2D B →
      Disjoint (polyArcSet2D B) (polyArcSet2D A₁_dir) →
      ¬ (∃ h0 : 0 < B.length,
        B[0]'h0 ∈ sqPerimParam 1 '' Set.Ioo u_a1 u_b1 ∧
        B[B.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) ∈ sqPerimParam 1 '' Set.Ioo u_a1 u_b1) →
      polyArcSet2D B ⊆ D_rest \ polyArcSet2D A₁_dir := by
    intro B hB hDisjB hNotIoo
    have hPreB : IsPreconnected (polyArcSet2D B) :=
      (hChainRev B (hArcProps B hB).2.1).2.2.1
    have hSubU : polyArcSet2D B ⊆ D_rest ∪ D_clean := by
      rw [hUnion_rc]
      exact hB.2.2.2.2.1
    have hEmp : polyArcSet2D B ∩ (D_rest ∩ D_clean) = ∅ := by
      rw [hInter_rc]
      exact Set.disjoint_iff_inter_eq_empty.mp hDisjB
    rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hPreB)
        D_rest D_clean hCl_rest hCl_clean hSubU hEmp with hInRest | hInClean
    · exact fun p hp => ⟨hInRest hp, Set.disjoint_left.mp hDisjB hp⟩
    · exfalso
      obtain ⟨hB0, _, hEndsB⟩ := hProperEnds B hB
      obtain ⟨hB_mem0, hB_memL, hB_bdry0, hB_bdryL, _⟩ := hEndsB hB0
      have hInOpen : ∀ q : ℝ × ℝ, q ∈ polyArcSet2D B → q ∈ bdrySq →
          q ∈ sqPerimParam 1 '' Set.Ioo u_a1 u_b1 := by
        intro q hqB hqBdry
        have hqNotA1 : q ∉ polyArcSet2D A₁_dir := Set.disjoint_left.mp hDisjB hqB
        have hqDc : q ∈ D_clean ∩ bdrySq := ⟨hInClean hqB, hqBdry⟩
        rw [hBdry_Dclean, hBdry_Qclean_eq, hSet_Bc] at hqDc
        rcases hqDc with ⟨s, ⟨hs_lo, hs_hi⟩, rfl⟩
        have hs_ne_a1 : s ≠ u_a1 := by
          intro rfl
          rw [← ha1_eq] at hqNotA1
          exact hqNotA1 hMem_a1
        have hs_ne_b1 : s ≠ u_b1 := by
          intro rfl
          rw [← hb1_eq] at hqNotA1
          exact hqNotA1 hMem_b1
        exact ⟨s, ⟨lt_of_le_of_ne hs_lo hs_ne_a1.symm, lt_of_le_of_ne hs_hi hs_ne_b1⟩, rfl⟩
      exact hNotIoo ⟨hB0, hInOpen _ hB_mem0 hB_bdry0, hInOpen _ hB_memL hB_bdryL⟩

  
  
  
  have hDisj_A2_A1dir : Disjoint (polyArcSet2D A₂) (polyArcSet2D A₁_dir) := by
    rwa [hSet_A1]
  have hA2_in_rest : polyArcSet2D A₂ ⊆ D_rest \ polyArcSet2D A₁_dir :=
    hExcludeClean A₂ hProp_A2_raw hDisj_A2_A1dir (hNoSubArc A₂ (Or.inl rfl))

  obtain ⟨hA2_raw0, _, hA2_raw_ends⟩ := hProperEnds A₂ hProp_A2_raw
  obtain ⟨hA2_mem0, hA2_memL, hA2_bdry0, hA2_bdryL, hA2_ne_ends⟩ := hA2_raw_ends hA2_raw0

  have hRestEndLift : ∀ q : ℝ × ℝ, q ∈ polyArcSet2D A₂ → q ∈ bdrySq →
      ∃ v ∈ Set.Ioo u_b1 (u_a1 + 8), sqPerimParam 1 v = q := by
    intro q hqA2 hqBdry
    obtain ⟨hqRest, hqNotA1⟩ := hA2_in_rest hqA2
    have hqDr : q ∈ D_rest ∩ bdrySq := ⟨hqRest, hqBdry⟩
    rw [hBdry_Drest, hBdry_Qrest_eq, hSet_Br] at hqDr
    rcases hqDr with ⟨v, ⟨hv_lo, hv_hi⟩, rfl⟩
    have hv_ne_b1 : v ≠ u_b1 := by
      intro rfl
      rw [← hb1_eq] at hqNotA1
      exact hqNotA1 hMem_b1
    have hv_ne_a8 : v ≠ u_a1 + 8 := by
      intro rfl
      rw [hSqAdd8 u_a1, ← ha1_eq] at hqNotA1
      exact hqNotA1 hMem_a1
    exact ⟨v, ⟨lt_of_le_of_ne hv_lo hv_ne_b1.symm, lt_of_le_of_ne hv_hi hv_ne_a8⟩, rfl⟩

  obtain ⟨v_p, ⟨hvp_lo, hvp_hi⟩, hvp_eq⟩ := hRestEndLift (A₂[0]'hA2_raw0) hA2_mem0 hA2_bdry0
  obtain ⟨v_q, ⟨hvq_lo, hvq_hi⟩, hvq_eq⟩ :=
    hRestEndLift (A₂[A₂.length - 1]'(Nat.sub_lt hA2_raw0 Nat.zero_lt_one)) hA2_memL hA2_bdryL
  have hvp_ne_vq : v_p ≠ v_q := by
    intro hEq
    exact hA2_ne_ends (by rw [← hvp_eq, ← hvq_eq, hEq])

  let u_c2 : ℝ := if v_q < v_p then v_q else v_p
  let u_d2 : ℝ := if v_q < v_p then v_p else v_q
  let A₂_dir : List (ℝ × ℝ) := if v_q < v_p then A₂ else A₂.reverse

  have huc : u_b1 < u_c2 := by dsimp [u_c2]; split_ifs <;> linarith
  have hud : u_c2 < u_d2 := by
    dsimp [u_c2, u_d2]
    split_ifs with hlt
    · exact hlt
    · exact lt_of_le_of_ne (not_lt.mp hlt) hvp_ne_vq
  have hua8 : u_d2 < u_a1 + 8 := by dsimp [u_d2]; split_ifs <;> linarith

  have hPropSet_A2 : IsProperSimpleArc2D A₂_dir ∧ polyArcSet2D A₂_dir = polyArcSet2D A₂ := by
    dsimp [A₂_dir]
    split_ifs
    · exact ⟨hProp_A2_raw, rfl⟩
    · exact ⟨(hArcProps A₂ hProp_A2_raw).1, (hArcProps A₂ hProp_A2_raw).2.2.1⟩
  have hProp_A2 : IsProperSimpleArc2D A₂_dir := hPropSet_A2.1
  have hSet_A2 : polyArcSet2D A₂_dir = polyArcSet2D A₂ := hPropSet_A2.2
  have hChain_A2 : IsSimpleChain2D A₂_dir := (hArcProps A₂_dir hProp_A2).2.1
  have hChain_A2_rev : IsSimpleChain2D A₂_dir.reverse := (hChainRev A₂_dir hChain_A2).1
  have hSet_A2_rev : polyArcSet2D A₂_dir.reverse = polyArcSet2D A₂_dir :=
    (hChainRev A₂_dir hChain_A2).2.1

  have hEnd_A2 : ∀ h0 : 0 < A₂_dir.length,
      A₂_dir[0]'h0 = sqPerimParam 1 u_d2 ∧
      A₂_dir[A₂_dir.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) = sqPerimParam 1 u_c2 := by
    intro h0
    dsimp only [A₂_dir, u_c2, u_d2]
    by_cases hlt : v_q < v_p
    · simp only [hlt, ↓reduceIte]
      exact ⟨hvp_eq.symm, hvq_eq.symm⟩
    · simp only [hlt, ↓reduceIte]
      have h0r : 0 < A₂.reverse.length := by simpa [A₂_dir, hlt] using h0
      obtain ⟨hR0, hRL⟩ := hRevEnds A₂ hA2_raw0 h0r
      exact ⟨hR0.trans hvq_eq.symm, hRL.trans hvp_eq.symm⟩

  obtain ⟨hA2_len0, hA2_len1, hA2_ends⟩ := hProperEnds A₂_dir hProp_A2
  obtain ⟨hMem_d2, hMem_c2, _, _, _⟩ := hA2_ends hA2_len0
  have hd2_eq : A₂_dir[0]'hA2_len0 = sqPerimParam 1 u_d2 := (hEnd_A2 hA2_len0).1
  have hc2_eq :
      A₂_dir[A₂_dir.length - 1]'(Nat.sub_lt hA2_len0 Nat.zero_lt_one) = sqPerimParam 1 u_c2 :=
    (hEnd_A2 hA2_len0).2

  have hA2dir_in_rest : polyArcSet2D A₂_dir ⊆ D_rest \ polyArcSet2D A₁_dir := by
    rwa [hSet_A2]
  have hDisj_A2dir_A1dir : Disjoint (polyArcSet2D A₂_dir) (polyArcSet2D A₁_dir) := by
    rwa [hSet_A2]

  
  have hSubIco_b1 : ∀ {s : ℝ}, u_b1 ≤ s → s ≤ u_a1 + 8 → s ∈ Set.Ico u_b1 (u_b1 + 8) :=
    fun hlo hhi => ⟨hlo, by linarith⟩
  have hInj_rest : ∀ {s₁ s₂ : ℝ},
      u_b1 ≤ s₁ → s₁ ≤ u_a1 + 8 → u_b1 ≤ s₂ → s₂ ≤ u_a1 + 8 →
      sqPerimParam 1 s₁ = sqPerimParam 1 s₂ → s₁ = s₂ :=
    fun h1a h1b h2a h2b hEq =>
      hSqInj u_b1 (hSubIco_b1 h1a h1b) (hSubIco_b1 h2a h2b) hEq

  let B_top : List (ℝ × ℝ) := bdryChain2D u_b1 u_c2
  let B_far : List (ℝ × ℝ) := bdryChain2D u_c2 u_d2
  let B_bot : List (ℝ × ℝ) := bdryChain2D u_d2 (u_a1 + 8)

  obtain ⟨hLen_Bt, hChain_Bt, hEnd_Bt, hSet_Bt⟩ :=
    hBdryChain u_b1 u_c2 (by linarith) huc (by linarith) (by linarith)
  obtain ⟨hLen_Bf, hChain_Bf, hEnd_Bf, hSet_Bf⟩ :=
    hBdryChain u_c2 u_d2 (by linarith) hud (by linarith) (by linarith)
  obtain ⟨hLen_Bb, hChain_Bb, hEnd_Bb, hSet_Bb⟩ :=
    hBdryChain u_d2 (u_a1 + 8) (by linarith) hua8 (by linarith) (by linarith)

  let Q_far : List (ℝ × ℝ) := slabTargetPolyFar u_c2 u_d2 A₂_dir
  let Q_mid : List (ℝ × ℝ) := slabTargetPolyMid u_a1 u_b1 u_c2 u_d2 A₁_dir A₂_dir

  obtain ⟨hSimp_far, hEdge_far, hWRay_far, hDir_far⟩ :=
    hConcatClosed B_far A₂_dir (by dsimp [B_far]; omega) hChain_Bf hChain_A2 (by
      intro h₁ h₂
      have hBf0 := (hEnd_Bf h₁).1
      have hBfL := (hEnd_Bf h₁).2
      refine ⟨?_, ?_, ?_⟩
      · rw [hBfL, (hEnd_A2 h₂).1]
      · rw [hBf0, (hEnd_A2 h₂).2]
      · rintro p ⟨hpBf, hpA2⟩
        have hp_bdry : max (|p.1|) (|p.2|) = 1 := by
          rw [hSet_Bf] at hpBf
          exact (hSubBdry_Img _ _).1 hpBf
        rcases (hProp_A2.2.2.2.2.2 p hpA2).mp hp_bdry with ⟨_, hp0 | hpL⟩
        · right; exact hp0
        · left; rw [hBf0, ← (hEnd_A2 hA2_len0).2]; exact hpL)

  let C_left : List (ℝ × ℝ) := B_bot.dropLast ++ A₁_dir
  let C_right : List (ℝ × ℝ) := B_top.dropLast ++ A₂_dir.reverse

  obtain ⟨hLen_CL, hChain_CL, hEnd_CL, hSet_CL, hCross_CL⟩ :=
    hConcatOpen B_bot A₁_dir hChain_Bb hChain_A1 (by
      intro h₁ h₂
      have hBb0 := (hEnd_Bb h₁).1
      have hBbL := (hEnd_Bb h₁).2
      refine ⟨?_, ?_, ?_⟩
      · rw [hBbL, hSqAdd8 u_a1, (hEnd_A1 h₂).1]
      · rw [hBb0, (hEnd_A1 h₂).2]
        intro hEq
        have := hInj_rest (by linarith) (by linarith) le_rfl (by linarith) hEq
        linarith
      · rintro p ⟨hpBb, hpA1⟩
        have hp_bdry : max (|p.1|) (|p.2|) = 1 := by
          rw [hSet_Bb] at hpBb
          exact (hSubBdry_Img _ _).1 hpBb
        rw [hSet_Bb] at hpBb
        rcases hpBb with ⟨s, ⟨hs_lo, hs_hi⟩, rfl⟩
        rcases (hProp_A1.2.2.2.2.2 _ hpA1).mp hp_bdry with ⟨_, hEq0 | hEqL⟩
        · exact hEq0
        · exfalso
          rw [hb1_eq] at hEqL
          have := hInj_rest (by linarith) hs_hi le_rfl (by linarith) hEqL
          linarith)

  obtain ⟨hLen_CR, hChain_CR, hEnd_CR, hSet_CR, hCross_CR⟩ :=
    hConcatOpen B_top A₂_dir.reverse hChain_Bt hChain_A2_rev (by
      intro h₁ h₂
      have h2orig : 0 < A₂_dir.length := by simpa using h₂
      obtain ⟨hR0, hRL⟩ := hRevEnds A₂_dir h2orig h₂
      have hBt0 := (hEnd_Bt h₁).1
      have hBtL := (hEnd_Bt h₁).2
      refine ⟨?_, ?_, ?_⟩
      · rw [hBtL, hR0, (hEnd_A2 h2orig).2]
      · rw [hBt0, hRL, (hEnd_A2 h2orig).1]
        intro hEq
        have := hInj_rest le_rfl (by linarith) (by linarith) (by linarith) hEq
        linarith
      · rintro p ⟨hpBt, hpA2r⟩
        rw [hSet_A2_rev] at hpA2r
        have hp_bdry : max (|p.1|) (|p.2|) = 1 := by
          rw [hSet_Bt] at hpBt
          exact (hSubBdry_Img _ _).1 hpBt
        rw [hSet_Bt] at hpBt
        rcases hpBt with ⟨s, ⟨hs_lo, hs_hi⟩, rfl⟩
        rcases (hProp_A2.2.2.2.2.2 _ hpA2r).mp hp_bdry with ⟨_, hEq0 | hEqL⟩
        · exfalso
          rw [hd2_eq] at hEq0
          have := hInj_rest hs_lo (by linarith) (by linarith) (by linarith) hEq0
          linarith
        · rw [Set.mem_singleton_iff, hR0]
          exact hEqL)

  have hQmid_eq : Q_mid = C_left.dropLast ++ C_right.dropLast := by
    dsimp only [Q_mid, slabTargetPolyMid, C_left, C_right, B_bot, B_top]
    have hNe1 : A₁_dir ≠ [] := List.ne_nil_of_length_pos hA1_len0
    have hNe2 : A₂_dir.reverse ≠ [] :=
      List.ne_nil_of_length_pos (by rw [List.length_reverse]; exact hA2_len0)
    rw [List.dropLast_append_of_ne_nil hNe1, List.dropLast_append_of_ne_nil hNe2]
    simp only [List.append_assoc]

  have hCL_len3 : 3 ≤ C_left.length := by
    have h1 : 2 ≤ A₁_dir.length := hProp_A1.1
    have h2 : 4 ≤ B_bot.length := hLen_Bb
    have h3 : C_left.length = B_bot.length + A₁_dir.length - 1 := hLen_CL
    omega

  obtain ⟨hSimp_mid_raw, hEdge_mid_raw, hWRay_mid_raw, _⟩ :=
    hConcatClosed C_left C_right hCL_len3 hChain_CL hChain_CR (by
      intro h₁ h₂
      have hBb0 : 0 < B_bot.length := by dsimp [B_bot]; omega
      have hBt0 : 0 < B_top.length := by dsimp [B_top]; omega
      have hA2r0 : 0 < A₂_dir.reverse.length := by rw [List.length_reverse]; exact hA2_len0
      obtain ⟨hCL0, hCLL⟩ := hEnd_CL hBb0 hA1_len0 h₁
      obtain ⟨hCR0, hCRL⟩ := hEnd_CR hBt0 hA2r0 h₂
      obtain ⟨_, hRevA2L⟩ := hRevEnds A₂_dir hA2_len0 hA2r0
      have hCL0_val : C_left[0]'h₁ = sqPerimParam 1 u_d2 := hCL0.trans (hEnd_Bb hBb0).1
      have hCR0_val : C_right[0]'h₂ = sqPerimParam 1 u_b1 := hCR0.trans (hEnd_Bt hBt0).1
      refine ⟨?_, ?_, ?_⟩
      · rw [hCLL, hb1_eq, ← hCR0_val]
      · rw [hCRL, hRevA2L, hd2_eq, ← hCL0_val]
      · rintro p ⟨hpCL, hpCR⟩
        rw [hSet_CL] at hpCL
        rw [hSet_CR, hSet_A2_rev] at hpCR
        rcases hpCL with hpBb | hpA1 <;> rcases hpCR with hpBt | hpA2
        · exfalso
          rw [hSet_Bb] at hpBb
          rw [hSet_Bt] at hpBt
          rcases hpBb with ⟨s₁, ⟨hs₁_lo, hs₁_hi⟩, rfl⟩
          rcases hpBt with ⟨s₂, ⟨hs₂_lo, hs₂_hi⟩, hEq⟩
          have := hInj_rest (by linarith) hs₁_hi hs₂_lo (by linarith) hEq.symm
          linarith
        · have hp_bdry : max (|p.1|) (|p.2|) = 1 := by
            rw [hSet_Bb] at hpBb
            exact (hSubBdry_Img _ _).1 hpBb
          rw [hSet_Bb] at hpBb
          rcases hpBb with ⟨s, ⟨hs_lo, hs_hi⟩, rfl⟩
          rcases (hProp_A2.2.2.2.2.2 _ hpA2).mp hp_bdry with ⟨_, hEq0 | hEqL⟩
          · left; rw [hCL0_val, ← hd2_eq]; exact hEq0
          · exfalso
            rw [hc2_eq] at hEqL
            have := hInj_rest (by linarith) hs_hi (by linarith) (by linarith) hEqL
            linarith
        · have hp_bdry : max (|p.1|) (|p.2|) = 1 := by
            rw [hSet_Bt] at hpBt
            exact (hSubBdry_Img _ _).1 hpBt
          rw [hSet_Bt] at hpBt
          rcases hpBt with ⟨s, ⟨hs_lo, hs_hi⟩, rfl⟩
          rcases (hProp_A1.2.2.2.2.2 _ hpA1).mp hp_bdry with ⟨_, hEq0 | hEqL⟩
          · exfalso
            rw [ha1_eq, ← hSqAdd8 u_a1] at hEq0
            have := hInj_rest hs_lo (by linarith) (by linarith) le_rfl hEq0
            linarith
          · right; rw [hCR0_val, ← hb1_eq]; exact hEqL
        · exact absurd hpA1 (Set.disjoint_left.mp hDisj_A2dir_A1dir hpA2))

  have hSimp_mid : IsSimplePoly2D Q_mid := by rwa [hQmid_eq]
  have hEdge_mid :
      polyEdgeSet2D Q_mid =
        (polyArcSet2D B_bot ∪ polyArcSet2D A₁_dir) ∪
        (polyArcSet2D B_top ∪ polyArcSet2D A₂_dir) := by
    rw [hQmid_eq, hEdge_mid_raw, hSet_CL, hSet_CR, hSet_A2_rev]
  have hWRay_mid : ∀ x : ℝ × ℝ,
      wRay Q_mid x =
        (chainCrossInt B_bot x + chainCrossInt A₁_dir x) +
        (chainCrossInt B_top x - chainCrossInt A₂_dir x) := by
    intro x
    rw [hQmid_eq, hWRay_mid_raw x, hCross_CL x, hCross_CR x,
      (hChainRev A₂_dir hChain_A2).2.2.2.2 x]
    ring

  have hSubSq_far : polyEdgeSet2D Q_far ⊆ closedSquare2 1 := by
    change polyEdgeSet2D (B_far.dropLast ++ A₂_dir.dropLast) ⊆ closedSquare2 1
    rw [hEdge_far, hSet_Bf]
    exact Set.union_subset (hSubBdry_Img _ _).2 hProp_A2.2.2.2.2.1

  have hSubSq_mid : polyEdgeSet2D Q_mid ⊆ closedSquare2 1 := by
    rw [hEdge_mid, hSet_Bb, hSet_Bt]
    exact Set.union_subset
      (Set.union_subset (hSubBdry_Img _ _).2 hProp_A1.2.2.2.2.1)
      (Set.union_subset (hSubBdry_Img _ _).2 hProp_A2.2.2.2.2.1)

  have hBdry_Qfar_eq : polyEdgeSet2D Q_far ∩ bdrySq = polyArcSet2D B_far := by
    ext p
    constructor
    · rintro ⟨hpE, hpB⟩
      change p ∈ polyEdgeSet2D (B_far.dropLast ++ A₂_dir.dropLast) at hpE
      rw [hEdge_far] at hpE
      rcases hpE with hpBf | hpA2
      · exact hpBf
      · rcases (hProp_A2.2.2.2.2.2 p hpA2).mp hpB with ⟨_, rfl | rfl⟩
        · rw [hd2_eq, hSet_Bf]; exact ⟨u_d2, ⟨by linarith, le_rfl⟩, rfl⟩
        · rw [hc2_eq, hSet_Bf]; exact ⟨u_c2, ⟨le_rfl, by linarith⟩, rfl⟩
    · intro hpBf
      refine ⟨?_, ?_⟩
      · change p ∈ polyEdgeSet2D (B_far.dropLast ++ A₂_dir.dropLast)
        rw [hEdge_far]; exact Or.inl hpBf
      · rw [hSet_Bf] at hpBf
        exact (hSubBdry_Img _ _).1 hpBf

  have hBdry_Qmid_eq :
      polyEdgeSet2D Q_mid ∩ bdrySq = polyArcSet2D B_bot ∪ polyArcSet2D B_top := by
    ext p
    constructor
    · rintro ⟨hpE, hpB⟩
      rw [hEdge_mid] at hpE
      rcases hpE with (hpBb | hpA1) | (hpBt | hpA2)
      · exact Or.inl hpBb
      · rcases (hProp_A1.2.2.2.2.2 p hpA1).mp hpB with ⟨_, rfl | rfl⟩
        · left; rw [ha1_eq, ← hSqAdd8 u_a1, hSet_Bb]
          exact ⟨u_a1 + 8, ⟨by linarith, le_rfl⟩, rfl⟩
        · right; rw [hb1_eq, hSet_Bt]
          exact ⟨u_b1, ⟨le_rfl, by linarith⟩, rfl⟩
      · exact Or.inr hpBt
      · rcases (hProp_A2.2.2.2.2.2 p hpA2).mp hpB with ⟨_, rfl | rfl⟩
        · left; rw [hd2_eq, hSet_Bb]
          exact ⟨u_d2, ⟨le_rfl, by linarith⟩, rfl⟩
        · right; rw [hc2_eq, hSet_Bt]
          exact ⟨u_c2, ⟨by linarith, le_rfl⟩, rfl⟩
    · rintro (hpBb | hpBt)
      · refine ⟨by rw [hEdge_mid]; exact Or.inl (Or.inl hpBb), ?_⟩
        rw [hSet_Bb] at hpBb
        exact (hSubBdry_Img _ _).1 hpBb
      · refine ⟨by rw [hEdge_mid]; exact Or.inr (Or.inl hpBt), ?_⟩
        rw [hSet_Bt] at hpBt
        exact (hSubBdry_Img _ _).1 hpBt

  obtain ⟨_, hWRay_Qfar_bdry, hPoly_Dfar_fn⟩ := hPolyBdry Q_far hSimp_far.1 hSubSq_far
  obtain ⟨_, _, hPoly_Dmid_fn⟩ := hPolyBdry Q_mid hSimp_mid.1 hSubSq_mid

  
  have hDisj_A1_Qfar : Disjoint (polyArcSet2D A₁_dir) (polyEdgeSet2D Q_far) := by
    rw [Set.disjoint_left]
    intro z hzA1 hzQf
    change z ∈ polyEdgeSet2D (B_far.dropLast ++ A₂_dir.dropLast) at hzQf
    rw [hEdge_far] at hzQf
    rcases hzQf with hzBf | hzA2
    · have hz_bdry : max (|z.1|) (|z.2|) = 1 := by
        rw [hSet_Bf] at hzBf
        exact (hSubBdry_Img _ _).1 hzBf
      rw [hSet_Bf] at hzBf
      rcases hzBf with ⟨s, ⟨hs_lo, hs_hi⟩, rfl⟩
      rcases (hProp_A1.2.2.2.2.2 _ hzA1).mp hz_bdry with ⟨_, hEq0 | hEqL⟩
      · rw [ha1_eq, ← hSqAdd8 u_a1] at hEq0
        have := hInj_rest (by linarith) (by linarith) (by linarith) le_rfl hEq0
        linarith
      · rw [hb1_eq] at hEqL
        have := hInj_rest (by linarith) (by linarith) le_rfl (by linarith) hEqL
        linarith
    · exact Set.disjoint_left.mp hDisj_A2dir_A1dir hzA2 hzA1

  have hWRay_Qfar_on_A1 : ∀ z ∈ polyArcSet2D A₁_dir, wRay Q_far z = 0 := by
    intro z hz
    have ha1_bdry : max (|(A₁_dir[0]'hA1_len0).1|) (|(A₁_dir[0]'hA1_len0).2|) = 1 := by
      rw [ha1_eq]
      exact (hSqBdry u_a1).2
    have ha1_not_Qf : A₁_dir[0]'hA1_len0 ∉ polyEdgeSet2D Q_far :=
      Set.disjoint_left.mp hDisj_A1_Qfar hMem_a1
    have hw0 : wRay Q_far (A₁_dir[0]'hA1_len0) = 0 :=
      hWRay_Qfar_bdry (A₁_dir[0]'hA1_len0) ha1_bdry ha1_not_Qf
    have hPreA1 : IsPreconnected (polyArcSet2D A₁_dir) :=
      (hChainRev A₁_dir hChain_A1).2.2.1
    exact (hWind.2.2.1 Q_far hSimp_far.1 (polyArcSet2D A₁_dir) hPreA1 hDisj_A1_Qfar
      z hz (A₁_dir[0]'hA1_len0) hMem_a1).trans hw0

  obtain ⟨tris_far, tris_mid, hPT_far, hPT_mid, hUnion_fm, hInter_fm, hDisj_int_far⟩ :=
    binary_polygon_winding_split hWind hMeisters Q_far Q_mid A₂_dir
      D_rest (polyEdgeSet2D Q_rest) (wRay Q_rest)
      hSimp_far hSimp_mid hSubSq_far hSubSq_mid hProp_A2
      hSubSq_Drest hPT_rest.2.2.2.1
      (fun x hx => hPT_rest.2.2.2.2.1 x hx.2)
      (fun p hp => (hA2dir_in_rest hp).1)
      (by
        intro p hp
        refine ⟨?_, ?_⟩
        · change p ∈ polyEdgeSet2D (B_far.dropLast ++ A₂_dir.dropLast)
          rw [hEdge_far]; exact Or.inr hp
        · rw [hEdge_mid]; exact Or.inr (Or.inr hp))
      (by
        rintro p ⟨hpE, hpNotB⟩
        change p ∈ polyEdgeSet2D (B_far.dropLast ++ A₂_dir.dropLast) at hpE
        rw [hEdge_far] at hpE
        rcases hpE with hpBf | hpA2
        · rw [hSet_Bf] at hpBf
          exact absurd ((hSubBdry_Img _ _).1 hpBf) hpNotB
        · exact Or.inl hpA2)
      (by
        rintro p ⟨hpE, hpNotB⟩
        rw [hEdge_mid] at hpE
        rcases hpE with (hpBb | hpA1) | (hpBt | hpA2)
        · rw [hSet_Bb] at hpBb
          exact absurd ((hSubBdry_Img _ _).1 hpBb) hpNotB
        · right
          change p ∈ polyEdgeSet2D (B_rest.dropLast ++ A₁_dir.dropLast)
          rw [hEdge_rest]; exact Or.inr hpA1
        · rw [hSet_Bt] at hpBt
          exact absurd ((hSubBdry_Img _ _).1 hpBt) hpNotB
        · exact Or.inl hpA2)
      (by
        rw [hBdry_Qfar_eq, hBdry_Qmid_eq, hBdry_Drest, hBdry_Qrest_eq,
          hSet_Bf, hSet_Bb, hSet_Bt, hSet_Br]
        ext p
        constructor
        · rintro (⟨s, ⟨hs_lo, hs_hi⟩, rfl⟩ | (⟨s, ⟨hs_lo, hs_hi⟩, rfl⟩ | ⟨s, ⟨hs_lo, hs_hi⟩, rfl⟩))
          · exact ⟨s, ⟨by linarith, by linarith⟩, rfl⟩
          · exact ⟨s, ⟨by linarith, hs_hi⟩, rfl⟩
          · exact ⟨s, ⟨hs_lo, by linarith⟩, rfl⟩
        · rintro ⟨s, ⟨hs_lo, hs_hi⟩, rfl⟩
          rcases le_or_gt s u_c2 with hs_c2 | hs_c2
          · exact Or.inr (Or.inr ⟨s, ⟨hs_lo, hs_c2⟩, rfl⟩)
          · rcases le_or_gt s u_d2 with hs_d2 | hs_d2
            · exact Or.inl ⟨s, ⟨le_of_lt hs_c2, hs_d2⟩, rfl⟩
            · exact Or.inr (Or.inl ⟨s, ⟨le_of_lt hs_d2, hs_hi⟩, rfl⟩))
      (by
        rw [hBdry_Qfar_eq, hBdry_Qmid_eq, hSet_Bf, hSet_Bb, hSet_Bt]
        rintro p ⟨⟨s₁, ⟨hs₁_lo, hs₁_hi⟩, rfl⟩,
          (⟨s₂, ⟨hs₂_lo, hs₂_hi⟩, hEq⟩ | ⟨s₂, ⟨hs₂_lo, hs₂_hi⟩, hEq⟩)⟩
        · have hs_eq : s₁ = s₂ :=
            hInj_rest (by linarith) (by linarith) (by linarith) hs₂_hi hEq.symm
          have hs₁_d2 : s₁ = u_d2 := by linarith
          rw [hs₁_d2, ← hd2_eq]
          exact hMem_d2
        · have hs_eq : s₁ = s₂ :=
            hInj_rest (by linarith) (by linarith) hs₂_lo (by linarith) hEq.symm
          have hs₁_c2 : s₁ = u_c2 := by linarith
          rw [hs₁_c2, ← hc2_eq]
          exact hMem_c2)
      (by
        intro p hpE
        change p ∈ polyEdgeSet2D (B_rest.dropLast ++ A₁_dir.dropLast) at hpE
        rw [hEdge_rest] at hpE
        rcases hpE with hpBr | hpA1
        · rw [hSet_Br] at hpBr
          rcases hpBr with ⟨s, ⟨hs_lo, hs_hi⟩, rfl⟩
          rcases le_or_gt s u_c2 with hs_c2 | hs_c2
          · right; rw [hEdge_mid, hSet_Bt]
            exact Or.inr (Or.inl ⟨s, ⟨hs_lo, hs_c2⟩, rfl⟩)
          · rcases le_or_gt s u_d2 with hs_d2 | hs_d2
            · left
              change sqPerimParam 1 s ∈ polyEdgeSet2D (B_far.dropLast ++ A₂_dir.dropLast)
              rw [hEdge_far, hSet_Bf]
              exact Or.inl ⟨s, ⟨le_of_lt hs_c2, hs_d2⟩, rfl⟩
            · right; rw [hEdge_mid, hSet_Bb]
              exact Or.inl (Or.inl ⟨s, ⟨le_of_lt hs_d2, hs_hi⟩, rfl⟩)
        · right; rw [hEdge_mid]
          exact Or.inl (Or.inr hpA1))
      (by
        rintro z ⟨hzQr, hzNotB⟩
        change z ∈ polyEdgeSet2D (B_rest.dropLast ++ A₁_dir.dropLast) at hzQr
        rw [hEdge_rest] at hzQr
        rcases hzQr with hzBr | hzA1
        · rw [hSet_Br] at hzBr
          exact absurd ((hSubBdry_Img _ _).1 hzBr) hzNotB
        · exact ⟨Set.disjoint_left.mp hDisj_A1_Qfar hzA1, hWRay_Qfar_on_A1 z hzA1⟩)
      hDir_far
      (by
        intro h0 h1
        obtain ⟨hMidMem, hm1, hm2⟩ := (hArcProps A₂_dir hProp_A2).2.2.2 h0 h1
        let mid := (1 / 2 : ℝ) • (A₂_dir[0]'h0) + (1 / 2 : ℝ) • (A₂_dir[1]'h1)
        have hMidNotBdry : mid ∉ bdrySq := by
          intro hmax
          have : max (|mid.1|) (|mid.2|) < 1 := max_lt hm1 hm2
          change max (|mid.1|) (|mid.2|) = 1 at hmax
          linarith
        obtain ⟨hMidRest, hMidNotA1⟩ := hA2dir_in_rest hMidMem
        have hMidNotQr : mid ∉ polyEdgeSet2D Q_rest := by
          intro hInQr
          change mid ∈ polyEdgeSet2D (B_rest.dropLast ++ A₁_dir.dropLast) at hInQr
          rw [hEdge_rest] at hInQr
          rcases hInQr with hInBr | hInA1
          · rw [hSet_Br] at hInBr
            exact hMidNotBdry ((hSubBdry_Img _ _).1 hInBr)
          · exact hMidNotA1 hInA1
        have hwMid : wRay Q_rest mid = 1 :=
          (hPT_rest.2.2.2.2.1 mid hMidNotQr).1.mp hMidRest
        obtain ⟨r_e, hr_e, hBall_re⟩ :=
          Metric.isOpen_iff.mp hCl_edge_rest.isOpen_compl mid hMidNotQr
        let r₀ : ℝ := min r_e (min (1 - |mid.1|) (1 - |mid.2|))
        have hr₀ : 0 < r₀ := lt_min hr_e (lt_min (by linarith) (by linarith))
        have hDisjBall : Disjoint (Metric.ball mid r₀) (polyEdgeSet2D Q_rest) := by
          rw [Set.disjoint_left]
          intro x hx
          have hx_re : x ∈ Metric.ball mid r_e :=
            Metric.ball_subset_ball (min_le_left _ _) hx
          exact hBall_re hx_re
        refine ⟨r₀, hr₀, ?_⟩
        intro x hx
        have hr₀_1 : r₀ ≤ 1 - |mid.1| :=
          le_trans (min_le_right _ _) (min_le_left _ _)
        have hr₀_2 : r₀ ≤ 1 - |mid.2| :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        obtain ⟨hx1, hx2, _⟩ := hBallInOpenSq mid r₀ hm1 hm2 hr₀_1 hr₀_2 x hx
        have hxNotQr : x ∉ polyEdgeSet2D Q_rest := Set.disjoint_left.mp hDisjBall hx
        have hwx : wRay Q_rest x = 1 :=
          (hWind.2.2.1 Q_rest hSimp_rest.1 (Metric.ball mid r₀)
            (convex_ball mid r₀).isPreconnected hDisjBall
            x hx mid (Metric.mem_ball_self hr₀)).trans hwMid
        exact ⟨hx1, hx2, hxNotQr, hwx⟩)
      (by
        intro x
        have hAdd1 := hCrossAdd u_b1 u_c2 u_d2 (by linarith) huc hud (by linarith) x
        have hAdd2 := hCrossAdd u_b1 u_d2 (u_a1 + 8) (by linarith) (by linarith) hua8
          (by linarith) x
        change chainCrossInt B_top x + chainCrossInt B_far x =
          chainCrossInt (bdryChain2D u_b1 u_d2) x at hAdd1
        change chainCrossInt (bdryChain2D u_b1 u_d2) x + chainCrossInt B_bot x =
          chainCrossInt B_rest x at hAdd2
        change wRay (B_far.dropLast ++ A₂_dir.dropLast) x + wRay Q_mid x =
          wRay (B_rest.dropLast ++ A₁_dir.dropLast) x
        rw [hWRay_far x, hWRay_mid x, hWRay_rest x]
        omega)

  let D_far : Set (ℝ × ℝ) := ⋃ t ∈ tris_far, triHull2D t
  let D_mid : Set (ℝ × ℝ) := ⋃ t ∈ tris_mid, triHull2D t

  obtain ⟨hCl_far, _, hBdry_Dfar⟩ := hPoly_Dfar_fn 1 tris_far hPT_far
  obtain ⟨hCl_mid, _, _⟩ := hPoly_Dmid_fn 1 tris_mid hPT_mid

  
  
  
  have hUnion_all : D_far ∪ D_mid ∪ D_clean = closedSquare2 1 := by
    rw [hUnion_fm, hUnion_rc]

  have hDisj_A1_Dfar : Disjoint (polyArcSet2D A₁_dir) D_far := by
    rw [Set.disjoint_left]
    intro p hpA1 hpDf
    by_cases hpB : p ∈ bdrySq
    · have hpDfB : p ∈ D_far ∩ bdrySq := ⟨hpDf, hpB⟩
      rw [hBdry_Dfar, hBdry_Qfar_eq, hSet_Bf] at hpDfB
      rcases hpDfB with ⟨s, ⟨hs_lo, hs_hi⟩, rfl⟩
      rcases (hProp_A1.2.2.2.2.2 _ hpA1).mp hpB with ⟨_, hEq0 | hEqL⟩
      · rw [ha1_eq, ← hSqAdd8 u_a1] at hEq0
        have := hInj_rest (by linarith) (by linarith) (by linarith) le_rfl hEq0
        linarith
      · rw [hb1_eq] at hEqL
        have := hInj_rest (by linarith) (by linarith) le_rfl (by linarith) hEqL
        linarith
    · have hpQrInt : p ∈ polyEdgeSet2D Q_rest \ bdrySq := by
        refine ⟨?_, hpB⟩
        change p ∈ polyEdgeSet2D (B_rest.dropLast ++ A₁_dir.dropLast)
        rw [hEdge_rest]; exact Or.inr hpA1
      exact Set.disjoint_left.mp hDisj_int_far hpQrInt hpDf

  have hDisj_fc : Disjoint D_far D_clean := by
    rw [Set.disjoint_left]
    intro p hpDf hpDc
    have hpDr : p ∈ D_rest := by
      rw [← hUnion_fm]
      exact Or.inl hpDf
    have hpA1 : p ∈ polyArcSet2D A₁_dir := by
      rw [← hInter_rc]
      exact ⟨hpDr, hpDc⟩
    exact Set.disjoint_left.mp hDisj_A1_Dfar hpA1 hpDf

  have hInter_mc : D_mid ∩ D_clean = polyArcSet2D A₁_dir := by
    ext p
    constructor
    · rintro ⟨hpDm, hpDc⟩
      have hpDr : p ∈ D_rest := by
        rw [← hUnion_fm]
        exact Or.inr hpDm
      rw [← hInter_rc]
      exact ⟨hpDr, hpDc⟩
    · intro hpA1
      have hpRc : p ∈ D_rest ∩ D_clean := by rwa [hInter_rc]
      have hpU : p ∈ D_far ∪ D_mid := by rw [hUnion_fm]; exact hpRc.1
      rcases hpU with hpDf | hpDm
      · exact absurd hpDf (Set.disjoint_left.mp hDisj_A1_Dfar hpA1)
      · exact ⟨hpDm, hpRc.2⟩

  have hDichot : ∀ idx : Fin arcPairs.length, idx ≠ idx_star →
      ∀ B : List (ℝ × ℝ),
        (B = (arcPairs[idx.val]'idx.isLt).1 ∨ B = (arcPairs[idx.val]'idx.isLt).2) →
        (polyArcSet2D B ⊆ D_far \ polyArcSet2D A₂_dir ∨
         polyArcSet2D B ⊆ D_mid \ (polyArcSet2D A₁_dir ∪ polyArcSet2D A₂_dir)) := by
    intro idx hNeIdx B hB_mem
    obtain ⟨hPropB, hDisjB_A1_raw, hDisjB_A2_raw⟩ := hOtherArcs idx hNeIdx B hB_mem
    have hDisjB_A1 : Disjoint (polyArcSet2D B) (polyArcSet2D A₁_dir) := by
      rwa [hSet_A1]
    have hDisjB_A2 : Disjoint (polyArcSet2D B) (polyArcSet2D A₂_dir) := by
      rwa [hSet_A2]
    have hB_in_rest : polyArcSet2D B ⊆ D_rest \ polyArcSet2D A₁_dir :=
      hExcludeClean B hPropB hDisjB_A1 (hNoSubArc B (Or.inr ⟨idx, hNeIdx, hB_mem⟩))
    have hPreB : IsPreconnected (polyArcSet2D B) :=
      (hChainRev B (hArcProps B hPropB).2.1).2.2.1
    have hSubFM : polyArcSet2D B ⊆ D_far ∪ D_mid := by
      rw [hUnion_fm]
      exact fun p hp => (hB_in_rest hp).1
    have hEmpFM : polyArcSet2D B ∩ (D_far ∩ D_mid) = ∅ := by
      rw [hInter_fm]
      exact Set.disjoint_iff_inter_eq_empty.mp hDisjB_A2
    rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hPreB)
        D_far D_mid hCl_far hCl_mid hSubFM hEmpFM with hInFar | hInMid
    · left
      exact fun p hp => ⟨hInFar hp, Set.disjoint_left.mp hDisjB_A2 hp⟩
    · right
      refine fun p hp => ⟨hInMid hp, ?_⟩
      rintro (hpA1 | hpA2)
      · exact (hB_in_rest hp).2 hpA1
      · exact Set.disjoint_left.mp hDisjB_A2 hp hpA2

  exact ⟨idx_star, A₁, A₂, A₁_dir, A₂_dir, u_a1, u_b1, u_c2, u_d2,
    tris_far, tris_mid, tris_clean,
    hPair_star, hProp_A1, hProp_A2, hSet_A1, hSet_A2,
    hu0, hu8, hub, huc, hud, hua8, hEnd_A1, hEnd_A2,
    hSimp_far, hPT_far, hSimp_mid, hPT_mid, hSimp_clean, hPT_clean,
    hUnion_all, hInter_fm, hInter_mc, hDisj_fc, hDichot⟩


theorem clip_pair_common_triangulation_refinement : CommonTriRefinementProp :=
by
  have hItePos : ∀ {α : Type _} {P : Prop} [Decidable P] {a b : α},
      P → (if P then a else b) = a := by
    intro _ _ _ _ _ h
    split_ifs
    rfl

  have hIteNeg : ∀ {α : Type _} {P : Prop} [Decidable P] {a b : α},
      ¬ P → (if P then a else b) = b := by
    intro _ _ _ _ _ h
    split_ifs
    rfl

  have hConvGe : ∀ (n : ℝ × ℝ) (c : ℝ), Convex ℝ {p : ℝ × ℝ | c ≤ dot2D n p} := by
    intro n c x hx y hy a b ha hb hab
    change c ≤ dot2D n (a • x + b • y)
    have hx' : c ≤ dot2D n x := hx
    have hy' : c ≤ dot2D n y := hy
    have hlin : dot2D n (a • x + b • y) = a * dot2D n x + b * dot2D n y := by
      dsimp [dot2D]; ring
    rw [hlin]
    calc c = (a + b) * c := by rw [hab, one_mul]
      _ = a * c + b * c := by ring
      _ ≤ a * dot2D n x + b * dot2D n y :=
        add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)

  have hConvLe : ∀ (n : ℝ × ℝ) (c : ℝ), Convex ℝ {p : ℝ × ℝ | dot2D n p ≤ c} := by
    intro n c x hx y hy a b ha hb hab
    change dot2D n (a • x + b • y) ≤ c
    have hx' : dot2D n x ≤ c := hx
    have hy' : dot2D n y ≤ c := hy
    have hlin : dot2D n (a • x + b • y) = a * dot2D n x + b * dot2D n y := by
      dsimp [dot2D]; ring
    rw [hlin]
    calc a * dot2D n x + b * dot2D n y
        ≤ a * c + b * c :=
          add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
      _ = (a + b) * c := by ring
      _ = c := by rw [hab, one_mul]

  have hTriSub : ∀ (S : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) {C : Set (ℝ × ℝ)},
      Convex ℝ C → S.1 ∈ C → S.2.1 ∈ C → S.2.2 ∈ C → triHull2D S ⊆ C := by
    intro S C hConv h1 h2 h3
    refine convexHull_min ?_ hConv
    rintro q (rfl | rfl | rfl)
    · exact h1
    · exact h2
    · exact h3

  have hVertsMem : ∀ (S : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      S.1 ∈ triHull2D S ∧ S.2.1 ∈ triHull2D S ∧ S.2.2 ∈ triHull2D S := by
    intro S
    exact ⟨subset_convexHull ℝ _ (by simp),
      subset_convexHull ℝ _ (by simp),
      subset_convexHull ℝ _ (by simp)⟩

  have hBaryIff : ∀ (S : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ),
      p ∈ triHull2D S ↔
        ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          α • S.1 + β • S.2.1 + γ • S.2.2 = p := by
    intro S p
    constructor
    · intro hp
      let B : Set (ℝ × ℝ) := {q | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        α • S.1 + β • S.2.1 + γ • S.2.2 = q}
      have hSub : triHull2D S ⊆ B := by
        refine hTriSub S ?_ ?_ ?_ ?_
        · rintro q₁ ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩
                 q₂ ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, rfl⟩ a b ha hb hab
          refine ⟨a * α₁ + b * α₂, a * β₁ + b * β₂, a * γ₁ + b * γ₂,
            add_nonneg (mul_nonneg ha hα₁) (mul_nonneg hb hα₂),
            add_nonneg (mul_nonneg ha hβ₁) (mul_nonneg hb hβ₂),
            add_nonneg (mul_nonneg ha hγ₁) (mul_nonneg hb hγ₂), ?_, ?_⟩
          · calc (a * α₁ + b * α₂) + (a * β₁ + b * β₂) + (a * γ₁ + b * γ₂)
                = a * (α₁ + β₁ + γ₁) + b * (α₂ + β₂ + γ₂) := by ring
              _ = 1 := by rw [hsum₁, hsum₂]; linarith
          · ext <;> simp <;> ring
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by ext <;> simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by ext <;> simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by ext <;> simp⟩
      exact hSub hp
    · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, hp⟩
      refine mem_convexHull_of_exists_fintype
        (![α, β, γ] : Fin 3 → ℝ) (![S.1, S.2.1, S.2.2] : Fin 3 → ℝ × ℝ) ?_ ?_ ?_ ?_
      · intro i; fin_cases i <;> simp [hα, hβ, hγ]
      · rw [Fin.sum_univ_three]; exact hsum
      · intro i; fin_cases i <;> simp
      · rw [Fin.sum_univ_three]; exact hp

  have hSepInt : ∀ {S₁ S₂ : Set (ℝ × ℝ)} (v : ℝ × ℝ) (d : ℝ),
      0 < v.1 ^ 2 + v.2 ^ 2 →
      (∀ q ∈ S₁, dot2D v q ≤ d) →
      (∀ q ∈ S₂, d ≤ dot2D v q) →
      Disjoint (interior S₁) (interior S₂) := by
    intro S₁ S₂ v d hv hS₁ hS₂
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hle₁ : dot2D v x ≤ d := hS₁ x (interior_subset hx₁)
    have hle₂ : d ≤ dot2D v x := hS₂ x (interior_subset hx₂)
    have hEq : dot2D v x = d := le_antisymm hle₁ hle₂
    let ψ : ℝ → ℝ × ℝ := fun t => (x.1 + t * v.1, x.2 + t * v.2)
    have hCont : Continuous ψ :=
      (continuous_const.add (continuous_id.mul continuous_const)).prodMk
        (continuous_const.add (continuous_id.mul continuous_const))
    have hOpenPre : IsOpen (ψ ⁻¹' interior S₁) := isOpen_interior.preimage hCont
    have hZeroMem : (0 : ℝ) ∈ ψ ⁻¹' interior S₁ := by
      change ψ 0 ∈ interior S₁
      have h0 : ψ 0 = x := by ext <;> simp [ψ]
      rwa [h0]
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hOpenPre 0 hZeroMem
    let t₀ : ℝ := ε / 2
    have ht₀_pos : 0 < t₀ := by dsimp [t₀]; linarith
    have ht₀_ball : t₀ ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      dsimp [t₀]; linarith
    have hψ_in : ψ t₀ ∈ S₁ := interior_subset (hBall ht₀_ball)
    have hψ_le : dot2D v (ψ t₀) ≤ d := hS₁ (ψ t₀) hψ_in
    have hψ_val : dot2D v (ψ t₀) = dot2D v x + t₀ * (v.1 ^ 2 + v.2 ^ 2) := by
      dsimp [ψ, dot2D]; ring
    rw [hψ_val, hEq] at hψ_le
    nlinarith

  
  have hClosedUnion : ∀ L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      IsClosed (⋃ τ ∈ L, triHull2D τ) := by
    have hTriClosed : ∀ τ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), IsClosed (triHull2D τ) := by
      intro τ
      have hFin : ({τ.1, τ.2.1, τ.2.2} : Set (ℝ × ℝ)).Finite :=
        ((Set.finite_singleton τ.2.2).insert τ.2.1).insert τ.1
      exact (Set.Finite.isCompact_convexHull ℝ hFin).isClosed
    intro L
    induction L with
    | nil =>
      have hEmp : (⋃ τ ∈ ([] : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))), triHull2D τ) = ∅ := by simp
      rw [hEmp]
      exact isClosed_empty
    | cons τ₀ rest ih =>
      have hSplit :
          (⋃ τ ∈ (τ₀ :: rest), triHull2D τ) = triHull2D τ₀ ∪ (⋃ τ ∈ rest, triHull2D τ) := by
        ext p
        simp only [List.mem_cons, Set.mem_iUnion, Set.mem_union, exists_prop]
        constructor
        · rintro ⟨τ, rfl | hrest, hp⟩
          · exact Or.inl hp
          · exact Or.inr ⟨τ, hrest, hp⟩
        · rintro (hp | ⟨τ, hrest, hp⟩)
          · exact ⟨τ₀, Or.inl rfl, hp⟩
          · exact ⟨τ, Or.inr hrest, hp⟩
      rw [hSplit]
      exact (hTriClosed τ₀).union ih

  have hInwardSpec : ∀ (U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (U.2.1 - U.1) (U.2.2 - U.1) →
      let A := U.1; let B := U.2.1; let D := U.2.2
      let n1 : ℝ × ℝ := (-(B.2 - A.2), B.1 - A.1)
      let n2 : ℝ × ℝ := (-(D.2 - B.2), D.1 - B.1)
      let n3 : ℝ × ℝ := (-(A.2 - D.2), A.1 - D.1)
      (∀ p : ℝ × ℝ,
        p ∈ triHull2D U ↔
          (dot2D n1 A ≤ dot2D n1 p ∧ dot2D n2 B ≤ dot2D n2 p ∧ dot2D n3 D ≤ dot2D n3 p)) ∧
      (∀ F : Set (ℝ × ℝ), IsClosed F →
        (∀ q : ℝ × ℝ, dot2D n1 A < dot2D n1 q → dot2D n2 B < dot2D n2 q →
          dot2D n3 D < dot2D n3 q → q ∈ F) →
        triHull2D U ⊆ F) := by
    intro U hΔ
    let A := U.1; let B := U.2.1; let D := U.2.2
    let n1 : ℝ × ℝ := (-(B.2 - A.2), B.1 - A.1)
    let n2 : ℝ × ℝ := (-(D.2 - B.2), D.1 - B.1)
    let n3 : ℝ × ℝ := (-(A.2 - D.2), A.1 - D.1)
    let Δ := det2D (B - A) (D - A)
    have hΔ_pos : 0 < Δ := hΔ
    have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ_pos
    have hIff : ∀ p : ℝ × ℝ,
        p ∈ triHull2D U ↔
          (dot2D n1 A ≤ dot2D n1 p ∧ dot2D n2 B ≤ dot2D n2 p ∧ dot2D n3 D ≤ dot2D n3 p) := by
      intro p
      constructor
      · intro hp
        have hSub : triHull2D U ⊆
            {q : ℝ × ℝ | dot2D n1 A ≤ dot2D n1 q ∧ dot2D n2 B ≤ dot2D n2 q ∧
              dot2D n3 D ≤ dot2D n3 q} := by
          have hConv3 : Convex ℝ {q : ℝ × ℝ | dot2D n1 A ≤ dot2D n1 q ∧
              dot2D n2 B ≤ dot2D n2 q ∧ dot2D n3 D ≤ dot2D n3 q} :=
            (hConvGe n1 (dot2D n1 A)).inter
              ((hConvGe n2 (dot2D n2 B)).inter (hConvGe n3 (dot2D n3 D)))
          refine hTriSub U hConv3 ?_ ?_ ?_
          · refine ⟨le_rfl, ?_, ?_⟩
            · have h : dot2D n2 A - dot2D n2 B = Δ := by dsimp [n2, Δ, dot2D, det2D]; ring
              linarith
            · have h : dot2D n3 A - dot2D n3 D = 0 := by dsimp [n3, dot2D]; ring
              linarith
          · refine ⟨?_, le_rfl, ?_⟩
            · have h : dot2D n1 B - dot2D n1 A = 0 := by dsimp [n1, dot2D]; ring
              linarith
            · have h : dot2D n3 B - dot2D n3 D = Δ := by dsimp [n3, Δ, dot2D, det2D]; ring
              linarith
          · refine ⟨?_, ?_, le_rfl⟩
            · have h : dot2D n1 D - dot2D n1 A = Δ := by dsimp [n1, Δ, dot2D, det2D]; ring
              linarith
            · have h : dot2D n2 D - dot2D n2 B = 0 := by dsimp [n2, dot2D]; ring
              linarith
        exact hSub hp
      · rintro ⟨hc1, hc2, hc3⟩
        let l1 : ℝ := dot2D n1 p - dot2D n1 A
        let l2 : ℝ := dot2D n2 p - dot2D n2 B
        let l3 : ℝ := dot2D n3 p - dot2D n3 D
        have hl1 : 0 ≤ l1 := by dsimp [l1]; linarith
        have hl2 : 0 ≤ l2 := by dsimp [l2]; linarith
        have hl3 : 0 ≤ l3 := by dsimp [l3]; linarith
        have hSumL : l2 + l3 + l1 = Δ := by
          dsimp [l1, l2, l3, n1, n2, n3, Δ, dot2D, det2D]; ring
        have hRec1 : l2 * A.1 + l3 * B.1 + l1 * D.1 = Δ * p.1 := by
          dsimp [l1, l2, l3, n1, n2, n3, Δ, dot2D, det2D]; ring
        have hRec2 : l2 * A.2 + l3 * B.2 + l1 * D.2 = Δ * p.2 := by
          dsimp [l1, l2, l3, n1, n2, n3, Δ, dot2D, det2D]; ring
        rw [hBaryIff]
        refine ⟨l2 / Δ, l3 / Δ, l1 / Δ,
          div_nonneg hl2 (le_of_lt hΔ_pos),
          div_nonneg hl3 (le_of_lt hΔ_pos),
          div_nonneg hl1 (le_of_lt hΔ_pos), ?_, ?_⟩
        · calc l2 / Δ + l3 / Δ + l1 / Δ = (l2 + l3 + l1) / Δ := by ring
            _ = Δ / Δ := by rw [hSumL]
            _ = 1 := div_self hΔ_ne
        · ext
          · change (l2 / Δ) * A.1 + (l3 / Δ) * B.1 + (l1 / Δ) * D.1 = p.1
            calc (l2 / Δ) * A.1 + (l3 / Δ) * B.1 + (l1 / Δ) * D.1
                = (l2 * A.1 + l3 * B.1 + l1 * D.1) / Δ := by ring
              _ = (Δ * p.1) / Δ := by rw [hRec1]
              _ = p.1 := mul_div_cancel_left₀ p.1 hΔ_ne
          · change (l2 / Δ) * A.2 + (l3 / Δ) * B.2 + (l1 / Δ) * D.2 = p.2
            calc (l2 / Δ) * A.2 + (l3 / Δ) * B.2 + (l1 / Δ) * D.2
                = (l2 * A.2 + l3 * B.2 + l1 * D.2) / Δ := by ring
              _ = (Δ * p.2) / Δ := by rw [hRec2]
              _ = p.2 := mul_div_cancel_left₀ p.2 hΔ_ne
    refine ⟨hIff, ?_⟩
    intro F hClosed hStrict p hp
    obtain ⟨hc1, hc2, hc3⟩ := (hIff p).mp hp
    rw [← hClosed.closure_eq, mem_closure_iff]
    intro O hOpen hpO
    let g : ℝ × ℝ := ((A.1 + B.1 + D.1) / 3, (A.2 + B.2 + D.2) / 3)
    let φ : ℝ → ℝ × ℝ := fun t => ((1 - t) * p.1 + t * g.1, (1 - t) * p.2 + t * g.2)
    have hCont_φ : Continuous φ :=
      (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)).prodMk
      (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const))
    have hOpenPre : IsOpen (φ ⁻¹' O) := hOpen.preimage hCont_φ
    have hZeroMem : (0 : ℝ) ∈ φ ⁻¹' O := by
      change φ 0 ∈ O
      have h0 : φ 0 = p := by ext <;> simp [φ]
      rwa [h0]
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hOpenPre 0 hZeroMem
    let t₀ : ℝ := min (ε / 2) (1 / 2)
    have ht₀_pos : 0 < t₀ := lt_min (by linarith) (by norm_num)
    have ht₀_le1 : t₀ ≤ ε / 2 := min_le_left _ _
    have ht₀_le2 : t₀ ≤ 1 / 2 := min_le_right _ _
    have ht₀_ball : t₀ ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      linarith
    have hqO : φ t₀ ∈ O := hBall ht₀_ball
    have hl1_q : dot2D n1 (φ t₀) - dot2D n1 A =
        (1 - t₀) * (dot2D n1 p - dot2D n1 A) + t₀ * (Δ / 3) := by
      dsimp [φ, g, n1, Δ, dot2D, det2D]; ring
    have hl2_q : dot2D n2 (φ t₀) - dot2D n2 B =
        (1 - t₀) * (dot2D n2 p - dot2D n2 B) + t₀ * (Δ / 3) := by
      dsimp [φ, g, n2, Δ, dot2D, det2D]; ring
    have hl3_q : dot2D n3 (φ t₀) - dot2D n3 D =
        (1 - t₀) * (dot2D n3 p - dot2D n3 D) + t₀ * (Δ / 3) := by
      dsimp [φ, g, n3, Δ, dot2D, det2D]; ring
    have hqF : φ t₀ ∈ F := hStrict (φ t₀) (by nlinarith) (by nlinarith) (by nlinarith)
    exact ⟨φ t₀, hqO, hqF⟩

  
  have hFlatMapDisj : ∀ (xs : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (f : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      (∀ a b : Fin xs.length, a ≠ b →
        Disjoint (interior (triHull2D (xs[a.val]'a.isLt)))
                 (interior (triHull2D (xs[b.val]'b.isLt)))) →
      (∀ T ∈ xs, ∀ τ ∈ f T, triHull2D τ ⊆ triHull2D T) →
      (∀ T ∈ xs, ∀ i j : Fin (f T).length, i ≠ j →
        Disjoint (interior (triHull2D ((f T)[i.val]'i.isLt)))
                 (interior (triHull2D ((f T)[j.val]'j.isLt)))) →
      ∀ i j : Fin (xs.flatMap f).length, i ≠ j →
        Disjoint (interior (triHull2D ((xs.flatMap f)[i.val]'i.isLt)))
                 (interior (triHull2D ((xs.flatMap f)[j.val]'j.isLt))) := by
    intro xs f
    induction xs with
    | nil =>
      intro _ _ _ i
      exact Fin.elim0 i
    | cons T₀ rest ih =>
      intro hBase hSub hFib
      have hRestDisj : ∀ i j : Fin (rest.flatMap f).length, i ≠ j →
          Disjoint (interior (triHull2D ((rest.flatMap f)[i.val]'i.isLt)))
                   (interior (triHull2D ((rest.flatMap f)[j.val]'j.isLt))) := by
        refine ih ?_
          (fun T hT => hSub T (List.mem_cons_of_mem T₀ hT))
          (fun T hT => hFib T (List.mem_cons_of_mem T₀ hT))
        intro a b hab
        have h := hBase ⟨a.val + 1, Nat.succ_lt_succ a.isLt⟩
          ⟨b.val + 1, Nat.succ_lt_succ b.isLt⟩
          (fun heq => hab (Fin.ext (by have := Fin.mk.inj heq; omega)))
        simpa using h
      have hCross : ∀ τ₁ ∈ f T₀, ∀ τ₂ ∈ rest.flatMap f,
          Disjoint (interior (triHull2D τ₁)) (interior (triHull2D τ₂)) := by
        intro τ₁ hτ₁ τ₂ hτ₂
        obtain ⟨T₁, hT₁_mem, hτ₂_f⟩ := List.mem_flatMap.mp hτ₂
        obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp hT₁_mem
        have hDisj0k : Disjoint (interior (triHull2D T₀)) (interior (triHull2D T₁)) := by
          have h := hBase ⟨0, Nat.zero_lt_succ rest.length⟩
            ⟨k + 1, Nat.succ_lt_succ hk⟩
            (fun heq => by have := Fin.mk.inj heq; omega)
          simpa [hk_eq] using h
        exact hDisj0k.mono
          (interior_mono (hSub T₀ List.mem_cons_self τ₁ hτ₁))
          (interior_mono (hSub T₁ (List.mem_cons_of_mem T₀ hT₁_mem) τ₂ hτ₂_f))
      rw [List.flatMap_cons]
      intro i j hij
      have hi_len : i.val < (f T₀).length + (rest.flatMap f).length := by
        simpa only [List.length_append] using i.isLt
      have hj_len : j.val < (f T₀).length + (rest.flatMap f).length := by
        simpa only [List.length_append] using j.isLt
      by_cases hi : i.val < (f T₀).length <;> by_cases hj : j.val < (f T₀).length
      · rw [List.getElem_append_left hi, List.getElem_append_left hj]
        exact hFib T₀ List.mem_cons_self ⟨i.val, hi⟩ ⟨j.val, hj⟩
          (fun heq => hij (Fin.ext (Fin.mk.inj heq)))
      · rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
        exact hCross _ (List.getElem_mem _) _ (List.getElem_mem _)
      · rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
        exact (hCross _ (List.getElem_mem _) _ (List.getElem_mem _)).symm
      · have hi2 : i.val - (f T₀).length < (rest.flatMap f).length := by omega
        have hj2 : j.val - (f T₀).length < (rest.flatMap f).length := by omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hi),
            List.getElem_append_right (Nat.le_of_not_lt hj)]
        exact hRestDisj ⟨i.val - (f T₀).length, hi2⟩ ⟨j.val - (f T₀).length, hj2⟩
          (fun heq => hij (Fin.ext (by have := Fin.mk.inj heq; omega)))

  
  have hClipHalfSpec : ∀ (n : ℝ × ℝ) (c : ℝ) (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      let L := clipTriHalfPlane2D n c T
      (∀ τ ∈ L, 0 < det2D (τ.2.1 - τ.1) (τ.2.2 - τ.1)) ∧
      (∀ i j : Fin L.length, i ≠ j →
        Disjoint (interior (triHull2D (L[i.val]'i.isLt)))
                 (interior (triHull2D (L[j.val]'j.isLt)))) ∧
      (∀ τ ∈ L, triHull2D τ ⊆ triHull2D T ∧ ∀ p ∈ triHull2D τ, c ≤ dot2D n p) ∧
      (∀ p ∈ triHull2D T, c < dot2D n p → ∃ τ ∈ L, p ∈ triHull2D τ) := by
    have hRotDet : ∀ S : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        det2D ((rotTri2D S).2.1 - (rotTri2D S).1) ((rotTri2D S).2.2 - (rotTri2D S).1) =
          det2D (S.2.1 - S.1) (S.2.2 - S.1) := by
      intro S; dsimp [rotTri2D, det2D]; ring
    have hRotHull : ∀ S : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        triHull2D (rotTri2D S) = triHull2D S := by
      intro S
      dsimp [triHull2D, rotTri2D]
      congr 1
      ext q
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have hCutProps : ∀ (n : ℝ × ℝ) (c : ℝ) (S : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (A B : ℝ × ℝ),
        A ∈ triHull2D S → B ∈ triHull2D S →
        ((0 < dot2D n A - c ∧ dot2D n B - c < 0) ∨ (dot2D n A - c < 0 ∧ 0 < dot2D n B - c)) →
        let la := dot2D n A - c
        let lb := dot2D n B - c
        let t := la / (la - lb)
        let P := clipEdgeCut2D n c A B
        0 < t ∧ 0 < 1 - t ∧ P ∈ triHull2D S ∧ c ≤ dot2D n P := by
      intro n c S A B hA hB hOpp
      let la := dot2D n A - c
      let lb := dot2D n B - c
      let t := la / (la - lb)
      have ht_bounds : 0 < t ∧ 0 < 1 - t ∧ la - lb ≠ 0 := by
        rcases hOpp with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have hdiff : 0 < la - lb := by linarith
          have hne : la - lb ≠ 0 := ne_of_gt hdiff
          have h1t : 1 - t = (-lb) / (la - lb) := by dsimp [t]; field_simp; ring
          exact ⟨div_pos ha hdiff, h1t ▸ div_pos (by linarith) hdiff, hne⟩
        · have hdiff : 0 < lb - la := by linarith
          have hne : la - lb ≠ 0 := by linarith
          have ht_eq : t = (-la) / (lb - la) := by dsimp [t]; field_simp; ring
          have h1t : 1 - t = lb / (lb - la) := by dsimp [t]; field_simp; ring
          exact ⟨ht_eq ▸ div_pos (by linarith) hdiff, h1t ▸ div_pos hb hdiff, hne⟩
      obtain ⟨ht_pos, h1t_pos, hdiff_ne⟩ := ht_bounds
      have hP_mem : clipEdgeCut2D n c A B ∈ triHull2D S :=
        (convex_convexHull ℝ _) hA hB (le_of_lt h1t_pos) (le_of_lt ht_pos) (by ring)
      have hP_dot : dot2D n (clipEdgeCut2D n c A B) - c = 0 := by
        have hlin : dot2D n (clipEdgeCut2D n c A B) - c = (1 - t) * la + t * lb := by
          dsimp [clipEdgeCut2D, t, la, lb, dot2D]; ring
        rw [hlin]
        dsimp [t]
        field_simp
        ring
      exact ⟨ht_pos, h1t_pos, hP_mem, by linarith⟩

    have hCanonSpec : ∀ (n : ℝ × ℝ) (c : ℝ) (S : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        0 < det2D (S.2.1 - S.1) (S.2.2 - S.1) →
        ∀ L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
          clipTriCanonical2D n c S = some L →
          (∀ τ ∈ L, 0 < det2D (τ.2.1 - τ.1) (τ.2.2 - τ.1)) ∧
          (∀ i j : Fin L.length, i ≠ j →
            Disjoint (interior (triHull2D (L[i.val]'i.isLt)))
                     (interior (triHull2D (L[j.val]'j.isLt)))) ∧
          (∀ τ ∈ L, triHull2D τ ⊆ triHull2D S ∧ ∀ p ∈ triHull2D τ, c ≤ dot2D n p) ∧
          (∀ p ∈ triHull2D S, c ≤ dot2D n p → ∃ τ ∈ L, p ∈ triHull2D τ) := by
      intro n c S hΔ L hEq
      let X := S.1; let Y := S.2.1; let Z := S.2.2
      let lx := dot2D n X - c
      let ly := dot2D n Y - c
      let lz := dot2D n Z - c
      obtain ⟨hX_mem, hY_mem, hZ_mem⟩ := hVertsMem S
      have hDotBary : ∀ (α β γ : ℝ), α + β + γ = 1 →
          dot2D n (α • X + β • Y + γ • Z) - c = α * lx + β * ly + γ * lz := by
        intro α β γ hsum
        have hc_eq : c = (α + β + γ) * c := by rw [hsum, one_mul]
        calc dot2D n (α • X + β • Y + γ • Z) - c
            = dot2D n (α • X + β • Y + γ • Z) - (α + β + γ) * c := by rw [← hc_eq]
          _ = α * lx + β * ly + γ * lz := by dsimp [lx, ly, lz, dot2D]; ring
      dsimp only [clipTriCanonical2D] at hEq
      simp only [decide_eq_true_eq] at hEq
      change (if lx = 0 ∧ 0 < ly ∧ lz < 0 then some [(X, Y, clipEdgeCut2D n c Y Z)]
        else if lx = 0 ∧ ly < 0 ∧ 0 < lz then some [(X, clipEdgeCut2D n c Y Z, Z)]
        else if 0 < lx ∧ ly < 0 ∧ lz < 0 then
          some [(X, clipEdgeCut2D n c X Y, clipEdgeCut2D n c X Z)]
        else if lx < 0 ∧ 0 < ly ∧ 0 < lz then
          some [(clipEdgeCut2D n c X Y, Y, Z),
                (clipEdgeCut2D n c X Y, Z, clipEdgeCut2D n c X Z)]
        else none) = some L at hEq
      by_cases hB1 : lx = 0 ∧ 0 < ly ∧ lz < 0
      · 
        rw [hItePos hB1] at hEq
        injection hEq with hEq
        subst hEq
        rcases hB1 with ⟨hlx, hly, hlz⟩
        let P := clipEdgeCut2D n c Y Z
        let t := ly / (ly - lz)
        obtain ⟨ht_pos, _, hP_mem, hP_dot⟩ := hCutProps n c S Y Z hY_mem hZ_mem (Or.inl ⟨hly, hlz⟩)
        have hDetP : 0 < det2D (Y - X) (P - X) := by
          have hEqD : det2D (Y - X) (P - X) = t * det2D (Y - X) (Z - X) := by
            dsimp [P, clipEdgeCut2D, t, ly, lz, det2D]; ring
          rw [hEqD]
          exact mul_pos ht_pos hΔ
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro τ hτ; rw [List.mem_singleton.mp hτ]; exact hDetP
        · intro i j hij; fin_cases i; fin_cases j; exact absurd rfl hij
        · intro τ hτ; rw [List.mem_singleton.mp hτ]
          exact ⟨hTriSub (X, Y, P) (convex_convexHull ℝ _) hX_mem hY_mem hP_mem,
            hTriSub (X, Y, P) (hConvGe n c)
              (show c ≤ dot2D n X by dsimp [lx] at hlx; linarith)
              (show c ≤ dot2D n Y by dsimp [ly] at hly; linarith) hP_dot⟩
        · intro p hp hcp
          obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := (hBaryIff S p).mp hp
          have hlp : 0 ≤ β * ly + γ * lz := by
            have h := hDotBary α β γ hsum
            rw [hlx] at h
            linarith
          let μ := γ / t
          let ν := β + γ - μ
          have hμ_nonneg : 0 ≤ μ := div_nonneg hγ (le_of_lt ht_pos)
          have hμ_t : μ * t = γ := div_mul_cancel₀ γ (ne_of_gt ht_pos)
          have hμ_ly : μ * ly = γ * (ly - lz) := by
            have hly_ne : ly ≠ 0 := ne_of_gt hly
            have hdiff_ne : ly - lz ≠ 0 := by linarith
            dsimp [μ, t]; field_simp
          have hν_ly : ν * ly = β * ly + γ * lz := by
            dsimp [ν]; linarith [hμ_ly]
          have hν_nonneg : 0 ≤ ν := by nlinarith
          have hμ_sp : μ * (1 - t) + μ * t = μ := by ring
          have hcY : ν + μ * (1 - t) = β := by dsimp [ν]; linarith [hμ_sp, hμ_t]
          refine ⟨(X, Y, P), List.mem_singleton_self _, (hBaryIff (X, Y, P) _).mpr ?_⟩
          refine ⟨α, ν, μ, hα, hν_nonneg, hμ_nonneg, by dsimp [ν]; linarith, ?_⟩
          calc α • X + ν • Y + μ • P
              = α • X + (ν + μ * (1 - t)) • Y + (μ * t) • Z := by
                  dsimp [P, clipEdgeCut2D, t, ly, lz]; ext <;> simp <;> ring
            _ = α • X + β • Y + γ • Z := by rw [hcY, hμ_t]
      · rw [hIteNeg hB1] at hEq
        by_cases hB2 : lx = 0 ∧ ly < 0 ∧ 0 < lz
        · 
          rw [hItePos hB2] at hEq
          injection hEq with hEq
          subst hEq
          rcases hB2 with ⟨hlx, hly, hlz⟩
          let P := clipEdgeCut2D n c Y Z
          let t := ly / (ly - lz)
          obtain ⟨_, h1t_pos, hP_mem, hP_dot⟩ :=
            hCutProps n c S Y Z hY_mem hZ_mem (Or.inr ⟨hly, hlz⟩)
          have hDetP : 0 < det2D (P - X) (Z - X) := by
            have hEqD : det2D (P - X) (Z - X) = (1 - t) * det2D (Y - X) (Z - X) := by
              dsimp [P, clipEdgeCut2D, t, ly, lz, det2D]; ring
            rw [hEqD]
            exact mul_pos h1t_pos hΔ
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro τ hτ; rw [List.mem_singleton.mp hτ]; exact hDetP
          · intro i j hij; fin_cases i; fin_cases j; exact absurd rfl hij
          · intro τ hτ; rw [List.mem_singleton.mp hτ]
            exact ⟨hTriSub (X, P, Z) (convex_convexHull ℝ _) hX_mem hP_mem hZ_mem,
              hTriSub (X, P, Z) (hConvGe n c)
                (show c ≤ dot2D n X by dsimp [lx] at hlx; linarith)
                hP_dot (show c ≤ dot2D n Z by dsimp [lz] at hlz; linarith)⟩
          · intro p hp hcp
            obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := (hBaryIff S p).mp hp
            have hlp : 0 ≤ β * ly + γ * lz := by
              have h := hDotBary α β γ hsum
              rw [hlx] at h
              linarith
            let μ := β / (1 - t)
            let ν := β + γ - μ
            have hμ_nonneg : 0 ≤ μ := div_nonneg hβ (le_of_lt h1t_pos)
            have hμ_1t : μ * (1 - t) = β := div_mul_cancel₀ β (ne_of_gt h1t_pos)
            have h1t_eq : 1 - t = lz / (lz - ly) := by
              have hdiff_ne : ly - lz ≠ 0 := by linarith
              have hdiff_ne' : lz - ly ≠ 0 := by linarith
              dsimp [t]; field_simp; ring
            have hμ_lz : μ * lz = β * (lz - ly) := by
              have hlz_ne : lz ≠ 0 := ne_of_gt hlz
              have hdiff_ne' : lz - ly ≠ 0 := by linarith
              dsimp [μ]; rw [h1t_eq]; field_simp
            have hν_lz : ν * lz = β * ly + γ * lz := by
              dsimp [ν]; linarith [hμ_lz]
            have hν_nonneg : 0 ≤ ν := by nlinarith
            have hμ_sp : μ * (1 - t) + μ * t = μ := by ring
            have hcZ : μ * t + ν = γ := by dsimp [ν]; linarith [hμ_sp, hμ_1t]
            refine ⟨(X, P, Z), List.mem_singleton_self _, (hBaryIff (X, P, Z) _).mpr ?_⟩
            refine ⟨α, μ, ν, hα, hμ_nonneg, hν_nonneg, by dsimp [ν]; linarith, ?_⟩
            calc α • X + μ • P + ν • Z
                = α • X + (μ * (1 - t)) • Y + (μ * t + ν) • Z := by
                    dsimp [P, clipEdgeCut2D, t, ly, lz]; ext <;> simp <;> ring
              _ = α • X + β • Y + γ • Z := by rw [hμ_1t, hcZ]
        · rw [hIteNeg hB2] at hEq
          by_cases hB3 : 0 < lx ∧ ly < 0 ∧ lz < 0
          · 
            rw [hItePos hB3] at hEq
            injection hEq with hEq
            subst hEq
            rcases hB3 with ⟨hlx, hly, hlz⟩
            let P1 := clipEdgeCut2D n c X Y
            let P2 := clipEdgeCut2D n c X Z
            let t1 := lx / (lx - ly)
            let t2 := lx / (lx - lz)
            obtain ⟨ht1_pos, _, hP1_mem, hP1_dot⟩ :=
              hCutProps n c S X Y hX_mem hY_mem (Or.inl ⟨hlx, hly⟩)
            obtain ⟨ht2_pos, _, hP2_mem, hP2_dot⟩ :=
              hCutProps n c S X Z hX_mem hZ_mem (Or.inl ⟨hlx, hlz⟩)
            have hDetP : 0 < det2D (P1 - X) (P2 - X) := by
              have hEqD : det2D (P1 - X) (P2 - X) = t1 * t2 * det2D (Y - X) (Z - X) := by
                dsimp [P1, P2, clipEdgeCut2D, t1, t2, lx, ly, lz, det2D]; ring
              rw [hEqD]
              exact mul_pos (mul_pos ht1_pos ht2_pos) hΔ
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro τ hτ; rw [List.mem_singleton.mp hτ]; exact hDetP
            · intro i j hij; fin_cases i; fin_cases j; exact absurd rfl hij
            · intro τ hτ; rw [List.mem_singleton.mp hτ]
              exact ⟨hTriSub (X, P1, P2) (convex_convexHull ℝ _) hX_mem hP1_mem hP2_mem,
                hTriSub (X, P1, P2) (hConvGe n c)
                  (show c ≤ dot2D n X by dsimp [lx] at hlx; linarith) hP1_dot hP2_dot⟩
            · intro p hp hcp
              obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := (hBaryIff S p).mp hp
              have hlp : 0 ≤ α * lx + β * ly + γ * lz := by
                have h := hDotBary α β γ hsum
                linarith
              let μ1 := β / t1
              let μ2 := γ / t2
              let μ0 := 1 - μ1 - μ2
              have hμ1_nonneg : 0 ≤ μ1 := div_nonneg hβ (le_of_lt ht1_pos)
              have hμ2_nonneg : 0 ≤ μ2 := div_nonneg hγ (le_of_lt ht2_pos)
              have hμ1_t1 : μ1 * t1 = β := div_mul_cancel₀ β (ne_of_gt ht1_pos)
              have hμ2_t2 : μ2 * t2 = γ := div_mul_cancel₀ γ (ne_of_gt ht2_pos)
              have hμ1_lx : μ1 * lx = β * (lx - ly) := by
                have hlx_ne : lx ≠ 0 := ne_of_gt hlx
                have hd1 : lx - ly ≠ 0 := by linarith
                dsimp [μ1, t1]; field_simp
              have hμ2_lx : μ2 * lx = γ * (lx - lz) := by
                have hlx_ne : lx ≠ 0 := ne_of_gt hlx
                have hd2 : lx - lz ≠ 0 := by linarith
                dsimp [μ2, t2]; field_simp
              have hμ0_lx : μ0 * lx = α * lx + β * ly + γ * lz := by
                have h1_eq : (1 : ℝ) * lx = (α + β + γ) * lx := by rw [hsum, one_mul]
                dsimp [μ0]
                linarith [h1_eq, hμ1_lx, hμ2_lx]
              have hμ0_nonneg : 0 ≤ μ0 := by nlinarith
              have h1_sp : μ1 * (1 - t1) + μ1 * t1 = μ1 := by ring
              have h2_sp : μ2 * (1 - t2) + μ2 * t2 = μ2 := by ring
              have hcX : μ0 + μ1 * (1 - t1) + μ2 * (1 - t2) = α := by
                dsimp [μ0]; linarith [h1_sp, h2_sp, hμ1_t1, hμ2_t2, hsum]
              refine ⟨(X, P1, P2), List.mem_singleton_self _, (hBaryIff (X, P1, P2) _).mpr ?_⟩
              refine ⟨μ0, μ1, μ2, hμ0_nonneg, hμ1_nonneg, hμ2_nonneg, by dsimp [μ0]; ring, ?_⟩
              calc μ0 • X + μ1 • P1 + μ2 • P2
                  = (μ0 + μ1 * (1 - t1) + μ2 * (1 - t2)) • X +
                      (μ1 * t1) • Y + (μ2 * t2) • Z := by
                      dsimp [P1, P2, clipEdgeCut2D, t1, t2, lx, ly, lz]; ext <;> simp <;> ring
                _ = α • X + β • Y + γ • Z := by rw [hcX, hμ1_t1, hμ2_t2]
          · rw [hIteNeg hB3] at hEq
            by_cases hB4 : lx < 0 ∧ 0 < ly ∧ 0 < lz
            · 
              rw [hItePos hB4] at hEq
              injection hEq with hEq
              subst hEq
              rcases hB4 with ⟨hlx, hly, hlz⟩
              let P1 := clipEdgeCut2D n c X Y
              let P2 := clipEdgeCut2D n c X Z
              let t1 := lx / (lx - ly)
              let t2 := lx / (lx - lz)
              obtain ⟨ht1_pos, h1t1_pos, hP1_mem, hP1_dot⟩ :=
                hCutProps n c S X Y hX_mem hY_mem (Or.inr ⟨hlx, hly⟩)
              obtain ⟨ht2_pos, h1t2_pos, hP2_mem, hP2_dot⟩ :=
                hCutProps n c S X Z hX_mem hZ_mem (Or.inr ⟨hlx, hlz⟩)
              have hDet1 : 0 < det2D (Y - P1) (Z - P1) := by
                have hEqD : det2D (Y - P1) (Z - P1) = (1 - t1) * det2D (Y - X) (Z - X) := by
                  dsimp [P1, clipEdgeCut2D, t1, lx, ly, det2D]; ring
                rw [hEqD]
                exact mul_pos h1t1_pos hΔ
              have hDet2 : 0 < det2D (Z - P1) (P2 - P1) := by
                have hEqD : det2D (Z - P1) (P2 - P1) =
                    t1 * (1 - t2) * det2D (Y - X) (Z - X) := by
                  dsimp [P1, P2, clipEdgeCut2D, t1, t2, lx, ly, lz, det2D]; ring
                rw [hEqD]
                exact mul_pos (mul_pos ht1_pos h1t2_pos) hΔ
              have hDisj01 :
                  Disjoint (interior (triHull2D (P1, Y, Z)))
                           (interior (triHull2D (P1, Z, P2))) := by
                let v : ℝ × ℝ := (-(Z.2 - P1.2), Z.1 - P1.1)
                let d := dot2D v P1
                have hv_pos : 0 < v.1 ^ 2 + v.2 ^ 2 := by
                  by_contra hv_le
                  have hv1 : Z.2 - P1.2 = 0 := by dsimp [v] at hv_le; nlinarith
                  have hv2 : Z.1 - P1.1 = 0 := by dsimp [v] at hv_le; nlinarith
                  have hZero : det2D (Z - P1) (P2 - P1) = 0 := by
                    dsimp [det2D]; linear_combination (P2.2 - P1.2) * hv2 - (P2.1 - P1.1) * hv1
                  linarith
                refine hSepInt v d hv_pos ?_ ?_
                · refine hTriSub (P1, Y, Z) (hConvLe v d) (show dot2D v P1 ≤ d from le_rfl) ?_ ?_
                  · change dot2D v Y ≤ d
                    have h : dot2D v Y - d = - det2D (Y - P1) (Z - P1) := by
                      dsimp [v, d, dot2D, det2D]; ring
                    linarith
                  · change dot2D v Z ≤ d
                    have h : dot2D v Z - d = 0 := by dsimp [v, d, dot2D]; ring
                    linarith
                · refine hTriSub (P1, Z, P2) (hConvGe v d) (show d ≤ dot2D v P1 from le_rfl) ?_ ?_
                  · change d ≤ dot2D v Z
                    have h : dot2D v Z - d = 0 := by dsimp [v, d, dot2D]; ring
                    linarith
                  · change d ≤ dot2D v P2
                    have h : dot2D v P2 - d = det2D (Z - P1) (P2 - P1) := by
                      dsimp [v, d, dot2D, det2D]; ring
                    linarith
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro τ hτ
                rcases List.mem_cons.mp hτ with rfl | hrest
                · exact hDet1
                · rw [List.mem_singleton.mp hrest]; exact hDet2
              · intro i j hij
                fin_cases i <;> fin_cases j
                · exact absurd rfl hij
                · simpa using hDisj01
                · simpa using hDisj01.symm
                · exact absurd rfl hij
              · intro τ hτ
                rcases List.mem_cons.mp hτ with rfl | hrest
                · exact ⟨hTriSub (P1, Y, Z) (convex_convexHull ℝ _) hP1_mem hY_mem hZ_mem,
                    hTriSub (P1, Y, Z) (hConvGe n c) hP1_dot
                      (show c ≤ dot2D n Y by dsimp [ly] at hly; linarith)
                      (show c ≤ dot2D n Z by dsimp [lz] at hlz; linarith)⟩
                · rw [List.mem_singleton.mp hrest]
                  exact ⟨hTriSub (P1, Z, P2) (convex_convexHull ℝ _) hP1_mem hZ_mem hP2_mem,
                    hTriSub (P1, Z, P2) (hConvGe n c) hP1_dot
                      (show c ≤ dot2D n Z by dsimp [lz] at hlz; linarith) hP2_dot⟩
              · intro p hp hcp
                obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := (hBaryIff S p).mp hp
                have hlp : 0 ≤ α * lx + β * ly + γ * lz := by
                  have h := hDotBary α β γ hsum
                  linarith
                have h1t1_eq : 1 - t1 = ly / (ly - lx) := by
                  have hd1 : lx - ly ≠ 0 := by linarith
                  have hd1' : ly - lx ≠ 0 := by linarith
                  dsimp [t1]; field_simp; ring
                have h1t2_eq : 1 - t2 = lz / (lz - lx) := by
                  have hd2 : lx - lz ≠ 0 := by linarith
                  have hd2' : lz - lx ≠ 0 := by linarith
                  dsimp [t2]; field_simp; ring
                by_cases hab : 0 ≤ α * lx + β * ly
                · 
                  let w1 := α / (1 - t1)
                  let w2 := α + β - w1
                  let w3 := γ
                  have hw1_nonneg : 0 ≤ w1 := div_nonneg hα (le_of_lt h1t1_pos)
                  have hw1_1t1 : w1 * (1 - t1) = α := div_mul_cancel₀ α (ne_of_gt h1t1_pos)
                  have hw1_ly : w1 * ly = α * (ly - lx) := by
                    have hly_ne : ly ≠ 0 := ne_of_gt hly
                    have hd1' : ly - lx ≠ 0 := by linarith
                    dsimp [w1]; rw [h1t1_eq]; field_simp
                  have hw2_ly : w2 * ly = α * lx + β * ly := by
                    dsimp [w2]; linarith [hw1_ly]
                  have hw2_nonneg : 0 ≤ w2 := by nlinarith
                  have hw1_sp : w1 * (1 - t1) + w1 * t1 = w1 := by ring
                  have hcY : w1 * t1 + w2 = β := by dsimp [w2]; linarith [hw1_sp, hw1_1t1]
                  refine ⟨(P1, Y, Z), List.mem_cons_self, (hBaryIff (P1, Y, Z) _).mpr ?_⟩
                  refine ⟨w1, w2, w3, hw1_nonneg, hw2_nonneg, hγ, by dsimp [w2, w3]; linarith, ?_⟩
                  calc w1 • P1 + w2 • Y + w3 • Z
                      = (w1 * (1 - t1)) • X + (w1 * t1 + w2) • Y + w3 • Z := by
                          dsimp [P1, clipEdgeCut2D, t1, lx, ly]; ext <;> simp <;> ring
                    _ = α • X + β • Y + γ • Z := by rw [hw1_1t1, hcY]
                · 
                  have hab_lt : α * lx + β * ly < 0 := not_le.mp hab
                  have hlx_ne : lx ≠ 0 := ne_of_lt hlx
                  let α2 := α + β * (ly / lx)
                  have hα2_lx : α2 * lx = α * lx + β * ly := by
                    dsimp [α2]; field_simp
                  have hα2_pos : 0 < α2 := by nlinarith
                  let w1 := β / t1
                  let w3 := α2 / (1 - t2)
                  let w2 := 1 - w1 - w3
                  have hw1_nonneg : 0 ≤ w1 := div_nonneg hβ (le_of_lt ht1_pos)
                  have hw3_nonneg : 0 ≤ w3 := div_nonneg (le_of_lt hα2_pos) (le_of_lt h1t2_pos)
                  have hw1_t1 : w1 * t1 = β := div_mul_cancel₀ β (ne_of_gt ht1_pos)
                  have hw3_1t2 : w3 * (1 - t2) = α2 := div_mul_cancel₀ α2 (ne_of_gt h1t2_pos)
                  have hw1_1t1 : w1 * (1 - t1) = -(β * (ly / lx)) := by
                    have hd1 : lx - ly ≠ 0 := by linarith
                    have hd1' : ly - lx ≠ 0 := by linarith
                    dsimp [w1, t1]; rw [h1t1_eq]; field_simp; ring
                  have hw1_sp : w1 * (1 - t1) + w1 * t1 = w1 := by ring
                  have hw1_eq : w1 = β - β * (ly / lx) := by linarith [hw1_sp, hw1_t1, hw1_1t1]
                  have h1_sub_w1 : 1 - w1 = γ + α2 := by dsimp [α2]; linarith [hsum, hw1_eq]
                  have hw3_lz : w3 * lz = α2 * (lz - lx) := by
                    have hlz_ne : lz ≠ 0 := ne_of_gt hlz
                    have hd2' : lz - lx ≠ 0 := by linarith
                    dsimp [w3]; rw [h1t2_eq]; field_simp
                  have hw2_lz : w2 * lz = α * lx + β * ly + γ * lz := by
                    have hsub : w2 * lz = (1 - w1) * lz - w3 * lz := by dsimp [w2]; ring
                    rw [hsub, h1_sub_w1, hw3_lz]
                    linarith [hα2_lx]
                  have hw2_nonneg : 0 ≤ w2 := by nlinarith
                  have hw3_sp : w3 * (1 - t2) + w3 * t2 = w3 := by ring
                  have hcX : w1 * (1 - t1) + w3 * (1 - t2) = α := by
                    dsimp [α2] at hw3_1t2; linarith [hw1_1t1, hw3_1t2]
                  have hcZ : w2 + w3 * t2 = γ := by
                    dsimp [w2]; linarith [h1_sub_w1, hw3_sp, hw3_1t2]
                  refine ⟨(P1, Z, P2), List.mem_cons_of_mem _ (List.mem_singleton_self _),
                    (hBaryIff (P1, Z, P2) _).mpr ?_⟩
                  refine ⟨w1, w2, w3, hw1_nonneg, hw2_nonneg, hw3_nonneg,
                    by dsimp [w2]; ring, ?_⟩
                  calc w1 • P1 + w2 • Z + w3 • P2
                      = (w1 * (1 - t1) + w3 * (1 - t2)) • X +
                          (w1 * t1) • Y + (w2 + w3 * t2) • Z := by
                          dsimp [P1, P2, clipEdgeCut2D, t1, t2, lx, ly, lz]; ext <;> simp <;> ring
                    _ = α • X + β • Y + γ • Z := by rw [hcX, hw1_t1, hcZ]
            · rw [hIteNeg hB4] at hEq
              nomatch hEq

    have hCanonNone : ∀ (n : ℝ × ℝ) (c : ℝ) (S : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        clipTriCanonical2D n c S = none →
        let lx := dot2D n S.1 - c
        let ly := dot2D n S.2.1 - c
        let lz := dot2D n S.2.2 - c
        ¬ (lx = 0 ∧ 0 < ly ∧ lz < 0) ∧
        ¬ (lx = 0 ∧ ly < 0 ∧ 0 < lz) ∧
        ¬ (0 < lx ∧ ly < 0 ∧ lz < 0) ∧
        ¬ (lx < 0 ∧ 0 < ly ∧ 0 < lz) := by
      intro n c S hNone
      dsimp only [clipTriCanonical2D] at hNone
      simp only [decide_eq_true_eq] at hNone
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h1; rw [hItePos h1] at hNone; nomatch hNone
      · intro h2
        by_cases h1 : dot2D n S.1 - c = 0 ∧ 0 < dot2D n S.2.1 - c ∧ dot2D n S.2.2 - c < 0
        · rw [hItePos h1] at hNone; nomatch hNone
        · rw [hIteNeg h1, hItePos h2] at hNone; nomatch hNone
      · intro h3
        have h1 : ¬ (dot2D n S.1 - c = 0 ∧ 0 < dot2D n S.2.1 - c ∧ dot2D n S.2.2 - c < 0) :=
          by intro h; linarith [h.1, h3.1]
        have h2 : ¬ (dot2D n S.1 - c = 0 ∧ dot2D n S.2.1 - c < 0 ∧ 0 < dot2D n S.2.2 - c) :=
          by intro h; linarith [h.1, h3.1]
        rw [hIteNeg h1, hIteNeg h2, hItePos h3] at hNone; nomatch hNone
      · intro h4
        have h1 : ¬ (dot2D n S.1 - c = 0 ∧ 0 < dot2D n S.2.1 - c ∧ dot2D n S.2.2 - c < 0) :=
          by intro h; linarith [h.1, h4.1]
        have h2 : ¬ (dot2D n S.1 - c = 0 ∧ dot2D n S.2.1 - c < 0 ∧ 0 < dot2D n S.2.2 - c) :=
          by intro h; linarith [h.1, h4.1]
        have h3 : ¬ (0 < dot2D n S.1 - c ∧ dot2D n S.2.1 - c < 0 ∧ dot2D n S.2.2 - c < 0) :=
          by intro h; linarith [h.1, h4.1]
        rw [hIteNeg h1, hIteNeg h2, hIteNeg h3, hItePos h4] at hNone; nomatch hNone

    intro n c T hT
    let lx := dot2D n T.1 - c
    let ly := dot2D n T.2.1 - c
    let lz := dot2D n T.2.2 - c
    dsimp only
    by_cases hAllPos : 0 ≤ lx ∧ 0 ≤ ly ∧ 0 ≤ lz
    · have hL_eq : clipTriHalfPlane2D n c T = [T] := by
        unfold clipTriHalfPlane2D
        exact hItePos (by simp only [decide_eq_true_eq]; exact hAllPos)
      rw [hL_eq]
      rcases hAllPos with ⟨hlx, hly, hlz⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro τ hτ; rw [List.mem_singleton.mp hτ]; exact hT
      · intro i j hij; fin_cases i; fin_cases j; exact absurd rfl hij
      · intro τ hτ; rw [List.mem_singleton.mp hτ]
        exact ⟨Set.Subset.rfl, hTriSub T (hConvGe n c)
          (show c ≤ dot2D n T.1 by dsimp [lx] at hlx; linarith)
          (show c ≤ dot2D n T.2.1 by dsimp [ly] at hly; linarith)
          (show c ≤ dot2D n T.2.2 by dsimp [lz] at hlz; linarith)⟩
      · intro p hp _; exact ⟨T, List.mem_singleton_self T, hp⟩
    · by_cases hAllNeg : lx ≤ 0 ∧ ly ≤ 0 ∧ lz ≤ 0
      · have hL_eq : clipTriHalfPlane2D n c T = [] := by
          unfold clipTriHalfPlane2D
          rw [hIteNeg (by simp only [decide_eq_true_eq]; exact hAllPos)]
          exact hItePos (by simp only [decide_eq_true_eq]; exact hAllNeg)
        rw [hL_eq]
        rcases hAllNeg with ⟨hlx, hly, hlz⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro _ h; nomatch h
        · intro i; exact Fin.elim0 i
        · intro _ h; nomatch h
        · intro p hp hgt
          have hle : dot2D n p ≤ c :=
            hTriSub T (hConvLe n c)
              (show dot2D n T.1 ≤ c by dsimp [lx] at hlx; linarith)
              (show dot2D n T.2.1 ≤ c by dsimp [ly] at hly; linarith)
              (show dot2D n T.2.2 ≤ c by dsimp [lz] at hlz; linarith) hp
          linarith
      · have hL_eq : clipTriHalfPlane2D n c T =
            (match clipTriCanonical2D n c T with
             | some L => L
             | none => match clipTriCanonical2D n c (rotTri2D T) with
               | some L => L
               | none => (clipTriCanonical2D n c (rotTri2D (rotTri2D T))).getD []) := by
          unfold clipTriHalfPlane2D
          rw [hIteNeg (by simp only [decide_eq_true_eq]; exact hAllPos),
              hIteNeg (by simp only [decide_eq_true_eq]; exact hAllNeg)]
          rfl
        rw [hL_eq]
        cases h0 : clipTriCanonical2D n c T with
        | some L =>
          obtain ⟨hD, hDisj, hSub, hCov⟩ := hCanonSpec n c T hT L h0
          exact ⟨hD, hDisj, hSub, fun p hp hgt => hCov p hp (le_of_lt hgt)⟩
        | none =>
          cases h1 : clipTriCanonical2D n c (rotTri2D T) with
          | some L =>
            have hT1 : 0 < det2D ((rotTri2D T).2.1 - (rotTri2D T).1)
                ((rotTri2D T).2.2 - (rotTri2D T).1) := by rwa [hRotDet]
            obtain ⟨hD, hDisj, hSub, hCov⟩ := hCanonSpec n c (rotTri2D T) hT1 L h1
            rw [hRotHull T] at hSub hCov
            exact ⟨hD, hDisj, hSub, fun p hp hgt => hCov p hp (le_of_lt hgt)⟩
          | none =>
            obtain ⟨hn0_1, hn0_2, hn0_3, hn0_4⟩ := hCanonNone n c T h0
            obtain ⟨hn1_1, hn1_2, hn1_3, hn1_4⟩ := hCanonNone n c (rotTri2D T) h1
            dsimp only [rotTri2D] at hn1_1 hn1_2 hn1_3 hn1_4
            change ¬ (lx = 0 ∧ 0 < ly ∧ lz < 0) at hn0_1
            change ¬ (lx = 0 ∧ ly < 0 ∧ 0 < lz) at hn0_2
            change ¬ (0 < lx ∧ ly < 0 ∧ lz < 0) at hn0_3
            change ¬ (lx < 0 ∧ 0 < ly ∧ 0 < lz) at hn0_4
            change ¬ (ly = 0 ∧ 0 < lz ∧ lx < 0) at hn1_1
            change ¬ (ly = 0 ∧ lz < 0 ∧ 0 < lx) at hn1_2
            change ¬ (0 < ly ∧ lz < 0 ∧ lx < 0) at hn1_3
            change ¬ (ly < 0 ∧ 0 < lz ∧ 0 < lx) at hn1_4
            have hRot2Some : ∃ L, clipTriCanonical2D n c (rotTri2D (rotTri2D T)) = some L := by
              by_contra hNoSome
              have h2 : clipTriCanonical2D n c (rotTri2D (rotTri2D T)) = none := by
                cases hOpt : clipTriCanonical2D n c (rotTri2D (rotTri2D T)) with
                | none => rfl
                | some L => exact absurd ⟨L, hOpt⟩ hNoSome
              obtain ⟨hn2_1, hn2_2, hn2_3, hn2_4⟩ :=
                hCanonNone n c (rotTri2D (rotTri2D T)) h2
              dsimp only [rotTri2D] at hn2_1 hn2_2 hn2_3 hn2_4
              change ¬ (lz = 0 ∧ 0 < lx ∧ ly < 0) at hn2_1
              change ¬ (lz = 0 ∧ lx < 0 ∧ 0 < ly) at hn2_2
              change ¬ (0 < lz ∧ lx < 0 ∧ ly < 0) at hn2_3
              change ¬ (lz < 0 ∧ 0 < lx ∧ 0 < ly) at hn2_4
              rcases lt_trichotomy lx 0 with hx_lt | hx_eq | hx_gt <;>
                rcases lt_trichotomy ly 0 with hy_lt | hy_eq | hy_gt <;>
                rcases lt_trichotomy lz 0 with hz_lt | hz_eq | hz_gt
              · exact hAllNeg ⟨by linarith, by linarith, by linarith⟩
              · exact hAllNeg ⟨by linarith, by linarith, by linarith⟩
              · exact hn2_3 ⟨hz_gt, hx_lt, hy_lt⟩
              · exact hAllNeg ⟨by linarith, by linarith, by linarith⟩
              · exact hAllNeg ⟨by linarith, by linarith, by linarith⟩
              · exact hn1_1 ⟨hy_eq, hz_gt, hx_lt⟩
              · exact hn1_3 ⟨hy_gt, hz_lt, hx_lt⟩
              · exact hn2_2 ⟨hz_eq, hx_lt, hy_gt⟩
              · exact hn0_4 ⟨hx_lt, hy_gt, hz_gt⟩
              · exact hAllNeg ⟨by linarith, by linarith, by linarith⟩
              · exact hAllNeg ⟨by linarith, by linarith, by linarith⟩
              · exact hn0_2 ⟨hx_eq, hy_lt, hz_gt⟩
              · exact hAllNeg ⟨by linarith, by linarith, by linarith⟩
              · exact hAllPos ⟨by linarith, by linarith, by linarith⟩
              · exact hAllPos ⟨by linarith, by linarith, by linarith⟩
              · exact hn0_1 ⟨hx_eq, hy_gt, hz_lt⟩
              · exact hAllPos ⟨by linarith, by linarith, by linarith⟩
              · exact hAllPos ⟨by linarith, by linarith, by linarith⟩
              · exact hn0_3 ⟨hx_gt, hy_lt, hz_lt⟩
              · exact hn2_1 ⟨hz_eq, hx_gt, hy_lt⟩
              · exact hn1_4 ⟨hy_lt, hz_gt, hx_gt⟩
              · exact hn1_2 ⟨hy_eq, hz_lt, hx_gt⟩
              · exact hAllPos ⟨by linarith, by linarith, by linarith⟩
              · exact hAllPos ⟨by linarith, by linarith, by linarith⟩
              · exact hn2_4 ⟨hz_lt, hx_gt, hy_gt⟩
              · exact hAllPos ⟨by linarith, by linarith, by linarith⟩
              · exact hAllPos ⟨by linarith, by linarith, by linarith⟩
            obtain ⟨L, h2⟩ := hRot2Some
            rw [h2, Option.getD_some]
            have hT2 : 0 < det2D ((rotTri2D (rotTri2D T)).2.1 - (rotTri2D (rotTri2D T)).1)
                ((rotTri2D (rotTri2D T)).2.2 - (rotTri2D (rotTri2D T)).1) := by
              rwa [hRotDet, hRotDet]
            obtain ⟨hD, hDisj, hSub, hCov⟩ :=
              hCanonSpec n c (rotTri2D (rotTri2D T)) hT2 L h2
            rw [hRotHull, hRotHull] at hSub hCov
            exact ⟨hD, hDisj, hSub, fun p hp hgt => hCov p hp (le_of_lt hgt)⟩

  
  have hPairSpec : ∀ (T U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      0 < det2D (U.2.1 - U.1) (U.2.2 - U.1) →
      let A := U.1; let B := U.2.1; let D := U.2.2
      let n1 : ℝ × ℝ := (-(B.2 - A.2), B.1 - A.1)
      let n2 : ℝ × ℝ := (-(D.2 - B.2), D.1 - B.1)
      let n3 : ℝ × ℝ := (-(A.2 - D.2), A.1 - D.1)
      let P := clipTriPair2D T U
      (∀ τ ∈ P, 0 < det2D (τ.2.1 - τ.1) (τ.2.2 - τ.1)) ∧
      (∀ i j : Fin P.length, i ≠ j →
        Disjoint (interior (triHull2D (P[i.val]'i.isLt)))
                 (interior (triHull2D (P[j.val]'j.isLt)))) ∧
      (∀ τ ∈ P, triHull2D τ ⊆ triHull2D T ∧ triHull2D τ ⊆ triHull2D U) ∧
      (∀ p ∈ triHull2D T,
        dot2D n1 A < dot2D n1 p → dot2D n2 B < dot2D n2 p → dot2D n3 D < dot2D n3 p →
        ∃ τ ∈ P, p ∈ triHull2D τ) := by
    intro T U hT hU
    let A := U.1; let B := U.2.1; let D := U.2.2
    let n1 : ℝ × ℝ := (-(B.2 - A.2), B.1 - A.1)
    let n2 : ℝ × ℝ := (-(D.2 - B.2), D.1 - B.1)
    let n3 : ℝ × ℝ := (-(A.2 - D.2), A.1 - D.1)
    let c1 := dot2D n1 A
    let c2 := dot2D n2 B
    let c3 := dot2D n3 D
    let L1 := clipTriHalfPlane2D n1 c1 T
    let L2 := L1.flatMap (clipTriHalfPlane2D n2 c2)
    let L3 := L2.flatMap (clipTriHalfPlane2D n3 c3)
    obtain ⟨hDet1, hDisj1, hSub1, hCov1⟩ := hClipHalfSpec n1 c1 T hT
    have hDet2 : ∀ τ₂ ∈ L2, 0 < det2D (τ₂.2.1 - τ₂.1) (τ₂.2.2 - τ₂.1) := by
      intro τ₂ hτ₂
      obtain ⟨τ₁, hτ₁, hτ₂_in⟩ := List.mem_flatMap.mp hτ₂
      exact (hClipHalfSpec n2 c2 τ₁ (hDet1 τ₁ hτ₁)).1 τ₂ hτ₂_in
    have hSub2 : ∀ τ₂ ∈ L2, triHull2D τ₂ ⊆ triHull2D T ∧
        ∀ p ∈ triHull2D τ₂, c1 ≤ dot2D n1 p ∧ c2 ≤ dot2D n2 p := by
      intro τ₂ hτ₂
      obtain ⟨τ₁, hτ₁, hτ₂_in⟩ := List.mem_flatMap.mp hτ₂
      obtain ⟨hSub_21, hDot2⟩ := (hClipHalfSpec n2 c2 τ₁ (hDet1 τ₁ hτ₁)).2.2.1 τ₂ hτ₂_in
      obtain ⟨hSub_1T, hDot1⟩ := hSub1 τ₁ hτ₁
      exact ⟨Set.Subset.trans hSub_21 hSub_1T,
        fun p hp => ⟨hDot1 p (hSub_21 hp), hDot2 p hp⟩⟩
    have hDisj2 : ∀ i j : Fin L2.length, i ≠ j →
        Disjoint (interior (triHull2D (L2[i.val]'i.isLt)))
                 (interior (triHull2D (L2[j.val]'j.isLt))) :=
      hFlatMapDisj L1 (clipTriHalfPlane2D n2 c2) hDisj1
        (fun τ₁ hτ₁ τ₂ hτ₂ => ((hClipHalfSpec n2 c2 τ₁ (hDet1 τ₁ hτ₁)).2.2.1 τ₂ hτ₂).1)
        (fun τ₁ hτ₁ => (hClipHalfSpec n2 c2 τ₁ (hDet1 τ₁ hτ₁)).2.1)
    have hCov2 : ∀ p ∈ triHull2D T, c1 < dot2D n1 p → c2 < dot2D n2 p →
        ∃ τ₂ ∈ L2, p ∈ triHull2D τ₂ := by
      intro p hp hc1 hc2
      obtain ⟨τ₁, hτ₁, hp₁⟩ := hCov1 p hp hc1
      obtain ⟨τ₂, hτ₂, hp₂⟩ := (hClipHalfSpec n2 c2 τ₁ (hDet1 τ₁ hτ₁)).2.2.2 p hp₁ hc2
      exact ⟨τ₂, List.mem_flatMap.mpr ⟨τ₁, hτ₁, hτ₂⟩, hp₂⟩
    have hDet3 : ∀ τ ∈ L3, 0 < det2D (τ.2.1 - τ.1) (τ.2.2 - τ.1) := by
      intro τ hτ
      obtain ⟨τ₂, hτ₂, hτ_in⟩ := List.mem_flatMap.mp hτ
      exact (hClipHalfSpec n3 c3 τ₂ (hDet2 τ₂ hτ₂)).1 τ hτ_in
    have hSub3 : ∀ τ ∈ L3, triHull2D τ ⊆ triHull2D T ∧ triHull2D τ ⊆ triHull2D U := by
      intro τ hτ
      obtain ⟨τ₂, hτ₂, hτ_in⟩ := List.mem_flatMap.mp hτ
      obtain ⟨hSub_32, hDot3⟩ := (hClipHalfSpec n3 c3 τ₂ (hDet2 τ₂ hτ₂)).2.2.1 τ hτ_in
      obtain ⟨hSub_2T, hDot12⟩ := hSub2 τ₂ hτ₂
      refine ⟨Set.Subset.trans hSub_32 hSub_2T, ?_⟩
      intro p hp
      obtain ⟨hd1, hd2⟩ := hDot12 p (hSub_32 hp)
      exact ((hInwardSpec U hU).1 p).mpr ⟨hd1, hd2, hDot3 p hp⟩
    have hDisj3 : ∀ i j : Fin L3.length, i ≠ j →
        Disjoint (interior (triHull2D (L3[i.val]'i.isLt)))
                 (interior (triHull2D (L3[j.val]'j.isLt))) :=
      hFlatMapDisj L2 (clipTriHalfPlane2D n3 c3) hDisj2
        (fun τ₂ hτ₂ τ hτ => ((hClipHalfSpec n3 c3 τ₂ (hDet2 τ₂ hτ₂)).2.2.1 τ hτ).1)
        (fun τ₂ hτ₂ => (hClipHalfSpec n3 c3 τ₂ (hDet2 τ₂ hτ₂)).2.1)
    have hCov3 : ∀ p ∈ triHull2D T, c1 < dot2D n1 p → c2 < dot2D n2 p → c3 < dot2D n3 p →
        ∃ τ ∈ L3, p ∈ triHull2D τ := by
      intro p hp hc1 hc2 hc3
      obtain ⟨τ₂, hτ₂, hp₂⟩ := hCov2 p hp hc1 hc2
      obtain ⟨τ, hτ, hp₃⟩ := (hClipHalfSpec n3 c3 τ₂ (hDet2 τ₂ hτ₂)).2.2.2 p hp₂ hc3
      exact ⟨τ, List.mem_flatMap.mpr ⟨τ₂, hτ₂, hτ⟩, hp₃⟩
    exact ⟨hDet3, hDisj3, hSub3, hCov3⟩

  
  intro K tris₁ tris₂ hDet₁ hDisj₁ hCov₁ hDet₂ hDisj₂ hCov₂
  let refTris := tris₁.flatMap (fun T => tris₂.flatMap (fun U => clipTriPair2D T U))
  have hMemRef : ∀ τ ∈ refTris, ∃ T ∈ tris₁, ∃ U ∈ tris₂, τ ∈ clipTriPair2D T U := by
    intro τ hτ
    obtain ⟨T, hT, hτ_inner⟩ := List.mem_flatMap.mp hτ
    obtain ⟨U, hU, hτ_pair⟩ := List.mem_flatMap.mp hτ_inner
    exact ⟨T, hT, U, hU, hτ_pair⟩

  refine ⟨?_, ?_, ?_, ?_⟩
  · 
    intro τ hτ
    obtain ⟨T, hT, U, hU, hτ_pair⟩ := hMemRef τ hτ
    exact (hPairSpec T U (hDet₁ T hT) (hDet₂ U hU)).1 τ hτ_pair
  · 
    have hInnerDisj : ∀ T ∈ tris₁,
        let inner := tris₂.flatMap (fun U => clipTriPair2D T U)
        ∀ i j : Fin inner.length, i ≠ j →
          Disjoint (interior (triHull2D (inner[i.val]'i.isLt)))
                   (interior (triHull2D (inner[j.val]'j.isLt))) := by
      intro T hT
      exact hFlatMapDisj tris₂ (fun U => clipTriPair2D T U) hDisj₂
        (fun U hU τ hτ => ((hPairSpec T U (hDet₁ T hT) (hDet₂ U hU)).2.2.1 τ hτ).2)
        (fun U hU => (hPairSpec T U (hDet₁ T hT) (hDet₂ U hU)).2.1)
    exact hFlatMapDisj tris₁ (fun T => tris₂.flatMap (fun U => clipTriPair2D T U)) hDisj₁
      (by
        intro T hT τ hτ_inner
        obtain ⟨U, hU, hτ_pair⟩ := List.mem_flatMap.mp hτ_inner
        exact ((hPairSpec T U (hDet₁ T hT) (hDet₂ U hU)).2.2.1 τ hτ_pair).1)
      hInnerDisj
  · 
    let U_cov : Set (ℝ × ℝ) := ⋃ τ ∈ refTris, triHull2D τ
    change K = U_cov
    refine Set.Subset.antisymm ?_ ?_
    · rw [hCov₂]
      intro p hp
      rcases Set.mem_iUnion₂.mp hp with ⟨U, hU_mem, hpU⟩
      have hU := hDet₂ U hU_mem
      have hSubU : triHull2D U ⊆ U_cov := by
        refine (hInwardSpec U hU).2 U_cov (hClosedUnion refTris) ?_
        intro q hc1 hc2 hc3
        have hqU : q ∈ triHull2D U :=
          ((hInwardSpec U hU).1 q).mpr ⟨le_of_lt hc1, le_of_lt hc2, le_of_lt hc3⟩
        have hqK : q ∈ K := by
          rw [hCov₂]
          exact Set.mem_biUnion hU_mem hqU
        rw [hCov₁] at hqK
        rcases Set.mem_iUnion₂.mp hqK with ⟨T, hT_mem, hqT⟩
        obtain ⟨τ, hτ_pair, hqτ⟩ :=
          (hPairSpec T U (hDet₁ T hT_mem) hU).2.2.2 q hqT hc1 hc2 hc3
        have hτ_ref : τ ∈ refTris :=
          List.mem_flatMap.mpr ⟨T, hT_mem, List.mem_flatMap.mpr ⟨U, hU_mem, hτ_pair⟩⟩
        exact Set.mem_biUnion hτ_ref hqτ
      exact hSubU hpU
    · intro p hp
      rcases Set.mem_iUnion₂.mp hp with ⟨τ, hτ, hpτ⟩
      obtain ⟨T, hT_mem, U, hU_mem, hτ_pair⟩ := hMemRef τ hτ
      have hpT : p ∈ triHull2D T :=
        ((hPairSpec T U (hDet₁ T hT_mem) (hDet₂ U hU_mem)).2.2.1 τ hτ_pair).1 hpτ
      rw [hCov₁]
      exact Set.mem_biUnion hT_mem hpT
  · 
    intro τ hτ
    obtain ⟨T, hT_mem, U, hU_mem, hτ_pair⟩ := hMemRef τ hτ
    obtain ⟨hSubT, hSubU⟩ :=
      (hPairSpec T U (hDet₁ T hT_mem) (hDet₂ U hU_mem)).2.2.1 τ hτ_pair
    exact ⟨⟨T, hT_mem, hSubT⟩, ⟨U, hU_mem, hSubU⟩⟩

