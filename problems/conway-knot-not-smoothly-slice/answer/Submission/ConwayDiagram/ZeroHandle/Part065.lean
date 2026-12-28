import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part04

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem static_tet_and_pyramid_cone_star_charts : (∃ (Θ_tet Θ_tet_inv : R3 → R3),
      let K_tet := polyCellSet (tetCell pssModelTet3)
      IsPLHomeoOn K_tet (closedCube3 1) Θ_tet Θ_tet_inv ∧
      Θ_tet 0 = 0 ∧
      Θ_tet '' (K_tet \ interior K_tet) = closedCube3 1 \ openCube3 1) ∧
    (∃ (Θ_pyr Θ_pyr_inv : R3 → R3),
      let P_std := polyCellSet (tetCell pssModelPyr3)
      let P_std_upper := {y : R3 | y ∈ P_std ∧
        (tetBary0 pssModelPyr3 y = 0 ∨ tetBary1 pssModelPyr3 y = 0 ∨ tetBary2 pssModelPyr3 y = 0)}
      let H_plus := {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}
      IsPLHomeoOn P_std H_plus Θ_pyr Θ_pyr_inv ∧
      Θ_pyr 0 = 0 ∧
      Θ_pyr '' {y : R3 | y ∈ P_std ∧ y 2 = 0} = {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} ∧
      Θ_pyr '' P_std_upper = {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2}) ∧
    (∀ (X : Set R3) (cells : List PolyCell3) (planes : List (R3 × ℝ)),
      IsPolyCellPartition X cells →
      ∃ cells' : List PolyCell3,
        IsPolyCellPartition X cells' ∧
        (∀ Q ∈ cells', ∃ H ∈ cells, polyCellSet Q ⊆ polyCellSet H) ∧
        (∀ Q ∈ cells', ∀ p ∈ planes,
          (∀ x ∈ polyCellSet Q, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet Q, p.2 ≤ inner ℝ p.1 x))) :=
by
  classical
  have hInnerMk : ∀ (c₀ c₁ c₂ : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 c₀ c₁ c₂) x = c₀ * x 0 + c₁ * x 1 + c₂ * x 2 := by
    intro c₀ c₁ c₂ x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change x 0 * c₀ + x 1 * c₁ + x 2 * c₂ = c₀ * x 0 + c₁ * x 1 + c₂ * x 2
    ring
  have hContCoord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  let supNorm3 : R3 → ℝ := fun x => max (|x 0|) (max (|x 1|) (|x 2|))
  have hClosedCubeIff : ∀ x : R3, x ∈ closedCube3 1 ↔ supNorm3 x ≤ 1 := by
    intro x
    simp only [closedCube3, Set.mem_setOf_eq, supNorm3, max_le_iff]
    exact ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => by fin_cases i <;> assumption⟩
  have hOpenCubeIff : ∀ x : R3, x ∈ openCube3 1 ↔ supNorm3 x < 1 := by
    intro x
    simp only [openCube3, Set.mem_setOf_eq, supNorm3, max_lt_iff]
    exact ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => by fin_cases i <;> assumption⟩
  have hCubeBdryIff : ∀ x : R3, x ∈ closedCube3 1 \ openCube3 1 ↔ supNorm3 x = 1 := by
    intro x
    rw [Set.mem_diff, hClosedCubeIff, hOpenCubeIff]
    exact ⟨fun ⟨hle, hnlt⟩ => le_antisymm hle (not_lt.mp hnlt),
           fun heq => ⟨le_of_eq heq, by linarith⟩⟩

  
  
  
  have hCellClosed : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq]; exact isClosed_univ
    | cons q qs ih =>
      have hEq : polyCellSet (q :: qs) = {x : R3 | inner ℝ q.1 x ≤ q.2} ∩ polyCellSet qs := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih
  have hCellConvex : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab q hq
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have hqx := hx q hq
    have hqy := hy q hq
    calc a * inner ℝ q.1 x + b * inner ℝ q.1 y
        ≤ a * q.2 + b * q.2 :=
          add_le_add (mul_le_mul_of_nonneg_left hqx ha) (mul_le_mul_of_nonneg_left hqy hb)
      _ = (a + b) * q.2 := by ring
      _ = q.2 := by rw [hab, one_mul]
  let CellDisj : PolyCell3 → PolyCell3 → Prop :=
    fun Q₁ Q₂ => Disjoint (interior (polyCellSet Q₁)) (interior (polyCellSet Q₂))
  have hPairwiseIff : ∀ L : List PolyCell3,
      (∀ i j : Fin L.length, i ≠ j →
        Disjoint (interior (polyCellSet L[i])) (interior (polyCellSet L[j]))) ↔
      L.Pairwise CellDisj := by
    intro L
    rw [List.pairwise_iff_getElem]
    constructor
    · intro h i j hi hj hij
      exact h ⟨i, hi⟩ ⟨j, hj⟩ (fun heq => Nat.ne_of_lt hij (Fin.mk.inj heq))
    · intro h i j hij
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact h i.val j.val i.isLt j.isLt hlt
      · exact absurd (Fin.ext heq) hij
      · exact (h j.val i.val j.isLt i.isLt hgt).symm
  let splitCell : PolyCell3 → R3 × ℝ → List PolyCell3 := fun H p =>
    if ∀ x ∈ polyCellSet H, inner ℝ p.1 x ≤ p.2 then [H]
    else if ∀ x ∈ polyCellSet H, p.2 ≤ inner ℝ p.1 x then [H]
    else [p :: H, (-p.1, -p.2) :: H]
  have hSplitSpec : ∀ (H : PolyCell3) (p : R3 × ℝ),
      (interior (polyCellSet H)).Nonempty →
      (∀ Q ∈ splitCell H p, (interior (polyCellSet Q)).Nonempty) ∧
      (splitCell H p).Pairwise CellDisj ∧
      polyCellSet H = {x : R3 | ∃ Q ∈ splitCell H p, x ∈ polyCellSet Q} ∧
      (∀ Q ∈ splitCell H p, polyCellSet Q ⊆ polyCellSet H) ∧
      (∀ Q ∈ splitCell H p,
        (∀ x ∈ polyCellSet Q, inner ℝ p.1 x ≤ p.2) ∨
        (∀ x ∈ polyCellSet Q, p.2 ≤ inner ℝ p.1 x)) := by
    intro H p hInt
    by_cases hle : ∀ x ∈ polyCellSet H, inner ℝ p.1 x ≤ p.2
    · have hsc : splitCell H p = [H] := by dsimp only [splitCell]; rw [if_pos hle]
      rw [hsc]
      refine ⟨by simp [hInt], List.pairwise_singleton _ _, by ext x; simp, by simp, ?_⟩
      intro Q hQ; rw [List.mem_singleton.mp hQ]; exact Or.inl hle
    · by_cases hge : ∀ x ∈ polyCellSet H, p.2 ≤ inner ℝ p.1 x
      · have hsc : splitCell H p = [H] := by dsimp only [splitCell]; rw [if_neg hle, if_pos hge]
        rw [hsc]
        refine ⟨by simp [hInt], List.pairwise_singleton _ _, by ext x; simp, by simp, ?_⟩
        intro Q hQ; rw [List.mem_singleton.mp hQ]; exact Or.inr hge
      · have hsc : splitCell H p = [p :: H, (-p.1, -p.2) :: H] := by
          dsimp only [splitCell]; rw [if_neg hle, if_neg hge]
        rw [hsc]
        push_neg at hle hge
        obtain ⟨x₁, hx₁H, hx₁_gt⟩ := hle
        obtain ⟨x₂, hx₂H, hx₂_lt⟩ := hge
        have hp_ne : p.1 ≠ 0 := by
          intro hp0
          rw [hp0, inner_zero_left] at hx₁_gt hx₂_lt
          linarith
        have hp_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp_ne
        have hClEq : closure (interior (polyCellSet H)) = polyCellSet H := by
          rw [Convex.closure_interior_eq_closure_of_nonempty_interior (hCellConvex H) hInt,
              (hCellClosed H).closure_eq]
        have hIntNeg : (interior (polyCellSet (p :: H))).Nonempty := by
          let U_neg : Set R3 := {u : R3 | inner ℝ p.1 u < p.2}
          have hOpenU : IsOpen U_neg := isOpen_lt (continuous_const.inner continuous_id) continuous_const
          have hx₂_cl : x₂ ∈ closure (interior (polyCellSet H)) := by rwa [hClEq]
          obtain ⟨z₂, hz₂U, hz₂I⟩ := (mem_closure_iff.mp hx₂_cl) U_neg hOpenU hx₂_lt
          refine ⟨z₂, interior_maximal ?_ (hOpenU.inter isOpen_interior) ⟨hz₂U, hz₂I⟩⟩
          intro u ⟨huU, huI⟩ q hq
          rcases List.mem_cons.mp hq with rfl | hqH
          · exact le_of_lt huU
          · exact interior_subset huI q hqH
        have hIntPos : (interior (polyCellSet ((-p.1, -p.2) :: H))).Nonempty := by
          let U_pos : Set R3 := {u : R3 | p.2 < inner ℝ p.1 u}
          have hOpenU : IsOpen U_pos := isOpen_lt continuous_const (continuous_const.inner continuous_id)
          have hx₁_cl : x₁ ∈ closure (interior (polyCellSet H)) := by rwa [hClEq]
          obtain ⟨z₁, hz₁U, hz₁I⟩ := (mem_closure_iff.mp hx₁_cl) U_pos hOpenU hx₁_gt
          refine ⟨z₁, interior_maximal ?_ (hOpenU.inter isOpen_interior) ⟨hz₁U, hz₁I⟩⟩
          intro u ⟨huU, huI⟩ q hq
          rcases List.mem_cons.mp hq with rfl | hqH
          · change inner ℝ (-p.1) u ≤ -p.2
            rw [inner_neg_left]; linarith [show p.2 < inner ℝ p.1 u from huU]
          · exact interior_subset huI q hqH
        have hDisjTwo : CellDisj (p :: H) ((-p.1, -p.2) :: H) := by
          dsimp only [CellDisj]
          rw [Set.disjoint_left]
          intro z hz₁ hz₂
          have hz_le : inner ℝ p.1 z ≤ p.2 := interior_subset hz₁ p List.mem_cons_self
          have hz_ge' : inner ℝ (-p.1) z ≤ -p.2 :=
            interior_subset hz₂ (-p.1, -p.2) List.mem_cons_self
          rw [inner_neg_left] at hz_ge'
          obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior z hz₁
          let t : ℝ := ε / (2 * ‖p.1‖)
          have ht_pos : 0 < t := div_pos hε (by linarith)
          let w : R3 := z + t • p.1
          have hw_ball : w ∈ Metric.ball z ε := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg (le_of_lt ht_pos)]
            have hmul : t * ‖p.1‖ = ε / 2 := by
              dsimp [t]; field_simp [ne_of_gt hp_pos]
            linarith
          have hw_le : inner ℝ p.1 w ≤ p.2 :=
            interior_subset (hBall hw_ball) p List.mem_cons_self
          dsimp [w] at hw_le
          rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hw_le
          have hpos_sq : 0 < t * ‖p.1‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hp_pos)
          linarith
        refine ⟨?_, List.pairwise_pair.mpr hDisjTwo, ?_, ?_, ?_⟩
        · intro Q hQ
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
          rcases hQ with rfl | rfl <;> assumption
        · ext x
          simp only [Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · intro hxH
            rcases le_total (inner ℝ p.1 x) p.2 with h1 | h2
            · refine ⟨p :: H, Or.inl rfl, fun q hq => ?_⟩
              rcases List.mem_cons.mp hq with rfl | hqH
              · exact h1
              · exact hxH q hqH
            · refine ⟨(-p.1, -p.2) :: H, Or.inr rfl, fun q hq => ?_⟩
              rcases List.mem_cons.mp hq with rfl | hqH
              · change inner ℝ (-p.1) x ≤ -p.2; rw [inner_neg_left]; linarith
              · exact hxH q hqH
          · rintro ⟨Q, rfl | rfl, hxQ⟩ <;>
              exact fun q hq => hxQ q (List.mem_cons_of_mem _ hq)
        · intro Q hQ x hxQ q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
          rcases hQ with rfl | rfl <;> exact hxQ q (List.mem_cons_of_mem _ hq)
        · intro Q hQ
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
          rcases hQ with rfl | rfl
          · exact Or.inl (fun x hx => hx p List.mem_cons_self)
          · right
            intro x hx
            have h := hx (-p.1, -p.2) List.mem_cons_self
            change inner ℝ (-p.1) x ≤ -p.2 at h
            rw [inner_neg_left] at h; linarith
  have hRefineOne : ∀ (L : List PolyCell3) (p : R3 × ℝ),
      (∀ H ∈ L, (interior (polyCellSet H)).Nonempty) →
      L.Pairwise CellDisj →
      let L' := L.flatMap (fun H => splitCell H p)
      (∀ Q ∈ L', (interior (polyCellSet Q)).Nonempty) ∧
      L'.Pairwise CellDisj ∧
      {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} = {x : R3 | ∃ Q ∈ L', x ∈ polyCellSet Q} ∧
      (∀ Q ∈ L', ∃ H ∈ L, polyCellSet Q ⊆ polyCellSet H) ∧
      (∀ Q ∈ L',
        (∀ x ∈ polyCellSet Q, inner ℝ p.1 x ≤ p.2) ∨
        (∀ x ∈ polyCellSet Q, p.2 ≤ inner ℝ p.1 x)) := by
    intro L p hNe hPW
    induction L with
    | nil =>
      simp
    | cons H Hs ih =>
      rcases List.pairwise_cons.mp hPW with ⟨hHead, hTailPW⟩
      have hNeH : (interior (polyCellSet H)).Nonempty := hNe H List.mem_cons_self
      have hNeHs : ∀ H' ∈ Hs, (interior (polyCellSet H')).Nonempty :=
        fun H' hH' => hNe H' (List.mem_cons_of_mem H hH')
      obtain ⟨hS_ne, hS_pw, hS_cov, hS_sub, hS_dich⟩ := hSplitSpec H p hNeH
      obtain ⟨hIH_ne, hIH_pw, hIH_cov, hIH_sub, hIH_dich⟩ := ih hNeHs hTailPW
      simp only [List.flatMap_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro Q hQ
        rcases List.mem_append.mp hQ with h1 | h2
        · exact hS_ne Q h1
        · exact hIH_ne Q h2
      · rw [List.pairwise_append]
        refine ⟨hS_pw, hIH_pw, ?_⟩
        intro Q₁ hQ₁ Q₂ hQ₂
        obtain ⟨H₂, hH₂, hSub₂⟩ := hIH_sub Q₂ hQ₂
        exact (hHead H₂ hH₂).mono (interior_mono (hS_sub Q₁ hQ₁)) (interior_mono hSub₂)
      · ext x
        simp only [Set.mem_setOf_eq, List.mem_cons, List.mem_append]
        constructor
        · rintro ⟨H', rfl | hH's, hx⟩
          · rw [hS_cov] at hx
            rcases hx with ⟨Q, hQ, hxQ⟩
            exact ⟨Q, Or.inl hQ, hxQ⟩
          · have hx' : x ∈ {y : R3 | ∃ H'' ∈ Hs, y ∈ polyCellSet H''} := ⟨H', hH's, hx⟩
            rw [hIH_cov] at hx'
            rcases hx' with ⟨Q, hQ, hxQ⟩
            exact ⟨Q, Or.inr hQ, hxQ⟩
        · rintro ⟨Q, hQ | hQ, hxQ⟩
          · refine ⟨H, Or.inl rfl, ?_⟩
            rw [hS_cov]; exact ⟨Q, hQ, hxQ⟩
          · have hx' : x ∈ {y : R3 | ∃ Q' ∈ Hs.flatMap (fun H => splitCell H p), y ∈ polyCellSet Q'} :=
              ⟨Q, hQ, hxQ⟩
            rw [← hIH_cov] at hx'
            rcases hx' with ⟨H', hH's, hxH'⟩
            exact ⟨H', Or.inr hH's, hxH'⟩
      · intro Q hQ
        rcases List.mem_append.mp hQ with h1 | h2
        · exact ⟨H, List.mem_cons_self, hS_sub Q h1⟩
        · obtain ⟨H₂, hH₂, hSub₂⟩ := hIH_sub Q h2
          exact ⟨H₂, List.mem_cons_of_mem H hH₂, hSub₂⟩
      · intro Q hQ
        rcases List.mem_append.mp hQ with h1 | h2
        · exact hS_dich Q h1
        · exact hIH_dich Q h2
  have hRefiner : ∀ (X : Set R3) (cells : List PolyCell3) (planes : List (R3 × ℝ)),
      IsPolyCellPartition X cells →
      ∃ cells' : List PolyCell3,
        IsPolyCellPartition X cells' ∧
        (∀ Q ∈ cells', ∃ H ∈ cells, polyCellSet Q ⊆ polyCellSet H) ∧
        (∀ Q ∈ cells', ∀ p ∈ planes,
          (∀ x ∈ polyCellSet Q, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet Q, p.2 ≤ inner ℝ p.1 x)) := by
    intro X cells planes hPart
    induction planes with
    | nil =>
      exact ⟨cells, hPart, fun Q hQ => ⟨Q, hQ, Set.Subset.rfl⟩, by simp⟩
    | cons p ps ih =>
      obtain ⟨cells₁, hPart₁, hSub₁, hDich₁⟩ := ih
      have hPW₁ : cells₁.Pairwise CellDisj := (hPairwiseIff cells₁).mp hPart₁.2.1
      obtain ⟨hNe', hPW', hCov', hSub', hDich'⟩ := hRefineOne cells₁ p hPart₁.1 hPW₁
      let cells' := cells₁.flatMap (fun H => splitCell H p)
      refine ⟨cells', ⟨hNe', (hPairwiseIff cells').mpr hPW', hPart₁.2.2.trans hCov'⟩, ?_, ?_⟩
      · intro Q hQ
        obtain ⟨Q₁, hQ₁, hSubQ₁⟩ := hSub' Q hQ
        obtain ⟨H, hH, hSubH⟩ := hSub₁ Q₁ hQ₁
        exact ⟨H, hH, hSubQ₁.trans hSubH⟩
      · intro Q hQ q hq
        rcases List.mem_cons.mp hq with rfl | hq_ps
        · exact hDich' Q hQ
        · obtain ⟨Q₁, hQ₁, hSubQ₁⟩ := hSub' Q hQ
          rcases hDich₁ Q₁ hQ₁ q hq_ps with hle | hge
          · exact Or.inl (fun x hx => hle x (hSubQ₁ hx))
          · exact Or.inr (fun x hx => hge x (hSubQ₁ hx))

  
  
  
  have hIntSign : ∀ {Q : PolyCell3} {z₀ : R3} (p : R3 × ℝ),
      z₀ ∈ interior (polyCellSet Q) →
      inner ℝ p.1 z₀ ≤ p.2 →
      ((∀ x ∈ polyCellSet Q, inner ℝ p.1 x ≤ p.2) ∨
       (∀ x ∈ polyCellSet Q, p.2 ≤ inner ℝ p.1 x)) →
      ∀ x ∈ polyCellSet Q, inner ℝ p.1 x ≤ p.2 := by
    intro Q z₀ p hz₀ hle₀ hDich
    rcases hDich with hle | hge
    · exact hle
    · by_cases hp0 : p.1 = 0
      · intro x _
        rw [hp0, inner_zero_left] at hle₀ ⊢
        exact hle₀
      · exfalso
        have hp_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp0
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀
        let t : ℝ := ε / (2 * ‖p.1‖)
        have ht_pos : 0 < t := div_pos hε (by linarith)
        let w : R3 := z₀ - t • p.1
        have hw_ball : w ∈ Metric.ball z₀ ε := by
          rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
              Real.norm_of_nonneg (le_of_lt ht_pos)]
          have hmul : t * ‖p.1‖ = ε / 2 := by
            dsimp [t]; field_simp [ne_of_gt hp_pos]
          linarith
        have hw_ge : p.2 ≤ inner ℝ p.1 w := hge w (interior_subset (hBall hw_ball))
        dsimp [w] at hw_ge
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at hw_ge
        have hpos_sq : 0 < t * ‖p.1‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hp_pos)
        linarith
  have hCommonPart : ∀ {X : Set R3} {cells₁ cells₂ : List PolyCell3},
      IsPolyCellPartition X cells₁ →
      IsPolyCellPartition X cells₂ →
      ∃ cells' : List PolyCell3,
        IsPolyCellPartition X cells' ∧
        (∀ Q ∈ cells',
          (∃ H₁ ∈ cells₁, polyCellSet Q ⊆ polyCellSet H₁) ∧
          (∃ H₂ ∈ cells₂, polyCellSet Q ⊆ polyCellSet H₂)) := by
    intro X cells₁ cells₂ hP₁ hP₂
    obtain ⟨cells', hP', hSub₁, hDich⟩ := hRefiner X cells₁ cells₂.flatten hP₁
    refine ⟨cells', hP', fun Q hQ => ⟨hSub₁ Q hQ, ?_⟩⟩
    obtain ⟨z₀, hz₀⟩ := hP'.1 Q hQ
    have hz₀_X : z₀ ∈ X := by
      rw [hP'.2.2]; exact ⟨Q, hQ, interior_subset hz₀⟩
    rw [hP₂.2.2] at hz₀_X
    obtain ⟨H₂, hH₂, hz₀_H₂⟩ := hz₀_X
    refine ⟨H₂, hH₂, fun x hxQ p hp => ?_⟩
    have hp_flat : p ∈ cells₂.flatten := List.mem_flatten.mpr ⟨H₂, hH₂, hp⟩
    exact hIntSign p hz₀ (hz₀_H₂ p hp) (hDich Q hQ p hp_flat) x hxQ
  let IsPAScalarOn (X : Set R3) (f : R3 → ℝ) : Prop :=
    Continuous f ∧
    ∃ cells : List PolyCell3,
      IsPolyCellPartition X cells ∧
      ∀ H ∈ cells, ∃ (v : R3) (c : ℝ), ∀ x ∈ polyCellSet H, f x = inner ℝ v x + c
  have hSingleCellPart : ∀ (X : Set R3) (H₀ : PolyCell3),
      X = polyCellSet H₀ → (interior X).Nonempty → IsPolyCellPartition X [H₀] := by
    intro X H₀ hEq hInt
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rw [List.mem_singleton.mp hH, ← hEq]
      exact hInt
    · intro i j hij
      exfalso
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      exact hij (Fin.ext (by omega))
    · ext x; simp [hEq]
  have pa_congr : ∀ {X : Set R3} {f₁ f₂ : R3 → ℝ},
      IsPAScalarOn X f₁ → (∀ x, f₁ x = f₂ x) → IsPAScalarOn X f₂ := by
    intro X f₁ f₂ hf hEq
    have hfun : f₂ = f₁ := funext (fun x => (hEq x).symm)
    rwa [hfun]
  have pa_const : ∀ {X : Set R3} {cells₀ : List PolyCell3},
      IsPolyCellPartition X cells₀ → ∀ c : ℝ, IsPAScalarOn X (fun _ => c) := by
    intro X cells₀ hP₀ c
    exact ⟨continuous_const, cells₀, hP₀, fun H _ => ⟨0, c, fun x _ => by simp⟩⟩
  have pa_coord : ∀ {X : Set R3} {cells₀ : List PolyCell3},
      IsPolyCellPartition X cells₀ → ∀ i : Fin 3, IsPAScalarOn X (fun x => x i) := by
    intro X cells₀ hP₀ i
    let e_i : R3 :=
      if i.val = 0 then BraidClosure.mkR3 1 0 0
      else if i.val = 1 then BraidClosure.mkR3 0 1 0
      else BraidClosure.mkR3 0 0 1
    refine ⟨PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i, cells₀, hP₀, fun H _ => ⟨e_i, 0, ?_⟩⟩
    intro x _
    fin_cases i <;> simp [e_i, hInnerMk]
  have pa_smul : ∀ {X : Set R3} {f : R3 → ℝ},
      IsPAScalarOn X f → ∀ r : ℝ, IsPAScalarOn X (fun x => r * f x) := by
    intro X f ⟨hCf, cells, hP, hAff⟩ r
    refine ⟨continuous_const.mul hCf, cells, hP, fun H hH => ?_⟩
    obtain ⟨v, c, hvc⟩ := hAff H hH
    refine ⟨r • v, r * c, fun x hx => ?_⟩
    dsimp only
    rw [hvc x hx, inner_smul_left]
    simp; ring
  have pa_add : ∀ {X : Set R3} {f g : R3 → ℝ},
      IsPAScalarOn X f → IsPAScalarOn X g → IsPAScalarOn X (fun x => f x + g x) := by
    intro X f g ⟨hCf, cf_list, hPf, hAf⟩ ⟨hCg, cg_list, hPg, hAg⟩
    obtain ⟨cells', hP', hSub⟩ := hCommonPart hPf hPg
    refine ⟨hCf.add hCg, cells', hP', fun Q hQ => ?_⟩
    obtain ⟨⟨H₁, hH₁, hS₁⟩, ⟨H₂, hH₂, hS₂⟩⟩ := hSub Q hQ
    obtain ⟨v₁, c₁, hvc₁⟩ := hAf H₁ hH₁
    obtain ⟨v₂, c₂, hvc₂⟩ := hAg H₂ hH₂
    refine ⟨v₁ + v₂, c₁ + c₂, fun x hx => ?_⟩
    dsimp only
    rw [hvc₁ x (hS₁ hx), hvc₂ x (hS₂ hx), inner_add_left]
    ring
  have pa_neg : ∀ {X : Set R3} {f : R3 → ℝ},
      IsPAScalarOn X f → IsPAScalarOn X (fun x => -f x) :=
    fun hf => pa_congr (pa_smul hf (-1)) (fun x => by ring)
  have pa_sub : ∀ {X : Set R3} {f g : R3 → ℝ},
      IsPAScalarOn X f → IsPAScalarOn X g → IsPAScalarOn X (fun x => f x - g x) :=
    fun hf hg => pa_congr (pa_add hf (pa_neg hg)) (fun x => by ring)
  have pa_max : ∀ {X : Set R3} {f g : R3 → ℝ},
      IsPAScalarOn X f → IsPAScalarOn X g → IsPAScalarOn X (fun x => max (f x) (g x)) := by
    intro X f g ⟨hCf, cf_list, hPf, hAf⟩ ⟨hCg, cg_list, hPg, hAg⟩
    obtain ⟨cells₁, hP₁, hSub₁⟩ := hCommonPart hPf hPg
    have hBoth : ∀ H : {H // H ∈ cells₁},
        ∃ (vf : R3) (cf : ℝ) (vg : R3) (cg : ℝ),
          ∀ x ∈ polyCellSet H.1, f x = inner ℝ vf x + cf ∧ g x = inner ℝ vg x + cg := by
      rintro ⟨H, hH⟩
      obtain ⟨⟨H₁, hH₁, hS₁⟩, ⟨H₂, hH₂, hS₂⟩⟩ := hSub₁ H hH
      obtain ⟨vf, cf, hvf⟩ := hAf H₁ hH₁
      obtain ⟨vg, cg, hvg⟩ := hAg H₂ hH₂
      exact ⟨vf, cf, vg, cg, fun x hx => ⟨hvf x (hS₁ hx), hvg x (hS₂ hx)⟩⟩
    choose vf cf vg cg hfg using hBoth
    let planes : List (R3 × ℝ) :=
      cells₁.attach.map (fun H => (vf H - vg H, cg H - cf H))
    obtain ⟨cells₂, hP₂, hSub₂, hDich₂⟩ := hRefiner X cells₁ planes hP₁
    refine ⟨hCf.max hCg, cells₂, hP₂, fun Q hQ => ?_⟩
    obtain ⟨H, hH, hSQ⟩ := hSub₂ Q hQ
    let Ha : {H // H ∈ cells₁} := ⟨H, hH⟩
    have hp_mem : (vf Ha - vg Ha, cg Ha - cf Ha) ∈ planes :=
      List.mem_map.mpr ⟨Ha, List.mem_attach _ _, rfl⟩
    rcases hDich₂ Q hQ _ hp_mem with hle | hge
    · refine ⟨vg Ha, cg Ha, fun x hx => ?_⟩
      obtain ⟨hfx, hgx⟩ := hfg Ha x (hSQ hx)
      have hcmp := hle x hx
      rw [inner_sub_left] at hcmp
      have hfg_le : f x ≤ g x := by linarith
      dsimp only
      rw [max_eq_right hfg_le, hgx]
    · refine ⟨vf Ha, cf Ha, fun x hx => ?_⟩
      obtain ⟨hfx, hgx⟩ := hfg Ha x (hSQ hx)
      have hcmp := hge x hx
      rw [inner_sub_left] at hcmp
      have hgf_le : g x ≤ f x := by linarith
      dsimp only
      rw [max_eq_left hgf_le, hfx]
  have pa_min : ∀ {X : Set R3} {f g : R3 → ℝ},
      IsPAScalarOn X f → IsPAScalarOn X g → IsPAScalarOn X (fun x => min (f x) (g x)) := by
    intro X f g hf hg
    refine pa_congr (pa_neg (pa_max (pa_neg hf) (pa_neg hg))) (fun x => ?_)
    rcases le_total (f x) (g x) with h | h
    · rw [max_eq_left (neg_le_neg h), neg_neg, min_eq_left h]
    · rw [max_eq_right (neg_le_neg h), neg_neg, min_eq_right h]
  have pa_abs : ∀ {X : Set R3} {f : R3 → ℝ},
      IsPAScalarOn X f → IsPAScalarOn X (fun x => |f x|) :=
    fun hf => pa_congr (pa_max hf (pa_neg hf)) (fun x => abs_eq_max_neg.symm)
  have hPA_of_coords : ∀ {X : Set R3} (F : R3 → R3),
      IsPAScalarOn X (fun x => F x 0) →
      IsPAScalarOn X (fun x => F x 1) →
      IsPAScalarOn X (fun x => F x 2) →
      IsPiecewiseAffineMapOn X F := by
    intro X F ⟨hC₀, c₀_list, hP₀, hA₀⟩ ⟨hC₁, c₁_list, hP₁, hA₁⟩ ⟨hC₂, c₂_list, hP₂, hA₂⟩
    have hContF : Continuous F := by
      have hFEq : F = fun x : R3 => WithLp.toLp 2 (fun i : Fin 3 => F x i) := by
        funext x; ext i; rfl
      rw [hFEq]
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact hC₀
      · exact hC₁
      · exact hC₂
    obtain ⟨cells₀₁, hP₀₁, hSub₀₁⟩ := hCommonPart hP₀ hP₁
    obtain ⟨cells₀₁₂, hP₀₁₂, hSub₀₁₂⟩ := hCommonPart hP₀₁ hP₂
    refine ⟨hContF.continuousOn, cells₀₁₂, hP₀₁₂, fun Q hQ => ?_⟩
    obtain ⟨⟨Q₀₁, hQ₀₁, hSQ₀₁⟩, ⟨H₂, hH₂, hS₂⟩⟩ := hSub₀₁₂ Q hQ
    obtain ⟨⟨H₀, hH₀, hS₀⟩, ⟨H₁, hH₁, hS₁⟩⟩ := hSub₀₁ Q₀₁ hQ₀₁
    obtain ⟨v₀, d₀, hv₀⟩ := hA₀ H₀ hH₀
    obtain ⟨v₁, d₁, hv₁⟩ := hA₁ H₁ hH₁
    obtain ⟨v₂, d₂, hv₂⟩ := hA₂ H₂ hH₂
    let L : R3 →ₗ[ℝ] R3 :=
      { toFun := fun x => BraidClosure.mkR3 (inner ℝ v₀ x) (inner ℝ v₁ x) (inner ℝ v₂ x)
        map_add' := fun x y => by ext i; fin_cases i <;> simp [BraidClosure.mkR3, inner_add_right]
        map_smul' := fun r x => by ext i; fin_cases i <;> simp [BraidClosure.mkR3, inner_smul_right] }
    let A : R3 →ᵃ[ℝ] R3 := L.toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 d₀ d₁ d₂)
    refine ⟨A, fun x hx => ?_⟩
    ext i
    fin_cases i
    · exact hv₀ x (hS₀ (hSQ₀₁ hx))
    · exact hv₁ x (hS₁ (hSQ₀₁ hx))
    · exact hv₂ x (hS₂ hx)

  
  
  
  have hFin4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
    intro k; fin_cases k <;> simp
  let keplerCorner : Fin 4 → R3 := fun k =>
    if k = 0 then BraidClosure.mkR3 (-1) (-1) (-1)
    else if k = 1 then BraidClosure.mkR3 (-1) 1 1
    else if k = 2 then BraidClosure.mkR3 1 (-1) 1
    else BraidClosure.mkR3 1 1 (-1)
  let keplerForm : Fin 4 → R3 → ℝ := fun k x =>
    keplerCorner k 0 * x 0 + keplerCorner k 1 * x 1 + keplerCorner k 2 * x 2
  let keplerOtherMax : Fin 4 → R3 → ℝ := fun k x =>
    if k = 0 then max (keplerForm 1 x) (max (keplerForm 2 x) (keplerForm 3 x))
    else if k = 1 then max (keplerForm 0 x) (max (keplerForm 2 x) (keplerForm 3 x))
    else if k = 2 then max (keplerForm 0 x) (max (keplerForm 1 x) (keplerForm 3 x))
    else max (keplerForm 0 x) (max (keplerForm 1 x) (keplerForm 2 x))
  let keplerDelta : Fin 4 → R3 → ℝ := fun k x =>
    max 0 (keplerForm k x - keplerOtherMax k x)
  let keplerFwd : R3 → R3 := fun x =>
    x + (1 / 2 : ℝ) • (
      keplerDelta 0 x • keplerCorner 0 +
      keplerDelta 1 x • keplerCorner 1 +
      keplerDelta 2 x • keplerCorner 2 +
      keplerDelta 3 x • keplerCorner 3)
  let keplerInv : R3 → R3 := fun y =>
    y - (1 / 6 : ℝ) • (
      keplerDelta 0 y • keplerCorner 0 +
      keplerDelta 1 y • keplerCorner 1 +
      keplerDelta 2 y • keplerCorner 2 +
      keplerDelta 3 y • keplerCorner 3)
  let M_tet : R3 → ℝ := fun x =>
    max (keplerForm 0 x) (max (keplerForm 1 x) (max (keplerForm 2 x) (keplerForm 3 x)))

  have hTetCellNormals :
      -tetNormal1 pssModelTet3 = BraidClosure.mkR3 4 4 (-4) ∧
      -tetNormal2 pssModelTet3 = BraidClosure.mkR3 (-4) (-4) (-4) ∧
      -tetNormal3 pssModelTet3 = BraidClosure.mkR3 4 (-4) 4 ∧
      tetNormal0 pssModelTet3 = BraidClosure.mkR3 (-4) 4 4 ∧
      tetDet pssModelTet3 = 16 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [pssModelTet3, tetNormal1, crossR3, BraidClosure.mkR3] <;> norm_num
    · ext i; fin_cases i <;> simp [pssModelTet3, tetNormal2, crossR3, BraidClosure.mkR3] <;> norm_num
    · ext i; fin_cases i <;> simp [pssModelTet3, tetNormal3, crossR3, BraidClosure.mkR3] <;> norm_num
    · ext i; fin_cases i <;>
        simp [pssModelTet3, tetNormal0, tetNormal1, tetNormal2, tetNormal3, crossR3, BraidClosure.mkR3] <;>
        norm_num
    · simp [pssModelTet3, tetDet, det3Vec, BraidClosure.mkR3]; norm_num

  have hKtetIff : ∀ x : R3, x ∈ polyCellSet (tetCell pssModelTet3) ↔ M_tet x ≤ 1 := by
    intro x
    obtain ⟨hn1, hn2, hn3, hn0, hdet⟩ := hTetCellNormals
    simp only [polyCellSet, tetCell, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Set.mem_setOf_eq, hn1, hn2, hn3, hn0, hdet, hInnerMk]
    have hT0 : pssModelTet3.1 0 = 1 ∧ pssModelTet3.1 1 = -1 ∧ pssModelTet3.1 2 = -1 :=
      ⟨rfl, rfl, rfl⟩
    rw [hT0.1, hT0.2.1, hT0.2.2]
    dsimp only [M_tet, keplerForm, keplerCorner]
    simp only [max_le_iff]
    change (4 * x 0 + 4 * x 1 + -4 * x 2 ≤ 4 * 1 + 4 * -1 + -4 * -1 ∧
            (-4 * x 0 + -4 * x 1 + -4 * x 2 ≤ -4 * 1 + -4 * -1 + -4 * -1 ∧
             4 * x 0 + -4 * x 1 + 4 * x 2 ≤ 4 * 1 + -4 * -1 + 4 * -1 ∧
             -4 * x 0 + 4 * x 1 + 4 * x 2 ≤ (-4 * 1 + 4 * -1 + 4 * -1) + 16)) ↔
           (-1 * x 0 + -1 * x 1 + -1 * x 2 ≤ 1 ∧
            -1 * x 0 + 1 * x 1 + 1 * x 2 ≤ 1 ∧
            1 * x 0 + -1 * x 1 + 1 * x 2 ≤ 1 ∧
            1 * x 0 + 1 * x 1 + -1 * x 2 ≤ 1)
    constructor
    · rintro ⟨h3, h0, h2, h1⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h0, h1, h2, h3⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

  have hContMtet : Continuous M_tet := by
    have hCF : ∀ k : Fin 4, Continuous (keplerForm k) := fun k =>
      ((continuous_const.mul (hContCoord 0)).add (continuous_const.mul (hContCoord 1))).add
        (continuous_const.mul (hContCoord 2))
    exact (hCF 0).max ((hCF 1).max ((hCF 2).max (hCF 3)))

  have hCornerNormLe2 : ∀ k : Fin 4, ‖keplerCorner k‖ ≤ 2 := by
    intro k
    have hsq : ‖keplerCorner k‖ ^ 2 = 3 := by
      rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (keplerCorner k), Fin.sum_univ_three]
      rcases hFin4 k with rfl | rfl | rfl | rfl <;> simp [keplerCorner, BraidClosure.mkR3] <;> norm_num
    have hnn : 0 ≤ ‖keplerCorner k‖ := norm_nonneg _
    nlinarith

  have hFormShift : ∀ (z : R3) (c : ℝ) (k j : Fin 4),
      keplerForm j (z + c • keplerCorner k) =
        keplerForm j z + c * (if j = k then 3 else -1) := by
    intro z c k j
    rcases hFin4 k with rfl | rfl | rfl | rfl <;>
      rcases hFin4 j with rfl | rfl | rfl | rfl <;>
      simp [keplerForm, keplerCorner, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      ring

  have hIntKtetEq : interior (polyCellSet (tetCell pssModelTet3)) = {x : R3 | M_tet x < 1} := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      change M_tet x < 1
      dsimp only [M_tet]
      rw [max_lt_iff, max_lt_iff, max_lt_iff]
      have hEach : ∀ k : Fin 4, keplerForm k x < 1 := by
        intro k
        let w : R3 := x + (ε / 4) • keplerCorner k
        have hw_ball : w ∈ Metric.ball x ε := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (by linarith)]
          have hck := hCornerNormLe2 k
          nlinarith
        have hw_mem : M_tet w ≤ 1 := (hKtetIff w).mp (interior_subset (hBall hw_ball))
        have hfk_le : keplerForm k w ≤ M_tet w := by
          rcases hFin4 k with rfl | rfl | rfl | rfl <;> dsimp only [M_tet]
          · exact le_max_left _ _
          · exact le_trans (le_max_left _ _) (le_max_right _ _)
          · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
          · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        have hfw := hFormShift x (ε / 4) k k
        simp only [↓reduceIte] at hfw
        dsimp [w] at hfk_le
        linarith
      exact ⟨hEach 0, hEach 1, hEach 2, hEach 3⟩
    · refine interior_maximal ?_ (isOpen_lt hContMtet continuous_const)
      intro x hx
      exact (hKtetIff x).mpr (le_of_lt hx)

  have hIntKtetNe : (interior (polyCellSet (tetCell pssModelTet3))).Nonempty := by
    rw [hIntKtetEq]
    refine ⟨0, ?_⟩
    change M_tet 0 < 1
    have h0 : ∀ k : Fin 4, keplerForm k 0 = 0 := fun k => by simp [keplerForm]
    simp [M_tet, h0]

  have hBdryKtetIff : ∀ x : R3,
      x ∈ polyCellSet (tetCell pssModelTet3) \ interior (polyCellSet (tetCell pssModelTet3)) ↔
        M_tet x = 1 := by
    intro x
    rw [Set.mem_diff, hKtetIff, hIntKtetEq, Set.mem_setOf_eq]
    exact ⟨fun ⟨hle, hnlt⟩ => le_antisymm hle (not_lt.mp hnlt),
           fun heq => ⟨le_of_eq heq, by linarith⟩⟩

  have hMaxChoice4 : ∀ z : R3,
      ∃ k : Fin 4, keplerOtherMax k z ≤ keplerForm k z ∧ M_tet z = keplerForm k z := by
    intro z
    set f0 := keplerForm 0 z
    set f1 := keplerForm 1 z
    set f2 := keplerForm 2 z
    set f3 := keplerForm 3 z
    rcases le_total (max f1 (max f2 f3)) f0 with h0 | h0
    · exact ⟨0, h0, max_eq_left h0⟩
    · rcases le_total (max f2 f3) f1 with h1 | h1
      · have hm1 : max f1 (max f2 f3) = f1 := max_eq_left h1
        have hf01 : f0 ≤ f1 := by linarith
        exact ⟨1, max_le hf01 h1, by change max f0 (max f1 (max f2 f3)) = f1; rw [hm1, max_eq_right hf01]⟩
      · rcases le_total f3 f2 with h2 | h2
        · have hm2 : max f2 f3 = f2 := max_eq_left h2
          have hf12 : f1 ≤ f2 := by linarith
          have hf02 : f0 ≤ f2 := by rw [hm2, max_eq_right hf12] at h0; exact h0
          refine ⟨2, max_le hf02 (max_le hf12 h2), ?_⟩
          change max f0 (max f1 (max f2 f3)) = f2
          rw [hm2, max_eq_right hf12, max_eq_right hf02]
        · have hm3 : max f2 f3 = f3 := max_eq_right h2
          have hf13 : f1 ≤ f3 := by linarith
          have hf03 : f0 ≤ f3 := by rw [hm3, max_eq_right hf13] at h0; exact h0
          refine ⟨3, max_le hf03 (max_le hf13 h2), ?_⟩
          change max f0 (max f1 (max f2 f3)) = f3
          rw [hm3, max_eq_right hf13, max_eq_right hf03]

  have hDeltaOfMax : ∀ (z : R3) (k : Fin 4),
      keplerOtherMax k z ≤ keplerForm k z →
      keplerDelta k z = keplerForm k z - keplerOtherMax k z ∧
      ∀ j : Fin 4, j ≠ k → keplerDelta j z = 0 := by
    intro z k hk
    refine ⟨max_eq_right (by linarith), ?_⟩
    intro j hj
    dsimp only [keplerDelta]
    apply max_eq_left
    set f0 := keplerForm 0 z
    set f1 := keplerForm 1 z
    set f2 := keplerForm 2 z
    set f3 := keplerForm 3 z
    rcases hFin4 k with rfl | rfl | rfl | rfl <;>
      rcases hFin4 j with rfl | rfl | rfl | rfl <;>
      try exact absurd rfl hj
    all_goals
      simp only [keplerOtherMax, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide,
        show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
        show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
        show (3 : Fin 4) ≠ 2 by decide, max_le_iff] at hk ⊢
      linarith [le_max_left f0 (max f2 f3), le_max_right f0 (max f2 f3),
                le_max_left f0 (max f1 f3), le_max_right f0 (max f1 f3),
                le_max_left f0 (max f1 f2), le_max_right f0 (max f1 f2),
                le_max_left f1 (max f2 f3), le_max_right f1 (max f2 f3),
                le_max_left f1 f2, le_max_right f1 f2,
                le_max_left f1 f3, le_max_right f1 f3,
                le_max_left f2 f3, le_max_right f2 f3]

  have hOtherMaxShift : ∀ (z : R3) (c : ℝ) (k : Fin 4),
      keplerOtherMax k (z + c • keplerCorner k) = keplerOtherMax k z - c := by
    have hMaxSub : ∀ a b c : ℝ, max (a - c) (b - c) = max a b - c := by
      intro a b c
      rcases le_total a b with h | h
      · rw [max_eq_right h, max_eq_right (by linarith)]
      · rw [max_eq_left h, max_eq_left (by linarith)]
    intro z c k
    rcases hFin4 k with rfl | rfl | rfl | rfl <;>
      simp [keplerOtherMax, hFormShift, ← sub_eq_add_neg, hMaxSub]

  have hFwdSingle : ∀ (z : R3) (k : Fin 4),
      keplerOtherMax k z ≤ keplerForm k z →
      keplerFwd z = z + ((keplerForm k z - keplerOtherMax k z) / 2) • keplerCorner k := by
    intro z k hk
    obtain ⟨hdk, hdj⟩ := hDeltaOfMax z k hk
    dsimp only [keplerFwd]
    rcases hFin4 k with rfl | rfl | rfl | rfl
    · rw [hdk, hdj 1 (by decide), hdj 2 (by decide), hdj 3 (by decide)]
      simp [smul_smul, div_eq_inv_mul]
    · rw [hdj 0 (by decide), hdk, hdj 2 (by decide), hdj 3 (by decide)]
      simp [smul_smul, div_eq_inv_mul]
    · rw [hdj 0 (by decide), hdj 1 (by decide), hdk, hdj 3 (by decide)]
      simp [smul_smul, div_eq_inv_mul]
    · rw [hdj 0 (by decide), hdj 1 (by decide), hdj 2 (by decide), hdk]
      simp [smul_smul, div_eq_inv_mul]

  have hInvSingle : ∀ (z : R3) (k : Fin 4),
      keplerOtherMax k z ≤ keplerForm k z →
      keplerInv z = z + (-((keplerForm k z - keplerOtherMax k z) / 6)) • keplerCorner k := by
    intro z k hk
    obtain ⟨hdk, hdj⟩ := hDeltaOfMax z k hk
    dsimp only [keplerInv]
    rw [sub_eq_add_neg, ← neg_smul]
    rcases hFin4 k with rfl | rfl | rfl | rfl
    · rw [hdk, hdj 1 (by decide), hdj 2 (by decide), hdj 3 (by decide)]
      simp [smul_smul, div_eq_inv_mul]
    · rw [hdj 0 (by decide), hdk, hdj 2 (by decide), hdj 3 (by decide)]
      simp [smul_smul, div_eq_inv_mul]
    · rw [hdj 0 (by decide), hdj 1 (by decide), hdk, hdj 3 (by decide)]
      simp [smul_smul, div_eq_inv_mul]
    · rw [hdj 0 (by decide), hdj 1 (by decide), hdj 2 (by decide), hdk]
      simp [smul_smul, div_eq_inv_mul]

  have hKeplerLeft : ∀ x : R3, keplerInv (keplerFwd x) = x := by
    intro x
    obtain ⟨k, hk, _⟩ := hMaxChoice4 x
    let d : ℝ := keplerForm k x - keplerOtherMax k x
    have hy : keplerFwd x = x + (d / 2) • keplerCorner k := hFwdSingle x k hk
    have hfy : keplerForm k (keplerFwd x) = keplerForm k x + (3 / 2) * d := by
      rw [hy, hFormShift]; simp; ring
    have hoy : keplerOtherMax k (keplerFwd x) = keplerOtherMax k x - d / 2 := by
      rw [hy, hOtherMaxShift]
    have hky : keplerOtherMax k (keplerFwd x) ≤ keplerForm k (keplerFwd x) := by
      dsimp [d] at hfy hoy; linarith
    have hdiff_y : keplerForm k (keplerFwd x) - keplerOtherMax k (keplerFwd x) = 3 * d := by
      rw [hfy, hoy]; dsimp [d]; ring
    rw [hInvSingle (keplerFwd x) k hky, hdiff_y, hy, add_assoc, ← add_smul]
    have hzero : d / 2 + -(3 * d / 6) = 0 := by ring
    rw [hzero, zero_smul, add_zero]

  have hKeplerRight : ∀ y : R3, keplerFwd (keplerInv y) = y := by
    intro y
    obtain ⟨k, hk, _⟩ := hMaxChoice4 y
    let d : ℝ := keplerForm k y - keplerOtherMax k y
    have hx : keplerInv y = y + (-(d / 6)) • keplerCorner k := hInvSingle y k hk
    have hfx : keplerForm k (keplerInv y) = keplerForm k y - d / 2 := by
      rw [hx, hFormShift]; simp; ring
    have hox : keplerOtherMax k (keplerInv y) = keplerOtherMax k y + d / 6 := by
      rw [hx, hOtherMaxShift]; ring
    have hkx : keplerOtherMax k (keplerInv y) ≤ keplerForm k (keplerInv y) := by
      dsimp [d] at hfx hox; linarith
    have hdiff_x : keplerForm k (keplerInv y) - keplerOtherMax k (keplerInv y) = d / 3 := by
      rw [hfx, hox]; dsimp [d]; ring
    rw [hFwdSingle (keplerInv y) k hkx, hdiff_x, hx, add_assoc, ← add_smul]
    have hzero : -(d / 6) + (d / 3) / 2 = 0 := by ring
    rw [hzero, zero_smul, add_zero]

  have hSup2OfMax : ∀ (z : R3) (k : Fin 4),
      keplerOtherMax k z ≤ keplerForm k z →
      2 * supNorm3 z = keplerForm k z + keplerOtherMax k z := by
    intro z k hk
    have hpairs :
        keplerForm 2 z + keplerForm 3 z = 2 * z 0 ∧
        keplerForm 0 z + keplerForm 1 z = -2 * z 0 ∧
        keplerForm 1 z + keplerForm 3 z = 2 * z 1 ∧
        keplerForm 0 z + keplerForm 2 z = -2 * z 1 ∧
        keplerForm 1 z + keplerForm 2 z = 2 * z 2 ∧
        keplerForm 0 z + keplerForm 3 z = -2 * z 2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [keplerForm, keplerCorner, BraidClosure.mkR3] <;> ring
    obtain ⟨hp0a, hp0b, hp1a, hp1b, hp2a, hp2b⟩ := hpairs
    have hTwoSup : 2 * supNorm3 z =
        max (max (keplerForm 2 z + keplerForm 3 z) (keplerForm 0 z + keplerForm 1 z))
          (max (max (keplerForm 1 z + keplerForm 3 z) (keplerForm 0 z + keplerForm 2 z))
               (max (keplerForm 1 z + keplerForm 2 z) (keplerForm 0 z + keplerForm 3 z))) := by
      have hMulMax : ∀ a b : ℝ, 2 * max a b = max (2 * a) (2 * b) :=
        fun a b => mul_max_of_nonneg a b (by norm_num)
      have hMulAbs : ∀ r : ℝ, 2 * |r| = max (2 * r) (-2 * r) := by
        intro r
        rcases le_total 0 r with hr | hr
        · rw [abs_of_nonneg hr, max_eq_left (by linarith)]
        · rw [abs_of_nonpos hr, max_eq_right (by linarith)]; ring
      dsimp only [supNorm3]
      rw [hMulMax, hMulMax, hMulAbs, hMulAbs, hMulAbs, hp0a, hp0b, hp1a, hp1b, hp2a, hp2b]
    rw [hTwoSup]
    set f0 := keplerForm 0 z
    set f1 := keplerForm 1 z
    set f2 := keplerForm 2 z
    set f3 := keplerForm 3 z
    apply le_antisymm
    · simp only [max_le_iff]
      rcases hFin4 k with rfl | rfl | rfl | rfl
      · change max f1 (max f2 f3) ≤ f0 at hk
        simp only [keplerOtherMax, ↓reduceIte]
        simp only [max_le_iff] at hk
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
          linarith [le_max_left f1 (max f2 f3), le_max_right f1 (max f2 f3),
                    le_max_left f2 f3, le_max_right f2 f3]
      · change max f0 (max f2 f3) ≤ f1 at hk
        simp only [keplerOtherMax, show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte]
        simp only [max_le_iff] at hk
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
          linarith [le_max_left f0 (max f2 f3), le_max_right f0 (max f2 f3),
                    le_max_left f2 f3, le_max_right f2 f3]
      · change max f0 (max f1 f3) ≤ f2 at hk
        simp only [keplerOtherMax, show (2 : Fin 4) ≠ 0 by decide,
          show (2 : Fin 4) ≠ 1 by decide, ↓reduceIte]
        simp only [max_le_iff] at hk
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
          linarith [le_max_left f0 (max f1 f3), le_max_right f0 (max f1 f3),
                    le_max_left f1 f3, le_max_right f1 f3]
      · change max f0 (max f1 f2) ≤ f3 at hk
        simp only [keplerOtherMax, show (3 : Fin 4) ≠ 0 by decide,
          show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte]
        simp only [max_le_iff] at hk
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
          linarith [le_max_left f0 (max f1 f2), le_max_right f0 (max f1 f2),
                    le_max_left f1 f2, le_max_right f1 f2]
    · set R := max (max (f2 + f3) (f0 + f1)) (max (max (f1 + f3) (f0 + f2)) (max (f1 + f2) (f0 + f3)))
      have hR1 : f2 + f3 ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
      have hR2 : f0 + f1 ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
      have hR3 : f1 + f3 ≤ R := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      have hR4 : f0 + f2 ≤ R := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      have hR5 : f1 + f2 ≤ R := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have hR6 : f0 + f3 ≤ R := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      rcases hFin4 k with rfl | rfl | rfl | rfl
      · change f0 + max f1 (max f2 f3) ≤ R
        rcases max_choice f1 (max f2 f3) with h | h <;>
          [rw [h]; (rw [h]; rcases max_choice f2 f3 with h' | h' <;> rw [h'])] <;> linarith
      · change f1 + max f0 (max f2 f3) ≤ R
        rcases max_choice f0 (max f2 f3) with h | h <;>
          [rw [h]; (rw [h]; rcases max_choice f2 f3 with h' | h' <;> rw [h'])] <;> linarith
      · change f2 + max f0 (max f1 f3) ≤ R
        rcases max_choice f0 (max f1 f3) with h | h <;>
          [rw [h]; (rw [h]; rcases max_choice f1 f3 with h' | h' <;> rw [h'])] <;> linarith
      · change f3 + max f0 (max f1 f2) ≤ R
        rcases max_choice f0 (max f1 f2) with h | h <;>
          [rw [h]; (rw [h]; rcases max_choice f1 f2 with h' | h' <;> rw [h'])] <;> linarith

  have hKeplerGauge : ∀ x : R3, supNorm3 (keplerFwd x) = M_tet x := by
    intro x
    obtain ⟨k, hk, hMk⟩ := hMaxChoice4 x
    let d : ℝ := keplerForm k x - keplerOtherMax k x
    have hy : keplerFwd x = x + (d / 2) • keplerCorner k := hFwdSingle x k hk
    have hfy : keplerForm k (keplerFwd x) = keplerForm k x + (3 / 2) * d := by
      rw [hy, hFormShift]; simp; ring
    have hoy : keplerOtherMax k (keplerFwd x) = keplerOtherMax k x - d / 2 := by
      rw [hy, hOtherMaxShift]
    have hky : keplerOtherMax k (keplerFwd x) ≤ keplerForm k (keplerFwd x) := by
      dsimp [d] at hfy hoy; linarith
    have h2 := hSup2OfMax (keplerFwd x) k hky
    rw [hfy, hoy] at h2
    dsimp [d] at h2
    linarith

  have hKeplerZero : keplerFwd 0 = 0 := by
    have h0 : ∀ k : Fin 4, keplerDelta k 0 = 0 := by
      intro k
      fin_cases k <;> simp [keplerDelta, keplerOtherMax, keplerForm]
    simp [keplerFwd, h0]

  
  
  
  let rhoTri : ℝ → ℝ → ℝ := fun y0 y1 => max (-y0) (max (-y1) (y0 + y1))
  let triToSq0 : ℝ → ℝ → ℝ := fun y0 y1 =>
    let d := (2 / 3 : ℝ) * (y0 - y1)
    let w := (y0 + y1) - (1 / 3 : ℝ) * |y0 - y1|
    let s := w + max 0 w
    (1 / 2 : ℝ) * (s + d)
  let triToSq1 : ℝ → ℝ → ℝ := fun y0 y1 =>
    let d := (2 / 3 : ℝ) * (y0 - y1)
    let w := (y0 + y1) - (1 / 3 : ℝ) * |y0 - y1|
    let s := w + max 0 w
    (1 / 2 : ℝ) * (s - d)
  let sqToTri0 : ℝ → ℝ → ℝ := fun u0 u1 =>
    u0 + (1 / 2 : ℝ) * max 0 (u0 - u1) - (1 / 4 : ℝ) * max 0 (u0 + u1)
  let sqToTri1 : ℝ → ℝ → ℝ := fun u0 u1 =>
    u1 + (1 / 2 : ℝ) * max 0 (u1 - u0) - (1 / 4 : ℝ) * max 0 (u0 + u1)
  let pyr1d : ℝ → ℝ → ℝ := fun u t =>
    max (u - t / 2) (min (2 * u) (u + t / 2))
  let pyr1dInv : ℝ → ℝ → ℝ := fun v t =>
    min (v + t / 2) (max (v / 2) (v - t / 2))
  let pyrFwd : R3 → R3 := fun y =>
    let u0 := triToSq0 (y 0) (y 1)
    let u1 := triToSq1 (y 0) (y 1)
    let mp := max (|u0|) (|u1|)
    let t := max 0 (min (2 * y 2) (mp + y 2))
    BraidClosure.mkR3 (pyr1d u0 t) (pyr1d u1 t) t
  let pyrInv : R3 → R3 := fun x =>
    let t := max 0 (x 2)
    let m := max (|x 0|) (|x 1|)
    let u0 := pyr1dInv (x 0) t
    let u1 := pyr1dInv (x 1) t
    let u2 := max (t / 2) (t - m / 2)
    BraidClosure.mkR3 (sqToTri0 u0 u1) (sqToTri1 u0 u1) u2

  have hPyrNormals :
      tetNormal1 pssModelPyr3 = BraidClosure.mkR3 0 3 (-3) ∧
      tetNormal2 pssModelPyr3 = BraidClosure.mkR3 (-3) (-3) (-3) ∧
      tetNormal3 pssModelPyr3 = BraidClosure.mkR3 0 0 9 ∧
      tetNormal0 pssModelPyr3 = BraidClosure.mkR3 (-3) 0 3 ∧
      tetDet pssModelPyr3 = 9 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [pssModelPyr3, tetNormal1, crossR3, BraidClosure.mkR3] <;> norm_num
    · ext i; fin_cases i <;> simp [pssModelPyr3, tetNormal2, crossR3, BraidClosure.mkR3] <;> norm_num
    · ext i; fin_cases i <;> simp [pssModelPyr3, tetNormal3, crossR3, BraidClosure.mkR3] <;> try norm_num
    · ext i; fin_cases i <;>
        simp [pssModelPyr3, tetNormal0, tetNormal1, tetNormal2, tetNormal3, crossR3, BraidClosure.mkR3] <;>
        norm_num
    · simp [pssModelPyr3, tetDet, det3Vec, BraidClosure.mkR3]; norm_num

  have hPstdIff : ∀ y : R3,
      y ∈ polyCellSet (tetCell pssModelPyr3) ↔ 0 ≤ y 2 ∧ rhoTri (y 0) (y 1) + y 2 ≤ 1 := by
    intro y
    obtain ⟨hn1, hn2, hn3, hn0, hdet⟩ := hPyrNormals
    have hneg1 : -tetNormal1 pssModelPyr3 = BraidClosure.mkR3 0 (-3) 3 := by
      rw [hn1]; ext i; fin_cases i <;> simp [BraidClosure.mkR3]
    have hneg2 : -tetNormal2 pssModelPyr3 = BraidClosure.mkR3 3 3 3 := by
      rw [hn2]; ext i; fin_cases i <;> simp [BraidClosure.mkR3]
    have hneg3 : -tetNormal3 pssModelPyr3 = BraidClosure.mkR3 0 0 (-9) := by
      rw [hn3]; ext i; fin_cases i <;> simp [BraidClosure.mkR3]
    simp only [polyCellSet, tetCell, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Set.mem_setOf_eq, hneg1, hneg2, hneg3, hn0, hdet, hInnerMk]
    have hP0 : pssModelPyr3.1 0 = 2 ∧ pssModelPyr3.1 1 = -1 ∧ pssModelPyr3.1 2 = 0 :=
      ⟨rfl, rfl, rfl⟩
    rw [hP0.1, hP0.2.1, hP0.2.2]
    dsimp only [rhoTri]
    constructor
    · rintro ⟨h1, h2, h3, h0⟩
      refine ⟨by linarith, ?_⟩
      have hm1 : max (-y 1) (y 0 + y 1) ≤ 1 - y 2 := max_le (by linarith) (by linarith)
      have hm0 : max (-y 0) (max (-y 1) (y 0 + y 1)) ≤ 1 - y 2 := max_le (by linarith) hm1
      linarith
    · rintro ⟨hz, hm⟩
      have hm0 : -y 0 ≤ 1 - y 2 := le_trans (le_max_left _ _) (by linarith)
      have hm1 : -y 1 ≤ 1 - y 2 :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (by linarith)
      have hm2 : y 0 + y 1 ≤ 1 - y 2 :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (by linarith)
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

  have hPstdUpperIff : ∀ y : R3,
      (y ∈ polyCellSet (tetCell pssModelPyr3) ∧
        (tetBary0 pssModelPyr3 y = 0 ∨ tetBary1 pssModelPyr3 y = 0 ∨ tetBary2 pssModelPyr3 y = 0)) ↔
      (y ∈ polyCellSet (tetCell pssModelPyr3) ∧ rhoTri (y 0) (y 1) + y 2 = 1) := by
    intro y
    obtain ⟨hn1, hn2, hn3, _, hdet⟩ := hPyrNormals
    have hb1 : tetBary1 pssModelPyr3 y = (1 + y 1 - y 2) / 3 := by
      unfold tetBary1
      rw [hn1, hdet, inner_sub_right, hInnerMk, hInnerMk]
      change (0 * y 0 + 3 * y 1 + -3 * y 2 - (0 * 2 + 3 * -1 + -3 * 0)) / 9 = (1 + y 1 - y 2) / 3
      ring
    have hb2 : tetBary2 pssModelPyr3 y = (1 - y 0 - y 1 - y 2) / 3 := by
      unfold tetBary2
      rw [hn2, hdet, inner_sub_right, hInnerMk, hInnerMk]
      change (-3 * y 0 + -3 * y 1 + -3 * y 2 - (-3 * 2 + -3 * -1 + -3 * 0)) / 9 =
        (1 - y 0 - y 1 - y 2) / 3
      ring
    have hb3 : tetBary3 pssModelPyr3 y = y 2 := by
      unfold tetBary3
      rw [hn3, hdet, inner_sub_right, hInnerMk, hInnerMk]
      change (0 * y 0 + 0 * y 1 + 9 * y 2 - (0 * 2 + 0 * -1 + 9 * 0)) / 9 = y 2
      ring
    have hb0 : tetBary0 pssModelPyr3 y = (1 + y 0 - y 2) / 3 := by
      unfold tetBary0; rw [hb1, hb2, hb3]; ring
    rw [hb0, hb1, hb2]
    constructor
    · rintro ⟨hy, h0 | h1 | h2⟩
      · obtain ⟨_, hm⟩ := (hPstdIff y).mp hy
        have hle : -y 0 ≤ rhoTri (y 0) (y 1) := le_max_left _ _
        exact ⟨hy, by linarith⟩
      · obtain ⟨_, hm⟩ := (hPstdIff y).mp hy
        have hle : -y 1 ≤ rhoTri (y 0) (y 1) := le_trans (le_max_left _ _) (le_max_right _ _)
        exact ⟨hy, by linarith⟩
      · obtain ⟨_, hm⟩ := (hPstdIff y).mp hy
        have hle : y 0 + y 1 ≤ rhoTri (y 0) (y 1) := le_trans (le_max_right _ _) (le_max_right _ _)
        exact ⟨hy, by linarith⟩
    · rintro ⟨hy, heq⟩
      refine ⟨hy, ?_⟩
      dsimp only [rhoTri] at heq
      rcases max_choice (-y 0) (max (-y 1) (y 0 + y 1)) with h0 | h12
      · rw [h0] at heq; left; linarith
      · rw [h12] at heq
        rcases max_choice (-y 1) (y 0 + y 1) with h1 | h2
        · rw [h1] at heq; right; left; linarith
        · rw [h2] at heq; right; right; linarith

  have hIntPstdNe : (interior (polyCellSet (tetCell pssModelPyr3))).Nonempty := by
    let U_pyr : Set R3 := {y : R3 | 0 < y 2 ∧ rhoTri (y 0) (y 1) + y 2 < 1}
    have hContRho : Continuous (fun y : R3 => rhoTri (y 0) (y 1) + y 2) :=
      (((hContCoord 0).neg.max ((hContCoord 1).neg.max ((hContCoord 0).add (hContCoord 1)))).add
        (hContCoord 2))
    have hOpenU : IsOpen U_pyr :=
      (isOpen_lt continuous_const (hContCoord 2)).inter (isOpen_lt hContRho continuous_const)
    refine ⟨BraidClosure.mkR3 0 0 (1 / 4), interior_maximal ?_ hOpenU ?_⟩
    · intro y ⟨h1, h2⟩
      exact (hPstdIff y).mpr ⟨le_of_lt h1, le_of_lt h2⟩
    · change (0 : ℝ) < (BraidClosure.mkR3 0 0 (1 / 4)) 2 ∧
        rhoTri ((BraidClosure.mkR3 0 0 (1 / 4)) 0) ((BraidClosure.mkR3 0 0 (1 / 4)) 1) +
          (BraidClosure.mkR3 0 0 (1 / 4)) 2 < 1
      simp [BraidClosure.mkR3, rhoTri]; norm_num

  have hTriSqLeftAndGauge : ∀ y0 y1 : ℝ,
      sqToTri0 (triToSq0 y0 y1) (triToSq1 y0 y1) = y0 ∧
      sqToTri1 (triToSq0 y0 y1) (triToSq1 y0 y1) = y1 ∧
      max (|triToSq0 y0 y1|) (|triToSq1 y0 y1|) = rhoTri y0 y1 := by
    intro y0 y1
    let d : ℝ := (2 / 3 : ℝ) * (y0 - y1)
    let w : ℝ := (y0 + y1) - (1 / 3 : ℝ) * |y0 - y1|
    let s : ℝ := w + max 0 w
    let u0 : ℝ := (1 / 2 : ℝ) * (s + d)
    let u1 : ℝ := (1 / 2 : ℝ) * (s - d)
    change sqToTri0 u0 u1 = y0 ∧ sqToTri1 u0 u1 = y1 ∧ max (|u0|) (|u1|) = rhoTri y0 y1
    have hdiff : u0 - u1 = d := by dsimp [u0, u1]; ring
    have hndiff : u1 - u0 = -d := by dsimp [u0, u1]; ring
    have hsum : u0 + u1 = s := by dsimp [u0, u1]; ring
    rcases le_total y1 y0 with hy | hy <;> rcases le_total 0 w with hw | hw
    · have habs : |y0 - y1| = y0 - y1 := abs_of_nonneg (by linarith)
      have hw_eq : w = (2 / 3 : ℝ) * y0 + (4 / 3 : ℝ) * y1 := by dsimp [w]; rw [habs]; ring
      have hs_eq : s = 2 * w := by dsimp [s]; rw [max_eq_right hw]; ring
      have hd_nn : 0 ≤ d := by dsimp [d]; linarith
      have hs_nn : 0 ≤ s := by linarith
      have hm1 : max 0 (u0 - u1) = d := by rw [hdiff]; exact max_eq_right hd_nn
      have hm2 : max 0 (u1 - u0) = 0 := by rw [hndiff]; exact max_eq_left (by linarith)
      have hm3 : max 0 (u0 + u1) = s := by rw [hsum]; exact max_eq_right hs_nn
      have hu0_eq : u0 = y0 + y1 := by dsimp [u0, d]; rw [hs_eq, hw_eq]; ring
      refine ⟨by dsimp [sqToTri0]; rw [hm1, hm3]; dsimp [u0, d]; rw [hs_eq, hw_eq]; ring,
              by dsimp [sqToTri1]; rw [hm2, hm3]; dsimp [u1, d]; rw [hs_eq, hw_eq]; ring, ?_⟩
      have hu0_nn : 0 ≤ u0 := by rw [hu0_eq]; linarith
      have hu1_abs : |u1| ≤ u0 := abs_le.mpr ⟨by dsimp [u0, u1]; linarith, by dsimp [u0, u1]; linarith⟩
      rw [abs_of_nonneg hu0_nn, max_eq_left hu1_abs, hu0_eq]
      dsimp only [rhoTri]
      rw [max_eq_right (by linarith : -y1 ≤ y0 + y1),
          max_eq_right (by linarith : -y0 ≤ y0 + y1)]
    · have habs : |y0 - y1| = y0 - y1 := abs_of_nonneg (by linarith)
      have hw_eq : w = (2 / 3 : ℝ) * y0 + (4 / 3 : ℝ) * y1 := by dsimp [w]; rw [habs]; ring
      have hs_eq : s = w := by dsimp [s]; rw [max_eq_left hw]; ring
      have hd_nn : 0 ≤ d := by dsimp [d]; linarith
      have hs_np : s ≤ 0 := by linarith
      have hm1 : max 0 (u0 - u1) = d := by rw [hdiff]; exact max_eq_right hd_nn
      have hm2 : max 0 (u1 - u0) = 0 := by rw [hndiff]; exact max_eq_left (by linarith)
      have hm3 : max 0 (u0 + u1) = 0 := by rw [hsum]; exact max_eq_left hs_np
      have hu1_eq : u1 = y1 := by dsimp [u1, d]; rw [hs_eq, hw_eq]; ring
      refine ⟨by dsimp [sqToTri0]; rw [hm1, hm3]; dsimp [u0, d]; rw [hs_eq, hw_eq]; ring,
              by dsimp [sqToTri1]; rw [hm2, hm3]; linarith, ?_⟩
      have hy1_np : y1 ≤ 0 := by linarith
      have hu0_abs : |u0| ≤ -y1 := abs_le.mpr
        ⟨by dsimp [u0, d]; rw [hs_eq, hw_eq]; linarith,
         by dsimp [u0, d]; rw [hs_eq, hw_eq]; linarith⟩
      rw [hu1_eq, abs_of_nonpos hy1_np, max_eq_right hu0_abs]
      dsimp only [rhoTri]
      rw [max_eq_left (by linarith : y0 + y1 ≤ -y1), max_eq_right (by linarith : -y0 ≤ -y1)]
    · have habs : |y0 - y1| = y1 - y0 := by
        rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
      have hw_eq : w = (4 / 3 : ℝ) * y0 + (2 / 3 : ℝ) * y1 := by dsimp [w]; rw [habs]; ring
      have hs_eq : s = 2 * w := by dsimp [s]; rw [max_eq_right hw]; ring
      have hd_np : d ≤ 0 := by dsimp [d]; linarith
      have hs_nn : 0 ≤ s := by linarith
      have hm1 : max 0 (u0 - u1) = 0 := by rw [hdiff]; exact max_eq_left hd_np
      have hm2 : max 0 (u1 - u0) = -d := by rw [hndiff]; exact max_eq_right (by linarith)
      have hm3 : max 0 (u0 + u1) = s := by rw [hsum]; exact max_eq_right hs_nn
      have hu1_eq : u1 = y0 + y1 := by dsimp [u1, d]; rw [hs_eq, hw_eq]; ring
      refine ⟨by dsimp [sqToTri0]; rw [hm1, hm3]; dsimp [u0, d]; rw [hs_eq, hw_eq]; ring,
              by dsimp [sqToTri1]; rw [hm2, hm3]; dsimp [u1, d]; rw [hs_eq, hw_eq]; ring, ?_⟩
      have hu1_nn : 0 ≤ u1 := by rw [hu1_eq]; linarith
      have hu0_abs : |u0| ≤ u1 := abs_le.mpr ⟨by dsimp [u0, u1]; linarith, by dsimp [u0, u1]; linarith⟩
      rw [abs_of_nonneg hu1_nn, max_eq_right hu0_abs, hu1_eq]
      dsimp only [rhoTri]
      rw [max_eq_right (by linarith : -y1 ≤ y0 + y1),
          max_eq_right (by linarith : -y0 ≤ y0 + y1)]
    · have habs : |y0 - y1| = y1 - y0 := by
        rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
      have hw_eq : w = (4 / 3 : ℝ) * y0 + (2 / 3 : ℝ) * y1 := by dsimp [w]; rw [habs]; ring
      have hs_eq : s = w := by dsimp [s]; rw [max_eq_left hw]; ring
      have hd_np : d ≤ 0 := by dsimp [d]; linarith
      have hs_np : s ≤ 0 := by linarith
      have hm1 : max 0 (u0 - u1) = 0 := by rw [hdiff]; exact max_eq_left hd_np
      have hm2 : max 0 (u1 - u0) = -d := by rw [hndiff]; exact max_eq_right (by linarith)
      have hm3 : max 0 (u0 + u1) = 0 := by rw [hsum]; exact max_eq_left hs_np
      have hu0_eq : u0 = y0 := by dsimp [u0, d]; rw [hs_eq, hw_eq]; ring
      refine ⟨by dsimp [sqToTri0]; rw [hm1, hm3]; linarith,
              by dsimp [sqToTri1]; rw [hm2, hm3]; dsimp [u1, d]; rw [hs_eq, hw_eq]; ring, ?_⟩
      have hy0_np : y0 ≤ 0 := by linarith
      have hu1_abs : |u1| ≤ -y0 := abs_le.mpr
        ⟨by dsimp [u1, d]; rw [hs_eq, hw_eq]; linarith,
         by dsimp [u1, d]; rw [hs_eq, hw_eq]; linarith⟩
      rw [hu0_eq, abs_of_nonpos hy0_np, max_eq_left hu1_abs]
      dsimp only [rhoTri]
      symm; apply max_eq_left
      exact max_le (by linarith) (by linarith)

  have hTriSqRight : ∀ u0 u1 : ℝ,
      triToSq0 (sqToTri0 u0 u1) (sqToTri1 u0 u1) = u0 ∧
      triToSq1 (sqToTri0 u0 u1) (sqToTri1 u0 u1) = u1 := by
    intro u0 u1
    let y0 := sqToTri0 u0 u1
    let y1 := sqToTri1 u0 u1
    change triToSq0 y0 y1 = u0 ∧ triToSq1 y0 y1 = u1
    rcases le_total u1 u0 with hu | hu <;> rcases le_total 0 (u0 + u1) with hs | hs
    · have hy0 : y0 = u0 + (1 / 2 : ℝ) * (u0 - u1) - (1 / 4 : ℝ) * (u0 + u1) := by
        dsimp [y0, sqToTri0]; rw [max_eq_right (by linarith), max_eq_right hs]
      have hy1 : y1 = u1 - (1 / 4 : ℝ) * (u0 + u1) := by
        dsimp [y1, sqToTri1]; rw [max_eq_left (by linarith), max_eq_right hs]; ring
      have hdiff : y0 - y1 = (3 / 2 : ℝ) * (u0 - u1) := by rw [hy0, hy1]; ring
      have habs : |y0 - y1| = (3 / 2 : ℝ) * (u0 - u1) := by
        rw [hdiff]; exact abs_of_nonneg (by linarith)
      have hw : (y0 + y1) - (1 / 3 : ℝ) * |y0 - y1| = (1 / 2 : ℝ) * (u0 + u1) := by
        rw [habs, hy0, hy1]; ring
      have hmw : max 0 ((y0 + y1) - (1 / 3 : ℝ) * |y0 - y1|) = (1 / 2 : ℝ) * (u0 + u1) := by
        rw [hw]; exact max_eq_right (by linarith)
      dsimp only [triToSq0, triToSq1]
      rw [hmw, hw, hdiff]
      exact ⟨by ring, by ring⟩
    · have hy0 : y0 = u0 + (1 / 2 : ℝ) * (u0 - u1) := by
        dsimp [y0, sqToTri0]; rw [max_eq_right (by linarith), max_eq_left hs]; ring
      have hy1 : y1 = u1 := by
        dsimp [y1, sqToTri1]; rw [max_eq_left (by linarith), max_eq_left hs]; ring
      have hdiff : y0 - y1 = (3 / 2 : ℝ) * (u0 - u1) := by rw [hy0, hy1]; ring
      have habs : |y0 - y1| = (3 / 2 : ℝ) * (u0 - u1) := by
        rw [hdiff]; exact abs_of_nonneg (by linarith)
      have hw : (y0 + y1) - (1 / 3 : ℝ) * |y0 - y1| = u0 + u1 := by
        rw [habs, hy0, hy1]; ring
      have hmw : max 0 ((y0 + y1) - (1 / 3 : ℝ) * |y0 - y1|) = 0 := by
        rw [hw]; exact max_eq_left hs
      dsimp only [triToSq0, triToSq1]
      rw [hmw, hw, hdiff]
      exact ⟨by ring, by ring⟩
    · have hy0 : y0 = u0 - (1 / 4 : ℝ) * (u0 + u1) := by
        dsimp [y0, sqToTri0]; rw [max_eq_left (by linarith), max_eq_right hs]; ring
      have hy1 : y1 = u1 + (1 / 2 : ℝ) * (u1 - u0) - (1 / 4 : ℝ) * (u0 + u1) := by
        dsimp [y1, sqToTri1]; rw [max_eq_right (by linarith), max_eq_right hs]
      have hdiff : y0 - y1 = (3 / 2 : ℝ) * (u0 - u1) := by rw [hy0, hy1]; ring
      have habs : |y0 - y1| = (3 / 2 : ℝ) * (u1 - u0) := by
        rw [hdiff, show (3 / 2 : ℝ) * (u0 - u1) = -((3 / 2 : ℝ) * (u1 - u0)) by ring, abs_neg]
        exact abs_of_nonneg (by linarith)
      have hw : (y0 + y1) - (1 / 3 : ℝ) * |y0 - y1| = (1 / 2 : ℝ) * (u0 + u1) := by
        rw [habs, hy0, hy1]; ring
      have hmw : max 0 ((y0 + y1) - (1 / 3 : ℝ) * |y0 - y1|) = (1 / 2 : ℝ) * (u0 + u1) := by
        rw [hw]; exact max_eq_right (by linarith)
      dsimp only [triToSq0, triToSq1]
      rw [hmw, hw, hdiff]
      exact ⟨by ring, by ring⟩
    · have hy0 : y0 = u0 := by
        dsimp [y0, sqToTri0]; rw [max_eq_left (by linarith), max_eq_left hs]; ring
      have hy1 : y1 = u1 + (1 / 2 : ℝ) * (u1 - u0) := by
        dsimp [y1, sqToTri1]; rw [max_eq_right (by linarith), max_eq_left hs]; ring
      have hdiff : y0 - y1 = (3 / 2 : ℝ) * (u0 - u1) := by rw [hy0, hy1]; ring
      have habs : |y0 - y1| = (3 / 2 : ℝ) * (u1 - u0) := by
        rw [hdiff, show (3 / 2 : ℝ) * (u0 - u1) = -((3 / 2 : ℝ) * (u1 - u0)) by ring, abs_neg]
        exact abs_of_nonneg (by linarith)
      have hw : (y0 + y1) - (1 / 3 : ℝ) * |y0 - y1| = u0 + u1 := by
        rw [habs, hy0, hy1]; ring
      have hmw : max 0 ((y0 + y1) - (1 / 3 : ℝ) * |y0 - y1|) = 0 := by
        rw [hw]; exact max_eq_left hs
      dsimp only [triToSq0, triToSq1]
      rw [hmw, hw, hdiff]
      exact ⟨by ring, by ring⟩

  have hPyr1dProps : ∀ (u v t : ℝ), 0 ≤ t →
      (pyr1dInv (pyr1d u t) t = u ∧ |pyr1d u t| = min (2 * |u|) (|u| + t / 2)) ∧
      (pyr1d (pyr1dInv v t) t = v ∧ |pyr1dInv v t| = max (|v| / 2) (|v| - t / 2)) := by
    intro u v t ht
    refine ⟨?_, ?_⟩
    · rcases le_total u (-t / 2) with hu1 | hu1
      · have hp : pyr1d u t = u - t / 2 := by
          dsimp [pyr1d]; rw [min_eq_left (by linarith), max_eq_left (by linarith)]
        rw [hp]
        refine ⟨?_, ?_⟩
        · dsimp [pyr1dInv]
          rw [max_eq_left (by linarith), min_eq_left (by linarith)]; ring
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), min_eq_right (by linarith)]
          ring
      · rcases le_total u (t / 2) with hu2 | hu2
        · have hp : pyr1d u t = 2 * u := by
            dsimp [pyr1d]; rw [min_eq_left (by linarith), max_eq_right (by linarith)]
          rw [hp]
          refine ⟨?_, ?_⟩
          · dsimp [pyr1dInv]
            rw [max_eq_left (by linarith), min_eq_right (by linarith)]; ring
          · have habs2 : |2 * u| = 2 * |u| := by rw [abs_mul, abs_of_pos (by norm_num)]
            have habs_le : |u| ≤ t / 2 := abs_le.mpr ⟨by linarith, hu2⟩
            rw [habs2, min_eq_left (by linarith)]
        · have hp : pyr1d u t = u + t / 2 := by
            dsimp [pyr1d]; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
          rw [hp]
          refine ⟨?_, ?_⟩
          · dsimp [pyr1dInv]
            rw [max_eq_right (by linarith), min_eq_right (by linarith)]; ring
          · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), min_eq_right (by linarith)]
    · rcases le_total v (-t) with hv1 | hv1
      · have hpi : pyr1dInv v t = v + t / 2 := by
          dsimp [pyr1dInv]; rw [max_eq_left (by linarith), min_eq_left (by linarith)]
        rw [hpi]
        refine ⟨?_, ?_⟩
        · dsimp [pyr1d]
          rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), max_eq_right (by linarith)]
          ring
      · rcases le_total v t with hv2 | hv2
        · have hpi : pyr1dInv v t = v / 2 := by
            dsimp [pyr1dInv]; rw [max_eq_left (by linarith), min_eq_right (by linarith)]
          rw [hpi]
          refine ⟨?_, ?_⟩
          · dsimp [pyr1d]
            rw [min_eq_left (by linarith), max_eq_right (by linarith)]; ring
          · have habs2 : |v / 2| = |v| / 2 := by
              rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have habs_le : |v| ≤ t := abs_le.mpr ⟨hv1, hv2⟩
            rw [habs2, max_eq_left (by linarith)]
        · have hpi : pyr1dInv v t = v - t / 2 := by
            dsimp [pyr1dInv]; rw [max_eq_right (by linarith), min_eq_right (by linarith)]
          rw [hpi]
          refine ⟨?_, ?_⟩
          · dsimp [pyr1d]
            rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
          · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), max_eq_right (by linarith)]

  have hPyrFwdProps : ∀ y : R3, 0 ≤ y 2 →
      0 ≤ (pyrFwd y) 2 ∧
      ((pyrFwd y) 2 = 0 ↔ y 2 = 0) ∧
      pyrInv (pyrFwd y) = y ∧
      supNorm3 (pyrFwd y) = rhoTri (y 0) (y 1) + y 2 := by
    intro y hy2
    let u0 := triToSq0 (y 0) (y 1)
    let u1 := triToSq1 (y 0) (y 1)
    let mp := max (|u0|) (|u1|)
    have hmp_nn : 0 ≤ mp := le_trans (abs_nonneg u0) (le_max_left _ _)
    obtain ⟨hsq0, hsq1, hmp_eq⟩ := hTriSqLeftAndGauge (y 0) (y 1)
    have ht_raw_nn : 0 ≤ min (2 * y 2) (mp + y 2) := le_min (by linarith) (by linarith)
    let t := min (2 * y 2) (mp + y 2)
    have hpf2 : (pyrFwd y) 2 = t := by
      change max 0 (min (2 * y 2) (mp + y 2)) = t
      exact max_eq_right ht_raw_nn
    have hpf0 : (pyrFwd y) 0 = pyr1d u0 t := by
      change pyr1d u0 (max 0 (min (2 * y 2) (mp + y 2))) = pyr1d u0 t
      rw [max_eq_right ht_raw_nn]
    have hpf1 : (pyrFwd y) 1 = pyr1d u1 t := by
      change pyr1d u1 (max 0 (min (2 * y 2) (mp + y 2))) = pyr1d u1 t
      rw [max_eq_right ht_raw_nn]
    obtain ⟨⟨hinv0, habs0⟩, _⟩ := hPyr1dProps u0 0 t ht_raw_nn
    obtain ⟨⟨hinv1, habs1⟩, _⟩ := hPyr1dProps u1 0 t ht_raw_nn
    have hm_eq : max (|(pyrFwd y) 0|) (|(pyrFwd y) 1|) = min (2 * mp) (mp + t / 2) := by
      rw [hpf0, hpf1, habs0, habs1]
      rcases le_total (|u0|) (|u1|) with hle | hle
      · have hmp1 : mp = |u1| := max_eq_right hle
        rw [hmp1, max_eq_right (min_le_min (by linarith) (by linarith))]
      · have hmp0 : mp = |u0| := max_eq_left hle
        rw [hmp0, max_eq_left (min_le_min (by linarith) (by linarith))]
    have hz_and_gauge : max (t / 2) (t - min (2 * mp) (mp + t / 2) / 2) = y 2 ∧
        max (min (2 * mp) (mp + t / 2)) t = mp + y 2 := by
      rcases le_total (y 2) mp with hz | hz
      · have ht_eq : t = 2 * y 2 := min_eq_left (by linarith)
        rw [ht_eq, show 2 * y 2 / 2 = y 2 by ring]
        have hmin_eq : min (2 * mp) (mp + y 2) = mp + y 2 := min_eq_right (by linarith)
        rw [hmin_eq]
        exact ⟨max_eq_left (by linarith), max_eq_left (by linarith)⟩
      · have ht_eq : t = mp + y 2 := min_eq_right (by linarith)
        rw [ht_eq]
        have hmin_eq : min (2 * mp) (mp + (mp + y 2) / 2) = 2 * mp := min_eq_left (by linarith)
        rw [hmin_eq]
        exact ⟨by rw [max_eq_right (by linarith)]; ring, max_eq_right (by linarith)⟩
    refine ⟨by rw [hpf2]; exact ht_raw_nn, ?_, ?_, ?_⟩
    · rw [hpf2]
      constructor
      · intro ht0
        rcases min_choice (2 * y 2) (mp + y 2) with hc | hc <;> linarith
      · intro hy0
        dsimp [t]; rw [hy0]; simp [min_eq_left hmp_nn]
    · ext i
      fin_cases i
      · change sqToTri0 (pyr1dInv ((pyrFwd y) 0) (max 0 ((pyrFwd y) 2)))
          (pyr1dInv ((pyrFwd y) 1) (max 0 ((pyrFwd y) 2))) = y 0
        rw [hpf2, max_eq_right ht_raw_nn, hpf0, hpf1, hinv0, hinv1, hsq0]
      · change sqToTri1 (pyr1dInv ((pyrFwd y) 0) (max 0 ((pyrFwd y) 2)))
          (pyr1dInv ((pyrFwd y) 1) (max 0 ((pyrFwd y) 2))) = y 1
        rw [hpf2, max_eq_right ht_raw_nn, hpf0, hpf1, hinv0, hinv1, hsq1]
      · change max (max 0 ((pyrFwd y) 2) / 2)
          (max 0 ((pyrFwd y) 2) - max (|(pyrFwd y) 0|) (|(pyrFwd y) 1|) / 2) = y 2
        rw [hpf2, max_eq_right ht_raw_nn, hm_eq, hz_and_gauge.1]
    · have hSupAssoc : supNorm3 (pyrFwd y) =
          max (max (|(pyrFwd y) 0|) (|(pyrFwd y) 1|)) (|(pyrFwd y) 2|) := by
        dsimp [supNorm3]; rw [max_assoc]
      rw [hSupAssoc, hm_eq, hpf2, abs_of_nonneg ht_raw_nn, hz_and_gauge.2, ← hmp_eq]

  have hPyrRight : ∀ x : R3, 0 ≤ x 2 → 0 ≤ (pyrInv x) 2 ∧ pyrFwd (pyrInv x) = x := by
    intro x hx2
    let t := x 2
    let m := max (|x 0|) (|x 1|)
    let u0 := pyr1dInv (x 0) t
    let u1 := pyr1dInv (x 1) t
    let u2 := max (t / 2) (t - m / 2)
    have hu2_nn : 0 ≤ u2 := le_trans (by linarith) (le_max_left (t / 2) (t - m / 2))
    have hpi2 : (pyrInv x) 2 = u2 := by
      change max (max 0 (x 2) / 2) (max 0 (x 2) - m / 2) = u2
      rw [max_eq_right hx2]
    have hpi0 : (pyrInv x) 0 = sqToTri0 u0 u1 := by
      change sqToTri0 (pyr1dInv (x 0) (max 0 (x 2))) (pyr1dInv (x 1) (max 0 (x 2))) = sqToTri0 u0 u1
      rw [max_eq_right hx2]
    have hpi1 : (pyrInv x) 1 = sqToTri1 u0 u1 := by
      change sqToTri1 (pyr1dInv (x 0) (max 0 (x 2))) (pyr1dInv (x 1) (max 0 (x 2))) = sqToTri1 u0 u1
      rw [max_eq_right hx2]
    obtain ⟨hsq0, hsq1⟩ := hTriSqRight u0 u1
    obtain ⟨_, ⟨hfwd0, habs0⟩⟩ := hPyr1dProps 0 (x 0) t hx2
    obtain ⟨_, ⟨hfwd1, habs1⟩⟩ := hPyr1dProps 0 (x 1) t hx2
    have hmp_eq : max (|u0|) (|u1|) = max (m / 2) (m - t / 2) := by
      dsimp [u0, u1]
      rw [habs0, habs1]
      rcases le_total (|x 0|) (|x 1|) with hle | hle
      · have hm1 : m = |x 1| := max_eq_right hle
        rw [hm1, max_eq_right (max_le_max (by linarith) (by linarith))]
      · have hm0 : m = |x 0| := max_eq_left hle
        rw [hm0, max_eq_left (max_le_max (by linarith) (by linarith))]
    have ht_rec : min (2 * u2) (max (|u0|) (|u1|) + u2) = t := by
      rw [hmp_eq]
      dsimp [u2]
      rcases le_total m t with hmt | hmt
      · rw [max_eq_left (by linarith : m - t / 2 ≤ m / 2),
            max_eq_right (by linarith : t / 2 ≤ t - m / 2)]
        have hm_nn : 0 ≤ m := le_trans (abs_nonneg (x 0)) (le_max_left _ _)
        rw [min_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith : m / 2 ≤ m - t / 2),
            max_eq_left (by linarith : t - m / 2 ≤ t / 2)]
        rw [min_eq_left (by linarith)]; ring
    refine ⟨by rw [hpi2]; exact hu2_nn, ?_⟩
    ext i
    have ht_fwd : max 0 (min (2 * (pyrInv x) 2)
        (max (|triToSq0 ((pyrInv x) 0) ((pyrInv x) 1)|)
             (|triToSq1 ((pyrInv x) 0) ((pyrInv x) 1)|) + (pyrInv x) 2)) = t := by
      rw [hpi0, hpi1, hpi2, hsq0, hsq1, ht_rec, max_eq_right hx2]
    fin_cases i
    · change pyr1d (triToSq0 ((pyrInv x) 0) ((pyrInv x) 1)) _ = x 0
      rw [ht_fwd, hpi0, hpi1, hsq0]; exact hfwd0
    · change pyr1d (triToSq1 ((pyrInv x) 0) ((pyrInv x) 1)) _ = x 1
      rw [ht_fwd, hpi0, hpi1, hsq1]; exact hfwd1
    · exact ht_fwd

  have hPyrZero : pyrFwd 0 = 0 := by
    ext i
    fin_cases i <;> simp [pyrFwd, pyr1d, triToSq0, triToSq1, BraidClosure.mkR3]

  
  
  
  let cubeCell1 : PolyCell3 :=
    [(BraidClosure.mkR3 1 0 0, 1), (BraidClosure.mkR3 (-1) 0 0, 1),
     (BraidClosure.mkR3 0 1 0, 1), (BraidClosure.mkR3 0 (-1) 0, 1),
     (BraidClosure.mkR3 0 0 1, 1), (BraidClosure.mkR3 0 0 (-1), 1)]
  have hCubeCellEq : closedCube3 1 = polyCellSet cubeCell1 := by
    ext x
    simp only [closedCube3, polyCellSet, cubeCell1, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Set.mem_setOf_eq, hInnerMk]
    constructor
    · intro hx
      rcases abs_le.mp (hx 0) with ⟨h0a, h0b⟩
      rcases abs_le.mp (hx 1) with ⟨h1a, h1b⟩
      rcases abs_le.mp (hx 2) with ⟨h2a, h2b⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h0b, h0a, h1b, h1a, h2b, h2a⟩ i
      fin_cases i <;> dsimp <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hContSup : Continuous supNorm3 :=
    (hContCoord 0).abs.max ((hContCoord 1).abs.max (hContCoord 2).abs)
  have hIntCubeNe : (interior (closedCube3 1)).Nonempty := by
    let U_c : Set R3 := {x : R3 | supNorm3 x < 1}
    have hSub_c : U_c ⊆ closedCube3 1 := fun x hx => (hClosedCubeIff x).mpr (le_of_lt hx)
    refine ⟨0, interior_maximal hSub_c (isOpen_lt hContSup continuous_const) ?_⟩
    change supNorm3 0 < 1; simp [supNorm3]
  let halfCubeCell1 : PolyCell3 := (BraidClosure.mkR3 0 0 (-1), 0) :: cubeCell1
  have hHalfCubeEq : {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} = polyCellSet halfCubeCell1 := by
    have hCons : polyCellSet halfCubeCell1 =
        {z : R3 | inner ℝ (BraidClosure.mkR3 0 0 (-1)) z ≤ 0} ∩ polyCellSet cubeCell1 := by
      ext z; simp [halfCubeCell1, polyCellSet]
    rw [hCons, ← hCubeCellEq]
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, hInnerMk]
    exact ⟨fun ⟨hc, h2⟩ => ⟨by linarith, hc⟩, fun ⟨h2, hc⟩ => ⟨hc, by linarith⟩⟩
  have hIntHalfCubeNe : (interior {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}).Nonempty := by
    let U_hc : Set R3 := {x : R3 | supNorm3 x < 1 ∧ 0 < x 2}
    have hSub_hc : U_hc ⊆ {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} :=
      fun x ⟨hs, h2⟩ => ⟨(hClosedCubeIff x).mpr (le_of_lt hs), le_of_lt h2⟩
    refine ⟨BraidClosure.mkR3 0 0 (1 / 2),
      interior_maximal hSub_hc
        ((isOpen_lt hContSup continuous_const).inter (isOpen_lt continuous_const (hContCoord 2))) ?_⟩
    change supNorm3 (BraidClosure.mkR3 0 0 (1 / 2)) < 1 ∧
      0 < (BraidClosure.mkR3 0 0 (1 / 2)) 2
    simp [supNorm3, BraidClosure.mkR3]; norm_num

  have hPartKtet := hSingleCellPart _ _ rfl hIntKtetNe
  have hPartCube := hSingleCellPart _ _ hCubeCellEq hIntCubeNe
  have hPartPstd := hSingleCellPart _ _ rfl hIntPstdNe
  have hPartHalfCube := hSingleCellPart _ _ hHalfCubeEq hIntHalfCubeNe

  have hPA_keplerShift : ∀ {X : Set R3} {cells₀ : List PolyCell3},
      IsPolyCellPartition X cells₀ → ∀ c : ℝ,
      IsPiecewiseAffineMapOn X (fun x =>
        x + c • (
          keplerDelta 0 x • keplerCorner 0 +
          keplerDelta 1 x • keplerCorner 1 +
          keplerDelta 2 x • keplerCorner 2 +
          keplerDelta 3 x • keplerCorner 3)) := by
    intro X cells₀ hPX c
    have hF : ∀ k : Fin 4, IsPAScalarOn X (keplerForm k) := fun k =>
      pa_add (pa_add (pa_smul (pa_coord hPX 0) (keplerCorner k 0))
                     (pa_smul (pa_coord hPX 1) (keplerCorner k 1)))
             (pa_smul (pa_coord hPX 2) (keplerCorner k 2))
    have hOM : ∀ k : Fin 4, IsPAScalarOn X (keplerOtherMax k) := by
      intro k
      rcases hFin4 k with rfl | rfl | rfl | rfl
      · exact pa_congr (pa_max (hF 1) (pa_max (hF 2) (hF 3))) (fun x => by simp [keplerOtherMax])
      · exact pa_congr (pa_max (hF 0) (pa_max (hF 2) (hF 3))) (fun x => by simp [keplerOtherMax])
      · exact pa_congr (pa_max (hF 0) (pa_max (hF 1) (hF 3))) (fun x => by simp [keplerOtherMax])
      · exact pa_congr (pa_max (hF 0) (pa_max (hF 1) (hF 2))) (fun x => by simp [keplerOtherMax])
    have hDel : ∀ k : Fin 4, IsPAScalarOn X (keplerDelta k) := fun k =>
      pa_max (pa_const hPX 0) (pa_sub (hF k) (hOM k))
    have hCoordShift : ∀ i : Fin 3, IsPAScalarOn X (fun x =>
        (x + c • (
          keplerDelta 0 x • keplerCorner 0 +
          keplerDelta 1 x • keplerCorner 1 +
          keplerDelta 2 x • keplerCorner 2 +
          keplerDelta 3 x • keplerCorner 3)) i) := by
      intro i
      refine pa_congr
        (pa_add (pa_coord hPX i)
          (pa_smul
            (pa_add
              (pa_add (pa_smul (hDel 0) (keplerCorner 0 i))
                      (pa_smul (hDel 1) (keplerCorner 1 i)))
              (pa_add (pa_smul (hDel 2) (keplerCorner 2 i))
                      (pa_smul (hDel 3) (keplerCorner 3 i)))) c))
        (fun x => by simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    exact hPA_of_coords _ (hCoordShift 0) (hCoordShift 1) (hCoordShift 2)

  have hPA_keplerFwd : IsPiecewiseAffineMapOn (polyCellSet (tetCell pssModelTet3)) keplerFwd :=
    hPA_keplerShift hPartKtet (1 / 2)
  have hPA_keplerInv : IsPiecewiseAffineMapOn (closedCube3 1) keplerInv := by
    have hEqInv : keplerInv = fun y =>
        y + (-(1 / 6 : ℝ)) • (
          keplerDelta 0 y • keplerCorner 0 +
          keplerDelta 1 y • keplerCorner 1 +
          keplerDelta 2 y • keplerCorner 2 +
          keplerDelta 3 y • keplerCorner 3) := by
      funext y; dsimp [keplerInv]; rw [sub_eq_add_neg, ← neg_smul]
    rw [hEqInv]
    exact hPA_keplerShift hPartCube (-(1 / 6))

  have hPA_pyrFwd : IsPiecewiseAffineMapOn (polyCellSet (tetCell pssModelPyr3)) pyrFwd := by
    have hp_d := pa_smul (pa_sub (pa_coord hPartPstd 0) (pa_coord hPartPstd 1)) (2 / 3)
    have hp_w := pa_sub (pa_add (pa_coord hPartPstd 0) (pa_coord hPartPstd 1))
      (pa_smul (pa_abs (pa_sub (pa_coord hPartPstd 0) (pa_coord hPartPstd 1))) (1 / 3))
    have hp_s := pa_add hp_w (pa_max (pa_const hPartPstd 0) hp_w)
    have hp_u0 : IsPAScalarOn _ (fun y => triToSq0 (y 0) (y 1)) :=
      pa_smul (pa_add hp_s hp_d) (1 / 2)
    have hp_u1 : IsPAScalarOn _ (fun y => triToSq1 (y 0) (y 1)) :=
      pa_smul (pa_sub hp_s hp_d) (1 / 2)
    have hp_mp := pa_max (pa_abs hp_u0) (pa_abs hp_u1)
    have hp_t := pa_max (pa_const hPartPstd 0)
      (pa_min (pa_smul (pa_coord hPartPstd 2) 2) (pa_add hp_mp (pa_coord hPartPstd 2)))
    have hp_1d : ∀ {uf tf : R3 → ℝ},
        IsPAScalarOn (polyCellSet (tetCell pssModelPyr3)) uf →
        IsPAScalarOn (polyCellSet (tetCell pssModelPyr3)) tf →
        IsPAScalarOn (polyCellSet (tetCell pssModelPyr3)) (fun y => pyr1d (uf y) (tf y)) := by
      intro uf tf hu ht
      refine pa_congr
        (pa_max (pa_sub hu (pa_smul ht (1 / 2)))
          (pa_min (pa_smul hu 2) (pa_add hu (pa_smul ht (1 / 2)))))
        (fun y => by dsimp [pyr1d]; rw [show tf y / 2 = (1 / 2 : ℝ) * tf y by ring])
    exact hPA_of_coords pyrFwd
      (pa_congr (hp_1d hp_u0 hp_t) (fun y => rfl))
      (pa_congr (hp_1d hp_u1 hp_t) (fun y => rfl))
      (pa_congr hp_t (fun y => rfl))

  have hPA_pyrInv : IsPiecewiseAffineMapOn {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} pyrInv := by
    have hi_t := pa_max (pa_const hPartHalfCube 0) (pa_coord hPartHalfCube 2)
    have hi_m := pa_max (pa_abs (pa_coord hPartHalfCube 0)) (pa_abs (pa_coord hPartHalfCube 1))
    have hi_1dInv : ∀ {vf tf : R3 → ℝ},
        IsPAScalarOn {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} vf →
        IsPAScalarOn {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} tf →
        IsPAScalarOn {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} (fun x => pyr1dInv (vf x) (tf x)) := by
      intro vf tf hv ht
      refine pa_congr
        (pa_min (pa_add hv (pa_smul ht (1 / 2)))
          (pa_max (pa_smul hv (1 / 2)) (pa_sub hv (pa_smul ht (1 / 2)))))
        (fun x => by
          dsimp [pyr1dInv]
          rw [show tf x / 2 = (1 / 2 : ℝ) * tf x by ring,
              show vf x / 2 = (1 / 2 : ℝ) * vf x by ring])
    have hi_u0 := hi_1dInv (pa_coord hPartHalfCube 0) hi_t
    have hi_u1 := hi_1dInv (pa_coord hPartHalfCube 1) hi_t
    have hi_u2 := pa_max (pa_smul hi_t (1 / 2)) (pa_sub hi_t (pa_smul hi_m (1 / 2)))
    have hi_sq0 := pa_sub
      (pa_add hi_u0 (pa_smul (pa_max (pa_const hPartHalfCube 0) (pa_sub hi_u0 hi_u1)) (1 / 2)))
      (pa_smul (pa_max (pa_const hPartHalfCube 0) (pa_add hi_u0 hi_u1)) (1 / 4))
    have hi_sq1 := pa_sub
      (pa_add hi_u1 (pa_smul (pa_max (pa_const hPartHalfCube 0) (pa_sub hi_u1 hi_u0)) (1 / 2)))
      (pa_smul (pa_max (pa_const hPartHalfCube 0) (pa_add hi_u0 hi_u1)) (1 / 4))
    exact hPA_of_coords pyrInv
      (pa_congr hi_sq0 (fun x => rfl))
      (pa_congr hi_sq1 (fun x => rfl))
      (pa_congr hi_u2 (fun x => by
        change max ((1 / 2 : ℝ) * max 0 (x 2)) (max 0 (x 2) - (1 / 2 : ℝ) * max (|x 0|) (|x 1|)) =
          max (max 0 (x 2) / 2) (max 0 (x 2) - max (|x 0|) (|x 1|) / 2)
        congr 1 <;> ring))

  refine ⟨⟨keplerFwd, keplerInv,
            ⟨hPA_keplerFwd, hPA_keplerInv, ?_, ?_, fun x _ => hKeplerLeft x, fun y _ => hKeplerRight y⟩,
            hKeplerZero, ?_⟩,
          ⟨pyrFwd, pyrInv,
            ⟨hPA_pyrFwd, hPA_pyrInv, ?_, ?_, ?_, ?_⟩,
            hPyrZero, ?_, ?_⟩,
          hRefiner⟩
  · intro x hx
    rw [hClosedCubeIff, hKeplerGauge]
    exact (hKtetIff x).mp hx
  · intro y hy
    rw [hKtetIff, ← hKeplerGauge, hKeplerRight]
    exact (hClosedCubeIff y).mp hy
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hCubeBdryIff, hKeplerGauge]
      exact (hBdryKtetIff x).mp hx
    · intro hy
      refine ⟨keplerInv y, ?_, hKeplerRight y⟩
      rw [hBdryKtetIff, ← hKeplerGauge, hKeplerRight]
      exact (hCubeBdryIff y).mp hy
  · intro y hy
    obtain ⟨hy2, hm⟩ := (hPstdIff y).mp hy
    obtain ⟨hpf2_nn, _, _, hgauge⟩ := hPyrFwdProps y hy2
    exact ⟨(hClosedCubeIff _).mpr (by linarith), hpf2_nn⟩
  · intro x ⟨hxc, hx2⟩
    obtain ⟨hpi2_nn, hright⟩ := hPyrRight x hx2
    obtain ⟨_, _, _, hgauge⟩ := hPyrFwdProps (pyrInv x) hpi2_nn
    rw [hright] at hgauge
    exact (hPstdIff _).mpr ⟨hpi2_nn, by linarith [(hClosedCubeIff x).mp hxc]⟩
  · intro y hy
    exact (hPyrFwdProps y ((hPstdIff y).mp hy).1).2.2.1
  · intro x ⟨_, hx2⟩
    exact (hPyrRight x hx2).2
  · ext x
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨y, ⟨hy, hy0⟩, rfl⟩
      obtain ⟨hy2, hm⟩ := (hPstdIff y).mp hy
      obtain ⟨_, hz_iff, _, hgauge⟩ := hPyrFwdProps y hy2
      exact ⟨(hClosedCubeIff _).mpr (by linarith), hz_iff.mpr hy0⟩
    · rintro ⟨hxc, hx0⟩
      have hx2_nn : 0 ≤ x 2 := by linarith
      obtain ⟨hpi2_nn, hright⟩ := hPyrRight x hx2_nn
      obtain ⟨_, hz_iff, _, hgauge⟩ := hPyrFwdProps (pyrInv x) hpi2_nn
      rw [hright] at hz_iff hgauge
      refine ⟨pyrInv x, ⟨(hPstdIff _).mpr ⟨hpi2_nn, by linarith [(hClosedCubeIff x).mp hxc]⟩,
        hz_iff.mp hx0⟩, hright⟩
  · ext x
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨y, hy_up, rfl⟩
      obtain ⟨hy, heq⟩ := (hPstdUpperIff y).mp hy_up
      obtain ⟨hy2, _⟩ := (hPstdIff y).mp hy
      obtain ⟨hpf2_nn, _, _, hgauge⟩ := hPyrFwdProps y hy2
      exact ⟨(hCubeBdryIff _).mpr (by linarith), hpf2_nn⟩
    · rintro ⟨hxb, hx2⟩
      have hsup1 : supNorm3 x = 1 := (hCubeBdryIff x).mp hxb
      obtain ⟨hpi2_nn, hright⟩ := hPyrRight x hx2
      obtain ⟨_, _, _, hgauge⟩ := hPyrFwdProps (pyrInv x) hpi2_nn
      rw [hright] at hgauge
      refine ⟨pyrInv x, (hPstdUpperIff _).mpr
        ⟨(hPstdIff _).mpr ⟨hpi2_nn, by linarith⟩, by linarith⟩, hright⟩


theorem shell_puncture_combinatorics_and_carrier_bij : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n),
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      t₀ ∈ W₁₁.tets →
      let M₀ := pssCombMan W₁₁ t₀
      let ι₀ := pssIncl W₁₁.n t₀
      M₀.tets ≠ [] ∧
      (M₀.tets.map zhTetFinset).Nodup ∧
      (∀ t ∈ M₀.tets, (zhTetFinset t).card = 4) ∧
      (∀ v : Fin M₀.n, ∃ t ∈ M₀.tets, v ∈ zhTetFinset t) ∧
      (∀ f : Finset (Fin M₀.n), f.card = 3 → (∃ t ∈ M₀.tets, f ⊆ zhTetFinset t) →
        (M₀.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∨
        (M₀.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2) ∧
      (∀ t₁ ∈ M₀.tets, ∀ t₂ ∈ M₀.tets, t₁ ≠ t₂ → ∀ a b c : Fin M₀.n,
        ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true)) ∧
      (∀ f : Finset (Fin M₀.n),
        M₀.isBdryFace f ↔
          ∃ j : Fin 4, f = ({pssVertIn W₁₁.n 0, pssVertIn W₁₁.n 1,
            pssVertIn W₁₁.n 2, pssVertIn W₁₁.n 3} : Finset (Fin M₀.n)).erase (pssVertIn W₁₁.n j)) ∧
      Set.InjOn ι₀ M₀.carrier ∧
      ι₀ '' M₀.carrier = W₁₁.carrier \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) ∧
      ι₀ '' M₀.bdryCarrier = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) :=
by
  intro W₁₁ t₀ hMan hBdryEmpty ht₀
  classical
  let M₀ : ZHCombMan3 :=
    { n := W₁₁.n + 8
      tets := (W₁₁.tets.filter (· != t₀)).map (mapTet4 (pssVertOld W₁₁.n)) ++ pssShell24 W₁₁.n t₀ }
  let ι₀ : (Fin (W₁₁.n + 8) → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ) := pssIncl W₁₁.n t₀
  change
    M₀.tets ≠ [] ∧
    (M₀.tets.map zhTetFinset).Nodup ∧
    (∀ t ∈ M₀.tets, (zhTetFinset t).card = 4) ∧
    (∀ v : Fin M₀.n, ∃ t ∈ M₀.tets, v ∈ zhTetFinset t) ∧
    (∀ f : Finset (Fin M₀.n), f.card = 3 → (∃ t ∈ M₀.tets, f ⊆ zhTetFinset t) →
      (M₀.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∨
      (M₀.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2) ∧
    (∀ t₁ ∈ M₀.tets, ∀ t₂ ∈ M₀.tets, t₁ ≠ t₂ → ∀ a b c : Fin M₀.n,
      ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true)) ∧
    (∀ f : Finset (Fin M₀.n),
      M₀.isBdryFace f ↔
        ∃ j : Fin 4, f = ({pssVertIn W₁₁.n 0, pssVertIn W₁₁.n 1,
          pssVertIn W₁₁.n 2, pssVertIn W₁₁.n 3} : Finset (Fin M₀.n)).erase (pssVertIn W₁₁.n j)) ∧
    Set.InjOn ι₀ M₀.carrier ∧
    ι₀ '' M₀.carrier = W₁₁.carrier \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) ∧
    ι₀ '' M₀.bdryCarrier = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4)

  
  
  
  have hInTet_iff : ∀ {m : ℕ} (τ : Fin m × Fin m × Fin m × Fin m) (x : Fin m),
      spcbInTet τ x = true ↔ x ∈ zhTetFinset τ := by
    intro m τ x
    simp only [spcbInTet, zhTetFinset, Bool.or_eq_true, beq_iff_eq,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (((rfl | rfl) | rfl) | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inl (Or.inr rfl))
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl

  have hM_len : spcbModelShell24.length = 24 := by decide

  have hM_card4 : ∀ τ ∈ spcbModelShell24, (zhTetFinset τ).card = 4 := by
    have hM_dist4_bool : spcbModelShell24.all spcbAllDistinct4 = true := by decide
    intro τ hτ
    have hd := List.all_eq_true.mp hM_dist4_bool τ hτ
    simp only [spcbAllDistinct4, Bool.and_eq_true, bne_iff_ne] at hd
    exact Finset.card_eq_four.mpr
      ⟨τ.1, τ.2.1, τ.2.2.1, τ.2.2.2, hd.1.1.1.1.1, hd.1.1.1.1.2, hd.1.1.1.2,
       hd.1.1.2, hd.1.2, hd.2, rfl⟩

  have hM_nodup : (spcbModelShell24.map zhTetFinset).Nodup := by
    have hM_nodup_raw : spcbModelShell24.Nodup := by decide
    have hM_no_same_bool : (spcbModelShell24.all fun τ₁ =>
        spcbModelShell24.all fun τ₂ => (τ₁ == τ₂) || !spcbSameTetSet12 τ₁ τ₂) = true := by decide
    rw [List.nodup_map_iff_inj_on hM_nodup_raw]
    intro τ₁ hτ₁ τ₂ hτ₂ hEq
    have hb := List.all_eq_true.mp (List.all_eq_true.mp hM_no_same_bool τ₁ hτ₁) τ₂ hτ₂
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hb
    rcases hb with hEqT | hFalse
    · exact hEqT
    · exfalso
      have h1 : ∀ x ∈ zhTetFinset τ₁, spcbInTet τ₂ x = true := fun x hx =>
        (hInTet_iff τ₂ x).mpr (hEq ▸ hx)
      have h2 : ∀ x ∈ zhTetFinset τ₂, spcbInTet τ₁ x = true := fun x hx =>
        (hInTet_iff τ₁ x).mpr (hEq.symm ▸ hx)
      have hSame : spcbSameTetSet12 τ₁ τ₂ = true := by
        simp only [spcbSameTetSet12, Bool.and_eq_true]
        exact ⟨⟨⟨⟨⟨⟨⟨h1 _ (by simp [zhTetFinset]), h1 _ (by simp [zhTetFinset])⟩,
          h1 _ (by simp [zhTetFinset])⟩, h1 _ (by simp [zhTetFinset])⟩,
          h2 _ (by simp [zhTetFinset])⟩, h2 _ (by simp [zhTetFinset])⟩,
          h2 _ (by simp [zhTetFinset])⟩, h2 _ (by simp [zhTetFinset])⟩
      rw [hSame] at hFalse
      cases hFalse

  have hM_new : ∀ τ ∈ spcbModelShell24, ∃ u ∈ zhTetFinset τ, 4 ≤ u.val := by
    have hM_new_bool : (spcbModelShell24.all fun τ =>
        decide (4 ≤ τ.1.val ∨ 4 ≤ τ.2.1.val ∨ 4 ≤ τ.2.2.1.val ∨ 4 ≤ τ.2.2.2.val)) = true := by
      decide
    intro τ hτ
    have hb := List.all_eq_true.mp hM_new_bool τ hτ
    simp only [decide_eq_true_eq] at hb
    rcases hb with h1 | h2 | h3 | h4
    · exact ⟨τ.1, by simp [zhTetFinset], h1⟩
    · exact ⟨τ.2.1, by simp [zhTetFinset], h2⟩
    · exact ⟨τ.2.2.1, by simp [zhTetFinset], h3⟩
    · exact ⟨τ.2.2.2, by simp [zhTetFinset], h4⟩

  have hM_cov : ∀ u : Fin 12, ∃ τ ∈ spcbModelShell24, u ∈ zhTetFinset τ := by
    have hM_cov_bool : ((List.finRange 12).all fun u =>
        spcbModelShell24.any fun τ => spcbInTet τ u) = true := by decide
    intro u
    have hb := List.all_eq_true.mp hM_cov_bool u (List.mem_finRange u)
    simp only [List.any_eq_true, hInTet_iff] at hb
    exact hb

  have hInnerMemIff : ∀ (j : Fin 4) (v : Fin 12),
      v ∈ spcbInnerFace12 j ↔ 8 ≤ v.val ∧ v ≠ spcbVertI j := by
    intro j v
    fin_cases j <;> fin_cases v <;> decide

  have hShellFaceCount : ∀ g : Finset (Fin 12), g.card = 3 →
      let cnt := (spcbModelShell24.filter (fun τ => decide (g ⊆ zhTetFinset τ))).length
      ((∀ u ∈ g, u.val < 4) → cnt = 1) ∧
      ((¬ ∀ u ∈ g, u.val < 4) →
        (cnt = 1 → ∃ j : Fin 4, g = spcbInnerFace12 j) ∧
        (cnt ≠ 1 → cnt = 0 ∨ cnt = 2)) := by
    have hM_face_bool : ((List.finRange 12).all fun a =>
        (List.finRange 12).all fun b =>
          (List.finRange 12).all fun c =>
            !(a != b && a != c && b != c) ||
            (let cnt := (spcbModelShell24.filter fun τ =>
               spcbInTet τ a && spcbInTet τ b && spcbInTet τ c).length
             if decide (a.val < 4 ∧ b.val < 4 ∧ c.val < 4) then cnt == 1
             else if decide (8 ≤ a.val ∧ 8 ≤ b.val ∧ 8 ≤ c.val) then cnt == 1
             else cnt == 0 || cnt == 2)) = true := by decide
    have hM_inner_erase_bool : ((List.finRange 12).all fun a =>
        (List.finRange 12).all fun b =>
          (List.finRange 12).all fun c =>
            !(a != b && a != c && b != c && decide (8 ≤ a.val ∧ 8 ≤ b.val ∧ 8 ≤ c.val)) ||
            ((List.finRange 4).any fun j =>
              (List.finRange 12).all fun v =>
                ((v == a) || (v == b) || (v == c)) ==
                (decide (8 ≤ v.val) && (v != spcbVertI j)))) = true := by decide
    intro g hg3
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hg3
    have hFiltEq : spcbModelShell24.filter (fun τ => decide (({a, b, c} : Finset (Fin 12)) ⊆ zhTetFinset τ)) =
        spcbModelShell24.filter (fun τ => spcbInTet τ a && spcbInTet τ b && spcbInTet τ c) := by
      apply List.filter_congr
      intro τ _
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Bool.and_eq_true, hInTet_iff,
        Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
    dsimp only
    rw [hFiltEq]
    have hfb := List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp hM_face_bool a (List.mem_finRange a))
        b (List.mem_finRange b)) c (List.mem_finRange c)
    have hdist : (a != b && a != c && b != c) = true := by simp [hab, hac, hbc]
    simp only [hdist, Bool.not_true, Bool.false_or] at hfb
    refine ⟨?_, ?_⟩
    · intro hall4
      have hdec4 : decide (a.val < 4 ∧ b.val < 4 ∧ c.val < 4) = true :=
        decide_eq_true ⟨hall4 a (by simp), hall4 b (by simp), hall4 c (by simp)⟩
      simp only [hdec4, ↓reduceIte, beq_iff_eq] at hfb
      exact hfb
    · intro hnall4
      have hndec4 : decide (a.val < 4 ∧ b.val < 4 ∧ c.val < 4) = false := by
        apply decide_eq_false
        rintro ⟨ha4, hb4, hc4⟩
        apply hnall4
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      simp only [hndec4, Bool.false_eq_true, ↓reduceIte] at hfb
      by_cases h8 : 8 ≤ a.val ∧ 8 ≤ b.val ∧ 8 ≤ c.val
      · have hdec8 : decide (8 ≤ a.val ∧ 8 ≤ b.val ∧ 8 ≤ c.val) = true := decide_eq_true h8
        simp only [hdec8, ↓reduceIte, beq_iff_eq] at hfb
        refine ⟨fun _ => ?_, fun hne => absurd hfb hne⟩
        have heb := List.all_eq_true.mp
          (List.all_eq_true.mp (List.all_eq_true.mp hM_inner_erase_bool a (List.mem_finRange a))
            b (List.mem_finRange b)) c (List.mem_finRange c)
        simp only [hdist, hdec8, Bool.and_self, Bool.not_true, Bool.false_or,
          List.any_eq_true, List.mem_finRange, true_and] at heb
        obtain ⟨j, hj⟩ := heb
        refine ⟨j, ?_⟩
        ext v
        have hv_eq := List.all_eq_true.mp hj v (List.mem_finRange v)
        have hv_iff : ((v = a ∨ v = b) ∨ v = c) ↔ (8 ≤ v.val ∧ v ≠ spcbVertI j) := by
          have := Bool.eq_iff_iff.mp (beq_iff_eq.mp hv_eq)
          simpa only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
            decide_eq_true_eq] using this
        rw [hInnerMemIff, ← hv_iff]
        simp only [Finset.mem_insert, Finset.mem_singleton, or_assoc]
      · have hndec8 : decide (8 ≤ a.val ∧ 8 ≤ b.val ∧ 8 ≤ c.val) = false := decide_eq_false h8
        simp only [hndec8, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hfb
        exact ⟨fun h1 => by rcases hfb with h0 | h2 <;> omega, fun _ => hfb⟩

  have hInnerCardAndMult : ∀ j : Fin 4,
      (spcbInnerFace12 j).card = 3 ∧
      (spcbModelShell24.filter (fun τ => decide (spcbInnerFace12 j ⊆ zhTetFinset τ))).length = 1 ∧
      ∃ u ∈ spcbInnerFace12 j, 8 ≤ u.val := by
    intro j
    have hInner3 : ∃ a b c : Fin 12,
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ 8 ≤ a.val ∧ 8 ≤ b.val ∧ 8 ≤ c.val ∧
        spcbInnerFace12 j = {a, b, c} := by
      fin_cases j
      · exact ⟨9, 10, 11, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨8, 10, 11, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨8, 9, 11, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨8, 9, 10, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    obtain ⟨a, b, c, hab, hac, hbc, ha8, hb8, hc8, hj_eq⟩ := hInner3
    have hcard : (spcbInnerFace12 j).card = 3 :=
      Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, hj_eq⟩
    have hn4 : ¬ ∀ u ∈ spcbInnerFace12 j, u.val < 4 := by
      intro hall
      have ha_mem : a ∈ spcbInnerFace12 j := by rw [hj_eq]; simp
      have := hall a ha_mem; omega
    have hne02 : (spcbModelShell24.filter (fun τ => decide (spcbInnerFace12 j ⊆ zhTetFinset τ))).length = 1 := by
      fin_cases j <;> decide
    exact ⟨hcard, hne02, a, by rw [hj_eq]; simp, ha8⟩

  have hM_ori : ∀ τ₁ ∈ spcbModelShell24, ∀ τ₂ ∈ spcbModelShell24, τ₁ ≠ τ₂ →
      ∀ a b c : Fin 12,
        ¬ (zhTetHasOrientedFace τ₁ a b c = true ∧ zhTetHasOrientedFace τ₂ a b c = true) := by
    have hCycleRot : ∀ (u v w x y z : Fin 12),
        zhEvenCycle3 u v w y z x = zhEvenCycle3 u v w x y z ∧
        zhEvenCycle3 u v w z x y = zhEvenCycle3 u v w x y z := by
      intro u v w x y z
      refine ⟨Bool.eq_iff_iff.mpr ?_, Bool.eq_iff_iff.mpr ?_⟩
      · simp only [zhEvenCycle3, decide_eq_true_eq]
        exact ⟨fun h => by rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp,
               fun h => by rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp⟩
      · simp only [zhEvenCycle3, decide_eq_true_eq]
        exact ⟨fun h => by rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp,
               fun h => by rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp⟩
    have hM_ori_4_bool : (spcbModelShell24.all fun τ₁ =>
        spcbModelShell24.all fun τ₂ =>
          (τ₁ == τ₂) ||
          !(zhTetHasOrientedFace τ₂ τ₁.2.1 τ₁.2.2.1 τ₁.2.2.2 ||
            zhTetHasOrientedFace τ₂ τ₁.1 τ₁.2.2.2 τ₁.2.2.1 ||
            zhTetHasOrientedFace τ₂ τ₁.1 τ₁.2.1 τ₁.2.2.2 ||
            zhTetHasOrientedFace τ₂ τ₁.1 τ₁.2.2.1 τ₁.2.1)) = true := by decide
    intro τ₁ hτ₁ τ₂ hτ₂ hne a b c ⟨ho1, ho2⟩
    have hb := List.all_eq_true.mp (List.all_eq_true.mp hM_ori_4_bool τ₁ hτ₁) τ₂ hτ₂
    simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or, Bool.not_eq_true',
      Bool.or_eq_false_iff] at hb
    have hSubst : ∀ x y z : Fin 12, zhEvenCycle3 x y z a b c = true →
        zhTetHasOrientedFace τ₂ a b c = zhTetHasOrientedFace τ₂ x y z := by
      intro x y z hc
      simp only [zhEvenCycle3, decide_eq_true_eq] at hc
      rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rfl
      · unfold zhTetHasOrientedFace
        rw [(hCycleRot τ₂.2.1 τ₂.2.2.1 τ₂.2.2.2 c a b).1,
            (hCycleRot τ₂.1 τ₂.2.2.2 τ₂.2.2.1 c a b).1,
            (hCycleRot τ₂.1 τ₂.2.1 τ₂.2.2.2 c a b).1,
            (hCycleRot τ₂.1 τ₂.2.2.1 τ₂.2.1 c a b).1]
      · unfold zhTetHasOrientedFace
        rw [(hCycleRot τ₂.2.1 τ₂.2.2.1 τ₂.2.2.2 b c a).2,
            (hCycleRot τ₂.1 τ₂.2.2.2 τ₂.2.2.1 b c a).2,
            (hCycleRot τ₂.1 τ₂.2.1 τ₂.2.2.2 b c a).2,
            (hCycleRot τ₂.1 τ₂.2.2.1 τ₂.2.1 b c a).2]
    simp only [zhTetHasOrientedFace, Bool.or_eq_true] at ho1
    rcases ho1 with ((hc1 | hc2) | hc3) | hc4
    · rw [hSubst _ _ _ hc1, hb.1.1.1] at ho2; cases ho2
    · rw [hSubst _ _ _ hc2, hb.1.1.2] at ho2; cases ho2
    · rw [hSubst _ _ _ hc3, hb.1.2] at ho2; cases ho2
    · rw [hSubst _ _ _ hc4, hb.2] at ho2; cases ho2

  have hM_out_ori : ∀ (ia ib ic : Fin 4) (τ : Fin 12 × Fin 12 × Fin 12 × Fin 12),
      τ ∈ spcbModelShell24 →
      zhTetHasOrientedFace τ (spcbVertV ia) (spcbVertV ib) (spcbVertV ic) = true →
      zhTetHasOrientedFace (spcbVertV 0, spcbVertV 1, spcbVertV 2, spcbVertV 3)
        (spcbVertV ia) (spcbVertV ib) (spcbVertV ic) = true := by
    have hM_out_ori_bool : ((List.finRange 4).all fun i =>
        (List.finRange 4).all fun j =>
          (List.finRange 4).all fun k =>
            !(spcbModelShell24.any fun τ =>
               zhTetHasOrientedFace τ (spcbVertV i) (spcbVertV j) (spcbVertV k)) ||
            zhTetHasOrientedFace (spcbVertV 0, spcbVertV 1, spcbVertV 2, spcbVertV 3)
              (spcbVertV i) (spcbVertV j) (spcbVertV k)) = true := by decide
    intro ia ib ic τ hτ ho
    have hOut := List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp hM_out_ori_bool ia (List.mem_finRange ia))
        ib (List.mem_finRange ib)) ic (List.mem_finRange ic)
    have hAny : (spcbModelShell24.any fun τ' =>
        zhTetHasOrientedFace τ' (spcbVertV ia) (spcbVertV ib) (spcbVertV ic)) = true :=
      List.any_eq_true.mpr ⟨τ, hτ, ho⟩
    simp only [hAny, Bool.not_true, Bool.false_or] at hOut
    exact hOut

  have hM_stair : ∀ τ ∈ spcbModelShell24,
      (∃ m : Fin 4, spcbInTet τ (spcbVertV m) = false ∧
        spcbInTet τ (spcbVertM m) = false ∧ spcbInTet τ (spcbVertI m) = false) ∧
      (((∀ k : Fin 4, spcbInTet τ (spcbVertI k) = false) ∧
        ∃ p : Fin 4,
          (∀ k : Fin 4, k < p → spcbInTet τ (spcbVertM k) = false) ∧
          (∀ k : Fin 4, p < k → spcbInTet τ (spcbVertV k) = false)) ∨
       ((∀ k : Fin 4, spcbInTet τ (spcbVertV k) = false) ∧
        ∃ p : Fin 4,
          (∀ k : Fin 4, k < p → spcbInTet τ (spcbVertI k) = false) ∧
          (∀ k : Fin 4, p < k → spcbInTet τ (spcbVertM k) = false))) := by
    have hM_stair_bool : (spcbModelShell24.all fun τ =>
        ((List.finRange 4).any fun m =>
          !spcbInTet τ (spcbVertV m) && !spcbInTet τ (spcbVertM m) && !spcbInTet τ (spcbVertI m)) &&
        (((List.finRange 4).all fun k => !spcbInTet τ (spcbVertI k)) &&
           ((List.finRange 4).any fun p =>
             ((List.finRange 4).all fun k => !(decide (k < p)) || !spcbInTet τ (spcbVertM k)) &&
             ((List.finRange 4).all fun k => !(decide (p < k)) || !spcbInTet τ (spcbVertV k))) ||
         ((List.finRange 4).all fun k => !spcbInTet τ (spcbVertV k)) &&
           ((List.finRange 4).any fun p =>
             ((List.finRange 4).all fun k => !(decide (k < p)) || !spcbInTet τ (spcbVertI k)) &&
             ((List.finRange 4).all fun k => !(decide (p < k)) || !spcbInTet τ (spcbVertM k))))) = true := by
      decide
    intro τ hτ
    have hb := List.all_eq_true.mp hM_stair_bool τ hτ
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.any_eq_true, List.all_eq_true, List.mem_finRange, true_and, forall_const] at hb
    rcases hb with ⟨⟨m, ⟨hm1, hm2⟩, hm3⟩, ⟨hI, p, hpM, hpV⟩ | ⟨hV, p, hpI, hpM⟩⟩
    · exact ⟨⟨m, hm1, hm2, hm3⟩, Or.inl ⟨hI, p,
        fun k hk => (hpM k).resolve_left (by simp [hk]),
        fun k hk => (hpV k).resolve_left (by simp [hk])⟩⟩
    · exact ⟨⟨m, hm1, hm2, hm3⟩, Or.inr ⟨hV, p,
        fun k hk => (hpI k).resolve_left (by simp [hk]),
        fun k hk => (hpM k).resolve_left (by simp [hk])⟩⟩

  have hM_find_s1 : ∀ m p : Fin 4, p ≠ m →
      ∃ τ ∈ spcbModelShell24, ∀ v : Fin 12, spcbInTet τ v = false →
        v = spcbVertV m ∨ v = spcbVertM m ∨ v = spcbVertI m ∨
        (∃ k : Fin 4, v = spcbVertI k) ∨
        (∃ k : Fin 4, k < p ∧ v = spcbVertM k) ∨
        (∃ k : Fin 4, p < k ∧ v = spcbVertV k) := by
    have hM_find_s1_bool : ((List.finRange 4).all fun m =>
        (List.finRange 4).all fun p =>
          (p == m) ||
          (spcbModelShell24.any fun τ =>
            (List.finRange 12).all fun v =>
              spcbInTet τ v ||
              (v == spcbVertV m) || (v == spcbVertM m) || (v == spcbVertI m) ||
              ((List.finRange 4).any fun k => v == spcbVertI k) ||
              ((List.finRange 4).any fun k => decide (k < p) && (v == spcbVertM k)) ||
              ((List.finRange 4).any fun k => decide (p < k) && (v == spcbVertV k)))) = true := by
      decide
    intro m p hpm
    have hb := List.all_eq_true.mp
      (List.all_eq_true.mp hM_find_s1_bool m (List.mem_finRange m)) p (List.mem_finRange p)
    simp only [Bool.or_eq_true, beq_iff_eq, hpm, false_or, List.any_eq_true] at hb
    obtain ⟨τ, hτ, hτ_all⟩ := hb
    refine ⟨τ, hτ, fun v hv => ?_⟩
    have hv_b := List.all_eq_true.mp hτ_all v (List.mem_finRange v)
    simp only [hv, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
      List.mem_finRange, true_and, beq_iff_eq, decide_eq_true_eq] at hv_b
    rcases hv_b with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6)
    · cases h0
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))

  have hM_find_s2 : ∀ m p : Fin 4, p ≠ m →
      ∃ τ ∈ spcbModelShell24, ∀ v : Fin 12, spcbInTet τ v = false →
        v = spcbVertV m ∨ v = spcbVertM m ∨ v = spcbVertI m ∨
        (∃ k : Fin 4, v = spcbVertV k) ∨
        (∃ k : Fin 4, k < p ∧ v = spcbVertI k) ∨
        (∃ k : Fin 4, p < k ∧ v = spcbVertM k) := by
    have hM_find_s2_bool : ((List.finRange 4).all fun m =>
        (List.finRange 4).all fun p =>
          (p == m) ||
          (spcbModelShell24.any fun τ =>
            (List.finRange 12).all fun v =>
              spcbInTet τ v ||
              (v == spcbVertV m) || (v == spcbVertM m) || (v == spcbVertI m) ||
              ((List.finRange 4).any fun k => v == spcbVertV k) ||
              ((List.finRange 4).any fun k => decide (k < p) && (v == spcbVertI k)) ||
              ((List.finRange 4).any fun k => decide (p < k) && (v == spcbVertM k)))) = true := by
      decide
    intro m p hpm
    have hb := List.all_eq_true.mp
      (List.all_eq_true.mp hM_find_s2_bool m (List.mem_finRange m)) p (List.mem_finRange p)
    simp only [Bool.or_eq_true, beq_iff_eq, hpm, false_or, List.any_eq_true] at hb
    obtain ⟨τ, hτ, hτ_all⟩ := hb
    refine ⟨τ, hτ, fun v hv => ?_⟩
    have hv_b := List.all_eq_true.mp hτ_all v (List.mem_finRange v)
    simp only [hv, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
      List.mem_finRange, true_and, beq_iff_eq, decide_eq_true_eq] at hv_b
    rcases hv_b with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6)
    · cases h0
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))

  
  
  
  let v₀ : Fin W₁₁.n := t₀.1
  let v₁ : Fin W₁₁.n := t₀.2.1
  let v₂ : Fin W₁₁.n := t₀.2.2.1
  let v₃ : Fin W₁₁.n := t₀.2.2.2
  let v_vec : Fin 4 → Fin W₁₁.n := ![v₀, v₁, v₂, v₃]
  let old : Fin W₁₁.n → Fin (W₁₁.n + 8) := pssVertOld W₁₁.n
  let emb : Fin 12 → Fin (W₁₁.n + 8) := spcbEmb12 W₁₁.n t₀

  have hCard4_t0 : (zhTetFinset t₀).card = 4 := hMan.2.2.1 t₀ ht₀
  have hCard3Le : ∀ a b c : Fin W₁₁.n, ({a, b, c} : Finset (Fin W₁₁.n)).card ≤ 3 := by
    intro a b c
    calc ({a, b, c} : Finset (Fin W₁₁.n)).card
        ≤ ({b, c} : Finset (Fin W₁₁.n)).card + 1 := Finset.card_insert_le a {b, c}
      _ ≤ ({c} : Finset (Fin W₁₁.n)).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le b {c}) 1
      _ = 3 := by simp
  have hv01 : v₀ ≠ v₁ := fun h => by
    have hsub : zhTetFinset t₀ ⊆ {v₁, v₂, v₃} := by
      intro x hx; simp [zhTetFinset, v₀, v₁, v₂, v₃, h] at hx ⊢; exact hx
    linarith [Finset.card_le_card hsub, hCard3Le v₁ v₂ v₃]
  have hv02 : v₀ ≠ v₂ := fun h => by
    have hsub : zhTetFinset t₀ ⊆ {v₁, v₂, v₃} := by
      intro x hx; simp [zhTetFinset, v₀, v₁, v₂, v₃, h] at hx ⊢; exact hx
    linarith [Finset.card_le_card hsub, hCard3Le v₁ v₂ v₃]
  have hv03 : v₀ ≠ v₃ := fun h => by
    have hsub : zhTetFinset t₀ ⊆ {v₁, v₂, v₃} := by
      intro x hx; simp [zhTetFinset, v₀, v₁, v₂, v₃, h] at hx ⊢; exact hx
    linarith [Finset.card_le_card hsub, hCard3Le v₁ v₂ v₃]
  have hv12 : v₁ ≠ v₂ := fun h => by
    have hsub : zhTetFinset t₀ ⊆ {v₀, v₂, v₃} := by
      intro x hx; simp [zhTetFinset, v₀, v₁, v₂, v₃, h] at hx ⊢; exact hx
    linarith [Finset.card_le_card hsub, hCard3Le v₀ v₂ v₃]
  have hv13 : v₁ ≠ v₃ := fun h => by
    have hsub : zhTetFinset t₀ ⊆ {v₀, v₂, v₃} := by
      intro x hx; simp [zhTetFinset, v₀, v₁, v₂, v₃, h] at hx ⊢; exact hx
    linarith [Finset.card_le_card hsub, hCard3Le v₀ v₂ v₃]
  have hv23 : v₂ ≠ v₃ := fun h => by
    have hsub : zhTetFinset t₀ ⊆ {v₀, v₁, v₃} := by
      intro x hx; simp [zhTetFinset, v₀, v₁, v₂, v₃, h] at hx ⊢; exact hx
    linarith [Finset.card_le_card hsub, hCard3Le v₀ v₁ v₃]

  have hv_inj : Function.Injective v_vec := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [v_vec] at hij ⊢
    all_goals first | rfl | exact absurd hij hv01 | exact absurd hij hv02 | exact absurd hij hv03 |
      exact absurd hij hv01.symm | exact absurd hij hv12 | exact absurd hij hv13 |
      exact absurd hij hv02.symm | exact absurd hij hv12.symm | exact absurd hij hv23 |
      exact absurd hij hv03.symm | exact absurd hij hv13.symm | exact absurd hij hv23.symm

  have hOld_inj : Function.Injective old := by
    intro i j hij
    have hv : (old i).val = (old j).val := congrArg Fin.val hij
    exact Fin.ext hv

  have hEmbV : ∀ j : Fin 4, emb (spcbVertV j) = old (v_vec j) := by
    intro j; fin_cases j <;> rfl
  have hEmbM : ∀ j : Fin 4, emb (spcbVertM j) = pssVertMid W₁₁.n j := by
    intro j; fin_cases j <;> ext <;> simp [emb, spcbEmb12, spcbVertM, pssVertMid]
  have hEmbI : ∀ j : Fin 4, emb (spcbVertI j) = pssVertIn W₁₁.n j := by
    intro j; fin_cases j <;> ext <;> simp [emb, spcbEmb12, spcbVertI, pssVertIn]

  have hEmbBand : ∀ u : Fin 12,
      ((h4 : u.val < 4) → (emb u).val < W₁₁.n ∧ emb u = old (v_vec ⟨u.val, h4⟩)) ∧
      (4 ≤ u.val → u.val < 8 → (emb u).val = W₁₁.n + (u.val - 4)) ∧
      (8 ≤ u.val → (emb u).val = W₁₁.n + 4 + (u.val - 8)) := by
    intro u
    refine ⟨?_, ?_, ?_⟩
    · intro h4
      have heq : emb u = old (v_vec ⟨u.val, h4⟩) := by
        rcases u with ⟨uv, huv⟩
        dsimp at h4
        interval_cases uv <;> rfl
      exact ⟨by rw [heq]; exact (v_vec ⟨u.val, h4⟩).isLt, heq⟩
    · intro h4 h8
      have hn4 : ¬ u.val < 4 := by omega
      change (spcbEmb12 W₁₁.n t₀ u).val = _
      simp [spcbEmb12, hn4, h8, pssVertMid]
    · intro h8
      have hn4 : ¬ u.val < 4 := by omega
      have hn8 : ¬ u.val < 8 := by omega
      change (spcbEmb12 W₁₁.n t₀ u).val = _
      simp [spcbEmb12, hn4, hn8, pssVertIn]

  have hEmb_inj : Function.Injective emb := by
    intro u₁ u₂ hEq
    have hval := congrArg Fin.val hEq
    obtain ⟨b1a, b1b, b1c⟩ := hEmbBand u₁
    obtain ⟨b2a, b2b, b2c⟩ := hEmbBand u₂
    by_cases h14 : u₁.val < 4
    · have hv1_lt := (b1a h14).1
      by_cases h24 : u₂.val < 4
      · rw [(b1a h14).2, (b2a h24).2] at hEq
        have hij : (⟨u₁.val, h14⟩ : Fin 4) = ⟨u₂.val, h24⟩ := hv_inj (hOld_inj hEq)
        exact Fin.ext (congrArg (@Fin.val 4) hij)
      · by_cases h28 : u₂.val < 8
        · have := b2b (by omega) h28; omega
        · have := b2c (by omega); omega
    · by_cases h18 : u₁.val < 8
      · have hv1 := b1b (by omega) h18
        by_cases h24 : u₂.val < 4
        · have := (b2a h24).1; omega
        · by_cases h28 : u₂.val < 8
          · have hv2 := b2b (by omega) h28; exact Fin.ext (by omega)
          · have hv2 := b2c (by omega); omega
      · have hv1 := b1c (by omega)
        by_cases h24 : u₂.val < 4
        · have := (b2a h24).1; omega
        · by_cases h28 : u₂.val < 8
          · have hv2 := b2b (by omega) h28; omega
          · have hv2 := b2c (by omega); exact Fin.ext (by omega)

  have hShellMap : pssShell24 W₁₁.n t₀ = spcbModelShell24.map (mapTet4 emb) := by
    have hL : ∀ (O I : Fin 4 → Fin 12),
        (pssLayer12 O I).map (mapTet4 emb) = pssLayer12 (emb ∘ O) (emb ∘ I) := fun _ _ => rfl
    have hVO : emb ∘ spcbVertV =
        ![pssVertOld W₁₁.n t₀.1, pssVertOld W₁₁.n t₀.2.1,
          pssVertOld W₁₁.n t₀.2.2.1, pssVertOld W₁₁.n t₀.2.2.2] := by
      funext j; fin_cases j <;> rfl
    have hMO : emb ∘ spcbVertM = pssVertMid W₁₁.n := funext hEmbM
    have hIO : emb ∘ spcbVertI = pssVertIn W₁₁.n := funext hEmbI
    dsimp only [spcbModelShell24, pssShell24]
    rw [List.map_append, hL, hL, hVO, hMO, hIO]

  have hTetFinsetMap : ∀ {a b : ℕ} (φ : Fin a → Fin b) (τ : Fin a × Fin a × Fin a × Fin a),
      zhTetFinset (mapTet4 φ τ) = (zhTetFinset τ).image φ := by
    intro a b φ τ
    simp [zhTetFinset, mapTet4]

  let L_old : List (Fin (W₁₁.n + 8) × Fin (W₁₁.n + 8) × Fin (W₁₁.n + 8) × Fin (W₁₁.n + 8)) :=
    (W₁₁.tets.filter (· != t₀)).map (mapTet4 old)
  let M0_tets : List (Fin (W₁₁.n + 8) × Fin (W₁₁.n + 8) × Fin (W₁₁.n + 8) × Fin (W₁₁.n + 8)) :=
    M₀.tets
  have hM0_tets : M0_tets = L_old ++ spcbModelShell24.map (mapTet4 emb) := by
    change L_old ++ pssShell24 W₁₁.n t₀ = _
    rw [hShellMap]

  
  
  
  have hC1 : M0_tets ≠ [] := by
    intro hEmpty
    have hlen := congrArg List.length hEmpty
    rw [hM0_tets, List.length_append, List.length_map, List.length_map, hM_len] at hlen
    simp at hlen

  have hC2 : (M0_tets.map zhTetFinset).Nodup := by
    rw [hM0_tets, List.map_append]
    have hOldMap : L_old.map zhTetFinset =
        ((W₁₁.tets.filter (· != t₀)).map zhTetFinset).map (Finset.image old) := by
      simp only [L_old, List.map_map]
      congr 1; funext s; exact hTetFinsetMap old s
    have hShMap : (spcbModelShell24.map (mapTet4 emb)).map zhTetFinset =
        (spcbModelShell24.map zhTetFinset).map (Finset.image emb) := by
      simp only [List.map_map]
      congr 1; funext τ; exact hTetFinsetMap emb τ
    rw [hOldMap, hShMap]
    refine List.Nodup.append ?_ ?_ ?_
    · exact (((List.filter_sublist).map zhTetFinset).nodup hMan.2.1).map
        (Finset.image_injective hOld_inj)
    · exact hM_nodup.map (Finset.image_injective hEmb_inj)
    · intro s hs1 hs2
      rcases List.mem_map.mp hs1 with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hs2 with ⟨_, hτ_s, hEqS⟩
      rcases List.mem_map.mp hτ_s with ⟨τ, hτ, rfl⟩
      obtain ⟨u, hu_mem, hu4⟩ := hM_new τ hτ
      have hMemImg : emb u ∈ (zhTetFinset τ).image emb := Finset.mem_image_of_mem emb hu_mem
      rw [hEqS] at hMemImg
      rcases Finset.mem_image.mp hMemImg with ⟨w, _, hw_eq⟩
      have hw_lt : (old w).val < W₁₁.n := w.isLt
      rw [hw_eq] at hw_lt
      obtain ⟨_, b1b, b1c⟩ := hEmbBand u
      by_cases hu8 : u.val < 8
      · have := b1b hu4 hu8; omega
      · have := b1c (by omega); omega

  have hC3 : ∀ t ∈ M0_tets, (zhTetFinset t).card = 4 := by
    intro t ht
    rw [hM0_tets, List.mem_append] at ht
    rcases ht with ht_old | ht_sh
    · rcases List.mem_map.mp ht_old with ⟨s, hs, rfl⟩
      rw [hTetFinsetMap, Finset.card_image_of_injective _ hOld_inj]
      exact hMan.2.2.1 s (List.mem_of_mem_filter hs)
    · rcases List.mem_map.mp ht_sh with ⟨τ, hτ, rfl⟩
      rw [hTetFinsetMap, Finset.card_image_of_injective _ hEmb_inj]
      exact hM_card4 τ hτ

  have hC4 : ∀ v : Fin (W₁₁.n + 8), ∃ t ∈ M0_tets, v ∈ zhTetFinset t := by
    intro v
    by_cases hv_lt : v.val < W₁₁.n
    · let w : Fin W₁₁.n := ⟨v.val, hv_lt⟩
      have hv_old : v = old w := Fin.ext rfl
      by_cases hw_t0 : w ∈ zhTetFinset t₀
      · have hj_ex : ∃ j : Fin 4, w = v_vec j := by
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hw_t0
          rcases hw_t0 with hw | hw | hw | hw
          · exact ⟨0, hw⟩
          · exact ⟨1, hw⟩
          · exact ⟨2, hw⟩
          · exact ⟨3, hw⟩
        obtain ⟨j, hjw⟩ := hj_ex
        obtain ⟨τ, hτ, hj_mem⟩ := hM_cov (spcbVertV j)
        refine ⟨mapTet4 emb τ, ?_, ?_⟩
        · rw [hM0_tets]; exact List.mem_append_right _ (List.mem_map_of_mem hτ)
        · rw [hTetFinsetMap, hv_old, hjw, ← hEmbV j]
          exact Finset.mem_image_of_mem emb hj_mem
      · obtain ⟨s, hs, hw_s⟩ := hMan.2.2.2.1 w
        have hs_ne : s ≠ t₀ := fun hEq => hw_t0 (hEq ▸ hw_s)
        have hs_filt : s ∈ W₁₁.tets.filter (· != t₀) :=
          List.mem_filter.mpr ⟨hs, bne_iff_ne.mpr hs_ne⟩
        refine ⟨mapTet4 old s, ?_, ?_⟩
        · rw [hM0_tets]; exact List.mem_append_left _ (List.mem_map_of_mem hs_filt)
        · rw [hTetFinsetMap, hv_old]; exact Finset.mem_image_of_mem old hw_s
    · have hv_hi : v.val < W₁₁.n + 8 := v.isLt
      by_cases hv_mid : v.val < W₁₁.n + 4
      · let j : Fin 4 := ⟨v.val - W₁₁.n, by omega⟩
        have hv_eq : v = emb (spcbVertM j) := by
          rw [hEmbM j]; exact Fin.ext (by dsimp [pssVertMid, j]; omega)
        obtain ⟨τ, hτ, hm_mem⟩ := hM_cov (spcbVertM j)
        refine ⟨mapTet4 emb τ, ?_, ?_⟩
        · rw [hM0_tets]; exact List.mem_append_right _ (List.mem_map_of_mem hτ)
        · rw [hTetFinsetMap, hv_eq]; exact Finset.mem_image_of_mem emb hm_mem
      · let j : Fin 4 := ⟨v.val - W₁₁.n - 4, by omega⟩
        have hv_eq : v = emb (spcbVertI j) := by
          rw [hEmbI j]; exact Fin.ext (by dsimp [pssVertIn, j]; omega)
        obtain ⟨τ, hτ, hi_mem⟩ := hM_cov (spcbVertI j)
        refine ⟨mapTet4 emb τ, ?_, ?_⟩
        · rw [hM0_tets]; exact List.mem_append_right _ (List.mem_map_of_mem hτ)
        · rw [hTetFinsetMap, hv_eq]; exact Finset.mem_image_of_mem emb hi_mem

  
  
  
  have hW_mult2 : ∀ f₀ : Finset (Fin W₁₁.n), f₀.card = 3 →
      (∃ s ∈ W₁₁.tets, f₀ ⊆ zhTetFinset s) →
      (W₁₁.tets.filter (fun s => decide (f₀ ⊆ zhTetFinset s))).length = 2 := by
    intro f₀ hf3 hex
    rcases hMan.2.2.2.2.1 f₀ hf3 hex with h1 | h2
    · exfalso
      let b_f : Fin W₁₁.n → ℝ := fun i => if i ∈ f₀ then (1 / 3 : ℝ) else 0
      have hb_mem : b_f ∈ zhSimplexCarrier W₁₁.n f₀ := by
        refine ⟨fun i => by dsimp [b_f]; split_ifs <;> norm_num, ?_,
          fun i hi => by simp [b_f, hi]⟩
        have hsub : (∑ i : Fin W₁₁.n, b_f i) = ∑ i ∈ f₀, b_f i :=
          (Finset.sum_subset (Finset.subset_univ f₀) (fun i _ hi => by simp [b_f, hi])).symm
        have hconst : (∑ i ∈ f₀, b_f i) = ∑ _i ∈ f₀, (1 / 3 : ℝ) :=
          Finset.sum_congr rfl (fun i hi => by simp [b_f, hi])
        rw [hsub, hconst, Finset.sum_const, hf3]; norm_num
      have hbdry : b_f ∈ W₁₁.bdryCarrier := ⟨f₀, ⟨hf3, h1⟩, hb_mem⟩
      rw [hBdryEmpty] at hbdry; exact hbdry
    · exact h2

  have hNodupRemoveCount : ∀ {α : Type} [DecidableEq α] (l : List α) (a : α) (P : α → Bool),
      l.Nodup → a ∈ l →
      (l.filter P).length = ((l.filter (· != a)).filter P).length + (if P a then 1 else 0) := by
    intro α _ l a P hnd ha
    induction l with
    | nil => cases ha
    | cons x xs ih =>
      obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
      by_cases hxa : x = a
      · subst hxa
        have hxs_eq : xs.filter (· != x) = xs :=
          List.filter_eq_self.mpr (fun y hy => bne_iff_ne.mpr (fun h => hx_not (h ▸ hy)))
        simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hxs_eq]
        cases P x <;> simp <;> omega
      · have ha_xs : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
        have hih := ih hnd_xs ha_xs
        have hbne : (x != a) = true := bne_iff_ne.mpr hxa
        simp only [List.filter_cons, hbne, ↓reduceIte]
        cases P x <;> simp [hih] <;> omega

  have hW_nodup : W₁₁.tets.Nodup := hMan.2.1.of_map zhTetFinset

  have hPullFilterLen : ∀ {a b : ℕ} (φ : Fin a → Fin b) (hφ : Function.Injective φ)
      (L : List (Fin a × Fin a × Fin a × Fin a)) (f : Finset (Fin b)),
      (¬ (∀ x ∈ f, x ∈ Finset.univ.image φ) →
        ((L.map (mapTet4 φ)).filter (fun t => decide (f ⊆ zhTetFinset t))).length = 0) ∧
      ((∀ x ∈ f, x ∈ Finset.univ.image φ) →
        let g := Finset.univ.filter (fun u : Fin a => φ u ∈ f)
        g.image φ = f ∧ g.card = f.card ∧
        ((L.map (mapTet4 φ)).filter (fun t => decide (f ⊆ zhTetFinset t))).length =
          (L.filter (fun τ => decide (g ⊆ zhTetFinset τ))).length) := by
    intro a b φ hφ L f
    refine ⟨?_, ?_⟩
    · intro hnot
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro t ht hdec
      rcases List.mem_map.mp ht with ⟨τ, _, rfl⟩
      have hsub : f ⊆ (zhTetFinset τ).image φ := by
        rw [← hTetFinsetMap]; exact of_decide_eq_true hdec
      apply hnot
      intro x hx
      rcases Finset.mem_image.mp (hsub hx) with ⟨u, _, rfl⟩
      exact Finset.mem_image_of_mem φ (Finset.mem_univ u)
    · intro hall
      let g := Finset.univ.filter (fun u : Fin a => φ u ∈ f)
      have hg_img : g.image φ = f := by
        ext x
        simp only [g, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact hu
        · intro hx
          rcases Finset.mem_image.mp (hall x hx) with ⟨u, _, rfl⟩
          exact ⟨u, hx, rfl⟩
      have hg_card : g.card = f.card := by
        rw [← hg_img, Finset.card_image_of_injective _ hφ]
      refine ⟨hg_img, hg_card, ?_⟩
      rw [List.filter_map, List.length_map]
      congr 1
      apply List.filter_congr
      intro τ _
      change decide (f ⊆ zhTetFinset (mapTet4 φ τ)) = decide (g ⊆ zhTetFinset τ)
      simp only [hTetFinsetMap, ← hg_img, Finset.image_subset_image_iff hφ]

  have hRangeOld : ∀ x : Fin (W₁₁.n + 8), x ∈ Finset.univ.image old ↔ x.val < W₁₁.n := by
    intro x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, rfl⟩; exact w.isLt
    · intro h; exact ⟨⟨x.val, h⟩, Fin.ext rfl⟩

  have hRangeEmbOld : ∀ w : Fin W₁₁.n, old w ∈ Finset.univ.image emb ↔ w ∈ zhTetFinset t₀ := by
    intro w
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu_eq⟩
      obtain ⟨b1a, b1b, b1c⟩ := hEmbBand u
      have hw_lt : (emb u).val < W₁₁.n := by rw [hu_eq]; exact w.isLt
      have hu4 : u.val < 4 := by
        by_contra hn4
        by_cases hu8 : u.val < 8
        · have := b1b (by omega) hu8; omega
        · have := b1c (by omega); omega
      have hvw : w = v_vec ⟨u.val, hu4⟩ := hOld_inj (hu_eq.symm.trans (b1a hu4).2)
      rw [hvw]
      rcases u with ⟨uv, huv⟩
      dsimp at hu4
      interval_cases uv <;> simp [zhTetFinset, v_vec, v₀, v₁, v₂, v₃]
    · intro hw
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact ⟨spcbVertV 0, hEmbV 0⟩
      · exact ⟨spcbVertV 1, hEmbV 1⟩
      · exact ⟨spcbVertV 2, hEmbV 2⟩
      · exact ⟨spcbVertV 3, hEmbV 3⟩

  have hInnerFaceImg : ∀ j : Fin 4,
      (spcbInnerFace12 j).image emb =
        ({pssVertIn W₁₁.n 0, pssVertIn W₁₁.n 1,
          pssVertIn W₁₁.n 2, pssVertIn W₁₁.n 3} : Finset (Fin (W₁₁.n + 8))).erase
          (pssVertIn W₁₁.n j) := by
    intro j
    dsimp only [spcbInnerFace12]
    rw [Finset.image_erase hEmb_inj]
    simp only [Finset.image_insert, Finset.image_singleton, hEmbI]

  have hFaceAnalyze : ∀ f : Finset (Fin (W₁₁.n + 8)), f.card = 3 →
      let cnt := (M0_tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length
      (cnt = 1 → ∃ j : Fin 4, f = (spcbInnerFace12 j).image emb) ∧
      (cnt ≠ 1 → cnt = 0 ∨ cnt = 2) := by
    intro f hf3
    dsimp only
    rw [hM0_tets, List.filter_append, List.length_append]
    by_cases hAllOld : ∀ x ∈ f, x ∈ Finset.univ.image old
    · obtain ⟨hf0_img, hf0_card, hLenOld⟩ := (hPullFilterLen old hOld_inj (W₁₁.tets.filter (· != t₀)) f).2 hAllOld
      let f₀ := Finset.univ.filter (fun w : Fin W₁₁.n => old w ∈ f)
      have hf0_card3 : f₀.card = 3 := hf0_card.trans hf3
      rw [hLenOld]
      by_cases hf0_sub : f₀ ⊆ zhTetFinset t₀
      · have hW2 : (W₁₁.tets.filter (fun s => decide (f₀ ⊆ zhTetFinset s))).length = 2 :=
          hW_mult2 f₀ hf0_card3 ⟨t₀, ht₀, hf0_sub⟩
        have hRem := hNodupRemoveCount W₁₁.tets t₀ (fun s => decide (f₀ ⊆ zhTetFinset s)) hW_nodup ht₀
        have hd_sub : decide (f₀ ⊆ zhTetFinset t₀) = true := decide_eq_true hf0_sub
        simp only [hW2, hd_sub, ↓reduceIte] at hRem
        have hc_old : ((W₁₁.tets.filter (· != t₀)).filter (fun s => decide (f₀ ⊆ zhTetFinset s))).length = 1 := by
          omega
        have hAllEmb : ∀ x ∈ f, x ∈ Finset.univ.image emb := by
          rw [← hf0_img]
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
          exact (hRangeEmbOld w).mpr (hf0_sub hw)
        obtain ⟨hg_img, hg_card, hLenSh⟩ := (hPullFilterLen emb hEmb_inj spcbModelShell24 f).2 hAllEmb
        let g := Finset.univ.filter (fun u : Fin 12 => emb u ∈ f)
        have hg_lt4 : ∀ u ∈ g, u.val < 4 := by
          intro u hu
          have hmem : emb u ∈ f := (Finset.mem_filter.mp hu).2
          have holdu : (emb u).val < W₁₁.n := (hRangeOld (emb u)).mp (hAllOld (emb u) hmem)
          obtain ⟨_, b1b, b1c⟩ := hEmbBand u
          by_contra hn4
          by_cases hu8 : u.val < 8
          · have := b1b (by omega) hu8; omega
          · have := b1c (by omega); omega
        have hc_sh : (spcbModelShell24.filter (fun τ => decide (g ⊆ zhTetFinset τ))).length = 1 :=
          (hShellFaceCount g (hg_card.trans hf3)).1 hg_lt4
        rw [hc_old, hLenSh, hc_sh]
        exact ⟨fun h => by omega, fun _ => Or.inr rfl⟩
      · have hNotAllEmb : ¬ (∀ x ∈ f, x ∈ Finset.univ.image emb) := by
          intro hall
          apply hf0_sub
          intro w hw
          have hold_in : old w ∈ f := by rw [← hf0_img]; exact Finset.mem_image_of_mem old hw
          exact (hRangeEmbOld w).mp (hall (old w) hold_in)
        have hc_sh : ((spcbModelShell24.map (mapTet4 emb)).filter (fun t => decide (f ⊆ zhTetFinset t))).length = 0 :=
          (hPullFilterLen emb hEmb_inj spcbModelShell24 f).1 hNotAllEmb
        have hRem := hNodupRemoveCount W₁₁.tets t₀ (fun s => decide (f₀ ⊆ zhTetFinset s)) hW_nodup ht₀
        have hnd_sub : decide (f₀ ⊆ zhTetFinset t₀) = false := decide_eq_false hf0_sub
        simp only [hnd_sub, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hRem
        rw [hc_sh, Nat.add_zero, ← hRem]
        by_cases hexW : ∃ s ∈ W₁₁.tets, f₀ ⊆ zhTetFinset s
        · rw [hW_mult2 f₀ hf0_card3 hexW]
          exact ⟨fun h => by omega, fun _ => Or.inr rfl⟩
        · have hc0 : (W₁₁.tets.filter (fun s => decide (f₀ ⊆ zhTetFinset s))).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro s hs hdec
            exact hexW ⟨s, hs, of_decide_eq_true hdec⟩
          rw [hc0]
          exact ⟨fun h => by omega, fun _ => Or.inl rfl⟩
    · have hc_old : (L_old.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 0 :=
        (hPullFilterLen old hOld_inj (W₁₁.tets.filter (· != t₀)) f).1 hAllOld
      rw [hc_old, Nat.zero_add]
      by_cases hAllEmb : ∀ x ∈ f, x ∈ Finset.univ.image emb
      · obtain ⟨hg_img, hg_card, hLenSh⟩ := (hPullFilterLen emb hEmb_inj spcbModelShell24 f).2 hAllEmb
        let g := Finset.univ.filter (fun u : Fin 12 => emb u ∈ f)
        have hNotLt4 : ¬ (∀ u ∈ g, u.val < 4) := by
          intro hall4
          apply hAllOld
          rw [← hg_img]
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
          exact (hRangeOld (emb u)).mpr ((hEmbBand u).1 (hall4 u hu)).1
        obtain ⟨hB1, hB2⟩ := (hShellFaceCount g (hg_card.trans hf3)).2 hNotLt4
        rw [hLenSh]
        refine ⟨fun h1 => ?_, hB2⟩
        obtain ⟨j, hj⟩ := hB1 h1
        dsimp only [g] at hj
        exact ⟨j, by rw [← hg_img, hj]⟩
      · have hc_sh := (hPullFilterLen emb hEmb_inj spcbModelShell24 f).1 hAllEmb
        rw [hc_sh]
        exact ⟨fun h => by omega, fun _ => Or.inl rfl⟩

  have hC5 : ∀ f : Finset (Fin (W₁₁.n + 8)), f.card = 3 → (∃ t ∈ M0_tets, f ⊆ zhTetFinset t) →
      (M0_tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∨
      (M0_tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 := by
    intro f hf3 ⟨t, ht, hsub⟩
    have hpos : 0 < (M0_tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨ht, decide_eq_true hsub⟩)
    by_cases h1 : (M0_tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1
    · exact Or.inl h1
    · rcases (hFaceAnalyze f hf3).2 h1 with h0 | h2
      · omega
      · exact Or.inr h2

  have hC7 : ∀ f : Finset (Fin (W₁₁.n + 8)),
      M₀.isBdryFace f ↔
        ∃ j : Fin 4, f = ({pssVertIn W₁₁.n 0, pssVertIn W₁₁.n 1,
          pssVertIn W₁₁.n 2, pssVertIn W₁₁.n 3} : Finset (Fin (W₁₁.n + 8))).erase
          (pssVertIn W₁₁.n j) := by
    intro f
    change (f.card = 3 ∧ (M0_tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1) ↔ _
    constructor
    · rintro ⟨hf3, hlen1⟩
      obtain ⟨j, hj⟩ := (hFaceAnalyze f hf3).1 hlen1
      exact ⟨j, hj.trans (hInnerFaceImg j)⟩
    · rintro ⟨j, rfl⟩
      rw [← hInnerFaceImg j]
      obtain ⟨hcard_j, hmult_j, u₀, hu0_mem, hu0_8⟩ := hInnerCardAndMult j
      have hf_card : ((spcbInnerFace12 j).image emb).card = 3 := by
        rw [Finset.card_image_of_injective _ hEmb_inj, hcard_j]
      refine ⟨hf_card, ?_⟩
      rw [hM0_tets, List.filter_append, List.length_append]
      have hNotOld : ¬ (∀ x ∈ (spcbInnerFace12 j).image emb, x ∈ Finset.univ.image old) := by
        intro hall
        have hu_in : emb u₀ ∈ (spcbInnerFace12 j).image emb := Finset.mem_image_of_mem emb hu0_mem
        have hu_lt : (emb u₀).val < W₁₁.n := (hRangeOld (emb u₀)).mp (hall (emb u₀) hu_in)
        have hu_val := (hEmbBand u₀).2.2 hu0_8
        omega
      have hc_old := (hPullFilterLen old hOld_inj (W₁₁.tets.filter (· != t₀)) _).1 hNotOld
      have hAllEmb : ∀ x ∈ (spcbInnerFace12 j).image emb, x ∈ Finset.univ.image emb := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
        exact Finset.mem_image_of_mem emb (Finset.mem_univ u)
      obtain ⟨_, _, hLenSh⟩ := (hPullFilterLen emb hEmb_inj spcbModelShell24 ((spcbInnerFace12 j).image emb)).2 hAllEmb
      have hPullEq : Finset.univ.filter (fun u : Fin 12 => emb u ∈ (spcbInnerFace12 j).image emb) =
          spcbInnerFace12 j := by
        ext u
        simp [Finset.mem_image, hEmb_inj.eq_iff]
      rw [hc_old, Nat.zero_add, hLenSh, hPullEq, hmult_j]

  have hOriMem : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m) (a b c : Fin m),
      zhTetHasOrientedFace t a b c = true →
      a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t ∧ c ∈ zhTetFinset t := by
    intro m t a b c h
    simp only [zhTetHasOrientedFace, zhEvenCycle3, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) |
                    (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)) |
                   (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)) |
                  (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
      simp [zhTetFinset]

  have hOriMap : ∀ {m k : ℕ} (φ : Fin m → Fin k) (hφ : Function.Injective φ)
      (τ : Fin m × Fin m × Fin m × Fin m) (a b c : Fin m),
      zhTetHasOrientedFace (mapTet4 φ τ) (φ a) (φ b) (φ c) = zhTetHasOrientedFace τ a b c := by
    intro m k φ hφ τ a b c
    simp only [zhTetHasOrientedFace, mapTet4, zhEvenCycle3, hφ.eq_iff]

  have hNoMixedOri : ∀ s ∈ W₁₁.tets.filter (· != t₀), ∀ τ ∈ spcbModelShell24,
      ∀ a b c : Fin (W₁₁.n + 8),
        ¬ (zhTetHasOrientedFace (mapTet4 old s) a b c = true ∧
           zhTetHasOrientedFace (mapTet4 emb τ) a b c = true) := by
    intro s hs τ hτ a b c ⟨ho_old, ho_sh⟩
    obtain ⟨ha_old, hb_old, hc_old⟩ := hOriMem _ a b c ho_old
    rw [hTetFinsetMap] at ha_old hb_old hc_old
    rcases Finset.mem_image.mp ha_old with ⟨a₀, _, rfl⟩
    rcases Finset.mem_image.mp hb_old with ⟨b₀, _, rfl⟩
    rcases Finset.mem_image.mp hc_old with ⟨c₀, _, rfl⟩
    rw [hOriMap old hOld_inj] at ho_old
    obtain ⟨ha_sh, hb_sh, hc_sh⟩ := hOriMem _ (old a₀) (old b₀) (old c₀) ho_sh
    rw [hTetFinsetMap] at ha_sh hb_sh hc_sh
    rcases Finset.mem_image.mp ha_sh with ⟨a', _, ha_eq⟩
    rcases Finset.mem_image.mp hb_sh with ⟨b', _, hb_eq⟩
    rcases Finset.mem_image.mp hc_sh with ⟨c', _, hc_eq⟩
    rw [← ha_eq, ← hb_eq, ← hc_eq, hOriMap emb hEmb_inj] at ho_sh
    have hLt4 : ∀ (u : Fin 12) (w : Fin W₁₁.n), emb u = old w →
        ∃ i : Fin 4, u = spcbVertV i := by
      intro u w heq
      have hlt : (emb u).val < W₁₁.n := by rw [heq]; exact w.isLt
      obtain ⟨_, b1b, b1c⟩ := hEmbBand u
      have hu4 : u.val < 4 := by
        by_contra hn4
        by_cases hu8 : u.val < 8
        · have := b1b (by omega) hu8; omega
        · have := b1c (by omega); omega
      exact ⟨⟨u.val, hu4⟩, Fin.ext rfl⟩
    obtain ⟨ia, rfl⟩ := hLt4 a' a₀ ha_eq
    obtain ⟨ib, rfl⟩ := hLt4 b' b₀ hb_eq
    obtain ⟨ic, rfl⟩ := hLt4 c' c₀ hc_eq
    have hOut := hM_out_ori ia ib ic τ hτ ho_sh
    have hMapT0 : mapTet4 emb (spcbVertV 0, spcbVertV 1, spcbVertV 2, spcbVertV 3) =
        mapTet4 old t₀ := rfl
    have ho_t0 : zhTetHasOrientedFace t₀ a₀ b₀ c₀ = true := by
      rw [← hOriMap old hOld_inj, ← hMapT0, ← ha_eq, ← hb_eq, ← hc_eq,
          hOriMap emb hEmb_inj]
      exact hOut
    obtain ⟨hs_mem, hs_bne⟩ := List.mem_filter.mp hs
    exact hMan.2.2.2.2.2.1 s hs_mem t₀ ht₀ (bne_iff_ne.mp hs_bne) a₀ b₀ c₀ ⟨ho_old, ho_t0⟩

  have hC6 : ∀ t₁ ∈ M0_tets, ∀ t₂ ∈ M0_tets, t₁ ≠ t₂ → ∀ a b c : Fin (W₁₁.n + 8),
      ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true) := by
    intro t₁ ht₁ t₂ ht₂ hne a b c ⟨ho1, ho2⟩
    rw [hM0_tets, List.mem_append] at ht₁ ht₂
    rcases ht₁ with ht1_old | ht1_sh <;> rcases ht₂ with ht2_old | ht2_sh
    · rcases List.mem_map.mp ht1_old with ⟨s₁, hs₁, rfl⟩
      rcases List.mem_map.mp ht2_old with ⟨s₂, hs₂, rfl⟩
      have hs_ne : s₁ ≠ s₂ := fun h => hne (h ▸ rfl)
      obtain ⟨ha, hb, hc⟩ := hOriMem _ a b c ho1
      rw [hTetFinsetMap] at ha hb hc
      rcases Finset.mem_image.mp ha with ⟨a₀, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨b₀, _, rfl⟩
      rcases Finset.mem_image.mp hc with ⟨c₀, _, rfl⟩
      rw [hOriMap old hOld_inj] at ho1 ho2
      exact hMan.2.2.2.2.2.1 s₁ (List.mem_of_mem_filter hs₁) s₂ (List.mem_of_mem_filter hs₂)
        hs_ne a₀ b₀ c₀ ⟨ho1, ho2⟩
    · rcases List.mem_map.mp ht1_old with ⟨s, hs, rfl⟩
      rcases List.mem_map.mp ht2_sh with ⟨τ, hτ, rfl⟩
      exact hNoMixedOri s hs τ hτ a b c ⟨ho1, ho2⟩
    · rcases List.mem_map.mp ht1_sh with ⟨τ, hτ, rfl⟩
      rcases List.mem_map.mp ht2_old with ⟨s, hs, rfl⟩
      exact hNoMixedOri s hs τ hτ a b c ⟨ho2, ho1⟩
    · rcases List.mem_map.mp ht1_sh with ⟨τ₁, hτ₁, rfl⟩
      rcases List.mem_map.mp ht2_sh with ⟨τ₂, hτ₂, rfl⟩
      have hτ_ne : τ₁ ≠ τ₂ := fun h => hne (h ▸ rfl)
      obtain ⟨ha, hb, hc⟩ := hOriMem _ a b c ho1
      rw [hTetFinsetMap] at ha hb hc
      rcases Finset.mem_image.mp ha with ⟨a', _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨b', _, rfl⟩
      rcases Finset.mem_image.mp hc with ⟨c', _, rfl⟩
      rw [hOriMap emb hEmb_inj] at ho1 ho2
      exact hM_ori τ₁ hτ₁ τ₂ hτ₂ hτ_ne a' b' c' ⟨ho1, ho2⟩

  
  
  
  have hMkR3 : ∀ x y z : ℝ,
      (BraidClosure.mkR3 x y z) 0 = x ∧
      (BraidClosure.mkR3 x y z) 1 = y ∧
      (BraidClosure.mkR3 x y z) 2 = z := by
    intro x y z; refine ⟨?_, ?_, ?_⟩ <;> simp [BraidClosure.mkR3]

  have hSum12R : ∀ f : Fin 12 → ℝ,
      (∑ v : Fin 12, f v) =
        f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
    intro f
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + 0))))))))))) = _
    ring

  have hGeomCoord : ∀ (z : Fin 12 → ℝ) (i : Fin 3),
      (spcbGeom12 z) i = ∑ v : Fin 12, z v * (spcbPos12 v) i := by
    intro z i
    change (∑ v : Fin 12, z v • spcbPos12 v) i = _
    have hEval : ∀ (s : Finset (Fin 12)),
        (∑ v ∈ s, z v • spcbPos12 v) i = ∑ v ∈ s, z v * (spcbPos12 v) i := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ih]
    exact hEval Finset.univ

  have hPosEval :
      spcbPos12 0 0 = 0 ∧ spcbPos12 0 1 = 0 ∧ spcbPos12 0 2 = 0 ∧
      spcbPos12 1 0 = 1 ∧ spcbPos12 1 1 = 0 ∧ spcbPos12 1 2 = 0 ∧
      spcbPos12 2 0 = 0 ∧ spcbPos12 2 1 = 1 ∧ spcbPos12 2 2 = 0 ∧
      spcbPos12 3 0 = 0 ∧ spcbPos12 3 1 = 0 ∧ spcbPos12 3 2 = 1 ∧
      spcbPos12 4 0 = 1 / 8 ∧ spcbPos12 4 1 = 1 / 8 ∧ spcbPos12 4 2 = 1 / 8 ∧
      spcbPos12 5 0 = 5 / 8 ∧ spcbPos12 5 1 = 1 / 8 ∧ spcbPos12 5 2 = 1 / 8 ∧
      spcbPos12 6 0 = 1 / 8 ∧ spcbPos12 6 1 = 5 / 8 ∧ spcbPos12 6 2 = 1 / 8 ∧
      spcbPos12 7 0 = 1 / 8 ∧ spcbPos12 7 1 = 1 / 8 ∧ spcbPos12 7 2 = 5 / 8 ∧
      spcbPos12 8 0 = 3 / 16 ∧ spcbPos12 8 1 = 3 / 16 ∧ spcbPos12 8 2 = 3 / 16 ∧
      spcbPos12 9 0 = 7 / 16 ∧ spcbPos12 9 1 = 3 / 16 ∧ spcbPos12 9 2 = 3 / 16 ∧
      spcbPos12 10 0 = 3 / 16 ∧ spcbPos12 10 1 = 7 / 16 ∧ spcbPos12 10 2 = 3 / 16 ∧
      spcbPos12 11 0 = 3 / 16 ∧ spcbPos12 11 1 = 3 / 16 ∧ spcbPos12 11 2 = 7 / 16 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp [spcbPos12, pssStdVert3, pssMidPt3, wtInnerTetVert, wtBary3, BraidClosure.mkR3]
      try norm_num
  rcases hPosEval with ⟨p00, p01, p02, p10, p11, p12, p20, p21, p22, p30, p31, p32,
    p40, p41, p42, p50, p51, p52, p60, p61, p62, p70, p71, p72,
    p80, p81, p82, p90, p91, p92, pa0, pa1, pa2, pb0, pb1, pb2⟩

  let S_V : (Fin 12 → ℝ) → ℝ := fun z => z 0 + z 1 + z 2 + z 3
  let S_M : (Fin 12 → ℝ) → ℝ := fun z => z 4 + z 5 + z 6 + z 7
  let S_I : (Fin 12 → ℝ) → ℝ := fun z => z 8 + z 9 + z 10 + z 11
  let R_of : (Fin 12 → ℝ) → ℝ := fun z => S_V z + (1 / 2) * S_M z + (1 / 4) * S_I z

  have hMasterBary : ∀ (z : Fin 12 → ℝ), (∑ v : Fin 12, z v = 1) → ∀ k : Fin 4,
      spcbBary4 (spcbGeom12 z) k =
        (1 - R_of z) / 4 + (z (spcbVertV k) + (1 / 2) * z (spcbVertM k) + (1 / 4) * z (spcbVertI k)) := by
    intro z hsum k
    rw [hSum12R] at hsum
    have hg0 : (spcbGeom12 z) 0 =
        z 1 + (1 / 8) * z 4 + (5 / 8) * z 5 + (1 / 8) * z 6 + (1 / 8) * z 7 +
        (3 / 16) * z 8 + (7 / 16) * z 9 + (3 / 16) * z 10 + (3 / 16) * z 11 := by
      rw [hGeomCoord z 0, hSum12R, p00, p10, p20, p30, p40, p50, p60, p70, p80, p90, pa0, pb0]; ring
    have hg1 : (spcbGeom12 z) 1 =
        z 2 + (1 / 8) * z 4 + (1 / 8) * z 5 + (5 / 8) * z 6 + (1 / 8) * z 7 +
        (3 / 16) * z 8 + (3 / 16) * z 9 + (7 / 16) * z 10 + (3 / 16) * z 11 := by
      rw [hGeomCoord z 1, hSum12R, p01, p11, p21, p31, p41, p51, p61, p71, p81, p91, pa1, pb1]; ring
    have hg2 : (spcbGeom12 z) 2 =
        z 3 + (1 / 8) * z 4 + (1 / 8) * z 5 + (1 / 8) * z 6 + (5 / 8) * z 7 +
        (3 / 16) * z 8 + (3 / 16) * z 9 + (3 / 16) * z 10 + (7 / 16) * z 11 := by
      rw [hGeomCoord z 2, hSum12R, p02, p12, p22, p32, p42, p52, p62, p72, p82, p92, pa2, pb2]; ring
    fin_cases k
    · change 1 - (spcbGeom12 z) 0 - (spcbGeom12 z) 1 - (spcbGeom12 z) 2 =
        (1 - R_of z) / 4 + (z 0 + (1 / 2) * z 4 + (1 / 4) * z 8)
      dsimp only [R_of, S_V, S_M, S_I]; linarith
    · change (spcbGeom12 z) 0 =
        (1 - R_of z) / 4 + (z 1 + (1 / 2) * z 5 + (1 / 4) * z 9)
      dsimp only [R_of, S_V, S_M, S_I]; linarith
    · change (spcbGeom12 z) 1 =
        (1 - R_of z) / 4 + (z 2 + (1 / 2) * z 6 + (1 / 4) * z 10)
      dsimp only [R_of, S_V, S_M, S_I]; linarith
    · change (spcbGeom12 z) 2 =
        (1 - R_of z) / 4 + (z 3 + (1 / 2) * z 7 + (1 / 4) * z 11)
      dsimp only [R_of, S_V, S_M, S_I]; linarith

  have hLeBaryMin : ∀ (u : R3) (c : ℝ), c ≤ spcbBaryMin u ↔ ∀ k : Fin 4, c ≤ spcbBary4 u k := by
    intro u c
    dsimp [spcbBaryMin]
    rw [le_min_iff, le_min_iff, le_min_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ k
      fin_cases k <;> simp [spcbBary4, h0, h1, h2, h3]
    · intro h
      exact ⟨⟨h 0, h 1⟩, ⟨h 2, h 3⟩⟩

  have hLtBaryMin : ∀ (u : R3) (c : ℝ), c < spcbBaryMin u ↔ ∀ k : Fin 4, c < spcbBary4 u k := by
    intro u c
    dsimp [spcbBaryMin]
    rw [lt_min_iff, lt_min_iff, lt_min_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ k
      fin_cases k <;> simp [spcbBary4, h0, h1, h2, h3]
    · intro h
      exact ⟨⟨h 0, h 1⟩, ⟨h 2, h 3⟩⟩

  have hExistsMinIdx : ∀ u : R3, ∃ m : Fin 4, spcbBary4 u m = spcbBaryMin u := by
    intro u
    dsimp [spcbBaryMin]
    rcases min_choice (min (1 - u 0 - u 1 - u 2) (u 0)) (min (u 1) (u 2)) with hL | hR
    · rw [hL]
      rcases min_choice (1 - u 0 - u 1 - u 2) (u 0) with h0 | h1
      · exact ⟨0, h0.symm⟩
      · exact ⟨1, h1.symm⟩
    · rw [hR]
      rcases min_choice (u 1) (u 2) with h2 | h3
      · exact ⟨2, h2.symm⟩
      · exact ⟨3, h3.symm⟩

  have hStdIff : ∀ u : R3, u ∈ stdTetSet3 ↔ 0 ≤ spcbBaryMin u := by
    intro u
    rw [hLeBaryMin]
    constructor
    · rintro ⟨h1, h2, h3, hs⟩ k
      fin_cases k <;> simp [spcbBary4] <;> linarith
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      simp only [spcbBary4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
      exact ⟨h1, h2, h3, by linarith⟩

  have hOpenHomIff : ∀ u : R3, u ∈ wtOpenHomTet (1 / 4) ↔ 3 / 16 < spcbBaryMin u := by
    intro u
    rw [hLtBaryMin]
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩ k
      fin_cases k <;>
      · simp [spcbBary4, wtBary3, BraidClosure.mkR3]
        linarith
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      simp only [spcbBary4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
      let v : R3 := BraidClosure.mkR3 (4 * u 0 - 3 / 4) (4 * u 1 - 3 / 4) (4 * u 2 - 3 / 4)
      obtain ⟨hv0, hv1, hv2⟩ := hMkR3 (4 * u 0 - 3 / 4) (4 * u 1 - 3 / 4) (4 * u 2 - 3 / 4)
      refine ⟨v, ⟨by dsimp [v]; rw [hv0]; linarith, by dsimp [v]; rw [hv1]; linarith,
        by dsimp [v]; rw [hv2]; linarith, by dsimp [v]; rw [hv0, hv1, hv2]; linarith⟩, ?_⟩
      ext i; fin_cases i <;>
      · simp [wtBary3, v, BraidClosure.mkR3]; ring

  have hClosedHomIff : ∀ u : R3, u ∈ wtClosedHomTet (1 / 4) ↔ 3 / 16 ≤ spcbBaryMin u := by
    intro u
    rw [hLeBaryMin]
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩ k
      fin_cases k <;>
      · simp [spcbBary4, wtBary3, BraidClosure.mkR3]
        linarith
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      simp only [spcbBary4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
      let v : R3 := BraidClosure.mkR3 (4 * u 0 - 3 / 4) (4 * u 1 - 3 / 4) (4 * u 2 - 3 / 4)
      obtain ⟨hv0, hv1, hv2⟩ := hMkR3 (4 * u 0 - 3 / 4) (4 * u 1 - 3 / 4) (4 * u 2 - 3 / 4)
      refine ⟨v, ⟨by dsimp [v]; rw [hv0]; linarith, by dsimp [v]; rw [hv1]; linarith,
        by dsimp [v]; rw [hv2]; linarith, by dsimp [v]; rw [hv0, hv1, hv2]; linarith⟩, ?_⟩
      ext i; fin_cases i <;>
      · simp [wtBary3, v, BraidClosure.mkR3]; ring

  have hBdryHomIff : ∀ u : R3, u ∈ wtBdryHomTet (1 / 4) ↔ spcbBaryMin u = 3 / 16 := by
    intro u
    simp only [wtBdryHomTet, Set.mem_sdiff, hClosedHomIff, hOpenHomIff]
    constructor
    · rintro ⟨hle, hnlt⟩; linarith
    · intro heq; rw [heq]; exact ⟨le_rfl, lt_irrefl _⟩

  have hShellDomIff : ∀ u : R3,
      u ∈ stdTetSet3 \ wtOpenHomTet (1 / 4) ↔ 0 ≤ spcbBaryMin u ∧ spcbBaryMin u ≤ 3 / 16 := by
    intro u
    simp only [Set.mem_sdiff, hStdIff, hOpenHomIff, not_lt]

  let clamp : ℝ → ℝ → ℝ → ℝ := fun a b x => min b (max a x)

  have hSegClamp : ∀ {a b p q : ℝ}, a ≤ b → p ≤ q →
      max (0 : ℝ) (min b q - max a p) = clamp a b q - clamp a b p := by
    intro a b p q hab hpq
    dsimp only [clamp]
    rcases le_total q a with hqa | haq
    · have hpa : p ≤ a := le_trans hpq hqa
      rw [min_eq_right (le_trans hqa hab), max_eq_left hpa,
          max_eq_left (by linarith : q - a ≤ 0),
          max_eq_left hqa, min_eq_right hab]
      ring
    · rcases le_total b p with hbp | hpb
      · have hbq : b ≤ q := le_trans hbp hpq
        rw [min_eq_left hbq, max_eq_right (le_trans hab hbp),
            max_eq_left (by linarith : b - p ≤ 0),
            max_eq_right haq, min_eq_left hbq, min_eq_left hbp]
        ring
      · rw [max_eq_right haq, min_eq_right (max_le hab hpb),
            max_eq_right (sub_nonneg.mpr (le_min (max_le hab hpb) (max_le haq hpq)))]

  have hClamp3Sum : ∀ {C1 C2 r x : ℝ}, 0 ≤ C1 → C1 ≤ C2 → C2 ≤ r → 0 ≤ x → x ≤ r →
      clamp 0 C1 x + clamp C1 C2 x + clamp C2 r x = x + C1 + C2 := by
    intro C1 C2 r x h01 h12 h2r h0x hxr
    dsimp only [clamp]
    rcases le_total x C1 with hx1 | h1x
    · rw [max_eq_right h0x, min_eq_right hx1,
          max_eq_left hx1, min_eq_right h12,
          max_eq_left (le_trans hx1 h12), min_eq_right h2r]
    · rcases le_total x C2 with hx2 | h2x
      · rw [max_eq_right h0x, min_eq_left h1x,
            max_eq_right h1x, min_eq_right hx2,
            max_eq_left hx2, min_eq_right h2r]; ring
      · rw [max_eq_right h0x, min_eq_left h1x,
            max_eq_right h1x, min_eq_left h2x,
            max_eq_right h2x, min_eq_right hxr]; ring

  have hPsiEval : ∀ (u : R3) (k : Fin 4),
      let P := spcbPref u
      let r := P 4
      let C1 := max (0 : ℝ) (2 * r - 1)
      let C2 := min r (max (0 : ℝ) (2 * r - 1 / 2))
      spcbPsi12 u (spcbVertV k) = max 0 (min C1 (P k.succ) - max 0 (P k.castSucc)) ∧
      spcbPsi12 u (spcbVertM k) = 2 * max 0 (min C2 (P k.succ) - max C1 (P k.castSucc)) ∧
      spcbPsi12 u (spcbVertI k) = 4 * max 0 (min r (P k.succ) - max C2 (P k.castSucc)) := by
    intro u k
    fin_cases k <;> exact ⟨rfl, rfl, rfl⟩

  have hFin12Ext : ∀ {f g : Fin 12 → ℝ},
      (∀ k : Fin 4,
        f (spcbVertV k) = g (spcbVertV k) ∧
        f (spcbVertM k) = g (spcbVertM k) ∧
        f (spcbVertI k) = g (spcbVertI k)) → f = g := by
    intro f g h
    funext v
    fin_cases v
    · exact (h 0).1
    · exact (h 1).1
    · exact (h 2).1
    · exact (h 3).1
    · exact (h 0).2.1
    · exact (h 1).2.1
    · exact (h 2).2.1
    · exact (h 3).2.1
    · exact (h 0).2.2
    · exact (h 1).2.2
    · exact (h 2).2.2
    · exact (h 3).2.2

  have hShellFwd : ∀ z ∈ spcbShellCarrier12,
      spcbGeom12 z ∈ stdTetSet3 \ wtOpenHomTet (1 / 4) ∧ spcbPsi12 (spcbGeom12 z) = z := by
    rintro z ⟨τ, hτ, hz⟩
    rcases hz with ⟨hz_nn, hz_sum, hz_out⟩
    have hNotInZero : ∀ v : Fin 12, spcbInTet τ v = false → z v = 0 := by
      intro v hv
      apply hz_out v
      rw [← hInTet_iff]
      simp [hv]
    obtain ⟨⟨m, hmV, hmM, hmI⟩, hLayer⟩ := hM_stair τ hτ
    have hSV_nn : 0 ≤ S_V z := by dsimp [S_V]; linarith [hz_nn 0, hz_nn 1, hz_nn 2, hz_nn 3]
    have hSM_nn : 0 ≤ S_M z := by dsimp [S_M]; linarith [hz_nn 4, hz_nn 5, hz_nn 6, hz_nn 7]
    have hSI_nn : 0 ≤ S_I z := by dsimp [S_I]; linarith [hz_nn 8, hz_nn 9, hz_nn 10, hz_nn 11]
    have hS_tot : S_V z + S_M z + S_I z = 1 := by
      dsimp [S_V, S_M, S_I]; rw [← hz_sum, hSum12R]; ring
    have hR_lo : 1 / 4 ≤ R_of z := by dsimp [R_of]; linarith
    have hR_hi : R_of z ≤ 1 := by dsimp [R_of]; linarith
    let u := spcbGeom12 z
    have hBary := hMasterBary z hz_sum
    have hm_eq : spcbBary4 u m = (1 - R_of z) / 4 := by
      rw [hBary m, hNotInZero _ hmV, hNotInZero _ hmM, hNotInZero _ hmI]; ring
    have hMin_eq : spcbBaryMin u = (1 - R_of z) / 4 := by
      apply le_antisymm
      · have hle : spcbBaryMin u ≤ spcbBary4 u m := (hLeBaryMin u (spcbBaryMin u)).mp le_rfl m
        linarith
      · rw [hLeBaryMin]
        intro k
        rw [hBary k]
        linarith [hz_nn (spcbVertV k), hz_nn (spcbVertM k), hz_nn (spcbVertI k)]
    have hu_dom : u ∈ stdTetSet3 \ wtOpenHomTet (1 / 4) := by
      rw [hShellDomIff, hMin_eq]
      exact ⟨by linarith, by linarith⟩
    refine ⟨hu_dom, ?_⟩
    let P := spcbPref u
    let w : Fin 4 → ℝ := fun k =>
      z (spcbVertV k) + (1 / 2) * z (spcbVertM k) + (1 / 4) * z (spcbVertI k)
    have hw_nn : ∀ k : Fin 4, 0 ≤ w k := fun k => by
      dsimp [w]; linarith [hz_nn (spcbVertV k), hz_nn (spcbVertM k), hz_nn (spcbVertI k)]
    have hd_eq : ∀ k : Fin 4, spcbBary4 u k - spcbBaryMin u = w k := by
      intro k; rw [hBary k, hMin_eq]; ring
    have d0 := hd_eq 0; have d1 := hd_eq 1; have d2 := hd_eq 2; have d3 := hd_eq 3
    simp only [spcbBary4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at d0 d1 d2 d3
    have hP0 : P 0 = 0 := rfl
    have hP1 : P 1 = w 0 := d0
    have hP2 : P 2 = w 0 + w 1 := by
      change ((1 - u 0 - u 1 - u 2) - spcbBaryMin u) + (u 0 - spcbBaryMin u) = w 0 + w 1
      linarith
    have hP3 : P 3 = w 0 + w 1 + w 2 := by
      change ((1 - u 0 - u 1 - u 2) - spcbBaryMin u) + (u 0 - spcbBaryMin u) + (u 1 - spcbBaryMin u) = _
      linarith
    have hP4 : P 4 = R_of z := by
      change ((1 - u 0 - u 1 - u 2) - spcbBaryMin u) + (u 0 - spcbBaryMin u) +
        (u 1 - spcbBaryMin u) + (u 2 - spcbBaryMin u) = R_of z
      dsimp [w, R_of, S_V, S_M, S_I, spcbVertV, spcbVertM, spcbVertI] at d0 d1 d2 d3 ⊢
      linarith
    have hP_mono : ∀ i j : Fin 5, i ≤ j → P i ≤ P j := by
      have hw0 := hw_nn 0; have hw1 := hw_nn 1; have hw2 := hw_nn 2; have hw3 := hw_nn 3
      have hP4' : P 4 = w 0 + w 1 + w 2 + w 3 := by
        rw [hP4]; dsimp [w, R_of, S_V, S_M, S_I, spcbVertV, spcbVertM, spcbVertI]; ring
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
    have hP_diff : ∀ k : Fin 4, P k.succ - P k.castSucc = w k := by
      intro k
      have hP4' : P 4 = w 0 + w 1 + w 2 + w 3 := by
        rw [hP4]; dsimp [w, R_of, S_V, S_M, S_I, spcbVertV, spcbVertM, spcbVertI]; ring
      fin_cases k
      · change P 1 - P 0 = w 0; linarith
      · change P 2 - P 1 = w 1; linarith
      · change P 3 - P 2 = w 2; linarith
      · change P 4 - P 3 = w 3; linarith
    apply hFin12Ext
    rcases hLayer with ⟨hNoI, p, hpM, hpV⟩ | ⟨hNoV, p, hpI, hpM⟩
    · have hzI : ∀ k : Fin 4, z (spcbVertI k) = 0 := fun k => hNotInZero _ (hNoI k)
      have hSI0 : S_I z = 0 := by
        dsimp [S_I]; have := hzI 0; have := hzI 1; have := hzI 2; have := hzI 3
        dsimp [spcbVertI] at *; linarith
      have hR_s1 : R_of z = (1 + S_V z) / 2 := by dsimp [R_of]; linarith
      let r := P 4
      let C1 := max (0 : ℝ) (2 * r - 1)
      let C2 := min r (max (0 : ℝ) (2 * r - 1 / 2))
      have hr_eq : r = (1 + S_V z) / 2 := by dsimp [r]; rw [hP4, hR_s1]
      have hC1_eq : C1 = S_V z := by
        dsimp [C1]; rw [hr_eq]
        have : 2 * ((1 + S_V z) / 2) - 1 = S_V z := by ring
        rw [this]; exact max_eq_right hSV_nn
      have hC2_eq : C2 = r := by
        dsimp [C2]
        exact min_eq_left (le_trans (by linarith : r ≤ 2 * r - 1 / 2) (le_max_right _ _))
      have hp_cut : P p.castSucc ≤ S_V z ∧ S_V z ≤ P p.succ ∧
          S_V z - P p.castSucc = z (spcbVertV p) ∧
          P p.succ - S_V z = (1 / 2) * z (spcbVertM p) := by
        have hz0 := hz_nn 0; have hz1 := hz_nn 1; have hz2 := hz_nn 2; have hz3 := hz_nn 3
        have hz4 := hz_nn 4; have hz5 := hz_nn 5; have hz6 := hz_nn 6; have hz7 := hz_nn 7
        have hi0 := hzI 0; have hi1 := hzI 1; have hi2 := hzI 2; have hi3 := hzI 3
        fin_cases p
        · have v1 := hNotInZero _ (hpV 1 (by decide))
          have v2 := hNotInZero _ (hpV 2 (by decide))
          have v3 := hNotInZero _ (hpV 3 (by decide))
          change P 0 ≤ S_V z ∧ S_V z ≤ P 1 ∧ S_V z - P 0 = z 0 ∧ P 1 - S_V z = (1 / 2) * z 4
          dsimp [S_V, spcbVertV, spcbVertI] at *; rw [hP0, hP1]; dsimp [w, spcbVertV, spcbVertM, spcbVertI]
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · have m0 := hNotInZero _ (hpM 0 (by decide))
          have v2 := hNotInZero _ (hpV 2 (by decide))
          have v3 := hNotInZero _ (hpV 3 (by decide))
          change P 1 ≤ S_V z ∧ S_V z ≤ P 2 ∧ S_V z - P 1 = z 1 ∧ P 2 - S_V z = (1 / 2) * z 5
          dsimp [S_V, spcbVertV, spcbVertM, spcbVertI] at *; rw [hP1, hP2]; dsimp [w, spcbVertV, spcbVertM, spcbVertI]
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · have m0 := hNotInZero _ (hpM 0 (by decide))
          have m1 := hNotInZero _ (hpM 1 (by decide))
          have v3 := hNotInZero _ (hpV 3 (by decide))
          change P 2 ≤ S_V z ∧ S_V z ≤ P 3 ∧ S_V z - P 2 = z 2 ∧ P 3 - S_V z = (1 / 2) * z 6
          dsimp [S_V, spcbVertV, spcbVertM, spcbVertI] at *; rw [hP2, hP3]; dsimp [w, spcbVertV, spcbVertM, spcbVertI]
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · have m0 := hNotInZero _ (hpM 0 (by decide))
          have m1 := hNotInZero _ (hpM 1 (by decide))
          have m2 := hNotInZero _ (hpM 2 (by decide))
          change P 3 ≤ S_V z ∧ S_V z ≤ P 4 ∧ S_V z - P 3 = z 3 ∧ P 4 - S_V z = (1 / 2) * z 7
          have hP4' : P 4 = w 0 + w 1 + w 2 + w 3 := by
            rw [hP4]; dsimp [w, R_of, S_V, S_M, S_I, spcbVertV, spcbVertM, spcbVertI]; ring
          dsimp [S_V, spcbVertV, spcbVertM, spcbVertI] at *; rw [hP3, hP4']; dsimp [w, spcbVertV, spcbVertM, spcbVertI]
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      intro k
      have eV : spcbPsi12 u (spcbVertV k) = max 0 (min C1 (P k.succ) - max 0 (P k.castSucc)) := (hPsiEval u k).1
      have eM : spcbPsi12 u (spcbVertM k) = 2 * max 0 (min C2 (P k.succ) - max C1 (P k.castSucc)) := (hPsiEval u k).2.1
      have eI : spcbPsi12 u (spcbVertI k) = 4 * max 0 (min r (P k.succ) - max C2 (P k.castSucc)) := (hPsiEval u k).2.2
      have h0C1 : 0 ≤ C1 := by rw [hC1_eq]; exact hSV_nn
      have hC1r : C1 ≤ r := by rw [hC1_eq, hr_eq]; linarith
      have hPk_le : P k.castSucc ≤ P k.succ := hP_mono _ _ (Fin.castSucc_le_succ k)
      have h0Pk : 0 ≤ P k.castSucc := by rw [← hP0]; exact hP_mono 0 _ (Fin.zero_le _)
      have hPkr : P k.succ ≤ r := hP_mono _ 4 (Fin.le_last _)
      have heI' : spcbPsi12 u (spcbVertI k) = z (spcbVertI k) := by
        rw [eI, hC2_eq, hSegClamp le_rfl hPk_le, hzI k]
        dsimp [clamp]
        rw [min_eq_left (le_max_left r _), min_eq_left (le_max_left r _)]; ring
      rcases lt_trichotomy k p with hlt | rfl | hgt
      · have hks_le : k.succ ≤ p.castSucc := by fin_cases k <;> fin_cases p <;> simp at hlt ⊢ <;> omega
        have hP_le_C1 : P k.succ ≤ C1 := by
          rw [hC1_eq]; exact le_trans (hP_mono _ _ hks_le) hp_cut.1
        have hzMk : z (spcbVertM k) = 0 := hNotInZero _ (hpM k hlt)
        have hw_k : P k.succ - P k.castSucc = z (spcbVertV k) := by
          rw [hP_diff k]; dsimp [w]; rw [hzMk, hzI k]; ring
        refine ⟨?_, ?_, heI'⟩
        · rw [eV, hSegClamp h0C1 hPk_le]
          dsimp [clamp]
          rw [max_eq_right (le_trans h0Pk hPk_le), min_eq_right hP_le_C1,
              max_eq_right h0Pk, min_eq_right (le_trans hPk_le hP_le_C1), hw_k]
        · rw [eM, hC2_eq, hSegClamp hC1r hPk_le, hzMk]
          dsimp [clamp]
          rw [max_eq_left hP_le_C1, min_eq_right hC1r,
              max_eq_left (le_trans hPk_le hP_le_C1), min_eq_right hC1r]; ring
      · refine ⟨?_, ?_, heI'⟩
        · rw [eV, hSegClamp h0C1 hPk_le, hC1_eq]
          dsimp [clamp]
          rw [max_eq_right (le_trans h0Pk hPk_le), min_eq_left hp_cut.2.1,
              max_eq_right h0Pk, min_eq_right hp_cut.1, hp_cut.2.2.1]
        · rw [eM, hC2_eq, hSegClamp hC1r hPk_le, hC1_eq]
          dsimp [clamp]
          have hC1r' : S_V z ≤ r := by rw [← hC1_eq]; exact hC1r
          rw [max_eq_right hp_cut.2.1, min_eq_right hPkr,
              max_eq_left hp_cut.1, min_eq_right hC1r', hp_cut.2.2.2]; ring
      · have hps_le : p.succ ≤ k.castSucc := by fin_cases k <;> fin_cases p <;> simp at hgt ⊢ <;> omega
        have hC1_le_P : C1 ≤ P k.castSucc := by
          rw [hC1_eq]; exact le_trans hp_cut.2.1 (hP_mono _ _ hps_le)
        have hzVk : z (spcbVertV k) = 0 := hNotInZero _ (hpV k hgt)
        have hw_k : P k.succ - P k.castSucc = (1 / 2) * z (spcbVertM k) := by
          rw [hP_diff k]; dsimp [w]; rw [hzVk, hzI k]; ring
        refine ⟨?_, ?_, heI'⟩
        · rw [eV, hSegClamp h0C1 hPk_le, hzVk]
          dsimp [clamp]
          rw [max_eq_right (le_trans h0Pk hPk_le), min_eq_left (le_trans hC1_le_P hPk_le),
              max_eq_right h0Pk, min_eq_left hC1_le_P]; ring
        · rw [eM, hC2_eq, hSegClamp hC1r hPk_le]
          dsimp [clamp]
          rw [max_eq_right (le_trans hC1_le_P hPk_le), min_eq_right hPkr,
              max_eq_right hC1_le_P, min_eq_right (le_trans hPk_le hPkr), hw_k]; ring
    · have hzV : ∀ k : Fin 4, z (spcbVertV k) = 0 := fun k => hNotInZero _ (hNoV k)
      have hSV0 : S_V z = 0 := by
        dsimp [S_V]; have := hzV 0; have := hzV 1; have := hzV 2; have := hzV 3
        dsimp [spcbVertV] at *; linarith
      have hR_s2 : R_of z = (1 + S_M z) / 4 := by dsimp [R_of]; linarith
      let r := P 4
      let C1 := max (0 : ℝ) (2 * r - 1)
      let C2 := min r (max (0 : ℝ) (2 * r - 1 / 2))
      have hr_eq : r = (1 + S_M z) / 4 := by dsimp [r]; rw [hP4, hR_s2]
      have hSM_le1 : S_M z ≤ 1 := by linarith
      have hC1_eq : C1 = 0 := by
        dsimp [C1]; rw [hr_eq]; exact max_eq_left (by linarith)
      have hC2_eq : C2 = (1 / 2) * S_M z := by
        dsimp [C2]; rw [hr_eq]
        have h1 : 2 * ((1 + S_M z) / 4) - 1 / 2 = (1 / 2) * S_M z := by ring
        rw [h1, max_eq_right (by linarith), min_eq_right (by linarith)]
      have hp_cut : P p.castSucc ≤ (1 / 2) * S_M z ∧ (1 / 2) * S_M z ≤ P p.succ ∧
          (1 / 2) * S_M z - P p.castSucc = (1 / 2) * z (spcbVertM p) ∧
          P p.succ - (1 / 2) * S_M z = (1 / 4) * z (spcbVertI p) := by
        have hz4 := hz_nn 4; have hz5 := hz_nn 5; have hz6 := hz_nn 6; have hz7 := hz_nn 7
        have hz8 := hz_nn 8; have hz9 := hz_nn 9; have hz10 := hz_nn 10; have hz11 := hz_nn 11
        have hv0 := hzV 0; have hv1 := hzV 1; have hv2 := hzV 2; have hv3 := hzV 3
        fin_cases p
        · have m1 := hNotInZero _ (hpM 1 (by decide))
          have m2 := hNotInZero _ (hpM 2 (by decide))
          have m3 := hNotInZero _ (hpM 3 (by decide))
          change P 0 ≤ (1 / 2) * S_M z ∧ (1 / 2) * S_M z ≤ P 1 ∧
            (1 / 2) * S_M z - P 0 = (1 / 2) * z 4 ∧ P 1 - (1 / 2) * S_M z = (1 / 4) * z 8
          dsimp [S_M, spcbVertV, spcbVertM, spcbVertI] at *; rw [hP0, hP1]; dsimp [w, spcbVertV, spcbVertM, spcbVertI]
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · have i0 := hNotInZero _ (hpI 0 (by decide))
          have m2 := hNotInZero _ (hpM 2 (by decide))
          have m3 := hNotInZero _ (hpM 3 (by decide))
          change P 1 ≤ (1 / 2) * S_M z ∧ (1 / 2) * S_M z ≤ P 2 ∧
            (1 / 2) * S_M z - P 1 = (1 / 2) * z 5 ∧ P 2 - (1 / 2) * S_M z = (1 / 4) * z 9
          dsimp [S_M, spcbVertV, spcbVertM, spcbVertI] at *; rw [hP1, hP2]; dsimp [w, spcbVertV, spcbVertM, spcbVertI]
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · have i0 := hNotInZero _ (hpI 0 (by decide))
          have i1 := hNotInZero _ (hpI 1 (by decide))
          have m3 := hNotInZero _ (hpM 3 (by decide))
          change P 2 ≤ (1 / 2) * S_M z ∧ (1 / 2) * S_M z ≤ P 3 ∧
            (1 / 2) * S_M z - P 2 = (1 / 2) * z 6 ∧ P 3 - (1 / 2) * S_M z = (1 / 4) * z 10
          dsimp [S_M, spcbVertV, spcbVertM, spcbVertI] at *; rw [hP2, hP3]; dsimp [w, spcbVertV, spcbVertM, spcbVertI]
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · have i0 := hNotInZero _ (hpI 0 (by decide))
          have i1 := hNotInZero _ (hpI 1 (by decide))
          have i2 := hNotInZero _ (hpI 2 (by decide))
          change P 3 ≤ (1 / 2) * S_M z ∧ (1 / 2) * S_M z ≤ P 4 ∧
            (1 / 2) * S_M z - P 3 = (1 / 2) * z 7 ∧ P 4 - (1 / 2) * S_M z = (1 / 4) * z 11
          have hP4' : P 4 = w 0 + w 1 + w 2 + w 3 := by
            rw [hP4]; dsimp [w, R_of, S_V, S_M, S_I, spcbVertV, spcbVertM, spcbVertI]; ring
          dsimp [S_M, spcbVertV, spcbVertM, spcbVertI] at *; rw [hP3, hP4']; dsimp [w, spcbVertV, spcbVertM, spcbVertI]
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      intro k
      have eV : spcbPsi12 u (spcbVertV k) = max 0 (min C1 (P k.succ) - max 0 (P k.castSucc)) := (hPsiEval u k).1
      have eM : spcbPsi12 u (spcbVertM k) = 2 * max 0 (min C2 (P k.succ) - max C1 (P k.castSucc)) := (hPsiEval u k).2.1
      have eI : spcbPsi12 u (spcbVertI k) = 4 * max 0 (min r (P k.succ) - max C2 (P k.castSucc)) := (hPsiEval u k).2.2
      have h0C2 : 0 ≤ C2 := by rw [hC2_eq]; linarith
      have hC2r : C2 ≤ r := by rw [hC2_eq, hr_eq]; linarith
      have hPk_le : P k.castSucc ≤ P k.succ := hP_mono _ _ (Fin.castSucc_le_succ k)
      have h0Pk : 0 ≤ P k.castSucc := by rw [← hP0]; exact hP_mono 0 _ (Fin.zero_le _)
      have hPkr : P k.succ ≤ r := hP_mono _ 4 (Fin.le_last _)
      have heV' : spcbPsi12 u (spcbVertV k) = z (spcbVertV k) := by
        rw [eV, hC1_eq, hSegClamp le_rfl hPk_le, hzV k]
        dsimp [clamp]
        rw [max_eq_right (le_trans h0Pk hPk_le), min_eq_left (le_trans h0Pk hPk_le),
            max_eq_right h0Pk, min_eq_left h0Pk]; ring
      rcases lt_trichotomy k p with hlt | rfl | hgt
      · have hks_le : k.succ ≤ p.castSucc := by fin_cases k <;> fin_cases p <;> simp at hlt ⊢ <;> omega
        have hP_le_C2 : P k.succ ≤ C2 := by
          rw [hC2_eq]; exact le_trans (hP_mono _ _ hks_le) hp_cut.1
        have hzIk : z (spcbVertI k) = 0 := hNotInZero _ (hpI k hlt)
        have hw_k : P k.succ - P k.castSucc = (1 / 2) * z (spcbVertM k) := by
          rw [hP_diff k]; dsimp [w]; rw [hzV k, hzIk]; ring
        refine ⟨heV', ?_, ?_⟩
        · rw [eM, hC1_eq, hSegClamp h0C2 hPk_le]
          dsimp [clamp]
          rw [max_eq_right (le_trans h0Pk hPk_le), min_eq_right hP_le_C2,
              max_eq_right h0Pk, min_eq_right (le_trans hPk_le hP_le_C2), hw_k]; ring
        · rw [eI, hSegClamp hC2r hPk_le, hzIk]
          dsimp [clamp]
          rw [max_eq_left hP_le_C2, min_eq_right hC2r,
              max_eq_left (le_trans hPk_le hP_le_C2), min_eq_right hC2r]; ring
      · refine ⟨heV', ?_, ?_⟩
        · rw [eM, hC1_eq, hSegClamp h0C2 hPk_le, hC2_eq]
          dsimp [clamp]
          rw [max_eq_right (le_trans h0Pk hPk_le), min_eq_left hp_cut.2.1,
              max_eq_right h0Pk, min_eq_right hp_cut.1, hp_cut.2.2.1]; ring
        · rw [eI, hSegClamp hC2r hPk_le, hC2_eq]
          dsimp [clamp]
          have hC2r' : (1 / 2) * S_M z ≤ r := by rw [← hC2_eq]; exact hC2r
          rw [max_eq_right hp_cut.2.1, min_eq_right hPkr,
              max_eq_left hp_cut.1, min_eq_right hC2r', hp_cut.2.2.2]; ring
      · have hps_le : p.succ ≤ k.castSucc := by fin_cases k <;> fin_cases p <;> simp at hgt ⊢ <;> omega
        have hC2_le_P : C2 ≤ P k.castSucc := by
          rw [hC2_eq]; exact le_trans hp_cut.2.1 (hP_mono _ _ hps_le)
        have hzMk : z (spcbVertM k) = 0 := hNotInZero _ (hpM k hgt)
        have hw_k : P k.succ - P k.castSucc = (1 / 4) * z (spcbVertI k) := by
          rw [hP_diff k]; dsimp [w]; rw [hzV k, hzMk]; ring
        refine ⟨heV', ?_, ?_⟩
        · rw [eM, hC1_eq, hSegClamp h0C2 hPk_le, hzMk]
          dsimp [clamp]
          rw [max_eq_right (le_trans h0Pk hPk_le), min_eq_left (le_trans hC2_le_P hPk_le),
              max_eq_right h0Pk, min_eq_left hC2_le_P]; ring
        · rw [eI, hSegClamp hC2r hPk_le]
          dsimp [clamp]
          rw [max_eq_right (le_trans hC2_le_P hPk_le), min_eq_right hPkr,
              max_eq_right hC2_le_P, min_eq_right (le_trans hPk_le hPkr), hw_k]; ring

  have hShellInv : ∀ u ∈ stdTetSet3 \ wtOpenHomTet (1 / 4),
      spcbPsi12 u ∈ spcbShellCarrier12 ∧ spcbGeom12 (spcbPsi12 u) = u := by
    intro u hu
    obtain ⟨hμ_lo, hμ_hi⟩ := (hShellDomIff u).mp hu
    let μ := spcbBaryMin u
    let P := spcbPref u
    let r := P 4
    let C1 := max (0 : ℝ) (2 * r - 1)
    let C2 := min r (max (0 : ℝ) (2 * r - 1 / 2))
    let z := spcbPsi12 u
    have hd_nn : ∀ k : Fin 4, 0 ≤ spcbBary4 u k - μ := fun k =>
      sub_nonneg.mpr ((hLeBaryMin u μ).mp le_rfl k)
    have hP0 : P 0 = 0 := rfl
    have hP_diff : ∀ k : Fin 4, P k.succ - P k.castSucc = spcbBary4 u k - μ := by
      intro k
      fin_cases k <;> simp [P, spcbPref, μ, spcbBary4] <;> ring
    have hr_eq : r = 1 - 4 * μ := by
      change ((1 - u 0 - u 1 - u 2) - μ) + (u 0 - μ) + (u 1 - μ) + (u 2 - μ) = 1 - 4 * μ
      ring
    have hr_lo : 1 / 4 ≤ r := by rw [hr_eq]; linarith
    have hr_hi : r ≤ 1 := by rw [hr_eq]; linarith
    have hP_mono : ∀ i j : Fin 5, i ≤ j → P i ≤ P j := by
      have d0 := hd_nn 0; have d1 := hd_nn 1; have d2 := hd_nn 2; have d3 := hd_nn 3
      simp only [spcbBary4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at d0 d1 d2 d3
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [P, spcbPref] at hij ⊢ <;> linarith
    have h0C1 : 0 ≤ C1 := le_max_left _ _
    have hC1C2 : C1 ≤ C2 :=
      le_min (max_le (by linarith) (by linarith)) (max_le_max le_rfl (by linarith))
    have hC2r : C2 ≤ r := min_le_left _ _
    have hz_nn : ∀ v : Fin 12, 0 ≤ z v := by
      intro v; fin_cases v <;> dsimp [z, spcbPsi12] <;> positivity
    have hTelescope4 : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ r →
        max 0 (min b (P 1) - max a (P 0)) +
        max 0 (min b (P 2) - max a (P 1)) +
        max 0 (min b (P 3) - max a (P 2)) +
        max 0 (min b (P 4) - max a (P 3)) = b - a := by
      intro a b h0a hab hbr
      rw [hSegClamp hab (hP_mono 0 1 (by decide)),
          hSegClamp hab (hP_mono 1 2 (by decide)),
          hSegClamp hab (hP_mono 2 3 (by decide)),
          hSegClamp hab (hP_mono 3 4 (by decide))]
      have hc0 : clamp a b (P 0) = a := by
        dsimp [clamp]; rw [hP0, max_eq_left h0a, min_eq_right hab]
      have hc4 : clamp a b (P 4) = b := by
        dsimp [clamp]; rw [show P 4 = r from rfl, max_eq_right (le_trans hab hbr), min_eq_left hbr]
      linarith
    have hSV_eq : S_V z = C1 := by
      change max 0 (min C1 (P 1) - max 0 (P 0)) + max 0 (min C1 (P 2) - max 0 (P 1)) +
        max 0 (min C1 (P 3) - max 0 (P 2)) + max 0 (min C1 (P 4) - max 0 (P 3)) = C1
      rw [hTelescope4 le_rfl h0C1 (le_trans hC1C2 hC2r)]; ring
    have hSM_eq : S_M z = 2 * (C2 - C1) := by
      change 2 * max 0 (min C2 (P 1) - max C1 (P 0)) + 2 * max 0 (min C2 (P 2) - max C1 (P 1)) +
        2 * max 0 (min C2 (P 3) - max C1 (P 2)) + 2 * max 0 (min C2 (P 4) - max C1 (P 3)) = 2 * (C2 - C1)
      linarith [hTelescope4 h0C1 hC1C2 hC2r]
    have hSI_eq : S_I z = 4 * (r - C2) := by
      change 4 * max 0 (min r (P 1) - max C2 (P 0)) + 4 * max 0 (min r (P 2) - max C2 (P 1)) +
        4 * max 0 (min r (P 3) - max C2 (P 2)) + 4 * max 0 (min r (P 4) - max C2 (P 3)) = 4 * (r - C2)
      linarith [hTelescope4 (le_trans h0C1 hC1C2) hC2r le_rfl]
    have hz_sum : ∑ v : Fin 12, z v = 1 := by
      rw [hSum12R]
      have htot : z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 + z 7 + z 8 + z 9 + z 10 + z 11 =
          S_V z + S_M z + S_I z := by dsimp [S_V, S_M, S_I]; ring
      rw [htot, hSV_eq, hSM_eq, hSI_eq]
      rcases le_total r (1 / 2) with hr_le | hr_ge
      · have hC1_0 : C1 = 0 := max_eq_left (by linarith)
        have hC2_v : C2 = 2 * r - 1 / 2 := by
          dsimp [C2]; rw [max_eq_right (by linarith), min_eq_right (by linarith)]
        linarith
      · have hC1_v : C1 = 2 * r - 1 := max_eq_right (by linarith)
        have hC2_v : C2 = r := min_eq_left (le_trans (by linarith : r ≤ 2 * r - 1 / 2) (le_max_right _ _))
        linarith
    have hR_eq : R_of z = r := by
      dsimp [R_of]; rw [hSV_eq, hSM_eq, hSI_eq]; ring
    have hVertSum : ∀ k : Fin 4,
        z (spcbVertV k) + (1 / 2) * z (spcbVertM k) + (1 / 4) * z (spcbVertI k) =
          spcbBary4 u k - μ := by
      intro k
      have eV : z (spcbVertV k) = max 0 (min C1 (P k.succ) - max 0 (P k.castSucc)) := (hPsiEval u k).1
      have eM : z (spcbVertM k) = 2 * max 0 (min C2 (P k.succ) - max C1 (P k.castSucc)) := (hPsiEval u k).2.1
      have eI : z (spcbVertI k) = 4 * max 0 (min r (P k.succ) - max C2 (P k.castSucc)) := (hPsiEval u k).2.2
      have hPk_le : P k.castSucc ≤ P k.succ := hP_mono _ _ (Fin.castSucc_le_succ k)
      have h0Pk : 0 ≤ P k.castSucc := by rw [← hP0]; exact hP_mono 0 _ (Fin.zero_le _)
      have hPkr : P k.succ ≤ r := hP_mono _ 4 (Fin.le_last _)
      rw [eV, eM, eI, hSegClamp h0C1 hPk_le, hSegClamp hC1C2 hPk_le, hSegClamp hC2r hPk_le]
      have hq := hClamp3Sum h0C1 hC1C2 hC2r (le_trans h0Pk hPk_le) hPkr
      have hp := hClamp3Sum h0C1 hC1C2 hC2r h0Pk (le_trans hPk_le hPkr)
      linarith [hP_diff k]
    have hGeomEq : spcbGeom12 z = u := by
      have hBary := hMasterBary z hz_sum
      have hCoord : ∀ k : Fin 4, spcbBary4 (spcbGeom12 z) k = spcbBary4 u k := by
        intro k
        rw [hBary k, hR_eq, hr_eq, hVertSum k]; ring
      ext i
      fin_cases i
      · exact hCoord 1
      · exact hCoord 2
      · exact hCoord 3
    obtain ⟨m, hm_eq⟩ := hExistsMinIdx u
    have hPm_eq : P m.succ = P m.castSucc := by
      have := hP_diff m; rw [hm_eq] at this; dsimp [μ] at this; linarith
    have hz_m : z (spcbVertV m) = 0 ∧ z (spcbVertM m) = 0 ∧ z (spcbVertI m) = 0 := by
      have eV : z (spcbVertV m) = max 0 (min C1 (P m.succ) - max 0 (P m.castSucc)) := (hPsiEval u m).1
      have eM : z (spcbVertM m) = 2 * max 0 (min C2 (P m.succ) - max C1 (P m.castSucc)) := (hPsiEval u m).2.1
      have eI : z (spcbVertI m) = 4 * max 0 (min r (P m.succ) - max C2 (P m.castSucc)) := (hPsiEval u m).2.2
      rw [eV, eM, eI, hSegClamp h0C1 (le_of_eq hPm_eq.symm),
          hSegClamp hC1C2 (le_of_eq hPm_eq.symm), hSegClamp hC2r (le_of_eq hPm_eq.symm), hPm_eq]
      exact ⟨by ring, by ring, by ring⟩
    have hFindPivot : ∀ C : ℝ, 0 ≤ C → C ≤ r →
        ∃ p : Fin 4, p ≠ m ∧ P p.castSucc ≤ C ∧ C ≤ P p.succ := by
      intro C h0C hCr
      have hex_q : ∃ q : Fin 4, P q.castSucc ≤ C ∧ C ≤ P q.succ := by
        by_cases h1 : C ≤ P 1
        · exact ⟨0, by rw [show P (0 : Fin 4).castSucc = P 0 from rfl, hP0]; exact h0C, h1⟩
        · by_cases h2 : C ≤ P 2
          · exact ⟨1, le_of_not_ge h1, h2⟩
          · by_cases h3 : C ≤ P 3
            · exact ⟨2, le_of_not_ge h2, h3⟩
            · exact ⟨3, le_of_not_ge h3, hCr⟩
      obtain ⟨q, hq_lo, hq_hi⟩ := hex_q
      by_cases hqm : q = m
      · subst hqm
        have hC_eq : C = P q.castSucc := le_antisymm (by rw [← hPm_eq]; exact hq_hi) hq_lo
        fin_cases q
        · refine ⟨1, by decide, ?_, ?_⟩
          · rw [hC_eq, ← hPm_eq]; rfl
          · rw [hC_eq, ← hPm_eq]; exact hP_mono 1 2 (by decide)
        · refine ⟨2, by decide, ?_, ?_⟩
          · rw [hC_eq, ← hPm_eq]; rfl
          · rw [hC_eq, ← hPm_eq]; exact hP_mono 2 3 (by decide)
        · refine ⟨3, by decide, ?_, ?_⟩
          · rw [hC_eq, ← hPm_eq]; rfl
          · rw [hC_eq, ← hPm_eq]; exact hP_mono 3 4 (by decide)
        · refine ⟨2, by decide, ?_, ?_⟩
          · rw [hC_eq]; exact hP_mono 2 3 (by decide)
          · rw [hC_eq]; rfl
      · exact ⟨q, hqm, hq_lo, hq_hi⟩
    have hz_supp : z ∈ spcbShellCarrier12 := by
      rcases le_total (1 / 2) r with hr_ge | hr_le
      · have hC2_r : C2 = r :=
          min_eq_left (le_trans (by linarith : r ≤ 2 * r - 1 / 2) (le_max_right _ _))
        obtain ⟨p, hpm, hp_lo, hp_hi⟩ := hFindPivot C1 h0C1 (le_trans hC1C2 hC2r)
        obtain ⟨τ, hτ, hτ_cov⟩ := hM_find_s1 m p hpm
        refine ⟨τ, hτ, hz_nn, hz_sum, ?_⟩
        intro v hv_out
        have hv_f : spcbInTet τ v = false := by
          cases h : spcbInTet τ v
          · rfl
          · exact absurd ((hInTet_iff τ v).mp h) hv_out
        rcases hτ_cov v hv_f with rfl | rfl | rfl | ⟨k, rfl⟩ | ⟨k, hkp, rfl⟩ | ⟨k, hpk, rfl⟩
        · exact hz_m.1
        · exact hz_m.2.1
        · exact hz_m.2.2
        · have eI : z (spcbVertI k) = 4 * max 0 (min r (P k.succ) - max C2 (P k.castSucc)) := (hPsiEval u k).2.2
          have hPk_le : P k.castSucc ≤ P k.succ := hP_mono _ _ (Fin.castSucc_le_succ k)
          rw [eI, hC2_r, hSegClamp le_rfl hPk_le]
          dsimp [clamp]
          rw [min_eq_left (le_max_left r _), min_eq_left (le_max_left r _)]; ring
        · have eM : z (spcbVertM k) = 2 * max 0 (min C2 (P k.succ) - max C1 (P k.castSucc)) := (hPsiEval u k).2.1
          have hks_le : k.succ ≤ p.castSucc := by fin_cases k <;> fin_cases p <;> simp at hkp ⊢ <;> omega
          have hP_le : P k.succ ≤ C1 := le_trans (hP_mono _ _ hks_le) hp_lo
          have hPk_le : P k.castSucc ≤ P k.succ := hP_mono _ _ (Fin.castSucc_le_succ k)
          rw [eM, hSegClamp hC1C2 hPk_le]
          dsimp [clamp]
          rw [max_eq_left hP_le, min_eq_right hC1C2,
              max_eq_left (le_trans hPk_le hP_le), min_eq_right hC1C2]; ring
        · have eV : z (spcbVertV k) = max 0 (min C1 (P k.succ) - max 0 (P k.castSucc)) := (hPsiEval u k).1
          have hps_le : p.succ ≤ k.castSucc := by fin_cases k <;> fin_cases p <;> simp at hpk ⊢ <;> omega
          have hC1_le : C1 ≤ P k.castSucc := le_trans hp_hi (hP_mono _ _ hps_le)
          have hPk_le : P k.castSucc ≤ P k.succ := hP_mono _ _ (Fin.castSucc_le_succ k)
          have h0Pk : 0 ≤ P k.castSucc := by rw [← hP0]; exact hP_mono 0 _ (Fin.zero_le _)
          rw [eV, hSegClamp h0C1 hPk_le]
          dsimp [clamp]
          rw [max_eq_right (le_trans h0Pk hPk_le), min_eq_left (le_trans hC1_le hPk_le),
              max_eq_right h0Pk, min_eq_left hC1_le]; ring
      · have hC1_0 : C1 = 0 := max_eq_left (by linarith)
        obtain ⟨p, hpm, hp_lo, hp_hi⟩ := hFindPivot C2 (le_trans h0C1 hC1C2) hC2r
        obtain ⟨τ, hτ, hτ_cov⟩ := hM_find_s2 m p hpm
        refine ⟨τ, hτ, hz_nn, hz_sum, ?_⟩
        intro v hv_out
        have hv_f : spcbInTet τ v = false := by
          cases h : spcbInTet τ v
          · rfl
          · exact absurd ((hInTet_iff τ v).mp h) hv_out
        rcases hτ_cov v hv_f with rfl | rfl | rfl | ⟨k, rfl⟩ | ⟨k, hkp, rfl⟩ | ⟨k, hpk, rfl⟩
        · exact hz_m.1
        · exact hz_m.2.1
        · exact hz_m.2.2
        · have eV : z (spcbVertV k) = max 0 (min C1 (P k.succ) - max 0 (P k.castSucc)) := (hPsiEval u k).1
          have hPk_le : P k.castSucc ≤ P k.succ := hP_mono _ _ (Fin.castSucc_le_succ k)
          have h0Pk : 0 ≤ P k.castSucc := by rw [← hP0]; exact hP_mono 0 _ (Fin.zero_le _)
          rw [eV, hC1_0, hSegClamp le_rfl hPk_le]
          dsimp [clamp]
          rw [max_eq_right (le_trans h0Pk hPk_le), min_eq_left (le_trans h0Pk hPk_le),
              max_eq_right h0Pk, min_eq_left h0Pk]; ring
        · have eI : z (spcbVertI k) = 4 * max 0 (min r (P k.succ) - max C2 (P k.castSucc)) := (hPsiEval u k).2.2
          have hks_le : k.succ ≤ p.castSucc := by fin_cases k <;> fin_cases p <;> simp at hkp ⊢ <;> omega
          have hP_le : P k.succ ≤ C2 := le_trans (hP_mono _ _ hks_le) hp_lo
          have hPk_le : P k.castSucc ≤ P k.succ := hP_mono _ _ (Fin.castSucc_le_succ k)
          rw [eI, hSegClamp hC2r hPk_le]
          dsimp [clamp]
          rw [max_eq_left hP_le, min_eq_right hC2r,
              max_eq_left (le_trans hPk_le hP_le), min_eq_right hC2r]; ring
        · have eM : z (spcbVertM k) = 2 * max 0 (min C2 (P k.succ) - max C1 (P k.castSucc)) := (hPsiEval u k).2.1
          have hps_le : p.succ ≤ k.castSucc := by fin_cases k <;> fin_cases p <;> simp at hpk ⊢ <;> omega
          have hC2_le : C2 ≤ P k.castSucc := le_trans hp_hi (hP_mono _ _ hps_le)
          have hPk_le : P k.castSucc ≤ P k.succ := hP_mono _ _ (Fin.castSucc_le_succ k)
          have h0Pk : 0 ≤ P k.castSucc := by rw [← hP0]; exact hP_mono 0 _ (Fin.zero_le _)
          rw [eM, hC1_0, hSegClamp (by linarith : (0 : ℝ) ≤ C2) hPk_le]
          dsimp [clamp]
          rw [max_eq_right (le_trans h0Pk hPk_le), min_eq_left (le_trans hC2_le hPk_le),
              max_eq_right h0Pk, min_eq_left hC2_le]; ring
    exact ⟨hz_supp, hGeomEq⟩

  have hShellOuter : ∀ z ∈ spcbShellCarrier12, spcbBaryMin (spcbGeom12 z) = 0 →
      (∀ v : Fin 12, 4 ≤ v.val → z v = 0) ∧
      (∀ j : Fin 4, z (spcbVertV j) = spcbBary4 (spcbGeom12 z) j) := by
    intro z hz hmin0
    obtain ⟨_, hz_eq⟩ := hShellFwd z hz
    let u := spcbGeom12 z
    have hmin0' : spcbBaryMin u = 0 := hmin0
    have hr1 : (spcbPref u) 4 = 1 := by
      change ((1 - u 0 - u 1 - u 2) - spcbBaryMin u) + (u 0 - spcbBaryMin u) +
        (u 1 - spcbBaryMin u) + (u 2 - spcbBaryMin u) = 1
      rw [hmin0']; ring
    have hd_nn : ∀ k : Fin 4, 0 ≤ spcbBary4 u k := fun k =>
      (hLeBaryMin u 0).mp (by rw [hmin0']) k
    have hP_mono : ∀ i j : Fin 5, i ≤ j → (spcbPref u) i ≤ (spcbPref u) j := by
      have d0 := hd_nn 0; have d1 := hd_nn 1; have d2 := hd_nn 2; have d3 := hd_nn 3
      simp only [spcbBary4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at d0 d1 d2 d3
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [spcbPref, hmin0'] at hij ⊢ <;> linarith
    have hP_diff0 : ∀ j : Fin 4, (spcbPref u) j.succ - (spcbPref u) j.castSucc = spcbBary4 u j := by
      intro j
      fin_cases j <;> simp [spcbPref, hmin0', spcbBary4] <;> ring
    have hC1_1 : max (0 : ℝ) (2 * (spcbPref u) 4 - 1) = 1 := by rw [hr1]; norm_num
    have hC2_1 : min ((spcbPref u) 4) (max (0 : ℝ) (2 * (spcbPref u) 4 - 1 / 2)) = 1 := by
      rw [hr1]; norm_num
    refine ⟨?_, ?_⟩
    · have hMI : ∀ k : Fin 4, spcbPsi12 u (spcbVertM k) = 0 ∧ spcbPsi12 u (spcbVertI k) = 0 := by
        intro k
        obtain ⟨_, eM, eI⟩ := hPsiEval u k
        have hPk_le : (spcbPref u) k.castSucc ≤ (spcbPref u) k.succ := hP_mono _ _ (Fin.castSucc_le_succ k)
        refine ⟨?_, ?_⟩
        · rw [eM, hC1_1, hC2_1, hSegClamp le_rfl hPk_le]
          dsimp [clamp]
          rw [min_eq_left (le_max_left 1 _), min_eq_left (le_max_left 1 _)]; ring
        · rw [eI, hC2_1, hr1, hSegClamp le_rfl hPk_le]
          dsimp [clamp]
          rw [min_eq_left (le_max_left 1 _), min_eq_left (le_max_left 1 _)]; ring
      intro v hv4
      rw [← hz_eq]
      revert hv4
      fin_cases v
      · intro h; simp at h
      · intro h; simp at h
      · intro h; simp at h
      · intro h; simp at h
      · intro _; exact (hMI 0).1
      · intro _; exact (hMI 1).1
      · intro _; exact (hMI 2).1
      · intro _; exact (hMI 3).1
      · intro _; exact (hMI 0).2
      · intro _; exact (hMI 1).2
      · intro _; exact (hMI 2).2
      · intro _; exact (hMI 3).2
    · intro j
      have hj_psi : spcbPsi12 u (spcbVertV j) = spcbBary4 u j := by
        obtain ⟨eV, _, _⟩ := hPsiEval u j
        have hPk_le : (spcbPref u) j.castSucc ≤ (spcbPref u) j.succ := hP_mono _ _ (Fin.castSucc_le_succ j)
        have h0Pk : 0 ≤ (spcbPref u) j.castSucc := by
          have h0 : (spcbPref u) 0 = 0 := rfl
          rw [← h0]; exact hP_mono 0 _ (Fin.zero_le _)
        have hPk1 : (spcbPref u) j.succ ≤ 1 := by rw [← hr1]; exact hP_mono _ 4 (Fin.le_last _)
        rw [eV, hC1_1, hSegClamp (by norm_num : (0 : ℝ) ≤ 1) hPk_le]
        dsimp [clamp]
        rw [max_eq_right (le_trans h0Pk hPk_le), min_eq_right hPk1,
            max_eq_right h0Pk, min_eq_right (le_trans hPk_le hPk1), hP_diff0 j]
      exact (congrFun hz_eq (spcbVertV j)).symm.trans hj_psi

  have hInnerBdryImg : spcbGeom12 '' spcbInnerBdryCarrier12 = wtBdryHomTet (1 / 4) := by
    ext u
    rw [hBdryHomIff]
    constructor
    · rintro ⟨z, ⟨j, hz_nn, hz_sum, hz_out⟩, rfl⟩
      have hzV : ∀ k : Fin 4, z (spcbVertV k) = 0 := fun k => by
        apply hz_out; fin_cases k <;> fin_cases j <;> decide
      have hzM : ∀ k : Fin 4, z (spcbVertM k) = 0 := fun k => by
        apply hz_out; fin_cases k <;> fin_cases j <;> decide
      have hzIj : z (spcbVertI j) = 0 := hz_out _ (Finset.notMem_erase _ _)
      have hSV0 : S_V z = 0 := by
        dsimp [S_V]; have := hzV 0; have := hzV 1; have := hzV 2; have := hzV 3
        dsimp [spcbVertV] at *; linarith
      have hSM0 : S_M z = 0 := by
        dsimp [S_M]; have := hzM 0; have := hzM 1; have := hzM 2; have := hzM 3
        dsimp [spcbVertM] at *; linarith
      have hSI1 : S_I z = 1 := by
        have htot : S_V z + S_M z + S_I z = 1 := by
          dsimp [S_V, S_M, S_I]; rw [← hz_sum, hSum12R]; ring
        linarith
      have hR14 : R_of z = 1 / 4 := by dsimp [R_of]; linarith
      have hBary := hMasterBary z hz_sum
      apply le_antisymm
      · have hle : spcbBaryMin (spcbGeom12 z) ≤ spcbBary4 (spcbGeom12 z) j :=
          (hLeBaryMin (spcbGeom12 z) _).mp le_rfl j
        rw [hBary j, hR14, hzV j, hzM j, hzIj] at hle; linarith
      · rw [hLeBaryMin]
        intro k
        rw [hBary k, hR14, hzV k, hzM k]
        linarith [hz_nn (spcbVertI k)]
    · intro hmin316
      have hu_dom : u ∈ stdTetSet3 \ wtOpenHomTet (1 / 4) := by
        rw [hShellDomIff, hmin316]; exact ⟨by norm_num, le_rfl⟩
      obtain ⟨⟨_, _, hz_nn, hz_sum, _⟩, hz_geom⟩ := hShellInv u hu_dom
      obtain ⟨j, hj_eq⟩ := hExistsMinIdx u
      refine ⟨spcbPsi12 u, ⟨j, hz_nn, hz_sum, ?_⟩, hz_geom⟩
      have hr14 : (spcbPref u) 4 = 1 / 4 := by
        change ((1 - u 0 - u 1 - u 2) - spcbBaryMin u) + (u 0 - spcbBaryMin u) +
          (u 1 - spcbBaryMin u) + (u 2 - spcbBaryMin u) = 1 / 4
        rw [hmin316]; ring
      have hC1_0 : max (0 : ℝ) (2 * (spcbPref u) 4 - 1) = 0 := by rw [hr14]; norm_num
      have hC2_0 : min ((spcbPref u) 4) (max (0 : ℝ) (2 * (spcbPref u) 4 - 1 / 2)) = 0 := by
        rw [hr14]; norm_num
      have hd_nn : ∀ k : Fin 4, 0 ≤ spcbBary4 u k - spcbBaryMin u := fun k =>
        sub_nonneg.mpr ((hLeBaryMin u _).mp le_rfl k)
      have hP_mono : ∀ a b : Fin 5, a ≤ b → (spcbPref u) a ≤ (spcbPref u) b := by
        have d0 := hd_nn 0; have d1 := hd_nn 1; have d2 := hd_nn 2; have d3 := hd_nn 3
        simp only [spcbBary4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at d0 d1 d2 d3
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp [spcbPref] at hab ⊢ <;> linarith
      have hzVM : ∀ k : Fin 4, spcbPsi12 u (spcbVertV k) = 0 ∧ spcbPsi12 u (spcbVertM k) = 0 := by
        intro k
        obtain ⟨eV, eM, _⟩ := hPsiEval u k
        have hPk_le : (spcbPref u) k.castSucc ≤ (spcbPref u) k.succ := hP_mono _ _ (Fin.castSucc_le_succ k)
        have h0Pk : 0 ≤ (spcbPref u) k.castSucc := by
          have h0 : (spcbPref u) 0 = 0 := rfl
          rw [← h0]; exact hP_mono 0 _ (Fin.zero_le _)
        refine ⟨?_, ?_⟩
        · rw [eV, hC1_0, hSegClamp le_rfl hPk_le]
          dsimp [clamp]
          rw [max_eq_right (le_trans h0Pk hPk_le), min_eq_left (le_trans h0Pk hPk_le),
              max_eq_right h0Pk, min_eq_left h0Pk]; ring
        · rw [eM, hC1_0, hC2_0, hSegClamp le_rfl hPk_le]
          dsimp [clamp]
          rw [max_eq_right (le_trans h0Pk hPk_le), min_eq_left (le_trans h0Pk hPk_le),
              max_eq_right h0Pk, min_eq_left h0Pk]; ring
      have hzIj : spcbPsi12 u (spcbVertI j) = 0 := by
        obtain ⟨_, _, eI⟩ := hPsiEval u j
        have hPj_eq : (spcbPref u) j.succ = (spcbPref u) j.castSucc := by
          have hdiff : (spcbPref u) j.succ - (spcbPref u) j.castSucc = spcbBary4 u j - spcbBaryMin u := by
            fin_cases j <;> simp [spcbPref, spcbBary4] <;> ring
          rw [hj_eq] at hdiff; linarith
        rw [eI, hC2_0, hr14, hSegClamp (by norm_num : (0 : ℝ) ≤ 1 / 4) (le_of_eq hPj_eq.symm), hPj_eq]
        ring
      have hInSupp : ∀ v : Fin 12, v ∉ spcbInnerFace12 j →
          (∃ k : Fin 4, v = spcbVertV k) ∨ (∃ k : Fin 4, v = spcbVertM k) ∨ v = spcbVertI j := by
        fin_cases j <;> decide
      intro v hv
      rcases hInSupp v hv with ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
      · exact (hzVM k).1
      · exact (hzVM k).2
      · exact hzIj

  
  
  
  have hPushApply : ∀ {a b : ℕ} (φ : Fin a → Fin b) (hφ : Function.Injective φ)
      (z : Fin a → ℝ) (i : Fin a), (pbtcPushLinear φ z) (φ i) = z i := by
    intro a b φ hφ z i
    change (∑ k : Fin a, z k • Pi.single (φ k) (1 : ℝ)) (φ i) = z i
    simp [Finset.sum_apply, Pi.single_apply, hφ.eq_iff]

  have hPushOut : ∀ {a b : ℕ} (φ : Fin a → Fin b) (z : Fin a → ℝ) (y : Fin b),
      (∀ i : Fin a, y ≠ φ i) → (pbtcPushLinear φ z) y = 0 := by
    intro a b φ z y hy
    change (∑ k : Fin a, z k • Pi.single (φ k) (1 : ℝ)) y = 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun k _ => by rw [Pi.single_eq_of_ne (hy k), mul_zero]

  have hPushSum : ∀ {a b : ℕ} (φ : Fin a → Fin b) (z : Fin a → ℝ),
      ∑ y : Fin b, (pbtcPushLinear φ z) y = ∑ i : Fin a, z i := by
    intro a b φ z
    change ∑ y : Fin b, (∑ i : Fin a, z i • Pi.single (φ i) (1 : ℝ)) y = _
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, Fintype.sum_pi_single', mul_one]

  have hPushSimp : ∀ {a b : ℕ} (φ : Fin a → Fin b) (hφ : Function.Injective φ)
      (s : Finset (Fin a)),
      zhSimplexCarrier b (s.image φ) = pbtcPushLinear φ '' zhSimplexCarrier a s := by
    intro a b φ hφ s
    ext x
    constructor
    · rintro ⟨hx_nn, hx_sum, hx_out⟩
      let z : Fin a → ℝ := fun i => x (φ i)
      have hzx : pbtcPushLinear φ z = x := by
        funext y
        by_cases hy : ∃ i : Fin a, y = φ i
        · rcases hy with ⟨i, rfl⟩
          exact hPushApply φ hφ z i
        · have hy' : ∀ i : Fin a, y ≠ φ i := fun i hi => hy ⟨i, hi⟩
          rw [hPushOut φ z y hy']
          exact (hx_out y fun hm => by
            rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩
            exact hy ⟨i, rfl⟩).symm
      refine ⟨z, ⟨fun i => hx_nn (φ i), ?_, ?_⟩, hzx⟩
      · rw [← hPushSum φ z, hzx, hx_sum]
      · intro i hi
        exact hx_out (φ i) fun hm => by
          rcases Finset.mem_image.mp hm with ⟨k, hk, hkeq⟩
          exact hi (hφ hkeq ▸ hk)
    · rintro ⟨z, ⟨hz_nn, hz_sum, hz_out⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · intro y
        by_cases hy : ∃ i : Fin a, y = φ i
        · rcases hy with ⟨i, rfl⟩; rw [hPushApply φ hφ z i]; exact hz_nn i
        · rw [hPushOut φ z y (fun i hi => hy ⟨i, hi⟩)]
      · rw [hPushSum φ z, hz_sum]
      · intro y hy
        by_cases hex : ∃ i : Fin a, y = φ i
        · rcases hex with ⟨i, rfl⟩
          rw [hPushApply φ hφ z i]
          exact hz_out i fun hi => hy (Finset.mem_image_of_mem φ hi)
        · exact hPushOut φ z y (fun i hi => hex ⟨i, hi⟩)

  let extZero8 := pbtcPushLinear old
  let push12 := pbtcPushLinear emb

  have hBaryEval : ∀ lam : Fin 4 → ℝ,
      zhTetBaryComb W₁₁.n t₀ lam v₀ = lam 0 ∧
      zhTetBaryComb W₁₁.n t₀ lam v₁ = lam 1 ∧
      zhTetBaryComb W₁₁.n t₀ lam v₂ = lam 2 ∧
      zhTetBaryComb W₁₁.n t₀ lam v₃ = lam 3 ∧
      (∀ i : Fin W₁₁.n, i ∉ zhTetFinset t₀ → zhTetBaryComb W₁₁.n t₀ lam i = 0) ∧
      (∑ i : Fin W₁₁.n, zhTetBaryComb W₁₁.n t₀ lam i = lam 0 + lam 1 + lam 2 + lam 3) := by
    intro lam
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [zhTetBaryComb, v₀, v₁, v₂, v₃, Pi.single_eq_same,
        Pi.single_eq_of_ne hv01, Pi.single_eq_of_ne hv02, Pi.single_eq_of_ne hv03]
    · simp [zhTetBaryComb, v₀, v₁, v₂, v₃, Pi.single_eq_same,
        Pi.single_eq_of_ne hv01.symm, Pi.single_eq_of_ne hv12, Pi.single_eq_of_ne hv13]
    · simp [zhTetBaryComb, v₀, v₁, v₂, v₃, Pi.single_eq_same,
        Pi.single_eq_of_ne hv02.symm, Pi.single_eq_of_ne hv12.symm, Pi.single_eq_of_ne hv23]
    · simp [zhTetBaryComb, v₀, v₁, v₂, v₃, Pi.single_eq_same,
        Pi.single_eq_of_ne hv03.symm, Pi.single_eq_of_ne hv13.symm, Pi.single_eq_of_ne hv23.symm]
    · intro i hi
      have h0 : i ≠ v₀ := fun h => hi (by simp [zhTetFinset, v₀, h])
      have h1 : i ≠ v₁ := fun h => hi (by simp [zhTetFinset, v₁, h])
      have h2 : i ≠ v₂ := fun h => hi (by simp [zhTetFinset, v₂, h])
      have h3 : i ≠ v₃ := fun h => hi (by simp [zhTetFinset, v₃, h])
      simp [zhTetBaryComb, v₀, v₁, v₂, v₃,
        Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h3]
    · simp only [zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.sum_pi_single', mul_one]

  let u_of : (Fin W₁₁.n → ℝ) → R3 := fun w => BraidClosure.mkR3 (w v₁) (w v₂) (w v₃)
  let μ_min : (Fin W₁₁.n → ℝ) → ℝ := fun w => min (min (w v₀) (w v₁)) (min (w v₂) (w v₃))

  have hu_of_embed : ∀ u : R3, u_of (zhStdTetEmbed W₁₁.n t₀ u) = u := by
    intro u
    let lam : Fin 4 → ℝ := ![1 - u 0 - u 1 - u 2, u 0, u 1, u 2]
    obtain ⟨_, he1, he2, he3, _, _⟩ := hBaryEval lam
    ext i
    fin_cases i
    · change (BraidClosure.mkR3 (zhTetBaryComb W₁₁.n t₀ lam v₁)
        (zhTetBaryComb W₁₁.n t₀ lam v₂) (zhTetBaryComb W₁₁.n t₀ lam v₃)) 0 = u 0
      rw [(hMkR3 _ _ _).1, he1]; rfl
    · change (BraidClosure.mkR3 (zhTetBaryComb W₁₁.n t₀ lam v₁)
        (zhTetBaryComb W₁₁.n t₀ lam v₂) (zhTetBaryComb W₁₁.n t₀ lam v₃)) 1 = u 1
      rw [(hMkR3 _ _ _).2.1, he2]; rfl
    · change (BraidClosure.mkR3 (zhTetBaryComb W₁₁.n t₀ lam v₁)
        (zhTetBaryComb W₁₁.n t₀ lam v₂) (zhTetBaryComb W₁₁.n t₀ lam v₃)) 2 = u 2
      rw [(hMkR3 _ _ _).2.2, he3]; rfl

  have hEmbedMemSimp : ∀ u ∈ stdTetSet3,
      zhStdTetEmbed W₁₁.n t₀ u ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) := by
    intro u ⟨hu0, hu1, hu2, husum⟩
    let lam : Fin 4 → ℝ := ![1 - u 0 - u 1 - u 2, u 0, u 1, u 2]
    obtain ⟨he0, he1, he2, he3, heOut, heSum⟩ := hBaryEval lam
    refine ⟨?_, ?_, heOut⟩
    · intro i
      by_cases hi : i ∈ zhTetFinset t₀
      · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · change 0 ≤ zhTetBaryComb W₁₁.n t₀ lam v₀; rw [he0]; dsimp [lam]; linarith
        · change 0 ≤ zhTetBaryComb W₁₁.n t₀ lam v₁; rw [he1]; exact hu0
        · change 0 ≤ zhTetBaryComb W₁₁.n t₀ lam v₂; rw [he2]; exact hu1
        · change 0 ≤ zhTetBaryComb W₁₁.n t₀ lam v₃; rw [he3]; exact hu2
      · change 0 ≤ zhTetBaryComb W₁₁.n t₀ lam i; rw [heOut i hi]
    · change ∑ i : Fin W₁₁.n, zhTetBaryComb W₁₁.n t₀ lam i = 1
      rw [heSum]; dsimp [lam]; ring

  have hSimpTet0Eq : ∀ w ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀),
      u_of w ∈ stdTetSet3 ∧ zhStdTetEmbed W₁₁.n t₀ (u_of w) = w := by
    intro w hw
    have hSumSub : ∑ i ∈ zhTetFinset t₀, w i = 1 := by
      rw [← hw.2.1]
      exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)
    have hnot0 : v₀ ∉ ({v₁, v₂, v₃} : Finset (Fin W₁₁.n)) := by simp [hv01, hv02, hv03]
    have hnot1 : v₁ ∉ ({v₂, v₃} : Finset (Fin W₁₁.n)) := by simp [hv12, hv13]
    have hnot2 : v₂ ∉ ({v₃} : Finset (Fin W₁₁.n)) := by simp [hv23]
    have hSum4 : w v₀ + w v₁ + w v₂ + w v₃ = 1 := by
      change ∑ i ∈ ({v₀, v₁, v₂, v₃} : Finset (Fin W₁₁.n)), w i = 1 at hSumSub
      rw [Finset.sum_insert hnot0, Finset.sum_insert hnot1,
          Finset.sum_insert hnot2, Finset.sum_singleton] at hSumSub
      linarith
    obtain ⟨hm0, hm1, hm2⟩ := hMkR3 (w v₁) (w v₂) (w v₃)
    have hu_std : u_of w ∈ stdTetSet3 := ⟨by dsimp [u_of]; rw [hm0]; exact hw.1 v₁,
      by dsimp [u_of]; rw [hm1]; exact hw.1 v₂,
      by dsimp [u_of]; rw [hm2]; exact hw.1 v₃,
      by dsimp [u_of]; rw [hm0, hm1, hm2]; linarith [hw.1 v₀]⟩
    refine ⟨hu_std, ?_⟩
    let lam : Fin 4 → ℝ := ![1 - (u_of w) 0 - (u_of w) 1 - (u_of w) 2,
      (u_of w) 0, (u_of w) 1, (u_of w) 2]
    obtain ⟨he0, he1, he2, he3, heOut, _⟩ := hBaryEval lam
    funext i
    by_cases hi : i ∈ zhTetFinset t₀
    · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · change zhTetBaryComb W₁₁.n t₀ lam v₀ = w v₀; rw [he0]; dsimp [lam, u_of]; rw [hm0, hm1, hm2]; linarith
      · change zhTetBaryComb W₁₁.n t₀ lam v₁ = w v₁; rw [he1]; dsimp [lam, u_of]; exact hm0
      · change zhTetBaryComb W₁₁.n t₀ lam v₂ = w v₂; rw [he2]; dsimp [lam, u_of]; exact hm1
      · change zhTetBaryComb W₁₁.n t₀ lam v₃ = w v₃; rw [he3]; dsimp [lam, u_of]; exact hm2
    · change zhTetBaryComb W₁₁.n t₀ lam i = w i
      rw [heOut i hi, hw.2.2 i hi]

  have hExtMuZero : ∀ s ∈ W₁₁.tets, s ≠ t₀ →
      ∀ w ∈ zhSimplexCarrier W₁₁.n (zhTetFinset s), μ_min w = 0 := by
    intro s hs hs_ne w hw
    have hnn : 0 ≤ μ_min w :=
      le_min (le_min (hw.1 v₀) (hw.1 v₁)) (le_min (hw.1 v₂) (hw.1 v₃))
    rcases lt_or_eq_of_le hnn with hpos | hzero
    · exfalso
      have hw0 : 0 < w v₀ := lt_of_lt_of_le hpos (le_trans (min_le_left _ _) (min_le_left _ _))
      have hw1 : 0 < w v₁ := lt_of_lt_of_le hpos (le_trans (min_le_left _ _) (min_le_right _ _))
      have hw2 : 0 < w v₂ := lt_of_lt_of_le hpos (le_trans (min_le_right _ _) (min_le_left _ _))
      have hw3 : 0 < w v₃ := lt_of_lt_of_le hpos (le_trans (min_le_right _ _) (min_le_right _ _))
      have hSub : zhTetFinset t₀ ⊆ zhTetFinset s := by
        intro x hx
        by_contra hnx
        have hzero := hw.2.2 x hnx
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> linarith
      have hEqFin : zhTetFinset t₀ = zhTetFinset s :=
        Finset.eq_of_subset_of_card_le hSub (by rw [hMan.2.2.1 s hs, hCard4_t0])
      have hInjSet := (List.nodup_map_iff_inj_on hW_nodup).mp hMan.2.1
      exact hs_ne (hInjSet s hs t₀ ht₀ hEqFin.symm)
    · exact hzero.symm

  have hInclSingle : ∀ v : Fin (W₁₁.n + 8),
      ι₀ (Pi.single v (1 : ℝ)) = pssVertImg W₁₁.n t₀ v := by
    intro v
    change (∑ u : Fin (W₁₁.n + 8), (Pi.single v (1 : ℝ) : Fin (W₁₁.n + 8) → ℝ) u •
      pssVertImg W₁₁.n t₀ u) = _
    simp [Pi.single_apply, ite_smul, one_smul, zero_smul]

  have hInclPush : ∀ {a : ℕ} (φ : Fin a → Fin (W₁₁.n + 8)) (z : Fin a → ℝ),
      ι₀ (pbtcPushLinear φ z) = ∑ i : Fin a, z i • pssVertImg W₁₁.n t₀ (φ i) := by
    intro a φ z
    change ι₀ (∑ i : Fin a, z i • Pi.single (φ i) (1 : ℝ)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hInclSingle]

  have hInclExt : ∀ w : Fin W₁₁.n → ℝ, ι₀ (extZero8 w) = w := by
    intro w
    dsimp only [extZero8]
    rw [hInclPush old w]
    have hOldImg : ∀ i : Fin W₁₁.n, pssVertImg W₁₁.n t₀ (old i) = Pi.single i (1 : ℝ) := by
      intro i
      unfold pssVertImg
      have hi : (old i).val < W₁₁.n := i.isLt
      simp only [hi, ↓reduceDIte]
      rfl
    funext j
    simp [hOldImg, Finset.sum_apply, Pi.single_apply]

  have hVertImgEmb : ∀ v : Fin 12,
      pssVertImg W₁₁.n t₀ (emb v) = zhStdTetEmbed W₁₁.n t₀ (spcbPos12 v) := by
    intro v
    fin_cases v
    · change pssVertImg W₁₁.n t₀ (emb (spcbVertV 0)) = zhStdTetEmbed W₁₁.n t₀ (spcbPos12 0)
      rw [hEmbV 0]; unfold pssVertImg
      have hlt : (old (v_vec 0)).val < W₁₁.n := (v_vec 0).isLt
      simp only [hlt, ↓reduceDIte]
      have hidx : (⟨(old (v_vec 0)).val, hlt⟩ : Fin W₁₁.n) = v₀ := Fin.ext rfl
      rw [hidx]; funext k
      simp [zhStdTetEmbed, zhTetBaryComb, spcbPos12, pssStdVert3, BraidClosure.mkR3, v₀]
    · change pssVertImg W₁₁.n t₀ (emb (spcbVertV 1)) = zhStdTetEmbed W₁₁.n t₀ (spcbPos12 1)
      rw [hEmbV 1]; unfold pssVertImg
      have hlt : (old (v_vec 1)).val < W₁₁.n := (v_vec 1).isLt
      simp only [hlt, ↓reduceDIte]
      have hidx : (⟨(old (v_vec 1)).val, hlt⟩ : Fin W₁₁.n) = v₁ := Fin.ext rfl
      rw [hidx]; funext k
      simp [zhStdTetEmbed, zhTetBaryComb, spcbPos12, pssStdVert3, BraidClosure.mkR3, v₁]
    · change pssVertImg W₁₁.n t₀ (emb (spcbVertV 2)) = zhStdTetEmbed W₁₁.n t₀ (spcbPos12 2)
      rw [hEmbV 2]; unfold pssVertImg
      have hlt : (old (v_vec 2)).val < W₁₁.n := (v_vec 2).isLt
      simp only [hlt, ↓reduceDIte]
      have hidx : (⟨(old (v_vec 2)).val, hlt⟩ : Fin W₁₁.n) = v₂ := Fin.ext rfl
      rw [hidx]; funext k
      simp [zhStdTetEmbed, zhTetBaryComb, spcbPos12, pssStdVert3, BraidClosure.mkR3, v₂]
    · change pssVertImg W₁₁.n t₀ (emb (spcbVertV 3)) = zhStdTetEmbed W₁₁.n t₀ (spcbPos12 3)
      rw [hEmbV 3]; unfold pssVertImg
      have hlt : (old (v_vec 3)).val < W₁₁.n := (v_vec 3).isLt
      simp only [hlt, ↓reduceDIte]
      have hidx : (⟨(old (v_vec 3)).val, hlt⟩ : Fin W₁₁.n) = v₃ := Fin.ext rfl
      rw [hidx]; funext k
      simp [zhStdTetEmbed, zhTetBaryComb, spcbPos12, pssStdVert3, BraidClosure.mkR3, v₃]
    · change pssVertImg W₁₁.n t₀ (emb (spcbVertM 0)) = zhStdTetEmbed W₁₁.n t₀ (pssMidPt3 0)
      rw [hEmbM 0]; unfold pssVertImg
      have hn1 : ¬ (pssVertMid W₁₁.n 0).val < W₁₁.n := by dsimp [pssVertMid]; omega
      have hh2 : (pssVertMid W₁₁.n 0).val - W₁₁.n < 4 := by dsimp [pssVertMid]; omega
      simp only [hn1, hh2, ↓reduceDIte]; congr 2; ext; dsimp [pssVertMid]; omega
    · change pssVertImg W₁₁.n t₀ (emb (spcbVertM 1)) = zhStdTetEmbed W₁₁.n t₀ (pssMidPt3 1)
      rw [hEmbM 1]; unfold pssVertImg
      have hn1 : ¬ (pssVertMid W₁₁.n 1).val < W₁₁.n := by dsimp [pssVertMid]; omega
      have hh2 : (pssVertMid W₁₁.n 1).val - W₁₁.n < 4 := by dsimp [pssVertMid]; omega
      simp only [hn1, hh2, ↓reduceDIte]; congr 2; ext; dsimp [pssVertMid]; omega
    · change pssVertImg W₁₁.n t₀ (emb (spcbVertM 2)) = zhStdTetEmbed W₁₁.n t₀ (pssMidPt3 2)
      rw [hEmbM 2]; unfold pssVertImg
      have hn1 : ¬ (pssVertMid W₁₁.n 2).val < W₁₁.n := by dsimp [pssVertMid]; omega
      have hh2 : (pssVertMid W₁₁.n 2).val - W₁₁.n < 4 := by dsimp [pssVertMid]; omega
      simp only [hn1, hh2, ↓reduceDIte]; congr 2; ext; dsimp [pssVertMid]; omega
    · change pssVertImg W₁₁.n t₀ (emb (spcbVertM 3)) = zhStdTetEmbed W₁₁.n t₀ (pssMidPt3 3)
      rw [hEmbM 3]; unfold pssVertImg
      have hn1 : ¬ (pssVertMid W₁₁.n 3).val < W₁₁.n := by dsimp [pssVertMid]; omega
      have hh2 : (pssVertMid W₁₁.n 3).val - W₁₁.n < 4 := by dsimp [pssVertMid]; omega
      simp only [hn1, hh2, ↓reduceDIte]; congr 2; ext; dsimp [pssVertMid]; omega
    · change pssVertImg W₁₁.n t₀ (emb (spcbVertI 0)) = zhStdTetEmbed W₁₁.n t₀ (wtInnerTetVert 0)
      rw [hEmbI 0]; unfold pssVertImg
      have hn1 : ¬ (pssVertIn W₁₁.n 0).val < W₁₁.n := by dsimp [pssVertIn]; omega
      have hn2 : ¬ (pssVertIn W₁₁.n 0).val - W₁₁.n < 4 := by dsimp [pssVertIn]; omega
      simp only [hn1, hn2, ↓reduceDIte]; congr 2; ext; dsimp [pssVertIn]; omega
    · change pssVertImg W₁₁.n t₀ (emb (spcbVertI 1)) = zhStdTetEmbed W₁₁.n t₀ (wtInnerTetVert 1)
      rw [hEmbI 1]; unfold pssVertImg
      have hn1 : ¬ (pssVertIn W₁₁.n 1).val < W₁₁.n := by dsimp [pssVertIn]; omega
      have hn2 : ¬ (pssVertIn W₁₁.n 1).val - W₁₁.n < 4 := by dsimp [pssVertIn]; omega
      simp only [hn1, hn2, ↓reduceDIte]; congr 2; ext; dsimp [pssVertIn]; omega
    · change pssVertImg W₁₁.n t₀ (emb (spcbVertI 2)) = zhStdTetEmbed W₁₁.n t₀ (wtInnerTetVert 2)
      rw [hEmbI 2]; unfold pssVertImg
      have hn1 : ¬ (pssVertIn W₁₁.n 2).val < W₁₁.n := by dsimp [pssVertIn]; omega
      have hn2 : ¬ (pssVertIn W₁₁.n 2).val - W₁₁.n < 4 := by dsimp [pssVertIn]; omega
      simp only [hn1, hn2, ↓reduceDIte]; congr 2; ext; dsimp [pssVertIn]; omega
    · change pssVertImg W₁₁.n t₀ (emb (spcbVertI 3)) = zhStdTetEmbed W₁₁.n t₀ (wtInnerTetVert 3)
      rw [hEmbI 3]; unfold pssVertImg
      have hn1 : ¬ (pssVertIn W₁₁.n 3).val < W₁₁.n := by dsimp [pssVertIn]; omega
      have hn2 : ¬ (pssVertIn W₁₁.n 3).val - W₁₁.n < 4 := by dsimp [pssVertIn]; omega
      simp only [hn1, hn2, ↓reduceDIte]; congr 2; ext; dsimp [pssVertIn]; omega

  have hInclShell : ∀ z : Fin 12 → ℝ, ∑ v : Fin 12, z v = 1 →
      ι₀ (push12 z) = zhStdTetEmbed W₁₁.n t₀ (spcbGeom12 z) := by
    intro z hz_sum
    dsimp only [push12]
    rw [hInclPush emb z]
    simp only [hVertImgEmb]
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, zhStdTetEmbed, zhTetBaryComb,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.add_apply, smul_eq_mul, hGeomCoord]
    have h1 := hz_sum
    rw [hSum12R] at h1 ⊢
    rw [hSum12R (fun v => z v * (spcbPos12 v) 0),
        hSum12R (fun v => z v * (spcbPos12 v) 1),
        hSum12R (fun v => z v * (spcbPos12 v) 2)]
    dsimp only
    linear_combination ((Pi.single t₀.1 (1 : ℝ) : Fin W₁₁.n → ℝ) k) * h1

  have hM0_carr_iff : ∀ x : Fin (W₁₁.n + 8) → ℝ,
      x ∈ M₀.carrier ↔
        (∃ s ∈ W₁₁.tets, s ≠ t₀ ∧ ∃ w ∈ zhSimplexCarrier W₁₁.n (zhTetFinset s), x = extZero8 w) ∨
        (∃ z ∈ spcbShellCarrier12, x = push12 z) := by
    intro x
    change (∃ t ∈ M0_tets, x ∈ zhSimplexCarrier (W₁₁.n + 8) (zhTetFinset t)) ↔ _
    rw [hM0_tets]
    constructor
    · rintro ⟨t, ht, hx⟩
      rw [List.mem_append] at ht
      rcases ht with ht_old | ht_sh
      · rcases List.mem_map.mp ht_old with ⟨s, hs, rfl⟩
        obtain ⟨hs_mem, hs_bne⟩ := List.mem_filter.mp hs
        rw [hTetFinsetMap, hPushSimp old hOld_inj] at hx
        rcases hx with ⟨w, hw, rfl⟩
        exact Or.inl ⟨s, hs_mem, bne_iff_ne.mp hs_bne, w, hw, rfl⟩
      · rcases List.mem_map.mp ht_sh with ⟨τ, hτ, rfl⟩
        rw [hTetFinsetMap, hPushSimp emb hEmb_inj] at hx
        rcases hx with ⟨z, hz, rfl⟩
        exact Or.inr ⟨z, ⟨τ, hτ, hz⟩, rfl⟩
    · rintro (⟨s, hs, hs_ne, w, hw, rfl⟩ | ⟨z, ⟨τ, hτ, hz⟩, rfl⟩)
      · refine ⟨mapTet4 old s, ?_, ?_⟩
        · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hs, bne_iff_ne.mpr hs_ne⟩))
        · rw [hTetFinsetMap, hPushSimp old hOld_inj]; exact ⟨w, hw, rfl⟩
      · refine ⟨mapTet4 emb τ, ?_, ?_⟩
        · exact List.mem_append_right _ (List.mem_map_of_mem hτ)
        · rw [hTetFinsetMap, hPushSimp emb hEmb_inj]; exact ⟨z, hz, rfl⟩

  have hMixedEq : ∀ s ∈ W₁₁.tets, s ≠ t₀ →
      ∀ w ∈ zhSimplexCarrier W₁₁.n (zhTetFinset s),
      ∀ z ∈ spcbShellCarrier12,
      ι₀ (extZero8 w) = ι₀ (push12 z) → extZero8 w = push12 z := by
    intro s hs hs_ne w hw z hz hEq
    rcases hz with ⟨τ, hτ, hz_simp⟩
    rw [hInclExt w, hInclShell z hz_simp.2.1] at hEq
    let u := spcbGeom12 z
    obtain ⟨he0, he1, he2, he3, heOut, _⟩ := hBaryEval (spcbBary4 u)
    have hw_eval : w = zhTetBaryComb W₁₁.n t₀ (spcbBary4 u) := hEq
    have hw_v : ∀ k : Fin 4, w (v_vec k) = spcbBary4 u k := by
      intro k
      rw [hw_eval]
      fin_cases k
      · exact he0
      · exact he1
      · exact he2
      · exact he3
    have hmin_eq : spcbBaryMin u = μ_min w := by
      dsimp [spcbBaryMin, μ_min]
      have h0 := hw_v 0; have h1 := hw_v 1; have h2 := hw_v 2; have h3 := hw_v 3
      simp only [v_vec, spcbBary4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
      rw [h0, h1, h2, h3]
    have hmin0 : spcbBaryMin u = 0 := hmin_eq.trans (hExtMuZero s hs hs_ne w hw)
    obtain ⟨hz_ge4, hz_lt4⟩ := hShellOuter z ⟨τ, hτ, hz_simp⟩ hmin0
    funext y
    by_cases hy_lt : y.val < W₁₁.n
    · let i : Fin W₁₁.n := ⟨y.val, hy_lt⟩
      have hy_old : y = old i := Fin.ext rfl
      rw [hy_old]
      change pbtcPushLinear old w (old i) = pbtcPushLinear emb z (old i)
      rw [hPushApply old hOld_inj w i]
      by_cases hi_t0 : i ∈ zhTetFinset t₀
      · have hj_ex : ∃ k : Fin 4, i = v_vec k := by
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hi_t0
          rcases hi_t0 with hi0 | hi1 | hi2 | hi3
          · exact ⟨0, hi0⟩
          · exact ⟨1, hi1⟩
          · exact ⟨2, hi2⟩
          · exact ⟨3, hi3⟩
        obtain ⟨k, hik⟩ := hj_ex
        rw [hik, ← hEmbV k, hPushApply emb hEmb_inj z (spcbVertV k), hz_lt4 k, hw_v k]
      · have hNotEmb : ∀ u' : Fin 12, old i ≠ emb u' := by
          intro u' hEqU
          exact hi_t0 ((hRangeEmbOld i).mp (Finset.mem_image.mpr ⟨u', Finset.mem_univ _, hEqU.symm⟩))
        rw [hPushOut emb z (old i) hNotEmb, hw_eval, heOut i hi_t0]
    · have hNotOld : ∀ i : Fin W₁₁.n, y ≠ old i := by
        intro i hEqI; exact hy_lt (hEqI ▸ i.isLt)
      change pbtcPushLinear old w y = pbtcPushLinear emb z y
      rw [hPushOut old w y hNotOld]
      have hy_hi : y.val < W₁₁.n + 8 := y.isLt
      by_cases hy_mid : y.val < W₁₁.n + 4
      · let j : Fin 4 := ⟨y.val - W₁₁.n, by omega⟩
        have hy_eq : y = emb (spcbVertM j) := by
          rw [hEmbM j]; exact Fin.ext (by dsimp [pssVertMid, j]; omega)
        rw [hy_eq, hPushApply emb hEmb_inj z (spcbVertM j),
            hz_ge4 (spcbVertM j) (by dsimp [spcbVertM]; omega)]
      · let j : Fin 4 := ⟨y.val - W₁₁.n - 4, by omega⟩
        have hy_eq : y = emb (spcbVertI j) := by
          rw [hEmbI j]; exact Fin.ext (by dsimp [pssVertIn, j]; omega)
        rw [hy_eq, hPushApply emb hEmb_inj z (spcbVertI j),
            hz_ge4 (spcbVertI j) (by dsimp [spcbVertI]; omega)]

  have hC8 : Set.InjOn ι₀ M₀.carrier := by
    intro x₁ hx₁ x₂ hx₂ hEq
    rcases (hM0_carr_iff x₁).mp hx₁ with ⟨s₁, hs₁, hs1_ne, w₁, hw₁, rfl⟩ | ⟨z₁, hz₁, rfl⟩ <;>
    rcases (hM0_carr_iff x₂).mp hx₂ with ⟨s₂, hs₂, hs2_ne, w₂, hw₂, rfl⟩ | ⟨z₂, hz₂, rfl⟩
    · rw [hInclExt w₁, hInclExt w₂] at hEq
      rw [hEq]
    · exact hMixedEq s₁ hs₁ hs1_ne w₁ hw₁ z₂ hz₂ hEq
    · exact (hMixedEq s₂ hs₂ hs2_ne w₂ hw₂ z₁ hz₁ hEq.symm).symm
    · rcases hz₁ with ⟨τ₁, hτ₁, hz1_s⟩
      rcases hz₂ with ⟨τ₂, hτ₂, hz2_s⟩
      rw [hInclShell z₁ hz1_s.2.1, hInclShell z₂ hz2_s.2.1] at hEq
      have hGeomEq : spcbGeom12 z₁ = spcbGeom12 z₂ := by
        calc spcbGeom12 z₁ = u_of (zhStdTetEmbed W₁₁.n t₀ (spcbGeom12 z₁)) := (hu_of_embed _).symm
          _ = u_of (zhStdTetEmbed W₁₁.n t₀ (spcbGeom12 z₂)) := by rw [hEq]
          _ = spcbGeom12 z₂ := hu_of_embed _
      have hz_eq : z₁ = z₂ := by
        rw [← (hShellFwd z₁ ⟨τ₁, hτ₁, hz1_s⟩).2, ← (hShellFwd z₂ ⟨τ₂, hτ₂, hz2_s⟩).2, hGeomEq]
      rw [hz_eq]

  have hC9 : ι₀ '' M₀.carrier =
      W₁₁.carrier \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases (hM0_carr_iff x).mp hx with ⟨s, hs, hs_ne, w, hw, rfl⟩ | ⟨z, hz, rfl⟩
      · rw [hInclExt w]
        refine ⟨⟨s, hs, hw⟩, ?_⟩
        rintro ⟨u, hu_open, hEq⟩
        have hmu0 := hExtMuZero s hs hs_ne w hw
        obtain ⟨he0, he1, he2, he3, _, _⟩ := hBaryEval (spcbBary4 u)
        have h0 : w v₀ = spcbBary4 u 0 := by rw [← hEq]; exact he0
        have h1 : w v₁ = spcbBary4 u 1 := by rw [← hEq]; exact he1
        have h2 : w v₂ = spcbBary4 u 2 := by rw [← hEq]; exact he2
        have h3 : w v₃ = spcbBary4 u 3 := by rw [← hEq]; exact he3
        have hmin_eq : μ_min w = spcbBaryMin u := by
          dsimp [μ_min, spcbBaryMin, spcbBary4] at *; rw [h0, h1, h2, h3]
        have hgt := (hOpenHomIff u).mp hu_open
        linarith
      · obtain ⟨hu_dom, _⟩ := hShellFwd z hz
        rcases hz with ⟨τ, hτ, hz_s⟩
        rw [hInclShell z hz_s.2.1]
        refine ⟨⟨t₀, ht₀, hEmbedMemSimp _ hu_dom.1⟩, ?_⟩
        rintro ⟨u', hu'_open, hEq⟩
        have hu_eq : spcbGeom12 z = u' := by
          calc spcbGeom12 z = u_of (zhStdTetEmbed W₁₁.n t₀ (spcbGeom12 z)) := (hu_of_embed _).symm
            _ = u_of (zhStdTetEmbed W₁₁.n t₀ u') := by rw [hEq]
            _ = u' := hu_of_embed _
        exact hu_dom.2 (hu_eq ▸ hu'_open)
    · rintro ⟨⟨s, hs, hw⟩, hy_not⟩
      by_cases hs_t0 : s = t₀
      · subst hs_t0
        obtain ⟨hu_std, hw_eq⟩ := hSimpTet0Eq y hw
        have hu_not_open : u_of y ∉ wtOpenHomTet (1 / 4) :=
          fun hu_op => hy_not ⟨u_of y, hu_op, hw_eq⟩
        obtain ⟨hz_sh, hz_geom⟩ := hShellInv (u_of y) ⟨hu_std, hu_not_open⟩
        refine ⟨push12 (spcbPsi12 (u_of y)), (hM0_carr_iff _).mpr (Or.inr ⟨_, hz_sh, rfl⟩), ?_⟩
        rcases hz_sh with ⟨τ, hτ, hz_s⟩
        rw [hInclShell _ hz_s.2.1, hz_geom, hw_eq]
      · exact ⟨extZero8 y, (hM0_carr_iff _).mpr (Or.inl ⟨s, hs, hs_t0, y, hw, rfl⟩), hInclExt y⟩

  have hC10 : ι₀ '' M₀.bdryCarrier =
      zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) := by
    have hBdryCarrEq : M₀.bdryCarrier = push12 '' spcbInnerBdryCarrier12 := by
      ext x
      change (∃ f : Finset (Fin (W₁₁.n + 8)),
        M₀.isBdryFace f ∧ x ∈ zhSimplexCarrier (W₁₁.n + 8) f) ↔ _
      simp only [hC7]
      constructor
      · rintro ⟨f, ⟨j, rfl⟩, hx⟩
        rw [← hInnerFaceImg j, hPushSimp emb hEmb_inj] at hx
        rcases hx with ⟨z, hz, rfl⟩
        exact ⟨z, ⟨j, hz⟩, rfl⟩
      · rintro ⟨z, ⟨j, hz⟩, rfl⟩
        refine ⟨(spcbInnerFace12 j).image emb, ⟨j, hInnerFaceImg j⟩, ?_⟩
        rw [hPushSimp emb hEmb_inj]; exact ⟨z, hz, rfl⟩
    rw [hBdryCarrEq, ← hInnerBdryImg]
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rcases hz with ⟨j, hz_s⟩
      exact ⟨spcbGeom12 z, ⟨z, ⟨j, hz_s⟩, rfl⟩, (hInclShell z hz_s.2.1).symm⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rcases hz with ⟨j, hz_s⟩
      exact ⟨push12 z, ⟨z, ⟨j, hz_s⟩, rfl⟩, hInclShell z hz_s.2.1⟩

  exact ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hC10⟩


theorem pss_pa_lattice_and_tet_pullback : ∀ (hRefiner : ∀ (X : Set R3) (cells : List PolyCell3) (planes : List (R3 × ℝ)),
        IsPolyCellPartition X cells →
        ∃ cells' : List PolyCell3,
          IsPolyCellPartition X cells' ∧
          (∀ Q ∈ cells', ∃ H ∈ cells, polyCellSet Q ⊆ polyCellSet H) ∧
          (∀ Q ∈ cells', ∀ p ∈ planes,
            (∀ x ∈ polyCellSet Q, inner ℝ p.1 x ≤ p.2) ∨
            (∀ x ∈ polyCellSet Q, p.2 ≤ inner ℝ p.1 x)))
      (hRestrPull : (∀ (X Y : Set R3) (cells_X : List PolyCell3) (F : R3 → R3),
        IsPolyCellPartition X cells_X →
        X ⊆ Y →
        IsPiecewiseAffineMapOn Y F →
        IsPiecewiseAffineMapOn X F) ∧
        (∀ (X : Set R3) (A A_inv : R3 →ᵃ[ℝ] R3) (F : R3 → R3),
          (∀ x : R3, A_inv (A x) = x) →
          (∀ y : R3, A (A_inv y) = y) →
          IsPiecewiseAffineMapOn X (F ∘ A) →
          IsPiecewiseAffineMapOn (A '' X) F)),
      (∀ (k m : ℕ) (es : Fin m → PSSPAExpr k),
        Continuous (fun (z : Fin k → ℝ) (i : Fin m) => pssEvalPAExpr (es i) z) ∧
        ∀ (X : Set R3) (G : R3 → (Fin k → ℝ)),
          IsZHChartPAOn X G →
          IsZHChartPAOn X (fun x i => pssEvalPAExpr (es i) (G x))) ∧
      (∀ (T : Tet3) (X : Set R3) (Θ_inv : R3 → R3),
        IsPiecewiseAffineMapOn X Θ_inv →
        IsZHChartPAOn X (pssTetBaryVec T ∘ Θ_inv)) ∧
      (∀ (T : Tet3), 0 < tetDet T →
        (∀ y : R3, y ∈ polyCellSet (tetCell T) ↔
          (∀ q : Fin 4, 0 ≤ pssTetBaryVec T y q) ∧ ∑ q : Fin 4, pssTetBaryVec T y q = 1) ∧
        (∀ y : R3, y ∈ interior (polyCellSet (tetCell T)) ↔
          ∀ q : Fin 4, 0 < pssTetBaryVec T y q) ∧
        (∀ b : Fin 4 → ℝ, ∑ q : Fin 4, b q = 1 → pssTetBaryVec T (pssTetEval T b) = b) ∧
        (∀ y : R3, pssTetEval T (pssTetBaryVec T y) = y)) ∧
      (∀ (m : ℕ) (pos : Fin m → R3) (τ : Fin m × Fin m × Fin m × Fin m)
         (Y : Set R3) (F : R3 → R3),
        0 < tetDet (pos τ.1, pos τ.2.1, pos τ.2.2.1, pos τ.2.2.2) →
        Convex ℝ Y →
        pos τ.1 ∈ Y → pos τ.2.1 ∈ Y → pos τ.2.2.1 ∈ Y → pos τ.2.2.2 ∈ Y →
        IsPiecewiseAffineMapOn Y F →
        IsPiecewiseAffineMapOn stdTetSet3
          (F ∘ (Fintype.linearCombination ℝ pos) ∘ zhStdTetEmbed m τ)) :=
by
  classical
  intro hRefiner hRestrPull

  have hMkR3 : ∀ x y z : ℝ,
      (BraidClosure.mkR3 x y z) 0 = x ∧
      (BraidClosure.mkR3 x y z) 1 = y ∧
      (BraidClosure.mkR3 x y z) 2 = z := by
    intro x y z
    refine ⟨?_, ?_, ?_⟩ <;> simp [BraidClosure.mkR3]

  have hInnerR3 : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    ring

  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1

  have hDecompR3 : ∀ x : R3, x = x 0 • e₀ + x 1 • e₁ + x 2 • e₂ := by
    intro x
    ext i
    fin_cases i <;> simp [e₀, e₁, e₂, BraidClosure.mkR3]

  have hLinInner : ∀ (L : R3 →ₗ[ℝ] ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 (L e₀) (L e₁) (L e₂)) x = L x := by
    intro L x
    obtain ⟨m0, m1, m2⟩ := hMkR3 (L e₀) (L e₁) (L e₂)
    have hLx : L x = x 0 * L e₀ + x 1 * L e₁ + x 2 * L e₂ := by
      calc L x = L (x 0 • e₀ + x 1 • e₁ + x 2 • e₂) := congrArg L (hDecompR3 x)
        _ = x 0 * L e₀ + x 1 * L e₁ + x 2 * L e₂ := by
            rw [map_add, map_add, map_smul, map_smul, map_smul]
            simp only [smul_eq_mul]
    rw [hInnerR3, m0, m1, m2, hLx]
    ring

  let halfSpaceOfPair : (R3 →ᵃ[ℝ] ℝ) → (R3 →ᵃ[ℝ] ℝ) → (R3 × ℝ) := fun a₁ a₂ =>
    let L : R3 →ₗ[ℝ] ℝ := a₁.linear - a₂.linear
    (BraidClosure.mkR3 (L e₀) (L e₁) (L e₂), a₂ 0 - a₁ 0)

  have hHalfSpaceDiff : ∀ (a₁ a₂ : R3 →ᵃ[ℝ] ℝ) (x : R3),
      inner ℝ (halfSpaceOfPair a₁ a₂).1 x - (halfSpaceOfPair a₁ a₂).2 = a₁ x - a₂ x := by
    intro a₁ a₂ x
    dsimp only [halfSpaceOfPair]
    rw [hLinInner (a₁.linear - a₂.linear) x, LinearMap.sub_apply]
    have ha₁ : a₁ x = a₁.linear x + a₁ 0 := by
      simpa only [Pi.add_apply] using congrFun (AffineMap.decomp a₁) x
    have ha₂ : a₂ x = a₂.linear x + a₂ 0 := by
      simpa only [Pi.add_apply] using congrFun (AffineMap.decomp a₂) x
    linarith

  have hContExpr : ∀ {k : ℕ} (e : PSSPAExpr k), Continuous (pssEvalPAExpr e) := by
    intro k e
    induction e with
    | var i =>
        change Continuous (fun z : Fin k → ℝ => z i)
        exact continuous_apply i
    | const c =>
        change Continuous (fun _ : Fin k → ℝ => c)
        exact continuous_const
    | add e₁ e₂ ih₁ ih₂ =>
        change Continuous (fun z : Fin k → ℝ => pssEvalPAExpr e₁ z + pssEvalPAExpr e₂ z)
        exact ih₁.add ih₂
    | smul c e₁ ih =>
        change Continuous (fun z : Fin k → ℝ => c * pssEvalPAExpr e₁ z)
        exact continuous_const.mul ih
    | max e₁ e₂ ih₁ ih₂ =>
        change Continuous (fun z : Fin k → ℝ => max (pssEvalPAExpr e₁ z) (pssEvalPAExpr e₂ z))
        exact ih₁.max ih₂
    | min e₁ e₂ ih₁ ih₂ =>
        change Continuous (fun z : Fin k → ℝ => min (pssEvalPAExpr e₁ z) (pssEvalPAExpr e₂ z))
        exact ih₁.min ih₂

  have hConj1 : ∀ (k m : ℕ) (es : Fin m → PSSPAExpr k),
      Continuous (fun (z : Fin k → ℝ) (i : Fin m) => pssEvalPAExpr (es i) z) ∧
      ∀ (X : Set R3) (G : R3 → (Fin k → ℝ)),
        IsZHChartPAOn X G →
        IsZHChartPAOn X (fun x i => pssEvalPAExpr (es i) (G x)) := by
    intro k m es
    have hContTuple : Continuous (fun (z : Fin k → ℝ) (i : Fin m) => pssEvalPAExpr (es i) z) :=
      continuous_pi (fun i => hContExpr (es i))
    refine ⟨hContTuple, ?_⟩
    intro X G hG
    obtain ⟨hContG, cells₀, hPart₀, hAffG₀⟩ := hG
    have hContComp : ContinuousOn (fun x i => pssEvalPAExpr (es i) (G x)) X :=
      hContTuple.comp_continuousOn hContG
    have hOrderTwo : ∀ (f₁ f₂ : R3 → ℝ) (cells₂ : List PolyCell3),
        IsPolyCellPartition X cells₂ →
        (∀ H₂ ∈ cells₂, ∃ a₁ : R3 →ᵃ[ℝ] ℝ, Set.EqOn f₁ a₁ (polyCellSet H₂)) →
        (∀ H₂ ∈ cells₂, ∃ a₂ : R3 →ᵃ[ℝ] ℝ, Set.EqOn f₂ a₂ (polyCellSet H₂)) →
        ∃ cells₃ : List PolyCell3,
          IsPolyCellPartition X cells₃ ∧
          (∀ W ∈ cells₃, ∃ H₂ ∈ cells₂, polyCellSet W ⊆ polyCellSet H₂) ∧
          (∀ W ∈ cells₃, ∃ (a₁ a₂ : R3 →ᵃ[ℝ] ℝ),
            Set.EqOn f₁ a₁ (polyCellSet W) ∧
            Set.EqOn f₂ a₂ (polyCellSet W) ∧
            ((∀ x ∈ polyCellSet W, a₁ x ≤ a₂ x) ∨ (∀ x ∈ polyCellSet W, a₂ x ≤ a₁ x))) := by
      intro f₁ f₂ cells₂ hPart₂ hAff₁ hAff₂
      let a₁_of : PolyCell3 → (R3 →ᵃ[ℝ] ℝ) := fun H₂ =>
        if h : ∃ a : R3 →ᵃ[ℝ] ℝ, Set.EqOn f₁ a (polyCellSet H₂) then
          Classical.choose h
        else AffineMap.const ℝ R3 0
      let a₂_of : PolyCell3 → (R3 →ᵃ[ℝ] ℝ) := fun H₂ =>
        if h : ∃ a : R3 →ᵃ[ℝ] ℝ, Set.EqOn f₂ a (polyCellSet H₂) then
          Classical.choose h
        else AffineMap.const ℝ R3 0
      let planes : List (R3 × ℝ) :=
        cells₂.map (fun H₂ => halfSpaceOfPair (a₁_of H₂) (a₂_of H₂))
      obtain ⟨cells₃, hPart₃, hSub₃, hSides₃⟩ := hRefiner X cells₂ planes hPart₂
      refine ⟨cells₃, hPart₃, hSub₃, fun W hW => ?_⟩
      obtain ⟨H₂, hH₂, hWH₂⟩ := hSub₃ W hW
      have ha₁_H₂ : Set.EqOn f₁ (a₁_of H₂) (polyCellSet H₂) := by
        dsimp only [a₁_of]
        split_ifs with h
        · exact Classical.choose_spec h
        · exact False.elim (h (hAff₁ H₂ hH₂))
      have ha₂_H₂ : Set.EqOn f₂ (a₂_of H₂) (polyCellSet H₂) := by
        dsimp only [a₂_of]
        split_ifs with h
        · exact Classical.choose_spec h
        · exact False.elim (h (hAff₂ H₂ hH₂))
      have hp : halfSpaceOfPair (a₁_of H₂) (a₂_of H₂) ∈ planes :=
        List.mem_map.mpr ⟨H₂, hH₂, rfl⟩
      refine ⟨a₁_of H₂, a₂_of H₂, ha₁_H₂.mono hWH₂, ha₂_H₂.mono hWH₂, ?_⟩
      rcases hSides₃ W hW _ hp with hLe | hGe
      · left
        intro x hx
        linarith [hHalfSpaceDiff (a₁_of H₂) (a₂_of H₂) x, hLe x hx]
      · right
        intro x hx
        linarith [hHalfSpaceDiff (a₁_of H₂) (a₂_of H₂) x, hGe x hx]
    have hExprRefine : ∀ (e : PSSPAExpr k) (cells : List PolyCell3),
        IsPolyCellPartition X cells →
        (∀ H ∈ cells, ∃ A : R3 →ᵃ[ℝ] (Fin k → ℝ), Set.EqOn G A (polyCellSet H)) →
        ∃ cells' : List PolyCell3,
          IsPolyCellPartition X cells' ∧
          (∀ Q ∈ cells', ∃ H ∈ cells, polyCellSet Q ⊆ polyCellSet H) ∧
          (∀ Q ∈ cells', ∃ a : R3 →ᵃ[ℝ] ℝ,
            Set.EqOn (fun x => pssEvalPAExpr e (G x)) a (polyCellSet Q)) := by
      intro e
      induction e with
      | var i =>
          intro cells hPart hAffG
          refine ⟨cells, hPart, fun Q hQ => ⟨Q, hQ, Set.Subset.rfl⟩, fun Q hQ => ?_⟩
          obtain ⟨A, hA⟩ := hAffG Q hQ
          refine ⟨(AffineMap.proj i).comp A, fun x hx => ?_⟩
          change G x i = ((AffineMap.proj i).comp A) x
          rw [AffineMap.comp_apply, AffineMap.proj_apply, hA hx]
      | const c =>
          intro cells hPart _
          refine ⟨cells, hPart, fun Q hQ => ⟨Q, hQ, Set.Subset.rfl⟩, fun Q _ => ?_⟩
          refine ⟨AffineMap.const ℝ R3 c, fun x _ => ?_⟩
          change c = AffineMap.const ℝ R3 c x
          rw [AffineMap.const_apply]
      | smul c e₁ ih =>
          intro cells hPart hAffG
          obtain ⟨cells₁, hPart₁, hSub₁, hAff₁⟩ := ih cells hPart hAffG
          refine ⟨cells₁, hPart₁, hSub₁, fun Q hQ => ?_⟩
          obtain ⟨a₁, ha₁⟩ := hAff₁ Q hQ
          refine ⟨c • a₁, fun x hx => ?_⟩
          have h1 : pssEvalPAExpr e₁ (G x) = a₁ x := ha₁ hx
          change c * pssEvalPAExpr e₁ (G x) = (c • a₁) x
          rw [h1, AffineMap.coe_smul, Pi.smul_apply, smul_eq_mul]
      | add e₁ e₂ ih₁ ih₂ =>
          intro cells hPart hAffG
          obtain ⟨cells₁, hPart₁, hSub₁, hAff₁⟩ := ih₁ cells hPart hAffG
          have hAffG₁ : ∀ Q₁ ∈ cells₁, ∃ A : R3 →ᵃ[ℝ] (Fin k → ℝ), Set.EqOn G A (polyCellSet Q₁) := by
            intro Q₁ hQ₁
            obtain ⟨H, hH, hSubH⟩ := hSub₁ Q₁ hQ₁
            obtain ⟨A, hA⟩ := hAffG H hH
            exact ⟨A, hA.mono hSubH⟩
          obtain ⟨cells₂, hPart₂, hSub₂, hAff₂⟩ := ih₂ cells₁ hPart₁ hAffG₁
          refine ⟨cells₂, hPart₂, ?_, ?_⟩
          · intro Q₂ hQ₂
            obtain ⟨Q₁, hQ₁, h21⟩ := hSub₂ Q₂ hQ₂
            obtain ⟨H, hH, h10⟩ := hSub₁ Q₁ hQ₁
            exact ⟨H, hH, h21.trans h10⟩
          · intro Q₂ hQ₂
            obtain ⟨Q₁, hQ₁, h21⟩ := hSub₂ Q₂ hQ₂
            obtain ⟨a₁, ha₁⟩ := hAff₁ Q₁ hQ₁
            obtain ⟨a₂, ha₂⟩ := hAff₂ Q₂ hQ₂
            refine ⟨a₁ + a₂, fun x hx => ?_⟩
            have h1 : pssEvalPAExpr e₁ (G x) = a₁ x := ha₁ (h21 hx)
            have h2 : pssEvalPAExpr e₂ (G x) = a₂ x := ha₂ hx
            change pssEvalPAExpr e₁ (G x) + pssEvalPAExpr e₂ (G x) = (a₁ + a₂) x
            rw [h1, h2, AffineMap.coe_add, Pi.add_apply]
      | max e₁ e₂ ih₁ ih₂ =>
          intro cells hPart hAffG
          obtain ⟨cells₁, hPart₁, hSub₁, hAff₁⟩ := ih₁ cells hPart hAffG
          have hAffG₁ : ∀ Q₁ ∈ cells₁, ∃ A : R3 →ᵃ[ℝ] (Fin k → ℝ), Set.EqOn G A (polyCellSet Q₁) := by
            intro Q₁ hQ₁
            obtain ⟨H, hH, hSubH⟩ := hSub₁ Q₁ hQ₁
            obtain ⟨A, hA⟩ := hAffG H hH
            exact ⟨A, hA.mono hSubH⟩
          obtain ⟨cells₂, hPart₂, hSub₂, hAff₂⟩ := ih₂ cells₁ hPart₁ hAffG₁
          have hAff₁_on2 : ∀ H₂ ∈ cells₂,
              ∃ a₁ : R3 →ᵃ[ℝ] ℝ, Set.EqOn (fun x => pssEvalPAExpr e₁ (G x)) a₁ (polyCellSet H₂) := by
            intro H₂ hH₂
            obtain ⟨Q₁, hQ₁, h21⟩ := hSub₂ H₂ hH₂
            obtain ⟨a₁, ha₁⟩ := hAff₁ Q₁ hQ₁
            exact ⟨a₁, ha₁.mono h21⟩
          obtain ⟨cells₃, hPart₃, hSub₃₂, hOrd₃⟩ :=
            hOrderTwo (fun x => pssEvalPAExpr e₁ (G x)) (fun x => pssEvalPAExpr e₂ (G x))
              cells₂ hPart₂ hAff₁_on2 hAff₂
          refine ⟨cells₃, hPart₃, ?_, ?_⟩
          · intro W hW
            obtain ⟨H₂, hH₂, h32⟩ := hSub₃₂ W hW
            obtain ⟨Q₁, hQ₁, h21⟩ := hSub₂ H₂ hH₂
            obtain ⟨H, hH, h10⟩ := hSub₁ Q₁ hQ₁
            exact ⟨H, hH, h32.trans (h21.trans h10)⟩
          · intro W hW
            obtain ⟨a₁, a₂, ha₁, ha₂, hCmp⟩ := hOrd₃ W hW
            rcases hCmp with hLe | hGe
            · refine ⟨a₂, fun x hx => ?_⟩
              have h1 : pssEvalPAExpr e₁ (G x) = a₁ x := ha₁ hx
              have h2 : pssEvalPAExpr e₂ (G x) = a₂ x := ha₂ hx
              change max (pssEvalPAExpr e₁ (G x)) (pssEvalPAExpr e₂ (G x)) = a₂ x
              rw [h1, h2, max_eq_right (hLe x hx)]
            · refine ⟨a₁, fun x hx => ?_⟩
              have h1 : pssEvalPAExpr e₁ (G x) = a₁ x := ha₁ hx
              have h2 : pssEvalPAExpr e₂ (G x) = a₂ x := ha₂ hx
              change max (pssEvalPAExpr e₁ (G x)) (pssEvalPAExpr e₂ (G x)) = a₁ x
              rw [h1, h2, max_eq_left (hGe x hx)]
      | min e₁ e₂ ih₁ ih₂ =>
          intro cells hPart hAffG
          obtain ⟨cells₁, hPart₁, hSub₁, hAff₁⟩ := ih₁ cells hPart hAffG
          have hAffG₁ : ∀ Q₁ ∈ cells₁, ∃ A : R3 →ᵃ[ℝ] (Fin k → ℝ), Set.EqOn G A (polyCellSet Q₁) := by
            intro Q₁ hQ₁
            obtain ⟨H, hH, hSubH⟩ := hSub₁ Q₁ hQ₁
            obtain ⟨A, hA⟩ := hAffG H hH
            exact ⟨A, hA.mono hSubH⟩
          obtain ⟨cells₂, hPart₂, hSub₂, hAff₂⟩ := ih₂ cells₁ hPart₁ hAffG₁
          have hAff₁_on2 : ∀ H₂ ∈ cells₂,
              ∃ a₁ : R3 →ᵃ[ℝ] ℝ, Set.EqOn (fun x => pssEvalPAExpr e₁ (G x)) a₁ (polyCellSet H₂) := by
            intro H₂ hH₂
            obtain ⟨Q₁, hQ₁, h21⟩ := hSub₂ H₂ hH₂
            obtain ⟨a₁, ha₁⟩ := hAff₁ Q₁ hQ₁
            exact ⟨a₁, ha₁.mono h21⟩
          obtain ⟨cells₃, hPart₃, hSub₃₂, hOrd₃⟩ :=
            hOrderTwo (fun x => pssEvalPAExpr e₁ (G x)) (fun x => pssEvalPAExpr e₂ (G x))
              cells₂ hPart₂ hAff₁_on2 hAff₂
          refine ⟨cells₃, hPart₃, ?_, ?_⟩
          · intro W hW
            obtain ⟨H₂, hH₂, h32⟩ := hSub₃₂ W hW
            obtain ⟨Q₁, hQ₁, h21⟩ := hSub₂ H₂ hH₂
            obtain ⟨H, hH, h10⟩ := hSub₁ Q₁ hQ₁
            exact ⟨H, hH, h32.trans (h21.trans h10)⟩
          · intro W hW
            obtain ⟨a₁, a₂, ha₁, ha₂, hCmp⟩ := hOrd₃ W hW
            rcases hCmp with hLe | hGe
            · refine ⟨a₁, fun x hx => ?_⟩
              have h1 : pssEvalPAExpr e₁ (G x) = a₁ x := ha₁ hx
              have h2 : pssEvalPAExpr e₂ (G x) = a₂ x := ha₂ hx
              change min (pssEvalPAExpr e₁ (G x)) (pssEvalPAExpr e₂ (G x)) = a₁ x
              rw [h1, h2, min_eq_left (hLe x hx)]
            · refine ⟨a₂, fun x hx => ?_⟩
              have h1 : pssEvalPAExpr e₁ (G x) = a₁ x := ha₁ hx
              have h2 : pssEvalPAExpr e₂ (G x) = a₂ x := ha₂ hx
              change min (pssEvalPAExpr e₁ (G x)) (pssEvalPAExpr e₂ (G x)) = a₂ x
              rw [h1, h2, min_eq_right (hGe x hx)]
    have hFoldCoords : ∀ r : ℕ, r ≤ m →
        ∃ cells_r : List PolyCell3,
          IsPolyCellPartition X cells_r ∧
          (∀ Q ∈ cells_r, ∃ H ∈ cells₀, polyCellSet Q ⊆ polyCellSet H) ∧
          (∀ Q ∈ cells_r, ∀ i : Fin m, i.val < r →
            ∃ a : R3 →ᵃ[ℝ] ℝ,
              Set.EqOn (fun x => pssEvalPAExpr (es i) (G x)) a (polyCellSet Q)) := by
      intro r
      induction r with
      | zero =>
          intro _
          exact ⟨cells₀, hPart₀, fun Q hQ => ⟨Q, hQ, Set.Subset.rfl⟩,
            fun _ _ i hi => absurd hi (Nat.not_lt_zero _)⟩
      | succ r ih =>
          intro hr1
          obtain ⟨cells_r, hPart_r, hSub_r, hAff_r⟩ := ih (Nat.le_of_succ_le hr1)
          have hAffG_r : ∀ Q ∈ cells_r, ∃ A : R3 →ᵃ[ℝ] (Fin k → ℝ), Set.EqOn G A (polyCellSet Q) := by
            intro Q hQ
            obtain ⟨H, hH, hSubH⟩ := hSub_r Q hQ
            obtain ⟨A, hA⟩ := hAffG₀ H hH
            exact ⟨A, hA.mono hSubH⟩
          let idx_r : Fin m := ⟨r, hr1⟩
          obtain ⟨cells_next, hPart_next, hSub_next, hAff_next⟩ :=
            hExprRefine (es idx_r) cells_r hPart_r hAffG_r
          refine ⟨cells_next, hPart_next, ?_, ?_⟩
          · intro W hW
            obtain ⟨Q, hQ, hWQ⟩ := hSub_next W hW
            obtain ⟨H, hH, hQH⟩ := hSub_r Q hQ
            exact ⟨H, hH, hWQ.trans hQH⟩
          · intro W hW i hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
            · obtain ⟨Q, hQ, hWQ⟩ := hSub_next W hW
              obtain ⟨a, ha⟩ := hAff_r Q hQ i hlt
              exact ⟨a, ha.mono hWQ⟩
            · have hi_eq : i = idx_r := Fin.ext heq
              rw [hi_eq]
              exact hAff_next W hW
    obtain ⟨cells_m, hPart_m, _, hAff_m⟩ := hFoldCoords m le_rfl
    refine ⟨hContComp, cells_m, hPart_m, fun Q hQ => ?_⟩
    let a_Q : Fin m → (R3 →ᵃ[ℝ] ℝ) := fun i => Classical.choose (hAff_m Q hQ i i.isLt)
    refine ⟨AffineMap.pi a_Q, fun x hx => ?_⟩
    funext i
    rw [AffineMap.pi_apply]
    exact Classical.choose_spec (hAff_m Q hQ i i.isLt) hx

  let tetBaryLin : Tet3 → (R3 →ₗ[ℝ] (Fin 4 → ℝ)) := fun T =>
    { toFun := fun x =>
        let l₁ := inner ℝ (tetNormal1 T) x / tetDet T
        let l₂ := inner ℝ (tetNormal2 T) x / tetDet T
        let l₃ := inner ℝ (tetNormal3 T) x / tetDet T
        ![-l₁ - l₂ - l₃, l₁, l₂, l₃]
      map_add' := fun x y => by
        ext q
        fin_cases q <;>
          simp [inner_add_right, add_div] <;>
          ring
      map_smul' := fun r x => by
        ext q
        fin_cases q <;>
          simp [inner_smul_right] <;>
          ring }

  let tetBaryAffVec : Tet3 → (R3 →ᵃ[ℝ] (Fin 4 → ℝ)) := fun T =>
    (tetBaryLin T).toAffineMap + AffineMap.const ℝ R3 (pssTetBaryVec T 0)

  have hBaryAffEq : ∀ (T : Tet3), (tetBaryAffVec T : R3 → (Fin 4 → ℝ)) = pssTetBaryVec T := by
    intro T
    funext y q
    change tetBaryLin T y q + pssTetBaryVec T 0 q = pssTetBaryVec T y q
    fin_cases q <;>
      simp [tetBaryLin, pssTetBaryVec, tetBary0, tetBary1, tetBary2, tetBary3, inner_sub_right] <;>
      ring

  have hBaryAffApp : ∀ (T : Tet3) (y : R3), tetBaryAffVec T y = pssTetBaryVec T y :=
    fun T y => congrFun (hBaryAffEq T) y

  have hConj2 : ∀ (T : Tet3) (X : Set R3) (Θ_inv : R3 → R3),
      IsPiecewiseAffineMapOn X Θ_inv →
      IsZHChartPAOn X (pssTetBaryVec T ∘ Θ_inv) := by
    intro T X Θ_inv ⟨hContΘ, cells, hPart, hAffΘ⟩
    have hContBary : Continuous (pssTetBaryVec T) := by
      rw [← hBaryAffEq T]
      exact (tetBaryAffVec T).continuous_of_finiteDimensional
    refine ⟨hContBary.comp_continuousOn hContΘ, cells, hPart, fun H hH => ?_⟩
    obtain ⟨A_H, hEq_H⟩ := hAffΘ H hH
    refine ⟨(tetBaryAffVec T).comp A_H, fun x hx => ?_⟩
    change pssTetBaryVec T (Θ_inv x) = ((tetBaryAffVec T).comp A_H) x
    rw [AffineMap.comp_apply, hBaryAffApp T, hEq_H hx]

  have hCrossDet : ∀ a b w : R3, inner ℝ (crossR3 a b) w = det3Vec w a b := by
    intro a b w
    unfold crossR3 det3Vec
    obtain ⟨m0, m1, m2⟩ :=
      hMkR3 (a 1 * b 2 - a 2 * b 1) (a 2 * b 0 - a 0 * b 2) (a 0 * b 1 - a 1 * b 0)
    rw [hInnerR3, m0, m1, m2]
    ring

  have hDetCyc2 : ∀ u₁ v u₃ : R3, det3Vec v u₃ u₁ = det3Vec u₁ v u₃ := by
    intro u₁ v u₃; unfold det3Vec; ring

  have hDetCyc3 : ∀ u₁ u₂ v : R3, det3Vec v u₁ u₂ = det3Vec u₁ u₂ v := by
    intro u₁ u₂ v; unfold det3Vec; ring

  have hCramer : ∀ u₁ u₂ u₃ v : R3,
      det3Vec u₁ u₂ u₃ • v =
        det3Vec v u₂ u₃ • u₁ + det3Vec u₁ v u₃ • u₂ + det3Vec u₁ u₂ v • u₃ := by
    intro u₁ u₂ u₃ v
    ext i
    fin_cases i
    · change (det3Vec u₁ u₂ u₃ • v) 0 =
        (det3Vec v u₂ u₃ • u₁ + det3Vec u₁ v u₃ • u₂ + det3Vec u₁ u₂ v • u₃) 0
      simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · change (det3Vec u₁ u₂ u₃ • v) 1 =
        (det3Vec v u₂ u₃ • u₁ + det3Vec u₁ v u₃ • u₂ + det3Vec u₁ u₂ v • u₃) 1
      simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · change (det3Vec u₁ u₂ u₃ • v) 2 =
        (det3Vec v u₂ u₃ • u₁ + det3Vec u₁ v u₃ • u₂ + det3Vec u₁ u₂ v • u₃) 2
      simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring

  have hBarySum1 : ∀ (T : Tet3) (y : R3), ∑ q : Fin 4, pssTetBaryVec T y q = 1 := by
    intro T y
    rw [Fin.sum_univ_four]
    simp [pssTetBaryVec, tetBary0]
    ring

  have hTetAffEq : ∀ (A B : Tet3) (x : R3),
      tetAffineMap A B x = pssTetEval B (pssTetBaryVec A x) := by
    intro A B x
    change tetLinearPart A B x + (B.1 - tetLinearPart A B A.1) =
      pssTetEval B (pssTetBaryVec A x)
    have hSubLin : tetLinearPart A B x + (B.1 - tetLinearPart A B A.1) =
        B.1 + tetLinearPart A B (x - A.1) := by
      rw [map_sub]
      abel
    rw [hSubLin]
    change B.1 + (tetBary1 A x • (B.2.1 - B.1) + tetBary2 A x • (B.2.2.1 - B.1) +
        tetBary3 A x • (B.2.2.2 - B.1)) =
      (1 - tetBary1 A x - tetBary2 A x - tetBary3 A x) • B.1 +
        tetBary1 A x • B.2.1 + tetBary2 A x • B.2.2.1 + tetBary3 A x • B.2.2.2
    simp only [smul_sub, sub_smul, one_smul]
    abel

  have hConj3 : ∀ (T : Tet3), 0 < tetDet T →
      (∀ y : R3, y ∈ polyCellSet (tetCell T) ↔
        (∀ q : Fin 4, 0 ≤ pssTetBaryVec T y q) ∧ ∑ q : Fin 4, pssTetBaryVec T y q = 1) ∧
      (∀ y : R3, y ∈ interior (polyCellSet (tetCell T)) ↔
        ∀ q : Fin 4, 0 < pssTetBaryVec T y q) ∧
      (∀ b : Fin 4 → ℝ, ∑ q : Fin 4, b q = 1 → pssTetBaryVec T (pssTetEval T b) = b) ∧
      (∀ y : R3, pssTetEval T (pssTetBaryVec T y) = y) := by
    intro T hDet
    have hDetNe : tetDet T ≠ 0 := ne_of_gt hDet
    let u₁ : R3 := T.2.1 - T.1
    let u₂ : R3 := T.2.2.1 - T.1
    let u₃ : R3 := T.2.2.2 - T.1
    have hEvalBary : ∀ y : R3, pssTetEval T (pssTetBaryVec T y) = y := by
      intro y
      have hc := hCramer u₁ u₂ u₃ (y - T.1)
      have hn1 : det3Vec (y - T.1) u₂ u₃ = inner ℝ (tetNormal1 T) (y - T.1) :=
        (hCrossDet u₂ u₃ (y - T.1)).symm
      have hn2 : det3Vec u₁ (y - T.1) u₃ = inner ℝ (tetNormal2 T) (y - T.1) := by
        rw [← hDetCyc2]
        exact (hCrossDet u₃ u₁ (y - T.1)).symm
      have hn3 : det3Vec u₁ u₂ (y - T.1) = inner ℝ (tetNormal3 T) (y - T.1) := by
        rw [← hDetCyc3]
        exact (hCrossDet u₁ u₂ (y - T.1)).symm
      have hc' : tetDet T • (y - T.1) =
          inner ℝ (tetNormal1 T) (y - T.1) • u₁ +
          inner ℝ (tetNormal2 T) (y - T.1) • u₂ +
          inner ℝ (tetNormal3 T) (y - T.1) • u₃ := by
        simpa only [tetDet, u₁, u₂, u₃, hn1, hn2, hn3] using hc
      have hDiff : y - T.1 =
          tetBary1 T y • u₁ + tetBary2 T y • u₂ + tetBary3 T y • u₃ := by
        have hmul := congrArg ((tetDet T)⁻¹ • ·) hc'
        rw [inv_smul_smul₀ hDetNe, smul_add, smul_add,
            smul_smul, smul_smul, smul_smul] at hmul
        simpa only [tetBary1, tetBary2, tetBary3, inv_mul_eq_div] using hmul
      have hExpand : pssTetEval T (pssTetBaryVec T y) =
          T.1 + (tetBary1 T y • u₁ + tetBary2 T y • u₂ + tetBary3 T y • u₃) := by
        change (1 - tetBary1 T y - tetBary2 T y - tetBary3 T y) • T.1 +
            tetBary1 T y • T.2.1 + tetBary2 T y • T.2.2.1 + tetBary3 T y • T.2.2.2 =
          T.1 + (tetBary1 T y • (T.2.1 - T.1) + tetBary2 T y • (T.2.2.1 - T.1) +
            tetBary3 T y • (T.2.2.2 - T.1))
        simp only [smul_sub, sub_smul, one_smul]
        abel
      rw [hExpand, ← hDiff]
      abel
    have hBaryEval : ∀ b : Fin 4 → ℝ,
        ∑ q : Fin 4, b q = 1 → pssTetBaryVec T (pssTetEval T b) = b := by
      intro b hb
      rw [Fin.sum_univ_four] at hb
      have hb0 : b 0 = 1 - b 1 - b 2 - b 3 := by linarith
      have hDiff : pssTetEval T b - T.1 = b 1 • u₁ + b 2 • u₂ + b 3 • u₃ := by
        dsimp only [pssTetEval, u₁, u₂, u₃]
        rw [hb0]
        simp only [smul_sub, sub_smul, one_smul]
        abel
      have hd1 : tetBary1 T (pssTetEval T b) = b 1 := by
        dsimp only [tetBary1, tetNormal1]
        rw [hDiff, inner_add_right, inner_add_right,
            inner_smul_right, inner_smul_right, inner_smul_right,
            hCrossDet, hCrossDet, hCrossDet]
        have hz1 : det3Vec u₁ u₂ u₃ = tetDet T := rfl
        have hz2 : det3Vec u₂ u₂ u₃ = 0 := by unfold det3Vec; ring
        have hz3 : det3Vec u₃ u₂ u₃ = 0 := by unfold det3Vec; ring
        rw [hz1, hz2, hz3]
        field_simp [hDetNe]
        ring
      have hd2 : tetBary2 T (pssTetEval T b) = b 2 := by
        dsimp only [tetBary2, tetNormal2]
        rw [hDiff, inner_add_right, inner_add_right,
            inner_smul_right, inner_smul_right, inner_smul_right,
            hCrossDet, hCrossDet, hCrossDet]
        have hz1 : det3Vec u₁ u₃ u₁ = 0 := by unfold det3Vec; ring
        have hz2 : det3Vec u₂ u₃ u₁ = tetDet T := hDetCyc2 u₁ u₂ u₃
        have hz3 : det3Vec u₃ u₃ u₁ = 0 := by unfold det3Vec; ring
        rw [hz1, hz2, hz3]
        field_simp [hDetNe]
        ring
      have hd3 : tetBary3 T (pssTetEval T b) = b 3 := by
        dsimp only [tetBary3, tetNormal3]
        rw [hDiff, inner_add_right, inner_add_right,
            inner_smul_right, inner_smul_right, inner_smul_right,
            hCrossDet, hCrossDet, hCrossDet]
        have hz1 : det3Vec u₁ u₁ u₂ = 0 := by unfold det3Vec; ring
        have hz2 : det3Vec u₂ u₁ u₂ = 0 := by unfold det3Vec; ring
        have hz3 : det3Vec u₃ u₁ u₂ = tetDet T := hDetCyc3 u₁ u₂ u₃
        rw [hz1, hz2, hz3]
        field_simp [hDetNe]
        ring
      funext q
      fin_cases q
      · change 1 - tetBary1 T (pssTetEval T b) - tetBary2 T (pssTetEval T b) -
            tetBary3 T (pssTetEval T b) = b 0
        rw [hd1, hd2, hd3, hb0]
      · exact hd1
      · exact hd2
      · exact hd3
    have hCellChar : ∀ y : R3, y ∈ polyCellSet (tetCell T) ↔
        (∀ q : Fin 4, 0 ≤ pssTetBaryVec T y q) ∧ ∑ q : Fin 4, pssTetBaryVec T y q = 1 := by
      intro y
      have hMemIff : y ∈ polyCellSet (tetCell T) ↔
          inner ℝ (-tetNormal1 T) y ≤ inner ℝ (-tetNormal1 T) T.1 ∧
          inner ℝ (-tetNormal2 T) y ≤ inner ℝ (-tetNormal2 T) T.1 ∧
          inner ℝ (-tetNormal3 T) y ≤ inner ℝ (-tetNormal3 T) T.1 ∧
          inner ℝ (tetNormal0 T) y ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T := by
        simp only [polyCellSet, tetCell, Set.mem_ofPred_eq,
          List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      rw [hMemIff]
      have hIneqK : ∀ n : R3,
          (inner ℝ (-n) y ≤ inner ℝ (-n) T.1) ↔ 0 ≤ inner ℝ n (y - T.1) / tetDet T := by
        intro n
        rw [inner_neg_left, inner_neg_left]
        have hsub : inner ℝ n (y - T.1) = inner ℝ n y - inner ℝ n T.1 := inner_sub_right n y T.1
        constructor
        · intro h
          exact div_nonneg (by linarith) (le_of_lt hDet)
        · intro h
          have hnn : 0 ≤ inner ℝ n (y - T.1) := by
            have := mul_nonneg h (le_of_lt hDet)
            rwa [div_mul_cancel₀ _ hDetNe] at this
          linarith
      have hIneq0 : (inner ℝ (tetNormal0 T) y ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T) ↔
          0 ≤ tetBary0 T y := by
        have hSumN : inner ℝ (tetNormal0 T) y - inner ℝ (tetNormal0 T) T.1 =
            inner ℝ (tetNormal1 T) (y - T.1) +
            inner ℝ (tetNormal2 T) (y - T.1) +
            inner ℝ (tetNormal3 T) (y - T.1) := by
          calc inner ℝ (tetNormal0 T) y - inner ℝ (tetNormal0 T) T.1
              = inner ℝ (tetNormal0 T) (y - T.1) := (inner_sub_right _ _ _).symm
            _ = inner ℝ (tetNormal1 T + tetNormal2 T + tetNormal3 T) (y - T.1) := rfl
            _ = inner ℝ (tetNormal1 T) (y - T.1) + inner ℝ (tetNormal2 T) (y - T.1) +
                  inner ℝ (tetNormal3 T) (y - T.1) := by
                rw [inner_add_left, inner_add_left]
        have hB0Eq : tetBary0 T y =
            (tetDet T - (inner ℝ (tetNormal1 T) (y - T.1) +
              inner ℝ (tetNormal2 T) (y - T.1) +
              inner ℝ (tetNormal3 T) (y - T.1))) / tetDet T := by
          dsimp only [tetBary0, tetBary1, tetBary2, tetBary3]
          field_simp [hDetNe]
          ring
        rw [hB0Eq]
        constructor
        · intro h
          exact div_nonneg (by linarith) (le_of_lt hDet)
        · intro h
          have hnn := mul_nonneg h (le_of_lt hDet)
          rw [div_mul_cancel₀ _ hDetNe] at hnn
          linarith
      rw [hIneqK (tetNormal1 T), hIneqK (tetNormal2 T), hIneqK (tetNormal3 T), hIneq0]
      change (0 ≤ tetBary1 T y ∧ 0 ≤ tetBary2 T y ∧ 0 ≤ tetBary3 T y ∧ 0 ≤ tetBary0 T y) ↔
        (∀ q : Fin 4, 0 ≤ pssTetBaryVec T y q) ∧ ∑ q : Fin 4, pssTetBaryVec T y q = 1
      constructor
      · rintro ⟨h1, h2, h3, h0⟩
        refine ⟨fun q => ?_, hBarySum1 T y⟩
        fin_cases q
        · exact h0
        · exact h1
        · exact h2
        · exact h3
      · rintro ⟨hq, _⟩
        exact ⟨hq 1, hq 2, hq 3, hq 0⟩
    have hIntChar : ∀ y : R3, y ∈ interior (polyCellSet (tetCell T)) ↔
        ∀ q : Fin 4, 0 < pssTetBaryVec T y q := by
      let U_pos : Set R3 := {z : R3 | ∀ q : Fin 4, 0 < pssTetBaryVec T z q}
      have hOpenU : IsOpen U_pos := by
        have hEqU : U_pos = ⋂ q : Fin 4, {z : R3 | 0 < pssTetBaryVec T z q} := by
          ext z
          simp [U_pos]
        rw [hEqU]
        refine isOpen_iInter_of_finite fun q => ?_
        have hContQ : Continuous (fun z : R3 => pssTetBaryVec T z q) := by
          rw [← hBaryAffEq T]
          exact (continuous_apply q).comp (tetBaryAffVec T).continuous_of_finiteDimensional
        exact isOpen_lt continuous_const hContQ
      have hSubU : U_pos ⊆ interior (polyCellSet (tetCell T)) := by
        refine interior_maximal (fun z hz => ?_) hOpenU
        rw [hCellChar]
        exact ⟨fun q => le_of_lt (hz q), hBarySum1 T z⟩
      intro y
      constructor
      · intro hy q
        obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
        let d_q : Fin 4 → ℝ := fun r => if r = q then -3 else 1
        have hd_sum : ∑ r : Fin 4, d_q r = 0 := by
          rw [Fin.sum_univ_four]
          dsimp only [d_q]
          fin_cases q <;> simp <;> norm_num
        let w_q : R3 := pssTetEval T d_q
        have hDenPos : 0 < 2 * (‖w_q‖ + 1) := by linarith [norm_nonneg w_q]
        let δ : ℝ := ε / (2 * (‖w_q‖ + 1))
        have hδ : 0 < δ := div_pos hε hDenPos
        let b_pert : Fin 4 → ℝ := fun r => pssTetBaryVec T y r + δ * d_q r
        have hb_sum : ∑ r : Fin 4, b_pert r = 1 := by
          simp only [b_pert, Finset.sum_add_distrib, ← Finset.mul_sum, hBarySum1 T y, hd_sum]
          ring
        let z : R3 := pssTetEval T b_pert
        have hz_eq : z = y + δ • w_q := by
          have hLin : z = pssTetEval T (pssTetBaryVec T y) + δ • w_q := by
            dsimp only [z, b_pert, w_q, pssTetEval]
            simp only [add_smul, mul_smul, smul_add]
            abel
          rw [hLin, hEvalBary y]
        have hz_ball : z ∈ Metric.ball y ε := by
          rw [Metric.mem_ball, dist_eq_norm, hz_eq, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (le_of_lt hδ)]
          have hMulEq : δ * (2 * (‖w_q‖ + 1)) = ε := div_mul_cancel₀ ε (ne_of_gt hDenPos)
          have hnn : 0 ≤ δ * ‖w_q‖ := mul_nonneg (le_of_lt hδ) (norm_nonneg w_q)
          nlinarith
        have hz_cell : z ∈ polyCellSet (tetCell T) := hBall hz_ball
        have hz_nn : 0 ≤ pssTetBaryVec T z q := ((hCellChar z).mp hz_cell).1 q
        have hz_bary : pssTetBaryVec T z = b_pert := hBaryEval b_pert hb_sum
        rw [hz_bary] at hz_nn
        have hb_q : b_pert q = pssTetBaryVec T y q - 3 * δ := by
          dsimp only [b_pert, d_q]
          simp only [ ↓reduceIte]
          ring
        linarith
      · intro hy
        exact hSubU hy
    exact ⟨hCellChar, hIntChar, hBaryEval, hEvalBary⟩

  have hConj4 : ∀ (m : ℕ) (pos : Fin m → R3) (τ : Fin m × Fin m × Fin m × Fin m)
      (Y : Set R3) (F : R3 → R3),
      0 < tetDet (pos τ.1, pos τ.2.1, pos τ.2.2.1, pos τ.2.2.2) →
      Convex ℝ Y →
      pos τ.1 ∈ Y → pos τ.2.1 ∈ Y → pos τ.2.2.1 ∈ Y → pos τ.2.2.2 ∈ Y →
      IsPiecewiseAffineMapOn Y F →
      IsPiecewiseAffineMapOn stdTetSet3
        (F ∘ (Fintype.linearCombination ℝ pos) ∘ zhStdTetEmbed m τ) := by
    intro m pos τ Y F hDetτ hConvY hp1 hp2 hp3 hp4 hPAY
    let T_std : Tet3 := (BraidClosure.mkR3 0 0 0, e₀, e₁, e₂)
    have hDetStd : 0 < tetDet T_std := by
      simp [T_std, e₀, e₁, e₂, tetDet, det3Vec, BraidClosure.mkR3]
    obtain ⟨hCellStd, hIntStd, hBaryEvalStd, hEvalBaryStd⟩ := hConj3 T_std hDetStd
    have hStdBaryOf : ∀ u : R3,
        pssTetBaryVec T_std u = ![1 - u 0 - u 1 - u 2, u 0, u 1, u 2] := by
      intro u
      let b_u : Fin 4 → ℝ := ![1 - u 0 - u 1 - u 2, u 0, u 1, u 2]
      have hb_sum : ∑ q : Fin 4, b_u q = 1 := by
        rw [Fin.sum_univ_four]
        simp [b_u]
        ring
      have hEvalEq : pssTetEval T_std b_u = u := by
        ext i
        fin_cases i <;> simp [pssTetEval, T_std, e₀, e₁, e₂, b_u, BraidClosure.mkR3]
      calc pssTetBaryVec T_std u
          = pssTetBaryVec T_std (pssTetEval T_std b_u) := by rw [hEvalEq]
        _ = b_u := hBaryEvalStd b_u hb_sum
    have hPolyCellStdEq : polyCellSet (tetCell T_std) = stdTetSet3 := by
      ext u
      rw [hCellStd u, hStdBaryOf u]
      simp only [stdTetSet3, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hq, _⟩
        have h0 := hq 0
        have h1 := hq 1
        have h2 := hq 2
        have h3 := hq 3
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        change 0 ≤ u 1 at h2
        change 0 ≤ u 2 at h3
        exact ⟨h1, h2, h3, by linarith⟩
      · rintro ⟨hu0, hu1, hu2, hus⟩
        refine ⟨fun q => ?_, by rw [Fin.sum_univ_four]; simp; ring⟩
        fin_cases q <;> simp <;> linarith
    have hPartStd : IsPolyCellPartition stdTetSet3 [tetCell T_std] := by
      refine ⟨?_, ?_, ?_⟩
      · intro H hH
        simp only [List.mem_singleton] at hH
        subst hH
        let c₀ : R3 := pssTetEval T_std (fun _ => (1 / 4 : ℝ))
        have hc_bary : pssTetBaryVec T_std c₀ = (fun _ => (1 / 4 : ℝ)) := by
          apply hBaryEvalStd
          rw [Fin.sum_univ_four]
          norm_num
        refine ⟨c₀, (hIntStd c₀).mpr (fun q => ?_)⟩
        rw [hc_bary]
        norm_num
      · intro i j hij
        exact False.elim (hij (Fin.ext (by
          have hi : i.val < 1 := i.isLt
          have hj : j.val < 1 := j.isLt
          omega)))
      · ext x
        simp [hPolyCellStdEq]
    let T_τ : Tet3 := (pos τ.1, pos τ.2.1, pos τ.2.2.1, pos τ.2.2.2)
    obtain ⟨_, _, hBaryEvalτ, hEvalBaryτ⟩ := hConj3 T_τ hDetτ
    let E : R3 →ᵃ[ℝ] R3 := tetAffineMap T_std T_τ
    let E_inv : R3 →ᵃ[ℝ] R3 := tetAffineMap T_τ T_std
    have hLeftE : ∀ u : R3, E_inv (E u) = u := by
      intro u
      dsimp only [E, E_inv]
      rw [hTetAffEq T_τ T_std (tetAffineMap T_std T_τ u),
          hTetAffEq T_std T_τ u,
          hBaryEvalτ (pssTetBaryVec T_std u) (hBarySum1 T_std u),
          hEvalBaryStd u]
    have hRightE : ∀ y : R3, E (E_inv y) = y := by
      intro y
      dsimp only [E, E_inv]
      rw [hTetAffEq T_std T_τ (tetAffineMap T_τ T_std y),
          hTetAffEq T_τ T_std y,
          hBaryEvalStd (pssTetBaryVec T_τ y) (hBarySum1 T_τ y),
          hEvalBaryτ y]
    have hEU_formula : ∀ u : R3,
        E u = (1 - u 0 - u 1 - u 2) • pos τ.1 + u 0 • pos τ.2.1 +
          u 1 • pos τ.2.2.1 + u 2 • pos τ.2.2.2 := by
      intro u
      dsimp only [E]
      rw [hTetAffEq T_std T_τ u, hStdBaryOf u]
      rfl
    have hCompEq : F ∘ (Fintype.linearCombination ℝ pos) ∘ zhStdTetEmbed m τ = F ∘ E := by
      funext u
      simp only [Function.comp_apply]
      congr 1
      unfold zhStdTetEmbed zhTetBaryComb
      rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
      simp only [Fintype.linearCombination_apply_single, one_smul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hEU_formula u]
      rfl
    have hCompInv : (F ∘ E) ∘ E_inv = F := by
      funext y
      simp [Function.comp_apply, hRightE y]
    have hPA_img : IsPiecewiseAffineMapOn (E_inv '' Y) (F ∘ E) := by
      refine hRestrPull.2 Y E_inv E (F ∘ E) hRightE hLeftE ?_
      rwa [hCompInv]
    have hSubStd : stdTetSet3 ⊆ E_inv '' Y := by
      intro u ⟨hu0, hu1, hu2, hus⟩
      let w : Fin 4 → ℝ := ![1 - u 0 - u 1 - u 2, u 0, u 1, u 2]
      let z_v : Fin 4 → R3 := ![pos τ.1, pos τ.2.1, pos τ.2.2.1, pos τ.2.2.2]
      have hw_nn : ∀ q ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w q := by
        intro q _
        fin_cases q <;> simp [w] <;> linarith
      have hw_sum : ∑ q ∈ (Finset.univ : Finset (Fin 4)), w q = 1 := by
        rw [Fin.sum_univ_four]
        simp [w]
        ring
      have hz_mem : ∀ q ∈ (Finset.univ : Finset (Fin 4)), z_v q ∈ Y := by
        intro q _
        fin_cases q <;> simp [z_v, hp1, hp2, hp3, hp4]
      have hSumMem : ∑ q ∈ (Finset.univ : Finset (Fin 4)), w q • z_v q ∈ Y :=
        hConvY.sum_mem hw_nn hw_sum hz_mem
      have hSumEqE : ∑ q ∈ (Finset.univ : Finset (Fin 4)), w q • z_v q = E u := by
        rw [Fin.sum_univ_four, hEU_formula u]
        rfl
      rw [hSumEqE] at hSumMem
      exact ⟨E u, hSumMem, hLeftE u⟩
    rw [hCompEq]
    exact hRestrPull.1 stdTetSet3 (E_inv '' Y) [tetCell T_std] (F ∘ E) hPartStd hSubStd hPA_img

  exact ⟨hConj1, hConj2, hConj3, hConj4⟩


theorem pss_old_tet0_vertex_linear_star_bij : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (r : Fin 4),
      IsZHOrientablePLMan3 W₁₁ →
      t₀ ∈ W₁₁.tets →
      let M₀ := pssCombMan W₁₁ t₀
      let v_r : Fin W₁₁.n := ![t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2] r
      let v : Fin M₀.n := pssVertOld W₁₁.n v_r
      ∃ (L_Vr : (Fin M₀.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (pos_3d : Fin M₀.n → R3)
        (es_Vr : Fin M₀.n → PSSPAExpr W₁₁.n),
        let G_Vr : (Fin W₁₁.n → ℝ) → (Fin M₀.n → ℝ) := fun z i => pssEvalPAExpr (es_Vr i) z
        L_Vr (Pi.single v 1) = Pi.single v_r 1 ∧
        (∀ w : Fin M₀.n → ℝ, L_Vr w v_r = w v) ∧
        Set.MapsTo L_Vr (M₀.closedStar v) (W₁₁.closedStar v_r) ∧
        Set.MapsTo G_Vr (W₁₁.closedStar v_r) (M₀.closedStar v) ∧
        (∀ w ∈ M₀.closedStar v, G_Vr (L_Vr w) = w) ∧
        (∀ z ∈ W₁₁.closedStar v_r, L_Vr (G_Vr z) = z) ∧
        (∀ τ ∈ M₀.tets, v ∈ zhTetFinset τ →
          (∃ t ∈ W₁₁.tets, v_r ∈ zhTetFinset t ∧
            L_Vr ∘ zhStdTetEmbed M₀.n τ = zhStdTetEmbed W₁₁.n t) ∨
          (0 < tetDet (pos_3d τ.1, pos_3d τ.2.1, pos_3d τ.2.2.1, pos_3d τ.2.2.2) ∧
           pos_3d τ.1 ∈ stdTetSet3 ∧
           pos_3d τ.2.1 ∈ stdTetSet3 ∧
           pos_3d τ.2.2.1 ∈ stdTetSet3 ∧
           pos_3d τ.2.2.2 ∈ stdTetSet3 ∧
           L_Vr ∘ zhStdTetEmbed M₀.n τ =
             zhStdTetEmbed W₁₁.n t₀ ∘ (Fintype.linearCombination ℝ pos_3d) ∘ zhStdTetEmbed M₀.n τ)) :=
by
  intro W₁₁ t₀ r hMan ht₀ M₀ v_r v
  let S_init : Fin 8 → Bool := fun x => decide (x.val < 4)
  let T₀ : List (Fin 8 → Bool) := [S_init]
  let T₁ := pssOldTet0_StepSubdiv8 1 2 3 4 T₀
  let T₂ := pssOldTet0_StepSubdiv8 1 2 4 5 T₁
  let T₃ := pssOldTet0_StepSubdiv8 1 4 5 6 T₂
  let T₄ := pssOldTet0_StepSubdiv8 4 5 6 7 T₃
  let univTets : Fin 4 → List (Fin 8 → Bool) := fun r' =>
    match r'.val with | 0 => T₄ | 1 => T₃ | 2 => T₂ | _ => T₁
  let inTetBool : Fin 8 → (Fin 8 × Fin 8 × Fin 8 × Fin 8) → Bool := fun y σ =>
    (y == σ.1) || (y == σ.2.1) || (y == σ.2.2.1) || (y == σ.2.2.2)
  let eqShellSet : Fin 4 → (Fin 8 → Bool) → (Fin 8 × Fin 8 × Fin 8 × Fin 8) → Bool :=
    fun r' S σ => (List.finRange 8).all (fun y => S (pssOldTet0_ShellToSlot8 r' y) == inTetBool y σ)

  have hFr0B : (T₀.all fun S => S 4 == false) = true := by dsimp only [T₀, S_init]; decide
  have hFr1B : (T₁.all fun S => S 5 == false) = true := by dsimp only [T₀, T₁, S_init]; decide
  have hFr2B : (T₂.all fun S => S 6 == false) = true := by dsimp only [T₀, T₁, T₂, S_init]; decide
  have hFr3B : (T₃.all fun S => S 7 == false) = true := by dsimp only [T₀, T₁, T₂, T₃, S_init]; decide
  have hFr0 : ∀ S ∈ T₀, S 4 = false := fun S hS => beq_iff_eq.mp (List.all_eq_true.mp hFr0B S hS)
  have hFr1 : ∀ S ∈ T₁, S 5 = false := fun S hS => beq_iff_eq.mp (List.all_eq_true.mp hFr1B S hS)
  have hFr2 : ∀ S ∈ T₂, S 6 = false := fun S hS => beq_iff_eq.mp (List.all_eq_true.mp hFr2B S hS)
  have hFr3 : ∀ S ∈ T₃, S 7 = false := fun S hS => beq_iff_eq.mp (List.all_eq_true.mp hFr3B S hS)

  have hUnivToShellBool : ∀ r' : Fin 4,
      (univTets r').all (fun S =>
        (pssLayer12 pssOldTet0_O8 pssOldTet0_M8).any (fun σ =>
          inTetBool (pssOldTet0_O8 r') σ && eqShellSet r' S σ)) = true := by
    intro r'; fin_cases r' <;>
      dsimp only [T₀, T₁, T₂, T₃, T₄, S_init, univTets, inTetBool, eqShellSet] <;> decide
  have hShellToUnivBool : ∀ r' : Fin 4,
      (pssLayer12 pssOldTet0_O8 pssOldTet0_M8).all (fun σ =>
        !(inTetBool (pssOldTet0_O8 r') σ) ||
        (univTets r').any (fun S => eqShellSet r' S σ)) = true := by
    intro r'; fin_cases r' <;>
      dsimp only [T₀, T₁, T₂, T₃, T₄, S_init, univTets, inTetBool, eqShellSet] <;> decide

  have hInTetIff : ∀ (y : Fin 8) (σ : Fin 8 × Fin 8 × Fin 8 × Fin 8),
      inTetBool y σ = true ↔ y ∈ zhTetFinset σ := by
    intro y σ
    simp only [inTetBool, zhTetFinset, Bool.or_eq_true, beq_iff_eq,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hEqShellIff : ∀ (S : Fin 8 → Bool) (σ : Fin 8 × Fin 8 × Fin 8 × Fin 8),
      eqShellSet r S σ = true → ∀ y : Fin 8, S (pssOldTet0_ShellToSlot8 r y) = inTetBool y σ := by
    intro S σ hEq y
    exact beq_iff_eq.mp (List.all_eq_true.mp hEq y (List.mem_finRange y))

  have hUnivToShell : ∀ S ∈ univTets r,
      ∃ σ ∈ pssLayer12 pssOldTet0_O8 pssOldTet0_M8,
        pssOldTet0_O8 r ∈ zhTetFinset σ ∧
        (∀ y : Fin 8, S (pssOldTet0_ShellToSlot8 r y) = inTetBool y σ) := by
    intro S hS
    have h1 := List.all_eq_true.mp (hUnivToShellBool r) S hS
    obtain ⟨σ, hσ, hand⟩ := List.any_eq_true.mp h1
    obtain ⟨hIn, hEq⟩ := Bool.and_eq_true_iff.mp hand
    exact ⟨σ, hσ, (hInTetIff _ σ).mp hIn, hEqShellIff S σ hEq⟩

  have hShellToUniv : ∀ σ ∈ pssLayer12 pssOldTet0_O8 pssOldTet0_M8,
      pssOldTet0_O8 r ∈ zhTetFinset σ →
      ∃ S ∈ univTets r, ∀ y : Fin 8, S (pssOldTet0_ShellToSlot8 r y) = inTetBool y σ := by
    intro σ hσ hrσ
    have h1 := List.all_eq_true.mp (hShellToUnivBool r) σ hσ
    have hIn : inTetBool (pssOldTet0_O8 r) σ = true := (hInTetIff _ σ).mpr hrσ
    rw [hIn, Bool.not_true, Bool.false_or] at h1
    obtain ⟨S, hS, hEq⟩ := List.any_eq_true.mp h1
    exact ⟨S, hS, hEqShellIff S σ hEq⟩

  have hSlotLR : ∀ x : Fin 8, pssOldTet0_ShellToSlot8 r (pssOldTet0_SlotToShell8 r x) = x := by
    intro x; fin_cases r <;> fin_cases x <;> rfl
  have hSlotRL : ∀ x : Fin 8, pssOldTet0_SlotToShell8 r (pssOldTet0_ShellToSlot8 r x) = x := by
    intro x; fin_cases r <;> fin_cases x <;> rfl
  let slotEquiv : Fin 8 ≃ Fin 8 := {
    toFun := pssOldTet0_SlotToShell8 r
    invFun := pssOldTet0_ShellToSlot8 r
    left_inv := hSlotLR
    right_inv := hSlotRL
  }
  have hPermLR : ∀ q : Fin 4, pssOldTet0_Perm4Inv r (pssOldTet0_SlotToPerm4 r q) = q := by
    intro q; fin_cases r <;> fin_cases q <;> rfl
  have hPermRL : ∀ q : Fin 4, pssOldTet0_SlotToPerm4 r (pssOldTet0_Perm4Inv r q) = q := by
    intro q; fin_cases r <;> fin_cases q <;> rfl
  let permEquiv : Fin 4 ≃ Fin 4 := {
    toFun := pssOldTet0_SlotToPerm4 r
    invFun := pssOldTet0_Perm4Inv r
    left_inv := hPermLR
    right_inv := hPermRL
  }
  have hPerm0 : pssOldTet0_SlotToPerm4 r 0 = r := by fin_cases r <;> rfl

  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl

  have hBaryNN : ∀ u : Fin 8, ∀ q : Fin 4, 0 ≤ pssOldTet0_ShellBary4 r u q := by
    intro u q
    fin_cases r <;> fin_cases u <;> fin_cases q <;>
      dsimp [pssOldTet0_ShellBary4, pssOldTet0_UnivBary,
        pssOldTet0_ShellToSlot8, pssOldTet0_Perm4Inv, pssOldTet0_O8] <;>
      norm_num
  have hBarySum : ∀ u : Fin 8, ∑ q : Fin 4, pssOldTet0_ShellBary4 r u q = 1 := by
    intro u
    rw [Fin.sum_univ_four]
    fin_cases r <;> fin_cases u <;>
      dsimp [pssOldTet0_ShellBary4, pssOldTet0_UnivBary,
        pssOldTet0_ShellToSlot8, pssOldTet0_Perm4Inv, pssOldTet0_O8] <;>
      norm_num
  have hPos8Mem : ∀ u : Fin 8, pssOldTet0_Pos8 r u ∈ stdTetSet3 := by
    intro u
    have h0 := hBaryNN u 0
    have h1 := hBaryNN u 1
    have h2 := hBaryNN u 2
    have h3 := hBaryNN u 3
    have hs := hBarySum u
    rw [Fin.sum_univ_four] at hs
    dsimp [stdTetSet3, pssOldTet0_Pos8]
    rw [hMk0, hMk1, hMk2]
    exact ⟨h1, h2, h3, by linarith⟩
  have hBaryKron : ∀ q q' : Fin 4,
      pssOldTet0_ShellBary4 r (pssOldTet0_O8 q') q = if q' = q then 1 else 0 := by
    intro q q'
    fin_cases r <;> fin_cases q <;> fin_cases q' <;>
      dsimp [pssOldTet0_ShellBary4, pssOldTet0_UnivBary,
        pssOldTet0_ShellToSlot8, pssOldTet0_Perm4Inv, pssOldTet0_O8] <;>
      norm_num
  have hBaryMidR : ∀ j : Fin 4, pssOldTet0_ShellBary4 r (pssOldTet0_M8 j) r = 0 := by
    intro j
    fin_cases r <;> fin_cases j <;>
      dsimp [pssOldTet0_ShellBary4, pssOldTet0_UnivBary,
        pssOldTet0_ShellToSlot8, pssOldTet0_Perm4Inv, pssOldTet0_M8, pssOldTet0_O8] <;>
      norm_num
  have hPos8Det : ∀ σ ∈ pssLayer12 pssOldTet0_O8 pssOldTet0_M8,
      pssOldTet0_O8 r ∈ zhTetFinset σ →
      0 < tetDet (pssOldTet0_Pos8 r σ.1, pssOldTet0_Pos8 r σ.2.1,
        pssOldTet0_Pos8 r σ.2.2.1, pssOldTet0_Pos8 r σ.2.2.2) := by
    intro σ hσ hrσ
    fin_cases r <;>
    (simp only [pssLayer12, List.mem_cons, List.not_mem_nil, or_false] at hσ;
     rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
     (first
      | (exfalso; revert hrσ; decide)
      | (simp only [tetDet, det3Vec, pssOldTet0_Pos8, PiLp.sub_apply, hMk0, hMk1, hMk2];
         dsimp [pssOldTet0_ShellBary4, pssOldTet0_UnivBary,
           pssOldTet0_ShellToSlot8, pssOldTet0_Perm4Inv, pssOldTet0_O8, pssOldTet0_M8];
         norm_num)))
  have hPos8EmbedEq : ∀ (σ : Fin 8 × Fin 8 × Fin 8 × Fin 8) (u : R3),
      let lam : Fin 4 → ℝ := ![1 - u 0 - u 1 - u 2, u 0, u 1, u 2]
      let y : R3 := lam 0 • pssOldTet0_Pos8 r σ.1 + lam 1 • pssOldTet0_Pos8 r σ.2.1 +
        lam 2 • pssOldTet0_Pos8 r σ.2.2.1 + lam 3 • pssOldTet0_Pos8 r σ.2.2.2
      ![1 - y 0 - y 1 - y 2, y 0, y 1, y 2] = fun q : Fin 4 =>
        lam 0 * pssOldTet0_ShellBary4 r σ.1 q + lam 1 * pssOldTet0_ShellBary4 r σ.2.1 q +
        lam 2 * pssOldTet0_ShellBary4 r σ.2.2.1 q + lam 3 * pssOldTet0_ShellBary4 r σ.2.2.2 q := by
    intro σ u lam y
    have hy0 : y 0 = lam 0 * pssOldTet0_ShellBary4 r σ.1 1 +
        lam 1 * pssOldTet0_ShellBary4 r σ.2.1 1 +
        lam 2 * pssOldTet0_ShellBary4 r σ.2.2.1 1 +
        lam 3 * pssOldTet0_ShellBary4 r σ.2.2.2 1 := by
      simp only [y, pssOldTet0_Pos8, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk0]
    have hy1 : y 1 = lam 0 * pssOldTet0_ShellBary4 r σ.1 2 +
        lam 1 * pssOldTet0_ShellBary4 r σ.2.1 2 +
        lam 2 * pssOldTet0_ShellBary4 r σ.2.2.1 2 +
        lam 3 * pssOldTet0_ShellBary4 r σ.2.2.2 2 := by
      simp only [y, pssOldTet0_Pos8, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk1]
    have hy2 : y 2 = lam 0 * pssOldTet0_ShellBary4 r σ.1 3 +
        lam 1 * pssOldTet0_ShellBary4 r σ.2.1 3 +
        lam 2 * pssOldTet0_ShellBary4 r σ.2.2.1 3 +
        lam 3 * pssOldTet0_ShellBary4 r σ.2.2.2 3 := by
      simp only [y, pssOldTet0_Pos8, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk2]
    have hlam_sum : lam 0 + lam 1 + lam 2 + lam 3 = 1 := by
      dsimp [lam]; ring
    have hs1 := hBarySum σ.1; rw [Fin.sum_univ_four] at hs1
    have hs2 := hBarySum σ.2.1; rw [Fin.sum_univ_four] at hs2
    have hs3 := hBarySum σ.2.2.1; rw [Fin.sum_univ_four] at hs3
    have hs4 := hBarySum σ.2.2.2; rw [Fin.sum_univ_four] at hs4
    funext q
    fin_cases q
    · change 1 - y 0 - y 1 - y 2 =
        lam 0 * pssOldTet0_ShellBary4 r σ.1 0 + lam 1 * pssOldTet0_ShellBary4 r σ.2.1 0 +
        lam 2 * pssOldTet0_ShellBary4 r σ.2.2.1 0 + lam 3 * pssOldTet0_ShellBary4 r σ.2.2.2 0
      have hb0_1 : 1 - pssOldTet0_ShellBary4 r σ.1 1 - pssOldTet0_ShellBary4 r σ.1 2 -
          pssOldTet0_ShellBary4 r σ.1 3 = pssOldTet0_ShellBary4 r σ.1 0 := by linarith [hs1]
      have hb0_2 : 1 - pssOldTet0_ShellBary4 r σ.2.1 1 - pssOldTet0_ShellBary4 r σ.2.1 2 -
          pssOldTet0_ShellBary4 r σ.2.1 3 = pssOldTet0_ShellBary4 r σ.2.1 0 := by linarith [hs2]
      have hb0_3 : 1 - pssOldTet0_ShellBary4 r σ.2.2.1 1 - pssOldTet0_ShellBary4 r σ.2.2.1 2 -
          pssOldTet0_ShellBary4 r σ.2.2.1 3 = pssOldTet0_ShellBary4 r σ.2.2.1 0 := by linarith [hs3]
      have hb0_4 : 1 - pssOldTet0_ShellBary4 r σ.2.2.2 1 - pssOldTet0_ShellBary4 r σ.2.2.2 2 -
          pssOldTet0_ShellBary4 r σ.2.2.2 3 = pssOldTet0_ShellBary4 r σ.2.2.2 0 := by linarith [hs4]
      calc 1 - y 0 - y 1 - y 2
          = (lam 0 + lam 1 + lam 2 + lam 3) - y 0 - y 1 - y 2 := by rw [hlam_sum]
        _ = lam 0 * (1 - pssOldTet0_ShellBary4 r σ.1 1 - pssOldTet0_ShellBary4 r σ.1 2 -
              pssOldTet0_ShellBary4 r σ.1 3) +
            lam 1 * (1 - pssOldTet0_ShellBary4 r σ.2.1 1 - pssOldTet0_ShellBary4 r σ.2.1 2 -
              pssOldTet0_ShellBary4 r σ.2.1 3) +
            lam 2 * (1 - pssOldTet0_ShellBary4 r σ.2.2.1 1 - pssOldTet0_ShellBary4 r σ.2.2.1 2 -
              pssOldTet0_ShellBary4 r σ.2.2.1 3) +
            lam 3 * (1 - pssOldTet0_ShellBary4 r σ.2.2.2 1 - pssOldTet0_ShellBary4 r σ.2.2.2 2 -
              pssOldTet0_ShellBary4 r σ.2.2.2 3) := by
              rw [hy0, hy1, hy2]; ring
        _ = lam 0 * pssOldTet0_ShellBary4 r σ.1 0 + lam 1 * pssOldTet0_ShellBary4 r σ.2.1 0 +
            lam 2 * pssOldTet0_ShellBary4 r σ.2.2.1 0 + lam 3 * pssOldTet0_ShellBary4 r σ.2.2.2 0 := by
              rw [hb0_1, hb0_2, hb0_3, hb0_4]
    · exact hy0
    · exact hy1
    · exact hy2

  let carrier8 : (Fin 8 → Bool) → Set (Fin 8 → ℝ) := fun S =>
    {u : Fin 8 → ℝ | (∀ x : Fin 8, 0 ≤ u x) ∧ (∑ x : Fin 8, u x = 1) ∧
      (∀ x : Fin 8, S x = false → u x = 0)}
  let Ψ8 : (Fin 4 → ℝ) → (Fin 8 → ℝ) := fun c u => pssEvalPAExpr (pssOldTet0_Es8 r u) c
  let evalUniv : (Fin 8 → ℝ) → (Fin 4 → ℝ) := fun u k =>
    ∑ s : Fin 8, u s * pssOldTet0_UnivBary s k
  let stellarSplit : Fin 8 → Fin 8 → Fin 8 → Fin 8 → (Fin 8 → ℝ) → (Fin 8 → ℝ) :=
    fun a b c q u x =>
      let μ := min (u a) (min (u b) (u c))
      if x = a then u a - μ
      else if x = b then u b - μ
      else if x = c then u c - μ
      else if x = q then 3 * μ
      else u x
  let stellarCollapse : Fin 8 → Fin 8 → Fin 8 → Fin 8 → (Fin 8 → ℝ) → (Fin 8 → ℝ) :=
    fun a b c q u x =>
      if x = a then u a + u q / 3
      else if x = b then u b + u q / 3
      else if x = c then u c + u q / 3
      else if x = q then 0
      else u x

  have hSumSingle : ∀ {m : ℕ} (y : Fin m) (f : Fin m → ℝ),
      ∑ x : Fin m, (Pi.single y (1 : ℝ) : Fin m → ℝ) x * f x = f y := by
    intro m y f
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hxy; simp [Pi.single_eq_of_ne hxy]
    · intro hy; exact False.elim (hy (Finset.mem_univ y))

  have hExprSplitSem : ∀ (a b c q : Fin 8) (E : Fin 8 → PSSPAExpr 4) (c_in : Fin 4 → ℝ),
      (fun x => pssEvalPAExpr (pssOldTet0_ExprSplit a b c q E x) c_in) =
      stellarSplit a b c q (fun y => pssEvalPAExpr (E y) c_in) := by
    intro a b c q E c_in
    funext x
    dsimp only [pssOldTet0_ExprSplit, stellarSplit]
    split_ifs <;> simp [pssEvalPAExpr] <;> ring

  have hSplitCollapse :
      ∀ {a b c q : Fin 8}
        (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
        (haq : a ≠ q) (hbq : b ≠ q) (hcq : c ≠ q)
        (hCent : ∀ k : Fin 4,
          pssOldTet0_UnivBary q k =
            (pssOldTet0_UnivBary a k + pssOldTet0_UnivBary b k + pssOldTet0_UnivBary c k) / 3)
        (T : List (Fin 8 → Bool)) (hqT : ∀ S ∈ T, S q = false),
        (∀ S' ∈ pssOldTet0_StepSubdiv8 a b c q T, ∀ u ∈ carrier8 S',
          let z := stellarCollapse a b c q u
          (∃ S ∈ T, z ∈ carrier8 S) ∧
          evalUniv z = evalUniv u ∧
          stellarSplit a b c q z = u) ∧
        (∀ S ∈ T, ∀ z ∈ carrier8 S,
          let u := stellarSplit a b c q z
          (∃ S' ∈ pssOldTet0_StepSubdiv8 a b c q T, u ∈ carrier8 S') ∧
          evalUniv u = evalUniv z) := by
    intro a b c q hab hac hbc haq hbq hcq hCent T hqT
    have hColDecomp : ∀ (u : Fin 8 → ℝ) (f : Fin 8 → ℝ) (x : Fin 8),
        stellarCollapse a b c q u x * f x =
          u x * f x + (u q / 3) * ((Pi.single a (1 : ℝ) : Fin 8 → ℝ) x * f x) +
          (u q / 3) * ((Pi.single b (1 : ℝ) : Fin 8 → ℝ) x * f x) +
          (u q / 3) * ((Pi.single c (1 : ℝ) : Fin 8 → ℝ) x * f x) -
          (u q) * ((Pi.single q (1 : ℝ) : Fin 8 → ℝ) x * f x) := by
      intro u f x
      dsimp only [stellarCollapse]
      by_cases hxa : x = a
      · subst hxa; simp [hab, hac, haq]; ring
      · by_cases hxb : x = b
        · subst hxb; simp [hxa, hbc, hbq]; ring
        · by_cases hxc : x = c
          · subst hxc; simp [hxa, hxb, hcq]; ring
          · by_cases hxq : x = q
            · subst hxq; simp [hxa, hxb, hxc]
            · simp [hxa, hxb, hxc, hxq]
    have hSplDecomp : ∀ (z : Fin 8 → ℝ), z q = 0 → ∀ (f : Fin 8 → ℝ) (x : Fin 8),
        let μ := min (z a) (min (z b) (z c))
        stellarSplit a b c q z x * f x =
          z x * f x - μ * ((Pi.single a (1 : ℝ) : Fin 8 → ℝ) x * f x) -
          μ * ((Pi.single b (1 : ℝ) : Fin 8 → ℝ) x * f x) -
          μ * ((Pi.single c (1 : ℝ) : Fin 8 → ℝ) x * f x) +
          (3 * μ) * ((Pi.single q (1 : ℝ) : Fin 8 → ℝ) x * f x) := by
      intro z hzq f x μ
      dsimp only [stellarSplit]
      by_cases hxa : x = a
      · subst hxa; simp [hab, hac, haq, μ]; ring
      · by_cases hxb : x = b
        · subst hxb; simp [hxa, hbc, hbq, μ]; ring
        · by_cases hxc : x = c
          · subst hxc; simp [hxa, hxb, hcq, μ]; ring
          · by_cases hxq : x = q
            · subst hxq; simp [hxa, hxb, hxc, hzq, μ]
            · simp [hxa, hxb, hxc, hxq]
    constructor
    · intro S' hS' u hu z
      have hz_nn : ∀ x : Fin 8, 0 ≤ z x := by
        intro x; dsimp only [z, stellarCollapse]
        split_ifs <;> linarith [hu.1 a, hu.1 b, hu.1 c, hu.1 q, hu.1 x]
      have hz_sum : ∑ x : Fin 8, z x = 1 := by
        have h1 : ∑ x : Fin 8, stellarCollapse a b c q u x * (1 : ℝ) = ∑ x : Fin 8, u x * (1 : ℝ) := by
          simp_rw [hColDecomp u (fun _ => 1)]
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hSumSingle]
          ring
        simp only [mul_one] at h1
        exact h1.trans hu.2.1
      have hz_eval : evalUniv z = evalUniv u := by
        funext k
        change ∑ x : Fin 8, stellarCollapse a b c q u x * pssOldTet0_UnivBary x k =
          ∑ x : Fin 8, u x * pssOldTet0_UnivBary x k
        simp_rw [hColDecomp u (fun x => pssOldTet0_UnivBary x k)]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hSumSingle]
        rw [hCent k]; ring
      obtain ⟨S, hST, hIn⟩ := List.mem_flatMap.mp hS'
      have hqS : S q = false := hqT S hST
      have hSuppAndZero :
          (∀ x : Fin 8, S x = false → z x = 0) ∧ (u a = 0 ∨ u b = 0 ∨ u c = 0) := by
        split_ifs at hIn with habc
        · simp only [Bool.and_eq_true] at habc
          obtain ⟨⟨haS, hbS⟩, hcS⟩ := habc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hIn
          have hex : ∃ x₀ : Fin 8, (x₀ = a ∨ x₀ = b ∨ x₀ = c) ∧
              S' = (fun x => if x == q then true else if x == x₀ then false else S x) := by
            rcases hIn with rfl | rfl | rfl
            · exact ⟨a, Or.inl rfl, rfl⟩
            · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
            · exact ⟨c, Or.inr (Or.inr rfl), rfl⟩
          obtain ⟨x₀, hx₀_abc, rfl⟩ := hex
          have hx₀_ne_q : x₀ ≠ q := by
            rcases hx₀_abc with rfl | rfl | rfl <;> assumption
          have hux₀ : u x₀ = 0 := hu.2.2 x₀ (by simp [hx₀_ne_q])
          refine ⟨fun x hxS => ?_, ?_⟩
          · dsimp only [z, stellarCollapse]
            have hxa : x ≠ a := fun h => by rw [h, haS] at hxS; cases hxS
            have hxb : x ≠ b := fun h => by rw [h, hbS] at hxS; cases hxS
            have hxc : x ≠ c := fun h => by rw [h, hcS] at hxS; cases hxS
            by_cases hxq : x = q
            · simp only [hxq, haq.symm, hbq.symm, hcq.symm, ↓reduceIte]
            · simp only [hxa, hxb, hxc, hxq, ↓reduceIte]
              refine hu.2.2 x ?_
              simp only [beq_iff_eq, hxq, ↓reduceIte]
              split_ifs <;> simp [hxS]
          · rcases hx₀_abc with rfl | rfl | rfl
            · exact Or.inl hux₀
            · exact Or.inr (Or.inl hux₀)
            · exact Or.inr (Or.inr hux₀)
        · simp only [List.mem_singleton] at hIn
          rw [hIn] at hu
          have huq : u q = 0 := hu.2.2 q hqS
          have hNotAll : S a = false ∨ S b = false ∨ S c = false := by
            cases ha : S a <;> cases hb : S b <;> cases hc : S c
            · exact Or.inl rfl
            · exact Or.inl rfl
            · exact Or.inl rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exfalso; simp [ha, hb, hc] at habc
          refine ⟨fun x hxS => ?_, ?_⟩
          · have hux : u x = 0 := hu.2.2 x hxS
            dsimp only [z, stellarCollapse]
            split_ifs with h1 h2 h3 h4
            · subst h1; linarith
            · subst h2; linarith
            · subst h3; linarith
            · rfl
            · exact hux
          · rcases hNotAll with ha | hb | hc
            · exact Or.inl (hu.2.2 a ha)
            · exact Or.inr (Or.inl (hu.2.2 b hb))
            · exact Or.inr (Or.inr (hu.2.2 c hc))
      obtain ⟨hz_supp, hu_zero⟩ := hSuppAndZero
      have hza : z a = u a + u q / 3 := by dsimp only [z, stellarCollapse]; simp
      have hzb : z b = u b + u q / 3 := by dsimp only [z, stellarCollapse]; simp [hab.symm]
      have hzc : z c = u c + u q / 3 := by dsimp only [z, stellarCollapse]; simp [hac.symm, hbc.symm]
      have hμ_eq : min (z a) (min (z b) (z c)) = u q / 3 := by
        apply le_antisymm
        · rcases hu_zero with hua | hub | huc
          · exact le_trans (min_le_left _ _) (by linarith)
          · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith))
          · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith))
        · exact le_min (by linarith [hu.1 a]) (le_min (by linarith [hu.1 b]) (by linarith [hu.1 c]))
      refine ⟨⟨S, hST, hz_nn, hz_sum, hz_supp⟩, hz_eval, ?_⟩
      funext x
      dsimp only [stellarSplit]
      rw [hμ_eq]
      by_cases hxa : x = a
      · subst hxa; simp [hza]
      · by_cases hxb : x = b
        · subst hxb; simp [hxa, hzb]
        · by_cases hxc : x = c
          · subst hxc; simp [hxa, hxb, hzc]
          · by_cases hxq : x = q
            · subst hxq; simp [hxa, hxb, hxc]; ring
            · simp only [hxa, hxb, hxc, hxq, ↓reduceIte]
              dsimp only [z, stellarCollapse]
              simp [hxa, hxb, hxc, hxq]
    · intro S hST z hz u
      have hqS : S q = false := hqT S hST
      have hzq : z q = 0 := hz.2.2 q hqS
      let μ := min (z a) (min (z b) (z c))
      have hμ_nn : 0 ≤ μ := le_min (hz.1 a) (le_min (hz.1 b) (hz.1 c))
      have hμ_a : μ ≤ z a := min_le_left _ _
      have hμ_b : μ ≤ z b := le_trans (min_le_right _ _) (min_le_left _ _)
      have hμ_c : μ ≤ z c := le_trans (min_le_right _ _) (min_le_right _ _)
      have hu_nn : ∀ x : Fin 8, 0 ≤ u x := by
        intro x; dsimp only [u, stellarSplit]
        change 0 ≤ (if x = a then z a - μ else _)
        split_ifs <;> linarith [hz.1 x]
      have hu_sum : ∑ x : Fin 8, u x = 1 := by
        have h1 : ∑ x : Fin 8, stellarSplit a b c q z x * (1 : ℝ) = ∑ x : Fin 8, z x * (1 : ℝ) := by
          simp_rw [hSplDecomp z hzq (fun _ => 1)]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hSumSingle]
          ring
        simp only [mul_one] at h1
        exact h1.trans hz.2.1
      have hu_eval : evalUniv u = evalUniv z := by
        funext k
        change ∑ x : Fin 8, stellarSplit a b c q z x * pssOldTet0_UnivBary x k =
          ∑ x : Fin 8, z x * pssOldTet0_UnivBary x k
        simp_rw [hSplDecomp z hzq (fun x => pssOldTet0_UnivBary x k)]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hSumSingle]
        rw [hCent k]; ring
      refine ⟨?_, hu_eval⟩
      by_cases habc : (S a && S b && S c) = true
      · have habc' := habc
        simp only [Bool.and_eq_true] at habc'
        obtain ⟨⟨haS, hbS⟩, hcS⟩ := habc'
        have hChoice : min (z a) (min (z b) (z c)) = z a ∨
            min (z a) (min (z b) (z c)) = z b ∨
            min (z a) (min (z b) (z c)) = z c := by
          rcases min_choice (z a) (min (z b) (z c)) with h1 | h2
          · exact Or.inl h1
          · rcases min_choice (z b) (z c) with h2b | h2c
            · exact Or.inr (Or.inl (h2.trans h2b))
            · exact Or.inr (Or.inr (h2.trans h2c))
        have hex : ∃ x₀ : Fin 8,
            (fun x => if x == q then true else if x == x₀ then false else S x) ∈
              pssOldTet0_StepSubdiv8 a b c q T ∧ u x₀ = 0 := by
          rcases hChoice with hza | hzb | hzc
          · refine ⟨a, List.mem_flatMap.mpr ⟨S, hST, by simp [habc]⟩, ?_⟩
            dsimp only [u, stellarSplit]; simp [hza]
          · refine ⟨b, List.mem_flatMap.mpr ⟨S, hST, by simp [habc]⟩, ?_⟩
            dsimp only [u, stellarSplit]; simp [hab.symm, hzb]
          · refine ⟨c, List.mem_flatMap.mpr ⟨S, hST, by simp [habc]⟩, ?_⟩
            dsimp only [u, stellarSplit]; simp [hac.symm, hbc.symm, hzc]
        obtain ⟨x₀, hMem', hux₀⟩ := hex
        refine ⟨_, hMem', hu_nn, hu_sum, fun x hxFalse => ?_⟩
        by_cases hxx₀ : x = x₀
        · rw [hxx₀, hux₀]
        · have hxq : x ≠ q := fun h => by simp [h] at hxFalse
          have hxS : S x = false := by simpa [hxq, hxx₀] using hxFalse
          have hxa : x ≠ a := fun h => by rw [h, haS] at hxS; cases hxS
          have hxb : x ≠ b := fun h => by rw [h, hbS] at hxS; cases hxS
          have hxc : x ≠ c := fun h => by rw [h, hcS] at hxS; cases hxS
          dsimp only [u, stellarSplit]
          simp [hxa, hxb, hxc, hxq, hz.2.2 x hxS]
      · have hNotAll : S a = false ∨ S b = false ∨ S c = false := by
          cases ha : S a <;> cases hb : S b <;> cases hc : S c
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exfalso; simp [ha, hb, hc] at habc
        have hμ0 : min (z a) (min (z b) (z c)) = 0 := by
          apply le_antisymm _ hμ_nn
          rcases hNotAll with ha | hb | hc
          · linarith [hz.2.2 a ha]
          · linarith [hz.2.2 b hb]
          · linarith [hz.2.2 c hc]
        have hu_eq_z : u = z := by
          funext x
          dsimp only [u, stellarSplit]
          rw [hμ0]
          split_ifs with h1 h2 h3 h4
          · subst h1; ring
          · subst h2; ring
          · subst h3; ring
          · subst h4; linarith
          · rfl
        refine ⟨S, List.mem_flatMap.mpr ⟨S, hST, by simp [habc]⟩, ?_⟩
        rw [hu_eq_z]; exact hz

  have hCent1 : ∀ k : Fin 4, pssOldTet0_UnivBary 4 k =
      (pssOldTet0_UnivBary 1 k + pssOldTet0_UnivBary 2 k + pssOldTet0_UnivBary 3 k) / 3 := by
    intro k; fin_cases k <;> dsimp [pssOldTet0_UnivBary] <;> norm_num
  have hCent2 : ∀ k : Fin 4, pssOldTet0_UnivBary 5 k =
      (pssOldTet0_UnivBary 1 k + pssOldTet0_UnivBary 2 k + pssOldTet0_UnivBary 4 k) / 3 := by
    intro k; fin_cases k <;> dsimp [pssOldTet0_UnivBary] <;> norm_num
  have hCent3 : ∀ k : Fin 4, pssOldTet0_UnivBary 6 k =
      (pssOldTet0_UnivBary 1 k + pssOldTet0_UnivBary 4 k + pssOldTet0_UnivBary 5 k) / 3 := by
    intro k; fin_cases k <;> dsimp [pssOldTet0_UnivBary] <;> norm_num
  have hCent4 : ∀ k : Fin 4, pssOldTet0_UnivBary 7 k =
      (pssOldTet0_UnivBary 4 k + pssOldTet0_UnivBary 5 k + pssOldTet0_UnivBary 6 k) / 3 := by
    intro k; fin_cases k <;> dsimp [pssOldTet0_UnivBary] <;> norm_num

  have hStep1 := hSplitCollapse (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hCent1 T₀ hFr0
  have hStep2 := hSplitCollapse (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hCent2 T₁ hFr1
  have hStep3 := hSplitCollapse (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hCent3 T₂ hFr2
  have hStep4 := hSplitCollapse (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hCent4 T₃ hFr3

  let u0Of : (Fin 4 → ℝ) → (Fin 8 → ℝ) := fun c s =>
    if hs : s.val < 4 then c (pssOldTet0_SlotToPerm4 r ⟨s.val, hs⟩) else 0
  let chainSplitAt : Fin 4 → (Fin 8 → ℝ) → (Fin 8 → ℝ) := fun r' z0 =>
    let z1 := stellarSplit 1 2 3 4 z0
    let z2 := stellarSplit 1 2 4 5 z1
    let z3 := stellarSplit 1 4 5 6 z2
    let z4 := stellarSplit 4 5 6 7 z3
    match r'.val with
    | 0 => z4
    | 1 => z3
    | 2 => z2
    | _ => z1

  have hΨ8Eq : ∀ c : Fin 4 → ℝ,
      Ψ8 c = fun u => chainSplitAt r (u0Of c) (pssOldTet0_ShellToSlot8 r u) := by
    intro c
    let E₀ : Fin 8 → PSSPAExpr 4 := fun s =>
      if hs : s.val < 4 then .var (pssOldTet0_SlotToPerm4 r ⟨s.val, hs⟩) else .const 0
    have hE0 : (fun s => pssEvalPAExpr (E₀ s) c) = u0Of c := by
      funext s; dsimp [E₀, u0Of]; split_ifs <;> rfl
    have hE1 := hExprSplitSem 1 2 3 4 E₀ c
    have hE2 := hExprSplitSem 1 2 4 5 (pssOldTet0_ExprSplit 1 2 3 4 E₀) c
    have hE3 := hExprSplitSem 1 4 5 6 (pssOldTet0_ExprSplit 1 2 4 5 (pssOldTet0_ExprSplit 1 2 3 4 E₀)) c
    have hE4 := hExprSplitSem 4 5 6 7 (pssOldTet0_ExprSplit 1 4 5 6 (pssOldTet0_ExprSplit 1 2 4 5 (pssOldTet0_ExprSplit 1 2 3 4 E₀))) c
    rw [hE0] at hE1
    rw [hE1] at hE2
    rw [hE2] at hE3
    rw [hE3] at hE4
    funext u
    change pssEvalPAExpr (pssOldTet0_Es8 r u) c = _
    dsimp only [pssOldTet0_Es8, chainSplitAt]
    fin_cases r <;> dsimp only
    · exact congrFun hE4 (pssOldTet0_ShellToSlot8 0 u)
    · exact congrFun hE3 (pssOldTet0_ShellToSlot8 1 u)
    · exact congrFun hE2 (pssOldTet0_ShellToSlot8 2 u)
    · exact congrFun hE1 (pssOldTet0_ShellToSlot8 3 u)

  have hB8EqEval : ∀ w8 : Fin 8 → ℝ, ∀ q : Fin 4,
      pssOldTet0_B8 r w8 q =
        evalUniv (fun s => w8 (pssOldTet0_SlotToShell8 r s)) (pssOldTet0_Perm4Inv r q) := by
    intro w8 q
    dsimp only [pssOldTet0_B8, evalUniv, pssOldTet0_ShellBary4]
    rw [← Equiv.sum_comp slotEquiv]
    refine Finset.sum_congr rfl fun s _ => ?_
    change w8 (pssOldTet0_SlotToShell8 r s) *
      pssOldTet0_UnivBary (pssOldTet0_ShellToSlot8 r (pssOldTet0_SlotToShell8 r s)) _ = _
    rw [hSlotLR s]

  have hBaseZ0 : ∀ z0 ∈ carrier8 S_init,
      (∀ k : Fin 4, evalUniv z0 k = z0 ⟨k.val, by omega⟩) ∧
      (∀ k : Fin 4, 0 ≤ evalUniv z0 k) ∧
      ∑ k : Fin 4, evalUniv z0 k = 1 ∧
      u0Of (fun q => evalUniv z0 (pssOldTet0_Perm4Inv r q)) = z0 := by
    intro z0 hz0
    have hz4 : z0 4 = 0 := hz0.2.2 4 rfl
    have hz5 : z0 5 = 0 := hz0.2.2 5 rfl
    have hz6 : z0 6 = 0 := hz0.2.2 6 rfl
    have hz7 : z0 7 = 0 := hz0.2.2 7 rfl
    have hEv : ∀ k : Fin 4, evalUniv z0 k = z0 ⟨k.val, by omega⟩ := by
      intro k
      dsimp only [evalUniv]
      rw [Fin.sum_univ_eight, hz4, hz5, hz6, hz7]
      fin_cases k <;> (dsimp [pssOldTet0_UnivBary]; simp only [mul_one, mul_zero, zero_mul, add_zero, zero_add])
    have hSum4 : ∑ k : Fin 4, evalUniv z0 k = 1 := by
      rw [Fin.sum_univ_four, hEv 0, hEv 1, hEv 2, hEv 3]
      change z0 0 + z0 1 + z0 2 + z0 3 = 1
      have hs8 := hz0.2.1
      rw [Fin.sum_univ_eight, hz4, hz5, hz6, hz7] at hs8
      linarith
    refine ⟨hEv, fun k => by rw [hEv k]; exact hz0.1 _, hSum4, ?_⟩
    funext s
    dsimp only [u0Of]
    fin_cases s <;> simp [hPermLR, hEv, hz4, hz5, hz6, hz7]

  have hChainLeftInv : ∀ r' : Fin 4, ∀ S ∈ univTets r', ∀ u ∈ carrier8 S,
      ∃ z0 ∈ carrier8 S_init,
        evalUniv z0 = evalUniv u ∧ chainSplitAt r' z0 = u := by
    intro r' S hS u hu
    fin_cases r'
    · change S ∈ T₄ at hS
      obtain ⟨⟨S3, hS3, z3_mem⟩, hz3_ev, hz3_sp⟩ := hStep4.1 S hS u hu
      obtain ⟨⟨S2, hS2, z2_mem⟩, hz2_ev, hz2_sp⟩ := hStep3.1 S3 hS3 _ z3_mem
      obtain ⟨⟨S1, hS1, z1_mem⟩, hz1_ev, hz1_sp⟩ := hStep2.1 S2 hS2 _ z2_mem
      obtain ⟨⟨S0, hS0, z0_mem⟩, hz0_ev, hz0_sp⟩ := hStep1.1 S1 hS1 _ z1_mem
      simp only [T₀, List.mem_singleton] at hS0; subst hS0
      refine ⟨_, z0_mem, by rw [hz0_ev, hz1_ev, hz2_ev, hz3_ev], ?_⟩
      change stellarSplit 4 5 6 7 (stellarSplit 1 4 5 6 (stellarSplit 1 2 4 5 (stellarSplit 1 2 3 4 _))) = u
      rw [hz0_sp, hz1_sp, hz2_sp, hz3_sp]
    · change S ∈ T₃ at hS
      obtain ⟨⟨S2, hS2, z2_mem⟩, hz2_ev, hz2_sp⟩ := hStep3.1 S hS u hu
      obtain ⟨⟨S1, hS1, z1_mem⟩, hz1_ev, hz1_sp⟩ := hStep2.1 S2 hS2 _ z2_mem
      obtain ⟨⟨S0, hS0, z0_mem⟩, hz0_ev, hz0_sp⟩ := hStep1.1 S1 hS1 _ z1_mem
      simp only [T₀, List.mem_singleton] at hS0; subst hS0
      refine ⟨_, z0_mem, by rw [hz0_ev, hz1_ev, hz2_ev], ?_⟩
      change stellarSplit 1 4 5 6 (stellarSplit 1 2 4 5 (stellarSplit 1 2 3 4 _)) = u
      rw [hz0_sp, hz1_sp, hz2_sp]
    · change S ∈ T₂ at hS
      obtain ⟨⟨S1, hS1, z1_mem⟩, hz1_ev, hz1_sp⟩ := hStep2.1 S hS u hu
      obtain ⟨⟨S0, hS0, z0_mem⟩, hz0_ev, hz0_sp⟩ := hStep1.1 S1 hS1 _ z1_mem
      simp only [T₀, List.mem_singleton] at hS0; subst hS0
      refine ⟨_, z0_mem, by rw [hz0_ev, hz1_ev], ?_⟩
      change stellarSplit 1 2 4 5 (stellarSplit 1 2 3 4 _) = u
      rw [hz0_sp, hz1_sp]
    · change S ∈ T₁ at hS
      obtain ⟨⟨S0, hS0, z0_mem⟩, hz0_ev, hz0_sp⟩ := hStep1.1 S hS u hu
      simp only [T₀, List.mem_singleton] at hS0; subst hS0
      refine ⟨_, z0_mem, hz0_ev, ?_⟩
      exact hz0_sp

  have hChainFwd : ∀ r' : Fin 4, ∀ z0 ∈ carrier8 S_init,
      (∃ S ∈ univTets r', chainSplitAt r' z0 ∈ carrier8 S) ∧
      evalUniv (chainSplitAt r' z0) = evalUniv z0 := by
    intro r' z0 hz0
    have hS0 : S_init ∈ T₀ := by simp [T₀]
    obtain ⟨⟨S1, hS1, u1_mem⟩, hu1_ev⟩ := hStep1.2 _ hS0 z0 hz0
    obtain ⟨⟨S2, hS2, u2_mem⟩, hu2_ev⟩ := hStep2.2 S1 hS1 _ u1_mem
    obtain ⟨⟨S3, hS3, u3_mem⟩, hu3_ev⟩ := hStep3.2 S2 hS2 _ u2_mem
    obtain ⟨⟨S4, hS4, u4_mem⟩, hu4_ev⟩ := hStep4.2 S3 hS3 _ u3_mem
    fin_cases r'
    · refine ⟨⟨S4, hS4, u4_mem⟩, ?_⟩
      change evalUniv (stellarSplit 4 5 6 7 (stellarSplit 1 4 5 6 (stellarSplit 1 2 4 5 (stellarSplit 1 2 3 4 z0)))) = evalUniv z0
      rw [hu4_ev, hu3_ev, hu2_ev, hu1_ev]
    · refine ⟨⟨S3, hS3, u3_mem⟩, ?_⟩
      change evalUniv (stellarSplit 1 4 5 6 (stellarSplit 1 2 4 5 (stellarSplit 1 2 3 4 z0))) = evalUniv z0
      rw [hu3_ev, hu2_ev, hu1_ev]
    · refine ⟨⟨S2, hS2, u2_mem⟩, ?_⟩
      change evalUniv (stellarSplit 1 2 4 5 (stellarSplit 1 2 3 4 z0)) = evalUniv z0
      rw [hu2_ev, hu1_ev]
    · exact ⟨⟨S1, hS1, u1_mem⟩, hu1_ev⟩

  have hShellLeftInv : ∀ σ ∈ pssLayer12 pssOldTet0_O8 pssOldTet0_M8,
      pssOldTet0_O8 r ∈ zhTetFinset σ →
      ∀ w8 ∈ zhSimplexCarrier 8 (zhTetFinset σ),
        (∀ q : Fin 4, 0 ≤ pssOldTet0_B8 r w8 q) ∧
        ∑ q : Fin 4, pssOldTet0_B8 r w8 q = 1 ∧
        Ψ8 (pssOldTet0_B8 r w8) = w8 := by
    intro σ hσ hrσ w8 hw8
    obtain ⟨S, hS, hEqS⟩ := hShellToUniv σ hσ hrσ
    let u : Fin 8 → ℝ := fun s => w8 (pssOldTet0_SlotToShell8 r s)
    have hu_mem : u ∈ carrier8 S := by
      refine ⟨fun s => hw8.1 _, ?_, fun s hs => ?_⟩
      · change ∑ s : Fin 8, w8 (slotEquiv s) = 1
        rw [Equiv.sum_comp slotEquiv w8]
        exact hw8.2.1
      · refine hw8.2.2 (pssOldTet0_SlotToShell8 r s) ?_
        intro hin
        have h1 := hEqS (pssOldTet0_SlotToShell8 r s)
        rw [hSlotLR s, (hInTetIff _ σ).mpr hin] at h1
        exact Bool.false_ne_true (hs.symm.trans h1)
    obtain ⟨z0, hz0_mem, hz0_ev, hz0_sp⟩ := hChainLeftInv r S hS u hu_mem
    obtain ⟨_, hz0_nn, hz0_sum4, hz0_u0⟩ := hBaseZ0 z0 hz0_mem
    have hB8_eq : pssOldTet0_B8 r w8 = fun q => evalUniv z0 (pssOldTet0_Perm4Inv r q) := by
      funext q; rw [hB8EqEval w8 q, hz0_ev]
    refine ⟨fun q => by rw [hB8_eq]; exact hz0_nn _, ?_, ?_⟩
    · rw [hB8_eq]
      change ∑ q : Fin 4, evalUniv z0 (permEquiv.symm q) = 1
      rw [Equiv.sum_comp permEquiv.symm]
      exact hz0_sum4
    · rw [hΨ8Eq, hB8_eq, hz0_u0, hz0_sp]
      funext y
      change w8 (pssOldTet0_SlotToShell8 r (pssOldTet0_ShellToSlot8 r y)) = w8 y
      rw [hSlotRL y]

  have hShellRightInv : ∀ c : Fin 4 → ℝ, (∀ q : Fin 4, 0 ≤ c q) → ∑ q : Fin 4, c q = 1 →
      ∃ σ ∈ pssLayer12 pssOldTet0_O8 pssOldTet0_M8,
        pssOldTet0_O8 r ∈ zhTetFinset σ ∧
        Ψ8 c ∈ zhSimplexCarrier 8 (zhTetFinset σ) ∧
        pssOldTet0_B8 r (Ψ8 c) = c := by
    intro c hc_nn hc_sum
    let z0 := u0Of c
    have hz0_mem : z0 ∈ carrier8 S_init := by
      refine ⟨fun s => ?_, ?_, fun s hs => ?_⟩
      · dsimp [z0, u0Of]; split_ifs with hs
        · exact hc_nn _
        · exact le_rfl
      · dsimp [z0, u0Of]
        rw [Fin.sum_univ_eight]
        dsimp
        have h4 : ∑ q : Fin 4, c (permEquiv q) = 1 := by
          rw [Equiv.sum_comp permEquiv c]; exact hc_sum
        rw [Fin.sum_univ_four] at h4
        change c (permEquiv 0) + c (permEquiv 1) + c (permEquiv 2) + c (permEquiv 3) +
          0 + 0 + 0 + 0 = 1
        linarith
      · fin_cases s <;> dsimp [z0, u0Of, S_init] at hs ⊢ <;> cases hs <;> rfl
    obtain ⟨⟨S, hS, hu_mem⟩, hu_ev⟩ := hChainFwd r z0 hz0_mem
    obtain ⟨σ, hσ, hrσ, hEqS⟩ := hUnivToShell S hS
    have hΨ_mem : Ψ8 c ∈ zhSimplexCarrier 8 (zhTetFinset σ) := by
      rw [hΨ8Eq c]
      refine ⟨fun y => hu_mem.1 _, ?_, fun y hy => ?_⟩
      · change ∑ y : Fin 8, chainSplitAt r z0 (slotEquiv.symm y) = 1
        rw [Equiv.sum_comp slotEquiv.symm]
        exact hu_mem.2.1
      · refine hu_mem.2.2 (pssOldTet0_ShellToSlot8 r y) ?_
        rw [hEqS y]
        cases hIn : inTetBool y σ
        · rfl
        · exact False.elim (hy ((hInTetIff y σ).mp hIn))
    refine ⟨σ, hσ, hrσ, hΨ_mem, ?_⟩
    funext q
    rw [hB8EqEval (Ψ8 c) q]
    have hComp : (fun s => Ψ8 c (pssOldTet0_SlotToShell8 r s)) = chainSplitAt r z0 := by
      funext s
      rw [hΨ8Eq c]
      change chainSplitAt r z0 (pssOldTet0_ShellToSlot8 r (pssOldTet0_SlotToShell8 r s)) = _
      rw [hSlotLR s]
    rw [hComp, hu_ev, (hBaseZ0 z0 hz0_mem).1 (pssOldTet0_Perm4Inv r q)]
    dsimp only [z0, u0Of]
    simp only [(pssOldTet0_Perm4Inv r q).isLt, ↓reduceDIte, Fin.eta, hPermRL q]

  have hDomino8 : ∀ c : Fin 4 → ℝ, (∀ q : Fin 4, 0 ≤ c q) → (∃ q : Fin 4, q ≠ r ∧ c q = 0) →
      (∀ q : Fin 4, Ψ8 c (pssOldTet0_O8 q) = c q) ∧
      (∀ j : Fin 4, Ψ8 c (pssOldTet0_M8 j) = 0) := by
    intro c hc_nn ⟨q₀, hq₀_ne, hcq₀⟩
    have hSplitIdle : ∀ (a b c' q' : Fin 8) (v : Fin 8 → ℝ),
        0 ≤ v a → 0 ≤ v b → 0 ≤ v c' →
        (v a = 0 ∨ v b = 0 ∨ v c' = 0) → v q' = 0 →
        stellarSplit a b c' q' v = v := by
      intro a b c' q' v hva hvb hvc hv0 hvq
      have hμ0 : min (v a) (min (v b) (v c')) = 0 := by
        apply le_antisymm
        · rcases hv0 with ha0 | hb0 | hc0
          · exact le_trans (min_le_left _ _) (by linarith)
          · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith))
          · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith))
        · exact le_min hva (le_min hvb hvc)
      funext x
      dsimp only [stellarSplit]
      rw [hμ0]
      split_ifs with h1 h2 h3 h4
      · subst h1; ring
      · subst h2; ring
      · subst h3; ring
      · subst h4; linarith
      · rfl
    let z0 := u0Of c
    have hz0_nn : ∀ s : Fin 8, 0 ≤ z0 s := by
      intro s; dsimp [z0, u0Of]; split_ifs with hs
      · exact hc_nn _
      · exact le_rfl
    have hk₀_ne0 : pssOldTet0_Perm4Inv r q₀ ≠ 0 := by
      intro hEq
      have := congrArg (pssOldTet0_SlotToPerm4 r) hEq
      rw [hPermRL q₀, hPerm0] at this
      exact hq₀_ne this
    have hz0_123 : z0 1 = 0 ∨ z0 2 = 0 ∨ z0 3 = 0 := by
      rcases h : pssOldTet0_Perm4Inv r q₀ with ⟨kval, hklt⟩
      have hkne0 : kval ≠ 0 := fun hk0 => hk₀_ne0 (by rw [h]; ext; exact hk0)
      have hkcases : kval = 1 ∨ kval = 2 ∨ kval = 3 := by omega
      rcases hkcases with rfl | rfl | rfl
      · left
        have hperm1 : pssOldTet0_SlotToPerm4 r 1 = q₀ := by
          change pssOldTet0_SlotToPerm4 r ⟨1, hklt⟩ = q₀
          rw [← h, hPermRL q₀]
        change c (pssOldTet0_SlotToPerm4 r 1) = 0
        rw [hperm1, hcq₀]
      · right; left
        have hperm2 : pssOldTet0_SlotToPerm4 r 2 = q₀ := by
          change pssOldTet0_SlotToPerm4 r ⟨2, hklt⟩ = q₀
          rw [← h, hPermRL q₀]
        change c (pssOldTet0_SlotToPerm4 r 2) = 0
        rw [hperm2, hcq₀]
      · right; right
        have hperm3 : pssOldTet0_SlotToPerm4 r 3 = q₀ := by
          change pssOldTet0_SlotToPerm4 r ⟨3, hklt⟩ = q₀
          rw [← h, hPermRL q₀]
        change c (pssOldTet0_SlotToPerm4 r 3) = 0
        rw [hperm3, hcq₀]
    have hz0_4 : z0 4 = 0 := rfl
    have hz0_5 : z0 5 = 0 := rfl
    have hz0_6 : z0 6 = 0 := rfl
    have hz0_7 : z0 7 = 0 := rfl
    have hId1 : stellarSplit 1 2 3 4 z0 = z0 :=
      hSplitIdle 1 2 3 4 z0 (hz0_nn 1) (hz0_nn 2) (hz0_nn 3) hz0_123 hz0_4
    have hId2 : stellarSplit 1 2 4 5 z0 = z0 :=
      hSplitIdle 1 2 4 5 z0 (hz0_nn 1) (hz0_nn 2) (hz0_nn 4) (Or.inr (Or.inr hz0_4)) hz0_5
    have hId3 : stellarSplit 1 4 5 6 z0 = z0 :=
      hSplitIdle 1 4 5 6 z0 (hz0_nn 1) (hz0_nn 4) (hz0_nn 5) (Or.inr (Or.inl hz0_4)) hz0_6
    have hId4 : stellarSplit 4 5 6 7 z0 = z0 :=
      hSplitIdle 4 5 6 7 z0 (hz0_nn 4) (hz0_nn 5) (hz0_nn 6) (Or.inl hz0_4) hz0_7
    have hChainId : chainSplitAt r z0 = z0 := by
      dsimp only [chainSplitAt]
      rw [hId1, hId2, hId3, hId4]
      fin_cases r <;> rfl
    refine ⟨fun q => ?_, fun j => ?_⟩
    · rw [hΨ8Eq c, hChainId]
      fin_cases r <;> fin_cases q <;> rfl
    · rw [hΨ8Eq c, hChainId]
      fin_cases r <;> fin_cases j <;> rfl

  let v_t0 : Fin 4 → Fin W₁₁.n := ![t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2]
  have hvr_def : v_r = v_t0 r := rfl
  let oldV : Fin W₁₁.n → Fin M₀.n := pssVertOld W₁₁.n
  let midV : Fin 4 → Fin M₀.n := pssVertMid W₁₁.n
  let inV : Fin 4 → Fin M₀.n := pssVertIn W₁₁.n
  let emb : Fin 8 → Fin M₀.n := pssOldTet0_ShellEmb8 W₁₁.n t₀
  let liftTet : (Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n) →
      (Fin M₀.n × Fin M₀.n × Fin M₀.n × Fin M₀.n) := fun t =>
    (oldV t.1, oldV t.2.1, oldV t.2.2.1, oldV t.2.2.2)
  let mapShellTet : (Fin 8 × Fin 8 × Fin 8 × Fin 8) →
      (Fin M₀.n × Fin M₀.n × Fin M₀.n × Fin M₀.n) := fun σ =>
    (emb σ.1, emb σ.2.1, emb σ.2.2.1, emb σ.2.2.2)
  let π_old : (Fin M₀.n → ℝ) → (Fin W₁₁.n → ℝ) := fun w i => w (oldV i)
  let extZero8 : (Fin W₁₁.n → ℝ) → (Fin M₀.n → ℝ) := fun z k =>
    if hk : k.val < W₁₁.n then z ⟨k.val, hk⟩ else 0

  have hCard4_t0 : (zhTetFinset t₀).card = 4 := hMan.2.2.1 t₀ ht₀

  have hCard3 : ∀ a b c : Fin W₁₁.n, ({a, b, c} : Finset (Fin W₁₁.n)).card ≤ 3 := by
    intro a b c
    calc ({a, b, c} : Finset (Fin W₁₁.n)).card
        ≤ ({b, c} : Finset (Fin W₁₁.n)).card + 1 := Finset.card_insert_le a {b, c}
      _ ≤ ({c} : Finset (Fin W₁₁.n)).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le b {c}) 1
      _ = 3 := by simp

  have hvt0_inj : Function.Injective v_t0 := by
    intro q₁ q₂ hEq
    fin_cases q₁ <;> fin_cases q₂ <;> first | rfl | (
      exfalso
      dsimp [v_t0] at hEq
      have hSub : ∃ a b c : Fin W₁₁.n, zhTetFinset t₀ ⊆ {a, b, c} := by
        first
        | refine ⟨t₀.2.1, t₀.2.2.1, t₀.2.2.2, fun x hx => ?_⟩;
          simp [zhTetFinset, hEq] at hx ⊢; tauto
        | refine ⟨t₀.1, t₀.2.2.1, t₀.2.2.2, fun x hx => ?_⟩;
          simp [zhTetFinset, hEq] at hx ⊢; tauto
        | refine ⟨t₀.1, t₀.2.1, t₀.2.2.2, fun x hx => ?_⟩;
          simp [zhTetFinset, hEq] at hx ⊢; tauto
      obtain ⟨a, b, c, hsub⟩ := hSub
      have hle := le_trans (Finset.card_le_card hsub) (hCard3 a b c)
      omega)

  have hOldInj : Function.Injective oldV := by
    intro a b h
    exact Fin.ext (by simpa [oldV, pssVertOld] using congrArg Fin.val h)

  have hEmbO8 : ∀ q : Fin 4, emb (pssOldTet0_O8 q) = oldV (v_t0 q) := by
    intro q; fin_cases q <;> rfl
  have hEmbM8 : ∀ j : Fin 4, emb (pssOldTet0_M8 j) = midV j := by
    intro j; fin_cases j <;> rfl
  have hv_emb : v = emb (pssOldTet0_O8 r) := (hEmbO8 r).symm
  have hvr_mem_t0 : v_r ∈ zhTetFinset t₀ := by
    rw [hvr_def]; fin_cases r <;> simp [v_t0, zhTetFinset]

  have hEmbValLt : ∀ (u : Fin 8) (hu : u.val < 4), emb u = oldV (v_t0 ⟨u.val, hu⟩) := by
    rintro ⟨uval, hult⟩ hu
    interval_cases uval <;> rfl

  have hEmbValGe : ∀ u : Fin 8, 4 ≤ u.val → (emb u).val = W₁₁.n + (u.val - 4) := by
    rintro ⟨uval, hult⟩ hu
    interval_cases uval <;> rfl

  have hemb_inj : Function.Injective emb := by
    intro u₁ u₂ hEq
    by_cases h1 : u₁.val < 4 <;> by_cases h2 : u₂.val < 4
    · rw [hEmbValLt u₁ h1, hEmbValLt u₂ h2] at hEq
      have hq : (⟨u₁.val, h1⟩ : Fin 4) = ⟨u₂.val, h2⟩ := hvt0_inj (hOldInj hEq)
      exact Fin.ext (Fin.mk.inj hq)
    · exfalso
      have hv1 : (emb u₁).val < W₁₁.n := by
        rw [hEmbValLt u₁ h1]; exact (v_t0 ⟨u₁.val, h1⟩).isLt
      have hv2 : (emb u₂).val = W₁₁.n + (u₂.val - 4) := hEmbValGe u₂ (by omega)
      have hval := congrArg Fin.val hEq
      omega
    · exfalso
      have hv1 : (emb u₁).val = W₁₁.n + (u₁.val - 4) := hEmbValGe u₁ (by omega)
      have hv2 : (emb u₂).val < W₁₁.n := by
        rw [hEmbValLt u₂ h2]; exact (v_t0 ⟨u₂.val, h2⟩).isLt
      have hval := congrArg Fin.val hEq
      omega
    · have hv1 := hEmbValGe u₁ (by omega)
      have hv2 := hEmbValGe u₂ (by omega)
      have hval := congrArg Fin.val hEq
      exact Fin.ext (by omega)

  have hMissingVert : ∀ t ∈ W₁₁.tets, t ≠ t₀ → v_r ∈ zhTetFinset t →
      ∃ q : Fin 4, q ≠ r ∧ v_t0 q ∉ zhTetFinset t := by
    intro t ht ht_ne hvr_t
    have hSetNe : zhTetFinset t ≠ zhTetFinset t₀ :=
      fun hEq => ht_ne (List.inj_on_of_nodup_map hMan.2.1 ht ht₀ hEq)
    have hCard_t : (zhTetFinset t).card = 4 := hMan.2.2.1 t ht
    have hNotSub : ¬ (zhTetFinset t₀ ⊆ zhTetFinset t) := by
      intro hSub
      have hEq := (Finset.subset_iff_eq_of_card_le (by omega)).mp hSub
      exact hSetNe hEq.symm
    have hex : ∃ q : Fin 4, v_t0 q ∉ zhTetFinset t := by
      by_contra! hAll
      apply hNotSub
      intro x hx
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hAll 0
      · exact hAll 1
      · exact hAll 2
      · exact hAll 3
    obtain ⟨q, hq_out⟩ := hex
    exact ⟨q, fun hqr => hq_out (hqr ▸ hvr_t), hq_out⟩

  have hLiftMemIff : ∀ (t : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n) (i : Fin W₁₁.n),
      oldV i ∈ zhTetFinset (liftTet t) ↔ i ∈ zhTetFinset t := by
    intro t i
    simp only [liftTet, zhTetFinset, Finset.mem_insert, Finset.mem_singleton, hOldInj.eq_iff]

  have hMapShellFinset : ∀ σ : Fin 8 × Fin 8 × Fin 8 × Fin 8,
      zhTetFinset (mapShellTet σ) = (zhTetFinset σ).image emb := by
    intro σ
    ext x
    simp [mapShellTet, zhTetFinset]

  have hStarDichotomy : ∀ τ : Fin M₀.n × Fin M₀.n × Fin M₀.n × Fin M₀.n,
      (τ ∈ M₀.tets ∧ v ∈ zhTetFinset τ) ↔
        (∃ t ∈ W₁₁.tets, t ≠ t₀ ∧ v_r ∈ zhTetFinset t ∧ τ = liftTet t) ∨
        (∃ σ ∈ pssLayer12 pssOldTet0_O8 pssOldTet0_M8,
          pssOldTet0_O8 r ∈ zhTetFinset σ ∧ τ = mapShellTet σ) := by
    intro τ
    have hM0TetsEq : M₀.tets =
        (W₁₁.tets.filter (· != t₀)).map liftTet ++
        ((pssLayer12 pssOldTet0_O8 pssOldTet0_M8).map mapShellTet ++
         pssLayer12 midV inV) := rfl
    have hNotInLayer2 : τ ∈ pssLayer12 midV inV → v ∉ zhTetFinset τ := by
      intro hτ2 hvτ
      have hv_lt : v.val < W₁₁.n := v_r.isLt
      simp only [pssLayer12, List.mem_cons, List.not_mem_nil, or_false] at hτ2
      rcases hτ2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hvτ;
         rcases hvτ with h | h | h | h <;>
           (have hval := congrArg Fin.val h; dsimp [midV, inV, pssVertMid, pssVertIn] at hval; omega))
    rw [hM0TetsEq]
    constructor
    · rintro ⟨hτ, hvτ⟩
      rcases List.mem_append.mp hτ with hExt | hSh
      · obtain ⟨t, ht_filt, rfl⟩ := List.mem_map.mp hExt
        obtain ⟨ht_mem, ht_ne_b⟩ := List.mem_filter.mp ht_filt
        have ht_ne : t ≠ t₀ := by simpa using ht_ne_b
        have hvr_t : v_r ∈ zhTetFinset t := (hLiftMemIff t v_r).mp hvτ
        exact Or.inl ⟨t, ht_mem, ht_ne, hvr_t, rfl⟩
      · rcases List.mem_append.mp hSh with hL1 | hL2
        · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hL1
          rw [hv_emb, hMapShellFinset σ, Finset.mem_image] at hvτ
          obtain ⟨u, huσ, hu_eq⟩ := hvτ
          have hu_r : u = pssOldTet0_O8 r := hemb_inj hu_eq
          exact Or.inr ⟨σ, hσ, hu_r ▸ huσ, rfl⟩
        · exact False.elim (hNotInLayer2 hL2 hvτ)
    · rintro (⟨t, ht, ht_ne, hvr_t, rfl⟩ | ⟨σ, hσ, hrσ, rfl⟩)
      · refine ⟨List.mem_append_left _ (List.mem_map.mpr
          ⟨t, List.mem_filter.mpr ⟨ht, by simpa using ht_ne⟩, rfl⟩), ?_⟩
        exact (hLiftMemIff t v_r).mpr hvr_t
      · refine ⟨List.mem_append_right _ (List.mem_append_left _
          (List.mem_map.mpr ⟨σ, hσ, rfl⟩)), ?_⟩
        rw [hv_emb, hMapShellFinset σ]
        exact Finset.mem_image_of_mem emb hrσ

  have hM0Cases : ∀ k : Fin M₀.n,
      (∃ u : Fin 8, k = emb u) ∨
      (∃ i : Fin W₁₁.n, i ∉ zhTetFinset t₀ ∧ k = oldV i) ∨
      (∃ j : Fin 4, k = inV j) := by
    intro k
    by_cases hk : k.val < W₁₁.n
    · let i : Fin W₁₁.n := ⟨k.val, hk⟩
      have hki : k = oldV i := Fin.ext rfl
      by_cases hi : i ∈ zhTetFinset t₀
      · left
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with h0 | h1 | h2 | h3
        · exact ⟨0, by rw [hki, h0]; rfl⟩
        · exact ⟨1, by rw [hki, h1]; rfl⟩
        · exact ⟨2, by rw [hki, h2]; rfl⟩
        · exact ⟨3, by rw [hki, h3]; rfl⟩
      · exact Or.inr (Or.inl ⟨i, hi, hki⟩)
    · by_cases hk4 : k.val < W₁₁.n + 4
      · left
        let j : Fin 4 := ⟨k.val - W₁₁.n, by omega⟩
        have hkj : k = midV j := by ext; dsimp [j, midV, pssVertMid]; omega
        exact ⟨pssOldTet0_M8 j, by rw [hkj, hEmbM8 j]⟩
      · right; right
        have hk8 : k.val < W₁₁.n + 8 := k.isLt
        let j : Fin 4 := ⟨k.val - (W₁₁.n + 4), by omega⟩
        exact ⟨j, by ext; dsimp [j, inV, pssVertIn]; omega⟩

  have hExtM0 : ∀ w₁ w₂ : Fin M₀.n → ℝ,
      (∀ u : Fin 8, w₁ (emb u) = w₂ (emb u)) →
      (∀ i : Fin W₁₁.n, i ∉ zhTetFinset t₀ → w₁ (oldV i) = w₂ (oldV i)) →
      (∀ j : Fin 4, w₁ (inV j) = w₂ (inV j)) →
      w₁ = w₂ := by
    intro w₁ w₂ h1 h2 h3
    funext k
    rcases hM0Cases k with ⟨u, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, rfl⟩
    · exact h1 u
    · exact h2 i hi
    · exact h3 j

  have hTetFinsetEqImg : Finset.univ.filter (fun i : Fin W₁₁.n => i ∈ zhTetFinset t₀) =
      Finset.univ.image v_t0 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · rintro ⟨q, rfl⟩
      fin_cases q <;> simp [v_t0]

  have hSumM0 : ∀ w : Fin M₀.n → ℝ,
      ∑ k : Fin M₀.n, w k =
        (∑ u : Fin 8, w (emb u)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin W₁₁.n => i ∉ zhTetFinset t₀), w (oldV i)) +
        (∑ j : Fin 4, w (inV j)) := by
    intro w
    let f : Fin (W₁₁.n + 8) → ℝ := w
    change ∑ k : Fin (W₁₁.n + 8), f k = _
    rw [Fin.sum_univ_add]
    have hOldSplit : ∑ i : Fin W₁₁.n, f (Fin.castAdd 8 i) =
        (∑ q : Fin 4, w (oldV (v_t0 q))) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin W₁₁.n => i ∉ zhTetFinset t₀), w (oldV i)) := by
      change ∑ i ∈ Finset.univ, w (oldV i) = _
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin W₁₁.n => i ∈ zhTetFinset t₀)]
      rw [hTetFinsetEqImg, Finset.sum_image (fun a _ b _ h => hvt0_inj h)]
    have hTailSplit : ∑ m : Fin 8, f (Fin.natAdd W₁₁.n m) =
        (∑ j : Fin 4, w (midV j)) + (∑ j : Fin 4, w (inV j)) := by
      rw [Fin.sum_univ_eight, Fin.sum_univ_four, Fin.sum_univ_four]
      have hn0 : Fin.natAdd W₁₁.n (0 : Fin 8) = midV 0 := Fin.ext (by simp [Fin.natAdd, midV, pssVertMid])
      have hn1 : Fin.natAdd W₁₁.n (1 : Fin 8) = midV 1 := Fin.ext (by simp [Fin.natAdd, midV, pssVertMid])
      have hn2 : Fin.natAdd W₁₁.n (2 : Fin 8) = midV 2 := Fin.ext (by simp [Fin.natAdd, midV, pssVertMid])
      have hn3 : Fin.natAdd W₁₁.n (3 : Fin 8) = midV 3 := Fin.ext (by simp [Fin.natAdd, midV, pssVertMid])
      have hn4 : Fin.natAdd W₁₁.n (4 : Fin 8) = inV 0 := Fin.ext (by simp [Fin.natAdd, inV, pssVertIn])
      have hn5 : Fin.natAdd W₁₁.n (5 : Fin 8) = inV 1 := Fin.ext (by simp [Fin.natAdd, inV, pssVertIn])
      have hn6 : Fin.natAdd W₁₁.n (6 : Fin 8) = inV 2 := Fin.ext (by simp [Fin.natAdd, inV, pssVertIn])
      have hn7 : Fin.natAdd W₁₁.n (7 : Fin 8) = inV 3 := Fin.ext (by simp [Fin.natAdd, inV, pssVertIn])
      change w (Fin.natAdd W₁₁.n 0) + w (Fin.natAdd W₁₁.n 1) + w (Fin.natAdd W₁₁.n 2) +
          w (Fin.natAdd W₁₁.n 3) + w (Fin.natAdd W₁₁.n 4) + w (Fin.natAdd W₁₁.n 5) +
          w (Fin.natAdd W₁₁.n 6) + w (Fin.natAdd W₁₁.n 7) = _
      rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7]
      ring
    have hEmbSum : ∑ u : Fin 8, w (emb u) =
        (∑ q : Fin 4, w (oldV (v_t0 q))) + (∑ j : Fin 4, w (midV j)) := by
      rw [Fin.sum_univ_eight, Fin.sum_univ_four, Fin.sum_univ_four]
      change w (emb (pssOldTet0_O8 0)) + w (emb (pssOldTet0_O8 1)) +
          w (emb (pssOldTet0_O8 2)) + w (emb (pssOldTet0_O8 3)) +
          w (emb (pssOldTet0_M8 0)) + w (emb (pssOldTet0_M8 1)) +
          w (emb (pssOldTet0_M8 2)) + w (emb (pssOldTet0_M8 3)) = _
      rw [hEmbO8 0, hEmbO8 1, hEmbO8 2, hEmbO8 3, hEmbM8 0, hEmbM8 1, hEmbM8 2, hEmbM8 3]
      ring
    rw [hOldSplit, hTailSplit, hEmbSum]
    ring

  have hLeft_π : ∀ z : Fin W₁₁.n → ℝ, π_old (extZero8 z) = z := by
    intro z; funext i
    dsimp only [π_old, extZero8, oldV, pssVertOld]
    have hi : (Fin.castAdd 8 i).val < W₁₁.n := i.isLt
    simp only [hi, ↓reduceDIte]; rfl

  have hRight_π : ∀ w : Fin M₀.n → ℝ,
      (∀ k : Fin M₀.n, W₁₁.n ≤ k.val → w k = 0) → extZero8 (π_old w) = w := by
    intro w hw_tail; funext k
    dsimp only [extZero8, π_old, oldV, pssVertOld]
    split_ifs with hk
    · congr 1
    · exact (hw_tail k (Nat.le_of_not_lt hk)).symm

  have hSum_ext : ∀ z : Fin W₁₁.n → ℝ, ∑ k : Fin M₀.n, extZero8 z k = ∑ i : Fin W₁₁.n, z i := by
    intro z
    let f : Fin (W₁₁.n + 8) → ℝ := extZero8 z
    change ∑ k : Fin (W₁₁.n + 8), f k = _
    rw [Fin.sum_univ_add]
    have h1 : ∑ i : Fin W₁₁.n, f (Fin.castAdd 8 i) = ∑ i : Fin W₁₁.n, z i :=
      Finset.sum_congr rfl fun i _ => congrFun (hLeft_π z) i
    have h2 : ∑ m : Fin 8, f (Fin.natAdd W₁₁.n m) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      change (if hk : (Fin.natAdd W₁₁.n m).val < W₁₁.n then z ⟨_, hk⟩ else 0) = 0
      have hnk : ¬ (Fin.natAdd W₁₁.n m).val < W₁₁.n := by simp [Fin.natAdd]
      simp only [hnk, ↓reduceDIte]
    rw [h1, h2, add_zero]

  have hLiftTailOut : ∀ (t : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n) (k : Fin M₀.n),
      W₁₁.n ≤ k.val → k ∉ zhTetFinset (liftTet t) := by
    intro t k hk hmem
    simp only [liftTet, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h <;> (rw [h] at hk; dsimp [oldV, pssVertOld] at hk; omega)

  have hBaryCombAt : ∀ (c : Fin 4 → ℝ) (q : Fin 4),
      zhTetBaryComb W₁₁.n t₀ c (v_t0 q) = c q := by
    intro c q
    have h01 : t₀.1 ≠ t₀.2.1 := fun h => by have := @hvt0_inj 0 1 h; revert this; decide
    have h02 : t₀.1 ≠ t₀.2.2.1 := fun h => by have := @hvt0_inj 0 2 h; revert this; decide
    have h03 : t₀.1 ≠ t₀.2.2.2 := fun h => by have := @hvt0_inj 0 3 h; revert this; decide
    have h12 : t₀.2.1 ≠ t₀.2.2.1 := fun h => by have := @hvt0_inj 1 2 h; revert this; decide
    have h13 : t₀.2.1 ≠ t₀.2.2.2 := fun h => by have := @hvt0_inj 1 3 h; revert this; decide
    have h23 : t₀.2.2.1 ≠ t₀.2.2.2 := fun h => by have := @hvt0_inj 2 3 h; revert this; decide
    dsimp only [zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases q
    · change _ = c 0; dsimp [v_t0]
      simp [Pi.single_eq_same, Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h02, Pi.single_eq_of_ne h03]
    · change _ = c 1; dsimp [v_t0]
      simp [Pi.single_eq_same, Pi.single_eq_of_ne h01.symm, Pi.single_eq_of_ne h12, Pi.single_eq_of_ne h13]
    · change _ = c 2; dsimp [v_t0]
      simp [Pi.single_eq_same, Pi.single_eq_of_ne h02.symm, Pi.single_eq_of_ne h12.symm, Pi.single_eq_of_ne h23]
    · change _ = c 3; dsimp [v_t0]
      simp [Pi.single_eq_same, Pi.single_eq_of_ne h03.symm, Pi.single_eq_of_ne h13.symm, Pi.single_eq_of_ne h23.symm]

  have hBaryCombOut : ∀ (c : Fin 4 → ℝ) (i : Fin W₁₁.n),
      i ∉ zhTetFinset t₀ → zhTetBaryComb W₁₁.n t₀ c i = 0 := by
    intro c i hi
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rcases hi with ⟨h1, h2, h3, h4⟩
    dsimp only [zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h3, Pi.single_eq_of_ne h4]

  have hBaryCombMem : ∀ c : Fin 4 → ℝ,
      (∀ q : Fin 4, 0 ≤ c q) → ∑ q : Fin 4, c q = 1 →
      zhTetBaryComb W₁₁.n t₀ c ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) := by
    intro c hc_nn hc_sum
    refine ⟨fun i => ?_, ?_, fun i hi => hBaryCombOut c i hi⟩
    · by_cases hi : i ∈ zhTetFinset t₀
      · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · change 0 ≤ zhTetBaryComb W₁₁.n t₀ c (v_t0 0); rw [hBaryCombAt]; exact hc_nn 0
        · change 0 ≤ zhTetBaryComb W₁₁.n t₀ c (v_t0 1); rw [hBaryCombAt]; exact hc_nn 1
        · change 0 ≤ zhTetBaryComb W₁₁.n t₀ c (v_t0 2); rw [hBaryCombAt]; exact hc_nn 2
        · change 0 ≤ zhTetBaryComb W₁₁.n t₀ c (v_t0 3); rw [hBaryCombAt]; exact hc_nn 3
      · rw [hBaryCombOut c i hi]
    · have h1 : ∑ i : Fin W₁₁.n, zhTetBaryComb W₁₁.n t₀ c i * (1 : ℝ) = ∑ q : Fin 4, c q := by
        dsimp only [zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hSumSingle]
        rw [Fin.sum_univ_four]
        ring
      simp only [mul_one] at h1
      exact h1.trans hc_sum

  have hCarrierT0 : ∀ z ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀),
      (∀ q : Fin 4, 0 ≤ z (v_t0 q)) ∧
      ∑ q : Fin 4, z (v_t0 q) = 1 ∧
      zhTetBaryComb W₁₁.n t₀ (fun q => z (v_t0 q)) = z := by
    intro z hz
    refine ⟨fun q => hz.1 (v_t0 q), ?_, ?_⟩
    · have hSplit := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin W₁₁.n => i ∈ zhTetFinset t₀) z
      have hOut0 : ∑ i ∈ Finset.univ.filter (fun i : Fin W₁₁.n => i ∉ zhTetFinset t₀), z i = 0 := by
        refine Finset.sum_eq_zero fun i hi => hz.2.2 i (Finset.mem_filter.mp hi).2
      rw [hTetFinsetEqImg, Finset.sum_image (fun a _ b _ h => hvt0_inj h), hOut0, add_zero] at hSplit
      exact hSplit.trans hz.2.1
    · funext i
      by_cases hi : i ∈ zhTetFinset t₀
      · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact hBaryCombAt (fun q => z (v_t0 q)) 0
        · exact hBaryCombAt (fun q => z (v_t0 q)) 1
        · exact hBaryCombAt (fun q => z (v_t0 q)) 2
        · exact hBaryCombAt (fun q => z (v_t0 q)) 3
      · rw [hBaryCombOut _ i hi, hz.2.2 i hi]

  let L_Vr : (Fin M₀.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ) := {
    toFun := fun w i =>
      w (oldV i) + ∑ j : Fin 4, w (midV j) *
        zhTetBaryComb W₁₁.n t₀ (pssOldTet0_ShellBary4 r (pssOldTet0_M8 j)) i
    map_add' := fun w₁ w₂ => by
      funext i; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
    map_smul' := fun c w => by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
      ring
  }

  let pos_3d : Fin M₀.n → R3 := fun x =>
    if x = emb 0 then pssOldTet0_Pos8 r 0
    else if x = emb 1 then pssOldTet0_Pos8 r 1
    else if x = emb 2 then pssOldTet0_Pos8 r 2
    else if x = emb 3 then pssOldTet0_Pos8 r 3
    else if x = emb 4 then pssOldTet0_Pos8 r 4
    else if x = emb 5 then pssOldTet0_Pos8 r 5
    else if x = emb 6 then pssOldTet0_Pos8 r 6
    else if x = emb 7 then pssOldTet0_Pos8 r 7
    else 0

  let es_Vr : Fin M₀.n → PSSPAExpr W₁₁.n := fun x =>
    if hx : x.val < W₁₁.n then
      let i : Fin W₁₁.n := ⟨x.val, hx⟩
      if i = t₀.1 then pssOldTet0_MapPAExpr v_t0 (pssOldTet0_Es8 r (pssOldTet0_O8 0))
      else if i = t₀.2.1 then pssOldTet0_MapPAExpr v_t0 (pssOldTet0_Es8 r (pssOldTet0_O8 1))
      else if i = t₀.2.2.1 then pssOldTet0_MapPAExpr v_t0 (pssOldTet0_Es8 r (pssOldTet0_O8 2))
      else if i = t₀.2.2.2 then pssOldTet0_MapPAExpr v_t0 (pssOldTet0_Es8 r (pssOldTet0_O8 3))
      else .var i
    else if hx4 : x.val - W₁₁.n < 4 then
      pssOldTet0_MapPAExpr v_t0 (pssOldTet0_Es8 r (pssOldTet0_M8 ⟨x.val - W₁₁.n, hx4⟩))
    else
      .const 0

  let G_Vr : (Fin W₁₁.n → ℝ) → (Fin M₀.n → ℝ) := fun z i => pssEvalPAExpr (es_Vr i) z

  have hPos3dEmb : ∀ u : Fin 8, pos_3d (emb u) = pssOldTet0_Pos8 r u := by
    intro u
    fin_cases u <;> dsimp only [pos_3d] <;> simp [hemb_inj.eq_iff]

  have hEvalMapPA : ∀ (e : PSSPAExpr 4) (z : Fin W₁₁.n → ℝ),
      pssEvalPAExpr (pssOldTet0_MapPAExpr v_t0 e) z = pssEvalPAExpr e (z ∘ v_t0) := by
    intro e z
    induction e with
    | var q => rfl
    | const c => rfl
    | add e₁ e₂ ih₁ ih₂ => simp [pssOldTet0_MapPAExpr, pssEvalPAExpr, ih₁, ih₂]
    | smul c e ih => simp [pssOldTet0_MapPAExpr, pssEvalPAExpr, ih]
    | max e₁ e₂ ih₁ ih₂ => simp [pssOldTet0_MapPAExpr, pssEvalPAExpr, ih₁, ih₂]
    | min e₁ e₂ ih₁ ih₂ => simp [pssOldTet0_MapPAExpr, pssEvalPAExpr, ih₁, ih₂]

  have hGVr_mid : ∀ (z : Fin W₁₁.n → ℝ) (j : Fin 4),
      G_Vr z (midV j) = Ψ8 (z ∘ v_t0) (pssOldTet0_M8 j) := by
    intro z j
    dsimp only [G_Vr, es_Vr, midV, pssVertMid]
    have hn : ¬ (W₁₁.n + j.val < W₁₁.n) := by omega
    have h4 : (W₁₁.n + j.val) - W₁₁.n < 4 := by omega
    have hj : (⟨(W₁₁.n + j.val) - W₁₁.n, h4⟩ : Fin 4) = j := by
      ext; dsimp; omega
    simp only [hn, ↓reduceDIte, h4, hj, hEvalMapPA]
    rfl

  have hGVr_emb : ∀ (z : Fin W₁₁.n → ℝ) (u : Fin 8),
      G_Vr z (emb u) = Ψ8 (z ∘ v_t0) u := by
    intro z u
    have h01 : t₀.1 ≠ t₀.2.1 := fun h => by have := @hvt0_inj 0 1 h; revert this; decide
    have h02 : t₀.1 ≠ t₀.2.2.1 := fun h => by have := @hvt0_inj 0 2 h; revert this; decide
    have h03 : t₀.1 ≠ t₀.2.2.2 := fun h => by have := @hvt0_inj 0 3 h; revert this; decide
    have h12 : t₀.2.1 ≠ t₀.2.2.1 := fun h => by have := @hvt0_inj 1 2 h; revert this; decide
    have h13 : t₀.2.1 ≠ t₀.2.2.2 := fun h => by have := @hvt0_inj 1 3 h; revert this; decide
    have h23 : t₀.2.2.1 ≠ t₀.2.2.2 := fun h => by have := @hvt0_inj 2 3 h; revert this; decide
    fin_cases u
    · dsimp only [G_Vr, es_Vr, emb, pssOldTet0_ShellEmb8, pssVertOld]
      simp [t₀.1.isLt, hEvalMapPA]; rfl
    · dsimp only [G_Vr, es_Vr, emb, pssOldTet0_ShellEmb8, pssVertOld]
      simp [t₀.2.1.isLt, h01.symm, hEvalMapPA]; rfl
    · dsimp only [G_Vr, es_Vr, emb, pssOldTet0_ShellEmb8, pssVertOld]
      simp [t₀.2.2.1.isLt, h02.symm, h12.symm, hEvalMapPA]; rfl
    · dsimp only [G_Vr, es_Vr, emb, pssOldTet0_ShellEmb8, pssVertOld]
      simp [t₀.2.2.2.isLt, h03.symm, h13.symm, h23.symm, hEvalMapPA]; rfl
    · exact hGVr_mid z 0
    · exact hGVr_mid z 1
    · exact hGVr_mid z 2
    · exact hGVr_mid z 3

  have hGVr_out : ∀ (z : Fin W₁₁.n → ℝ) (i : Fin W₁₁.n),
      i ∉ zhTetFinset t₀ → G_Vr z (oldV i) = z i := by
    intro z i hi
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rcases hi with ⟨h1, h2, h3, h4⟩
    dsimp only [G_Vr, es_Vr, oldV, pssVertOld]
    have hi_lt : (Fin.castAdd 8 i).val < W₁₁.n := i.isLt
    have hi_eta : (⟨(Fin.castAdd 8 i).val, hi_lt⟩ : Fin W₁₁.n) = i := Fin.ext rfl
    simp only [hi_lt, ↓reduceDIte, hi_eta, h1, h2, h3, h4, ↓reduceIte, pssEvalPAExpr]

  have hGVr_in : ∀ (z : Fin W₁₁.n → ℝ) (j : Fin 4),
      G_Vr z (inV j) = 0 := by
    intro z j
    dsimp only [G_Vr, es_Vr, inV, pssVertIn]
    have hn : ¬ (W₁₁.n + 4 + j.val < W₁₁.n) := by omega
    have hn4 : ¬ ((W₁₁.n + 4 + j.val) - W₁₁.n < 4) := by omega
    simp only [hn, hn4, ↓reduceDIte, pssEvalPAExpr]

  have hGVr_eq_ext : ∀ z : Fin W₁₁.n → ℝ,
      (∀ q : Fin 4, 0 ≤ z (v_t0 q)) →
      (∃ q : Fin 4, q ≠ r ∧ z (v_t0 q) = 0) →
      G_Vr z = extZero8 z := by
    intro z hz_nn hex0
    obtain ⟨hDomO, hDomM⟩ := hDomino8 (z ∘ v_t0) hz_nn hex0
    apply hExtM0
    · intro u
      rw [hGVr_emb z u]
      fin_cases u
      · change Ψ8 (z ∘ v_t0) (pssOldTet0_O8 0) = π_old (extZero8 z) t₀.1
        rw [hDomO 0, hLeft_π z]; rfl
      · change Ψ8 (z ∘ v_t0) (pssOldTet0_O8 1) = π_old (extZero8 z) t₀.2.1
        rw [hDomO 1, hLeft_π z]; rfl
      · change Ψ8 (z ∘ v_t0) (pssOldTet0_O8 2) = π_old (extZero8 z) t₀.2.2.1
        rw [hDomO 2, hLeft_π z]; rfl
      · change Ψ8 (z ∘ v_t0) (pssOldTet0_O8 3) = π_old (extZero8 z) t₀.2.2.2
        rw [hDomO 3, hLeft_π z]; rfl
      · change Ψ8 (z ∘ v_t0) (pssOldTet0_M8 0) = extZero8 z (midV 0)
        rw [hDomM 0]; dsimp [extZero8, midV, pssVertMid]; simp
      · change Ψ8 (z ∘ v_t0) (pssOldTet0_M8 1) = extZero8 z (midV 1)
        rw [hDomM 1]; dsimp [extZero8, midV, pssVertMid]; simp
      · change Ψ8 (z ∘ v_t0) (pssOldTet0_M8 2) = extZero8 z (midV 2)
        rw [hDomM 2]; dsimp [extZero8, midV, pssVertMid]; simp
      · change Ψ8 (z ∘ v_t0) (pssOldTet0_M8 3) = extZero8 z (midV 3)
        rw [hDomM 3]; dsimp [extZero8, midV, pssVertMid]; simp
    · intro i hi
      change G_Vr z (oldV i) = π_old (extZero8 z) i
      rw [hGVr_out z i hi, hLeft_π z]
    · intro j
      rw [hGVr_in z j]
      dsimp [extZero8, inV, pssVertIn]
      have hn : ¬ (W₁₁.n + 4 + j.val < W₁₁.n) := by omega
      simp [hn]

  have hLVr_oldSingle : ∀ a : Fin W₁₁.n,
      L_Vr (Pi.single (oldV a) 1) = Pi.single a 1 := by
    intro a; funext i
    change (Pi.single (oldV a) (1 : ℝ) : Fin M₀.n → ℝ) (oldV i) +
      ∑ j : Fin 4, (Pi.single (oldV a) (1 : ℝ) : Fin M₀.n → ℝ) (midV j) * _ =
      (Pi.single a (1 : ℝ) : Fin W₁₁.n → ℝ) i
    have hMid0 : ∀ j : Fin 4,
        (Pi.single (oldV a) (1 : ℝ) : Fin M₀.n → ℝ) (midV j) = 0 := by
      intro j
      apply Pi.single_eq_of_ne
      intro hEq
      have hval := congrArg Fin.val hEq
      dsimp [oldV, midV, pssVertOld, pssVertMid] at hval
      omega
    have hOldEq : (Pi.single (oldV a) (1 : ℝ) : Fin M₀.n → ℝ) (oldV i) =
        (Pi.single a (1 : ℝ) : Fin W₁₁.n → ℝ) i := by
      by_cases hia : i = a
      · subst hia; simp
      · simp [Pi.single_eq_of_ne hia, Pi.single_eq_of_ne (fun h => hia (hOldInj h))]
    simp [hMid0, hOldEq]

  have hLVr_midZero : ∀ w : Fin M₀.n → ℝ,
      (∀ j : Fin 4, w (midV j) = 0) → L_Vr w = π_old w := by
    intro w hw; funext i
    change w (oldV i) + ∑ j : Fin 4, w (midV j) * _ = w (oldV i)
    simp [hw]

  have hLVr_shell : ∀ w : Fin M₀.n → ℝ,
      (∀ i : Fin W₁₁.n, i ∉ zhTetFinset t₀ → w (oldV i) = 0) →
      L_Vr w = zhTetBaryComb W₁₁.n t₀ (pssOldTet0_B8 r (fun u => w (emb u))) := by
    intro w hw_out
    funext i
    by_cases hi : i ∈ zhTetFinset t₀
    · have hexq : ∃ q : Fin 4, i = v_t0 q := by
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      obtain ⟨q, rfl⟩ := hexq
      rw [hBaryCombAt _ q]
      change w (oldV (v_t0 q)) + ∑ j : Fin 4, w (midV j) *
        zhTetBaryComb W₁₁.n t₀ (pssOldTet0_ShellBary4 r (pssOldTet0_M8 j)) (v_t0 q) =
        ∑ u : Fin 8, w (emb u) * pssOldTet0_ShellBary4 r u q
      simp_rw [hBaryCombAt _ q]
      rw [Fin.sum_univ_eight, Fin.sum_univ_four]
      change w (oldV (v_t0 q)) +
        (w (midV 0) * pssOldTet0_ShellBary4 r (pssOldTet0_M8 0) q +
         w (midV 1) * pssOldTet0_ShellBary4 r (pssOldTet0_M8 1) q +
         w (midV 2) * pssOldTet0_ShellBary4 r (pssOldTet0_M8 2) q +
         w (midV 3) * pssOldTet0_ShellBary4 r (pssOldTet0_M8 3) q) =
        w (emb (pssOldTet0_O8 0)) * pssOldTet0_ShellBary4 r (pssOldTet0_O8 0) q +
        w (emb (pssOldTet0_O8 1)) * pssOldTet0_ShellBary4 r (pssOldTet0_O8 1) q +
        w (emb (pssOldTet0_O8 2)) * pssOldTet0_ShellBary4 r (pssOldTet0_O8 2) q +
        w (emb (pssOldTet0_O8 3)) * pssOldTet0_ShellBary4 r (pssOldTet0_O8 3) q +
        w (emb (pssOldTet0_M8 0)) * pssOldTet0_ShellBary4 r (pssOldTet0_M8 0) q +
        w (emb (pssOldTet0_M8 1)) * pssOldTet0_ShellBary4 r (pssOldTet0_M8 1) q +
        w (emb (pssOldTet0_M8 2)) * pssOldTet0_ShellBary4 r (pssOldTet0_M8 2) q +
        w (emb (pssOldTet0_M8 3)) * pssOldTet0_ShellBary4 r (pssOldTet0_M8 3) q
      rw [hEmbO8 0, hEmbO8 1, hEmbO8 2, hEmbO8 3, hEmbM8 0, hEmbM8 1, hEmbM8 2, hEmbM8 3,
          hBaryKron q 0, hBaryKron q 1, hBaryKron q 2, hBaryKron q 3]
      fin_cases q <;> simp <;> ring
    · rw [hBaryCombOut _ i hi]
      change w (oldV i) + ∑ j : Fin 4, w (midV j) *
        zhTetBaryComb W₁₁.n t₀ (pssOldTet0_ShellBary4 r (pssOldTet0_M8 j)) i = 0
      rw [hw_out i hi]
      simp [hBaryCombOut _ i hi]

  have hEmbNotOldOut : ∀ (u : Fin 8) (i : Fin W₁₁.n),
      i ∉ zhTetFinset t₀ → emb u ≠ oldV i := by
    have hvt0_mem : ∀ q' : Fin 4, v_t0 q' ∈ zhTetFinset t₀ := by
      intro q'; fin_cases q' <;> simp [v_t0, zhTetFinset]
    intro u i hi hEq
    by_cases hu4 : u.val < 4
    · rw [hEmbValLt u hu4] at hEq
      have hi_eq : v_t0 ⟨u.val, hu4⟩ = i := hOldInj hEq
      exact hi (hi_eq ▸ hvt0_mem ⟨u.val, hu4⟩)
    · have hv_emb_ge : (emb u).val = W₁₁.n + (u.val - 4) := hEmbValGe u (by omega)
      have hv_old_lt : (oldV i).val < W₁₁.n := i.isLt
      have hval := congrArg Fin.val hEq
      omega

  have hEmbNotIn : ∀ (u : Fin 8) (j : Fin 4), emb u ≠ inV j := by
    intro u j hEq
    have hv_in : (inV j).val = W₁₁.n + 4 + j.val := rfl
    have hval := congrArg Fin.val hEq
    by_cases hu4 : u.val < 4
    · have hv_lt : (emb u).val < W₁₁.n := by
        rw [hEmbValLt u hu4]; exact (v_t0 ⟨u.val, hu4⟩).isLt
      omega
    · have hv_ge : (emb u).val = W₁₁.n + (u.val - 4) := hEmbValGe u (by omega)
      have hu8 : u.val < 8 := u.isLt
      omega

  have hLVr_embSingle : ∀ u : Fin 8,
      L_Vr (Pi.single (emb u) 1) = zhTetBaryComb W₁₁.n t₀ (pssOldTet0_ShellBary4 r u) := by
    intro u
    rw [hLVr_shell (Pi.single (emb u) 1)]
    · congr 1
      funext q
      dsimp only [pssOldTet0_B8]
      have hEq1 : ∀ x : Fin 8,
          (Pi.single (emb u) (1 : ℝ) : Fin M₀.n → ℝ) (emb x) =
            (Pi.single u (1 : ℝ) : Fin 8 → ℝ) x := by
        intro x
        by_cases hxu : x = u
        · subst hxu; simp
        · simp [Pi.single_eq_of_ne hxu, Pi.single_eq_of_ne (fun h => hxu (hemb_inj h))]
      simp_rw [hEq1]
      exact hSumSingle u (fun x => pssOldTet0_ShellBary4 r x q)
    · intro i hi
      apply Pi.single_eq_of_ne
      exact fun hEq => hEmbNotOldOut u i hi hEq.symm

  have hFwdStar : ∀ w ∈ M₀.closedStar v,
      L_Vr w ∈ W₁₁.closedStar v_r ∧ G_Vr (L_Vr w) = w := by
    rintro w ⟨τ, hτ, hvτ, hw⟩
    rcases (hStarDichotomy τ).mp ⟨hτ, hvτ⟩ with
      ⟨t, ht, ht_ne, hvr_t, rfl⟩ | ⟨σ, hσ, hrσ, rfl⟩
    · have hw_tail : ∀ k : Fin M₀.n, W₁₁.n ≤ k.val → w k = 0 :=
        fun k hk => hw.2.2 k (hLiftTailOut t k hk)
      have hw_mid0 : ∀ j : Fin 4, w (midV j) = 0 :=
        fun j => hw_tail (midV j) (by dsimp [midV, pssVertMid]; omega)
      have hLw : L_Vr w = π_old w := hLVr_midZero w hw_mid0
      have hπ_mem : π_old w ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t) := by
        refine ⟨fun i => hw.1 (oldV i), ?_, fun i hi => ?_⟩
        · have h1 := hSum_ext (π_old w)
          rw [hRight_π w hw_tail] at h1
          exact h1.symm.trans hw.2.1
        · exact hw.2.2 (oldV i) (fun h => hi ((hLiftMemIff t i).mp h))
      obtain ⟨q₀, hq₀_ne, hq₀_out⟩ := hMissingVert t ht ht_ne hvr_t
      have hGLw : G_Vr (π_old w) = extZero8 (π_old w) :=
        hGVr_eq_ext (π_old w) (fun q => hπ_mem.1 (v_t0 q)) ⟨q₀, hq₀_ne, hπ_mem.2.2 _ hq₀_out⟩
      rw [hLw]
      exact ⟨⟨t, ht, hvr_t, hπ_mem⟩, hGLw.trans (hRight_π w hw_tail)⟩
    · have hw_out : ∀ i : Fin W₁₁.n, i ∉ zhTetFinset t₀ → w (oldV i) = 0 := by
        intro i hi
        refine hw.2.2 (oldV i) ?_
        rw [hMapShellFinset σ, Finset.mem_image]
        rintro ⟨u, _, hEq⟩
        exact hEmbNotOldOut u i hi hEq
      have hw_in : ∀ j : Fin 4, w (inV j) = 0 := by
        intro j
        refine hw.2.2 (inV j) ?_
        rw [hMapShellFinset σ, Finset.mem_image]
        rintro ⟨u, _, hEq⟩
        exact hEmbNotIn u j hEq
      let w8 : Fin 8 → ℝ := fun u => w (emb u)
      have hw8_mem : w8 ∈ zhSimplexCarrier 8 (zhTetFinset σ) := by
        refine ⟨fun u => hw.1 (emb u), ?_, fun u hu => ?_⟩
        · have hSum := hSumM0 w
          have hOut0 : ∑ i ∈ Finset.univ.filter (fun i : Fin W₁₁.n => i ∉ zhTetFinset t₀), w (oldV i) = 0 :=
            Finset.sum_eq_zero fun i hi => hw_out i (Finset.mem_filter.mp hi).2
          have hIn0 : ∑ j : Fin 4, w (inV j) = 0 :=
            Finset.sum_eq_zero fun j _ => hw_in j
          rw [hOut0, hIn0, add_zero, add_zero] at hSum
          exact hSum.symm.trans hw.2.1
        · refine hw.2.2 (emb u) ?_
          rw [hMapShellFinset σ, Finset.mem_image]
          rintro ⟨u', hu', hEq⟩
          exact hu (hemb_inj hEq ▸ hu')
      obtain ⟨hb_nn, hb_sum, hΨb⟩ := hShellLeftInv σ hσ hrσ w8 hw8_mem
      have hLw : L_Vr w = zhTetBaryComb W₁₁.n t₀ (pssOldTet0_B8 r w8) := hLVr_shell w hw_out
      have hLw_mem : L_Vr w ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) := by
        rw [hLw]; exact hBaryCombMem _ hb_nn hb_sum
      refine ⟨⟨t₀, ht₀, hvr_mem_t0, hLw_mem⟩, ?_⟩
      apply hExtM0
      · intro u
        rw [hGVr_emb (L_Vr w) u, hLw]
        have hComp : (zhTetBaryComb W₁₁.n t₀ (pssOldTet0_B8 r w8)) ∘ v_t0 = pssOldTet0_B8 r w8 := by
          funext q; exact hBaryCombAt _ q
        rw [hComp, congrFun hΨb u]
      · intro i hi
        rw [hGVr_out (L_Vr w) i hi, hLw, hBaryCombOut _ i hi, hw_out i hi]
      · intro j
        rw [hGVr_in (L_Vr w) j, hw_in j]

  have hInvStar : ∀ z ∈ W₁₁.closedStar v_r,
      G_Vr z ∈ M₀.closedStar v ∧ L_Vr (G_Vr z) = z := by
    rintro z ⟨t, ht, hvr_t, hz⟩
    by_cases ht_eq : t = t₀
    · subst t
      obtain ⟨hc_nn, hc_sum, hc_bary⟩ := hCarrierT0 z hz
      obtain ⟨σ, hσ, hrσ, hΨ_mem, hBΨ⟩ := hShellRightInv (z ∘ v_t0) hc_nn hc_sum
      have hMemTet : mapShellTet σ ∈ M₀.tets ∧ v ∈ zhTetFinset (mapShellTet σ) :=
        (hStarDichotomy _).mpr (Or.inr ⟨σ, hσ, hrσ, rfl⟩)
      have hGz_out : ∀ i : Fin W₁₁.n, i ∉ zhTetFinset t₀ → G_Vr z (oldV i) = 0 := by
        intro i hi; rw [hGVr_out z i hi, hz.2.2 i hi]
      have hGz_mem : G_Vr z ∈ zhSimplexCarrier M₀.n (zhTetFinset (mapShellTet σ)) := by
        refine ⟨fun k => ?_, ?_, fun k hk => ?_⟩
        · rcases hM0Cases k with ⟨u, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, rfl⟩
          · rw [hGVr_emb z u]; exact hΨ_mem.1 u
          · rw [hGz_out i hi]
          · rw [hGVr_in z j]
        · rw [hSumM0 (G_Vr z)]
          have h1 : ∑ u : Fin 8, G_Vr z (emb u) = 1 := by
            simp_rw [hGVr_emb z]; exact hΨ_mem.2.1
          have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin W₁₁.n => i ∉ zhTetFinset t₀),
              G_Vr z (oldV i) = 0 :=
            Finset.sum_eq_zero fun i hi => hGz_out i (Finset.mem_filter.mp hi).2
          have h3 : ∑ j : Fin 4, G_Vr z (inV j) = 0 :=
            Finset.sum_eq_zero fun j _ => hGVr_in z j
          rw [h1, h2, h3, add_zero, add_zero]
        · rcases hM0Cases k with ⟨u, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, rfl⟩
          · rw [hGVr_emb z u]
            refine hΨ_mem.2.2 u (fun huσ => hk ?_)
            rw [hMapShellFinset σ]
            exact Finset.mem_image_of_mem emb huσ
          · exact hGz_out i hi
          · exact hGVr_in z j
      refine ⟨⟨_, hMemTet.1, hMemTet.2, hGz_mem⟩, ?_⟩
      rw [hLVr_shell (G_Vr z) hGz_out]
      have hEmbG : (fun u => G_Vr z (emb u)) = Ψ8 (z ∘ v_t0) := by
        funext u; exact hGVr_emb z u
      rw [hEmbG, hBΨ]
      exact hc_bary
    · obtain ⟨q₀, hq₀_ne, hq₀_out⟩ := hMissingVert t ht ht_eq hvr_t
      have hGz : G_Vr z = extZero8 z :=
        hGVr_eq_ext z (fun q => hz.1 (v_t0 q)) ⟨q₀, hq₀_ne, hz.2.2 _ hq₀_out⟩
      have hMemTet : liftTet t ∈ M₀.tets ∧ v ∈ zhTetFinset (liftTet t) :=
        (hStarDichotomy _).mpr (Or.inl ⟨t, ht, ht_eq, hvr_t, rfl⟩)
      have hExtMem : extZero8 z ∈ zhSimplexCarrier M₀.n (zhTetFinset (liftTet t)) := by
        refine ⟨fun k => ?_, (hSum_ext z).trans hz.2.1, fun k hk_out => ?_⟩
        · dsimp only [extZero8]; split_ifs with hk
          · exact hz.1 ⟨k.val, hk⟩
          · exact le_rfl
        · dsimp only [extZero8]; split_ifs with hk
          · exact hz.2.2 ⟨k.val, hk⟩ (fun hin => hk_out ((hLiftMemIff t ⟨k.val, hk⟩).mpr hin))
          · rfl
      have hExtMid0 : ∀ j : Fin 4, extZero8 z (midV j) = 0 := by
        intro j; dsimp [extZero8, midV, pssVertMid]; simp
      rw [hGz]
      exact ⟨⟨_, hMemTet.1, hMemTet.2, hExtMem⟩,
        (hLVr_midZero (extZero8 z) hExtMid0).trans (hLeft_π z)⟩

  refine ⟨L_Vr, pos_3d, es_Vr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hLVr_oldSingle v_r
  · intro w
    change w v + ∑ j : Fin 4, w (midV j) *
      zhTetBaryComb W₁₁.n t₀ (pssOldTet0_ShellBary4 r (pssOldTet0_M8 j)) (v_t0 r) = w v
    simp_rw [hBaryCombAt _ r, hBaryMidR]
    simp
  · exact fun w hw => (hFwdStar w hw).1
  · exact fun z hz => (hInvStar z hz).1
  · exact fun w hw => (hFwdStar w hw).2
  · exact fun z hz => (hInvStar z hz).2
  · intro τ hτ hvτ
    rcases (hStarDichotomy τ).mp ⟨hτ, hvτ⟩ with
      ⟨t, ht, _, hvr_t, rfl⟩ | ⟨σ, hσ, hrσ, rfl⟩
    · left
      refine ⟨t, ht, hvr_t, ?_⟩
      funext u
      dsimp only [Function.comp_apply, liftTet, zhStdTetEmbed, zhTetBaryComb]
      simp only [map_add, map_smul, hLVr_oldSingle]
    · right
      dsimp only [mapShellTet]
      rw [hPos3dEmb σ.1, hPos3dEmb σ.2.1, hPos3dEmb σ.2.2.1, hPos3dEmb σ.2.2.2]
      refine ⟨hPos8Det σ hσ hrσ, hPos8Mem σ.1, hPos8Mem σ.2.1, hPos8Mem σ.2.2.1, hPos8Mem σ.2.2.2, ?_⟩
      funext u
      dsimp only [Function.comp_apply]
      let lam : Fin 4 → ℝ := ![1 - u 0 - u 1 - u 2, u 0, u 1, u 2]
      have hLC : (Fintype.linearCombination ℝ pos_3d)
          (zhStdTetEmbed M₀.n (emb σ.1, emb σ.2.1, emb σ.2.2.1, emb σ.2.2.2) u) =
          lam 0 • pssOldTet0_Pos8 r σ.1 + lam 1 • pssOldTet0_Pos8 r σ.2.1 +
          lam 2 • pssOldTet0_Pos8 r σ.2.2.1 + lam 3 • pssOldTet0_Pos8 r σ.2.2.2 := by
        dsimp only [zhStdTetEmbed, zhTetBaryComb]
        simp only [map_add, map_smul, Fintype.linearCombination_apply_single, one_smul, hPos3dEmb]
        rfl
      rw [hLC]
      dsimp only [zhStdTetEmbed]
      rw [hPos8EmbedEq σ u]
      change L_Vr (lam 0 • Pi.single (emb σ.1) 1 + lam 1 • Pi.single (emb σ.2.1) 1 +
          lam 2 • Pi.single (emb σ.2.2.1) 1 + lam 3 • Pi.single (emb σ.2.2.2) 1) = _
      simp only [map_add, map_smul, hLVr_embSingle]
      funext i
      dsimp only [zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring

