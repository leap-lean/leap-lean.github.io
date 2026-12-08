import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part02

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem convex_slice_polygon_centroid_triangulation : SlicePolygonStarProp :=
by
  have h_12 :
      (∀ (R_box : ℝ) (H : PolyCell3) (g : R3) (d : ℝ),
        0 < R_box →
        polyCellSet H ⊆ closedCube3 R_box →
        (interior (polyCellSet H)).Nonempty →
        (∀ p ∈ H, p.1 ≠ 0) →
        {y : R3 | y ∈ polyCellSet H ∧ inner ℝ g y = d}.Nonempty →
        (∀ p₁ ∈ H, ∀ p₂ ∈ H, ∀ p₃ ∈ H,
          det3Vec p₁.1 p₂.1 p₃.1 ≠ 0 →
          pullbackSolve3 p₁ p₂ p₃ ∈ polyCellSet H →
          inner ℝ g (pullbackSolve3 p₁ p₂ p₃) ≠ d) →
        ∃ (b_H : R3) (Q_raw : List R3),
          let P_H : Set R3 := {y : R3 | y ∈ polyCellSet H ∧ inner ℝ g y = d}
          g ≠ 0 ∧
          interior (polyCellSet H) = {x : R3 | ∀ p ∈ H, inner ℝ p.1 x < p.2} ∧
          3 ≤ Q_raw.length ∧
          Q_raw.Nodup ∧
          b_H ∈ interior (polyCellSet H) ∧
          inner ℝ g b_H = d ∧
          (Q_raw.map (fun q => q - b_H)).sum = 0 ∧
          (∃ y₁ ∈ P_H, ∃ y₂ ∈ P_H, crossR3 (y₁ - b_H) (y₂ - b_H) ≠ 0) ∧
          P_H = convexHull ℝ {q : R3 | q ∈ Q_raw} ∧
          (∀ q ∈ Q_raw, q ∈ P_H ∧
            (∀ x₁ ∈ P_H, ∀ x₂ ∈ P_H, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
              q = (1 - t) • x₁ + t • x₂ → x₁ = x₂) ∧
            (∃ p₁ ∈ H, ∃ p₂ ∈ H, det3Vec p₁.1 p₂.1 g ≠ 0 ∧
              inner ℝ p₁.1 q = p₁.2 ∧ inner ℝ p₂.1 q = p₂.2)) ∧
          (∀ y ∈ P_H, ∀ p ∈ H, inner ℝ p.1 y = p.2 → crossR3 p.1 g ≠ 0)) ∧
      (∀ (g : R3) (d σ_ori : ℝ) (b_H : R3),
        g ≠ 0 →
        (σ_ori = 1 ∨ σ_ori = -1) →
        inner ℝ g b_H = d →
        ∃ (π₂ : R3 →ᵃ[ℝ] (ℝ × ℝ)) (ι₂ : (ℝ × ℝ) →ᵃ[ℝ] R3) (κ : ℝ),
          0 < κ ∧
          π₂ b_H = (0, 0) ∧
          ι₂ (0, 0) = b_H ∧
          (∀ u : ℝ × ℝ, inner ℝ g (ι₂ u) = d ∧ π₂ (ι₂ u) = u) ∧
          (∀ y : R3, inner ℝ g y = d → ι₂ (π₂ y) = y) ∧
          (∀ y₁ y₂ : R3, inner ℝ g y₁ = d → inner ℝ g y₂ = d →
            crossR3 (y₁ - b_H) (y₂ - b_H) ≠ 0 → det2D (π₂ y₁) (π₂ y₂) ≠ 0) ∧
          (∀ (u v : ℝ × ℝ) (w_pos : R3),
            σ_ori * det3Vec (ι₂ u - b_H) (w_pos - b_H) (ι₂ v - b_H) =
              κ * (inner ℝ g w_pos - d) * det2D u v) ∧
          (∀ u v : ℝ × ℝ, det2D u v ≠ 0 →
            ¬ Collinear ℝ ({b_H, ι₂ u, ι₂ v} : Set R3))) := by
    classical
    have r3_ext : ∀ {u v : R3}, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
      intro u v h0 h1 h2
      ext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    have hmk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
    have hmk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
    have hmk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
    have hInner : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
      intro u v
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [mul_comm]
    have hInnerSelfPos : ∀ u : R3, u ≠ 0 → 0 < inner ℝ u u := by
      intro u hu
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hu)
    have hCrossSelfLeft : ∀ a b : R3, inner ℝ a (crossR3 a b) = 0 := by
      intro a b
      rw [hInner]
      dsimp [crossR3]
      rw [hmk0, hmk1, hmk2]
      ring
    have hCrossSelfRight : ∀ a b : R3, inner ℝ b (crossR3 a b) = 0 := by
      intro a b
      rw [hInner]
      dsimp [crossR3]
      rw [hmk0, hmk1, hmk2]
      ring
    have hDetCross : ∀ a b c : R3,
        det3Vec a b c = inner ℝ c (crossR3 a b) ∧
        det3Vec a b c = inner ℝ a (crossR3 b c) ∧
        det3Vec a b c = inner ℝ b (crossR3 c a) := by
      intro a b c
      rw [hInner, hInner, hInner]
      dsimp [det3Vec, crossR3]
      simp only [hmk0, hmk1, hmk2]
      exact ⟨by ring, by ring, by ring⟩
    have hDetCrossMid : ∀ a b g : R3, det3Vec a b g = -inner ℝ b (crossR3 a g) := by
      intro a b g
      rw [hInner]
      dsimp [det3Vec, crossR3]
      rw [hmk0, hmk1, hmk2]
      ring
    have hCrossCrossRight : ∀ a b c : R3,
        crossR3 (crossR3 a b) c = (inner ℝ a c) • b - (inner ℝ b c) • a := by
      intro a b c
      refine r3_ext ?_ ?_ ?_ <;> {
        rw [hInner, hInner]
        dsimp [crossR3]
        simp only [hmk0, hmk1, hmk2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      }
    have hCrossSelfCross : ∀ a b : R3,
        crossR3 a (crossR3 a b) = (inner ℝ a b) • a - (inner ℝ a a) • b := by
      intro a b
      refine r3_ext ?_ ?_ ?_ <;> {
        rw [hInner, hInner]
        dsimp [crossR3]
        simp only [hmk0, hmk1, hmk2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      }
    have hCramerVec : ∀ a b c v : R3,
        (det3Vec a b c) • v =
          (inner ℝ a v) • crossR3 b c +
          (inner ℝ b v) • crossR3 c a +
          (inner ℝ c v) • crossR3 a b := by
      intro a b c v
      refine r3_ext ?_ ?_ ?_ <;> {
        rw [hInner, hInner, hInner]
        dsimp [det3Vec, crossR3]
        simp only [hmk0, hmk1, hmk2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      }
    have hSolveEval : ∀ (p₁ p₂ p₃ : R3 × ℝ), det3Vec p₁.1 p₂.1 p₃.1 ≠ 0 →
        inner ℝ p₁.1 (pullbackSolve3 p₁ p₂ p₃) = p₁.2 ∧
        inner ℝ p₂.1 (pullbackSolve3 p₁ p₂ p₃) = p₂.2 ∧
        inner ℝ p₃.1 (pullbackSolve3 p₁ p₂ p₃) = p₃.2 := by
      intro p₁ p₂ p₃ hD
      dsimp [pullbackSolve3]
      simp only [inner_add_right, inner_smul_right,
        hCrossSelfLeft, hCrossSelfRight, mul_zero, add_zero, zero_add,
        ← (hDetCross p₁.1 p₂.1 p₃.1).2.1, ← (hDetCross p₁.1 p₂.1 p₃.1).2.2,
        ← (hDetCross p₁.1 p₂.1 p₃.1).1, div_mul_cancel₀ _ hD]
      exact ⟨trivial, trivial, trivial⟩
    have hSolveUnique : ∀ (p₁ p₂ p₃ : R3 × ℝ) (v : R3),
        det3Vec p₁.1 p₂.1 p₃.1 ≠ 0 →
        inner ℝ p₁.1 v = p₁.2 → inner ℝ p₂.1 v = p₂.2 → inner ℝ p₃.1 v = p₃.2 →
        v = pullbackSolve3 p₁ p₂ p₃ := by
      intro p₁ p₂ p₃ v hD h1 h2 h3
      let D := det3Vec p₁.1 p₂.1 p₃.1
      have hvD : D • v =
          p₁.2 • crossR3 p₂.1 p₃.1 + p₂.2 • crossR3 p₃.1 p₁.1 + p₃.2 • crossR3 p₁.1 p₂.1 := by
        have hc := hCramerVec p₁.1 p₂.1 p₃.1 v
        rw [h1, h2, h3] at hc
        exact hc
      calc v = D⁻¹ • (D • v) := by rw [inv_smul_smul₀ hD]
        _ = pullbackSolve3 p₁ p₂ p₃ := by
            rw [hvD]
            dsimp [pullbackSolve3, D]
            simp only [smul_add, smul_smul, div_eq_inv_mul]
    let perpVec : R3 → R3 := fun a =>
      if crossR3 a (BraidClosure.mkR3 1 0 0) ≠ 0 then
        crossR3 a (BraidClosure.mkR3 1 0 0)
      else
        crossR3 a (BraidClosure.mkR3 0 1 0)
    have hPerpProps : ∀ a : R3, a ≠ 0 → perpVec a ≠ 0 ∧ inner ℝ a (perpVec a) = 0 := by
      intro a ha
      by_cases hc : crossR3 a (BraidClosure.mkR3 1 0 0) ≠ 0
      · have hp : perpVec a = crossR3 a (BraidClosure.mkR3 1 0 0) := if_pos hc
        rw [hp]
        exact ⟨hc, hCrossSelfLeft a _⟩
      · have hp : perpVec a = crossR3 a (BraidClosure.mkR3 0 1 0) := if_neg hc
        rw [hp]
        have hc_eq : crossR3 a (BraidClosure.mkR3 1 0 0) = 0 := not_not.mp hc
        refine ⟨?_, hCrossSelfLeft a _⟩
        intro hc2
        apply ha
        have h1 : (crossR3 a (BraidClosure.mkR3 1 0 0)) 1 = 0 := by rw [hc_eq]; rfl
        have h2 : (crossR3 a (BraidClosure.mkR3 1 0 0)) 2 = 0 := by rw [hc_eq]; rfl
        have h3 : (crossR3 a (BraidClosure.mkR3 0 1 0)) 2 = 0 := by rw [hc2]; rfl
        dsimp [crossR3] at h1 h2 h3
        simp only [hmk0, hmk1, hmk2] at h1 h2 h3
        refine r3_ext ?_ ?_ ?_ <;> { simp only [PiLp.zero_apply]; linarith }

    constructor
    · 
      intro R_box H g d hR hBox hIntNe hNonzero hSliceNe hNoVert
      let K : Set R3 := polyCellSet H
      let P_H : Set R3 := {y : R3 | y ∈ K ∧ inner ℝ g y = d}

      have hIntChar : interior K = {x : R3 | ∀ p ∈ H, inner ℝ p.1 x < p.2} := by
        refine Set.Subset.antisymm ?_ ?_
        · intro x hx p hp
          obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
          have hp_nz : p.1 ≠ 0 := hNonzero p hp
          have hnorm_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp_nz
          let δ : ℝ := ε / (2 * ‖p.1‖)
          have hδ_pos : 0 < δ := div_pos hε (by linarith)
          have hMemBall : x + δ • p.1 ∈ Metric.ball x ε := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (le_of_lt hδ_pos)]
            have hEq : δ * ‖p.1‖ = ε / 2 := by
              dsimp [δ]
              field_simp [ne_of_gt hnorm_pos]
            linarith
          have hInK : x + δ • p.1 ∈ K := hBall hMemBall
          have hle : inner ℝ p.1 (x + δ • p.1) ≤ p.2 := hInK p hp
          rw [inner_add_right, inner_smul_right] at hle
          have hpos_sq : 0 < δ * inner ℝ p.1 p.1 := mul_pos hδ_pos (hInnerSelfPos p.1 hp_nz)
          linarith
        · have hOpenU : ∀ L : PolyCell3, IsOpen {x : R3 | ∀ p ∈ L, inner ℝ p.1 x < p.2} := by
            intro L
            induction L with
            | nil =>
              have hEq : {x : R3 | ∀ p ∈ ([] : PolyCell3), inner ℝ p.1 x < p.2} = Set.univ := by
                ext x; simp
              rw [hEq]; exact isOpen_univ
            | cons q qs ih =>
              have hEq : {x : R3 | ∀ p ∈ q :: qs, inner ℝ p.1 x < p.2} =
                  {x : R3 | inner ℝ q.1 x < q.2} ∩ {x : R3 | ∀ p ∈ qs, inner ℝ p.1 x < p.2} := by
                ext x; simp [List.mem_cons, forall_eq_or_imp]
              rw [hEq]
              exact (isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter ih
          exact interior_maximal (fun x hx p hp => le_of_lt (hx p hp)) (hOpenU H)

      have hRayExit : ∀ x ∈ K, ∀ u : R3, u ≠ 0 →
          ∃ t : ℝ, 0 ≤ t ∧ x + t • u ∈ K ∧
            ∃ p ∈ H, 0 < inner ℝ p.1 u ∧ inner ℝ p.1 (x + t • u) = p.2 := by
        intro x hx u hu
        have hExPos : ∃ p ∈ H, 0 < inner ℝ p.1 u := by
          by_contra hAllLe
          push_neg at hAllLe
          have hCoord : ∃ i : Fin 3, u i ≠ 0 := by
            by_contra hAllZ
            push_neg at hAllZ
            exact hu (r3_ext (hAllZ 0) (hAllZ 1) (hAllZ 2))
          obtain ⟨i, hi⟩ := hCoord
          have hui_pos : 0 < |u i| := abs_pos.mpr hi
          let t : ℝ := (2 * R_box + |x i| + 1) / |u i|
          have ht_pos : 0 < t := div_pos (by positivity) hui_pos
          have hxt_K : x + t • u ∈ K := by
            intro p hp
            rw [inner_add_right, inner_smul_right]
            have h1 : inner ℝ p.1 x ≤ p.2 := hx p hp
            have h2 : t * inner ℝ p.1 u ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) (hAllLe p hp)
            linarith
          have hCube : |(x + t • u) i| ≤ R_box := hBox hxt_K i
          have htri : |t * u i| ≤ |(x + t • u) i| + |x i| := by
            have hEq : t * u i = (x + t • u) i - x i := by
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            rw [hEq]
            exact abs_sub _ _
          rw [abs_mul, abs_of_pos ht_pos] at htri
          have ht_mul : t * |u i| = 2 * R_box + |x i| + 1 :=
            div_mul_cancel₀ _ (ne_of_gt hui_pos)
          linarith
        let H_pos : Finset (R3 × ℝ) :=
          (H.filter (fun p => @decide (0 < inner ℝ p.1 u) (Classical.propDecidable _))).toFinset
        have hHpos_ne : H_pos.Nonempty := by
          obtain ⟨p₀, hp₀H, hp₀Pos⟩ := hExPos
          refine ⟨p₀, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hp₀H, ?_⟩)⟩
          simpa using hp₀Pos
        let τ : R3 × ℝ → ℝ := fun p => (p.2 - inner ℝ p.1 x) / inner ℝ p.1 u
        obtain ⟨p_min, hp_min_mem, hp_min_le⟩ := Finset.exists_min_image H_pos τ hHpos_ne
        have hp_filt := List.mem_filter.mp (List.mem_toFinset.mp hp_min_mem)
        have hp_H : p_min ∈ H := hp_filt.1
        have hp_pos : 0 < inner ℝ p_min.1 u := by simpa using hp_filt.2
        let t : ℝ := τ p_min
        have ht_nonneg : 0 ≤ t :=
          div_nonneg (sub_nonneg.mpr (hx p_min hp_H)) (le_of_lt hp_pos)
        refine ⟨t, ht_nonneg, ?_, p_min, hp_H, hp_pos, ?_⟩
        · intro p hp
          rw [inner_add_right, inner_smul_right]
          by_cases hpu : 0 < inner ℝ p.1 u
          · have hp_in : p ∈ H_pos := by
              refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hp, ?_⟩)
              simpa using hpu
            have htle : t ≤ (p.2 - inner ℝ p.1 x) / inner ℝ p.1 u := hp_min_le p hp_in
            have hmul : t * inner ℝ p.1 u ≤ p.2 - inner ℝ p.1 x :=
              (le_div_iff₀ hpu).mp htle
            linarith
          · push_neg at hpu
            have hmul : t * inner ℝ p.1 u ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos ht_nonneg hpu
            linarith [hx p hp]
        · rw [inner_add_right, inner_smul_right]
          dsimp [t, τ]
          linarith [div_mul_cancel₀ (p_min.2 - inner ℝ p_min.1 x) (ne_of_gt hp_pos)]

      have hMarch1D : ∀ x ∈ K, ∀ u : R3, u ≠ 0 →
          ∃ x_lo x_hi : R3, ∃ p_lo ∈ H, ∃ p_hi ∈ H,
            x_lo ∈ K ∧ x_hi ∈ K ∧
            x ∈ segment ℝ x_lo x_hi ∧
            inner ℝ p_lo.1 u < 0 ∧ inner ℝ p_lo.1 x_lo = p_lo.2 ∧
            0 < inner ℝ p_hi.1 u ∧ inner ℝ p_hi.1 x_hi = p_hi.2 ∧
            (∀ w : R3, inner ℝ w u = 0 → inner ℝ w x_lo = inner ℝ w x ∧ inner ℝ w x_hi = inner ℝ w x) := by
        intro x hx u hu
        obtain ⟨t_hi, ht_hi, hx_hi, p_hi, hp_hi_H, hp_hi_pos, hp_hi_eq⟩ := hRayExit x hx u hu
        obtain ⟨s_lo, hs_lo, hx_lo, p_lo, hp_lo_H, hp_lo_pos, hp_lo_eq⟩ :=
          hRayExit x hx (-u) (neg_ne_zero.mpr hu)
        rw [inner_neg_right] at hp_lo_pos
        refine ⟨x + s_lo • (-u), x + t_hi • u, p_lo, hp_lo_H, p_hi, hp_hi_H,
          hx_lo, hx_hi, ?_, by linarith, hp_lo_eq, hp_hi_pos, hp_hi_eq, ?_⟩
        · rcases eq_or_lt_of_le (add_nonneg ht_hi hs_lo) with hsum0 | hsum_pos
          · have ht0 : t_hi = 0 := by linarith
            subst ht0
            simp only [zero_smul, add_zero]
            exact right_mem_segment ℝ _ _
          · refine ⟨t_hi / (t_hi + s_lo), s_lo / (t_hi + s_lo),
              div_nonneg ht_hi (le_of_lt hsum_pos), div_nonneg hs_lo (le_of_lt hsum_pos),
              by field_simp [ne_of_gt hsum_pos], ?_⟩
            have h2 : (t_hi / (t_hi + s_lo)) • (x + s_lo • -u) +
                (s_lo / (t_hi + s_lo)) • (x + t_hi • u) =
                (t_hi / (t_hi + s_lo) + s_lo / (t_hi + s_lo)) • x +
                ((s_lo / (t_hi + s_lo)) * t_hi - (t_hi / (t_hi + s_lo)) * s_lo) • u := by
              module
            rw [h2]
            have hsum1 : t_hi / (t_hi + s_lo) + s_lo / (t_hi + s_lo) = 1 := by
              field_simp [ne_of_gt hsum_pos]
            have hdiff0 : (s_lo / (t_hi + s_lo)) * t_hi - (t_hi / (t_hi + s_lo)) * s_lo = 0 := by
              ring
            rw [hsum1, hdiff0, one_smul, zero_smul, add_zero]
        · intro w hwu
          constructor
          · rw [inner_add_right, inner_smul_right, inner_neg_right, hwu]; ring
          · rw [inner_add_right, inner_smul_right, hwu]; ring

      have hStepLe : ∀ x ∈ K, ∀ u : R3, u ≠ 0 → ∀ c : R3,
          ∃ x' ∈ K, ∃ p ∈ H,
            inner ℝ p.1 u ≠ 0 ∧ inner ℝ p.1 x' = p.2 ∧
            inner ℝ c x' ≤ inner ℝ c x ∧
            (∀ w : R3, inner ℝ w u = 0 → inner ℝ w x' = inner ℝ w x) := by
        intro x hx u hu c
        obtain ⟨x_lo, x_hi, p_lo, hp_lo_H, p_hi, hp_hi_H, hx_lo, hx_hi, hseg,
          hp_lo_neg, hp_lo_eq, hp_hi_pos, hp_hi_eq, hOrth⟩ := hMarch1D x hx u hu
        rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
        have hcx : inner ℝ c x = a * inner ℝ c x_lo + b * inner ℝ c x_hi := by
          rw [← hcomb, inner_add_right, inner_smul_right, inner_smul_right]
        by_cases hlo : inner ℝ c x_lo ≤ inner ℝ c x
        · exact ⟨x_lo, hx_lo, p_lo, hp_lo_H, ne_of_lt hp_lo_neg, hp_lo_eq, hlo,
            fun w hw => (hOrth w hw).1⟩
        · push_neg at hlo
          have hhi : inner ℝ c x_hi ≤ inner ℝ c x := by
            by_contra hnhi
            push_neg at hnhi
            have : a * inner ℝ c x + b * inner ℝ c x < a * inner ℝ c x_lo + b * inner ℝ c x_hi := by
              rcases eq_or_lt_of_le ha with rfl | ha_pos
              · simp only [zero_mul, zero_add] at hab ⊢
                subst hab; linarith
              · have h1 : a * inner ℝ c x < a * inner ℝ c x_lo := mul_lt_mul_of_pos_left hlo ha_pos
                have h2 : b * inner ℝ c x ≤ b * inner ℝ c x_hi := mul_le_mul_of_nonneg_left (le_of_lt hnhi) hb
                linarith
            have heq : a * inner ℝ c x + b * inner ℝ c x = inner ℝ c x := by
              calc a * inner ℝ c x + b * inner ℝ c x = (a + b) * inner ℝ c x := by ring
                _ = inner ℝ c x := by rw [hab, one_mul]
            linarith
          exact ⟨x_hi, hx_hi, p_hi, hp_hi_H, ne_of_gt hp_hi_pos, hp_hi_eq, hhi,
            fun w hw => (hOrth w hw).2⟩

      obtain ⟨y₀, hy₀_K, hy₀_g⟩ := hSliceNe
      have hThreeStep : ∀ c : R3,
          ∃ v ∈ K, ∃ p₁ ∈ H, ∃ p₂ ∈ H, ∃ p₃ ∈ H,
            det3Vec p₁.1 p₂.1 p₃.1 ≠ 0 ∧
            v = pullbackSolve3 p₁ p₂ p₃ ∧
            inner ℝ c v ≤ inner ℝ c y₀ := by
        intro c
        let e₀ : R3 := BraidClosure.mkR3 1 0 0
        have he₀_nz : e₀ ≠ 0 := by
          intro h0
          have : e₀ 0 = 0 := by rw [h0]; rfl
          dsimp [e₀] at this; rw [hmk0] at this; norm_num at this
        obtain ⟨z₁, hz₁_K, p₁, hp₁_H, _, hp₁_z₁, hc₁, _⟩ := hStepLe y₀ hy₀_K e₀ he₀_nz c
        obtain ⟨hu₂_nz, hp₁_u₂⟩ := hPerpProps p₁.1 (hNonzero p₁ hp₁_H)
        obtain ⟨z₂, hz₂_K, p₂, hp₂_H, hp₂_u₂, hp₂_z₂, hc₂, hOrth₂⟩ :=
          hStepLe z₁ hz₁_K (perpVec p₁.1) hu₂_nz c
        have hp₁_z₂ : inner ℝ p₁.1 z₂ = p₁.2 := (hOrth₂ p₁.1 hp₁_u₂).trans hp₁_z₁
        let u₃ : R3 := crossR3 p₁.1 p₂.1
        have hu₃_nz : u₃ ≠ 0 := by
          intro h0
          have hcc := hCrossCrossRight p₁.1 p₂.1 (perpVec p₁.1)
          rw [show crossR3 p₁.1 p₂.1 = 0 from h0, hp₁_u₂, zero_smul, zero_sub] at hcc
          have h0_lhs : crossR3 0 (perpVec p₁.1) = 0 :=
            r3_ext (by dsimp [crossR3]; rw [hmk0]; simp)
                   (by dsimp [crossR3]; rw [hmk1]; simp)
                   (by dsimp [crossR3]; rw [hmk2]; simp)
          rw [h0_lhs] at hcc
          have hsmul0 : (inner ℝ p₂.1 (perpVec p₁.1)) • p₁.1 = 0 := neg_eq_zero.mp hcc.symm
          rcases smul_eq_zero.mp hsmul0 with h_in0 | hp₁0
          · exact hp₂_u₂ h_in0
          · exact hNonzero p₁ hp₁_H hp₁0
        obtain ⟨v, hv_K, p₃, hp₃_H, hp₃_u₃, hp₃_v, hc₃, hOrth₃⟩ := hStepLe z₂ hz₂_K u₃ hu₃_nz c
        have hp₁_v : inner ℝ p₁.1 v = p₁.2 :=
          (hOrth₃ p₁.1 (hCrossSelfLeft p₁.1 p₂.1)).trans hp₁_z₂
        have hp₂_v : inner ℝ p₂.1 v = p₂.2 :=
          (hOrth₃ p₂.1 (hCrossSelfRight p₁.1 p₂.1)).trans hp₂_z₂
        have hDet_nz : det3Vec p₁.1 p₂.1 p₃.1 ≠ 0 := by
          rw [(hDetCross p₁.1 p₂.1 p₃.1).1]
          exact hp₃_u₃
        exact ⟨v, hv_K, p₁, hp₁_H, p₂, hp₂_H, p₃, hp₃_H, hDet_nz,
          hSolveUnique p₁ p₂ p₃ v hDet_nz hp₁_v hp₂_v hp₃_v, le_trans hc₃ (le_trans hc₂ hc₁)⟩

      obtain ⟨v_lo, hv_lo_K, p1_lo, hp1_lo, p2_lo, hp2_lo, p3_lo, hp3_lo, hDet_lo, hv_lo_eq, hle_lo⟩ :=
        hThreeStep g
      have hv_lo_lt : inner ℝ g v_lo < d := by
        have hne : inner ℝ g v_lo ≠ d := by
          rw [hv_lo_eq]
          exact hNoVert p1_lo hp1_lo p2_lo hp2_lo p3_lo hp3_lo hDet_lo (hv_lo_eq ▸ hv_lo_K)
        exact lt_of_le_of_ne (hle_lo.trans_eq hy₀_g) hne

      obtain ⟨v_hi, hv_hi_K, p1_hi, hp1_hi, p2_hi, hp2_hi, p3_hi, hp3_hi, hDet_hi, hv_hi_eq, hle_hi⟩ :=
        hThreeStep (-g)
      rw [inner_neg_left, inner_neg_left, neg_le_neg_iff] at hle_hi
      have hv_hi_gt : d < inner ℝ g v_hi := by
        have hne : inner ℝ g v_hi ≠ d := by
          rw [hv_hi_eq]
          exact hNoVert p1_hi hp1_hi p2_hi hp2_hi p3_hi hp3_hi hDet_hi (hv_hi_eq ▸ hv_hi_K)
        exact lt_of_le_of_ne (hy₀_g.symm.trans_le hle_hi) hne.symm

      have hg_nz : g ≠ 0 := by
        intro hg0
        rw [hg0, inner_zero_left] at hv_lo_lt hv_hi_gt
        linarith

      obtain ⟨y_int, hy_int_mem⟩ := hIntNe
      have hy_int_lt : ∀ p ∈ H, inner ℝ p.1 y_int < p.2 := by
        rwa [hIntChar] at hy_int_mem
      have hEx_x₀ : ∃ x₀ : R3, (∀ p ∈ H, inner ℝ p.1 x₀ < p.2) ∧ inner ℝ g x₀ = d := by
        rcases lt_trichotomy (inner ℝ g y_int) d with hlt | heq | hgt
        · let θ : ℝ := (inner ℝ g v_hi - d) / (inner ℝ g v_hi - inner ℝ g y_int)
          have hden : 0 < inner ℝ g v_hi - inner ℝ g y_int := by linarith
          have hθ0 : 0 < θ := div_pos (by linarith) hden
          have hθ1 : θ < 1 := (div_lt_one hden).mpr (by linarith)
          refine ⟨(1 - θ) • v_hi + θ • y_int, ?_, ?_⟩
          · intro p hp
            rw [inner_add_right, inner_smul_right, inner_smul_right]
            have h1 : (1 - θ) * inner ℝ p.1 v_hi ≤ (1 - θ) * p.2 :=
              mul_le_mul_of_nonneg_left (hv_hi_K p hp) (by linarith)
            have h2 : θ * inner ℝ p.1 y_int < θ * p.2 :=
              mul_lt_mul_of_pos_left (hy_int_lt p hp) hθ0
            linarith
          · rw [inner_add_right, inner_smul_right, inner_smul_right]
            dsimp [θ]
            field_simp [ne_of_gt hden]
            ring
        · exact ⟨y_int, hy_int_lt, heq⟩
        · let θ : ℝ := (d - inner ℝ g v_lo) / (inner ℝ g y_int - inner ℝ g v_lo)
          have hden : 0 < inner ℝ g y_int - inner ℝ g v_lo := by linarith
          have hθ0 : 0 < θ := div_pos (by linarith) hden
          have hθ1 : θ < 1 := (div_lt_one hden).mpr (by linarith)
          refine ⟨(1 - θ) • v_lo + θ • y_int, ?_, ?_⟩
          · intro p hp
            rw [inner_add_right, inner_smul_right, inner_smul_right]
            have h1 : (1 - θ) * inner ℝ p.1 v_lo ≤ (1 - θ) * p.2 :=
              mul_le_mul_of_nonneg_left (hv_lo_K p hp) (by linarith)
            have h2 : θ * inner ℝ p.1 y_int < θ * p.2 :=
              mul_lt_mul_of_pos_left (hy_int_lt p hp) hθ0
            linarith
          · rw [inner_add_right, inner_smul_right, inner_smul_right]
            dsimp [θ]
            field_simp [ne_of_gt hden]
            ring
      obtain ⟨x₀, hx₀_lt, hx₀_g⟩ := hEx_x₀
      have hx₀_PH : x₀ ∈ P_H := ⟨fun p hp => le_of_lt (hx₀_lt p hp), hx₀_g⟩

      have hCrossAct : ∀ y ∈ P_H, ∀ p ∈ H, inner ℝ p.1 y = p.2 → crossR3 p.1 g ≠ 0 := by
        intro y hy p hp hpy hCross0
        have hcc := hCrossSelfCross p.1 g
        rw [hCross0] at hcc
        have hCrossZeroR : crossR3 p.1 0 = 0 :=
          r3_ext (by dsimp [crossR3]; rw [hmk0]; simp)
                 (by dsimp [crossR3]; rw [hmk1]; simp)
                 (by dsimp [crossR3]; rw [hmk2]; simp)
        rw [hCrossZeroR] at hcc
        have hEqVec : (inner ℝ p.1 g) • p.1 = (inner ℝ p.1 p.1) • g :=
          sub_eq_zero.mp hcc.symm
        have hDot := congrArg (fun w => inner ℝ w (y - x₀)) hEqVec
        simp only [inner_smul_left, RCLike.conj_to_real, inner_sub_right,
          hpy, hy.2, hx₀_g, sub_self, mul_zero] at hDot
        have hp_gap : 0 < p.2 - inner ℝ p.1 x₀ := sub_pos.mpr (hx₀_lt p hp)
        have hpg0 : inner ℝ p.1 g = 0 := by nlinarith
        rw [hpg0, zero_smul] at hEqVec
        rcases smul_eq_zero.mp hEqVec.symm with hpp0 | hg0
        · linarith [hInnerSelfPos p.1 (hNonzero p hp)]
        · exact hg_nz hg0

      let Q_raw : List R3 :=
        (H.flatMap fun p₁ =>
          H.filterMap fun p₂ =>
            if @decide (det3Vec p₁.1 p₂.1 g ≠ 0 ∧ pullbackSolve3 p₁ p₂ (g, d) ∈ P_H)
                (Classical.propDecidable _) then
              some (pullbackSolve3 p₁ p₂ (g, d))
            else none).dedup
      have hNodup_raw : Q_raw.Nodup := List.nodup_dedup _
      have hMem_Qraw_iff : ∀ q : R3, q ∈ Q_raw ↔
          ∃ p₁ ∈ H, ∃ p₂ ∈ H, det3Vec p₁.1 p₂.1 g ≠ 0 ∧
            pullbackSolve3 p₁ p₂ (g, d) ∈ P_H ∧ q = pullbackSolve3 p₁ p₂ (g, d) := by
        intro q
        dsimp [Q_raw]
        rw [List.mem_dedup, List.mem_flatMap]
        constructor
        · rintro ⟨p₁, hp₁, hfm⟩
          rw [List.mem_filterMap] at hfm
          rcases hfm with ⟨p₂, hp₂, hif⟩
          split_ifs at hif with hc
          simp only [Option.some.injEq] at hif
          have hc' : det3Vec p₁.1 p₂.1 g ≠ 0 ∧ pullbackSolve3 p₁ p₂ (g, d) ∈ P_H := by
            simpa using hc
          exact ⟨p₁, hp₁, p₂, hp₂, hc'.1, hc'.2, hif.symm⟩
        · rintro ⟨p₁, hp₁, p₂, hp₂, hDet, hInPH, rfl⟩
          refine ⟨p₁, hp₁, List.mem_filterMap.mpr ⟨p₂, hp₂, ?_⟩⟩
          have hc : @decide (det3Vec p₁.1 p₂.1 g ≠ 0 ∧ pullbackSolve3 p₁ p₂ (g, d) ∈ P_H)
              (Classical.propDecidable _) = true := by
            simpa using ⟨hDet, hInPH⟩
          rw [hc]; rfl

      have hQ_props : ∀ q ∈ Q_raw, q ∈ P_H ∧
          (∀ x₁ ∈ P_H, ∀ x₂ ∈ P_H, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
            q = (1 - t) • x₁ + t • x₂ → x₁ = x₂) ∧
          (∃ p₁ ∈ H, ∃ p₂ ∈ H, det3Vec p₁.1 p₂.1 g ≠ 0 ∧
            inner ℝ p₁.1 q = p₁.2 ∧ inner ℝ p₂.1 q = p₂.2) := by
        intro q hq
        obtain ⟨p₁, hp₁, p₂, hp₂, hDet, hInPH, rfl⟩ := (hMem_Qraw_iff q).mp hq
        obtain ⟨he1, he2, _⟩ := hSolveEval p₁ p₂ (g, d) hDet
        refine ⟨hInPH, ?_, p₁, hp₁, p₂, hp₂, hDet, he1, he2⟩
        intro x₁ hx₁ x₂ hx₂ t ⟨ht0, ht1⟩ hcomb
        have hle1_1 : inner ℝ p₁.1 x₁ ≤ p₁.2 := hx₁.1 p₁ hp₁
        have hle1_2 : inner ℝ p₁.1 x₂ ≤ p₁.2 := hx₂.1 p₁ hp₁
        have hle2_1 : inner ℝ p₂.1 x₁ ≤ p₂.2 := hx₁.1 p₂ hp₂
        have hle2_2 : inner ℝ p₂.1 x₂ ≤ p₂.2 := hx₂.1 p₂ hp₂
        have hsum1 : (1 - t) * inner ℝ p₁.1 x₁ + t * inner ℝ p₁.1 x₂ = p₁.2 := by
          calc (1 - t) * inner ℝ p₁.1 x₁ + t * inner ℝ p₁.1 x₂
              = inner ℝ p₁.1 ((1 - t) • x₁ + t • x₂) := by
                rw [inner_add_right, inner_smul_right, inner_smul_right]
            _ = p₁.2 := by rw [← hcomb, he1]
        have hsum2 : (1 - t) * inner ℝ p₂.1 x₁ + t * inner ℝ p₂.1 x₂ = p₂.2 := by
          calc (1 - t) * inner ℝ p₂.1 x₁ + t * inner ℝ p₂.1 x₂
              = inner ℝ p₂.1 ((1 - t) • x₁ + t • x₂) := by
                rw [inner_add_right, inner_smul_right, inner_smul_right]
            _ = p₂.2 := by rw [← hcomb, he2]
        have hx₁_p₁ : inner ℝ p₁.1 x₁ = p₁.2 := by nlinarith
        have hx₂_p₁ : inner ℝ p₁.1 x₂ = p₁.2 := by nlinarith
        have hx₁_p₂ : inner ℝ p₂.1 x₁ = p₂.2 := by nlinarith
        have hx₂_p₂ : inner ℝ p₂.1 x₂ = p₂.2 := by nlinarith
        have hx₁_eq := hSolveUnique p₁ p₂ (g, d) x₁ hDet hx₁_p₁ hx₁_p₂ hx₁.2
        have hx₂_eq := hSolveUnique p₁ p₂ (g, d) x₂ hDet hx₂_p₁ hx₂_p₂ hx₂.2
        exact hx₁_eq.trans hx₂_eq.symm

      have hConv_PH : Convex ℝ P_H := by
        intro x hx y hy a b ha hb hab
        refine ⟨fun p hp => ?_, ?_⟩
        · rw [inner_add_right, inner_smul_right, inner_smul_right]
          calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
              ≤ a * p.2 + b * p.2 :=
                add_le_add (mul_le_mul_of_nonneg_left (hx.1 p hp) ha)
                  (mul_le_mul_of_nonneg_left (hy.1 p hp) hb)
            _ = (a + b) * p.2 := by ring
            _ = p.2 := by rw [hab, one_mul]
        · rw [inner_add_right, inner_smul_right, inner_smul_right, hx.2, hy.2]
          calc a * d + b * d = (a + b) * d := by ring
            _ = d := by rw [hab, one_mul]

      have hActiveToHull : ∀ z ∈ P_H, ∀ p₁ ∈ H, inner ℝ p₁.1 z = p₁.2 →
          z ∈ convexHull ℝ {q : R3 | q ∈ Q_raw} := by
        intro z hz p₁ hp₁ hp₁z
        have hu₂_nz : crossR3 p₁.1 g ≠ 0 := hCrossAct z hz p₁ hp₁ hp₁z
        obtain ⟨q_lo, q_hi, p₂_lo, hp₂_lo_H, p₂_hi, hp₂_hi_H, hq_lo_K, hq_hi_K, hseg,
          hp₂_lo_neg, hp₂_lo_eq, hp₂_hi_pos, hp₂_hi_eq, hOrth⟩ :=
          hMarch1D z hz.1 (crossR3 p₁.1 g) hu₂_nz
        have hg_orth : inner ℝ g (crossR3 p₁.1 g) = 0 := hCrossSelfRight p₁.1 g
        have hp₁_orth : inner ℝ p₁.1 (crossR3 p₁.1 g) = 0 := hCrossSelfLeft p₁.1 g
        have hq_lo_PH : q_lo ∈ P_H := ⟨hq_lo_K, (hOrth g hg_orth).1.trans hz.2⟩
        have hq_hi_PH : q_hi ∈ P_H := ⟨hq_hi_K, (hOrth g hg_orth).2.trans hz.2⟩
        have hDet_qlo : det3Vec p₁.1 p₂_lo.1 g ≠ 0 := by
          rw [hDetCrossMid]; linarith
        have hDet_qhi : det3Vec p₁.1 p₂_hi.1 g ≠ 0 := by
          rw [hDetCrossMid]; linarith
        have hq_lo_solve : q_lo = pullbackSolve3 p₁ p₂_lo (g, d) :=
          hSolveUnique p₁ p₂_lo (g, d) q_lo hDet_qlo
            ((hOrth p₁.1 hp₁_orth).1.trans hp₁z) hp₂_lo_eq hq_lo_PH.2
        have hq_hi_solve : q_hi = pullbackSolve3 p₁ p₂_hi (g, d) :=
          hSolveUnique p₁ p₂_hi (g, d) q_hi hDet_qhi
            ((hOrth p₁.1 hp₁_orth).2.trans hp₁z) hp₂_hi_eq hq_hi_PH.2
        have hq_lo_mem : q_lo ∈ Q_raw :=
          (hMem_Qraw_iff q_lo).mpr ⟨p₁, hp₁, p₂_lo, hp₂_lo_H, hDet_qlo, hq_lo_solve ▸ hq_lo_PH, hq_lo_solve⟩
        have hq_hi_mem : q_hi ∈ Q_raw :=
          (hMem_Qraw_iff q_hi).mpr ⟨p₁, hp₁, p₂_hi, hp₂_hi_H, hDet_qhi, hq_hi_solve ▸ hq_hi_PH, hq_hi_solve⟩
        exact (convex_convexHull ℝ {q : R3 | q ∈ Q_raw}).segment_subset
          (subset_convexHull ℝ _ hq_lo_mem) (subset_convexHull ℝ _ hq_hi_mem) hseg

      have hPH_hull : P_H = convexHull ℝ {q : R3 | q ∈ Q_raw} := by
        refine Set.Subset.antisymm ?_ (convexHull_min (fun q hq => (hQ_props q hq).1) hConv_PH)
        intro y hy
        obtain ⟨hu₁_nz, hg_u₁⟩ := hPerpProps g hg_nz
        obtain ⟨z_lo, z_hi, p_lo, hp_lo_H, p_hi, hp_hi_H, hz_lo_K, hz_hi_K, hseg,
          _, hp_lo_eq, _, hp_hi_eq, hOrth⟩ := hMarch1D y hy.1 (perpVec g) hu₁_nz
        have hz_lo_PH : z_lo ∈ P_H := ⟨hz_lo_K, (hOrth g hg_u₁).1.trans hy.2⟩
        have hz_hi_PH : z_hi ∈ P_H := ⟨hz_hi_K, (hOrth g hg_u₁).2.trans hy.2⟩
        exact (convex_convexHull ℝ {q : R3 | q ∈ Q_raw}).segment_subset
          (hActiveToHull z_lo hz_lo_PH p_lo hp_lo_H hp_lo_eq)
          (hActiveToHull z_hi hz_hi_PH p_hi hp_hi_H hp_hi_eq) hseg

      have hQraw_ne : Q_raw ≠ [] := by
        intro hEmpty
        have hx₀_hull : x₀ ∈ convexHull ℝ {q : R3 | q ∈ Q_raw} := hPH_hull ▸ hx₀_PH
        simp [hEmpty] at hx₀_hull
      have hk_pos : 0 < Q_raw.length := List.length_pos_iff.mpr hQraw_ne
      have hk_rpos : (0 : ℝ) < (Q_raw.length : ℝ) := Nat.cast_pos.mpr hk_pos
      have hk_rne : (Q_raw.length : ℝ) ≠ 0 := ne_of_gt hk_rpos
      let b_H : R3 := (Q_raw.length : ℝ)⁻¹ • Q_raw.sum

      have hListSubSum : ∀ (L : List R3) (c : R3),
          (L.map (fun q => q - c)).sum = L.sum - (L.length : ℝ) • c := by
        intro L c
        induction L with
        | nil => simp
        | cons q qs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.cast_add, Nat.cast_one]
          module
      have hSum_raw : (Q_raw.map (fun q => q - b_H)).sum = 0 := by
        rw [hListSubSum, smul_inv_smul₀ hk_rne, sub_self]

      have hListInnerSum : ∀ (w : R3) (L : List R3),
          inner ℝ w L.sum = (L.map (fun q => inner ℝ w q)).sum := by
        intro w L
        induction L with
        | nil => simp
        | cons q qs ih => simp [inner_add_right, ih]

      have hb_g : inner ℝ g b_H = d := by
        dsimp [b_H]
        rw [inner_smul_right, hListInnerSum]
        have hMapEq : Q_raw.map (fun q => inner ℝ g q) = List.replicate Q_raw.length d := by
          refine List.eq_replicate_iff.mpr ⟨by simp, ?_⟩
          intro v hv
          rcases List.mem_map.mp hv with ⟨q, hq, rfl⟩
          exact (hQ_props q hq).1.2
        rw [hMapEq, List.sum_replicate, nsmul_eq_mul, inv_mul_cancel_left₀ hk_rne]

      have hListAllZero : ∀ L : List ℝ, (∀ x ∈ L, 0 ≤ x) → L.sum ≤ 0 → ∀ x ∈ L, x = 0 := by
        intro L
        induction L with
        | nil => intro _ _ x hx; cases hx
        | cons a as ih =>
          intro hnn hle
          rw [List.sum_cons] at hle
          have ha0 : 0 ≤ a := hnn a List.mem_cons_self
          have has0 : 0 ≤ as.sum := List.sum_nonneg (fun y hy => hnn y (List.mem_cons_of_mem a hy))
          have ha_eq : a = 0 := by linarith
          have has_le : as.sum ≤ 0 := by linarith
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx_as
          · exact ha_eq
          · exact ih (fun y hy => hnn y (List.mem_cons_of_mem a hy)) has_le x hx_as

      have hb_int : b_H ∈ interior K := by
        rw [hIntChar]
        intro p hp
        have hMapDiff : (Q_raw.map (fun q => p.2 - inner ℝ p.1 q)).sum =
            (Q_raw.length : ℝ) * (p.2 - inner ℝ p.1 b_H) := by
          have hAux : ∀ L : List R3,
              (L.map (fun q => p.2 - inner ℝ p.1 q)).sum =
                (L.length : ℝ) * p.2 - inner ℝ p.1 L.sum := by
            intro L
            induction L with
            | nil => simp
            | cons q qs ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, ih,
                inner_add_right, Nat.cast_add, Nat.cast_one]
              ring
          rw [hAux]
          dsimp [b_H]
          rw [inner_smul_right]
          field_simp [hk_rne]
        have hNonnegTerms : ∀ x ∈ Q_raw.map (fun q => p.2 - inner ℝ p.1 q), 0 ≤ x := by
          intro x hx
          rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
          exact sub_nonneg.mpr ((hQ_props q hq).1.1 p hp)
        have hSumNonneg : 0 ≤ (Q_raw.map (fun q => p.2 - inner ℝ p.1 q)).sum :=
          List.sum_nonneg hNonnegTerms
        have hb_le : inner ℝ p.1 b_H ≤ p.2 := by nlinarith
        rcases lt_or_eq_of_le hb_le with hlt | heq
        · exact hlt
        · exfalso
          have hSumLe : (Q_raw.map (fun q => p.2 - inner ℝ p.1 q)).sum ≤ 0 := by
            rw [hMapDiff, heq, sub_self, mul_zero]
          have hAllEq : ∀ q ∈ Q_raw, inner ℝ p.1 q = p.2 := by
            intro q hq
            have hz := hListAllZero _ hNonnegTerms hSumLe (p.2 - inner ℝ p.1 q)
              (List.mem_map_of_mem hq)
            linarith
          have hConvHyp : Convex ℝ {y : R3 | inner ℝ p.1 y = p.2} := by
            intro x₁ hx₁ x₂ hx₂ a b _ _ hab
            change inner ℝ p.1 (a • x₁ + b • x₂) = p.2
            rw [inner_add_right, inner_smul_right, inner_smul_right, hx₁, hx₂]
            calc a * p.2 + b * p.2 = (a + b) * p.2 := by ring
              _ = p.2 := by rw [hab, one_mul]
          have hx₀_eq : inner ℝ p.1 x₀ = p.2 :=
            convexHull_min (fun q hq => hAllEq q hq) hConvHyp (hPH_hull ▸ hx₀_PH)
          linarith [hx₀_lt p hp]

      obtain ⟨ε_b, hε_b, hBall_b⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hb_int)
      obtain ⟨hw₁_nz, hg_w₁⟩ := hPerpProps g hg_nz
      let w₁ : R3 := perpVec g
      let w₂ : R3 := crossR3 w₁ g
      have hCross_w12 : crossR3 w₁ w₂ ≠ 0 := by
        intro h0
        have hcc := hCrossSelfCross w₁ g
        have hw₁_g : inner ℝ w₁ g = 0 := by rw [real_inner_comm]; exact hg_w₁
        rw [show crossR3 w₁ (crossR3 w₁ g) = 0 from h0, hw₁_g, zero_smul, zero_sub] at hcc
        rcases smul_eq_zero.mp (neg_eq_zero.mp hcc.symm) with hww0 | hg0
        · linarith [hInnerSelfPos w₁ hw₁_nz]
        · exact hg_nz hg0
      have hw₂_nz : w₂ ≠ 0 := by
        intro h0
        apply hCross_w12
        rw [h0]
        exact r3_ext (by dsimp [crossR3]; rw [hmk0]; simp)
                     (by dsimp [crossR3]; rw [hmk1]; simp)
                     (by dsimp [crossR3]; rw [hmk2]; simp)
      let r₁ : ℝ := ε_b / (2 * ‖w₁‖)
      let r₂ : ℝ := ε_b / (2 * ‖w₂‖)
      have hr₁_pos : 0 < r₁ := div_pos hε_b (by linarith [norm_pos_iff.mpr hw₁_nz])
      have hr₂_pos : 0 < r₂ := div_pos hε_b (by linarith [norm_pos_iff.mpr hw₂_nz])
      let y₁ : R3 := b_H + r₁ • w₁
      let y₂ : R3 := b_H + r₂ • w₂
      have hy₁_PH : y₁ ∈ P_H := by
        refine ⟨hBall_b ?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (le_of_lt hr₁_pos)]
          have : r₁ * ‖w₁‖ = ε_b / 2 := by
            dsimp [r₁]
            have hnw : 2 * ‖w₁‖ ≠ 0 := ne_of_gt (by linarith [norm_pos_iff.mpr hw₁_nz])
            calc ε_b / (2 * ‖w₁‖) * ‖w₁‖
                = (ε_b / 2) * ((2 * ‖w₁‖) / (2 * ‖w₁‖)) := by ring
              _ = ε_b / 2 := by rw [div_self hnw, mul_one]
          linarith
        · change inner ℝ g (b_H + r₁ • w₁) = d
          rw [inner_add_right, hb_g, inner_smul_right, hg_w₁]; ring
      have hy₂_PH : y₂ ∈ P_H := by
        refine ⟨hBall_b ?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (le_of_lt hr₂_pos)]
          have : r₂ * ‖w₂‖ = ε_b / 2 := by
            dsimp [r₂]
            have hnw : 2 * ‖w₂‖ ≠ 0 := ne_of_gt (by linarith [norm_pos_iff.mpr hw₂_nz])
            calc ε_b / (2 * ‖w₂‖) * ‖w₂‖
                = (ε_b / 2) * ((2 * ‖w₂‖) / (2 * ‖w₂‖)) := by ring
              _ = ε_b / 2 := by rw [div_self hnw, mul_one]
          linarith
        · change inner ℝ g (b_H + r₂ • w₂) = d
          rw [inner_add_right, hb_g, inner_smul_right, hCrossSelfRight w₁ g]; ring
      have hCross_y12 : crossR3 (y₁ - b_H) (y₂ - b_H) ≠ 0 := by
        have hScale : crossR3 (y₁ - b_H) (y₂ - b_H) = (r₁ * r₂) • crossR3 w₁ w₂ := by
          dsimp [y₁, y₂]
          rw [add_sub_cancel_left, add_sub_cancel_left]
          refine r3_ext ?_ ?_ ?_ <;> {
            dsimp [crossR3]
            simp only [hmk0, hmk1, hmk2, PiLp.smul_apply, smul_eq_mul]
            ring
          }
        rw [hScale]
        exact smul_ne_zero (ne_of_gt (mul_pos hr₁_pos hr₂_pos)) hCross_w12

      have hLen3 : 3 ≤ Q_raw.length := by
        by_contra hlt3
        have hle2 : Q_raw.length ≤ 2 := by omega
        rcases Q_raw with _ | ⟨q₀, _ | ⟨q₁, _ | _⟩⟩
        · exact hQraw_ne rfl
        · have hSetEq : {q : R3 | q ∈ [q₀]} = ({q₀} : Set R3) := by ext x; simp
          have hPH_eq : P_H = {q₀} := by rw [hPH_hull, hSetEq, convexHull_singleton]
          have hy₁_eq : y₁ = q₀ := by simpa [hPH_eq] using hy₁_PH
          have hb_eq : b_H = q₀ := by
            have hb_PH : b_H ∈ P_H := ⟨interior_subset hb_int, hb_g⟩
            simpa [hPH_eq] using hb_PH
          apply hCross_y12
          rw [hy₁_eq, hb_eq, sub_self]
          exact r3_ext (by dsimp [crossR3]; rw [hmk0]; simp)
                       (by dsimp [crossR3]; rw [hmk1]; simp)
                       (by dsimp [crossR3]; rw [hmk2]; simp)
        · have hSetEq : {q : R3 | q ∈ [q₀, q₁]} = ({q₀, q₁} : Set R3) := by ext x; simp
          have hPH_eq : P_H = segment ℝ q₀ q₁ := by rw [hPH_hull, hSetEq, convexHull_pair]
          have hb_mid : b_H = (1 / 2 : ℝ) • (q₀ + q₁) := by
            dsimp [b_H]; simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil,
              add_zero]; norm_num
          have hColSeg : ∀ y ∈ P_H, ∃ t : ℝ, y - b_H = t • (q₁ - q₀) := by
            intro y hy
            rw [hPH_eq] at hy
            rcases hy with ⟨a, b, _, _, hab, rfl⟩
            refine ⟨b - 1 / 2, ?_⟩
            rw [hb_mid]
            have ha_eq : a = 1 - b := by linarith
            rw [ha_eq]
            module
          obtain ⟨t₁, ht₁⟩ := hColSeg y₁ hy₁_PH
          obtain ⟨t₂, ht₂⟩ := hColSeg y₂ hy₂_PH
          apply hCross_y12
          rw [ht₁, ht₂]
          refine r3_ext ?_ ?_ ?_ <;> {
            dsimp [crossR3]
            simp only [hmk0, hmk1, hmk2, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
            ring
          }
        · simp only [List.length_cons] at hle2; omega

      exact ⟨b_H, Q_raw, hg_nz, hIntChar, hLen3, hNodup_raw, hb_int, hb_g, hSum_raw,
        ⟨y₁, hy₁_PH, y₂, hy₂_PH, hCross_y12⟩, hPH_hull, hQ_props, hCrossAct⟩

    · 
      intro g d σ_ori b_H hg hσ hb_g
      have hσ_sq : σ_ori * σ_ori = 1 := by rcases hσ with rfl | rfl <;> norm_num
      let e₁ : R3 := perpVec g
      obtain ⟨he₁_nz, hg_e₁⟩ := hPerpProps g hg
      let e₂ : R3 := σ_ori • crossR3 e₁ g
      have hg_pos : 0 < inner ℝ g g := hInnerSelfPos g hg
      have he₁_pos : 0 < inner ℝ e₁ e₁ := hInnerSelfPos e₁ he₁_nz
      have hg_ne : inner ℝ g g ≠ 0 := ne_of_gt hg_pos
      have he₁_ne : inner ℝ e₁ e₁ ≠ 0 := ne_of_gt he₁_pos
      have hg_e₂ : inner ℝ g e₂ = 0 := by
        dsimp [e₂]; rw [inner_smul_right, hCrossSelfRight e₁ g, mul_zero]
      have he₁_e₂ : inner ℝ e₁ e₂ = 0 := by
        dsimp [e₂]; rw [inner_smul_right, hCrossSelfLeft e₁ g, mul_zero]
      have he₂_sq : inner ℝ e₂ e₂ = inner ℝ e₁ e₁ * inner ℝ g g := by
        have hLag : inner ℝ (crossR3 e₁ g) (crossR3 e₁ g) =
            inner ℝ e₁ e₁ * inner ℝ g g - (inner ℝ g e₁) ^ 2 := by
          rw [hInner, hInner, hInner, hInner]
          dsimp [crossR3]
          simp only [hmk0, hmk1, hmk2]
          ring
        dsimp [e₂]
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hLag, hg_e₁]
        calc σ_ori * (σ_ori * (inner ℝ e₁ e₁ * inner ℝ g g - 0 ^ 2))
            = (σ_ori * σ_ori) * (inner ℝ e₁ e₁ * inner ℝ g g) := by ring
          _ = inner ℝ e₁ e₁ * inner ℝ g g := by rw [hσ_sq, one_mul]
      have he₂_pos : 0 < inner ℝ e₂ e₂ := by rw [he₂_sq]; exact mul_pos he₁_pos hg_pos
      have he₂_ne : inner ℝ e₂ e₂ ≠ 0 := ne_of_gt he₂_pos
      have hDetBasis : σ_ori * det3Vec e₁ g e₂ = inner ℝ e₂ e₂ := by
        rw [(hDetCross e₁ g e₂).1]
        have hce : crossR3 e₁ g = σ_ori • e₂ := by
          dsimp [e₂]; rw [smul_smul, hσ_sq, one_smul]
        rw [hce, inner_smul_right, ← mul_assoc, hσ_sq, one_mul, real_inner_comm]
      have hDetBasis_ne : det3Vec e₁ g e₂ ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hDetBasis; linarith

      let L_π : R3 →ₗ[ℝ] (ℝ × ℝ) := {
        toFun := fun v => (inner ℝ e₁ v, inner ℝ e₂ v)
        map_add' := fun x y => by ext <;> simp [inner_add_right]
        map_smul' := fun r x => by ext <;> simp [inner_smul_right]
      }
      let L_ι : (ℝ × ℝ) →ₗ[ℝ] R3 := {
        toFun := fun u => (u.1 / inner ℝ e₁ e₁) • e₁ + (u.2 / inner ℝ e₂ e₂) • e₂
        map_add' := fun u v => by
          dsimp
          simp only [add_div, add_smul]
          abel
        map_smul' := fun r u => by
          dsimp
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply,
            mul_div_assoc, mul_smul, smul_add]
      }
      let π₂ : R3 →ᵃ[ℝ] (ℝ × ℝ) := {
        toFun := fun y => L_π (y - b_H)
        linear := L_π
        map_vadd' := fun p v => by
          change L_π ((v + p) - b_H) = L_π v + L_π (p - b_H)
          rw [← L_π.map_add, add_sub_assoc]
      }
      let ι₂ : (ℝ × ℝ) →ᵃ[ℝ] R3 := {
        toFun := fun u => L_ι u + b_H
        linear := L_ι
        map_vadd' := fun p v => by
          change L_ι (v + p) + b_H = L_ι v + (L_ι p + b_H)
          rw [L_ι.map_add, add_assoc]
      }
      let κ : ℝ := (inner ℝ e₂ e₂)⁻¹
      have hκ_pos : 0 < κ := inv_pos.mpr he₂_pos

      have hOrthoExpand : ∀ z : R3,
          z = (inner ℝ e₁ z / inner ℝ e₁ e₁) • e₁ +
              (inner ℝ g z / inner ℝ g g) • g +
              (inner ℝ e₂ z / inner ℝ e₂ e₂) • e₂ := by
        intro z
        let rhs := (inner ℝ e₁ z / inner ℝ e₁ e₁) • e₁ +
            (inner ℝ g z / inner ℝ g g) • g +
            (inner ℝ e₂ z / inner ℝ e₂ e₂) • e₂
        have he₁_g : inner ℝ e₁ g = 0 := by rw [real_inner_comm]; exact hg_e₁
        have he₂_e₁ : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact he₁_e₂
        have he₂_g : inner ℝ e₂ g = 0 := by rw [real_inner_comm]; exact hg_e₂
        have h1 : inner ℝ e₁ (z - rhs) = 0 := by
          dsimp [rhs]
          rw [inner_sub_right, inner_add_right, inner_add_right,
            inner_smul_right, inner_smul_right, inner_smul_right,
            he₁_g, he₁_e₂, div_mul_cancel₀ _ he₁_ne]
          ring
        have h2 : inner ℝ g (z - rhs) = 0 := by
          dsimp [rhs]
          rw [inner_sub_right, inner_add_right, inner_add_right,
            inner_smul_right, inner_smul_right, inner_smul_right,
            hg_e₁, hg_e₂, div_mul_cancel₀ _ hg_ne]
          ring
        have h3 : inner ℝ e₂ (z - rhs) = 0 := by
          dsimp [rhs]
          rw [inner_sub_right, inner_add_right, inner_add_right,
            inner_smul_right, inner_smul_right, inner_smul_right,
            he₂_e₁, he₂_g, div_mul_cancel₀ _ he₂_ne]
          ring
        have hc := hCramerVec e₁ g e₂ (z - rhs)
        rw [h1, h2, h3, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hc
        rcases smul_eq_zero.mp hc with hD0 | hz0
        · exact absurd hD0 hDetBasis_ne
        · exact sub_eq_zero.mp hz0

      have hLeftOn : ∀ y : R3, inner ℝ g y = d → ι₂ (π₂ y) = y := by
        intro y hy
        change L_ι (L_π (y - b_H)) + b_H = y
        have hgz : inner ℝ g (y - b_H) = 0 := by
          rw [inner_sub_right, hy, hb_g, sub_self]
        have hexp := hOrthoExpand (y - b_H)
        rw [hgz, zero_div, zero_smul, add_zero] at hexp
        change (inner ℝ e₁ (y - b_H) / inner ℝ e₁ e₁) • e₁ +
            (inner ℝ e₂ (y - b_H) / inner ℝ e₂ e₂) • e₂ + b_H = y
        rw [← hexp, sub_add_cancel]

      have hDetTransfer : ∀ (u v : ℝ × ℝ) (w_pos : R3),
          σ_ori * det3Vec (ι₂ u - b_H) (w_pos - b_H) (ι₂ v - b_H) =
            κ * (inner ℝ g w_pos - d) * det2D u v := by
        intro u v w_pos
        have hu_eq : ι₂ u - b_H = (u.1 / inner ℝ e₁ e₁) • e₁ + (u.2 / inner ℝ e₂ e₂) • e₂ := by
          change L_ι u + b_H - b_H = _; rw [add_sub_cancel_right]; rfl
        have hv_eq : ι₂ v - b_H = (v.1 / inner ℝ e₁ e₁) • e₁ + (v.2 / inner ℝ e₂ e₂) • e₂ := by
          change L_ι v + b_H - b_H = _; rw [add_sub_cancel_right]; rfl
        have hw_eq := hOrthoExpand (w_pos - b_H)
        have hgw : inner ℝ g (w_pos - b_H) = inner ℝ g w_pos - d := by
          rw [inner_sub_right, hb_g]
        rw [hgw] at hw_eq
        have hPoly : ∀ (a₁ a₂ s₁ s_g s₂ c₁ c₂ : ℝ),
            det3Vec (a₁ • e₁ + a₂ • e₂) (s₁ • e₁ + s_g • g + s₂ • e₂) (c₁ • e₁ + c₂ • e₂) =
              s_g * (a₁ * c₂ - a₂ * c₁) * det3Vec e₁ g e₂ := by
          intro a₁ a₂ s₁ s_g s₂ c₁ c₂
          dsimp [det3Vec]
          ring
        rw [hu_eq, hv_eq, hw_eq, hPoly]
        calc σ_ori * (((inner ℝ g w_pos - d) / inner ℝ g g) *
              ((u.1 / inner ℝ e₁ e₁) * (v.2 / inner ℝ e₂ e₂) -
               (u.2 / inner ℝ e₂ e₂) * (v.1 / inner ℝ e₁ e₁)) * det3Vec e₁ g e₂)
            = ((inner ℝ g w_pos - d) / inner ℝ g g) *
              (det2D u v / (inner ℝ e₁ e₁ * inner ℝ e₂ e₂)) * (σ_ori * det3Vec e₁ g e₂) := by
                dsimp [det2D]; ring
          _ = κ * (inner ℝ g w_pos - d) * det2D u v := by
                rw [hDetBasis]
                dsimp [κ]
                rw [he₂_sq]
                field_simp [he₁_ne, hg_ne]

      refine ⟨π₂, ι₂, κ, hκ_pos, ?_, ?_, ?_, hLeftOn, ?_, hDetTransfer, ?_⟩
      · change L_π (b_H - b_H) = (0, 0)
        rw [sub_self, L_π.map_zero]; rfl
      · change L_ι (0, 0) + b_H = b_H
        have h0 : ((0 : ℝ), (0 : ℝ)) = 0 := rfl
        rw [h0, L_ι.map_zero, zero_add]
      · intro u
        constructor
        · change inner ℝ g (L_ι u + b_H) = d
          dsimp [L_ι]
          rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
            hg_e₁, hg_e₂, hb_g]
          ring
        · change L_π (L_ι u + b_H - b_H) = u
          rw [add_sub_cancel_right]
          have he₂_e₁ : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact he₁_e₂
          ext
          · change inner ℝ e₁ ((u.1 / inner ℝ e₁ e₁) • e₁ + (u.2 / inner ℝ e₂ e₂) • e₂) = u.1
            rw [inner_add_right, inner_smul_right, inner_smul_right,
              he₁_e₂, div_mul_cancel₀ _ he₁_ne]; ring
          · change inner ℝ e₂ ((u.1 / inner ℝ e₁ e₁) • e₁ + (u.2 / inner ℝ e₂ e₂) • e₂) = u.2
            rw [inner_add_right, inner_smul_right, inner_smul_right,
              he₂_e₁, div_mul_cancel₀ _ he₂_ne]; ring
      · intro y₁ y₂ hy₁ hy₂ hCross hDet0
        apply hCross
        have hy₁_eq : y₁ - b_H = L_ι (π₂ y₁) := by
          have h : L_ι (π₂ y₁) + b_H = y₁ := hLeftOn y₁ hy₁
          calc y₁ - b_H = (L_ι (π₂ y₁) + b_H) - b_H := by rw [h]
            _ = L_ι (π₂ y₁) := add_sub_cancel_right _ _
        have hy₂_eq : y₂ - b_H = L_ι (π₂ y₂) := by
          have h : L_ι (π₂ y₂) + b_H = y₂ := hLeftOn y₂ hy₂
          calc y₂ - b_H = (L_ι (π₂ y₂) + b_H) - b_H := by rw [h]
            _ = L_ι (π₂ y₂) := add_sub_cancel_right _ _
        rw [hy₁_eq, hy₂_eq]
        dsimp [L_ι]
        have hCrossLin : ∀ a₁ a₂ c₁ c₂ : ℝ,
            crossR3 (a₁ • e₁ + a₂ • e₂) (c₁ • e₁ + c₂ • e₂) =
              (a₁ * c₂ - a₂ * c₁) • crossR3 e₁ e₂ := by
          intro a₁ a₂ c₁ c₂
          refine r3_ext ?_ ?_ ?_ <;> {
            dsimp [crossR3]
            simp only [hmk0, hmk1, hmk2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          }
        rw [hCrossLin]
        have hCoeff0 : ((π₂ y₁).1 / inner ℝ e₁ e₁) * ((π₂ y₂).2 / inner ℝ e₂ e₂) -
            ((π₂ y₁).2 / inner ℝ e₂ e₂) * ((π₂ y₂).1 / inner ℝ e₁ e₁) = 0 := by
          have : ((π₂ y₁).1 / inner ℝ e₁ e₁) * ((π₂ y₂).2 / inner ℝ e₂ e₂) -
              ((π₂ y₁).2 / inner ℝ e₂ e₂) * ((π₂ y₂).1 / inner ℝ e₁ e₁) =
              det2D (π₂ y₁) (π₂ y₂) / (inner ℝ e₁ e₁ * inner ℝ e₂ e₂) := by
            dsimp [det2D]; ring
          rw [this, hDet0, zero_div]
        rw [hCoeff0, zero_smul]
      · intro u v hDetNe hCol
        rw [collinear_iff_of_mem (Set.mem_insert b_H _)] at hCol
        obtain ⟨w, hw⟩ := hCol
        obtain ⟨r₁, hr₁⟩ := hw (ι₂ u) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        obtain ⟨r₂, hr₂⟩ := hw (ι₂ v) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        rw [vadd_eq_add] at hr₁ hr₂
        have hu_sub : ι₂ u - b_H = r₁ • w := by rw [hr₁, add_sub_cancel_right]
        have hv_sub : ι₂ v - b_H = r₂ • w := by rw [hr₂, add_sub_cancel_right]
        have hId := hDetTransfer u v (b_H + g)
        rw [hu_sub, hv_sub, add_sub_cancel_left, inner_add_right, hb_g, add_sub_cancel_left] at hId
        have hZeroLhs : det3Vec (r₁ • w) g (r₂ • w) = 0 := by
          dsimp [det3Vec]
          ring
        rw [hZeroLhs, mul_zero] at hId
        have hPosK : 0 < κ * inner ℝ g g := mul_pos hκ_pos hg_pos
        rcases mul_eq_zero.mp hId.symm with h0 | h0
        · linarith
        · exact hDetNe h0

  obtain ⟨h_s1, h_s2⟩ := h_12
  classical
  have hHull3 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (p₀ p₁ p₂ x : E),
      x ∈ convexHull ℝ ({p₀, p₁, p₂} : Set E) ↔
        ∃ a₀ a₁ a₂ : ℝ, 0 ≤ a₀ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ a₀ + a₁ + a₂ = 1 ∧
          x = a₀ • p₀ + a₁ • p₁ + a₂ • p₂ := by
    intro E _ _ p₀ p₁ p₂ x
    constructor
    · intro hx
      let S : Set E := {y : E | ∃ a₀ a₁ a₂ : ℝ,
        0 ≤ a₀ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ a₀ + a₁ + a₂ = 1 ∧ y = a₀ • p₀ + a₁ • p₁ + a₂ • p₂}
      have hSub : ({p₀, p₁, p₂} : Set E) ⊆ S := by
        intro y hy
        rcases hy with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConvS : Convex ℝ S := by
        rintro _ ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, ha, rfl⟩
               _ ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hb, rfl⟩ u v hu hv huv
        refine ⟨u * a₀ + v * b₀, u * a₁ + v * b₁, u * a₂ + v * b₂,
          by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        module
      exact convexHull_min hSub hConvS hx
    · rintro ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum, rfl⟩
      let w : Fin 3 → ℝ := ![a₀, a₁, a₂]
      let z : Fin 3 → E := ![p₀, p₁, p₂]
      have hmem := (convex_convexHull ℝ ({p₀, p₁, p₂} : Set E)).sum_mem
        (t := (Finset.univ : Finset (Fin 3))) (w := w) (z := z)
        (fun i _ => by fin_cases i <;> dsimp [w] <;> assumption)
        (by rw [Fin.sum_univ_three]; exact hsum)
        (fun i _ => by
          fin_cases i <;> dsimp [z]
          · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
          · exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
          · exact subset_convexHull ℝ _
              (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      rw [Fin.sum_univ_three] at hmem
      exact hmem

  have hFinSumList : ∀ {M : Type} [AddCommMonoid M] (L : List M),
      (∑ i : Fin L.length, L[i.val]'i.isLt) = L.sum := by
    intro M _ L
    induction L with
    | nil => simp
    | cons a as ih =>
      change (∑ i : Fin (as.length + 1), (a :: as)[i.val]'i.isLt) = (a :: as).sum
      rw [Fin.sum_univ_succ, List.sum_cons]
      simp [ih]

  have hPairGet : ∀ {α : Type} {r : α → α → Prop} {L : List α},
      List.Pairwise r L →
      ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
        i < j → r (L[i]'hi) (L[j]'hj) := by
    intro α r L hP
    induction hP with
    | nil => intro i _ hi; simp at hi
    | @cons a l ha hp ih =>
      intro i j hi hj hij
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          exact ha _ (List.getElem_mem (by simp at hj; omega))
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          exact ih i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega)

  have h_s3 : ∀ (U_raw : List (ℝ × ℝ)),
      3 ≤ U_raw.length →
      U_raw.Nodup →
      U_raw.sum = (0, 0) →
      (∃ v₁ ∈ convexHull ℝ {u : ℝ × ℝ | u ∈ U_raw},
        ∃ v₂ ∈ convexHull ℝ {u : ℝ × ℝ | u ∈ U_raw}, det2D v₁ v₂ ≠ 0) →
      (∀ u ∈ U_raw,
        ∀ x₁ ∈ convexHull ℝ {w : ℝ × ℝ | w ∈ U_raw},
        ∀ x₂ ∈ convexHull ℝ {w : ℝ × ℝ | w ∈ U_raw},
        ∀ t ∈ Set.Ioo (0 : ℝ) 1, u = (1 - t) • x₁ + t • x₂ → x₁ = x₂) →
      ∃ U : List (ℝ × ℝ),
        U.Perm U_raw ∧
        (∀ j : Fin U.length,
          0 < det2D (U[j.val]'j.isLt)
            (U[(j.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) ∧
        (∀ j : Fin U.length,
          let u_j := U[j.val]'j.isLt
          let u_next := U[(j.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
          ∀ w ∈ convexHull ℝ {u : ℝ × ℝ | u ∈ U},
            det2D w u_next + det2D u_j w ≤ det2D u_j u_next ∧
            (det2D w u_next + det2D u_j w = det2D u_j u_next ↔ w ∈ segment ℝ u_j u_next)) ∧
        convexHull ℝ {u : ℝ × ℝ | u ∈ U} =
          (⋃ j : Fin U.length,
            convexHull ℝ
              ({(0, 0), U[j.val]'j.isLt,
                U[(j.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))} :
                  Set (ℝ × ℝ))) ∧
        (∀ i j : Fin U.length,
          convexHull ℝ
              ({(0, 0), U[i.val]'i.isLt,
                U[(i.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))} :
                  Set (ℝ × ℝ)) ∩
            convexHull ℝ
              ({(0, 0), U[j.val]'j.isLt,
                U[(j.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))} :
                  Set (ℝ × ℝ)) =
            convexHull ℝ
              (({(0, 0), U[i.val]'i.isLt,
                 U[(i.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))} :
                   Set (ℝ × ℝ)) ∩
               {(0, 0), U[j.val]'j.isLt,
                U[(j.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))})) := by
    intro U_raw hLen hNodup hSum hSpan hExt
    let C : Set (ℝ × ℝ) := convexHull ℝ {u : ℝ × ℝ | u ∈ U_raw}
    let k : ℕ := U_raw.length
    have hk_pos : 0 < k := by omega
    have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hk_rne : (k : ℝ) ≠ 0 := ne_of_gt hk_rpos

    have hZeroMemC : ((0 : ℝ), (0 : ℝ)) ∈ C := by
      have hmem := (convex_convexHull ℝ {u : ℝ × ℝ | u ∈ U_raw}).sum_mem
        (t := (Finset.univ : Finset (Fin U_raw.length)))
        (w := fun _ => (k : ℝ)⁻¹)
        (z := fun i => U_raw[i.val]'i.isLt)
        (fun _ _ => inv_nonneg.mpr (le_of_lt hk_rpos))
        (by dsimp [k] at hk_rne ⊢; simp [Finset.sum_const, hk_rne])
        (fun i _ => subset_convexHull ℝ _ (List.getElem_mem _))
      rw [← Finset.smul_sum, hFinSumList U_raw, hSum] at hmem
      simpa using hmem

    have hZeroNotMem : ((0 : ℝ), (0 : ℝ)) ∉ U_raw := by
      intro h0_mem
      obtain ⟨i₀_val, hi₀_lt, hi₀_eq⟩ := List.mem_iff_getElem.mp h0_mem
      let i₀ : Fin k := ⟨i₀_val, hi₀_lt⟩
      let i₁ : Fin k := if i₀.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hi₁_ne_i₀ : i₁ ≠ i₀ := by
        intro hEq
        have hv : i₁.val = i₀.val := congrArg Fin.val hEq
        by_cases h0 : i₀.val = 0
        · simp [i₁, h0] at hv
        · simp [i₁, h0] at hv; exact h0 hv.symm
      have hu₁_ne0 : U_raw[i₁.val]'i₁.isLt ≠ (0, 0) := by
        intro hu₁_0
        have hEqElem : U_raw[i₁.val]'i₁.isLt = U_raw[i₀.val]'i₀.isLt := hu₁_0.trans hi₀_eq.symm
        have hIdxEq : i₁.val = i₀.val := (hNodup.getElem_inj_iff).mp hEqElem
        exact hi₁_ne_i₀ (Fin.ext hIdxEq)
      let I : Finset (Fin k) := Finset.univ.erase i₁
      have hI_card : I.card = k - 1 := by
        simp [I, Finset.card_erase_of_mem (Finset.mem_univ i₁)]
      have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk1_ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hk1_pos
      let z' : ℝ × ℝ := ((k - 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ I, U_raw[i.val]'i.isLt
      have hz'_mem : z' ∈ C := by
        have hmem := (convex_convexHull ℝ {u : ℝ × ℝ | u ∈ U_raw}).sum_mem
          (t := I) (w := fun _ => ((k - 1 : ℕ) : ℝ)⁻¹)
          (z := fun i => U_raw[i.val]'i.isLt)
          (fun _ _ => inv_nonneg.mpr (le_of_lt hk1_pos))
          (by rw [Finset.sum_const, hI_card, nsmul_eq_mul, mul_inv_cancel₀ hk1_ne])
          (fun i _ => subset_convexHull ℝ _ (List.getElem_mem _))
        rwa [← Finset.smul_sum] at hmem
      have hSumSplit : (∑ i ∈ I, U_raw[i.val]'i.isLt) + U_raw[i₁.val]'i₁.isLt = (0, 0) := by
        rw [Finset.sum_erase_add Finset.univ (fun i : Fin k => U_raw[i.val]'i.isLt) (Finset.mem_univ i₁),
          hFinSumList U_raw, hSum]
      have hz'_comb : ((k - 1 : ℕ) : ℝ) • z' + U_raw[i₁.val]'i₁.isLt = (0, 0) := by
        dsimp [z']
        rw [smul_inv_smul₀ hk1_ne, hSumSplit]
      have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        have h1le : 1 ≤ k := by omega
        simpa using Nat.cast_sub (R := ℝ) h1le
      have hComb0 : ((0 : ℝ), (0 : ℝ)) =
          (1 - (k : ℝ)⁻¹) • z' + (k : ℝ)⁻¹ • (U_raw[i₁.val]'i₁.isLt) := by
        have h1 : 1 - (k : ℝ)⁻¹ = (k : ℝ)⁻¹ * ((k - 1 : ℕ) : ℝ) := by
          rw [hk1_cast]; field_simp [hk_rne]
        rw [h1, mul_smul, ← smul_add, hz'_comb]
        simp
      have ht_Ioo : (k : ℝ)⁻¹ ∈ Set.Ioo (0 : ℝ) 1 := by
        refine ⟨inv_pos.mpr hk_rpos, ?_⟩
        have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
        exact inv_lt_one_of_one_lt₀ hk_gt1
      have hEq_z_u1 : z' = U_raw[i₁.val]'i₁.isLt :=
        hExt (0, 0) h0_mem z' hz'_mem (U_raw[i₁.val]'i₁.isLt)
          (subset_convexHull ℝ _ (List.getElem_mem _)) (k : ℝ)⁻¹ ht_Ioo hComb0
      rw [hEq_z_u1] at hz'_comb
      have hk_smul0 : (k : ℝ) • (U_raw[i₁.val]'i₁.isLt) = (0, 0) := by
        calc (k : ℝ) • (U_raw[i₁.val]'i₁.isLt)
            = (((k : ℝ) - 1) + 1) • (U_raw[i₁.val]'i₁.isLt) := by ring_nf
          _ = ((k - 1 : ℕ) : ℝ) • (U_raw[i₁.val]'i₁.isLt) + U_raw[i₁.val]'i₁.isLt := by
              rw [← hk1_cast, add_smul, one_smul]
          _ = (0, 0) := hz'_comb
      rcases smul_eq_zero.mp hk_smul0 with hk0 | hu0
      · exact hk_rne hk0
      · exact hu₁_ne0 hu0

    have hRayUnique : ∀ u₁ ∈ U_raw, ∀ u₂ ∈ U_raw, ∀ lam : ℝ, 0 < lam → u₂ = lam • u₁ → u₁ = u₂ := by
      intro u₁ hu₁ u₂ hu₂ lam hlam hEq
      rcases lt_trichotomy lam 1 with hlt | rfl | hgt
      · exfalso
        have hComb : u₂ = (1 - lam) • ((0 : ℝ), (0 : ℝ)) + lam • u₁ := by simp [hEq]
        have h0_eq := hExt u₂ hu₂ (0, 0) hZeroMemC u₁ (subset_convexHull ℝ _ hu₁) lam ⟨hlam, hlt⟩ hComb
        exact hZeroNotMem (h0_eq ▸ hu₁)
      · exact (one_smul ℝ u₁).symm.trans hEq.symm
      · exfalso
        have hinv_pos : 0 < lam⁻¹ := inv_pos.mpr hlam
        have hinv_lt1 : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
        have hComb : u₁ = (1 - lam⁻¹) • ((0 : ℝ), (0 : ℝ)) + lam⁻¹ • u₂ := by
          rw [hEq, smul_smul, inv_mul_cancel₀ (ne_of_gt hlam), one_smul]; simp
        have h0_eq := hExt u₁ hu₁ (0, 0) hZeroMemC u₂ (subset_convexHull ℝ _ hu₂)
          lam⁻¹ ⟨hinv_pos, hinv_lt1⟩ hComb
        exact hZeroNotMem (h0_eq ▸ hu₂)

    let IsUpper : ℝ × ℝ → Prop := fun u => 0 < u.2 ∨ (u.2 = 0 ∧ 0 < u.1)
    let RayPt : Type := {u : ℝ × ℝ // u ≠ (0, 0)}

    have hUpperNonneg : ∀ u : ℝ × ℝ, IsUpper u → 0 ≤ u.2 := by
      rintro u (h | ⟨h, _⟩) <;> linarith

    have hUpperNeg : ∀ u : ℝ × ℝ, u ≠ (0, 0) → (IsUpper (-u) ↔ ¬ IsUpper u) := by
      intro u hu
      change (0 < -u.2 ∨ (-u.2 = 0 ∧ 0 < -u.1)) ↔ ¬ (0 < u.2 ∨ (u.2 = 0 ∧ 0 < u.1))
      constructor
      · rintro (h1 | ⟨h1, h2⟩) (h3 | ⟨h3, h4⟩) <;> linarith
      · intro hnot
        push_neg at hnot
        rcases lt_or_eq_of_le hnot.1 with hlt | heq
        · exact Or.inl (by linarith)
        · right
          have hle1 : u.1 ≤ 0 := hnot.2 heq
          rcases lt_or_eq_of_le hle1 with hlt1 | heq1
          · exact ⟨by linarith, by linarith⟩
          · exfalso; apply hu; ext <;> assumption

    have hSameRayExists : ∀ u v : ℝ × ℝ, u ≠ (0, 0) → v ≠ (0, 0) →
        (IsUpper u ↔ IsUpper v) → det2D u v = 0 → ∃ lam : ℝ, 0 < lam ∧ v = lam • u := by
      have hUpperCase : ∀ u v : ℝ × ℝ, IsUpper u → IsUpper v → det2D u v = 0 →
          ∃ lam : ℝ, 0 < lam ∧ v = lam • u := by
        intro u v hu hv hdet
        dsimp [det2D] at hdet
        rcases hu with hu2 | ⟨hu2, hu1⟩
        · have hv2 : 0 < v.2 := by
            rcases hv with hv2 | ⟨hv2, hv1⟩
            · exact hv2
            · exfalso; rw [hv2] at hdet; nlinarith
          refine ⟨v.2 / u.2, div_pos hv2 hu2, ?_⟩
          ext
          · dsimp; field_simp [ne_of_gt hu2]; linarith
          · dsimp; exact (div_mul_cancel₀ _ (ne_of_gt hu2)).symm
        · rw [hu2] at hdet
          have hv2 : v.2 = 0 := by nlinarith
          rcases hv with hv_pos | ⟨_, hv1⟩
          · linarith
          · refine ⟨v.1 / u.1, div_pos hv1 hu1, ?_⟩
            ext
            · dsimp; exact (div_mul_cancel₀ _ (ne_of_gt hu1)).symm
            · dsimp; rw [hu2, hv2, mul_zero]
      intro u v hu_nz hv_nz hiff hdet
      by_cases hu : IsUpper u
      · exact hUpperCase u v hu (hiff.mp hu) hdet
      · have hu' : IsUpper (-u) := (hUpperNeg u hu_nz).mpr hu
        have hv' : IsUpper (-v) := (hUpperNeg v hv_nz).mpr (fun hv => hu (hiff.mpr hv))
        have hdet' : det2D (-u) (-v) = 0 := by dsimp [det2D] at hdet ⊢; linarith
        obtain ⟨lam, hlam, hEq⟩ := hUpperCase (-u) (-v) hu' hv' hdet'
        refine ⟨lam, hlam, ?_⟩
        rw [smul_neg] at hEq
        exact neg_inj.mp hEq

    let CcwRel : RayPt → RayPt → Prop := fun a b =>
      (IsUpper a.1 ∧ ¬ IsUpper b.1) ∨ ((IsUpper a.1 ↔ IsUpper b.1) ∧ 0 ≤ det2D a.1 b.1)
    letI : DecidableRel CcwRel := fun a b => Classical.propDecidable (CcwRel a b)

    have hDetSkew : ∀ u v : ℝ × ℝ, det2D v u = -det2D u v := by
      intro u v; dsimp [det2D]; ring

    haveI : Std.Total CcwRel := ⟨by
      intro a b
      by_cases ha : IsUpper a.1 <;> by_cases hb : IsUpper b.1
      · rcases le_total 0 (det2D a.1 b.1) with h | h
        · exact Or.inl (Or.inr ⟨by tauto, h⟩)
        · exact Or.inr (Or.inr ⟨by tauto, by rw [hDetSkew]; linarith⟩)
      · exact Or.inl (Or.inl ⟨ha, hb⟩)
      · exact Or.inr (Or.inl ⟨hb, ha⟩)
      · rcases le_total 0 (det2D a.1 b.1) with h | h
        · exact Or.inl (Or.inr ⟨by tauto, h⟩)
        · exact Or.inr (Or.inr ⟨by tauto, by rw [hDetSkew]; linarith⟩)⟩

    have hTransUpper : ∀ u v w : ℝ × ℝ,
        IsUpper u → IsUpper v → IsUpper w → 0 ≤ det2D u v → 0 ≤ det2D v w → 0 ≤ det2D u w := by
      intro u v w hu hv hw huv hvw
      have hu2 : 0 ≤ u.2 := hUpperNonneg u hu
      have hw2 : 0 ≤ w.2 := hUpperNonneg w hw
      rcases hv with hv2_pos | ⟨hv2_0, hv1_pos⟩
      · have hId : v.2 * det2D u w = u.2 * det2D v w + w.2 * det2D u v := by
          dsimp [det2D]; ring
        have hRhs : 0 ≤ u.2 * det2D v w + w.2 * det2D u v := by positivity
        rw [← hId] at hRhs
        exact nonneg_of_mul_nonneg_right hRhs hv2_pos
      · dsimp [det2D] at huv ⊢
        rw [hv2_0] at huv
        have hu2_0 : u.2 = 0 := by nlinarith
        rcases hu with hu2_pos | ⟨_, hu1_pos⟩
        · linarith
        · rw [hu2_0]; nlinarith

    haveI : IsTrans RayPt CcwRel := ⟨by
      intro a b c hab hbc
      by_cases ha : IsUpper a.1 <;> by_cases hb : IsUpper b.1 <;> by_cases hc : IsUpper c.1
      · have h1 : 0 ≤ det2D a.1 b.1 := by
          rcases hab with ⟨_, hnb⟩ | ⟨_, h⟩
          · exact absurd hb hnb
          · exact h
        have h2 : 0 ≤ det2D b.1 c.1 := by
          rcases hbc with ⟨_, hnc⟩ | ⟨_, h⟩
          · exact absurd hc hnc
          · exact h
        exact Or.inr ⟨by tauto, hTransUpper a.1 b.1 c.1 ha hb hc h1 h2⟩
      · exact Or.inl ⟨ha, hc⟩
      · exfalso
        rcases hbc with ⟨hbp, _⟩ | ⟨hiff, _⟩
        · exact hb hbp
        · exact hb (hiff.mpr hc)
      · exact Or.inl ⟨ha, hc⟩
      · exfalso
        rcases hab with ⟨hap, _⟩ | ⟨hiff, _⟩
        · exact ha hap
        · exact ha (hiff.mpr hb)
      · exfalso
        rcases hab with ⟨hap, _⟩ | ⟨hiff, _⟩
        · exact ha hap
        · exact ha (hiff.mpr hb)
      · exfalso
        rcases hbc with ⟨hbp, _⟩ | ⟨hiff, _⟩
        · exact hb hbp
        · exact hb (hiff.mpr hc)
      · have h1 : 0 ≤ det2D (-a.1) (-b.1) := by
          rcases hab with ⟨hap, _⟩ | ⟨_, h⟩
          · exact absurd hap ha
          · dsimp [det2D] at h ⊢; linarith
        have h2 : 0 ≤ det2D (-b.1) (-c.1) := by
          rcases hbc with ⟨hbp, _⟩ | ⟨_, h⟩
          · exact absurd hbp hb
          · dsimp [det2D] at h ⊢; linarith
        have h3 := hTransUpper (-a.1) (-b.1) (-c.1)
          ((hUpperNeg a.1 a.2).mpr ha) ((hUpperNeg b.1 b.2).mpr hb) ((hUpperNeg c.1 c.2).mpr hc)
          h1 h2
        exact Or.inr ⟨by tauto, by dsimp [det2D] at h3 ⊢; linarith⟩⟩

    have hExSortedU : ∃ U : List (ℝ × ℝ),
        U.Perm U_raw ∧
        ∀ (i j : Fin U.length) (hni : U[i.val]'i.isLt ≠ (0, 0)) (hnj : U[j.val]'j.isLt ≠ (0, 0)),
          i.val < j.val → CcwRel ⟨U[i.val]'i.isLt, hni⟩ ⟨U[j.val]'j.isLt, hnj⟩ := by
      let U_sub : List RayPt :=
        U_raw.attach.map (fun x => ⟨x.1, fun h0 => hZeroNotMem (h0 ▸ x.2)⟩)
      let U_sorted : List RayPt := U_sub.mergeSort (fun x y => decide (CcwRel x y))
      have hPerm_sorted : U_sorted.Perm U_sub := List.mergeSort_perm U_sub _
      have hPairSorted : List.Pairwise CcwRel U_sorted := List.pairwise_mergeSort' CcwRel U_sub
      refine ⟨U_sorted.map Subtype.val, ?_, ?_⟩
      · have hp := hPerm_sorted.map Subtype.val
        have hSubMap : U_sub.map Subtype.val = U_raw := by
          dsimp [U_sub]
          rw [List.map_map]
          simp only [Function.comp_def, List.attach_map_subtype_val]
        rwa [hSubMap] at hp
      · intro i j hni hnj hij
        have hi_s : i.val < U_sorted.length := by simpa using i.isLt
        have hj_s : j.val < U_sorted.length := by simpa using j.isLt
        have h1 : (⟨(U_sorted.map Subtype.val)[i.val]'i.isLt, hni⟩ : RayPt) = U_sorted[i.val]'hi_s := by
          apply Subtype.ext; simp
        have h2 : (⟨(U_sorted.map Subtype.val)[j.val]'j.isLt, hnj⟩ : RayPt) = U_sorted[j.val]'hj_s := by
          apply Subtype.ext; simp
        rw [h1, h2]
        exact hPairGet hPairSorted i.val j.val hi_s hj_s hij

    obtain ⟨U, hPerm, hPairU⟩ := hExSortedU
    have hLenU : U.length = k := hPerm.length_eq
    have hNodupU : U.Nodup := hPerm.nodup_iff.mpr hNodup
    have hSumU : U.sum = (0, 0) := by rw [hPerm.sum_eq, hSum]
    have hSetEqU : {u : ℝ × ℝ | u ∈ U} = {u : ℝ × ℝ | u ∈ U_raw} := by
      ext u; exact hPerm.mem_iff
    have hAllNe0_U : ∀ u ∈ U, u ≠ (0, 0) := fun u hu h0 => hZeroNotMem (h0 ▸ hPerm.subset hu)

    let uPt : Fin U.length → RayPt := fun i =>
      ⟨U[i.val]'i.isLt, hAllNe0_U _ (List.getElem_mem _)⟩
    have huPt_val : ∀ i : Fin U.length, (uPt i).1 = U[i.val]'i.isLt := fun _ => rfl

    have hCcwRefl : ∀ x : RayPt, CcwRel x x := by
      intro x; refine Or.inr ⟨Iff.rfl, ?_⟩; dsimp [det2D]; linarith

    have hNotBothCcw : ∀ i j : Fin U.length, i ≠ j → ¬ (CcwRel (uPt i) (uPt j) ∧ CcwRel (uPt j) (uPt i)) := by
      intro i j hij ⟨h1, h2⟩
      have hiff : IsUpper (uPt i).1 ↔ IsUpper (uPt j).1 := by
        rcases h1 with ⟨hi, hnj⟩ | ⟨hiff1, _⟩
        · rcases h2 with ⟨hj, _⟩ | ⟨hiff2, _⟩
          · exact absurd hj hnj
          · exact hiff2.symm
        · exact hiff1
      have hle1 : 0 ≤ det2D (uPt i).1 (uPt j).1 := by
        rcases h1 with ⟨hi, hnj⟩ | ⟨_, h⟩
        · exact absurd (hiff.mp hi) hnj
        · exact h
      have hle2 : 0 ≤ det2D (uPt j).1 (uPt i).1 := by
        rcases h2 with ⟨hj, hni⟩ | ⟨_, h⟩
        · exact absurd (hiff.mpr hj) hni
        · exact h
      rw [hDetSkew] at hle2
      have hdet0 : det2D (uPt i).1 (uPt j).1 = 0 := by linarith
      obtain ⟨lam, hlam, hEqLam⟩ :=
        hSameRayExists (uPt i).1 (uPt j).1 (uPt i).2 (uPt j).2 hiff hdet0
      have hi_mem : U[i.val]'i.isLt ∈ U_raw := hPerm.subset (List.getElem_mem _)
      have hj_mem : U[j.val]'j.isLt ∈ U_raw := hPerm.subset (List.getElem_mem _)
      have hValEq : U[i.val]'i.isLt = U[j.val]'j.isLt :=
        hRayUnique _ hi_mem _ hj_mem lam hlam hEqLam
      exact hij (Fin.ext ((hNodupU.getElem_inj_iff).mp hValEq))

    have hOrderIff : ∀ i j : Fin U.length, CcwRel (uPt i) (uPt j) ↔ i.val ≤ j.val := by
      intro i j
      constructor
      · intro h
        by_contra hnot
        have hji : j.val < i.val := by omega
        have hrev : CcwRel (uPt j) (uPt i) := hPairU j i _ _ hji
        exact hNotBothCcw i j (fun heq => by subst heq; omega) ⟨h, hrev⟩
      · intro hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · have hij : i = j := Fin.ext heq
          subst hij; exact hCcwRefl _
        · exact hPairU i j _ _ hlt

    have h0_lt : 0 < U.length := by omega
    have hk1_lt : U.length - 1 < U.length := by omega
    let idx0 : Fin U.length := ⟨0, h0_lt⟩
    let idxLast : Fin U.length := ⟨U.length - 1, hk1_lt⟩

    have hSumCoords : (∑ r : Fin U.length, (U[r.val]'r.isLt).1) = 0 ∧
        (∑ r : Fin U.length, (U[r.val]'r.isLt).2) = 0 := by
      have hProdSum : ∀ (S : Finset (Fin U.length)),
          (∑ r ∈ S, (U[r.val]'r.isLt).1) = (∑ r ∈ S, U[r.val]'r.isLt).1 ∧
          (∑ r ∈ S, (U[r.val]'r.isLt).2) = (∑ r ∈ S, U[r.val]'r.isLt).2 := by
        intro S
        induction S using Finset.cons_induction with
        | empty => simp
        | cons r s hrs ih =>
          rw [Finset.sum_cons, Finset.sum_cons, Finset.sum_cons]
          exact ⟨by rw [Prod.fst_add, ih.1], by rw [Prod.snd_add, ih.2]⟩
      obtain ⟨h1, h2⟩ := hProdSum Finset.univ
      rw [hFinSumList U, hSumU] at h1 h2
      exact ⟨h1, h2⟩

    have hUpper0 : IsUpper (uPt idx0).1 := by
      by_contra hnot0
      have hAllNot : ∀ r : Fin U.length, ¬ IsUpper (uPt r).1 := by
        intro r hr_up
        have hccw : CcwRel (uPt idx0) (uPt r) := (hOrderIff idx0 r).mpr (Nat.zero_le _)
        rcases hccw with ⟨h0_up, _⟩ | ⟨hiff, _⟩
        · exact hnot0 h0_up
        · exact hnot0 (hiff.mpr hr_up)
      have hAllY_nonpos : ∀ r : Fin U.length, (U[r.val]'r.isLt).2 ≤ 0 := by
        intro r
        have hneg_up : IsUpper (-(uPt r).1) := (hUpperNeg (uPt r).1 (uPt r).2).mpr (hAllNot r)
        have := hUpperNonneg _ hneg_up
        simp only [Prod.snd_neg, huPt_val] at this
        linarith
      have hSumNegY : ∑ r : Fin U.length, (-(U[r.val]'r.isLt).2) = 0 := by
        rw [Finset.sum_neg_distrib, hSumCoords.2, neg_zero]
      have hAllY0 := (Finset.sum_eq_zero_iff_of_nonneg
        (s := (Finset.univ : Finset (Fin U.length)))
        (f := fun r => -(U[r.val]'r.isLt).2)
        (fun r _ => by linarith [hAllY_nonpos r])).mp hSumNegY
      have hAllX_neg : ∀ r : Fin U.length, (U[r.val]'r.isLt).1 < 0 := by
        intro r
        have hy0 : (U[r.val]'r.isLt).2 = 0 := by linarith [hAllY0 r (Finset.mem_univ r)]
        have hneg_up : IsUpper (-(uPt r).1) := (hUpperNeg (uPt r).1 (uPt r).2).mpr (hAllNot r)
        rcases hneg_up with hy_pos | ⟨_, hx_pos⟩
        · simp only [Prod.snd_neg, huPt_val, hy0] at hy_pos; linarith
        · simp only [Prod.fst_neg, huPt_val] at hx_pos; linarith
      have hSumX_neg : ∑ r : Fin U.length, (U[r.val]'r.isLt).1 < 0 :=
        Finset.sum_neg (fun r _ => hAllX_neg r) ⟨idx0, Finset.mem_univ idx0⟩
      linarith [hSumCoords.1]

    have hNotUpperLast : ¬ IsUpper (uPt idxLast).1 := by
      intro hupL
      have hAllUp : ∀ r : Fin U.length, IsUpper (uPt r).1 := by
        intro r
        have hccw : CcwRel (uPt r) (uPt idxLast) :=
          (hOrderIff r idxLast).mpr (by dsimp [idxLast]; omega)
        rcases hccw with ⟨hr_up, _⟩ | ⟨hiff, _⟩
        · exact hr_up
        · exact hiff.mpr hupL
      have hAllY_nonneg : ∀ r : Fin U.length, 0 ≤ (U[r.val]'r.isLt).2 :=
        fun r => hUpperNonneg _ (hAllUp r)
      have hAllY0 := (Finset.sum_eq_zero_iff_of_nonneg
        (s := (Finset.univ : Finset (Fin U.length)))
        (f := fun r => (U[r.val]'r.isLt).2)
        (fun r _ => hAllY_nonneg r)).mp hSumCoords.2
      have hAllX_pos : ∀ r : Fin U.length, 0 < (U[r.val]'r.isLt).1 := by
        intro r
        have hy0 : (U[r.val]'r.isLt).2 = 0 := hAllY0 r (Finset.mem_univ r)
        rcases hAllUp r with hy_pos | ⟨_, hx_pos⟩
        · rw [huPt_val, hy0] at hy_pos; linarith
        · exact hx_pos
      have hSumX_pos : 0 < ∑ r : Fin U.length, (U[r.val]'r.isLt).1 :=
        Finset.sum_pos (fun r _ => hAllX_pos r) ⟨idx0, Finset.mem_univ idx0⟩
      linarith [hSumCoords.1]

    let nextIdx : Fin U.length → Fin U.length := fun j =>
      ⟨(j.val + 1) % U.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

    have hNextNe : ∀ j : Fin U.length, nextIdx j ≠ j := by
      intro j hEq
      have hv : (j.val + 1) % U.length = j.val := congrArg Fin.val hEq
      by_cases hlt : j.val + 1 < U.length
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have hj_eq : j.val + 1 = U.length := by omega
        rw [hj_eq, Nat.mod_self] at hv; omega

    have hDetPos : ∀ j : Fin U.length, 0 < det2D (uPt j).1 (uPt (nextIdx j)).1 := by
      intro j
      by_contra hle0
      push_neg at hle0
      let neg_j : RayPt := ⟨-(uPt j).1, neg_ne_zero.mpr (uPt j).2⟩
      have hAllLe0 : ∀ r : Fin U.length, det2D (uPt j).1 (uPt r).1 ≤ 0 := by
        by_cases hlt : j.val + 1 < U.length
        · have hnext_val : (nextIdx j).val = j.val + 1 := Nat.mod_eq_of_lt hlt
          have hccw_jj : CcwRel (uPt j) (uPt (nextIdx j)) :=
            (hOrderIff j (nextIdx j)).mpr (by rw [hnext_val]; omega)
          have hSplit_jj : IsUpper (uPt j).1 ∧ ¬ IsUpper (uPt (nextIdx j)).1 := by
            rcases hccw_jj with h | ⟨hiff, hge0⟩
            · exact h
            · exfalso
              have hdet0 : det2D (uPt j).1 (uPt (nextIdx j)).1 = 0 := by linarith
              obtain ⟨lam, hlam, hEqLam⟩ := hSameRayExists _ _ (uPt j).2 (uPt (nextIdx j)).2 hiff hdet0
              have hj_mem : U[j.val]'j.isLt ∈ U_raw := hPerm.subset (List.getElem_mem _)
              have hjn_mem : U[(nextIdx j).val]'(nextIdx j).isLt ∈ U_raw := hPerm.subset (List.getElem_mem _)
              have hValEq := hRayUnique _ hj_mem _ hjn_mem lam hlam hEqLam
              exact hNextNe j (Fin.ext ((hNodupU.getElem_inj_iff).mp hValEq)).symm
          have hNegNotUp' : ¬ IsUpper neg_j.1 := by
            rw [show neg_j.1 = -(uPt j).1 from rfl, hUpperNeg _ (uPt j).2]
            exact not_not.mpr hSplit_jj.1
          have hCcwNegNext : CcwRel neg_j (uPt (nextIdx j)) := by
            refine Or.inr ⟨⟨fun h => absurd h hNegNotUp', fun h => absurd h hSplit_jj.2⟩, ?_⟩
            change 0 ≤ det2D (-(uPt j).1) (uPt (nextIdx j)).1
            dsimp [det2D] at hle0 ⊢; linarith
          intro r
          by_cases hrj : r.val ≤ j.val
          · have hccw_rj : CcwRel (uPt r) (uPt j) := (hOrderIff r j).mpr hrj
            rcases hccw_rj with ⟨_, hnj⟩ | ⟨_, hge⟩
            · exact absurd hSplit_jj.1 hnj
            · rw [hDetSkew] at hge; linarith
          · have hjnext_le : (nextIdx j).val ≤ r.val := by rw [hnext_val]; omega
            have hccw_nr : CcwRel (uPt (nextIdx j)) (uPt r) := (hOrderIff (nextIdx j) r).mpr hjnext_le
            have hccw_negr : CcwRel neg_j (uPt r) := IsTrans.trans _ _ _ hCcwNegNext hccw_nr
            rcases hccw_negr with ⟨hup, _⟩ | ⟨_, hge⟩
            · exact absurd hup hNegNotUp'
            · change 0 ≤ det2D (-(uPt j).1) (uPt r).1 at hge
              dsimp [det2D] at hge ⊢; linarith
        · have hj_last : j = idxLast := Fin.ext (by dsimp [idxLast]; omega)
          have hnext_0 : nextIdx j = idx0 := by
            ext; dsimp [nextIdx, idx0]
            have : j.val + 1 = U.length := by omega
            rw [this, Nat.mod_self]
          have hj_notUp : ¬ IsUpper (uPt j).1 := hj_last ▸ hNotUpperLast
          have hNegUp : IsUpper neg_j.1 := (hUpperNeg (uPt j).1 (uPt j).2).mpr hj_notUp
          have hCcwNeg0 : CcwRel neg_j (uPt idx0) := by
            refine Or.inr ⟨⟨fun _ => hUpper0, fun _ => hNegUp⟩, ?_⟩
            rw [← hnext_0]
            change 0 ≤ det2D (-(uPt j).1) (uPt (nextIdx j)).1
            dsimp [det2D] at hle0 ⊢; linarith
          intro r
          by_cases hr_up : IsUpper (uPt r).1
          · have h0r : CcwRel (uPt idx0) (uPt r) := (hOrderIff idx0 r).mpr (Nat.zero_le _)
            have hnegr : CcwRel neg_j (uPt r) := IsTrans.trans _ _ _ hCcwNeg0 h0r
            rcases hnegr with ⟨_, hnr⟩ | ⟨_, hge⟩
            · exact absurd hr_up hnr
            · change 0 ≤ det2D (-(uPt j).1) (uPt r).1 at hge
              dsimp [det2D] at hge ⊢; linarith
          · have hr_le : r.val ≤ j.val := by rw [hj_last]; dsimp [idxLast]; omega
            have hrj : CcwRel (uPt r) (uPt j) := (hOrderIff r j).mpr hr_le
            rcases hrj with ⟨hup, _⟩ | ⟨_, hge⟩
            · exact absurd hup hr_up
            · rw [hDetSkew] at hge; linarith
      have hSumDet : ∑ r : Fin U.length, (-det2D (uPt j).1 (uPt r).1) = 0 := by
        have hLin : ∀ (S : Finset (Fin U.length)),
            ∑ r ∈ S, (-det2D (uPt j).1 (uPt r).1) =
              -(uPt j).1.1 * (∑ r ∈ S, (U[r.val]'r.isLt).2) +
              (uPt j).1.2 * (∑ r ∈ S, (U[r.val]'r.isLt).1) := by
          intro S
          induction S using Finset.cons_induction with
          | empty => simp
          | cons r s hrs ih =>
            rw [Finset.sum_cons, Finset.sum_cons, Finset.sum_cons, ih]
            dsimp [det2D, uPt]
            ring
        rw [hLin Finset.univ, hSumCoords.1, hSumCoords.2]; ring
      have hAllDet0 := (Finset.sum_eq_zero_iff_of_nonneg
        (s := (Finset.univ : Finset (Fin U.length)))
        (f := fun r => -det2D (uPt j).1 (uPt r).1)
        (fun r _ => by linarith [hAllLe0 r])).mp hSumDet
      have hHullDet0 : ∀ w ∈ C, det2D (uPt j).1 w = 0 := by
        refine convexHull_min ?_ ?_
        · intro u hu
          rw [← hSetEqU] at hu
          obtain ⟨r_val, hr_lt, rfl⟩ := List.mem_iff_getElem.mp hu
          have hz := hAllDet0 ⟨r_val, hr_lt⟩ (Finset.mem_univ _)
          exact neg_eq_zero.mp hz
        · intro x hx y hy a b _ _ _
          change det2D (uPt j).1 (a • x + b • y) = 0
          have : det2D (uPt j).1 (a • x + b • y) = a * det2D (uPt j).1 x + b * det2D (uPt j).1 y := by
            dsimp [det2D]; ring
          rw [this, hx, hy]; ring
      obtain ⟨v₁, hv₁, v₂, hv₂, hv12_ne⟩ := hSpan
      have hd1 := hHullDet0 v₁ hv₁
      have hd2 := hHullDet0 v₂ hv₂
      have hId2 : ((uPt j).1.1 ^ 2 + (uPt j).1.2 ^ 2) * det2D v₁ v₂ =
          ((uPt j).1.1 * v₁.1 + (uPt j).1.2 * v₁.2) * det2D (uPt j).1 v₂ -
          ((uPt j).1.1 * v₂.1 + (uPt j).1.2 * v₂.2) * det2D (uPt j).1 v₁ := by
        dsimp [det2D]; ring
      rw [hd1, hd2, mul_zero, mul_zero, sub_self] at hId2
      have hNormSqPos : 0 < (uPt j).1.1 ^ 2 + (uPt j).1.2 ^ 2 := by
        by_contra hnp
        have h1 : (uPt j).1.1 = 0 := by nlinarith [sq_nonneg (uPt j).1.1, sq_nonneg (uPt j).1.2]
        have h2 : (uPt j).1.2 = 0 := by nlinarith [sq_nonneg (uPt j).1.1, sq_nonneg (uPt j).1.2]
        exact (uPt j).2 (Prod.ext h1 h2)
      rcases mul_eq_zero.mp hId2 with h0 | h0
      · linarith
      · exact hv12_ne h0

    have hUpperCombo : ∀ x y : ℝ × ℝ, IsUpper x → IsUpper y →
        ∀ c₁ c₂ : ℝ, 0 ≤ c₁ → 0 ≤ c₂ → (c₁ ≠ 0 ∨ c₂ ≠ 0) → IsUpper (c₁ • x + c₂ • y) := by
      intro x y hx hy c₁ c₂ hc₁ hc₂ hnz
      have hx2 : 0 ≤ x.2 := hUpperNonneg x hx
      have hy2 : 0 ≤ y.2 := hUpperNonneg y hy
      have hw2 : 0 ≤ (c₁ • x + c₂ • y).2 := by dsimp; positivity
      rcases lt_or_eq_of_le hw2 with hw2_pos | hw2_eq
      · exact Or.inl hw2_pos
      · right
        refine ⟨hw2_eq.symm, ?_⟩
        dsimp at hw2_eq ⊢
        rcases hnz with hc₁_nz | hc₂_nz
        · have hc₁_pos : 0 < c₁ := lt_of_le_of_ne hc₁ hc₁_nz.symm
          have hx2_0 : x.2 = 0 := by nlinarith
          have hx1_pos : 0 < x.1 := by
            rcases hx with h | ⟨_, h⟩
            · linarith
            · exact h
          by_cases hc₂_0 : c₂ = 0
          · rw [hc₂_0]; nlinarith
          · have hc₂_pos : 0 < c₂ := lt_of_le_of_ne hc₂ (Ne.symm hc₂_0)
            have hy2_0 : y.2 = 0 := by nlinarith
            have hy1_pos : 0 < y.1 := by
              rcases hy with h | ⟨_, h⟩
              · linarith
              · exact h
            nlinarith
        · have hc₂_pos : 0 < c₂ := lt_of_le_of_ne hc₂ hc₂_nz.symm
          have hy2_0 : y.2 = 0 := by nlinarith
          have hy1_pos : 0 < y.1 := by
            rcases hy with h | ⟨_, h⟩
            · linarith
            · exact h
          by_cases hc₁_0 : c₁ = 0
          · rw [hc₁_0]; nlinarith
          · have hc₁_pos : 0 < c₁ := lt_of_le_of_ne hc₁ (Ne.symm hc₁_0)
            have hx2_0 : x.2 = 0 := by nlinarith
            have hx1_pos : 0 < x.1 := by
              rcases hx with h | ⟨_, h⟩
              · linarith
              · exact h
            nlinarith

    have hCramer2D : ∀ (u v w : ℝ × ℝ), det2D u v ≠ 0 →
        w = (det2D w v / det2D u v) • u + (det2D u w / det2D u v) • v := by
      intro u v w hD
      ext
      · change w.1 = (det2D w v / det2D u v) * u.1 + (det2D u w / det2D u v) * v.1
        symm
        calc (det2D w v / det2D u v) * u.1 + (det2D u w / det2D u v) * v.1
            = (det2D w v * u.1 + det2D u w * v.1) / det2D u v := by ring
          _ = (w.1 * det2D u v) / det2D u v := by congr 1; dsimp [det2D]; ring
          _ = w.1 := mul_div_cancel_right₀ _ hD
      · change w.2 = (det2D w v / det2D u v) * u.2 + (det2D u w / det2D u v) * v.2
        symm
        calc (det2D w v / det2D u v) * u.2 + (det2D u w / det2D u v) * v.2
            = (det2D w v * u.2 + det2D u w * v.2) / det2D u v := by ring
          _ = (w.2 * det2D u v) / det2D u v := by congr 1; dsimp [det2D]; ring
          _ = w.2 := mul_div_cancel_right₀ _ hD

    have hSectorIff_lt : ∀ (j : Fin U.length) (hlt : j.val + 1 < U.length) (w : RayPt),
        (0 ≤ det2D (uPt j).1 w.1 ∧ 0 ≤ det2D w.1 (uPt (nextIdx j)).1) ↔
        (CcwRel (uPt j) w ∧ CcwRel w (uPt (nextIdx j))) := by
      intro j hlt w
      have hnext_val : (nextIdx j).val = j.val + 1 := Nat.mod_eq_of_lt hlt
      have hccw_jj : CcwRel (uPt j) (uPt (nextIdx j)) :=
        (hOrderIff j (nextIdx j)).mpr (by rw [hnext_val]; omega)
      have hD_pos : 0 < det2D (uPt j).1 (uPt (nextIdx j)).1 := hDetPos j
      have hD_ne : det2D (uPt j).1 (uPt (nextIdx j)).1 ≠ 0 := ne_of_gt hD_pos
      constructor
      · rintro ⟨hd1, hd2⟩
        let c₁ := det2D w.1 (uPt (nextIdx j)).1 / det2D (uPt j).1 (uPt (nextIdx j)).1
        let c₂ := det2D (uPt j).1 w.1 / det2D (uPt j).1 (uPt (nextIdx j)).1
        have hc₁ : 0 ≤ c₁ := div_nonneg hd2 (le_of_lt hD_pos)
        have hc₂ : 0 ≤ c₂ := div_nonneg hd1 (le_of_lt hD_pos)
        have hw_eq : w.1 = c₁ • (uPt j).1 + c₂ • (uPt (nextIdx j)).1 :=
          hCramer2D _ _ w.1 hD_ne
        have hnz : c₁ ≠ 0 ∨ c₂ ≠ 0 := by
          by_contra hall0; push_neg at hall0
          rw [hall0.1, hall0.2, zero_smul, zero_smul, add_zero] at hw_eq
          exact w.2 hw_eq
        by_cases hup_j : IsUpper (uPt j).1 <;> by_cases hup_n : IsUpper (uPt (nextIdx j)).1
        · have hup_w : IsUpper w.1 := hw_eq ▸ hUpperCombo _ _ hup_j hup_n c₁ c₂ hc₁ hc₂ hnz
          exact ⟨Or.inr ⟨⟨fun _ => hup_w, fun _ => hup_j⟩, hd1⟩,
                 Or.inr ⟨⟨fun _ => hup_n, fun _ => hup_w⟩, hd2⟩⟩
        · by_cases hup_w : IsUpper w.1
          · exact ⟨Or.inr ⟨⟨fun _ => hup_w, fun _ => hup_j⟩, hd1⟩, Or.inl ⟨hup_w, hup_n⟩⟩
          · exact ⟨Or.inl ⟨hup_j, hup_w⟩,
                   Or.inr ⟨⟨fun h => absurd h hup_w, fun h => absurd h hup_n⟩, hd2⟩⟩
        · exfalso
          rcases hccw_jj with ⟨hj_p, _⟩ | ⟨hiff, _⟩
          · exact hup_j hj_p
          · exact hup_j (hiff.mpr hup_n)
        · have hup_neg_j : IsUpper (-(uPt j).1) := (hUpperNeg _ (uPt j).2).mpr hup_j
          have hup_neg_n : IsUpper (-(uPt (nextIdx j)).1) := (hUpperNeg _ (uPt (nextIdx j)).2).mpr hup_n
          have hneg_w_eq : -w.1 = c₁ • (-(uPt j).1) + c₂ • (-(uPt (nextIdx j)).1) := by
            rw [hw_eq]; module
          have hup_neg_w : IsUpper (-w.1) :=
            hneg_w_eq ▸ hUpperCombo _ _ hup_neg_j hup_neg_n c₁ c₂ hc₁ hc₂ hnz
          have hnot_up_w : ¬ IsUpper w.1 := (hUpperNeg w.1 w.2).mp hup_neg_w
          exact ⟨Or.inr ⟨⟨fun h => absurd h hup_j, fun h => absurd h hnot_up_w⟩, hd1⟩,
                 Or.inr ⟨⟨fun h => absurd h hnot_up_w, fun h => absurd h hup_n⟩, hd2⟩⟩
      · rintro ⟨hc1, hc2⟩
        by_cases hup_j : IsUpper (uPt j).1 <;> by_cases hup_n : IsUpper (uPt (nextIdx j)).1
        · have hup_w : IsUpper w.1 := by
            rcases hc2 with ⟨hw_p, _⟩ | ⟨hiff, _⟩
            · exact hw_p
            · exact hiff.mpr hup_n
          have hd1 : 0 ≤ det2D (uPt j).1 w.1 := by
            rcases hc1 with ⟨_, hnw⟩ | ⟨_, h⟩
            · exact absurd hup_w hnw
            · exact h
          have hd2 : 0 ≤ det2D w.1 (uPt (nextIdx j)).1 := by
            rcases hc2 with ⟨_, hnn⟩ | ⟨_, h⟩
            · exact absurd hup_n hnn
            · exact h
          exact ⟨hd1, hd2⟩
        · by_cases hup_w : IsUpper w.1
          · have hd1 : 0 ≤ det2D (uPt j).1 w.1 := by
              rcases hc1 with ⟨_, hnw⟩ | ⟨_, h⟩
              · exact absurd hup_w hnw
              · exact h
            let neg_n : RayPt := ⟨-(uPt (nextIdx j)).1, neg_ne_zero.mpr (uPt (nextIdx j)).2⟩
            have hup_negn : IsUpper neg_n.1 := (hUpperNeg _ (uPt (nextIdx j)).2).mpr hup_n
            have hCcw_negn_j : CcwRel neg_n (uPt j) := by
              refine Or.inr ⟨⟨fun _ => hup_j, fun _ => hup_negn⟩, ?_⟩
              change 0 ≤ det2D (-(uPt (nextIdx j)).1) (uPt j).1
              dsimp [det2D] at hD_pos ⊢; linarith
            have hCcw_negn_w : CcwRel neg_n w := IsTrans.trans _ _ _ hCcw_negn_j hc1
            have hd2 : 0 ≤ det2D w.1 (uPt (nextIdx j)).1 := by
              rcases hCcw_negn_w with ⟨_, hnw⟩ | ⟨_, h⟩
              · exact absurd hup_w hnw
              · change 0 ≤ det2D (-(uPt (nextIdx j)).1) w.1 at h
                dsimp [det2D] at h ⊢; linarith
            exact ⟨hd1, hd2⟩
          · have hd2 : 0 ≤ det2D w.1 (uPt (nextIdx j)).1 := by
              rcases hc2 with ⟨hwp, _⟩ | ⟨_, h⟩
              · exact absurd hwp hup_w
              · exact h
            let neg_j : RayPt := ⟨-(uPt j).1, neg_ne_zero.mpr (uPt j).2⟩
            have hnot_up_negj : ¬ IsUpper neg_j.1 := by
              change ¬ IsUpper (-(uPt j).1)
              rw [hUpperNeg _ (uPt j).2]; exact not_not.mpr hup_j
            have hCcw_n_negj : CcwRel (uPt (nextIdx j)) neg_j := by
              refine Or.inr ⟨⟨fun h => absurd h hup_n, fun h => absurd h hnot_up_negj⟩, ?_⟩
              change 0 ≤ det2D (uPt (nextIdx j)).1 (-(uPt j).1)
              dsimp [det2D] at hD_pos ⊢; linarith
            have hCcw_w_negj : CcwRel w neg_j := IsTrans.trans _ _ _ hc2 hCcw_n_negj
            have hd1 : 0 ≤ det2D (uPt j).1 w.1 := by
              rcases hCcw_w_negj with ⟨hwp, _⟩ | ⟨_, h⟩
              · exact absurd hwp hup_w
              · change 0 ≤ det2D w.1 (-(uPt j).1) at h
                dsimp [det2D] at h ⊢; linarith
            exact ⟨hd1, hd2⟩
        · exfalso
          rcases hccw_jj with ⟨hj_p, _⟩ | ⟨hiff, _⟩
          · exact hup_j hj_p
          · exact hup_j (hiff.mpr hup_n)
        · have hnot_up_w : ¬ IsUpper w.1 := by
            rcases hc1 with ⟨hjp, _⟩ | ⟨hiff, _⟩
            · exact absurd hjp hup_j
            · exact fun hw => hup_j (hiff.mpr hw)
          have hd1 : 0 ≤ det2D (uPt j).1 w.1 := by
            rcases hc1 with ⟨hjp, _⟩ | ⟨_, h⟩
            · exact absurd hjp hup_j
            · exact h
          have hd2 : 0 ≤ det2D w.1 (uPt (nextIdx j)).1 := by
            rcases hc2 with ⟨hwp, _⟩ | ⟨_, h⟩
            · exact absurd hwp hnot_up_w
            · exact h
          exact ⟨hd1, hd2⟩

    have hSectorIff_last : ∀ w : RayPt,
        (0 ≤ det2D (uPt idxLast).1 w.1 ∧ 0 ≤ det2D w.1 (uPt idx0).1) ↔
        (CcwRel w (uPt idx0) ∨ CcwRel (uPt idxLast) w) := by
      intro w
      have hnext_0 : nextIdx idxLast = idx0 := by
        ext; dsimp [nextIdx, idxLast, idx0]
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      have hD_pos : 0 < det2D (uPt idxLast).1 (uPt idx0).1 := hnext_0 ▸ hDetPos idxLast
      constructor
      · rintro ⟨hd1, hd2⟩
        by_cases hw : IsUpper w.1
        · exact Or.inl (Or.inr ⟨⟨fun _ => hUpper0, fun _ => hw⟩, hd2⟩)
        · exact Or.inr (Or.inr ⟨⟨fun h => absurd h hNotUpperLast, fun h => absurd h hw⟩, hd1⟩)
      · rintro (hc0 | hcL)
        · have hw_up : IsUpper w.1 := by
            rcases hc0 with ⟨hwp, _⟩ | ⟨hiff, _⟩
            · exact hwp
            · exact hiff.mpr hUpper0
          have hd2 : 0 ≤ det2D w.1 (uPt idx0).1 := by
            rcases hc0 with ⟨_, hn0⟩ | ⟨_, h⟩
            · exact absurd hUpper0 hn0
            · exact h
          let neg_L : RayPt := ⟨-(uPt idxLast).1, neg_ne_zero.mpr (uPt idxLast).2⟩
          have hup_negL : IsUpper neg_L.1 := (hUpperNeg _ (uPt idxLast).2).mpr hNotUpperLast
          have hCcw_0_negL : CcwRel (uPt idx0) neg_L := by
            refine Or.inr ⟨⟨fun _ => hup_negL, fun _ => hUpper0⟩, ?_⟩
            change 0 ≤ det2D (uPt idx0).1 (-(uPt idxLast).1)
            dsimp [det2D] at hD_pos ⊢; linarith
          have hCcw_w_negL : CcwRel w neg_L := IsTrans.trans _ _ _ hc0 hCcw_0_negL
          have hd1 : 0 ≤ det2D (uPt idxLast).1 w.1 := by
            rcases hCcw_w_negL with ⟨_, hnl⟩ | ⟨_, h⟩
            · exact absurd hup_negL hnl
            · change 0 ≤ det2D w.1 (-(uPt idxLast).1) at h
              dsimp [det2D] at h ⊢; linarith
          exact ⟨hd1, hd2⟩
        · have hw_notUp : ¬ IsUpper w.1 := by
            rcases hcL with ⟨hlp, _⟩ | ⟨hiff, _⟩
            · exact absurd hlp hNotUpperLast
            · exact fun hw => hNotUpperLast (hiff.mpr hw)
          have hd1 : 0 ≤ det2D (uPt idxLast).1 w.1 := by
            rcases hcL with ⟨hlp, _⟩ | ⟨_, h⟩
            · exact absurd hlp hNotUpperLast
            · exact h
          let neg_0 : RayPt := ⟨-(uPt idx0).1, neg_ne_zero.mpr (uPt idx0).2⟩
          have hnot_up_neg0 : ¬ IsUpper neg_0.1 := by
            change ¬ IsUpper (-(uPt idx0).1)
            rw [hUpperNeg _ (uPt idx0).2]; exact not_not.mpr hUpper0
          have hCcw_neg0_L : CcwRel neg_0 (uPt idxLast) := by
            refine Or.inr ⟨⟨fun h => absurd h hnot_up_neg0, fun h => absurd h hNotUpperLast⟩, ?_⟩
            change 0 ≤ det2D (-(uPt idx0).1) (uPt idxLast).1
            dsimp [det2D] at hD_pos ⊢; linarith
          have hCcw_neg0_w : CcwRel neg_0 w := IsTrans.trans _ _ _ hCcw_neg0_L hcL
          have hd2 : 0 ≤ det2D w.1 (uPt idx0).1 := by
            rcases hCcw_neg0_w with ⟨h0p, _⟩ | ⟨_, h⟩
            · exact absurd h0p hnot_up_neg0
            · change 0 ≤ det2D (-(uPt idx0).1) w.1 at h
              dsimp [det2D] at h ⊢; linarith
          exact ⟨hd1, hd2⟩

    have hNotSame_i : ∀ (i : Fin U.length) (w : RayPt),
        0 < det2D (uPt i).1 w.1 → ¬ (CcwRel (uPt i) w ∧ CcwRel w (uPt i)) := by
      intro i w hd1 ⟨hc1, hc2⟩
      have hiff : IsUpper (uPt i).1 ↔ IsUpper w.1 := by
        rcases hc1 with ⟨hp, hnq⟩ | ⟨hiff1, _⟩
        · rcases hc2 with ⟨hq, _⟩ | ⟨hiff2, _⟩
          · exact absurd hq hnq
          · exact hiff2.symm
        · exact hiff1
      rcases hc2 with ⟨hq, hnp⟩ | ⟨_, hge⟩
      · exact absurd (hiff.mpr hq) hnp
      · rw [hDetSkew] at hge; linarith

    have hNotSame_n : ∀ (i : Fin U.length) (w : RayPt),
        0 < det2D w.1 (uPt (nextIdx i)).1 →
        ¬ (CcwRel (uPt (nextIdx i)) w ∧ CcwRel w (uPt (nextIdx i))) := by
      intro i w hd2 ⟨hc1, hc2⟩
      have hiff : IsUpper (uPt (nextIdx i)).1 ↔ IsUpper w.1 := by
        rcases hc1 with ⟨hp, hnq⟩ | ⟨hiff1, _⟩
        · rcases hc2 with ⟨hq, _⟩ | ⟨hiff2, _⟩
          · exact absurd hq hnq
          · exact hiff2.symm
        · exact hiff1
      rcases hc1 with ⟨hp, hnq⟩ | ⟨_, hge⟩
      · exact absurd (hiff.mp hp) hnq
      · rw [hDetSkew] at hge; linarith

    have hNextLast0 : nextIdx idxLast = idx0 := by
      ext; dsimp [nextIdx, idxLast, idx0]
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]

    have hOpenDisjClosed : ∀ (i j : Fin U.length), i ≠ j → ∀ (w : RayPt),
        0 < det2D (uPt i).1 w.1 → 0 < det2D w.1 (uPt (nextIdx i)).1 →
        0 ≤ det2D (uPt j).1 w.1 → 0 ≤ det2D w.1 (uPt (nextIdx j)).1 → False := by
      intro i j hij w hd1_i hd2_i hd1_j hd2_j
      by_cases hi_lt : i.val + 1 < U.length
      · obtain ⟨hc1_i, hc2_i⟩ := (hSectorIff_lt i hi_lt w).mp ⟨le_of_lt hd1_i, le_of_lt hd2_i⟩
        have hn_wi : ¬ CcwRel w (uPt i) := fun h => hNotSame_i i w hd1_i ⟨hc1_i, h⟩
        have hn_niw : ¬ CcwRel (uPt (nextIdx i)) w := fun h => hNotSame_n i w hd2_i ⟨h, hc2_i⟩
        have hni_val : (nextIdx i).val = i.val + 1 := Nat.mod_eq_of_lt hi_lt
        by_cases hj_lt : j.val + 1 < U.length
        · obtain ⟨hc1_j, hc2_j⟩ := (hSectorIff_lt j hj_lt w).mp ⟨hd1_j, hd2_j⟩
          have hnj_val : (nextIdx j).val = j.val + 1 := Nat.mod_eq_of_lt hj_lt
          have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
          by_cases hji : j.val < i.val
          · have hle : (nextIdx j).val ≤ i.val := by rw [hnj_val]; omega
            exact hn_wi (IsTrans.trans _ _ _ hc2_j ((hOrderIff (nextIdx j) i).mpr hle))
          · have hle : (nextIdx i).val ≤ j.val := by rw [hni_val]; omega
            exact hn_niw (IsTrans.trans _ _ _ ((hOrderIff (nextIdx i) j).mpr hle) hc1_j)
        · have hj_last : j = idxLast := Fin.ext (by dsimp [idxLast]; omega)
          rw [hj_last] at hd1_j hd2_j
          rw [hNextLast0] at hd2_j
          rcases (hSectorIff_last w).mp ⟨hd1_j, hd2_j⟩ with hc_w0 | hc_Lw
          · exact hn_wi (IsTrans.trans _ _ _ hc_w0 ((hOrderIff idx0 i).mpr (Nat.zero_le _)))
          · have hle : (nextIdx i).val ≤ idxLast.val := by dsimp [idxLast]; omega
            exact hn_niw (IsTrans.trans _ _ _ ((hOrderIff (nextIdx i) idxLast).mpr hle) hc_Lw)
      · have hi_last : i = idxLast := Fin.ext (by dsimp [idxLast]; omega)
        have hj_lt : j.val + 1 < U.length := by
          by_contra hnj_lt
          have hj_last : j = idxLast := Fin.ext (by dsimp [idxLast]; omega)
          exact hij (hi_last.trans hj_last.symm)
        obtain ⟨hc1_j, hc2_j⟩ := (hSectorIff_lt j hj_lt w).mp ⟨hd1_j, hd2_j⟩
        have hc_0w : CcwRel (uPt idx0) w :=
          IsTrans.trans _ _ _ ((hOrderIff idx0 j).mpr (Nat.zero_le _)) hc1_j
        have hc_wL : CcwRel w (uPt idxLast) :=
          IsTrans.trans _ _ _ hc2_j
            ((hOrderIff (nextIdx j) idxLast).mpr (by dsimp [idxLast]; omega))
        have hd1_L : 0 < det2D (uPt idxLast).1 w.1 := hi_last ▸ hd1_i
        have hd2_L : 0 < det2D w.1 (uPt (nextIdx idxLast)).1 := hi_last ▸ hd2_i
        have hd2_0 : 0 < det2D w.1 (uPt idx0).1 := hNextLast0 ▸ hd2_L
        rcases (hSectorIff_last w).mp ⟨le_of_lt hd1_L, le_of_lt hd2_0⟩ with hc_w0 | hc_Lw
        · exact hNotSame_n idxLast w hd2_L ⟨hNextLast0 ▸ hc_0w, hNextLast0 ▸ hc_w0⟩
        · exact hNotSame_i idxLast w hd1_L ⟨hc_Lw, hc_wL⟩

    have hCoverRay : ∀ w : RayPt, ∃ j : Fin U.length,
        0 ≤ det2D (uPt j).1 w.1 ∧ 0 ≤ det2D w.1 (uPt (nextIdx j)).1 := by
      intro w
      by_cases hWrap : CcwRel w (uPt idx0) ∨ CcwRel (uPt idxLast) w
      · refine ⟨idxLast, ?_⟩
        rw [hNextLast0]
        exact (hSectorIff_last w).mpr hWrap
      · push_neg at hWrap
        rcases hWrap with ⟨hn_w0, hn_Lw⟩
        have hc_0w : CcwRel (uPt idx0) w := by
          rcases Std.Total.total (r := CcwRel) (uPt idx0) w with h | h
          · exact h
          · exact absurd h hn_w0
        let S_le : Finset (Fin U.length) :=
          Finset.univ.filter (fun i => decide (CcwRel (uPt i) w))
        have h0_mem : idx0 ∈ S_le := by
          simp [S_le, hc_0w]
        obtain ⟨j, hj_mem, hj_max⟩ := Finset.exists_max_image S_le Fin.val ⟨idx0, h0_mem⟩
        have hc_jw : CcwRel (uPt j) w := by
          have := (Finset.mem_filter.mp hj_mem).2
          simpa using this
        have hj_ne_L : j ≠ idxLast := by
          intro heq; subst heq; exact hn_Lw hc_jw
        have hj_lt : j.val + 1 < U.length := by
          have : j.val ≠ U.length - 1 := fun h => hj_ne_L (Fin.ext h)
          omega
        have hn_njw : ¬ CcwRel (uPt (nextIdx j)) w := by
          intro hc_njw
          have hmem_nj : nextIdx j ∈ S_le := by simp [S_le, hc_njw]
          have hle := hj_max (nextIdx j) hmem_nj
          have hnj_val : (nextIdx j).val = j.val + 1 := Nat.mod_eq_of_lt hj_lt
          omega
        have hc_wnj : CcwRel w (uPt (nextIdx j)) := by
          rcases Std.Total.total (r := CcwRel) w (uPt (nextIdx j)) with h | h
          · exact h
          · exact absurd h hn_njw
        exact ⟨j, (hSectorIff_lt j hj_lt w).mpr ⟨hc_jw, hc_wnj⟩⟩

    have hStrictOffEdge : ∀ (j r : Fin U.length), r ≠ j → r ≠ nextIdx j →
        det2D (uPt r).1 (uPt (nextIdx j)).1 + det2D (uPt j).1 (uPt r).1 <
          det2D (uPt j).1 (uPt (nextIdx j)).1 := by
      intro j r hrj hrn
      let D_j := det2D (uPt j).1 (uPt (nextIdx j)).1
      have hDj_pos : 0 < D_j := hDetPos j
      have hDj_ne : D_j ≠ 0 := ne_of_gt hDj_pos
      let c₁ := det2D (uPt r).1 (uPt (nextIdx j)).1 / D_j
      let c₂ := det2D (uPt j).1 (uPt r).1 / D_j
      have hur_eq : (uPt r).1 = c₁ • (uPt j).1 + c₂ • (uPt (nextIdx j)).1 :=
        hCramer2D _ _ (uPt r).1 hDj_ne
      suffices hc_lt : c₁ + c₂ < 1 by
        have hsum : c₁ + c₂ =
            (det2D (uPt r).1 (uPt (nextIdx j)).1 + det2D (uPt j).1 (uPt r).1) / D_j := by
          dsimp [c₁, c₂]; ring
        rw [hsum, div_lt_one hDj_pos] at hc_lt
        exact hc_lt
      by_contra hc_ge
      push_neg at hc_ge
      have hr_mem : U[r.val]'r.isLt ∈ U_raw := hPerm.subset (List.getElem_mem _)
      have hj_mem : U[j.val]'j.isLt ∈ U_raw := hPerm.subset (List.getElem_mem _)
      have hjn_mem : U[(nextIdx j).val]'(nextIdx j).isLt ∈ U_raw := hPerm.subset (List.getElem_mem _)
      by_cases hc₁_neg : c₁ < 0
      · have hc₂_gt1 : 1 < c₂ := by linarith
        have hc₂_pos : 0 < c₂ := by linarith
        let t : ℝ := c₂⁻¹
        have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨inv_pos.mpr hc₂_pos, inv_lt_one_of_one_lt₀ hc₂_gt1⟩
        let α : ℝ := -c₁ / (c₂ - 1)
        have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
        have hα1 : α ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        let z_star : ℝ × ℝ := α • (uPt j).1
        have hz_mem : z_star ∈ C := by
          have hseg : z_star ∈ segment ℝ ((0 : ℝ), (0 : ℝ)) (uPt j).1 :=
            ⟨1 - α, α, by linarith, hα0, by ring, by simp [z_star]⟩
          exact (convex_convexHull ℝ _).segment_subset hZeroMemC
            (subset_convexHull ℝ _ hj_mem) hseg
        have hComb : (uPt (nextIdx j)).1 = (1 - t) • z_star + t • (uPt r).1 := by
          dsimp [z_star, t, α]
          rw [hur_eq]
          have hcoeff1 : (1 - c₂⁻¹) * (-c₁ / (c₂ - 1)) + c₂⁻¹ * c₁ = 0 := by
            have hc₂1 : c₂ - 1 ≠ 0 := by linarith
            field_simp [ne_of_gt hc₂_pos, hc₂1]; ring
          have hcoeff2 : c₂⁻¹ * c₂ = 1 := inv_mul_cancel₀ (ne_of_gt hc₂_pos)
          calc (uPt (nextIdx j)).1
              = (0 : ℝ) • (uPt j).1 + (1 : ℝ) • (uPt (nextIdx j)).1 := by simp
            _ = ((1 - c₂⁻¹) * (-c₁ / (c₂ - 1)) + c₂⁻¹ * c₁) • (uPt j).1 +
                (c₂⁻¹ * c₂) • (uPt (nextIdx j)).1 := by rw [hcoeff1, hcoeff2]
            _ = (1 - c₂⁻¹) • ((-c₁ / (c₂ - 1)) • (uPt j).1) +
                c₂⁻¹ • (c₁ • (uPt j).1 + c₂ • (uPt (nextIdx j)).1) := by module
        have hEq_zr : z_star = (uPt r).1 :=
          hExt _ hjn_mem z_star hz_mem (uPt r).1 (subset_convexHull ℝ _ hr_mem) t ht_Ioo hComb
        have hEq_nr : (uPt (nextIdx j)).1 = (uPt r).1 := by
          rw [hComb, hEq_zr]; module
        exact hrn (Fin.ext ((hNodupU.getElem_inj_iff).mp hEq_nr.symm))
      · push_neg at hc₁_neg
        by_cases hc₂_neg : c₂ < 0
        · have hc₁_gt1 : 1 < c₁ := by linarith
          have hc₁_pos : 0 < c₁ := by linarith
          let t : ℝ := c₁⁻¹
          have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨inv_pos.mpr hc₁_pos, inv_lt_one_of_one_lt₀ hc₁_gt1⟩
          let α : ℝ := -c₂ / (c₁ - 1)
          have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
          have hα1 : α ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          let z_star : ℝ × ℝ := α • (uPt (nextIdx j)).1
          have hz_mem : z_star ∈ C := by
            have hseg : z_star ∈ segment ℝ ((0 : ℝ), (0 : ℝ)) (uPt (nextIdx j)).1 :=
              ⟨1 - α, α, by linarith, hα0, by ring, by simp [z_star]⟩
            exact (convex_convexHull ℝ _).segment_subset hZeroMemC
              (subset_convexHull ℝ _ hjn_mem) hseg
          have hComb : (uPt j).1 = (1 - t) • z_star + t • (uPt r).1 := by
            dsimp [z_star, t, α]
            rw [hur_eq]
            have hcoeff2 : (1 - c₁⁻¹) * (-c₂ / (c₁ - 1)) + c₁⁻¹ * c₂ = 0 := by
              have hc₁1 : c₁ - 1 ≠ 0 := by linarith
              field_simp [ne_of_gt hc₁_pos, hc₁1]; ring
            have hcoeff1 : c₁⁻¹ * c₁ = 1 := inv_mul_cancel₀ (ne_of_gt hc₁_pos)
            calc (uPt j).1
                = (1 : ℝ) • (uPt j).1 + (0 : ℝ) • (uPt (nextIdx j)).1 := by simp
              _ = (c₁⁻¹ * c₁) • (uPt j).1 +
                  ((1 - c₁⁻¹) * (-c₂ / (c₁ - 1)) + c₁⁻¹ * c₂) • (uPt (nextIdx j)).1 := by
                    rw [hcoeff1, hcoeff2]
              _ = (1 - c₁⁻¹) • ((-c₂ / (c₁ - 1)) • (uPt (nextIdx j)).1) +
                  c₁⁻¹ • (c₁ • (uPt j).1 + c₂ • (uPt (nextIdx j)).1) := by module
          have hEq_zr : z_star = (uPt r).1 :=
            hExt _ hj_mem z_star hz_mem (uPt r).1 (subset_convexHull ℝ _ hr_mem) t ht_Ioo hComb
          have hEq_jr : (uPt j).1 = (uPt r).1 := by
            rw [hComb, hEq_zr]; module
          exact hrj (Fin.ext ((hNodupU.getElem_inj_iff).mp hEq_jr.symm))
        · push_neg at hc₂_neg
          rcases eq_or_lt_of_le hc₁_neg with hc₁_0 | hc₁_pos
          · rw [← hc₁_0, zero_smul, zero_add] at hur_eq
            have hc₂_pos : 0 < c₂ := by linarith
            have hValEq := hRayUnique _ hjn_mem _ hr_mem c₂ hc₂_pos hur_eq
            exact hrn (Fin.ext ((hNodupU.getElem_inj_iff).mp hValEq.symm))
          · rcases eq_or_lt_of_le hc₂_neg with hc₂_0 | hc₂_pos
            · rw [← hc₂_0, zero_smul, add_zero] at hur_eq
              have hValEq := hRayUnique _ hj_mem _ hr_mem c₁ hc₁_pos hur_eq
              exact hrj (Fin.ext ((hNodupU.getElem_inj_iff).mp hValEq.symm))
            · have hd1_pos : 0 < det2D (uPt j).1 (uPt r).1 := by
                have : c₂ * D_j = det2D (uPt j).1 (uPt r).1 := div_mul_cancel₀ _ hDj_ne
                nlinarith
              have hd2_pos : 0 < det2D (uPt r).1 (uPt (nextIdx j)).1 := by
                have : c₁ * D_j = det2D (uPt r).1 (uPt (nextIdx j)).1 := div_mul_cancel₀ _ hDj_ne
                nlinarith
              have hd1_r : 0 ≤ det2D (uPt r).1 (uPt r).1 := by dsimp [det2D]; linarith
              have hd2_r : 0 ≤ det2D (uPt r).1 (uPt (nextIdx r)).1 := le_of_lt (hDetPos r)
              exact hOpenDisjClosed j r hrj.symm (uPt r) hd1_pos hd2_pos hd1_r hd2_r

    have hHullWeightsU : ∀ w ∈ convexHull ℝ {u : ℝ × ℝ | u ∈ U},
        ∃ coeff : Fin U.length → ℝ,
          (∀ r, 0 ≤ coeff r) ∧ (∑ r, coeff r = 1) ∧
          w = ∑ r : Fin U.length, coeff r • (U[r.val]'r.isLt) := by
      refine convexHull_min ?_ ?_
      · intro u hu
        obtain ⟨r₀_val, hr₀_lt, rfl⟩ := List.mem_iff_getElem.mp hu
        let r₀ : Fin U.length := ⟨r₀_val, hr₀_lt⟩
        refine ⟨fun r => if r = r₀ then 1 else 0,
          fun r => by dsimp; split_ifs <;> norm_num,
          by simp,
          ?_⟩
        simp [ite_smul]
        rfl
      · rintro x ⟨c₁, hc₁_0, hc₁_1, rfl⟩ y ⟨c₂, hc₂_0, hc₂_1, rfl⟩ a b ha hb hab
        refine ⟨fun r => a * c₁ r + b * c₂ r,
          fun r => add_nonneg (mul_nonneg ha (hc₁_0 r)) (mul_nonneg hb (hc₂_0 r)),
          by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hc₁_1, hc₂_1, mul_one, hab],
          ?_⟩
        simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]

    have hSupport2D : ∀ j : Fin U.length,
        let u_j := U[j.val]'j.isLt
        let u_next := U[(j.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
        ∀ w ∈ convexHull ℝ {u : ℝ × ℝ | u ∈ U},
          det2D w u_next + det2D u_j w ≤ det2D u_j u_next ∧
          (det2D w u_next + det2D u_j w = det2D u_j u_next ↔ w ∈ segment ℝ u_j u_next) := by
      intro j u_j u_next w hw
      let f_j : ℝ × ℝ → ℝ := fun z => det2D z u_next + det2D u_j z
      let D_j : ℝ := det2D u_j u_next
      have hf_add : ∀ x y, f_j (x + y) = f_j x + f_j y := by
        intro x y; dsimp [f_j, det2D]; ring
      have hf_smul : ∀ (a : ℝ) x, f_j (a • x) = a * f_j x := by
        intro a x; dsimp [f_j, det2D]; ring
      have hf_sum : ∀ (S : Finset (Fin U.length)) (g_fn : Fin U.length → ℝ × ℝ),
          f_j (∑ r ∈ S, g_fn r) = ∑ r ∈ S, f_j (g_fn r) := by
        intro S g_fn
        induction S using Finset.cons_induction with
        | empty => dsimp [f_j, det2D]; simp
        | cons r s hrs ih => rw [Finset.sum_cons, Finset.sum_cons, hf_add, ih]
      have hf_uj : f_j u_j = D_j := by dsimp [f_j, D_j, det2D]; ring
      have hf_un : f_j u_next = D_j := by dsimp [f_j, D_j, det2D]; ring
      have hf_le_vert : ∀ r : Fin U.length, f_j (U[r.val]'r.isLt) ≤ D_j := by
        intro r
        by_cases hrj : r = j
        · subst hrj; exact le_of_eq hf_uj
        · by_cases hrn : r = nextIdx j
          · have : U[r.val]'r.isLt = u_next := by rw [hrn]
            rw [this, hf_un]
          · exact le_of_lt (hStrictOffEdge j r hrj hrn)
      obtain ⟨coeff, hcoeff_0, hcoeff_1, hw_sum⟩ := hHullWeightsU w hw
      have hfw_eq : f_j w = ∑ r : Fin U.length, coeff r * f_j (U[r.val]'r.isLt) := by
        rw [hw_sum, hf_sum]
        refine Finset.sum_congr rfl fun r _ => hf_smul _ _
      have hDiffSum : D_j - f_j w =
          ∑ r : Fin U.length, coeff r * (D_j - f_j (U[r.val]'r.isLt)) := by
        have hDj_sum : D_j = ∑ r : Fin U.length, coeff r * D_j := by
          rw [← Finset.sum_mul, hcoeff_1, one_mul]
        calc D_j - f_j w
            = (∑ r : Fin U.length, coeff r * D_j) -
              (∑ r : Fin U.length, coeff r * f_j (U[r.val]'r.isLt)) := by rw [← hDj_sum, hfw_eq]
          _ = ∑ r : Fin U.length, coeff r * (D_j - f_j (U[r.val]'r.isLt)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun r _ => by ring
      have hTermNonneg : ∀ r : Fin U.length, 0 ≤ coeff r * (D_j - f_j (U[r.val]'r.isLt)) :=
        fun r => mul_nonneg (hcoeff_0 r) (sub_nonneg.mpr (hf_le_vert r))
      have hDiffNonneg : 0 ≤ D_j - f_j w := by
        rw [hDiffSum]
        exact Finset.sum_nonneg (fun r _ => hTermNonneg r)
      refine ⟨by linarith, ?_⟩
      constructor
      · intro hEq
        have hSumZ : ∑ r : Fin U.length, coeff r * (D_j - f_j (U[r.val]'r.isLt)) = 0 := by
          linarith [hDiffSum]
        have hAllTermZ := (Finset.sum_eq_zero_iff_of_nonneg
          (s := (Finset.univ : Finset (Fin U.length)))
          (f := fun r => coeff r * (D_j - f_j (U[r.val]'r.isLt)))
          (fun r _ => hTermNonneg r)).mp hSumZ
        have hCoeffZeroOff : ∀ r : Fin U.length, r ≠ j → r ≠ nextIdx j → coeff r = 0 := by
          intro r hrj hrn
          have htz := hAllTermZ r (Finset.mem_univ r)
          have hlt := hStrictOffEdge j r hrj hrn
          rcases mul_eq_zero.mp htz with hc0 | hd0
          · exact hc0
          · exfalso; dsimp [D_j, f_j, u_j, u_next] at hd0; linarith
        have hjn_ne : j ≠ nextIdx j := (hNextNe j).symm
        let pairSet : Finset (Fin U.length) := {j, nextIdx j}
        have hSum1Pair : coeff j + coeff (nextIdx j) = 1 := by
          have hsub : ∑ r ∈ pairSet, coeff r = ∑ r : Fin U.length, coeff r := by
            refine Finset.sum_subset (Finset.subset_univ _) ?_
            intro r _ hr_not
            simp only [pairSet, Finset.mem_insert, Finset.mem_singleton, not_or] at hr_not
            exact hCoeffZeroOff r hr_not.1 hr_not.2
          rw [Finset.sum_pair hjn_ne, hcoeff_1] at hsub
          exact hsub
        have hwPair : w = coeff j • u_j + coeff (nextIdx j) • u_next := by
          rw [hw_sum]
          have hsub : ∑ r ∈ pairSet, coeff r • (U[r.val]'r.isLt) =
              ∑ r : Fin U.length, coeff r • (U[r.val]'r.isLt) := by
            refine Finset.sum_subset (Finset.subset_univ _) ?_
            intro r _ hr_not
            simp only [pairSet, Finset.mem_insert, Finset.mem_singleton, not_or] at hr_not
            rw [hCoeffZeroOff r hr_not.1 hr_not.2, zero_smul]
          rw [← hsub, Finset.sum_pair hjn_ne]
        exact ⟨coeff j, coeff (nextIdx j), hcoeff_0 j, hcoeff_0 (nextIdx j), hSum1Pair, hwPair.symm⟩
      · rintro ⟨a, b, ha, hb, hab, rfl⟩
        change f_j (a • u_j + b • u_next) = D_j
        rw [hf_add, hf_smul, hf_smul, hf_uj, hf_un]
        calc a * D_j + b * D_j = (a + b) * D_j := by ring
          _ = D_j := by rw [hab, one_mul]

    have hZeroProd : ((0 : ℝ), (0 : ℝ)) = 0 := rfl

    have hCover2D : convexHull ℝ {u : ℝ × ℝ | u ∈ U} =
        (⋃ j : Fin U.length,
          convexHull ℝ
            ({(0, 0), U[j.val]'j.isLt,
              U[(j.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))} :
                Set (ℝ × ℝ))) := by
      refine Set.Subset.antisymm ?_ ?_
      · intro w hw
        rw [Set.mem_iUnion]
        by_cases hw0 : w = (0, 0)
        · refine ⟨idx0, ?_⟩
          rw [hw0]
          exact subset_convexHull ℝ _ (Set.mem_insert _ _)
        · obtain ⟨j, hd1, hd2⟩ := hCoverRay ⟨w, hw0⟩
          refine ⟨j, ?_⟩
          let D_j := det2D (uPt j).1 (uPt (nextIdx j)).1
          have hDj_pos : 0 < D_j := hDetPos j
          have hDj_ne : D_j ≠ 0 := ne_of_gt hDj_pos
          let c₁ := det2D w (uPt (nextIdx j)).1 / D_j
          let c₂ := det2D (uPt j).1 w / D_j
          have hc₁_0 : 0 ≤ c₁ := div_nonneg hd2 (le_of_lt hDj_pos)
          have hc₂_0 : 0 ≤ c₂ := div_nonneg hd1 (le_of_lt hDj_pos)
          have hSup := (hSupport2D j w hw).1
          have hc_le1 : c₁ + c₂ ≤ 1 := by
            have : c₁ + c₂ = (det2D w (uPt (nextIdx j)).1 + det2D (uPt j).1 w) / D_j := by
              dsimp [c₁, c₂]; ring
            rw [this, div_le_one hDj_pos]
            exact hSup
          have hw_eq := hCramer2D (uPt j).1 (uPt (nextIdx j)).1 w hDj_ne
          rw [hHull3]
          refine ⟨1 - c₁ - c₂, c₁, c₂, by linarith, hc₁_0, hc₂_0, by ring, ?_⟩
          rw [hZeroProd, smul_zero, zero_add]
          exact hw_eq
      · refine Set.iUnion_subset fun j => convexHull_min ?_ (convex_convexHull ℝ _)
        intro x hx
        rcases hx with rfl | rfl | rfl
        · rwa [hSetEqU]
        · exact subset_convexHull ℝ _ (List.getElem_mem _)
        · exact subset_convexHull ℝ _ (List.getElem_mem _)

    have hInter2D : ∀ i j : Fin U.length,
        convexHull ℝ
            ({(0, 0), U[i.val]'i.isLt,
              U[(i.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))} :
                Set (ℝ × ℝ)) ∩
          convexHull ℝ
            ({(0, 0), U[j.val]'j.isLt,
              U[(j.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))} :
                Set (ℝ × ℝ)) =
          convexHull ℝ
            (({(0, 0), U[i.val]'i.isLt,
               U[(i.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))} :
                 Set (ℝ × ℝ)) ∩
             {(0, 0), U[j.val]'j.isLt,
              U[(j.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))}) := by
      intro i j
      let S_i : Set (ℝ × ℝ) := {(0, 0), (uPt i).1, (uPt (nextIdx i)).1}
      let S_j : Set (ℝ × ℝ) := {(0, 0), (uPt j).1, (uPt (nextIdx j)).1}
      change convexHull ℝ S_i ∩ convexHull ℝ S_j = convexHull ℝ (S_i ∩ S_j)
      refine Set.Subset.antisymm ?_
        (Set.subset_inter (convexHull_mono Set.inter_subset_left)
          (convexHull_mono Set.inter_subset_right))
      by_cases hij : i = j
      · subst hij; rw [Set.inter_self, Set.inter_self]
      · rintro w ⟨hwi, hwj⟩
        by_cases hw0 : w = (0, 0)
        · rw [hw0]
          exact subset_convexHull ℝ (S_i ∩ S_j) ⟨Set.mem_insert _ _, Set.mem_insert _ _⟩
        · obtain ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, ha_sum, hw_i⟩ := (hHull3 _ _ _ w).mp hwi
          obtain ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hb_sum, hw_j⟩ := (hHull3 _ _ _ w).mp hwj
          have hSmul0 : ∀ a : ℝ, a • ((0 : ℝ), (0 : ℝ)) = (0, 0) := fun a => by ext <;> simp
          have hZeroAdd : ∀ x : ℝ × ℝ, ((0 : ℝ), (0 : ℝ)) + x = x := fun x => by ext <;> simp
          rw [hSmul0, hZeroAdd] at hw_i hw_j
          have hDi_pos : 0 < det2D (uPt i).1 (uPt (nextIdx i)).1 := hDetPos i
          have hDj_pos : 0 < det2D (uPt j).1 (uPt (nextIdx j)).1 := hDetPos j
          have hd1_i : det2D (uPt i).1 w = a₂ * det2D (uPt i).1 (uPt (nextIdx i)).1 := by
            rw [hw_i]; dsimp [det2D]; ring
          have hd2_i : det2D w (uPt (nextIdx i)).1 = a₁ * det2D (uPt i).1 (uPt (nextIdx i)).1 := by
            rw [hw_i]; dsimp [det2D]; ring
          have hd1_j : det2D (uPt j).1 w = b₂ * det2D (uPt j).1 (uPt (nextIdx j)).1 := by
            rw [hw_j]; dsimp [det2D]; ring
          have hd2_j : det2D w (uPt (nextIdx j)).1 = b₁ * det2D (uPt j).1 (uPt (nextIdx j)).1 := by
            rw [hw_j]; dsimp [det2D]; ring
          have ha_not_both : a₁ = 0 ∨ a₂ = 0 := by
            by_contra hnb; push_neg at hnb
            have ha₁_pos : 0 < a₁ := lt_of_le_of_ne ha₁ hnb.1.symm
            have ha₂_pos : 0 < a₂ := lt_of_le_of_ne ha₂ hnb.2.symm
            exact hOpenDisjClosed i j hij ⟨w, hw0⟩
              (by rw [hd1_i]; exact mul_pos ha₂_pos hDi_pos)
              (by rw [hd2_i]; exact mul_pos ha₁_pos hDi_pos)
              (by rw [hd1_j]; exact mul_nonneg hb₂ (le_of_lt hDj_pos))
              (by rw [hd2_j]; exact mul_nonneg hb₁ (le_of_lt hDj_pos))
          have hb_not_both : b₁ = 0 ∨ b₂ = 0 := by
            by_contra hnb; push_neg at hnb
            have hb₁_pos : 0 < b₁ := lt_of_le_of_ne hb₁ hnb.1.symm
            have hb₂_pos : 0 < b₂ := lt_of_le_of_ne hb₂ hnb.2.symm
            exact hOpenDisjClosed j i (Ne.symm hij) ⟨w, hw0⟩
              (by rw [hd1_j]; exact mul_pos hb₂_pos hDj_pos)
              (by rw [hd2_j]; exact mul_pos hb₁_pos hDj_pos)
              (by rw [hd1_i]; exact mul_nonneg ha₂ (le_of_lt hDi_pos))
              (by rw [hd2_i]; exact mul_nonneg ha₁ (le_of_lt hDi_pos))
          have hExRay_i : ∃ p ∈ S_i, p ∈ U_raw ∧ ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ w = c • p := by
            rcases ha_not_both with rfl | rfl
            · rw [zero_smul, zero_add] at hw_i
              have ha₂_pos : 0 < a₂ := lt_of_le_of_ne ha₂ fun h0 => by
                rw [← h0, zero_smul] at hw_i; exact hw0 hw_i
              exact ⟨(uPt (nextIdx i)).1,
                Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
                hPerm.subset (List.getElem_mem _), a₂, ha₂_pos, by linarith, hw_i⟩
            · rw [zero_smul, add_zero] at hw_i
              have ha₁_pos : 0 < a₁ := lt_of_le_of_ne ha₁ fun h0 => by
                rw [← h0, zero_smul] at hw_i; exact hw0 hw_i
              exact ⟨(uPt i).1, Set.mem_insert_of_mem _ (Set.mem_insert _ _),
                hPerm.subset (List.getElem_mem _), a₁, ha₁_pos, by linarith, hw_i⟩
          have hExRay_j : ∃ q ∈ S_j, q ∈ U_raw ∧ ∃ c' : ℝ, 0 < c' ∧ c' ≤ 1 ∧ w = c' • q := by
            rcases hb_not_both with rfl | rfl
            · rw [zero_smul, zero_add] at hw_j
              have hb₂_pos : 0 < b₂ := lt_of_le_of_ne hb₂ fun h0 => by
                rw [← h0, zero_smul] at hw_j; exact hw0 hw_j
              exact ⟨(uPt (nextIdx j)).1,
                Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
                hPerm.subset (List.getElem_mem _), b₂, hb₂_pos, by linarith, hw_j⟩
            · rw [zero_smul, add_zero] at hw_j
              have hb₁_pos : 0 < b₁ := lt_of_le_of_ne hb₁ fun h0 => by
                rw [← h0, zero_smul] at hw_j; exact hw0 hw_j
              exact ⟨(uPt j).1, Set.mem_insert_of_mem _ (Set.mem_insert _ _),
                hPerm.subset (List.getElem_mem _), b₁, hb₁_pos, by linarith, hw_j⟩
          obtain ⟨p, hp_Si, hp_raw, c, hc_pos, hc_le1, hw_cp⟩ := hExRay_i
          obtain ⟨q, hq_Sj, hq_raw, c', hc'_pos, _, hw_cq⟩ := hExRay_j
          have hqp_smul : q = (c / c') • p := by
            calc q = c'⁻¹ • (c' • q) := by rw [inv_smul_smul₀ (ne_of_gt hc'_pos)]
              _ = c'⁻¹ • (c • p) := by rw [← hw_cq, hw_cp]
              _ = (c / c') • p := by rw [smul_smul, div_eq_inv_mul]
          have hpq_eq : p = q := hRayUnique p hp_raw q hq_raw (c / c') (div_pos hc_pos hc'_pos) hqp_smul
          have hp_inter : p ∈ S_i ∩ S_j := ⟨hp_Si, hpq_eq ▸ hq_Sj⟩
          have h0_inter : ((0 : ℝ), (0 : ℝ)) ∈ S_i ∩ S_j := ⟨Set.mem_insert _ _, Set.mem_insert _ _⟩
          have hseg : w ∈ segment ℝ ((0 : ℝ), (0 : ℝ)) p :=
            ⟨1 - c, c, by linarith, le_of_lt hc_pos, by ring, by simp [hw_cp]⟩
          exact (convex_convexHull ℝ (S_i ∩ S_j)).segment_subset
            (subset_convexHull ℝ _ h0_inter) (subset_convexHull ℝ _ hp_inter) hseg

    exact ⟨U, hPerm, hDetPos, hSupport2D, hCover2D, hInter2D⟩

  intro R_box H g d σ_ori hR hBox hIntNe hNonzero hσ hSliceNe hNoVert
  obtain ⟨b_H, Q_raw, hg_nz, hIntChar, hLen_raw, hNodup_raw, hb_int, hb_g,
    hSum_raw, ⟨y₁, hy₁_PH, y₂, hy₂_PH, hCross_y12⟩, hPH_hull, hQ_props, hCrossAct⟩ :=
    h_s1 R_box H g d hR hBox hIntNe hNonzero hSliceNe hNoVert
  let P_H : Set R3 := {y : R3 | y ∈ polyCellSet H ∧ inner ℝ g y = d}

  obtain ⟨π₂, ι₂, κ, hκ_pos, hπ_b, hι_0, hι_props, hLeftOn, hCross_det2,
    hDetTransfer, hNonCol2⟩ := h_s2 g d σ_ori b_H hg_nz hσ hb_g

  have hInj_ι : Function.Injective ι₂ := fun u₁ u₂ hEq => by
    calc u₁ = π₂ (ι₂ u₁) := (hι_props u₁).2.symm
      _ = π₂ (ι₂ u₂) := by rw [hEq]
      _ = u₂ := (hι_props u₂).2

  let U_raw : List (ℝ × ℝ) := Q_raw.map π₂
  have hLen_Uraw : 3 ≤ U_raw.length := by simpa [U_raw] using hLen_raw
  have hNodup_Uraw : U_raw.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro i j hEq
    have hi : i.val < Q_raw.length := by simpa [U_raw] using i.isLt
    have hj : j.val < Q_raw.length := by simpa [U_raw] using j.isLt
    have hEqπ : π₂ (Q_raw[i.val]'hi) = π₂ (Q_raw[j.val]'hj) := by simpa [U_raw] using hEq
    have hqi_g : inner ℝ g (Q_raw[i.val]'hi) = d := (hQ_props _ (List.getElem_mem _)).1.2
    have hqj_g : inner ℝ g (Q_raw[j.val]'hj) = d := (hQ_props _ (List.getElem_mem _)).1.2
    have hEqQ : Q_raw[i.val]'hi = Q_raw[j.val]'hj := by
      calc Q_raw[i.val]'hi = ι₂ (π₂ (Q_raw[i.val]'hi)) := (hLeftOn _ hqi_g).symm
        _ = ι₂ (π₂ (Q_raw[j.val]'hj)) := by rw [hEqπ]
        _ = Q_raw[j.val]'hj := hLeftOn _ hqj_g
    exact Fin.ext ((hNodup_raw.getElem_inj_iff).mp hEqQ)

  have hπ_linear_sub : ∀ y : R3, π₂ y = π₂.linear (y - b_H) := by
    intro y
    have hy_eq : y = (y -ᵥ b_H) +ᵥ b_H := (vsub_vadd y b_H).symm
    conv_lhs => rw [hy_eq]
    rw [AffineMap.map_vadd, hπ_b, vsub_eq_sub, vadd_eq_add]
    simp

  have hSum_Uraw : U_raw.sum = (0, 0) := by
    have hMapEq : U_raw = (Q_raw.map (fun q => q - b_H)).map π₂.linear := by
      dsimp [U_raw]
      rw [List.map_map]
      refine List.map_congr_left fun q _ => hπ_linear_sub q
    have hLinSum : ∀ L : List R3, (L.map π₂.linear).sum = π₂.linear L.sum := by
      intro L
      induction L with
      | nil => simp
      | cons a as ih => simp [ih]
    rw [hMapEq, hLinSum, hSum_raw, π₂.linear.map_zero]
    rfl

  have hSet_Uraw : {u : ℝ × ℝ | u ∈ U_raw} = π₂ '' {q : R3 | q ∈ Q_raw} := by
    ext u; simp [U_raw]
  have hC_eq_img : convexHull ℝ {u : ℝ × ℝ | u ∈ U_raw} = π₂ '' P_H := by
    rw [hSet_Uraw, ← AffineMap.image_convexHull, ← hPH_hull]

  have hSpan_Uraw : ∃ v₁ ∈ convexHull ℝ {u : ℝ × ℝ | u ∈ U_raw},
      ∃ v₂ ∈ convexHull ℝ {u : ℝ × ℝ | u ∈ U_raw}, det2D v₁ v₂ ≠ 0 := by
    rw [hC_eq_img]
    exact ⟨π₂ y₁, Set.mem_image_of_mem _ hy₁_PH,
           π₂ y₂, Set.mem_image_of_mem _ hy₂_PH,
           hCross_det2 y₁ y₂ hy₁_PH.2 hy₂_PH.2 hCross_y12⟩

  have hExt_Uraw : ∀ u ∈ U_raw,
      ∀ x₁ ∈ convexHull ℝ {w : ℝ × ℝ | w ∈ U_raw},
      ∀ x₂ ∈ convexHull ℝ {w : ℝ × ℝ | w ∈ U_raw},
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, u = (1 - t) • x₁ + t • x₂ → x₁ = x₂ := by
    intro u hu x₁ hx₁ x₂ hx₂ t ht hcomb
    rw [hC_eq_img] at hx₁ hx₂
    rcases List.mem_map.mp hu with ⟨q, hq_raw, rfl⟩
    rcases hx₁ with ⟨z₁, hz₁_PH, rfl⟩
    rcases hx₂ with ⟨z₂, hz₂_PH, rfl⟩
    have hq_g : inner ℝ g q = d := (hQ_props q hq_raw).1.2
    have hι_comb : ∀ (a b : ℝ) (p₁ p₂ : ℝ × ℝ), a + b = 1 →
        ι₂ (a • p₁ + b • p₂) = a • ι₂ p₁ + b • ι₂ p₂ := by
      intro a b p₁ p₂ hab
      have hlin : a • p₁ + b • p₂ = b • (p₂ -ᵥ p₁) +ᵥ p₁ := by
        simp only [vsub_eq_sub, vadd_eq_add]
        have ha_eq : a = 1 - b := by linarith
        rw [ha_eq]; module
      rw [hlin, AffineMap.map_vadd, LinearMap.map_smul, AffineMap.linearMap_vsub]
      simp only [vsub_eq_sub, vadd_eq_add]
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]; module
    have hq_comb : q = (1 - t) • z₁ + t • z₂ := by
      calc q = ι₂ (π₂ q) := (hLeftOn q hq_g).symm
        _ = ι₂ ((1 - t) • π₂ z₁ + t • π₂ z₂) := by rw [hcomb]
        _ = (1 - t) • ι₂ (π₂ z₁) + t • ι₂ (π₂ z₂) := hι_comb (1 - t) t _ _ (by ring)
        _ = (1 - t) • z₁ + t • z₂ := by rw [hLeftOn z₁ hz₁_PH.2, hLeftOn z₂ hz₂_PH.2]
    have hz_eq : z₁ = z₂ := (hQ_props q hq_raw).2.1 z₁ hz₁_PH z₂ hz₂_PH t ht hq_comb
    rw [hz_eq]

  obtain ⟨U, hPermU, hDetPosU, hSupport2D, hCover2D, hInter2D⟩ :=
    h_s3 U_raw hLen_Uraw hNodup_Uraw hSum_Uraw hSpan_Uraw hExt_Uraw

  let qs : List R3 := U.map ι₂
  have hPerm_qs : qs.Perm Q_raw := by
    have hp := hPermU.map ι₂
    have hMapId : U_raw.map ι₂ = Q_raw := by
      dsimp [U_raw]
      rw [List.map_map]
      calc Q_raw.map (ι₂ ∘ π₂) = Q_raw.map id :=
          List.map_congr_left fun q hq => hLeftOn q (hQ_props q hq).1.2
        _ = Q_raw := List.map_id Q_raw
    rwa [hMapId] at hp

  have hLen_qs_U : qs.length = U.length := List.length_map _
  have hLen_qs : 3 ≤ qs.length := by rw [hPerm_qs.length_eq]; exact hLen_raw
  have hNodup_qs : qs.Nodup := hPerm_qs.nodup_iff.mpr hNodup_raw

  have hqs_props : ∀ q ∈ qs, q ∈ P_H ∧
      (∀ x₁ ∈ P_H, ∀ x₂ ∈ P_H, q = (1 / 2 : ℝ) • (x₁ + x₂) → x₁ = x₂) ∧
      (∃ p₁ ∈ H, ∃ p₂ ∈ H, det3Vec p₁.1 p₂.1 g ≠ 0 ∧
        inner ℝ p₁.1 q = p₁.2 ∧ inner ℝ p₂.1 q = p₂.2) := by
    intro q hq
    have hq_raw : q ∈ Q_raw := hPerm_qs.subset hq
    obtain ⟨hq_PH, hq_ext, hq_p⟩ := hQ_props q hq_raw
    refine ⟨hq_PH, ?_, hq_p⟩
    intro x₁ hx₁ x₂ hx₂ hmid
    refine hq_ext x₁ hx₁ x₂ hx₂ (1 / 2) ⟨by norm_num, by norm_num⟩ ?_
    rw [hmid]; module

  have hqs_not_int : ∀ q ∈ qs, q ∉ interior (polyCellSet H) := by
    intro q hq hint
    rw [hIntChar] at hint
    obtain ⟨_, _, p₁, hp₁, _, _, _, hp₁q, _⟩ := hqs_props q hq
    linarith [hint p₁ hp₁]

  have hb_not_qs : b_H ∉ qs := fun hmem => hqs_not_int b_H hmem hb_int

  let tris : List AnnTri3 := pullbackStarTris b_H qs

  have hImgC_PH : ι₂ '' convexHull ℝ {u : ℝ × ℝ | u ∈ U} = P_H := by
    have hSetEq : {u : ℝ × ℝ | u ∈ U} = {u : ℝ × ℝ | u ∈ U_raw} := by
      ext u; exact hPermU.mem_iff
    rw [hSetEq, hC_eq_img, ← Set.image_comp]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      change ι₂ (π₂ y) ∈ P_H
      rwa [hLeftOn y hy.2]
    · intro y hy
      exact ⟨y, hy, hLeftOn y hy.2⟩

  have hTriImg : ∀ (j : Fin U.length) (hj_qs : j.val < qs.length),
      ι₂ '' convexHull ℝ
        ({(0, 0), U[j.val]'j.isLt,
          U[(j.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))} : Set (ℝ × ℝ)) =
      convexHull ℝ
        ({b_H, qs[j.val]'hj_qs,
          qs[(j.val + 1) % qs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj_qs))} :
            Set R3) := by
    intro j hj_qs
    rw [AffineMap.image_convexHull, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, hι_0]
    congr 1; congr 1
    simp [qs, hLen_qs_U]

  have hMemTris : ∀ t : AnnTri3, t ∈ tris ↔
      ∃ j : Fin qs.length,
        t = (b_H, qs[j.val]'j.isLt,
          qs[(j.val + 1) % qs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
    intro t
    simp [tris, pullbackStarTris, eq_comm]

  have hCarrierEq : P_H = annSurfCarrier tris := by
    rw [← hImgC_PH, hCover2D, Set.image_iUnion]
    ext y
    simp only [Set.mem_iUnion, annSurfCarrier, tris, pullbackStarTris,
      List.mem_map, List.mem_finRange, true_and, Set.mem_setOf_eq]
    constructor
    · rintro ⟨j, hyj⟩
      have hj_qs : j.val < qs.length := by rw [hLen_qs_U]; exact j.isLt
      rw [hTriImg j hj_qs] at hyj
      exact ⟨_, ⟨⟨j.val, hj_qs⟩, rfl⟩, hyj⟩
    · rintro ⟨_, ⟨j, rfl⟩, hyj⟩
      let jU : Fin U.length := ⟨j.val, by rw [← hLen_qs_U]; exact j.isLt⟩
      refine ⟨jU, ?_⟩
      rw [hTriImg jU j.isLt]
      exact hyj

  have hInterTris : ∀ t₁ ∈ tris, ∀ t₂ ∈ tris,
      annTriSet t₁ ∩ annTriSet t₂ =
        convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
    intro t₁ ht₁ t₂ ht₂
    obtain ⟨i_qs, rfl⟩ := (hMemTris t₁).mp ht₁
    obtain ⟨j_qs, rfl⟩ := (hMemTris t₂).mp ht₂
    let i : Fin U.length := ⟨i_qs.val, hLen_qs_U ▸ i_qs.isLt⟩
    let j : Fin U.length := ⟨j_qs.val, hLen_qs_U ▸ j_qs.isLt⟩
    let S_i : Set (ℝ × ℝ) :=
      {(0, 0), U[i.val]'i.isLt, U[(i.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))}
    let S_j : Set (ℝ × ℝ) :=
      {(0, 0), U[j.val]'j.isLt, U[(j.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))}
    have hSi_img : ι₂ '' S_i =
        ({b_H, qs[i_qs.val]'i_qs.isLt,
          qs[(i_qs.val + 1) % qs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_qs.isLt))} : Set R3) := by
      dsimp [S_i]
      rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, hι_0]
      congr 1; congr 1
      · simp [qs, i]
      · simp [qs, i, hLen_qs_U]
    have hSj_img : ι₂ '' S_j =
        ({b_H, qs[j_qs.val]'j_qs.isLt,
          qs[(j_qs.val + 1) % qs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j_qs.isLt))} : Set R3) := by
      dsimp [S_j]
      rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, hι_0]
      congr 1; congr 1
      · simp [qs, j]
      · simp [qs, j, hLen_qs_U]
    dsimp [annTriSet]
    rw [← hSi_img, ← hSj_img, ← AffineMap.image_convexHull, ← AffineMap.image_convexHull,
      ← Set.image_inter hInj_ι, hInter2D i j, AffineMap.image_convexHull, Set.image_inter hInj_ι]

  have hNonColTris : ∀ t ∈ tris, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro t ht
    obtain ⟨j_qs, rfl⟩ := (hMemTris t).mp ht
    let j : Fin U.length := ⟨j_qs.val, hLen_qs_U ▸ j_qs.isLt⟩
    have h1 : qs[j_qs.val]'j_qs.isLt = ι₂ (U[j.val]'j.isLt) := by simp [qs, j]
    have h2 : qs[(j_qs.val + 1) % qs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j_qs.isLt)) =
        ι₂ (U[(j.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
      simp [qs, j, hLen_qs_U]
    dsimp only
    rw [h1, h2]
    exact hNonCol2 _ _ (ne_of_gt (hDetPosU j))

  have hOriTris : ∀ t ∈ tris, ∀ w_pos : R3, d < inner ℝ g w_pos →
      0 < σ_ori * det3Vec (t.2.1 - t.1) (w_pos - t.1) (t.2.2 - t.1) := by
    intro t ht w_pos hw_pos
    obtain ⟨j_qs, rfl⟩ := (hMemTris t).mp ht
    let j : Fin U.length := ⟨j_qs.val, hLen_qs_U ▸ j_qs.isLt⟩
    have h1 : qs[j_qs.val]'j_qs.isLt = ι₂ (U[j.val]'j.isLt) := by simp [qs, j]
    have h2 : qs[(j_qs.val + 1) % qs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j_qs.isLt)) =
        ι₂ (U[(j.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
      simp [qs, j, hLen_qs_U]
    dsimp only
    rw [h1, h2, hDetTransfer]
    exact mul_pos (mul_pos hκ_pos (sub_pos.mpr hw_pos)) (hDetPosU j)

  have hTrisNodup : tris.Nodup := by
    dsimp [tris, pullbackStarTris]
    refine (List.nodup_finRange qs.length).map ?_
    intro i j hEq
    have hqi : qs[i.val]'i.isLt = qs[j.val]'j.isLt := congrArg (fun t => t.2.1) hEq
    exact Fin.ext ((hNodup_qs.getElem_inj_iff).mp hqi)

  have hNextInj_qs : ∀ i j : Fin qs.length,
      (i.val + 1) % qs.length = (j.val + 1) % qs.length → i = j := by
    intro i j hmod
    ext
    by_cases hi : i.val + 1 < qs.length <;> by_cases hj : j.val + 1 < qs.length
    · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod; omega
    · have hj_eq : j.val + 1 = qs.length := by omega
      rw [Nat.mod_eq_of_lt hi, hj_eq, Nat.mod_self] at hmod; omega
    · have hi_eq : i.val + 1 = qs.length := by omega
      rw [hi_eq, Nat.mod_self, Nat.mod_eq_of_lt hj] at hmod; omega
    · omega

  have hDirEdgesNodup : (annDirEdges tris).Nodup := by
    dsimp [annDirEdges, tris, pullbackStarTris]
    rw [List.flatMap_map]
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro j _
      have hqj_mem : qs[j.val]'j.isLt ∈ qs := List.getElem_mem _
      have hqjn_mem :
          qs[(j.val + 1) % qs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) ∈ qs :=
        List.getElem_mem _
      have hb_ne_qj : b_H ≠ qs[j.val]'j.isLt := fun h => hb_not_qs (h ▸ hqj_mem)
      have hb_ne_qjn :
          b_H ≠ qs[(j.val + 1) % qs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) :=
        fun h => hb_not_qs (h ▸ hqjn_mem)
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, List.nodup_singleton _⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or]
        exact ⟨fun h => hb_ne_qj h.1, fun h => hb_ne_qjn h.1⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        exact fun h => hb_ne_qjn h.2.symm
    · refine (List.nodup_finRange qs.length).pairwise_of_forall_ne ?_
      intro i _ j _ hij e hei hej
      have hqi_mem : qs[i.val]'i.isLt ∈ qs := List.getElem_mem _
      have hqin_mem :
          qs[(i.val + 1) % qs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) ∈ qs :=
        List.getElem_mem _
      have hqj_mem : qs[j.val]'j.isLt ∈ qs := List.getElem_mem _
      have hqjn_mem :
          qs[(j.val + 1) % qs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) ∈ qs :=
        List.getElem_mem _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hei hej
      rcases hei with rfl | rfl | rfl
      · rcases hej with hEq | hEq | hEq
        · have hqEq := (Prod.mk.inj hEq).2
          exact hij (Fin.ext ((hNodup_qs.getElem_inj_iff).mp hqEq))
        · exact hb_not_qs ((Prod.mk.inj hEq).1 ▸ hqj_mem)
        · exact hb_not_qs ((Prod.mk.inj hEq).1 ▸ hqjn_mem)
      · rcases hej with hEq | hEq | hEq
        · exact hb_not_qs ((Prod.mk.inj hEq).1.symm ▸ hqi_mem)
        · have hqEq := (Prod.mk.inj hEq).1
          exact hij (Fin.ext ((hNodup_qs.getElem_inj_iff).mp hqEq))
        · exact hb_not_qs ((Prod.mk.inj hEq).2.symm ▸ hqin_mem)
      · rcases hej with hEq | hEq | hEq
        · exact hb_not_qs ((Prod.mk.inj hEq).1.symm ▸ hqin_mem)
        · exact hb_not_qs ((Prod.mk.inj hEq).2 ▸ hqjn_mem)
        · have hqEq := (Prod.mk.inj hEq).1
          have hmodEq := (hNodup_qs.getElem_inj_iff).mp hqEq
          exact hij (hNextInj_qs i j hmodEq)

  have hConv_PH : Convex ℝ P_H := by
    rw [← hImgC_PH, AffineMap.image_convexHull]
    exact convex_convexHull ℝ _

  have hEdgeFacets : ∀ j_qs : Fin qs.length, ∃ p ∈ H,
      crossR3 p.1 g ≠ 0 ∧
      ∀ y ∈ P_H, inner ℝ p.1 y = p.2 ↔
        y ∈ segment ℝ (qs[j_qs.val]'j_qs.isLt)
          (qs[(j_qs.val + 1) % qs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j_qs.isLt))) := by
    intro j_qs
    let j : Fin U.length := ⟨j_qs.val, hLen_qs_U ▸ j_qs.isLt⟩
    let u_j : ℝ × ℝ := U[j.val]'j.isLt
    let u_n : ℝ × ℝ := U[(j.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
    let q_j : R3 := qs[j_qs.val]'j_qs.isLt
    let q_n : R3 := qs[(j_qs.val + 1) % qs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j_qs.isLt))
    have hqj_eq : q_j = ι₂ u_j := by simp [q_j, qs, u_j, j]
    have hqn_eq : q_n = ι₂ u_n := by simp [q_n, qs, u_n, j, hLen_qs_U]
    have hqj_PH : q_j ∈ P_H := (hqs_props q_j (List.getElem_mem _)).1
    have hqn_PH : q_n ∈ P_H := (hqs_props q_n (List.getElem_mem _)).1
    let D_j : ℝ := det2D u_j u_n
    have hDj_pos : 0 < D_j := hDetPosU j
    have hDj_ne : D_j ≠ 0 := ne_of_gt hDj_pos
    let c₁ : R3 → ℝ := fun y => det2D (π₂ y) u_n / D_j
    let c₂ : R3 → ℝ := fun y => det2D u_j (π₂ y) / D_j

    have hι_add : ∀ (a b : ℝ) (p₁ p₂ : ℝ × ℝ),
        ι₂ (a • p₁ + b • p₂) = (1 - a - b) • b_H + a • ι₂ p₁ + b • ι₂ p₂ := by
      intro a b p₁ p₂
      have hv : a • p₁ + b • p₂ = (a • p₁ + b • p₂) +ᵥ ((0 : ℝ), (0 : ℝ)) := by
        simp [vadd_eq_add]
      have hp1 : p₁ = p₁ +ᵥ ((0 : ℝ), (0 : ℝ)) := by simp [vadd_eq_add]
      have hp2 : p₂ = p₂ +ᵥ ((0 : ℝ), (0 : ℝ)) := by simp [vadd_eq_add]
      conv_lhs => rw [hv]
      rw [AffineMap.map_vadd, hι_0, LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul]
      have h1 : ι₂.linear p₁ = ι₂ p₁ - b_H := by
        conv_rhs => rw [hp1]
        rw [AffineMap.map_vadd, hι_0, vadd_eq_add, add_sub_cancel_right]
      have h2 : ι₂.linear p₂ = ι₂ p₂ - b_H := by
        conv_rhs => rw [hp2]
        rw [AffineMap.map_vadd, hι_0, vadd_eq_add, add_sub_cancel_right]
      rw [h1, h2, vadd_eq_add]
      module

    have hExpand3D : ∀ y : R3, inner ℝ g y = d →
        y = (1 - c₁ y - c₂ y) • b_H + c₁ y • q_j + c₂ y • q_n := by
      intro y hy_g
      have h2d : π₂ y = c₁ y • u_j + c₂ y • u_n := by
        dsimp [c₁, c₂, D_j]
        ext
        · change (π₂ y).1 = (det2D (π₂ y) u_n / det2D u_j u_n) * u_j.1 +
              (det2D u_j (π₂ y) / det2D u_j u_n) * u_n.1
          symm
          calc (det2D (π₂ y) u_n / det2D u_j u_n) * u_j.1 +
                (det2D u_j (π₂ y) / det2D u_j u_n) * u_n.1
              = (det2D (π₂ y) u_n * u_j.1 + det2D u_j (π₂ y) * u_n.1) / det2D u_j u_n := by ring
            _ = ((π₂ y).1 * det2D u_j u_n) / det2D u_j u_n := by congr 1; dsimp [det2D]; ring
            _ = (π₂ y).1 := mul_div_cancel_right₀ _ hDj_ne
        · change (π₂ y).2 = (det2D (π₂ y) u_n / det2D u_j u_n) * u_j.2 +
              (det2D u_j (π₂ y) / det2D u_j u_n) * u_n.2
          symm
          calc (det2D (π₂ y) u_n / det2D u_j u_n) * u_j.2 +
                (det2D u_j (π₂ y) / det2D u_j u_n) * u_n.2
              = (det2D (π₂ y) u_n * u_j.2 + det2D u_j (π₂ y) * u_n.2) / det2D u_j u_n := by ring
            _ = ((π₂ y).2 * det2D u_j u_n) / det2D u_j u_n := by congr 1; dsimp [det2D]; ring
            _ = (π₂ y).2 := mul_div_cancel_right₀ _ hDj_ne
      calc y = ι₂ (π₂ y) := (hLeftOn y hy_g).symm
        _ = ι₂ (c₁ y • u_j + c₂ y • u_n) := by rw [h2d]
        _ = (1 - c₁ y - c₂ y) • b_H + c₁ y • q_j + c₂ y • q_n := by
            rw [hι_add, hqj_eq, hqn_eq]

    have hCoordPH : ∀ y ∈ P_H, c₁ y + c₂ y ≤ 1 ∧
        (c₁ y + c₂ y = 1 ↔ y ∈ segment ℝ q_j q_n) := by
      intro y hy
      have hπy_mem : π₂ y ∈ convexHull ℝ {u : ℝ × ℝ | u ∈ U} := by
        have hSetEq : {u : ℝ × ℝ | u ∈ U} = {u : ℝ × ℝ | u ∈ U_raw} := by
          ext u; exact hPermU.mem_iff
        rw [hSetEq, hC_eq_img]
        exact Set.mem_image_of_mem _ hy
      obtain ⟨hle, hEqSeg⟩ := hSupport2D j (π₂ y) hπy_mem
      have hsum_eq : c₁ y + c₂ y = (det2D (π₂ y) u_n + det2D u_j (π₂ y)) / D_j := by
        dsimp [c₁, c₂]; ring
      refine ⟨by rw [hsum_eq, div_le_one hDj_pos]; exact hle, ?_⟩
      rw [hsum_eq, div_eq_one_iff_eq hDj_ne, hEqSeg]
      constructor
      · rintro ⟨a, b, ha, hb, hab, hcomb⟩
        refine ⟨a, b, ha, hb, hab, ?_⟩
        calc a • q_j + b • q_n
            = (1 - a - b) • b_H + a • ι₂ u_j + b • ι₂ u_n := by
              rw [hqj_eq, hqn_eq, show 1 - a - b = 0 by linarith, zero_smul, zero_add]
          _ = ι₂ (a • u_j + b • u_n) := (hι_add a b u_j u_n).symm
          _ = ι₂ (π₂ y) := by rw [hcomb]
          _ = y := hLeftOn y hy.2
      · rintro ⟨a, b, ha, hb, hab, rfl⟩
        refine ⟨a, b, ha, hb, hab, ?_⟩
        rw [hπ_linear_sub (a • q_j + b • q_n)]
        have hsub : a • q_j + b • q_n - b_H = a • (q_j - b_H) + b • (q_n - b_H) := by
          have ha_eq : a = 1 - b := by linarith
          rw [ha_eq]; module
        rw [hsub, LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul,
          ← hπ_linear_sub q_j, ← hπ_linear_sub q_n, hqj_eq, hqn_eq,
          (hι_props u_j).2, (hι_props u_n).2]

    let m_j : R3 := (1 / 2 : ℝ) • q_j + (1 / 2 : ℝ) • q_n
    have hm_seg : m_j ∈ segment ℝ q_j q_n :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hm_PH : m_j ∈ P_H := hConv_PH.segment_subset hqj_PH hqn_PH hm_seg

    have hm_not_int : m_j ∉ interior (polyCellSet H) := by
      intro hm_int
      obtain ⟨δ, hδ, hBall_m⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hm_int)
      let ε : ℝ := δ / (2 * (‖m_j - b_H‖ + 1))
      have hden_pos : 0 < 2 * (‖m_j - b_H‖ + 1) := by positivity
      have hε_pos : 0 < ε := div_pos hδ hden_pos
      let z : R3 := m_j + ε • (m_j - b_H)
      have hz_K : z ∈ polyCellSet H := by
        refine hBall_m ?_
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt hε_pos)]
        have hle : ε * ‖m_j - b_H‖ < ε * (‖m_j - b_H‖ + 1) :=
          mul_lt_mul_of_pos_left (by linarith) hε_pos
        have heq : ε * (‖m_j - b_H‖ + 1) = δ / 2 := by
          dsimp [ε]
          have h2den : 2 * (‖m_j - b_H‖ + 1) ≠ 0 := ne_of_gt hden_pos
          calc δ / (2 * (‖m_j - b_H‖ + 1)) * (‖m_j - b_H‖ + 1)
              = ((δ / 2) * (2 * (‖m_j - b_H‖ + 1))) / (2 * (‖m_j - b_H‖ + 1)) := by ring
            _ = δ / 2 := mul_div_cancel_right₀ (δ / 2) h2den
        linarith
      have hz_g : inner ℝ g z = d := by
        dsimp [z]
        rw [inner_add_right, inner_smul_right, inner_sub_right, hm_PH.2, hb_g]
        ring
      have hz_PH : z ∈ P_H := ⟨hz_K, hz_g⟩
      have hπ_mj : π₂ m_j = (1 / 2 : ℝ) • u_j + (1 / 2 : ℝ) • u_n := by
        rw [hπ_linear_sub m_j]
        have hmj_sub : m_j - b_H = (1 / 2 : ℝ) • (q_j - b_H) + (1 / 2 : ℝ) • (q_n - b_H) := by
          dsimp [m_j]; module
        rw [hmj_sub, LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul,
          ← hπ_linear_sub q_j, ← hπ_linear_sub q_n, hqj_eq, hqn_eq,
          (hι_props u_j).2, (hι_props u_n).2]
      have hπ_z : π₂ z = (1 + ε) • π₂ m_j := by
        rw [hπ_linear_sub z, hπ_linear_sub m_j]
        have hz_sub : z - b_H = (1 + ε) • (m_j - b_H) := by dsimp [z]; module
        rw [hz_sub, LinearMap.map_smul]
      have hcz_sum : c₁ z + c₂ z = 1 + ε := by
        dsimp [c₁, c₂]
        rw [hπ_z, hπ_mj]
        have hdet_calc : det2D ((1 + ε) • ((1 / 2 : ℝ) • u_j + (1 / 2 : ℝ) • u_n)) u_n +
            det2D u_j ((1 + ε) • ((1 / 2 : ℝ) • u_j + (1 / 2 : ℝ) • u_n)) =
            (1 + ε) * D_j := by
          dsimp [D_j, det2D]; ring
        rw [← add_div, hdet_calc, mul_div_cancel_right₀ _ hDj_ne]
      have hle1 := (hCoordPH z hz_PH).1
      linarith

    have hExFacet : ∃ p ∈ H, inner ℝ p.1 m_j = p.2 := by
      rw [hIntChar] at hm_not_int
      simp only [Set.mem_setOf_eq, not_forall, not_lt] at hm_not_int
      obtain ⟨p, hp, hge⟩ := hm_not_int
      exact ⟨p, hp, le_antisymm (hm_PH.1 p hp) hge⟩

    obtain ⟨p, hp_H, hpm⟩ := hExFacet
    have hp_cross : crossR3 p.1 g ≠ 0 := hCrossAct m_j hm_PH p hp_H hpm
    have hp_qj_le : inner ℝ p.1 q_j ≤ p.2 := hqj_PH.1 p hp_H
    have hp_qn_le : inner ℝ p.1 q_n ≤ p.2 := hqn_PH.1 p hp_H
    have hpm_expand : (1 / 2 : ℝ) * inner ℝ p.1 q_j + (1 / 2 : ℝ) * inner ℝ p.1 q_n = p.2 := by
      calc (1 / 2 : ℝ) * inner ℝ p.1 q_j + (1 / 2 : ℝ) * inner ℝ p.1 q_n
          = inner ℝ p.1 m_j := by dsimp [m_j]; rw [inner_add_right, inner_smul_right, inner_smul_right]
        _ = p.2 := hpm
    have hp_qj : inner ℝ p.1 q_j = p.2 := by linarith
    have hp_qn : inner ℝ p.1 q_n = p.2 := by linarith
    have hp_b_lt : inner ℝ p.1 b_H < p.2 := by
      have hb_lt := hb_int
      rw [hIntChar] at hb_lt
      exact hb_lt p hp_H

    refine ⟨p, hp_H, hp_cross, ?_⟩
    intro y hy
    have hy_exp := hExpand3D y hy.2
    have hpy_diff : inner ℝ p.1 y - p.2 = (1 - c₁ y - c₂ y) * (inner ℝ p.1 b_H - p.2) := by
      conv_lhs => rw [hy_exp]
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
        hp_qj, hp_qn]
      ring
    rw [← (hCoordPH y hy).2]
    constructor
    · intro hpy
      have h0 : (1 - c₁ y - c₂ y) * (inner ℝ p.1 b_H - p.2) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with hc0 | hb0
      · linarith
      · linarith
    · intro hc1
      have : 1 - c₁ y - c₂ y = 0 := by linarith
      rw [this, zero_mul] at hpy_diff
      linarith

  have hBdryEq : P_H \ interior (polyCellSet H) =
      (⋃ j : Fin qs.length,
        segment ℝ (qs[j.val]'j.isLt)
          (qs[(j.val + 1) % qs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro y ⟨hy_PH, hy_not_int⟩
      rw [Set.mem_iUnion]
      have hy_carr : y ∈ annSurfCarrier tris := hCarrierEq ▸ hy_PH
      rcases hy_carr with ⟨t, ht_mem, hy_tri⟩
      obtain ⟨j_qs, rfl⟩ := (hMemTris t).mp ht_mem
      obtain ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, ha_sum, hy_comb⟩ := (hHull3 _ _ _ y).mp hy_tri
      rcases eq_or_lt_of_le ha₀ with rfl | ha₀_pos
      · simp only [zero_smul, zero_add] at hy_comb
        simp only [zero_add] at ha_sum
        exact ⟨j_qs, a₁, a₂, ha₁, ha₂, ha_sum, hy_comb.symm⟩
      · exfalso
        apply hy_not_int
        rw [hIntChar]
        intro p hp
        have hb_lt : inner ℝ p.1 b_H < p.2 := by
          have h := hb_int; rw [hIntChar] at h; exact h p hp
        have hqj_le : inner ℝ p.1 (qs[j_qs.val]'j_qs.isLt) ≤ p.2 :=
          (hqs_props _ (List.getElem_mem _)).1.1 p hp
        have hqn_le :
            inner ℝ p.1 (qs[(j_qs.val + 1) % qs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j_qs.isLt))) ≤ p.2 :=
          (hqs_props _ (List.getElem_mem _)).1.1 p hp
        rw [hy_comb, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right]
        have h1 : a₀ * inner ℝ p.1 b_H < a₀ * p.2 := mul_lt_mul_of_pos_left hb_lt ha₀_pos
        have h2 : a₁ * inner ℝ p.1 (qs[j_qs.val]'j_qs.isLt) ≤ a₁ * p.2 :=
          mul_le_mul_of_nonneg_left hqj_le ha₁
        have h3 : a₂ * inner ℝ p.1 (qs[(j_qs.val + 1) % qs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j_qs.isLt))) ≤ a₂ * p.2 :=
          mul_le_mul_of_nonneg_left hqn_le ha₂
        have hsum_p : a₀ * p.2 + a₁ * p.2 + a₂ * p.2 = p.2 := by
          calc a₀ * p.2 + a₁ * p.2 + a₂ * p.2 = (a₀ + a₁ + a₂) * p.2 := by ring
            _ = p.2 := by rw [ha_sum, one_mul]
        linarith
    · refine Set.iUnion_subset fun j_qs y hy_seg => ?_
      have hy_PH : y ∈ P_H := hConv_PH.segment_subset
        (hqs_props _ (List.getElem_mem _)).1 (hqs_props _ (List.getElem_mem _)).1 hy_seg
      obtain ⟨p, hp_H, _, hp_iff⟩ := hEdgeFacets j_qs
      have hpy : inner ℝ p.1 y = p.2 := (hp_iff y hy_PH).mpr hy_seg
      refine ⟨hy_PH, fun hint => ?_⟩
      rw [hIntChar] at hint
      linarith [hint p hp_H]

  exact ⟨b_H, qs, hLen_qs, hNodup_qs, hb_int, hb_g, hqs_props,
    hCarrierEq, hBdryEq, hEdgeFacets, hTrisNodup, hDirEdgesNodup,
    hNonColTris, hOriTris, hInterTris⟩


theorem tri_surf_two_bdry_cycles_and_skel_conn : ∀ (K : List AnnTri3) (A₁ A₂ : Set R3),
      K ≠ [] →
      IsOrientedTriSurf2 K →
      IsPreconnected (annSurfCarrier K) →
      IsClosed A₁ →
      IsClosed A₂ →
      A₁.Nonempty →
      A₂.Nonempty →
      IsPreconnected A₁ →
      IsPreconnected A₂ →
      Disjoint A₁ A₂ →
      annBdryCarrier K = A₁ ∪ A₂ →
      (∀ u ∈ annSurfVerts K, ∀ w ∈ annSurfVerts K,
        Relation.ReflTransGen
          (fun x y => (x, y) ∈ annDirEdges K ∨ (y, x) ∈ annDirEdges K) u w) ∧
      ∃ C₀ C₁ : List R3, IsBdryCycleDecomposition K C₀ C₁ :=
by
  intro K A₁ A₂ _hKne hSurf hConn hCl₁ hCl₂ hNe₁ hNe₂ hPre₁ hPre₂ hDisj hBdry

  
  have hClosedDichotomy : ∀ {S F₁ F₂ : Set R3},
      IsPreconnected S → IsClosed F₁ → IsClosed F₂ → Disjoint F₁ F₂ →
      S ⊆ F₁ ∪ F₂ → (S ∩ F₁).Nonempty → S ⊆ F₁ := by
    intro S F₁ F₂ hPreS hClF₁ hClF₂ hDisjF hSubF ⟨y₀, hy₀S, hy₀F₁⟩ x hxS
    by_contra hxNotF₁
    have hSubOpen : S ⊆ F₂ᶜ ∪ F₁ᶜ := by
      intro z _
      by_cases hz : z ∈ F₁
      · exact Or.inl (Set.disjoint_left.mp hDisjF hz)
      · exact Or.inr hz
    have hMeetU : (S ∩ F₂ᶜ).Nonempty := ⟨y₀, hy₀S, Set.disjoint_left.mp hDisjF hy₀F₁⟩
    have hMeetV : (S ∩ F₁ᶜ).Nonempty := ⟨x, hxS, hxNotF₁⟩
    obtain ⟨z, hzS, hzNotF₂, hzNotF₁⟩ :=
      hPreS F₂ᶜ F₁ᶜ hClF₂.isOpen_compl hClF₁.isOpen_compl hSubOpen hMeetU hMeetV
    rcases hSubF hzS with hzF₁ | hzF₂
    · exact hzNotF₁ hzF₁
    · exact hzNotF₂ hzF₂

  
  have hMemVerts : ∀ v : R3, v ∈ annSurfVerts K ↔
      ∃ t ∈ K, v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro v
    unfold annSurfVerts
    simp only [List.mem_dedup, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff]

  
  
  
  let adj : R3 → R3 → Prop := fun x y => (x, y) ∈ annDirEdges K ∨ (y, x) ∈ annDirEdges K
  let R : R3 → R3 → Prop := Relation.ReflTransGen adj

  have hR_symm : ∀ {x y : R3}, R x y → R y x := by
    intro x y hxy
    induction hxy using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | head ha _ ih => exact ih.tail ha.symm

  have hTriEdges : ∀ t ∈ K,
      (t.1, t.2.1) ∈ annDirEdges K ∧
      (t.2.1, t.2.2) ∈ annDirEdges K ∧
      (t.2.2, t.1) ∈ annDirEdges K := by
    intro t ht
    unfold annDirEdges
    exact ⟨List.mem_flatMap.mpr ⟨t, ht, by simp⟩,
           List.mem_flatMap.mpr ⟨t, ht, by simp⟩,
           List.mem_flatMap.mpr ⟨t, ht, by simp⟩⟩

  have hTriR1 : ∀ t ∈ K, ∀ x ∈ ({t.1, t.2.1, t.2.2} : Set R3), R t.1 x := by
    intro t ht x hx
    obtain ⟨he12, he23, _⟩ := hTriEdges t ht
    have h12 : R t.1 t.2.1 := Relation.ReflTransGen.single (Or.inl he12)
    have h23 : R t.2.1 t.2.2 := Relation.ReflTransGen.single (Or.inl he23)
    rcases hx with rfl | rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact h12
    · exact h12.trans h23

  have hTriR : ∀ t ∈ K, ∀ x ∈ ({t.1, t.2.1, t.2.2} : Set R3),
      ∀ y ∈ ({t.1, t.2.1, t.2.2} : Set R3), R x y := by
    intro t ht x hx y hy
    exact (hR_symm (hTriR1 t ht x hx)).trans (hTriR1 t ht y hy)

  have hClosedCarrier : ∀ L : List AnnTri3, IsClosed (annSurfCarrier L) := by
    intro L
    induction L with
    | nil =>
      have hEmpty : annSurfCarrier [] = ∅ := by
        ext y; simp [annSurfCarrier]
      rw [hEmpty]
      exact isClosed_empty
    | cons t ts ih =>
      have hCons : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
        ext y
        simp only [annSurfCarrier, List.mem_cons, Set.mem_ofPred_eq, Set.mem_union]
        exact ⟨fun ⟨s, hs, hy⟩ => hs.elim (fun h => Or.inl (h ▸ hy)) (fun h => Or.inr ⟨s, h, hy⟩),
          fun h => h.elim (fun hy => ⟨t, Or.inl rfl, hy⟩) (fun ⟨s, hs, hy⟩ => ⟨s, Or.inr hs, hy⟩)⟩
      rw [hCons]
      have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite := by simp
      have hComp : IsCompact (annTriSet t) :=
        Set.Finite.isCompact_convexHull (𝕜 := ℝ) hFin
      exact hComp.isClosed.union ih

  have hSkelConn : ∀ u ∈ annSurfVerts K, ∀ w ∈ annSurfVerts K, R u w := by
    intro u hu w hw
    let K₁ : List AnnTri3 := K.filter fun t => @decide (R u t.1) (Classical.propDecidable _)
    let K₂ : List AnnTri3 := K.filter fun t => !@decide (R u t.1) (Classical.propDecidable _)
    have hMemK₁ : ∀ t : AnnTri3, t ∈ K₁ ↔ t ∈ K ∧ R u t.1 := by
      intro t
      simp only [K₁, List.mem_filter, decide_eq_true_eq]
    have hMemK₂ : ∀ t : AnnTri3, t ∈ K₂ ↔ t ∈ K ∧ ¬ R u t.1 := by
      intro t
      simp only [K₂, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
    have hDisjK₁₂ : Disjoint (annSurfCarrier K₁) (annSurfCarrier K₂) := by
      rw [Set.disjoint_left]
      rintro y ⟨t₁, ht₁_mem, hyt₁⟩ ⟨t₂, ht₂_mem, hyt₂⟩
      obtain ⟨ht₁, hRut₁⟩ := (hMemK₁ t₁).mp ht₁_mem
      obtain ⟨ht₂, hNotRut₂⟩ := (hMemK₂ t₂).mp ht₂_mem
      have hVertDisj :
          ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hz₁ hz₂
        exact hNotRut₂ ((hRut₁.trans (hTriR1 t₁ ht₁ z hz₁)).trans
          (hR_symm (hTriR1 t₂ ht₂ z hz₂)))
      have hyInter : y ∈ annTriSet t₁ ∩ annTriSet t₂ := ⟨hyt₁, hyt₂⟩
      rw [hSurf.2.2.2.1 t₁ ht₁ t₂ ht₂, hVertDisj, convexHull_empty] at hyInter
      exact hyInter
    have hSubK₁₂ : annSurfCarrier K ⊆ annSurfCarrier K₁ ∪ annSurfCarrier K₂ := by
      rintro y ⟨t, ht, hyt⟩
      by_cases hRt : R u t.1
      · exact Or.inl ⟨t, (hMemK₁ t).mpr ⟨ht, hRt⟩, hyt⟩
      · exact Or.inr ⟨t, (hMemK₂ t).mpr ⟨ht, hRt⟩, hyt⟩
    obtain ⟨t_u, ht_u, hu_in⟩ := (hMemVerts u).mp hu
    have hu_tri : u ∈ annTriSet t_u := subset_convexHull ℝ _ hu_in
    have hRut_u : R u t_u.1 := hTriR t_u ht_u u hu_in t_u.1 (by simp)
    have hMeetK₁ : (annSurfCarrier K ∩ annSurfCarrier K₁).Nonempty :=
      ⟨u, ⟨t_u, ht_u, hu_tri⟩, ⟨t_u, (hMemK₁ t_u).mpr ⟨ht_u, hRut_u⟩, hu_tri⟩⟩
    have hSubAll : annSurfCarrier K ⊆ annSurfCarrier K₁ :=
      hClosedDichotomy hConn (hClosedCarrier K₁) (hClosedCarrier K₂) hDisjK₁₂ hSubK₁₂ hMeetK₁
    obtain ⟨t_w, ht_w, hw_in⟩ := (hMemVerts w).mp hw
    have hw_tri : w ∈ annTriSet t_w := subset_convexHull ℝ _ hw_in
    have hw_K₁ : w ∈ annSurfCarrier K₁ := hSubAll ⟨t_w, ht_w, hw_tri⟩
    have hRut_w : R u t_w.1 := by
      by_contra hNot
      have hw_K₂ : w ∈ annSurfCarrier K₂ := ⟨t_w, (hMemK₂ t_w).mpr ⟨ht_w, hNot⟩, hw_tri⟩
      exact Set.disjoint_left.mp hDisjK₁₂ hw_K₁ hw_K₂
    exact hRut_w.trans (hTriR1 t_w ht_w w hw_in)

  
  
  
  have hTriDist : ∀ t ∈ K, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    intro t ht
    have hNC := hSurf.2.2.1 t ht
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have hS : ({t.1, t.2.1, t.2.2} : Set R3) = {t.2.1, t.2.2} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; rw [h]; tauto
      rw [hS] at hNC
      exact hNC (collinear_pair ℝ t.2.1 t.2.2)
    · intro h
      have hS : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.2} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; rw [h]; tauto
      rw [hS] at hNC
      exact hNC (collinear_pair ℝ t.1 t.2.2)
    · intro h
      have hS : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.1} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; rw [h]; tauto
      rw [hS] at hNC
      exact hNC (collinear_pair ℝ t.1 t.2.1)

  have hMemBdry : ∀ e : R3 × R3,
      e ∈ annBdryEdges K ↔ e ∈ annDirEdges K ∧ (e.2, e.1) ∉ annDirEdges K := by
    intro e
    unfold annBdryEdges
    simp only [List.mem_filter, decide_eq_true_eq]

  have hNodupB : (annBdryEdges K).Nodup := hSurf.2.1.filter _

  have hDirEdgeProps : ∀ x y : R3, (x, y) ∈ annDirEdges K →
      x ≠ y ∧ x ∈ annSurfVerts K ∧ y ∈ annSurfVerts K := by
    intro x y hxy
    unfold annDirEdges at hxy
    rcases List.mem_flatMap.mp hxy with ⟨t, ht, hmem⟩
    obtain ⟨h12, h23, h31⟩ := hTriDist t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h12, (hMemVerts t.1).mpr ⟨t, ht, by simp⟩,
        (hMemVerts t.2.1).mpr ⟨t, ht, by simp⟩⟩
    · exact ⟨h23, (hMemVerts t.2.1).mpr ⟨t, ht, by simp⟩,
        (hMemVerts t.2.2).mpr ⟨t, ht, by simp⟩⟩
    · exact ⟨h31, (hMemVerts t.2.2).mpr ⟨t, ht, by simp⟩,
        (hMemVerts t.1).mpr ⟨t, ht, by simp⟩⟩

  have hNoLoopB : ∀ x : R3, (x, x) ∉ annBdryEdges K := by
    intro x hxx
    exact (hDirEdgeProps x x ((hMemBdry (x, x)).mp hxx).1).1 rfl

  have hAntiB : ∀ x y : R3, (x, y) ∈ annBdryEdges K → (y, x) ∉ annBdryEdges K := by
    intro x y hxy hyx
    exact ((hMemBdry (x, y)).mp hxy).2 ((hMemBdry (y, x)).mp hyx).1

  have hLinkMem : ∀ v a b : R3, (a, b) ∈ annLinkArrows K v ↔
      ∃ t ∈ K, (v = t.1 ∧ a = t.2.1 ∧ b = t.2.2) ∨
               (v = t.2.1 ∧ a = t.2.2 ∧ b = t.1) ∨
               (v = t.2.2 ∧ a = t.1 ∧ b = t.2.1) := by
    intro v a b
    unfold annLinkArrows
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨t, ht, hopt⟩
      simp only [decide_eq_true_eq] at hopt
      split_ifs at hopt with h1 h2 h3
      · simp only [Option.some.injEq, Prod.mk.injEq] at hopt
        exact ⟨t, ht, Or.inl ⟨h1, hopt.1.symm, hopt.2.symm⟩⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at hopt
        exact ⟨t, ht, Or.inr (Or.inl ⟨h2, hopt.1.symm, hopt.2.symm⟩)⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at hopt
        exact ⟨t, ht, Or.inr (Or.inr ⟨h3, hopt.1.symm, hopt.2.symm⟩)⟩
    · rintro ⟨t, ht, hcase⟩
      obtain ⟨hd12, hd23, hd31⟩ := hTriDist t ht
      refine ⟨t, ht, ?_⟩
      simp only [decide_eq_true_eq]
      rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · simp
      · simp [hd12.symm]
      · simp [hd31, hd23.symm]

  have hOutLink : ∀ v w : R3,
      (v, w) ∈ annDirEdges K ↔ w ∈ (annLinkArrows K v).map Prod.fst := by
    intro v w
    rw [List.mem_map]
    unfold annDirEdges
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨t, ht, hmem⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(t.2.1, t.2.2), (hLinkMem t.1 t.2.1 t.2.2).mpr ⟨t, ht, Or.inl ⟨rfl, rfl, rfl⟩⟩, rfl⟩
      · exact ⟨(t.2.2, t.1), (hLinkMem t.2.1 t.2.2 t.1).mpr ⟨t, ht, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩, rfl⟩
      · exact ⟨(t.1, t.2.1), (hLinkMem t.2.2 t.1 t.2.1).mpr ⟨t, ht, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      rcases (hLinkMem v a b).mp hab with ⟨t, ht, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
      · exact ⟨t, ht, by simp⟩
      · exact ⟨t, ht, by simp⟩
      · exact ⟨t, ht, by simp⟩

  have hInLink : ∀ u v : R3,
      (u, v) ∈ annDirEdges K ↔ u ∈ (annLinkArrows K v).map Prod.snd := by
    intro u v
    rw [List.mem_map]
    unfold annDirEdges
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨t, ht, hmem⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(t.2.2, t.1), (hLinkMem t.2.1 t.2.2 t.1).mpr ⟨t, ht, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩, rfl⟩
      · exact ⟨(t.1, t.2.1), (hLinkMem t.2.2 t.1 t.2.1).mpr ⟨t, ht, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩, rfl⟩
      · exact ⟨(t.2.1, t.2.2), (hLinkMem t.1 t.2.1 t.2.2).mpr ⟨t, ht, Or.inl ⟨rfl, rfl, rfl⟩⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      rcases (hLinkMem v a b).mp hab with ⟨t, ht, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
      · exact ⟨t, ht, by simp⟩
      · exact ⟨t, ht, by simp⟩
      · exact ⟨t, ht, by simp⟩

  have hDegB : ∀ v : R3,
      ((∃ w : R3, (v, w) ∈ annBdryEdges K) ↔ (∃ u : R3, (u, v) ∈ annBdryEdges K)) ∧
      (∀ w₁ w₂ : R3, (v, w₁) ∈ annBdryEdges K → (v, w₂) ∈ annBdryEdges K → w₁ = w₂) ∧
      (∀ u₁ u₂ : R3, (u₁, v) ∈ annBdryEdges K → (u₂, v) ∈ annBdryEdges K → u₁ = u₂) := by
    intro v
    by_cases hv : v ∈ annSurfVerts K
    · obtain ⟨us, hUsNodup, _, hFan⟩ := hSurf.2.2.2.2 v hv
      rcases hFan with ⟨hm3, hPermCyc⟩ | ⟨hk2, hPermLin⟩
      · 
        have hOutEq : ∀ w : R3, (v, w) ∈ annDirEdges K ↔ w ∈ us := by
          intro w
          rw [hOutLink, (hPermCyc.map Prod.fst).mem_iff]
          simp only [List.map_map, Function.comp_def, List.mem_map, List.mem_finRange, true_and]
          constructor
          · rintro ⟨i, rfl⟩; exact List.getElem_mem i.isLt
          · intro hw
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
            exact ⟨⟨j, hj⟩, rfl⟩
        have hInEq : ∀ w : R3, (w, v) ∈ annDirEdges K ↔ w ∈ us := by
          intro w
          rw [hInLink, (hPermCyc.map Prod.snd).mem_iff]
          simp only [List.map_map, Function.comp_def, List.mem_map, List.mem_finRange, true_and]
          constructor
          · rintro ⟨i, rfl⟩; exact List.getElem_mem _
          · intro hw
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
            by_cases hj0 : j = 0
            · refine ⟨⟨us.length - 1, by omega⟩, ?_⟩
              dsimp only
              have hmod : (us.length - 1 + 1) % us.length = 0 := by
                rw [show us.length - 1 + 1 = us.length by omega, Nat.mod_self]
              simp [hj0, hmod]
            · refine ⟨⟨j - 1, by omega⟩, ?_⟩
              dsimp only
              have hmod : (j - 1 + 1) % us.length = j := by
                rw [show j - 1 + 1 = j by omega, Nat.mod_eq_of_lt hj]
              simp [hmod]
        have hNoOut : ∀ w : R3, (v, w) ∉ annBdryEdges K := by
          intro w hvw
          obtain ⟨h1, h2⟩ := (hMemBdry (v, w)).mp hvw
          exact h2 ((hInEq w).mpr ((hOutEq w).mp h1))
        have hNoIn : ∀ u : R3, (u, v) ∉ annBdryEdges K := by
          intro u huv
          obtain ⟨h1, h2⟩ := (hMemBdry (u, v)).mp huv
          exact h2 ((hOutEq u).mpr ((hInEq u).mp h1))
        exact ⟨⟨fun ⟨w, hw⟩ => absurd hw (hNoOut w), fun ⟨u, hu⟩ => absurd hu (hNoIn u)⟩,
          fun w₁ _ hw₁ _ => absurd hw₁ (hNoOut w₁),
          fun u₁ _ hu₁ _ => absurd hu₁ (hNoIn u₁)⟩
      · 
        have hOutLin : ∀ w : R3, (v, w) ∈ annDirEdges K ↔
            ∃ i : Fin (us.length - 1), us[i.val]'(by omega) = w := by
          intro w
          rw [hOutLink, (hPermLin.map Prod.fst).mem_iff]
          simp only [List.map_map, Function.comp_def, List.mem_map, List.mem_finRange, true_and]
        have hInLin : ∀ u : R3, (u, v) ∈ annDirEdges K ↔
            ∃ j : Fin (us.length - 1), us[j.val + 1]'(by omega) = u := by
          intro u
          rw [hInLink, (hPermLin.map Prod.snd).mem_iff]
          simp only [List.map_map, Function.comp_def, List.mem_map, List.mem_finRange, true_and]
        have hOutChar : ∀ w : R3, (v, w) ∈ annBdryEdges K ↔ w = us[0]'(by omega) := by
          intro w
          rw [hMemBdry]
          dsimp only
          rw [hOutLin, hInLin]
          constructor
          · rintro ⟨⟨i, rfl⟩, hnot⟩
            by_cases hi0 : i.val = 0
            · simp [hi0]
            · exfalso
              refine hnot ⟨⟨i.val - 1, by omega⟩, ?_⟩
              have heq : i.val - 1 + 1 = i.val := by omega
              simp [heq]
          · rintro rfl
            refine ⟨⟨⟨0, by omega⟩, rfl⟩, ?_⟩
            rintro ⟨j, hjEq⟩
            have hinj := (hUsNodup.getElem_inj_iff (i := j.val + 1) (j := 0)
              (hi := by omega) (hj := by omega)).mp hjEq
            omega
        have hInChar : ∀ u : R3, (u, v) ∈ annBdryEdges K ↔ u = us[us.length - 1]'(by omega) := by
          intro u
          rw [hMemBdry]
          dsimp only
          rw [hInLin, hOutLin]
          constructor
          · rintro ⟨⟨j, rfl⟩, hnot⟩
            by_cases hjLast : j.val + 1 = us.length - 1
            · simp [hjLast]
            · exfalso
              exact hnot ⟨⟨j.val + 1, by omega⟩, rfl⟩
          · rintro rfl
            refine ⟨⟨⟨us.length - 2, by omega⟩, ?_⟩, ?_⟩
            · have heq : us.length - 2 + 1 = us.length - 1 := by omega
              simp [heq]
            · rintro ⟨i, hiEq⟩
              have hinj := (hUsNodup.getElem_inj_iff (i := i.val) (j := us.length - 1)
                (hi := by omega) (hj := by omega)).mp hiEq
              omega
        refine ⟨⟨fun _ => ⟨us[us.length - 1]'(by omega), (hInChar _).mpr rfl⟩,
                 fun _ => ⟨us[0]'(by omega), (hOutChar _).mpr rfl⟩⟩,
                fun w₁ w₂ hw₁ hw₂ => ((hOutChar w₁).mp hw₁).trans ((hOutChar w₂).mp hw₂).symm,
                fun u₁ u₂ hu₁ hu₂ => ((hInChar u₁).mp hu₁).trans ((hInChar u₂).mp hu₂).symm⟩
    · 
      have hNoOut : ∀ w : R3, (v, w) ∉ annBdryEdges K := by
        intro w hvw
        exact hv (hDirEdgeProps v w ((hMemBdry (v, w)).mp hvw).1).2.1
      have hNoIn : ∀ u : R3, (u, v) ∉ annBdryEdges K := by
        intro u huv
        exact hv (hDirEdgeProps u v ((hMemBdry (u, v)).mp huv).1).2.2
      exact ⟨⟨fun ⟨w, hw⟩ => absurd hw (hNoOut w), fun ⟨u, hu⟩ => absurd hu (hNoIn u)⟩,
        fun w₁ _ hw₁ _ => absurd hw₁ (hNoOut w₁),
        fun u₁ _ hu₁ _ => absurd hu₁ (hNoIn u₁)⟩

  
  
  
  have hDigraphDecomp : ∀ n : ℕ, ∀ B : List (R3 × R3),
      B.length = n →
      B.Nodup →
      (∀ x : R3, (x, x) ∉ B) →
      (∀ x y : R3, (x, y) ∈ B → (y, x) ∉ B) →
      (∀ v : R3,
        ((∃ w : R3, (v, w) ∈ B) ↔ (∃ u : R3, (u, v) ∈ B)) ∧
        (∀ w₁ w₂ : R3, (v, w₁) ∈ B → (v, w₂) ∈ B → w₁ = w₂) ∧
        (∀ u₁ u₂ : R3, (u₁, v) ∈ B → (u₂, v) ∈ B → u₁ = u₂)) →
      ∃ cycles : List (List R3),
        (∀ C ∈ cycles, 3 ≤ C.length ∧ C.Nodup) ∧
        cycles.Pairwise (fun C₁ C₂ => ∀ x ∈ C₁, x ∉ C₂) ∧
        B.Perm (cycles.flatMap cycleDirEdges) := by
    intro n
    refine WellFoundedLT.induction
      (motive := fun n : ℕ => ∀ B : List (R3 × R3),
        B.length = n →
        B.Nodup →
        (∀ x : R3, (x, x) ∉ B) →
        (∀ x y : R3, (x, y) ∈ B → (y, x) ∉ B) →
        (∀ v : R3,
          ((∃ w : R3, (v, w) ∈ B) ↔ (∃ u : R3, (u, v) ∈ B)) ∧
          (∀ w₁ w₂ : R3, (v, w₁) ∈ B → (v, w₂) ∈ B → w₁ = w₂) ∧
          (∀ u₁ u₂ : R3, (u₁, v) ∈ B → (u₂, v) ∈ B → u₁ = u₂)) →
        ∃ cycles : List (List R3),
          (∀ C ∈ cycles, 3 ≤ C.length ∧ C.Nodup) ∧
          cycles.Pairwise (fun C₁ C₂ => ∀ x ∈ C₁, x ∉ C₂) ∧
          B.Perm (cycles.flatMap cycleDirEdges))
      n ?_
    intro m ih B hLen hBNodup hBNoLoop hBAnti hBDeg
    cases B with
    | nil =>
      exact ⟨[], by simp, by simp, by simp⟩
    | cons e₀ B_tl =>
      let v₀ : R3 := e₀.1
      let w₀ : R3 := e₀.2
      let B_cur : List (R3 × R3) := e₀ :: B_tl
      have hv₀_mem : (v₀, w₀) ∈ B_cur := by simp [B_cur, v₀, w₀]
      let OutV : R3 → Prop := fun x => ∃ y : R3, (x, y) ∈ B_cur
      have hv₀_out : OutV v₀ := ⟨w₀, hv₀_mem⟩
      let σ : R3 → R3 := fun x =>
        @dite R3 (OutV x) (Classical.propDecidable _) (fun hx => Classical.choose hx) (fun _ => x)
      have hσ_mem : ∀ {x : R3}, OutV x → (x, σ x) ∈ B_cur := by
        intro x hx
        dsimp only [σ]
        simp only [hx, ↓reduceDIte]
        exact Classical.choose_spec hx
      have hσ_eq : ∀ {x y : R3}, (x, y) ∈ B_cur → σ x = y := by
        intro x y hxy
        exact (hBDeg x).2.1 (σ x) y (hσ_mem ⟨y, hxy⟩) hxy
      have hOut_step : ∀ {x : R3}, OutV x → OutV (σ x) := by
        intro x hx
        exact (hBDeg (σ x)).1.mpr ⟨x, hσ_mem hx⟩
      have hOut_iter : ∀ k : ℕ, OutV (σ^[k] v₀) := by
        intro k
        induction k with
        | zero => exact hv₀_out
        | succ k ihk =>
          rw [Function.iterate_succ_apply']
          exact hOut_step ihk
      have hσ_inj : ∀ {x₁ x₂ : R3}, OutV x₁ → OutV x₂ → σ x₁ = σ x₂ → x₁ = x₂ := by
        intro x₁ x₂ hx₁ hx₂ hEq
        have hm₁ : (x₁, σ x₁) ∈ B_cur := hσ_mem hx₁
        rw [hEq] at hm₁
        exact (hBDeg (σ x₂)).2.2 x₁ x₂ hm₁ (hσ_mem hx₂)
      have hIter_cancel : ∀ (i d : ℕ), σ^[i] v₀ = σ^[i + d] v₀ → v₀ = σ^[d] v₀ := by
        intro i
        induction i with
        | zero => intro _ h; simpa using h
        | succ i ihi =>
          intro d h
          rw [Nat.succ_add, Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
          exact ihi d (hσ_inj (hOut_iter i) (hOut_iter (i + d)) h)

      
      have hExPer : ∃ p : ℕ, 0 < p ∧ σ^[p] v₀ = v₀ := by
        let _ : DecidableEq R3 := Classical.decEq R3
        let S_B : Finset R3 := (B_cur.map Prod.fst).toFinset
        have hInSB : ∀ k : ℕ, σ^[k] v₀ ∈ S_B := by
          intro k
          exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(σ^[k] v₀, σ (σ^[k] v₀)),
            hσ_mem (hOut_iter k), rfl⟩)
        have hCardLt : Fintype.card ↥S_B < Fintype.card (Fin (B_cur.length + 1)) := by
          rw [Fintype.card_coe, Fintype.card_fin]
          have hle : S_B.card ≤ (B_cur.map Prod.fst).length := List.toFinset_card_le _
          rw [List.length_map] at hle
          omega
        obtain ⟨r₁, r₂, hr_ne, hr_eq⟩ :=
          Fintype.exists_ne_map_eq_of_card_lt (fun r : Fin (B_cur.length + 1) =>
            (⟨σ^[r.val] v₀, hInSB r.val⟩ : ↥S_B)) hCardLt
        have hValEq : σ^[r₁.val] v₀ = σ^[r₂.val] v₀ := Subtype.mk.inj hr_eq
        rcases Nat.lt_trichotomy r₁.val r₂.val with hlt | heq | hgt
        · refine ⟨r₂.val - r₁.val, by omega, ?_⟩
          have hadd : r₁.val + (r₂.val - r₁.val) = r₂.val := by omega
          rw [← hadd] at hValEq
          exact (hIter_cancel r₁.val (r₂.val - r₁.val) hValEq).symm
        · exact absurd (Fin.ext heq) hr_ne
        · refine ⟨r₁.val - r₂.val, by omega, ?_⟩
          have hadd : r₂.val + (r₁.val - r₂.val) = r₁.val := by omega
          rw [← hadd] at hValEq
          exact (hIter_cancel r₂.val (r₁.val - r₂.val) hValEq.symm).symm

      let _ : DecidablePred (fun p : ℕ => 0 < p ∧ σ^[p] v₀ = v₀) := Classical.decPred _
      let m₀ : ℕ := Nat.find hExPer
      have hm₀_spec : 0 < m₀ ∧ σ^[m₀] v₀ = v₀ := Nat.find_spec hExPer
      have hm₀_min : ∀ p : ℕ, p < m₀ → ¬ (0 < p ∧ σ^[p] v₀ = v₀) :=
        fun p hp => Nat.find_min hExPer hp
      have hm₀_ge3 : 3 ≤ m₀ := by
        have hm0_pos : 0 < m₀ := hm₀_spec.1
        have hm0_ne1 : m₀ ≠ 1 := by
          intro h1
          have hfix : σ v₀ = v₀ := by simpa [h1] using hm₀_spec.2
          have hloop : (v₀, σ v₀) ∈ B_cur := hσ_mem hv₀_out
          rw [hfix] at hloop
          exact hBNoLoop v₀ hloop
        have hm0_ne2 : m₀ ≠ 2 := by
          intro h2
          have hfix2 : σ (σ v₀) = v₀ := by
            simpa [h2, Function.iterate_succ_apply'] using hm₀_spec.2
          have he1 : (v₀, σ v₀) ∈ B_cur := hσ_mem hv₀_out
          have he2 : (σ v₀, σ (σ v₀)) ∈ B_cur := hσ_mem (hOut_step hv₀_out)
          rw [hfix2] at he2
          exact hBAnti v₀ (σ v₀) he1 he2
        omega

      let C : List R3 := (List.range m₀).map (fun k => σ^[k] v₀)
      have hCLen : C.length = m₀ := by simp [C]
      have hCGet : ∀ (k : ℕ) (hk : k < C.length), C[k]'hk = σ^[k] v₀ := by
        intro k hk
        simp [C]
      have hCNodup : C.Nodup := by
        rw [List.nodup_iff_injective_get]
        intro i j hij
        have hi_lt : i.val < m₀ := hCLen ▸ i.isLt
        have hj_lt : j.val < m₀ := hCLen ▸ j.isLt
        have hEq : σ^[i.val] v₀ = σ^[j.val] v₀ := by
          simpa [List.get_eq_getElem, C] using hij
        rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
        · exfalso
          have hadd : i.val + (j.val - i.val) = j.val := by omega
          rw [← hadd] at hEq
          exact hm₀_min (j.val - i.val) (by omega)
            ⟨by omega, (hIter_cancel i.val (j.val - i.val) hEq).symm⟩
        · exact Fin.ext heq
        · exfalso
          have hadd : j.val + (i.val - j.val) = i.val := by omega
          rw [← hadd] at hEq
          exact hm₀_min (i.val - j.val) (by omega)
            ⟨by omega, (hIter_cancel j.val (i.val - j.val) hEq.symm).symm⟩

      have hCNext : ∀ i : Fin C.length,
          C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            σ (C[i.val]'i.isLt) := by
        rintro ⟨iv, hiv⟩
        dsimp only
        have hi_lt : iv < m₀ := hCLen ▸ hiv
        rw [hCGet, hCGet]
        by_cases hlast : iv + 1 = m₀
        · have hmod : (iv + 1) % C.length = 0 := by
            rw [hCLen, hlast, Nat.mod_self]
          rw [hmod]
          simp only [Function.iterate_zero_apply]
          calc v₀ = σ^[m₀] v₀ := hm₀_spec.2.symm
            _ = σ^[iv + 1] v₀ := by rw [hlast]
            _ = σ (σ^[iv] v₀) := Function.iterate_succ_apply' σ iv v₀
        · have hmod : (iv + 1) % C.length = iv + 1 := by
            rw [hCLen]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hmod, Function.iterate_succ_apply']

      have hCycEdgesNodup : (cycleDirEdges C).Nodup := by
        unfold cycleDirEdges
        refine (List.nodup_finRange C.length).map ?_
        intro i j hij
        have hfst : C[i.val]'i.isLt = C[j.val]'j.isLt := (Prod.mk.inj hij).1
        exact Fin.ext ((hCNodup.getElem_inj_iff).mp hfst)

      have hEdgeC_iff : ∀ e : R3 × R3,
          e ∈ cycleDirEdges C ↔ e ∈ B_cur ∧ e.1 ∈ C := by
        intro ⟨x, y⟩
        unfold cycleDirEdges
        simp only [List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨i, rfl, rfl⟩
          rw [hCNext i]
          have hOutCi : OutV (C[i.val]'i.isLt) := by
            rw [hCGet i.val i.isLt]
            exact hOut_iter i.val
          exact ⟨hσ_mem hOutCi, List.getElem_mem i.isLt⟩
        · rintro ⟨hxyB, hxC⟩
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hxC
          refine ⟨⟨k, hk⟩, rfl, ?_⟩
          rw [hCNext ⟨k, hk⟩]
          exact hσ_eq hxyB

      have hClopenC : ∀ {x y : R3}, (x, y) ∈ B_cur → (x ∈ C ↔ y ∈ C) := by
        intro x y hxyB
        constructor
        · intro hxC
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hxC
          have hy_eq : y = C[(k + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
            rw [hCNext ⟨k, hk⟩]
            exact (hσ_eq hxyB).symm
          rw [hy_eq]
          exact List.getElem_mem _
        · intro hyC
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hyC
          have hj_m : j < m₀ := hCLen ▸ hj
          let i_prev : ℕ := if j = 0 then m₀ - 1 else j - 1
          have hi_lt : i_prev < C.length := by
            rw [hCLen]; dsimp [i_prev]; split_ifs <;> omega
          have hmod_prev : (i_prev + 1) % C.length = j := by
            rw [hCLen]
            dsimp [i_prev]
            split_ifs with hj0
            · rw [hj0, show m₀ - 1 + 1 = m₀ by omega, Nat.mod_self]
            · rw [show j - 1 + 1 = j by omega, Nat.mod_eq_of_lt hj_m]
          have hσ_prev : σ (C[i_prev]'hi_lt) = C[j]'hj := by
            rw [← hCNext ⟨i_prev, hi_lt⟩]
            simp [hmod_prev]
          have hOut_prev : OutV (C[i_prev]'hi_lt) := by
            rw [hCGet i_prev hi_lt]
            exact hOut_iter i_prev
          have hMem_prev : (C[i_prev]'hi_lt, C[j]'hj) ∈ B_cur := by
            have hm := hσ_mem hOut_prev
            rwa [hσ_prev] at hm
          have hx_eq : x = C[i_prev]'hi_lt :=
            (hBDeg (C[j]'hj)).2.2 x (C[i_prev]'hi_lt) hxyB hMem_prev
          rw [hx_eq]
          exact List.getElem_mem hi_lt

      let B' : List (R3 × R3) :=
        B_cur.filter fun e => !@decide (e.1 ∈ C) (Classical.propDecidable _)
      have hMemB' : ∀ e : R3 × R3, e ∈ B' ↔ e ∈ B_cur ∧ e.1 ∉ C := by
        intro e
        simp only [B', List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
      have hv₀_in_C : v₀ ∈ C := by
        have h0_lt : 0 < C.length := by omega
        have h0_eq : C[0]'h0_lt = v₀ := by simp [C]
        exact h0_eq ▸ List.getElem_mem h0_lt
      have hLenLt : B'.length < m := by
        rw [← hLen]
        change B'.length < B_cur.length
        refine List.length_filter_lt_length_iff_exists.mpr ⟨(v₀, w₀), hv₀_mem, ?_⟩
        simp [hv₀_in_C]
      have hSubB' : ∀ {e : R3 × R3}, e ∈ B' → e ∈ B_cur := fun he => ((hMemB' _).mp he).1
      have hDegB' : ∀ v : R3,
          ((∃ w : R3, (v, w) ∈ B') ↔ (∃ u : R3, (u, v) ∈ B')) ∧
          (∀ w₁ w₂ : R3, (v, w₁) ∈ B' → (v, w₂) ∈ B' → w₁ = w₂) ∧
          (∀ u₁ u₂ : R3, (u₁, v) ∈ B' → (u₂, v) ∈ B' → u₁ = u₂) := by
        intro v
        refine ⟨⟨?_, ?_⟩,
          fun w₁ w₂ h1 h2 => (hBDeg v).2.1 w₁ w₂ (hSubB' h1) (hSubB' h2),
          fun u₁ u₂ h1 h2 => (hBDeg v).2.2 u₁ u₂ (hSubB' h1) (hSubB' h2)⟩
        · rintro ⟨w, hvw'⟩
          obtain ⟨hvwB, hvNotC⟩ := (hMemB' (v, w)).mp hvw'
          obtain ⟨u, huvB⟩ := (hBDeg v).1.mp ⟨w, hvwB⟩
          exact ⟨u, (hMemB' (u, v)).mpr ⟨huvB, fun huC => hvNotC ((hClopenC huvB).mp huC)⟩⟩
        · rintro ⟨u, huv'⟩
          obtain ⟨huvB, huNotC⟩ := (hMemB' (u, v)).mp huv'
          have hvNotC : v ∉ C := fun hvC => huNotC ((hClopenC huvB).mpr hvC)
          obtain ⟨w, hvwB⟩ := (hBDeg v).1.mpr ⟨u, huvB⟩
          exact ⟨w, (hMemB' (v, w)).mpr ⟨hvwB, hvNotC⟩⟩

      obtain ⟨cycles', hValid', hDisj', hPerm'⟩ := ih B'.length hLenLt B' rfl
        (hBNodup.filter _)
        (fun x hx => hBNoLoop x (hSubB' hx))
        (fun x y hxy hyx => hBAnti x y (hSubB' hxy) (hSubB' hyx))
        hDegB'

      refine ⟨C :: cycles', ?_, ?_, ?_⟩
      · intro D hD
        rcases List.mem_cons.mp hD with rfl | hD'
        · exact ⟨hCLen ▸ hm₀_ge3, hCNodup⟩
        · exact hValid' D hD'
      · rw [List.pairwise_cons]
        refine ⟨?_, hDisj'⟩
        intro D hD x hxC hxD
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hxD
        have hk_pos : 0 < D.length := Nat.zero_lt_of_lt hk
        let eD : R3 × R3 := (D[k]'hk, D[(k + 1) % D.length]'(Nat.mod_lt _ hk_pos))
        have heD_cyc : eD ∈ cycleDirEdges D := by
          unfold cycleDirEdges
          exact List.mem_map.mpr ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩
        have heD_flat : eD ∈ cycles'.flatMap cycleDirEdges :=
          List.mem_flatMap.mpr ⟨D, hD, heD_cyc⟩
        have heD_B' : eD ∈ B' := hPerm'.mem_iff.mpr heD_flat
        exact ((hMemB' eD).mp heD_B').2 hxC
      · rw [List.flatMap_cons]
        have hNodupApp : (cycleDirEdges C ++ B').Nodup :=
          hCycEdgesNodup.append (hBNodup.filter _) (fun e heC heB' =>
            ((hMemB' e).mp heB').2 ((hEdgeC_iff e).mp heC).2)
        have hPermSplit : B_cur.Perm (cycleDirEdges C ++ B') := by
          rw [List.perm_ext_iff_of_nodup hBNodup hNodupApp]
          intro e
          rw [List.mem_append, hEdgeC_iff, hMemB']
          by_cases heC : e.1 ∈ C <;> tauto
        exact hPermSplit.trans ((List.Perm.refl (cycleDirEdges C)).append hPerm')

  obtain ⟨cycles, hCycValid, hCycDisj, hCycPerm⟩ :=
    hDigraphDecomp (annBdryEdges K).length (annBdryEdges K) rfl hNodupB hNoLoopB hAntiB hDegB

  
  
  
  let b : ℕ := cycles.length
  let cycSet : List R3 → Set R3 := fun C =>
    {y : R3 | ∃ e ∈ cycleDirEdges C, y ∈ segment ℝ e.1 e.2}
  let S : Fin b → Set R3 := fun i => cycSet (cycles[i.val]'i.isLt)

  have hUnionS : (⋃ i : Fin b, S i) = A₁ ∪ A₂ := by
    rw [← hBdry]
    ext y
    simp only [Set.mem_iUnion, S, cycSet, annBdryCarrier, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, e, he, hy⟩
      refine ⟨e, hCycPerm.mem_iff.mpr ?_, hy⟩
      exact List.mem_flatMap.mpr ⟨cycles[i.val]'i.isLt, List.getElem_mem i.isLt, he⟩
    · rintro ⟨e, heB, hy⟩
      have heFlat : e ∈ cycles.flatMap cycleDirEdges := hCycPerm.mem_iff.mp heB
      obtain ⟨C, hC_mem, heC⟩ := List.mem_flatMap.mp heFlat
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hC_mem
      exact ⟨⟨k, hk⟩, e, heC, hy⟩

  have hS_ne : ∀ i : Fin b, (S i).Nonempty := by
    intro i
    let C := cycles[i.val]'i.isLt
    have hC_valid := hCycValid C (List.getElem_mem i.isLt)
    have h0 : 0 < C.length := by omega
    let e0 : R3 × R3 := (C[0]'h0, C[(0 + 1) % C.length]'(Nat.mod_lt _ h0))
    have he0 : e0 ∈ cycleDirEdges C :=
      List.mem_map.mpr ⟨⟨0, h0⟩, List.mem_finRange _, rfl⟩
    exact ⟨e0.1, e0, he0, left_mem_segment ℝ e0.1 e0.2⟩

  have hClosedSegList : ∀ L : List (R3 × R3),
      IsClosed {y : R3 | ∃ e ∈ L, y ∈ segment ℝ e.1 e.2} := by
    intro L
    induction L with
    | nil =>
      have hEmp : {y : R3 | ∃ e ∈ ([] : List (R3 × R3)), y ∈ segment ℝ e.1 e.2} = ∅ := by
        ext y; simp
      rw [hEmp]
      exact isClosed_empty
    | cons e es ih =>
      have hEq : {y : R3 | ∃ e' ∈ e :: es, y ∈ segment ℝ e'.1 e'.2} =
          segment ℝ e.1 e.2 ∪ {y : R3 | ∃ e' ∈ es, y ∈ segment ℝ e'.1 e'.2} := by
        ext y
        simp only [List.mem_cons, Set.mem_ofPred_eq, Set.mem_union]
        exact ⟨fun ⟨d, hd, hy⟩ => hd.elim (fun h => Or.inl (h ▸ hy)) (fun h => Or.inr ⟨d, h, hy⟩),
          fun h => h.elim (fun hy => ⟨e, Or.inl rfl, hy⟩) (fun ⟨d, hd, hy⟩ => ⟨d, Or.inr hd, hy⟩)⟩
      rw [hEq, ← convexHull_pair e.1 e.2]
      have hFin : ({e.1, e.2} : Set R3).Finite := by simp
      have hComp : IsCompact (convexHull ℝ ({e.1, e.2} : Set R3)) :=
        Set.Finite.isCompact_convexHull (𝕜 := ℝ) hFin
      exact hComp.isClosed.union ih

  have hS_cl : ∀ i : Fin b, IsClosed (S i) := fun i =>
    hClosedSegList (cycleDirEdges (cycles[i.val]'i.isLt))

  have hS_pre : ∀ i : Fin b, IsPreconnected (S i) := by
    intro i
    let C := cycles[i.val]'i.isLt
    have hC_valid := hCycValid C (List.getElem_mem i.isLt)
    have hm_pos : 0 < C.length := by omega
    let vC : ℕ → R3 := fun r => C[r % C.length]'(Nat.mod_lt _ hm_pos)
    let P : ℕ → Set R3 := fun k => {y : R3 | ∃ r < k, y ∈ segment ℝ (vC r) (vC (r + 1))}
    have hP_pre : ∀ k : ℕ, 1 ≤ k → IsPreconnected (P k) := by
      intro k
      induction k with
      | zero => intro hk; omega
      | succ k ihk =>
        intro _
        by_cases hk0 : k = 0
        · subst hk0
          have hP1 : P 1 = segment ℝ (vC 0) (vC 1) := by
            ext y
            simp only [P, Nat.lt_one_iff, Set.mem_ofPred_eq, exists_eq_left]
          rw [hP1]
          exact (convex_segment (vC 0) (vC 1)).isPreconnected
        · have hk1 : 1 ≤ k := by omega
          have hStep : P (k + 1) = P k ∪ segment ℝ (vC k) (vC (k + 1)) := by
            ext y
            simp only [P, Set.mem_ofPred_eq, Set.mem_union]
            constructor
            · rintro ⟨r, hr, hy⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
              · exact Or.inl ⟨r, hlt, hy⟩
              · exact Or.inr hy
            · rintro (⟨r, hr, hy⟩ | hy)
              · exact ⟨r, Nat.lt_succ_of_lt hr, hy⟩
              · exact ⟨k, Nat.lt_succ_self k, hy⟩
          rw [hStep]
          have hv_in_Pk : vC k ∈ P k := by
            refine ⟨k - 1, by omega, ?_⟩
            have hadd : k - 1 + 1 = k := by omega
            rw [hadd]
            exact right_mem_segment ℝ (vC (k - 1)) (vC k)
          exact (ihk hk1).union (vC k) hv_in_Pk (left_mem_segment ℝ (vC k) (vC (k + 1)))
            (convex_segment (vC k) (vC (k + 1))).isPreconnected
    have hvC_lt : ∀ (r : ℕ) (hr : r < C.length), vC r = C[r]'hr := by
      intro r hr
      dsimp only [vC]
      simp [Nat.mod_eq_of_lt hr]
    have hPm_eq : P C.length = S i := by
      ext y
      simp only [P, S, cycSet, cycleDirEdges, List.mem_map, List.mem_finRange, true_and,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨r, hr, hy⟩
        refine ⟨(C[r]'hr, C[(r + 1) % C.length]'(Nat.mod_lt _ hm_pos)), ⟨⟨r, hr⟩, rfl⟩, ?_⟩
        rwa [← hvC_lt r hr]
      · rintro ⟨_, ⟨⟨rv, hrv⟩, rfl⟩, hy⟩
        refine ⟨rv, hrv, ?_⟩
        rwa [hvC_lt rv hrv]
    rw [← hPm_eq]
    exact hP_pre C.length (by omega)

  
  have hHullInter : ∀ {t : AnnTri3}, t ∈ K →
      ∀ {X Y : Set R3}, X ⊆ ({t.1, t.2.1, t.2.2} : Set R3) →
      Y ⊆ ({t.1, t.2.1, t.2.2} : Set R3) →
      convexHull ℝ X ∩ convexHull ℝ Y = convexHull ℝ (X ∩ Y) := by
    intro t ht X Y hX hY
    let _ : DecidableEq R3 := Classical.decEq R3
    let V : Finset R3 := {t.1, t.2.1, t.2.2}
    have hVCoe : (V : Set R3) = {t.1, t.2.1, t.2.2} := by
      ext z; simp [V]
    have hAff3 : AffineIndependent ℝ ![t.1, t.2.1, t.2.2] :=
      affineIndependent_iff_not_collinear_set.mpr (hSurf.2.2.1 t ht)
    let idx : ↥V → Fin 3 := fun x =>
      if x.1 = t.1 then 0 else if x.1 = t.2.1 then 1 else 2
    have hComp : (![t.1, t.2.1, t.2.2] ∘ idx) = (Subtype.val : ↥V → R3) := by
      funext ⟨x, hx⟩
      dsimp only [Function.comp_apply, idx]
      split_ifs with h1 h2
      · exact h1.symm
      · exact h2.symm
      · have hxSet : x ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by rwa [← hVCoe]
        rcases hxSet with rfl | rfl | rfl
        · exact absurd rfl h1
        · exact absurd rfl h2
        · rfl
    have hInj : Function.Injective idx := by
      intro u v huv
      have hval : (![t.1, t.2.1, t.2.2] ∘ idx) u = (![t.1, t.2.1, t.2.2] ∘ idx) v :=
        congrArg ![t.1, t.2.1, t.2.2] huv
      rw [hComp] at hval
      exact Subtype.ext hval
    have hAffV : AffineIndependent ℝ ((↑) : V → R3) := by
      have hEmb := hAff3.comp_embedding ⟨idx, hInj⟩
      change AffineIndependent ℝ (![t.1, t.2.1, t.2.2] ∘ idx) at hEmb
      rwa [hComp] at hEmb
    let FX : Finset R3 := V.filter (fun z => @decide (z ∈ X) (Classical.propDecidable _))
    let FY : Finset R3 := V.filter (fun z => @decide (z ∈ Y) (Classical.propDecidable _))
    have hFX : (FX : Set R3) = X := by
      ext z
      simp only [FX, Finset.coe_filter, decide_eq_true_eq, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun hz => ⟨by rw [← Finset.mem_coe, hVCoe]; exact hX hz, hz⟩⟩
    have hFY : (FY : Set R3) = Y := by
      ext z
      simp only [FY, Finset.coe_filter, decide_eq_true_eq, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun hz => ⟨by rw [← Finset.mem_coe, hVCoe]; exact hY hz, hz⟩⟩
    have hSubFX : FX ⊆ V := by
      intro z hz
      exact (Finset.mem_filter.mp hz).1
    have hSubFY : FY ⊆ V := by
      intro z hz
      exact (Finset.mem_filter.mp hz).1
    have hInter := (hAffV.convexHull_inter hSubFX hSubFY).symm
    rwa [hFX, hFY] at hInter

  have hEdgeTriSub : ∀ {e : R3 × R3}, e ∈ annDirEdges K →
      ∃ t ∈ K, ({e.1, e.2} : Set R3) ⊆ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro e he
    unfold annDirEdges at he
    obtain ⟨t, ht, hmem⟩ := List.mem_flatMap.mp he
    refine ⟨t, ht, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;>
      (intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)

  have hCycEdgeVerts : ∀ {C : List R3} {e : R3 × R3},
      e ∈ cycleDirEdges C → e.1 ∈ C ∧ e.2 ∈ C := by
    intro C e he
    unfold cycleDirEdges at he
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp he
    exact ⟨List.getElem_mem r.isLt, List.getElem_mem _⟩

  have hS_disj : ∀ i j : Fin b, i ≠ j → Disjoint (S i) (S j) := by
    intro i j hij
    have hPair := List.pairwise_iff_getElem.mp hCycDisj
    have hVertDisj : ∀ x : R3, x ∈ cycles[i.val]'i.isLt → x ∉ cycles[j.val]'j.isLt := by
      intro x hxi hxj
      rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact hPair i.val j.val i.isLt j.isLt hlt x hxi hxj
      · exact hij (Fin.ext heq)
      · exact hPair j.val i.val j.isLt i.isLt hgt x hxj hxi
    rw [Set.disjoint_left]
    rintro p ⟨e₁, he₁, hp₁⟩ ⟨e₂, he₂, hp₂⟩
    have he₁B : e₁ ∈ annDirEdges K :=
      ((hMemBdry e₁).mp (hCycPerm.mem_iff.mpr
        (List.mem_flatMap.mpr ⟨cycles[i.val]'i.isLt, List.getElem_mem i.isLt, he₁⟩))).1
    have he₂B : e₂ ∈ annDirEdges K :=
      ((hMemBdry e₂).mp (hCycPerm.mem_iff.mpr
        (List.mem_flatMap.mpr ⟨cycles[j.val]'j.isLt, List.getElem_mem j.isLt, he₂⟩))).1
    obtain ⟨t₁, ht₁, hSub₁⟩ := hEdgeTriSub he₁B
    obtain ⟨t₂, ht₂, hSub₂⟩ := hEdgeTriSub he₂B
    let W₁ : Set R3 := {t₁.1, t₁.2.1, t₁.2.2}
    let W₂ : Set R3 := {t₂.1, t₂.2.1, t₂.2.2}
    let E₁ : Set R3 := {e₁.1, e₁.2}
    let E₂ : Set R3 := {e₂.1, e₂.2}
    rw [← convexHull_pair e₁.1 e₁.2] at hp₁
    rw [← convexHull_pair e₂.1 e₂.2] at hp₂
    have hpTri₁ : p ∈ annTriSet t₁ := convexHull_mono hSub₁ hp₁
    have hpTri₂ : p ∈ annTriSet t₂ := convexHull_mono hSub₂ hp₂
    have hpW12 : p ∈ convexHull ℝ (W₁ ∩ W₂) := by
      have hpInt : p ∈ annTriSet t₁ ∩ annTriSet t₂ := ⟨hpTri₁, hpTri₂⟩
      rwa [hSurf.2.2.2.1 t₁ ht₁ t₂ ht₂] at hpInt
    have hpE1W2 : p ∈ convexHull ℝ (E₁ ∩ W₂) := by
      have hp1 : p ∈ convexHull ℝ E₁ ∩ convexHull ℝ (W₁ ∩ W₂) := ⟨hp₁, hpW12⟩
      rw [hHullInter ht₁ hSub₁ Set.inter_subset_left] at hp1
      have hSubEW : E₁ ∩ (W₁ ∩ W₂) ⊆ E₁ ∩ W₂ := by
        intro z hz
        exact ⟨hz.1, hz.2.2⟩
      exact convexHull_mono hSubEW hp1
    have hpE1E2 : p ∈ convexHull ℝ ((E₁ ∩ W₂) ∩ E₂) := by
      have hp2 : p ∈ convexHull ℝ (E₁ ∩ W₂) ∩ convexHull ℝ E₂ := ⟨hpE1W2, hp₂⟩
      rwa [hHullInter ht₂ Set.inter_subset_right hSub₂] at hp2
    have hEmp : (E₁ ∩ W₂) ∩ E₂ = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨hzE₁, _⟩ hzE₂
      obtain ⟨h1a, h1b⟩ := hCycEdgeVerts he₁
      obtain ⟨h2a, h2b⟩ := hCycEdgeVerts he₂
      have hzCi : z ∈ cycles[i.val]'i.isLt := by
        rcases hzE₁ with rfl | rfl <;> assumption
      have hzCj : z ∈ cycles[j.val]'j.isLt := by
        rcases hzE₂ with rfl | rfl <;> assumption
      exact hVertDisj z hzCi hzCj
    rw [hEmp, convexHull_empty] at hpE1E2
    exact hpE1E2

  
  have hS_dichot : ∀ i : Fin b, S i ⊆ A₁ ∨ S i ⊆ A₂ := by
    intro i
    have hSub : S i ⊆ A₁ ∪ A₂ := by
      intro y hy
      rw [← hUnionS]
      exact Set.mem_iUnion.mpr ⟨i, hy⟩
    obtain ⟨x, hx⟩ := hS_ne i
    rcases hSub hx with hx₁ | hx₂
    · exact Or.inl (hClosedDichotomy (hS_pre i) hCl₁ hCl₂ hDisj hSub ⟨x, hx, hx₁⟩)
    · refine Or.inr (hClosedDichotomy (hS_pre i) hCl₂ hCl₁ hDisj.symm ?_ ⟨x, hx, hx₂⟩)
      intro z hz
      exact (hSub hz).symm

  have hUniqueIdx : ∀ {B₁ B₂ : Set R3},
      IsClosed B₁ → IsClosed B₂ → B₁.Nonempty → IsPreconnected B₁ →
      Disjoint B₁ B₂ → (⋃ i : Fin b, S i) = B₁ ∪ B₂ →
      (∀ i : Fin b, S i ⊆ B₁ ∨ S i ⊆ B₂) →
      ∃ i₀ : Fin b, S i₀ ⊆ B₁ ∧ ∀ j : Fin b, S j ⊆ B₁ → j = i₀ := by
    intro B₁ B₂ _ _ ⟨p₀, hp₀⟩ hPreB₁ hDisjB hCov hDic
    have hp₀_un : p₀ ∈ ⋃ i : Fin b, S i := by
      rw [hCov]; exact Or.inl hp₀
    obtain ⟨i₀, hp₀_S⟩ := Set.mem_iUnion.mp hp₀_un
    have hSi₀ : S i₀ ⊆ B₁ := by
      rcases hDic i₀ with h1 | h2
      · exact h1
      · exfalso; exact Set.disjoint_left.mp hDisjB hp₀ (h2 hp₀_S)
    let Rest : Set R3 := ⋃ k ∈ (Finset.univ.erase i₀ : Finset (Fin b)), S k
    have hClRest : IsClosed Rest := isClosed_biUnion_finset (fun k _ => hS_cl k)
    have hDisjRest : Disjoint (S i₀) Rest := by
      rw [Set.disjoint_left]
      intro z hz₀ hzR
      simp only [Rest, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true] at hzR
      obtain ⟨k, hk_ne, hzk⟩ := hzR
      exact Set.disjoint_left.mp (hS_disj i₀ k hk_ne.symm) hz₀ hzk
    have hCovB₁ : B₁ ⊆ S i₀ ∪ Rest := by
      intro z hzB₁
      have hzUn : z ∈ ⋃ k : Fin b, S k := by rw [hCov]; exact Or.inl hzB₁
      obtain ⟨k, hzk⟩ := Set.mem_iUnion.mp hzUn
      by_cases hk : k = i₀
      · exact Or.inl (hk ▸ hzk)
      · refine Or.inr ?_
        simp only [Rest, Set.mem_iUnion]
        exact ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩, hzk⟩
    have hB₁_sub : B₁ ⊆ S i₀ :=
      hClosedDichotomy hPreB₁ (hS_cl i₀) hClRest hDisjRest hCovB₁ ⟨p₀, hp₀, hp₀_S⟩
    refine ⟨i₀, hSi₀, ?_⟩
    intro j hj
    by_contra hj_ne
    obtain ⟨q, hq⟩ := hS_ne j
    exact Set.disjoint_left.mp (hS_disj j i₀ hj_ne) hq (hB₁_sub (hj hq))

  obtain ⟨i₁, hi₁_sub, hi₁_uniq⟩ :=
    hUniqueIdx hCl₁ hCl₂ hNe₁ hPre₁ hDisj hUnionS hS_dichot
  obtain ⟨i₂, hi₂_sub, hi₂_uniq⟩ :=
    hUniqueIdx hCl₂ hCl₁ hNe₂ hPre₂ hDisj.symm
      (hUnionS.trans (Set.union_comm A₁ A₂))
      (fun i => (hS_dichot i).symm)

  have hi₁_ne_i₂ : i₁ ≠ i₂ := by
    intro hEq
    obtain ⟨x, hx⟩ := hS_ne i₁
    exact Set.disjoint_left.mp hDisj (hi₁_sub hx) (hi₂_sub (hEq ▸ hx))

  have hUnivEq : (Finset.univ : Finset (Fin b)) = {i₁, i₂} := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases hS_dichot j with hj₁ | hj₂
    · exact Or.inl (hi₁_uniq j hj₁)
    · exact Or.inr (hi₂_uniq j hj₂)

  have hb_eq_2 : cycles.length = 2 := by
    change b = 2
    calc b = (Finset.univ : Finset (Fin b)).card := (Finset.card_fin b).symm
      _ = ({i₁, i₂} : Finset (Fin b)).card := congrArg Finset.card hUnivEq
      _ = 2 := Finset.card_pair hi₁_ne_i₂

  
  
  
  refine ⟨hSkelConn, ?_⟩
  rcases cycles with _ | ⟨C₀, _ | ⟨C₁, _ | ⟨C₂, rest⟩⟩⟩
  · simp at hb_eq_2
  · simp at hb_eq_2
  · obtain ⟨hLen₀, hNodup₀⟩ := hCycValid C₀ (by simp)
    obtain ⟨hLen₁, hNodup₁⟩ := hCycValid C₁ (by simp)
    have hDisj₀₁ : ∀ x ∈ C₀, x ∉ C₁ := (List.pairwise_cons.mp hCycDisj).1 C₁ (by simp)
    have hFlat : ([C₀, C₁] : List (List R3)).flatMap cycleDirEdges =
        cycleDirEdges C₀ ++ cycleDirEdges C₁ := by simp
    rw [hFlat] at hCycPerm
    exact ⟨C₀, C₁, hLen₀, hLen₁, hNodup₀, hNodup₁, hDisj₀₁, hCycPerm⟩
  · simp at hb_eq_2


theorem cap_two_bdry_cycles_to_closed_comb_surf : ∀ (K : List AnnTri3) (C₀ C₁ : List R3),
      K ≠ [] →
      IsOrientedTriSurf2 K →
      (∀ u ∈ annSurfVerts K, ∀ w ∈ annSurfVerts K,
        Relation.ReflTransGen
          (fun x y => (x, y) ∈ annDirEdges K ∨ (y, x) ∈ annDirEdges K) u w) →
      IsBdryCycleDecomposition K C₀ C₁ →
      ∃ (nV : ℕ) (tris : List (CombTri nV)),
        IsClosedOriSurf2 nV tris ∧
        annNegTwoChi K = (tris.length : ℤ) - 2 * (nV : ℤ) + 4 :=
by
  intro K C₀ C₁ hKne hSurf hSkelConn hCyc
  obtain ⟨hK_nodup, hEdgesK_nodup, hK_noncoll, _, hK_fans⟩ := hSurf
  obtain ⟨hC₀_len, hC₁_len, hC₀_nodup, hC₁_nodup, hC_disj, hBdryK_perm⟩ := hCyc

  
  have hMod_ne_self : ∀ {m i : ℕ}, 3 ≤ m → i < m → (i + 1) % m ≠ i := by
    intro m i hm hi
    by_cases hlt : i + 1 < m
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have heq : i + 1 = m := by omega
      rw [heq, Nat.mod_self]; omega

  have hMod_succ_inj : ∀ {m i j : ℕ}, 3 ≤ m → i < m → j < m →
      (i + 1) % m = (j + 1) % m → i = j := by
    intro m i j hm hi hj hEq
    by_cases hi1 : i + 1 < m <;> by_cases hj1 : j + 1 < m
    · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hEq; omega
    · have hj_eq : j + 1 = m := by omega
      rw [Nat.mod_eq_of_lt hi1, hj_eq, Nat.mod_self] at hEq; omega
    · have hi_eq : i + 1 = m := by omega
      rw [hi_eq, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hEq; omega
    · omega

  have hMod_prev : ∀ {m r : ℕ}, 3 ≤ m → r < m →
      (r + m - 1) % m < m ∧ (((r + m - 1) % m) + 1) % m = r := by
    intro m r hm hr
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    by_cases hr0 : r = 0
    · subst hr0
      have h1 : (0 + m - 1) % m = m - 1 := by
        rw [show 0 + m - 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      rw [h1, show m - 1 + 1 = m by omega, Nat.mod_self]
    · have h1 : (r + m - 1) % m = r - 1 := by
        rw [show r + m - 1 = (r - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, show r - 1 + 1 = r by omega, Nat.mod_eq_of_lt hr]

  
  
  
  let verts : List R3 := annSurfVerts K
  let V : ℕ := verts.length

  have hVerts_nodup : verts.Nodup := by
    dsimp only [verts, annSurfVerts]
    exact @List.nodup_dedup R3 (Classical.decEq R3) _

  have hMem_verts_iff : ∀ x : R3, x ∈ verts ↔
      ∃ t ∈ K, x = t.1 ∨ x = t.2.1 ∨ x = t.2.2 := by
    intro x
    dsimp only [verts, annSurfVerts]
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    simp only [List.mem_cons, List.not_mem_nil, or_false]

  obtain ⟨t_init, ht_init⟩ := List.exists_mem_of_ne_nil K hKne
  have hV_pos : 0 < V :=
    List.length_pos_of_mem ((hMem_verts_iff t_init.1).mpr ⟨t_init, ht_init, Or.inl rfl⟩)

  let g : Fin V → R3 := fun u => verts[u.val]'u.isLt
  have hg_inj : Function.Injective g := by
    intro u₁ u₂ hEq
    exact Fin.ext ((hVerts_nodup.getElem_inj_iff (hi := u₁.isLt) (hj := u₂.isLt)).mp hEq)
  have hg_mem : ∀ u : Fin V, g u ∈ verts := fun u => List.getElem_mem u.isLt

  let idx : R3 → Fin V := fun x =>
    @dite (Fin V) (x ∈ verts) (Classical.propDecidable _)
      (fun hx => ⟨(List.mem_iff_getElem.mp hx).choose, (List.mem_iff_getElem.mp hx).choose_spec.1⟩)
      (fun _ => ⟨0, hV_pos⟩)

  have hg_idx : ∀ {x : R3}, x ∈ verts → g (idx x) = x := by
    intro x hx
    dsimp only [g, idx]
    simp only [hx, ↓reduceDIte]
    exact (List.mem_iff_getElem.mp hx).choose_spec.2

  have hidx_g : ∀ u : Fin V, idx (g u) = u :=
    fun u => hg_inj (hg_idx (hg_mem u))

  have ht_verts : ∀ t ∈ K, t.1 ∈ verts ∧ t.2.1 ∈ verts ∧ t.2.2 ∈ verts := by
    intro t ht
    exact ⟨(hMem_verts_iff t.1).mpr ⟨t, ht, Or.inl rfl⟩,
           (hMem_verts_iff t.2.1).mpr ⟨t, ht, Or.inr (Or.inl rfl)⟩,
           (hMem_verts_iff t.2.2).mpr ⟨t, ht, Or.inr (Or.inr rfl)⟩⟩

  have he_verts : ∀ e ∈ annDirEdges K, e.1 ∈ verts ∧ e.2 ∈ verts := by
    intro e he
    rw [annDirEdges, List.mem_flatMap] at he
    rcases he with ⟨t, ht, he_t⟩
    obtain ⟨h1, h2, h3⟩ := ht_verts t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
    rcases he_t with rfl | rfl | rfl
    · exact ⟨h1, h2⟩
    · exact ⟨h2, h3⟩
    · exact ⟨h3, h1⟩

  have hC₀_verts : ∀ x ∈ C₀, x ∈ verts := by
    intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    let i_fin : Fin C₀.length := ⟨i, hi⟩
    have hmem_cyc : (C₀[i], C₀[(i + 1) % C₀.length]'(Nat.mod_lt _ (by omega))) ∈ cycleDirEdges C₀ := by
      dsimp only [cycleDirEdges]
      exact List.mem_map.mpr ⟨i_fin, List.mem_finRange i_fin, rfl⟩
    have hmem_bdry : (C₀[i], C₀[(i + 1) % C₀.length]'(Nat.mod_lt _ (by omega))) ∈ annBdryEdges K :=
      hBdryK_perm.mem_iff.mpr (List.mem_append_left _ hmem_cyc)
    exact (he_verts _ (List.mem_of_mem_filter hmem_bdry)).1

  have hC₁_verts : ∀ x ∈ C₁, x ∈ verts := by
    intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    let i_fin : Fin C₁.length := ⟨i, hi⟩
    have hmem_cyc : (C₁[i], C₁[(i + 1) % C₁.length]'(Nat.mod_lt _ (by omega))) ∈ cycleDirEdges C₁ := by
      dsimp only [cycleDirEdges]
      exact List.mem_map.mpr ⟨i_fin, List.mem_finRange i_fin, rfl⟩
    have hmem_bdry : (C₁[i], C₁[(i + 1) % C₁.length]'(Nat.mod_lt _ (by omega))) ∈ annBdryEdges K :=
      hBdryK_perm.mem_iff.mpr (List.mem_append_right _ hmem_cyc)
    exact (he_verts _ (List.mem_of_mem_filter hmem_bdry)).1

  have hArrow_verts : ∀ (v : R3) (p : R3 × R3), p ∈ annLinkArrows K v → p.1 ∈ verts ∧ p.2 ∈ verts := by
    intro v p hp
    rw [annLinkArrows, List.mem_filterMap] at hp
    rcases hp with ⟨t, ht, hopt⟩
    obtain ⟨h1, h2, h3⟩ := ht_verts t ht
    split_ifs at hopt with hc1 hc2 hc3
    · injection hopt with hEq; subst hEq; exact ⟨h2, h3⟩
    · injection hopt with hEq; subst hEq; exact ⟨h3, h1⟩
    · injection hopt with hEq; subst hEq; exact ⟨h1, h2⟩

  let cycPairs : ∀ {n : ℕ}, List (Fin n) → List (Fin n × Fin n) := fun us =>
    (List.finRange us.length).map fun i =>
      (us[i.val]'i.isLt,
       us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))

  let chnPairs : ∀ {n : ℕ}, List (Fin n) → List (Fin n × Fin n) := fun us =>
    (List.finRange (us.length - 1)).map fun i =>
      (us[i.val]'(by omega), us[i.val + 1]'(by omega))

  let K₀ : List (CombTri V) := K.map fun t => (idx t.1, idx t.2.1, idx t.2.2)
  let γ₀ : List (Fin V) := C₀.map idx
  let γ₁ : List (Fin V) := C₁.map idx
  let bdryEdges₀ : List (Fin V × Fin V) :=
    (combDirEdges K₀).filter fun e => decide ((e.2, e.1) ∉ combDirEdges K₀)

  let mapTriG : CombTri V → AnnTri3 := fun t => (g t.1, g t.2.1, g t.2.2)

  have hK₀_map : K₀.map mapTriG = K := by
    dsimp only [K₀, mapTriG]
    rw [List.map_map]
    conv_rhs => rw [← List.map_id K]
    refine List.map_congr_left fun t ht => ?_
    obtain ⟨h1, h2, h3⟩ := ht_verts t ht
    exact Prod.ext (hg_idx h1) (Prod.ext (hg_idx h2) (hg_idx h3))

  have hγ₀_map : γ₀.map g = C₀ := by
    dsimp only [γ₀]
    rw [List.map_map]
    conv_rhs => rw [← List.map_id C₀]
    exact List.map_congr_left fun x hx => hg_idx (hC₀_verts x hx)

  have hγ₁_map : γ₁.map g = C₁ := by
    dsimp only [γ₁]
    rw [List.map_map]
    conv_rhs => rw [← List.map_id C₁]
    exact List.map_congr_left fun x hx => hg_idx (hC₁_verts x hx)

  have hDir_push : ∀ L : List (CombTri V),
      (combDirEdges L).map (Prod.map g g) = annDirEdges (L.map mapTriG) := by
    intro L
    dsimp only [annDirEdges, combDirEdges, mapTriG]
    rw [List.flatMap_map, List.map_flatMap]
    rfl

  have hDir₀_map : (combDirEdges K₀).map (Prod.map g g) = annDirEdges K := by
    rw [hDir_push K₀, hK₀_map]

  have hInj_gg : Function.Injective (Prod.map g g) := hg_inj.prodMap hg_inj

  have hDir₀_mem : ∀ e : Fin V × Fin V, (g e.1, g e.2) ∈ annDirEdges K ↔ e ∈ combDirEdges K₀ := by
    intro e
    rw [← hDir₀_map]
    exact List.mem_map_of_injective hInj_gg

  have hBdry₀_map : bdryEdges₀.map (Prod.map g g) = annBdryEdges K := by
    have hOuter : annBdryEdges K =
        ((combDirEdges K₀).map (Prod.map g g)).filter
          (fun e => @decide ((e.2, e.1) ∉ annDirEdges K) (Classical.propDecidable _)) := by
      unfold annBdryEdges
      congr 1
      exact hDir₀_map.symm
    rw [hOuter, List.filter_map]
    dsimp only [bdryEdges₀]
    congr 1
    refine List.filter_congr fun e _ => ?_
    dsimp only [Function.comp, Prod.map]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact not_congr (hDir₀_mem (e.2, e.1)).symm

  have hArrows_push : ∀ (L : List (CombTri V)) (v : Fin V),
      (combLinkArrows L v).map (Prod.map g g) = annLinkArrows (L.map mapTriG) (g v) := by
    intro L v
    dsimp only [combLinkArrows, annLinkArrows, mapTriG]
    rw [List.map_filterMap, List.filterMap_map]
    refine List.filterMap_congr fun t _ => ?_
    dsimp only [Function.comp]
    simp only [decide_eq_true_eq, hg_inj.eq_iff]
    split_ifs <;> rfl

  have hArrows₀_map : ∀ v : Fin V,
      (combLinkArrows K₀ v).map (Prod.map g g) = annLinkArrows K (g v) := by
    intro v
    rw [hArrows_push K₀ v, hK₀_map]

  have hCycPairs_mapG : ∀ (us : List (Fin V)) (L_R3 : List R3),
      us.map g = L_R3 →
      (cycPairs us).map (Prod.map g g) =
        (List.finRange L_R3.length).map fun i =>
          (L_R3[i.val]'i.isLt,
           L_R3[(i.val + 1) % L_R3.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
    rintro us _ rfl
    refine List.ext_getElem (by simp [cycPairs]) fun i h₁ h₂ => ?_
    simp [cycPairs]

  have hChnPairs_mapG : ∀ (us : List (Fin V)) (L_R3 : List R3),
      us.map g = L_R3 →
      (chnPairs us).map (Prod.map g g) =
        (List.finRange (L_R3.length - 1)).map fun i =>
          (L_R3[i.val]'(by omega), L_R3[i.val + 1]'(by omega)) := by
    rintro us _ rfl
    refine List.ext_getElem (by simp [chnPairs]) fun i h₁ h₂ => ?_
    simp [chnPairs]

  have hK₀_ne : K₀ ≠ [] := by
    intro hNil
    have : K = [] := by rw [← hK₀_map, hNil]; rfl
    exact hKne this

  have hK₀_nodup : K₀.Nodup := List.Nodup.of_map mapTriG (hK₀_map.symm ▸ hK_nodup)

  have hK₀_distinct : ∀ t ∈ K₀, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    intro t ht
    have ht_K : mapTriG t ∈ K := hK₀_map ▸ List.mem_map_of_mem ht
    have hnc := hK_noncoll (mapTriG t) ht_K
    dsimp only [mapTriG] at hnc
    refine ⟨?_, ?_, ?_⟩
    · intro hEq
      apply hnc
      have hSet : ({g t.1, g t.2.1, g t.2.2} : Set R3) = {g t.2.1, g t.2.2} := by
        ext x; simp [hEq]
      rw [hSet]
      exact collinear_pair ℝ (g t.2.1) (g t.2.2)
    · intro hEq
      apply hnc
      have hSet : ({g t.1, g t.2.1, g t.2.2} : Set R3) = {g t.1, g t.2.2} := by
        ext x; simp [hEq]
      rw [hSet]
      exact collinear_pair ℝ (g t.1) (g t.2.2)
    · intro hEq
      apply hnc
      have hSet : ({g t.1, g t.2.1, g t.2.2} : Set R3) = {g t.1, g t.2.1} := by
        ext x; simp [hEq]; exact or_comm
      rw [hSet]
      exact collinear_pair ℝ (g t.1) (g t.2.1)

  have hDir₀_nodup : (combDirEdges K₀).Nodup :=
    List.Nodup.of_map (Prod.map g g) (hDir₀_map.symm ▸ hEdgesK_nodup)

  have hγ₀_len : 3 ≤ γ₀.length := by simpa [γ₀] using hC₀_len
  have hγ₁_len : 3 ≤ γ₁.length := by simpa [γ₁] using hC₁_len
  have hγ₀_nodup : γ₀.Nodup := List.Nodup.of_map g (hγ₀_map.symm ▸ hC₀_nodup)
  have hγ₁_nodup : γ₁.Nodup := List.Nodup.of_map g (hγ₁_map.symm ▸ hC₁_nodup)
  have hγ_disj : ∀ u ∈ γ₀, u ∉ γ₁ := by
    intro u hu₀ hu₁
    exact hC_disj (g u) (hγ₀_map ▸ List.mem_map_of_mem hu₀) (hγ₁_map ▸ List.mem_map_of_mem hu₁)

  have hBdry₀_perm : bdryEdges₀.Perm (cycPairs γ₀ ++ cycPairs γ₁) := by
    apply (List.map_perm_map_iff hInj_gg).mp
    rw [hBdry₀_map, List.map_append, hCycPairs_mapG γ₀ C₀ hγ₀_map, hCycPairs_mapG γ₁ C₁ hγ₁_map]
    exact hBdryK_perm

  have hFans₀ : ∀ v : Fin V, ∃ us : List (Fin V), us.Nodup ∧ v ∉ us ∧
      ((3 ≤ us.length ∧ (combLinkArrows K₀ v).Perm (cycPairs us)) ∨
       (2 ≤ us.length ∧ (combLinkArrows K₀ v).Perm (chnPairs us))) := by
    intro v
    obtain ⟨us_R3, hus_nd, hv_not, hBranch⟩ := hK_fans (g v) (hg_mem v)
    have hus_verts : ∀ w ∈ us_R3, w ∈ verts := by
      intro w hw
      rcases List.mem_iff_getElem.mp hw with ⟨j, hj, rfl⟩
      rcases hBranch with ⟨hlen3, hPerm_cyc⟩ | ⟨hlen2, hPerm_chn⟩
      · let j_fin : Fin us_R3.length := ⟨j, hj⟩
        have hmem_pair :
            (us_R3[j], us_R3[(j + 1) % us_R3.length]'(Nat.mod_lt _ (by omega))) ∈
              annLinkArrows K (g v) :=
          hPerm_cyc.mem_iff.mpr (List.mem_map.mpr ⟨j_fin, List.mem_finRange j_fin, rfl⟩)
        exact (hArrow_verts (g v) _ hmem_pair).1
      · by_cases hj_lt : j < us_R3.length - 1
        · let j_fin : Fin (us_R3.length - 1) := ⟨j, hj_lt⟩
          have hmem_pair : (us_R3[j], us_R3[j + 1]'(by omega)) ∈ annLinkArrows K (g v) :=
            hPerm_chn.mem_iff.mpr (List.mem_map.mpr ⟨j_fin, List.mem_finRange j_fin, rfl⟩)
          exact (hArrow_verts (g v) _ hmem_pair).1
        · have hj_eq : j = us_R3.length - 1 := by omega
          let jp_fin : Fin (us_R3.length - 1) := ⟨j - 1, by omega⟩
          have hmem_pair :
              (us_R3[j - 1]'(by omega), us_R3[(j - 1) + 1]'(by omega)) ∈ annLinkArrows K (g v) :=
            hPerm_chn.mem_iff.mpr (List.mem_map.mpr ⟨jp_fin, List.mem_finRange jp_fin, rfl⟩)
          have h2 := (hArrow_verts (g v) _ hmem_pair).2
          simpa only [show j - 1 + 1 = j by omega] using h2
    let us : List (Fin V) := us_R3.map idx
    have hus_map : us.map g = us_R3 := by
      dsimp only [us]
      rw [List.map_map]
      conv_rhs => rw [← List.map_id us_R3]
      exact List.map_congr_left fun w hw => hg_idx (hus_verts w hw)
    refine ⟨us, List.Nodup.of_map g (hus_map.symm ▸ hus_nd), ?_, ?_⟩
    · intro hv_in
      exact hv_not (hus_map ▸ List.mem_map_of_mem hv_in)
    · rcases hBranch with ⟨hlen3, hPerm_cyc⟩ | ⟨hlen2, hPerm_chn⟩
      · left
        refine ⟨by simpa [us] using hlen3, (List.map_perm_map_iff hInj_gg).mp ?_⟩
        rw [hArrows₀_map v, hCycPairs_mapG us us_R3 hus_map]
        exact hPerm_cyc
      · right
        refine ⟨by simpa [us] using hlen2, (List.map_perm_map_iff hInj_gg).mp ?_⟩
        rw [hArrows₀_map v, hChnPairs_mapG us us_R3 hus_map]
        exact hPerm_chn

  have hSkel₀ : ∀ u w : Fin V,
      Relation.ReflTransGen
        (fun x y => (x, y) ∈ combDirEdges K₀ ∨ (y, x) ∈ combDirEdges K₀) u w := by
    let R_K := fun x y : R3 => (x, y) ∈ annDirEdges K ∨ (y, x) ∈ annDirEdges K
    let R_0 := fun x y : Fin V => (x, y) ∈ combDirEdges K₀ ∨ (y, x) ∈ combDirEdges K₀
    have hLift : ∀ {x y : R3}, Relation.ReflTransGen R_K x y → x ∈ verts →
        y ∈ verts ∧ Relation.ReflTransGen R_0 (idx x) (idx y) := by
      intro x y hRT hx
      induction hRT with
      | refl => exact ⟨hx, Relation.ReflTransGen.refl⟩
      | @tail y' z' _ hyz ih =>
        obtain ⟨hy_v, hRT₀⟩ := ih
        have hz_v : z' ∈ verts := by
          rcases hyz with h1 | h2
          · exact (he_verts _ h1).2
          · exact (he_verts _ h2).1
        refine ⟨hz_v, Relation.ReflTransGen.tail hRT₀ ?_⟩
        rcases hyz with h1 | h2
        · left
          apply (hDir₀_mem (idx y', idx z')).mp
          simpa only [hg_idx hy_v, hg_idx hz_v] using h1
        · right
          apply (hDir₀_mem (idx z', idx y')).mp
          simpa only [hg_idx hz_v, hg_idx hy_v] using h2
    intro u w
    have h := (hLift (hSkelConn (g u) (hg_mem u) (g w) (hg_mem w)) (hg_mem u)).2
    rwa [hidx_g u, hidx_g w] at h

  have hChi₀ : annNegTwoChi K = (K₀.length : ℤ) + (bdryEdges₀.length : ℤ) - 2 * (V : ℤ) := by
    dsimp only [annNegTwoChi, V, verts]
    have hlenK : K₀.length = K.length := by simp [K₀]
    have hlenB : bdryEdges₀.length = (annBdryEdges K).length := by
      rw [← hBdry₀_map, List.length_map]
    rw [hlenK, hlenB]

  
  
  
  let nV : ℕ := V + 2
  let emb : Fin V → Fin nV := fun u => ⟨u.val, by omega⟩
  have hemb_inj : Function.Injective emb := fun a b h => Fin.ext (Fin.mk.inj h)
  have hemb_lt : ∀ u : Fin V, (emb u).val < V := fun u => u.isLt

  let c₀ : Fin nV := ⟨V, by omega⟩
  let c₁ : Fin nV := ⟨V + 1, by omega⟩

  let coneTris : Fin nV → List (Fin nV) → List (CombTri nV) := fun c ws =>
    (List.finRange ws.length).map fun i =>
      (ws[(i.val + 1) % ws.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)),
       ws[i.val]'i.isLt,
       c)

  let tris_K : List (CombTri nV) := K₀.map fun t => (emb t.1, emb t.2.1, emb t.2.2)
  let ws₀ : List (Fin nV) := γ₀.map emb
  let ws₁ : List (Fin nV) := γ₁.map emb
  let tris_0 : List (CombTri nV) := coneTris c₀ ws₀
  let tris_1 : List (CombTri nV) := coneTris c₁ ws₁
  let tris : List (CombTri nV) := tris_K ++ tris_0 ++ tris_1

  have hws₀_len : 3 ≤ ws₀.length := by simpa [ws₀] using hγ₀_len
  have hws₁_len : 3 ≤ ws₁.length := by simpa [ws₁] using hγ₁_len
  have hws₀_nodup : ws₀.Nodup := hγ₀_nodup.map hemb_inj
  have hws₁_nodup : ws₁.Nodup := hγ₁_nodup.map hemb_inj
  have hws₀_lt : ∀ w ∈ ws₀, w.val < V := by
    intro w hw; rcases List.mem_map.mp hw with ⟨u, _, rfl⟩; exact u.isLt
  have hws₁_lt : ∀ w ∈ ws₁, w.val < V := by
    intro w hw; rcases List.mem_map.mp hw with ⟨u, _, rfl⟩; exact u.isLt
  have hc₀_not_ws₀ : c₀ ∉ ws₀ := fun h => Nat.lt_irrefl V (hws₀_lt c₀ h)
  have hc₀_not_ws₁ : c₀ ∉ ws₁ := fun h => Nat.lt_irrefl V (hws₁_lt c₀ h)
  have hc₁_not_ws₀ : c₁ ∉ ws₀ := fun h => by have := hws₀_lt c₁ h; dsimp [c₁] at this; omega
  have hc₁_not_ws₁ : c₁ ∉ ws₁ := fun h => by have := hws₁_lt c₁ h; dsimp [c₁] at this; omega
  have hws_disj : ∀ w ∈ ws₀, w ∉ ws₁ := by
    intro w hw₀ hw₁
    rcases List.mem_map.mp hw₀ with ⟨u₀, hu₀, rfl⟩
    rcases List.mem_map.mp hw₁ with ⟨u₁, hu₁, hEq⟩
    exact hγ_disj u₀ hu₀ (hemb_inj hEq ▸ hu₁)

  have hCycPairs_emb : ∀ γ : List (Fin V),
      cycPairs (γ.map emb) = (cycPairs γ).map (Prod.map emb emb) := by
    intro γ
    refine List.ext_getElem (by simp [cycPairs]) fun i h₁ h₂ => ?_
    simp [cycPairs]

  have hChnPairs_emb : ∀ us : List (Fin V),
      chnPairs (us.map emb) = (chnPairs us).map (Prod.map emb emb) := by
    intro us
    refine List.ext_getElem (by simp [chnPairs]) fun i h₁ h₂ => ?_
    simp [chnPairs]

  
  have hCone_nodup : ∀ (c : Fin nV) (ws : List (Fin nV)),
      ws.Nodup → (coneTris c ws).Nodup := by
    intro c ws hnd
    dsimp only [coneTris]
    refine List.Nodup.map ?_ (List.nodup_finRange ws.length)
    intro i j hEq
    have h2 : ws[i.val]'i.isLt = ws[j.val]'j.isLt := by injection hEq with _ hEq2; injection hEq2
    exact Fin.ext ((hnd.getElem_inj_iff (hi := i.isLt) (hj := j.isLt)).mp h2)

  have hCone_distinct : ∀ (c : Fin nV) (ws : List (Fin nV)),
      ws.Nodup → 3 ≤ ws.length → c ∉ ws →
      ∀ t ∈ coneTris c ws, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    intro c ws hnd hlen hc t ht
    dsimp only [coneTris] at ht
    rcases List.mem_map.mp ht with ⟨i, _, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hEq
      have hIdx := (hnd.getElem_inj_iff
        (hi := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) (hj := i.isLt)).mp hEq
      exact hMod_ne_self hlen i.isLt hIdx
    · intro hEq
      dsimp only at hEq
      exact hc (hEq ▸ List.getElem_mem i.isLt)
    · intro hEq
      dsimp only at hEq
      exact hc (hEq.symm ▸ List.getElem_mem (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))

  have hCone_edges_nodup : ∀ (c : Fin nV) (ws : List (Fin nV)),
      ws.Nodup → 3 ≤ ws.length → c ∉ ws →
      (combDirEdges (coneTris c ws)).Nodup := by
    intro c ws hnd hlen hc
    dsimp only [combDirEdges, coneTris]
    rw [List.flatMap_map, List.nodup_flatMap]
    let f : Fin ws.length → List (Fin nV × Fin nV) := fun i =>
      [(ws[(i.val + 1) % ws.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)), ws[i.val]'i.isLt),
       (ws[i.val]'i.isLt, c),
       (c, ws[(i.val + 1) % ws.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))]
    refine ⟨?_, (List.nodup_finRange ws.length).pairwise_of_forall_ne ?_⟩
    · intro i _
      have hw_i : ws[i.val]'i.isLt ≠ c := fun h => hc (h ▸ List.getElem_mem i.isLt)
      have hw_n : ws[(i.val + 1) % ws.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) ≠ c :=
        fun h => hc (h ▸ List.getElem_mem _)
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, List.nodup_singleton _⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (hEq | hEq)
        · exact hw_i (Prod.mk.inj hEq).2
        · exact hw_n (Prod.mk.inj hEq).1
      · simp only [List.mem_singleton]
        intro hEq
        exact hw_i (Prod.mk.inj hEq).1
    · intro i _ j _ hij e hei hej
      apply hij
      have hw_i : ws[i.val]'i.isLt ≠ c := fun h => hc (h ▸ List.getElem_mem i.isLt)
      have hw_ni : ws[(i.val + 1) % ws.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) ≠ c :=
        fun h => hc (h ▸ List.getElem_mem _)
      have hw_j : ws[j.val]'j.isLt ≠ c := fun h => hc (h ▸ List.getElem_mem j.isLt)
      have hw_nj : ws[(j.val + 1) % ws.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) ≠ c :=
        fun h => hc (h ▸ List.getElem_mem _)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hei hej
      rcases hei with rfl | rfl | rfl <;> rcases hej with hEq | hEq | hEq
      · exact Fin.ext ((hnd.getElem_inj_iff (hi := i.isLt) (hj := j.isLt)).mp (Prod.mk.inj hEq).2)
      · exact absurd (Prod.mk.inj hEq).2 hw_i
      · exact absurd (Prod.mk.inj hEq).1 hw_ni
      · exact absurd (Prod.mk.inj hEq).2.symm hw_j
      · exact Fin.ext ((hnd.getElem_inj_iff (hi := i.isLt) (hj := j.isLt)).mp (Prod.mk.inj hEq).1)
      · exact absurd (Prod.mk.inj hEq).1 hw_i
      · exact absurd (Prod.mk.inj hEq).1.symm hw_nj
      · exact absurd (Prod.mk.inj hEq).1.symm hw_j
      · have hIdx := (hnd.getElem_inj_iff
          (hi := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
          (hj := Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))).mp (Prod.mk.inj hEq).2
        exact Fin.ext (hMod_succ_inj hlen i.isLt j.isLt hIdx)

  have hCone_edge_mem : ∀ (c : Fin nV) (ws : List (Fin nV)) (e : Fin nV × Fin nV),
      e ∈ combDirEdges (coneTris c ws) ↔
        ∃ i : Fin ws.length,
          e = (ws[(i.val + 1) % ws.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)),
               ws[i.val]'i.isLt) ∨
          e = (ws[i.val]'i.isLt, c) ∨
          e = (c, ws[(i.val + 1) % ws.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
    intro c ws e
    dsimp only [combDirEdges, coneTris]
    rw [List.flatMap_map, List.mem_flatMap]
    constructor
    · rintro ⟨i, _, hmem⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      exact ⟨i, hmem⟩
    · rintro ⟨i, hmem⟩
      refine ⟨i, List.mem_finRange i, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact hmem

  have hCone_edge_verts : ∀ (c : Fin nV) (ws : List (Fin nV)) (e : Fin nV × Fin nV),
      e ∈ combDirEdges (coneTris c ws) → (e.1 ∈ ws ∨ e.1 = c) ∧ (e.2 ∈ ws ∨ e.2 = c) := by
    intro c ws e he
    rcases (hCone_edge_mem c ws e).mp he with ⟨i, rfl | rfl | rfl⟩
    · exact ⟨Or.inl (List.getElem_mem _), Or.inl (List.getElem_mem _)⟩
    · exact ⟨Or.inl (List.getElem_mem _), Or.inr rfl⟩
    · exact ⟨Or.inr rfl, Or.inl (List.getElem_mem _)⟩

  have hCone_base_iff : ∀ (c : Fin nV) (ws : List (Fin nV)) (e : Fin nV × Fin nV),
      c ∉ ws → e.1 ≠ c → e.2 ≠ c →
      (e ∈ combDirEdges (coneTris c ws) ↔ (e.2, e.1) ∈ cycPairs ws) := by
    intro c ws e hc he1 he2
    rw [hCone_edge_mem]
    dsimp only [cycPairs]
    rw [List.mem_map]
    constructor
    · rintro ⟨i, h1 | h2 | h3⟩
      · refine ⟨i, List.mem_finRange i, ?_⟩
        rw [h1]
      · exact absurd (congrArg Prod.snd h2) he2
      · exact absurd (congrArg Prod.fst h3) he1
    · rintro ⟨i, _, hEq⟩
      refine ⟨i, Or.inl ?_⟩
      exact Prod.ext (congrArg Prod.snd hEq).symm (congrArg Prod.fst hEq).symm

  
  have hnV_pos : 0 < nV := by omega

  have hTris_ne : tris ≠ [] := by
    dsimp only [tris, tris_K]
    intro hNil
    rcases List.append_eq_nil_iff.mp hNil with ⟨hNil1, _⟩
    rcases List.append_eq_nil_iff.mp hNil1 with ⟨hNilK, _⟩
    exact hK₀_ne (List.map_eq_nil_iff.mp hNilK)

  have hTrisK_nodup : tris_K.Nodup := by
    dsimp only [tris_K]
    refine List.Nodup.map ?_ hK₀_nodup
    intro t₁ t₂ hEq
    injection hEq with h1 h23
    injection h23 with h2 h3
    exact Prod.ext (hemb_inj h1) (Prod.ext (hemb_inj h2) (hemb_inj h3))

  have hTris_nodup : tris.Nodup := by
    dsimp only [tris]
    rw [List.nodup_append, List.nodup_append]
    have hlt_K : ∀ t ∈ tris_K, t.2.2.val < V := by
      intro t ht; rcases List.mem_map.mp ht with ⟨t₀, _, rfl⟩; exact t₀.2.2.isLt
    have heq_0 : ∀ t ∈ tris_0, t.2.2.val = V := by
      intro t ht; rcases List.mem_map.mp ht with ⟨i, _, rfl⟩; rfl
    have heq_1 : ∀ t ∈ tris_1, t.2.2.val = V + 1 := by
      intro t ht; rcases List.mem_map.mp ht with ⟨i, _, rfl⟩; rfl
    refine ⟨⟨hTrisK_nodup, hCone_nodup c₀ ws₀ hws₀_nodup, ?_⟩,
            hCone_nodup c₁ ws₁ hws₁_nodup, ?_⟩
    · intro a ha b hb hEq
      have := hlt_K a ha; have := heq_0 b hb; rw [hEq] at *; omega
    · intro a ha b hb hEq
      have hb_v := heq_1 b hb
      rcases List.mem_append.mp ha with haK | ha0
      · have := hlt_K a haK; rw [hEq] at this; omega
      · have := heq_0 a ha0; rw [hEq] at this; omega

  have hTris_distinct : ∀ t ∈ tris, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    intro t ht
    dsimp only [tris] at ht
    rcases List.mem_append.mp ht with htK0 | ht1
    · rcases List.mem_append.mp htK0 with htK | ht0
      · rcases List.mem_map.mp htK with ⟨t₀, ht₀, rfl⟩
        obtain ⟨h12, h23, h31⟩ := hK₀_distinct t₀ ht₀
        exact ⟨fun h => h12 (hemb_inj h), fun h => h23 (hemb_inj h), fun h => h31 (hemb_inj h)⟩
      · exact hCone_distinct c₀ ws₀ hws₀_nodup hws₀_len hc₀_not_ws₀ t ht0
    · exact hCone_distinct c₁ ws₁ hws₁_nodup hws₁_len hc₁_not_ws₁ t ht1

  have hDirK_eq : combDirEdges tris_K = (combDirEdges K₀).map (Prod.map emb emb) := by
    dsimp only [combDirEdges, tris_K]
    rw [List.flatMap_map, List.map_flatMap]
    rfl

  have hInj_ee : Function.Injective (Prod.map emb emb) := hemb_inj.prodMap hemb_inj

  have hDir_nodup : (combDirEdges tris).Nodup := by
    dsimp only [tris]
    rw [combDirEdges, List.flatMap_append, List.flatMap_append]
    change (combDirEdges tris_K ++ combDirEdges tris_0 ++ combDirEdges tris_1).Nodup
    rw [List.nodup_append, List.nodup_append]
    have hDisj_K_cone : ∀ (c : Fin nV) (γ : List (Fin V)),
        c.val ≥ V → c ∉ γ.map emb →
        (∀ d ∈ cycPairs γ, d ∈ bdryEdges₀) →
        ∀ a ∈ combDirEdges tris_K, ∀ b ∈ combDirEdges (coneTris c (γ.map emb)), a ≠ b := by
      intro c γ hc_ge hc_not hSub a ha b hb hEq
      subst hEq
      rw [hDirK_eq, List.mem_map] at ha
      rcases ha with ⟨⟨x, y⟩, hxy_dir, rfl⟩
      have ha1 : emb x ≠ c := fun h => by have := (emb x).isLt; have h2 := congrArg Fin.val h; dsimp [emb] at h2; omega
      have ha2 : emb y ≠ c := fun h => by have := (emb y).isLt; have h2 := congrArg Fin.val h; dsimp [emb] at h2; omega
      have hSwap_ws : (emb y, emb x) ∈ cycPairs (γ.map emb) :=
        (hCone_base_iff c (γ.map emb) (emb x, emb y) hc_not ha1 ha2).mp hb
      rw [hCycPairs_emb γ] at hSwap_ws
      have hSwap_γ : (y, x) ∈ cycPairs γ := (List.mem_map_of_injective hInj_ee).mp hSwap_ws
      have hSwap_bdry : (y, x) ∈ bdryEdges₀ := hSub (y, x) hSwap_γ
      have hNot_xy : (x, y) ∉ combDirEdges K₀ := by
        dsimp only [bdryEdges₀] at hSwap_bdry
        exact of_decide_eq_true (List.mem_filter.mp hSwap_bdry).2
      exact hNot_xy hxy_dir
    refine ⟨⟨hDirK_eq ▸ hDir₀_nodup.map hInj_ee,
             hCone_edges_nodup c₀ ws₀ hws₀_nodup hws₀_len hc₀_not_ws₀, ?_⟩,
            hCone_edges_nodup c₁ ws₁ hws₁_nodup hws₁_len hc₁_not_ws₁, ?_⟩
    · exact hDisj_K_cone c₀ γ₀ (le_rfl) hc₀_not_ws₀
        (fun d hd => hBdry₀_perm.mem_iff.mpr (List.mem_append_left _ hd))
    · intro a ha b hb hEq
      rcases List.mem_append.mp ha with haK | ha0
      · exact hDisj_K_cone c₁ γ₁ (by dsimp [c₁]; omega) hc₁_not_ws₁
          (fun d hd => hBdry₀_perm.mem_iff.mpr (List.mem_append_right _ hd)) a haK b hb hEq
      · subst hEq
        have hv0 := (hCone_edge_verts c₀ ws₀ a ha0).1
        have hv1 := (hCone_edge_verts c₁ ws₁ a hb).1
        rcases hv0 with h_in0 | h_c0 <;> rcases hv1 with h_in1 | h_c1
        · exact hws_disj a.1 h_in0 h_in1
        · have := hws₀_lt a.1 h_in0; rw [h_c1] at this; dsimp [c₁] at this; omega
        · have := hws₁_lt a.1 h_in1; rw [h_c0] at this; dsimp [c₀] at this; omega
        · rw [h_c0] at h_c1; have := congrArg Fin.val h_c1; dsimp [c₀, c₁] at this; omega

  have hDir_paired : ∀ e ∈ combDirEdges tris, (e.2, e.1) ∈ combDirEdges tris := by
    have hDir_split : combDirEdges tris =
        combDirEdges tris_K ++ combDirEdges tris_0 ++ combDirEdges tris_1 := by
      dsimp only [tris, combDirEdges]
      rw [List.flatMap_append, List.flatMap_append]
    have hCone_pair : ∀ (c : Fin nV) (γ : List (Fin V)),
        3 ≤ γ.length → c ∉ γ.map emb →
        (∀ d ∈ cycPairs γ, d ∈ bdryEdges₀) →
        ∀ e ∈ combDirEdges (coneTris c (γ.map emb)),
          (e.2, e.1) ∈ combDirEdges tris_K ∨
          (e.2, e.1) ∈ combDirEdges (coneTris c (γ.map emb)) := by
      intro c γ hlen hc_not hSub e he
      let ws := γ.map emb
      have hlen_ws : 3 ≤ ws.length := by simpa [ws] using hlen
      rcases (hCone_edge_mem c ws e).mp he with ⟨i, rfl | rfl | rfl⟩
      · left
        have hmem_ws : (ws[i.val]'i.isLt,
            ws[(i.val + 1) % ws.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈ cycPairs ws :=
          List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
        rw [hCycPairs_emb γ, List.mem_map] at hmem_ws
        rcases hmem_ws with ⟨d, hd_cyc, hd_eq⟩
        have hd_dir : d ∈ combDirEdges K₀ := List.mem_of_mem_filter (hSub d hd_cyc)
        rw [hDirK_eq, ← hd_eq]
        exact List.mem_map_of_mem hd_dir
      · right
        obtain ⟨hp_lt, hp_mod⟩ := hMod_prev hlen_ws i.isLt
        let i_prev : Fin ws.length := ⟨(i.val + ws.length - 1) % ws.length, hp_lt⟩
        rw [hCone_edge_mem]
        refine ⟨i_prev, Or.inr (Or.inr ?_)⟩
        simp only [Prod.mk.injEq, true_and, i_prev]
        congr 1
        exact hp_mod.symm
      · right
        let i_next : Fin ws.length := ⟨(i.val + 1) % ws.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
        rw [hCone_edge_mem]
        exact ⟨i_next, Or.inr (Or.inl rfl)⟩
    intro e he
    rw [hDir_split] at he ⊢
    rcases List.mem_append.mp he with heK0 | he1
    · rcases List.mem_append.mp heK0 with heK | he0
      · rw [hDirK_eq, List.mem_map] at heK
        rcases heK with ⟨⟨x, y⟩, hxy_dir, rfl⟩
        by_cases hyx : (y, x) ∈ combDirEdges K₀
        · refine List.mem_append_left _ (List.mem_append_left _ ?_)
          rw [hDirK_eq]
          exact List.mem_map_of_mem hyx
        · have hxy_bdry : (x, y) ∈ bdryEdges₀ :=
            List.mem_filter.mpr ⟨hxy_dir, decide_eq_true hyx⟩
          rcases List.mem_append.mp (hBdry₀_perm.mem_iff.mp hxy_bdry) with h0 | h1
          · refine List.mem_append_left _ (List.mem_append_right _ ?_)
            have h1' : emb y ≠ c₀ := fun h => Nat.ne_of_lt y.isLt (congrArg Fin.val h)
            have h2' : emb x ≠ c₀ := fun h => Nat.ne_of_lt x.isLt (congrArg Fin.val h)
            apply (hCone_base_iff c₀ ws₀ (emb y, emb x) hc₀_not_ws₀ h1' h2').mpr
            rw [hCycPairs_emb γ₀]
            exact List.mem_map_of_mem h0
          · refine List.mem_append_right _ ?_
            have h1' : emb y ≠ c₁ := fun h => by have := y.isLt; have h2 := congrArg Fin.val h; dsimp [emb, c₁] at h2; omega
            have h2' : emb x ≠ c₁ := fun h => by have := x.isLt; have h2 := congrArg Fin.val h; dsimp [emb, c₁] at h2; omega
            apply (hCone_base_iff c₁ ws₁ (emb y, emb x) hc₁_not_ws₁ h1' h2').mpr
            rw [hCycPairs_emb γ₁]
            exact List.mem_map_of_mem h1
      · rcases hCone_pair c₀ γ₀ hγ₀_len hc₀_not_ws₀
          (fun d hd => hBdry₀_perm.mem_iff.mpr (List.mem_append_left _ hd)) e he0 with hK | h0
        · exact List.mem_append_left _ (List.mem_append_left _ hK)
        · exact List.mem_append_left _ (List.mem_append_right _ h0)
    · rcases hCone_pair c₁ γ₁ hγ₁_len hc₁_not_ws₁
        (fun d hd => hBdry₀_perm.mem_iff.mpr (List.mem_append_right _ hd)) e he1 with hK | h1
      · exact List.mem_append_left _ (List.mem_append_left _ hK)
      · exact List.mem_append_right _ h1

  have hTris_skel : ∀ u w : Fin nV,
      Relation.ReflTransGen
        (fun x y => (x, y) ∈ combDirEdges tris ∨ (y, x) ∈ combDirEdges tris) u w := by
    let R_t := fun x y : Fin nV => (x, y) ∈ combDirEdges tris ∨ (y, x) ∈ combDirEdges tris
    have hSymm : ∀ {x y : Fin nV}, Relation.ReflTransGen R_t x y → Relation.ReflTransGen R_t y x := by
      intro x y hRT
      induction hRT with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hyz ih => exact Relation.ReflTransGen.head hyz.symm ih
    have hSubK : ∀ d ∈ combDirEdges K₀, (emb d.1, emb d.2) ∈ combDirEdges tris := by
      intro d hd
      dsimp only [tris]
      rw [combDirEdges, List.flatMap_append, List.flatMap_append]
      refine List.mem_append_left _ (List.mem_append_left _ ?_)
      change (emb d.1, emb d.2) ∈ combDirEdges tris_K
      rw [hDirK_eq]
      exact List.mem_map_of_mem hd
    have hLift₀ : ∀ u₀ w₀ : Fin V, Relation.ReflTransGen R_t (emb u₀) (emb w₀) := by
      intro u₀ w₀
      induction hSkel₀ u₀ w₀ with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hyz ih =>
        refine Relation.ReflTransGen.tail ih ?_
        rcases hyz with h1 | h2
        · exact Or.inl (hSubK _ h1)
        · exact Or.inr (hSubK _ h2)
    let b₀ : Fin nV := emb ⟨0, hV_pos⟩
    have hFromBase : ∀ v : Fin nV, Relation.ReflTransGen R_t b₀ v := by
      intro v
      by_cases hv : v.val < V
      · have hv_eq : v = emb ⟨v.val, hv⟩ := Fin.ext rfl
        rw [hv_eq]
        exact hLift₀ ⟨0, hV_pos⟩ ⟨v.val, hv⟩
      · by_cases hv0 : v.val = V
        · have hv_eq : v = c₀ := Fin.ext hv0
          rw [hv_eq]
          have h0_lt : 0 < ws₀.length := by omega
          have h0_γ : 0 < γ₀.length := by omega
          have hStep : (emb (γ₀[0]'h0_γ), c₀) ∈ combDirEdges tris := by
            dsimp only [tris]
            rw [combDirEdges, List.flatMap_append, List.flatMap_append]
            refine List.mem_append_left _ (List.mem_append_right _ ?_)
            change (emb (γ₀[0]'h0_γ), c₀) ∈ combDirEdges tris_0
            rw [hCone_edge_mem]
            exact ⟨⟨0, h0_lt⟩, Or.inr (Or.inl (by simp [ws₀]))⟩
          exact Relation.ReflTransGen.tail (hLift₀ ⟨0, hV_pos⟩ (γ₀[0]'h0_γ)) (Or.inl hStep)
        · have hv1 : v.val = V + 1 := by omega
          have hv_eq : v = c₁ := Fin.ext hv1
          rw [hv_eq]
          have h0_lt : 0 < ws₁.length := by omega
          have h0_γ : 0 < γ₁.length := by omega
          have hStep : (emb (γ₁[0]'h0_γ), c₁) ∈ combDirEdges tris := by
            dsimp only [tris]
            rw [combDirEdges, List.flatMap_append, List.flatMap_append]
            refine List.mem_append_right _ ?_
            change (emb (γ₁[0]'h0_γ), c₁) ∈ combDirEdges tris_1
            rw [hCone_edge_mem]
            exact ⟨⟨0, h0_lt⟩, Or.inr (Or.inl (by simp [ws₁]))⟩
          exact Relation.ReflTransGen.tail (hLift₀ ⟨0, hV_pos⟩ (γ₁[0]'h0_γ)) (Or.inl hStep)
    intro u w
    exact (hSymm (hFromBase u)).trans (hFromBase w)

  have hEuler_eq : annNegTwoChi K = (tris.length : ℤ) - 2 * (nV : ℤ) + 4 := by
    have hTris_len : tris.length = K₀.length + γ₀.length + γ₁.length := by
      simp [tris, tris_K, tris_0, tris_1, coneTris, ws₀, ws₁]
      omega
    have hBdry_len : bdryEdges₀.length = γ₀.length + γ₁.length := by
      rw [hBdry₀_perm.length_eq, List.length_append]
      simp [cycPairs]
    rw [hChi₀, hTris_len, hBdry_len]
    dsimp only [nV]
    omega

  
  
  
  have hProj_fst : ∀ u w : Fin V,
      (u, w) ∈ combDirEdges K₀ ↔ w ∈ (combLinkArrows K₀ u).map Prod.fst := by
    intro u w
    dsimp only [combDirEdges, combLinkArrows]
    rw [List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨t, ht, hmem⟩
      obtain ⟨h12, h23, h31⟩ := hK₀_distinct t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨(t.2.1, t.2.2), List.mem_filterMap.mpr ⟨t, ht, ?_⟩, rfl⟩
        simp
      · refine ⟨(t.2.2, t.1), List.mem_filterMap.mpr ⟨t, ht, ?_⟩, rfl⟩
        simp [Ne.symm h12]
      · refine ⟨(t.1, t.2.1), List.mem_filterMap.mpr ⟨t, ht, ?_⟩, rfl⟩
        simp [h31, Ne.symm h23]
    · rintro ⟨p, hp, rfl⟩
      rcases List.mem_filterMap.mp hp with ⟨t, ht, hopt⟩
      refine ⟨t, ht, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      split_ifs at hopt with hu1 hu2 hu3
      · injection hopt with hEq; rw [← hEq, hu1]; exact Or.inl rfl
      · injection hopt with hEq; rw [← hEq, hu2]; exact Or.inr (Or.inl rfl)
      · injection hopt with hEq; rw [← hEq, hu3]; exact Or.inr (Or.inr rfl)

  have hProj_snd : ∀ u w : Fin V,
      (w, u) ∈ combDirEdges K₀ ↔ w ∈ (combLinkArrows K₀ u).map Prod.snd := by
    intro u w
    dsimp only [combDirEdges, combLinkArrows]
    rw [List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨t, ht, hmem⟩
      obtain ⟨h12, h23, h31⟩ := hK₀_distinct t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨(t.2.2, t.1), List.mem_filterMap.mpr ⟨t, ht, ?_⟩, rfl⟩
        simp [Ne.symm h12]
      · refine ⟨(t.1, t.2.1), List.mem_filterMap.mpr ⟨t, ht, ?_⟩, rfl⟩
        simp [h31, Ne.symm h23]
      · refine ⟨(t.2.1, t.2.2), List.mem_filterMap.mpr ⟨t, ht, ?_⟩, rfl⟩
        simp
    · rintro ⟨p, hp, rfl⟩
      rcases List.mem_filterMap.mp hp with ⟨t, ht, hopt⟩
      refine ⟨t, ht, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      split_ifs at hopt with hu1 hu2 hu3
      · injection hopt with hEq; rw [← hEq, hu1]; exact Or.inr (Or.inr rfl)
      · injection hopt with hEq; rw [← hEq, hu2]; exact Or.inl rfl
      · injection hopt with hEq; rw [← hEq, hu3]; exact Or.inr (Or.inl rfl)

  have hCycFan_no_bdry : ∀ (u : Fin V) (us : List (Fin V)),
      3 ≤ us.length → (combLinkArrows K₀ u).Perm (cycPairs us) →
      ∀ w : Fin V, (u, w) ∉ bdryEdges₀ := by
    intro u us hlen3 hPerm w hBdry
    obtain ⟨huw_dir, hwu_not⟩ := List.mem_filter.mp hBdry
    have hwu_not' : (w, u) ∉ combDirEdges K₀ := of_decide_eq_true hwu_not
    have hw_fst : w ∈ (cycPairs us).map Prod.fst :=
      (hPerm.map Prod.fst).mem_iff.mp ((hProj_fst u w).mp huw_dir)
    dsimp only [cycPairs] at hw_fst
    rw [List.map_map, List.mem_map] at hw_fst
    rcases hw_fst with ⟨i, _, hi_eq⟩
    dsimp only [Function.comp] at hi_eq
    obtain ⟨hp_lt, hp_mod⟩ := hMod_prev hlen3 i.isLt
    let i_prev : Fin us.length := ⟨(i.val + us.length - 1) % us.length, hp_lt⟩
    have hw_snd : w ∈ (cycPairs us).map Prod.snd := by
      dsimp only [cycPairs]
      rw [List.map_map, List.mem_map]
      refine ⟨i_prev, List.mem_finRange i_prev, ?_⟩
      dsimp only [Function.comp, i_prev]
      simpa only [hp_mod] using hi_eq
    exact hwu_not' ((hProj_snd u w).mpr ((hPerm.map Prod.snd).mem_iff.mpr hw_snd))

  have hLinFan_endpoints : ∀ (u : Fin V) (us : List (Fin V)),
      us.Nodup → (h2 : 2 ≤ us.length) → (combLinkArrows K₀ u).Perm (chnPairs us) →
      (u, us[0]'(by omega)) ∈ bdryEdges₀ ∧
      (∀ w : Fin V, (u, w) ∈ bdryEdges₀ → w = us[0]'(by omega)) ∧
      (∀ w : Fin V, (w, u) ∈ bdryEdges₀ → w = us[us.length - 1]'(by omega)) := by
    intro u us hnd h2 hPerm
    have hFst_iff : ∀ w : Fin V, (u, w) ∈ combDirEdges K₀ ↔
        ∃ j : Fin (us.length - 1), us[j.val]'(by omega) = w := by
      intro w
      rw [hProj_fst, (hPerm.map Prod.fst).mem_iff]
      dsimp only [chnPairs]
      rw [List.map_map, List.mem_map]
      constructor
      · rintro ⟨j, _, hj⟩; exact ⟨j, hj⟩
      · rintro ⟨j, hj⟩; exact ⟨j, List.mem_finRange j, hj⟩
    have hSnd_iff : ∀ w : Fin V, (w, u) ∈ combDirEdges K₀ ↔
        ∃ j : Fin (us.length - 1), us[j.val + 1]'(by omega) = w := by
      intro w
      rw [hProj_snd, (hPerm.map Prod.snd).mem_iff]
      dsimp only [chnPairs]
      rw [List.map_map, List.mem_map]
      constructor
      · rintro ⟨j, _, hj⟩; exact ⟨j, hj⟩
      · rintro ⟨j, hj⟩; exact ⟨j, List.mem_finRange j, hj⟩
    refine ⟨?_, ?_, ?_⟩
    · refine List.mem_filter.mpr ⟨(hFst_iff _).mpr ⟨⟨0, by omega⟩, rfl⟩, decide_eq_true ?_⟩
      rw [hSnd_iff]
      rintro ⟨j, hj⟩
      have := (hnd.getElem_inj_iff (hi := by omega) (hj := by omega)).mp hj
      omega
    · intro w hw
      obtain ⟨huw, hwu_dec⟩ := List.mem_filter.mp hw
      have hwu : (w, u) ∉ combDirEdges K₀ := of_decide_eq_true hwu_dec
      rcases (hFst_iff w).mp huw with ⟨j, rfl⟩
      by_cases hj0 : j.val = 0
      · simp [hj0]
      · exfalso
        apply hwu
        rw [hSnd_iff]
        refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
        simp [show j.val - 1 + 1 = j.val by omega]
    · intro w hw
      obtain ⟨hwu, huw_dec⟩ := List.mem_filter.mp hw
      have huw : (u, w) ∉ combDirEdges K₀ := of_decide_eq_true huw_dec
      rcases (hSnd_iff w).mp hwu with ⟨j, rfl⟩
      by_cases hj_last : j.val + 1 = us.length - 1
      · simp [hj_last]
      · exfalso
        apply huw
        rw [hFst_iff]
        exact ⟨⟨j.val + 1, by omega⟩, rfl⟩

  
  have hLink_tris_split : ∀ v : Fin nV,
      combLinkArrows tris v =
        combLinkArrows tris_K v ++ combLinkArrows tris_0 v ++ combLinkArrows tris_1 v := by
    intro v
    dsimp only [tris, combLinkArrows]
    rw [List.filterMap_append, List.filterMap_append]

  have hLinkK_ge : ∀ v : Fin nV, V ≤ v.val → combLinkArrows tris_K v = [] := by
    intro v hv
    dsimp only [combLinkArrows, tris_K]
    rw [List.filterMap_eq_nil_iff]
    intro t ht
    rcases List.mem_map.mp ht with ⟨t₀, _, rfl⟩
    have h1 : v ≠ emb t₀.1 := fun h => by
      have := t₀.1.isLt; have hval := congrArg Fin.val h; dsimp only [emb] at hval; omega
    have h2 : v ≠ emb t₀.2.1 := fun h => by
      have := t₀.2.1.isLt; have hval := congrArg Fin.val h; dsimp only [emb] at hval; omega
    have h3 : v ≠ emb t₀.2.2 := fun h => by
      have := t₀.2.2.isLt; have hval := congrArg Fin.val h; dsimp only [emb] at hval; omega
    simp [h1, h2, h3]

  have hLinkK_emb : ∀ u : Fin V,
      combLinkArrows tris_K (emb u) = (combLinkArrows K₀ u).map (Prod.map emb emb) := by
    intro u
    dsimp only [combLinkArrows, tris_K]
    rw [List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr fun t _ => ?_
    dsimp only [Function.comp]
    simp only [hemb_inj.eq_iff]
    split_ifs <;> rfl

  
  have hConeLink_none : ∀ (c : Fin nV) (ws : List (Fin nV)) (v : Fin nV),
      v ≠ c → v ∉ ws → combLinkArrows (coneTris c ws) v = [] := by
    intro c ws v hvc hv_ws
    dsimp only [combLinkArrows, coneTris]
    rw [List.filterMap_eq_nil_iff]
    intro t ht
    rcases List.mem_map.mp ht with ⟨i, _, rfl⟩
    have h1 : v ≠ ws[(i.val + 1) % ws.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) :=
      fun h => hv_ws (h ▸ List.getElem_mem _)
    have h2 : v ≠ ws[i.val]'i.isLt := fun h => hv_ws (h ▸ List.getElem_mem _)
    simp [h1, h2, hvc]

  
  have hConeLink_apex : ∀ (c : Fin nV) (ws : List (Fin nV)),
      ws.Nodup → 3 ≤ ws.length → c ∉ ws →
      ws.reverse.Nodup ∧ c ∉ ws.reverse ∧ 3 ≤ ws.reverse.length ∧
      (combLinkArrows (coneTris c ws) c).Perm (cycPairs ws.reverse) := by
    intro c ws hnd hlen hc
    refine ⟨List.nodup_reverse.mpr hnd, by simpa using hc, by simpa using hlen, ?_⟩
    have hEq_map : combLinkArrows (coneTris c ws) c =
        (List.finRange ws.length).map fun s =>
          (ws[(s.val + 1) % ws.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)),
           ws[s.val]'s.isLt) := by
      dsimp only [combLinkArrows, coneTris]
      rw [List.filterMap_map, List.filterMap_eq_map_iff_forall_eq_some]
      intro s _
      dsimp only [Function.comp]
      have h1 : c ≠ ws[(s.val + 1) % ws.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)) :=
        fun h => hc (h ▸ List.getElem_mem _)
      have h2 : c ≠ ws[s.val]'s.isLt := fun h => hc (h ▸ List.getElem_mem _)
      simp [h1, h2]
    rw [hEq_map]
    have hL₁_nd : ((List.finRange ws.length).map fun s : Fin ws.length =>
        (ws[(s.val + 1) % ws.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)),
         ws[s.val]'s.isLt)).Nodup := by
      refine List.Nodup.map ?_ (List.nodup_finRange ws.length)
      intro s₁ s₂ hEq
      exact Fin.ext ((hnd.getElem_inj_iff (hi := s₁.isLt) (hj := s₂.isLt)).mp (Prod.mk.inj hEq).2)
    have hnd_rev : ws.reverse.Nodup := List.nodup_reverse.mpr hnd
    have hL₂_nd : (cycPairs ws.reverse).Nodup := by
      dsimp only [cycPairs]
      refine List.Nodup.map ?_ (List.nodup_finRange ws.reverse.length)
      intro j₁ j₂ hEq
      exact Fin.ext ((hnd_rev.getElem_inj_iff (hi := j₁.isLt) (hj := j₂.isLt)).mp (Prod.mk.inj hEq).1)
    rw [List.perm_ext_iff_of_nodup hL₁_nd hL₂_nd]
    intro p
    dsimp only [cycPairs]
    rw [List.mem_map, List.mem_map]
    let m := ws.length
    constructor
    · rintro ⟨s, _, rfl⟩
      by_cases hs : s.val < m - 1
      · let j : Fin ws.reverse.length := ⟨m - 2 - s.val, by simp [m]; omega⟩
        refine ⟨j, List.mem_finRange j, ?_⟩
        have hj1_lt : j.val + 1 < ws.reverse.length := by simp [j, m]; omega
        simp only [List.getElem_reverse, List.length_reverse, Prod.mk.injEq]
        have hmod1 : (j.val + 1) % m = m - 1 - s.val := by
          rw [Nat.mod_eq_of_lt (by dsimp [j]; omega)]; dsimp [j]; omega
        have hmod2 : (s.val + 1) % m = s.val + 1 := Nat.mod_eq_of_lt (by omega)
        refine ⟨?_, ?_⟩
        · congr 1; dsimp [j, m] at *; omega
        · congr 1; dsimp [m] at hmod1 ⊢; omega
      · have hs_eq : s.val = m - 1 := by have := s.isLt; omega
        have hrev_len : ws.reverse.length = m := List.length_reverse
        let j : Fin ws.reverse.length := ⟨m - 1, by omega⟩
        refine ⟨j, List.mem_finRange j, ?_⟩
        have hmod_j : (j.val + 1) % ws.reverse.length = 0 := by
          have hj1_eq : j.val + 1 = ws.reverse.length := by dsimp [j]; omega
          rw [hj1_eq, Nat.mod_self]
        have hmod_s : (s.val + 1) % m = 0 := by
          rw [show s.val + 1 = m by omega, Nat.mod_self]
        refine Prod.ext ?_ ?_
        · dsimp only
          rw [List.getElem_reverse]
          have h_idx : ws.length - 1 - j.val = (s.val + 1) % m := by
            dsimp [j, m] at hmod_s ⊢; omega
          simp only [h_idx, m]
        · dsimp only
          rw [List.getElem_reverse]
          have h_idx : ws.length - 1 - (j.val + 1) % ws.reverse.length = s.val := by
            rw [hmod_j]; dsimp [m] at hs_eq; omega
          simp only [h_idx]
    · rintro ⟨j, _, rfl⟩
      have hrev_len : ws.reverse.length = m := List.length_reverse
      have hj_lt_m : j.val < m := by have := j.isLt; omega
      by_cases hj : j.val < m - 1
      · let s : Fin m := ⟨m - 2 - j.val, by omega⟩
        refine ⟨s, List.mem_finRange s, ?_⟩
        have hmod_s : (s.val + 1) % m = m - 1 - j.val := by
          rw [Nat.mod_eq_of_lt (by dsimp [s]; omega)]; dsimp [s]; omega
        have hmod_j : (j.val + 1) % ws.reverse.length = j.val + 1 :=
          Nat.mod_eq_of_lt (by omega)
        refine Prod.ext ?_ ?_
        · dsimp only
          rw [List.getElem_reverse]
          have h_idx : (s.val + 1) % m = ws.length - 1 - j.val := by
            dsimp [m] at hmod_s ⊢; omega
          simp only [m, h_idx]
        · dsimp only
          rw [List.getElem_reverse]
          have h_idx : s.val = ws.length - 1 - (j.val + 1) % ws.reverse.length := by
            rw [hmod_j]; dsimp [s, m] at *; omega
          simp only [h_idx]
      · have hj_eq : j.val = m - 1 := by omega
        let s : Fin m := ⟨m - 1, by omega⟩
        refine ⟨s, List.mem_finRange s, ?_⟩
        have hmod_s : (s.val + 1) % m = 0 := by
          rw [show s.val + 1 = m by dsimp [s]; omega, Nat.mod_self]
        have hmod_j : (j.val + 1) % ws.reverse.length = 0 := by
          have hj1_eq : j.val + 1 = ws.reverse.length := by omega
          rw [hj1_eq, Nat.mod_self]
        refine Prod.ext ?_ ?_
        · dsimp only
          rw [List.getElem_reverse]
          have h_idx : (s.val + 1) % m = ws.length - 1 - j.val := by
            dsimp [m] at hmod_s hj_eq ⊢; omega
          simp only [m, h_idx]
        · dsimp only
          rw [List.getElem_reverse]
          simp only [hmod_j]
          rfl

  
  have hConeLink_vert : ∀ (c : Fin nV) (ws : List (Fin nV)) (r : Fin ws.length),
      ws.Nodup → 3 ≤ ws.length → c ∉ ws →
      let r_prev := (r.val + ws.length - 1) % ws.length
      let r_next := (r.val + 1) % ws.length
      have hp : r_prev < ws.length := Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)
      have hn : r_next < ws.length := Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)
      (combLinkArrows (coneTris c ws) (ws[r.val]'r.isLt)).Perm
        [(ws[r_prev]'hp, c), (c, ws[r_next]'hn)] := by
    intro c ws r hnd hlen hc r_prev r_next hp hn
    let m := ws.length
    have hp_mod : (r_prev + 1) % m = r.val := (hMod_prev hlen r.isLt).2
    have hv_ne_c : ws[r.val]'r.isLt ≠ c := fun h => hc (h ▸ List.getElem_mem r.isLt)
    have hprev_ne_c : ws[r_prev]'hp ≠ c := fun h => hc (h ▸ List.getElem_mem hp)
    dsimp only [combLinkArrows, coneTris]
    rw [List.filterMap_map]
    let g_r : Fin m → Option (Fin nV × Fin nV) := fun s =>
      if ws[r.val]'r.isLt = ws[(s.val + 1) % m]'(Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)) then
        some (ws[s.val]'s.isLt, c)
      else if ws[r.val]'r.isLt = ws[s.val]'s.isLt then
        some (c, ws[(s.val + 1) % m]'(Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)))
      else none
    have hCongr_gr : List.filterMap
        ((fun t : CombTri nV =>
          if ws[r.val]'r.isLt = t.1 then some (t.2.1, t.2.2)
          else if ws[r.val]'r.isLt = t.2.1 then some (t.2.2, t.1)
          else if ws[r.val]'r.isLt = t.2.2 then some (t.1, t.2.1)
          else none) ∘
          fun i : Fin m =>
            (ws[(i.val + 1) % m]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)), ws[i.val]'i.isLt, c))
        (List.finRange m) = (List.finRange m).filterMap g_r := by
      refine List.filterMap_congr fun s _ => ?_
      dsimp only [Function.comp, g_r]
      simp only [hv_ne_c, ↓reduceIte]
    rw [hCongr_gr]
    have hL₁_nd : ((List.finRange m).filterMap g_r).Nodup := by
      refine List.Nodup.filterMap ?_ (List.nodup_finRange m)
      intro s₁ s₂ b hb₁ hb₂
      rw [Option.mem_def] at hb₁ hb₂
      dsimp only [g_r] at hb₁ hb₂
      have hs₁_ne : ws[s₁.val]'s₁.isLt ≠ c := fun h => hc (h ▸ List.getElem_mem s₁.isLt)
      have hs₂_ne : ws[s₂.val]'s₂.isLt ≠ c := fun h => hc (h ▸ List.getElem_mem s₂.isLt)
      split_ifs at hb₁ with h1a h1b <;> split_ifs at hb₂ with h2a h2b
      · injection hb₁ with eb₁; injection hb₂ with eb₂
        rw [← eb₂] at eb₁
        exact Fin.ext ((hnd.getElem_inj_iff (hi := s₁.isLt) (hj := s₂.isLt)).mp (Prod.mk.inj eb₁).1)
      · injection hb₁ with eb₁; injection hb₂ with eb₂
        rw [← eb₂] at eb₁
        exact absurd (Prod.mk.inj eb₁).1 hs₁_ne
      · injection hb₁ with eb₁; injection hb₂ with eb₂
        rw [← eb₂] at eb₁
        exact absurd (Prod.mk.inj eb₁).1.symm hs₂_ne
      · injection hb₁ with eb₁; injection hb₂ with eb₂
        rw [← eb₂] at eb₁
        have hIdx := (hnd.getElem_inj_iff
          (hi := Nat.mod_lt _ (Nat.zero_lt_of_lt s₁.isLt))
          (hj := Nat.mod_lt _ (Nat.zero_lt_of_lt s₂.isLt))).mp (Prod.mk.inj eb₁).2
        exact Fin.ext (hMod_succ_inj hlen s₁.isLt s₂.isLt hIdx)
    have hL₂_nd : [(ws[r_prev]'hp, c), (c, ws[r_next]'hn)].Nodup := by
      simp [hprev_ne_c]
    rw [List.perm_ext_iff_of_nodup hL₁_nd hL₂_nd]
    intro p
    rw [List.mem_filterMap]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨s, _, hs_eq⟩
      dsimp only [g_r] at hs_eq
      split_ifs at hs_eq with hsa hsb
      · left
        injection hs_eq with hp_eq
        rw [← hp_eq]
        have hIdx : r.val = (s.val + 1) % m :=
          (hnd.getElem_inj_iff (hi := r.isLt)
            (hj := Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt))).mp hsa
        have hs_prev : s.val = r_prev :=
          hMod_succ_inj hlen s.isLt hp (hIdx.symm.trans hp_mod.symm)
        simp [hs_prev]
      · right
        injection hs_eq with hp_eq
        rw [← hp_eq]
        have hs_r : s.val = r.val :=
          ((hnd.getElem_inj_iff (hi := r.isLt) (hj := s.isLt)).mp hsb).symm
        simp only [Prod.mk.injEq, true_and]
        congr 1
        simp [r_next, m, hs_r]
    · rintro (rfl | rfl)
      · refine ⟨⟨r_prev, hp⟩, List.mem_finRange _, ?_⟩
        dsimp only [g_r]
        have hCond : ws[r.val]'r.isLt = ws[(r_prev + 1) % m]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hp)) := by
          congr 1; exact hp_mod.symm
        simp [hCond]
      · refine ⟨r, List.mem_finRange r, ?_⟩
        dsimp only [g_r]
        have hNot1 : ws[r.val]'r.isLt ≠ ws[(r.val + 1) % m]'hn := by
          intro hEq
          have hIdx := (hnd.getElem_inj_iff (hi := r.isLt) (hj := hn)).mp hEq
          exact hMod_ne_self hlen r.isLt hIdx.symm
        simp [hNot1, r_next, m]

  
  have hChain_append_singleton : ∀ (ws' : List (Fin nV)) (c : Fin nV) (h2 : 2 ≤ ws'.length),
      cycPairs (ws' ++ [c]) =
        chnPairs ws' ++ [(ws'[ws'.length - 1]'(by omega), c), (c, ws'[0]'(by omega))] := by
    intro ws' c h2
    let k := ws'.length
    refine List.ext_getElem (by simp [cycPairs, chnPairs]; omega) fun j hj₁ hj₂ => ?_
    have hj_lt : j < k + 1 := by simpa [cycPairs, k] using hj₁
    dsimp only [cycPairs, chnPairs]
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    have hlen_chn : ((List.finRange (ws'.length - 1)).map fun i =>
        (ws'[i.val]'(by omega), ws'[i.val + 1]'(by omega))).length = k - 1 := by
      simp [k]
    by_cases hlt : j < k - 1
    · conv_rhs => rw [List.getElem_append_left (by rw [hlen_chn]; exact hlt)]
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      have hmod : (j + 1) % (ws' ++ [c]).length = j + 1 :=
        Nat.mod_eq_of_lt (by simp; dsimp [k] at hlt; omega)
      refine Prod.ext (List.getElem_append_left (by dsimp [k] at hlt; omega)) ?_
      simp only [hmod]
      exact List.getElem_append_left (by dsimp [k] at hlt; omega)
    · conv_rhs => rw [List.getElem_append_right (by rw [hlen_chn]; omega)]
      by_cases heq1 : j = k - 1
      · have hidx0 : j - ((List.finRange (ws'.length - 1)).map fun i =>
            (ws'[i.val]'(by omega), ws'[i.val + 1]'(by omega))).length = 0 := by
          rw [hlen_chn]; omega
        simp only [hidx0, List.getElem_cons_zero]
        have hmod : (j + 1) % (ws' ++ [c]).length = k := by
          rw [Nat.mod_eq_of_lt (by simp; dsimp [k] at heq1; omega)]; omega
        refine Prod.ext ?_ ?_
        · rw [List.getElem_append_left (by dsimp [k] at heq1; omega)]
          simp only [heq1, k]
        · simp only [hmod]
          rw [List.getElem_append_right (le_rfl)]
          simp
      · have heq2 : j = k := by omega
        have hidx1 : j - ((List.finRange (ws'.length - 1)).map fun i =>
            (ws'[i.val]'(by omega), ws'[i.val + 1]'(by omega))).length = 1 := by
          rw [hlen_chn]; omega
        simp only [hidx1, List.getElem_cons_succ, List.getElem_cons_zero]
        have hmod : (j + 1) % (ws' ++ [c]).length = 0 := by
          have : j + 1 = (ws' ++ [c]).length := by simp; dsimp [k] at heq2; omega
          rw [this, Nat.mod_self]
        refine Prod.ext ?_ ?_
        · subst heq2
          rw [List.getElem_append_right (le_rfl)]
          simp
        · simp only [hmod]
          exact List.getElem_append_left (by omega)

  
  have hBdryVert_fan : ∀ (u : Fin V) (c : Fin nV) (γ : List (Fin V)),
      V ≤ c.val → γ.Nodup → 3 ≤ γ.length →
      (∀ d ∈ cycPairs γ, d ∈ bdryEdges₀) →
      combLinkArrows tris (emb u) =
        combLinkArrows tris_K (emb u) ++ combLinkArrows (coneTris c (γ.map emb)) (emb u) →
      u ∈ γ →
      ∃ us' : List (Fin nV), us'.Nodup ∧ emb u ∉ us' ∧ 3 ≤ us'.length ∧
        (combLinkArrows tris (emb u)).Perm (cycPairs us') := by
    intro u c γ hc_ge hγ_nd hγ_l hSub_γ hSplit_u hu_γ
    rcases List.mem_iff_getElem.mp hu_γ with ⟨r_idx, hr_lt, hu_eq⟩
    let m := γ.length
    let r : Fin m := ⟨r_idx, hr_lt⟩
    let r_prev := (r.val + m - 1) % m
    let r_next := (r.val + 1) % m
    obtain ⟨hp_lt, hp_mod⟩ := hMod_prev hγ_l r.isLt
    have hn_lt : r_next < m := Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)
    have hOut_bdry : (u, γ[r_next]'hn_lt) ∈ bdryEdges₀ := by
      apply hSub_γ
      dsimp only [cycPairs]
      refine List.mem_map.mpr ⟨r, List.mem_finRange r, ?_⟩
      exact Prod.ext hu_eq rfl
    have hIn_bdry : (γ[r_prev]'hp_lt, u) ∈ bdryEdges₀ := by
      apply hSub_γ
      dsimp only [cycPairs]
      refine List.mem_map.mpr ⟨⟨r_prev, hp_lt⟩, List.mem_finRange _, ?_⟩
      dsimp only
      refine Prod.ext rfl ?_
      have h_idx : (r_prev + 1) % γ.length = r_idx := hp_mod
      simp only [h_idx, hu_eq]
    obtain ⟨us, hus_nd, hu_not, hBranch⟩ := hFans₀ u
    rcases hBranch with ⟨hlen3, hPerm_cyc⟩ | ⟨hlen2, hPerm_chn⟩
    · exact absurd hOut_bdry (hCycFan_no_bdry u us hlen3 hPerm_cyc (γ[r_next]'hn_lt))
    · obtain ⟨_, hOut_eq, hIn_eq⟩ := hLinFan_endpoints u us hus_nd hlen2 hPerm_chn
      have hus0 : γ[r_next]'hn_lt = us[0]'(by omega) := hOut_eq _ hOut_bdry
      have husL : γ[r_prev]'hp_lt = us[us.length - 1]'(by omega) := hIn_eq _ hIn_bdry
      let ws' := us.map emb
      let us' := ws' ++ [c]
      have hc_not_ws' : c ∉ ws' := by
        intro hc_in
        rcases List.mem_map.mp hc_in with ⟨z, _, hz_eq⟩
        have := z.isLt
        have hval := congrArg Fin.val hz_eq
        dsimp [emb] at hval
        omega
      have hc_not_γemb : c ∉ γ.map emb := by
        intro hc_in
        rcases List.mem_map.mp hc_in with ⟨z, _, hz_eq⟩
        have := z.isLt
        have hval := congrArg Fin.val hz_eq
        dsimp [emb] at hval
        omega
      refine ⟨us', ?_, ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hus_nd.map hemb_inj, List.nodup_singleton c, fun a ha b hb hEq => ?_⟩
        rw [List.mem_singleton.mp hb] at hEq
        exact hc_not_ws' (hEq ▸ ha)
      · rw [List.mem_append, List.mem_singleton]
        rintro (h_in | h_eq)
        · exact hu_not ((List.mem_map_of_injective hemb_inj).mp h_in)
        · have := u.isLt
          have hval := congrArg Fin.val h_eq
          dsimp [emb] at hval
          omega
      · dsimp only [us', ws']
        rw [List.length_append, List.length_singleton, List.length_map]
        omega
      · rw [hSplit_u, hLinkK_emb u]
        have hPerm1 : ((combLinkArrows K₀ u).map (Prod.map emb emb)).Perm (chnPairs ws') := by
          dsimp only [ws']
          rw [hChnPairs_emb us]
          exact hPerm_chn.map (Prod.map emb emb)
        let r_ws : Fin (γ.map emb).length := ⟨r_idx, by simpa using hr_lt⟩
        have hemb_u_eq : emb u = (γ.map emb)[r_ws.val]'r_ws.isLt := by
          simp [r_ws, hu_eq]
        have hPerm2_raw := hConeLink_vert c (γ.map emb) r_ws
          (hγ_nd.map hemb_inj) (by simpa using hγ_l) hc_not_γemb
        dsimp only at hPerm2_raw
        rw [← hemb_u_eq] at hPerm2_raw
        have hws'_len : 2 ≤ ws'.length := by simpa [ws'] using hlen2
        have hPair_eq :
            [((γ.map emb)[(r_ws.val + (γ.map emb).length - 1) % (γ.map emb).length]'(by simp; exact hp_lt), c),
             (c, (γ.map emb)[(r_ws.val + 1) % (γ.map emb).length]'(by simp; exact hn_lt))] =
            [(ws'[ws'.length - 1]'(by omega), c),
             (c, ws'[0]'(by omega))] := by
          simp only [List.cons.injEq, and_true, Prod.mk.injEq, true_and]
          constructor
          · simp only [List.getElem_map, List.length_map, r_ws, ws']
            exact congrArg emb husL
          · simp only [List.getElem_map, List.length_map, r_ws, ws']
            exact congrArg emb hus0
        rw [hPair_eq] at hPerm2_raw
        have hComb := hPerm1.append hPerm2_raw
        dsimp only [us']
        rwa [hChain_append_singleton ws' c hws'_len]

  
  have hTris_fans : ∀ v : Fin nV, ∃ us : List (Fin nV), us.Nodup ∧ v ∉ us ∧ 3 ≤ us.length ∧
      (combLinkArrows tris v).Perm (cycPairs us) := by
    intro v
    by_cases hv : v.val < V
    · let u : Fin V := ⟨v.val, hv⟩
      have hv_eq : v = emb u := Fin.ext rfl
      rw [hv_eq]
      have hne_c0 : emb u ≠ c₀ := fun h => Nat.ne_of_lt u.isLt (congrArg Fin.val h)
      have hne_c1 : emb u ≠ c₁ := fun h => by
        have := u.isLt; have h2 := congrArg Fin.val h; dsimp [emb, c₁] at h2; omega
      by_cases hu0 : u ∈ γ₀
      · have hu_not1 : emb u ∉ ws₁ := by
          intro h_in
          exact hγ_disj u hu0 ((List.mem_map_of_injective hemb_inj).mp h_in)
        have hSplit : combLinkArrows tris (emb u) =
            combLinkArrows tris_K (emb u) ++ combLinkArrows tris_0 (emb u) := by
          rw [hLink_tris_split (emb u), hConeLink_none c₁ ws₁ (emb u) hne_c1 hu_not1,
              List.append_nil]
        exact hBdryVert_fan u c₀ γ₀ (le_rfl) hγ₀_nodup hγ₀_len
          (fun d hd => hBdry₀_perm.mem_iff.mpr (List.mem_append_left _ hd)) hSplit hu0
      · by_cases hu1 : u ∈ γ₁
        · have hu_not0 : emb u ∉ ws₀ := by
            intro h_in
            exact hu0 ((List.mem_map_of_injective hemb_inj).mp h_in)
          have hSplit : combLinkArrows tris (emb u) =
              combLinkArrows tris_K (emb u) ++ combLinkArrows tris_1 (emb u) := by
            rw [hLink_tris_split (emb u), hConeLink_none c₀ ws₀ (emb u) hne_c0 hu_not0,
                List.append_nil]
          exact hBdryVert_fan u c₁ γ₁ (by dsimp [c₁]; omega) hγ₁_nodup hγ₁_len
            (fun d hd => hBdry₀_perm.mem_iff.mpr (List.mem_append_right _ hd)) hSplit hu1
        · 
          have hu_not0 : emb u ∉ ws₀ := fun h => hu0 ((List.mem_map_of_injective hemb_inj).mp h)
          have hu_not1 : emb u ∉ ws₁ := fun h => hu1 ((List.mem_map_of_injective hemb_inj).mp h)
          have hNo_bdry : ∀ w : Fin V, (u, w) ∉ bdryEdges₀ := by
            intro w hBdry
            rcases List.mem_append.mp (hBdry₀_perm.mem_iff.mp hBdry) with h0 | h1
            · dsimp only [cycPairs] at h0
              rcases List.mem_map.mp h0 with ⟨i, _, hEq⟩
              have hi_eq : γ₀[i.val]'i.isLt = u := (Prod.mk.inj hEq).1
              exact hu0 (hi_eq ▸ List.getElem_mem i.isLt)
            · dsimp only [cycPairs] at h1
              rcases List.mem_map.mp h1 with ⟨i, _, hEq⟩
              have hi_eq : γ₁[i.val]'i.isLt = u := (Prod.mk.inj hEq).1
              exact hu1 (hi_eq ▸ List.getElem_mem i.isLt)
          obtain ⟨us, hus_nd, hu_not, hBranch⟩ := hFans₀ u
          rcases hBranch with ⟨hlen3, hPerm_cyc⟩ | ⟨hlen2, hPerm_chn⟩
          · refine ⟨us.map emb, hus_nd.map hemb_inj,
              fun h => hu_not ((List.mem_map_of_injective hemb_inj).mp h),
              by simpa using hlen3, ?_⟩
            rw [hLink_tris_split (emb u),
                hConeLink_none c₀ ws₀ (emb u) hne_c0 hu_not0,
                hConeLink_none c₁ ws₁ (emb u) hne_c1 hu_not1,
                List.append_nil, List.append_nil, hLinkK_emb u, hCycPairs_emb us]
            exact hPerm_cyc.map (Prod.map emb emb)
          · exfalso
            exact hNo_bdry _ (hLinFan_endpoints u us hus_nd hlen2 hPerm_chn).1
    · by_cases hv0 : v.val = V
      · 
        have hv_eq : v = c₀ := Fin.ext hv0
        rw [hv_eq]
        have hc0_ne_c1 : c₀ ≠ c₁ := fun h => by
          have h2 := congrArg Fin.val h; dsimp [c₀, c₁] at h2; omega
        obtain ⟨hnd_r, hnot_r, hlen_r, hPerm_r⟩ :=
          hConeLink_apex c₀ ws₀ hws₀_nodup hws₀_len hc₀_not_ws₀
        refine ⟨ws₀.reverse, hnd_r, hnot_r, hlen_r, ?_⟩
        rw [hLink_tris_split c₀, hLinkK_ge c₀ (le_rfl),
            hConeLink_none c₁ ws₁ c₀ hc0_ne_c1 hc₀_not_ws₁,
            List.nil_append, List.append_nil]
        exact hPerm_r
      · 
        have hv1 : v.val = V + 1 := by omega
        have hv_eq : v = c₁ := Fin.ext hv1
        rw [hv_eq]
        have hc1_ne_c0 : c₁ ≠ c₀ := fun h => by
          have h2 := congrArg Fin.val h; dsimp [c₀, c₁] at h2; omega
        obtain ⟨hnd_r, hnot_r, hlen_r, hPerm_r⟩ :=
          hConeLink_apex c₁ ws₁ hws₁_nodup hws₁_len hc₁_not_ws₁
        refine ⟨ws₁.reverse, hnd_r, hnot_r, hlen_r, ?_⟩
        rw [hLink_tris_split c₁, hLinkK_ge c₁ (by dsimp [c₁]; omega),
            hConeLink_none c₀ ws₀ c₁ hc1_ne_c0 hc₁_not_ws₀,
            List.nil_append, List.nil_append]
        exact hPerm_r

  exact ⟨nV, tris,
    ⟨hnV_pos, hTris_ne, hTris_nodup, hTris_distinct,
     hDir_nodup, hDir_paired, hTris_fans, hTris_skel⟩,
    hEuler_eq⟩


theorem closed_comb_surf_cohom_rank_and_cycle_orth : ∀ (nV : ℕ) (tris : List (CombTri nV)),
      IsClosedOriSurf2 nV tris →
      LinearMap.range (combD0 nV tris) ≤ LinearMap.ker (combD1 nV tris) ∧
      2 * ((Module.finrank ℚ ↥(LinearMap.ker (combD1 nV tris)) : ℤ) -
           (Module.finrank ℚ ↥(LinearMap.range (combD0 nV tris)) : ℤ)) =
        (tris.length : ℤ) - 2 * (nV : ℤ) + 4 ∧
      (∀ α : ↥(combUndirEdges nV tris) → ℚ,
        α ∈ LinearMap.range (combD0 nV tris) ↔
          ∀ z ∈ LinearMap.ker (combPartial1 nV tris),
            ∑ e : ↥(combUndirEdges nV tris), α e * z e = 0) :=
by
  intro nV tris hClosed
  rcases hClosed with ⟨hnV, hTrisNe, _hTrisNodup, hDistinct, hNodupDir, hSymmDir, hFans, hSkelConn⟩

  
  have hIrrefl : ∀ e ∈ combDirEdges tris, e.1 ≠ e.2 := by
    intro e he
    rcases List.mem_flatMap.mp he with ⟨t, ht, he_side⟩
    rcases hDistinct t ht with ⟨h12, h23, h31⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_side
    rcases he_side with rfl | rfl | rfl
    · exact h12
    · exact h23
    · exact h31

  
  
  
  have hLenDir : (combDirEdges tris).length = 3 * tris.length := by
    unfold combDirEdges
    induction tris with
    | nil => simp
    | cons _ _ ih => simp; omega

  let D : Finset (Fin nV × Fin nV) := (combDirEdges tris).toFinset
  have hDCard : D.card = 3 * tris.length := by
    dsimp only [D]
    rw [List.toFinset_card_of_nodup hNodupDir, hLenDir]

  have hPart :
      (combUndirEdges nV tris).card + (D.filter (fun e => ¬ e.1 < e.2)).card = D.card :=
    Finset.card_filter_add_card_filter_not (fun e : Fin nV × Fin nV => e.1 < e.2)

  have hSwapCard :
      (combUndirEdges nV tris).card = (D.filter (fun e => ¬ e.1 < e.2)).card := by
    refine Finset.card_bijective Prod.swap Prod.swap_bijective (fun ⟨x, y⟩ => ?_)
    simp only [combUndirEdges, D, Finset.mem_filter, List.mem_toFinset, Prod.swap_prod_mk]
    constructor
    · rintro ⟨hxy, hlt⟩
      exact ⟨hSymmDir (x, y) hxy, not_lt_of_gt hlt⟩
    · rintro ⟨hyx, hnlt⟩
      have hne : y ≠ x := hIrrefl (y, x) hyx
      exact ⟨hSymmDir (y, x) hyx, lt_of_le_of_ne (not_lt.mp hnlt) hne.symm⟩

  have hCard : 2 * (combUndirEdges nV tris).card = 3 * tris.length := by
    omega

  have hSkewD0 : ∀ (f : Fin nV → ℚ) (x y : Fin nV),
      (x, y) ∈ combDirEdges tris →
      combEvalSkew (combD0 nV tris f) x y = f y - f x := by
    intro f x y hxy_dir
    have hne : x ≠ y := hIrrefl (x, y) hxy_dir
    have hyx_dir : (y, x) ∈ combDirEdges tris := hSymmDir (x, y) hxy_dir
    unfold combEvalSkew
    by_cases hlt : x < y
    · have hmem : (x, y) ∈ combUndirEdges nV tris :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hxy_dir, hlt⟩
      simp only [hmem, ↓reduceDIte]
      rfl
    · have hnot1 : (x, y) ∉ combUndirEdges nV tris :=
        fun h => hlt (Finset.mem_filter.mp h).2
      have hgt : y < x := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      have hmem2 : (y, x) ∈ combUndirEdges nV tris :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hyx_dir, hgt⟩
      simp only [hnot1, hmem2, ↓reduceDIte]
      change -(f x - f y) = f y - f x
      ring

  have hRangeLe : LinearMap.range (combD0 nV tris) ≤ LinearMap.ker (combD1 nV tris) := by
    rintro α ⟨f, rfl⟩
    rw [LinearMap.mem_ker]
    ext i
    let t := tris[i.val]'i.isLt
    have ht : t ∈ tris := List.getElem_mem i.isLt
    have hs1 : (t.1, t.2.1) ∈ combDirEdges tris :=
      List.mem_flatMap.mpr ⟨t, ht, by simp⟩
    have hs2 : (t.2.1, t.2.2) ∈ combDirEdges tris :=
      List.mem_flatMap.mpr ⟨t, ht, by simp⟩
    have hs3 : (t.2.2, t.1) ∈ combDirEdges tris :=
      List.mem_flatMap.mpr ⟨t, ht, by simp⟩
    change combEvalSkew (combD0 nV tris f) t.1 t.2.1 +
        combEvalSkew (combD0 nV tris f) t.2.1 t.2.2 +
        combEvalSkew (combD0 nV tris f) t.2.2 t.1 = 0
    rw [hSkewD0 f t.1 t.2.1 hs1, hSkewD0 f t.2.1 t.2.2 hs2, hSkewD0 f t.2.2 t.1 hs3]
    ring

  
  
  
  let v₀ : Fin nV := ⟨0, hnV⟩
  let oneV : Fin nV → ℚ := fun _ => 1
  have honeV_ne : oneV ≠ 0 := fun h => one_ne_zero (congr_fun h v₀)

  have hKerD0 : LinearMap.ker (combD0 nV tris) = Submodule.span ℚ ({oneV} : Set (Fin nV → ℚ)) := by
    refine le_antisymm ?_ ?_
    · intro f hf
      rw [LinearMap.mem_ker] at hf
      have hDirEq : ∀ x y : Fin nV, (x, y) ∈ combDirEdges tris → f x = f y := by
        intro x y hdir
        have h0 := hSkewD0 f x y hdir
        rw [hf] at h0
        have hskew0 : combEvalSkew (0 : ↥(combUndirEdges nV tris) → ℚ) x y = 0 := by
          unfold combEvalSkew
          split_ifs <;> simp
        linarith
      have hStepEq : ∀ x y : Fin nV,
          ((x, y) ∈ combDirEdges tris ∨ (y, x) ∈ combDirEdges tris) → f x = f y := by
        rintro x y (h1 | h2)
        · exact hDirEq x y h1
        · exact (hDirEq y x h2).symm
      have hConstGen : ∀ u w : Fin nV, f u = f w := by
        intro u w
        have hPath := hSkelConn u w
        induction hPath using Relation.ReflTransGen.head_induction_on with
        | refl => rfl
        | head hxy _ ih => exact (hStepEq _ _ hxy).trans ih
      rw [Submodule.mem_span_singleton]
      refine ⟨f v₀, ?_⟩
      ext w
      simp [oneV, hConstGen v₀ w]
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      ext e
      simp [combD0, oneV]

  have hKerD0Dim : Module.finrank ℚ ↥(LinearMap.ker (combD0 nV tris)) = 1 := by
    rw [hKerD0]
    exact finrank_span_singleton honeV_ne

  have hRankD0 : Module.finrank ℚ ↥(LinearMap.range (combD0 nV tris)) + 1 = nV := by
    have hRN := LinearMap.finrank_range_add_finrank_ker (combD0 nV tris)
    have hDom : Module.finrank ℚ (Fin nV → ℚ) = nV := Module.finrank_fin_fun ℚ
    omega

  
  
  
  let T : ℕ := tris.length
  have hT_pos : 0 < T :=
    Nat.pos_of_ne_zero (fun h => hTrisNe (List.length_eq_zero_iff.mp h))
  let i₀ : Fin T := ⟨0, hT_pos⟩
  let triSides : CombTri nV → List (Fin nV × Fin nV) :=
    fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]

  have hNodupFlat : (tris.flatMap triSides).Nodup := hNodupDir
  obtain ⟨hSideNodup, hSidePairwise⟩ := List.nodup_flatMap.mp hNodupFlat
  have hSideGet : ∀ (a b : ℕ) (ha : a < T) (hb : b < T), a < b →
      List.Disjoint (triSides (tris[a]'ha)) (triSides (tris[b]'hb)) :=
    List.pairwise_iff_getElem.mp hSidePairwise

  have hUniqueOwner : ∀ (i₁ i₂ : Fin T) (d : Fin nV × Fin nV),
      d ∈ triSides (tris[i₁.val]'i₁.isLt) →
      d ∈ triSides (tris[i₂.val]'i₂.isLt) →
      i₁ = i₂ := by
    intro i₁ i₂ d hd₁ hd₂
    by_contra hne
    have hval : i₁.val ≠ i₂.val := fun hv => hne (Fin.ext hv)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · exact hSideGet i₁.val i₂.val i₁.isLt i₂.isLt hlt hd₁ hd₂
    · exact hSideGet i₂.val i₁.val i₂.isLt i₁.isLt hgt hd₂ hd₁

  have hOwnerExists : ∀ d ∈ combDirEdges tris,
      ∃ i : Fin T, d ∈ triSides (tris[i.val]'i.isLt) := by
    intro d hd
    rcases List.mem_flatMap.mp hd with ⟨t, ht, hdt⟩
    rcases List.mem_iff_getElem.mp ht with ⟨idx, hidx, rfl⟩
    exact ⟨⟨idx, hidx⟩, hdt⟩

  have hNodup3Sum : ∀ (a b c d : Fin nV × Fin nV), [a, b, c].Nodup →
      (if a = d then (1 : ℚ) else 0) +
      (if b = d then 1 else 0) +
      (if c = d then 1 else 0) =
      if d ∈ ([a, b, c] : List (Fin nV × Fin nV)) then 1 else 0 := by
    intro a b c d hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    rcases hnd with ⟨⟨hab, hac⟩, hbc, _⟩
    by_cases had : a = d
    · have hbd : b ≠ d := fun h => hab (had.trans h.symm)
      have hcd : c ≠ d := fun h => hac (had.trans h.symm)
      simp [had, hbd, hcd]
    · by_cases hbd : b = d
      · have hcd : c ≠ d := fun h => hbc (hbd.trans h.symm)
        simp [had, hbd, hcd]
      · by_cases hcd : c = d
        · simp [had, hbd, hcd]
        · simp [had, hbd, hcd, Ne.symm had, Ne.symm hbd, Ne.symm hcd]

  have hSkewSingle : ∀ (e : ↥(combUndirEdges nV tris)) (x y : Fin nV),
      combEvalSkew (Pi.single e (1 : ℚ)) x y =
        (if (x, y) = e.val then 1 else 0) - (if (y, x) = e.val then 1 else 0) := by
    intro e x y
    have he_lt : e.val.1 < e.val.2 := (Finset.mem_filter.mp e.property).2
    unfold combEvalSkew
    by_cases hxy : (x, y) ∈ combUndirEdges nV tris
    · simp only [hxy, ↓reduceDIte]
      have hxy_lt : x < y := (Finset.mem_filter.mp hxy).2
      have hyx_ne : (y, x) ≠ e.val := by
        intro hEq
        have hy : y = e.val.1 := congrArg Prod.fst hEq
        have hx : x = e.val.2 := congrArg Prod.snd hEq
        rw [hy, hx] at hxy_lt
        exact lt_asymm he_lt hxy_lt
      simp only [hyx_ne, ↓reduceIte, sub_zero]
      by_cases hEq : (x, y) = e.val
      · have hSub : (⟨(x, y), hxy⟩ : ↥(combUndirEdges nV tris)) = e := Subtype.ext hEq
        rw [hSub, Pi.single_eq_same]
        simp only [hEq, ↓reduceIte]
      · have hSub : (⟨(x, y), hxy⟩ : ↥(combUndirEdges nV tris)) ≠ e :=
          fun h => hEq (congrArg Subtype.val h)
        simp only [hEq, ↓reduceIte, Pi.single_eq_of_ne hSub]
    · simp only [hxy, ↓reduceDIte]
      have hxy_ne : (x, y) ≠ e.val := fun hEq => hxy (hEq ▸ e.property)
      simp only [hxy_ne, ↓reduceIte, zero_sub]
      by_cases hyx : (y, x) ∈ combUndirEdges nV tris
      · simp only [hyx, ↓reduceDIte]
        by_cases hEq : (y, x) = e.val
        · have hSub : (⟨(y, x), hyx⟩ : ↥(combUndirEdges nV tris)) = e := Subtype.ext hEq
          rw [hSub, Pi.single_eq_same]
          simp only [hEq, ↓reduceIte]
        · have hSub : (⟨(y, x), hyx⟩ : ↥(combUndirEdges nV tris)) ≠ e :=
            fun h => hEq (congrArg Subtype.val h)
          simp only [hEq, ↓reduceIte, Pi.single_eq_of_ne hSub, neg_zero]
      · simp only [hyx, ↓reduceDIte]
        have hyx_ne : (y, x) ≠ e.val := fun hEq => hyx (hEq ▸ e.property)
        simp only [hyx_ne, ↓reduceIte, neg_zero]

  have hD1Single : ∀ (e : ↥(combUndirEdges nV tris)) (i₁ i₂ : Fin T),
      e.val ∈ triSides (tris[i₁.val]'i₁.isLt) →
      (e.val.2, e.val.1) ∈ triSides (tris[i₂.val]'i₂.isLt) →
      combD1 nV tris (Pi.single e (1 : ℚ)) =
        Pi.single i₁ (1 : ℚ) - Pi.single i₂ (1 : ℚ) := by
    intro e i₁ i₂ he₁ he₂
    ext i
    let t := tris[i.val]'i.isLt
    have ht : t ∈ tris := List.getElem_mem i.isLt
    have hnd : (triSides t).Nodup := hSideNodup t ht
    change combEvalSkew (Pi.single e (1 : ℚ)) t.1 t.2.1 +
        combEvalSkew (Pi.single e (1 : ℚ)) t.2.1 t.2.2 +
        combEvalSkew (Pi.single e (1 : ℚ)) t.2.2 t.1 =
      (Pi.single i₁ (1 : ℚ) : Fin T → ℚ) i - (Pi.single i₂ (1 : ℚ) : Fin T → ℚ) i
    rw [hSkewSingle, hSkewSingle, hSkewSingle]
    have hsw : ∀ a b : Fin nV, ((b, a) = e.val) ↔ ((a, b) = (e.val.2, e.val.1)) := by
      intro a b
      cases e with
      | mk ev hev =>
        cases ev
        simp [Prod.mk.injEq, and_comm]
    have hRearr :
        ((if (t.1, t.2.1) = e.val then (1 : ℚ) else 0) -
          (if (t.2.1, t.1) = e.val then 1 else 0)) +
        ((if (t.2.1, t.2.2) = e.val then 1 else 0) -
          (if (t.2.2, t.2.1) = e.val then 1 else 0)) +
        ((if (t.2.2, t.1) = e.val then 1 else 0) -
          (if (t.1, t.2.2) = e.val then 1 else 0)) =
        ((if (t.1, t.2.1) = e.val then 1 else 0) +
          (if (t.2.1, t.2.2) = e.val then 1 else 0) +
          (if (t.2.2, t.1) = e.val then 1 else 0)) -
        ((if (t.1, t.2.1) = (e.val.2, e.val.1) then 1 else 0) +
          (if (t.2.1, t.2.2) = (e.val.2, e.val.1) then 1 else 0) +
          (if (t.2.2, t.1) = (e.val.2, e.val.1) then 1 else 0)) := by
      simp only [hsw]
      ring
    rw [hRearr, hNodup3Sum _ _ _ e.val hnd, hNodup3Sum _ _ _ (e.val.2, e.val.1) hnd]
    have hiff1 : e.val ∈ ([ (t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1) ] : List _) ↔ i = i₁ :=
      ⟨fun hm => hUniqueOwner i i₁ e.val hm he₁, by rintro rfl; exact he₁⟩
    have hiff2 : (e.val.2, e.val.1) ∈ ([ (t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1) ] : List _) ↔ i = i₂ :=
      ⟨fun hm => hUniqueOwner i i₂ (e.val.2, e.val.1) hm he₂, by rintro rfl; exact he₂⟩
    rw [if_congr hiff1 rfl rfl, if_congr hiff2 rfl rfl]
    by_cases h1 : i = i₁ <;> by_cases h2 : i = i₂ <;> simp [h1, h2, Pi.single_apply]

  
  let linkFn : Fin nV → CombTri nV → Option (Fin nV × Fin nV) := fun v t =>
    if v = t.1 then some (t.2.1, t.2.2)
    else if v = t.2.1 then some (t.2.2, t.1)
    else if v = t.2.2 then some (t.1, t.2.1)
    else none

  let isVert : Fin nV → CombTri nV → Prop := fun v t =>
    v = t.1 ∨ v = t.2.1 ∨ v = t.2.2

  have hLinkL1 : ∀ (v : Fin nV) (t : CombTri nV) (p q : Fin nV),
      linkFn v t = some (p, q) →
      (v, p) ∈ triSides t ∧ (q, v) ∈ triSides t := by
    intro v t p q hfn
    dsimp only [linkFn] at hfn
    split_ifs at hfn with hv1 hv2 hv3
    · simp only [Option.some.injEq, Prod.mk.injEq] at hfn
      rcases hfn with ⟨rfl, rfl⟩
      subst hv1
      simp [triSides]
    · simp only [Option.some.injEq, Prod.mk.injEq] at hfn
      rcases hfn with ⟨rfl, rfl⟩
      subst hv2
      simp [triSides]
    · simp only [Option.some.injEq, Prod.mk.injEq] at hfn
      rcases hfn with ⟨rfl, rfl⟩
      subst hv3
      simp [triSides]

  have hLinkL2 : ∀ (v : Fin nV) (t : CombTri nV),
      isVert v t → ∃ a : Fin nV × Fin nV, linkFn v t = some a := by
    intro v t hvt
    dsimp only [linkFn]
    split_ifs with hv1 hv2 hv3
    · exact ⟨(t.2.1, t.2.2), rfl⟩
    · exact ⟨(t.2.2, t.1), rfl⟩
    · exact ⟨(t.1, t.2.1), rfl⟩
    · rcases hvt with h1 | h2 | h3
      · exact False.elim (hv1 h1)
      · exact False.elim (hv2 h2)
      · exact False.elim (hv3 h3)

  
  let E_hat := combUndirEdges nV tris
  let eT := dotProductEquiv ℚ (Fin T)
  let Φ₂ : (Fin T → ℚ) →ₗ[ℚ] Module.Dual ℚ (↥E_hat → ℚ) :=
    (combD1 nV tris).dualMap ∘ₗ eT.toLinearMap

  let oneT : Fin T → ℚ := fun _ => 1
  have honeT_ne : oneT ≠ 0 := fun h => one_ne_zero (congr_fun h i₀)

  have hKerPhi2 : LinearMap.ker Φ₂ = Submodule.span ℚ ({oneT} : Set (Fin T → ℚ)) := by
    refine le_antisymm ?_ ?_
    · intro c hc
      rw [LinearMap.mem_ker] at hc
      have hDotZero : ∀ e : ↥E_hat, c ⬝ᵥ combD1 nV tris (Pi.single e (1 : ℚ)) = 0 := by
        intro e
        have hEval : (Φ₂ c) (Pi.single e (1 : ℚ)) = 0 := by rw [hc]; rfl
        simpa [Φ₂, eT, LinearMap.comp_apply, LinearMap.dualMap_apply,
          dotProductEquiv_apply_apply] using hEval

      have hOppEq : ∀ (x y : Fin nV) (i₁ i₂ : Fin T),
          (x, y) ∈ triSides (tris[i₁.val]'i₁.isLt) →
          (y, x) ∈ triSides (tris[i₂.val]'i₂.isLt) →
          c i₁ = c i₂ := by
        intro x y i₁ i₂ hxy₁ hyx₂
        have hxy_dir : (x, y) ∈ combDirEdges tris :=
          List.mem_flatMap.mpr ⟨tris[i₁.val]'i₁.isLt, List.getElem_mem i₁.isLt, hxy₁⟩
        have hyx_dir : (y, x) ∈ combDirEdges tris :=
          List.mem_flatMap.mpr ⟨tris[i₂.val]'i₂.isLt, List.getElem_mem i₂.isLt, hyx₂⟩
        have hne : x ≠ y := hIrrefl (x, y) hxy_dir
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · let e : ↥E_hat :=
            ⟨(x, y), Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hxy_dir, hlt⟩⟩
          have hd0 := hDotZero e
          rw [hD1Single e i₁ i₂ hxy₁ hyx₂, dotProduct_sub, dotProduct_single,
            dotProduct_single, mul_one, mul_one] at hd0
          linarith
        · let e : ↥E_hat :=
            ⟨(y, x), Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hyx_dir, hgt⟩⟩
          have hd0 := hDotZero e
          rw [hD1Single e i₂ i₁ hyx₂ hxy₁, dotProduct_sub, dotProduct_single,
            dotProduct_single, mul_one, mul_one] at hd0
          linarith

      have hStarEq : ∀ (v : Fin nV) (i₁ i₂ : Fin T),
          isVert v (tris[i₁.val]'i₁.isLt) →
          isVert v (tris[i₂.val]'i₂.isLt) →
          c i₁ = c i₂ := by
        intro v i₁ i₂ hv₁ hv₂
        obtain ⟨us, _hus_nd, _hv_not, hk3, hPerm⟩ := hFans v
        let k := us.length
        have hk_pos : 0 < k := by omega
        have hExForR : ∀ (r : ℕ) (hr : r < k),
            ∃ j : Fin T,
              linkFn v (tris[j.val]'j.isLt) =
                some (us[r]'hr, us[(r + 1) % k]'(Nat.mod_lt _ hk_pos)) := by
          intro r hr
          have hmem_cyc :
              (us[r]'hr, us[(r + 1) % k]'(Nat.mod_lt _ hk_pos)) ∈
                (List.finRange k).map (fun m : Fin k =>
                  (us[m.val]'m.isLt,
                   us[(m.val + 1) % k]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))) :=
            List.mem_map.mpr ⟨⟨r, hr⟩, List.mem_finRange ⟨r, hr⟩, rfl⟩
          have hmem_arr :
              (us[r]'hr, us[(r + 1) % k]'(Nat.mod_lt _ hk_pos)) ∈ combLinkArrows tris v :=
            hPerm.symm.mem_iff.mp hmem_cyc
          rcases List.mem_filterMap.mp hmem_arr with ⟨t, ht, hfn⟩
          rcases List.mem_iff_getElem.mp ht with ⟨idx, hidx, rfl⟩
          exact ⟨⟨idx, hidx⟩, hfn⟩
        obtain ⟨j₀, hj₀⟩ := hExForR 0 hk_pos
        have hStepR : ∀ r : ℕ, ∀ (hr : r < k) (j : Fin T),
            linkFn v (tris[j.val]'j.isLt) =
              some (us[r]'hr, us[(r + 1) % k]'(Nat.mod_lt _ hk_pos)) →
            c j = c j₀ := by
          intro r
          induction r with
          | zero =>
            intro hr j hj
            have h1 := (hLinkL1 v (tris[j.val]'j.isLt) _ _ hj).1
            have h0 := (hLinkL1 v (tris[j₀.val]'j₀.isLt) _ _ hj₀).1
            have heq : j = j₀ := hUniqueOwner j j₀ (v, us[0]'hk_pos) h1 h0
            rw [heq]
          | succ r ih =>
            intro hr1 j hj1
            have hr : r < k := Nat.lt_of_succ_lt hr1
            obtain ⟨jr, hjr⟩ := hExForR r hr
            have hc_jr : c jr = c j₀ := ih hr jr hjr
            have h_qr : (us[(r + 1) % k]'(Nat.mod_lt _ hk_pos), v) ∈
                triSides (tris[jr.val]'jr.isLt) :=
              (hLinkL1 v (tris[jr.val]'jr.isLt) _ _ hjr).2
            have hmod : (r + 1) % k = r + 1 := Nat.mod_eq_of_lt hr1
            have hus_eq : us[(r + 1) % k]'(Nat.mod_lt _ hk_pos) = us[r + 1]'hr1 := by
              congr 1
            rw [hus_eq] at h_qr
            have h_pj1 : (v, us[r + 1]'hr1) ∈ triSides (tris[j.val]'j.isLt) :=
              (hLinkL1 v (tris[j.val]'j.isLt) _ _ hj1).1
            exact (hOppEq v (us[r + 1]'hr1) j jr h_pj1 h_qr).trans hc_jr
        have hEqJ0 : ∀ (i : Fin T), isVert v (tris[i.val]'i.isLt) → c i = c j₀ := by
          intro i hvi
          obtain ⟨a, ha⟩ := hLinkL2 v (tris[i.val]'i.isLt) hvi
          have ha_mem : a ∈ combLinkArrows tris v :=
            List.mem_filterMap.mpr ⟨tris[i.val]'i.isLt, List.getElem_mem i.isLt, ha⟩
          have ha_cyc := hPerm.mem_iff.mp ha_mem
          rcases List.mem_map.mp ha_cyc with ⟨m, _, rfl⟩
          exact hStepR m.val m.isLt i ha
        exact (hEqJ0 i₁ hv₁).trans (hEqJ0 i₂ hv₂).symm

      have hDirBothVerts : ∀ x y : Fin nV, (x, y) ∈ combDirEdges tris →
          ∃ m : Fin T, isVert x (tris[m.val]'m.isLt) ∧ isVert y (tris[m.val]'m.isLt) := by
        intro x y hdir
        obtain ⟨m, hm⟩ := hOwnerExists (x, y) hdir
        refine ⟨m, ?_⟩
        simp only [triSides, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
        · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
        · exact ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩

      have hPathConst : ∀ (u w : Fin nV) (i₁ i₂ : Fin T),
          isVert u (tris[i₁.val]'i₁.isLt) →
          isVert w (tris[i₂.val]'i₂.isLt) →
          c i₁ = c i₂ := by
        intro u w
        have hPath := hSkelConn u w
        induction hPath using Relation.ReflTransGen.head_induction_on with
        | refl =>
          intro i₁ i₂ hu hw
          exact hStarEq _ i₁ i₂ hu hw
        | head hstep _ ih =>
          intro i₁ i₂ hx hw
          rcases hstep with h1 | h2
          · obtain ⟨m, hxm, hym⟩ := hDirBothVerts _ _ h1
            exact (hStarEq _ i₁ m hx hxm).trans (ih m i₂ hym hw)
          · obtain ⟨m, hym, hxm⟩ := hDirBothVerts _ _ h2
            exact (hStarEq _ i₁ m hx hxm).trans (ih m i₂ hym hw)

      rw [Submodule.mem_span_singleton]
      refine ⟨c i₀, ?_⟩
      ext i
      have hcEq : c i₀ = c i :=
        hPathConst (tris[i₀.val]'i₀.isLt).1 (tris[i.val]'i.isLt).1 i₀ i (Or.inl rfl) (Or.inl rfl)
      simp [oneT, hcEq]
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      refine LinearMap.ext (fun α => ?_)
      have hSingleZero : ∀ e : ↥E_hat, (Φ₂ oneT) (Pi.single e (1 : ℚ)) = 0 := by
        intro e
        have he_dir : e.val ∈ combDirEdges tris :=
          List.mem_toFinset.mp (Finset.mem_filter.mp e.property).1
        have he_rev : (e.val.2, e.val.1) ∈ combDirEdges tris := hSymmDir e.val he_dir
        obtain ⟨i₁, hi₁⟩ := hOwnerExists e.val he_dir
        obtain ⟨i₂, hi₂⟩ := hOwnerExists (e.val.2, e.val.1) he_rev
        change oneT ⬝ᵥ combD1 nV tris (Pi.single e (1 : ℚ)) = 0
        rw [hD1Single e i₁ i₂ hi₁ hi₂, dotProduct_sub, dotProduct_single,
          dotProduct_single]
        simp [oneT]
      have hα : α = ∑ e : ↥E_hat, α e • Pi.single e (1 : ℚ) := pi_eq_sum_univ' α
      rw [hα, map_sum]
      refine Finset.sum_eq_zero (fun e _ => ?_)
      rw [map_smul, hSingleZero e, smul_zero]

  have hKerPhi2Dim : Module.finrank ℚ ↥(LinearMap.ker Φ₂) = 1 := by
    rw [hKerPhi2]
    exact finrank_span_singleton honeT_ne

  have hRangePhi2Eq : LinearMap.range Φ₂ = LinearMap.range (combD1 nV tris).dualMap := by
    dsimp only [Φ₂]
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr eT.surjective, Submodule.map_top]

  have hRangePhi2Dim :
      Module.finrank ℚ ↥(LinearMap.range Φ₂) =
        Module.finrank ℚ ↥(LinearMap.range (combD1 nV tris)) := by
    rw [hRangePhi2Eq]
    exact LinearMap.finrank_range_dualMap_eq_finrank_range (combD1 nV tris)

  have hKerD1 :
      Module.finrank ℚ ↥(LinearMap.ker (combD1 nV tris)) + T = E_hat.card + 1 := by
    have hRN_Phi := LinearMap.finrank_range_add_finrank_ker Φ₂
    have hDomT : Module.finrank ℚ (Fin T → ℚ) = T := Module.finrank_fin_fun ℚ
    have hRN_D1 := LinearMap.finrank_range_add_finrank_ker (combD1 nV tris)
    have hDomE : Module.finrank ℚ (↥(combUndirEdges nV tris) → ℚ) = E_hat.card := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    rw [hDomT] at hRN_Phi
    rw [hDomE] at hRN_D1
    omega

  
  
  
  let eV := dotProductEquiv ℚ (Fin nV)
  let eE := dotProductEquiv ℚ ↥E_hat

  have hTrans :
      eE.toLinearMap ∘ₗ combD0 nV tris =
        (combPartial1 nV tris).dualMap ∘ₗ eV.toLinearMap := by
    refine LinearMap.ext (fun f => LinearMap.ext (fun z => ?_))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.dualMap_apply]
    rw [dotProductEquiv_apply_apply, dotProductEquiv_apply_apply]
    simp only [dotProduct]
    have hLHS :
        (∑ e : ↥E_hat, (combD0 nV tris f) e * z e) =
          (∑ e : ↥E_hat, f e.val.2 * z e) - (∑ e : ↥E_hat, f e.val.1 * z e) := by
      change (∑ e : ↥E_hat, (f e.val.2 - f e.val.1) * z e) = _
      simp only [sub_mul, Finset.sum_sub_distrib]
    have hRHS :
        (∑ v : Fin nV, f v * (combPartial1 nV tris z) v) =
          (∑ e : ↥E_hat, f e.val.2 * z e) - (∑ e : ↥E_hat, f e.val.1 * z e) := by
      change (∑ v : Fin nV, f v *
        ((∑ e : ↥E_hat, if e.val.2 = v then z e else 0) -
         (∑ e : ↥E_hat, if e.val.1 = v then z e else 0))) = _
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm (f := fun v (e : ↥E_hat) => if e.val.2 = v then f v * z e else 0),
          Finset.sum_comm (f := fun v (e : ↥E_hat) => if e.val.1 = v then f v * z e else 0)]
      simp
    rw [hLHS, hRHS]

  have hMapRange :
      Submodule.map eE.toLinearMap (LinearMap.range (combD0 nV tris)) =
        (LinearMap.ker (combPartial1 nV tris)).dualAnnihilator := by
    have hEq := congrArg LinearMap.range hTrans
    rw [LinearMap.range_comp, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr eV.surjective, Submodule.map_top,
      LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hEq
    exact hEq

  have hOrth : ∀ α : ↥E_hat → ℚ,
      α ∈ LinearMap.range (combD0 nV tris) ↔
        ∀ z ∈ LinearMap.ker (combPartial1 nV tris),
          ∑ e : ↥E_hat, α e * z e = 0 := by
    intro α
    have hMemMap :
        α ∈ LinearMap.range (combD0 nV tris) ↔
          eE α ∈ Submodule.map eE.toLinearMap (LinearMap.range (combD0 nV tris)) := by
      constructor
      · intro hα
        exact Submodule.mem_map_of_mem hα
      · intro hMap
        rcases Submodule.mem_map.mp hMap with ⟨β, hβ, hEq⟩
        have hβα : β = α := eE.injective hEq
        exact hβα ▸ hβ
    rw [hMemMap, hMapRange, Submodule.mem_dualAnnihilator]
    simp only [eE, dotProductEquiv_apply_apply, dotProduct]

  
  
  
  refine ⟨hRangeLe, ?_, hOrth⟩
  dsimp only [T, E_hat] at hKerD1
  omega


theorem closed_comb_surf_barycentric_cup_even_betti : ∀ (nV : ℕ) (tris : List (CombTri nV)),
      IsClosedOriSurf2 nV tris →
      LinearMap.range (combD0 nV tris) ≤ LinearMap.ker (combD1 nV tris) →
      (∀ α : ↥(combUndirEdges nV tris) → ℚ,
        α ∈ LinearMap.range (combD0 nV tris) ↔
          ∀ z ∈ LinearMap.ker (combPartial1 nV tris),
            ∑ e : ↥(combUndirEdges nV tris), α e * z e = 0) →
      ∃ g : ℕ,
        Module.finrank ℚ ↥(LinearMap.ker (combD1 nV tris)) =
          Module.finrank ℚ ↥(LinearMap.range (combD0 nV tris)) + 2 * g :=
by
  intro nV tris hClosed hRangeLe hOrth
  obtain ⟨_hnV, _htris_ne, _htris_nodup, htris_dist, hDir_nodup, hDir_symm, hFans_ex, _hSkel⟩ :=
    hClosed

  let E_hat := combUndirEdges nV tris

  let combCupTriTerm : (↥E_hat → ℚ) → (↥E_hat → ℚ) → CombTri nV → ℚ :=
    fun α β t =>
      combEvalSkew α t.1 t.2.1 * (combEvalSkew β t.2.1 t.2.2 - combEvalSkew β t.2.2 t.1) +
      combEvalSkew α t.2.1 t.2.2 * (combEvalSkew β t.2.2 t.1 - combEvalSkew β t.1 t.2.1) +
      combEvalSkew α t.2.2 t.1 * (combEvalSkew β t.1 t.2.1 - combEvalSkew β t.2.1 t.2.2)

  let combCupPairing : (↥E_hat → ℚ) → (↥E_hat → ℚ) → ℚ :=
    fun α β => ∑ i : Fin tris.length, combCupTriTerm α β (tris[i.val]'i.isLt)

  let combCycleArrows : List (Fin nV) → List (Fin nV × Fin nV) :=
    fun us =>
      (List.finRange us.length).map fun i =>
        (us[i.val]'i.isLt,
         us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))

  let fans : Fin nV → List (Fin nV) := fun v => Classical.choose (hFans_ex v)
  have hFans : ∀ v : Fin nV,
      (fans v).Nodup ∧ v ∉ fans v ∧ 3 ≤ (fans v).length ∧
      (combLinkArrows tris v).Perm (combCycleArrows (fans v)) :=
    fun v => Classical.choose_spec (hFans_ex v)

  let combFanPotential : (↥E_hat → ℚ) → Fin nV → Fin nV → ℚ :=
    fun z v w =>
      let us := fans v
      if w ∈ us then
        ∑ s ∈ Finset.range (List.idxOf w us),
          (combEvalSkew z v (us.getD s v) +
           combEvalSkew z v (us.getD ((s + 1) % us.length) v))
      else 0

  let combDualCocycle : (↥E_hat → ℚ) → (↥E_hat → ℚ) :=
    fun z e => combFanPotential z e.val.1 e.val.2 - combFanPotential z e.val.2 e.val.1

  have hEvalAdd : ∀ (γ₁ γ₂ : ↥E_hat → ℚ) (x y : Fin nV),
      combEvalSkew (γ₁ + γ₂) x y = combEvalSkew γ₁ x y + combEvalSkew γ₂ x y := by
    intro γ₁ γ₂ x y
    unfold combEvalSkew
    split_ifs <;> simp [Pi.add_apply]
    ring

  have hEvalSmul : ∀ (c : ℚ) (γ : ↥E_hat → ℚ) (x y : Fin nV),
      combEvalSkew (c • γ) x y = c * combEvalSkew γ x y := by
    intro c γ x y
    unfold combEvalSkew
    split_ifs <;> simp [Pi.smul_apply, smul_eq_mul]

  have hEvalSkew : ∀ (γ : ↥E_hat → ℚ) (x y : Fin nV),
      combEvalSkew γ y x = -combEvalSkew γ x y := by
    intro γ x y
    unfold combEvalSkew
    by_cases hxy : (x, y) ∈ combUndirEdges nV tris
    · have hlt : x < y := (Finset.mem_filter.mp hxy).2
      have hyx : (y, x) ∉ combUndirEdges nV tris := by
        intro h
        exact lt_asymm hlt (Finset.mem_filter.mp h).2
      simp only [hxy, hyx, ↓reduceDIte]
    · by_cases hyx : (y, x) ∈ combUndirEdges nV tris
      · simp only [hxy, hyx, ↓reduceDIte, neg_neg]
      · simp only [hxy, hyx, ↓reduceDIte, neg_zero]

  have hDirNe : ∀ {x y : Fin nV}, (x, y) ∈ combDirEdges tris → x ≠ y := by
    intro x y hmem
    rcases List.mem_flatMap.mp hmem with ⟨t, ht, hmem3⟩
    obtain ⟨hne12, hne23, hne31⟩ := htris_dist t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem3
    rcases hmem3 with h1 | h2 | h3
    · cases h1; exact hne12
    · cases h2; exact hne23
    · cases h3; exact hne31

  have hTriDirEdges : ∀ {t : CombTri nV}, t ∈ tris →
      (t.1, t.2.1) ∈ combDirEdges tris ∧
      (t.2.1, t.2.2) ∈ combDirEdges tris ∧
      (t.2.2, t.1) ∈ combDirEdges tris := by
    intro t ht
    refine ⟨?_, ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨t, ht, by simp⟩
    · exact List.mem_flatMap.mpr ⟨t, ht, by simp⟩
    · exact List.mem_flatMap.mpr ⟨t, ht, by simp⟩

  have hEvalDiff : ∀ (Φ : Fin nV → Fin nV → ℚ) {x y : Fin nV},
      (x, y) ∈ combDirEdges tris →
      combEvalSkew (fun e : ↥E_hat => Φ e.val.1 e.val.2 - Φ e.val.2 e.val.1) x y =
        Φ x y - Φ y x := by
    intro Φ x y hxy_dir
    have hne : x ≠ y := hDirNe hxy_dir
    have hyx_dir : (y, x) ∈ combDirEdges tris := hDir_symm (x, y) hxy_dir
    unfold combEvalSkew
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hxy_mem : (x, y) ∈ combUndirEdges nV tris :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hxy_dir, hlt⟩
      simp only [hxy_mem, ↓reduceDIte]
    · have hxy_not : (x, y) ∉ combUndirEdges nV tris := by
        intro h
        exact lt_asymm hgt (Finset.mem_filter.mp h).2
      have hyx_mem : (y, x) ∈ combUndirEdges nV tris :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hyx_dir, hgt⟩
      simp only [hxy_not, hyx_mem, ↓reduceDIte]
      ring

  have hEvalD0 : ∀ (f : Fin nV → ℚ) {x y : Fin nV},
      (x, y) ∈ combDirEdges tris →
      combEvalSkew (combD0 nV tris f) x y = f y - f x := by
    intro f x y hxy_dir
    exact hEvalDiff (fun _ w => f w) hxy_dir

  have hSumDirEdges : ∀ (L : List (CombTri nV)) (g : Fin nV × Fin nV → ℚ),
      (∑ i : Fin L.length,
        (g ((L[i.val]'i.isLt).1, (L[i.val]'i.isLt).2.1) +
         g ((L[i.val]'i.isLt).2.1, (L[i.val]'i.isLt).2.2) +
         g ((L[i.val]'i.isLt).2.2, (L[i.val]'i.isLt).1))) =
      ((combDirEdges L).map g).sum := by
    intro L g
    induction L with
    | nil =>
      simp [combDirEdges]
    | cons t ts ih =>
      change (∑ i : Fin (ts.length + 1),
        (g (((t :: ts)[i.val]'i.isLt).1, ((t :: ts)[i.val]'i.isLt).2.1) +
         g (((t :: ts)[i.val]'i.isLt).2.1, ((t :: ts)[i.val]'i.isLt).2.2) +
         g (((t :: ts)[i.val]'i.isLt).2.2, ((t :: ts)[i.val]'i.isLt).1))) = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      rw [ih]
      simp only [combDirEdges, List.flatMap_cons, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      ring

  have hSumLinkArrows : ∀ (L : List (CombTri nV))
      (hDistL : ∀ t ∈ L, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1)
      (F : Fin nV → Fin nV × Fin nV → ℚ),
      (∑ i : Fin L.length,
        (F (L[i.val]'i.isLt).1 ((L[i.val]'i.isLt).2.1, (L[i.val]'i.isLt).2.2) +
         F (L[i.val]'i.isLt).2.1 ((L[i.val]'i.isLt).2.2, (L[i.val]'i.isLt).1) +
         F (L[i.val]'i.isLt).2.2 ((L[i.val]'i.isLt).1, (L[i.val]'i.isLt).2.1))) =
      ∑ v : Fin nV, ((combLinkArrows L v).map (F v)).sum := by
    intro L hDistL F
    induction L with
    | nil =>
      simp [combLinkArrows]
    | cons t ts ih =>
      obtain ⟨hab, hbc, hca⟩ := hDistL t List.mem_cons_self
      have hDistTs : ∀ t' ∈ ts, t'.1 ≠ t'.2.1 ∧ t'.2.1 ≠ t'.2.2 ∧ t'.2.2 ≠ t'.1 :=
        fun t' ht' => hDistL t' (List.mem_cons_of_mem t ht')
      change (∑ i : Fin (ts.length + 1),
        (F ((t :: ts)[i.val]'i.isLt).1 (((t :: ts)[i.val]'i.isLt).2.1, ((t :: ts)[i.val]'i.isLt).2.2) +
         F ((t :: ts)[i.val]'i.isLt).2.1 (((t :: ts)[i.val]'i.isLt).2.2, ((t :: ts)[i.val]'i.isLt).1) +
         F ((t :: ts)[i.val]'i.isLt).2.2 (((t :: ts)[i.val]'i.isLt).1, ((t :: ts)[i.val]'i.isLt).2.1))) = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      rw [ih hDistTs]
      have hStepV : ∀ v : Fin nV,
          ((combLinkArrows (t :: ts) v).map (F v)).sum =
            (if v = t.1 then F t.1 (t.2.1, t.2.2) else 0) +
            (if v = t.2.1 then F t.2.1 (t.2.2, t.1) else 0) +
            (if v = t.2.2 then F t.2.2 (t.1, t.2.1) else 0) +
            ((combLinkArrows ts v).map (F v)).sum := by
        intro v
        unfold combLinkArrows
        rw [List.filterMap_cons]
        by_cases h1 : v = t.1
        · subst h1
          have hne2 : t.1 ≠ t.2.1 := hab
          have hne3 : t.1 ≠ t.2.2 := hca.symm
          simp [hne2, hne3]
        · by_cases h2 : v = t.2.1
          · subst h2
            have hne3 : t.2.1 ≠ t.2.2 := hbc
            simp [h1, hne3]
          · by_cases h3 : v = t.2.2
            · subst h3
              simp [h1, h2]
            · simp [h1, h2, h3]
      simp_rw [hStepV]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

  have hTriLinkArrows : ∀ {t : CombTri nV}, t ∈ tris →
      (t.2.1, t.2.2) ∈ combLinkArrows tris t.1 ∧
      (t.2.2, t.1) ∈ combLinkArrows tris t.2.1 ∧
      (t.1, t.2.1) ∈ combLinkArrows tris t.2.2 := by
    intro t ht
    obtain ⟨hab, hbc, hca⟩ := htris_dist t ht
    refine ⟨?_, ?_, ?_⟩
    · unfold combLinkArrows
      exact List.mem_filterMap.mpr ⟨t, ht, by simp⟩
    · unfold combLinkArrows
      exact List.mem_filterMap.mpr ⟨t, ht, by simp [hab.symm]⟩
    · unfold combLinkArrows
      exact List.mem_filterMap.mpr ⟨t, ht, by simp [hca, hbc.symm]⟩

  have hShiftSum : ∀ {k : ℕ} (hk : 0 < k) (G : ℕ → ℚ),
      (∑ i : Fin k, G ((i.val + 1) % k)) = ∑ i : Fin k, G i.val := by
    intro k hk G
    let σ : Fin k ≃ Fin k := {
      toFun := fun i =>
        if h : i.val + 1 < k then ⟨i.val + 1, h⟩ else ⟨0, hk⟩
      invFun := fun j =>
        if j.val = 0 then ⟨k - 1, by omega⟩ else ⟨j.val - 1, by omega⟩
      left_inv := fun i => by
        have hi := i.isLt
        ext
        dsimp only
        by_cases h : i.val + 1 < k
        · simp only [dif_pos h]
          rw [if_neg (by omega)]
          dsimp only
          omega
        · simp only [dif_neg h, ↓reduceIte]
          omega
      right_inv := fun j => by
        have hj := j.isLt
        ext
        dsimp only
        by_cases h0 : j.val = 0
        · simp only [if_pos h0]
          rw [dif_neg (by omega)]
          dsimp only
          omega
        · simp only [if_neg h0]
          rw [dif_pos (by omega)]
          dsimp only
          omega
    }
    have hσ_val : ∀ i : Fin k, (σ i).val = (i.val + 1) % k := by
      intro i
      have hi := i.isLt
      change (if h : i.val + 1 < k then (⟨i.val + 1, h⟩ : Fin k) else ⟨0, hk⟩).val =
        (i.val + 1) % k
      split_ifs with h
      · exact (Nat.mod_eq_of_lt h).symm
      · have heq : i.val + 1 = k := by omega
        rw [heq, Nat.mod_self]
    simp_rw [← hσ_val]
    exact σ.sum_comp (fun j : Fin k => G j.val)

  have hCupAddL : ∀ α₁ α₂ β : ↥E_hat → ℚ,
      combCupPairing (α₁ + α₂) β = combCupPairing α₁ β + combCupPairing α₂ β := by
    intro α₁ α₂ β
    dsimp only [combCupPairing, combCupTriTerm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hEvalAdd, hEvalAdd, hEvalAdd]
    ring

  have hCupSmulL : ∀ (c : ℚ) (α β : ↥E_hat → ℚ),
      combCupPairing (c • α) β = c * combCupPairing α β := by
    intro c α β
    dsimp only [combCupPairing, combCupTriTerm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hEvalSmul, hEvalSmul, hEvalSmul]
    ring

  have hCupAddR : ∀ α β₁ β₂ : ↥E_hat → ℚ,
      combCupPairing α (β₁ + β₂) = combCupPairing α β₁ + combCupPairing α β₂ := by
    intro α β₁ β₂
    dsimp only [combCupPairing, combCupTriTerm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hEvalAdd, hEvalAdd, hEvalAdd]
    ring

  have hCupSmulR : ∀ (c : ℚ) (α β : ↥E_hat → ℚ),
      combCupPairing α (c • β) = c * combCupPairing α β := by
    intro c α β
    dsimp only [combCupPairing, combCupTriTerm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hEvalSmul, hEvalSmul, hEvalSmul]
    ring

  have hCupSkew : ∀ α β : ↥E_hat → ℚ,
      combCupPairing α β = -combCupPairing β α := by
    intro α β
    dsimp only [combCupPairing, combCupTriTerm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

  have hCupCobL : ∀ (f : Fin nV → ℚ) (β : ↥E_hat → ℚ),
      β ∈ LinearMap.ker (combD1 nV tris) →
      combCupPairing (combD0 nV tris f) β = 0 := by
    intro f β hβ
    have hβ_zero : ∀ i : Fin tris.length,
        combEvalSkew β (tris[i.val]'i.isLt).1 (tris[i.val]'i.isLt).2.1 +
        combEvalSkew β (tris[i.val]'i.isLt).2.1 (tris[i.val]'i.isLt).2.2 +
        combEvalSkew β (tris[i.val]'i.isLt).2.2 (tris[i.val]'i.isLt).1 = 0 := by
      intro i
      exact congr_fun (LinearMap.mem_ker.mp hβ) i
    let g : Fin nV × Fin nV → ℚ := fun p => (f p.1 + f p.2) * combEvalSkew β p.1 p.2
    have hTermEq : ∀ i : Fin tris.length,
        combCupTriTerm (combD0 nV tris f) β (tris[i.val]'i.isLt) =
          3 * (g ((tris[i.val]'i.isLt).1, (tris[i.val]'i.isLt).2.1) +
               g ((tris[i.val]'i.isLt).2.1, (tris[i.val]'i.isLt).2.2) +
               g ((tris[i.val]'i.isLt).2.2, (tris[i.val]'i.isLt).1)) := by
      intro i
      let t := tris[i.val]'i.isLt
      have ht : t ∈ tris := List.getElem_mem i.isLt
      obtain ⟨hd1, hd2, hd3⟩ := hTriDirEdges ht
      have hA1 : combEvalSkew (combD0 nV tris f) t.1 t.2.1 = f t.2.1 - f t.1 := hEvalD0 f hd1
      have hA2 : combEvalSkew (combD0 nV tris f) t.2.1 t.2.2 = f t.2.2 - f t.2.1 := hEvalD0 f hd2
      have hA3 : combEvalSkew (combD0 nV tris f) t.2.2 t.1 = f t.1 - f t.2.2 := hEvalD0 f hd3
      have hBz : combEvalSkew β t.1 t.2.1 + combEvalSkew β t.2.1 t.2.2 + combEvalSkew β t.2.2 t.1 = 0 :=
        hβ_zero i
      dsimp only [combCupTriTerm, g, t] at *
      rw [hA1, hA2, hA3]
      calc (f t.2.1 - f t.1) * (combEvalSkew β t.2.1 t.2.2 - combEvalSkew β t.2.2 t.1) +
             (f t.2.2 - f t.2.1) * (combEvalSkew β t.2.2 t.1 - combEvalSkew β t.1 t.2.1) +
             (f t.1 - f t.2.2) * (combEvalSkew β t.1 t.2.1 - combEvalSkew β t.2.1 t.2.2)
          = 3 * ((f t.1 + f t.2.1) * combEvalSkew β t.1 t.2.1 +
                 (f t.2.1 + f t.2.2) * combEvalSkew β t.2.1 t.2.2 +
                 (f t.2.2 + f t.1) * combEvalSkew β t.2.2 t.1) -
            2 * (f t.1 + f t.2.1 + f t.2.2) *
              (combEvalSkew β t.1 t.2.1 + combEvalSkew β t.2.1 t.2.2 + combEvalSkew β t.2.2 t.1) := by
              ring
        _ = 3 * ((f t.1 + f t.2.1) * combEvalSkew β t.1 t.2.1 +
                 (f t.2.1 + f t.2.2) * combEvalSkew β t.2.1 t.2.2 +
                 (f t.2.2 + f t.1) * combEvalSkew β t.2.2 t.1) := by
              rw [hBz]; ring
    dsimp only [combCupPairing]
    simp_rw [hTermEq, ← Finset.mul_sum]
    rw [hSumDirEdges tris g, ← List.sum_toFinset g hDir_nodup]
    let D := (combDirEdges tris).toFinset
    have hSumZero : (∑ p ∈ D, g p) = 0 := by
      have hNeg : (∑ p ∈ D, g p) = ∑ p ∈ D, (-g p) := by
        refine Finset.sum_equiv (Equiv.prodComm (Fin nV) (Fin nV)) ?_ ?_
        · intro p
          simp only [D, List.mem_toFinset, Equiv.prodComm_apply]
          exact ⟨fun hp => hDir_symm p hp, fun hp => hDir_symm (p.2, p.1) hp⟩
        · intro p _
          dsimp only [g, Equiv.prodComm_apply, Prod.swap]
          rw [hEvalSkew β p.1 p.2]
          ring
      rw [Finset.sum_neg_distrib] at hNeg
      linarith
    rw [hSumZero, mul_zero]

  have hDirMemFan : ∀ {v w : Fin nV}, (v, w) ∈ combDirEdges tris → w ∈ fans v := by
    intro v w hvw
    rcases List.mem_flatMap.mp hvw with ⟨t, ht, hmem3⟩
    obtain ⟨hab, hbc, hca⟩ := htris_dist t ht
    have hLink : ∃ y : Fin nV, (w, y) ∈ combLinkArrows tris v := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem3
      rcases hmem3 with h1 | h2 | h3
      · cases h1
        exact ⟨t.2.2, List.mem_filterMap.mpr ⟨t, ht, by simp⟩⟩
      · cases h2
        exact ⟨t.1, List.mem_filterMap.mpr ⟨t, ht, by simp [hab.symm]⟩⟩
      · cases h3
        exact ⟨t.2.1, List.mem_filterMap.mpr ⟨t, ht, by simp [hca, hbc.symm]⟩⟩
    obtain ⟨y, hwy⟩ := hLink
    have hwy_cyc : (w, y) ∈ combCycleArrows (fans v) := ((hFans v).2.2.2.mem_iff).mp hwy
    rcases List.mem_map.mp hwy_cyc with ⟨i, _, hEq⟩
    have hw_eq : (fans v)[i.val]'i.isLt = w := congr_arg Prod.fst hEq
    rw [← hw_eq]
    exact List.getElem_mem i.isLt

  have hEvalZeroOutsideFan : ∀ (z : ↥E_hat → ℚ) (v w : Fin nV),
      w ∉ fans v → combEvalSkew z v w = 0 := by
    intro z v w hw_not
    unfold combEvalSkew
    have hvw_not : (v, w) ∉ combUndirEdges nV tris := by
      intro h
      exact hw_not (hDirMemFan (List.mem_toFinset.mp (Finset.mem_filter.mp h).1))
    have hwv_not : (w, v) ∉ combUndirEdges nV tris := by
      intro h
      have hwv_dir : (w, v) ∈ combDirEdges tris := List.mem_toFinset.mp (Finset.mem_filter.mp h).1
      exact hw_not (hDirMemFan (hDir_symm (w, v) hwv_dir))
    simp only [hvw_not, hwv_not, ↓reduceDIte]

  have hFullFanSumZero : ∀ (z : ↥E_hat → ℚ),
      z ∈ LinearMap.ker (combPartial1 nV tris) →
      ∀ v : Fin nV,
        (∑ i : Fin (fans v).length, combEvalSkew z v ((fans v)[i.val]'i.isLt)) = 0 := by
    intro z hz v
    have hzv : combPartial1 nV tris z v = 0 := congr_fun (LinearMap.mem_ker.mp hz) v
    have hEvalAsSum : ∀ w : Fin nV,
        combEvalSkew z v w =
          (∑ e : ↥E_hat, if e.val = (v, w) then z e else 0) -
          (∑ e : ↥E_hat, if e.val = (w, v) then z e else 0) := by
      intro w
      unfold combEvalSkew
      by_cases hvw : (v, w) ∈ combUndirEdges nV tris
      · have hlt : v < w := (Finset.mem_filter.mp hvw).2
        have hwv : (w, v) ∉ combUndirEdges nV tris := by
          intro h
          exact lt_asymm hlt (Finset.mem_filter.mp h).2
        have hSum1 : (∑ e : ↥E_hat, if e.val = (v, w) then z e else 0) = z ⟨(v, w), hvw⟩ := by
          have hIff : ∀ e : ↥E_hat, (e.val = (v, w)) ↔ (e = ⟨(v, w), hvw⟩) :=
            fun e => ⟨fun h => Subtype.ext h, fun h => congr_arg Subtype.val h⟩
          simp_rw [hIff]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hSum2 : (∑ e : ↥E_hat, if e.val = (w, v) then z e else 0) = 0 := by
          refine Finset.sum_eq_zero fun e _ => ?_
          rw [if_neg]
          intro hEq
          exact hwv (hEq ▸ e.property)
        simp only [hvw, ↓reduceDIte, hSum1, hSum2, sub_zero]
      · by_cases hwv : (w, v) ∈ combUndirEdges nV tris
        · have hSum1 : (∑ e : ↥E_hat, if e.val = (v, w) then z e else 0) = 0 := by
            refine Finset.sum_eq_zero fun e _ => ?_
            rw [if_neg]
            intro hEq
            exact hvw (hEq ▸ e.property)
          have hSum2 : (∑ e : ↥E_hat, if e.val = (w, v) then z e else 0) = z ⟨(w, v), hwv⟩ := by
            have hIff : ∀ e : ↥E_hat, (e.val = (w, v)) ↔ (e = ⟨(w, v), hwv⟩) :=
              fun e => ⟨fun h => Subtype.ext h, fun h => congr_arg Subtype.val h⟩
            simp_rw [hIff]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          simp only [hvw, hwv, ↓reduceDIte, hSum1, hSum2, zero_sub]
        · have hSum1 : (∑ e : ↥E_hat, if e.val = (v, w) then z e else 0) = 0 := by
            refine Finset.sum_eq_zero fun e _ => ?_
            rw [if_neg]
            intro hEq
            exact hvw (hEq ▸ e.property)
          have hSum2 : (∑ e : ↥E_hat, if e.val = (w, v) then z e else 0) = 0 := by
            refine Finset.sum_eq_zero fun e _ => ?_
            rw [if_neg]
            intro hEq
            exact hwv (hEq ▸ e.property)
          simp only [hvw, hwv, ↓reduceDIte, hSum1, hSum2, sub_self]
    have hUnivZero : (∑ w : Fin nV, combEvalSkew z v w) = 0 := by
      simp_rw [hEvalAsSum]
      rw [Finset.sum_sub_distrib]
      have hInner1 : ∀ e : ↥E_hat,
          (∑ w : Fin nV, if e.val = (v, w) then z e else 0) =
            if e.val.1 = v then z e else 0 := by
        intro e
        by_cases he1 : e.val.1 = v
        · have hIff : ∀ w : Fin nV, (e.val = (v, w)) ↔ (e.val.2 = w) := by
            intro w
            rw [Prod.ext_iff]
            exact ⟨fun h => h.2, fun h => ⟨he1, h⟩⟩
          simp_rw [hIff]
          simp only [he1, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ]
        · simp only [he1, ↓reduceIte]
          refine Finset.sum_eq_zero fun w _ => ?_
          rw [if_neg]
          intro hEq
          exact he1 (congr_arg Prod.fst hEq)
      have hInner2 : ∀ e : ↥E_hat,
          (∑ w : Fin nV, if e.val = (w, v) then z e else 0) =
            if e.val.2 = v then z e else 0 := by
        intro e
        by_cases he2 : e.val.2 = v
        · have hIff : ∀ w : Fin nV, (e.val = (w, v)) ↔ (e.val.1 = w) := by
            intro w
            rw [Prod.ext_iff]
            exact ⟨fun h => h.1, fun h => ⟨h, he2⟩⟩
          simp_rw [hIff]
          simp only [he2, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ]
        · simp only [he2, ↓reduceIte]
          refine Finset.sum_eq_zero fun w _ => ?_
          rw [if_neg]
          intro hEq
          exact he2 (congr_arg Prod.snd hEq)
      have hSwap1 : (∑ w : Fin nV, ∑ e : ↥E_hat, if e.val = (v, w) then z e else 0) =
          ∑ e : ↥E_hat, if e.val.1 = v then z e else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ => hInner1 e
      have hSwap2 : (∑ w : Fin nV, ∑ e : ↥E_hat, if e.val = (w, v) then z e else 0) =
          ∑ e : ↥E_hat, if e.val.2 = v then z e else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ => hInner2 e
      rw [hSwap1, hSwap2]
      change (∑ e : ↥E_hat, if e.val.1 = v then z e else 0) -
             (∑ e : ↥E_hat, if e.val.2 = v then z e else 0) = 0
      change (∑ e : ↥E_hat, if e.val.2 = v then z e else 0) -
             (∑ e : ↥E_hat, if e.val.1 = v then z e else 0) = 0 at hzv
      linarith
    let us := fans v
    obtain ⟨hus_nodup, _, _, _⟩ := hFans v
    have hListMapEq : ((List.finRange us.length).map (fun i => combEvalSkew z v (us[i.val]'i.isLt))) =
        us.map (combEvalSkew z v) := by
      refine List.ext_getElem (by simp) fun n h1 h2 => ?_
      simp
    rw [Fin.sum_univ_def, hListMapEq, ← List.sum_toFinset (combEvalSkew z v) hus_nodup]
    rw [Finset.sum_subset (Finset.subset_univ us.toFinset)]
    · exact hUnivZero
    · intro w _ hw_not
      refine hEvalZeroOutsideFan z v w fun hw_mem => ?_
      exact hw_not (List.mem_toFinset.mpr hw_mem)

  have hFanStep : ∀ (z : ↥E_hat → ℚ),
      z ∈ LinearMap.ker (combPartial1 nV tris) →
      ∀ (v x y : Fin nV), (x, y) ∈ combLinkArrows tris v →
        combFanPotential z v y - combFanPotential z v x =
          combEvalSkew z v x + combEvalSkew z v y := by
    intro z hz v x y hxy_link
    let us := fans v
    obtain ⟨hus_nodup, _, hus_len, hPerm⟩ := hFans v
    have hk_pos : 0 < us.length := Nat.lt_of_lt_of_le (by decide : 0 < 3) hus_len
    have hxy_cyc : (x, y) ∈ combCycleArrows us := (hPerm.mem_iff).mp hxy_link
    rcases List.mem_map.mp hxy_cyc with ⟨r, _, hEq⟩
    have hx_eq : us[r.val]'r.isLt = x := congr_arg Prod.fst hEq
    have hy_lt : (r.val + 1) % us.length < us.length := Nat.mod_lt _ hk_pos
    have hy_eq : us[(r.val + 1) % us.length]'hy_lt = y := congr_arg Prod.snd hEq
    have hx_mem : x ∈ us := hx_eq ▸ List.getElem_mem r.isLt
    have hy_mem : y ∈ us := hy_eq ▸ List.getElem_mem hy_lt
    have hx_idx : List.idxOf x us = r.val := by
      rw [← hx_eq]
      exact List.Nodup.idxOf_getElem hus_nodup r.val r.isLt
    have hy_idx : List.idxOf y us = (r.val + 1) % us.length := by
      rw [← hy_eq]
      exact List.Nodup.idxOf_getElem hus_nodup ((r.val + 1) % us.length) hy_lt
    have hGetD : ∀ (m : ℕ) (hm : m < us.length), us.getD m v = us[m]'hm := by
      intro m hm
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
      rfl
    let step : ℕ → ℚ := fun s =>
      combEvalSkew z v (us.getD s v) + combEvalSkew z v (us.getD ((s + 1) % us.length) v)
    have hStepR : step r.val = combEvalSkew z v x + combEvalSkew z v y := by
      dsimp only [step]
      rw [hGetD r.val r.isLt, hGetD ((r.val + 1) % us.length) hy_lt, hx_eq, hy_eq]
    have hPotX : combFanPotential z v x = ∑ s ∈ Finset.range r.val, step s := by
      dsimp only [combFanPotential, step]
      change (if x ∈ us then ∑ s ∈ Finset.range (List.idxOf x us), step s else 0) = _
      rw [if_pos hx_mem, hx_idx]
    have hPotY : combFanPotential z v y = ∑ s ∈ Finset.range ((r.val + 1) % us.length), step s := by
      dsimp only [combFanPotential, step]
      change (if y ∈ us then ∑ s ∈ Finset.range (List.idxOf y us), step s else 0) = _
      rw [if_pos hy_mem, hy_idx]
    rw [hPotY, hPotX, ← hStepR]
    by_cases hlt : r.val + 1 < us.length
    · rw [Nat.mod_eq_of_lt hlt, Finset.sum_range_succ]
      ring
    · have hr_end : r.val + 1 = us.length := by omega
      rw [hr_end, Nat.mod_self, Finset.sum_range_zero]
      have hFullStepZero : (∑ s ∈ Finset.range us.length, step s) = 0 := by
        rw [← Fin.sum_univ_eq_sum_range step]
        have hTermFin : ∀ i : Fin us.length,
            step i.val =
              combEvalSkew z v (us[i.val]'i.isLt) +
              combEvalSkew z v (us[(i.val + 1) % us.length]'(Nat.mod_lt _ hk_pos)) := by
          intro i
          dsimp only [step]
          rw [hGetD i.val i.isLt, hGetD ((i.val + 1) % us.length) (Nat.mod_lt _ hk_pos)]
        simp_rw [hTermFin]
        rw [Finset.sum_add_distrib]
        have h1 : (∑ i : Fin us.length, combEvalSkew z v (us[i.val]'i.isLt)) = 0 :=
          hFullFanSumZero z hz v
        let G : ℕ → ℚ := fun m => combEvalSkew z v (us.getD m v)
        have hG : ∀ (m : ℕ) (hm : m < us.length), G m = combEvalSkew z v (us[m]'hm) := by
          intro m hm
          dsimp only [G]
          rw [hGetD m hm]
        have h2 : (∑ i : Fin us.length,
            combEvalSkew z v (us[(i.val + 1) % us.length]'(Nat.mod_lt _ hk_pos))) = 0 := by
          calc (∑ i : Fin us.length,
                  combEvalSkew z v (us[(i.val + 1) % us.length]'(Nat.mod_lt _ hk_pos)))
              = ∑ i : Fin us.length, G ((i.val + 1) % us.length) := by
                  refine Finset.sum_congr rfl fun i _ => (hG _ (Nat.mod_lt _ hk_pos)).symm
            _ = ∑ i : Fin us.length, G i.val := hShiftSum hk_pos G
            _ = ∑ i : Fin us.length, combEvalSkew z v (us[i.val]'i.isLt) := by
                  refine Finset.sum_congr rfl fun i _ => hG i.val i.isLt
            _ = 0 := h1
        rw [h1, h2, add_zero]
      rw [← hr_end, Finset.sum_range_succ] at hFullStepZero
      linarith

  have hDualMemKer : ∀ (z : ↥E_hat → ℚ),
      z ∈ LinearMap.ker (combPartial1 nV tris) →
      combDualCocycle z ∈ LinearMap.ker (combD1 nV tris) := by
    intro z hz
    rw [LinearMap.mem_ker]
    ext i
    simp only [Pi.zero_apply]
    let t := tris[i.val]'i.isLt
    have ht : t ∈ tris := List.getElem_mem i.isLt
    obtain ⟨hd1, hd2, hd3⟩ := hTriDirEdges ht
    obtain ⟨hl1, hl2, hl3⟩ := hTriLinkArrows ht
    change combEvalSkew (combDualCocycle z) t.1 t.2.1 +
           combEvalSkew (combDualCocycle z) t.2.1 t.2.2 +
           combEvalSkew (combDualCocycle z) t.2.2 t.1 = 0
    have hB1 : combEvalSkew (combDualCocycle z) t.1 t.2.1 =
        combFanPotential z t.1 t.2.1 - combFanPotential z t.2.1 t.1 :=
      hEvalDiff (combFanPotential z) hd1
    have hB2 : combEvalSkew (combDualCocycle z) t.2.1 t.2.2 =
        combFanPotential z t.2.1 t.2.2 - combFanPotential z t.2.2 t.2.1 :=
      hEvalDiff (combFanPotential z) hd2
    have hB3 : combEvalSkew (combDualCocycle z) t.2.2 t.1 =
        combFanPotential z t.2.2 t.1 - combFanPotential z t.1 t.2.2 :=
      hEvalDiff (combFanPotential z) hd3
    have hS1 := hFanStep z hz t.1 t.2.1 t.2.2 hl1
    have hS2 := hFanStep z hz t.2.1 t.2.2 t.1 hl2
    have hS3 := hFanStep z hz t.2.2 t.1 t.2.1 hl3
    have hZba := hEvalSkew z t.1 t.2.1
    have hZcb := hEvalSkew z t.2.1 t.2.2
    have hZac := hEvalSkew z t.2.2 t.1
    rw [hB1, hB2, hB3]
    linarith

  have hPoincarePairing : ∀ (α z : ↥E_hat → ℚ),
      α ∈ LinearMap.ker (combD1 nV tris) →
      z ∈ LinearMap.ker (combPartial1 nV tris) →
      combCupPairing α (combDualCocycle z) = 12 * ∑ e : ↥E_hat, α e * z e := by
    intro α z hα hz
    let Φ := combFanPotential z
    let β := combDualCocycle z
    let H : Fin nV → Fin nV → ℚ := fun v w => combEvalSkew α v w * Φ v w
    let F : Fin nV → Fin nV × Fin nV → ℚ := fun v p => H v p.2 - H v p.1
    let g : Fin nV × Fin nV → ℚ := fun p => combEvalSkew α p.1 p.2 * combEvalSkew z p.1 p.2

    have hTriDecomp : ∀ i : Fin tris.length,
        combCupTriTerm α β (tris[i.val]'i.isLt) =
          -3 * (F (tris[i.val]'i.isLt).1 ((tris[i.val]'i.isLt).2.1, (tris[i.val]'i.isLt).2.2) +
                F (tris[i.val]'i.isLt).2.1 ((tris[i.val]'i.isLt).2.2, (tris[i.val]'i.isLt).1) +
                F (tris[i.val]'i.isLt).2.2 ((tris[i.val]'i.isLt).1, (tris[i.val]'i.isLt).2.1)) +
          6 * (g ((tris[i.val]'i.isLt).1, (tris[i.val]'i.isLt).2.1) +
               g ((tris[i.val]'i.isLt).2.1, (tris[i.val]'i.isLt).2.2) +
               g ((tris[i.val]'i.isLt).2.2, (tris[i.val]'i.isLt).1)) := by
      intro i
      let t := tris[i.val]'i.isLt
      have ht : t ∈ tris := List.getElem_mem i.isLt
      obtain ⟨hd1, hd2, hd3⟩ := hTriDirEdges ht
      obtain ⟨hl1, hl2, hl3⟩ := hTriLinkArrows ht
      have hα_sum : combEvalSkew α t.1 t.2.1 + combEvalSkew α t.2.1 t.2.2 + combEvalSkew α t.2.2 t.1 = 0 :=
        congr_fun (LinearMap.mem_ker.mp hα) i
      have hα_ca : combEvalSkew α t.2.2 t.1 = -combEvalSkew α t.1 t.2.1 - combEvalSkew α t.2.1 t.2.2 := by
        linarith
      have hα_ba : combEvalSkew α t.2.1 t.1 = -combEvalSkew α t.1 t.2.1 := hEvalSkew α t.1 t.2.1
      have hα_cb : combEvalSkew α t.2.2 t.2.1 = -combEvalSkew α t.2.1 t.2.2 := hEvalSkew α t.2.1 t.2.2
      have hα_ac : combEvalSkew α t.1 t.2.2 = -combEvalSkew α t.2.2 t.1 := hEvalSkew α t.2.2 t.1
      have hz_ba : combEvalSkew z t.2.1 t.1 = -combEvalSkew z t.1 t.2.1 := hEvalSkew z t.1 t.2.1
      have hz_cb : combEvalSkew z t.2.2 t.2.1 = -combEvalSkew z t.2.1 t.2.2 := hEvalSkew z t.2.1 t.2.2
      have hz_ac : combEvalSkew z t.1 t.2.2 = -combEvalSkew z t.2.2 t.1 := hEvalSkew z t.2.2 t.1
      have hB1 : combEvalSkew β t.1 t.2.1 = Φ t.1 t.2.1 - Φ t.2.1 t.1 := hEvalDiff Φ hd1
      have hB2 : combEvalSkew β t.2.1 t.2.2 = Φ t.2.1 t.2.2 - Φ t.2.2 t.2.1 := hEvalDiff Φ hd2
      have hB3 : combEvalSkew β t.2.2 t.1 = Φ t.2.2 t.1 - Φ t.1 t.2.2 := hEvalDiff Φ hd3
      have hP_ac : Φ t.1 t.2.2 = Φ t.1 t.2.1 + combEvalSkew z t.1 t.2.1 + combEvalSkew z t.1 t.2.2 := by
        linarith [hFanStep z hz t.1 t.2.1 t.2.2 hl1]
      have hP_ba : Φ t.2.1 t.1 = Φ t.2.1 t.2.2 + combEvalSkew z t.2.1 t.2.2 + combEvalSkew z t.2.1 t.1 := by
        linarith [hFanStep z hz t.2.1 t.2.2 t.1 hl2]
      have hP_cb : Φ t.2.2 t.2.1 = Φ t.2.2 t.1 + combEvalSkew z t.2.2 t.1 + combEvalSkew z t.2.2 t.2.1 := by
        linarith [hFanStep z hz t.2.2 t.1 t.2.1 hl3]
      change combCupTriTerm α β t =
        -3 * (F t.1 (t.2.1, t.2.2) + F t.2.1 (t.2.2, t.1) + F t.2.2 (t.1, t.2.1)) +
        6 * (g (t.1, t.2.1) + g (t.2.1, t.2.2) + g (t.2.2, t.1))
      dsimp only [combCupTriTerm, F, H, g]
      rw [hB1, hB2, hB3, hP_ac, hP_ba, hP_cb, hα_ba, hα_cb, hα_ac, hα_ca, hz_ba, hz_cb, hz_ac]
      ring

    have hCornerSumZero :
        (∑ i : Fin tris.length,
          (F (tris[i.val]'i.isLt).1 ((tris[i.val]'i.isLt).2.1, (tris[i.val]'i.isLt).2.2) +
           F (tris[i.val]'i.isLt).2.1 ((tris[i.val]'i.isLt).2.2, (tris[i.val]'i.isLt).1) +
           F (tris[i.val]'i.isLt).2.2 ((tris[i.val]'i.isLt).1, (tris[i.val]'i.isLt).2.1))) = 0 := by
      rw [hSumLinkArrows tris htris_dist F]
      refine Finset.sum_eq_zero fun v _ => ?_
      let us := fans v
      obtain ⟨_, _, hus_len, hPerm⟩ := hFans v
      have hk_pos : 0 < us.length := Nat.lt_of_lt_of_le (by decide : 0 < 3) hus_len
      rw [(hPerm.map (F v)).sum_eq]
      dsimp only [combCycleArrows]
      rw [List.map_map, ← Fin.sum_univ_def]
      dsimp only [Function.comp, F]
      rw [Finset.sum_sub_distrib]
      let G : ℕ → ℚ := fun m => H v (us.getD m v)
      have hG : ∀ (m : ℕ) (hm : m < us.length), G m = H v (us[m]'hm) := by
        intro m hm
        dsimp only [G]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
        rfl
      have hEqShift :
          (∑ i : Fin us.length, H v (us[(i.val + 1) % us.length]'(Nat.mod_lt _ hk_pos))) =
          ∑ i : Fin us.length, H v (us[i.val]'i.isLt) := by
        calc (∑ i : Fin us.length, H v (us[(i.val + 1) % us.length]'(Nat.mod_lt _ hk_pos)))
            = ∑ i : Fin us.length, G ((i.val + 1) % us.length) := by
                refine Finset.sum_congr rfl fun i _ => (hG _ (Nat.mod_lt _ hk_pos)).symm
          _ = ∑ i : Fin us.length, G i.val := hShiftSum hk_pos G
          _ = ∑ i : Fin us.length, H v (us[i.val]'i.isLt) := by
                refine Finset.sum_congr rfl fun i _ => hG i.val i.isLt
      rw [hEqShift, sub_self]

    have hEdgeDoubleSum :
        (∑ i : Fin tris.length,
          (g ((tris[i.val]'i.isLt).1, (tris[i.val]'i.isLt).2.1) +
           g ((tris[i.val]'i.isLt).2.1, (tris[i.val]'i.isLt).2.2) +
           g ((tris[i.val]'i.isLt).2.2, (tris[i.val]'i.isLt).1))) =
        2 * ∑ e : ↥E_hat, α e * z e := by
      rw [hSumDirEdges tris g, ← List.sum_toFinset g hDir_nodup]
      let D := (combDirEdges tris).toFinset
      rw [← Finset.sum_filter_add_sum_filter_not D (fun p : Fin nV × Fin nV => p.1 < p.2) g]
      have hFilterPos : D.filter (fun p : Fin nV × Fin nV => p.1 < p.2) = E_hat := rfl
      have hPosSum : (∑ p ∈ E_hat, g p) = ∑ e : ↥E_hat, α e * z e := by
        rw [← Finset.sum_coe_sort E_hat g]
        refine Finset.sum_congr rfl fun e _ => ?_
        have he_mem : (e.val.1, e.val.2) ∈ combUndirEdges nV tris := by
          simpa only [Prod.mk.eta] using e.property
        have h1 : combEvalSkew α e.val.1 e.val.2 = α e := by
          unfold combEvalSkew
          rw [dif_pos he_mem]
        have h2 : combEvalSkew z e.val.1 e.val.2 = z e := by
          unfold combEvalSkew
          rw [dif_pos he_mem]
        dsimp only [g]
        rw [h1, h2]
      have hNegSum : (∑ p ∈ D.filter (fun p : Fin nV × Fin nV => ¬ p.1 < p.2), g p) =
          ∑ p ∈ E_hat, g p := by
        refine Finset.sum_equiv (Equiv.prodComm (Fin nV) (Fin nV)) ?_ ?_
        · intro p
          simp only [D, E_hat, combUndirEdges, Finset.mem_filter, List.mem_toFinset,
            Equiv.prodComm_apply]
          constructor
          · rintro ⟨hp_dir, hnot_lt⟩
            have hne : p.1 ≠ p.2 := hDirNe hp_dir
            exact ⟨hDir_symm p hp_dir, lt_of_le_of_ne (not_lt.mp hnot_lt) hne.symm⟩
          · rintro ⟨hswap_dir, hlt⟩
            exact ⟨hDir_symm (p.2, p.1) hswap_dir, not_lt_of_gt hlt⟩
        · intro p _
          dsimp only [g, Equiv.prodComm_apply, Prod.swap]
          rw [hEvalSkew α p.1 p.2, hEvalSkew z p.1 p.2]
          ring
      rw [hFilterPos, hNegSum, hPosSum]
      ring

    change (∑ i : Fin tris.length, combCupTriTerm α β (tris[i.val]'i.isLt)) = _
    simp_rw [hTriDecomp]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hCornerSumZero, hEdgeDoubleSum]
    ring

  let B₁ : Submodule ℚ (↥E_hat → ℚ) := LinearMap.range (combD0 nV tris)
  let Z₁ : Submodule ℚ (↥E_hat → ℚ) := LinearMap.ker (combD1 nV tris)
  let B₀ : Submodule ℚ ↥Z₁ := B₁.comap Z₁.subtype
  let Q := ↥Z₁ ⧸ B₀

  have hRankB₀ : Module.finrank ℚ ↥B₀ = Module.finrank ℚ ↥B₁ :=
    (Submodule.comapSubtypeEquivOfLe hRangeLe).finrank_eq
  have hRankQuot : Module.finrank ℚ Q + Module.finrank ℚ ↥B₀ = Module.finrank ℚ ↥Z₁ :=
    Submodule.finrank_quotient_add_finrank B₀

  let Ω_Z : ↥Z₁ →ₗ[ℚ] ↥Z₁ →ₗ[ℚ] ℚ := {
    toFun := fun x => {
      toFun := fun y => combCupPairing x.1 y.1
      map_add' := fun y₁ y₂ => hCupAddR x.1 y₁.1 y₂.1
      map_smul' := fun c y => by
        simp only [SetLike.val_smul, RingHom.id_apply, smul_eq_mul]
        exact hCupSmulR c x.1 y.1
    }
    map_add' := fun x₁ x₂ => by
      ext y
      exact hCupAddL x₁.1 x₂.1 y.1
    map_smul' := fun c x => by
      ext y
      simp only [SetLike.val_smul, RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul]
      exact hCupSmulL c x.1 y.1
  }

  have hRightKer : ∀ x : ↥Z₁, B₀ ≤ LinearMap.ker (Ω_Z x) := by
    intro x b hb
    rw [LinearMap.mem_ker]
    rcases (Submodule.mem_comap.mp hb : b.1 ∈ B₁) with ⟨f, hf⟩
    have hf' : combD0 nV tris f = b.1 := hf
    change combCupPairing x.1 b.1 = 0
    rw [← hf', hCupSkew, hCupCobL f x.1 x.2, neg_zero]

  let R_map : ↥Z₁ →ₗ[ℚ] (Q →ₗ[ℚ] ℚ) := {
    toFun := fun x => B₀.liftQ (Ω_Z x) (hRightKer x)
    map_add' := fun x₁ x₂ => by
      refine LinearMap.ext fun q => Submodule.Quotient.induction_on B₀ q fun y => ?_
      simp only [LinearMap.add_apply, Submodule.liftQ_apply, map_add]
    map_smul' := fun c x => by
      refine LinearMap.ext fun q => Submodule.Quotient.induction_on B₀ q fun y => ?_
      simp only [RingHom.id_apply, LinearMap.smul_apply, Submodule.liftQ_apply, map_smul]
  }

  have hLeftKer : B₀ ≤ LinearMap.ker R_map := by
    intro b hb
    rw [LinearMap.mem_ker]
    refine LinearMap.ext fun q => Submodule.Quotient.induction_on B₀ q fun y => ?_
    rcases (Submodule.mem_comap.mp hb : b.1 ∈ B₁) with ⟨f, hf⟩
    have hf' : combD0 nV tris f = b.1 := hf
    change combCupPairing b.1 y.1 = 0
    rw [← hf']
    exact hCupCobL f y.1 y.2

  let Ω_Q : LinearMap.BilinForm ℚ Q := B₀.liftQ R_map hLeftKer

  have hΩQ_mk : ∀ x y : ↥Z₁,
      Ω_Q (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = combCupPairing x.1 y.1 :=
    fun x y => rfl

  have hNondegQ : LinearMap.BilinForm.Nondegenerate Ω_Q := by
    rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot, Submodule.eq_bot_iff]
    intro q
    refine Submodule.Quotient.induction_on B₀ q fun x hq => ?_
    rw [Submodule.Quotient.mk_eq_zero]
    change x.1 ∈ B₁
    refine (hOrth x.1).mpr fun z hz => ?_
    have hDualZ : combDualCocycle z ∈ Z₁ := hDualMemKer z hz
    have hPairZero : combCupPairing x.1 (combDualCocycle z) = 0 := by
      have h0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hq)
        (Submodule.Quotient.mk ⟨combDualCocycle z, hDualZ⟩)
      simpa only [LinearMap.zero_apply, hΩQ_mk] using h0
    have h12 : 12 * ∑ e : ↥E_hat, x.1 e * z e = 0 := by
      rw [← hPoincarePairing x.1 z x.2 hz]
      exact hPairZero
    linarith

  let d : ℕ := Module.finrank ℚ Q
  let bQ : Module.Basis (Fin d) ℚ Q := Module.finBasis ℚ Q
  let M : Matrix (Fin d) (Fin d) ℚ := LinearMap.BilinForm.toMatrix bQ Ω_Q

  have hDetNe : M.det ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bQ).mp hNondegQ

  have hTranspose : M.transpose = -M := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, M, LinearMap.BilinForm.toMatrix_apply]
    refine Submodule.Quotient.induction_on B₀ (bQ i) fun x => ?_
    refine Submodule.Quotient.induction_on B₀ (bQ j) fun y => ?_
    rw [hΩQ_mk, hΩQ_mk, hCupSkew y.1 x.1]

  have hDetPow : M.det = (-1 : ℚ) ^ d * M.det := by
    calc M.det = M.transpose.det := (Matrix.det_transpose M).symm
      _ = (-M).det := by rw [hTranspose]
      _ = (-1 : ℚ) ^ d * M.det := by rw [Matrix.det_neg, Fintype.card_fin]

  rcases Nat.even_or_odd' d with ⟨g, hg | hg⟩
  · refine ⟨g, ?_⟩
    have hd_eq : Module.finrank ℚ Q = 2 * g := hg
    change Module.finrank ℚ ↥Z₁ = Module.finrank ℚ ↥B₁ + 2 * g
    rw [← hRankQuot, hRankB₀, hd_eq]
    exact Nat.add_comm (2 * g) (Module.finrank ℚ ↥B₁)
  · exfalso
    have hPowNeg : (-1 : ℚ) ^ d = -1 := by
      rw [hg, pow_add, pow_mul]
      norm_num
    rw [hPowNeg] at hDetPow
    exact hDetNe (by linarith)


theorem oriented_tri_surf_bdry_cycles_and_genus_parity : ∀ (K : List AnnTri3) (A₁ A₂ : Set R3),
      K ≠ [] →
      IsOrientedTriSurf2 K →
      IsPreconnected (annSurfCarrier K) →
      IsClosed A₁ →
      IsClosed A₂ →
      A₁.Nonempty →
      A₂.Nonempty →
      IsPreconnected A₁ →
      IsPreconnected A₂ →
      Disjoint A₁ A₂ →
      annBdryCarrier K = A₁ ∪ A₂ →
      ∃ g : ℕ, annNegTwoChi K = 4 * (g : ℤ) :=
by
  intro K A₁ A₂ hKne hSurf hConn hCl₁ hCl₂ hNe₁ hNe₂ hPre₁ hPre₂ hDisj hBdry
  obtain ⟨hSkelConn, C₀, C₁, hCyc⟩ :=
    tri_surf_two_bdry_cycles_and_skel_conn K A₁ A₂
      hKne hSurf hConn hCl₁ hCl₂ hNe₁ hNe₂ hPre₁ hPre₂ hDisj hBdry
  obtain ⟨nV, tris, hClosed, hChi⟩ :=
    cap_two_bdry_cycles_to_closed_comb_surf K C₀ C₁ hKne hSurf hSkelConn hCyc
  obtain ⟨hRangeLe, hRankEq, hOrth⟩ :=
    closed_comb_surf_cohom_rank_and_cycle_orth nV tris hClosed
  obtain ⟨g, hgBetti⟩ :=
    closed_comb_surf_barycentric_cup_even_betti nV tris hClosed hRangeLe hOrth
  refine ⟨g, ?_⟩
  omega

