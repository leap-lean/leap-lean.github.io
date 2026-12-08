import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part04

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem ssbccp_poly_cover_pa_and_inj_open_map : SSBCCP3DPAEngineSpec :=
by
  classical
  let linealitySub : List PolyCell3 → Submodule ℝ R3 := fun cones => {
    carrier := {w : R3 | ∀ K ∈ cones, ∀ p ∈ K, inner ℝ p.1 w = 0}
    add_mem' := fun {a b} ha hb K hK p hp => by
      rw [inner_add_right, ha K hK p hp, hb K hK p hp, add_zero]
    zero_mem' := fun K _ p _ => inner_zero_right p.1
    smul_mem' := fun c {a} ha K hK p hp => by
      rw [real_inner_smul_right, ha K hK p hp, mul_zero]
  }
  let IsConicalInjSys : List (PolyCell3 × (R3 →ₗ[ℝ] R3)) → (R3 → R3) → Prop :=
    fun pcs G =>
      IsPolyCellPartition Set.univ (pcs.map Prod.fst) ∧
      (∀ kl ∈ pcs, ∀ p ∈ kl.1, p.2 = 0) ∧
      Continuous G ∧
      Function.Injective G ∧
      (∀ kl ∈ pcs, Set.EqOn G kl.2 (polyCellSet kl.1)) ∧
      ∃ m : ℝ, 0 < m ∧ ∀ v : R3, m * ‖v‖ ≤ ‖G v‖

  have hCellConv : ∀ (H : PolyCell3) {x y : R3} {a b : ℝ},
      x ∈ polyCellSet H → y ∈ polyCellSet H → 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • x + b • y ∈ polyCellSet H := by
    intro H x y a b hx hy ha hb hab p hp
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 := add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
            (mul_le_mul_of_nonneg_left (hy p hp) hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]

  
  have hPolyRef : ∀ (H_X : PolyCell3) (cover : List PolyCell3),
      let X := polyCellSet H_X
      (interior X).Nonempty →
      (∀ x ∈ X, ∃ H_i ∈ cover, x ∈ polyCellSet H_i) →
      ∃ cells : List PolyCell3,
        IsPolyCellPartition X cells ∧
        ∀ K ∈ cells, ∃ H_i ∈ cover, polyCellSet K ⊆ X ∩ polyCellSet H_i := by
    intro H_X cover X hIntX hCover
    have hPushIn : ∀ (H : PolyCell3) (p : R3 × ℝ) (x₀ : R3),
        (interior (polyCellSet H)).Nonempty →
        p.1 ≠ 0 →
        x₀ ∈ polyCellSet H →
        inner ℝ p.1 x₀ < p.2 →
        (interior (polyCellSet (p :: H))).Nonempty := by
      intro H p x₀ ⟨z₀, hz₀_int⟩ hp_ne hx₀ hlt
      obtain ⟨ρ, hρ_pos, hBall_H⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz₀_int)
      have hn_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp_ne
      let Δ : ℝ := p.2 - inner ℝ p.1 x₀
      have hΔ_pos : 0 < Δ := sub_pos.mpr hlt
      let M : ℝ := |inner ℝ p.1 (z₀ - x₀)|
      have hDen_pos : 0 < 2 * (M + 1) := by positivity
      let t : ℝ := min (1 / 2) (Δ / (2 * (M + 1)))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hΔ_pos hDen_pos)
      have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
      have ht_le_frac : t ≤ Δ / (2 * (M + 1)) := min_le_right _ _
      have htM : t * M ≤ Δ / 2 := by
        have hM1_pos : 0 < M + 1 := by positivity
        calc t * M ≤ t * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt ht_pos)
          _ ≤ (Δ / (2 * (M + 1))) * (M + 1) := mul_le_mul_of_nonneg_right ht_le_frac (le_of_lt hM1_pos)
          _ = Δ / 2 := by field_simp [ne_of_gt hM1_pos]
      let y₀ : R3 := (1 - t) • x₀ + t • z₀
      let r' : ℝ := min (t * ρ) (Δ / (4 * ‖p.1‖))
      have hr'_pos : 0 < r' := lt_min (mul_pos ht_pos hρ_pos)
        (div_pos hΔ_pos (mul_pos (by norm_num) hn_pos))
      refine ⟨y₀, interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self hr'_pos)⟩
      intro y hy
      have hy_norm : ‖y - y₀‖ < r' := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      let z' : R3 := z₀ + t⁻¹ • (y - y₀)
      have hz'_ball : z' ∈ Metric.ball z₀ ρ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : z' - z₀ = t⁻¹ • (y - y₀) := add_sub_cancel_left _ _
        rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt ht_pos))]
        have hlt1 : ‖y - y₀‖ < t * ρ := lt_of_lt_of_le hy_norm (min_le_left _ _)
        calc t⁻¹ * ‖y - y₀‖ < t⁻¹ * (t * ρ) := mul_lt_mul_of_pos_left hlt1 (inv_pos.mpr ht_pos)
          _ = ρ := inv_mul_cancel_left₀ (ne_of_gt ht_pos) ρ
      have hy_comb : (1 - t) • x₀ + t • z' = y := by
        dsimp only [z', y₀]
        rw [smul_add, smul_inv_smul₀ (ne_of_gt ht_pos)]
        abel
      have hy_H : y ∈ polyCellSet H := by
        rw [← hy_comb]
        exact hCellConv H hx₀ (hBall_H hz'_ball) (by linarith) (le_of_lt ht_pos) (by ring)
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq_tl
      · have hy_decomp : y = x₀ + t • (z₀ - x₀) + (y - y₀) := by
          dsimp only [y₀]
          rw [sub_smul, one_smul, smul_sub]
          abel
        rw [hy_decomp, inner_add_right, inner_add_right, real_inner_smul_right]
        have h1 : t * inner ℝ q.1 (z₀ - x₀) ≤ Δ / 2 :=
          le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt ht_pos)) htM
        have h2 : inner ℝ q.1 (y - y₀) ≤ Δ / 4 := by
          have hcs : inner ℝ q.1 (y - y₀) ≤ ‖q.1‖ * ‖y - y₀‖ := real_inner_le_norm _ _
          have hlt2 : ‖y - y₀‖ < Δ / (4 * ‖q.1‖) := lt_of_lt_of_le hy_norm (min_le_right _ _)
          have hmul : ‖q.1‖ * ‖y - y₀‖ < Δ / 4 := by
            calc ‖q.1‖ * ‖y - y₀‖ < ‖q.1‖ * (Δ / (4 * ‖q.1‖)) :=
                  mul_lt_mul_of_pos_left hlt2 hn_pos
              _ = Δ / 4 := by field_simp [ne_of_gt hn_pos]
          linarith
        dsimp only [Δ] at h1 h2 ⊢
        linarith
      · exact hy_H q hq_tl

    have hSplitCell : ∀ (H : PolyCell3) (p : R3 × ℝ),
        (interior (polyCellSet H)).Nonempty →
        ∃ sub : List PolyCell3,
          IsPolyCellPartition (polyCellSet H) sub ∧
          (∀ K ∈ sub, polyCellSet K ⊆ polyCellSet H) ∧
          (∀ K ∈ sub,
            (∀ x ∈ polyCellSet K, inner ℝ p.1 x ≤ p.2) ∨
            (∀ x ∈ polyCellSet K, p.2 ≤ inner ℝ p.1 x)) := by
      intro H p hIntH
      by_cases hLe : ∀ x ∈ polyCellSet H, inner ℝ p.1 x ≤ p.2
      · refine ⟨[H], ⟨?_, ?_, ?_⟩, ?_, ?_⟩
        · intro K hK; rcases List.mem_singleton.mp hK with rfl; exact hIntH
        · intro i j hij; fin_cases i; fin_cases j; exact (hij rfl).elim
        · ext x; simp
        · intro K hK; rcases List.mem_singleton.mp hK with rfl; exact Set.Subset.rfl
        · intro K hK; rcases List.mem_singleton.mp hK with rfl; exact Or.inl hLe
      · by_cases hGe : ∀ x ∈ polyCellSet H, p.2 ≤ inner ℝ p.1 x
        · refine ⟨[H], ⟨?_, ?_, ?_⟩, ?_, ?_⟩
          · intro K hK; rcases List.mem_singleton.mp hK with rfl; exact hIntH
          · intro i j hij; fin_cases i; fin_cases j; exact (hij rfl).elim
          · ext x; simp
          · intro K hK; rcases List.mem_singleton.mp hK with rfl; exact Set.Subset.rfl
          · intro K hK; rcases List.mem_singleton.mp hK with rfl; exact Or.inr hGe
        · have hex_pos : ∃ x ∈ polyCellSet H, p.2 < inner ℝ p.1 x := by
            by_contra! h; exact hLe h
          have hex_neg : ∃ x ∈ polyCellSet H, inner ℝ p.1 x < p.2 := by
            by_contra! h; exact hGe h
          rcases hex_pos with ⟨x_pos, hx_pos_H, hx_pos_gt⟩
          rcases hex_neg with ⟨x_neg, hx_neg_H, hx_neg_lt⟩
          have hp_ne : p.1 ≠ 0 := by
            intro hp0
            rw [hp0, inner_zero_left] at hx_pos_gt hx_neg_lt
            linarith
          let H_neg : PolyCell3 := p :: H
          let H_pos : PolyCell3 := (-p.1, -p.2) :: H
          have hInt_neg : (interior (polyCellSet H_neg)).Nonempty :=
            hPushIn H p x_neg hIntH hp_ne hx_neg_H hx_neg_lt
          have hInt_pos : (interior (polyCellSet H_pos)).Nonempty :=
            hPushIn H (-p.1, -p.2) x_pos hIntH (neg_ne_zero.mpr hp_ne) hx_pos_H
              (by simp only [inner_neg_left]; linarith)
          have hDisj_np : Disjoint (interior (polyCellSet H_neg)) (interior (polyCellSet H_pos)) := by
            rw [Set.disjoint_left]
            intro w hw_neg hw_pos
            obtain ⟨ε₁, hε₁, hB₁⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw_neg)
            obtain ⟨ε₂, hε₂, hB₂⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw_pos)
            let ε : ℝ := min ε₁ ε₂
            have hε : 0 < ε := lt_min hε₁ hε₂
            have hn_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp_ne
            let u : R3 := (ε / (2 * ‖p.1‖)) • p.1
            have hu_norm : ‖u‖ = ε / 2 := by
              dsimp only [u]
              rw [norm_smul, Real.norm_of_nonneg (div_nonneg (le_of_lt hε) (by positivity))]
              field_simp [ne_of_gt hn_pos]
            have hw1 : w + u ∈ polyCellSet H_neg := by
              apply hB₁
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hu_norm]
              linarith [min_le_left ε₁ ε₂]
            have hw2 : w - u ∈ polyCellSet H_pos := by
              apply hB₂
              rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hu_norm]
              linarith [min_le_right ε₁ ε₂]
            have h1 := hw1 p List.mem_cons_self
            have h2 := hw2 (-p.1, -p.2) List.mem_cons_self
            dsimp only [u] at h1 h2
            rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
            rw [inner_neg_left, inner_sub_right, real_inner_smul_right,
              real_inner_self_eq_norm_sq] at h2
            have hpos_term : 0 < (ε / (2 * ‖p.1‖)) * ‖p.1‖ ^ 2 := by positivity
            linarith
          refine ⟨[H_neg, H_pos], ⟨?_, ?_, ?_⟩, ?_, ?_⟩
          · intro K hK
            rcases List.mem_cons.mp hK with rfl | hK2
            · exact hInt_neg
            · rcases List.mem_singleton.mp hK2 with rfl
              exact hInt_pos
          · intro i j hij
            fin_cases i <;> fin_cases j
            · exact (hij rfl).elim
            · simpa using hDisj_np
            · simpa using hDisj_np.symm
            · exact (hij rfl).elim
          · ext x
            simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · intro hx
              rcases le_total (inner ℝ p.1 x) p.2 with hle | hge
              · refine ⟨H_neg, Or.inl rfl, ?_⟩
                intro q hq
                rcases List.mem_cons.mp hq with rfl | hq'
                · exact hle
                · exact hx q hq'
              · refine ⟨H_pos, Or.inr rfl, ?_⟩
                intro q hq
                rcases List.mem_cons.mp hq with rfl | hq'
                · simp only [inner_neg_left]; linarith
                · exact hx q hq'
            · rintro ⟨K, rfl | rfl, hx⟩ q hq
              · exact hx q (List.mem_cons_of_mem _ hq)
              · exact hx q (List.mem_cons_of_mem _ hq)
          · intro K hK x hx q hq
            rcases List.mem_cons.mp hK with rfl | hK2
            · exact hx q (List.mem_cons_of_mem _ hq)
            · rcases List.mem_singleton.mp hK2 with rfl
              exact hx q (List.mem_cons_of_mem _ hq)
          · intro K hK
            rcases List.mem_cons.mp hK with rfl | hK2
            · exact Or.inl fun x hx => hx p List.mem_cons_self
            · rcases List.mem_singleton.mp hK2 with rfl
              refine Or.inr fun x hx => ?_
              have h := hx (-p.1, -p.2) List.mem_cons_self
              simp only [inner_neg_left] at h
              linarith

    have hPartAppend : ∀ (X₁ X₂ : Set R3) (L₁ L₂ : List PolyCell3),
        IsPolyCellPartition X₁ L₁ →
        IsPolyCellPartition X₂ L₂ →
        (∀ H₁ ∈ L₁, ∀ H₂ ∈ L₂, Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))) →
        IsPolyCellPartition (X₁ ∪ X₂) (L₁ ++ L₂) := by
      intro X₁ X₂ L₁ L₂ ⟨hNe₁, hDisj₁, hEq₁⟩ ⟨hNe₂, hDisj₂, hEq₂⟩ hCross
      refine ⟨?_, ?_, ?_⟩
      · intro H hH
        rcases List.mem_append.mp hH with h1 | h2
        · exact hNe₁ H h1
        · exact hNe₂ H h2
      · intro i j hij
        have hi_len : i.val < L₁.length + L₂.length := by simpa [List.length_append] using i.isLt
        have hj_len : j.val < L₁.length + L₂.length := by simpa [List.length_append] using j.isLt
        by_cases hi : i.val < L₁.length <;> by_cases hj : j.val < L₁.length
        · have hne : (⟨i.val, hi⟩ : Fin L₁.length) ≠ ⟨j.val, hj⟩ := by
            intro h; apply hij; exact Fin.ext (Fin.mk.inj h)
          simpa [List.getElem_append_left hi, List.getElem_append_left hj] using
            hDisj₁ ⟨i.val, hi⟩ ⟨j.val, hj⟩ hne
        · have hj' : j.val - L₁.length < L₂.length := by omega
          have h1 : (L₁ ++ L₂)[i] = L₁[i.val]'hi := List.getElem_append_left hi
          have h2 : (L₁ ++ L₂)[j] = L₂[j.val - L₁.length]'hj' :=
            List.getElem_append_right (Nat.not_lt.mp hj)
          rw [h1, h2]
          exact hCross _ (List.getElem_mem hi) _ (List.getElem_mem hj')
        · have hi' : i.val - L₁.length < L₂.length := by omega
          have h1 : (L₁ ++ L₂)[i] = L₂[i.val - L₁.length]'hi' :=
            List.getElem_append_right (Nat.not_lt.mp hi)
          have h2 : (L₁ ++ L₂)[j] = L₁[j.val]'hj := List.getElem_append_left hj
          rw [h1, h2]
          exact (hCross _ (List.getElem_mem hj) _ (List.getElem_mem hi')).symm
        · have hi' : i.val - L₁.length < L₂.length := by omega
          have hj' : j.val - L₁.length < L₂.length := by omega
          have hne : (⟨i.val - L₁.length, hi'⟩ : Fin L₂.length) ≠ ⟨j.val - L₁.length, hj'⟩ := by
            intro h
            have heq : i.val - L₁.length = j.val - L₁.length := Fin.mk.inj h
            apply hij; exact Fin.ext (by omega)
          have h1 : (L₁ ++ L₂)[i] = L₂[i.val - L₁.length]'hi' :=
            List.getElem_append_right (Nat.not_lt.mp hi)
          have h2 : (L₁ ++ L₂)[j] = L₂[j.val - L₁.length]'hj' :=
            List.getElem_append_right (Nat.not_lt.mp hj)
          rw [h1, h2]
          exact hDisj₂ ⟨i.val - L₁.length, hi'⟩ ⟨j.val - L₁.length, hj'⟩ hne
      · rw [hEq₁, hEq₂]
        ext x
        simp [List.mem_append, or_and_right, exists_or]

    have hSplitList : ∀ (p : R3 × ℝ) (L : List PolyCell3) (Y : Set R3),
        IsPolyCellPartition Y L →
        ∃ L' : List PolyCell3,
          IsPolyCellPartition Y L' ∧
          (∀ K ∈ L', ∃ H ∈ L, polyCellSet K ⊆ polyCellSet H) ∧
          (∀ K ∈ L',
            (∀ x ∈ polyCellSet K, inner ℝ p.1 x ≤ p.2) ∨
            (∀ x ∈ polyCellSet K, p.2 ≤ inner ℝ p.1 x)) := by
      intro p L
      induction L with
      | nil =>
        intro Y ⟨_, _, hEqY⟩
        refine ⟨[], ⟨by simp, fun i => Fin.elim0 i, hEqY⟩, by simp, by simp⟩
      | cons H tl ih =>
        intro Y ⟨hNe, hDisj, hEqY⟩
        obtain ⟨subH, hPartH, hSubH, hSignH⟩ :=
          hSplitCell H p (hNe H List.mem_cons_self)
        let Y_tl : Set R3 := {x : R3 | ∃ H' ∈ tl, x ∈ polyCellSet H'}
        have hPartTl : IsPolyCellPartition Y_tl tl := by
          refine ⟨fun H' hH' => hNe H' (List.mem_cons_of_mem _ hH'), ?_, rfl⟩
          intro i j hij
          have hne : i.succ ≠ j.succ := fun h => hij (Fin.succ_inj.mp h)
          simpa using hDisj i.succ j.succ hne
        obtain ⟨tl', hPartTl', hSubTl', hSignTl'⟩ := ih Y_tl hPartTl
        have hCross : ∀ K₁ ∈ subH, ∀ K₂ ∈ tl',
            Disjoint (interior (polyCellSet K₁)) (interior (polyCellSet K₂)) := by
          intro K₁ hK₁ K₂ hK₂
          obtain ⟨H₂, hH₂_mem, hSub₂⟩ := hSubTl' K₂ hK₂
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hH₂_mem
          have hDisj0 := hDisj ⟨0, Nat.zero_lt_succ _⟩ ⟨idx + 1, Nat.succ_lt_succ hidx⟩
            (by intro h; exact Nat.succ_ne_zero idx (Fin.mk.inj h).symm)
          exact hDisj0.mono (interior_mono (hSubH K₁ hK₁)) (interior_mono hSub₂)
        have hUnionEq : polyCellSet H ∪ Y_tl = Y := by
          rw [hEqY]
          ext x
          simp [Y_tl]
        refine ⟨subH ++ tl', ?_, ?_, ?_⟩
        · rw [← hUnionEq]
          exact hPartAppend (polyCellSet H) Y_tl subH tl' hPartH hPartTl' hCross
        · intro K hK
          rcases List.mem_append.mp hK with h1 | h2
          · exact ⟨H, List.mem_cons_self, hSubH K h1⟩
          · obtain ⟨H₂, hH₂, hSub₂⟩ := hSubTl' K h2
            exact ⟨H₂, List.mem_cons_of_mem _ hH₂, hSub₂⟩
        · intro K hK
          rcases List.mem_append.mp hK with h1 | h2
          · exact hSignH K h1
          · exact hSignTl' K h2

    have hSplitMany : ∀ (planes : List (R3 × ℝ)),
        ∃ cells : List PolyCell3,
          IsPolyCellPartition X cells ∧
          (∀ K ∈ cells, polyCellSet K ⊆ X) ∧
          (∀ K ∈ cells, ∀ p ∈ planes,
            (∀ x ∈ polyCellSet K, inner ℝ p.1 x ≤ p.2) ∨
            (∀ x ∈ polyCellSet K, p.2 ≤ inner ℝ p.1 x)) := by
      intro planes
      induction planes with
      | nil =>
        refine ⟨[H_X], ⟨?_, ?_, ?_⟩, ?_, by simp⟩
        · intro K hK; rcases List.mem_singleton.mp hK with rfl; exact hIntX
        · intro i j hij; fin_cases i; fin_cases j; exact (hij rfl).elim
        · ext x; simp [X]
        · intro K hK; rcases List.mem_singleton.mp hK with rfl; exact Set.Subset.rfl
      | cons p ps ih =>
        obtain ⟨cells₀, hPart₀, hSub₀, hSign₀⟩ := ih
        obtain ⟨cells₁, hPart₁, hSub₁, hSign_p⟩ := hSplitList p cells₀ X hPart₀
        refine ⟨cells₁, hPart₁, ?_, ?_⟩
        · intro K hK
          obtain ⟨H, hH, hKH⟩ := hSub₁ K hK
          exact hKH.trans (hSub₀ H hH)
        · intro K hK q hq
          rcases List.mem_cons.mp hq with rfl | hq_ps
          · exact hSign_p K hK
          · obtain ⟨H, hH, hKH⟩ := hSub₁ K hK
            rcases hSign₀ H hH q hq_ps with hle | hge
            · exact Or.inl fun x hx => hle x (hKH hx)
            · exact Or.inr fun x hx => hge x (hKH hx)

    obtain ⟨cells, hPart, hSubX, hSigns⟩ := hSplitMany (cover.flatMap id)
    refine ⟨cells, hPart, ?_⟩
    intro K hK
    obtain ⟨x_star, hx_star_int⟩ := hPart.1 K hK
    obtain ⟨ε, hε_pos, hBall_K⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_star_int)
    have hx_star_K : x_star ∈ polyCellSet K := interior_subset hx_star_int
    have hx_star_X : x_star ∈ X := hSubX K hK hx_star_K
    obtain ⟨H_i, hHi_mem, hx_star_Hi⟩ := hCover x_star hx_star_X
    refine ⟨H_i, hHi_mem, fun x hx => ⟨hSubX K hK hx, ?_⟩⟩
    intro q hq
    by_cases hq0 : q.1 = 0
    · have h0 : inner ℝ q.1 x_star ≤ q.2 := hx_star_Hi q hq
      rw [hq0, inner_zero_left] at h0 ⊢
      exact h0
    · have hq_planes : q ∈ cover.flatMap id := List.mem_flatMap.mpr ⟨H_i, hHi_mem, hq⟩
      rcases hSigns K hK q hq_planes with hle | hge
      · exact hle x hx
      · exfalso
        have hn_pos : 0 < ‖q.1‖ := norm_pos_iff.mpr hq0
        let y : R3 := x_star - (ε / (2 * ‖q.1‖)) • q.1
        have hy_K : y ∈ polyCellSet K := by
          apply hBall_K
          rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_of_nonneg (div_nonneg (le_of_lt hε_pos) (by positivity))]
          have hnorm : (ε / (2 * ‖q.1‖)) * ‖q.1‖ = ε / 2 := by field_simp [ne_of_gt hn_pos]
          linarith
        have h1 : q.2 ≤ inner ℝ q.1 y := hge y hy_K
        have h2 : inner ℝ q.1 x_star ≤ q.2 := hx_star_Hi q hq
        dsimp only [y] at h1
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
        have hpos_term : 0 < (ε / (2 * ‖q.1‖)) * ‖q.1‖ ^ 2 := by positivity
        linarith

  
  have hConeLoc : ∀ (X : Set R3) (cells : List PolyCell3) (F : R3 → R3) (O : Set R3) (x₀ : R3),
      ContinuousOn F X →
      IsPolyCellPartition X cells →
      (∀ H ∈ cells, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn F A (polyCellSet H)) →
      Set.InjOn F X →
      IsOpen O →
      O ⊆ interior X →
      x₀ ∈ O →
      ∃ (pcs : List (PolyCell3 × (R3 →ₗ[ℝ] R3))) (G : R3 → R3) (r : ℝ),
        0 < r ∧
        Metric.closedBall x₀ r ⊆ O ∧
        IsConicalInjSys pcs G ∧
        (∀ v ∈ Metric.closedBall (0 : R3) r, F (x₀ + v) = F x₀ + G v) ∧
        (∀ kl ∈ pcs, ∀ p ∈ kl.1, p.2 = 0 ∧
          ∃ H ∈ cells, ∃ c : ℝ, (p.1, c) ∈ H ∧ inner ℝ p.1 x₀ = c) := by
    intro X cells F O x₀ hContF hPart hAff hInjF hOpenO hSubO hx₀O
    obtain ⟨r_O, hr_O_pos, hBall_O⟩ := Metric.isOpen_iff.mp hOpenO x₀ hx₀O
    let allPlanes : List (R3 × ℝ) := cells.flatMap id
    let stepSlack : R3 × ℝ → ℝ → ℝ := fun p acc =>
      if inner ℝ p.1 x₀ = p.2 then acc
      else min (|p.2 - inner ℝ p.1 x₀| / (2 * (‖p.1‖ + 1))) acc
    let r : ℝ := allPlanes.foldr stepSlack (r_O / 2)
    have hSlackProps : ∀ (ps : List (R3 × ℝ)),
        0 < ps.foldr stepSlack (r_O / 2) ∧
        ps.foldr stepSlack (r_O / 2) ≤ r_O / 2 ∧
        (∀ p ∈ ps, inner ℝ p.1 x₀ ≠ p.2 →
          ps.foldr stepSlack (r_O / 2) ≤ |p.2 - inner ℝ p.1 x₀| / (2 * (‖p.1‖ + 1))) := by
      intro ps
      induction ps with
      | nil =>
        simp only [List.foldr_nil]
        exact ⟨by linarith, le_rfl, by simp⟩
      | cons q qs ih =>
        rcases ih with ⟨hPos_qs, hLe_qs, hMem_qs⟩
        have hStep_le : (q :: qs).foldr stepSlack (r_O / 2) ≤ qs.foldr stepSlack (r_O / 2) := by
          simp only [List.foldr_cons, stepSlack]
          split_ifs
          · exact le_rfl
          · exact min_le_right _ _
        refine ⟨?_, le_trans hStep_le hLe_qs, ?_⟩
        · simp only [List.foldr_cons, stepSlack]
          split_ifs with hEq
          · exact hPos_qs
          · have hsub_ne : q.2 - inner ℝ q.1 x₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hEq)
            exact lt_min (div_pos (abs_pos.mpr hsub_ne) (by positivity)) hPos_qs
        · intro p hp hne
          rcases List.mem_cons.mp hp with rfl | hp_qs
          · simp only [List.foldr_cons, stepSlack, hne, ↓reduceIte]
            exact min_le_left _ _
          · exact le_trans hStep_le (hMem_qs p hp_qs hne)
    obtain ⟨hr_pos, hr_le_O, hr_slack⟩ := hSlackProps allPlanes
    have hClosedBall_O : Metric.closedBall x₀ r ⊆ O := by
      intro x hx
      apply hBall_O
      rw [Metric.mem_ball]
      have hx' : dist x x₀ ≤ r := Metric.mem_closedBall.mp hx
      linarith
    have hO_sub_X : O ⊆ X := hSubO.trans interior_subset

    have hSlackBound : ∀ p ∈ allPlanes, inner ℝ p.1 x₀ ≠ p.2 →
        ∀ v ∈ Metric.closedBall (0 : R3) r, |inner ℝ p.1 v| ≤ |p.2 - inner ℝ p.1 x₀| / 2 := by
      intro p hp hne v hv
      have hv_norm : ‖v‖ ≤ r := by simpa [Metric.mem_closedBall] using hv
      have hr_p := hr_slack p hp hne
      have hden_pos : 0 < ‖p.1‖ + 1 := by positivity
      calc |inner ℝ p.1 v| ≤ ‖p.1‖ * ‖v‖ := abs_real_inner_le_norm p.1 v
        _ ≤ ‖p.1‖ * r := mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _)
        _ ≤ (‖p.1‖ + 1) * r := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hr_pos)
        _ ≤ (‖p.1‖ + 1) * (|p.2 - inner ℝ p.1 x₀| / (2 * (‖p.1‖ + 1))) :=
            mul_le_mul_of_nonneg_left hr_p (le_of_lt hden_pos)
        _ = |p.2 - inner ℝ p.1 x₀| / 2 := by field_simp [ne_of_gt hden_pos]

    let tCone : PolyCell3 → PolyCell3 := fun H =>
      (H.filter (fun p => decide (inner ℝ p.1 x₀ = p.2))).map (fun p => (p.1, (0 : ℝ)))

    have hFarExcl : ∀ H ∈ cells, x₀ ∉ polyCellSet H →
        ∀ v ∈ Metric.closedBall (0 : R3) r, x₀ + v ∉ polyCellSet H := by
      intro H hH hx₀_not v hv hmem
      have hex : ∃ p ∈ H, p.2 < inner ℝ p.1 x₀ := by
        by_contra! hall
        exact hx₀_not hall
      rcases hex with ⟨p, hp, hp_lt⟩
      have hp_all : p ∈ allPlanes := List.mem_flatMap.mpr ⟨H, hH, hp⟩
      have hne : inner ℝ p.1 x₀ ≠ p.2 := ne_of_gt hp_lt
      have hbnd := hSlackBound p hp_all hne v hv
      have habs_eq : |p.2 - inner ℝ p.1 x₀| = inner ℝ p.1 x₀ - p.2 := by
        rw [abs_of_neg (sub_neg.mpr hp_lt)]; ring
      rw [habs_eq] at hbnd
      have hv_lo : -((inner ℝ p.1 x₀ - p.2) / 2) ≤ inner ℝ p.1 v := (abs_le.mp hbnd).1
      have hle : inner ℝ p.1 (x₀ + v) ≤ p.2 := hmem p hp
      rw [inner_add_right] at hle
      linarith

    have hActiveMatch : ∀ H ∈ cells, x₀ ∈ polyCellSet H →
        ∀ v ∈ Metric.closedBall (0 : R3) r,
          (x₀ + v ∈ polyCellSet H ↔ v ∈ polyCellSet (tCone H)) := by
      intro H hH hx₀_H v hv
      constructor
      · intro hxv q hq
        rcases List.mem_map.mp hq with ⟨p, hp_filt, rfl⟩
        rcases List.mem_filter.mp hp_filt with ⟨hp_H, hp_eq_b⟩
        have hp_eq : inner ℝ p.1 x₀ = p.2 := of_decide_eq_true hp_eq_b
        have hle := hxv p hp_H
        rw [inner_add_right, hp_eq] at hle
        linarith
      · intro hv_cone p hp_H
        by_cases hp_eq : inner ℝ p.1 x₀ = p.2
        · have hq_mem : (p.1, (0 : ℝ)) ∈ tCone H :=
            List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp_H, decide_eq_true hp_eq⟩, rfl⟩
          have hv_le : inner ℝ p.1 v ≤ 0 := hv_cone (p.1, 0) hq_mem
          rw [inner_add_right, hp_eq]
          linarith
        · have hp_le : inner ℝ p.1 x₀ ≤ p.2 := hx₀_H p hp_H
          have hp_lt : inner ℝ p.1 x₀ < p.2 := lt_of_le_of_ne hp_le hp_eq
          have hp_all : p ∈ allPlanes := List.mem_flatMap.mpr ⟨H, hH, hp_H⟩
          have hbnd := hSlackBound p hp_all hp_eq v hv
          rw [abs_of_pos (sub_pos.mpr hp_lt)] at hbnd
          have hv_hi : inner ℝ p.1 v ≤ (p.2 - inner ℝ p.1 x₀) / 2 := (abs_le.mp hbnd).2
          rw [inner_add_right]
          linarith

    have hConeScale : ∀ (C : PolyCell3), (∀ q ∈ C, q.2 = 0) →
        ∀ {v : R3} {s : ℝ}, 0 < s → (v ∈ polyCellSet C ↔ s • v ∈ polyCellSet C) := by
      intro C hC0 v s hs
      constructor
      · intro hv q hq
        rw [real_inner_smul_right, hC0 q hq]
        have hq_le : inner ℝ q.1 v ≤ 0 := by simpa [hC0 q hq] using hv q hq
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hs) hq_le
      · intro hsv q hq
        have hsq : s * inner ℝ q.1 v ≤ 0 := by
          simpa [real_inner_smul_right, hC0 q hq] using hsv q hq
        rw [hC0 q hq]
        nlinarith

    let affOf : PolyCell3 → (R3 →ᵃ[ℝ] R3) := fun H =>
      if h : H ∈ cells then Classical.choose (hAff H h) else AffineMap.id ℝ R3
    have hAffOf_spec : ∀ H ∈ cells, Set.EqOn F (affOf H) (polyCellSet H) := by
      intro H hH
      dsimp only [affOf]
      simp only [hH, ↓reduceDIte]
      exact Classical.choose_spec (hAff H hH)

    let cells₀ : List PolyCell3 := cells.filter (fun H => decide (x₀ ∈ polyCellSet H))
    let pcs : List (PolyCell3 × (R3 →ₗ[ℝ] R3)) :=
      cells₀.map (fun H => (tCone H, (affOf H).linear))
    have hMapFst : pcs.map Prod.fst = cells₀.map tCone := by
      simp [pcs, List.map_map]

    have hPcsProv : ∀ kl ∈ pcs, ∀ p ∈ kl.1,
        p.2 = 0 ∧ ∃ H ∈ cells, ∃ c : ℝ, (p.1, c) ∈ H ∧ inner ℝ p.1 x₀ = c := by
      intro kl hkl p hp
      rcases List.mem_map.mp hkl with ⟨H, hH₀, rfl⟩
      rcases List.mem_filter.mp hH₀ with ⟨hH_cells, _⟩
      rcases List.mem_map.mp hp with ⟨q, hq_filt, rfl⟩
      rcases List.mem_filter.mp hq_filt with ⟨hq_H, hq_eq_b⟩
      exact ⟨rfl, H, hH_cells, q.2, hq_H, of_decide_eq_true hq_eq_b⟩

    have hCells_nodup : cells.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j hij
      by_contra hne
      have hDisj_ij := hPart.2.1 i j hne
      have hij' : cells[i] = cells[j] := hij
      rw [hij'] at hDisj_ij
      obtain ⟨w, hw⟩ := hPart.1 cells[j] (List.getElem_mem j.isLt)
      exact Set.disjoint_left.mp hDisj_ij hw hw

    have hCells₀_nodup : cells₀.Nodup := hCells_nodup.filter _

    let scaleOf : R3 → ℝ := fun v => r / (‖v‖ + 1)
    have hScale_pos : ∀ v : R3, 0 < scaleOf v := fun v => div_pos hr_pos (by positivity)
    have hScale_ball : ∀ v : R3, scaleOf v • v ∈ Metric.closedBall (0 : R3) r := by
      intro v
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (le_of_lt (hScale_pos v))]
      dsimp only [scaleOf]
      have hden : 0 < ‖v‖ + 1 := by positivity
      calc (r / (‖v‖ + 1)) * ‖v‖ ≤ (r / (‖v‖ + 1)) * (‖v‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (div_pos hr_pos hden))
        _ = r := div_mul_cancel₀ r (ne_of_gt hden)

    have hPartCones : IsPolyCellPartition Set.univ (pcs.map Prod.fst) := by
      refine ⟨?_, ?_, ?_⟩
      · intro K hK
        rw [hMapFst] at hK
        rcases List.mem_map.mp hK with ⟨H, hH₀, rfl⟩
        rcases List.mem_filter.mp hH₀ with ⟨hH_cells, hx₀_Hb⟩
        have hx₀_H : x₀ ∈ polyCellSet H := of_decide_eq_true hx₀_Hb
        obtain ⟨z_H, hz_H_int⟩ := hPart.1 H hH_cells
        obtain ⟨ρ_H, hρ_H_pos, hBall_H⟩ :=
          Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz_H_int)
        let D : ℝ := ‖z_H - x₀‖ + ρ_H + 1
        have hD_pos : 0 < D := by positivity
        let t : ℝ := min (1 / 2) (r / (2 * D))
        have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hr_pos (by positivity))
        have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
        have ht_le_frac : t ≤ r / (2 * D) := min_le_right _ _
        let w_H : R3 := t • (z_H - x₀)
        have hrad_pos : 0 < t * ρ_H := mul_pos ht_pos hρ_H_pos
        refine ⟨w_H, interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self hrad_pos)⟩
        intro u hu
        have hu_dist : ‖u - w_H‖ < t * ρ_H := by simpa [Metric.mem_ball, dist_eq_norm] using hu
        have hu_ball : u ∈ Metric.closedBall (0 : R3) r := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have htri : ‖u‖ ≤ ‖w_H‖ + ‖u - w_H‖ := by
            simpa using norm_add_le w_H (u - w_H)
          have hw_norm : ‖w_H‖ = t * ‖z_H - x₀‖ := by
            dsimp only [w_H]
            rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
          have hsum_lt : ‖u‖ < t * D := by
            dsimp only [D]
            linarith
          have htD : t * D ≤ r / 2 := by
            calc t * D ≤ (r / (2 * D)) * D := mul_le_mul_of_nonneg_right ht_le_frac (le_of_lt hD_pos)
              _ = r / 2 := by field_simp [ne_of_gt hD_pos]
          linarith
        let z' : R3 := z_H + t⁻¹ • (u - w_H)
        have hz'_H : z' ∈ polyCellSet H := by
          apply hBall_H
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt ht_pos))]
          calc t⁻¹ * ‖u - w_H‖ < t⁻¹ * (t * ρ_H) :=
                mul_lt_mul_of_pos_left hu_dist (inv_pos.mpr ht_pos)
            _ = ρ_H := inv_mul_cancel_left₀ (ne_of_gt ht_pos) ρ_H
        have hcomb_eq : (1 - t) • x₀ + t • z' = x₀ + u := by
          dsimp only [z', w_H]
          rw [smul_add, smul_inv_smul₀ (ne_of_gt ht_pos), sub_smul, one_smul, smul_sub]
          abel
        have hxu_H : x₀ + u ∈ polyCellSet H := by
          rw [← hcomb_eq]
          exact hCellConv H hx₀_H hz'_H (by linarith) (le_of_lt ht_pos) (by ring)
        exact (hActiveMatch H hH_cells hx₀_H u hu_ball).mp hxu_H
      · intro i j hij
        have hlen : (pcs.map Prod.fst).length = cells₀.length := by simp [pcs]
        let i₀ : Fin cells₀.length := ⟨i.val, hlen ▸ i.isLt⟩
        let j₀ : Fin cells₀.length := ⟨j.val, hlen ▸ j.isLt⟩
        have hij₀ : i₀ ≠ j₀ := fun h => hij (Fin.ext (Fin.mk.inj h))
        let H₁ : PolyCell3 := cells₀[i₀.val]'i₀.isLt
        let H₂ : PolyCell3 := cells₀[j₀.val]'j₀.isLt
        have hH₁_ne_H₂ : H₁ ≠ H₂ := fun hEq =>
          hij₀ ((List.nodup_iff_injective_getElem.mp hCells₀_nodup) hEq)
        have hgi : (pcs.map Prod.fst)[i] = tCone H₁ := by simp [pcs, H₁, i₀]
        have hgj : (pcs.map Prod.fst)[j] = tCone H₂ := by simp [pcs, H₂, j₀]
        rw [hgi, hgj]
        rcases List.mem_filter.mp (List.getElem_mem i₀.isLt) with ⟨hH₁_cells, hx₀_H₁b⟩
        rcases List.mem_filter.mp (List.getElem_mem j₀.isLt) with ⟨hH₂_cells, hx₀_H₂b⟩
        have hx₀_H₁ : x₀ ∈ polyCellSet H₁ := of_decide_eq_true hx₀_H₁b
        have hx₀_H₂ : x₀ ∈ polyCellSet H₂ := of_decide_eq_true hx₀_H₂b
        obtain ⟨k₁, hk₁, hk₁_eq⟩ := List.mem_iff_getElem.mp hH₁_cells
        obtain ⟨k₂, hk₂, hk₂_eq⟩ := List.mem_iff_getElem.mp hH₂_cells
        have hk_ne : (⟨k₁, hk₁⟩ : Fin cells.length) ≠ ⟨k₂, hk₂⟩ := by
          intro h; apply hH₁_ne_H₂
          have hval : k₁ = k₂ := Fin.mk.inj h
          subst hval
          exact hk₁_eq.symm.trans hk₂_eq
        have hDisj_H : Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂)) := by
          have h := hPart.2.1 ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hk_ne
          change Disjoint (interior (polyCellSet (cells[k₁]'hk₁)))
            (interior (polyCellSet (cells[k₂]'hk₂))) at h
          rwa [hk₁_eq, hk₂_eq] at h
        rw [Set.disjoint_left]
        intro u hu₁ hu₂
        obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu₁)
        obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu₂)
        let s : ℝ := r / (2 * (‖u‖ + 1))
        have hs_pos : 0 < s := div_pos hr_pos (by positivity)
        have hsu_norm : ‖s • u‖ ≤ r / 2 := by
          dsimp only [s]
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
          have hden : 0 < ‖u‖ + 1 := by positivity
          calc (r / (2 * (‖u‖ + 1))) * ‖u‖
              ≤ (r / (2 * (‖u‖ + 1))) * (‖u‖ + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hs_pos)
            _ = r / 2 := by field_simp [ne_of_gt hden]
        let δ' : ℝ := min (r / 2) (s * min δ₁ δ₂)
        have hδ'_pos : 0 < δ' := lt_min (by linarith) (mul_pos hs_pos (lt_min hδ₁ hδ₂))
        have hSubBoth : ∀ k : PolyCell3,
            (k = H₁ ∧ Metric.ball u δ₁ ⊆ polyCellSet (tCone k)) ∨
            (k = H₂ ∧ Metric.ball u δ₂ ⊆ polyCellSet (tCone k)) →
            Metric.ball (x₀ + s • u) δ' ⊆ polyCellSet k := by
          intro k hk y hy
          have hy_norm : ‖(y - x₀) - s • u‖ < δ' := by
            have heq : y - (x₀ + s • u) = (y - x₀) - s • u := by abel
            simpa [Metric.mem_ball, dist_eq_norm, heq] using hy
          have hv_ball : y - x₀ ∈ Metric.closedBall (0 : R3) r := by
            rw [Metric.mem_closedBall, dist_zero_right]
            have htri : ‖y - x₀‖ ≤ ‖s • u‖ + ‖(y - x₀) - s • u‖ := by
              simpa using norm_add_le (s • u) ((y - x₀) - s • u)
            have hlt1 : ‖(y - x₀) - s • u‖ < r / 2 := lt_of_lt_of_le hy_norm (min_le_left _ _)
            linarith
          have hsinv_dist : dist (s⁻¹ • (y - x₀)) u < min δ₁ δ₂ := by
            rw [dist_eq_norm]
            have hrew : s⁻¹ • (y - x₀) - u = s⁻¹ • ((y - x₀) - s • u) := by
              rw [smul_sub s⁻¹ (y - x₀) (s • u), inv_smul_smul₀ (ne_of_gt hs_pos)]
            rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hs_pos))]
            have hlt2 : ‖(y - x₀) - s • u‖ < s * min δ₁ δ₂ :=
              lt_of_lt_of_le hy_norm (min_le_right _ _)
            calc s⁻¹ * ‖(y - x₀) - s • u‖ < s⁻¹ * (s * min δ₁ δ₂) :=
                  mul_lt_mul_of_pos_left hlt2 (inv_pos.mpr hs_pos)
              _ = min δ₁ δ₂ := inv_mul_cancel_left₀ (ne_of_gt hs_pos) _
          have hC0 : ∀ q ∈ tCone k, q.2 = 0 := by
            intro q hq; rcases List.mem_map.mp hq with ⟨_, _, rfl⟩; rfl
          rcases hk with ⟨rfl, hBk⟩ | ⟨rfl, hBk⟩
          · have h1 : s⁻¹ • (y - x₀) ∈ polyCellSet (tCone H₁) :=
              hBk (lt_of_lt_of_le hsinv_dist (min_le_left _ _))
            have h2 : y - x₀ ∈ polyCellSet (tCone H₁) := by
              have := (hConeScale (tCone H₁) hC0 hs_pos).mp h1
              rwa [smul_inv_smul₀ (ne_of_gt hs_pos)] at this
            have h3 := (hActiveMatch H₁ hH₁_cells hx₀_H₁ (y - x₀) hv_ball).mpr h2
            simpa using h3
          · have h1 : s⁻¹ • (y - x₀) ∈ polyCellSet (tCone H₂) :=
              hBk (lt_of_lt_of_le hsinv_dist (min_le_right _ _))
            have h2 : y - x₀ ∈ polyCellSet (tCone H₂) := by
              have := (hConeScale (tCone H₂) hC0 hs_pos).mp h1
              rwa [smul_inv_smul₀ (ne_of_gt hs_pos)] at this
            have h3 := (hActiveMatch H₂ hH₂_cells hx₀_H₂ (y - x₀) hv_ball).mpr h2
            simpa using h3
        have hMem1 : x₀ + s • u ∈ interior (polyCellSet H₁) :=
          interior_maximal (hSubBoth H₁ (Or.inl ⟨rfl, hB₁⟩)) Metric.isOpen_ball
            (Metric.mem_ball_self hδ'_pos)
        have hMem2 : x₀ + s • u ∈ interior (polyCellSet H₂) :=
          interior_maximal (hSubBoth H₂ (Or.inr ⟨rfl, hB₂⟩)) Metric.isOpen_ball
            (Metric.mem_ball_self hδ'_pos)
        exact Set.disjoint_left.mp hDisj_H hMem1 hMem2
      · ext v
        simp only [Set.mem_univ, Set.mem_ofPred_eq, true_iff]
        have hsv_ball := hScale_ball v
        have hxsv_O : x₀ + scaleOf v • v ∈ O := by
          apply hClosedBall_O
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
          simpa [Metric.mem_closedBall] using hsv_ball
        have hxsv_X : x₀ + scaleOf v • v ∈ X := hO_sub_X hxsv_O
        rw [hPart.2.2] at hxsv_X
        rcases hxsv_X with ⟨H, hH_cells, hxsv_H⟩
        have hx₀_H : x₀ ∈ polyCellSet H := by
          by_contra hx₀_not
          exact hFarExcl H hH_cells hx₀_not (scaleOf v • v) hsv_ball hxsv_H
        have hsv_cone : scaleOf v • v ∈ polyCellSet (tCone H) :=
          (hActiveMatch H hH_cells hx₀_H _ hsv_ball).mp hxsv_H
        have hC0 : ∀ q ∈ tCone H, q.2 = 0 := by
          intro q hq; rcases List.mem_map.mp hq with ⟨_, _, rfl⟩; rfl
        have hv_cone : v ∈ polyCellSet (tCone H) :=
          (hConeScale (tCone H) hC0 (hScale_pos v)).mpr hsv_cone
        refine ⟨tCone H, ?_, hv_cone⟩
        rw [hMapFst]
        exact List.mem_map.mpr ⟨H, List.mem_filter.mpr ⟨hH_cells, decide_eq_true hx₀_H⟩, rfl⟩

    let G : R3 → R3 := fun v => (scaleOf v)⁻¹ • (F (x₀ + scaleOf v • v) - F x₀)
    have hCont_scale : Continuous scaleOf :=
      continuous_const.div (continuous_norm.add continuous_const) (fun v => by positivity)
    have hCont_shift : Continuous (fun v : R3 => x₀ + scaleOf v • v) :=
      continuous_const.add (hCont_scale.smul continuous_id)
    have hShift_in_X : ∀ v : R3, x₀ + scaleOf v • v ∈ X := by
      intro v
      apply hO_sub_X
      apply hClosedBall_O
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      simpa [Metric.mem_closedBall] using hScale_ball v
    have hContG : Continuous G :=
      (hCont_scale.inv₀ (fun v => ne_of_gt (hScale_pos v))).smul
        ((hContF.comp_continuous hCont_shift hShift_in_X).sub continuous_const)

    have hEqOn_pcs : ∀ kl ∈ pcs, Set.EqOn G kl.2 (polyCellSet kl.1) := by
      intro kl hkl v hv
      rcases List.mem_map.mp hkl with ⟨H, hH₀, rfl⟩
      rcases List.mem_filter.mp hH₀ with ⟨hH_cells, hx₀_Hb⟩
      have hx₀_H : x₀ ∈ polyCellSet H := of_decide_eq_true hx₀_Hb
      have hC0 : ∀ q ∈ tCone H, q.2 = 0 := by
        intro q hq; rcases List.mem_map.mp hq with ⟨_, _, rfl⟩; rfl
      have hsv_cone : scaleOf v • v ∈ polyCellSet (tCone H) :=
        (hConeScale (tCone H) hC0 (hScale_pos v)).mp hv
      have hxsv_H : x₀ + scaleOf v • v ∈ polyCellSet H :=
        (hActiveMatch H hH_cells hx₀_H _ (hScale_ball v)).mpr hsv_cone
      have hFx₀ : F x₀ = affOf H x₀ := hAffOf_spec H hH_cells hx₀_H
      have hFxsv : F (x₀ + scaleOf v • v) = affOf H (x₀ + scaleOf v • v) :=
        hAffOf_spec H hH_cells hxsv_H
      have hvadd : affOf H (x₀ + scaleOf v • v) =
          affOf H x₀ + scaleOf v • (affOf H).linear v := by
        have h1 : x₀ + scaleOf v • v = (scaleOf v • v) +ᵥ x₀ := by
          rw [vadd_eq_add, add_comm]
        rw [h1, AffineMap.map_vadd, vadd_eq_add, LinearMap.map_smul, add_comm]
      dsimp only [G]
      rw [hFxsv, hvadd, hFx₀, add_sub_cancel_left, inv_smul_smul₀ (ne_of_gt (hScale_pos v))]

    have hHomogG : ∀ (c : ℝ) (v : R3), 0 ≤ c → G (c • v) = c • G v := by
      intro c v hc
      have hv_univ : v ∈ (Set.univ : Set R3) := Set.mem_univ v
      rw [hPartCones.2.2] at hv_univ
      rcases hv_univ with ⟨K, hK_mem, hv_K⟩
      rcases List.mem_map.mp hK_mem with ⟨kl, hkl, rfl⟩
      have hcv_K : c • v ∈ polyCellSet kl.1 := by
        intro q hq
        have hq0 : q.2 = 0 := (hPcsProv kl hkl q hq).1
        rw [real_inner_smul_right, hq0]
        have hle : inner ℝ q.1 v ≤ 0 := by simpa [hq0] using hv_K q hq
        exact mul_nonpos_of_nonneg_of_nonpos hc hle
      rw [hEqOn_pcs kl hkl hcv_K, hEqOn_pcs kl hkl hv_K, LinearMap.map_smul]

    have hLocalEq : ∀ v ∈ Metric.closedBall (0 : R3) r, F (x₀ + v) = F x₀ + G v := by
      intro v hv
      have hxv_O : x₀ + v ∈ O := by
        apply hClosedBall_O
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        simpa [Metric.mem_closedBall] using hv
      have hxv_X : x₀ + v ∈ X := hO_sub_X hxv_O
      rw [hPart.2.2] at hxv_X
      rcases hxv_X with ⟨H, hH_cells, hxv_H⟩
      have hx₀_H : x₀ ∈ polyCellSet H := by
        by_contra hx₀_not
        exact hFarExcl H hH_cells hx₀_not v hv hxv_H
      have hv_cone : v ∈ polyCellSet (tCone H) :=
        (hActiveMatch H hH_cells hx₀_H v hv).mp hxv_H
      have hkl_mem : (tCone H, (affOf H).linear) ∈ pcs :=
        List.mem_map.mpr ⟨H, List.mem_filter.mpr ⟨hH_cells, decide_eq_true hx₀_H⟩, rfl⟩
      have hGv : G v = (affOf H).linear v := hEqOn_pcs _ hkl_mem hv_cone
      have hFx₀ : F x₀ = affOf H x₀ := hAffOf_spec H hH_cells hx₀_H
      have hFxv : F (x₀ + v) = affOf H (x₀ + v) := hAffOf_spec H hH_cells hxv_H
      have hvadd : affOf H (x₀ + v) = affOf H x₀ + (affOf H).linear v := by
        have h1 : x₀ + v = v +ᵥ x₀ := by rw [vadd_eq_add, add_comm]
        rw [h1, AffineMap.map_vadd, vadd_eq_add, add_comm]
      rw [hFxv, hvadd, hFx₀, hGv]

    have hInjG : Function.Injective G := by
      intro v₁ v₂ hEq
      let t : ℝ := r / (‖v₁‖ + ‖v₂‖ + 1)
      have hden : 0 < ‖v₁‖ + ‖v₂‖ + 1 := by positivity
      have ht_pos : 0 < t := div_pos hr_pos hden
      have htv₁_ball : t • v₁ ∈ Metric.closedBall (0 : R3) r := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
        dsimp only [t]
        calc (r / (‖v₁‖ + ‖v₂‖ + 1)) * ‖v₁‖
            ≤ (r / (‖v₁‖ + ‖v₂‖ + 1)) * (‖v₁‖ + ‖v₂‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith [norm_nonneg v₂]) (le_of_lt ht_pos)
          _ = r := div_mul_cancel₀ r (ne_of_gt hden)
      have htv₂_ball : t • v₂ ∈ Metric.closedBall (0 : R3) r := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
        dsimp only [t]
        calc (r / (‖v₁‖ + ‖v₂‖ + 1)) * ‖v₂‖
            ≤ (r / (‖v₁‖ + ‖v₂‖ + 1)) * (‖v₁‖ + ‖v₂‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith [norm_nonneg v₁]) (le_of_lt ht_pos)
          _ = r := div_mul_cancel₀ r (ne_of_gt hden)
      have hF_eq : F (x₀ + t • v₁) = F (x₀ + t • v₂) := by
        rw [hLocalEq _ htv₁_ball, hLocalEq _ htv₂_ball,
          hHomogG t v₁ (le_of_lt ht_pos), hHomogG t v₂ (le_of_lt ht_pos), hEq]
      have hx₁_X : x₀ + t • v₁ ∈ X := hO_sub_X (hClosedBall_O (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        simpa [Metric.mem_closedBall] using htv₁_ball))
      have hx₂_X : x₀ + t • v₂ ∈ X := hO_sub_X (hClosedBall_O (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        simpa [Metric.mem_closedBall] using htv₂_ball))
      have htv_eq : t • v₁ = t • v₂ := add_left_cancel (hInjF hx₁_X hx₂_X hF_eq)
      calc v₁ = t⁻¹ • (t • v₁) := (inv_smul_smul₀ (ne_of_gt ht_pos) v₁).symm
        _ = t⁻¹ • (t • v₂) := by rw [htv_eq]
        _ = v₂ := inv_smul_smul₀ (ne_of_gt ht_pos) v₂

    have hCoercG : ∃ m : ℝ, 0 < m ∧ ∀ v : R3, m * ‖v‖ ≤ ‖G v‖ := by
      let S1 : Set R3 := Metric.sphere (0 : R3) 1
      let e₀ : R3 := BraidClosure.mkR3 1 0 0
      have he₀_norm : ‖e₀‖ = 1 := by
        have hsq : ‖e₀‖ ^ 2 = ∑ i : Fin 3, ‖e₀.ofLp i‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) e₀
        rw [Fin.sum_univ_three] at hsq
        have h0 : ‖e₀.ofLp 0‖ ^ 2 = 1 := by simp [e₀, BraidClosure.mkR3]
        have h1 : ‖e₀.ofLp 1‖ ^ 2 = 0 := by simp [e₀, BraidClosure.mkR3]
        have h2 : ‖e₀.ofLp 2‖ ^ 2 = 0 := by simp [e₀, BraidClosure.mkR3]
        nlinarith [norm_nonneg e₀]
      have hS1_ne : S1.Nonempty := ⟨e₀, by simp [S1, he₀_norm]⟩
      obtain ⟨u_min, hu_min_mem, hu_min_le⟩ :=
        (isCompact_sphere (0 : R3) 1).exists_isMinOn hS1_ne
          (continuous_norm.comp hContG).continuousOn
      have hu_min_le' : ∀ u ∈ S1, ‖G u_min‖ ≤ ‖G u‖ := isMinOn_iff.mp hu_min_le
      have hG0 : G 0 = 0 := by simpa using hHomogG 0 0 le_rfl
      have hu_min_norm : ‖u_min‖ = 1 := by simpa [S1] using hu_min_mem
      have hm_pos : 0 < ‖G u_min‖ := by
        rw [norm_pos_iff]
        intro hGu0
        have hu0 : u_min = 0 := hInjG (hGu0.trans hG0.symm)
        rw [hu0, norm_zero] at hu_min_norm
        norm_num at hu_min_norm
      refine ⟨‖G u_min‖, hm_pos, ?_⟩
      intro v
      by_cases hv0 : v = 0
      · rw [hv0, norm_zero, mul_zero]; exact norm_nonneg _
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        let u : R3 := ‖v‖⁻¹ • v
        have hu_mem : u ∈ S1 := by
          simp only [S1, Metric.mem_sphere, dist_zero_right]
          dsimp only [u]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hv_pos)),
            inv_mul_cancel₀ (ne_of_gt hv_pos)]
        have hv_eq : v = ‖v‖ • u := (smul_inv_smul₀ (ne_of_gt hv_pos) v).symm
        have hGu_norm : ‖‖v‖ • G u‖ = ‖v‖ * ‖G u‖ := by
          rw [norm_smul ‖v‖ (G u), Real.norm_of_nonneg (le_of_lt hv_pos)]
        calc ‖G u_min‖ * ‖v‖ = ‖v‖ * ‖G u_min‖ := mul_comm _ _
          _ ≤ ‖v‖ * ‖G u‖ := mul_le_mul_of_nonneg_left (hu_min_le' u hu_mem) (le_of_lt hv_pos)
          _ = ‖‖v‖ • G u‖ := hGu_norm.symm
          _ = ‖G v‖ := by rw [← hHomogG ‖v‖ u (le_of_lt hv_pos), ← hv_eq]

    exact ⟨pcs, G, r, hr_pos, hClosedBall_O,
      ⟨hPartCones, fun kl hkl p hp => (hPcsProv kl hkl p hp).1, hContG, hInjG, hEqOn_pcs, hCoercG⟩,
      hLocalEq, hPcsProv⟩

  
  have hfr_R3 : Module.finrank ℝ R3 = 3 := by
    simp
  have hfr_top : Module.finrank ℝ (⊤ : Submodule ℝ R3) = 3 :=
    (finrank_top ℝ R3).trans hfr_R3

  have hCoercOpenCompl : ∀ (G : R3 → R3) (m : ℝ),
      Continuous G → 0 < m → (∀ v : R3, m * ‖v‖ ≤ ‖G v‖) → IsOpen (Set.range G)ᶜ := by
    intro G m hContG hm_pos hCoerc
    rw [Metric.isOpen_iff]
    intro y₀ hy₀
    let R' : ℝ := (‖y₀‖ + 1) / m
    let K_B : Set R3 := G '' Metric.closedBall (0 : R3) R'
    have hOpen_KBc : IsOpen K_Bᶜ :=
      ((isCompact_closedBall (0 : R3) R').image hContG).isClosed.isOpen_compl
    have hy₀_KBc : y₀ ∈ K_Bᶜ := fun hmem => hy₀ (by rcases hmem with ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
    obtain ⟨δ₁, hδ₁_pos, hBall_KBc⟩ := Metric.isOpen_iff.mp hOpen_KBc y₀ hy₀_KBc
    refine ⟨min δ₁ 1, lt_min hδ₁_pos zero_lt_one, ?_⟩
    intro y hy hRange
    rcases hRange with ⟨v, rfl⟩
    have hy_d1 : dist (G v) y₀ < δ₁ := lt_of_lt_of_le hy (min_le_left _ _)
    have hy_1 : ‖G v - y₀‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hy (min_le_right _ _)
    have hv_R' : v ∈ Metric.closedBall (0 : R3) R' := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have htri : ‖G v‖ ≤ ‖G v - y₀‖ + ‖y₀‖ := by
        simpa using norm_add_le (G v - y₀) y₀
      have hmv : m * ‖v‖ < ‖y₀‖ + 1 := by linarith [hCoerc v]
      have hmR' : m * R' = ‖y₀‖ + 1 := mul_div_cancel₀ _ (ne_of_gt hm_pos)
      nlinarith
    exact hBall_KBc hy_d1 (Set.mem_image_of_mem G hv_R')

  have hCodim2Conn : ∀ (P : Submodule ℝ R3),
      Module.finrank ℝ P ≤ 1 → IsPreconnected ((P : Set R3)ᶜ) := by
    intro P hfr_P
    refine isPreconnected_of_forall_pair fun y₁ hy₁ y₂ hy₂ => ?_
    have hy₁_ne : y₁ ≠ 0 := fun h => hy₁ (h ▸ P.zero_mem)
    have hy₂_ne : y₂ ≠ 0 := fun h => hy₂ (h ▸ P.zero_mem)
    let V₁ : Submodule ℝ R3 := P ⊔ Submodule.span ℝ {y₁}
    let V₂ : Submodule ℝ R3 := P ⊔ Submodule.span ℝ {y₂}
    have hfr_V₁ : Module.finrank ℝ V₁ ≤ 2 := by
      have h1 := Submodule.finrank_add_le_finrank_add_finrank P (Submodule.span ℝ {y₁})
      have h2 : Module.finrank ℝ (Submodule.span ℝ {y₁}) = 1 := finrank_span_singleton hy₁_ne
      dsimp only [V₁]; omega
    have hfr_V₂ : Module.finrank ℝ V₂ ≤ 2 := by
      have h1 := Submodule.finrank_add_le_finrank_add_finrank P (Submodule.span ℝ {y₂})
      have h2 : Module.finrank ℝ (Submodule.span ℝ {y₂}) = 1 := finrank_span_singleton hy₂_ne
      dsimp only [V₂]; omega
    have hex_u₁ : ∃ u₁ : R3, u₁ ∉ V₁ := by
      by_contra! hall
      have htop : V₁ = ⊤ := eq_top_iff.mpr fun u _ => hall u
      rw [htop, hfr_top] at hfr_V₁
      omega
    have hex_u₂ : ∃ u₂ : R3, u₂ ∉ V₂ := by
      by_contra! hall
      have htop : V₂ = ⊤ := eq_top_iff.mpr fun u _ => hall u
      rw [htop, hfr_top] at hfr_V₂
      omega
    rcases hex_u₁ with ⟨u₁, hu₁_not⟩
    rcases hex_u₂ with ⟨u₂, hu₂_not⟩
    have hex_z : ∃ z : R3, z ∉ V₁ ∧ z ∉ V₂ := by
      by_cases hu₁_V₂ : u₁ ∈ V₂
      · by_cases hu₂_V₁ : u₂ ∈ V₁
        · refine ⟨u₁ + u₂, ?_, ?_⟩
          · intro hmem
            exact hu₁_not (by simpa using V₁.sub_mem hmem hu₂_V₁)
          · intro hmem
            exact hu₂_not (by simpa using V₂.sub_mem hmem hu₁_V₂)
        · exact ⟨u₂, hu₂_V₁, hu₂_not⟩
      · exact ⟨u₁, hu₁_not, hu₁_V₂⟩
    rcases hex_z with ⟨z, hz_V₁, hz_V₂⟩
    have hSegAvoid : ∀ {y : R3}, y ∉ P → z ∉ P ⊔ Submodule.span ℝ {y} →
        segment ℝ y z ⊆ (P : Set R3)ᶜ := by
      intro y hy_not hz_not x hx hmemP
      rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
      by_cases hb0 : b = 0
      · have ha1 : a = 1 := by linarith
        subst hb0 ha1
        simp only [one_smul, zero_smul, add_zero] at hmemP
        exact hy_not hmemP
      · have hz_eq : z = b⁻¹ • (a • y + b • z) + (-(b⁻¹ * a)) • y := by
          rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hb0, one_smul]
          ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have hz_in : z ∈ P ⊔ Submodule.span ℝ {y} := by
          rw [hz_eq]
          exact Submodule.add_mem_sup (P.smul_mem b⁻¹ hmemP)
            (Submodule.mem_span_singleton.mpr ⟨-(b⁻¹ * a), rfl⟩)
        exact hz_not hz_in
    have hSeg1 : segment ℝ y₁ z ⊆ (P : Set R3)ᶜ := hSegAvoid hy₁ hz_V₁
    have hSeg2 : segment ℝ z y₂ ⊆ (P : Set R3)ᶜ := by
      rw [segment_symm ℝ z y₂]
      exact hSegAvoid hy₂ hz_V₂
    refine ⟨segment ℝ y₁ z ∪ segment ℝ z y₂, Set.union_subset hSeg1 hSeg2,
      Or.inl (left_mem_segment ℝ y₁ z), Or.inr (right_mem_segment ℝ z y₂), ?_⟩
    exact (convex_segment y₁ z).isPreconnected.union z
      (right_mem_segment ℝ y₁ z) (left_mem_segment ℝ z y₂) (convex_segment z y₂).isPreconnected

  have hRank2Surj : ∀ (pcs : List (PolyCell3 × (R3 →ₗ[ℝ] R3))) (G : R3 → R3),
      IsConicalInjSys pcs G →
      Module.finrank ℝ (linealitySub (pcs.map Prod.fst)) = 2 →
      Function.Surjective G := by
    intro pcs G ⟨hPart, hZeroRhs, hContG, hInjG, hEqOn, _⟩ hfr_W
    let W : Submodule ℝ R3 := linealitySub (pcs.map Prod.fst)
    have hfr_Wperp : Module.finrank ℝ Wᗮ = 1 := by
      have h := Submodule.finrank_add_finrank_orthogonal W
      have hW2 : Module.finrank ℝ W = 2 := hfr_W
      rw [hW2, hfr_R3] at h
      omega
    have hWperp_ne : Wᗮ ≠ ⊥ := by
      intro h; rw [h, finrank_bot] at hfr_Wperp; omega
    obtain ⟨u_raw, hu_raw_mem, hu_raw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWperp_ne
    have hu_raw_pos : 0 < ‖u_raw‖ := norm_pos_iff.mpr hu_raw_ne
    let u₀ : R3 := ‖u_raw‖⁻¹ • u_raw
    have hu₀_mem : u₀ ∈ Wᗮ := Wᗮ.smul_mem _ hu_raw_mem
    have hu₀_norm : ‖u₀‖ = 1 := by
      dsimp only [u₀]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hu_raw_pos)),
        inv_mul_cancel₀ (ne_of_gt hu_raw_pos)]
    have hu₀_ne : u₀ ≠ 0 := by
      intro h; rw [h, norm_zero] at hu₀_norm; norm_num at hu₀_norm
    have hu₀_self : inner ℝ u₀ u₀ = 1 := by
      rw [real_inner_self_eq_norm_sq, hu₀_norm]; norm_num
    let S_u0 : Submodule ℝ R3 := Submodule.span ℝ {u₀}
    have hSu0_eq : S_u0 = Wᗮ :=
      Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem u₀ Wᗮ).mpr hu₀_mem)
        ((finrank_span_singleton hu₀_ne).trans hfr_Wperp.symm)
    have hNormalSpan : ∀ kl ∈ pcs, ∀ p ∈ kl.1, ∃ α : ℝ, α • u₀ = p.1 := by
      intro kl hkl p hp
      have hp_orth : p.1 ∈ Wᗮ := by
        rw [Submodule.mem_orthogonal]
        intro w hw
        have hw0 : inner ℝ p.1 w = 0 :=
          hw kl.1 (List.mem_map.mpr ⟨kl, hkl, rfl⟩) p hp
        simpa [real_inner_comm] using hw0
      rw [← hSu0_eq, Submodule.mem_span_singleton] at hp_orth
      exact hp_orth

    by_cases hAllZero : ∃ kl ∈ pcs, ∀ p ∈ kl.1, p.1 = 0
    · rcases hAllZero with ⟨kl, hkl, hall0⟩
      have hUniv : polyCellSet kl.1 = Set.univ := by
        ext v
        simp only [polyCellSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro p hp
        rw [hall0 p hp, inner_zero_left, hZeroRhs kl hkl p hp]
      have hG_eq : G = ⇑kl.2 := by
        funext v
        exact hEqOn kl hkl (by rw [hUniv]; trivial)
      rw [hG_eq]
      exact LinearMap.surjective_of_injective (hG_eq ▸ hInjG)
    · have hex_nz : ∀ kl ∈ pcs, ∃ p ∈ kl.1, p.1 ≠ 0 := by
        intro kl hkl; by_contra! h; exact hAllZero ⟨kl, hkl, h⟩
      let H_pos : Set R3 := {v : R3 | 0 ≤ inner ℝ u₀ v}
      let H_neg : Set R3 := {v : R3 | inner ℝ u₀ v ≤ 0}
      have hConeDich : ∀ kl ∈ pcs, polyCellSet kl.1 = H_pos ∨ polyCellSet kl.1 = H_neg := by
        intro kl hkl
        have hNoBoth : ¬ ((∃ p₁ ∈ kl.1, ∃ α₁ : ℝ, 0 < α₁ ∧ α₁ • u₀ = p₁.1) ∧
                          (∃ p₂ ∈ kl.1, ∃ α₂ : ℝ, α₂ < 0 ∧ α₂ • u₀ = p₂.1)) := by
          rintro ⟨⟨p₁, hp₁, α₁, hα₁, hp₁_eq⟩, ⟨p₂, hp₂, α₂, hα₂, hp₂_eq⟩⟩
          have hFlat : ∀ x ∈ polyCellSet kl.1, inner ℝ u₀ x = 0 := by
            intro x hx
            have h1 := hx p₁ hp₁
            have h2 := hx p₂ hp₂
            rw [← hp₁_eq, real_inner_smul_left, hZeroRhs kl hkl p₁ hp₁] at h1
            rw [← hp₂_eq, real_inner_smul_left, hZeroRhs kl hkl p₂ hp₂] at h2
            nlinarith
          obtain ⟨z, hz_int⟩ := hPart.1 kl.1 (List.mem_map.mpr ⟨kl, hkl, rfl⟩)
          obtain ⟨ε, hε, hBz⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz_int)
          have hz0 : inner ℝ u₀ z = 0 := hFlat z (hBz (Metric.mem_ball_self hε))
          have hzu_mem : z + (ε / 2) • u₀ ∈ polyCellSet kl.1 := by
            apply hBz
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (by positivity), hu₀_norm]
            linarith
          have hzu0 : inner ℝ u₀ (z + (ε / 2) • u₀) = 0 := hFlat _ hzu_mem
          rw [inner_add_right, real_inner_smul_right, hz0, hu₀_self] at hzu0
          linarith
        obtain ⟨p₀, hp₀, hp₀_ne⟩ := hex_nz kl hkl
        obtain ⟨α₀, hα₀_eq⟩ := hNormalSpan kl hkl p₀ hp₀
        have hα₀_ne : α₀ ≠ 0 := by
          intro h0; apply hp₀_ne; rw [← hα₀_eq, h0, zero_smul]
        rcases lt_or_gt_of_ne hα₀_ne with hα₀_neg | hα₀_pos
        · left
          ext v
          simp only [polyCellSet, H_pos, Set.mem_ofPred_eq]
          constructor
          · intro hv
            have h0 := hv p₀ hp₀
            rw [← hα₀_eq, real_inner_smul_left, hZeroRhs kl hkl p₀ hp₀] at h0
            nlinarith
          · intro hv_pos p hp
            obtain ⟨α, hα_eq⟩ := hNormalSpan kl hkl p hp
            have hα_le : α ≤ 0 := by
              by_contra hα_gt
              exact hNoBoth ⟨⟨p, hp, α, lt_of_not_ge hα_gt, hα_eq⟩, ⟨p₀, hp₀, α₀, hα₀_neg, hα₀_eq⟩⟩
            rw [← hα_eq, real_inner_smul_left, hZeroRhs kl hkl p hp]
            exact mul_nonpos_of_nonpos_of_nonneg hα_le hv_pos
        · right
          ext v
          simp only [polyCellSet, H_neg, Set.mem_ofPred_eq]
          constructor
          · intro hv
            have h0 := hv p₀ hp₀
            rw [← hα₀_eq, real_inner_smul_left, hZeroRhs kl hkl p₀ hp₀] at h0
            nlinarith
          · intro hv_neg p hp
            obtain ⟨α, hα_eq⟩ := hNormalSpan kl hkl p hp
            have hα_ge : 0 ≤ α := by
              by_contra hα_lt
              exact hNoBoth ⟨⟨p₀, hp₀, α₀, hα₀_pos, hα₀_eq⟩, ⟨p, hp, α, lt_of_not_ge hα_lt, hα_eq⟩⟩
            rw [← hα_eq, real_inner_smul_left, hZeroRhs kl hkl p hp]
            exact mul_nonpos_of_nonneg_of_nonpos hα_ge hv_neg

      have hex_pos : ∃ kl ∈ pcs, polyCellSet kl.1 = H_pos := by
        have hu₀_univ : u₀ ∈ (Set.univ : Set R3) := Set.mem_univ u₀
        rw [hPart.2.2] at hu₀_univ
        rcases hu₀_univ with ⟨K, hK, hu₀_K⟩
        rcases List.mem_map.mp hK with ⟨kl, hkl, rfl⟩
        rcases hConeDich kl hkl with hEqP | hEqN
        · exact ⟨kl, hkl, hEqP⟩
        · exfalso
          rw [hEqN] at hu₀_K
          have : inner ℝ u₀ u₀ ≤ 0 := hu₀_K
          linarith [hu₀_self]
      have hex_neg : ∃ kl ∈ pcs, polyCellSet kl.1 = H_neg := by
        have hnu₀_univ : -u₀ ∈ (Set.univ : Set R3) := Set.mem_univ (-u₀)
        rw [hPart.2.2] at hnu₀_univ
        rcases hnu₀_univ with ⟨K, hK, hnu₀_K⟩
        rcases List.mem_map.mp hK with ⟨kl, hkl, rfl⟩
        rcases hConeDich kl hkl with hEqP | hEqN
        · exfalso
          rw [hEqP] at hnu₀_K
          have : 0 ≤ inner ℝ u₀ (-u₀) := hnu₀_K
          rw [inner_neg_right, hu₀_self] at this
          linarith
        · exact ⟨kl, hkl, hEqN⟩
      rcases hex_pos with ⟨kl_pos, hkl_pos, hCell_pos⟩
      rcases hex_neg with ⟨kl_neg, hkl_neg, hCell_neg⟩
      let L_pos : R3 →ₗ[ℝ] R3 := kl_pos.2
      let L_neg : R3 →ₗ[ℝ] R3 := kl_neg.2
      have hEq_pos : Set.EqOn G L_pos H_pos := by rw [← hCell_pos]; exact hEqOn kl_pos hkl_pos
      have hEq_neg : Set.EqOn G L_neg H_neg := by rw [← hCell_neg]; exact hEqOn kl_neg hkl_neg
      have hG0 : G 0 = 0 := by
        have h0_pos : (0 : R3) ∈ H_pos := by simp [H_pos]
        rw [hEq_pos h0_pos, map_zero]
      have hInj_pos : Function.Injective L_pos := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro v hv
        change L_pos v = 0 at hv
        rcases le_total 0 (inner ℝ u₀ v) with hge | hle
        · exact hInjG ((hEq_pos hge).trans (hv.trans hG0.symm))
        · have hnv : -v ∈ H_pos := by simp only [H_pos, Set.mem_ofPred_eq, inner_neg_right]; linarith
          have hLnv : L_pos (-v) = 0 := by rw [map_neg, hv, neg_zero]
          exact neg_eq_zero.mp (hInjG ((hEq_pos hnv).trans (hLnv.trans hG0.symm)))
      have hInj_neg : Function.Injective L_neg := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro v hv
        change L_neg v = 0 at hv
        rcases le_total (inner ℝ u₀ v) 0 with hle | hge
        · exact hInjG ((hEq_neg hle).trans (hv.trans hG0.symm))
        · have hnv : -v ∈ H_neg := by simp only [H_neg, Set.mem_ofPred_eq, inner_neg_right]; linarith
          have hLnv : L_neg (-v) = 0 := by rw [map_neg, hv, neg_zero]
          exact neg_eq_zero.mp (hInjG ((hEq_neg hnv).trans (hLnv.trans hG0.symm)))

      let W₀ : Submodule ℝ R3 := S_u0ᗮ
      have hW₀_iff : ∀ w : R3, w ∈ W₀ ↔ inner ℝ u₀ w = 0 := by
        intro w
        rw [Submodule.mem_orthogonal]
        constructor
        · intro hw
          have := hw u₀ (Submodule.mem_span_singleton_self u₀)
          simpa [real_inner_comm] using this
        · intro hw0 z hz
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
          simp [real_inner_smul_left, hw0]
      have hfr_W₀ : Module.finrank ℝ W₀ = 2 := by
        have h := Submodule.finrank_add_finrank_orthogonal S_u0
        have h1 : Module.finrank ℝ S_u0 = 1 := finrank_span_singleton hu₀_ne
        change Module.finrank ℝ S_u0 + Module.finrank ℝ W₀ = Module.finrank ℝ R3 at h
        omega
      have hAgree_W₀ : ∀ w ∈ W₀, L_pos w = L_neg w := by
        intro w hw
        have hw0 : inner ℝ u₀ w = 0 := (hW₀_iff w).mp hw
        have hw_pos : w ∈ H_pos := by simp [H_pos, hw0]
        have hw_neg : w ∈ H_neg := by simp [H_neg, hw0]
        rw [← hEq_pos hw_pos, ← hEq_neg hw_neg]

      let P₀ : Submodule ℝ R3 := W₀.map L_pos
      have hP₀_eq_neg : P₀ = W₀.map L_neg := by
        ext y
        simp only [P₀, Submodule.mem_map]
        constructor
        · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, (hAgree_W₀ w hw).symm⟩
        · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, hAgree_W₀ w hw⟩
      have hfr_P₀ : Module.finrank ℝ P₀ = 2 := by
        let e_pos : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofInjectiveEndo L_pos hInj_pos
        have hL_eq : (e_pos : R3 →ₗ[ℝ] R3) = L_pos := by ext x; rfl
        have hmap_eq : P₀ = W₀.map (e_pos : R3 →ₗ[ℝ] R3) := by rw [hL_eq]
        rw [hmap_eq, LinearEquiv.finrank_map_eq, hfr_W₀]
      have hfr_P₀perp : Module.finrank ℝ P₀ᗮ = 1 := by
        have h := Submodule.finrank_add_finrank_orthogonal P₀
        omega
      have hP₀perp_ne : P₀ᗮ ≠ ⊥ := by
        intro h; rw [h, finrank_bot] at hfr_P₀perp; omega
      obtain ⟨ν, hν_mem, hν_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP₀perp_ne
      let S_ν : Submodule ℝ R3 := Submodule.span ℝ {ν}
      have hSν_eq : S_ν = P₀ᗮ :=
        Submodule.eq_of_le_of_finrank_eq
          ((Submodule.span_singleton_le_iff_mem ν P₀ᗮ).mpr hν_mem)
          ((finrank_span_singleton hν_ne).trans hfr_P₀perp.symm)
      have hP₀_iff : ∀ y : R3, y ∈ P₀ ↔ inner ℝ ν y = 0 := by
        intro y
        constructor
        · intro hy
          have h := (Submodule.mem_orthogonal P₀ ν).mp hν_mem y hy
          simpa [real_inner_comm] using h
        · intro hy0
          rw [← Submodule.orthogonal_orthogonal P₀, ← hSν_eq, Submodule.mem_orthogonal]
          intro z hz
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
          simp [real_inner_smul_left, hy0]

      let a_pos : ℝ := inner ℝ ν (L_pos u₀)
      let a_neg : ℝ := inner ℝ ν (L_neg (-u₀))
      have ha_pos_ne : a_pos ≠ 0 := by
        intro ha0
        have hmem : L_pos u₀ ∈ P₀ := (hP₀_iff _).mpr ha0
        rcases Submodule.mem_map.mp hmem with ⟨w, hw, hw_eq⟩
        have huw : u₀ = w := hInj_pos hw_eq.symm
        have : inner ℝ u₀ u₀ = 0 := (hW₀_iff u₀).mp (huw.symm ▸ hw)
        linarith [hu₀_self]
      have ha_neg_ne : a_neg ≠ 0 := by
        intro ha0
        have hmem : L_neg (-u₀) ∈ W₀.map L_neg := by
          rw [← hP₀_eq_neg]; exact (hP₀_iff _).mpr ha0
        rcases Submodule.mem_map.mp hmem with ⟨w, hw, hw_eq⟩
        have huw : -u₀ = w := hInj_neg hw_eq.symm
        have : inner ℝ u₀ (-u₀) = 0 := (hW₀_iff (-u₀)).mp (huw.symm ▸ hw)
        rw [inner_neg_right, hu₀_self] at this
        linarith
      have ha_prod_neg : a_pos * a_neg < 0 := by
        by_contra hnot
        have hprod_nonneg : 0 ≤ a_pos * a_neg := not_lt.mp hnot
        have hprod_ne : a_pos * a_neg ≠ 0 := mul_ne_zero ha_pos_ne ha_neg_ne
        have hprod_pos : 0 < a_pos * a_neg := lt_of_le_of_ne hprod_nonneg hprod_ne.symm
        let c : ℝ := a_pos / a_neg
        have hc_pos : 0 < c := by
          have hsq : 0 < a_neg ^ 2 := sq_pos_of_ne_zero ha_neg_ne
          have hceq : c = (a_pos * a_neg) / (a_neg ^ 2) := by
            dsimp only [c]; field_simp [ha_neg_ne]
          rw [hceq]
          exact div_pos hprod_pos hsq
        have hc_mul : c * a_neg = a_pos := div_mul_cancel₀ a_pos ha_neg_ne
        have hdiff_mem : L_pos u₀ - c • L_neg (-u₀) ∈ W₀.map L_neg := by
          rw [← hP₀_eq_neg, hP₀_iff, inner_sub_right, real_inner_smul_right]
          change a_pos - c * a_neg = 0
          linarith
        rcases Submodule.mem_map.mp hdiff_mem with ⟨w, hw, hw_eq⟩
        have hL_eq : L_pos u₀ = L_neg (w - c • u₀) := by
          calc L_pos u₀ = (L_pos u₀ - c • L_neg (-u₀)) + c • L_neg (-u₀) := by abel
            _ = L_neg w + L_neg (c • (-u₀)) := by
                rw [← hw_eq, ← LinearMap.map_smul L_neg c (-u₀)]
            _ = L_neg (w - c • u₀) := by rw [← map_add, smul_neg, sub_eq_add_neg]
        have hu₀_pos : u₀ ∈ H_pos := by
          change 0 ≤ inner ℝ u₀ u₀; linarith [hu₀_self]
        have hw_neg : w - c • u₀ ∈ H_neg := by
          simp only [H_neg, Set.mem_ofPred_eq, inner_sub_right, real_inner_smul_right,
            (hW₀_iff w).mp hw, hu₀_self]
          linarith
        have hG_eq : G u₀ = G (w - c • u₀) := by
          rw [hEq_pos hu₀_pos, hEq_neg hw_neg, hL_eq]
        have heq_vec : u₀ = w - c • u₀ := hInjG hG_eq
        have hw_val : w = (1 + c) • u₀ := by
          calc w = u₀ + c • u₀ := eq_add_of_sub_eq heq_vec.symm
            _ = (1 + c) • u₀ := by rw [add_smul, one_smul]
        have hw0 : inner ℝ u₀ w = 0 := (hW₀_iff w).mp hw
        rw [hw_val, real_inner_smul_right, hu₀_self, mul_one] at hw0
        linarith

      intro y
      let b : ℝ := inner ℝ ν y
      by_cases hb_sign : 0 ≤ b * a_pos
      · let t : ℝ := b / a_pos
        have ht_nonneg : 0 ≤ t := by
          have hsq : 0 ≤ a_pos ^ 2 := sq_nonneg a_pos
          have hteq : t = (b * a_pos) / (a_pos ^ 2) := by dsimp only [t]; field_simp [ha_pos_ne]
          rw [hteq]; exact div_nonneg hb_sign hsq
        have ht_mul : t * a_pos = b := div_mul_cancel₀ b ha_pos_ne
        have hy_sub : y - t • L_pos u₀ ∈ P₀ := by
          rw [hP₀_iff, inner_sub_right, real_inner_smul_right]
          change b - t * a_pos = 0
          linarith
        rcases Submodule.mem_map.mp hy_sub with ⟨w, hw, hw_eq⟩
        refine ⟨w + t • u₀, ?_⟩
        have hx_pos : w + t • u₀ ∈ H_pos := by
          simp only [H_pos, Set.mem_ofPred_eq, inner_add_right, real_inner_smul_right,
            (hW₀_iff w).mp hw, hu₀_self]
          linarith
        rw [hEq_pos hx_pos, map_add, LinearMap.map_smul, hw_eq, sub_add_cancel]
      · have hb_lt : b * a_pos < 0 := lt_of_not_ge hb_sign
        have han_sq : 0 < a_neg * a_neg := mul_self_pos.mpr ha_neg_ne
        have hb_neg_pos : 0 ≤ b * a_neg := by nlinarith
        let t : ℝ := b / a_neg
        have ht_nonneg : 0 ≤ t := by
          have hsq : 0 ≤ a_neg ^ 2 := sq_nonneg a_neg
          have hteq : t = (b * a_neg) / (a_neg ^ 2) := by dsimp only [t]; field_simp [ha_neg_ne]
          rw [hteq]; exact div_nonneg hb_neg_pos hsq
        have ht_mul : t * a_neg = b := div_mul_cancel₀ b ha_neg_ne
        have hy_sub : y - t • L_neg (-u₀) ∈ W₀.map L_neg := by
          rw [← hP₀_eq_neg, hP₀_iff, inner_sub_right, real_inner_smul_right]
          change b - t * a_neg = 0
          linarith
        rcases Submodule.mem_map.mp hy_sub with ⟨w, hw, hw_eq⟩
        refine ⟨w - t • u₀, ?_⟩
        have hx_neg : w - t • u₀ ∈ H_neg := by
          simp only [H_neg, Set.mem_ofPred_eq, inner_sub_right, real_inner_smul_right,
            (hW₀_iff w).mp hw, hu₀_self]
          linarith
        have hrew : w - t • u₀ = w + t • (-u₀) := by rw [smul_neg, sub_eq_add_neg]
        rw [hEq_neg hx_neg, hrew, map_add, LinearMap.map_smul, hw_eq, sub_add_cancel]

  
  have hConeSurjAux : ∀ (d : ℕ) (pcs : List (PolyCell3 × (R3 →ₗ[ℝ] R3))) (G : R3 → R3),
      IsConicalInjSys pcs G →
      3 - Module.finrank ℝ (linealitySub (pcs.map Prod.fst)) = d →
      Function.Surjective G := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro pcs G hSys hd_eq
      let W : Submodule ℝ R3 := linealitySub (pcs.map Prod.fst)
      have hfr_W_le : Module.finrank ℝ W ≤ 3 := by
        have h := Submodule.finrank_le W
        omega
      by_cases hfr3 : Module.finrank ℝ W = 3
      · have hW_top : W = ⊤ :=
          Submodule.eq_of_le_of_finrank_eq le_top (hfr3.trans hfr_top.symm)
        obtain ⟨hPart, hZeroRhs, _, hInjG, hEqOn, _⟩ := hSys
        have h0_univ : (0 : R3) ∈ (Set.univ : Set R3) := Set.mem_univ 0
        rw [hPart.2.2] at h0_univ
        rcases h0_univ with ⟨K₀, hK₀, _⟩
        rcases List.mem_map.mp hK₀ with ⟨kl₀, hkl₀, rfl⟩
        have hUniv : polyCellSet kl₀.1 = Set.univ := by
          ext v
          simp only [polyCellSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          intro p hp
          have hvW : v ∈ W := by rw [hW_top]; trivial
          have hv0 : inner ℝ p.1 v = 0 := hvW kl₀.1 hK₀ p hp
          rw [hv0, hZeroRhs kl₀ hkl₀ p hp]
        have hG_eq : G = ⇑kl₀.2 := by
          funext v
          exact hEqOn kl₀ hkl₀ (by rw [hUniv]; trivial)
        rw [hG_eq]
        exact LinearMap.surjective_of_injective (hG_eq ▸ hInjG)
      · by_cases hfr2 : Module.finrank ℝ W = 2
        · exact hRank2Surj pcs G hSys hfr2
        · have hfr_le1 : Module.finrank ℝ W ≤ 1 := by omega
          obtain ⟨hPart, hZeroRhs, hContG, hInjG, hEqOn, ⟨m, hm_pos, hCoerc⟩⟩ := hSys
          have h0_univ : (0 : R3) ∈ (Set.univ : Set R3) := Set.mem_univ 0
          rw [hPart.2.2] at h0_univ
          rcases h0_univ with ⟨K₀, hK₀, _⟩
          rcases List.mem_map.mp hK₀ with ⟨kl₀, hkl₀, rfl⟩
          have hG_on_W : ∀ w ∈ W, G w = kl₀.2 w := by
            intro w hw
            apply hEqOn kl₀ hkl₀
            intro p hp
            rw [hw kl₀.1 hK₀ p hp, hZeroRhs kl₀ hkl₀ p hp]
          let P : Submodule ℝ R3 := W.map kl₀.2
          have hfr_P : Module.finrank ℝ P ≤ 1 :=
            le_trans (Submodule.finrank_map_le kl₀.2 W) hfr_le1
          have hP_sub_range : (P : Set R3) ⊆ Set.range G := by
            rintro y ⟨w, hw, rfl⟩
            exact ⟨w, hG_on_W w hw⟩
          have hGv_mem_P : ∀ v : R3, G v ∈ P ↔ v ∈ W := by
            intro v
            constructor
            · rintro ⟨w, hw, hLw⟩
              have hGw : G w = G v := (hG_on_W w hw).trans hLw
              exact (hInjG hGw) ▸ hw
            · intro hv
              exact ⟨v, hv, (hG_on_W v hv).symm⟩

          have hRelocInt : ∀ v₁ : R3, v₁ ∉ W → G v₁ ∈ interior (Set.range G) := by
            intro v₁ hv₁_not
            have hAff_cones : ∀ K ∈ pcs.map Prod.fst,
                ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn G A (polyCellSet K) := by
              intro K hK
              rcases List.mem_map.mp hK with ⟨kl, hkl, rfl⟩
              exact ⟨kl.2.toAffineMap, hEqOn kl hkl⟩
            obtain ⟨pcs₁, G₁, r₁, hr₁_pos, _, hSys₁, hLoc₁, hProv₁⟩ :=
              hConeLoc Set.univ (pcs.map Prod.fst) G Set.univ v₁
                hContG.continuousOn hPart hAff_cones hInjG.injOn
                isOpen_univ (by simp) (Set.mem_univ v₁)
            let W₁ : Submodule ℝ R3 := linealitySub (pcs₁.map Prod.fst)
            have hW_le_W₁ : W ≤ W₁ := by
              intro w hw K₁ hK₁ p hp
              rcases List.mem_map.mp hK₁ with ⟨kl₁, hkl₁, rfl⟩
              obtain ⟨_, K, hK, c, hpc_K, _⟩ := hProv₁ kl₁ hkl₁ p hp
              exact hw K hK (p.1, c) hpc_K
            have hv₁_in_W₁ : v₁ ∈ W₁ := by
              intro K₁ hK₁ p hp
              rcases List.mem_map.mp hK₁ with ⟨kl₁, hkl₁, rfl⟩
              obtain ⟨_, K, hK, c, hpc_K, hpv₁⟩ := hProv₁ kl₁ hkl₁ p hp
              rcases List.mem_map.mp hK with ⟨kl, hkl, rfl⟩
              have hc0 : c = 0 := hZeroRhs kl hkl (p.1, c) hpc_K
              exact hpv₁.trans hc0
            have hW_lt_W₁ : W < W₁ :=
              lt_of_le_of_ne hW_le_W₁ (fun hEq => hv₁_not (hEq ▸ hv₁_in_W₁))
            have hfr_lt : Module.finrank ℝ W < Module.finrank ℝ W₁ :=
              Submodule.finrank_lt_finrank_of_lt hW_lt_W₁
            have hfr_W₁_le : Module.finrank ℝ W₁ ≤ 3 := by
              have h := Submodule.finrank_le W₁
              omega
            have hd₁_lt : 3 - Module.finrank ℝ W₁ < d := by
              change 3 - Module.finrank ℝ W = d at hd_eq
              omega
            have hSurj₁ : Function.Surjective G₁ :=
              ih (3 - Module.finrank ℝ W₁) hd₁_lt pcs₁ G₁ hSys₁ rfl
            obtain ⟨m₁, hm₁_pos, hCoerc₁⟩ := hSys₁.2.2.2.2.2
            have hrad₁ : 0 < m₁ * r₁ := mul_pos hm₁_pos hr₁_pos
            refine interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self hrad₁)
            intro z hz
            have hz_norm : ‖z - G v₁‖ < m₁ * r₁ := by
              simpa [Metric.mem_ball, dist_eq_norm] using hz
            obtain ⟨u, hu_eq⟩ := hSurj₁ (z - G v₁)
            have hu_ball : u ∈ Metric.closedBall (0 : R3) r₁ := by
              rw [Metric.mem_closedBall, dist_zero_right]
              have hmu : m₁ * ‖u‖ < m₁ * r₁ := by
                calc m₁ * ‖u‖ ≤ ‖G₁ u‖ := hCoerc₁ u
                  _ = ‖z - G v₁‖ := by rw [hu_eq]
                  _ < m₁ * r₁ := hz_norm
              nlinarith
            refine ⟨v₁ + u, ?_⟩
            rw [hLoc₁ u hu_ball, hu_eq, add_sub_cancel]

          let Y : Set R3 := (P : Set R3)ᶜ
          let O_in : Set R3 := interior (Set.range G)
          let O_out : Set R3 := (Set.range G)ᶜ
          have hOpen_in : IsOpen O_in := isOpen_interior
          have hOpen_out : IsOpen O_out := hCoercOpenCompl G m hContG hm_pos hCoerc
          have hDisj_O : Disjoint O_in O_out := by
            rw [Set.disjoint_left]
            intro y hy_in hy_out
            exact hy_out (interior_subset hy_in)
          have hPre_Y : IsPreconnected Y := hCodim2Conn P hfr_P
          have hY_union : Y ⊆ O_in ∪ O_out := by
            intro y hy
            by_cases hr : y ∈ Set.range G
            · rcases hr with ⟨v₁, rfl⟩
              have hv₁_not : v₁ ∉ W := fun hv => hy ((hGv_mem_P v₁).mpr hv)
              exact Or.inl (hRelocInt v₁ hv₁_not)
            · exact Or.inr hr
          have hex_v₁ : ∃ v₁ : R3, v₁ ∉ W := by
            by_contra! hall
            have htop : W = ⊤ := eq_top_iff.mpr fun v _ => hall v
            rw [htop, hfr_top] at hfr_le1
            omega
          rcases hex_v₁ with ⟨v₁, hv₁_not⟩
          have hY_inter : (Y ∩ O_in).Nonempty :=
            ⟨G v₁, fun hp => hv₁_not ((hGv_mem_P v₁).mp hp), hRelocInt v₁ hv₁_not⟩
          have hY_sub_in : Y ⊆ O_in :=
            hPre_Y.subset_left_of_subset_union hOpen_in hOpen_out hDisj_O hY_union hY_inter
          intro y
          show y ∈ Set.range G
          by_cases hyP : y ∈ P
          · exact hP_sub_range hyP
          · exact interior_subset (hY_sub_in hyP)

  
  have hConj1 : ∀ (H_X : PolyCell3) (n : ℕ) (F : R3 → (Fin n → ℝ))
      (pieces : List (PolyCell3 × (R3 →ᵃ[ℝ] (Fin n → ℝ)))),
      let X := polyCellSet H_X
      (interior X).Nonempty →
      ContinuousOn F X →
      (∀ x ∈ X, ∃ p ∈ pieces, x ∈ polyCellSet p.1) →
      (∀ p ∈ pieces, Set.EqOn F p.2 (X ∩ polyCellSet p.1)) →
      IsZHChartPAOn X F := by
    intro H_X n F pieces X hIntX hCont hCov hEq
    obtain ⟨cells, hPart, hSub⟩ := hPolyRef H_X (pieces.map Prod.fst) hIntX
      (fun x hx => by obtain ⟨p, hp, hxp⟩ := hCov x hx; exact ⟨p.1, List.mem_map_of_mem hp, hxp⟩)
    refine ⟨hCont, cells, hPart, fun K hK => ?_⟩
    obtain ⟨H_i, hHi_mem, hSubK⟩ := hSub K hK
    rcases List.mem_map.mp hHi_mem with ⟨p, hp, rfl⟩
    exact ⟨p.2, (hEq p hp).mono hSubK⟩

  have hConj2 : ∀ (H_X : PolyCell3) (F : R3 → R3)
      (pieces : List (PolyCell3 × (R3 →ᵃ[ℝ] R3))),
      let X := polyCellSet H_X
      (interior X).Nonempty →
      ContinuousOn F X →
      (∀ x ∈ X, ∃ p ∈ pieces, x ∈ polyCellSet p.1) →
      (∀ p ∈ pieces, Set.EqOn F p.2 (X ∩ polyCellSet p.1)) →
      IsPiecewiseAffineMapOn X F := by
    intro H_X F pieces X hIntX hCont hCov hEq
    obtain ⟨cells, hPart, hSub⟩ := hPolyRef H_X (pieces.map Prod.fst) hIntX
      (fun x hx => by obtain ⟨p, hp, hxp⟩ := hCov x hx; exact ⟨p.1, List.mem_map_of_mem hp, hxp⟩)
    refine ⟨hCont, cells, hPart, fun K hK => ?_⟩
    obtain ⟨H_i, hHi_mem, hSubK⟩ := hSub K hK
    rcases List.mem_map.mp hHi_mem with ⟨p, hp, rfl⟩
    exact ⟨p.2, (hEq p hp).mono hSubK⟩

  have hConj3 : ∀ (H_X : PolyCell3) (F : R3 → R3),
      let X := polyCellSet H_X
      (interior X).Nonempty →
      IsPiecewiseAffineMapOn X F →
      Set.InjOn F X →
      ∀ O : Set R3, IsOpen O → O ⊆ interior X → IsOpen (F '' O) := by
    intro H_X F X _ ⟨hCont, cells, hPart, hAff⟩ hInj O hOpenO hSubO
    rw [Metric.isOpen_iff]
    rintro y₀ ⟨x₀, hx₀O, rfl⟩
    obtain ⟨pcs, G, r, hr_pos, hBallO, hSys, hLoc, _⟩ :=
      hConeLoc X cells F O x₀ hCont hPart hAff hInj hOpenO hSubO hx₀O
    have hSurjG : Function.Surjective G :=
      hConeSurjAux (3 - Module.finrank ℝ (linealitySub (pcs.map Prod.fst))) pcs G hSys rfl
    obtain ⟨m, hm_pos, hCoerc⟩ := hSys.2.2.2.2.2
    refine ⟨m * r, mul_pos hm_pos hr_pos, ?_⟩
    intro z hz
    have hz_norm : ‖z - F x₀‖ < m * r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    obtain ⟨v, hv_eq⟩ := hSurjG (z - F x₀)
    have hv_ball : v ∈ Metric.closedBall (0 : R3) r := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hmv : m * ‖v‖ < m * r := by
        calc m * ‖v‖ ≤ ‖G v‖ := hCoerc v
          _ = ‖z - F x₀‖ := by rw [hv_eq]
          _ < m * r := hz_norm
      nlinarith
    have hxv_O : x₀ + v ∈ O := by
      apply hBallO
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      simpa [Metric.mem_closedBall] using hv_ball
    refine ⟨x₀ + v, hxv_O, ?_⟩
    rw [hLoc v hv_ball, hv_eq, add_sub_cancel]

  
  refine ⟨hConj1, hConj2, hConj3, ?_⟩
  intro N H_X E X hStarN _ ⟨hCont_E, cells_E, hPart_E, hAff_E⟩ hInj_E hMaps_E O hOpenO hSubO
  have hO_sub_X : O ⊆ X := hSubO.trans interior_subset
  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  have hInner_e0 : ∀ x : R3, inner ℝ e₀ x = x 0 := by
    intro x; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [e₀, BraidClosure.mkR3]
  have hInner_e1 : ∀ x : R3, inner ℝ e₁ x = x 1 := by
    intro x; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [e₁, BraidClosure.mkR3]
  have hInner_e2 : ∀ x : R3, inner ℝ e₂ x = x 2 := by
    intro x; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [e₂, BraidClosure.mkR3]

  have hLocalOpen : ∀ x₀ ∈ O, ∃ V : Set (Fin N.n → ℝ),
      IsOpen V ∧ E x₀ ∈ V ∧ V ∩ N.carrier ⊆ E '' O := by
    intro x₀ hx₀O
    have hx₀X : x₀ ∈ X := hO_sub_X hx₀O
    have hw₀_carr : E x₀ ∈ N.carrier := hMaps_E hx₀X
    have hex_v₀ : ∃ v₀ : Fin N.n, 0 < E x₀ v₀ := by
      rcases hw₀_carr with ⟨t, _, hw_nonneg, hw_sum, _⟩
      by_contra! hall
      have hzero : ∀ i : Fin N.n, E x₀ i = 0 := fun i => le_antisymm (hall i) (hw_nonneg i)
      have : (∑ i : Fin N.n, E x₀ i) = 0 := Finset.sum_eq_zero fun i _ => hzero i
      linarith
    rcases hex_v₀ with ⟨v₀, hv₀_pos⟩
    have hMemClosedStar : ∀ w ∈ N.carrier, 0 < w v₀ → w ∈ N.closedStar v₀ := by
      rintro w ⟨t, ht, hw_nonneg, hw_sum, hw_supp⟩ hw_pos
      have hv₀_in : v₀ ∈ zhTetFinset t := by
        by_contra hnot
        have h0 := hw_supp v₀ hnot
        linarith
      exact ⟨t, ht, hv₀_in, hw_nonneg, hw_sum, hw_supp⟩

    obtain ⟨starPos, _, hInj_star, _, _⟩ := hStarN.2 v₀
    let L_star : (Fin N.n → ℝ) →ₗ[ℝ] R3 := {
      toFun := fun w => ∑ i : Fin N.n, w i • starPos i
      map_add' := fun a b => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]
    }
    have hCont_Lstar : Continuous L_star :=
      continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).smul continuous_const

    obtain ⟨δ₁, hδ₁_pos, hBall_δ₁⟩ := Metric.isOpen_iff.mp hOpenO x₀ hx₀O
    have hCont_Ev₀ : ContinuousOn (fun x => E x v₀) X :=
      (continuous_apply v₀).comp_continuousOn hCont_E
    obtain ⟨δ₂, hδ₂_pos, hBall_δ₂⟩ :=
      Metric.continuousOn_iff.mp hCont_Ev₀ x₀ hx₀X (E x₀ v₀ / 2) (by linarith)

    let δ : ℝ := min δ₁ δ₂ / 4
    have hδ_pos : 0 < δ := div_pos (lt_min hδ₁_pos hδ₂_pos) (by norm_num)
    let H_Q : PolyCell3 :=
      [(e₀, x₀ 0 + δ), (-e₀, -x₀ 0 + δ),
       (e₁, x₀ 1 + δ), (-e₁, -x₀ 1 + δ),
       (e₂, x₀ 2 + δ), (-e₂, -x₀ 2 + δ)]
    let X_Q : Set R3 := polyCellSet H_Q
    have hXQ_iff : ∀ x : R3, x ∈ X_Q ↔ ∀ i : Fin 3, |x i - x₀ i| ≤ δ := by
      intro x
      constructor
      · intro hx i
        fin_cases i
        · change |x 0 - x₀ 0| ≤ δ
          have h1 : inner ℝ e₀ x ≤ x₀ 0 + δ := hx (e₀, x₀ 0 + δ) (by simp [H_Q])
          have h2 : inner ℝ (-e₀) x ≤ -x₀ 0 + δ := hx (-e₀, -x₀ 0 + δ) (by simp [H_Q])
          rw [hInner_e0] at h1
          rw [inner_neg_left, hInner_e0] at h2
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · change |x 1 - x₀ 1| ≤ δ
          have h1 : inner ℝ e₁ x ≤ x₀ 1 + δ := hx (e₁, x₀ 1 + δ) (by simp [H_Q])
          have h2 : inner ℝ (-e₁) x ≤ -x₀ 1 + δ := hx (-e₁, -x₀ 1 + δ) (by simp [H_Q])
          rw [hInner_e1] at h1
          rw [inner_neg_left, hInner_e1] at h2
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · change |x 2 - x₀ 2| ≤ δ
          have h1 : inner ℝ e₂ x ≤ x₀ 2 + δ := hx (e₂, x₀ 2 + δ) (by simp [H_Q])
          have h2 : inner ℝ (-e₂) x ≤ -x₀ 2 + δ := hx (-e₂, -x₀ 2 + δ) (by simp [H_Q])
          rw [hInner_e2] at h1
          rw [inner_neg_left, hInner_e2] at h2
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      · intro hx p hp
        have h0 := abs_le.mp (hx 0)
        have h1 := abs_le.mp (hx 1)
        have h2 := abs_le.mp (hx 2)
        simp only [H_Q, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hInner_e0]; linarith
        · rw [inner_neg_left, hInner_e0]; linarith
        · rw [hInner_e1]; linarith
        · rw [inner_neg_left, hInner_e1]; linarith
        · rw [hInner_e2]; linarith
        · rw [inner_neg_left, hInner_e2]; linarith

    let O_Q : Set R3 := Metric.ball x₀ (δ / 2)
    have hOQ_sub_int : O_Q ⊆ interior X_Q := by
      refine interior_maximal ?_ Metric.isOpen_ball
      intro x hx
      have hx_norm : ‖x - x₀‖ < δ / 2 := by simpa [O_Q, Metric.mem_ball, dist_eq_norm] using hx
      rw [hXQ_iff]
      intro i
      have hcoord : |(x - x₀) i| ≤ ‖x - x₀‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x - x₀) i
      have hcoord' : |x i - x₀ i| ≤ ‖x - x₀‖ := by simpa [PiLp.sub_apply] using hcoord
      linarith
    have hInt_XQ : (interior X_Q).Nonempty :=
      ⟨x₀, hOQ_sub_int (Metric.mem_ball_self (by linarith))⟩

    have hXQ_ball : ∀ x ∈ X_Q, dist x x₀ < min δ₁ δ₂ := by
      intro x hx
      have hcoords := (hXQ_iff x).mp hx
      have hsq : ∀ i : Fin 3, |x i - x₀ i| ^ 2 ≤ δ ^ 2 := by
        intro i; have hi := hcoords i; nlinarith [abs_nonneg (x i - x₀ i)]
      have hnorm_sq : ‖x - x₀‖ ^ 2 = ∑ i : Fin 3, ‖(x - x₀).ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (x - x₀)
      rw [Fin.sum_univ_three] at hnorm_sq
      have h0 : ‖(x - x₀).ofLp 0‖ ^ 2 = |x 0 - x₀ 0| ^ 2 := by simp [Real.norm_eq_abs]
      have h1 : ‖(x - x₀).ofLp 1‖ ^ 2 = |x 1 - x₀ 1| ^ 2 := by simp [Real.norm_eq_abs]
      have h2 : ‖(x - x₀).ofLp 2‖ ^ 2 = |x 2 - x₀ 2| ^ 2 := by simp [Real.norm_eq_abs]
      have hlt4 : ‖x - x₀‖ < 4 * δ := by
        nlinarith [hsq 0, hsq 1, hsq 2, norm_nonneg (x - x₀)]
      have h4eq : 4 * δ = min δ₁ δ₂ := by dsimp only [δ]; ring
      rw [dist_eq_norm, ← h4eq]
      exact hlt4

    have hXQ_sub_O : X_Q ⊆ O := fun x hx =>
      hBall_δ₁ (lt_of_lt_of_le (hXQ_ball x hx) (min_le_left _ _))
    have hXQ_sub_X : X_Q ⊆ X := hXQ_sub_O.trans hO_sub_X
    have hXQ_star : ∀ x ∈ X_Q, E x ∈ N.closedStar v₀ := by
      intro x hx
      have hd₂ : dist x x₀ < δ₂ := lt_of_lt_of_le (hXQ_ball x hx) (min_le_right _ _)
      have hclose := hBall_δ₂ x (hXQ_sub_X hx) hd₂
      rw [Real.dist_eq] at hclose
      have hpos : 0 < E x v₀ := by linarith [(abs_lt.mp hclose).1]
      exact hMemClosedStar (E x) (hMaps_E (hXQ_sub_X hx)) hpos

    let F_star : R3 → R3 := L_star ∘ E
    let affE : PolyCell3 → (R3 →ᵃ[ℝ] (Fin N.n → ℝ)) := fun H =>
      if h : H ∈ cells_E then Classical.choose (hAff_E H h) else AffineMap.const ℝ R3 0
    let pieces_Q : List (PolyCell3 × (R3 →ᵃ[ℝ] R3)) :=
      cells_E.map (fun H => (H, L_star.toAffineMap.comp (affE H)))
    have hPA_Fstar : IsPiecewiseAffineMapOn X_Q F_star := by
      refine hConj2 H_Q F_star pieces_Q hInt_XQ
        (hCont_Lstar.comp_continuousOn (hCont_E.mono hXQ_sub_X)) ?_ ?_
      · intro x hx
        have hxX : x ∈ X := hXQ_sub_X hx
        rw [hPart_E.2.2] at hxX
        rcases hxX with ⟨H, hH, hxH⟩
        exact ⟨(H, L_star.toAffineMap.comp (affE H)), List.mem_map_of_mem hH, hxH⟩
      · intro p hp x hx
        rcases List.mem_map.mp hp with ⟨H, hH, rfl⟩
        have hEqH : E x = affE H x := by
          dsimp only [affE]
          simp only [hH, ↓reduceDIte]
          exact Classical.choose_spec (hAff_E H hH) hx.2
        change L_star (E x) = L_star (affE H x)
        rw [hEqH]
    have hInj_Fstar : Set.InjOn F_star X_Q := by
      intro x₁ hx₁ x₂ hx₂ hEq
      have hE_eq : E x₁ = E x₂ := hInj_star (hXQ_star x₁ hx₁) (hXQ_star x₂ hx₂) hEq
      exact hInj_E (hXQ_sub_X hx₁) (hXQ_sub_X hx₂) hE_eq
    have hOpen_ImgQ : IsOpen (F_star '' O_Q) :=
      hConj3 H_Q F_star hInt_XQ hPA_Fstar hInj_Fstar O_Q Metric.isOpen_ball hOQ_sub_int

    let V : Set (Fin N.n → ℝ) := {w : Fin N.n → ℝ | 0 < w v₀} ∩ L_star ⁻¹' (F_star '' O_Q)
    refine ⟨V, ?_, ?_, ?_⟩
    · exact (isOpen_lt continuous_const (continuous_apply v₀)).inter
        (hOpen_ImgQ.preimage hCont_Lstar)
    · exact ⟨hv₀_pos, Set.mem_image_of_mem F_star (Metric.mem_ball_self (by linarith))⟩
    · rintro w ⟨⟨hw_pos, ⟨x, hx_OQ, hFx_eq⟩⟩, hw_carr⟩
      have hw_star : w ∈ N.closedStar v₀ := hMemClosedStar w hw_carr hw_pos
      have hx_XQ : x ∈ X_Q := interior_subset (hOQ_sub_int hx_OQ)
      have hEx_star : E x ∈ N.closedStar v₀ := hXQ_star x hx_XQ
      have hEx_eq : E x = w := hInj_star hEx_star hw_star hFx_eq
      exact ⟨x, hXQ_sub_O hx_XQ, hEx_eq⟩

  let V_of : (x₀ : R3) → x₀ ∈ O → Set (Fin N.n → ℝ) :=
    fun x₀ hx₀ => Classical.choose (hLocalOpen x₀ hx₀)
  have hV_spec : ∀ (x₀ : R3) (hx₀ : x₀ ∈ O),
      IsOpen (V_of x₀ hx₀) ∧ E x₀ ∈ V_of x₀ hx₀ ∧ V_of x₀ hx₀ ∩ N.carrier ⊆ E '' O :=
    fun x₀ hx₀ => Classical.choose_spec (hLocalOpen x₀ hx₀)
  refine ⟨⋃ (x₀ : R3) (hx₀ : x₀ ∈ O), V_of x₀ hx₀,
    isOpen_iUnion (fun x₀ => isOpen_iUnion (fun hx₀ => (hV_spec x₀ hx₀).1)), ?_⟩
  ext w
  constructor
  · rintro ⟨hw_union, hw_carr⟩
    rcases Set.mem_iUnion₂.mp hw_union with ⟨x₀, hx₀, hw_V⟩
    exact (hV_spec x₀ hx₀).2.2 ⟨hw_V, hw_carr⟩
  · rintro ⟨x₀, hx₀, rfl⟩
    exact ⟨Set.mem_iUnion₂.mpr ⟨x₀, hx₀, (hV_spec x₀ hx₀).2.1⟩, hMaps_E (hO_sub_X hx₀)⟩


theorem ssbccp_trapezoid_rim_plug_and_lid_paths : SSBCCP3DPAEngineSpec →
    ∀ (N : ZHCombMan3)
      (B_in B_out : Set (Fin N.n → ℝ))
      (m : ℕ)
      (S_fam : Fin m → PBTCCombSurf2)
      (ι_fam : (j : Fin m) → Fin (S_fam j).n → Fin N.n)
      (bic_fam : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N.n → ℝ))
      (U_in U_out U_pos U_neg : Set (Fin N.n → ℝ))
      (u_N : Fin N.n → ℝ)
      (c_in c_out : ℝ)
      (j_a : Fin m)
      (E_N : R3 → (Fin N.n → ℝ)),
      IsPECSStarAffineMan3 N →
      IsPECSSepBicollaredSurf N B_in B_out m S_fam ι_fam bic_fam U_in U_out →
      (∀ j : Fin m, ∀ q ∈ (S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2,
        pecsLinEval u_N (bic_fam j q) ∈ Set.Ioo c_in c_out) →
      ((U_pos = U_out ∧ U_neg = U_in) ∨ (U_pos = U_in ∧ U_neg = U_out)) →
      (∀ u ∈ (S_fam j_a).carrier,
        (∀ s ∈ Set.Ico (-2 : ℝ) 0, bic_fam j_a (u, s) ∈ U_neg) ∧
        (∀ s ∈ Set.Ioc (0 : ℝ) 2, bic_fam j_a (u, s) ∈ U_pos)) →
      IsSSBCValidPAHandle N m S_fam bic_fam u_N c_in c_out j_a E_N →
      SSBCCPPlugInterface N m S_fam ι_fam bic_fam U_pos U_neg u_N c_in c_out j_a E_N :=
by
  classical
  intro hEng N B_in B_out m S_fam ι_fam bic_fam U_in U_out U_pos U_neg u_N c_in c_out j_a E_N
    hStarN hSep hBic_u hU_pair hSides_ja hHandle

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hMkR3_coord : ∀ a b c : ℝ,
      (BraidClosure.mkR3 a b c) 0 = a ∧ (BraidClosure.mkR3 a b c) 1 = b ∧ (BraidClosure.mkR3 a b c) 2 = c :=
    fun a b c => ⟨by simp [BraidClosure.mkR3], by simp [BraidClosure.mkR3], by simp [BraidClosure.mkR3]⟩
  have hInnerMk : ∀ (a b c : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 a b c) x = a * x 0 + b * x 1 + c * x 2 := by
    intro a b c x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring
  have hR3_decomp : ∀ x : R3,
      x = x 0 • BraidClosure.mkR3 1 0 0 + x 1 • BraidClosure.mkR3 0 1 0 + x 2 • BraidClosure.mkR3 0 0 1 := by
    intro x; ext i; fin_cases i <;> simp [BraidClosure.mkR3]

  have hPoly_append : ∀ (H₁ H₂ : PolyCell3) (x : R3),
      x ∈ polyCellSet (H₁ ++ H₂) ↔ x ∈ polyCellSet H₁ ∧ x ∈ polyCellSet H₂ := by
    intro H₁ H₂ x
    simp only [polyCellSet, Set.mem_setOf_eq, List.mem_append]
    exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
      fun ⟨h1, h2⟩ p hp => hp.elim (h1 p) (h2 p)⟩
  have hClosed_poly : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    have hEq : polyCellSet H = ⋂ p ∈ H, {x : R3 | inner ℝ p.1 x ≤ p.2} := by
      ext x; simp [polyCellSet]
    rw [hEq]
    exact isClosed_biInter fun p _ => isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hBoxCell_eq : ∀ (a b : ℝ) (x : R3),
      x ∈ polyCellSet (ssbccpBoxCell a b) ↔ max (|x 0|) (|x 1|) ≤ a ∧ |x 2| ≤ b := by
    intro a b x
    simp only [ssbccpBoxCell, polyCellSet, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, hInnerMk]
    constructor
    · rintro ⟨h0p, h0n, h1p, h1n, h2p, h2n⟩
      exact ⟨max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
        (abs_le.mpr ⟨by linarith, by linarith⟩), abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · rintro ⟨hxy, hz⟩
      rcases abs_le.mp (le_trans (le_max_left _ _) hxy) with ⟨h0a, h0b⟩
      rcases abs_le.mp (le_trans (le_max_right _ _) hxy) with ⟨h1a, h1b⟩
      rcases abs_le.mp hz with ⟨h2a, h2b⟩
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hBox21_set : polyCellSet (ssbccpBoxCell 2 1) = ssbcPlugBox := by
    ext x; exact hBoxCell_eq 2 1 x
  have hBox11_set : polyCellSet (ssbccpBoxCell 1 1) = closedCube3 1 := by
    ext x
    rw [hBoxCell_eq 1 1 x]
    simp only [closedCube3, Set.mem_setOf_eq, max_le_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2⟩ i; fin_cases i <;> assumption
    · intro h; exact ⟨⟨h 0, h 1⟩, h 2⟩
  have hInt_plug : (interior (polyCellSet (ssbccpBoxCell 2 1))).Nonempty := by
    rw [hBox21_set]
    refine ⟨0, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨1 / 2, by norm_num, ?_⟩)⟩
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hc : ∀ i : Fin 3, |y i| < 1 / 2 := fun i =>
      lt_of_le_of_lt (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i) hy
    exact ⟨max_le (by linarith [hc 0]) (by linarith [hc 1]), by linarith [hc 2]⟩

  
  
  
  have hRimSpec :
      (∀ r ∈ Set.Icc (1 : ℝ) 2, ∀ q : ℝ × ℝ, max (|q.1|) (|q.2|) = 1 →
        max (|(ssbccpISym2D r q).1|) (|(ssbccpISym2D r q).2|) = r ∧
        ssbccpRhoSym2D (ssbccpISym2D r q).1 (ssbccpISym2D r q).2 = q ∧
        (r = 1 → ssbccpISym2D r q = q)) ∧
      (∀ x₀ x₁ : ℝ, 1 ≤ max (|x₀|) (|x₁|) → max (|x₀|) (|x₁|) ≤ 2 →
        let r := max (|x₀|) (|x₁|)
        let q := ssbccpRhoSym2D x₀ x₁
        max (|q.1|) (|q.2|) = 1 ∧ ssbccpISym2D r q = (x₀, x₁)) ∧
      ContinuousOn
        (fun x : R3 =>
          BraidClosure.mkR3 (ssbccpRhoSym2D (x 0) (x 1)).1 (ssbccpRhoSym2D (x 0) (x 1)).2 (x 2))
        {x ∈ ssbcPlugBox | 1 ≤ max (|x 0|) (|x 1|)} ∧
      (∃ pieces_ann : List (PolyCell3 × (R3 →ᵃ[ℝ] R3) × (R3 →ᵃ[ℝ] ℝ)),
        (∀ x ∈ ssbcPlugBox, 1 ≤ max (|x 0|) (|x 1|) → ∃ p ∈ pieces_ann, x ∈ polyCellSet p.1) ∧
        (∀ p ∈ pieces_ann, ∀ x ∈ polyCellSet p.1,
          x ∈ ssbcPlugBox ∧
          1 ≤ max (|x 0|) (|x 1|) ∧
          p.2.1 x = BraidClosure.mkR3 (ssbccpRhoSym2D (x 0) (x 1)).1 (ssbccpRhoSym2D (x 0) (x 1)).2 (x 2) ∧
          p.2.1 x ∈ ssbcRimCube ∧
          p.2.2 x = 3 - 2 * max (|x 0|) (|x 1|) ∧
          p.2.2 x ∈ Set.Icc (-1 : ℝ) 1)) := by
    let mkAff3 : (R3 →ᵃ[ℝ] ℝ) → (R3 →ᵃ[ℝ] ℝ) → (R3 →ᵃ[ℝ] ℝ) → (R3 →ᵃ[ℝ] R3) :=
      fun f0 f1 f2 => {
        toFun := fun x => BraidClosure.mkR3 (f0 x) (f1 x) (f2 x)
        linear := {
          toFun := fun v => BraidClosure.mkR3 (f0.linear v) (f1.linear v) (f2.linear v)
          map_add' := fun u v => by ext i; fin_cases i <;> simp [BraidClosure.mkR3]
          map_smul' := fun r v => by ext i; fin_cases i <;> simp [BraidClosure.mkR3]
        }
        map_vadd' := fun p v => by
          have hv0 : f0 (v + p) = f0.linear v + f0 p := by simpa [vadd_eq_add] using f0.map_vadd p v
          have hv1 : f1 (v + p) = f1.linear v + f1 p := by simpa [vadd_eq_add] using f1.map_vadd p v
          have hv2 : f2 (v + p) = f2.linear v + f2 p := by simpa [vadd_eq_add] using f2.map_vadd p v
          ext i; fin_cases i <;> simp [BraidClosure.mkR3, hv0, hv1, hv2]
      }
    have hMkAff3_val : ∀ (f0 f1 f2 : R3 →ᵃ[ℝ] ℝ) (x : R3),
        mkAff3 f0 f1 f2 x = BraidClosure.mkR3 (f0 x) (f1 x) (f2 x) := fun _ _ _ _ => rfl
    let coordAff : Fin 3 → (R3 →ᵃ[ℝ] ℝ) := fun i => {
      toFun := fun x => x i
      linear := { toFun := fun v => v i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      map_vadd' := fun _ _ => rfl
    }
    have hCoordAff_val : ∀ (i : Fin 3) (x : R3), coordAff i x = x i := fun _ _ => rfl
    have hAff_add : ∀ (f g : R3 →ᵃ[ℝ] ℝ) (x : R3), (f + g) x = f x + g x := fun _ _ _ => rfl
    have hAff_sub : ∀ (f g : R3 →ᵃ[ℝ] ℝ) (x : R3), (f - g) x = f x - g x := fun _ _ _ => rfl
    have hAff_neg : ∀ (f : R3 →ᵃ[ℝ] ℝ) (x : R3), (-f) x = -(f x) := fun _ _ => rfl
    have hAff_smul : ∀ (c : ℝ) (f : R3 →ᵃ[ℝ] ℝ) (x : R3), (c • f) x = c * f x := fun _ _ _ => rfl
    let halfspaceLe : (R3 →ᵃ[ℝ] ℝ) → ℝ → R3 × ℝ := fun f c =>
      (BraidClosure.mkR3 (f.linear (BraidClosure.mkR3 1 0 0))
                         (f.linear (BraidClosure.mkR3 0 1 0))
                         (f.linear (BraidClosure.mkR3 0 0 1)), c - f 0)
    have hHalf_iff : ∀ (f : R3 →ᵃ[ℝ] ℝ) (c : ℝ) (x : R3),
        inner ℝ (halfspaceLe f c).1 x ≤ (halfspaceLe f c).2 ↔ f x ≤ c := by
      intro f c x
      have hfx : f x = f.linear x + f 0 := by simpa [vadd_eq_add] using f.map_vadd 0 x
      have hlin : f.linear x = x 0 * f.linear (BraidClosure.mkR3 1 0 0) +
          x 1 * f.linear (BraidClosure.mkR3 0 1 0) +
          x 2 * f.linear (BraidClosure.mkR3 0 0 1) := by
        conv_lhs => rw [hR3_decomp x]
        simp [map_add, map_smul, smul_eq_mul]
      dsimp only [halfspaceLe]
      rw [hInnerMk, hfx, hlin]
      constructor <;> intro h <;> linarith

    have hYSym_bounds : ∀ (r u : ℝ), 1 ≤ r → r ≤ 2 → |u| ≤ 1 →
        |ssbccpYSym r u| ≤ r ∧ (u < 1 → ssbccpYSym r u < r) ∧ (-1 < u → -r < ssbccpYSym r u) := by
      intro r u hr1 hr2 hu
      rcases abs_le.mp hu with ⟨hu_lo, hu_hi⟩
      unfold ssbccpYSym; split_ifs with hu0
      · have hmin_lo : 0 ≤ min (2 * u) (u + r - 1) := le_min (by linarith) (by linarith)
        have hmin_hi : min (2 * u) (u + r - 1) ≤ r := le_trans (min_le_right _ _) (by linarith)
        exact ⟨abs_le.mpr ⟨by linarith, hmin_hi⟩,
          fun _ => lt_of_le_of_lt (min_le_right _ _) (by linarith), fun _ => by linarith⟩
      · have hmax_hi : max (2 * u) (u - (r - 1)) ≤ 0 := max_le (by linarith) (by linarith)
        have hmax_lo : -r ≤ max (2 * u) (u - (r - 1)) := le_trans (by linarith) (le_max_right _ _)
        exact ⟨abs_le.mpr ⟨hmax_lo, by linarith⟩,
          fun _ => by linarith, fun _ => lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩

    have hYSym_ends : ∀ r : ℝ, 1 ≤ r → r ≤ 2 →
        ssbccpYSym r 1 = r ∧ ssbccpYSym r (-1) = -r ∧ (∀ u : ℝ, ssbccpYSym 1 u = u) := by
      intro r hr1 hr2
      refine ⟨?_, ?_, ?_⟩
      · unfold ssbccpYSym; rw [if_pos (by norm_num), min_eq_right (by linarith)]; ring
      · unfold ssbccpYSym; rw [if_neg (by norm_num), max_eq_right (by linarith)]; ring
      · intro u; unfold ssbccpYSym; split_ifs with h0
        · rw [min_eq_right (by linarith)]; ring
        · rw [max_eq_right (by linarith)]; ring

    have hEta_YSym : ∀ (r u : ℝ), 1 ≤ r → r ≤ 2 → |u| ≤ 1 →
        ssbccpEtaSym r (ssbccpYSym r u) = u := by
      intro r u hr1 hr2 hu
      rcases abs_le.mp hu with ⟨hu_lo, hu_hi⟩
      by_cases hu0 : 0 ≤ u
      · by_cases hmid : u ≤ r - 1
        · have hy : ssbccpYSym r u = 2 * u := by
            simp only [ssbccpYSym, hu0, ↓reduceIte]; exact min_eq_left (by linarith)
          rw [hy]; simp only [ssbccpEtaSym, show (0 : ℝ) ≤ 2 * u by linarith, ↓reduceIte]
          rw [max_eq_left (by linarith)]; ring
        · have hy : ssbccpYSym r u = u + r - 1 := by
            simp only [ssbccpYSym, hu0, ↓reduceIte]; exact min_eq_right (by linarith)
          rw [hy]; simp only [ssbccpEtaSym, show (0 : ℝ) ≤ u + r - 1 by linarith, ↓reduceIte]
          rw [max_eq_right (by linarith)]; ring
      · by_cases hmid : -(r - 1) ≤ u
        · have hy : ssbccpYSym r u = 2 * u := by
            simp only [ssbccpYSym, hu0, ↓reduceIte]; exact max_eq_left (by linarith)
          rw [hy]; simp only [ssbccpEtaSym, show ¬ ((0 : ℝ) ≤ 2 * u) by linarith, ↓reduceIte]
          rw [min_eq_left (by linarith)]; ring
        · have hy : ssbccpYSym r u = u - (r - 1) := by
            simp only [ssbccpYSym, hu0, ↓reduceIte]; exact max_eq_right (by linarith)
          rw [hy]; simp only [ssbccpEtaSym, show ¬ ((0 : ℝ) ≤ u - (r - 1)) by linarith, ↓reduceIte]
          rw [min_eq_right (by linarith)]; ring

    have hEta_bounds : ∀ (r y : ℝ), 1 ≤ r → r ≤ 2 → |y| ≤ r →
        |ssbccpEtaSym r y| ≤ 1 ∧ ssbccpEtaSym r r = 1 ∧ ssbccpEtaSym r (-r) = -1 := by
      intro r y hr1 hr2 hy
      rcases abs_le.mp hy with ⟨hy_lo, hy_hi⟩
      refine ⟨?_, ?_, ?_⟩
      · unfold ssbccpEtaSym; split_ifs with hy0
        · exact abs_le.mpr ⟨le_trans (by linarith) (le_max_left _ _), max_le (by linarith) (by linarith)⟩
        · exact abs_le.mpr ⟨le_min (by linarith) (by linarith), le_trans (min_le_left _ _) (by linarith)⟩
      · simp only [ssbccpEtaSym, show (0 : ℝ) ≤ r by linarith, ↓reduceIte]
        rw [max_eq_right (by linarith)]; ring
      · simp only [ssbccpEtaSym, show ¬ ((0 : ℝ) ≤ -r) by linarith, ↓reduceIte]
        rw [min_eq_right (by linarith)]; ring

    have hYSym_Eta : ∀ (r y : ℝ), 1 ≤ r → r ≤ 2 → |y| ≤ r →
        ssbccpYSym r (ssbccpEtaSym r y) = y := by
      intro r y hr1 hr2 hy
      rcases abs_le.mp hy with ⟨hy_lo, hy_hi⟩
      by_cases hy0 : 0 ≤ y
      · by_cases hmid : y ≤ 2 * (r - 1)
        · have hu : ssbccpEtaSym r y = y / 2 := by
            simp only [ssbccpEtaSym, hy0, ↓reduceIte]; exact max_eq_left (by linarith)
          rw [hu]; simp only [ssbccpYSym, show (0 : ℝ) ≤ y / 2 by linarith, ↓reduceIte]
          rw [min_eq_left (by linarith)]; ring
        · have hu : ssbccpEtaSym r y = y - (r - 1) := by
            simp only [ssbccpEtaSym, hy0, ↓reduceIte]; exact max_eq_right (by linarith)
          rw [hu]; simp only [ssbccpYSym, show (0 : ℝ) ≤ y - (r - 1) by linarith, ↓reduceIte]
          rw [min_eq_right (by linarith)]; ring
      · by_cases hmid : -2 * (r - 1) ≤ y
        · have hu : ssbccpEtaSym r y = y / 2 := by
            simp only [ssbccpEtaSym, hy0, ↓reduceIte]; exact min_eq_left (by linarith)
          rw [hu]; simp only [ssbccpYSym, show ¬ ((0 : ℝ) ≤ y / 2) by linarith, ↓reduceIte]
          rw [max_eq_left (by linarith)]; ring
        · have hu : ssbccpEtaSym r y = y + (r - 1) := by
            simp only [ssbccpEtaSym, hy0, ↓reduceIte]; exact min_eq_right (by linarith)
          rw [hu]; simp only [ssbccpYSym, show ¬ ((0 : ℝ) ≤ y + (r - 1)) by linarith, ↓reduceIte]
          rw [max_eq_right (by linarith)]; ring

    have hISym_fwd : ∀ r ∈ Set.Icc (1 : ℝ) 2, ∀ q : ℝ × ℝ, max (|q.1|) (|q.2|) = 1 →
        max (|(ssbccpISym2D r q).1|) (|(ssbccpISym2D r q).2|) = r ∧
        ssbccpRhoSym2D (ssbccpISym2D r q).1 (ssbccpISym2D r q).2 = q ∧
        (r = 1 → ssbccpISym2D r q = q) := by
      rintro r ⟨hr1, hr2⟩ ⟨q₀, q₁⟩ hq
      dsimp only at hq ⊢
      have hq₀_abs : |q₀| ≤ 1 := hq ▸ le_max_left _ _
      have hq₁_abs : |q₁| ≤ 1 := hq ▸ le_max_right _ _
      have hr_pos : 0 ≤ r := by linarith
      by_cases b1 : q₀ = 1
      · have hxy : ssbccpISym2D r (q₀, q₁) = (r, ssbccpYSym r q₁) := by
          unfold ssbccpISym2D; dsimp only; rw [if_pos b1]
        rw [hxy]; dsimp only
        have hyb := (hYSym_bounds r q₁ hr1 hr2 hq₁_abs).1
        have hmax : max (|r|) (|ssbccpYSym r q₁|) = r := by
          rw [abs_of_nonneg hr_pos]; exact max_eq_left hyb
        refine ⟨hmax, ?_, ?_⟩
        · unfold ssbccpRhoSym2D; dsimp only
          rw [hmax, if_pos rfl, hEta_YSym r q₁ hr1 hr2 hq₁_abs, b1]
        · intro h1; subst h1; rw [b1, (hYSym_ends 1 le_rfl (by norm_num)).2.2 q₁]
      · by_cases b2 : q₁ = 1
        · have hxy : ssbccpISym2D r (q₀, q₁) = (ssbccpYSym r q₀, r) := by
            unfold ssbccpISym2D; dsimp only; rw [if_neg b1, if_pos b2]
          rw [hxy]; dsimp only
          have hq₀_lt1 : q₀ < 1 := lt_of_le_of_ne (abs_le.mp hq₀_abs).2 b1
          have hyb := hYSym_bounds r q₀ hr1 hr2 hq₀_abs
          have hmax : max (|ssbccpYSym r q₀|) (|r|) = r := by
            rw [abs_of_nonneg hr_pos]; exact max_eq_right hyb.1
          have hne_r : ssbccpYSym r q₀ ≠ r := ne_of_lt (hyb.2.1 hq₀_lt1)
          refine ⟨hmax, ?_, ?_⟩
          · unfold ssbccpRhoSym2D; dsimp only
            rw [hmax, if_neg hne_r, if_pos rfl, hEta_YSym r q₀ hr1 hr2 hq₀_abs, b2]
          · intro h1; subst h1; rw [b2, (hYSym_ends 1 le_rfl (by norm_num)).2.2 q₀]
        · by_cases b3 : q₀ = -1
          · have hxy : ssbccpISym2D r (q₀, q₁) = (-r, ssbccpYSym r q₁) := by
              unfold ssbccpISym2D; dsimp only; rw [if_neg b1, if_neg b2, if_pos b3]
            rw [hxy]; dsimp only
            have hq₁_lt1 : q₁ < 1 := lt_of_le_of_ne (abs_le.mp hq₁_abs).2 b2
            have hyb := hYSym_bounds r q₁ hr1 hr2 hq₁_abs
            have hmax : max (|-r|) (|ssbccpYSym r q₁|) = r := by
              rw [abs_neg, abs_of_nonneg hr_pos]; exact max_eq_left hyb.1
            have hne1 : -r ≠ r := by linarith
            have hne2 : ssbccpYSym r q₁ ≠ r := ne_of_lt (hyb.2.1 hq₁_lt1)
            refine ⟨hmax, ?_, ?_⟩
            · unfold ssbccpRhoSym2D; dsimp only
              rw [hmax, if_neg hne1, if_neg hne2, if_pos (neg_neg r), hEta_YSym r q₁ hr1 hr2 hq₁_abs, b3]
            · intro h1; subst h1; rw [b3, (hYSym_ends 1 le_rfl (by norm_num)).2.2 q₁]
          · have hxy : ssbccpISym2D r (q₀, q₁) = (ssbccpYSym r q₀, -r) := by
              unfold ssbccpISym2D; dsimp only; rw [if_neg b1, if_neg b2, if_neg b3]
            rw [hxy]; dsimp only
            rcases abs_le.mp hq₀_abs with ⟨hq0_lo, hq0_hi⟩
            have hq0_gt : -1 < q₀ := lt_of_le_of_ne hq0_lo (Ne.symm b3)
            have hq0_lt : q₀ < 1 := lt_of_le_of_ne hq0_hi b1
            have hq0_abs_lt : |q₀| < 1 := abs_lt.mpr ⟨hq0_gt, hq0_lt⟩
            have hq1_abs_eq : |q₁| = 1 := by
              rcases max_choice (|q₀|) (|q₁|) with hm | hm <;> linarith
            have b4 : q₁ = -1 := (eq_or_eq_neg_of_abs_eq hq1_abs_eq).resolve_left b2
            have hyb := hYSym_bounds r q₀ hr1 hr2 hq₀_abs
            have hmax : max (|ssbccpYSym r q₀|) (|-r|) = r := by
              rw [abs_neg, abs_of_nonneg hr_pos]; exact max_eq_right hyb.1
            have hne1 : ssbccpYSym r q₀ ≠ r := ne_of_lt (hyb.2.1 hq0_lt)
            have hne2 : -r ≠ r := by linarith
            have hne3 : -(ssbccpYSym r q₀) ≠ r := by linarith [hyb.2.2 hq0_gt]
            refine ⟨hmax, ?_, ?_⟩
            · unfold ssbccpRhoSym2D; dsimp only
              rw [hmax, if_neg hne1, if_neg hne2, if_neg hne3, hEta_YSym r q₀ hr1 hr2 hq₀_abs, b4]
            · intro h1; subst h1; rw [b4, (hYSym_ends 1 le_rfl (by norm_num)).2.2 q₀]

    have hRho_sectors : ∀ (x₀ x₁ : ℝ), 1 ≤ max (|x₀|) (|x₁|) → max (|x₀|) (|x₁|) ≤ 2 →
        let r := max (|x₀|) (|x₁|)
        (x₀ = r → ssbccpRhoSym2D x₀ x₁ = (1, ssbccpEtaSym r x₁)) ∧
        (x₁ = r → ssbccpRhoSym2D x₀ x₁ = (ssbccpEtaSym r x₀, 1)) ∧
        (-x₀ = r → ssbccpRhoSym2D x₀ x₁ = (-1, ssbccpEtaSym r x₁)) ∧
        (-x₁ = r → ssbccpRhoSym2D x₀ x₁ = (ssbccpEtaSym r x₀, -1)) := by
      intro x₀ x₁ hr1 hr2 r
      have hFold : ssbccpRhoSym2D x₀ x₁ =
          if x₀ = r then (1, ssbccpEtaSym r x₁)
          else if x₁ = r then (ssbccpEtaSym r x₀, 1)
          else if -x₀ = r then (-1, ssbccpEtaSym r x₁)
          else (ssbccpEtaSym r x₀, -1) := rfl
      have hEta_r := (hEta_bounds r x₀ hr1 hr2 (le_max_left _ _)).2
      rw [hFold]
      refine ⟨fun h => by rw [if_pos h], ?_, ?_, ?_⟩
      · intro h
        by_cases h1 : x₀ = r
        · rw [if_pos h1, h, h1, hEta_r.1]
        · rw [if_neg h1, if_pos h]
      · intro h
        have h1 : x₀ ≠ r := by linarith
        rw [if_neg h1]
        by_cases h2 : x₁ = r
        · have hx0 : x₀ = -r := by linarith
          rw [if_pos h2, hx0, h2, hEta_r.1, hEta_r.2]
        · rw [if_neg h2, if_pos h]
      · intro h
        have h2 : x₁ ≠ r := by linarith
        have hx1 : x₁ = -r := by linarith
        by_cases h1 : x₀ = r
        · rw [if_pos h1, hx1, h1, hEta_r.1, hEta_r.2]
        · rw [if_neg h1, if_neg h2]
          by_cases h3 : -x₀ = r
          · have hx0 : x₀ = -r := by linarith
            rw [if_pos h3, hx1, hx0, hEta_r.2]
          · rw [if_neg h3]

    have hRho_inv : ∀ (x₀ x₁ : ℝ), 1 ≤ max (|x₀|) (|x₁|) → max (|x₀|) (|x₁|) ≤ 2 →
        let r := max (|x₀|) (|x₁|)
        let q := ssbccpRhoSym2D x₀ x₁
        max (|q.1|) (|q.2|) = 1 ∧ ssbccpISym2D r q = (x₀, x₁) := by
      intro x₀ x₁ hr1 hr2 r q
      have hx₀_abs : |x₀| ≤ r := le_max_left _ _
      have hx₁_abs : |x₁| ≤ r := le_max_right _ _
      have hSec := hRho_sectors x₀ x₁ hr1 hr2
      dsimp only at hSec
      have hEnds := hYSym_ends r hr1 hr2
      rcases max_choice (|x₀|) (|x₁|) with hm | hm
      · have ha : |x₀| = r := hm.symm
        rcases eq_or_eq_neg_of_abs_eq ha with hx0 | hx0
        · have hq : q = (1, ssbccpEtaSym r x₁) := hSec.1 hx0
          rw [hq]
          have hηb := (hEta_bounds r x₁ hr1 hr2 hx₁_abs).1
          refine ⟨by simp [max_eq_left hηb], ?_⟩
          simp [ssbccpISym2D, hYSym_Eta r x₁ hr1 hr2 hx₁_abs, hx0]
        · have hq : q = (-1, ssbccpEtaSym r x₁) := hSec.2.2.1 (by linarith)
          rw [hq]
          have hηb := (hEta_bounds r x₁ hr1 hr2 hx₁_abs).1
          refine ⟨by simp [max_eq_left hηb], ?_⟩
          unfold ssbccpISym2D; dsimp only
          rw [if_neg (by norm_num : (-1 : ℝ) ≠ 1)]
          by_cases he1 : ssbccpEtaSym r x₁ = 1
          · have hx1 : x₁ = r := by
              rw [← hYSym_Eta r x₁ hr1 hr2 hx₁_abs, he1, hEnds.1]
            rw [if_pos he1, hEnds.2.1, hx0, hx1]
          · rw [if_neg he1, if_pos rfl, hYSym_Eta r x₁ hr1 hr2 hx₁_abs, hx0]
      · have ha : |x₁| = r := hm.symm
        rcases eq_or_eq_neg_of_abs_eq ha with hx1 | hx1
        · have hq : q = (ssbccpEtaSym r x₀, 1) := hSec.2.1 hx1
          rw [hq]
          have hηb := (hEta_bounds r x₀ hr1 hr2 hx₀_abs).1
          refine ⟨by simp [max_eq_right hηb], ?_⟩
          unfold ssbccpISym2D; dsimp only
          by_cases he1 : ssbccpEtaSym r x₀ = 1
          · have hx0 : x₀ = r := by
              rw [← hYSym_Eta r x₀ hr1 hr2 hx₀_abs, he1, hEnds.1]
            rw [if_pos he1, hEnds.1, hx0, hx1]
          · rw [if_neg he1, if_pos rfl, hYSym_Eta r x₀ hr1 hr2 hx₀_abs, hx1]
        · have hq : q = (ssbccpEtaSym r x₀, -1) := hSec.2.2.2 (by linarith)
          rw [hq]
          have hηb := (hEta_bounds r x₀ hr1 hr2 hx₀_abs).1
          refine ⟨by simp [max_eq_right hηb], ?_⟩
          unfold ssbccpISym2D; dsimp only
          by_cases he1 : ssbccpEtaSym r x₀ = 1
          · have hx0 : x₀ = r := by
              rw [← hYSym_Eta r x₀ hr1 hr2 hx₀_abs, he1, hEnds.1]
            rw [if_pos he1, hEnds.2.1, hx0, hx1]
          · rw [if_neg he1, if_neg (by norm_num : (-1 : ℝ) ≠ 1)]
            by_cases hen1 : ssbccpEtaSym r x₀ = -1
            · have hx0 : x₀ = -r := by
                rw [← hYSym_Eta r x₀ hr1 hr2 hx₀_abs, hen1, hEnds.2.1]
              rw [if_pos hen1, hEnds.2.1, hx0, hx1]
            · rw [if_neg hen1, hYSym_Eta r x₀ hr1 hr2 hx₀_abs, hx1]

    let c3Aff : R3 →ᵃ[ℝ] ℝ := AffineMap.const ℝ R3 (3 : ℝ)
    let c1Aff : R3 →ᵃ[ℝ] ℝ := AffineMap.const ℝ R3 (1 : ℝ)
    let cm1Aff : R3 →ᵃ[ℝ] ℝ := AffineMap.const ℝ R3 (-1 : ℝ)
    let mkSector3 : (R3 →ᵃ[ℝ] ℝ) → (R3 →ᵃ[ℝ] ℝ) → ((R3 →ᵃ[ℝ] ℝ) → (R3 →ᵃ[ℝ] R3)) →
        List (PolyCell3 × (R3 →ᵃ[ℝ] R3) × (R3 →ᵃ[ℝ] ℝ)) :=
      fun r_aff y_aff mkQ =>
        let base : PolyCell3 :=
          ssbccpBoxCell 2 1 ++
          [halfspaceLe (-r_aff) (-1), halfspaceLe r_aff 2,
           halfspaceLe (y_aff - r_aff) 0, halfspaceLe (-r_aff - y_aff) 0]
        let sig : R3 →ᵃ[ℝ] ℝ := c3Aff - (2 : ℝ) • r_aff
        [(base ++ [halfspaceLe ((2 : ℝ) • r_aff - y_aff) 2],
          mkQ (y_aff - r_aff + c1Aff), sig),
         (base ++ [halfspaceLe (-((2 : ℝ) • r_aff) - y_aff) (-2),
                   halfspaceLe (y_aff - (2 : ℝ) • r_aff) (-2)],
          mkQ ((1 / 2 : ℝ) • y_aff), sig),
         (base ++ [halfspaceLe (y_aff + (2 : ℝ) • r_aff) 2],
          mkQ (y_aff + r_aff - c1Aff), sig)]

    have hSector3_spec : ∀ (r_aff y_aff : R3 →ᵃ[ℝ] ℝ) (mkQ : (R3 →ᵃ[ℝ] ℝ) → (R3 →ᵃ[ℝ] R3)),
        (∀ x : R3, |r_aff x| ≤ max (|x 0|) (|x 1|) ∧ max (|x 0|) (|x 1|) ≤ max (|r_aff x|) (|y_aff x|)) →
        (∀ (η_aff : R3 →ᵃ[ℝ] ℝ) (x : R3),
          |η_aff x| ≤ 1 → |x 2| ≤ 1 → mkQ η_aff x ∈ ssbcRimCube) →
        (∀ (η_aff : R3 →ᵃ[ℝ] ℝ) (x : R3),
          1 ≤ max (|x 0|) (|x 1|) → max (|x 0|) (|x 1|) ≤ 2 →
          r_aff x = max (|x 0|) (|x 1|) →
          η_aff x = ssbccpEtaSym (r_aff x) (y_aff x) →
          mkQ η_aff x = BraidClosure.mkR3 (ssbccpRhoSym2D (x 0) (x 1)).1 (ssbccpRhoSym2D (x 0) (x 1)).2 (x 2)) →
        (∀ x ∈ ssbcPlugBox, 1 ≤ r_aff x → r_aff x ≤ 2 → -r_aff x ≤ y_aff x → y_aff x ≤ r_aff x →
          ∃ p ∈ mkSector3 r_aff y_aff mkQ, x ∈ polyCellSet p.1) ∧
        (∀ p ∈ mkSector3 r_aff y_aff mkQ, ∀ x ∈ polyCellSet p.1,
          x ∈ ssbcPlugBox ∧
          1 ≤ max (|x 0|) (|x 1|) ∧
          p.2.1 x = BraidClosure.mkR3 (ssbccpRhoSym2D (x 0) (x 1)).1 (ssbccpRhoSym2D (x 0) (x 1)).2 (x 2) ∧
          p.2.1 x ∈ ssbcRimCube ∧
          p.2.2 x = 3 - 2 * max (|x 0|) (|x 1|) ∧
          p.2.2 x ∈ Set.Icc (-1 : ℝ) 1) := by
      intro r_aff y_aff mkQ hDom_ry hRim_mkQ hEq_mkQ
      have hBase_iff : ∀ x : R3,
          x ∈ polyCellSet (ssbccpBoxCell 2 1 ++
            [halfspaceLe (-r_aff) (-1), halfspaceLe r_aff 2,
             halfspaceLe (y_aff - r_aff) 0, halfspaceLe (-r_aff - y_aff) 0]) ↔
          x ∈ ssbcPlugBox ∧ 1 ≤ r_aff x ∧ r_aff x ≤ 2 ∧ y_aff x ≤ r_aff x ∧ -r_aff x ≤ y_aff x := by
        intro x
        rw [hPoly_append, hBox21_set]
        refine and_congr_right fun _ => ?_
        simp only [polyCellSet, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, hHalf_iff, hAff_neg, hAff_sub]
        constructor
        · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, h2, by linarith, by linarith⟩
        · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, h2, by linarith, by linarith⟩
      refine ⟨?_, ?_⟩
      · intro x hx hr1 hr2 hylo hyhi
        have hBase : x ∈ polyCellSet (ssbccpBoxCell 2 1 ++
            [halfspaceLe (-r_aff) (-1), halfspaceLe r_aff 2,
             halfspaceLe (y_aff - r_aff) 0, halfspaceLe (-r_aff - y_aff) 0]) :=
          (hBase_iff x).mpr ⟨hx, hr1, hr2, hyhi, hylo⟩
        by_cases h_hi : 2 * (r_aff x - 1) ≤ y_aff x
        · refine ⟨_, List.Mem.head _, ?_⟩
          rw [hPoly_append]
          refine ⟨hBase, ?_⟩
          simp only [polyCellSet, Set.mem_setOf_eq, List.mem_singleton, forall_eq, hHalf_iff,
            hAff_sub, hAff_smul]
          linarith
        · by_cases h_lo : y_aff x ≤ -2 * (r_aff x - 1)
          · refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), ?_⟩
            rw [hPoly_append]
            refine ⟨hBase, ?_⟩
            simp only [polyCellSet, Set.mem_setOf_eq, List.mem_singleton, forall_eq, hHalf_iff,
              hAff_add, hAff_smul]
            linarith
          · refine ⟨_, List.Mem.tail _ (List.Mem.head _), ?_⟩
            rw [hPoly_append]
            refine ⟨hBase, ?_⟩
            simp only [polyCellSet, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false,
              forall_eq_or_imp, forall_eq, hHalf_iff, hAff_sub, hAff_neg, hAff_smul]
            exact ⟨by linarith, by linarith⟩
      · intro p hp x hx
        have hCommon : ∀ (η_aff : R3 →ᵃ[ℝ] ℝ),
            x ∈ polyCellSet (ssbccpBoxCell 2 1 ++
              [halfspaceLe (-r_aff) (-1), halfspaceLe r_aff 2,
               halfspaceLe (y_aff - r_aff) 0, halfspaceLe (-r_aff - y_aff) 0]) →
            η_aff x = ssbccpEtaSym (r_aff x) (y_aff x) →
            x ∈ ssbcPlugBox ∧ 1 ≤ max (|x 0|) (|x 1|) ∧
            mkQ η_aff x = BraidClosure.mkR3 (ssbccpRhoSym2D (x 0) (x 1)).1 (ssbccpRhoSym2D (x 0) (x 1)).2 (x 2) ∧
            mkQ η_aff x ∈ ssbcRimCube ∧
            (c3Aff - (2 : ℝ) • r_aff) x = 3 - 2 * max (|x 0|) (|x 1|) ∧
            (c3Aff - (2 : ℝ) • r_aff) x ∈ Set.Icc (-1 : ℝ) 1 := by
          intro η_aff hxB hEta_eq
          rcases (hBase_iff x).mp hxB with ⟨hxPlug, hr1, hr2, hyhi, hylo⟩
          have hy_abs : |y_aff x| ≤ r_aff x := abs_le.mpr ⟨hylo, hyhi⟩
          have hr_pos : 0 ≤ r_aff x := by linarith
          have hr_eq_max : r_aff x = max (|x 0|) (|x 1|) := by
            have hd1 := (hDom_ry x).1
            have hd2 := (hDom_ry x).2
            rw [abs_of_nonneg hr_pos] at hd1 hd2
            have hmax_ry : max (r_aff x) (|y_aff x|) = r_aff x := max_eq_left hy_abs
            rw [hmax_ry] at hd2
            linarith
          have h1_max : 1 ≤ max (|x 0|) (|x 1|) := by linarith
          have h2_max : max (|x 0|) (|x 1|) ≤ 2 := by linarith
          have hη_abs : |η_aff x| ≤ 1 := by
            rw [hEta_eq]; exact (hEta_bounds (r_aff x) (y_aff x) hr1 hr2 hy_abs).1
          have hsig_val : (c3Aff - (2 : ℝ) • r_aff) x = 3 - 2 * r_aff x := rfl
          refine ⟨hxPlug, h1_max, hEq_mkQ η_aff x h1_max h2_max hr_eq_max hEta_eq,
            hRim_mkQ η_aff x hη_abs hxPlug.2, ?_, ?_⟩
          · rw [hsig_val, hr_eq_max]
          · rw [hsig_val]; exact ⟨by linarith, by linarith⟩
        rcases List.mem_cons.mp hp with rfl | hp1
        · rw [hPoly_append] at hx
          rcases (hBase_iff x).mp hx.1 with ⟨_, hr1, _, _, _⟩
          have hcut : 2 * r_aff x - y_aff x ≤ 2 := by
            have := (hHalf_iff _ _ x).mp (hx.2 _ (List.Mem.head _))
            simpa only [hAff_sub, hAff_smul] using this
          refine hCommon _ hx.1 ?_
          have hy0 : 0 ≤ y_aff x := by linarith
          simp only [ssbccpEtaSym, hy0, ↓reduceIte]
          rw [max_eq_right (by linarith)]
          change y_aff x - r_aff x + 1 = y_aff x - (r_aff x - 1); ring
        · rcases List.mem_cons.mp hp1 with rfl | hp2
          · rw [hPoly_append] at hx
            have hcut1 : -(2 * r_aff x) - y_aff x ≤ -2 := by
              have := (hHalf_iff _ _ x).mp (hx.2 _ (List.Mem.head _))
              simpa only [hAff_sub, hAff_neg, hAff_smul] using this
            have hcut2 : y_aff x - 2 * r_aff x ≤ -2 := by
              have := (hHalf_iff _ _ x).mp (hx.2 _ (List.Mem.tail _ (List.Mem.head _)))
              simpa only [hAff_sub, hAff_smul] using this
            refine hCommon _ hx.1 ?_
            unfold ssbccpEtaSym; split_ifs with hy0
            · rw [max_eq_left (by linarith)]; change (1 / 2 : ℝ) * y_aff x = y_aff x / 2; ring
            · rw [min_eq_left (by linarith)]; change (1 / 2 : ℝ) * y_aff x = y_aff x / 2; ring
          · rcases List.mem_cons.mp hp2 with rfl | hp3
            · rw [hPoly_append] at hx
              rcases (hBase_iff x).mp hx.1 with ⟨_, hr1, _, _, _⟩
              have hcut : y_aff x + 2 * r_aff x ≤ 2 := by
                have := (hHalf_iff _ _ x).mp (hx.2 _ (List.Mem.head _))
                simpa only [hAff_add, hAff_smul] using this
              refine hCommon _ hx.1 ?_
              unfold ssbccpEtaSym; split_ifs with hy0
              · have hyz : y_aff x = 0 := by linarith
                have hro : r_aff x = 1 := by linarith
                change y_aff x + r_aff x - 1 = _; rw [hyz, hro]; norm_num
              · rw [min_eq_right (by linarith)]
                change y_aff x + r_aff x - 1 = y_aff x + (r_aff x - 1); ring
            · exact False.elim (List.not_mem_nil hp3)

    let pieces_E := mkSector3 (coordAff 0) (coordAff 1) (fun η => mkAff3 c1Aff η (coordAff 2))
    let pieces_N := mkSector3 (coordAff 1) (coordAff 0) (fun η => mkAff3 η c1Aff (coordAff 2))
    let pieces_W := mkSector3 (-(coordAff 0)) (coordAff 1) (fun η => mkAff3 cm1Aff η (coordAff 2))
    let pieces_S := mkSector3 (-(coordAff 1)) (coordAff 0) (fun η => mkAff3 η cm1Aff (coordAff 2))
    let pieces_ann := pieces_E ++ pieces_N ++ pieces_W ++ pieces_S

    have hMkRim : ∀ (a b c : ℝ), max (|a|) (|b|) = 1 → |c| ≤ 1 → BraidClosure.mkR3 a b c ∈ ssbcRimCube := by
      intro a b c hab hc
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i <;> simp only [BraidClosure.mkR3, WithLp.ofLp_toLp, Fin.isValue, Fin.val_zero,
          Fin.val_one, Fin.val_two, Nat.reduceEqDiff, ↓reduceIte]
        · exact hab ▸ le_max_left _ _
        · exact hab ▸ le_max_right _ _
        · exact hc
      · have h0 := (hMkR3_coord a b c).1
        have h1 := (hMkR3_coord a b c).2.1
        rw [h0, h1]; exact hab

    have hSpec_E := hSector3_spec (coordAff 0) (coordAff 1) (fun η => mkAff3 c1Aff η (coordAff 2))
      (fun x => ⟨le_max_left (|x 0|) (|x 1|), le_rfl⟩)
      (fun η x hη hz => by
        rw [hMkAff3_val]
        exact hMkRim 1 (η x) (x 2) (by rw [abs_one, max_eq_left hη]) hz)
      (fun η x hr1 hr2 hrx hη => by
        have hSec := (hRho_sectors (x 0) (x 1) hr1 hr2).1 hrx
        rw [hMkAff3_val, hSec]
        change BraidClosure.mkR3 1 (η x) (x 2) =
          BraidClosure.mkR3 1 (ssbccpEtaSym (max (|x 0|) (|x 1|)) (x 1)) (x 2)
        rw [hη, hrx]; rfl)
    have hSpec_N := hSector3_spec (coordAff 1) (coordAff 0) (fun η => mkAff3 η c1Aff (coordAff 2))
      (fun x => ⟨le_max_right (|x 0|) (|x 1|), by
        change max (|x 0|) (|x 1|) ≤ max (|x 1|) (|x 0|); rw [max_comm]⟩)
      (fun η x hη hz => by
        rw [hMkAff3_val]
        exact hMkRim (η x) 1 (x 2) (by rw [abs_one, max_eq_right hη]) hz)
      (fun η x hr1 hr2 hrx hη => by
        have hSec := (hRho_sectors (x 0) (x 1) hr1 hr2).2.1 hrx
        rw [hMkAff3_val, hSec]
        change BraidClosure.mkR3 (η x) 1 (x 2) =
          BraidClosure.mkR3 (ssbccpEtaSym (max (|x 0|) (|x 1|)) (x 0)) 1 (x 2)
        rw [hη, hrx]; rfl)
    have hSpec_W := hSector3_spec (-(coordAff 0)) (coordAff 1) (fun η => mkAff3 cm1Aff η (coordAff 2))
      (fun x => by
        change |-(x 0)| ≤ max (|x 0|) (|x 1|) ∧ max (|x 0|) (|x 1|) ≤ max (|-(x 0)|) (|x 1|)
        rw [abs_neg]; exact ⟨le_max_left _ _, le_rfl⟩)
      (fun η x hη hz => by
        rw [hMkAff3_val]
        exact hMkRim (-1) (η x) (x 2) (by rw [abs_neg, abs_one, max_eq_left hη]) hz)
      (fun η x hr1 hr2 hrx hη => by
        have hSec := (hRho_sectors (x 0) (x 1) hr1 hr2).2.2.1 hrx
        rw [hMkAff3_val, hSec]
        change BraidClosure.mkR3 (-1) (η x) (x 2) =
          BraidClosure.mkR3 (-1) (ssbccpEtaSym (max (|x 0|) (|x 1|)) (x 1)) (x 2)
        rw [hη, hrx]; rfl)
    have hSpec_S := hSector3_spec (-(coordAff 1)) (coordAff 0) (fun η => mkAff3 η cm1Aff (coordAff 2))
      (fun x => by
        change |-(x 1)| ≤ max (|x 0|) (|x 1|) ∧ max (|x 0|) (|x 1|) ≤ max (|-(x 1)|) (|x 0|)
        rw [abs_neg, max_comm (|x 1|) (|x 0|)]; exact ⟨le_max_right _ _, le_rfl⟩)
      (fun η x hη hz => by
        rw [hMkAff3_val]
        exact hMkRim (η x) (-1) (x 2) (by rw [abs_neg, abs_one, max_eq_right hη]) hz)
      (fun η x hr1 hr2 hrx hη => by
        have hSec := (hRho_sectors (x 0) (x 1) hr1 hr2).2.2.2 hrx
        rw [hMkAff3_val, hSec]
        change BraidClosure.mkR3 (η x) (-1) (x 2) =
          BraidClosure.mkR3 (ssbccpEtaSym (max (|x 0|) (|x 1|)) (x 0)) (-1) (x 2)
        rw [hη, hrx]; rfl)

    have hAnn_cover : ∀ x ∈ ssbcPlugBox, 1 ≤ max (|x 0|) (|x 1|) →
        ∃ p ∈ pieces_ann, x ∈ polyCellSet p.1 := by
      intro x hx hr1
      have hr2 : max (|x 0|) (|x 1|) ≤ 2 := hx.1
      rcases max_choice (|x 0|) (|x 1|) with h0 | h1
      · rcases abs_le.mp (h0 ▸ le_max_right (|x 0|) (|x 1|)) with ⟨h1lo, h1hi⟩
        rcases le_or_gt 0 (x 0) with hx0p | hx0n
        · have hr_x0 : x 0 = max (|x 0|) (|x 1|) := by rw [h0, abs_of_nonneg hx0p]
          obtain ⟨p, hp, hmem⟩ := hSpec_E.1 x hx (by change 1 ≤ x 0; linarith)
            (by change x 0 ≤ 2; linarith) (by change -(x 0) ≤ x 1; linarith [abs_of_nonneg hx0p])
            (by change x 1 ≤ x 0; linarith [abs_of_nonneg hx0p])
          exact ⟨p, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp)), hmem⟩
        · have hr_nx0 : -(x 0) = max (|x 0|) (|x 1|) := by rw [h0, abs_of_neg hx0n]
          obtain ⟨p, hp, hmem⟩ := hSpec_W.1 x hx (by change 1 ≤ -(x 0); linarith)
            (by change -(x 0) ≤ 2; linarith) (by change -(-(x 0)) ≤ x 1; linarith [abs_of_neg hx0n])
            (by change x 1 ≤ -(x 0); linarith [abs_of_neg hx0n])
          exact ⟨p, List.mem_append_left _ (List.mem_append_right _ hp), hmem⟩
      · rcases abs_le.mp (h1 ▸ le_max_left (|x 0|) (|x 1|)) with ⟨h0lo, h0hi⟩
        rcases le_or_gt 0 (x 1) with hx1p | hx1n
        · have hr_x1 : x 1 = max (|x 0|) (|x 1|) := by rw [h1, abs_of_nonneg hx1p]
          obtain ⟨p, hp, hmem⟩ := hSpec_N.1 x hx (by change 1 ≤ x 1; linarith)
            (by change x 1 ≤ 2; linarith) (by change -(x 1) ≤ x 0; linarith [abs_of_nonneg hx1p])
            (by change x 0 ≤ x 1; linarith [abs_of_nonneg hx1p])
          exact ⟨p, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp)), hmem⟩
        · have hr_nx1 : -(x 1) = max (|x 0|) (|x 1|) := by rw [h1, abs_of_neg hx1n]
          obtain ⟨p, hp, hmem⟩ := hSpec_S.1 x hx (by change 1 ≤ -(x 1); linarith)
            (by change -(x 1) ≤ 2; linarith) (by change -(-(x 1)) ≤ x 0; linarith [abs_of_neg hx1n])
            (by change x 0 ≤ -(x 1); linarith [abs_of_neg hx1n])
          exact ⟨p, List.mem_append_right _ hp, hmem⟩

    have hAnn_eval : ∀ p ∈ pieces_ann, ∀ x ∈ polyCellSet p.1,
        x ∈ ssbcPlugBox ∧
        1 ≤ max (|x 0|) (|x 1|) ∧
        p.2.1 x = BraidClosure.mkR3 (ssbccpRhoSym2D (x 0) (x 1)).1 (ssbccpRhoSym2D (x 0) (x 1)).2 (x 2) ∧
        p.2.1 x ∈ ssbcRimCube ∧
        p.2.2 x = 3 - 2 * max (|x 0|) (|x 1|) ∧
        p.2.2 x ∈ Set.Icc (-1 : ℝ) 1 := by
      intro p hp x hx
      simp only [pieces_ann, List.mem_append] at hp
      rcases hp with ((hpE | hpN) | hpW) | hpS
      · exact hSpec_E.2 p hpE x hx
      · exact hSpec_N.2 p hpN x hx
      · exact hSpec_W.2 p hpW x hx
      · exact hSpec_S.2 p hpS x hx

    have hCont_qrim : ContinuousOn
        (fun x : R3 => BraidClosure.mkR3 (ssbccpRhoSym2D (x 0) (x 1)).1 (ssbccpRhoSym2D (x 0) (x 1)).2 (x 2))
        {x ∈ ssbcPlugBox | 1 ≤ max (|x 0|) (|x 1|)} := by
      have hUnion_eq : {x ∈ ssbcPlugBox | 1 ≤ max (|x 0|) (|x 1|)} =
          ⋃ p ∈ pieces_ann, polyCellSet p.1 := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
        exact ⟨fun ⟨hx, hr1⟩ => hAnn_cover x hx hr1,
          fun ⟨p, hp, hx⟩ => ⟨(hAnn_eval p hp x hx).1, (hAnn_eval p hp x hx).2.1⟩⟩
      rw [hUnion_eq]
      have hListCont : ∀ L : List (PolyCell3 × (R3 →ᵃ[ℝ] R3) × (R3 →ᵃ[ℝ] ℝ)),
          (∀ p ∈ L, ∀ x ∈ polyCellSet p.1,
            p.2.1 x = BraidClosure.mkR3 (ssbccpRhoSym2D (x 0) (x 1)).1 (ssbccpRhoSym2D (x 0) (x 1)).2 (x 2)) →
          IsClosed (⋃ p ∈ L, polyCellSet p.1) ∧
          ContinuousOn
            (fun x : R3 => BraidClosure.mkR3 (ssbccpRhoSym2D (x 0) (x 1)).1 (ssbccpRhoSym2D (x 0) (x 1)).2 (x 2))
            (⋃ p ∈ L, polyCellSet p.1) := by
        intro L
        induction L with
        | nil => intro _; simp [isClosed_empty, continuousOn_empty]
        | cons hd tl ih =>
          intro hEqL
          obtain ⟨hCl_tl, hCont_tl⟩ := ih (fun p hp => hEqL p (List.Mem.tail _ hp))
          have hEq_union : (⋃ p ∈ hd :: tl, polyCellSet p.1) =
              polyCellSet hd.1 ∪ (⋃ p ∈ tl, polyCellSet p.1) := by simp
          rw [hEq_union]
          have hCl_hd : IsClosed (polyCellSet hd.1) := hClosed_poly hd.1
          have hCont_hd := hd.2.1.continuous_of_finiteDimensional.continuousOn.congr
            (fun x hx => (hEqL hd (List.Mem.head _) x hx).symm)
          exact ⟨hCl_hd.union hCl_tl,
            ContinuousOn.union_of_isClosed hCont_hd hCont_tl hCl_hd hCl_tl⟩
      exact (hListCont pieces_ann (fun p hp x hx => (hAnn_eval p hp x hx).2.2.1)).2

    exact ⟨hISym_fwd, hRho_inv, hCont_qrim, pieces_ann, hAnn_cover, hAnn_eval⟩

  obtain ⟨hISym_fwd, hRho_inv, hCont_qrim, pieces_ann, hAnn_cover, hAnn_eval⟩ := hRimSpec

  
  have hCompSurf : ∀ S₀ : PBTCCombSurf2, IsCompact S₀.carrier := by
    intro S₀
    have hSimp : ∀ s : Finset (Fin S₀.n), IsCompact (zhSimplexCarrier S₀.n s) := by
      intro s
      have hClosed : IsClosed (zhSimplexCarrier S₀.n s) := by
        have hEq : zhSimplexCarrier S₀.n s =
            (⋂ i : Fin S₀.n, {w : Fin S₀.n → ℝ | 0 ≤ w i}) ∩
            ({w : Fin S₀.n → ℝ | ∑ i : Fin S₀.n, w i = 1} ∩
             ⋂ i : Fin S₀.n, {w : Fin S₀.n → ℝ | i ∉ s → w i = 0}) := by
          ext w; simp [zhSimplexCarrier, and_assoc]
        rw [hEq]
        refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          ((isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const).inter
           (isClosed_iInter fun i => ?_))
        by_cases hi : i ∈ s
        · have : {w : Fin S₀.n → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [hi]
          rw [this]; exact isClosed_univ
        · have : {w : Fin S₀.n → ℝ | i ∉ s → w i = 0} = {w : Fin S₀.n → ℝ | w i = 0} := by
            ext w; simp [hi]
          rw [this]; exact isClosed_eq (continuous_apply i) continuous_const
      refine IsCompact.of_isClosed_subset
        (isCompact_univ_pi fun _ : Fin S₀.n => (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)))
        hClosed ?_
      rintro w ⟨hw0, hw1, _⟩ i _
      exact ⟨hw0 i, hw1 ▸ Finset.single_le_sum (fun k _ => hw0 k) (Finset.mem_univ i)⟩
    have hEq : S₀.carrier = ⋃ f ∈ S₀.tris.toFinset, zhSimplexCarrier S₀.n (pbtcTriFinset f) := by
      ext w; simp [PBTCCombSurf2.carrier]
    rw [hEq]
    exact S₀.tris.toFinset.finite_toSet.isCompact_biUnion fun f _ => hSimp (pbtcTriFinset f)

  obtain ⟨hOri_a, hPre_S, _, _, hCont_bic, hInj_bic, hMaps_bic_a, hBic0_a, _, _, hPA_prism, _⟩ :=
    hSep.2.2.2.2.2.2.2.2.2.1 j_a

  have hBicInv_eq : ∀ q ∈ (S_fam j_a).carrier ×ˢ Set.Icc (-2 : ℝ) 2,
      ssbccpBicInvPair S_fam bic_fam j_a (bic_fam j_a q) = q := by
    intro q hq
    have hex : ∃ q' ∈ (S_fam j_a).carrier ×ˢ Set.Icc (-2 : ℝ) 2,
        bic_fam j_a q' = bic_fam j_a q := ⟨q, hq, rfl⟩
    dsimp [ssbccpBicInvPair]
    rw [dif_pos hex]
    rcases Classical.choose_spec hex with ⟨hq', hEq⟩
    exact hInj_bic hq' hq hEq

  have hRim_u_spec : ∀ x ∈ ssbcRimCube,
      let u := (ssbccpBicInvPair S_fam bic_fam j_a (E_N x)).1
      u ∈ (S_fam j_a).carrier ∧ bic_fam j_a (u, 1) = E_N x := by
    intro x hx
    rcases hHandle.2.2.2.2.2.1 x hx.1 hx.2 with ⟨⟨u₀, s₀⟩, ⟨hu₀, hs₀⟩, hEq⟩
    have hs1 : s₀ = 1 := hs₀; subst hs1
    have hinv : (ssbccpBicInvPair S_fam bic_fam j_a (E_N x)).1 = u₀ := by
      rw [← hEq, hBicInv_eq (u₀, 1) ⟨hu₀, by norm_num, by norm_num⟩]
    dsimp only
    rw [hinv]
    exact ⟨hu₀, hEq⟩

  have hEqOn_Ehat_cube : Set.EqOn (ssbccpEHat S_fam bic_fam j_a E_N) E_N (closedCube3 1) := by
    intro x hx
    dsimp [ssbccpEHat]
    rw [if_pos (max_le (hx 0) (hx 1))]

  have hEqOn_Ehat_ann : ∀ x ∈ ssbcPlugBox, 1 ≤ max (|x 0|) (|x 1|) →
      ssbccpEHat S_fam bic_fam j_a E_N x =
        bic_fam j_a ((ssbccpBicInvPair S_fam bic_fam j_a
          (E_N (BraidClosure.mkR3 (ssbccpRhoSym2D (x 0) (x 1)).1 (ssbccpRhoSym2D (x 0) (x 1)).2 (x 2)))).1,
          3 - 2 * max (|x 0|) (|x 1|)) := by
    intro x hx hr1
    dsimp [ssbccpEHat]
    split_ifs with hr_le1
    · have hr_eq1 : max (|x 0|) (|x 1|) = 1 := le_antisymm hr_le1 hr1
      have hinv := hRho_inv (x 0) (x 1) (by linarith) (by linarith)
      dsimp only at hinv
      rw [hr_eq1] at hinv
      have h1 := (hISym_fwd 1 ⟨le_rfl, by norm_num⟩ (ssbccpRhoSym2D (x 0) (x 1)) hinv.1).2.2 rfl
      rw [h1] at hinv
      have hqrim_id : BraidClosure.mkR3 (ssbccpRhoSym2D (x 0) (x 1)).1 (ssbccpRhoSym2D (x 0) (x 1)).2 (x 2) = x := by
        rw [hinv.2]; ext i; fin_cases i <;> simp [BraidClosure.mkR3]
      have hx_rim : x ∈ ssbcRimCube := by
        refine ⟨?_, hr_eq1⟩
        intro i; fin_cases i
        · exact le_trans (le_max_left _ _) hr_le1
        · exact le_trans (le_max_right _ _) hr_le1
        · exact hx.2
      rw [hqrim_id, hr_eq1]
      have hspec := (hRim_u_spec x hx_rim).2
      norm_num
      exact hspec.symm
    · rfl

  have hMaps_qrim : ∀ x ∈ ssbcPlugBox, 1 ≤ max (|x 0|) (|x 1|) →
      BraidClosure.mkR3 (ssbccpRhoSym2D (x 0) (x 1)).1 (ssbccpRhoSym2D (x 0) (x 1)).2 (x 2) ∈ ssbcRimCube := by
    intro x hx hr1
    obtain ⟨p, hp, hmem⟩ := hAnn_cover x hx hr1
    have hev := hAnn_eval p hp x hmem
    rw [← hev.2.2.1]; exact hev.2.2.2.1

  
  
  
  have hPA_Ehat : IsZHChartPAOn ssbcPlugBox (ssbccpEHat S_fam bic_fam j_a E_N) := by
    let S := S_fam j_a
    let E_hat := ssbccpEHat S_fam bic_fam j_a E_N
    have hEhat_cube : Set.EqOn E_hat E_N (closedCube3 1) := hEqOn_Ehat_cube
    have hEhat_ann : ∀ x ∈ ssbcPlugBox, 1 ≤ max (|x 0|) (|x 1|) →
        E_hat x =
          bic_fam j_a ((ssbccpBicInvPair S_fam bic_fam j_a
            (E_N (BraidClosure.mkR3 (ssbccpRhoSym2D (x 0) (x 1)).1 (ssbccpRhoSym2D (x 0) (x 1)).2 (x 2)))).1,
            3 - 2 * max (|x 0|) (|x 1|)) := hEqOn_Ehat_ann
    let A_ann : Set R3 := {x ∈ ssbcPlugBox | 1 ≤ max (|x 0|) (|x 1|)}
    let q_rim_fn : R3 → R3 := fun x =>
      BraidClosure.mkR3 (ssbccpRhoSym2D (x 0) (x 1)).1 (ssbccpRhoSym2D (x 0) (x 1)).2 (x 2)
    let Dom₂ : Set ((Fin S.n → ℝ) × ℝ) := S.carrier ×ˢ Set.Icc (-2 : ℝ) 2
    let Img₂ : Set (Fin N.n → ℝ) := bic_fam j_a '' Dom₂
    have hComp_Dom₂ : IsCompact Dom₂ := (hCompSurf S).prod isCompact_Icc
    have : CompactSpace ↥Dom₂ := isCompact_iff_compactSpace.mp hComp_Dom₂
    let g_bic : ↥Dom₂ → ↥Img₂ := fun x => ⟨bic_fam j_a x.1, ⟨x.1, x.2, rfl⟩⟩
    have hBij_gbic : Function.Bijective g_bic := by
      refine ⟨fun x y hxy => Subtype.ext (hInj_bic x.2 y.2 (Subtype.ext_iff.mp hxy)), ?_⟩
      rintro ⟨w, q, hq, rfl⟩; exact ⟨⟨q, hq⟩, rfl⟩
    have hCont_gbic : Continuous g_bic :=
      (hCont_bic.comp_continuous continuous_subtype_val (fun x => x.2)).subtype_mk _
    let e_bic : ↥Dom₂ ≃ ↥Img₂ := Equiv.ofBijective g_bic hBij_gbic
    have hCont_ebicsymm : Continuous e_bic.symm :=
      (show Continuous ⇑e_bic from hCont_gbic).continuous_symm_of_equiv_compact_to_t2
    have hCont_bicInv1 : ContinuousOn (fun w => (ssbccpBicInvPair S_fam bic_fam j_a w).1) Img₂ := by
      rw [continuousOn_iff_continuous_restrict]
      convert (continuous_subtype_val.comp hCont_ebicsymm).fst using 1
      funext y
      obtain ⟨q, hEq_q⟩ := hBij_gbic.2 y
      have hy_val : y.1 = bic_fam j_a q.1 := by simpa [g_bic] using (congrArg Subtype.val hEq_q).symm
      have hsymm : e_bic.symm y = q := by
        have : e_bic q = y := hEq_q
        rw [← this, e_bic.symm_apply_apply]
      change (ssbccpBicInvPair S_fam bic_fam j_a y.1).1 = (e_bic.symm y).1.1
      rw [hy_val, hsymm, hBicInv_eq q.1 q.2]

    let F_ann : R3 → (Fin N.n → ℝ) := fun x =>
      bic_fam j_a ((ssbccpBicInvPair S_fam bic_fam j_a (E_N (q_rim_fn x))).1,
                   3 - 2 * max (|x 0|) (|x 1|))
    have hCont_Fann : ContinuousOn F_ann A_ann := by
      have hCont_ENq : ContinuousOn (fun x => E_N (q_rim_fn x)) A_ann :=
        hHandle.1.1.comp hCont_qrim (fun x hx => (hMaps_qrim x hx.1 hx.2).1)
      have hMaps_ENq : Set.MapsTo (fun x => E_N (q_rim_fn x)) A_ann Img₂ := fun x hx => by
        rcases hHandle.2.2.2.2.2.1 _ (hMaps_qrim x hx.1 hx.2).1 (hMaps_qrim x hx.1 hx.2).2 with
          ⟨⟨u₀, s₀⟩, ⟨hu₀, hs₀⟩, hEq⟩
        have hs1 : s₀ = 1 := hs₀; subst hs1
        exact ⟨(u₀, 1), ⟨hu₀, by norm_num, by norm_num⟩, hEq⟩
      have hCont_u := hCont_bicInv1.comp hCont_ENq hMaps_ENq
      have hCont_s : Continuous (fun x : R3 => 3 - 2 * max (|x 0|) (|x 1|)) :=
        continuous_const.sub (continuous_const.mul ((hCont_coord 0).abs.max (hCont_coord 1).abs))
      refine hCont_bic.comp (hCont_u.prodMk hCont_s.continuousOn) ?_
      rintro x ⟨hx, hr1⟩
      exact ⟨(hRim_u_spec _ (hMaps_qrim x hx hr1)).1, by linarith [hx.1], by linarith⟩
    have hCont_Ehat : ContinuousOn E_hat ssbcPlugBox := by
      have hPlug_union : ssbcPlugBox = closedCube3 1 ∪ A_ann := by
        ext x; simp only [ssbcPlugBox, closedCube3, A_ann, Set.mem_setOf_eq, Set.mem_union]
        constructor
        · rintro ⟨hxy, hz⟩
          by_cases hr : max (|x 0|) (|x 1|) ≤ 1
          · left; intro i; fin_cases i
            · exact le_trans (le_max_left _ _) hr
            · exact le_trans (le_max_right _ _) hr
            · exact hz
          · exact Or.inr ⟨⟨hxy, hz⟩, by linarith⟩
        · rintro (hc | ⟨hp, _⟩)
          · exact ⟨max_le (le_trans (hc 0) (by norm_num)) (le_trans (hc 1) (by norm_num)), hc 2⟩
          · exact hp
      have hCl_cube1 : IsClosed (closedCube3 1) := by rw [← hBox11_set]; exact hClosed_poly _
      have hCl_Aann : IsClosed A_ann := by
        have : A_ann = polyCellSet (ssbccpBoxCell 2 1) ∩ {x : R3 | 1 ≤ max (|x 0|) (|x 1|)} := by
          rw [hBox21_set]; rfl
        rw [this]
        exact (hClosed_poly _).inter
          (isClosed_le continuous_const ((hCont_coord 0).abs.max (hCont_coord 1).abs))
      rw [hPlug_union]
      exact ContinuousOn.union_of_isClosed
        (hHandle.1.1.congr hEqOn_Ehat_cube)
        (hCont_Fann.congr (fun x hx => hEqOn_Ehat_ann x hx.1 hx.2))
        hCl_cube1 hCl_Aann

    
    let mkAff3 : (R3 →ᵃ[ℝ] ℝ) → (R3 →ᵃ[ℝ] ℝ) → (R3 →ᵃ[ℝ] ℝ) → (R3 →ᵃ[ℝ] R3) :=
      fun f0 f1 f2 => {
        toFun := fun x => BraidClosure.mkR3 (f0 x) (f1 x) (f2 x)
        linear := {
          toFun := fun v => BraidClosure.mkR3 (f0.linear v) (f1.linear v) (f2.linear v)
          map_add' := fun u v => by ext i; fin_cases i <;> simp [BraidClosure.mkR3]
          map_smul' := fun r v => by ext i; fin_cases i <;> simp [BraidClosure.mkR3]
        }
        map_vadd' := fun p v => by
          have hv0 : f0 (v + p) = f0.linear v + f0 p := by simpa [vadd_eq_add] using f0.map_vadd p v
          have hv1 : f1 (v + p) = f1.linear v + f1 p := by simpa [vadd_eq_add] using f1.map_vadd p v
          have hv2 : f2 (v + p) = f2.linear v + f2 p := by simpa [vadd_eq_add] using f2.map_vadd p v
          ext i; fin_cases i <;> simp [BraidClosure.mkR3, hv0, hv1, hv2]
      }
    have hMkAff3_val : ∀ (f0 f1 f2 : R3 →ᵃ[ℝ] ℝ) (x : R3),
        mkAff3 f0 f1 f2 x = BraidClosure.mkR3 (f0 x) (f1 x) (f2 x) := fun _ _ _ _ => rfl
    let coordAff : Fin 3 → (R3 →ᵃ[ℝ] ℝ) := fun i => {
      toFun := fun x => x i
      linear := { toFun := fun v => v i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      map_vadd' := fun _ _ => rfl
    }
    let coordFinAff : ∀ {n₀ : ℕ}, Fin n₀ → ((Fin n₀ → ℝ) →ᵃ[ℝ] ℝ) := fun {n₀} i => {
      toFun := fun w => w i
      linear := { toFun := fun w => w i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      map_vadd' := fun _ _ => rfl
    }
    let halfspaceLe : (R3 →ᵃ[ℝ] ℝ) → ℝ → R3 × ℝ := fun f c =>
      (BraidClosure.mkR3 (f.linear (BraidClosure.mkR3 1 0 0))
                         (f.linear (BraidClosure.mkR3 0 1 0))
                         (f.linear (BraidClosure.mkR3 0 0 1)), c - f 0)
    have hHalf_iff : ∀ (f : R3 →ᵃ[ℝ] ℝ) (c : ℝ) (x : R3),
        inner ℝ (halfspaceLe f c).1 x ≤ (halfspaceLe f c).2 ↔ f x ≤ c := by
      intro f c x
      have hfx : f x = f.linear x + f 0 := by simpa [vadd_eq_add] using f.map_vadd 0 x
      have hlin : f.linear x = x 0 * f.linear (BraidClosure.mkR3 1 0 0) +
          x 1 * f.linear (BraidClosure.mkR3 0 1 0) +
          x 2 * f.linear (BraidClosure.mkR3 0 0 1) := by
        conv_lhs => rw [hR3_decomp x]
        simp [map_add, map_smul, smul_eq_mul]
      dsimp only [halfspaceLe]
      rw [hInnerMk, hfx, hlin]
      constructor <;> intro h <;> linarith
    let pullbackCell3 : (R3 →ᵃ[ℝ] R3) → PolyCell3 → PolyCell3 := fun G H =>
      H.map fun p =>
        (BraidClosure.mkR3
          (inner ℝ p.1 (G.linear (BraidClosure.mkR3 1 0 0)))
          (inner ℝ p.1 (G.linear (BraidClosure.mkR3 0 1 0)))
          (inner ℝ p.1 (G.linear (BraidClosure.mkR3 0 0 1))),
         p.2 - inner ℝ p.1 (G 0))
    have hPull_iff : ∀ (G : R3 →ᵃ[ℝ] R3) (H : PolyCell3) (x : R3),
        x ∈ polyCellSet (pullbackCell3 G H) ↔ G x ∈ polyCellSet H := by
      intro G H x
      simp only [polyCellSet, pullbackCell3, Set.mem_setOf_eq, List.mem_map]
      have hGx : G x = x 0 • G.linear (BraidClosure.mkR3 1 0 0) +
          x 1 • G.linear (BraidClosure.mkR3 0 1 0) +
          x 2 • G.linear (BraidClosure.mkR3 0 0 1) + G 0 := by
        have h1 : G x = G.linear x + G 0 := by simpa [vadd_eq_add] using G.map_vadd 0 x
        rw [h1]; conv_lhs => rw [hR3_decomp x]
        simp [map_add, map_smul]
      have hInn : ∀ v : R3,
          inner ℝ (BraidClosure.mkR3 (inner ℝ v (G.linear (BraidClosure.mkR3 1 0 0)))
                                     (inner ℝ v (G.linear (BraidClosure.mkR3 0 1 0)))
                                     (inner ℝ v (G.linear (BraidClosure.mkR3 0 0 1)))) x =
          inner ℝ v (G x) - inner ℝ v (G 0) := by
        intro v; rw [hInnerMk, hGx]; simp only [inner_add_right, inner_smul_right]; ring
      constructor
      · intro hx p hp
        have hq := hx _ ⟨p, hp, rfl⟩
        dsimp only at hq
        linarith [hInn p.1]
      · rintro hGx_mem q ⟨p, hp, hqp⟩
        subst hqp
        dsimp only
        linarith [hGx_mem p hp, hInn p.1]

    let P_prism : Set R3 := pecsStdTriPrism3 (-2) 2
    have hTri_distinct : ∀ f ∈ S.tris, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.1 ≠ f.2.2 := by
      intro f hf
      have hcard : (pbtcTriFinset f).card = 3 := hOri_a.2.2.1 f hf
      dsimp [pbtcTriFinset] at hcard
      refine ⟨?_, ?_, ?_⟩
      · intro hEq
        have hset : ({f.1, f.2.1, f.2.2} : Finset (Fin S.n)) = insert f.2.1 {f.2.2} := by
          ext v; simp only [Finset.mem_insert, Finset.mem_singleton, hEq]; tauto
        rw [hset] at hcard
        have hle := Finset.card_insert_le f.2.1 ({f.2.2} : Finset (Fin S.n))
        rw [Finset.card_singleton] at hle; omega
      · intro hEq
        have hset : ({f.1, f.2.1, f.2.2} : Finset (Fin S.n)) = insert f.1 {f.2.2} := by
          ext v; simp only [Finset.mem_insert, Finset.mem_singleton, hEq]; tauto
        rw [hset] at hcard
        have hle := Finset.card_insert_le f.1 ({f.2.2} : Finset (Fin S.n))
        rw [Finset.card_singleton] at hle; omega
      · intro hEq
        have hset : ({f.1, f.2.1, f.2.2} : Finset (Fin S.n)) = insert f.2.1 {f.2.2} := by
          ext v; simp only [Finset.mem_insert, Finset.mem_singleton, hEq]; tauto
        rw [hset] at hcard
        have hle := Finset.card_insert_le f.2.1 ({f.2.2} : Finset (Fin S.n))
        rw [Finset.card_singleton] at hle; omega
    have hTriEmbed_coords : ∀ f ∈ S.tris, ∀ y : R3,
        (pecsStdTriEmbed S.n f y) f.1 = 1 - y 0 - y 1 ∧
        (pecsStdTriEmbed S.n f y) f.2.1 = y 0 ∧
        (pecsStdTriEmbed S.n f y) f.2.2 = y 1 := by
      intro f hf y
      rcases hTri_distinct f hf with ⟨h12, h23, h13⟩
      unfold pecsStdTriEmbed
      exact ⟨by simp [Pi.single_apply, h12, h13],
        by simp [Pi.single_apply, Ne.symm h12, h23],
        by simp [Pi.single_apply, Ne.symm h13, Ne.symm h23]⟩
    have hTriEmbed_mem : ∀ f ∈ S.tris, ∀ y ∈ P_prism,
        pecsStdTriEmbed S.n f y ∈ zhSimplexCarrier S.n (pbtcTriFinset f) := by
      rintro f hf y ⟨hy0, hy1, hysum, _, _⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i; unfold pecsStdTriEmbed
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hs : ∀ v : Fin S.n, 0 ≤ (Pi.single v (1 : ℝ) : Fin S.n → ℝ) i := by
          intro v; simp only [Pi.single_apply]; split_ifs <;> norm_num
        nlinarith [hs f.1, hs f.2.1, hs f.2.2]
      · unfold pecsStdTriEmbed
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hs1 : ∀ v : Fin S.n, ∑ i : Fin S.n, (Pi.single v (1 : ℝ) : Fin S.n → ℝ) i = 1 :=
          fun v => by simp
        rw [hs1, hs1, hs1]; ring
      · intro i hi
        unfold pecsStdTriEmbed
        simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rcases hi with ⟨h1, h2, h3⟩
        simp [Pi.single_apply, show i ≠ f.1 from h1, show i ≠ f.2.1 from h2, show i ≠ f.2.2 from h3]
    have hTriEmbed_surj : ∀ f ∈ S.tris, ∀ u₀ ∈ zhSimplexCarrier S.n (pbtcTriFinset f),
        let y₀ := BraidClosure.mkR3 (u₀ f.2.1) (u₀ f.2.2) 1
        y₀ ∈ P_prism ∧ pecsStdTriEmbed S.n f y₀ = u₀ := by
      rintro f hf u₀ ⟨hu0_nonneg, hu0_sum, hu0_supp⟩ y₀
      rcases hTri_distinct f hf with ⟨h12, h23, h13⟩
      have hsum3 : u₀ f.1 + u₀ f.2.1 + u₀ f.2.2 = 1 := by
        have hsub : ∑ i ∈ pbtcTriFinset f, u₀ i = ∑ i : Fin S.n, u₀ i :=
          Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hu0_supp i hi)
        rw [hu0_sum] at hsub
        dsimp [pbtcTriFinset] at hsub
        rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
          Finset.sum_singleton] at hsub
        linarith
      have hy0_0 : y₀ 0 = u₀ f.2.1 := (hMkR3_coord _ _ _).1
      have hy0_1 : y₀ 1 = u₀ f.2.2 := (hMkR3_coord _ _ _).2.1
      have hy0_2 : y₀ 2 = 1 := (hMkR3_coord _ _ _).2.2
      have hy_prism : y₀ ∈ P_prism := ⟨hy0_0 ▸ hu0_nonneg _, hy0_1 ▸ hu0_nonneg _,
        by rw [hy0_0, hy0_1]; linarith [hu0_nonneg f.1], by rw [hy0_2]; norm_num, by rw [hy0_2]; norm_num⟩
      refine ⟨hy_prism, ?_⟩
      ext i
      by_cases hi1 : i = f.1
      · subst hi1; rw [(hTriEmbed_coords f hf y₀).1, hy0_0, hy0_1]; linarith
      · by_cases hi2 : i = f.2.1
        · subst hi2; rw [(hTriEmbed_coords f hf y₀).2.1, hy0_0]
        · by_cases hi3 : i = f.2.2
          · subst hi3; rw [(hTriEmbed_coords f hf y₀).2.2, hy0_1]
          · have hnot : i ∉ pbtcTriFinset f := by simp [pbtcTriFinset, hi1, hi2, hi3]
            rw [(hTriEmbed_mem f hf y₀ hy_prism).2.2 i hnot, hu0_supp i hnot]

    let ψ_of : (Fin S.n × Fin S.n × Fin S.n) → R3 → (Fin N.n → ℝ) :=
      fun f y => bic_fam j_a (pecsStdTriEmbed S.n f y, y 2)
    have hInj_ψ : ∀ f ∈ S.tris, Set.InjOn (ψ_of f) P_prism := by
      intro f hf y₁ hy₁ y₂ hy₂ hEq
      have hq₁ : (pecsStdTriEmbed S.n f y₁, y₁ 2) ∈ Dom₂ :=
        ⟨⟨f, hf, hTriEmbed_mem f hf y₁ hy₁⟩, hy₁.2.2.2.1, hy₁.2.2.2.2⟩
      have hq₂ : (pecsStdTriEmbed S.n f y₂, y₂ 2) ∈ Dom₂ :=
        ⟨⟨f, hf, hTriEmbed_mem f hf y₂ hy₂⟩, hy₂.2.2.2.1, hy₂.2.2.2.2⟩
      have hpair := hInj_bic hq₁ hq₂ hEq
      have hemb : pecsStdTriEmbed S.n f y₁ = pecsStdTriEmbed S.n f y₂ := congrArg Prod.fst hpair
      have hz : y₁ 2 = y₂ 2 := congrArg Prod.snd hpair
      have hx0 : y₁ 0 = y₂ 0 := by
        rw [← (hTriEmbed_coords f hf y₁).2.1, hemb, (hTriEmbed_coords f hf y₂).2.1]
      have hx1 : y₁ 1 = y₂ 1 := by
        rw [← (hTriEmbed_coords f hf y₁).2.2, hemb, (hTriEmbed_coords f hf y₂).2.2]
      ext i; fin_cases i <;> assumption

    have hPrismCellData : ∀ f ∈ S.tris,
        ∃ cellPairs : List (PolyCell3 × (R3 →ᵃ[ℝ] (Fin N.n → ℝ)) × ((Fin N.n → ℝ) →ᵃ[ℝ] R3)),
          (∀ y ∈ P_prism, ∃ t ∈ cellPairs, y ∈ polyCellSet t.1) ∧
          (∀ t ∈ cellPairs,
            polyCellSet t.1 ⊆ P_prism ∧
            Set.EqOn (ψ_of f) t.2.1 (polyCellSet t.1) ∧
            (∀ y : R3, t.2.2 (t.2.1 y) = y)) := by
      intro f hf
      obtain ⟨_, cells_f, hPart_f, hAff_f⟩ := hPA_prism f hf
      have hInvEx : ∀ H ∈ cells_f,
          ∃ (M_H : R3 →ᵃ[ℝ] (Fin N.n → ℝ)) (B_H : (Fin N.n → ℝ) →ᵃ[ℝ] R3),
            polyCellSet H ⊆ P_prism ∧
            Set.EqOn (ψ_of f) M_H (polyCellSet H) ∧
            (∀ y : R3, B_H (M_H y) = y) := by
        intro H hH
        obtain ⟨M_H, hEq_M⟩ := hAff_f H hH
        have hSub_H : polyCellSet H ⊆ P_prism := fun y hy => by
          dsimp [P_prism]; rw [hPart_f.2.2]; exact ⟨H, hH, hy⟩
        obtain ⟨y_star, hy_int⟩ := hPart_f.1 H hH
        obtain ⟨ρ, hρ_pos, hBall_int⟩ := Metric.isOpen_iff.mp isOpen_interior y_star hy_int
        have hBall_sub : Metric.ball y_star ρ ⊆ polyCellSet H := hBall_int.trans interior_subset
        have hKer : M_H.linear.ker = ⊥ := by
          rw [LinearMap.ker_eq_bot]
          intro v₁ v₂ hLinEq
          by_contra hne
          let v : R3 := v₁ - v₂
          have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
          have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
          have hMv : M_H.linear v = 0 := by simp [v, map_sub, hLinEq]
          let t : ℝ := ρ / (2 * ‖v‖)
          have ht_pos : 0 < t := div_pos hρ_pos (by linarith)
          let y' : R3 := y_star + t • v
          have hy_star_mem : y_star ∈ polyCellSet H := hBall_sub (Metric.mem_ball_self hρ_pos)
          have hy'_mem : y' ∈ polyCellSet H := by
            refine hBall_sub ?_
            rw [Metric.mem_ball, dist_eq_norm]
            have hdiff : y' - y_star = t • v := by simp [y']
            rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
            have : t * ‖v‖ = ρ / 2 := by dsimp [t]; field_simp [ne_of_gt hv_norm]
            linarith
          have hM_eq : M_H y' = M_H y_star := by
            have h1 : M_H (t • v + y_star) = M_H.linear (t • v) + M_H y_star := by
              simpa [vadd_eq_add] using M_H.map_vadd y_star (t • v)
            dsimp [y']
            rw [add_comm y_star (t • v), h1, map_smul, hMv, smul_zero, zero_add]
          have hψ_eq : ψ_of f y' = ψ_of f y_star :=
            (hEq_M hy'_mem).trans (hM_eq.trans (hEq_M hy_star_mem).symm)
          have hy_eq : y' = y_star := hInj_ψ f hf (hSub_H hy'_mem) (hSub_H hy_star_mem) hψ_eq
          have htv : t • v = 0 := by
            calc t • v = y' - y_star := by simp [y']
              _ = 0 := by rw [hy_eq, sub_self]
          exact hv_ne ((smul_eq_zero.mp htv).resolve_left (ne_of_gt ht_pos))
        obtain ⟨L_inv, hLeft_L⟩ := LinearMap.exists_leftInverse_of_injective M_H.linear hKer
        let B_H : (Fin N.n → ℝ) →ᵃ[ℝ] R3 :=
          L_inv.toAffineMap + AffineMap.const ℝ (Fin N.n → ℝ) (- L_inv (M_H 0))
        refine ⟨M_H, B_H, hSub_H, hEq_M, ?_⟩
        intro y
        have hMy : M_H y = M_H.linear y + M_H 0 := by simpa [vadd_eq_add] using M_H.map_vadd 0 y
        have hLy : L_inv (M_H.linear y) = y := LinearMap.congr_fun hLeft_L y
        change L_inv (M_H y) + (- L_inv (M_H 0)) = y
        rw [hMy, map_add, hLy]; abel
      refine ⟨cells_f.attach.map (fun ⟨H, hH⟩ =>
        (H, Classical.choose (hInvEx H hH),
         Classical.choose (Classical.choose_spec (hInvEx H hH)))), ?_, ?_⟩
      · intro y hy; dsimp [P_prism] at hy; rw [hPart_f.2.2] at hy; rcases hy with ⟨H, hH, hyH⟩
        exact ⟨_, List.mem_map_of_mem (List.mem_attach _ ⟨H, hH⟩), hyH⟩
      · rintro t ht; rcases List.mem_map.mp ht with ⟨⟨H, hH⟩, _, rfl⟩
        exact Classical.choose_spec (Classical.choose_spec (hInvEx H hH))

    let cellPairs_of : (f : Fin S.n × Fin S.n × Fin S.n) → f ∈ S.tris →
        List (PolyCell3 × (R3 →ᵃ[ℝ] (Fin N.n → ℝ)) × ((Fin N.n → ℝ) →ᵃ[ℝ] R3)) :=
      fun f hf => Classical.choose (hPrismCellData f hf)
    have hCellPairs_spec : ∀ (f : Fin S.n × Fin S.n × Fin S.n) (hf : f ∈ S.tris),
        (∀ y ∈ P_prism, ∃ t ∈ cellPairs_of f hf, y ∈ polyCellSet t.1) ∧
        (∀ t ∈ cellPairs_of f hf,
          polyCellSet t.1 ⊆ P_prism ∧
          Set.EqOn (ψ_of f) t.2.1 (polyCellSet t.1) ∧
          (∀ y : R3, t.2.2 (t.2.1 y) = y)) :=
      fun f hf => Classical.choose_spec (hPrismCellData f hf)

    obtain ⟨_, cells_EN, hPart_EN, hAff_EN⟩ := hHandle.1
    let pairs_EN : List (PolyCell3 × (R3 →ᵃ[ℝ] (Fin N.n → ℝ))) :=
      cells_EN.attach.map fun ⟨C, hC⟩ => (C, Classical.choose (hAff_EN C hC))
    have hPairsEN_cover : ∀ x ∈ closedCube3 1, ∃ q ∈ pairs_EN, x ∈ polyCellSet q.1 := by
      intro x hx; rw [hPart_EN.2.2] at hx; rcases hx with ⟨C, hC, hxC⟩
      exact ⟨_, List.mem_map_of_mem (List.mem_attach _ ⟨C, hC⟩), hxC⟩
    have hPairsEN_eq : ∀ q ∈ pairs_EN, Set.EqOn E_N q.2 (polyCellSet q.1) := by
      rintro q hq; rcases List.mem_map.mp hq with ⟨⟨C, hC⟩, _, rfl⟩
      exact Classical.choose_spec (hAff_EN C hC)

    let pieces_core : List (PolyCell3 × (R3 →ᵃ[ℝ] (Fin N.n → ℝ))) :=
      pairs_EN.map fun q => (q.1 ++ ssbccpBoxCell 1 1, q.2)
    let zEq1Cell : PolyCell3 := [halfspaceLe (coordAff 2) 1, halfspaceLe (-(coordAff 2)) (-1)]
    have hzEq1_iff : ∀ y : R3, y ∈ polyCellSet zEq1Cell ↔ y 2 = 1 := by
      intro y
      simp only [zEq1Cell, polyCellSet, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, hHalf_iff]
      change (y 2 ≤ 1 ∧ -(y 2) ≤ -1) ↔ y 2 = 1
      exact ⟨fun h => by linarith [h.1, h.2], fun h => by rw [h]; norm_num⟩

    let vecZeroCell : (R3 →ᵃ[ℝ] (Fin N.n → ℝ)) → PolyCell3 := fun Ψ =>
      (List.finRange N.n).flatMap fun i =>
        let ψ_i : R3 →ᵃ[ℝ] ℝ := (coordFinAff i).comp Ψ
        [halfspaceLe ψ_i 0, halfspaceLe (-ψ_i) 0]
    have hVecZero_iff : ∀ (Ψ : R3 →ᵃ[ℝ] (Fin N.n → ℝ)) (x : R3),
        x ∈ polyCellSet (vecZeroCell Ψ) ↔ Ψ x = 0 := by
      intro Ψ x
      simp only [vecZeroCell, polyCellSet, Set.mem_setOf_eq, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro hx; ext i; simp only [Pi.zero_apply]
        have h1 : ((coordFinAff i).comp Ψ) x ≤ 0 := (hHalf_iff _ 0 x).mp (hx _ ⟨i, Or.inl rfl⟩)
        have h2 : (-((coordFinAff i).comp Ψ)) x ≤ 0 := (hHalf_iff _ 0 x).mp (hx _ ⟨i, Or.inr rfl⟩)
        change Ψ x i ≤ 0 at h1; change -(Ψ x i) ≤ 0 at h2; linarith
      · rintro h0 p ⟨i, rfl | rfl⟩ <;> rw [hHalf_iff]
        · change Ψ x i ≤ 0; rw [h0]; simp
        · change -(Ψ x i) ≤ 0; rw [h0]; simp

    let mkOuterPiece :
        (PolyCell3 × (R3 →ᵃ[ℝ] R3) × (R3 →ᵃ[ℝ] ℝ)) →
        (PolyCell3 × (R3 →ᵃ[ℝ] (Fin N.n → ℝ))) →
        (PolyCell3 × (R3 →ᵃ[ℝ] (Fin N.n → ℝ)) × ((Fin N.n → ℝ) →ᵃ[ℝ] R3)) →
        (PolyCell3 × (R3 →ᵃ[ℝ] (Fin N.n → ℝ)) × ((Fin N.n → ℝ) →ᵃ[ℝ] R3)) →
        PolyCell3 × (R3 →ᵃ[ℝ] (Fin N.n → ℝ)) :=
      fun p qEN t1 t2 =>
        let T_k := p.1; let Q_k := p.2.1; let σ_k := p.2.2
        let C := qEN.1; let A_C := qEN.2
        let H := t1.1; let M_H := t1.2.1; let B_H := t1.2.2
        let H' := t2.1; let M_H' := t2.2.1
        let Y_aff : R3 →ᵃ[ℝ] R3 := B_H.comp (A_C.comp Q_k)
        let Φ : R3 →ᵃ[ℝ] R3 := mkAff3 ((coordAff 0).comp Y_aff) ((coordAff 1).comp Y_aff) σ_k
        let K : PolyCell3 :=
          T_k ++ pullbackCell3 Q_k C ++
          vecZeroCell (M_H.comp Y_aff - A_C.comp Q_k) ++
          pullbackCell3 Y_aff (H ++ zEq1Cell) ++
          pullbackCell3 Φ H'
        (K, M_H'.comp Φ)

    let pieces_outer : List (PolyCell3 × (R3 →ᵃ[ℝ] (Fin N.n → ℝ))) :=
      pieces_ann.flatMap fun p =>
        pairs_EN.flatMap fun qEN =>
          S.tris.attach.flatMap fun ⟨f, hf⟩ =>
            (cellPairs_of f hf).flatMap fun t1 =>
              (cellPairs_of f hf).map fun t2 =>
                mkOuterPiece p qEN t1 t2

    have hCover_all : ∀ x ∈ polyCellSet (ssbccpBoxCell 2 1),
        ∃ pair ∈ pieces_core ++ pieces_outer, x ∈ polyCellSet pair.1 := by
      intro x hxBox
      have hxPlug : x ∈ ssbcPlugBox := by rwa [← hBox21_set]
      by_cases hr : max (|x 0|) (|x 1|) ≤ 1
      · have hxCube1 : x ∈ closedCube3 1 := fun i => by
          fin_cases i
          · exact le_trans (le_max_left _ _) hr
          · exact le_trans (le_max_right _ _) hr
          · exact hxPlug.2
        obtain ⟨qEN, hqEN, hxC⟩ := hPairsEN_cover x hxCube1
        refine ⟨(qEN.1 ++ ssbccpBoxCell 1 1, qEN.2),
          List.mem_append_left _ (List.mem_map_of_mem hqEN), ?_⟩
        rw [hPoly_append, hBox11_set]; exact ⟨hxC, hxCube1⟩
      · have hr1 : 1 ≤ max (|x 0|) (|x 1|) := by linarith
        obtain ⟨p, hp, hxTk⟩ := hAnn_cover x hxPlug hr1
        have hev := hAnn_eval p hp x hxTk
        obtain ⟨qEN, hqEN, hQxC⟩ := hPairsEN_cover (p.2.1 x) hev.2.2.2.1.1
        have hAC_eq : qEN.2 (p.2.1 x) = E_N (p.2.1 x) := (hPairsEN_eq qEN hqEN hQxC).symm
        rcases hHandle.2.2.2.2.2.1 _ hev.2.2.2.1.1 hev.2.2.2.1.2 with ⟨⟨u₀, s₀⟩, ⟨hu₀, hs₀⟩, hEN_u0⟩
        have hs1 : s₀ = 1 := hs₀; subst hs1
        rcases hu₀ with ⟨f, hf, hu0_simp⟩
        obtain ⟨hy0_prism, hy0_emb⟩ := hTriEmbed_surj f hf u₀ hu0_simp
        let y₀ : R3 := BraidClosure.mkR3 (u₀ f.2.1) (u₀ f.2.2) 1
        obtain ⟨t1, ht1, hy0_H⟩ := (hCellPairs_spec f hf).1 y₀ hy0_prism
        obtain ⟨_, hEq_t1, hLeft_t1⟩ := (hCellPairs_spec f hf).2 t1 ht1
        have hM_y0 : t1.2.1 y₀ = qEN.2 (p.2.1 x) := by
          rw [← hEq_t1 hy0_H]; dsimp [ψ_of]
          have hy0_2 : y₀ 2 = 1 := (hMkR3_coord _ _ _).2.2
          rw [hy0_emb, hy0_2, hEN_u0, hAC_eq]
        let Y_aff : R3 →ᵃ[ℝ] R3 := t1.2.2.comp (qEN.2.comp p.2.1)
        have hYx_eq : Y_aff x = y₀ := by
          change t1.2.2 (qEN.2 (p.2.1 x)) = y₀; rw [← hM_y0, hLeft_t1 y₀]
        let Φ : R3 →ᵃ[ℝ] R3 := mkAff3 ((coordAff 0).comp Y_aff) ((coordAff 1).comp Y_aff) p.2.2
        have hΦ_val : Φ x = BraidClosure.mkR3 (y₀ 0) (y₀ 1) (p.2.2 x) := by
          rw [hMkAff3_val]
          change BraidClosure.mkR3 ((Y_aff x) 0) ((Y_aff x) 1) (p.2.2 x) = _
          rw [hYx_eq]
        have hΦ_prism : Φ x ∈ P_prism := by
          have hc := hMkR3_coord (y₀ 0) (y₀ 1) (p.2.2 x)
          rw [← hΦ_val] at hc
          rcases hev.2.2.2.2.2 with ⟨hsig_lo, hsig_hi⟩
          exact ⟨hc.1 ▸ hy0_prism.1, hc.2.1 ▸ hy0_prism.2.1, by rw [hc.1, hc.2.1]; exact hy0_prism.2.2.1,
            by rw [hc.2.2]; linarith, by rw [hc.2.2]; linarith⟩
        obtain ⟨t2, ht2, hΦ_H'⟩ := (hCellPairs_spec f hf).1 (Φ x) hΦ_prism
        refine ⟨mkOuterPiece p qEN t1 t2,
          List.mem_append_right _
            (List.mem_flatMap.mpr ⟨p, hp, List.mem_flatMap.mpr ⟨qEN, hqEN,
              List.mem_flatMap.mpr ⟨⟨f, hf⟩, List.mem_attach _ _,
                List.mem_flatMap.mpr ⟨t1, ht1, List.mem_map_of_mem ht2⟩⟩⟩⟩), ?_⟩
        dsimp only [mkOuterPiece]
        rw [hPoly_append, hPoly_append, hPoly_append, hPoly_append]
        refine ⟨⟨⟨⟨hxTk, (hPull_iff p.2.1 qEN.1 x).mpr hQxC⟩, ?_⟩, ?_⟩,
          (hPull_iff Φ t2.1 x).mpr hΦ_H'⟩
        · rw [hVecZero_iff]; change t1.2.1 (Y_aff x) - qEN.2 (p.2.1 x) = 0
          rw [hYx_eq, hM_y0, sub_self]
        · rw [hPull_iff, hPoly_append, hzEq1_iff, hYx_eq]
          exact ⟨hy0_H, (hMkR3_coord _ _ _).2.2⟩

    have hEqOn_all : ∀ pair ∈ pieces_core ++ pieces_outer,
        Set.EqOn E_hat pair.2 (polyCellSet (ssbccpBoxCell 2 1) ∩ polyCellSet pair.1) := by
      rintro pair hpair x ⟨hxBox, hxK⟩
      have hxPlug : x ∈ ssbcPlugBox := by rwa [← hBox21_set]
      rcases List.mem_append.mp hpair with hCore | hOuter
      · rcases List.mem_map.mp hCore with ⟨qEN, hqEN, rfl⟩
        rw [hPoly_append, hBox11_set] at hxK
        rw [hEhat_cube hxK.2]
        exact hPairsEN_eq qEN hqEN hxK.1
      · rcases List.mem_flatMap.mp hOuter with ⟨p, hp, h1⟩
        rcases List.mem_flatMap.mp h1 with ⟨qEN, hqEN, h2⟩
        rcases List.mem_flatMap.mp h2 with ⟨⟨f, hf⟩, _, h3⟩
        rcases List.mem_flatMap.mp h3 with ⟨t1, ht1, h4⟩
        rcases List.mem_map.mp h4 with ⟨t2, ht2, rfl⟩
        dsimp only [mkOuterPiece] at hxK ⊢
        rw [hPoly_append, hPoly_append, hPoly_append, hPoly_append] at hxK
        rcases hxK with ⟨⟨⟨⟨hxTk, hxQC⟩, hxZero⟩, hxYH⟩, hxΦH'⟩
        have hev := hAnn_eval p hp x hxTk
        have hQxC : p.2.1 x ∈ polyCellSet qEN.1 := (hPull_iff _ _ _).mp hxQC
        let Y_aff : R3 →ᵃ[ℝ] R3 := t1.2.2.comp (qEN.2.comp p.2.1)
        let Φ : R3 →ᵃ[ℝ] R3 := mkAff3 ((coordAff 0).comp Y_aff) ((coordAff 1).comp Y_aff) p.2.2
        have hM_eq_AC : t1.2.1 (Y_aff x) = qEN.2 (p.2.1 x) :=
          sub_eq_zero.mp ((hVecZero_iff _ x).mp hxZero)
        have hy_mem : Y_aff x ∈ polyCellSet t1.1 ∧ (Y_aff x) 2 = 1 := by
          have h := (hPull_iff Y_aff (t1.1 ++ zEq1Cell) x).mp hxYH
          rw [hPoly_append, hzEq1_iff] at h; exact h
        obtain ⟨hSub1, hEq1, _⟩ := (hCellPairs_spec f hf).2 t1 ht1
        obtain ⟨_, hEq2, _⟩ := (hCellPairs_spec f hf).2 t2 ht2
        have hy_prism : Y_aff x ∈ P_prism := hSub1 hy_mem.1
        have hEN_qrim : E_N (q_rim_fn x) = bic_fam j_a (pecsStdTriEmbed S.n f (Y_aff x), 1) := by
          calc E_N (q_rim_fn x)
              = E_N (p.2.1 x) := by rw [hev.2.2.1]
            _ = qEN.2 (p.2.1 x) := hPairsEN_eq qEN hqEN hQxC
            _ = t1.2.1 (Y_aff x) := hM_eq_AC.symm
            _ = ψ_of f (Y_aff x) := (hEq1 hy_mem.1).symm
            _ = bic_fam j_a (pecsStdTriEmbed S.n f (Y_aff x), 1) := by dsimp [ψ_of]; rw [hy_mem.2]
        have hu_inv : (ssbccpBicInvPair S_fam bic_fam j_a (E_N (q_rim_fn x))).1 =
            pecsStdTriEmbed S.n f (Y_aff x) := by
          rw [hEN_qrim, hBicInv_eq (pecsStdTriEmbed S.n f (Y_aff x), 1)
            ⟨⟨f, hf, hTriEmbed_mem f hf (Y_aff x) hy_prism⟩, by norm_num, by norm_num⟩]
        have hΦ_coords : (Φ x) 0 = (Y_aff x) 0 ∧ (Φ x) 1 = (Y_aff x) 1 ∧ (Φ x) 2 = p.2.2 x := by
          have hval : Φ x = BraidClosure.mkR3 ((Y_aff x) 0) ((Y_aff x) 1) (p.2.2 x) := hMkAff3_val _ _ _ x
          rw [hval]; exact hMkR3_coord _ _ _
        have hEmb_Φ : pecsStdTriEmbed S.n f (Φ x) = pecsStdTriEmbed S.n f (Y_aff x) := by
          unfold pecsStdTriEmbed; rw [hΦ_coords.1, hΦ_coords.2.1]
        have hΦ_mem : Φ x ∈ polyCellSet t2.1 := (hPull_iff Φ t2.1 x).mp hxΦH'
        rw [hEhat_ann x hxPlug hev.2.1, hu_inv, ← hEmb_Φ]
        calc bic_fam j_a (pecsStdTriEmbed S.n f (Φ x), 3 - 2 * max (|x 0|) (|x 1|))
            = ψ_of f (Φ x) := by dsimp [ψ_of]; congr 2; rw [hΦ_coords.2.2, hev.2.2.2.2.1]
          _ = t2.2.1 (Φ x) := hEq2 hΦ_mem
          _ = (t2.2.1.comp Φ) x := rfl

    have hPA := hEng.1 (ssbccpBoxCell 2 1) N.n E_hat (pieces_core ++ pieces_outer)
      hInt_plug (hBox21_set.symm ▸ hCont_Ehat) hCover_all hEqOn_all
    rwa [hBox21_set] at hPA

  
  
  
  have hPart3 :
      let S_orig : Fin m → Set (Fin N.n → ℝ) := fun j => pbtcPushLinear (ι_fam j) '' (S_fam j).carrier
      let E_hat := ssbccpEHat S_fam bic_fam j_a E_N
      Set.InjOn E_hat ssbcPlugBox ∧
      (∀ x ∈ closedCube3 1, E_hat x = E_N x) ∧
      Set.MapsTo E_hat ssbcPlugBox
        {w ∈ N.carrier \ N.bdryCarrier | pecsLinEval u_N w ∈ Set.Ioo c_in c_out} ∧
      (∀ x ∈ ssbcPlugBox, 1 ≤ max (|x 0|) (|x 1|) →
        E_hat x ∈ bic_fam j_a '' ((S_fam j_a).carrier ×ˢ Set.Icc (-1 : ℝ) 1)) ∧
      (∀ j : Fin m, j ≠ j_a →
        Disjoint (E_hat '' ssbcPlugBox) (bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc (-1 : ℝ) 1))) ∧
      (∀ x ∈ ssbcPlugBox, max (|x 0|) (|x 1|) = 3 / 2 → E_hat x ∈ S_orig j_a) ∧
      (∀ w ∈ S_orig j_a ∩ E_hat '' ssbcPlugBox,
        ∃ x ∈ ssbcPlugBox, max (|x 0|) (|x 1|) = 3 / 2 ∧ E_hat x = w) ∧
      (∀ q : ℝ × ℝ, max (|q.1|) (|q.2|) = 1 → ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∀ r ∈ Set.Icc (1 : ℝ) 2,
        let q_rim := BraidClosure.mkR3 q.1 q.2 z
        let xy := ssbccpISym2D r q
        let u := (ssbccpBicInvPair S_fam bic_fam j_a (E_N q_rim)).1
        u ∈ (S_fam j_a).carrier ∧ E_hat (BraidClosure.mkR3 xy.1 xy.2 z) = bic_fam j_a (u, 3 - 2 * r)) ∧
      (∀ x ∈ ssbcPlugBox,
        (max (|x 0|) (|x 1|) < 3 / 2 → E_hat x ∈ U_pos) ∧
        (3 / 2 < max (|x 0|) (|x 1|) → E_hat x ∈ U_neg)) := by
    let S := S_fam j_a
    let S_orig : Fin m → Set (Fin N.n → ℝ) := fun j => pbtcPushLinear (ι_fam j) '' (S_fam j).carrier
    let E_hat := ssbccpEHat S_fam bic_fam j_a E_N
    have hCube1_eq : ∀ x ∈ closedCube3 1, E_hat x = E_N x := fun x hx => hEqOn_Ehat_cube hx
    have hEhat_ann : ∀ x ∈ ssbcPlugBox, 1 ≤ max (|x 0|) (|x 1|) →
        E_hat x =
          bic_fam j_a ((ssbccpBicInvPair S_fam bic_fam j_a
            (E_N (BraidClosure.mkR3 (ssbccpRhoSym2D (x 0) (x 1)).1 (ssbccpRhoSym2D (x 0) (x 1)).2 (x 2)))).1,
            3 - 2 * max (|x 0|) (|x 1|)) := hEqOn_Ehat_ann

    have hRimEval : ∀ q : ℝ × ℝ, max (|q.1|) (|q.2|) = 1 →
        ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∀ r ∈ Set.Icc (1 : ℝ) 2,
        let q_rim := BraidClosure.mkR3 q.1 q.2 z
        let xy := ssbccpISym2D r q
        let u := (ssbccpBicInvPair S_fam bic_fam j_a (E_N q_rim)).1
        u ∈ S.carrier ∧ E_hat (BraidClosure.mkR3 xy.1 xy.2 z) = bic_fam j_a (u, 3 - 2 * r) := by
      intro q hq z hz r hr q_rim xy u
      have hqrim_mem : q_rim ∈ ssbcRimCube := by
        have hc : q_rim 0 = q.1 ∧ q_rim 1 = q.2 ∧ q_rim 2 = z := hMkR3_coord q.1 q.2 z
        refine ⟨?_, ?_⟩
        · intro i; fin_cases i
          · change |q_rim 0| ≤ 1; rw [hc.1]; exact hq ▸ le_max_left _ _
          · change |q_rim 1| ≤ 1; rw [hc.2.1]; exact hq ▸ le_max_right _ _
          · change |q_rim 2| ≤ 1; rw [hc.2.2]; exact abs_le.mpr hz
        · rw [hc.1, hc.2.1]; exact hq
      obtain ⟨hu_carr, _⟩ := hRim_u_spec q_rim hqrim_mem
      obtain ⟨hxy_r, hxy_rho, _⟩ := hISym_fwd r hr q hq
      let x := BraidClosure.mkR3 xy.1 xy.2 z
      have hxc : x 0 = xy.1 ∧ x 1 = xy.2 ∧ x 2 = z := hMkR3_coord xy.1 xy.2 z
      have hx_plug : x ∈ ssbcPlugBox := by
        dsimp [ssbcPlugBox]
        rw [hxc.1, hxc.2.1, hxc.2.2, hxy_r]
        exact ⟨hr.2, abs_le.mpr hz⟩
      have hx_r1 : 1 ≤ max (|x 0|) (|x 1|) := by rw [hxc.1, hxc.2.1, hxy_r]; exact hr.1
      refine ⟨hu_carr, ?_⟩
      change E_hat x = bic_fam j_a (u, 3 - 2 * r)
      rw [hEhat_ann x hx_plug hx_r1, hxc.1, hxc.2.1, hxc.2.2, hxy_r, hxy_rho]

    have hAnn_mem : ∀ x ∈ ssbcPlugBox, 1 ≤ max (|x 0|) (|x 1|) →
        E_hat x ∈ bic_fam j_a '' (S.carrier ×ˢ Set.Icc (-1 : ℝ) 1) := by
      intro x hx hr1
      rw [hEhat_ann x hx hr1]
      refine ⟨((ssbccpBicInvPair S_fam bic_fam j_a
          (E_N (BraidClosure.mkR3 (ssbccpRhoSym2D (x 0) (x 1)).1 (ssbccpRhoSym2D (x 0) (x 1)).2 (x 2)))).1,
          3 - 2 * max (|x 0|) (|x 1|)), ?_, rfl⟩
      exact ⟨(hRim_u_spec _ (hMaps_qrim x hx hr1)).1, by linarith [hx.1], by linarith⟩

    have hMaps_Ehat : Set.MapsTo E_hat ssbcPlugBox
        {w ∈ N.carrier \ N.bdryCarrier | pecsLinEval u_N w ∈ Set.Ioo c_in c_out} := by
      intro x hx
      by_cases hr : max (|x 0|) (|x 1|) ≤ 1
      · have hx1 : x ∈ closedCube3 1 := fun i => by
          fin_cases i
          · exact le_trans (le_max_left _ _) hr
          · exact le_trans (le_max_right _ _) hr
          · exact hx.2
        rw [hCube1_eq x hx1]
        exact ⟨(hHandle.2.2.1 hx1).1, hHandle.2.2.2.1 x hx1⟩
      · rcases hAnn_mem x hx (by linarith) with ⟨⟨u, s⟩, ⟨hu, hs_lo, hs_hi⟩, hEq⟩
        rw [← hEq]
        have hq2 : (u, s) ∈ S.carrier ×ˢ Set.Icc (-2 : ℝ) 2 := ⟨hu, by linarith, by linarith⟩
        exact ⟨hMaps_bic_a hq2, hBic_u j_a (u, s) hq2⟩

    have hCore_not_ann : ∀ x₁ ∈ ssbcPlugBox, ∀ x₂ ∈ ssbcPlugBox,
        max (|x₁ 0|) (|x₁ 1|) ≤ 1 → 1 < max (|x₂ 0|) (|x₂ 1|) → E_hat x₁ ≠ E_hat x₂ := by
      intro x₁ hx₁ x₂ hx₂ hr₁ hr₂ hEq
      have hx₁_cube : x₁ ∈ closedCube3 1 := fun i => by
        fin_cases i
        · exact le_trans (le_max_left _ _) hr₁
        · exact le_trans (le_max_right _ _) hr₁
        · exact hx₁.2
      rw [hCube1_eq x₁ hx₁_cube, hEhat_ann x₂ hx₂ (le_of_lt hr₂)] at hEq
      let q_rim₂ := BraidClosure.mkR3 (ssbccpRhoSym2D (x₂ 0) (x₂ 1)).1 (ssbccpRhoSym2D (x₂ 0) (x₂ 1)).2 (x₂ 2)
      let u₂ := (ssbccpBicInvPair S_fam bic_fam j_a (E_N q_rim₂)).1
      let s₂ := 3 - 2 * max (|x₂ 0|) (|x₂ 1|)
      have hu₂ : u₂ ∈ S.carrier := (hRim_u_spec _ (hMaps_qrim x₂ hx₂ (le_of_lt hr₂))).1
      have hs₂_hi : s₂ < 1 := by dsimp [s₂]; linarith
      have hs₂_lo : -1 ≤ s₂ := by dsimp [s₂]; linarith [hx₂.1]
      rcases lt_or_eq_of_le hs₂_lo with hs_gt | hs_eq
      · exact (hHandle.2.2.1 hx₁_cube).2
          (Set.mem_iUnion.mpr ⟨j_a, ⟨(u₂, s₂), ⟨hu₂, hs_gt, hs₂_hi⟩, hEq.symm⟩⟩)
      · have hmem_pm1 : E_N x₁ ∈ ⋃ j : Fin m, bic_fam j '' ((S_fam j).carrier ×ˢ ({-1, 1} : Set ℝ)) :=
          Set.mem_iUnion.mpr ⟨j_a, ⟨(u₂, -1), ⟨hu₂, by simp⟩, by rw [hs_eq, hEq]⟩⟩
        have hr₁_eq1 : max (|x₁ 0|) (|x₁ 1|) = 1 := (hHandle.2.2.2.2.1 x₁ hx₁_cube).mp hmem_pm1
        rcases hHandle.2.2.2.2.2.1 x₁ hx₁_cube hr₁_eq1 with ⟨⟨u₁, t₁⟩, ⟨hu₁, ht₁⟩, hEN_u1⟩
        have ht1_eq : t₁ = 1 := ht₁; subst ht1_eq
        have hbic_eq : bic_fam j_a (u₁, 1) = bic_fam j_a (u₂, s₂) := hEN_u1.trans hEq
        have hq1_mem : (u₁, (1 : ℝ)) ∈ (S_fam j_a).carrier ×ˢ Set.Icc (-2 : ℝ) 2 :=
          ⟨hu₁, by norm_num, by norm_num⟩
        have hq2_mem : (u₂, s₂) ∈ (S_fam j_a).carrier ×ˢ Set.Icc (-2 : ℝ) 2 :=
          ⟨hu₂, by linarith, by linarith⟩
        have h1_eq_s2 : (1 : ℝ) = s₂ := congrArg Prod.snd (hInj_bic hq1_mem hq2_mem hbic_eq)
        linarith

    have hInj_Ehat : Set.InjOn E_hat ssbcPlugBox := by
      intro x₁ hx₁ x₂ hx₂ hEq
      by_cases hr₁ : max (|x₁ 0|) (|x₁ 1|) ≤ 1
      · by_cases hr₂ : max (|x₂ 0|) (|x₂ 1|) ≤ 1
        · have hc₁ : x₁ ∈ closedCube3 1 := fun i => by
            fin_cases i
            · exact le_trans (le_max_left _ _) hr₁
            · exact le_trans (le_max_right _ _) hr₁
            · exact hx₁.2
          have hc₂ : x₂ ∈ closedCube3 1 := fun i => by
            fin_cases i
            · exact le_trans (le_max_left _ _) hr₂
            · exact le_trans (le_max_right _ _) hr₂
            · exact hx₂.2
          rw [hCube1_eq x₁ hc₁, hCube1_eq x₂ hc₂] at hEq
          exact hHandle.2.1 hc₁ hc₂ hEq
        · exact False.elim (hCore_not_ann x₁ hx₁ x₂ hx₂ hr₁ (not_le.mp hr₂) hEq)
      · by_cases hr₂ : max (|x₂ 0|) (|x₂ 1|) ≤ 1
        · exact False.elim (hCore_not_ann x₂ hx₂ x₁ hx₁ hr₂ (not_le.mp hr₁) hEq.symm)
        · have h1_gt : 1 < max (|x₁ 0|) (|x₁ 1|) := not_le.mp hr₁
          have h2_gt : 1 < max (|x₂ 0|) (|x₂ 1|) := not_le.mp hr₂
          rw [hEhat_ann x₁ hx₁ (le_of_lt h1_gt), hEhat_ann x₂ hx₂ (le_of_lt h2_gt)] at hEq
          obtain ⟨hu₁, hbic_u₁⟩ := hRim_u_spec _ (hMaps_qrim x₁ hx₁ (le_of_lt h1_gt))
          obtain ⟨hu₂, hbic_u₂⟩ := hRim_u_spec _ (hMaps_qrim x₂ hx₂ (le_of_lt h2_gt))
          let u₁ := (ssbccpBicInvPair S_fam bic_fam j_a
            (E_N (BraidClosure.mkR3 (ssbccpRhoSym2D (x₁ 0) (x₁ 1)).1 (ssbccpRhoSym2D (x₁ 0) (x₁ 1)).2 (x₁ 2)))).1
          let u₂ := (ssbccpBicInvPair S_fam bic_fam j_a
            (E_N (BraidClosure.mkR3 (ssbccpRhoSym2D (x₂ 0) (x₂ 1)).1 (ssbccpRhoSym2D (x₂ 0) (x₂ 1)).2 (x₂ 2)))).1
          have hq1_mem : (u₁, 3 - 2 * max (|x₁ 0|) (|x₁ 1|)) ∈ (S_fam j_a).carrier ×ˢ Set.Icc (-2 : ℝ) 2 :=
            ⟨hu₁, by linarith [hx₁.1], by linarith⟩
          have hq2_mem : (u₂, 3 - 2 * max (|x₂ 0|) (|x₂ 1|)) ∈ (S_fam j_a).carrier ×ˢ Set.Icc (-2 : ℝ) 2 :=
            ⟨hu₂, by linarith [hx₂.1], by linarith⟩
          have hpair := hInj_bic hq1_mem hq2_mem hEq
          have hu_eq := congrArg Prod.fst hpair
          have hs_eq := congrArg Prod.snd hpair
          dsimp only at hu_eq hs_eq
          have hr_eq : max (|x₁ 0|) (|x₁ 1|) = max (|x₂ 0|) (|x₂ 1|) := by linarith
          have hEN_eq := hbic_u₁.symm.trans ((congrArg (fun u => bic_fam j_a (u, 1)) hu_eq).trans hbic_u₂)
          have hqrim_eq := hHandle.2.1
            (hMaps_qrim x₁ hx₁ (le_of_lt h1_gt)).1
            (hMaps_qrim x₂ hx₂ (le_of_lt h2_gt)).1 hEN_eq
          have hc₁ := hMkR3_coord (ssbccpRhoSym2D (x₁ 0) (x₁ 1)).1 (ssbccpRhoSym2D (x₁ 0) (x₁ 1)).2 (x₁ 2)
          have hc₂ := hMkR3_coord (ssbccpRhoSym2D (x₂ 0) (x₂ 1)).1 (ssbccpRhoSym2D (x₂ 0) (x₂ 1)).2 (x₂ 2)
          have hq_eq : ssbccpRhoSym2D (x₁ 0) (x₁ 1) = ssbccpRhoSym2D (x₂ 0) (x₂ 1) := by
            ext
            · rw [← hc₁.1, ← hc₂.1]; exact congrArg (fun v : R3 => v 0) hqrim_eq
            · rw [← hc₁.2.1, ← hc₂.2.1]; exact congrArg (fun v : R3 => v 1) hqrim_eq
          have hz_eq : x₁ 2 = x₂ 2 := by
            rw [← hc₁.2.2, ← hc₂.2.2]; exact congrArg (fun v : R3 => v 2) hqrim_eq
          have hxy₁ := (hRho_inv (x₁ 0) (x₁ 1) (le_of_lt h1_gt) hx₁.1).2
          have hxy₂ := (hRho_inv (x₂ 0) (x₂ 1) (le_of_lt h2_gt) hx₂.1).2
          dsimp only at hxy₁ hxy₂
          rw [hr_eq, hq_eq, hxy₂] at hxy₁
          ext i; fin_cases i
          · exact congrArg Prod.fst hxy₁.symm
          · exact congrArg Prod.snd hxy₁.symm
          · exact hz_eq

    have hDisj_inact : ∀ j : Fin m, j ≠ j_a →
        Disjoint (E_hat '' ssbcPlugBox) (bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc (-1 : ℝ) 1)) := by
      intro j hj_ne
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨⟨v, s⟩, ⟨hv, hs_lo, hs_hi⟩, hEq⟩
      by_cases hr1 : 1 ≤ max (|x 0|) (|x 1|)
      · rcases hAnn_mem x hx hr1 with ⟨⟨u, t⟩, ⟨hu, ht_lo, ht_hi⟩, hEq_a⟩
        have hDisj2 := hSep.2.2.2.2.2.2.2.2.2.2.1 j_a j hj_ne.symm
        exact Set.disjoint_left.mp hDisj2
          ⟨(u, t), ⟨hu, by linarith, by linarith⟩, hEq_a⟩
          ⟨(v, s), ⟨hv, by linarith, by linarith⟩, hEq⟩
      · have hr_lt1 : max (|x 0|) (|x 1|) < 1 := not_le.mp hr1
        have hx_cube : x ∈ closedCube3 1 := fun i => by
          fin_cases i
          · exact le_of_lt (lt_of_le_of_lt (le_max_left _ _) hr_lt1)
          · exact le_of_lt (lt_of_le_of_lt (le_max_right _ _) hr_lt1)
          · exact hx.2
        rw [hCube1_eq x hx_cube] at hEq
        rcases lt_or_eq_of_le hs_lo with hs_gt | rfl
        · rcases lt_or_eq_of_le hs_hi with hs_lt | rfl
          · exact (hHandle.2.2.1 hx_cube).2
              (Set.mem_iUnion.mpr ⟨j, ⟨(v, s), ⟨hv, hs_gt, hs_lt⟩, hEq⟩⟩)
          · have hr_eq1 := (hHandle.2.2.2.2.1 x hx_cube).mp
              (Set.mem_iUnion.mpr ⟨j, ⟨(v, 1), ⟨hv, by simp⟩, hEq⟩⟩)
            linarith
        · have hr_eq1 := (hHandle.2.2.2.2.1 x hx_cube).mp
            (Set.mem_iUnion.mpr ⟨j, ⟨(v, -1), ⟨hv, by simp⟩, hEq⟩⟩)
          linarith

    have hWall_fwd : ∀ x ∈ ssbcPlugBox, max (|x 0|) (|x 1|) = 3 / 2 → E_hat x ∈ S_orig j_a := by
      intro x hx hr32
      have hr1 : 1 ≤ max (|x 0|) (|x 1|) := by linarith
      rw [hEhat_ann x hx hr1]
      have hzero : 3 - 2 * max (|x 0|) (|x 1|) = 0 := by linarith
      rw [hzero, hBic0_a _ (hRim_u_spec _ (hMaps_qrim x hx hr1)).1]
      exact ⟨_, (hRim_u_spec _ (hMaps_qrim x hx hr1)).1, rfl⟩

    have hWall_conv : ∀ w ∈ S_orig j_a ∩ E_hat '' ssbcPlugBox,
        ∃ x ∈ ssbcPlugBox, max (|x 0|) (|x 1|) = 3 / 2 ∧ E_hat x = w := by
      rintro w ⟨⟨u₀, hu₀, rfl⟩, ⟨x, hx, hEx⟩⟩
      by_cases hr1 : max (|x 0|) (|x 1|) ≤ 1
      · exfalso
        have hx_cube : x ∈ closedCube3 1 := fun i => by
          fin_cases i
          · exact le_trans (le_max_left _ _) hr1
          · exact le_trans (le_max_right _ _) hr1
          · exact hx.2
        rw [hCube1_eq x hx_cube, ← hBic0_a u₀ hu₀] at hEx
        exact (hHandle.2.2.1 hx_cube).2
          (Set.mem_iUnion.mpr ⟨j_a, ⟨(u₀, 0), ⟨hu₀, by norm_num, by norm_num⟩, hEx.symm⟩⟩)
      · have hr1' : 1 ≤ max (|x 0|) (|x 1|) := by linarith
        have hEx' := hEx
        rw [hEhat_ann x hx hr1', ← hBic0_a u₀ hu₀] at hEx'
        have hu := (hRim_u_spec _ (hMaps_qrim x hx hr1')).1
        let u_x := (ssbccpBicInvPair S_fam bic_fam j_a
          (E_N (BraidClosure.mkR3 (ssbccpRhoSym2D (x 0) (x 1)).1 (ssbccpRhoSym2D (x 0) (x 1)).2 (x 2)))).1
        have hqx_mem : (u_x, 3 - 2 * max (|x 0|) (|x 1|)) ∈ (S_fam j_a).carrier ×ˢ Set.Icc (-2 : ℝ) 2 :=
          ⟨hu, by linarith [hx.1], by linarith⟩
        have hq0_mem : (u₀, (0 : ℝ)) ∈ (S_fam j_a).carrier ×ˢ Set.Icc (-2 : ℝ) 2 :=
          ⟨hu₀, by norm_num, by norm_num⟩
        have hs_eq : 3 - 2 * max (|x 0|) (|x 1|) = 0 := congrArg Prod.snd
          (hInj_bic hqx_mem hq0_mem hEx')
        exact ⟨x, hx, by linarith, hEx⟩

    have hSides : ∀ x ∈ ssbcPlugBox,
        (max (|x 0|) (|x 1|) < 3 / 2 → E_hat x ∈ U_pos) ∧
        (3 / 2 < max (|x 0|) (|x 1|) → E_hat x ∈ U_neg) := by
      have hCube1_conv : Convex ℝ (closedCube3 1) := by
        intro x hx y hy a b ha hb hab i
        have h1 : |(a • x + b • y) i| = |a * x i + b * y i| := by simp
        rw [h1]
        calc |a * x i + b * y i|
            ≤ |a * x i| + |b * y i| := abs_add_le _ _
          _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
              (mul_le_mul_of_nonneg_left (hy i) hb)
          _ = 1 := by linarith
      let K_cube : Set (Fin N.n → ℝ) := E_N '' closedCube3 1
      have hPre_K : IsPreconnected K_cube := hCube1_conv.isPreconnected.image E_N hHandle.1.1
      obtain ⟨O_in, O_out, hOp_in, hOp_out, hUin_eq, hUout_eq⟩ := hSep.2.2.2.2.1
      have hDisj_U : Disjoint U_pos U_neg := by
        rcases hU_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hSep.2.2.2.2.2.1.symm
        · exact hSep.2.2.2.2.2.1
      have hCompl_U : N.carrier \ (⋃ j : Fin m, S_orig j) = U_pos ∪ U_neg := by
        rcases hU_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [Set.union_comm]; exact hSep.2.2.2.2.2.2.1
        · exact hSep.2.2.2.2.2.2.1
      have hOpen_pair : ∃ O_pos O_neg : Set (Fin N.n → ℝ),
          IsOpen O_pos ∧ IsOpen O_neg ∧ U_pos = O_pos ∩ N.carrier ∧ U_neg = O_neg ∩ N.carrier := by
        rcases hU_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨O_out, O_in, hOp_out, hOp_in, hUout_eq, hUin_eq⟩
        · exact ⟨O_in, O_out, hOp_in, hOp_out, hUin_eq, hUout_eq⟩
      obtain ⟨O_pos, O_neg, hOp_pos, hOp_neg, hUpos_eq, hUneg_eq⟩ := hOpen_pair
      have hK_sub_union : K_cube ⊆ U_pos ∪ U_neg := by
        rw [← hCompl_U]
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨(hHandle.2.2.1 hx).1.1, ?_⟩
        intro hmem_S
        rcases Set.mem_iUnion.mp hmem_S with ⟨j, u, hu, hEq_u⟩
        have hBic0_j := (hSep.2.2.2.2.2.2.2.2.2.1 j).2.2.2.2.2.2.2.1 u hu
        exact (hHandle.2.2.1 hx).2
          (Set.mem_iUnion.mpr ⟨j, ⟨(u, 0), ⟨hu, by norm_num, by norm_num⟩, hBic0_j.trans hEq_u⟩⟩)
      have hK_in_Upos : K_cube ⊆ U_pos := by
        intro w hw
        by_contra hnw
        have hw_Uneg : w ∈ U_neg := (hK_sub_union hw).resolve_left hnw
        let x₀ : R3 := BraidClosure.mkR3 1 0 0
        have hx₀_cube : x₀ ∈ closedCube3 1 := fun i => by fin_cases i <;> simp [x₀, BraidClosure.mkR3]
        have hx₀_rim : max (|x₀ 0|) (|x₀ 1|) = 1 := by simp [x₀, BraidClosure.mkR3]
        rcases hHandle.2.2.2.2.2.1 x₀ hx₀_cube hx₀_rim with ⟨⟨u₀, s₀⟩, ⟨hu₀, hs₀⟩, hEN_x0⟩
        have hs1 : s₀ = 1 := hs₀; subst hs1
        have hENx0_Upos : E_N x₀ ∈ U_pos := by
          rw [← hEN_x0]; exact (hSides_ja u₀ hu₀).2 1 ⟨by norm_num, by norm_num⟩
        have hSub_O : K_cube ⊆ O_pos ∪ O_neg := fun z hz => by
          rcases hK_sub_union hz with hzp | hzn
          · rw [hUpos_eq] at hzp; exact Or.inl hzp.1
          · rw [hUneg_eq] at hzn; exact Or.inr hzn.1
        have hHit_pos : (K_cube ∩ O_pos).Nonempty :=
          ⟨E_N x₀, ⟨x₀, hx₀_cube, rfl⟩, by rw [hUpos_eq] at hENx0_Upos; exact hENx0_Upos.1⟩
        have hHit_neg : (K_cube ∩ O_neg).Nonempty :=
          ⟨w, hw, by rw [hUneg_eq] at hw_Uneg; exact hw_Uneg.1⟩
        obtain ⟨z, hzK, hzOpos, hzOneg⟩ := hPre_K O_pos O_neg hOp_pos hOp_neg hSub_O hHit_pos hHit_neg
        have hz_carr : z ∈ N.carrier := by rcases hzK with ⟨x, hx, rfl⟩; exact (hHandle.2.2.1 hx).1.1
        exact Set.disjoint_left.mp hDisj_U
          (by rw [hUpos_eq]; exact ⟨hzOpos, hz_carr⟩)
          (by rw [hUneg_eq]; exact ⟨hzOneg, hz_carr⟩)
      intro x hx
      refine ⟨?_, ?_⟩
      · intro hlt
        by_cases hr1 : max (|x 0|) (|x 1|) ≤ 1
        · have hx_cube : x ∈ closedCube3 1 := fun i => by
            fin_cases i
            · exact le_trans (le_max_left _ _) hr1
            · exact le_trans (le_max_right _ _) hr1
            · exact hx.2
          rw [hCube1_eq x hx_cube]; exact hK_in_Upos ⟨x, hx_cube, rfl⟩
        · have hr1' : 1 ≤ max (|x 0|) (|x 1|) := by linarith
          rw [hEhat_ann x hx hr1']
          exact (hSides_ja _ (hRim_u_spec _ (hMaps_qrim x hx hr1')).1).2 _ ⟨by linarith, by linarith⟩
      · intro hgt
        have hr1' : 1 ≤ max (|x 0|) (|x 1|) := by linarith
        rw [hEhat_ann x hx hr1']
        exact (hSides_ja _ (hRim_u_spec _ (hMaps_qrim x hx hr1')).1).1 _
          ⟨by linarith [hx.1], by linarith⟩

    exact ⟨hInj_Ehat, hCube1_eq, hMaps_Ehat, hAnn_mem, hDisj_inact,
      hWall_fwd, hWall_conv, hRimEval, hSides⟩

  obtain ⟨hInj_Ehat, hCube1_eq, hMaps_Ehat, hAnn_mem, hDisj_inact,
    hWall_fwd, hWall_conv, hRimEval, hSides⟩ := hPart3

  
  
  
  have hPart4 :
      let S_orig : Fin m → Set (Fin N.n → ℝ) := fun j => pbtcPushLinear (ι_fam j) '' (S_fam j).carrier
      let E_hat := ssbccpEHat S_fam bic_fam j_a E_N
      let X_0 := ssbccpX0 S_fam ι_fam E_hat j_a
      let S_all := ssbccpSAll S_fam ι_fam E_hat j_a
      IsCompact X_0 ∧
      IsCompact S_all ∧
      (∀ w ∈ X_0,
        ∃ γ : ℝ → (Fin N.n → ℝ), ContinuousOn γ (Set.Icc (0 : ℝ) 1) ∧
          Set.MapsTo γ (Set.Icc (0 : ℝ) 1) X_0 ∧ γ 0 = w ∧
          (γ 1 ∈ E_hat '' ssbcLidPos ∨ γ 1 ∈ E_hat '' ssbcLidNeg)) ∧
      Disjoint X_0 (⋃ j ∈ (Finset.univ.erase j_a), S_orig j) := by
    let S := S_fam j_a
    let S_orig : Fin m → Set (Fin N.n → ℝ) := fun j => pbtcPushLinear (ι_fam j) '' (S_fam j).carrier
    let E_hat := ssbccpEHat S_fam bic_fam j_a E_N
    let X_rem := S_orig j_a \ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 1 / 2}
    let X_0 := ssbccpX0 S_fam ι_fam E_hat j_a
    let S_all := ssbccpSAll S_fam ι_fam E_hat j_a
    have hCont_Ehat : ContinuousOn E_hat ssbcPlugBox := hPA_Ehat.1

    have hCont_push : ∀ j : Fin m, Continuous (pbtcPushLinear (ι_fam j)) := by
      intro j
      change Continuous (fun u : Fin (S_fam j).n → ℝ => ∑ i, u i • Pi.single (ι_fam j i) (1 : ℝ))
      exact continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const
    have hComp_Sorig : ∀ j : Fin m, IsCompact (S_orig j) :=
      fun j => (hCompSurf (S_fam j)).image (hCont_push j)

    have hComp_Plug : IsCompact ssbcPlugBox := by
      have hComp_ball : IsCompact (Metric.closedBall (0 : R3) 4) := isCompact_closedBall 0 4
      have hCl_plug : IsClosed ssbcPlugBox := by rw [← hBox21_set]; exact hClosed_poly _
      refine IsCompact.of_isClosed_subset hComp_ball hCl_plug ?_
      rintro x ⟨hxy, hz⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have h0 : |x 0| ≤ 2 := le_trans (le_max_left _ _) hxy
      have h1 : |x 1| ≤ 2 := le_trans (le_max_right _ _) hxy
      have hsq0 : |x 0| ^ 2 ≤ 4 := by nlinarith [abs_nonneg (x 0)]
      have hsq1 : |x 1| ^ 2 ≤ 4 := by nlinarith [abs_nonneg (x 1)]
      have hsq2 : |x 2| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (x 2)]
      have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
      rw [Fin.sum_univ_three] at hnorm_sq
      have e0 : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
      have e1 : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
      have e2 : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
      nlinarith [norm_nonneg x]

    have hComp_LidPos : IsCompact (E_hat '' ssbcLidPos) := by
      have hSub : ssbcLidPos ⊆ ssbcPlugBox := fun x ⟨hxy, hz⟩ => ⟨by linarith, by rw [hz]; norm_num⟩
      have hCl : IsClosed ssbcLidPos :=
        (isClosed_le ((hCont_coord 0).abs.max (hCont_coord 1).abs) continuous_const).inter
          (isClosed_eq (hCont_coord 2) continuous_const)
      exact (IsCompact.of_isClosed_subset hComp_Plug hCl hSub).image_of_continuousOn
        (hCont_Ehat.mono hSub)
    have hComp_LidNeg : IsCompact (E_hat '' ssbcLidNeg) := by
      have hSub : ssbcLidNeg ⊆ ssbcPlugBox := fun x ⟨hxy, hz⟩ => ⟨by linarith, by rw [hz]; norm_num⟩
      have hCl : IsClosed ssbcLidNeg :=
        (isClosed_le ((hCont_coord 0).abs.max (hCont_coord 1).abs) continuous_const).inter
          (isClosed_eq (hCont_coord 2) continuous_const)
      exact (IsCompact.of_isClosed_subset hComp_Plug hCl hSub).image_of_continuousOn
        (hCont_Ehat.mono hSub)
    have hComp_MidWall : IsCompact (E_hat '' ssbcMidWall) := by
      have hSub : ssbcMidWall ⊆ ssbcPlugBox := fun x ⟨hxy, hz⟩ => ⟨by linarith, by linarith⟩
      have hCl : IsClosed ssbcMidWall :=
        (isClosed_eq ((hCont_coord 0).abs.max (hCont_coord 1).abs) continuous_const).inter
          (isClosed_le (hCont_coord 2).abs continuous_const)
      exact (IsCompact.of_isClosed_subset hComp_Plug hCl hSub).image_of_continuousOn
        (hCont_Ehat.mono hSub)

    let O_belt : Set R3 := {x : R3 | max (|x 0|) (|x 1|) < 2 ∧ |x 2| < 1 / 2}
    have hOpen_Obelt : IsOpen O_belt :=
      (isOpen_lt ((hCont_coord 0).abs.max (hCont_coord 1).abs) continuous_const).inter
        (isOpen_lt (hCont_coord 2).abs continuous_const)
    have hObelt_sub_int : O_belt ⊆ interior (polyCellSet (ssbccpBoxCell 2 1)) := by
      rw [hBox21_set]
      exact interior_maximal (fun x ⟨hxy, hz⟩ => ⟨le_of_lt hxy, by linarith⟩) hOpen_Obelt
    have hMaps_Ehat_carr : Set.MapsTo E_hat (polyCellSet (ssbccpBoxCell 2 1)) N.carrier := by
      rw [hBox21_set]; exact fun x hx => (hMaps_Ehat hx).1.1
    obtain ⟨O_amb, hOpen_Oamb, hInter_Oamb⟩ :=
      hEng.2.2.2 N (ssbccpBoxCell 2 1) E_hat hStarN hInt_plug
        (hBox21_set.symm ▸ hPA_Ehat) (hBox21_set.symm ▸ hInj_Ehat) hMaps_Ehat_carr
        O_belt hOpen_Obelt hObelt_sub_int

    have hSorig_sub_carr : ∀ j : Fin m, S_orig j ⊆ N.carrier := by
      rintro j _ ⟨u, hu, rfl⟩
      have hBic0_j := (hSep.2.2.2.2.2.2.2.2.2.1 j).2.2.2.2.2.2.2.1 u hu
      have hMaps_j := (hSep.2.2.2.2.2.2.2.2.2.1 j).2.2.2.2.2.2.1
      rw [← hBic0_j]; exact (hMaps_j ⟨hu, by norm_num, by norm_num⟩).1

    have hBelt_hit_wall : ∀ z ∈ S_orig j_a,
        z ∈ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 1 / 2} →
        z ∈ E_hat '' ssbcMidWall ∧ z ∈ O_amb := by
      rintro z hzS ⟨x, ⟨hxPlug, hxz⟩, rfl⟩
      obtain ⟨x', hx'Plug, hr32, hEq_x'⟩ := hWall_conv (E_hat x) ⟨hzS, ⟨x, hxPlug, rfl⟩⟩
      have hxx' : x' = x := hInj_Ehat hx'Plug hxPlug hEq_x'
      subst hxx'
      have hx_wall : x' ∈ ssbcMidWall := ⟨hr32, le_of_lt hxz⟩
      have hx_belt : x' ∈ O_belt := ⟨by linarith, hxz⟩
      have hz_amb : E_hat x' ∈ O_amb := by
        have : E_hat x' ∈ O_amb ∩ N.carrier := by rw [hInter_Oamb]; exact ⟨x', hx_belt, rfl⟩
        exact this.1
      exact ⟨⟨x', hx_wall, rfl⟩, hz_amb⟩

    have hXrem_eq : X_rem = S_orig j_a \ O_amb := by
      ext w; simp only [X_rem, Set.mem_diff]
      refine and_congr_right fun hwS => not_congr ?_
      constructor
      · intro hw_belt; exact (hBelt_hit_wall w hwS hw_belt).2
      · intro hw_amb
        have hw_inter : w ∈ O_amb ∩ N.carrier := ⟨hw_amb, hSorig_sub_carr j_a hwS⟩
        rw [hInter_Oamb] at hw_inter
        rcases hw_inter with ⟨x, ⟨hxy, hz⟩, rfl⟩
        exact ⟨x, ⟨⟨le_of_lt hxy, by linarith⟩, hz⟩, rfl⟩

    have hComp_Xrem : IsCompact X_rem := by rw [hXrem_eq]; exact (hComp_Sorig j_a).diff hOpen_Oamb
    have hComp_X0 : IsCompact X_0 := (hComp_Xrem.union hComp_LidPos).union hComp_LidNeg
    have hComp_Sall : IsCompact S_all :=
      hComp_X0.union ((Finset.univ.erase j_a).finite_toSet.isCompact_biUnion fun j _ => hComp_Sorig j)

    have hDisj_X0 : Disjoint X_0 (⋃ j ∈ (Finset.univ.erase j_a), S_orig j) := by
      rw [Set.disjoint_left]
      intro w hwX0 hwInact
      simp only [Set.mem_iUnion] at hwInact
      rcases hwInact with ⟨j, hj_mem, u, hu, rfl⟩
      have hj_ne : j ≠ j_a := (Finset.mem_erase.mp hj_mem).1
      have hBic0_j := (hSep.2.2.2.2.2.2.2.2.2.1 j).2.2.2.2.2.2.2.1 u hu
      rcases hwX0 with (hwRem | hwPos) | hwNeg
      · rcases hwRem.1 with ⟨u_a, hu_a, hEq_ua⟩
        have hDisj2 := hSep.2.2.2.2.2.2.2.2.2.2.1 j_a j hj_ne.symm
        exact Set.disjoint_left.mp hDisj2
          ⟨(u_a, 0), ⟨hu_a, by norm_num, by norm_num⟩, (hBic0_a u_a hu_a).trans hEq_ua⟩
          ⟨(u, 0), ⟨hu, by norm_num, by norm_num⟩, hBic0_j⟩
      · rcases hwPos with ⟨x, ⟨hxy, hz⟩, hEq_x⟩
        exact Set.disjoint_left.mp (hDisj_inact j hj_ne)
          ⟨x, ⟨by linarith, by rw [hz]; norm_num⟩, hEq_x⟩
          ⟨(u, 0), ⟨hu, by norm_num, by norm_num⟩, hBic0_j⟩
      · rcases hwNeg with ⟨x, ⟨hxy, hz⟩, hEq_x⟩
        exact Set.disjoint_left.mp (hDisj_inact j hj_ne)
          ⟨x, ⟨by linarith, by rw [hz]; norm_num⟩, hEq_x⟩
          ⟨(u, 0), ⟨hu, by norm_num, by norm_num⟩, hBic0_j⟩

    let HasPathS : (Fin S.n → ℝ) → (Fin S.n → ℝ) → Prop := fun a b =>
      ∃ α : ℝ → (Fin S.n → ℝ), Continuous α ∧ (∀ t : ℝ, α t ∈ S.carrier) ∧ α 0 = a ∧ α 1 = b
    have hPath_refl : ∀ a ∈ S.carrier, HasPathS a a :=
      fun a ha => ⟨fun _ => a, continuous_const, fun _ => ha, rfl, rfl⟩
    have hPath_trans : ∀ {a b c}, HasPathS a b → HasPathS b c → HasPathS a c := by
      rintro a b c ⟨α₁, hC₁, hM₁, h10, h11⟩ ⟨α₂, hC₂, hM₂, h20, h21⟩
      refine ⟨fun t => if t ≤ 1 / 2 then α₁ (2 * t) else α₂ (2 * t - 1), ?_, ?_, ?_, ?_⟩
      · refine continuous_if_le continuous_id continuous_const
          (hC₁.comp (continuous_const.mul continuous_id)).continuousOn
          (hC₂.comp ((continuous_const.mul continuous_id).sub continuous_const)).continuousOn ?_
        intro t ht; have ht' : t = 1 / 2 := ht; rw [ht']
        have e1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
        have e2 : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
        rw [e2, e1, h11, h20]
      · intro t; dsimp only; split_ifs <;> [exact hM₁ _; exact hM₂ _]
      · dsimp only; rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_zero, h10]
      · dsimp only; rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2))]
        have : (2 : ℝ) * 1 - 1 = 1 := by norm_num
        rw [this, h21]
    have hSimp_path : ∀ f ∈ S.tris,
        ∀ u ∈ zhSimplexCarrier S.n (pbtcTriFinset f),
        ∀ v ∈ zhSimplexCarrier S.n (pbtcTriFinset f), HasPathS u v := by
      intro f hf u hu v hv
      let tc : ℝ → ℝ := fun t => max 0 (min 1 t)
      have htc_cont : Continuous tc := continuous_const.max (continuous_const.min continuous_id)
      have htc_bounds : ∀ t : ℝ, 0 ≤ tc t ∧ tc t ≤ 1 := fun t =>
        ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 t)⟩
      refine ⟨fun t => (1 - tc t) • u + (tc t) • v,
        ((continuous_const.sub htc_cont).smul continuous_const).add (htc_cont.smul continuous_const),
        ?_, ?_, ?_⟩
      · intro t
        rcases htc_bounds t with ⟨ht0, ht1⟩
        refine ⟨f, hf, ?_, ?_, ?_⟩
        · intro i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          nlinarith [hu.1 i, hv.1 i]
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hu.2.1, hv.2.1]; ring
        · intro i hi; simp [hu.2.2 i hi, hv.2.2 i hi]
      · dsimp only; have : tc 0 = 0 := by simp [tc]
        rw [this]; simp
      · dsimp only; have : tc 1 = 1 := by simp [tc]
        rw [this]; simp

    have hSurf_pathConn : ∀ u₁ ∈ S.carrier, ∀ u₂ ∈ S.carrier, HasPathS u₁ u₂ := by
      intro u₁ hu₁ u₂ hu₂
      by_contra hnot
      let P₁ : Set (Fin S.n → ℝ) := {u ∈ S.carrier | HasPathS u₁ u}
      let P₂ : Set (Fin S.n → ℝ) := {u ∈ S.carrier | ¬ HasPathS u₁ u}
      have hSimpCl : ∀ f : Fin S.n × Fin S.n × Fin S.n,
          IsClosed (zhSimplexCarrier S.n (pbtcTriFinset f)) := by
        intro f
        have hEq : zhSimplexCarrier S.n (pbtcTriFinset f) =
            (⋂ i : Fin S.n, {w : Fin S.n → ℝ | 0 ≤ w i}) ∩
            ({w : Fin S.n → ℝ | ∑ i : Fin S.n, w i = 1} ∩
             ⋂ i : Fin S.n, {w : Fin S.n → ℝ | i ∉ pbtcTriFinset f → w i = 0}) := by
          ext w; simp [zhSimplexCarrier, and_assoc]
        rw [hEq]
        refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          ((isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const).inter
           (isClosed_iInter fun i => ?_))
        by_cases hi : i ∈ pbtcTriFinset f
        · have : {w : Fin S.n → ℝ | i ∉ pbtcTriFinset f → w i = 0} = Set.univ := by ext w; simp [hi]
          rw [this]; exact isClosed_univ
        · have : {w : Fin S.n → ℝ | i ∉ pbtcTriFinset f → w i = 0} = {w : Fin S.n → ℝ | w i = 0} := by
            ext w; simp [hi]
          rw [this]; exact isClosed_eq (continuous_apply i) continuous_const
      have hP₁_eq : P₁ = ⋃ f ∈ S.tris.toFinset.filter
          (fun f => decide ((zhSimplexCarrier S.n (pbtcTriFinset f) ∩ P₁).Nonempty)),
          zhSimplexCarrier S.n (pbtcTriFinset f) := by
        ext u; simp only [Set.mem_iUnion, Finset.mem_filter, List.mem_toFinset, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨f, hf, huf⟩, hp⟩; exact ⟨f, ⟨hf, ⟨u, huf, ⟨f, hf, huf⟩, hp⟩⟩, huf⟩
        · rintro ⟨f, ⟨hf, ⟨v, hvf, _, hpv⟩⟩, huf⟩
          exact ⟨⟨f, hf, huf⟩, hPath_trans hpv (hSimp_path f hf v hvf u huf)⟩
      have hP₂_eq : P₂ = ⋃ f ∈ S.tris.toFinset.filter
          (fun f => decide (¬ (zhSimplexCarrier S.n (pbtcTriFinset f) ∩ P₁).Nonempty)),
          zhSimplexCarrier S.n (pbtcTriFinset f) := by
        ext u; simp only [Set.mem_iUnion, Finset.mem_filter, List.mem_toFinset, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨f, hf, huf⟩, hnp⟩
          refine ⟨f, ⟨hf, ?_⟩, huf⟩
          rintro ⟨v, hvf, _, hpv⟩
          exact hnp (hPath_trans hpv (hSimp_path f hf v hvf u huf))
        · rintro ⟨f, ⟨hf, hdisj⟩, huf⟩
          exact ⟨⟨f, hf, huf⟩, fun hp => hdisj ⟨u, huf, ⟨f, hf, huf⟩, hp⟩⟩
      have hCl_P₁ : IsClosed P₁ := by
        rw [hP₁_eq]; exact (Finset.finite_toSet _).isClosed_biUnion (fun f _ => hSimpCl f)
      have hCl_P₂ : IsClosed P₂ := by
        rw [hP₂_eq]; exact (Finset.finite_toSet _).isClosed_biUnion (fun f _ => hSimpCl f)
      have hSub_compl : S.carrier ⊆ P₂ᶜ ∪ P₁ᶜ := fun u _ => by
        by_cases hp : HasPathS u₁ u
        · exact Or.inl (fun h2 => h2.2 hp)
        · exact Or.inr (fun h1 => hp h1.2)
      have hHit1 : (S.carrier ∩ P₂ᶜ).Nonempty := ⟨u₁, hu₁, fun h2 => h2.2 (hPath_refl u₁ hu₁)⟩
      have hHit2 : (S.carrier ∩ P₁ᶜ).Nonempty := ⟨u₂, hu₂, fun h1 => hnot h1.2⟩
      obtain ⟨z, hzS, hz_not2, hz_not1⟩ :=
        hPre_S P₂ᶜ P₁ᶜ hCl_P₂.isOpen_compl hCl_P₁.isOpen_compl hSub_compl hHit1 hHit2
      by_cases hp : HasPathS u₁ z
      · exact hz_not1 ⟨hzS, hp⟩
      · exact hz_not2 ⟨hzS, hp⟩

    have hPaths_X0 : ∀ w ∈ X_0,
        ∃ γ : ℝ → (Fin N.n → ℝ), ContinuousOn γ (Set.Icc (0 : ℝ) 1) ∧
          Set.MapsTo γ (Set.Icc (0 : ℝ) 1) X_0 ∧ γ 0 = w ∧
          (γ 1 ∈ E_hat '' ssbcLidPos ∨ γ 1 ∈ E_hat '' ssbcLidNeg) := by
      intro w hwX0
      rcases hwX0 with (hwRem | hwPos) | hwNeg
      · rcases hwRem.1 with ⟨u_w, hu_w, rfl⟩
        let x_top : R3 := BraidClosure.mkR3 (3 / 2) 0 (1 / 2)
        have hx_top_c := hMkR3_coord (3 / 2) 0 (1 / 2)
        have hx_top_max : max (|x_top 0|) (|x_top 1|) = 3 / 2 := by
          rw [hx_top_c.1, hx_top_c.2.1]; norm_num
        have hx_top_plug : x_top ∈ ssbcPlugBox := by
          refine ⟨by rw [hx_top_max]; norm_num, ?_⟩; rw [hx_top_c.2.2]; norm_num
        have hx_top_wall : x_top ∈ ssbcMidWall := by
          refine ⟨hx_top_max, ?_⟩; rw [hx_top_c.2.2]; norm_num
        rcases hWall_fwd x_top hx_top_plug hx_top_max with ⟨u_top, hu_top, hEq_top⟩
        obtain ⟨α₀, hC_α₀, hM_α₀, hα₀_0, hα₀_1⟩ := hSurf_pathConn u_w hu_w u_top hu_top
        let α : ℝ → (Fin N.n → ℝ) := fun t => pbtcPushLinear (ι_fam j_a) (α₀ t)
        have hCont_α : Continuous α := (hCont_push j_a).comp hC_α₀
        have hMaps_α : ∀ t : ℝ, α t ∈ S_orig j_a := fun t => ⟨α₀ t, hM_α₀ t, rfl⟩
        have hα_0 : α 0 = pbtcPushLinear (ι_fam j_a) u_w := by dsimp [α]; rw [hα₀_0]
        have hα_1 : α 1 = E_hat x_top := by dsimp [α]; rw [hα₀_1, hEq_top]
        let M_wall : Set (Fin N.n → ℝ) := E_hat '' ssbcMidWall
        let T_hit : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ α ⁻¹' M_wall
        have hCl_Thit : IsClosed T_hit :=
          isClosed_Icc.inter (hComp_MidWall.isClosed.preimage hCont_α)
        have hComp_Thit : IsCompact T_hit :=
          IsCompact.of_isClosed_subset isCompact_Icc hCl_Thit Set.inter_subset_left
        have hNe_Thit : T_hit.Nonempty :=
          ⟨1, ⟨by norm_num, le_rfl⟩, by change α 1 ∈ M_wall; rw [hα_1]; exact ⟨x_top, hx_top_wall, rfl⟩⟩
        obtain ⟨t₀, ht₀_mem, ht₀_min_raw⟩ := hComp_Thit.exists_isMinOn hNe_Thit continuousOn_id
        have ht₀_min : ∀ t ∈ T_hit, t₀ ≤ t := isMinOn_iff.mp ht₀_min_raw
        rcases ht₀_mem with ⟨⟨ht₀_0, ht₀_1⟩, ht₀_wall⟩
        have hStay_rem : ∀ t ∈ Set.Icc (0 : ℝ) t₀, α t ∈ X_rem := by
          rintro t ⟨ht0, htt0⟩
          refine ⟨hMaps_α t, ?_⟩
          intro hHit_belt
          rcases eq_or_lt_of_le ht0 with rfl | ht_pos
          · rw [hα_0] at hHit_belt; exact hwRem.2 hHit_belt
          · rcases lt_or_eq_of_le htt0 with ht_lt | rfl
            · have h_wall := (hBelt_hit_wall (α t) (hMaps_α t) hHit_belt).1
              have ht_in : t ∈ T_hit := ⟨⟨ht0, le_trans htt0 ht₀_1⟩, h_wall⟩
              linarith [ht₀_min t ht_in]
            · have h_amb : t ∈ α ⁻¹' O_amb := (hBelt_hit_wall (α t) (hMaps_α t) hHit_belt).2
              obtain ⟨δ, hδ_pos, hBall_amb⟩ :=
                Metric.isOpen_iff.mp (hOpen_Oamb.preimage hCont_α) t h_amb
              let ε : ℝ := min (t / 2) (δ / 2)
              have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
              let t₁ : ℝ := t - ε
              have ht₁_ball : t₁ ∈ Metric.ball t δ := by
                rw [Metric.mem_ball, Real.dist_eq]
                have hdiff : t₁ - t = -ε := by dsimp [t₁]; ring
                rw [hdiff, abs_neg, abs_of_pos hε_pos]
                exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
              have hαt₁_amb : α t₁ ∈ O_amb := hBall_amb ht₁_ball
              have hαt₁_not_rem : α t₁ ∉ X_rem := by rw [hXrem_eq]; exact fun h => h.2 hαt₁_amb
              have hαt₁_belt : α t₁ ∈ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 1 / 2} := by
                by_contra hnb; exact hαt₁_not_rem ⟨hMaps_α t₁, hnb⟩
              have hαt₁_wall : α t₁ ∈ M_wall := (hBelt_hit_wall (α t₁) (hMaps_α t₁) hαt₁_belt).1
              have ht₁_0 : 0 ≤ t₁ := by dsimp [t₁]; linarith [min_le_left (t / 2) (δ / 2)]
              have ht₁_in : t₁ ∈ T_hit := ⟨⟨ht₁_0, by dsimp [t₁]; linarith⟩, hαt₁_wall⟩
              have := ht₀_min t₁ ht₁_in
              dsimp [t₁] at this; linarith
        have hαt₀_rem : α t₀ ∈ X_rem := hStay_rem t₀ ⟨ht₀_0, le_rfl⟩
        rcases ht₀_wall with ⟨x₀, ⟨hx₀_r, hx₀_z⟩, hEx₀⟩
        have hx₀_plug : x₀ ∈ ssbcPlugBox := ⟨by linarith, by linarith⟩
        have hx₀_z_eq : |x₀ 2| = 1 / 2 := by
          rcases lt_or_eq_of_le hx₀_z with hlt | heq
          · exfalso; exact hαt₀_rem.2 ⟨x₀, ⟨hx₀_plug, hlt⟩, hEx₀⟩
          · exact heq
        have hEnd_lid : α t₀ ∈ E_hat '' ssbcLidPos ∨ α t₀ ∈ E_hat '' ssbcLidNeg := by
          rcases eq_or_eq_neg_of_abs_eq hx₀_z_eq with hz_pos | hz_neg
          · exact Or.inl ⟨x₀, ⟨by linarith, hz_pos⟩, hEx₀⟩
          · exact Or.inr ⟨x₀, ⟨by linarith, hz_neg⟩, hEx₀⟩
        refine ⟨fun s => α (s * t₀),
          (hCont_α.comp (continuous_id.mul continuous_const)).continuousOn,
          ?_, ?_, ?_⟩
        · rintro s ⟨hs0, hs1⟩
          have hst : s * t₀ ∈ Set.Icc (0 : ℝ) t₀ := ⟨mul_nonneg hs0 ht₀_0, by nlinarith⟩
          exact Or.inl (Or.inl (hStay_rem (s * t₀) hst))
        · simp [hα_0]
        · simpa using hEnd_lid
      · exact ⟨fun _ => w, continuousOn_const, fun _ _ => Or.inl (Or.inr hwPos), rfl, Or.inl hwPos⟩
      · exact ⟨fun _ => w, continuousOn_const, fun _ _ => Or.inr hwNeg, rfl, Or.inr hwNeg⟩

    exact ⟨hComp_X0, hComp_Sall, hPaths_X0, hDisj_X0⟩

  obtain ⟨hComp_X0, hComp_Sall, hPaths_X0, hDisj_X0⟩ := hPart4

  exact ⟨hPA_Ehat, hInj_Ehat, hCube1_eq, hMaps_Ehat, hAnn_mem, hDisj_inact,
    hWall_fwd, hWall_conv, hComp_X0, hComp_Sall, rfl, hPaths_X0, rfl,
    hDisj_X0, hRimEval, hSides⟩

