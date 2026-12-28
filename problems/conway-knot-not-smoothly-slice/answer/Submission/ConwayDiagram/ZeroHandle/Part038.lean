import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part05

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem ssbc_arr_local_chambers_and_bary_glue : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (N : ZHCombMan3) (Λ : List (Fin N.n → ℝ)),
      IsZHOrientablePLMan3 N →
      SSBCRefLocalGlueSpec N Λ :=
by
  intro hArrPoset N Λ hMan
  have hCard4 : ∀ t ∈ N.tets, (zhTetFinset t).card = 4 := hMan.2.2.1
  let ℒ : List (Fin N.n → ℝ) := ssbcFuncList N Λ

  have hMkInner : ∀ (c₀ c₁ c₂ : ℝ) (v : R3),
      inner ℝ (BraidClosure.mkR3 c₀ c₁ c₂) v = c₀ * v 0 + c₁ * v 1 + c₂ * v 2 := by
    intro c₀ c₁ c₂ v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring

  have hTetSubCube : ∀ u ∈ stdTetSet3, u ∈ closedCube3 2 := by
    intro u hu i
    rcases hu with ⟨hu0, hu1, hu2, husum⟩
    fin_cases i
    · change |u 0| ≤ 2; rw [abs_le]; constructor <;> linarith
    · change |u 1| ≤ 2; rw [abs_le]; constructor <;> linarith
    · change |u 2| ≤ 2; rw [abs_le]; constructor <;> linarith

  have hOpenSubTet : ∀ u ∈ wtOpenTet3, u ∈ stdTetSet3 := by
    intro u hu
    rcases hu with ⟨hu0, hu1, hu2, husum⟩
    exact ⟨le_of_lt hu0, le_of_lt hu1, le_of_lt hu2, le_of_lt husum⟩

  have hCard3_le : ∀ (a b c : Fin N.n), ({a, b, c} : Finset (Fin N.n)).card ≤ 3 := by
    intro a b c
    calc ({a, b, c} : Finset (Fin N.n)).card
        ≤ ({b, c} : Finset (Fin N.n)).card + 1 := Finset.card_insert_le a {b, c}
      _ ≤ ({c} : Finset (Fin N.n)).card + 1 + 1 := by
          have := Finset.card_insert_le b ({c} : Finset (Fin N.n))
          omega
      _ = 3 := by rw [Finset.card_singleton]

  have hCard4_ne : ∀ t : Fin N.n × Fin N.n × Fin N.n × Fin N.n,
      (zhTetFinset t).card = 4 →
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    intro t hc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hEq
    · have hsub : zhTetFinset t ⊆ {t.2.1, t.2.2.1, t.2.2.2} := by
        intro x hx; simp [zhTetFinset, hEq] at hx ⊢; tauto
      have := le_trans (Finset.card_le_card hsub) (hCard3_le _ _ _); omega
    · have hsub : zhTetFinset t ⊆ {t.2.1, t.2.2.1, t.2.2.2} := by
        intro x hx; simp [zhTetFinset, hEq] at hx ⊢; tauto
      have := le_trans (Finset.card_le_card hsub) (hCard3_le _ _ _); omega
    · have hsub : zhTetFinset t ⊆ {t.2.1, t.2.2.1, t.2.2.2} := by
        intro x hx; simp [zhTetFinset, hEq] at hx ⊢; tauto
      have := le_trans (Finset.card_le_card hsub) (hCard3_le _ _ _); omega
    · have hsub : zhTetFinset t ⊆ {t.1, t.2.2.1, t.2.2.2} := by
        intro x hx; simp [zhTetFinset, hEq] at hx ⊢; tauto
      have := le_trans (Finset.card_le_card hsub) (hCard3_le _ _ _); omega
    · have hsub : zhTetFinset t ⊆ {t.1, t.2.2.1, t.2.2.2} := by
        intro x hx; simp [zhTetFinset, hEq] at hx ⊢; tauto
      have := le_trans (Finset.card_le_card hsub) (hCard3_le _ _ _); omega
    · have hsub : zhTetFinset t ⊆ {t.1, t.2.1, t.2.2.2} := by
        intro x hx; simp [zhTetFinset, hEq] at hx ⊢; tauto
      have := le_trans (Finset.card_le_card hsub) (hCard3_le _ _ _); omega

  have hEmbedApply : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (u : R3) (j : Fin N.n),
      (zhStdTetEmbed N.n t u) j =
        (1 - u 0 - u 1 - u 2) * (if j = t.1 then 1 else 0) +
        u 0 * (if j = t.2.1 then 1 else 0) +
        u 1 * (if j = t.2.2.1 then 1 else 0) +
        u 2 * (if j = t.2.2.2 then 1 else 0) := by
    intro t u j
    simp [zhStdTetEmbed, zhTetBaryComb, Pi.single_apply]

  have hEmbedSum : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (u : R3),
      ∑ j : Fin N.n, (zhStdTetEmbed N.n t u) j = 1 := by
    intro t u
    have h1 : ∀ v : Fin N.n, (∑ j : Fin N.n, if j = v then (1 : ℝ) else 0) = 1 := by
      intro v
      simp [Finset.sum_ite_eq']
    simp_rw [hEmbedApply t u, Finset.sum_add_distrib, ← Finset.mul_sum, h1]
    ring

  have hEvalPull : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (α : Fin N.n → ℝ) (u : R3),
      zhRefEvalLin α (zhStdTetEmbed N.n t u) =
        inner ℝ (zhRefPullPlane t α).1 u - (zhRefPullPlane t α).2 := by
    intro t α u
    have hIt : ∀ (c : ℝ) (v : Fin N.n),
        (∑ j : Fin N.n, α j * (c * if j = v then (1 : ℝ) else 0)) = c * α v := by
      intro c v
      have hfn : (fun j : Fin N.n => α j * (c * if j = v then (1 : ℝ) else 0)) =
          (fun j : Fin N.n => if j = v then α j * c else 0) := by
        funext j; split_ifs <;> ring
      rw [hfn, Finset.sum_ite_eq']
      simp [mul_comm]
    dsimp only [zhRefEvalLin, zhRefPullPlane]
    simp_rw [hEmbedApply t u, mul_add, Finset.sum_add_distrib, hIt]
    rw [hMkInner]
    ring

  have hEvalSingle : ∀ (i : Fin N.n) (w : Fin N.n → ℝ),
      zhRefEvalLin (Pi.single i (1 : ℝ)) w = w i := by
    intro i w
    dsimp only [zhRefEvalLin]
    have hfn : (fun j : Fin N.n => (Pi.single i (1 : ℝ) : Fin N.n → ℝ) j * w j) =
        (fun j : Fin N.n => if j = i then w j else 0) := by
      funext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    rw [hfn, Finset.sum_ite_eq']
    simp

  have hSingleMem : ∀ i : Fin N.n, (Pi.single i (1 : ℝ) : Fin N.n → ℝ) ∈ ℒ := by
    intro i
    exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

  have hPiLpSumCoord : ∀ {α : Type} (V₀ : Finset α) (g : α → R3) (c : ℝ) (r : Fin 3),
      (c • ∑ a ∈ V₀, g a) r = c * ∑ a ∈ V₀, (g a) r := by
    intro α V₀ g c r
    rw [PiLp.smul_apply, smul_eq_mul]
    congr 1
    induction V₀ using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp [Finset.sum_cons, PiLp.add_apply, ih]

  have hEmbedBaryAvg : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n)
      {α : Type} (V₀ : Finset α), V₀.Nonempty → ∀ (g : α → R3),
      zhStdTetEmbed N.n t (((V₀.card : ℝ)⁻¹) • ∑ a ∈ V₀, g a) =
        ((V₀.card : ℝ)⁻¹) • ∑ a ∈ V₀, zhStdTetEmbed N.n t (g a) := by
    intro t α V₀ hV g
    let c : ℝ := (V₀.card : ℝ)⁻¹
    have hc_ne : (V₀.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hV).ne'
    have hc1 : c * (V₀.card : ℝ) = 1 := inv_mul_cancel₀ hc_ne
    have hsum1 : c * (∑ _a ∈ V₀, (1 : ℝ)) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, hc1]
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hEmbedApply]
    rw [hPiLpSumCoord, hPiLpSumCoord, hPiLpSumCoord]
    have hCoeff0 :
        1 - c * (∑ a ∈ V₀, g a 0) - c * (∑ a ∈ V₀, g a 1) - c * (∑ a ∈ V₀, g a 2) =
        c * ((∑ _a ∈ V₀, (1 : ℝ)) - (∑ a ∈ V₀, g a 0) -
          (∑ a ∈ V₀, g a 1) - (∑ a ∈ V₀, g a 2)) := by
      calc 1 - c * (∑ a ∈ V₀, g a 0) - c * (∑ a ∈ V₀, g a 1) - c * (∑ a ∈ V₀, g a 2)
          = c * (∑ _a ∈ V₀, (1 : ℝ)) - c * (∑ a ∈ V₀, g a 0) -
              c * (∑ a ∈ V₀, g a 1) - c * (∑ a ∈ V₀, g a 2) := by rw [hsum1]
        _ = c * ((∑ _a ∈ V₀, (1 : ℝ)) - (∑ a ∈ V₀, g a 0) -
              (∑ a ∈ V₀, g a 1) - (∑ a ∈ V₀, g a 2)) := by ring
    rw [hCoeff0]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib]
    ring

  let invE : (Fin N.n × Fin N.n × Fin N.n × Fin N.n) → (Fin N.n → ℝ) → R3 :=
    fun t w => BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)

  have hEmbedCoords : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n),
      (zhTetFinset t).card = 4 → ∀ (u : R3),
      (zhStdTetEmbed N.n t u) t.1 = 1 - u 0 - u 1 - u 2 ∧
      (zhStdTetEmbed N.n t u) t.2.1 = u 0 ∧
      (zhStdTetEmbed N.n t u) t.2.2.1 = u 1 ∧
      (zhStdTetEmbed N.n t u) t.2.2.2 = u 2 ∧
      (∀ j : Fin N.n, j ∉ zhTetFinset t → (zhStdTetEmbed N.n t u) j = 0) := by
    intro t hc u
    rcases hCard4_ne t hc with ⟨h01, h02, h03, h12, h13, h23⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hEmbedApply]; simp [h01, h02, h03]
    · rw [hEmbedApply]; simp [Ne.symm h01, h12, h13]
    · rw [hEmbedApply]; simp [Ne.symm h02, Ne.symm h12, h23]
    · rw [hEmbedApply]; simp [Ne.symm h03, Ne.symm h13, Ne.symm h23]
    · intro j hj
      have hj0 : j ≠ t.1 := fun h => hj (by simp [zhTetFinset, h])
      have hj1 : j ≠ t.2.1 := fun h => hj (by simp [zhTetFinset, h])
      have hj2 : j ≠ t.2.2.1 := fun h => hj (by simp [zhTetFinset, h])
      have hj3 : j ≠ t.2.2.2 := fun h => hj (by simp [zhTetFinset, h])
      rw [hEmbedApply]; simp [hj0, hj1, hj2, hj3]

  have hInvELeft : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n),
      (zhTetFinset t).card = 4 → ∀ (u : R3),
      invE t (zhStdTetEmbed N.n t u) = u := by
    intro t hc u
    rcases hEmbedCoords t hc u with ⟨_, h1, h2, h3, _⟩
    ext i
    fin_cases i <;> simp [invE, BraidClosure.mkR3, h1, h2, h3]

  have hEmbedMemSimp : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n),
      (zhTetFinset t).card = 4 → ∀ u ∈ stdTetSet3,
      zhStdTetEmbed N.n t u ∈ zhSimplexCarrier N.n (zhTetFinset t) := by
    intro t hc u hu
    rcases hu with ⟨hu0, hu1, hu2, husum⟩
    rcases hEmbedCoords t hc u with ⟨h0, h1, h2, h3, hout⟩
    refine ⟨?_, hEmbedSum t u, hout⟩
    intro j
    by_cases hj : j ∈ zhTetFinset t
    · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · rw [h0]; linarith
      · rw [h1]; exact hu0
      · rw [h2]; exact hu1
      · rw [h3]; exact hu2
    · rw [hout j hj]

  have hInvERight : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n),
      (zhTetFinset t).card = 4 → ∀ w ∈ zhSimplexCarrier N.n (zhTetFinset t),
      invE t w ∈ stdTetSet3 ∧ zhStdTetEmbed N.n t (invE t w) = w := by
    intro t hc w hw
    rcases hw with ⟨hw_nonneg, hw_sum, hw_out⟩
    rcases hCard4_ne t hc with ⟨h01, h02, h03, h12, h13, h23⟩
    have hsum4 : w t.1 + w t.2.1 + w t.2.2.1 + w t.2.2.2 = 1 := by
      have hsub := Finset.sum_subset (Finset.subset_univ (zhTetFinset t))
        (fun x _ hx => hw_out x hx)
      rw [← hsub] at hw_sum
      dsimp only [zhTetFinset] at hw_sum
      rw [Finset.sum_insert (by simp [h01, h02, h03]),
          Finset.sum_insert (by simp [h12, h13]),
          Finset.sum_insert (by simp [h23]),
          Finset.sum_singleton] at hw_sum
      linarith
    have hu_tet : invE t w ∈ stdTetSet3 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · change 0 ≤ (BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)) 0
        simp [BraidClosure.mkR3]; exact hw_nonneg t.2.1
      · change 0 ≤ (BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)) 1
        simp [BraidClosure.mkR3]; exact hw_nonneg t.2.2.1
      · change 0 ≤ (BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)) 2
        simp [BraidClosure.mkR3]; exact hw_nonneg t.2.2.2
      · change (BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)) 0 +
          (BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)) 1 +
          (BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)) 2 ≤ 1
        simp [BraidClosure.mkR3]; linarith [hw_nonneg t.1]
    refine ⟨hu_tet, ?_⟩
    rcases hEmbedCoords t hc (invE t w) with ⟨h0, h1, h2, h3, hout⟩
    funext j
    by_cases hj : j ∈ zhTetFinset t
    · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · rw [h0]; dsimp only [invE]; simp [BraidClosure.mkR3]; linarith
      · rw [h1]; dsimp only [invE]; simp [BraidClosure.mkR3]
      · rw [h2]; dsimp only [invE]; simp [BraidClosure.mkR3]
      · rw [h3]; dsimp only [invE]; simp [BraidClosure.mkR3]
    · rw [hout j hj, hw_out j hj]

  
  have hG1 : ∀ t ∈ N.tets, HasCubeGridPlanes (ssbcTetPlanes N Λ t) 2 1 := by
    intro t _ht
    refine ⟨by norm_num, le_rfl, ?_, fun p hp => List.mem_append_left _ hp⟩
    intro p hp
    rcases List.mem_append.mp hp with hp_grid | hp_pull
    · simp only [arrGridPlanes, List.mem_flatMap, List.mem_map, List.mem_finRange,
        true_and] at hp_grid
      rcases hp_grid with ⟨j, _k, _hk, rfl⟩
      intro h0
      dsimp only at h0
      have hj : (arrAxisVec j) j = 0 := by rw [h0]; rfl
      fin_cases j <;> simp [arrAxisVec, BraidClosure.mkR3] at hj
    · have hdec := (List.mem_filter.mp hp_pull).2
      simpa only [decide_eq_true_eq] using hdec

  
  have hAvoidPlanes : ∀ (L : List (R3 × ℝ)), (∀ q ∈ L, q.1 ≠ 0) →
      ∀ (c : R3) (ρ : ℝ), 0 < ρ →
      ∃ z ∈ Metric.ball c ρ, ∀ q ∈ L, inner ℝ q.1 z ≠ q.2 := by
    intro L
    induction L with
    | nil =>
        intro _ c ρ hρ
        exact ⟨c, Metric.mem_ball_self hρ, by simp⟩
    | cons p ps ih =>
        intro hL c ρ hρ
        obtain ⟨z₀, hz₀_ball, hz₀_avoid⟩ :=
          ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)) c (ρ / 2) (by linarith)
        by_cases hpz₀ : inner ℝ p.1 z₀ = p.2
        · have hp_ne : p.1 ≠ 0 := hL p (List.mem_cons.mpr (Or.inl rfl))
          have hp_norm_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp_ne
          have hMinGap : ∀ (qs : List (R3 × ℝ)), (∀ q ∈ qs, inner ℝ q.1 z₀ ≠ q.2) →
              ∃ δ : ℝ, 0 < δ ∧ δ ≤ ρ / 2 ∧
                ∀ q ∈ qs, δ * (‖q.1‖ + 1) ≤ |inner ℝ q.1 z₀ - q.2| := by
            intro qs
            induction qs with
            | nil =>
                intro _
                exact ⟨ρ / 2, by linarith, le_rfl, by simp⟩
            | cons q₀ qs' ih_q =>
                intro hqs
                obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hδ₁_gap⟩ :=
                  ih_q (fun q hq => hqs q (List.mem_cons_of_mem _ hq))
                have hq₀_ne : inner ℝ q₀.1 z₀ ≠ q₀.2 :=
                  hqs q₀ (List.mem_cons.mpr (Or.inl rfl))
                have hgap_pos : 0 < |inner ℝ q₀.1 z₀ - q₀.2| :=
                  abs_pos.mpr (sub_ne_zero.mpr hq₀_ne)
                have hden_pos : 0 < ‖q₀.1‖ + 1 := by linarith [norm_nonneg q₀.1]
                let dq : ℝ := |inner ℝ q₀.1 z₀ - q₀.2| / (‖q₀.1‖ + 1)
                have hdq_pos : 0 < dq := div_pos hgap_pos hden_pos
                refine ⟨min δ₁ dq, lt_min hδ₁_pos hdq_pos,
                  le_trans (min_le_left _ _) hδ₁_le, ?_⟩
                intro q hq
                rcases List.mem_cons.mp hq with rfl | hq'
                · calc min δ₁ dq * (‖q.1‖ + 1)
                      ≤ dq * (‖q.1‖ + 1) :=
                        mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hden_pos)
                    _ = |inner ℝ q.1 z₀ - q.2| := div_mul_cancel₀ _ (ne_of_gt hden_pos)
                · have hden_q : 0 ≤ ‖q.1‖ + 1 := by linarith [norm_nonneg q.1]
                  exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hden_q)
                    (hδ₁_gap q hq')
          obtain ⟨δ, hδ_pos, hδ_le, hδ_gap⟩ := hMinGap ps hz₀_avoid
          let s : ℝ := δ / (2 * ‖p.1‖)
          have hs_pos : 0 < s := div_pos hδ_pos (by positivity)
          let z : R3 := z₀ + s • p.1
          have hsp_norm : ‖s • p.1‖ = δ / 2 := by
            rw [norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
            dsimp only [s]
            field_simp [ne_of_gt hp_norm_pos]
          have hdist_zz₀ : dist z z₀ = δ / 2 := by
            rw [dist_eq_norm]
            have : z - z₀ = s • p.1 := by dsimp only [z]; abel
            rw [this, hsp_norm]
          have hdist_zc : dist z c < ρ := by
            calc dist z c
                ≤ dist z z₀ + dist z₀ c := dist_triangle z z₀ c
              _ < δ / 2 + ρ / 2 := by linarith [Metric.mem_ball.mp hz₀_ball]
              _ ≤ ρ := by linarith
          refine ⟨z, Metric.mem_ball.mpr hdist_zc, ?_⟩
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq_ps
          · intro hpz
            have hpz_gt : q.2 < inner ℝ q.1 z := by
              dsimp only [z]
              rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hpz₀]
              have : 0 < s * ‖q.1‖ ^ 2 := by positivity
              linarith
            linarith
          · intro hqz
            have hdiff : inner ℝ q.1 z₀ - q.2 = -inner ℝ q.1 (s • p.1) := by
              dsimp only [z] at hqz
              rw [inner_add_right] at hqz
              linarith
            have habs : |inner ℝ q.1 z₀ - q.2| ≤ ‖q.1‖ * (δ / 2) := by
              rw [hdiff, abs_neg]
              calc |inner ℝ q.1 (s • p.1)|
                  ≤ ‖q.1‖ * ‖s • p.1‖ := abs_real_inner_le_norm q.1 (s • p.1)
                _ = ‖q.1‖ * (δ / 2) := by rw [hsp_norm]
            have hgap := hδ_gap q hq_ps
            have hqn : 0 ≤ ‖q.1‖ := norm_nonneg q.1
            nlinarith
        · refine ⟨z₀, Metric.ball_subset_ball (by linarith) hz₀_ball, ?_⟩
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq_ps
          · exact hpz₀
          · exact hz₀_avoid q hq_ps

  
  have hG2 : ∀ t ∈ N.tets,
      let planes_t := ssbcTetPlanes N Λ t
      let ch_t := ssbcTetChambers N Λ t
      ch_t.Nonempty ∧
      (∀ τ ∈ ch_t,
        τ ∈ arrRealizable planes_t 2 ∧
        arrRank planes_t τ = 3 ∧
        arrBary planes_t 2 τ ∈ wtOpenTet3 ∧
        arrClosedFace planes_t 2 τ ⊆ stdTetSet3) ∧
      (⋃ τ ∈ ch_t, arrClosedFace planes_t 2 τ) = stdTetSet3 := by
    intro t ht
    let planes_t := ssbcTetPlanes N Λ t
    let ch_t := ssbcTetChambers N Λ t
    have hGrid_t := hG1 t ht
    have hSpec_t := hArrPoset planes_t 2 1 hGrid_t
    rcases hSpec_t with ⟨hC1, _hC2, _hC3, hC4, hC5, _hC6, hC7, _hC8, _hC9, hC10,
      _hC11, hC12, _hC13, _hC14, _hC15, _hC16, _hC17, _hC18, _hC19, _hC20, _hC21⟩
    rcases hCard4_ne t (hCard4 t ht) with ⟨h01, h02, h03, h12, h13, h23⟩
    have hPullMem : ∀ α ∈ ℒ, (zhRefPullPlane t α).1 ≠ 0 →
        zhRefPullPlane t α ∈ planes_t := by
      intro α hα hne
      exact List.mem_append_right _
        (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨α, hα, rfl⟩,
          @decide_eq_true _ (Classical.propDecidable _) hne⟩)
    let p₁ : R3 × ℝ := (BraidClosure.mkR3 1 0 0, 0)
    let p₂ : R3 × ℝ := (BraidClosure.mkR3 0 1 0, 0)
    let p₃ : R3 × ℝ := (BraidClosure.mkR3 0 0 1, 0)
    let p₀ : R3 × ℝ := (BraidClosure.mkR3 (-1) (-1) (-1), -1)
    have hp₁_eq : zhRefPullPlane t (Pi.single t.2.1 (1 : ℝ)) = p₁ := by
      ext i
      · fin_cases i <;> simp [zhRefPullPlane, p₁, BraidClosure.mkR3,
          Ne.symm h01, Ne.symm h12, Ne.symm h13]
      · simp [zhRefPullPlane, p₁, Pi.single_apply, h01]
    have hp₂_eq : zhRefPullPlane t (Pi.single t.2.2.1 (1 : ℝ)) = p₂ := by
      ext i
      · fin_cases i <;> simp [zhRefPullPlane, p₂, BraidClosure.mkR3,
          Ne.symm h02, h12, Ne.symm h23]
      · simp [zhRefPullPlane, p₂, Pi.single_apply, h02]
    have hp₃_eq : zhRefPullPlane t (Pi.single t.2.2.2 (1 : ℝ)) = p₃ := by
      ext i
      · fin_cases i <;> simp [zhRefPullPlane, p₃, BraidClosure.mkR3,
          Ne.symm h03, h13, h23]
      · simp [zhRefPullPlane, p₃, Pi.single_apply, h03]
    have hp₀_eq : zhRefPullPlane t (Pi.single t.1 (1 : ℝ)) = p₀ := by
      ext i
      · fin_cases i <;> simp [zhRefPullPlane, p₀, BraidClosure.mkR3,
          Ne.symm h01, Ne.symm h02, Ne.symm h03]
      · simp [zhRefPullPlane, p₀, Pi.single_apply]
    have hp₁_mem : p₁ ∈ planes_t := by
      rw [← hp₁_eq]
      refine hPullMem _ (hSingleMem t.2.1) ?_
      rw [hp₁_eq]; intro h0
      have : (BraidClosure.mkR3 1 0 0) 0 = (0 : R3) 0 := congrArg (fun v : R3 => v 0) h0
      simp [BraidClosure.mkR3] at this
    have hp₂_mem : p₂ ∈ planes_t := by
      rw [← hp₂_eq]
      refine hPullMem _ (hSingleMem t.2.2.1) ?_
      rw [hp₂_eq]; intro h0
      have : (BraidClosure.mkR3 0 1 0) 1 = (0 : R3) 1 := congrArg (fun v : R3 => v 1) h0
      simp [BraidClosure.mkR3] at this
    have hp₃_mem : p₃ ∈ planes_t := by
      rw [← hp₃_eq]
      refine hPullMem _ (hSingleMem t.2.2.2) ?_
      rw [hp₃_eq]; intro h0
      have : (BraidClosure.mkR3 0 0 1) 2 = (0 : R3) 2 := congrArg (fun v : R3 => v 2) h0
      simp [BraidClosure.mkR3] at this
    have hp₀_mem : p₀ ∈ planes_t := by
      rw [← hp₀_eq]
      refine hPullMem _ (hSingleMem t.1) ?_
      rw [hp₀_eq]; intro h0
      have : (BraidClosure.mkR3 (-1) (-1) (-1)) 0 = (0 : R3) 0 := congrArg (fun v : R3 => v 0) h0
      simp [BraidClosure.mkR3] at this
    obtain ⟨n₁, hn₁, hi₁_eq⟩ := List.mem_iff_getElem.mp hp₁_mem
    obtain ⟨n₂, hn₂, hi₂_eq⟩ := List.mem_iff_getElem.mp hp₂_mem
    obtain ⟨n₃, hn₃, hi₃_eq⟩ := List.mem_iff_getElem.mp hp₃_mem
    obtain ⟨n₀, hn₀, hi₀_eq⟩ := List.mem_iff_getElem.mp hp₀_mem
    let i₁ : Fin planes_t.length := ⟨n₁, hn₁⟩
    let i₂ : Fin planes_t.length := ⟨n₂, hn₂⟩
    let i₃ : Fin planes_t.length := ⟨n₃, hn₃⟩
    let i₀ : Fin planes_t.length := ⟨n₀, hn₀⟩

    have hPtSignGt : ∀ (x : R3) (i : Fin planes_t.length),
        arrPtSign planes_t x i = 2 ↔
          (planes_t[i.val]'i.isLt).2 < inner ℝ (planes_t[i.val]'i.isLt).1 x := by
      intro x i
      dsimp only [arrPtSign]
      split_ifs with hlt heq
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h (not_lt_of_gt hlt)⟩
      · exact ⟨fun h => absurd h (by decide), fun h => absurd heq (ne_of_gt h)⟩
      · exact ⟨fun _ => lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq), fun _ => rfl⟩

    have hChProps : ∀ τ ∈ ch_t,
        τ ∈ arrRealizable planes_t 2 ∧
        arrRank planes_t τ = 3 ∧
        arrBary planes_t 2 τ ∈ wtOpenTet3 ∧
        arrClosedFace planes_t 2 τ ⊆ stdTetSet3 := by
      intro τ hτ
      have hτ_filt := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτ
      rcases hτ_filt with ⟨hτ_real, hτ_rk, hb_tet⟩
      let b := arrBary planes_t 2 τ
      have hb_rel : b ∈ arrRelInt planes_t 2 τ := (hC10 τ hτ_real).2.2.1
      have hb_sgn : arrPtSign planes_t b = τ := hb_rel.2
      have hno1 : ∀ i : Fin planes_t.length, τ i ≠ 1 := (hC12 τ hτ_real hτ_rk).1
      rcases hb_tet with ⟨hb0, hb1, hb2, hbsum⟩
      have hSgn2 : ∀ (i : Fin planes_t.length),
          (planes_t[i.val]'i.isLt).2 ≤ inner ℝ (planes_t[i.val]'i.isLt).1 b → τ i = 2 := by
        intro i hle
        have hnotlt : ¬ inner ℝ (planes_t[i.val]'i.isLt).1 b < (planes_t[i.val]'i.isLt).2 :=
          not_lt_of_ge hle
        have hne0 : τ i ≠ 0 := by
          rw [← hb_sgn]
          simp only [arrPtSign, hnotlt, ↓reduceIte]
          split_ifs <;> decide
        have hne1 : τ i ≠ 1 := hno1 i
        have hi_lt : (τ i).val < 3 := (τ i).isLt
        have : (τ i).val = 2 := by omega
        exact Fin.ext this
      have hτ1 : τ i₁ = 2 := by
        apply hSgn2 i₁
        change (planes_t[n₁]'hn₁).2 ≤ inner ℝ (planes_t[n₁]'hn₁).1 b
        rw [hi₁_eq]; dsimp only [p₁]; rw [hMkInner]; linarith
      have hτ2 : τ i₂ = 2 := by
        apply hSgn2 i₂
        change (planes_t[n₂]'hn₂).2 ≤ inner ℝ (planes_t[n₂]'hn₂).1 b
        rw [hi₂_eq]; dsimp only [p₂]; rw [hMkInner]; linarith
      have hτ3 : τ i₃ = 2 := by
        apply hSgn2 i₃
        change (planes_t[n₃]'hn₃).2 ≤ inner ℝ (planes_t[n₃]'hn₃).1 b
        rw [hi₃_eq]; dsimp only [p₃]; rw [hMkInner]; linarith
      have hτ0 : τ i₀ = 2 := by
        apply hSgn2 i₀
        change (planes_t[n₀]'hn₀).2 ≤ inner ℝ (planes_t[n₀]'hn₀).1 b
        rw [hi₀_eq]; dsimp only [p₀]; rw [hMkInner]; linarith
      have hb_open : b ∈ wtOpenTet3 := by
        have h1 := (hPtSignGt b i₁).mp (by rw [hb_sgn, hτ1])
        have h2 := (hPtSignGt b i₂).mp (by rw [hb_sgn, hτ2])
        have h3 := (hPtSignGt b i₃).mp (by rw [hb_sgn, hτ3])
        have h0 := (hPtSignGt b i₀).mp (by rw [hb_sgn, hτ0])
        change (planes_t[n₁]'hn₁).2 < inner ℝ (planes_t[n₁]'hn₁).1 b at h1
        change (planes_t[n₂]'hn₂).2 < inner ℝ (planes_t[n₂]'hn₂).1 b at h2
        change (planes_t[n₃]'hn₃).2 < inner ℝ (planes_t[n₃]'hn₃).1 b at h3
        change (planes_t[n₀]'hn₀).2 < inner ℝ (planes_t[n₀]'hn₀).1 b at h0
        rw [hi₁_eq] at h1; dsimp only [p₁] at h1; rw [hMkInner] at h1
        rw [hi₂_eq] at h2; dsimp only [p₂] at h2; rw [hMkInner] at h2
        rw [hi₃_eq] at h3; dsimp only [p₃] at h3; rw [hMkInner] at h3
        rw [hi₀_eq] at h0; dsimp only [p₀] at h0; rw [hMkInner] at h0
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      have hFaceSub : arrClosedFace planes_t 2 τ ⊆ stdTetSet3 := by
        intro x hx
        have hx1 := (hx.2 i₁).2 (by rw [hτ1]; decide)
        have hx2 := (hx.2 i₂).2 (by rw [hτ2]; decide)
        have hx3 := (hx.2 i₃).2 (by rw [hτ3]; decide)
        have hx0 := (hx.2 i₀).2 (by rw [hτ0]; decide)
        change (planes_t[n₁]'hn₁).2 ≤ inner ℝ (planes_t[n₁]'hn₁).1 x at hx1
        change (planes_t[n₂]'hn₂).2 ≤ inner ℝ (planes_t[n₂]'hn₂).1 x at hx2
        change (planes_t[n₃]'hn₃).2 ≤ inner ℝ (planes_t[n₃]'hn₃).1 x at hx3
        change (planes_t[n₀]'hn₀).2 ≤ inner ℝ (planes_t[n₀]'hn₀).1 x at hx0
        rw [hi₁_eq] at hx1; dsimp only [p₁] at hx1; rw [hMkInner] at hx1
        rw [hi₂_eq] at hx2; dsimp only [p₂] at hx2; rw [hMkInner] at hx2
        rw [hi₃_eq] at hx3; dsimp only [p₃] at hx3; rw [hMkInner] at hx3
        rw [hi₀_eq] at hx0; dsimp only [p₀] at hx0; rw [hMkInner] at hx0
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      exact ⟨hτ_real, hτ_rk, hb_open, hFaceSub⟩

    have hDense : ∀ u ∈ stdTetSet3, ∀ r : ℝ, 0 < r →
        ∃ τ ∈ ch_t, ∃ z ∈ arrClosedFace planes_t 2 τ, dist u z < r := by
      intro u hu r hr
      rcases hu with ⟨hu0, hu1, hu2, husum⟩
      let uc : R3 := wtBary3
      have huc_coords : uc 0 = 1 / 4 ∧ uc 1 = 1 / 4 ∧ uc 2 = 1 / 4 := by
        refine ⟨?_, ?_, ?_⟩ <;> simp [uc, wtBary3, BraidClosure.mkR3]
      have hdiff_norm : ‖uc - u‖ ≤ 2 := by
        have hsq : ‖uc - u‖ ^ 2 = ∑ j : Fin 3, ‖(uc - u).ofLp j‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (uc - u)
        rw [Fin.sum_univ_three] at hsq
        have hc0 : ‖(uc - u).ofLp 0‖ ^ 2 ≤ 1 := by
          simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, huc_coords.1]; nlinarith
        have hc1 : ‖(uc - u).ofLp 1‖ ^ 2 ≤ 1 := by
          simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, huc_coords.2.1]; nlinarith
        have hc2 : ‖(uc - u).ofLp 2‖ ^ 2 ≤ 1 := by
          simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, huc_coords.2.2]; nlinarith
        have hn : 0 ≤ ‖uc - u‖ := norm_nonneg _
        nlinarith
      let θ : ℝ := min (1 / 2) (r / 8)
      have hθ_pos : 0 < θ := lt_min (by norm_num) (by linarith)
      have hθ_le_half : θ ≤ 1 / 2 := min_le_left _ _
      have hθ_le_r8 : θ ≤ r / 8 := min_le_right _ _
      let y₀ : R3 := (1 - θ) • u + θ • uc
      have hy₀_dist : dist y₀ u ≤ r / 4 := by
        rw [dist_eq_norm]
        have hsub : y₀ - u = θ • (uc - u) := by
          dsimp only [y₀]; rw [sub_smul, one_smul, smul_sub]; abel
        rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hθ_pos)]
        nlinarith
      have hy₀_c0 : θ / 4 ≤ y₀ 0 := by
        dsimp only [y₀]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, huc_coords.1]
        nlinarith
      have hy₀_c1 : θ / 4 ≤ y₀ 1 := by
        dsimp only [y₀]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, huc_coords.2.1]
        nlinarith
      have hy₀_c2 : θ / 4 ≤ y₀ 2 := by
        dsimp only [y₀]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, huc_coords.2.2]
        nlinarith
      have hy₀_sum : y₀ 0 + y₀ 1 + y₀ 2 ≤ 1 - θ / 4 := by
        dsimp only [y₀]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          huc_coords.1, huc_coords.2.1, huc_coords.2.2]
        nlinarith
      let ρ₀ : ℝ := min (θ / 16) (r / 4)
      have hρ₀_pos : 0 < ρ₀ := lt_min (by linarith) (by linarith)
      obtain ⟨z, hz_ball, hz_avoid⟩ := hAvoidPlanes planes_t hGrid_t.2.2.1 y₀ ρ₀ hρ₀_pos
      have hz_norm : ‖z - y₀‖ < ρ₀ := by rwa [← dist_eq_norm, ← Metric.mem_ball]
      have hz_coord : ∀ j : Fin 3, |z j - y₀ j| < θ / 16 := by
        intro j
        have h1 : |z j - y₀ j| ≤ ‖z - y₀‖ := by
          simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (z - y₀) j
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le hz_norm (min_le_left _ _))
      have hz0 := (abs_lt.mp (hz_coord 0)).1
      have hz1 := (abs_lt.mp (hz_coord 1)).1
      have hz2 := (abs_lt.mp (hz_coord 2)).1
      have hz0_hi := (abs_lt.mp (hz_coord 0)).2
      have hz1_hi := (abs_lt.mp (hz_coord 1)).2
      have hz2_hi := (abs_lt.mp (hz_coord 2)).2
      have hz_open : z ∈ wtOpenTet3 :=
        ⟨by linarith, by linarith, by linarith, by linarith⟩
      have hz_cube : z ∈ closedCube3 2 := hTetSubCube z (hOpenSubTet z hz_open)
      let τ : ArrSign planes_t.length := arrPtSign planes_t z
      have hτ_real : τ ∈ arrRealizable planes_t 2 := (hC4 z hz_cube).1
      have hz_face : z ∈ arrClosedFace planes_t 2 τ :=
        (hC5 τ hτ_real z hz_cube).mpr (hC1 τ)
      have hτ_no1 : ∀ i : Fin planes_t.length, τ i ≠ 1 := by
        intro i hi
        have hmem : planes_t[i.val]'i.isLt ∈ planes_t := List.getElem_mem i.isLt
        have hne : inner ℝ (planes_t[i.val]'i.isLt).1 z ≠ (planes_t[i.val]'i.isLt).2 :=
          hz_avoid _ hmem
        by_cases hlt : inner ℝ (planes_t[i.val]'i.isLt).1 z < (planes_t[i.val]'i.isLt).2
        · simp only [τ, arrPtSign, hlt, ↓reduceIte] at hi
          exact absurd hi (by decide)
        · simp only [τ, arrPtSign, hlt, hne, ↓reduceIte] at hi
          exact absurd hi (by decide)
      have hDirTop : arrDirSubmod planes_t τ = ⊤ :=
        Submodule.eq_top_iff'.mpr (fun v i hi => absurd hi (hτ_no1 i))
      have hτ_rk : arrRank planes_t τ = 3 := by
        dsimp only [arrRank]
        rw [hDirTop, finrank_top]
        exact finrank_euclideanSpace_fin
      rcases hz_open with ⟨hz_p0, hz_p1, hz_p2, hz_psum⟩
      have hτ1 : τ i₁ = 2 := by
        rw [hPtSignGt z i₁]
        change (planes_t[n₁]'hn₁).2 < inner ℝ (planes_t[n₁]'hn₁).1 z
        rw [hi₁_eq]; dsimp only [p₁]; rw [hMkInner]; linarith
      have hτ2 : τ i₂ = 2 := by
        rw [hPtSignGt z i₂]
        change (planes_t[n₂]'hn₂).2 < inner ℝ (planes_t[n₂]'hn₂).1 z
        rw [hi₂_eq]; dsimp only [p₂]; rw [hMkInner]; linarith
      have hτ3 : τ i₃ = 2 := by
        rw [hPtSignGt z i₃]
        change (planes_t[n₃]'hn₃).2 < inner ℝ (planes_t[n₃]'hn₃).1 z
        rw [hi₃_eq]; dsimp only [p₃]; rw [hMkInner]; linarith
      have hτ0 : τ i₀ = 2 := by
        rw [hPtSignGt z i₀]
        change (planes_t[n₀]'hn₀).2 < inner ℝ (planes_t[n₀]'hn₀).1 z
        rw [hi₀_eq]; dsimp only [p₀]; rw [hMkInner]; linarith
      have hb_rel : arrBary planes_t 2 τ ∈ arrRelInt planes_t 2 τ := (hC10 τ hτ_real).2.2.1
      have hb_face : arrBary planes_t 2 τ ∈ arrClosedFace planes_t 2 τ := by
        rw [hC5 τ hτ_real _ hb_rel.1, hb_rel.2]
        exact hC1 τ
      have hb_tet : arrBary planes_t 2 τ ∈ stdTetSet3 := by
        have hx1 := (hb_face.2 i₁).2 (by rw [hτ1]; decide)
        have hx2 := (hb_face.2 i₂).2 (by rw [hτ2]; decide)
        have hx3 := (hb_face.2 i₃).2 (by rw [hτ3]; decide)
        have hx0 := (hb_face.2 i₀).2 (by rw [hτ0]; decide)
        change (planes_t[n₁]'hn₁).2 ≤ inner ℝ (planes_t[n₁]'hn₁).1 _ at hx1
        change (planes_t[n₂]'hn₂).2 ≤ inner ℝ (planes_t[n₂]'hn₂).1 _ at hx2
        change (planes_t[n₃]'hn₃).2 ≤ inner ℝ (planes_t[n₃]'hn₃).1 _ at hx3
        change (planes_t[n₀]'hn₀).2 ≤ inner ℝ (planes_t[n₀]'hn₀).1 _ at hx0
        rw [hi₁_eq] at hx1; dsimp only [p₁] at hx1; rw [hMkInner] at hx1
        rw [hi₂_eq] at hx2; dsimp only [p₂] at hx2; rw [hMkInner] at hx2
        rw [hi₃_eq] at hx3; dsimp only [p₃] at hx3; rw [hMkInner] at hx3
        rw [hi₀_eq] at hx0; dsimp only [p₀] at hx0; rw [hMkInner] at hx0
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      have hτ_ch : τ ∈ ch_t :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hτ_real, hτ_rk, hb_tet⟩
      have hdist_uz : dist u z < r := by
        rw [dist_comm]
        calc dist z u
            ≤ dist z y₀ + dist y₀ u := dist_triangle z y₀ u
          _ < ρ₀ + r / 4 := by linarith [Metric.mem_ball.mp hz_ball]
          _ ≤ r / 4 + r / 4 := by linarith [min_le_right (θ / 16) (r / 4)]
          _ < r := by linarith
      exact ⟨τ, hτ_ch, z, hz_face, hdist_uz⟩

    have hBaryTet : wtBary3 ∈ stdTetSet3 := by
      dsimp only [stdTetSet3]
      simp [wtBary3, BraidClosure.mkR3]
      norm_num
    obtain ⟨τ₀, hτ₀_ch, _⟩ := hDense wtBary3 hBaryTet 1 (by norm_num)
    have hChNe : ch_t.Nonempty := ⟨τ₀, hτ₀_ch⟩
    have hUnionEq : (⋃ τ ∈ ch_t, arrClosedFace planes_t 2 τ) = stdTetSet3 := by
      apply Set.Subset.antisymm
      · intro x hx
        rcases Set.mem_iUnion₂.mp hx with ⟨τ, hτ, hx_face⟩
        exact (hChProps τ hτ).2.2.2 hx_face
      · have hClosed : IsClosed (⋃ τ ∈ ch_t, arrClosedFace planes_t 2 τ) := by
          refine Set.Finite.isClosed_biUnion ch_t.finite_toSet ?_
          intro τ hτ
          exact (hC7 τ (hChProps τ hτ).1).2.1.isClosed
        intro u hu
        rw [← hClosed.closure_eq, Metric.mem_closure_iff]
        intro r hr
        obtain ⟨τ, hτ, z, hz_face, hdist⟩ := hDense u hu r hr
        exact ⟨z, Set.mem_iUnion₂.mpr ⟨τ, hτ, hz_face⟩, hdist⟩
    exact ⟨hChNe, hChProps, hUnionEq⟩

  
  let signOf : ℝ → Fin 3 := fun d => if d < 0 then 0 else if d = 0 then 1 else 2
  have hPtSignEq : ∀ (planes : List (R3 × ℝ)) (x : R3) (i : Fin planes.length),
      arrPtSign planes x i =
        signOf (inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2) := by
    intro planes x i
    simp only [arrPtSign, signOf, sub_lt_zero, sub_eq_zero]

  have hG3 : ∀ t ∈ N.tets, ∀ u ∈ stdTetSet3, ∀ u' ∈ stdTetSet3,
      arrSignLe (arrPtSign (ssbcTetPlanes N Λ t) u)
                (arrPtSign (ssbcTetPlanes N Λ t) u') ↔
      arrSignLe (zhRefGlobSign ℒ (zhStdTetEmbed N.n t u))
                (zhRefGlobSign ℒ (zhStdTetEmbed N.n t u')) := by
    intro t ht u hu u' hu'
    let planes_t := ssbcTetPlanes N Λ t
    constructor
    · intro hLe idx
      let α := ℒ[idx.val]'idx.isLt
      let p := zhRefPullPlane t α
      have hα_mem : α ∈ ℒ := List.getElem_mem idx.isLt
      have hgu : zhRefGlobSign ℒ (zhStdTetEmbed N.n t u) idx =
          signOf (inner ℝ p.1 u - p.2) := by
        change signOf (zhRefEvalLin α (zhStdTetEmbed N.n t u)) = _
        rw [hEvalPull t α u]
      have hgu' : zhRefGlobSign ℒ (zhStdTetEmbed N.n t u') idx =
          signOf (inner ℝ p.1 u' - p.2) := by
        change signOf (zhRefEvalLin α (zhStdTetEmbed N.n t u')) = _
        rw [hEvalPull t α u']
      rw [hgu, hgu']
      by_cases hp0 : p.1 = 0
      · left; rw [hp0, inner_zero_left, inner_zero_left]
      · have hp_mem : p ∈ planes_t :=
          List.mem_append_right _
            (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨α, hα_mem, rfl⟩,
              @decide_eq_true _ (Classical.propDecidable _) hp0⟩)
        obtain ⟨n_p, hn_p, hi_p⟩ := List.mem_iff_getElem.mp hp_mem
        let i_p : Fin planes_t.length := ⟨n_p, hn_p⟩
        have h1 : arrPtSign planes_t u i_p = signOf (inner ℝ p.1 u - p.2) := by
          rw [hPtSignEq]; change signOf (inner ℝ (planes_t[n_p]'hn_p).1 u - (planes_t[n_p]'hn_p).2) = _
          rw [hi_p]
        have h2 : arrPtSign planes_t u' i_p = signOf (inner ℝ p.1 u' - p.2) := by
          rw [hPtSignEq]; change signOf (inner ℝ (planes_t[n_p]'hn_p).1 u' - (planes_t[n_p]'hn_p).2) = _
          rw [hi_p]
        rw [← h1, ← h2]
        exact hLe i_p
    · intro hGlob i_p
      let p := planes_t[i_p.val]'i_p.isLt
      have hp_mem : p ∈ planes_t := List.getElem_mem i_p.isLt
      rw [hPtSignEq planes_t u i_p, hPtSignEq planes_t u' i_p]
      change signOf (inner ℝ p.1 u - p.2) = signOf (inner ℝ p.1 u' - p.2) ∨
        signOf (inner ℝ p.1 u - p.2) = 1
      rcases List.mem_append.mp hp_mem with hp_grid | hp_pull
      · simp only [arrGridPlanes, List.mem_flatMap, List.mem_map, List.mem_finRange,
          true_and] at hp_grid
        rcases hp_grid with ⟨j, k, hk, hp_eq⟩
        have hAxis : ∀ x : R3, inner ℝ (arrAxisVec j) x = x j := by
          intro x
          fin_cases j <;> simp [arrAxisVec, hMkInner]
        have hTetBnd : ∀ x ∈ stdTetSet3, 0 ≤ x j ∧ x j ≤ 1 := by
          intro x hx
          rcases hx with ⟨hx0, hx1, hx2, hxsum⟩
          fin_cases j
          · change 0 ≤ x 0 ∧ x 0 ≤ 1; constructor <;> linarith
          · change 0 ≤ x 1 ∧ x 1 ≤ 1; constructor <;> linarith
          · change 0 ≤ x 2 ∧ x 2 ≤ 1; constructor <;> linarith
        have hu_bnd := hTetBnd u hu
        have hu'_bnd := hTetBnd u' hu'
        have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by
          simp [List.range_succ] at hk
          rcases hk with rfl | rfl | rfl
          · exact Or.inl (by norm_num)
          · exact Or.inr (Or.inl (by norm_num))
          · exact Or.inr (Or.inr (by norm_num))
        rcases hk_cases with rfl | rfl | rfl
        · left
          rw [← hp_eq]; dsimp only; rw [hAxis u, hAxis u']
          have hpos_u : 0 < u j - (-2 + (0 : ℝ) * (2 / ((1 : ℕ) : ℝ))) := by norm_num; linarith
          have hpos_u' : 0 < u' j - (-2 + (0 : ℝ) * (2 / ((1 : ℕ) : ℝ))) := by norm_num; linarith
          have hnl_u : ¬ u j - (-2 + (0 : ℝ) * (2 / ((1 : ℕ) : ℝ))) < 0 := not_lt_of_gt hpos_u
          have hne_u : u j - (-2 + (0 : ℝ) * (2 / ((1 : ℕ) : ℝ))) ≠ 0 := ne_of_gt hpos_u
          have hnl_u' : ¬ u' j - (-2 + (0 : ℝ) * (2 / ((1 : ℕ) : ℝ))) < 0 := not_lt_of_gt hpos_u'
          have hne_u' : u' j - (-2 + (0 : ℝ) * (2 / ((1 : ℕ) : ℝ))) ≠ 0 := ne_of_gt hpos_u'
          simp only [signOf, hnl_u, hne_u, hnl_u', hne_u', ↓reduceIte]
        · let v_j : Fin N.n :=
            if j.val = 0 then t.2.1 else if j.val = 1 then t.2.2.1 else t.2.2.2
          have hv_mem : (Pi.single v_j (1 : ℝ) : Fin N.n → ℝ) ∈ ℒ := hSingleMem v_j
          obtain ⟨m_j, hm_j, hidx_j⟩ := List.mem_iff_getElem.mp hv_mem
          let idx_j : Fin ℒ.length := ⟨m_j, hm_j⟩
          have hCoord_vj : ∀ x : R3, (zhStdTetEmbed N.n t x) v_j = x j := by
            intro x
            rcases hEmbedCoords t (hCard4 t ht) x with ⟨_, h1, h2, h3, _⟩
            fin_cases j <;> simp [v_j, h1, h2, h3]
          have hValEq : ∀ x : R3,
              signOf (inner ℝ p.1 x - p.2) = zhRefGlobSign ℒ (zhStdTetEmbed N.n t x) idx_j := by
            intro x
            change signOf (inner ℝ p.1 x - p.2) =
              signOf (zhRefEvalLin (ℒ[m_j]'hm_j) (zhStdTetEmbed N.n t x))
            congr 1
            rw [← hp_eq]; dsimp only
            rw [hAxis x, hidx_j, hEvalSingle v_j, hCoord_vj x]
            norm_num
          rw [hValEq u, hValEq u']
          exact hGlob idx_j
        · left
          rw [← hp_eq]; dsimp only; rw [hAxis u, hAxis u']
          have hneg_u : u j - (-2 + (2 : ℝ) * (2 / ((1 : ℕ) : ℝ))) < 0 := by norm_num; linarith
          have hneg_u' : u' j - (-2 + (2 : ℝ) * (2 / ((1 : ℕ) : ℝ))) < 0 := by norm_num; linarith
          simp only [signOf, hneg_u, hneg_u', ↓reduceIte]
      · rcases (List.mem_map.mp (List.mem_filter.mp hp_pull).1) with ⟨α, hα_mem, hp_eq⟩
        obtain ⟨m_α, hm_α, hidx_α⟩ := List.mem_iff_getElem.mp hα_mem
        let idx_α : Fin ℒ.length := ⟨m_α, hm_α⟩
        have hValEq : ∀ x : R3,
            signOf (inner ℝ p.1 x - p.2) = zhRefGlobSign ℒ (zhStdTetEmbed N.n t x) idx_α := by
          intro x
          change signOf (inner ℝ p.1 x - p.2) =
            signOf (zhRefEvalLin (ℒ[m_α]'hm_α) (zhStdTetEmbed N.n t x))
          rw [hidx_α, hEvalPull t α x, hp_eq]
        rw [hValEq u, hValEq u']
        exact hGlob idx_α

  
  have hG5 : ∀ u : Fin (ssbcRefMan3 N Λ).n,
      ((ssbcActiveGlobVerts N Λ).equivFin.symm u).1 =
        zhRefGlobSign ℒ (ssbcBaseVert N Λ u) := by
    intro u
    dsimp only [ssbcBaseVert]
    exact (Classical.choose_spec
      (Finset.mem_image.mp (Classical.choose_spec
        (Finset.mem_biUnion.mp ((ssbcActiveGlobVerts N Λ).equivFin.symm u).2)).2)).2.symm

  
  have hSignLeRefl : ∀ {L : ℕ} (ω : ArrSign L), arrSignLe ω ω :=
    fun _ _ => Or.inl rfl

  have hSignLeTrans : ∀ {L : ℕ} {ω₁ ω₂ ω₃ : ArrSign L},
      arrSignLe ω₁ ω₂ → arrSignLe ω₂ ω₃ → arrSignLe ω₁ ω₃ := by
    intro L ω₁ ω₂ ω₃ h12 h23 i
    rcases h12 i with h1 | h1
    · rcases h23 i with h2 | h2
      · exact Or.inl (h1.trans h2)
      · exact Or.inr (h1.trans h2)
    · exact Or.inr h1

  
  have hActiveProps : ∀ t ∈ N.tets,
      ∀ μ ∈ arrActiveVerts (ssbcTetPlanes N Λ t) 2 (ssbcTetChambers N Λ t),
      μ ∈ arrRealizable (ssbcTetPlanes N Λ t) 2 ∧
      arrClosedFace (ssbcTetPlanes N Λ t) 2 μ ⊆ stdTetSet3 ∧
      arrBary (ssbcTetPlanes N Λ t) 2 μ ∈ stdTetSet3 := by
    intro t ht μ hμ
    let planes_t := ssbcTetPlanes N Λ t
    let ch_t := ssbcTetChambers N Λ t
    have hSpec_t := hArrPoset planes_t 2 1 (hG1 t ht)
    rcases hSpec_t with ⟨hC1, _hC2, _hC3, _hC4, hC5, hC6, _hC7, _hC8, _hC9, hC10,
      _hC11, _hC12, _hC13, _hC14, _hC15, _hC16, _hC17, _hC18, _hC19, _hC20, hC21⟩
    have hG2_t := hG2 t ht
    have hComb := hC21 ch_t hG2_t.1
      (fun τ hτ => ⟨(hG2_t.2.1 τ hτ).1, (hG2_t.2.1 τ hτ).2.1⟩)
    rcases (hComb.1 μ).mp hμ with ⟨hμ_real, τ₃, hτ₃_ch, hle⟩
    have hSub : arrClosedFace planes_t 2 μ ⊆ stdTetSet3 :=
      ((hC6 μ hμ_real τ₃ (hG2_t.2.1 τ₃ hτ₃_ch).1).mpr hle).trans
        (hG2_t.2.1 τ₃ hτ₃_ch).2.2.2
    have hb_rel : arrBary planes_t 2 μ ∈ arrRelInt planes_t 2 μ := (hC10 μ hμ_real).2.2.1
    have hb_face : arrBary planes_t 2 μ ∈ arrClosedFace planes_t 2 μ := by
      rw [hC5 μ hμ_real _ hb_rel.1, hb_rel.2]
      exact hC1 μ
    exact ⟨hμ_real, hSub, hSub hb_face⟩

  
  have hTransferFace : ∀ (t₁ t₂ : Fin N.n × Fin N.n × Fin N.n × Fin N.n),
      t₁ ∈ N.tets → t₂ ∈ N.tets →
      ∀ (μ₁ : ArrSign (ssbcTetPlanes N Λ t₁).length)
        (μ₂ : ArrSign (ssbcTetPlanes N Λ t₂).length),
      μ₁ ∈ arrActiveVerts (ssbcTetPlanes N Λ t₁) 2 (ssbcTetChambers N Λ t₁) →
      μ₂ ∈ arrActiveVerts (ssbcTetPlanes N Λ t₂) 2 (ssbcTetChambers N Λ t₂) →
      arrSignLe
        (zhRefGlobSign ℒ (zhStdTetEmbed N.n t₁ (arrBary (ssbcTetPlanes N Λ t₁) 2 μ₁)))
        (zhRefGlobSign ℒ (zhStdTetEmbed N.n t₂ (arrBary (ssbcTetPlanes N Λ t₂) 2 μ₂))) →
      ∀ x ∈ arrClosedFace (ssbcTetPlanes N Λ t₁) 2 μ₁,
        invE t₂ (zhStdTetEmbed N.n t₁ x) ∈ arrClosedFace (ssbcTetPlanes N Λ t₂) 2 μ₂ ∧
        zhStdTetEmbed N.n t₂ (invE t₂ (zhStdTetEmbed N.n t₁ x)) = zhStdTetEmbed N.n t₁ x := by
    intro t₁ t₂ ht₁ ht₂ μ₁ μ₂ hμ₁ hμ₂ hGlobLe x hx
    let planes₁ := ssbcTetPlanes N Λ t₁
    let planes₂ := ssbcTetPlanes N Λ t₂
    rcases hActiveProps t₁ ht₁ μ₁ hμ₁ with ⟨hμ₁_real, hμ₁_sub, hb₁_tet⟩
    rcases hActiveProps t₂ ht₂ μ₂ hμ₂ with ⟨hμ₂_real, _hμ₂_sub, hb₂_tet⟩
    have hSpec₁ := hArrPoset planes₁ 2 1 (hG1 t₁ ht₁)
    have hSpec₂ := hArrPoset planes₂ 2 1 (hG1 t₂ ht₂)
    let b₁ := arrBary planes₁ 2 μ₁
    let b₂ := arrBary planes₂ 2 μ₂
    have hx_tet : x ∈ stdTetSet3 := hμ₁_sub hx
    have hb₁_sgn : arrPtSign planes₁ b₁ = μ₁ :=
      (hSpec₁.2.2.2.2.2.2.2.2.2.1 μ₁ hμ₁_real).2.2.1.2
    have hb₂_sgn : arrPtSign planes₂ b₂ = μ₂ :=
      (hSpec₂.2.2.2.2.2.2.2.2.2.1 μ₂ hμ₂_real).2.2.1.2
    have hx_le_b₁ : arrSignLe (arrPtSign planes₁ x) (arrPtSign planes₁ b₁) := by
      rw [hb₁_sgn]
      exact (hSpec₁.2.2.2.2.1 μ₁ hμ₁_real x (hTetSubCube x hx_tet)).mp hx
    have hGlob_x_b₁ :
        arrSignLe (zhRefGlobSign ℒ (zhStdTetEmbed N.n t₁ x))
                  (zhRefGlobSign ℒ (zhStdTetEmbed N.n t₁ b₁)) :=
      (hG3 t₁ ht₁ x hx_tet b₁ hb₁_tet).mp hx_le_b₁
    have hGlob_x_b₂ :
        arrSignLe (zhRefGlobSign ℒ (zhStdTetEmbed N.n t₁ x))
                  (zhRefGlobSign ℒ (zhStdTetEmbed N.n t₂ b₂)) :=
      hSignLeTrans hGlob_x_b₁ hGlobLe
    have hEx_mem₁ : zhStdTetEmbed N.n t₁ x ∈ zhSimplexCarrier N.n (zhTetFinset t₁) :=
      hEmbedMemSimp t₁ (hCard4 t₁ ht₁) x hx_tet
    have hEx_mem₂ : zhStdTetEmbed N.n t₁ x ∈ zhSimplexCarrier N.n (zhTetFinset t₂) := by
      refine ⟨hEx_mem₁.1, hEx_mem₁.2.1, ?_⟩
      intro j hj
      obtain ⟨m_j, hm_j, hidx_j⟩ := List.mem_iff_getElem.mp (hSingleMem j)
      let idx_j : Fin ℒ.length := ⟨m_j, hm_j⟩
      have hb₂_zero : (zhStdTetEmbed N.n t₂ b₂) j = 0 :=
        (hEmbedCoords t₂ (hCard4 t₂ ht₂) b₂).2.2.2.2 j hj
      have hb₂_s1 : zhRefGlobSign ℒ (zhStdTetEmbed N.n t₂ b₂) idx_j = 1 := by
        change signOf (zhRefEvalLin (ℒ[m_j]'hm_j) (zhStdTetEmbed N.n t₂ b₂)) = 1
        rw [hidx_j, hEvalSingle j, hb₂_zero]
        dsimp only [signOf]; norm_num
      have hx_s1 : zhRefGlobSign ℒ (zhStdTetEmbed N.n t₁ x) idx_j = 1 := by
        rcases hGlob_x_b₂ idx_j with h | h
        · exact h.trans hb₂_s1
        · exact h
      change signOf (zhRefEvalLin (ℒ[m_j]'hm_j) (zhStdTetEmbed N.n t₁ x)) = 1 at hx_s1
      rw [hidx_j, hEvalSingle j] at hx_s1
      dsimp only [signOf] at hx_s1
      split_ifs at hx_s1 with hlt heq
      · exact absurd hx_s1 (by decide)
      · exact heq
      · exact absurd hx_s1 (by decide)
    rcases hInvERight t₂ (hCard4 t₂ ht₂) (zhStdTetEmbed N.n t₁ x) hEx_mem₂ with ⟨hy_tet, hy_eq⟩
    let y := invE t₂ (zhStdTetEmbed N.n t₁ x)
    have hGlob_y_b₂ :
        arrSignLe (zhRefGlobSign ℒ (zhStdTetEmbed N.n t₂ y))
                  (zhRefGlobSign ℒ (zhStdTetEmbed N.n t₂ b₂)) := by
      rwa [hy_eq]
    have hy_le_b₂ : arrSignLe (arrPtSign planes₂ y) μ₂ := by
      rw [← hb₂_sgn]
      exact (hG3 t₂ ht₂ y hy_tet b₂ hb₂_tet).mpr hGlob_y_b₂
    have hy_face : y ∈ arrClosedFace planes₂ 2 μ₂ :=
      (hSpec₂.2.2.2.2.1 μ₂ hμ₂_real y (hTetSubCube y hy_tet)).mpr hy_le_b₂
    exact ⟨hy_face, hy_eq⟩

  
  have hRepPtEqBary : ∀ (planes : List (R3 × ℝ)),
      ArrPosetDiamondAndCarrierSpec planes 2 1 →
      ∀ ν ∈ arrRealizable planes 2, arrRank planes ν = 0 →
      arrRepPt planes 2 ν = arrBary planes 2 ν := by
    intro planes hSpec ν hν hRk0
    have hne : (arrRelInt planes 2 ν).Nonempty :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hν).2
    have hChosen : arrRepPt planes 2 ν ∈ arrRelInt planes 2 ν := by
      simp only [arrRepPt, hne, ↓reduceDIte]
      exact Classical.choose_spec hne
    have hSing : arrRelInt planes 2 ν = {arrBary planes 2 ν} :=
      (hSpec.2.2.2.2.2.2.2.2.2.2.1 ν hν hRk0).1
    rw [hSing] at hChosen
    exact Set.mem_singleton_iff.mp hChosen

  
  let transfer0 : (t_a t_b : Fin N.n × Fin N.n × Fin N.n × Fin N.n) →
      ArrSign (ssbcTetPlanes N Λ t_a).length →
      ArrSign (ssbcTetPlanes N Λ t_b).length :=
    fun t_a t_b ν_a =>
      arrPtSign (ssbcTetPlanes N Λ t_b)
        (invE t_b (zhStdTetEmbed N.n t_a (arrRepPt (ssbcTetPlanes N Λ t_a) 2 ν_a)))

  have hTransferVert0 : ∀ (t_a t_b : Fin N.n × Fin N.n × Fin N.n × Fin N.n),
      t_a ∈ N.tets → t_b ∈ N.tets →
      ∀ (τ_a : ArrSign (ssbcTetPlanes N Λ t_a).length)
        (τ_b : ArrSign (ssbcTetPlanes N Λ t_b).length),
      τ_a ∈ arrActiveVerts (ssbcTetPlanes N Λ t_a) 2 (ssbcTetChambers N Λ t_a) →
      τ_b ∈ arrActiveVerts (ssbcTetPlanes N Λ t_b) 2 (ssbcTetChambers N Λ t_b) →
      zhRefGlobSign ℒ (zhStdTetEmbed N.n t_a (arrBary (ssbcTetPlanes N Λ t_a) 2 τ_a)) =
        zhRefGlobSign ℒ (zhStdTetEmbed N.n t_b (arrBary (ssbcTetPlanes N Λ t_b) 2 τ_b)) →
      ∀ ν_a ∈ arrVerts0 (ssbcTetPlanes N Λ t_a) 2 τ_a,
        transfer0 t_a t_b ν_a ∈ arrVerts0 (ssbcTetPlanes N Λ t_b) 2 τ_b ∧
        transfer0 t_b t_a (transfer0 t_a t_b ν_a) = ν_a ∧
        zhStdTetEmbed N.n t_a (arrRepPt (ssbcTetPlanes N Λ t_a) 2 ν_a) =
          zhStdTetEmbed N.n t_b (arrRepPt (ssbcTetPlanes N Λ t_b) 2 (transfer0 t_a t_b ν_a)) := by
    intro t_a t_b ht_a ht_b τ_a τ_b hτ_a hτ_b hGlobEq ν_a hν_a
    let planes_a := ssbcTetPlanes N Λ t_a
    let planes_b := ssbcTetPlanes N Λ t_b
    let ch_a := ssbcTetChambers N Λ t_a
    let ch_b := ssbcTetChambers N Λ t_b
    have hSpec_a := hArrPoset planes_a 2 1 (hG1 t_a ht_a)
    have hSpec_b := hArrPoset planes_b 2 1 (hG1 t_b ht_b)
    have hG2_a := hG2 t_a ht_a
    have hG2_b := hG2 t_b ht_b
    have hC21_a := hSpec_a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ch_a hG2_a.1
      (fun τ hτ => ⟨(hG2_a.2.1 τ hτ).1, (hG2_a.2.1 τ hτ).2.1⟩)
    have hC21_b := hSpec_b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ch_b hG2_b.1
      (fun τ hτ => ⟨(hG2_b.2.1 τ hτ).1, (hG2_b.2.1 τ hτ).2.1⟩)
    rcases ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hν_a) with
      ⟨hν_a_real, hν_a_rk, hν_a_le⟩
    rcases (hC21_a.1 τ_a).mp hτ_a with ⟨hτ_a_real, τ3_a, hτ3_a, hτ_a_le3⟩
    rcases (hC21_b.1 τ_b).mp hτ_b with ⟨hτ_b_real, τ3_b, hτ3_b, hτ_b_le3⟩
    have hν_a_act : ν_a ∈ arrActiveVerts planes_a 2 ch_a :=
      (hC21_a.1 ν_a).mpr ⟨hν_a_real, τ3_a, hτ3_a, hSignLeTrans hν_a_le hτ_a_le3⟩
    let u_a := arrRepPt planes_a 2 ν_a
    have hu_a_eq_bary : u_a = arrBary planes_a 2 ν_a :=
      hRepPtEqBary planes_a hSpec_a ν_a hν_a_real hν_a_rk
    have hu_a_rel : u_a ∈ arrRelInt planes_a 2 ν_a := by
      rw [hu_a_eq_bary]
      exact (hSpec_a.2.2.2.2.2.2.2.2.2.1 ν_a hν_a_real).2.2.1
    have hu_a_face_ν : u_a ∈ arrClosedFace planes_a 2 ν_a := by
      rw [hSpec_a.2.2.2.2.1 ν_a hν_a_real u_a hu_a_rel.1, hu_a_rel.2]
      exact hSignLeRefl ν_a
    have hu_a_face_τ : u_a ∈ arrClosedFace planes_a 2 τ_a :=
      ((hSpec_a.2.2.2.2.2.1 ν_a hν_a_real τ_a hτ_a_real).mpr hν_a_le) hu_a_face_ν
    have hGlobLe_ab :
        arrSignLe (zhRefGlobSign ℒ (zhStdTetEmbed N.n t_a (arrBary planes_a 2 τ_a)))
                  (zhRefGlobSign ℒ (zhStdTetEmbed N.n t_b (arrBary planes_b 2 τ_b))) := by
      rw [hGlobEq]; exact hSignLeRefl _
    rcases hTransferFace t_a t_b ht_a ht_b τ_a τ_b hτ_a hτ_b hGlobLe_ab u_a hu_a_face_τ with
      ⟨hu_b_face_τ, hu_b_embed⟩
    let u_b := invE t_b (zhStdTetEmbed N.n t_a u_a)
    let ν_b := transfer0 t_a t_b ν_a
    have hν_b_def : ν_b = arrPtSign planes_b u_b := rfl
    have hu_b_tet : u_b ∈ stdTetSet3 := (hActiveProps t_b ht_b τ_b hτ_b).2.1 hu_b_face_τ
    have hu_b_cube : u_b ∈ closedCube3 2 := hTetSubCube u_b hu_b_tet
    have hν_b_real : ν_b ∈ arrRealizable planes_b 2 := (hSpec_b.2.2.2.1 u_b hu_b_cube).1
    have hu_b_rel : u_b ∈ arrRelInt planes_b 2 ν_b := (hSpec_b.2.2.2.1 u_b hu_b_cube).2
    have hν_b_le : arrSignLe ν_b τ_b :=
      (hSpec_b.2.2.2.2.1 τ_b hτ_b_real u_b hu_b_cube).mp hu_b_face_τ
    have hν_b_rk : arrRank planes_b ν_b = 0 := by
      by_contra hne0
      have hpos : 0 < arrRank planes_b ν_b := Nat.pos_of_ne_zero hne0
      obtain ⟨σ_b, hσ_b_real, ⟨hσ_b_le, hσ_b_ne⟩, _⟩ :=
        hSpec_b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ν_b hν_b_real hpos
      have hσ_b_act : σ_b ∈ arrActiveVerts planes_b 2 ch_b :=
        (hC21_b.1 σ_b).mpr ⟨hσ_b_real, τ3_b, hτ3_b,
          hSignLeTrans hσ_b_le (hSignLeTrans hν_b_le hτ_b_le3)⟩
      let v_b := arrBary planes_b 2 σ_b
      have hv_b_rel : v_b ∈ arrRelInt planes_b 2 σ_b :=
        (hSpec_b.2.2.2.2.2.2.2.2.2.1 σ_b hσ_b_real).2.2.1
      have hv_b_face : v_b ∈ arrClosedFace planes_b 2 σ_b := by
        rw [hSpec_b.2.2.2.2.1 σ_b hσ_b_real v_b hv_b_rel.1, hv_b_rel.2]
        exact hSignLeRefl σ_b
      have hv_b_tet : v_b ∈ stdTetSet3 := (hActiveProps t_b ht_b σ_b hσ_b_act).2.2
      have hv_ne_u : v_b ≠ u_b := by
        intro hEq
        apply hσ_b_ne
        rw [← hv_b_rel.2, hEq]
      have hGlob_vb_ua :
          arrSignLe (zhRefGlobSign ℒ (zhStdTetEmbed N.n t_b v_b))
                    (zhRefGlobSign ℒ (zhStdTetEmbed N.n t_a (arrBary planes_a 2 ν_a))) := by
        rw [← hu_a_eq_bary, ← hu_b_embed]
        apply (hG3 t_b ht_b v_b hv_b_tet u_b hu_b_tet).mp
        rw [hv_b_rel.2, ← hν_b_def]
        exact hσ_b_le
      rcases hTransferFace t_b t_a ht_b ht_a σ_b ν_a hσ_b_act hν_a_act hGlob_vb_ua v_b hv_b_face
        with ⟨hv_a_face, hv_a_embed⟩
      have hSing_a : arrClosedFace planes_a 2 ν_a = {arrBary planes_a 2 ν_a} :=
        (hSpec_a.2.2.2.2.2.2.2.2.2.2.1 ν_a hν_a_real hν_a_rk).2
      rw [hSing_a, ← hu_a_eq_bary] at hv_a_face
      have hv_a_eq : invE t_a (zhStdTetEmbed N.n t_b v_b) = u_a :=
        Set.mem_singleton_iff.mp hv_a_face
      have hEmb_eq : zhStdTetEmbed N.n t_b v_b = zhStdTetEmbed N.n t_b u_b := by
        rw [← hv_a_embed, hv_a_eq, hu_b_embed]
      have hv_eq_u : v_b = u_b := by
        calc v_b = invE t_b (zhStdTetEmbed N.n t_b v_b) :=
              (hInvELeft t_b (hCard4 t_b ht_b) v_b).symm
          _ = invE t_b (zhStdTetEmbed N.n t_b u_b) := by rw [hEmb_eq]
          _ = u_b := hInvELeft t_b (hCard4 t_b ht_b) u_b
      exact hv_ne_u hv_eq_u
    have hν_b_v0 : ν_b ∈ arrVerts0 planes_b 2 τ_b :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hν_b_real, hν_b_rk, hν_b_le⟩
    have hu_b_eq_rep : arrRepPt planes_b 2 ν_b = u_b := by
      have hSing_b : arrRelInt planes_b 2 ν_b = {arrBary planes_b 2 ν_b} :=
        (hSpec_b.2.2.2.2.2.2.2.2.2.2.1 ν_b hν_b_real hν_b_rk).1
      have hub_bary : u_b = arrBary planes_b 2 ν_b := by
        rw [hSing_b] at hu_b_rel
        exact Set.mem_singleton_iff.mp hu_b_rel
      rw [hRepPtEqBary planes_b hSpec_b ν_b hν_b_real hν_b_rk, hub_bary]
    have hEmbRepEq :
        zhStdTetEmbed N.n t_a (arrRepPt planes_a 2 ν_a) =
          zhStdTetEmbed N.n t_b (arrRepPt planes_b 2 ν_b) := by
      rw [hu_b_eq_rep]
      exact hu_b_embed.symm
    have hLeftInv : transfer0 t_b t_a ν_b = ν_a := by
      dsimp only [transfer0]
      change arrPtSign planes_a (invE t_a (zhStdTetEmbed N.n t_b (arrRepPt planes_b 2 ν_b))) = ν_a
      rw [← hEmbRepEq, hInvELeft t_a (hCard4 t_a ht_a)]
      exact hu_a_rel.2
    exact ⟨hν_b_v0, hLeftInv, hEmbRepEq⟩

  have hBaryGlue : ∀ (t₁ t₂ : Fin N.n × Fin N.n × Fin N.n × Fin N.n),
      t₁ ∈ N.tets → t₂ ∈ N.tets →
      ∀ (τ₁ : ArrSign (ssbcTetPlanes N Λ t₁).length)
        (τ₂ : ArrSign (ssbcTetPlanes N Λ t₂).length),
      τ₁ ∈ arrActiveVerts (ssbcTetPlanes N Λ t₁) 2 (ssbcTetChambers N Λ t₁) →
      τ₂ ∈ arrActiveVerts (ssbcTetPlanes N Λ t₂) 2 (ssbcTetChambers N Λ t₂) →
      zhRefGlobSign ℒ (zhStdTetEmbed N.n t₁ (arrBary (ssbcTetPlanes N Λ t₁) 2 τ₁)) =
        zhRefGlobSign ℒ (zhStdTetEmbed N.n t₂ (arrBary (ssbcTetPlanes N Λ t₂) 2 τ₂)) →
      zhStdTetEmbed N.n t₁ (arrBary (ssbcTetPlanes N Λ t₁) 2 τ₁) =
        zhStdTetEmbed N.n t₂ (arrBary (ssbcTetPlanes N Λ t₂) 2 τ₂) := by
    intro t₁ t₂ ht₁ ht₂ τ₁ τ₂ hτ₁ hτ₂ hGlobEq
    let planes₁ := ssbcTetPlanes N Λ t₁
    let planes₂ := ssbcTetPlanes N Λ t₂
    have hSpec₁ := hArrPoset planes₁ 2 1 (hG1 t₁ ht₁)
    have hSpec₂ := hArrPoset planes₂ 2 1 (hG1 t₂ ht₂)
    have hτ₁_real := (hActiveProps t₁ ht₁ τ₁ hτ₁).1
    have hτ₂_real := (hActiveProps t₂ ht₂ τ₂ hτ₂).1
    let V₁ := arrVerts0 planes₁ 2 τ₁
    let V₂ := arrVerts0 planes₂ 2 τ₂
    have hV₁_ne : V₁.Nonempty := (hSpec₁.2.2.2.2.2.2.2.2.2.1 τ₁ hτ₁_real).1
    have hV₂_ne : V₂.Nonempty := (hSpec₂.2.2.2.2.2.2.2.2.2.1 τ₂ hτ₂_real).1
    have hFwd := hTransferVert0 t₁ t₂ ht₁ ht₂ τ₁ τ₂ hτ₁ hτ₂ hGlobEq
    have hBwd := hTransferVert0 t₂ t₁ ht₂ ht₁ τ₂ τ₁ hτ₂ hτ₁ hGlobEq.symm
    have hCardEq : V₁.card = V₂.card :=
      Finset.card_nbij' (transfer0 t₁ t₂) (transfer0 t₂ t₁)
        (fun ν hν => (hFwd ν hν).1)
        (fun ν hν => (hBwd ν hν).1)
        (fun ν hν => (hFwd ν hν).2.1)
        (fun ν hν => (hBwd ν hν).2.1)
    have hSumEq :
        (∑ ν ∈ V₁, zhStdTetEmbed N.n t₁ (arrRepPt planes₁ 2 ν)) =
        (∑ ν ∈ V₂, zhStdTetEmbed N.n t₂ (arrRepPt planes₂ 2 ν)) :=
      Finset.sum_nbij' (transfer0 t₁ t₂) (transfer0 t₂ t₁)
        (fun ν hν => (hFwd ν hν).1)
        (fun ν hν => (hBwd ν hν).1)
        (fun ν hν => (hFwd ν hν).2.1)
        (fun ν hν => (hBwd ν hν).2.1)
        (fun ν hν => (hFwd ν hν).2.2)
    change zhStdTetEmbed N.n t₁ (((V₁.card : ℝ)⁻¹) • ∑ ν ∈ V₁, arrRepPt planes₁ 2 ν) =
      zhStdTetEmbed N.n t₂ (((V₂.card : ℝ)⁻¹) • ∑ ν ∈ V₂, arrRepPt planes₂ 2 ν)
    rw [hEmbedBaryAvg t₁ V₁ hV₁_ne, hEmbedBaryAvg t₂ V₂ hV₂_ne]
    rw [hCardEq, hSumEq]

  
  have hG4 : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (ht : t ∈ N.tets),
      Function.Injective (ssbcVertIdx N Λ t ht) ∧
      ∀ v : Fin (ssbcTetComb N Λ t).n,
        ssbcBaseVert N Λ (ssbcVertIdx N Λ t ht v) =
          zhStdTetEmbed N.n t ((ssbcTetComb N Λ t).pos v) := by
    intro t ht
    let planes_t := ssbcTetPlanes N Λ t
    let ch_t := ssbcTetChambers N Λ t
    let K_t := ssbcTetComb N Λ t
    have hSpec_t := hArrPoset planes_t 2 1 (hG1 t ht)
    have hG2_t := hG2 t ht
    have hC21_t := hSpec_t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ch_t hG2_t.1
      (fun τ hτ => ⟨(hG2_t.2.1 τ hτ).1, (hG2_t.2.1 τ hτ).2.1⟩)
    constructor
    · intro v₁ v₂ hvEq
      have hSubEq := (ssbcActiveGlobVerts N Λ).equivFin.injective hvEq
      have hGlobEq :
          zhRefGlobSign ℒ (zhStdTetEmbed N.n t (K_t.pos v₁)) =
          zhRefGlobSign ℒ (zhStdTetEmbed N.n t (K_t.pos v₂)) :=
        Subtype.ext_iff.mp hSubEq
      rcases hC21_t.2.2.2.1 v₁ with ⟨hv₁_act, hv₁_pos⟩
      rcases hC21_t.2.2.2.1 v₂ with ⟨hv₂_act, hv₂_pos⟩
      rcases hActiveProps t ht _ hv₁_act with ⟨hv₁_real, _, hv₁_tet⟩
      rcases hActiveProps t ht _ hv₂_act with ⟨hv₂_real, _, hv₂_tet⟩
      have hpos₁_tet : K_t.pos v₁ ∈ stdTetSet3 := by
        change (arrBuildCombMan3 planes_t 2 ch_t).pos v₁ ∈ stdTetSet3
        rwa [hv₁_pos]
      have hpos₂_tet : K_t.pos v₂ ∈ stdTetSet3 := by
        change (arrBuildCombMan3 planes_t 2 ch_t).pos v₂ ∈ stdTetSet3
        rwa [hv₂_pos]
      have hle12 : arrSignLe (arrPtSign planes_t (K_t.pos v₁))
                             (arrPtSign planes_t (K_t.pos v₂)) :=
        (hG3 t ht _ hpos₁_tet _ hpos₂_tet).mpr (by rw [hGlobEq]; exact hSignLeRefl _)
      have hle21 : arrSignLe (arrPtSign planes_t (K_t.pos v₂))
                             (arrPtSign planes_t (K_t.pos v₁)) :=
        (hG3 t ht _ hpos₂_tet _ hpos₁_tet).mpr (by rw [hGlobEq]; exact hSignLeRefl _)
      have hSgnEq : arrPtSign planes_t (K_t.pos v₁) = arrPtSign planes_t (K_t.pos v₂) :=
        hSpec_t.2.2.1 _ _ hle12 hle21
      have hSgn1 : arrPtSign planes_t (K_t.pos v₁) = arrVertOf planes_t 2 ch_t v₁ := by
        change arrPtSign planes_t ((arrBuildCombMan3 planes_t 2 ch_t).pos v₁) = _
        rw [hv₁_pos]
        exact (hSpec_t.2.2.2.2.2.2.2.2.2.1 _ hv₁_real).2.2.1.2
      have hSgn2 : arrPtSign planes_t (K_t.pos v₂) = arrVertOf planes_t 2 ch_t v₂ := by
        change arrPtSign planes_t ((arrBuildCombMan3 planes_t 2 ch_t).pos v₂) = _
        rw [hv₂_pos]
        exact (hSpec_t.2.2.2.2.2.2.2.2.2.1 _ hv₂_real).2.2.1.2
      exact hC21_t.2.1 (hSgn1.symm.trans (hSgnEq.trans hSgn2))
    · intro v
      let u := ssbcVertIdx N Λ t ht v
      have hu_glob : ((ssbcActiveGlobVerts N Λ).equivFin.symm u).1 =
          zhRefGlobSign ℒ (zhStdTetEmbed N.n t (K_t.pos v)) := by
        dsimp only [u, ssbcVertIdx]
        rw [Equiv.symm_apply_apply]
      have hBase_glob := hG5 u
      rw [hu_glob] at hBase_glob
      let ω_sub := (ssbcActiveGlobVerts N Λ).equivFin.symm u
      let hex := Finset.mem_biUnion.mp ω_sub.2
      let t_u := Classical.choose hex
      have ht_u : t_u ∈ N.tets := List.mem_toFinset.mp (Classical.choose_spec hex).1
      let hv_ex := Finset.mem_image.mp (Classical.choose_spec hex).2
      let v_u := Classical.choose hv_ex
      have hBase_def : ssbcBaseVert N Λ u =
          zhStdTetEmbed N.n t_u ((ssbcTetComb N Λ t_u).pos v_u) := rfl
      have hSpec_tu := hArrPoset (ssbcTetPlanes N Λ t_u) 2 1 (hG1 t_u ht_u)
      have hG2_tu := hG2 t_u ht_u
      have hC21_tu := hSpec_tu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        (ssbcTetChambers N Λ t_u) hG2_tu.1
        (fun τ hτ => ⟨(hG2_tu.2.1 τ hτ).1, (hG2_tu.2.1 τ hτ).2.1⟩)
      rcases hC21_tu.2.2.2.1 v_u with ⟨hvu_act, hvu_pos⟩
      rcases hC21_t.2.2.2.1 v with ⟨hv_act, hv_pos⟩
      have h1 : (ssbcTetComb N Λ t_u).pos v_u =
          arrBary (ssbcTetPlanes N Λ t_u) 2
            (arrVertOf (ssbcTetPlanes N Λ t_u) 2 (ssbcTetChambers N Λ t_u) v_u) := hvu_pos
      have h2 : K_t.pos v = arrBary planes_t 2 (arrVertOf planes_t 2 ch_t v) := hv_pos
      have hGlobEq_bary :
          zhRefGlobSign ℒ (zhStdTetEmbed N.n t_u
            (arrBary (ssbcTetPlanes N Λ t_u) 2
              (arrVertOf (ssbcTetPlanes N Λ t_u) 2 (ssbcTetChambers N Λ t_u) v_u))) =
          zhRefGlobSign ℒ (zhStdTetEmbed N.n t
            (arrBary planes_t 2 (arrVertOf planes_t 2 ch_t v))) := by
        rw [← h1, ← h2, ← hBase_def]
        exact hBase_glob.symm
      have hGlueEq := hBaryGlue t_u t ht_u ht _ _ hvu_act hv_act hGlobEq_bary
      calc ssbcBaseVert N Λ u
          = zhStdTetEmbed N.n t_u ((ssbcTetComb N Λ t_u).pos v_u) := hBase_def
        _ = zhStdTetEmbed N.n t_u
              (arrBary (ssbcTetPlanes N Λ t_u) 2
                (arrVertOf (ssbcTetPlanes N Λ t_u) 2 (ssbcTetChambers N Λ t_u) v_u)) :=
              congrArg (zhStdTetEmbed N.n t_u) h1
        _ = zhStdTetEmbed N.n t (arrBary planes_t 2 (arrVertOf planes_t 2 ch_t v)) := hGlueEq
        _ = zhStdTetEmbed N.n t (K_t.pos v) := congrArg (zhStdTetEmbed N.n t) h2.symm

  exact ⟨hG1, hG2, hG3, hG4, hG5⟩


theorem ssbc_arr_carrier_bij_and_lambda_cells : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (N : ZHCombMan3) (Λ : List (Fin N.n → ℝ)),
      IsZHOrientablePLMan3 N →
      SSBCRefLocalGlueSpec N Λ →
      let N' := ssbcRefMan3 N Λ
      let π' := ssbcRefProj N Λ
      N'.tets ≠ [] ∧
      (N'.tets.map zhTetFinset).Nodup ∧
      (∀ t' ∈ N'.tets, (zhTetFinset t').card = 4) ∧
      (∀ v : Fin N'.n, ∃ t' ∈ N'.tets, v ∈ zhTetFinset t') ∧
      Set.InjOn π' N'.carrier ∧
      π' '' N'.carrier = N.carrier ∧
      (∀ t' ∈ N'.tets, ∃ t ∈ N.tets,
        ∃ C ⊆ zhSimplexCarrier N.n (zhTetFinset t),
          IsCompact C ∧
          Convex ℝ C ∧
          π' '' zhSimplexCarrier N'.n (zhTetFinset t') ⊆ C ∧
          (∀ ℓ ∈ Λ, (∀ w ∈ C, pecsLinEval ℓ w ≤ 0) ∨ (∀ w ∈ C, 0 ≤ pecsLinEval ℓ w)) ∧
          ∃ P₃ ⊆ C,
            Convex ℝ P₃ ∧
            (interior ((zhStdTetEmbed N.n t) ⁻¹' P₃)).Nonempty ∧
            (∀ ℓ ∈ Λ, (∀ w ∈ P₃, pecsLinEval ℓ w < 0) ∨ (∀ w ∈ P₃, pecsLinEval ℓ w = 0) ∨
              (∀ w ∈ P₃, 0 < pecsLinEval ℓ w)) ∧
            π' '' {w ∈ zhSimplexCarrier N'.n (zhTetFinset t') | ∀ v ∈ zhTetFinset t', 0 < w v} ⊆ P₃) ∧
      (∀ t' ∈ N'.tets, ∀ s ⊆ zhTetFinset t', s.Nonempty →
        ∃ t ∈ N.tets, ∃ P_s ⊆ zhSimplexCarrier N.n (zhTetFinset t),
          Convex ℝ P_s ∧
          (∀ ℓ ∈ Λ, (∀ w ∈ P_s, pecsLinEval ℓ w < 0) ∨ (∀ w ∈ P_s, pecsLinEval ℓ w = 0) ∨
            (∀ w ∈ P_s, 0 < pecsLinEval ℓ w)) ∧
          π' '' {w ∈ zhSimplexCarrier N'.n s | ∀ v ∈ s, 0 < w v} ⊆ P_s ∧
          π' '' zhSimplexCarrier N'.n s ⊆ closure P_s) :=
by
  classical
  intro hArrPoset N Λ hManN hGlue
  obtain ⟨hN_ne, hN_nodup_map, hN_card4, _⟩ := hManN
  obtain ⟨hG1, hG2, hG3, hG4, hG5⟩ := hGlue

  have hSurjIdx₀ : ∀ u : Fin (ssbcRefMan3 N Λ).n,
      ∃ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (ht : t ∈ N.tets)
        (v : Fin (ssbcTetComb N Λ t).n),
        ssbcVertIdx N Λ t ht v = u := by
    intro u
    let V_glob := ssbcActiveGlobVerts N Λ
    let ω_sub : ↥V_glob := V_glob.equivFin.symm u
    rcases Finset.mem_biUnion.mp ω_sub.2 with ⟨t, ht_fin, hmem_img⟩
    have ht : t ∈ N.tets := List.mem_toFinset.mp ht_fin
    rcases Finset.mem_image.mp hmem_img with ⟨v, _, hv_eq⟩
    refine ⟨t, ht, v, ?_⟩
    change V_glob.equivFin ⟨_, _⟩ = u
    have hsub : (⟨zhRefGlobSign (ssbcFuncList N Λ)
          (zhStdTetEmbed N.n t ((ssbcTetComb N Λ t).pos v)),
        Finset.mem_biUnion.mpr ⟨t, List.mem_toFinset.mpr ht,
          Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩⟩ : ↥V_glob) = ω_sub :=
      Subtype.ext hv_eq
    rw [hsub]
    exact V_glob.equivFin.apply_symm_apply u

  have hGlobVertInj₀ : ∀ u₁ u₂ : Fin (ssbcRefMan3 N Λ).n,
      zhRefGlobSign (ssbcFuncList N Λ) (ssbcBaseVert N Λ u₁) =
        zhRefGlobSign (ssbcFuncList N Λ) (ssbcBaseVert N Λ u₂) →
      u₁ = u₂ := by
    intro u₁ u₂ hEq
    have h1 := hG5 u₁
    have h2 := hG5 u₂
    have hsub : (ssbcActiveGlobVerts N Λ).equivFin.symm u₁ =
        (ssbcActiveGlobVerts N Λ).equivFin.symm u₂ :=
      Subtype.ext (h1.trans (hEq.trans h2.symm))
    exact (ssbcActiveGlobVerts N Λ).equivFin.symm.injective hsub

  have hMemPlane₀ : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (ℓ : Fin N.n → ℝ),
      ℓ ∈ Λ → (zhRefPullPlane t ℓ).1 ≠ 0 → zhRefPullPlane t ℓ ∈ ssbcTetPlanes N Λ t := by
    intro t ℓ hℓ hp0
    unfold ssbcTetPlanes
    refine List.mem_append_right _ (List.mem_filter.mpr ⟨?_, ?_⟩)
    · exact List.mem_map.mpr ⟨ℓ, List.mem_append_right _ hℓ, rfl⟩
    · exact @decide_eq_true _ (Classical.propDecidable _) hp0

  have hLoc₀ : ∀ t ∈ N.tets,
      let planes_t := ssbcTetPlanes N Λ t
      let ch_t := ssbcTetChambers N Λ t
      let K := ssbcTetComb N Λ t
      let Φ := arrVertOf planes_t 2 ch_t
      (∀ τ₁ ∈ arrRealizable planes_t 2, ∀ τ₂ ∈ arrRealizable planes_t 2,
        arrClosedFace planes_t 2 τ₁ ⊆ arrClosedFace planes_t 2 τ₂ ↔ arrSignLe τ₁ τ₂) ∧
      (∀ τ ∈ arrRealizable planes_t 2,
        arrRank planes_t τ ≤ 3 ∧
        IsCompact (arrClosedFace planes_t 2 τ) ∧
        Convex ℝ (arrClosedFace planes_t 2 τ) ∧
        Convex ℝ (arrRelInt planes_t 2 τ)) ∧
      (∀ σ ∈ arrRealizable planes_t 2, ∀ τ ∈ arrRealizable planes_t 2,
        arrSignLt σ τ → arrRank planes_t σ < arrRank planes_t τ) ∧
      (∀ τ ∈ arrRealizable planes_t 2,
        arrBary planes_t 2 τ ∈ arrRelInt planes_t 2 τ ∧
        arrClosedFace planes_t 2 τ = closure (arrRelInt planes_t 2 τ)) ∧
      (∀ τ ∈ arrRealizable planes_t 2, arrRank planes_t τ = 3 →
        (∀ i : Fin planes_t.length, τ i ≠ 1) ∧
        IsOpen (arrRelInt planes_t 2 τ)) ∧
      (∀ v : Fin K.n, K.pos v = arrBary planes_t 2 (Φ v)) ∧
      K.tets ≠ [] ∧
      (K.tets.map tetFinset).Nodup ∧
      (∀ v : Fin K.n, ∃ q ∈ K.tets, v ∈ tetFinset q) ∧
      K.geomMap '' K.carrier = (⋃ τ ∈ ch_t, arrClosedFace planes_t 2 τ) ∧
      (∀ q ∈ K.tets, (tetFinset q).card = 4 ∧
        ∃ F : ArrSign planes_t.length × ArrSign planes_t.length ×
              ArrSign planes_t.length × ArrSign planes_t.length,
          IsArrFlag4 planes_t 2 ch_t F ∧
          (tetFinset q).image Φ = {F.1, F.2.1, F.2.2.1, F.2.2.2}) := by
    intro t ht
    obtain ⟨_, _, _, _, _, hA6, hA7, hA8, _, hA10, _, hA12, _, _, _, _, _, _, _, _, hA21⟩ :=
      hArrPoset (ssbcTetPlanes N Λ t) 2 1 (hG1 t ht)
    have hChSpec := hA21 (ssbcTetChambers N Λ t) (hG2 t ht).1
      (fun τ hτ => ⟨((hG2 t ht).2.1 τ hτ).1, ((hG2 t ht).2.1 τ hτ).2.1⟩)
    obtain ⟨_, _, _, hC4, hC5, hC6, hC7, _, _, hC10, _, _, hC13, _⟩ := hChSpec
    refine ⟨hA6, hA7, hA8,
      fun τ hτ => ⟨(hA10 τ hτ).2.2.1, (hA10 τ hτ).2.2.2⟩,
      fun τ hτ hrk => ⟨(hA12 τ hτ hrk).1, (hA12 τ hτ hrk).2.1⟩,
      fun v => (hC4 v).2,
      hC5, hC6, hC7, hC10, ?_⟩
    intro q hq
    rcases (hC13 (tetFinset q)).mp (List.mem_map.mpr ⟨q, hq, rfl⟩) with ⟨hcard, F, hF_mem, himg⟩
    unfold arrFlags at hF_mem
    exact ⟨hcard, F, (Finset.mem_filter.mp hF_mem).2, himg⟩

  suffices hGen : ∀
      (ℒ : List (Fin N.n → ℝ))
      (planes_of : (Fin N.n × Fin N.n × Fin N.n × Fin N.n) → List (R3 × ℝ))
      (ch_of : ∀ t, Finset (ArrSign (planes_of t).length))
      (K_t : (Fin N.n × Fin N.n × Fin N.n × Fin N.n) → CombMan3)
      (Φ_of : ∀ t, Fin (K_t t).n → ArrSign (planes_of t).length)
      (N' : ZHCombMan3)
      (baseV : Fin N'.n → (Fin N.n → ℝ))
      (π' : (Fin N'.n → ℝ) →ₗ[ℝ] (Fin N.n → ℝ))
      (idxOf : ∀ t, t ∈ N.tets → Fin (K_t t).n → Fin N'.n),
      N'.tets = N.tets.attach.flatMap (fun ⟨t, ht⟩ =>
        (K_t t).tets.map (zhRefMapTet4 (idxOf t ht))) →
      (∀ w : Fin N'.n → ℝ, π' w = ∑ u : Fin N'.n, w u • baseV u) →
      (∀ u : Fin N'.n, ∃ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (ht : t ∈ N.tets)
        (v : Fin (K_t t).n), idxOf t ht v = u) →
      (∀ u₁ u₂ : Fin N'.n,
        zhRefGlobSign ℒ (baseV u₁) = zhRefGlobSign ℒ (baseV u₂) → u₁ = u₂) →
      (∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (ℓ : Fin N.n → ℝ),
        ℓ ∈ Λ → (zhRefPullPlane t ℓ).1 ≠ 0 → zhRefPullPlane t ℓ ∈ planes_of t) →
      (∀ t ∈ N.tets,
        (ch_of t).Nonempty ∧
        (∀ τ ∈ ch_of t,
          τ ∈ arrRealizable (planes_of t) 2 ∧
          arrRank (planes_of t) τ = 3 ∧
          arrBary (planes_of t) 2 τ ∈ wtOpenTet3 ∧
          arrClosedFace (planes_of t) 2 τ ⊆ stdTetSet3) ∧
        (⋃ τ ∈ ch_of t, arrClosedFace (planes_of t) 2 τ) = stdTetSet3) →
      (∀ t ∈ N.tets, ∀ u ∈ stdTetSet3, ∀ u' ∈ stdTetSet3,
        arrSignLe (arrPtSign (planes_of t) u) (arrPtSign (planes_of t) u') ↔
        arrSignLe (zhRefGlobSign ℒ (zhStdTetEmbed N.n t u))
                  (zhRefGlobSign ℒ (zhStdTetEmbed N.n t u'))) →
      (∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (ht : t ∈ N.tets),
        Function.Injective (idxOf t ht) ∧
        ∀ v : Fin (K_t t).n, baseV (idxOf t ht v) = zhStdTetEmbed N.n t ((K_t t).pos v)) →
      (∀ t ∈ N.tets,
        (∀ τ₁ ∈ arrRealizable (planes_of t) 2, ∀ τ₂ ∈ arrRealizable (planes_of t) 2,
          arrClosedFace (planes_of t) 2 τ₁ ⊆ arrClosedFace (planes_of t) 2 τ₂ ↔ arrSignLe τ₁ τ₂) ∧
        (∀ τ ∈ arrRealizable (planes_of t) 2,
          arrRank (planes_of t) τ ≤ 3 ∧
          IsCompact (arrClosedFace (planes_of t) 2 τ) ∧
          Convex ℝ (arrClosedFace (planes_of t) 2 τ) ∧
          Convex ℝ (arrRelInt (planes_of t) 2 τ)) ∧
        (∀ σ ∈ arrRealizable (planes_of t) 2, ∀ τ ∈ arrRealizable (planes_of t) 2,
          arrSignLt σ τ → arrRank (planes_of t) σ < arrRank (planes_of t) τ) ∧
        (∀ τ ∈ arrRealizable (planes_of t) 2,
          arrBary (planes_of t) 2 τ ∈ arrRelInt (planes_of t) 2 τ ∧
          arrClosedFace (planes_of t) 2 τ = closure (arrRelInt (planes_of t) 2 τ)) ∧
        (∀ τ ∈ arrRealizable (planes_of t) 2, arrRank (planes_of t) τ = 3 →
          (∀ i : Fin (planes_of t).length, τ i ≠ 1) ∧
          IsOpen (arrRelInt (planes_of t) 2 τ)) ∧
        (∀ v : Fin (K_t t).n, (K_t t).pos v = arrBary (planes_of t) 2 (Φ_of t v)) ∧
        (K_t t).tets ≠ [] ∧
        ((K_t t).tets.map tetFinset).Nodup ∧
        (∀ v : Fin (K_t t).n, ∃ q ∈ (K_t t).tets, v ∈ tetFinset q) ∧
        (K_t t).geomMap '' (K_t t).carrier = (⋃ τ ∈ ch_of t, arrClosedFace (planes_of t) 2 τ) ∧
        (∀ q ∈ (K_t t).tets, (tetFinset q).card = 4 ∧
          ∃ F : ArrSign (planes_of t).length × ArrSign (planes_of t).length ×
                ArrSign (planes_of t).length × ArrSign (planes_of t).length,
            IsArrFlag4 (planes_of t) 2 (ch_of t) F ∧
            (tetFinset q).image (Φ_of t) = {F.1, F.2.1, F.2.2.1, F.2.2.2})) →
      N'.tets ≠ [] ∧
      (N'.tets.map zhTetFinset).Nodup ∧
      (∀ t' ∈ N'.tets, (zhTetFinset t').card = 4) ∧
      (∀ v : Fin N'.n, ∃ t' ∈ N'.tets, v ∈ zhTetFinset t') ∧
      Set.InjOn π' N'.carrier ∧
      π' '' N'.carrier = N.carrier ∧
      (∀ t' ∈ N'.tets, ∃ t ∈ N.tets,
        ∃ C ⊆ zhSimplexCarrier N.n (zhTetFinset t),
          IsCompact C ∧
          Convex ℝ C ∧
          π' '' zhSimplexCarrier N'.n (zhTetFinset t') ⊆ C ∧
          (∀ ℓ ∈ Λ, (∀ w ∈ C, pecsLinEval ℓ w ≤ 0) ∨ (∀ w ∈ C, 0 ≤ pecsLinEval ℓ w)) ∧
          ∃ P₃ ⊆ C,
            Convex ℝ P₃ ∧
            (interior ((zhStdTetEmbed N.n t) ⁻¹' P₃)).Nonempty ∧
            (∀ ℓ ∈ Λ, (∀ w ∈ P₃, pecsLinEval ℓ w < 0) ∨ (∀ w ∈ P₃, pecsLinEval ℓ w = 0) ∨
              (∀ w ∈ P₃, 0 < pecsLinEval ℓ w)) ∧
            π' '' {w ∈ zhSimplexCarrier N'.n (zhTetFinset t') | ∀ v ∈ zhTetFinset t', 0 < w v} ⊆ P₃) ∧
      (∀ t' ∈ N'.tets, ∀ s ⊆ zhTetFinset t', s.Nonempty →
        ∃ t ∈ N.tets, ∃ P_s ⊆ zhSimplexCarrier N.n (zhTetFinset t),
          Convex ℝ P_s ∧
          (∀ ℓ ∈ Λ, (∀ w ∈ P_s, pecsLinEval ℓ w < 0) ∨ (∀ w ∈ P_s, pecsLinEval ℓ w = 0) ∨
            (∀ w ∈ P_s, 0 < pecsLinEval ℓ w)) ∧
          π' '' {w ∈ zhSimplexCarrier N'.n s | ∀ v ∈ s, 0 < w v} ⊆ P_s ∧
          π' '' zhSimplexCarrier N'.n s ⊆ closure P_s) by
    exact hGen (ssbcFuncList N Λ) (ssbcTetPlanes N Λ) (ssbcTetChambers N Λ) (ssbcTetComb N Λ)
      (fun t => arrVertOf (ssbcTetPlanes N Λ t) 2 (ssbcTetChambers N Λ t))
      (ssbcRefMan3 N Λ) (ssbcBaseVert N Λ) (ssbcRefProj N Λ) (ssbcVertIdx N Λ)
      rfl (fun _ => rfl) hSurjIdx₀ hGlobVertInj₀ hMemPlane₀ hG2 hG3 hG4 hLoc₀

  intro ℒ planes_of ch_of K_t Φ_of N' baseV π' idxOf
    hN'_tets hπ'_apply hSurjIdx hGlobVertInj hMemPlane hG2' hG3' hG4' hLoc

  
  have hSignRefl : ∀ {L : ℕ} (τ : ArrSign L), arrSignLe τ τ :=
    fun _ _ => Or.inl rfl

  have hSignTrans : ∀ {L : ℕ} {τ₁ τ₂ τ₃ : ArrSign L},
      arrSignLe τ₁ τ₂ → arrSignLe τ₂ τ₃ → arrSignLe τ₁ τ₃ := by
    intro L τ₁ τ₂ τ₃ h12 h23 i
    rcases h12 i with h | h1
    · rcases h23 i with h' | h2
      · exact Or.inl (h.trans h')
      · exact Or.inr (h.trans h2)
    · exact Or.inr h1

  have hSignAntisymm : ∀ {L : ℕ} {τ₁ τ₂ : ArrSign L},
      arrSignLe τ₁ τ₂ → arrSignLe τ₂ τ₁ → τ₁ = τ₂ := by
    intro L τ₁ τ₂ h12 h21
    funext i
    rcases h12 i with h | h1
    · exact h
    · rcases h21 i with h' | h2
      · exact h'.symm
      · exact h1.trans h2.symm

  have hFin3_cases : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by
    rintro ⟨v, hv⟩
    have hv3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases hv3 with rfl | rfl | rfl <;> simp

  have hPtSign_iff : ∀ (planes : List (R3 × ℝ)) (x : R3) (i : Fin planes.length),
      let p := planes[i.val]'i.isLt
      (arrPtSign planes x i = 0 ↔ inner ℝ p.1 x < p.2) ∧
      (arrPtSign planes x i = 1 ↔ inner ℝ p.1 x = p.2) ∧
      (arrPtSign planes x i = 2 ↔ p.2 < inner ℝ p.1 x) := by
    intro planes x i
    dsimp only
    let p := planes[i.val]'i.isLt
    rcases lt_trichotomy (inner ℝ p.1 x) p.2 with hlt | heq | hgt
    · have hsgn : arrPtSign planes x i = 0 := by
        unfold arrPtSign; dsimp only
        split_ifs with h1
        · rfl
        · exact False.elim (h1 hlt)
      rw [hsgn]
      exact ⟨⟨fun _ => hlt, fun _ => rfl⟩,
        ⟨fun h => absurd h (by decide), fun h => False.elim (ne_of_lt hlt h)⟩,
        ⟨fun h => absurd h (by decide), fun h => False.elim (lt_asymm hlt h)⟩⟩
    · have hnot_lt : ¬ inner ℝ p.1 x < p.2 := by linarith
      have hnot_gt : ¬ p.2 < inner ℝ p.1 x := by linarith
      have hsgn : arrPtSign planes x i = 1 := by
        unfold arrPtSign; dsimp only
        split_ifs <;> first | rfl | linarith
      rw [hsgn]
      exact ⟨⟨fun h => absurd h (by decide), fun h => False.elim (hnot_lt h)⟩,
        ⟨fun _ => heq, fun _ => rfl⟩,
        ⟨fun h => absurd h (by decide), fun h => False.elim (hnot_gt h)⟩⟩
    · have hnot_lt : ¬ inner ℝ p.1 x < p.2 := by linarith
      have hnot_eq : ¬ inner ℝ p.1 x = p.2 := by linarith
      have hsgn : arrPtSign planes x i = 2 := by
        unfold arrPtSign; dsimp only
        split_ifs <;> first | rfl | linarith
      rw [hsgn]
      exact ⟨⟨fun h => absurd h (by decide), fun h => False.elim (hnot_lt h)⟩,
        ⟨fun h => absurd h (by decide), fun h => False.elim (hnot_eq h)⟩,
        ⟨fun _ => hgt, fun _ => rfl⟩⟩

  have hRelSubClosed : ∀ (planes : List (R3 × ℝ)) (σ : ArrSign planes.length),
      arrRelInt planes 2 σ ⊆ arrClosedFace planes 2 σ := by
    rintro planes σ x ⟨hx_cube, hx_sgn⟩
    refine ⟨hx_cube, fun i => ?_⟩
    have hi : arrPtSign planes x i = σ i := congr_fun hx_sgn i
    have hiff := hPtSign_iff planes x i
    rcases hFin3_cases (σ i) with h0 | h1 | h2
    · have hlt : inner ℝ (planes[i.val]'i.isLt).1 x < (planes[i.val]'i.isLt).2 :=
        hiff.1.mp (hi.trans h0)
      exact ⟨fun _ => le_of_lt hlt, fun hne => absurd h0 hne⟩
    · have heq : inner ℝ (planes[i.val]'i.isLt).1 x = (planes[i.val]'i.isLt).2 :=
        hiff.2.1.mp (hi.trans h1)
      exact ⟨fun _ => le_of_eq heq, fun _ => le_of_eq heq.symm⟩
    · have hgt : (planes[i.val]'i.isLt).2 < inner ℝ (planes[i.val]'i.isLt).1 x :=
        hiff.2.2.mp (hi.trans h2)
      exact ⟨fun hne => absurd h2 hne, fun _ => le_of_lt hgt⟩

  
  have hMapTet_finset : ∀ {m k : ℕ} (f : Fin m → Fin k) (q : Fin m × Fin m × Fin m × Fin m),
      zhTetFinset (zhRefMapTet4 f q) = (tetFinset q).image f := by
    intro m k f q
    simp only [zhTetFinset, tetFinset, zhRefMapTet4, Finset.image_insert, Finset.image_singleton]

  have hMemTets_iff : ∀ t' : Fin N'.n × Fin N'.n × Fin N'.n × Fin N'.n,
      t' ∈ N'.tets ↔
        ∃ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (ht : t ∈ N.tets)
          (q : Fin (K_t t).n × Fin (K_t t).n × Fin (K_t t).n × Fin (K_t t).n),
          q ∈ (K_t t).tets ∧ t' = zhRefMapTet4 (idxOf t ht) q := by
    intro t'
    rw [hN'_tets, List.mem_flatMap]
    constructor
    · rintro ⟨⟨t, ht⟩, _, hmem⟩
      rcases List.mem_map.mp hmem with ⟨q, hq, hEq⟩
      exact ⟨t, ht, q, hq, hEq.symm⟩
    · rintro ⟨t, ht, q, hq, rfl⟩
      exact ⟨⟨t, ht⟩, List.mem_attach _ _, List.mem_map.mpr ⟨q, hq, rfl⟩⟩

  have hEmbed_apply : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (u : R3) (j : Fin N.n),
      zhStdTetEmbed N.n t u j =
        (if j = t.1 then 1 - u 0 - u 1 - u 2 else 0) +
        (if j = t.2.1 then u 0 else 0) +
        (if j = t.2.2.1 then u 1 else 0) +
        (if j = t.2.2.2 then u 2 else 0) := by
    intro t u j
    simp [zhStdTetEmbed, zhTetBaryComb, Pi.single_apply]

  have hR3_smul_sum : ∀ {m : ℕ} (w_loc : Fin m → ℝ) (g : Fin m → R3) (r : Fin 3),
      (∑ v : Fin m, w_loc v • g v) r = ∑ v : Fin m, w_loc v * g v r := by
    intro m w_loc g r
    have hgen : ∀ s : Finset (Fin m),
        (∑ v ∈ s, w_loc v • g v) r = ∑ v ∈ s, w_loc v * g v r := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply,
            PiLp.smul_apply, smul_eq_mul, ih]
    exact hgen Finset.univ

  have hEmbed_aff : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) {m : ℕ}
      {w_loc : Fin m → ℝ} (_hw1 : ∑ v : Fin m, w_loc v = 1) (g : Fin m → R3),
      zhStdTetEmbed N.n t (∑ v : Fin m, w_loc v • g v) =
        ∑ v : Fin m, w_loc v • zhStdTetEmbed N.n t (g v) := by
    intro t m w_loc hw1 g
    ext j
    rw [hEmbed_apply, Finset.sum_apply,
      hR3_smul_sum w_loc g 0, hR3_smul_sum w_loc g 1, hR3_smul_sum w_loc g 2]
    simp only [Pi.smul_apply, smul_eq_mul, hEmbed_apply, mul_add, Finset.sum_add_distrib]
    have h0 : 1 - (∑ v : Fin m, w_loc v * g v 0) - (∑ v : Fin m, w_loc v * g v 1) -
        (∑ v : Fin m, w_loc v * g v 2) =
        ∑ v : Fin m, w_loc v * (1 - g v 0 - g v 1 - g v 2) := by
      calc 1 - (∑ v : Fin m, w_loc v * g v 0) - (∑ v : Fin m, w_loc v * g v 1) -
            (∑ v : Fin m, w_loc v * g v 2)
          = (∑ v : Fin m, w_loc v) - (∑ v : Fin m, w_loc v * g v 0) -
              (∑ v : Fin m, w_loc v * g v 1) - (∑ v : Fin m, w_loc v * g v 2) := by rw [hw1]
        _ = ∑ v : Fin m, w_loc v * (1 - g v 0 - g v 1 - g v 2) := by
              simp only [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun v _ => by ring
    have h_ite : ∀ (a : Fin N.n) (f : Fin m → ℝ),
        (if j = a then ∑ v : Fin m, w_loc v * f v else 0) =
          ∑ v : Fin m, w_loc v * (if j = a then f v else 0) := by
      intro a f
      by_cases hja : j = a <;> simp [hja]
    rw [h0, h_ite t.1, h_ite t.2.1, h_ite t.2.2.1, h_ite t.2.2.2]

  have hCont_Et : ∀ t : Fin N.n × Fin N.n × Fin N.n × Fin N.n,
      Continuous (zhStdTetEmbed N.n t) := by
    intro t
    have hc : ∀ r : Fin 3, Continuous (fun u : R3 => u r) :=
      fun r => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) r
    refine continuous_pi fun j => ?_
    have hfun : (fun u : R3 => zhStdTetEmbed N.n t u j) = fun u : R3 =>
        (if j = t.1 then 1 - u 0 - u 1 - u 2 else 0) +
        (if j = t.2.1 then u 0 else 0) +
        (if j = t.2.2.1 then u 1 else 0) +
        (if j = t.2.2.2 then u 2 else 0) := by
      funext u; exact hEmbed_apply t u j
    rw [hfun]
    refine (((?_ : Continuous _).add ?_).add ?_).add ?_
    · by_cases h : j = t.1
      · simp only [h, ↓reduceIte]
        exact (((continuous_const.sub (hc 0)).sub (hc 1)).sub (hc 2))
      · simp only [h, ↓reduceIte]; exact continuous_const
    · by_cases h : j = t.2.1
      · simp only [h, ↓reduceIte]; exact hc 0
      · simp only [h, ↓reduceIte]; exact continuous_const
    · by_cases h : j = t.2.2.1
      · simp only [h, ↓reduceIte]; exact hc 1
      · simp only [h, ↓reduceIte]; exact continuous_const
    · by_cases h : j = t.2.2.2
      · simp only [h, ↓reduceIte]; exact hc 2
      · simp only [h, ↓reduceIte]; exact continuous_const

  have hConv_Et : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) {S : Set R3},
      Convex ℝ S → Convex ℝ (zhStdTetEmbed N.n t '' S) := by
    rintro t S hConv _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ a b ha hb hab
    refine ⟨a • x₁ + b • x₂, hConv hx₁ hx₂ ha hb hab, ?_⟩
    have hb_eq : b = 1 - a := by linarith [hab]
    ext j
    simp only [hEmbed_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      PiLp.add_apply, PiLp.smul_apply, hb_eq]
    split_ifs <;> ring

  have hEmbedFwd : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) {u : R3},
      u ∈ stdTetSet3 → zhStdTetEmbed N.n t u ∈ zhSimplexCarrier N.n (zhTetFinset t) := by
    rintro t u ⟨hu0, hu1, hu2, husum⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j
      rw [hEmbed_apply]
      split_ifs <;> linarith
    · simp only [hEmbed_apply, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    · intro j hj
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rcases hj with ⟨hj0, hj1, hj2, hj3⟩
      rw [hEmbed_apply]
      simp [hj0, hj1, hj2, hj3]

  have hEmbedBwd : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n),
      (zhTetFinset t).card = 4 →
      ∀ z ∈ zhSimplexCarrier N.n (zhTetFinset t),
        ∃ u ∈ stdTetSet3, zhStdTetEmbed N.n t u = z := by
    intro t hcard z ⟨hz_nn, hz_sum, hz_supp⟩
    rcases t with ⟨v₀, v₁, v₂, v₃⟩
    change ({v₀, v₁, v₂, v₃} : Finset (Fin N.n)).card = 4 at hcard
    have hc23 : ({v₂, v₃} : Finset (Fin N.n)).card ≤ 2 :=
      le_trans (Finset.card_insert_le v₂ {v₃}) (by simp)
    have hc123 : ({v₁, v₂, v₃} : Finset (Fin N.n)).card ≤ 3 :=
      le_trans (Finset.card_insert_le v₁ {v₂, v₃}) (by omega)
    have hv₀_not : v₀ ∉ ({v₁, v₂, v₃} : Finset (Fin N.n)) := by
      intro hm
      have heq := Finset.insert_eq_of_mem hm
      rw [heq] at hcard
      omega
    have hc123_eq : ({v₁, v₂, v₃} : Finset (Fin N.n)).card = 3 := by
      rw [Finset.card_insert_of_notMem hv₀_not] at hcard
      omega
    have hv₁_not : v₁ ∉ ({v₂, v₃} : Finset (Fin N.n)) := by
      intro hm
      have heq := Finset.insert_eq_of_mem hm
      rw [heq] at hc123_eq
      omega
    have hc23_eq : ({v₂, v₃} : Finset (Fin N.n)).card = 2 := by
      rw [Finset.card_insert_of_notMem hv₁_not] at hc123_eq
      omega
    have hv₂_not : v₂ ∉ ({v₃} : Finset (Fin N.n)) := by
      intro hm
      have heq := Finset.insert_eq_of_mem hm
      rw [heq] at hc23_eq
      simp at hc23_eq
    have hsum4 : z v₀ + z v₁ + z v₂ + z v₃ = 1 := by
      have hsub : ∑ j ∈ ({v₀, v₁, v₂, v₃} : Finset (Fin N.n)), z j = ∑ j : Fin N.n, z j :=
        Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hz_supp j hj)
      rw [hz_sum, Finset.sum_insert hv₀_not, Finset.sum_insert hv₁_not,
        Finset.sum_insert hv₂_not, Finset.sum_singleton] at hsub
      linarith
    let u : R3 := BraidClosure.mkR3 (z v₁) (z v₂) (z v₃)
    have hu0 : u 0 = z v₁ := by simp [u, BraidClosure.mkR3]
    have hu1 : u 1 = z v₂ := by simp [u, BraidClosure.mkR3]
    have hu2 : u 2 = z v₃ := by simp [u, BraidClosure.mkR3]
    refine ⟨u, ⟨hu0 ▸ hz_nn v₁, hu1 ▸ hz_nn v₂, hu2 ▸ hz_nn v₃, ?_⟩, ?_⟩
    · rw [hu0, hu1, hu2]; linarith [hz_nn v₀]
    · ext j
      rw [hEmbed_apply, hu0, hu1, hu2]
      dsimp only
      have hne01 : v₀ ≠ v₁ := fun h => hv₀_not (by simp [h])
      have hne02 : v₀ ≠ v₂ := fun h => hv₀_not (by simp [h])
      have hne03 : v₀ ≠ v₃ := fun h => hv₀_not (by simp [h])
      have hne12 : v₁ ≠ v₂ := fun h => hv₁_not (by simp [h])
      have hne13 : v₁ ≠ v₃ := fun h => hv₁_not (by simp [h])
      have hne23 : v₂ ≠ v₃ := fun h => hv₂_not (by simp [h])
      by_cases hj0 : j = v₀
      · subst hj0; simp [hne01, hne02, hne03]; linarith
      · by_cases hj1 : j = v₁
        · subst hj1; simp [Ne.symm hne01, hne12, hne13]
        · by_cases hj2 : j = v₂
          · subst hj2; simp [Ne.symm hne02, Ne.symm hne12, hne23]
          · by_cases hj3 : j = v₃
            · subst hj3; simp [Ne.symm hne03, Ne.symm hne13, Ne.symm hne23]
            · have hj_not : j ∉ zhTetFinset (v₀, v₁, v₂, v₃) := by
                simp [zhTetFinset, hj0, hj1, hj2, hj3]
              simp [hj0, hj1, hj2, hj3, hz_supp j hj_not]

  have hEvalPull : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (ℓ : Fin N.n → ℝ) (u : R3),
      pecsLinEval ℓ (zhStdTetEmbed N.n t u) =
        inner ℝ (zhRefPullPlane t ℓ).1 u - (zhRefPullPlane t ℓ).2 := by
    intro t ℓ u
    unfold pecsLinEval
    have hmul : ∀ j : Fin N.n,
        ℓ j * zhStdTetEmbed N.n t u j =
          (if j = t.1 then ℓ j * (1 - u 0 - u 1 - u 2) else 0) +
          (if j = t.2.1 then ℓ j * u 0 else 0) +
          (if j = t.2.2.1 then ℓ j * u 1 else 0) +
          (if j = t.2.2.2 then ℓ j * u 2 else 0) := by
      intro j
      rw [hEmbed_apply]
      split_ifs <;> ring
    simp only [hmul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    unfold zhRefPullPlane
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring

  have hPullbackSub : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (ht : t ∈ N.tets)
      (s_loc : Finset (Fin (K_t t).n)) (w : Fin N'.n → ℝ),
      w ∈ zhSimplexCarrier N'.n (s_loc.image (idxOf t ht)) →
      let w_loc : Fin (K_t t).n → ℝ := fun v => w (idxOf t ht v)
      w_loc ∈ simplexCarrier (K_t t).n s_loc ∧
      π' w = zhStdTetEmbed N.n t ((K_t t).geomMap w_loc) ∧
      ((∀ u ∈ s_loc.image (idxOf t ht), 0 < w u) → ∀ v ∈ s_loc, 0 < w_loc v) := by
    intro t ht s_loc w ⟨hw_nn, hw_sum, hw_supp⟩
    let idx := idxOf t ht
    obtain ⟨hInj_idx, hBase_idx⟩ := hG4' t ht
    let w_loc : Fin (K_t t).n → ℝ := fun v => w (idx v)
    have hw_loc_supp : ∀ v : Fin (K_t t).n, v ∉ s_loc → w_loc v = 0 := by
      intro v hv
      apply hw_supp (idx v)
      intro himg
      rcases Finset.mem_image.mp himg with ⟨v', hv', hEq⟩
      exact hv (hInj_idx hEq ▸ hv')
    have hw_loc_sum : ∑ v : Fin (K_t t).n, w_loc v = 1 := by
      have h1 : ∑ v ∈ s_loc, w_loc v = ∑ v : Fin (K_t t).n, w_loc v :=
        Finset.sum_subset (Finset.subset_univ s_loc) (fun v _ hv => hw_loc_supp v hv)
      have h2 : ∑ u ∈ s_loc.image idx, w u = ∑ v ∈ s_loc, w_loc v :=
        Finset.sum_image (fun v₁ _ v₂ _ h => hInj_idx h)
      have h3 : ∑ u ∈ s_loc.image idx, w u = ∑ u : Fin N'.n, w u :=
        Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => hw_supp u hu)
      linarith [hw_sum]
    refine ⟨⟨fun v => hw_nn (idx v), hw_loc_sum, hw_loc_supp⟩, ?_, ?_⟩
    · calc π' w = ∑ u : Fin N'.n, w u • baseV u := hπ'_apply w
        _ = ∑ u ∈ s_loc.image idx, w u • baseV u :=
              (Finset.sum_subset (Finset.subset_univ _)
                (fun u _ hu => by rw [hw_supp u hu, zero_smul])).symm
        _ = ∑ v ∈ s_loc, w_loc v • baseV (idx v) :=
              Finset.sum_image (fun v₁ _ v₂ _ h => hInj_idx h)
        _ = ∑ v : Fin (K_t t).n, w_loc v • baseV (idx v) :=
              Finset.sum_subset (Finset.subset_univ s_loc)
                (fun v _ hv => by rw [hw_loc_supp v hv, zero_smul])
        _ = ∑ v : Fin (K_t t).n, w_loc v • zhStdTetEmbed N.n t ((K_t t).pos v) := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [hBase_idx v]
        _ = zhStdTetEmbed N.n t ((K_t t).geomMap w_loc) :=
              (hEmbed_aff t hw_loc_sum (K_t t).pos).symm
    · intro hpos v hv
      exact hpos (idx v) (Finset.mem_image_of_mem idx hv)

  
  have hLocalSubTopSign : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (ht : t ∈ N.tets)
      (q : Fin (K_t t).n × Fin (K_t t).n × Fin (K_t t).n × Fin (K_t t).n),
      q ∈ (K_t t).tets →
      ∀ s_loc : Finset (Fin (K_t t).n), s_loc ⊆ tetFinset q → s_loc.Nonempty →
      ∃ v_max ∈ s_loc,
        let σ_max := Φ_of t v_max
        σ_max ∈ arrRealizable (planes_of t) 2 ∧
        (s_loc = tetFinset q → σ_max ∈ ch_of t) ∧
        arrClosedFace (planes_of t) 2 σ_max ⊆ stdTetSet3 ∧
        (∀ w_loc ∈ simplexCarrier (K_t t).n s_loc,
          (K_t t).geomMap w_loc ∈ arrClosedFace (planes_of t) 2 σ_max) ∧
        (∀ w_loc ∈ simplexCarrier (K_t t).n s_loc,
          (∀ v ∈ s_loc, 0 < w_loc v) →
          (K_t t).geomMap w_loc ∈ arrRelInt (planes_of t) 2 σ_max) := by
    intro t ht q hq s_loc hs_sub hs_ne
    obtain ⟨hA6, hA7, hA8, hA10, _, hC4, _, _, _, _, hC13⟩ := hLoc t ht
    obtain ⟨_, F, hF_flag, hImg_q⟩ := hC13 q hq
    obtain ⟨hF0_real, hF1_real, hF2_real, hF3_ch,
      hF0_rk, hF1_rk, hF2_rk, hF3_rk, hLe01, hLe12, hLe23⟩ := hF_flag
    have hF3_spec := (hG2' t ht).2.1 F.2.2.2 hF3_ch
    have hF3_real : F.2.2.2 ∈ arrRealizable (planes_of t) 2 := hF3_spec.1
    have hLe02 : arrSignLe F.1 F.2.2.1 := hSignTrans hLe01 hLe12
    have hLe03 : arrSignLe F.1 F.2.2.2 := hSignTrans hLe02 hLe23
    have hLe13 : arrSignLe F.2.1 F.2.2.2 := hSignTrans hLe12 hLe23
    have hSlotProps : ∀ τ ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign (planes_of t).length)),
        τ ∈ arrRealizable (planes_of t) 2 ∧ arrSignLe τ F.2.2.2 ∧
        (3 ≤ arrRank (planes_of t) τ → τ = F.2.2.2) := by
      intro τ hτ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
      rcases hτ with rfl | rfl | rfl | rfl
      · exact ⟨hF0_real, hLe03, fun h => by omega⟩
      · exact ⟨hF1_real, hLe13, fun h => by omega⟩
      · exact ⟨hF2_real, hLe23, fun h => by omega⟩
      · exact ⟨hF3_real, hSignRefl _, fun _ => rfl⟩
    have hSlotComp : ∀ τ₁ ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign (planes_of t).length)),
        ∀ τ₂ ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign (planes_of t).length)),
        arrSignLe τ₁ τ₂ ∨ arrSignLe τ₂ τ₁ := by
      intro τ₁ hτ₁ τ₂ hτ₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hτ₁ hτ₂
      rcases hτ₁ with rfl | rfl | rfl | rfl <;> rcases hτ₂ with rfl | rfl | rfl | rfl
      · exact Or.inl (hSignRefl _)
      · exact Or.inl hLe01
      · exact Or.inl hLe02
      · exact Or.inl hLe03
      · exact Or.inr hLe01
      · exact Or.inl (hSignRefl _)
      · exact Or.inl hLe12
      · exact Or.inl hLe13
      · exact Or.inr hLe02
      · exact Or.inr hLe12
      · exact Or.inl (hSignRefl _)
      · exact Or.inl hLe23
      · exact Or.inr hLe03
      · exact Or.inr hLe13
      · exact Or.inr hLe23
      · exact Or.inl (hSignRefl _)
    obtain ⟨v_max, hv_max, hMax_rk⟩ :=
      Finset.exists_max_image s_loc (fun v => arrRank (planes_of t) (Φ_of t v)) hs_ne
    let σ_max := Φ_of t v_max
    have hMem_slot : ∀ v ∈ s_loc,
        Φ_of t v ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign (planes_of t).length)) := by
      intro v hv
      rw [← hImg_q]
      exact Finset.mem_image_of_mem (Φ_of t) (hs_sub hv)
    have hσ_slot := hMem_slot v_max hv_max
    obtain ⟨hσ_real, hσ_le_F3, hσ_rk3_eq⟩ := hSlotProps σ_max hσ_slot
    have hLe_σ : ∀ v ∈ s_loc, arrSignLe (Φ_of t v) σ_max := by
      intro v hv
      have hv_slot := hMem_slot v hv
      have hv_real := (hSlotProps (Φ_of t v) hv_slot).1
      rcases hSlotComp (Φ_of t v) hv_slot σ_max hσ_slot with hle | hge
      · exact hle
      · by_cases heq : σ_max = Φ_of t v
        · rw [← heq]; exact hSignRefl _
        · exfalso
          have hlt_rk := hA8 σ_max hσ_real (Φ_of t v) hv_real ⟨hge, heq⟩
          have hle_rk := hMax_rk v hv
          change arrRank (planes_of t) (Φ_of t v) ≤ arrRank (planes_of t) σ_max at hle_rk
          omega
    have hCF_sub_std : arrClosedFace (planes_of t) 2 σ_max ⊆ stdTetSet3 :=
      ((hA6 σ_max hσ_real F.2.2.2 hF3_real).mpr hσ_le_F3).trans hF3_spec.2.2.2
    have hPos_in_CF : ∀ v ∈ s_loc, (K_t t).pos v ∈ arrClosedFace (planes_of t) 2 σ_max := by
      intro v hv
      have hv_real := (hSlotProps (Φ_of t v) (hMem_slot v hv)).1
      have hpos_rel : (K_t t).pos v ∈ arrRelInt (planes_of t) 2 (Φ_of t v) := by
        rw [hC4 v]
        exact (hA10 (Φ_of t v) hv_real).1
      exact ((hA6 (Φ_of t v) hv_real σ_max hσ_real).mpr (hLe_σ v hv))
        (hRelSubClosed (planes_of t) (Φ_of t v) hpos_rel)
    have hGeom_in_CF : ∀ w_loc ∈ simplexCarrier (K_t t).n s_loc,
        (K_t t).geomMap w_loc ∈ arrClosedFace (planes_of t) 2 σ_max := by
      rintro w_loc ⟨hw_nn, hw_sum, hw_supp⟩
      have hgeom_eq : (K_t t).geomMap w_loc = ∑ v ∈ s_loc, w_loc v • (K_t t).pos v :=
        (Finset.sum_subset (Finset.subset_univ s_loc)
          (fun v _ hv => by rw [hw_supp v hv, zero_smul])).symm
      have hsum_eq : ∑ v ∈ s_loc, w_loc v = 1 := by
        rw [Finset.sum_subset (Finset.subset_univ s_loc) (fun v _ hv => hw_supp v hv)]
        exact hw_sum
      rw [hgeom_eq]
      exact (hA7 σ_max hσ_real).2.2.1.sum_mem (fun v _ => hw_nn v) hsum_eq hPos_in_CF
    refine ⟨v_max, hv_max, hσ_real, ?_, hCF_sub_std, hGeom_in_CF, ?_⟩
    · intro hs_full
      have hF3_in : F.2.2.2 ∈ (tetFinset q).image (Φ_of t) := by
        rw [hImg_q]; simp
      rcases Finset.mem_image.mp hF3_in with ⟨v₃, hv₃, hv₃_eq⟩
      have hv₃_s : v₃ ∈ s_loc := hs_full.symm ▸ hv₃
      have h3_le : 3 ≤ arrRank (planes_of t) σ_max := by
        have hle := hMax_rk v₃ hv₃_s
        rw [hv₃_eq, hF3_rk] at hle
        exact hle
      change σ_max ∈ ch_of t
      rw [hσ_rk3_eq h3_le]
      exact hF3_ch
    · intro w_loc hw_loc hw_pos
      let y := (K_t t).geomMap w_loc
      have hy_cf : y ∈ arrClosedFace (planes_of t) 2 σ_max := hGeom_in_CF w_loc hw_loc
      refine ⟨hy_cf.1, ?_⟩
      funext i
      let pl := (planes_of t)[i.val]'i.isLt
      have hiff_y := hPtSign_iff (planes_of t) y i
      have hpos_max_rel : (K_t t).pos v_max ∈ arrRelInt (planes_of t) 2 σ_max := by
        rw [hC4 v_max]; exact (hA10 σ_max hσ_real).1
      have hsgn_vmax : arrPtSign (planes_of t) ((K_t t).pos v_max) i = σ_max i :=
        congr_fun hpos_max_rel.2 i
      have hiff_vmax := hPtSign_iff (planes_of t) ((K_t t).pos v_max) i
      rcases hw_loc with ⟨hw_nn, hw_sum, hw_supp⟩
      have hy_sum : y = ∑ v ∈ s_loc, w_loc v • (K_t t).pos v :=
        (Finset.sum_subset (Finset.subset_univ s_loc)
          (fun v _ hv => by rw [hw_supp v hv, zero_smul])).symm
      have hw_sum_s : ∑ v ∈ s_loc, w_loc v = 1 := by
        rw [Finset.sum_subset (Finset.subset_univ s_loc) (fun v _ hv => hw_supp v hv)]
        exact hw_sum
      have hdiff_split : inner ℝ pl.1 y - pl.2 =
          w_loc v_max * (inner ℝ pl.1 ((K_t t).pos v_max) - pl.2) +
          ∑ v ∈ s_loc.erase v_max, w_loc v * (inner ℝ pl.1 ((K_t t).pos v) - pl.2) := by
        have h1 : inner ℝ pl.1 y = ∑ v ∈ s_loc, w_loc v * inner ℝ pl.1 ((K_t t).pos v) := by
          rw [hy_sum, inner_sum]
          exact Finset.sum_congr rfl fun v _ => inner_smul_right _ _ _
        have h2 : pl.2 = ∑ v ∈ s_loc, w_loc v * pl.2 := by
          rw [← Finset.sum_mul, hw_sum_s, one_mul]
        calc inner ℝ pl.1 y - pl.2
            = (∑ v ∈ s_loc, w_loc v * inner ℝ pl.1 ((K_t t).pos v)) -
                (∑ v ∈ s_loc, w_loc v * pl.2) := by conv_lhs => rw [h1, h2]
          _ = ∑ v ∈ s_loc, w_loc v * (inner ℝ pl.1 ((K_t t).pos v) - pl.2) := by
                rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun v _ => (mul_sub _ _ _).symm
          _ = w_loc v_max * (inner ℝ pl.1 ((K_t t).pos v_max) - pl.2) +
                ∑ v ∈ s_loc.erase v_max, w_loc v * (inner ℝ pl.1 ((K_t t).pos v) - pl.2) :=
              (Finset.add_sum_erase s_loc _ hv_max).symm
      have hw_vmax_pos : 0 < w_loc v_max := hw_pos v_max hv_max
      change arrPtSign (planes_of t) y i = σ_max i
      rcases hFin3_cases (σ_max i) with h0 | h1 | h2
      · rw [h0]
        apply hiff_y.1.mpr
        change inner ℝ pl.1 y < pl.2
        have hv_lt : inner ℝ pl.1 ((K_t t).pos v_max) < pl.2 :=
          hiff_vmax.1.mp (hsgn_vmax.trans h0)
        have hhead_neg : w_loc v_max * (inner ℝ pl.1 ((K_t t).pos v_max) - pl.2) < 0 :=
          mul_neg_of_pos_of_neg hw_vmax_pos (by linarith)
        have htail_nonpos :
            ∑ v ∈ s_loc.erase v_max, w_loc v * (inner ℝ pl.1 ((K_t t).pos v) - pl.2) ≤ 0 := by
          refine Finset.sum_nonpos fun v hv => ?_
          have hv_s : v ∈ s_loc := Finset.mem_of_mem_erase hv
          have hv_le : inner ℝ pl.1 ((K_t t).pos v) ≤ pl.2 :=
            ((hPos_in_CF v hv_s).2 i).1 (by rw [h0]; decide)
          exact mul_nonpos_of_nonneg_of_nonpos (hw_nn v) (by linarith)
        linarith
      · rw [h1]
        apply hiff_y.2.1.mpr
        have hle1 : inner ℝ pl.1 y ≤ pl.2 := (hy_cf.2 i).1 (by rw [h1]; decide)
        have hle2 : pl.2 ≤ inner ℝ pl.1 y := (hy_cf.2 i).2 (by rw [h1]; decide)
        linarith
      · rw [h2]
        apply hiff_y.2.2.mpr
        change pl.2 < inner ℝ pl.1 y
        have hv_gt : pl.2 < inner ℝ pl.1 ((K_t t).pos v_max) :=
          hiff_vmax.2.2.mp (hsgn_vmax.trans h2)
        have hhead_pos : 0 < w_loc v_max * (inner ℝ pl.1 ((K_t t).pos v_max) - pl.2) :=
          mul_pos hw_vmax_pos (by linarith)
        have htail_nonneg :
            0 ≤ ∑ v ∈ s_loc.erase v_max, w_loc v * (inner ℝ pl.1 ((K_t t).pos v) - pl.2) := by
          refine Finset.sum_nonneg fun v hv => ?_
          have hv_s : v ∈ s_loc := Finset.mem_of_mem_erase hv
          have hv_ge : pl.2 ≤ inner ℝ pl.1 ((K_t t).pos v) :=
            ((hPos_in_CF v hv_s).2 i).2 (by rw [h2]; decide)
          exact mul_nonneg (hw_nn v) (by linarith)
        linarith

  
  have hConj1_ne : N'.tets ≠ [] := by
    obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil N.tets hN_ne
    obtain ⟨q₀, hq₀⟩ := List.exists_mem_of_ne_nil (K_t t₀).tets (hLoc t₀ ht₀).2.2.2.2.2.2.1
    exact List.ne_nil_of_mem ((hMemTets_iff _).mpr ⟨t₀, ht₀, q₀, hq₀, rfl⟩)

  have hConj3_card4 : ∀ t' ∈ N'.tets, (zhTetFinset t').card = 4 := by
    intro t' ht'
    obtain ⟨t, ht, q, hq, rfl⟩ := (hMemTets_iff t').mp ht'
    rw [hMapTet_finset, Finset.card_image_of_injective _ (hG4' t ht).1]
    exact ((hLoc t ht).2.2.2.2.2.2.2.2.2.2 q hq).1

  have hConj4_cover : ∀ u : Fin N'.n, ∃ t' ∈ N'.tets, u ∈ zhTetFinset t' := by
    intro u
    obtain ⟨t, ht, v, rfl⟩ := hSurjIdx u
    obtain ⟨q, hq, hv_q⟩ := (hLoc t ht).2.2.2.2.2.2.2.2.1 v
    refine ⟨zhRefMapTet4 (idxOf t ht) q, (hMemTets_iff _).mpr ⟨t, ht, q, hq, rfl⟩, ?_⟩
    rw [hMapTet_finset]
    exact Finset.mem_image_of_mem _ hv_q

  have hConj2_nodup : (N'.tets.map zhTetFinset).Nodup := by
    let suppTet : Finset (Fin N'.n) → Finset (Fin N.n) :=
      fun s => Finset.univ.filter (fun j : Fin N.n => ∃ u ∈ s, 0 < baseV u j)
    have hSuppEq : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (ht : t ∈ N.tets)
        (q : Fin (K_t t).n × Fin (K_t t).n × Fin (K_t t).n × Fin (K_t t).n),
        q ∈ (K_t t).tets →
        suppTet ((tetFinset q).image (idxOf t ht)) = zhTetFinset t := by
      intro t ht q hq
      ext j
      simp only [suppTet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, exists_exists_and_eq_and]
      constructor
      · rintro ⟨v, _, hpos⟩
        rw [(hG4' t ht).2 v, hEmbed_apply] at hpos
        by_contra hj_not
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hj_not
        rcases hj_not with ⟨h0, h1, h2, h3⟩
        simp [h0, h1, h2, h3] at hpos
      · intro hj_mem
        obtain ⟨v₃, hv₃_q, _, hCh_fn, _, _, _⟩ :=
          hLocalSubTopSign t ht q hq (tetFinset q) Finset.Subset.rfl ⟨q.1, by simp [tetFinset]⟩
        have hτ₃_ch : Φ_of t v₃ ∈ ch_of t := hCh_fn rfl
        have hb₃_open : arrBary (planes_of t) 2 (Φ_of t v₃) ∈ wtOpenTet3 :=
          ((hG2' t ht).2.1 _ hτ₃_ch).2.2.1
        rcases hb₃_open with ⟨hb0, hb1, hb2, hbsum⟩
        refine ⟨v₃, hv₃_q, ?_⟩
        rw [(hG4' t ht).2 v₃, (hLoc t ht).2.2.2.2.2.1 v₃, hEmbed_apply]
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hj_mem
        rcases hj_mem with rfl | rfl | rfl | rfl <;>
          (simp only [↓reduceIte]; split_ifs <;> linarith)
    let f_sets : {t // t ∈ N.tets} → List (Finset (Fin N'.n)) :=
      fun ⟨t, ht⟩ => ((K_t t).tets.map tetFinset).map (Finset.image (idxOf t ht))
    have hMapEq : N'.tets.map zhTetFinset = N.tets.attach.flatMap f_sets := by
      rw [hN'_tets, List.map_flatMap]
      congr 1
      funext ⟨t, ht⟩
      dsimp only [f_sets]
      rw [List.map_map, List.map_map]
      congr 1
      funext q
      exact hMapTet_finset (idxOf t ht) q
    rw [hMapEq, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht⟩ _
      dsimp only [f_sets]
      exact ((hLoc t ht).2.2.2.2.2.2.2.1).map (Finset.image_injective (hG4' t ht).1)
    · have hN_nodup : N.tets.Nodup := List.Nodup.of_map zhTetFinset hN_nodup_map
      have hN_inj := (List.nodup_map_iff_inj_on hN_nodup).mp hN_nodup_map
      have hAtt_pw : List.Pairwise (· ≠ ·) N.tets.attach :=
        List.nodup_attach.mpr hN_nodup
      refine hAtt_pw.imp ?_
      rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ hne
      rw [Function.onFun, List.disjoint_left]
      intro s hs₁ hs₂
      have ht_ne : t₁ ≠ t₂ := fun h => hne (Subtype.ext h)
      dsimp only [f_sets] at hs₁ hs₂
      rw [List.mem_map] at hs₁ hs₂
      rcases hs₁ with ⟨_, hq₁_map, rfl⟩
      rcases List.mem_map.mp hq₁_map with ⟨q₁, hq₁, rfl⟩
      rcases hs₂ with ⟨_, hq₂_map, hs_eq⟩
      rcases List.mem_map.mp hq₂_map with ⟨q₂, hq₂, rfl⟩
      have hsupp1 := hSuppEq t₁ ht₁ q₁ hq₁
      have hsupp2 := hSuppEq t₂ ht₂ q₂ hq₂
      rw [hs_eq] at hsupp2
      exact ht_ne (hN_inj t₁ ht₁ t₂ ht₂ (hsupp1.symm.trans hsupp2))

  
  have hTopSign : ∀ t' ∈ N'.tets, ∀ w ∈ zhSimplexCarrier N'.n (zhTetFinset t'),
      ∃ u_max : Fin N'.n, 0 < w u_max ∧
        zhRefGlobSign ℒ (π' w) = zhRefGlobSign ℒ (baseV u_max) := by
    intro t' ht' w hw
    obtain ⟨t, ht, q, hq, rfl⟩ := (hMemTets_iff t').mp ht'
    rw [hMapTet_finset] at hw
    obtain ⟨hw_loc, hπ_eq, _⟩ := hPullbackSub t ht (tetFinset q) w hw
    let w_loc : Fin (K_t t).n → ℝ := fun v => w (idxOf t ht v)
    rcases hw_loc with ⟨hw_loc_nn, hw_loc_sum, hw_loc_supp⟩
    let s_pos : Finset (Fin (K_t t).n) := (tetFinset q).filter (fun v => 0 < w_loc v)
    have hs_pos_sub : s_pos ⊆ tetFinset q := Finset.filter_subset _ _
    have hw_pos_supp : ∀ v : Fin (K_t t).n, v ∉ s_pos → w_loc v = 0 := by
      intro v hv
      by_cases hvq : v ∈ tetFinset q
      · have hnot : ¬ (0 < w_loc v) := fun hp => hv (Finset.mem_filter.mpr ⟨hvq, hp⟩)
        linarith [hw_loc_nn v]
      · exact hw_loc_supp v hvq
    have hs_pos_ne : s_pos.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hzero : ∀ v : Fin (K_t t).n, w_loc v = 0 := by
        intro v; apply hw_pos_supp v; rw [hempty]; simp
      have : (1 : ℝ) = 0 := by
        rw [← hw_loc_sum]
        exact Finset.sum_eq_zero fun v _ => hzero v
      norm_num at this
    have hw_in_spos : w_loc ∈ simplexCarrier (K_t t).n s_pos :=
      ⟨hw_loc_nn, hw_loc_sum, hw_pos_supp⟩
    obtain ⟨v_max, hv_max, hσ_real, _, hCF_sub, _, hRel_fn⟩ :=
      hLocalSubTopSign t ht q hq s_pos hs_pos_sub hs_pos_ne
    have hw_pos_on : ∀ v ∈ s_pos, 0 < w_loc v :=
      fun v hv => (Finset.mem_filter.mp hv).2
    let y := (K_t t).geomMap w_loc
    have hy_rel : y ∈ arrRelInt (planes_of t) 2 (Φ_of t v_max) :=
      hRel_fn w_loc hw_in_spos hw_pos_on
    have hy_std : y ∈ stdTetSet3 :=
      hCF_sub (hRelSubClosed (planes_of t) (Φ_of t v_max) hy_rel)
    have hp_rel : (K_t t).pos v_max ∈ arrRelInt (planes_of t) 2 (Φ_of t v_max) := by
      rw [(hLoc t ht).2.2.2.2.2.1 v_max]
      exact ((hLoc t ht).2.2.2.1 (Φ_of t v_max) hσ_real).1
    have hp_std : (K_t t).pos v_max ∈ stdTetSet3 :=
      hCF_sub (hRelSubClosed (planes_of t) (Φ_of t v_max) hp_rel)
    have hsgn_eq : arrPtSign (planes_of t) y = arrPtSign (planes_of t) ((K_t t).pos v_max) :=
      hy_rel.2.trans hp_rel.2.symm
    have hle1 : arrSignLe (zhRefGlobSign ℒ (zhStdTetEmbed N.n t y))
        (zhRefGlobSign ℒ (zhStdTetEmbed N.n t ((K_t t).pos v_max))) :=
      (hG3' t ht y hy_std _ hp_std).mp (hsgn_eq ▸ hSignRefl _)
    have hle2 : arrSignLe (zhRefGlobSign ℒ (zhStdTetEmbed N.n t ((K_t t).pos v_max)))
        (zhRefGlobSign ℒ (zhStdTetEmbed N.n t y)) :=
      (hG3' t ht _ hp_std y hy_std).mp (hsgn_eq ▸ hSignRefl _)
    refine ⟨idxOf t ht v_max, hw_pos_on v_max hv_max, ?_⟩
    rw [hπ_eq, (hG4' t ht).2 v_max]
    exact hSignAntisymm hle1 hle2

  have hConj5_inj : Set.InjOn π' N'.carrier := by
    let supp : (Fin N'.n → ℝ) → Finset (Fin N'.n) :=
      fun w => Finset.univ.filter (fun u => 0 < w u)
    have hPeel : ∀ (t'₁ t'₂ : Fin N'.n × Fin N'.n × Fin N'.n × Fin N'.n),
        t'₁ ∈ N'.tets → t'₂ ∈ N'.tets →
        ∀ (k : ℕ) (w₁ w₂ : Fin N'.n → ℝ),
          (supp w₁).card + (supp w₂).card = k →
          (∀ u, 0 ≤ w₁ u) → (∀ u, 0 ≤ w₂ u) →
          (∀ u, u ∉ zhTetFinset t'₁ → w₁ u = 0) →
          (∀ u, u ∉ zhTetFinset t'₂ → w₂ u = 0) →
          ∑ u : Fin N'.n, w₁ u = ∑ u : Fin N'.n, w₂ u →
          π' w₁ = π' w₂ →
          w₁ = w₂ := by
      intro t'₁ t'₂ ht'₁ ht'₂ k
      refine Nat.strongRecOn k fun k ih w₁ w₂ hk hw₁_nn hw₂_nn hw₁_supp hw₂_supp hsum_eq hπ_eq => ?_
      by_cases hne₁ : (supp w₁).Nonempty
      · rcases hne₁ with ⟨a₁, ha₁⟩
        have ha₁_pos : 0 < w₁ a₁ := (Finset.mem_filter.mp ha₁).2
        let S : ℝ := ∑ u : Fin N'.n, w₁ u
        have hS_pos : 0 < S :=
          lt_of_lt_of_le ha₁_pos (Finset.single_le_sum (fun u _ => hw₁_nn u) (Finset.mem_univ a₁))
        have hSinv_pos : 0 < S⁻¹ := inv_pos.mpr hS_pos
        have hS_mul : S⁻¹ * S = 1 := inv_mul_cancel₀ (ne_of_gt hS_pos)
        let w_hat1 : Fin N'.n → ℝ := S⁻¹ • w₁
        let w_hat2 : Fin N'.n → ℝ := S⁻¹ • w₂
        have hw_hat1_mem : w_hat1 ∈ zhSimplexCarrier N'.n (zhTetFinset t'₁) := by
          refine ⟨fun u => mul_nonneg (le_of_lt hSinv_pos) (hw₁_nn u), ?_, ?_⟩
          · dsimp only [w_hat1, Pi.smul_apply, smul_eq_mul]
            rw [← Finset.mul_sum]; exact hS_mul
          · intro u hu; dsimp only [w_hat1, Pi.smul_apply, smul_eq_mul]
            rw [hw₁_supp u hu, mul_zero]
        have hw_hat2_mem : w_hat2 ∈ zhSimplexCarrier N'.n (zhTetFinset t'₂) := by
          refine ⟨fun u => mul_nonneg (le_of_lt hSinv_pos) (hw₂_nn u), ?_, ?_⟩
          · dsimp only [w_hat2, Pi.smul_apply, smul_eq_mul]
            rw [← Finset.mul_sum, ← hsum_eq]; exact hS_mul
          · intro u hu; dsimp only [w_hat2, Pi.smul_apply, smul_eq_mul]
            rw [hw₂_supp u hu, mul_zero]
        have hπ_hat : π' w_hat1 = π' w_hat2 := by
          dsimp only [w_hat1, w_hat2]
          rw [map_smul, map_smul, hπ_eq]
        obtain ⟨u₁, hu₁_hat, hsgn₁⟩ := hTopSign t'₁ ht'₁ w_hat1 hw_hat1_mem
        obtain ⟨u₂, hu₂_hat, hsgn₂⟩ := hTopSign t'₂ ht'₂ w_hat2 hw_hat2_mem
        have hu_eq : u₁ = u₂ :=
          hGlobVertInj u₁ u₂ (hsgn₁.symm.trans (by rw [hπ_hat]; exact hsgn₂))
        subst hu_eq
        have hw₁_u_pos : 0 < w₁ u₁ := by
          by_contra hle
          have h0 : w₁ u₁ = 0 := le_antisymm (not_lt.mp hle) (hw₁_nn u₁)
          dsimp only [w_hat1, Pi.smul_apply, smul_eq_mul] at hu₁_hat
          rw [h0, mul_zero] at hu₁_hat
          exact lt_irrefl 0 hu₁_hat
        have hw₂_u_pos : 0 < w₂ u₁ := by
          by_contra hle
          have h0 : w₂ u₁ = 0 := le_antisymm (not_lt.mp hle) (hw₂_nn u₁)
          dsimp only [w_hat2, Pi.smul_apply, smul_eq_mul] at hu₂_hat
          rw [h0, mul_zero] at hu₂_hat
          exact lt_irrefl 0 hu₂_hat
        let c : ℝ := min (w₁ u₁) (w₂ u₁)
        have hc_pos : 0 < c := lt_min hw₁_u_pos hw₂_u_pos
        let δ_c : Fin N'.n → ℝ := Pi.single u₁ c
        let w'₁ : Fin N'.n → ℝ := w₁ - δ_c
        let w'₂ : Fin N'.n → ℝ := w₂ - δ_c
        have hδ_nn : ∀ u, 0 ≤ δ_c u := by
          intro u
          by_cases h : u = u₁
          · subst h; dsimp only [δ_c]; rw [Pi.single_eq_same]; exact le_of_lt hc_pos
          · dsimp only [δ_c]; rw [Pi.single_eq_of_ne h]
        have hw'₁_nn : ∀ u, 0 ≤ w'₁ u := by
          intro u
          by_cases h : u = u₁
          · subst h; dsimp only [w'₁, δ_c, Pi.sub_apply]
            rw [Pi.single_eq_same]; linarith [min_le_left (w₁ u) (w₂ u)]
          · dsimp only [w'₁, δ_c, Pi.sub_apply]
            rw [Pi.single_eq_of_ne h]; linarith [hw₁_nn u]
        have hw'₂_nn : ∀ u, 0 ≤ w'₂ u := by
          intro u
          by_cases h : u = u₁
          · subst h; dsimp only [w'₂, δ_c, Pi.sub_apply]
            rw [Pi.single_eq_same]; linarith [min_le_right (w₁ u) (w₂ u)]
          · dsimp only [w'₂, δ_c, Pi.sub_apply]
            rw [Pi.single_eq_of_ne h]; linarith [hw₂_nn u]
        have hw'₁_supp : ∀ u, u ∉ zhTetFinset t'₁ → w'₁ u = 0 := by
          intro u hu
          have hne_u : u ≠ u₁ := fun h => by
            subst h; linarith [hw₁_supp u hu]
          dsimp only [w'₁, δ_c, Pi.sub_apply]
          rw [hw₁_supp u hu, Pi.single_eq_of_ne hne_u, sub_zero]
        have hw'₂_supp : ∀ u, u ∉ zhTetFinset t'₂ → w'₂ u = 0 := by
          intro u hu
          have hne_u : u ≠ u₁ := fun h => by
            subst h; linarith [hw₂_supp u hu]
          dsimp only [w'₂, δ_c, Pi.sub_apply]
          rw [hw₂_supp u hu, Pi.single_eq_of_ne hne_u, sub_zero]
        have hsum'_eq : ∑ u : Fin N'.n, w'₁ u = ∑ u : Fin N'.n, w'₂ u := by
          dsimp only [w'₁, w'₂, Pi.sub_apply]
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum_eq]
        have hπ'_eq : π' w'₁ = π' w'₂ := by
          dsimp only [w'₁, w'₂]
          rw [map_sub, map_sub, hπ_eq]
        have hsub₁ : supp w'₁ ⊆ supp w₁ := by
          intro u hu
          have hp : 0 < w₁ u - δ_c u := (Finset.mem_filter.mp hu).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, by linarith [hδ_nn u]⟩
        have hsub₂ : supp w'₂ ⊆ supp w₂ := by
          intro u hu
          have hp : 0 < w₂ u - δ_c u := (Finset.mem_filter.mp hu).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, by linarith [hδ_nn u]⟩
        have hk_lt : (supp w'₁).card + (supp w'₂).card < k := by
          rcases le_total (w₁ u₁) (w₂ u₁) with hle | hge
          · have hc_eq : c = w₁ u₁ := min_eq_left hle
            have hu₁_in : u₁ ∈ supp w₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₁_u_pos⟩
            have hu₁_notin : u₁ ∉ supp w'₁ := by
              intro hm
              have hp : 0 < w₁ u₁ - δ_c u₁ := (Finset.mem_filter.mp hm).2
              dsimp only [δ_c] at hp
              rw [Pi.single_eq_same, hc_eq, sub_self] at hp
              exact lt_irrefl 0 hp
            have hlt₁ : (supp w'₁).card < (supp w₁).card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨hsub₁, fun hEq => hu₁_notin (hEq ▸ hu₁_in)⟩)
            have hle₂ : (supp w'₂).card ≤ (supp w₂).card := Finset.card_le_card hsub₂
            omega
          · have hc_eq : c = w₂ u₁ := min_eq_right hge
            have hu₁_in : u₁ ∈ supp w₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₂_u_pos⟩
            have hu₁_notin : u₁ ∉ supp w'₂ := by
              intro hm
              have hp : 0 < w₂ u₁ - δ_c u₁ := (Finset.mem_filter.mp hm).2
              dsimp only [δ_c] at hp
              rw [Pi.single_eq_same, hc_eq, sub_self] at hp
              exact lt_irrefl 0 hp
            have hlt₂ : (supp w'₂).card < (supp w₂).card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨hsub₂, fun hEq => hu₁_notin (hEq ▸ hu₁_in)⟩)
            have hle₁ : (supp w'₁).card ≤ (supp w₁).card := Finset.card_le_card hsub₁
            omega
        have hw'_eq : w'₁ = w'₂ :=
          ih _ hk_lt w'₁ w'₂ rfl hw'₁_nn hw'₂_nn hw'₁_supp hw'₂_supp hsum'_eq hπ'_eq
        ext u
        have hu_congr := congr_fun hw'_eq u
        dsimp only [w'₁, w'₂, Pi.sub_apply] at hu_congr
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne₁
        have hw₁_zero : ∀ u, w₁ u = 0 := by
          intro u
          by_contra hne0
          have hpos : 0 < w₁ u := lt_of_le_of_ne (hw₁_nn u) (Ne.symm hne0)
          have hmem : u ∈ supp w₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hpos⟩
          rw [hne₁] at hmem
          exact Finset.notMem_empty u hmem
        have hsum2_zero : ∑ u : Fin N'.n, w₂ u = 0 := by
          rw [← hsum_eq]
          exact Finset.sum_eq_zero fun u _ => hw₁_zero u
        have hw₂_zero : ∀ u, w₂ u = 0 := fun u =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hw₂_nn j)).mp hsum2_zero u (Finset.mem_univ u)
        ext u
        rw [hw₁_zero u, hw₂_zero u]
    rintro w₁ ⟨t'₁, ht'₁, hw₁⟩ w₂ ⟨t'₂, ht'₂, hw₂⟩ hπ_eq
    exact hPeel t'₁ t'₂ ht'₁ ht'₂ _ w₁ w₂ rfl hw₁.1 hw₂.1 hw₁.2.2 hw₂.2.2
      (hw₁.2.1.trans hw₂.2.1.symm) hπ_eq

  
  have hConj6_carr : π' '' N'.carrier = N.carrier := by
    ext z
    constructor
    · rintro ⟨w, ⟨t', ht', hw⟩, rfl⟩
      obtain ⟨t, ht, q, hq, rfl⟩ := (hMemTets_iff t').mp ht'
      rw [hMapTet_finset] at hw
      obtain ⟨hw_loc, hπ_eq, _⟩ := hPullbackSub t ht (tetFinset q) w hw
      have hgeom_std : (K_t t).geomMap (fun v => w (idxOf t ht v)) ∈ stdTetSet3 := by
        rw [← (hG2' t ht).2.2, ← (hLoc t ht).2.2.2.2.2.2.2.2.2.1]
        exact ⟨fun v => w (idxOf t ht v), ⟨q, hq, hw_loc⟩, rfl⟩
      rw [hπ_eq]
      exact ⟨t, ht, hEmbedFwd t hgeom_std⟩
    · rintro ⟨t, ht, hz⟩
      obtain ⟨u, hu_std, rfl⟩ := hEmbedBwd t (hN_card4 t ht) z hz
      have hu_img : u ∈ (K_t t).geomMap '' (K_t t).carrier := by
        rw [(hLoc t ht).2.2.2.2.2.2.2.2.2.1, (hG2' t ht).2.2]
        exact hu_std
      rcases hu_img with ⟨w_loc, ⟨q, hq, hw_loc⟩, rfl⟩
      let idx := idxOf t ht
      have hInj_idx : Function.Injective idx := (hG4' t ht).1
      let w : Fin N'.n → ℝ := pushBary idx w_loc
      have hw_comp : ∀ v : Fin (K_t t).n, w (idx v) = w_loc v := by
        intro v
        dsimp only [w, pushBary]
        have hflt : Finset.univ.filter (fun i => idx i = idx v) = {v} := by
          ext i
          simp [hInj_idx.eq_iff]
        rw [hflt, Finset.sum_singleton]
      have hw_supp : ∀ u' : Fin N'.n, u' ∉ (tetFinset q).image idx → w u' = 0 := by
        intro u' hu'
        dsimp only [w, pushBary]
        refine Finset.sum_eq_zero fun v hv => ?_
        have hidx_eq : idx v = u' := (Finset.mem_filter.mp hv).2
        have hv_not : v ∉ tetFinset q := fun hvq =>
          hu' (hidx_eq ▸ Finset.mem_image_of_mem idx hvq)
        exact hw_loc.2.2 v hv_not
      have hw_nn : ∀ u' : Fin N'.n, 0 ≤ w u' :=
        fun u' => Finset.sum_nonneg fun v _ => hw_loc.1 v
      have hw_sum : ∑ u' : Fin N'.n, w u' = 1 := by
        calc ∑ u' : Fin N'.n, w u'
            = ∑ u' ∈ (tetFinset q).image idx, w u' :=
                (Finset.sum_subset (Finset.subset_univ _) (fun u' _ hu' => hw_supp u' hu')).symm
          _ = ∑ v ∈ tetFinset q, w (idx v) :=
                Finset.sum_image (fun v₁ _ v₂ _ h => hInj_idx h)
          _ = ∑ v ∈ tetFinset q, w_loc v :=
                Finset.sum_congr rfl fun v _ => hw_comp v
          _ = ∑ v : Fin (K_t t).n, w_loc v :=
                Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => hw_loc.2.2 v hv)
          _ = 1 := hw_loc.2.1
      have hw_mem : w ∈ zhSimplexCarrier N'.n ((tetFinset q).image idx) :=
        ⟨hw_nn, hw_sum, hw_supp⟩
      have hπ_w : π' w = zhStdTetEmbed N.n t ((K_t t).geomMap w_loc) := by
        have hpb := (hPullbackSub t ht (tetFinset q) w hw_mem).2.1
        have hfun_eq : (fun v => w (idx v)) = w_loc := funext hw_comp
        rwa [hfun_eq] at hpb
      refine ⟨w, ⟨zhRefMapTet4 idx q, (hMemTets_iff _).mpr ⟨t, ht, q, hq, rfl⟩, ?_⟩, hπ_w⟩
      rwa [hMapTet_finset]

  
  have hRelIntLambda : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n)
      (σ : ArrSign (planes_of t).length) (ℓ : Fin N.n → ℝ),
      ℓ ∈ Λ →
      let P := zhStdTetEmbed N.n t '' arrRelInt (planes_of t) 2 σ
      (∀ w ∈ P, pecsLinEval ℓ w < 0) ∨
      (∀ w ∈ P, pecsLinEval ℓ w = 0) ∨
      (∀ w ∈ P, 0 < pecsLinEval ℓ w) := by
    intro t σ ℓ hℓ
    dsimp only
    let p_ℓ := zhRefPullPlane t ℓ
    by_cases hp0 : p_ℓ.1 = 0
    · rcases lt_trichotomy (-p_ℓ.2) 0 with hneg | hzero | hpos
      · left
        rintro _ ⟨u, _, rfl⟩
        rw [hEvalPull]; change inner ℝ p_ℓ.1 u - p_ℓ.2 < 0
        rw [hp0, inner_zero_left, zero_sub]; exact hneg
      · right; left
        rintro _ ⟨u, _, rfl⟩
        rw [hEvalPull]; change inner ℝ p_ℓ.1 u - p_ℓ.2 = 0
        rw [hp0, inner_zero_left, zero_sub]; exact hzero
      · right; right
        rintro _ ⟨u, _, rfl⟩
        rw [hEvalPull]; change 0 < inner ℝ p_ℓ.1 u - p_ℓ.2
        rw [hp0, inner_zero_left, zero_sub]; exact hpos
    · have hp_mem : p_ℓ ∈ planes_of t := hMemPlane t ℓ hℓ hp0
      obtain ⟨idx_p, hidx_p, hp_get⟩ := List.mem_iff_getElem.mp hp_mem
      let i : Fin (planes_of t).length := ⟨idx_p, hidx_p⟩
      have hp_i : (planes_of t)[i.val]'i.isLt = p_ℓ := hp_get
      rcases hFin3_cases (σ i) with h0 | h1 | h2
      · left
        rintro _ ⟨u, hu, rfl⟩
        have hsgn : arrPtSign (planes_of t) u i = 0 := (congr_fun hu.2 i).trans h0
        have hlt := (hPtSign_iff (planes_of t) u i).1.mp hsgn
        rw [hp_i] at hlt
        rw [hEvalPull]; change inner ℝ p_ℓ.1 u - p_ℓ.2 < 0
        linarith
      · right; left
        rintro _ ⟨u, hu, rfl⟩
        have hsgn : arrPtSign (planes_of t) u i = 1 := (congr_fun hu.2 i).trans h1
        have heq := (hPtSign_iff (planes_of t) u i).2.1.mp hsgn
        rw [hp_i] at heq
        rw [hEvalPull]; change inner ℝ p_ℓ.1 u - p_ℓ.2 = 0
        linarith
      · right; right
        rintro _ ⟨u, hu, rfl⟩
        have hsgn : arrPtSign (planes_of t) u i = 2 := (congr_fun hu.2 i).trans h2
        have hgt := (hPtSign_iff (planes_of t) u i).2.2.mp hsgn
        rw [hp_i] at hgt
        rw [hEvalPull]; change 0 < inner ℝ p_ℓ.1 u - p_ℓ.2
        linarith

  have hClosedChamberLambda : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (ht : t ∈ N.tets)
      (τ₃ : ArrSign (planes_of t).length), τ₃ ∈ ch_of t →
      ∀ ℓ ∈ Λ,
        let C := zhStdTetEmbed N.n t '' arrClosedFace (planes_of t) 2 τ₃
        (∀ w ∈ C, pecsLinEval ℓ w ≤ 0) ∨ (∀ w ∈ C, 0 ≤ pecsLinEval ℓ w) := by
    intro t ht τ₃ hτ₃_ch ℓ hℓ
    dsimp only
    let p_ℓ := zhRefPullPlane t ℓ
    by_cases hp0 : p_ℓ.1 = 0
    · rcases le_total (-p_ℓ.2) 0 with hle | hge
      · left
        rintro _ ⟨u, _, rfl⟩
        rw [hEvalPull]; change inner ℝ p_ℓ.1 u - p_ℓ.2 ≤ 0
        rw [hp0, inner_zero_left, zero_sub]; exact hle
      · right
        rintro _ ⟨u, _, rfl⟩
        rw [hEvalPull]; change 0 ≤ inner ℝ p_ℓ.1 u - p_ℓ.2
        rw [hp0, inner_zero_left, zero_sub]; exact hge
    · have hp_mem : p_ℓ ∈ planes_of t := hMemPlane t ℓ hℓ hp0
      obtain ⟨idx_p, hidx_p, hp_get⟩ := List.mem_iff_getElem.mp hp_mem
      let i : Fin (planes_of t).length := ⟨idx_p, hidx_p⟩
      have hp_i : (planes_of t)[i.val]'i.isLt = p_ℓ := hp_get
      have hτ₃_spec := (hG2' t ht).2.1 τ₃ hτ₃_ch
      have hne1 : τ₃ i ≠ 1 :=
        ((hLoc t ht).2.2.2.2.1 τ₃ hτ₃_spec.1 hτ₃_spec.2.1).1 i
      rcases hFin3_cases (τ₃ i) with h0 | h1 | h2
      · left
        rintro _ ⟨u, hu, rfl⟩
        have hle := (hu.2 i).1 (by rw [h0]; decide)
        rw [hp_i] at hle
        rw [hEvalPull]; change inner ℝ p_ℓ.1 u - p_ℓ.2 ≤ 0
        linarith
      · exact False.elim (hne1 h1)
      · right
        rintro _ ⟨u, hu, rfl⟩
        have hge := (hu.2 i).2 (by rw [h2]; decide)
        rw [hp_i] at hge
        rw [hEvalPull]; change 0 ≤ inner ℝ p_ℓ.1 u - p_ℓ.2
        linarith

  have hConj7_chamber : ∀ t' ∈ N'.tets, ∃ t ∈ N.tets,
      ∃ C ⊆ zhSimplexCarrier N.n (zhTetFinset t),
        IsCompact C ∧
        Convex ℝ C ∧
        π' '' zhSimplexCarrier N'.n (zhTetFinset t') ⊆ C ∧
        (∀ ℓ ∈ Λ, (∀ w ∈ C, pecsLinEval ℓ w ≤ 0) ∨ (∀ w ∈ C, 0 ≤ pecsLinEval ℓ w)) ∧
        ∃ P₃ ⊆ C,
          Convex ℝ P₃ ∧
          (interior ((zhStdTetEmbed N.n t) ⁻¹' P₃)).Nonempty ∧
          (∀ ℓ ∈ Λ, (∀ w ∈ P₃, pecsLinEval ℓ w < 0) ∨ (∀ w ∈ P₃, pecsLinEval ℓ w = 0) ∨
            (∀ w ∈ P₃, 0 < pecsLinEval ℓ w)) ∧
          π' '' {w ∈ zhSimplexCarrier N'.n (zhTetFinset t') | ∀ v ∈ zhTetFinset t', 0 < w v} ⊆ P₃ := by
    intro t' ht'
    obtain ⟨t, ht, q, hq, rfl⟩ := (hMemTets_iff t').mp ht'
    obtain ⟨v_max, _, hτ₃_real, hCh_fn, hCF_sub, hGeom_cf, hGeom_rel⟩ :=
      hLocalSubTopSign t ht q hq (tetFinset q) Finset.Subset.rfl ⟨q.1, by simp [tetFinset]⟩
    let τ₃ := Φ_of t v_max
    have hτ₃_ch : τ₃ ∈ ch_of t := hCh_fn rfl
    have hτ₃_rk : arrRank (planes_of t) τ₃ = 3 := ((hG2' t ht).2.1 τ₃ hτ₃_ch).2.1
    obtain ⟨_, hA7, _, hA10, hA12, _⟩ := hLoc t ht
    let C := zhStdTetEmbed N.n t '' arrClosedFace (planes_of t) 2 τ₃
    let P₃ := zhStdTetEmbed N.n t '' arrRelInt (planes_of t) 2 τ₃
    refine ⟨t, ht, C, ?_, ?_, ?_, ?_, ?_, P₃, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact hEmbedFwd t (hCF_sub hu)
    · exact (hA7 τ₃ hτ₃_real).2.1.image (hCont_Et t)
    · exact hConv_Et t (hA7 τ₃ hτ₃_real).2.2.1
    · rintro _ ⟨w, hw, rfl⟩
      rw [hMapTet_finset] at hw
      obtain ⟨hw_loc, hπ_eq, _⟩ := hPullbackSub t ht (tetFinset q) w hw
      rw [hπ_eq]
      exact ⟨_, hGeom_cf _ hw_loc, rfl⟩
    · exact fun ℓ hℓ => hClosedChamberLambda t ht τ₃ hτ₃_ch ℓ hℓ
    · exact Set.image_mono (hRelSubClosed (planes_of t) τ₃)
    · exact hConv_Et t (hA7 τ₃ hτ₃_real).2.2.2
    · have hOpen : IsOpen (arrRelInt (planes_of t) 2 τ₃) := (hA12 τ₃ hτ₃_real hτ₃_rk).2
      have hSubInt : arrRelInt (planes_of t) 2 τ₃ ⊆ interior ((zhStdTetEmbed N.n t) ⁻¹' P₃) :=
        hOpen.subset_interior_iff.mpr (Set.subset_preimage_image (zhStdTetEmbed N.n t) _)
      exact ⟨arrBary (planes_of t) 2 τ₃, hSubInt (hA10 τ₃ hτ₃_real).1⟩
    · exact fun ℓ hℓ => hRelIntLambda t τ₃ ℓ hℓ
    · rintro _ ⟨w, ⟨hw, hw_pos⟩, rfl⟩
      rw [hMapTet_finset] at hw hw_pos
      obtain ⟨hw_loc, hπ_eq, hpos_fn⟩ := hPullbackSub t ht (tetFinset q) w hw
      rw [hπ_eq]
      exact ⟨_, hGeom_rel _ hw_loc (hpos_fn hw_pos), rfl⟩

  have hConj8_sub : ∀ t' ∈ N'.tets, ∀ s ⊆ zhTetFinset t', s.Nonempty →
      ∃ t ∈ N.tets, ∃ P_s ⊆ zhSimplexCarrier N.n (zhTetFinset t),
        Convex ℝ P_s ∧
        (∀ ℓ ∈ Λ, (∀ w ∈ P_s, pecsLinEval ℓ w < 0) ∨ (∀ w ∈ P_s, pecsLinEval ℓ w = 0) ∨
          (∀ w ∈ P_s, 0 < pecsLinEval ℓ w)) ∧
        π' '' {w ∈ zhSimplexCarrier N'.n s | ∀ v ∈ s, 0 < w v} ⊆ P_s ∧
        π' '' zhSimplexCarrier N'.n s ⊆ closure P_s := by
    intro t' ht' s hs_sub hs_ne
    obtain ⟨t, ht, q, hq, rfl⟩ := (hMemTets_iff t').mp ht'
    let idx := idxOf t ht
    rw [hMapTet_finset] at hs_sub
    let s_loc : Finset (Fin (K_t t).n) := (tetFinset q).filter (fun v => idx v ∈ s)
    have hs_loc_sub : s_loc ⊆ tetFinset q := Finset.filter_subset _ _
    have hs_img : s_loc.image idx = s := by
      ext u
      simp only [s_loc, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨v, ⟨_, hu_s⟩, rfl⟩; exact hu_s
      · intro hu_s
        rcases Finset.mem_image.mp (hs_sub hu_s) with ⟨v, hv_q, rfl⟩
        exact ⟨v, ⟨hv_q, hu_s⟩, rfl⟩
    have hs_loc_ne : s_loc.Nonempty := by
      rcases hs_ne with ⟨u, hu⟩
      rw [← hs_img] at hu
      rcases Finset.mem_image.mp hu with ⟨v, hv, _⟩
      exact ⟨v, hv⟩
    obtain ⟨v_max, _, hσ_real, _, hCF_sub, hGeom_cf, hGeom_rel⟩ :=
      hLocalSubTopSign t ht q hq s_loc hs_loc_sub hs_loc_ne
    let σ_max := Φ_of t v_max
    obtain ⟨_, hA7, _, hA10, _⟩ := hLoc t ht
    let P_s := zhStdTetEmbed N.n t '' arrRelInt (planes_of t) 2 σ_max
    refine ⟨t, ht, P_s, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact hEmbedFwd t (hCF_sub (hRelSubClosed (planes_of t) σ_max hu))
    · exact hConv_Et t (hA7 σ_max hσ_real).2.2.2
    · exact fun ℓ hℓ => hRelIntLambda t σ_max ℓ hℓ
    · rintro _ ⟨w, ⟨hw, hw_pos⟩, rfl⟩
      rw [← hs_img] at hw hw_pos
      obtain ⟨hw_loc, hπ_eq, hpos_fn⟩ := hPullbackSub t ht s_loc w hw
      rw [hπ_eq]
      exact ⟨_, hGeom_rel _ hw_loc (hpos_fn hw_pos), rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      rw [← hs_img] at hw
      obtain ⟨hw_loc, hπ_eq, _⟩ := hPullbackSub t ht s_loc w hw
      have hmem_cf : π' w ∈ zhStdTetEmbed N.n t '' arrClosedFace (planes_of t) 2 σ_max := by
        rw [hπ_eq]
        exact ⟨_, hGeom_cf _ hw_loc, rfl⟩
      rw [(hA10 σ_max hσ_real).2] at hmem_cf
      exact image_closure_subset_closure_image (hCont_Et t) hmem_cf

  exact ⟨hConj1_ne, hConj2_nodup, hConj3_card4, hConj4_cover,
    hConj5_inj, hConj6_carr, hConj7_chamber, hConj8_sub⟩


theorem ssbc_arr_rank2_chamber_cover_dichotomy : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (N : ZHCombMan3) (Λ : List (Fin N.n → ℝ)),
      IsZHOrientablePLMan3 N →
      SSBCRefLocalGlueSpec N Λ →
      SSBCRefRank2CoverSpec N Λ :=
by
  intro hArrPoset N Λ hManN hGlue
  have hCard4 : ∀ t ∈ N.tets, (zhTetFinset t).card = 4 := hManN.2.2.1
  have hMkInner : ∀ (c₀ c₁ c₂ : ℝ) (v : R3),
      inner ℝ (BraidClosure.mkR3 c₀ c₁ c₂) v = c₀ * v 0 + c₁ * v 1 + c₂ * v 2 := by
    intro c₀ c₁ c₂ v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring
  have hStdAbs : ∀ u ∈ stdTetSet3, ∀ r : Fin 3, |u r| ≤ 1 := by
    rintro u ⟨hu0, hu1, hu2, husum⟩ r
    fin_cases r
    · change |u 0| ≤ 1; rw [abs_le]; constructor <;> linarith
    · change |u 1| ≤ 1; rw [abs_le]; constructor <;> linarith
    · change |u 2| ≤ 1; rw [abs_le]; constructor <;> linarith
  have hStdOpen2 : ∀ u ∈ stdTetSet3, u ∈ openCube3 2 := by
    intro u hu r
    exact lt_of_le_of_lt (hStdAbs u hu r) (by norm_num)
  have hPtSign0 : ∀ (planes : List (R3 × ℝ)) (x : R3) (i : Fin planes.length),
      arrPtSign planes x i = 0 ↔ inner ℝ (planes[i.val]'i.isLt).1 x < (planes[i.val]'i.isLt).2 := by
    intro planes x i
    unfold arrPtSign
    dsimp only
    split_ifs with hlt heq
    · simp [hlt]
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h hlt⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h hlt⟩
  have hPtSign1 : ∀ (planes : List (R3 × ℝ)) (x : R3) (i : Fin planes.length),
      arrPtSign planes x i = 1 ↔ inner ℝ (planes[i.val]'i.isLt).1 x = (planes[i.val]'i.isLt).2 := by
    intro planes x i
    unfold arrPtSign
    dsimp only
    split_ifs with hlt heq
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (ne_of_lt hlt)⟩
    · simp [heq]
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h heq⟩
  have hPtSign2 : ∀ (planes : List (R3 × ℝ)) (x : R3) (i : Fin planes.length),
      arrPtSign planes x i = 2 ↔ (planes[i.val]'i.isLt).2 < inner ℝ (planes[i.val]'i.isLt).1 x := by
    intro planes x i
    unfold arrPtSign
    dsimp only
    split_ifs with hlt heq
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (not_lt_of_gt hlt)⟩
    · exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩
    · exact ⟨fun _ => lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq), fun _ => rfl⟩
  have hCard3Bound : ∀ a b c : Fin N.n, ({a, b, c} : Finset (Fin N.n)).card ≤ 3 := by
    intro a b c
    calc ({a, b, c} : Finset (Fin N.n)).card
        ≤ ({b, c} : Finset (Fin N.n)).card + 1 := Finset.card_insert_le a {b, c}
      _ ≤ ({c} : Finset (Fin N.n)).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le b {c}) 1
      _ = 3 := by rw [Finset.card_singleton]
  have hCard4Dist : ∀ t : Fin N.n × Fin N.n × Fin N.n × Fin N.n,
      (zhTetFinset t).card = 4 →
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    intro t hc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hEq
    · have hle : (zhTetFinset t).card ≤ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin N.n)).card := by
        apply Finset.card_le_card; intro x hx
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inl hEq
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      linarith [hCard3Bound t.2.1 t.2.2.1 t.2.2.2]
    · have hle : (zhTetFinset t).card ≤ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin N.n)).card := by
        apply Finset.card_le_card; intro x hx
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl hEq)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      linarith [hCard3Bound t.2.1 t.2.2.1 t.2.2.2]
    · have hle : (zhTetFinset t).card ≤ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin N.n)).card := by
        apply Finset.card_le_card; intro x hx
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr hEq)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      linarith [hCard3Bound t.2.1 t.2.2.1 t.2.2.2]
    · have hle : (zhTetFinset t).card ≤ ({t.1, t.2.2.1, t.2.2.2} : Finset (Fin N.n)).card := by
        apply Finset.card_le_card; intro x hx
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hEq)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      linarith [hCard3Bound t.1 t.2.2.1 t.2.2.2]
    · have hle : (zhTetFinset t).card ≤ ({t.1, t.2.2.1, t.2.2.2} : Finset (Fin N.n)).card := by
        apply Finset.card_le_card; intro x hx
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hEq)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      linarith [hCard3Bound t.1 t.2.2.1 t.2.2.2]
    · have hle : (zhTetFinset t).card ≤ ({t.1, t.2.1, t.2.2.2} : Finset (Fin N.n)).card := by
        apply Finset.card_le_card; intro x hx
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hEq)
        · exact Or.inr (Or.inr rfl)
      linarith [hCard3Bound t.1 t.2.1 t.2.2.2]
  have hEmbedApply : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (u : R3) (j : Fin N.n),
      zhStdTetEmbed N.n t u j =
        (1 - u 0 - u 1 - u 2) * (if j = t.1 then 1 else 0) +
        u 0 * (if j = t.2.1 then 1 else 0) +
        u 1 * (if j = t.2.2.1 then 1 else 0) +
        u 2 * (if j = t.2.2.2 then 1 else 0) := by
    intro t u j
    simp [zhStdTetEmbed, zhTetBaryComb, Pi.single_apply]
  have hEmbedSum : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (u : R3),
      ∑ j : Fin N.n, zhStdTetEmbed N.n t u j = 1 := by
    intro t u
    simp_rw [hEmbedApply t u, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  have hEmbedOut : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (u : R3) (j : Fin N.n),
      j ∉ zhTetFinset t → zhStdTetEmbed N.n t u j = 0 := by
    intro t u j hj
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rcases hj with ⟨h0, h1, h2, h3⟩
    rw [hEmbedApply]
    simp [h0, h1, h2, h3]
  have hEmbedSlots : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n),
      (zhTetFinset t).card = 4 → ∀ u : R3,
      zhStdTetEmbed N.n t u t.1 = 1 - u 0 - u 1 - u 2 ∧
      zhStdTetEmbed N.n t u t.2.1 = u 0 ∧
      zhStdTetEmbed N.n t u t.2.2.1 = u 1 ∧
      zhStdTetEmbed N.n t u t.2.2.2 = u 2 := by
    intro t hc u
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hCard4Dist t hc
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hEmbedApply]; simp [h01, h02, h03]
    · rw [hEmbedApply]; simp [h01.symm, h12, h13]
    · rw [hEmbedApply]; simp [h02.symm, h12.symm, h23]
    · rw [hEmbedApply]; simp [h03.symm, h13.symm, h23.symm]
  have hTetChar : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n),
      (zhTetFinset t).card = 4 → ∀ u : R3,
      (u ∈ stdTetSet3 ↔ ∀ m ∈ zhTetFinset t, 0 ≤ zhStdTetEmbed N.n t u m) ∧
      (u ∈ wtOpenTet3 ↔ ∀ m ∈ zhTetFinset t, 0 < zhStdTetEmbed N.n t u m) := by
    intro t hc u
    obtain ⟨he0, he1, he2, he3⟩ := hEmbedSlots t hc u
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨hu0, hu1, hu2, husum⟩ m hm
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · rw [he0]; linarith
      · rw [he1]; exact hu0
      · rw [he2]; exact hu1
      · rw [he3]; exact hu2
    · intro hall
      have h0 : 0 ≤ zhStdTetEmbed N.n t u t.1 := hall t.1 (by simp [zhTetFinset])
      have h1 : 0 ≤ zhStdTetEmbed N.n t u t.2.1 := hall t.2.1 (by simp [zhTetFinset])
      have h2 : 0 ≤ zhStdTetEmbed N.n t u t.2.2.1 := hall t.2.2.1 (by simp [zhTetFinset])
      have h3 : 0 ≤ zhStdTetEmbed N.n t u t.2.2.2 := hall t.2.2.2 (by simp [zhTetFinset])
      rw [he0] at h0; rw [he1] at h1; rw [he2] at h2; rw [he3] at h3
      exact ⟨h1, h2, h3, by linarith⟩
    · rintro ⟨hu0, hu1, hu2, husum⟩ m hm
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · rw [he0]; linarith
      · rw [he1]; exact hu0
      · rw [he2]; exact hu1
      · rw [he3]; exact hu2
    · intro hall
      have h0 : 0 < zhStdTetEmbed N.n t u t.1 := hall t.1 (by simp [zhTetFinset])
      have h1 : 0 < zhStdTetEmbed N.n t u t.2.1 := hall t.2.1 (by simp [zhTetFinset])
      have h2 : 0 < zhStdTetEmbed N.n t u t.2.2.1 := hall t.2.2.1 (by simp [zhTetFinset])
      have h3 : 0 < zhStdTetEmbed N.n t u t.2.2.2 := hall t.2.2.2 (by simp [zhTetFinset])
      rw [he0] at h0; rw [he1] at h1; rw [he2] at h2; rw [he3] at h3
      exact ⟨h1, h2, h3, by linarith⟩
  have hIteSym : ∀ a b : Fin N.n,
      (if a = b then (1 : ℝ) else 0) = (if b = a then 1 else 0) := by
    intro a b
    by_cases h : a = b <;> simp [h, eq_comm]
  have hPullEval : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (m : Fin N.n) (u : R3),
      inner ℝ (zhRefPullPlane t (Pi.single m (1 : ℝ))).1 u -
        (zhRefPullPlane t (Pi.single m (1 : ℝ))).2 = zhStdTetEmbed N.n t u m := by
    intro t m u
    dsimp only [zhRefPullPlane]
    rw [hMkInner, hEmbedApply]
    simp only [Pi.single_apply]
    rw [hIteSym t.1 m, hIteSym t.2.1 m, hIteSym t.2.2.1 m, hIteSym t.2.2.2 m]
    ring
  have hPullInner : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (m : Fin N.n) (u : R3),
      inner ℝ (zhRefPullPlane t (Pi.single m (1 : ℝ))).1 u =
        zhStdTetEmbed N.n t u m - zhStdTetEmbed N.n t 0 m := by
    intro t m u
    have h1 := hPullEval t m u
    have h0 := hPullEval t m 0
    rw [inner_zero_right] at h0
    linarith
  have hPullMem : ∀ t ∈ N.tets, ∀ m ∈ zhTetFinset t,
      (zhRefPullPlane t (Pi.single m (1 : ℝ))).1 ≠ 0 ∧
      ∃ idx : Fin (ssbcTetPlanes N Λ t).length,
        (ssbcTetPlanes N Λ t)[idx.val]'idx.isLt = zhRefPullPlane t (Pi.single m (1 : ℝ)) := by
    intro t ht m hm
    have hc4 : (zhTetFinset t).card = 4 := hCard4 t ht
    let p_m := zhRefPullPlane t (Pi.single m (1 : ℝ))
    have hne : p_m.1 ≠ 0 := by
      intro hzero
      let u₁ : R3 := BraidClosure.mkR3 (1 / 4) (1 / 4) (1 / 4)
      let u₂ : R3 := BraidClosure.mkR3 (1 / 2) (1 / 2) (1 / 2)
      have hi1 := hPullInner t m u₁
      have hi2 := hPullInner t m u₂
      change inner ℝ p_m.1 u₁ = _ at hi1
      change inner ℝ p_m.1 u₂ = _ at hi2
      rw [hzero, inner_zero_left] at hi1 hi2
      have heq12 : zhStdTetEmbed N.n t u₁ m = zhStdTetEmbed N.n t u₂ m := by linarith
      obtain ⟨hs1_0, hs1_1, hs1_2, hs1_3⟩ := hEmbedSlots t hc4 u₁
      obtain ⟨hs2_0, hs2_1, hs2_2, hs2_3⟩ := hEmbedSlots t hc4 u₂
      have hu1 : u₁ 0 = 1 / 4 ∧ u₁ 1 = 1 / 4 ∧ u₁ 2 = 1 / 4 := by
        simp [u₁, BraidClosure.mkR3]
      have hu2 : u₂ 0 = 1 / 2 ∧ u₂ 1 = 1 / 2 ∧ u₂ 2 = 1 / 2 := by
        simp [u₂, BraidClosure.mkR3]
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · linarith [hs1_0, hs2_0, hu1.1, hu1.2.1, hu1.2.2, hu2.1, hu2.2.1, hu2.2.2]
      · linarith [hs1_1, hs2_1, hu1.1, hu2.1]
      · linarith [hs1_2, hs2_2, hu1.2.1, hu2.2.1]
      · linarith [hs1_3, hs2_3, hu1.2.2, hu2.2.2]
    have hmem_func : Pi.single m (1 : ℝ) ∈ ssbcFuncList N Λ :=
      List.mem_append_left _ (List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩)
    have hmem_planes : p_m ∈ ssbcTetPlanes N Λ t := by
      refine List.mem_append_right _
        (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨Pi.single m (1 : ℝ), hmem_func, rfl⟩,
          @decide_eq_true _ (Classical.propDecidable _) hne⟩)
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem_planes
    exact ⟨hne, ⟨i, hi⟩, hget⟩

  
  intro t ht planes_t ch_t τ₂ hτ₂_act hRk2 b₂ C_in
  have hc4 : (zhTetFinset t).card = 4 := hCard4 t ht
  have hGrid_t : HasCubeGridPlanes planes_t 2 1 := hGlue.1 t ht
  obtain ⟨hCh_ne, hCh_props, _⟩ := hGlue.2.1 t ht
  obtain ⟨hC1, _hC2, _hC3, hC4, hC5, hC6, _hC7, _hC8, hC9, hC10, _hC11, _hC12,
    _hC13, _hC14, _hC15, _hC16, _hC17, _hC18, _hC19, hC20, hC21⟩ :=
      hArrPoset planes_t 2 1 hGrid_t
  have hCh_rk : ∀ τ ∈ ch_t, τ ∈ arrRealizable planes_t 2 ∧ arrRank planes_t τ = 3 :=
    fun τ hτ => ⟨(hCh_props τ hτ).1, (hCh_props τ hτ).2.1⟩
  obtain ⟨hτ₂_real, τ₃0, hτ₃0_ch, hLe_τ₃0⟩ := ((hC21 ch_t hCh_ne hCh_rk).1 τ₂).mp hτ₂_act
  have hb₂_rel : b₂ ∈ arrRelInt planes_t 2 τ₂ := (hC10 τ₂ hτ₂_real).2.2.1
  have hb₂_cube : b₂ ∈ closedCube3 2 := hb₂_rel.1
  have hb₂_sgn : arrPtSign planes_t b₂ = τ₂ := hb₂_rel.2
  have hb₂_face : b₂ ∈ arrClosedFace planes_t 2 τ₂ := by
    rw [hC5 τ₂ hτ₂_real b₂ hb₂_cube, hb₂_sgn]
    exact hC1 τ₂
  have hFace_sub : arrClosedFace planes_t 2 τ₂ ⊆ stdTetSet3 :=
    ((hC6 τ₂ hτ₂_real τ₃0 (hCh_props τ₃0 hτ₃0_ch).1).mpr hLe_τ₃0).trans
      (hCh_props τ₃0 hτ₃0_ch).2.2.2
  have hb₂_tet : b₂ ∈ stdTetSet3 := hFace_sub hb₂_face
  have hb₂_open2 : b₂ ∈ openCube3 2 := hStdOpen2 b₂ hb₂_tet
  let C_all : Finset (ArrSign planes_t.length) :=
    @Finset.filter _ (fun ν₃ : ArrSign planes_t.length => arrRank planes_t ν₃ = 3 ∧ arrSignLe τ₂ ν₃)
      (Classical.decPred _) (arrRealizable planes_t 2)
  have hCall_card : C_all.card = 2 := hC20 τ₂ hτ₂_real hRk2 hb₂_open2
  have hCin_sub : C_in ⊆ C_all := by
    intro ν₃ hν₃
    obtain ⟨hν₃_ch, hLe⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hν₃
    exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨(hCh_props ν₃ hν₃_ch).1, (hCh_props ν₃ hν₃_ch).2.1, hLe⟩
  have hτ₃0_in : τ₃0 ∈ C_in :=
    (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hτ₃0_ch, hLe_τ₃0⟩
  have hCin_pos : 0 < C_in.card := Finset.card_pos.mpr ⟨τ₃0, hτ₃0_in⟩

  refine ⟨?_, ?_⟩
  · 
    intro hb₂_open
    have hSupp : ∀ j : Fin N.n, 0 < zhStdTetEmbed N.n t b₂ j ↔ j ∈ zhTetFinset t := by
      intro j
      constructor
      · intro hpos
        by_contra hj_out
        have hz := hEmbedOut t b₂ j hj_out
        linarith
      · intro hj_in
        exact (hTetChar t hc4 b₂).2.mp hb₂_open j hj_in
    have hCall_sub : C_all ⊆ C_in := by
      intro ν₃ hν₃
      obtain ⟨hν₃_real, hν₃_rk, hLe_ν₃⟩ :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hν₃
      have hb₂_face_ν : b₂ ∈ arrClosedFace planes_t 2 ν₃ :=
        (hC6 τ₂ hτ₂_real ν₃ hν₃_real).mpr hLe_ν₃ hb₂_face
      have hb₂_clos : b₂ ∈ closure (arrRelInt planes_t 2 ν₃) := by
        rwa [← (hC10 ν₃ hν₃_real).2.2.2]
      obtain ⟨hb0, hb1, hb2, hbsum⟩ := hb₂_open
      let m₁₂ : ℝ := min (b₂ 0) (b₂ 1)
      let m₃₄ : ℝ := min (b₂ 2) (1 - b₂ 0 - b₂ 1 - b₂ 2)
      let η : ℝ := min m₁₂ m₃₄ / 4
      have h12 : 0 < m₁₂ := lt_min hb0 hb1
      have h34 : 0 < m₃₄ := lt_min hb2 (by linarith)
      have hη_pos : 0 < η := div_pos (lt_min h12 h34) (by norm_num)
      have hη0 : 4 * η ≤ b₂ 0 := by
        have h := le_trans (min_le_left m₁₂ m₃₄) (min_le_left (b₂ 0) (b₂ 1))
        dsimp only [η]; linarith
      have hη1 : 4 * η ≤ b₂ 1 := by
        have h := le_trans (min_le_left m₁₂ m₃₄) (min_le_right (b₂ 0) (b₂ 1))
        dsimp only [η]; linarith
      have hη2 : 4 * η ≤ b₂ 2 := by
        have h := le_trans (min_le_right m₁₂ m₃₄) (min_le_left (b₂ 2) (1 - b₂ 0 - b₂ 1 - b₂ 2))
        dsimp only [η]; linarith
      have hη3 : 4 * η ≤ 1 - b₂ 0 - b₂ 1 - b₂ 2 := by
        have h := le_trans (min_le_right m₁₂ m₃₄) (min_le_right (b₂ 2) (1 - b₂ 0 - b₂ 1 - b₂ 2))
        dsimp only [η]; linarith
      obtain ⟨y, hy_rel, hy_dist⟩ := Metric.mem_closure_iff.mp hb₂_clos η hη_pos
      have hnorm_yb : ‖y - b₂‖ < η := by
        rw [← dist_eq_norm]
        linarith [hy_dist, dist_comm b₂ y]
      have hy_coord : ∀ r : Fin 3, |y r - b₂ r| < η := by
        intro r
        have hle : |y r - b₂ r| ≤ ‖y - b₂‖ := by
          simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (y - b₂) r
        exact lt_of_le_of_lt hle hnorm_yb
      obtain ⟨hy0_lo, hy0_hi⟩ := abs_lt.mp (hy_coord 0)
      obtain ⟨hy1_lo, hy1_hi⟩ := abs_lt.mp (hy_coord 1)
      obtain ⟨hy2_lo, hy2_hi⟩ := abs_lt.mp (hy_coord 2)
      have hy_open : y ∈ wtOpenTet3 :=
        ⟨by linarith, by linarith, by linarith, by linarith⟩
      let b_ν : R3 := arrBary planes_t 2 ν₃
      have hb_ν_rel : b_ν ∈ arrRelInt planes_t 2 ν₃ := (hC10 ν₃ hν₃_real).2.2.1
      have hb_ν_tet : b_ν ∈ stdTetSet3 := by
        rw [(hTetChar t hc4 b_ν).1]
        intro m hm
        obtain ⟨_, idx_m, hget_m⟩ := hPullMem t ht m hm
        have hy_pos : 0 < zhStdTetEmbed N.n t y m := (hTetChar t hc4 y).2.mp hy_open m hm
        have hy_in : (zhRefPullPlane t (Pi.single m (1 : ℝ))).2 <
            inner ℝ (zhRefPullPlane t (Pi.single m (1 : ℝ))).1 y := by
          linarith [hPullEval t m y]
        have hy_sgn2 : arrPtSign planes_t y idx_m = 2 := by
          rw [hPtSign2, hget_m]
          exact hy_in
        have hb_sgn2 : arrPtSign planes_t b_ν idx_m = 2 := by
          rw [hb_ν_rel.2, ← hy_rel.2, hy_sgn2]
        have hb_in : (zhRefPullPlane t (Pi.single m (1 : ℝ))).2 <
            inner ℝ (zhRefPullPlane t (Pi.single m (1 : ℝ))).1 b_ν := by
          have h2 := (hPtSign2 planes_t b_ν idx_m).mp hb_sgn2
          rwa [hget_m] at h2
        linarith [hPullEval t m b_ν]
      have hν₃_ch : ν₃ ∈ ch_t :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hν₃_real, hν₃_rk, hb_ν_tet⟩
      exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hν₃_ch, hLe_ν₃⟩
    have hEq_Cin : C_in = C_all := Finset.Subset.antisymm hCin_sub hCall_sub
    exact ⟨by rw [hEq_Cin, hCall_card], hSupp⟩

  · 
    intro hb₂_nopen
    let g : Finset (Fin N.n) :=
      @Finset.filter _ (fun j : Fin N.n => 0 < zhStdTetEmbed N.n t b₂ j)
        (Classical.decPred _) (zhTetFinset t)
    have hg_sub : g ⊆ zhTetFinset t := Finset.filter_subset _ _
    have hg_iff : ∀ j : Fin N.n, 0 < zhStdTetEmbed N.n t b₂ j ↔ j ∈ g := by
      intro j
      constructor
      · intro hpos
        have hj_in : j ∈ zhTetFinset t := by
          by_contra hj_out
          linarith [hEmbedOut t b₂ j hj_out]
        exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hj_in, hpos⟩
      · intro hj_g
        exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hj_g).2
    have hg_le3 : g.card ≤ 3 := by
      have hle4 : g.card ≤ 4 := hc4 ▸ Finset.card_le_card hg_sub
      by_contra hnot
      have hge4 : 4 ≤ g.card := by omega
      have hEq : g = zhTetFinset t :=
        Finset.eq_of_subset_of_card_le hg_sub (by rw [hc4]; exact hge4)
      apply hb₂_nopen
      rw [(hTetChar t hc4 b₂).2]
      intro m hm
      exact (hg_iff m).mpr (hEq.symm ▸ hm)
    have hg_card3 : g.card = 3 := by
      by_contra hne3
      have hg_le2 : g.card ≤ 2 := by omega
      have hsdiff_card : 1 < (zhTetFinset t \ g).card := by
        have hcs := Finset.card_sdiff_of_subset hg_sub
        omega
      obtain ⟨m_a, m_b, hma_sd, hmb_sd, hab⟩ := Finset.one_lt_card_iff.mp hsdiff_card
      obtain ⟨hma_tet, hma_ng⟩ := Finset.mem_sdiff.mp hma_sd
      obtain ⟨hmb_tet, hmb_ng⟩ := Finset.mem_sdiff.mp hmb_sd
      have hab_sub : ({m_a, m_b} : Finset (Fin N.n)) ⊆ zhTetFinset t := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hma_tet
        · exact hmb_tet
      have hab_card : ({m_a, m_b} : Finset (Fin N.n)).card ≤ 2 :=
        le_trans (Finset.card_insert_le m_a {m_b}) (by rw [Finset.card_singleton])
      have hrem_pos : 0 < (zhTetFinset t \ {m_a, m_b}).card := by
        have hcs := Finset.card_sdiff_of_subset hab_sub
        omega
      obtain ⟨m_c, hmc_sd⟩ := Finset.card_pos.mp hrem_pos
      obtain ⟨hmc_tet, hmc_nab⟩ := Finset.mem_sdiff.mp hmc_sd
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmc_nab
      obtain ⟨hmc_na, hmc_nb⟩ := hmc_nab
      have hEb_a : zhStdTetEmbed N.n t b₂ m_a = 0 := by
        have hge : 0 ≤ zhStdTetEmbed N.n t b₂ m_a := (hTetChar t hc4 b₂).1.mp hb₂_tet m_a hma_tet
        have hnlt : ¬ (0 < zhStdTetEmbed N.n t b₂ m_a) := fun h => hma_ng ((hg_iff m_a).mp h)
        linarith
      have hEb_b : zhStdTetEmbed N.n t b₂ m_b = 0 := by
        have hge : 0 ≤ zhStdTetEmbed N.n t b₂ m_b := (hTetChar t hc4 b₂).1.mp hb₂_tet m_b hmb_tet
        have hnlt : ¬ (0 < zhStdTetEmbed N.n t b₂ m_b) := fun h => hmb_ng ((hg_iff m_b).mp h)
        linarith
      let p_a := zhRefPullPlane t (Pi.single m_a (1 : ℝ))
      let p_b := zhRefPullPlane t (Pi.single m_b (1 : ℝ))
      obtain ⟨_, idx_a, hget_a⟩ := hPullMem t ht m_a hma_tet
      obtain ⟨_, idx_b, hget_b⟩ := hPullMem t ht m_b hmb_tet
      have hτ₂_a : τ₂ idx_a = 1 := by
        rw [← hb₂_sgn, hPtSign1, hget_a]
        linarith [hPullEval t m_a b₂, hEb_a]
      have hτ₂_b : τ₂ idx_b = 1 := by
        rw [← hb₂_sgn, hPtSign1, hget_b]
        linarith [hPullEval t m_b b₂, hEb_b]
      let Ψ_ab : R3 →ₗ[ℝ] (ℝ × ℝ) := {
        toFun := fun d => (inner ℝ p_a.1 d, inner ℝ p_b.1 d)
        map_add' := fun x y => by ext <;> simp [inner_add_right]
        map_smul' := fun r x => by ext <;> simp [real_inner_smul_right]
      }
      have hSurj : Function.Surjective Ψ_ab := by
        rintro ⟨c₁, c₂⟩
        let w : Fin N.n → ℝ := fun j =>
          (if j = m_a then c₁ else 0) +
          (if j = m_b then c₂ else 0) +
          (if j = m_c then -(c₁ + c₂) else 0)
        let d : R3 := BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)
        obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hCard4Dist t hc4
        have hSum_expand : ∑ j ∈ zhTetFinset t, w j =
            w t.1 + w t.2.1 + w t.2.2.1 + w t.2.2.2 := by
          have hn0 : t.1 ∉ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin N.n)) := by
            simp [h01, h02, h03]
          have hn1 : t.2.1 ∉ ({t.2.2.1, t.2.2.2} : Finset (Fin N.n)) := by
            simp [h12, h13]
          have hn2 : t.2.2.1 ∉ ({t.2.2.2} : Finset (Fin N.n)) := by
            simp [h23]
          change ∑ j ∈ insert t.1 (insert t.2.1 (insert t.2.2.1 {t.2.2.2})), w j = _
          rw [Finset.sum_insert hn0, Finset.sum_insert hn1, Finset.sum_insert hn2,
            Finset.sum_singleton]
          ring
        have hSum_zero : ∑ j ∈ zhTetFinset t, w j = 0 := by
          dsimp only [w]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
          simp only [hma_tet, hmb_tet, hmc_tet, ↓reduceIte]
          ring
        have hw4 : w t.1 + w t.2.1 + w t.2.2.1 + w t.2.2.2 = 0 := by
          linarith [hSum_expand, hSum_zero]
        have hd_eval : ∀ m ∈ zhTetFinset t,
            inner ℝ (zhRefPullPlane t (Pi.single m (1 : ℝ))).1 d = w m := by
          intro m hm
          rw [hPullInner t m d]
          obtain ⟨hd0, hd1, hd2, hd3⟩ := hEmbedSlots t hc4 d
          obtain ⟨hz0, hz1, hz2, hz3⟩ := hEmbedSlots t hc4 0
          have hd_coords : d 0 = w t.2.1 ∧ d 1 = w t.2.2.1 ∧ d 2 = w t.2.2.2 := by
            simp [d, BraidClosure.mkR3]
          have hz_coords : (0 : R3) 0 = 0 ∧ (0 : R3) 1 = 0 ∧ (0 : R3) 2 = 0 := by simp
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · linarith [hd0, hz0, hd_coords.1, hd_coords.2.1, hd_coords.2.2,
              hz_coords.1, hz_coords.2.1, hz_coords.2.2, hw4]
          · linarith [hd1, hz1, hd_coords.1, hz_coords.1]
          · linarith [hd2, hz2, hd_coords.2.1, hz_coords.2.1]
          · linarith [hd3, hz3, hd_coords.2.2, hz_coords.2.2]
        refine ⟨d, Prod.ext ?_ ?_⟩
        · change inner ℝ p_a.1 d = c₁
          rw [hd_eval m_a hma_tet]
          dsimp only [w]
          simp [hab, Ne.symm hmc_na]
        · change inner ℝ p_b.1 d = c₂
          rw [hd_eval m_b hmb_tet]
          dsimp only [w]
          simp [hab.symm, Ne.symm hmc_nb]
      have hRange : Ψ_ab.range = ⊤ := LinearMap.range_eq_top.mpr hSurj
      have hRN := LinearMap.finrank_range_add_finrank_ker Ψ_ab
      rw [hRange, finrank_top, Module.finrank_prod, Module.finrank_self,
        finrank_euclideanSpace_fin] at hRN
      have hSubKer : arrDirSubmod planes_t τ₂ ≤ Ψ_ab.ker := by
        intro u hu
        rw [LinearMap.mem_ker]
        have hua : inner ℝ p_a.1 u = 0 := by
          have h := hu idx_a hτ₂_a
          rwa [hget_a] at h
        have hub : inner ℝ p_b.1 u = 0 := by
          have h := hu idx_b hτ₂_b
          rwa [hget_b] at h
        exact Prod.ext hua hub
      have hLeRk : arrRank planes_t τ₂ ≤ Module.finrank ℝ ↥Ψ_ab.ker :=
        Submodule.finrank_mono hSubKer
      omega

    
    have hsdiff1 : (zhTetFinset t \ g).card = 1 := by
      have hcs := Finset.card_sdiff_of_subset hg_sub
      omega
    obtain ⟨v_opp, hsdiff_eq⟩ := Finset.card_eq_one.mp hsdiff1
    have hv_opp_sd : v_opp ∈ zhTetFinset t \ g := by
      rw [hsdiff_eq]; exact Finset.mem_singleton_self v_opp
    obtain ⟨hv_opp_tet, hv_opp_ng⟩ := Finset.mem_sdiff.mp hv_opp_sd
    let p_opp := zhRefPullPlane t (Pi.single v_opp (1 : ℝ))
    let n_opp : R3 := p_opp.1
    obtain ⟨hn_opp_ne, idx_opp, hget_opp⟩ := hPullMem t ht v_opp hv_opp_tet
    have hEb_opp : zhStdTetEmbed N.n t b₂ v_opp = 0 := by
      have hge : 0 ≤ zhStdTetEmbed N.n t b₂ v_opp :=
        (hTetChar t hc4 b₂).1.mp hb₂_tet v_opp hv_opp_tet
      have hnlt : ¬ (0 < zhStdTetEmbed N.n t b₂ v_opp) :=
        fun h => hv_opp_ng ((hg_iff v_opp).mp h)
      linarith
    have hInner_b₂_opp : inner ℝ n_opp b₂ = p_opp.2 := by
      linarith [hPullEval t v_opp b₂, hEb_opp]
    have hτ₂_opp : τ₂ idx_opp = 1 := by
      rw [← hb₂_sgn, hPtSign1, hget_opp]
      exact hInner_b₂_opp
    have hFace_carr : ∀ x ∈ arrClosedFace planes_t 2 τ₂,
        zhStdTetEmbed N.n t x ∈ zhSimplexCarrier N.n g := by
      intro x hx
      have hx_tet : x ∈ stdTetSet3 := hFace_sub hx
      refine ⟨?_, hEmbedSum t x, ?_⟩
      · intro j
        by_cases hj : j ∈ zhTetFinset t
        · exact (hTetChar t hc4 x).1.mp hx_tet j hj
        · rw [hEmbedOut t x j hj]
      · intro j hj_ng
        by_cases hj_tet : j ∈ zhTetFinset t
        · have hj_sd : j ∈ zhTetFinset t \ g := Finset.mem_sdiff.mpr ⟨hj_tet, hj_ng⟩
          rw [hsdiff_eq, Finset.mem_singleton] at hj_sd
          subst hj_sd
          have hx_le : inner ℝ p_opp.1 x ≤ p_opp.2 := by
            have h := (hx.2 idx_opp).1 (by rw [hτ₂_opp]; decide)
            rwa [hget_opp] at h
          have hx_ge : p_opp.2 ≤ inner ℝ p_opp.1 x := by
            have h := (hx.2 idx_opp).2 (by rw [hτ₂_opp]; decide)
            rwa [hget_opp] at h
          linarith [hPullEval t j x]
        · exact hEmbedOut t x j hj_tet

    
    let W₂ : Submodule ℝ R3 := arrDirSubmod planes_t τ₂
    have hFinOrth1 : Module.finrank ℝ ↥(W₂ᗮ) = 1 := by
      refine Submodule.finrank_add_finrank_orthogonal' ?_
      change arrRank planes_t τ₂ + 1 = Module.finrank ℝ R3
      rw [hRk2, finrank_euclideanSpace_fin]
    have hMemOrth : ∀ i : Fin planes_t.length, τ₂ i = 1 →
        (planes_t[i.val]'i.isLt).1 ∈ W₂ᗮ := by
      intro i hi
      exact (Submodule.mem_orthogonal' W₂ _).mpr (fun u hu => hu i hi)
    have hn_opp_orth : n_opp ∈ W₂ᗮ := by
      have h := hMemOrth idx_opp hτ₂_opp
      rwa [hget_opp] at h
    let v_opp_sub : ↥(W₂ᗮ) := ⟨n_opp, hn_opp_orth⟩
    have hv_opp_ne : v_opp_sub ≠ 0 := fun h => hn_opp_ne (congrArg Subtype.val h)
    have hInner_ne : ∀ i : Fin planes_t.length, τ₂ i = 1 →
        inner ℝ (planes_t[i.val]'i.isLt).1 n_opp ≠ 0 := by
      intro i hi
      obtain ⟨c_i, hc_i⟩ :=
        (finrank_eq_one_iff_of_nonzero' v_opp_sub hv_opp_ne).mp hFinOrth1
          ⟨(planes_t[i.val]'i.isLt).1, hMemOrth i hi⟩
      have hc_val : c_i • n_opp = (planes_t[i.val]'i.isLt).1 := congrArg Subtype.val hc_i
      have hp_ne : (planes_t[i.val]'i.isLt).1 ≠ 0 :=
        hGrid_t.2.2.1 _ (List.getElem_mem _)
      have hc_ne : c_i ≠ 0 := by
        intro hc0
        rw [hc0, zero_smul] at hc_val
        exact hp_ne hc_val.symm
      rw [← hc_val, real_inner_smul_left]
      exact mul_ne_zero hc_ne (ne_of_gt (real_inner_self_pos.mpr hn_opp_ne))
    obtain ⟨ε₁, hε₁_pos, hBall_le, _⟩ := hC9 τ₂ hτ₂_real b₂ hb₂_rel
    let denom : ℝ := 2 * (‖n_opp‖ + 1)
    have hnorm_nn : 0 ≤ ‖n_opp‖ := norm_nonneg n_opp
    have hdenom_pos : 0 < denom := by dsimp only [denom]; linarith
    let δ : ℝ := min (ε₁ / denom) (1 / denom)
    have hδ_pos : 0 < δ := lt_min (div_pos hε₁_pos hdenom_pos) (div_pos one_pos hdenom_pos)
    have hδ_le_ε : δ * denom ≤ ε₁ := by
      have hle : δ ≤ ε₁ / denom := min_le_left _ _
      calc δ * denom ≤ (ε₁ / denom) * denom := mul_le_mul_of_nonneg_right hle (le_of_lt hdenom_pos)
        _ = ε₁ := div_mul_cancel₀ ε₁ (ne_of_gt hdenom_pos)
    have hδ_le_1 : δ * denom ≤ 1 := by
      have hle : δ ≤ 1 / denom := min_le_right _ _
      calc δ * denom ≤ (1 / denom) * denom := mul_le_mul_of_nonneg_right hle (le_of_lt hdenom_pos)
        _ = 1 := div_mul_cancel₀ 1 (ne_of_gt hdenom_pos)
    let y_m : R3 := b₂ - δ • n_opp
    have hnorm_ym : ‖y_m - b₂‖ = δ * ‖n_opp‖ := by
      have hsub : y_m - b₂ = -(δ • n_opp) := by dsimp only [y_m]; abel
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
    have hnorm_lt_ε : ‖y_m - b₂‖ < ε₁ := by
      rw [hnorm_ym]
      dsimp only [denom] at hδ_le_ε
      nlinarith
    have hnorm_lt_half : ‖y_m - b₂‖ < 1 / 2 := by
      rw [hnorm_ym]
      dsimp only [denom] at hδ_le_1
      nlinarith
    have hy_ball : y_m ∈ Metric.ball b₂ ε₁ := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hnorm_lt_ε
    have hy_cube : y_m ∈ closedCube3 2 := by
      intro r
      have hb_r : |b₂ r| ≤ 1 := hStdAbs b₂ hb₂_tet r
      have hd_r : |y_m r - b₂ r| < 1 / 2 := by
        have hle : |y_m r - b₂ r| ≤ ‖y_m - b₂‖ := by
          simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (y_m - b₂) r
        exact lt_of_le_of_lt hle hnorm_lt_half
      obtain ⟨hb_lo, hb_hi⟩ := abs_le.mp hb_r
      obtain ⟨hd_lo, hd_hi⟩ := abs_lt.mp hd_r
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    let τ_m : ArrSign planes_t.length := arrPtSign planes_t y_m
    have hτm_real : τ_m ∈ arrRealizable planes_t 2 := (hC4 y_m hy_cube).1
    have hLe_τm : arrSignLe τ₂ τ_m := hBall_le y_m ⟨hy_ball, hy_cube⟩
    have hno1_m : ∀ i : Fin planes_t.length, τ_m i ≠ 1 := by
      intro i
      by_cases hi1 : τ₂ i = 1
      · intro hm1
        have hb_eq : inner ℝ (planes_t[i.val]'i.isLt).1 b₂ = (planes_t[i.val]'i.isLt).2 := by
          apply (hPtSign1 planes_t b₂ i).mp
          rw [hb₂_sgn, hi1]
        have hym_eq : inner ℝ (planes_t[i.val]'i.isLt).1 y_m = (planes_t[i.val]'i.isLt).2 :=
          (hPtSign1 planes_t y_m i).mp hm1
        have hstep : inner ℝ (planes_t[i.val]'i.isLt).1 y_m =
            inner ℝ (planes_t[i.val]'i.isLt).1 b₂ -
              δ * inner ℝ (planes_t[i.val]'i.isLt).1 n_opp := by
          dsimp only [y_m]
          rw [inner_sub_right, real_inner_smul_right]
        have hprod_zero : δ * inner ℝ (planes_t[i.val]'i.isLt).1 n_opp = 0 := by
          linarith [hb_eq, hym_eq, hstep]
        exact mul_ne_zero (ne_of_gt hδ_pos) (hInner_ne i hi1) hprod_zero
      · rcases hLe_τm i with hEq | h1
        · rw [← hEq]; exact hi1
        · exact absurd h1 hi1
    have hτm_rk : arrRank planes_t τ_m = 3 := by
      have hTop : arrDirSubmod planes_t τ_m = ⊤ :=
        Submodule.eq_top_iff'.mpr (fun _ i hi => absurd hi (hno1_m i))
      unfold arrRank
      rw [hTop, finrank_top, finrank_euclideanSpace_fin]
    have hτm_all : τ_m ∈ C_all :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hτm_real, hτm_rk, hLe_τm⟩
    have hτm_opp0 : τ_m idx_opp = 0 := by
      change arrPtSign planes_t y_m idx_opp = 0
      rw [hPtSign0, hget_opp]
      change inner ℝ n_opp (b₂ - δ • n_opp) < p_opp.2
      rw [inner_sub_right, real_inner_smul_right, hInner_b₂_opp]
      have hpos_prod : 0 < δ * inner ℝ n_opp n_opp :=
        mul_pos hδ_pos (real_inner_self_pos.mpr hn_opp_ne)
      linarith
    have hτm_nch : τ_m ∉ ch_t := by
      intro h_in_ch
      let b_m : R3 := arrBary planes_t 2 τ_m
      have hb_m_tet : b_m ∈ stdTetSet3 :=
        ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h_in_ch).2.2
      have hge0 : 0 ≤ zhStdTetEmbed N.n t b_m v_opp :=
        (hTetChar t hc4 b_m).1.mp hb_m_tet v_opp hv_opp_tet
      have hb_m_rel : b_m ∈ arrRelInt planes_t 2 τ_m := (hC10 τ_m hτm_real).2.2.1
      have hb_m_sgn0 : arrPtSign planes_t b_m idx_opp = 0 := by
        rw [hb_m_rel.2, hτm_opp0]
      have hlt_opp : inner ℝ n_opp b_m < p_opp.2 := by
        have h0 := (hPtSign0 planes_t b_m idx_opp).mp hb_m_sgn0
        rwa [hget_opp] at h0
      linarith [hPullEval t v_opp b_m]
    have hCin_erase : C_in ⊆ C_all.erase τ_m := by
      intro ν₃ hν₃
      have hν₃_ch : ν₃ ∈ ch_t := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hν₃).1
      have hne_m : ν₃ ≠ τ_m := fun hEq => hτm_nch (hEq ▸ hν₃_ch)
      exact Finset.mem_erase.mpr ⟨hne_m, hCin_sub hν₃⟩
    have hCin_le1 : C_in.card ≤ 1 := by
      have hle := Finset.card_le_card hCin_erase
      have her := Finset.card_erase_of_mem hτm_all
      omega
    exact ⟨by omega, g, hg_sub, hg_card3, hg_iff, hFace_carr⟩


theorem ssbc_arr_face_mult_and_bdry_char : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (N : ZHCombMan3) (Λ : List (Fin N.n → ℝ)),
      IsZHOrientablePLMan3 N →
      SSBCRefLocalGlueSpec N Λ →
      SSBCRefRank2CoverSpec N Λ →
      let N' := ssbcRefMan3 N Λ
      (N'.tets.map zhTetFinset).Nodup →
      (∀ f : Finset (Fin N'.n), f.card = 3 → (∃ t' ∈ N'.tets, f ⊆ zhTetFinset t') →
        (N'.tets.filter (fun t' => decide (f ⊆ zhTetFinset t'))).length = 1 ∨
        (N'.tets.filter (fun t' => decide (f ⊆ zhTetFinset t'))).length = 2) ∧
      SSBCRefBdryFaceBridgeSpec N Λ :=
by
  
  have hNatSqueeze012 : ∀ a b c : ℕ, a < b → b < c → c ≤ 3 → c ≠ 3 →
      a = 0 ∧ b = 1 ∧ c = 2 := by
    intro a b c h1 h2 h3 h4; omega
  have hSub3Of4_0 : ∀ {α : Type} [DecidableEq α] (a b c d : α),
      ({b, c, d} : Finset α) ⊆ {a, b, c, d} := by
    intro α _ a b c d x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hSub3Of4_1 : ∀ {α : Type} [DecidableEq α] (a b c d : α),
      ({a, c, d} : Finset α) ⊆ {a, b, c, d} := by
    intro α _ a b c d x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hSub3Of4_2 : ∀ {α : Type} [DecidableEq α] (a b c d : α),
      ({a, b, d} : Finset α) ⊆ {a, b, c, d} := by
    intro α _ a b c d x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hSub3Of4_3 : ∀ {α : Type} [DecidableEq α] (a b c d : α),
      ({a, b, c} : Finset α) ⊆ {a, b, c, d} := by
    intro α _ a b c d x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  have hRk4Card : ∀ {β : Type} [DecidableEq β] (rk : β → ℕ) (y₀ y₁ y₂ y₃ : β),
      rk y₀ = 0 → rk y₁ = 1 → rk y₂ = 2 → rk y₃ = 3 →
      ({y₀, y₁, y₂, y₃} : Finset β).card = 4 := by
    intro β _ rk y₀ y₁ y₂ y₃ h0 h1 h2 h3
    have hn0 : y₀ ∉ ({y₁, y₂, y₃} : Finset β) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl) <;> omega
    have hn1 : y₁ ∉ ({y₂, y₃} : Finset β) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl) <;> omega
    have hn2 : y₂ ∉ ({y₃} : Finset β) := by
      simp only [Finset.mem_singleton]
      rintro rfl; omega
    rw [Finset.card_insert_of_notMem hn0, Finset.card_insert_of_notMem hn1,
        Finset.card_insert_of_notMem hn2, Finset.card_singleton]
  have hRkMem : ∀ {β : Type} [DecidableEq β] (rk : β → ℕ) (z₀ z₁ z₂ z₃ x : β),
      rk z₀ = 0 → rk z₁ = 1 → rk z₂ = 2 → rk z₃ = 3 →
      x ∈ ({z₀, z₁, z₂, z₃} : Finset β) →
      (rk x = 0 → x = z₀) ∧ (rk x = 1 → x = z₁) ∧ (rk x = 2 → x = z₂) ∧ (rk x = 3 → x = z₃) := by
    intro β _ rk z₀ z₁ z₂ z₃ x h0 h1 h2 h3 hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;>
      (rcases hx with rfl | rfl | rfl | rfl <;> first | rfl | omega)
  have hRkEq4 : ∀ {β : Type} [DecidableEq β] (rk : β → ℕ) (y₀ y₁ y₂ y₃ z₀ z₁ z₂ z₃ : β),
      rk y₀ = 0 → rk y₁ = 1 → rk y₂ = 2 → rk y₃ = 3 →
      rk z₀ = 0 → rk z₁ = 1 → rk z₂ = 2 → rk z₃ = 3 →
      ({y₀, y₁, y₂, y₃} : Finset β) = {z₀, z₁, z₂, z₃} →
      y₀ = z₀ ∧ y₁ = z₁ ∧ y₂ = z₂ ∧ y₃ = z₃ := by
    intro β _ rk y₀ y₁ y₂ y₃ z₀ z₁ z₂ z₃ hy0 hy1 hy2 hy3 hz0 hz1 hz2 hz3 hEq
    have hm0 : y₀ ∈ ({z₀, z₁, z₂, z₃} : Finset β) := by rw [← hEq]; simp
    have hm1 : y₁ ∈ ({z₀, z₁, z₂, z₃} : Finset β) := by rw [← hEq]; simp
    have hm2 : y₂ ∈ ({z₀, z₁, z₂, z₃} : Finset β) := by rw [← hEq]; simp
    have hm3 : y₃ ∈ ({z₀, z₁, z₂, z₃} : Finset β) := by rw [← hEq]; simp
    exact ⟨(hRkMem rk z₀ z₁ z₂ z₃ y₀ hz0 hz1 hz2 hz3 hm0).1 hy0,
           (hRkMem rk z₀ z₁ z₂ z₃ y₁ hz0 hz1 hz2 hz3 hm1).2.1 hy1,
           (hRkMem rk z₀ z₁ z₂ z₃ y₂ hz0 hz1 hz2 hz3 hm2).2.2.1 hy2,
           (hRkMem rk z₀ z₁ z₂ z₃ y₃ hz0 hz1 hz2 hz3 hm3).2.2.2 hy3⟩
  have hRkSub0 : ∀ {β : Type} [DecidableEq β] (rk : β → ℕ) (y₁ y₂ y₃ z₀ z₁ z₂ z₃ : β),
      rk y₁ = 1 → rk y₂ = 2 → rk y₃ = 3 →
      rk z₀ = 0 → rk z₁ = 1 → rk z₂ = 2 → rk z₃ = 3 →
      (({y₁, y₂, y₃} : Finset β) ⊆ {z₀, z₁, z₂, z₃} ↔ (y₁ = z₁ ∧ y₂ = z₂ ∧ y₃ = z₃)) := by
    intro β _ rk y₁ y₂ y₃ z₀ z₁ z₂ z₃ hy1 hy2 hy3 hz0 hz1 hz2 hz3
    constructor
    · intro hsub
      exact ⟨(hRkMem rk z₀ z₁ z₂ z₃ y₁ hz0 hz1 hz2 hz3 (hsub (by simp))).2.1 hy1,
             (hRkMem rk z₀ z₁ z₂ z₃ y₂ hz0 hz1 hz2 hz3 (hsub (by simp))).2.2.1 hy2,
             (hRkMem rk z₀ z₁ z₂ z₃ y₃ hz0 hz1 hz2 hz3 (hsub (by simp))).2.2.2 hy3⟩
    · rintro ⟨rfl, rfl, rfl⟩
      exact hSub3Of4_0 z₀ y₁ y₂ y₃
  have hRkSub1 : ∀ {β : Type} [DecidableEq β] (rk : β → ℕ) (y₀ y₂ y₃ z₀ z₁ z₂ z₃ : β),
      rk y₀ = 0 → rk y₂ = 2 → rk y₃ = 3 →
      rk z₀ = 0 → rk z₁ = 1 → rk z₂ = 2 → rk z₃ = 3 →
      (({y₀, y₂, y₃} : Finset β) ⊆ {z₀, z₁, z₂, z₃} ↔ (y₀ = z₀ ∧ y₂ = z₂ ∧ y₃ = z₃)) := by
    intro β _ rk y₀ y₂ y₃ z₀ z₁ z₂ z₃ hy0 hy2 hy3 hz0 hz1 hz2 hz3
    constructor
    · intro hsub
      exact ⟨(hRkMem rk z₀ z₁ z₂ z₃ y₀ hz0 hz1 hz2 hz3 (hsub (by simp))).1 hy0,
             (hRkMem rk z₀ z₁ z₂ z₃ y₂ hz0 hz1 hz2 hz3 (hsub (by simp))).2.2.1 hy2,
             (hRkMem rk z₀ z₁ z₂ z₃ y₃ hz0 hz1 hz2 hz3 (hsub (by simp))).2.2.2 hy3⟩
    · rintro ⟨rfl, rfl, rfl⟩
      exact hSub3Of4_1 y₀ z₁ y₂ y₃
  have hRkSub2 : ∀ {β : Type} [DecidableEq β] (rk : β → ℕ) (y₀ y₁ y₃ z₀ z₁ z₂ z₃ : β),
      rk y₀ = 0 → rk y₁ = 1 → rk y₃ = 3 →
      rk z₀ = 0 → rk z₁ = 1 → rk z₂ = 2 → rk z₃ = 3 →
      (({y₀, y₁, y₃} : Finset β) ⊆ {z₀, z₁, z₂, z₃} ↔ (y₀ = z₀ ∧ y₁ = z₁ ∧ y₃ = z₃)) := by
    intro β _ rk y₀ y₁ y₃ z₀ z₁ z₂ z₃ hy0 hy1 hy3 hz0 hz1 hz2 hz3
    constructor
    · intro hsub
      exact ⟨(hRkMem rk z₀ z₁ z₂ z₃ y₀ hz0 hz1 hz2 hz3 (hsub (by simp))).1 hy0,
             (hRkMem rk z₀ z₁ z₂ z₃ y₁ hz0 hz1 hz2 hz3 (hsub (by simp))).2.1 hy1,
             (hRkMem rk z₀ z₁ z₂ z₃ y₃ hz0 hz1 hz2 hz3 (hsub (by simp))).2.2.2 hy3⟩
    · rintro ⟨rfl, rfl, rfl⟩
      exact hSub3Of4_2 y₀ y₁ z₂ y₃
  have hRkSub3 : ∀ {β : Type} [DecidableEq β] (rk : β → ℕ) (y₀ y₁ y₂ z₀ z₁ z₂ z₃ : β),
      rk y₀ = 0 → rk y₁ = 1 → rk y₂ = 2 →
      rk z₀ = 0 → rk z₁ = 1 → rk z₂ = 2 → rk z₃ = 3 →
      (({y₀, y₁, y₂} : Finset β) ⊆ {z₀, z₁, z₂, z₃} ↔ (y₀ = z₀ ∧ y₁ = z₁ ∧ y₂ = z₂)) := by
    intro β _ rk y₀ y₁ y₂ z₀ z₁ z₂ z₃ hy0 hy1 hy2 hz0 hz1 hz2 hz3
    constructor
    · intro hsub
      exact ⟨(hRkMem rk z₀ z₁ z₂ z₃ y₀ hz0 hz1 hz2 hz3 (hsub (by simp))).1 hy0,
             (hRkMem rk z₀ z₁ z₂ z₃ y₁ hz0 hz1 hz2 hz3 (hsub (by simp))).2.1 hy1,
             (hRkMem rk z₀ z₁ z₂ z₃ y₂ hz0 hz1 hz2 hz3 (hsub (by simp))).2.2.1 hy2⟩
    · rintro ⟨rfl, rfl, rfl⟩
      exact hSub3Of4_3 y₀ y₁ y₂ z₃
  
  have hCard3Bound : ∀ {α : Type} [DecidableEq α] (a b c : α),
      ({a, b, c} : Finset α).card ≤ 3 := by
    intro α _ a b c
    have h1 := Finset.card_insert_le a ({b, c} : Finset α)
    have h2 := Finset.card_insert_le b ({c} : Finset α)
    rw [Finset.card_singleton] at h2
    omega
  have hCard4Ne : ∀ {α : Type} [DecidableEq α] (u₀ u₁ u₂ u₃ : α),
      ({u₀, u₁, u₂, u₃} : Finset α).card = 4 →
      u₀ ≠ u₁ ∧ u₀ ≠ u₂ ∧ u₀ ≠ u₃ ∧ u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ := by
    intro α _ u₀ u₁ u₂ u₃ hc
    have hsub : ∀ {a b c : α}, ({u₀, u₁, u₂, u₃} : Finset α) ⊆ {a, b, c} → False := by
      intro a b c hs
      have hle := Finset.card_le_card hs
      have hb := hCard3Bound a b c
      omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl; exact hsub (a := u₀) (b := u₂) (c := u₃) (by simp)
    · rintro rfl; exact hsub (a := u₀) (b := u₁) (c := u₃) (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h))
    · rintro rfl; exact hsub (a := u₀) (b := u₁) (c := u₂) (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h)
    · rintro rfl; exact hsub (a := u₀) (b := u₁) (c := u₃) (by simp)
    · rintro rfl; exact hsub (a := u₀) (b := u₁) (c := u₂) (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h))
    · rintro rfl; exact hsub (a := u₀) (b := u₁) (c := u₂) (by simp)
  have hSub3Cases : ∀ {α : Type} [DecidableEq α] (u₀ u₁ u₂ u₃ : α) (f : Finset α),
      ({u₀, u₁, u₂, u₃} : Finset α).card = 4 →
      f.card = 3 →
      f ⊆ ({u₀, u₁, u₂, u₃} : Finset α) →
      f = {u₁, u₂, u₃} ∨ f = {u₀, u₂, u₃} ∨ f = {u₀, u₁, u₃} ∨ f = {u₀, u₁, u₂} := by
    intro α _ u₀ u₁ u₂ u₃ f hc4 hf3 hf_sub
    obtain ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩ := hCard4Ne u₀ u₁ u₂ u₃ hc4
    have hsd : (({u₀, u₁, u₂, u₃} : Finset α) \ f).card = 1 := by
      rw [Finset.card_sdiff_of_subset hf_sub, hc4, hf3]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hsd
    have hw_mem : w ∈ ({u₀, u₁, u₂, u₃} : Finset α) \ f := by rw [hw_eq]; simp
    have hw_in : w ∈ ({u₀, u₁, u₂, u₃} : Finset α) := (Finset.mem_sdiff.mp hw_mem).1
    have h_other : ∀ x ∈ ({u₀, u₁, u₂, u₃} : Finset α), x ≠ w → x ∈ f := by
      intro x hx hne
      by_contra hnf
      have hx_sd : x ∈ ({u₀, u₁, u₂, u₃} : Finset α) \ f := Finset.mem_sdiff.mpr ⟨hx, hnf⟩
      rw [hw_eq, Finset.mem_singleton] at hx_sd
      exact hne hx_sd
    have hTripleEq : ∀ (a b c : α), a ≠ b → a ≠ c → b ≠ c →
        a ∈ f → b ∈ f → c ∈ f → f = {a, b, c} := by
      intro a b c hab hac hbc ha hb hc
      have hsub3 : ({a, b, c} : Finset α) ⊆ f := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hna : a ∉ ({b, c} : Finset α) := by simp [hab, hac]
      have hnb : b ∉ ({c} : Finset α) := by simp [hbc]
      have hc3 : ({a, b, c} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem hna, Finset.card_insert_of_notMem hnb,
            Finset.card_singleton]
      exact (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
    rcases hw_in with rfl | rfl | rfl | rfl
    · left
      exact hTripleEq u₁ u₂ u₃ hne12 hne13 hne23
        (h_other u₁ (by simp) hne01.symm)
        (h_other u₂ (by simp) hne02.symm)
        (h_other u₃ (by simp) hne03.symm)
    · right; left
      exact hTripleEq u₀ u₂ u₃ hne02 hne03 hne23
        (h_other u₀ (by simp) hne01)
        (h_other u₂ (by simp) hne12.symm)
        (h_other u₃ (by simp) hne13.symm)
    · right; right; left
      exact hTripleEq u₀ u₁ u₃ hne01 hne03 hne13
        (h_other u₀ (by simp) hne02)
        (h_other u₁ (by simp) hne12)
        (h_other u₃ (by simp) hne23.symm)
    · right; right; right
      exact hTripleEq u₀ u₁ u₂ hne01 hne02 hne12
        (h_other u₀ (by simp) hne03)
        (h_other u₁ (by simp) hne13)
        (h_other u₂ (by simp) hne23)
  
  have hSignAntisymm : ∀ {L : ℕ} (ω₁ ω₂ : ArrSign L),
      arrSignLe ω₁ ω₂ → arrSignLe ω₂ ω₁ → ω₁ = ω₂ := by
    intro L ω₁ ω₂ h1 h2
    funext i
    rcases h1 i with hEq | h_one1
    · exact hEq
    · rcases h2 i with hEq' | h_one2
      · exact hEq'.symm
      · rw [h_one1, h_one2]
  have hMapTetFinset : ∀ {m k : ℕ} (ι : Fin m → Fin k) (q : Fin m × Fin m × Fin m × Fin m),
      zhTetFinset (zhRefMapTet4 ι q) = (tetFinset q).image ι := by
    intro m k ι q
    simp only [zhTetFinset, tetFinset, zhRefMapTet4, Finset.image_insert, Finset.image_singleton]
  
  intro hArrPoset N Λ hManN hGlue hCov N' hNodup
  let ℒ := ssbcFuncList N Λ
  let L_sets : List (Finset (Fin N'.n)) := N'.tets.map zhTetFinset
  let A : Finset (Fin N'.n) → Finset (Finset (Fin N'.n)) :=
    fun f => L_sets.toFinset.filter (fun S => f ⊆ S)
  have hFilterLenEqCard : ∀ f : Finset (Fin N'.n),
      (N'.tets.filter (fun t' => decide (f ⊆ zhTetFinset t'))).length = (A f).card := by
    intro f
    have h1 : (N'.tets.filter (fun t' => decide (f ⊆ zhTetFinset t'))).length =
        (L_sets.filter (fun S => decide (f ⊆ S))).length := by
      dsimp only [L_sets]
      rw [List.filter_map, List.length_map]
      rfl
    have h2 : (L_sets.filter (fun S => decide (f ⊆ S))).toFinset.card =
        (L_sets.filter (fun S => decide (f ⊆ S))).length :=
      List.toFinset_card_of_nodup (hNodup.filter _)
    have h3 : (L_sets.filter (fun S => decide (f ⊆ S))).toFinset = A f := by
      ext S
      simp only [A, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter]
    rw [h1, ← h2, h3]
  have hMan_nodup : (N.tets.map zhTetFinset).Nodup := hManN.2.1
  have hNodup_N : N.tets.Nodup := hMan_nodup.of_map zhTetFinset
  have hTetInj_N : ∀ t_a ∈ N.tets, ∀ t_b ∈ N.tets,
      zhTetFinset t_a = zhTetFinset t_b → t_a = t_b :=
    (List.nodup_map_iff_inj_on hNodup_N).mp hMan_nodup
  have hMan_card4 : ∀ t ∈ N.tets, (zhTetFinset t).card = 4 := hManN.2.2.1
  have hMan_mult : ∀ g : Finset (Fin N.n), g.card = 3 → (∃ t ∈ N.tets, g ⊆ zhTetFinset t) →
      (N.tets.filter (fun t => decide (g ⊆ zhTetFinset t))).length = 1 ∨
      (N.tets.filter (fun t => decide (g ⊆ zhTetFinset t))).length = 2 := hManN.2.2.2.2.1
  
  let invE : (Fin N.n × Fin N.n × Fin N.n × Fin N.n) → (Fin N.n → ℝ) → R3 :=
    fun t w => BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)
  have hEmbedExpand : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (u : R3),
      zhStdTetEmbed N.n t u =
        (1 - u 0 - u 1 - u 2) • Pi.single t.1 (1 : ℝ) +
        u 0 • Pi.single t.2.1 (1 : ℝ) +
        u 1 • Pi.single t.2.2.1 (1 : ℝ) +
        u 2 • Pi.single t.2.2.2 (1 : ℝ) :=
    fun _ _ => rfl
  have hStdSubCube : ∀ u ∈ stdTetSet3, u ∈ closedCube3 2 := by
    intro u hu i
    rcases hu with ⟨hu0, hu1, hu2, hus⟩
    fin_cases i
    · change |u 0| ≤ 2; rw [abs_le]; constructor <;> linarith
    · change |u 1| ≤ 2; rw [abs_le]; constructor <;> linarith
    · change |u 2| ≤ 2; rw [abs_le]; constructor <;> linarith
  have hEmbedCarrier : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (u : R3),
      u ∈ stdTetSet3 → zhStdTetEmbed N.n t u ∈ zhSimplexCarrier N.n (zhTetFinset t) := by
    intro t u hu
    rcases hu with ⟨hu0, hu1, hu2, hus⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j
      rw [hEmbedExpand]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      have h0 : 0 ≤ (1 - u 0 - u 1 - u 2) * (if j = t.1 then (1 : ℝ) else 0) :=
        mul_nonneg (by linarith) (by split_ifs <;> norm_num)
      have h1 : 0 ≤ u 0 * (if j = t.2.1 then (1 : ℝ) else 0) :=
        mul_nonneg hu0 (by split_ifs <;> norm_num)
      have h2 : 0 ≤ u 1 * (if j = t.2.2.1 then (1 : ℝ) else 0) :=
        mul_nonneg hu1 (by split_ifs <;> norm_num)
      have h3 : 0 ≤ u 2 * (if j = t.2.2.2 then (1 : ℝ) else 0) :=
        mul_nonneg hu2 (by split_ifs <;> norm_num)
      linarith
    · rw [hEmbedExpand]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Fintype.sum_pi_single']
      ring
    · intro j hj
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases not_or.mp hj with ⟨hj0, hj⟩
      rcases not_or.mp hj with ⟨hj1, hj⟩
      rcases not_or.mp hj with ⟨hj2, hj3⟩
      rw [hEmbedExpand]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        hj0, hj1, hj2, hj3, ↓reduceIte, mul_zero, add_zero]
  have hEmbedCoords : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n),
      (zhTetFinset t).card = 4 →
      ∀ u : R3,
        zhStdTetEmbed N.n t u t.1 = 1 - u 0 - u 1 - u 2 ∧
        zhStdTetEmbed N.n t u t.2.1 = u 0 ∧
        zhStdTetEmbed N.n t u t.2.2.1 = u 1 ∧
        zhStdTetEmbed N.n t u t.2.2.2 = u 2 := by
    intro t hc u
    obtain ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩ := hCard4Ne t.1 t.2.1 t.2.2.1 t.2.2.2 hc
    rw [hEmbedExpand t u]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        hne01, hne02, hne03, ↓reduceIte]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        hne01.symm, hne12, hne13, ↓reduceIte]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        hne02.symm, hne12.symm, hne23, ↓reduceIte]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        hne03.symm, hne13.symm, hne23.symm, ↓reduceIte]; ring
  have hEmbedOpenPos : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n),
      (zhTetFinset t).card = 4 →
      ∀ u ∈ wtOpenTet3, ∀ j ∈ zhTetFinset t, 0 < zhStdTetEmbed N.n t u j := by
    intro t hc u hu j hj
    rcases hu with ⟨hu0, hu1, hu2, hus⟩
    obtain ⟨he0, he1, he2, he3⟩ := hEmbedCoords t hc u
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · rw [he0]; linarith
    · rw [he1]; exact hu0
    · rw [he2]; exact hu1
    · rw [he3]; exact hu2
  have hInvERight : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n),
      (zhTetFinset t).card = 4 →
      ∀ w ∈ zhSimplexCarrier N.n (zhTetFinset t),
        invE t w ∈ stdTetSet3 ∧ zhStdTetEmbed N.n t (invE t w) = w := by
    intro t hc w hw
    rcases hw with ⟨hw_nonneg, hw_sum, hw_zero⟩
    obtain ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩ := hCard4Ne t.1 t.2.1 t.2.2.1 t.2.2.2 hc
    have hsum4 : w t.1 + w t.2.1 + w t.2.2.1 + w t.2.2.2 = 1 := by
      have hsub_u : zhTetFinset t ⊆ Finset.univ := Finset.subset_univ _
      have hs1 : ∑ j ∈ zhTetFinset t, w j = ∑ j : Fin N.n, w j :=
        Finset.sum_subset hsub_u (fun j _ hj => hw_zero j hj)
      rw [hw_sum] at hs1
      have hn0 : t.1 ∉ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin N.n)) := by
        simp [hne01, hne02, hne03]
      have hn1 : t.2.1 ∉ ({t.2.2.1, t.2.2.2} : Finset (Fin N.n)) := by
        simp [hne12, hne13]
      have hn2 : t.2.2.1 ∉ ({t.2.2.2} : Finset (Fin N.n)) := by
        simp [hne23]
      dsimp only [zhTetFinset] at hs1
      rw [Finset.sum_insert hn0, Finset.sum_insert hn1, Finset.sum_insert hn2,
          Finset.sum_singleton] at hs1
      linarith
    have hi0 : (invE t w) 0 = w t.2.1 := by simp [invE, BraidClosure.mkR3]
    have hi1 : (invE t w) 1 = w t.2.2.1 := by simp [invE, BraidClosure.mkR3]
    have hi2 : (invE t w) 2 = w t.2.2.2 := by simp [invE, BraidClosure.mkR3]
    have hinv_std : invE t w ∈ stdTetSet3 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hi0]; exact hw_nonneg t.2.1
      · rw [hi1]; exact hw_nonneg t.2.2.1
      · rw [hi2]; exact hw_nonneg t.2.2.2
      · rw [hi0, hi1, hi2]; linarith [hw_nonneg t.1]
    refine ⟨hinv_std, ?_⟩
    obtain ⟨he0, he1, he2, he3⟩ := hEmbedCoords t hc (invE t w)
    funext j
    by_cases hj : j ∈ zhTetFinset t
    · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · rw [he0, hi0, hi1, hi2]; linarith
      · rw [he1, hi0]
      · rw [he2, hi1]
      · rw [he3, hi2]
    · have hz1 : zhStdTetEmbed N.n t (invE t w) j = 0 :=
        (hEmbedCarrier t (invE t w) hinv_std).2.2 j hj
      rw [hz1, hw_zero j hj]
  have hSinglePullEval : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (i : Fin N.n) (u : R3),
      inner ℝ (zhRefPullPlane t (Pi.single i (1 : ℝ))).1 u -
        (zhRefPullPlane t (Pi.single i (1 : ℝ))).2 =
      zhStdTetEmbed N.n t u i := by
    intro t i u
    have hSymm : ∀ a b : Fin N.n,
        (Pi.single a (1 : ℝ) : Fin N.n → ℝ) b = (Pi.single b (1 : ℝ) : Fin N.n → ℝ) a :=
      fun a b => by simp only [Pi.single_apply, eq_comm]
    rw [PiLp.inner_apply, Fin.sum_univ_three, hEmbedExpand t u]
    simp only [zhRefPullPlane, BraidClosure.mkR3, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]
    dsimp
    rw [hSymm t.1 i, hSymm t.2.1 i, hSymm t.2.2.1 i, hSymm t.2.2.2 i]
    ring
  have hZeroCoordPlaneMem : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n),
      (zhTetFinset t).card = 4 →
      ∀ v_opp ∈ zhTetFinset t, ∀ x : R3,
        zhStdTetEmbed N.n t x v_opp = 0 →
        let p_opp := zhRefPullPlane t (Pi.single v_opp (1 : ℝ))
        p_opp ∈ ssbcTetPlanes N Λ t ∧ inner ℝ p_opp.1 x = p_opp.2 := by
    intro t hc v_opp hv_opp x hx0
    dsimp only
    let p_opp := zhRefPullPlane t (Pi.single v_opp (1 : ℝ))
    have heval_x : inner ℝ p_opp.1 x - p_opp.2 = 0 := by
      rw [hSinglePullEval t v_opp x, hx0]
    have h_bary_quarter : zhStdTetEmbed N.n t wtBary3 v_opp = 1 / 4 := by
      obtain ⟨he0, he1, he2, he3⟩ := hEmbedCoords t hc wtBary3
      have hb0 : wtBary3 0 = 1 / 4 := by simp [wtBary3, BraidClosure.mkR3]
      have hb1 : wtBary3 1 = 1 / 4 := by simp [wtBary3, BraidClosure.mkR3]
      have hb2 : wtBary3 2 = 1 / 4 := by simp [wtBary3, BraidClosure.mkR3]
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_opp
      rcases hv_opp with rfl | rfl | rfl | rfl
      · rw [he0, hb0, hb1, hb2]; ring
      · rw [he1, hb0]
      · rw [he2, hb1]
      · rw [he3, hb2]
    have hp_ne : p_opp.1 ≠ 0 := by
      intro hp0
      have heval_b : inner ℝ p_opp.1 wtBary3 - p_opp.2 = 1 / 4 := by
        rw [hSinglePullEval t v_opp wtBary3, h_bary_quarter]
      rw [hp0, inner_zero_left] at heval_x heval_b
      linarith
    have hmem_func : Pi.single v_opp (1 : ℝ) ∈ ssbcFuncList N Λ :=
      List.mem_append_left _ (List.mem_map.mpr ⟨v_opp, List.mem_finRange v_opp, rfl⟩)
    have hmem_planes : p_opp ∈ ssbcTetPlanes N Λ t := by
      refine List.mem_append_right _ (List.mem_filter.mpr ⟨?_, ?_⟩)
      · exact List.mem_map.mpr ⟨Pi.single v_opp (1 : ℝ), hmem_func, rfl⟩
      · exact @decide_eq_true _ (Classical.propDecidable _) hp_ne
    exact ⟨hmem_planes, by linarith⟩
  
  let ΦOf : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n),
      Fin (ssbcTetComb N Λ t).n → ArrSign (ssbcTetPlanes N Λ t).length :=
    fun t => arrVertOf (ssbcTetPlanes N Λ t) 2 (ssbcTetChambers N Λ t)
  let idxOf : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n), t ∈ N.tets →
      Fin (ssbcTetComb N Λ t).n → Fin N'.n :=
    fun t ht => ssbcVertIdx N Λ t ht
  let baseV : Fin N'.n → (Fin N.n → ℝ) := ssbcBaseVert N Λ
  have hIdxInj : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (ht : t ∈ N.tets),
      Function.Injective (idxOf t ht) :=
    fun t ht => (hGlue.2.2.2.1 t ht).1
  have hIdxBase : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (ht : t ∈ N.tets)
      (v : Fin (ssbcTetComb N Λ t).n),
      baseV (idxOf t ht v) = zhStdTetEmbed N.n t ((ssbcTetComb N Λ t).pos v) :=
    fun t ht v => (hGlue.2.2.2.1 t ht).2 v
  have hGlobSymm : ∀ u : Fin N'.n,
      ((ssbcActiveGlobVerts N Λ).equivFin.symm u).1 = zhRefGlobSign ℒ (baseV u) :=
    hGlue.2.2.2.2
  let s_loc : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n),
      (ArrSign (ssbcTetPlanes N Λ t).length × ArrSign (ssbcTetPlanes N Λ t).length ×
       ArrSign (ssbcTetPlanes N Λ t).length × ArrSign (ssbcTetPlanes N Λ t).length) →
      Finset (Fin (ssbcTetComb N Λ t).n) :=
    fun t F => @Finset.filter _ (fun v : Fin (ssbcTetComb N Λ t).n =>
      ΦOf t v ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign (ssbcTetPlanes N Λ t).length)))
      (Classical.decPred _) Finset.univ
  let S' : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (ht : t ∈ N.tets),
      (ArrSign (ssbcTetPlanes N Λ t).length × ArrSign (ssbcTetPlanes N Λ t).length ×
       ArrSign (ssbcTetPlanes N Λ t).length × ArrSign (ssbcTetPlanes N Λ t).length) →
      Finset (Fin N'.n) :=
    fun t ht F => (s_loc t F).image (idxOf t ht)
  have hCombProps : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (ht : t ∈ N.tets),
      (∀ σ : ArrSign (ssbcTetPlanes N Λ t).length,
        σ ∈ arrActiveVerts (ssbcTetPlanes N Λ t) 2 (ssbcTetChambers N Λ t) ↔
          (σ ∈ arrRealizable (ssbcTetPlanes N Λ t) 2 ∧
           ∃ τ₃ ∈ ssbcTetChambers N Λ t, arrSignLe σ τ₃)) ∧
      Function.Injective (ΦOf t) ∧
      (Finset.univ : Finset (Fin (ssbcTetComb N Λ t).n)).image (ΦOf t) =
        arrActiveVerts (ssbcTetPlanes N Λ t) 2 (ssbcTetChambers N Λ t) ∧
      (∀ v : Fin (ssbcTetComb N Λ t).n,
        ΦOf t v ∈ arrActiveVerts (ssbcTetPlanes N Λ t) 2 (ssbcTetChambers N Λ t) ∧
        (ssbcTetComb N Λ t).pos v = arrBary (ssbcTetPlanes N Λ t) 2 (ΦOf t v)) ∧
      (∀ s : Finset (Fin (ssbcTetComb N Λ t).n),
        s ∈ (ssbcTetComb N Λ t).tets.map tetFinset ↔
          (s.card = 4 ∧ ∃ F ∈ arrFlags (ssbcTetPlanes N Λ t) 2 (ssbcTetChambers N Λ t),
            s.image (ΦOf t) = {F.1, F.2.1, F.2.2.1, F.2.2.2})) := by
    intro t ht
    have hSpec_t := hArrPoset (ssbcTetPlanes N Λ t) 2 1 (hGlue.1 t ht)
    have hCh_t := hGlue.2.1 t ht
    have h21 := hSpec_t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      (ssbcTetChambers N Λ t) hCh_t.1 (fun τ hτ => ⟨(hCh_t.2.1 τ hτ).1, (hCh_t.2.1 τ hτ).2.1⟩)
    exact ⟨h21.1, h21.2.1, h21.2.2.1, h21.2.2.2.1,
           h21.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hSLocImgAndCard : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (ht : t ∈ N.tets)
      (F : ArrSign (ssbcTetPlanes N Λ t).length × ArrSign (ssbcTetPlanes N Λ t).length ×
           ArrSign (ssbcTetPlanes N Λ t).length × ArrSign (ssbcTetPlanes N Λ t).length),
      F ∈ arrFlags (ssbcTetPlanes N Λ t) 2 (ssbcTetChambers N Λ t) →
      (s_loc t F).image (ΦOf t) = {F.1, F.2.1, F.2.2.1, F.2.2.2} ∧
      (s_loc t F).card = 4 ∧
      (S' t ht F).card = 4 ∧
      s_loc t F ∈ (ssbcTetComb N Λ t).tets.map tetFinset := by
    intro t ht F hF
    obtain ⟨_, hΦ_inj, hΦ_img, _, hK13⟩ := hCombProps t ht
    have hF_prop : IsArrFlag4 (ssbcTetPlanes N Λ t) 2 (ssbcTetChambers N Λ t) F :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF).2
    have hImg : (s_loc t F).image (ΦOf t) = {F.1, F.2.1, F.2.2.1, F.2.2.2} := by
      ext σ
      rw [Finset.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hv).2
      · intro hσ
        have h_act : σ ∈ arrActiveVerts (ssbcTetPlanes N Λ t) 2 (ssbcTetChambers N Λ t) :=
          Finset.mem_biUnion.mpr ⟨F, hF, hσ⟩
        rw [← hΦ_img] at h_act
        rcases Finset.mem_image.mp h_act with ⟨v, _, rfl⟩
        exact ⟨v, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ v, hσ⟩, rfl⟩
    have hCard4_F : ({F.1, F.2.1, F.2.2.1, F.2.2.2} :
        Finset (ArrSign (ssbcTetPlanes N Λ t).length)).card = 4 :=
      hRk4Card (arrRank (ssbcTetPlanes N Λ t)) F.1 F.2.1 F.2.2.1 F.2.2.2
        hF_prop.2.2.2.2.1 hF_prop.2.2.2.2.2.1 hF_prop.2.2.2.2.2.2.1 hF_prop.2.2.2.2.2.2.2.1
    have hCard_sloc : (s_loc t F).card = 4 := by
      rw [← Finset.card_image_of_injective (s_loc t F) hΦ_inj, hImg, hCard4_F]
    have hCard_S : (S' t ht F).card = 4 := by
      dsimp only [S']
      rw [Finset.card_image_of_injective _ (hIdxInj t ht), hCard_sloc]
    have hMem_tet : s_loc t F ∈ (ssbcTetComb N Λ t).tets.map tetFinset :=
      (hK13 (s_loc t F)).mpr ⟨hCard_sloc, F, hF, hImg⟩
    exact ⟨hImg, hCard_sloc, hCard_S, hMem_tet⟩
  have hMemLSetsIff : ∀ S : Finset (Fin N'.n),
      S ∈ L_sets.toFinset ↔
        ∃ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (ht : t ∈ N.tets),
          ∃ F ∈ arrFlags (ssbcTetPlanes N Λ t) 2 (ssbcTetChambers N Λ t),
            S = S' t ht F := by
    intro S
    simp only [L_sets, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨t', ht', rfl⟩
      dsimp only [N', ssbcRefMan3] at ht'
      rcases List.mem_flatMap.mp ht' with ⟨⟨t, ht⟩, _, hq⟩
      dsimp only at hq
      rcases List.mem_map.mp hq with ⟨q, hq_mem, rfl⟩
      obtain ⟨_, hΦ_inj, _, _, hK13⟩ := hCombProps t ht
      have hs_mem : tetFinset q ∈ (ssbcTetComb N Λ t).tets.map tetFinset :=
        List.mem_map.mpr ⟨q, hq_mem, rfl⟩
      obtain ⟨_, F, hF, hs_img⟩ := (hK13 (tetFinset q)).mp hs_mem
      obtain ⟨hImg_sloc, _, _, _⟩ := hSLocImgAndCard t ht F hF
      have hs_eq : tetFinset q = s_loc t F :=
        Finset.image_injective hΦ_inj (hs_img.trans hImg_sloc.symm)
      refine ⟨t, ht, F, hF, ?_⟩
      change zhTetFinset (zhRefMapTet4 (idxOf t ht) q) = S' t ht F
      rw [hMapTetFinset, hs_eq]
    · rintro ⟨t, ht, F, hF, rfl⟩
      obtain ⟨_, _, _, hMem_tet⟩ := hSLocImgAndCard t ht F hF
      rcases List.mem_map.mp hMem_tet with ⟨q, hq_mem, hq_eq⟩
      refine ⟨zhRefMapTet4 (idxOf t ht) q, ?_, ?_⟩
      · dsimp only [N', ssbcRefMan3]
        exact List.mem_flatMap.mpr ⟨⟨t, ht⟩, List.mem_attach _ _,
          List.mem_map.mpr ⟨q, hq_mem, rfl⟩⟩
      · rw [hMapTetFinset, hq_eq]
  have hMemAIff : ∀ (f S : Finset (Fin N'.n)),
      S ∈ A f ↔
        (∃ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (ht : t ∈ N.tets),
          ∃ F ∈ arrFlags (ssbcTetPlanes N Λ t) 2 (ssbcTetChambers N Λ t),
            S = S' t ht F) ∧ f ⊆ S := by
    intro f S
    simp only [A, Finset.mem_filter, hMemLSetsIff]
  have hSPrimeInj : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (ht : t ∈ N.tets)
      (F₁ F₂ : ArrSign (ssbcTetPlanes N Λ t).length × ArrSign (ssbcTetPlanes N Λ t).length ×
               ArrSign (ssbcTetPlanes N Λ t).length × ArrSign (ssbcTetPlanes N Λ t).length),
      F₁ ∈ arrFlags (ssbcTetPlanes N Λ t) 2 (ssbcTetChambers N Λ t) →
      F₂ ∈ arrFlags (ssbcTetPlanes N Λ t) 2 (ssbcTetChambers N Λ t) →
      S' t ht F₁ = S' t ht F₂ → F₁ = F₂ := by
    intro t ht F₁ F₂ hF₁ hF₂ hEqS
    have hsloc_eq : s_loc t F₁ = s_loc t F₂ :=
      Finset.image_injective (hIdxInj t ht) hEqS
    obtain ⟨hImg₁, _, _, _⟩ := hSLocImgAndCard t ht F₁ hF₁
    obtain ⟨hImg₂, _, _, _⟩ := hSLocImgAndCard t ht F₂ hF₂
    have hSetEq : ({F₁.1, F₁.2.1, F₁.2.2.1, F₁.2.2.2} :
        Finset (ArrSign (ssbcTetPlanes N Λ t).length)) =
        {F₂.1, F₂.2.1, F₂.2.2.1, F₂.2.2.2} := by
      rw [← hImg₁, ← hImg₂, hsloc_eq]
    have hP₁ : IsArrFlag4 (ssbcTetPlanes N Λ t) 2 (ssbcTetChambers N Λ t) F₁ :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF₁).2
    have hP₂ : IsArrFlag4 (ssbcTetPlanes N Λ t) 2 (ssbcTetChambers N Λ t) F₂ :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF₂).2
    obtain ⟨he0, he1, he2, he3⟩ := hRkEq4 (arrRank (ssbcTetPlanes N Λ t))
      F₁.1 F₁.2.1 F₁.2.2.1 F₁.2.2.2 F₂.1 F₂.2.1 F₂.2.2.1 F₂.2.2.2
      hP₁.2.2.2.2.1 hP₁.2.2.2.2.2.1 hP₁.2.2.2.2.2.2.1 hP₁.2.2.2.2.2.2.2.1
      hP₂.2.2.2.2.1 hP₂.2.2.2.2.2.1 hP₂.2.2.2.2.2.2.1 hP₂.2.2.2.2.2.2.2.1
      hSetEq
    exact Prod.ext he0 (Prod.ext he1 (Prod.ext he2 he3))
  have hFlagEnum : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (ht : t ∈ N.tets)
      (F : ArrSign (ssbcTetPlanes N Λ t).length × ArrSign (ssbcTetPlanes N Λ t).length ×
           ArrSign (ssbcTetPlanes N Λ t).length × ArrSign (ssbcTetPlanes N Λ t).length),
      F ∈ arrFlags (ssbcTetPlanes N Λ t) 2 (ssbcTetChambers N Λ t) →
      ∃ v₀ v₁ v₂ v₃ : Fin (ssbcTetComb N Λ t).n,
        ΦOf t v₀ = F.1 ∧ ΦOf t v₁ = F.2.1 ∧ ΦOf t v₂ = F.2.2.1 ∧ ΦOf t v₃ = F.2.2.2 ∧
        s_loc t F = {v₀, v₁, v₂, v₃} ∧
        S' t ht F = {idxOf t ht v₀, idxOf t ht v₁, idxOf t ht v₂, idxOf t ht v₃} ∧
        baseV (idxOf t ht v₀) = zhStdTetEmbed N.n t (arrBary (ssbcTetPlanes N Λ t) 2 F.1) ∧
        baseV (idxOf t ht v₁) = zhStdTetEmbed N.n t (arrBary (ssbcTetPlanes N Λ t) 2 F.2.1) ∧
        baseV (idxOf t ht v₂) = zhStdTetEmbed N.n t (arrBary (ssbcTetPlanes N Λ t) 2 F.2.2.1) ∧
        baseV (idxOf t ht v₃) = zhStdTetEmbed N.n t (arrBary (ssbcTetPlanes N Λ t) 2 F.2.2.2) := by
    intro t ht F hF
    obtain ⟨hImg, hCard_sloc, _, _⟩ := hSLocImgAndCard t ht F hF
    obtain ⟨_, _, _, hK4, _⟩ := hCombProps t ht
    have hP : IsArrFlag4 (ssbcTetPlanes N Λ t) 2 (ssbcTetChambers N Λ t) F :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF).2
    have hm0 : F.1 ∈ (s_loc t F).image (ΦOf t) := by rw [hImg]; simp
    have hm1 : F.2.1 ∈ (s_loc t F).image (ΦOf t) := by rw [hImg]; simp
    have hm2 : F.2.2.1 ∈ (s_loc t F).image (ΦOf t) := by rw [hImg]; simp
    have hm3 : F.2.2.2 ∈ (s_loc t F).image (ΦOf t) := by rw [hImg]; simp
    obtain ⟨v₀, hv₀_mem, hv₀_eq⟩ := Finset.mem_image.mp hm0
    obtain ⟨v₁, hv₁_mem, hv₁_eq⟩ := Finset.mem_image.mp hm1
    obtain ⟨v₂, hv₂_mem, hv₂_eq⟩ := Finset.mem_image.mp hm2
    obtain ⟨v₃, hv₃_mem, hv₃_eq⟩ := Finset.mem_image.mp hm3
    have hsub_v : ({v₀, v₁, v₂, v₃} : Finset (Fin (ssbcTetComb N Λ t).n)) ⊆ s_loc t F := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hc4_v : ({v₀, v₁, v₂, v₃} : Finset (Fin (ssbcTetComb N Λ t).n)).card = 4 :=
      hRk4Card (fun v => arrRank (ssbcTetPlanes N Λ t) (ΦOf t v))
        v₀ v₁ v₂ v₃
        (by rw [hv₀_eq]; exact hP.2.2.2.2.1)
        (by rw [hv₁_eq]; exact hP.2.2.2.2.2.1)
        (by rw [hv₂_eq]; exact hP.2.2.2.2.2.2.1)
        (by rw [hv₃_eq]; exact hP.2.2.2.2.2.2.2.1)
    have hsloc_eq : s_loc t F = {v₀, v₁, v₂, v₃} :=
      (Finset.eq_of_subset_of_card_le hsub_v (by omega)).symm
    have hS_eq : S' t ht F =
        {idxOf t ht v₀, idxOf t ht v₁, idxOf t ht v₂, idxOf t ht v₃} := by
      dsimp only [S']
      rw [hsloc_eq]
      simp only [Finset.image_insert, Finset.image_singleton]
    refine ⟨v₀, v₁, v₂, v₃, hv₀_eq, hv₁_eq, hv₂_eq, hv₃_eq, hsloc_eq, hS_eq, ?_, ?_, ?_, ?_⟩
    · rw [hIdxBase t ht v₀, (hK4 v₀).2, hv₀_eq]
    · rw [hIdxBase t ht v₁, (hK4 v₁).2, hv₁_eq]
    · rw [hIdxBase t ht v₂, (hK4 v₂).2, hv₂_eq]
    · rw [hIdxBase t ht v₃, (hK4 v₃).2, hv₃_eq]
  have hSubSPrimeIff : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (ht : t ∈ N.tets)
      (w_a w_b w_c : Fin (ssbcTetComb N Λ t).n)
      (F : ArrSign (ssbcTetPlanes N Λ t).length × ArrSign (ssbcTetPlanes N Λ t).length ×
           ArrSign (ssbcTetPlanes N Λ t).length × ArrSign (ssbcTetPlanes N Λ t).length),
      (({idxOf t ht w_a, idxOf t ht w_b, idxOf t ht w_c} : Finset (Fin N'.n)) ⊆ S' t ht F ↔
        ({ΦOf t w_a, ΦOf t w_b, ΦOf t w_c} : Finset (ArrSign (ssbcTetPlanes N Λ t).length)) ⊆
          {F.1, F.2.1, F.2.2.1, F.2.2.2}) := by
    intro t ht w_a w_b w_c F
    dsimp only [S']
    have h_img_eq : ({idxOf t ht w_a, idxOf t ht w_b, idxOf t ht w_c} : Finset (Fin N'.n)) =
        ({w_a, w_b, w_c} : Finset (Fin (ssbcTetComb N Λ t).n)).image (idxOf t ht) := by
      simp only [Finset.image_insert, Finset.image_singleton]
    rw [h_img_eq, Finset.image_subset_image_iff (hIdxInj t ht)]
    constructor
    · intro hsub σ hσ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
      rcases hσ with rfl | rfl | rfl
      · exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (hsub (by simp))).2
      · exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (hsub (by simp))).2
      · exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (hsub (by simp))).2
    · intro hsub w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ w, ?_⟩
      rcases hw with rfl | rfl | rfl
      · exact hsub (by simp)
      · exact hsub (by simp)
      · exact hsub (by simp)
  
  have hActBaryInStd : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n), t ∈ N.tets →
      ∀ σ : ArrSign (ssbcTetPlanes N Λ t).length,
        σ ∈ arrActiveVerts (ssbcTetPlanes N Λ t) 2 (ssbcTetChambers N Λ t) →
        arrBary (ssbcTetPlanes N Λ t) 2 σ ∈ arrRelInt (ssbcTetPlanes N Λ t) 2 σ ∧
        arrBary (ssbcTetPlanes N Λ t) 2 σ ∈ arrClosedFace (ssbcTetPlanes N Λ t) 2 σ ∧
        arrBary (ssbcTetPlanes N Λ t) 2 σ ∈ stdTetSet3 := by
    intro t ht σ hσ_act
    have hSpec_t := hArrPoset (ssbcTetPlanes N Λ t) 2 1 (hGlue.1 t ht)
    obtain ⟨hK1, _, _, _, _⟩ := hCombProps t ht
    obtain ⟨hσ_real, ν₃, hν₃_ch, hle_σν⟩ := (hK1 σ).mp hσ_act
    have hb_rel : arrBary (ssbcTetPlanes N Λ t) 2 σ ∈ arrRelInt (ssbcTetPlanes N Λ t) 2 σ :=
      (hSpec_t.2.2.2.2.2.2.2.2.2.1 σ hσ_real).2.2.1
    have hb_closed : arrBary (ssbcTetPlanes N Λ t) 2 σ ∈ arrClosedFace (ssbcTetPlanes N Λ t) 2 σ := by
      rw [hSpec_t.2.2.2.2.1 σ hσ_real _ hb_rel.1, hb_rel.2]
      exact hSpec_t.1 σ
    have hCh_ν₃ := (hGlue.2.1 t ht).2.1 ν₃ hν₃_ch
    have hsub_face : arrClosedFace (ssbcTetPlanes N Λ t) 2 σ ⊆
        arrClosedFace (ssbcTetPlanes N Λ t) 2 ν₃ :=
      (hSpec_t.2.2.2.2.2.1 σ hσ_real ν₃ hCh_ν₃.1).mpr hle_σν
    exact ⟨hb_rel, hb_closed, hCh_ν₃.2.2.2 (hsub_face hb_closed)⟩
  have hVertInTetCarrier : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (ht : t ∈ N.tets)
      (F : ArrSign (ssbcTetPlanes N Λ t).length × ArrSign (ssbcTetPlanes N Λ t).length ×
           ArrSign (ssbcTetPlanes N Λ t).length × ArrSign (ssbcTetPlanes N Λ t).length),
      F ∈ arrFlags (ssbcTetPlanes N Λ t) 2 (ssbcTetChambers N Λ t) →
      ∀ u ∈ S' t ht F, baseV u ∈ zhSimplexCarrier N.n (zhTetFinset t) := by
    intro t ht F _ u hu
    rcases Finset.mem_image.mp hu with ⟨v, _, rfl⟩
    obtain ⟨_, _, _, hK4, _⟩ := hCombProps t ht
    rw [hIdxBase t ht v, (hK4 v).2]
    exact hEmbedCarrier t _ (hActBaryInStd t ht _ (hK4 v).1).2.2
  have hPinTet : ∀ (t₀ : Fin N.n × Fin N.n × Fin N.n × Fin N.n), t₀ ∈ N.tets →
      ∀ u_star : Fin N'.n,
        (∀ j ∈ zhTetFinset t₀, 0 < baseV u_star j) →
        ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (ht : t ∈ N.tets)
          (F : ArrSign (ssbcTetPlanes N Λ t).length × ArrSign (ssbcTetPlanes N Λ t).length ×
               ArrSign (ssbcTetPlanes N Λ t).length × ArrSign (ssbcTetPlanes N Λ t).length),
          F ∈ arrFlags (ssbcTetPlanes N Λ t) 2 (ssbcTetChambers N Λ t) →
          u_star ∈ S' t ht F → t = t₀ := by
    intro t₀ ht₀ u_star hpos t ht F hF hu_in
    have hcar := hVertInTetCarrier t ht F hF u_star hu_in
    have hsub : zhTetFinset t₀ ⊆ zhTetFinset t := by
      intro j hj
      by_contra hnj
      exact absurd (hcar.2.2 j hnj) (ne_of_gt (hpos j hj))
    have hEqFin : zhTetFinset t₀ = zhTetFinset t :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hMan_card4 t₀ ht₀, hMan_card4 t ht])
    exact hTetInj_N t ht t₀ ht₀ hEqFin.symm
  
  have hCountTwoIntra : ∀ (t₀ : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (ht₀ : t₀ ∈ N.tets)
      (f : Finset (Fin N'.n))
      (D : Finset (ArrSign (ssbcTetPlanes N Λ t₀).length))
      (mkF : ArrSign (ssbcTetPlanes N Λ t₀).length →
        (ArrSign (ssbcTetPlanes N Λ t₀).length × ArrSign (ssbcTetPlanes N Λ t₀).length ×
         ArrSign (ssbcTetPlanes N Λ t₀).length × ArrSign (ssbcTetPlanes N Λ t₀).length)),
      (∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (ht : t ∈ N.tets)
        (F : ArrSign (ssbcTetPlanes N Λ t).length × ArrSign (ssbcTetPlanes N Λ t).length ×
             ArrSign (ssbcTetPlanes N Λ t).length × ArrSign (ssbcTetPlanes N Λ t).length),
        F ∈ arrFlags (ssbcTetPlanes N Λ t) 2 (ssbcTetChambers N Λ t) →
        f ⊆ S' t ht F → t = t₀) →
      D.card = 2 →
      Function.Injective mkF →
      (∀ ν ∈ D,
        mkF ν ∈ arrFlags (ssbcTetPlanes N Λ t₀) 2 (ssbcTetChambers N Λ t₀) ∧
        f ⊆ S' t₀ ht₀ (mkF ν)) →
      (∀ F ∈ arrFlags (ssbcTetPlanes N Λ t₀) 2 (ssbcTetChambers N Λ t₀),
        f ⊆ S' t₀ ht₀ F → ∃ ν ∈ D, F = mkF ν) →
      (A f).card = 2 := by
    intro t₀ ht₀ f D mkF hPin hD2 hmkInj hFwd hBwd
    obtain ⟨ν_a, ν_b, hne_ν, hD_eq⟩ := Finset.card_eq_two.mp hD2
    have hνa_in : ν_a ∈ D := by rw [hD_eq]; simp
    have hνb_in : ν_b ∈ D := by rw [hD_eq]; simp
    obtain ⟨hFa, hSub_a⟩ := hFwd ν_a hνa_in
    obtain ⟨hFb, hSub_b⟩ := hFwd ν_b hνb_in
    have hne_S : S' t₀ ht₀ (mkF ν_a) ≠ S' t₀ ht₀ (mkF ν_b) := by
      intro hEqS
      exact hne_ν (hmkInj (hSPrimeInj t₀ ht₀ (mkF ν_a) (mkF ν_b) hFa hFb hEqS))
    have hA_eq : A f = {S' t₀ ht₀ (mkF ν_a), S' t₀ ht₀ (mkF ν_b)} := by
      ext S
      rw [hMemAIff]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨t, ht, F, hF, rfl⟩, hf_sub⟩
        have ht_eq : t = t₀ := hPin t ht F hF hf_sub
        subst ht_eq
        have hht_eq : ht = ht₀ := Subsingleton.elim ht ht₀
        subst hht_eq
        obtain ⟨ν, hν_D, rfl⟩ := hBwd F hF hf_sub
        rw [hD_eq] at hν_D
        simp only [Finset.mem_insert, Finset.mem_singleton] at hν_D
        rcases hν_D with rfl | rfl
        · left; rfl
        · right; rfl
      · rintro (rfl | rfl)
        · exact ⟨⟨t₀, ht₀, mkF ν_a, hFa, rfl⟩, hSub_a⟩
        · exact ⟨⟨t₀, ht₀, mkF ν_b, hFb, rfl⟩, hSub_b⟩
    rw [hA_eq, Finset.card_pair hne_S]
  
  have hCase3 : ∀ (t₀ : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (ht₀ : t₀ ∈ N.tets)
      (F₀ : ArrSign (ssbcTetPlanes N Λ t₀).length × ArrSign (ssbcTetPlanes N Λ t₀).length ×
            ArrSign (ssbcTetPlanes N Λ t₀).length × ArrSign (ssbcTetPlanes N Λ t₀).length),
      F₀ ∈ arrFlags (ssbcTetPlanes N Λ t₀) 2 (ssbcTetChambers N Λ t₀) →
      ∀ v₀ v₁ v₂ v₃ : Fin (ssbcTetComb N Λ t₀).n,
        ΦOf t₀ v₀ = F₀.1 → ΦOf t₀ v₁ = F₀.2.1 → ΦOf t₀ v₂ = F₀.2.2.1 → ΦOf t₀ v₃ = F₀.2.2.2 →
        s_loc t₀ F₀ = {v₀, v₁, v₂, v₃} →
        S' t₀ ht₀ F₀ = {idxOf t₀ ht₀ v₀, idxOf t₀ ht₀ v₁, idxOf t₀ ht₀ v₂, idxOf t₀ ht₀ v₃} →
        arrBary (ssbcTetPlanes N Λ t₀) 2 F₀.2.2.1 ∉ wtOpenTet3 →
        let f : Finset (Fin N'.n) := {idxOf t₀ ht₀ v₀, idxOf t₀ ht₀ v₁, idxOf t₀ ht₀ v₂}
        ∃ g : Finset (Fin N.n),
          g ⊆ zhTetFinset t₀ ∧
          g.card = 3 ∧
          (∀ j : Fin N.n,
            0 < zhStdTetEmbed N.n t₀ (arrBary (ssbcTetPlanes N Λ t₀) 2 F₀.2.2.1) j ↔ j ∈ g) ∧
          (∀ u ∈ f, baseV u ∈ zhSimplexCarrier N.n g) ∧
          ((N.isBdryFace g ∧ (A f).card = 1) ∨ (¬ N.isBdryFace g ∧ (A f).card = 2)) := by
    intro t₀ ht₀ F₀ hF₀ v₀ v₁ v₂ v₃ hv₀ hv₁ hv₂ hv₃ hsloc₀ hS₀ hb₂_not_open
    dsimp only
    let planes₀ := ssbcTetPlanes N Λ t₀
    let ch₀ := ssbcTetChambers N Λ t₀
    let K₀ := ssbcTetComb N Λ t₀
    let u₀ : Fin N'.n := idxOf t₀ ht₀ v₀
    let u₁ : Fin N'.n := idxOf t₀ ht₀ v₁
    let u₂ : Fin N'.n := idxOf t₀ ht₀ v₂
    let u₃ : Fin N'.n := idxOf t₀ ht₀ v₃
    let f : Finset (Fin N'.n) := {u₀, u₁, u₂}
    let τ₀ := F₀.1
    let τ₁ := F₀.2.1
    let τ₂ := F₀.2.2.1
    let τ₃ := F₀.2.2.2
    have hSpec₀ := hArrPoset planes₀ 2 1 (hGlue.1 t₀ ht₀)
    obtain ⟨_, _, _, hK4₀, _⟩ := hCombProps t₀ ht₀
    have hP₀ : IsArrFlag4 planes₀ 2 ch₀ F₀ :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF₀).2
    have hτ₀_act : τ₀ ∈ arrActiveVerts planes₀ 2 ch₀ := by
      change F₀.1 ∈ arrActiveVerts (ssbcTetPlanes N Λ t₀) 2 (ssbcTetChambers N Λ t₀)
      rw [← hv₀]; exact (hK4₀ v₀).1
    have hτ₁_act : τ₁ ∈ arrActiveVerts planes₀ 2 ch₀ := by
      change F₀.2.1 ∈ arrActiveVerts (ssbcTetPlanes N Λ t₀) 2 (ssbcTetChambers N Λ t₀)
      rw [← hv₁]; exact (hK4₀ v₁).1
    have hτ₂_act : τ₂ ∈ arrActiveVerts planes₀ 2 ch₀ := by
      change F₀.2.2.1 ∈ arrActiveVerts (ssbcTetPlanes N Λ t₀) 2 (ssbcTetChambers N Λ t₀)
      rw [← hv₂]; exact (hK4₀ v₂).1
    obtain ⟨hCin1, g, hg_sub0, hg_card3, hg_pos, hg_face⟩ :=
      (hCov t₀ ht₀ τ₂ hτ₂_act hP₀.2.2.2.2.2.2.1).2 hb₂_not_open
    
    have hUnique₀ : ∀ F ∈ arrFlags planes₀ 2 ch₀, f ⊆ S' t₀ ht₀ F → F = F₀ := by
      intro F hF hf_sub
      have hPF : IsArrFlag4 planes₀ 2 ch₀ F :=
        ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF).2
      have hSubSign : ({τ₀, τ₁, τ₂} : Finset (ArrSign planes₀.length)) ⊆
          {F.1, F.2.1, F.2.2.1, F.2.2.2} := by
        have h1 := (hSubSPrimeIff t₀ ht₀ v₀ v₁ v₂ F).mp hf_sub
        rwa [hv₀, hv₁, hv₂] at h1
      obtain ⟨he0, he1, he2⟩ := (hRkSub3 (arrRank planes₀)
        τ₀ τ₁ τ₂ F.1 F.2.1 F.2.2.1 F.2.2.2
        hP₀.2.2.2.2.1 hP₀.2.2.2.2.2.1 hP₀.2.2.2.2.2.2.1
        hPF.2.2.2.2.1 hPF.2.2.2.2.2.1 hPF.2.2.2.2.2.2.1 hPF.2.2.2.2.2.2.2.1).mp hSubSign
      let C_in₀ := @Finset.filter _ (fun ν₃ : ArrSign planes₀.length => arrSignLe τ₂ ν₃)
        (Classical.decPred _) ch₀
      have hCin1' : C_in₀.card = 1 := hCin1
      have hτ₃_in : τ₃ ∈ C_in₀ :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hP₀.2.2.2.1, hP₀.2.2.2.2.2.2.2.2.2.2⟩
      have hF3_in : F.2.2.2 ∈ C_in₀ :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨hPF.2.2.2.1, he2 ▸ hPF.2.2.2.2.2.2.2.2.2.2⟩
      obtain ⟨ν_star, hCin_eq⟩ := Finset.card_eq_one.mp hCin1'
      rw [hCin_eq, Finset.mem_singleton] at hτ₃_in hF3_in
      have he3 : τ₃ = F.2.2.2 := hτ₃_in.trans hF3_in.symm
      exact Prod.ext he0.symm (Prod.ext he1.symm (Prod.ext he2.symm he3.symm))
    
    have hz₀_eq : baseV u₀ = zhStdTetEmbed N.n t₀ (arrBary planes₀ 2 τ₀) := by
      dsimp only [u₀]
      rw [hIdxBase t₀ ht₀ v₀, (hK4₀ v₀).2, hv₀]
    have hz₁_eq : baseV u₁ = zhStdTetEmbed N.n t₀ (arrBary planes₀ 2 τ₁) := by
      dsimp only [u₁]
      rw [hIdxBase t₀ ht₀ v₁, (hK4₀ v₁).2, hv₁]
    have hz₂_eq : baseV u₂ = zhStdTetEmbed N.n t₀ (arrBary planes₀ 2 τ₂) := by
      dsimp only [u₂]
      rw [hIdxBase t₀ ht₀ v₂, (hK4₀ v₂).2, hv₂]
    have hz₃_eq : baseV u₃ = zhStdTetEmbed N.n t₀ (arrBary planes₀ 2 τ₃) := by
      dsimp only [u₃]
      rw [hIdxBase t₀ ht₀ v₃, (hK4₀ v₃).2, hv₃]
    have hle02 : arrSignLe τ₀ τ₂ :=
      hSpec₀.2.1 τ₀ τ₁ τ₂ hP₀.2.2.2.2.2.2.2.2.1 hP₀.2.2.2.2.2.2.2.2.2.1
    have hb₀_info := hActBaryInStd t₀ ht₀ τ₀ hτ₀_act
    have hb₁_info := hActBaryInStd t₀ ht₀ τ₁ hτ₁_act
    have hb₂_info := hActBaryInStd t₀ ht₀ τ₂ hτ₂_act
    have hz₀_g : baseV u₀ ∈ zhSimplexCarrier N.n g := by
      rw [hz₀_eq]
      exact hg_face _ (((hSpec₀.2.2.2.2.2.1 τ₀ hP₀.1 τ₂ hP₀.2.2.1).mpr hle02) hb₀_info.2.1)
    have hz₁_g : baseV u₁ ∈ zhSimplexCarrier N.n g := by
      rw [hz₁_eq]
      exact hg_face _ (((hSpec₀.2.2.2.2.2.1 τ₁ hP₀.2.1 τ₂ hP₀.2.2.1).mpr
        hP₀.2.2.2.2.2.2.2.2.2.1) hb₁_info.2.1)
    have hz₂_g : baseV u₂ ∈ zhSimplexCarrier N.n g := by
      rw [hz₂_eq]
      exact hg_face _ hb₂_info.2.1
    have hf_in_g : ∀ u ∈ f, baseV u ∈ zhSimplexCarrier N.n g := by
      intro u hu
      dsimp only [f] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact hz₀_g
      · exact hz₁_g
      · exact hz₂_g
    
    have hg_sub_all : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n) (ht : t ∈ N.tets)
        (F : ArrSign (ssbcTetPlanes N Λ t).length × ArrSign (ssbcTetPlanes N Λ t).length ×
             ArrSign (ssbcTetPlanes N Λ t).length × ArrSign (ssbcTetPlanes N Λ t).length),
        F ∈ arrFlags (ssbcTetPlanes N Λ t) 2 (ssbcTetChambers N Λ t) →
        f ⊆ S' t ht F → g ⊆ zhTetFinset t := by
      intro t ht F hF hf_sub j hj
      have hu₂_in : u₂ ∈ S' t ht F := hf_sub (by dsimp only [f]; simp)
      have hcar := hVertInTetCarrier t ht F hF u₂ hu₂_in
      by_contra hnj
      have hz0 := hcar.2.2 j hnj
      have hp := (hg_pos j).mpr hj
      rw [← hz₂_eq] at hp
      exact absurd hz0 (ne_of_gt hp)
    have hf_sub_F₀ : f ⊆ S' t₀ ht₀ F₀ := by
      rw [hS₀]
      exact hSub3Of4_3 u₀ u₁ u₂ u₃
    
    let L_g := N.tets.filter (fun t => decide (g ⊆ zhTetFinset t))
    have hLg_dich : L_g.length = 1 ∨ L_g.length = 2 :=
      hMan_mult g hg_card3 ⟨t₀, ht₀, hg_sub0⟩
    refine ⟨g, hg_sub0, hg_card3, hg_pos, hf_in_g, ?_⟩
    rcases hLg_dich with hLg1 | hLg2
    · 
      left
      refine ⟨⟨hg_card3, hLg1⟩, ?_⟩
      obtain ⟨t_star, hLg_eq⟩ := List.length_eq_one_iff.mp hLg1
      have ht₀_Lg : t₀ ∈ L_g := List.mem_filter.mpr ⟨ht₀, decide_eq_true hg_sub0⟩
      rw [hLg_eq, List.mem_singleton] at ht₀_Lg
      subst ht₀_Lg
      have hA_eq : A f = {S' t₀ ht₀ F₀} := by
        ext S
        rw [hMemAIff, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨t, ht, F, hF, rfl⟩, hf_sub⟩
          have ht_Lg : t ∈ L_g :=
            List.mem_filter.mpr ⟨ht, decide_eq_true (hg_sub_all t ht F hF hf_sub)⟩
          rw [hLg_eq, List.mem_singleton] at ht_Lg
          subst ht_Lg
          have hht_eq : ht = ht₀ := Subsingleton.elim ht ht₀
          subst hht_eq
          rw [hUnique₀ F hF hf_sub]
        · rintro rfl
          exact ⟨⟨t₀, ht₀, F₀, hF₀, rfl⟩, hf_sub_F₀⟩
      rw [hA_eq, Finset.card_singleton]
    · 
      right
      have hNotBdry : ¬ N.isBdryFace g := by
        rintro ⟨_, h1⟩
        have h1' : L_g.length = 1 := h1
        rw [hLg2] at h1'
        exact absurd h1' (by decide)
      refine ⟨hNotBdry, ?_⟩
      have hLg_card2 : L_g.toFinset.card = 2 := by
        rw [List.toFinset_card_of_nodup (hNodup_N.filter _)]
        exact hLg2
      obtain ⟨t_a, t_b, hne_ab, hLg_fin⟩ := Finset.card_eq_two.mp hLg_card2
      have ht₀_fin : t₀ ∈ L_g.toFinset :=
        List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht₀, decide_eq_true hg_sub0⟩)
      have hExT₁ : ∃ t₁, t₁ ∈ N.tets ∧ t₁ ≠ t₀ ∧ g ⊆ zhTetFinset t₁ ∧
          ∀ t, (t ∈ N.tets ∧ g ⊆ zhTetFinset t) → (t = t₀ ∨ t = t₁) := by
        have hmem_iff : ∀ t, t ∈ L_g.toFinset ↔ (t ∈ N.tets ∧ g ⊆ zhTetFinset t) := by
          intro t
          simp only [L_g, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        have ht₀_ab : t₀ = t_a ∨ t₀ = t_b := by
          rw [hLg_fin] at ht₀_fin
          simpa only [Finset.mem_insert, Finset.mem_singleton] using ht₀_fin
        rcases ht₀_ab with rfl | rfl
        · have htb : t_b ∈ N.tets ∧ g ⊆ zhTetFinset t_b :=
            (hmem_iff t_b).mp (by rw [hLg_fin]; simp)
          refine ⟨t_b, htb.1, hne_ab.symm, htb.2, fun t ht_in => ?_⟩
          have htf := (hmem_iff t).mpr ht_in
          rw [hLg_fin, Finset.mem_insert, Finset.mem_singleton] at htf
          exact htf
        · have hta : t_a ∈ N.tets ∧ g ⊆ zhTetFinset t_a :=
            (hmem_iff t_a).mp (by rw [hLg_fin]; simp)
          refine ⟨t_a, hta.1, hne_ab, hta.2, fun t ht_in => ?_⟩
          have htf := (hmem_iff t).mpr ht_in
          rw [hLg_fin, Finset.mem_insert, Finset.mem_singleton] at htf
          exact htf.symm
      obtain ⟨t₁, ht₁, hne10, hg_sub1, hLg_two⟩ := hExT₁
      
      let planes₁ := ssbcTetPlanes N Λ t₁
      let ch₁ := ssbcTetChambers N Λ t₁
      let K₁ := ssbcTetComb N Λ t₁
      have hSpec₁ := hArrPoset planes₁ 2 1 (hGlue.1 t₁ ht₁)
      obtain ⟨_, _, _, hK4₁, _⟩ := hCombProps t₁ ht₁
      have hg_to_t₁ : ∀ {w : Fin N.n → ℝ},
          w ∈ zhSimplexCarrier N.n g → w ∈ zhSimplexCarrier N.n (zhTetFinset t₁) := by
        intro w hw
        exact ⟨hw.1, hw.2.1, fun j hj => hw.2.2 j (fun hjg => hj (hg_sub1 hjg))⟩
      let z₀ := baseV u₀
      let z₁ := baseV u₁
      let z₂ := baseV u₂
      obtain ⟨hx₀_std, hx₀_emb⟩ := hInvERight t₁ (hMan_card4 t₁ ht₁) z₀ (hg_to_t₁ hz₀_g)
      obtain ⟨hx₁_std, hx₁_emb⟩ := hInvERight t₁ (hMan_card4 t₁ ht₁) z₁ (hg_to_t₁ hz₁_g)
      obtain ⟨hx₂_std, hx₂_emb⟩ := hInvERight t₁ (hMan_card4 t₁ ht₁) z₂ (hg_to_t₁ hz₂_g)
      let x₀ := invE t₁ z₀
      let x₁ := invE t₁ z₁
      let x₂ := invE t₁ z₂
      let σ₀ := arrPtSign planes₁ x₀
      let σ₁ := arrPtSign planes₁ x₁
      let σ₂ := arrPtSign planes₁ x₂
      have hσ₀_rel := hSpec₁.2.2.2.1 x₀ (hStdSubCube x₀ hx₀_std)
      have hσ₁_rel := hSpec₁.2.2.2.1 x₁ (hStdSubCube x₁ hx₁_std)
      have hσ₂_rel := hSpec₁.2.2.2.1 x₂ (hStdSubCube x₂ hx₂_std)
      
      have hTransfer : ∀ {b_a b_b x_a x_b : R3},
          b_a ∈ stdTetSet3 → b_b ∈ stdTetSet3 →
          x_a ∈ stdTetSet3 → x_b ∈ stdTetSet3 →
          zhStdTetEmbed N.n t₀ b_a = zhStdTetEmbed N.n t₁ x_a →
          zhStdTetEmbed N.n t₀ b_b = zhStdTetEmbed N.n t₁ x_b →
          (arrSignLe (arrPtSign planes₀ b_a) (arrPtSign planes₀ b_b) ↔
           arrSignLe (arrPtSign planes₁ x_a) (arrPtSign planes₁ x_b)) := by
        intro b_a b_b x_a x_b hba hbb hxa hxb hea heb
        rw [hGlue.2.2.1 t₀ ht₀ b_a hba b_b hbb, hea, heb,
            ← hGlue.2.2.1 t₁ ht₁ x_a hxa x_b hxb]
      have hb₀_eq_x₀ : zhStdTetEmbed N.n t₀ (arrBary planes₀ 2 τ₀) = zhStdTetEmbed N.n t₁ x₀ :=
        hz₀_eq.symm.trans hx₀_emb.symm
      have hb₁_eq_x₁ : zhStdTetEmbed N.n t₀ (arrBary planes₀ 2 τ₁) = zhStdTetEmbed N.n t₁ x₁ :=
        hz₁_eq.symm.trans hx₁_emb.symm
      have hb₂_eq_x₂ : zhStdTetEmbed N.n t₀ (arrBary planes₀ 2 τ₂) = zhStdTetEmbed N.n t₁ x₂ :=
        hz₂_eq.symm.trans hx₂_emb.symm
      have hle_σ01 : arrSignLe σ₀ σ₁ := by
        have hiff := hTransfer hb₀_info.2.2 hb₁_info.2.2 hx₀_std hx₁_std hb₀_eq_x₀ hb₁_eq_x₁
        rw [hb₀_info.1.2, hb₁_info.1.2] at hiff
        exact hiff.mp hP₀.2.2.2.2.2.2.2.2.1
      have hne_σ01 : σ₀ ≠ σ₁ := by
        intro hEq
        have hle_rev : arrSignLe σ₁ σ₀ := hEq ▸ hSpec₁.1 σ₀
        have hiff := hTransfer hb₁_info.2.2 hb₀_info.2.2 hx₁_std hx₀_std hb₁_eq_x₁ hb₀_eq_x₀
        rw [hb₁_info.1.2, hb₀_info.1.2] at hiff
        have hτ_eq : τ₀ = τ₁ := hSignAntisymm τ₀ τ₁ hP₀.2.2.2.2.2.2.2.2.1 (hiff.mpr hle_rev)
        have hrk0 : arrRank planes₀ τ₀ = 0 := hP₀.2.2.2.2.1
        have hrk1 : arrRank planes₀ τ₁ = 1 := hP₀.2.2.2.2.2.1
        rw [hτ_eq, hrk1] at hrk0
        exact absurd hrk0 (by decide)
      have hle_σ12 : arrSignLe σ₁ σ₂ := by
        have hiff := hTransfer hb₁_info.2.2 hb₂_info.2.2 hx₁_std hx₂_std hb₁_eq_x₁ hb₂_eq_x₂
        rw [hb₁_info.1.2, hb₂_info.1.2] at hiff
        exact hiff.mp hP₀.2.2.2.2.2.2.2.2.2.1
      have hne_σ12 : σ₁ ≠ σ₂ := by
        intro hEq
        have hle_rev : arrSignLe σ₂ σ₁ := hEq ▸ hSpec₁.1 σ₁
        have hiff := hTransfer hb₂_info.2.2 hb₁_info.2.2 hx₂_std hx₁_std hb₂_eq_x₂ hb₁_eq_x₁
        rw [hb₂_info.1.2, hb₁_info.1.2] at hiff
        have hτ_eq : τ₁ = τ₂ := hSignAntisymm τ₁ τ₂ hP₀.2.2.2.2.2.2.2.2.2.1 (hiff.mpr hle_rev)
        have hrk1 : arrRank planes₀ τ₁ = 1 := hP₀.2.2.2.2.2.1
        have hrk2 : arrRank planes₀ τ₂ = 2 := hP₀.2.2.2.2.2.2.1
        rw [hτ_eq, hrk2] at hrk1
        exact absurd hrk1 (by decide)
      have hrk_lt01 : arrRank planes₁ σ₀ < arrRank planes₁ σ₁ :=
        hSpec₁.2.2.2.2.2.2.2.1 σ₀ hσ₀_rel.1 σ₁ hσ₁_rel.1 ⟨hle_σ01, hne_σ01⟩
      have hrk_lt12 : arrRank planes₁ σ₁ < arrRank planes₁ σ₂ :=
        hSpec₁.2.2.2.2.2.2.2.1 σ₁ hσ₁_rel.1 σ₂ hσ₂_rel.1 ⟨hle_σ12, hne_σ12⟩
      
      have hsd₁ : (zhTetFinset t₁ \ g).card = 1 := by
        rw [Finset.card_sdiff_of_subset hg_sub1, hMan_card4 t₁ ht₁, hg_card3]
      obtain ⟨v'_opp, hv'_eq⟩ := Finset.card_eq_one.mp hsd₁
      have hv'_mem : v'_opp ∈ zhTetFinset t₁ \ g := by rw [hv'_eq]; simp
      have hv'_in : v'_opp ∈ zhTetFinset t₁ := (Finset.mem_sdiff.mp hv'_mem).1
      have hv'_not_g : v'_opp ∉ g := (Finset.mem_sdiff.mp hv'_mem).2
      have hx₂_opp0 : zhStdTetEmbed N.n t₁ x₂ v'_opp = 0 := by
        rw [hx₂_emb]; exact hz₂_g.2.2 v'_opp hv'_not_g
      obtain ⟨hp'_mem, hp'_eval⟩ := hZeroCoordPlaneMem t₁ (hMan_card4 t₁ ht₁) v'_opp hv'_in x₂ hx₂_opp0
      obtain ⟨i_opp, hi_opp, hp'_get⟩ := List.mem_iff_getElem.mp hp'_mem
      let idx_opp : Fin planes₁.length := ⟨i_opp, hi_opp⟩
      have hσ₂_one : σ₂ idx_opp = 1 := by
        change arrPtSign planes₁ x₂ idx_opp = 1
        dsimp only [arrPtSign, idx_opp, planes₁]
        rw [hp'_get, hp'_eval]
        simp
      have hrk_σ₂_ne3 : arrRank planes₁ σ₂ ≠ 3 := by
        intro hr3
        exact (hSpec₁.2.2.2.2.2.2.2.2.2.2.2.1 σ₂ hσ₂_rel.1 hr3).1 idx_opp hσ₂_one
      have hrk_σ₂_le3 : arrRank planes₁ σ₂ ≤ 3 :=
        (hSpec₁.2.2.2.2.2.2.1 σ₂ hσ₂_rel.1).1
      obtain ⟨hrk_σ₀, hrk_σ₁, hrk_σ₂⟩ :=
        hNatSqueeze012 _ _ _ hrk_lt01 hrk_lt12 hrk_σ₂_le3 hrk_σ₂_ne3
      
      have hx₂_union : x₂ ∈ ⋃ ν ∈ ch₁, arrClosedFace planes₁ 2 ν := by
        rw [(hGlue.2.1 t₁ ht₁).2.2]; exact hx₂_std
      obtain ⟨σ₃, hσ₃_ch, hx₂_face⟩ := Set.mem_iUnion₂.mp hx₂_union
      have hσ₃_info := (hGlue.2.1 t₁ ht₁).2.1 σ₃ hσ₃_ch
      have hle_σ23 : arrSignLe σ₂ σ₃ :=
        (hSpec₁.2.2.2.2.1 σ₃ hσ₃_info.1 x₂ (hStdSubCube x₂ hx₂_std)).mp hx₂_face
      let F₁ : ArrSign planes₁.length × ArrSign planes₁.length ×
          ArrSign planes₁.length × ArrSign planes₁.length := (σ₀, σ₁, σ₂, σ₃)
      have hF₁ : F₁ ∈ arrFlags planes₁ 2 ch₁ :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _,
          ⟨hσ₀_rel.1, hσ₁_rel.1, hσ₂_rel.1, hσ₃_ch,
           hrk_σ₀, hrk_σ₁, hrk_σ₂, hσ₃_info.2.1, hle_σ01, hle_σ12, hle_σ23⟩⟩
      obtain ⟨w₀, w₁, w₂, w₃, hw₀, hw₁, hw₂, hw₃, _, hS₁, hbw₀, hbw₁, hbw₂, _⟩ :=
        hFlagEnum t₁ ht₁ F₁ hF₁
      have hMatchIdx : ∀ (w : Fin K₁.n) (u : Fin N'.n) (x : R3),
          x ∈ stdTetSet3 →
          zhStdTetEmbed N.n t₁ x = baseV u →
          arrPtSign planes₁ x = ΦOf t₁ w →
          idxOf t₁ ht₁ w = u := by
        intro w u x hx_std hx_emb hx_sgn
        have hw_act : ΦOf t₁ w ∈ arrActiveVerts planes₁ 2 ch₁ := (hK4₁ w).1
        obtain ⟨hw_rel, _, hw_std⟩ := hActBaryInStd t₁ ht₁ (ΦOf t₁ w) hw_act
        have hpos_eq : K₁.pos w = arrBary planes₁ 2 (ΦOf t₁ w) := (hK4₁ w).2
        have hpt_eq : arrPtSign planes₁ (K₁.pos w) = arrPtSign planes₁ x := by
          rw [hpos_eq, hw_rel.2, hx_sgn]
        have hk_std : K₁.pos w ∈ stdTetSet3 := hpos_eq ▸ hw_std
        have hle1 : arrSignLe (zhRefGlobSign ℒ (zhStdTetEmbed N.n t₁ (K₁.pos w)))
            (zhRefGlobSign ℒ (zhStdTetEmbed N.n t₁ x)) :=
          (hGlue.2.2.1 t₁ ht₁ (K₁.pos w) hk_std x hx_std).mp
            (hpt_eq ▸ hSpec₁.1 (arrPtSign planes₁ x))
        have hle2 : arrSignLe (zhRefGlobSign ℒ (zhStdTetEmbed N.n t₁ x))
            (zhRefGlobSign ℒ (zhStdTetEmbed N.n t₁ (K₁.pos w))) :=
          (hGlue.2.2.1 t₁ ht₁ x hx_std (K₁.pos w) hk_std).mp
            (hpt_eq ▸ hSpec₁.1 (arrPtSign planes₁ x))
        have hglob_eq : zhRefGlobSign ℒ (zhStdTetEmbed N.n t₁ (K₁.pos w)) =
            zhRefGlobSign ℒ (baseV u) := by
          rw [← hx_emb]
          exact hSignAntisymm _ _ hle1 hle2
        have hsymm_eq : ((ssbcActiveGlobVerts N Λ).equivFin.symm (idxOf t₁ ht₁ w)).1 =
            ((ssbcActiveGlobVerts N Λ).equivFin.symm u).1 := by
          rw [hGlobSymm (idxOf t₁ ht₁ w), hIdxBase t₁ ht₁ w, hGlobSymm u]
          exact hglob_eq
        exact (ssbcActiveGlobVerts N Λ).equivFin.symm.injective (Subtype.ext hsymm_eq)
      have hidx_w₀ : idxOf t₁ ht₁ w₀ = u₀ := hMatchIdx w₀ u₀ x₀ hx₀_std hx₀_emb hw₀.symm
      have hidx_w₁ : idxOf t₁ ht₁ w₁ = u₁ := hMatchIdx w₁ u₁ x₁ hx₁_std hx₁_emb hw₁.symm
      have hidx_w₂ : idxOf t₁ ht₁ w₂ = u₂ := hMatchIdx w₂ u₂ x₂ hx₂_std hx₂_emb hw₂.symm
      have hf_sub_F₁ : f ⊆ S' t₁ ht₁ F₁ := by
        dsimp only [f]
        rw [hS₁, hidx_w₀, hidx_w₁, hidx_w₂]
        exact hSub3Of4_3 u₀ u₁ u₂ (idxOf t₁ ht₁ w₃)
      
      have hσ₂_act : σ₂ ∈ arrActiveVerts planes₁ 2 ch₁ := by
        change F₁.2.2.1 ∈ arrActiveVerts (ssbcTetPlanes N Λ t₁) 2 (ssbcTetChambers N Λ t₁)
        rw [← hw₂]; exact (hK4₁ w₂).1
      have hb₂_1_not_open : arrBary planes₁ 2 σ₂ ∉ wtOpenTet3 := by
        intro hb_open
        have hpos_opp : 0 < zhStdTetEmbed N.n t₁ (arrBary planes₁ 2 σ₂) v'_opp :=
          hEmbedOpenPos t₁ (hMan_card4 t₁ ht₁) _ hb_open v'_opp hv'_in
        have hz_opp0 : zhStdTetEmbed N.n t₁ (arrBary planes₁ 2 σ₂) v'_opp = 0 := by
          have heq_bv : zhStdTetEmbed N.n t₁ (arrBary planes₁ 2 σ₂) = z₂ := by
            have h1 : baseV (idxOf t₁ ht₁ w₂) = zhStdTetEmbed N.n t₁ (arrBary planes₁ 2 σ₂) := hbw₂
            rw [hidx_w₂] at h1
            exact h1.symm
          rw [heq_bv]
          exact hz₂_g.2.2 v'_opp hv'_not_g
        exact absurd hz_opp0 (ne_of_gt hpos_opp)
      let C_in₁ := @Finset.filter _ (fun ν₃ : ArrSign planes₁.length => arrSignLe σ₂ ν₃)
        (Classical.decPred _) ch₁
      have hCin1_t₁ : C_in₁.card = 1 :=
        ((hCov t₁ ht₁ σ₂ hσ₂_act hrk_σ₂).2 hb₂_1_not_open).1
      have hUnique₁ : ∀ F ∈ arrFlags planes₁ 2 ch₁, f ⊆ S' t₁ ht₁ F → F = F₁ := by
        intro F hF hf_sub
        have hPF : IsArrFlag4 planes₁ 2 ch₁ F :=
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF).2
        have hf_eq_w : f = {idxOf t₁ ht₁ w₀, idxOf t₁ ht₁ w₁, idxOf t₁ ht₁ w₂} := by
          dsimp only [f]
          rw [hidx_w₀, hidx_w₁, hidx_w₂]
        rw [hf_eq_w] at hf_sub
        have hSubSign : ({σ₀, σ₁, σ₂} : Finset (ArrSign planes₁.length)) ⊆
            {F.1, F.2.1, F.2.2.1, F.2.2.2} := by
          have h1 := (hSubSPrimeIff t₁ ht₁ w₀ w₁ w₂ F).mp hf_sub
          rwa [hw₀, hw₁, hw₂] at h1
        obtain ⟨he0, he1, he2⟩ := (hRkSub3 (arrRank planes₁)
          σ₀ σ₁ σ₂ F.1 F.2.1 F.2.2.1 F.2.2.2
          hrk_σ₀ hrk_σ₁ hrk_σ₂
          hPF.2.2.2.2.1 hPF.2.2.2.2.2.1 hPF.2.2.2.2.2.2.1 hPF.2.2.2.2.2.2.2.1).mp hSubSign
        have hσ₃_in : σ₃ ∈ C_in₁ :=
          (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hσ₃_ch, hle_σ23⟩
        have hF3_in : F.2.2.2 ∈ C_in₁ :=
          (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
            ⟨hPF.2.2.2.1, he2 ▸ hPF.2.2.2.2.2.2.2.2.2.2⟩
        obtain ⟨ν_star, hCin_eq⟩ := Finset.card_eq_one.mp hCin1_t₁
        rw [hCin_eq, Finset.mem_singleton] at hσ₃_in hF3_in
        have he3 : σ₃ = F.2.2.2 := hσ₃_in.trans hF3_in.symm
        exact Prod.ext he0.symm (Prod.ext he1.symm (Prod.ext he2.symm he3.symm))
      
      have hne_S01 : S' t₀ ht₀ F₀ ≠ S' t₁ ht₁ F₁ := by
        intro hEqS
        have hu₃_in₀ : u₃ ∈ S' t₀ ht₀ F₀ := by
          rw [hS₀]; dsimp only [u₃]; simp
        have hu₃_in₁ : u₃ ∈ S' t₁ ht₁ F₁ := hEqS ▸ hu₃_in₀
        have hb₃_open : arrBary planes₀ 2 τ₃ ∈ wtOpenTet3 :=
          ((hGlue.2.1 t₀ ht₀).2.1 τ₃ hP₀.2.2.2.1).2.2.1
        have hu₃_pos : ∀ j ∈ zhTetFinset t₀, 0 < baseV u₃ j := by
          rw [hz₃_eq]
          exact hEmbedOpenPos t₀ (hMan_card4 t₀ ht₀) _ hb₃_open
        exact hne10 (hPinTet t₀ ht₀ u₃ hu₃_pos t₁ ht₁ F₁ hF₁ hu₃_in₁)
      have hA_eq : A f = {S' t₀ ht₀ F₀, S' t₁ ht₁ F₁} := by
        ext S
        rw [hMemAIff]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨t, ht, F, hF, rfl⟩, hf_sub⟩
          rcases hLg_two t ⟨ht, hg_sub_all t ht F hF hf_sub⟩ with rfl | rfl
          · have hht_eq : ht = ht₀ := Subsingleton.elim ht ht₀
            subst hht_eq
            left
            rw [hUnique₀ F hF hf_sub]
          · have hht_eq : ht = ht₁ := Subsingleton.elim ht ht₁
            subst hht_eq
            right
            rw [hUnique₁ F hF hf_sub]
        · rintro (rfl | rfl)
          · exact ⟨⟨t₀, ht₀, F₀, hF₀, rfl⟩, hf_sub_F₀⟩
          · exact ⟨⟨t₁, ht₁, F₁, hF₁, rfl⟩, hf_sub_F₁⟩
      rw [hA_eq, Finset.card_pair hne_S01]
  
  have hMasterClass : ∀ f : Finset (Fin N'.n),
      f.card = 3 → (∃ t' ∈ N'.tets, f ⊆ zhTetFinset t') →
      ((A f).card = 1 ∧
        ∃ g : Finset (Fin N.n), N.isBdryFace g ∧
          ∀ u ∈ f, baseV u ∈ zhSimplexCarrier N.n g) ∨
      (A f).card = 2 := by
    intro f hf3 ⟨t', ht', hf_sub'⟩
    have hMemS : zhTetFinset t' ∈ L_sets.toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨t', ht', rfl⟩)
    obtain ⟨t₀, ht₀, F₀, hF₀, hTet_eq⟩ := (hMemLSetsIff (zhTetFinset t')).mp hMemS
    rw [hTet_eq] at hf_sub'
    let planes₀ := ssbcTetPlanes N Λ t₀
    let ch₀ := ssbcTetChambers N Λ t₀
    have hSpec₀ := hArrPoset planes₀ 2 1 (hGlue.1 t₀ ht₀)
    obtain ⟨_, _, _, hK4₀, _⟩ := hCombProps t₀ ht₀
    have hP₀ : IsArrFlag4 planes₀ 2 ch₀ F₀ :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF₀).2
    obtain ⟨v₀, v₁, v₂, v₃, hv₀, hv₁, hv₂, hv₃, hsloc₀, hS₀, hbv₀, hbv₁, hbv₂, hbv₃⟩ :=
      hFlagEnum t₀ ht₀ F₀ hF₀
    obtain ⟨_, _, hCard_S₀, _⟩ := hSLocImgAndCard t₀ ht₀ F₀ hF₀
    have hb₃_open : arrBary planes₀ 2 F₀.2.2.2 ∈ wtOpenTet3 :=
      ((hGlue.2.1 t₀ ht₀).2.1 F₀.2.2.2 hP₀.2.2.2.1).2.2.1
    have hu₃_pos : ∀ j ∈ zhTetFinset t₀, 0 < baseV (idxOf t₀ ht₀ v₃) j := by
      rw [hbv₃]
      exact hEmbedOpenPos t₀ (hMan_card4 t₀ ht₀) _ hb₃_open
    have hCases := hSub3Cases (idxOf t₀ ht₀ v₀) (idxOf t₀ ht₀ v₁)
      (idxOf t₀ ht₀ v₂) (idxOf t₀ ht₀ v₃) f
      (hS₀ ▸ hCard_S₀) hf3 (hS₀ ▸ hf_sub')
    rcases hCases with rfl | rfl | rfl | rfl
    · 
      right
      refine hCountTwoIntra t₀ ht₀ _ (arrVerts0 planes₀ 2 F₀.2.1)
        (fun ν => (ν, F₀.2.1, F₀.2.2.1, F₀.2.2.2)) ?_ ?_ ?_ ?_ ?_
      · intro t ht F hF hsub
        exact hPinTet t₀ ht₀ (idxOf t₀ ht₀ v₃) hu₃_pos t ht F hF (hsub (by simp))
      · exact hSpec₀.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 F₀.2.1 hP₀.2.1 hP₀.2.2.2.2.2.1
      · intro a b hEq; exact congrArg Prod.fst hEq
      · intro ν hν
        obtain ⟨hν_real, hν_rk, hν_le⟩ :=
          (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hν
        refine ⟨(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _,
            ⟨hν_real, hP₀.2.1, hP₀.2.2.1, hP₀.2.2.2.1,
             hν_rk, hP₀.2.2.2.2.2.1, hP₀.2.2.2.2.2.2.1, hP₀.2.2.2.2.2.2.2.1,
             hν_le, hP₀.2.2.2.2.2.2.2.2.2.1, hP₀.2.2.2.2.2.2.2.2.2.2⟩⟩, ?_⟩
        rw [hSubSPrimeIff t₀ ht₀ v₁ v₂ v₃, hv₁, hv₂, hv₃]
        exact hSub3Of4_0 ν F₀.2.1 F₀.2.2.1 F₀.2.2.2
      · intro F hF hsub
        have hPF : IsArrFlag4 planes₀ 2 ch₀ F :=
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF).2
        have hSubSign := (hSubSPrimeIff t₀ ht₀ v₁ v₂ v₃ F).mp hsub
        rw [hv₁, hv₂, hv₃] at hSubSign
        obtain ⟨he1, he2, he3⟩ := (hRkSub0 (arrRank planes₀)
          F₀.2.1 F₀.2.2.1 F₀.2.2.2 F.1 F.2.1 F.2.2.1 F.2.2.2
          hP₀.2.2.2.2.2.1 hP₀.2.2.2.2.2.2.1 hP₀.2.2.2.2.2.2.2.1
          hPF.2.2.2.2.1 hPF.2.2.2.2.2.1 hPF.2.2.2.2.2.2.1 hPF.2.2.2.2.2.2.2.1).mp hSubSign
        refine ⟨F.1, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨hPF.1, hPF.2.2.2.2.1, he1 ▸ hPF.2.2.2.2.2.2.2.2.1⟩, ?_⟩
        exact Prod.ext rfl (Prod.ext he1.symm (Prod.ext he2.symm he3.symm))
    · 
      right
      let D₁ := @Finset.filter _ (fun ν₁ : ArrSign planes₀.length =>
        arrRank planes₀ ν₁ = 1 ∧ arrSignLe F₀.1 ν₁ ∧ arrSignLe ν₁ F₀.2.2.1)
        (Classical.decPred _) (arrRealizable planes₀ 2)
      have hle02 : arrSignLe F₀.1 F₀.2.2.1 :=
        hSpec₀.2.1 F₀.1 F₀.2.1 F₀.2.2.1 hP₀.2.2.2.2.2.2.2.2.1 hP₀.2.2.2.2.2.2.2.2.2.1
      refine hCountTwoIntra t₀ ht₀ _ D₁
        (fun ν => (F₀.1, ν, F₀.2.2.1, F₀.2.2.2)) ?_ ?_ ?_ ?_ ?_
      · intro t ht F hF hsub
        exact hPinTet t₀ ht₀ (idxOf t₀ ht₀ v₃) hu₃_pos t ht F hF (hsub (by simp))
      · exact hSpec₀.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 F₀.1 hP₀.1 F₀.2.2.1 hP₀.2.2.1
          hP₀.2.2.2.2.1 hP₀.2.2.2.2.2.2.1 hle02
      · intro a b hEq; exact congrArg (fun p => p.2.1) hEq
      · intro ν hν
        obtain ⟨hν_real, hν_rk, hle0ν, hleν2⟩ :=
          (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hν
        refine ⟨(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _,
            ⟨hP₀.1, hν_real, hP₀.2.2.1, hP₀.2.2.2.1,
             hP₀.2.2.2.2.1, hν_rk, hP₀.2.2.2.2.2.2.1, hP₀.2.2.2.2.2.2.2.1,
             hle0ν, hleν2, hP₀.2.2.2.2.2.2.2.2.2.2⟩⟩, ?_⟩
        rw [hSubSPrimeIff t₀ ht₀ v₀ v₂ v₃, hv₀, hv₂, hv₃]
        exact hSub3Of4_1 F₀.1 ν F₀.2.2.1 F₀.2.2.2
      · intro F hF hsub
        have hPF : IsArrFlag4 planes₀ 2 ch₀ F :=
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF).2
        have hSubSign := (hSubSPrimeIff t₀ ht₀ v₀ v₂ v₃ F).mp hsub
        rw [hv₀, hv₂, hv₃] at hSubSign
        obtain ⟨he0, he2, he3⟩ := (hRkSub1 (arrRank planes₀)
          F₀.1 F₀.2.2.1 F₀.2.2.2 F.1 F.2.1 F.2.2.1 F.2.2.2
          hP₀.2.2.2.2.1 hP₀.2.2.2.2.2.2.1 hP₀.2.2.2.2.2.2.2.1
          hPF.2.2.2.2.1 hPF.2.2.2.2.2.1 hPF.2.2.2.2.2.2.1 hPF.2.2.2.2.2.2.2.1).mp hSubSign
        refine ⟨F.2.1, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨hPF.2.1, hPF.2.2.2.2.2.1, he0 ▸ hPF.2.2.2.2.2.2.2.2.1,
           he2 ▸ hPF.2.2.2.2.2.2.2.2.2.1⟩, ?_⟩
        exact Prod.ext he0.symm (Prod.ext rfl (Prod.ext he2.symm he3.symm))
    · 
      right
      let D₂ := @Finset.filter _ (fun ν₂ : ArrSign planes₀.length =>
        arrRank planes₀ ν₂ = 2 ∧ arrSignLe F₀.2.1 ν₂ ∧ arrSignLe ν₂ F₀.2.2.2)
        (Classical.decPred _) (arrRealizable planes₀ 2)
      have hτ₃_real : F₀.2.2.2 ∈ arrRealizable planes₀ 2 :=
        ((hGlue.2.1 t₀ ht₀).2.1 F₀.2.2.2 hP₀.2.2.2.1).1
      have hle13 : arrSignLe F₀.2.1 F₀.2.2.2 :=
        hSpec₀.2.1 F₀.2.1 F₀.2.2.1 F₀.2.2.2 hP₀.2.2.2.2.2.2.2.2.2.1 hP₀.2.2.2.2.2.2.2.2.2.2
      refine hCountTwoIntra t₀ ht₀ _ D₂
        (fun ν => (F₀.1, F₀.2.1, ν, F₀.2.2.2)) ?_ ?_ ?_ ?_ ?_
      · intro t ht F hF hsub
        exact hPinTet t₀ ht₀ (idxOf t₀ ht₀ v₃) hu₃_pos t ht F hF (hsub (by simp))
      · exact hSpec₀.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 F₀.2.1 hP₀.2.1 F₀.2.2.2 hτ₃_real
          hP₀.2.2.2.2.2.1 hP₀.2.2.2.2.2.2.2.1 hle13
      · intro a b hEq; exact congrArg (fun p => p.2.2.1) hEq
      · intro ν hν
        obtain ⟨hν_real, hν_rk, hle1ν, hleν3⟩ :=
          (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hν
        refine ⟨(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _,
            ⟨hP₀.1, hP₀.2.1, hν_real, hP₀.2.2.2.1,
             hP₀.2.2.2.2.1, hP₀.2.2.2.2.2.1, hν_rk, hP₀.2.2.2.2.2.2.2.1,
             hP₀.2.2.2.2.2.2.2.2.1, hle1ν, hleν3⟩⟩, ?_⟩
        rw [hSubSPrimeIff t₀ ht₀ v₀ v₁ v₃, hv₀, hv₁, hv₃]
        exact hSub3Of4_2 F₀.1 F₀.2.1 ν F₀.2.2.2
      · intro F hF hsub
        have hPF : IsArrFlag4 planes₀ 2 ch₀ F :=
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF).2
        have hSubSign := (hSubSPrimeIff t₀ ht₀ v₀ v₁ v₃ F).mp hsub
        rw [hv₀, hv₁, hv₃] at hSubSign
        obtain ⟨he0, he1, he3⟩ := (hRkSub2 (arrRank planes₀)
          F₀.1 F₀.2.1 F₀.2.2.2 F.1 F.2.1 F.2.2.1 F.2.2.2
          hP₀.2.2.2.2.1 hP₀.2.2.2.2.2.1 hP₀.2.2.2.2.2.2.2.1
          hPF.2.2.2.2.1 hPF.2.2.2.2.2.1 hPF.2.2.2.2.2.2.1 hPF.2.2.2.2.2.2.2.1).mp hSubSign
        refine ⟨F.2.2.1, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨hPF.2.2.1, hPF.2.2.2.2.2.2.1, he1 ▸ hPF.2.2.2.2.2.2.2.2.2.1,
           he3 ▸ hPF.2.2.2.2.2.2.2.2.2.2⟩, ?_⟩
        exact Prod.ext he0.symm (Prod.ext he1.symm (Prod.ext rfl he3.symm))
    · 
      by_cases hb₂_open : arrBary planes₀ 2 F₀.2.2.1 ∈ wtOpenTet3
      · 
        right
        have hτ₂_act : F₀.2.2.1 ∈ arrActiveVerts planes₀ 2 ch₀ := by
          change F₀.2.2.1 ∈ arrActiveVerts (ssbcTetPlanes N Λ t₀) 2 (ssbcTetChambers N Λ t₀)
          rw [← hv₂]; exact (hK4₀ v₂).1
        obtain ⟨hCin2, hPos_b₂⟩ :=
          (hCov t₀ ht₀ F₀.2.2.1 hτ₂_act hP₀.2.2.2.2.2.2.1).1 hb₂_open
        have hu₂_pos : ∀ j ∈ zhTetFinset t₀, 0 < baseV (idxOf t₀ ht₀ v₂) j := by
          intro j hj
          rw [hbv₂]
          exact (hPos_b₂ j).mpr hj
        let C_in := @Finset.filter _ (fun ν₃ : ArrSign planes₀.length => arrSignLe F₀.2.2.1 ν₃)
          (Classical.decPred _) ch₀
        refine hCountTwoIntra t₀ ht₀ _ C_in
          (fun ν => (F₀.1, F₀.2.1, F₀.2.2.1, ν)) ?_ hCin2 ?_ ?_ ?_
        · intro t ht F hF hsub
          exact hPinTet t₀ ht₀ (idxOf t₀ ht₀ v₂) hu₂_pos t ht F hF (hsub (by simp))
        · intro a b hEq; exact congrArg (fun p => p.2.2.2) hEq
        · intro ν hν
          obtain ⟨hν_ch, hle2ν⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hν
          have hν_rk3 : arrRank planes₀ ν = 3 := ((hGlue.2.1 t₀ ht₀).2.1 ν hν_ch).2.1
          refine ⟨(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _,
              ⟨hP₀.1, hP₀.2.1, hP₀.2.2.1, hν_ch,
               hP₀.2.2.2.2.1, hP₀.2.2.2.2.2.1, hP₀.2.2.2.2.2.2.1, hν_rk3,
               hP₀.2.2.2.2.2.2.2.2.1, hP₀.2.2.2.2.2.2.2.2.2.1, hle2ν⟩⟩, ?_⟩
          rw [hSubSPrimeIff t₀ ht₀ v₀ v₁ v₂, hv₀, hv₁, hv₂]
          exact hSub3Of4_3 F₀.1 F₀.2.1 F₀.2.2.1 ν
        · intro F hF hsub
          have hPF : IsArrFlag4 planes₀ 2 ch₀ F :=
            ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF).2
          have hSubSign := (hSubSPrimeIff t₀ ht₀ v₀ v₁ v₂ F).mp hsub
          rw [hv₀, hv₁, hv₂] at hSubSign
          obtain ⟨he0, he1, he2⟩ := (hRkSub3 (arrRank planes₀)
            F₀.1 F₀.2.1 F₀.2.2.1 F.1 F.2.1 F.2.2.1 F.2.2.2
            hP₀.2.2.2.2.1 hP₀.2.2.2.2.2.1 hP₀.2.2.2.2.2.2.1
            hPF.2.2.2.2.1 hPF.2.2.2.2.2.1 hPF.2.2.2.2.2.2.1 hPF.2.2.2.2.2.2.2.1).mp hSubSign
          refine ⟨F.2.2.2, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
            ⟨hPF.2.2.2.1, he2 ▸ hPF.2.2.2.2.2.2.2.2.2.2⟩, ?_⟩
          exact Prod.ext he0.symm (Prod.ext he1.symm (Prod.ext he2.symm rfl))
      · 
        obtain ⟨g, _, _, _, hf_in_g, hDich⟩ :=
          hCase3 t₀ ht₀ F₀ hF₀ v₀ v₁ v₂ v₃ hv₀ hv₁ hv₂ hv₃ hsloc₀ hS₀ hb₂_open
        rcases hDich with ⟨hg_bdry, hCard1⟩ | ⟨_, hCard2⟩
        · exact Or.inl ⟨hCard1, g, hg_bdry, hf_in_g⟩
        · exact Or.inr hCard2
  
  refine ⟨?_, ?_, ?_⟩
  · 
    intro f hf3 hex
    rw [hFilterLenEqCard f]
    rcases hMasterClass f hf3 hex with ⟨h1, _⟩ | h2
    · exact Or.inl h1
    · exact Or.inr h2
  · 
    intro f ⟨hf3, hLen1⟩
    change (N'.tets.filter (fun t' => decide (f ⊆ zhTetFinset t'))).length = 1 at hLen1
    have hPosLen : 0 < (N'.tets.filter (fun t' => decide (f ⊆ zhTetFinset t'))).length := by
      rw [hLen1]; exact Nat.zero_lt_one
    obtain ⟨t', ht'_flt⟩ := List.length_pos_iff_exists_mem.mp hPosLen
    obtain ⟨ht', hf_sub⟩ := List.mem_filter.mp ht'_flt
    have hCard1 : (A f).card = 1 := by rwa [← hFilterLenEqCard f]
    rcases hMasterClass f hf3 ⟨t', ht', of_decide_eq_true hf_sub⟩ with ⟨_, g, hg⟩ | h2
    · exact ⟨g, hg⟩
    · rw [hCard1] at h2; exact absurd h2 (by decide)
  · 
    intro t₀ ht₀ g hg_bdry hg_sub0
    dsimp only
    let planes₀ := ssbcTetPlanes N Λ t₀
    let ch₀ := ssbcTetChambers N Λ t₀
    intro f_loc hf_loc3 ⟨τ₀, hτ₀_act, τ₁, hτ₁_act, τ₂, hτ₂_act,
      hrk0, hrk1, hrk2, hle01, hle12, hf_img, hz₂_g⟩
    change f_loc.image (ΦOf t₀) = {τ₀, τ₁, τ₂} at hf_img
    change N'.isBdryFace (f_loc.image (idxOf t₀ ht₀))
    obtain ⟨hK1₀, hΦ₀_inj, _, _, _⟩ := hCombProps t₀ ht₀
    obtain ⟨hτ₀_real, _⟩ := (hK1₀ τ₀).mp hτ₀_act
    obtain ⟨hτ₁_real, _⟩ := (hK1₀ τ₁).mp hτ₁_act
    obtain ⟨hτ₂_real, τ₃, hτ₃_ch, hle23⟩ := (hK1₀ τ₂).mp hτ₂_act
    have hτ₃_rk : arrRank planes₀ τ₃ = 3 := ((hGlue.2.1 t₀ ht₀).2.1 τ₃ hτ₃_ch).2.1
    let F₀ : ArrSign planes₀.length × ArrSign planes₀.length ×
        ArrSign planes₀.length × ArrSign planes₀.length := (τ₀, τ₁, τ₂, τ₃)
    have hF₀ : F₀ ∈ arrFlags planes₀ 2 ch₀ :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _,
        ⟨hτ₀_real, hτ₁_real, hτ₂_real, hτ₃_ch,
         hrk0, hrk1, hrk2, hτ₃_rk, hle01, hle12, hle23⟩⟩
    obtain ⟨v₀, v₁, v₂, v₃, hv₀, hv₁, hv₂, hv₃, hsloc₀, hS₀, _, _, _, _⟩ :=
      hFlagEnum t₀ ht₀ F₀ hF₀
    have hfloc_eq : f_loc = {v₀, v₁, v₂} := by
      apply Finset.image_injective hΦ₀_inj
      rw [hf_img]
      simp only [Finset.image_insert, Finset.image_singleton, hv₀, hv₁, hv₂]
      rfl
    have hf_img_eq : f_loc.image (idxOf t₀ ht₀) =
        {idxOf t₀ ht₀ v₀, idxOf t₀ ht₀ v₁, idxOf t₀ ht₀ v₂} := by
      rw [hfloc_eq]
      simp only [Finset.image_insert, Finset.image_singleton]
    have hf_card3 : (f_loc.image (idxOf t₀ ht₀)).card = 3 := by
      rw [Finset.card_image_of_injective _ (hIdxInj t₀ ht₀), hf_loc3]
    
    have hsd₀ : (zhTetFinset t₀ \ g).card = 1 := by
      rw [Finset.card_sdiff_of_subset hg_sub0, hMan_card4 t₀ ht₀, hg_bdry.1]
    obtain ⟨v_opp, hv_opp_eq⟩ := Finset.card_eq_one.mp hsd₀
    have hv_opp_mem : v_opp ∈ zhTetFinset t₀ \ g := by rw [hv_opp_eq]; simp
    have hv_opp_in : v_opp ∈ zhTetFinset t₀ := (Finset.mem_sdiff.mp hv_opp_mem).1
    have hv_opp_not_g : v_opp ∉ g := (Finset.mem_sdiff.mp hv_opp_mem).2
    have hb₂_not_open : arrBary planes₀ 2 F₀.2.2.1 ∉ wtOpenTet3 := by
      intro hb_open
      have hpos : 0 < zhStdTetEmbed N.n t₀ (arrBary planes₀ 2 τ₂) v_opp :=
        hEmbedOpenPos t₀ (hMan_card4 t₀ ht₀) _ hb_open v_opp hv_opp_in
      have hz0 : zhStdTetEmbed N.n t₀ (arrBary planes₀ 2 τ₂) v_opp = 0 :=
        hz₂_g.2.2 v_opp hv_opp_not_g
      exact absurd hz0 (ne_of_gt hpos)
    obtain ⟨g', _, hg'_card3, hg'_pos, _, hDich⟩ :=
      hCase3 t₀ ht₀ F₀ hF₀ v₀ v₁ v₂ v₃ hv₀ hv₁ hv₂ hv₃ hsloc₀ hS₀ hb₂_not_open
    have hg'_sub_g : g' ⊆ g := by
      intro j hj'
      have hp : 0 < zhStdTetEmbed N.n t₀ (arrBary planes₀ 2 τ₂) j := (hg'_pos j).mpr hj'
      by_contra hnj
      exact absurd (hz₂_g.2.2 j hnj) (ne_of_gt hp)
    have hg'_eq_g : g' = g :=
      Finset.eq_of_subset_of_card_le hg'_sub_g (by rw [hg_bdry.1, hg'_card3])
    rw [hg'_eq_g] at hDich
    rcases hDich with ⟨_, hCard1⟩ | ⟨hNotBdry, _⟩
    · refine ⟨hf_card3, ?_⟩
      change (N'.tets.filter (fun t' =>
        decide (f_loc.image (idxOf t₀ ht₀) ⊆ zhTetFinset t'))).length = 1
      rw [hFilterLenEqCard, hf_img_eq]
      exact hCard1
    · exact False.elim (hNotBdry hg_bdry)


theorem ssbc_arr_bdry_carrier_eq : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (N : ZHCombMan3) (Λ : List (Fin N.n → ℝ)),
      IsZHOrientablePLMan3 N →
      SSBCRefLocalGlueSpec N Λ →
      SSBCRefBdryFaceBridgeSpec N Λ →
      (ssbcRefProj N Λ) '' (ssbcRefMan3 N Λ).bdryCarrier = N.bdryCarrier :=
by
  
  have hLinSimplexMap :
      ∀ {m n : ℕ} (B : Fin m → (Fin n → ℝ)) (f : Finset (Fin m)) (g : Finset (Fin n))
        (w : Fin m → ℝ),
        (∀ u ∈ f, B u ∈ zhSimplexCarrier n g) →
        w ∈ zhSimplexCarrier m f →
        (∑ u : Fin m, w u • B u) ∈ zhSimplexCarrier n g := by
    intro m n B f g w hB ⟨hw0, hw1, hws⟩
    have hEval : ∀ j : Fin n, (∑ u : Fin m, w u • B u) j = ∑ u ∈ f, w u * B u j := by
      intro j
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      exact (Finset.sum_subset (Finset.subset_univ f) (fun u _ hu => by
        rw [hws u hu, zero_mul])).symm
    refine ⟨?_, ?_, ?_⟩
    · intro j
      rw [hEval j]
      exact Finset.sum_nonneg (fun u hu => mul_nonneg (hw0 u) ((hB u hu).1 j))
    · simp_rw [hEval]
      rw [Finset.sum_comm]
      have hInner : ∀ u ∈ f, ∑ j : Fin n, w u * B u j = w u := by
        intro u hu
        rw [← Finset.mul_sum, (hB u hu).2.1, mul_one]
      rw [Finset.sum_congr rfl hInner]
      rw [Finset.sum_subset (Finset.subset_univ f) (fun u _ hu => hws u hu)]
      exact hw1
    · intro j hj
      rw [hEval j]
      exact Finset.sum_eq_zero (fun u hu => by rw [(hB u hu).2.2 j hj, mul_zero])
  have hPushBarySimp :
      ∀ {m₁ m₂ : ℕ} (φ : Fin m₁ → Fin m₂) (f_loc : Finset (Fin m₁)) (w_loc : Fin m₁ → ℝ),
        w_loc ∈ simplexCarrier m₁ f_loc →
        pushBary φ w_loc ∈ zhSimplexCarrier m₂ (f_loc.image φ) := by
    intro m₁ m₂ φ f_loc w_loc ⟨hw0, hw1, hws⟩
    refine ⟨?_, ?_, ?_⟩
    · intro u
      exact Finset.sum_nonneg (fun v _ => hw0 v)
    · dsimp only [pushBary]
      rw [Finset.sum_fiberwise Finset.univ φ w_loc]
      exact hw1
    · intro u hu
      dsimp only [pushBary]
      refine Finset.sum_eq_zero (fun v hv => ?_)
      have hφ : φ v = u := (Finset.mem_filter.mp hv).2
      have hv_not : v ∉ f_loc := fun hv_in =>
        hu (hφ ▸ Finset.mem_image_of_mem φ hv_in)
      exact hws v hv_not
  have hPushBaryLin :
      ∀ {m₁ m₂ n : ℕ} (φ : Fin m₁ → Fin m₂) (B : Fin m₂ → (Fin n → ℝ)) (w_loc : Fin m₁ → ℝ),
        ∑ u : Fin m₂, (pushBary φ w_loc u) • B u = ∑ v : Fin m₁, w_loc v • B (φ v) := by
    intro m₁ m₂ n φ B w_loc
    have hTerm : ∀ u : Fin m₂,
        (pushBary φ w_loc u) • B u =
          ∑ v ∈ Finset.univ.filter (fun v => φ v = u), w_loc v • B (φ v) := by
      intro u
      dsimp only [pushBary]
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      rw [(Finset.mem_filter.mp hv).2]
    simp_rw [hTerm]
    exact Finset.sum_fiberwise Finset.univ φ (fun v => w_loc v • B (φ v))
  have hCompSimp : ∀ (m : ℕ) (s : Finset (Fin m)), IsCompact (zhSimplexCarrier m s) := by
    intro m s
    have hEq : zhSimplexCarrier m s =
        ({w : Fin m → ℝ | ∀ i : Fin m, 0 ≤ w i} ∩
         ({w : Fin m → ℝ | ∑ i : Fin m, w i = 1} ∩
          {w : Fin m → ℝ | ∀ i : Fin m, i ∉ s → w i = 0})) := by
      ext w
      simp only [zhSimplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff]
    have hCl1 : IsClosed {w : Fin m → ℝ | ∀ i : Fin m, 0 ≤ w i} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
    have hCl2 : IsClosed {w : Fin m → ℝ | ∑ i : Fin m, w i = 1} :=
      isClosed_eq (continuous_finsetSum Finset.univ (fun i _ => continuous_apply i))
        continuous_const
    have hCl3 : IsClosed {w : Fin m → ℝ | ∀ i : Fin m, i ∉ s → w i = 0} := by
      have hRew : {w : Fin m → ℝ | ∀ i : Fin m, i ∉ s → w i = 0} =
          ⋂ i : Fin m, (if i ∈ s then Set.univ else {w : Fin m → ℝ | w i = 0}) := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        refine ⟨fun h i => ?_, fun h i hi => ?_⟩
        · by_cases hi : i ∈ s <;> simp [hi, h i]
        · have hi' := h i; simp [hi] at hi'; exact hi'
      rw [hRew]
      refine isClosed_iInter (fun i => ?_)
      split_ifs
      · exact isClosed_univ
      · exact isClosed_eq (continuous_apply i) continuous_const
    have hClosed : IsClosed (zhSimplexCarrier m s) := by
      rw [hEq]
      exact hCl1.inter (hCl2.inter hCl3)
    let K_cube : Set (Fin m → ℝ) := Set.univ.pi (fun _ : Fin m => Set.Icc (0 : ℝ) 1)
    have hCompCube : IsCompact K_cube := isCompact_univ_pi (fun _ => isCompact_Icc)
    refine IsCompact.of_isClosed_subset hCompCube hClosed ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    calc w i ≤ ∑ k : Fin m, w k :=
          Finset.single_le_sum (fun k _ => hw.1 k) (Finset.mem_univ i)
      _ = 1 := hw.2.1
  have hClosedLinBdry :
      ∀ (K : ZHCombMan3) {n : ℕ} (L : (Fin K.n → ℝ) →ₗ[ℝ] (Fin n → ℝ)),
         IsClosed (L '' K.bdryCarrier) := by
    intro K n L
    let B_faces : Finset (Finset (Fin K.n)) :=
      @Finset.filter (Finset (Fin K.n)) K.isBdryFace (Classical.decPred _) Finset.univ
    have hBdryEq : K.bdryCarrier = ⋃ f ∈ B_faces, zhSimplexCarrier K.n f := by
      ext w
      simp only [ZHCombMan3.bdryCarrier, Set.mem_ofPred_eq, Set.mem_iUnion, B_faces,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨f, hf, hw⟩ => ⟨f, hf, hw⟩, fun ⟨f, hf, hw⟩ => ⟨f, hf, hw⟩⟩
    have hCompK : IsCompact K.bdryCarrier := by
      rw [hBdryEq]
      exact B_faces.isCompact_biUnion (fun f _ => hCompSimp K.n f)
    exact (hCompK.image L.continuous_of_finiteDimensional).isClosed

  
  have hAvoidLines :
      ∀ (L : List (ℝ × ℝ)) (a b : ℝ), a < b →
        ∃ t ∈ Set.Ioo a b, ∀ p ∈ L, p.1 ≠ 0 → p.1 * t + p.2 ≠ 0 := by
    intro L
    induction L with
    | nil =>
      intro a b hab
      exact ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, by intro p hp; nomatch hp⟩
    | cons p tl ih =>
      intro a b hab
      by_cases hp0 : p.1 = 0
      · obtain ⟨t, ht, htl⟩ := ih a b hab
        refine ⟨t, ht, ?_⟩
        intro q hq hq0
        rcases List.mem_cons.mp hq with hqp | hq_tl
        · subst hqp; exact absurd hp0 hq0
        · exact htl q hq_tl hq0
      · have hsq : 0 < p.1 ^ 2 := sq_pos_of_ne_zero hp0
        let m : ℝ := (a + b) / 2
        by_cases hqm : 0 ≤ p.1 * (p.1 * m + p.2)
        · obtain ⟨t, ⟨htm, htb⟩, htl⟩ := ih m b (by dsimp [m]; linarith)
          refine ⟨t, ⟨by dsimp [m] at htm; linarith, htb⟩, ?_⟩
          intro q hq hq0
          rcases List.mem_cons.mp hq with hqp | hq_tl
          · subst hqp
            intro hzero
            have hprod_pos : 0 < q.1 * (q.1 * t + q.2) := by
              have hident : q.1 * (q.1 * t + q.2) =
                  q.1 * (q.1 * m + q.2) + q.1 ^ 2 * (t - m) := by ring
              have hdiff : 0 < q.1 ^ 2 * (t - m) := mul_pos hsq (by linarith)
              linarith
            rw [hzero, mul_zero] at hprod_pos
            exact lt_irrefl 0 hprod_pos
          · exact htl q hq_tl hq0
        · obtain ⟨t, ⟨hta, htm⟩, htl⟩ := ih a m (by dsimp [m]; linarith)
          refine ⟨t, ⟨hta, by dsimp [m] at htm; linarith⟩, ?_⟩
          intro q hq hq0
          rcases List.mem_cons.mp hq with hqp | hq_tl
          · subst hqp
            intro hzero
            have hprod_neg : q.1 * (q.1 * t + q.2) < 0 := by
              have hident : q.1 * (q.1 * t + q.2) =
                  q.1 * (q.1 * m + q.2) - q.1 ^ 2 * (m - t) := by ring
              have hdiff : 0 < q.1 ^ 2 * (m - t) := mul_pos hsq (by linarith)
              linarith
            rw [hzero, mul_zero] at hprod_neg
            exact lt_irrefl 0 hprod_neg
          · exact htl q hq_tl hq0
  have hStdCube : ∀ u ∈ stdTetSet3, u ∈ closedCube3 2 := by
    rintro u ⟨hu0, hu1, hu2, hus⟩ i
    fin_cases i
    · change |u 0| ≤ 2; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · change |u 1| ≤ 2; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · change |u 2| ≤ 2; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hStdEmbedVal :
      ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) (u : R3) (j : Fin n),
        zhStdTetEmbed n t u j =
          (1 - u 0 - u 1 - u 2) * (if j = t.1 then (1 : ℝ) else 0) +
          u 0 * (if j = t.2.1 then (1 : ℝ) else 0) +
          u 1 * (if j = t.2.2.1 then (1 : ℝ) else 0) +
          u 2 * (if j = t.2.2.2 then (1 : ℝ) else 0) := by
    intro n t u j
    dsimp only [zhStdTetEmbed, zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have l0 : (![1 - u 0 - u 1 - u 2, u 0, u 1, u 2] : Fin 4 → ℝ) 0 = 1 - u 0 - u 1 - u 2 := rfl
    have l1 : (![1 - u 0 - u 1 - u 2, u 0, u 1, u 2] : Fin 4 → ℝ) 1 = u 0 := rfl
    have l2 : (![1 - u 0 - u 1 - u 2, u 0, u 1, u 2] : Fin 4 → ℝ) 2 = u 1 := rfl
    have l3 : (![1 - u 0 - u 1 - u 2, u 0, u 1, u 2] : Fin 4 → ℝ) 3 = u 2 := rfl
    rw [l0, l1, l2, l3]
    simp only [Pi.single_apply]
  have hStdEmbedSimp :
      ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) {u : R3},
        u ∈ stdTetSet3 → zhStdTetEmbed n t u ∈ zhSimplexCarrier n (zhTetFinset t) := by
    intro n t u ⟨hu0, hu1, hu2, hus⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j
      rw [hStdEmbedVal]
      have h0 : 0 ≤ 1 - u 0 - u 1 - u 2 := by linarith
      have ht1 : 0 ≤ (1 - u 0 - u 1 - u 2) * (if j = t.1 then (1 : ℝ) else 0) :=
        mul_nonneg h0 (by split_ifs <;> norm_num)
      have ht2 : 0 ≤ u 0 * (if j = t.2.1 then (1 : ℝ) else 0) :=
        mul_nonneg hu0 (by split_ifs <;> norm_num)
      have ht3 : 0 ≤ u 1 * (if j = t.2.2.1 then (1 : ℝ) else 0) :=
        mul_nonneg hu1 (by split_ifs <;> norm_num)
      have ht4 : 0 ≤ u 2 * (if j = t.2.2.2 then (1 : ℝ) else 0) :=
        mul_nonneg hu2 (by split_ifs <;> norm_num)
      linarith
    · simp_rw [hStdEmbedVal]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, mul_one]
      ring
    · intro j hj
      rw [hStdEmbedVal]
      have hj1 : j ≠ t.1 := fun h => hj (by simp [zhTetFinset, h])
      have hj2 : j ≠ t.2.1 := fun h => hj (by simp [zhTetFinset, h])
      have hj3 : j ≠ t.2.2.1 := fun h => hj (by simp [zhTetFinset, h])
      have hj4 : j ≠ t.2.2.2 := fun h => hj (by simp [zhTetFinset, h])
      simp [hj1, hj2, hj3, hj4]
  have hCard4Distinct :
      ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n),
        (zhTetFinset t).card = 4 →
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
        t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    intro n t hCard
    have hLe3 : ∀ (a b c : Fin n), ({a, b, c} : Finset (Fin n)).card ≤ 3 := by
      intro a b c
      exact le_trans (Finset.card_insert_le a {b, c})
        (Nat.succ_le_succ (le_trans (Finset.card_insert_le b {c}) (by simp)))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hEq
      have hSub : zhTetFinset t ⊆ {t.2.1, t.2.2.1, t.2.2.2} := by
        intro v hv; simp [zhTetFinset, hEq] at hv ⊢; exact hv
      have := le_trans (Finset.card_le_card hSub) (hLe3 _ _ _); omega
    · intro hEq
      have hSub : zhTetFinset t ⊆ {t.2.1, t.2.2.1, t.2.2.2} := by
        intro v hv; simp [zhTetFinset, hEq] at hv ⊢; tauto
      have := le_trans (Finset.card_le_card hSub) (hLe3 _ _ _); omega
    · intro hEq
      have hSub : zhTetFinset t ⊆ {t.2.1, t.2.2.1, t.2.2.2} := by
        intro v hv; simp [zhTetFinset, hEq] at hv ⊢; tauto
      have := le_trans (Finset.card_le_card hSub) (hLe3 _ _ _); omega
    · intro hEq
      have hSub : zhTetFinset t ⊆ {t.1, t.2.2.1, t.2.2.2} := by
        intro v hv; simp [zhTetFinset, hEq] at hv ⊢; tauto
      have := le_trans (Finset.card_le_card hSub) (hLe3 _ _ _); omega
    · intro hEq
      have hSub : zhTetFinset t ⊆ {t.1, t.2.2.1, t.2.2.2} := by
        intro v hv; simp [zhTetFinset, hEq] at hv ⊢; tauto
      have := le_trans (Finset.card_le_card hSub) (hLe3 _ _ _); omega
    · intro hEq
      have hSub : zhTetFinset t ⊆ {t.1, t.2.1, t.2.2.2} := by
        intro v hv; simp [zhTetFinset, hEq] at hv ⊢; tauto
      have := le_trans (Finset.card_le_card hSub) (hLe3 _ _ _); omega
  have hCard4Sum :
      ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) (w : Fin n → ℝ),
        (zhTetFinset t).card = 4 →
        (∀ j : Fin n, j ∉ zhTetFinset t → w j = 0) →
        ∑ j : Fin n, w j = w t.1 + w t.2.1 + w t.2.2.1 + w t.2.2.2 := by
    intro n t w hCard hSupp
    obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hCard4Distinct t hCard
    rw [← Finset.sum_subset (Finset.subset_univ (zhTetFinset t)) (fun j _ hj => hSupp j hj)]
    dsimp only [zhTetFinset]
    rw [Finset.sum_insert (by simp [h12, h13, h14]),
        Finset.sum_insert (by simp [h23, h24]),
        Finset.sum_insert (by simp [h34]),
        Finset.sum_singleton]
    ring
  have hCoordSimp :
      ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) (w : Fin n → ℝ),
        (zhTetFinset t).card = 4 →
        w ∈ zhSimplexCarrier n (zhTetFinset t) →
        fc1sbTetCoordProj t w ∈ stdTetSet3 ∧
        zhStdTetEmbed n t (fc1sbTetCoordProj t w) = w := by
    intro n t w hCard ⟨hw0, hw1, hws⟩
    obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hCard4Distinct t hCard
    have hSum4 : w t.1 + w t.2.1 + w t.2.2.1 + w t.2.2.2 = 1 := by
      rw [← hCard4Sum t w hCard hws, hw1]
    have hProj0 : (fc1sbTetCoordProj t w) 0 = w t.2.1 := by
      simp [fc1sbTetCoordProj, BraidClosure.mkR3]
    have hProj1 : (fc1sbTetCoordProj t w) 1 = w t.2.2.1 := by
      simp [fc1sbTetCoordProj, BraidClosure.mkR3]
    have hProj2 : (fc1sbTetCoordProj t w) 2 = w t.2.2.2 := by
      simp [fc1sbTetCoordProj, BraidClosure.mkR3]
    refine ⟨?_, ?_⟩
    · refine ⟨by rw [hProj0]; exact hw0 t.2.1,
              by rw [hProj1]; exact hw0 t.2.2.1,
              by rw [hProj2]; exact hw0 t.2.2.2, ?_⟩
      rw [hProj0, hProj1, hProj2]
      linarith [hw0 t.1]
    · funext j
      rw [hStdEmbedVal, hProj0, hProj1, hProj2]
      by_cases hj : j ∈ zhTetFinset t
      · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl
        · simp [h12, h13, h14]; linarith
        · simp [Ne.symm h12, h23, h24]
        · simp [Ne.symm h13, Ne.symm h23, h34]
        · simp [Ne.symm h14, Ne.symm h24, Ne.symm h34]
      · have hj1 : j ≠ t.1 := fun h => hj (by simp [zhTetFinset, h])
        have hj2 : j ≠ t.2.1 := fun h => hj (by simp [zhTetFinset, h])
        have hj3 : j ≠ t.2.2.1 := fun h => hj (by simp [zhTetFinset, h])
        have hj4 : j ≠ t.2.2.2 := fun h => hj (by simp [zhTetFinset, h])
        rw [hws j hj]
        simp [hj1, hj2, hj3, hj4]
  have hCoordKer :
      ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) (w : Fin n → ℝ),
        (zhTetFinset t).card = 4 →
        (∀ j : Fin n, j ∉ zhTetFinset t → w j = 0) →
        ∑ j : Fin n, w j = 0 →
        fc1sbTetCoordProj t w = 0 →
        w = 0 := by
    intro n t w hCard hSupp hSum0 hProj0
    have hw2 : w t.2.1 = 0 := by
      have h0 := congrArg (fun x : R3 => x 0) hProj0
      simpa [fc1sbTetCoordProj, BraidClosure.mkR3] using h0
    have hw3 : w t.2.2.1 = 0 := by
      have h1 := congrArg (fun x : R3 => x 1) hProj0
      simpa [fc1sbTetCoordProj, BraidClosure.mkR3] using h1
    have hw4 : w t.2.2.2 = 0 := by
      have h2 := congrArg (fun x : R3 => x 2) hProj0
      simpa [fc1sbTetCoordProj, BraidClosure.mkR3] using h2
    have hw1 : w t.1 = 0 := by
      have h4 := hCard4Sum t w hCard hSupp
      linarith
    funext j
    by_cases hj : j ∈ zhTetFinset t
    · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> simp [hw1, hw2, hw3, hw4]
    · exact hSupp j hj
  have hPullSingle :
      ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) (j : Fin n) (u : R3),
        inner ℝ (zhRefPullPlane t (Pi.single j (1 : ℝ))).1 u -
          (zhRefPullPlane t (Pi.single j (1 : ℝ))).2 =
          zhStdTetEmbed n t u j := by
    intro n t j u
    rw [PiLp.inner_apply, Fin.sum_univ_three, hStdEmbedVal]
    simp [zhRefPullPlane, BraidClosure.mkR3, Pi.single_apply, eq_comm]
    split_ifs <;> ring
  have hEmbedGeom :
      ∀ {m n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) (P : Fin m → R3) (w_loc : Fin m → ℝ),
        ∑ v : Fin m, w_loc v = 1 →
        ∑ v : Fin m, w_loc v • zhStdTetEmbed n t (P v) =
          zhStdTetEmbed n t (∑ v : Fin m, w_loc v • P v) := by
    intro m n t P w_loc hw1
    let S : R3 := ∑ v : Fin m, w_loc v • P v
    let e3 := EuclideanSpace.equiv (Fin 3) ℝ
    have hSr : ∀ r : Fin 3, S r = ∑ v : Fin m, w_loc v * (P v r) := by
      intro r
      change e3 S r = ∑ v : Fin m, w_loc v * (P v r)
      dsimp only [S]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      rfl
    funext j
    change (∑ v : Fin m, w_loc v • zhStdTetEmbed n t (P v)) j = zhStdTetEmbed n t S j
    rw [Finset.sum_apply, hStdEmbedVal t S j, hSr 0, hSr 1, hSr 2]
    simp only [Pi.smul_apply, smul_eq_mul, hStdEmbedVal]
    let c1 : ℝ := if j = t.1 then 1 else 0
    let c2 : ℝ := if j = t.2.1 then 1 else 0
    let c3 : ℝ := if j = t.2.2.1 then 1 else 0
    let c4 : ℝ := if j = t.2.2.2 then 1 else 0
    change ∑ v : Fin m, w_loc v *
        ((1 - P v 0 - P v 1 - P v 2) * c1 + P v 0 * c2 + P v 1 * c3 + P v 2 * c4) =
      (1 - ∑ v : Fin m, w_loc v * P v 0 - ∑ v : Fin m, w_loc v * P v 1 -
          ∑ v : Fin m, w_loc v * P v 2) * c1 +
        (∑ v : Fin m, w_loc v * P v 0) * c2 +
        (∑ v : Fin m, w_loc v * P v 1) * c3 +
        (∑ v : Fin m, w_loc v * P v 2) * c4
    have hRewrite :
        ∀ v : Fin m,
          w_loc v * ((1 - P v 0 - P v 1 - P v 2) * c1 + P v 0 * c2 + P v 1 * c3 + P v 2 * c4) =
          (w_loc v - w_loc v * P v 0 - w_loc v * P v 1 - w_loc v * P v 2) * c1 +
          (w_loc v * P v 0) * c2 + (w_loc v * P v 1) * c3 + (w_loc v * P v 2) * c4 :=
      fun v => by ring
    simp_rw [hRewrite]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hw1]

  
  intro hArrPoset N Λ hManN hGlue hBridge
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨w', ⟨f, hf_bdry, hw'⟩, rfl⟩
    obtain ⟨g, hg_bdry, hBase_g⟩ := hBridge.1 f hf_bdry
    refine ⟨g, hg_bdry, ?_⟩
    exact hLinSimplexMap (ssbcBaseVert N Λ) f g w' hBase_g hw'

  
  · let S_img : Set (Fin N.n → ℝ) := (ssbcRefProj N Λ) '' (ssbcRefMan3 N Λ).bdryCarrier
    have hClosed : IsClosed S_img :=
      hClosedLinBdry (ssbcRefMan3 N Λ) (ssbcRefProj N Λ)
    intro z hz
    change z ∈ S_img
    rw [← hClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε

    
    rcases hz with ⟨g, ⟨hg_card, hg_len⟩, hz_g⟩
    have hg_bdry : N.isBdryFace g := ⟨hg_card, hg_len⟩
    have hFiltPos : 0 < (N.tets.filter (fun t => decide (g ⊆ zhTetFinset t))).length := by
      omega
    obtain ⟨t₀, ht₀_filt⟩ := List.length_pos_iff_exists_mem.mp hFiltPos
    have ht₀ : t₀ ∈ N.tets := (List.mem_filter.mp ht₀_filt).1
    have hg_sub : g ⊆ zhTetFinset t₀ := of_decide_eq_true (List.mem_filter.mp ht₀_filt).2
    have ht₀_card : (zhTetFinset t₀).card = 4 := hManN.2.2.1 t₀ ht₀
    obtain ⟨m₀, m₁, m₂, hm01, hm02, hm12, hg_eq⟩ := Finset.card_eq_three.mp hg_card
    have hSdiffCard : (zhTetFinset t₀ \ g).card = 1 := by
      rw [Finset.card_sdiff_of_subset hg_sub, ht₀_card, hg_card]
    obtain ⟨v_opp, hv_sdiff⟩ := Finset.card_eq_one.mp hSdiffCard
    have hv_mem_sdiff : v_opp ∈ zhTetFinset t₀ \ g := by
      rw [hv_sdiff]; exact Finset.mem_singleton_self v_opp
    have hv_opp_mem : v_opp ∈ zhTetFinset t₀ := (Finset.mem_sdiff.mp hv_mem_sdiff).1
    have hv_opp_not : v_opp ∉ g := (Finset.mem_sdiff.mp hv_mem_sdiff).2

    
    let c_amb : Fin N.n → ℝ :=
      (1 / 3 : ℝ) • (Pi.single m₀ (1 : ℝ) + Pi.single m₁ (1 : ℝ) + Pi.single m₂ (1 : ℝ))
    let α : ℝ := min (1 / 2) (ε / 3)
    have hα_pos : 0 < α := lt_min (by norm_num) (by linarith)
    have hα_half : α ≤ 1 / 2 := min_le_left _ _
    have hα_eps : α ≤ ε / 3 := min_le_right _ _
    have h1α_nonneg : 0 ≤ 1 - α := by linarith
    let z₁ : Fin N.n → ℝ := (1 - α) • z + α • c_amb
    let w₁ : Fin N.n → ℝ := Pi.single m₁ (1 : ℝ) - Pi.single m₀ (1 : ℝ)
    let w₂ : Fin N.n → ℝ := Pi.single m₂ (1 : ℝ) - Pi.single m₀ (1 : ℝ)
    let P₀ : (Fin N.n → ℝ) →ₗ[ℝ] R3 := fc1sbTetCoordProj t₀
    let x₁ : R3 := P₀ z₁
    let d₁ : R3 := P₀ w₁
    let d₂ : R3 := P₀ w₂

    have hc_m0 : c_amb m₀ = 1 / 3 := by
      simp [c_amb, hm01, hm02]
    have hc_m1 : c_amb m₁ = 1 / 3 := by
      simp [c_amb, Ne.symm hm01, hm12]
    have hc_m2 : c_amb m₂ = 1 / 3 := by
      simp [c_amb, Ne.symm hm02, Ne.symm hm12]
    have hc_out : ∀ j : Fin N.n, j ∉ g → c_amb j = 0 := by
      intro j hj
      have hj0 : j ≠ m₀ := fun h => hj (by rw [hg_eq]; simp [h])
      have hj1 : j ≠ m₁ := fun h => hj (by rw [hg_eq]; simp [h])
      have hj2 : j ≠ m₂ := fun h => hj (by rw [hg_eq]; simp [h])
      simp [c_amb, hj0, hj1, hj2]
    have hc_bounds : ∀ j : Fin N.n, 0 ≤ c_amb j ∧ c_amb j ≤ 1 := by
      intro j
      by_cases hj : j ∈ g
      · rw [hg_eq] at hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with hjm | hjm | hjm <;> subst j
        · rw [hc_m0]; constructor <;> norm_num
        · rw [hc_m1]; constructor <;> norm_num
        · rw [hc_m2]; constructor <;> norm_num
      · rw [hc_out j hj]; constructor <;> norm_num
    have hc_sum : ∑ j : Fin N.n, c_amb j = 1 := by
      dsimp only [c_amb]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← Finset.mul_sum,
        Finset.sum_add_distrib, Fintype.sum_pi_single']
      norm_num
    have hz1_m0 : α / 3 ≤ z₁ m₀ := by
      have hz0 : 0 ≤ (1 - α) * z m₀ := mul_nonneg h1α_nonneg (hz_g.1 m₀)
      change α / 3 ≤ (1 - α) * z m₀ + α * c_amb m₀
      rw [hc_m0]; linarith
    have hz1_m1 : α / 3 ≤ z₁ m₁ := by
      have hz0 : 0 ≤ (1 - α) * z m₁ := mul_nonneg h1α_nonneg (hz_g.1 m₁)
      change α / 3 ≤ (1 - α) * z m₁ + α * c_amb m₁
      rw [hc_m1]; linarith
    have hz1_m2 : α / 3 ≤ z₁ m₂ := by
      have hz0 : 0 ≤ (1 - α) * z m₂ := mul_nonneg h1α_nonneg (hz_g.1 m₂)
      change α / 3 ≤ (1 - α) * z m₂ + α * c_amb m₂
      rw [hc_m2]; linarith
    have hz1_out : ∀ j : Fin N.n, j ∉ g → z₁ j = 0 := by
      intro j hj
      change (1 - α) * z j + α * c_amb j = 0
      rw [hz_g.2.2 j hj, hc_out j hj]; ring
    have hz1_sum : ∑ j : Fin N.n, z₁ j = 1 := by
      dsimp only [z₁]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hz_g.2.1, hc_sum]
      ring
    have hw1_out : ∀ j : Fin N.n, j ∉ g → w₁ j = 0 := by
      intro j hj
      have hj0 : j ≠ m₀ := fun h => hj (by rw [hg_eq]; simp [h])
      have hj1 : j ≠ m₁ := fun h => hj (by rw [hg_eq]; simp [h])
      simp [w₁, hj0, hj1]
    have hw2_out : ∀ j : Fin N.n, j ∉ g → w₂ j = 0 := by
      intro j hj
      have hj0 : j ≠ m₀ := fun h => hj (by rw [hg_eq]; simp [h])
      have hj2 : j ≠ m₂ := fun h => hj (by rw [hg_eq]; simp [h])
      simp [w₂, hj0, hj2]
    have hw1_sum : ∑ j : Fin N.n, w₁ j = 0 := by
      dsimp only [w₁]
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, Fintype.sum_pi_single', sub_self]
    have hw2_sum : ∑ j : Fin N.n, w₂ j = 0 := by
      dsimp only [w₂]
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, Fintype.sum_pi_single', sub_self]
    have hd_lin_indep : ∀ a b : ℝ, a • d₁ + b • d₂ = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      have hP0_eq : P₀ (a • w₁ + b • w₂) = 0 := by
        rw [map_add, map_smul, map_smul]; exact hab
      have hCombOut : ∀ j : Fin N.n, j ∉ zhTetFinset t₀ → (a • w₁ + b • w₂) j = 0 := by
        intro j hj
        have hjg : j ∉ g := fun h => hj (hg_sub h)
        change a * w₁ j + b * w₂ j = 0
        rw [hw1_out j hjg, hw2_out j hjg]; ring
      have hCombSum : ∑ j : Fin N.n, (a • w₁ + b • w₂) j = 0 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hw1_sum, hw2_sum]
        ring
      have hCombZero : a • w₁ + b • w₂ = 0 :=
        hCoordKer t₀ (a • w₁ + b • w₂) ht₀_card hCombOut hCombSum hP0_eq
      have hm1_val : (a • w₁ + b • w₂) m₁ = 0 := congrFun hCombZero m₁
      have hm2_val : (a • w₁ + b • w₂) m₂ = 0 := congrFun hCombZero m₂
      have ha : a = 0 := by
        simpa [w₁, w₂, Pi.single_apply, Ne.symm hm01, Ne.symm hm12] using hm1_val
      have hb : b = 0 := by
        simpa [w₁, w₂, Pi.single_apply, Ne.symm hm02, hm12] using hm2_val
      exact ⟨ha, hb⟩

    
    let planes₀ := ssbcTetPlanes N Λ t₀
    let ch₀ := ssbcTetChambers N Λ t₀
    obtain ⟨s_star, ⟨hs_pos, hs_lt1⟩, hs_avoid⟩ :=
      hAvoidLines (planes₀.map (fun p => (inner ℝ p.1 d₂, inner ℝ p.1 d₁))) 0 1 (by norm_num)
    let v_star : R3 := d₁ + s_star • d₂
    have hv_star_ker :
        ∀ p ∈ planes₀, inner ℝ p.1 v_star = 0 →
          inner ℝ p.1 d₁ = 0 ∧ inner ℝ p.1 d₂ = 0 := by
      intro p hp hv0
      have hExp : inner ℝ p.1 d₂ * s_star + inner ℝ p.1 d₁ = 0 := by
        have h1 : inner ℝ p.1 (d₁ + s_star • d₂) = 0 := hv0
        rw [inner_add_right, real_inner_smul_right] at h1
        linarith
      have hd2_zero : inner ℝ p.1 d₂ = 0 := by
        by_contra hd2_ne
        exact hs_avoid (inner ℝ p.1 d₂, inner ℝ p.1 d₁)
          (List.mem_map_of_mem hp) hd2_ne hExp
      have hd1_zero : inner ℝ p.1 d₁ = 0 := by
        rw [hd2_zero, zero_mul, zero_add] at hExp
        exact hExp
      exact ⟨hd1_zero, hd2_zero⟩

    let ρ : ℝ := min (α / 12) (ε / 6)
    have hρ_pos : 0 < ρ := lt_min (by linarith) (by linarith)
    have hρ_alpha : ρ ≤ α / 12 := min_le_left _ _
    have hρ_eps : ρ ≤ ε / 6 := min_le_right _ _
    obtain ⟨t_star, ⟨ht_pos, ht_lt_rho⟩, ht_avoid⟩ :=
      hAvoidLines (planes₀.map (fun p => (inner ℝ p.1 v_star, inner ℝ p.1 x₁ - p.2))) 0 ρ hρ_pos

    let z_y : Fin N.n → ℝ := z₁ + t_star • w₁ + (t_star * s_star) • w₂
    let y : R3 := P₀ z_y
    have hy_eq : y = x₁ + t_star • v_star := by
      dsimp only [y, z_y, x₁, v_star, d₁, d₂]
      rw [map_add, map_add, map_smul, map_smul, smul_add, smul_smul, add_assoc]

    have hts_pos : 0 < t_star * s_star := mul_pos ht_pos hs_pos
    have hts_lt : t_star * s_star < t_star := by nlinarith
    have hzy_out : ∀ j : Fin N.n, j ∉ g → z_y j = 0 := by
      intro j hj
      change z₁ j + t_star * w₁ j + (t_star * s_star) * w₂ j = 0
      rw [hz1_out j hj, hw1_out j hj, hw2_out j hj]; ring
    have hzy_g : z_y ∈ zhSimplexCarrier N.n g := by
      refine ⟨?_, ?_, hzy_out⟩
      · intro j
        by_cases hj : j ∈ g
        · rw [hg_eq] at hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with hjm | hjm | hjm <;> subst j
          · change 0 ≤ z₁ m₀ + t_star * w₁ m₀ + (t_star * s_star) * w₂ m₀
            have hw10 : w₁ m₀ = -1 := by simp [w₁, Ne.symm hm01]
            have hw20 : w₂ m₀ = -1 := by simp [w₂, Ne.symm hm02]
            rw [hw10, hw20]; linarith
          · change 0 ≤ z₁ m₁ + t_star * w₁ m₁ + (t_star * s_star) * w₂ m₁
            have hw11 : w₁ m₁ = 1 := by simp [w₁, Ne.symm hm01]
            have hw21 : w₂ m₁ = 0 := by simp [w₂, hm01, hm12]
            rw [hw11, hw21]; linarith
          · change 0 ≤ z₁ m₂ + t_star * w₁ m₂ + (t_star * s_star) * w₂ m₂
            have hw12 : w₁ m₂ = 0 := by simp [w₁, hm02, Ne.symm hm12]
            have hw22 : w₂ m₂ = 1 := by simp [w₂, Ne.symm hm02]
            rw [hw12, hw22]; linarith
        · rw [hzy_out j hj]
      · dsimp only [z_y]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hz1_sum, hw1_sum, hw2_sum]
        ring
    have hzy_t0 : z_y ∈ zhSimplexCarrier N.n (zhTetFinset t₀) :=
      ⟨hzy_g.1, hzy_g.2.1, fun j hj => hzy_g.2.2 j (fun hg_in => hj (hg_sub hg_in))⟩
    obtain ⟨hy_std, hy_embed⟩ := hCoordSimp t₀ z_y ht₀_card hzy_t0
    have hy_cube : y ∈ closedCube3 2 := hStdCube y hy_std
    have hy_vopp : zhStdTetEmbed N.n t₀ y v_opp = 0 := by
      rw [hy_embed]
      exact hzy_out v_opp hv_opp_not

    have hDist : dist z z_y < ε := by
      rw [dist_eq_norm]
      have hNormLe : ‖z - z_y‖ ≤ 2 * ε / 3 := by
        refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr (fun j => ?_)
        rw [Real.norm_eq_abs, Pi.sub_apply]
        have hz_le1 : z j ≤ 1 := by
          calc z j ≤ ∑ k : Fin N.n, z k :=
                Finset.single_le_sum (fun k _ => hz_g.1 k) (Finset.mem_univ j)
            _ = 1 := hz_g.2.1
        have hz_lo : 0 ≤ z j := hz_g.1 j
        have hc_lo : 0 ≤ c_amb j := (hc_bounds j).1
        have hc_hi : c_amb j ≤ 1 := (hc_bounds j).2
        have hw1_bd : -1 ≤ w₁ j ∧ w₁ j ≤ 1 := by
          dsimp only [w₁, Pi.sub_apply]; simp only [Pi.single_apply]
          split_ifs <;> constructor <;> norm_num
        have hw2_bd : -1 ≤ w₂ j ∧ w₂ j ≤ 1 := by
          dsimp only [w₂, Pi.sub_apply]; simp only [Pi.single_apply]
          split_ifs <;> constructor <;> norm_num
        have hDiffEq : z j - z_y j =
            α * (z j - c_amb j) - t_star * w₁ j - (t_star * s_star) * w₂ j := by
          change z j - (((1 - α) * z j + α * c_amb j) +
            t_star * w₁ j + (t_star * s_star) * w₂ j) = _
          ring
        rw [hDiffEq]
        have hTerm1_lo : -α ≤ α * (z j - c_amb j) := by nlinarith
        have hTerm1_hi : α * (z j - c_amb j) ≤ α := by nlinarith
        have hTerm2_lo : -t_star ≤ t_star * w₁ j := by nlinarith
        have hTerm2_hi : t_star * w₁ j ≤ t_star := by nlinarith
        have hTerm3_lo : -(t_star * s_star) ≤ (t_star * s_star) * w₂ j := by nlinarith
        have hTerm3_hi : (t_star * s_star) * w₂ j ≤ t_star * s_star := by nlinarith
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      linarith

    
    have hSpec₀ := hArrPoset planes₀ 2 1 (hGlue.1 t₀ ht₀)
    rcases hSpec₀ with
      ⟨_, _, _, hSp4, hSp5, hSp6, hSp7, _, _, hSp10, _, hSp12, _, _, _, _, _, _, _, _, hSp21⟩
    obtain ⟨hCh_ne, hCh_props, hCh_cov⟩ := hGlue.2.1 t₀ ht₀
    let σ_y : ArrSign planes₀.length := arrPtSign planes₀ y
    obtain ⟨hσ_real, hy_rel⟩ := hSp4 y hy_cube
    have hy_in_union : y ∈ ⋃ τ ∈ ch₀, arrClosedFace planes₀ 2 τ := by
      rw [hCh_cov]; exact hy_std
    obtain ⟨τ₃, hτ₃, hy_in_τ₃⟩ := Set.mem_iUnion₂.mp hy_in_union
    have hLe_σ_τ₃ : arrSignLe σ_y τ₃ :=
      (hSp5 τ₃ (hCh_props τ₃ hτ₃).1 y hy_cube).mp hy_in_τ₃
    have hComb₀ :=
      hSp21 ch₀ hCh_ne (fun τ hτ => ⟨(hCh_props τ hτ).1, (hCh_props τ hτ).2.1⟩)
    rcases hComb₀ with ⟨hAct_iff, _, _, _, _, _, _, _, _, _, _, _, _, hFace2_tri⟩
    have hσ_act : σ_y ∈ arrActiveVerts planes₀ 2 ch₀ :=
      (hAct_iff σ_y).mpr ⟨hσ_real, τ₃, hτ₃, hLe_σ_τ₃⟩

    have hd_in_dir : d₁ ∈ arrDirSubmod planes₀ σ_y ∧ d₂ ∈ arrDirSubmod planes₀ σ_y := by
      have hBoth : ∀ i : Fin planes₀.length, σ_y i = 1 →
          inner ℝ (planes₀[i.val]'i.isLt).1 d₁ = 0 ∧
          inner ℝ (planes₀[i.val]'i.isLt).1 d₂ = 0 := by
        intro i hi1
        let p := planes₀[i.val]'i.isLt
        have hp_mem : p ∈ planes₀ := List.getElem_mem i.isLt
        have hp_eq : inner ℝ p.1 y = p.2 := by
          dsimp only [σ_y, arrPtSign] at hi1
          change (if inner ℝ p.1 y < p.2 then (0 : Fin 3)
                  else if inner ℝ p.1 y = p.2 then 1 else 2) = 1 at hi1
          split_ifs at hi1 with hlt heq
          · exact absurd hi1 (by decide)
          · exact heq
          · exact absurd hi1 (by decide)
        have hLine0 : inner ℝ p.1 v_star * t_star + (inner ℝ p.1 x₁ - p.2) = 0 := by
          rw [hy_eq, inner_add_right, real_inner_smul_right] at hp_eq
          linarith
        have hv0 : inner ℝ p.1 v_star = 0 := by
          by_contra hv_ne
          exact ht_avoid (inner ℝ p.1 v_star, inner ℝ p.1 x₁ - p.2)
            (List.mem_map_of_mem hp_mem) hv_ne hLine0
        exact hv_star_ker p hp_mem hv0
      exact ⟨fun i hi => (hBoth i hi).1, fun i hi => (hBoth i hi).2⟩

    let Ψ_dir : (ℝ × ℝ) →ₗ[ℝ] arrDirSubmod planes₀ σ_y :=
      { toFun := fun q =>
          ⟨q.1 • d₁ + q.2 • d₂,
           Submodule.add_mem _ (Submodule.smul_mem _ q.1 hd_in_dir.1)
             (Submodule.smul_mem _ q.2 hd_in_dir.2)⟩
        map_add' := fun p q => by
          ext; simp only [Prod.fst_add, Prod.snd_add, add_smul, Submodule.coe_add]
          exact add_add_add_comm _ _ _ _
        map_smul' := fun r q => by
          ext; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply,
            mul_smul, smul_add, Submodule.coe_smul_of_tower] }
    have hΨ_inj : Function.Injective Ψ_dir := by
      intro p q hpq
      have hSub : Ψ_dir (p - q) = 0 := by rw [map_sub, hpq, sub_self]
      have hVal : (p.1 - q.1) • d₁ + (p.2 - q.2) • d₂ = 0 :=
        congrArg Subtype.val hSub
      obtain ⟨h1, h2⟩ := hd_lin_indep (p.1 - q.1) (p.2 - q.2) hVal
      ext <;> linarith
    have hRankGe2 : 2 ≤ arrRank planes₀ σ_y := by
      have hFinLe := LinearMap.finrank_le_finrank_of_injective hΨ_inj
      rw [Module.finrank_prod, Module.finrank_self] at hFinLe
      change 1 + 1 ≤ arrRank planes₀ σ_y at hFinLe
      omega

    let α_opp : Fin N.n → ℝ := Pi.single v_opp (1 : ℝ)
    let p_opp : R3 × ℝ := zhRefPullPlane t₀ α_opp
    have hα_opp_mem : α_opp ∈ ssbcFuncList N Λ :=
      List.mem_append_left _ (List.mem_map.mpr ⟨v_opp, List.mem_finRange v_opp, rfl⟩)
    have hp_opp_ne : p_opp.1 ≠ 0 := by
      intro hp0
      let u_c : R3 := BraidClosure.mkR3 (1 / 4) (1 / 4) (1 / 4)
      have huc_vopp : zhStdTetEmbed N.n t₀ u_c v_opp = 1 / 4 := by
        obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hCard4Distinct t₀ ht₀_card
        have hv_in := hv_opp_mem
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_in
        have hc0 : u_c 0 = 1 / 4 := by simp [u_c, BraidClosure.mkR3]
        have hc1 : u_c 1 = 1 / 4 := by simp [u_c, BraidClosure.mkR3]
        have hc2 : u_c 2 = 1 / 4 := by simp [u_c, BraidClosure.mkR3]
        rw [hStdEmbedVal, hc0, hc1, hc2]
        rcases hv_in with rfl | rfl | rfl | rfl
        · simp [h12, h13, h14]; norm_num
        · simp [Ne.symm h12, h23, h24]
        · simp [Ne.symm h13, Ne.symm h23, h34]
        · simp [Ne.symm h14, Ne.symm h24, Ne.symm h34]
      have hId_c := hPullSingle t₀ v_opp u_c
      have hId_y := hPullSingle t₀ v_opp y
      change inner ℝ p_opp.1 u_c - p_opp.2 = zhStdTetEmbed N.n t₀ u_c v_opp at hId_c
      change inner ℝ p_opp.1 y - p_opp.2 = zhStdTetEmbed N.n t₀ y v_opp at hId_y
      rw [hp0, inner_zero_left, huc_vopp] at hId_c
      rw [hp0, inner_zero_left, hy_vopp] at hId_y
      linarith
    have hp_opp_mem : p_opp ∈ planes₀ := by
      dsimp only [planes₀, ssbcTetPlanes]
      refine List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_map_of_mem hα_opp_mem, ?_⟩)
      exact @decide_eq_true (p_opp.1 ≠ 0) (Classical.propDecidable _) hp_opp_ne
    obtain ⟨i_opp, hi_opp_lt, hi_opp_eq⟩ := List.mem_iff_getElem.mp hp_opp_mem
    let idx_opp : Fin planes₀.length := ⟨i_opp, hi_opp_lt⟩
    have hσ_opp : σ_y idx_opp = 1 := by
      have hId_y := hPullSingle t₀ v_opp y
      change inner ℝ p_opp.1 y - p_opp.2 = zhStdTetEmbed N.n t₀ y v_opp at hId_y
      rw [hy_vopp] at hId_y
      have hInnerEq : inner ℝ (planes₀[idx_opp.val]'idx_opp.isLt).1 y =
          (planes₀[idx_opp.val]'idx_opp.isLt).2 := by
        rw [hi_opp_eq]; linarith
      dsimp only [σ_y, arrPtSign]
      simp [hInnerEq]
    have hRankNe3 : arrRank planes₀ σ_y ≠ 3 := fun hR3 =>
      (hSp12 σ_y hσ_real hR3).1 idx_opp hσ_opp
    have hRankLe3 : arrRank planes₀ σ_y ≤ 3 := (hSp7 σ_y hσ_real).1
    have hRankEq2 : arrRank planes₀ σ_y = 2 := by omega

    let b_y : R3 := arrBary planes₀ 2 σ_y
    have hb_rel : b_y ∈ arrRelInt planes₀ 2 σ_y := (hSp10 σ_y hσ_real).2.2.1
    have hb_sign_opp : arrPtSign planes₀ b_y idx_opp = 1 := by
      rw [hb_rel.2]; exact hσ_opp
    have hb_vopp : zhStdTetEmbed N.n t₀ b_y v_opp = 0 := by
      dsimp only [arrPtSign] at hb_sign_opp
      change (if inner ℝ (planes₀[idx_opp.val]'idx_opp.isLt).1 b_y <
                  (planes₀[idx_opp.val]'idx_opp.isLt).2 then (0 : Fin 3)
              else if inner ℝ (planes₀[idx_opp.val]'idx_opp.isLt).1 b_y =
                  (planes₀[idx_opp.val]'idx_opp.isLt).2 then 1 else 2) = 1 at hb_sign_opp
      have hInnerB : inner ℝ p_opp.1 b_y = p_opp.2 := by
        rw [hi_opp_eq] at hb_sign_opp
        split_ifs at hb_sign_opp with hlt heq
        · exact absurd hb_sign_opp (by decide)
        · exact heq
        · exact absurd hb_sign_opp (by decide)
      have hId_b := hPullSingle t₀ v_opp b_y
      change inner ℝ p_opp.1 b_y - p_opp.2 = zhStdTetEmbed N.n t₀ b_y v_opp at hId_b
      linarith
    have hb_closed : b_y ∈ arrClosedFace planes₀ 2 σ_y := by
      rw [(hSp10 σ_y hσ_real).2.2.2]
      exact subset_closure hb_rel
    have hb_in_τ₃ : b_y ∈ arrClosedFace planes₀ 2 τ₃ :=
      ((hSp6 σ_y hσ_real τ₃ (hCh_props τ₃ hτ₃).1).mpr hLe_σ_τ₃) hb_closed
    have hb_std : b_y ∈ stdTetSet3 := (hCh_props τ₃ hτ₃).2.2.2 hb_in_τ₃
    have hb_t0 : zhStdTetEmbed N.n t₀ b_y ∈ zhSimplexCarrier N.n (zhTetFinset t₀) :=
      hStdEmbedSimp t₀ hb_std
    have hb_g : zhStdTetEmbed N.n t₀ b_y ∈ zhSimplexCarrier N.n g := by
      refine ⟨hb_t0.1, hb_t0.2.1, ?_⟩
      intro j hj
      by_cases hj_t0 : j ∈ zhTetFinset t₀
      · have hj_sdiff : j ∈ zhTetFinset t₀ \ g := Finset.mem_sdiff.mpr ⟨hj_t0, hj⟩
        rw [hv_sdiff] at hj_sdiff
        rw [Finset.mem_singleton.mp hj_sdiff]
        exact hb_vopp
      · exact hb_t0.2.2 j hj_t0

    
    have hy_closed : y ∈ arrClosedFace planes₀ 2 σ_y := by
      rw [(hSp10 σ_y hσ_real).2.2.2]
      exact subset_closure hy_rel
    have hy_tri := hFace2_tri σ_y hσ_act hRankEq2
    rw [hy_tri] at hy_closed
    rcases hy_closed with
      ⟨f_loc, hf_loc_card,
        ⟨τ₀, hτ₀_act, τ₁, hτ₁_act, hRank0, hRank1, hLe01, hLe12, hf_img⟩,
        ⟨w_loc, hw_loc, hw_geom⟩⟩
    let idx₀ := ssbcVertIdx N Λ t₀ ht₀
    let f : Finset (Fin (ssbcRefMan3 N Λ).n) := f_loc.image idx₀
    have hf_bdry' : (ssbcRefMan3 N Λ).isBdryFace f :=
      hBridge.2 t₀ ht₀ g hg_bdry hg_sub f_loc hf_loc_card
        ⟨τ₀, hτ₀_act, τ₁, hτ₁_act, σ_y, hσ_act,
          hRank0, hRank1, hRankEq2, hLe01, hLe12, hf_img, hb_g⟩
    let w' : Fin (ssbcActiveGlobVerts N Λ).card → ℝ := pushBary idx₀ w_loc
    have hw'_simp : w' ∈ zhSimplexCarrier (ssbcRefMan3 N Λ).n f :=
      hPushBarySimp idx₀ f_loc w_loc hw_loc
    have hw'_bdry : w' ∈ (ssbcRefMan3 N Λ).bdryCarrier := ⟨f, hf_bdry', hw'_simp⟩
    have hProj_w' : (ssbcRefProj N Λ) w' = z_y := by
      calc (ssbcRefProj N Λ) w'
          = ∑ u : Fin (ssbcActiveGlobVerts N Λ).card,
              (pushBary idx₀ w_loc u) • ssbcBaseVert N Λ u := rfl
        _ = ∑ v : Fin (arrBuildCombMan3 planes₀ 2 ch₀).n,
              w_loc v • ssbcBaseVert N Λ (idx₀ v) :=
              hPushBaryLin idx₀ (ssbcBaseVert N Λ) w_loc
        _ = ∑ v : Fin (arrBuildCombMan3 planes₀ 2 ch₀).n,
              w_loc v • zhStdTetEmbed N.n t₀ ((arrBuildCombMan3 planes₀ 2 ch₀).pos v) :=
              Finset.sum_congr rfl (fun v _ => by rw [(hGlue.2.2.2.1 t₀ ht₀).2 v]; rfl)
        _ = zhStdTetEmbed N.n t₀ ((arrBuildCombMan3 planes₀ 2 ch₀).geomMap w_loc) :=
              hEmbedGeom t₀ (arrBuildCombMan3 planes₀ 2 ch₀).pos w_loc hw_loc.2.1
        _ = z_y := by rw [hw_geom, hy_embed]
    exact ⟨z_y, ⟨w', hw'_bdry, hProj_w'⟩, hDist⟩


theorem ssbc_arr_coherent_face_orient : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (N : ZHCombMan3) (Λ : List (Fin N.n → ℝ)),
      IsZHOrientablePLMan3 N →
      SSBCRefLocalGlueSpec N Λ →
      let N' := ssbcRefMan3 N Λ
      (N'.tets.map zhTetFinset).Nodup →
      ∀ t₁ ∈ N'.tets, ∀ t₂ ∈ N'.tets, t₁ ≠ t₂ → ∀ a b c : Fin N'.n,
        ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true) :=
by
  have card4_distinct : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n),
      (zhTetFinset t).card = 4 →
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    intro n ⟨x₀, x₁, x₂, x₃⟩ hcard
    change ({x₀, x₁, x₂, x₃} : Finset (Fin n)).card = 4 at hcard
    have h3 : ∀ a b c : Fin n, ({a, b, c} : Finset (Fin n)).card ≤ 3 :=
      fun _ _ _ => Finset.card_le_three
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl
      have heq : ({x₀, x₀, x₂, x₃} : Finset (Fin n)) = {x₀, x₂, x₃} := by ext z; simp
      have hle := h3 x₀ x₂ x₃; rw [← heq, hcard] at hle; omega
    · rintro rfl
      have heq : ({x₀, x₁, x₀, x₃} : Finset (Fin n)) = {x₀, x₁, x₃} := by ext z; simp; tauto
      have hle := h3 x₀ x₁ x₃; rw [← heq, hcard] at hle; omega
    · rintro rfl
      have heq : ({x₀, x₁, x₂, x₀} : Finset (Fin n)) = {x₀, x₁, x₂} := by ext z; simp; tauto
      have hle := h3 x₀ x₁ x₂; rw [← heq, hcard] at hle; omega
    · rintro rfl
      have heq : ({x₀, x₁, x₁, x₃} : Finset (Fin n)) = {x₀, x₁, x₃} := by ext z; simp
      have hle := h3 x₀ x₁ x₃; rw [← heq, hcard] at hle; omega
    · rintro rfl
      have heq : ({x₀, x₁, x₂, x₁} : Finset (Fin n)) = {x₀, x₁, x₂} := by ext z; simp; tauto
      have hle := h3 x₀ x₁ x₂; rw [← heq, hcard] at hle; omega
    · rintro rfl
      have heq : ({x₀, x₁, x₂, x₂} : Finset (Fin n)) = {x₀, x₁, x₂} := by ext z; simp
      have hle := h3 x₀ x₁ x₂; rw [← heq, hcard] at hle; omega

  have hEmbed_ite : ∀ (n : ℕ) (t : Fin n × Fin n × Fin n × Fin n) (u : R3) (j : Fin n),
      zhStdTetEmbed n t u j =
        (if j = t.1 then 1 - u 0 - u 1 - u 2 else 0) +
        (if j = t.2.1 then u 0 else 0) +
        (if j = t.2.2.1 then u 1 else 0) +
        (if j = t.2.2.2 then u 2 else 0) := by
    intro n t u j
    change (((1 - u 0 - u 1 - u 2) • (Pi.single t.1 (1 : ℝ) : Fin n → ℝ) +
      u 0 • (Pi.single t.2.1 (1 : ℝ) : Fin n → ℝ) +
      u 1 • (Pi.single t.2.2.1 (1 : ℝ) : Fin n → ℝ) +
      u 2 • (Pi.single t.2.2.2 (1 : ℝ) : Fin n → ℝ)) j) = _
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

  have hEmbed_slots : ∀ (n : ℕ) (t : Fin n × Fin n × Fin n × Fin n) (u : R3),
      (zhTetFinset t).card = 4 →
      zhStdTetEmbed n t u t.1 = 1 - u 0 - u 1 - u 2 ∧
      zhStdTetEmbed n t u t.2.1 = u 0 ∧
      zhStdTetEmbed n t u t.2.2.1 = u 1 ∧
      zhStdTetEmbed n t u t.2.2.2 = u 2 := by
    intro n t u hcard
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := card4_distinct t hcard
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hEmbed_ite]; simp [h01, h02, h03]
    · rw [hEmbed_ite]; simp [Ne.symm h01, h12, h13]
    · rw [hEmbed_ite]; simp [Ne.symm h02, Ne.symm h12, h23]
    · rw [hEmbed_ite]; simp [Ne.symm h03, Ne.symm h13, Ne.symm h23]

  have hEmbed_out : ∀ (n : ℕ) (t : Fin n × Fin n × Fin n × Fin n) (u : R3) (j : Fin n),
      j ∉ zhTetFinset t → zhStdTetEmbed n t u j = 0 := by
    intro n t u j hj
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rcases hj with ⟨h0, h1, h2, h3⟩
    rw [hEmbed_ite]
    simp [h0, h1, h2, h3]

  have hEmbed_nonneg : ∀ (n : ℕ) (t : Fin n × Fin n × Fin n × Fin n) (u : R3) (j : Fin n),
      u ∈ stdTetSet3 → 0 ≤ zhStdTetEmbed n t u j := by
    intro n t u j hu
    rcases hu with ⟨hu0, hu1, hu2, husum⟩
    rw [hEmbed_ite]
    have h0 : 0 ≤ (if j = t.1 then 1 - u 0 - u 1 - u 2 else 0) := by split_ifs <;> linarith
    have h1 : 0 ≤ (if j = t.2.1 then u 0 else 0) := by split_ifs <;> linarith
    have h2 : 0 ≤ (if j = t.2.2.1 then u 1 else 0) := by split_ifs <;> linarith
    have h3 : 0 ≤ (if j = t.2.2.2 then u 2 else 0) := by split_ifs <;> linarith
    linarith

  have hEmbed_sum : ∀ (n : ℕ) (t : Fin n × Fin n × Fin n × Fin n) (u : R3),
      (∑ j : Fin n, zhStdTetEmbed n t u j) = 1 := by
    intro n t u
    simp_rw [hEmbed_ite]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

  have orientedFace_mapTet4_pullback :
      ∀ {m k : ℕ} (ι : Fin m → Fin k) (q : Fin m × Fin m × Fin m × Fin m) (a b c : Fin k),
        zhTetHasOrientedFace (zhRefMapTet4 ι q) a b c = true →
        ∃ va vb vc vd : Fin m,
          (ι va = a ∧ ι vb = b ∧ ι vc = c) ∧
          ({va, vb, vc, vd} : Finset (Fin m)) = tetFinset q ∧
          ({a, b, c, ι vd} : Finset (Fin k)) = zhTetFinset (zhRefMapTet4 ι q) ∧
          ∀ P : Fin m → R3,
            det3Vec (P vb - P va) (P vc - P va) (P vd - P va) =
              -det3Vec (P q.2.1 - P q.1) (P q.2.2.1 - P q.1) (P q.2.2.2 - P q.1) := by
    intro m k ι ⟨u₀, u₁, u₂, u₃⟩ a b c hFace
    change zhTetHasOrientedFace (ι u₀, ι u₁, ι u₂, ι u₃) a b c = true at hFace
    rw [zhTetHasOrientedFace] at hFace
    simp only [Bool.or_eq_true] at hFace
    simp only [zhEvenCycle3, decide_eq_true_eq] at hFace
    rcases hFace with (((h | h | h) | (h | h | h)) | (h | h | h)) | (h | h | h) <;>
      rcases h with ⟨rfl, rfl, rfl⟩
    · refine ⟨u₁, u₂, u₃, u₀, ⟨rfl, rfl, rfl⟩,
        by ext x; simp [tetFinset]; tauto,
        by ext x; simp [zhTetFinset, zhRefMapTet4]; tauto,
        fun P => by simp only [det3Vec, PiLp.sub_apply]; ring⟩
    · refine ⟨u₂, u₃, u₁, u₀, ⟨rfl, rfl, rfl⟩,
        by ext x; simp [tetFinset]; tauto,
        by ext x; simp [zhTetFinset, zhRefMapTet4]; tauto,
        fun P => by simp only [det3Vec, PiLp.sub_apply]; ring⟩
    · refine ⟨u₃, u₁, u₂, u₀, ⟨rfl, rfl, rfl⟩,
        by ext x; simp [tetFinset]; tauto,
        by ext x; simp [zhTetFinset, zhRefMapTet4]; tauto,
        fun P => by simp only [det3Vec, PiLp.sub_apply]; ring⟩
    · refine ⟨u₀, u₃, u₂, u₁, ⟨rfl, rfl, rfl⟩,
        by ext x; simp [tetFinset]; tauto,
        by ext x; simp [zhTetFinset, zhRefMapTet4]; tauto,
        fun P => by simp only [det3Vec, PiLp.sub_apply]; ring⟩
    · refine ⟨u₃, u₂, u₀, u₁, ⟨rfl, rfl, rfl⟩,
        by ext x; simp [tetFinset]; tauto,
        by ext x; simp [zhTetFinset, zhRefMapTet4]; tauto,
        fun P => by simp only [det3Vec, PiLp.sub_apply]; ring⟩
    · refine ⟨u₂, u₀, u₃, u₁, ⟨rfl, rfl, rfl⟩,
        by ext x; simp [tetFinset]; tauto,
        by ext x; simp [zhTetFinset, zhRefMapTet4]; tauto,
        fun P => by simp only [det3Vec, PiLp.sub_apply]; ring⟩
    · refine ⟨u₀, u₁, u₃, u₂, ⟨rfl, rfl, rfl⟩,
        by ext x; simp [tetFinset]; tauto,
        by ext x; simp [zhTetFinset, zhRefMapTet4]; tauto,
        fun P => by simp only [det3Vec, PiLp.sub_apply]; ring⟩
    · refine ⟨u₁, u₃, u₀, u₂, ⟨rfl, rfl, rfl⟩,
        by ext x; simp [tetFinset]; tauto,
        by ext x; simp [zhTetFinset, zhRefMapTet4]; tauto,
        fun P => by simp only [det3Vec, PiLp.sub_apply]; ring⟩
    · refine ⟨u₃, u₀, u₁, u₂, ⟨rfl, rfl, rfl⟩,
        by ext x; simp [tetFinset]; tauto,
        by ext x; simp [zhTetFinset, zhRefMapTet4]; tauto,
        fun P => by simp only [det3Vec, PiLp.sub_apply]; ring⟩
    · refine ⟨u₀, u₂, u₁, u₃, ⟨rfl, rfl, rfl⟩,
        by ext x; simp [tetFinset]; tauto,
        by ext x; simp [zhTetFinset, zhRefMapTet4]; tauto,
        fun P => by simp only [det3Vec, PiLp.sub_apply]; ring⟩
    · refine ⟨u₂, u₁, u₀, u₃, ⟨rfl, rfl, rfl⟩,
        by ext x; simp [tetFinset]; tauto,
        by ext x; simp [zhTetFinset, zhRefMapTet4]; tauto,
        fun P => by simp only [det3Vec, PiLp.sub_apply]; ring⟩
    · refine ⟨u₁, u₀, u₂, u₃, ⟨rfl, rfl, rfl⟩,
        by ext x; simp [tetFinset]; tauto,
        by ext x; simp [zhTetFinset, zhRefMapTet4]; tauto,
        fun P => by simp only [det3Vec, PiLp.sub_apply]; ring⟩

  have det3_ne_zero_opp_ne : ∀ {m : ℕ} (P : Fin m → R3) (va vb vc vd : Fin m),
      det3Vec (P vb - P va) (P vc - P va) (P vd - P va) ≠ 0 →
      vd ≠ va ∧ vd ≠ vb ∧ vd ≠ vc := by
    intro m P va vb vc vd hne
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> apply hne <;> simp only [det3Vec, PiLp.sub_apply] <;> ring

  have intra_cramer_false :
      ∀ (K : CombMan3),
        Set.InjOn K.geomMap K.carrier →
        ∀ q₁ ∈ K.tets, ∀ q₂ ∈ K.tets,
        ∀ va vb vc vd₁ vd₂ : Fin K.n,
          ({va, vb, vc, vd₁} : Finset (Fin K.n)) = tetFinset q₁ →
          ({va, vb, vc, vd₂} : Finset (Fin K.n)) = tetFinset q₂ →
          vd₂ ≠ vd₁ →
          det3Vec (K.pos vb - K.pos va) (K.pos vc - K.pos va) (K.pos vd₁ - K.pos va) < 0 →
          det3Vec (K.pos vb - K.pos va) (K.pos vc - K.pos va) (K.pos vd₂ - K.pos va) < 0 →
          False := by
    intro K hInj q₁ hq₁ q₂ hq₂ va vb vc vd₁ vd₂ hset₁ hset₂ hvd_ne hΔ₁ hΔ₂
    obtain ⟨hvd₂_va, hvd₂_vb, hvd₂_vc⟩ := det3_ne_zero_opp_ne K.pos va vb vc vd₂ (ne_of_lt hΔ₂)
    let U : R3 := K.pos vb - K.pos va
    let V : R3 := K.pos vc - K.pos va
    let W₁ : R3 := K.pos vd₁ - K.pos va
    let W₂ : R3 := K.pos vd₂ - K.pos va
    let Δ₁ : ℝ := det3Vec U V W₁
    let Δ₂ : ℝ := det3Vec U V W₂
    have hΔ₁_lt : Δ₁ < 0 := hΔ₁
    have hΔ₂_lt : Δ₂ < 0 := hΔ₂
    have hΔ₁_ne : Δ₁ ≠ 0 := ne_of_lt hΔ₁_lt
    have hCramer0 : Δ₁ * W₂ 0 = det3Vec W₂ V W₁ * U 0 + det3Vec U W₂ W₁ * V 0 + Δ₂ * W₁ 0 := by
      dsimp only [Δ₁, Δ₂, det3Vec]; ring
    have hCramer1 : Δ₁ * W₂ 1 = det3Vec W₂ V W₁ * U 1 + det3Vec U W₂ W₁ * V 1 + Δ₂ * W₁ 1 := by
      dsimp only [Δ₁, Δ₂, det3Vec]; ring
    have hCramer2 : Δ₁ * W₂ 2 = det3Vec W₂ V W₁ * U 2 + det3Vec U W₂ W₁ * V 2 + Δ₂ * W₁ 2 := by
      dsimp only [Δ₁, Δ₂, det3Vec]; ring
    have hCramer_mul : ∀ r : Fin 3,
        Δ₁ * W₂ r = det3Vec W₂ V W₁ * U r + det3Vec U W₂ W₁ * V r + Δ₂ * W₁ r := by
      intro r
      fin_cases r
      · exact hCramer0
      · exact hCramer1
      · exact hCramer2
    let β : ℝ := det3Vec W₂ V W₁ / Δ₁
    let γ : ℝ := det3Vec U W₂ W₁ / Δ₁
    let lam : ℝ := Δ₂ / Δ₁
    have hlam_pos : 0 < lam := div_pos_of_neg_of_neg hΔ₂_lt hΔ₁_lt
    have hW₂_eq : ∀ r : Fin 3,
        K.pos vd₂ r = K.pos va r + β * (K.pos vb r - K.pos va r) +
          γ * (K.pos vc r - K.pos va r) + lam * (K.pos vd₁ r - K.pos va r) := by
      intro r
      have hm := hCramer_mul r
      have hdiv : W₂ r = β * U r + γ * V r + lam * W₁ r := by
        calc W₂ r = (Δ₁ * W₂ r) / Δ₁ := (mul_div_cancel_left₀ (W₂ r) hΔ₁_ne).symm
          _ = (det3Vec W₂ V W₁ * U r + det3Vec U W₂ W₁ * V r + Δ₂ * W₁ r) / Δ₁ := by rw [hm]
          _ = β * U r + γ * V r + lam * W₁ r := by dsimp only [β, γ, lam]; ring
      dsimp only [U, V, W₁, W₂] at hdiv
      simp only [PiLp.sub_apply] at hdiv
      linarith
    let bary4 : ℝ → ℝ → ℝ → ℝ → Fin K.n → Fin K.n → Fin K.n → Fin K.n → (Fin K.n → ℝ) :=
      fun c₀ c₁ c₂ c₃ u₀ u₁ u₂ u₃ i =>
        (if i = u₀ then c₀ else 0) + (if i = u₁ then c₁ else 0) +
        (if i = u₂ then c₂ else 0) + (if i = u₃ then c₃ else 0)
    have hbary4_mem : ∀ (c₀ c₁ c₂ c₃ : ℝ) (u₀ u₁ u₂ u₃ : Fin K.n)
        (q : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → c₀ + c₁ + c₂ + c₃ = 1 →
        q ∈ K.tets → ({u₀, u₁, u₂, u₃} : Finset (Fin K.n)) = tetFinset q →
        bary4 c₀ c₁ c₂ c₃ u₀ u₁ u₂ u₃ ∈ K.carrier := by
      intro c₀ c₁ c₂ c₃ u₀ u₁ u₂ u₃ q hc₀ hc₁ hc₂ hc₃ hsum hq hset
      refine ⟨q, hq, ?_, ?_, ?_⟩
      · intro i
        dsimp only [bary4]
        have h0 : 0 ≤ (if i = u₀ then c₀ else 0) := by split_ifs <;> linarith
        have h1 : 0 ≤ (if i = u₁ then c₁ else 0) := by split_ifs <;> linarith
        have h2 : 0 ≤ (if i = u₂ then c₂ else 0) := by split_ifs <;> linarith
        have h3 : 0 ≤ (if i = u₃ then c₃ else 0) := by split_ifs <;> linarith
        linarith
      · dsimp only [bary4]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact hsum
      · intro i hi
        rw [← hset] at hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rcases hi with ⟨hi₀, hi₁, hi₂, hi₃⟩
        dsimp only [bary4]
        simp [hi₀, hi₁, hi₂, hi₃]
    have hbary4_geom : ∀ (c₀ c₁ c₂ c₃ : ℝ) (u₀ u₁ u₂ u₃ : Fin K.n),
        K.geomMap (bary4 c₀ c₁ c₂ c₃ u₀ u₁ u₂ u₃) =
          c₀ • K.pos u₀ + c₁ • K.pos u₁ + c₂ • K.pos u₂ + c₃ • K.pos u₃ := by
      intro c₀ c₁ c₂ c₃ u₀ u₁ u₂ u₃
      dsimp only [CombMan3.geomMap, bary4]
      simp only [add_smul, ite_smul, zero_smul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    let M_bd : ℝ := 1 + |β| + |γ| + lam
    have hM_gt1 : 1 < M_bd := by
      dsimp only [M_bd]
      linarith [abs_nonneg β, abs_nonneg γ]
    have h6M_pos : 0 < 6 * M_bd := by linarith
    let ε : ℝ := 1 / (6 * M_bd)
    have hε_pos : 0 < ε := one_div_pos.mpr h6M_pos
    have hεM : ε * M_bd = 1 / 6 := by
      dsimp only [ε]
      field_simp [ne_of_gt (lt_trans zero_lt_one hM_gt1)]
    have hε_lt : ε < 1 / 6 := by nlinarith
    let c1a : ℝ := (1 - ε) / 3 + ε * (1 - β - γ - lam)
    let c1b : ℝ := (1 - ε) / 3 + ε * β
    let c1c : ℝ := (1 - ε) / 3 + ε * γ
    let c1d : ℝ := ε * lam
    have hc1a : 0 ≤ c1a := by
      have hbd : 0 ≤ M_bd + (1 - β - γ - lam) := by
        dsimp only [M_bd]
        linarith [le_abs_self β, le_abs_self γ]
      have hmul : 0 ≤ ε * (M_bd + (1 - β - γ - lam)) := mul_nonneg (le_of_lt hε_pos) hbd
      dsimp only [c1a]
      linarith
    have hc1b : 0 ≤ c1b := by
      have hbd : 0 ≤ M_bd + β := by
        dsimp only [M_bd]
        linarith [neg_abs_le β, abs_nonneg γ]
      have hmul : 0 ≤ ε * (M_bd + β) := mul_nonneg (le_of_lt hε_pos) hbd
      dsimp only [c1b]
      linarith
    have hc1c : 0 ≤ c1c := by
      have hbd : 0 ≤ M_bd + γ := by
        dsimp only [M_bd]
        linarith [abs_nonneg β, neg_abs_le γ]
      have hmul : 0 ≤ ε * (M_bd + γ) := mul_nonneg (le_of_lt hε_pos) hbd
      dsimp only [c1c]
      linarith
    have hc1d : 0 ≤ c1d := mul_nonneg (le_of_lt hε_pos) (le_of_lt hlam_pos)
    have hc2_third : 0 ≤ (1 - ε) / 3 := by linarith
    let w₁ := bary4 c1a c1b c1c c1d va vb vc vd₁
    let w₂ := bary4 ((1 - ε) / 3) ((1 - ε) / 3) ((1 - ε) / 3) ε va vb vc vd₂
    have hw₁_mem : w₁ ∈ K.carrier :=
      hbary4_mem c1a c1b c1c c1d va vb vc vd₁ q₁ hc1a hc1b hc1c hc1d
        (by dsimp only [c1a, c1b, c1c, c1d]; ring) hq₁ hset₁
    have hw₂_mem : w₂ ∈ K.carrier :=
      hbary4_mem ((1 - ε) / 3) ((1 - ε) / 3) ((1 - ε) / 3) ε va vb vc vd₂ q₂
        hc2_third hc2_third hc2_third (le_of_lt hε_pos) (by ring) hq₂ hset₂
    have hgeom_eq : K.geomMap w₁ = K.geomMap w₂ := by
      ext r
      dsimp only [w₁, w₂]
      rw [hbary4_geom, hbary4_geom]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hW₂_eq r]
      dsimp only [c1a, c1b, c1c, c1d]
      ring
    have hw_eq : w₁ = w₂ := hInj hw₁_mem hw₂_mem hgeom_eq
    have heval := congrFun hw_eq vd₂
    dsimp only [w₁, w₂, bary4] at heval
    simp only [hvd₂_va, hvd₂_vb, hvd₂_vc, hvd_ne, ↓reduceIte] at heval
    linarith

  have inter_card3 :
      ∀ {n : ℕ} (t₁ t₂ : Fin n × Fin n × Fin n × Fin n)
        (pa pb pc pd : R3) (za zb zc : Fin n → ℝ),
        (zhTetFinset t₁).card = 4 →
        zhTetFinset t₁ ≠ zhTetFinset t₂ →
        det3Vec (pb - pa) (pc - pa) (pd - pa) < 0 →
        za = zhStdTetEmbed n t₁ pa →
        zb = zhStdTetEmbed n t₁ pb →
        zc = zhStdTetEmbed n t₁ pc →
        (∀ j : Fin n, j ∉ zhTetFinset t₂ → za j = 0 ∧ zb j = 0 ∧ zc j = 0) →
        (zhTetFinset t₁ ∩ zhTetFinset t₂).card = 3 ∧
        ∀ j : Fin n, j ∉ zhTetFinset t₁ ∩ zhTetFinset t₂ →
          za j = 0 ∧ zb j = 0 ∧ zc j = 0 := by
    intro n t₁ t₂ pa pb pc pd za zb zc ht₁_card ht_set_ne hΔ₁ hza₁ hzb₁ hzc₁ hOut₂
    let f_N : Finset (Fin n) := zhTetFinset t₁ ∩ zhTetFinset t₂
    have hOut_fN : ∀ j : Fin n, j ∉ f_N → za j = 0 ∧ zb j = 0 ∧ zc j = 0 := by
      intro j hj
      dsimp only [f_N] at hj
      rw [Finset.mem_inter, not_and_or] at hj
      rcases hj with hj₁ | hj₂
      · exact ⟨by rw [hza₁]; exact hEmbed_out n t₁ pa j hj₁,
               by rw [hzb₁]; exact hEmbed_out n t₁ pb j hj₁,
               by rw [hzc₁]; exact hEmbed_out n t₁ pc j hj₁⟩
      · exact hOut₂ j hj₂
    have hSum_fN : (∑ j ∈ f_N, za j) = 1 ∧ (∑ j ∈ f_N, zb j) = 1 ∧ (∑ j ∈ f_N, zc j) = 1 := by
      refine ⟨?_, ?_, ?_⟩
      · calc (∑ j ∈ f_N, za j) = ∑ j ∈ Finset.univ, za j :=
              Finset.sum_subset (Finset.subset_univ f_N) (fun j _ hj => (hOut_fN j hj).1)
          _ = 1 := by rw [hza₁]; exact hEmbed_sum n t₁ pa
      · calc (∑ j ∈ f_N, zb j) = ∑ j ∈ Finset.univ, zb j :=
              Finset.sum_subset (Finset.subset_univ f_N) (fun j _ hj => (hOut_fN j hj).2.1)
          _ = 1 := by rw [hzb₁]; exact hEmbed_sum n t₁ pb
      · calc (∑ j ∈ f_N, zc j) = ∑ j ∈ Finset.univ, zc j :=
              Finset.sum_subset (Finset.subset_univ f_N) (fun j _ hj => (hOut_fN j hj).2.2)
          _ = 1 := by rw [hzc₁]; exact hEmbed_sum n t₁ pc
    obtain ⟨_, hsa1, hsa2, hsa3⟩ := hEmbed_slots n t₁ pa ht₁_card
    obtain ⟨_, hsb1, hsb2, hsb3⟩ := hEmbed_slots n t₁ pb ht₁_card
    obtain ⟨_, hsc1, hsc2, hsc3⟩ := hEmbed_slots n t₁ pc ht₁_card
    have hzb_ne_za : zb ≠ za := by
      intro heq
      have hp0 : pb 0 = pa 0 := by
        calc pb 0 = zb t₁.2.1 := by rw [hzb₁, hsb1]
          _ = za t₁.2.1 := by rw [heq]
          _ = pa 0 := by rw [hza₁, hsa1]
      have hp1 : pb 1 = pa 1 := by
        calc pb 1 = zb t₁.2.2.1 := by rw [hzb₁, hsb2]
          _ = za t₁.2.2.1 := by rw [heq]
          _ = pa 1 := by rw [hza₁, hsa2]
      have hp2 : pb 2 = pa 2 := by
        calc pb 2 = zb t₁.2.2.2 := by rw [hzb₁, hsb3]
          _ = za t₁.2.2.2 := by rw [heq]
          _ = pa 2 := by rw [hza₁, hsa3]
      have hzero : det3Vec (pb - pa) (pc - pa) (pd - pa) = 0 := by
        simp only [det3Vec, PiLp.sub_apply]
        rw [hp0, hp1, hp2]; ring
      exact (ne_of_lt hΔ₁) hzero
    have hfN_le4 : f_N.card ≤ 4 := by
      calc f_N.card ≤ (zhTetFinset t₁).card := Finset.card_le_card Finset.inter_subset_left
        _ = 4 := ht₁_card
    have hfN_ne4 : f_N.card ≠ 4 := by
      intro hc4
      have heq1 : f_N = zhTetFinset t₁ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have heq2 : f_N = zhTetFinset t₂ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right ?_
      · exact ht_set_ne (heq1.symm.trans heq2)
      · calc (zhTetFinset t₂).card = ({t₂.1, t₂.2.1, t₂.2.2.1, t₂.2.2.2} : Finset (Fin n)).card := rfl
          _ ≤ ({t₂.2.1, t₂.2.2.1, t₂.2.2.2} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
          _ ≤ 3 + 1 := Nat.add_le_add_right Finset.card_le_three 1
          _ = f_N.card := hc4.symm
    have hfN_ne0 : f_N.card ≠ 0 := by
      intro hc0
      rw [Finset.card_eq_zero] at hc0
      have hs := hSum_fN.1
      rw [hc0, Finset.sum_empty] at hs
      norm_num at hs
    have hfN_ne1 : f_N.card ≠ 1 := by
      intro hc1
      obtain ⟨m₀, hm₀⟩ := Finset.card_eq_one.mp hc1
      have hza_m₀ : za m₀ = 1 := by
        have hs := hSum_fN.1; rw [hm₀, Finset.sum_singleton] at hs; exact hs
      have hzb_m₀ : zb m₀ = 1 := by
        have hs := hSum_fN.2.1; rw [hm₀, Finset.sum_singleton] at hs; exact hs
      apply hzb_ne_za
      funext j
      rcases eq_or_ne j m₀ with rfl | hj
      · rw [hzb_m₀, hza_m₀]
      · have hj_out : j ∉ f_N := by rw [hm₀, Finset.mem_singleton]; exact hj
        rw [(hOut_fN j hj_out).2.1, (hOut_fN j hj_out).1]
    have hfN_ne2 : f_N.card ≠ 2 := by
      intro hc2
      obtain ⟨m₀, m₁, hm₀₁, hm₀₁_eq⟩ := Finset.card_eq_two.mp hc2
      have hza_pair : za m₀ + za m₁ = 1 := by
        have hs := hSum_fN.1; rw [hm₀₁_eq, Finset.sum_pair hm₀₁] at hs; exact hs
      have hzb_pair : zb m₀ + zb m₁ = 1 := by
        have hs := hSum_fN.2.1; rw [hm₀₁_eq, Finset.sum_pair hm₀₁] at hs; exact hs
      have hzc_pair : zc m₀ + zc m₁ = 1 := by
        have hs := hSum_fN.2.2; rw [hm₀₁_eq, Finset.sum_pair hm₀₁] at hs; exact hs
      let β₀ : ℝ := zb m₀ - za m₀
      let γ₀ : ℝ := zc m₀ - za m₀
      have hβ₀ : β₀ ≠ 0 := by
        intro h0
        apply hzb_ne_za
        funext j
        rcases eq_or_ne j m₀ with rfl | hj0
        · dsimp only [β₀] at h0; linarith
        · rcases eq_or_ne j m₁ with rfl | hj1
          · dsimp only [β₀] at h0; linarith
          · have hj_out : j ∉ f_N := by rw [hm₀₁_eq]; simp [hj0, hj1]
            rw [(hOut_fN j hj_out).2.1, (hOut_fN j hj_out).1]
      have hprop : ∀ j : Fin n, β₀ * (zc j - za j) = γ₀ * (zb j - za j) := by
        intro j
        by_cases hj0 : j = m₀
        · rw [hj0]; dsimp only [β₀, γ₀]; ring
        · by_cases hj1 : j = m₁
          · rw [hj1]
            have hb1 : zb m₁ - za m₁ = -β₀ := by dsimp only [β₀]; linarith
            have hc1 : zc m₁ - za m₁ = -γ₀ := by dsimp only [γ₀]; linarith
            rw [hc1, hb1]; ring
          · have hj_out : j ∉ f_N := by rw [hm₀₁_eq]; simp [hj0, hj1]
            rcases hOut_fN j hj_out with ⟨ha_j, hb_j, hc_j⟩
            rw [ha_j, hb_j, hc_j]; ring
      have hr0 : β₀ * (pc 0 - pa 0) = γ₀ * (pb 0 - pa 0) := by
        have hp := hprop t₁.2.1; rw [hza₁, hzb₁, hzc₁, hsa1, hsb1, hsc1] at hp; exact hp
      have hr1 : β₀ * (pc 1 - pa 1) = γ₀ * (pb 1 - pa 1) := by
        have hp := hprop t₁.2.2.1; rw [hza₁, hzb₁, hzc₁, hsa2, hsb2, hsc2] at hp; exact hp
      have hr2 : β₀ * (pc 2 - pa 2) = γ₀ * (pb 2 - pa 2) := by
        have hp := hprop t₁.2.2.2; rw [hza₁, hzb₁, hzc₁, hsa3, hsb3, hsc3] at hp; exact hp
      have hmul0 : β₀ * det3Vec (pb - pa) (pc - pa) (pd - pa) = 0 := by
        simp only [det3Vec, PiLp.sub_apply]
        calc β₀ * ((pb 0 - pa 0) * ((pc 1 - pa 1) * (pd 2 - pa 2) - (pc 2 - pa 2) * (pd 1 - pa 1)) -
                   (pb 1 - pa 1) * ((pc 0 - pa 0) * (pd 2 - pa 2) - (pc 2 - pa 2) * (pd 0 - pa 0)) +
                   (pb 2 - pa 2) * ((pc 0 - pa 0) * (pd 1 - pa 1) - (pc 1 - pa 1) * (pd 0 - pa 0)))
            = (pb 0 - pa 0) * ((β₀ * (pc 1 - pa 1)) * (pd 2 - pa 2) - (β₀ * (pc 2 - pa 2)) * (pd 1 - pa 1)) -
              (pb 1 - pa 1) * ((β₀ * (pc 0 - pa 0)) * (pd 2 - pa 2) - (β₀ * (pc 2 - pa 2)) * (pd 0 - pa 0)) +
              (pb 2 - pa 2) * ((β₀ * (pc 0 - pa 0)) * (pd 1 - pa 1) - (β₀ * (pc 1 - pa 1)) * (pd 0 - pa 0)) := by ring
          _ = 0 := by rw [hr0, hr1, hr2]; ring
      exact mul_ne_zero hβ₀ (ne_of_lt hΔ₁) hmul0
    have hfN_card3 : f_N.card = 3 := by omega
    exact ⟨hfN_card3, hOut_fN⟩

  have evenCycle3_dichotomy :
      ∀ {n : ℕ} (u v w x₀ x₁ x₂ : Fin n),
        x₀ ∈ ({u, v, w} : Finset (Fin n)) →
        x₁ ∈ ({u, v, w} : Finset (Fin n)) →
        x₂ ∈ ({u, v, w} : Finset (Fin n)) →
        x₀ ≠ x₁ → x₀ ≠ x₂ → x₁ ≠ x₂ →
        zhEvenCycle3 u v w x₀ x₁ x₂ = true ∨
        zhEvenCycle3 u v w x₀ x₂ x₁ = true := by
    intro n u v w x₀ x₁ x₂ hx₀ hx₁ hx₂ h01 h02 h12
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₀ hx₁ hx₂
    simp only [zhEvenCycle3, decide_eq_true_eq]
    rcases hx₀ with rfl | rfl | rfl <;>
      rcases hx₁ with rfl | rfl | rfl <;>
      rcases hx₂ with rfl | rfl | rfl <;>
      tauto

  have tet_three_subset_orient_dichotomy :
      ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) (m₀ m₁ m₂ : Fin n),
        (zhTetFinset t).card = 4 →
        m₀ ≠ m₁ → m₀ ≠ m₂ → m₁ ≠ m₂ →
        ({m₀, m₁, m₂} : Finset (Fin n)) ⊆ zhTetFinset t →
        zhTetHasOrientedFace t m₀ m₁ m₂ = true ∨
        zhTetHasOrientedFace t m₀ m₂ m₁ = true := by
    intro n ⟨u₀, u₁, u₂, u₃⟩ m₀ m₁ m₂ hcard h01 h02 h12 hsub
    have hlt : ({m₀, m₁, m₂} : Finset (Fin n)).card < (zhTetFinset (u₀, u₁, u₂, u₃)).card := by
      calc ({m₀, m₁, m₂} : Finset (Fin n)).card ≤ 3 := Finset.card_le_three
        _ < 4 := by omega
        _ = (zhTetFinset (u₀, u₁, u₂, u₃)).card := hcard.symm
    have hsdiff : (zhTetFinset (u₀, u₁, u₂, u₃) \ {m₀, m₁, m₂}).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hle
      have hcard_le := Finset.card_le_card hle
      omega
    obtain ⟨d, hd⟩ := hsdiff
    rw [Finset.mem_sdiff] at hd
    rcases hd with ⟨hd_in, hd_out⟩
    have hm₀ : m₀ ∈ zhTetFinset (u₀, u₁, u₂, u₃) := hsub (by simp)
    have hm₁ : m₁ ∈ zhTetFinset (u₀, u₁, u₂, u₃) := hsub (by simp)
    have hm₂ : m₂ ∈ zhTetFinset (u₀, u₁, u₂, u₃) := hsub (by simp)
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hd_in hd_out hm₀ hm₁ hm₂
    rw [zhTetHasOrientedFace, zhTetHasOrientedFace]
    simp only [Bool.or_eq_true]
    rcases hd_in with rfl | rfl | rfl | rfl
    · have hx₀ : m₀ ∈ ({u₁, u₂, u₃} : Finset (Fin n)) := by simp; tauto
      have hx₁ : m₁ ∈ ({u₁, u₂, u₃} : Finset (Fin n)) := by simp; tauto
      have hx₂ : m₂ ∈ ({u₁, u₂, u₃} : Finset (Fin n)) := by simp; tauto
      rcases evenCycle3_dichotomy u₁ u₂ u₃ m₀ m₁ m₂ hx₀ hx₁ hx₂ h01 h02 h12 with h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inr (Or.inl (Or.inl (Or.inl h)))
    · have hx₀ : m₀ ∈ ({u₀, u₃, u₂} : Finset (Fin n)) := by simp; tauto
      have hx₁ : m₁ ∈ ({u₀, u₃, u₂} : Finset (Fin n)) := by simp; tauto
      have hx₂ : m₂ ∈ ({u₀, u₃, u₂} : Finset (Fin n)) := by simp; tauto
      rcases evenCycle3_dichotomy u₀ u₃ u₂ m₀ m₁ m₂ hx₀ hx₁ hx₂ h01 h02 h12 with h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inr (Or.inl (Or.inl (Or.inr h)))
    · have hx₀ : m₀ ∈ ({u₀, u₁, u₃} : Finset (Fin n)) := by simp; tauto
      have hx₁ : m₁ ∈ ({u₀, u₁, u₃} : Finset (Fin n)) := by simp; tauto
      have hx₂ : m₂ ∈ ({u₀, u₁, u₃} : Finset (Fin n)) := by simp; tauto
      rcases evenCycle3_dichotomy u₀ u₁ u₃ m₀ m₁ m₂ hx₀ hx₁ hx₂ h01 h02 h12 with h | h
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr (Or.inl (Or.inr h))
    · have hx₀ : m₀ ∈ ({u₀, u₂, u₁} : Finset (Fin n)) := by simp; tauto
      have hx₁ : m₁ ∈ ({u₀, u₂, u₁} : Finset (Fin n)) := by simp; tauto
      have hx₂ : m₂ ∈ ({u₀, u₂, u₁} : Finset (Fin n)) := by simp; tauto
      rcases evenCycle3_dichotomy u₀ u₂ u₁ m₀ m₁ m₂ hx₀ hx₁ hx₂ h01 h02 h12 with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)

  have det3_pullback_of_orientedFace :
      ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) (x₀ x₁ x₂ : Fin n)
        (pa pb pc pd : R3),
        (zhTetFinset t).card = 4 →
        zhTetHasOrientedFace t x₀ x₁ x₂ = true →
        pd ∈ stdTetSet3 →
        (∀ j : Fin n, j ∉ ({x₀, x₁, x₂} : Finset (Fin n)) →
          zhStdTetEmbed n t pa j = 0 ∧
          zhStdTetEmbed n t pb j = 0 ∧
          zhStdTetEmbed n t pc j = 0) →
        ∃ x₃ : Fin n,
          0 ≤ zhStdTetEmbed n t pd x₃ ∧
          det3Vec (pb - pa) (pc - pa) (pd - pa) =
            -zhStdTetEmbed n t pd x₃ *
              ((zhStdTetEmbed n t pb x₁ - zhStdTetEmbed n t pa x₁) *
               (zhStdTetEmbed n t pc x₂ - zhStdTetEmbed n t pa x₂) -
               (zhStdTetEmbed n t pb x₂ - zhStdTetEmbed n t pa x₂) *
               (zhStdTetEmbed n t pc x₁ - zhStdTetEmbed n t pa x₁)) := by
    intro n ⟨u₀, u₁, u₂, u₃⟩ x₀ x₁ x₂ pa pb pc pd hcard hFace hpd hOut
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := card4_distinct (u₀, u₁, u₂, u₃) hcard
    obtain ⟨hsa0, hsa1, hsa2, hsa3⟩ := hEmbed_slots n (u₀, u₁, u₂, u₃) pa hcard
    obtain ⟨hsb0, hsb1, hsb2, hsb3⟩ := hEmbed_slots n (u₀, u₁, u₂, u₃) pb hcard
    obtain ⟨hsc0, hsc1, hsc2, hsc3⟩ := hEmbed_slots n (u₀, u₁, u₂, u₃) pc hcard
    obtain ⟨hsd0, hsd1, hsd2, hsd3⟩ := hEmbed_slots n (u₀, u₁, u₂, u₃) pd hcard
    have hnn : ∀ j : Fin n, 0 ≤ zhStdTetEmbed n (u₀, u₁, u₂, u₃) pd j :=
      fun j => hEmbed_nonneg n (u₀, u₁, u₂, u₃) pd j hpd
    dsimp only at h01 h02 h03 h12 h13 h23 hsa0 hsa1 hsa2 hsa3 hsb0 hsb1 hsb2 hsb3 hsc0 hsc1 hsc2 hsc3 hsd0 hsd1 hsd2 hsd3
    rw [zhTetHasOrientedFace] at hFace
    simp only [Bool.or_eq_true] at hFace
    simp only [zhEvenCycle3, decide_eq_true_eq] at hFace
    rcases hFace with (((h | h | h) | (h | h | h)) | (h | h | h)) | (h | h | h) <;>
      rcases h with ⟨rfl, rfl, rfl⟩
    · obtain ⟨ha0, hb0, hc0⟩ := hOut u₀ (by simp [h01, h02, h03])
      rw [hsa0] at ha0; rw [hsb0] at hb0; rw [hsc0] at hc0
      have hpa : pa 0 = 1 - pa 1 - pa 2 := by linarith
      have hpb : pb 0 = 1 - pb 1 - pb 2 := by linarith
      have hpc : pc 0 = 1 - pc 1 - pc 2 := by linarith
      refine ⟨u₀, hnn u₀, ?_⟩
      rw [hsd0, hsb2, hsa2, hsc3, hsa3, hsb3, hsc2]
      simp only [det3Vec, PiLp.sub_apply]
      rw [hpa, hpb, hpc]; ring
    · obtain ⟨ha0, hb0, hc0⟩ := hOut u₀ (by simp [h01, h02, h03])
      rw [hsa0] at ha0; rw [hsb0] at hb0; rw [hsc0] at hc0
      have hpa : pa 0 = 1 - pa 1 - pa 2 := by linarith
      have hpb : pb 0 = 1 - pb 1 - pb 2 := by linarith
      have hpc : pc 0 = 1 - pc 1 - pc 2 := by linarith
      refine ⟨u₀, hnn u₀, ?_⟩
      rw [hsd0, hsb3, hsa3, hsc1, hsa1, hsb1, hsc3]
      simp only [det3Vec, PiLp.sub_apply]
      rw [hpa, hpb, hpc]; ring
    · obtain ⟨ha0, hb0, hc0⟩ := hOut u₀ (by simp [h01, h02, h03])
      rw [hsa0] at ha0; rw [hsb0] at hb0; rw [hsc0] at hc0
      have hpa : pa 0 = 1 - pa 1 - pa 2 := by linarith
      have hpb : pb 0 = 1 - pb 1 - pb 2 := by linarith
      have hpc : pc 0 = 1 - pc 1 - pc 2 := by linarith
      refine ⟨u₀, hnn u₀, ?_⟩
      rw [hsd0, hsb1, hsa1, hsc2, hsa2, hsb2, hsc1]
      simp only [det3Vec, PiLp.sub_apply]
      rw [hpa, hpb, hpc]; ring
    · obtain ⟨ha1, hb1, hc1⟩ := hOut u₁ (by simp [Ne.symm h01, h12, h13])
      rw [hsa1] at ha1; rw [hsb1] at hb1; rw [hsc1] at hc1
      refine ⟨u₁, hnn u₁, ?_⟩
      rw [hsd1, hsb3, hsa3, hsc2, hsa2, hsb2, hsc3]
      simp only [det3Vec, PiLp.sub_apply]
      rw [ha1, hb1, hc1]; ring
    · obtain ⟨ha1, hb1, hc1⟩ := hOut u₁ (by simp [Ne.symm h01, h12, h13])
      rw [hsa1] at ha1; rw [hsb1] at hb1; rw [hsc1] at hc1
      refine ⟨u₁, hnn u₁, ?_⟩
      rw [hsd1, hsb2, hsa2, hsc0, hsa0, hsb0, hsc2]
      simp only [det3Vec, PiLp.sub_apply]
      rw [ha1, hb1, hc1]; ring
    · obtain ⟨ha1, hb1, hc1⟩ := hOut u₁ (by simp [Ne.symm h01, h12, h13])
      rw [hsa1] at ha1; rw [hsb1] at hb1; rw [hsc1] at hc1
      refine ⟨u₁, hnn u₁, ?_⟩
      rw [hsd1, hsb0, hsa0, hsc3, hsa3, hsb3, hsc0]
      simp only [det3Vec, PiLp.sub_apply]
      rw [ha1, hb1, hc1]; ring
    · obtain ⟨ha2, hb2, hc2⟩ := hOut u₂ (by simp [Ne.symm h02, Ne.symm h12, h23])
      rw [hsa2] at ha2; rw [hsb2] at hb2; rw [hsc2] at hc2
      refine ⟨u₂, hnn u₂, ?_⟩
      rw [hsd2, hsb1, hsa1, hsc3, hsa3, hsb3, hsc1]
      simp only [det3Vec, PiLp.sub_apply]
      rw [ha2, hb2, hc2]; ring
    · obtain ⟨ha2, hb2, hc2⟩ := hOut u₂ (by simp [Ne.symm h02, Ne.symm h12, h23])
      rw [hsa2] at ha2; rw [hsb2] at hb2; rw [hsc2] at hc2
      refine ⟨u₂, hnn u₂, ?_⟩
      rw [hsd2, hsb3, hsa3, hsc0, hsa0, hsb0, hsc3]
      simp only [det3Vec, PiLp.sub_apply]
      rw [ha2, hb2, hc2]; ring
    · obtain ⟨ha2, hb2, hc2⟩ := hOut u₂ (by simp [Ne.symm h02, Ne.symm h12, h23])
      rw [hsa2] at ha2; rw [hsb2] at hb2; rw [hsc2] at hc2
      refine ⟨u₂, hnn u₂, ?_⟩
      rw [hsd2, hsb0, hsa0, hsc1, hsa1, hsb1, hsc0]
      simp only [det3Vec, PiLp.sub_apply]
      rw [ha2, hb2, hc2]; ring
    · obtain ⟨ha3, hb3, hc3⟩ := hOut u₃ (by simp [Ne.symm h03, Ne.symm h13, Ne.symm h23])
      rw [hsa3] at ha3; rw [hsb3] at hb3; rw [hsc3] at hc3
      refine ⟨u₃, hnn u₃, ?_⟩
      rw [hsd3, hsb2, hsa2, hsc1, hsa1, hsb1, hsc2]
      simp only [det3Vec, PiLp.sub_apply]
      rw [ha3, hb3, hc3]; ring
    · obtain ⟨ha3, hb3, hc3⟩ := hOut u₃ (by simp [Ne.symm h03, Ne.symm h13, Ne.symm h23])
      rw [hsa3] at ha3; rw [hsb3] at hb3; rw [hsc3] at hc3
      refine ⟨u₃, hnn u₃, ?_⟩
      rw [hsd3, hsb1, hsa1, hsc0, hsa0, hsb0, hsc1]
      simp only [det3Vec, PiLp.sub_apply]
      rw [ha3, hb3, hc3]; ring
    · obtain ⟨ha3, hb3, hc3⟩ := hOut u₃ (by simp [Ne.symm h03, Ne.symm h13, Ne.symm h23])
      rw [hsa3] at ha3; rw [hsb3] at hb3; rw [hsc3] at hc3
      refine ⟨u₃, hnn u₃, ?_⟩
      rw [hsd3, hsb0, hsa0, hsc2, hsa2, hsb2, hsc0]
      simp only [det3Vec, PiLp.sub_apply]
      rw [ha3, hb3, hc3]; ring

  have inter_tet_false :
      ∀ {n : ℕ} (t₁ t₂ : Fin n × Fin n × Fin n × Fin n)
        (pa₁ pb₁ pc₁ pd₁ pa₂ pb₂ pc₂ pd₂ : R3)
        (za zb zc : Fin n → ℝ),
        (zhTetFinset t₁).card = 4 →
        (zhTetFinset t₂).card = 4 →
        zhTetFinset t₁ ≠ zhTetFinset t₂ →
        (∀ x₀ x₁ x₂ : Fin n,
          ¬ (zhTetHasOrientedFace t₁ x₀ x₁ x₂ = true ∧
             zhTetHasOrientedFace t₂ x₀ x₁ x₂ = true)) →
        pd₁ ∈ stdTetSet3 →
        pd₂ ∈ stdTetSet3 →
        det3Vec (pb₁ - pa₁) (pc₁ - pa₁) (pd₁ - pa₁) < 0 →
        det3Vec (pb₂ - pa₂) (pc₂ - pa₂) (pd₂ - pa₂) < 0 →
        za = zhStdTetEmbed n t₁ pa₁ →
        zb = zhStdTetEmbed n t₁ pb₁ →
        zc = zhStdTetEmbed n t₁ pc₁ →
        za = zhStdTetEmbed n t₂ pa₂ →
        zb = zhStdTetEmbed n t₂ pb₂ →
        zc = zhStdTetEmbed n t₂ pc₂ →
        False := by
    intro n t₁ t₂ pa₁ pb₁ pc₁ pd₁ pa₂ pb₂ pc₂ pd₂ za zb zc
      ht₁_card ht₂_card ht_set_ne hCoarseCoh hpd₁ hpd₂ hΔ₁ hΔ₂
      hza₁ hzb₁ hzc₁ hza₂ hzb₂ hzc₂
    have hOut₂ : ∀ j : Fin n, j ∉ zhTetFinset t₂ → za j = 0 ∧ zb j = 0 ∧ zc j = 0 :=
      fun j hj => ⟨by rw [hza₂]; exact hEmbed_out n t₂ pa₂ j hj,
                   by rw [hzb₂]; exact hEmbed_out n t₂ pb₂ j hj,
                   by rw [hzc₂]; exact hEmbed_out n t₂ pc₂ j hj⟩
    obtain ⟨hfN_card3, hOut_fN⟩ :=
      inter_card3 t₁ t₂ pa₁ pb₁ pc₁ pd₁ za zb zc ht₁_card ht_set_ne hΔ₁ hza₁ hzb₁ hzc₁ hOut₂
    obtain ⟨m₀, m₁, m₂, hm01, hm02, hm12, hfN_eq⟩ := Finset.card_eq_three.mp hfN_card3
    have hsub₁ : ({m₀, m₁, m₂} : Finset (Fin n)) ⊆ zhTetFinset t₁ := by
      rw [← hfN_eq]; exact Finset.inter_subset_left
    have hsub₂ : ({m₀, m₁, m₂} : Finset (Fin n)) ⊆ zhTetFinset t₂ := by
      rw [← hfN_eq]; exact Finset.inter_subset_right
    have hOri₁ := tet_three_subset_orient_dichotomy t₁ m₀ m₁ m₂ ht₁_card hm01 hm02 hm12 hsub₁
    have hOri₂ := tet_three_subset_orient_dichotomy t₂ m₀ m₁ m₂ ht₂_card hm01 hm02 hm12 hsub₂
    have hOut_123 : ∀ j : Fin n, j ∉ ({m₀, m₁, m₂} : Finset (Fin n)) →
        zhStdTetEmbed n t₁ pa₁ j = 0 ∧
        zhStdTetEmbed n t₁ pb₁ j = 0 ∧
        zhStdTetEmbed n t₁ pc₁ j = 0 := by
      intro j hj
      rw [← hza₁, ← hzb₁, ← hzc₁]
      rw [← hfN_eq] at hj
      exact hOut_fN j hj
    have hOut_123_t₂ : ∀ j : Fin n, j ∉ ({m₀, m₁, m₂} : Finset (Fin n)) →
        zhStdTetEmbed n t₂ pa₂ j = 0 ∧
        zhStdTetEmbed n t₂ pb₂ j = 0 ∧
        zhStdTetEmbed n t₂ pc₂ j = 0 := by
      intro j hj
      rw [← hza₂, ← hzb₂, ← hzc₂]
      rw [← hfN_eq] at hj
      exact hOut_fN j hj
    have hSetSwap : ({m₀, m₂, m₁} : Finset (Fin n)) = {m₀, m₁, m₂} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hOut_132 : ∀ j : Fin n, j ∉ ({m₀, m₂, m₁} : Finset (Fin n)) →
        zhStdTetEmbed n t₁ pa₁ j = 0 ∧
        zhStdTetEmbed n t₁ pb₁ j = 0 ∧
        zhStdTetEmbed n t₁ pc₁ j = 0 := by
      intro j hj; rw [hSetSwap] at hj; exact hOut_123 j hj
    have hOut_132_t₂ : ∀ j : Fin n, j ∉ ({m₀, m₂, m₁} : Finset (Fin n)) →
        zhStdTetEmbed n t₂ pa₂ j = 0 ∧
        zhStdTetEmbed n t₂ pb₂ j = 0 ∧
        zhStdTetEmbed n t₂ pc₂ j = 0 := by
      intro j hj; rw [hSetSwap] at hj; exact hOut_123_t₂ j hj
    let Δ₂D : ℝ := (zb m₁ - za m₁) * (zc m₂ - za m₂) - (zb m₂ - za m₂) * (zc m₁ - za m₁)
    have hProd_pos : 0 < det3Vec (pb₁ - pa₁) (pc₁ - pa₁) (pd₁ - pa₁) *
        det3Vec (pb₂ - pa₂) (pc₂ - pa₂) (pd₂ - pa₂) :=
      mul_pos_of_neg_of_neg hΔ₁ hΔ₂
    rcases hOri₁ with hO1_pos | hO1_neg <;> rcases hOri₂ with hO2_pos | hO2_neg
    · exact hCoarseCoh m₀ m₁ m₂ ⟨hO1_pos, hO2_pos⟩
    · obtain ⟨x₃₁, hx₃₁_nn, hFac₁⟩ :=
        det3_pullback_of_orientedFace t₁ m₀ m₁ m₂ pa₁ pb₁ pc₁ pd₁ ht₁_card hO1_pos hpd₁ hOut_123
      obtain ⟨x₃₂, hx₃₂_nn, hFac₂⟩ :=
        det3_pullback_of_orientedFace t₂ m₀ m₂ m₁ pa₂ pb₂ pc₂ pd₂ ht₂_card hO2_neg hpd₂ hOut_132_t₂
      rw [← hza₁, ← hzb₁, ← hzc₁] at hFac₁
      rw [← hza₂, ← hzb₂, ← hzc₂] at hFac₂
      have hProd_eq : det3Vec (pb₁ - pa₁) (pc₁ - pa₁) (pd₁ - pa₁) *
          det3Vec (pb₂ - pa₂) (pc₂ - pa₂) (pd₂ - pa₂) =
          -(zhStdTetEmbed n t₁ pd₁ x₃₁ * zhStdTetEmbed n t₂ pd₂ x₃₂ * Δ₂D ^ 2) := by
        rw [hFac₁, hFac₂]; dsimp only [Δ₂D]; ring
      have hProd_le : det3Vec (pb₁ - pa₁) (pc₁ - pa₁) (pd₁ - pa₁) *
          det3Vec (pb₂ - pa₂) (pc₂ - pa₂) (pd₂ - pa₂) ≤ 0 := by
        rw [hProd_eq]
        exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hx₃₁_nn hx₃₂_nn) (sq_nonneg Δ₂D))
      linarith
    · obtain ⟨x₃₁, hx₃₁_nn, hFac₁⟩ :=
        det3_pullback_of_orientedFace t₁ m₀ m₂ m₁ pa₁ pb₁ pc₁ pd₁ ht₁_card hO1_neg hpd₁ hOut_132
      obtain ⟨x₃₂, hx₃₂_nn, hFac₂⟩ :=
        det3_pullback_of_orientedFace t₂ m₀ m₁ m₂ pa₂ pb₂ pc₂ pd₂ ht₂_card hO2_pos hpd₂ hOut_123_t₂
      rw [← hza₁, ← hzb₁, ← hzc₁] at hFac₁
      rw [← hza₂, ← hzb₂, ← hzc₂] at hFac₂
      have hProd_eq : det3Vec (pb₁ - pa₁) (pc₁ - pa₁) (pd₁ - pa₁) *
          det3Vec (pb₂ - pa₂) (pc₂ - pa₂) (pd₂ - pa₂) =
          -(zhStdTetEmbed n t₁ pd₁ x₃₁ * zhStdTetEmbed n t₂ pd₂ x₃₂ * Δ₂D ^ 2) := by
        rw [hFac₁, hFac₂]; dsimp only [Δ₂D]; ring
      have hProd_le : det3Vec (pb₁ - pa₁) (pc₁ - pa₁) (pd₁ - pa₁) *
          det3Vec (pb₂ - pa₂) (pc₂ - pa₂) (pd₂ - pa₂) ≤ 0 := by
        rw [hProd_eq]
        exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hx₃₁_nn hx₃₂_nn) (sq_nonneg Δ₂D))
      linarith
    · exact hCoarseCoh m₀ m₂ m₁ ⟨hO1_neg, hO2_neg⟩

  intro hArrPoset N Λ hManN hGlue N' hNodup q'₁ hq'₁ q'₂ hq'₂ hq'_ne a b c ⟨hFace₁, hFace₂⟩
  have hq'₁_mem : q'₁ ∈ N.tets.attach.flatMap (fun ⟨t, ht⟩ =>
      (ssbcTetComb N Λ t).tets.map (zhRefMapTet4 (ssbcVertIdx N Λ t ht))) := hq'₁
  rcases List.mem_flatMap.mp hq'₁_mem with ⟨⟨t₁, ht₁⟩, _, hq'₁_map⟩
  rcases List.mem_map.mp hq'₁_map with ⟨q₁, hq₁, hq'₁_eq⟩
  have hq'₂_mem : q'₂ ∈ N.tets.attach.flatMap (fun ⟨t, ht⟩ =>
      (ssbcTetComb N Λ t).tets.map (zhRefMapTet4 (ssbcVertIdx N Λ t ht))) := hq'₂
  rcases List.mem_flatMap.mp hq'₂_mem with ⟨⟨t₂, ht₂⟩, _, hq'₂_map⟩
  rcases List.mem_map.mp hq'₂_map with ⟨q₂, hq₂, hq'₂_eq⟩

  have hFace₁' : zhTetHasOrientedFace (zhRefMapTet4 (ssbcVertIdx N Λ t₁ ht₁) q₁) a b c = true :=
    (congrArg (fun q => zhTetHasOrientedFace q a b c) hq'₁_eq).trans hFace₁
  have hFace₂' : zhTetHasOrientedFace (zhRefMapTet4 (ssbcVertIdx N Λ t₂ ht₂) q₂) a b c = true :=
    (congrArg (fun q => zhTetHasOrientedFace q a b c) hq'₂_eq).trans hFace₂

  obtain ⟨va₁, vb₁, vc₁, vd₁, ⟨hva₁, hvb₁, hvc₁⟩, hq₁_set, hq'₁_set, hPull₁⟩ :=
    orientedFace_mapTet4_pullback (ssbcVertIdx N Λ t₁ ht₁) q₁ a b c hFace₁'
  obtain ⟨va₂, vb₂, vc₂, vd₂, ⟨hva₂, hvb₂, hvc₂⟩, hq₂_set, hq'₂_set, hPull₂⟩ :=
    orientedFace_mapTet4_pullback (ssbcVertIdx N Λ t₂ ht₂) q₂ a b c hFace₂'
  have hq'₁_finset : ({a, b, c, ssbcVertIdx N Λ t₁ ht₁ vd₁} :
      Finset (Fin (ssbcActiveGlobVerts N Λ).card)) = zhTetFinset q'₁ :=
    hq'₁_set.trans (congrArg zhTetFinset hq'₁_eq)
  have hq'₂_finset : ({a, b, c, ssbcVertIdx N Λ t₂ ht₂ vd₂} :
      Finset (Fin (ssbcActiveGlobVerts N Λ).card)) = zhTetFinset q'₂ :=
    hq'₂_set.trans (congrArg zhTetFinset hq'₂_eq)

  have hd_ne : ssbcVertIdx N Λ t₁ ht₁ vd₁ ≠ ssbcVertIdx N Λ t₂ ht₂ vd₂ := by
    intro hd_eq
    have h12 : ({a, b, c, ssbcVertIdx N Λ t₁ ht₁ vd₁} :
        Finset (Fin (ssbcActiveGlobVerts N Λ).card)) =
        {a, b, c, ssbcVertIdx N Λ t₂ ht₂ vd₂} :=
      congrArg (fun x => ({a, b, c, x} : Finset (Fin (ssbcActiveGlobVerts N Λ).card))) hd_eq
    have hset_eq : zhTetFinset q'₁ = zhTetFinset q'₂ :=
      hq'₁_finset.symm.trans (h12.trans hq'₂_finset)
    exact hq'_ne (List.inj_on_of_nodup_map hNodup hq'₁ hq'₂ hset_eq)

  have hTetProps : ∀ (t : Fin N.n × Fin N.n × Fin N.n × Fin N.n), t ∈ N.tets →
      let K_t := ssbcTetComb N Λ t
      (∀ q ∈ K_t.tets,
        0 < det3Vec (K_t.pos q.2.1 - K_t.pos q.1)
          (K_t.pos q.2.2.1 - K_t.pos q.1) (K_t.pos q.2.2.2 - K_t.pos q.1)) ∧
      Set.InjOn K_t.geomMap K_t.carrier ∧
      (∀ v : Fin K_t.n, K_t.pos v ∈ stdTetSet3) := by
    intro t ht
    have hGrid_t : HasCubeGridPlanes (ssbcTetPlanes N Λ t) 2 1 := hGlue.1 t ht
    have hCh_all := hGlue.2.1 t ht
    have hCh_real3 : ∀ τ ∈ ssbcTetChambers N Λ t,
        τ ∈ arrRealizable (ssbcTetPlanes N Λ t) 2 ∧ arrRank (ssbcTetPlanes N Λ t) τ = 3 :=
      fun τ hτ => ⟨(hCh_all.2.1 τ hτ).1, (hCh_all.2.1 τ hτ).2.1⟩
    obtain ⟨_, _, _, _, hArr5, _, _, _, _, hArr10, _, _, _, _, _, _, _, _, _, _, hArr21⟩ :=
      hArrPoset (ssbcTetPlanes N Λ t) 2 1 hGrid_t
    obtain ⟨hK1, _, _, hK4, _, _, _, hK8, hK9, _⟩ :=
      hArr21 (ssbcTetChambers N Λ t) hCh_all.1 hCh_real3
    refine ⟨hK8, hK9, ?_⟩
    intro v
    have hv4 := hK4 v
    obtain ⟨hσ_real, τ₃, hτ₃_ch, hle_στ₃⟩ :=
      (hK1 (arrVertOf (ssbcTetPlanes N Λ t) 2 (ssbcTetChambers N Λ t) v)).mp hv4.1
    have hbary_rel := (hArr10 _ hσ_real).2.2.1
    have hτ₃_props := hCh_all.2.1 τ₃ hτ₃_ch
    have hle_pt : arrSignLe (arrPtSign (ssbcTetPlanes N Λ t)
        (arrBary (ssbcTetPlanes N Λ t) 2
          (arrVertOf (ssbcTetPlanes N Λ t) 2 (ssbcTetChambers N Λ t) v))) τ₃ :=
      hbary_rel.2.symm ▸ hle_στ₃
    have hbary_face := (hArr5 τ₃ hτ₃_props.1 _ hbary_rel.1).mpr hle_pt
    exact hv4.2.symm ▸ hτ₃_props.2.2.2 hbary_face

  obtain ⟨hPosDet₁, hInj₁, hInStd₁⟩ := hTetProps t₁ ht₁
  obtain ⟨hPosDet₂, _, hInStd₂⟩ := hTetProps t₂ ht₂
  have hΔ₁ : det3Vec ((ssbcTetComb N Λ t₁).pos vb₁ - (ssbcTetComb N Λ t₁).pos va₁)
      ((ssbcTetComb N Λ t₁).pos vc₁ - (ssbcTetComb N Λ t₁).pos va₁)
      ((ssbcTetComb N Λ t₁).pos vd₁ - (ssbcTetComb N Λ t₁).pos va₁) < 0 :=
    (hPull₁ (ssbcTetComb N Λ t₁).pos).trans_lt (neg_lt_zero.mpr (hPosDet₁ q₁ hq₁))
  have hΔ₂ : det3Vec ((ssbcTetComb N Λ t₂).pos vb₂ - (ssbcTetComb N Λ t₂).pos va₂)
      ((ssbcTetComb N Λ t₂).pos vc₂ - (ssbcTetComb N Λ t₂).pos va₂)
      ((ssbcTetComb N Λ t₂).pos vd₂ - (ssbcTetComb N Λ t₂).pos va₂) < 0 :=
    (hPull₂ (ssbcTetComb N Λ t₂).pos).trans_lt (neg_lt_zero.mpr (hPosDet₂ q₂ hq₂))

  by_cases ht_eq : t₁ = t₂
  · subst ht_eq
    have hIdxInj : Function.Injective (ssbcVertIdx N Λ t₁ ht₁) := (hGlue.2.2.2.1 t₁ ht₁).1
    have hva_eq : va₂ = va₁ := hIdxInj (hva₂.trans hva₁.symm)
    have hvb_eq : vb₂ = vb₁ := hIdxInj (hvb₂.trans hvb₁.symm)
    have hvc_eq : vc₂ = vc₁ := hIdxInj (hvc₂.trans hvc₁.symm)
    have hvd_ne : vd₂ ≠ vd₁ := fun h => hd_ne (congrArg (ssbcVertIdx N Λ t₁ ht₁) h.symm)
    subst va₂; subst vb₂; subst vc₂
    exact intra_cramer_false (ssbcTetComb N Λ t₁) hInj₁ q₁ hq₁ q₂ hq₂
      va₁ vb₁ vc₁ vd₁ vd₂ hq₁_set hq₂_set hvd_ne hΔ₁ hΔ₂
  · exact inter_tet_false t₁ t₂
      ((ssbcTetComb N Λ t₁).pos va₁) ((ssbcTetComb N Λ t₁).pos vb₁)
      ((ssbcTetComb N Λ t₁).pos vc₁) ((ssbcTetComb N Λ t₁).pos vd₁)
      ((ssbcTetComb N Λ t₂).pos va₂) ((ssbcTetComb N Λ t₂).pos vb₂)
      ((ssbcTetComb N Λ t₂).pos vc₂) ((ssbcTetComb N Λ t₂).pos vd₂)
      (ssbcBaseVert N Λ a) (ssbcBaseVert N Λ b) (ssbcBaseVert N Λ c)
      (hManN.2.2.1 t₁ ht₁) (hManN.2.2.1 t₂ ht₂)
      (fun h => ht_eq (List.inj_on_of_nodup_map hManN.2.1 ht₁ ht₂ h))
      (hManN.2.2.2.2.2.1 t₁ ht₁ t₂ ht₂ ht_eq)
      (hInStd₁ vd₁) (hInStd₂ vd₂) hΔ₁ hΔ₂
      ((congrArg (ssbcBaseVert N Λ) hva₁.symm).trans ((hGlue.2.2.2.1 t₁ ht₁).2 va₁))
      ((congrArg (ssbcBaseVert N Λ) hvb₁.symm).trans ((hGlue.2.2.2.1 t₁ ht₁).2 vb₁))
      ((congrArg (ssbcBaseVert N Λ) hvc₁.symm).trans ((hGlue.2.2.2.1 t₁ ht₁).2 vc₁))
      ((congrArg (ssbcBaseVert N Λ) hva₂.symm).trans ((hGlue.2.2.2.1 t₂ ht₂).2 va₂))
      ((congrArg (ssbcBaseVert N Λ) hvb₂.symm).trans ((hGlue.2.2.2.1 t₂ ht₂).2 vb₂))
      ((congrArg (ssbcBaseVert N Λ) hvc₂.symm).trans ((hGlue.2.2.2.1 t₂ ht₂).2 vc₂))

