import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part08

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem csus_sls_ray_sector_vertex_fans : (∀ c : ℝ, c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      (∀ r₁ r₂ : ℝ, 1 / 4 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ 1 / 2 →
        {u : R3 | u ∈ plTorusShell r₁ r₂ ∧ 0 ≤ u 0 ∧ u 1 = c} = planarFrame c r₁ r₂ ∧
        ∀ u ∈ planarFrame c r₁ r₂, plTorusDist u = max (|u 0 - 2|) (|u 2|)) ∧
      (∀ r : ℝ, 1 / 4 ≤ r → r ≤ 1 / 2 →
        {u : R3 | u ∈ plTorusBdry r ∧ 0 ≤ u 0 ∧ u 1 = c} = planarFrameBdry c r)) →
    ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box η₀ sgn : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K : List AnnTri3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (K_fcore : List AnnTri3) (sideOfSimp : Finset (Fin K₀.n) → ℝ)
      (cells_core cells_MK : List PolyCell3)
      (ℓ_C_of ℓ_A_of ℓ_B_of :
        (Fin (sdCombMan K₀).n × Fin (sdCombMan K₀).n ×
          Fin (sdCombMan K₀).n × Fin (sdCombMan K₀).n) → (R3 →ᵃ[ℝ] ℝ))
      (trisOf :
        (Fin (sdCombMan K₀).n × Fin (sdCombMan K₀).n ×
          Fin (sdCombMan K₀).n × Fin (sdCombMan K₀).n) → List AnnTri3),
      (σ_ori = 1 ∨ σ_ori = -1) →
      (sgn = 1 ∨ sgn = -1) →
      ContinuousOn β_out (plTorusShell (7 / 16) (1 / 2)) →
      Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub) →
      ContinuousOn β_in (plTorusShell (1 / 4) (5 / 16)) →
      Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub) →
      Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)) →
      (∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u) →
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v) →
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      csus_IsDerivedCoreBase V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ K
        R_box η₀ cells_βin cells_βout K₀ V_S₀ K_fcore sideOfSimp →
      csus_IsBlendProps V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ η₀ K
        K₀ V_S₀ sideOfSimp cells_core cells_MK →
      (let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
       let S := (csus_sls_starTets K₀ V_S₀ sideOfSimp sgn).flatMap trisOf
       interior W_core = {y : R3 | y ∈ W_core ∧ r₁ < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₂} →
       csus_sls_IsStarSliceSystem V_out O_sub σ_ori Φ_col c δ_col r₁ r₁' r₂' r₂ η₀ sgn
         K₀ V_S₀ sideOfSimp ℓ_C_of ℓ_A_of ℓ_B_of trisOf →
       csus_sls_IsPreSurf S →
       ∀ v ∈ annSurfVerts S, IsValidVertexFan (annLinkArrows S v) v) :=
by
  have hConeSpec : csus_rvf_StdConeSpec := by
    refine ⟨?_, ?_⟩
    · intro u w hdet
      have hdet_ne : det2D u w ≠ 0 := ne_of_gt hdet
      refine ⟨?_, ?_⟩
      · have hEq : csus_rvf_cone2D u w =
            {q : ℝ × ℝ | 0 ≤ det2D u q} ∩ {q : ℝ × ℝ | 0 ≤ det2D q w} := rfl
        rw [hEq]
        have hc1 : Continuous (fun q : ℝ × ℝ => det2D u q) :=
          (continuous_const.mul continuous_snd).sub (continuous_const.mul continuous_fst)
        have hc2 : Continuous (fun q : ℝ × ℝ => det2D q w) :=
          (continuous_fst.mul continuous_const).sub (continuous_snd.mul continuous_const)
        exact (isClosed_le continuous_const hc1).inter (isClosed_le continuous_const hc2)
      · intro q
        refine ⟨?_, ?_⟩
        · ext
          · change q.1 = (det2D q w / det2D u w) * u.1 + (det2D u q / det2D u w) * w.1
            calc q.1 = (q.1 * det2D u w) / det2D u w := (mul_div_cancel_right₀ q.1 hdet_ne).symm
              _ = (det2D q w * u.1 + det2D u q * w.1) / det2D u w := by
                  congr 1; dsimp [det2D]; ring
              _ = (det2D q w / det2D u w) * u.1 + (det2D u q / det2D u w) * w.1 := by ring
          · change q.2 = (det2D q w / det2D u w) * u.2 + (det2D u q / det2D u w) * w.2
            calc q.2 = (q.2 * det2D u w) / det2D u w := (mul_div_cancel_right₀ q.2 hdet_ne).symm
              _ = (det2D q w * u.2 + det2D u q * w.2) / det2D u w := by
                  congr 1; dsimp [det2D]; ring
              _ = (det2D q w / det2D u w) * u.2 + (det2D u q / det2D u w) * w.2 := by ring
        · constructor
          · rintro ⟨hq1, hq2⟩
            exact ⟨div_nonneg hq2 (le_of_lt hdet), div_nonneg hq1 (le_of_lt hdet)⟩
          · rintro ⟨hd1, hd2⟩
            have hm1 : 0 ≤ (det2D u q / det2D u w) * det2D u w := mul_nonneg hd2 (le_of_lt hdet)
            have hm2 : 0 ≤ (det2D q w / det2D u w) * det2D u w := mul_nonneg hd1 (le_of_lt hdet)
            rw [div_mul_cancel₀ _ hdet_ne] at hm1 hm2
            exact ⟨hm1, hm2⟩
    · intro δ c_kind hδ
      dsimp only
      let C_punc : Set (ℝ × ℝ) :=
        (csus_rvf_openSq2 δ ∩ csus_rvf_stdConeSet c_kind) \ {(0, 0)}
      let Q : ℝ → ℝ → Set (ℝ × ℝ) := fun s₁ s₂ =>
        {q : ℝ × ℝ | |q.1| < δ ∧ |q.2| < δ ∧ 0 ≤ s₁ * q.1 ∧ 0 ≤ s₂ * q.2 ∧ q ≠ (0, 0)}
      have hQ_sum : ∀ {s₁ s₂ : ℝ} {q : ℝ × ℝ},
          s₁ ^ 2 = 1 → s₂ ^ 2 = 1 → q ∈ Q s₁ s₂ → 0 < s₁ * q.1 + s₂ * q.2 := by
        intro s₁ s₂ q hs₁ hs₂ ⟨_, _, h1, h2, hne⟩
        by_contra hle
        have hle' : s₁ * q.1 + s₂ * q.2 ≤ 0 := not_lt.mp hle
        have heq1 : s₁ * q.1 = 0 := by linarith
        have heq2 : s₂ * q.2 = 0 := by linarith
        have hq1 : q.1 = 0 := by
          calc q.1 = s₁ ^ 2 * q.1 := by rw [hs₁, one_mul]
            _ = s₁ * (s₁ * q.1) := by ring
            _ = 0 := by rw [heq1, mul_zero]
        have hq2 : q.2 = 0 := by
          calc q.2 = s₂ ^ 2 * q.2 := by rw [hs₂, one_mul]
            _ = s₂ * (s₂ * q.2) := by ring
            _ = 0 := by rw [heq2, mul_zero]
        exact hne (Prod.ext hq1 hq2)
      have hConvCrd : ∀ {a b x y : ℝ},
          0 ≤ a → 0 ≤ b → a + b = 1 → |x| < δ → |y| < δ → |a * x + b * y| < δ := by
        intro a b x y ha hb hab hx hy
        have htri : |a * x + b * y| ≤ a * |x| + b * |y| := by
          calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
            _ = |a| * |x| + |b| * |y| := by rw [abs_mul, abs_mul]
            _ = a * |x| + b * |y| := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1
          linarith
        · have h1 : a * |x| < a * δ := mul_lt_mul_of_pos_left hx ha_pos
          have h2 : b * |y| ≤ b * δ := mul_le_mul_of_nonneg_left (le_of_lt hy) hb
          have hsum : a * δ + b * δ = δ := by
            calc a * δ + b * δ = (a + b) * δ := by ring
              _ = δ := by rw [hab, one_mul]
          linarith
      have hPreQ : ∀ s₁ s₂ : ℝ, s₁ ^ 2 = 1 → s₂ ^ 2 = 1 → IsPreconnected (Q s₁ s₂) := by
        intro s₁ s₂ hs₁ hs₂
        refine Convex.isPreconnected ?_
        intro p hp q hq a b ha hb hab
        have hp_pos : 0 < s₁ * p.1 + s₂ * p.2 := hQ_sum hs₁ hs₂ hp
        have hq_pos : 0 < s₁ * q.1 + s₂ * q.2 := hQ_sum hs₁ hs₂ hq
        rcases hp with ⟨hp1, hp2, hsp1, hsp2, _⟩
        rcases hq with ⟨hq1, hq2, hsq1, hsq2, _⟩
        refine ⟨hConvCrd ha hb hab hp1 hq1, hConvCrd ha hb hab hp2 hq2, ?_, ?_, ?_⟩
        · change 0 ≤ s₁ * (a * p.1 + b * q.1)
          calc 0 ≤ a * (s₁ * p.1) + b * (s₁ * q.1) :=
                add_nonneg (mul_nonneg ha hsp1) (mul_nonneg hb hsq1)
            _ = s₁ * (a * p.1 + b * q.1) := by ring
        · change 0 ≤ s₂ * (a * p.2 + b * q.2)
          calc 0 ≤ a * (s₂ * p.2) + b * (s₂ * q.2) :=
                add_nonneg (mul_nonneg ha hsp2) (mul_nonneg hb hsq2)
            _ = s₂ * (a * p.2 + b * q.2) := by ring
        · intro hzero
          have hz1 : a * p.1 + b * q.1 = 0 := congrArg Prod.fst hzero
          have hz2 : a * p.2 + b * q.2 = 0 := congrArg Prod.snd hzero
          have hsum_zero : a * (s₁ * p.1 + s₂ * p.2) + b * (s₁ * q.1 + s₂ * q.2) = 0 := by
            calc a * (s₁ * p.1 + s₂ * p.2) + b * (s₁ * q.1 + s₂ * q.2)
                = s₁ * (a * p.1 + b * q.1) + s₂ * (a * p.2 + b * q.2) := by ring
              _ = 0 := by rw [hz1, hz2]; ring
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            subst hb1
            linarith
          · have hpos_a : 0 < a * (s₁ * p.1 + s₂ * p.2) := mul_pos ha_pos hp_pos
            have hnonneg_b : 0 ≤ b * (s₁ * q.1 + s₂ * q.2) := mul_nonneg hb (le_of_lt hq_pos)
            linarith
      have hPre_Cpunc : IsPreconnected C_punc := by
        have hP11 : IsPreconnected (Q 1 1) := hPreQ 1 1 (by norm_num) (by norm_num)
        have hPm11 : IsPreconnected (Q (-1) 1) := hPreQ (-1) 1 (by norm_num) (by norm_num)
        have hP1m1 : IsPreconnected (Q 1 (-1)) := hPreQ 1 (-1) (by norm_num) (by norm_num)
        have hPm1m1 : IsPreconnected (Q (-1) (-1)) := hPreQ (-1) (-1) (by norm_num) (by norm_num)
        have hHalf : IsPreconnected (Q 1 1 ∪ Q (-1) 1) := by
          refine hP11.union (0, δ / 2) ?_ ?_ hPm11
          · refine ⟨by simp [hδ], by rw [abs_of_pos (by linarith)]; linarith, by norm_num, by linarith, ?_⟩
            intro h; have := congrArg Prod.snd h; dsimp at this; linarith
          · refine ⟨by simp [hδ], by rw [abs_of_pos (by linarith)]; linarith, by norm_num, by linarith, ?_⟩
            intro h; have := congrArg Prod.snd h; dsimp at this; linarith
        have hRefl12 : IsPreconnected (Q 1 (-1) ∪ Q 1 1) := by
          refine hP1m1.union (δ / 2, 0) ?_ ?_ hP11
          · refine ⟨by rw [abs_of_pos (by linarith)]; linarith, by simp [hδ], by linarith, by norm_num, ?_⟩
            intro h; have := congrArg Prod.fst h; dsimp at this; linarith
          · refine ⟨by rw [abs_of_pos (by linarith)]; linarith, by simp [hδ], by linarith, by norm_num, ?_⟩
            intro h; have := congrArg Prod.fst h; dsimp at this; linarith
        have hRefl : IsPreconnected ((Q 1 (-1) ∪ Q 1 1) ∪ Q (-1) 1) := by
          refine hRefl12.union (0, δ / 2) ?_ ?_ hPm11
          · right
            refine ⟨by simp [hδ], by rw [abs_of_pos (by linarith)]; linarith, by norm_num, by linarith, ?_⟩
            intro h; have := congrArg Prod.snd h; dsimp at this; linarith
          · refine ⟨by simp [hδ], by rw [abs_of_pos (by linarith)]; linarith, by norm_num, by linarith, ?_⟩
            intro h; have := congrArg Prod.snd h; dsimp at this; linarith
        have hFull : IsPreconnected (((Q 1 (-1) ∪ Q 1 1) ∪ Q (-1) 1) ∪ Q (-1) (-1)) := by
          refine hRefl.union (-(δ / 2), 0) ?_ ?_ hPm1m1
          · right
            refine ⟨by rw [abs_of_neg (by linarith)]; linarith, by simp [hδ], by linarith, by norm_num, ?_⟩
            intro h; have := congrArg Prod.fst h; dsimp at this; linarith
          · refine ⟨by rw [abs_of_neg (by linarith)]; linarith, by simp [hδ], by linarith, by norm_num, ?_⟩
            intro h; have := congrArg Prod.fst h; dsimp at this; linarith
        cases c_kind with
        | full =>
          have hEq : C_punc = (((Q 1 (-1) ∪ Q 1 1) ∪ Q (-1) 1) ∪ Q (-1) (-1)) := by
            ext q
            simp only [C_punc, Q, csus_rvf_openSq2, csus_rvf_stdConeSet, Set.mem_sdiff,
              Set.mem_inter_iff, Set.mem_univ, and_true, Set.mem_singleton_iff, Set.mem_union,
              Set.mem_ofPred_eq, one_mul, neg_one_mul, Left.nonneg_neg_iff]
            constructor
            · rintro ⟨⟨h1, h2⟩, hne⟩
              rcases le_total 0 q.1 with hq1 | hq1 <;> rcases le_total 0 q.2 with hq2 | hq2
              · exact Or.inl (Or.inl (Or.inr ⟨h1, h2, hq1, hq2, hne⟩))
              · exact Or.inl (Or.inl (Or.inl ⟨h1, h2, hq1, hq2, hne⟩))
              · exact Or.inl (Or.inr ⟨h1, h2, hq1, hq2, hne⟩)
              · exact Or.inr ⟨h1, h2, hq1, hq2, hne⟩
            · rintro (((h | h) | h) | h) <;> exact ⟨⟨h.1, h.2.1⟩, h.2.2.2.2⟩
          rw [hEq]; exact hFull
        | upperHalf =>
          have hEq : C_punc = Q 1 1 ∪ Q (-1) 1 := by
            ext q
            simp only [C_punc, Q, csus_rvf_openSq2, csus_rvf_stdConeSet, Set.mem_sdiff,
              Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq,
              one_mul, neg_one_mul, Left.nonneg_neg_iff]
            constructor
            · rintro ⟨⟨⟨h1, h2⟩, hq2⟩, hne⟩
              rcases le_total 0 q.1 with hq1 | hq1
              · exact Or.inl ⟨h1, h2, hq1, hq2, hne⟩
              · exact Or.inr ⟨h1, h2, hq1, hq2, hne⟩
            · rintro (h | h) <;> exact ⟨⟨⟨h.1, h.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2⟩
          rw [hEq]; exact hHalf
        | firstQuad =>
          have hEq : C_punc = Q 1 1 := by
            ext q
            simp only [C_punc, Q, csus_rvf_openSq2, csus_rvf_stdConeSet, Set.mem_sdiff,
              Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, one_mul]
            tauto
          rw [hEq]; exact hP11
        | reflexThreeQuad =>
          have hEq : C_punc = (Q 1 (-1) ∪ Q 1 1) ∪ Q (-1) 1 := by
            ext q
            simp only [C_punc, Q, csus_rvf_openSq2, csus_rvf_stdConeSet, Set.mem_sdiff,
              Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq,
              one_mul, neg_one_mul, Left.nonneg_neg_iff]
            constructor
            · rintro ⟨⟨⟨h1, h2⟩, hcone⟩, hne⟩
              rcases le_total 0 q.1 with hq1 | hq1
              · rcases le_total 0 q.2 with hq2 | hq2
                · exact Or.inl (Or.inr ⟨h1, h2, hq1, hq2, hne⟩)
                · exact Or.inl (Or.inl ⟨h1, h2, hq1, hq2, hne⟩)
              · rcases hcone with hq1' | hq2
                · rcases le_total 0 q.2 with hq2 | hq2
                  · exact Or.inl (Or.inr ⟨h1, h2, hq1', hq2, hne⟩)
                  · exact Or.inl (Or.inl ⟨h1, h2, hq1', hq2, hne⟩)
                · exact Or.inr ⟨h1, h2, hq1, hq2, hne⟩
            · rintro ((h | h) | h)
              · exact ⟨⟨⟨h.1, h.2.1⟩, Or.inl h.2.2.1⟩, h.2.2.2.2⟩
              · exact ⟨⟨⟨h.1, h.2.1⟩, Or.inl h.2.2.1⟩, h.2.2.2.2⟩
              · exact ⟨⟨⟨h.1, h.2.1⟩, Or.inr h.2.2.2.1⟩, h.2.2.2.2⟩
          rw [hEq]; exact hRefl
      have hGerm : ∀ (u : ℝ × ℝ), u ≠ (0, 0) →
          let M_u := |u.1| + |u.2|
          let c_u := δ / (2 * M_u)
          let p₀ := c_u • u
          p₀ ∈ csus_rvf_stdConeSet c_kind →
          (∃ η : ℝ, 0 < η ∧ ∀ q : ℝ × ℝ, |q.1 - p₀.1| < η → |q.2 - p₀.2| < η →
            q ∈ csus_rvf_stdConeSet c_kind) →
          ∃ p_star ∈ C_punc, csus_rvf_posRay u p_star ∧
            ∀ r : ℝ, 0 < r →
              (∃ q_p ∈ C_punc, q_p ∈ Metric.ball p_star r ∧ 0 < det2D u q_p) ∧
              (∃ q_m ∈ C_punc, q_m ∈ Metric.ball p_star r ∧ 0 < det2D q_m u) := by
        intro u hu_ne M_u c_u p₀ hp₀_cone ⟨η, hη_pos, hη_nbhd⟩
        have hMu_pos : 0 < M_u := by
          by_contra hle
          have hle' : M_u ≤ 0 := not_lt.mp hle
          have h1 : |u.1| = 0 := by dsimp [M_u] at hle'; linarith [abs_nonneg u.1, abs_nonneg u.2]
          have h2 : |u.2| = 0 := by dsimp [M_u] at hle'; linarith [abs_nonneg u.1, abs_nonneg u.2]
          exact hu_ne (Prod.ext (abs_eq_zero.mp h1) (abs_eq_zero.mp h2))
        have hsq_pos : 0 < u.1 ^ 2 + u.2 ^ 2 := by
          by_contra hle
          have hle' : u.1 ^ 2 + u.2 ^ 2 ≤ 0 := not_lt.mp hle
          have h1 : u.1 ^ 2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
          have h2 : u.2 ^ 2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
          exact hu_ne (Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2))
        have hcu_pos : 0 < c_u := div_pos hδ (by linarith)
        have hp₀_1 : |p₀.1| ≤ δ / 2 := by
          change |c_u * u.1| ≤ δ / 2
          rw [abs_mul, abs_of_pos hcu_pos]
          have hle : |u.1| ≤ M_u := by dsimp [M_u]; linarith [abs_nonneg u.2]
          calc (δ / (2 * M_u)) * |u.1| ≤ (δ / (2 * M_u)) * M_u :=
                mul_le_mul_of_nonneg_left hle (le_of_lt hcu_pos)
            _ = δ / 2 := by field_simp [ne_of_gt hMu_pos]
        have hp₀_2 : |p₀.2| ≤ δ / 2 := by
          change |c_u * u.2| ≤ δ / 2
          rw [abs_mul, abs_of_pos hcu_pos]
          have hle : |u.2| ≤ M_u := by dsimp [M_u]; linarith [abs_nonneg u.1]
          calc (δ / (2 * M_u)) * |u.2| ≤ (δ / (2 * M_u)) * M_u :=
                mul_le_mul_of_nonneg_left hle (le_of_lt hcu_pos)
            _ = δ / 2 := by field_simp [ne_of_gt hMu_pos]
        have hp₀_ne : p₀ ≠ (0, 0) := by
          intro hz
          have hz1 : c_u * u.1 = 0 := congrArg Prod.fst hz
          have hz2 : c_u * u.2 = 0 := congrArg Prod.snd hz
          rcases mul_eq_zero.mp hz1 with hc0 | hu1
          · linarith
          · rcases mul_eq_zero.mp hz2 with hc0 | hu2
            · linarith
            · exact hu_ne (Prod.ext hu1 hu2)
        have hp₀_mem : p₀ ∈ C_punc :=
          ⟨⟨⟨by linarith, by linarith⟩, hp₀_cone⟩, hp₀_ne⟩
        refine ⟨p₀, hp₀_mem, ⟨c_u, hcu_pos, rfl⟩, ?_⟩
        intro r hr
        let B : ℝ := min (δ / 4) (min (r / 2) (η / 2))
        have hB_pos : 0 < B := lt_min (by linarith) (lt_min (by linarith) (by linarith))
        have hB_δ : B ≤ δ / 4 := min_le_left _ _
        have hB_r : B ≤ r / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hB_η : B ≤ η / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
        let ε : ℝ := B / (M_u + 1)
        have hε_pos : 0 < ε := div_pos hB_pos (by linarith)
        have hε_bound : ε * M_u < B := by
          have hlt : ε * M_u < ε * (M_u + 1) := mul_lt_mul_of_pos_left (by linarith) hε_pos
          have heq : ε * (M_u + 1) = B := div_mul_cancel₀ B (by linarith)
          linarith
        let q_p : ℝ × ℝ := (p₀.1 - ε * u.2, p₀.2 + ε * u.1)
        let q_m : ℝ × ℝ := (p₀.1 + ε * u.2, p₀.2 - ε * u.1)
        have hqp_d1 : |q_p.1 - p₀.1| < B := by
          have heq : q_p.1 - p₀.1 = -(ε * u.2) := by dsimp [q_p]; ring
          rw [heq, abs_neg, abs_mul, abs_of_pos hε_pos]
          have : |u.2| ≤ M_u := by dsimp [M_u]; linarith [abs_nonneg u.1]
          nlinarith
        have hqp_d2 : |q_p.2 - p₀.2| < B := by
          have heq : q_p.2 - p₀.2 = ε * u.1 := by dsimp [q_p]; ring
          rw [heq, abs_mul, abs_of_pos hε_pos]
          have : |u.1| ≤ M_u := by dsimp [M_u]; linarith [abs_nonneg u.2]
          nlinarith
        have hqm_d1 : |q_m.1 - p₀.1| < B := by
          have heq : q_m.1 - p₀.1 = ε * u.2 := by dsimp [q_m]; ring
          rw [heq, abs_mul, abs_of_pos hε_pos]
          have : |u.2| ≤ M_u := by dsimp [M_u]; linarith [abs_nonneg u.1]
          nlinarith
        have hqm_d2 : |q_m.2 - p₀.2| < B := by
          have heq : q_m.2 - p₀.2 = -(ε * u.1) := by dsimp [q_m]; ring
          rw [heq, abs_neg, abs_mul, abs_of_pos hε_pos]
          have : |u.1| ≤ M_u := by dsimp [M_u]; linarith [abs_nonneg u.2]
          nlinarith
        have hqp_det : 0 < det2D u q_p := by
          have heq : det2D u q_p = ε * (u.1 ^ 2 + u.2 ^ 2) := by
            dsimp [det2D, q_p, p₀]; ring
          rw [heq]; exact mul_pos hε_pos hsq_pos
        have hqm_det : 0 < det2D q_m u := by
          have heq : det2D q_m u = ε * (u.1 ^ 2 + u.2 ^ 2) := by
            dsimp [det2D, q_m, p₀]; ring
          rw [heq]; exact mul_pos hε_pos hsq_pos
        have hqp_sq : q_p ∈ csus_rvf_openSq2 δ := by
          refine ⟨?_, ?_⟩
          · calc |q_p.1| = |(q_p.1 - p₀.1) + p₀.1| := by ring_nf
              _ ≤ |q_p.1 - p₀.1| + |p₀.1| := abs_add_le _ _
              _ < δ := by linarith
          · calc |q_p.2| = |(q_p.2 - p₀.2) + p₀.2| := by ring_nf
              _ ≤ |q_p.2 - p₀.2| + |p₀.2| := abs_add_le _ _
              _ < δ := by linarith
        have hqm_sq : q_m ∈ csus_rvf_openSq2 δ := by
          refine ⟨?_, ?_⟩
          · calc |q_m.1| = |(q_m.1 - p₀.1) + p₀.1| := by ring_nf
              _ ≤ |q_m.1 - p₀.1| + |p₀.1| := abs_add_le _ _
              _ < δ := by linarith
          · calc |q_m.2| = |(q_m.2 - p₀.2) + p₀.2| := by ring_nf
              _ ≤ |q_m.2 - p₀.2| + |p₀.2| := abs_add_le _ _
              _ < δ := by linarith
        have hqp_ne : q_p ≠ (0, 0) := by
          intro hz; rw [hz] at hqp_det; dsimp [det2D] at hqp_det; linarith
        have hqm_ne : q_m ≠ (0, 0) := by
          intro hz; rw [hz] at hqm_det; dsimp [det2D] at hqm_det; linarith
        have hqp_ball : q_p ∈ Metric.ball p₀ r := by
          rw [show p₀ = (p₀.1, p₀.2) from rfl, ← ball_prod_same]
          exact ⟨by rw [Metric.mem_ball, Real.dist_eq]; linarith,
                 by rw [Metric.mem_ball, Real.dist_eq]; linarith⟩
        have hqm_ball : q_m ∈ Metric.ball p₀ r := by
          rw [show p₀ = (p₀.1, p₀.2) from rfl, ← ball_prod_same]
          exact ⟨by rw [Metric.mem_ball, Real.dist_eq]; linarith,
                 by rw [Metric.mem_ball, Real.dist_eq]; linarith⟩
        exact ⟨⟨q_p, ⟨⟨hqp_sq, hη_nbhd q_p (by linarith) (by linarith)⟩, hqp_ne⟩, hqp_ball, hqp_det⟩,
               ⟨q_m, ⟨⟨hqm_sq, hη_nbhd q_m (by linarith) (by linarith)⟩, hqm_ne⟩, hqm_ball, hqm_det⟩⟩
      refine ⟨hPre_Cpunc, ?_, ?_⟩
      · intro hfull u hu_ne
        subst hfull
        exact hGerm u hu_ne trivial ⟨1, one_pos, fun _ _ _ => trivial⟩
      · intro hne_full
        let d_s := csus_rvf_startDir c_kind
        let d_e := csus_rvf_endDir c_kind
        have hds_mem : (δ / 2) • d_s ∈ C_punc := by
          cases c_kind with
          | full => exact False.elim (hne_full rfl)
          | upperHalf =>
            refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
            · change |(δ / 2) * 1| < δ; rw [mul_one, abs_of_pos (by linarith)]; linarith
            · change |(δ / 2) * 0| < δ; simp [hδ]
            · change 0 ≤ (δ / 2) * (0 : ℝ); norm_num
            · intro h; have := congrArg Prod.fst h; dsimp [d_s, csus_rvf_startDir] at this; linarith
          | firstQuad =>
            refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
            · change |(δ / 2) * 1| < δ; rw [mul_one, abs_of_pos (by linarith)]; linarith
            · change |(δ / 2) * 0| < δ; simp [hδ]
            · change 0 ≤ (δ / 2) * (1 : ℝ); linarith
            · change 0 ≤ (δ / 2) * (0 : ℝ); norm_num
            · intro h; have := congrArg Prod.fst h; dsimp [d_s, csus_rvf_startDir] at this; linarith
          | reflexThreeQuad =>
            refine ⟨⟨⟨?_, ?_⟩, Or.inl ?_⟩, ?_⟩
            · change |(δ / 2) * 0| < δ; simp [hδ]
            · change |(δ / 2) * (-1)| < δ; rw [mul_neg_one, abs_neg, abs_of_pos (by linarith)]; linarith
            · change 0 ≤ (δ / 2) * (0 : ℝ); norm_num
            · intro h; have := congrArg Prod.snd h; dsimp [d_s, csus_rvf_startDir] at this; linarith
        have hde_mem : (δ / 2) • d_e ∈ C_punc := by
          cases c_kind with
          | full => exact False.elim (hne_full rfl)
          | upperHalf =>
            refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
            · change |(δ / 2) * (-1)| < δ; rw [mul_neg_one, abs_neg, abs_of_pos (by linarith)]; linarith
            · change |(δ / 2) * 0| < δ; simp [hδ]
            · change 0 ≤ (δ / 2) * (0 : ℝ); norm_num
            · intro h; have := congrArg Prod.fst h; dsimp [d_e, csus_rvf_endDir] at this; linarith
          | firstQuad =>
            refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
            · change |(δ / 2) * 0| < δ; simp [hδ]
            · change |(δ / 2) * 1| < δ; rw [mul_one, abs_of_pos (by linarith)]; linarith
            · change 0 ≤ (δ / 2) * (0 : ℝ); norm_num
            · change 0 ≤ (δ / 2) * (1 : ℝ); linarith
            · intro h; have := congrArg Prod.snd h; dsimp [d_e, csus_rvf_endDir] at this; linarith
          | reflexThreeQuad =>
            refine ⟨⟨⟨?_, ?_⟩, Or.inr ?_⟩, ?_⟩
            · change |(δ / 2) * (-1)| < δ; rw [mul_neg_one, abs_neg, abs_of_pos (by linarith)]; linarith
            · change |(δ / 2) * 0| < δ; simp [hδ]
            · change 0 ≤ (δ / 2) * (0 : ℝ); norm_num
            · intro h; have := congrArg Prod.fst h; dsimp [d_e, csus_rvf_endDir] at this; linarith
        have hnot_ray_se : ¬ csus_rvf_posRay d_s d_e := by
          rintro ⟨t, ht, heq⟩
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          cases c_kind with
          | full => exact hne_full rfl
          | upperHalf => dsimp [d_s, d_e, csus_rvf_startDir, csus_rvf_endDir] at h1; linarith
          | firstQuad => dsimp [d_s, d_e, csus_rvf_startDir, csus_rvf_endDir] at h1; linarith
          | reflexThreeQuad => dsimp [d_s, d_e, csus_rvf_startDir, csus_rvf_endDir] at h1; linarith
        refine ⟨hds_mem, hde_mem, hnot_ray_se, ?_, ?_⟩
        · intro u w hdet hsub
          have hdet_ne : det2D u w ≠ 0 := ne_of_gt hdet
          let p_s : ℝ × ℝ := (δ / 2) • d_s
          let p_e : ℝ × ℝ := (δ / 2) • d_e
          have hps_no_pos : ¬ (p_s ∈ csus_rvf_cone2D u w ∧ 0 < det2D u p_s) := by
            rintro ⟨hps_cone, hups_pos⟩
            let c_u : ℝ := δ / (2 * (|u.1| + |u.2| + 1))
            have hcu_pos : 0 < c_u := div_pos hδ (by linarith [abs_nonneg u.1, abs_nonneg u.2])
            let u_sc : ℝ × ℝ := c_u • u
            have husc_1 : |u_sc.1| < δ / 2 := by
              change |c_u * u.1| < δ / 2
              rw [abs_mul, abs_of_pos hcu_pos]
              have hlt : |u.1| < |u.1| + |u.2| + 1 := by linarith [abs_nonneg u.2]
              calc (δ / (2 * (|u.1| + |u.2| + 1))) * |u.1|
                  < (δ / (2 * (|u.1| + |u.2| + 1))) * (|u.1| + |u.2| + 1) :=
                    mul_lt_mul_of_pos_left hlt hcu_pos
                _ = δ / 2 := by field_simp [show |u.1| + |u.2| + 1 ≠ 0 by linarith [abs_nonneg u.1, abs_nonneg u.2]]
            have husc_2 : |u_sc.2| < δ / 2 := by
              change |c_u * u.2| < δ / 2
              rw [abs_mul, abs_of_pos hcu_pos]
              have hlt : |u.2| < |u.1| + |u.2| + 1 := by linarith [abs_nonneg u.1]
              calc (δ / (2 * (|u.1| + |u.2| + 1))) * |u.2|
                  < (δ / (2 * (|u.1| + |u.2| + 1))) * (|u.1| + |u.2| + 1) :=
                    mul_lt_mul_of_pos_left hlt hcu_pos
                _ = δ / 2 := by field_simp [show |u.1| + |u.2| + 1 ≠ 0 by linarith [abs_nonneg u.1, abs_nonneg u.2]]
            let q : ℝ × ℝ := (3 / 4 : ℝ) • p_s + (1 / 4 : ℝ) • u_sc
            have hps_sq : p_s ∈ csus_rvf_openSq2 δ := hds_mem.1.1
            have hps_le1 : |p_s.1| ≤ δ / 2 := by
              cases c_kind with
              | full => exact False.elim (hne_full rfl)
              | upperHalf => change |(δ / 2) * 1| ≤ δ / 2; rw [mul_one, abs_of_pos (by linarith)]
              | firstQuad => change |(δ / 2) * 1| ≤ δ / 2; rw [mul_one, abs_of_pos (by linarith)]
              | reflexThreeQuad => change |(δ / 2) * 0| ≤ δ / 2; simp; linarith
            have hps_le2 : |p_s.2| ≤ δ / 2 := by
              cases c_kind with
              | full => exact False.elim (hne_full rfl)
              | upperHalf => change |(δ / 2) * 0| ≤ δ / 2; simp; linarith
              | firstQuad => change |(δ / 2) * 0| ≤ δ / 2; simp; linarith
              | reflexThreeQuad =>
                change |(δ / 2) * (-1)| ≤ δ / 2; rw [mul_neg_one, abs_neg, abs_of_pos (by linarith)]
            have hq_sq : q ∈ csus_rvf_openSq2 δ := by
              refine ⟨?_, ?_⟩
              · calc |q.1| = |(3 / 4 : ℝ) * p_s.1 + (1 / 4 : ℝ) * u_sc.1| := rfl
                  _ ≤ |(3 / 4 : ℝ) * p_s.1| + |(1 / 4 : ℝ) * u_sc.1| := abs_add_le _ _
                  _ = (3 / 4) * |p_s.1| + (1 / 4) * |u_sc.1| := by rw [abs_mul, abs_mul]; norm_num
                  _ < δ := by linarith
              · calc |q.2| = |(3 / 4 : ℝ) * p_s.2 + (1 / 4 : ℝ) * u_sc.2| := rfl
                  _ ≤ |(3 / 4 : ℝ) * p_s.2| + |(1 / 4 : ℝ) * u_sc.2| := abs_add_le _ _
                  _ = (3 / 4) * |p_s.2| + (1 / 4) * |u_sc.2| := by rw [abs_mul, abs_mul]; norm_num
                  _ < δ := by linarith
            have hq_cone : q ∈ csus_rvf_cone2D u w := by
              refine ⟨?_, ?_⟩
              · have heq : det2D u q = (3 / 4) * det2D u p_s := by
                  dsimp [det2D, q, u_sc]; ring
                rw [heq]; linarith
              · have heq : det2D q w = (3 / 4) * det2D p_s w + (1 / 4) * c_u * det2D u w := by
                  dsimp [det2D, q, u_sc]; ring
                rw [heq]
                have h1 : 0 ≤ det2D p_s w := hps_cone.2
                have h2 : 0 < c_u * det2D u w := mul_pos hcu_pos hdet
                linarith
            have hq_std : q ∈ csus_rvf_stdConeSet c_kind := hsub ⟨hq_sq, hq_cone⟩
            have hdet_q_ps : 0 < det2D q p_s := by
              have heq : det2D q p_s = (1 / 4) * c_u * det2D u p_s := by
                dsimp [det2D, q, u_sc]; ring
              rw [heq]
              exact mul_pos (mul_pos (by norm_num) hcu_pos) hups_pos
            cases c_kind with
            | full => exact hne_full rfl
            | upperHalf =>
              have hdet_eq : det2D q p_s = -(δ / 2) * q.2 := by
                dsimp [det2D, p_s, d_s, csus_rvf_startDir]; ring
              rw [hdet_eq] at hdet_q_ps
              have hq2_ge : 0 ≤ q.2 := hq_std
              nlinarith
            | firstQuad =>
              have hdet_eq : det2D q p_s = -(δ / 2) * q.2 := by
                dsimp [det2D, p_s, d_s, csus_rvf_startDir]; ring
              rw [hdet_eq] at hdet_q_ps
              have hq2_ge : 0 ≤ q.2 := hq_std.2
              nlinarith
            | reflexThreeQuad =>
              have hdet_eq : det2D q p_s = -(δ / 2) * q.1 := by
                dsimp [det2D, p_s, d_s, csus_rvf_startDir]; ring
              rw [hdet_eq] at hdet_q_ps
              have hq1_lt : q.1 < 0 := by nlinarith
              have hq2_eq : q.2 = (3 / 4) * (-(δ / 2)) + (1 / 4) * u_sc.2 := by
                dsimp [q, p_s, d_s, csus_rvf_startDir]; ring
              have hq2_lt : q.2 < 0 := by linarith [(abs_lt.mp husc_2).2]
              rcases hq_std with hq1_ge | hq2_ge <;> linarith
          have hpe_no_pos : ¬ (p_e ∈ csus_rvf_cone2D u w ∧ 0 < det2D p_e w) := by
            rintro ⟨hpe_cone, hpew_pos⟩
            let c_w : ℝ := δ / (2 * (|w.1| + |w.2| + 1))
            have hcw_pos : 0 < c_w := div_pos hδ (by linarith [abs_nonneg w.1, abs_nonneg w.2])
            let w_sc : ℝ × ℝ := c_w • w
            have hwsc_1 : |w_sc.1| < δ / 2 := by
              change |c_w * w.1| < δ / 2
              rw [abs_mul, abs_of_pos hcw_pos]
              have hlt : |w.1| < |w.1| + |w.2| + 1 := by linarith [abs_nonneg w.2]
              calc (δ / (2 * (|w.1| + |w.2| + 1))) * |w.1|
                  < (δ / (2 * (|w.1| + |w.2| + 1))) * (|w.1| + |w.2| + 1) :=
                    mul_lt_mul_of_pos_left hlt hcw_pos
                _ = δ / 2 := by field_simp [show |w.1| + |w.2| + 1 ≠ 0 by linarith [abs_nonneg w.1, abs_nonneg w.2]]
            have hwsc_2 : |w_sc.2| < δ / 2 := by
              change |c_w * w.2| < δ / 2
              rw [abs_mul, abs_of_pos hcw_pos]
              have hlt : |w.2| < |w.1| + |w.2| + 1 := by linarith [abs_nonneg w.1]
              calc (δ / (2 * (|w.1| + |w.2| + 1))) * |w.2|
                  < (δ / (2 * (|w.1| + |w.2| + 1))) * (|w.1| + |w.2| + 1) :=
                    mul_lt_mul_of_pos_left hlt hcw_pos
                _ = δ / 2 := by field_simp [show |w.1| + |w.2| + 1 ≠ 0 by linarith [abs_nonneg w.1, abs_nonneg w.2]]
            let q : ℝ × ℝ := (3 / 4 : ℝ) • p_e + (1 / 4 : ℝ) • w_sc
            have hpe_le1 : |p_e.1| ≤ δ / 2 := by
              cases c_kind with
              | full => exact False.elim (hne_full rfl)
              | upperHalf =>
                change |(δ / 2) * (-1)| ≤ δ / 2; rw [mul_neg_one, abs_neg, abs_of_pos (by linarith)]
              | firstQuad => change |(δ / 2) * 0| ≤ δ / 2; simp; linarith
              | reflexThreeQuad =>
                change |(δ / 2) * (-1)| ≤ δ / 2; rw [mul_neg_one, abs_neg, abs_of_pos (by linarith)]
            have hpe_le2 : |p_e.2| ≤ δ / 2 := by
              cases c_kind with
              | full => exact False.elim (hne_full rfl)
              | upperHalf => change |(δ / 2) * 0| ≤ δ / 2; simp; linarith
              | firstQuad => change |(δ / 2) * 1| ≤ δ / 2; rw [mul_one, abs_of_pos (by linarith)]
              | reflexThreeQuad => change |(δ / 2) * 0| ≤ δ / 2; simp; linarith
            have hq_sq : q ∈ csus_rvf_openSq2 δ := by
              refine ⟨?_, ?_⟩
              · calc |q.1| = |(3 / 4 : ℝ) * p_e.1 + (1 / 4 : ℝ) * w_sc.1| := rfl
                  _ ≤ |(3 / 4 : ℝ) * p_e.1| + |(1 / 4 : ℝ) * w_sc.1| := abs_add_le _ _
                  _ = (3 / 4) * |p_e.1| + (1 / 4) * |w_sc.1| := by rw [abs_mul, abs_mul]; norm_num
                  _ < δ := by linarith
              · calc |q.2| = |(3 / 4 : ℝ) * p_e.2 + (1 / 4 : ℝ) * w_sc.2| := rfl
                  _ ≤ |(3 / 4 : ℝ) * p_e.2| + |(1 / 4 : ℝ) * w_sc.2| := abs_add_le _ _
                  _ = (3 / 4) * |p_e.2| + (1 / 4) * |w_sc.2| := by rw [abs_mul, abs_mul]; norm_num
                  _ < δ := by linarith
            have hq_cone : q ∈ csus_rvf_cone2D u w := by
              refine ⟨?_, ?_⟩
              · have heq : det2D u q = (3 / 4) * det2D u p_e + (1 / 4) * c_w * det2D u w := by
                  dsimp [det2D, q, w_sc]; ring
                rw [heq]
                have h1 : 0 ≤ det2D u p_e := hpe_cone.1
                have h2 : 0 < c_w * det2D u w := mul_pos hcw_pos hdet
                linarith
              · have heq : det2D q w = (3 / 4) * det2D p_e w := by
                  dsimp [det2D, q, w_sc]; ring
                rw [heq]; linarith
            have hq_std : q ∈ csus_rvf_stdConeSet c_kind := hsub ⟨hq_sq, hq_cone⟩
            have hdet_pe_q : 0 < det2D p_e q := by
              have heq : det2D p_e q = (1 / 4) * c_w * det2D p_e w := by
                dsimp [det2D, q, w_sc]; ring
              rw [heq]
              exact mul_pos (mul_pos (by norm_num) hcw_pos) hpew_pos
            cases c_kind with
            | full => exact hne_full rfl
            | upperHalf =>
              have hdet_eq : det2D p_e q = -(δ / 2) * q.2 := by
                dsimp [det2D, p_e, d_e, csus_rvf_endDir]; ring
              rw [hdet_eq] at hdet_pe_q
              have hq2_ge : 0 ≤ q.2 := hq_std
              nlinarith
            | firstQuad =>
              have hdet_eq : det2D p_e q = -(δ / 2) * q.1 := by
                dsimp [det2D, p_e, d_e, csus_rvf_endDir]; ring
              rw [hdet_eq] at hdet_pe_q
              have hq1_ge : 0 ≤ q.1 := hq_std.1
              nlinarith
            | reflexThreeQuad =>
              have hdet_eq : det2D p_e q = -(δ / 2) * q.2 := by
                dsimp [det2D, p_e, d_e, csus_rvf_endDir]; ring
              rw [hdet_eq] at hdet_pe_q
              have hq2_lt : q.2 < 0 := by nlinarith
              have hq1_eq : q.1 = (3 / 4) * (-(δ / 2)) + (1 / 4) * w_sc.1 := by
                dsimp [q, p_e, d_e, csus_rvf_endDir]; ring
              have hq1_lt : q.1 < 0 := by linarith [(abs_lt.mp hwsc_1).2]
              rcases hq_std with hq1_ge | hq2_ge <;> linarith
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro hps_cone
            have hups_zero : det2D u p_s = 0 := by
              rcases lt_or_eq_of_le hps_cone.1 with hpos | hzero
              · exact False.elim (hps_no_pos ⟨hps_cone, hpos⟩)
              · exact hzero.symm
            have hCramer : p_s = (det2D p_s w / det2D u w) • u + (det2D u p_s / det2D u w) • w := by
              ext
              · change p_s.1 = (det2D p_s w / det2D u w) * u.1 + (det2D u p_s / det2D u w) * w.1
                calc p_s.1 = (p_s.1 * det2D u w) / det2D u w := (mul_div_cancel_right₀ p_s.1 hdet_ne).symm
                  _ = (det2D p_s w * u.1 + det2D u p_s * w.1) / det2D u w := by
                      congr 1; dsimp [det2D]; ring
                  _ = (det2D p_s w / det2D u w) * u.1 + (det2D u p_s / det2D u w) * w.1 := by ring
              · change p_s.2 = (det2D p_s w / det2D u w) * u.2 + (det2D u p_s / det2D u w) * w.2
                calc p_s.2 = (p_s.2 * det2D u w) / det2D u w := (mul_div_cancel_right₀ p_s.2 hdet_ne).symm
                  _ = (det2D p_s w * u.2 + det2D u p_s * w.2) / det2D u w := by
                      congr 1; dsimp [det2D]; ring
                  _ = (det2D p_s w / det2D u w) * u.2 + (det2D u p_s / det2D u w) * w.2 := by ring
            rw [hups_zero, zero_div, zero_smul, add_zero] at hCramer
            let α : ℝ := det2D p_s w / det2D u w
            change p_s = α • u at hCramer
            have hα_nonneg : 0 ≤ α := div_nonneg hps_cone.2 (le_of_lt hdet)
            have hα_pos : 0 < α := by
              rcases eq_or_lt_of_le hα_nonneg with h0 | hpos
              · exfalso
                rw [← h0, zero_smul] at hCramer
                exact hds_mem.2 hCramer
              · exact hpos
            refine ⟨(δ / 2) / α, div_pos (by linarith) hα_pos, ?_⟩
            have hα_ne : α ≠ 0 := ne_of_gt hα_pos
            calc u = α⁻¹ • (α • u) := by rw [inv_smul_smul₀ hα_ne]
              _ = α⁻¹ • ((δ / 2) • d_s) := by rw [← hCramer]
              _ = ((δ / 2) / α) • d_s := by rw [smul_smul]; congr 1; ring
          · rintro ⟨t, ht, rfl⟩
            have heq : det2D u p_s = ((δ / 2) / t) * det2D u (t • d_s) := by
              calc det2D u p_s = (δ / 2) * det2D u d_s := by dsimp [det2D, p_s]; ring
                _ = (((δ / 2) / t) * t) * det2D u d_s := by rw [div_mul_cancel₀ _ (ne_of_gt ht)]
                _ = ((δ / 2) / t) * det2D u (t • d_s) := by dsimp [det2D]; ring
            have hups_pos : 0 < det2D u p_s := by
              rw [heq]
              exact mul_pos (div_pos (by linarith) ht) hdet
            have hps_cone : p_s ∈ csus_rvf_cone2D u (t • d_s) :=
              ⟨le_of_lt hups_pos, by have h0 : det2D p_s (t • d_s) = 0 := by dsimp [det2D, p_s]; ring
                                     rw [h0]⟩
            exact hps_no_pos ⟨hps_cone, hups_pos⟩
          · intro hpe_cone
            have hpew_zero : det2D p_e w = 0 := by
              rcases lt_or_eq_of_le hpe_cone.2 with hpos | hzero
              · exact False.elim (hpe_no_pos ⟨hpe_cone, hpos⟩)
              · exact hzero.symm
            have hCramer : p_e = (det2D p_e w / det2D u w) • u + (det2D u p_e / det2D u w) • w := by
              ext
              · change p_e.1 = (det2D p_e w / det2D u w) * u.1 + (det2D u p_e / det2D u w) * w.1
                calc p_e.1 = (p_e.1 * det2D u w) / det2D u w := (mul_div_cancel_right₀ p_e.1 hdet_ne).symm
                  _ = (det2D p_e w * u.1 + det2D u p_e * w.1) / det2D u w := by
                      congr 1; dsimp [det2D]; ring
                  _ = (det2D p_e w / det2D u w) * u.1 + (det2D u p_e / det2D u w) * w.1 := by ring
              · change p_e.2 = (det2D p_e w / det2D u w) * u.2 + (det2D u p_e / det2D u w) * w.2
                calc p_e.2 = (p_e.2 * det2D u w) / det2D u w := (mul_div_cancel_right₀ p_e.2 hdet_ne).symm
                  _ = (det2D p_e w * u.2 + det2D u p_e * w.2) / det2D u w := by
                      congr 1; dsimp [det2D]; ring
                  _ = (det2D p_e w / det2D u w) * u.2 + (det2D u p_e / det2D u w) * w.2 := by ring
            rw [hpew_zero, zero_div, zero_smul, zero_add] at hCramer
            let β : ℝ := det2D u p_e / det2D u w
            change p_e = β • w at hCramer
            have hβ_nonneg : 0 ≤ β := div_nonneg hpe_cone.1 (le_of_lt hdet)
            have hβ_pos : 0 < β := by
              rcases eq_or_lt_of_le hβ_nonneg with h0 | hpos
              · exfalso
                rw [← h0, zero_smul] at hCramer
                exact hde_mem.2 hCramer
              · exact hpos
            refine ⟨(δ / 2) / β, div_pos (by linarith) hβ_pos, ?_⟩
            have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
            calc w = β⁻¹ • (β • w) := by rw [inv_smul_smul₀ hβ_ne]
              _ = β⁻¹ • ((δ / 2) • d_e) := by rw [← hCramer]
              _ = ((δ / 2) / β) • d_e := by rw [smul_smul]; congr 1; ring
          · rintro ⟨t, ht, rfl⟩
            have heq : det2D p_e w = ((δ / 2) / t) * det2D (t • d_e) w := by
              calc det2D p_e w = (δ / 2) * det2D d_e w := by dsimp [det2D, p_e]; ring
                _ = (((δ / 2) / t) * t) * det2D d_e w := by rw [div_mul_cancel₀ _ (ne_of_gt ht)]
                _ = ((δ / 2) / t) * det2D (t • d_e) w := by dsimp [det2D]; ring
            have hpew_pos : 0 < det2D p_e w := by
              rw [heq]
              exact mul_pos (div_pos (by linarith) ht) hdet
            have hpe_cone : p_e ∈ csus_rvf_cone2D (t • d_e) w :=
              ⟨by have h0 : det2D (t • d_e) p_e = 0 := by dsimp [det2D, p_e]; ring
                  rw [h0], le_of_lt hpew_pos⟩
            exact hpe_no_pos ⟨hpe_cone, hpew_pos⟩
        · intro u hu_cone hu_ne hnot_s hnot_e
          let M_u := |u.1| + |u.2|
          have hMu_pos : 0 < M_u := by
            by_contra hle
            have hle' : M_u ≤ 0 := not_lt.mp hle
            have h1 : |u.1| = 0 := by dsimp [M_u] at hle'; linarith [abs_nonneg u.1, abs_nonneg u.2]
            have h2 : |u.2| = 0 := by dsimp [M_u] at hle'; linarith [abs_nonneg u.1, abs_nonneg u.2]
            exact hu_ne (Prod.ext (abs_eq_zero.mp h1) (abs_eq_zero.mp h2))
          let c_u := δ / (2 * M_u)
          have hcu_pos : 0 < c_u := div_pos hδ (by linarith)
          let p₀ := c_u • u
          cases c_kind with
          | full => exact False.elim (hne_full rfl)
          | upperHalf =>
            have hu_cone' : 0 ≤ u.2 := hu_cone
            have hu2_pos : 0 < u.2 := by
              rcases lt_or_eq_of_le hu_cone' with hpos | hzero
              · exact hpos
              · exfalso
                rcases lt_trichotomy u.1 0 with hneg | hz1 | hpos1
                · exact hnot_e ⟨-u.1, by linarith, Prod.ext (by dsimp [d_e, csus_rvf_endDir]; ring)
                    (by dsimp [d_e, csus_rvf_endDir]; linarith)⟩
                · exact hu_ne (Prod.ext hz1 hzero.symm)
                · exact hnot_s ⟨u.1, hpos1, Prod.ext (by dsimp [d_s, csus_rvf_startDir]; ring)
                    (by dsimp [d_s, csus_rvf_startDir]; linarith)⟩
            have hp₀_2 : 0 < p₀.2 := mul_pos hcu_pos hu2_pos
            exact hGerm u hu_ne (le_of_lt hp₀_2) ⟨p₀.2, hp₀_2, fun q _ hq2 => by
              change 0 ≤ q.2; linarith [(abs_lt.mp hq2).1]⟩
          | firstQuad =>
            have hu1_pos : 0 < u.1 := by
              rcases lt_or_eq_of_le hu_cone.1 with hpos | hzero
              · exact hpos
              · exfalso
                rcases lt_or_eq_of_le hu_cone.2 with hpos2 | hzero2
                · exact hnot_e ⟨u.2, hpos2, Prod.ext (by dsimp [d_e, csus_rvf_endDir]; linarith)
                    (by dsimp [d_e, csus_rvf_endDir]; ring)⟩
                · exact hu_ne (Prod.ext hzero.symm hzero2.symm)
            have hu2_pos : 0 < u.2 := by
              rcases lt_or_eq_of_le hu_cone.2 with hpos | hzero
              · exact hpos
              · exfalso
                exact hnot_s ⟨u.1, hu1_pos, Prod.ext (by dsimp [d_s, csus_rvf_startDir]; ring)
                  (by dsimp [d_s, csus_rvf_startDir]; linarith)⟩
            have hp₀_1 : 0 < p₀.1 := mul_pos hcu_pos hu1_pos
            have hp₀_2 : 0 < p₀.2 := mul_pos hcu_pos hu2_pos
            exact hGerm u hu_ne ⟨le_of_lt hp₀_1, le_of_lt hp₀_2⟩
              ⟨min p₀.1 p₀.2, lt_min hp₀_1 hp₀_2, fun q hq1 hq2 => ⟨by
                linarith [(abs_lt.mp hq1).1, min_le_left p₀.1 p₀.2], by
                linarith [(abs_lt.mp hq2).1, min_le_right p₀.1 p₀.2]⟩⟩
          | reflexThreeQuad =>
            have hu_pos : 0 < u.1 ∨ 0 < u.2 := by
              by_contra hle
              have hle1 : u.1 ≤ 0 := not_lt.mp (fun h => hle (Or.inl h))
              have hle2 : u.2 ≤ 0 := not_lt.mp (fun h => hle (Or.inr h))
              rcases hu_cone with hu1_ge | hu2_ge
              · have hu1_0 : u.1 = 0 := le_antisymm hle1 hu1_ge
                rcases lt_or_eq_of_le hle2 with hu2_neg | hu2_0
                · exact hnot_s ⟨-u.2, by linarith, Prod.ext
                    (by dsimp [d_s, csus_rvf_startDir]; linarith)
                    (by dsimp [d_s, csus_rvf_startDir]; ring)⟩
                · exact hu_ne (Prod.ext hu1_0 hu2_0)
              · have hu2_0 : u.2 = 0 := le_antisymm hle2 hu2_ge
                rcases lt_or_eq_of_le hle1 with hu1_neg | hu1_0
                · exact hnot_e ⟨-u.1, by linarith, Prod.ext
                    (by dsimp [d_e, csus_rvf_endDir]; ring)
                    (by dsimp [d_e, csus_rvf_endDir]; linarith)⟩
                · exact hu_ne (Prod.ext hu1_0 hu2_0)
            rcases hu_pos with hu1_pos | hu2_pos
            · have hp₀_1 : 0 < p₀.1 := mul_pos hcu_pos hu1_pos
              exact hGerm u hu_ne (Or.inl (le_of_lt hp₀_1))
                ⟨p₀.1, hp₀_1, fun q hq1 _ => Or.inl (by linarith [(abs_lt.mp hq1).1])⟩
            · have hp₀_2 : 0 < p₀.2 := mul_pos hcu_pos hu2_pos
              exact hGerm u hu_ne (Or.inr (le_of_lt hp₀_2))
                ⟨p₀.2, hp₀_2, fun q _ hq2 => Or.inr (by linarith [(abs_lt.mp hq2).1])⟩

  have hFanAssembly :
      csus_rvf_StdConeSpec →
      ∀ (S : List AnnTri3) (v : R3),
        csus_sls_IsPreSurf S →
        v ∈ annSurfVerts S →
        csus_rvf_HasLocalPlanarChart S v →
        IsValidVertexFan (annLinkArrows S v) v := by
    clear hConeSpec
    intro hCone S v hPre hv hChart
    obtain ⟨hS_nodup, hDir_nodup, hNonCol, hInter⟩ := hPre
    let K_v : List AnnTri3 :=
      S.filter (fun t => @decide (v ∈ ({t.1, t.2.1, t.2.2} : Set R3)) (Classical.propDecidable _))
    have hMem_Kv : ∀ t : AnnTri3, t ∈ K_v ↔ t ∈ S ∧ v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
      intro t
      simp only [K_v, List.mem_filter, decide_eq_true_eq]
    have hKv_ne : K_v ≠ [] := by
      unfold annSurfVerts at hv
      rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap] at hv
      rcases hv with ⟨t₀, ht₀S, ht₀v⟩
      have hv_set : v ∈ ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht₀v
        simpa using ht₀v
      have ht₀K : t₀ ∈ K_v := (hMem_Kv t₀).mpr ⟨ht₀S, hv_set⟩
      intro hnil
      rw [hnil] at ht₀K
      exact List.not_mem_nil ht₀K
    have hDecT : ∀ {p : Prop}, p → @decide p (Classical.propDecidable p) = true :=
      fun hp => @decide_eq_true _ (Classical.propDecidable _) hp
    have hDecF : ∀ {p : Prop}, ¬ p → @decide p (Classical.propDecidable p) = false :=
      fun hnp => @decide_eq_false _ (Classical.propDecidable _) hnp
    classical
    obtain ⟨X_loc, P, c_kind, δ₀, hδ₀_pos, hv_X, hX_sub, hPv, hInjP, hTri, hImg⟩ := hChart
    have hPv0 : P v = 0 := hPv
    change X_loc ⊆ annSurfCarrier K_v at hX_sub
    change ∀ t ∈ K_v,
      (∃ A : R3 →ᵃ[ℝ] ℝ × ℝ, Set.EqOn P A (annTriSet t)) ∧
      0 < det2D (P t.2.1 - P t.1) (P t.2.2 - P t.1) ∧
      ∀ y ∈ annTriSet t, P y ∈ csus_rvf_openSq2 δ₀ → y ∈ X_loc at hTri

    let arrOf : AnnTri3 → R3 × R3 := fun t =>
      if @decide (v = t.1) (Classical.propDecidable _) then (t.2.1, t.2.2)
      else if @decide (v = t.2.1) (Classical.propDecidable _) then (t.2.2, t.1)
      else (t.1, t.2.1)

    let arrows : List (R3 × R3) := annLinkArrows S v

    have hArrows_eq : arrows = K_v.map arrOf := by
      have hGen : ∀ L : List AnnTri3,
          annLinkArrows L v =
            (L.filter (fun t => @decide (v ∈ ({t.1, t.2.1, t.2.2} : Set R3))
              (Classical.propDecidable _))).map arrOf := by
        intro L
        induction L with
        | nil => rfl
        | cons t ts ih =>
          unfold annLinkArrows
          rw [List.filterMap_cons, List.filter_cons]
          by_cases h1 : v = t.1
          · have hmem' : v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := Or.inl h1
            have hb1 := hDecT h1
            have hbm := hDecT hmem'
            have harr : arrOf t = (t.2.1, t.2.2) := by simp only [arrOf, hb1, ↓reduceIte]
            simp only [hb1, hbm, ↓reduceIte, List.map_cons, harr]
            exact congrArg ((t.2.1, t.2.2) :: ·) ih
          · have hb1 := hDecF h1
            by_cases h2 : v = t.2.1
            · have hmem' : v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := Or.inr (Or.inl h2)
              have hb2 := hDecT h2
              have hbm := hDecT hmem'
              have harr : arrOf t = (t.2.2, t.1) := by
                simp only [arrOf, hb1, hb2, Bool.false_eq_true, ↓reduceIte]
              simp only [hb1, hb2, hbm, Bool.false_eq_true, ↓reduceIte, List.map_cons, harr]
              exact congrArg ((t.2.2, t.1) :: ·) ih
            · have hb2 := hDecF h2
              by_cases h3 : v = t.2.2
              · have hmem' : v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := Or.inr (Or.inr h3)
                have hb3 := hDecT h3
                have hbm := hDecT hmem'
                have harr : arrOf t = (t.1, t.2.1) := by
                  simp only [arrOf, hb1, hb2, Bool.false_eq_true, ↓reduceIte]
                simp only [hb1, hb2, hb3, hbm, Bool.false_eq_true, ↓reduceIte, List.map_cons, harr]
                exact congrArg ((t.1, t.2.1) :: ·) ih
              · have hb3 := hDecF h3
                have hnmem : v ∉ ({t.1, t.2.1, t.2.2} : Set R3) := by simp [h1, h2, h3]
                have hbm := hDecF hnmem
                simp only [hb1, hb2, hb3, hbm, Bool.false_eq_true, ↓reduceIte]
                exact ih
      exact hGen S

    have hArrows_ne : arrows ≠ [] := by
      rw [hArrows_eq]
      rcases K_v with _ | ⟨_, _⟩
      · exact False.elim (hKv_ne rfl)
      · simp

    have hTriDist : ∀ t ∈ S, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
      intro t ht
      have hnc := hNonCol t ht
      refine ⟨?_, ?_, ?_⟩
      · intro h12
        apply hnc
        refine (collinear_pair ℝ t.1 t.2.2).subset ?_
        intro x hx
        rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inl h12.symm
        · exact Or.inr rfl
      · intro h23
        apply hnc
        refine (collinear_pair ℝ t.1 t.2.1).subset ?_
        intro x hx
        rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr h23.symm
      · intro h31
        apply hnc
        refine (collinear_pair ℝ t.1 t.2.1).subset ?_
        intro x hx
        rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inl h31

    have hArrProps : ∀ t ∈ K_v,
        let e := arrOf t
        ({t.1, t.2.1, t.2.2} : Set R3) = {v, e.1, e.2} ∧
        e.1 ≠ v ∧ e.2 ≠ v ∧ e.1 ≠ e.2 ∧
        (v, e.1) ∈ ([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] : List (R3 × R3)) ∧
        (e.2, v) ∈ ([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] : List (R3 × R3)) ∧
        0 < det2D (P e.1) (P e.2) := by
      intro t htK
      obtain ⟨htS, hv_t⟩ := (hMem_Kv t).mp htK
      obtain ⟨h12, h23, h31⟩ := hTriDist t htS
      have hdet_t : 0 < det2D (P t.2.1 - P t.1) (P t.2.2 - P t.1) := (hTri t htK).2.1
      dsimp only
      by_cases hv1 : v = t.1
      · have hb1 := hDecT hv1
        have he : arrOf t = (t.2.1, t.2.2) := by simp only [arrOf, hb1, ↓reduceIte]
        rw [he]
        refine ⟨by subst hv1; rfl, ?_, ?_, h23, by subst hv1; simp, by subst hv1; simp, ?_⟩
        · subst hv1; exact h12.symm
        · subst hv1; exact h31
        · have hp0 : P t.1 = (0, 0) := hv1 ▸ hPv
          have heq : det2D (P t.2.1 - P t.1) (P t.2.2 - P t.1) = det2D (P t.2.1) (P t.2.2) := by
            rw [hp0]; dsimp [det2D]; ring
          linarith
      · have hb1 := hDecF hv1
        by_cases hv2 : v = t.2.1
        · have hb2 := hDecT hv2
          have he : arrOf t = (t.2.2, t.1) := by
            simp only [arrOf, hb1, hb2, Bool.false_eq_true, ↓reduceIte]
          rw [he]
          refine ⟨?_, ?_, ?_, h31, by subst hv2; simp, by subst hv2; simp, ?_⟩
          · subst hv2; ext x; simp; tauto
          · subst hv2; exact h23.symm
          · subst hv2; exact h12
          · have hp0 : P t.2.1 = (0, 0) := hv2 ▸ hPv
            have heq : det2D (P t.2.1 - P t.1) (P t.2.2 - P t.1) = det2D (P t.2.2) (P t.1) := by
              rw [hp0]; dsimp [det2D]; ring
            linarith
        · have hb2 := hDecF hv2
          have hv3 : v = t.2.2 := by
            rcases hv_t with h | h | h
            · exact False.elim (hv1 h)
            · exact False.elim (hv2 h)
            · exact h
          have he : arrOf t = (t.1, t.2.1) := by
            simp only [arrOf, hb1, hb2, Bool.false_eq_true, ↓reduceIte]
          rw [he]
          refine ⟨?_, ?_, ?_, h12, by subst hv3; simp, by subst hv3; simp, ?_⟩
          · subst hv3; ext x; simp; tauto
          · subst hv3; exact h31.symm
          · subst hv3; exact h23
          · have hp0 : P t.2.2 = (0, 0) := hv3 ▸ hPv
            have heq : det2D (P t.2.1 - P t.1) (P t.2.2 - P t.1) = det2D (P t.1) (P t.2.1) := by
              rw [hp0]; dsimp [det2D]; ring
            linarith

    have hSub_edges : ∀ {L₁ L₂ : List AnnTri3}, L₁.Sublist L₂ →
        (annDirEdges L₁).Sublist (annDirEdges L₂) := by
      intro L₁ L₂ hsub
      induction hsub with
      | slnil => exact List.Sublist.slnil
      | cons a _ ih =>
        unfold annDirEdges at ih ⊢
        rw [List.flatMap_cons]
        exact ih.trans (List.sublist_append_right _ _)
      | cons_cons a _ ih =>
        unfold annDirEdges at ih ⊢
        rw [List.flatMap_cons, List.flatMap_cons]
        exact List.Sublist.append (List.Sublist.refl _) ih

    have hDirKv_nodup : (annDirEdges K_v).Nodup :=
      hDir_nodup.sublist (hSub_edges (List.filter_sublist))

    have hNodup_fst_snd :
        ((K_v.map arrOf).map Prod.fst).Nodup ∧ ((K_v.map arrOf).map Prod.snd).Nodup := by
      have hGen : ∀ L : List AnnTri3,
          (annDirEdges L).Nodup →
          (∀ t ∈ L,
            (v, (arrOf t).1) ∈ ([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] : List (R3 × R3)) ∧
            ((arrOf t).2, v) ∈ ([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] : List (R3 × R3))) →
          ((L.map arrOf).map Prod.fst).Nodup ∧ ((L.map arrOf).map Prod.snd).Nodup := by
        intro L
        induction L with
        | nil => intro _ _; exact ⟨List.nodup_nil, List.nodup_nil⟩
        | cons t ts ih =>
          intro hnd hall
          unfold annDirEdges at hnd
          rw [List.flatMap_cons, List.nodup_append] at hnd
          rcases hnd with ⟨_, hnd_ts, hdisj⟩
          obtain ⟨ih1, ih2⟩ := ih hnd_ts (fun t' ht' => hall t' (List.mem_cons_of_mem _ ht'))
          have ht_in := hall t List.mem_cons_self
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨⟨?_, ih1⟩, ⟨?_, ih2⟩⟩
          · intro hmem
            rw [List.mem_map] at hmem
            rcases hmem with ⟨e', he'_map, heq1⟩
            rcases List.mem_map.mp he'_map with ⟨t', ht'ts, rfl⟩
            have ht'_in := (hall t' (List.mem_cons_of_mem _ ht'ts)).1
            have hmem_ts : (v, (arrOf t).1) ∈ annDirEdges ts := by
              rw [← heq1]
              unfold annDirEdges
              exact List.mem_flatMap.mpr ⟨t', ht'ts, ht'_in⟩
            exact hdisj _ ht_in.1 _ hmem_ts rfl
          · intro hmem
            rw [List.mem_map] at hmem
            rcases hmem with ⟨e', he'_map, heq2⟩
            rcases List.mem_map.mp he'_map with ⟨t', ht'ts, rfl⟩
            have ht'_in := (hall t' (List.mem_cons_of_mem _ ht'ts)).2
            have hmem_ts : ((arrOf t).2, v) ∈ annDirEdges ts := by
              rw [← heq2]
              unfold annDirEdges
              exact List.mem_flatMap.mpr ⟨t', ht'ts, ht'_in⟩
            exact hdisj _ ht_in.2 _ hmem_ts rfl
      exact hGen K_v hDirKv_nodup (fun t ht => ⟨(hArrProps t ht).2.2.2.2.1, (hArrProps t ht).2.2.2.2.2.1⟩)

    have hFst_nodup : (arrows.map Prod.fst).Nodup := by rw [hArrows_eq]; exact hNodup_fst_snd.1
    have hSnd_nodup : (arrows.map Prod.snd).Nodup := by rw [hArrows_eq]; exact hNodup_fst_snd.2
    have hArrows_nodup : arrows.Nodup := List.Nodup.of_map Prod.fst hFst_nodup

    have hMem_arrows : ∀ e : R3 × R3, e ∈ arrows ↔ ∃ t ∈ K_v, arrOf t = e := by
      intro e
      rw [hArrows_eq, List.mem_map]

    have hEdgeProps : ∀ e ∈ arrows,
        e.1 ≠ v ∧ e.2 ≠ v ∧ e.1 ≠ e.2 ∧ 0 < det2D (P e.1) (P e.2) ∧
        P e.1 ≠ (0, 0) ∧ P e.2 ≠ (0, 0) := by
      intro e he
      rcases (hMem_arrows e).mp he with ⟨t, ht, rfl⟩
      have hp := hArrProps t ht
      have hdet := hp.2.2.2.2.2.2
      refine ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hdet, ?_, ?_⟩
      · intro hz; rw [hz] at hdet; dsimp [det2D] at hdet; linarith
      · intro hz; rw [hz] at hdet; dsimp [det2D] at hdet; linarith

    have hConv3 : ∀ (p₀ p₁ p₂ : R3),
        convexHull ℝ ({p₀, p₁, p₂} : Set R3) =
          {y : R3 | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧
            w₀ + w₁ + w₂ = 1 ∧ y = w₀ • p₀ + w₁ • p₁ + w₂ • p₂} := by
      intro p₀ p₁ p₂
      refine Set.Subset.antisymm ?_ ?_
      · refine convexHull_min ?_ ?_
        · intro y hy
          rcases hy with rfl | rfl | rfl
          · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
          · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
          · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · rintro x ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum_a, rfl⟩
            y ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hsum_b, rfl⟩ c d hc hd hcd
          refine ⟨c * a₀ + d * b₀, c * a₁ + d * b₁, c * a₂ + d * b₂,
            add_nonneg (mul_nonneg hc ha₀) (mul_nonneg hd hb₀),
            add_nonneg (mul_nonneg hc ha₁) (mul_nonneg hd hb₁),
            add_nonneg (mul_nonneg hc ha₂) (mul_nonneg hd hb₂),
            by calc (c * a₀ + d * b₀) + (c * a₁ + d * b₁) + (c * a₂ + d * b₂)
                  = c * (a₀ + a₁ + a₂) + d * (b₀ + b₁ + b₂) := by ring
                _ = 1 := by rw [hsum_a, hsum_b]; linarith,
            by module⟩
      · rintro y ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
        have hconv := convex_convexHull ℝ ({p₀, p₁, p₂} : Set R3)
        have hp₀ : p₀ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) :=
          subset_convexHull ℝ _ (by simp)
        have hp₁ : p₁ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) :=
          subset_convexHull ℝ _ (by simp)
        have hp₂ : p₂ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) :=
          subset_convexHull ℝ _ (by simp)
        rcases eq_or_lt_of_le (add_nonneg hw₁ hw₂) with hzero | hpos
        · have hw₁0 : w₁ = 0 := by linarith
          have hw₂0 : w₂ = 0 := by linarith
          have hw₀1 : w₀ = 1 := by linarith
          rw [hw₀1, hw₁0, hw₂0]
          simpa using hp₀
        · have hne : w₁ + w₂ ≠ 0 := ne_of_gt hpos
          let z : R3 := (w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂
          have hz : z ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) := by
            refine hconv hp₁ hp₂ (div_nonneg hw₁ (le_of_lt hpos))
              (div_nonneg hw₂ (le_of_lt hpos)) ?_
            calc w₁ / (w₁ + w₂) + w₂ / (w₁ + w₂) = (w₁ + w₂) / (w₁ + w₂) := by ring
              _ = 1 := div_self hne
          have hy_eq : w₀ • p₀ + w₁ • p₁ + w₂ • p₂ = w₀ • p₀ + (w₁ + w₂) • z := by
            dsimp [z]
            rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne]
            abel
          rw [hy_eq]
          exact hconv hp₀ hz hw₀ (le_of_lt hpos) (by linarith)

    have hAff3 : ∀ (A : R3 →ᵃ[ℝ] ℝ × ℝ) (p₀ p₁ p₂ : R3) (w₀ w₁ w₂ : ℝ),
        w₀ + w₁ + w₂ = 1 →
        A (w₀ • p₀ + w₁ • p₁ + w₂ • p₂) = w₀ • A p₀ + w₁ • A p₁ + w₂ • A p₂ := by
      intro A p₀ p₁ p₂ w₀ w₁ w₂ hsum
      have hrew : w₀ • p₀ + w₁ • p₁ + w₂ • p₂ =
          (w₁ • (p₁ -ᵥ p₀) + w₂ • (p₂ -ᵥ p₀)) +ᵥ p₀ := by
        have hw₀ : w₀ = 1 - w₁ - w₂ := by linarith
        rw [hw₀, vadd_eq_add, vsub_eq_sub, vsub_eq_sub]
        module
      rw [hrew, AffineMap.map_vadd, A.linear.map_add, A.linear.map_smul, A.linear.map_smul,
        AffineMap.linear_apply_vsub, AffineMap.linear_apply_vsub]
      have hw₀ : w₀ = 1 - w₁ - w₂ := by linarith
      rw [hw₀, vadd_eq_add, vsub_eq_sub, vsub_eq_sub]
      module

    have hExists_dmin : ∃ d_min : ℝ, 0 < d_min ∧
        ∀ e ∈ arrows, d_min ≤ det2D (P e.1) (P e.2) := by
      have hGen : ∀ L : List (R3 × R3), L ≠ [] →
          (∀ e ∈ L, 0 < det2D (P e.1) (P e.2)) →
          ∃ d_min : ℝ, 0 < d_min ∧ ∀ e ∈ L, d_min ≤ det2D (P e.1) (P e.2) := by
        intro L
        induction L with
        | nil => intro h; exact False.elim (h rfl)
        | cons e₀ es ih =>
          intro _ hall
          have he₀ := hall e₀ List.mem_cons_self
          rcases es with _ | ⟨e₁, es'⟩
          · exact ⟨det2D (P e₀.1) (P e₀.2), he₀, fun e he => by
              simp only [List.mem_singleton] at he; rw [he]⟩
          · obtain ⟨dm, hdm_pos, hdm_le⟩ :=
              ih (List.cons_ne_nil _ _) (fun e he => hall e (List.mem_cons_of_mem _ he))
            refine ⟨min (det2D (P e₀.1) (P e₀.2)) dm, lt_min he₀ hdm_pos, ?_⟩
            intro e he
            rcases List.mem_cons.mp he with rfl | hes
            · exact min_le_left _ _
            · exact le_trans (min_le_right _ _) (hdm_le e hes)
      exact hGen arrows hArrows_ne (fun e he => (hEdgeProps e he).2.2.2.1)
    obtain ⟨d_min, hdmin_pos, hdmin_le⟩ := hExists_dmin

    let M_list : List ℝ := arrows.map (fun e => |(P e.1).1| + |(P e.1).2| + |(P e.2).1| + |(P e.2).2|)
    have hM_nonneg : ∀ x ∈ M_list, (0 : ℝ) ≤ x := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨e, _, rfl⟩
      positivity
    let M_max : ℝ := 1 + M_list.sum
    have hMmax_pos : 0 < M_max := by
      dsimp [M_max]
      linarith [List.sum_nonneg hM_nonneg]
    have hMmax_ge : ∀ e ∈ arrows,
        |(P e.1).1| + |(P e.1).2| + |(P e.2).1| + |(P e.2).2| ≤ M_max := by
      intro e he
      have hle : |(P e.1).1| + |(P e.1).2| + |(P e.2).1| + |(P e.2).2| ≤ M_list.sum :=
        List.single_le_sum hM_nonneg _ (List.mem_map.mpr ⟨e, he, rfl⟩)
      dsimp [M_max]
      linarith

    let δ : ℝ := min δ₀ (d_min / (4 * M_max))
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (div_pos hdmin_pos (by linarith))
    have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
    have hδ_cramer : δ * M_max ≤ d_min / 4 := by
      have hle : δ ≤ d_min / (4 * M_max) := min_le_right _ _
      calc δ * M_max ≤ (d_min / (4 * M_max)) * M_max := mul_le_mul_of_nonneg_right hle (le_of_lt hMmax_pos)
        _ = d_min / 4 := by
            have hne : M_max ≠ 0 := ne_of_gt hMmax_pos
            calc (d_min / (4 * M_max)) * M_max = ((d_min / 4) / M_max) * M_max := by ring
              _ = d_min / 4 := div_mul_cancel₀ _ hne

    have hTriConeFwd : ∀ t ∈ K_v, ∀ y ∈ annTriSet t,
        P y ∈ csus_rvf_cone2D (P (arrOf t).1) (P (arrOf t).2) := by
      intro t ht y hy
      obtain ⟨hset_eq, _, _, _, _, _, hdet_ab⟩ := hArrProps t ht
      obtain ⟨⟨A, hEqA⟩, _, _⟩ := hTri t ht
      have hy_hull : y ∈ convexHull ℝ ({v, (arrOf t).1, (arrOf t).2} : Set R3) := by
        unfold annTriSet at hy
        rwa [hset_eq] at hy
      rw [hConv3] at hy_hull
      rcases hy_hull with ⟨w₀, α, β, _, hα, hβ, hsum, hy_eq⟩
      have hv_t : v ∈ annTriSet t := by
        unfold annTriSet; rw [hset_eq]; exact subset_convexHull ℝ _ (by simp)
      have ha_t : (arrOf t).1 ∈ annTriSet t := by
        unfold annTriSet; rw [hset_eq]; exact subset_convexHull ℝ _ (by simp)
      have hb_t : (arrOf t).2 ∈ annTriSet t := by
        unfold annTriSet; rw [hset_eq]; exact subset_convexHull ℝ _ (by simp)
      have hPy : P y = α • P (arrOf t).1 + β • P (arrOf t).2 := by
        rw [hEqA hy, hy_eq, hAff3 A v (arrOf t).1 (arrOf t).2 w₀ α β hsum,
          ← hEqA hv_t, ← hEqA ha_t, ← hEqA hb_t, hPv0, smul_zero, zero_add]
      rw [hPy]
      refine ⟨?_, ?_⟩
      · have heq : det2D (P (arrOf t).1) (α • P (arrOf t).1 + β • P (arrOf t).2) =
            β * det2D (P (arrOf t).1) (P (arrOf t).2) := by dsimp [det2D]; ring
        rw [heq]; exact mul_nonneg hβ (le_of_lt hdet_ab)
      · have heq : det2D (α • P (arrOf t).1 + β • P (arrOf t).2) (P (arrOf t).2) =
            α * det2D (P (arrOf t).1) (P (arrOf t).2) := by dsimp [det2D]; ring
        rw [heq]; exact mul_nonneg hα (le_of_lt hdet_ab)

    have hTriConeLift : ∀ t ∈ K_v,
        ∀ q ∈ csus_rvf_openSq2 δ ∩ csus_rvf_cone2D (P (arrOf t).1) (P (arrOf t).2),
        let a := (arrOf t).1
        let b := (arrOf t).2
        let d := det2D (P a) (P b)
        let α := det2D q (P b) / d
        let β := det2D (P a) q / d
        let y := (1 - α - β) • v + α • a + β • b
        0 ≤ α ∧ 0 ≤ β ∧ α + β < 1 / 2 ∧ y ∈ annTriSet t ∧ y ∈ X_loc ∧ P y = q := by
      intro t ht q ⟨hq_sq, hq_cone⟩
      dsimp only
      let a := (arrOf t).1
      let b := (arrOf t).2
      have he_mem : (a, b) ∈ arrows := (hMem_arrows (a, b)).mpr ⟨t, ht, rfl⟩
      obtain ⟨hset_eq, _, _, _, _, _, hdet_ab⟩ := hArrProps t ht
      obtain ⟨⟨A, hEqA⟩, _, hInX⟩ := hTri t ht
      let d := det2D (P a) (P b)
      obtain ⟨_, hCram⟩ := hCone.1 (P a) (P b) hdet_ab
      obtain ⟨hq_decomp, hq_iff⟩ := hCram q
      obtain ⟨hα_nn, hβ_nn⟩ := hq_iff.mp hq_cone
      let α := det2D q (P b) / d
      let β := det2D (P a) q / d
      have hd_ge : d_min ≤ d := hdmin_le (a, b) he_mem
      have hM_ge : |(P a).1| + |(P a).2| + |(P b).1| + |(P b).2| ≤ M_max := hMmax_ge (a, b) he_mem
      have hdet_qb_le : det2D q (P b) ≤ δ * (|(P b).1| + |(P b).2|) := by
        have h1 : |q.1 * (P b).2| ≤ δ * |(P b).2| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (le_of_lt hq_sq.1) (abs_nonneg _)
        have h2 : |q.2 * (P b).1| ≤ δ * |(P b).1| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (le_of_lt hq_sq.2) (abs_nonneg _)
        dsimp [det2D]
        linarith [le_abs_self (q.1 * (P b).2), le_abs_self (-(q.2 * (P b).1)), abs_neg (q.2 * (P b).1)]
      have hdet_aq_le : det2D (P a) q ≤ δ * (|(P a).1| + |(P a).2|) := by
        have h1 : |(P a).1 * q.2| ≤ |(P a).1| * δ := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_of_lt hq_sq.2) (abs_nonneg _)
        have h2 : |(P a).2 * q.1| ≤ |(P a).2| * δ := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_of_lt hq_sq.1) (abs_nonneg _)
        dsimp [det2D]
        linarith [le_abs_self ((P a).1 * q.2), le_abs_self (-((P a).2 * q.1)), abs_neg ((P a).2 * q.1)]
      have hαβ_lt : α + β < 1 / 2 := by
        have hnum : det2D q (P b) + det2D (P a) q ≤ d_min / 4 := by
          calc det2D q (P b) + det2D (P a) q
              ≤ δ * (|(P a).1| + |(P a).2| + |(P b).1| + |(P b).2|) := by linarith
            _ ≤ δ * M_max := mul_le_mul_of_nonneg_left hM_ge (le_of_lt hδ_pos)
            _ ≤ d_min / 4 := hδ_cramer
        have hsum_eq : α + β = (det2D q (P b) + det2D (P a) q) / d := by dsimp [α, β]; ring
        rw [hsum_eq]
        have hd_ne : d ≠ 0 := ne_of_gt hdet_ab
        have hmul : (det2D q (P b) + det2D (P a) q) < (1 / 2) * d := by linarith
        calc (det2D q (P b) + det2D (P a) q) / d < ((1 / 2) * d) / d :=
              div_lt_div_of_pos_right hmul hdet_ab
          _ = 1 / 2 := mul_div_cancel_right₀ (1 / 2) hd_ne
      let y := (1 - α - β) • v + α • a + β • b
      have hy_tri : y ∈ annTriSet t := by
        unfold annTriSet
        rw [hset_eq, hConv3]
        exact ⟨1 - α - β, α, β, by linarith, hα_nn, hβ_nn, by ring, rfl⟩
      have hv_t : v ∈ annTriSet t := by
        unfold annTriSet; rw [hset_eq]; exact subset_convexHull ℝ _ (by simp)
      have ha_t : a ∈ annTriSet t := by
        unfold annTriSet; rw [hset_eq]; exact subset_convexHull ℝ _ (by simp [a])
      have hb_t : b ∈ annTriSet t := by
        unfold annTriSet; rw [hset_eq]; exact subset_convexHull ℝ _ (by simp [b])
      have hPy : P y = q := by
        rw [hEqA hy_tri, hAff3 A v a b (1 - α - β) α β (by ring),
          ← hEqA hv_t, ← hEqA ha_t, ← hEqA hb_t, hPv0, smul_zero, zero_add]
        exact hq_decomp.symm
      have hq_sq0 : P y ∈ csus_rvf_openSq2 δ₀ := by
        rw [hPy]
        exact ⟨lt_of_lt_of_le hq_sq.1 hδ_le_δ₀, lt_of_lt_of_le hq_sq.2 hδ_le_δ₀⟩
      exact ⟨hα_nn, hβ_nn, hαβ_lt, hy_tri, hInX y hy_tri hq_sq0, hPy⟩

    have hConeSubStd : ∀ e ∈ arrows,
        csus_rvf_openSq2 δ ∩ csus_rvf_cone2D (P e.1) (P e.2) ⊆ csus_rvf_stdConeSet c_kind := by
      intro e he q hq
      rcases (hMem_arrows e).mp he with ⟨t, ht, rfl⟩
      have hLift := hTriConeLift t ht q hq
      dsimp only at hLift
      rcases hLift with ⟨_, _, _, _, hyX, hPy⟩
      have hq_sq0 : q ∈ csus_rvf_openSq2 δ₀ :=
        ⟨lt_of_lt_of_le hq.1.1 hδ_le_δ₀, lt_of_lt_of_le hq.1.2 hδ_le_δ₀⟩
      have hmem_lhs : q ∈ csus_rvf_openSq2 δ₀ ∩ (P '' X_loc) := ⟨hq_sq0, _, hyX, hPy⟩
      rw [hImg] at hmem_lhs
      exact hmem_lhs.2

    let C_punc : Set (ℝ × ℝ) :=
      (csus_rvf_openSq2 δ ∩ csus_rvf_stdConeSet c_kind) \ {(0, 0)}

    have hCover_Cpunc : ∀ q ∈ C_punc, ∃ e ∈ arrows, q ∈ csus_rvf_cone2D (P e.1) (P e.2) := by
      intro q ⟨⟨hq_sq, hq_std⟩, _⟩
      have hq_sq0 : q ∈ csus_rvf_openSq2 δ₀ :=
        ⟨lt_of_lt_of_le hq_sq.1 hδ_le_δ₀, lt_of_lt_of_le hq_sq.2 hδ_le_δ₀⟩
      have hmem_rhs : q ∈ csus_rvf_openSq2 δ₀ ∩ csus_rvf_stdConeSet c_kind := ⟨hq_sq0, hq_std⟩
      rw [← hImg] at hmem_rhs
      rcases hmem_rhs.2 with ⟨y, hyX, hPy⟩
      rcases hX_sub hyX with ⟨t, ht, hy_tri⟩
      refine ⟨arrOf t, (hMem_arrows _).mpr ⟨t, ht, rfl⟩, ?_⟩
      rw [← hPy]
      exact hTriConeFwd t ht y hy_tri

    have hHullDetZeroRight : ∀ (A : R3 →ᵃ[ℝ] ℝ × ℝ) (z : R3) (w_dir : ℝ × ℝ) (I : Set R3),
        A v = (0, 0) → det2D (A z) w_dir = 0 → I ⊆ ({v, z} : Set R3) →
        ∀ y ∈ convexHull ℝ I, det2D (A y) w_dir = 0 := by
      intro A z w_dir I hAv hAz hI_sub
      refine convexHull_min ?_ ?_
      · intro x hx
        rcases hI_sub hx with hxv | hxz
        · change det2D (A x) w_dir = 0; rw [hxv, hAv]; dsimp [det2D]; ring
        · change det2D (A x) w_dir = 0; rw [hxz]; exact hAz
      · intro x hx y hy a b _ _ hab
        change det2D (A (a • x + b • y)) w_dir = 0
        have hcombo : A (a • x + b • y) = a • A x + b • A y := by
          simpa using hAff3 A x y 0 a b 0 (by linarith)
        rw [hcombo]
        have hx0 : det2D (A x) w_dir = 0 := hx
        have hy0 : det2D (A y) w_dir = 0 := hy
        calc det2D (a • A x + b • A y) w_dir
            = a * det2D (A x) w_dir + b * det2D (A y) w_dir := by dsimp [det2D]; ring
          _ = 0 := by rw [hx0, hy0]; ring

    have hHullDetZeroLeft : ∀ (A : R3 →ᵃ[ℝ] ℝ × ℝ) (z : R3) (u_dir : ℝ × ℝ) (I : Set R3),
        A v = (0, 0) → det2D u_dir (A z) = 0 → I ⊆ ({v, z} : Set R3) →
        ∀ y ∈ convexHull ℝ I, det2D u_dir (A y) = 0 := by
      intro A z u_dir I hAv hAz hI_sub
      refine convexHull_min ?_ ?_
      · intro x hx
        rcases hI_sub hx with hxv | hxz
        · change det2D u_dir (A x) = 0; rw [hxv, hAv]; dsimp [det2D]; ring
        · change det2D u_dir (A x) = 0; rw [hxz]; exact hAz
      · intro x hx y hy a b _ _ hab
        change det2D u_dir (A (a • x + b • y)) = 0
        have hcombo : A (a • x + b • y) = a • A x + b • A y := by
          simpa using hAff3 A x y 0 a b 0 (by linarith)
        rw [hcombo]
        have hx0 : det2D u_dir (A x) = 0 := hx
        have hy0 : det2D u_dir (A y) = 0 := hy
        calc det2D u_dir (a • A x + b • A y)
            = a * det2D u_dir (A x) + b * det2D u_dir (A y) := by dsimp [det2D]; ring
          _ = 0 := by rw [hx0, hy0]; ring

    have hOpenConeUnique : ∀ e₁ ∈ arrows, ∀ e₂ ∈ arrows, ∀ q ∈ csus_rvf_openSq2 δ,
        0 < det2D (P e₁.1) q → 0 < det2D q (P e₁.2) →
        q ∈ csus_rvf_cone2D (P e₂.1) (P e₂.2) → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ q hq_sq hq1_pos hq2_pos hq_cone2
      rcases (hMem_arrows e₁).mp he₁ with ⟨t₁, ht₁, rfl⟩
      rcases (hMem_arrows e₂).mp he₂ with ⟨t₂, ht₂, rfl⟩
      have hq_cone1 : q ∈ csus_rvf_cone2D (P (arrOf t₁).1) (P (arrOf t₁).2) :=
        ⟨le_of_lt hq1_pos, le_of_lt hq2_pos⟩
      obtain ⟨_, _, _, hy₁_tri, hy₁_X, hPy₁⟩ := hTriConeLift t₁ ht₁ q ⟨hq_sq, hq_cone1⟩
      obtain ⟨_, _, _, hy₂_tri, hy₂_X, hPy₂⟩ := hTriConeLift t₂ ht₂ q ⟨hq_sq, hq_cone2⟩
      let y₁ := (1 - det2D q (P (arrOf t₁).2) / det2D (P (arrOf t₁).1) (P (arrOf t₁).2) -
          det2D (P (arrOf t₁).1) q / det2D (P (arrOf t₁).1) (P (arrOf t₁).2)) • v +
        (det2D q (P (arrOf t₁).2) / det2D (P (arrOf t₁).1) (P (arrOf t₁).2)) • (arrOf t₁).1 +
        (det2D (P (arrOf t₁).1) q / det2D (P (arrOf t₁).1) (P (arrOf t₁).2)) • (arrOf t₁).2
      let y₂ := (1 - det2D q (P (arrOf t₂).2) / det2D (P (arrOf t₂).1) (P (arrOf t₂).2) -
          det2D (P (arrOf t₂).1) q / det2D (P (arrOf t₂).1) (P (arrOf t₂).2)) • v +
        (det2D q (P (arrOf t₂).2) / det2D (P (arrOf t₂).1) (P (arrOf t₂).2)) • (arrOf t₂).1 +
        (det2D (P (arrOf t₂).1) q / det2D (P (arrOf t₂).1) (P (arrOf t₂).2)) • (arrOf t₂).2
      have hy_eq : y₁ = y₂ := hInjP hy₁_X hy₂_X (hPy₁.trans hPy₂.symm)
      have hy_inter : y₁ ∈ annTriSet t₁ ∩ annTriSet t₂ := ⟨hy₁_tri, hy_eq ▸ hy₂_tri⟩
      rw [hInter t₁ ((hMem_Kv t₁).mp ht₁).1 t₂ ((hMem_Kv t₂).mp ht₂).1] at hy_inter
      obtain ⟨hset₁, ha₁_ne_v, hb₁_ne_v, hab₁_ne, _, _, hdet₁⟩ := hArrProps t₁ ht₁
      obtain ⟨hset₂, _, _, _, _, _, hdet₂⟩ := hArrProps t₂ ht₂
      rw [hset₁, hset₂] at hy_inter
      obtain ⟨⟨A₁, hEqA₁⟩, _, _⟩ := hTri t₁ ht₁
      have hv_t₁ : v ∈ annTriSet t₁ := by
        unfold annTriSet; rw [hset₁]; exact subset_convexHull ℝ _ (by simp)
      have hb₁_t₁ : (arrOf t₁).2 ∈ annTriSet t₁ := by
        unfold annTriSet; rw [hset₁]; exact subset_convexHull ℝ _ (by simp)
      have ha₁_t₁ : (arrOf t₁).1 ∈ annTriSet t₁ := by
        unfold annTriSet; rw [hset₁]; exact subset_convexHull ℝ _ (by simp)
      have hAv : A₁ v = (0, 0) := (hEqA₁ hv_t₁).symm.trans hPv
      have hAy₁ : A₁ y₁ = q := (hEqA₁ hy₁_tri).symm.trans hPy₁
      let I : Set R3 := ({v, (arrOf t₁).1, (arrOf t₁).2} : Set R3) ∩ {v, (arrOf t₂).1, (arrOf t₂).2}
      have ha₁_in : (arrOf t₁).1 ∈ ({v, (arrOf t₂).1, (arrOf t₂).2} : Set R3) := by
        by_contra hnot
        have hI_sub : I ⊆ ({v, (arrOf t₁).2} : Set R3) := by
          intro x ⟨hx1, hx2⟩
          rcases hx1 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact False.elim (hnot hx2)
          · exact Or.inr rfl
        have hzero := hHullDetZeroRight A₁ (arrOf t₁).2 (P (arrOf t₁).2) I hAv
          (by rw [← hEqA₁ hb₁_t₁]; dsimp [det2D]; ring) hI_sub y₁ hy_inter
        rw [hAy₁] at hzero
        linarith
      have hb₁_in : (arrOf t₁).2 ∈ ({v, (arrOf t₂).1, (arrOf t₂).2} : Set R3) := by
        by_contra hnot
        have hI_sub : I ⊆ ({v, (arrOf t₁).1} : Set R3) := by
          intro x ⟨hx1, hx2⟩
          rcases hx1 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact False.elim (hnot hx2)
        have hzero := hHullDetZeroLeft A₁ (arrOf t₁).1 (P (arrOf t₁).1) I hAv
          (by rw [← hEqA₁ ha₁_t₁]; dsimp [det2D]; ring) hI_sub y₁ hy_inter
        rw [hAy₁] at hzero
        linarith
      rcases ha₁_in with ha_v | ha_a2 | ha_b2
      · exact False.elim (ha₁_ne_v ha_v)
      · rcases hb₁_in with hb_v | hb_a2 | hb_b2
        · exact False.elim (hb₁_ne_v hb_v)
        · exact False.elim (hab₁_ne (ha_a2.trans hb_a2.symm))
        · exact Prod.ext ha_a2 hb_b2
      · rcases hb₁_in with hb_v | hb_a2 | hb_b2
        · exact False.elim (hb₁_ne_v hb_v)
        · exfalso
          rw [ha_b2, hb_a2] at hdet₁
          have hanti : det2D (P (arrOf t₂).2) (P (arrOf t₂).1) =
              -det2D (P (arrOf t₂).1) (P (arrOf t₂).2) := by dsimp [det2D]; ring
          linarith
        · exact False.elim (hab₁_ne (ha_b2.trans hb_b2.symm))

    let V_arr : Finset R3 := (arrows.map Prod.fst ++ arrows.map Prod.snd).toFinset
    have hMem_Varr : ∀ x : R3, x ∈ V_arr ↔ ∃ e ∈ arrows, x = e.1 ∨ x = e.2 := by
      intro x
      simp only [V_arr, List.mem_toFinset, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
        · exact ⟨e, he, Or.inl rfl⟩
        · exact ⟨e, he, Or.inr rfl⟩
      · rintro ⟨e, he, rfl | rfl⟩
        · exact Or.inl ⟨e, he, rfl⟩
        · exact Or.inr ⟨e, he, rfl⟩

    have hRayInj : ∀ x₁ ∈ V_arr, ∀ x₂ ∈ V_arr,
        csus_rvf_posRay (P x₁) (P x₂) → x₁ = x₂ := by
      intro x₁ hx₁ x₂ hx₂ ⟨κ, hκ_pos, hPx₂⟩
      rcases (hMem_Varr x₁).mp hx₁ with ⟨e₁, he₁, hx₁_e⟩
      rcases (hMem_Varr x₂).mp hx₂ with ⟨e₂, he₂, hx₂_e⟩
      rcases (hMem_arrows e₁).mp he₁ with ⟨t₁, ht₁, rfl⟩
      rcases (hMem_arrows e₂).mp he₂ with ⟨t₂, ht₂, rfl⟩
      obtain ⟨hset₁, ha₁_ne_v, hb₁_ne_v, _, _, _, hdet₁⟩ := hArrProps t₁ ht₁
      obtain ⟨hset₂, _, _, _, _, _, hdet₂⟩ := hArrProps t₂ ht₂
      obtain ⟨⟨A₁, hEqA₁⟩, _, hInX₁⟩ := hTri t₁ ht₁
      obtain ⟨⟨A₂, hEqA₂⟩, _, hInX₂⟩ := hTri t₂ ht₂
      let D₁ : ℝ := |(P x₁).1| + |(P x₁).2| + 1
      have hD₁_pos : 0 < D₁ := by dsimp [D₁]; linarith [abs_nonneg (P x₁).1, abs_nonneg (P x₁).2]
      let lam₁ : ℝ := min (1 / 2) (min (κ / 2) (δ₀ / (2 * D₁)))
      have hlam₁_pos : 0 < lam₁ :=
        lt_min (by norm_num) (lt_min (by linarith) (div_pos hδ₀_pos (by linarith)))
      have hlam₁_lt1 : lam₁ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      let lam₂ : ℝ := lam₁ / κ
      have hlam₂_pos : 0 < lam₂ := div_pos hlam₁_pos hκ_pos
      have hlam₂_lt1 : lam₂ < 1 := by
        have hle : lam₁ ≤ κ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        calc lam₁ / κ ≤ (κ / 2) / κ := div_le_div_of_nonneg_right hle (le_of_lt hκ_pos)
          _ = 1 / 2 := by
              calc (κ / 2) / κ = ((1 / 2) * κ) / κ := by ring
                _ = 1 / 2 := mul_div_cancel_right₀ (1 / 2) (ne_of_gt hκ_pos)
          _ < 1 := by norm_num
      let y₁ : R3 := (1 - lam₁) • v + lam₁ • x₁
      let y₂ : R3 := (1 - lam₂) • v + lam₂ • x₂
      have hv_t₁ : v ∈ annTriSet t₁ := by
        unfold annTriSet; rw [hset₁]; exact subset_convexHull ℝ _ (by simp)
      have hx₁_t₁ : x₁ ∈ annTriSet t₁ := by
        unfold annTriSet; rw [hset₁]; apply subset_convexHull ℝ _
        rcases hx₁_e with rfl | rfl <;> simp
      have hy₁_tri : y₁ ∈ annTriSet t₁ :=
        (convex_convexHull ℝ _) hv_t₁ hx₁_t₁ (by linarith) (le_of_lt hlam₁_pos) (by ring)
      have hv_t₂ : v ∈ annTriSet t₂ := by
        unfold annTriSet; rw [hset₂]; exact subset_convexHull ℝ _ (by simp)
      have hx₂_t₂ : x₂ ∈ annTriSet t₂ := by
        unfold annTriSet; rw [hset₂]; apply subset_convexHull ℝ _
        rcases hx₂_e with rfl | rfl <;> simp
      have hy₂_tri : y₂ ∈ annTriSet t₂ :=
        (convex_convexHull ℝ _) hv_t₂ hx₂_t₂ (by linarith) (le_of_lt hlam₂_pos) (by ring)
      have hPy₁ : P y₁ = lam₁ • P x₁ := by
        rw [hEqA₁ hy₁_tri]
        have hcombo := hAff3 A₁ v x₁ 0 (1 - lam₁) lam₁ 0 (by ring)
        simp only [zero_smul, add_zero] at hcombo
        rw [hcombo, ← hEqA₁ hv_t₁, ← hEqA₁ hx₁_t₁, hPv0, smul_zero, zero_add]
      have hPy₂ : P y₂ = lam₁ • P x₁ := by
        rw [hEqA₂ hy₂_tri]
        have hcombo := hAff3 A₂ v x₂ 0 (1 - lam₂) lam₂ 0 (by ring)
        simp only [zero_smul, add_zero] at hcombo
        rw [hcombo, ← hEqA₂ hv_t₂, ← hEqA₂ hx₂_t₂, hPv0, smul_zero, zero_add, hPx₂, smul_smul,
          div_mul_cancel₀ _ (ne_of_gt hκ_pos)]
      have hq_sq0 : lam₁ • P x₁ ∈ csus_rvf_openSq2 δ₀ := by
        have hle : lam₁ ≤ (δ₀ / 2) / D₁ := by
          have h1 : lam₁ ≤ δ₀ / (2 * D₁) := le_trans (min_le_right _ _) (min_le_right _ _)
          have h2 : δ₀ / (2 * D₁) = (δ₀ / 2) / D₁ := by rw [div_div, mul_comm]
          linarith
        have hmul : lam₁ * D₁ ≤ δ₀ / 2 := by
          calc lam₁ * D₁ ≤ ((δ₀ / 2) / D₁) * D₁ := mul_le_mul_of_nonneg_right hle (le_of_lt hD₁_pos)
            _ = δ₀ / 2 := div_mul_cancel₀ _ (ne_of_gt hD₁_pos)
        refine ⟨?_, ?_⟩
        · change |lam₁ * (P x₁).1| < δ₀
          rw [abs_mul, abs_of_pos hlam₁_pos]
          have : |(P x₁).1| < D₁ := by dsimp [D₁]; linarith [abs_nonneg (P x₁).2]
          nlinarith
        · change |lam₁ * (P x₁).2| < δ₀
          rw [abs_mul, abs_of_pos hlam₁_pos]
          have : |(P x₁).2| < D₁ := by dsimp [D₁]; linarith [abs_nonneg (P x₁).1]
          nlinarith
      have hy₁_X : y₁ ∈ X_loc := hInX₁ y₁ hy₁_tri (hPy₁ ▸ hq_sq0)
      have hy₂_X : y₂ ∈ X_loc := hInX₂ y₂ hy₂_tri (hPy₂ ▸ hq_sq0)
      have hy_eq : y₁ = y₂ := hInjP hy₁_X hy₂_X (hPy₁.trans hPy₂.symm)
      have hy_inter : y₁ ∈ annTriSet t₁ ∩ annTriSet t₂ := ⟨hy₁_tri, hy_eq ▸ hy₂_tri⟩
      rw [hInter t₁ ((hMem_Kv t₁).mp ht₁).1 t₂ ((hMem_Kv t₂).mp ht₂).1, hset₁, hset₂] at hy_inter
      let z₁ : R3 := if x₁ = (arrOf t₁).1 then (arrOf t₁).2 else (arrOf t₁).1
      have hz₁_t₁ : z₁ ∈ annTriSet t₁ := by
        unfold annTriSet; rw [hset₁]; apply subset_convexHull ℝ _
        by_cases hx : x₁ = (arrOf t₁).1 <;> simp [z₁, hx]
      have hdet_xz₁ : det2D (P x₁) (P z₁) ≠ 0 := by
        rcases hx₁_e with rfl | rfl
        · simp only [z₁, ↓reduceIte]; exact ne_of_gt hdet₁
        · have hne : (arrOf t₁).2 ≠ (arrOf t₁).1 := (hArrProps t₁ ht₁).2.2.2.1.symm
          simp only [z₁, hne, ↓reduceIte]
          have hanti : det2D (P (arrOf t₁).2) (P (arrOf t₁).1) =
              -det2D (P (arrOf t₁).1) (P (arrOf t₁).2) := by dsimp [det2D]; ring
          linarith
      have hx₁_in_t₂ : x₁ ∈ ({v, (arrOf t₂).1, (arrOf t₂).2} : Set R3) := by
        by_contra hnot
        let I : Set R3 := ({v, (arrOf t₁).1, (arrOf t₁).2} : Set R3) ∩ {v, (arrOf t₂).1, (arrOf t₂).2}
        have hI_sub : I ⊆ ({v, z₁} : Set R3) := by
          intro w ⟨hw1, hw2⟩
          rcases hx₁_e with rfl | rfl
          · rcases hw1 with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact False.elim (hnot hw2)
            · simp [z₁]
          · have hne : (arrOf t₁).2 ≠ (arrOf t₁).1 := (hArrProps t₁ ht₁).2.2.2.1.symm
            rcases hw1 with rfl | rfl | rfl
            · exact Or.inl rfl
            · simp [z₁, hne]
            · exact False.elim (hnot hw2)
        have hAv : A₁ v = (0, 0) := (hEqA₁ hv_t₁).symm.trans hPv
        have hzero := hHullDetZeroRight A₁ z₁ (P z₁) I hAv
          (by rw [← hEqA₁ hz₁_t₁]; dsimp [det2D]; ring) hI_sub y₁ hy_inter
        have hAy₁ : A₁ y₁ = lam₁ • P x₁ := (hEqA₁ hy₁_tri).symm.trans hPy₁
        rw [hAy₁] at hzero
        have hlin : det2D (lam₁ • P x₁) (P z₁) = lam₁ * det2D (P x₁) (P z₁) := by
          dsimp [det2D]; ring
        rw [hlin] at hzero
        rcases mul_eq_zero.mp hzero with hl0 | hd0
        · linarith
        · exact hdet_xz₁ hd0
      have hx₁_ne_v : x₁ ≠ v := by
        rcases hx₁_e with rfl | rfl
        · exact ha₁_ne_v
        · exact hb₁_ne_v
      rcases hx₁_in_t₂ with hxv | hxa2 | hxb2
      · exact False.elim (hx₁_ne_v hxv)
      · rcases hx₂_e with rfl | rfl
        · exact hxa2
        · exfalso
          rw [← hxa2, hPx₂] at hdet₂
          have hzero : det2D (P x₁) (κ • P x₁) = 0 := by dsimp [det2D]; ring
          linarith
      · rcases hx₂_e with rfl | rfl
        · exfalso
          rw [← hxb2, hPx₂] at hdet₂
          have hzero : det2D (κ • P x₁) (P x₁) = 0 := by dsimp [det2D]; ring
          linarith
        · exact hxb2

    have hDegFromGerm : ∀ x ∈ V_arr,
        (∃ p₀ ∈ C_punc, csus_rvf_posRay (P x) p₀ ∧
          ∀ r : ℝ, 0 < r →
            (∃ q_p ∈ C_punc, q_p ∈ Metric.ball p₀ r ∧ 0 < det2D (P x) q_p) ∧
            (∃ q_m ∈ C_punc, q_m ∈ Metric.ball p₀ r ∧ 0 < det2D q_m (P x))) →
        (∃ e ∈ arrows, e.1 = x) ∧ (∃ e' ∈ arrows, e'.2 = x) := by
      rintro x hx ⟨p₀, hp₀_mem, ⟨t_p, htp_pos, hp₀_eq⟩, hPert⟩
      let S_miss : Finset (R3 × R3) :=
        arrows.toFinset.filter (fun e => p₀ ∉ csus_rvf_cone2D (P e.1) (P e.2))
      let U_miss : Set (ℝ × ℝ) := ⋃ e ∈ S_miss, csus_rvf_cone2D (P e.1) (P e.2)
      have hClosed_miss : IsClosed U_miss := by
        refine S_miss.finite_toSet.isClosed_biUnion (fun e he => ?_)
        have he_arr : e ∈ arrows := List.mem_toFinset.mp (Finset.mem_of_mem_filter e he)
        exact (hCone.1 (P e.1) (P e.2) (hEdgeProps e he_arr).2.2.2.1).1
      have hp₀_not_miss : p₀ ∉ U_miss := by
        simp only [U_miss, Set.mem_iUnion, exists_prop, not_exists, not_and]
        intro e he
        exact (Finset.mem_filter.mp he).2
      obtain ⟨r, hr_pos, hball_disj⟩ :=
        Metric.mem_nhds_iff.mp (hClosed_miss.compl_mem_nhds hp₀_not_miss)
      obtain ⟨⟨q_p, hqp_mem, hqp_ball, hqp_det⟩, ⟨q_m, hqm_mem, hqm_ball, hqm_det⟩⟩ := hPert r hr_pos
      rcases (hMem_Varr x).mp hx with ⟨e_x, hex_arr, hx_end⟩
      have hp₀_in_ex : p₀ ∈ csus_rvf_cone2D (P e_x.1) (P e_x.2) := by
        rw [hp₀_eq]
        rcases hx_end with rfl | rfl
        · refine ⟨by dsimp [det2D]; linarith, ?_⟩
          have heq : det2D (t_p • P e_x.1) (P e_x.2) = t_p * det2D (P e_x.1) (P e_x.2) := by
            dsimp [det2D]; ring
          rw [heq]; exact mul_nonneg (le_of_lt htp_pos) (le_of_lt (hEdgeProps e_x hex_arr).2.2.2.1)
        · refine ⟨?_, by dsimp [det2D]; linarith⟩
          have heq : det2D (P e_x.1) (t_p • P e_x.2) = t_p * det2D (P e_x.1) (P e_x.2) := by
            dsimp [det2D]; ring
          rw [heq]; exact mul_nonneg (le_of_lt htp_pos) (le_of_lt (hEdgeProps e_x hex_arr).2.2.2.1)
      have hNotOpen : ∀ e ∈ arrows, ¬ (0 < det2D (P e.1) p₀ ∧ 0 < det2D p₀ (P e.2)) := by
        intro e he ⟨hd1, hd2⟩
        have he_eq : e = e_x := hOpenConeUnique e he e_x hex_arr p₀ hp₀_mem.1.1 hd1 hd2 hp₀_in_ex
        rw [he_eq, hp₀_eq] at hd1 hd2
        rcases hx_end with rfl | rfl
        · have h0 : det2D (P e_x.1) (t_p • P e_x.1) = 0 := by dsimp [det2D]; ring
          linarith
        · have h0 : det2D (t_p • P e_x.2) (P e_x.2) = 0 := by dsimp [det2D]; ring
          linarith
      refine ⟨?_, ?_⟩
      · obtain ⟨e, he_arr, hqp_cone⟩ := hCover_Cpunc q_p hqp_mem
        have hp₀_cone : p₀ ∈ csus_rvf_cone2D (P e.1) (P e.2) := by
          by_contra hnot
          have he_S : e ∈ S_miss := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he_arr, hnot⟩
          have hqp_U : q_p ∈ U_miss := Set.mem_biUnion he_S hqp_cone
          exact hball_disj hqp_ball hqp_U
        have hdet_e := (hEdgeProps e he_arr).2.2.2.1
        obtain ⟨hq_cram, hq_iff⟩ := (hCone.1 (P e.1) (P e.2) hdet_e).2 p₀
        obtain ⟨hα, hβ⟩ := hq_iff.mp hp₀_cone
        rcases eq_or_lt_of_le hβ with hβ0 | hβ_pos
        · have hp₀_e1 : p₀ = (det2D p₀ (P e.2) / det2D (P e.1) (P e.2)) • P e.1 := by
            rw [← hβ0, zero_smul, add_zero] at hq_cram; exact hq_cram
          let α := det2D p₀ (P e.2) / det2D (P e.1) (P e.2)
          change p₀ = α • P e.1 at hp₀_e1
          have hα_pos : 0 < α := by
            change 0 ≤ α at hα
            rcases eq_or_lt_of_le hα with h0 | hp
            · exfalso; rw [← h0, zero_smul] at hp₀_e1; exact hp₀_mem.2 hp₀_e1
            · exact hp
          have hray : csus_rvf_posRay (P e.1) (P x) := by
            refine ⟨α / t_p, div_pos hα_pos htp_pos, ?_⟩
            calc P x = t_p⁻¹ • (t_p • P x) := by rw [inv_smul_smul₀ (ne_of_gt htp_pos)]
              _ = t_p⁻¹ • (α • P e.1) := by rw [← hp₀_eq, hp₀_e1]
              _ = (α / t_p) • P e.1 := by rw [smul_smul, ← div_eq_inv_mul]
          have he1_V : e.1 ∈ V_arr := (hMem_Varr e.1).mpr ⟨e, he_arr, Or.inl rfl⟩
          exact ⟨e, he_arr, hRayInj e.1 he1_V x hx hray⟩
        · rcases eq_or_lt_of_le hα with hα0 | hα_pos
          · exfalso
            have hp₀_e2 : p₀ = (det2D (P e.1) p₀ / det2D (P e.1) (P e.2)) • P e.2 := by
              rw [← hα0, zero_smul, zero_add] at hq_cram; exact hq_cram
            let β := det2D (P e.1) p₀ / det2D (P e.1) (P e.2)
            change p₀ = β • P e.2 at hp₀_e2
            have hpx_e2 : P x = (β / t_p) • P e.2 := by
              calc P x = t_p⁻¹ • p₀ := by rw [hp₀_eq, inv_smul_smul₀ (ne_of_gt htp_pos)]
                _ = (β / t_p) • P e.2 := by rw [hp₀_e2, smul_smul, ← div_eq_inv_mul]
            rw [hpx_e2] at hqp_det
            have hlin : det2D ((β / t_p) • P e.2) q_p = -(β / t_p) * det2D q_p (P e.2) := by
              dsimp [det2D]; ring
            rw [hlin] at hqp_det
            have hbt_pos : 0 < β / t_p := div_pos hβ_pos htp_pos
            nlinarith [hqp_cone.2]
          · exfalso
            have hd1 : 0 < det2D (P e.1) p₀ := by
              have hm := mul_pos hβ_pos hdet_e
              rwa [div_mul_cancel₀ _ (ne_of_gt hdet_e)] at hm
            have hd2 : 0 < det2D p₀ (P e.2) := by
              have hm := mul_pos hα_pos hdet_e
              rwa [div_mul_cancel₀ _ (ne_of_gt hdet_e)] at hm
            exact hNotOpen e he_arr ⟨hd1, hd2⟩
      · obtain ⟨e, he_arr, hqm_cone⟩ := hCover_Cpunc q_m hqm_mem
        have hp₀_cone : p₀ ∈ csus_rvf_cone2D (P e.1) (P e.2) := by
          by_contra hnot
          have he_S : e ∈ S_miss := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he_arr, hnot⟩
          have hqm_U : q_m ∈ U_miss := Set.mem_biUnion he_S hqm_cone
          exact hball_disj hqm_ball hqm_U
        have hdet_e := (hEdgeProps e he_arr).2.2.2.1
        obtain ⟨hq_cram, hq_iff⟩ := (hCone.1 (P e.1) (P e.2) hdet_e).2 p₀
        obtain ⟨hα, hβ⟩ := hq_iff.mp hp₀_cone
        rcases eq_or_lt_of_le hα with hα0 | hα_pos
        · have hp₀_e2 : p₀ = (det2D (P e.1) p₀ / det2D (P e.1) (P e.2)) • P e.2 := by
            rw [← hα0, zero_smul, zero_add] at hq_cram; exact hq_cram
          let β := det2D (P e.1) p₀ / det2D (P e.1) (P e.2)
          change p₀ = β • P e.2 at hp₀_e2
          have hβ_pos : 0 < β := by
            change 0 ≤ β at hβ
            rcases eq_or_lt_of_le hβ with h0 | hp
            · exfalso; rw [← h0, zero_smul] at hp₀_e2; exact hp₀_mem.2 hp₀_e2
            · exact hp
          have hray : csus_rvf_posRay (P e.2) (P x) := by
            refine ⟨β / t_p, div_pos hβ_pos htp_pos, ?_⟩
            calc P x = t_p⁻¹ • (t_p • P x) := by rw [inv_smul_smul₀ (ne_of_gt htp_pos)]
              _ = t_p⁻¹ • (β • P e.2) := by rw [← hp₀_eq, hp₀_e2]
              _ = (β / t_p) • P e.2 := by rw [smul_smul, ← div_eq_inv_mul]
          have he2_V : e.2 ∈ V_arr := (hMem_Varr e.2).mpr ⟨e, he_arr, Or.inr rfl⟩
          exact ⟨e, he_arr, hRayInj e.2 he2_V x hx hray⟩
        · rcases eq_or_lt_of_le hβ with hβ0 | hβ_pos
          · exfalso
            have hp₀_e1 : p₀ = (det2D p₀ (P e.2) / det2D (P e.1) (P e.2)) • P e.1 := by
              rw [← hβ0, zero_smul, add_zero] at hq_cram; exact hq_cram
            let α := det2D p₀ (P e.2) / det2D (P e.1) (P e.2)
            change p₀ = α • P e.1 at hp₀_e1
            have hpx_e1 : P x = (α / t_p) • P e.1 := by
              calc P x = t_p⁻¹ • p₀ := by rw [hp₀_eq, inv_smul_smul₀ (ne_of_gt htp_pos)]
                _ = (α / t_p) • P e.1 := by rw [hp₀_e1, smul_smul, ← div_eq_inv_mul]
            rw [hpx_e1] at hqm_det
            have hlin : det2D q_m ((α / t_p) • P e.1) = -(α / t_p) * det2D (P e.1) q_m := by
              dsimp [det2D]; ring
            rw [hlin] at hqm_det
            have hat_pos : 0 < α / t_p := div_pos hα_pos htp_pos
            nlinarith [hqm_cone.1]
          · exfalso
            have hd1 : 0 < det2D (P e.1) p₀ := by
              have hm := mul_pos hβ_pos hdet_e
              rwa [div_mul_cancel₀ _ (ne_of_gt hdet_e)] at hm
            have hd2 : 0 < det2D p₀ (P e.2) := by
              have hm := mul_pos hα_pos hdet_e
              rwa [div_mul_cancel₀ _ (ne_of_gt hdet_e)] at hm
            exact hNotOpen e he_arr ⟨hd1, hd2⟩

    have hSingleComp : ∀ A : Finset (R3 × R3),
        A.Nonempty → A ⊆ arrows.toFinset →
        (∀ e₁ ∈ A, ∀ e₂ ∈ arrows,
          (e₁.1 = e₂.1 ∨ e₁.1 = e₂.2 ∨ e₁.2 = e₂.1 ∨ e₁.2 = e₂.2) → e₂ ∈ A) →
        A = arrows.toFinset := by
      intro A hA_ne hA_sub hA_closed
      by_contra hne_all
      let B : Finset (R3 × R3) := arrows.toFinset \ A
      have hB_ne : B.Nonempty := by
        by_contra hB_emp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hB_emp
        exact hne_all (Finset.Subset.antisymm hA_sub hB_emp)
      let F₁ : Set (ℝ × ℝ) := ⋃ e ∈ A, csus_rvf_cone2D (P e.1) (P e.2)
      let F₂ : Set (ℝ × ℝ) := ⋃ e ∈ B, csus_rvf_cone2D (P e.1) (P e.2)
      have hF₁_closed : IsClosed F₁ :=
        A.finite_toSet.isClosed_biUnion (fun e he =>
          (hCone.1 (P e.1) (P e.2) (hEdgeProps e (List.mem_toFinset.mp (hA_sub he))).2.2.2.1).1)
      have hF₂_closed : IsClosed F₂ :=
        B.finite_toSet.isClosed_biUnion (fun e he =>
          (hCone.1 (P e.1) (P e.2) (hEdgeProps e (List.mem_toFinset.mp (Finset.sdiff_subset he))).2.2.2.1).1)
      have hMidInCpunc : ∀ e ∈ arrows, ∃ q ∈ C_punc, q ∈ csus_rvf_cone2D (P e.1) (P e.2) := by
        intro e he
        have hdet_e := (hEdgeProps e he).2.2.2.1
        let m : ℝ × ℝ := P e.1 + P e.2
        let cm : ℝ := (δ / 2) / (|m.1| + |m.2| + 1)
        have hcm_pos : 0 < cm := div_pos (by linarith) (by linarith [abs_nonneg m.1, abs_nonneg m.2])
        let q : ℝ × ℝ := cm • m
        have hq_sq : q ∈ csus_rvf_openSq2 δ := by
          have hne : |m.1| + |m.2| + 1 ≠ 0 := by linarith [abs_nonneg m.1, abs_nonneg m.2]
          refine ⟨?_, ?_⟩
          · change |cm * m.1| < δ
            rw [abs_mul, abs_of_pos hcm_pos]
            have hlt : |m.1| < |m.1| + |m.2| + 1 := by linarith [abs_nonneg m.2]
            calc cm * |m.1| < cm * (|m.1| + |m.2| + 1) := mul_lt_mul_of_pos_left hlt hcm_pos
              _ = δ / 2 := div_mul_cancel₀ _ hne
              _ < δ := by linarith
          · change |cm * m.2| < δ
            rw [abs_mul, abs_of_pos hcm_pos]
            have hlt : |m.2| < |m.1| + |m.2| + 1 := by linarith [abs_nonneg m.1]
            calc cm * |m.2| < cm * (|m.1| + |m.2| + 1) := mul_lt_mul_of_pos_left hlt hcm_pos
              _ = δ / 2 := div_mul_cancel₀ _ hne
              _ < δ := by linarith
        have hd1 : 0 < det2D (P e.1) q := by
          have heq : det2D (P e.1) q = cm * det2D (P e.1) (P e.2) := by dsimp [det2D, q, m]; ring
          rw [heq]; exact mul_pos hcm_pos hdet_e
        have hd2 : 0 < det2D q (P e.2) := by
          have heq : det2D q (P e.2) = cm * det2D (P e.1) (P e.2) := by dsimp [det2D, q, m]; ring
          rw [heq]; exact mul_pos hcm_pos hdet_e
        have hq_cone : q ∈ csus_rvf_cone2D (P e.1) (P e.2) := ⟨le_of_lt hd1, le_of_lt hd2⟩
        have hq_std : q ∈ csus_rvf_stdConeSet c_kind := hConeSubStd e he ⟨hq_sq, hq_cone⟩
        have hq_ne : q ≠ (0, 0) := by
          intro hz; rw [hz] at hd1; dsimp [det2D] at hd1; linarith
        exact ⟨q, ⟨⟨hq_sq, hq_std⟩, hq_ne⟩, hq_cone⟩
      have hDisj : ∀ q ∈ C_punc, ¬ (q ∈ F₁ ∧ q ∈ F₂) := by
        rintro q hq_mem ⟨hq1, hq2⟩
        simp only [F₁, F₂, Set.mem_iUnion, exists_prop] at hq1 hq2
        rcases hq1 with ⟨e₁, he₁_A, hqc₁⟩
        rcases hq2 with ⟨e₂, he₂_B, hqc₂⟩
        have he₁_arr : e₁ ∈ arrows := List.mem_toFinset.mp (hA_sub he₁_A)
        have he₂_arr : e₂ ∈ arrows := List.mem_toFinset.mp (Finset.sdiff_subset he₂_B)
        have he₂_notA : e₂ ∉ A := (Finset.mem_sdiff.mp he₂_B).2
        have hne12 : e₁ ≠ e₂ := fun h => he₂_notA (h ▸ he₁_A)
        have hOnRay : ∀ e ∈ arrows, q ∈ csus_rvf_cone2D (P e.1) (P e.2) →
            ¬ (0 < det2D (P e.1) q ∧ 0 < det2D q (P e.2)) →
            ∃ x : R3, (x = e.1 ∨ x = e.2) ∧ csus_rvf_posRay (P x) q := by
          intro e he hqc hno_open
          have hdet_e := (hEdgeProps e he).2.2.2.1
          obtain ⟨hq_cram, hq_iff⟩ := (hCone.1 (P e.1) (P e.2) hdet_e).2 q
          obtain ⟨hα, hβ⟩ := hq_iff.mp hqc
          rcases eq_or_lt_of_le hβ with hβ0 | hβ_pos
          · rw [← hβ0, zero_smul, add_zero] at hq_cram
            let α := det2D q (P e.2) / det2D (P e.1) (P e.2)
            change q = α • P e.1 at hq_cram
            have hα_pos : 0 < α := by
              change 0 ≤ α at hα
              rcases eq_or_lt_of_le hα with h0 | hp
              · exfalso; rw [← h0, zero_smul] at hq_cram; exact hq_mem.2 hq_cram
              · exact hp
            exact ⟨e.1, Or.inl rfl, α, hα_pos, hq_cram⟩
          · rcases eq_or_lt_of_le hα with hα0 | hα_pos
            · rw [← hα0, zero_smul, zero_add] at hq_cram
              let β := det2D (P e.1) q / det2D (P e.1) (P e.2)
              change q = β • P e.2 at hq_cram
              exact ⟨e.2, Or.inr rfl, β, hβ_pos, hq_cram⟩
            · exfalso
              have hd1 : 0 < det2D (P e.1) q := by
                have hm := mul_pos hβ_pos hdet_e; rwa [div_mul_cancel₀ _ (ne_of_gt hdet_e)] at hm
              have hd2 : 0 < det2D q (P e.2) := by
                have hm := mul_pos hα_pos hdet_e; rwa [div_mul_cancel₀ _ (ne_of_gt hdet_e)] at hm
              exact hno_open ⟨hd1, hd2⟩
        obtain ⟨x₁, hx₁_e, ⟨s₁, hs₁_pos, hq_x₁⟩⟩ := hOnRay e₁ he₁_arr hqc₁
          (fun ⟨hd1, hd2⟩ => hne12 (hOpenConeUnique e₁ he₁_arr e₂ he₂_arr q hq_mem.1.1 hd1 hd2 hqc₂))
        obtain ⟨x₂, hx₂_e, ⟨s₂, hs₂_pos, hq_x₂⟩⟩ := hOnRay e₂ he₂_arr hqc₂
          (fun ⟨hd1, hd2⟩ => hne12 (hOpenConeUnique e₂ he₂_arr e₁ he₁_arr q hq_mem.1.1 hd1 hd2 hqc₁).symm)
        have hx₁_V : x₁ ∈ V_arr := (hMem_Varr x₁).mpr ⟨e₁, he₁_arr, hx₁_e⟩
        have hx₂_V : x₂ ∈ V_arr := (hMem_Varr x₂).mpr ⟨e₂, he₂_arr, hx₂_e⟩
        have hray12 : csus_rvf_posRay (P x₁) (P x₂) := by
          refine ⟨s₁ / s₂, div_pos hs₁_pos hs₂_pos, ?_⟩
          calc P x₂ = s₂⁻¹ • (s₂ • P x₂) := by rw [inv_smul_smul₀ (ne_of_gt hs₂_pos)]
            _ = s₂⁻¹ • (s₁ • P x₁) := by rw [← hq_x₂, hq_x₁]
            _ = (s₁ / s₂) • P x₁ := by rw [smul_smul, ← div_eq_inv_mul]
        have hx_eq : x₁ = x₂ := hRayInj x₁ hx₁_V x₂ hx₂_V hray12
        have hshare : e₁.1 = e₂.1 ∨ e₁.1 = e₂.2 ∨ e₁.2 = e₂.1 ∨ e₁.2 = e₂.2 := by
          rcases hx₁_e with rfl | rfl <;> rcases hx₂_e with rfl | rfl
          · exact Or.inl hx_eq
          · exact Or.inr (Or.inl hx_eq)
          · exact Or.inr (Or.inr (Or.inl hx_eq))
          · exact Or.inr (Or.inr (Or.inr hx_eq))
        exact he₂_notA (hA_closed e₁ he₁_A e₂ he₂_arr hshare)
      have hSub_union : C_punc ⊆ F₁ ∪ F₂ := by
        intro q hq
        obtain ⟨e, he_arr, hqc⟩ := hCover_Cpunc q hq
        by_cases heA : e ∈ A
        · exact Or.inl (Set.mem_biUnion heA hqc)
        · have heB : e ∈ B := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr he_arr, heA⟩
          exact Or.inr (Set.mem_biUnion heB hqc)
      rcases hA_ne with ⟨eA, heA⟩
      rcases hMidInCpunc eA (List.mem_toFinset.mp (hA_sub heA)) with ⟨qA, hqA_C, hqA_c⟩
      have hqA_F1 : qA ∈ F₁ := Set.mem_biUnion heA hqA_c
      have hqA_notF2 : qA ∈ F₂ᶜ := fun h2 => hDisj qA hqA_C ⟨hqA_F1, h2⟩
      rcases hB_ne with ⟨eB, heB⟩
      rcases hMidInCpunc eB (List.mem_toFinset.mp (Finset.sdiff_subset heB)) with ⟨qB, hqB_C, hqB_c⟩
      have hqB_F2 : qB ∈ F₂ := Set.mem_biUnion heB hqB_c
      have hqB_notF1 : qB ∈ F₁ᶜ := fun h1 => hDisj qB hqB_C ⟨h1, hqB_F2⟩
      have hPre_C : IsPreconnected C_punc := (hCone.2 δ c_kind hδ_pos).1
      have hSub_open : C_punc ⊆ F₂ᶜ ∪ F₁ᶜ := by
        intro q hq
        by_cases h1 : q ∈ F₁
        · exact Or.inl (fun h2 => hDisj q hq ⟨h1, h2⟩)
        · exact Or.inr h1
      obtain ⟨q_bad, hq_bad_C, hnot2, hnot1⟩ :=
        hPre_C F₂ᶜ F₁ᶜ hF₂_closed.isOpen_compl hF₁_closed.isOpen_compl hSub_open
          ⟨qA, hqA_C, hqA_notF2⟩ ⟨qB, hqB_C, hqB_notF1⟩
      rcases hSub_union hq_bad_C with h1 | h2
      · exact hnot1 h1
      · exact hnot2 h2

    let step : R3 → R3 := fun x =>
      if h : ∃ e ∈ arrows, e.1 = x then (Classical.choose h).2 else x

    have hStep_mem : ∀ {x : R3}, (∃ e ∈ arrows, e.1 = x) → (x, step x) ∈ arrows := by
      intro x hx
      simp only [step, hx, ↓reduceDIte]
      rcases Classical.choose_spec hx with ⟨hmem, heq⟩
      have hpair : (x, (Classical.choose hx).2) = Classical.choose hx := Prod.ext heq.symm rfl
      rwa [hpair]

    have hUniqueOut : ∀ {e : R3 × R3}, e ∈ arrows → step e.1 = e.2 := by
      intro e he
      have hex : ∃ e' ∈ arrows, e'.1 = e.1 := ⟨e, he, rfl⟩
      have hmem : (e.1, step e.1) ∈ arrows := hStep_mem hex
      have hInjOnFst : ∀ a ∈ arrows, ∀ b ∈ arrows, a.1 = b.1 → a = b := by
        intro a ha b hb hab
        rw [List.nodup_map_iff_inj_on hArrows_nodup] at hFst_nodup
        exact hFst_nodup a ha b hb hab
      have heq := hInjOnFst (e.1, step e.1) hmem e he rfl
      exact congrArg Prod.snd heq

    have hUniqueIn : ∀ {a b : R3 × R3}, a ∈ arrows → b ∈ arrows → a.2 = b.2 → a = b := by
      intro a b ha hb hab
      rw [List.nodup_map_iff_inj_on hArrows_nodup] at hSnd_nodup
      exact hSnd_nodup a ha b hb hab

    have hStepInj : ∀ {x₁ x₂ : R3},
        (∃ e ∈ arrows, e.1 = x₁) → (∃ e ∈ arrows, e.1 = x₂) → step x₁ = step x₂ → x₁ = x₂ := by
      intro x₁ x₂ hx₁ hx₂ heq
      have hm1 : (x₁, step x₁) ∈ arrows := hStep_mem hx₁
      have hm2 : (x₂, step x₁) ∈ arrows := heq ▸ hStep_mem hx₂
      exact congrArg Prod.fst (hUniqueIn hm1 hm2 rfl)

    have hv_not_Varr : v ∉ V_arr := by
      intro hvV
      rcases (hMem_Varr v).mp hvV with ⟨e, he, hve | hve⟩
      · exact (hEdgeProps e he).1 hve.symm
      · exact (hEdgeProps e he).2.1 hve.symm

    by_cases hc_full : c_kind = .full
    · have hAllOut : ∀ x ∈ V_arr, ∃ e ∈ arrows, e.1 = x := by
        intro x hx
        have hPx_ne : P x ≠ (0, 0) := by
          rcases (hMem_Varr x).mp hx with ⟨e, he, rfl | rfl⟩
          · exact (hEdgeProps e he).2.2.2.2.1
          · exact (hEdgeProps e he).2.2.2.2.2
        exact (hDegFromGerm x hx ((hCone.2 δ c_kind hδ_pos).2.1 hc_full (P x) hPx_ne)).1
      have hStepVarr : ∀ x ∈ V_arr, step x ∈ V_arr := by
        intro x hx
        exact (hMem_Varr (step x)).mpr ⟨(x, step x), hStep_mem (hAllOut x hx), Or.inr rfl⟩
      have hIterVarr : ∀ (k : ℕ) {x : R3}, x ∈ V_arr → (step^[k]) x ∈ V_arr := by
        intro k
        induction k with
        | zero => intro x hx; exact hx
        | succ k ih =>
          intro x hx
          rw [Function.iterate_succ_apply']
          exact hStepVarr _ (ih hx)
      have hIterCancel : ∀ (k : ℕ) {x₁ x₂ : R3}, x₁ ∈ V_arr → x₂ ∈ V_arr →
          (step^[k]) x₁ = (step^[k]) x₂ → x₁ = x₂ := by
        intro k
        induction k with
        | zero => intro x₁ x₂ _ _ h; exact h
        | succ k ih =>
          intro x₁ x₂ hx₁ hx₂ h
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
          have heq := hStepInj (hAllOut _ (hIterVarr k hx₁)) (hAllOut _ (hIterVarr k hx₂)) h
          exact ih hx₁ hx₂ heq
      rcases List.exists_mem_of_ne_nil arrows hArrows_ne with ⟨e₀, he₀_arr⟩
      let u₀ : R3 := e₀.1
      have hu₀_V : u₀ ∈ V_arr := (hMem_Varr u₀).mpr ⟨e₀, he₀_arr, Or.inl rfl⟩
      have hExistsPeriod : ∃ m : ℕ, 1 ≤ m ∧ (step^[m]) u₀ = u₀ := by
        let f_orb : Fin (V_arr.card + 1) → ↥V_arr :=
          fun i => ⟨(step^[i.val]) u₀, hIterVarr i.val hu₀_V⟩
        have hcard_lt : Fintype.card ↥V_arr < Fintype.card (Fin (V_arr.card + 1)) := by
          simp
        obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f_orb hcard_lt
        have hij_val : (step^[i.val]) u₀ = (step^[j.val]) u₀ := Subtype.ext_iff.mp hij_eq
        rcases lt_trichotomy i.val j.val with hlt | heq_v | hgt
        · refine ⟨j.val - i.val, by omega, ?_⟩
          have hsplit : j.val = i.val + (j.val - i.val) := by omega
          rw [hsplit, Function.iterate_add_apply] at hij_val
          exact (hIterCancel i.val hu₀_V (hIterVarr (j.val - i.val) hu₀_V) hij_val).symm
        · exact False.elim (hij_ne (Fin.ext heq_v))
        · refine ⟨i.val - j.val, by omega, ?_⟩
          have hsplit : i.val = j.val + (i.val - j.val) := by omega
          rw [hsplit, Function.iterate_add_apply] at hij_val
          exact hIterCancel j.val (hIterVarr (i.val - j.val) hu₀_V) hu₀_V hij_val
      let L : ℕ := Nat.find hExistsPeriod
      obtain ⟨hL_ge1, hL_eq⟩ := Nat.find_spec hExistsPeriod
      change 1 ≤ L at hL_ge1
      change (step^[L]) u₀ = u₀ at hL_eq
      have hL_min : ∀ m : ℕ, 1 ≤ m → m < L → (step^[m]) u₀ ≠ u₀ := by
        intro m hm1 hlt hEq
        exact Nat.find_min hExistsPeriod hlt ⟨hm1, hEq⟩
      have hL_ne1 : L ≠ 1 := by
        intro h1
        rw [h1, Function.iterate_one] at hL_eq
        have hm : (u₀, step u₀) ∈ arrows := hStep_mem (hAllOut u₀ hu₀_V)
        rw [hL_eq] at hm
        exact (hEdgeProps (u₀, u₀) hm).2.2.1 rfl
      have hL_ne2 : L ≠ 2 := by
        intro h2
        rw [h2] at hL_eq
        change step (step u₀) = u₀ at hL_eq
        have hm1 : (u₀, step u₀) ∈ arrows := hStep_mem (hAllOut u₀ hu₀_V)
        have hm2 : (step u₀, step (step u₀)) ∈ arrows :=
          hStep_mem (hAllOut (step u₀) (hStepVarr u₀ hu₀_V))
        rw [hL_eq] at hm2
        have hd1 := (hEdgeProps _ hm1).2.2.2.1
        have hd2 := (hEdgeProps _ hm2).2.2.2.1
        have hanti : det2D (P (step u₀)) (P u₀) = -det2D (P u₀) (P (step u₀)) := by
          dsimp [det2D]; ring
        linarith
      have hL_ge3 : 3 ≤ L := by omega
      let us : List R3 := (List.range L).map (fun k => (step^[k]) u₀)
      have hus_len : us.length = L := by simp [us]
      have hus_get : ∀ (k : ℕ) (hk : k < us.length), us[k]'hk = (step^[k]) u₀ := by
        intro k hk
        rw [List.getElem_map, List.getElem_range]
      have hus_nodup : us.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
        simp only [hus_get] at hij
        rw [hus_len] at hi hj
        rcases lt_trichotomy i j with hlt | heq | hgt
        · exfalso
          have hsplit : j = i + (j - i) := by omega
          rw [hsplit, Function.iterate_add_apply] at hij
          have hper := (hIterCancel i hu₀_V (hIterVarr (j - i) hu₀_V) hij).symm
          exact hL_min (j - i) (by omega) (by omega) hper
        · exact Fin.ext heq
        · exfalso
          have hsplit : i = j + (i - j) := by omega
          rw [hsplit, Function.iterate_add_apply] at hij
          have hper := hIterCancel j (hIterVarr (i - j) hu₀_V) hu₀_V hij
          exact hL_min (i - j) (by omega) (by omega) hper
      have hv_not_us : v ∉ us := by
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨k, _, hk_eq⟩
        exact hv_not_Varr (hk_eq ▸ hIterVarr k hu₀_V)
      let C_list : List (R3 × R3) :=
        (List.finRange us.length).map fun i =>
          (us[i.val]'i.isLt, us[(i.val + 1) % us.length]'(Nat.mod_lt _ (by omega)))
      have hC_elem : ∀ i : Fin us.length,
          (us[i.val]'i.isLt, us[(i.val + 1) % us.length]'(Nat.mod_lt _ (by omega))) =
            ((step^[i.val]) u₀, step ((step^[i.val]) u₀)) := by
        intro i
        let k : ℕ := i.val
        have hkL : k < L := hus_len ▸ i.isLt
        ext1
        · exact hus_get i.val i.isLt
        · rw [hus_get ((i.val + 1) % us.length) (Nat.mod_lt _ (by omega))]
          change (step^[(k + 1) % us.length]) u₀ = step ((step^[k]) u₀)
          by_cases hlast : k + 1 < L
          · have hmod : (k + 1) % us.length = k + 1 := by
              rw [hus_len]; exact Nat.mod_eq_of_lt hlast
            rw [hmod, Function.iterate_succ_apply']
          · have heqL : k + 1 = L := by omega
            have hmod : (k + 1) % us.length = 0 := by
              rw [hus_len, heqL, Nat.mod_self]
            rw [hmod]
            change u₀ = step ((step^[k]) u₀)
            rw [← Function.iterate_succ_apply' step, show k.succ = L by omega, hL_eq]
      have hC_sub : ∀ e ∈ C_list, e ∈ arrows := by
        intro e he
        rw [List.mem_map] at he
        rcases he with ⟨i, _, rfl⟩
        rw [hC_elem i]
        exact hStep_mem (hAllOut _ (hIterVarr i.val hu₀_V))
      have hC_nodup : C_list.Nodup := by
        have hmap_fst : C_list.map Prod.fst = us := by
          apply List.ext_getElem
          · simp [C_list]
          · intro k hk1 hk2
            simp [C_list]
        exact List.Nodup.of_map Prod.fst (hmap_fst ▸ hus_nodup)
      have hC_ne : C_list.toFinset.Nonempty := by
        have h0 : 0 < us.length := by omega
        refine ⟨C_list[0]'(by simp [C_list]; omega), List.mem_toFinset.mpr (List.getElem_mem _)⟩
      have hC_closed : ∀ e₁ ∈ C_list.toFinset, ∀ e₂ ∈ arrows,
          (e₁.1 = e₂.1 ∨ e₁.1 = e₂.2 ∨ e₁.2 = e₂.1 ∨ e₁.2 = e₂.2) → e₂ ∈ C_list.toFinset := by
        intro e₁ he₁ e₂ he₂ hshare
        rw [List.mem_toFinset] at he₁ ⊢
        have hVertInUs : ∀ x : R3, (x = e₁.1 ∨ x = e₁.2) → ∃ k < L, x = (step^[k]) u₀ := by
          rw [List.mem_map] at he₁
          rcases he₁ with ⟨i, _, rfl⟩
          have hiL : i.val < L := hus_len ▸ i.isLt
          rintro x (rfl | rfl)
          · exact ⟨i.val, hiL, hus_get i.val i.isLt⟩
          · exact ⟨(i.val + 1) % us.length, hus_len ▸ Nat.mod_lt _ (by omega), hus_get _ _⟩
        have hOutInC : ∀ k < L, ((step^[k]) u₀, step ((step^[k]) u₀)) ∈ C_list := by
          intro k hk
          let idx : Fin us.length := ⟨k, hus_len.symm ▸ hk⟩
          rw [← hC_elem idx]
          exact List.mem_map.mpr ⟨idx, List.mem_finRange idx, rfl⟩
        have hInInC : ∀ k < L, ∃ kp < L, step ((step^[kp]) u₀) = (step^[k]) u₀ := by
          intro k hk
          by_cases hk0 : k = 0
          · refine ⟨L - 1, by omega, ?_⟩
            rw [hk0, ← Function.iterate_succ_apply' step, show (L - 1).succ = L by omega, hL_eq]; rfl
          · refine ⟨k - 1, by omega, ?_⟩
            rw [← Function.iterate_succ_apply' step, show (k - 1).succ = k by omega]
        rcases hshare with h11 | h12 | h21 | h22
        · obtain ⟨k, hk, hxk⟩ := hVertInUs e₁.1 (Or.inl rfl)
          have he₂_eq : e₂ = ((step^[k]) u₀, step ((step^[k]) u₀)) := by
            ext1
            · exact h11.symm.trans hxk
            · rw [← hUniqueOut he₂, ← h11, hxk]
          rw [he₂_eq]; exact hOutInC k hk
        · obtain ⟨k, hk, hxk⟩ := hVertInUs e₁.1 (Or.inl rfl)
          obtain ⟨kp, hkp, hkp_eq⟩ := hInInC k hk
          have hc_mem := hOutInC kp hkp
          have he₂_eq : e₂ = ((step^[kp]) u₀, step ((step^[kp]) u₀)) :=
            hUniqueIn he₂ (hC_sub _ hc_mem) (h12.symm.trans (hxk.trans hkp_eq.symm))
          rw [he₂_eq]; exact hc_mem
        · obtain ⟨k, hk, hxk⟩ := hVertInUs e₁.2 (Or.inr rfl)
          have he₂_eq : e₂ = ((step^[k]) u₀, step ((step^[k]) u₀)) := by
            ext1
            · exact h21.symm.trans hxk
            · rw [← hUniqueOut he₂, ← h21, hxk]
          rw [he₂_eq]; exact hOutInC k hk
        · obtain ⟨k, hk, hxk⟩ := hVertInUs e₁.2 (Or.inr rfl)
          obtain ⟨kp, hkp, hkp_eq⟩ := hInInC k hk
          have hc_mem := hOutInC kp hkp
          have he₂_eq : e₂ = ((step^[kp]) u₀, step ((step^[kp]) u₀)) :=
            hUniqueIn he₂ (hC_sub _ hc_mem) (h22.symm.trans (hxk.trans hkp_eq.symm))
          rw [he₂_eq]; exact hc_mem
      have hFinEq : C_list.toFinset = arrows.toFinset :=
        hSingleComp C_list.toFinset hC_ne
          (fun e he => List.mem_toFinset.mpr (hC_sub e (List.mem_toFinset.mp he))) hC_closed
      have hPerm : arrows.Perm C_list := by
        rw [List.perm_ext_iff_of_nodup hArrows_nodup hC_nodup]
        intro e
        simpa only [List.mem_toFinset] using Finset.ext_iff.mp hFinEq.symm e
      exact ⟨us, hus_nodup, hv_not_us, Or.inl ⟨hus_len ▸ hL_ge3, hPerm⟩⟩
    · obtain ⟨hds_C, hde_C, hnot_se, hBdryExcl, hIntGerm⟩ :=
        (hCone.2 δ c_kind hδ_pos).2.2 hc_full
      let d_s := csus_rvf_startDir c_kind
      let d_e := csus_rvf_endDir c_kind
      obtain ⟨e_s, hes_arr, hds_cone⟩ := hCover_Cpunc ((δ / 2) • d_s) hds_C
      obtain ⟨e_e, hee_arr, hde_cone⟩ := hCover_Cpunc ((δ / 2) • d_e) hde_C
      have hEx_s := hBdryExcl (P e_s.1) (P e_s.2) (hEdgeProps e_s hes_arr).2.2.2.1
        (hConeSubStd e_s hes_arr)
      have hEx_e := hBdryExcl (P e_e.1) (P e_e.2) (hEdgeProps e_e hee_arr).2.2.2.1
        (hConeSubStd e_e hee_arr)
      have hRay_s : csus_rvf_posRay d_s (P e_s.1) := hEx_s.1 hds_cone
      have hRay_e : csus_rvf_posRay d_e (P e_e.2) := hEx_e.2.2.1 hde_cone
      let u_start : R3 := e_s.1
      let u_end : R3 := e_e.2
      have hustart_V : u_start ∈ V_arr := (hMem_Varr u_start).mpr ⟨e_s, hes_arr, Or.inl rfl⟩
      have huend_V : u_end ∈ V_arr := (hMem_Varr u_end).mpr ⟨e_e, hee_arr, Or.inr rfl⟩
      have hStart_ne_End : u_start ≠ u_end := by
        intro heq
        rcases hRay_s with ⟨ts, hts, hPs⟩
        rcases hRay_e with ⟨te, hte, hPe⟩
        change P u_start = ts • d_s at hPs
        change P u_end = te • d_e at hPe
        have hds_de : csus_rvf_posRay d_s d_e := by
          refine ⟨ts / te, div_pos hts hte, ?_⟩
          calc d_e = te⁻¹ • (te • d_e) := by rw [inv_smul_smul₀ (ne_of_gt hte)]
            _ = te⁻¹ • (ts • d_s) := by rw [← hPe, ← heq, hPs]
            _ = (ts / te) • d_s := by rw [smul_smul, ← div_eq_inv_mul]
        exact hnot_se hds_de
      have hNoIn_start : ∀ e ∈ arrows, e.2 ≠ u_start := by
        intro e he heq
        have hEx := hBdryExcl (P e.1) (P e.2) (hEdgeProps e he).2.2.2.1 (hConeSubStd e he)
        exact hEx.2.1 (heq.symm ▸ hRay_s)
      have hNoOut_end : ∀ e ∈ arrows, e.1 ≠ u_end := by
        intro e he heq
        have hEx := hBdryExcl (P e.1) (P e.2) (hEdgeProps e he).2.2.2.1 (hConeSubStd e he)
        exact hEx.2.2.2 (heq.symm ▸ hRay_e)
      have hPx_in_std : ∀ x ∈ V_arr, P x ∈ csus_rvf_stdConeSet c_kind := by
        intro x hx
        rcases (hMem_Varr x).mp hx with ⟨e, he, hxe⟩
        let cx : ℝ := (δ / 2) / (|(P x).1| + |(P x).2| + 1)
        have hcx_pos : 0 < cx := div_pos (by linarith) (by linarith [abs_nonneg (P x).1, abs_nonneg (P x).2])
        have hq_sq : cx • P x ∈ csus_rvf_openSq2 δ := by
          have hne : |(P x).1| + |(P x).2| + 1 ≠ 0 := by linarith [abs_nonneg (P x).1, abs_nonneg (P x).2]
          refine ⟨?_, ?_⟩
          · change |cx * (P x).1| < δ
            rw [abs_mul, abs_of_pos hcx_pos]
            have hlt : |(P x).1| < |(P x).1| + |(P x).2| + 1 := by linarith [abs_nonneg (P x).2]
            calc cx * |(P x).1| < cx * (|(P x).1| + |(P x).2| + 1) := mul_lt_mul_of_pos_left hlt hcx_pos
              _ = δ / 2 := div_mul_cancel₀ _ hne
              _ < δ := by linarith
          · change |cx * (P x).2| < δ
            rw [abs_mul, abs_of_pos hcx_pos]
            have hlt : |(P x).2| < |(P x).1| + |(P x).2| + 1 := by linarith [abs_nonneg (P x).1]
            calc cx * |(P x).2| < cx * (|(P x).1| + |(P x).2| + 1) := mul_lt_mul_of_pos_left hlt hcx_pos
              _ = δ / 2 := div_mul_cancel₀ _ hne
              _ < δ := by linarith
        have hq_cone : cx • P x ∈ csus_rvf_cone2D (P e.1) (P e.2) := by
          rcases hxe with rfl | rfl
          · refine ⟨by dsimp [det2D]; linarith, ?_⟩
            have heq : det2D (cx • P e.1) (P e.2) = cx * det2D (P e.1) (P e.2) := by dsimp [det2D]; ring
            rw [heq]; exact le_of_lt (mul_pos hcx_pos (hEdgeProps e he).2.2.2.1)
          · refine ⟨?_, by dsimp [det2D]; linarith⟩
            have heq : det2D (P e.1) (cx • P e.2) = cx * det2D (P e.1) (P e.2) := by dsimp [det2D]; ring
            rw [heq]; exact le_of_lt (mul_pos hcx_pos (hEdgeProps e he).2.2.2.1)
        have hsc_std : cx • P x ∈ csus_rvf_stdConeSet c_kind := hConeSubStd e he ⟨hq_sq, hq_cone⟩
        cases c_kind with
        | full => trivial
        | upperHalf =>
          have h : 0 ≤ cx * (P x).2 := hsc_std
          exact nonneg_of_mul_nonneg_right h hcx_pos
        | firstQuad =>
          exact ⟨nonneg_of_mul_nonneg_right hsc_std.1 hcx_pos,
                 nonneg_of_mul_nonneg_right hsc_std.2 hcx_pos⟩
        | reflexThreeQuad =>
          rcases hsc_std with h1 | h2
          · exact Or.inl (nonneg_of_mul_nonneg_right h1 hcx_pos)
          · exact Or.inr (nonneg_of_mul_nonneg_right h2 hcx_pos)
      have hNonEndOut : ∀ x ∈ V_arr, x ≠ u_end → ∃ e ∈ arrows, e.1 = x := by
        intro x hx hne_end
        by_cases hxs : x = u_start
        · exact ⟨e_s, hes_arr, hxs.symm⟩
        · have hnot_s : ¬ csus_rvf_posRay d_s (P x) := by
            rintro ⟨tx, htx, hPx⟩
            rcases hRay_s with ⟨ts, hts, hPs⟩
            change P u_start = ts • d_s at hPs
            have hray : csus_rvf_posRay (P u_start) (P x) := by
              refine ⟨tx / ts, div_pos htx hts, ?_⟩
              calc P x = tx • d_s := hPx
                _ = tx • (ts⁻¹ • (ts • d_s)) := by rw [inv_smul_smul₀ (ne_of_gt hts)]
                _ = (tx / ts) • P u_start := by rw [← hPs, smul_smul, ← div_eq_mul_inv]
            exact hxs (hRayInj u_start hustart_V x hx hray).symm
          have hnot_e : ¬ csus_rvf_posRay d_e (P x) := by
            rintro ⟨tx, htx, hPx⟩
            rcases hRay_e with ⟨te, hte, hPe⟩
            change P u_end = te • d_e at hPe
            have hray : csus_rvf_posRay (P u_end) (P x) := by
              refine ⟨tx / te, div_pos htx hte, ?_⟩
              calc P x = tx • d_e := hPx
                _ = tx • (te⁻¹ • (te • d_e)) := by rw [inv_smul_smul₀ (ne_of_gt hte)]
                _ = (tx / te) • P u_end := by rw [← hPe, smul_smul, ← div_eq_mul_inv]
            exact hne_end (hRayInj u_end huend_V x hx hray).symm
          have hPx_ne : P x ≠ (0, 0) := by
            rcases (hMem_Varr x).mp hx with ⟨e, he, rfl | rfl⟩
            · exact (hEdgeProps e he).2.2.2.2.1
            · exact (hEdgeProps e he).2.2.2.2.2
          exact (hDegFromGerm x hx (hIntGerm (P x) (hPx_in_std x hx) hPx_ne hnot_s hnot_e)).1
      have hStepEndId : step u_end = u_end := by
        have hno : ¬ ∃ e ∈ arrows, e.1 = u_end := fun ⟨e, he, he1⟩ => hNoOut_end e he he1
        simp only [step, hno, ↓reduceDIte]
      have hIterVarrOpen : ∀ k : ℕ, (step^[k]) u_start ∈ V_arr := by
        intro k
        induction k with
        | zero => exact hustart_V
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          by_cases hke : (step^[k]) u_start = u_end
          · rw [hke, hStepEndId]; exact huend_V
          · exact (hMem_Varr _).mpr ⟨(_, step _), hStep_mem (hNonEndOut _ ih hke), Or.inr rfl⟩
      have hHitEnd : ∃ k : ℕ, (step^[k]) u_start = u_end := by
        by_contra hnever
        have hnever' : ∀ k : ℕ, (step^[k]) u_start ≠ u_end := fun k hk => hnever ⟨k, hk⟩
        have hInjWalk : ∀ a : ℕ, ∀ b : ℕ, a < b → (step^[a]) u_start ≠ (step^[b]) u_start := by
          intro a
          induction a with
          | zero =>
            intro b hb heq
            have hb1 : b = (b - 1) + 1 := by omega
            rw [hb1, Function.iterate_succ_apply'] at heq
            let z := (step^[b - 1]) u_start
            have hz_out := hNonEndOut z (hIterVarrOpen (b - 1)) (hnever' (b - 1))
            have hm : (z, step z) ∈ arrows := hStep_mem hz_out
            exact hNoIn_start (z, step z) hm heq.symm
          | succ a ih =>
            intro b hb heq
            have hb1 : b = (b - 1) + 1 := by omega
            rw [Function.iterate_succ_apply', hb1, Function.iterate_succ_apply'] at heq
            have h1 := hNonEndOut _ (hIterVarrOpen a) (hnever' a)
            have h2 := hNonEndOut _ (hIterVarrOpen (b - 1)) (hnever' (b - 1))
            exact ih (b - 1) (by omega) (hStepInj h1 h2 heq)
        let f_orb : Fin (V_arr.card + 1) → ↥V_arr :=
          fun i => ⟨(step^[i.val]) u_start, hIterVarrOpen i.val⟩
        have hcard_lt : Fintype.card ↥V_arr < Fintype.card (Fin (V_arr.card + 1)) := by simp
        obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f_orb hcard_lt
        have hij_val : (step^[i.val]) u_start = (step^[j.val]) u_start := Subtype.ext_iff.mp hij_eq
        rcases lt_trichotomy i.val j.val with hlt | heq | hgt
        · exact hInjWalk i.val j.val hlt hij_val
        · exact hij_ne (Fin.ext heq)
        · exact hInjWalk j.val i.val hgt hij_val.symm
      let K : ℕ := Nat.find hHitEnd
      have hK_eq : (step^[K]) u_start = u_end := Nat.find_spec hHitEnd
      have hK_min : ∀ k < K, (step^[k]) u_start ≠ u_end :=
        fun k hk => Nat.find_min hHitEnd hk
      have hK_ge1 : 1 ≤ K := by
        rcases Nat.eq_zero_or_pos K with h0 | hpos
        · exfalso; rw [h0] at hK_eq; exact hStart_ne_End hK_eq
        · exact hpos
      have hInjUpToK : ∀ a : ℕ, ∀ b : ℕ, a < b → b ≤ K →
          (step^[a]) u_start ≠ (step^[b]) u_start := by
        intro a
        induction a with
        | zero =>
          intro b hb hbK heq
          have hb1 : b = (b - 1) + 1 := by omega
          rw [hb1, Function.iterate_succ_apply'] at heq
          let z := (step^[b - 1]) u_start
          have hz_out := hNonEndOut z (hIterVarrOpen (b - 1)) (hK_min (b - 1) (by omega))
          have hm : (z, step z) ∈ arrows := hStep_mem hz_out
          exact hNoIn_start (z, step z) hm heq.symm
        | succ a ih =>
          intro b hb hbK heq
          have hb1 : b = (b - 1) + 1 := by omega
          rw [Function.iterate_succ_apply', hb1, Function.iterate_succ_apply'] at heq
          have h1 := hNonEndOut _ (hIterVarrOpen a) (hK_min a (by omega))
          have h2 := hNonEndOut _ (hIterVarrOpen (b - 1)) (hK_min (b - 1) (by omega))
          exact ih (b - 1) (by omega) (by omega) (hStepInj h1 h2 heq)
      let us : List R3 := (List.range (K + 1)).map (fun k => (step^[k]) u_start)
      have hus_len : us.length = K + 1 := by simp [us]
      have hus_get : ∀ (k : ℕ) (hk : k < us.length), us[k]'hk = (step^[k]) u_start := by
        intro k hk
        rw [List.getElem_map, List.getElem_range]
      have hus_nodup : us.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
        simp only [hus_get] at hij
        rw [hus_len] at hi hj
        rcases lt_trichotomy i j with hlt | heq | hgt
        · exact False.elim (hInjUpToK i j hlt (by omega) hij)
        · exact Fin.ext heq
        · exact False.elim (hInjUpToK j i hgt (by omega) hij.symm)
      have hv_not_us : v ∉ us := by
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨k, _, hk_eq⟩
        exact hv_not_Varr (hk_eq ▸ hIterVarrOpen k)
      let L_list : List (R3 × R3) :=
        (List.finRange (us.length - 1)).map fun i =>
          (us[i.val]'(by omega), us[i.val + 1]'(by omega))
      have hL_elem : ∀ i : Fin (us.length - 1),
          (us[i.val]'(by omega), us[i.val + 1]'(by omega)) =
            ((step^[i.val]) u_start, step ((step^[i.val]) u_start)) := by
        intro i
        ext1
        · exact hus_get i.val (by omega)
        · rw [hus_get (i.val + 1) (by omega), Function.iterate_succ_apply']
      have hL_sub : ∀ e ∈ L_list, e ∈ arrows := by
        intro e he
        rw [List.mem_map] at he
        rcases he with ⟨i, _, rfl⟩
        rw [hL_elem i]
        have hiK : i.val < K := by omega
        exact hStep_mem (hNonEndOut _ (hIterVarrOpen i.val) (hK_min i.val hiK))
      have hL_nodup : L_list.Nodup := by
        have hmap_fst : L_list.map Prod.fst = (List.range K).map (fun k => (step^[k]) u_start) := by
          apply List.ext_getElem
          · simp [L_list, hus_len]
          · intro k hk1 hk2
            simp [L_list, hus_get]
        have hsub_us : ((List.range K).map (fun k => (step^[k]) u_start)).Sublist us := by
          dsimp [us]
          rw [List.range_succ, List.map_append]
          exact List.sublist_append_left _ _
        exact List.Nodup.of_map Prod.fst (hmap_fst ▸ hus_nodup.sublist hsub_us)
      have hL_ne : L_list.toFinset.Nonempty := by
        refine ⟨L_list[0]'(by simp [L_list, hus_len]; omega),
          List.mem_toFinset.mpr (List.getElem_mem _)⟩
      have hL_closed : ∀ e₁ ∈ L_list.toFinset, ∀ e₂ ∈ arrows,
          (e₁.1 = e₂.1 ∨ e₁.1 = e₂.2 ∨ e₁.2 = e₂.1 ∨ e₁.2 = e₂.2) → e₂ ∈ L_list.toFinset := by
        intro e₁ he₁ e₂ he₂ hshare
        rw [List.mem_toFinset] at he₁ ⊢
        have hVertInUs : ∀ x : R3, (x = e₁.1 ∨ x = e₁.2) → ∃ k ≤ K, x = (step^[k]) u_start := by
          rw [List.mem_map] at he₁
          rcases he₁ with ⟨i, _, rfl⟩
          have hiK : i.val < K := by omega
          rintro x (rfl | rfl)
          · exact ⟨i.val, by omega, hus_get i.val (by omega)⟩
          · exact ⟨i.val + 1, by omega, hus_get (i.val + 1) (by omega)⟩
        have hOutInL : ∀ k < K, ((step^[k]) u_start, step ((step^[k]) u_start)) ∈ L_list := by
          intro k hk
          let idx : Fin (us.length - 1) := ⟨k, by omega⟩
          rw [← hL_elem idx]
          exact List.mem_map.mpr ⟨idx, List.mem_finRange idx, rfl⟩
        have hOutAtLeK : ∀ k ≤ K, e₂.1 = (step^[k]) u_start → e₂ ∈ L_list := by
          intro k hk heq1
          rcases lt_or_eq_of_le hk with hlt | rfl
          · have he₂_eq : e₂ = ((step^[k]) u_start, step ((step^[k]) u_start)) := by
              ext1
              · exact heq1
              · rw [← hUniqueOut he₂, heq1]
            rw [he₂_eq]; exact hOutInL k hlt
          · exfalso
            rw [hK_eq] at heq1
            exact hNoOut_end e₂ he₂ heq1
        have hInAtLeK : ∀ k ≤ K, e₂.2 = (step^[k]) u_start → e₂ ∈ L_list := by
          intro k hk heq2
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · exfalso
            exact hNoIn_start e₂ he₂ heq2
          · have hkp : k - 1 < K := by omega
            have hc_mem := hOutInL (k - 1) hkp
            have hstep_eq : step ((step^[k - 1]) u_start) = (step^[k]) u_start := by
              rw [← Function.iterate_succ_apply' step, show (k - 1).succ = k by omega]
            have he₂_eq : e₂ = ((step^[k - 1]) u_start, step ((step^[k - 1]) u_start)) :=
              hUniqueIn he₂ (hL_sub _ hc_mem) (heq2.trans hstep_eq.symm)
            rw [he₂_eq]; exact hc_mem
        rcases hshare with h11 | h12 | h21 | h22
        · obtain ⟨k, hk, hxk⟩ := hVertInUs e₁.1 (Or.inl rfl)
          exact hOutAtLeK k hk (h11.symm.trans hxk)
        · obtain ⟨k, hk, hxk⟩ := hVertInUs e₁.1 (Or.inl rfl)
          exact hInAtLeK k hk (h12.symm.trans hxk)
        · obtain ⟨k, hk, hxk⟩ := hVertInUs e₁.2 (Or.inr rfl)
          exact hOutAtLeK k hk (h21.symm.trans hxk)
        · obtain ⟨k, hk, hxk⟩ := hVertInUs e₁.2 (Or.inr rfl)
          exact hInAtLeK k hk (h22.symm.trans hxk)
      have hFinEq : L_list.toFinset = arrows.toFinset :=
        hSingleComp L_list.toFinset hL_ne
          (fun e he => List.mem_toFinset.mpr (hL_sub e (List.mem_toFinset.mp he))) hL_closed
      have hPerm : arrows.Perm L_list := by
        rw [List.perm_ext_iff_of_nodup hArrows_nodup hL_nodup]
        intro e
        simpa only [List.mem_toFinset] using Finset.ext_iff.mp hFinEq.symm e
      exact ⟨us, hus_nodup, hv_not_us, Or.inr ⟨by omega, hPerm⟩⟩

  have hS4 :
      ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
        (c δ_col r₁ r₁' r₂' r₂ R_box η₀ sgn : ℝ) (cells_βin cells_βout : List PolyCell3)
        (K : List AnnTri3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
        (K_fcore : List AnnTri3) (sideOfSimp : Finset (Fin K₀.n) → ℝ)
        (cells_core cells_MK : List PolyCell3)
        (ℓ_C_of ℓ_A_of ℓ_B_of :
          (Fin (sdCombMan K₀).n × Fin (sdCombMan K₀).n ×
            Fin (sdCombMan K₀).n × Fin (sdCombMan K₀).n) → (R3 →ᵃ[ℝ] ℝ))
        (trisOf :
          (Fin (sdCombMan K₀).n × Fin (sdCombMan K₀).n ×
            Fin (sdCombMan K₀).n × Fin (sdCombMan K₀).n) → List AnnTri3),
        (σ_ori = 1 ∨ σ_ori = -1) →
        (sgn = 1 ∨ sgn = -1) →
        csus_IsDerivedCoreBase V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ K
          R_box η₀ cells_βin cells_βout K₀ V_S₀ K_fcore sideOfSimp →
        csus_IsBlendProps V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ η₀ K
          K₀ V_S₀ sideOfSimp cells_core cells_MK →
        (let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
         let S := (csus_sls_starTets K₀ V_S₀ sideOfSimp sgn).flatMap trisOf
         csus_sls_IsStarSliceSystem V_out O_sub σ_ori Φ_col c δ_col r₁ r₁' r₂' r₂ η₀ sgn
           K₀ V_S₀ sideOfSimp ℓ_C_of ℓ_A_of ℓ_B_of trisOf →
         csus_sls_IsPreSurf S →
         ∀ v ∈ annSurfVerts S, v ∈ interior W_core → csus_rvf_HasLocalPlanarChart S v) := by
    clear hConeSpec hFanAssembly
    intro V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀ sgn
      cells_βin cells_βout K K₀ V_S₀ K_fcore sideOfSimp cells_core cells_MK ℓ_C_of ℓ_A_of ℓ_B_of trisOf
      hσ_ori hsgn hBase hBlend W_core S hSys hPre v hv_verts hv_int
    let K₁ := sdCombMan K₀
    let V_S₁ := csus_VS1 K₀ V_S₀
    let starTets := csus_sls_starTets K₀ V_S₀ sideOfSimp sgn
    let target_sgn := sgn * σ_ori
    let Ψ_K := csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀
    let Φ_bic := csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp

    have hts_dich : target_sgn = 1 ∨ target_sgn = -1 := by
      rcases hsgn with rfl | rfl <;> rcases hσ_ori with rfl | rfl <;> dsimp [target_sgn] <;> norm_num
    have hts_sq : target_sgn ^ 2 = 1 := by
      rcases hts_dich with h | h <;> (rw [h]; norm_num)
    have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num

    let K_v : List AnnTri3 :=
      S.filter (fun t => @decide (v ∈ ({t.1, t.2.1, t.2.2} : Set R3)) (Classical.propDecidable _))
    have hMem_Kv : ∀ t : AnnTri3, t ∈ K_v ↔ t ∈ S ∧ v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
      intro t
      simp only [K_v, List.mem_filter, decide_eq_true_eq]

    have hex_t₀ : ∃ t₀ ∈ S, v ∈ ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) := by
      unfold annSurfVerts at hv_verts
      rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap] at hv_verts
      rcases hv_verts with ⟨t₀, ht₀S, ht₀v⟩
      refine ⟨t₀, ht₀S, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht₀v
      simpa using ht₀v
    obtain ⟨t₀, ht₀S, hv_t₀_set⟩ := hex_t₀
    have ht₀_Kv : t₀ ∈ K_v := (hMem_Kv t₀).mpr ⟨ht₀S, hv_t₀_set⟩
    have hKv_ne : K_v ≠ [] := by intro hnil; rw [hnil] at ht₀_Kv; exact List.not_mem_nil ht₀_Kv
    have hv_tri₀ : v ∈ annTriSet t₀ := subset_convexHull ℝ _ hv_t₀_set
    have hv_S : v ∈ annSurfCarrier S := ⟨t₀, ht₀S, hv_tri₀⟩

    obtain ⟨hSys_k1, hSys_star, _, hSys_carrier, _, _, _⟩ := hSys
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hK₁_inj, hK₁_img, _⟩ := hBase
    obtain ⟨_, _, hCont_Ψ, hf₂_bounds, _, _, hCont_bic, hAbs_bic, _⟩ := hBlend

    have hv_spec : v ∈ W_core ∧ Ψ_K v ≤ 3 / 4 ∧ Φ_bic v = sgn * (1 / 2) := by
      change v ∈ {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = sgn * (1 / 2)}
      rwa [← hSys_carrier]
    have hv_W : v ∈ W_core := hv_spec.1
    have hΨ_v : Ψ_K v = 1 / 2 := by
      dsimp only [Ψ_K]
      rw [← hAbs_bic v hv_W hv_spec.2.1, show csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp v = sgn * (1 / 2) from hv_spec.2.2, abs_mul, hsgn_abs, one_mul]
      norm_num

    have hAffSub : ∀ (ℓ : R3 →ᵃ[ℝ] ℝ) (x y : R3), ℓ y - ℓ x = ℓ.linear (y - x) := by
      intro ℓ x y
      have hy : ℓ y = ℓ.linear y + ℓ 0 := by simpa using ℓ.map_vadd (0 : R3) y
      have hx : ℓ x = ℓ.linear x + ℓ 0 := by simpa using ℓ.map_vadd (0 : R3) x
      rw [hy, hx, map_sub]; ring

    have hAffAddSmul : ∀ (ℓ : R3 →ᵃ[ℝ] ℝ) (x d : R3) (t : ℝ),
        ℓ (x + t • d) = ℓ x + t * ℓ.linear d := by
      intro ℓ x d t
      have h := hAffSub ℓ x (x + t • d)
      rw [add_sub_cancel_left, map_smul, smul_eq_mul] at h
      linarith

    have hTri_SubΔ : ∀ {t₁} (ht₁_star : t₁ ∈ starTets) {τ} (hτ : τ ∈ trisOf t₁),
        let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
        annTriSet τ ⊆ polyCellSet (tetCell T) := by
      intro t₁ ht₁_star τ hτ T
      have ht₁_k1 : t₁ ∈ K₁.tets := (List.mem_filter.mp ht₁_star).1
      have hΔ_conv : Convex ℝ (polyCellSet (tetCell T)) :=
        (hSys_k1 t₁ ht₁_k1).1 ▸ convex_convexHull ℝ _
      have hτ_in := (hSys_star t₁ ht₁_star).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 τ hτ
      refine convexHull_min ?_ hΔ_conv
      rintro x (rfl | rfl | rfl)
      · exact interior_subset hτ_in.1
      · exact hτ_in.2.1
      · exact hτ_in.2.2.1

    have hex_ξv : ∃ ξ_v : R3,
        ξ_v ≠ 0 ∧
        ∀ t₁ ∈ K₁.tets,
          let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
          let vtx : Fin 4 → R3 := ![T.1, T.2.1, T.2.2.1, T.2.2.2]
          let idx : Fin 4 → Fin K₁.n := ![t₁.1, t₁.2.1, t₁.2.2.1, t₁.2.2.2]
          let inV0 : Fin 4 → Bool := fun i => @decide (idx i ∈ V_S₁) (Classical.propDecidable _)
          let V0_fin := (Finset.univ : Finset (Fin 4)).filter (fun i => inV0 i = true)
          let V1_fin := (Finset.univ : Finset (Fin 4)).filter (fun j => inV0 j = false)
          let ξ_T : R3 := ((V1_fin.card : ℝ)⁻¹ • ∑ j ∈ V1_fin, vtx j) -
            ((V0_fin.card : ℝ)⁻¹ • ∑ i ∈ V0_fin, vtx i)
          v ∈ polyCellSet (tetCell T) →
          t₁ ∈ starTets ∧
          ∀ ℓ ∈ ([ℓ_C_of t₁, ℓ_A_of t₁, ℓ_B_of t₁] : List (R3 →ᵃ[ℝ] ℝ)),
            3 / 10 ≤ ℓ.linear ξ_v ∧ 3 / 10 ≤ ℓ.linear ξ_T := by
      let w_v : Fin K₁.n → ℝ := csus_baryCoords K₀ v
      have hex_wv : ∃ w ∈ K₁.carrier, K₁.geomMap w = v := by
        have hv_W' : v ∈ compCoreShell V_out O_sub Φ_col r₁ r₂ := hv_W
        rw [← hK₁_img] at hv_W'; exact hv_W'
      have hw_v_spec : w_v ∈ K₁.carrier ∧ K₁.geomMap w_v = v := by
        have hdef : w_v = Classical.choose hex_wv := by
          unfold w_v csus_baryCoords
          split_ifs with h
          · rfl
          · exact False.elim (h hex_wv)
        rw [hdef]
        exact Classical.choose_spec hex_wv
      obtain ⟨⟨t_wv, ht_wv, hw_v_simp⟩, hw_v_geom⟩ := hw_v_spec
      have hw_v_nn : ∀ u : Fin K₁.n, 0 ≤ w_v u := hw_v_simp.1
      have hw_v_sum1 : ∑ u : Fin K₁.n, w_v u = 1 := hw_v_simp.2.1

      let f₂ : ℝ := csus_f2 K₀ V_S₀ v
      have hf₂_eq : f₂ = ∑ u ∈ Finset.univ \ V_S₁, w_v u := rfl
      have hf₂_le_half : f₂ ≤ 1 / 2 := by
        have := (hf₂_bounds v hv_W).2.1
        change f₂ ≤ Ψ_K v at this
        linarith [hΨ_v]
      have hf₂_pos : 0 < f₂ := by
        have hbic_ne : Φ_bic v ≠ 0 := by
          rw [hv_spec.2.2]; rcases hsgn with rfl | rfl <;> norm_num
        have hex_u : ∃ u ∈ Finset.univ \ V_S₁, 0 < w_v u := by
          by_contra hno
          apply hbic_ne
          unfold Φ_bic csus_bicFn
          dsimp only
          split_ifs with h
          · rcases h with ⟨u, hu, hpos⟩
            simp only [Finset.mem_sdiff] at hu
            exact False.elim (hno ⟨u, Finset.mem_sdiff.mpr hu, hpos⟩)
          · rfl
        rcases hex_u with ⟨u₀, hu₀_mem, hu₀_pos⟩
        have hle : w_v u₀ ≤ ∑ u ∈ Finset.univ \ V_S₁, w_v u :=
          Finset.single_le_sum (fun u _ => hw_v_nn u) hu₀_mem
        linarith [hf₂_eq]
      have h1mf₂_pos : 0 < 1 - f₂ := by linarith
      have hsum_VS1 : ∑ u ∈ V_S₁, w_v u = 1 - f₂ := by
        have hsplit := Finset.sum_sdiff (s₁ := V_S₁) (s₂ := Finset.univ) (f := w_v) (Finset.subset_univ _)
        rw [← hf₂_eq, hw_v_sum1] at hsplit
        linarith

      let w₀ : Fin K₁.n → ℝ := fun u => if u ∈ V_S₁ then w_v u / (1 - f₂) else 0
      let w₁ : Fin K₁.n → ℝ := fun u => if u ∈ V_S₁ then 0 else w_v u / f₂
      let p_v : R3 := K₁.geomMap w₀
      let q_v : R3 := K₁.geomMap w₁
      let ξ_v : R3 := q_v - p_v

      have hTetSlopes : ∀ t₁ ∈ K₁.tets,
          let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
          let vtx : Fin 4 → R3 := ![T.1, T.2.1, T.2.2.1, T.2.2.2]
          let idx : Fin 4 → Fin K₁.n := ![t₁.1, t₁.2.1, t₁.2.2.1, t₁.2.2.2]
          let inV0 : Fin 4 → Bool := fun i => @decide (idx i ∈ V_S₁) (Classical.propDecidable _)
          let V0_fin := (Finset.univ : Finset (Fin 4)).filter (fun i => inV0 i = true)
          let V1_fin := (Finset.univ : Finset (Fin 4)).filter (fun j => inV0 j = false)
          let ξ_T : R3 := ((V1_fin.card : ℝ)⁻¹ • ∑ j ∈ V1_fin, vtx j) -
            ((V0_fin.card : ℝ)⁻¹ • ∑ i ∈ V0_fin, vtx i)
          v ∈ polyCellSet (tetCell T) →
          t₁ ∈ starTets ∧
          ∀ ℓ ∈ ([ℓ_C_of t₁, ℓ_A_of t₁, ℓ_B_of t₁] : List (R3 →ᵃ[ℝ] ℝ)),
            3 / 10 ≤ ℓ.linear ξ_v ∧ 3 / 10 ≤ ℓ.linear ξ_T := by
        intro t₁ ht₁_k1 T vtx idx inV0 V0_fin V1_fin ξ_T hv_Δ
        have ht₁_star : t₁ ∈ starTets :=
          (hSys_k1 t₁ ht₁_k1).2.2.2 ⟨v, hv_Δ, hv_spec.2.1, hv_spec.2.2⟩
        refine ⟨ht₁_star, ?_⟩
        have hv_img_t1 : v ∈ K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁) := by
          rwa [← (hSys_k1 t₁ ht₁_k1).2.1]
        rcases hv_img_t1 with ⟨w', hw'_simp, hw'_geom⟩
        have hw_v_eq : w_v = w' :=
          hK₁_inj ⟨t_wv, ht_wv, hw_v_simp⟩ ⟨t₁, ht₁_k1, hw'_simp⟩ (hw_v_geom.trans hw'_geom.symm)
        have hw_v_supp : ∀ u : Fin K₁.n, u ∉ tetFinset t₁ → w_v u = 0 := by
          rw [hw_v_eq]; exact hw'_simp.2.2
        have hStarSpec := hSys_star t₁ ht₁_star
        obtain ⟨_, hex_i0, hex_j1, _, _, _, hBranchGap, _⟩ := hStarSpec
        have hIdxMem : ∀ u ∈ tetFinset t₁, ∃ k : Fin 4, idx k = u ∧ vtx k = K₁.pos u := by
          intro u hu
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · exact ⟨0, rfl, rfl⟩
          · exact ⟨1, rfl, rfl⟩
          · exact ⟨2, rfl, rfl⟩
          · exact ⟨3, rfl, rfl⟩
        intro ℓ hℓ_mem
        have hGap_ℓ : ∀ i j : Fin 4, inV0 i = true → inV0 j = false →
            3 / 10 ≤ ℓ.linear (vtx j) - ℓ.linear (vtx i) := by
          intro i j hi hj
          have hgap3 := hBranchGap i j hi hj
          have hdiff : 3 / 10 ≤ ℓ (vtx j) - ℓ (vtx i) := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hℓ_mem
            rcases hℓ_mem with rfl | rfl | rfl
            · exact hgap3.1
            · exact hgap3.2.1
            · exact hgap3.2.2
          rwa [hAffSub ℓ (vtx i) (vtx j), map_sub] at hdiff
        let A_set : Finset (Fin K₁.n) := tetFinset t₁ ∩ V_S₁
        let B_set : Finset (Fin K₁.n) := tetFinset t₁ \ V_S₁
        have hsum_w0 : ∑ u ∈ A_set, w₀ u = 1 := by
          have hsub : ∑ u ∈ A_set, w₀ u = ∑ u : Fin K₁.n, w₀ u := by
            refine Finset.sum_subset (Finset.subset_univ _) (fun u _ hu_not => ?_)
            by_cases huV : u ∈ V_S₁
            · have hu_not_t : u ∉ tetFinset t₁ := fun ht => hu_not (Finset.mem_inter.mpr ⟨ht, huV⟩)
              simp [w₀, huV, hw_v_supp u hu_not_t]
            · simp [w₀, huV]
          rw [hsub]
          have hsum_univ : ∑ u : Fin K₁.n, w₀ u = (∑ u ∈ V_S₁, w_v u) / (1 - f₂) := by
            rw [Finset.sum_div]
            trans (∑ u ∈ V_S₁, w₀ u)
            · symm
              refine Finset.sum_subset (Finset.subset_univ _) (fun u _ huV => ?_)
              simp [w₀, huV]
            · exact Finset.sum_congr rfl (fun u hu => by simp [w₀, hu])
          rw [hsum_univ, hsum_VS1, div_self (ne_of_gt h1mf₂_pos)]
        have hsum_w1 : ∑ u ∈ B_set, w₁ u = 1 := by
          have hsub : ∑ u ∈ B_set, w₁ u = ∑ u : Fin K₁.n, w₁ u := by
            refine Finset.sum_subset (Finset.subset_univ _) (fun u _ hu_not => ?_)
            by_cases huV : u ∈ V_S₁
            · simp [w₁, huV]
            · have hu_not_t : u ∉ tetFinset t₁ := fun ht => hu_not (Finset.mem_sdiff.mpr ⟨ht, huV⟩)
              simp [w₁, huV, hw_v_supp u hu_not_t]
          rw [hsub]
          have hsum_univ : ∑ u : Fin K₁.n, w₁ u = (∑ u ∈ Finset.univ \ V_S₁, w_v u) / f₂ := by
            rw [Finset.sum_div]
            trans (∑ u ∈ Finset.univ \ V_S₁, w₁ u)
            · symm
              refine Finset.sum_subset (Finset.subset_univ _) (fun u _ hu_not => ?_)
              have huV : u ∈ V_S₁ := by
                by_contra h; exact hu_not (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, h⟩)
              simp [w₁, huV]
            · refine Finset.sum_congr rfl (fun u hu => ?_)
              have hu_not : u ∉ V_S₁ := (Finset.mem_sdiff.mp hu).2
              simp [w₁, hu_not]
          rw [hsum_univ, ← hf₂_eq, div_self (ne_of_gt hf₂_pos)]
        have hA_ne : A_set.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, Finset.sum_empty] at hsum_w0
          norm_num at hsum_w0
        obtain ⟨u_max, hu_max_A, hu_max_ge⟩ :=
          A_set.exists_max_image (fun u => ℓ.linear (K₁.pos u)) hA_ne
        have hlp_le : ℓ.linear p_v ≤ ℓ.linear (K₁.pos u_max) := by
          dsimp [p_v, CombMan3.geomMap]
          rw [map_sum]
          have hsub_sum : ∑ u : Fin K₁.n, ℓ.linear (w₀ u • K₁.pos u) =
              ∑ u ∈ A_set, w₀ u * ℓ.linear (K₁.pos u) := by
            trans (∑ u ∈ A_set, ℓ.linear (w₀ u • K₁.pos u))
            · symm
              refine Finset.sum_subset (Finset.subset_univ _) (fun u _ hu_not => ?_)
              have hw0_zero : w₀ u = 0 := by
                by_cases huV : u ∈ V_S₁
                · have hnt : u ∉ tetFinset t₁ := fun ht => hu_not (Finset.mem_inter.mpr ⟨ht, huV⟩)
                  simp [w₀, huV, hw_v_supp u hnt]
                · simp [w₀, huV]
              rw [hw0_zero, zero_smul, map_zero]
            · exact Finset.sum_congr rfl (fun u _ => by rw [map_smul, smul_eq_mul])
          rw [hsub_sum]
          calc ∑ u ∈ A_set, w₀ u * ℓ.linear (K₁.pos u)
              ≤ ∑ u ∈ A_set, w₀ u * ℓ.linear (K₁.pos u_max) := by
                refine Finset.sum_le_sum (fun u hu => mul_le_mul_of_nonneg_left (hu_max_ge u hu) ?_)
                dsimp [w₀]
                split_ifs
                · exact div_nonneg (hw_v_nn u) (le_of_lt h1mf₂_pos)
                · norm_num
            _ = (∑ u ∈ A_set, w₀ u) * ℓ.linear (K₁.pos u_max) := (Finset.sum_mul _ _ _).symm
            _ = ℓ.linear (K₁.pos u_max) := by rw [hsum_w0, one_mul]
        have hlq_ge : ℓ.linear (K₁.pos u_max) + 3 / 10 ≤ ℓ.linear q_v := by
          obtain ⟨i_m, hi_m_idx, hi_m_vtx⟩ := hIdxMem u_max (Finset.mem_of_mem_inter_left hu_max_A)
          have hi_m_V0 : inV0 i_m = true := by
            dsimp [inV0]; rw [hi_m_idx]
            exact @decide_eq_true _ (Classical.propDecidable _) (Finset.mem_of_mem_inter_right hu_max_A)
          dsimp [q_v, CombMan3.geomMap]
          rw [map_sum]
          have hsub_sum : ∑ u : Fin K₁.n, ℓ.linear (w₁ u • K₁.pos u) =
              ∑ u ∈ B_set, w₁ u * ℓ.linear (K₁.pos u) := by
            trans (∑ u ∈ B_set, ℓ.linear (w₁ u • K₁.pos u))
            · symm
              refine Finset.sum_subset (Finset.subset_univ _) (fun u _ hu_not => ?_)
              have hw1_zero : w₁ u = 0 := by
                by_cases huV : u ∈ V_S₁
                · simp [w₁, huV]
                · have hnt : u ∉ tetFinset t₁ := fun ht => hu_not (Finset.mem_sdiff.mpr ⟨ht, huV⟩)
                  simp [w₁, huV, hw_v_supp u hnt]
              rw [hw1_zero, zero_smul, map_zero]
            · refine Finset.sum_congr rfl (fun u _ => by rw [map_smul, smul_eq_mul])
          rw [hsub_sum]
          calc ℓ.linear (K₁.pos u_max) + 3 / 10
              = (∑ u ∈ B_set, w₁ u) * (ℓ.linear (K₁.pos u_max) + 3 / 10) := by rw [hsum_w1, one_mul]
            _ = ∑ u ∈ B_set, w₁ u * (ℓ.linear (K₁.pos u_max) + 3 / 10) := Finset.sum_mul _ _ _
            _ ≤ ∑ u ∈ B_set, w₁ u * ℓ.linear (K₁.pos u) := by
                refine Finset.sum_le_sum (fun u' hu' => mul_le_mul_of_nonneg_left ?_ ?_)
                · obtain ⟨j_m, hj_m_idx, hj_m_vtx⟩ := hIdxMem u' (Finset.mem_sdiff.mp hu').1
                  have hj_m_V1 : inV0 j_m = false := by
                    dsimp [inV0]; rw [hj_m_idx]
                    exact @decide_eq_false _ (Classical.propDecidable _) (Finset.mem_sdiff.mp hu').2
                  have hgap := hGap_ℓ i_m j_m hi_m_V0 hj_m_V1
                  rw [hi_m_vtx, hj_m_vtx] at hgap
                  linarith
                · dsimp [w₁]; split_ifs
                  · norm_num
                  · exact div_nonneg (hw_v_nn u') (le_of_lt hf₂_pos)
        have hξv_ge : 3 / 10 ≤ ℓ.linear ξ_v := by
          dsimp [ξ_v]; rw [map_sub]; linarith
        rcases hex_i0 with ⟨i₀, hi₀⟩
        rcases hex_j1 with ⟨j₁, hj₁⟩
        have hV0_ne : V0_fin.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
        have hV1_ne : V1_fin.Nonempty := ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁⟩⟩
        have hV0_pos : (0 : ℝ) < (V0_fin.card : ℝ) := Nat.cast_pos.mpr hV0_ne.card_pos
        have hV1_pos : (0 : ℝ) < (V1_fin.card : ℝ) := Nat.cast_pos.mpr hV1_ne.card_pos
        obtain ⟨i_max, hi_max_mem, hi_max_ge⟩ :=
          V0_fin.exists_max_image (fun i => ℓ.linear (vtx i)) hV0_ne
        have hlV0_le : ℓ.linear ((V0_fin.card : ℝ)⁻¹ • ∑ i ∈ V0_fin, vtx i) ≤ ℓ.linear (vtx i_max) := by
          rw [map_smul, map_sum, smul_eq_mul]
          have hsum_le : ∑ i ∈ V0_fin, ℓ.linear (vtx i) ≤ (V0_fin.card : ℝ) * ℓ.linear (vtx i_max) := by
            calc ∑ i ∈ V0_fin, ℓ.linear (vtx i)
                ≤ ∑ _i ∈ V0_fin, ℓ.linear (vtx i_max) := Finset.sum_le_sum hi_max_ge
              _ = (V0_fin.card : ℝ) * ℓ.linear (vtx i_max) := by simp [nsmul_eq_mul]
          calc (V0_fin.card : ℝ)⁻¹ * ∑ i ∈ V0_fin, ℓ.linear (vtx i)
              ≤ (V0_fin.card : ℝ)⁻¹ * ((V0_fin.card : ℝ) * ℓ.linear (vtx i_max)) :=
                mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hV0_pos))
            _ = ℓ.linear (vtx i_max) := inv_mul_cancel_left₀ (ne_of_gt hV0_pos) _
        have hlV1_ge : ℓ.linear (vtx i_max) + 3 / 10 ≤
            ℓ.linear ((V1_fin.card : ℝ)⁻¹ • ∑ j ∈ V1_fin, vtx j) := by
          rw [map_smul, map_sum, smul_eq_mul]
          have hi_max_b : inV0 i_max = true := (Finset.mem_filter.mp hi_max_mem).2
          have hsum_ge : (V1_fin.card : ℝ) * (ℓ.linear (vtx i_max) + 3 / 10) ≤
              ∑ j ∈ V1_fin, ℓ.linear (vtx j) := by
            calc (V1_fin.card : ℝ) * (ℓ.linear (vtx i_max) + 3 / 10)
                = ∑ _j ∈ V1_fin, (ℓ.linear (vtx i_max) + 3 / 10) := by simp [nsmul_eq_mul]; ring
              _ ≤ ∑ j ∈ V1_fin, ℓ.linear (vtx j) := by
                  refine Finset.sum_le_sum (fun j hj => ?_)
                  have := hGap_ℓ i_max j hi_max_b (Finset.mem_filter.mp hj).2
                  linarith
          calc ℓ.linear (vtx i_max) + 3 / 10
              = (V1_fin.card : ℝ)⁻¹ * ((V1_fin.card : ℝ) * (ℓ.linear (vtx i_max) + 3 / 10)) :=
                (inv_mul_cancel_left₀ (ne_of_gt hV1_pos) _).symm
            _ ≤ (V1_fin.card : ℝ)⁻¹ * ∑ j ∈ V1_fin, ℓ.linear (vtx j) :=
                mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr (le_of_lt hV1_pos))
        have hξT_ge : 3 / 10 ≤ ℓ.linear ξ_T := by
          dsimp [ξ_T]; rw [map_sub]; linarith
        exact ⟨hξv_ge, hξT_ge⟩

      have hξv_ne : ξ_v ≠ 0 := by
        change t₀ ∈ starTets.flatMap trisOf at ht₀S
        rcases List.mem_flatMap.mp ht₀S with ⟨t₁, ht₁_star, ht₀_tris⟩
        have ht₁_k1 : t₁ ∈ K₁.tets := (List.mem_filter.mp ht₁_star).1
        have hv_Δ : v ∈ polyCellSet (tetCell (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)) :=
          hTri_SubΔ ht₁_star ht₀_tris hv_tri₀
        have hsl := ((hTetSlopes t₁ ht₁_k1 hv_Δ).2 (ℓ_C_of t₁) (by simp)).1
        intro h0
        rw [h0, map_zero] at hsl
        linarith
      exact ⟨ξ_v, hξv_ne, hTetSlopes⟩

    obtain ⟨ξ_v, hξv_ne, hTetSlopes⟩ := hex_ξv

    have hex_P : ∃ (v₁ v₂ : R3) (n_ξ : ℝ) (P_lin : R3 →ₗ[ℝ] ℝ × ℝ)
        (P : R3 → ℝ × ℝ) (A_global : R3 →ᵃ[ℝ] ℝ × ℝ),
        0 < n_ξ ∧
        P v = (0, 0) ∧
        (∀ y : R3, P y = A_global y) ∧
        (∀ y : R3, P y = P_lin (y - v)) ∧
        (∀ u : R3, u = (P_lin u).1 • v₁ + (P_lin u).2 • v₂ + (inner ℝ ξ_v u / n_ξ) • ξ_v) ∧
        (∀ q : ℝ × ℝ, ∀ s : ℝ, P_lin (q.1 • v₁ + q.2 • v₂ + s • ξ_v) = q) ∧
        (∀ τ ∈ K_v, 0 < det2D (P τ.2.1 - P τ.1) (P τ.2.2 - P τ.1)) := by
      have hOriTransfer : ∀ τ ∈ K_v,
          0 < target_sgn * det3Vec (τ.2.1 - τ.1) ξ_v (τ.2.2 - τ.1) := by
        intro τ hτK
        obtain ⟨hτS, hv_in_τ⟩ := (hMem_Kv τ).mp hτK
        change τ ∈ starTets.flatMap trisOf at hτS
        rcases List.mem_flatMap.mp hτS with ⟨t₁, ht₁_star, hτ_tris⟩
        have ht₁_k1 : t₁ ∈ K₁.tets := (List.mem_filter.mp ht₁_star).1
        let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
        let Δ_T := polyCellSet (tetCell T)
        have hv_Δ : v ∈ Δ_T := hTri_SubΔ ht₁_star hτ_tris (subset_convexHull ℝ _ hv_in_τ)
        have hSlopes := (hTetSlopes t₁ ht₁_k1 hv_Δ).2
        have hStar := hSys_star t₁ ht₁_star
        let vtx : Fin 4 → R3 := ![T.1, T.2.1, T.2.2.1, T.2.2.2]
        let idx : Fin 4 → Fin K₁.n := ![t₁.1, t₁.2.1, t₁.2.2.1, t₁.2.2.2]
        let inV0 : Fin 4 → Bool := fun i => @decide (idx i ∈ V_S₁) (Classical.propDecidable _)
        let V0_fin := @Finset.filter (Fin 4) (fun i => inV0 i = true) (fun _ => Classical.propDecidable _) Finset.univ
        let V1_fin := @Finset.filter (Fin 4) (fun j => inV0 j = false) (fun _ => Classical.propDecidable _) Finset.univ
        let ξ_T : R3 := ((V1_fin.card : ℝ)⁻¹ • ∑ j ∈ V1_fin, vtx j) -
          ((V0_fin.card : ℝ)⁻¹ • ∑ i ∈ V0_fin, vtx i)
        let u₁ : R3 := τ.2.1 - τ.1
        let u₂ : R3 := τ.2.2 - τ.1
        have hφ0 : 0 < target_sgn * det3Vec u₁ ξ_T u₂ :=
          (hStar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 τ hτ_tris).2.2.2.2
        have hCarrier_t1 : annSurfCarrier (trisOf t₁) =
            {y : R3 | y ∈ Δ_T ∧ max (min (ℓ_A_of t₁ y) (ℓ_B_of t₁ y)) (ℓ_C_of t₁ y) = 0} :=
          hStar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        by_contra hnot_pos
        have hφ1 : target_sgn * det3Vec u₁ ξ_v u₂ ≤ 0 := not_lt.mp hnot_pos
        let φ₀ := target_sgn * det3Vec u₁ ξ_T u₂
        let φ₁ := target_sgn * det3Vec u₁ ξ_v u₂
        have hdenom_pos : 0 < φ₀ - φ₁ := by dsimp [φ₀, φ₁]; linarith
        let s₀ : ℝ := φ₀ / (φ₀ - φ₁)
        have hs₀_nn : 0 ≤ s₀ := div_nonneg (le_of_lt hφ0) (le_of_lt hdenom_pos)
        have h1ms₀_nn : 0 ≤ 1 - s₀ := by
          have heq : 1 - s₀ = (-φ₁) / (φ₀ - φ₁) := by
            dsimp [s₀]; rw [one_sub_div (ne_of_gt hdenom_pos)]; ring
          rw [heq]; exact div_nonneg (by dsimp [φ₁]; linarith) (le_of_lt hdenom_pos)
        let d : R3 := (1 - s₀) • ξ_T + s₀ • ξ_v
        have hdet_d_ts : target_sgn * det3Vec u₁ d u₂ = 0 := by
          have hlin : det3Vec u₁ d u₂ = (1 - s₀) * det3Vec u₁ ξ_T u₂ + s₀ * det3Vec u₁ ξ_v u₂ := by
            dsimp [d, det3Vec]
            change u₁ 0 * (((1 - s₀) * ξ_T 1 + s₀ * ξ_v 1) * u₂ 2 - ((1 - s₀) * ξ_T 2 + s₀ * ξ_v 2) * u₂ 1) -
              u₁ 1 * (((1 - s₀) * ξ_T 0 + s₀ * ξ_v 0) * u₂ 2 - ((1 - s₀) * ξ_T 2 + s₀ * ξ_v 2) * u₂ 0) +
              u₁ 2 * (((1 - s₀) * ξ_T 0 + s₀ * ξ_v 0) * u₂ 1 - ((1 - s₀) * ξ_T 1 + s₀ * ξ_v 1) * u₂ 0) = _
            ring
          have hcomb : target_sgn * det3Vec u₁ d u₂ = (1 - s₀) * φ₀ + s₀ * φ₁ := by
            rw [hlin]; dsimp [φ₀, φ₁]; ring
          rw [hcomb]
          dsimp [s₀]
          have hne : φ₀ - φ₁ ≠ 0 := ne_of_gt hdenom_pos
          calc (1 - φ₀ / (φ₀ - φ₁)) * φ₀ + (φ₀ / (φ₀ - φ₁)) * φ₁
              = ((φ₀ - φ₁ - φ₀) * φ₀ + φ₀ * φ₁) / (φ₀ - φ₁) := by
                  rw [one_sub_div hne]; ring
            _ = 0 := by ring
        have hdet_d : det3Vec u₁ d u₂ = 0 := by
          rcases mul_eq_zero.mp hdet_d_ts with hts0 | hd0
          · rcases hts_dich with h | h <;> linarith
          · exact hd0
        let n_τ : R3 := crossR3 u₁ u₂
        have hnτ_coords :
            n_τ 0 = u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1 ∧
            n_τ 1 = u₁ 2 * u₂ 0 - u₁ 0 * u₂ 2 ∧
            n_τ 2 = u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 := ⟨rfl, rfl, rfl⟩
        let N_τ : ℝ := n_τ 0 ^ 2 + n_τ 1 ^ 2 + n_τ 2 ^ 2
        have hNτ_pos : 0 < N_τ := by
          by_contra hle
          have hn0 : n_τ 0 = 0 := by dsimp [N_τ] at hle; nlinarith [sq_nonneg (n_τ 1), sq_nonneg (n_τ 2)]
          have hn1 : n_τ 1 = 0 := by dsimp [N_τ] at hle; nlinarith [sq_nonneg (n_τ 0), sq_nonneg (n_τ 2)]
          have hn2 : n_τ 2 = 0 := by dsimp [N_τ] at hle; nlinarith [sq_nonneg (n_τ 0), sq_nonneg (n_τ 1)]
          have hdet0 : det3Vec u₁ ξ_T u₂ = -(ξ_T 0 * n_τ 0 + ξ_T 1 * n_τ 1 + ξ_T 2 * n_τ 2) := by
            rw [hnτ_coords.1, hnτ_coords.2.1, hnτ_coords.2.2]; dsimp [det3Vec]; ring
          rw [hn0, hn1, hn2] at hdet0
          have h0 : det3Vec u₁ ξ_T u₂ = 0 := by linarith
          rw [h0, mul_zero] at hφ0
          linarith
        let c₁ : ℝ := det3Vec d u₂ n_τ / N_τ
        let c₂ : ℝ := det3Vec u₁ d n_τ / N_τ
        have hd_span : d = c₁ • u₁ + c₂ • u₂ := by
          have hN_ne : N_τ ≠ 0 := ne_of_gt hNτ_pos
          ext i
          have hCramer : N_τ * d i =
              det3Vec d u₂ n_τ * u₁ i + det3Vec u₁ d n_τ * u₂ i - det3Vec u₁ d u₂ * n_τ i := by
            fin_cases i <;>
              (dsimp [N_τ, det3Vec]; rw [hnτ_coords.1, hnτ_coords.2.1, hnτ_coords.2.2]; ring)
          rw [hdet_d, zero_mul, sub_zero] at hCramer
          change d i = c₁ * u₁ i + c₂ * u₂ i
          dsimp [c₁, c₂]
          calc d i = (N_τ * d i) / N_τ := (mul_div_cancel_left₀ (d i) hN_ne).symm
            _ = (det3Vec d u₂ n_τ * u₁ i + det3Vec u₁ d n_τ * u₂ i) / N_τ := by rw [hCramer]
            _ = (det3Vec d u₂ n_τ / N_τ) * u₁ i + (det3Vec u₁ d n_τ / N_τ) * u₂ i := by ring
        let b_τ : R3 := (1 / 3 : ℝ) • τ.1 + (1 / 3 : ℝ) • τ.2.1 + (1 / 3 : ℝ) • τ.2.2
        let ε : ℝ := 1 / (6 * (|c₁| + |c₂| + 1))
        have hε_pos : 0 < ε := div_pos zero_lt_one (by linarith [abs_nonneg c₁, abs_nonneg c₂])
        have hε_bound : ε * (|c₁| + |c₂|) < 1 / 6 := by
          have hdenom : 0 < |c₁| + |c₂| + 1 := by linarith [abs_nonneg c₁, abs_nonneg c₂]
          have hlt : |c₁| + |c₂| < |c₁| + |c₂| + 1 := by linarith
          calc ε * (|c₁| + |c₂|)
              < ε * (|c₁| + |c₂| + 1) := mul_lt_mul_of_pos_left hlt hε_pos
            _ = 1 / 6 := by
                dsimp [ε]
                have hne : |c₁| + |c₂| + 1 ≠ 0 := ne_of_gt hdenom
                rw [← div_div, div_mul_cancel₀ _ hne]
        have h3hull : ∀ (a₀ a₁ a₂ : ℝ), 0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a₂ → a₀ + a₁ + a₂ = 1 →
            a₀ • τ.1 + a₁ • τ.2.1 + a₂ • τ.2.2 ∈ annTriSet τ := by
          intro a₀ a₁ a₂ ha₀ ha₁ ha₂ hsum
          have hconv := convex_convexHull ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3)
          have hp0 : τ.1 ∈ annTriSet τ := subset_convexHull ℝ _ (by simp)
          have hp1 : τ.2.1 ∈ annTriSet τ := subset_convexHull ℝ _ (by simp)
          have hp2 : τ.2.2 ∈ annTriSet τ := subset_convexHull ℝ _ (by simp)
          rcases eq_or_lt_of_le (add_nonneg ha₁ ha₂) with hz | hp
          · have h1 : a₁ = 0 := by linarith
            have h2 : a₂ = 0 := by linarith
            have h0 : a₀ = 1 := by linarith
            rw [h0, h1, h2]; simpa using hp0
          · have hne : a₁ + a₂ ≠ 0 := ne_of_gt hp
            let z := (a₁ / (a₁ + a₂)) • τ.2.1 + (a₂ / (a₁ + a₂)) • τ.2.2
            have hz_in : z ∈ annTriSet τ :=
              hconv hp1 hp2 (div_nonneg ha₁ (le_of_lt hp)) (div_nonneg ha₂ (le_of_lt hp))
                (by rw [← add_div, div_self hne])
            have heq : a₀ • τ.1 + a₁ • τ.2.1 + a₂ • τ.2.2 = a₀ • τ.1 + (a₁ + a₂) • z := by
              dsimp [z]; rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne]
              abel
            rw [heq]; exact hconv hp0 hz_in ha₀ (le_of_lt hp) (by linarith)
        have hb_in : b_τ ∈ annTriSet τ :=
          h3hull (1 / 3) (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hbd_in : b_τ + ε • d ∈ annTriSet τ := by
          have heq : b_τ + ε • d =
              (1 / 3 - ε * c₁ - ε * c₂) • τ.1 + (1 / 3 + ε * c₁) • τ.2.1 + (1 / 3 + ε * c₂) • τ.2.2 := by
            rw [hd_span]; dsimp [b_τ, u₁, u₂]; module
          rw [heq]
          have hc1_abs : |ε * c₁| ≤ ε * (|c₁| + |c₂|) := by
            rw [abs_mul, abs_of_pos hε_pos]
            exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg c₂]) (le_of_lt hε_pos)
          have hc2_abs : |ε * c₂| ≤ ε * (|c₁| + |c₂|) := by
            rw [abs_mul, abs_of_pos hε_pos]
            exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg c₁]) (le_of_lt hε_pos)
          refine h3hull _ _ _ ?_ ?_ ?_ (by ring)
          · linarith [(abs_le.mp hc1_abs).2, (abs_le.mp hc2_abs).2]
          · linarith [(abs_le.mp hc1_abs).1]
          · linarith [(abs_le.mp hc2_abs).1]
        have hL0_b : max (min (ℓ_A_of t₁ b_τ) (ℓ_B_of t₁ b_τ)) (ℓ_C_of t₁ b_τ) = 0 := by
          have hm : b_τ ∈ annSurfCarrier (trisOf t₁) := ⟨τ, hτ_tris, hb_in⟩
          rw [hCarrier_t1] at hm; exact hm.2
        have hL0_bd : max (min (ℓ_A_of t₁ (b_τ + ε • d)) (ℓ_B_of t₁ (b_τ + ε • d)))
            (ℓ_C_of t₁ (b_τ + ε • d)) = 0 := by
          have hm : b_τ + ε • d ∈ annSurfCarrier (trisOf t₁) := ⟨τ, hτ_tris, hbd_in⟩
          rw [hCarrier_t1] at hm; exact hm.2
        have hd_slope : ∀ ℓ ∈ ([ℓ_C_of t₁, ℓ_A_of t₁, ℓ_B_of t₁] : List (R3 →ᵃ[ℝ] ℝ)),
            ℓ b_τ + (3 / 10) * ε ≤ ℓ (b_τ + ε • d) := by
          intro ℓ hℓ
          obtain ⟨hs_v, hs_T⟩ := hSlopes ℓ hℓ
          have hV0_eq : V0_fin = (Finset.univ : Finset (Fin 4)).filter (fun i => inV0 i = true) := by
            ext i; dsimp only [V0_fin]; simp only [Finset.mem_filter]
          have hV1_eq : V1_fin = (Finset.univ : Finset (Fin 4)).filter (fun j => inV0 j = false) := by
            ext j; dsimp only [V1_fin]; simp only [Finset.mem_filter]
          have hs_T' : 3 / 10 ≤ ℓ.linear ξ_T := by
            dsimp only [ξ_T]; rw [hV0_eq, hV1_eq]; exact hs_T
          have hlin_d : 3 / 10 ≤ ℓ.linear d := by
            dsimp [d]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            nlinarith [hs_v, hs_T', hs₀_nn, h1ms₀_nn]
          rw [hAffAddSmul ℓ b_τ d ε]
          nlinarith
        have hC_ge := hd_slope (ℓ_C_of t₁) (by simp)
        have hA_ge := hd_slope (ℓ_A_of t₁) (by simp)
        have hB_ge := hd_slope (ℓ_B_of t₁) (by simp)
        have hmin_ge : min (ℓ_A_of t₁ b_τ) (ℓ_B_of t₁ b_τ) + (3 / 10) * ε ≤
            min (ℓ_A_of t₁ (b_τ + ε • d)) (ℓ_B_of t₁ (b_τ + ε • d)) := by
          refine le_min ?_ ?_
          · linarith [min_le_left (ℓ_A_of t₁ b_τ) (ℓ_B_of t₁ b_τ)]
          · linarith [min_le_right (ℓ_A_of t₁ b_τ) (ℓ_B_of t₁ b_τ)]
        have hmax_ge : max (min (ℓ_A_of t₁ b_τ) (ℓ_B_of t₁ b_τ)) (ℓ_C_of t₁ b_τ) + (3 / 10) * ε ≤
            max (min (ℓ_A_of t₁ (b_τ + ε • d)) (ℓ_B_of t₁ (b_τ + ε • d)))
              (ℓ_C_of t₁ (b_τ + ε • d)) := by
          rcases max_choice (min (ℓ_A_of t₁ b_τ) (ℓ_B_of t₁ b_τ)) (ℓ_C_of t₁ b_τ) with hm | hm
          · rw [hm]; exact le_trans hmin_ge (le_max_left _ _)
          · rw [hm]; exact le_trans hC_ge (le_max_right _ _)
        rw [hL0_b, hL0_bd] at hmax_ge
        linarith

      have hInner3 : ∀ a b : R3, inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
        intro a b
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        change b 0 * a 0 + b 1 * a 1 + b 2 * a 2 = _
        ring

      let v₁ : R3 := if ξ_v 0 ≠ 0 ∨ ξ_v 1 ≠ 0 then BraidClosure.mkR3 (-ξ_v 1) (ξ_v 0) 0 else BraidClosure.mkR3 1 0 0
      let w_cr : R3 := crossR3 v₁ ξ_v
      have hwcr_coords :
          w_cr 0 = v₁ 1 * ξ_v 2 - v₁ 2 * ξ_v 1 ∧
          w_cr 1 = v₁ 2 * ξ_v 0 - v₁ 0 * ξ_v 2 ∧
          w_cr 2 = v₁ 0 * ξ_v 1 - v₁ 1 * ξ_v 0 := ⟨rfl, rfl, rfl⟩
      let v₂ : R3 := target_sgn • w_cr
      let n₁ : ℝ := v₁ 0 ^ 2 + v₁ 1 ^ 2 + v₁ 2 ^ 2
      let n_ξ : ℝ := ξ_v 0 ^ 2 + ξ_v 1 ^ 2 + ξ_v 2 ^ 2
      let n₂ : ℝ := n₁ * n_ξ

      have hn_ξ_pos : 0 < n_ξ := by
        by_contra hle
        apply hξv_ne
        ext i
        have h0 : ξ_v 0 = 0 := by dsimp [n_ξ] at hle; nlinarith [sq_nonneg (ξ_v 1), sq_nonneg (ξ_v 2)]
        have h1 : ξ_v 1 = 0 := by dsimp [n_ξ] at hle; nlinarith [sq_nonneg (ξ_v 0), sq_nonneg (ξ_v 2)]
        have h2 : ξ_v 2 = 0 := by dsimp [n_ξ] at hle; nlinarith [sq_nonneg (ξ_v 0), sq_nonneg (ξ_v 1)]
        fin_cases i
        · exact h0
        · exact h1
        · exact h2

      have hv₁_props : 0 < n₁ ∧ v₁ 0 * ξ_v 0 + v₁ 1 * ξ_v 1 + v₁ 2 * ξ_v 2 = 0 := by
        by_cases hxy : ξ_v 0 ≠ 0 ∨ ξ_v 1 ≠ 0
        · have hv1_eq : v₁ = BraidClosure.mkR3 (-ξ_v 1) (ξ_v 0) 0 := by simp [v₁, hxy]
          have hc0 : v₁ 0 = -ξ_v 1 := by rw [hv1_eq]; rfl
          have hc1 : v₁ 1 = ξ_v 0 := by rw [hv1_eq]; rfl
          have hc2 : v₁ 2 = 0 := by rw [hv1_eq]; rfl
          refine ⟨?_, by rw [hc0, hc1, hc2]; ring⟩
          dsimp [n₁]; rw [hc0, hc1, hc2]
          rcases hxy with h0 | h1
          · have : 0 < ξ_v 0 ^ 2 := sq_pos_of_ne_zero h0
            nlinarith [sq_nonneg (-ξ_v 1)]
          · have : 0 < (-ξ_v 1) ^ 2 := sq_pos_of_ne_zero (neg_ne_zero.mpr h1)
            nlinarith [sq_nonneg (ξ_v 0)]
        · have hv1_eq : v₁ = BraidClosure.mkR3 1 0 0 := by simp [v₁, hxy]
          have hx0 : ξ_v 0 = 0 := by tauto
          have hc0 : v₁ 0 = 1 := by rw [hv1_eq]; rfl
          have hc1 : v₁ 1 = 0 := by rw [hv1_eq]; rfl
          have hc2 : v₁ 2 = 0 := by rw [hv1_eq]; rfl
          refine ⟨by dsimp [n₁]; rw [hc0, hc1, hc2]; norm_num, by rw [hc0, hc1, hc2, hx0]; ring⟩

      obtain ⟨hn₁_pos, hdp⟩ := hv₁_props
      have hn₂_pos : 0 < n₂ := mul_pos hn₁_pos hn_ξ_pos

      have hv₂_coords :
          v₂ 0 = target_sgn * (v₁ 1 * ξ_v 2 - v₁ 2 * ξ_v 1) ∧
          v₂ 1 = target_sgn * (v₁ 2 * ξ_v 0 - v₁ 0 * ξ_v 2) ∧
          v₂ 2 = target_sgn * (v₁ 0 * ξ_v 1 - v₁ 1 * ξ_v 0) := ⟨rfl, rfl, rfl⟩

      have hv₂_norm_sq : inner ℝ v₂ v₂ = n₂ := by
        rw [hInner3, hv₂_coords.1, hv₂_coords.2.1, hv₂_coords.2.2]
        dsimp [n₂, n₁, n_ξ]
        calc (target_sgn * (v₁ 1 * ξ_v 2 - v₁ 2 * ξ_v 1)) * (target_sgn * (v₁ 1 * ξ_v 2 - v₁ 2 * ξ_v 1)) +
             (target_sgn * (v₁ 2 * ξ_v 0 - v₁ 0 * ξ_v 2)) * (target_sgn * (v₁ 2 * ξ_v 0 - v₁ 0 * ξ_v 2)) +
             (target_sgn * (v₁ 0 * ξ_v 1 - v₁ 1 * ξ_v 0)) * (target_sgn * (v₁ 0 * ξ_v 1 - v₁ 1 * ξ_v 0))
            = target_sgn ^ 2 * ((v₁ 0 ^ 2 + v₁ 1 ^ 2 + v₁ 2 ^ 2) * (ξ_v 0 ^ 2 + ξ_v 1 ^ 2 + ξ_v 2 ^ 2) -
                (v₁ 0 * ξ_v 0 + v₁ 1 * ξ_v 1 + v₁ 2 * ξ_v 2) ^ 2) := by ring
          _ = (v₁ 0 ^ 2 + v₁ 1 ^ 2 + v₁ 2 ^ 2) * (ξ_v 0 ^ 2 + ξ_v 1 ^ 2 + ξ_v 2 ^ 2) := by
              rw [hts_sq, hdp]; ring

      let P_lin : R3 →ₗ[ℝ] (ℝ × ℝ) := {
        toFun := fun u => (inner ℝ v₁ u / n₁, inner ℝ v₂ u / n₂)
        map_add' := fun x y => by ext <;> simp [inner_add_right, add_div]
        map_smul' := fun r x => by ext <;> simp [inner_smul_right, mul_div_assoc]
      }
      let P : R3 → ℝ × ℝ := fun y => P_lin (y - v)
      let A_global : R3 →ᵃ[ℝ] (ℝ × ℝ) := P_lin.toAffineMap + AffineMap.const ℝ R3 (-P_lin v)
      have hP_aff : ∀ y : R3, P y = A_global y := by
        intro y
        change P_lin (y - v) = P_lin y + (-P_lin v)
        rw [map_sub, sub_eq_add_neg]
      have hPv : P v = (0, 0) := by dsimp [P]; rw [sub_self, map_zero]; rfl

      have hRecon : ∀ u : R3,
          u = (P_lin u).1 • v₁ + (P_lin u).2 • v₂ + (inner ℝ ξ_v u / n_ξ) • ξ_v := by
        intro u
        have hn1_ne : n₁ ≠ 0 := ne_of_gt hn₁_pos
        have hnξ_ne : n_ξ ≠ 0 := ne_of_gt hn_ξ_pos
        have hn2_ne : n₂ ≠ 0 := ne_of_gt hn₂_pos
        ext k
        change u k = (inner ℝ v₁ u / n₁) * v₁ k + (inner ℝ v₂ u / n₂) * v₂ k +
          (inner ℝ ξ_v u / n_ξ) * ξ_v k
        have hScaled : n₂ * u k =
            n_ξ * inner ℝ v₁ u * v₁ k + inner ℝ v₂ u * v₂ k + n₁ * inner ℝ ξ_v u * ξ_v k := by
          rw [hInner3 v₁ u, hInner3 v₂ u, hInner3 ξ_v u]
          have hDiff :
              n₂ * u k - (n_ξ * (v₁ 0 * u 0 + v₁ 1 * u 1 + v₁ 2 * u 2) * v₁ k +
                (v₂ 0 * u 0 + v₂ 1 * u 1 + v₂ 2 * u 2) * v₂ k +
                n₁ * (ξ_v 0 * u 0 + ξ_v 1 * u 1 + ξ_v 2 * u 2) * ξ_v k) =
              -(v₁ 0 * ξ_v 0 + v₁ 1 * ξ_v 1 + v₁ 2 * ξ_v 2) *
                ((ξ_v 0 * u 0 + ξ_v 1 * u 1 + ξ_v 2 * u 2) * v₁ k +
                 (v₁ 0 * u 0 + v₁ 1 * u 1 + v₁ 2 * u 2) * ξ_v k -
                 (v₁ 0 * ξ_v 0 + v₁ 1 * ξ_v 1 + v₁ 2 * ξ_v 2) * u k) +
              (1 - target_sgn ^ 2) *
                (((v₁ 1 * ξ_v 2 - v₁ 2 * ξ_v 1) * u 0 +
                  (v₁ 2 * ξ_v 0 - v₁ 0 * ξ_v 2) * u 1 +
                  (v₁ 0 * ξ_v 1 - v₁ 1 * ξ_v 0) * u 2) *
                 w_cr k) := by
            have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> decide
            rcases hk_cases with rfl | rfl | rfl
            · rw [hv₂_coords.1, hv₂_coords.2.1, hv₂_coords.2.2, hwcr_coords.1]
              dsimp [n₂, n₁, n_ξ]; ring
            · rw [hv₂_coords.1, hv₂_coords.2.1, hv₂_coords.2.2, hwcr_coords.2.1]
              dsimp [n₂, n₁, n_ξ]; ring
            · rw [hv₂_coords.1, hv₂_coords.2.1, hv₂_coords.2.2, hwcr_coords.2.2]
              dsimp [n₂, n₁, n_ξ]; ring
          rw [hdp, hts_sq] at hDiff
          linarith
        calc u k = (n₂ * u k) / n₂ := (mul_div_cancel_left₀ (u k) hn2_ne).symm
          _ = (n_ξ * inner ℝ v₁ u * v₁ k + inner ℝ v₂ u * v₂ k + n₁ * inner ℝ ξ_v u * ξ_v k) / n₂ := by
                rw [hScaled]
          _ = ((n_ξ * inner ℝ v₁ u) / (n₁ * n_ξ)) * v₁ k + (inner ℝ v₂ u / n₂) * v₂ k +
              ((n₁ * inner ℝ ξ_v u) / (n₁ * n_ξ)) * ξ_v k := by
                dsimp [n₂]
                rw [add_div, add_div,
                  mul_div_right_comm (n_ξ * inner ℝ v₁ u) (v₁ k),
                  mul_div_right_comm (inner ℝ v₂ u) (v₂ k),
                  mul_div_right_comm (n₁ * inner ℝ ξ_v u) (ξ_v k)]
          _ = (inner ℝ v₁ u / n₁) * v₁ k + (inner ℝ v₂ u / n₂) * v₂ k +
              (inner ℝ ξ_v u / n_ξ) * ξ_v k := by
                have hc1 : (n_ξ * inner ℝ v₁ u) / (n₁ * n_ξ) = inner ℝ v₁ u / n₁ := by
                  rw [mul_comm n₁ n_ξ]
                  exact mul_div_mul_left _ _ hnξ_ne
                have hc3 : (n₁ * inner ℝ ξ_v u) / (n₁ * n_ξ) = inner ℝ ξ_v u / n_ξ :=
                  mul_div_mul_left _ _ hn1_ne
                rw [hc1, hc3]

      have hDetId : ∀ u w : R3,
          det2D (P_lin u) (P_lin w) = (target_sgn * det3Vec u ξ_v w) / n₂ := by
        intro u w
        have hn1_ne : n₁ ≠ 0 := ne_of_gt hn₁_pos
        have hNum : inner ℝ v₁ u * inner ℝ v₂ w - inner ℝ v₂ u * inner ℝ v₁ w =
            n₁ * (target_sgn * det3Vec u ξ_v w) -
            target_sgn * (v₁ 0 * ξ_v 0 + v₁ 1 * ξ_v 1 + v₁ 2 * ξ_v 2) * det3Vec u v₁ w := by
          rw [hInner3 v₁ u, hInner3 v₂ w, hInner3 v₂ u, hInner3 v₁ w,
            hv₂_coords.1, hv₂_coords.2.1, hv₂_coords.2.2]
          dsimp [n₁, det3Vec]; ring
        rw [hdp] at hNum
        have hNum' : inner ℝ v₁ u * inner ℝ v₂ w - inner ℝ v₂ u * inner ℝ v₁ w =
            n₁ * (target_sgn * det3Vec u ξ_v w) := by linarith
        dsimp [det2D, P_lin]
        calc (inner ℝ v₁ u / n₁) * (inner ℝ v₂ w / n₂) - (inner ℝ v₂ u / n₂) * (inner ℝ v₁ w / n₁)
            = (inner ℝ v₁ u * inner ℝ v₂ w - inner ℝ v₂ u * inner ℝ v₁ w) / (n₁ * n₂) := by
                rw [div_mul_div_comm, div_mul_div_comm, mul_comm n₂ n₁, ← sub_div]
          _ = (n₁ * (target_sgn * det3Vec u ξ_v w)) / (n₁ * n₂) := by rw [hNum']
          _ = (target_sgn * det3Vec u ξ_v w) / n₂ := mul_div_mul_left _ _ hn1_ne

      have hPlin_basis : ∀ q : ℝ × ℝ, ∀ s : ℝ,
          P_lin (q.1 • v₁ + q.2 • v₂ + s • ξ_v) = q := by
        intro q s
        have h11 : inner ℝ v₁ v₁ = n₁ := by rw [hInner3]; dsimp [n₁]; ring
        have h12 : inner ℝ v₁ v₂ = 0 := by
          rw [hInner3, hv₂_coords.1, hv₂_coords.2.1, hv₂_coords.2.2]; ring
        have h13 : inner ℝ v₁ ξ_v = 0 := by rw [hInner3]; exact hdp
        have h21 : inner ℝ v₂ v₁ = 0 := by
          rw [hInner3, hv₂_coords.1, hv₂_coords.2.1, hv₂_coords.2.2]; ring
        have h23 : inner ℝ v₂ ξ_v = 0 := by
          rw [hInner3, hv₂_coords.1, hv₂_coords.2.1, hv₂_coords.2.2]; ring
        have hPv1 : P_lin v₁ = (1, 0) := by
          change (inner ℝ v₁ v₁ / n₁, inner ℝ v₂ v₁ / n₂) = (1, 0)
          rw [h11, h21, div_self (ne_of_gt hn₁_pos), zero_div]
        have hPv2 : P_lin v₂ = (0, 1) := by
          change (inner ℝ v₁ v₂ / n₁, inner ℝ v₂ v₂ / n₂) = (0, 1)
          rw [h12, hv₂_norm_sq, zero_div, div_self (ne_of_gt hn₂_pos)]
        have hPξ : P_lin ξ_v = (0, 0) := by
          change (inner ℝ v₁ ξ_v / n₁, inner ℝ v₂ ξ_v / n₂) = (0, 0)
          rw [h13, h23, zero_div, zero_div]
        rw [map_add, map_add, P_lin.map_smul q.1 v₁, P_lin.map_smul q.2 v₂, P_lin.map_smul s ξ_v,
          hPv1, hPv2, hPξ]
        ext <;> simp

      have hTriDetPos : ∀ τ ∈ K_v, 0 < det2D (P τ.2.1 - P τ.1) (P τ.2.2 - P τ.1) := by
        intro τ hτK
        have hd1 : P τ.2.1 - P τ.1 = P_lin (τ.2.1 - τ.1) := by
          dsimp [P]; rw [← map_sub]; congr 1; abel
        have hd2 : P τ.2.2 - P τ.1 = P_lin (τ.2.2 - τ.1) := by
          dsimp [P]; rw [← map_sub]; congr 1; abel
        rw [hd1, hd2, hDetId]
        exact div_pos (hOriTransfer τ hτK) hn₂_pos

      exact ⟨v₁, v₂, n_ξ, P_lin, P, A_global, hn_ξ_pos, hPv, hP_aff, fun _ => rfl,
        hRecon, hPlin_basis, hTriDetPos⟩

    obtain ⟨v₁, v₂, n_ξ, P_lin, P, A_global, hn_ξ_pos, hPv, hP_aff, hP_def,
      hRecon, hPlin_basis, hTriDetPos⟩ := hex_P

    classical
    have hv_not_non : ∀ τ ∈ S, v ∉ ({τ.1, τ.2.1, τ.2.2} : Set R3) → v ∉ annTriSet τ := by
      intro τ hτ hv_not hv_in_τ
      have hv_inter : v ∈ annTriSet t₀ ∩ annTriSet τ := ⟨hv_tri₀, hv_in_τ⟩
      rw [hPre.2.2.2 t₀ ht₀S τ hτ] at hv_inter
      let J : Set R3 := ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) ∩ {τ.1, τ.2.1, τ.2.2}
      have hv_cases : v = t₀.1 ∨ v = t₀.2.1 ∨ v = t₀.2.2 := by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hv_t₀_set
      have hSubPair : ∃ p q : R3,
          ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) = insert v ({p, q} : Set R3) ∧
          J ⊆ ({p, q} : Set R3) := by
        rcases hv_cases with h1 | h2 | h3
        · refine ⟨t₀.2.1, t₀.2.2, by rw [h1], ?_⟩
          rintro x ⟨hx0, hxτ⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx0 ⊢
          rcases hx0 with rfl | hx_rest
          · exact False.elim (hv_not (h1 ▸ hxτ))
          · exact hx_rest
        · refine ⟨t₀.1, t₀.2.2, by rw [h2]; exact Set.insert_comm _ _ _, ?_⟩
          rintro x ⟨hx0, hxτ⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx0 ⊢
          rcases hx0 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact False.elim (hv_not (h2 ▸ hxτ))
          · exact Or.inr rfl
        · refine ⟨t₀.1, t₀.2.1, ?_, ?_⟩
          · rw [h3]
            ext x
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor <;> rintro (rfl | rfl | rfl) <;> simp
          · rintro x ⟨hx0, hxτ⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx0 ⊢
            rcases hx0 with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact False.elim (hv_not (h3 ▸ hxτ))
      rcases hSubPair with ⟨p, q, hset_eq, hJ_sub⟩
      have hv_span : v ∈ affineSpan ℝ ({p, q} : Set R3) :=
        convexHull_subset_affineSpan _ (convexHull_mono hJ_sub hv_inter)
      have hcol : Collinear ℝ (insert v ({p, q} : Set R3)) :=
        collinear_insert_of_mem_affineSpan_pair hv_span
      rw [← hset_eq] at hcol
      exact hPre.2.2.1 t₀ ht₀S hcol

    have hClosed_annTri : ∀ τ : AnnTri3, IsClosed (annTriSet τ) := by
      intro τ
      let f₃ : ℝ × ℝ → R3 := fun p =>
        (1 - p.1) • τ.1 + p.1 • ((1 - p.2) • τ.2.1 + p.2 • τ.2.2)
      have hCont : Continuous f₃ :=
        ((continuous_const.sub continuous_fst).smul continuous_const).add
          (continuous_fst.smul (((continuous_const.sub continuous_snd).smul continuous_const).add
            (continuous_snd.smul continuous_const)))
      have hEq : annTriSet τ = f₃ '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
        refine Set.Subset.antisymm ?_ ?_
        · have hSub3 : annTriSet τ ⊆
              {y : R3 | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧
                w₀ + w₁ + w₂ = 1 ∧ y = w₀ • τ.1 + w₁ • τ.2.1 + w₂ • τ.2.2} := by
            refine convexHull_min ?_ ?_
            · rintro x (rfl | rfl | rfl)
              · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
              · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
              · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
            · rintro x₁ ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsa, rfl⟩
                x₂ ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hsb, rfl⟩ c₁ c₂ hc₁ hc₂ hcs
              refine ⟨c₁ * a₀ + c₂ * b₀, c₁ * a₁ + c₂ * b₁, c₁ * a₂ + c₂ * b₂,
                add_nonneg (mul_nonneg hc₁ ha₀) (mul_nonneg hc₂ hb₀),
                add_nonneg (mul_nonneg hc₁ ha₁) (mul_nonneg hc₂ hb₁),
                add_nonneg (mul_nonneg hc₁ ha₂) (mul_nonneg hc₂ hb₂),
                by calc (c₁ * a₀ + c₂ * b₀) + (c₁ * a₁ + c₂ * b₁) + (c₁ * a₂ + c₂ * b₂)
                      = c₁ * (a₀ + a₁ + a₂) + c₂ * (b₀ + b₁ + b₂) := by ring
                    _ = 1 := by rw [hsa, hsb]; linarith,
                by module⟩
          intro y hy
          rcases hSub3 hy with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
          rcases eq_or_lt_of_le (add_nonneg hw₁ hw₂) with hz | hp
          · have h1 : w₁ = 0 := by linarith
            have h2 : w₂ = 0 := by linarith
            have h0 : w₀ = 1 := by linarith
            refine ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
            dsimp [f₃]; rw [h0, h1, h2]; simp
          · have hne : w₁ + w₂ ≠ 0 := ne_of_gt hp
            refine ⟨(w₁ + w₂, w₂ / (w₁ + w₂)),
              ⟨⟨le_of_lt hp, by linarith⟩,
               ⟨div_nonneg hw₂ (le_of_lt hp), (div_le_one hp).mpr (by linarith)⟩⟩, ?_⟩
            dsimp [f₃]
            have hw₀_eq : 1 - (w₁ + w₂) = w₀ := by linarith
            have h1m : 1 - w₂ / (w₁ + w₂) = w₁ / (w₁ + w₂) := by
              rw [one_sub_div hne]; ring
            rw [hw₀_eq, h1m, smul_add, smul_smul, smul_smul,
              mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne, add_assoc]
        · rintro _ ⟨⟨s₁, s₂⟩, ⟨⟨hs₁0, hs₁1⟩, ⟨hs₂0, hs₂1⟩⟩, rfl⟩
          dsimp [f₃]
          have hconv := convex_convexHull ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3)
          have hp0 : τ.1 ∈ annTriSet τ := subset_convexHull ℝ _ (by simp)
          have hp1 : τ.2.1 ∈ annTriSet τ := subset_convexHull ℝ _ (by simp)
          have hp2 : τ.2.2 ∈ annTriSet τ := subset_convexHull ℝ _ (by simp)
          have hz : (1 - s₂) • τ.2.1 + s₂ • τ.2.2 ∈ annTriSet τ :=
            hconv hp1 hp2 (by linarith) hs₂0 (by ring)
          exact hconv hp0 hz (by linarith) hs₁0 (by ring)
      rw [hEq]
      exact ((isCompact_Icc.prod isCompact_Icc).image hCont).isClosed

    let S_non : Finset AnnTri3 :=
      S.toFinset.filter (fun τ => v ∉ ({τ.1, τ.2.1, τ.2.2} : Set R3))
    let U_non : Set R3 := ⋃ τ ∈ S_non, annTriSet τ
    have hClosed_Unon : IsClosed U_non :=
      S_non.finite_toSet.isClosed_biUnion (fun τ _ => hClosed_annTri τ)
    have hv_notin_Unon : v ∉ U_non := by
      simp only [U_non, Set.mem_iUnion, exists_prop, not_exists, not_and]
      intro τ hτ
      obtain ⟨hτ_S, hv_not⟩ := Finset.mem_filter.mp hτ
      exact hv_not_non τ (List.mem_toFinset.mp hτ_S) hv_not

    let tetCellOf := fun t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n =>
      polyCellSet (tetCell (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2))
    have hClosed_tet : ∀ t₁ ∈ K₁.tets, IsClosed (tetCellOf t₁) := by
      intro t₁ _
      dsimp [tetCellOf, polyCellSet]
      have hEq : {x : R3 | ∀ p ∈ tetCell (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2),
          inner ℝ p.1 x ≤ p.2} =
          ⋂ p ∈ tetCell (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2),
            {x : R3 | inner ℝ p.1 x ≤ p.2} := by
        ext x; simp
      rw [hEq]
      exact isClosed_biInter fun p _ => isClosed_le (continuous_const.inner continuous_id) continuous_const

    let T_non : Finset (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) :=
      K₁.tets.toFinset.filter (fun t₁ => v ∉ tetCellOf t₁)
    let U_tnon : Set R3 := ⋃ t₁ ∈ T_non, tetCellOf t₁
    have hClosed_Utnon : IsClosed U_tnon :=
      T_non.finite_toSet.isClosed_biUnion (fun t₁ ht₁ =>
        hClosed_tet t₁ (List.mem_toFinset.mp (Finset.mem_of_mem_filter t₁ ht₁)))
    have hv_notin_Utnon : v ∉ U_tnon := by
      simp only [U_tnon, Set.mem_iUnion, exists_prop, not_exists, not_and]
      intro t₁ ht₁
      exact (Finset.mem_filter.mp ht₁).2

    obtain ⟨ρ₁, hρ₁_pos, hball_intW⟩ := Metric.isOpen_iff.mp isOpen_interior v hv_int
    obtain ⟨ρ₂, hρ₂_pos, hΨ_near_v⟩ :=
      Metric.continuousWithinAt_iff.mp (hCont_Ψ v hv_W) (1 / 4) (by norm_num)
    obtain ⟨ρ₃, hρ₃_pos, hball_Unon⟩ :=
      Metric.isOpen_iff.mp hClosed_Unon.isOpen_compl v hv_notin_Unon
    obtain ⟨ρ₄, hρ₄_pos, hball_Utnon⟩ :=
      Metric.isOpen_iff.mp hClosed_Utnon.isOpen_compl v hv_notin_Utnon

    let ρ : ℝ := min (min ρ₁ ρ₂) (min ρ₃ ρ₄)
    have hρ_pos : 0 < ρ :=
      lt_min (lt_min hρ₁_pos hρ₂_pos) (lt_min hρ₃_pos hρ₄_pos)
    let B : Set R3 := Metric.ball v ρ
    have hv_B : v ∈ B := Metric.mem_ball_self hρ_pos
    have hB_props : ∀ y ∈ B,
        y ∈ interior W_core ∧ y ∈ W_core ∧ 1 / 4 < Ψ_K y ∧ Ψ_K y < 3 / 4 ∧
        y ∉ U_non ∧ y ∉ U_tnon := by
      intro y hy
      have hd1 : y ∈ Metric.ball v ρ₁ := Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _)) hy
      have hd2 : dist y v < ρ₂ := lt_of_lt_of_le hy (le_trans (min_le_left _ _) (min_le_right _ _))
      have hd3 : y ∈ Metric.ball v ρ₃ := Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hy
      have hd4 : y ∈ Metric.ball v ρ₄ := Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hy
      have hy_int : y ∈ interior W_core := hball_intW hd1
      have hy_W : y ∈ W_core := interior_subset hy_int
      have hΨ_dist : dist (Ψ_K y) (Ψ_K v) < 1 / 4 := hΨ_near_v hy_W hd2
      rw [Real.dist_eq, hΨ_v] at hΨ_dist
      obtain ⟨hlo, hhi⟩ := abs_lt.mp hΨ_dist
      exact ⟨hy_int, hy_W, by linarith, by linarith, hball_Unon hd3, hball_Utnon hd4⟩

    have hBicOnB : ∀ y ∈ B, Ψ_K y = 1 / 2 → y ∈ annSurfCarrier K_v := by
      intro y hyB hΨy
      have hsgn_bic_pos : 0 < sgn * Φ_bic y := by
        by_contra hle
        let γ : ℝ → R3 := fun t => (1 - t) • v + t • y
        have hγ_B : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ B := fun t ht =>
          (convex_ball v ρ) hv_B hyB (by linarith [ht.2]) ht.1 (by ring)
        have hCont_γ : Continuous γ :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        have hMaps_γ : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) {z : R3 | z ∈ W_core ∧ Ψ_K z ≤ 3 / 4} := by
          intro t ht
          obtain ⟨_, hzW, _, hz_hi, _, _⟩ := hB_props (γ t) (hγ_B t ht)
          exact ⟨hzW, le_of_lt hz_hi⟩
        have hCont_fn : ContinuousOn (fun t => sgn * Φ_bic (γ t)) (Set.Icc (0 : ℝ) 1) :=
          continuousOn_const.mul (hCont_bic.comp hCont_γ.continuousOn hMaps_γ)
        have h0_val : sgn * Φ_bic (γ 0) = 1 / 2 := by
          have hγ0 : γ 0 = v := by dsimp [γ]; simp
          rw [hγ0, hv_spec.2.2, ← mul_assoc, hsgn_sq, one_mul]
        have h1_val : sgn * Φ_bic (γ 1) ≤ 0 := by
          have hγ1 : γ 1 = y := by dsimp [γ]; simp
          rw [hγ1]; exact not_lt.mp hle
        obtain ⟨t₀_iv, ht₀_iv, hzero⟩ :=
          intermediate_value_Icc' (a := (0 : ℝ)) (b := 1) zero_le_one hCont_fn
            ⟨h1_val, by rw [h0_val]; norm_num⟩
        have hbic0 : Φ_bic (γ t₀_iv) = 0 := by
          have := congrArg (sgn * ·) hzero
          dsimp at this
          rw [← mul_assoc, hsgn_sq, one_mul, mul_zero] at this
          exact this
        obtain ⟨_, hzW, hz_lo, hz_hi, _, _⟩ := hB_props (γ t₀_iv) (hγ_B t₀_iv ht₀_iv)
        have habs : |Φ_bic (γ t₀_iv)| = Ψ_K (γ t₀_iv) := hAbs_bic (γ t₀_iv) hzW (le_of_lt hz_hi)
        rw [hbic0, abs_zero] at habs
        linarith
      obtain ⟨_, hyW, _, hy_hi, hy_not_Unon, _⟩ := hB_props y hyB
      have habs_y : |Φ_bic y| = Ψ_K y := hAbs_bic y hyW (le_of_lt hy_hi)
      have habs : |sgn * Φ_bic y| = 1 / 2 := by
        rw [abs_mul, hsgn_abs, one_mul, habs_y, hΨy]
      rw [abs_of_pos hsgn_bic_pos] at habs
      have hbic_y : Φ_bic y = sgn * (1 / 2) := by
        calc Φ_bic y = (sgn * sgn) * Φ_bic y := by rw [hsgn_sq, one_mul]
          _ = sgn * (sgn * Φ_bic y) := mul_assoc _ _ _
          _ = sgn * (1 / 2) := by rw [habs]
      have hy_S : y ∈ annSurfCarrier S := by
        change y ∈ annSurfCarrier (List.flatMap trisOf (csus_sls_starTets K₀ V_S₀ sideOfSimp sgn))
        rw [hSys_carrier]
        exact ⟨hyW, le_of_lt hy_hi, hbic_y⟩
      rcases hy_S with ⟨τ, hτS, hy_τ⟩
      by_cases hv_in : v ∈ ({τ.1, τ.2.1, τ.2.2} : Set R3)
      · exact ⟨τ, (hMem_Kv τ).mpr ⟨hτS, hv_in⟩, hy_τ⟩
      · exfalso
        exact hy_not_Unon (Set.mem_biUnion (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hτS, hv_in⟩) hy_τ)

    let T_inc : Finset (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) :=
      K₁.tets.toFinset.filter (fun t₁ => v ∈ tetCellOf t₁)

    have hRayMono : ∀ (z : R3) (S_len : ℝ),
        0 ≤ S_len → z ∈ B → z + S_len • ξ_v ∈ B →
        Ψ_K z + (3 / 10) * S_len ≤ Ψ_K (z + S_len • ξ_v) := by
      intro z S_len hS_nn hz_B hzS_B
      rcases eq_or_lt_of_le hS_nn with rfl | hS_pos
      · simp
      let γ : ℝ → R3 := fun u => z + u • ξ_v
      have hγ_B : ∀ u ∈ Set.Icc 0 S_len, γ u ∈ B := by
        intro u ⟨hu0, huS⟩
        have heq : γ u = (1 - u / S_len) • z + (u / S_len) • (z + S_len • ξ_v) := by
          have hne : S_len ≠ 0 := ne_of_gt hS_pos
          dsimp [γ]
          rw [smul_add, smul_smul, div_mul_cancel₀ _ hne]
          module
        rw [heq]
        have hdiv_nn : 0 ≤ u / S_len := div_nonneg hu0 (le_of_lt hS_pos)
        have hdiv_le1 : u / S_len ≤ 1 := (div_le_one hS_pos).mpr huS
        exact (convex_ball v ρ) hz_B hzS_B (by linarith) hdiv_nn (by ring)
      have hCover_inc : ∀ u ∈ Set.Icc 0 S_len, ∃ t₁ ∈ T_inc, γ u ∈ tetCellOf t₁ := by
        intro u hu
        obtain ⟨_, huW, _, _, _, hu_not_tnon⟩ := hB_props (γ u) (hγ_B u hu)
        have huW' : γ u ∈ compCoreShell V_out O_sub Φ_col r₁ r₂ := huW
        rw [← hK₁_img] at huW'
        rcases huW' with ⟨w, ⟨t₁, ht₁_k1, hw_simp⟩, hw_geom⟩
        have hu_in_t1 : γ u ∈ tetCellOf t₁ := by
          dsimp [tetCellOf]
          rw [(hSys_k1 t₁ ht₁_k1).2.1]
          exact ⟨w, hw_simp, hw_geom⟩
        have hv_in_t1 : v ∈ tetCellOf t₁ := by
          by_contra hnot
          exact hu_not_tnon (Set.mem_biUnion (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht₁_k1, hnot⟩) hu_in_t1)
        exact ⟨t₁, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht₁_k1, hv_in_t1⟩, hu_in_t1⟩
      let g : ℝ → ℝ := fun u => Ψ_K (γ u) - (3 / 10) * u
      have hLocalMono : ∀ t₁ ∈ T_inc, ∀ u₁ ∈ Set.Icc 0 S_len, ∀ u₂ ∈ Set.Icc 0 S_len,
          u₁ ≤ u₂ → γ u₁ ∈ tetCellOf t₁ → γ u₂ ∈ tetCellOf t₁ → g u₁ ≤ g u₂ := by
        intro t₁ ht₁_inc u₁ hu₁ u₂ hu₂ hu12 hγ1 hγ2
        obtain ⟨ht₁_tf, hv_Δ⟩ := Finset.mem_filter.mp ht₁_inc
        have ht₁_k1 : t₁ ∈ K₁.tets := List.mem_toFinset.mp ht₁_tf
        obtain ⟨ht₁_star, hSlopes⟩ := hTetSlopes t₁ ht₁_k1 hv_Δ
        have hΨ_eq := (hSys_star t₁ ht₁_star).2.2.2.2.2.2.2.2.1
        have hΨ1_lt1 : Ψ_K (γ u₁) < 1 := lt_trans (hB_props (γ u₁) (hγ_B u₁ hu₁)).2.2.2.1 (by norm_num)
        have hΨ2_lt1 : Ψ_K (γ u₂) < 1 := lt_trans (hB_props (γ u₂) (hγ_B u₂ hu₂)).2.2.2.1 (by norm_num)
        have h1 : Ψ_K (γ u₁) = max (min (ℓ_A_of t₁ (γ u₁)) (ℓ_B_of t₁ (γ u₁))) (ℓ_C_of t₁ (γ u₁)) + 1 / 2 :=
          (hΨ_eq (γ u₁) hγ1).2 hΨ1_lt1
        have h2 : Ψ_K (γ u₂) = max (min (ℓ_A_of t₁ (γ u₂)) (ℓ_B_of t₁ (γ u₂))) (ℓ_C_of t₁ (γ u₂)) + 1 / 2 :=
          (hΨ_eq (γ u₂) hγ2).2 hΨ2_lt1
        have hstep : γ u₂ = γ u₁ + (u₂ - u₁) • ξ_v := by dsimp [γ]; module
        have hd_nn : 0 ≤ u₂ - u₁ := by linarith
        have hℓ_step : ∀ ℓ ∈ ([ℓ_C_of t₁, ℓ_A_of t₁, ℓ_B_of t₁] : List (R3 →ᵃ[ℝ] ℝ)),
            ℓ (γ u₁) + (3 / 10) * (u₂ - u₁) ≤ ℓ (γ u₂) := by
          intro ℓ hℓ
          have hsl := (hSlopes ℓ hℓ).1
          rw [hstep, hAffAddSmul ℓ (γ u₁) ξ_v (u₂ - u₁)]
          nlinarith
        have hC := hℓ_step (ℓ_C_of t₁) (by simp)
        have hA := hℓ_step (ℓ_A_of t₁) (by simp)
        have hB := hℓ_step (ℓ_B_of t₁) (by simp)
        have hmin : min (ℓ_A_of t₁ (γ u₁)) (ℓ_B_of t₁ (γ u₁)) + (3 / 10) * (u₂ - u₁) ≤
            min (ℓ_A_of t₁ (γ u₂)) (ℓ_B_of t₁ (γ u₂)) :=
          le_min (by linarith [min_le_left (ℓ_A_of t₁ (γ u₁)) (ℓ_B_of t₁ (γ u₁))])
                 (by linarith [min_le_right (ℓ_A_of t₁ (γ u₁)) (ℓ_B_of t₁ (γ u₁))])
        have hLmax : max (min (ℓ_A_of t₁ (γ u₁)) (ℓ_B_of t₁ (γ u₁))) (ℓ_C_of t₁ (γ u₁)) +
            (3 / 10) * (u₂ - u₁) ≤
            max (min (ℓ_A_of t₁ (γ u₂)) (ℓ_B_of t₁ (γ u₂))) (ℓ_C_of t₁ (γ u₂)) := by
          rcases max_choice (min (ℓ_A_of t₁ (γ u₁)) (ℓ_B_of t₁ (γ u₁))) (ℓ_C_of t₁ (γ u₁)) with hm | hm
          · rw [hm]; exact le_trans hmin (le_max_left _ _)
          · rw [hm]; exact le_trans hC (le_max_right _ _)
        dsimp [g]
        rw [h1, h2]
        linarith
      have hCont_γ : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
      have hCont_g : ContinuousOn g (Set.Icc 0 S_len) :=
        (hCont_Ψ.comp hCont_γ.continuousOn (fun u hu => (hB_props (γ u) (hγ_B u hu)).2.1)).sub
          (continuousOn_const.mul continuousOn_id)
      let K_good : Set ℝ := Set.Icc 0 S_len ∩ g ⁻¹' Set.Ici (g 0)
      have hK_closed : IsClosed K_good :=
        hCont_g.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hK_comp : IsCompact K_good :=
        IsCompact.of_isClosed_subset isCompact_Icc hK_closed Set.inter_subset_left
      have h0_K : (0 : ℝ) ∈ K_good := ⟨⟨le_rfl, le_of_lt hS_pos⟩, show g 0 ≤ g 0 from le_rfl⟩
      obtain ⟨u_star, hu_star_K, hu_star_max⟩ :=
        hK_comp.exists_isMaxOn ⟨0, h0_K⟩ continuous_id.continuousOn
      have hu_star_eq : u_star = S_len := by
        rcases lt_or_eq_of_le hu_star_K.1.2 with hlt | heq
        · exfalso
          let T_miss := T_inc.filter (fun t₁ => γ u_star ∉ tetCellOf t₁)
          let V_miss : Set R3 := ⋃ t₁ ∈ T_miss, tetCellOf t₁
          have hV_closed : IsClosed V_miss :=
            T_miss.finite_toSet.isClosed_biUnion (fun t₁ ht₁ =>
              hClosed_tet t₁ (List.mem_toFinset.mp
                (Finset.mem_of_mem_filter t₁ (Finset.mem_of_mem_filter t₁ ht₁))))
          have hu_notin_V : γ u_star ∉ V_miss := by
            simp only [V_miss, Set.mem_iUnion, exists_prop, not_exists, not_and]
            intro t₁ ht₁; exact (Finset.mem_filter.mp ht₁).2
          obtain ⟨ε_m, hε_m_pos, hball_V⟩ :=
            Metric.isOpen_iff.mp hV_closed.isOpen_compl (γ u_star) hu_notin_V
          let δ_u : ℝ := ε_m / (2 * (‖ξ_v‖ + 1))
          have hδu_pos : 0 < δ_u := div_pos hε_m_pos (by linarith [norm_nonneg ξ_v])
          let u' : ℝ := min S_len (u_star + δ_u)
          have hu'_gt : u_star < u' := lt_min hlt (by linarith)
          have hu'_Icc : u' ∈ Set.Icc 0 S_len := ⟨by linarith [hu_star_K.1.1], min_le_left _ _⟩
          have hdist_u' : dist (γ u') (γ u_star) < ε_m := by
            rw [dist_eq_norm]
            have hsub : γ u' - γ u_star = (u' - u_star) • ξ_v := by dsimp [γ]; module
            rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith)]
            have hle_δu : u' - u_star ≤ δ_u := by
              have := min_le_right S_len (u_star + δ_u); linarith
            have hlt_n : ‖ξ_v‖ < ‖ξ_v‖ + 1 := by linarith
            have hne : ‖ξ_v‖ + 1 ≠ 0 := by linarith [norm_nonneg ξ_v]
            calc (u' - u_star) * ‖ξ_v‖
                ≤ δ_u * ‖ξ_v‖ := mul_le_mul_of_nonneg_right hle_δu (norm_nonneg _)
              _ < δ_u * (‖ξ_v‖ + 1) := mul_lt_mul_of_pos_left hlt_n hδu_pos
              _ = ε_m / 2 := by
                  dsimp [δ_u]
                  rw [← div_div, div_mul_cancel₀ _ hne]
              _ < ε_m := by linarith
          have hu'_not_V : γ u' ∉ V_miss := hball_V hdist_u'
          obtain ⟨t₁, ht₁_inc, hγ_u'_in⟩ := hCover_inc u' hu'_Icc
          have hγ_ustar_in : γ u_star ∈ tetCellOf t₁ := by
            by_contra hnot
            exact hu'_not_V (Set.mem_biUnion (Finset.mem_filter.mpr ⟨ht₁_inc, hnot⟩) hγ_u'_in)
          have hle_g : g u_star ≤ g u' :=
            hLocalMono t₁ ht₁_inc u_star hu_star_K.1 u' hu'_Icc (le_of_lt hu'_gt) hγ_ustar_in hγ_u'_in
          have hu'_K : u' ∈ K_good := ⟨hu'_Icc, le_trans hu_star_K.2 hle_g⟩
          have hmax_le : u' ≤ u_star := hu_star_max hu'_K
          linarith
        · exact heq
      have hS_in_K : S_len ∈ K_good := hu_star_eq ▸ hu_star_K
      have hg0_le : g 0 ≤ g S_len := hS_in_K.2
      dsimp [g, γ] at hg0_le
      simp only [zero_smul, add_zero, mul_zero, sub_zero] at hg0_le
      linarith

    let r₀ : ℝ := ρ / 2
    have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
    have hClosedSubBall : Metric.closedBall v r₀ ⊆ B :=
      Metric.closedBall_subset_ball (by dsimp [r₀]; linarith)
    let X_loc : Set R3 := annSurfCarrier K_v ∩ Metric.closedBall v r₀
    have hv_X : v ∈ X_loc := ⟨⟨t₀, ht₀_Kv, hv_tri₀⟩, Metric.mem_closedBall_self (le_of_lt hr₀_pos)⟩

    have hΨ_on_Xloc : ∀ y ∈ X_loc, Ψ_K y = 1 / 2 := by
      rintro y ⟨⟨τ, hτK, hy_τ⟩, _⟩
      have hy_S : y ∈ annSurfCarrier (List.flatMap trisOf (csus_sls_starTets K₀ V_S₀ sideOfSimp sgn)) :=
        ⟨τ, ((hMem_Kv τ).mp hτK).1, hy_τ⟩
      rw [hSys_carrier] at hy_S
      have habs : |Φ_bic y| = Ψ_K y := hAbs_bic y hy_S.1 hy_S.2.1
      rw [← habs, show Φ_bic y = sgn * (1 / 2) from hy_S.2.2, abs_mul, hsgn_abs, one_mul]
      norm_num

    have hInjP : Set.InjOn P X_loc := by
      intro y₁ hy₁ y₂ hy₂ heq
      have hPlin0 : P_lin (y₂ - y₁) = (0, 0) := by
        have hsub : y₂ - y₁ = (y₂ - v) - (y₁ - v) := by abel
        rw [hsub, map_sub, ← hP_def y₂, ← hP_def y₁, heq, sub_self]; rfl
      let s : ℝ := inner ℝ ξ_v (y₂ - y₁) / n_ξ
      have hy_diff : y₂ - y₁ = s • ξ_v := by
        have hr := hRecon (y₂ - y₁)
        rw [hPlin0] at hr
        simpa [s] using hr
      have hy₁_B : y₁ ∈ B := hClosedSubBall hy₁.2
      have hy₂_B : y₂ ∈ B := hClosedSubBall hy₂.2
      have hΨ1 : Ψ_K y₁ = 1 / 2 := hΨ_on_Xloc y₁ hy₁
      have hΨ2 : Ψ_K y₂ = 1 / 2 := hΨ_on_Xloc y₂ hy₂
      rcases le_or_gt 0 s with hs_nn | hs_neg
      · have hy₂_eq : y₂ = y₁ + s • ξ_v := by rw [← hy_diff]; abel
        have hmono := hRayMono y₁ s hs_nn hy₁_B (hy₂_eq ▸ hy₂_B)
        rw [← hy₂_eq, hΨ1, hΨ2] at hmono
        have hs0 : s = 0 := by linarith
        rw [hs0, zero_smul] at hy_diff
        exact (sub_eq_zero.mp hy_diff).symm
      · have hy₁_eq : y₁ = y₂ + (-s) • ξ_v := by rw [neg_smul, ← hy_diff]; abel
        have hmono := hRayMono y₂ (-s) (by linarith) hy₂_B (hy₁_eq ▸ hy₁_B)
        rw [← hy₁_eq, hΨ1, hΨ2] at hmono
        linarith

    let otherVerts : AnnTri3 → R3 × R3 := fun t =>
      if v = t.1 then (t.2.1, t.2.2)
      else if v = t.2.1 then (t.2.2, t.1)
      else (t.1, t.2.1)

    have hOtherProps : ∀ t ∈ K_v,
        ({t.1, t.2.1, t.2.2} : Set R3) = {v, (otherVerts t).1, (otherVerts t).2} ∧
        0 < det2D (P (otherVerts t).1) (P (otherVerts t).2) := by
      intro t htK
      obtain ⟨_, hv_t⟩ := (hMem_Kv t).mp htK
      have hdet := hTriDetPos t htK
      by_cases h1 : v = t.1
      · have ho : otherVerts t = (t.2.1, t.2.2) := by simp only [otherVerts, h1, ↓reduceIte]
        rw [ho]
        dsimp only
        refine ⟨by rw [h1], ?_⟩
        have hp0 : P t.1 = (0, 0) := h1 ▸ hPv
        have heq : det2D (P t.2.1 - P t.1) (P t.2.2 - P t.1) = det2D (P t.2.1) (P t.2.2) := by
          rw [hp0]; dsimp [det2D]; ring
        linarith
      · by_cases h2 : v = t.2.1
        · have ho : otherVerts t = (t.2.2, t.1) := by
            simp only [otherVerts, h1, ↓reduceIte]
            simp only [h2, ↓reduceIte]
          rw [ho]
          dsimp only
          refine ⟨?_, ?_⟩
          · rw [h2]
            ext x
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor <;> rintro (rfl | rfl | rfl) <;> simp
          · have hp0 : P t.2.1 = (0, 0) := h2 ▸ hPv
            have heq : det2D (P t.2.1 - P t.1) (P t.2.2 - P t.1) = det2D (P t.2.2) (P t.1) := by
              rw [hp0]; dsimp [det2D]; ring
            linarith
        · have h3 : v = t.2.2 := by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv_t
            rcases hv_t with h | h | h
            · exact False.elim (h1 h)
            · exact False.elim (h2 h)
            · exact h
          have ho : otherVerts t = (t.1, t.2.1) := by
            simp only [otherVerts, h1, h2, ↓reduceIte]
          rw [ho]
          dsimp only
          refine ⟨?_, ?_⟩
          · rw [h3]
            ext x
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor <;> rintro (rfl | rfl | rfl) <;> simp
          · have hp0 : P t.2.2 = (0, 0) := h3 ▸ hPv
            have heq : det2D (P t.2.1 - P t.1) (P t.2.2 - P t.1) = det2D (P t.1) (P t.2.1) := by
              rw [hp0]; dsimp [det2D]; ring
            linarith

    have hKv_fin_ne : K_v.toFinset.Nonempty :=
      ⟨t₀, List.mem_toFinset.mpr ht₀_Kv⟩
    obtain ⟨t_dmin, htdmin_mem, htdmin_le⟩ :=
      K_v.toFinset.exists_min_image
        (fun t => det2D (P (otherVerts t).1) (P (otherVerts t).2)) hKv_fin_ne
    let d_min : ℝ := det2D (P (otherVerts t_dmin).1) (P (otherVerts t_dmin).2)
    have hdmin_pos : 0 < d_min := (hOtherProps t_dmin (List.mem_toFinset.mp htdmin_mem)).2

    let triCost : AnnTri3 → ℝ := fun t =>
      let a := (otherVerts t).1
      let b := (otherVerts t).2
      (|(P a).1| + |(P a).2| + |(P b).1| + |(P b).2| + 1) * (‖a - v‖ + ‖b - v‖ + 1)
    obtain ⟨t_cmax, htcmax_mem, htcmax_ge⟩ :=
      K_v.toFinset.exists_max_image triCost hKv_fin_ne
    let C_max : ℝ := triCost t_cmax
    have hCmax_pos : 0 < C_max := by
      dsimp [C_max, triCost]
      exact mul_pos
        (by linarith [abs_nonneg (P (otherVerts t_cmax).1).1, abs_nonneg (P (otherVerts t_cmax).1).2,
                      abs_nonneg (P (otherVerts t_cmax).2).1, abs_nonneg (P (otherVerts t_cmax).2).2])
        (by linarith [norm_nonneg ((otherVerts t_cmax).1 - v), norm_nonneg ((otherVerts t_cmax).2 - v)])

    let η : ℝ := r₀ / (2 * (‖ξ_v‖ + 1))
    have hη_pos : 0 < η := div_pos hr₀_pos (by linarith [norm_nonneg ξ_v])
    have hη_norm : η * ‖ξ_v‖ < r₀ / 2 := by
      have hlt : ‖ξ_v‖ < ‖ξ_v‖ + 1 := by linarith
      have hne : ‖ξ_v‖ + 1 ≠ 0 := by linarith [norm_nonneg ξ_v]
      calc η * ‖ξ_v‖ < η * (‖ξ_v‖ + 1) := mul_lt_mul_of_pos_left hlt hη_pos
        _ = r₀ / 2 := by
            dsimp [η]
            rw [← div_div, div_mul_cancel₀ _ hne]

    have hvm_B : v - η • ξ_v ∈ B := by
      apply hClosedSubBall
      rw [Metric.mem_closedBall, dist_eq_norm, show (v - η • ξ_v) - v = -(η • ξ_v) by abel,
        norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hη_pos)]
      linarith
    have hvp_B : v + η • ξ_v ∈ B := by
      apply hClosedSubBall
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg (le_of_lt hη_pos)]
      linarith

    have hΨ_vm : Ψ_K (v - η • ξ_v) ≤ 1 / 2 - (3 / 10) * η := by
      have hm := hRayMono (v - η • ξ_v) η (le_of_lt hη_pos) hvm_B (by simpa using hv_B)
      rw [sub_add_cancel, hΨ_v] at hm
      linarith
    have hΨ_vp : 1 / 2 + (3 / 10) * η ≤ Ψ_K (v + η • ξ_v) := by
      have hm := hRayMono v η (le_of_lt hη_pos) hv_B hvp_B
      rw [hΨ_v] at hm
      linarith

    obtain ⟨r_m, hrm_pos, hCont_vm⟩ :=
      Metric.continuousWithinAt_iff.mp (hCont_Ψ (v - η • ξ_v) (hB_props _ hvm_B).2.1)
        ((3 / 20) * η) (by linarith)
    obtain ⟨r_p, hrp_pos, hCont_vp⟩ :=
      Metric.continuousWithinAt_iff.mp (hCont_Ψ (v + η • ξ_v) (hB_props _ hvp_B).2.1)
        ((3 / 20) * η) (by linarith)

    let δ : ℝ := min
      (min (r₀ / (2 * (‖v₁‖ + ‖v₂‖ + 1))) ((min r_m r_p) / (‖v₁‖ + ‖v₂‖ + 1)))
      ((r₀ * d_min) / (2 * C_max))
    have hδ_pos : 0 < δ :=
      lt_min
        (lt_min
          (div_pos hr₀_pos (by linarith [norm_nonneg v₁, norm_nonneg v₂]))
          (div_pos (lt_min hrm_pos hrp_pos) (by linarith [norm_nonneg v₁, norm_nonneg v₂])))
        (div_pos (mul_pos hr₀_pos hdmin_pos) (by linarith))

    change ∃ (X_loc' : Set R3) (P' : R3 → ℝ × ℝ) (c_kind' : csus_rvf_StdCone2) (δ' : ℝ),
      0 < δ' ∧ v ∈ X_loc' ∧ X_loc' ⊆ annSurfCarrier K_v ∧ P' v = (0, 0) ∧
      Set.InjOn P' X_loc' ∧
      (∀ t ∈ K_v,
        (∃ A : R3 →ᵃ[ℝ] ℝ × ℝ, Set.EqOn P' A (annTriSet t)) ∧
        0 < det2D (P' t.2.1 - P' t.1) (P' t.2.2 - P' t.1) ∧
        ∀ y ∈ annTriSet t, P' y ∈ csus_rvf_openSq2 δ' → y ∈ X_loc') ∧
      csus_rvf_openSq2 δ' ∩ (P' '' X_loc') = csus_rvf_openSq2 δ' ∩ csus_rvf_stdConeSet c_kind'
    refine ⟨X_loc, P, .full, δ, hδ_pos, hv_X, Set.inter_subset_left, hPv, hInjP, ?_, ?_⟩
    · intro t htK
      refine ⟨⟨A_global, fun y _ => hP_aff y⟩, hTriDetPos t htK, ?_⟩
      intro y hy_tri hPy_sq
      refine ⟨⟨t, htK, hy_tri⟩, ?_⟩
      obtain ⟨hset_t, hdet_ab⟩ := hOtherProps t htK
      let a := (otherVerts t).1
      let b := (otherVerts t).2
      change ({t.1, t.2.1, t.2.2} : Set R3) = {v, a, b} at hset_t
      change 0 < det2D (P a) (P b) at hdet_ab
      have hy_comb : ∃ α₀ α β : ℝ, 0 ≤ α₀ ∧ 0 ≤ α ∧ 0 ≤ β ∧ α₀ + α + β = 1 ∧
          y = α₀ • v + α • a + β • b := by
        have hy_h : y ∈ convexHull ℝ ({v, a, b} : Set R3) := by
          unfold annTriSet at hy_tri; rwa [hset_t] at hy_tri
        have hSub3 : convexHull ℝ ({v, a, b} : Set R3) ⊆
            {z : R3 | ∃ α₀ α β : ℝ, 0 ≤ α₀ ∧ 0 ≤ α ∧ 0 ≤ β ∧ α₀ + α + β = 1 ∧
              z = α₀ • v + α • a + β • b} := by
          refine convexHull_min ?_ ?_
          · rintro x (rfl | rfl | rfl)
            · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
            · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
            · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
          · rintro x₁ ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hsc, rfl⟩
              x₂ ⟨d₀, d₁, d₂, hd₀, hd₁, hd₂, hsd, rfl⟩ w₁ w₂ hw₁ hw₂ hw
            refine ⟨w₁ * c₀ + w₂ * d₀, w₁ * c₁ + w₂ * d₁, w₁ * c₂ + w₂ * d₂,
              add_nonneg (mul_nonneg hw₁ hc₀) (mul_nonneg hw₂ hd₀),
              add_nonneg (mul_nonneg hw₁ hc₁) (mul_nonneg hw₂ hd₁),
              add_nonneg (mul_nonneg hw₁ hc₂) (mul_nonneg hw₂ hd₂),
              by calc (w₁ * c₀ + w₂ * d₀) + (w₁ * c₁ + w₂ * d₁) + (w₁ * c₂ + w₂ * d₂)
                    = w₁ * (c₀ + c₁ + c₂) + w₂ * (d₀ + d₁ + d₂) := by ring
                  _ = 1 := by rw [hsc, hsd]; linarith,
              by module⟩
        exact hSub3 hy_h
      rcases hy_comb with ⟨α₀, α, β, _, hα_nn, hβ_nn, hsum1, hy_eq⟩
      have hy_sub_v : y - v = α • (a - v) + β • (b - v) := by
        have hα₀ : α₀ = 1 - α - β := by linarith
        rw [hy_eq, hα₀]; module
      have hPy_eq : P y = α • P a + β • P b := by
        rw [hP_def y, hy_sub_v, map_add, map_smul, map_smul, ← hP_def a, ← hP_def b]
      have hα_cram : α * det2D (P a) (P b) = det2D (P y) (P b) := by
        rw [hPy_eq]; dsimp [det2D]; ring
      have hβ_cram : β * det2D (P a) (P b) = det2D (P a) (P y) := by
        rw [hPy_eq]; dsimp [det2D]; ring
      have hd_ge : d_min ≤ det2D (P a) (P b) := htdmin_le t (List.mem_toFinset.mpr htK)
      have hC_le : triCost t ≤ C_max := htcmax_ge t (List.mem_toFinset.mpr htK)
      have hdet_yb : det2D (P y) (P b) ≤ δ * (|(P b).1| + |(P b).2|) := by
        have h1 : |(P y).1 * (P b).2| ≤ δ * |(P b).2| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (le_of_lt hPy_sq.1) (abs_nonneg _)
        have h2 : |(P y).2 * (P b).1| ≤ δ * |(P b).1| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (le_of_lt hPy_sq.2) (abs_nonneg _)
        dsimp [det2D]
        linarith [le_abs_self ((P y).1 * (P b).2), le_abs_self (-((P y).2 * (P b).1)),
                  abs_neg ((P y).2 * (P b).1)]
      have hdet_ay : det2D (P a) (P y) ≤ δ * (|(P a).1| + |(P a).2|) := by
        have h1 : |(P a).1 * (P y).2| ≤ |(P a).1| * δ := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_of_lt hPy_sq.2) (abs_nonneg _)
        have h2 : |(P a).2 * (P y).1| ≤ |(P a).2| * δ := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_of_lt hPy_sq.1) (abs_nonneg _)
        dsimp [det2D]
        linarith [le_abs_self ((P a).1 * (P y).2), le_abs_self (-((P a).2 * (P y).1)),
                  abs_neg ((P a).2 * (P y).1)]
      have hαβ_dmin : (α + β) * d_min ≤ δ * (|(P a).1| + |(P a).2| + |(P b).1| + |(P b).2| + 1) := by
        calc (α + β) * d_min
            ≤ (α + β) * det2D (P a) (P b) := mul_le_mul_of_nonneg_left hd_ge (add_nonneg hα_nn hβ_nn)
          _ = α * det2D (P a) (P b) + β * det2D (P a) (P b) := add_mul _ _ _
          _ = det2D (P y) (P b) + det2D (P a) (P y) := by rw [hα_cram, hβ_cram]
          _ ≤ δ * (|(P a).1| + |(P a).2| + |(P b).1| + |(P b).2|) := by linarith
          _ ≤ δ * (|(P a).1| + |(P a).2| + |(P b).1| + |(P b).2| + 1) := by
              linarith [le_of_lt hδ_pos]
      rw [Metric.mem_closedBall, dist_eq_norm, hy_sub_v]
      have hnorm_le : ‖α • (a - v) + β • (b - v)‖ ≤ (α + β) * (‖a - v‖ + ‖b - v‖ + 1) := by
        calc ‖α • (a - v) + β • (b - v)‖
            ≤ ‖α • (a - v)‖ + ‖β • (b - v)‖ := norm_add_le _ _
          _ = α * ‖a - v‖ + β * ‖b - v‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hα_nn, Real.norm_of_nonneg hβ_nn]
          _ ≤ α * (‖a - v‖ + ‖b - v‖ + 1) + β * (‖a - v‖ + ‖b - v‖ + 1) :=
              add_le_add
                (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (b - v)]) hα_nn)
                (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (a - v)]) hβ_nn)
          _ = (α + β) * (‖a - v‖ + ‖b - v‖ + 1) := (add_mul _ _ _).symm
      have hmul_dmin : ‖α • (a - v) + β • (b - v)‖ * d_min ≤ (r₀ / 2) * d_min := by
        have hδ_le_C : δ ≤ (r₀ * d_min) / (2 * C_max) := min_le_right _ _
        calc ‖α • (a - v) + β • (b - v)‖ * d_min
            ≤ ((α + β) * (‖a - v‖ + ‖b - v‖ + 1)) * d_min :=
              mul_le_mul_of_nonneg_right hnorm_le (le_of_lt hdmin_pos)
          _ = ((α + β) * d_min) * (‖a - v‖ + ‖b - v‖ + 1) := by ring
          _ ≤ (δ * (|(P a).1| + |(P a).2| + |(P b).1| + |(P b).2| + 1)) * (‖a - v‖ + ‖b - v‖ + 1) :=
              mul_le_mul_of_nonneg_right hαβ_dmin
                (by linarith [norm_nonneg (a - v), norm_nonneg (b - v)])
          _ = δ * triCost t := by dsimp [triCost, a, b]; ring
          _ ≤ δ * C_max := mul_le_mul_of_nonneg_left hC_le (le_of_lt hδ_pos)
          _ ≤ ((r₀ * d_min) / (2 * C_max)) * C_max :=
              mul_le_mul_of_nonneg_right hδ_le_C (le_of_lt hCmax_pos)
          _ = (r₀ / 2) * d_min := by
              have heq_div : (r₀ * d_min) / (2 * C_max) = ((r₀ / 2) * d_min) / C_max := by
                rw [← div_div]; congr 1; ring
              rw [heq_div, div_mul_cancel₀ _ (ne_of_gt hCmax_pos)]
      have hle_half : ‖α • (a - v) + β • (b - v)‖ ≤ r₀ / 2 :=
        le_of_mul_le_mul_right hmul_dmin hdmin_pos
      linarith
    · refine Set.Subset.antisymm ?_ ?_
      · rintro q ⟨hq_sq, _⟩
        exact ⟨hq_sq, Set.mem_univ q⟩
      · rintro q ⟨hq_sq, _⟩
        refine ⟨hq_sq, ?_⟩
        let w_q : R3 := q.1 • v₁ + q.2 • v₂
        let D_v : ℝ := ‖v₁‖ + ‖v₂‖ + 1
        have hDv_pos : 0 < D_v := by dsimp [D_v]; linarith [norm_nonneg v₁, norm_nonneg v₂]
        have hDv_ne : D_v ≠ 0 := ne_of_gt hDv_pos
        have hwq_lt_δD : ‖w_q‖ < δ * D_v := by
          have htri : ‖w_q‖ ≤ |q.1| * ‖v₁‖ + |q.2| * ‖v₂‖ := by
            calc ‖q.1 • v₁ + q.2 • v₂‖ ≤ ‖q.1 • v₁‖ + ‖q.2 • v₂‖ := norm_add_le _ _
              _ = |q.1| * ‖v₁‖ + |q.2| * ‖v₂‖ := by
                  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          have h1 : |q.1| * ‖v₁‖ ≤ δ * ‖v₁‖ :=
            mul_le_mul_of_nonneg_right (le_of_lt hq_sq.1) (norm_nonneg _)
          have h2 : |q.2| * ‖v₂‖ ≤ δ * ‖v₂‖ :=
            mul_le_mul_of_nonneg_right (le_of_lt hq_sq.2) (norm_nonneg _)
          dsimp [D_v]
          linarith
        have hwq_r0 : ‖w_q‖ < r₀ / 2 := by
          have hδ_le : δ ≤ r₀ / (2 * D_v) := le_trans (min_le_left _ _) (min_le_left _ _)
          calc ‖w_q‖ < δ * D_v := hwq_lt_δD
            _ ≤ (r₀ / (2 * D_v)) * D_v := mul_le_mul_of_nonneg_right hδ_le (le_of_lt hDv_pos)
            _ = r₀ / 2 := by rw [← div_div, div_mul_cancel₀ _ hDv_ne]
        have hwq_rmp : ‖w_q‖ < min r_m r_p := by
          have hδ_le : δ ≤ (min r_m r_p) / D_v := le_trans (min_le_left _ _) (min_le_right _ _)
          calc ‖w_q‖ < δ * D_v := hwq_lt_δD
            _ ≤ ((min r_m r_p) / D_v) * D_v := mul_le_mul_of_nonneg_right hδ_le (le_of_lt hDv_pos)
            _ = min r_m r_p := div_mul_cancel₀ _ hDv_ne
        let γ_q : ℝ → R3 := fun s => v + w_q + s • ξ_v
        have hγq_cb : ∀ s ∈ Set.Icc (-η) η, γ_q s ∈ Metric.closedBall v r₀ := by
          intro s hs
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hsub : γ_q s - v = w_q + s • ξ_v := by dsimp [γ_q]; abel
          rw [hsub]
          have hs_abs : |s| ≤ η := abs_le.mpr hs
          have hs_norm : ‖s • ξ_v‖ ≤ r₀ / 2 := by
            rw [norm_smul, Real.norm_eq_abs]
            exact le_trans (mul_le_mul_of_nonneg_right hs_abs (norm_nonneg _)) (le_of_lt hη_norm)
          linarith [norm_add_le w_q (s • ξ_v)]
        have hγq_W : ∀ s ∈ Set.Icc (-η) η, γ_q s ∈ W_core :=
          fun s hs => (hB_props _ (hClosedSubBall (hγq_cb s hs))).2.1
        have hCont_γq : Continuous γ_q :=
          continuous_const.add (continuous_id.smul continuous_const)
        have hCont_Ψq : ContinuousOn (fun s => Ψ_K (γ_q s)) (Set.Icc (-η) η) :=
          hCont_Ψ.comp hCont_γq.continuousOn hγq_W
        have hΨ_lo : Ψ_K (γ_q (-η)) ≤ 1 / 2 := by
          have hdist : dist (γ_q (-η)) (v - η • ξ_v) < r_m := by
            rw [dist_eq_norm]
            have hsub : γ_q (-η) - (v - η • ξ_v) = w_q := by dsimp [γ_q]; module
            rw [hsub]
            exact lt_of_lt_of_le hwq_rmp (min_le_left _ _)
          have hnear := hCont_vm (hγq_W (-η) ⟨le_rfl, by linarith⟩) hdist
          rw [Real.dist_eq] at hnear
          linarith [(abs_lt.mp hnear).2, hΨ_vm]
        have hΨ_hi : 1 / 2 ≤ Ψ_K (γ_q η) := by
          have hdist : dist (γ_q η) (v + η • ξ_v) < r_p := by
            rw [dist_eq_norm]
            have hsub : γ_q η - (v + η • ξ_v) = w_q := by dsimp [γ_q]; module
            rw [hsub]
            exact lt_of_lt_of_le hwq_rmp (min_le_right _ _)
          have hnear := hCont_vp (hγq_W η ⟨by linarith, le_rfl⟩) hdist
          rw [Real.dist_eq] at hnear
          linarith [(abs_lt.mp hnear).1, hΨ_vp]
        obtain ⟨s₀, hs₀_Icc, hΨ_s₀⟩ :=
          intermediate_value_Icc (by linarith : -η ≤ η) hCont_Ψq ⟨hΨ_lo, hΨ_hi⟩
        have hy_cb : γ_q s₀ ∈ Metric.closedBall v r₀ := hγq_cb s₀ hs₀_Icc
        have hy_Kv : γ_q s₀ ∈ annSurfCarrier K_v :=
          hBicOnB (γ_q s₀) (hClosedSubBall hy_cb) hΨ_s₀
        refine ⟨γ_q s₀, ⟨hy_Kv, hy_cb⟩, ?_⟩
        rw [hP_def (γ_q s₀)]
        dsimp [γ_q, w_q]
        have hsub : v + (q.1 • v₁ + q.2 • v₂) + s₀ • ξ_v - v =
            q.1 • v₁ + q.2 • v₂ + s₀ • ξ_v := by abel
        rw [hsub]
        exact hPlin_basis q s₀

  have hS5 :
      (∀ c : ℝ, c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
        (∀ r₁ r₂ : ℝ, 1 / 4 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ 1 / 2 →
          {u : R3 | u ∈ plTorusShell r₁ r₂ ∧ 0 ≤ u 0 ∧ u 1 = c} = planarFrame c r₁ r₂ ∧
          ∀ u ∈ planarFrame c r₁ r₂, plTorusDist u = max (|u 0 - 2|) (|u 2|)) ∧
        (∀ r : ℝ, 1 / 4 ≤ r → r ≤ 1 / 2 →
          {u : R3 | u ∈ plTorusBdry r ∧ 0 ≤ u 0 ∧ u 1 = c} = planarFrameBdry c r)) →
      ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
        (c δ_col r₁ r₁' r₂' r₂ R_box η₀ sgn : ℝ) (cells_βin cells_βout : List PolyCell3)
        (K : List AnnTri3) (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
        (K_fcore : List AnnTri3) (sideOfSimp : Finset (Fin K₀.n) → ℝ)
        (cells_core cells_MK : List PolyCell3)
        (ℓ_C_of ℓ_A_of ℓ_B_of :
          (Fin (sdCombMan K₀).n × Fin (sdCombMan K₀).n ×
            Fin (sdCombMan K₀).n × Fin (sdCombMan K₀).n) → (R3 →ᵃ[ℝ] ℝ))
        (trisOf :
          (Fin (sdCombMan K₀).n × Fin (sdCombMan K₀).n ×
            Fin (sdCombMan K₀).n × Fin (sdCombMan K₀).n) → List AnnTri3),
        (σ_ori = 1 ∨ σ_ori = -1) →
        (sgn = 1 ∨ sgn = -1) →
        ContinuousOn β_out (plTorusShell (7 / 16) (1 / 2)) →
        Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub) →
        ContinuousOn β_in (plTorusShell (1 / 4) (5 / 16)) →
        Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub) →
        Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)) →
        (∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u) →
        (∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v) →
        c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
        0 < δ_col →
        δ_col ≤ 1 / 256 →
        39 / 128 < r₁ →
        r₁ < r₁' →
        r₁' < 39 / 128 + δ_col →
        57 / 128 - δ_col < r₂' →
        r₂' < r₂ →
        r₂ < 57 / 128 →
        csus_IsDerivedCoreBase V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ K
          R_box η₀ cells_βin cells_βout K₀ V_S₀ K_fcore sideOfSimp →
        csus_IsBlendProps V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ η₀ K
          K₀ V_S₀ sideOfSimp cells_core cells_MK →
        (let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
         let S := (csus_sls_starTets K₀ V_S₀ sideOfSimp sgn).flatMap trisOf
         interior W_core = {y : R3 | y ∈ W_core ∧ r₁ < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₂} →
         csus_sls_IsStarSliceSystem V_out O_sub σ_ori Φ_col c δ_col r₁ r₁' r₂' r₂ η₀ sgn
           K₀ V_S₀ sideOfSimp ℓ_C_of ℓ_A_of ℓ_B_of trisOf →
         csus_sls_IsPreSurf S →
         ∀ v ∈ annSurfVerts S, v ∉ interior W_core → csus_rvf_HasLocalPlanarChart S v) := by
    clear hConeSpec hFanAssembly hS4
    intro hFrame V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀ sgn
      cells_βin cells_βout K K₀ V_S₀ K_fcore sideOfSimp cells_core cells_MK ℓ_C_of ℓ_A_of ℓ_B_of trisOf
      hσ_ori hsgn hCont_βout hMaps_βout hCont_βin hMaps_βin hMaps_Φcol hInv_βout hInv_βin
      hc_Ioo hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hBase hBlend W_core S hInt_Wcore hSys hPre v hv_verts hv_nint
    let K₁ := sdCombMan K₀
    let starTets := csus_sls_starTets K₀ V_S₀ sideOfSimp sgn
    let Ψ_K := csus_psiFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀
    let Φ_bic := csus_bicFn Φ_col c r₁' r₂' δ_col η₀ K₀ V_S₀ sideOfSimp
    let K_v : List AnnTri3 :=
      S.filter (fun t => @decide (v ∈ ({t.1, t.2.1, t.2.2} : Set R3)) (Classical.propDecidable _))
    have hMem_Kv : ∀ t : AnnTri3, t ∈ K_v ↔ t ∈ S ∧ v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
      intro t
      simp only [K_v, List.mem_filter, decide_eq_true_eq]

    have hex_t₀ : ∃ t₀ ∈ S, v ∈ ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) := by
      unfold annSurfVerts at hv_verts
      rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap] at hv_verts
      rcases hv_verts with ⟨t₀, ht₀S, ht₀v⟩
      refine ⟨t₀, ht₀S, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht₀v
      simpa using ht₀v
    obtain ⟨t₀, ht₀S, hv_t₀_set⟩ := hex_t₀
    have ht₀_Kv : t₀ ∈ K_v := (hMem_Kv t₀).mpr ⟨ht₀S, hv_t₀_set⟩
    have hv_tri₀ : v ∈ annTriSet t₀ := subset_convexHull ℝ _ hv_t₀_set
    have hv_S : v ∈ annSurfCarrier S := ⟨t₀, ht₀S, hv_tri₀⟩

    let r_a := csus_rA r₁' δ_col
    let r_b := csus_rB r₁' δ_col
    let r_c := csus_rC r₂' δ_col
    let r_d := csus_rD r₂' δ_col
    have hr_chain :
        1 / 4 < r₁ ∧ r₁ < r_a ∧ r_a < r_b ∧ r_b < 5 / 16 ∧
        7 / 16 < r_c ∧ r_c < r_d ∧ r_d < r₂ ∧ r₂ < 1 / 2 := by
      dsimp [r_a, r_b, r_c, r_d, csus_rA, csus_rB, csus_rC, csus_rD]
      refine ⟨by linarith, by linarith, by linarith, by linarith,
              by linarith, by linarith, by linarith, by linarith⟩

    obtain ⟨hSys_k1, hSys_star, _, hSys_carrier, _, _, hSys_L8⟩ := hSys
    obtain ⟨_, _, _, _, hc_s_all, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, hBase_34, hBase_inv, _, _⟩ := hBase
    obtain ⟨_, _, _, _, _, _, _, _, hBlend_9, _⟩ := hBlend
    have hc_s_Ioo : c + sgn * η₀ ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) :=
      hc_s_all sgn hsgn
    let c_s : ℝ := c + sgn * η₀
    obtain ⟨hFrame_shell, hFrame_bdry⟩ := hFrame c_s hc_s_Ioo

    have hBase_tetAff : ∀ t₁ ∈ K₁.tets,
        let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
        ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_col A (polyCellSet (tetCell T)) :=
      fun t₁ ht₁ => (hBase_34 t₁ ht₁).1
    have hBlend_col : ∀ y ∈ W_core,
        (plTorusDist (Φ_col y) ≤ r_a ∨ r_d ≤ plTorusDist (Φ_col y)) →
        (Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = sgn * (1 / 2) ↔
          0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 1 = c_s) :=
      fun y hy hrad => (hBlend_9 y hy hrad).2 sgn hsgn

    have hv_spec : v ∈ W_core ∧ Ψ_K v ≤ 3 / 4 ∧ Φ_bic v = sgn * (1 / 2) := by
      change v ∈ {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = sgn * (1 / 2)}
      rwa [← hSys_carrier]
    have hv_W : v ∈ W_core := hv_spec.1
    have hv_r_dich : plTorusDist (Φ_col v) = r₁ ∨ plTorusDist (Φ_col v) = r₂ := by
      have hnot_open : ¬ (r₁ < plTorusDist (Φ_col v) ∧ plTorusDist (Φ_col v) < r₂) := by
        intro hopen
        apply hv_nint
        rw [hInt_Wcore]
        exact ⟨hv_W, hopen⟩
      have hr_lo : r₁ ≤ plTorusDist (Φ_col v) := hv_W.2.1
      have hr_hi : plTorusDist (Φ_col v) ≤ r₂ := hv_W.2.2
      rcases eq_or_lt_of_le hr_lo with heq1 | hlt1
      · exact Or.inl heq1.symm
      · rcases eq_or_lt_of_le hr_hi with heq2 | hlt2
        · exact Or.inr heq2
        · exact False.elim (hnot_open ⟨hlt1, hlt2⟩)

    have hv_not_non : ∀ τ ∈ S, v ∉ ({τ.1, τ.2.1, τ.2.2} : Set R3) → v ∉ annTriSet τ := by
      intro τ hτ hv_not hv_in_τ
      have hv_inter : v ∈ annTriSet t₀ ∩ annTriSet τ := ⟨hv_tri₀, hv_in_τ⟩
      rw [hPre.2.2.2 t₀ ht₀S τ hτ] at hv_inter
      let J : Set R3 := ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) ∩ {τ.1, τ.2.1, τ.2.2}
      have hv_cases : v = t₀.1 ∨ v = t₀.2.1 ∨ v = t₀.2.2 := by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hv_t₀_set
      have hSubPair : ∃ p q : R3,
          ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) = insert v ({p, q} : Set R3) ∧
          J ⊆ ({p, q} : Set R3) := by
        rcases hv_cases with h1 | h2 | h3
        · refine ⟨t₀.2.1, t₀.2.2, by rw [h1], ?_⟩
          rintro x ⟨hx0, hxτ⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx0 ⊢
          rcases hx0 with rfl | hx_rest
          · exact False.elim (hv_not (h1 ▸ hxτ))
          · exact hx_rest
        · refine ⟨t₀.1, t₀.2.2, ?_, ?_⟩
          · ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h2]; tauto
          · rintro x ⟨hx0, hxτ⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx0 ⊢
            rcases hx0 with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact False.elim (hv_not (h2 ▸ hxτ))
            · exact Or.inr rfl
        · refine ⟨t₀.1, t₀.2.1, ?_, ?_⟩
          · ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h3]; tauto
          · rintro x ⟨hx0, hxτ⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx0 ⊢
            rcases hx0 with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact False.elim (hv_not (h3 ▸ hxτ))
      rcases hSubPair with ⟨p, q, hset_eq, hJ_sub⟩
      have hv_hull : v ∈ convexHull ℝ ({p, q} : Set R3) := convexHull_mono hJ_sub hv_inter
      have hv_span : v ∈ affineSpan ℝ ({p, q} : Set R3) :=
        convexHull_subset_affineSpan ({p, q} : Set R3) hv_hull
      have hcol : Collinear ℝ (insert v ({p, q} : Set R3)) :=
        collinear_insert_of_mem_affineSpan_pair hv_span
      rw [← hset_eq] at hcol
      exact hPre.2.2.1 t₀ ht₀S hcol

    classical
    have hClosed_annTri : ∀ τ : AnnTri3, IsClosed (annTriSet τ) := by
      intro τ
      let f₃ : ℝ × ℝ → R3 := fun p =>
        (1 - p.1) • τ.1 + p.1 • ((1 - p.2) • τ.2.1 + p.2 • τ.2.2)
      have hCont : Continuous f₃ :=
        ((continuous_const.sub continuous_fst).smul continuous_const).add
          (continuous_fst.smul (((continuous_const.sub continuous_snd).smul continuous_const).add
            (continuous_snd.smul continuous_const)))
      have hEq : annTriSet τ = f₃ '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
        refine Set.Subset.antisymm ?_ ?_
        · have hSub3 : annTriSet τ ⊆
              {y : R3 | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧
                w₀ + w₁ + w₂ = 1 ∧ y = w₀ • τ.1 + w₁ • τ.2.1 + w₂ • τ.2.2} := by
            refine convexHull_min ?_ ?_
            · rintro x (rfl | rfl | rfl)
              · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
              · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
              · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
            · rintro x₁ ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsa, rfl⟩
                x₂ ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hsb, rfl⟩ c₁ c₂ hc₁ hc₂ hcs
              refine ⟨c₁ * a₀ + c₂ * b₀, c₁ * a₁ + c₂ * b₁, c₁ * a₂ + c₂ * b₂,
                add_nonneg (mul_nonneg hc₁ ha₀) (mul_nonneg hc₂ hb₀),
                add_nonneg (mul_nonneg hc₁ ha₁) (mul_nonneg hc₂ hb₁),
                add_nonneg (mul_nonneg hc₁ ha₂) (mul_nonneg hc₂ hb₂),
                by calc (c₁ * a₀ + c₂ * b₀) + (c₁ * a₁ + c₂ * b₁) + (c₁ * a₂ + c₂ * b₂)
                      = c₁ * (a₀ + a₁ + a₂) + c₂ * (b₀ + b₁ + b₂) := by ring
                    _ = 1 := by rw [hsa, hsb]; linarith,
                by module⟩
          intro y hy
          rcases hSub3 hy with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
          rcases eq_or_lt_of_le (add_nonneg hw₁ hw₂) with hz | hp
          · have h1 : w₁ = 0 := by linarith
            have h2 : w₂ = 0 := by linarith
            have h0 : w₀ = 1 := by linarith
            refine ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
            dsimp [f₃]; rw [h0, h1, h2]; simp
          · have hne : w₁ + w₂ ≠ 0 := ne_of_gt hp
            refine ⟨(w₁ + w₂, w₂ / (w₁ + w₂)),
              ⟨⟨le_of_lt hp, by linarith⟩,
               ⟨div_nonneg hw₂ (le_of_lt hp), (div_le_one hp).mpr (by linarith)⟩⟩, ?_⟩
            dsimp [f₃]
            have hw₀_eq : 1 - (w₁ + w₂) = w₀ := by linarith
            have h1m : 1 - w₂ / (w₁ + w₂) = w₁ / (w₁ + w₂) := by
              rw [one_sub_div hne]; ring
            rw [hw₀_eq, h1m, smul_add, smul_smul, smul_smul,
              mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne, add_assoc]
        · rintro _ ⟨⟨s₁, s₂⟩, ⟨⟨hs₁0, hs₁1⟩, ⟨hs₂0, hs₂1⟩⟩, rfl⟩
          dsimp [f₃]
          have hconv := convex_convexHull ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3)
          have hp0 : τ.1 ∈ annTriSet τ := subset_convexHull ℝ _ (by simp)
          have hp1 : τ.2.1 ∈ annTriSet τ := subset_convexHull ℝ _ (by simp)
          have hp2 : τ.2.2 ∈ annTriSet τ := subset_convexHull ℝ _ (by simp)
          have hz : (1 - s₂) • τ.2.1 + s₂ • τ.2.2 ∈ annTriSet τ :=
            hconv hp1 hp2 (by linarith) hs₂0 (by ring)
          exact hconv hp0 hz (by linarith) hs₁0 (by ring)
      rw [hEq]
      exact ((isCompact_Icc.prod isCompact_Icc).image hCont).isClosed

    let S_non : Finset AnnTri3 :=
      S.toFinset.filter (fun τ => v ∉ ({τ.1, τ.2.1, τ.2.2} : Set R3))
    let U_non : Set R3 := ⋃ τ ∈ S_non, annTriSet τ
    have hClosed_Unon : IsClosed U_non :=
      S_non.finite_toSet.isClosed_biUnion (fun τ _ => hClosed_annTri τ)
    have hv_notin_Unon : v ∉ U_non := by
      simp only [U_non, Set.mem_iUnion, exists_prop, not_exists, not_and]
      intro τ hτ
      obtain ⟨hτ_S, hv_not⟩ := Finset.mem_filter.mp hτ
      exact hv_not_non τ (List.mem_toFinset.mp hτ_S) hv_not
    have hCarrier_minus_Unon : ∀ y ∈ annSurfCarrier S, y ∉ U_non → y ∈ annSurfCarrier K_v := by
      rintro y ⟨τ, hτS, hy_τ⟩ hy_not
      by_cases hv_in : v ∈ ({τ.1, τ.2.1, τ.2.2} : Set R3)
      · exact ⟨τ, (hMem_Kv τ).mpr ⟨hτS, hv_in⟩, hy_τ⟩
      · exfalso
        apply hy_not
        exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hτS, hv_in⟩) hy_τ

    have hMkR3_eq : ∀ u : R3, BraidClosure.mkR3 (u 0) (u 1) (u 2) = u := by
      intro u
      ext i
      fin_cases i <;> rfl

    let u_star : R3 := Φ_col v
    let a_0 : ℝ := u_star 0 - 2
    let a_2 : ℝ := u_star 2
    let P_raw : R3 → ℝ × ℝ := fun y => ((Φ_col y) 0 - u_star 0, (Φ_col y) 2 - u_star 2)
    let X_loc : Set R3 := annSurfCarrier K_v
    have hv_X : v ∈ X_loc := ⟨t₀, ht₀_Kv, hv_tri₀⟩
    have hPraw_v : P_raw v = (0, 0) := by dsimp [P_raw, u_star]; ext <;> ring

    let π₀₂ : R3 →ₗ[ℝ] (ℝ × ℝ) := {
      toFun := fun x => (x 0, x 2)
      map_add' := fun x y => by ext <;> rfl
      map_smul' := fun r x => by ext <;> rfl
    }
    have hTri_aff_raw : ∀ t ∈ S, ∃ A₀ : R3 →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn P_raw A₀ (annTriSet t) := by
      intro t htS
      change t ∈ starTets.flatMap trisOf at htS
      rw [List.mem_flatMap] at htS
      rcases htS with ⟨t₁, ht₁_star, ht_tris⟩
      have ht₁_k1 : t₁ ∈ K₁.tets := (List.mem_filter.mp ht₁_star).1
      let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
      let Δ_T : Set R3 := polyCellSet (tetCell T)
      have hΔ_hull : Δ_T = convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) :=
        (hSys_k1 t₁ ht₁_k1).1
      have hΔ_conv : Convex ℝ Δ_T := hΔ_hull ▸ convex_convexHull ℝ _
      have hτ_in := (hSys_star t₁ ht₁_star).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht_tris
      have hsub_Δ : annTriSet t ⊆ Δ_T := by
        refine convexHull_min ?_ hΔ_conv
        rintro x (rfl | rfl | rfl)
        · exact interior_subset hτ_in.1
        · exact hτ_in.2.1
        · exact hτ_in.2.2.1
      obtain ⟨A₃, hEqA₃⟩ := hBase_tetAff t₁ ht₁_k1
      let L₀ : R3 →ₗ[ℝ] (ℝ × ℝ) := π₀₂.comp A₃.linear
      let c₀ : ℝ × ℝ := π₀₂ (A₃ 0) - (u_star 0, u_star 2)
      refine ⟨L₀.toAffineMap + AffineMap.const ℝ R3 c₀, ?_⟩
      intro y hy
      have hΦy : Φ_col y = A₃ y := hEqA₃ (hsub_Δ hy)
      have hA₃y : A₃ y = A₃.linear y + A₃ 0 := by
        simpa using A₃.map_vadd (0 : R3) y
      change ((Φ_col y) 0 - u_star 0, (Φ_col y) 2 - u_star 2) = L₀ y + c₀
      rw [hΦy, hA₃y]
      dsimp [L₀, c₀, π₀₂]
      ext <;> simp <;> ring

    let mkDiag (s₁ s₂ : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := {
      toFun := fun q => (s₁ * q.1, s₂ * q.2)
      map_add' := fun p q => by ext <;> dsimp <;> ring
      map_smul' := fun r q => by ext <;> dsimp <;> ring
    }
    let mkSwap (s₁ s₂ : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := {
      toFun := fun q => (s₁ * q.2, s₂ * q.1)
      map_add' := fun p q => by ext <;> dsimp <;> ring
      map_smul' := fun r q => by ext <;> dsimp <;> ring
    }

    have hFinishChart : ∀ (L L_inv : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
        (c_kind : csus_rvf_StdCone2) (δ : ℝ),
        0 < δ →
        Set.InjOn P_raw X_loc →
        (∀ t ∈ K_v, 0 < det2D (P_raw t.2.1 - P_raw t.1) (P_raw t.2.2 - P_raw t.1)) →
        (∀ q : ℝ × ℝ, L_inv (L q) = q) →
        (∀ p : ℝ × ℝ, L (L_inv p) = p) →
        (∀ u w : ℝ × ℝ, det2D (L u) (L w) = det2D u w) →
        (∀ q : ℝ × ℝ, L q ∈ csus_rvf_openSq2 δ ↔ q ∈ csus_rvf_openSq2 δ) →
        (∀ q ∈ csus_rvf_openSq2 δ, q ∈ P_raw '' X_loc ↔ L q ∈ csus_rvf_stdConeSet c_kind) →
        csus_rvf_HasLocalPlanarChart S v := by
      intro L L_inv c_kind δ hδ_pos hInj_raw hDet_raw hLeft hRight hDetL hSqL hEquiv
      let P : R3 → ℝ × ℝ := fun y => L (P_raw y)
      change ∃ (X_loc' : Set R3) (P' : R3 → ℝ × ℝ) (c_kind' : csus_rvf_StdCone2) (δ' : ℝ),
        0 < δ' ∧ v ∈ X_loc' ∧ X_loc' ⊆ annSurfCarrier K_v ∧ P' v = (0, 0) ∧
        Set.InjOn P' X_loc' ∧
        (∀ t ∈ K_v,
          (∃ A : R3 →ᵃ[ℝ] ℝ × ℝ, Set.EqOn P' A (annTriSet t)) ∧
          0 < det2D (P' t.2.1 - P' t.1) (P' t.2.2 - P' t.1) ∧
          ∀ y ∈ annTriSet t, P' y ∈ csus_rvf_openSq2 δ' → y ∈ X_loc') ∧
        csus_rvf_openSq2 δ' ∩ (P' '' X_loc') = csus_rvf_openSq2 δ' ∩ csus_rvf_stdConeSet c_kind'
      refine ⟨X_loc, P, c_kind, δ, hδ_pos, hv_X, Set.Subset.rfl, ?_, ?_, ?_, ?_⟩
      · dsimp [P]; rw [hPraw_v]; exact L.map_zero
      · intro y₁ hy₁ y₂ hy₂ heq
        apply hInj_raw hy₁ hy₂
        have := congrArg L_inv heq
        simpa only [P, hLeft] using this
      · intro t htK
        obtain ⟨A₀, hEqA₀⟩ := hTri_aff_raw t ((hMem_Kv t).mp htK).1
        refine ⟨⟨L.toAffineMap.comp A₀, fun y hy => by
            change L (P_raw y) = L (A₀ y); rw [hEqA₀ hy]⟩, ?_, fun y hy _ => ⟨t, htK, hy⟩⟩
        have hd1 : P t.2.1 - P t.1 = L (P_raw t.2.1 - P_raw t.1) := (L.map_sub _ _).symm
        have hd2 : P t.2.2 - P t.1 = L (P_raw t.2.2 - P_raw t.1) := (L.map_sub _ _).symm
        rw [hd1, hd2, hDetL]
        exact hDet_raw t htK
      · refine Set.Subset.antisymm ?_ ?_
        · rintro p ⟨hp_sq, y, hyX, rfl⟩
          have hq_sq : P_raw y ∈ csus_rvf_openSq2 δ := (hSqL (P_raw y)).mp hp_sq
          exact ⟨hp_sq, (hEquiv (P_raw y) hq_sq).mp ⟨y, hyX, rfl⟩⟩
        · rintro p ⟨hp_sq, hp_std⟩
          let q := L_inv p
          have hLq : L q = p := hRight p
          have hq_sq : q ∈ csus_rvf_openSq2 δ := (hSqL q).mp (hLq.symm ▸ hp_sq)
          have hq_img : q ∈ P_raw '' X_loc := (hEquiv q hq_sq).mpr (hLq.symm ▸ hp_std)
          rcases hq_img with ⟨y, hyX, hPy⟩
          exact ⟨hp_sq, y, hyX, by dsimp [P]; rw [hPy, hLq]⟩

    have hAbsShift : ∀ (a r s x : ℝ),
        (s = 1 ∨ s = -1) → 0 < r → a = s * r → |x| < r → |a + x| = r + s * x := by
      intro a r s x hs hr ha hx
      obtain ⟨hx_lo, hx_hi⟩ := abs_lt.mp hx
      rcases hs with rfl | rfl
      · rw [ha, one_mul, abs_of_pos (by linarith)]; ring
      · rw [ha]
        have hneg : (-1 : ℝ) * r + x < 0 := by linarith
        rw [abs_of_neg hneg]; ring

    have hSignOfAbs : ∀ (a r : ℝ), |a| = r →
        let s : ℝ := if 0 ≤ a then 1 else -1
        (s = 1 ∨ s = -1) ∧ a = s * r := by
      intro a r har
      dsimp only
      split_ifs with ha0
      · exact ⟨Or.inl rfl, by rw [← har, abs_of_nonneg ha0]; ring⟩
      · have hlt : a < 0 := not_le.mp ha0
        exact ⟨Or.inr rfl, by rw [← har, abs_of_neg hlt]; ring⟩

    have hDiagProps : ∀ (s₁ s₂ δ : ℝ),
        (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) → s₁ * s₂ = 1 →
        (∀ q, mkDiag s₁ s₂ (mkDiag s₁ s₂ q) = q) ∧
        (∀ u w, det2D (mkDiag s₁ s₂ u) (mkDiag s₁ s₂ w) = det2D u w) ∧
        (∀ q, mkDiag s₁ s₂ q ∈ csus_rvf_openSq2 δ ↔ q ∈ csus_rvf_openSq2 δ) := by
      intro s₁ s₂ δ hs₁ hs₂ hprod
      have hs₁_sq : s₁ * s₁ = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
      have hs₂_sq : s₂ * s₂ = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
      have hs₁_abs : |s₁| = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
      have hs₂_abs : |s₂| = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
      refine ⟨?_, ?_, ?_⟩
      · intro q; ext <;> dsimp [mkDiag]
        · calc s₁ * (s₁ * q.1) = (s₁ * s₁) * q.1 := by ring
            _ = q.1 := by rw [hs₁_sq, one_mul]
        · calc s₂ * (s₂ * q.2) = (s₂ * s₂) * q.2 := by ring
            _ = q.2 := by rw [hs₂_sq, one_mul]
      · intro u w; dsimp [mkDiag, det2D]
        calc (s₁ * u.1) * (s₂ * w.2) - (s₂ * u.2) * (s₁ * w.1)
            = (s₁ * s₂) * (u.1 * w.2 - u.2 * w.1) := by ring
          _ = u.1 * w.2 - u.2 * w.1 := by rw [hprod, one_mul]
      · intro q; dsimp [csus_rvf_openSq2, mkDiag]
        rw [abs_mul, abs_mul, hs₁_abs, hs₂_abs, one_mul, one_mul]

    have hSwapProps : ∀ (s₁ s₂ δ : ℝ),
        (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) → s₁ * s₂ = -1 →
        (∀ q, mkSwap s₂ s₁ (mkSwap s₁ s₂ q) = q) ∧
        (∀ p, mkSwap s₁ s₂ (mkSwap s₂ s₁ p) = p) ∧
        (∀ u w, det2D (mkSwap s₁ s₂ u) (mkSwap s₁ s₂ w) = det2D u w) ∧
        (∀ q, mkSwap s₁ s₂ q ∈ csus_rvf_openSq2 δ ↔ q ∈ csus_rvf_openSq2 δ) := by
      intro s₁ s₂ δ hs₁ hs₂ hprod
      have hs₁_abs : |s₁| = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
      have hs₂_abs : |s₂| = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
      have hs₁_sq : s₁ * s₁ = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
      have hs₂_sq : s₂ * s₂ = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro q; ext <;> dsimp [mkSwap]
        · calc s₂ * (s₂ * q.1) = (s₂ * s₂) * q.1 := by ring
            _ = q.1 := by rw [hs₂_sq, one_mul]
        · calc s₁ * (s₁ * q.2) = (s₁ * s₁) * q.2 := by ring
            _ = q.2 := by rw [hs₁_sq, one_mul]
      · intro p; ext <;> dsimp [mkSwap]
        · calc s₁ * (s₁ * p.1) = (s₁ * s₁) * p.1 := by ring
            _ = p.1 := by rw [hs₁_sq, one_mul]
        · calc s₂ * (s₂ * p.2) = (s₂ * s₂) * p.2 := by ring
            _ = p.2 := by rw [hs₂_sq, one_mul]
      · intro u w; dsimp [mkSwap, det2D]
        calc (s₁ * u.2) * (s₂ * w.1) - (s₂ * u.1) * (s₁ * w.2)
            = -(s₁ * s₂) * (u.1 * w.2 - u.2 * w.1) := by ring
          _ = u.1 * w.2 - u.2 * w.1 := by rw [hprod]; ring
      · intro q; dsimp [csus_rvf_openSq2, mkSwap]
        rw [abs_mul, abs_mul, hs₁_abs, hs₂_abs, one_mul, one_mul, and_comm]

    have hDistMkR3 : ∀ (u₀ u₂ q₁ q₂ : ℝ),
        dist (BraidClosure.mkR3 (u₀ + q₁) c_s (u₂ + q₂)) (BraidClosure.mkR3 u₀ c_s u₂) ≤ |q₁| + |q₂| := by
      intro u₀ u₂ q₁ q₂
      rw [dist_eq_norm]
      let d : R3 := BraidClosure.mkR3 (u₀ + q₁) c_s (u₂ + q₂) - BraidClosure.mkR3 u₀ c_s u₂
      have hd0 : d 0 = q₁ := by change (u₀ + q₁) - u₀ = q₁; ring
      have hd1 : d 1 = 0 := by change c_s - c_s = 0; ring
      have hd2 : d 2 = q₂ := by change (u₂ + q₂) - u₂ = q₂; ring
      have hnsq : ‖d‖ ^ 2 = ∑ i : Fin 3, ‖d.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) d
      rw [Fin.sum_univ_three] at hnsq
      have h0' : ‖d.ofLp 0‖ ^ 2 = q₁ ^ 2 := by rw [hd0, Real.norm_eq_abs, sq_abs]
      have h1' : ‖d.ofLp 1‖ ^ 2 = 0 := by rw [hd1]; norm_num
      have h2' : ‖d.ofLp 2‖ ^ 2 = q₂ ^ 2 := by rw [hd2, Real.norm_eq_abs, sq_abs]
      rw [h0', h1', h2'] at hnsq
      have hle_sq : ‖d‖ ^ 2 ≤ (|q₁| + |q₂|) ^ 2 := by
        have hnn : 0 ≤ |q₁| * |q₂| := mul_nonneg (abs_nonneg q₁) (abs_nonneg q₂)
        have hsq1 : |q₁| ^ 2 = q₁ ^ 2 := sq_abs q₁
        have hsq2 : |q₂| ^ 2 = q₂ ^ 2 := sq_abs q₂
        nlinarith
      nlinarith [norm_nonneg d, abs_nonneg q₁, abs_nonneg q₂]

    rcases hv_r_dich with hr_ustar | hr_ustar
    · have hTri_r1 : ∀ t ∈ K_v,
          (∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ r_a) ∧
          0 < det2D (P_raw t.2.1 - P_raw t.1) (P_raw t.2.2 - P_raw t.1) := by
        intro t htK
        obtain ⟨htS, hv_in_t⟩ := (hMem_Kv t).mp htK
        have hL8 := hSys_L8 t htS
        have hv_tri : v ∈ annTriSet t := subset_convexHull ℝ _ hv_in_t
        have hle_ra : ∀ y ∈ annTriSet t, plTorusDist (Φ_col y) ≤ r_a := by
          rcases hL8.1 with h1 | h2
          · exact h1
          · exfalso
            have := h2 v hv_tri
            linarith [hr_chain.2.1]
        refine ⟨hle_ra, ?_⟩
        have hdet := hL8.2.2 (Or.inl hle_ra)
        have heq : det2D (P_raw t.2.1 - P_raw t.1) (P_raw t.2.2 - P_raw t.1) =
            ((Φ_col t.2.1) 0 - (Φ_col t.1) 0) * ((Φ_col t.2.2) 2 - (Φ_col t.1) 2) -
            ((Φ_col t.2.1) 2 - (Φ_col t.1) 2) * ((Φ_col t.2.2) 0 - (Φ_col t.1) 0) := by
          dsimp [det2D, P_raw]; ring
        linarith

      have hXloc_props1 : ∀ y ∈ X_loc,
          β_in (Φ_col y) = y ∧ 0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 1 = c_s ∧
          r₁ ≤ max (|a_0 + (P_raw y).1|) (|a_2 + (P_raw y).2|) := by
        rintro y ⟨t, htK, hy_tri⟩
        have hle_ra : plTorusDist (Φ_col y) ≤ r_a := (hTri_r1 t htK).1 y hy_tri
        have hy_S : y ∈ annSurfCarrier S := ⟨t, ((hMem_Kv t).mp htK).1, hy_tri⟩
        have hy_spec : y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = sgn * (1 / 2) := by
          change y ∈ {z : R3 | z ∈ W_core ∧ Ψ_K z ≤ 3 / 4 ∧ Φ_bic z = sgn * (1 / 2)}
          rwa [← hSys_carrier]
        have hβy : β_in (Φ_col y) = y :=
          (hBase_inv y hy_spec.1).1 (by linarith [hr_chain.2.2.1])
        obtain ⟨hΦ0, hΦ1⟩ := (hBlend_col y hy_spec.1 (Or.inl hle_ra)).mp ⟨hy_spec.2.1, hy_spec.2.2⟩
        have hInShell : Φ_col y ∈ {u : R3 | u ∈ plTorusShell r₁ r_a ∧ 0 ≤ u 0 ∧ u 1 = c_s} :=
          ⟨⟨hy_spec.1.2.1, hle_ra⟩, hΦ0, hΦ1⟩
        rw [(hFrame_shell r₁ r_a (by linarith) (by linarith) (by linarith)).1] at hInShell
        have hInFrame : r₁ ≤ max (|(Φ_col y) 0 - 2|) (|(Φ_col y) 2|) := hInShell.1
        have h1 : (Φ_col y) 0 - 2 = a_0 + (P_raw y).1 := by dsimp [a_0, P_raw]; ring
        have h2 : (Φ_col y) 2 = a_2 + (P_raw y).2 := by dsimp [a_2, P_raw]; ring
        rw [h1, h2] at hInFrame
        exact ⟨hβy, hΦ0, hΦ1, hInFrame⟩

      have hInj_raw1 : Set.InjOn P_raw X_loc := by
        intro y₁ hy₁ y₂ hy₂ heq
        obtain ⟨hβ₁, _, hΦ1_1, _⟩ := hXloc_props1 y₁ hy₁
        obtain ⟨hβ₂, _, hΦ1_2, _⟩ := hXloc_props1 y₂ hy₂
        have hΦ_eq : Φ_col y₁ = Φ_col y₂ := by
          rw [← hMkR3_eq (Φ_col y₁), ← hMkR3_eq (Φ_col y₂), hΦ1_1, hΦ1_2]
          have h0 : (Φ_col y₁) 0 = (Φ_col y₂) 0 := by
            have := congrArg Prod.fst heq; dsimp [P_raw] at this; linarith
          have h2 : (Φ_col y₁) 2 = (Φ_col y₂) 2 := by
            have := congrArg Prod.snd heq; dsimp [P_raw] at this; linarith
          rw [h0, h2]
        rw [← hβ₁, ← hβ₂, hΦ_eq]

      have hu_star_bdry : max (|a_0|) (|a_2|) = r₁ := by
        obtain ⟨_, hΦ0_v, hΦ1_v, _⟩ := hXloc_props1 v hv_X
        have hmem : u_star ∈ {u : R3 | u ∈ plTorusBdry r₁ ∧ 0 ≤ u 0 ∧ u 1 = c_s} :=
          ⟨hr_ustar, hΦ0_v, hΦ1_v⟩
        rw [hFrame_bdry r₁ (by linarith) (by linarith)] at hmem
        exact hmem.1

      have hu_star_mk : u_star = BraidClosure.mkR3 (u_star 0) c_s (u_star 2) := by
        have h1 : u_star 1 = c_s := (hXloc_props1 v hv_X).2.2.1
        conv_lhs => rw [← hMkR3_eq u_star, h1]

      have hu_star_shell : u_star ∈ plTorusShell (1 / 4) (5 / 16) :=
        ⟨by linarith [hr_ustar, hr_chain.1],
         by linarith [hr_ustar, hr_chain.2.1, hr_chain.2.2.1, hr_chain.2.2.2.1]⟩
      obtain ⟨r_v, hr_v_pos, hball_Unon⟩ :=
        Metric.isOpen_iff.mp hClosed_Unon.isOpen_compl v hv_notin_Unon
      obtain ⟨ε_β, hε_β_pos, hβ_near⟩ :=
        Metric.continuousWithinAt_iff.mp (hCont_βin u_star hu_star_shell) r_v hr_v_pos
      have hβ_v : β_in u_star = v := (hXloc_props1 v hv_X).1

      let δ₁ : ℝ := min (r_a - r₁) (ε_β / 3)
      have hδ₁_pos : 0 < δ₁ := lt_min (by linarith) (by linarith)

      have hRawImg1 : ∀ q ∈ csus_rvf_openSq2 δ₁,
          q ∈ P_raw '' X_loc ↔ r₁ ≤ max (|a_0 + q.1|) (|a_2 + q.2|) := by
        intro q ⟨hq1, hq2⟩
        constructor
        · rintro ⟨y, hyX, rfl⟩
          exact (hXloc_props1 y hyX).2.2.2
        · intro hge
          let u_q : R3 := BraidClosure.mkR3 (u_star 0 + q.1) c_s (u_star 2 + q.2)
          have hle_a0 : |a_0| ≤ r₁ := le_trans (le_max_left _ _) (le_of_eq hu_star_bdry)
          have hle_a2 : |a_2| ≤ r₁ := le_trans (le_max_right _ _) (le_of_eq hu_star_bdry)
          have hδ₁_le_ra : δ₁ ≤ r_a - r₁ := min_le_left _ _
          have hmax_le_ra : max (|u_q 0 - 2|) (|u_q 2|) ≤ r_a := by
            have h0 : u_q 0 - 2 = a_0 + q.1 := by change (u_star 0 + q.1) - 2 = (u_star 0 - 2) + q.1; ring
            have h2 : u_q 2 = a_2 + q.2 := rfl
            rw [h0, h2]
            refine max_le ?_ ?_
            · linarith [abs_add_le a_0 q.1]
            · linarith [abs_add_le a_2 q.2]
          have huq_frame : u_q ∈ planarFrame c_s r₁ r_a := by
            have h0 : u_q 0 - 2 = a_0 + q.1 := by change (u_star 0 + q.1) - 2 = (u_star 0 - 2) + q.1; ring
            refine ⟨?_, hmax_le_ra, rfl⟩
            rw [h0]; exact hge
          rw [← (hFrame_shell r₁ r_a (by linarith) (by linarith) (by linarith)).1] at huq_frame
          obtain ⟨⟨huq_lo, huq_hi⟩, huq0, huq1⟩ := huq_frame
          have huq_in_shell : u_q ∈ plTorusShell (1 / 4) (5 / 16) :=
            ⟨by linarith, by linarith⟩
          let y : R3 := β_in u_q
          have hy_Vout : y ∈ V_out \ O_sub := hMaps_βin huq_in_shell
          have hΦy : Φ_col y = u_q := hInv_βin u_q huq_in_shell
          have hy_W : y ∈ W_core :=
            ⟨hy_Vout, by rw [hΦy]; exact huq_lo, by rw [hΦy]; linarith⟩
          have hy_bic : Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = sgn * (1 / 2) :=
            (hBlend_col y hy_W (Or.inl (by rw [hΦy]; exact huq_hi))).mpr
              ⟨by rw [hΦy]; exact huq0, by rw [hΦy]; exact huq1⟩
          have hy_S : y ∈ annSurfCarrier S := by
            rw [hSys_carrier]
            exact ⟨hy_W, hy_bic.1, hy_bic.2⟩
          have hdist_uq : dist u_q u_star < ε_β := by
            have hd_le : dist u_q u_star ≤ |q.1| + |q.2| := by
              conv_lhs => rw [hu_star_mk]
              exact hDistMkR3 (u_star 0) (u_star 2) q.1 q.2
            have hδ₁_le_ε : δ₁ ≤ ε_β / 3 := min_le_right _ _
            linarith
          have hy_ball : y ∈ Metric.ball v r_v := by
            rw [Metric.mem_ball, ← hβ_v]
            exact hβ_near huq_in_shell hdist_uq
          have hy_X : y ∈ X_loc := hCarrier_minus_Unon y hy_S (hball_Unon hy_ball)
          refine ⟨y, hy_X, ?_⟩
          dsimp [P_raw]
          rw [hΦy]
          change ((u_star 0 + q.1) - u_star 0, (u_star 2 + q.2) - u_star 2) = q
          ext <;> simp

      have ha0_le : |a_0| ≤ r₁ := le_trans (le_max_left _ _) (le_of_eq hu_star_bdry)
      have ha2_le : |a_2| ≤ r₁ := le_trans (le_max_right _ _) (le_of_eq hu_star_bdry)
      have hr₁_pos : 0 < r₁ := by linarith
      rcases eq_or_lt_of_le ha0_le with ha0_eq | ha0_lt
      · rcases eq_or_lt_of_le ha2_le with ha2_eq | ha2_lt
        · obtain ⟨hs0, ha0_s⟩ := hSignOfAbs a_0 r₁ ha0_eq
          obtain ⟨hs2, ha2_s⟩ := hSignOfAbs a_2 r₁ ha2_eq
          let s₀ : ℝ := if 0 ≤ a_0 then 1 else -1
          let s₂ : ℝ := if 0 ≤ a_2 then 1 else -1
          let δ : ℝ := min δ₁ r₁
          have hδ_pos : 0 < δ := lt_min hδ₁_pos hr₁_pos
          have hProdCases : s₀ * s₂ = 1 ∨ s₀ * s₂ = -1 := by
            rcases hs0 with h0 | h0 <;> rcases hs2 with h2 | h2 <;>
              (change s₀ = _ at h0; change s₂ = _ at h2; rw [h0, h2]; norm_num)
          rcases hProdCases with hprod1 | hprod_neg
          · obtain ⟨hInv, hDetL, hSqL⟩ := hDiagProps s₀ s₂ δ hs0 hs2 hprod1
            refine hFinishChart (mkDiag s₀ s₂) (mkDiag s₀ s₂) .reflexThreeQuad δ
              hδ_pos hInj_raw1 (fun t ht => (hTri_r1 t ht).2) hInv hInv hDetL hSqL ?_
            intro q hq
            have hq_δ1 : q ∈ csus_rvf_openSq2 δ₁ :=
              ⟨lt_of_lt_of_le hq.1 (min_le_left _ _), lt_of_lt_of_le hq.2 (min_le_left _ _)⟩
            have hq1_r : |q.1| < r₁ := lt_of_lt_of_le hq.1 (min_le_right _ _)
            have hq2_r : |q.2| < r₁ := lt_of_lt_of_le hq.2 (min_le_right _ _)
            rw [hRawImg1 q hq_δ1, hAbsShift a_0 r₁ s₀ q.1 hs0 hr₁_pos ha0_s hq1_r,
              hAbsShift a_2 r₁ s₂ q.2 hs2 hr₁_pos ha2_s hq2_r, le_max_iff]
            dsimp [csus_rvf_stdConeSet, mkDiag]
            constructor <;> rintro (h | h)
            · exact Or.inl (by linarith)
            · exact Or.inr (by linarith)
            · exact Or.inl (by linarith)
            · exact Or.inr (by linarith)
          · have hs20 : s₂ * s₀ = -1 := by linarith
            obtain ⟨hLeft, hRight, hDetL, hSqL⟩ := hSwapProps s₂ s₀ δ hs2 hs0 hs20
            refine hFinishChart (mkSwap s₂ s₀) (mkSwap s₀ s₂) .reflexThreeQuad δ
              hδ_pos hInj_raw1 (fun t ht => (hTri_r1 t ht).2) hLeft hRight hDetL hSqL ?_
            intro q hq
            have hq_δ1 : q ∈ csus_rvf_openSq2 δ₁ :=
              ⟨lt_of_lt_of_le hq.1 (min_le_left _ _), lt_of_lt_of_le hq.2 (min_le_left _ _)⟩
            have hq1_r : |q.1| < r₁ := lt_of_lt_of_le hq.1 (min_le_right _ _)
            have hq2_r : |q.2| < r₁ := lt_of_lt_of_le hq.2 (min_le_right _ _)
            rw [hRawImg1 q hq_δ1, hAbsShift a_0 r₁ s₀ q.1 hs0 hr₁_pos ha0_s hq1_r,
              hAbsShift a_2 r₁ s₂ q.2 hs2 hr₁_pos ha2_s hq2_r, le_max_iff]
            dsimp [csus_rvf_stdConeSet, mkSwap]
            constructor <;> rintro (h | h)
            · exact Or.inr (by linarith)
            · exact Or.inl (by linarith)
            · exact Or.inr (by linarith)
            · exact Or.inl (by linarith)
        · obtain ⟨hs0, ha0_s⟩ := hSignOfAbs a_0 r₁ ha0_eq
          let s₀ : ℝ := if 0 ≤ a_0 then 1 else -1
          let δ : ℝ := min (min δ₁ r₁) ((r₁ - |a_2|) / 2)
          have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos hr₁_pos) (by linarith)
          have hns0 : -s₀ = 1 ∨ -s₀ = -1 := by
            rcases hs0 with h | h <;> (change s₀ = _ at h; rw [h]; norm_num)
          have hprod : (-s₀) * s₀ = -1 := by
            rcases hs0 with h | h <;> (change s₀ = _ at h; rw [h]; norm_num)
          obtain ⟨hLeft, hRight, hDetL, hSqL⟩ := hSwapProps (-s₀) s₀ δ hns0 hs0 hprod
          refine hFinishChart (mkSwap (-s₀) s₀) (mkSwap s₀ (-s₀)) .upperHalf δ
            hδ_pos hInj_raw1 (fun t ht => (hTri_r1 t ht).2) hLeft hRight hDetL hSqL ?_
          intro q hq
          have hδ_le1 : δ ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
          have hδ_ler : δ ≤ r₁ := le_trans (min_le_left _ _) (min_le_right _ _)
          have hδ_le2 : δ ≤ (r₁ - |a_2|) / 2 := min_le_right _ _
          have hq_δ1 : q ∈ csus_rvf_openSq2 δ₁ :=
            ⟨lt_of_lt_of_le hq.1 hδ_le1, lt_of_lt_of_le hq.2 hδ_le1⟩
          rw [hRawImg1 q hq_δ1,
            hAbsShift a_0 r₁ s₀ q.1 hs0 hr₁_pos ha0_s (lt_of_lt_of_le hq.1 hδ_ler), le_max_iff]
          have ha2_lt_r : |a_2 + q.2| < r₁ := by linarith [abs_add_le a_2 q.2, hq.2]
          dsimp [csus_rvf_stdConeSet, mkSwap]
          constructor
          · rintro (h | h)
            · linarith
            · linarith
          · intro h; exact Or.inl (by linarith)
      · have ha2_eq : |a_2| = r₁ := by
          rcases max_choice (|a_0|) (|a_2|) with hm | hm <;> linarith [hu_star_bdry]
        obtain ⟨hs2, ha2_s⟩ := hSignOfAbs a_2 r₁ ha2_eq
        let s₂ : ℝ := if 0 ≤ a_2 then 1 else -1
        let δ : ℝ := min (min δ₁ r₁) ((r₁ - |a_0|) / 2)
        have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos hr₁_pos) (by linarith)
        have hprod : s₂ * s₂ = 1 := by
          rcases hs2 with h | h <;> (change s₂ = _ at h; rw [h]; norm_num)
        obtain ⟨hInv, hDetL, hSqL⟩ := hDiagProps s₂ s₂ δ hs2 hs2 hprod
        refine hFinishChart (mkDiag s₂ s₂) (mkDiag s₂ s₂) .upperHalf δ
          hδ_pos hInj_raw1 (fun t ht => (hTri_r1 t ht).2) hInv hInv hDetL hSqL ?_
        intro q hq
        have hδ_le1 : δ ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
        have hδ_ler : δ ≤ r₁ := le_trans (min_le_left _ _) (min_le_right _ _)
        have hδ_le0 : δ ≤ (r₁ - |a_0|) / 2 := min_le_right _ _
        have hq_δ1 : q ∈ csus_rvf_openSq2 δ₁ :=
          ⟨lt_of_lt_of_le hq.1 hδ_le1, lt_of_lt_of_le hq.2 hδ_le1⟩
        rw [hRawImg1 q hq_δ1,
          hAbsShift a_2 r₁ s₂ q.2 hs2 hr₁_pos ha2_s (lt_of_lt_of_le hq.2 hδ_ler), le_max_iff]
        have ha0_lt_r : |a_0 + q.1| < r₁ := by linarith [abs_add_le a_0 q.1, hq.1]
        dsimp [csus_rvf_stdConeSet, mkDiag]
        constructor
        · rintro (h | h) <;> linarith
        · intro h; exact Or.inr (by linarith)

    · have hTri_r2 : ∀ t ∈ K_v,
          (∀ y ∈ annTriSet t, r_d ≤ plTorusDist (Φ_col y)) ∧
          0 < det2D (P_raw t.2.1 - P_raw t.1) (P_raw t.2.2 - P_raw t.1) := by
        intro t htK
        obtain ⟨htS, hv_in_t⟩ := (hMem_Kv t).mp htK
        have hL8 := hSys_L8 t htS
        have hv_tri : v ∈ annTriSet t := subset_convexHull ℝ _ hv_in_t
        have hge_rd : ∀ y ∈ annTriSet t, r_d ≤ plTorusDist (Φ_col y) := by
          rcases hL8.2.1 with h1 | h2
          · exfalso
            have := h1 v hv_tri
            linarith [hr_chain.2.2.2.2.2.2.1]
          · exact h2
        refine ⟨hge_rd, ?_⟩
        have hdet := hL8.2.2 (Or.inr hge_rd)
        have heq : det2D (P_raw t.2.1 - P_raw t.1) (P_raw t.2.2 - P_raw t.1) =
            ((Φ_col t.2.1) 0 - (Φ_col t.1) 0) * ((Φ_col t.2.2) 2 - (Φ_col t.1) 2) -
            ((Φ_col t.2.1) 2 - (Φ_col t.1) 2) * ((Φ_col t.2.2) 0 - (Φ_col t.1) 0) := by
          dsimp [det2D, P_raw]; ring
        linarith

      have hXloc_props2 : ∀ y ∈ X_loc,
          β_out (Φ_col y) = y ∧ 0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 1 = c_s ∧
          max (|a_0 + (P_raw y).1|) (|a_2 + (P_raw y).2|) ≤ r₂ := by
        rintro y ⟨t, htK, hy_tri⟩
        have hge_rd : r_d ≤ plTorusDist (Φ_col y) := (hTri_r2 t htK).1 y hy_tri
        have hy_S : y ∈ annSurfCarrier S := ⟨t, ((hMem_Kv t).mp htK).1, hy_tri⟩
        have hy_spec : y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = sgn * (1 / 2) := by
          change y ∈ {z : R3 | z ∈ W_core ∧ Ψ_K z ≤ 3 / 4 ∧ Φ_bic z = sgn * (1 / 2)}
          rwa [← hSys_carrier]
        have hβy : β_out (Φ_col y) = y :=
          (hBase_inv y hy_spec.1).2 (by linarith [hr_chain.2.2.2.2.2.1])
        obtain ⟨hΦ0, hΦ1⟩ := (hBlend_col y hy_spec.1 (Or.inr hge_rd)).mp ⟨hy_spec.2.1, hy_spec.2.2⟩
        have hInShell : Φ_col y ∈ {u : R3 | u ∈ plTorusShell r_d r₂ ∧ 0 ≤ u 0 ∧ u 1 = c_s} :=
          ⟨⟨hge_rd, hy_spec.1.2.2⟩, hΦ0, hΦ1⟩
        rw [(hFrame_shell r_d r₂ (by linarith) (by linarith) (by linarith)).1] at hInShell
        have hInFrame : max (|(Φ_col y) 0 - 2|) (|(Φ_col y) 2|) ≤ r₂ := hInShell.2.1
        have h1 : (Φ_col y) 0 - 2 = a_0 + (P_raw y).1 := by dsimp [a_0, P_raw]; ring
        have h2 : (Φ_col y) 2 = a_2 + (P_raw y).2 := by dsimp [a_2, P_raw]; ring
        rw [h1, h2] at hInFrame
        exact ⟨hβy, hΦ0, hΦ1, hInFrame⟩

      have hInj_raw2 : Set.InjOn P_raw X_loc := by
        intro y₁ hy₁ y₂ hy₂ heq
        obtain ⟨hβ₁, _, hΦ1_1, _⟩ := hXloc_props2 y₁ hy₁
        obtain ⟨hβ₂, _, hΦ1_2, _⟩ := hXloc_props2 y₂ hy₂
        have hΦ_eq : Φ_col y₁ = Φ_col y₂ := by
          rw [← hMkR3_eq (Φ_col y₁), ← hMkR3_eq (Φ_col y₂), hΦ1_1, hΦ1_2]
          have h0 : (Φ_col y₁) 0 = (Φ_col y₂) 0 := by
            have := congrArg Prod.fst heq; dsimp [P_raw] at this; linarith
          have h2 : (Φ_col y₁) 2 = (Φ_col y₂) 2 := by
            have := congrArg Prod.snd heq; dsimp [P_raw] at this; linarith
          rw [h0, h2]
        rw [← hβ₁, ← hβ₂, hΦ_eq]

      have hu_star_bdry : max (|a_0|) (|a_2|) = r₂ := by
        obtain ⟨_, hΦ0_v, hΦ1_v, _⟩ := hXloc_props2 v hv_X
        have hmem : u_star ∈ {u : R3 | u ∈ plTorusBdry r₂ ∧ 0 ≤ u 0 ∧ u 1 = c_s} :=
          ⟨hr_ustar, hΦ0_v, hΦ1_v⟩
        rw [hFrame_bdry r₂ (by linarith) (by linarith)] at hmem
        exact hmem.1

      have hu_star_mk : u_star = BraidClosure.mkR3 (u_star 0) c_s (u_star 2) := by
        have h1 : u_star 1 = c_s := (hXloc_props2 v hv_X).2.2.1
        conv_lhs => rw [← hMkR3_eq u_star, h1]

      have hu_star_shell : u_star ∈ plTorusShell (7 / 16) (1 / 2) :=
        ⟨by linarith [hr_ustar, hr_chain.2.2.2.2.1, hr_chain.2.2.2.2.2.1, hr_chain.2.2.2.2.2.2.1],
         by linarith [hr_ustar, hr_chain.2.2.2.2.2.2.2]⟩
      obtain ⟨r_v, hr_v_pos, hball_Unon⟩ :=
        Metric.isOpen_iff.mp hClosed_Unon.isOpen_compl v hv_notin_Unon
      obtain ⟨ε_β, hε_β_pos, hβ_near⟩ :=
        Metric.continuousWithinAt_iff.mp (hCont_βout u_star hu_star_shell) r_v hr_v_pos
      have hβ_v : β_out u_star = v := (hXloc_props2 v hv_X).1

      let δ₂ : ℝ := min (r₂ - r_d) (ε_β / 3)
      have hδ₂_pos : 0 < δ₂ := lt_min (by linarith) (by linarith)

      have hRawImg2 : ∀ q ∈ csus_rvf_openSq2 δ₂,
          q ∈ P_raw '' X_loc ↔ max (|a_0 + q.1|) (|a_2 + q.2|) ≤ r₂ := by
        intro q ⟨hq1, hq2⟩
        constructor
        · rintro ⟨y, hyX, rfl⟩
          exact (hXloc_props2 y hyX).2.2.2
        · intro hle
          let u_q : R3 := BraidClosure.mkR3 (u_star 0 + q.1) c_s (u_star 2 + q.2)
          have hδ₂_le_rd : δ₂ ≤ r₂ - r_d := min_le_left _ _
          have hge_rd : r_d ≤ max (|u_q 0 - 2|) (|u_q 2|) := by
            have h0 : u_q 0 - 2 = a_0 + q.1 := by change (u_star 0 + q.1) - 2 = (u_star 0 - 2) + q.1; ring
            have h2 : u_q 2 = a_2 + q.2 := rfl
            rw [h0, h2]
            rcases max_choice (|a_0|) (|a_2|) with hm | hm
            · have ha0_r : |a_0| = r₂ := hm.symm.trans hu_star_bdry
              have htri : |a_0| ≤ |a_0 + q.1| + |-q.1| := by
                simpa using abs_add_le (a_0 + q.1) (-q.1)
              rw [abs_neg] at htri
              exact le_trans (by linarith) (le_max_left _ _)
            · have ha2_r : |a_2| = r₂ := hm.symm.trans hu_star_bdry
              have htri : |a_2| ≤ |a_2 + q.2| + |-q.2| := by
                simpa using abs_add_le (a_2 + q.2) (-q.2)
              rw [abs_neg] at htri
              exact le_trans (by linarith) (le_max_right _ _)
          have huq_frame : u_q ∈ planarFrame c_s r_d r₂ := by
            have h0 : u_q 0 - 2 = a_0 + q.1 := by change (u_star 0 + q.1) - 2 = (u_star 0 - 2) + q.1; ring
            refine ⟨hge_rd, ?_, rfl⟩
            rw [h0]; exact hle
          rw [← (hFrame_shell r_d r₂ (by linarith) (by linarith) (by linarith)).1] at huq_frame
          obtain ⟨⟨huq_lo, huq_hi⟩, huq0, huq1⟩ := huq_frame
          have huq_out_shell : u_q ∈ plTorusShell (7 / 16) (1 / 2) :=
            ⟨by linarith, by linarith⟩
          let y : R3 := β_out u_q
          have hy_Vout : y ∈ V_out \ O_sub := hMaps_βout huq_out_shell
          have hΦy : Φ_col y = u_q := hInv_βout u_q huq_out_shell
          have hy_W : y ∈ W_core :=
            ⟨hy_Vout, by rw [hΦy]; linarith, by rw [hΦy]; exact huq_hi⟩
          have hy_bic : Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = sgn * (1 / 2) :=
            (hBlend_col y hy_W (Or.inr (by rw [hΦy]; exact huq_lo))).mpr
              ⟨by rw [hΦy]; exact huq0, by rw [hΦy]; exact huq1⟩
          have hy_S : y ∈ annSurfCarrier S := by
            rw [hSys_carrier]
            exact ⟨hy_W, hy_bic.1, hy_bic.2⟩
          have hdist_uq : dist u_q u_star < ε_β := by
            have hd_le : dist u_q u_star ≤ |q.1| + |q.2| := by
              conv_lhs => rw [hu_star_mk]
              exact hDistMkR3 (u_star 0) (u_star 2) q.1 q.2
            have hδ₂_le_ε : δ₂ ≤ ε_β / 3 := min_le_right _ _
            linarith
          have hy_ball : y ∈ Metric.ball v r_v := by
            rw [Metric.mem_ball, ← hβ_v]
            exact hβ_near huq_out_shell hdist_uq
          have hy_X : y ∈ X_loc := hCarrier_minus_Unon y hy_S (hball_Unon hy_ball)
          refine ⟨y, hy_X, ?_⟩
          dsimp [P_raw]
          rw [hΦy]
          change ((u_star 0 + q.1) - u_star 0, (u_star 2 + q.2) - u_star 2) = q
          ext <;> simp

      have ha0_le : |a_0| ≤ r₂ := le_trans (le_max_left _ _) (le_of_eq hu_star_bdry)
      have ha2_le : |a_2| ≤ r₂ := le_trans (le_max_right _ _) (le_of_eq hu_star_bdry)
      have hr₂_pos : 0 < r₂ := by linarith
      rcases eq_or_lt_of_le ha0_le with ha0_eq | ha0_lt
      · rcases eq_or_lt_of_le ha2_le with ha2_eq | ha2_lt
        · obtain ⟨hs0, ha0_s⟩ := hSignOfAbs a_0 r₂ ha0_eq
          obtain ⟨hs2, ha2_s⟩ := hSignOfAbs a_2 r₂ ha2_eq
          let s₀ : ℝ := if 0 ≤ a_0 then 1 else -1
          let s₂ : ℝ := if 0 ≤ a_2 then 1 else -1
          let t₀ : ℝ := -s₀
          let t₂ : ℝ := -s₂
          have ht0 : t₀ = 1 ∨ t₀ = -1 := by
            rcases hs0 with h | h <;> (change s₀ = _ at h; dsimp [t₀]; rw [h]; norm_num)
          have ht2 : t₂ = 1 ∨ t₂ = -1 := by
            rcases hs2 with h | h <;> (change s₂ = _ at h; dsimp [t₂]; rw [h]; norm_num)
          let δ : ℝ := min δ₂ r₂
          have hδ_pos : 0 < δ := lt_min hδ₂_pos hr₂_pos
          have hProdCases : t₀ * t₂ = 1 ∨ t₀ * t₂ = -1 := by
            rcases ht0 with h0 | h0 <;> rcases ht2 with h2 | h2 <;> (rw [h0, h2]; norm_num)
          rcases hProdCases with hprod1 | hprod_neg
          · obtain ⟨hInv, hDetL, hSqL⟩ := hDiagProps t₀ t₂ δ ht0 ht2 hprod1
            refine hFinishChart (mkDiag t₀ t₂) (mkDiag t₀ t₂) .firstQuad δ
              hδ_pos hInj_raw2 (fun t ht => (hTri_r2 t ht).2) hInv hInv hDetL hSqL ?_
            intro q hq
            have hq_δ2 : q ∈ csus_rvf_openSq2 δ₂ :=
              ⟨lt_of_lt_of_le hq.1 (min_le_left _ _), lt_of_lt_of_le hq.2 (min_le_left _ _)⟩
            have hq1_r : |q.1| < r₂ := lt_of_lt_of_le hq.1 (min_le_right _ _)
            have hq2_r : |q.2| < r₂ := lt_of_lt_of_le hq.2 (min_le_right _ _)
            rw [hRawImg2 q hq_δ2, hAbsShift a_0 r₂ s₀ q.1 hs0 hr₂_pos ha0_s hq1_r,
              hAbsShift a_2 r₂ s₂ q.2 hs2 hr₂_pos ha2_s hq2_r, max_le_iff]
            dsimp [csus_rvf_stdConeSet, mkDiag, t₀, t₂]
            constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
          · have ht20 : t₂ * t₀ = -1 := by linarith
            obtain ⟨hLeft, hRight, hDetL, hSqL⟩ := hSwapProps t₂ t₀ δ ht2 ht0 ht20
            refine hFinishChart (mkSwap t₂ t₀) (mkSwap t₀ t₂) .firstQuad δ
              hδ_pos hInj_raw2 (fun t ht => (hTri_r2 t ht).2) hLeft hRight hDetL hSqL ?_
            intro q hq
            have hq_δ2 : q ∈ csus_rvf_openSq2 δ₂ :=
              ⟨lt_of_lt_of_le hq.1 (min_le_left _ _), lt_of_lt_of_le hq.2 (min_le_left _ _)⟩
            have hq1_r : |q.1| < r₂ := lt_of_lt_of_le hq.1 (min_le_right _ _)
            have hq2_r : |q.2| < r₂ := lt_of_lt_of_le hq.2 (min_le_right _ _)
            rw [hRawImg2 q hq_δ2, hAbsShift a_0 r₂ s₀ q.1 hs0 hr₂_pos ha0_s hq1_r,
              hAbsShift a_2 r₂ s₂ q.2 hs2 hr₂_pos ha2_s hq2_r, max_le_iff]
            dsimp [csus_rvf_stdConeSet, mkSwap, t₀, t₂]
            constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        · obtain ⟨hs0, ha0_s⟩ := hSignOfAbs a_0 r₂ ha0_eq
          let s₀ : ℝ := if 0 ≤ a_0 then 1 else -1
          let t₀ : ℝ := -s₀
          have ht0 : t₀ = 1 ∨ t₀ = -1 := by
            rcases hs0 with h | h <;> (change s₀ = _ at h; dsimp [t₀]; rw [h]; norm_num)
          have hnt0 : -t₀ = 1 ∨ -t₀ = -1 := by
            rcases ht0 with h | h <;> (rw [h]; norm_num)
          have hprod : (-t₀) * t₀ = -1 := by
            rcases ht0 with h | h <;> (rw [h]; norm_num)
          let δ : ℝ := min (min δ₂ r₂) ((r₂ - |a_2|) / 2)
          have hδ_pos : 0 < δ := lt_min (lt_min hδ₂_pos hr₂_pos) (by linarith)
          obtain ⟨hLeft, hRight, hDetL, hSqL⟩ := hSwapProps (-t₀) t₀ δ hnt0 ht0 hprod
          refine hFinishChart (mkSwap (-t₀) t₀) (mkSwap t₀ (-t₀)) .upperHalf δ
            hδ_pos hInj_raw2 (fun t ht => (hTri_r2 t ht).2) hLeft hRight hDetL hSqL ?_
          intro q hq
          have hδ_le2 : δ ≤ δ₂ := le_trans (min_le_left _ _) (min_le_left _ _)
          have hδ_ler : δ ≤ r₂ := le_trans (min_le_left _ _) (min_le_right _ _)
          have hδ_lea : δ ≤ (r₂ - |a_2|) / 2 := min_le_right _ _
          have hq_δ2 : q ∈ csus_rvf_openSq2 δ₂ :=
            ⟨lt_of_lt_of_le hq.1 hδ_le2, lt_of_lt_of_le hq.2 hδ_le2⟩
          rw [hRawImg2 q hq_δ2,
            hAbsShift a_0 r₂ s₀ q.1 hs0 hr₂_pos ha0_s (lt_of_lt_of_le hq.1 hδ_ler), max_le_iff]
          have ha2_lt_r : |a_2 + q.2| < r₂ := by linarith [abs_add_le a_2 q.2, hq.2]
          dsimp [csus_rvf_stdConeSet, mkSwap, t₀]
          constructor
          · rintro ⟨h1, _⟩; linarith
          · intro h; exact ⟨by linarith, le_of_lt ha2_lt_r⟩
      · have ha2_eq : |a_2| = r₂ := by
          rcases max_choice (|a_0|) (|a_2|) with hm | hm <;> linarith [hu_star_bdry]
        obtain ⟨hs2, ha2_s⟩ := hSignOfAbs a_2 r₂ ha2_eq
        let s₂ : ℝ := if 0 ≤ a_2 then 1 else -1
        let t₂ : ℝ := -s₂
        have ht2 : t₂ = 1 ∨ t₂ = -1 := by
          rcases hs2 with h | h <;> (change s₂ = _ at h; dsimp [t₂]; rw [h]; norm_num)
        have hprod : t₂ * t₂ = 1 := by rcases ht2 with h | h <;> (rw [h]; norm_num)
        let δ : ℝ := min (min δ₂ r₂) ((r₂ - |a_0|) / 2)
        have hδ_pos : 0 < δ := lt_min (lt_min hδ₂_pos hr₂_pos) (by linarith)
        obtain ⟨hInv, hDetL, hSqL⟩ := hDiagProps t₂ t₂ δ ht2 ht2 hprod
        refine hFinishChart (mkDiag t₂ t₂) (mkDiag t₂ t₂) .upperHalf δ
          hδ_pos hInj_raw2 (fun t ht => (hTri_r2 t ht).2) hInv hInv hDetL hSqL ?_
        intro q hq
        have hδ_le2 : δ ≤ δ₂ := le_trans (min_le_left _ _) (min_le_left _ _)
        have hδ_ler : δ ≤ r₂ := le_trans (min_le_left _ _) (min_le_right _ _)
        have hδ_lea : δ ≤ (r₂ - |a_0|) / 2 := min_le_right _ _
        have hq_δ2 : q ∈ csus_rvf_openSq2 δ₂ :=
          ⟨lt_of_lt_of_le hq.1 hδ_le2, lt_of_lt_of_le hq.2 hδ_le2⟩
        rw [hRawImg2 q hq_δ2,
          hAbsShift a_2 r₂ s₂ q.2 hs2 hr₂_pos ha2_s (lt_of_lt_of_le hq.2 hδ_ler), max_le_iff]
        have ha0_lt_r : |a_0 + q.1| < r₂ := by linarith [abs_add_le a_0 q.1, hq.1]
        dsimp [csus_rvf_stdConeSet, mkDiag, t₂]
        constructor
        · rintro ⟨_, h2⟩; linarith
        · intro h; exact ⟨le_of_lt ha0_lt_r, by linarith⟩

  intro hFrame V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀ sgn
    cells_βin cells_βout K K₀ V_S₀ K_fcore sideOfSimp cells_core cells_MK ℓ_C_of ℓ_A_of ℓ_B_of trisOf
    hσ_ori hsgn hCont_βout hMaps_βout hCont_βin hMaps_βin hMaps_Φcol hInv_βout hInv_βin
    hc_Ioo hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
    hBase hBlend W_core S hInt_Wcore hSys hPre v hv_verts
  by_cases hv_int : v ∈ interior W_core
  · exact hFanAssembly hConeSpec S v hPre hv_verts
      (hS4 V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀ sgn
        cells_βin cells_βout K K₀ V_S₀ K_fcore sideOfSimp cells_core cells_MK
        ℓ_C_of ℓ_A_of ℓ_B_of trisOf hσ_ori hsgn hBase hBlend hSys hPre v hv_verts hv_int)
  · exact hFanAssembly hConeSpec S v hPre hv_verts
      (hS5 hFrame V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀ sgn
        cells_βin cells_βout K K₀ V_S₀ K_fcore sideOfSimp cells_core cells_MK
        ℓ_C_of ℓ_A_of ℓ_B_of trisOf hσ_ori hsgn hCont_βout hMaps_βout hCont_βin hMaps_βin
        hMaps_Φcol hInv_βout hInv_βin hc_Ioo hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col
        hcol_r₂' hr₂'_r₂ hr₂_hi hBase hBlend hInt_Wcore hSys hPre v hv_verts hv_int)

