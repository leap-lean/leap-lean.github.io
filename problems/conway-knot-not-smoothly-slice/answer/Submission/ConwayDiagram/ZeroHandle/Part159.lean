import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part12
import Submission.ConwayDiagram.ZeroHandle.Part157
import Submission.ConwayDiagram.ZeroHandle.Part158

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem single_axis_excursion_unwrapping_engine : WindingEngineSpec → MeistersParabolaProp → wt2LocalMoveToolkit →
    (∀ β : ℝ → ℝ × ℝ,
      wt2Is1DPAOn (1 / 8) (9 / 8) β →
      β (1 / 8) = (0, 1 / 8) →
      β (9 / 8) = (0, 9 / 8) →
      (∀ z ∈ Set.Ioo (1 / 8 : ℝ) (9 / 8), (β z).2 ∈ Set.Ioo (1 / 8 : ℝ) (9 / 8)) →
      (∀ z₁ ∈ Set.Ico (1 / 8 : ℝ) (9 / 8), ∀ z₂ ∈ Set.Ico (1 / 8 : ℝ) (9 / 8),
        ∀ k : ℤ, β z₁ = ((β z₂).1 + (k : ℝ), (β z₂).2) → z₁ = z₂ ∧ k = 0) →
      ∃ Ψ_v Ψ_v_inv : ℝ × ℝ → ℝ × ℝ,
        wt2IsZ2PAHomeo Ψ_v Ψ_v_inv ∧
        (∀ θ : ℝ, ∀ n : ℤ, Ψ_v (θ, 1 / 8 + (n : ℝ)) = (θ, 1 / 8 + (n : ℝ))) ∧
        (∀ z ∈ Set.Icc (1 / 8 : ℝ) (9 / 8), Ψ_v (β z) = (0, z))) ∧
    (∀ (y_lo y_hi y_tgt : ℝ) (Γ : ℝ → ℝ × ℝ),
      y_lo < y_tgt → y_tgt < y_hi → y_hi - y_lo ≤ 1 →
      (∀ θ : ℝ, Γ (θ + 1) = ((Γ θ).1 + 1, (Γ θ).2)) →
      Set.InjOn Γ Set.univ →
      wt2Is1DPAOn 0 1 Γ →
      (∀ θ ∈ Set.Icc (0 : ℝ) 1, (Γ θ).2 ∈ Set.Ioo y_lo y_hi) →
      ∃ Ψ_s Ψ_s_inv : ℝ × ℝ → ℝ × ℝ,
        wt2IsZ2PAHomeo Ψ_s Ψ_s_inv ∧
        (∀ p : ℝ × ℝ, (∀ n : ℤ, p.2 - (n : ℝ) ∉ Set.Ioo y_lo y_hi) → Ψ_s p = p) ∧
        (∀ θ : ℝ, Ψ_s (Γ θ) = (θ, y_tgt))) ∧
    (∀ Γ : ℝ → ℝ × ℝ,
      (∀ θ : ℝ, Γ (θ + 1) = ((Γ θ).1 + 1, (Γ θ).2)) →
      (∀ θ₁ θ₂ : ℝ, ∀ k n : ℤ,
        Γ θ₁ = ((Γ θ₂).1 + (k : ℝ), (Γ θ₂).2 + (n : ℝ)) →
        θ₁ = θ₂ + (k : ℝ) ∧ n = 0) →
      wt2Is1DPAOn 0 1 Γ →
      ∃ Ψ_0 Ψ_0_inv : ℝ × ℝ → ℝ × ℝ,
        wt2IsZ2PAHomeo Ψ_0 Ψ_0_inv ∧
        (∀ θ : ℝ, Ψ_0 (Γ θ) = (θ, 1 / 2))) :=
by
  intro hWind hMeisters hMoves
  obtain ⟨hPA_of_breaks, hPA_restrict, hPA_concat, hCross_unique, hCross_zero,
      hPA_periodic, hGeneric_cv, hCross_two, hArc_dich, hPer_dich⟩ :=
    pa1d_interval_ops_and_excursion_search
  have hTrap := excursion_polygon_winding_and_subexcursion_trap hWind hMeisters
  have hMiter := single_excursion_miter_step_and_crossing_drop hMoves
  obtain ⟨hHomeo_comp, hBase_vert, hBase_sub, hBase_gen⟩ :=
    z2_pa_homeo_group_and_base_case_straightening hMoves

  
  have hStripPres : ∀ {Ψ Ψ_inv : ℝ × ℝ → ℝ × ℝ} {y_a y_b : ℝ},
      wt2IsZ2EquivBij Ψ Ψ_inv →
      y_a < y_b →
      (∀ x : ℝ, Ψ (x, y_a) = (x, y_a)) →
      (∀ x : ℝ, Ψ (x, y_b) = (x, y_b)) →
      ∀ p : ℝ × ℝ, p.2 ∈ Set.Ioo y_a y_b → (Ψ p).2 ∈ Set.Ioo y_a y_b := by
    rintro Ψ Ψ_inv y_a y_b ⟨hC_Ψ, _, hLeft_Ψ, _, _⟩ hab hFix_a hFix_b p ⟨hp_lo, hp_hi⟩
    have hInj_Ψ : Function.Injective Ψ := Function.LeftInverse.injective hLeft_Ψ
    let g : ℝ → ℝ := fun t => (Ψ (p.1, t)).2
    have hg_cont : Continuous g :=
      continuous_snd.comp (hC_Ψ.comp (continuous_const.prodMk continuous_id))
    have hne_a : ∀ t : ℝ, t ≠ y_a → g t ≠ y_a := by
      intro t ht hgt
      have hEq : Ψ (p.1, t) = Ψ ((Ψ (p.1, t)).1, y_a) := by
        rw [hFix_a]
        exact Prod.ext rfl hgt
      exact ht (congrArg Prod.snd (hInj_Ψ hEq))
    have hne_b : ∀ t : ℝ, t ≠ y_b → g t ≠ y_b := by
      intro t ht hgt
      have hEq : Ψ (p.1, t) = Ψ ((Ψ (p.1, t)).1, y_b) := by
        rw [hFix_b]
        exact Prod.ext rfl hgt
      exact ht (congrArg Prod.snd (hInj_Ψ hEq))
    constructor
    · by_contra hle
      push_neg at hle
      have hlt : g p.2 < y_a := lt_of_le_of_ne hle (hne_a p.2 (ne_of_gt hp_lo))
      have hgb : g y_b = y_b := by dsimp only [g]; rw [hFix_b]
      have hmem : y_a ∈ Set.Icc (g p.2) (g y_b) := ⟨le_of_lt hlt, by rw [hgb]; exact le_of_lt hab⟩
      obtain ⟨t', ⟨ht'_lo, _⟩, ht'_eq⟩ :=
        intermediate_value_Icc (le_of_lt hp_hi) hg_cont.continuousOn hmem
      exact hne_a t' (by linarith) ht'_eq
    · by_contra hge
      push_neg at hge
      have hgt : y_b < g p.2 := lt_of_le_of_ne hge (hne_b p.2 (ne_of_lt hp_hi)).symm
      have hga : g y_a = y_a := by dsimp only [g]; rw [hFix_a]
      have hmem : y_b ∈ Set.Icc (g y_a) (g p.2) := ⟨by rw [hga]; exact le_of_lt hab, le_of_lt hgt⟩
      obtain ⟨t', ⟨_, ht'_hi⟩, ht'_eq⟩ :=
        intermediate_value_Icc (le_of_lt hp_lo) hg_cont.continuousOn hmem
      exact hne_b t' (by linarith) ht'_eq

  
  have hSubstripFixLines : ∀ {Ψ : ℝ × ℝ → ℝ × ℝ} {y_lo y_hi : ℝ},
      y_hi - y_lo ≤ 1 →
      (∀ p : ℝ × ℝ, (∀ n : ℤ, p.2 - (n : ℝ) ∉ Set.Ioo y_lo y_hi) → Ψ p = p) →
      (∀ x : ℝ, Ψ (x, y_lo) = (x, y_lo)) ∧ (∀ x : ℝ, Ψ (x, y_hi) = (x, y_hi)) := by
    intro Ψ y_lo y_hi hspan hFix
    refine ⟨fun x => hFix (x, y_lo) ?_, fun x => hFix (x, y_hi) ?_⟩
    · intro n ⟨hlo, hhi⟩
      dsimp only at hlo hhi
      by_cases hn : n ≤ -1
      · have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast hn
        linarith
      · have hn0 : 0 ≤ n := by omega
        have hnr : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
        linarith
    · intro n ⟨hlo, hhi⟩
      dsimp only at hlo hhi
      by_cases hn : 1 ≤ n
      · have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      · have hn0 : n ≤ 0 := by omega
        have hnr : (n : ℝ) ≤ 0 := by exact_mod_cast hn0
        linarith

  
  have hAffSub : ∀ {γ : ℝ → ℝ × ℝ} {a b : ℝ},
      (∀ α ∈ Set.Icc (0 : ℝ) 1, γ ((1 - α) * a + α * b) = (1 - α) • γ a + α • γ b) →
      ∀ {r s : ℝ}, r ∈ Set.Icc (0 : ℝ) 1 → s ∈ Set.Icc (0 : ℝ) 1 →
        let u := (1 - r) * a + r * b
        let v := (1 - s) * a + s * b
        ∀ β ∈ Set.Icc (0 : ℝ) 1, γ ((1 - β) * u + β * v) = (1 - β) • γ u + β • γ v := by
    intro γ a b hAff r s hr hs u v β hβ
    let θ : ℝ := (1 - β) * r + β * s
    have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by dsimp [θ]; nlinarith [hr.1, hs.1, hβ.1, hβ.2], ?_⟩
      dsimp [θ]
      calc (1 - β) * r + β * s ≤ (1 - β) * 1 + β * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hr.2 (by linarith [hβ.2]))
            (mul_le_mul_of_nonneg_left hs.2 hβ.1)
        _ = 1 := by ring
    have harg : (1 - β) * u + β * v = (1 - θ) * a + θ * b := by
      dsimp [u, v, θ]; ring
    rw [harg, hAff θ hθ, hAff r hr, hAff s hs]
    ext <;> simp [θ] <;> ring

  
  have hBreaksPostAff : ∀ {a b : ℝ} {γ : ℝ → ℝ × ℝ} {ts : List ℝ} (L : ℝ × ℝ → ℝ × ℝ),
      (∀ p q : ℝ × ℝ, ∀ α : ℝ, L ((1 - α) • p + α • q) = (1 - α) • L p + α • L q) →
      wt3IsValidPABreaks a b γ ts →
      wt3IsValidPABreaks a b (L ∘ γ) ts := by
    rintro a b γ ts L hL ⟨hlen, hpw, hhead, hlast, haff⟩
    refine ⟨hlen, hpw, hhead, hlast, fun i hi α hα => ?_⟩
    dsimp only [Function.comp_apply]
    rw [haff i hi α hα, hL _ _ α]

  
  have hPerInt : ∀ {Γ : ℝ → ℝ × ℝ},
      (∀ θ : ℝ, Γ (θ + 1) = ((Γ θ).1 + 1, (Γ θ).2)) →
      ∀ (θ : ℝ) (k : ℤ), Γ (θ + (k : ℝ)) = ((Γ θ).1 + (k : ℝ), (Γ θ).2) := by
    intro Γ hPer θ k
    refine Int.induction_on k ?_ ?_ ?_
    · simp
    · intro i ih
      push_cast at ih ⊢
      rw [← add_assoc, hPer, ih]
      ext <;> dsimp <;> ring
    · intro i ih
      push_cast at ih ⊢
      have hprev := hPer (θ + (-((i : ℝ)) - 1))
      have harg : θ + (-(i : ℝ) - 1) + 1 = θ + -(i : ℝ) := by ring
      rw [harg, ih] at hprev
      have h1 := congrArg Prod.fst hprev
      have h2 := congrArg Prod.snd hprev
      dsimp only at h1 h2
      ext <;> dsimp <;> linarith

  
  have hShiftBreaks : ∀ {u v c_v : ℝ} {Γ : ℝ → ℝ × ℝ} {ts : List ℝ} (k : ℤ),
      (∀ θ : ℝ, Γ (θ + 1) = ((Γ θ).1 + 1, (Γ θ).2)) →
      wt3IsValidPABreaks u v Γ ts →
      wt3AvoidsGrid Γ ts c_v →
      wt3IsValidPABreaks (u + (k : ℝ)) (v + (k : ℝ)) Γ (ts.map (fun t => t + (k : ℝ))) ∧
      wt3AvoidsGrid Γ (ts.map (fun t => t + (k : ℝ))) c_v := by
    intro u v c_v Γ ts k hPer ⟨hlen, hpw, hhead, hlast, haff⟩ hAvoid
    have hInt := hPerInt hPer
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simpa using hlen
    · rw [List.pairwise_map]
      exact hpw.imp (fun hab => by linarith)
    · rw [List.head?_map, hhead]; rfl
    · rw [List.getLast?_map, hlast]; rfl
    · intro i hi
      dsimp only
      intro α hα
      have hi' : i + 1 < ts.length := by simpa using hi
      have haff_i : Γ ((1 - α) * ts[i]'(Nat.lt_of_succ_lt hi') + α * ts[i + 1]'hi') =
          (1 - α) • Γ (ts[i]'(Nat.lt_of_succ_lt hi')) + α • Γ (ts[i + 1]'hi') :=
        haff i hi' α hα
      simp only [List.getElem_map]
      have hcomb : (1 - α) * (ts[i]'(Nat.lt_of_succ_lt hi') + (k : ℝ)) +
          α * (ts[i + 1]'hi' + (k : ℝ)) =
          ((1 - α) * ts[i]'(Nat.lt_of_succ_lt hi') + α * ts[i + 1]'hi') + (k : ℝ) := by ring
      rw [hcomb, hInt, haff_i, hInt, hInt]
      ext <;> simp <;> ring
    · intro t' ht' m hEq
      rcases List.mem_map.mp ht' with ⟨t, ht, rfl⟩
      rw [hInt] at hEq
      dsimp only at hEq
      exact hAvoid t ht (m - k) (by push_cast; linarith)

  
  
  
  have hPartVert : ∀ β : ℝ → ℝ × ℝ,
      wt2Is1DPAOn (1 / 8) (9 / 8) β →
      β (1 / 8) = (0, 1 / 8) →
      β (9 / 8) = (0, 9 / 8) →
      (∀ z ∈ Set.Ioo (1 / 8 : ℝ) (9 / 8), (β z).2 ∈ Set.Ioo (1 / 8 : ℝ) (9 / 8)) →
      (∀ z₁ ∈ Set.Ico (1 / 8 : ℝ) (9 / 8), ∀ z₂ ∈ Set.Ico (1 / 8 : ℝ) (9 / 8),
        ∀ k : ℤ, β z₁ = ((β z₂).1 + (k : ℝ), (β z₂).2) → z₁ = z₂ ∧ k = 0) →
      ∃ Ψ_v Ψ_v_inv : ℝ × ℝ → ℝ × ℝ,
        wt2IsZ2PAHomeo Ψ_v Ψ_v_inv ∧
        (∀ θ : ℝ, ∀ n : ℤ, Ψ_v (θ, 1 / 8 + (n : ℝ)) = (θ, 1 / 8 + (n : ℝ))) ∧
        (∀ z ∈ Set.Icc (1 / 8 : ℝ) (9 / 8), Ψ_v (β z) = (0, z)) := by
    intro β₀ hPA₀ hb_lo₀ hb_hi₀ hb_in₀ hb_inj₀
    obtain ⟨ts₀, c_v, hcv, hBreaks₀, hAvoid₀⟩ := hGeneric_cv (1 / 8) (9 / 8) β₀ (by norm_num) hPA₀
    have hInd : ∀ N : ℕ, ∀ (β : ℝ → ℝ × ℝ) (ts : List ℝ),
        wt3IsValidPABreaks (1 / 8) (9 / 8) β ts →
        wt3AvoidsGrid β ts c_v →
        wt3CrossCount β ts c_v = N →
        β (1 / 8) = (0, 1 / 8) →
        β (9 / 8) = (0, 9 / 8) →
        (∀ z ∈ Set.Ioo (1 / 8 : ℝ) (9 / 8), (β z).2 ∈ Set.Ioo (1 / 8 : ℝ) (9 / 8)) →
        (∀ z₁ ∈ Set.Ico (1 / 8 : ℝ) (9 / 8), ∀ z₂ ∈ Set.Ico (1 / 8 : ℝ) (9 / 8),
          ∀ k : ℤ, β z₁ = ((β z₂).1 + (k : ℝ), (β z₂).2) → z₁ = z₂ ∧ k = 0) →
        ∃ Ψ_v Ψ_v_inv : ℝ × ℝ → ℝ × ℝ,
          wt2IsZ2PAHomeo Ψ_v Ψ_v_inv ∧
          (∀ θ : ℝ, ∀ n : ℤ, Ψ_v (θ, 1 / 8 + (n : ℝ)) = (θ, 1 / 8 + (n : ℝ))) ∧
          (∀ z ∈ Set.Icc (1 / 8 : ℝ) (9 / 8), Ψ_v (β z) = (0, z)) := by
      intro N
      refine Nat.strong_induction_on N (fun N ih β ts hBreaks hAvoid hCnt hb_lo hb_hi hb_in hb_inj => ?_)
      have hPA_β : wt2Is1DPAOn (1 / 8) (9 / 8) β :=
        hPA_of_breaks (1 / 8) (9 / 8) β ts (by norm_num) hBreaks
      have hb_lo1 : (β (1 / 8)).1 = 0 := by rw [hb_lo]
      have hb_hi1 : (β (9 / 8)).1 = 0 := by rw [hb_hi]
      rcases hArc_dich (1 / 8) (9 / 8) c_v β ts (by norm_num) hcv hBreaks hAvoid hb_lo1 hb_hi1 with
        ⟨_, hInBand⟩ | ⟨_, t_prev, t_in, t_out, t_next, m₀, σ_side,
          hprev_ge, hprev_lt, hout_lt, hnext_le, hExc, hAff_in, hAff_out,
          hNeg_prev, hNeg_next, hMin⟩
      · exact hBase_vert c_v β hcv hPA_β hb_lo hb_hi hb_in hb_inj hInBand
      · obtain ⟨htin_lt_out, hExc_sub, hσ_side, htin_x, htout_x, hExc_int⟩ := hExc
        have htin_mem_Ioo : t_in ∈ Set.Ioo (1 / 8 : ℝ) (9 / 8) :=
          hExc_sub ⟨le_rfl, le_of_lt htin_lt_out⟩
        have htout_mem_Ioo : t_out ∈ Set.Ioo (1 / 8 : ℝ) (9 / 8) :=
          hExc_sub ⟨le_of_lt htin_lt_out, le_rfl⟩
        
        let v_prev : ℝ := -(σ_side * ((β t_prev).1 - ((m₀ : ℝ) + c_v)))
        have hv_prev_pos : 0 < v_prev := by dsimp [v_prev]; linarith
        let u_a : ℝ := min (1 / 2) (1 / (2 * v_prev + 1))
        have hu_a_pos : 0 < u_a := lt_min (by norm_num) (div_pos one_pos (by linarith))
        have hu_a_le : u_a ≤ 1 / 2 := min_le_left _ _
        let t_a0 : ℝ := (1 - (1 - u_a)) * t_prev + (1 - u_a) * t_in
        have ht_a0_gt_prev : t_prev < t_a0 := by dsimp [t_a0]; nlinarith
        have ht_a0_lt_in : t_a0 < t_in := by dsimp [t_a0]; nlinarith
        have ht_a0_gt_lo : (1 / 8 : ℝ) < t_a0 := lt_of_le_of_lt hprev_ge ht_a0_gt_prev

        let v_next : ℝ := -(σ_side * ((β t_next).1 - ((m₀ : ℝ) + c_v)))
        have hv_next_pos : 0 < v_next := by dsimp [v_next]; linarith
        let u_b : ℝ := min (1 / 2) (1 / (2 * v_next + 1))
        have hu_b_pos : 0 < u_b := lt_min (by norm_num) (div_pos one_pos (by linarith))
        have hu_b_le : u_b ≤ 1 / 2 := min_le_left _ _
        let t_b0 : ℝ := (1 - u_b) * t_out + u_b * t_next
        have ht_b0_gt_out : t_out < t_b0 := by dsimp [t_b0]; nlinarith
        have ht_b0_lt_next : t_b0 < t_next := by dsimp [t_b0]; nlinarith
        have ht_b0_lt_hi : t_b0 < 9 / 8 := lt_of_lt_of_le ht_b0_lt_next hnext_le

        have hAff_a0 : ∀ α ∈ Set.Icc (0 : ℝ) 1,
            β ((1 - α) * t_a0 + α * t_in) = (1 - α) • β t_a0 + α • β t_in := by
          have hr : 1 - u_a ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          have hs : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
          intro α hα
          have h := hAffSub hAff_in hr hs α hα
          simpa [t_a0] using h

        have hAff_b0 : ∀ α ∈ Set.Icc (0 : ℝ) 1,
            β ((1 - α) * t_out + α * t_b0) = (1 - α) • β t_out + α • β t_b0 := by
          have hr : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
          have hs : u_b ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hu_b_pos, by linarith⟩
          intro α hα
          have h := hAffSub hAff_out hr hs α hα
          simpa [t_b0] using h

        have hVal_a0 : β t_a0 = u_a • β t_prev + (1 - u_a) • β t_in := by
          have h := hAff_in (1 - u_a) ⟨by linarith, by linarith⟩
          convert h using 2; ring
        have hVal_b0 : β t_b0 = (1 - u_b) • β t_out + u_b • β t_next :=
          hAff_out u_b ⟨le_of_lt hu_b_pos, by linarith⟩

        have hNorm_a0 : -1 < σ_side * ((β t_a0).1 - ((m₀ : ℝ) + c_v)) ∧
            σ_side * ((β t_a0).1 - ((m₀ : ℝ) + c_v)) < 0 := by
          have h1 : σ_side * ((β t_a0).1 - ((m₀ : ℝ) + c_v)) = -u_a * v_prev := by
            rw [hVal_a0]; dsimp [v_prev]; simp [htin_x]; ring
          rw [h1]
          have hle : u_a ≤ 1 / (2 * v_prev + 1) := min_le_right _ _
          have hdenom : 0 < 2 * v_prev + 1 := by linarith
          have hprod : u_a * (2 * v_prev + 1) ≤ 1 := (le_div_iff₀ hdenom).mp hle
          exact ⟨by nlinarith, by nlinarith⟩

        have hNorm_b0 : -1 < σ_side * ((β t_b0).1 - ((m₀ : ℝ) + c_v)) ∧
            σ_side * ((β t_b0).1 - ((m₀ : ℝ) + c_v)) < 0 := by
          have h1 : σ_side * ((β t_b0).1 - ((m₀ : ℝ) + c_v)) = -u_b * v_next := by
            rw [hVal_b0]; dsimp [v_next]; simp [htout_x]; ring
          rw [h1]
          have hle : u_b ≤ 1 / (2 * v_next + 1) := min_le_right _ _
          have hdenom : 0 < 2 * v_next + 1 := by linarith
          have hprod : u_b * (2 * v_next + 1) ≤ 1 := (le_div_iff₀ hdenom).mp hle
          exact ⟨by nlinarith, by nlinarith⟩

        have hAvoid_pt_of_in : ∀ {x : ℝ}, -1 < σ_side * (x - ((m₀ : ℝ) + c_v)) →
            σ_side * (x - ((m₀ : ℝ) + c_v)) < 0 → ∀ m : ℤ, x ≠ (m : ℝ) + c_v := by
          intro x hlo hhi m hEq
          rw [hEq] at hlo hhi
          rcases hσ_side with rfl | rfl
          · have h1 : (-1 : ℝ) < ((m - m₀ : ℤ) : ℝ) := by push_cast; linarith
            have h2 : ((m - m₀ : ℤ) : ℝ) < 0 := by push_cast; linarith
            have hz1 : (-1 : ℤ) < m - m₀ := by exact_mod_cast h1
            have hz2 : m - m₀ < 0 := by exact_mod_cast h2
            omega
          · have h1 : (-1 : ℝ) < ((m₀ - m : ℤ) : ℝ) := by push_cast; linarith
            have h2 : ((m₀ - m : ℤ) : ℝ) < 0 := by push_cast; linarith
            have hz1 : (-1 : ℤ) < m₀ - m := by exact_mod_cast h1
            have hz2 : m₀ - m < 0 := by exact_mod_cast h2
            omega

        have hAvoid_0 : ∀ m : ℤ, (0 : ℝ) ≠ (m : ℝ) + c_v := by
          intro m hEq
          by_cases hm : m ≤ -1
          · have hmr : (m : ℝ) ≤ -1 := by exact_mod_cast hm
            linarith [hcv.2]
          · have hm0 : 0 ≤ m := by omega
            have hmr : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
            linarith [hcv.1]

        
        have hy_ne : (β t_in).2 ≠ (β t_out).2 := by
          intro hy_eq
          have hEq : β t_in = ((β t_out).1 + ((0 : ℤ) : ℝ), (β t_out).2) := by
            ext <;> simp [htin_x, htout_x, hy_eq]
          have h := (hb_inj t_in ⟨le_of_lt htin_mem_Ioo.1, htin_mem_Ioo.2⟩
            t_out ⟨le_of_lt htout_mem_Ioo.1, htout_mem_Ioo.2⟩ 0 hEq).1
          linarith
        have hy_span_lt1 : |(β t_out).2 - (β t_in).2| < 1 := by
          have h1 := hb_in t_in htin_mem_Ioo
          have h2 := hb_in t_out htout_mem_Ioo
          rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
        have hy_in_strip : ∀ t ∈ Set.Icc t_in t_out, (β t).2 ∈ Set.Ioo (1 / 8 : ℝ) (9 / 8) :=
          fun t ht => hb_in t (hExc_sub ht)

        
        let Φ_align : ℝ × ℝ → ℝ × ℝ := fun p =>
          if 0 ≤ σ_side then (p.1 - ((m₀ : ℝ) + c_v), p.2)
          else (((m₀ : ℝ) + c_v) - p.1, ((1 / 8 : ℝ) + (9 / 8 : ℝ)) - p.2)
        let Φ_align_inv : ℝ × ℝ → ℝ × ℝ := fun q =>
          if 0 ≤ σ_side then (q.1 + ((m₀ : ℝ) + c_v), q.2)
          else (((m₀ : ℝ) + c_v) - q.1, ((1 / 8 : ℝ) + (9 / 8 : ℝ)) - q.2)
        have hAlign_left : ∀ p, Φ_align_inv (Φ_align p) = p := by
          intro p
          rcases hσ_side with rfl | rfl <;> ext <;> simp [Φ_align, Φ_align_inv] <;> norm_num <;> ring
        have hAlign_inj : Function.Injective Φ_align := Function.LeftInverse.injective hAlign_left
        have hAlign_fst : ∀ p : ℝ × ℝ, (Φ_align p).1 = σ_side * (p.1 - ((m₀ : ℝ) + c_v)) := by
          intro p
          rcases hσ_side with rfl | rfl <;> simp [Φ_align] <;> norm_num <;> ring
        have hAlign_ydiff : ∀ p q : ℝ × ℝ, |(Φ_align p).2 - (Φ_align q).2| = |p.2 - q.2| := by
          intro p q
          rcases hσ_side with rfl | rfl <;> simp [Φ_align] <;> norm_num
          exact abs_sub_comm q.2 p.2
        have hAlign_aff : ∀ p q : ℝ × ℝ, ∀ α : ℝ,
            Φ_align ((1 - α) • p + α • q) = (1 - α) • Φ_align p + α • Φ_align q := by
          intro p q α
          rcases hσ_side with rfl | rfl <;> ext <;> simp [Φ_align] <;> norm_num <;> ring
        have hAlign_cont : Continuous Φ_align := by
          by_cases h : 0 ≤ σ_side <;> simp only [Φ_align, h, ↓reduceIte]
          · exact (continuous_fst.sub continuous_const).prodMk continuous_snd
          · exact (continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)

        obtain ⟨ts_A, hBreaks_A, _⟩ := hPA_restrict (1 / 8) (9 / 8) t_in t_out c_v β ts
          (le_of_lt htin_mem_Ioo.1) htin_lt_out (le_of_lt htout_mem_Ioo.2) hBreaks
        have hBreaks_A_align : wt3IsValidPABreaks t_in t_out (Φ_align ∘ β) ts_A :=
          hBreaksPostAff Φ_align hAlign_aff hBreaks_A
        have hInj_A_align : Set.InjOn (Φ_align ∘ β) (Set.Icc t_in t_out) := by
          intro z₁ hz₁ z₂ hz₂ hEq
          have hb_eq : β z₁ = β z₂ := hAlign_inj hEq
          have hz₁' := hExc_sub hz₁
          have hz₂' := hExc_sub hz₂
          exact (hb_inj z₁ ⟨le_of_lt hz₁'.1, hz₁'.2⟩ z₂ ⟨le_of_lt hz₂'.1, hz₂'.2⟩ 0
            (by simpa using hb_eq)).1

        obtain ⟨hA_len3, hA_simple, _, hA_segs, hD_comp, _, hD_x, hD_x0, hD_y, hSubTrap, _⟩ :=
          hTrap t_in t_out 1 (Φ_align ∘ β) ts_A htin_lt_out le_rfl hBreaks_A_align hInj_A_align
            (by dsimp; rw [hAlign_fst, htin_x]; ring)
            (by dsimp; rw [hAlign_fst, htout_x]; ring)
            (fun hEq => hy_ne (by
              dsimp only [Function.comp_apply] at hEq
              have := hAlign_ydiff (β t_in) (β t_out)
              rw [hEq, sub_self, abs_zero, eq_comm, abs_eq_zero, sub_eq_zero] at this
              exact this))
            (fun t ht => by dsimp; rw [hAlign_fst]; exact hExc_int t ht)

        let A : List (ℝ × ℝ) := ts_A.map (Φ_align ∘ β)
        have hD_strip : jordanDisk2D A ⊆ Set.univ ×ˢ Set.Ioo (1 / 8 : ℝ) (9 / 8) := by
          refine hD_y (1 / 8) (9 / 8) (fun t ht => ?_)
          have hy := hy_in_strip t ht
          rcases hσ_side with rfl | rfl <;> simp [Φ_align] <;> norm_num <;>
            exact ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩

        have hD_disj_Z2 : ∀ k n : ℤ, (k ≠ 0 ∨ n ≠ 0) →
            Disjoint (jordanDisk2D A)
              ((fun p : ℝ × ℝ => (p.1 + (k : ℝ), p.2 + (n : ℝ))) '' jordanDisk2D A) := by
          intro k n hkn
          rw [Set.disjoint_left]
          rintro p hp ⟨q, hq, rfl⟩
          rcases hkn with hk | hn
          · have hp_x := hD_x hp
            have hq_x := hD_x hq
            have h1 : (-1 : ℝ) < (k : ℝ) := by linarith [hp_x.1, hq_x.2]
            have h2 : (k : ℝ) < 1 := by linarith [hp_x.2, hq_x.1]
            have hk1 : (-1 : ℤ) < k := by exact_mod_cast h1
            have hk2 : k < 1 := by exact_mod_cast h2
            omega
          · have hp_y := (hD_strip hp).2
            have hq_y := (hD_strip hq).2
            have h1 : (-1 : ℝ) < (n : ℝ) := by linarith [hp_y.1, hq_y.2]
            have h2 : (n : ℝ) < 1 := by linarith [hp_y.2, hq_y.1]
            have hn1 : (-1 : ℤ) < n := by exact_mod_cast h1
            have hn2 : n < 1 := by exact_mod_cast h2
            omega

        
        have hContOn_align_β : ContinuousOn (Φ_align ∘ β) (Set.Icc (1 / 8 : ℝ) (9 / 8)) :=
          hAlign_cont.comp_continuousOn hPA_β.1
        obtain ⟨z_max, _, hz_max⟩ := isCompact_Icc.exists_isMaxOn
          ⟨1 / 8, by norm_num⟩ (continuous_abs.comp continuous_fst |>.comp_continuousOn hContOn_align_β)
        have hz_max_le : ∀ z ∈ Set.Icc (1 / 8 : ℝ) (9 / 8),
            |(Φ_align (β z)).1| ≤ |(Φ_align (β z_max)).1| := isMaxOn_iff.mp hz_max
        let M : ℕ := (Int.ceil |(Φ_align (β z_max)).1|).toNat + 2
        have hBound_M : ∀ z ∈ Set.Icc (1 / 8 : ℝ) (9 / 8), |(Φ_align (β z)).1| + 2 ≤ (M : ℝ) := by
          intro z hz
          have h1 := hz_max_le z hz
          have h2 : |(Φ_align (β z_max)).1| ≤ (Int.ceil |(Φ_align (β z_max)).1| : ℝ) :=
            Int.le_ceil _
          have hnn : 0 ≤ Int.ceil |(Φ_align (β z_max)).1| :=
            Int.ceil_nonneg (abs_nonneg _)
          have h3 : ((Int.ceil |(Φ_align (β z_max)).1|).toNat : ℝ) =
              (Int.ceil |(Φ_align (β z_max)).1| : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hnn
          dsimp [M]; push_cast; linarith

        let S_k : Finset ℤ := (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0
        let K_forbid : Set (ℝ × ℝ) :=
          ((Φ_align ∘ β) '' Set.Icc (1 / 8 : ℝ) t_a0) ∪
          ((Φ_align ∘ β) '' Set.Icc t_b0 (9 / 8 : ℝ)) ∪
          (⋃ k ∈ S_k,
            (fun p : ℝ × ℝ => (p.1 - (k : ℝ), p.2)) ''
              ((Φ_align ∘ β) '' Set.Icc (1 / 8 : ℝ) (9 / 8)))

        have hComp_Kforbid : IsCompact K_forbid := by
          refine ((isCompact_Icc.image_of_continuousOn
            (hContOn_align_β.mono (Set.Icc_subset_Icc_right (by linarith [htout_mem_Ioo.2])))).union
            (isCompact_Icc.image_of_continuousOn
              (hContOn_align_β.mono (Set.Icc_subset_Icc_left (by linarith [htin_mem_Ioo.1]))))).union ?_
          exact S_k.isCompact_biUnion (fun k _ =>
            (isCompact_Icc.image_of_continuousOn hContOn_align_β).image
              ((continuous_fst.sub continuous_const).prodMk continuous_snd))

        have hEnd_not_D_lo : ∀ k : ℝ,
            ((Φ_align (β (1 / 8))).1 - k, (Φ_align (β (1 / 8))).2) ∉ jordanDisk2D A := by
          intro k hmem
          have hy := (hD_strip hmem).2
          rw [hb_lo] at hy
          rcases hσ_side with rfl | rfl <;> simp [Φ_align] at hy <;> norm_num at hy <;> linarith
        have hEnd_not_D_hi : ∀ k : ℝ,
            ((Φ_align (β (9 / 8))).1 - k, (Φ_align (β (9 / 8))).2) ∉ jordanDisk2D A := by
          intro k hmem
          have hy := (hD_strip hmem).2
          rw [hb_hi] at hy
          rcases hσ_side with rfl | rfl <;> simp [Φ_align] at hy <;> norm_num at hy <;> linarith

        have hDisj_D_Kforbid : Disjoint (jordanDisk2D A) K_forbid := by
          rw [Set.disjoint_right]
          intro q hq hqD
          rcases hq with (hq_left | hq_right) | hq_shift
          · rcases hq_left with ⟨s₀, hs₀, rfl⟩
            obtain ⟨ts_sub, hBr_sub, hAv_sub_imp⟩ :=
              hPA_restrict (1 / 8) (9 / 8) (1 / 8) t_a0 c_v β ts
                le_rfl ht_a0_gt_lo (by linarith [htout_mem_Ioo.2]) hBreaks
            have hAv_sub : wt3AvoidsGrid β ts_sub c_v :=
              hAv_sub_imp hAvoid (by rw [hb_lo1]; exact hAvoid_0)
                (hAvoid_pt_of_in hNorm_a0.1 hNorm_a0.2)
            obtain ⟨s₁, s₂, hs1_gt, hs12, hs2_lt, hs1_0, hs2_0, hs_in, hspan_lt⟩ :=
              hSubTrap (1 / 8) t_a0 (Φ_align ∘ β) ts_sub ht_a0_gt_lo
                (hBreaksPostAff Φ_align hAlign_aff hBr_sub)
                (fun s hs h0 => by
                  dsimp only [Function.comp_apply] at h0
                  rw [hAlign_fst] at h0
                  have hne : σ_side ≠ 0 := by rcases hσ_side with rfl | rfl <;> norm_num
                  have h0' := (mul_eq_zero.mp h0).resolve_left hne
                  exact hAv_sub s hs m₀ (by linarith))
                (by
                  rw [Set.disjoint_left]
                  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hEq⟩
                  have hb_eq : β s = β t := hAlign_inj hEq.symm
                  have hs_Ico : s ∈ Set.Ico (1 / 8 : ℝ) (9 / 8) :=
                    ⟨hs.1, by linarith [hs.2, ht_a0_lt_in, htin_lt_out, htout_mem_Ioo.2]⟩
                  have ht_Ico : t ∈ Set.Ico (1 / 8 : ℝ) (9 / 8) :=
                    ⟨le_of_lt (hExc_sub ht).1, (hExc_sub ht).2⟩
                  have hst := (hb_inj s hs_Ico t ht_Ico 0 (by simpa using hb_eq)).1
                  linarith [hs.2, ht.1])
                (by simpa using hEnd_not_D_lo 0)
                (fun hmem => by
                  have hx := (hD_x hmem).1
                  dsimp only [Function.comp_apply] at hx
                  rw [hAlign_fst] at hx
                  linarith [hNorm_a0.2])
                ⟨s₀, hs₀, hqD⟩
            have hExc' : wt3IsExcursion (Set.Ioo (1 / 8 : ℝ) (9 / 8)) β c_v s₁ s₂ m₀ σ_side := by
              refine ⟨hs12, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2, ht_a0_lt_in, htin_lt_out, htout_mem_Ioo.2]⟩,
                hσ_side, ?_, ?_, ?_⟩
              · dsimp only [Function.comp_apply] at hs1_0
                rw [hAlign_fst] at hs1_0
                rcases hσ_side with rfl | rfl <;> linarith
              · dsimp only [Function.comp_apply] at hs2_0
                rw [hAlign_fst] at hs2_0
                rcases hσ_side with rfl | rfl <;> linarith
              · intro t ht
                simpa [Function.comp_apply, hAlign_fst] using hs_in t ht
            dsimp only [Function.comp_apply] at hspan_lt
            rw [hAlign_ydiff, hAlign_ydiff] at hspan_lt
            linarith [hMin s₁ s₂ m₀ σ_side hExc']
          · rcases hq_right with ⟨s₀, hs₀, rfl⟩
            obtain ⟨ts_sub, hBr_sub, hAv_sub_imp⟩ :=
              hPA_restrict (1 / 8) (9 / 8) t_b0 (9 / 8) c_v β ts
                (by linarith [htin_mem_Ioo.1]) ht_b0_lt_hi le_rfl hBreaks
            have hAv_sub : wt3AvoidsGrid β ts_sub c_v :=
              hAv_sub_imp hAvoid (hAvoid_pt_of_in hNorm_b0.1 hNorm_b0.2)
                (by rw [hb_hi1]; exact hAvoid_0)
            obtain ⟨s₁, s₂, hs1_gt, hs12, hs2_lt, hs1_0, hs2_0, hs_in, hspan_lt⟩ :=
              hSubTrap t_b0 (9 / 8) (Φ_align ∘ β) ts_sub ht_b0_lt_hi
                (hBreaksPostAff Φ_align hAlign_aff hBr_sub)
                (fun s hs h0 => by
                  dsimp only [Function.comp_apply] at h0
                  rw [hAlign_fst] at h0
                  have hne : σ_side ≠ 0 := by rcases hσ_side with rfl | rfl <;> norm_num
                  have h0' := (mul_eq_zero.mp h0).resolve_left hne
                  exact hAv_sub s hs m₀ (by linarith))
                (by
                  rw [Set.disjoint_left]
                  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hEq⟩
                  have hb_eq : β s = β t := hAlign_inj hEq.symm
                  rcases lt_or_eq_of_le hs.2 with hs_lt | rfl
                  · have hs_Ico : s ∈ Set.Ico (1 / 8 : ℝ) (9 / 8) :=
                      ⟨by linarith [htin_mem_Ioo.1, htin_lt_out, ht_b0_gt_out, hs.1], hs_lt⟩
                    have ht_Ico : t ∈ Set.Ico (1 / 8 : ℝ) (9 / 8) :=
                      ⟨le_of_lt (hExc_sub ht).1, (hExc_sub ht).2⟩
                    have hst := (hb_inj s hs_Ico t ht_Ico 0 (by simpa using hb_eq)).1
                    linarith [hs.1, ht.2]
                  · have hy_t := (hy_in_strip t ht).2
                    have hy_98 : (β (9 / 8)).2 = 9 / 8 := by rw [hb_hi]
                    rw [← hb_eq, hy_98] at hy_t
                    linarith)
                (fun hmem => by
                  have hx := (hD_x hmem).1
                  dsimp only [Function.comp_apply] at hx
                  rw [hAlign_fst] at hx
                  linarith [hNorm_b0.2])
                (by simpa using hEnd_not_D_hi 0)
                ⟨s₀, hs₀, hqD⟩
            have hExc' : wt3IsExcursion (Set.Ioo (1 / 8 : ℝ) (9 / 8)) β c_v s₁ s₂ m₀ σ_side := by
              refine ⟨hs12, fun t ht => ⟨by linarith [htin_mem_Ioo.1, htin_lt_out, ht_b0_gt_out, ht.1], by linarith [ht.2]⟩,
                hσ_side, ?_, ?_, ?_⟩
              · dsimp only [Function.comp_apply] at hs1_0
                rw [hAlign_fst] at hs1_0
                rcases hσ_side with rfl | rfl <;> linarith
              · dsimp only [Function.comp_apply] at hs2_0
                rw [hAlign_fst] at hs2_0
                rcases hσ_side with rfl | rfl <;> linarith
              · intro t ht
                simpa [Function.comp_apply, hAlign_fst] using hs_in t ht
            dsimp only [Function.comp_apply] at hspan_lt
            rw [hAlign_ydiff, hAlign_ydiff] at hspan_lt
            linarith [hMin s₁ s₂ m₀ σ_side hExc']
          · simp only [Set.mem_iUnion] at hq_shift
            rcases hq_shift with ⟨k, hk_mem, _, ⟨s₀, hs₀, rfl⟩, rfl⟩
            have hk_ne : k ≠ 0 := (Finset.mem_erase.mp hk_mem).1
            let σ_k : ℝ → ℝ × ℝ := fun s => ((Φ_align (β s)).1 - (k : ℝ), (Φ_align (β s)).2)
            let k_sgn : ℤ := if 0 ≤ σ_side then k else -k
            have hk_sgn_ne : k_sgn ≠ 0 := by
              dsimp [k_sgn]; split_ifs <;> omega
            have hσk_fst : ∀ s : ℝ, (σ_k s).1 =
                σ_side * ((β s).1 - (((m₀ + k_sgn : ℤ) : ℝ) + c_v)) := by
              intro s
              dsimp [σ_k, k_sgn]
              rw [hAlign_fst]
              rcases hσ_side with rfl | rfl <;> simp <;> norm_num <;> push_cast <;> ring
            obtain ⟨s₁, s₂, hs1_gt, hs12, hs2_lt, hs1_0, hs2_0, hs_in, hspan_lt⟩ :=
              hSubTrap (1 / 8) (9 / 8) σ_k ts (by norm_num)
                (hBreaksPostAff (fun p => (p.1 - (k : ℝ), p.2))
                  (fun p q α => by ext <;> simp <;> ring)
                  (hBreaksPostAff Φ_align hAlign_aff hBreaks))
                (fun s hs h0 => by
                  rw [hσk_fst] at h0
                  have hne : σ_side ≠ 0 := by rcases hσ_side with rfl | rfl <;> norm_num
                  have h0' := (mul_eq_zero.mp h0).resolve_left hne
                  exact hAvoid s hs (m₀ + k_sgn) (by linarith))
                (by
                  rw [Set.disjoint_left]
                  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hEq⟩
                  have hEq1 := congrArg Prod.fst hEq
                  have hEq2 := congrArg Prod.snd hEq
                  dsimp only [σ_k, Function.comp_apply] at hEq1 hEq2
                  have hy_st : (β s).2 = (β t).2 := by
                    have hd := hAlign_ydiff (β s) (β t)
                    rw [hEq2, sub_self, abs_zero, eq_comm, abs_eq_zero, sub_eq_zero] at hd
                    exact hd
                  rcases lt_or_eq_of_le hs.2 with hs_lt | rfl
                  · have hx_st : (β s).1 = (β t).1 + (k_sgn : ℝ) := by
                      rw [hAlign_fst, hAlign_fst] at hEq1
                      dsimp [k_sgn]
                      rcases hσ_side with rfl | rfl <;> simp <;> norm_num <;> linarith
                    have ht_Ico : t ∈ Set.Ico (1 / 8 : ℝ) (9 / 8) :=
                      ⟨le_of_lt (hExc_sub ht).1, (hExc_sub ht).2⟩
                    have h := (hb_inj s ⟨hs.1, hs_lt⟩ t ht_Ico k_sgn (Prod.ext hx_st hy_st)).2
                    exact hk_sgn_ne h
                  · have hy_t := (hy_in_strip t ht).2
                    rw [← hy_st, hb_hi] at hy_t
                    linarith)
                (hEnd_not_D_lo (k : ℝ))
                (hEnd_not_D_hi (k : ℝ))
                ⟨s₀, hs₀, hqD⟩
            have hExc' : wt3IsExcursion (Set.Ioo (1 / 8 : ℝ) (9 / 8)) β c_v
                s₁ s₂ (m₀ + k_sgn) σ_side := by
              refine ⟨hs12, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩,
                hσ_side, ?_, ?_, ?_⟩
              · rw [hσk_fst] at hs1_0
                rcases hσ_side with rfl | rfl <;> linarith
              · rw [hσk_fst] at hs2_0
                rcases hσ_side with rfl | rfl <;> linarith
              · intro t ht
                simpa [hσk_fst] using hs_in t ht
            have hspan_eq : |(σ_k s₂).2 - (σ_k s₁).2| = |(β s₂).2 - (β s₁).2| :=
              hAlign_ydiff (β s₂) (β s₁)
            dsimp only [Function.comp_apply] at hspan_lt
            rw [hspan_eq, hAlign_ydiff] at hspan_lt
            linarith [hMin s₁ s₂ (m₀ + k_sgn) σ_side hExc']

        
        obtain ⟨δ, a_in, b_out, K_supp, Ψ₁, Ψ₁_inv,
            hδ, ha_in_gt, ha_in_lt, hb_out_gt, hb_out_lt,
            _, hKsupp_x, hKsupp_y, hKsupp_disj,
            hPA_Ψ₁, hΨ₁_strip_fix, hΨ₁_supp_fix_raw,
            hΨ₁_ain, hΨ₁_bout, hCollar_lt_raw, ⟨m_c, hPushed_in⟩⟩ :=
          hMiter c_v t_a0 t_in t_out t_b0 (1 / 8) (9 / 8) σ_side m₀ β ts_A K_forbid
            hcv hσ_side (by norm_num) ht_a0_lt_in htin_lt_out ht_b0_gt_out
            hBreaks_A htin_x htout_x hy_ne hy_span_lt1 hExc_int hy_in_strip
            hAff_a0 hAff_b0 hNorm_a0.2 hNorm_b0.2
            hA_len3 hA_simple hA_segs hD_comp hD_strip hD_x hD_x0 hD_disj_Z2
            hComp_Kforbid hDisj_D_Kforbid
        have hΨ₁_supp_fix : ∀ p : ℝ × ℝ,
            (∀ k n : ℤ, ((Φ_align p).1 - (k : ℝ), (Φ_align p).2 - (n : ℝ)) ∉ K_supp) →
            Ψ₁ p = p := hΨ₁_supp_fix_raw
        have hCollar_lt : ∀ t ∈ Set.Ioo t_a0 a_in ∪ Set.Ioo b_out t_b0,
            (Φ_align (β t)).1 < -2 * δ := hCollar_lt_raw

        have hΨ₁_lines : ∀ θ : ℝ, ∀ n : ℤ,
            Ψ₁ (θ, 1 / 8 + (n : ℝ)) = (θ, 1 / 8 + (n : ℝ)) := by
          intro θ n
          apply hΨ₁_strip_fix
          intro m ⟨hlo, hhi⟩
          dsimp only at hlo hhi
          by_cases hle : n ≤ m
          · have hnm : (n : ℝ) ≤ (m : ℝ) := Int.cast_le.mpr hle
            linarith
          · have hgt : m + 1 ≤ n := by omega
            have hmn : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
            linarith

        
        have hΨ₁_fix_inactive : ∀ z ∈ Set.Icc (1 / 8 : ℝ) a_in ∪ Set.Icc b_out (9 / 8 : ℝ),
            Ψ₁ (β z) = β z := by
          intro z hz
          have hz_full : z ∈ Set.Icc (1 / 8 : ℝ) (9 / 8) := by
            rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨h1, by linarith [htout_mem_Ioo.2]⟩
            · exact ⟨by linarith [htin_mem_Ioo.1], h2⟩
          by_cases hz_lo : z = 1 / 8
          · rw [hz_lo, hb_lo]
            simpa using hΨ₁_lines 0 0
          · by_cases hz_hi : z = 9 / 8
            · rw [hz_hi, hb_hi]
              have h := hΨ₁_lines 0 1; norm_num at h; exact h
            · by_cases hz_a : z = a_in
              · rw [hz_a]; exact hΨ₁_ain
              · by_cases hz_b : z = b_out
                · rw [hz_b]; exact hΨ₁_bout
                · have hz_Ioo : z ∈ Set.Ioo (1 / 8 : ℝ) (9 / 8) :=
                    ⟨lt_of_le_of_ne hz_full.1 (Ne.symm hz_lo),
                     lt_of_le_of_ne hz_full.2 hz_hi⟩
                  have hy_z : (Φ_align (β z)).2 ∈ Set.Ioo (1 / 8 : ℝ) (9 / 8) := by
                    have hy := hb_in z hz_Ioo
                    rcases hσ_side with rfl | rfl <;> simp [Φ_align] <;> norm_num <;>
                      exact ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
                  apply hΨ₁_supp_fix
                  intro k n hInK
                  by_cases hn0 : n = 0
                  · subst hn0
                    simp only [Int.cast_zero, sub_zero] at hInK
                    by_cases hk0 : k = 0
                    · subst hk0
                      simp only [Int.cast_zero, sub_zero] at hInK
                      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
                      · rcases le_or_gt z t_a0 with hz_le_a0 | hz_gt_a0
                        · exact Set.disjoint_left.mp hKsupp_disj hInK
                            (Or.inl (Or.inl ⟨z, ⟨h1, hz_le_a0⟩, rfl⟩))
                        · have hlt := hCollar_lt z (Or.inl ⟨hz_gt_a0, lt_of_le_of_ne h2 hz_a⟩)
                          linarith [(hKsupp_x hInK).1]
                      · rcases lt_or_ge z t_b0 with hz_lt_b0 | hz_ge_b0
                        · have hlt := hCollar_lt z (Or.inr ⟨lt_of_le_of_ne h1 (Ne.symm hz_b), hz_lt_b0⟩)
                          linarith [(hKsupp_x hInK).1]
                        · exact Set.disjoint_left.mp hKsupp_disj hInK
                            (Or.inl (Or.inr ⟨z, ⟨hz_ge_b0, h2⟩, rfl⟩))
                    · by_cases hk_bound : -(M : ℤ) ≤ k ∧ k ≤ (M : ℤ)
                      · have hk_Sk : k ∈ S_k :=
                          Finset.mem_erase.mpr ⟨hk0, Finset.mem_Icc.mpr hk_bound⟩
                        exact Set.disjoint_left.mp hKsupp_disj hInK
                          (Or.inr (Set.mem_biUnion hk_Sk ⟨Φ_align (β z), ⟨z, hz_full, rfl⟩, rfl⟩))
                      · have hbm := hBound_M z hz_full
                        have hkx : -2 * δ ≤ (Φ_align (β z)).1 - (k : ℝ) ∧
                            (Φ_align (β z)).1 - (k : ℝ) ≤ 1 - 3 * δ := hKsupp_x hInK
                        rcases abs_le.mp (show |(Φ_align (β z)).1| ≤ (M : ℝ) - 2 by linarith) with
                          ⟨hx_lo, hx_hi⟩
                        by_cases hkle : k < -(M : ℤ)
                        · have hk_le' : k ≤ -(M : ℤ) - 1 := by omega
                          have hkr : (k : ℝ) ≤ -(M : ℝ) - 1 := by exact_mod_cast hk_le'
                          linarith [hkx.2, hδ.1]
                        · have hk_gt : (M : ℤ) + 1 ≤ k := by omega
                          have hkr : (M : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_gt
                          linarith [hkx.1, hδ.2]
                  · have hy_k : (Φ_align (β z)).2 - (n : ℝ) ∈ Set.Ioo (1 / 8 : ℝ) (9 / 8) :=
                      (hKsupp_y hInK).2
                    by_cases hn_pos : 1 ≤ n
                    · have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
                      linarith [hy_k.1, hy_z.2]
                    · have hn_neg : n ≤ -1 := by omega
                      have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast hn_neg
                      linarith [hy_k.2, hy_z.1]

        
        have ha_lt_b : a_in < b_out := lt_trans ha_in_lt (lt_trans htin_lt_out hb_out_gt)
        have hNorm_ain : -1 < σ_side * ((β a_in).1 - ((m₀ : ℝ) + c_v)) ∧
            σ_side * ((β a_in).1 - ((m₀ : ℝ) + c_v)) < 0 := by
          let α_a : ℝ := (a_in - t_a0) / (t_in - t_a0)
          have hden : 0 < t_in - t_a0 := by linarith
          have hα0 : 0 < α_a := div_pos (by linarith) hden
          have hα1 : α_a < 1 := (div_lt_one hden).mpr (by linarith)
          have heq_t : (1 - α_a) * t_a0 + α_a * t_in = a_in := by
            dsimp [α_a]; field_simp [ne_of_gt hden]; ring
          have hval := hAff_a0 α_a ⟨le_of_lt hα0, le_of_lt hα1⟩
          rw [heq_t] at hval
          have h1 : σ_side * ((β a_in).1 - ((m₀ : ℝ) + c_v)) =
              (1 - α_a) * (σ_side * ((β t_a0).1 - ((m₀ : ℝ) + c_v))) := by
            rw [hval]; simp [htin_x]; ring
          rw [h1]
          exact ⟨by nlinarith [hNorm_a0.1, hNorm_a0.2], by nlinarith [hNorm_a0.2]⟩

        have hNorm_bout : -1 < σ_side * ((β b_out).1 - ((m₀ : ℝ) + c_v)) ∧
            σ_side * ((β b_out).1 - ((m₀ : ℝ) + c_v)) < 0 := by
          let α_b : ℝ := (b_out - t_out) / (t_b0 - t_out)
          have hden : 0 < t_b0 - t_out := by linarith
          have hα0 : 0 < α_b := div_pos (by linarith) hden
          have hα1 : α_b < 1 := (div_lt_one hden).mpr (by linarith)
          have heq_t : (1 - α_b) * t_out + α_b * t_b0 = b_out := by
            dsimp [α_b]; field_simp [ne_of_gt hden]; ring
          have hval := hAff_b0 α_b ⟨le_of_lt hα0, le_of_lt hα1⟩
          rw [heq_t] at hval
          have h1 : σ_side * ((β b_out).1 - ((m₀ : ℝ) + c_v)) =
              α_b * (σ_side * ((β t_b0).1 - ((m₀ : ℝ) + c_v))) := by
            rw [hval]; simp [htout_x]; ring
          rw [h1]
          exact ⟨by nlinarith [hNorm_b0.1, hNorm_b0.2], by nlinarith [hNorm_b0.2]⟩

        have hAff_ain_in : ∀ α ∈ Set.Icc (0 : ℝ) 1,
            β ((1 - α) * a_in + α * t_in) = (1 - α) • β a_in + α • β t_in := by
          let r_a : ℝ := (a_in - t_a0) / (t_in - t_a0)
          have hden : 0 < t_in - t_a0 := by linarith
          have hr : r_a ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (by linarith) (le_of_lt hden),
             le_of_lt ((div_lt_one hden).mpr (by linarith))⟩
          have heq : (1 - r_a) * t_a0 + r_a * t_in = a_in := by
            dsimp [r_a]; field_simp [ne_of_gt hden]; ring
          intro α hα
          have h := hAffSub hAff_a0 hr ⟨by norm_num, le_rfl⟩ α hα
          simpa [heq] using h

        have hAff_out_bout : ∀ α ∈ Set.Icc (0 : ℝ) 1,
            β ((1 - α) * t_out + α * b_out) = (1 - α) • β t_out + α • β b_out := by
          let s_b : ℝ := (b_out - t_out) / (t_b0 - t_out)
          have hden : 0 < t_b0 - t_out := by linarith
          have hs : s_b ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (by linarith) (le_of_lt hden),
             le_of_lt ((div_lt_one hden).mpr (by linarith))⟩
          have heq : (1 - s_b) * t_out + s_b * t_b0 = b_out := by
            dsimp [s_b]; field_simp [ne_of_gt hden]; ring
          intro α hα
          have h := hAffSub hAff_b0 ⟨le_rfl, by norm_num⟩ hs α hα
          simpa [heq] using h

        have ha_gt_lo : (1 / 8 : ℝ) < a_in := lt_trans ht_a0_gt_lo ha_in_gt
        have hb_lt_hi : b_out < 9 / 8 := lt_trans hb_out_lt ht_b0_lt_hi

        obtain ⟨ts_L, hBr_L, hAv_L_imp⟩ := hPA_restrict (1 / 8) (9 / 8) (1 / 8) a_in c_v β ts
          le_rfl ha_gt_lo (le_of_lt (lt_trans ha_lt_b hb_lt_hi)) hBreaks
        have hAv_L : wt3AvoidsGrid β ts_L c_v :=
          hAv_L_imp hAvoid (by rw [hb_lo1]; exact hAvoid_0)
            (hAvoid_pt_of_in hNorm_ain.1 hNorm_ain.2)

        obtain ⟨ts_M, hBr_M, hAv_M_imp⟩ := hPA_restrict (1 / 8) (9 / 8) a_in b_out c_v β ts
          (le_of_lt ha_gt_lo) ha_lt_b (le_of_lt hb_lt_hi) hBreaks
        have hAv_M : wt3AvoidsGrid β ts_M c_v :=
          hAv_M_imp hAvoid (hAvoid_pt_of_in hNorm_ain.1 hNorm_ain.2)
            (hAvoid_pt_of_in hNorm_bout.1 hNorm_bout.2)

        obtain ⟨ts_R, hBr_R, hAv_R_imp⟩ := hPA_restrict (1 / 8) (9 / 8) b_out (9 / 8) c_v β ts
          (le_of_lt (lt_trans ha_gt_lo ha_lt_b)) hb_lt_hi le_rfl hBreaks
        have hAv_R : wt3AvoidsGrid β ts_R c_v :=
          hAv_R_imp hAvoid (hAvoid_pt_of_in hNorm_bout.1 hNorm_bout.2)
            (by rw [hb_hi1]; exact hAvoid_0)

        have hCnt_M : wt3CrossCount β ts_M c_v = 2 :=
          hCross_two (Set.Ioo (1 / 8) (9 / 8)) c_v a_in t_in t_out b_out β m₀ σ_side ts_M
            ⟨htin_lt_out, hExc_sub, hσ_side, htin_x, htout_x, hExc_int⟩
            ha_in_lt hb_out_gt hAff_ain_in hAff_out_bout
            hNorm_ain.1 hNorm_ain.2 hNorm_bout.1 hNorm_bout.2 hBr_M hAv_M

        obtain ⟨ts_LM, hBr_LM, hAv_LM_imp, hCnt_LM⟩ :=
          hPA_concat (1 / 8) a_in b_out c_v β ts_L ts_M ha_gt_lo ha_lt_b hBr_L hBr_M
        have hAv_LM : wt3AvoidsGrid β ts_LM c_v := hAv_LM_imp hAv_L hAv_M
        obtain ⟨ts_all, hBr_all, hAv_all_imp, hCnt_all⟩ :=
          hPA_concat (1 / 8) b_out (9 / 8) c_v β ts_LM ts_R
            (lt_trans ha_gt_lo ha_lt_b) hb_lt_hi hBr_LM hBr_R
        have hAv_all : wt3AvoidsGrid β ts_all c_v := hAv_all_imp hAv_LM hAv_R
        have hCnt_old : N = wt3CrossCount β ts_L c_v + 2 + wt3CrossCount β ts_R c_v := by
          have hEq := hCross_unique (1 / 8) (9 / 8) c_v β ts ts_all (by norm_num)
            hBreaks hAvoid hBr_all hAv_all
          rw [← hCnt, hEq, hCnt_all, hCnt_LM, hCnt_M]

        
        let β' : ℝ → ℝ × ℝ := Ψ₁ ∘ β
        have hPA_M' : wt2Is1DPAOn a_in b_out β' :=
          hPA_Ψ₁.2.2 a_in b_out β ha_lt_b (hPA_of_breaks a_in b_out β ts_M ha_lt_b hBr_M)
        obtain ⟨_, ts'_M, hBr'_M⟩ := hPA_M'
        obtain ⟨hAv'_M, hCnt'_M⟩ :=
          hCross_zero a_in b_out c_v β' ts'_M m_c ha_lt_b hBr'_M hPushed_in

        have hEq_on_L : ∀ t ∈ Set.Icc (1 / 8 : ℝ) a_in, β' t = β t :=
          fun t ht => hΨ₁_fix_inactive t (Or.inl ht)
        have hEq_on_R : ∀ t ∈ Set.Icc b_out (9 / 8 : ℝ), β' t = β t :=
          fun t ht => hΨ₁_fix_inactive t (Or.inr ht)

        have hList_in_Icc : ∀ {u v : ℝ} {L : List ℝ},
            List.Pairwise (· < ·) L → L.head? = some u → L.getLast? = some v →
            ∀ x ∈ L, x ∈ Set.Icc u v := by
          intro u v L hpw hh hl x hx
          cases L with
          | nil => simp at hh
          | cons hd tl =>
            simp only [List.head?_cons, Option.some.injEq] at hh
            subst hd
            have hle_u : u ≤ x := by
              rcases List.mem_cons.mp hx with rfl | hxtl
              · exact le_rfl
              · exact le_of_lt ((List.pairwise_cons.mp hpw).1 x hxtl)
            have hpw_le : List.Pairwise (· ≤ ·) (u :: tl) := hpw.imp le_of_lt
            have hle_v : ∀ (w : ℝ) (ys : List ℝ), List.Pairwise (· ≤ ·) (w :: ys) →
                (w :: ys).getLast? = some v → ∀ z ∈ w :: ys, z ≤ v := by
              intro w ys; induction ys generalizing w with
              | nil =>
                intro _ hl' z hz
                simp only [List.getLast?_singleton, Option.some.injEq] at hl'
                rcases List.mem_singleton.mp hz with rfl
                exact le_of_eq hl'
              | cons y ys' ih_ys =>
                intro hpw' hl' z hz
                rw [List.getLast?_cons_cons] at hl'
                rcases List.pairwise_cons.mp hpw' with ⟨hw, hpw_ys⟩
                rcases List.mem_cons.mp hz with rfl | hzys
                · exact le_trans (hw y List.mem_cons_self) (ih_ys y hpw_ys hl' y List.mem_cons_self)
                · exact ih_ys y hpw_ys hl' z hzys
            exact ⟨hle_u, hle_v u tl hpw_le hl x hx⟩

        have hBreaksCongr : ∀ {u v : ℝ} {γ₁ γ₂ : ℝ → ℝ × ℝ} {L : List ℝ},
            (∀ t ∈ Set.Icc u v, γ₂ t = γ₁ t) →
            wt3IsValidPABreaks u v γ₁ L →
            wt3AvoidsGrid γ₁ L c_v →
            wt3IsValidPABreaks u v γ₂ L ∧
            wt3AvoidsGrid γ₂ L c_v ∧
            wt3CrossCount γ₂ L c_v = wt3CrossCount γ₁ L c_v := by
          rintro u v γ₁ γ₂ L hEq ⟨hlen, hpw, hh, hl, haff⟩ hAv
          have hmem := hList_in_Icc hpw hh hl
          refine ⟨⟨hlen, hpw, hh, hl, fun i hi α hα => ?_⟩, ?_, ?_⟩
          · have ht0 := hmem _ (List.getElem_mem (Nat.lt_of_succ_lt hi))
            have ht1 := hmem _ (List.getElem_mem hi)
            have ht_mid : (1 - α) * L[i]'(Nat.lt_of_succ_lt hi) + α * L[i + 1]'hi ∈ Set.Icc u v :=
              ⟨by nlinarith [ht0.1, ht1.1, hα.1, hα.2], by nlinarith [ht0.2, ht1.2, hα.1, hα.2]⟩
            rw [hEq _ ht_mid, hEq _ ht0, hEq _ ht1]
            exact haff i hi α hα
          · intro t ht m
            rw [hEq t (hmem t ht)]
            exact hAv t ht m
          · unfold wt3CrossCount
            congr 1
            apply List.map_congr_left
            intro i _
            split_ifs with hi
            · rw [hEq _ (hmem _ (List.getElem_mem hi)),
                  hEq _ (hmem _ (List.getElem_mem (Nat.lt_of_succ_lt hi)))]
            · rfl

        obtain ⟨hBr'_L, hAv'_L, hCnt'_L⟩ := hBreaksCongr hEq_on_L hBr_L hAv_L
        obtain ⟨hBr'_R, hAv'_R, hCnt'_R⟩ := hBreaksCongr hEq_on_R hBr_R hAv_R

        obtain ⟨ts'_LM, hBr'_LM, hAv'_LM_imp, hCnt'_LM⟩ :=
          hPA_concat (1 / 8) a_in b_out c_v β' ts_L ts'_M ha_gt_lo ha_lt_b hBr'_L hBr'_M
        have hAv'_LM : wt3AvoidsGrid β' ts'_LM c_v := hAv'_LM_imp hAv'_L hAv'_M
        obtain ⟨ts'_all, hBr'_all, hAv'_all_imp, hCnt'_all⟩ :=
          hPA_concat (1 / 8) b_out (9 / 8) c_v β' ts'_LM ts_R
            (lt_trans ha_gt_lo ha_lt_b) hb_lt_hi hBr'_LM hBr'_R
        have hAv'_all : wt3AvoidsGrid β' ts'_all c_v := hAv'_all_imp hAv'_LM hAv'_R

        have hCnt'_lt : wt3CrossCount β' ts'_all c_v < N := by
          rw [hCnt'_all, hCnt'_LM, hCnt'_L, hCnt'_M, hCnt'_R, hCnt_old]
          omega

        obtain ⟨Ψ₂, Ψ₂_inv, hPA_Ψ₂, hΨ₂_lines, hΨ₂_vert⟩ :=
          ih (wt3CrossCount β' ts'_all c_v) hCnt'_lt β' ts'_all hBr'_all hAv'_all rfl
            (by dsimp [β']; rw [hb_lo]; simpa using hΨ₁_lines 0 0)
            (by dsimp [β']; rw [hb_hi]; have h := hΨ₁_lines 0 1; norm_num at h; exact h)
            (fun z hz => hStripPres hPA_Ψ₁.1 (by norm_num)
              (fun x => by simpa using hΨ₁_lines x 0)
              (fun x => by have h := hΨ₁_lines x 1; norm_num at h; exact h)
              (β z) (hb_in z hz))
            (fun z₁ hz₁ z₂ hz₂ k hEq => by
              dsimp [β'] at hEq
              have hEq' : Ψ₁ (β z₁) = Ψ₁ ((β z₂).1 + (k : ℝ), (β z₂).2) := by
                have hsh := hPA_Ψ₁.1.2.2.2.2 (β z₂) k 0
                simp only [Int.cast_zero, add_zero] at hsh
                exact hEq.trans hsh.symm
              exact hb_inj z₁ hz₁ z₂ hz₂ k
                (Function.LeftInverse.injective hPA_Ψ₁.1.2.2.1 hEq'))

        refine ⟨Ψ₂ ∘ Ψ₁, Ψ₁_inv ∘ Ψ₂_inv, hHomeo_comp Ψ₁ Ψ₁_inv Ψ₂ Ψ₂_inv hPA_Ψ₁ hPA_Ψ₂,
          fun θ n => by dsimp only [Function.comp_apply]; rw [hΨ₁_lines, hΨ₂_lines],
          fun z hz => hΨ₂_vert z hz⟩

    exact hInd (wt3CrossCount β₀ ts₀ c_v) β₀ ts₀ hBreaks₀ hAvoid₀ rfl
      hb_lo₀ hb_hi₀ hb_in₀ hb_inj₀

  
  
  
  have hPeriodicStep : ∀ (y_lo y_hi c_v : ℝ) (Γ : ℝ → ℝ × ℝ) (ts₀ : List ℝ),
      c_v ∈ Set.Ioo (0 : ℝ) 1 →
      y_lo < y_hi →
      (∀ θ : ℝ, Γ (θ + 1) = ((Γ θ).1 + 1, (Γ θ).2)) →
      (∀ θ₁ θ₂ : ℝ, ∀ k n : ℤ,
        Γ θ₁ = ((Γ θ₂).1 + (k : ℝ), (Γ θ₂).2 + (n : ℝ)) →
        θ₁ = θ₂ + (k : ℝ) ∧ n = 0) →
      (∀ θ : ℝ, (Γ θ).2 ∈ Set.Ioo y_lo y_hi) →
      wt3IsValidPABreaks 0 1 Γ ts₀ →
      wt3AvoidsGrid Γ ts₀ c_v →
      3 ≤ wt3CrossCount Γ ts₀ c_v →
      (∃ (t_prev t_in t_out t_next : ℝ) (m₀ : ℤ) (σ_side : ℝ),
        t_prev < t_in ∧ t_in ∈ Set.Ioo (0 : ℝ) 1 ∧ t_out - t_in < 1 ∧ t_out < t_next ∧
        wt3IsExcursion Set.univ Γ c_v t_in t_out m₀ σ_side ∧
        (∀ α ∈ Set.Icc (0 : ℝ) 1,
          Γ ((1 - α) * t_prev + α * t_in) = (1 - α) • Γ t_prev + α • Γ t_in) ∧
        (∀ α ∈ Set.Icc (0 : ℝ) 1,
          Γ ((1 - α) * t_out + α * t_next) = (1 - α) • Γ t_out + α • Γ t_next) ∧
        σ_side * ((Γ t_prev).1 - ((m₀ : ℝ) + c_v)) < 0 ∧
        σ_side * ((Γ t_next).1 - ((m₀ : ℝ) + c_v)) < 0 ∧
        (∀ (t'_in t'_out : ℝ) (m' : ℤ) (σ' : ℝ),
          wt3IsExcursion Set.univ Γ c_v t'_in t'_out m' σ' →
          |(Γ t_out).2 - (Γ t_in).2| ≤ |(Γ t'_out).2 - (Γ t'_in).2|)) →
      ∃ (Ψ₁ Ψ₁_inv : ℝ × ℝ → ℝ × ℝ) (ts'_0 : List ℝ),
        wt2IsZ2PAHomeo Ψ₁ Ψ₁_inv ∧
        (∀ p : ℝ × ℝ, (∀ n : ℤ, p.2 - (n : ℝ) ∉ Set.Ioo y_lo y_hi) → Ψ₁ p = p) ∧
        wt3IsValidPABreaks 0 1 (Ψ₁ ∘ Γ) ts'_0 ∧
        wt3AvoidsGrid (Ψ₁ ∘ Γ) ts'_0 c_v ∧
        wt3CrossCount (Ψ₁ ∘ Γ) ts'_0 c_v + 2 = wt3CrossCount Γ ts₀ c_v := by
    intro y_lo y_hi c_v Γ ts₀ hcv hy_lt hPer hModInj hy_all hBr0 hAv0 _
      ⟨t_prev, t_in, t_out, t_next, m₀, σ_side,
        hprev_lt, htin_01, hspan_t, hout_lt, hExc, hAff_in, hAff_out,
        hNeg_prev, hNeg_next, hMin⟩
    have ⟨htin_lt_out, _, hσ_side, htin_x, htout_x, hExc_int⟩ := hExc
    have hInt := hPerInt hPer
    obtain ⟨hPA_ab, hCross_shift⟩ := hPA_periodic c_v Γ ts₀ hPer hBr0 hAv0

    
    let gap : ℝ := 1 - (t_out - t_in)
    have hgap_pos : 0 < gap := by dsimp [gap]; linarith
    let v_prev : ℝ := -(σ_side * ((Γ t_prev).1 - ((m₀ : ℝ) + c_v)))
    have hv_prev_pos : 0 < v_prev := by dsimp [v_prev]; linarith
    let u_a : ℝ := min (min (1 / 2) (1 / (2 * v_prev + 1))) (gap / (4 * (t_in - t_prev)))
    have hu_a_pos : 0 < u_a := lt_min (lt_min (by norm_num) (div_pos one_pos (by linarith)))
      (div_pos hgap_pos (by linarith))
    have hu_a_le : u_a ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    let t_a0 : ℝ := (1 - (1 - u_a)) * t_prev + (1 - u_a) * t_in
    have ht_a0_gt_prev : t_prev < t_a0 := by dsimp [t_a0]; nlinarith
    have ht_a0_lt_in : t_a0 < t_in := by dsimp [t_a0]; nlinarith
    have ht_a0_gap : t_in - t_a0 ≤ gap / 4 := by
      have hle : u_a ≤ gap / (4 * (t_in - t_prev)) := min_le_right _ _
      have hden : 0 < 4 * (t_in - t_prev) := by linarith
      have hprod := (le_div_iff₀ hden).mp hle
      have heq : t_in - t_a0 = u_a * (t_in - t_prev) := by dsimp [t_a0]; ring
      rw [heq]; linarith

    let v_next : ℝ := -(σ_side * ((Γ t_next).1 - ((m₀ : ℝ) + c_v)))
    have hv_next_pos : 0 < v_next := by dsimp [v_next]; linarith
    let u_b : ℝ := min (min (1 / 2) (1 / (2 * v_next + 1))) (gap / (4 * (t_next - t_out)))
    have hu_b_pos : 0 < u_b := lt_min (lt_min (by norm_num) (div_pos one_pos (by linarith)))
      (div_pos hgap_pos (by linarith))
    have hu_b_le : u_b ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    let t_b0 : ℝ := (1 - u_b) * t_out + u_b * t_next
    have ht_b0_gt_out : t_out < t_b0 := by dsimp [t_b0]; nlinarith
    have ht_b0_lt_next : t_b0 < t_next := by dsimp [t_b0]; nlinarith
    have ht_b0_gap : t_b0 - t_out ≤ gap / 4 := by
      have hle : u_b ≤ gap / (4 * (t_next - t_out)) := min_le_right _ _
      have hden : 0 < 4 * (t_next - t_out) := by linarith
      have hprod := (le_div_iff₀ hden).mp hle
      have heq : t_b0 - t_out = u_b * (t_next - t_out) := by dsimp [t_b0]; ring
      rw [heq]; linarith

    have ht_b0_a0_lt1 : t_b0 - t_a0 < 1 := by
      have h1 : t_b0 - t_a0 = (t_b0 - t_out) + (t_out - t_in) + (t_in - t_a0) := by ring
      dsimp [gap] at ht_a0_gap ht_b0_gap hgap_pos
      linarith

    have hAff_a0 : ∀ α ∈ Set.Icc (0 : ℝ) 1,
        Γ ((1 - α) * t_a0 + α * t_in) = (1 - α) • Γ t_a0 + α • Γ t_in := by
      have hr : 1 - u_a ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      intro α hα
      simpa [t_a0] using hAffSub hAff_in hr ⟨by norm_num, le_rfl⟩ α hα

    have hAff_b0 : ∀ α ∈ Set.Icc (0 : ℝ) 1,
        Γ ((1 - α) * t_out + α * t_b0) = (1 - α) • Γ t_out + α • Γ t_b0 := by
      have hs : u_b ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hu_b_pos, by linarith⟩
      intro α hα
      simpa [t_b0] using hAffSub hAff_out ⟨le_rfl, by norm_num⟩ hs α hα

    have hNorm_a0 : -1 < σ_side * ((Γ t_a0).1 - ((m₀ : ℝ) + c_v)) ∧
        σ_side * ((Γ t_a0).1 - ((m₀ : ℝ) + c_v)) < 0 := by
      have hVal : Γ t_a0 = u_a • Γ t_prev + (1 - u_a) • Γ t_in := by
        have h := hAff_in (1 - u_a) ⟨by linarith, by linarith⟩
        convert h using 2; ring
      have h1 : σ_side * ((Γ t_a0).1 - ((m₀ : ℝ) + c_v)) = -u_a * v_prev := by
        rw [hVal]; dsimp [v_prev]; simp [htin_x]; ring
      rw [h1]
      have hle : u_a ≤ 1 / (2 * v_prev + 1) := le_trans (min_le_left _ _) (min_le_right _ _)
      have hden : 0 < 2 * v_prev + 1 := by linarith
      have hprod := (le_div_iff₀ hden).mp hle
      exact ⟨by nlinarith, by nlinarith⟩

    have hNorm_b0 : -1 < σ_side * ((Γ t_b0).1 - ((m₀ : ℝ) + c_v)) ∧
        σ_side * ((Γ t_b0).1 - ((m₀ : ℝ) + c_v)) < 0 := by
      have hVal : Γ t_b0 = (1 - u_b) • Γ t_out + u_b • Γ t_next :=
        hAff_out u_b ⟨le_of_lt hu_b_pos, by linarith⟩
      have h1 : σ_side * ((Γ t_b0).1 - ((m₀ : ℝ) + c_v)) = -u_b * v_next := by
        rw [hVal]; dsimp [v_next]; simp [htout_x]; ring
      rw [h1]
      have hle : u_b ≤ 1 / (2 * v_next + 1) := le_trans (min_le_left _ _) (min_le_right _ _)
      have hden : 0 < 2 * v_next + 1 := by linarith
      have hprod := (le_div_iff₀ hden).mp hle
      exact ⟨by nlinarith, by nlinarith⟩

    have hAvoid_pt_of_in : ∀ {x : ℝ}, -1 < σ_side * (x - ((m₀ : ℝ) + c_v)) →
        σ_side * (x - ((m₀ : ℝ) + c_v)) < 0 → ∀ m : ℤ, x ≠ (m : ℝ) + c_v := by
      intro x hlo hhi m hEq
      rw [hEq] at hlo hhi
      rcases hσ_side with rfl | rfl
      · have h1 : (-1 : ℝ) < ((m - m₀ : ℤ) : ℝ) := by push_cast; linarith
        have h2 : ((m - m₀ : ℤ) : ℝ) < 0 := by push_cast; linarith
        have hz1 : (-1 : ℤ) < m - m₀ := by exact_mod_cast h1
        have hz2 : m - m₀ < 0 := by exact_mod_cast h2
        omega
      · have h1 : (-1 : ℝ) < ((m₀ - m : ℤ) : ℝ) := by push_cast; linarith
        have h2 : ((m₀ - m : ℤ) : ℝ) < 0 := by push_cast; linarith
        have hz1 : (-1 : ℤ) < m₀ - m := by exact_mod_cast h1
        have hz2 : m₀ - m < 0 := by exact_mod_cast h2
        omega

    have hAvoid_int_param : ∀ k m : ℤ, (Γ (k : ℝ)).1 ≠ (m : ℝ) + c_v := by
      intro k m hEq
      have h0_mem : (0 : ℝ) ∈ ts₀ := by
        have hh := hBr0.2.2.1
        cases ts₀ with
        | nil => simp at hh
        | cons x xs => simp at hh; subst hh; exact List.mem_cons_self
      have h0_k := hInt 0 k
      rw [zero_add] at h0_k
      rw [h0_k] at hEq
      dsimp only at hEq
      exact hAv0 0 h0_mem (m - k) (by push_cast; linarith)

    have hInj_Γ : Function.Injective Γ := by
      intro θ₁ θ₂ hEq
      have h := (hModInj θ₁ θ₂ 0 0 (by simpa using hEq)).1
      simpa using h

    have hy_ne : (Γ t_in).2 ≠ (Γ t_out).2 := by
      intro hy_eq
      have hEq : Γ t_in = Γ t_out := Prod.ext (htin_x.trans htout_x.symm) hy_eq
      linarith [hInj_Γ hEq]

    
    let Φ_align : ℝ × ℝ → ℝ × ℝ := fun p =>
      if 0 ≤ σ_side then (p.1 - ((m₀ : ℝ) + c_v), p.2)
      else (((m₀ : ℝ) + c_v) - p.1, (y_lo + y_hi) - p.2)
    let Φ_align_inv : ℝ × ℝ → ℝ × ℝ := fun q =>
      if 0 ≤ σ_side then (q.1 + ((m₀ : ℝ) + c_v), q.2)
      else (((m₀ : ℝ) + c_v) - q.1, (y_lo + y_hi) - q.2)
    have hAlign_left : ∀ p, Φ_align_inv (Φ_align p) = p := by
      intro p
      rcases hσ_side with rfl | rfl <;> ext <;> simp [Φ_align, Φ_align_inv] <;> norm_num <;> ring
    have hAlign_inj : Function.Injective Φ_align := Function.LeftInverse.injective hAlign_left
    have hAlign_fst : ∀ p : ℝ × ℝ, (Φ_align p).1 = σ_side * (p.1 - ((m₀ : ℝ) + c_v)) := by
      intro p
      rcases hσ_side with rfl | rfl <;> simp [Φ_align] <;> norm_num <;> ring
    have hAlign_ydiff : ∀ p q : ℝ × ℝ, |(Φ_align p).2 - (Φ_align q).2| = |p.2 - q.2| := by
      intro p q
      rcases hσ_side with rfl | rfl <;> simp [Φ_align] <;> norm_num
      exact abs_sub_comm q.2 p.2
    have hAlign_aff : ∀ p q : ℝ × ℝ, ∀ α : ℝ,
        Φ_align ((1 - α) • p + α • q) = (1 - α) • Φ_align p + α • Φ_align q := by
      intro p q α
      rcases hσ_side with rfl | rfl <;> ext <;> simp [Φ_align] <;> norm_num <;> ring
    have hAlign_cont : Continuous Φ_align := by
      by_cases h : 0 ≤ σ_side <;> simp only [Φ_align, h, ↓reduceIte]
      · exact (continuous_fst.sub continuous_const).prodMk continuous_snd
      · exact (continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)

    
    have hCont01 : ContinuousOn Γ (Set.Icc (0 : ℝ) 1) :=
      (hPA_of_breaks 0 1 Γ ts₀ zero_lt_one hBr0).1
    obtain ⟨u_max, _, hu_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩
      ((continuous_abs.comp continuous_fst).comp_continuousOn hCont01)
    let M_0 : ℝ := |(Γ u_max).1|
    have hM0_nonneg : 0 ≤ M_0 := abs_nonneg _
    have hM0_bound : ∀ u ∈ Set.Icc (0 : ℝ) 1, |(Γ u).1| ≤ M_0 := isMaxOn_iff.mp hu_max
    have hLinGrowth : ∀ θ : ℝ, θ - 1 - M_0 ≤ (Γ θ).1 ∧ (Γ θ).1 ≤ θ + M_0 := by
      intro θ
      let k : ℤ := Int.floor θ
      let u : ℝ := θ - (k : ℝ)
      have hu : u ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Int.floor_le θ),
         sub_le_iff_le_add'.mpr (le_of_lt (Int.lt_floor_add_one θ))⟩
      have hsplit : θ = u + (k : ℝ) := by dsimp [u]; ring
      have hGu := abs_le.mp (hM0_bound u hu)
      have hGθ : (Γ θ).1 = (Γ u).1 + (k : ℝ) := by rw [hsplit, hInt]
      have hk_lo : θ - 1 < (k : ℝ) := sub_lt_iff_lt_add.mpr (Int.lt_floor_add_one θ)
      have hk_hi : (k : ℝ) ≤ θ := Int.floor_le θ
      constructor <;> linarith

    let K_s : ℤ := Int.ceil (M_0 + |(m₀ : ℝ) + c_v| + 5)
    have hKs_ge_real : M_0 + |(m₀ : ℝ) + c_v| + 5 ≤ (K_s : ℝ) := Int.le_ceil _
    have hKs_ge5 : (5 : ℝ) ≤ (K_s : ℝ) := by linarith [abs_nonneg ((m₀ : ℝ) + c_v)]
    have hOut_Ks : ∀ θ : ℝ, (K_s : ℝ) ≤ |θ| → 3 < |(Φ_align (Γ θ)).1| := by
      intro θ hθ
      have hg := hLinGrowth θ
      rcases abs_le.mp (le_rfl : |((m₀ : ℝ) + c_v)| ≤ |((m₀ : ℝ) + c_v)|) with ⟨hc_lo, hc_hi⟩
      rw [hAlign_fst, abs_mul,
        show |σ_side| = 1 by rcases hσ_side with rfl | rfl <;> norm_num, one_mul]
      rcases le_abs.mp hθ with hpos | hneg
      · have hgt : 3 < (Γ θ).1 - ((m₀ : ℝ) + c_v) := by linarith [hg.1]
        exact lt_of_lt_of_le hgt (le_abs_self _)
      · have hlt : (Γ θ).1 - ((m₀ : ℝ) + c_v) < -3 := by linarith [hg.2]
        exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

    have ht_a0_gt_negKs : -(K_s : ℝ) < t_a0 := by
      dsimp [gap] at ht_a0_gap hgap_pos
      linarith [htin_01.1]
    have ht_b0_lt_Ks : t_b0 < (K_s : ℝ) := by
      dsimp [gap] at ht_b0_gap hgap_pos
      linarith [htin_01.2, hspan_t]

    obtain ⟨ts_Ks, hBr_Ks, hAv_Ks⟩ :=
      hPA_ab (-(K_s : ℝ)) (K_s : ℝ) (by linarith)
        (by simpa using hAvoid_int_param (-K_s)) (hAvoid_int_param K_s)
    have hCont_Ks : ContinuousOn (Φ_align ∘ Γ) (Set.Icc (-(K_s : ℝ)) (K_s : ℝ)) :=
      hAlign_cont.comp_continuousOn
        (hPA_of_breaks (-(K_s : ℝ)) (K_s : ℝ) Γ ts_Ks (by linarith) hBr_Ks).1

    obtain ⟨ts_A, hBr_A, _⟩ :=
      hPA_restrict (-(K_s : ℝ)) (K_s : ℝ) t_in t_out c_v Γ ts_Ks
        (by linarith) htin_lt_out (by linarith) hBr_Ks

    obtain ⟨hA_len3, hA_simple, _, hA_segs, hD_comp, _, hD_x, hD_x0, hD_y, hSubTrap, hD_modZ2⟩ :=
      hTrap t_in t_out 1 (Φ_align ∘ Γ) ts_A htin_lt_out le_rfl
        (hBreaksPostAff Φ_align hAlign_aff hBr_A)
        (fun s₁ _ s₂ _ hEq => hInj_Γ (hAlign_inj hEq))
        (by dsimp; rw [hAlign_fst, htin_x]; ring)
        (by dsimp; rw [hAlign_fst, htout_x]; ring)
        (fun hEq => hy_ne (by
          dsimp only [Function.comp_apply] at hEq
          have hd := hAlign_ydiff (Γ t_in) (Γ t_out)
          rw [hEq, sub_self, abs_zero, eq_comm, abs_eq_zero, sub_eq_zero] at hd
          exact hd))
        (fun t ht => by dsimp; rw [hAlign_fst]; exact hExc_int t ht)

    let A : List (ℝ × ℝ) := ts_A.map (Φ_align ∘ Γ)
    have hD_strip : jordanDisk2D A ⊆ Set.univ ×ˢ Set.Ioo y_lo y_hi := by
      refine hD_y y_lo y_hi (fun t _ => ?_)
      have hy := hy_all t
      rcases hσ_side with rfl | rfl <;> simp [Φ_align] <;> norm_num <;>
        exact ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩

    
    have hDisj_vert_shift : ∀ n : ℤ, n ≠ 0 →
        Disjoint
          ((fun p : ℝ × ℝ => (p.1, p.2 + (n : ℝ))) ''
            ((Φ_align ∘ Γ) '' Set.Icc (-(K_s : ℝ)) (K_s : ℝ)))
          (jordanDisk2D A) := by
      intro n hn
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨s₀, hs₀, rfl⟩, rfl⟩ hqD
      let σ_n : ℝ → ℝ × ℝ := fun s => ((Φ_align (Γ s)).1, (Φ_align (Γ s)).2 + (n : ℝ))
      obtain ⟨s₁, s₂, _, hs12, _, hs1_0, hs2_0, hs_in, hspan_lt⟩ :=
        hSubTrap (-(K_s : ℝ)) (K_s : ℝ) σ_n ts_Ks (by linarith)
          (hBreaksPostAff (fun p => (p.1, p.2 + (n : ℝ)))
            (fun p q α => by ext <;> simp <;> ring)
            (hBreaksPostAff Φ_align hAlign_aff hBr_Ks))
          (fun s hs h0 => by
            dsimp only [σ_n] at h0
            rw [hAlign_fst] at h0
            have hne : σ_side ≠ 0 := by rcases hσ_side with rfl | rfl <;> norm_num
            have h0' := (mul_eq_zero.mp h0).resolve_left hne
            exact hAv_Ks s hs m₀ (by linarith))
          (by
            rw [Set.disjoint_left]
            rintro _ ⟨s, _, rfl⟩ ⟨t, _, hEq⟩
            have hEq1 := congrArg Prod.fst hEq
            have hEq2 := congrArg Prod.snd hEq
            dsimp only [σ_n, Function.comp_apply] at hEq1 hEq2
            have hx_st : (Γ s).1 = (Γ t).1 := by
              rw [hAlign_fst, hAlign_fst] at hEq1
              rcases hσ_side with rfl | rfl <;> linarith
            let n_sgn : ℤ := if 0 ≤ σ_side then n else -n
            have hn_sgn : n_sgn ≠ 0 := by dsimp [n_sgn]; split_ifs <;> omega
            have hy_ts : (Γ t).2 = (Γ s).2 + (n_sgn : ℝ) := by
              dsimp [n_sgn]
              rcases hσ_side with rfl | rfl <;> simp [Φ_align] at hEq2 ⊢ <;> norm_num at hEq2 ⊢ <;> linarith
            have hmod := (hModInj t s 0 n_sgn
              (Prod.ext (by simp [hx_st]) hy_ts)).2
            exact hn_sgn hmod)
          (fun hmem => by
            have hx := hD_x hmem
            have hout := hOut_Ks (-(K_s : ℝ)) (by rw [abs_neg, abs_of_pos (by linarith)])
            dsimp only [σ_n] at hx
            have hab : |(Φ_align (Γ (-(K_s : ℝ)))).1| < 3 :=
              abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
            linarith)
          (fun hmem => by
            have hx := hD_x hmem
            have hout := hOut_Ks (K_s : ℝ) (by rw [abs_of_pos (by linarith)])
            dsimp only [σ_n] at hx
            have hab : |(Φ_align (Γ (K_s : ℝ))).1| < 3 :=
              abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
            linarith)
          ⟨s₀, hs₀, hqD⟩
      have hExc' : wt3IsExcursion Set.univ Γ c_v s₁ s₂ m₀ σ_side := by
        refine ⟨hs12, Set.subset_univ _, hσ_side, ?_, ?_, ?_⟩
        · dsimp only [σ_n] at hs1_0; rw [hAlign_fst] at hs1_0
          rcases hσ_side with rfl | rfl <;> linarith
        · dsimp only [σ_n] at hs2_0; rw [hAlign_fst] at hs2_0
          rcases hσ_side with rfl | rfl <;> linarith
        · intro t ht; simpa [σ_n, hAlign_fst] using hs_in t ht
      have hspan_eq : |(σ_n s₂).2 - (σ_n s₁).2| = |(Γ s₂).2 - (Γ s₁).2| := by
        dsimp only [σ_n]
        rw [show ((Φ_align (Γ s₂)).2 + (n : ℝ)) - ((Φ_align (Γ s₁)).2 + (n : ℝ)) =
          (Φ_align (Γ s₂)).2 - (Φ_align (Γ s₁)).2 by ring]
        exact hAlign_ydiff (Γ s₂) (Γ s₁)
      dsimp only [Function.comp_apply] at hspan_lt
      rw [hspan_eq, hAlign_ydiff] at hspan_lt
      linarith [hMin s₁ s₂ m₀ σ_side hExc']

    
    have hy_span_lt1 : |(Γ t_out).2 - (Γ t_in).2| < 1 := by
      by_contra hge1
      push_neg at hge1
      have hne1 : |(Γ t_out).2 - (Γ t_in).2| ≠ 1 := by
        intro heq1
        rcases eq_or_eq_neg_of_abs_eq heq1 with hpos | hneg
        · have h := (hModInj t_out t_in 0 1 (Prod.ext (by simp [htout_x, htin_x]) (by push_cast; linarith))).2
          omega
        · have h := (hModInj t_out t_in 0 (-1) (Prod.ext (by simp [htout_x, htin_x]) (by push_cast; linarith))).2
          omega
      have hgt1 : 1 < |(Φ_align (Γ t_out)).2 - (Φ_align (Γ t_in)).2| := by
        rw [hAlign_ydiff]
        exact lt_of_le_of_ne hge1 hne1.symm
      set p₀ := Φ_align (Γ t_in)
      set p_L := Φ_align (Γ t_out)
      have hp₀_x : p₀.1 = 0 := by dsimp [p₀]; rw [hAlign_fst, htin_x]; ring
      have hpL_x : p_L.1 = 0 := by dsimp [p_L]; rw [hAlign_fst, htout_x]; ring
      have htin_in_Ks : t_in ∈ Set.Icc (-(K_s : ℝ)) (K_s : ℝ) := ⟨by linarith, by linarith⟩
      rcases lt_or_ge p₀.2 p_L.2 with hlt_y | hge_y
      · have hdiff : 1 < p_L.2 - p₀.2 := by rw [abs_of_pos (by linarith)] at hgt1; exact hgt1
        let α : ℝ := 1 / (p_L.2 - p₀.2)
        have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_of_lt (div_pos one_pos (by linarith)),
           le_of_lt ((div_lt_one (by linarith)).mpr hdiff)⟩
        have hseg_mem : (p₀.1, p₀.2 + ((1 : ℤ) : ℝ)) ∈ segment ℝ p₀ p_L := by
          rw [segment_eq_image]
          refine ⟨α, hα_mem, ?_⟩
          ext
          · simp [hp₀_x, hpL_x]
          · dsimp [α]; have hne : p_L.2 - p₀.2 ≠ 0 := by linarith
            field_simp [hne]; push_cast; ring
        have hD_mem : (p₀.1, p₀.2 + ((1 : ℤ) : ℝ)) ∈ jordanDisk2D A := by
          have hsub : segment ℝ p₀ p_L ⊆ jordanDisk2D A := by
            change segment ℝ ((Φ_align ∘ Γ) t_in) ((Φ_align ∘ Γ) t_out) ⊆ jordanDisk2D A
            rw [← hD_x0]; exact Set.inter_subset_left
          exact hsub hseg_mem
        exact Set.disjoint_left.mp (hDisj_vert_shift 1 (by decide))
          ⟨p₀, ⟨t_in, htin_in_Ks, rfl⟩, rfl⟩ hD_mem
      · have hdiff : 1 < p₀.2 - p_L.2 := by
          rw [abs_of_nonpos (by linarith)] at hgt1; linarith
        let α : ℝ := 1 / (p₀.2 - p_L.2)
        have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_of_lt (div_pos one_pos (by linarith)),
           le_of_lt ((div_lt_one (by linarith)).mpr hdiff)⟩
        have hseg_mem : (p₀.1, p₀.2 + ((-1 : ℤ) : ℝ)) ∈ segment ℝ p₀ p_L := by
          rw [segment_eq_image]
          refine ⟨α, hα_mem, ?_⟩
          ext
          · simp [hp₀_x, hpL_x]
          · dsimp [α]; have hne : p₀.2 - p_L.2 ≠ 0 := by linarith
            field_simp [hne]; push_cast; ring
        have hsub : segment ℝ p₀ p_L ⊆ jordanDisk2D A := by
          change segment ℝ ((Φ_align ∘ Γ) t_in) ((Φ_align ∘ Γ) t_out) ⊆ jordanDisk2D A
          rw [← hD_x0]; exact Set.inter_subset_left
        exact Set.disjoint_left.mp (hDisj_vert_shift (-1) (by decide))
          ⟨p₀, ⟨t_in, htin_in_Ks, rfl⟩, rfl⟩ (hsub hseg_mem)

    have hD_disj_Z2 : ∀ k n : ℤ, (k ≠ 0 ∨ n ≠ 0) →
        Disjoint (jordanDisk2D A)
          ((fun p : ℝ × ℝ => (p.1 + (k : ℝ), p.2 + (n : ℝ))) '' jordanDisk2D A) := by
      refine hD_modZ2 (by dsimp; rw [hAlign_ydiff]; exact hy_span_lt1) (fun n hn => ?_)
      have hsub_Ks : Set.Icc t_in t_out ⊆ Set.Icc (-(K_s : ℝ)) (K_s : ℝ) :=
        fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact (hDisj_vert_shift n hn).mono_left (Set.image_mono (Set.image_mono hsub_Ks))

    
    let N_y : ℕ := (Int.ceil (y_hi - y_lo)).toNat + 2
    have hNy_gt : y_hi - y_lo + 1 < (N_y : ℝ) := by
      have h1 : y_hi - y_lo ≤ (Int.ceil (y_hi - y_lo) : ℝ) := Int.le_ceil _
      have hnn : 0 ≤ Int.ceil (y_hi - y_lo) := Int.ceil_nonneg (by linarith)
      have h2 : ((Int.ceil (y_hi - y_lo)).toNat : ℝ) = (Int.ceil (y_hi - y_lo) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      dsimp [N_y]; push_cast; linarith

    let S_ny : Finset ℤ := (Finset.Icc (-(N_y : ℤ)) (N_y : ℤ)).erase 0
    let K_forbid : Set (ℝ × ℝ) :=
      ((Φ_align ∘ Γ) '' Set.Icc (-(K_s : ℝ)) t_a0) ∪
      ((Φ_align ∘ Γ) '' Set.Icc t_b0 (K_s : ℝ)) ∪
      (⋃ n ∈ S_ny,
        (fun p : ℝ × ℝ => (p.1, p.2 - (n : ℝ))) ''
          ((Φ_align ∘ Γ) '' Set.Icc (-(K_s : ℝ)) (K_s : ℝ)))

    have hComp_Kforbid : IsCompact K_forbid := by
      refine ((isCompact_Icc.image_of_continuousOn
        (hCont_Ks.mono (Set.Icc_subset_Icc_right (by linarith)))).union
        (isCompact_Icc.image_of_continuousOn
          (hCont_Ks.mono (Set.Icc_subset_Icc_left (by linarith))))).union ?_
      exact S_ny.isCompact_biUnion (fun n _ =>
        (isCompact_Icc.image_of_continuousOn hCont_Ks).image
          (continuous_fst.prodMk (continuous_snd.sub continuous_const)))

    have hDisj_D_Kforbid : Disjoint (jordanDisk2D A) K_forbid := by
      rw [Set.disjoint_right]
      intro q hq hqD
      rcases hq with (hq_L | hq_R) | hq_V
      · rcases hq_L with ⟨s₀, hs₀, rfl⟩
        obtain ⟨ts_sub, hBr_sub, hAv_sub_imp⟩ :=
          hPA_restrict (-(K_s : ℝ)) (K_s : ℝ) (-(K_s : ℝ)) t_a0 c_v Γ ts_Ks
            le_rfl ht_a0_gt_negKs (by linarith) hBr_Ks
        have hAv_sub : wt3AvoidsGrid Γ ts_sub c_v :=
          hAv_sub_imp hAv_Ks (by simpa using hAvoid_int_param (-K_s))
            (hAvoid_pt_of_in hNorm_a0.1 hNorm_a0.2)
        obtain ⟨s₁, s₂, _, hs12, _, hs1_0, hs2_0, hs_in, hspan_lt⟩ :=
          hSubTrap (-(K_s : ℝ)) t_a0 (Φ_align ∘ Γ) ts_sub ht_a0_gt_negKs
            (hBreaksPostAff Φ_align hAlign_aff hBr_sub)
            (fun s hs h0 => by
              dsimp only [Function.comp_apply] at h0; rw [hAlign_fst] at h0
              have hne : σ_side ≠ 0 := by rcases hσ_side with rfl | rfl <;> norm_num
              have h0' := (mul_eq_zero.mp h0).resolve_left hne
              exact hAv_sub s hs m₀ (by linarith))
            (by
              rw [Set.disjoint_left]
              rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hEq⟩
              linarith [hInj_Γ (hAlign_inj hEq.symm), hs.2, ht.1])
            (fun hmem => by
              have hx := hD_x hmem
              have hout := hOut_Ks (-(K_s : ℝ)) (by rw [abs_neg, abs_of_pos (by linarith)])
              dsimp only [Function.comp_apply] at hx
              have hab : |(Φ_align (Γ (-(K_s : ℝ)))).1| < 3 :=
                abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
              linarith)
            (fun hmem => by
              have hx := (hD_x hmem).1
              dsimp only [Function.comp_apply] at hx; rw [hAlign_fst] at hx
              linarith [hNorm_a0.2])
            ⟨s₀, hs₀, hqD⟩
        have hExc' : wt3IsExcursion Set.univ Γ c_v s₁ s₂ m₀ σ_side := by
          refine ⟨hs12, Set.subset_univ _, hσ_side, ?_, ?_, ?_⟩
          · dsimp only [Function.comp_apply] at hs1_0; rw [hAlign_fst] at hs1_0
            rcases hσ_side with rfl | rfl <;> linarith
          · dsimp only [Function.comp_apply] at hs2_0; rw [hAlign_fst] at hs2_0
            rcases hσ_side with rfl | rfl <;> linarith
          · intro t ht; simpa [Function.comp_apply, hAlign_fst] using hs_in t ht
        dsimp only [Function.comp_apply] at hspan_lt
        rw [hAlign_ydiff, hAlign_ydiff] at hspan_lt
        linarith [hMin s₁ s₂ m₀ σ_side hExc']
      · rcases hq_R with ⟨s₀, hs₀, rfl⟩
        obtain ⟨ts_sub, hBr_sub, hAv_sub_imp⟩ :=
          hPA_restrict (-(K_s : ℝ)) (K_s : ℝ) t_b0 (K_s : ℝ) c_v Γ ts_Ks
            (by linarith) ht_b0_lt_Ks le_rfl hBr_Ks
        have hAv_sub : wt3AvoidsGrid Γ ts_sub c_v :=
          hAv_sub_imp hAv_Ks (hAvoid_pt_of_in hNorm_b0.1 hNorm_b0.2) (hAvoid_int_param K_s)
        obtain ⟨s₁, s₂, _, hs12, _, hs1_0, hs2_0, hs_in, hspan_lt⟩ :=
          hSubTrap t_b0 (K_s : ℝ) (Φ_align ∘ Γ) ts_sub ht_b0_lt_Ks
            (hBreaksPostAff Φ_align hAlign_aff hBr_sub)
            (fun s hs h0 => by
              dsimp only [Function.comp_apply] at h0; rw [hAlign_fst] at h0
              have hne : σ_side ≠ 0 := by rcases hσ_side with rfl | rfl <;> norm_num
              have h0' := (mul_eq_zero.mp h0).resolve_left hne
              exact hAv_sub s hs m₀ (by linarith))
            (by
              rw [Set.disjoint_left]
              rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hEq⟩
              linarith [hInj_Γ (hAlign_inj hEq.symm), hs.1, ht.2])
            (fun hmem => by
              have hx := (hD_x hmem).1
              dsimp only [Function.comp_apply] at hx; rw [hAlign_fst] at hx
              linarith [hNorm_b0.2])
            (fun hmem => by
              have hx := hD_x hmem
              have hout := hOut_Ks (K_s : ℝ) (by rw [abs_of_pos (by linarith)])
              dsimp only [Function.comp_apply] at hx
              have hab : |(Φ_align (Γ (K_s : ℝ))).1| < 3 :=
                abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
              linarith)
            ⟨s₀, hs₀, hqD⟩
        have hExc' : wt3IsExcursion Set.univ Γ c_v s₁ s₂ m₀ σ_side := by
          refine ⟨hs12, Set.subset_univ _, hσ_side, ?_, ?_, ?_⟩
          · dsimp only [Function.comp_apply] at hs1_0; rw [hAlign_fst] at hs1_0
            rcases hσ_side with rfl | rfl <;> linarith
          · dsimp only [Function.comp_apply] at hs2_0; rw [hAlign_fst] at hs2_0
            rcases hσ_side with rfl | rfl <;> linarith
          · intro t ht; simpa [Function.comp_apply, hAlign_fst] using hs_in t ht
        dsimp only [Function.comp_apply] at hspan_lt
        rw [hAlign_ydiff, hAlign_ydiff] at hspan_lt
        linarith [hMin s₁ s₂ m₀ σ_side hExc']
      · simp only [Set.mem_iUnion] at hq_V
        rcases hq_V with ⟨n, hn_mem, p, hp, rfl⟩
        have hn_ne : -n ≠ 0 := by have := (Finset.mem_erase.mp hn_mem).1; omega
        exact Set.disjoint_left.mp (hDisj_vert_shift (-n) hn_ne)
          ⟨p, hp, by simp [sub_eq_add_neg]⟩ hqD

    
    obtain ⟨δ, a_in, b_out, K_supp, Ψ₁, Ψ₁_inv,
        hδ, ha_in_gt, ha_in_lt, hb_out_gt, hb_out_lt,
        _, hKsupp_x, hKsupp_y, hKsupp_disj,
        hPA_Ψ₁, hΨ₁_strip_fix, hΨ₁_supp_fix_raw,
        hΨ₁_ain, hΨ₁_bout, hCollar_lt_raw, ⟨m_c, hPushed_in⟩⟩ :=
      hMiter c_v t_a0 t_in t_out t_b0 y_lo y_hi σ_side m₀ Γ ts_A K_forbid
        hcv hσ_side hy_lt ht_a0_lt_in htin_lt_out ht_b0_gt_out
        hBr_A htin_x htout_x hy_ne hy_span_lt1 hExc_int (fun t _ => hy_all t)
        hAff_a0 hAff_b0 hNorm_a0.2 hNorm_b0.2
        hA_len3 hA_simple hA_segs hD_comp hD_strip hD_x hD_x0 hD_disj_Z2
        hComp_Kforbid hDisj_D_Kforbid
    have hΨ₁_supp_fix : ∀ p : ℝ × ℝ,
        (∀ k n : ℤ, ((Φ_align p).1 - (k : ℝ), (Φ_align p).2 - (n : ℝ)) ∉ K_supp) →
        Ψ₁ p = p := hΨ₁_supp_fix_raw
    have hCollar_lt : ∀ t ∈ Set.Ioo t_a0 a_in ∪ Set.Ioo b_out t_b0,
        (Φ_align (Γ t)).1 < -2 * δ := hCollar_lt_raw

    have ha_lt_b : a_in < b_out := lt_trans ha_in_lt (lt_trans htin_lt_out hb_out_gt)
    have hb_lt_ap1 : b_out < a_in + 1 := by linarith

    
    have hΨ₁_fix_rem : ∀ t ∈ Set.Icc b_out (a_in + 1), Ψ₁ (Γ t) = Γ t := by
      intro t ht
      by_cases ht_b : t = b_out
      · rw [ht_b]; exact hΨ₁_bout
      · by_cases ht_ap1 : t = a_in + 1
        · rw [ht_ap1, hPer a_in]
          have hsh := hPA_Ψ₁.1.2.2.2.2 (Γ a_in) 1 0
          simp only [Int.cast_one, Int.cast_zero, add_zero] at hsh
          rw [hsh, hΨ₁_ain]
        · have ht_Ioo : t ∈ Set.Ioo b_out (a_in + 1) :=
            ⟨lt_of_le_of_ne ht.1 (Ne.symm ht_b), lt_of_le_of_ne ht.2 ht_ap1⟩
          apply hΨ₁_supp_fix
          intro k n hInK
          let m : ℤ := if 0 ≤ σ_side then k else -k
          let s : ℝ := t - (m : ℝ)
          have hGs : Γ s = ((Γ t).1 - (m : ℝ), (Γ t).2) := by
            have h := hInt t (-m)
            simpa [s, sub_eq_add_neg] using h
          have hAlign_s : ((Φ_align (Γ t)).1 - (k : ℝ), (Φ_align (Γ t)).2 - (n : ℝ)) =
              ((Φ_align (Γ s)).1, (Φ_align (Γ s)).2 - (n : ℝ)) := by
            ext
            · dsimp only
              rw [hAlign_fst, hAlign_fst, hGs]
              dsimp [m]
              rcases hσ_side with rfl | rfl <;> simp <;> norm_num <;> ring
            · dsimp only
              rcases hσ_side with rfl | rfl <;> simp [Φ_align, hGs] <;> norm_num
          rw [hAlign_s] at hInK
          by_cases hs_big : (K_s : ℝ) ≤ |s|
          · have hout := hOut_Ks s hs_big
            have hkx : -2 * δ ≤ (Φ_align (Γ s)).1 ∧ (Φ_align (Γ s)).1 ≤ 1 - 3 * δ :=
              @hKsupp_x ((Φ_align (Γ s)).1, (Φ_align (Γ s)).2 - (n : ℝ)) hInK
            have habs_lt : |(Φ_align (Γ s)).1| < 3 := by
              rw [abs_lt]; exact ⟨by linarith [hkx.1, hδ.2], by linarith [hkx.2, hδ.1]⟩
            linarith
          · push_neg at hs_big
            have hs_mem : s ∈ Set.Icc (-(K_s : ℝ)) (K_s : ℝ) :=
              ⟨(abs_lt.mp hs_big).1.le, (abs_lt.mp hs_big).2.le⟩
            by_cases hn0 : n = 0
            · subst hn0
              simp only [Int.cast_zero, sub_zero] at hInK
              have hs_out_ab : s < a_in ∨ b_out < s := by
                by_cases hm : m ≤ 0
                · right
                  have hmr : (m : ℝ) ≤ 0 := by exact_mod_cast hm
                  dsimp [s]; linarith [ht_Ioo.1]
                · left
                  have hm1 : 1 ≤ m := by omega
                  have hmr : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
                  dsimp [s]; linarith [ht_Ioo.2]
              rcases hs_out_ab with hs_lt_a | hs_gt_b
              · rcases le_or_gt s t_a0 with hs_le_a0 | hs_gt_a0
                · exact Set.disjoint_left.mp hKsupp_disj hInK
                    (Or.inl (Or.inl ⟨s, ⟨hs_mem.1, hs_le_a0⟩, rfl⟩))
                · have hkx : -2 * δ ≤ (Φ_align (Γ s)).1 ∧ (Φ_align (Γ s)).1 ≤ 1 - 3 * δ :=
                    hKsupp_x hInK
                  linarith [hCollar_lt s (Or.inl ⟨hs_gt_a0, hs_lt_a⟩), hkx.1]
              · rcases lt_or_ge s t_b0 with hs_lt_b0 | hs_ge_b0
                · have hkx : -2 * δ ≤ (Φ_align (Γ s)).1 ∧ (Φ_align (Γ s)).1 ≤ 1 - 3 * δ :=
                    hKsupp_x hInK
                  linarith [hCollar_lt s (Or.inr ⟨hs_gt_b, hs_lt_b0⟩), hkx.1]
                · exact Set.disjoint_left.mp hKsupp_disj hInK
                    (Or.inl (Or.inr ⟨s, ⟨hs_ge_b0, hs_mem.2⟩, rfl⟩))
            · by_cases hn_bound : -(N_y : ℤ) ≤ n ∧ n ≤ (N_y : ℤ)
              · have hn_S : n ∈ S_ny :=
                  Finset.mem_erase.mpr ⟨hn0, Finset.mem_Icc.mpr hn_bound⟩
                exact Set.disjoint_left.mp hKsupp_disj hInK
                  (Or.inr (Set.mem_biUnion hn_S ⟨Φ_align (Γ s), ⟨s, hs_mem, rfl⟩, rfl⟩))
              · have hy_s : (Φ_align (Γ s)).2 ∈ Set.Ioo y_lo y_hi := by
                  have hy := hy_all s
                  rcases hσ_side with rfl | rfl <;> simp [Φ_align] <;> norm_num <;>
                    exact ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
                have hy_k : (Φ_align (Γ s)).2 - (n : ℝ) ∈ Set.Ioo y_lo y_hi :=
                  (hKsupp_y hInK).2
                by_cases hn_lt : n < -(N_y : ℤ)
                · have hn_le : n ≤ -(N_y : ℤ) - 1 := by omega
                  have hnr : (n : ℝ) ≤ -(N_y : ℝ) - 1 := by exact_mod_cast hn_le
                  linarith [hy_k.2, hy_s.1]
                · have hn_gt : (N_y : ℤ) + 1 ≤ n := by omega
                  have hnr : (N_y : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_gt
                  linarith [hy_k.1, hy_s.2]

    
    have hNorm_ain : -1 < σ_side * ((Γ a_in).1 - ((m₀ : ℝ) + c_v)) ∧
        σ_side * ((Γ a_in).1 - ((m₀ : ℝ) + c_v)) < 0 := by
      let α_a : ℝ := (a_in - t_a0) / (t_in - t_a0)
      have hden : 0 < t_in - t_a0 := by linarith
      have hα0 : 0 < α_a := div_pos (by linarith) hden
      have hα1 : α_a < 1 := (div_lt_one hden).mpr (by linarith)
      have heq_t : (1 - α_a) * t_a0 + α_a * t_in = a_in := by
        dsimp [α_a]; field_simp [ne_of_gt hden]; ring
      have hval := hAff_a0 α_a ⟨le_of_lt hα0, le_of_lt hα1⟩
      rw [heq_t] at hval
      have h1 : σ_side * ((Γ a_in).1 - ((m₀ : ℝ) + c_v)) =
          (1 - α_a) * (σ_side * ((Γ t_a0).1 - ((m₀ : ℝ) + c_v))) := by
        rw [hval]; simp [htin_x]; ring
      rw [h1]; exact ⟨by nlinarith [hNorm_a0.1, hNorm_a0.2], by nlinarith [hNorm_a0.2]⟩

    have hNorm_bout : -1 < σ_side * ((Γ b_out).1 - ((m₀ : ℝ) + c_v)) ∧
        σ_side * ((Γ b_out).1 - ((m₀ : ℝ) + c_v)) < 0 := by
      let α_b : ℝ := (b_out - t_out) / (t_b0 - t_out)
      have hden : 0 < t_b0 - t_out := by linarith
      have hα0 : 0 < α_b := div_pos (by linarith) hden
      have hα1 : α_b < 1 := (div_lt_one hden).mpr (by linarith)
      have heq_t : (1 - α_b) * t_out + α_b * t_b0 = b_out := by
        dsimp [α_b]; field_simp [ne_of_gt hden]; ring
      have hval := hAff_b0 α_b ⟨le_of_lt hα0, le_of_lt hα1⟩
      rw [heq_t] at hval
      have h1 : σ_side * ((Γ b_out).1 - ((m₀ : ℝ) + c_v)) =
          α_b * (σ_side * ((Γ t_b0).1 - ((m₀ : ℝ) + c_v))) := by
        rw [hval]; simp [htout_x]; ring
      rw [h1]; exact ⟨by nlinarith [hNorm_b0.1, hNorm_b0.2], by nlinarith [hNorm_b0.2]⟩

    have hAff_ain_in : ∀ α ∈ Set.Icc (0 : ℝ) 1,
        Γ ((1 - α) * a_in + α * t_in) = (1 - α) • Γ a_in + α • Γ t_in := by
      let r_a : ℝ := (a_in - t_a0) / (t_in - t_a0)
      have hden : 0 < t_in - t_a0 := by linarith
      have hr : r_a ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) (le_of_lt hden),
         le_of_lt ((div_lt_one hden).mpr (by linarith))⟩
      have heq : (1 - r_a) * t_a0 + r_a * t_in = a_in := by
        dsimp [r_a]; field_simp [ne_of_gt hden]; ring
      intro α hα
      simpa [heq] using hAffSub hAff_a0 hr ⟨by norm_num, le_rfl⟩ α hα

    have hAff_out_bout : ∀ α ∈ Set.Icc (0 : ℝ) 1,
        Γ ((1 - α) * t_out + α * b_out) = (1 - α) • Γ t_out + α • Γ b_out := by
      let s_b : ℝ := (b_out - t_out) / (t_b0 - t_out)
      have hden : 0 < t_b0 - t_out := by linarith
      have hs : s_b ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) (le_of_lt hden),
         le_of_lt ((div_lt_one hden).mpr (by linarith))⟩
      have heq : (1 - s_b) * t_out + s_b * t_b0 = b_out := by
        dsimp [s_b]; field_simp [ne_of_gt hden]; ring
      intro α hα
      simpa [heq] using hAffSub hAff_b0 ⟨le_rfl, by norm_num⟩ hs α hα

    have hAvoid_ain : ∀ m : ℤ, (Γ a_in).1 ≠ (m : ℝ) + c_v :=
      hAvoid_pt_of_in hNorm_ain.1 hNorm_ain.2
    have hAvoid_bout : ∀ m : ℤ, (Γ b_out).1 ≠ (m : ℝ) + c_v :=
      hAvoid_pt_of_in hNorm_bout.1 hNorm_bout.2
    have hAvoid_ap1 : ∀ m : ℤ, (Γ (a_in + 1)).1 ≠ (m : ℝ) + c_v := by
      intro m hEq
      rw [hPer a_in] at hEq
      dsimp only at hEq
      exact hAvoid_ain (m - 1) (by push_cast; linarith)

    obtain ⟨ts_act, hBr_act, hAv_act⟩ := hPA_ab a_in b_out ha_lt_b hAvoid_ain hAvoid_bout
    obtain ⟨ts_rem, hBr_rem, hAv_rem⟩ := hPA_ab b_out (a_in + 1) hb_lt_ap1 hAvoid_bout hAvoid_ap1

    have hCnt_act : wt3CrossCount Γ ts_act c_v = 2 :=
      hCross_two Set.univ c_v a_in t_in t_out b_out Γ m₀ σ_side ts_act
        hExc ha_in_lt hb_out_gt hAff_ain_in hAff_out_bout
        hNorm_ain.1 hNorm_ain.2 hNorm_bout.1 hNorm_bout.2 hBr_act hAv_act

    obtain ⟨ts_per, hBr_per, hAv_per_imp, hCnt_per⟩ :=
      hPA_concat a_in b_out (a_in + 1) c_v Γ ts_act ts_rem ha_lt_b hb_lt_ap1 hBr_act hBr_rem
    have hAv_per : wt3AvoidsGrid Γ ts_per c_v := hAv_per_imp hAv_act hAv_rem
    have hCnt_0_eq : wt3CrossCount Γ ts₀ c_v = 2 + wt3CrossCount Γ ts_rem c_v := by
      rw [← hCross_shift a_in ts_per hBr_per hAv_per, hCnt_per, hCnt_act]

    let Γ' : ℝ → ℝ × ℝ := Ψ₁ ∘ Γ
    have hPer' : ∀ θ : ℝ, Γ' (θ + 1) = ((Γ' θ).1 + 1, (Γ' θ).2) := by
      intro θ
      dsimp [Γ']
      rw [hPer θ]
      have hsh := hPA_Ψ₁.1.2.2.2.2 (Γ θ) 1 0
      simpa using hsh

    have hPA_act' : wt2Is1DPAOn a_in b_out Γ' :=
      hPA_Ψ₁.2.2 a_in b_out Γ ha_lt_b (hPA_of_breaks a_in b_out Γ ts_act ha_lt_b hBr_act)
    obtain ⟨_, ts'_act, hBr'_act⟩ := hPA_act'
    obtain ⟨hAv'_act, hCnt'_act⟩ :=
      hCross_zero a_in b_out c_v Γ' ts'_act m_c ha_lt_b hBr'_act hPushed_in

    have hList_in_rem : ∀ x ∈ ts_rem, x ∈ Set.Icc b_out (a_in + 1) := by
      obtain ⟨_, hpw, hh, hl, _⟩ := hBr_rem
      intro x hx
      cases ts_rem with
      | nil => simp at hh
      | cons hd tl =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hd
        have hle1 : b_out ≤ x := by
          rcases List.mem_cons.mp hx with rfl | hxtl
          · exact le_rfl
          · exact le_of_lt ((List.pairwise_cons.mp hpw).1 x hxtl)
        have hpw_le : List.Pairwise (· ≤ ·) (b_out :: tl) := hpw.imp le_of_lt
        have hle2 : ∀ (u : ℝ) (ys : List ℝ), List.Pairwise (· ≤ ·) (u :: ys) →
            (u :: ys).getLast? = some (a_in + 1) → ∀ z ∈ u :: ys, z ≤ a_in + 1 := by
          intro u ys; induction ys generalizing u with
          | nil =>
            intro _ hl' z hz
            simp only [List.getLast?_singleton, Option.some.injEq] at hl'
            subst hl'; rcases List.mem_singleton.mp hz with rfl; exact le_rfl
          | cons y ys' ih_ys =>
            intro hpw' hl' z hz
            rw [List.getLast?_cons_cons] at hl'
            rcases List.pairwise_cons.mp hpw' with ⟨hu, hpw_ys⟩
            rcases List.mem_cons.mp hz with rfl | hzys
            · exact le_trans (hu y List.mem_cons_self) (ih_ys y hpw_ys hl' y List.mem_cons_self)
            · exact ih_ys y hpw_ys hl' z hzys
        exact ⟨hle1, hle2 b_out tl hpw_le hl x hx⟩

    have hBr'_rem : wt3IsValidPABreaks b_out (a_in + 1) Γ' ts_rem := by
      obtain ⟨hlen, hpw, hh, hl, haff⟩ := hBr_rem
      refine ⟨hlen, hpw, hh, hl, fun i hi α hα => ?_⟩
      have ht0 := hList_in_rem _ (List.getElem_mem (Nat.lt_of_succ_lt hi))
      have ht1 := hList_in_rem _ (List.getElem_mem hi)
      have ht_m : (1 - α) * ts_rem[i]'(Nat.lt_of_succ_lt hi) + α * ts_rem[i + 1]'hi ∈
          Set.Icc b_out (a_in + 1) :=
        ⟨by nlinarith [ht0.1, ht1.1, hα.1, hα.2], by nlinarith [ht0.2, ht1.2, hα.1, hα.2]⟩
      dsimp only [Γ', Function.comp_apply]
      rw [hΨ₁_fix_rem _ ht_m, hΨ₁_fix_rem _ ht0, hΨ₁_fix_rem _ ht1]
      exact haff i hi α hα

    have hAv'_rem : wt3AvoidsGrid Γ' ts_rem c_v := by
      intro t ht m
      dsimp only [Γ', Function.comp_apply]
      rw [hΨ₁_fix_rem t (hList_in_rem t ht)]
      exact hAv_rem t ht m

    have hCnt'_rem : wt3CrossCount Γ' ts_rem c_v = wt3CrossCount Γ ts_rem c_v := by
      unfold wt3CrossCount
      congr 1
      apply List.map_congr_left
      intro i _
      split_ifs with hi
      · dsimp only [Γ', Function.comp_apply]
        rw [hΨ₁_fix_rem _ (hList_in_rem _ (List.getElem_mem hi)),
            hΨ₁_fix_rem _ (hList_in_rem _ (List.getElem_mem (Nat.lt_of_succ_lt hi)))]
      · rfl

    obtain ⟨ts'_per, hBr'_per, hAv'_per_imp, hCnt'_per⟩ :=
      hPA_concat a_in b_out (a_in + 1) c_v Γ' ts'_act ts_rem ha_lt_b hb_lt_ap1 hBr'_act hBr'_rem
    have hAv'_per : wt3AvoidsGrid Γ' ts'_per c_v := hAv'_per_imp hAv'_act hAv'_rem

    
    let k_0 : ℤ := Int.floor a_in + 1
    have hk0_gt : a_in < (k_0 : ℝ) := by
      dsimp [k_0]; push_cast; exact Int.lt_floor_add_one a_in
    have hk0_le : (k_0 : ℝ) ≤ a_in + 1 := by
      dsimp [k_0]; push_cast; linarith [Int.floor_le a_in]
    have hAvoid'_k0 : ∀ m : ℤ, (Γ' (k_0 : ℝ)).1 ≠ (m : ℝ) + c_v := by
      rcases le_or_gt (k_0 : ℝ) b_out with hk_le_b | hk_gt_b
      · intro m hEq
        have hmem := hPushed_in (k_0 : ℝ) ⟨le_of_lt hk0_gt, hk_le_b⟩
        dsimp only [Γ', Function.comp_apply] at hEq
        rw [hEq] at hmem
        have h1 : (m_c : ℝ) < (m : ℝ) := by linarith [hmem.1]
        have h2 : (m : ℝ) < (m_c : ℝ) + 1 := by linarith [hmem.2]
        have hz1 : m_c < m := by exact_mod_cast h1
        have hz2 : m < m_c + 1 := by exact_mod_cast h2
        omega
      · intro m
        dsimp only [Γ', Function.comp_apply]
        rw [hΨ₁_fix_rem (k_0 : ℝ) ⟨le_of_lt hk_gt_b, hk0_le⟩]
        exact hAvoid_int_param k_0 m

    have hEx_ts'0 : ∃ ts'_0 : List ℝ,
        wt3IsValidPABreaks 0 1 Γ' ts'_0 ∧ wt3AvoidsGrid Γ' ts'_0 c_v := by
      rcases lt_or_eq_of_le hk0_le with hk0_lt | hk0_eq
      · obtain ⟨ts'_1, hBr'_1, hAv'_1_imp⟩ :=
          hPA_restrict a_in (a_in + 1) a_in (k_0 : ℝ) c_v Γ' ts'_per
            le_rfl hk0_gt (le_of_lt hk0_lt) hBr'_per
        have hAv'_1 : wt3AvoidsGrid Γ' ts'_1 c_v :=
          hAv'_1_imp hAv'_per (by dsimp [Γ']; rw [hΨ₁_ain]; exact hAvoid_ain) hAvoid'_k0
        obtain ⟨ts'_2, hBr'_2, hAv'_2_imp⟩ :=
          hPA_restrict a_in (a_in + 1) (k_0 : ℝ) (a_in + 1) c_v Γ' ts'_per
            (le_of_lt hk0_gt) hk0_lt le_rfl hBr'_per
        have hAv'_2 : wt3AvoidsGrid Γ' ts'_2 c_v :=
          hAv'_2_imp hAv'_per hAvoid'_k0 (by
            intro m hEq
            rw [hPer' a_in] at hEq
            dsimp [Γ'] at hEq
            rw [hΨ₁_ain] at hEq
            exact hAvoid_ain (m - 1) (by push_cast; linarith))
        obtain ⟨hBr'_1s, hAv'_1s⟩ := hShiftBreaks (-(k_0 - 1)) hPer' hBr'_1 hAv'_1
        obtain ⟨hBr'_2s, hAv'_2s⟩ := hShiftBreaks (-k_0) hPer' hBr'_2 hAv'_2
        let mid : ℝ := a_in + 1 - (k_0 : ℝ)
        have hmid_0 : 0 < mid := by dsimp [mid]; linarith
        have hmid_1 : mid < 1 := by dsimp [mid]; linarith
        have hBr'_2s' : wt3IsValidPABreaks 0 mid Γ' (ts'_2.map (fun t => t + ((-k_0 : ℤ) : ℝ))) := by
          convert hBr'_2s using 2 <;> [push_cast; (dsimp [mid]; push_cast)] <;> ring
        have hBr'_1s' : wt3IsValidPABreaks mid 1 Γ'
            (ts'_1.map (fun t => t + ((-(k_0 - 1) : ℤ) : ℝ))) := by
          convert hBr'_1s using 2 <;> [(dsimp [mid]; push_cast); push_cast] <;> ring
        obtain ⟨ts'_0, hBr'_0, hAv'_0_imp, _⟩ :=
          hPA_concat 0 mid 1 c_v Γ' _ _ hmid_0 hmid_1 hBr'_2s' hBr'_1s'
        exact ⟨ts'_0, hBr'_0, hAv'_0_imp hAv'_2s hAv'_1s⟩
      · obtain ⟨hBr'_s, hAv'_s⟩ := hShiftBreaks (-(k_0 - 1)) hPer' hBr'_per hAv'_per
        refine ⟨ts'_per.map (fun t => t + ((-(k_0 - 1) : ℤ) : ℝ)), ?_, hAv'_s⟩
        convert hBr'_s using 2 <;> push_cast <;> linarith

    obtain ⟨ts'_0, hBr'_0, hAv'_0⟩ := hEx_ts'0
    have hShift' := (hPA_periodic c_v Γ' ts'_0 hPer' hBr'_0 hAv'_0).2 a_in ts'_per hBr'_per hAv'_per
    refine ⟨Ψ₁, Ψ₁_inv, ts'_0, hPA_Ψ₁, hΨ₁_strip_fix, hBr'_0, hAv'_0, ?_⟩
    rw [← hShift', hCnt'_per, hCnt'_act, hCnt'_rem, hCnt_0_eq]
    omega

  
  
  
  have hPartSubstrip : ∀ (y_lo y_hi y_tgt : ℝ) (Γ : ℝ → ℝ × ℝ),
      y_lo < y_tgt → y_tgt < y_hi → y_hi - y_lo ≤ 1 →
      (∀ θ : ℝ, Γ (θ + 1) = ((Γ θ).1 + 1, (Γ θ).2)) →
      Set.InjOn Γ Set.univ →
      wt2Is1DPAOn 0 1 Γ →
      (∀ θ ∈ Set.Icc (0 : ℝ) 1, (Γ θ).2 ∈ Set.Ioo y_lo y_hi) →
      ∃ Ψ_s Ψ_s_inv : ℝ × ℝ → ℝ × ℝ,
        wt2IsZ2PAHomeo Ψ_s Ψ_s_inv ∧
        (∀ p : ℝ × ℝ, (∀ n : ℤ, p.2 - (n : ℝ) ∉ Set.Ioo y_lo y_hi) → Ψ_s p = p) ∧
        (∀ θ : ℝ, Ψ_s (Γ θ) = (θ, y_tgt)) := by
    intro y_lo y_hi y_tgt Γ₀ hy_lo_tgt hy_tgt_hi hy_span hPer₀ hInj₀ hPA₀ hy_01₀
    have hy_lt : y_lo < y_hi := lt_trans hy_lo_tgt hy_tgt_hi
    obtain ⟨ts_init, c_v, hcv, hBr_init, hAv_init⟩ := hGeneric_cv 0 1 Γ₀ zero_lt_one hPA₀
    have hInd : ∀ N : ℕ, ∀ (Γ : ℝ → ℝ × ℝ) (ts₀ : List ℝ),
        (∀ θ : ℝ, Γ (θ + 1) = ((Γ θ).1 + 1, (Γ θ).2)) →
        Set.InjOn Γ Set.univ →
        (∀ θ ∈ Set.Icc (0 : ℝ) 1, (Γ θ).2 ∈ Set.Ioo y_lo y_hi) →
        wt3IsValidPABreaks 0 1 Γ ts₀ →
        wt3AvoidsGrid Γ ts₀ c_v →
        wt3CrossCount Γ ts₀ c_v = N →
        ∃ Ψ_s Ψ_s_inv : ℝ × ℝ → ℝ × ℝ,
          wt2IsZ2PAHomeo Ψ_s Ψ_s_inv ∧
          (∀ p : ℝ × ℝ, (∀ n : ℤ, p.2 - (n : ℝ) ∉ Set.Ioo y_lo y_hi) → Ψ_s p = p) ∧
          (∀ θ : ℝ, Ψ_s (Γ θ) = (θ, y_tgt)) := by
      intro N
      refine Nat.strong_induction_on N (fun N ih Γ ts₀ hPer hInj hy_01 hBr0 hAv0 hCnt => ?_)
      have hInt := hPerInt hPer
      have hy_all : ∀ θ : ℝ, (Γ θ).2 ∈ Set.Ioo y_lo y_hi := by
        intro θ
        let k : ℤ := Int.floor θ
        let u : ℝ := θ - (k : ℝ)
        have hu : u ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨sub_nonneg.mpr (Int.floor_le θ),
           sub_le_iff_le_add'.mpr (le_of_lt (Int.lt_floor_add_one θ))⟩
        have hsplit : θ = u + (k : ℝ) := by dsimp [u]; ring
        rw [hsplit, hInt]; exact hy_01 u hu
      have hModInj : ∀ θ₁ θ₂ : ℝ, ∀ k n : ℤ,
          Γ θ₁ = ((Γ θ₂).1 + (k : ℝ), (Γ θ₂).2 + (n : ℝ)) →
          θ₁ = θ₂ + (k : ℝ) ∧ n = 0 := by
        intro θ₁ θ₂ k n hEq
        have hy1 := hy_all θ₁
        have hy2 := hy_all θ₂
        have hEq2 : (Γ θ₁).2 = (Γ θ₂).2 + (n : ℝ) := congrArg Prod.snd hEq
        have hn_lo : (-1 : ℝ) < (n : ℝ) := by linarith [hy1.1, hy2.2]
        have hn_hi : (n : ℝ) < 1 := by linarith [hy1.2, hy2.1]
        have hz1 : (-1 : ℤ) < n := by exact_mod_cast hn_lo
        have hz2 : n < 1 := by exact_mod_cast hn_hi
        have hn0 : n = 0 := by omega
        subst hn0
        simp only [Int.cast_zero, add_zero] at hEq
        rw [← hInt θ₂ k] at hEq
        exact ⟨hInj trivial trivial hEq, rfl⟩
      rcases hPer_dich c_v Γ ts₀ hcv hPer hBr0 hAv0 with
        ⟨_, t_star, _, _, _, hPA_u, hIn_u⟩ | ⟨h3, hExExc⟩
      · exact hBase_sub y_lo y_hi y_tgt t_star Γ hy_lo_tgt hy_tgt_hi hy_span hPer hInj hPA_u hy_all hIn_u
      · obtain ⟨Ψ₁, Ψ₁_inv, ts'_0, hPA_Ψ₁, hΨ₁_fix, hBr'_0, hAv'_0, hDrop⟩ :=
          hPeriodicStep y_lo y_hi c_v Γ ts₀ hcv hy_lt hPer hModInj hy_all hBr0 hAv0 h3 hExExc
        have hlt : wt3CrossCount (Ψ₁ ∘ Γ) ts'_0 c_v < N := by rw [← hCnt]; omega
        obtain ⟨hFix_lo, hFix_hi⟩ := hSubstripFixLines hy_span hΨ₁_fix
        obtain ⟨Ψ₂, Ψ₂_inv, hPA_Ψ₂, hΨ₂_fix, hΨ₂_tgt⟩ :=
          ih (wt3CrossCount (Ψ₁ ∘ Γ) ts'_0 c_v) hlt (Ψ₁ ∘ Γ) ts'_0
            (fun θ => by
              dsimp only [Function.comp_apply]
              rw [hPer θ]
              simpa using hPA_Ψ₁.1.2.2.2.2 (Γ θ) 1 0)
            (fun θ₁ _ θ₂ _ hEq => hInj trivial trivial
              (Function.LeftInverse.injective hPA_Ψ₁.1.2.2.1 hEq))
            (fun θ _ => hStripPres hPA_Ψ₁.1 hy_lt hFix_lo hFix_hi (Γ θ) (hy_all θ))
            hBr'_0 hAv'_0 rfl
        refine ⟨Ψ₂ ∘ Ψ₁, Ψ₁_inv ∘ Ψ₂_inv,
          hHomeo_comp Ψ₁ Ψ₁_inv Ψ₂ Ψ₂_inv hPA_Ψ₁ hPA_Ψ₂,
          fun p hp => by dsimp only [Function.comp_apply]; rw [hΨ₁_fix p hp, hΨ₂_fix p hp],
          fun θ => hΨ₂_tgt θ⟩
    exact hInd (wt3CrossCount Γ₀ ts_init c_v) Γ₀ ts_init hPer₀ hInj₀ hy_01₀ hBr_init hAv_init rfl

  
  
  
  have hPartGen : ∀ Γ : ℝ → ℝ × ℝ,
      (∀ θ : ℝ, Γ (θ + 1) = ((Γ θ).1 + 1, (Γ θ).2)) →
      (∀ θ₁ θ₂ : ℝ, ∀ k n : ℤ,
        Γ θ₁ = ((Γ θ₂).1 + (k : ℝ), (Γ θ₂).2 + (n : ℝ)) →
        θ₁ = θ₂ + (k : ℝ) ∧ n = 0) →
      wt2Is1DPAOn 0 1 Γ →
      ∃ Ψ_0 Ψ_0_inv : ℝ × ℝ → ℝ × ℝ,
        wt2IsZ2PAHomeo Ψ_0 Ψ_0_inv ∧
        (∀ θ : ℝ, Ψ_0 (Γ θ) = (θ, 1 / 2)) := by
    intro Γ₀ hPer₀ hModInj₀ hPA₀
    obtain ⟨ts_init, c_v, hcv, hBr_init, hAv_init⟩ := hGeneric_cv 0 1 Γ₀ zero_lt_one hPA₀
    have hInd : ∀ N : ℕ, ∀ (Γ : ℝ → ℝ × ℝ) (ts₀ : List ℝ),
        (∀ θ : ℝ, Γ (θ + 1) = ((Γ θ).1 + 1, (Γ θ).2)) →
        (∀ θ₁ θ₂ : ℝ, ∀ k n : ℤ,
          Γ θ₁ = ((Γ θ₂).1 + (k : ℝ), (Γ θ₂).2 + (n : ℝ)) →
          θ₁ = θ₂ + (k : ℝ) ∧ n = 0) →
        wt3IsValidPABreaks 0 1 Γ ts₀ →
        wt3AvoidsGrid Γ ts₀ c_v →
        wt3CrossCount Γ ts₀ c_v = N →
        ∃ Ψ_0 Ψ_0_inv : ℝ × ℝ → ℝ × ℝ,
          wt2IsZ2PAHomeo Ψ_0 Ψ_0_inv ∧
          (∀ θ : ℝ, Ψ_0 (Γ θ) = (θ, 1 / 2)) := by
      intro N
      refine Nat.strong_induction_on N (fun N ih Γ ts₀ hPer hModInj hBr0 hAv0 hCnt => ?_)
      rcases hPer_dich c_v Γ ts₀ hcv hPer hBr0 hAv0 with
        ⟨_, t_star, _, _, _, hPA_u, hIn_u⟩ | ⟨h3, hExExc⟩
      · exact hBase_gen hPartVert t_star Γ hPer hModInj hPA_u hIn_u
      · have hCont01 : ContinuousOn Γ (Set.Icc (0 : ℝ) 1) :=
          (hPA_of_breaks 0 1 Γ ts₀ zero_lt_one hBr0).1
        obtain ⟨u_lo, _, hu_lo⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, zero_le_one⟩
          (continuous_snd.comp_continuousOn hCont01)
        obtain ⟨u_hi, _, hu_hi⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩
          (continuous_snd.comp_continuousOn hCont01)
        have hmin_y : ∀ u ∈ Set.Icc (0 : ℝ) 1, (Γ u_lo).2 ≤ (Γ u).2 := isMinOn_iff.mp hu_lo
        have hmax_y : ∀ u ∈ Set.Icc (0 : ℝ) 1, (Γ u).2 ≤ (Γ u_hi).2 := isMaxOn_iff.mp hu_hi
        let y_lo : ℝ := (Γ u_lo).2 - 2
        let y_hi : ℝ := (Γ u_hi).2 + 2
        have hy_lt : y_lo < y_hi := by
          dsimp [y_lo, y_hi]
          linarith [hmin_y 0 ⟨le_rfl, zero_le_one⟩, hmax_y 0 ⟨le_rfl, zero_le_one⟩]
        have hInt := hPerInt hPer
        have hy_all : ∀ θ : ℝ, (Γ θ).2 ∈ Set.Ioo y_lo y_hi := by
          intro θ
          let k : ℤ := Int.floor θ
          let u : ℝ := θ - (k : ℝ)
          have hu : u ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨sub_nonneg.mpr (Int.floor_le θ),
             sub_le_iff_le_add'.mpr (le_of_lt (Int.lt_floor_add_one θ))⟩
          have hsplit : θ = u + (k : ℝ) := by dsimp [u]; ring
          rw [hsplit, hInt]
          dsimp [y_lo, y_hi]
          exact ⟨by linarith [hmin_y u hu], by linarith [hmax_y u hu]⟩
        obtain ⟨Ψ₁, Ψ₁_inv, ts'_0, hPA_Ψ₁, _, hBr'_0, hAv'_0, hDrop⟩ :=
          hPeriodicStep y_lo y_hi c_v Γ ts₀ hcv hy_lt hPer hModInj hy_all hBr0 hAv0 h3 hExExc
        have hlt : wt3CrossCount (Ψ₁ ∘ Γ) ts'_0 c_v < N := by rw [← hCnt]; omega
        obtain ⟨Ψ₂, Ψ₂_inv, hPA_Ψ₂, hΨ₂_tgt⟩ :=
          ih (wt3CrossCount (Ψ₁ ∘ Γ) ts'_0 c_v) hlt (Ψ₁ ∘ Γ) ts'_0
            (fun θ => by
              dsimp only [Function.comp_apply]
              rw [hPer θ]
              simpa using hPA_Ψ₁.1.2.2.2.2 (Γ θ) 1 0)
            (fun θ₁ θ₂ k n hEq => by
              dsimp only [Function.comp_apply] at hEq
              rw [← hPA_Ψ₁.1.2.2.2.2 (Γ θ₂) k n] at hEq
              exact hModInj θ₁ θ₂ k n (Function.LeftInverse.injective hPA_Ψ₁.1.2.2.1 hEq))
            hBr'_0 hAv'_0 rfl
        exact ⟨Ψ₂ ∘ Ψ₁, Ψ₁_inv ∘ Ψ₂_inv,
          hHomeo_comp Ψ₁ Ψ₁_inv Ψ₂ Ψ₂_inv hPA_Ψ₁ hPA_Ψ₂,
          fun θ => hΨ₂_tgt θ⟩
    exact hInd (wt3CrossCount Γ₀ ts_init c_v) Γ₀ ts_init hPer₀ hModInj₀ hBr_init hAv_init rfl

  exact ⟨hPartVert, hPartSubstrip, hPartGen⟩


theorem torus2_meridian_band_pl_collar_untangling : ∀ (e_rim : R3 → Torus3) (f_band : ℝ × ℝ → ℝ × ℝ),
      Set.MapsTo e_rim {u : R3 | max (|u 0|) (|u 1|) = 1 ∧ |u 2| ≤ 1 / 2} wtCutTmerModel →
      Set.InjOn e_rim {u : R3 | max (|u 0|) (|u 1|) = 1 ∧ |u 2| ≤ 1 / 2} →
      wtIsValidPAWaistBand2D e_rim f_band →
      ∃ (σ₀ σ₂ : ℝ) (Ψ_col Ψ_col_inv : Torus3 → Torus3),
        (σ₀ = 1 ∨ σ₀ = -1) ∧
        (σ₂ = 1 ∨ σ₂ = -1) ∧
        ContinuousOn Ψ_col wtCutRcol ∧
        ContinuousOn Ψ_col_inv wtCutRcol ∧
        Set.MapsTo Ψ_col wtCutRcol wtCutRcol ∧
        Set.MapsTo Ψ_col_inv wtCutRcol wtCutRcol ∧
        Set.MapsTo Ψ_col wtCutTmerModel wtCutTmerModel ∧
        Set.MapsTo Ψ_col_inv wtCutTmerModel wtCutTmerModel ∧
        (∀ q ∈ wtCutRcol, Ψ_col_inv (Ψ_col q) = q) ∧
        (∀ q ∈ wtCutRcol, Ψ_col (Ψ_col_inv q) = q) ∧
        (∀ x : R3, x ∈ closedCube3 (1 / 2) → max (|x 0|) (|x 1|) = 1 / 4 →
          Ψ_col (torus3Proj x) = torus3Proj x ∧ Ψ_col_inv (torus3Proj x) = torus3Proj x) ∧
        (∀ x : R3, x ∈ closedCube3 (1 / 2) → max (|x 0|) (|x 1|) = 1 / 8 → 1 / 8 ≤ |x 2| →
          Ψ_col_inv (torus3Proj x) = e_rim (wtP3MapU σ₀ σ₂ x)) :=
by
  intro e_rim f_band hMaps_rim hInj_rim hValid_band

  
  have hBij_comp : ∀ {Φ₁ Φ₁_inv Φ₂ Φ₂_inv : ℝ × ℝ → ℝ × ℝ},
      wt2IsZ2EquivBij Φ₁ Φ₁_inv →
      wt2IsZ2EquivBij Φ₂ Φ₂_inv →
      wt2IsZ2EquivBij (Φ₂ ∘ Φ₁) (Φ₁_inv ∘ Φ₂_inv) := by
    rintro Φ₁ Φ₁_inv Φ₂ Φ₂_inv ⟨hC₁, hC₁i, hL₁, hR₁, hEq₁⟩ ⟨hC₂, hC₂i, hL₂, hR₂, hEq₂⟩
    refine ⟨hC₂.comp hC₁, hC₁i.comp hC₂i, ?_, ?_, ?_⟩
    · intro p
      change Φ₁_inv (Φ₂_inv (Φ₂ (Φ₁ p))) = p
      rw [hL₂, hL₁]
    · intro q
      change Φ₂ (Φ₁ (Φ₁_inv (Φ₂_inv q))) = q
      rw [hR₁, hR₂]
    · intro p k n
      change Φ₂ (Φ₁ (p.1 + (k : ℝ), p.2 + (n : ℝ))) = ((Φ₂ (Φ₁ p)).1 + (k : ℝ), (Φ₂ (Φ₁ p)).2 + (n : ℝ))
      rw [hEq₁, hEq₂]

  have hIso_inv : ∀ {Ψ Ψ_inv : ℝ × ℝ → ℝ × ℝ},
      wt2IsZ2EquivBij Ψ Ψ_inv →
      wt2IsZ2EquivIsotopicToId Ψ →
      wt2IsZ2EquivIsotopicToId Ψ_inv := by
    rintro Ψ Ψ_inv ⟨_, hC_inv, hLeft, hRight, hEq⟩ ⟨H, hCont_H, hBij_H, hEq_H, hH0, hH1⟩
    have hEq_inv : ∀ (q : ℝ × ℝ) (k n : ℤ),
        Ψ_inv (q.1 + (k : ℝ), q.2 + (n : ℝ)) = ((Ψ_inv q).1 + (k : ℝ), (Ψ_inv q).2 + (n : ℝ)) := by
      intro q k n
      have h1 := hEq (Ψ_inv q) k n
      rw [hRight q] at h1
      have h2 := congrArg Ψ_inv h1
      rw [hLeft] at h2
      exact h2.symm
    let step : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun tq => (1 - tq.1, Ψ_inv tq.2)
    have hCont_step : Continuous step :=
      (continuous_const.sub continuous_fst).prodMk (hC_inv.comp continuous_snd)
    have hMaps_step : Set.MapsTo step
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
      rintro ⟨t, q⟩ ⟨⟨ht0, ht1⟩, _⟩
      exact ⟨⟨by linarith, by linarith⟩, trivial⟩
    refine ⟨fun tq => H (step tq), hCont_H.comp hCont_step.continuousOn hMaps_step, ?_, ?_, ?_, ?_⟩
    · intro t ht
      have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hBij_inv : Function.Bijective Ψ_inv := ⟨Function.LeftInverse.injective hRight,
        fun p => ⟨Ψ p, hLeft p⟩⟩
      exact (hBij_H (1 - t) ht').comp hBij_inv
    · intro t ht q k n
      have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      dsimp only [step]
      rw [hEq_inv q k n, hEq_H (1 - t) ht' (Ψ_inv q) k n]
    · intro q
      dsimp only [step]
      rw [sub_zero, hH1 (Ψ_inv q), hRight q]
    · intro q
      dsimp only [step]
      rw [sub_self, hH0 (Ψ_inv q)]

  have hIso_comp : ∀ {Φ₁ Φ₂ : ℝ × ℝ → ℝ × ℝ},
      wt2IsZ2EquivIsotopicToId Φ₁ →
      wt2IsZ2EquivIsotopicToId Φ₂ →
      wt2IsZ2EquivIsotopicToId (Φ₂ ∘ Φ₁) := by
    rintro Φ₁ Φ₂ ⟨H₁, hCont₁, hBij₁, hEq₁, hH₁0, hH₁1⟩ ⟨H₂, hCont₂, hBij₂, hEq₂, hH₂0, hH₂1⟩
    let S_dom : Set (ℝ × (ℝ × ℝ)) := Set.Icc (0 : ℝ) 1 ×ˢ Set.univ
    let step : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun tp => (tp.1, H₁ tp)
    have hCont_step : ContinuousOn step S_dom := by
      rw [continuousOn_iff_continuous_restrict] at hCont₁ ⊢
      exact (continuous_fst.comp continuous_subtype_val).prodMk hCont₁
    have hMaps_step : Set.MapsTo step S_dom S_dom := by
      rintro ⟨t, p⟩ ⟨ht, _⟩
      exact ⟨ht, trivial⟩
    refine ⟨fun tp => H₂ (step tp), hCont₂.comp hCont_step hMaps_step, ?_, ?_, ?_, ?_⟩
    · intro t ht
      exact (hBij₂ t ht).comp (hBij₁ t ht)
    · intro t ht p k n
      dsimp only [step]
      rw [hEq₁ t ht p k n, hEq₂ t ht (H₁ (t, p)) k n]
    · intro p
      dsimp only [step]
      rw [hH₁0 p, hH₂0 p]
    · intro p
      dsimp only [step]
      rw [hH₁1 p, hH₂1 (Φ₁ p)]
      rfl

  have hStripPres : ∀ {Ψ Ψ_inv : ℝ × ℝ → ℝ × ℝ} {y_a y_b : ℝ},
      wt2IsZ2EquivBij Ψ Ψ_inv →
      y_a < y_b →
      (∀ x : ℝ, Ψ (x, y_a) = (x, y_a)) →
      (∀ x : ℝ, Ψ (x, y_b) = (x, y_b)) →
      ∀ p : ℝ × ℝ, p.2 ∈ Set.Ioo y_a y_b → (Ψ p).2 ∈ Set.Ioo y_a y_b := by
    rintro Ψ Ψ_inv y_a y_b ⟨hC_Ψ, _, hLeft_Ψ, _, _⟩ hab hFix_a hFix_b p ⟨hp_lo, hp_hi⟩
    have hInj_Ψ : Function.Injective Ψ := Function.LeftInverse.injective hLeft_Ψ
    let g : ℝ → ℝ := fun t => (Ψ (p.1, t)).2
    have hg_cont : Continuous g :=
      continuous_snd.comp (hC_Ψ.comp (continuous_const.prodMk continuous_id))
    have hne_a : ∀ t : ℝ, t ≠ y_a → g t ≠ y_a := by
      intro t ht hgt
      have hEq : Ψ (p.1, t) = Ψ ((Ψ (p.1, t)).1, y_a) := by
        rw [hFix_a]
        exact Prod.ext rfl hgt
      have hpt := hInj_Ψ hEq
      exact ht (congrArg Prod.snd hpt)
    have hne_b : ∀ t : ℝ, t ≠ y_b → g t ≠ y_b := by
      intro t ht hgt
      have hEq : Ψ (p.1, t) = Ψ ((Ψ (p.1, t)).1, y_b) := by
        rw [hFix_b]
        exact Prod.ext rfl hgt
      have hpt := hInj_Ψ hEq
      exact ht (congrArg Prod.snd hpt)
    constructor
    · by_contra hle
      push_neg at hle
      have hlt : g p.2 < y_a := lt_of_le_of_ne hle (hne_a p.2 (ne_of_gt hp_lo))
      have hgb : g y_b = y_b := by
        dsimp only [g]
        rw [hFix_b]
      have hmem : y_a ∈ Set.Icc (g p.2) (g y_b) := ⟨le_of_lt hlt, by rw [hgb]; exact le_of_lt hab⟩
      obtain ⟨t', ⟨ht'_lo, _⟩, ht'_eq⟩ :=
        intermediate_value_Icc (le_of_lt hp_hi) hg_cont.continuousOn hmem
      exact hne_a t' (by linarith) ht'_eq
    · by_contra hge
      push_neg at hge
      have hgt : y_b < g p.2 := lt_of_le_of_ne hge (hne_b p.2 (ne_of_lt hp_hi)).symm
      have hga : g y_a = y_a := by
        dsimp only [g]
        rw [hFix_a]
      have hmem : y_b ∈ Set.Icc (g y_a) (g p.2) := ⟨by rw [hga]; exact le_of_lt hab, le_of_lt hgt⟩
      obtain ⟨t', ⟨_, ht'_hi⟩, ht'_eq⟩ :=
        intermediate_value_Icc (le_of_lt hp_lo) hg_cont.continuousOn hmem
      exact hne_b t' (by linarith) ht'_eq

  have hPA_shift : ∀ (a b c : ℝ) (γ : ℝ → ℝ × ℝ),
      wt2Is1DPAOn a b γ → wt2Is1DPAOn a b (fun t => ((γ t).1, (γ t).2 + c)) := by
    rintro a b c γ ⟨hCont, ts, hlen, hpw, hhead, hlast, haff⟩
    let S_c : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 + c)
    have hS_cont : Continuous S_c := continuous_fst.prodMk (continuous_snd.add continuous_const)
    refine ⟨hS_cont.comp_continuousOn hCont, ts, hlen, hpw, hhead, hlast, ?_⟩
    intro i hi
    dsimp only
    intro α hα
    have h := haff i hi α hα
    rw [h]
    ext <;> simp <;> ring

  have hPA_reparam : ∀ (σ₂ : ℝ) (γ : ℝ → ℝ × ℝ),
      (σ₂ = 1 ∨ σ₂ = -1) →
      wt2Is1DPAOn (-1 / 2) (1 / 2) γ →
      wt2Is1DPAOn (1 / 8) (7 / 8) (fun z => γ (wt2TauS σ₂ z)) := by
    intro σ₂ γ hσ₂ ⟨hCont, ts, hlen, hpw, hhead, hlast, haff⟩
    have hCont_tau : Continuous (wt2TauS σ₂) := by
      unfold wt2TauS
      exact continuous_const.mul (continuous_id.sub continuous_const)
    have hMaps_tau : Set.MapsTo (wt2TauS σ₂) (Set.Icc (1 / 8 : ℝ) (7 / 8))
        (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
      rintro z ⟨hz1, hz2⟩
      unfold wt2TauS
      rcases hσ₂ with rfl | rfl <;> constructor <;> linarith
    have hCont' : ContinuousOn (fun z => γ (wt2TauS σ₂ z)) (Set.Icc (1 / 8) (7 / 8)) :=
      hCont.comp hCont_tau.continuousOn hMaps_tau
    let φ : ℝ → ℝ := fun s => 1 / 2 - σ₂ * (3 / 4 : ℝ) * s
    have h_inv : ∀ s : ℝ, wt2TauS σ₂ (φ s) = s := by
      intro s
      dsimp only [φ, wt2TauS]
      rcases hσ₂ with rfl | rfl <;> ring
    have h_lin : ∀ (α s₀ s₁ : ℝ), (1 - α) * φ s₀ + α * φ s₁ = φ ((1 - α) * s₀ + α * s₁) := by
      intro α s₀ s₁
      dsimp only [φ]
      ring
    rcases hσ₂ with rfl | rfl
    · refine ⟨hCont', (ts.reverse).map φ, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hlen]
      · rw [List.pairwise_map, List.pairwise_reverse]
        refine List.Pairwise.imp ?_ hpw
        intro a b hab
        dsimp only [φ]
        linarith
      · rw [List.head?_map, List.head?_reverse, hlast]
        dsimp only [Option.map, φ]
        norm_num
      · rw [List.getLast?_map, List.getLast?_reverse, hhead]
        dsimp only [Option.map, φ]
        norm_num
      · intro i hi
        dsimp only
        intro α hα
        have hi_ts : i + 1 < ts.length := by simpa using hi
        have hi0 : i < ts.length := Nat.lt_of_succ_lt hi_ts
        let j : ℕ := ts.length - 2 - i
        have hj1 : j + 1 < ts.length := by omega
        have hj0 : j < ts.length := Nat.lt_of_succ_lt hj1
        have heq0 : ts.length - 1 - i = j + 1 := by omega
        have heq1 : ts.length - 1 - (i + 1) = j := by omega
        have h_idx0 : ((ts.reverse).map φ)[i]'(Nat.lt_of_succ_lt hi) = φ (ts[j + 1]'hj1) := by
          simp only [List.getElem_map, List.getElem_reverse, heq0]
        have h_idx1 : ((ts.reverse).map φ)[i + 1]'hi = φ (ts[j]'hj0) := by
          simp only [List.getElem_map, List.getElem_reverse, heq1]
        rw [h_idx0, h_idx1, h_lin, h_inv, h_inv, h_inv]
        have hβ : 1 - α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
        have h_swap : (1 - α) * ts[j + 1] + α * ts[j] =
            (1 - (1 - α)) * ts[j] + (1 - α) * ts[j + 1] := by ring
        rw [h_swap, haff j hj1 (1 - α) hβ]
        ext <;> simp <;> ring
    · refine ⟨hCont', ts.map φ, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hlen]
      · rw [List.pairwise_map]
        refine List.Pairwise.imp ?_ hpw
        intro a b hab
        dsimp only [φ]
        linarith
      · rw [List.head?_map, hhead]
        dsimp only [Option.map, φ]
        norm_num
      · rw [List.getLast?_map, hlast]
        dsimp only [Option.map, φ]
        norm_num
      · intro i hi
        dsimp only
        intro α hα
        have hi_ts : i + 1 < ts.length := by simpa using hi
        rw [List.getElem_map, List.getElem_map, h_lin, h_inv, h_inv, h_inv, haff i hi_ts α hα]

  have hZ2_post : ∀ {a b : ℝ} {F Ψ Ψ_inv : ℝ × ℝ → ℝ × ℝ},
      wt2IsZ2EquivBij Ψ Ψ_inv →
      Continuous F →
      (∀ θ s : ℝ, F (θ + 1, s) = ((F (θ, s)).1 + 1, (F (θ, s)).2)) →
      (∀ p₁ p₂ : ℝ × ℝ,
        p₁.2 ∈ Set.Icc a b →
        p₂.2 ∈ Set.Icc a b →
        ∀ k n : ℤ,
          F p₁ = ((F p₂).1 + (k : ℝ), (F p₂).2 + (n : ℝ)) →
          p₁ = (p₂.1 + (k : ℝ), p₂.2) ∧ n = 0) →
      Continuous (Ψ ∘ F) ∧
      (∀ θ s : ℝ, (Ψ ∘ F) (θ + 1, s) = (((Ψ ∘ F) (θ, s)).1 + 1, ((Ψ ∘ F) (θ, s)).2)) ∧
      (∀ p₁ p₂ : ℝ × ℝ,
        p₁.2 ∈ Set.Icc a b →
        p₂.2 ∈ Set.Icc a b →
        ∀ k n : ℤ,
          (Ψ ∘ F) p₁ = (((Ψ ∘ F) p₂).1 + (k : ℝ), ((Ψ ∘ F) p₂).2 + (n : ℝ)) →
          p₁ = (p₂.1 + (k : ℝ), p₂.2) ∧ n = 0) := by
    rintro a b F Ψ Ψ_inv ⟨hC_Ψ, _, hLeft_Ψ, _, hEq_Ψ⟩ hC_F hPer_F hInj_F
    refine ⟨hC_Ψ.comp hC_F, ?_, ?_⟩
    · intro θ s
      change Ψ (F (θ + 1, s)) = ((Ψ (F (θ, s))).1 + 1, (Ψ (F (θ, s))).2)
      have h1 : F (θ + 1, s) = ((F (θ, s)).1 + ((1 : ℤ) : ℝ), (F (θ, s)).2 + ((0 : ℤ) : ℝ)) := by
        simpa using hPer_F θ s
      rw [h1, hEq_Ψ (F (θ, s)) 1 0]
      simp
    · intro p₁ p₂ hp₁ hp₂ k n hEq
      change Ψ (F p₁) = ((Ψ (F p₂)).1 + (k : ℝ), (Ψ (F p₂)).2 + (n : ℝ)) at hEq
      rw [← hEq_Ψ (F p₂) k n] at hEq
      have hEq' : F p₁ = ((F p₂).1 + (k : ℝ), (F p₂).2 + (n : ℝ)) :=
        Function.LeftInverse.injective hLeft_Ψ hEq
      exact hInj_F p₁ p₂ hp₁ hp₂ k n hEq'

  
  have hWind : WindingEngineSpec := w_ray_engine_and_triangle
  have hMeisters : MeistersParabolaProp :=
    fun Q hQ => meisters_polygon_triangulation_and_parabola_homeo hWind Q hQ
  have hPair : PairedPolyHomeoProp := paired_polygon_common_triangulation
  have hMoves : wt2LocalMoveToolkit :=
    clamped_miter_and_rect_chord_pa_moves hWind hMeisters hPair
  obtain ⟨hUnwrapVert, hUnwrapSubstrip, hUnwrapGen⟩ :=
    single_axis_excursion_unwrapping_engine hWind hMeisters hMoves
  obtain ⟨hSec1, hSec2, hSec3⟩ := periodic_strip_sector_degree_and_double_rim_extension
  obtain ⟨σ₀, hσ₀, hF_cont, hF_per, hF_inj, hPA_0, hPA_neg, hPA_pos, hPA_vert, hBridge⟩ :=
    torus3_meridian_collar_chart_and_1d_band_traces e_rim f_band hMaps_rim hInj_rim hValid_band
  let F_raw : ℝ × ℝ → ℝ × ℝ := fun p => f_band (wt2TauTheta σ₀ p.1, p.2)

  
  obtain ⟨Ψ₀, Ψ₀_inv, hPA_Ψ₀, hΨ₀_cen⟩ := hUnwrapGen (fun θ => F_raw (θ, 0))
    (fun θ => hF_per θ 0)
    (fun θ₁ θ₂ k n hEq => by
      obtain ⟨hp, hn⟩ := hF_inj (θ₁, 0) (θ₂, 0) (by norm_num) (by norm_num) k n hEq
      exact ⟨congrArg Prod.fst hp, hn⟩)
    hPA_0

  let G₀ : ℝ × ℝ → ℝ × ℝ := Ψ₀ ∘ F_raw
  obtain ⟨hG₀_cont, hG₀_per, hG₀_inj⟩ := hZ2_post hPA_Ψ₀.1 hF_cont hF_per hF_inj
  obtain ⟨σ₂, hσ₂, hG₁_cen, hG₁_lo, hG₁_hi⟩ :=
    hSec1 G₀ hG₀_cont hG₀_per hG₀_inj hΨ₀_cen
  let G₁ : ℝ × ℝ → ℝ × ℝ := fun p => G₀ (p.1, wt2TauS σ₂ p.2)

  have hCont_tauS : Continuous (wt2TauS σ₂) := by
    unfold wt2TauS
    exact continuous_const.mul (continuous_id.sub continuous_const)
  have hG₁_cont : Continuous G₁ :=
    hG₀_cont.comp (continuous_fst.prodMk (hCont_tauS.comp continuous_snd))
  have hG₁_per : ∀ θ z : ℝ, G₁ (θ + 1, z) = ((G₁ (θ, z)).1 + 1, (G₁ (θ, z)).2) :=
    fun θ z => hG₀_per θ (wt2TauS σ₂ z)
  have hG₁_inj : ∀ p₁ p₂ : ℝ × ℝ,
      p₁.2 ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) →
      p₂.2 ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) →
      ∀ k n : ℤ,
        G₁ p₁ = ((G₁ p₂).1 + (k : ℝ), (G₁ p₂).2 + (n : ℝ)) →
        p₁ = (p₂.1 + (k : ℝ), p₂.2) ∧ n = 0 := by
    rintro ⟨θ₁, z₁⟩ ⟨θ₂, z₂⟩ ⟨hz₁a, hz₁b⟩ ⟨hz₂a, hz₂b⟩ k n hEq
    have hs₁ : wt2TauS σ₂ z₁ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      unfold wt2TauS
      rcases hσ₂ with rfl | rfl <;> constructor <;> linarith
    have hs₂ : wt2TauS σ₂ z₂ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      unfold wt2TauS
      rcases hσ₂ with rfl | rfl <;> constructor <;> linarith
    obtain ⟨hp, hn⟩ := hG₀_inj (θ₁, wt2TauS σ₂ z₁) (θ₂, wt2TauS σ₂ z₂) hs₁ hs₂ k n hEq
    have hθ : θ₁ = θ₂ + (k : ℝ) := congrArg Prod.fst hp
    have htau_eq : wt2TauS σ₂ z₁ = wt2TauS σ₂ z₂ := congrArg Prod.snd hp
    have hz : z₁ = z₂ := by
      unfold wt2TauS at htau_eq
      rcases hσ₂ with rfl | rfl <;> linarith
    exact ⟨Prod.ext hθ hz, hn⟩

  
  have hPA_G₁_bot : wt2Is1DPAOn 0 1 (fun θ => G₁ (θ, 1 / 8)) := by
    rcases hσ₂ with h1 | h1
    · have hEq : (fun θ => G₁ (θ, 1 / 8)) = Ψ₀ ∘ (fun θ => F_raw (θ, 1 / 2)) := by
        funext θ
        change Ψ₀ (F_raw (θ, wt2TauS σ₂ (1 / 8))) = Ψ₀ (F_raw (θ, 1 / 2))
        congr 2
        unfold wt2TauS
        rw [h1]
        norm_num
      rw [hEq]
      exact hPA_Ψ₀.2.2 0 1 _ zero_lt_one hPA_pos
    · have hEq : (fun θ => G₁ (θ, 1 / 8)) = Ψ₀ ∘ (fun θ => F_raw (θ, -1 / 2)) := by
        funext θ
        change Ψ₀ (F_raw (θ, wt2TauS σ₂ (1 / 8))) = Ψ₀ (F_raw (θ, -1 / 2))
        congr 2
        unfold wt2TauS
        rw [h1]
        norm_num
      rw [hEq]
      exact hPA_Ψ₀.2.2 0 1 _ zero_lt_one hPA_neg

  obtain ⟨Ψ₁, Ψ₁_inv, hPA_Ψ₁, hΨ₁_fix, hΨ₁_bot⟩ :=
    hUnwrapSubstrip (-1 / 2) (1 / 2) (1 / 8) (fun θ => G₁ (θ, 1 / 8))
      (by norm_num) (by norm_num) (by norm_num)
      (fun θ => hG₁_per θ (1 / 8))
      (fun θ₁ _ θ₂ _ hEq => by
        obtain ⟨hp, _⟩ := hG₁_inj (θ₁, 1 / 8) (θ₂, 1 / 8) (by norm_num) (by norm_num) 0 0
          (by simpa using hEq)
        have h1 := congrArg Prod.fst hp
        simpa using h1)
      hPA_G₁_bot
      (fun θ _ => hG₁_lo θ (1 / 8) ⟨le_rfl, by norm_num⟩)

  have hΨ₁_half_lines : ∀ (m : ℤ) (x : ℝ),
      Ψ₁ (x, 1 / 2 + (m : ℝ)) = (x, 1 / 2 + (m : ℝ)) := by
    intro m x
    apply hΨ₁_fix
    intro n hmem
    rcases hmem with ⟨hlo, hhi⟩
    dsimp only at hlo hhi
    by_cases hle : n ≤ m
    · have hnm : (n : ℝ) ≤ (m : ℝ) := Int.cast_le.mpr hle
      linarith
    · have hgt : m + 1 ≤ n := by omega
      have hmn : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
      linarith

  let G₂ : ℝ × ℝ → ℝ × ℝ := Ψ₁ ∘ G₁
  have hG₂_post := hZ2_post hPA_Ψ₁.1 hG₁_cont hG₁_per hG₁_inj
  have hG₂_cont : Continuous G₂ := hG₂_post.1
  have hG₂_per : ∀ θ z : ℝ, G₂ (θ + 1, z) = ((G₂ (θ, z)).1 + 1, (G₂ (θ, z)).2) := hG₂_post.2.1
  have hG₂_inj : ∀ p₁ p₂ : ℝ × ℝ,
      p₁.2 ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) →
      p₂.2 ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) →
      ∀ k n : ℤ,
        G₂ p₁ = ((G₂ p₂).1 + (k : ℝ), (G₂ p₂).2 + (n : ℝ)) →
        p₁ = (p₂.1 + (k : ℝ), p₂.2) ∧ n = 0 := hG₂_post.2.2
  have hG₂_bot : ∀ θ : ℝ, G₂ (θ, 1 / 8) = (θ, 1 / 8) := hΨ₁_bot
  have hG₂_cen : ∀ θ : ℝ, G₂ (θ, 1 / 2) = (θ, 1 / 2) := by
    intro θ
    change Ψ₁ (G₁ (θ, 1 / 2)) = (θ, 1 / 2)
    have hcen : G₁ (θ, 1 / 2) = (θ, 1 / 2) := hG₁_cen θ
    rw [hcen]
    have h := hΨ₁_half_lines 0 θ
    norm_num at h
    exact h
  have hG₂_open_lo : ∀ θ : ℝ, ∀ z ∈ Set.Ioo (1 / 8 : ℝ) (1 / 2),
      (G₂ (θ, z)).2 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
    intro θ z hz
    exact hStripPres hPA_Ψ₁.1 (by norm_num)
      (fun x => by convert hΨ₁_half_lines (-1) x using 2 <;> norm_num)
      (fun x => by have h := hΨ₁_half_lines 0 x; norm_num at h; exact h)
      (G₁ (θ, z)) (hG₁_lo θ z ⟨le_of_lt hz.1, hz.2⟩)
  have hG₂_open_hi : ∀ θ : ℝ, ∀ z ∈ Set.Ioc (1 / 2 : ℝ) (7 / 8),
      (G₂ (θ, z)).2 ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2) := by
    intro θ z hz
    exact hStripPres hPA_Ψ₁.1 (by norm_num)
      (fun x => by have h := hΨ₁_half_lines 0 x; norm_num at h; exact h)
      (fun x => by have h := hΨ₁_half_lines 1 x; norm_num at h; exact h)
      (G₁ (θ, z)) (hG₁_hi θ z hz)

  obtain ⟨hG₂_lo_closed, hG₂_hi_sub⟩ :=
    hSec2 G₂ hG₂_cont hG₂_per hG₂_inj hG₂_bot hG₂_cen hG₂_open_lo hG₂_open_hi

  
  have hPA_G₁_top : wt2Is1DPAOn 0 1 (fun θ => G₁ (θ, 7 / 8)) := by
    rcases hσ₂ with h1 | h1
    · have hEq : (fun θ => G₁ (θ, 7 / 8)) = Ψ₀ ∘ (fun θ => F_raw (θ, -1 / 2)) := by
        funext θ
        change Ψ₀ (F_raw (θ, wt2TauS σ₂ (7 / 8))) = Ψ₀ (F_raw (θ, -1 / 2))
        congr 2
        unfold wt2TauS
        rw [h1]
        norm_num
      rw [hEq]
      exact hPA_Ψ₀.2.2 0 1 _ zero_lt_one hPA_neg
    · have hEq : (fun θ => G₁ (θ, 7 / 8)) = Ψ₀ ∘ (fun θ => F_raw (θ, 1 / 2)) := by
        funext θ
        change Ψ₀ (F_raw (θ, wt2TauS σ₂ (7 / 8))) = Ψ₀ (F_raw (θ, 1 / 2))
        congr 2
        unfold wt2TauS
        rw [h1]
        norm_num
      rw [hEq]
      exact hPA_Ψ₀.2.2 0 1 _ zero_lt_one hPA_pos

  let Γ_top_sh : ℝ → ℝ × ℝ := fun θ => ((G₂ (θ, 7 / 8)).1, (G₂ (θ, 7 / 8)).2 - 1)
  have hPA_top_sh : wt2Is1DPAOn 0 1 Γ_top_sh := by
    have hPA_G₂_top : wt2Is1DPAOn 0 1 (fun θ => G₂ (θ, 7 / 8)) :=
      hPA_Ψ₁.2.2 0 1 _ zero_lt_one hPA_G₁_top
    simpa [Γ_top_sh, sub_eq_add_neg] using hPA_shift 0 1 (-1) (fun θ => G₂ (θ, 7 / 8)) hPA_G₂_top

  obtain ⟨Ψ₂, Ψ₂_inv, hPA_Ψ₂, hΨ₂_fix, hΨ₂_top⟩ :=
    hUnwrapSubstrip (-1 / 2) (1 / 8) (-1 / 8) Γ_top_sh
      (by norm_num) (by norm_num) (by norm_num)
      (fun θ => by
        dsimp only [Γ_top_sh]
        rw [hG₂_per θ (7 / 8)])
      (fun θ₁ _ θ₂ _ hEq => by
        have hEq' : G₂ (θ₁, 7 / 8) = ((G₂ (θ₂, 7 / 8)).1 + ((0 : ℤ) : ℝ),
            (G₂ (θ₂, 7 / 8)).2 + ((0 : ℤ) : ℝ)) := by
          have h1 := congrArg Prod.fst hEq
          have h2 := congrArg Prod.snd hEq
          dsimp only [Γ_top_sh] at h1 h2
          ext <;> dsimp <;> linarith
        obtain ⟨hp, _⟩ := hG₂_inj (θ₁, 7 / 8) (θ₂, 7 / 8) (by norm_num) (by norm_num) 0 0 hEq'
        have h1 := congrArg Prod.fst hp
        simpa using h1)
      hPA_top_sh
      (fun θ _ => hG₂_hi_sub θ (7 / 8) ⟨by norm_num, le_rfl⟩)

  have hΨ₂_fix_lo : ∀ p : ℝ × ℝ, p.2 ∈ Set.Icc (1 / 8 : ℝ) (1 / 2) → Ψ₂ p = p := by
    rintro p ⟨hp1, hp2⟩
    apply hΨ₂_fix
    intro n ⟨hlo, hhi⟩
    by_cases hn : n ≤ 0
    · have hnr : (n : ℝ) ≤ 0 := Int.cast_nonpos.mpr hn
      linarith
    · have hn1 : 1 ≤ n := by omega
      have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith

  let G₃ : ℝ × ℝ → ℝ × ℝ := Ψ₂ ∘ G₂
  obtain ⟨hG₃_cont, hG₃_per, hG₃_inj⟩ := hZ2_post hPA_Ψ₂.1 hG₂_cont hG₂_per hG₂_inj
  have hG₃_bot : ∀ θ : ℝ, G₃ (θ, 1 / 8) = (θ, 1 / 8) := by
    intro θ
    change Ψ₂ (G₂ (θ, 1 / 8)) = (θ, 1 / 8)
    rw [hG₂_bot θ]
    exact hΨ₂_fix_lo (θ, 1 / 8) (by norm_num)
  have hG₃_cen : ∀ θ : ℝ, G₃ (θ, 1 / 2) = (θ, 1 / 2) := by
    intro θ
    change Ψ₂ (G₂ (θ, 1 / 2)) = (θ, 1 / 2)
    rw [hG₂_cen θ]
    exact hΨ₂_fix_lo (θ, 1 / 2) (by norm_num)
  have hG₃_top : ∀ θ : ℝ, G₃ (θ, 7 / 8) = (θ, 7 / 8) := by
    intro θ
    change Ψ₂ (G₂ (θ, 7 / 8)) = (θ, 7 / 8)
    have hdecomp : G₂ (θ, 7 / 8) = ((Γ_top_sh θ).1 + ((0 : ℤ) : ℝ), (Γ_top_sh θ).2 + ((1 : ℤ) : ℝ)) := by
      dsimp only [Γ_top_sh]
      ext <;> simp
    rw [hdecomp, hPA_Ψ₂.1.2.2.2.2 (Γ_top_sh θ) 0 1, hΨ₂_top θ]
    norm_num
  have hG₃_open : ∀ θ : ℝ, ∀ z ∈ Set.Ioo (1 / 8 : ℝ) (7 / 8),
      (G₃ (θ, z)).2 ∈ Set.Ioo (1 / 8 : ℝ) (7 / 8) := by
    intro θ z ⟨hz_lo, hz_hi⟩
    let g : ℝ → ℝ := fun t => (G₃ (θ, t)).2
    have hg_cont : Continuous g :=
      continuous_snd.comp (hG₃_cont.comp (continuous_const.prodMk continuous_id))
    have hg_half : g (1 / 2) = 1 / 2 := by
      dsimp only [g]
      rw [hG₃_cen θ]
    have hne_bot : ∀ t ∈ Set.Ioo (1 / 8 : ℝ) (7 / 8), g t ≠ 1 / 8 := by
      intro t ht hgt
      have hEq : G₃ (θ, t) = ((G₃ ((G₃ (θ, t)).1, 1 / 8)).1 + ((0 : ℤ) : ℝ),
          (G₃ ((G₃ (θ, t)).1, 1 / 8)).2 + ((0 : ℤ) : ℝ)) := by
        rw [hG₃_bot]
        ext <;> simp [g] at hgt ⊢ <;> exact hgt
      obtain ⟨hp, _⟩ := hG₃_inj (θ, t) ((G₃ (θ, t)).1, 1 / 8)
        ⟨le_of_lt ht.1, le_of_lt ht.2⟩ (by norm_num) 0 0 hEq
      have ht_eq : t = 1 / 8 := congrArg Prod.snd hp
      linarith [ht.1]
    have hne_top : ∀ t ∈ Set.Ioo (1 / 8 : ℝ) (7 / 8), g t ≠ 7 / 8 := by
      intro t ht hgt
      have hEq : G₃ (θ, t) = ((G₃ ((G₃ (θ, t)).1, 7 / 8)).1 + ((0 : ℤ) : ℝ),
          (G₃ ((G₃ (θ, t)).1, 7 / 8)).2 + ((0 : ℤ) : ℝ)) := by
        rw [hG₃_top]
        ext <;> simp [g] at hgt ⊢ <;> exact hgt
      obtain ⟨hp, _⟩ := hG₃_inj (θ, t) ((G₃ (θ, t)).1, 7 / 8)
        ⟨le_of_lt ht.1, le_of_lt ht.2⟩ (by norm_num) 0 0 hEq
      have ht_eq : t = 7 / 8 := congrArg Prod.snd hp
      linarith [ht.2]
    rcases le_total z (1 / 2) with hz_le | hz_ge
    · constructor
      · by_contra hle
        push_neg at hle
        have hmem : (1 / 8 : ℝ) ∈ Set.Icc (g z) (g (1 / 2)) := ⟨hle, by rw [hg_half]; norm_num⟩
        obtain ⟨t', ⟨ht'1, ht'2⟩, ht'eq⟩ :=
          intermediate_value_Icc hz_le hg_cont.continuousOn hmem
        exact hne_bot t' ⟨by linarith, by linarith⟩ ht'eq
      · by_contra hge
        push_neg at hge
        have hmem : (7 / 8 : ℝ) ∈ Set.Icc (g (1 / 2)) (g z) := ⟨by rw [hg_half]; norm_num, hge⟩
        obtain ⟨t', ⟨ht'1, ht'2⟩, ht'eq⟩ :=
          intermediate_value_Icc' hz_le hg_cont.continuousOn hmem
        exact hne_top t' ⟨by linarith, by linarith⟩ ht'eq
    · constructor
      · by_contra hle
        push_neg at hle
        have hmem : (1 / 8 : ℝ) ∈ Set.Icc (g z) (g (1 / 2)) := ⟨hle, by rw [hg_half]; norm_num⟩
        obtain ⟨t', ⟨ht'1, ht'2⟩, ht'eq⟩ :=
          intermediate_value_Icc' hz_ge hg_cont.continuousOn hmem
        exact hne_bot t' ⟨by linarith, by linarith⟩ ht'eq
      · by_contra hge
        push_neg at hge
        have hmem : (7 / 8 : ℝ) ∈ Set.Icc (g (1 / 2)) (g z) := ⟨by rw [hg_half]; norm_num, hge⟩
        obtain ⟨t', ⟨ht'1, ht'2⟩, ht'eq⟩ :=
          intermediate_value_Icc hz_ge hg_cont.continuousOn hmem
        exact hne_top t' ⟨by linarith, by linarith⟩ ht'eq

  have hPA_G₃_vert : wt2Is1DPAOn (1 / 8) (7 / 8) (fun z => G₃ (0, z)) := by
    have h0 : wt2Is1DPAOn (-1 / 2) (1 / 2) (fun s => Ψ₀ (F_raw (0, s))) :=
      hPA_Ψ₀.2.2 (-1 / 2) (1 / 2) _ (by norm_num) hPA_vert
    have h1 : wt2Is1DPAOn (-1 / 2) (1 / 2) (fun s => Ψ₁ (Ψ₀ (F_raw (0, s)))) :=
      hPA_Ψ₁.2.2 (-1 / 2) (1 / 2) _ (by norm_num) h0
    have h2 : wt2Is1DPAOn (-1 / 2) (1 / 2) (fun s => Ψ₂ (Ψ₁ (Ψ₀ (F_raw (0, s))))) :=
      hPA_Ψ₂.2.2 (-1 / 2) (1 / 2) _ (by norm_num) h1
    exact hPA_reparam σ₂ (fun s => Ψ₂ (Ψ₁ (Ψ₀ (F_raw (0, s))))) hσ₂ h2

  
  obtain ⟨Φ₃, Φ₃_inv, hBij_Φ₃, hΦ₃_band, hΦ₃_lines, hΦ₃_pa⟩ :=
    hSec3 G₃ hG₃_cont hG₃_per hG₃_inj hG₃_bot hG₃_top hG₃_open hPA_G₃_vert

  have hΦ₃_vert_in : ∀ z ∈ Set.Ioo (1 / 8 : ℝ) (9 / 8),
      (Φ₃ (0, z)).2 ∈ Set.Ioo (1 / 8 : ℝ) (9 / 8) := by
    intro z hz
    exact hStripPres hBij_Φ₃ (by norm_num)
      (fun x => by have h := hΦ₃_lines x 0; norm_num at h; exact h)
      (fun x => by have h := hΦ₃_lines x 1; norm_num at h; exact h)
      (0, z) hz

  obtain ⟨Ψ₃, Ψ₃_inv, hPA_Ψ₃, hΨ₃_lines, hΨ₃_vert⟩ :=
    hUnwrapVert (fun z => Φ₃ (0, z))
      hΦ₃_pa
      (by have h := hΦ₃_lines 0 0; norm_num at h; exact h)
      (by have h := hΦ₃_lines 0 1; norm_num at h; exact h)
      hΦ₃_vert_in
      (fun z₁ _ z₂ _ k hEq => by
        have hEq' : Φ₃ (0, z₁) = Φ₃ ((k : ℝ), z₂) := by
          have hsh := hBij_Φ₃.2.2.2.2 (0, z₂) k 0
          dsimp only at hsh
          simp only [zero_add, Int.cast_zero, add_zero] at hsh
          exact hEq.trans hsh.symm
        have hpt := Function.LeftInverse.injective hBij_Φ₃.2.2.1 hEq'
        have hk0 : (0 : ℝ) = (k : ℝ) := congrArg Prod.fst hpt
        exact ⟨congrArg Prod.snd hpt, by exact_mod_cast hk0.symm⟩)

  have hBij_top : wt2IsZ2EquivBij (Ψ₃ ∘ Φ₃) (Φ₃_inv ∘ Ψ₃_inv) :=
    hBij_comp hBij_Φ₃ hPA_Ψ₃.1
  have hTop_horiz : ∀ θ : ℝ, (Ψ₃ ∘ Φ₃) (θ, 1 / 8) = (θ, 1 / 8) := by
    intro θ
    change Ψ₃ (Φ₃ (θ, 1 / 8)) = (θ, 1 / 8)
    have h1 : Φ₃ (θ, 1 / 8) = (θ, 1 / 8) := by have h := hΦ₃_lines θ 0; norm_num at h; exact h
    have h2 : Ψ₃ (θ, 1 / 8) = (θ, 1 / 8) := by have h := hΨ₃_lines θ 0; norm_num at h; exact h
    rw [h1, h2]
  have hTop_vert : ∀ z : ℝ, (Ψ₃ ∘ Φ₃) (0, z) = (0, z) := by
    intro z
    let n : ℤ := Int.floor (z - 1 / 8)
    let z₀ : ℝ := z - (n : ℝ)
    have hz₀ : z₀ ∈ Set.Icc (1 / 8 : ℝ) (9 / 8) :=
      ⟨by dsimp only [z₀, n]; linarith [Int.floor_le (z - 1 / 8)],
       by dsimp only [z₀, n]; linarith [Int.lt_floor_add_one (z - 1 / 8)]⟩
    have hsplit : ((0 : ℝ), z) = ((0 : ℝ) + ((0 : ℤ) : ℝ), z₀ + (n : ℝ)) := by
      dsimp only [z₀]
      ext <;> simp
    rw [hsplit, hBij_top.2.2.2.2 (0, z₀) 0 n]
    change ((Ψ₃ (Φ₃ (0, z₀))).1 + ((0 : ℤ) : ℝ), (Ψ₃ (Φ₃ (0, z₀))).2 + (n : ℝ)) = _
    rw [hΨ₃_vert z₀ hz₀]

  have hIso_top : wt2IsZ2EquivIsotopicToId (Ψ₃ ∘ Φ₃) :=
    hMoves.2.2 (Ψ₃ ∘ Φ₃) (Φ₃_inv ∘ Ψ₃_inv) hBij_top hTop_horiz hTop_vert
  have hIso_Ψ₃_inv : wt2IsZ2EquivIsotopicToId Ψ₃_inv := hIso_inv hPA_Ψ₃.1 hPA_Ψ₃.2.1
  have hIso_Ψ₂_inv : wt2IsZ2EquivIsotopicToId Ψ₂_inv := hIso_inv hPA_Ψ₂.1 hPA_Ψ₂.2.1
  have hIso_Ψ₁_inv : wt2IsZ2EquivIsotopicToId Ψ₁_inv := hIso_inv hPA_Ψ₁.1 hPA_Ψ₁.2.1
  have hIso_Ψ₀_inv : wt2IsZ2EquivIsotopicToId Ψ₀_inv := hIso_inv hPA_Ψ₀.1 hPA_Ψ₀.2.1

  have hIso_Φ₃ : wt2IsZ2EquivIsotopicToId Φ₃ := by
    have hEq : Ψ₃_inv ∘ (Ψ₃ ∘ Φ₃) = Φ₃ := by
      funext p
      exact hPA_Ψ₃.1.2.2.1 (Φ₃ p)
    rw [← hEq]
    exact hIso_comp hIso_top hIso_Ψ₃_inv

  let Φ : ℝ × ℝ → ℝ × ℝ := Ψ₀_inv ∘ (Ψ₁_inv ∘ (Ψ₂_inv ∘ Φ₃))
  have hIso_Φ : wt2IsZ2EquivIsotopicToId Φ :=
    hIso_comp (hIso_comp (hIso_comp hIso_Φ₃ hIso_Ψ₂_inv) hIso_Ψ₁_inv) hIso_Ψ₀_inv

  have hΦ_band : ∀ θ : ℝ, ∀ z ∈ Set.Icc (1 / 8 : ℝ) (7 / 8),
      Φ (θ, z) = F_raw (θ, wt2TauS σ₂ z) := by
    intro θ z hz
    change Ψ₀_inv (Ψ₁_inv (Ψ₂_inv (Φ₃ (θ, z)))) = F_raw (θ, wt2TauS σ₂ z)
    rw [hΦ₃_band θ z hz]
    change Ψ₀_inv (Ψ₁_inv (Ψ₂_inv (Ψ₂ (G₂ (θ, z))))) = _
    rw [hPA_Ψ₂.1.2.2.1 (G₂ (θ, z))]
    change Ψ₀_inv (Ψ₁_inv (Ψ₁ (G₁ (θ, z)))) = _
    rw [hPA_Ψ₁.1.2.2.1 (G₁ (θ, z))]
    change Ψ₀_inv (Ψ₀ (F_raw (θ, wt2TauS σ₂ z))) = _
    exact hPA_Ψ₀.1.2.2.1 (F_raw (θ, wt2TauS σ₂ z))

  obtain ⟨Ψ_col, Ψ_col_inv, hColProps⟩ := hBridge σ₂ Φ hσ₂ hIso_Φ hΦ_band
  exact ⟨σ₀, σ₂, Ψ_col, Ψ_col_inv, hσ₀, hσ₂, hColProps⟩


theorem meridian_torus2_lift_and_nonzero_slope : ∀ (W₁₁ M₂_ext : ZHCombMan3)
      (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₂ : Set (Fin W₁₁.n → ℝ))
      (T_mer : Set (Fin M₂_ext.n → ℝ))
      (g₂_skel : (Fin W₁₁.n → ℝ) → Torus3)
      (g₂_skel_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (E_Δ : R3 → (Fin M₂_ext.n → ℝ)),
      Set.InjOn ι₂_ext M₂_ext.carrier →
      X₂ ∩ (ι₂_ext '' M₂_ext.carrier) = ι₂_ext '' T_mer →
      T_mer ⊆ M₂_ext.carrier →
      IsCompact T_mer →
      ContinuousOn g₂_skel X₂ →
      ContinuousOn g₂_skel_inv wtCutP12 →
      Set.MapsTo g₂_skel X₂ wtCutP12 →
      Set.MapsTo g₂_skel_inv wtCutP12 X₂ →
      (∀ w ∈ X₂, g₂_skel_inv (g₂_skel w) = w) →
      (∀ q ∈ wtCutP12, g₂_skel (g₂_skel_inv q) = q) →
      g₂_skel '' (ι₂_ext '' T_mer) = wtCutTmerModel →
      ContinuousOn E_Δ (closedCube3 1) →
      Set.InjOn E_Δ (closedCube3 1) →
      E_Δ '' closedCube3 1 ⊆ M₂_ext.carrier →
      (∀ u ∈ closedCube3 1, max (|u 0|) (|u 1|) = 1 → E_Δ u ∈ T_mer) →
      ¬ IsZHNullhomotopicLoopIn T_mer (fun t => E_Δ (zhSqRim t)) →
      ∃ (f_band_raw : ℝ × ℝ → ℝ × ℝ) (m₁ m₂ : ℤ),
        Continuous f_band_raw ∧
        (m₁, m₂) ≠ (0, 0) ∧
        (∀ θ s : ℝ,
          f_band_raw (θ + 1, s) =
            ((f_band_raw (θ, s)).1 + (m₁ : ℝ), (f_band_raw (θ, s)).2 + (m₂ : ℝ))) ∧
        Set.InjOn
          (fun p : ℝ × ℝ =>
            ((QuotientAddGroup.mk (f_band_raw p).1,
              QuotientAddGroup.mk (f_band_raw p).2) : wtTorus2))
          (Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) ∧
        (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
          let xy := sqPerimParam 1 (8 * θ)
          wtMerTorusProj (f_band_raw (θ, s)) =
            g₂_skel (ι₂_ext (E_Δ (BraidClosure.mkR3 xy.1 xy.2 s)))) ∧
        (∀ p₁ p₂ : ℝ × ℝ,
          wtMerTorusProj p₁ = wtMerTorusProj p₂ ↔
            ∃ k₁ k₂ : ℤ, p₁.1 - p₂.1 = (k₁ : ℝ) ∧ p₁.2 - p₂.2 = (k₂ : ℝ)) :=
by
  classical
  intro W₁₁ M₂_ext ι₂_ext X₂ T_mer g₂_skel g₂_skel_inv E_Δ
    hInj_ι hInter hTmer_sub hComp_Tmer hCont_g _hCont_ginv _hMaps_g _hMaps_ginv
    hLeft_g _hRight_g hImg_Tmer hCont_E hInj_E _hSub_E hRim_E hEss_E

  have hCont_mkR3 : ∀ {α : Type} [TopologicalSpace α] {a b c : α → ℝ},
      Continuous a → Continuous b → Continuous c →
      Continuous (fun x => BraidClosure.mkR3 (a x) (b x) (c x)) := by
    intro α _ a b c ha hb hc
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · simpa using ha
    · simpa using hb
    · simpa using hc

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hCont_rim : Continuous zhSqRim := by
    unfold zhSqRim
    have h_aff1 : Continuous (fun t : ℝ => -1 + 8 * t) :=
      continuous_const.add (continuous_const.mul continuous_id)
    have h_aff2 : Continuous (fun t : ℝ => 3 - 8 * t) :=
      continuous_const.sub (continuous_const.mul continuous_id)
    have h_aff3 : Continuous (fun t : ℝ => 5 - 8 * t) :=
      continuous_const.sub (continuous_const.mul continuous_id)
    have h_aff4 : Continuous (fun t : ℝ => -7 + 8 * t) :=
      continuous_const.add (continuous_const.mul continuous_id)
    have h3 : Continuous (fun t : ℝ =>
        if t ≤ 3 / 4 then BraidClosure.mkR3 (-1) (5 - 8 * t) 0
        else BraidClosure.mkR3 (-7 + 8 * t) (-1) 0) := by
      refine continuous_if_le continuous_id continuous_const
        (hCont_mkR3 continuous_const h_aff3 continuous_const).continuousOn
        (hCont_mkR3 h_aff4 continuous_const continuous_const).continuousOn ?_
      intro t ht
      rw [ht]
      congr 1 <;> norm_num
    have h2 : Continuous (fun t : ℝ =>
        if t ≤ 1 / 2 then BraidClosure.mkR3 (3 - 8 * t) 1 0
        else if t ≤ 3 / 4 then BraidClosure.mkR3 (-1) (5 - 8 * t) 0
        else BraidClosure.mkR3 (-7 + 8 * t) (-1) 0) := by
      refine continuous_if_le continuous_id continuous_const
        (hCont_mkR3 h_aff2 continuous_const continuous_const).continuousOn
        h3.continuousOn ?_
      intro t ht
      rw [ht, if_pos (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)]
      congr 1 <;> norm_num
    refine continuous_if_le continuous_id continuous_const
      (hCont_mkR3 continuous_const h_aff1 continuous_const).continuousOn
      h2.continuousOn ?_
    intro t ht
    rw [ht, if_pos (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)]
    congr 1 <;> norm_num

  have hRim_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      zhSqRim t = BraidClosure.mkR3 (sqPerimParam 1 (8 * t)).1 (sqPerimParam 1 (8 * t)).2 0 := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with ht1 | rfl
    · have hdiv : (8 * t) / (8 * (1 : ℝ)) = t := by ring
      have hfl : Int.floor ((8 * t) / (8 * (1 : ℝ))) = 0 := by
        rw [hdiv]
        exact Int.floor_eq_iff.mpr ⟨by simpa using ht.1, by simpa using ht1⟩
      have hsq : sqPerimParam 1 (8 * t) =
          if 8 * t < 2 then (1, -1 + 8 * t)
          else if 8 * t < 4 then (3 - 8 * t, 1)
          else if 8 * t < 6 then (-1, 5 - 8 * t)
          else (-7 + 8 * t, -1) := by
        unfold sqPerimParam
        rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 0))]
        dsimp only
        rw [hfl]
        simp only [Int.cast_zero, mul_zero, sub_zero, mul_one]
      rw [hsq]
      unfold zhSqRim
      by_cases h14 : t ≤ 1 / 4
      · rw [if_pos h14]
        rcases lt_or_eq_of_le h14 with hlt | rfl
        · rw [if_pos (by linarith : 8 * t < 2)]
        · rw [if_neg (by norm_num : ¬ (8 * (1 / 4 : ℝ) < 2)),
              if_pos (by norm_num : 8 * (1 / 4 : ℝ) < 4)]
          congr 1 <;> norm_num
      · rw [if_neg h14, if_neg (by linarith : ¬ (8 * t < 2))]
        by_cases h12 : t ≤ 1 / 2
        · rw [if_pos h12]
          rcases lt_or_eq_of_le h12 with hlt | rfl
          · rw [if_pos (by linarith : 8 * t < 4)]
          · rw [if_neg (by norm_num : ¬ (8 * (1 / 2 : ℝ) < 4)),
                if_pos (by norm_num : 8 * (1 / 2 : ℝ) < 6)]
            congr 1 <;> norm_num
        · rw [if_neg h12, if_neg (by linarith : ¬ (8 * t < 4))]
          by_cases h34 : t ≤ 3 / 4
          · rw [if_pos h34]
            rcases lt_or_eq_of_le h34 with hlt | rfl
            · rw [if_pos (by linarith : 8 * t < 6)]
            · rw [if_neg (by norm_num : ¬ (8 * (3 / 4 : ℝ) < 6))]
              congr 1 <;> norm_num
          · rw [if_neg h34, if_neg (by linarith : ¬ (8 * t < 6))]
    · have h1 : zhSqRim 1 = BraidClosure.mkR3 1 (-1) 0 := by
        unfold zhSqRim
        rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]
        congr 1; norm_num
      have h2 : sqPerimParam 1 (8 * 1) = (1, -1) := by
        unfold sqPerimParam
        rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 0))]
        dsimp only
        have hfl : Int.floor ((8 * (1 : ℝ)) / (8 * 1)) = 1 := by norm_num
        rw [hfl]
        norm_num
      rw [h1, h2]

  have hSqMax1 : ∀ s : ℝ,
      max (|(sqPerimParam 1 s).1|) (|(sqPerimParam 1 s).2|) = 1 := by
    intro s
    unfold sqPerimParam
    rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 0))]
    dsimp only
    simp only [mul_one]
    set u : ℝ := s - 8 * (Int.floor (s / 8) : ℝ)
    have hu_lo : 0 ≤ u := by linarith [Int.floor_le (s / 8)]
    have hu_hi : u < 8 := by linarith [Int.lt_floor_add_one (s / 8)]
    by_cases h2 : u < 2
    · rw [if_pos h2]; dsimp only; rw [abs_one]
      exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
    · rw [if_neg h2]
      by_cases h4 : u < 4
      · rw [if_pos h4]; dsimp only; rw [abs_one]
        exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
      · rw [if_neg h4]
        by_cases h6 : u < 6
        · rw [if_pos h6]; dsimp only; rw [abs_neg, abs_one]
          exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
        · rw [if_neg h6]; dsimp only; rw [abs_neg, abs_one]
          exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)

  have hSq18_simp : ∀ a : ℝ,
      sqPerimParam (1 / 8) a =
        let u := a - (Int.floor a : ℝ)
        if u < 1 / 4 then (1 / 8, -(1 / 8) + u)
        else if u < 1 / 2 then (3 / 8 - u, 1 / 8)
        else if u < 3 / 4 then (-(1 / 8), 5 / 8 - u)
        else (-(7 / 8) + u, -(1 / 8)) := by
    intro a
    unfold sqPerimParam
    rw [if_neg (by norm_num : ¬ ((1 / 8 : ℝ) ≤ 0))]
    dsimp only
    rw [show (8 : ℝ) * (1 / 8) = 1 by ring,
        show (2 : ℝ) * (1 / 8) = 1 / 4 by ring,
        show (3 : ℝ) * (1 / 8) = 3 / 8 by ring,
        show (4 : ℝ) * (1 / 8) = 1 / 2 by ring,
        show (5 : ℝ) * (1 / 8) = 5 / 8 by ring,
        show (6 : ℝ) * (1 / 8) = 3 / 4 by ring,
        show (-7 : ℝ) * (1 / 8) = -(7 / 8) by ring,
        div_one, one_mul]

  have hScale18 : ∀ a : ℝ,
      sqPerimParam (1 / 8) a =
        ((1 / 8) * (sqPerimParam 1 (8 * a)).1, (1 / 8) * (sqPerimParam 1 (8 * a)).2) := by
    intro a
    rw [hSq18_simp a]
    unfold sqPerimParam
    rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 0))]
    dsimp only
    simp only [mul_one]
    rw [show (8 * a) / 8 = a by ring]
    let u : ℝ := a - (Int.floor a : ℝ)
    have hu8 : 8 * a - 8 * (Int.floor a : ℝ) = 8 * u := by
      change 8 * a - 8 * (Int.floor a : ℝ) = 8 * (a - (Int.floor a : ℝ))
      ring
    rw [hu8]
    by_cases h1 : u < 1 / 4
    · rw [if_pos h1, if_pos (by linarith : 8 * u < 2)]
      ext <;> (dsimp only [u]; ring)
    · rw [if_neg h1, if_neg (by linarith : ¬ (8 * u < 2))]
      by_cases h2 : u < 1 / 2
      · rw [if_pos h2, if_pos (by linarith : 8 * u < 4)]
        ext <;> (dsimp only [u]; ring)
      · rw [if_neg h2, if_neg (by linarith : ¬ (8 * u < 4))]
        by_cases h3 : u < 3 / 4
        · rw [if_pos h3, if_pos (by linarith : 8 * u < 6)]
          ext <;> (dsimp only [u]; ring)
        · rw [if_neg h3, if_neg (by linarith : ¬ (8 * u < 6))]
          ext <;> (dsimp only [u]; ring)

  have hMax18 : ∀ a : ℝ,
      max (|(sqPerimParam (1 / 8) a).1|) (|(sqPerimParam (1 / 8) a).2|) = 1 / 8 := by
    intro a
    rw [hScale18 a]
    dsimp only
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8),
        ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 8), hSqMax1 (8 * a), mul_one]

  have hPer18 : ∀ (a : ℝ) (k : ℤ),
      sqPerimParam (1 / 8) (a + (k : ℝ)) = sqPerimParam (1 / 8) a := by
    intro a k
    rw [hSq18_simp (a + (k : ℝ)), hSq18_simp a]
    have hEq : (a + (k : ℝ)) - (Int.floor (a + (k : ℝ)) : ℝ) = a - (Int.floor a : ℝ) := by
      rw [Int.floor_add_intCast]
      push_cast
      ring
    dsimp only
    rw [hEq]

  let perimInv18 : ℝ × ℝ → ℝ := fun w =>
    if w.1 = 1 / 8 ∧ w.2 < 1 / 8 then 1 / 8 + w.2
    else if w.2 = 1 / 8 ∧ -(1 / 8) < w.1 then 3 / 8 - w.1
    else if w.1 = -(1 / 8) ∧ -(1 / 8) < w.2 then 5 / 8 - w.2
    else 7 / 8 + w.1

  have hPerim_left : ∀ a ∈ Set.Ico (0 : ℝ) 1,
      perimInv18 (sqPerimParam (1 / 8) a) = a := by
    intro a ha
    have hfl : Int.floor a = 0 := Int.floor_eq_iff.mpr ⟨by simpa using ha.1, by simpa using ha.2⟩
    have hsq : sqPerimParam (1 / 8) a =
        if a < 1 / 4 then (1 / 8, -(1 / 8) + a)
        else if a < 1 / 2 then (3 / 8 - a, 1 / 8)
        else if a < 3 / 4 then (-(1 / 8), 5 / 8 - a)
        else (-(7 / 8) + a, -(1 / 8)) := by
      rw [hSq18_simp a, hfl, Int.cast_zero, sub_zero]
    rw [hsq]
    dsimp only [perimInv18]
    by_cases h1 : a < 1 / 4
    · rw [if_pos h1, if_pos ⟨rfl, by linarith⟩]; ring
    · rw [if_neg h1]
      by_cases h2 : a < 1 / 2
      · rw [if_pos h2,
            if_neg (by dsimp; intro h; linarith [h.2]),
            if_pos ⟨rfl, by dsimp; linarith⟩]
        dsimp; ring
      · rw [if_neg h2]
        by_cases h3 : a < 3 / 4
        · rw [if_pos h3,
              if_neg (by dsimp; intro h; linarith [h.1]),
              if_neg (by dsimp; intro h; linarith [h.2]),
              if_pos ⟨rfl, by dsimp; linarith⟩]
          dsimp; ring
        · rw [if_neg h3,
              if_neg (by dsimp; intro h; linarith [h.1, ha.2]),
              if_neg (by dsimp; intro h; linarith [h.1]),
              if_neg (by dsimp; intro h; linarith [h.2])]
          dsimp; ring

  have hSqInj : ∀ θ₁ ∈ Set.Ico (0 : ℝ) 1, ∀ θ₂ ∈ Set.Ico (0 : ℝ) 1,
      sqPerimParam 1 (8 * θ₁) = sqPerimParam 1 (8 * θ₂) → θ₁ = θ₂ := by
    intro θ₁ hθ₁ θ₂ hθ₂ hEq
    have hEq18 : sqPerimParam (1 / 8) θ₁ = sqPerimParam (1 / 8) θ₂ := by
      rw [hScale18 θ₁, hScale18 θ₂, hEq]
    calc θ₁ = perimInv18 (sqPerimParam (1 / 8) θ₁) := (hPerim_left θ₁ hθ₁).symm
      _ = perimInv18 (sqPerimParam (1 / 8) θ₂) := by rw [hEq18]
      _ = θ₂ := hPerim_left θ₂ hθ₂

  have hPerim_right : ∀ w : ℝ × ℝ,
      max (|w.1|) (|w.2|) = 1 / 8 → sqPerimParam (1 / 8) (perimInv18 w) = w := by
    intro w hw
    have hw1_abs : |w.1| ≤ 1 / 8 := le_trans (le_max_left _ _) (le_of_eq hw)
    have hw2_abs : |w.2| ≤ 1 / 8 := le_trans (le_max_right _ _) (le_of_eq hw)
    rcases abs_le.mp hw1_abs with ⟨hw1_lo, hw1_hi⟩
    rcases abs_le.mp hw2_abs with ⟨hw2_lo, hw2_hi⟩
    dsimp only [perimInv18]
    by_cases hB1 : w.1 = 1 / 8 ∧ w.2 < 1 / 8
    · rw [if_pos hB1, hSq18_simp]
      have hfl : Int.floor (1 / 8 + w.2) = 0 :=
        Int.floor_eq_iff.mpr ⟨by linarith, by linarith [hB1.2]⟩
      dsimp only
      rw [hfl, Int.cast_zero, sub_zero, if_pos (by linarith [hB1.2] : 1 / 8 + w.2 < 1 / 4)]
      ext <;> dsimp <;> linarith [hB1.1]
    · rw [if_neg hB1]
      by_cases hB2 : w.2 = 1 / 8 ∧ -(1 / 8) < w.1
      · rw [if_pos hB2, hSq18_simp]
        have hfl : Int.floor (3 / 8 - w.1) = 0 :=
          Int.floor_eq_iff.mpr ⟨by linarith, by linarith [hB2.2]⟩
        dsimp only
        rw [hfl, Int.cast_zero, sub_zero,
            if_neg (by linarith : ¬ (3 / 8 - w.1 < 1 / 4)),
            if_pos (by linarith [hB2.2] : 3 / 8 - w.1 < 1 / 2)]
        ext <;> dsimp <;> linarith [hB2.1]
      · rw [if_neg hB2]
        by_cases hB3 : w.1 = -(1 / 8) ∧ -(1 / 8) < w.2
        · rw [if_pos hB3, hSq18_simp]
          have hfl : Int.floor (5 / 8 - w.2) = 0 :=
            Int.floor_eq_iff.mpr ⟨by linarith, by linarith [hB3.2]⟩
          dsimp only
          rw [hfl, Int.cast_zero, sub_zero,
              if_neg (by linarith : ¬ (5 / 8 - w.2 < 1 / 4)),
              if_neg (by linarith : ¬ (5 / 8 - w.2 < 1 / 2)),
              if_pos (by linarith [hB3.2] : 5 / 8 - w.2 < 3 / 4)]
          ext <;> dsimp <;> linarith [hB3.1]
        · rw [if_neg hB3, hSq18_simp]
          have hw1_lt : w.1 < 1 / 8 := by
            rcases lt_or_eq_of_le hw1_hi with hlt | heq
            · exact hlt
            · exfalso
              have hw2_ge : 1 / 8 ≤ w.2 := by
                by_contra hlt2; exact hB1 ⟨heq, lt_of_not_ge hlt2⟩
              exact hB2 ⟨le_antisymm hw2_hi hw2_ge, by linarith⟩
          have hw2_lt : w.2 < 1 / 8 := by
            rcases lt_or_eq_of_le hw2_hi with hlt | heq
            · exact hlt
            · exfalso
              have hw1_le : w.1 ≤ -(1 / 8) := by
                by_contra hgt1; exact hB2 ⟨heq, lt_of_not_ge hgt1⟩
              exact hB3 ⟨le_antisymm hw1_le hw1_lo, by linarith⟩
          have hw2_eq : w.2 = -(1 / 8) := by
            rcases max_choice (|w.1|) (|w.2|) with hm1 | hm2
            · rw [hm1] at hw
              rcases eq_or_eq_neg_of_abs_eq hw with hp | hn
              · linarith
              · by_contra hne
                exact hB3 ⟨hn, lt_of_le_of_ne hw2_lo (Ne.symm hne)⟩
            · rw [hm2] at hw
              rcases eq_or_eq_neg_of_abs_eq hw with hp | hn
              · linarith
              · exact hn
          have hfl : Int.floor (7 / 8 + w.1) = 0 :=
            Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
          dsimp only
          rw [hfl, Int.cast_zero, sub_zero,
              if_neg (by linarith : ¬ (7 / 8 + w.1 < 1 / 4)),
              if_neg (by linarith : ¬ (7 / 8 + w.1 < 1 / 2)),
              if_neg (by linarith : ¬ (7 / 8 + w.1 < 3 / 4))]
          ext <;> dsimp <;> linarith

  let q1 : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  have hCont_q1 : Continuous q1 := QuotientAddGroup.continuous_mk

  have hq1_zero : ∀ x : ℝ, q1 x = 0 ↔ ∃ k : ℤ, x = (k : ℝ) := by
    intro x
    change (x : AddCircle (1 : ℝ)) = 0 ↔ ∃ k : ℤ, x = (k : ℝ)
    rw [AddCircle.coe_eq_zero_iff (1 : ℝ)]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, by simpa [zsmul_one] using hk.symm⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, by simp⟩

  have hq1_sub : ∀ x y : ℝ, q1 (x - y) = q1 x - q1 y :=
    fun x y => (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).map_sub x y

  have hq1_add : ∀ x y : ℝ, q1 (x + y) = q1 x + q1 y :=
    fun x y => (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).map_add x y

  have hq1_eq : ∀ x y : ℝ, q1 x = q1 y ↔ ∃ k : ℤ, x - y = (k : ℝ) := by
    intro x y
    rw [← sub_eq_zero, ← hq1_sub, hq1_zero]

  let c_mer : AddCircle (1 : ℝ) → ℝ × ℝ := AddCircle.liftIco (1 : ℝ) 0 (sqPerimParam (1 / 8))

  have hCont_cmer : Continuous c_mer := by
    refine AddCircle.liftIco_zero_continuous ?_ ?_
    · have h01 := hPer18 0 1
      simpa using h01.symm
    · have hCont_aux : Continuous (fun t : ℝ =>
          ((1 / 8 : ℝ) * (zhSqRim t) 0, (1 / 8 : ℝ) * (zhSqRim t) 1)) :=
        (continuous_const.mul ((hCont_coord 0).comp hCont_rim)).prodMk
          (continuous_const.mul ((hCont_coord 1).comp hCont_rim))
      refine hCont_aux.continuousOn.congr ?_
      intro t ht
      dsimp only
      rw [hScale18 t, hRim_eq t ht]
      simp [BraidClosure.mkR3]

  have hc_mer_mk : ∀ a : ℝ, c_mer (q1 a) = sqPerimParam (1 / 8) a := by
    intro a
    let k : ℤ := Int.floor a
    let r : ℝ := a - (k : ℝ)
    have hk_le : (k : ℝ) ≤ a := Int.floor_le a
    have hk_lt : a < (k : ℝ) + 1 := Int.lt_floor_add_one a
    have hr : r ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨by change 0 ≤ a - (k : ℝ); linarith,
       by change a - (k : ℝ) < 1; linarith⟩
    have hq_eq : q1 a = q1 r := (hq1_eq a r).mpr ⟨k, by change a - (a - (k : ℝ)) = (k : ℝ); ring⟩
    have ha_eq : a = r + (k : ℝ) := by change a = (a - (k : ℝ)) + (k : ℝ); ring
    rw [hq_eq]
    have h_app : AddCircle.liftIco (1 : ℝ) 0 (sqPerimParam (1 / 8)) (r : AddCircle (1 : ℝ)) =
        sqPerimParam (1 / 8) r := AddCircle.liftIco_zero_coe_apply hr
    exact h_app.trans (by rw [ha_eq, hPer18 r k])

  let π_mer : wtTorus2 → Torus3 := fun q =>
    (q1 (c_mer q.1).1, q1 (c_mer q.1).2, q.2)

  have hCont_π : Continuous π_mer :=
    (hCont_q1.comp (continuous_fst.comp (hCont_cmer.comp continuous_fst))).prodMk
      ((hCont_q1.comp (continuous_snd.comp (hCont_cmer.comp continuous_fst))).prodMk continuous_snd)

  have hπ_mk : ∀ p : ℝ × ℝ, π_mer (q1 p.1, q1 p.2) = wtMerTorusProj p := by
    intro p
    dsimp only [π_mer, wtMerTorusProj, torus3Proj]
    rw [hc_mer_mk p.1]
    simp [q1, BraidClosure.mkR3]

  have hProj_iff : ∀ p₁ p₂ : ℝ × ℝ,
      wtMerTorusProj p₁ = wtMerTorusProj p₂ ↔
        ∃ k₁ k₂ : ℤ, p₁.1 - p₂.1 = (k₁ : ℝ) ∧ p₁.2 - p₂.2 = (k₂ : ℝ) := by
    intro p₁ p₂
    constructor
    · intro hEq
      rw [← hπ_mk p₁, ← hπ_mk p₂] at hEq
      dsimp only [π_mer] at hEq
      rw [hc_mer_mk p₁.1, hc_mer_mk p₂.1] at hEq
      have h1 : q1 (sqPerimParam (1 / 8) p₁.1).1 = q1 (sqPerimParam (1 / 8) p₂.1).1 :=
        congrArg Prod.fst hEq
      have h2 : q1 (sqPerimParam (1 / 8) p₁.1).2 = q1 (sqPerimParam (1 / 8) p₂.1).2 :=
        congrArg (Prod.fst ∘ Prod.snd) hEq
      have h3 : q1 p₁.2 = q1 p₂.2 :=
        congrArg (Prod.snd ∘ Prod.snd) hEq
      obtain ⟨k₂, hk₂⟩ := (hq1_eq p₁.2 p₂.2).mp h3
      obtain ⟨n₁, hn₁⟩ := (hq1_eq _ _).mp h1
      obtain ⟨n₂, hn₂⟩ := (hq1_eq _ _).mp h2
      have hw1_1 : |(sqPerimParam (1 / 8) p₁.1).1| ≤ 1 / 8 :=
        le_trans (le_max_left _ _) (le_of_eq (hMax18 p₁.1))
      have hw1_2 : |(sqPerimParam (1 / 8) p₁.1).2| ≤ 1 / 8 :=
        le_trans (le_max_right _ _) (le_of_eq (hMax18 p₁.1))
      have hw2_1 : |(sqPerimParam (1 / 8) p₂.1).1| ≤ 1 / 8 :=
        le_trans (le_max_left _ _) (le_of_eq (hMax18 p₂.1))
      have hw2_2 : |(sqPerimParam (1 / 8) p₂.1).2| ≤ 1 / 8 :=
        le_trans (le_max_right _ _) (le_of_eq (hMax18 p₂.1))
      have hn1_lo : (-1 : ℝ) < (n₁ : ℝ) := by
        linarith [(abs_le.mp hw1_1).1, (abs_le.mp hw2_1).2, hn₁]
      have hn1_hi : (n₁ : ℝ) < 1 := by
        linarith [(abs_le.mp hw1_1).2, (abs_le.mp hw2_1).1, hn₁]
      have hn2_lo : (-1 : ℝ) < (n₂ : ℝ) := by
        linarith [(abs_le.mp hw1_2).1, (abs_le.mp hw2_2).2, hn₂]
      have hn2_hi : (n₂ : ℝ) < 1 := by
        linarith [(abs_le.mp hw1_2).2, (abs_le.mp hw2_2).1, hn₂]
      have hn1_z_lo : (-1 : ℤ) < n₁ := by exact_mod_cast hn1_lo
      have hn1_z_hi : n₁ < 1 := by exact_mod_cast hn1_hi
      have hn2_z_lo : (-1 : ℤ) < n₂ := by exact_mod_cast hn2_lo
      have hn2_z_hi : n₂ < 1 := by exact_mod_cast hn2_hi
      have hn1_0 : n₁ = 0 := by omega
      have hn2_0 : n₂ = 0 := by omega
      have hw_eq : sqPerimParam (1 / 8) p₁.1 = sqPerimParam (1 / 8) p₂.1 := by
        ext
        · linarith [show (n₁ : ℝ) = 0 by exact_mod_cast hn1_0]
        · linarith [show (n₂ : ℝ) = 0 by exact_mod_cast hn2_0]
      let j₁ : ℤ := Int.floor p₁.1
      let r₁ : ℝ := p₁.1 - (j₁ : ℝ)
      let j₂ : ℤ := Int.floor p₂.1
      let r₂ : ℝ := p₂.1 - (j₂ : ℝ)
      have hj₁_le : (j₁ : ℝ) ≤ p₁.1 := Int.floor_le p₁.1
      have hj₁_lt : p₁.1 < (j₁ : ℝ) + 1 := Int.lt_floor_add_one p₁.1
      have hj₂_le : (j₂ : ℝ) ≤ p₂.1 := Int.floor_le p₂.1
      have hj₂_lt : p₂.1 < (j₂ : ℝ) + 1 := Int.lt_floor_add_one p₂.1
      have hr₁ : r₁ ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨by change 0 ≤ p₁.1 - (j₁ : ℝ); linarith,
         by change p₁.1 - (j₁ : ℝ) < 1; linarith⟩
      have hr₂ : r₂ ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨by change 0 ≤ p₂.1 - (j₂ : ℝ); linarith,
         by change p₂.1 - (j₂ : ℝ) < 1; linarith⟩
      have h_r_sq : sqPerimParam (1 / 8) r₁ = sqPerimParam (1 / 8) r₂ := by
        have hp1 : p₁.1 = r₁ + (j₁ : ℝ) := by change p₁.1 = (p₁.1 - (j₁ : ℝ)) + (j₁ : ℝ); ring
        have hp2 : p₂.1 = r₂ + (j₂ : ℝ) := by change p₂.1 = (p₂.1 - (j₂ : ℝ)) + (j₂ : ℝ); ring
        rw [hp1, hp2, hPer18 r₁ j₁, hPer18 r₂ j₂] at hw_eq
        exact hw_eq
      have hr_eq : r₁ = r₂ := by
        calc r₁ = perimInv18 (sqPerimParam (1 / 8) r₁) := (hPerim_left r₁ hr₁).symm
          _ = perimInv18 (sqPerimParam (1 / 8) r₂) := by rw [h_r_sq]
          _ = r₂ := hPerim_left r₂ hr₂
      refine ⟨j₁ - j₂, k₂, ?_, hk₂⟩
      have hdiff : p₁.1 - p₂.1 = (r₁ - r₂) + ((j₁ : ℝ) - (j₂ : ℝ)) := by
        change p₁.1 - p₂.1 = ((p₁.1 - (j₁ : ℝ)) - (p₂.1 - (j₂ : ℝ))) + ((j₁ : ℝ) - (j₂ : ℝ))
        ring
      rw [hdiff, hr_eq, sub_self, zero_add, Int.cast_sub]
    · rintro ⟨k₁, k₂, hk₁, hk₂⟩
      rw [← hπ_mk p₁, ← hπ_mk p₂,
          (hq1_eq p₁.1 p₂.1).mpr ⟨k₁, hk₁⟩,
          (hq1_eq p₁.2 p₂.2).mpr ⟨k₂, hk₂⟩]

  have hMaps_π : ∀ q : wtTorus2, π_mer q ∈ wtCutTmerModel := by
    intro q
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective q.1
    obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective q.2
    have hq : q = (q1 a, q1 b) := Prod.ext ha.symm hb.symm
    let m : ℤ := Int.floor (b + 1 / 2)
    let b' : ℝ := b - (m : ℝ)
    have hm_le : (m : ℝ) ≤ b + 1 / 2 := Int.floor_le (b + 1 / 2)
    have hm_lt : b + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (b + 1 / 2)
    have hb'_lo : -(1 / 2 : ℝ) ≤ b' := by
      change -(1 / 2 : ℝ) ≤ b - (m : ℝ); linarith
    have hb'_hi : b' ≤ 1 / 2 := by
      change b - (m : ℝ) ≤ 1 / 2; linarith
    have hqb : q1 b = q1 b' := (hq1_eq b b').mpr ⟨m, by change b - (b - (m : ℝ)) = (m : ℝ); ring⟩
    let xy := sqPerimParam (1 / 8) a
    let x : R3 := BraidClosure.mkR3 xy.1 xy.2 b'
    have hmax : max (|xy.1|) (|xy.2|) = 1 / 8 := hMax18 a
    have hx_cube : x ∈ closedCube3 (1 / 2) := by
      intro i
      fin_cases i
      · change |x 0| ≤ 1 / 2
        have h0 : x 0 = xy.1 := by simp [x, BraidClosure.mkR3]
        rw [h0]
        linarith [le_trans (le_max_left (|xy.1|) (|xy.2|)) (le_of_eq hmax)]
      · change |x 1| ≤ 1 / 2
        have h1 : x 1 = xy.2 := by simp [x, BraidClosure.mkR3]
        rw [h1]
        linarith [le_trans (le_max_right (|xy.1|) (|xy.2|)) (le_of_eq hmax)]
      · change |x 2| ≤ 1 / 2
        have h2 : x 2 = b' := by simp [x, BraidClosure.mkR3]
        rw [h2]
        exact abs_le.mpr ⟨hb'_lo, hb'_hi⟩
    have hx_max : max (|x 0|) (|x 1|) = 1 / 8 := by
      have h0 : x 0 = xy.1 := by simp [x, BraidClosure.mkR3]
      have h1 : x 1 = xy.2 := by simp [x, BraidClosure.mkR3]
      rw [h0, h1]
      exact hmax
    refine ⟨x, ⟨hx_cube, hx_max⟩, ?_⟩
    change wtMerTorusProj (a, b') = π_mer q
    rw [hq, hqb, hπ_mk (a, b')]

  have hInj_π : Function.Injective π_mer := by
    intro q₁ q₂ hEq
    obtain ⟨a₁, ha₁⟩ := QuotientAddGroup.mk_surjective q₁.1
    obtain ⟨b₁, hb₁⟩ := QuotientAddGroup.mk_surjective q₁.2
    obtain ⟨a₂, ha₂⟩ := QuotientAddGroup.mk_surjective q₂.1
    obtain ⟨b₂, hb₂⟩ := QuotientAddGroup.mk_surjective q₂.2
    have hq₁ : q₁ = (q1 a₁, q1 b₁) := Prod.ext ha₁.symm hb₁.symm
    have hq₂ : q₂ = (q1 a₂, q1 b₂) := Prod.ext ha₂.symm hb₂.symm
    rw [hq₁, hq₂] at hEq ⊢
    rw [hπ_mk (a₁, b₁), hπ_mk (a₂, b₂)] at hEq
    obtain ⟨k₁, k₂, hk₁, hk₂⟩ := (hProj_iff (a₁, b₁) (a₂, b₂)).mp hEq
    exact Prod.ext ((hq1_eq a₁ a₂).mpr ⟨k₁, hk₁⟩) ((hq1_eq b₁ b₂).mpr ⟨k₂, hk₂⟩)

  have hSurj_π : ∀ y ∈ wtCutTmerModel, ∃ q : wtTorus2, π_mer q = y := by
    rintro _ ⟨x, ⟨_hx_cube, hx_max⟩, rfl⟩
    let a : ℝ := perimInv18 (x 0, x 1)
    have ha_sq : sqPerimParam (1 / 8) a = (x 0, x 1) := hPerim_right (x 0, x 1) hx_max
    refine ⟨(q1 a, q1 (x 2)), ?_⟩
    rw [hπ_mk (a, x 2)]
    dsimp only [wtMerTorusProj, torus3Proj]
    rw [ha_sq]
    simp [BraidClosure.mkR3]

  let e_mer : wtTorus2 ≃ ↥wtCutTmerModel :=
    Equiv.ofBijective
      (fun q => ⟨π_mer q, hMaps_π q⟩)
      ⟨fun q₁ q₂ h => hInj_π (Subtype.ext_iff.mp h),
       fun ⟨y, hy⟩ => by
         obtain ⟨q, hq⟩ := hSurj_π y hy
         exact ⟨q, Subtype.ext hq⟩⟩

  have hCont_emer_symm : Continuous ⇑e_mer.symm :=
    ((hCont_π.subtype_mk _ : Continuous ⇑e_mer)).continuous_symm_of_equiv_compact_to_t2

  let π_mer_inv : Torus3 → wtTorus2 := fun y =>
    if hy : y ∈ wtCutTmerModel then e_mer.symm ⟨y, hy⟩ else (0, 0)

  have hCont_πinv : ContinuousOn π_mer_inv wtCutTmerModel := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : wtCutTmerModel.domRestrict π_mer_inv = ⇑e_mer.symm := by
      funext ⟨y, hy⟩; dsimp [π_mer_inv]; exact dif_pos hy
    rw [hEqDom]
    exact hCont_emer_symm

  have hRight_π : ∀ y ∈ wtCutTmerModel, π_mer (π_mer_inv y) = y := by
    intro y hy
    dsimp only [π_mer_inv]
    rw [dif_pos hy]
    exact congrArg Subtype.val (e_mer.apply_symm_apply ⟨y, hy⟩)

  have hCont_ι : Continuous ι₂_ext := ι₂_ext.continuous_of_finiteDimensional

  have hι_X2 : ∀ z ∈ T_mer, ι₂_ext z ∈ X₂ := by
    intro z hz
    have hmem : ι₂_ext z ∈ ι₂_ext '' T_mer := ⟨z, hz, rfl⟩
    rw [← hInter] at hmem
    exact hmem.1

  have hg_Tmer : ∀ z ∈ T_mer, g₂_skel (ι₂_ext z) ∈ wtCutTmerModel := by
    intro z hz
    rw [← hImg_Tmer]
    exact ⟨ι₂_ext z, ⟨z, hz, rfl⟩, rfl⟩

  let S_rim : Set R3 := {u : R3 | u ∈ closedCube3 1 ∧ max (|u 0|) (|u 1|) = 1}
  let e_rim : R3 → Torus3 := fun u => g₂_skel (ι₂_ext (E_Δ u))

  have hMaps_erim : Set.MapsTo e_rim S_rim wtCutTmerModel :=
    fun u hu => hg_Tmer (E_Δ u) (hRim_E u hu.1 hu.2)

  have hCont_erim : ContinuousOn e_rim S_rim :=
    hCont_g.comp
      (hCont_ι.comp_continuousOn (hCont_E.mono (fun _ hu => hu.1)))
      (fun u hu => hι_X2 (E_Δ u) (hRim_E u hu.1 hu.2))

  have hInj_erim : Set.InjOn e_rim S_rim := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have hE1 : E_Δ u₁ ∈ T_mer := hRim_E u₁ hu₁.1 hu₁.2
    have hE2 : E_Δ u₂ ∈ T_mer := hRim_E u₂ hu₂.1 hu₂.2
    have hι_eq : ι₂_ext (E_Δ u₁) = ι₂_ext (E_Δ u₂) := by
      calc ι₂_ext (E_Δ u₁)
          = g₂_skel_inv (e_rim u₁) := (hLeft_g _ (hι_X2 _ hE1)).symm
        _ = g₂_skel_inv (e_rim u₂) := by rw [hEq]
        _ = ι₂_ext (E_Δ u₂) := hLeft_g _ (hι_X2 _ hE2)
    have hE_eq : E_Δ u₁ = E_Δ u₂ := hInj_ι (hTmer_sub hE1) (hTmer_sub hE2) hι_eq
    exact hInj_E hu₁.1 hu₂.1 hE_eq

  have : CompactSpace ↥T_mer := isCompact_iff_compactSpace.mp hComp_Tmer

  let e_T : ↥T_mer ≃ ↥wtCutTmerModel :=
    Equiv.ofBijective
      (fun z => ⟨g₂_skel (ι₂_ext z.1), hg_Tmer z.1 z.2⟩)
      ⟨fun z₁ z₂ h => by
         have hg_eq : g₂_skel (ι₂_ext z₁.1) = g₂_skel (ι₂_ext z₂.1) := Subtype.ext_iff.mp h
         have hι_eq : ι₂_ext z₁.1 = ι₂_ext z₂.1 := by
           calc ι₂_ext z₁.1
               = g₂_skel_inv (g₂_skel (ι₂_ext z₁.1)) := (hLeft_g _ (hι_X2 z₁.1 z₁.2)).symm
             _ = g₂_skel_inv (g₂_skel (ι₂_ext z₂.1)) := by rw [hg_eq]
             _ = ι₂_ext z₂.1 := hLeft_g _ (hι_X2 z₂.1 z₂.2)
         exact Subtype.ext (hInj_ι (hTmer_sub z₁.2) (hTmer_sub z₂.2) hι_eq),
       fun ⟨q, hq⟩ => by
         rw [← hImg_Tmer] at hq
         rcases hq with ⟨_, ⟨z, hz, rfl⟩, rfl⟩
         exact ⟨⟨z, hz⟩, rfl⟩⟩

  have hCont_eT_symm : Continuous ⇑e_T.symm :=
    (((hCont_g.comp_continuous (hCont_ι.comp continuous_subtype_val)
      (fun z => hι_X2 z.1 z.2)).subtype_mk _) :
      Continuous ⇑e_T).continuous_symm_of_equiv_compact_to_t2

  let φ_back : Torus3 → (Fin M₂_ext.n → ℝ) := fun q =>
    if hq : q ∈ wtCutTmerModel then (e_T.symm ⟨q, hq⟩).1 else 0

  have hCont_φback : ContinuousOn φ_back wtCutTmerModel := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : wtCutTmerModel.domRestrict φ_back =
        fun q : ↥wtCutTmerModel => (e_T.symm q).1 := by
      funext ⟨q, hq⟩; dsimp [φ_back]; exact dif_pos hq
    rw [hEqDom]
    exact continuous_subtype_val.comp hCont_eT_symm

  have hMaps_φback : ∀ q ∈ wtCutTmerModel, φ_back q ∈ T_mer := by
    intro q hq
    dsimp only [φ_back]
    rw [dif_pos hq]
    exact (e_T.symm ⟨q, hq⟩).2

  have hLeft_φback : ∀ z ∈ T_mer, φ_back (g₂_skel (ι₂_ext z)) = z := by
    intro z hz
    have hq : g₂_skel (ι₂_ext z) ∈ wtCutTmerModel := hg_Tmer z hz
    dsimp only [φ_back]
    rw [dif_pos hq]
    exact congrArg Subtype.val (e_T.symm_apply_apply ⟨z, hz⟩)

  let u_rim : ℝ × ℝ → R3 := fun p =>
    BraidClosure.mkR3 ((zhSqRim p.1) 0) ((zhSqRim p.1) 1) p.2

  have hCont_urim : Continuous u_rim := by
    have ha : Continuous (fun p : ℝ × ℝ => (zhSqRim p.1) 0) :=
      (hCont_coord 0).comp (hCont_rim.comp continuous_fst)
    have hb : Continuous (fun p : ℝ × ℝ => (zhSqRim p.1) 1) :=
      (hCont_coord 1).comp (hCont_rim.comp continuous_fst)
    exact hCont_mkR3 ha hb continuous_snd

  let I_s : Set ℝ := Set.Icc (-1 / 2 : ℝ) (1 / 2)
  let K_rect : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ I_s

  have hurim_eq : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ s : ℝ,
      u_rim (θ, s) =
        BraidClosure.mkR3 (sqPerimParam 1 (8 * θ)).1 (sqPerimParam 1 (8 * θ)).2 s := by
    intro θ hθ s
    dsimp only [u_rim]
    rw [hRim_eq θ hθ]
    simp [BraidClosure.mkR3]

  have hMaps_urim : Set.MapsTo u_rim K_rect S_rim := by
    rintro ⟨θ, s⟩ ⟨hθ, hs⟩
    rw [hurim_eq θ hθ s]
    let xy := sqPerimParam 1 (8 * θ)
    have hmax : max (|xy.1|) (|xy.2|) = 1 := hSqMax1 (8 * θ)
    have h0 : (BraidClosure.mkR3 xy.1 xy.2 s) 0 = xy.1 := by simp [BraidClosure.mkR3]
    have h1 : (BraidClosure.mkR3 xy.1 xy.2 s) 1 = xy.2 := by simp [BraidClosure.mkR3]
    have h2 : (BraidClosure.mkR3 xy.1 xy.2 s) 2 = s := by simp [BraidClosure.mkR3]
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · change |(BraidClosure.mkR3 xy.1 xy.2 s) 0| ≤ 1
        rw [h0]
        exact le_trans (le_max_left (|xy.1|) (|xy.2|)) (le_of_eq hmax)
      · change |(BraidClosure.mkR3 xy.1 xy.2 s) 1| ≤ 1
        rw [h1]
        exact le_trans (le_max_right (|xy.1|) (|xy.2|)) (le_of_eq hmax)
      · change |(BraidClosure.mkR3 xy.1 xy.2 s) 2| ≤ 1
        rw [h2]
        have hs1 : -1 / 2 ≤ s := hs.1
        have hs2 : s ≤ 1 / 2 := hs.2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [h0, h1]
      exact hmax

  have hRim_01 : zhSqRim 1 = zhSqRim 0 := by
    unfold zhSqRim
    rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 4)),
        if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2)),
        if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 3 / 4)),
        if_pos (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    congr 1 <;> norm_num

  have hurim_per : ∀ s : ℝ, u_rim (1, s) = u_rim (0, s) := by
    intro s; dsimp [u_rim]; rw [hRim_01]

  let G : ℝ × ℝ → wtTorus2 := fun p => π_mer_inv (e_rim (u_rim p))

  have hCont_G : ContinuousOn G K_rect :=
    hCont_πinv.comp (hCont_erim.comp hCont_urim.continuousOn hMaps_urim)
      (hMaps_erim.comp hMaps_urim)

  have hG_per : ∀ s : ℝ, G (1, s) = G (0, s) := by
    intro s; dsimp [G]; rw [hurim_per s]

  have hp₀_mem : ((0 : ℝ), (0 : ℝ)) ∈ K_rect :=
    ⟨⟨le_rfl, zero_le_one⟩, ⟨by norm_num, by norm_num⟩⟩

  have hScale_mem : ∀ (t : unitInterval) (p : ↥K_rect),
      (t.1 * p.1.1, t.1 * p.1.2) ∈ K_rect := by
    intro t p
    have ht0 : 0 ≤ t.1 := t.2.1
    have ht1 : t.1 ≤ 1 := t.2.2
    have hp10 : 0 ≤ p.1.1 := p.2.1.1
    have hp11 : p.1.1 ≤ 1 := p.2.1.2
    have hp20 : -1 / 2 ≤ p.1.2 := p.2.2.1
    have hp21 : p.1.2 ≤ 1 / 2 := p.2.2.2
    exact ⟨⟨mul_nonneg ht0 hp10, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

  let scaleH : ↥unitInterval × ↥K_rect → ↥K_rect :=
    fun tp => ⟨(tp.1.1 * tp.2.1.1, tp.1.1 * tp.2.1.2), hScale_mem tp.1 tp.2⟩

  have hCont_scaleH : Continuous scaleH :=
    (((continuous_subtype_val.comp continuous_fst).mul
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).prodMk
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _

  let G_dom : ↥K_rect → wtTorus2 := K_rect.domRestrict G
  have hCont_Gdom : Continuous G_dom := continuousOn_iff_continuous_domRestrict.mp hCont_G

  have cov : IsCoveringMap q1 := AddCircle.isCoveringMap_coe (1 : ℝ)

  obtain ⟨a₀, ha₀⟩ := QuotientAddGroup.mk_surjective (G (0, 0)).1
  obtain ⟨b₀, hb₀⟩ := QuotientAddGroup.mk_surjective (G (0, 0)).2

  let H₁ : C(↥unitInterval × ↥K_rect, AddCircle (1 : ℝ)) :=
    ⟨fun tp => (G_dom (scaleH tp)).1, continuous_fst.comp (hCont_Gdom.comp hCont_scaleH)⟩
  let H₂ : C(↥unitInterval × ↥K_rect, AddCircle (1 : ℝ)) :=
    ⟨fun tp => (G_dom (scaleH tp)).2, continuous_snd.comp (hCont_Gdom.comp hCont_scaleH)⟩

  have hScale_0 : ∀ p : ↥K_rect, scaleH (0, p) = ⟨(0, 0), hp₀_mem⟩ := by
    intro p
    apply Subtype.ext
    change ((0 : unitInterval).1 * p.1.1, (0 : unitInterval).1 * p.1.2) = (0, 0)
    simp

  have hScale_1 : ∀ p : ↥K_rect, scaleH (1, p) = p := by
    intro p
    apply Subtype.ext
    change ((1 : unitInterval).1 * p.1.1, (1 : unitInterval).1 * p.1.2) = p.1
    simp

  have hH₁_0 : ∀ p : ↥K_rect, H₁ (0, p) = q1 ((ContinuousMap.const ↥K_rect a₀) p) := by
    intro p
    change (G_dom (scaleH (0, p))).1 = q1 a₀
    rw [hScale_0 p]
    exact ha₀.symm

  have hH₂_0 : ∀ p : ↥K_rect, H₂ (0, p) = q1 ((ContinuousMap.const ↥K_rect b₀) p) := by
    intro p
    change (G_dom (scaleH (0, p))).2 = q1 b₀
    rw [hScale_0 p]
    exact hb₀.symm

  let H₁_lift := cov.liftHomotopy H₁ (ContinuousMap.const ↥K_rect a₀) hH₁_0
  let H₂_lift := cov.liftHomotopy H₂ (ContinuousMap.const ↥K_rect b₀) hH₂_0

  let f₀ : ↥K_rect → ℝ × ℝ := fun p => (H₁_lift (1, p), H₂_lift (1, p))

  have hCont_f₀ : Continuous f₀ :=
    (H₁_lift.continuous.comp (continuous_const.prodMk continuous_id)).prodMk
      (H₂_lift.continuous.comp (continuous_const.prodMk continuous_id))

  have hf₀_lifts : ∀ p : ↥K_rect, (q1 (f₀ p).1, q1 (f₀ p).2) = G p.1 := by
    intro p
    have h1 := congr_fun (cov.liftHomotopy_lifts H₁ (ContinuousMap.const ↥K_rect a₀) hH₁_0) (1, p)
    have h2 := congr_fun (cov.liftHomotopy_lifts H₂ (ContinuousMap.const ↥K_rect b₀) hH₂_0) (1, p)
    change q1 (f₀ p).1 = (G_dom (scaleH (1, p))).1 at h1
    change q1 (f₀ p).2 = (G_dom (scaleH (1, p))).2 at h2
    rw [hScale_1 p] at h1 h2
    exact Prod.ext h1 h2

  have : PreconnectedSpace ↥I_s := Subtype.preconnectedSpace isPreconnected_Icc

  let emb₀ : ↥I_s → ↥K_rect := fun s => ⟨(0, s.1), ⟨⟨le_rfl, zero_le_one⟩, s.2⟩⟩
  let emb₁ : ↥I_s → ↥K_rect := fun s => ⟨(1, s.1), ⟨⟨zero_le_one, le_rfl⟩, s.2⟩⟩

  have hCont_emb₀ : Continuous emb₀ :=
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  have hCont_emb₁ : Continuous emb₁ :=
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _

  have hf₀_per_q : ∀ s : ↥I_s,
      (q1 (f₀ (emb₁ s)).1, q1 (f₀ (emb₁ s)).2) =
        (q1 (f₀ (emb₀ s)).1, q1 (f₀ (emb₀ s)).2) := by
    intro s
    rw [hf₀_lifts (emb₁ s), hf₀_lifts (emb₀ s)]
    exact hG_per s.1

  let s₀ : ↥I_s := ⟨0, ⟨by norm_num, by norm_num⟩⟩

  obtain ⟨m₁, hm₁_0⟩ := (hq1_eq (f₀ (emb₁ s₀)).1 (f₀ (emb₀ s₀)).1).mp
    (congrArg Prod.fst (hf₀_per_q s₀))
  obtain ⟨m₂, hm₂_0⟩ := (hq1_eq (f₀ (emb₁ s₀)).2 (f₀ (emb₀ s₀)).2).mp
    (congrArg Prod.snd (hf₀_per_q s₀))

  have hMono₁_fn : (fun s : ↥I_s => (f₀ (emb₁ s)).1) =
      (fun s : ↥I_s => (f₀ (emb₀ s)).1 + (m₁ : ℝ)) := by
    refine cov.eq_of_comp_eq (continuous_fst.comp (hCont_f₀.comp hCont_emb₁))
      ((continuous_fst.comp (hCont_f₀.comp hCont_emb₀)).add continuous_const) ?_ s₀ ?_
    · funext s
      dsimp only [Function.comp_apply]
      rw [hq1_add, (hq1_zero (m₁ : ℝ)).mpr ⟨m₁, rfl⟩, add_zero]
      exact congrArg Prod.fst (hf₀_per_q s)
    · linarith

  have hMono₂_fn : (fun s : ↥I_s => (f₀ (emb₁ s)).2) =
      (fun s : ↥I_s => (f₀ (emb₀ s)).2 + (m₂ : ℝ)) := by
    refine cov.eq_of_comp_eq (continuous_snd.comp (hCont_f₀.comp hCont_emb₁))
      ((continuous_snd.comp (hCont_f₀.comp hCont_emb₀)).add continuous_const) ?_ s₀ ?_
    · funext s
      dsimp only [Function.comp_apply]
      rw [hq1_add, (hq1_zero (m₂ : ℝ)).mpr ⟨m₂, rfl⟩, add_zero]
      exact congrArg Prod.snd (hf₀_per_q s)
    · linarith

  have hMono₁ : ∀ s : ↥I_s, (f₀ (emb₁ s)).1 = (f₀ (emb₀ s)).1 + (m₁ : ℝ) :=
    fun s => congr_fun hMono₁_fn s
  have hMono₂ : ∀ s : ↥I_s, (f₀ (emb₁ s)).2 = (f₀ (emb₀ s)).2 + (m₂ : ℝ) :=
    fun s => congr_fun hMono₂_fn s

  let clamp : ℝ → ℝ := fun s => max (-1 / 2) (min (1 / 2) s)
  have hCont_clamp : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ I_s :=
    fun s => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp_id : ∀ s ∈ I_s, clamp s = s := by
    intro s hs
    dsimp [clamp]
    rw [min_eq_right hs.2, max_eq_right hs.1]

  let f_band_raw : ℝ × ℝ → ℝ × ℝ := fun p =>
    let k : ℤ := Int.floor p.1
    let r : ℝ := p.1 - (k : ℝ)
    let b := f₀ ⟨(r, clamp p.2),
      ⟨⟨by change 0 ≤ p.1 - (Int.floor p.1 : ℝ); linarith [Int.floor_le p.1],
        by change p.1 - (Int.floor p.1 : ℝ) ≤ 1; linarith [Int.lt_floor_add_one p.1]⟩,
       hclamp_mem p.2⟩⟩
    (b.1 + (k : ℝ) * (m₁ : ℝ), b.2 + (k : ℝ) * (m₂ : ℝ))

  have hPer : ∀ θ s : ℝ,
      f_band_raw (θ + 1, s) =
        ((f_band_raw (θ, s)).1 + (m₁ : ℝ), (f_band_raw (θ, s)).2 + (m₂ : ℝ)) := by
    intro θ s
    dsimp only [f_band_raw]
    have hfl : Int.floor (θ + 1) = Int.floor θ + 1 := Int.floor_add_one θ
    have hsub : (⟨(θ + 1 - (Int.floor (θ + 1) : ℝ), clamp s),
        ⟨⟨by linarith [Int.floor_le (θ + 1)],
          by linarith [Int.lt_floor_add_one (θ + 1)]⟩, hclamp_mem s⟩⟩ : ↥K_rect) =
      ⟨(θ - (Int.floor θ : ℝ), clamp s),
        ⟨⟨by linarith [Int.floor_le θ],
          by linarith [Int.lt_floor_add_one θ]⟩, hclamp_mem s⟩⟩ := by
      apply Subtype.ext
      ext
      · dsimp only; rw [hfl]; push_cast; ring
      · rfl
    rw [hsub, hfl]
    ext <;> dsimp only <;> push_cast <;> ring

  let S_slab : ℤ → Set (ℝ × ℝ) := fun j => Set.Icc (j : ℝ) ((j : ℝ) + 1) ×ˢ Set.univ
  have hClosed_slab : ∀ j : ℤ, IsClosed (S_slab j) :=
    fun _ => isClosed_Icc.prod isClosed_univ

  have hSlab_eq : ∀ (j : ℤ) (p : ℝ × ℝ) (hp : p ∈ S_slab j),
      f_band_raw p =
        let b := f₀ ⟨(p.1 - (j : ℝ), clamp p.2),
          ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hclamp_mem p.2⟩⟩
        (b.1 + (j : ℝ) * (m₁ : ℝ), b.2 + (j : ℝ) * (m₂ : ℝ)) := by
    intro j p hp
    rcases lt_or_eq_of_le hp.1.2 with hlt | heq
    · have hk : Int.floor p.1 = j := Int.floor_eq_iff.mpr ⟨hp.1.1, hlt⟩
      dsimp only [f_band_raw]
      have hsub : (⟨(p.1 - (Int.floor p.1 : ℝ), clamp p.2),
          ⟨⟨by linarith [Int.floor_le p.1],
            by linarith [Int.lt_floor_add_one p.1]⟩, hclamp_mem p.2⟩⟩ : ↥K_rect) =
        ⟨(p.1 - (j : ℝ), clamp p.2),
          ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hclamp_mem p.2⟩⟩ := by
        apply Subtype.ext
        ext
        · dsimp only; rw [hk]
        · rfl
      rw [hsub, hk]
    · have hp1_cast : p.1 = ((j + 1 : ℤ) : ℝ) := by push_cast; exact heq
      have hk : Int.floor p.1 = j + 1 := by rw [hp1_cast, Int.floor_intCast]
      dsimp only [f_band_raw]
      let sc : ↥I_s := ⟨clamp p.2, hclamp_mem p.2⟩
      have hsub0 : (⟨(p.1 - (Int.floor p.1 : ℝ), clamp p.2),
          ⟨⟨by linarith [Int.floor_le p.1],
            by linarith [Int.lt_floor_add_one p.1]⟩, hclamp_mem p.2⟩⟩ : ↥K_rect) = emb₀ sc := by
        apply Subtype.ext
        ext
        · dsimp only [emb₀, sc]; rw [hk, heq]; push_cast; ring
        · rfl
      have hsub1 : (⟨(p.1 - (j : ℝ), clamp p.2),
          ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hclamp_mem p.2⟩⟩ : ↥K_rect) = emb₁ sc := by
        apply Subtype.ext
        ext
        · dsimp only [emb₁, sc]; linarith
        · rfl
      rw [hsub0, hsub1, hk, hMono₁ sc, hMono₂ sc]
      ext <;> dsimp only <;> push_cast <;> ring

  have hCont_slab : ∀ j : ℤ, ContinuousOn f_band_raw (S_slab j) := by
    intro j
    rw [continuousOn_iff_continuous_domRestrict]
    let φ_j : ↥(S_slab j) → ℝ × ℝ := fun p =>
      let b := f₀ ⟨(p.1.1 - (j : ℝ), clamp p.1.2),
        ⟨⟨by linarith [p.2.1.1], by linarith [p.2.1.2]⟩, hclamp_mem p.1.2⟩⟩
      (b.1 + (j : ℝ) * (m₁ : ℝ), b.2 + (j : ℝ) * (m₂ : ℝ))
    have hEqDom : (S_slab j).domRestrict f_band_raw = φ_j := by
      funext ⟨p, hp⟩
      exact hSlab_eq j p hp
    rw [hEqDom]
    have hCont_in : Continuous (fun p : ↥(S_slab j) =>
        (⟨(p.1.1 - (j : ℝ), clamp p.1.2),
          ⟨⟨by linarith [p.2.1.1], by linarith [p.2.1.2]⟩, hclamp_mem p.1.2⟩⟩ : ↥K_rect)) :=
      (((continuous_fst.comp continuous_subtype_val).sub continuous_const).prodMk
        (hCont_clamp.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
    exact ((continuous_fst.comp (hCont_f₀.comp hCont_in)).add continuous_const).prodMk
      ((continuous_snd.comp (hCont_f₀.comp hCont_in)).add continuous_const)

  have hCont_f : Continuous f_band_raw := by
    rw [continuous_iff_continuousAt]
    intro p₀
    let n : ℤ := Int.floor p₀.1
    have hCont_two : ContinuousOn f_band_raw (S_slab (n - 1) ∪ S_slab n) :=
      (hCont_slab (n - 1)).union_of_isClosed (hCont_slab n)
        (hClosed_slab (n - 1)) (hClosed_slab n)
    have hSub_nhd : Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1) ×ˢ Set.univ ⊆
        S_slab (n - 1) ∪ S_slab n := by
      rintro ⟨x, y⟩ ⟨⟨hx_lo, hx_hi⟩, _⟩
      by_cases hxn : x ≤ (n : ℝ)
      · left
        exact ⟨⟨by push_cast; linarith, by push_cast; linarith⟩, trivial⟩
      · right
        exact ⟨⟨by linarith, hx_hi⟩, trivial⟩
    have hMem_nhds : Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1) ×ˢ (Set.univ : Set ℝ) ∈ nhds p₀ :=
      prod_mem_nhds
        (Icc_mem_nhds (by dsimp [n]; linarith [Int.floor_le p₀.1])
          (by dsimp [n]; exact Int.lt_floor_add_one p₀.1))
        Filter.univ_mem
    exact (hCont_two.mono hSub_nhd).continuousAt hMem_nhds

  have hLift_G : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ I_s,
      (q1 (f_band_raw (θ, s)).1, q1 (f_band_raw (θ, s)).2) = G (θ, s) := by
    intro θ hθ s hs
    have hp_slab : (θ, s) ∈ S_slab 0 :=
      ⟨⟨by simpa using hθ.1, by simpa using hθ.2⟩, trivial⟩
    have hf_eq : f_band_raw (θ, s) = f₀ ⟨(θ, s), ⟨hθ, hs⟩⟩ := by
      rw [hSlab_eq 0 (θ, s) hp_slab]
      dsimp only
      have hsub : (⟨(θ - ((0 : ℤ) : ℝ), clamp s),
          ⟨⟨by linarith [hp_slab.1.1], by linarith [hp_slab.1.2]⟩, hclamp_mem s⟩⟩ : ↥K_rect) =
        ⟨(θ, s), ⟨hθ, hs⟩⟩ := by
        apply Subtype.ext
        ext
        · simp
        · exact hclamp_id s hs
      rw [hsub]
      ext <;> simp
    rw [hf_eq]
    exact hf₀_lifts ⟨(θ, s), ⟨hθ, hs⟩⟩

  have hProj_eq : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ I_s,
      let xy := sqPerimParam 1 (8 * θ)
      wtMerTorusProj (f_band_raw (θ, s)) =
        g₂_skel (ι₂_ext (E_Δ (BraidClosure.mkR3 xy.1 xy.2 s))) := by
    intro θ hθ s hs
    dsimp only
    calc wtMerTorusProj (f_band_raw (θ, s))
        = π_mer (q1 (f_band_raw (θ, s)).1, q1 (f_band_raw (θ, s)).2) := (hπ_mk _).symm
      _ = π_mer (G (θ, s)) := by rw [hLift_G θ hθ s hs]
      _ = e_rim (u_rim (θ, s)) :=
          hRight_π _ (hMaps_erim (hMaps_urim ⟨hθ, hs⟩))
      _ = g₂_skel (ι₂_ext (E_Δ (BraidClosure.mkR3
            (sqPerimParam 1 (8 * θ)).1 (sqPerimParam 1 (8 * θ)).2 s))) := by
          dsimp only [e_rim]
          rw [hurim_eq θ hθ s]

  have hInj_modZ2 : Set.InjOn
      (fun p : ℝ × ℝ => ((q1 (f_band_raw p).1, q1 (f_band_raw p).2) : wtTorus2))
      (Set.Ico (0 : ℝ) 1 ×ˢ I_s) := by
    rintro ⟨θ₁, s₁⟩ ⟨hθ₁, hs₁⟩ ⟨θ₂, s₂⟩ ⟨hθ₂, hs₂⟩ hEq
    have hθ₁_cc : θ₁ ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self hθ₁
    have hθ₂_cc : θ₂ ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self hθ₂
    have hπ_eq : wtMerTorusProj (f_band_raw (θ₁, s₁)) = wtMerTorusProj (f_band_raw (θ₂, s₂)) := by
      rw [← hπ_mk (f_band_raw (θ₁, s₁)), ← hπ_mk (f_band_raw (θ₂, s₂))]
      exact congrArg π_mer hEq
    rw [hProj_eq θ₁ hθ₁_cc s₁ hs₁, hProj_eq θ₂ hθ₂_cc s₂ hs₂] at hπ_eq
    let u₁ : R3 := BraidClosure.mkR3 (sqPerimParam 1 (8 * θ₁)).1 (sqPerimParam 1 (8 * θ₁)).2 s₁
    let u₂ : R3 := BraidClosure.mkR3 (sqPerimParam 1 (8 * θ₂)).1 (sqPerimParam 1 (8 * θ₂)).2 s₂
    have hu₁_S : u₁ ∈ S_rim := by
      dsimp only [u₁]
      rw [← hurim_eq θ₁ hθ₁_cc s₁]
      exact hMaps_urim ⟨hθ₁_cc, hs₁⟩
    have hu₂_S : u₂ ∈ S_rim := by
      dsimp only [u₂]
      rw [← hurim_eq θ₂ hθ₂_cc s₂]
      exact hMaps_urim ⟨hθ₂_cc, hs₂⟩
    have hu_eq : u₁ = u₂ := hInj_erim hu₁_S hu₂_S hπ_eq
    have hs_eq : s₁ = s₂ := by
      have h2 := congrArg (fun x : R3 => x 2) hu_eq
      simpa [u₁, u₂, BraidClosure.mkR3] using h2
    have hsq_eq : sqPerimParam 1 (8 * θ₁) = sqPerimParam 1 (8 * θ₂) := by
      have h0 := congrArg (fun x : R3 => x 0) hu_eq
      have h1 := congrArg (fun x : R3 => x 1) hu_eq
      ext
      · simpa [u₁, u₂, BraidClosure.mkR3] using h0
      · simpa [u₁, u₂, BraidClosure.mkR3] using h1
    exact Prod.ext (hSqInj θ₁ hθ₁ θ₂ hθ₂ hsq_eq) hs_eq

  have hNe0 : (m₁, m₂) ≠ (0, 0) := by
    intro hZero
    have hm₁_z : m₁ = 0 := congrArg Prod.fst hZero
    have hm₂_z : m₂ = 0 := congrArg Prod.snd hZero
    have hf_loop : f_band_raw (1, 0) = f_band_raw (0, 0) := by
      have hp := hPer 0 0
      rw [zero_add, hm₁_z, hm₂_z] at hp
      simpa using hp
    have hProj_fn : wtMerTorusProj = fun p : ℝ × ℝ => π_mer (q1 p.1, q1 p.2) :=
      funext fun p => (hπ_mk p).symm
    have hCont_Proj : Continuous wtMerTorusProj := by
      rw [hProj_fn]
      exact hCont_π.comp ((hCont_q1.comp continuous_fst).prodMk (hCont_q1.comp continuous_snd))
    have hMem_Proj : ∀ p : ℝ × ℝ, wtMerTorusProj p ∈ wtCutTmerModel := by
      intro p; rw [hProj_fn]; exact hMaps_π (q1 p.1, q1 p.2)
    let H_wt : ℝ × ℝ → Torus3 :=
      fun st => wtMerTorusProj ((1 - st.1) • f_band_raw (st.2, 0))
    have hCont_Hwt : Continuous H_wt :=
      hCont_Proj.comp
        (((continuous_const.sub continuous_fst)).smul
          (hCont_f.comp (continuous_snd.prodMk continuous_const)))
    let H_T : ℝ × ℝ → (Fin M₂_ext.n → ℝ) := fun st => φ_back (H_wt st)
    let p₀ : Fin M₂_ext.n → ℝ := φ_back (wtMerTorusProj (0, 0))
    refine hEss_E ⟨H_T, p₀, hMaps_φback _ (hMem_Proj (0, 0)),
      hCont_φback.comp hCont_Hwt.continuousOn (fun st _ => hMem_Proj _),
      fun s _ t _ => hMaps_φback _ (hMem_Proj _),
      fun s _ => by dsimp [H_T, H_wt]; rw [hf_loop],
      fun t ht => ⟨?_, ?_⟩⟩
    · dsimp only [H_T, H_wt]
      rw [sub_zero, one_smul]
      have hs0 : (0 : ℝ) ∈ I_s := ⟨by norm_num, by norm_num⟩
      rw [hProj_eq t ht 0 hs0, ← hRim_eq t ht]
      have hrim_S : zhSqRim t ∈ S_rim := by
        have hEq_u : zhSqRim t = u_rim (t, 0) := by
          rw [hurim_eq t ht 0, hRim_eq t ht]
        rw [hEq_u]
        exact hMaps_urim ⟨ht, hs0⟩
      exact hLeft_φback (E_Δ (zhSqRim t)) (hRim_E (zhSqRim t) hrim_S.1 hrim_S.2)
    · dsimp only [H_T, H_wt, p₀]
      rw [sub_self, zero_smul]
      rfl

  exact ⟨f_band_raw, m₁, m₂, hCont_f, hNe0, hPer, hInj_modZ2, hProj_eq, hProj_iff⟩


theorem waist_band_2d_arrangement_flag_triangulation : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (n_W : ℕ)
      (g_inv : Torus3 → (Fin n_W → ℝ))
      (F_rim : R3 → (Fin n_W → ℝ))
      (f_band : ℝ × ℝ → ℝ × ℝ),
      Set.InjOn g_inv wtCutP12 →
      (∀ k : Fin 4, IsZHChartPAOn (wtColBox k) (g_inv ∘ torus3Proj)) →
      IsZHChartPAOn (closedCube3 1) F_rim →
      Continuous f_band →
      (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
        let xy := sqPerimParam 1 (8 * θ)
        g_inv (wtMerTorusProj (f_band (θ, s))) =
          F_rim (BraidClosure.mkR3 xy.1 xy.2 s)) →
      (∀ p₁ p₂ : ℝ × ℝ,
        wtMerTorusProj p₁ = wtMerTorusProj p₂ →
          ∃ k₁ k₂ : ℤ, p₁.1 - p₂.1 = (k₁ : ℝ) ∧ p₁.2 - p₂.2 = (k₂ : ℝ)) →
      ∃ bTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        (∀ T ∈ bTris, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) ∧
        (∀ i j : Fin bTris.length, i ≠ j →
          Disjoint (interior (triHull2D bTris[i])) (interior (triHull2D bTris[j]))) ∧
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) =
          {p : ℝ × ℝ | ∃ T ∈ bTris, p ∈ triHull2D T} ∧
        (∀ T ∈ bTris, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn f_band A (triHull2D T)) :=
by
  intro hArr n_W g_inv F_rim f_band hInj_ginv hPA_col hPA_Frim hCont_f hRim hKernel
  have hmk : ∀ a b c : ℝ,
      (BraidClosure.mkR3 a b c) 0 = a ∧
      (BraidClosure.mkR3 a b c) 1 = b ∧
      (BraidClosure.mkR3 a b c) 2 = c :=
    fun a b c => ⟨by simp [BraidClosure.mkR3], by simp [BraidClosure.mkR3], by simp [BraidClosure.mkR3]⟩
  have hInner : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = u 0 * v 0 + u 1 * v 1 + u 2 * v 2
    ring
  let pullAff2D : ((ℝ × ℝ) →ᵃ[ℝ] ℝ) → ℝ → ((ℝ × ℝ) × ℝ) :=
    fun ℓ rhs => ((ℓ.linear (1, 0), ℓ.linear (0, 1)), rhs - ℓ (0, 0))
  have hPullAff2D : ∀ (ℓ : (ℝ × ℝ) →ᵃ[ℝ] ℝ) (rhs : ℝ) (p : ℝ × ℝ),
      ((pullAff2D ℓ rhs).1.1 * p.1 + (pullAff2D ℓ rhs).1.2 * p.2 ≤ (pullAff2D ℓ rhs).2 ↔ ℓ p ≤ rhs) ∧
      ((pullAff2D ℓ rhs).2 ≤ (pullAff2D ℓ rhs).1.1 * p.1 + (pullAff2D ℓ rhs).1.2 * p.2 ↔ rhs ≤ ℓ p) := by
    intro ℓ rhs p
    have hexp : ℓ p = ℓ.linear (1, 0) * p.1 + ℓ.linear (0, 1) * p.2 + ℓ (0, 0) := by
      have hp : p = (p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ))) +ᵥ ((0 : ℝ), (0 : ℝ)) := by
        ext <;> simp
      conv_lhs => rw [hp]
      rw [AffineMap.map_vadd, map_add, map_smul, map_smul]
      simp only [vadd_eq_add, smul_eq_mul]
      ring
    dsimp only [pullAff2D]
    rw [hexp]
    exact ⟨⟨fun h => by linarith, fun h => by linarith⟩,
           ⟨fun h => by linarith, fun h => by linarith⟩⟩
  have hFoldrMax : ∀ L : List ℝ, 0 ≤ L.foldr max 0 ∧ ∀ x ∈ L, x ≤ L.foldr max 0 := by
    intro L
    induction L with
    | nil => exact ⟨le_rfl, by simp⟩
    | cons a as ih =>
      refine ⟨le_trans ih.1 (le_max_right a _), fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_max_left _ _
      · exact le_trans (ih.2 x hmem) (le_max_right _ _)
  have hAvoid2D : ∀ (x_lo x_hi y_lo y_hi : ℝ) (lines : List ((ℝ × ℝ) × ℝ)),
      x_lo < x_hi → y_lo < y_hi → (∀ l ∈ lines, l.1 ≠ (0, 0)) →
      ∀ p ∈ Set.Icc x_lo x_hi ×ˢ Set.Icc y_lo y_hi, ∀ ε : ℝ, 0 < ε →
        ∃ q ∈ Set.Ioo x_lo x_hi ×ˢ Set.Ioo y_lo y_hi,
          dist q p < ε ∧ ∀ l ∈ lines, l.1.1 * q.1 + l.1.2 * q.2 ≠ l.2 := by
    classical
    intro x_lo x_hi y_lo y_hi lines hx_lt hy_lt hLinesNe p hp ε hε
    let q_c : ℝ × ℝ := ((x_lo + x_hi) / 2, (y_lo + y_hi) / 2)
    let D_cp : ℝ := |q_c.1 - p.1| + |q_c.2 - p.2| + 1
    have hD_cp_pos : 0 < D_cp := by
      dsimp only [D_cp]
      linarith [abs_nonneg (q_c.1 - p.1), abs_nonneg (q_c.2 - p.2)]
    let θ₀ : ℝ := min (1 / 2) (ε / (4 * D_cp))
    have hθ₀_pos : 0 < θ₀ := lt_min (by norm_num) (div_pos hε (by linarith))
    have hθ₀_le_half : θ₀ ≤ 1 / 2 := min_le_left _ _
    have hθ₀_le_div : θ₀ ≤ ε / (4 * D_cp) := min_le_right _ _
    let q_int : ℝ × ℝ := ((1 - θ₀) * p.1 + θ₀ * q_c.1, (1 - θ₀) * p.2 + θ₀ * q_c.2)
    have hq_int_1 : x_lo < q_int.1 ∧ q_int.1 < x_hi := by
      dsimp only [q_int, q_c]
      exact ⟨by nlinarith [hp.1.1], by nlinarith [hp.1.2]⟩
    have hq_int_2 : y_lo < q_int.2 ∧ q_int.2 < y_hi := by
      dsimp only [q_int, q_c]
      exact ⟨by nlinarith [hp.2.1], by nlinarith [hp.2.2]⟩
    have hθ₀_mul : θ₀ * D_cp ≤ ε / 4 := by
      have h4 : 0 < 4 * D_cp := by linarith
      have := (le_div_iff₀ h4).mp hθ₀_le_div
      linarith
    have hdist_int_1 : |q_int.1 - p.1| < ε / 2 := by
      have heq : q_int.1 - p.1 = θ₀ * (q_c.1 - p.1) := by dsimp only [q_int]; ring
      rw [heq, abs_mul, abs_of_pos hθ₀_pos]
      have hle : |q_c.1 - p.1| ≤ D_cp := by
        dsimp only [D_cp]; linarith [abs_nonneg (q_c.2 - p.2)]
      nlinarith [mul_le_mul_of_nonneg_left hle (le_of_lt hθ₀_pos)]
    have hdist_int_2 : |q_int.2 - p.2| < ε / 2 := by
      have heq : q_int.2 - p.2 = θ₀ * (q_c.2 - p.2) := by dsimp only [q_int]; ring
      rw [heq, abs_mul, abs_of_pos hθ₀_pos]
      have hle : |q_c.2 - p.2| ≤ D_cp := by
        dsimp only [D_cp]; linarith [abs_nonneg (q_c.1 - p.1)]
      nlinarith [mul_le_mul_of_nonneg_left hle (le_of_lt hθ₀_pos)]
    let ratios : List ℝ := lines.map (fun l => |l.1.1| / |l.1.2|)
    let α_dir : ℝ := 1 + ratios.foldr max 0
    have hα_ge1 : 1 ≤ α_dir := by dsimp only [α_dir]; linarith [(hFoldrMax ratios).1]
    have hα_pos : 0 < α_dir := by linarith
    have hDirNe : ∀ l ∈ lines, l.1.1 + l.1.2 * α_dir ≠ 0 := by
      intro l hl hZero
      by_cases h2 : l.1.2 = 0
      · rw [h2, zero_mul, add_zero] at hZero
        exact hLinesNe l hl (Prod.ext hZero h2)
      · have h2_pos : 0 < |l.1.2| := abs_pos.mpr h2
        have hmem_rat : |l.1.1| / |l.1.2| ∈ ratios := List.mem_map_of_mem hl
        have hrat_le : |l.1.1| / |l.1.2| ≤ ratios.foldr max 0 := (hFoldrMax ratios).2 _ hmem_rat
        have hrat_lt : |l.1.1| / |l.1.2| < α_dir := by dsimp only [α_dir]; linarith
        have hlt_mul : |l.1.1| < α_dir * |l.1.2| := (div_lt_iff₀ h2_pos).mp hrat_lt
        have heq1 : l.1.1 = -(l.1.2 * α_dir) := by linarith
        have habs_eq : |l.1.1| = α_dir * |l.1.2| := by
          rw [heq1, abs_neg, abs_mul, abs_of_pos hα_pos, mul_comm]
        linarith
    let δ_box : ℝ := min (x_hi - q_int.1) ((y_hi - q_int.2) / α_dir)
    have hδ_box_pos : 0 < δ_box :=
      lt_min (by linarith [hq_int_1.2]) (div_pos (by linarith [hq_int_2.2]) hα_pos)
    let τ : ℝ := (1 / 2) * min δ_box ((ε / 2) / α_dir)
    have hτ_pos : 0 < τ :=
      mul_pos (by norm_num) (lt_min hδ_box_pos (div_pos (by linarith) hα_pos))
    have hτ_lt_box : τ < δ_box := by
      have hle : min δ_box ((ε / 2) / α_dir) ≤ δ_box := min_le_left _ _
      dsimp only [τ]; linarith
    have hτ_lt_eps : τ * α_dir < ε / 2 := by
      have hle : min δ_box ((ε / 2) / α_dir) ≤ (ε / 2) / α_dir := min_le_right _ _
      have hmul : min δ_box ((ε / 2) / α_dir) * α_dir ≤ ε / 2 := (le_div_iff₀ hα_pos).mp hle
      dsimp only [τ]; linarith
    let M : ℕ := lines.length
    let t_of : Fin (M + 1) → ℝ := fun r => τ * ((r.val + 1 : ℝ) / (M + 2 : ℝ))
    let q_of : Fin (M + 1) → ℝ × ℝ := fun r => (q_int.1 + t_of r, q_int.2 + t_of r * α_dir)
    have hex_r : ∃ r : Fin (M + 1), ∀ l ∈ lines, l.1.1 * (q_of r).1 + l.1.2 * (q_of r).2 ≠ l.2 := by
      by_contra hAllBad
      push_neg at hAllBad
      have hBadIdx : ∀ r : Fin (M + 1), ∃ k : Fin M,
          (lines[k.val]'k.isLt).1.1 * (q_of r).1 + (lines[k.val]'k.isLt).1.2 * (q_of r).2 =
            (lines[k.val]'k.isLt).2 := by
        intro r
        obtain ⟨l, hl, hEq⟩ := hAllBad r
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
        exact ⟨⟨k, hk⟩, hEq⟩
      let f_bad : Fin (M + 1) → Fin M := fun r => Classical.choose (hBadIdx r)
      obtain ⟨r₁, r₂, hr_ne, hf_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f_bad (by simp)
      let k := f_bad r₁
      let l := lines[k.val]'k.isLt
      have hEq1 : l.1.1 * (q_of r₁).1 + l.1.2 * (q_of r₁).2 = l.2 :=
        Classical.choose_spec (hBadIdx r₁)
      have hEq2 : l.1.1 * (q_of r₂).1 + l.1.2 * (q_of r₂).2 = l.2 := by
        have hspec := Classical.choose_spec (hBadIdx r₂)
        change (lines[(f_bad r₂).val]'(f_bad r₂).isLt).1.1 * (q_of r₂).1 +
          (lines[(f_bad r₂).val]'(f_bad r₂).isLt).1.2 * (q_of r₂).2 =
          (lines[(f_bad r₂).val]'(f_bad r₂).isLt).2 at hspec
        simpa only [← hf_eq] using hspec
      have hDiff : (t_of r₁ - t_of r₂) * (l.1.1 + l.1.2 * α_dir) = 0 := by
        dsimp only [q_of] at hEq1 hEq2
        linarith
      have ht_eq : t_of r₁ = t_of r₂ := by
        rcases mul_eq_zero.mp hDiff with h1 | h2
        · linarith
        · exact False.elim (hDirNe l (List.getElem_mem k.isLt) h2)
      have hM2_pos : (0 : ℝ) < (M + 2 : ℝ) := by positivity
      have hτ_ne : τ ≠ 0 := ne_of_gt hτ_pos
      have hdiv_eq : ((r₁.val : ℝ) + 1) / (M + 2 : ℝ) = ((r₂.val : ℝ) + 1) / (M + 2 : ℝ) :=
        mul_left_cancel₀ hτ_ne ht_eq
      have hnum_eq : (r₁.val : ℝ) + 1 = (r₂.val : ℝ) + 1 :=
        (div_left_inj' (ne_of_gt hM2_pos)).mp hdiv_eq
      have hval_eq : r₁.val = r₂.val := by exact_mod_cast (by linarith : (r₁.val : ℝ) = (r₂.val : ℝ))
      exact hr_ne (Fin.ext hval_eq)
    obtain ⟨r, hr_avoid⟩ := hex_r
    have ht_pos : 0 < t_of r := by
      dsimp only [t_of]
      exact mul_pos hτ_pos (div_pos (by positivity) (by positivity))
    have ht_le_τ : t_of r ≤ τ := by
      dsimp only [t_of]
      have hdiv_le : ((r.val + 1 : ℝ) / (M + 2 : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hr_lt : r.val < M + 1 := r.isLt
        have hr_le : (r.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hr_lt
        linarith
      nlinarith
    have hδ1 : δ_box ≤ x_hi - q_int.1 := min_le_left _ _
    have hδ2 : δ_box * α_dir ≤ y_hi - q_int.2 :=
      (le_div_iff₀ hα_pos).mp (min_le_right _ _)
    refine ⟨q_of r, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, hr_avoid⟩
    · dsimp only [q_of]; linarith [hq_int_1.1]
    · dsimp only [q_of]; linarith
    · dsimp only [q_of]; nlinarith [hq_int_2.1]
    · dsimp only [q_of]; nlinarith
    · rw [Prod.dist_eq]
      refine max_lt ?_ ?_
      · rw [Real.dist_eq]
        have htri : |(q_of r).1 - p.1| ≤ |(q_of r).1 - q_int.1| + |q_int.1 - p.1| := by
          simpa using abs_add_le ((q_of r).1 - q_int.1) (q_int.1 - p.1)
        have h1 : |(q_of r).1 - q_int.1| = t_of r := by
          dsimp only [q_of]; rw [add_sub_cancel_left, abs_of_pos ht_pos]
        nlinarith
      · rw [Real.dist_eq]
        have htri : |(q_of r).2 - p.2| ≤ |(q_of r).2 - q_int.2| + |q_int.2 - p.2| := by
          simpa using abs_add_le ((q_of r).2 - q_int.2) (q_int.2 - p.2)
        have h2 : |(q_of r).2 - q_int.2| = t_of r * α_dir := by
          dsimp only [q_of]; rw [add_sub_cancel_left, abs_of_pos (mul_pos ht_pos hα_pos)]
        nlinarith

  let mkLin2To3 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ((ℝ × ℝ) →ₗ[ℝ] R3) :=
    fun a0 b0 a1 b1 a2 b2 =>
    { toFun := fun p => BraidClosure.mkR3 (a0 * p.1 + b0 * p.2) (a1 * p.1 + b1 * p.2) (a2 * p.1 + b2 * p.2)
      map_add' := fun p q => by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
      map_smul' := fun r p => by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring }
  let mkAff2To3 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ((ℝ × ℝ) →ᵃ[ℝ] R3) :=
    fun a0 b0 c0 a1 b1 c1 a2 b2 c2 =>
      (mkLin2To3 a0 b0 a1 b1 a2 b2).toAffineMap +
        AffineMap.const ℝ (ℝ × ℝ) (BraidClosure.mkR3 c0 c1 c2)
  have hMkAff2To3 : ∀ (a0 b0 c0 a1 b1 c1 a2 b2 c2 : ℝ) (p : ℝ × ℝ),
      mkAff2To3 a0 b0 c0 a1 b1 c1 a2 b2 c2 p =
        BraidClosure.mkR3 (a0 * p.1 + b0 * p.2 + c0)
                          (a1 * p.1 + b1 * p.2 + c1)
                          (a2 * p.1 + b2 * p.2 + c2) := by
    intro a0 b0 c0 a1 b1 c1 a2 b2 c2 p
    ext i
    fin_cases i <;> simp [mkAff2To3, mkLin2To3, BraidClosure.mkR3]

  
  have hex_pillar1 : ∃ charts : List (List ((ℝ × ℝ) × ℝ) × ((Fin n_W → ℝ) →ᵃ[ℝ] (ℝ × ℝ)) ×
      ((ℝ × ℝ) →ᵃ[ℝ] (Fin n_W → ℝ)) × ((ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ))),
      (∀ D ∈ charts, ∀ q : ℝ × ℝ, D.2.1 (D.2.2.1 q) = q) ∧
      (∀ D ∈ charts, ∀ q : ℝ × ℝ,
        (∀ h ∈ D.1, h.1.1 * q.1 + h.1.2 * q.2 ≤ h.2) →
        wtMerTorusProj (D.2.2.2 q) ∈ wtCutP12 ∧
        g_inv (wtMerTorusProj (D.2.2.2 q)) = D.2.2.1 q) ∧
      (∀ r : ℝ × ℝ, wtMerTorusProj r ∈ wtCutP12 ∧
        ∃ D ∈ charts, ∃ q : ℝ × ℝ,
          (∀ h ∈ D.1, h.1.1 * q.1 + h.1.2 * q.2 ≤ h.2) ∧
          g_inv (wtMerTorusProj r) = D.2.2.1 q) := by
    classical
    have hAddCircleEq : ∀ a b : ℝ,
        (QuotientAddGroup.mk a : AddCircle (1 : ℝ)) = QuotientAddGroup.mk b ↔
          ∃ k : ℤ, b - a = (k : ℝ) := by
      intro a b
      change (QuotientAddGroup.mk a : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)) = QuotientAddGroup.mk b ↔ _
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have hk' : (k : ℝ) * 1 = -a + b := by simpa [zsmul_eq_mul] using hk
        linarith
      · rintro ⟨k, hk⟩
        refine ⟨k, ?_⟩
        simp only [zsmul_eq_mul, mul_one]
        linarith
    have hCutSub : wtCutTmerModel ⊆ wtCutP12 := by
      rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
      exact ⟨x, ⟨hx1, le_of_eq hx2.symm⟩, rfl⟩
    have hSq18Max : ∀ a : ℝ, max (|(sqPerimParam (1 / 8) a).1|) (|(sqPerimParam (1 / 8) a).2|) = 1 / 8 := by
      intro a
      unfold sqPerimParam
      rw [if_neg (by norm_num : ¬ ((1 / 8 : ℝ) ≤ 0))]
      dsimp only
      rw [show (8 : ℝ) * (1 / 8) = 1 by ring,
          show (2 : ℝ) * (1 / 8) = 1 / 4 by ring,
          show (3 : ℝ) * (1 / 8) = 3 / 8 by ring,
          show (4 : ℝ) * (1 / 8) = 1 / 2 by ring,
          show (5 : ℝ) * (1 / 8) = 5 / 8 by ring,
          show (6 : ℝ) * (1 / 8) = 3 / 4 by ring,
          show (-7 : ℝ) * (1 / 8) = -7 / 8 by ring,
          div_one, one_mul]
      set u : ℝ := a - (Int.floor a : ℝ)
      have hu0 : 0 ≤ u := by linarith [Int.floor_le a]
      have hu1 : u < 1 := by linarith [Int.lt_floor_add_one a]
      by_cases h1 : u < 1 / 4
      · rw [if_pos h1]; dsimp only
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
        exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
      · rw [if_neg h1]
        by_cases h2 : u < 1 / 2
        · rw [if_pos h2]; dsimp only
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
          exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
        · rw [if_neg h2]
          by_cases h3 : u < 3 / 4
          · rw [if_pos h3]; dsimp only
            rw [show |(- (1 / 8 : ℝ))| = 1 / 8 by norm_num]
            exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
          · rw [if_neg h3]; dsimp only
            rw [show |(- (1 / 8 : ℝ))| = 1 / 8 by norm_num]
            exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hProjInTmer : ∀ r : ℝ × ℝ, wtMerTorusProj r ∈ wtCutTmerModel := by
      intro r
      let xy := sqPerimParam (1 / 8) r.1
      have hmax : max (|xy.1|) (|xy.2|) = 1 / 8 := hSq18Max r.1
      let k₂ : ℤ := Int.floor (r.2 + 1 / 2)
      let z : ℝ := r.2 - (k₂ : ℝ)
      have hz_lo : -(1 / 2 : ℝ) ≤ z := by
        have hf : (Int.floor (r.2 + 1 / 2) : ℝ) ≤ r.2 + 1 / 2 := Int.floor_le (r.2 + 1 / 2)
        dsimp only [z, k₂]; linarith
      have hz_hi : z ≤ 1 / 2 := by
        have hf : r.2 + 1 / 2 < (Int.floor (r.2 + 1 / 2) : ℝ) + 1 := Int.lt_floor_add_one (r.2 + 1 / 2)
        dsimp only [z, k₂]; linarith
      let x : R3 := BraidClosure.mkR3 xy.1 xy.2 z
      refine ⟨x, ⟨?_, ?_⟩, ?_⟩
      · intro i
        fin_cases i
        · change |x 0| ≤ 1 / 2; rw [(hmk _ _ _).1]
          linarith [le_trans (le_max_left (|xy.1|) (|xy.2|)) (le_of_eq hmax)]
        · change |x 1| ≤ 1 / 2; rw [(hmk _ _ _).2.1]
          linarith [le_trans (le_max_right (|xy.1|) (|xy.2|)) (le_of_eq hmax)]
        · change |x 2| ≤ 1 / 2; rw [(hmk _ _ _).2.2]
          exact abs_le.mpr ⟨hz_lo, hz_hi⟩
      · rw [(hmk _ _ _).1, (hmk _ _ _).2.1]; exact hmax
      · dsimp only [wtMerTorusProj, torus3Proj]
        rw [(hmk xy.1 xy.2 z).1, (hmk xy.1 xy.2 z).2.1, (hmk xy.1 xy.2 z).2.2,
            (hmk xy.1 xy.2 r.2).1, (hmk xy.1 xy.2 r.2).2.1, (hmk xy.1 xy.2 r.2).2.2]
        refine Prod.ext rfl (Prod.ext rfl ?_)
        exact (hAddCircleEq z r.2).mpr ⟨k₂, by dsimp only [z]; ring⟩
    let e_face : Fin 4 → ((ℝ × ℝ) →ᵃ[ℝ] R3) := fun k =>
      match k.val with
      | 0 => mkAff2To3 0 0 (1 / 8) 1 0 0 0 1 0
      | 1 => mkAff2To3 0 0 (-1 / 8) 1 0 0 0 1 0
      | 2 => mkAff2To3 1 0 0 0 0 (1 / 8) 0 1 0
      | _ => mkAff2To3 1 0 0 0 0 (-1 / 8) 0 1 0
    let α_face : Fin 4 → ((ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) := fun k =>
      match k.val with
      | 0 => pcr_mkAff2D 1 0 0 1 (1 / 8) 0
      | 1 => pcr_mkAff2D (-1) 0 0 1 (5 / 8) 0
      | 2 => pcr_mkAff2D (-1) 0 0 1 (3 / 8) 0
      | _ => pcr_mkAff2D 1 0 0 1 (7 / 8) 0
    have hFaceProps : ∀ (k : Fin 4) (q : ℝ × ℝ),
        q.1 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) →
        q.2 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) →
        e_face k q ∈ wtColBox k ∧
        torus3Proj (e_face k q) ∈ wtCutP12 ∧
        wtMerTorusProj (α_face k q) = torus3Proj (e_face k q) := by
      intro k q hq1 hq2
      have hSq18Eval : ∀ s : ℝ,
          sqPerimParam (1 / 8) s =
            let u := s - (Int.floor s : ℝ)
            if u < 1 / 4 then (1 / 8, -(1 / 8) + u)
            else if u < 1 / 2 then (3 / 8 - u, 1 / 8)
            else if u < 3 / 4 then (-(1 / 8), 5 / 8 - u)
            else (-7 / 8 + u, -(1 / 8)) := by
        intro s
        unfold sqPerimParam
        rw [if_neg (by norm_num : ¬ ((1 / 8 : ℝ) ≤ 0))]
        dsimp only
        rw [show (8 : ℝ) * (1 / 8) = 1 by ring,
            show (2 : ℝ) * (1 / 8) = 1 / 4 by ring,
            show (3 : ℝ) * (1 / 8) = 3 / 8 by ring,
            show (4 : ℝ) * (1 / 8) = 1 / 2 by ring,
            show (5 : ℝ) * (1 / 8) = 5 / 8 by ring,
            show (6 : ℝ) * (1 / 8) = 3 / 4 by ring,
            show (-7 : ℝ) * (1 / 8) = -7 / 8 by ring,
            div_one, one_mul]
      have hCubeMem : ∀ a b c : ℝ, |a| ≤ 1 / 2 → |b| ≤ 1 / 2 → |c| ≤ 1 / 2 →
          BraidClosure.mkR3 a b c ∈ closedCube3 (1 / 2) := by
        intro a b c ha hb hc i
        fin_cases i
        · simpa [BraidClosure.mkR3] using ha
        · simpa [BraidClosure.mkR3] using hb
        · simpa [BraidClosure.mkR3] using hc
      have hq1_abs : |q.1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hq1.1], by linarith [hq1.2]⟩
      have hq2_abs : |q.2| ≤ 1 / 2 := abs_le.mpr ⟨hq2.1, hq2.2⟩
      rcases k with ⟨_ | _ | _ | _ | k_bad, hk⟩
      · have he : e_face ⟨0, hk⟩ q = BraidClosure.mkR3 (1 / 8) q.1 q.2 := by
          change mkAff2To3 0 0 (1 / 8) 1 0 0 0 1 0 q = _
          rw [hMkAff2To3]; congr 1 <;> ring
        have hα : α_face ⟨0, hk⟩ q = (q.1 + 1 / 8, q.2) := by
          change pcr_mkAff2D 1 0 0 1 (1 / 8) 0 q = _
          dsimp [pcr_mkAff2D, pcr_mkLin2D]; ext <;> dsimp <;> ring
        refine ⟨?_, ?_, ?_⟩
        · rw [he]; intro i; change _ ≤ _ ∧ _ ≤ _
          fin_cases i <;> dsimp [wtColBox, BraidClosure.mkR3] <;>
            exact ⟨by linarith [hq1.1, hq2.1], by linarith [hq1.2, hq2.2]⟩
        · refine ⟨e_face ⟨0, hk⟩ q, ⟨?_, ?_⟩, rfl⟩
          · rw [he]; exact hCubeMem _ _ _ (by norm_num) hq1_abs hq2_abs
          · rw [he, (hmk _ _ _).1, (hmk _ _ _).2.1]
            exact le_trans (by norm_num) (le_max_left (|(1 / 8 : ℝ)|) (|q.1|))
        · dsimp only [wtMerTorusProj]; rw [hα, he]; dsimp only
          have hfl : Int.floor (q.1 + 1 / 8) = 0 :=
            Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hq1.1], by norm_num; linarith [hq1.2]⟩
          rw [hSq18Eval, hfl]; dsimp only
          rcases lt_or_eq_of_le hq1.2 with hlt | heq
          · rw [if_pos (by norm_num; linarith : q.1 + 1 / 8 - ((0 : ℤ) : ℝ) < 1 / 4)]
            congr 1; ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
          · rw [heq]; norm_num
      · have he : e_face ⟨1, hk⟩ q = BraidClosure.mkR3 (-1 / 8) q.1 q.2 := by
          change mkAff2To3 0 0 (-1 / 8) 1 0 0 0 1 0 q = _
          rw [hMkAff2To3]; congr 1 <;> ring
        have hα : α_face ⟨1, hk⟩ q = (-q.1 + 5 / 8, q.2) := by
          change pcr_mkAff2D (-1) 0 0 1 (5 / 8) 0 q = _
          dsimp [pcr_mkAff2D, pcr_mkLin2D]; ext <;> dsimp <;> ring
        refine ⟨?_, ?_, ?_⟩
        · rw [he]; intro i; change _ ≤ _ ∧ _ ≤ _
          fin_cases i <;> dsimp [wtColBox, BraidClosure.mkR3] <;>
            exact ⟨by linarith [hq1.1, hq2.1], by linarith [hq1.2, hq2.2]⟩
        · refine ⟨e_face ⟨1, hk⟩ q, ⟨?_, ?_⟩, rfl⟩
          · rw [he]; exact hCubeMem _ _ _ (by norm_num) hq1_abs hq2_abs
          · rw [he, (hmk _ _ _).1, (hmk _ _ _).2.1]
            exact le_trans (by norm_num) (le_max_left (|(-1 / 8 : ℝ)|) (|q.1|))
        · dsimp only [wtMerTorusProj]; rw [hα, he]; dsimp only
          have hfl : Int.floor (-q.1 + 5 / 8) = 0 :=
            Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hq1.2], by norm_num; linarith [hq1.1]⟩
          rw [hSq18Eval, hfl]; dsimp only
          rcases lt_or_eq_of_le hq1.1 with hlt | heq
          · rw [if_neg (by norm_num; linarith [hq1.2]),
                if_neg (by norm_num; linarith [hq1.2]),
                if_pos (by norm_num; linarith)]
            congr 1; ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
          · rw [← heq]; norm_num
      · have he : e_face ⟨2, hk⟩ q = BraidClosure.mkR3 q.1 (1 / 8) q.2 := by
          change mkAff2To3 1 0 0 0 0 (1 / 8) 0 1 0 q = _
          rw [hMkAff2To3]; congr 1 <;> ring
        have hα : α_face ⟨2, hk⟩ q = (-q.1 + 3 / 8, q.2) := by
          change pcr_mkAff2D (-1) 0 0 1 (3 / 8) 0 q = _
          dsimp [pcr_mkAff2D, pcr_mkLin2D]; ext <;> dsimp <;> ring
        refine ⟨?_, ?_, ?_⟩
        · rw [he]; intro i; change _ ≤ _ ∧ _ ≤ _
          fin_cases i <;> dsimp [wtColBox, BraidClosure.mkR3] <;>
            exact ⟨by linarith [hq1.1, hq2.1], by linarith [hq1.2, hq2.2]⟩
        · refine ⟨e_face ⟨2, hk⟩ q, ⟨?_, ?_⟩, rfl⟩
          · rw [he]; exact hCubeMem _ _ _ hq1_abs (by norm_num) hq2_abs
          · rw [he, (hmk _ _ _).1, (hmk _ _ _).2.1]
            exact le_trans (by norm_num) (le_max_right (|q.1|) (|(1 / 8 : ℝ)|))
        · dsimp only [wtMerTorusProj]; rw [hα, he]; dsimp only
          have hfl : Int.floor (-q.1 + 3 / 8) = 0 :=
            Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hq1.2], by norm_num; linarith [hq1.1]⟩
          rw [hSq18Eval, hfl]; dsimp only
          rcases lt_or_eq_of_le hq1.1 with hlt | heq
          · rw [if_neg (by norm_num; linarith [hq1.2]),
                if_pos (by norm_num; linarith)]
            congr 1; ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
          · rw [← heq]; norm_num
      · have he : e_face ⟨3, hk⟩ q = BraidClosure.mkR3 q.1 (-1 / 8) q.2 := by
          change mkAff2To3 1 0 0 0 0 (-1 / 8) 0 1 0 q = _
          rw [hMkAff2To3]; congr 1 <;> ring
        have hα : α_face ⟨3, hk⟩ q = (q.1 + 7 / 8, q.2) := by
          change pcr_mkAff2D 1 0 0 1 (7 / 8) 0 q = _
          dsimp [pcr_mkAff2D, pcr_mkLin2D]; ext <;> dsimp <;> ring
        refine ⟨?_, ?_, ?_⟩
        · rw [he]; intro i; change _ ≤ _ ∧ _ ≤ _
          fin_cases i <;> dsimp [wtColBox, BraidClosure.mkR3] <;>
            exact ⟨by linarith [hq1.1, hq2.1], by linarith [hq1.2, hq2.2]⟩
        · refine ⟨e_face ⟨3, hk⟩ q, ⟨?_, ?_⟩, rfl⟩
          · rw [he]; exact hCubeMem _ _ _ hq1_abs (by norm_num) hq2_abs
          · rw [he, (hmk _ _ _).1, (hmk _ _ _).2.1]
            exact le_trans (by norm_num) (le_max_right (|q.1|) (|(-1 / 8 : ℝ)|))
        · dsimp only [wtMerTorusProj]; rw [hα, he]; dsimp only
          rcases lt_or_eq_of_le hq1.2 with hlt | heq
          · have hfl : Int.floor (q.1 + 7 / 8) = 0 :=
              Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hq1.1], by norm_num; linarith⟩
            rw [hSq18Eval, hfl]; dsimp only
            rw [if_neg (by norm_num; linarith [hq1.1]),
                if_neg (by norm_num; linarith [hq1.1]),
                if_neg (by norm_num; linarith [hq1.1])]
            congr 1; ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
          · rw [heq, hSq18Eval]; norm_num
      · omega
    let R_half : Bool → Set (ℝ × ℝ) := fun b_top =>
      Set.Icc (-(1 / 8 : ℝ)) (1 / 8) ×ˢ
        (if b_top then Set.Icc (0 : ℝ) (1 / 2) else Set.Icc (-(1 / 2 : ℝ)) 0)
    have hR_half_sub : ∀ (b_top : Bool) (q : ℝ × ℝ),
        q ∈ R_half b_top → q.1 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) ∧ q.2 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
      intro b_top q hq
      cases b_top
      · exact ⟨hq.1, ⟨hq.2.1, by linarith [hq.2.2]⟩⟩
      · exact ⟨hq.1, ⟨by linarith [hq.2.1], hq.2.2⟩⟩
    have hTmerCover : ∀ w ∈ wtCutTmerModel,
        ∃ (k : Fin 4) (b_top : Bool) (q : ℝ × ℝ), q ∈ R_half b_top ∧ torus3Proj (e_face k q) = w := by
      rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
      have hx0_le : |x 0| ≤ 1 / 8 := le_trans (le_max_left _ _) (le_of_eq hx2)
      have hx1_le : |x 1| ≤ 1 / 8 := le_trans (le_max_right _ _) (le_of_eq hx2)
      have hx2_le : |x 2| ≤ 1 / 2 := hx1 2
      let b_top : Bool := decide (0 ≤ x 2)
      have hz_mem : x 2 ∈ (if b_top then Set.Icc (0 : ℝ) (1 / 2) else Set.Icc (-(1 / 2 : ℝ)) 0) := by
        rcases abs_le.mp hx2_le with ⟨hz_lo, hz_hi⟩
        by_cases h0 : 0 ≤ x 2
        · have hb : b_top = true := decide_eq_true h0
          simp only [hb, ↓reduceIte]; exact ⟨h0, hz_hi⟩
        · have hb : b_top = false := decide_eq_false h0
          simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact ⟨hz_lo, le_of_not_ge h0⟩
      rcases max_choice (|x 0|) (|x 1|) with hmax0 | hmax1
      · rw [hmax0] at hx2
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 8) |>.mp hx2 with hp | hn
        · refine ⟨0, b_top, (x 1, x 2), ⟨abs_le.mp hx1_le, hz_mem⟩, ?_⟩
          congr 1; ext i; fin_cases i <;> simp [e_face, hMkAff2To3, BraidClosure.mkR3, hp]
        · refine ⟨1, b_top, (x 1, x 2), ⟨abs_le.mp hx1_le, hz_mem⟩, ?_⟩
          congr 1; ext i; fin_cases i <;> simp [e_face, hMkAff2To3, BraidClosure.mkR3, hn] <;> norm_num
      · rw [hmax1] at hx2
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 8) |>.mp hx2 with hp | hn
        · refine ⟨2, b_top, (x 0, x 2), ⟨abs_le.mp hx0_le, hz_mem⟩, ?_⟩
          congr 1; ext i; fin_cases i <;> simp [e_face, hMkAff2To3, BraidClosure.mkR3, hp]
        · refine ⟨3, b_top, (x 0, x 2), ⟨abs_le.mp hx0_le, hz_mem⟩, ?_⟩
          congr 1; ext i; fin_cases i <;> simp [e_face, hMkAff2To3, BraidClosure.mkR3, hn] <;> norm_num
    have hInjOnHalf : ∀ (k : Fin 4) (b_top : Bool),
        Set.InjOn (fun q => g_inv (torus3Proj (e_face k q))) (R_half b_top) := by
      intro k b_top q₁ hq₁ q₂ hq₂ hEq
      have hb₁ := hR_half_sub b_top q₁ hq₁
      have hb₂ := hR_half_sub b_top q₂ hq₂
      have ht₁ : torus3Proj (e_face k q₁) ∈ wtCutP12 := (hFaceProps k q₁ hb₁.1 hb₁.2).2.1
      have ht₂ : torus3Proj (e_face k q₂) ∈ wtCutP12 := (hFaceProps k q₂ hb₂.1 hb₂.2).2.1
      have hProjEq : torus3Proj (e_face k q₁) = torus3Proj (e_face k q₂) := hInj_ginv ht₁ ht₂ hEq
      rcases hb₁.1 with ⟨hq1_lo, hq1_hi⟩
      rcases hb₂.1 with ⟨hq2_lo, hq2_hi⟩
      have hDiff1 : |q₂.1 - q₁.1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hDiff2 : |q₂.2 - q₁.2| < 1 := by
        cases b_top
        · have h1 : -(1 / 2 : ℝ) ≤ q₁.2 ∧ q₁.2 ≤ 0 := hq₁.2
          have h2 : -(1 / 2 : ℝ) ≤ q₂.2 ∧ q₂.2 ≤ 0 := hq₂.2
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
        · have h1 : (0 : ℝ) ≤ q₁.2 ∧ q₁.2 ≤ 1 / 2 := hq₁.2
          have h2 : (0 : ℝ) ≤ q₂.2 ∧ q₂.2 ≤ 1 / 2 := hq₂.2
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have hZeroInt : ∀ {d : ℝ}, |d| < 1 → (∃ m : ℤ, d = (m : ℝ)) → d = 0 := by
        rintro d hd ⟨m, rfl⟩
        rcases abs_lt.mp hd with ⟨hlo, hhi⟩
        have hm1 : (-1 : ℤ) < m := by exact_mod_cast hlo
        have hm2 : m < (1 : ℤ) := by exact_mod_cast hhi
        have hm0 : m = 0 := by omega
        simp [hm0]
      have h0 : QuotientAddGroup.mk (e_face k q₁ 0) = (QuotientAddGroup.mk (e_face k q₂ 0) : AddCircle (1 : ℝ)) :=
        congrArg Prod.fst hProjEq
      have h1 : QuotientAddGroup.mk (e_face k q₁ 1) = (QuotientAddGroup.mk (e_face k q₂ 1) : AddCircle (1 : ℝ)) :=
        congrArg (Prod.fst ∘ Prod.snd) hProjEq
      have h2 : QuotientAddGroup.mk (e_face k q₁ 2) = (QuotientAddGroup.mk (e_face k q₂ 2) : AddCircle (1 : ℝ)) :=
        congrArg (Prod.snd ∘ Prod.snd) hProjEq
      have hm0 := (hAddCircleEq _ _).mp h0
      have hm1 := (hAddCircleEq _ _).mp h1
      have hm2 := (hAddCircleEq _ _).mp h2
      rcases k with ⟨_ | _ | _ | _ | k_bad, hk⟩
      · change ∃ m : ℤ, (mkAff2To3 0 0 (1 / 8) 1 0 0 0 1 0 q₂) 1 - (mkAff2To3 0 0 (1 / 8) 1 0 0 0 1 0 q₁) 1 = m at hm1
        change ∃ m : ℤ, (mkAff2To3 0 0 (1 / 8) 1 0 0 0 1 0 q₂) 2 - (mkAff2To3 0 0 (1 / 8) 1 0 0 0 1 0 q₁) 2 = m at hm2
        rw [hMkAff2To3, hMkAff2To3, (hmk _ _ _).2.1, (hmk _ _ _).2.1] at hm1
        rw [hMkAff2To3, hMkAff2To3, (hmk _ _ _).2.2, (hmk _ _ _).2.2] at hm2
        have hd1 : q₂.1 - q₁.1 = 0 := hZeroInt hDiff1 (by obtain ⟨m, hm⟩ := hm1; exact ⟨m, by linarith⟩)
        have hd2 : q₂.2 - q₁.2 = 0 := hZeroInt hDiff2 (by obtain ⟨m, hm⟩ := hm2; exact ⟨m, by linarith⟩)
        exact Prod.ext (by linarith) (by linarith)
      · change ∃ m : ℤ, (mkAff2To3 0 0 (-1 / 8) 1 0 0 0 1 0 q₂) 1 - (mkAff2To3 0 0 (-1 / 8) 1 0 0 0 1 0 q₁) 1 = m at hm1
        change ∃ m : ℤ, (mkAff2To3 0 0 (-1 / 8) 1 0 0 0 1 0 q₂) 2 - (mkAff2To3 0 0 (-1 / 8) 1 0 0 0 1 0 q₁) 2 = m at hm2
        rw [hMkAff2To3, hMkAff2To3, (hmk _ _ _).2.1, (hmk _ _ _).2.1] at hm1
        rw [hMkAff2To3, hMkAff2To3, (hmk _ _ _).2.2, (hmk _ _ _).2.2] at hm2
        have hd1 : q₂.1 - q₁.1 = 0 := hZeroInt hDiff1 (by obtain ⟨m, hm⟩ := hm1; exact ⟨m, by linarith⟩)
        have hd2 : q₂.2 - q₁.2 = 0 := hZeroInt hDiff2 (by obtain ⟨m, hm⟩ := hm2; exact ⟨m, by linarith⟩)
        exact Prod.ext (by linarith) (by linarith)
      · change ∃ m : ℤ, (mkAff2To3 1 0 0 0 0 (1 / 8) 0 1 0 q₂) 0 - (mkAff2To3 1 0 0 0 0 (1 / 8) 0 1 0 q₁) 0 = m at hm0
        change ∃ m : ℤ, (mkAff2To3 1 0 0 0 0 (1 / 8) 0 1 0 q₂) 2 - (mkAff2To3 1 0 0 0 0 (1 / 8) 0 1 0 q₁) 2 = m at hm2
        rw [hMkAff2To3, hMkAff2To3, (hmk _ _ _).1, (hmk _ _ _).1] at hm0
        rw [hMkAff2To3, hMkAff2To3, (hmk _ _ _).2.2, (hmk _ _ _).2.2] at hm2
        have hd1 : q₂.1 - q₁.1 = 0 := hZeroInt hDiff1 (by obtain ⟨m, hm⟩ := hm0; exact ⟨m, by linarith⟩)
        have hd2 : q₂.2 - q₁.2 = 0 := hZeroInt hDiff2 (by obtain ⟨m, hm⟩ := hm2; exact ⟨m, by linarith⟩)
        exact Prod.ext (by linarith) (by linarith)
      · change ∃ m : ℤ, (mkAff2To3 1 0 0 0 0 (-1 / 8) 0 1 0 q₂) 0 - (mkAff2To3 1 0 0 0 0 (-1 / 8) 0 1 0 q₁) 0 = m at hm0
        change ∃ m : ℤ, (mkAff2To3 1 0 0 0 0 (-1 / 8) 0 1 0 q₂) 2 - (mkAff2To3 1 0 0 0 0 (-1 / 8) 0 1 0 q₁) 2 = m at hm2
        rw [hMkAff2To3, hMkAff2To3, (hmk _ _ _).1, (hmk _ _ _).1] at hm0
        rw [hMkAff2To3, hMkAff2To3, (hmk _ _ _).2.2, (hmk _ _ _).2.2] at hm2
        have hd1 : q₂.1 - q₁.1 = 0 := hZeroInt hDiff1 (by obtain ⟨m, hm⟩ := hm0; exact ⟨m, by linarith⟩)
        have hd2 : q₂.2 - q₁.2 = 0 := hZeroInt hDiff2 (by obtain ⟨m, hm⟩ := hm2; exact ⟨m, by linarith⟩)
        exact Prod.ext (by linarith) (by linarith)
      · omega
    let cells_col : Fin 4 → List PolyCell3 := fun k => Classical.choose (hPA_col k).2
    have hPart_col : ∀ k : Fin 4, IsPolyCellPartition (wtColBox k) (cells_col k) :=
      fun k => (Classical.choose_spec (hPA_col k).2).1
    have hAff_col : ∀ (k : Fin 4), ∀ C ∈ cells_col k,
        ∃ A : R3 →ᵃ[ℝ] (Fin n_W → ℝ), Set.EqOn (g_inv ∘ torus3Proj) A (polyCellSet C) :=
      fun k => (Classical.choose_spec (hPA_col k).2).2
    let A_col : Fin 4 → PolyCell3 → (R3 →ᵃ[ℝ] (Fin n_W → ℝ)) := fun k C =>
      if hC : C ∈ cells_col k then Classical.choose (hAff_col k C hC)
      else AffineMap.const ℝ R3 0
    have hA_col_eq : ∀ (k : Fin 4), ∀ C ∈ cells_col k,
        Set.EqOn (g_inv ∘ torus3Proj) (A_col k C) (polyCellSet C) := by
      intro k C hC
      dsimp only [A_col]; rw [dif_pos hC]
      exact Classical.choose_spec (hAff_col k C hC)
    let polySet2D : List ((ℝ × ℝ) × ℝ) → Set (ℝ × ℝ) := fun H =>
      {q : ℝ × ℝ | ∀ l ∈ H, l.1.1 * q.1 + l.1.2 * q.2 ≤ l.2}
    let H_rect : Bool → List ((ℝ × ℝ) × ℝ) := fun b_top =>
      [((1, 0), 1 / 8), ((-1, 0), 1 / 8)] ++
        (if b_top then [((0, 1), 1 / 2), ((0, -1), 0)] else [((0, 1), 0), ((0, -1), 1 / 2)])
    let H_chart : Fin 4 → Bool → PolyCell3 → List ((ℝ × ℝ) × ℝ) := fun k b_top C =>
      H_rect b_top ++
        C.map (fun h => pullAff2D ((innerSL ℝ h.1).toLinearMap.toAffineMap.comp (e_face k)) h.2)
    have hPolySetChart : ∀ (k : Fin 4) (b_top : Bool) (C : PolyCell3) (q : ℝ × ℝ),
        q ∈ polySet2D (H_chart k b_top C) ↔ q ∈ R_half b_top ∧ e_face k q ∈ polyCellSet C := by
      intro k b_top C q
      dsimp only [polySet2D, H_chart]
      simp only [List.mem_append, List.mem_map]
      have hRectIff : (∀ l ∈ H_rect b_top, l.1.1 * q.1 + l.1.2 * q.2 ≤ l.2) ↔ q ∈ R_half b_top := by
        cases b_top
        · dsimp only [H_rect, R_half]
          simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_prod, Set.mem_Icc]
          constructor
          · intro h
            exact ⟨⟨by linarith [h ((-1, 0), 1 / 8) (by simp)],
                    by linarith [h ((1, 0), 1 / 8) (by simp)]⟩,
                   ⟨by linarith [h ((0, -1), 1 / 2) (by simp)],
                    by linarith [h ((0, 1), 0) (by simp)]⟩⟩
          · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ l hl
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with (rfl | rfl) | (rfl | rfl) <;> dsimp <;> linarith
        · dsimp only [H_rect, R_half]
          simp only [↓reduceIte, Set.mem_prod, Set.mem_Icc]
          constructor
          · intro h
            exact ⟨⟨by linarith [h ((-1, 0), 1 / 8) (by simp)],
                    by linarith [h ((1, 0), 1 / 8) (by simp)]⟩,
                   ⟨by linarith [h ((0, -1), 0) (by simp)],
                    by linarith [h ((0, 1), 1 / 2) (by simp)]⟩⟩
          · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ l hl
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with (rfl | rfl) | (rfl | rfl) <;> dsimp <;> linarith
      constructor
      · intro hAll
        refine ⟨hRectIff.mp (fun l hl => hAll l (Or.inl hl)), fun p hp => ?_⟩
        have hIn := hAll _ (Or.inr ⟨p, hp, rfl⟩)
        exact ((hPullAff2D ((innerSL ℝ p.1).toLinearMap.toAffineMap.comp (e_face k)) p.2 q).1).mp hIn
      · rintro ⟨hqR, hqC⟩ l (hl | ⟨p, hp, rfl⟩)
        · exact hRectIff.mpr hqR l hl
        · exact ((hPullAff2D ((innerSL ℝ p.1).toLinearMap.toAffineMap.comp (e_face k)) p.2 q).1).mpr (hqC p hp)
    have hPolyClosedConv : ∀ H : List ((ℝ × ℝ) × ℝ),
        IsClosed (polySet2D H) ∧ Convex ℝ (polySet2D H) := by
      intro H
      refine ⟨?_, ?_⟩
      · induction H with
        | nil =>
          have : polySet2D [] = Set.univ := by ext q; simp [polySet2D]
          rw [this]; exact isClosed_univ
        | cons l ls ih =>
          have : polySet2D (l :: ls) =
              {q : ℝ × ℝ | l.1.1 * q.1 + l.1.2 * q.2 ≤ l.2} ∩ polySet2D ls := by
            ext q; simp only [polySet2D, List.mem_cons, Set.mem_setOf_eq, Set.mem_inter_iff, forall_eq_or_imp]
          rw [this]
          exact (isClosed_le ((continuous_const.mul continuous_fst).add
            (continuous_const.mul continuous_snd)) continuous_const).inter ih
      · intro x hx y hy a b ha hb hab l hl
        dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        calc l.1.1 * (a * x.1 + b * y.1) + l.1.2 * (a * x.2 + b * y.2)
            = a * (l.1.1 * x.1 + l.1.2 * x.2) + b * (l.1.1 * y.1 + l.1.2 * y.2) := by ring
          _ ≤ a * l.2 + b * l.2 :=
              add_le_add (mul_le_mul_of_nonneg_left (hx l hl) ha)
                (mul_le_mul_of_nonneg_left (hy l hl) hb)
          _ = (a + b) * l.2 := by ring
          _ = l.2 := by rw [hab, one_mul]
    let HasNonCollinearTriple : Set (ℝ × ℝ) → Prop := fun Q =>
      ∃ q₀ ∈ Q, ∃ q₁ ∈ Q, ∃ q₂ ∈ Q, det2D (q₁ - q₀) (q₂ - q₀) ≠ 0
    have hCollinearLine : ∀ Q : Set (ℝ × ℝ), ¬ HasNonCollinearTriple Q →
        ∃ l : (ℝ × ℝ) × ℝ, l.1 ≠ (0, 0) ∧ ∀ q ∈ Q, l.1.1 * q.1 + l.1.2 * q.2 = l.2 := by
      intro Q hNot
      by_cases hNe : Q.Nonempty
      · obtain ⟨q₀, hq₀⟩ := hNe
        by_cases hTwo : ∃ q₁ ∈ Q, q₁ ≠ q₀
        · obtain ⟨q₁, hq₁, hne10⟩ := hTwo
          let v : ℝ × ℝ := q₁ - q₀
          have hv_ne : v ≠ (0, 0) := by
            intro hv0
            exact hne10 (Prod.ext (by have := congrArg Prod.fst hv0; dsimp [v] at this; linarith)
                                  (by have := congrArg Prod.snd hv0; dsimp [v] at this; linarith))
          refine ⟨((-v.2, v.1), -v.2 * q₀.1 + v.1 * q₀.2), ?_, fun q hq => ?_⟩
          · intro h0
            exact hv_ne (Prod.ext (by have := congrArg Prod.snd h0; dsimp at this; linarith)
                                  (by have := congrArg Prod.fst h0; dsimp at this; linarith))
          · have hdet0 : det2D (q₁ - q₀) (q - q₀) = 0 := by
              by_contra hne
              exact hNot ⟨q₀, hq₀, q₁, hq₁, q, hq, hne⟩
            dsimp only [v, det2D, Prod.fst_sub, Prod.snd_sub] at hdet0 ⊢
            linarith
        · push_neg at hTwo
          refine ⟨((1, 0), q₀.1), by simp, fun q hq => ?_⟩
          rw [hTwo q hq]; ring
      · rw [Set.not_nonempty_iff_eq_empty] at hNe
        refine ⟨((1, 0), 0), by simp, fun q hq => ?_⟩
        rw [hNe] at hq; exact False.elim hq
    let goodCells : Fin 4 → Bool → List PolyCell3 := fun k b_top =>
      (cells_col k).filter (fun C =>
        @decide (HasNonCollinearTriple (polySet2D (H_chart k b_top C))) (Classical.propDecidable _))
    have hGoodCover : ∀ (k : Fin 4) (b_top : Bool) (q : ℝ × ℝ),
        q ∈ R_half b_top → ∃ C ∈ goodCells k b_top, q ∈ polySet2D (H_chart k b_top C) := by
      intro k b_top q hq
      let S_good : Set (ℝ × ℝ) := ⋃ C ∈ goodCells k b_top, polySet2D (H_chart k b_top C)
      have hCl_good : IsClosed S_good :=
        (goodCells k b_top).finite_toSet.isClosed_biUnion (fun C _ => (hPolyClosedConv _).1)
      suffices hIn : q ∈ S_good by
        rcases Set.mem_iUnion₂.mp hIn with ⟨C, hC, hqC⟩
        exact ⟨C, hC, hqC⟩
      rw [← hCl_good.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      let badCells : List PolyCell3 := (cells_col k).filter (fun C =>
        !(@decide (HasNonCollinearTriple (polySet2D (H_chart k b_top C))) (Classical.propDecidable _)))
      have hBadLineEx : ∀ C : PolyCell3,
          ¬ HasNonCollinearTriple (polySet2D (H_chart k b_top C)) →
          ∃ l : (ℝ × ℝ) × ℝ, l.1 ≠ (0, 0) ∧
            ∀ p ∈ polySet2D (H_chart k b_top C), l.1.1 * p.1 + l.1.2 * p.2 = l.2 :=
        fun C hN => hCollinearLine _ hN
      let lineOfBad : {C // C ∈ badCells} → (ℝ × ℝ) × ℝ := fun ⟨C, hC⟩ =>
        have hN : ¬ HasNonCollinearTriple (polySet2D (H_chart k b_top C)) := by
          simpa [badCells] using (List.mem_filter.mp hC).2
        Classical.choose (hBadLineEx C hN)
      let badLines : List ((ℝ × ℝ) × ℝ) := badCells.attach.map lineOfBad
      have hBadLinesNe : ∀ l ∈ badLines, l.1 ≠ (0, 0) := by
        intro l hl
        rcases List.mem_map.mp hl with ⟨⟨C, hC⟩, _, rfl⟩
        have hN : ¬ HasNonCollinearTriple (polySet2D (H_chart k b_top C)) := by
          simpa [badCells] using (List.mem_filter.mp hC).2
        exact (Classical.choose_spec (hBadLineEx C hN)).1
      let y_lo : ℝ := if b_top then 0 else -(1 / 2)
      let y_hi : ℝ := if b_top then 1 / 2 else 0
      have hy_lt : y_lo < y_hi := by cases b_top <;> dsimp [y_lo, y_hi] <;> norm_num
      have hq_box : q ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) ×ˢ Set.Icc y_lo y_hi := by
        cases b_top <;> simpa [R_half, y_lo, y_hi] using hq
      obtain ⟨q', hq'_open, hdist', hAvoid'⟩ :=
        hAvoid2D (-(1 / 8)) (1 / 8) y_lo y_hi badLines (by norm_num) hy_lt hBadLinesNe q hq_box ε hε
      have hq'_R : q' ∈ R_half b_top := by
        cases b_top <;> dsimp [R_half, y_lo, y_hi] at hq'_open ⊢ <;>
          exact ⟨⟨le_of_lt hq'_open.1.1, le_of_lt hq'_open.1.2⟩,
                 ⟨le_of_lt hq'_open.2.1, le_of_lt hq'_open.2.2⟩⟩
      have hb' := hR_half_sub b_top q' hq'_R
      have he_in_box : e_face k q' ∈ wtColBox k := (hFaceProps k q' hb'.1 hb'.2).1
      rw [(hPart_col k).2.2] at he_in_box
      rcases he_in_box with ⟨C, hC_mem, he_C⟩
      have hq'_poly : q' ∈ polySet2D (H_chart k b_top C) :=
        (hPolySetChart k b_top C q').mpr ⟨hq'_R, he_C⟩
      refine ⟨q', ?_, by rwa [dist_comm]⟩
      refine Set.mem_iUnion₂.mpr ⟨C, ?_, hq'_poly⟩
      simp only [goodCells, List.mem_filter, hC_mem, true_and]
      by_contra hNotGood
      have hDecFalse : @decide (HasNonCollinearTriple (polySet2D (H_chart k b_top C)))
          (Classical.propDecidable _) = false := by
        cases h : @decide (HasNonCollinearTriple (polySet2D (H_chart k b_top C))) (Classical.propDecidable _)
        · rfl
        · exact False.elim (hNotGood h)
      have hC_bad : C ∈ badCells := by simp [badCells, hC_mem, hDecFalse]
      have hN : ¬ HasNonCollinearTriple (polySet2D (H_chart k b_top C)) := by
        simpa [hDecFalse] using of_decide_eq_false hDecFalse
      have hl_mem : lineOfBad ⟨C, hC_bad⟩ ∈ badLines :=
        List.mem_map.mpr ⟨⟨C, hC_bad⟩, List.mem_attach _ _, rfl⟩
      have hl_eq : (lineOfBad ⟨C, hC_bad⟩).1.1 * q'.1 + (lineOfBad ⟨C, hC_bad⟩).1.2 * q'.2 =
          (lineOfBad ⟨C, hC_bad⟩).2 :=
        (Classical.choose_spec (hBadLineEx C hN)).2 q' hq'_poly
      exact hAvoid' _ hl_mem hl_eq
    let mkChart : Fin 4 → Bool → PolyCell3 →
        List ((ℝ × ℝ) × ℝ) × ((Fin n_W → ℝ) →ᵃ[ℝ] (ℝ × ℝ)) ×
          ((ℝ × ℝ) →ᵃ[ℝ] (Fin n_W → ℝ)) × ((ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) :=
      fun k b_top C =>
        let B_fwd : (ℝ × ℝ) →ᵃ[ℝ] (Fin n_W → ℝ) := (A_col k C).comp (e_face k)
        let L_inv : (Fin n_W → ℝ) →ₗ[ℝ] (ℝ × ℝ) := B_fwd.linear.leftInverse
        let B_inv : (Fin n_W → ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
          L_inv.toAffineMap + AffineMap.const ℝ (Fin n_W → ℝ) (- L_inv (B_fwd (0, 0)))
        (H_chart k b_top C, B_inv, B_fwd, α_face k)
    let charts := (List.finRange 4).flatMap (fun k =>
      ([false, true] : List Bool).flatMap (fun b_top =>
        (goodCells k b_top).map (mkChart k b_top)))
    have hChartKer : ∀ (k : Fin 4) (b_top : Bool), ∀ C ∈ goodCells k b_top,
        ((A_col k C).comp (e_face k)).linear.ker = ⊥ := by
      intro k b_top C hC_good
      rcases List.mem_filter.mp hC_good with ⟨hC_mem, hDec⟩
      have hTri : HasNonCollinearTriple (polySet2D (H_chart k b_top C)) := of_decide_eq_true hDec
      obtain ⟨q₀, hq₀, q₁, hq₁, q₂, hq₂, hDetNe⟩ := hTri
      let Q := polySet2D (H_chart k b_top C)
      let B_fwd := (A_col k C).comp (e_face k)
      have hQ_conv : Convex ℝ Q := (hPolyClosedConv _).2
      have hInj_Bfwd : Set.InjOn B_fwd Q := by
        intro p₁ hp₁ p₂ hp₂ hBeq
        have hp₁' := (hPolySetChart k b_top C p₁).mp hp₁
        have hp₂' := (hPolySetChart k b_top C p₂).mp hp₂
        have heq1 : g_inv (torus3Proj (e_face k p₁)) = B_fwd p₁ := hA_col_eq k C hC_mem hp₁'.2
        have heq2 : g_inv (torus3Proj (e_face k p₂)) = B_fwd p₂ := hA_col_eq k C hC_mem hp₂'.2
        exact hInjOnHalf k b_top hp₁'.1 hp₂'.1 (heq1.trans (hBeq.trans heq2.symm))
      rw [LinearMap.ker_eq_bot]
      intro v₁ v₂ hLinEq
      let v : ℝ × ℝ := v₁ - v₂
      have hv_zero : B_fwd.linear v = 0 := by
        dsimp only [v]; rw [map_sub, hLinEq, sub_self]
      let D := det2D (q₁ - q₀) (q₂ - q₀)
      let c₁ := det2D v (q₂ - q₀) / D
      let c₂ := det2D (q₁ - q₀) v / D
      have hv_comb : v = c₁ • (q₁ - q₀) + c₂ • (q₂ - q₀) := by
        have hD_ne : D ≠ 0 := hDetNe
        have hc₁D : c₁ * D = det2D v (q₂ - q₀) := div_mul_cancel₀ _ hD_ne
        have hc₂D : c₂ * D = det2D (q₁ - q₀) v := div_mul_cancel₀ _ hD_ne
        ext
        · refine mul_right_cancel₀ hD_ne ?_
          calc v.1 * D
              = (c₁ * D) * (q₁.1 - q₀.1) + (c₂ * D) * (q₂.1 - q₀.1) := by
                  rw [hc₁D, hc₂D]; dsimp only [D, det2D, Prod.fst_sub, Prod.snd_sub]; ring
            _ = (c₁ • (q₁ - q₀) + c₂ • (q₂ - q₀)).1 * D := by
                  dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sub]; ring
        · refine mul_right_cancel₀ hD_ne ?_
          calc v.2 * D
              = (c₁ * D) * (q₁.2 - q₀.2) + (c₂ * D) * (q₂.2 - q₀.2) := by
                  rw [hc₁D, hc₂D]; dsimp only [D, det2D, Prod.fst_sub, Prod.snd_sub]; ring
            _ = (c₁ • (q₁ - q₀) + c₂ • (q₂ - q₀)).2 * D := by
                  dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_sub]; ring
      let q_cent : ℝ × ℝ := (1 / 3 : ℝ) • q₀ + (1 / 3 : ℝ) • q₁ + (1 / 3 : ℝ) • q₂
      let t : ℝ := 1 / (4 * (1 + |c₁| + |c₂|))
      have hden_pos : 0 < 4 * (1 + |c₁| + |c₂|) := by linarith [abs_nonneg c₁, abs_nonneg c₂]
      have ht_pos : 0 < t := div_pos one_pos hden_pos
      have ht_bound : t * (|c₁| + |c₂|) ≤ 1 / 4 := by
        dsimp only [t]
        rw [one_div_mul_eq_div, div_le_iff₀ hden_pos]
        linarith [abs_nonneg c₁, abs_nonneg c₂]
      have htc1 : |t * c₁| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_pos ht_pos]
        nlinarith [abs_nonneg c₂]
      have htc2 : |t * c₂| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_pos ht_pos]
        nlinarith [abs_nonneg c₁]
      have hq_cent_in : q_cent ∈ Q := by
        have h12 : (1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂ ∈ Q :=
          hQ_conv hq₁ hq₂ (by norm_num) (by norm_num) (by norm_num)
        have heq : q_cent = (1 / 3 : ℝ) • q₀ + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂) := by
          dsimp only [q_cent]; ext <;> dsimp <;> ring
        rw [heq]
        exact hQ_conv hq₀ h12 (by norm_num) (by norm_num) (by norm_num)
      have hq_pert_in : q_cent + t • v ∈ Q := by
        let w₀ : ℝ := 1 / 3 - t * c₁ - t * c₂
        let w₁ : ℝ := 1 / 3 + t * c₁
        let w₂ : ℝ := 1 / 3 + t * c₂
        have hw₀ : 0 ≤ w₀ := by
          have hc1_le : t * c₁ ≤ t * |c₁| := mul_le_mul_of_nonneg_left (le_abs_self c₁) (le_of_lt ht_pos)
          have hc2_le : t * c₂ ≤ t * |c₂| := mul_le_mul_of_nonneg_left (le_abs_self c₂) (le_of_lt ht_pos)
          dsimp only [w₀]; linarith [ht_bound]
        have hw₁ : 0 ≤ w₁ := by dsimp only [w₁]; linarith [(abs_le.mp htc1).1]
        have hw₂ : 0 < w₂ := by dsimp only [w₂]; linarith [(abs_le.mp htc2).1]
        have hw12_pos : 0 < w₁ + w₂ := by linarith
        have hw12_ne : w₁ + w₂ ≠ 0 := ne_of_gt hw12_pos
        have h12 : (w₁ / (w₁ + w₂)) • q₁ + (w₂ / (w₁ + w₂)) • q₂ ∈ Q :=
          hQ_conv hq₁ hq₂ (div_nonneg hw₁ (le_of_lt hw12_pos)) (div_nonneg (le_of_lt hw₂) (le_of_lt hw12_pos))
            (by rw [← add_div, div_self hw12_ne])
        have heq : q_cent + t • v = w₀ • q₀ + (w₁ + w₂) • ((w₁ / (w₁ + w₂)) • q₁ + (w₂ / (w₁ + w₂)) • q₂) := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hw12_ne, mul_div_cancel₀ _ hw12_ne, hv_comb]
          dsimp only [q_cent, w₀, w₁, w₂]
          ext <;> dsimp <;> ring
        rw [heq]
        exact hQ_conv hq₀ h12 hw₀ (le_of_lt hw12_pos) (by dsimp only [w₀, w₁, w₂]; ring)
      have hB_pert : B_fwd (q_cent + t • v) = B_fwd q_cent := by
        rw [add_comm q_cent (t • v)]
        change B_fwd ((t • v) +ᵥ q_cent) = B_fwd q_cent
        rw [AffineMap.map_vadd, map_smul, hv_zero, smul_zero, zero_vadd]
      have hq_eq : q_cent + t • v = q_cent := hInj_Bfwd hq_pert_in hq_cent_in hB_pert
      have htv0 : t • v = 0 := by
        ext
        · have := congrArg Prod.fst hq_eq; dsimp at this ⊢; linarith
        · have := congrArg Prod.snd hq_eq; dsimp at this ⊢; linarith
      have hv0 : v = 0 := (smul_eq_zero.mp htv0).resolve_left (ne_of_gt ht_pos)
      exact sub_eq_zero.mp hv0
    refine ⟨charts, ?_, ?_, ?_⟩
    · intro D hD q
      simp only [charts, List.mem_flatMap, List.mem_map] at hD
      rcases hD with ⟨k, _, b_top, _, C, hC_good, rfl⟩
      dsimp only [mkChart]
      let B_fwd := (A_col k C).comp (e_face k)
      let L_inv := B_fwd.linear.leftInverse
      have hker : B_fwd.linear.ker = ⊥ := hChartKer k b_top C hC_good
      have hB_exp : B_fwd q = B_fwd.linear q + B_fwd (0, 0) := by
        have hq_vadd : q = q +ᵥ ((0 : ℝ), (0 : ℝ)) := by ext <;> simp
        conv_lhs => rw [hq_vadd]
        rw [AffineMap.map_vadd, vadd_eq_add]
      change L_inv (B_fwd q) + (- L_inv (B_fwd (0, 0))) = q
      rw [hB_exp, map_add, LinearMap.leftInverse_apply_of_inj hker q, add_neg_cancel_right]
    · intro D hD q hq_in
      simp only [charts, List.mem_flatMap, List.mem_map] at hD
      rcases hD with ⟨k, _, b_top, _, C, hC_good, rfl⟩
      dsimp only [mkChart] at hq_in ⊢
      rcases List.mem_filter.mp hC_good with ⟨hC_mem, _⟩
      have hq_pair := (hPolySetChart k b_top C q).mp hq_in
      have hb := hR_half_sub b_top q hq_pair.1
      obtain ⟨_, hCut, hProjEq⟩ := hFaceProps k q hb.1 hb.2
      rw [hProjEq]
      exact ⟨hCut, hA_col_eq k C hC_mem hq_pair.2⟩
    · intro r
      have hr_tmer : wtMerTorusProj r ∈ wtCutTmerModel := hProjInTmer r
      refine ⟨hCutSub hr_tmer, ?_⟩
      obtain ⟨k, b_top, q, hqR, hProjEq⟩ := hTmerCover (wtMerTorusProj r) hr_tmer
      obtain ⟨C, hC_good, hq_poly⟩ := hGoodCover k b_top q hqR
      rcases List.mem_filter.mp hC_good with ⟨hC_mem, _⟩
      have hq_pair := (hPolySetChart k b_top C q).mp hq_poly
      have hD_mem : mkChart k b_top C ∈ charts := by
        simp only [charts, List.mem_flatMap, List.mem_map]
        refine ⟨k, List.mem_finRange k, b_top, by cases b_top <;> simp, C, hC_good, rfl⟩
      refine ⟨mkChart k b_top C, hD_mem, q, hq_poly, ?_⟩
      dsimp only [mkChart]
      rw [← hProjEq]
      exact hA_col_eq k C hC_mem hq_pair.2

  obtain ⟨charts, hCh1, hCh2, hCh3⟩ := hex_pillar1
  
  have hex_pillar2 : ∃ lines2D : List ((ℝ × ℝ) × ℝ),
      ∀ (C_2d : Set (ℝ × ℝ)) (p₀ : ℝ × ℝ),
        Convex ℝ C_2d → p₀ ∈ C_2d →
        C_2d ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2) →
        (∀ l ∈ lines2D,
          (l.1.1 * p₀.1 + l.1.2 * p₀.2 ≤ l.2 → ∀ p ∈ C_2d, l.1.1 * p.1 + l.1.2 * p.2 ≤ l.2) ∧
          (l.2 ≤ l.1.1 * p₀.1 + l.1.2 * p₀.2 → ∀ p ∈ C_2d, l.2 ≤ l.1.1 * p.1 + l.1.2 * p.2)) →
        ∃ A : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn f_band A C_2d := by
    classical
    let L_dom : Fin 4 → ((ℝ × ℝ) →ᵃ[ℝ] R3) := fun m =>
      match m.val with
      | 0 => mkAff2To3 0 0 1 8 0 (-1) 0 1 0
      | 1 => mkAff2To3 (-8) 0 3 0 0 1 0 1 0
      | 2 => mkAff2To3 0 0 (-1) (-8) 0 5 0 1 0
      | _ => mkAff2To3 8 0 (-7) 0 0 (-1) 0 1 0
    let Dom_m : Fin 4 → Set (ℝ × ℝ) := fun m =>
      (match m.val with
       | 0 => Set.Icc (0 : ℝ) (1 / 4)
       | 1 => Set.Icc (1 / 4 : ℝ) (1 / 2)
       | 2 => Set.Icc (1 / 2 : ℝ) (3 / 4)
       | _ => Set.Icc (3 / 4 : ℝ) 1) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    have hLdomEq : ∀ (m : Fin 4) (p : ℝ × ℝ), p ∈ Dom_m m →
        L_dom m p = BraidClosure.mkR3 (sqPerimParam 1 (8 * p.1)).1 (sqPerimParam 1 (8 * p.1)).2 p.2 ∧
        L_dom m p ∈ closedCube3 1 ∧
        p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      intro m p hp
      have hSq1Eval : ∀ θ : ℝ,
          sqPerimParam 1 (8 * θ) =
            let u := 8 * θ - 8 * (Int.floor θ : ℝ)
            if u < 2 then (1, -1 + u)
            else if u < 4 then (3 - u, 1)
            else if u < 6 then (-1, 5 - u)
            else (-7 + u, -1) := by
        intro θ
        unfold sqPerimParam
        rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 0))]
        dsimp only
        rw [show (8 : ℝ) * 1 = 8 by ring,
            show (8 : ℝ) * θ / 8 = θ by ring,
            show (2 : ℝ) * 1 = 2 by ring,
            show (3 : ℝ) * 1 = 3 by ring,
            show (4 : ℝ) * 1 = 4 by ring,
            show (5 : ℝ) * 1 = 5 by ring,
            show (6 : ℝ) * 1 = 6 by ring,
            show (-7 : ℝ) * 1 = -7 by ring]
      have hCube1 : ∀ a b c : ℝ, |a| ≤ 1 → |b| ≤ 1 → |c| ≤ 1 →
          BraidClosure.mkR3 a b c ∈ closedCube3 1 := by
        intro a b c ha hb hc i
        fin_cases i
        · simpa [BraidClosure.mkR3] using ha
        · simpa [BraidClosure.mkR3] using hb
        · simpa [BraidClosure.mkR3] using hc
      have hp2_abs : |p.2| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
      rcases m with ⟨_ | _ | _ | _ | m_bad, hm⟩
      · have hp1 : (0 : ℝ) ≤ p.1 ∧ p.1 ≤ 1 / 4 := hp.1
        have hL : L_dom ⟨0, hm⟩ p = BraidClosure.mkR3 1 (8 * p.1 - 1) p.2 := by
          change mkAff2To3 0 0 1 8 0 (-1) 0 1 0 p = _; rw [hMkAff2To3]; congr 1 <;> ring
        have hfl : Int.floor p.1 = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
        refine ⟨?_, ?_, ⟨hp1.1, by linarith⟩, hp.2⟩
        · rw [hL, hSq1Eval, hfl]; dsimp only
          rcases lt_or_eq_of_le hp1.2 with hlt | heq
          · rw [if_pos (by norm_num; linarith)]
            ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
          · rw [heq]; norm_num
        · rw [hL]; exact hCube1 _ _ _ (by norm_num) (abs_le.mpr ⟨by linarith, by linarith⟩) hp2_abs
      · have hp1 : (1 / 4 : ℝ) ≤ p.1 ∧ p.1 ≤ 1 / 2 := hp.1
        have hL : L_dom ⟨1, hm⟩ p = BraidClosure.mkR3 (-8 * p.1 + 3) 1 p.2 := by
          change mkAff2To3 (-8) 0 3 0 0 1 0 1 0 p = _; rw [hMkAff2To3]; congr 1 <;> ring
        have hfl : Int.floor p.1 = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
        refine ⟨?_, ?_, ⟨by linarith, by linarith⟩, hp.2⟩
        · rw [hL, hSq1Eval, hfl]; dsimp only
          rcases lt_or_eq_of_le hp1.2 with hlt | heq
          · rw [if_neg (by norm_num; linarith), if_pos (by norm_num; linarith)]
            ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
          · rw [heq]; norm_num
        · rw [hL]; exact hCube1 _ _ _ (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num) hp2_abs
      · have hp1 : (1 / 2 : ℝ) ≤ p.1 ∧ p.1 ≤ 3 / 4 := hp.1
        have hL : L_dom ⟨2, hm⟩ p = BraidClosure.mkR3 (-1) (-8 * p.1 + 5) p.2 := by
          change mkAff2To3 0 0 (-1) (-8) 0 5 0 1 0 p = _; rw [hMkAff2To3]; congr 1 <;> ring
        have hfl : Int.floor p.1 = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
        refine ⟨?_, ?_, ⟨by linarith, by linarith⟩, hp.2⟩
        · rw [hL, hSq1Eval, hfl]; dsimp only
          rcases lt_or_eq_of_le hp1.2 with hlt | heq
          · rw [if_neg (by norm_num; linarith), if_neg (by norm_num; linarith), if_pos (by norm_num; linarith)]
            ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
          · rw [heq]; norm_num
        · rw [hL]; exact hCube1 _ _ _ (by norm_num) (abs_le.mpr ⟨by linarith, by linarith⟩) hp2_abs
      · have hp1 : (3 / 4 : ℝ) ≤ p.1 ∧ p.1 ≤ 1 := hp.1
        have hL : L_dom ⟨3, hm⟩ p = BraidClosure.mkR3 (8 * p.1 - 7) (-1) p.2 := by
          change mkAff2To3 8 0 (-7) 0 0 (-1) 0 1 0 p = _; rw [hMkAff2To3]; congr 1 <;> ring
        refine ⟨?_, ?_, ⟨by linarith, hp1.2⟩, hp.2⟩
        · rw [hL, hSq1Eval]
          rcases lt_or_eq_of_le hp1.2 with hlt | heq
          · have hfl : Int.floor p.1 = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
            rw [hfl]; dsimp only
            rw [if_neg (by norm_num; linarith), if_neg (by norm_num; linarith), if_neg (by norm_num; linarith)]
            ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
          · rw [heq]; norm_num
        · rw [hL]; exact hCube1 _ _ _ (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num) hp2_abs
      · omega
    obtain ⟨cells_F, hPart_F, hAff_F⟩ := hPA_Frim.2
    let A_F : PolyCell3 → (R3 →ᵃ[ℝ] (Fin n_W → ℝ)) := fun H =>
      if hH : H ∈ cells_F then Classical.choose (hAff_F H hH) else AffineMap.const ℝ R3 0
    have hA_F_eq : ∀ H ∈ cells_F, Set.EqOn F_rim (A_F H) (polyCellSet H) := by
      intro H hH; dsimp only [A_F]; rw [dif_pos hH]; exact Classical.choose_spec (hAff_F H hH)
    let covec2D : (ℝ × ℝ) → ((ℝ × ℝ) →ₗ[ℝ] ℝ) :=
      fun c => c.1 • LinearMap.fst ℝ ℝ ℝ + c.2 • LinearMap.snd ℝ ℝ ℝ
    let list1 : List ((ℝ × ℝ) × ℝ) := [((1, 0), 1 / 4), ((1, 0), 1 / 2), ((1, 0), 3 / 4)]
    let list2 : List ((ℝ × ℝ) × ℝ) :=
      (List.finRange 4).flatMap (fun m =>
        cells_F.flatMap (fun H =>
          H.map (fun h => pullAff2D ((innerSL ℝ h.1).toLinearMap.toAffineMap.comp (L_dom m)) h.2)))
    let list3 : List ((ℝ × ℝ) × ℝ) :=
      (List.finRange 4).flatMap (fun m =>
        cells_F.flatMap (fun H =>
          charts.flatMap (fun D =>
            D.1.map (fun h₂ =>
              pullAff2D ((covec2D h₂.1).toAffineMap.comp (D.2.1.comp ((A_F H).comp (L_dom m)))) h₂.2))))
    let list4 : List ((ℝ × ℝ) × ℝ) :=
      (List.finRange 4).flatMap (fun m =>
        cells_F.flatMap (fun H =>
          charts.flatMap (fun D =>
            (List.finRange n_W).map (fun i =>
              let M := (A_F H).comp (L_dom m)
              pullAff2D (((LinearMap.proj i).toAffineMap.comp (D.2.2.1.comp (D.2.1.comp M))) -
                         ((LinearMap.proj i).toAffineMap.comp M)) 0))))
    let lines2D : List ((ℝ × ℝ) × ℝ) := list1 ++ list2 ++ list3 ++ list4
    have hIVTConst : ∀ (C_2d : Set (ℝ × ℝ)) (p₀ : ℝ × ℝ) (δ : ℝ × ℝ → ℝ),
        Convex ℝ C_2d → p₀ ∈ C_2d → Continuous δ →
        (∀ p ∈ C_2d, ∃ k : ℤ, δ p = (k : ℝ)) →
        ∀ p ∈ C_2d, δ p = δ p₀ := by
      intro C_2d p₀ δ hConv hp₀ hContδ hInt p hp
      let φ : ℝ → ℝ := fun t => δ ((1 - t) • p₀ + t • p) - δ p₀
      have hContφ : Continuous φ :=
        (hContδ.comp (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))).sub continuous_const
      obtain ⟨k₀, hk₀⟩ := hInt p₀ hp₀
      have hφ_int : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ n : ℤ, φ t = (n : ℝ) := by
        intro t ht
        have hqt : (1 - t) • p₀ + t • p ∈ C_2d := hConv hp₀ hp (by linarith [ht.2]) ht.1 (by ring)
        obtain ⟨k_t, hk_t⟩ := hInt _ hqt
        exact ⟨k_t - k₀, by dsimp only [φ]; rw [hk_t, hk₀]; push_cast; ring⟩
      have hφ0 : φ 0 = 0 := by dsimp only [φ]; simp
      obtain ⟨m, hm⟩ := hφ_int 1 ⟨zero_le_one, le_rfl⟩
      have hm0 : m = 0 := by
        by_contra hm_ne
        rcases lt_or_gt_of_ne hm_ne with hlt | hgt
        · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
          have hmem : (-1 / 2 : ℝ) ∈ Set.Icc (φ 1) (φ 0) := by rw [hm, hφ0]; exact ⟨by linarith, by norm_num⟩
          obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc' zero_le_one hContφ.continuousOn hmem
          obtain ⟨n, hn⟩ := hφ_int t ht
          have h2n : ((2 * n : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
          have : 2 * n = -1 := Int.cast_inj.mp h2n
          omega
        · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
          have hmem : (1 / 2 : ℝ) ∈ Set.Icc (φ 0) (φ 1) := by rw [hφ0, hm]; exact ⟨by norm_num, by linarith⟩
          obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc zero_le_one hContφ.continuousOn hmem
          obtain ⟨n, hn⟩ := hφ_int t ht
          have h2n : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
          have : 2 * n = 1 := Int.cast_inj.mp h2n
          omega
      have hφ1_zero : φ 1 = 0 := by rw [hm, hm0]; simp
      dsimp only [φ] at hφ1_zero
      simp only [sub_self, zero_smul, one_smul, zero_add] at hφ1_zero
      linarith
    refine ⟨lines2D, fun C_2d p₀ hConv hp₀ hSubRect hSep => ?_⟩
    have hSep1 : ∀ l ∈ list1,
        (l.1.1 * p₀.1 + l.1.2 * p₀.2 ≤ l.2 → ∀ p ∈ C_2d, l.1.1 * p.1 + l.1.2 * p.2 ≤ l.2) ∧
        (l.2 ≤ l.1.1 * p₀.1 + l.1.2 * p₀.2 → ∀ p ∈ C_2d, l.2 ≤ l.1.1 * p.1 + l.1.2 * p.2) :=
      fun l hl => hSep l (by simp [lines2D, hl])
    have hSep2 : ∀ l ∈ list2,
        (l.1.1 * p₀.1 + l.1.2 * p₀.2 ≤ l.2 → ∀ p ∈ C_2d, l.1.1 * p.1 + l.1.2 * p.2 ≤ l.2) ∧
        (l.2 ≤ l.1.1 * p₀.1 + l.1.2 * p₀.2 → ∀ p ∈ C_2d, l.2 ≤ l.1.1 * p.1 + l.1.2 * p.2) :=
      fun l hl => hSep l (by simp [lines2D, hl])
    have hSep3 : ∀ l ∈ list3,
        (l.1.1 * p₀.1 + l.1.2 * p₀.2 ≤ l.2 → ∀ p ∈ C_2d, l.1.1 * p.1 + l.1.2 * p.2 ≤ l.2) ∧
        (l.2 ≤ l.1.1 * p₀.1 + l.1.2 * p₀.2 → ∀ p ∈ C_2d, l.2 ≤ l.1.1 * p.1 + l.1.2 * p.2) :=
      fun l hl => hSep l (by simp [lines2D, hl])
    have hSep4 : ∀ l ∈ list4,
        (l.1.1 * p₀.1 + l.1.2 * p₀.2 ≤ l.2 → ∀ p ∈ C_2d, l.1.1 * p.1 + l.1.2 * p.2 ≤ l.2) ∧
        (l.2 ≤ l.1.1 * p₀.1 + l.1.2 * p₀.2 → ∀ p ∈ C_2d, l.2 ≤ l.1.1 * p.1 + l.1.2 * p.2) :=
      fun l hl => hSep l (by simp [lines2D, hl])
    have hex_m : ∃ m : Fin 4, ∀ p ∈ C_2d, p ∈ Dom_m m := by
      have hl_14 : ((1, 0), (1 / 4 : ℝ)) ∈ list1 := by simp [list1]
      have hl_12 : ((1, 0), (1 / 2 : ℝ)) ∈ list1 := by simp [list1]
      have hl_34 : ((1, 0), (3 / 4 : ℝ)) ∈ list1 := by simp [list1]
      by_cases h1 : p₀.1 ≤ 1 / 4
      · refine ⟨0, fun p hp => ⟨⟨(hSubRect hp).1.1, ?_⟩, (hSubRect hp).2⟩⟩
        have := (hSep1 _ hl_14).1 (by dsimp; linarith) p hp; dsimp at this; linarith
      · by_cases h2 : p₀.1 ≤ 1 / 2
        · refine ⟨1, fun p hp => ⟨⟨?_, ?_⟩, (hSubRect hp).2⟩⟩
          · have := (hSep1 _ hl_14).2 (by dsimp; linarith) p hp; dsimp at this; linarith
          · have := (hSep1 _ hl_12).1 (by dsimp; linarith) p hp; dsimp at this; linarith
        · by_cases h3 : p₀.1 ≤ 3 / 4
          · refine ⟨2, fun p hp => ⟨⟨?_, ?_⟩, (hSubRect hp).2⟩⟩
            · have := (hSep1 _ hl_12).2 (by dsimp; linarith) p hp; dsimp at this; linarith
            · have := (hSep1 _ hl_34).1 (by dsimp; linarith) p hp; dsimp at this; linarith
          · refine ⟨3, fun p hp => ⟨⟨?_, (hSubRect hp).1.2⟩, (hSubRect hp).2⟩⟩
            have := (hSep1 _ hl_34).2 (by dsimp; linarith) p hp; dsimp at this; linarith
    obtain ⟨m, hm_dom⟩ := hex_m
    have hLp₀_cube : L_dom m p₀ ∈ closedCube3 1 := (hLdomEq m p₀ (hm_dom p₀ hp₀)).2.1
    rw [hPart_F.2.2] at hLp₀_cube
    rcases hLp₀_cube with ⟨H, hH_mem, hLp₀_H⟩
    have hC_in_H : ∀ p ∈ C_2d, L_dom m p ∈ polyCellSet H := by
      intro p hp h hh
      let ℓ := (innerSL ℝ h.1).toLinearMap.toAffineMap.comp (L_dom m)
      have hl_mem : pullAff2D ℓ h.2 ∈ list2 := by
        simp only [list2, List.mem_flatMap, List.mem_map]
        exact ⟨m, List.mem_finRange m, H, hH_mem, h, hh, rfl⟩
      have hp₀_le : (pullAff2D ℓ h.2).1.1 * p₀.1 + (pullAff2D ℓ h.2).1.2 * p₀.2 ≤ (pullAff2D ℓ h.2).2 :=
        ((hPullAff2D ℓ h.2 p₀).1).mpr (hLp₀_H h hh)
      exact ((hPullAff2D ℓ h.2 p).1).mp ((hSep2 _ hl_mem).1 hp₀_le p hp)
    let M : (ℝ × ℝ) →ᵃ[ℝ] (Fin n_W → ℝ) := (A_F H).comp (L_dom m)
    have hM_eq : ∀ p ∈ C_2d, g_inv (wtMerTorusProj (f_band p)) = M p := by
      intro p hp
      obtain ⟨hLeq, _, hp1, hp2⟩ := hLdomEq m p (hm_dom p hp)
      have hRim_p := hRim p.1 hp1 p.2 hp2
      dsimp only at hRim_p
      have hp_eta : p = (p.1, p.2) := (Prod.mk.eta).symm
      conv_lhs => rw [hp_eta]
      rw [hRim_p, ← hLeq]
      exact hA_F_eq H hH_mem (hC_in_H p hp)
    obtain ⟨_, D, hD_mem, q₀, hq₀_poly, hD_p₀⟩ := hCh3 (f_band p₀)
    have hMp₀_eq : M p₀ = D.2.2.1 q₀ := (hM_eq p₀ hp₀).symm.trans hD_p₀
    have hBinv_p₀ : D.2.1 (M p₀) = q₀ := by rw [hMp₀_eq]; exact hCh1 D hD_mem q₀
    have hPolyLocked : ∀ p ∈ C_2d, ∀ h₂ ∈ D.1,
        h₂.1.1 * (D.2.1 (M p)).1 + h₂.1.2 * (D.2.1 (M p)).2 ≤ h₂.2 := by
      intro p hp h₂ hh₂
      let ℓ := (covec2D h₂.1).toAffineMap.comp (D.2.1.comp M)
      have hl_mem : pullAff2D ℓ h₂.2 ∈ list3 := by
        simp only [list3, List.mem_flatMap, List.mem_map]
        exact ⟨m, List.mem_finRange m, H, hH_mem, D, hD_mem, h₂, hh₂, rfl⟩
      have hℓ_eval : ∀ x : ℝ × ℝ, ℓ x = h₂.1.1 * (D.2.1 (M x)).1 + h₂.1.2 * (D.2.1 (M x)).2 := by
        intro x; simp [ℓ, covec2D]
      have hp₀_le : (pullAff2D ℓ h₂.2).1.1 * p₀.1 + (pullAff2D ℓ h₂.2).1.2 * p₀.2 ≤ (pullAff2D ℓ h₂.2).2 := by
        rw [(hPullAff2D ℓ h₂.2 p₀).1, hℓ_eval p₀, hBinv_p₀]
        exact hq₀_poly h₂ hh₂
      have hp_le := ((hPullAff2D ℓ h₂.2 p).1).mp ((hSep3 _ hl_mem).1 hp₀_le p hp)
      rwa [hℓ_eval p] at hp_le
    have hSubspaceLocked : ∀ p ∈ C_2d, D.2.2.1 (D.2.1 (M p)) = M p := by
      intro p hp
      funext i
      let ℓ := ((LinearMap.proj i).toAffineMap.comp (D.2.2.1.comp (D.2.1.comp M))) -
               ((LinearMap.proj i).toAffineMap.comp M)
      have hl_mem : pullAff2D ℓ 0 ∈ list4 := by
        simp only [list4, List.mem_flatMap, List.mem_map]
        exact ⟨m, List.mem_finRange m, H, hH_mem, D, hD_mem, i, List.mem_finRange i, rfl⟩
      have hℓ_eval : ∀ x : ℝ × ℝ, ℓ x = D.2.2.1 (D.2.1 (M x)) i - M x i := fun _ => rfl
      have hℓ_p₀ : ℓ p₀ = 0 := by rw [hℓ_eval p₀, hBinv_p₀, ← hMp₀_eq, sub_self]
      have hle : ℓ p ≤ 0 :=
        ((hPullAff2D ℓ 0 p).1).mp ((hSep4 _ hl_mem).1 (((hPullAff2D ℓ 0 p₀).1).mpr (le_of_eq hℓ_p₀)) p hp)
      have hge : 0 ≤ ℓ p :=
        ((hPullAff2D ℓ 0 p).2).mp ((hSep4 _ hl_mem).2 (((hPullAff2D ℓ 0 p₀).2).mpr (le_of_eq hℓ_p₀.symm)) p hp)
      have h0 : ℓ p = 0 := le_antisymm hle hge
      rw [hℓ_eval p] at h0
      exact sub_eq_zero.mp h0
    let A_base : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) := D.2.2.2.comp (D.2.1.comp M)
    have hDiffInt : ∀ p ∈ C_2d,
        ∃ k₁ k₂ : ℤ, (f_band p).1 - (A_base p).1 = (k₁ : ℝ) ∧ (f_band p).2 - (A_base p).2 = (k₂ : ℝ) := by
      intro p hp
      obtain ⟨hCut_base, hG_base⟩ := hCh2 D hD_mem (D.2.1 (M p)) (hPolyLocked p hp)
      have hCut_f : wtMerTorusProj (f_band p) ∈ wtCutP12 := (hCh3 (f_band p)).1
      have hG_eq : g_inv (wtMerTorusProj (f_band p)) = g_inv (wtMerTorusProj (A_base p)) := by
        change g_inv (wtMerTorusProj (f_band p)) = g_inv (wtMerTorusProj (D.2.2.2 (D.2.1 (M p))))
        rw [hM_eq p hp, hG_base, hSubspaceLocked p hp]
      exact hKernel (f_band p) (A_base p) (hInj_ginv hCut_f hCut_base hG_eq)
    have hCont_Abase : Continuous A_base := A_base.continuous_of_finiteDimensional
    have hConst1 : ∀ p ∈ C_2d, (f_band p).1 - (A_base p).1 = (f_band p₀).1 - (A_base p₀).1 :=
      hIVTConst C_2d p₀ (fun p => (f_band p).1 - (A_base p).1) hConv hp₀
        ((continuous_fst.comp hCont_f).sub (continuous_fst.comp hCont_Abase))
        (fun p hp => let ⟨k₁, _, hk₁, _⟩ := hDiffInt p hp; ⟨k₁, hk₁⟩)
    have hConst2 : ∀ p ∈ C_2d, (f_band p).2 - (A_base p).2 = (f_band p₀).2 - (A_base p₀).2 :=
      hIVTConst C_2d p₀ (fun p => (f_band p).2 - (A_base p).2) hConv hp₀
        ((continuous_snd.comp hCont_f).sub (continuous_snd.comp hCont_Abase))
        (fun p hp => let ⟨_, k₂, _, hk₂⟩ := hDiffInt p hp; ⟨k₂, hk₂⟩)
    let Δ₀ : ℝ × ℝ := f_band p₀ - A_base p₀
    refine ⟨A_base + AffineMap.const ℝ (ℝ × ℝ) Δ₀, fun p hp => ?_⟩
    have h1 := hConst1 p hp
    have h2 := hConst2 p hp
    change f_band p = A_base p + Δ₀
    dsimp only [Δ₀]
    ext <;> dsimp <;> linarith

  obtain ⟨lines2D, hCellAff⟩ := hex_pillar2
  
  have hex_pillar3 : ∃ bTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      (∀ T ∈ bTris, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) ∧
      (∀ i j : Fin bTris.length, i ≠ j →
        Disjoint (interior (triHull2D bTris[i])) (interior (triHull2D bTris[j]))) ∧
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) =
        {p : ℝ × ℝ | ∃ T ∈ bTris, p ∈ triHull2D T} ∧
      (∀ T ∈ bTris, ∃ C_2d : Set (ℝ × ℝ), ∃ p₀ ∈ C_2d,
        Convex ℝ C_2d ∧
        C_2d ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧
        triHull2D T ⊆ C_2d ∧
        (∀ l ∈ lines2D,
          (l.1.1 * p₀.1 + l.1.2 * p₀.2 ≤ l.2 → ∀ p ∈ C_2d, l.1.1 * p.1 + l.1.2 * p.2 ≤ l.2) ∧
          (l.2 ≤ l.1.1 * p₀.1 + l.1.2 * p₀.2 → ∀ p ∈ C_2d, l.2 ≤ l.1.1 * p.1 + l.1.2 * p.2))) := by
    have hSumCoord : ∀ {α : Type} (s : Finset α) (g : α → R3) (j : Fin 3),
        (∑ a ∈ s, g a) j = ∑ a ∈ s, (g a) j := by
      intro α s g j
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        change (g a) j + (∑ x ∈ s, g x) j = _
        rw [ih]
    have hMemFilter : ∀ {α : Type} (p : α → Prop) (s : Finset α) (a : α),
        a ∈ @Finset.filter α p (Classical.decPred p) s ↔ a ∈ s ∧ p a :=
      fun p s a => @Finset.mem_filter _ p (Classical.decPred p) s a

    have hBaryInterior : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
        ∀ p ∈ interior (triHull2D T),
          ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
            α • T.1 + β • T.2.1 + γ • T.2.2 = p := by
      intro ⟨A, B, C⟩ hDetPos p hp_int
      let D := det2D (B - A) (C - A)
      have hD_pos : 0 < D := hDetPos
      have hD_ne : D ≠ 0 := ne_of_gt hD_pos
      let β_fn : ℝ × ℝ → ℝ := fun q => det2D (q - A) (C - A) / D
      let γ_fn : ℝ × ℝ → ℝ := fun q => det2D (B - A) (q - A) / D
      let α_fn : ℝ × ℝ → ℝ := fun q => 1 - β_fn q - γ_fn q
      let S_bary : Set (ℝ × ℝ) := {q | 0 ≤ α_fn q ∧ 0 ≤ β_fn q ∧ 0 ≤ γ_fn q}
      have hSub_S : ({A, B, C} : Set (ℝ × ℝ)) ⊆ S_bary := by
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with hq_eq | hq_eq | hq_eq
        · rw [hq_eq]
          have hβ : β_fn A = 0 := by dsimp only [β_fn, det2D, Prod.fst_sub, Prod.snd_sub]; simp
          have hγ : γ_fn A = 0 := by dsimp only [γ_fn, det2D, Prod.fst_sub, Prod.snd_sub]; simp
          exact ⟨by dsimp only [α_fn]; linarith, by linarith, by linarith⟩
        · rw [hq_eq]
          have hβ : β_fn B = 1 := div_self hD_ne
          have hγ : γ_fn B = 0 := by
            dsimp only [γ_fn, det2D, Prod.fst_sub, Prod.snd_sub]
            have : (B.1 - A.1) * (B.2 - A.2) - (B.2 - A.2) * (B.1 - A.1) = 0 := by ring
            rw [this, zero_div]
          exact ⟨by dsimp only [α_fn]; linarith, by linarith, by linarith⟩
        · rw [hq_eq]
          have hβ : β_fn C = 0 := by
            dsimp only [β_fn, det2D, Prod.fst_sub, Prod.snd_sub]
            have : (C.1 - A.1) * (C.2 - A.2) - (C.2 - A.2) * (C.1 - A.1) = 0 := by ring
            rw [this, zero_div]
          have hγ : γ_fn C = 1 := div_self hD_ne
          exact ⟨by dsimp only [α_fn]; linarith, by linarith, by linarith⟩
      have hConv_S : Convex ℝ S_bary := by
        intro q₁ hq₁ q₂ hq₂ a b ha hb hab
        have hβ_comb : β_fn (a • q₁ + b • q₂) = a * β_fn q₁ + b * β_fn q₂ := by
          dsimp only [β_fn, det2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
          have hlin : (a * q₁.1 + b * q₂.1 - A.1) * (C.2 - A.2) - (a * q₁.2 + b * q₂.2 - A.2) * (C.1 - A.1) =
              a * ((q₁.1 - A.1) * (C.2 - A.2) - (q₁.2 - A.2) * (C.1 - A.1)) +
              b * ((q₂.1 - A.1) * (C.2 - A.2) - (q₂.2 - A.2) * (C.1 - A.1)) := by
            calc (a * q₁.1 + b * q₂.1 - A.1) * (C.2 - A.2) - (a * q₁.2 + b * q₂.2 - A.2) * (C.1 - A.1)
                = (a * q₁.1 + b * q₂.1 - (a + b) * A.1) * (C.2 - A.2) -
                  (a * q₁.2 + b * q₂.2 - (a + b) * A.2) * (C.1 - A.1) := by rw [hab, one_mul, one_mul]
              _ = _ := by ring
          rw [hlin, add_div, mul_div_assoc, mul_div_assoc]
        have hγ_comb : γ_fn (a • q₁ + b • q₂) = a * γ_fn q₁ + b * γ_fn q₂ := by
          dsimp only [γ_fn, det2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
          have hlin : (B.1 - A.1) * (a * q₁.2 + b * q₂.2 - A.2) - (B.2 - A.2) * (a * q₁.1 + b * q₂.1 - A.1) =
              a * ((B.1 - A.1) * (q₁.2 - A.2) - (B.2 - A.2) * (q₁.1 - A.1)) +
              b * ((B.1 - A.1) * (q₂.2 - A.2) - (B.2 - A.2) * (q₂.1 - A.1)) := by
            calc (B.1 - A.1) * (a * q₁.2 + b * q₂.2 - A.2) - (B.2 - A.2) * (a * q₁.1 + b * q₂.1 - A.1)
                = (B.1 - A.1) * (a * q₁.2 + b * q₂.2 - (a + b) * A.2) -
                  (B.2 - A.2) * (a * q₁.1 + b * q₂.1 - (a + b) * A.1) := by rw [hab, one_mul, one_mul]
              _ = _ := by ring
          rw [hlin, add_div, mul_div_assoc, mul_div_assoc]
        have hα_comb : α_fn (a • q₁ + b • q₂) = a * α_fn q₁ + b * α_fn q₂ := by
          dsimp only [α_fn]; rw [hβ_comb, hγ_comb]
          calc 1 - (a * β_fn q₁ + b * β_fn q₂) - (a * γ_fn q₁ + b * γ_fn q₂)
              = (a + b) - (a * β_fn q₁ + b * β_fn q₂) - (a * γ_fn q₁ + b * γ_fn q₂) := by rw [hab]
            _ = a * (1 - β_fn q₁ - γ_fn q₁) + b * (1 - β_fn q₂ - γ_fn q₂) := by ring
        refine ⟨?_, ?_, ?_⟩
        · rw [hα_comb]; exact add_nonneg (mul_nonneg ha hq₁.1) (mul_nonneg hb hq₂.1)
        · rw [hβ_comb]; exact add_nonneg (mul_nonneg ha hq₁.2.1) (mul_nonneg hb hq₂.2.1)
        · rw [hγ_comb]; exact add_nonneg (mul_nonneg ha hq₁.2.2) (mul_nonneg hb hq₂.2.2)
      have hHull_sub : triHull2D (A, B, C) ⊆ S_bary := convexHull_min hSub_S hConv_S
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp_int
      obtain ⟨ε, hε_pos, hBall⟩ := hp_int
      let M_step : ℝ := |B.1 - A.1| + |B.2 - A.2| + |C.1 - A.1| + |C.2 - A.2| + 1
      have hM_pos : 0 < M_step := by
        dsimp only [M_step]
        linarith [abs_nonneg (B.1 - A.1), abs_nonneg (B.2 - A.2), abs_nonneg (C.1 - A.1), abs_nonneg (C.2 - A.2)]
      let δ : ℝ := ε / (2 * M_step)
      have hδ_pos : 0 < δ := div_pos hε_pos (by linarith)
      have hδ_mul' : δ * M_step ≤ ε / 2 := by
        dsimp only [δ]
        have h2M : 0 < 2 * M_step := by linarith
        rw [div_mul_eq_mul_div, div_le_iff₀ h2M]
        linarith
      have hβ_pos : 0 < β_fn p := by
        let q₁ : ℝ × ℝ := p - δ • (B - A)
        have hq₁_ball : q₁ ∈ Metric.ball p ε := by
          rw [Metric.mem_ball, Prod.dist_eq]
          refine max_lt ?_ ?_
          · rw [Real.dist_eq]
            have heq : q₁.1 - p.1 = -(δ * (B.1 - A.1)) := by
              dsimp only [q₁, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]; ring
            rw [heq, abs_neg, abs_mul, abs_of_pos hδ_pos]
            have hle : |B.1 - A.1| ≤ M_step := by
              dsimp only [M_step]; linarith [abs_nonneg (B.2 - A.2), abs_nonneg (C.1 - A.1), abs_nonneg (C.2 - A.2)]
            nlinarith [mul_le_mul_of_nonneg_left hle (le_of_lt hδ_pos)]
          · rw [Real.dist_eq]
            have heq : q₁.2 - p.2 = -(δ * (B.2 - A.2)) := by
              dsimp only [q₁, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]; ring
            rw [heq, abs_neg, abs_mul, abs_of_pos hδ_pos]
            have hle : |B.2 - A.2| ≤ M_step := by
              dsimp only [M_step]; linarith [abs_nonneg (B.1 - A.1), abs_nonneg (C.1 - A.1), abs_nonneg (C.2 - A.2)]
            nlinarith [mul_le_mul_of_nonneg_left hle (le_of_lt hδ_pos)]
        have hq₁_S : q₁ ∈ S_bary := hHull_sub (hBall hq₁_ball)
        have hβ_q₁ : β_fn q₁ = β_fn p - δ := by
          dsimp only [β_fn]
          have hnum : det2D (q₁ - A) (C - A) = det2D (p - A) (C - A) - δ * D := by
            dsimp only [q₁, D, det2D, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            ring
          rw [hnum, sub_div, mul_div_cancel_right₀ _ hD_ne]
        linarith [hq₁_S.2.1]
      have hγ_pos : 0 < γ_fn p := by
        let q₂ : ℝ × ℝ := p - δ • (C - A)
        have hq₂_ball : q₂ ∈ Metric.ball p ε := by
          rw [Metric.mem_ball, Prod.dist_eq]
          refine max_lt ?_ ?_
          · rw [Real.dist_eq]
            have heq : q₂.1 - p.1 = -(δ * (C.1 - A.1)) := by
              dsimp only [q₂, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]; ring
            rw [heq, abs_neg, abs_mul, abs_of_pos hδ_pos]
            have hle : |C.1 - A.1| ≤ M_step := by
              dsimp only [M_step]; linarith [abs_nonneg (B.1 - A.1), abs_nonneg (B.2 - A.2), abs_nonneg (C.2 - A.2)]
            nlinarith [mul_le_mul_of_nonneg_left hle (le_of_lt hδ_pos)]
          · rw [Real.dist_eq]
            have heq : q₂.2 - p.2 = -(δ * (C.2 - A.2)) := by
              dsimp only [q₂, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]; ring
            rw [heq, abs_neg, abs_mul, abs_of_pos hδ_pos]
            have hle : |C.2 - A.2| ≤ M_step := by
              dsimp only [M_step]; linarith [abs_nonneg (B.1 - A.1), abs_nonneg (B.2 - A.2), abs_nonneg (C.1 - A.1)]
            nlinarith [mul_le_mul_of_nonneg_left hle (le_of_lt hδ_pos)]
        have hq₂_S : q₂ ∈ S_bary := hHull_sub (hBall hq₂_ball)
        have hγ_q₂ : γ_fn q₂ = γ_fn p - δ := by
          dsimp only [γ_fn]
          have hnum : det2D (B - A) (q₂ - A) = det2D (B - A) (p - A) - δ * D := by
            dsimp only [q₂, D, det2D, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            ring
          rw [hnum, sub_div, mul_div_cancel_right₀ _ hD_ne]
        linarith [hq₂_S.2.2]
      have hα_pos : 0 < α_fn p := by
        let q₃ : ℝ × ℝ := p + (δ / 2) • ((B - A) + (C - A))
        have hq₃_ball : q₃ ∈ Metric.ball p ε := by
          rw [Metric.mem_ball, Prod.dist_eq]
          refine max_lt ?_ ?_
          · rw [Real.dist_eq]
            have heq : q₃.1 - p.1 = (δ / 2) * ((B.1 - A.1) + (C.1 - A.1)) := by
              dsimp only [q₃, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]; ring
            rw [heq, abs_mul, abs_of_pos (by linarith : 0 < δ / 2)]
            have htri : |(B.1 - A.1) + (C.1 - A.1)| ≤ |B.1 - A.1| + |C.1 - A.1| := abs_add_le _ _
            have hle : |(B.1 - A.1) + (C.1 - A.1)| ≤ M_step := by
              dsimp only [M_step]; linarith [abs_nonneg (B.2 - A.2), abs_nonneg (C.2 - A.2)]
            nlinarith [mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ δ / 2)]
          · rw [Real.dist_eq]
            have heq : q₃.2 - p.2 = (δ / 2) * ((B.2 - A.2) + (C.2 - A.2)) := by
              dsimp only [q₃, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]; ring
            rw [heq, abs_mul, abs_of_pos (by linarith : 0 < δ / 2)]
            have htri : |(B.2 - A.2) + (C.2 - A.2)| ≤ |B.2 - A.2| + |C.2 - A.2| := abs_add_le _ _
            have hle : |(B.2 - A.2) + (C.2 - A.2)| ≤ M_step := by
              dsimp only [M_step]; linarith [abs_nonneg (B.1 - A.1), abs_nonneg (C.1 - A.1)]
            nlinarith [mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ δ / 2)]
        have hq₃_S : q₃ ∈ S_bary := hHull_sub (hBall hq₃_ball)
        have hβ_q₃ : β_fn q₃ = β_fn p + δ / 2 := by
          dsimp only [β_fn]
          have hnum : det2D (q₃ - A) (C - A) = det2D (p - A) (C - A) + (δ / 2) * D := by
            dsimp only [q₃, D, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            ring
          rw [hnum, add_div, mul_div_cancel_right₀ _ hD_ne]
        have hγ_q₃ : γ_fn q₃ = γ_fn p + δ / 2 := by
          dsimp only [γ_fn]
          have hnum : det2D (B - A) (q₃ - A) = det2D (B - A) (p - A) + (δ / 2) * D := by
            dsimp only [q₃, D, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            ring
          rw [hnum, add_div, mul_div_cancel_right₀ _ hD_ne]
        have hα_q₃ : α_fn q₃ = α_fn p - δ := by
          dsimp only [α_fn]; rw [hβ_q₃, hγ_q₃]; ring
        linarith [hq₃_S.1]
      refine ⟨α_fn p, β_fn p, γ_fn p, hα_pos, hβ_pos, hγ_pos, by dsimp only [α_fn]; ring, ?_⟩
      have hc₁D : β_fn p * D = det2D (p - A) (C - A) := div_mul_cancel₀ _ hD_ne
      have hc₂D : γ_fn p * D = det2D (B - A) (p - A) := div_mul_cancel₀ _ hD_ne
      ext
      · refine mul_right_cancel₀ hD_ne ?_
        calc (α_fn p • A + β_fn p • B + γ_fn p • C).1 * D
            = A.1 * D + (β_fn p * D) * (B.1 - A.1) + (γ_fn p * D) * (C.1 - A.1) := by
                dsimp only [α_fn, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
          _ = p.1 * D := by
                rw [hc₁D, hc₂D]; dsimp only [D, det2D, Prod.fst_sub, Prod.snd_sub]; ring
      · refine mul_right_cancel₀ hD_ne ?_
        calc (α_fn p • A + β_fn p • B + γ_fn p • C).2 * D
            = A.2 * D + (β_fn p * D) * (B.2 - A.2) + (γ_fn p * D) * (C.2 - A.2) := by
                dsimp only [α_fn, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
          _ = p.2 * D := by
                rw [hc₁D, hc₂D]; dsimp only [D, det2D, Prod.fst_sub, Prod.snd_sub]; ring

    let rect2D : List ((ℝ × ℝ) × ℝ) :=
      [(((1 : ℝ), (0 : ℝ)), (0 : ℝ)), (((1 : ℝ), (0 : ℝ)), (1 : ℝ)),
       (((0 : ℝ), (1 : ℝ)), -(1 / 2 : ℝ)), (((0 : ℝ), (1 : ℝ)), (1 / 2 : ℝ))]
    let base2D : List ((ℝ × ℝ) × ℝ) := rect2D ++ lines2D
    have hex_planes2d : ∃ planes_2d : List (R3 × ℝ),
        HasCubeGridPlanes planes_2d 1 1 ∧
        (BraidClosure.mkR3 0 0 1, (0 : ℝ)) ∈ planes_2d ∧
        (∀ l ∈ base2D, l.1 ≠ (0, 0) →
          (BraidClosure.mkR3 l.1.1 l.1.2 0, l.2) ∈ planes_2d) := by
      let filt2D : List ((ℝ × ℝ) × ℝ) := base2D.filter (fun l => @decide (l.1 ≠ (0, 0)) (Classical.propDecidable _))
      let lift2D : List (R3 × ℝ) := filt2D.map (fun l => (BraidClosure.mkR3 l.1.1 l.1.2 0, l.2))
      let p2d : List (R3 × ℝ) :=
        (arrGridPlanes 1 1) ++ [(BraidClosure.mkR3 0 0 1, (0 : ℝ))] ++ lift2D
      refine ⟨p2d, ⟨by norm_num, le_rfl, ?_, ?_⟩, ?_, ?_⟩
      · intro P hP
        dsimp only [p2d] at hP
        rcases List.mem_append.mp hP with hP1 | hLift
        · rcases List.mem_append.mp hP1 with hGrid | hZ0
          · dsimp only [arrGridPlanes] at hGrid
            rcases List.mem_flatMap.mp hGrid with ⟨j, _, hj_map⟩
            rcases List.mem_map.mp hj_map with ⟨k_idx, _, rfl⟩
            intro hZero
            dsimp only at hZero
            have hj_coord : (arrAxisVec j) j = 1 := by
              rcases j with ⟨_ | _ | _ | j_bad, hj_lt⟩
              · exact (hmk 1 0 0).1
              · exact (hmk 0 1 0).2.1
              · exact (hmk 0 0 1).2.2
              · omega
            rw [hZero] at hj_coord
            change (0 : ℝ) = 1 at hj_coord
            norm_num at hj_coord
          · rcases List.mem_singleton.mp hZ0 with rfl
            intro hZero
            dsimp only at hZero
            have h2 : (BraidClosure.mkR3 0 0 1) 2 = 1 := (hmk 0 0 1).2.2
            rw [hZero] at h2
            change (0 : ℝ) = 1 at h2
            norm_num at h2
        · dsimp only [lift2D] at hLift
          rcases List.mem_map.mp hLift with ⟨l, hl_filt, rfl⟩
          have hl_ne : l.1 ≠ (0, 0) := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hl_filt).2
          intro hZero
          dsimp only at hZero
          have h0 : (BraidClosure.mkR3 l.1.1 l.1.2 0) 0 = l.1.1 := (hmk _ _ _).1
          have h1 : (BraidClosure.mkR3 l.1.1 l.1.2 0) 1 = l.1.2 := (hmk _ _ _).2.1
          rw [hZero] at h0 h1
          exact hl_ne (Prod.ext h0.symm h1.symm)
      · intro P hP
        exact List.mem_append_left _ (List.mem_append_left _ hP)
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
      · intro l hl hne
        refine List.mem_append_right _ ?_
        exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hl, @decide_eq_true _ (Classical.propDecidable _) hne⟩)

    obtain ⟨planes_2d, hHasGrid, hMemZ0, hMemLift⟩ := hex_planes2d

    have hSpec := hArr planes_2d 1 1 hHasGrid
    rcases hSpec with ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hC10, hC11, hC12,
      hC13, hC14, hC15, hC16, hC17, hC18, hC19, hC20, hC21⟩

    have hMemX0 : (BraidClosure.mkR3 1 0 0, (0 : ℝ)) ∈ planes_2d :=
      hMemLift (((1 : ℝ), (0 : ℝ)), (0 : ℝ))
        (List.mem_append_left _ (by simp [rect2D])) (by intro h; have := congr_arg Prod.fst h; norm_num at this)
    have hMemX1 : (BraidClosure.mkR3 1 0 0, (1 : ℝ)) ∈ planes_2d :=
      hMemLift (((1 : ℝ), (0 : ℝ)), (1 : ℝ))
        (List.mem_append_left _ (by simp [rect2D])) (by intro h; have := congr_arg Prod.fst h; norm_num at this)
    have hMemYm : (BraidClosure.mkR3 0 1 0, -(1 / 2 : ℝ)) ∈ planes_2d :=
      hMemLift (((0 : ℝ), (1 : ℝ)), -(1 / 2 : ℝ))
        (List.mem_append_left _ (by simp [rect2D])) (by intro h; have := congr_arg Prod.snd h; norm_num at this)
    have hMemYp : (BraidClosure.mkR3 0 1 0, (1 / 2 : ℝ)) ∈ planes_2d :=
      hMemLift (((0 : ℝ), (1 : ℝ)), (1 / 2 : ℝ))
        (List.mem_append_left _ (by simp [rect2D])) (by intro h; have := congr_arg Prod.snd h; norm_num at this)

    have hRelSubClosed : ∀ τ ∈ arrRealizable planes_2d 1,
        arrRelInt planes_2d 1 τ ⊆ arrClosedFace planes_2d 1 τ := by
      intro τ hτ x hx
      rw [hC5 τ hτ x hx.1, hx.2]
      exact hC1 τ

    have hPlaneTransfer : ∀ (P : R3 × ℝ), P ∈ planes_2d →
        ∀ τ ∈ arrRealizable planes_2d 1, ∀ y ∈ arrRelInt planes_2d 1 τ,
          (inner ℝ P.1 y ≤ P.2 → ∀ x ∈ arrClosedFace planes_2d 1 τ, inner ℝ P.1 x ≤ P.2) ∧
          (P.2 ≤ inner ℝ P.1 y → ∀ x ∈ arrClosedFace planes_2d 1 τ, P.2 ≤ inner ℝ P.1 x) ∧
          (inner ℝ P.1 y = P.2 → ∀ v ∈ arrDirSubmod planes_2d τ, inner ℝ P.1 v = 0) := by
      intro P hP τ hτ y hy
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hP
      let i_p : Fin planes_2d.length := ⟨idx, hidx_lt⟩
      have hPi : planes_2d[i_p.val]'i_p.isLt = P := hidx_eq
      have hy_sgn : arrPtSign planes_2d y i_p = τ i_p := congr_fun hy.2 i_p
      refine ⟨?_, ?_, ?_⟩
      · intro hle x hx
        rw [← hPi]
        refine (hx.2 i_p).1 ?_
        rw [← hy_sgn]
        dsimp only [arrPtSign]
        rw [hPi]
        by_cases hlt : inner ℝ P.1 y < P.2
        · rw [if_pos hlt]; decide
        · rw [if_neg hlt]
          have heq : inner ℝ P.1 y = P.2 := by linarith
          rw [if_pos heq]; decide
      · intro hge x hx
        rw [← hPi]
        refine (hx.2 i_p).2 ?_
        rw [← hy_sgn]
        dsimp only [arrPtSign]
        rw [hPi]
        have hnlt : ¬ (inner ℝ P.1 y < P.2) := by linarith
        rw [if_neg hnlt]
        by_cases heq : inner ℝ P.1 y = P.2
        · rw [if_pos heq]; decide
        · rw [if_neg heq]; decide
      · intro heq v hv
        have hτ1 : τ i_p = 1 := by
          rw [← hy_sgn]
          dsimp only [arrPtSign]
          rw [hPi, if_neg (by linarith), if_pos heq]
        have hv0 := hv i_p hτ1
        rwa [hPi] at hv0

    have hAvoidVec3D : ∀ L : List R3, (∀ v ∈ L, v ≠ 0) → ∃ d : R3, ∀ v ∈ L, inner ℝ v d ≠ 0 := by
      intro L hL_ne
      induction L with
      | nil => exact ⟨0, by simp⟩
      | cons v₀ vs ih =>
        have hv₀_ne : v₀ ≠ 0 := hL_ne v₀ List.mem_cons_self
        obtain ⟨d, hd⟩ := ih (fun v hv => hL_ne v (List.mem_cons_of_mem _ hv))
        by_cases hvd0 : inner ℝ v₀ d = 0
        · have hv₀_self : inner ℝ v₀ v₀ ≠ 0 := inner_self_eq_zero.not.mpr hv₀_ne
          let ratios : List ℝ := vs.map (fun v => |inner ℝ v v₀| / |inner ℝ v d|)
          let M_rat : ℝ := 1 + ratios.foldr max 0
          have hM_pos : 0 < M_rat := by dsimp only [M_rat]; linarith [(hFoldrMax ratios).1]
          let t : ℝ := 1 / M_rat
          have ht_pos : 0 < t := div_pos one_pos hM_pos
          refine ⟨d + t • v₀, ?_⟩
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hmem
          · rw [inner_add_right, inner_smul_right, hvd0, zero_add]
            exact mul_ne_zero (ne_of_gt ht_pos) hv₀_self
          · have hvd_ne : inner ℝ v d ≠ 0 := hd v hmem
            have hvd_abs : 0 < |inner ℝ v d| := abs_pos.mpr hvd_ne
            have hrat_mem : |inner ℝ v v₀| / |inner ℝ v d| ∈ ratios := List.mem_map_of_mem hmem
            have hrat_le : |inner ℝ v v₀| / |inner ℝ v d| ≤ ratios.foldr max 0 :=
              (hFoldrMax ratios).2 _ hrat_mem
            have hrat_lt : |inner ℝ v v₀| / |inner ℝ v d| < M_rat := by dsimp only [M_rat]; linarith
            have hmul_lt : |inner ℝ v v₀| < M_rat * |inner ℝ v d| := (div_lt_iff₀ hvd_abs).mp hrat_lt
            have ht_lt : t * |inner ℝ v v₀| < |inner ℝ v d| := by
              dsimp only [t]
              rw [one_div_mul_eq_div, div_lt_iff₀ hM_pos, mul_comm]
              exact hmul_lt
            intro hZero
            rw [inner_add_right, inner_smul_right] at hZero
            have heq : inner ℝ v d = -(t * inner ℝ v v₀) := by linarith
            have habs : |inner ℝ v d| = t * |inner ℝ v v₀| := by
              rw [heq, abs_neg, abs_mul, abs_of_pos ht_pos]
            linarith
        · exact ⟨d, fun v hv => by
            rcases List.mem_cons.mp hv with rfl | hmem
            · exact hvd0
            · exact hd v hmem⟩

    let chambers_all : Finset (ArrSign planes_2d.length) :=
      @Finset.filter _ (fun τ => arrRank planes_2d τ = 3)
        (Classical.decPred _) (arrRealizable planes_2d 1)

    have hChNe : chambers_all.Nonempty := by
      obtain ⟨d, hd_raw⟩ := hAvoidVec3D (planes_2d.map Prod.fst) (by
        intro v hv
        rcases List.mem_map.mp hv with ⟨P, hP, rfl⟩
        exact hHasGrid.2.2.1 P hP)
      have hd : ∀ P ∈ planes_2d, inner ℝ P.1 d ≠ 0 :=
        fun P hP => hd_raw P.1 (List.mem_map_of_mem hP)
      let D_norm : ℝ := max 1 (max (|d 0|) (max (|d 1|) (|d 2|)))
      have hD_ge1 : 1 ≤ D_norm := le_max_left _ _
      have hD_pos : 0 < D_norm := by linarith
      let M : ℕ := planes_2d.length
      let t_of : Fin (M + 1) → ℝ := fun r => ((r.val + 1 : ℝ) / (2 * (M + 2 : ℝ))) / D_norm
      let y_of : Fin (M + 1) → R3 := fun r => (t_of r) • d
      have hex_r : ∃ r : Fin (M + 1), ∀ P ∈ planes_2d, inner ℝ P.1 (y_of r) ≠ P.2 := by
        by_contra hAllBad
        push_neg at hAllBad
        have hBadIdx : ∀ r : Fin (M + 1), ∃ k : Fin M,
            inner ℝ (planes_2d[k.val]'k.isLt).1 (y_of r) = (planes_2d[k.val]'k.isLt).2 := by
          intro r
          obtain ⟨P, hP, hEq⟩ := hAllBad r
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hP
          exact ⟨⟨k, hk⟩, hEq⟩
        let f_bad : Fin (M + 1) → Fin M := fun r => Classical.choose (hBadIdx r)
        obtain ⟨r₁, r₂, hr_ne, hf_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f_bad (by simp)
        let k := f_bad r₁
        let P := planes_2d[k.val]'k.isLt
        have hEq1 : inner ℝ P.1 (y_of r₁) = P.2 := Classical.choose_spec (hBadIdx r₁)
        have hEq2 : inner ℝ P.1 (y_of r₂) = P.2 := by
          have hspec := Classical.choose_spec (hBadIdx r₂)
          change inner ℝ (planes_2d[(f_bad r₂).val]'(f_bad r₂).isLt).1 (y_of r₂) =
            (planes_2d[(f_bad r₂).val]'(f_bad r₂).isLt).2 at hspec
          simpa only [← hf_eq] using hspec
        rw [inner_smul_right] at hEq1 hEq2
        have hDiff : (t_of r₁ - t_of r₂) * inner ℝ P.1 d = 0 := by linarith
        have ht_eq : t_of r₁ = t_of r₂ := by
          rcases mul_eq_zero.mp hDiff with h1 | h2
          · linarith
          · exact False.elim (hd P (List.getElem_mem k.isLt) h2)
        have hdiv1 : ((r₁.val + 1 : ℝ) / (2 * (M + 2 : ℝ))) = ((r₂.val + 1 : ℝ) / (2 * (M + 2 : ℝ))) :=
          (div_left_inj' (ne_of_gt hD_pos)).mp ht_eq
        have h2M_pos : (0 : ℝ) < 2 * (M + 2 : ℝ) := by positivity
        have hnum : (r₁.val : ℝ) + 1 = (r₂.val : ℝ) + 1 :=
          (div_left_inj' (ne_of_gt h2M_pos)).mp hdiv1
        have hval : r₁.val = r₂.val := by exact_mod_cast (by linarith : (r₁.val : ℝ) = (r₂.val : ℝ))
        exact hr_ne (Fin.ext hval)
      obtain ⟨r, hr_avoid⟩ := hex_r
      let y := y_of r
      have ht_pos : 0 < t_of r :=
        div_pos (div_pos (by positivity) (by positivity)) hD_pos
      have ht_le : t_of r ≤ (1 / 2) / D_norm := by
        dsimp only [t_of]
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hD_pos)
        rw [div_le_iff₀ (by positivity)]
        have hr_lt : r.val < M + 1 := r.isLt
        have hr_le : (r.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hr_lt
        linarith
      have hy_cube : y ∈ closedCube3 1 := by
        intro i
        change |(t_of r) * d i| ≤ 1
        rw [abs_mul, abs_of_pos ht_pos]
        have hdi_le : |d i| ≤ D_norm := by
          fin_cases i
          · exact le_trans (le_max_left _ _) (le_max_right _ _)
          · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
          · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
        have hmul : t_of r * |d i| ≤ ((1 / 2) / D_norm) * D_norm :=
          mul_le_mul ht_le hdi_le (abs_nonneg _) (div_nonneg (by norm_num) (le_of_lt hD_pos))
        rw [div_mul_cancel₀ _ (ne_of_gt hD_pos)] at hmul
        linarith
      let σ := arrPtSign planes_2d y
      have hσ_real : σ ∈ arrRealizable planes_2d 1 := (hC4 y hy_cube).1
      have hσ_ne1 : ∀ i : Fin planes_2d.length, σ i ≠ 1 := by
        intro i
        dsimp only [σ, arrPtSign]
        have hne := hr_avoid (planes_2d[i.val]'i.isLt) (List.getElem_mem i.isLt)
        by_cases hlt : inner ℝ (planes_2d[i.val]'i.isLt).1 y < (planes_2d[i.val]'i.isLt).2
        · rw [if_pos hlt]; decide
        · rw [if_neg hlt, if_neg hne]; decide
      have hσ_rk : arrRank planes_2d σ = 3 := by
        let e3 : (arrDirSubmod planes_2d σ) ≃ₗ[ℝ] (ℝ × (ℝ × ℝ)) :=
          { toFun := fun v => (v.1 0, (v.1 1, v.1 2))
            map_add' := fun u v => by ext <;> rfl
            map_smul' := fun c u => by ext <;> rfl
            invFun := fun q => ⟨BraidClosure.mkR3 q.1 q.2.1 q.2.2, fun i hi => False.elim (hσ_ne1 i hi)⟩
            left_inv := fun v => by
              ext i
              fin_cases i
              · exact (hmk (v.1 0) (v.1 1) (v.1 2)).1
              · exact (hmk (v.1 0) (v.1 1) (v.1 2)).2.1
              · exact (hmk (v.1 0) (v.1 1) (v.1 2)).2.2
            right_inv := fun q =>
              Prod.ext (hmk q.1 q.2.1 q.2.2).1
                (Prod.ext (hmk q.1 q.2.1 q.2.2).2.1 (hmk q.1 q.2.1 q.2.2).2.2) }
        dsimp only [arrRank]
        rw [e3.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
      exact ⟨σ, (hMemFilter _ _ _).mpr ⟨hσ_real, hσ_rk⟩⟩

    have hChSpec : ∀ τ ∈ chambers_all, τ ∈ arrRealizable planes_2d 1 ∧ arrRank planes_2d τ = 3 :=
      fun τ hτ => (hMemFilter _ _ _).mp hτ

    let K := arrBuildCombMan3 planes_2d 1 chambers_all
    have hK_spec := hC21 chambers_all hChNe hChSpec
    rcases hK_spec with ⟨hK_act, hK_injVert, hK_imgUniv, hK_pos, _hK_tetsNe, _hK_nodup,
      _hK_vMem, hK_detPos, hK_injGeom, _hK_carrierEq, _hK_newBdry, _hK_oldBdry, hK_tetMap, hK_face2⟩
    let waistFaces2 : Finset (ArrSign planes_2d.length) :=
      @Finset.filter _ (fun τ₂ =>
        let b := arrBary planes_2d 1 τ₂
        arrRank planes_2d τ₂ = 2 ∧
        b 2 = 0 ∧ 0 < b 0 ∧ b 0 < 1 ∧ -(1 / 2 : ℝ) < b 1 ∧ b 1 < 1 / 2)
        (Classical.decPred _) (arrRealizable planes_2d 1)

    let waistFlags2 : Finset (ArrSign planes_2d.length × ArrSign planes_2d.length × ArrSign planes_2d.length) :=
      @Finset.filter _ (fun F =>
        F.1 ∈ arrRealizable planes_2d 1 ∧
        F.2.1 ∈ arrRealizable planes_2d 1 ∧
        F.2.2 ∈ waistFaces2 ∧
        arrRank planes_2d F.1 = 0 ∧
        arrRank planes_2d F.2.1 = 1 ∧
        arrSignLe F.1 F.2.1 ∧
        arrSignLe F.2.1 F.2.2)
        (Classical.decPred _) Finset.univ

    let bTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
      waistFlags2.toList.map (chsMkTri2 planes_2d)

    have hWaistFaceProps : ∀ τ₂ ∈ waistFaces2,
        τ₂ ∈ arrRealizable planes_2d 1 ∧
        arrRank planes_2d τ₂ = 2 ∧
        (∃ τ₃ ∈ chambers_all, arrSignLe τ₂ τ₃) ∧
        τ₂ ∈ arrActiveVerts planes_2d 1 chambers_all ∧
        (∀ x ∈ arrClosedFace planes_2d 1 τ₂,
          x 2 = 0 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ -(1 / 2 : ℝ) ≤ x 1 ∧ x 1 ≤ 1 / 2) := by
      intro τ₂ hτ₂_mem
      rcases (hMemFilter _ _ _).mp hτ₂_mem with
        ⟨hτ₂_real, hτ₂_rk, hb2_z, hb2_x0, hb2_x1, hb2_y0, hb2_y1⟩
      let b₂ := arrBary planes_2d 1 τ₂
      have hb₂_rel : b₂ ∈ arrRelInt planes_2d 1 τ₂ := (hC10 τ₂ hτ₂_real).2.2.1
      have hb₂_open : b₂ ∈ openCube3 1 := by
        intro i
        fin_cases i
        · change |b₂ 0| < 1; exact abs_lt.mpr ⟨by linarith [hb2_x0], by linarith [hb2_x1]⟩
        · change |b₂ 1| < 1; exact abs_lt.mpr ⟨by linarith [hb2_y0], by linarith [hb2_y1]⟩
        · change |b₂ 2| < 1; rw [hb2_z]; norm_num
      have hCard2 := hC20 τ₂ hτ₂_real hτ₂_rk hb₂_open
      have hAboveNe : (@Finset.filter _ (fun τ₃ : ArrSign planes_2d.length =>
          arrRank planes_2d τ₃ = 3 ∧ arrSignLe τ₂ τ₃)
          (Classical.decPred _) (arrRealizable planes_2d 1)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨τ₃, hτ₃_filt⟩ := hAboveNe
      rcases (hMemFilter _ _ _).mp hτ₃_filt with ⟨hτ₃_real, hτ₃_rk, hle23⟩
      have hτ₃_ch : τ₃ ∈ chambers_all := (hMemFilter _ _ _).mpr ⟨hτ₃_real, hτ₃_rk⟩
      have hτ₂_act : τ₂ ∈ arrActiveVerts planes_2d 1 chambers_all :=
        (hK_act τ₂).mpr ⟨hτ₂_real, τ₃, hτ₃_ch, hle23⟩
      refine ⟨hτ₂_real, hτ₂_rk, ⟨τ₃, hτ₃_ch, hle23⟩, hτ₂_act, ?_⟩
      intro x hx
      have hz_le : x 2 ≤ 0 := by
        have h := (hPlaneTransfer _ hMemZ0 τ₂ hτ₂_real b₂ hb₂_rel).1
          (by rw [hInner, (hmk 0 0 1).1, (hmk 0 0 1).2.1, (hmk 0 0 1).2.2]; linarith [hb2_z]) x hx
        rw [hInner, (hmk 0 0 1).1, (hmk 0 0 1).2.1, (hmk 0 0 1).2.2] at h
        linarith
      have hz_ge : 0 ≤ x 2 := by
        have h := (hPlaneTransfer _ hMemZ0 τ₂ hτ₂_real b₂ hb₂_rel).2.1
          (by rw [hInner, (hmk 0 0 1).1, (hmk 0 0 1).2.1, (hmk 0 0 1).2.2]; linarith [hb2_z]) x hx
        rw [hInner, (hmk 0 0 1).1, (hmk 0 0 1).2.1, (hmk 0 0 1).2.2] at h
        linarith
      have hx0_ge : 0 ≤ x 0 := by
        have h := (hPlaneTransfer _ hMemX0 τ₂ hτ₂_real b₂ hb₂_rel).2.1
          (by rw [hInner, (hmk 1 0 0).1, (hmk 1 0 0).2.1, (hmk 1 0 0).2.2]; linarith [hb2_x0]) x hx
        rw [hInner, (hmk 1 0 0).1, (hmk 1 0 0).2.1, (hmk 1 0 0).2.2] at h
        linarith
      have hx1_le : x 0 ≤ 1 := by
        have h := (hPlaneTransfer _ hMemX1 τ₂ hτ₂_real b₂ hb₂_rel).1
          (by rw [hInner, (hmk 1 0 0).1, (hmk 1 0 0).2.1, (hmk 1 0 0).2.2]; linarith [hb2_x1]) x hx
        rw [hInner, (hmk 1 0 0).1, (hmk 1 0 0).2.1, (hmk 1 0 0).2.2] at h
        linarith
      have hy0_ge : -(1 / 2 : ℝ) ≤ x 1 := by
        have h := (hPlaneTransfer _ hMemYm τ₂ hτ₂_real b₂ hb₂_rel).2.1
          (by rw [hInner, (hmk 0 1 0).1, (hmk 0 1 0).2.1, (hmk 0 1 0).2.2]; linarith [hb2_y0]) x hx
        rw [hInner, (hmk 0 1 0).1, (hmk 0 1 0).2.1, (hmk 0 1 0).2.2] at h
        linarith
      have hy1_le : x 1 ≤ 1 / 2 := by
        have h := (hPlaneTransfer _ hMemYp τ₂ hτ₂_real b₂ hb₂_rel).1
          (by rw [hInner, (hmk 0 1 0).1, (hmk 0 1 0).2.1, (hmk 0 1 0).2.2]; linarith [hb2_y1]) x hx
        rw [hInner, (hmk 0 1 0).1, (hmk 0 1 0).2.1, (hmk 0 1 0).2.2] at h
        linarith
      exact ⟨le_antisymm hz_le hz_ge, hx0_ge, hx1_le, hy0_ge, hy1_le⟩

    have hFlagTetLift : ∀ F ∈ waistFlags2,
        (arrBary planes_2d 1 F.1) 2 = 0 ∧
        (arrBary planes_2d 1 F.2.1) 2 = 0 ∧
        (arrBary planes_2d 1 F.2.2) 2 = 0 ∧
        det2D ((arrBary planes_2d 1 F.2.1 0, arrBary planes_2d 1 F.2.1 1) -
               (arrBary planes_2d 1 F.1 0, arrBary planes_2d 1 F.1 1))
              ((arrBary planes_2d 1 F.2.2 0, arrBary planes_2d 1 F.2.2 1) -
               (arrBary planes_2d 1 F.1 0, arrBary planes_2d 1 F.1 1)) ≠ 0 ∧
        ∃ (v₀ v₁ v₂ v₃ : Fin K.n) (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
          v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₁ ≠ v₂ ∧
          arrVertOf planes_2d 1 chambers_all v₀ = F.1 ∧
          arrVertOf planes_2d 1 chambers_all v₁ = F.2.1 ∧
          arrVertOf planes_2d 1 chambers_all v₂ = F.2.2 ∧
          K.pos v₀ = arrBary planes_2d 1 F.1 ∧
          K.pos v₁ = arrBary planes_2d 1 F.2.1 ∧
          K.pos v₂ = arrBary planes_2d 1 F.2.2 ∧
          t ∈ K.tets ∧
          tetFinset t = {v₀, v₁, v₂, v₃} := by
      intro F hF_mem
      classical
      rcases (hMemFilter _ _ _).mp hF_mem with
        ⟨_, hF0_real, hF1_real, hF2_waist, hF0_rk, hF1_rk, hle01, hle12⟩
      obtain ⟨hF2_real, hF2_rk, ⟨τ₃, hτ₃_ch, hle23⟩, _, hF2_box⟩ := hWaistFaceProps F.2.2 hF2_waist
      rcases hChSpec τ₃ hτ₃_ch with ⟨hτ₃_real, hτ₃_rk⟩
      have hle02 : arrSignLe F.1 F.2.2 := hC2 _ _ _ hle01 hle12
      have hle03 : arrSignLe F.1 τ₃ := hC2 _ _ _ hle02 hle23
      have hle13 : arrSignLe F.2.1 τ₃ := hC2 _ _ _ hle12 hle23
      let b₀ := arrBary planes_2d 1 F.1
      let b₁ := arrBary planes_2d 1 F.2.1
      let b₂ := arrBary planes_2d 1 F.2.2
      let b₃ := arrBary planes_2d 1 τ₃
      have hb₀_in2 : b₀ ∈ arrClosedFace planes_2d 1 F.2.2 :=
        (hC6 F.1 hF0_real F.2.2 hF2_real).mpr hle02 (hRelSubClosed F.1 hF0_real (hC10 F.1 hF0_real).2.2.1)
      have hb₁_in2 : b₁ ∈ arrClosedFace planes_2d 1 F.2.2 :=
        (hC6 F.2.1 hF1_real F.2.2 hF2_real).mpr hle12 (hRelSubClosed F.2.1 hF1_real (hC10 F.2.1 hF1_real).2.2.1)
      have hb₂_in2 : b₂ ∈ arrClosedFace planes_2d 1 F.2.2 :=
        hRelSubClosed F.2.2 hF2_real (hC10 F.2.2 hF2_real).2.2.1
      have hb₀_z : b₀ 2 = 0 := (hF2_box b₀ hb₀_in2).1
      have hb₁_z : b₁ 2 = 0 := (hF2_box b₁ hb₁_in2).1
      have hb₂_z : b₂ 2 = 0 := (hF2_box b₂ hb₂_in2).1
      have hAct0 : F.1 ∈ arrActiveVerts planes_2d 1 chambers_all := (hK_act F.1).mpr ⟨hF0_real, τ₃, hτ₃_ch, hle03⟩
      have hAct1 : F.2.1 ∈ arrActiveVerts planes_2d 1 chambers_all := (hK_act F.2.1).mpr ⟨hF1_real, τ₃, hτ₃_ch, hle13⟩
      have hAct2 : F.2.2 ∈ arrActiveVerts planes_2d 1 chambers_all := (hK_act F.2.2).mpr ⟨hF2_real, τ₃, hτ₃_ch, hle23⟩
      have hAct3 : τ₃ ∈ arrActiveVerts planes_2d 1 chambers_all := (hK_act τ₃).mpr ⟨hτ₃_real, τ₃, hτ₃_ch, hC1 τ₃⟩
      rw [← hK_imgUniv] at hAct0 hAct1 hAct2 hAct3
      rcases Finset.mem_image.mp hAct0 with ⟨v₀, _, hv₀⟩
      rcases Finset.mem_image.mp hAct1 with ⟨v₁, _, hv₁⟩
      rcases Finset.mem_image.mp hAct2 with ⟨v₂, _, hv₂⟩
      rcases Finset.mem_image.mp hAct3 with ⟨v₃, _, hv₃⟩
      have hv01 : v₀ ≠ v₁ := fun h => by
        have hEq : F.1 = F.2.1 := by rw [← hv₀, ← hv₁, h]
        have := congr_arg (arrRank planes_2d) hEq; omega
      have hv02 : v₀ ≠ v₂ := fun h => by
        have hEq : F.1 = F.2.2 := by rw [← hv₀, ← hv₂, h]
        have := congr_arg (arrRank planes_2d) hEq; omega
      have hv03 : v₀ ≠ v₃ := fun h => by
        have hEq : F.1 = τ₃ := by rw [← hv₀, ← hv₃, h]
        have := congr_arg (arrRank planes_2d) hEq; omega
      have hv12 : v₁ ≠ v₂ := fun h => by
        have hEq : F.2.1 = F.2.2 := by rw [← hv₁, ← hv₂, h]
        have := congr_arg (arrRank planes_2d) hEq; omega
      have hv13 : v₁ ≠ v₃ := fun h => by
        have hEq : F.2.1 = τ₃ := by rw [← hv₁, ← hv₃, h]
        have := congr_arg (arrRank planes_2d) hEq; omega
      have hv23 : v₂ ≠ v₃ := fun h => by
        have hEq : F.2.2 = τ₃ := by rw [← hv₂, ← hv₃, h]
        have := congr_arg (arrRank planes_2d) hEq; omega
      let s : Finset (Fin K.n) := {v₀, v₁, v₂, v₃}
      have hs_card : s.card = 4 := by
        simp [s, hv01, hv02, hv03, hv12, hv13, hv23]
      have hFlag4 : (F.1, F.2.1, F.2.2, τ₃) ∈ arrFlags planes_2d 1 chambers_all := by
        refine (hMemFilter _ _ _).mpr ⟨Finset.mem_univ _, ?_⟩
        exact ⟨hF0_real, hF1_real, hF2_real, hτ₃_ch, hF0_rk, hF1_rk, hF2_rk, hτ₃_rk, hle01, hle12, hle23⟩
      have hs_img : s.image (arrVertOf planes_2d 1 chambers_all) = {F.1, F.2.1, F.2.2, τ₃} := by
        dsimp only [s]
        simp only [Finset.image_insert, Finset.image_singleton, hv₀, hv₁, hv₂, hv₃]
      have hs_mem : s ∈ K.tets.map tetFinset :=
        (hK_tetMap s).mpr ⟨hs_card, (F.1, F.2.1, F.2.2, τ₃), hFlag4, hs_img⟩
      rcases List.mem_map.mp hs_mem with ⟨t, ht_mem, ht_eq⟩
      have hpos0 : K.pos v₀ = b₀ := by rw [(hK_pos v₀).2, hv₀]
      have hpos1 : K.pos v₁ = b₁ := by rw [(hK_pos v₁).2, hv₁]
      have hpos2 : K.pos v₂ = b₂ := by rw [(hK_pos v₂).2, hv₂]
      have hpos3 : K.pos v₃ = b₃ := by rw [(hK_pos v₃).2, hv₃]
      have hDet2Ne : det2D ((b₁ 0, b₁ 1) - (b₀ 0, b₀ 1)) ((b₂ 0, b₂ 1) - (b₀ 0, b₀ 1)) ≠ 0 := by
        intro hDet0
        have hb01_ne : (b₁ 0, b₁ 1) ≠ (b₀ 0, b₀ 1) := by
          intro hEq2D
          have hbEq : arrBary planes_2d 1 F.2.1 = arrBary planes_2d 1 F.1 := by
            ext i
            fin_cases i
            · exact congr_arg Prod.fst hEq2D
            · exact congr_arg Prod.snd hEq2D
            · exact hb₁_z.trans hb₀_z.symm
          have hb₀_rel := (hC10 F.1 hF0_real).2.2.1
          have hb₁_rel := (hC10 F.2.1 hF1_real).2.2.1
          have hSignEq : F.1 = F.2.1 := by rw [← hb₀_rel.2, ← hb₁_rel.2, hbEq]
          have := congr_arg (arrRank planes_2d) hSignEq
          omega
        have hex_c : ∃ c : ℝ, b₂ = b₀ + c • (b₁ - b₀) := by
          dsimp only [det2D, Prod.fst_sub, Prod.snd_sub] at hDet0
          by_cases hx_ne : b₁ 0 - b₀ 0 ≠ 0
          · refine ⟨(b₂ 0 - b₀ 0) / (b₁ 0 - b₀ 0), ?_⟩
            ext i
            fin_cases i
            · change b₂ 0 = b₀ 0 + ((b₂ 0 - b₀ 0) / (b₁ 0 - b₀ 0)) * (b₁ 0 - b₀ 0)
              rw [div_mul_cancel₀ _ hx_ne]; ring
            · change b₂ 1 = b₀ 1 + ((b₂ 0 - b₀ 0) / (b₁ 0 - b₀ 0)) * (b₁ 1 - b₀ 1)
              refine mul_right_cancel₀ hx_ne ?_
              calc b₂ 1 * (b₁ 0 - b₀ 0)
                  = b₀ 1 * (b₁ 0 - b₀ 0) + (b₂ 0 - b₀ 0) * (b₁ 1 - b₀ 1) := by linarith
                _ = (b₀ 1 + (b₂ 0 - b₀ 0) / (b₁ 0 - b₀ 0) * (b₁ 1 - b₀ 1)) * (b₁ 0 - b₀ 0) := by
                    rw [add_mul, mul_right_comm _ (b₁ 1 - b₀ 1) (b₁ 0 - b₀ 0), div_mul_cancel₀ _ hx_ne]
            · change b₂ 2 = b₀ 2 + ((b₂ 0 - b₀ 0) / (b₁ 0 - b₀ 0)) * (b₁ 2 - b₀ 2)
              rw [hb₀_z, hb₁_z, hb₂_z]; ring
          · push_neg at hx_ne
            have hy_ne : b₁ 1 - b₀ 1 ≠ 0 := by
              intro hy0
              exact hb01_ne (Prod.ext (by linarith) (by linarith))
            refine ⟨(b₂ 1 - b₀ 1) / (b₁ 1 - b₀ 1), ?_⟩
            ext i
            fin_cases i
            · change b₂ 0 = b₀ 0 + ((b₂ 1 - b₀ 1) / (b₁ 1 - b₀ 1)) * (b₁ 0 - b₀ 0)
              have hprod0 : (b₁ 1 - b₀ 1) * (b₂ 0 - b₀ 0) = 0 := by
                rw [hx_ne, zero_mul, zero_sub, neg_eq_zero] at hDet0
                exact hDet0
              have hx2 : b₂ 0 - b₀ 0 = 0 := (mul_eq_zero.mp hprod0).resolve_left hy_ne
              rw [hx_ne, mul_zero, add_zero]
              linarith
            · change b₂ 1 = b₀ 1 + ((b₂ 1 - b₀ 1) / (b₁ 1 - b₀ 1)) * (b₁ 1 - b₀ 1)
              rw [div_mul_cancel₀ _ hy_ne]; ring
            · change b₂ 2 = b₀ 2 + ((b₂ 1 - b₀ 1) / (b₁ 1 - b₀ 1)) * (b₁ 2 - b₀ 2)
              rw [hb₀_z, hb₁_z, hb₂_z]; ring
        obtain ⟨c, hc_b₂⟩ := hex_c
        let w_dir : R3 := b₁ - b₀
        let z_dir : R3 := b₃ - b₀
        have hSpan : ∀ u ∈ tetFinset t, ∃ a d_c : ℝ, K.pos u = b₀ + a • w_dir + d_c • z_dir := by
          intro u hu
          rw [ht_eq] at hu
          simp only [s, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · exact ⟨0, 0, by rw [hpos0]; simp⟩
          · exact ⟨1, 0, by rw [hpos1]; dsimp only [w_dir]; simp⟩
          · exact ⟨c, 0, by rw [hpos2, hc_b₂]; dsimp only [w_dir]; simp⟩
          · exact ⟨0, 1, by rw [hpos3]; dsimp only [z_dir]; simp⟩
        obtain ⟨a0, d0, h0_eq⟩ := hSpan t.1 (by simp [tetFinset])
        obtain ⟨a1, d1, h1_eq⟩ := hSpan t.2.1 (by simp [tetFinset])
        obtain ⟨a2, d2, h2_eq⟩ := hSpan t.2.2.1 (by simp [tetFinset])
        obtain ⟨a3, d3, h3_eq⟩ := hSpan t.2.2.2 (by simp [tetFinset])
        have hDet3Zero : det3Vec (K.pos t.2.1 - K.pos t.1) (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1) = 0 := by
          have hd1 : K.pos t.2.1 - K.pos t.1 = (a1 - a0) • w_dir + (d1 - d0) • z_dir := by
            rw [h1_eq, h0_eq]; module
          have hd2 : K.pos t.2.2.1 - K.pos t.1 = (a2 - a0) • w_dir + (d2 - d0) • z_dir := by
            rw [h2_eq, h0_eq]; module
          have hd3 : K.pos t.2.2.2 - K.pos t.1 = (a3 - a0) • w_dir + (d3 - d0) • z_dir := by
            rw [h3_eq, h0_eq]; module
          rw [hd1, hd2, hd3]
          dsimp only [det3Vec]
          change ((a1 - a0) * w_dir 0 + (d1 - d0) * z_dir 0) *
              (((a2 - a0) * w_dir 1 + (d2 - d0) * z_dir 1) * ((a3 - a0) * w_dir 2 + (d3 - d0) * z_dir 2) -
               ((a2 - a0) * w_dir 2 + (d2 - d0) * z_dir 2) * ((a3 - a0) * w_dir 1 + (d3 - d0) * z_dir 1)) -
            ((a1 - a0) * w_dir 1 + (d1 - d0) * z_dir 1) *
              (((a2 - a0) * w_dir 0 + (d2 - d0) * z_dir 0) * ((a3 - a0) * w_dir 2 + (d3 - d0) * z_dir 2) -
               ((a2 - a0) * w_dir 2 + (d2 - d0) * z_dir 2) * ((a3 - a0) * w_dir 0 + (d3 - d0) * z_dir 0)) +
            ((a1 - a0) * w_dir 2 + (d1 - d0) * z_dir 2) *
              (((a2 - a0) * w_dir 0 + (d2 - d0) * z_dir 0) * ((a3 - a0) * w_dir 1 + (d3 - d0) * z_dir 1) -
               ((a2 - a0) * w_dir 1 + (d2 - d0) * z_dir 1) * ((a3 - a0) * w_dir 0 + (d3 - d0) * z_dir 0)) = 0
          ring
        have hPos := hK_detPos t ht_mem
        linarith
      exact ⟨hb₀_z, hb₁_z, hb₂_z, hDet2Ne, v₀, v₁, v₂, v₃, t,
        hv01, hv02, hv12, hv₀, hv₁, hv₂, hpos0, hpos1, hpos2, ht_mem, ht_eq⟩

    have hB1_flag : ∀ F ∈ waistFlags2,
        0 < det2D ((chsMkTri2 planes_2d F).2.1 - (chsMkTri2 planes_2d F).1)
                  ((chsMkTri2 planes_2d F).2.2 - (chsMkTri2 planes_2d F).1) := by
      intro F hF
      obtain ⟨_, _, _, hDetNe, _⟩ := hFlagTetLift F hF
      dsimp only [chsMkTri2]
      split_ifs with hdec
      · exact @of_decide_eq_true _ (Classical.propDecidable _) hdec
      · have hnot : ¬ (0 < det2D ((arrBary planes_2d 1 F.2.1 0, arrBary planes_2d 1 F.2.1 1) -
                                   (arrBary planes_2d 1 F.1 0, arrBary planes_2d 1 F.1 1))
                                  ((arrBary planes_2d 1 F.2.2 0, arrBary planes_2d 1 F.2.2 1) -
                                   (arrBary planes_2d 1 F.1 0, arrBary planes_2d 1 F.1 1))) :=
          @of_decide_eq_false _ (Classical.propDecidable _) (eq_false_of_ne_true hdec)
        have hlt : det2D ((arrBary planes_2d 1 F.2.1 0, arrBary planes_2d 1 F.2.1 1) -
                           (arrBary planes_2d 1 F.1 0, arrBary planes_2d 1 F.1 1))
                          ((arrBary planes_2d 1 F.2.2 0, arrBary planes_2d 1 F.2.2 1) -
                           (arrBary planes_2d 1 F.1 0, arrBary planes_2d 1 F.1 1)) < 0 :=
          lt_of_le_of_ne (le_of_not_gt hnot) hDetNe
        dsimp only [det2D, Prod.fst_sub, Prod.snd_sub] at hlt ⊢
        linarith

    refine ⟨bTris, ?_, ?_, ?_, ?_⟩
    · intro T hT
      rcases List.mem_map.mp hT with ⟨F, hF_list, rfl⟩
      exact hB1_flag F (Finset.mem_toList.mp hF_list)
    · intro i j hij
      rw [Set.disjoint_left]
      intro p hp_i hp_j
      let L_flags := waistFlags2.toList
      have hLen : bTris.length = L_flags.length := List.length_map _
      let F_i := L_flags[i.val]'(hLen ▸ i.isLt)
      let F_j := L_flags[j.val]'(hLen ▸ j.isLt)
      have hFi_mem : F_i ∈ waistFlags2 := Finset.mem_toList.mp (List.getElem_mem _)
      have hFj_mem : F_j ∈ waistFlags2 := Finset.mem_toList.mp (List.getElem_mem _)
      have hTi_eq : bTris[i] = chsMkTri2 planes_2d F_i := by simp [bTris, L_flags, F_i]
      have hTj_eq : bTris[j] = chsMkTri2 planes_2d F_j := by simp [bTris, L_flags, F_j]
      rw [hTi_eq] at hp_i
      rw [hTj_eq] at hp_j
      have hCarrierLift : ∀ F ∈ waistFlags2, p ∈ interior (triHull2D (chsMkTri2 planes_2d F)) →
          ∃ w : Fin K.n → ℝ, w ∈ K.carrier ∧
            K.geomMap w = BraidClosure.mkR3 p.1 p.2 0 ∧
            (∀ u : Fin K.n, 0 < w u ↔
              arrVertOf planes_2d 1 chambers_all u ∈ ({F.1, F.2.1, F.2.2} : Set (ArrSign planes_2d.length))) := by
        intro F hF hp_F
        classical
        obtain ⟨hb₀_z, hb₁_z, hb₂_z, _, v₀, v₁, v₂, v₃, t, hv01, hv02, hv12,
          hv₀, hv₁, hv₂, hpos0, hpos1, hpos2, ht_mem, ht_eq⟩ := hFlagTetLift F hF
        obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hcomb⟩ :=
          hBaryInterior (chsMkTri2 planes_2d F) (hB1_flag F hF) p hp_F
        let p₀ : ℝ × ℝ := (arrBary planes_2d 1 F.1 0, arrBary planes_2d 1 F.1 1)
        let p₁ : ℝ × ℝ := (arrBary planes_2d 1 F.2.1 0, arrBary planes_2d 1 F.2.1 1)
        let p₂ : ℝ × ℝ := (arrBary planes_2d 1 F.2.2 0, arrBary planes_2d 1 F.2.2 1)
        have hex_c : ∃ c₀ c₁ c₂ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧ c₀ + c₁ + c₂ = 1 ∧
            c₀ • p₀ + c₁ • p₁ + c₂ • p₂ = p := by
          dsimp only [chsMkTri2] at hcomb
          split_ifs at hcomb with hdec
          · exact ⟨α, β, γ, hα, hβ, hγ, hsum, hcomb⟩
          · refine ⟨α, γ, β, hα, hγ, hβ, by linarith, ?_⟩
            calc α • p₀ + γ • p₁ + β • p₂ = α • p₀ + β • p₂ + γ • p₁ := by abel
              _ = p := hcomb
        obtain ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hc_sum, hc_p⟩ := hex_c
        let w : Fin K.n → ℝ := fun u =>
          (if u = v₀ then c₀ else 0) + (if u = v₁ then c₁ else 0) + (if u = v₂ then c₂ else 0)
        have hw_nonneg : ∀ u : Fin K.n, 0 ≤ w u := by
          intro u; dsimp only [w]
          have h0 : 0 ≤ (if u = v₀ then c₀ else 0) := by split_ifs <;> linarith
          have h1 : 0 ≤ (if u = v₁ then c₁ else 0) := by split_ifs <;> linarith
          have h2 : 0 ≤ (if u = v₂ then c₂ else 0) := by split_ifs <;> linarith
          linarith
        have hw_sum : ∑ u : Fin K.n, w u = 1 := by
          dsimp only [w]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          exact hc_sum
        have hw_supp : ∀ u : Fin K.n, u ∉ tetFinset t → w u = 0 := by
          intro u hu
          rw [ht_eq] at hu
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
          dsimp only [w]
          rw [if_neg hu.1, if_neg hu.2.1, if_neg hu.2.2.1]
          ring
        have hw_carrier : w ∈ K.carrier := ⟨t, ht_mem, hw_nonneg, hw_sum, hw_supp⟩
        have hw_geom : K.geomMap w = BraidClosure.mkR3 p.1 p.2 0 := by
          dsimp only [CombMan3.geomMap, w]
          simp only [add_smul, ite_smul, zero_smul]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hpos0, hpos1, hpos2]
          ext k
          fin_cases k
          · change c₀ * arrBary planes_2d 1 F.1 0 + c₁ * arrBary planes_2d 1 F.2.1 0 +
                c₂ * arrBary planes_2d 1 F.2.2 0 = (BraidClosure.mkR3 p.1 p.2 0) 0
            rw [(hmk p.1 p.2 0).1]
            exact congr_arg Prod.fst hc_p
          · change c₀ * arrBary planes_2d 1 F.1 1 + c₁ * arrBary planes_2d 1 F.2.1 1 +
                c₂ * arrBary planes_2d 1 F.2.2 1 = (BraidClosure.mkR3 p.1 p.2 0) 1
            rw [(hmk p.1 p.2 0).2.1]
            exact congr_arg Prod.snd hc_p
          · change c₀ * arrBary planes_2d 1 F.1 2 + c₁ * arrBary planes_2d 1 F.2.1 2 +
                c₂ * arrBary planes_2d 1 F.2.2 2 = (BraidClosure.mkR3 p.1 p.2 0) 2
            rw [hb₀_z, hb₁_z, hb₂_z, (hmk p.1 p.2 0).2.2]
            ring
        refine ⟨w, hw_carrier, hw_geom, ?_⟩
        intro u
        constructor
        · intro hpos
          by_cases hu0 : u = v₀
          · subst hu0; rw [hv₀]; simp
          · by_cases hu1 : u = v₁
            · subst hu1; rw [hv₁]; simp
            · by_cases hu2 : u = v₂
              · subst hu2; rw [hv₂]; simp
              · dsimp only [w] at hpos
                rw [if_neg hu0, if_neg hu1, if_neg hu2] at hpos
                linarith
        · intro hmem
          rcases hmem with hEq | hEq | hEq
          · have hu : u = v₀ := hK_injVert (hEq.trans hv₀.symm)
            subst hu; dsimp only [w]
            rw [if_pos rfl, if_neg hv01, if_neg hv02]; linarith
          · have hu : u = v₁ := hK_injVert (hEq.trans hv₁.symm)
            subst hu; dsimp only [w]
            rw [if_neg hv01.symm, if_pos rfl, if_neg hv12]; linarith
          · have hu : u = v₂ := hK_injVert (hEq.trans hv₂.symm)
            subst hu; dsimp only [w]
            rw [if_neg hv02.symm, if_neg hv12.symm, if_pos rfl]; linarith
      obtain ⟨w_i, hw_i_car, hw_i_geom, hw_i_supp⟩ := hCarrierLift F_i hFi_mem hp_i
      obtain ⟨w_j, hw_j_car, hw_j_geom, hw_j_supp⟩ := hCarrierLift F_j hFj_mem hp_j
      have hw_eq : w_i = w_j := hK_injGeom hw_i_car hw_j_car (hw_i_geom.trans hw_j_geom.symm)
      rcases (hMemFilter _ _ _).mp hFi_mem with
        ⟨_, _, _, hFi2_w, hFi0_rk, hFi1_rk, _, _⟩
      rcases (hMemFilter _ _ _).mp hFj_mem with
        ⟨_, _, _, hFj2_w, hFj0_rk, hFj1_rk, _, _⟩
      have hFi2_rk : arrRank planes_2d F_i.2.2 = 2 := (hWaistFaceProps F_i.2.2 hFi2_w).2.1
      have hFj2_rk : arrRank planes_2d F_j.2.2 = 2 := (hWaistFaceProps F_j.2.2 hFj2_w).2.1
      obtain ⟨_, _, _, _, vi₀, vi₁, vi₂, _, _, _, _, _, hvi₀, hvi₁, hvi₂, _, _, _, _, _⟩ := hFlagTetLift F_i hFi_mem
      have hMem0 : F_i.1 ∈ ({F_j.1, F_j.2.1, F_j.2.2} : Set (ArrSign planes_2d.length)) := by
        rw [← hvi₀, ← hw_j_supp vi₀, ← hw_eq, hw_i_supp vi₀, hvi₀]; simp
      have hMem1 : F_i.2.1 ∈ ({F_j.1, F_j.2.1, F_j.2.2} : Set (ArrSign planes_2d.length)) := by
        rw [← hvi₁, ← hw_j_supp vi₁, ← hw_eq, hw_i_supp vi₁, hvi₁]; simp
      have hMem2 : F_i.2.2 ∈ ({F_j.1, F_j.2.1, F_j.2.2} : Set (ArrSign planes_2d.length)) := by
        rw [← hvi₂, ← hw_j_supp vi₂, ← hw_eq, hw_i_supp vi₂, hvi₂]; simp
      have hEq0 : F_i.1 = F_j.1 := by
        rcases hMem0 with h | h | h
        · exact h
        · exfalso; have := congr_arg (arrRank planes_2d) h; omega
        · exfalso; have := congr_arg (arrRank planes_2d) h; omega
      have hEq1 : F_i.2.1 = F_j.2.1 := by
        rcases hMem1 with h | h | h
        · exfalso; have := congr_arg (arrRank planes_2d) h; omega
        · exact h
        · exfalso; have := congr_arg (arrRank planes_2d) h; omega
      have hEq2 : F_i.2.2 = F_j.2.2 := by
        rcases hMem2 with h | h | h
        · exfalso; have := congr_arg (arrRank planes_2d) h; omega
        · exfalso; have := congr_arg (arrRank planes_2d) h; omega
        · exact h
      have hFEq : F_i = F_j := Prod.ext hEq0 (Prod.ext hEq1 hEq2)
      have hNodup : L_flags.Nodup := waistFlags2.nodup_toList
      have hij_val : i.val = j.val := (hNodup.getElem_inj_iff).mp hFEq
      exact hij (Fin.ext hij_val)
    · ext p
      simp only [Set.mem_setOf_eq]
      constructor
      · intro hp
        let xyPlanes : List ((ℝ × ℝ) × ℝ) :=
          (planes_2d.map (fun P => ((P.1 0, P.1 1), P.2))).filter
            (fun l => @decide (l.1 ≠ (0, 0)) (Classical.propDecidable _))
        have hXY_ne : ∀ l ∈ xyPlanes, l.1 ≠ (0, 0) :=
          fun l hl => @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hl).2
        let S_cover : Set R3 := ⋃ τ₂ ∈ waistFaces2, arrClosedFace planes_2d 1 τ₂
        have hS_compact : IsCompact S_cover :=
          waistFaces2.finite_toSet.isCompact_biUnion (fun τ₂ hτ₂ =>
            (hC7 τ₂ (hWaistFaceProps τ₂ hτ₂).1).2.1)
        have hS_closed : IsClosed S_cover := hS_compact.isClosed
        have hp_clos : BraidClosure.mkR3 p.1 p.2 0 ∈ closure S_cover := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          have hp_waist : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) :=
            ⟨hp.1, ⟨by linarith [hp.2.1], hp.2.2⟩⟩
          obtain ⟨q, hq_open, hq_dist, hq_avoid⟩ :=
            hAvoid2D 0 1 (-(1 / 2)) (1 / 2) xyPlanes (by norm_num) (by norm_num) hXY_ne p hp_waist (ε / 2) (by linarith)
          let y : R3 := BraidClosure.mkR3 q.1 q.2 0
          have hy_cube : y ∈ closedCube3 1 := by
            intro k
            fin_cases k
            · change |(BraidClosure.mkR3 q.1 q.2 0) 0| ≤ 1
              rw [(hmk q.1 q.2 0).1]; exact abs_le.mpr ⟨by linarith [hq_open.1.1], by linarith [hq_open.1.2]⟩
            · change |(BraidClosure.mkR3 q.1 q.2 0) 1| ≤ 1
              rw [(hmk q.1 q.2 0).2.1]; exact abs_le.mpr ⟨by linarith [hq_open.2.1], by linarith [hq_open.2.2]⟩
            · change |(BraidClosure.mkR3 q.1 q.2 0) 2| ≤ 1
              rw [(hmk q.1 q.2 0).2.2]; norm_num
          let τ₂ := arrPtSign planes_2d y
          have hτ₂_real : τ₂ ∈ arrRealizable planes_2d 1 := (hC4 y hy_cube).1
          have hy_rel : y ∈ arrRelInt planes_2d 1 τ₂ := (hC4 y hy_cube).2
          have hDirChar : ∀ v : R3, v ∈ arrDirSubmod planes_2d τ₂ ↔ v 2 = 0 := by
            intro v
            constructor
            · intro hv
              have h0 := (hPlaneTransfer _ hMemZ0 τ₂ hτ₂_real y hy_rel).2.2
                (by rw [hInner, (hmk 0 0 1).1, (hmk 0 0 1).2.1, (hmk 0 0 1).2.2, (hmk q.1 q.2 0).2.2]; ring) v hv
              rw [hInner, (hmk 0 0 1).1, (hmk 0 0 1).2.1, (hmk 0 0 1).2.2] at h0
              linarith
            · intro hv2 i hi
              let P := planes_2d[i.val]'i.isLt
              have hy_on : inner ℝ P.1 y = P.2 := by
                dsimp only [τ₂, arrPtSign] at hi
                by_cases hlt : inner ℝ P.1 y < P.2
                · change (if inner ℝ P.1 y < P.2 then (0 : Fin 3) else if inner ℝ P.1 y = P.2 then 1 else 2) = 1 at hi
                  rw [if_pos hlt] at hi; exact absurd hi (by decide)
                · change (if inner ℝ P.1 y < P.2 then (0 : Fin 3) else if inner ℝ P.1 y = P.2 then 1 else 2) = 1 at hi
                  rw [if_neg hlt] at hi
                  by_cases heq : inner ℝ P.1 y = P.2
                  · exact heq
                  · rw [if_neg heq] at hi; exact absurd hi (by decide)
              have hP_xy : P.1 0 = 0 ∧ P.1 1 = 0 := by
                by_contra hne_and
                have hne : (P.1 0, P.1 1) ≠ (0, 0) := by
                  intro hEq0
                  exact hne_and ⟨congr_arg Prod.fst hEq0, congr_arg Prod.snd hEq0⟩
                have hl_mem : ((P.1 0, P.1 1), P.2) ∈ xyPlanes :=
                  List.mem_filter.mpr ⟨List.mem_map_of_mem (List.getElem_mem i.isLt),
                    @decide_eq_true _ (Classical.propDecidable _) hne⟩
                have hav := hq_avoid _ hl_mem
                rw [hInner, (hmk q.1 q.2 0).1, (hmk q.1 q.2 0).2.1, (hmk q.1 q.2 0).2.2, mul_zero, add_zero] at hy_on
                exact hav hy_on
              change inner ℝ P.1 v = 0
              rw [hInner, hP_xy.1, hP_xy.2, hv2]
              ring
          have hτ₂_rk : arrRank planes_2d τ₂ = 2 := by
            let e2 : (arrDirSubmod planes_2d τ₂) ≃ₗ[ℝ] (ℝ × ℝ) :=
              { toFun := fun v => (v.1 0, v.1 1)
                map_add' := fun u v => by ext <;> rfl
                map_smul' := fun c u => by ext <;> rfl
                invFun := fun r => ⟨BraidClosure.mkR3 r.1 r.2 0, (hDirChar _).mpr (hmk r.1 r.2 0).2.2⟩
                left_inv := fun v => by
                  ext k
                  fin_cases k
                  · exact (hmk (v.1 0) (v.1 1) 0).1
                  · exact (hmk (v.1 0) (v.1 1) 0).2.1
                  · exact ((hmk (v.1 0) (v.1 1) 0).2.2).trans ((hDirChar v.1).mp v.2).symm
                right_inv := fun r =>
                  Prod.ext (hmk r.1 r.2 0).1 (hmk r.1 r.2 0).2.1 }
            dsimp only [arrRank]
            rw [e2.finrank_eq, Module.finrank_prod, Module.finrank_self]
          let b₂ := arrBary planes_2d 1 τ₂
          have hb₂_rel : b₂ ∈ arrRelInt planes_2d 1 τ₂ := (hC10 τ₂ hτ₂_real).2.2.1
          have hSameSign : ∀ P ∈ planes_2d,
              (inner ℝ P.1 y < P.2 → inner ℝ P.1 b₂ < P.2) ∧
              (inner ℝ P.1 y = P.2 → inner ℝ P.1 b₂ = P.2) ∧
              (P.2 < inner ℝ P.1 y → P.2 < inner ℝ P.1 b₂) := by
            intro P hP
            obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hP
            let i_p : Fin planes_2d.length := ⟨idx, hidx_lt⟩
            have hEqSgn : arrPtSign planes_2d y i_p = arrPtSign planes_2d b₂ i_p := by
              rw [hb₂_rel.2]
            dsimp only [arrPtSign] at hEqSgn
            rw [hidx_eq] at hEqSgn
            refine ⟨?_, ?_, ?_⟩
            · intro hlt
              have hL : (if inner ℝ P.1 y < P.2 then (0 : Fin 3) else if inner ℝ P.1 y = P.2 then 1 else 2) = 0 := by
                rw [if_pos hlt]
              rw [hL] at hEqSgn
              by_contra hnot
              rw [if_neg hnot] at hEqSgn
              by_cases h2 : inner ℝ P.1 b₂ = P.2
              · rw [if_pos h2] at hEqSgn; exact absurd hEqSgn (by decide)
              · rw [if_neg h2] at hEqSgn; exact absurd hEqSgn (by decide)
            · intro heq
              have hL : (if inner ℝ P.1 y < P.2 then (0 : Fin 3) else if inner ℝ P.1 y = P.2 then 1 else 2) = 1 := by
                rw [if_neg (by linarith), if_pos heq]
              rw [hL] at hEqSgn
              by_cases h1 : inner ℝ P.1 b₂ < P.2
              · rw [if_pos h1] at hEqSgn; exact absurd hEqSgn (by decide)
              · rw [if_neg h1] at hEqSgn
                by_cases h2 : inner ℝ P.1 b₂ = P.2
                · exact h2
                · rw [if_neg h2] at hEqSgn; exact absurd hEqSgn (by decide)
            · intro hgt
              have hL : (if inner ℝ P.1 y < P.2 then (0 : Fin 3) else if inner ℝ P.1 y = P.2 then 1 else 2) = 2 := by
                rw [if_neg (by linarith), if_neg (by linarith)]
              rw [hL] at hEqSgn
              by_cases h1 : inner ℝ P.1 b₂ < P.2
              · rw [if_pos h1] at hEqSgn; exact absurd hEqSgn (by decide)
              · rw [if_neg h1] at hEqSgn
                by_cases h2 : inner ℝ P.1 b₂ = P.2
                · rw [if_pos h2] at hEqSgn; exact absurd hEqSgn (by decide)
                · linarith [lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2)]
          have hb₂_z : b₂ 2 = 0 := by
            have h := (hSameSign _ hMemZ0).2.1
              (by rw [hInner, (hmk 0 0 1).1, (hmk 0 0 1).2.1, (hmk 0 0 1).2.2, (hmk q.1 q.2 0).2.2]; ring)
            rw [hInner, (hmk 0 0 1).1, (hmk 0 0 1).2.1, (hmk 0 0 1).2.2] at h; linarith
          have hb₂_x0 : 0 < b₂ 0 := by
            have h := (hSameSign _ hMemX0).2.2
              (by rw [hInner, (hmk 1 0 0).1, (hmk 1 0 0).2.1, (hmk 1 0 0).2.2, (hmk q.1 q.2 0).1]; linarith [hq_open.1.1])
            rw [hInner, (hmk 1 0 0).1, (hmk 1 0 0).2.1, (hmk 1 0 0).2.2] at h; linarith
          have hb₂_x1 : b₂ 0 < 1 := by
            have h := (hSameSign _ hMemX1).1
              (by rw [hInner, (hmk 1 0 0).1, (hmk 1 0 0).2.1, (hmk 1 0 0).2.2, (hmk q.1 q.2 0).1]; linarith [hq_open.1.2])
            rw [hInner, (hmk 1 0 0).1, (hmk 1 0 0).2.1, (hmk 1 0 0).2.2] at h; linarith
          have hb₂_y0 : -(1 / 2 : ℝ) < b₂ 1 := by
            have h := (hSameSign _ hMemYm).2.2
              (by rw [hInner, (hmk 0 1 0).1, (hmk 0 1 0).2.1, (hmk 0 1 0).2.2, (hmk q.1 q.2 0).2.1]; linarith [hq_open.2.1])
            rw [hInner, (hmk 0 1 0).1, (hmk 0 1 0).2.1, (hmk 0 1 0).2.2] at h; linarith
          have hb₂_y1 : b₂ 1 < 1 / 2 := by
            have h := (hSameSign _ hMemYp).1
              (by rw [hInner, (hmk 0 1 0).1, (hmk 0 1 0).2.1, (hmk 0 1 0).2.2, (hmk q.1 q.2 0).2.1]; linarith [hq_open.2.2])
            rw [hInner, (hmk 0 1 0).1, (hmk 0 1 0).2.1, (hmk 0 1 0).2.2] at h; linarith
          have hτ₂_waist : τ₂ ∈ waistFaces2 :=
            (hMemFilter _ _ _).mpr ⟨hτ₂_real, hτ₂_rk, hb₂_z, hb₂_x0, hb₂_x1, hb₂_y0, hb₂_y1⟩
          have hy_S : y ∈ S_cover :=
            Set.mem_biUnion hτ₂_waist (hRelSubClosed τ₂ hτ₂_real hy_rel)
          refine ⟨y, hy_S, ?_⟩
          rw [dist_comm, dist_eq_norm]
          let diff_vec : R3 := y - BraidClosure.mkR3 p.1 p.2 0
          have hNormSq : ‖diff_vec‖ * ‖diff_vec‖ = (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 := by
            rw [← real_inner_self_eq_norm_mul_norm, hInner]
            have hd0 : diff_vec 0 = q.1 - p.1 := by
              change y 0 - (BraidClosure.mkR3 p.1 p.2 0) 0 = _
              rw [(hmk q.1 q.2 0).1, (hmk p.1 p.2 0).1]
            have hd1 : diff_vec 1 = q.2 - p.2 := by
              change y 1 - (BraidClosure.mkR3 p.1 p.2 0) 1 = _
              rw [(hmk q.1 q.2 0).2.1, (hmk p.1 p.2 0).2.1]
            have hd2 : diff_vec 2 = 0 := by
              change y 2 - (BraidClosure.mkR3 p.1 p.2 0) 2 = _
              rw [(hmk q.1 q.2 0).2.2, (hmk p.1 p.2 0).2.2, sub_self]
            rw [hd0, hd1, hd2]
            ring
          rw [Prod.dist_eq] at hq_dist
          have hq1_lt : |q.1 - p.1| < ε / 2 := by
            have := lt_of_le_of_lt (le_max_left _ _) hq_dist
            rwa [Real.dist_eq] at this
          have hq2_lt : |q.2 - p.2| < ε / 2 := by
            have := lt_of_le_of_lt (le_max_right _ _) hq_dist
            rwa [Real.dist_eq] at this
          have hSq1 : (q.1 - p.1) ^ 2 < (ε / 2) ^ 2 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (q.1 - p.1)]
          have hSq2 : (q.2 - p.2) ^ 2 < (ε / 2) ^ 2 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (q.2 - p.2)]
          have hNormNonneg : 0 ≤ ‖diff_vec‖ := norm_nonneg _
          change ‖diff_vec‖ < ε
          nlinarith
        have hp_S : BraidClosure.mkR3 p.1 p.2 0 ∈ S_cover := by
          rwa [hS_closed.closure_eq] at hp_clos
        rcases Set.mem_iUnion₂.mp hp_S with ⟨τ₂, hτ₂_waist, hp_face2⟩
        obtain ⟨_, hτ₂_rk, _, hτ₂_act, _⟩ := hWaistFaceProps τ₂ hτ₂_waist
        rw [hK_face2 τ₂ hτ₂_act hτ₂_rk] at hp_face2
        rcases hp_face2 with ⟨f, _hf_card, ⟨τ₀, hτ₀_act, τ₁, hτ₁_act, hτ₀_rk, hτ₁_rk, hle01, hle12, hf_img⟩, hw_img⟩
        rcases hw_img with ⟨w, ⟨hw_nonneg, hw_sum, hw_supp⟩, hw_geom⟩
        have hτ₀_real : τ₀ ∈ arrRealizable planes_2d 1 := ((hK_act τ₀).mp hτ₀_act).1
        have hτ₁_real : τ₁ ∈ arrRealizable planes_2d 1 := ((hK_act τ₁).mp hτ₁_act).1
        let F : ArrSign planes_2d.length × ArrSign planes_2d.length × ArrSign planes_2d.length := (τ₀, τ₁, τ₂)
        have hF_waist : F ∈ waistFlags2 :=
          (hMemFilter _ _ _).mpr
            ⟨Finset.mem_univ _, hτ₀_real, hτ₁_real, hτ₂_waist, hτ₀_rk, hτ₁_rk, hle01, hle12⟩
        let T := chsMkTri2 planes_2d F
        have hT_mem : T ∈ bTris := List.mem_map_of_mem (Finset.mem_toList.mpr hF_waist)
        refine ⟨T, hT_mem, ?_⟩
        have hVertsInTri : ∀ u ∈ f, ((K.pos u) 0, (K.pos u) 1) ∈ triHull2D T := by
          intro u hu
          have hu_img : arrVertOf planes_2d 1 chambers_all u ∈ ({τ₀, τ₁, τ₂} : Finset (ArrSign planes_2d.length)) := by
            rw [← hf_img]; exact Finset.mem_image_of_mem _ hu
          rw [(hK_pos u).2]
          refine subset_convexHull ℝ _ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_img
          dsimp only [T, chsMkTri2, F]
          split_ifs
          · rcases hu_img with hEq | hEq | hEq <;> rw [hEq] <;> simp
          · rcases hu_img with hEq | hEq | hEq <;> rw [hEq] <;> simp
        have hw_sum_f : ∑ u ∈ f, w u = 1 :=
          (Finset.sum_subset (Finset.subset_univ f) (fun u _ hu => hw_supp u hu)).trans hw_sum
        have hp_comb : ∑ u ∈ f, (w u) • ((K.pos u) 0, (K.pos u) 1) = p := by
          have hSumEq : ∑ u ∈ f, (w u) • K.pos u = BraidClosure.mkR3 p.1 p.2 0 := by
            rw [← hw_geom]
            dsimp only [CombMan3.geomMap]
            exact Finset.sum_subset (Finset.subset_univ f) (fun u _ hu => by rw [hw_supp u hu, zero_smul])
          ext
          · change (∑ u ∈ f, (w u) • ((K.pos u) 0, (K.pos u) 1)).1 = p.1
            have h1 : (∑ u ∈ f, (w u) • ((K.pos u) 0, (K.pos u) 1)).1 = ∑ u ∈ f, w u * (K.pos u) 0 := by
              simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul]
            have h2 : (∑ u ∈ f, (w u) • K.pos u) 0 = ∑ u ∈ f, w u * (K.pos u) 0 := by
              rw [hSumCoord]; rfl
            rw [h1, ← h2, hSumEq, (hmk p.1 p.2 0).1]
          · change (∑ u ∈ f, (w u) • ((K.pos u) 0, (K.pos u) 1)).2 = p.2
            have h1 : (∑ u ∈ f, (w u) • ((K.pos u) 0, (K.pos u) 1)).2 = ∑ u ∈ f, w u * (K.pos u) 1 := by
              simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
            have h2 : (∑ u ∈ f, (w u) • K.pos u) 1 = ∑ u ∈ f, w u * (K.pos u) 1 := by
              rw [hSumCoord]; rfl
            rw [h1, ← h2, hSumEq, (hmk p.1 p.2 0).2.1]
        rw [← hp_comb]
        exact (convex_convexHull ℝ _).sum_mem (fun u _ => hw_nonneg u) hw_sum_f hVertsInTri
      · rintro ⟨T, hT, hp_tri⟩
        rcases List.mem_map.mp hT with ⟨F, hF_list, rfl⟩
        have hF : F ∈ waistFlags2 := Finset.mem_toList.mp hF_list
        rcases (hMemFilter _ _ _).mp hF with
          ⟨_, hF0_real, hF1_real, hF2_waist, _, _, hle01, hle12⟩
        obtain ⟨hF2_real, _, _, _, hF2_box⟩ := hWaistFaceProps F.2.2 hF2_waist
        have hle02 : arrSignLe F.1 F.2.2 := hC2 _ _ _ hle01 hle12
        have hb₀_in2 : arrBary planes_2d 1 F.1 ∈ arrClosedFace planes_2d 1 F.2.2 :=
          (hC6 F.1 hF0_real F.2.2 hF2_real).mpr hle02 (hRelSubClosed F.1 hF0_real (hC10 F.1 hF0_real).2.2.1)
        have hb₁_in2 : arrBary planes_2d 1 F.2.1 ∈ arrClosedFace planes_2d 1 F.2.2 :=
          (hC6 F.2.1 hF1_real F.2.2 hF2_real).mpr hle12 (hRelSubClosed F.2.1 hF1_real (hC10 F.2.1 hF1_real).2.2.1)
        have hb₂_in2 : arrBary planes_2d 1 F.2.2 ∈ arrClosedFace planes_2d 1 F.2.2 :=
          hRelSubClosed F.2.2 hF2_real (hC10 F.2.2 hF2_real).2.2.1
        have hRectConv : Convex ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
          (convex_Icc _ _).prod (convex_Icc _ _)
        refine convexHull_min ?_ hRectConv hp_tri
        intro q hq
        have hq_mem : q = (arrBary planes_2d 1 F.1 0, arrBary planes_2d 1 F.1 1) ∨
                      q = (arrBary planes_2d 1 F.2.1 0, arrBary planes_2d 1 F.2.1 1) ∨
                      q = (arrBary planes_2d 1 F.2.2 0, arrBary planes_2d 1 F.2.2 1) := by
          dsimp only [chsMkTri2] at hq
          split_ifs at hq
          · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hq
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
            rcases hq with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
            · exact Or.inr (Or.inl h)
        rcases hq_mem with hq_eq | hq_eq | hq_eq
        · rw [hq_eq]
          obtain ⟨_, h1, h2, h3, h4⟩ := hF2_box _ hb₀_in2
          exact ⟨⟨h1, h2⟩, ⟨by linarith, h4⟩⟩
        · rw [hq_eq]
          obtain ⟨_, h1, h2, h3, h4⟩ := hF2_box _ hb₁_in2
          exact ⟨⟨h1, h2⟩, ⟨by linarith, h4⟩⟩
        · rw [hq_eq]
          obtain ⟨_, h1, h2, h3, h4⟩ := hF2_box _ hb₂_in2
          exact ⟨⟨h1, h2⟩, ⟨by linarith, h4⟩⟩
    · intro T hT
      rcases List.mem_map.mp hT with ⟨F, hF_list, rfl⟩
      have hF : F ∈ waistFlags2 := Finset.mem_toList.mp hF_list
      rcases (hMemFilter _ _ _).mp hF with
        ⟨_, hF0_real, hF1_real, hF2_waist, _, _, hle01, hle12⟩
      let τ₂ := F.2.2
      obtain ⟨hτ₂_real, _, _, _, hτ₂_box⟩ := hWaistFaceProps τ₂ hF2_waist
      let projXY : R3 →ₗ[ℝ] (ℝ × ℝ) :=
        { toFun := fun x => (x 0, x 1)
          map_add' := fun x y => by ext <;> rfl
          map_smul' := fun c x => by ext <;> rfl }
      let C_2d : Set (ℝ × ℝ) := projXY '' (arrClosedFace planes_2d 1 τ₂)
      let b₂ := arrBary planes_2d 1 τ₂
      have hb₂_rel : b₂ ∈ arrRelInt planes_2d 1 τ₂ := (hC10 τ₂ hτ₂_real).2.2.1
      have hb₂_closed : b₂ ∈ arrClosedFace planes_2d 1 τ₂ := hRelSubClosed τ₂ hτ₂_real hb₂_rel
      let p₀ : ℝ × ℝ := projXY b₂
      have hp₀_mem : p₀ ∈ C_2d := ⟨b₂, hb₂_closed, rfl⟩
      have hC_conv : Convex ℝ C_2d := ((hC7 τ₂ hτ₂_real).2.2.1).linear_image projXY
      have hC_sub : C_2d ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
        rintro q ⟨x, hx, rfl⟩
        obtain ⟨_, h1, h2, h3, h4⟩ := hτ₂_box x hx
        dsimp only [projXY, LinearMap.coe_mk, AddHom.coe_mk]
        exact ⟨⟨h1, h2⟩, ⟨by linarith, h4⟩⟩
      have hTri_sub : triHull2D (chsMkTri2 planes_2d F) ⊆ C_2d := by
        refine convexHull_min ?_ hC_conv
        intro q hq
        have hle02 : arrSignLe F.1 τ₂ := hC2 _ _ _ hle01 hle12
        have hb₀_in2 : arrBary planes_2d 1 F.1 ∈ arrClosedFace planes_2d 1 τ₂ :=
          (hC6 F.1 hF0_real τ₂ hτ₂_real).mpr hle02 (hRelSubClosed F.1 hF0_real (hC10 F.1 hF0_real).2.2.1)
        have hb₁_in2 : arrBary planes_2d 1 F.2.1 ∈ arrClosedFace planes_2d 1 τ₂ :=
          (hC6 F.2.1 hF1_real τ₂ hτ₂_real).mpr hle12 (hRelSubClosed F.2.1 hF1_real (hC10 F.2.1 hF1_real).2.2.1)
        have hq_mem : q = projXY (arrBary planes_2d 1 F.1) ∨
                      q = projXY (arrBary planes_2d 1 F.2.1) ∨
                      q = projXY b₂ := by
          dsimp only [chsMkTri2, projXY, LinearMap.coe_mk, AddHom.coe_mk, b₂, τ₂] at hq ⊢
          split_ifs at hq
          · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hq
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
            rcases hq with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
            · exact Or.inr (Or.inl h)
        rcases hq_mem with hq_eq | hq_eq | hq_eq
        · rw [hq_eq]; exact ⟨_, hb₀_in2, rfl⟩
        · rw [hq_eq]; exact ⟨_, hb₁_in2, rfl⟩
        · rw [hq_eq]; exact ⟨_, hb₂_closed, rfl⟩
      refine ⟨C_2d, p₀, hp₀_mem, hC_conv, hC_sub, hTri_sub, ?_⟩
      intro l hl
      by_cases hl0 : l.1 = (0, 0)
      · constructor
        · intro hle p _
          rw [congr_arg Prod.fst hl0, congr_arg Prod.snd hl0] at hle ⊢
          linarith
        · intro hge p _
          rw [congr_arg Prod.fst hl0, congr_arg Prod.snd hl0] at hge ⊢
          linarith
      · have hP_mem : (BraidClosure.mkR3 l.1.1 l.1.2 0, l.2) ∈ planes_2d :=
          hMemLift l (List.mem_append_right _ hl) hl0
        constructor
        · rintro hle p ⟨x, hx, rfl⟩
          have hb_le : inner ℝ (BraidClosure.mkR3 l.1.1 l.1.2 0) b₂ ≤ l.2 := by
            rw [hInner, (hmk l.1.1 l.1.2 0).1, (hmk l.1.1 l.1.2 0).2.1, (hmk l.1.1 l.1.2 0).2.2]
            dsimp only [p₀, projXY, LinearMap.coe_mk, AddHom.coe_mk] at hle
            linarith
          have hx_le := (hPlaneTransfer _ hP_mem τ₂ hτ₂_real b₂ hb₂_rel).1 hb_le x hx
          rw [hInner, (hmk l.1.1 l.1.2 0).1, (hmk l.1.1 l.1.2 0).2.1, (hmk l.1.1 l.1.2 0).2.2] at hx_le
          dsimp only [projXY, LinearMap.coe_mk, AddHom.coe_mk]
          linarith
        · rintro hge p ⟨x, hx, rfl⟩
          have hb_ge : l.2 ≤ inner ℝ (BraidClosure.mkR3 l.1.1 l.1.2 0) b₂ := by
            rw [hInner, (hmk l.1.1 l.1.2 0).1, (hmk l.1.1 l.1.2 0).2.1, (hmk l.1.1 l.1.2 0).2.2]
            dsimp only [p₀, projXY, LinearMap.coe_mk, AddHom.coe_mk] at hge
            linarith
          have hx_ge := (hPlaneTransfer _ hP_mem τ₂ hτ₂_real b₂ hb₂_rel).2.1 hb_ge x hx
          rw [hInner, (hmk l.1.1 l.1.2 0).1, (hmk l.1.1 l.1.2 0).2.1, (hmk l.1.1 l.1.2 0).2.2] at hx_ge
          dsimp only [projXY, LinearMap.coe_mk, AddHom.coe_mk]
          linarith

  obtain ⟨bTris, hB1, hB2, hB3, hB4⟩ := hex_pillar3
  refine ⟨bTris, hB1, hB2, hB3, fun T hT => ?_⟩
  obtain ⟨C_2d, p₀, hp₀, hConv, hSubRect, hSubT, hSep⟩ := hB4 T hT
  obtain ⟨A, hEqC⟩ := hCellAff C_2d p₀ hConv hp₀ hSubRect hSep
  exact ⟨A, hEqC.mono hSubT⟩

