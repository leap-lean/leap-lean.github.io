import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part04

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem zh_comb_man3_wide_prism_tube_between_bdry_faces : ∀ (M : ZHCombMan3)
    (f_plus f_minus : Finset (Fin M.n))
    (v_plus v_minus : Fin 3 → Fin M.n),
    let D_wide := {u : R3 | -(1 / 12 : ℝ) ≤ u 0 ∧ -(1 / 12 : ℝ) ≤ u 1 ∧
      u 0 + u 1 ≤ 13 / 12 ∧ 0 ≤ u 2 ∧ u 2 ≤ 1}
    let O_wide_full := {u : R3 | -(1 / 12 : ℝ) < u 0 ∧ -(1 / 12 : ℝ) < u 1 ∧
      u 0 + u 1 < 13 / 12 ∧ 0 ≤ u 2 ∧ u 2 ≤ 1}
    IsZHOrientablePLMan3 M →
    IsPreconnected M.carrier →
    M.isBdryFace f_plus →
    M.isBdryFace f_minus →
    Disjoint f_plus f_minus →
    Function.Injective v_plus →
    Function.Injective v_minus →
    Finset.univ.image v_plus = f_plus →
    Finset.univ.image v_minus = f_minus →
    ∃ (b_flip : Bool) (Φ_wide : R3 → (Fin M.n → ℝ)),
      ContinuousOn Φ_wide D_wide ∧
      Set.InjOn Φ_wide D_wide ∧
      Set.MapsTo Φ_wide D_wide M.carrier ∧
      (∀ u ∈ D_wide, Φ_wide u ∈ M.bdryCarrier ↔ (u 2 = 0 ∨ u 2 = 1)) ∧
      (∀ u ∈ D_wide, u 2 = 0 →
        Φ_wide u = ((2 / 3 - (u 0 + u 1) / 2) • Pi.single (v_plus 0) 1) +
          ((1 / 6 + u 0 / 2) • Pi.single (v_plus 1) 1) +
          ((1 / 6 + u 1 / 2) • Pi.single (v_plus 2) 1)) ∧
      (∀ u ∈ D_wide, u 2 = 1 →
        Φ_wide u = ((2 / 3 - (u 0 + u 1) / 2) • Pi.single (v_minus 0) 1) +
          ((1 / 6 + u 0 / 2) • Pi.single (v_minus (if b_flip then 2 else 1)) 1) +
          ((1 / 6 + u 1 / 2) • Pi.single (v_minus (if b_flip then 1 else 2)) 1)) ∧
      (∃ U_tube : Set (Fin M.n → ℝ), IsOpen U_tube ∧ U_tube ∩ M.carrier = Φ_wide '' O_wide_full) :=
by
  have hPart1 : ∀ (U K_A K_B : Set R3) (x_A x_B : R3) (lines : List (R3 × R3)),
      Convex ℝ U →
      IsOpen U →
      IsClosed K_A →
      IsClosed K_B →
      U ⊆ K_A ∪ K_B →
      x_A ∈ U →
      x_A ∉ K_B →
      x_B ∈ U →
      x_B ∉ K_A →
      U ∩ (K_A ∩ K_B) ⊆ {x : R3 | ∃ l ∈ lines, ∃ s : ℝ, x = l.1 + s • l.2} →
      False := by
    intro U K_A K_B x_A x_B lines hConvU hOpenU hClosedKA hClosedKB hCover
      hxA_U hxA_nKB hxB_U hxB_nKA hInterLines
    have hInner3 : ∀ a b : R3, inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
      intro a b
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [mul_comm]
    have hNormalSpec : ∀ u v : R3,
        zhwtpNonzeroNormal u v ≠ 0 ∧
        inner ℝ (zhwtpNonzeroNormal u v) u = 0 ∧
        inner ℝ (zhwtpNonzeroNormal u v) v = 0 := by
      intro u v
      classical
      dsimp only [zhwtpNonzeroNormal]
      by_cases hc : crossR3 u v ≠ 0
      · rw [if_pos hc]
        refine ⟨hc, ?_, ?_⟩
        · rw [hInner3]; dsimp [crossR3, BraidClosure.mkR3]; ring
        · rw [hInner3]; dsimp [crossR3, BraidClosure.mkR3]; ring
      · rw [if_neg hc]
        push_neg at hc
        have hc0 : u 1 * v 2 - u 2 * v 1 = 0 := by
          simpa [crossR3, BraidClosure.mkR3] using congrArg (fun x : R3 => x 0) hc
        have hc1 : u 2 * v 0 - u 0 * v 2 = 0 := by
          simpa [crossR3, BraidClosure.mkR3] using congrArg (fun x : R3 => x 1) hc
        have hc2 : u 0 * v 1 - u 1 * v 0 = 0 := by
          simpa [crossR3, BraidClosure.mkR3] using congrArg (fun x : R3 => x 2) hc
        by_cases hu01 : u 0 ≠ 0 ∨ u 1 ≠ 0
        · rw [if_pos hu01]
          refine ⟨?_, ?_, ?_⟩
          · intro h0
            have h00 : -u 1 = 0 := by simpa [BraidClosure.mkR3] using congrArg (fun x : R3 => x 0) h0
            have h01 : u 0 = 0 := by simpa [BraidClosure.mkR3] using congrArg (fun x : R3 => x 1) h0
            rcases hu01 with h | h
            · exact h h01
            · exact h (by linarith)
          · rw [hInner3]; dsimp [BraidClosure.mkR3]; ring
          · rw [hInner3]; dsimp [BraidClosure.mkR3]; linarith
        · rw [if_neg hu01]
          push_neg at hu01
          rcases hu01 with ⟨hu0, hu1⟩
          by_cases hu2 : u 2 ≠ 0
          · rw [if_pos hu2]
            have hv0 : v 0 = 0 := by
              rw [hu0] at hc1
              have : u 2 * v 0 = 0 := by linarith
              exact (mul_eq_zero.mp this).resolve_left hu2
            refine ⟨?_, ?_, ?_⟩
            · intro h0
              have : (1 : ℝ) = 0 := by simpa [BraidClosure.mkR3] using congrArg (fun x : R3 => x 0) h0
              norm_num at this
            · rw [hInner3, hu0]; dsimp [BraidClosure.mkR3]; ring
            · rw [hInner3, hv0]; dsimp [BraidClosure.mkR3]; ring
          · rw [if_neg hu2]
            push_neg at hu2
            by_cases hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0
            · rw [if_pos hv01]
              refine ⟨?_, ?_, ?_⟩
              · intro h0
                have h00 : -v 1 = 0 := by simpa [BraidClosure.mkR3] using congrArg (fun x : R3 => x 0) h0
                have h01 : v 0 = 0 := by simpa [BraidClosure.mkR3] using congrArg (fun x : R3 => x 1) h0
                rcases hv01 with h | h
                · exact h h01
                · exact h (by linarith)
              · rw [hInner3, hu0, hu1, hu2]; ring
              · rw [hInner3]; dsimp [BraidClosure.mkR3]; ring
            · rw [if_neg hv01]
              push_neg at hv01
              rcases hv01 with ⟨hv0, _⟩
              refine ⟨?_, ?_, ?_⟩
              · intro h0
                have : (1 : ℝ) = 0 := by simpa [BraidClosure.mkR3] using congrArg (fun x : R3 => x 0) h0
                norm_num at this
              · rw [hInner3, hu0, hu1, hu2]; ring
              · rw [hInner3, hv0]; dsimp [BraidClosure.mkR3]; ring
    have hOpenPlanes : ∀ ps : List (R3 × ℝ), IsOpen {y : R3 | ∀ p ∈ ps, inner ℝ p.1 y ≠ p.2} := by
      intro ps
      induction ps with
      | nil =>
        have hEq : {y : R3 | ∀ p ∈ ([] : List (R3 × ℝ)), inner ℝ p.1 y ≠ p.2} = Set.univ := by
          ext y; simp
        rw [hEq]; exact isOpen_univ
      | cons p rest ih =>
        have hEq : {y : R3 | ∀ q ∈ p :: rest, inner ℝ q.1 y ≠ q.2} =
            {y : R3 | inner ℝ p.1 y ≠ p.2} ∩ {y : R3 | ∀ q ∈ rest, inner ℝ q.1 y ≠ q.2} := by
          ext y; simp
        rw [hEq]
        exact (isOpen_ne_fun (Continuous.inner continuous_const continuous_id) continuous_const).inter ih
    have hAvoidPlanes : ∀ (ps : List (R3 × ℝ)) (c : R3) (ρ : ℝ),
        0 < ρ → (∀ p ∈ ps, p.1 ≠ 0) →
        ∃ y ∈ Metric.ball c ρ, ∀ p ∈ ps, inner ℝ p.1 y ≠ p.2 := by
      intro ps
      induction ps with
      | nil =>
        intro c ρ hρ _
        exact ⟨c, Metric.mem_ball_self hρ, by simp⟩
      | cons p rest ih =>
        intro c ρ hρ hnz
        have hnz_p : p.1 ≠ 0 := hnz p List.mem_cons_self
        have hnz_rest : ∀ q ∈ rest, q.1 ≠ 0 := fun q hq => hnz q (List.mem_cons_of_mem p hq)
        obtain ⟨x, hx_ball, hx_rest⟩ := ih c ρ hρ hnz_rest
        by_cases hxp : inner ℝ p.1 x ≠ p.2
        · exact ⟨x, hx_ball, fun q hq => by
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact hxp
            · exact hx_rest q hq'⟩
        · push_neg at hxp
          let V : Set R3 := Metric.ball c ρ ∩ {y : R3 | ∀ q ∈ rest, inner ℝ q.1 y ≠ q.2}
          have hOpenV : IsOpen V := Metric.isOpen_ball.inter (hOpenPlanes rest)
          have hxV : x ∈ V := ⟨hx_ball, hx_rest⟩
          obtain ⟨r_V, hr_V, hSubV⟩ := Metric.isOpen_iff.mp hOpenV x hxV
          have hnorm_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hnz_p
          let t : ℝ := r_V / (2 * ‖p.1‖)
          have ht_pos : 0 < t := div_pos hr_V (by linarith)
          let y : R3 := x + t • p.1
          have hy_dist : dist y x < r_V := by
            rw [dist_eq_norm, show y - x = t • p.1 by dsimp [y]; abel, norm_smul,
              Real.norm_of_nonneg (le_of_lt ht_pos)]
            have hcalc : t * ‖p.1‖ = r_V / 2 := by
              dsimp [t]; field_simp [ne_of_gt hnorm_pos]
            linarith
          have hyV : y ∈ V := hSubV hy_dist
          have hy_ne : inner ℝ p.1 y ≠ p.2 := by
            have hcalc : inner ℝ p.1 y = p.2 + t * ‖p.1‖ ^ 2 := by
              dsimp [y]
              rw [inner_add_right, inner_smul_right, hxp, real_inner_self_eq_norm_sq]
            have hpos : 0 < t * ‖p.1‖ ^ 2 := mul_pos ht_pos (pow_pos hnorm_pos 2)
            linarith
          exact ⟨y, hyV.1, fun q hq => by
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact hy_ne
            · exact hyV.2 q hq'⟩
    obtain ⟨ρ_A, hρ_A, hBallA⟩ :=
      Metric.isOpen_iff.mp (hOpenU.sdiff hClosedKB) x_A ⟨hxA_U, hxA_nKB⟩
    obtain ⟨ρ_B, hρ_B, hBallB⟩ :=
      Metric.isOpen_iff.mp (hOpenU.sdiff hClosedKA) x_B ⟨hxB_U, hxB_nKA⟩
    let planes0 : List (R3 × ℝ) :=
      lines.map (fun l => (zhwtpNonzeroNormal l.2 0, inner ℝ (zhwtpNonzeroNormal l.2 0) l.1))
    have hnz0 : ∀ p ∈ planes0, p.1 ≠ 0 := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨l, _, rfl⟩
      exact (hNormalSpec l.2 0).1
    obtain ⟨x'_A, hx'A_ball, hx'A_av⟩ := hAvoidPlanes planes0 x_A ρ_A hρ_A hnz0
    obtain ⟨x'_B, hx'B_ball, hx'B_av⟩ := hAvoidPlanes planes0 x_B ρ_B hρ_B hnz0
    have hx'A_mem : x'_A ∈ U \ K_B := hBallA hx'A_ball
    have hx'B_mem : x'_B ∈ U \ K_A := hBallB hx'B_ball
    have hx'A_nLine : ∀ l ∈ lines, ∀ s : ℝ, x'_A ≠ l.1 + s • l.2 := by
      intro l hl s hEq
      have hmem : (zhwtpNonzeroNormal l.2 0, inner ℝ (zhwtpNonzeroNormal l.2 0) l.1) ∈ planes0 :=
        List.mem_map_of_mem hl
      apply hx'A_av _ hmem
      dsimp only
      rw [hEq, inner_add_right, inner_smul_right, (hNormalSpec l.2 0).2.1]
      ring
    have hx'B_nLine : ∀ l ∈ lines, ∀ s : ℝ, x'_B ≠ l.1 + s • l.2 := by
      intro l hl s hEq
      have hmem : (zhwtpNonzeroNormal l.2 0, inner ℝ (zhwtpNonzeroNormal l.2 0) l.1) ∈ planes0 :=
        List.mem_map_of_mem hl
      apply hx'B_av _ hmem
      dsimp only
      rw [hEq, inner_add_right, inner_smul_right, (hNormalSpec l.2 0).2.1]
      ring
    obtain ⟨ρ'_A, hρ'_A, hBall'A⟩ := Metric.isOpen_iff.mp hOpenU x'_A hx'A_mem.1
    let planesA : List (R3 × ℝ) :=
      lines.map (fun l =>
        let n := zhwtpNonzeroNormal (l.1 - x'_A) l.2
        (n, inner ℝ n x'_A))
    let planesB : List (R3 × ℝ) :=
      lines.map (fun l =>
        let n := zhwtpNonzeroNormal (l.1 - x'_B) l.2
        (n, inner ℝ n x'_B))
    have hnzAB : ∀ p ∈ planesA ++ planesB, p.1 ≠ 0 := by
      intro p hp
      rcases List.mem_append.mp hp with hpA | hpB
      · rcases List.mem_map.mp hpA with ⟨l, _, rfl⟩
        exact (hNormalSpec (l.1 - x'_A) l.2).1
      · rcases List.mem_map.mp hpB with ⟨l, _, rfl⟩
        exact (hNormalSpec (l.1 - x'_B) l.2).1
    obtain ⟨z, hz_ball, hz_av⟩ := hAvoidPlanes (planesA ++ planesB) x'_A ρ'_A hρ'_A hnzAB
    have hz_U : z ∈ U := hBall'A hz_ball
    let γ : ℝ → R3 := fun τ =>
      x'_A + (min (2 * τ) 1) • (z - x'_A) + (max (2 * τ - 1) 0) • (x'_B - z)
    have hContγ : Continuous γ := by
      refine ((continuous_const.add
        (((continuous_const.mul continuous_id).min continuous_const).smul continuous_const)).add
        ((((continuous_const.mul continuous_id).sub continuous_const).max continuous_const).smul
          continuous_const))
    have hγ0 : γ 0 = x'_A := by
      dsimp [γ]; norm_num
    have hγ1 : γ 1 = x'_B := by
      dsimp [γ]
      have hmin : min (2 * (1 : ℝ)) 1 = 1 := by norm_num
      have hmax : max (2 * (1 : ℝ) - 1) 0 = 1 := by norm_num
      rw [hmin, hmax, one_smul, one_smul]
      abel
    have hγ_in_U : ∀ τ ∈ Set.Icc (0 : ℝ) 1, γ τ ∈ U := by
      rintro τ ⟨hτ0, hτ1⟩
      by_cases hhalf : τ ≤ 1 / 2
      · have hmin : min (2 * τ) 1 = 2 * τ := min_eq_left (by linarith)
        have hmax : max (2 * τ - 1) 0 = 0 := max_eq_right (by linarith)
        have hEq : γ τ = (1 - 2 * τ) • x'_A + (2 * τ) • z := by
          dsimp [γ]; rw [hmin, hmax, zero_smul, add_zero, sub_smul, one_smul, smul_sub]; abel
        rw [hEq]
        exact hConvU hx'A_mem.1 hz_U (by linarith) (by linarith) (by ring)
      · push_neg at hhalf
        have hmin : min (2 * τ) 1 = 1 := min_eq_right (by linarith)
        have hmax : max (2 * τ - 1) 0 = 2 * τ - 1 := max_eq_left (by linarith)
        have hEq : γ τ = (2 - 2 * τ) • z + (2 * τ - 1) • x'_B := by
          dsimp [γ]; rw [hmin, hmax]
          ext i; simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]; ring
        rw [hEq]
        exact hConvU hz_U hx'B_mem.1 (by linarith) (by linarith) (by ring)
    have hDisjIcc : Set.Icc (0 : ℝ) 1 ∩ (γ ⁻¹' K_A ∩ γ ⁻¹' K_B) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro τ ⟨⟨hτ0, hτ1⟩, hKA, hKB⟩
      have hγU : γ τ ∈ U := hγ_in_U τ ⟨hτ0, hτ1⟩
      obtain ⟨l, hl, s, hs⟩ := hInterLines ⟨hγU, hKA, hKB⟩
      by_cases hhalf : τ ≤ 1 / 2
      · have hmin : min (2 * τ) 1 = 2 * τ := min_eq_left (by linarith)
        have hmax : max (2 * τ - 1) 0 = 0 := max_eq_right (by linarith)
        have hEq : x'_A + (2 * τ) • (z - x'_A) = l.1 + s • l.2 := by
          simpa [γ, hmin, hmax] using hs
        by_cases hτz : τ = 0
        · subst hτz
          simp at hEq
          exact hx'A_nLine l hl s hEq
        · have h2τ : 2 * τ ≠ 0 := by intro h; apply hτz; linarith
          let n := zhwtpNonzeroNormal (l.1 - x'_A) l.2
          have hn := hNormalSpec (l.1 - x'_A) l.2
          have hrel : (2 * τ) • (z - x'_A) = (l.1 - x'_A) + s • l.2 := by
            calc (2 * τ) • (z - x'_A) = (x'_A + (2 * τ) • (z - x'_A)) - x'_A := by abel
              _ = (l.1 + s • l.2) - x'_A := by rw [hEq]
              _ = (l.1 - x'_A) + s • l.2 := by abel
          have hin := congrArg (inner ℝ n) hrel
          rw [inner_smul_right, inner_add_right, inner_smul_right, hn.2.1, hn.2.2] at hin
          have hiz : inner ℝ n (z - x'_A) = 0 :=
            (mul_eq_zero.mp (by linarith : (2 * τ) * inner ℝ n (z - x'_A) = 0)).resolve_left h2τ
          rw [inner_sub_right, sub_eq_zero] at hiz
          have hmemA : (n, inner ℝ n x'_A) ∈ planesA ++ planesB :=
            List.mem_append_left _ (List.mem_map_of_mem hl)
          exact hz_av _ hmemA hiz
      · push_neg at hhalf
        have hmin : min (2 * τ) 1 = 1 := min_eq_right (by linarith)
        have hmax : max (2 * τ - 1) 0 = 2 * τ - 1 := max_eq_left (by linarith)
        have hEq : x'_B + (2 - 2 * τ) • (z - x'_B) = l.1 + s • l.2 := by
          have h1 : γ τ = x'_B + (2 - 2 * τ) • (z - x'_B) := by
            dsimp [γ]; rw [hmin, hmax]
            ext i; simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]; ring
          exact h1.symm.trans hs
        by_cases hτ1_eq : τ = 1
        · subst hτ1_eq
          norm_num at hEq
          exact hx'B_nLine l hl s hEq
        · have h2τ : 2 - 2 * τ ≠ 0 := by intro h; apply hτ1_eq; linarith
          let n := zhwtpNonzeroNormal (l.1 - x'_B) l.2
          have hn := hNormalSpec (l.1 - x'_B) l.2
          have hrel : (2 - 2 * τ) • (z - x'_B) = (l.1 - x'_B) + s • l.2 := by
            calc (2 - 2 * τ) • (z - x'_B) = (x'_B + (2 - 2 * τ) • (z - x'_B)) - x'_B := by abel
              _ = (l.1 + s • l.2) - x'_B := by rw [hEq]
              _ = (l.1 - x'_B) + s • l.2 := by abel
          have hin := congrArg (inner ℝ n) hrel
          rw [inner_smul_right, inner_add_right, inner_smul_right, hn.2.1, hn.2.2] at hin
          have hiz : inner ℝ n (z - x'_B) = 0 :=
            (mul_eq_zero.mp (by linarith : (2 - 2 * τ) * inner ℝ n (z - x'_B) = 0)).resolve_left h2τ
          rw [inner_sub_right, sub_eq_zero] at hiz
          have hmemB : (n, inner ℝ n x'_B) ∈ planesA ++ planesB :=
            List.mem_append_right _ (List.mem_map_of_mem hl)
          exact hz_av _ hmemB hiz
    have hSubIcc : Set.Icc (0 : ℝ) 1 ⊆ γ ⁻¹' K_A ∪ γ ⁻¹' K_B :=
      fun τ hτ => hCover (hγ_in_U τ hτ)
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_Icc
        (γ ⁻¹' K_A) (γ ⁻¹' K_B) (hClosedKA.preimage hContγ) (hClosedKB.preimage hContγ)
        hSubIcc hDisjIcc with hAllA | hAllB
    · have h1A : γ 1 ∈ K_A := hAllA ⟨zero_le_one, le_rfl⟩
      rw [hγ1] at h1A
      exact hx'B_mem.2 h1A
    · have h0B : γ 0 ∈ K_B := hAllB ⟨le_rfl, zero_le_one⟩
      rw [hγ0] at h0B
      exact hx'A_mem.2 h0B
  have hPart2 : ∀
      (hAvoidLines : ∀ (U K_A K_B : Set R3) (x_A x_B : R3) (lines : List (R3 × R3)),
        Convex ℝ U → IsOpen U → IsClosed K_A → IsClosed K_B → U ⊆ K_A ∪ K_B →
        x_A ∈ U → x_A ∉ K_B → x_B ∈ U → x_B ∉ K_A →
        U ∩ (K_A ∩ K_B) ⊆ {x : R3 | ∃ l ∈ lines, ∃ s : ℝ, x = l.1 + s • l.2} → False)
      (M : ZHCombMan3)
      (f_plus f_minus : Finset (Fin M.n))
      (v_plus v_minus : Fin 3 → Fin M.n),
      IsZHOrientablePLMan3 M →
      IsPreconnected M.carrier →
      M.isBdryFace f_plus →
      M.isBdryFace f_minus →
      Disjoint f_plus f_minus →
      Function.Injective v_plus →
      Function.Injective v_minus →
      Finset.univ.image v_plus = f_plus →
      Finset.univ.image v_minus = f_minus →
      ∃ (k : ℕ) (b_flip : Bool) (m_rot : Fin 3)
        (t_seq : Fin (k + 1) → Fin M.n × Fin M.n × Fin M.n × Fin M.n)
        (p_ord : Fin (k + 2) → Fin 3 → Fin M.n)
        (j_piv : Fin (k + 1) → Fin 3),
        zhwtpDualChainTubeData M f_plus f_minus v_plus v_minus k b_flip m_rot t_seq p_ord j_piv := by
    intro hAvoidLines M f_plus f_minus v_plus v_minus
      hMan hPreconn hf_plus hf_minus hDisj hInj_vp hInj_vm hImg_vp hImg_vm
    classical
    have hNodup_tets : M.tets.Nodup := List.Nodup.of_map zhTetFinset hMan.2.1
    have hInjOn_tetSet : ∀ ⦃t₁⦄, t₁ ∈ M.tets → ∀ ⦃t₂⦄, t₂ ∈ M.tets →
        zhTetFinset t₁ = zhTetFinset t₂ → t₁ = t₂ :=
      List.inj_on_of_nodup_map hMan.2.1
    have hCard4 : ∀ t ∈ M.tets, (zhTetFinset t).card = 4 := hMan.2.2.1
    have hMult12 := hMan.2.2.2.2.1
    have hStarCharts := hMan.2.2.2.2.2.2
    have hUniqueBdry : ∀ f : Finset (Fin M.n), M.isBdryFace f →
        ∃ t_f ∈ M.tets, f ⊆ zhTetFinset t_f ∧ ∀ t ∈ M.tets, f ⊆ zhTetFinset t → t = t_f := by
      intro f hf
      have hlen : (M.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 := hf.2
      generalize hL : M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) = L at hlen
      rcases L with _ | ⟨t_f, _ | _⟩
      · simp at hlen
      · have hmem : t_f ∈ M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
          rw [hL]; simp
        rcases List.mem_filter.mp hmem with ⟨ht_mem, ht_sub⟩
        refine ⟨t_f, ht_mem, of_decide_eq_true ht_sub, fun t ht hsub => ?_⟩
        have ht_in : t ∈ [t_f] := by
          rw [← hL]
          exact List.mem_filter.mpr ⟨ht, decide_eq_true hsub⟩
        simpa using ht_in
      · simp at hlen
    obtain ⟨t_plus, ht_plus_mem, hf_plus_sub, ht_plus_uniq⟩ := hUniqueBdry f_plus hf_plus
    obtain ⟨t_minus, ht_minus_mem, hf_minus_sub, ht_minus_uniq⟩ := hUniqueBdry f_minus hf_minus
    have htp_ne_tm : t_plus ≠ t_minus := by
      intro hEq
      subst hEq
      have hsub_u : f_plus ∪ f_minus ⊆ zhTetFinset t_plus :=
        Finset.union_subset hf_plus_sub hf_minus_sub
      have hcard_u : (f_plus ∪ f_minus).card = 6 := by
        rw [Finset.card_union_of_disjoint hDisj, hf_plus.1, hf_minus.1]
      have hle := Finset.card_le_card hsub_u
      rw [hcard_u, hCard4 t_plus ht_plus_mem] at hle
      omega
    have hTwoTetUnique : ∀ (F : Finset (Fin M.n))
        (t₁ t₂ : Fin M.n × Fin M.n × Fin M.n × Fin M.n),
        F.card = 3 → t₁ ∈ M.tets → t₂ ∈ M.tets → t₁ ≠ t₂ →
        F ⊆ zhTetFinset t₁ → F ⊆ zhTetFinset t₂ →
        ¬ M.isBdryFace F ∧ (∀ t₃ ∈ M.tets, F ⊆ zhTetFinset t₃ → t₃ = t₁ ∨ t₃ = t₂) := by
      intro F t₁ t₂ hF3 ht₁ ht₂ hne hF1 hF2
      have hnBdry : ¬ M.isBdryFace F := by
        intro hb
        obtain ⟨t_F, _, _, huniq⟩ := hUniqueBdry F hb
        exact hne ((huniq t₁ ht₁ hF1).trans (huniq t₂ ht₂ hF2).symm)
      refine ⟨hnBdry, fun t₃ ht₃ hF3_sub => ?_⟩
      have hlen12 := hMult12 F hF3 ⟨t₁, ht₁, hF1⟩
      rcases hlen12 with hlen1 | hlen2
      · exact False.elim (hnBdry ⟨hF3, hlen1⟩)
      · have hNodupL : (M.tets.filter (fun t => decide (F ⊆ zhTetFinset t))).Nodup :=
          hNodup_tets.filter _
        have ht₁L : t₁ ∈ M.tets.filter (fun t => decide (F ⊆ zhTetFinset t)) :=
          List.mem_filter.mpr ⟨ht₁, decide_eq_true hF1⟩
        have ht₂L : t₂ ∈ M.tets.filter (fun t => decide (F ⊆ zhTetFinset t)) :=
          List.mem_filter.mpr ⟨ht₂, decide_eq_true hF2⟩
        have ht₃L : t₃ ∈ M.tets.filter (fun t => decide (F ⊆ zhTetFinset t)) :=
          List.mem_filter.mpr ⟨ht₃, decide_eq_true hF3_sub⟩
        generalize hL : M.tets.filter (fun t => decide (F ⊆ zhTetFinset t)) = L at hlen2 hNodupL ht₁L ht₂L ht₃L
        rcases L with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
        · simp at hlen2
        · simp at hlen2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht₁L ht₂L ht₃L
          rcases ht₁L with rfl | rfl <;> rcases ht₂L with rfl | rfl
          · exact False.elim (hne rfl)
          · exact ht₃L
          · exact ht₃L.symm
          · exact False.elim (hne rfl)
        · simp at hlen2
    have hComp_Simp : ∀ s : Finset (Fin M.n), IsCompact (zhSimplexCarrier M.n s) := by
      intro s
      let box_n : Set (Fin M.n → ℝ) := Set.pi Set.univ (fun _ : Fin M.n => Set.Icc (0 : ℝ) 1)
      have hComp_box : IsCompact box_n := isCompact_univ_pi (fun _ => isCompact_Icc)
      have hClosed_simp : IsClosed (zhSimplexCarrier M.n s) := by
        have hEq : zhSimplexCarrier M.n s =
            (⋂ i : Fin M.n, {w : Fin M.n → ℝ | 0 ≤ w i}) ∩
            {w : Fin M.n → ℝ | ∑ i : Fin M.n, w i = 1} ∩
            (⋂ i : Fin M.n, {w : Fin M.n → ℝ | i ∉ s → w i = 0}) := by
          ext w; simp [zhSimplexCarrier, and_assoc]
        rw [hEq]
        refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)).inter
          (isClosed_iInter fun i => ?_)
        by_cases his : i ∈ s
        · have h1 : {w : Fin M.n → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [his]
          rw [h1]; exact isClosed_univ
        · have h1 : {w : Fin M.n → ℝ | i ∉ s → w i = 0} = {w : Fin M.n → ℝ | w i = 0} := by
            ext w; simp [his]
          rw [h1]; exact isClosed_eq (continuous_apply i) continuous_const
      refine IsCompact.of_isClosed_subset hComp_box hClosed_simp ?_
      intro w hw i _
      exact ⟨hw.1 i, le_trans (Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i))
        (le_of_eq hw.2.1)⟩
    let tetCenter : Finset (Fin M.n) → (Fin M.n → ℝ) :=
      fun s i => if i ∈ s then (1 / 4 : ℝ) else 0
    have hTetCenter_mem : ∀ s : Finset (Fin M.n), s.card = 4 →
        tetCenter s ∈ zhSimplexCarrier M.n s := by
      intro s hs4
      refine ⟨fun i => by dsimp [tetCenter]; split_ifs <;> norm_num, ?_, fun i hi => if_neg hi⟩
      have hsum : ∑ i : Fin M.n, tetCenter s i = ∑ i ∈ s, (1 / 4 : ℝ) := by
        dsimp [tetCenter]
        rw [← Finset.sum_filter]
        have hflt : (Finset.univ : Finset (Fin M.n)).filter (· ∈ s) = s := by ext i; simp
        rw [hflt]
      rw [hsum, Finset.sum_const, hs4]
      norm_num
    have hTetCenter_nBdry : ∀ s : Finset (Fin M.n), s.card = 4 →
        tetCenter s ∉ M.bdryCarrier := by
      rintro s hs4 ⟨f, hf_b, hmem_f⟩
      have hsub : s ⊆ f := by
        intro u hu
        by_contra huf
        have h0 := hmem_f.2.2 u huf
        dsimp [tetCenter] at h0
        rw [if_pos hu] at h0
        norm_num at h0
      have hle := Finset.card_le_card hsub
      rw [hs4, hf_b.1] at hle
      omega
    let Adj : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) →
        (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → Prop :=
      fun t₁ t₂ => t₁ ∈ M.tets ∧ t₂ ∈ M.tets ∧ (zhTetFinset t₁ ∩ zhTetFinset t₂).card = 3
    have hReach : Relation.ReflTransGen Adj t_plus t_minus := by
      by_contra hNotReach
      let T_A := M.tets.filter (fun t => decide (Relation.ReflTransGen Adj t_plus t))
      let T_B := M.tets.filter (fun t => !decide (Relation.ReflTransGen Adj t_plus t))
      have ht_plus_TA : t_plus ∈ T_A :=
        List.mem_filter.mpr ⟨ht_plus_mem, decide_eq_true Relation.ReflTransGen.refl⟩
      have ht_minus_TB : t_minus ∈ T_B := by
        refine List.mem_filter.mpr ⟨ht_minus_mem, ?_⟩
        simp [hNotReach]
      have hCardInter_le2 : ∀ t_a ∈ T_A, ∀ t_b ∈ T_B,
          (zhTetFinset t_a ∩ zhTetFinset t_b).card ≤ 2 := by
        intro t_a hta t_b htb
        rcases List.mem_filter.mp hta with ⟨hta_mem, hta_r⟩
        rcases List.mem_filter.mp htb with ⟨htb_mem, htb_nr⟩
        have hReach_a : Relation.ReflTransGen Adj t_plus t_a := of_decide_eq_true hta_r
        have hNotReach_b : ¬ Relation.ReflTransGen Adj t_plus t_b := by
          simpa using htb_nr
        have hab_ne : t_a ≠ t_b := fun h => hNotReach_b (h ▸ hReach_a)
        have hset_ne : zhTetFinset t_a ≠ zhTetFinset t_b :=
          fun h => hab_ne (hInjOn_tetSet hta_mem htb_mem h)
        have hcard_le4 : (zhTetFinset t_a ∩ zhTetFinset t_b).card ≤ 4 := by
          calc (zhTetFinset t_a ∩ zhTetFinset t_b).card
              ≤ (zhTetFinset t_a).card := Finset.card_le_card Finset.inter_subset_left
            _ = 4 := hCard4 t_a hta_mem
        have hcard_ne4 : (zhTetFinset t_a ∩ zhTetFinset t_b).card ≠ 4 := by
          intro hc4
          have heq_a : zhTetFinset t_a ∩ zhTetFinset t_b = zhTetFinset t_a :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hCard4 t_a hta_mem, hc4])
          have heq_b : zhTetFinset t_a ∩ zhTetFinset t_b = zhTetFinset t_b :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hCard4 t_b htb_mem, hc4])
          exact hset_ne (heq_a.symm.trans heq_b)
        have hcard_ne3 : (zhTetFinset t_a ∩ zhTetFinset t_b).card ≠ 3 := by
          intro hc3
          exact hNotReach_b (Relation.ReflTransGen.tail hReach_a ⟨hta_mem, htb_mem, hc3⟩)
        omega
      let C_A : Set (Fin M.n → ℝ) :=
        ⋃ t ∈ T_A.toFinset, zhSimplexCarrier M.n (zhTetFinset t)
      let C_B : Set (Fin M.n → ℝ) :=
        ⋃ t ∈ T_B.toFinset, zhSimplexCarrier M.n (zhTetFinset t)
      have hClosed_CA : IsClosed C_A :=
        (T_A.toFinset.isCompact_biUnion fun t _ => hComp_Simp (zhTetFinset t)).isClosed
      have hClosed_CB : IsClosed C_B :=
        (T_B.toFinset.isCompact_biUnion fun t _ => hComp_Simp (zhTetFinset t)).isClosed
      have hCarr_sub : M.carrier ⊆ C_A ∪ C_B := by
        rintro w ⟨t, ht, hw⟩
        by_cases hr : Relation.ReflTransGen Adj t_plus t
        · exact Or.inl (Set.mem_biUnion (List.mem_toFinset.mpr
            (List.mem_filter.mpr ⟨ht, decide_eq_true hr⟩)) hw)
        · exact Or.inr (Set.mem_biUnion (List.mem_toFinset.mpr
            (List.mem_filter.mpr ⟨ht, by simp [hr]⟩)) hw)
      have hNotSubA : ¬ (M.carrier ⊆ C_A) := by
        intro hsub
        let bm := tetCenter (zhTetFinset t_minus)
        have hbm_simp : bm ∈ zhSimplexCarrier M.n (zhTetFinset t_minus) :=
          hTetCenter_mem _ (hCard4 t_minus ht_minus_mem)
        have hbm_CA : bm ∈ C_A := hsub ⟨t_minus, ht_minus_mem, hbm_simp⟩
        simp only [C_A, Set.mem_iUnion, List.mem_toFinset] at hbm_CA
        rcases hbm_CA with ⟨t_a, hta_TA, hbm_ta⟩
        have hsub_set : zhTetFinset t_minus ⊆ zhTetFinset t_a := by
          intro u hu
          by_contra hua
          have h0 := hbm_ta.2.2 u hua
          dsimp [bm, tetCenter] at h0
          rw [if_pos hu] at h0
          norm_num at h0
        have hcard_inter : (zhTetFinset t_a ∩ zhTetFinset t_minus).card = 4 := by
          rw [Finset.inter_comm, Finset.inter_eq_left.mpr hsub_set]
          exact hCard4 t_minus ht_minus_mem
        have hle2 := hCardInter_le2 t_a hta_TA t_minus ht_minus_TB
        omega
      have hNotSubB : ¬ (M.carrier ⊆ C_B) := by
        intro hsub
        let bp := tetCenter (zhTetFinset t_plus)
        have hbp_simp : bp ∈ zhSimplexCarrier M.n (zhTetFinset t_plus) :=
          hTetCenter_mem _ (hCard4 t_plus ht_plus_mem)
        have hbp_CB : bp ∈ C_B := hsub ⟨t_plus, ht_plus_mem, hbp_simp⟩
        simp only [C_B, Set.mem_iUnion, List.mem_toFinset] at hbp_CB
        rcases hbp_CB with ⟨t_b, htb_TB, hbp_tb⟩
        have hsub_set : zhTetFinset t_plus ⊆ zhTetFinset t_b := by
          intro u hu
          by_contra hub
          have h0 := hbp_tb.2.2 u hub
          dsimp [bp, tetCenter] at h0
          rw [if_pos hu] at h0
          norm_num at h0
        have hcard_inter : (zhTetFinset t_plus ∩ zhTetFinset t_b).card = 4 := by
          rw [Finset.inter_eq_left.mpr hsub_set]
          exact hCard4 t_plus ht_plus_mem
        have hle2 := hCardInter_le2 t_plus ht_plus_TA t_b htb_TB
        omega
      have hInter_ne : (M.carrier ∩ (C_A ∩ C_B)).Nonempty := by
        rw [Set.nonempty_iff_ne_empty]
        intro hEmpty
        rcases isPreconnected_iff_subset_of_disjoint_closed.mp hPreconn C_A C_B
          hClosed_CA hClosed_CB hCarr_sub hEmpty with hA | hB
        · exact hNotSubA hA
        · exact hNotSubB hB
      obtain ⟨w₀, _, hw₀_A, hw₀_B⟩ := hInter_ne
      simp only [C_A, C_B, Set.mem_iUnion, List.mem_toFinset] at hw₀_A hw₀_B
      obtain ⟨t_a0, hta0_TA, hw₀_ta0⟩ := hw₀_A
      obtain ⟨t_b0, htb0_TB, hw₀_tb0⟩ := hw₀_B
      have hex_v : ∃ v : Fin M.n, 0 < w₀ v := by
        by_contra hAllLe
        push_neg at hAllLe
        have hAll0 : ∀ i : Fin M.n, w₀ i = 0 :=
          fun i => le_antisymm (hAllLe i) (hw₀_ta0.1 i)
        have hsum := hw₀_ta0.2.1
        simp [hAll0] at hsum
      obtain ⟨v, hw₀_v_pos⟩ := hex_v
      have hv_ta0 : v ∈ zhTetFinset t_a0 := by
        by_contra hnv
        linarith [hw₀_ta0.2.2 v hnv]
      have hv_tb0 : v ∈ zhTetFinset t_b0 := by
        by_contra hnv
        linarith [hw₀_tb0.2.2 v hnv]
      let T_Av := T_A.filter (fun t => decide (v ∈ zhTetFinset t))
      let T_Bv := T_B.filter (fun t => decide (v ∈ zhTetFinset t))
      let S_A : Set (Fin M.n → ℝ) :=
        ⋃ t ∈ T_Av.toFinset, zhSimplexCarrier M.n (zhTetFinset t)
      let S_B : Set (Fin M.n → ℝ) :=
        ⋃ t ∈ T_Bv.toFinset, zhSimplexCarrier M.n (zhTetFinset t)
      have hComp_SA : IsCompact S_A :=
        T_Av.toFinset.isCompact_biUnion fun t _ => hComp_Simp (zhTetFinset t)
      have hComp_SB : IsCompact S_B :=
        T_Bv.toFinset.isCompact_biUnion fun t _ => hComp_Simp (zhTetFinset t)
      have hStar_eq : M.closedStar v = S_A ∪ S_B := by
        ext w
        constructor
        · rintro ⟨t, ht, hvt, hw⟩
          by_cases hr : Relation.ReflTransGen Adj t_plus t
          · refine Or.inl (Set.mem_biUnion ?_ hw)
            rw [Finset.mem_coe, List.mem_toFinset]
            exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨ht, decide_eq_true hr⟩, decide_eq_true hvt⟩
          · refine Or.inr (Set.mem_biUnion ?_ hw)
            rw [Finset.mem_coe, List.mem_toFinset]
            exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨ht, by simp [hr]⟩, decide_eq_true hvt⟩
        · rintro (hwA | hwB)
          · simp only [S_A, Set.mem_iUnion, List.mem_toFinset] at hwA
            rcases hwA with ⟨t, ht_Av, hw⟩
            rcases List.mem_filter.mp ht_Av with ⟨ht_A, hvt⟩
            exact ⟨t, (List.mem_filter.mp ht_A).1, of_decide_eq_true hvt, hw⟩
          · simp only [S_B, Set.mem_iUnion, List.mem_toFinset] at hwB
            rcases hwB with ⟨t, ht_Bv, hw⟩
            rcases List.mem_filter.mp ht_Bv with ⟨ht_B, hvt⟩
            exact ⟨t, (List.mem_filter.mp ht_B).1, of_decide_eq_true hvt, hw⟩
      have hta0_mem : t_a0 ∈ M.tets := (List.mem_filter.mp hta0_TA).1
      have htb0_mem : t_b0 ∈ M.tets := (List.mem_filter.mp htb0_TB).1
      let b_a := tetCenter (zhTetFinset t_a0)
      let b_b := tetCenter (zhTetFinset t_b0)
      have hba_SA : b_a ∈ S_A := by
        refine Set.mem_biUnion ?_ (hTetCenter_mem _ (hCard4 t_a0 hta0_mem))
        rw [Finset.mem_coe, List.mem_toFinset]
        exact List.mem_filter.mpr ⟨hta0_TA, decide_eq_true hv_ta0⟩
      have hbb_SB : b_b ∈ S_B := by
        refine Set.mem_biUnion ?_ (hTetCenter_mem _ (hCard4 t_b0 htb0_mem))
        rw [Finset.mem_coe, List.mem_toFinset]
        exact List.mem_filter.mpr ⟨htb0_TB, decide_eq_true hv_tb0⟩
      have hba_nSB : b_a ∉ S_B := by
        intro hmem
        simp only [S_B, Set.mem_iUnion, List.mem_toFinset] at hmem
        rcases hmem with ⟨t_b, htb_Bv, hb_tb⟩
        have htb_TB : t_b ∈ T_B := (List.mem_filter.mp htb_Bv).1
        have hsub : zhTetFinset t_a0 ⊆ zhTetFinset t_b := by
          intro u hu
          by_contra hub
          have h0 := hb_tb.2.2 u hub
          dsimp [b_a, tetCenter] at h0
          rw [if_pos hu] at h0
          norm_num at h0
        have hc4 : (zhTetFinset t_a0 ∩ zhTetFinset t_b).card = 4 := by
          rw [Finset.inter_eq_left.mpr hsub]; exact hCard4 t_a0 hta0_mem
        have hle2 := hCardInter_le2 t_a0 hta0_TA t_b htb_TB
        omega
      have hbb_nSA : b_b ∉ S_A := by
        intro hmem
        simp only [S_A, Set.mem_iUnion, List.mem_toFinset] at hmem
        rcases hmem with ⟨t_a, hta_Av, hb_ta⟩
        have hta_TA : t_a ∈ T_A := (List.mem_filter.mp hta_Av).1
        have hsub : zhTetFinset t_b0 ⊆ zhTetFinset t_a := by
          intro u hu
          by_contra hua
          have h0 := hb_ta.2.2 u hua
          dsimp [b_b, tetCenter] at h0
          rw [if_pos hu] at h0
          norm_num at h0
        have hc4 : (zhTetFinset t_a ∩ zhTetFinset t_b0).card = 4 := by
          rw [Finset.inter_comm, Finset.inter_eq_left.mpr hsub]; exact hCard4 t_b0 htb0_mem
        have hle2 := hCardInter_le2 t_a hta_TA t_b0 htb0_TB
        omega
      have hba_star : b_a ∈ M.closedStar v := by rw [hStar_eq]; exact Or.inl hba_SA
      have hbb_star : b_b ∈ M.closedStar v := by rw [hStar_eq]; exact Or.inr hbb_SB
      have hba_v : b_a v ≠ 0 := by dsimp [b_a, tetCenter]; rw [if_pos hv_ta0]; norm_num
      have hbb_v : b_b v ≠ 0 := by dsimp [b_b, tetCenter]; rw [if_pos hv_tb0]; norm_num
      have hba_nbdry : b_a ∉ M.bdryCarrier := hTetCenter_nBdry _ (hCard4 t_a0 hta0_mem)
      have hbb_nbdry : b_b ∉ M.bdryCarrier := hTetCenter_nBdry _ (hCard4 t_b0 htb0_mem)
      have hStarChartLines : ∀ (φ_v : (Fin M.n → ℝ) → R3),
          (∀ t ∈ M.tets, v ∈ zhTetFinset t →
            IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed M.n t)) →
          ∃ lines : List (R3 × R3),
            φ_v '' (S_A ∩ S_B) ⊆ {x : R3 | ∃ l ∈ lines, ∃ s : ℝ, x = l.1 + s • l.2} := by
        intro φ_v hPA_all
        let stdCorner : Fin 4 → R3 :=
          ![BraidClosure.mkR3 0 0 0, BraidClosure.mkR3 1 0 0,
            BraidClosure.mkR3 0 1 0, BraidClosure.mkR3 0 0 1]
        have hCorner_mem : ∀ j : Fin 4, stdCorner j ∈ stdTetSet3 := by
          intro j; fin_cases j <;> simp [stdCorner, stdTetSet3, BraidClosure.mkR3]
        let tetIdx : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → Fin 4 → Fin M.n :=
          fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2]
        have hEmbed_corner : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (j : Fin 4),
            zhStdTetEmbed M.n t (stdCorner j) = Pi.single (tetIdx t j) (1 : ℝ) := by
          intro t j
          funext k
          fin_cases j <;> simp [stdCorner, tetIdx, zhStdTetEmbed, zhTetBaryComb, BraidClosure.mkR3]
        have hEmbed_seg : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (q₁ q₂ : R3) (s : ℝ),
            zhStdTetEmbed M.n t ((1 - s) • q₁ + s • q₂) =
              (1 - s) • zhStdTetEmbed M.n t q₁ + s • zhStdTetEmbed M.n t q₂ := by
          intro t q₁ q₂ s
          funext k
          simp only [zhStdTetEmbed, zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          ring
        have hPA_ta : ∀ t_a : {t // t ∈ T_Av},
            ∃ cells : List PolyCell3,
              IsPolyCellPartition stdTetSet3 cells ∧
              ∀ H ∈ cells, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn (φ_v ∘ zhStdTetEmbed M.n t_a.1) A (polyCellSet H) := by
          intro ⟨t_a, hta⟩
          rcases List.mem_filter.mp hta with ⟨hta_A, hvt⟩
          exact (hPA_all t_a (List.mem_filter.mp hta_A).1 (of_decide_eq_true hvt)).2
        let cellsOf := fun t_a : {t // t ∈ T_Av} => Classical.choose (hPA_ta t_a)
        have hCellsSpec := fun t_a : {t // t ∈ T_Av} => Classical.choose_spec (hPA_ta t_a)
        let affOf := fun (t_a : {t // t ∈ T_Av}) (H : {H // H ∈ cellsOf t_a}) =>
          Classical.choose ((hCellsSpec t_a).2 H.1 H.2)
        have hAffSpec := fun (t_a : {t // t ∈ T_Av}) (H : {H // H ∈ cellsOf t_a}) =>
          Classical.choose_spec ((hCellsSpec t_a).2 H.1 H.2)
        let lines : List (R3 × R3) :=
          T_Av.attach.flatMap (fun t_a =>
            (List.finRange 4).flatMap (fun j_v =>
              (List.finRange 4).flatMap (fun j_u =>
                (cellsOf t_a).attach.map (fun H =>
                  let A := affOf t_a H
                  (A (stdCorner j_v), A.linear (stdCorner j_u - stdCorner j_v))))))
        refine ⟨lines, ?_⟩
        rintro _ ⟨w, ⟨hwA, hwB⟩, rfl⟩
        simp only [S_A, S_B, Set.mem_iUnion, List.mem_toFinset] at hwA hwB
        rcases hwA with ⟨t_a, hta_Av, hw_ta⟩
        rcases hwB with ⟨t_b, htb_Bv, hw_tb⟩
        rcases List.mem_filter.mp hta_Av with ⟨hta_TA, hv_ta_b⟩
        rcases List.mem_filter.mp htb_Bv with ⟨htb_TB, hv_tb_b⟩
        have hv_ta : v ∈ zhTetFinset t_a := of_decide_eq_true hv_ta_b
        have hv_tb : v ∈ zhTetFinset t_b := of_decide_eq_true hv_tb_b
        let I := zhTetFinset t_a ∩ zhTetFinset t_b
        have hv_I : v ∈ I := Finset.mem_inter.mpr ⟨hv_ta, hv_tb⟩
        have hI_le2 : I.card ≤ 2 := hCardInter_le2 t_a hta_TA t_b htb_TB
        have hErase_le1 : (I.erase v).card ≤ 1 := by
          have := Finset.card_erase_of_mem hv_I
          omega
        have hex_u : ∃ u ∈ zhTetFinset t_a, I ⊆ {v, u} := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hErase_le1 with h0 | h1
          · rw [Finset.card_eq_zero] at h0
            refine ⟨v, hv_ta, fun x hx => ?_⟩
            by_cases hxv : x = v
            · simp [hxv]
            · exfalso
              have hx_er : x ∈ I.erase v := Finset.mem_erase.mpr ⟨hxv, hx⟩
              rw [h0] at hx_er; exact Finset.notMem_empty x hx_er
          · obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp h1
            have hu_mem : u ∈ I.erase v := by rw [hu_eq]; exact Finset.mem_singleton_self u
            have hu_ta : u ∈ zhTetFinset t_a := (Finset.mem_inter.mp (Finset.erase_subset v I hu_mem)).1
            refine ⟨u, hu_ta, fun x hx => ?_⟩
            by_cases hxv : x = v
            · simp [hxv]
            · have hx_er : x ∈ I.erase v := Finset.mem_erase.mpr ⟨hxv, hx⟩
              rw [hu_eq, Finset.mem_singleton] at hx_er
              simp [hx_er]
        obtain ⟨u, hu_ta, hI_sub⟩ := hex_u
        have hw_out_vu : ∀ i : Fin M.n, i ∉ ({v, u} : Finset (Fin M.n)) → w i = 0 := by
          intro i hi
          have hi_nI : i ∉ I := fun h => hi (hI_sub h)
          rw [Finset.mem_inter, not_and_or] at hi_nI
          rcases hi_nI with hna | hnb
          · exact hw_ta.2.2 i hna
          · exact hw_tb.2.2 i hnb
        let s_w : ℝ := if u = v then 0 else w u
        have hs_bounds : 0 ≤ s_w ∧ s_w ≤ 1 ∧
            w = (1 - s_w) • Pi.single v (1 : ℝ) + s_w • Pi.single u (1 : ℝ) := by
          have hsum_vu : ∑ i ∈ ({v, u} : Finset (Fin M.n)), w i = 1 := by
            rw [← hw_ta.2.1]
            exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw_out_vu i hi)
          by_cases huv : u = v
          · subst huv
            have hs0 : s_w = 0 := if_pos rfl
            rw [hs0]
            simp only [Finset.pair_eq_singleton, Finset.sum_singleton] at hsum_vu
            refine ⟨le_rfl, zero_le_one, ?_⟩
            funext i
            by_cases hiv : i = u
            · subst hiv; simp [hsum_vu]
            · have hout := hw_out_vu i (by simp [hiv])
              simp [hout, Pi.single_eq_of_ne hiv]
          · have hs_eq : s_w = w u := if_neg huv
            rw [Finset.sum_pair (Ne.symm huv)] at hsum_vu
            rw [hs_eq]
            refine ⟨hw_ta.1 u, by linarith [hw_ta.1 v], ?_⟩
            funext i
            by_cases hiv : i = v
            · subst hiv
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
                Pi.single_eq_of_ne (Ne.symm huv)]
              linarith
            · by_cases hiu : i = u
              · subst hiu
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
                  Pi.single_eq_of_ne huv]
                ring
              · have hout := hw_out_vu i (by simp [hiv, hiu])
                simp [hout, Pi.single_eq_of_ne hiv, Pi.single_eq_of_ne hiu]
        have hex_idx : ∀ x ∈ zhTetFinset t_a, ∃ j : Fin 4, tetIdx t_a j = x := by
          intro x hx
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
        obtain ⟨j_v, hj_v⟩ := hex_idx v hv_ta
        obtain ⟨j_u, hj_u⟩ := hex_idx u hu_ta
        let q : R3 := (1 - s_w) • stdCorner j_v + s_w • stdCorner j_u
        have hq_tet : q ∈ stdTetSet3 := by
          have hc1 := hCorner_mem j_v
          have hc2 := hCorner_mem j_u
          have hs0 := hs_bounds.1
          have hs1 := hs_bounds.2.1
          dsimp [stdTetSet3] at hc1 hc2 ⊢
          have hq0 : q 0 = (1 - s_w) * (stdCorner j_v) 0 + s_w * (stdCorner j_u) 0 := rfl
          have hq1 : q 1 = (1 - s_w) * (stdCorner j_v) 1 + s_w * (stdCorner j_u) 1 := rfl
          have hq2 : q 2 = (1 - s_w) * (stdCorner j_v) 2 + s_w * (stdCorner j_u) 2 := rfl
          rw [hq0, hq1, hq2]
          exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
        have hEmbed_q : zhStdTetEmbed M.n t_a q = w := by
          dsimp [q]
          rw [hEmbed_seg, hEmbed_corner, hEmbed_corner, hj_v, hj_u, ← hs_bounds.2.2]
        let ta_sub : {t // t ∈ T_Av} := ⟨t_a, hta_Av⟩
        have hq_part : q ∈ {x : R3 | ∃ H ∈ cellsOf ta_sub, x ∈ polyCellSet H} := by
          rw [← (hCellsSpec ta_sub).1.2.2]; exact hq_tet
        rcases hq_part with ⟨H, hH_mem, hq_H⟩
        let H_sub : {H // H ∈ cellsOf ta_sub} := ⟨H, hH_mem⟩
        let A := affOf ta_sub H_sub
        have hφ_eq : φ_v w = A q := by
          rw [← hEmbed_q]
          exact hAffSpec ta_sub H_sub hq_H
        have hAq_line : A q = A (stdCorner j_v) + s_w • A.linear (stdCorner j_u - stdCorner j_v) := by
          have hq_vadd : q = (s_w • (stdCorner j_u - stdCorner j_v)) +ᵥ stdCorner j_v := by
            rw [vadd_eq_add]
            dsimp [q]; ext i; simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]; ring
          rw [hq_vadd, AffineMap.map_vadd, LinearMap.map_smul, vadd_eq_add, add_comm]
        refine ⟨(A (stdCorner j_v), A.linear (stdCorner j_u - stdCorner j_v)), ?_, s_w, ?_⟩
        · dsimp [lines]
          refine List.mem_flatMap.mpr ⟨ta_sub, List.mem_attach _ _, ?_⟩
          refine List.mem_flatMap.mpr ⟨j_v, List.mem_finRange j_v, ?_⟩
          refine List.mem_flatMap.mpr ⟨j_u, List.mem_finRange j_u, ?_⟩
          exact List.mem_map_of_mem (List.mem_attach _ H_sub)
        · rw [hφ_eq, hAq_line]
      have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
        fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
      have hOpen_cube1 : IsOpen (openCube3 1) := by
        have hEq : openCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| < 1} := by ext x; simp [openCube3]
        rw [hEq]
        exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
      have hConv_cube1 : Convex ℝ (openCube3 1) := by
        intro x hx y hy a b ha hb hab i
        have hxi : |x i| < 1 := hx i
        have hyi : |y i| < 1 := hy i
        change |a * x i + b * y i| < 1
        calc |a * x i + b * y i|
            ≤ |a * x i| + |b * y i| := abs_add_le _ _
          _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ < a * 1 + b * 1 := by
              rcases eq_or_lt_of_le ha with rfl | ha_pos
              · simp only [zero_mul, zero_add] at hab ⊢
                rw [hab, one_mul, mul_one]; exact hyi
              · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxi ha_pos)
                  (mul_le_mul_of_nonneg_left (le_of_lt hyi) hb)
          _ = 1 := by linarith
      by_cases hv_bdry : ∃ f : Finset (Fin M.n), M.isBdryFace f ∧ v ∈ f
      · obtain ⟨φ_v, ψ_v, hCont_φ, _, hPA_φ, hMaps_φ, hMaps_ψ, hLeft_φ, hRight_φ, _,
            hImg_bdry, hImg_link⟩ := (hStarCharts v).2 hv_bdry
        have hInj_φ : Set.InjOn φ_v (M.closedStar v) :=
          fun w₁ hw₁ w₂ hw₂ hEq => by rw [← hLeft_φ w₁ hw₁, ← hLeft_φ w₂ hw₂, hEq]
        let K_A := φ_v '' S_A
        let K_B := φ_v '' S_B
        have hClosed_KA : IsClosed K_A :=
          (hComp_SA.image_of_continuousOn (hCont_φ.mono (by rw [hStar_eq]; exact Set.subset_union_left))).isClosed
        have hClosed_KB : IsClosed K_B :=
          (hComp_SB.image_of_continuousOn (hCont_φ.mono (by rw [hStar_eq]; exact Set.subset_union_right))).isClosed
        let U_v : Set R3 := {x : R3 | x ∈ openCube3 1 ∧ 0 < x 2}
        have hOpen_Uv : IsOpen U_v := hOpen_cube1.inter (isOpen_lt continuous_const (hCont_coord 2))
        have hConv_Uv : Convex ℝ U_v := by
          intro x hx y hy a b ha hb hab
          refine ⟨hConv_cube1 hx.1 hy.1 ha hb hab, ?_⟩
          change 0 < a * x 2 + b * y 2
          have hx2 := hx.2; have hy2 := hy.2
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            rw [hb1]; linarith
          · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx2) (mul_nonneg hb (le_of_lt hy2))
        have hUv_cover : U_v ⊆ K_A ∪ K_B := by
          intro x ⟨hx_op, hx2⟩
          have hx_H : x ∈ {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} :=
            ⟨fun i => le_of_lt (hx_op i), le_of_lt hx2⟩
          have hψ_mem : ψ_v x ∈ S_A ∪ S_B := by rw [← hStar_eq]; exact hMaps_ψ hx_H
          rw [← Set.image_union, ← hRight_φ x hx_H]
          exact Set.mem_image_of_mem _ hψ_mem
        have hIn_Uv : ∀ w ∈ M.closedStar v, w v ≠ 0 → w ∉ M.bdryCarrier → φ_v w ∈ U_v := by
          intro w hw hwv hwnb
          have hH := hMaps_φ hw
          refine ⟨?_, ?_⟩
          · by_contra hnop
            have hmem : φ_v w ∈ {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2} :=
              ⟨⟨hH.1, hnop⟩, hH.2⟩
            rw [← hImg_link] at hmem
            rcases hmem with ⟨w', ⟨hw'_st, hw'0⟩, hw'_eq⟩
            exact hwv ((hInj_φ hw'_st hw hw'_eq) ▸ hw'0)
          · rcases eq_or_lt_of_le hH.2 with h0 | hpos
            · exfalso
              have hmem : φ_v w ∈ {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} := ⟨hH.1, h0.symm⟩
              rw [← hImg_bdry] at hmem
              rcases hmem with ⟨w', ⟨hw'_st, hw'_bd⟩, hw'_eq⟩
              exact hwnb ((hInj_φ hw'_st hw hw'_eq) ▸ hw'_bd)
            · exact hpos
        have hxA_U : φ_v b_a ∈ U_v := hIn_Uv b_a hba_star hba_v hba_nbdry
        have hxB_U : φ_v b_b ∈ U_v := hIn_Uv b_b hbb_star hbb_v hbb_nbdry
        have hxA_nKB : φ_v b_a ∉ K_B := by
          rintro ⟨w, hwB, hw_eq⟩
          have hw_st : w ∈ M.closedStar v := by rw [hStar_eq]; exact Or.inr hwB
          exact hba_nSB ((hInj_φ hw_st hba_star hw_eq) ▸ hwB)
        have hxB_nKA : φ_v b_b ∉ K_A := by
          rintro ⟨w, hwA, hw_eq⟩
          have hw_st : w ∈ M.closedStar v := by rw [hStar_eq]; exact Or.inl hwA
          exact hbb_nSA ((hInj_φ hw_st hbb_star hw_eq) ▸ hwA)
        obtain ⟨lines, hLines⟩ := hStarChartLines φ_v hPA_φ
        have hInter_sub : U_v ∩ (K_A ∩ K_B) ⊆ {x : R3 | ∃ l ∈ lines, ∃ s : ℝ, x = l.1 + s • l.2} := by
          rintro x ⟨_, ⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, hEq⟩⟩
          have hw₁_st : w₁ ∈ M.closedStar v := by rw [hStar_eq]; exact Or.inl hw₁
          have hw₂_st : w₂ ∈ M.closedStar v := by rw [hStar_eq]; exact Or.inr hw₂
          have hw_eq : w₁ = w₂ := hInj_φ hw₂_st hw₁_st hEq |>.symm
          exact hLines ⟨w₁, ⟨hw₁, hw_eq ▸ hw₂⟩, rfl⟩
        exact hAvoidLines U_v K_A K_B (φ_v b_a) (φ_v b_b) lines
          hConv_Uv hOpen_Uv hClosed_KA hClosed_KB hUv_cover hxA_U hxA_nKB hxB_U hxB_nKA hInter_sub
      · have hv_int : ∀ f : Finset (Fin M.n), M.isBdryFace f → v ∉ f :=
          fun f hf hvf => hv_bdry ⟨f, hf, hvf⟩
        obtain ⟨φ_v, ψ_v, hCont_φ, _, hPA_φ, hMaps_φ, hMaps_ψ, hLeft_φ, hRight_φ, _,
            hImg_link⟩ := (hStarCharts v).1 hv_int
        have hInj_φ : Set.InjOn φ_v (M.closedStar v) :=
          fun w₁ hw₁ w₂ hw₂ hEq => by rw [← hLeft_φ w₁ hw₁, ← hLeft_φ w₂ hw₂, hEq]
        let K_A := φ_v '' S_A
        let K_B := φ_v '' S_B
        have hClosed_KA : IsClosed K_A :=
          (hComp_SA.image_of_continuousOn (hCont_φ.mono (by rw [hStar_eq]; exact Set.subset_union_left))).isClosed
        have hClosed_KB : IsClosed K_B :=
          (hComp_SB.image_of_continuousOn (hCont_φ.mono (by rw [hStar_eq]; exact Set.subset_union_right))).isClosed
        let U_v : Set R3 := openCube3 1
        have hUv_cover : U_v ⊆ K_A ∪ K_B := by
          intro x hx_op
          have hx_cl : x ∈ closedCube3 1 := fun i => le_of_lt (hx_op i)
          have hψ_mem : ψ_v x ∈ S_A ∪ S_B := by rw [← hStar_eq]; exact hMaps_ψ hx_cl
          rw [← Set.image_union, ← hRight_φ x hx_cl]
          exact Set.mem_image_of_mem _ hψ_mem
        have hIn_Uv : ∀ w ∈ M.closedStar v, w v ≠ 0 → φ_v w ∈ U_v := by
          intro w hw hwv
          by_contra hnop
          have hmem : φ_v w ∈ closedCube3 1 \ openCube3 1 := ⟨hMaps_φ hw, hnop⟩
          rw [← hImg_link] at hmem
          rcases hmem with ⟨w', ⟨hw'_st, hw'0⟩, hw'_eq⟩
          exact hwv ((hInj_φ hw'_st hw hw'_eq) ▸ hw'0)
        have hxA_U : φ_v b_a ∈ U_v := hIn_Uv b_a hba_star hba_v
        have hxB_U : φ_v b_b ∈ U_v := hIn_Uv b_b hbb_star hbb_v
        have hxA_nKB : φ_v b_a ∉ K_B := by
          rintro ⟨w, hwB, hw_eq⟩
          have hw_st : w ∈ M.closedStar v := by rw [hStar_eq]; exact Or.inr hwB
          exact hba_nSB ((hInj_φ hw_st hba_star hw_eq) ▸ hwB)
        have hxB_nKA : φ_v b_b ∉ K_A := by
          rintro ⟨w, hwA, hw_eq⟩
          have hw_st : w ∈ M.closedStar v := by rw [hStar_eq]; exact Or.inl hwA
          exact hbb_nSA ((hInj_φ hw_st hbb_star hw_eq) ▸ hwA)
        obtain ⟨lines, hLines⟩ := hStarChartLines φ_v hPA_φ
        have hInter_sub : U_v ∩ (K_A ∩ K_B) ⊆ {x : R3 | ∃ l ∈ lines, ∃ s : ℝ, x = l.1 + s • l.2} := by
          rintro x ⟨_, ⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, hEq⟩⟩
          have hw₁_st : w₁ ∈ M.closedStar v := by rw [hStar_eq]; exact Or.inl hw₁
          have hw₂_st : w₂ ∈ M.closedStar v := by rw [hStar_eq]; exact Or.inr hw₂
          have hw_eq : w₁ = w₂ := hInj_φ hw₂_st hw₁_st hEq |>.symm
          exact hLines ⟨w₁, ⟨hw₁, hw_eq ▸ hw₂⟩, rfl⟩
        exact hAvoidLines U_v K_A K_B (φ_v b_a) (φ_v b_b) lines
          hConv_cube1 hOpen_cube1 hClosed_KA hClosed_KB hUv_cover hxA_U hxA_nKB hxB_U hxB_nKA hInter_sub
    have hSimpleWalk : ∀ x : Fin M.n × Fin M.n × Fin M.n × Fin M.n,
        Relation.ReflTransGen Adj t_plus x →
        ∃ L : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n),
          1 ≤ L.length ∧
          L.Nodup ∧
          (∀ h0 : 0 < L.length, L[0]'h0 = t_plus) ∧
          (∀ hL : L.length - 1 < L.length, L[L.length - 1]'hL = x) ∧
          (∀ t ∈ L, t ∈ M.tets) ∧
          (∀ i : ℕ, ∀ hi : i + 1 < L.length, Adj (L[i]'(Nat.lt_of_succ_lt hi)) (L[i + 1]'hi)) := by
      intro x hx
      induction hx with
      | refl =>
        refine ⟨[t_plus], le_rfl, List.nodup_singleton _, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
        · intro t ht; rw [List.mem_singleton.mp ht]; exact ht_plus_mem
        · intro i hi; simp at hi
      | @tail b c _ hbc ih =>
        obtain ⟨L, hlen1, hNodupL, hHead, hLast, hMemL, hAdjL⟩ := ih
        by_cases hcL : c ∈ L
        · obtain ⟨L₁, L₂, rfl⟩ := List.mem_iff_append.mp hcL
          let L' := L₁ ++ [c]
          have hlen' : 1 ≤ L'.length := by simp [L']
          have hEq_assoc : L₁ ++ c :: L₂ = L' ++ L₂ := by simp [L']
          rw [hEq_assoc] at hNodupL hHead hMemL hAdjL
          have hNodup' : L'.Nodup := (List.nodup_append.mp hNodupL).1
          refine ⟨L', hlen', hNodup', ?_, ?_, ?_, ?_⟩
          · intro h0
            have h0_full : 0 < (L' ++ L₂).length := by simp [L']
            rw [← List.getElem_append_left h0 (bs := L₂)]
            exact hHead h0_full
          · intro hL'
            simp [L']
          · intro t ht
            exact hMemL t (List.mem_append_left L₂ ht)
          · intro i hi
            have hi_full : i + 1 < (L' ++ L₂).length := by simp [L'] at hi ⊢; omega
            have hi0 : i < L'.length := Nat.lt_of_succ_lt hi
            rw [← List.getElem_append_left hi0 (bs := L₂),
                ← List.getElem_append_left hi (bs := L₂)]
            exact hAdjL i hi_full
        · let L' := L ++ [c]
          have hlen' : 1 ≤ L'.length := by simp [L']
          have hNodup' : L'.Nodup :=
            List.nodup_append.mpr ⟨hNodupL, List.nodup_singleton c,
              fun a ha b hb hEq => by
                rw [hEq, List.mem_singleton.mp hb] at ha
                exact hcL ha⟩
          refine ⟨L', hlen', hNodup', ?_, ?_, ?_, ?_⟩
          · intro h0
            rw [List.getElem_append_left (show 0 < L.length by omega)]
            exact hHead (by omega)
          · intro hL'
            simp [L']
          · intro t ht
            rcases List.mem_append.mp ht with htL | htc
            · exact hMemL t htL
            · rw [List.mem_singleton.mp htc]; exact hbc.2.1
          · intro i hi
            have hlen_eq : L'.length = L.length + 1 := by simp [L']
            by_cases hiL : i + 1 < L.length
            · have hi0 : i < L.length := Nat.lt_of_succ_lt hiL
              rw [List.getElem_append_left hi0, List.getElem_append_left hiL]
              exact hAdjL i hiL
            · have hi_eq : i = L.length - 1 := by omega
              have hi0 : i < L.length := by omega
              have hi1_ge : L.length ≤ i + 1 := by omega
              rw [List.getElem_append_left hi0, List.getElem_append_right hi1_ge]
              have hsub0 : i + 1 - L.length = 0 := by omega
              have hc_get : [c][i + 1 - L.length]'(by simp [hsub0]) = c := by simp [hsub0]
              rw [hc_get]
              have hb_get : L[i]'hi0 = b := by
                conv_lhs => simp only [hi_eq]
                exact hLast (by omega)
              rw [hb_get]
              exact hbc
    obtain ⟨chain, hch_len1, hch_nodup, hch_head, hch_last, hch_mem, hch_adj⟩ :=
      hSimpleWalk t_minus hReach
    have hch_len2 : 2 ≤ chain.length := by
      by_contra hlt2
      have hlen_eq1 : chain.length = 1 := by omega
      have h0 : chain[0]'(by omega) = t_plus := hch_head (by omega)
      have h1 : chain[chain.length - 1]'(by omega) = t_minus := hch_last (by omega)
      simp only [hlen_eq1, Nat.sub_self] at h1
      exact htp_ne_tm (h0.symm.trans h1)
    obtain ⟨k, hch_len_eq⟩ : ∃ k : ℕ, chain.length = k + 1 := ⟨chain.length - 1, by omega⟩
    have hk1 : 1 ≤ k := by omega
    let t_seq : Fin (k + 1) → Fin M.n × Fin M.n × Fin M.n × Fin M.n :=
      fun r => chain[r.val]'(by rw [hch_len_eq]; exact r.isLt)
    have hInj_tseq : Function.Injective t_seq := by
      intro r₁ r₂ hEq
      exact Fin.ext ((hch_nodup.getElem_inj_iff).mp hEq)
    have htseq_mem : ∀ r : Fin (k + 1), t_seq r ∈ M.tets :=
      fun r => hch_mem _ (List.getElem_mem _)
    have htseq_0 : t_seq 0 = t_plus := hch_head (by omega)
    have htseq_k : t_seq ⟨k, Nat.lt_succ_self k⟩ = t_minus := by
      dsimp [t_seq]
      have hidx : k = chain.length - 1 := by omega
      simpa [hidx] using hch_last (by omega)
    have htseq_adj : ∀ r : ℕ, ∀ hr : r < k,
        Adj (t_seq ⟨r, by omega⟩) (t_seq ⟨r + 1, by omega⟩) :=
      fun r hr => hch_adj r (by omega)
    let F_face : Fin (k + 2) → Finset (Fin M.n) := fun s =>
      if s.val = 0 then f_plus
      else if hs : s.val < k + 1 then
        zhTetFinset (t_seq ⟨s.val - 1, by omega⟩) ∩ zhTetFinset (t_seq ⟨s.val, hs⟩)
      else f_minus
    have hF_0 : F_face 0 = f_plus := if_pos rfl
    have hF_last : F_face (Fin.last (k + 1)) = f_minus := by
      dsimp [F_face, Fin.last]
      exact dif_neg (by omega)
    have hF_mid : ∀ s : Fin (k + 2), 0 < s.val → ∀ hs : s.val < k + 1,
        F_face s = zhTetFinset (t_seq ⟨s.val - 1, by omega⟩) ∩ zhTetFinset (t_seq ⟨s.val, hs⟩) := by
      intro s hs0 hs1
      dsimp [F_face]
      rw [if_neg (by omega), dif_pos hs1]
    have hF_card3 : ∀ s : Fin (k + 2), (F_face s).card = 3 := by
      intro s
      have hs_lt : s.val < k + 2 := s.isLt
      by_cases hs0 : s.val = 0
      · have : s = 0 := Fin.ext hs0
        rw [this, hF_0]; exact hf_plus.1
      · by_cases hs1 : s.val < k + 1
        · rw [hF_mid s (Nat.pos_of_ne_zero hs0) hs1]
          have hadj := htseq_adj (s.val - 1) (by omega)
          have hidx : (⟨s.val - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨s.val, hs1⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at hadj
          exact hadj.2.2
        · have : s = Fin.last (k + 1) := Fin.ext (by dsimp [Fin.last]; omega)
          rw [this, hF_last]; exact hf_minus.1
    have hF_int_nbdry : ∀ s : Fin (k + 2), 0 < s.val → s.val < k + 1 → ¬ M.isBdryFace (F_face s) := by
      intro s hs0 hs1
      rw [hF_mid s hs0 hs1]
      have hne : t_seq ⟨s.val - 1, by omega⟩ ≠ t_seq ⟨s.val, hs1⟩ :=
        fun h => by have := Fin.mk.inj (hInj_tseq h); omega
      exact (hTwoTetUnique _ _ _ (by rw [← hF_mid s hs0 hs1]; exact hF_card3 s)
        (htseq_mem _) (htseq_mem _) hne Finset.inter_subset_left Finset.inter_subset_right).1
    have hF_sub_cast : ∀ r : Fin (k + 1), F_face r.castSucc ⊆ zhTetFinset (t_seq r) := by
      intro r
      by_cases hr0 : r.val = 0
      · have hrc : r.castSucc = 0 := Fin.ext hr0
        have hr_eq : r = 0 := Fin.ext hr0
        rw [hrc, hr_eq, hF_0, htseq_0]; exact hf_plus_sub
      · rw [hF_mid r.castSucc (Nat.pos_of_ne_zero hr0) r.isLt]
        exact Finset.inter_subset_right
    have hF_sub_succ : ∀ r : Fin (k + 1), F_face r.succ ⊆ zhTetFinset (t_seq r) := by
      intro r
      have hr_lt : r.val < k + 1 := r.isLt
      by_cases hrk : r.val < k
      · rw [hF_mid r.succ (Nat.succ_pos _) (Nat.succ_lt_succ hrk)]
        exact Finset.inter_subset_left
      · have hr_eq : r = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; omega)
        have hrs : r.succ = Fin.last (k + 1) := Fin.ext (by dsimp [Fin.last]; omega)
        rw [hrs, hr_eq, hF_last, htseq_k]; exact hf_minus_sub
    have hF_ne : ∀ r : Fin (k + 1), F_face r.castSucc ≠ F_face r.succ := by
      intro r hEq
      have hr_lt : r.val < k + 1 := r.isLt
      by_cases hr0 : r.val = 0
      · have hrc : r.castSucc = 0 := Fin.ext hr0
        rw [hrc, hF_0] at hEq
        exact hF_int_nbdry r.succ (Nat.succ_pos _) (by dsimp; omega) (hEq ▸ hf_plus)
      · by_cases hrk : r.val = k
        · have hrs : r.succ = Fin.last (k + 1) := Fin.ext (by dsimp [Fin.last]; omega)
          rw [hrs, hF_last] at hEq
          exact hF_int_nbdry r.castSucc (Nat.pos_of_ne_zero hr0) r.isLt (hEq.symm ▸ hf_minus)
        · have hr_lt_k : r.val < k := by omega
          let r_prev : Fin (k + 1) := ⟨r.val - 1, by omega⟩
          let r_next : Fin (k + 1) := ⟨r.val + 1, by omega⟩
          have hsub_prev : F_face r.castSucc ⊆ zhTetFinset (t_seq r_prev) := by
            rw [hF_mid r.castSucc (Nat.pos_of_ne_zero hr0) r.isLt]
            exact Finset.inter_subset_left
          have hsub_next : F_face r.succ ⊆ zhTetFinset (t_seq r_next) := by
            rw [hF_mid r.succ (Nat.succ_pos _) (Nat.succ_lt_succ hr_lt_k)]
            exact Finset.inter_subset_right
          rw [hEq] at hsub_prev
          have hne_prev : t_seq r_prev ≠ t_seq r :=
            fun h => by have := Fin.mk.inj (hInj_tseq h); omega
          have htwo := (hTwoTetUnique (F_face r.succ) (t_seq r_prev) (t_seq r)
            (hF_card3 r.succ) (htseq_mem _) (htseq_mem _) hne_prev hsub_prev (hF_sub_succ r)).2
            (t_seq r_next) (htseq_mem _) hsub_next
          rcases htwo with h1 | h2
          · have := Fin.mk.inj (hInj_tseq h1); omega
          · have := Fin.mk.inj (hInj_tseq h2); omega
    have hPivVerts : ∀ r : Fin (k + 1),
        ∃ c d : Fin M.n,
          c ∈ F_face r.castSucc ∧ c ∉ F_face r.succ ∧
          d ∈ F_face r.succ ∧ d ∉ F_face r.castSucc ∧
          zhTetFinset (t_seq r) = insert d (F_face r.castSucc) ∧
          F_face r.succ = insert d ((F_face r.castSucc).erase c) := by
      intro r
      let E := F_face r.castSucc
      let X := F_face r.succ
      let T := zhTetFinset (t_seq r)
      have hE3 : E.card = 3 := hF_card3 r.castSucc
      have hX3 : X.card = 3 := hF_card3 r.succ
      have hT4 : T.card = 4 := hCard4 (t_seq r) (htseq_mem r)
      have hET : E ⊆ T := hF_sub_cast r
      have hXT : X ⊆ T := hF_sub_succ r
      have hEX_ne : E ≠ X := hF_ne r
      have hEdiffX_ne : (E \ X).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hempty
        have hsub : E ⊆ X := Finset.sdiff_eq_empty_iff_subset.mp hempty
        exact hEX_ne (Finset.eq_of_subset_of_card_le hsub (by omega))
      have hXdiffE_ne : (X \ E).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hempty
        have hsub : X ⊆ E := Finset.sdiff_eq_empty_iff_subset.mp hempty
        exact hEX_ne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      obtain ⟨c, hc_mem⟩ := hEdiffX_ne
      obtain ⟨d, hd_mem⟩ := hXdiffE_ne
      rcases Finset.mem_sdiff.mp hc_mem with ⟨hcE, hcnX⟩
      rcases Finset.mem_sdiff.mp hd_mem with ⟨hdX, hdnE⟩
      have hT_eq : T = insert d E := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · exact Finset.insert_subset (hXT hdX) hET
        · rw [Finset.card_insert_of_notMem hdnE, hE3, hT4]
      have hX_eq : X = insert d (E.erase c) := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · refine Finset.insert_subset hdX (fun u hu => ?_)
          rcases Finset.mem_erase.mp hu with ⟨huc, huE⟩
          have huT : u ∈ insert d E := Finset.mem_insert_of_mem huE
          rw [← hT_eq] at huT
          have hT_eqX : T = insert c X := by
            refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
            · exact Finset.insert_subset (hET hcE) hXT
            · rw [Finset.card_insert_of_notMem hcnX, hX3, hT4]
          rw [hT_eqX] at huT
          rcases Finset.mem_insert.mp huT with rfl | huX
          · exact False.elim (huc rfl)
          · exact huX
        · have hdn_er : d ∉ E.erase c := fun h => hdnE (Finset.erase_subset c E h)
          rw [Finset.card_insert_of_notMem hdn_er, Finset.card_erase_of_mem hcE, hE3, hX3]
      exact ⟨c, d, hcE, hcnX, hdX, hdnE, hT_eq, hX_eq⟩
    obtain ⟨c_seq, d_seq, hc_spec⟩ : ∃ (c_seq d_seq : Fin (k + 1) → Fin M.n),
        ∀ r : Fin (k + 1),
          c_seq r ∈ F_face r.castSucc ∧ c_seq r ∉ F_face r.succ ∧
          d_seq r ∈ F_face r.succ ∧ d_seq r ∉ F_face r.castSucc ∧
          zhTetFinset (t_seq r) = insert (d_seq r) (F_face r.castSucc) ∧
          F_face r.succ = insert (d_seq r) ((F_face r.castSucc).erase (c_seq r)) :=
      ⟨fun r => Classical.choose (hPivVerts r),
       fun r => Classical.choose (Classical.choose_spec (hPivVerts r)),
       fun r => Classical.choose_spec (Classical.choose_spec (hPivVerts r))⟩
    let q_nat : ℕ → Fin 3 → Fin M.n := fun s =>
      Nat.rec v_plus
        (fun m prev =>
          if hm : m < k + 1 then
            fun i => if prev i = c_seq ⟨m, hm⟩ then d_seq ⟨m, hm⟩ else prev i
          else prev) s
    have hq_spec : ∀ (s : ℕ) (hs : s < k + 2),
        Function.Injective (q_nat s) ∧ Finset.univ.image (q_nat s) = F_face ⟨s, hs⟩ := by
      intro s
      induction s with
      | zero =>
        intro hs
        have h0 : (⟨0, hs⟩ : Fin (k + 2)) = 0 := rfl
        rw [h0, hF_0]
        exact ⟨hInj_vp, hImg_vp⟩
      | succ m ih =>
        intro hs
        have hm_lt : m < k + 1 := by omega
        obtain ⟨hInj_m, hImg_m⟩ := ih (by omega)
        let r : Fin (k + 1) := ⟨m, hm_lt⟩
        have hr_cast : (⟨m, by omega⟩ : Fin (k + 2)) = r.castSucc := rfl
        have hr_succ : (⟨m + 1, hs⟩ : Fin (k + 2)) = r.succ := rfl
        rw [hr_cast] at hImg_m
        rw [hr_succ]
        have hcs := hc_spec r
        let f_next : Fin 3 → Fin M.n :=
          fun i : Fin 3 => @ite (Fin M.n) (q_nat m i = c_seq r) (instDecidableEqFin M.n _ _) (d_seq r) (q_nat m i)
        have hq_step : q_nat (m + 1) = f_next := by
          funext i
          dsimp only [q_nat, f_next]
          rw [dif_pos hm_lt]
        rw [hq_step]
        have hInj_next : Function.Injective f_next := by
          intro i₁ i₂ hEq
          dsimp only [f_next] at hEq
          rcases Classical.em (q_nat m i₁ = c_seq r) with h1 | h1
          · rcases Classical.em (q_nat m i₂ = c_seq r) with h2 | h2
            · exact hInj_m (Eq.trans h1 h2.symm)
            · rw [if_pos h1, if_neg h2] at hEq
              exfalso
              have hmem : q_nat m i₂ ∈ F_face r.castSucc := by
                rw [← hImg_m]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i₂)
              exact hcs.2.2.2.1 (hEq ▸ hmem)
          · rcases Classical.em (q_nat m i₂ = c_seq r) with h2 | h2
            · rw [if_neg h1, if_pos h2] at hEq
              exfalso
              have hmem : q_nat m i₁ ∈ F_face r.castSucc := by
                rw [← hImg_m]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i₁)
              exact hcs.2.2.2.1 (hEq.symm ▸ hmem)
            · rw [if_neg h1, if_neg h2] at hEq
              exact hInj_m hEq
        refine ⟨hInj_next, ?_⟩
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · rintro v hv
          rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
          dsimp only [f_next]
          rcases Classical.em (q_nat m i = c_seq r) with hi | hi
          · rw [if_pos hi]; exact hcs.2.2.1
          · rw [if_neg hi]
            rw [hcs.2.2.2.2.2]
            refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hi, ?_⟩)
            rw [← hImg_m]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        · rw [Finset.card_image_of_injective _ hInj_next, hF_card3 r.succ]
          simp
    obtain ⟨hInj_qend, hImg_qend⟩ := hq_spec (k + 1) (Nat.lt_succ_self (k + 1))
    have hlast_eq : (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) = Fin.last (k + 1) := rfl
    rw [hlast_eq, hF_last] at hImg_qend
    have hvm0_mem : v_minus 0 ∈ Finset.univ.image (q_nat (k + 1)) := by
      rw [hImg_qend, ← hImg_vm]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
    obtain ⟨m_rot, _, hm_rot_eq⟩ := Finset.mem_image.mp hvm0_mem
    have hRot_bij : ∀ m : Fin 3, Function.Injective (zhwtpRot3 m) ∧
        Finset.univ.image (zhwtpRot3 m) = Finset.univ := by
      intro m
      constructor
      · intro i₁ i₂ h; fin_cases m <;> fin_cases i₁ <;> fin_cases i₂ <;> simp [zhwtpRot3] at h ⊢
      · fin_cases m <;> decide
    let p_ord : Fin (k + 2) → Fin 3 → Fin M.n :=
      fun s i => q_nat s.val (zhwtpRot3 m_rot i)
    have hp_inj : ∀ s : Fin (k + 2), Function.Injective (p_ord s) :=
      fun s => (hq_spec s.val s.isLt).1.comp (hRot_bij m_rot).1
    have hp_img : ∀ s : Fin (k + 2), Finset.univ.image (p_ord s) = F_face s := by
      intro s
      have hcomp : Finset.univ.image (p_ord s) =
          (Finset.univ.image (zhwtpRot3 m_rot)).image (q_nat s.val) := by
        ext v; simp [p_ord]
      rw [hcomp, (hRot_bij m_rot).2, (hq_spec s.val s.isLt).2]
    have hp_end0 : p_ord (Fin.last (k + 1)) 0 = v_minus 0 := by
      dsimp [p_ord]
      have h0 : zhwtpRot3 m_rot 0 = m_rot := by fin_cases m_rot <;> decide
      rw [h0]; exact hm_rot_eq
    let b_flip : Bool := @decide (p_ord (Fin.last (k + 1)) 1 = v_minus 2) (instDecidableEqFin M.n _ _)
    have hFin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by intro x; fin_cases x <;> simp
    have hp_end12 :
        p_ord (Fin.last (k + 1)) 1 = v_minus (if b_flip then 2 else 1) ∧
        p_ord (Fin.last (k + 1)) 2 = v_minus (if b_flip then 1 else 2) := by
      have hImg_pend : Finset.univ.image (p_ord (Fin.last (k + 1))) = Finset.univ.image v_minus := by
        rw [hp_img (Fin.last (k + 1)), hF_last, hImg_vm]
      have hpend_in : ∀ i : Fin 3, ∃ j : Fin 3, p_ord (Fin.last (k + 1)) i = v_minus j := by
        intro i
        have hi : p_ord (Fin.last (k + 1)) i ∈ Finset.univ.image v_minus := by
          rw [← hImg_pend]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        rcases Finset.mem_image.mp hi with ⟨j, _, hj⟩
        exact ⟨j, hj.symm⟩
      obtain ⟨j₁, hj₁⟩ := hpend_in 1
      obtain ⟨j₂, hj₂⟩ := hpend_in 2
      have h1_ne_0 : p_ord (Fin.last (k + 1)) 1 ≠ p_ord (Fin.last (k + 1)) 0 :=
        fun h => by have := hp_inj (Fin.last (k + 1)) h; omega
      have h2_ne_0 : p_ord (Fin.last (k + 1)) 2 ≠ p_ord (Fin.last (k + 1)) 0 :=
        fun h => by have := hp_inj (Fin.last (k + 1)) h; omega
      have h2_ne_1 : p_ord (Fin.last (k + 1)) 2 ≠ p_ord (Fin.last (k + 1)) 1 :=
        fun h => by have := hp_inj (Fin.last (k + 1)) h; omega
      have hj₁_ne0 : j₁ ≠ 0 := fun h => h1_ne_0 (by rw [hj₁, h, hp_end0])
      have hj₂_ne0 : j₂ ≠ 0 := fun h => h2_ne_0 (by rw [hj₂, h, hp_end0])
      have hj₂_ne_j₁ : j₂ ≠ j₁ := fun h => h2_ne_1 (by rw [hj₂, h, hj₁])
      rcases hFin3 j₁ with rfl | rfl | rfl <;> rcases hFin3 j₂ with rfl | rfl | rfl
      · exact False.elim (hj₁_ne0 rfl)
      · exact False.elim (hj₁_ne0 rfl)
      · exact False.elim (hj₁_ne0 rfl)
      · exact False.elim (hj₂_ne0 rfl)
      · exact False.elim (hj₂_ne_j₁ rfl)
      · have h12 : p_ord (Fin.last (k + 1)) 1 ≠ v_minus 2 := by
          rw [hj₁]; intro h; exact absurd (hInj_vm h) (by decide)
        have hb : b_flip = false := @decide_eq_false _ (instDecidableEqFin M.n _ _) h12
        rw [hb]; exact ⟨hj₁, hj₂⟩
      · exact False.elim (hj₂_ne0 rfl)
      · have hb : b_flip = true := @decide_eq_true _ (instDecidableEqFin M.n _ _) hj₁
        rw [hb]; exact ⟨hj₁, hj₂⟩
      · exact False.elim (hj₂_ne_j₁ rfl)
    have hex_jpiv : ∀ r : Fin (k + 1), ∃ j : Fin 3, p_ord r.castSucc j = c_seq r := by
      intro r
      have hc_in : c_seq r ∈ Finset.univ.image (p_ord r.castSucc) := by
        rw [hp_img r.castSucc]; exact (hc_spec r).1
      rcases Finset.mem_image.mp hc_in with ⟨j, _, hj⟩
      exact ⟨j, hj⟩
    let j_piv : Fin (k + 1) → Fin 3 := fun r => Classical.choose (hex_jpiv r)
    have hjpiv_eq : ∀ r : Fin (k + 1), p_ord r.castSucc (j_piv r) = c_seq r :=
      fun r => Classical.choose_spec (hex_jpiv r)
    have hp_step : ∀ (r : Fin (k + 1)) (i : Fin 3),
        p_ord r.succ i = if i = j_piv r then d_seq r else p_ord r.castSucc i := by
      intro r i
      have hstep : p_ord r.succ i =
          @ite (Fin M.n) (p_ord r.castSucc i = c_seq r) (instDecidableEqFin M.n _ _)
            (d_seq r) (p_ord r.castSucc i) := by
        dsimp [p_ord, q_nat]
        exact congrFun (dif_pos r.isLt) (zhwtpRot3 m_rot i)
      rw [hstep]
      by_cases hij : i = j_piv r
      · rw [if_pos hij, if_pos (hij ▸ hjpiv_eq r)]
      · have hne : p_ord r.castSucc i ≠ c_seq r := by
          rw [← hjpiv_eq r]; exact fun h => hij (hp_inj r.castSucc h)
        rw [if_neg hij, if_neg hne]
    refine ⟨k, b_flip, m_rot, t_seq, p_ord, j_piv,
      hk1, hInj_tseq, htseq_mem, hp_inj,
      fun i => rfl,
      by rw [hp_img 0, hF_0],
      hp_end0, hp_end12.1, hp_end12.2,
      by rw [hp_img (Fin.last (k + 1)), hF_last],
      ?_, ?_, ?_⟩
    · intro r
      have hps_piv : p_ord r.succ (j_piv r) = d_seq r := by rw [hp_step, if_pos rfl]
      refine ⟨?_, ?_, ?_⟩
      · rw [hps_piv, hp_img r.castSucc]; exact (hc_spec r).2.2.2.1
      · intro i hij; rw [hp_step, if_neg hij]
      · rw [hps_piv, hp_img r.castSucc]; exact (hc_spec r).2.2.2.2.1
    · intro s hs0 hs1
      rw [hp_img s]
      exact hF_int_nbdry s hs0 hs1
    · intro a w t ht hw_a hw_sh hw_cd hw_t
      have hc_or_d : 0 < w (p_ord a.castSucc (j_piv a)) ∨ 0 < w (p_ord a.succ (j_piv a)) := by
        by_cases hc : 0 < w (p_ord a.castSucc (j_piv a))
        · exact Or.inl hc
        · exact Or.inr (by linarith)
      rcases hc_or_d with hc_pos | hd_pos
      · have hFa_sub : F_face a.castSucc ⊆ zhTetFinset t := by
          rw [← hp_img a.castSucc]
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
          have hw_pos : 0 < w (p_ord a.castSucc i) := by
            by_cases hij : i = j_piv a
            · rwa [hij]
            · exact hw_sh i hij
          exact Classical.byContradiction fun hvt => by linarith [hw_t.2.2 _ hvt]
        by_cases ha0 : a.val = 0
        · have hac : a.castSucc = 0 := Fin.ext ha0
          have ha_eq : a = 0 := Fin.ext ha0
          rw [hac, hF_0] at hFa_sub
          exact Or.inl ((ht_plus_uniq t ht hFa_sub).trans (htseq_0.symm.trans (by rw [ha_eq])))
        · have ha_pos : 0 < a.val := Nat.pos_of_ne_zero ha0
          let a_prev : Fin (k + 1) := ⟨a.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩
          have hsub_prev : F_face a.castSucc ⊆ zhTetFinset (t_seq a_prev) := by
            rw [hF_mid a.castSucc ha_pos a.isLt]
            exact Finset.inter_subset_left
          have hne_prev : t_seq a_prev ≠ t_seq a :=
            fun h => by have hv := congrArg Fin.val (hInj_tseq h); dsimp [a_prev] at hv; omega
          have hdn_prev : d_seq a ∉ zhTetFinset (t_seq a_prev) := by
            intro hd_in
            have hd_inter : d_seq a ∈ F_face a.castSucc := by
              rw [hF_mid a.castSucc ha_pos a.isLt]
              exact Finset.mem_inter.mpr ⟨hd_in, (hF_sub_succ a) (hc_spec a).2.2.1⟩
            exact (hc_spec a).2.2.2.1 hd_inter
          rcases (hTwoTetUnique (F_face a.castSucc) (t_seq a_prev) (t_seq a)
            (hF_card3 a.castSucc) (htseq_mem _) (htseq_mem _) hne_prev
            hsub_prev (hF_sub_cast a)).2 t ht hFa_sub with ht_prev | ht_cur
          · refine Or.inr (Or.inl ⟨a_prev, by dsimp [a_prev]; omega, ht_prev, ?_, ?_⟩)
            · have hd_eq : p_ord a.succ (j_piv a) = d_seq a := by rw [hp_step, if_pos rfl]
              rw [hd_eq]
              rw [ht_prev] at hw_t
              exact hw_t.2.2 (d_seq a) hdn_prev
            · refine ⟨hw_a.1, hw_a.2.1, fun v hv => ?_⟩
              rw [hp_img a.castSucc] at hv
              by_cases hvd : v = d_seq a
              · subst hvd
                rw [ht_prev] at hw_t
                exact hw_t.2.2 (d_seq a) hdn_prev
              · refine hw_a.2.2 v ?_
                rw [(hc_spec a).2.2.2.2.1]
                simp [hvd, hv]
          · exact Or.inl ht_cur
      · have hFa_succ_sub : F_face a.succ ⊆ zhTetFinset t := by
          rw [← hp_img a.succ]
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
          have hw_pos : 0 < w (p_ord a.succ i) := by
            by_cases hij : i = j_piv a
            · rwa [hij]
            · rw [hp_step, if_neg hij]; exact hw_sh i hij
          exact Classical.byContradiction fun hvt => by linarith [hw_t.2.2 _ hvt]
        have ha_lt : a.val < k + 1 := a.isLt
        by_cases hak : a.val < k
        · let a_next : Fin (k + 1) := ⟨a.val + 1, Nat.succ_lt_succ hak⟩
          have hsub_next : F_face a.succ ⊆ zhTetFinset (t_seq a_next) := by
            rw [hF_mid a.succ (Nat.succ_pos _) (Nat.succ_lt_succ hak)]
            exact Finset.inter_subset_right
          have hne_next : t_seq a ≠ t_seq a_next :=
            fun h => by have hv := congrArg Fin.val (hInj_tseq h); dsimp [a_next] at hv; omega
          rcases (hTwoTetUnique (F_face a.succ) (t_seq a) (t_seq a_next)
            (hF_card3 a.succ) (htseq_mem _) (htseq_mem _) hne_next
            (hF_sub_succ a) hsub_next).2 t ht hFa_succ_sub with ht_cur | ht_next
          · exact Or.inl ht_cur
          · have hcn_next : c_seq a ∉ zhTetFinset (t_seq a_next) := by
              intro hc_in
              have hc_inter : c_seq a ∈ F_face a.succ := by
                rw [hF_mid a.succ (Nat.succ_pos _) (Nat.succ_lt_succ hak)]
                exact Finset.mem_inter.mpr ⟨(hF_sub_cast a) (hc_spec a).1, hc_in⟩
              exact (hc_spec a).2.1 hc_inter
            have hwc0 : w (c_seq a) = 0 := by
              rw [ht_next] at hw_t
              exact hw_t.2.2 (c_seq a) hcn_next
            refine Or.inr (Or.inr ⟨a_next, rfl, ht_next, ?_, ?_⟩)
            · rwa [hjpiv_eq a]
            · refine ⟨hw_a.1, hw_a.2.1, fun v hv => ?_⟩
              rw [hp_img a.succ, (hc_spec a).2.2.2.2.2] at hv
              by_cases hvc : v = c_seq a
              · subst hvc; exact hwc0
              · refine hw_a.2.2 v ?_
                rw [(hc_spec a).2.2.2.2.1]
                intro hv_ins
                apply hv
                rcases Finset.mem_insert.mp hv_ins with rfl | hv_E
                · exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvc, hv_E⟩)
        · have ha_eq : a = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; omega)
          have has : a.succ = Fin.last (k + 1) := Fin.ext (by dsimp [Fin.last]; omega)
          rw [has, hF_last] at hFa_succ_sub
          exact Or.inl ((ht_minus_uniq t ht hFa_succ_sub).trans (htseq_k.symm.trans (by rw [ha_eq])))
  have hPart3 : ∀ (n : ℕ) (v_plus : Fin 3 → Fin n) (m_rot j_0 : Fin 3) (d_0 : Fin n),
      Function.Injective v_plus →
      d_0 ∉ Finset.univ.image v_plus →
      zhwtpTet0TwistBendSpec n v_plus m_rot j_0 d_0
        (zhwtpTet0Fwd v_plus m_rot j_0 d_0)
        (zhwtpTet0Inv v_plus m_rot j_0 d_0) := by
    intro n v_plus m_rot j_0 d_0 hInj_vp hd0_not
    dsimp only [zhwtpTet0TwistBendSpec]
    let p_0 : Fin 3 → Fin n := fun i => v_plus (zhwtpRot3 m_rot i)
    let p_1 : Fin 3 → Fin n := fun i => if i = j_0 then d_0 else p_0 i
    let c_0 : Fin n := p_0 j_0
    let tet0Set : Finset (Fin n) := insert d_0 (Finset.univ.image p_0)
    let K_0 : Set (Fin n → ℝ) :=
      {w ∈ zhSimplexCarrier n tet0Set |
        (∀ i : Fin 3, i ≠ j_0 → (1 / 16 : ℝ) ≤ w (p_0 i)) ∧
        (1 / 16 : ℝ) ≤ w c_0 + w d_0}
    let D_0 : Set R3 :=
      {u : R3 | -(1 / 12 : ℝ) ≤ u 0 ∧ -(1 / 12 : ℝ) ≤ u 1 ∧
        u 0 + u 1 ≤ 13 / 12 ∧ 0 ≤ u 2 ∧ u 2 ≤ 2}
    let Φ_0 := zhwtpTet0Fwd v_plus m_rot j_0 d_0
    let Ψ_0 := zhwtpTet0Inv v_plus m_rot j_0 d_0
    classical
    have hFin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by
      intro x; fin_cases x <;> simp
    have hCont_coord : ∀ i : Fin 3, Continuous (fun u : R3 => u i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hCont_mkR3 : ∀ {X : Type} [TopologicalSpace X] {f g h : X → ℝ},
        Continuous f → Continuous g → Continuous h →
        Continuous (fun x => BraidClosure.mkR3 (f x) (g x) (h x)) := by
      intro X _ f g h hf hg hh
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      rcases hFin3 i with rfl | rfl | rfl <;> [exact hf; exact hg; exact hh]
    have hCont_mu : ∀ i : Fin 3, Continuous (fun u : R3 => zhwtpWideMu u i) := by
      intro i
      rcases hFin3 i with rfl | rfl | rfl <;> dsimp [zhwtpWideMu]
      · exact continuous_const.sub (((hCont_coord 0).add (hCont_coord 1)).div_const 2)
      · exact continuous_const.add ((hCont_coord 0).div_const 2)
      · exact continuous_const.add ((hCont_coord 1).div_const 2)
    have hRot_cube : ∀ i : Fin 3, zhwtpRot3 m_rot (zhwtpRot3 m_rot (zhwtpRot3 m_rot i)) = i := by
      intro i; fin_cases m_rot <;> fin_cases i <;> decide
    have hRot_inj : Function.Injective (zhwtpRot3 m_rot) := by
      intro i₁ i₂ hEq
      rw [← hRot_cube i₁, ← hRot_cube i₂, hEq]
    have hInj_p0 : Function.Injective p_0 := hInj_vp.comp hRot_inj
    have hd0_ne_p0 : ∀ i : Fin 3, d_0 ≠ p_0 i := by
      intro i hEq
      exact hd0_not (Finset.mem_image.mpr ⟨zhwtpRot3 m_rot i, Finset.mem_univ _, hEq.symm⟩)
    have hP0_eval : ∀ (a0 a1 a2 ad : ℝ) (i : Fin 3),
        (((a0 • Pi.single (p_0 0) (1 : ℝ) + a1 • Pi.single (p_0 1) (1 : ℝ) +
          a2 • Pi.single (p_0 2) (1 : ℝ) + ad • Pi.single d_0 (1 : ℝ)) : Fin n → ℝ) (p_0 i)) =
          if i = 0 then a0 else if i = 1 then a1 else a2 := by
      intro a0 a1 a2 ad i
      have h01 : p_0 0 ≠ p_0 1 := fun h => by have := hInj_p0 h; omega
      have h02 : p_0 0 ≠ p_0 2 := fun h => by have := hInj_p0 h; omega
      have h12 : p_0 1 ≠ p_0 2 := fun h => by have := hInj_p0 h; omega
      have hd0 := (hd0_ne_p0 0).symm
      have hd1 := (hd0_ne_p0 1).symm
      have hd2 := (hd0_ne_p0 2).symm
      rcases hFin3 i with rfl | rfl | rfl
      · simp [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01,
          Pi.single_eq_of_ne h02, Pi.single_eq_of_ne hd0]
      · simp [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01.symm,
          Pi.single_eq_of_ne h12, Pi.single_eq_of_ne hd1]
      · simp [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne h02.symm,
          Pi.single_eq_of_ne h12.symm, Pi.single_eq_of_ne hd2]
    have hD0_eval : ∀ (a0 a1 a2 ad : ℝ),
        (((a0 • Pi.single (p_0 0) (1 : ℝ) + a1 • Pi.single (p_0 1) (1 : ℝ) +
          a2 • Pi.single (p_0 2) (1 : ℝ) + ad • Pi.single d_0 (1 : ℝ)) : Fin n → ℝ) d_0) = ad := by
      intro a0 a1 a2 ad
      simp [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne (hd0_ne_p0 0),
        Pi.single_eq_of_ne (hd0_ne_p0 1), Pi.single_eq_of_ne (hd0_ne_p0 2)]
    have hFwd_p0 : ∀ (u : R3) (i : Fin 3), Φ_0 u (p_0 i) = zhwtpTet0WeightP m_rot j_0 u i := by
      intro u i
      have h := hP0_eval (zhwtpTet0WeightP m_rot j_0 u 0) (zhwtpTet0WeightP m_rot j_0 u 1)
        (zhwtpTet0WeightP m_rot j_0 u 2) (zhwtpTet0WeightD j_0 u) i
      rcases hFin3 i with rfl | rfl | rfl <;> simpa [Φ_0, zhwtpTet0Fwd, p_0] using h
    have hFwd_d0 : ∀ u : R3, Φ_0 u d_0 = zhwtpTet0WeightD j_0 u := by
      intro u
      simpa [Φ_0, zhwtpTet0Fwd, p_0] using
        hD0_eval (zhwtpTet0WeightP m_rot j_0 u 0) (zhwtpTet0WeightP m_rot j_0 u 1)
          (zhwtpTet0WeightP m_rot j_0 u 2) (zhwtpTet0WeightD j_0 u)
    have hFwd_out : ∀ (u : R3) (v : Fin n), v ∉ tet0Set → Φ_0 u v = 0 := by
      intro u v hv
      have hvd : v ≠ d_0 := fun h => hv (h ▸ Finset.mem_insert_self _ _)
      have hvp : ∀ i : Fin 3, v ≠ v_plus (zhwtpRot3 m_rot i) := fun i h =>
        hv (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩))
      dsimp [Φ_0, zhwtpTet0Fwd]
      simp [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (hvp 0), Pi.single_eq_of_ne (hvp 1),
        Pi.single_eq_of_ne (hvp 2), Pi.single_eq_of_ne hvd]
    have hSum_single : ∀ v : Fin n, ∑ i : Fin n, Pi.single v (1 : ℝ) i = 1 := by
      intro v; simp [Pi.single_apply]
    have hTet0_decomp : ∀ w : Fin n → ℝ, (∀ v ∉ tet0Set, w v = 0) →
        w = w (p_0 0) • Pi.single (p_0 0) 1 + w (p_0 1) • Pi.single (p_0 1) 1 +
            w (p_0 2) • Pi.single (p_0 2) 1 + w d_0 • Pi.single d_0 1 ∧
        ∑ v : Fin n, w v = w (p_0 0) + w (p_0 1) + w (p_0 2) + w d_0 := by
      intro w hw_out
      have hEq : w = w (p_0 0) • Pi.single (p_0 0) 1 + w (p_0 1) • Pi.single (p_0 1) 1 +
          w (p_0 2) • Pi.single (p_0 2) 1 + w d_0 • Pi.single d_0 1 := by
        funext v
        by_cases hvd : v = d_0
        · subst hvd; exact (hD0_eval _ _ _ _).symm
        · by_cases hvp : ∃ i : Fin 3, v = p_0 i
          · rcases hvp with ⟨i, rfl⟩
            have h := hP0_eval (w (p_0 0)) (w (p_0 1)) (w (p_0 2)) (w d_0) i
            rcases hFin3 i with rfl | rfl | rfl <;> exact h.symm
          · push_neg at hvp
            have hv_not : v ∉ tet0Set := by
              intro hmem
              rcases Finset.mem_insert.mp hmem with h1 | h2
              · exact hvd h1
              · rcases Finset.mem_image.mp h2 with ⟨i, _, hi⟩
                exact hvp i hi.symm
            rw [hw_out v hv_not]
            simp [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (hvp 0),
              Pi.single_eq_of_ne (hvp 1), Pi.single_eq_of_ne (hvp 2), Pi.single_eq_of_ne hvd]
      refine ⟨hEq, ?_⟩
      conv_lhs => rw [hEq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        hSum_single, mul_one]
    have hMu_sum : ∀ u : R3, zhwtpWideMu u 0 + zhwtpWideMu u 1 + zhwtpWideMu u 2 = 1 := by
      intro u; dsimp [zhwtpWideMu]; ring
    have hMu_rot_sum : ∀ u : R3,
        zhwtpWideMu u (zhwtpRot3 m_rot 0) + zhwtpWideMu u (zhwtpRot3 m_rot 1) +
        zhwtpWideMu u (zhwtpRot3 m_rot 2) = 1 := by
      intro u; rcases hFin3 m_rot with rfl | rfl | rfl <;> simp [zhwtpRot3, zhwtpWideMu] <;> ring
    have hMu_recover : ∀ (μ0 μ1 μ2 z : ℝ), μ0 + μ1 + μ2 = 1 →
        let u := BraidClosure.mkR3 (2 * (μ1 - 1 / 6)) (2 * (μ2 - 1 / 6)) z
        zhwtpWideMu u 0 = μ0 ∧ zhwtpWideMu u 1 = μ1 ∧ zhwtpWideMu u 2 = μ2 := by
      intro μ0 μ1 μ2 z hsum
      have h0 : 2 / 3 - (2 * (μ1 - 1 / 6) + 2 * (μ2 - 1 / 6)) / 2 = μ0 := by linarith
      have h1 : 1 / 6 + (2 * (μ1 - 1 / 6)) / 2 = μ1 := by ring
      have h2 : 1 / 6 + (2 * (μ2 - 1 / 6)) / 2 = μ2 := by ring
      exact ⟨h0, h1, h2⟩
    have hWeightP_ge1 : ∀ (u : R3) (i : Fin 3), 1 ≤ u 2 →
        zhwtpTet0WeightP m_rot j_0 u i =
          if i = j_0 then (1 - (u 2 - 1)) * (1 - (1 / 32 : ℝ)) * zhwtpWideMu u j_0
          else (1 - (1 - (u 2 - 1)) * (1 / 32 : ℝ)) * zhwtpWideMu u i := by
      intro u i hu2
      dsimp [zhwtpTet0WeightP]
      by_cases hle : u 2 ≤ 1
      · have heq : u 2 = 1 := le_antisymm hle hu2
        rw [if_pos hle, heq]
        by_cases hij : i = j_0
        · rw [hij, if_pos rfl]; ring
        · rw [if_neg hij]; ring
      · exact if_neg hle
    have hWeightD_ge1 : ∀ u : R3, 1 ≤ u 2 →
        zhwtpTet0WeightD j_0 u =
          (u 2 - 1) * zhwtpWideMu u j_0 + (1 - (u 2 - 1)) * (1 / 32 : ℝ) := by
      intro u hu2
      dsimp [zhwtpTet0WeightD]
      by_cases hle : u 2 ≤ 1
      · have heq : u 2 = 1 := le_antisymm hle hu2
        rw [if_pos hle, heq]; ring
      · exact if_neg hle
    have hCont_Φ0 : Continuous Φ_0 := by
      have hClosed_lo : IsClosed {u : R3 | u 2 ≤ 1} := isClosed_le (hCont_coord 2) continuous_const
      have hClosed_hi : IsClosed {u : R3 | 1 ≤ u 2} := isClosed_le continuous_const (hCont_coord 2)
      have hUnion_univ : ({u : R3 | u 2 ≤ 1} ∪ {u : R3 | 1 ≤ u 2} : Set R3) = Set.univ := by
        ext u; simp [le_total]
      have hCont_WP : ∀ i : Fin 3, Continuous (fun u : R3 => zhwtpTet0WeightP m_rot j_0 u i) := by
        intro i
        rw [← continuousOn_univ, ← hUnion_univ]
        let fA : R3 → ℝ := fun u =>
          (1 - (1 / 32 : ℝ) * u 2) *
            ((1 - u 2) * zhwtpWideMu u (zhwtpRot3 m_rot i) + u 2 * zhwtpWideMu u i)
        let fB : R3 → ℝ := fun u =>
          if i = j_0 then (1 - (u 2 - 1)) * (1 - (1 / 32 : ℝ)) * zhwtpWideMu u j_0
          else (1 - (1 - (u 2 - 1)) * (1 / 32 : ℝ)) * zhwtpWideMu u i
        have hCfA : Continuous fA := by
          dsimp [fA]
          exact (continuous_const.sub (continuous_const.mul (hCont_coord 2))).mul
            (((continuous_const.sub (hCont_coord 2)).mul (hCont_mu _)).add
              ((hCont_coord 2).mul (hCont_mu i)))
        have hCfB : Continuous fB := by
          dsimp [fB]
          by_cases hij : i = j_0
          · simp only [hij, ↓reduceIte]
            exact ((continuous_const.sub ((hCont_coord 2).sub continuous_const)).mul
              continuous_const).mul (hCont_mu j_0)
          · simp only [hij, ↓reduceIte]
            exact (continuous_const.sub
              ((continuous_const.sub ((hCont_coord 2).sub continuous_const)).mul continuous_const)).mul
              (hCont_mu i)
        have hEqA : Set.EqOn (fun u => zhwtpTet0WeightP m_rot j_0 u i) fA {u : R3 | u 2 ≤ 1} := by
          intro u hu; dsimp [zhwtpTet0WeightP]; exact if_pos hu
        have hEqB : Set.EqOn (fun u => zhwtpTet0WeightP m_rot j_0 u i) fB {u : R3 | 1 ≤ u 2} :=
          fun u hu => hWeightP_ge1 u i hu
        exact (hCfA.continuousOn.congr hEqA).union_of_isClosed
          (hCfB.continuousOn.congr hEqB) hClosed_lo hClosed_hi
      have hCont_WD : Continuous (zhwtpTet0WeightD j_0) := by
        rw [← continuousOn_univ, ← hUnion_univ]
        let gA : R3 → ℝ := fun u => (1 / 32 : ℝ) * u 2
        let gB : R3 → ℝ := fun u =>
          (u 2 - 1) * zhwtpWideMu u j_0 + (1 - (u 2 - 1)) * (1 / 32 : ℝ)
        have hCgA : Continuous gA := continuous_const.mul (hCont_coord 2)
        have hCgB : Continuous gB :=
          (((hCont_coord 2).sub continuous_const).mul (hCont_mu j_0)).add
            ((continuous_const.sub ((hCont_coord 2).sub continuous_const)).mul continuous_const)
        have hEqA : Set.EqOn (zhwtpTet0WeightD j_0) gA {u : R3 | u 2 ≤ 1} := by
          intro u hu; dsimp [zhwtpTet0WeightD]; exact if_pos hu
        have hEqB : Set.EqOn (zhwtpTet0WeightD j_0) gB {u : R3 | 1 ≤ u 2} :=
          fun u hu => hWeightD_ge1 u hu
        exact (hCgA.continuousOn.congr hEqA).union_of_isClosed
          (hCgB.continuousOn.congr hEqB) hClosed_lo hClosed_hi
      dsimp [Φ_0, zhwtpTet0Fwd]
      exact ((((hCont_WP 0).smul continuous_const).add
        ((hCont_WP 1).smul continuous_const)).add
        ((hCont_WP 2).smul continuous_const)).add
        (hCont_WD.smul continuous_const)
    have hDenom_pos : ∀ t : ℝ, 1 / 4 ≤ t ^ 3 + (1 - t) ^ 3 := by
      intro t
      have hsq : 0 ≤ (t - 1 / 2) ^ 2 := sq_nonneg _
      have hid : t ^ 3 + (1 - t) ^ 3 = 1 / 4 + 3 * (t - 1 / 2) ^ 2 := by ring
      linarith
    have hSeam_AB : ∀ w ∈ K_0, w d_0 = 1 / 32 →
        zhwtpTet0InvA v_plus m_rot d_0 w = zhwtpTet0InvB v_plus m_rot j_0 d_0 w := by
      intro w ⟨hw_simp, _, hw_cd⟩ hwd
      have hwc_ge : (1 / 32 : ℝ) ≤ w c_0 := by linarith
      let ε : ℝ := 1 / 32
      let A : ℝ := w c_0 / (1 - ε)
      have hA_eq : A = (32 / 31 : ℝ) * w c_0 := by dsimp [A, ε]; ring
      have hA_sub_pos : 0 ≤ A - ε := by rw [hA_eq]; dsimp [ε]; linarith
      have hA_pos : 0 < A := by rw [hA_eq]; linarith
      have hdisc_eq : (w d_0 + A) ^ 2 - 4 * ε * A = (A - ε) ^ 2 := by
        rw [hwd]; dsimp [ε]; ring
      have hsqrt_eq : Real.sqrt ((w d_0 + A) ^ 2 - 4 * ε * A) = A - ε := by
        rw [hdisc_eq, Real.sqrt_sq hA_sub_pos]
      have hlam_eq : ((w d_0 + A) + Real.sqrt ((w d_0 + A) ^ 2 - 4 * ε * A)) / 2 = A := by
        rw [hsqrt_eq, hwd]; dsimp [ε]; ring
      have htA_eq : w d_0 / (1 / 32 : ℝ) = 1 := by rw [hwd]; norm_num
      dsimp [zhwtpTet0InvA, zhwtpTet0InvB]
      have hμ_eq : ∀ i : Fin 3,
          ((w d_0 / (1 / 32 : ℝ)) ^ 2 * (w (p_0 i) / (1 - w d_0)) -
            (w d_0 / (1 / 32 : ℝ)) * (1 - w d_0 / (1 / 32 : ℝ)) *
              (w (p_0 (zhwtpRot3 m_rot i)) / (1 - w d_0)) +
            (1 - w d_0 / (1 / 32 : ℝ)) ^ 2 *
              (w (p_0 (zhwtpRot3 m_rot (zhwtpRot3 m_rot i))) / (1 - w d_0))) /
            ((w d_0 / (1 / 32 : ℝ)) ^ 3 + (1 - w d_0 / (1 / 32 : ℝ)) ^ 3) =
          (if i = j_0 then
            ((w d_0 + A) + Real.sqrt ((w d_0 + A) ^ 2 - 4 * ε * A)) / 2
           else
            w (p_0 i) /
              (1 - ε * (1 - (1 - A /
                (((w d_0 + A) + Real.sqrt ((w d_0 + A) ^ 2 - 4 * ε * A)) / 2))))) := by
        intro i
        rw [hlam_eq, div_self (ne_of_gt hA_pos), htA_eq, hwd]
        by_cases hij : i = j_0
        · rw [hij, if_pos rfl]
          dsimp [A, ε, c_0]
          ring
        · rw [if_neg hij]
          dsimp [ε]
          ring
      ext k
      rcases hFin3 k with rfl | rfl | rfl
      · change 2 * (_ - 1 / 6) = 2 * (_ - 1 / 6); rw [hμ_eq 1]
      · change 2 * (_ - 1 / 6) = 2 * (_ - 1 / 6); rw [hμ_eq 2]
      · change w d_0 / (1 / 32 : ℝ) =
          1 + (1 - A / ((w d_0 + A + Real.sqrt ((w d_0 + A) ^ 2 - 4 * ε * A)) / 2))
        rw [htA_eq, hlam_eq, div_self (ne_of_gt hA_pos)]; ring
    have hStageB_props : ∀ w ∈ K_0, (1 / 32 : ℝ) ≤ w d_0 →
        let ε : ℝ := 1 / 32
        let A : ℝ := w c_0 / (1 - ε)
        let S : ℝ := w d_0 + A
        let disc : ℝ := S ^ 2 - 4 * ε * A
        let D : ℝ := Real.sqrt disc
        let lam_c : ℝ := (S + D) / 2
        let t : ℝ := 1 - A / lam_c
        let fac : ℝ := 1 - ε * (1 - t)
        0 ≤ disc ∧ 1 / 64 ≤ lam_c ∧ A ≤ lam_c ∧ 0 ≤ t ∧ t ≤ 1 ∧ 31 / 32 ≤ fac ∧
        Φ_0 (zhwtpTet0InvB v_plus m_rot j_0 d_0 w) = w := by
      intro w ⟨hw_simp, _, _⟩ hwd_ge
      dsimp only
      let ε : ℝ := 1 / 32
      let A : ℝ := w c_0 / (1 - ε)
      let S : ℝ := w d_0 + A
      let disc : ℝ := S ^ 2 - 4 * ε * A
      let D : ℝ := Real.sqrt disc
      let lam_c : ℝ := (S + D) / 2
      let t : ℝ := 1 - A / lam_c
      let fac : ℝ := 1 - ε * (1 - t)
      have hwc_nn : 0 ≤ w c_0 := hw_simp.1 c_0
      have hA_nn : 0 ≤ A := div_nonneg hwc_nn (by dsimp [ε]; norm_num)
      have hdiff_disc : disc - (A - ε) ^ 2 = (w d_0 - ε) * (w d_0 + 2 * A + ε) := by
        dsimp [disc, S]; ring
      have hdisc_ge_sq : (A - ε) ^ 2 ≤ disc := by
        have h1 : 0 ≤ w d_0 - ε := by dsimp [ε]; linarith
        have h2 : 0 ≤ w d_0 + 2 * A + ε := by dsimp [ε]; linarith
        linarith [mul_nonneg h1 h2]
      have hdisc_nn : 0 ≤ disc := le_trans (sq_nonneg _) hdisc_ge_sq
      have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
      have hD_ge : A - ε ≤ D := by
        by_cases hAe : 0 ≤ A - ε
        · calc A - ε = Real.sqrt ((A - ε) ^ 2) := (Real.sqrt_sq hAe).symm
            _ ≤ D := Real.sqrt_le_sqrt hdisc_ge_sq
        · linarith
      have hlam_ge64 : 1 / 64 ≤ lam_c := by
        dsimp [lam_c, S, ε] at hwd_ge ⊢; linarith
      have hlam_pos : 0 < lam_c := by linarith
      have hlam_ne : lam_c ≠ 0 := ne_of_gt hlam_pos
      have hA_le_lam : A ≤ lam_c := by
        have h1 : A - (1 / 32 : ℝ) ≤ D := hD_ge
        change A ≤ (w d_0 + A + D) / 2
        linarith
      have hdiv_nn : 0 ≤ A / lam_c := div_nonneg hA_nn (le_of_lt hlam_pos)
      have hdiv_le1 : A / lam_c ≤ 1 := (div_le_one hlam_pos).mpr hA_le_lam
      have ht0 : 0 ≤ t := by dsimp [t]; linarith
      have ht1 : t ≤ 1 := by dsimp [t]; linarith
      have hfac_ge : 31 / 32 ≤ fac := by dsimp [fac, ε]; linarith
      have hfac_ne : fac ≠ 0 := by linarith
      refine ⟨hdisc_nn, hlam_ge64, hA_le_lam, ht0, ht1, hfac_ge, ?_⟩
      have hD_sq : D ^ 2 = S ^ 2 - 4 * ε * A := Real.sq_sqrt hdisc_nn
      have hquad : lam_c * (S - lam_c) = ε * A := by
        have h1 : lam_c * (S - lam_c) = (S ^ 2 - D ^ 2) / 4 := by dsimp [lam_c]; ring
        rw [h1, hD_sq]; ring
      have h1mt_lam : (1 - t) * lam_c = A := by
        dsimp [t]; field_simp [hlam_ne]; ring
      have hS_sub_lam : S - lam_c = ε * (1 - t) := by
        have hmul : lam_c * (S - lam_c) = lam_c * (ε * (1 - t)) := by
          rw [hquad, ← h1mt_lam]; ring
        exact mul_left_cancel₀ hlam_ne hmul
      have hwd_eq : w d_0 = t * lam_c + (1 - t) * ε := by
        have hS_def : w d_0 = (S - lam_c) + (lam_c - A) := by dsimp [S]; ring
        rw [hS_def, hS_sub_lam, ← h1mt_lam]; ring
      have hwc_eq : w c_0 = (1 - t) * (1 - ε) * lam_c := by
        have hA_def : w c_0 = (1 - ε) * A := by dsimp [A, ε]; ring
        rw [hA_def, ← h1mt_lam]; ring
      obtain ⟨hw_vec, hw_sum4⟩ := hTet0_decomp w hw_simp.2.2
      have hsum1 : w (p_0 0) + w (p_0 1) + w (p_0 2) + w d_0 = 1 := by
        rw [← hw_sum4, hw_simp.2.1]
      let μ : Fin 3 → ℝ := fun i => if i = j_0 then lam_c else w (p_0 i) / fac
      have hμ_sum : μ 0 + μ 1 + μ 2 = 1 := by
        have hfac_def : fac = 1 - ε * (1 - t) := rfl
        rcases hFin3 j_0 with hj0 | hj0 | hj0
        · have hc : w (p_0 0) = w c_0 := by dsimp [c_0]; rw [hj0]
          have hother : w (p_0 1) + w (p_0 2) = (1 - lam_c) * fac := by
            rw [hc, hwc_eq, hwd_eq] at hsum1
            rw [hfac_def]
            linarith
          dsimp [μ]
          rw [hj0]
          simp only [↓reduceIte, one_ne_zero, Fin.reduceEq]
          field_simp [hfac_ne]; linarith
        · have hc : w (p_0 1) = w c_0 := by dsimp [c_0]; rw [hj0]
          have hother : w (p_0 0) + w (p_0 2) = (1 - lam_c) * fac := by
            rw [hc, hwc_eq, hwd_eq] at hsum1
            rw [hfac_def]
            linarith
          dsimp [μ]
          rw [hj0]
          simp only [↓reduceIte, zero_ne_one, Fin.reduceEq]
          field_simp [hfac_ne]; linarith
        · have hc : w (p_0 2) = w c_0 := by dsimp [c_0]; rw [hj0]
          have hother : w (p_0 0) + w (p_0 1) = (1 - lam_c) * fac := by
            rw [hc, hwc_eq, hwd_eq] at hsum1
            rw [hfac_def]
            linarith
          dsimp [μ]
          rw [hj0]
          simp only [↓reduceIte, Fin.reduceEq]
          field_simp [hfac_ne]; linarith
      let u_out := zhwtpTet0InvB v_plus m_rot j_0 d_0 w
      have hu_out_eq : u_out = BraidClosure.mkR3 (2 * (μ 1 - 1 / 6)) (2 * (μ 2 - 1 / 6)) (1 + t) := rfl
      have hu2_ge1 : 1 ≤ u_out 2 := by
        change 1 ≤ 1 + t; linarith
      have hμ_rec := hMu_recover (μ 0) (μ 1) (μ 2) (1 + t) hμ_sum
      have hμ_u_all : ∀ i : Fin 3, zhwtpWideMu u_out i = μ i := by
        intro i
        rw [hu_out_eq]
        rcases hFin3 i with rfl | rfl | rfl
        · exact hμ_rec.1
        · exact hμ_rec.2.1
        · exact hμ_rec.2.2
      have hWP_u : ∀ i : Fin 3, zhwtpTet0WeightP m_rot j_0 u_out i = w (p_0 i) := by
        intro i
        rw [hWeightP_ge1 u_out i hu2_ge1]
        have hu2_sub : u_out 2 - 1 = t := by change (1 + t) - 1 = t; ring
        rw [hu2_sub]
        by_cases hij : i = j_0
        · rw [hij, if_pos rfl, hμ_u_all j_0]
          dsimp [μ]
          rw [if_pos rfl]
          exact hwc_eq.symm
        · rw [if_neg hij, hμ_u_all i]
          dsimp [μ]
          rw [if_neg hij]
          have hfac_eq : 1 - (1 - t) * (1 / 32 : ℝ) = fac := by dsimp [fac, ε]; ring
          rw [hfac_eq, mul_div_cancel₀ _ hfac_ne]
      have hWD_u : zhwtpTet0WeightD j_0 u_out = w d_0 := by
        rw [hWeightD_ge1 u_out hu2_ge1]
        have hu2_sub : u_out 2 - 1 = t := by change (1 + t) - 1 = t; ring
        have hμ_j : zhwtpWideMu u_out j_0 = lam_c := by
          rw [hμ_u_all j_0]; dsimp [μ]; exact if_pos rfl
        rw [hu2_sub, hμ_j]
        exact hwd_eq.symm
      conv_rhs => rw [hw_vec]
      dsimp [Φ_0, zhwtpTet0Fwd]
      rw [hWP_u 0, hWP_u 1, hWP_u 2, hWD_u]
    have hCont_Ψ0 : ContinuousOn Ψ_0 K_0 := by
      let KA : Set (Fin n → ℝ) := K_0 ∩ {w | w d_0 ≤ 1 / 32}
      let KB : Set (Fin n → ℝ) := K_0 ∩ {w | (1 / 32 : ℝ) ≤ w d_0}
      have hClosed_K0 : IsClosed K_0 := by
        have hClosed_simp : IsClosed (zhSimplexCarrier n tet0Set) := by
          have hEq : zhSimplexCarrier n tet0Set =
              (⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i}) ∩
              {w : Fin n → ℝ | ∑ i : Fin n, w i = 1} ∩
              (⋂ i : Fin n, {w : Fin n → ℝ | i ∉ tet0Set → w i = 0}) := by
            ext w; simp [zhSimplexCarrier, and_assoc]
          rw [hEq]
          refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
            (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)).inter
            (isClosed_iInter fun i => ?_)
          by_cases his : i ∈ tet0Set
          · have h1 : {w : Fin n → ℝ | i ∉ tet0Set → w i = 0} = Set.univ := by ext w; simp [his]
            rw [h1]; exact isClosed_univ
          · have h1 : {w : Fin n → ℝ | i ∉ tet0Set → w i = 0} = {w : Fin n → ℝ | w i = 0} := by
              ext w; simp [his]
            rw [h1]; exact isClosed_eq (continuous_apply i) continuous_const
        have hEqK : K_0 = zhSimplexCarrier n tet0Set ∩
            (⋂ i : Fin 3, {w : Fin n → ℝ | i ≠ j_0 → (1 / 16 : ℝ) ≤ w (p_0 i)}) ∩
            {w : Fin n → ℝ | (1 / 16 : ℝ) ≤ w c_0 + w d_0} := by
          ext w
          simp only [K_0, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
          tauto
        rw [hEqK]
        refine (hClosed_simp.inter (isClosed_iInter fun i => ?_)).inter
          (isClosed_le continuous_const ((continuous_apply c_0).add (continuous_apply d_0)))
        by_cases hij : i ≠ j_0
        · have h1 : {w : Fin n → ℝ | i ≠ j_0 → (1 / 16 : ℝ) ≤ w (p_0 i)} =
              {w : Fin n → ℝ | (1 / 16 : ℝ) ≤ w (p_0 i)} := by ext w; simp [hij]
          rw [h1]; exact isClosed_le continuous_const (continuous_apply _)
        · have h1 : {w : Fin n → ℝ | i ≠ j_0 → (1 / 16 : ℝ) ≤ w (p_0 i)} = Set.univ := by
            ext w; simp [hij]
          rw [h1]; exact isClosed_univ
      have hClosed_KA : IsClosed KA :=
        hClosed_K0.inter (isClosed_le (continuous_apply d_0) continuous_const)
      have hClosed_KB : IsClosed KB :=
        hClosed_K0.inter (isClosed_le continuous_const (continuous_apply d_0))
      have hUnion_K0 : KA ∪ KB = K_0 := by
        ext w
        simp only [KA, KB, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun h => h.elim And.left And.left,
          fun hw => (le_total (w d_0) (1 / 32)).imp (fun h => ⟨hw, h⟩) (fun h => ⟨hw, h⟩)⟩
      have hCont_InvA : ContinuousOn (zhwtpTet0InvA v_plus m_rot d_0) KA := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hScale_ne : ∀ w : ↥KA, 1 - w.1 d_0 ≠ 0 := by
          intro w; have : w.1 d_0 ≤ 1 / 32 := w.2.2; linarith
        have hDen_ne : ∀ w : ↥KA,
            (w.1 d_0 / (1 / 32 : ℝ)) ^ 3 + (1 - w.1 d_0 / (1 / 32 : ℝ)) ^ 3 ≠ 0 := by
          intro w; linarith [hDenom_pos (w.1 d_0 / (1 / 32 : ℝ))]
        have hCont_w : ∀ v : Fin n, Continuous (fun w : ↥KA => w.1 v) :=
          fun v => (continuous_apply v).comp continuous_subtype_val
        have hCont_rhs : ∀ i : Fin 3, Continuous (fun w : ↥KA => w.1 (p_0 i) / (1 - w.1 d_0)) :=
          fun i => (hCont_w (p_0 i)).div (continuous_const.sub (hCont_w d_0)) hScale_ne
        have hCont_t : Continuous (fun w : ↥KA => w.1 d_0 / (1 / 32 : ℝ)) :=
          (hCont_w d_0).div_const _
        have hCont_den : Continuous (fun w : ↥KA =>
            (w.1 d_0 / (1 / 32 : ℝ)) ^ 3 + (1 - w.1 d_0 / (1 / 32 : ℝ)) ^ 3) :=
          (hCont_t.pow 3).add ((continuous_const.sub hCont_t).pow 3)
        have hCont_μA : ∀ i : Fin 3, Continuous (fun w : ↥KA =>
            ((w.1 d_0 / (1 / 32 : ℝ)) ^ 2 * (w.1 (p_0 i) / (1 - w.1 d_0)) -
              (w.1 d_0 / (1 / 32 : ℝ)) * (1 - w.1 d_0 / (1 / 32 : ℝ)) *
                (w.1 (p_0 (zhwtpRot3 m_rot i)) / (1 - w.1 d_0)) +
              (1 - w.1 d_0 / (1 / 32 : ℝ)) ^ 2 *
                (w.1 (p_0 (zhwtpRot3 m_rot (zhwtpRot3 m_rot i))) / (1 - w.1 d_0))) /
              ((w.1 d_0 / (1 / 32 : ℝ)) ^ 3 + (1 - w.1 d_0 / (1 / 32 : ℝ)) ^ 3)) :=
          fun i => (((((hCont_t.pow 2).mul (hCont_rhs i)).sub
            ((hCont_t.mul (continuous_const.sub hCont_t)).mul (hCont_rhs _))).add
            (((continuous_const.sub hCont_t).pow 2).mul (hCont_rhs _))).div hCont_den hDen_ne)
        exact hCont_mkR3
          (continuous_const.mul ((hCont_μA 1).sub continuous_const))
          (continuous_const.mul ((hCont_μA 2).sub continuous_const))
          hCont_t
      have hCont_InvB : ContinuousOn (zhwtpTet0InvB v_plus m_rot j_0 d_0) KB := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hCont_w : ∀ v : Fin n, Continuous (fun w : ↥KB => w.1 v) :=
          fun v => (continuous_apply v).comp continuous_subtype_val
        let A_fn : ↥KB → ℝ := fun w => w.1 c_0 / (1 - (1 / 32 : ℝ))
        let S_fn : ↥KB → ℝ := fun w => w.1 d_0 + A_fn w
        let D_fn : ↥KB → ℝ := fun w => Real.sqrt (S_fn w ^ 2 - 4 * (1 / 32 : ℝ) * A_fn w)
        let lam_fn : ↥KB → ℝ := fun w => (S_fn w + D_fn w) / 2
        let t_fn : ↥KB → ℝ := fun w => 1 - A_fn w / lam_fn w
        let fac_fn : ↥KB → ℝ := fun w => 1 - (1 / 32 : ℝ) * (1 - t_fn w)
        have hCA : Continuous A_fn := (hCont_w c_0).div_const _
        have hCS : Continuous S_fn := (hCont_w d_0).add hCA
        have hCD : Continuous D_fn :=
          Real.continuous_sqrt.comp ((hCS.pow 2).sub (continuous_const.mul hCA))
        have hClam : Continuous lam_fn := (hCS.add hCD).div_const 2
        have hlam_ne : ∀ w : ↥KB, lam_fn w ≠ 0 := by
          intro w
          have hb := (hStageB_props w.1 w.2.1 w.2.2).2.1
          dsimp [lam_fn, S_fn, D_fn, A_fn] at hb ⊢
          linarith
        have hCt : Continuous t_fn := continuous_const.sub (hCA.div hClam hlam_ne)
        have hCfac : Continuous fac_fn :=
          continuous_const.sub (continuous_const.mul (continuous_const.sub hCt))
        have hfac_ne : ∀ w : ↥KB, fac_fn w ≠ 0 := by
          intro w
          have hb := (hStageB_props w.1 w.2.1 w.2.2).2.2.2.2.2.1
          dsimp [fac_fn, t_fn, lam_fn, S_fn, D_fn, A_fn] at hb ⊢
          linarith
        have hCμB : ∀ i : Fin 3, Continuous (fun w : ↥KB =>
            if i = j_0 then lam_fn w else w.1 (p_0 i) / fac_fn w) := by
          intro i
          by_cases hij : i = j_0
          · simp only [hij, ↓reduceIte]; exact hClam
          · simp only [hij, ↓reduceIte]; exact (hCont_w (p_0 i)).div hCfac hfac_ne
        exact hCont_mkR3
          (continuous_const.mul ((hCμB 1).sub continuous_const))
          (continuous_const.mul ((hCμB 2).sub continuous_const))
          (continuous_const.add hCt)
      have hEqA : Set.EqOn Ψ_0 (zhwtpTet0InvA v_plus m_rot d_0) KA := by
        intro w hw; dsimp [Ψ_0, zhwtpTet0Inv]; exact if_pos hw.2
      have hEqB : Set.EqOn Ψ_0 (zhwtpTet0InvB v_plus m_rot j_0 d_0) KB := by
        intro w hw
        dsimp [Ψ_0, zhwtpTet0Inv]
        by_cases hle : w d_0 ≤ 1 / 32
        · rw [if_pos hle]
          exact hSeam_AB w hw.1 (le_antisymm hle hw.2)
        · exact if_neg hle
      rw [← hUnion_K0]
      exact (hCont_InvA.congr hEqA).union_of_isClosed (hCont_InvB.congr hEqB) hClosed_KA hClosed_KB
    refine ⟨hCont_Φ0, hCont_Ψ0, ?_, ?_⟩
    · intro u ⟨hu0, hu1, hu01, hu2_lo, hu2_hi⟩
      have hμ_ge8 : ∀ i : Fin 3, (1 / 8 : ℝ) ≤ zhwtpWideMu u i := by
        intro i; rcases hFin3 i with rfl | rfl | rfl <;> dsimp [zhwtpWideMu] <;> linarith
      have hμ_le1 : ∀ i : Fin 3, zhwtpWideMu u i ≤ 1 := by
        intro i
        have hs := hMu_sum u
        have h0 := hμ_ge8 0; have h1 := hμ_ge8 1; have h2 := hμ_ge8 2
        rcases hFin3 i with rfl | rfl | rfl <;> linarith
      have hWP_bounds : (∀ i : Fin 3, i ≠ j_0 → (1 / 16 : ℝ) < Φ_0 u (p_0 i)) ∧
          (1 / 16 : ℝ) < Φ_0 u c_0 + Φ_0 u d_0 ∧
          (∀ i : Fin 3, 0 ≤ Φ_0 u (p_0 i)) ∧
          0 ≤ Φ_0 u d_0 ∧
          Φ_0 u (p_0 0) + Φ_0 u (p_0 1) + Φ_0 u (p_0 2) + Φ_0 u d_0 = 1 := by
        by_cases hle1 : u 2 ≤ 1
        · have hP_all : ∀ i : Fin 3, (31 / 256 : ℝ) ≤ zhwtpTet0WeightP m_rot j_0 u i := by
            intro i
            dsimp [zhwtpTet0WeightP]
            simp only [hle1, ↓reduceIte]
            have h1 : 31 / 32 ≤ 1 - (1 / 32 : ℝ) * u 2 := by linarith
            have h2 : (1 / 8 : ℝ) ≤ (1 - u 2) * zhwtpWideMu u (zhwtpRot3 m_rot i) +
                u 2 * zhwtpWideMu u i := by
              have hr := hμ_ge8 (zhwtpRot3 m_rot i)
              have hi := hμ_ge8 i
              nlinarith
            nlinarith
          have hWD_nn : 0 ≤ zhwtpTet0WeightD j_0 u := by
            dsimp [zhwtpTet0WeightD]; simp only [hle1, ↓reduceIte]; linarith
          refine ⟨fun i _ => by rw [hFwd_p0]; linarith [hP_all i],
            by dsimp [c_0]; rw [hFwd_p0, hFwd_d0]; linarith [hP_all j_0],
            fun i => by rw [hFwd_p0]; linarith [hP_all i],
            by rw [hFwd_d0]; exact hWD_nn, ?_⟩
          rw [hFwd_p0 u 0, hFwd_p0 u 1, hFwd_p0 u 2, hFwd_d0 u]
          dsimp [zhwtpTet0WeightP, zhwtpTet0WeightD]
          simp only [hle1, ↓reduceIte]
          have hs1 := hMu_sum u
          have hs2 := hMu_rot_sum u
          linear_combination (1 - (1 / 32 : ℝ) * u 2) * u 2 * hs1 +
            (1 - (1 / 32 : ℝ) * u 2) * (1 - u 2) * hs2
        · have hgt1 : 1 < u 2 := not_le.mp hle1
          let t := u 2 - 1
          have ht0 : 0 < t := by dsimp [t]; linarith
          have ht1 : t ≤ 1 := by dsimp [t]; linarith
          have hP_ne : ∀ i : Fin 3, i ≠ j_0 → (31 / 256 : ℝ) ≤ zhwtpTet0WeightP m_rot j_0 u i := by
            intro i hij
            dsimp [zhwtpTet0WeightP]
            simp only [hle1, ↓reduceIte, if_neg hij]
            have h1 : 31 / 32 ≤ 1 - (1 - t) * (1 / 32 : ℝ) := by dsimp [t]; linarith
            have h2 := hμ_ge8 i
            nlinarith
          have hP_j0_nn : 0 ≤ zhwtpTet0WeightP m_rot j_0 u j_0 := by
            dsimp [zhwtpTet0WeightP]
            simp only [hle1, ↓reduceIte]
            have h2 := hμ_ge8 j_0
            nlinarith
          have hWD_nn : 0 ≤ zhwtpTet0WeightD j_0 u := by
            dsimp [zhwtpTet0WeightD]
            simp only [hle1, ↓reduceIte]
            have h2 := hμ_ge8 j_0
            nlinarith
          have hcd_gt : (1 / 16 : ℝ) < Φ_0 u c_0 + Φ_0 u d_0 := by
            dsimp [c_0]
            rw [hFwd_p0, hFwd_d0]
            dsimp [zhwtpTet0WeightP, zhwtpTet0WeightD]
            simp only [hle1, ↓reduceIte]
            have hj_ge := hμ_ge8 j_0
            have hj_le := hμ_le1 j_0
            nlinarith
          refine ⟨fun i hij => by rw [hFwd_p0]; linarith [hP_ne i hij],
            hcd_gt,
            fun i => by
              rw [hFwd_p0]
              by_cases hij : i = j_0
              · rw [hij]; exact hP_j0_nn
              · linarith [hP_ne i hij],
            by rw [hFwd_d0]; exact hWD_nn, ?_⟩
          rw [hFwd_p0 u 0, hFwd_p0 u 1, hFwd_p0 u 2, hFwd_d0 u]
          dsimp [zhwtpTet0WeightP, zhwtpTet0WeightD]
          simp only [hle1, ↓reduceIte]
          have hs1 := hMu_sum u
          rcases hFin3 j_0 with rfl | rfl | rfl <;>
            simp only [↓reduceIte, one_ne_zero, zero_ne_one, Fin.reduceEq] <;>
            linear_combination (1 - (1 - (u 2 - 1)) * (1 / 32 : ℝ)) * hs1
      have hMem_simp : Φ_0 u ∈ zhSimplexCarrier n tet0Set := by
        refine ⟨fun v => ?_, ?_, fun v hv => hFwd_out u v hv⟩
        · by_cases hvd : v = d_0
          · subst hvd; exact hWP_bounds.2.2.2.1
          · by_cases hvp : ∃ i : Fin 3, v = p_0 i
            · rcases hvp with ⟨i, rfl⟩; exact hWP_bounds.2.2.1 i
            · push_neg at hvp
              have hv_not : v ∉ tet0Set := by
                intro hmem
                rcases Finset.mem_insert.mp hmem with h1 | h2
                · exact hvd h1
                · rcases Finset.mem_image.mp h2 with ⟨i, _, hi⟩
                  exact hvp i hi.symm
              rw [hFwd_out u v hv_not]
        · rw [(hTet0_decomp (Φ_0 u) (hFwd_out u)).2]
          exact hWP_bounds.2.2.2.2
      have hMem_K0 : Φ_0 u ∈ K_0 :=
        ⟨hMem_simp, fun i hij => le_of_lt (hWP_bounds.1 i hij), le_of_lt hWP_bounds.2.1⟩
      have hLeft_inv : Ψ_0 (Φ_0 u) = u := by
        dsimp [Ψ_0, zhwtpTet0Inv]
        by_cases hle1 : u 2 ≤ 1
        · have hwd_val : Φ_0 u d_0 = (1 / 32 : ℝ) * u 2 := by
            rw [hFwd_d0]; dsimp [zhwtpTet0WeightD]; simp only [hle1, ↓reduceIte]
          have hwd_le : Φ_0 u d_0 ≤ 1 / 32 := by rw [hwd_val]; linarith
          simp only [hwd_le, ↓reduceIte]
          dsimp [zhwtpTet0InvA]
          have ht_val : Φ_0 u d_0 / (1 / 32 : ℝ) = u 2 := by rw [hwd_val]; ring
          have hrhs : ∀ i : Fin 3, Φ_0 u (p_0 i) / (1 - Φ_0 u d_0) =
              (1 - u 2) * zhwtpWideMu u (zhwtpRot3 m_rot i) + u 2 * zhwtpWideMu u i := by
            intro i
            rw [hFwd_p0, hwd_val]
            dsimp [zhwtpTet0WeightP]
            simp only [hle1, ↓reduceIte]
            have hsc : 1 - (1 / 32 : ℝ) * u 2 ≠ 0 := by linarith
            exact mul_div_cancel_left₀ _ hsc
          have hden_ne : (u 2) ^ 3 + (1 - u 2) ^ 3 ≠ 0 := by linarith [hDenom_pos (u 2)]
          have hμ_val : ∀ i : Fin 3,
              ((Φ_0 u d_0 / (1 / 32 : ℝ)) ^ 2 * (Φ_0 u (p_0 i) / (1 - Φ_0 u d_0)) -
                (Φ_0 u d_0 / (1 / 32 : ℝ)) * (1 - Φ_0 u d_0 / (1 / 32 : ℝ)) *
                  (Φ_0 u (p_0 (zhwtpRot3 m_rot i)) / (1 - Φ_0 u d_0)) +
                (1 - Φ_0 u d_0 / (1 / 32 : ℝ)) ^ 2 *
                  (Φ_0 u (p_0 (zhwtpRot3 m_rot (zhwtpRot3 m_rot i))) / (1 - Φ_0 u d_0))) /
                ((Φ_0 u d_0 / (1 / 32 : ℝ)) ^ 3 + (1 - Φ_0 u d_0 / (1 / 32 : ℝ)) ^ 3) =
              zhwtpWideMu u i := by
            intro i
            rw [ht_val, hrhs i, hrhs (zhwtpRot3 m_rot i),
              hrhs (zhwtpRot3 m_rot (zhwtpRot3 m_rot i)), hRot_cube i]
            field_simp [hden_ne]
            ring
          ext k
          rcases hFin3 k with rfl | rfl | rfl
          · change 2 * (_ - 1 / 6) = u 0
            rw [hμ_val 1]; dsimp [zhwtpWideMu]; ring
          · change 2 * (_ - 1 / 6) = u 1
            rw [hμ_val 2]; dsimp [zhwtpWideMu]; ring
          · change Φ_0 u d_0 / (1 / 32 : ℝ) = u 2
            exact ht_val
        · have hgt1 : 1 < u 2 := not_le.mp hle1
          let t_u : ℝ := u 2 - 1
          have htu_pos : 0 < t_u := by dsimp [t_u]; linarith
          have htu_le1 : t_u ≤ 1 := by dsimp [t_u]; linarith
          have hwd_val : Φ_0 u d_0 = t_u * zhwtpWideMu u j_0 + (1 - t_u) * (1 / 32 : ℝ) := by
            rw [hFwd_d0]; dsimp [zhwtpTet0WeightD, t_u]; exact if_neg hle1
          have hwd_gt : ¬ (Φ_0 u d_0 ≤ 1 / 32) := by
            rw [hwd_val]
            have hj := hμ_ge8 j_0
            nlinarith
          rw [if_neg hwd_gt]
          dsimp [zhwtpTet0InvB]
          have hwc_val : Φ_0 u c_0 = (1 - t_u) * (1 - (1 / 32 : ℝ)) * zhwtpWideMu u j_0 := by
            dsimp [c_0]; rw [hFwd_p0]; dsimp [zhwtpTet0WeightP, t_u]
            rw [if_neg hle1, if_pos rfl]
          have hA_val : Φ_0 u c_0 / (1 - (1 / 32 : ℝ)) = (1 - t_u) * zhwtpWideMu u j_0 := by
            rw [hwc_val]; ring
          have hS_val : Φ_0 u d_0 + Φ_0 u c_0 / (1 - (1 / 32 : ℝ)) =
              zhwtpWideMu u j_0 + (1 - t_u) * (1 / 32 : ℝ) := by
            rw [hwd_val, hA_val]; ring
          have hdisc_val : (Φ_0 u d_0 + Φ_0 u c_0 / (1 - (1 / 32 : ℝ))) ^ 2 -
              4 * (1 / 32 : ℝ) * (Φ_0 u c_0 / (1 - (1 / 32 : ℝ))) =
              (zhwtpWideMu u j_0 - (1 - t_u) * (1 / 32 : ℝ)) ^ 2 := by
            rw [hS_val, hA_val]; ring
          have hsub_nn : 0 ≤ zhwtpWideMu u j_0 - (1 - t_u) * (1 / 32 : ℝ) := by
            have hj := hμ_ge8 j_0; nlinarith
          have hD_val : Real.sqrt ((Φ_0 u d_0 + Φ_0 u c_0 / (1 - (1 / 32 : ℝ))) ^ 2 -
              4 * (1 / 32 : ℝ) * (Φ_0 u c_0 / (1 - (1 / 32 : ℝ)))) =
              zhwtpWideMu u j_0 - (1 - t_u) * (1 / 32 : ℝ) := by
            rw [hdisc_val, Real.sqrt_sq hsub_nn]
          have hlam_val : ((Φ_0 u d_0 + Φ_0 u c_0 / (1 - (1 / 32 : ℝ))) +
              Real.sqrt ((Φ_0 u d_0 + Φ_0 u c_0 / (1 - (1 / 32 : ℝ))) ^ 2 -
                4 * (1 / 32 : ℝ) * (Φ_0 u c_0 / (1 - (1 / 32 : ℝ))))) / 2 =
              zhwtpWideMu u j_0 := by
            rw [hD_val, hS_val]; ring
          have hj_ne : zhwtpWideMu u j_0 ≠ 0 := by linarith [hμ_ge8 j_0]
          have ht_val : 1 - (Φ_0 u c_0 / (1 - (1 / 32 : ℝ))) / zhwtpWideMu u j_0 = t_u := by
            rw [hA_val]; field_simp [hj_ne]; ring
          have hμB_val : ∀ i : Fin 3,
              (if i = j_0 then zhwtpWideMu u j_0
               else Φ_0 u (p_0 i) / (1 - (1 / 32 : ℝ) * (1 - t_u))) = zhwtpWideMu u i := by
            intro i
            by_cases hij : i = j_0
            · rw [hij, if_pos rfl]
            · rw [if_neg hij, hFwd_p0]
              dsimp [zhwtpTet0WeightP]
              rw [if_neg hle1, if_neg hij]
              have hfac_ne : 1 - (1 - t_u) * (1 / 32 : ℝ) ≠ 0 := by nlinarith
              have hcomm : 1 - (1 / 32 : ℝ) * (1 - t_u) = 1 - (1 - t_u) * (1 / 32 : ℝ) := by ring
              rw [hcomm]
              exact mul_div_cancel_left₀ _ hfac_ne
          ext k
          rcases hFin3 k with rfl | rfl | rfl
          · change 2 * (_ - 1 / 6) = u 0
            rw [hlam_val, ht_val, hμB_val 1]; dsimp [zhwtpWideMu]; ring
          · change 2 * (_ - 1 / 6) = u 1
            rw [hlam_val, ht_val, hμB_val 2]; dsimp [zhwtpWideMu]; ring
          · change 1 + _ = u 2
            rw [hlam_val, ht_val]; dsimp [t_u]; ring
      have hPos_iff : (∀ v ∈ tet0Set, 0 < Φ_0 u v) ↔ (0 < u 2 ∧ u 2 < 2) := by
        constructor
        · intro hAll
          have hd_pos : 0 < Φ_0 u d_0 := hAll d_0 (Finset.mem_insert_self _ _)
          have hc_pos : 0 < Φ_0 u c_0 :=
            hAll c_0 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j_0)))
          constructor
          · by_contra hu2_le0
            have hu2_0 : u 2 = 0 := le_antisymm (not_lt.mp hu2_le0) hu2_lo
            rw [hFwd_d0] at hd_pos
            dsimp [zhwtpTet0WeightD] at hd_pos
            have hle1 : u 2 ≤ 1 := by linarith
            rw [if_pos hle1, hu2_0] at hd_pos
            linarith
          · by_contra hu2_ge2
            have hu2_2 : u 2 = 2 := le_antisymm hu2_hi (not_lt.mp hu2_ge2)
            dsimp [c_0] at hc_pos
            rw [hFwd_p0, hWeightP_ge1 u j_0 (by linarith), if_pos rfl, hu2_2] at hc_pos
            norm_num at hc_pos
        · rintro ⟨hu2_pos, hu2_lt2⟩ v hv
          rcases Finset.mem_insert.mp hv with rfl | hv_img
          · rw [hFwd_d0]
            dsimp [zhwtpTet0WeightD]
            by_cases hle1 : u 2 ≤ 1
            · rw [if_pos hle1]; linarith
            · rw [if_neg hle1]
              have hj := hμ_ge8 j_0
              nlinarith
          · rcases Finset.mem_image.mp hv_img with ⟨i, _, rfl⟩
            by_cases hij : i = j_0
            · rw [hij, hFwd_p0]
              dsimp [zhwtpTet0WeightP]
              by_cases hle1 : u 2 ≤ 1
              · rw [if_pos hle1]
                have hr := hμ_ge8 (zhwtpRot3 m_rot j_0)
                have hj := hμ_ge8 j_0
                have hfac1 : 0 < 1 - (1 / 32 : ℝ) * u 2 := by linarith
                have hfac2 : 0 < (1 - u 2) * zhwtpWideMu u (zhwtpRot3 m_rot j_0) +
                    u 2 * zhwtpWideMu u j_0 := by nlinarith
                exact mul_pos hfac1 hfac2
              · rw [if_neg hle1, if_pos rfl]
                have hj := hμ_ge8 j_0
                nlinarith
            · exact lt_trans (by norm_num) (hWP_bounds.1 i hij)
      have hEnd0 : u 2 = 0 →
          Φ_0 u = (zhwtpWideMu u 0) • Pi.single (v_plus 0) 1 +
                  (zhwtpWideMu u 1) • Pi.single (v_plus 1) 1 +
                  (zhwtpWideMu u 2) • Pi.single (v_plus 2) 1 := by
        intro hu2_0
        dsimp [Φ_0, zhwtpTet0Fwd, zhwtpTet0WeightP, zhwtpTet0WeightD]
        rw [hu2_0]
        simp only [zero_le_one, ↓reduceIte, mul_zero, sub_zero, one_mul, add_zero, zero_smul]
        rcases hFin3 m_rot with rfl | rfl | rfl <;> simp [zhwtpRot3] <;> abel
      have hEnd2 : u 2 = 2 →
          Φ_0 u = (zhwtpWideMu u 0) • Pi.single (p_1 0) 1 +
                  (zhwtpWideMu u 1) • Pi.single (p_1 1) 1 +
                  (zhwtpWideMu u 2) • Pi.single (p_1 2) 1 := by
        intro hu2_2
        dsimp [Φ_0, zhwtpTet0Fwd]
        rw [hWeightP_ge1 u 0 (by linarith), hWeightP_ge1 u 1 (by linarith),
          hWeightP_ge1 u 2 (by linarith), hWeightD_ge1 u (by linarith), hu2_2]
        rcases hFin3 j_0 with rfl | rfl | rfl <;>
          dsimp [p_1, p_0] <;>
          norm_num <;>
          abel
      exact ⟨hMem_K0, hWP_bounds.1, hWP_bounds.2.1, hLeft_inv, hPos_iff, hEnd0, hEnd2⟩
    · intro w hw
      dsimp [Ψ_0, zhwtpTet0Inv]
      by_cases hle : w d_0 ≤ 1 / 32
      · simp only [hle, ↓reduceIte]
        have hwd_nn : 0 ≤ w d_0 := hw.1.1 d_0
        let t := w d_0 / (1 / 32 : ℝ)
        have ht0 : 0 ≤ t := div_nonneg hwd_nn (by norm_num)
        have ht1 : t ≤ 1 := by dsimp [t]; linarith
        have hsc_pos : 0 < 1 - w d_0 := by linarith
        have hsc_ne : 1 - w d_0 ≠ 0 := ne_of_gt hsc_pos
        have hden_ne : t ^ 3 + (1 - t) ^ 3 ≠ 0 := by linarith [hDenom_pos t]
        let rhs : Fin 3 → ℝ := fun i => w (p_0 i) / (1 - w d_0)
        let μ : Fin 3 → ℝ := fun i =>
          (t ^ 2 * rhs i - t * (1 - t) * rhs (zhwtpRot3 m_rot i) +
            (1 - t) ^ 2 * rhs (zhwtpRot3 m_rot (zhwtpRot3 m_rot i))) /
            (t ^ 3 + (1 - t) ^ 3)
        obtain ⟨hw_vec, hw_sum4⟩ := hTet0_decomp w hw.1.2.2
        have hsum1 : w (p_0 0) + w (p_0 1) + w (p_0 2) + w d_0 = 1 := by
          rw [← hw_sum4, hw.1.2.1]
        have hrhs_sum : rhs 0 + rhs 1 + rhs 2 = 1 := by
          dsimp [rhs]; field_simp [hsc_ne]; linarith
        have hμ_sum : μ 0 + μ 1 + μ 2 = 1 := by
          have hr_rot1 : rhs (zhwtpRot3 m_rot 0) + rhs (zhwtpRot3 m_rot 1) +
              rhs (zhwtpRot3 m_rot 2) = 1 := by
            rcases hFin3 m_rot with rfl | rfl | rfl <;> simp [zhwtpRot3] <;> linarith
          have hr_rot2 : rhs (zhwtpRot3 m_rot (zhwtpRot3 m_rot 0)) +
              rhs (zhwtpRot3 m_rot (zhwtpRot3 m_rot 1)) +
              rhs (zhwtpRot3 m_rot (zhwtpRot3 m_rot 2)) = 1 := by
            rcases hFin3 m_rot with rfl | rfl | rfl <;> simp [zhwtpRot3] <;> linarith
          dsimp [μ]
          field_simp [hden_ne]
          linear_combination t ^ 2 * hrhs_sum - t * (1 - t) * hr_rot1 + (1 - t) ^ 2 * hr_rot2
        have hcirc : ∀ i : Fin 3, (1 - t) * μ (zhwtpRot3 m_rot i) + t * μ i = rhs i := by
          intro i
          dsimp [μ]
          rw [hRot_cube i]
          field_simp [hden_ne]
          ring
        let u_out := zhwtpTet0InvA v_plus m_rot d_0 w
        have hu2_eq : u_out 2 = t := rfl
        have hμ_rec := hMu_recover (μ 0) (μ 1) (μ 2) t hμ_sum
        have hμ_u : ∀ i : Fin 3, zhwtpWideMu u_out i = μ i := by
          intro i; rcases hFin3 i with rfl | rfl | rfl
          · exact hμ_rec.1
          · exact hμ_rec.2.1
          · exact hμ_rec.2.2
        have hRightA : Φ_0 u_out = w := by
          have hWP_u : ∀ i : Fin 3, zhwtpTet0WeightP m_rot j_0 u_out i = w (p_0 i) := by
            intro i
            dsimp [zhwtpTet0WeightP]
            have hu2_le1 : u_out 2 ≤ 1 := by rw [hu2_eq]; exact ht1
            simp only [hu2_le1, ↓reduceIte]
            rw [hu2_eq, hμ_u i, hμ_u (zhwtpRot3 m_rot i), hcirc i]
            dsimp [rhs, t]
            have h1 : 1 - (1 / 32 : ℝ) * (w d_0 / (1 / 32 : ℝ)) = 1 - w d_0 := by ring
            rw [h1, mul_div_cancel₀ _ hsc_ne]
          have hWD_u : zhwtpTet0WeightD j_0 u_out = w d_0 := by
            dsimp [zhwtpTet0WeightD]
            have hu2_le1 : u_out 2 ≤ 1 := by rw [hu2_eq]; exact ht1
            simp only [hu2_le1, ↓reduceIte]
            rw [hu2_eq]
            dsimp [t]; ring
          conv_rhs => rw [hw_vec]
          dsimp [Φ_0, zhwtpTet0Fwd]
          rw [hWP_u 0, hWP_u 1, hWP_u 2, hWD_u]
        refine ⟨ht0, by change t ≤ 2; linarith, hRightA, fun hwc0 => ?_⟩
        exfalso
        have hcd := hw.2.2
        linarith
      · simp only [hle, ↓reduceIte]
        have hwd_ge : (1 / 32 : ℝ) ≤ w d_0 := le_of_lt (not_le.mp hle)
        have hb := hStageB_props w hw hwd_ge
        refine ⟨by change 0 ≤ 1 + _; linarith [hb.2.2.2.1],
          by change 1 + _ ≤ 2; linarith [hb.2.2.2.2.1],
          hb.2.2.2.2.2.2, fun hwc0 => ?_⟩
        dsimp [zhwtpTet0InvB]
        have hwd_pos : 0 < w d_0 := by linarith
        have hwd_ne : w d_0 ≠ 0 := ne_of_gt hwd_pos
        have hsqrt_wd : Real.sqrt ((w d_0 + 0 / (1 - (1 / 32 : ℝ))) ^ 2 -
            4 * (1 / 32 : ℝ) * (0 / (1 - (1 / 32 : ℝ)))) = w d_0 := by
          have h1 : (w d_0 + 0 / (1 - (1 / 32 : ℝ))) ^ 2 -
              4 * (1 / 32 : ℝ) * (0 / (1 - (1 / 32 : ℝ))) = (w d_0) ^ 2 := by ring
          rw [h1, Real.sqrt_sq (le_of_lt hwd_pos)]
        rw [hwc0, hsqrt_wd]
        have hlam_wd : (w d_0 + 0 / (1 - (1 / 32 : ℝ)) + w d_0) / 2 = w d_0 := by ring
        rw [hlam_wd]
        have ht_one : 1 - (0 / (1 - (1 / 32 : ℝ))) / w d_0 = 1 := by ring
        rw [ht_one]
        have hfac_one : (1 : ℝ) - (1 / 32 : ℝ) * (1 - 1) = 1 := by ring
        rw [hfac_one]
        ext k
        rcases hFin3 k with rfl | rfl | rfl
        · change 2 * ((if (1 : Fin 3) = j_0 then w d_0 else w (p_0 1) / 1) - 1 / 6) =
            2 * (w (if (1 : Fin 3) = j_0 then d_0 else p_0 1) - 1 / 6)
          by_cases h1 : (1 : Fin 3) = j_0 <;> simp [h1]
        · change 2 * ((if (2 : Fin 3) = j_0 then w d_0 else w (p_0 2) / 1) - 1 / 6) =
            2 * (w (if (2 : Fin 3) = j_0 then d_0 else p_0 2) - 1 / 6)
          by_cases h2 : (2 : Fin 3) = j_0 <;> simp [h2]
        · change (1 : ℝ) + 1 = 2; norm_num
  have hPart4 : ∀
      (M : ZHCombMan3)
      (f_plus f_minus : Finset (Fin M.n))
      (v_plus v_minus : Fin 3 → Fin M.n)
      (k : ℕ) (b_flip : Bool) (m_rot : Fin 3)
      (t_seq : Fin (k + 1) → Fin M.n × Fin M.n × Fin M.n × Fin M.n)
      (p_ord : Fin (k + 2) → Fin 3 → Fin M.n)
      (j_piv : Fin (k + 1) → Fin 3)
      (Φ_0 : R3 → (Fin M.n → ℝ))
      (Ψ_0 : (Fin M.n → ℝ) → R3),
      M.isBdryFace f_plus →
      M.isBdryFace f_minus →
      zhwtpDualChainTubeData M f_plus f_minus v_plus v_minus k b_flip m_rot t_seq p_ord j_piv →
      zhwtpTet0TwistBendSpec M.n v_plus m_rot (j_piv 0) (p_ord (0 : Fin (k + 1)).succ (j_piv 0)) Φ_0 Ψ_0 →
      let D_wide := {u : R3 | -(1 / 12 : ℝ) ≤ u 0 ∧ -(1 / 12 : ℝ) ≤ u 1 ∧
        u 0 + u 1 ≤ 13 / 12 ∧ 0 ≤ u 2 ∧ u 2 ≤ 1}
      let O_wide_full := {u : R3 | -(1 / 12 : ℝ) < u 0 ∧ -(1 / 12 : ℝ) < u 1 ∧
        u 0 + u 1 < 13 / 12 ∧ 0 ≤ u 2 ∧ u 2 ≤ 1}
      ∃ Φ_wide : R3 → (Fin M.n → ℝ),
        ContinuousOn Φ_wide D_wide ∧
        Set.InjOn Φ_wide D_wide ∧
        Set.MapsTo Φ_wide D_wide M.carrier ∧
        (∀ u ∈ D_wide, Φ_wide u ∈ M.bdryCarrier ↔ (u 2 = 0 ∨ u 2 = 1)) ∧
        (∀ u ∈ D_wide, u 2 = 0 →
          Φ_wide u = ((2 / 3 - (u 0 + u 1) / 2) • Pi.single (v_plus 0) 1) +
            ((1 / 6 + u 0 / 2) • Pi.single (v_plus 1) 1) +
            ((1 / 6 + u 1 / 2) • Pi.single (v_plus 2) 1)) ∧
        (∀ u ∈ D_wide, u 2 = 1 →
          Φ_wide u = ((2 / 3 - (u 0 + u 1) / 2) • Pi.single (v_minus 0) 1) +
            ((1 / 6 + u 0 / 2) • Pi.single (v_minus (if b_flip then 2 else 1)) 1) +
            ((1 / 6 + u 1 / 2) • Pi.single (v_minus (if b_flip then 1 else 2)) 1)) ∧
        (∃ U_tube : Set (Fin M.n → ℝ), IsOpen U_tube ∧ U_tube ∩ M.carrier = Φ_wide '' O_wide_full) := by
    intro M f_plus f_minus v_plus v_minus k b_flip m_rot t_seq p_ord j_piv Φ_0 Ψ_0
      hf_plus hf_minus hChain hTet0
    classical
    intro D_wide O_wide_full
    have hFin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by
      intro x; fin_cases x <;> simp
    obtain ⟨hk1, hInj_tseq, htseq_mem, hp_inj, hp0_eq, hp0_img,
      hpend_0, hpend_1, hpend_2, hpend_img, hp_piv, hp_nbdry, hIso⟩ := hChain
    obtain ⟨hCont_Φ0, hCont_Ψ0, hTet0_D0, hTet0_K0⟩ := hTet0
    have hCont_coord : ∀ i : Fin 3, Continuous (fun u : R3 => u i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hCont_mkR3 : ∀ {X : Type} [TopologicalSpace X] {f g h : X → ℝ},
        Continuous f → Continuous g → Continuous h →
        Continuous (fun x => BraidClosure.mkR3 (f x) (g x) (h x)) := by
      intro X _ f g h hf hg hh
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      rcases hFin3 i with rfl | rfl | rfl <;> [exact hf; exact hg; exact hh]
    have hCont_mu : ∀ i : Fin 3, Continuous (fun u : R3 => zhwtpWideMu u i) := by
      intro i
      rcases hFin3 i with rfl | rfl | rfl <;> dsimp [zhwtpWideMu]
      · exact continuous_const.sub (((hCont_coord 0).add (hCont_coord 1)).div_const 2)
      · exact continuous_const.add ((hCont_coord 0).div_const 2)
      · exact continuous_const.add ((hCont_coord 1).div_const 2)
    have hMu_sum : ∀ u : R3, zhwtpWideMu u 0 + zhwtpWideMu u 1 + zhwtpWideMu u 2 = 1 := by
      intro u; dsimp [zhwtpWideMu]; ring
    have hMu_recover : ∀ (μ0 μ1 μ2 z : ℝ), μ0 + μ1 + μ2 = 1 →
        let u := BraidClosure.mkR3 (2 * (μ1 - 1 / 6)) (2 * (μ2 - 1 / 6)) z
        zhwtpWideMu u 0 = μ0 ∧ zhwtpWideMu u 1 = μ1 ∧ zhwtpWideMu u 2 = μ2 := by
      intro μ0 μ1 μ2 z hsum
      have h0 : 2 / 3 - (2 * (μ1 - 1 / 6) + 2 * (μ2 - 1 / 6)) / 2 = μ0 := by linarith
      have h1 : 1 / 6 + (2 * (μ1 - 1 / 6)) / 2 = μ1 := by ring
      have h2 : 1 / 6 + (2 * (μ2 - 1 / 6)) / 2 = μ2 := by ring
      exact ⟨h0, h1, h2⟩
    have hSum_single : ∀ v : Fin M.n, ∑ i : Fin M.n, Pi.single v (1 : ℝ) i = 1 := by
      intro v; simp [Pi.single_apply]
    have hp0_fun : (fun i : Fin 3 => v_plus (zhwtpRot3 m_rot i)) = p_ord (0 : Fin (k + 1)).castSucc := by
      funext i
      have hc : (0 : Fin (k + 1)).castSucc = 0 := rfl
      rw [hc, hp0_eq i]
    have hp1_fun : (fun i : Fin 3 =>
        if i = j_piv 0 then p_ord (0 : Fin (k + 1)).succ (j_piv 0)
        else v_plus (zhwtpRot3 m_rot i)) = p_ord (0 : Fin (k + 1)).succ := by
      funext i
      by_cases hij : i = j_piv 0
      · rw [hij, if_pos rfl]
      · rw [if_neg hij, ← hp0_eq i]
        have hc : (0 : Fin (k + 1)).castSucc = 0 := rfl
        rw [← hc]
        exact ((hp_piv 0).2.1 i hij).symm
    have htet0Set_eq : insert (p_ord (0 : Fin (k + 1)).succ (j_piv 0))
        (Finset.univ.image (fun i : Fin 3 => v_plus (zhwtpRot3 m_rot i))) =
        zhTetFinset (t_seq 0) := by
      rw [hp0_fun, (hp_piv 0).2.2]
    let N_sl : ℝ := ((k + 2 : ℕ) : ℝ)
    have hNsl_ge3 : (3 : ℝ) ≤ N_sl := by
      dsimp [N_sl]; exact_mod_cast (show 3 ≤ k + 2 by omega)
    have hNsl_pos : 0 < N_sl := by linarith
    have hNsl_ne : N_sl ≠ 0 := ne_of_gt hNsl_pos
    let sliceFwd : Fin (k + 1) → R3 → (Fin M.n → ℝ) := fun r u =>
      if r.val = 0 then
        Φ_0 (BraidClosure.mkR3 (u 0) (u 1) (N_sl * u 2))
      else
        let t := N_sl * u 2 - ((r.val + 1 : ℕ) : ℝ)
        (zhwtpWideMu u 0) • ((1 - t) • Pi.single (p_ord r.castSucc 0) (1 : ℝ) +
          t • Pi.single (p_ord r.succ 0) (1 : ℝ)) +
        (zhwtpWideMu u 1) • ((1 - t) • Pi.single (p_ord r.castSucc 1) (1 : ℝ) +
          t • Pi.single (p_ord r.succ 1) (1 : ℝ)) +
        (zhwtpWideMu u 2) • ((1 - t) • Pi.single (p_ord r.castSucc 2) (1 : ℝ) +
          t • Pi.single (p_ord r.succ 2) (1 : ℝ))
    have hCont_sliceFwd : ∀ r : Fin (k + 1), Continuous (sliceFwd r) := by
      intro r
      dsimp [sliceFwd]
      by_cases hr0 : r.val = 0
      · simp only [hr0, ↓reduceIte]
        exact hCont_Φ0.comp (hCont_mkR3 (hCont_coord 0) (hCont_coord 1) (continuous_const.mul (hCont_coord 2)))
      · simp only [hr0, ↓reduceIte]
        have hCt : Continuous (fun u : R3 => N_sl * u 2 - ((r.val + 1 : ℕ) : ℝ)) :=
          (continuous_const.mul (hCont_coord 2)).sub continuous_const
        have hTerm : ∀ i : Fin 3, Continuous (fun u : R3 =>
            (zhwtpWideMu u i) • ((1 - (N_sl * u 2 - ((r.val + 1 : ℕ) : ℝ))) •
              Pi.single (p_ord r.castSucc i) (1 : ℝ) +
              (N_sl * u 2 - ((r.val + 1 : ℕ) : ℝ)) • Pi.single (p_ord r.succ i) (1 : ℝ))) :=
          fun i => (hCont_mu i).smul
            (((continuous_const.sub hCt).smul continuous_const).add (hCt.smul continuous_const))
        exact ((hTerm 0).add (hTerm 1)).add (hTerm 2)
    let H_slab : Fin (k + 1) → Set R3 := fun r =>
      if r.val = 0 then {u : R3 | 0 ≤ N_sl * u 2 ∧ N_sl * u 2 ≤ 2}
      else {u : R3 | ((r.val + 1 : ℕ) : ℝ) ≤ N_sl * u 2 ∧ N_sl * u 2 ≤ ((r.val + 2 : ℕ) : ℝ)}
    have hClosed_Hslab : ∀ r : Fin (k + 1), IsClosed (H_slab r) := by
      intro r
      dsimp [H_slab]
      by_cases hr0 : r.val = 0 <;> simp only [hr0, ↓reduceIte]
      · exact (isClosed_le continuous_const (continuous_const.mul (hCont_coord 2))).inter
          (isClosed_le (continuous_const.mul (hCont_coord 2)) continuous_const)
      · exact (isClosed_le continuous_const (continuous_const.mul (hCont_coord 2))).inter
          (isClosed_le (continuous_const.mul (hCont_coord 2)) continuous_const)
    have hCont_add01 : Continuous (fun u : R3 => u 0 + u 1) :=
      (hCont_coord 0).add (hCont_coord 1)
    let G_closed : Set R3 := {u : R3 | -(1 / 12 : ℝ) ≤ u 0 ∧ -(1 / 12 : ℝ) ≤ u 1 ∧ u 0 + u 1 ≤ 13 / 12}
    have hClosed_G : IsClosed G_closed := by
      have hEq : G_closed = ({u : R3 | -(1 / 12 : ℝ) ≤ u 0} ∩ {u : R3 | -(1 / 12 : ℝ) ≤ u 1}) ∩
          {u : R3 | u 0 + u 1 ≤ 13 / 12} := by ext u; simp [G_closed, and_assoc]
      rw [hEq]
      exact ((isClosed_le continuous_const (hCont_coord 0)).inter
        (isClosed_le continuous_const (hCont_coord 1))).inter
        (isClosed_le hCont_add01 continuous_const)
    have hSeam_Fwd : ∀ (j : ℕ) (hj1 : j + 1 < k + 1) (u : R3),
        u ∈ G_closed → N_sl * u 2 = ((j + 2 : ℕ) : ℝ) →
        sliceFwd ⟨j, Nat.lt_of_succ_lt hj1⟩ u = sliceFwd ⟨j + 1, hj1⟩ u := by
      intro j hj1 u huG hz
      have hsucc_eq : (⟨j + 1, hj1⟩ : Fin (k + 1)).castSucc = (⟨j, Nat.lt_of_succ_lt hj1⟩ : Fin (k + 1)).succ :=
        Fin.ext rfl
      have hRHS : sliceFwd ⟨j + 1, hj1⟩ u =
          (zhwtpWideMu u 0) • Pi.single (p_ord (⟨j, Nat.lt_of_succ_lt hj1⟩ : Fin (k + 1)).succ 0) (1 : ℝ) +
          (zhwtpWideMu u 1) • Pi.single (p_ord (⟨j, Nat.lt_of_succ_lt hj1⟩ : Fin (k + 1)).succ 1) (1 : ℝ) +
          (zhwtpWideMu u 2) • Pi.single (p_ord (⟨j, Nat.lt_of_succ_lt hj1⟩ : Fin (k + 1)).succ 2) (1 : ℝ) := by
        dsimp only [sliceFwd]
        rw [if_neg (by omega)]
        simp only [hsucc_eq]
        have ht0 : N_sl * u 2 - ((j + 1 + 1 : ℕ) : ℝ) = 0 := by
          rw [hz]; push_cast; ring
        rw [ht0]
        simp
      rw [hRHS]
      by_cases hj0 : j = 0
      · subst hj0
        have hr0_eq : (⟨0, Nat.lt_of_succ_lt hj1⟩ : Fin (k + 1)) = 0 := rfl
        rw [hr0_eq]
        dsimp only [sliceFwd]
        simp only [Fin.val_zero, ↓reduceIte]
        let u' := BraidClosure.mkR3 (u 0) (u 1) (N_sl * u 2)
        have hu'_2 : u' 2 = 2 := by change N_sl * u 2 = 2; simpa using hz
        have hu'_D0 : u' ∈ {q : R3 | -(1 / 12 : ℝ) ≤ q 0 ∧ -(1 / 12 : ℝ) ≤ q 1 ∧
            q 0 + q 1 ≤ 13 / 12 ∧ 0 ≤ q 2 ∧ q 2 ≤ 2} :=
          ⟨huG.1, huG.2.1, huG.2.2, by rw [hu'_2]; norm_num, by rw [hu'_2]⟩
        have h2 := (hTet0_D0 u' hu'_D0).2.2.2.2.2.2 hu'_2
        have hmu_eq : ∀ i : Fin 3, zhwtpWideMu u' i = zhwtpWideMu u i := by
          intro i; rcases hFin3 i with rfl | rfl | rfl <;> rfl
        rw [h2, hmu_eq 0, hmu_eq 1, hmu_eq 2]
        have hp1_0 := congrFun hp1_fun 0
        have hp1_1 := congrFun hp1_fun 1
        have hp1_2 := congrFun hp1_fun 2
        dsimp only
        rw [hp1_0, hp1_1, hp1_2]
      · dsimp [sliceFwd]
        simp only [hj0, ↓reduceIte]
        have ht1 : N_sl * u 2 - ((j + 1 : ℕ) : ℝ) = 1 := by
          rw [hz]; push_cast; ring
        rw [ht1]
        simp
    let pasteFwd : ℕ → R3 → (Fin M.n → ℝ) := fun j =>
      Nat.rec (sliceFwd 0)
        (fun m prev =>
          if hm1 : m + 1 < k + 1 then
            fun u => if N_sl * u 2 ≤ ((m + 2 : ℕ) : ℝ) then prev u else sliceFwd ⟨m + 1, hm1⟩ u
          else prev) j
    let DomFwd : ℕ → Set R3 := fun j =>
      {u : R3 | u ∈ G_closed ∧ 0 ≤ N_sl * u 2 ∧ N_sl * u 2 ≤ ((j + 2 : ℕ) : ℝ)}
    have hPasteFwd_spec : ∀ (j : ℕ), j ≤ k →
        (∀ (r : Fin (k + 1)), r.val ≤ j → ∀ u ∈ G_closed ∩ H_slab r, pasteFwd j u = sliceFwd r u) ∧
        ContinuousOn (pasteFwd j) (DomFwd j) := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨fun r hr0 u _ => ?_, ?_⟩
        · have hr_eq : r = 0 := Fin.ext (Nat.eq_zero_of_le_zero hr0)
          rw [hr_eq]; rfl
        · exact (hCont_sliceFwd 0).continuousOn
      | succ m ih =>
        intro hm1_le
        have hm1_lt : m + 1 < k + 1 := by omega
        obtain ⟨hEval_m, hCont_m⟩ := ih (by omega)
        have hStep_def : ∀ u : R3, pasteFwd (m + 1) u =
            if N_sl * u 2 ≤ ((m + 2 : ℕ) : ℝ) then pasteFwd m u else sliceFwd ⟨m + 1, hm1_lt⟩ u :=
          fun u => congrFun (dif_pos hm1_lt) u
        have hEval_next : ∀ (r : Fin (k + 1)), r.val ≤ m + 1 →
            ∀ u ∈ G_closed ∩ H_slab r, pasteFwd (m + 1) u = sliceFwd r u := by
          intro r hr_le u ⟨huG, huH⟩
          rw [hStep_def u]
          by_cases hrm : r.val ≤ m
          · have hz_le : N_sl * u 2 ≤ ((m + 2 : ℕ) : ℝ) := by
              dsimp only [H_slab] at huH
              by_cases hr0 : r.val = 0
              · rw [if_pos hr0] at huH
                simp only [Set.mem_ofPred_eq] at huH
                have h2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m + 2 by omega)
                linarith [huH.2]
              · rw [if_neg hr0] at huH
                simp only [Set.mem_ofPred_eq] at huH
                have h2 : ((r.val + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
                  exact_mod_cast (show r.val + 2 ≤ m + 2 by omega)
                linarith [huH.2]
            rw [if_pos hz_le]
            exact hEval_m r hrm u ⟨huG, huH⟩
          · have hr_eq : r = ⟨m + 1, hm1_lt⟩ := Fin.ext (by dsimp; omega)
            rw [hr_eq] at huH ⊢
            dsimp only [H_slab] at huH
            rw [if_neg (by omega)] at huH
            simp only [Set.mem_ofPred_eq] at huH
            by_cases hz_le : N_sl * u 2 ≤ ((m + 2 : ℕ) : ℝ)
            · have hz_eq : N_sl * u 2 = ((m + 2 : ℕ) : ℝ) := by
                have hlo_m : ((m + 2 : ℕ) : ℝ) ≤ N_sl * u 2 := by
                  have hcast : ((m + 2 : ℕ) : ℝ) = ((m + 1 + 1 : ℕ) : ℝ) := by push_cast; ring
                  rw [hcast]; exact huH.1
                exact le_antisymm hz_le hlo_m
              have hu_Hm : u ∈ H_slab ⟨m, Nat.lt_of_succ_lt hm1_lt⟩ := by
                dsimp only [H_slab]
                by_cases hm0 : m = 0
                · rw [if_pos hm0]; simp only [Set.mem_ofPred_eq]
                  subst hm0; rw [hz_eq]; norm_num
                · rw [if_neg hm0]; simp only [Set.mem_ofPred_eq]
                  rw [hz_eq]; exact ⟨by exact_mod_cast (Nat.le_succ (m + 1)), le_rfl⟩
              rw [if_pos hz_le, hEval_m ⟨m, Nat.lt_of_succ_lt hm1_lt⟩ le_rfl u ⟨huG, hu_Hm⟩]
              exact hSeam_Fwd m hm1_lt u huG hz_eq
            · exact if_neg hz_le
        refine ⟨hEval_next, ?_⟩
        have hClosed_Dom : IsClosed (DomFwd m) :=
          hClosed_G.inter ((isClosed_le continuous_const (continuous_const.mul (hCont_coord 2))).inter
            (isClosed_le (continuous_const.mul (hCont_coord 2)) continuous_const))
        have hClosed_Top : IsClosed (G_closed ∩ H_slab ⟨m + 1, hm1_lt⟩) :=
          hClosed_G.inter (hClosed_Hslab _)
        have hUnion_Dom : DomFwd m ∪ (G_closed ∩ H_slab ⟨m + 1, hm1_lt⟩) = DomFwd (m + 1) := by
          ext u
          simp only [DomFwd, H_slab, Nat.add_one_ne_zero, ↓reduceIte, Set.mem_union,
            Set.mem_inter_iff, Set.mem_ofPred_eq]
          constructor
          · rintro (⟨hG, h0, h1⟩ | ⟨hG, h1, h2⟩)
            · refine ⟨hG, h0, le_trans h1 ?_⟩
              exact_mod_cast (Nat.le_succ (m + 2))
            · refine ⟨hG, le_trans ?_ h1, by simpa using h2⟩
              exact_mod_cast (Nat.zero_le (m + 2))
          · rintro ⟨hG, h0, h2⟩
            by_cases hmid : N_sl * u 2 ≤ ((m + 2 : ℕ) : ℝ)
            · exact Or.inl ⟨hG, h0, hmid⟩
            · exact Or.inr ⟨hG, le_of_lt (not_le.mp hmid), by simpa using h2⟩
        have hEq_left : Set.EqOn (pasteFwd (m + 1)) (pasteFwd m) (DomFwd m) := by
          intro u hu; rw [hStep_def u, if_pos hu.2.2]
        have hEq_right : Set.EqOn (pasteFwd (m + 1)) (sliceFwd ⟨m + 1, hm1_lt⟩)
            (G_closed ∩ H_slab ⟨m + 1, hm1_lt⟩) :=
          fun u hu => hEval_next ⟨m + 1, hm1_lt⟩ le_rfl u hu
        rw [← hUnion_Dom]
        exact (hCont_m.congr hEq_left).union_of_isClosed
          ((hCont_sliceFwd _).continuousOn.congr hEq_right) hClosed_Dom hClosed_Top
    let Φ_wide : R3 → (Fin M.n → ℝ) := pasteFwd k
    have hDomk_eq : DomFwd k = D_wide := by
      ext u
      simp only [DomFwd, G_closed, D_wide, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨h0, h1, h01⟩, hz0, hzk⟩
        have hu2_0 : 0 ≤ u 2 := nonneg_of_mul_nonneg_right hz0 hNsl_pos
        have hu2_1 : u 2 ≤ 1 := by
          have : N_sl * u 2 ≤ N_sl * 1 := by simpa [N_sl] using hzk
          exact le_of_mul_le_mul_left this hNsl_pos
        exact ⟨h0, h1, h01, hu2_0, hu2_1⟩
      · rintro ⟨h0, h1, h01, hu2_0, hu2_1⟩
        refine ⟨⟨h0, h1, h01⟩, mul_nonneg (le_of_lt hNsl_pos) hu2_0, ?_⟩
        calc N_sl * u 2 ≤ N_sl * 1 := mul_le_mul_of_nonneg_left hu2_1 (le_of_lt hNsl_pos)
          _ = ((k + 2 : ℕ) : ℝ) := by dsimp [N_sl]; ring
    have hCont_Φwide : ContinuousOn Φ_wide D_wide := by
      rw [← hDomk_eq]; exact (hPasteFwd_spec k le_rfl).2
    have hEval_Φwide : ∀ (r : Fin (k + 1)) (u : R3),
        u ∈ G_closed → u ∈ H_slab r → Φ_wide u = sliceFwd r u :=
      fun r u huG huH => (hPasteFwd_spec k le_rfl).1 r (Nat.le_of_lt_succ r.isLt) u ⟨huG, huH⟩
    have hSlabCover : ∀ (n_s : ℕ), 1 ≤ n_s → ∀ z : ℝ, 0 ≤ z → z ≤ ((n_s + 2 : ℕ) : ℝ) →
        z ≤ 2 ∨ ∃ m : ℕ, 1 ≤ m ∧ m ≤ n_s ∧ ((m + 1 : ℕ) : ℝ) ≤ z ∧ z ≤ ((m + 2 : ℕ) : ℝ) := by
      intro n_s
      induction n_s with
      | zero => intro h; omega
      | succ m' ih =>
        intro _ z hz0 hzhi
        by_cases hmid : z ≤ ((m' + 2 : ℕ) : ℝ)
        · by_cases hm0 : m' = 0
          · subst hm0; exact Or.inl (by simpa using hmid)
          · rcases ih (by omega) z hz0 hmid with h2 | ⟨m, hm1, hle, hlo, hhi⟩
            · exact Or.inl h2
            · exact Or.inr ⟨m, hm1, by omega, hlo, hhi⟩
        · exact Or.inr ⟨m' + 1, by omega, le_rfl, le_of_lt (not_le.mp hmid), by simpa using hzhi⟩
    have hDwide_slab : ∀ u ∈ D_wide, ∃ r : Fin (k + 1), u ∈ H_slab r := by
      intro u hu
      have hz0 : 0 ≤ N_sl * u 2 := mul_nonneg (le_of_lt hNsl_pos) hu.2.2.2.1
      have hzk : N_sl * u 2 ≤ ((k + 2 : ℕ) : ℝ) := by
        calc N_sl * u 2 ≤ N_sl * 1 := mul_le_mul_of_nonneg_left hu.2.2.2.2 (le_of_lt hNsl_pos)
          _ = ((k + 2 : ℕ) : ℝ) := by dsimp [N_sl]; ring
      rcases hSlabCover k hk1 (N_sl * u 2) hz0 hzk with h2 | ⟨m, hm1, hmk, hlo, hhi⟩
      · exact ⟨0, by dsimp [H_slab]; exact ⟨hz0, h2⟩⟩
      · refine ⟨⟨m, by omega⟩, ?_⟩
        dsimp [H_slab]
        rw [if_neg (by omega)]
        exact ⟨hlo, hhi⟩
    have hTetR_eval : ∀ (r : Fin (k + 1)),
        let c_r := p_ord r.castSucc (j_piv r)
        let d_r := p_ord r.succ (j_piv r)
        (∀ i : Fin 3, d_r ≠ p_ord r.castSucc i) ∧
        (∀ w : Fin M.n → ℝ, (∀ v ∉ zhTetFinset (t_seq r), w v = 0) →
          w = w (p_ord r.castSucc 0) • Pi.single (p_ord r.castSucc 0) (1 : ℝ) +
              w (p_ord r.castSucc 1) • Pi.single (p_ord r.castSucc 1) (1 : ℝ) +
              w (p_ord r.castSucc 2) • Pi.single (p_ord r.castSucc 2) (1 : ℝ) +
              w d_r • Pi.single d_r (1 : ℝ) ∧
          ∑ v : Fin M.n, w v =
            w (p_ord r.castSucc 0) + w (p_ord r.castSucc 1) + w (p_ord r.castSucc 2) + w d_r) := by
      intro r c_r d_r
      have hd_not : d_r ∉ Finset.univ.image (p_ord r.castSucc) := (hp_piv r).1
      have hd_ne : ∀ i : Fin 3, d_r ≠ p_ord r.castSucc i := fun i h =>
        hd_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)
      have h01 : p_ord r.castSucc 0 ≠ p_ord r.castSucc 1 := fun h => by have := hp_inj _ h; omega
      have h02 : p_ord r.castSucc 0 ≠ p_ord r.castSucc 2 := fun h => by have := hp_inj _ h; omega
      have h12 : p_ord r.castSucc 1 ≠ p_ord r.castSucc 2 := fun h => by have := hp_inj _ h; omega
      refine ⟨hd_ne, fun w hw_out => ?_⟩
      have hEq : w = w (p_ord r.castSucc 0) • Pi.single (p_ord r.castSucc 0) (1 : ℝ) +
          w (p_ord r.castSucc 1) • Pi.single (p_ord r.castSucc 1) (1 : ℝ) +
          w (p_ord r.castSucc 2) • Pi.single (p_ord r.castSucc 2) (1 : ℝ) +
          w d_r • Pi.single d_r (1 : ℝ) := by
        funext v
        by_cases hvd : v = d_r
        · subst hvd
          simp [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne (hd_ne 0), Pi.single_eq_of_ne (hd_ne 1), Pi.single_eq_of_ne (hd_ne 2)]
        · by_cases hvp : ∃ i : Fin 3, v = p_ord r.castSucc i
          · rcases hvp with ⟨i, rfl⟩
            rcases hFin3 i with rfl | rfl | rfl
            · simp [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01,
                Pi.single_eq_of_ne h02, Pi.single_eq_of_ne (hd_ne 0).symm]
            · simp [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01.symm,
                Pi.single_eq_of_ne h12, Pi.single_eq_of_ne (hd_ne 1).symm]
            · simp [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne h02.symm,
                Pi.single_eq_of_ne h12.symm, Pi.single_eq_of_ne (hd_ne 2).symm]
          · push_neg at hvp
            have hv_not : v ∉ zhTetFinset (t_seq r) := by
              rw [(hp_piv r).2.2]
              intro hmem
              rcases Finset.mem_insert.mp hmem with h1 | h2
              · exact hvd h1
              · rcases Finset.mem_image.mp h2 with ⟨i, _, hi⟩
                exact hvp i hi.symm
            rw [hw_out v hv_not]
            simp [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (hvp 0),
              Pi.single_eq_of_ne (hvp 1), Pi.single_eq_of_ne (hvp 2), Pi.single_eq_of_ne hvd]
      refine ⟨hEq, ?_⟩
      conv_lhs => rw [hEq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        hSum_single, mul_one]
    have hSliceGe1_eval : ∀ (r : Fin (k + 1)), r.val ≠ 0 → ∀ (u : R3),
        let t := N_sl * u 2 - ((r.val + 1 : ℕ) : ℝ)
        let c_r := p_ord r.castSucc (j_piv r)
        let d_r := p_ord r.succ (j_piv r)
        (∀ i : Fin 3, i ≠ j_piv r → sliceFwd r u (p_ord r.castSucc i) = zhwtpWideMu u i) ∧
        sliceFwd r u c_r = (1 - t) * zhwtpWideMu u (j_piv r) ∧
        sliceFwd r u d_r = t * zhwtpWideMu u (j_piv r) ∧
        (∀ v ∉ zhTetFinset (t_seq r), sliceFwd r u v = 0) := by
      intro r hr0 u t c_r d_r
      have hd_ne : ∀ i : Fin 3, d_r ≠ p_ord r.castSucc i := (hTetR_eval r).1
      have h01 : p_ord r.castSucc 0 ≠ p_ord r.castSucc 1 := fun h => by have := hp_inj _ h; omega
      have h02 : p_ord r.castSucc 0 ≠ p_ord r.castSucc 2 := fun h => by have := hp_inj _ h; omega
      have h12 : p_ord r.castSucc 1 ≠ p_ord r.castSucc 2 := fun h => by have := hp_inj _ h; omega
      have hp_succ_eq : ∀ i : Fin 3, p_ord r.succ i =
          if i = j_piv r then d_r else p_ord r.castSucc i := by
        intro i
        by_cases hij : i = j_piv r
        · rw [hij, if_pos rfl]
        · rw [if_neg hij]; exact (hp_piv r).2.1 i hij
      have hExpand : sliceFwd r u =
          (if (0 : Fin 3) = j_piv r then (1 - t) * zhwtpWideMu u 0 else zhwtpWideMu u 0) •
            Pi.single (p_ord r.castSucc 0) (1 : ℝ) +
          (if (1 : Fin 3) = j_piv r then (1 - t) * zhwtpWideMu u 1 else zhwtpWideMu u 1) •
            Pi.single (p_ord r.castSucc 1) (1 : ℝ) +
          (if (2 : Fin 3) = j_piv r then (1 - t) * zhwtpWideMu u 2 else zhwtpWideMu u 2) •
            Pi.single (p_ord r.castSucc 2) (1 : ℝ) +
          (t * zhwtpWideMu u (j_piv r)) • Pi.single d_r (1 : ℝ) := by
        dsimp [sliceFwd]
        simp only [hr0, ↓reduceIte, hp_succ_eq]
        rcases hFin3 (j_piv r) with hj | hj | hj <;>
          rw [hj] <;>
          funext v <;>
          simp only [↓reduceIte, one_ne_zero, zero_ne_one, Fin.reduceEq,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
          ring
      have hd_at : ∀ i : Fin 3, (Pi.single d_r (1 : ℝ) : Fin M.n → ℝ) (p_ord r.castSucc i) = 0 :=
        fun i => by simp [Pi.single_eq_of_ne (hd_ne i).symm]
      have hc_at : ∀ i : Fin 3, (Pi.single (p_ord r.castSucc i) (1 : ℝ) : Fin M.n → ℝ) d_r = 0 :=
        fun i => by simp [Pi.single_eq_of_ne (hd_ne i)]
      refine ⟨fun i hij => ?_, ?_, ?_, fun v hv => ?_⟩
      · rw [hExpand]
        rcases hFin3 (j_piv r) with hj | hj | hj <;> rw [hj] at hij ⊢ <;>
          rcases hFin3 i with rfl | rfl | rfl <;>
          (try exact False.elim (hij rfl)) <;>
          simp [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h01.symm,
            Pi.single_eq_of_ne h02, Pi.single_eq_of_ne h02.symm,
            Pi.single_eq_of_ne h12, Pi.single_eq_of_ne h12.symm, hd_at]
      · dsimp [c_r]
        rw [hExpand]
        rcases hFin3 (j_piv r) with hj | hj | hj <;> rw [hj] <;>
          simp [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h01.symm,
            Pi.single_eq_of_ne h02, Pi.single_eq_of_ne h02.symm,
            Pi.single_eq_of_ne h12, Pi.single_eq_of_ne h12.symm, hd_at]
      · rw [hExpand]
        rcases hFin3 (j_piv r) with hj | hj | hj <;> rw [hj] <;>
          simp [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, hc_at]
      · rw [hExpand]
        rw [(hp_piv r).2.2] at hv
        have hvd : v ≠ d_r := fun h => hv (h ▸ Finset.mem_insert_self _ _)
        have hvp_ne : ∀ i : Fin 3, v ≠ p_ord r.castSucc i := fun i h =>
          hv (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩))
        have hvp : ∀ i : Fin 3, (Pi.single (p_ord r.castSucc i) (1 : ℝ) : Fin M.n → ℝ) v = 0 :=
          fun i => by simp [Pi.single_eq_of_ne (hvp_ne i)]
        have hvd0 : (Pi.single d_r (1 : ℝ) : Fin M.n → ℝ) v = 0 := by simp [Pi.single_eq_of_ne hvd]
        rcases hFin3 (j_piv r) with hj | hj | hj <;> rw [hj] <;>
          simp [Pi.add_apply, Pi.smul_apply, hvp, hvd0]
    let K_col : Fin (k + 1) → Set (Fin M.n → ℝ) := fun r =>
      {w ∈ zhSimplexCarrier M.n (zhTetFinset (t_seq r)) |
        (∀ i : Fin 3, i ≠ j_piv r → (1 / 16 : ℝ) ≤ w (p_ord r.castSucc i)) ∧
        (1 / 16 : ℝ) ≤ w (p_ord r.castSucc (j_piv r)) + w (p_ord r.succ (j_piv r))}
    let Ω_col : Fin (k + 1) → Set (Fin M.n → ℝ) := fun r =>
      {w : Fin M.n → ℝ |
        (∀ i : Fin 3, i ≠ j_piv r → (1 / 16 : ℝ) < w (p_ord r.castSucc i)) ∧
        (1 / 16 : ℝ) < w (p_ord r.castSucc (j_piv r)) + w (p_ord r.succ (j_piv r))}
    have hClosed_Simp : ∀ s : Finset (Fin M.n), IsClosed (zhSimplexCarrier M.n s) := by
      intro s
      have hEq : zhSimplexCarrier M.n s =
          (⋂ i : Fin M.n, {w : Fin M.n → ℝ | 0 ≤ w i}) ∩
          {w : Fin M.n → ℝ | ∑ i : Fin M.n, w i = 1} ∩
          (⋂ i : Fin M.n, {w : Fin M.n → ℝ | i ∉ s → w i = 0}) := by
        ext w; simp [zhSimplexCarrier, and_assoc]
      rw [hEq]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)).inter
        (isClosed_iInter fun i => ?_)
      by_cases his : i ∈ s
      · have h1 : {w : Fin M.n → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [his]
        rw [h1]; exact isClosed_univ
      · have h1 : {w : Fin M.n → ℝ | i ∉ s → w i = 0} = {w : Fin M.n → ℝ | w i = 0} := by
          ext w; simp [his]
        rw [h1]; exact isClosed_eq (continuous_apply i) continuous_const
    have hClosed_Kcol : ∀ r : Fin (k + 1), IsClosed (K_col r) := by
      intro r
      have hEq : K_col r = zhSimplexCarrier M.n (zhTetFinset (t_seq r)) ∩
          (⋂ i : Fin 3, {w : Fin M.n → ℝ | i ≠ j_piv r → (1 / 16 : ℝ) ≤ w (p_ord r.castSucc i)}) ∩
          {w : Fin M.n → ℝ |
            (1 / 16 : ℝ) ≤ w (p_ord r.castSucc (j_piv r)) + w (p_ord r.succ (j_piv r))} := by
        ext w; simp only [K_col, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]; tauto
      rw [hEq]
      refine ((hClosed_Simp _).inter (isClosed_iInter fun i => ?_)).inter
        (isClosed_le continuous_const ((continuous_apply _).add (continuous_apply _)))
      by_cases hij : i ≠ j_piv r
      · have h1 : {w : Fin M.n → ℝ | i ≠ j_piv r → (1 / 16 : ℝ) ≤ w (p_ord r.castSucc i)} =
            {w : Fin M.n → ℝ | (1 / 16 : ℝ) ≤ w (p_ord r.castSucc i)} := by ext w; simp [hij]
        rw [h1]; exact isClosed_le continuous_const (continuous_apply _)
      · have h1 : {w : Fin M.n → ℝ | i ≠ j_piv r → (1 / 16 : ℝ) ≤ w (p_ord r.castSucc i)} =
            Set.univ := by ext w; simp [hij]
        rw [h1]; exact isClosed_univ
    have hOpen_Ωcol : ∀ r : Fin (k + 1), IsOpen (Ω_col r) := by
      intro r
      have hEq : Ω_col r =
          (⋂ i : Fin 3, {w : Fin M.n → ℝ | i ≠ j_piv r → (1 / 16 : ℝ) < w (p_ord r.castSucc i)}) ∩
          {w : Fin M.n → ℝ |
            (1 / 16 : ℝ) < w (p_ord r.castSucc (j_piv r)) + w (p_ord r.succ (j_piv r))} := by
        ext w; simp only [Ω_col, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      rw [hEq]
      refine (isOpen_iInter_of_finite fun i => ?_).inter
        (isOpen_lt continuous_const ((continuous_apply _).add (continuous_apply _)))
      by_cases hij : i ≠ j_piv r
      · have h1 : {w : Fin M.n → ℝ | i ≠ j_piv r → (1 / 16 : ℝ) < w (p_ord r.castSucc i)} =
            {w : Fin M.n → ℝ | (1 / 16 : ℝ) < w (p_ord r.castSucc i)} := by ext w; simp [hij]
        rw [h1]; exact isOpen_lt continuous_const (continuous_apply _)
      · have h1 : {w : Fin M.n → ℝ | i ≠ j_piv r → (1 / 16 : ℝ) < w (p_ord r.castSucc i)} =
            Set.univ := by ext w; simp [hij]
        rw [h1]; exact isOpen_univ
    have hK0_eq : K_col 0 =
        {w ∈ zhSimplexCarrier M.n
          (insert (p_ord (0 : Fin (k + 1)).succ (j_piv 0))
            (Finset.univ.image (fun i : Fin 3 => v_plus (zhwtpRot3 m_rot i)))) |
          (∀ i : Fin 3, i ≠ j_piv 0 → (1 / 16 : ℝ) ≤ w (v_plus (zhwtpRot3 m_rot i))) ∧
          (1 / 16 : ℝ) ≤ w (v_plus (zhwtpRot3 m_rot (j_piv 0))) +
            w (p_ord (0 : Fin (k + 1)).succ (j_piv 0))} := by
      rw [htet0Set_eq]
      ext w
      simp only [K_col, Set.mem_ofPred_eq]
      have hc : (0 : Fin (k + 1)).castSucc = 0 := rfl
      simp only [hc, hp0_eq]
    let Ψ_loc : Fin (k + 1) → (Fin M.n → ℝ) → R3 := fun r w =>
      if r.val = 0 then
        let q := Ψ_0 w
        BraidClosure.mkR3 (q 0) (q 1) (q 2 / N_sl)
      else
        let c_r := p_ord r.castSucc (j_piv r)
        let d_r := p_ord r.succ (j_piv r)
        let s_cd := w c_r + w d_r
        let t := w d_r / s_cd
        let μ : Fin 3 → ℝ := fun i => if i = j_piv r then s_cd else w (p_ord r.castSucc i)
        BraidClosure.mkR3 (2 * (μ 1 - 1 / 6)) (2 * (μ 2 - 1 / 6)) ((((r.val + 1 : ℕ) : ℝ) + t) / N_sl)
    have hCont_Ψloc : ∀ r : Fin (k + 1), ContinuousOn (Ψ_loc r) (K_col r) := by
      intro r
      dsimp [Ψ_loc]
      by_cases hr0 : r.val = 0
      · have hr_eq : r = 0 := Fin.ext hr0
        rw [hr_eq]
        simp only [Fin.val_zero, ↓reduceIte]
        rw [continuousOn_iff_continuous_domRestrict]
        have hCont0 : ContinuousOn Ψ_0 (K_col 0) := by rw [hK0_eq]; exact hCont_Ψ0
        have hCont_q : Continuous (fun w : ↥(K_col 0) => Ψ_0 w.1) :=
          hCont0.comp_continuous continuous_subtype_val (fun w => w.2)
        exact hCont_mkR3
          ((hCont_coord 0).comp hCont_q)
          ((hCont_coord 1).comp hCont_q)
          (((hCont_coord 2).comp hCont_q).div_const N_sl)
      · simp only [hr0, ↓reduceIte]
        rw [continuousOn_iff_continuous_domRestrict]
        let c_r := p_ord r.castSucc (j_piv r)
        let d_r := p_ord r.succ (j_piv r)
        have hCont_w : ∀ v : Fin M.n, Continuous (fun w : ↥(K_col r) => w.1 v) :=
          fun v => (continuous_apply v).comp continuous_subtype_val
        have hs_ne : ∀ w : ↥(K_col r), w.1 c_r + w.1 d_r ≠ 0 := by
          intro w; have := w.2.2.2; linarith
        have hCs : Continuous (fun w : ↥(K_col r) => w.1 c_r + w.1 d_r) :=
          (hCont_w c_r).add (hCont_w d_r)
        have hCt : Continuous (fun w : ↥(K_col r) => w.1 d_r / (w.1 c_r + w.1 d_r)) :=
          (hCont_w d_r).div hCs hs_ne
        have hCμ : ∀ i : Fin 3, Continuous (fun w : ↥(K_col r) =>
            if i = j_piv r then w.1 c_r + w.1 d_r else w.1 (p_ord r.castSucc i)) := by
          intro i
          by_cases hij : i = j_piv r
          · simp only [hij, ↓reduceIte]; exact hCs
          · simp only [hij, ↓reduceIte]; exact hCont_w _
        exact hCont_mkR3
          (continuous_const.mul ((hCμ 1).sub continuous_const))
          (continuous_const.mul ((hCμ 2).sub continuous_const))
          ((continuous_const.add hCt).div_const N_sl)
    have hKcol_inter : ∀ (a b : Fin (k + 1)) (w : Fin M.n → ℝ),
        a.val < b.val → w ∈ K_col a → w ∈ K_col b →
        a.val + 1 = b.val ∧
        w (p_ord a.castSucc (j_piv a)) = 0 ∧
        w (p_ord b.succ (j_piv b)) = 0 ∧
        Ψ_loc a w = Ψ_loc b w := by
      intro a b w hab hwa hwb
      have hiso_a := hIso a w (t_seq b) (htseq_mem b) hwa.1
        (fun i hij => lt_of_lt_of_le (by norm_num) (hwa.2.1 i hij))
        (lt_of_lt_of_le (by norm_num) hwa.2.2) hwb.1
      rcases hiso_a with hEq | ⟨a_prev, hprev, ht_eq, _, _⟩ | ⟨a_next, hnext, ht_eq, hwc_a, _⟩
      · have := Fin.mk.inj (hInj_tseq hEq); omega
      · have := Fin.mk.inj (hInj_tseq ht_eq); omega
      · have hb_eq : b = a_next := hInj_tseq ht_eq
        have hab1 : a.val + 1 = b.val := by rw [hb_eq, ← hnext]
        have hiso_b := hIso b w (t_seq a) (htseq_mem a) hwb.1
          (fun i hij => lt_of_lt_of_le (by norm_num) (hwb.2.1 i hij))
          (lt_of_lt_of_le (by norm_num) hwb.2.2) hwa.1
        have hwd_b : w (p_ord b.succ (j_piv b)) = 0 := by
          rcases hiso_b with hEq2 | ⟨b_prev, _, ht_eq2, hwd2, _⟩ | ⟨b_next, hnext2, ht_eq2, _, _⟩
          · have := Fin.mk.inj (hInj_tseq hEq2); omega
          · exact hwd2
          · have := Fin.mk.inj (hInj_tseq ht_eq2); omega
        refine ⟨hab1, hwc_a, hwd_b, ?_⟩
        have hb_cast : b.castSucc = a.succ := Fin.ext (by simp [← hab1])
        have hb_ne0 : b.val ≠ 0 := by omega
        have hΨb : Ψ_loc b w =
            BraidClosure.mkR3 (2 * (w (p_ord a.succ 1) - 1 / 6)) (2 * (w (p_ord a.succ 2) - 1 / 6))
              (((a.val + 2 : ℕ) : ℝ) / N_sl) := by
          dsimp [Ψ_loc]
          simp only [hb_ne0, ↓reduceIte, hwd_b, add_zero, zero_div, hb_cast]
          have hnum : ((b.val + 1 : ℕ) : ℝ) = ((a.val + 2 : ℕ) : ℝ) := by
            exact_mod_cast (show b.val + 1 = a.val + 2 by omega)
          rw [hnum]
          ext m; rcases hFin3 m with rfl | rfl | rfl
          · change 2 * ((if (1 : Fin 3) = j_piv b then w (p_ord a.succ (j_piv b))
                else w (p_ord a.succ 1)) - 1 / 6) = 2 * (w (p_ord a.succ 1) - 1 / 6)
            by_cases h1 : (1 : Fin 3) = j_piv b
            · rw [h1, if_pos rfl]
            · rw [if_neg h1]
          · change 2 * ((if (2 : Fin 3) = j_piv b then w (p_ord a.succ (j_piv b))
                else w (p_ord a.succ 2)) - 1 / 6) = 2 * (w (p_ord a.succ 2) - 1 / 6)
            by_cases h2 : (2 : Fin 3) = j_piv b
            · rw [h2, if_pos rfl]
            · rw [if_neg h2]
          · rfl
        rw [hΨb]
        by_cases ha0 : a.val = 0
        · have ha_eq : a = 0 := Fin.ext ha0
          rw [ha_eq] at hwc_a hwa ⊢
          dsimp only [Ψ_loc]
          simp only [Fin.val_zero, ↓reduceIte]
          rw [hK0_eq] at hwa
          have hwc0' : w (v_plus (zhwtpRot3 m_rot (j_piv 0))) = 0 := by
            have hc : (0 : Fin (k + 1)).castSucc = 0 := rfl
            rw [hc, hp0_eq] at hwc_a
            exact hwc_a
          have hΨ0_eq := (hTet0_K0 w hwa).2.2.2 hwc0'
          have hp1_1 := congrFun hp1_fun 1
          have hp1_2 := congrFun hp1_fun 2
          dsimp only at hΨ0_eq
          rw [hp1_1, hp1_2] at hΨ0_eq
          rw [hΨ0_eq]
          ext m; rcases hFin3 m with rfl | rfl | rfl <;> simp [BraidClosure.mkR3]
        · dsimp [Ψ_loc]
          simp only [ha0, ↓reduceIte, hwc_a, zero_add]
          have hwd_pos : 0 < w (p_ord a.succ (j_piv a)) := by
            have := hwa.2.2; linarith
          rw [div_self (ne_of_gt hwd_pos)]
          have hμ_a : ∀ i : Fin 3,
              (if i = j_piv a then w (p_ord a.succ (j_piv a)) else w (p_ord a.castSucc i)) =
              w (p_ord a.succ i) := by
            intro i
            by_cases hij : i = j_piv a
            · rw [hij, if_pos rfl]
            · rw [if_neg hij, (hp_piv a).2.1 i hij]
          ext m; rcases hFin3 m with rfl | rfl | rfl
          · change 2 * (_ - 1 / 6) = 2 * (_ - 1 / 6); rw [hμ_a 1]
          · change 2 * (_ - 1 / 6) = 2 * (_ - 1 / 6); rw [hμ_a 2]
          · change (((a.val + 1 : ℕ) : ℝ) + 1) / N_sl = ((a.val + 2 : ℕ) : ℝ) / N_sl
            push_cast; ring
    let pasteInv : ℕ → (Fin M.n → ℝ) → R3 := fun j =>
      Nat.rec (Ψ_loc 0)
        (fun m prev =>
          if hm1 : m + 1 < k + 1 then
            fun w => if w ∈ K_col ⟨m + 1, hm1⟩ then Ψ_loc ⟨m + 1, hm1⟩ w else prev w
          else prev) j
    let K_pref : ℕ → Set (Fin M.n → ℝ) := fun j =>
      ⋃ (r : Fin (k + 1)) (_ : r.val ≤ j), K_col r
    have hClosed_Kpref : ∀ j : ℕ, IsClosed (K_pref j) := by
      intro j
      refine isClosed_iUnion_of_finite (fun r => ?_)
      by_cases hrj : r.val ≤ j
      · have hEq : (⋃ (_ : r.val ≤ j), K_col r) = K_col r := by ext w; simp [hrj]
        rw [hEq]; exact hClosed_Kcol r
      · have hEq : (⋃ (_ : r.val ≤ j), K_col r) = ∅ := by ext w; simp [hrj]
        rw [hEq]; exact isClosed_empty
    have hPasteInv_spec : ∀ (j : ℕ), j ≤ k →
        (∀ (r : Fin (k + 1)), r.val ≤ j → ∀ w ∈ K_col r, pasteInv j w = Ψ_loc r w) ∧
        ContinuousOn (pasteInv j) (K_pref j) := by
      intro j
      induction j with
      | zero =>
        intro _
        have hK0_pref : K_pref 0 = K_col 0 := by
          ext w
          simp only [K_pref, Set.mem_iUnion, Nat.le_zero]
          constructor
          · rintro ⟨r, hr0, hw⟩
            have hr_eq : r = 0 := Fin.ext hr0
            rwa [← hr_eq]
          · intro hw; exact ⟨0, rfl, hw⟩
        refine ⟨fun r hr0 w _ => ?_, ?_⟩
        · have hr_eq : r = 0 := Fin.ext (Nat.eq_zero_of_le_zero hr0)
          rw [hr_eq]; rfl
        · rw [hK0_pref]; exact hCont_Ψloc 0
      | succ m ih =>
        intro hm1_le
        have hm1_lt : m + 1 < k + 1 := by omega
        obtain ⟨hEval_m, hCont_m⟩ := ih (by omega)
        have hStep_def : ∀ w : Fin M.n → ℝ, pasteInv (m + 1) w =
            if w ∈ K_col ⟨m + 1, hm1_lt⟩ then Ψ_loc ⟨m + 1, hm1_lt⟩ w else pasteInv m w :=
          fun w => congrFun (dif_pos hm1_lt) w
        have hEval_next : ∀ (r : Fin (k + 1)), r.val ≤ m + 1 →
            ∀ w ∈ K_col r, pasteInv (m + 1) w = Ψ_loc r w := by
          intro r hr_le w hwr
          rw [hStep_def w]
          by_cases hrm : r.val ≤ m
          · by_cases hw_top : w ∈ K_col ⟨m + 1, hm1_lt⟩
            · rw [if_pos hw_top]
              exact ((hKcol_inter r ⟨m + 1, hm1_lt⟩ w (by dsimp; omega) hwr hw_top).2.2.2).symm
            · rw [if_neg hw_top]; exact hEval_m r hrm w hwr
          · have hr_eq : r = ⟨m + 1, hm1_lt⟩ := Fin.ext (by dsimp; omega)
            rw [hr_eq] at hwr ⊢
            exact if_pos hwr
        refine ⟨hEval_next, ?_⟩
        have hUnion_K : K_pref m ∪ K_col ⟨m + 1, hm1_lt⟩ = K_pref (m + 1) := by
          ext w
          simp only [K_pref, Set.mem_union, Set.mem_iUnion]
          constructor
          · rintro (⟨r, hrm, hw⟩ | hw_top)
            · exact ⟨r, by omega, hw⟩
            · exact ⟨⟨m + 1, hm1_lt⟩, le_rfl, hw_top⟩
          · rintro ⟨r, hrm1, hw⟩
            by_cases hrm : r.val ≤ m
            · exact Or.inl ⟨r, hrm, hw⟩
            · have hr_eq : r = ⟨m + 1, hm1_lt⟩ := Fin.ext (by dsimp; omega)
              rw [hr_eq] at hw
              exact Or.inr hw
        have hEq_left : Set.EqOn (pasteInv (m + 1)) (pasteInv m) (K_pref m) := by
          intro w hw
          simp only [K_pref, Set.mem_iUnion] at hw
          rcases hw with ⟨r, hrm, hwr⟩
          rw [hEval_next r (by omega) w hwr, hEval_m r hrm w hwr]
        have hEq_right : Set.EqOn (pasteInv (m + 1)) (Ψ_loc ⟨m + 1, hm1_lt⟩) (K_col ⟨m + 1, hm1_lt⟩) :=
          fun w hw => hEval_next ⟨m + 1, hm1_lt⟩ le_rfl w hw
        rw [← hUnion_K]
        exact (hCont_m.congr hEq_left).union_of_isClosed
          ((hCont_Ψloc _).congr hEq_right) (hClosed_Kpref m) (hClosed_Kcol _)
    let K_tube : Set (Fin M.n → ℝ) := ⋃ r : Fin (k + 1), K_col r
    let Ψ_inv : (Fin M.n → ℝ) → R3 := pasteInv k
    have hKpref_k : K_pref k = K_tube := by
      ext w
      simp only [K_pref, K_tube, Set.mem_iUnion]
      exact ⟨fun ⟨r, _, hw⟩ => ⟨r, hw⟩, fun ⟨r, hw⟩ => ⟨r, Nat.le_of_lt_succ r.isLt, hw⟩⟩
    have hClosed_Ktube : IsClosed K_tube := by
      rw [← hKpref_k]; exact hClosed_Kpref k
    have hCont_Ψinv : ContinuousOn Ψ_inv K_tube := by
      rw [← hKpref_k]; exact (hPasteInv_spec k le_rfl).2
    have hEval_Ψinv : ∀ (r : Fin (k + 1)) (w : Fin M.n → ℝ),
        w ∈ K_col r → Ψ_inv w = Ψ_loc r w :=
      fun r w hw => (hPasteInv_spec k le_rfl).1 r (Nat.le_of_lt_succ r.isLt) w hw
    let W_tube : Set (Fin M.n → ℝ) :=
      ⋃ r : Fin (k + 1), (zhSimplexCarrier M.n (zhTetFinset (t_seq r)) ∩ Ω_col r)
    have hWtube_sub_Ktube : W_tube ⊆ K_tube := by
      rintro w hw
      simp only [W_tube, Set.mem_iUnion] at hw
      rcases hw with ⟨r, hw_simp, hw_om⟩
      exact Set.mem_iUnion.mpr ⟨r, hw_simp,
        fun i hij => le_of_lt (hw_om.1 i hij), le_of_lt hw_om.2⟩
    have hFwd_Dwide : ∀ u ∈ D_wide,
        Φ_wide u ∈ W_tube ∧ Ψ_inv (Φ_wide u) = u := by
      intro u hu
      have huG : u ∈ G_closed := ⟨hu.1, hu.2.1, hu.2.2.1⟩
      have hμ_ge8 : ∀ i : Fin 3, (1 / 8 : ℝ) ≤ zhwtpWideMu u i := by
        intro i; rcases hFin3 i with rfl | rfl | rfl <;> dsimp [zhwtpWideMu] <;>
          linarith [hu.1, hu.2.1, hu.2.2.1]
      obtain ⟨r, huH⟩ := hDwide_slab u hu
      have hΦ_eq : Φ_wide u = sliceFwd r u := hEval_Φwide r u huG huH
      by_cases hr0 : r.val = 0
      · have hr_eq : r = 0 := Fin.ext hr0
        rw [hr_eq] at huH hΦ_eq
        dsimp [H_slab] at huH
        let u' := BraidClosure.mkR3 (u 0) (u 1) (N_sl * u 2)
        have hu'_D0 : u' ∈ {q : R3 | -(1 / 12 : ℝ) ≤ q 0 ∧ -(1 / 12 : ℝ) ≤ q 1 ∧
            q 0 + q 1 ≤ 13 / 12 ∧ 0 ≤ q 2 ∧ q 2 ≤ 2} :=
          ⟨hu.1, hu.2.1, hu.2.2.1, huH.1, huH.2⟩
        have hd0 := hTet0_D0 u' hu'_D0
        have hΦ_u' : Φ_wide u = Φ_0 u' := by rw [hΦ_eq]; rfl
        have hMem_K0 : Φ_wide u ∈ K_col 0 := by
          rw [hK0_eq, hΦ_u']; exact hd0.1
        have hMem_W0 : Φ_wide u ∈ zhSimplexCarrier M.n (zhTetFinset (t_seq 0)) ∩ Ω_col 0 := by
          refine ⟨hMem_K0.1, ?_, ?_⟩
          · intro i hij
            have hc : (0 : Fin (k + 1)).castSucc = 0 := rfl
            rw [hc, hp0_eq i, hΦ_u']
            exact hd0.2.1 i hij
          · have hc : (0 : Fin (k + 1)).castSucc = 0 := rfl
            rw [hc, hp0_eq (j_piv 0), hΦ_u']
            exact hd0.2.2.1
        refine ⟨Set.mem_iUnion.mpr ⟨0, hMem_W0⟩, ?_⟩
        rw [hEval_Ψinv 0 (Φ_wide u) hMem_K0]
        dsimp only [Ψ_loc]
        simp only [Fin.val_zero, ↓reduceIte]
        rw [hΦ_u', hd0.2.2.2.1]
        ext m; rcases hFin3 m with rfl | rfl | rfl
        · rfl
        · rfl
        · change (N_sl * u 2) / N_sl = u 2
          exact mul_div_cancel_left₀ (u 2) hNsl_ne
      · dsimp only [H_slab] at huH
        rw [if_neg hr0] at huH
        simp only [Set.mem_ofPred_eq] at huH
        let t := N_sl * u 2 - ((r.val + 1 : ℕ) : ℝ)
        have ht0 : 0 ≤ t := by dsimp [t]; linarith [huH.1]
        have ht1 : t ≤ 1 := by
          dsimp [t]
          have : ((r.val + 2 : ℕ) : ℝ) = ((r.val + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          linarith [huH.2]
        obtain ⟨hEv_sh, hEv_c, hEv_d, hEv_out⟩ := hSliceGe1_eval r hr0 u
        have hMem_simp : sliceFwd r u ∈ zhSimplexCarrier M.n (zhTetFinset (t_seq r)) := by
          refine ⟨fun v => ?_, ?_, hEv_out⟩
          · by_cases hvd : v = p_ord r.succ (j_piv r)
            · rw [hvd, hEv_d]
              exact mul_nonneg ht0 (le_trans (by norm_num) (hμ_ge8 _))
            · by_cases hvp : ∃ i : Fin 3, v = p_ord r.castSucc i
              · rcases hvp with ⟨i, rfl⟩
                by_cases hij : i = j_piv r
                · rw [hij, hEv_c]
                  exact mul_nonneg (by linarith) (le_trans (by norm_num) (hμ_ge8 _))
                · rw [hEv_sh i hij]; linarith [hμ_ge8 i]
              · push_neg at hvp
                have hv_not : v ∉ zhTetFinset (t_seq r) := by
                  rw [(hp_piv r).2.2]
                  intro hmem
                  rcases Finset.mem_insert.mp hmem with h1 | h2
                  · exact hvd h1
                  · rcases Finset.mem_image.mp h2 with ⟨i, _, hi⟩
                    exact hvp i hi.symm
                rw [hEv_out v hv_not]
          · rw [((hTetR_eval r).2 (sliceFwd r u) hEv_out).2]
            have hs := hMu_sum u
            rcases hFin3 (j_piv r) with hj | hj | hj
            · have h1 := hEv_sh 1 (by rw [hj]; decide)
              have h2 := hEv_sh 2 (by rw [hj]; decide)
              have hc := hEv_c
              rw [hj] at hc
              rw [hc, h1, h2, hEv_d, hj]; linarith
            · have h0 := hEv_sh 0 (by rw [hj]; decide)
              have h2 := hEv_sh 2 (by rw [hj]; decide)
              have hc := hEv_c
              rw [hj] at hc
              rw [h0, hc, h2, hEv_d, hj]; linarith
            · have h0 := hEv_sh 0 (by rw [hj]; decide)
              have h1 := hEv_sh 1 (by rw [hj]; decide)
              have hc := hEv_c
              rw [hj] at hc
              rw [h0, h1, hc, hEv_d, hj]; linarith
        have hMem_Ω : sliceFwd r u ∈ Ω_col r := by
          refine ⟨fun i hij => ?_, ?_⟩
          · rw [hEv_sh i hij]; linarith [hμ_ge8 i]
          · rw [hEv_c, hEv_d]; linarith [hμ_ge8 (j_piv r)]
        have hMem_Wr : Φ_wide u ∈ zhSimplexCarrier M.n (zhTetFinset (t_seq r)) ∩ Ω_col r := by
          rw [hΦ_eq]; exact ⟨hMem_simp, hMem_Ω⟩
        have hMem_Kr : Φ_wide u ∈ K_col r :=
          ⟨hMem_Wr.1, fun i hij => le_of_lt (hMem_Wr.2.1 i hij), le_of_lt hMem_Wr.2.2⟩
        refine ⟨Set.mem_iUnion.mpr ⟨r, hMem_Wr⟩, ?_⟩
        rw [hEval_Ψinv r (Φ_wide u) hMem_Kr, hΦ_eq]
        dsimp [Ψ_loc]
        simp only [hr0, ↓reduceIte]
        have hs_cd : sliceFwd r u (p_ord r.castSucc (j_piv r)) +
            sliceFwd r u (p_ord r.succ (j_piv r)) = zhwtpWideMu u (j_piv r) := by
          rw [hEv_c, hEv_d]; ring
        have hj_ne : zhwtpWideMu u (j_piv r) ≠ 0 := by linarith [hμ_ge8 (j_piv r)]
        have ht_rec : sliceFwd r u (p_ord r.succ (j_piv r)) / zhwtpWideMu u (j_piv r) = t := by
          rw [hEv_d]; exact mul_div_cancel_right₀ t hj_ne
        have hμ_rec_i : ∀ i : Fin 3,
            (if i = j_piv r then zhwtpWideMu u (j_piv r)
             else sliceFwd r u (p_ord r.castSucc i)) = zhwtpWideMu u i := by
          intro i
          by_cases hij : i = j_piv r
          · rw [hij, if_pos rfl]
          · rw [if_neg hij, hEv_sh i hij]
        ext m; rcases hFin3 m with rfl | rfl | rfl
        · change 2 * (_ - 1 / 6) = u 0
          rw [hs_cd, hμ_rec_i 1]; dsimp [zhwtpWideMu]; ring
        · change 2 * (_ - 1 / 6) = u 1
          rw [hs_cd, hμ_rec_i 2]; dsimp [zhwtpWideMu]; ring
        · change (((r.val + 1 : ℕ) : ℝ) + _) / N_sl = u 2
          rw [hs_cd, ht_rec]
          dsimp [t]
          have h1 : ((r.val + 1 : ℕ) : ℝ) + (N_sl * u 2 - ((r.val + 1 : ℕ) : ℝ)) = N_sl * u 2 := by
            ring
          rw [h1]
          exact mul_div_cancel_left₀ (u 2) hNsl_ne
    have hRightInv_Ktube : ∀ w ∈ K_tube,
        0 ≤ (Ψ_inv w) 2 ∧ (Ψ_inv w) 2 ≤ 1 ∧
        (Ψ_inv w ∈ G_closed → Φ_wide (Ψ_inv w) = w) := by
      intro w hw
      simp only [K_tube, Set.mem_iUnion] at hw
      rcases hw with ⟨r, hwr⟩
      rw [hEval_Ψinv r w hwr]
      by_cases hr0 : r.val = 0
      · have hr_eq : r = 0 := Fin.ext hr0
        rw [hr_eq] at hwr ⊢
        dsimp only [Ψ_loc]
        simp only [Fin.val_zero, ↓reduceIte]
        have hwr0 := hwr
        rw [hK0_eq] at hwr0
        obtain ⟨hq2_0, hq2_2, hRight0, _⟩ := hTet0_K0 w hwr0
        have hz0 : 0 ≤ (Ψ_0 w) 2 / N_sl := div_nonneg hq2_0 (le_of_lt hNsl_pos)
        have hz1 : (Ψ_0 w) 2 / N_sl ≤ 1 := by
          rw [div_le_one hNsl_pos]; linarith
        refine ⟨hz0, hz1, fun huG => ?_⟩
        let u_out := BraidClosure.mkR3 ((Ψ_0 w) 0) ((Ψ_0 w) 1) ((Ψ_0 w) 2 / N_sl)
        have hNsl_z : N_sl * u_out 2 = (Ψ_0 w) 2 := by
          change N_sl * ((Ψ_0 w) 2 / N_sl) = (Ψ_0 w) 2
          exact mul_div_cancel₀ _ hNsl_ne
        have hu_H0 : u_out ∈ H_slab 0 := by
          dsimp only [H_slab]; simp only [Fin.val_zero, ↓reduceIte, Set.mem_ofPred_eq]
          rw [hNsl_z]; exact ⟨hq2_0, hq2_2⟩
        rw [hEval_Φwide 0 u_out huG hu_H0]
        dsimp only [sliceFwd]
        simp only [Fin.val_zero, ↓reduceIte]
        have hmk_eq : BraidClosure.mkR3 (u_out 0) (u_out 1) (N_sl * u_out 2) = Ψ_0 w := by
          rw [hNsl_z]
          ext m; rcases hFin3 m with rfl | rfl | rfl <;> rfl
        rw [hmk_eq]
        exact hRight0
      · dsimp only [Ψ_loc]
        rw [if_neg hr0]
        let c_r := p_ord r.castSucc (j_piv r)
        let d_r := p_ord r.succ (j_piv r)
        let s_cd := w c_r + w d_r
        have hs_pos : 0 < s_cd := by dsimp [s_cd]; linarith [hwr.2.2]
        have hs_ne : s_cd ≠ 0 := ne_of_gt hs_pos
        have hwc_nn : 0 ≤ w c_r := hwr.1.1 c_r
        have hwd_nn : 0 ≤ w d_r := hwr.1.1 d_r
        let t := w d_r / s_cd
        have ht0 : 0 ≤ t := div_nonneg hwd_nn (le_of_lt hs_pos)
        have ht1 : t ≤ 1 := (div_le_one hs_pos).mpr (by dsimp [s_cd]; linarith)
        let μ : Fin 3 → ℝ := fun i => if i = j_piv r then s_cd else w (p_ord r.castSucc i)
        let u_out := BraidClosure.mkR3 (2 * (μ 1 - 1 / 6)) (2 * (μ 2 - 1 / 6))
          ((((r.val + 1 : ℕ) : ℝ) + t) / N_sl)
        have hz0 : 0 ≤ u_out 2 := by
          change 0 ≤ (((r.val + 1 : ℕ) : ℝ) + t) / N_sl
          exact div_nonneg (by positivity) (le_of_lt hNsl_pos)
        have hz1 : u_out 2 ≤ 1 := by
          change (((r.val + 1 : ℕ) : ℝ) + t) / N_sl ≤ 1
          rw [div_le_one hNsl_pos]
          have hr_le_k : ((r.val + 1 : ℕ) : ℝ) + 1 ≤ N_sl := by
            dsimp [N_sl]
            exact_mod_cast (show r.val + 2 ≤ k + 2 by omega)
          linarith
        refine ⟨hz0, hz1, fun huG => ?_⟩
        have hNsl_z : N_sl * u_out 2 = ((r.val + 1 : ℕ) : ℝ) + t := by
          change N_sl * ((((r.val + 1 : ℕ) : ℝ) + t) / N_sl) = _
          exact mul_div_cancel₀ _ hNsl_ne
        have hu_Hr : u_out ∈ H_slab r := by
          dsimp only [H_slab]
          rw [if_neg hr0]
          simp only [Set.mem_ofPred_eq]
          rw [hNsl_z]
          have hhi : ((r.val + 1 : ℕ) : ℝ) + 1 = ((r.val + 2 : ℕ) : ℝ) := by push_cast; ring
          exact ⟨by linarith, by linarith⟩
        rw [hEval_Φwide r u_out huG hu_Hr]
        obtain ⟨hw_vec, hw_sum4⟩ := (hTetR_eval r).2 w hwr.1.2.2
        have hsum1 : w (p_ord r.castSucc 0) + w (p_ord r.castSucc 1) +
            w (p_ord r.castSucc 2) + w d_r = 1 := by
          rw [← hw_sum4, hwr.1.2.1]
        have hμ_sum : μ 0 + μ 1 + μ 2 = 1 := by
          rcases hFin3 (j_piv r) with hj | hj | hj <;>
            dsimp [μ, s_cd, c_r] <;>
            rw [hj] <;>
            simp only [↓reduceIte, one_ne_zero, zero_ne_one, Fin.reduceEq] <;>
            linarith
        have hμ_rec := hMu_recover (μ 0) (μ 1) (μ 2) ((((r.val + 1 : ℕ) : ℝ) + t) / N_sl) hμ_sum
        have hμ_u : ∀ i : Fin 3, zhwtpWideMu u_out i = μ i := by
          intro i; rcases hFin3 i with rfl | rfl | rfl
          · exact hμ_rec.1
          · exact hμ_rec.2.1
          · exact hμ_rec.2.2
        obtain ⟨hEv_sh, hEv_c, hEv_d, hEv_out⟩ := hSliceGe1_eval r hr0 u_out
        obtain ⟨hSl_vec, _⟩ := (hTetR_eval r).2 (sliceFwd r u_out) hEv_out
        have ht_sub : N_sl * u_out 2 - ((r.val + 1 : ℕ) : ℝ) = t := by
          rw [hNsl_z]; ring
        have hSl_sh : ∀ i : Fin 3, sliceFwd r u_out (p_ord r.castSucc i) = w (p_ord r.castSucc i) := by
          intro i
          by_cases hij : i = j_piv r
          · rw [hij, hEv_c, ht_sub, hμ_u (j_piv r)]
            dsimp only [μ]
            rw [if_pos rfl]
            dsimp only [t]
            rw [sub_mul, one_mul, div_mul_cancel₀ (w d_r) hs_ne]
            dsimp [s_cd, c_r]; ring
          · rw [hEv_sh i hij, hμ_u i]
            dsimp [μ]; exact if_neg hij
        have hSl_d : sliceFwd r u_out d_r = w d_r := by
          rw [hEv_d, ht_sub, hμ_u (j_piv r)]
          dsimp [μ]
          rw [if_pos rfl]
          dsimp [t]
          exact div_mul_cancel₀ (w d_r) hs_ne
        rw [hSl_vec, hSl_sh 0, hSl_sh 1, hSl_sh 2, hSl_d, ← hw_vec]
    have hInj_Φwide : Set.InjOn Φ_wide D_wide := by
      intro u₁ hu₁ u₂ hu₂ hEq
      rw [← (hFwd_Dwide u₁ hu₁).2, ← (hFwd_Dwide u₂ hu₂).2, hEq]
    have hMaps_Φwide : Set.MapsTo Φ_wide D_wide M.carrier := by
      intro u hu
      have hw := (hFwd_Dwide u hu).1
      simp only [W_tube, Set.mem_iUnion] at hw
      rcases hw with ⟨r, hw_simp, _⟩
      exact ⟨t_seq r, htseq_mem r, hw_simp⟩
    have hEnd0_Φwide : ∀ u ∈ D_wide, u 2 = 0 →
        Φ_wide u = ((2 / 3 - (u 0 + u 1) / 2) • Pi.single (v_plus 0) 1) +
          ((1 / 6 + u 0 / 2) • Pi.single (v_plus 1) 1) +
          ((1 / 6 + u 1 / 2) • Pi.single (v_plus 2) 1) := by
      intro u hu hu2_0
      have hu_H0 : u ∈ H_slab 0 := by
        dsimp only [H_slab]; simp only [Fin.val_zero, ↓reduceIte, Set.mem_ofPred_eq]
        rw [hu2_0, mul_zero]; norm_num
      rw [hEval_Φwide 0 u ⟨hu.1, hu.2.1, hu.2.2.1⟩ hu_H0]
      dsimp only [sliceFwd]
      simp only [Fin.val_zero, ↓reduceIte]
      let u' := BraidClosure.mkR3 (u 0) (u 1) (N_sl * u 2)
      have hu'_2 : u' 2 = 0 := by change N_sl * u 2 = 0; rw [hu2_0, mul_zero]
      have hu'_D0 : u' ∈ {q : R3 | -(1 / 12 : ℝ) ≤ q 0 ∧ -(1 / 12 : ℝ) ≤ q 1 ∧
          q 0 + q 1 ≤ 13 / 12 ∧ 0 ≤ q 2 ∧ q 2 ≤ 2} :=
        ⟨hu.1, hu.2.1, hu.2.2.1, by rw [hu'_2], by rw [hu'_2]; norm_num⟩
      rw [(hTet0_D0 u' hu'_D0).2.2.2.2.2.1 hu'_2]
      rfl
    have hEnd1_Φwide : ∀ u ∈ D_wide, u 2 = 1 →
        Φ_wide u = ((2 / 3 - (u 0 + u 1) / 2) • Pi.single (v_minus 0) 1) +
          ((1 / 6 + u 0 / 2) • Pi.single (v_minus (if b_flip then 2 else 1)) 1) +
          ((1 / 6 + u 1 / 2) • Pi.single (v_minus (if b_flip then 1 else 2)) 1) := by
      intro u hu hu2_1
      let r_top : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
      have hr_ne0 : r_top.val ≠ 0 := by dsimp [r_top]; omega
      have hu_Hk : u ∈ H_slab r_top := by
        dsimp only [H_slab]
        rw [if_neg hr_ne0]
        simp only [Set.mem_ofPred_eq, r_top, N_sl, hu2_1, mul_one]
        exact ⟨by exact_mod_cast (Nat.le_succ (k + 1)), le_rfl⟩
      rw [hEval_Φwide r_top u ⟨hu.1, hu.2.1, hu.2.2.1⟩ hu_Hk]
      dsimp only [sliceFwd]
      rw [if_neg hr_ne0]
      simp only [hu2_1, mul_one]
      have ht1 : N_sl - ((r_top.val + 1 : ℕ) : ℝ) = 1 := by
        dsimp [N_sl, r_top]; push_cast; ring
      rw [ht1]
      have hsucc_last : r_top.succ = Fin.last (k + 1) := Fin.ext rfl
      rw [hsucc_last, hpend_0, hpend_1, hpend_2]
      simp [zhwtpWideMu]
    have hTri_simp : ∀ (v_fn : Fin 3 → Fin M.n) (f_set : Finset (Fin M.n)) (u : R3),
        Finset.univ.image v_fn = f_set →
        u ∈ D_wide →
        (zhwtpWideMu u 0) • Pi.single (v_fn 0) (1 : ℝ) +
        (zhwtpWideMu u 1) • Pi.single (v_fn 1) (1 : ℝ) +
        (zhwtpWideMu u 2) • Pi.single (v_fn 2) (1 : ℝ) ∈ zhSimplexCarrier M.n f_set := by
      intro v_fn f_set u hImg hu
      have hμ0 : 0 ≤ zhwtpWideMu u 0 := by dsimp [zhwtpWideMu]; linarith [hu.2.2.1]
      have hμ1 : 0 ≤ zhwtpWideMu u 1 := by dsimp [zhwtpWideMu]; linarith [hu.1]
      have hμ2 : 0 ≤ zhwtpWideMu u 2 := by dsimp [zhwtpWideMu]; linarith [hu.2.1]
      refine ⟨fun v => ?_, ?_, fun v hv => ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hp : ∀ j : Fin 3, 0 ≤ (Pi.single (v_fn j) (1 : ℝ) : Fin M.n → ℝ) v := by
          intro j; by_cases h : v = v_fn j <;> simp [h]
        have hp0 := hp 0
        have hp1 := hp 1
        have hp2 := hp 2
        positivity
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hSum_single, mul_one]
        exact hMu_sum u
      · have hne : ∀ j : Fin 3, v ≠ v_fn j := fun j h =>
          hv (hImg ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h.symm⟩)
        simp [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (hne 0),
          Pi.single_eq_of_ne (hne 1), Pi.single_eq_of_ne (hne 2)]
    have hBdry_Φwide : ∀ u ∈ D_wide, Φ_wide u ∈ M.bdryCarrier ↔ (u 2 = 0 ∨ u 2 = 1) := by
      intro u hu
      constructor
      · rintro ⟨f, hf_b, hmem_f⟩
        refine Classical.byContradiction fun hnot => ?_
        push_neg at hnot
        have hu2_pos : 0 < u 2 := lt_of_le_of_ne hu.2.2.2.1 (Ne.symm hnot.1)
        have hu2_lt1 : u 2 < 1 := lt_of_le_of_ne hu.2.2.2.2 hnot.2
        have hz_pos : 0 < N_sl * u 2 := mul_pos hNsl_pos hu2_pos
        have hz_lt : N_sl * u 2 < ((k + 2 : ℕ) : ℝ) := by
          calc N_sl * u 2 < N_sl * 1 := mul_lt_mul_of_pos_left hu2_lt1 hNsl_pos
            _ = ((k + 2 : ℕ) : ℝ) := by dsimp [N_sl]; ring
        have hμ_pos : ∀ i : Fin 3, 0 < zhwtpWideMu u i := by
          intro i; rcases hFin3 i with rfl | rfl | rfl <;> dsimp [zhwtpWideMu] <;>
            linarith [hu.1, hu.2.1, hu.2.2.1]
        have huG : u ∈ G_closed := ⟨hu.1, hu.2.1, hu.2.2.1⟩
        have hFaceEqContradict : ∀ s : Fin (k + 2), 0 < s.val → s.val < k + 1 →
            (∀ i : Fin 3, 0 < Φ_wide u (p_ord s i)) → False := by
          intro s hs0 hs1 hpos_s
          have hsub : Finset.univ.image (p_ord s) ⊆ f := by
            intro v hv
            rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
            exact Classical.byContradiction fun hvf => by linarith [hmem_f.2.2 _ hvf, hpos_s i]
          have hcard_s : (Finset.univ.image (p_ord s)).card = 3 := by
            rw [Finset.card_image_of_injective _ (hp_inj s)]; simp
          have hEq_f : Finset.univ.image (p_ord s) = f :=
            Finset.eq_of_subset_of_card_le hsub (by rw [hf_b.1, hcard_s])
          exact hp_nbdry s hs0 hs1 (hEq_f ▸ hf_b)
        have hTet4Contradict : ∀ r : Fin (k + 1),
            (∀ v ∈ zhTetFinset (t_seq r), 0 < Φ_wide u v) → False := by
          intro r hpos_r
          have hsub : zhTetFinset (t_seq r) ⊆ f := by
            intro v hv
            exact Classical.byContradiction fun hvf => by linarith [hmem_f.2.2 v hvf, hpos_r v hv]
          have hcard4 : (zhTetFinset (t_seq r)).card = 4 := by
            rw [(hp_piv r).2.2, Finset.card_insert_of_notMem (hp_piv r).1,
              Finset.card_image_of_injective _ (hp_inj _)]
            simp
          have hle := Finset.card_le_card hsub
          rw [hcard4, hf_b.1] at hle
          omega
        rcases hSlabCover k hk1 (N_sl * u 2) (le_of_lt hz_pos) (le_of_lt hz_lt) with
          hz_le2 | ⟨m, hm1, hmk, hlo, hhi⟩
        · have hu_H0 : u ∈ H_slab 0 := by
            dsimp only [H_slab]; simp only [Fin.val_zero, ↓reduceIte, Set.mem_ofPred_eq]
            exact ⟨le_of_lt hz_pos, hz_le2⟩
          have hΦ0 : Φ_wide u = Φ_0 (BraidClosure.mkR3 (u 0) (u 1) (N_sl * u 2)) :=
            hEval_Φwide 0 u huG hu_H0
          let u' := BraidClosure.mkR3 (u 0) (u 1) (N_sl * u 2)
          have hu'_D0 : u' ∈ {q : R3 | -(1 / 12 : ℝ) ≤ q 0 ∧ -(1 / 12 : ℝ) ≤ q 1 ∧
              q 0 + q 1 ≤ 13 / 12 ∧ 0 ≤ q 2 ∧ q 2 ≤ 2} :=
            ⟨hu.1, hu.2.1, hu.2.2.1, le_of_lt hz_pos, hz_le2⟩
          rcases eq_or_lt_of_le hz_le2 with hz2 | hz_lt2
          · have hs1 : sliceFwd ⟨1, by omega⟩ u = Φ_wide u := by
              have h := hSeam_Fwd 0 (by omega) u huG hz2
              exact h.symm.trans (hEval_Φwide 0 u huG hu_H0).symm
            obtain ⟨hEv_sh, hEv_c, _, _⟩ := hSliceGe1_eval ⟨1, by omega⟩ (by simp) u
            have ht0_1 : N_sl * u 2 - (((1 : ℕ) + 1 : ℕ) : ℝ) = 0 := by rw [hz2]; norm_num
            refine hFaceEqContradict (⟨1, by omega⟩ : Fin (k + 1)).castSucc
              (by simp) (by simp; omega) (fun i => ?_)
            rw [← hs1]
            by_cases hij : i = j_piv ⟨1, by omega⟩
            · rw [hij, hEv_c]; dsimp only [Fin.val_mk]; rw [ht0_1, sub_zero, one_mul]; exact hμ_pos _
            · rw [hEv_sh i hij]; exact hμ_pos i
          · have hpos0 := (hTet0_D0 u' hu'_D0).2.2.2.2.1.mpr ⟨hz_pos, hz_lt2⟩
            rw [htet0Set_eq] at hpos0
            exact hTet4Contradict 0 (fun v hv => by rw [hΦ0]; exact hpos0 v hv)
        · let r : Fin (k + 1) := ⟨m, by omega⟩
          have hr_ne0 : r.val ≠ 0 := by dsimp [r]; omega
          have hu_Hr : u ∈ H_slab r := by
            dsimp only [H_slab]; rw [if_neg hr_ne0]; exact ⟨hlo, hhi⟩
          have hΦr : Φ_wide u = sliceFwd r u := hEval_Φwide r u huG hu_Hr
          obtain ⟨hEv_sh, hEv_c, hEv_d, _⟩ := hSliceGe1_eval r hr_ne0 u
          rcases eq_or_lt_of_le hlo with hz_lo | hz_gt_lo
          · have ht_0 : N_sl * u 2 - ((r.val + 1 : ℕ) : ℝ) = 0 := by dsimp [r]; linarith
            refine hFaceEqContradict r.castSucc (by dsimp [r]; omega) (by dsimp [r]; omega) (fun i => ?_)
            rw [hΦr]
            by_cases hij : i = j_piv r
            · rw [hij, hEv_c, ht_0, sub_zero, one_mul]; exact hμ_pos _
            · rw [hEv_sh i hij]; exact hμ_pos i
          · rcases eq_or_lt_of_le hhi with hz_hi | hz_lt_hi
            · have hm_lt_k : m < k := Classical.byContradiction fun hmk_ge => by
                have hmk_eq : m = k := by omega
                rw [hmk_eq] at hz_hi
                linarith
              have ht_1 : N_sl * u 2 - ((r.val + 1 : ℕ) : ℝ) = 1 := by
                dsimp [r]; rw [hz_hi]; push_cast; ring
              refine hFaceEqContradict r.succ (by simp) (by simp [r]; omega) (fun i => ?_)
              rw [hΦr]
              by_cases hij : i = j_piv r
              · rw [hij, hEv_d, ht_1, one_mul]; exact hμ_pos _
              · rw [(hp_piv r).2.1 i hij, hEv_sh i hij]; exact hμ_pos i
            · have ht_pos : 0 < N_sl * u 2 - ((r.val + 1 : ℕ) : ℝ) := by dsimp [r]; linarith
              have ht_lt1 : N_sl * u 2 - ((r.val + 1 : ℕ) : ℝ) < 1 := by
                dsimp [r]
                have : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
                linarith
              refine hTet4Contradict r (fun v hv => ?_)
              rw [hΦr]
              rw [(hp_piv r).2.2] at hv
              rcases Finset.mem_insert.mp hv with rfl | hv_img
              · rw [hEv_d]; exact mul_pos ht_pos (hμ_pos _)
              · rcases Finset.mem_image.mp hv_img with ⟨i, _, rfl⟩
                by_cases hij : i = j_piv r
                · rw [hij, hEv_c]; exact mul_pos (by linarith) (hμ_pos _)
                · rw [hEv_sh i hij]; exact hμ_pos i
      · rintro (hu0 | hu1)
        · rw [hEnd0_Φwide u hu hu0]
          refine ⟨f_plus, hf_plus, ?_⟩
          have hImg_vp : Finset.univ.image v_plus = f_plus := by
            rw [← hp0_img]
            ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, hp0_eq]
            constructor
            · rintro ⟨i, rfl⟩
              refine ⟨zhwtpRot3 m_rot (zhwtpRot3 m_rot i), ?_⟩
              have h3 : zhwtpRot3 m_rot (zhwtpRot3 m_rot (zhwtpRot3 m_rot i)) = i := by
                fin_cases m_rot <;> fin_cases i <;> decide
              rw [h3]
            · rintro ⟨j, rfl⟩; exact ⟨zhwtpRot3 m_rot j, rfl⟩
          simpa [zhwtpWideMu] using hTri_simp v_plus f_plus u hImg_vp hu
        · rw [hEnd1_Φwide u hu hu1]
          let vm_fl : Fin 3 → Fin M.n := fun i =>
            if i = 0 then v_minus 0
            else if i = 1 then v_minus (if b_flip then 2 else 1)
            else v_minus (if b_flip then 1 else 2)
          have hImg_vmfl : Finset.univ.image vm_fl = f_minus := by
            rw [← hpend_img]
            congr 1
            funext i
            rcases hFin3 i with rfl | rfl | rfl
            · exact hpend_0.symm
            · exact hpend_1.symm
            · exact hpend_2.symm
          exact ⟨f_minus, hf_minus, hTri_simp vm_fl f_minus u hImg_vmfl hu⟩
    let tets_out := M.tets.filter (fun t => decide (∀ s : Fin (k + 1), t ≠ t_seq s))
    let F_out : Set (Fin M.n → ℝ) :=
      (⋃ t ∈ tets_out.toFinset, zhSimplexCarrier M.n (zhTetFinset t)) ∪
      (⋃ s : Fin (k + 1), (zhSimplexCarrier M.n (zhTetFinset (t_seq s)) \ Ω_col s))
    have hClosed_Fout : IsClosed F_out := by
      refine (isClosed_biUnion_finset fun t _ => hClosed_Simp _).union
        (isClosed_iUnion_of_finite fun s => (hClosed_Simp _).sdiff (hOpen_Ωcol s))
    have hFout_eq : F_out = M.carrier \ W_tube := by
      ext w
      constructor
      · rintro (hw_non | hw_s)
        · simp only [Set.mem_iUnion, List.mem_toFinset] at hw_non
          rcases hw_non with ⟨t, ht_flt, hw_t⟩
          rcases List.mem_filter.mp ht_flt with ⟨ht_mem, ht_ne_b⟩
          have ht_ne : ∀ s : Fin (k + 1), t ≠ t_seq s := of_decide_eq_true ht_ne_b
          refine ⟨⟨t, ht_mem, hw_t⟩, fun hwW => ?_⟩
          simp only [W_tube, Set.mem_iUnion] at hwW
          rcases hwW with ⟨a, hwa_simp, hwa_om⟩
          rcases hIso a w t ht_mem hwa_simp
            (fun i hij => lt_trans (by norm_num) (hwa_om.1 i hij))
            (lt_trans (by norm_num) hwa_om.2) hw_t with
            h1 | ⟨a_prev, _, h2, _, _⟩ | ⟨a_next, _, h3, _, _⟩
          · exact ht_ne a h1
          · exact ht_ne a_prev h2
          · exact ht_ne a_next h3
        · simp only [Set.mem_iUnion] at hw_s
          rcases hw_s with ⟨s, hw_simp, hwn_om⟩
          refine ⟨⟨t_seq s, htseq_mem s, hw_simp⟩, fun hwW => ?_⟩
          simp only [W_tube, Set.mem_iUnion] at hwW
          rcases hwW with ⟨a, hwa_simp, hwa_om⟩
          rcases hIso a w (t_seq s) (htseq_mem s) hwa_simp
            (fun i hij => lt_trans (by norm_num) (hwa_om.1 i hij))
            (lt_trans (by norm_num) hwa_om.2) hw_simp with
            h1 | ⟨a_prev, hprev, h2, hwd_a, _⟩ | ⟨a_next, hnext, h3, hwc_a, _⟩
          · have hsa : s = a := hInj_tseq h1
            exact hwn_om (hsa ▸ hwa_om)
          · have hs_eq : s = a_prev := hInj_tseq h2
            have hs_succ : s.succ = a.castSucc := Fin.ext (by rw [hs_eq]; simp [hprev])
            have hAll_cast : ∀ i : Fin 3, (1 / 16 : ℝ) < w (p_ord a.castSucc i) := by
              intro i
              by_cases hij : i = j_piv a
              · rw [hij]; have := hwa_om.2; linarith
              · exact hwa_om.1 i hij
            apply hwn_om
            refine ⟨fun i hij => ?_, ?_⟩
            · rw [← (hp_piv s).2.1 i hij, hs_succ]
              exact hAll_cast i
            · have h1 := hAll_cast (j_piv s)
              rw [← hs_succ] at h1
              have h0 := hw_simp.1 (p_ord s.castSucc (j_piv s))
              linarith
          · have hs_eq : s = a_next := hInj_tseq h3
            have hs_cast : s.castSucc = a.succ := Fin.ext (by rw [hs_eq]; simp [← hnext])
            have hAll_succ : ∀ i : Fin 3, (1 / 16 : ℝ) < w (p_ord a.succ i) := by
              intro i
              by_cases hij : i = j_piv a
              · rw [hij]; have := hwa_om.2; linarith
              · rw [(hp_piv a).2.1 i hij]; exact hwa_om.1 i hij
            apply hwn_om
            refine ⟨fun i _ => ?_, ?_⟩
            · rw [hs_cast]; exact hAll_succ i
            · have h1 := hAll_succ (j_piv s)
              rw [← hs_cast] at h1
              have h0 := hw_simp.1 (p_ord s.succ (j_piv s))
              linarith
      · rintro ⟨⟨t, ht_mem, hw_t⟩, hwnW⟩
        by_cases hex : ∃ s : Fin (k + 1), t = t_seq s
        · rcases hex with ⟨s, rfl⟩
          refine Or.inr (Set.mem_iUnion.mpr ⟨s, hw_t, fun hws_om => hwnW ?_⟩)
          exact Set.mem_iUnion.mpr ⟨s, hw_t, hws_om⟩
        · push_neg at hex
          refine Or.inl (Set.mem_biUnion ?_ hw_t)
          rw [Finset.mem_coe, List.mem_toFinset]
          exact List.mem_filter.mpr ⟨ht_mem, decide_eq_true hex⟩
    let G_open : Set R3 := {u : R3 | -(1 / 12 : ℝ) < u 0 ∧ -(1 / 12 : ℝ) < u 1 ∧ u 0 + u 1 < 13 / 12}
    have hOpen_G : IsOpen G_open := by
      have hEq : G_open = ({u : R3 | -(1 / 12 : ℝ) < u 0} ∩ {u : R3 | -(1 / 12 : ℝ) < u 1}) ∩
          {u : R3 | u 0 + u 1 < 13 / 12} := by ext u; simp [G_open, and_assoc]
      rw [hEq]
      exact ((isOpen_lt continuous_const (hCont_coord 0)).inter
        (isOpen_lt continuous_const (hCont_coord 1))).inter
        (isOpen_lt hCont_add01 continuous_const)
    let F_wall : Set (Fin M.n → ℝ) := K_tube ∩ Ψ_inv ⁻¹' G_openᶜ
    have hClosed_Fwall : IsClosed F_wall :=
      hCont_Ψinv.preimage_isClosed_of_isClosed hClosed_Ktube hOpen_G.isClosed_compl
    let U_tube : Set (Fin M.n → ℝ) := (F_out ∪ F_wall)ᶜ
    have hOpen_Utube : IsOpen U_tube := (hClosed_Fout.union hClosed_Fwall).isOpen_compl
    have hUtube_eq : U_tube ∩ M.carrier = Φ_wide '' O_wide_full := by
      ext w
      constructor
      · rintro ⟨hwU, hwM⟩
        have hwn_out : w ∉ F_out := fun h => hwU (Or.inl h)
        have hwn_wall : w ∉ F_wall := fun h => hwU (Or.inr h)
        have hwW : w ∈ W_tube :=
          Classical.byContradiction fun hwnW => hwn_out (by rw [hFout_eq]; exact ⟨hwM, hwnW⟩)
        have hwK : w ∈ K_tube := hWtube_sub_Ktube hwW
        have hΨ_G : Ψ_inv w ∈ G_open :=
          Classical.byContradiction fun hnG => hwn_wall ⟨hwK, hnG⟩
        obtain ⟨hz0, hz1, hRight⟩ := hRightInv_Ktube w hwK
        have hΨ_Gc : Ψ_inv w ∈ G_closed :=
          ⟨le_of_lt hΨ_G.1, le_of_lt hΨ_G.2.1, le_of_lt hΨ_G.2.2⟩
        have hΨ_Ow : Ψ_inv w ∈ O_wide_full := ⟨hΨ_G.1, hΨ_G.2.1, hΨ_G.2.2, hz0, hz1⟩
        exact ⟨Ψ_inv w, hΨ_Ow, hRight hΨ_Gc⟩
      · rintro ⟨u, hu_Ow, rfl⟩
        have hu_Dw : u ∈ D_wide :=
          ⟨le_of_lt hu_Ow.1, le_of_lt hu_Ow.2.1, le_of_lt hu_Ow.2.2.1, hu_Ow.2.2.2.1, hu_Ow.2.2.2.2⟩
        obtain ⟨hwW, hLeft⟩ := hFwd_Dwide u hu_Dw
        have hwM : Φ_wide u ∈ M.carrier := hMaps_Φwide hu_Dw
        refine ⟨?_, hwM⟩
        rintro (hOut | ⟨_, hnG⟩)
        · rw [hFout_eq] at hOut; exact hOut.2 hwW
        · rw [Set.mem_preimage, hLeft] at hnG
          exact hnG ⟨hu_Ow.1, hu_Ow.2.1, hu_Ow.2.2.1⟩
    exact ⟨Φ_wide, hCont_Φwide, hInj_Φwide, hMaps_Φwide, hBdry_Φwide,
      hEnd0_Φwide, hEnd1_Φwide, ⟨U_tube, hOpen_Utube, hUtube_eq⟩⟩
  intro M f_plus f_minus v_plus v_minus D_wide O_wide_full
    hMan hPreconn hf_plus hf_minus hDisj hInj_vp hInj_vm hImg_vp hImg_vm
  obtain ⟨k, b_flip, m_rot, t_seq, p_ord, j_piv, hChain⟩ :=
    hPart2 hPart1 M f_plus f_minus v_plus v_minus
      hMan hPreconn hf_plus hf_minus hDisj hInj_vp hInj_vm hImg_vp hImg_vm
  have hd0_not : p_ord (0 : Fin (k + 1)).succ (j_piv 0) ∉ Finset.univ.image v_plus := by
    obtain ⟨_, _, _, _, _, hp0_img, _, _, _, _, hp_piv, _, _⟩ := hChain
    rw [hImg_vp, ← hp0_img]
    have hc : (0 : Fin (k + 1)).castSucc = 0 := rfl
    rw [← hc]
    exact (hp_piv 0).1
  have hTet0 : zhwtpTet0TwistBendSpec M.n v_plus m_rot (j_piv 0)
      (p_ord (0 : Fin (k + 1)).succ (j_piv 0))
      (zhwtpTet0Fwd v_plus m_rot (j_piv 0) (p_ord (0 : Fin (k + 1)).succ (j_piv 0)))
      (zhwtpTet0Inv v_plus m_rot (j_piv 0) (p_ord (0 : Fin (k + 1)).succ (j_piv 0))) :=
    hPart3 M.n v_plus m_rot (j_piv 0) (p_ord (0 : Fin (k + 1)).succ (j_piv 0)) hInj_vp hd0_not
  obtain ⟨Φ_wide, hΦ_spec⟩ :=
    hPart4 M f_plus f_minus v_plus v_minus k b_flip m_rot t_seq p_ord j_piv
      (zhwtpTet0Fwd v_plus m_rot (j_piv 0) (p_ord (0 : Fin (k + 1)).succ (j_piv 0)))
      (zhwtpTet0Inv v_plus m_rot (j_piv 0) (p_ord (0 : Fin (k + 1)).succ (j_piv 0)))
      hf_plus hf_minus hChain hTet0
  exact ⟨b_flip, Φ_wide, hΦ_spec⟩


theorem srb_clamp_bicollar_coord_bijection : (
    let C_near_surf := {c : R3 | 1 ≤ srbRhoTri (c 0) (c 1) ∧ srbRhoTri (c 0) (c 1) ≤ 5 / 4 ∧
      |c 2| ≤ 3 / 2 ∧ (srbRhoTri (c 0) (c 1) = 1 ∨ |c 2| = 3 / 2)}
    let W_near := {w : R3 | srbRhoTri (w 0) (w 1) ≤ 5 / 4 ∧
      srbInvS (srbRhoTri (w 0) (w 1)) (w 2 - 3 / 2) ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)}
    Continuous (fun p : ℝ × ℝ => srbRhoTri p.1 p.2) ∧
    Continuous (fun p : ℝ × ℝ => srbClampRho p.1 p.2) ∧
    Continuous (fun p : ℝ × ℝ => srbClampSigma p.1 p.2) ∧
    Continuous (fun p : ℝ × ℝ => srbInvS p.1 p.2) ∧
    (∀ u0 u1 : ℝ, 0 ≤ srbRhoTri u0 u1) ∧
    (∀ c u0 u1 : ℝ, 0 ≤ c → srbRhoTri (srbScaleU c u0 u1).1 (srbScaleU c u0 u1).2 = c * srbRhoTri u0 u1) ∧
    (∀ c₁ c₂ u0 u1 : ℝ, srbScaleU c₁ (srbScaleU c₂ u0 u1).1 (srbScaleU c₂ u0 u1).2 = srbScaleU (c₁ * c₂) u0 u1) ∧
    (∀ u0 u1 : ℝ, srbScaleU 1 u0 u1 = (u0, u1)) ∧
    (∀ u0 u1 : ℝ,
      (srbRhoTri u0 u1 ≤ 1 ↔ (0 ≤ u0 ∧ 0 ≤ u1 ∧ u0 + u1 ≤ 1)) ∧
      (srbRhoTri u0 u1 < 1 ↔ (0 < u0 ∧ 0 < u1 ∧ u0 + u1 < 1)) ∧
      (srbRhoTri u0 u1 ≤ 5 / 4 ↔ (-(1 / 12 : ℝ) ≤ u0 ∧ -(1 / 12 : ℝ) ≤ u1 ∧ u0 + u1 ≤ 13 / 12)) ∧
      (srbRhoTri u0 u1 < 5 / 4 ↔ (-(1 / 12 : ℝ) < u0 ∧ -(1 / 12 : ℝ) < u1 ∧ u0 + u1 < 13 / 12))) ∧
    ContinuousOn (fun p : R3 × ℝ => srbClamp3 p.1 p.2) (C_near_surf ×ˢ Set.Icc (1 / 2 : ℝ) (3 / 2)) ∧
    ContinuousOn srbInvClamp3 W_near ∧
    Set.MapsTo (fun p : R3 × ℝ => srbClamp3 p.1 p.2) (C_near_surf ×ˢ Set.Icc (1 / 2 : ℝ) (3 / 2)) W_near ∧
    Set.MapsTo srbInvClamp3 W_near (C_near_surf ×ˢ Set.Icc (1 / 2 : ℝ) (3 / 2)) ∧
    (∀ c ∈ C_near_surf, ∀ s ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
      let w := srbClamp3 c s
      srbInvClamp3 w = (c, s) ∧
      15 / 16 ≤ srbRhoTri (w 0) (w 1) ∧
      srbRhoTri (w 0) (w 1) ≤ 5 / 4 ∧
      -(1 / 16 : ℝ) ≤ w 2 ∧ w 2 ≤ 49 / 16 ∧
      (s = 1 → w = BraidClosure.mkR3 (c 0) (c 1) (c 2 + 3 / 2)) ∧
      (s ≤ 1 ↔ (1 ≤ srbRhoTri (w 0) (w 1) ∧ 0 ≤ w 2 ∧ w 2 ≤ 3)) ∧
      (9 / 8 ≤ srbRhoTri (c 0) (c 1) → c 2 = -(3 / 2 : ℝ) → w = BraidClosure.mkR3 (c 0) (c 1) ((1 - s) / 8)) ∧
      (9 / 8 ≤ srbRhoTri (c 0) (c 1) → c 2 = (3 / 2 : ℝ) → w = BraidClosure.mkR3 (c 0) (c 1) (3 + (s - 1) / 8))) ∧
    (∀ w ∈ W_near, srbClamp3 (srbInvClamp3 w).1 (srbInvClamp3 w).2 = w) ∧
    (∀ ρ σ : ℝ, ρ ≤ 5 / 4 → 0 ≤ σ + 3 / 2 → σ + 3 / 2 ≤ 3 → 9 / 8 ≤ ρ →
      (srbInvS ρ σ ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2) ↔ (σ + 3 / 2 < 1 / 16 ∨ 47 / 16 < σ + 3 / 2)))) :=
by
  intro C_near_surf W_near
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have hMk_eta : ∀ w : R3, BraidClosure.mkR3 (w 0) (w 1) (w 2) = w := by
    intro w; ext i; fin_cases i <;> rfl
  have hContOn_mkR3 : ∀ {α : Type} [TopologicalSpace α] {S : Set α} {f₀ f₁ f₂ : α → ℝ},
      ContinuousOn f₀ S → ContinuousOn f₁ S → ContinuousOn f₂ S →
      ContinuousOn (fun a => BraidClosure.mkR3 (f₀ a) (f₁ a) (f₂ a)) S := by
    intro α _ S f₀ f₁ f₂ hf₀ hf₁ hf₂
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn ?_
    rw [continuousOn_pi]
    intro i
    fin_cases i
    · dsimp only; exact hf₀
    · dsimp only; exact hf₁
    · dsimp only; exact hf₂

  have hCont_rhoTri : Continuous (fun p : ℝ × ℝ => srbRhoTri p.1 p.2) := by
    unfold srbRhoTri
    exact (continuous_const.sub (continuous_const.mul continuous_fst)).max
      ((continuous_const.sub (continuous_const.mul continuous_snd)).max
        ((continuous_const.mul (continuous_fst.add continuous_snd)).sub continuous_const))
  have hCont_clampRho : Continuous (fun p : ℝ × ℝ => srbClampRho p.1 p.2) := by
    unfold srbClampRho
    have hra : Continuous (fun p : ℝ × ℝ => max p.1 (9 / 8)) :=
      continuous_fst.max continuous_const
    exact hra.add (continuous_snd.mul (continuous_fst.sub hra))
  have hCont_clampSig : Continuous (fun p : ℝ × ℝ => srbClampSigma p.1 p.2) := by
    unfold srbClampSigma
    have hsa : Continuous (fun p : ℝ × ℝ => max (-(11 / 8 : ℝ)) (min (11 / 8) p.1)) :=
      continuous_const.max (continuous_const.min continuous_fst)
    exact hsa.add (continuous_snd.mul (continuous_fst.sub hsa))
  have hCont_invS : Continuous (fun p : ℝ × ℝ => srbInvS p.1 p.2) := by
    unfold srbInvS
    exact continuous_const.mul (continuous_const.max
      ((continuous_const.sub continuous_fst).max (continuous_snd.abs.sub continuous_const)))

  have hRho_nn : ∀ u0 u1 : ℝ, 0 ≤ srbRhoTri u0 u1 := by
    intro u0 u1
    have h1 : 1 - 3 * u0 ≤ srbRhoTri u0 u1 := le_max_left _ _
    have h2 : 1 - 3 * u1 ≤ srbRhoTri u0 u1 := le_trans (le_max_left _ _) (le_max_right _ _)
    have h3 : 3 * (u0 + u1) - 2 ≤ srbRhoTri u0 u1 := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have hRho_scale : ∀ c u0 u1 : ℝ, 0 ≤ c →
      srbRhoTri (srbScaleU c u0 u1).1 (srbScaleU c u0 u1).2 = c * srbRhoTri u0 u1 := by
    intro c u0 u1 hc
    dsimp only [srbScaleU, srbRhoTri]
    have h1 : 1 - 3 * (1 / 3 + c * (u0 - 1 / 3)) = c * (1 - 3 * u0) := by ring
    have h2 : 1 - 3 * (1 / 3 + c * (u1 - 1 / 3)) = c * (1 - 3 * u1) := by ring
    have h3 : 3 * ((1 / 3 + c * (u0 - 1 / 3)) + (1 / 3 + c * (u1 - 1 / 3))) - 2 =
        c * (3 * (u0 + u1) - 2) := by ring
    rw [h1, h2, h3, ← mul_max_of_nonneg _ _ hc, ← mul_max_of_nonneg _ _ hc]
  have hScale_comp : ∀ c₁ c₂ u0 u1 : ℝ,
      srbScaleU c₁ (srbScaleU c₂ u0 u1).1 (srbScaleU c₂ u0 u1).2 = srbScaleU (c₁ * c₂) u0 u1 := by
    intro c₁ c₂ u0 u1
    dsimp only [srbScaleU]
    exact Prod.ext (by ring) (by ring)
  have hScale_one : ∀ u0 u1 : ℝ, srbScaleU 1 u0 u1 = (u0, u1) := by
    intro u0 u1
    dsimp only [srbScaleU]
    exact Prod.ext (by ring) (by ring)
  have hRho_iff : ∀ u0 u1 : ℝ,
      (srbRhoTri u0 u1 ≤ 1 ↔ (0 ≤ u0 ∧ 0 ≤ u1 ∧ u0 + u1 ≤ 1)) ∧
      (srbRhoTri u0 u1 < 1 ↔ (0 < u0 ∧ 0 < u1 ∧ u0 + u1 < 1)) ∧
      (srbRhoTri u0 u1 ≤ 5 / 4 ↔ (-(1 / 12 : ℝ) ≤ u0 ∧ -(1 / 12 : ℝ) ≤ u1 ∧ u0 + u1 ≤ 13 / 12)) ∧
      (srbRhoTri u0 u1 < 5 / 4 ↔ (-(1 / 12 : ℝ) < u0 ∧ -(1 / 12 : ℝ) < u1 ∧ u0 + u1 < 13 / 12)) := by
    intro u0 u1
    dsimp only [srbRhoTri]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [max_le_iff, max_le_iff]
      exact ⟨fun ⟨h0, h1, h2⟩ => ⟨by linarith, by linarith, by linarith⟩,
             fun ⟨h0, h1, h2⟩ => ⟨by linarith, by linarith, by linarith⟩⟩
    · rw [max_lt_iff, max_lt_iff]
      exact ⟨fun ⟨h0, h1, h2⟩ => ⟨by linarith, by linarith, by linarith⟩,
             fun ⟨h0, h1, h2⟩ => ⟨by linarith, by linarith, by linarith⟩⟩
    · rw [max_le_iff, max_le_iff]
      exact ⟨fun ⟨h0, h1, h2⟩ => ⟨by linarith, by linarith, by linarith⟩,
             fun ⟨h0, h1, h2⟩ => ⟨by linarith, by linarith, by linarith⟩⟩
    · rw [max_lt_iff, max_lt_iff]
      exact ⟨fun ⟨h0, h1, h2⟩ => ⟨by linarith, by linarith, by linarith⟩,
             fun ⟨h0, h1, h2⟩ => ⟨by linarith, by linarith, by linarith⟩⟩

  have hMax0_max : ∀ a b : ℝ, max 0 (max a b) = max (max 0 a) (max 0 b) := by
    intro a b
    apply le_antisymm
    · exact max_le (le_trans (le_max_left 0 a) (le_max_left _ _))
        (max_le (le_trans (le_max_right 0 a) (le_max_left _ _))
                (le_trans (le_max_right 0 b) (le_max_right _ _)))
    · exact max_le
        (max_le (le_max_left _ _) (le_trans (le_max_left a b) (le_max_right _ _)))
        (max_le (le_max_left _ _) (le_trans (le_max_right a b) (le_max_right _ _)))

  have hClampRho_anchor : ∀ ρ₀ s : ℝ, 0 < s →
      max (srbClampRho ρ₀ s) (9 / 8) = max ρ₀ (9 / 8) ∧
      max 0 (9 / 8 - srbClampRho ρ₀ s) = s * max 0 (9 / 8 - ρ₀) := by
    intro ρ₀ s hs
    dsimp only [srbClampRho]
    rcases le_or_gt (9 / 8 : ℝ) ρ₀ with hge | hlt
    · have hm : max ρ₀ (9 / 8) = ρ₀ := max_eq_left hge
      rw [hm]
      have hval : ρ₀ + s * (ρ₀ - ρ₀) = ρ₀ := by ring
      rw [hval, max_eq_left hge, max_eq_left (by linarith), mul_zero]
      exact ⟨rfl, rfl⟩
    · have hm : max ρ₀ (9 / 8) = 9 / 8 := max_eq_right (le_of_lt hlt)
      rw [hm]
      have hneg : s * (ρ₀ - 9 / 8) < 0 := mul_neg_of_pos_of_neg hs (by linarith)
      have hle : (9 / 8 : ℝ) + s * (ρ₀ - 9 / 8) ≤ 9 / 8 := by linarith
      refine ⟨max_eq_right hle, ?_⟩
      have hpos1 : 0 ≤ 9 / 8 - (9 / 8 + s * (ρ₀ - 9 / 8)) := by linarith
      have hpos0 : 0 ≤ 9 / 8 - ρ₀ := by linarith
      rw [max_eq_right hpos1, max_eq_right hpos0]
      ring

  have hClampSig_anchor : ∀ σ₀ s : ℝ, 0 < s →
      max (-(11 / 8 : ℝ)) (min (11 / 8) (srbClampSigma σ₀ s)) =
        max (-(11 / 8 : ℝ)) (min (11 / 8) σ₀) ∧
      max 0 (|srbClampSigma σ₀ s| - 11 / 8) = s * max 0 (|σ₀| - 11 / 8) := by
    intro σ₀ s hs
    dsimp only [srbClampSigma]
    rcases lt_or_ge σ₀ (-(11 / 8 : ℝ)) with hlo | hge_lo
    · have hmin0 : min (11 / 8 : ℝ) σ₀ = σ₀ := min_eq_right (by linarith)
      have hsa0 : max (-(11 / 8 : ℝ)) (min (11 / 8) σ₀) = -(11 / 8) := by
        rw [hmin0]; exact max_eq_left (le_of_lt hlo)
      rw [hsa0]
      have hneg : s * (σ₀ - -(11 / 8 : ℝ)) < 0 := mul_neg_of_pos_of_neg hs (by linarith)
      set σ := -(11 / 8 : ℝ) + s * (σ₀ - -(11 / 8 : ℝ))
      have hσ_lt : σ < -(11 / 8 : ℝ) := by dsimp [σ]; linarith
      have hmin1 : min (11 / 8 : ℝ) σ = σ := min_eq_right (by linarith)
      have hsa1 : max (-(11 / 8 : ℝ)) (min (11 / 8) σ) = -(11 / 8) := by
        rw [hmin1]; exact max_eq_left (le_of_lt hσ_lt)
      refine ⟨hsa1, ?_⟩
      have habs1 : |σ| = -σ := abs_of_neg (by linarith)
      have habs0 : |σ₀| = -σ₀ := abs_of_neg (by linarith)
      rw [habs1, habs0, max_eq_right (by linarith), max_eq_right (by linarith)]
      dsimp [σ]; ring
    · rcases le_or_gt σ₀ (11 / 8 : ℝ) with hhi | hgt_hi
      · have hmin0 : min (11 / 8 : ℝ) σ₀ = σ₀ := min_eq_right hhi
        have hsa0 : max (-(11 / 8 : ℝ)) (min (11 / 8) σ₀) = σ₀ := by
          rw [hmin0]; exact max_eq_right hge_lo
        rw [hsa0]
        have hval : σ₀ + s * (σ₀ - σ₀) = σ₀ := by ring
        rw [hval, hmin0, max_eq_right hge_lo]
        have habs_le : |σ₀| ≤ 11 / 8 := abs_le.mpr ⟨hge_lo, hhi⟩
        rw [max_eq_left (by linarith), mul_zero]
        exact ⟨rfl, rfl⟩
      · have hmin0 : min (11 / 8 : ℝ) σ₀ = 11 / 8 := min_eq_left (le_of_lt hgt_hi)
        have hsa0 : max (-(11 / 8 : ℝ)) (min (11 / 8) σ₀) = 11 / 8 := by
          rw [hmin0]; exact max_eq_right (by norm_num)
        rw [hsa0]
        have hpos : 0 < s * (σ₀ - 11 / 8) := mul_pos hs (by linarith)
        set σ := (11 / 8 : ℝ) + s * (σ₀ - 11 / 8)
        have hσ_gt : 11 / 8 < σ := by dsimp [σ]; linarith
        have hmin1 : min (11 / 8 : ℝ) σ = 11 / 8 := min_eq_left (le_of_lt hσ_gt)
        have hsa1 : max (-(11 / 8 : ℝ)) (min (11 / 8) σ) = 11 / 8 := by
          rw [hmin1]; exact max_eq_right (by norm_num)
        refine ⟨hsa1, ?_⟩
        have habs1 : |σ| = σ := abs_of_pos (by linarith)
        have habs0 : |σ₀| = σ₀ := abs_of_pos (by linarith)
        rw [habs1, habs0, max_eq_right (by linarith), max_eq_right (by linarith)]
        dsimp [σ]; ring

  have hFwd2D_rim : ∀ ρ₀ σ₀ s : ℝ,
      1 ≤ ρ₀ → ρ₀ ≤ 5 / 4 → |σ₀| ≤ 3 / 2 → (ρ₀ = 1 ∨ |σ₀| = 3 / 2) →
      s ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) →
      let ρ := srbClampRho ρ₀ s
      let σ := srbClampSigma σ₀ s
      srbInvS ρ σ = s ∧
      srbInvRho0 ρ σ = ρ₀ ∧
      srbInvSigma0 ρ σ = σ₀ ∧
      15 / 16 ≤ ρ ∧ ρ ≤ 5 / 4 ∧
      -(1 / 16 : ℝ) ≤ σ + 3 / 2 ∧ σ + 3 / 2 ≤ 49 / 16 ∧
      (s ≤ 1 ↔ (1 ≤ ρ ∧ 0 ≤ σ + 3 / 2 ∧ σ + 3 / 2 ≤ 3)) := by
    intro ρ₀ σ₀ s hρ₀_ge hρ₀_le hσ₀_le hrim hs
    set ρ := srbClampRho ρ₀ s
    set σ := srbClampSigma σ₀ s
    have hs_pos : 0 < s := by linarith [hs.1]
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    obtain ⟨hra_eq, hr_dist⟩ := hClampRho_anchor ρ₀ s hs_pos
    obtain ⟨hsa_eq, hs_dist⟩ := hClampSig_anchor σ₀ s hs_pos
    have hInvS_eq : srbInvS ρ σ = s := by
      dsimp only [srbInvS]
      rw [hMax0_max, hr_dist, hs_dist, ← mul_max_of_nonneg _ _ (le_of_lt hs_pos)]
      have hmax_rim : max (max 0 (9 / 8 - ρ₀)) (max 0 (|σ₀| - 11 / 8)) = 1 / 8 := by
        apply le_antisymm
        · exact max_le (max_le (by norm_num) (by linarith)) (max_le (by norm_num) (by linarith))
        · rcases hrim with hρ1 | hσ32
          · exact le_trans (by rw [hρ1]; exact le_trans (by norm_num) (le_max_right _ _))
              (le_max_left _ _)
          · exact le_trans (by rw [hσ32]; exact le_trans (by norm_num) (le_max_right _ _))
              (le_max_right _ _)
      rw [hmax_rim]; ring
    have hInvRho0_eq : srbInvRho0 ρ σ = ρ₀ := by
      dsimp only [srbInvRho0]
      rw [hInvS_eq, hra_eq]
      dsimp only [ρ, srbClampRho]
      field_simp [hs_ne]; ring
    have hInvSig0_eq : srbInvSigma0 ρ σ = σ₀ := by
      dsimp only [srbInvSigma0]
      rw [hInvS_eq, hsa_eq]
      dsimp only [σ, srbClampSigma]
      field_simp [hs_ne]; ring
    have hρ_bd : 15 / 16 ≤ ρ ∧ ρ ≤ 5 / 4 := by
      dsimp only [ρ, srbClampRho]
      rcases le_or_gt (9 / 8 : ℝ) ρ₀ with hge | hlt
      · rw [max_eq_left hge]; exact ⟨by linarith, by linarith⟩
      · rw [max_eq_right (le_of_lt hlt)]
        exact ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
    rcases abs_le.mp hσ₀_le with ⟨hσ₀_lo, hσ₀_hi⟩
    have hσ_bd : -(25 / 16 : ℝ) ≤ σ ∧ σ ≤ 25 / 16 := by
      dsimp only [σ, srbClampSigma]
      rcases lt_or_ge σ₀ (-(11 / 8 : ℝ)) with h1 | h1
      · rw [min_eq_right (by linarith), max_eq_left (le_of_lt h1)]
        exact ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
      · rcases le_or_gt σ₀ (11 / 8 : ℝ) with h2 | h2
        · rw [min_eq_right h2, max_eq_right h1]; exact ⟨by linarith, by linarith⟩
        · rw [min_eq_left (le_of_lt h2), max_eq_right (by norm_num)]
          exact ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
    have hs_le1_iff : s ≤ 1 ↔ (1 ≤ ρ ∧ 0 ≤ σ + 3 / 2 ∧ σ + 3 / 2 ≤ 3) := by
      constructor
      · intro hs1
        have hρ_ge1 : 1 ≤ ρ := by
          dsimp only [ρ, srbClampRho]
          rcases le_or_gt (9 / 8 : ℝ) ρ₀ with hge | hlt
          · rw [max_eq_left hge]; linarith
          · rw [max_eq_right (le_of_lt hlt)]; nlinarith [hs.1]
        have hσ_1 : -(3 / 2 : ℝ) ≤ σ ∧ σ ≤ 3 / 2 := by
          dsimp only [σ, srbClampSigma]
          rcases lt_or_ge σ₀ (-(11 / 8 : ℝ)) with h1 | h1
          · rw [min_eq_right (by linarith), max_eq_left (le_of_lt h1)]
            exact ⟨by nlinarith [hs.1], by nlinarith [hs.1]⟩
          · rcases le_or_gt σ₀ (11 / 8 : ℝ) with h2 | h2
            · rw [min_eq_right h2, max_eq_right h1]; exact ⟨by linarith, by linarith⟩
            · rw [min_eq_left (le_of_lt h2), max_eq_right (by norm_num)]
              exact ⟨by nlinarith [hs.1], by nlinarith [hs.1]⟩
        exact ⟨hρ_ge1, by linarith [hσ_1.1], by linarith [hσ_1.2]⟩
      · rintro ⟨hρ1, hσ_lo, hσ_hi⟩
        have habs_σ : |σ| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [← hInvS_eq]
        dsimp only [srbInvS]
        have hm : max 0 (max (9 / 8 - ρ) (|σ| - 11 / 8)) ≤ 1 / 8 :=
          max_le (by norm_num) (max_le (by linarith) (by linarith))
        linarith
    exact ⟨hInvS_eq, hInvRho0_eq, hInvSig0_eq, hρ_bd.1, hρ_bd.2,
      by linarith [hσ_bd.1], by linarith [hσ_bd.2], hs_le1_iff⟩

  have hInv2D_rim : ∀ ρ σ : ℝ,
      ρ ≤ 5 / 4 →
      srbInvS ρ σ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) →
      let s := srbInvS ρ σ
      let ρ₀ := srbInvRho0 ρ σ
      let σ₀ := srbInvSigma0 ρ σ
      15 / 16 ≤ ρ ∧
      1 ≤ ρ₀ ∧ ρ₀ ≤ 5 / 4 ∧
      |σ₀| ≤ 3 / 2 ∧
      (ρ₀ = 1 ∨ |σ₀| = 3 / 2) ∧
      srbClampRho ρ₀ s = ρ ∧
      srbClampSigma σ₀ s = σ := by
    intro ρ σ hρ54 hs_mem
    set s := srbInvS ρ σ
    set ρ₀ := srbInvRho0 ρ σ
    set σ₀ := srbInvSigma0 ρ σ
    have hs_pos : 0 < s := by linarith [hs_mem.1]
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hρ_ge : 15 / 16 ≤ ρ := by
      have hle : 8 * (9 / 8 - ρ) ≤ s := by
        dsimp only [s, srbInvS]
        have h1 : 9 / 8 - ρ ≤ max 0 (max (9 / 8 - ρ) (|σ| - 11 / 8)) :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        linarith
      linarith [hs_mem.2]
    have hM_eq : max (9 / 8 - ρ) (|σ| - 11 / 8) = s / 8 := by
      have hM_pos : 0 < max (9 / 8 - ρ) (|σ| - 11 / 8) := by
        by_contra hle
        have h0 : max 0 (max (9 / 8 - ρ) (|σ| - 11 / 8)) = 0 := max_eq_left (not_lt.mp hle)
        have hs0 : s = 0 := by dsimp only [s, srbInvS]; rw [h0]; ring
        linarith [hs_mem.1]
      have hs_val : s = 8 * max (9 / 8 - ρ) (|σ| - 11 / 8) := by
        dsimp only [s, srbInvS]
        rw [max_eq_right (le_of_lt hM_pos)]
      linarith
    have hM1 : 9 / 8 - ρ ≤ s / 8 := by rw [← hM_eq]; exact le_max_left _ _
    have hM2 : |σ| - 11 / 8 ≤ s / 8 := by rw [← hM_eq]; exact le_max_right _ _
    have hRho0_props : 1 ≤ ρ₀ ∧ ρ₀ ≤ 5 / 4 ∧ srbClampRho ρ₀ s = ρ ∧
        (9 / 8 - ρ = s / 8 → ρ₀ = 1) := by
      dsimp only [ρ₀, srbInvRho0, srbClampRho]
      change 1 ≤ max ρ (9 / 8) + (ρ - max ρ (9 / 8)) / s ∧
        max ρ (9 / 8) + (ρ - max ρ (9 / 8)) / s ≤ 5 / 4 ∧
        max (max ρ (9 / 8) + (ρ - max ρ (9 / 8)) / s) (9 / 8) +
          s * (max ρ (9 / 8) + (ρ - max ρ (9 / 8)) / s -
            max (max ρ (9 / 8) + (ρ - max ρ (9 / 8)) / s) (9 / 8)) = ρ ∧
        (9 / 8 - ρ = s / 8 → max ρ (9 / 8) + (ρ - max ρ (9 / 8)) / s = 1)
      rcases le_or_gt (9 / 8 : ℝ) ρ with hge | hlt
      · rw [max_eq_left hge]
        have h0 : ρ + (ρ - ρ) / s = ρ := by ring
        rw [h0, max_eq_left hge]
        refine ⟨by linarith, hρ54, by ring, fun heq => by exfalso; linarith⟩
      · rw [max_eq_right (le_of_lt hlt)]
        have hdiv_neg : (ρ - 9 / 8) / s < 0 := div_neg_of_neg_of_pos (by linarith) hs_pos
        have hdiv_lo : -(1 / 8 : ℝ) ≤ (ρ - 9 / 8) / s := (le_div_iff₀ hs_pos).mpr (by linarith)
        have hmax_ρ0 : max (9 / 8 + (ρ - 9 / 8) / s) (9 / 8) = 9 / 8 := max_eq_right (by linarith)
        rw [hmax_ρ0]
        refine ⟨by linarith, by linarith, ?_, ?_⟩
        · field_simp [hs_ne]; ring
        · intro heq
          have hsub : ρ - 9 / 8 = -(s / 8) := by linarith
          rw [hsub]; field_simp [hs_ne]; ring
    have hSig0_props : |σ₀| ≤ 3 / 2 ∧ srbClampSigma σ₀ s = σ ∧
        (|σ| - 11 / 8 = s / 8 → |σ₀| = 3 / 2) := by
      dsimp only [σ₀, srbInvSigma0, srbClampSigma]
      rcases lt_or_ge σ (-(11 / 8 : ℝ)) with h1 | h1
      · have hmin0 : min (11 / 8 : ℝ) σ = σ := min_eq_right (by linarith)
        have hsa : max (-(11 / 8 : ℝ)) (min (11 / 8) σ) = -(11 / 8) := by
          rw [hmin0]; exact max_eq_left (le_of_lt h1)
        rw [hsa]
        have habs : |σ| = -σ := abs_of_neg (by linarith)
        have hdiv_neg : (σ - -(11 / 8 : ℝ)) / s < 0 := div_neg_of_neg_of_pos (by linarith) hs_pos
        have hdiv_lo : -(1 / 8 : ℝ) ≤ (σ - -(11 / 8 : ℝ)) / s :=
          (le_div_iff₀ hs_pos).mpr (by linarith)
        set q := -(11 / 8 : ℝ) + (σ - -(11 / 8 : ℝ)) / s
        have hq_lt : q < -(11 / 8 : ℝ) := by dsimp [q]; linarith
        have hmin1 : min (11 / 8 : ℝ) q = q := min_eq_right (by linarith)
        have hsa1 : max (-(11 / 8 : ℝ)) (min (11 / 8) q) = -(11 / 8) := by
          rw [hmin1]; exact max_eq_left (le_of_lt hq_lt)
        rw [hsa1]
        refine ⟨abs_le.mpr ⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩, ?_, ?_⟩
        · dsimp [q]; field_simp [hs_ne]; ring
        · intro heq
          have hsub : σ - -(11 / 8 : ℝ) = -(s / 8) := by linarith
          have hq_val : q = -(3 / 2 : ℝ) := by dsimp [q]; rw [hsub]; field_simp [hs_ne]; ring
          rw [hq_val]; norm_num
      · rcases le_or_gt σ (11 / 8 : ℝ) with h2 | h2
        · have hmin0 : min (11 / 8 : ℝ) σ = σ := min_eq_right h2
          have hsa : max (-(11 / 8 : ℝ)) (min (11 / 8) σ) = σ := by
            rw [hmin0]; exact max_eq_right h1
          rw [hsa]
          have h0 : σ + (σ - σ) / s = σ := by ring
          rw [h0, hmin0, max_eq_right h1]
          have habs : |σ| ≤ 11 / 8 := abs_le.mpr ⟨h1, h2⟩
          refine ⟨by linarith, by ring, fun heq => by exfalso; linarith⟩
        · have hmin0 : min (11 / 8 : ℝ) σ = 11 / 8 := min_eq_left (le_of_lt h2)
          have hsa : max (-(11 / 8 : ℝ)) (min (11 / 8) σ) = 11 / 8 := by
            rw [hmin0]; exact max_eq_right (by norm_num)
          rw [hsa]
          have habs : |σ| = σ := abs_of_pos (by linarith)
          have hdiv_pos : 0 < (σ - 11 / 8) / s := div_pos (by linarith) hs_pos
          have hdiv_hi : (σ - 11 / 8) / s ≤ 1 / 8 :=
            (div_le_iff₀ hs_pos).mpr (by linarith)
          set q := (11 / 8 : ℝ) + (σ - 11 / 8) / s
          have hq_gt : 11 / 8 < q := by dsimp [q]; linarith
          have hmin1 : min (11 / 8 : ℝ) q = 11 / 8 := min_eq_left (le_of_lt hq_gt)
          have hsa1 : max (-(11 / 8 : ℝ)) (min (11 / 8) q) = 11 / 8 := by
            rw [hmin1]; exact max_eq_right (by norm_num)
          rw [hsa1]
          refine ⟨abs_le.mpr ⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩, ?_, ?_⟩
          · dsimp [q]; field_simp [hs_ne]; ring
          · intro heq
            have hsub : σ - 11 / 8 = s / 8 := by linarith
            have hq_val : q = (3 / 2 : ℝ) := by dsimp [q]; rw [hsub]; field_simp [hs_ne]; ring
            rw [hq_val]; norm_num
    have hDisj : ρ₀ = 1 ∨ |σ₀| = 3 / 2 := by
      rcases max_choice (9 / 8 - ρ) (|σ| - 11 / 8) with hc1 | hc2
      · exact Or.inl (hRho0_props.2.2.2 (hc1.symm.trans hM_eq))
      · exact Or.inr (hSig0_props.2.2 (hc2.symm.trans hM_eq))
    exact ⟨hρ_ge, hRho0_props.1, hRho0_props.2.1, hSig0_props.1, hDisj,
      hRho0_props.2.2.1, hSig0_props.2.1⟩

  have hContOn_clamp3 : ContinuousOn (fun p : R3 × ℝ => srbClamp3 p.1 p.2)
      (C_near_surf ×ˢ Set.Icc (1 / 2 : ℝ) (3 / 2)) := by
    let S := C_near_surf ×ˢ Set.Icc (1 / 2 : ℝ) (3 / 2)
    have hc0 : Continuous (fun p : R3 × ℝ => p.1 0) := (hCont_coord 0).comp continuous_fst
    have hc1 : Continuous (fun p : R3 × ℝ => p.1 1) := (hCont_coord 1).comp continuous_fst
    have hc2 : Continuous (fun p : R3 × ℝ => p.1 2) := (hCont_coord 2).comp continuous_fst
    have hρ₀ : Continuous (fun p : R3 × ℝ => srbRhoTri (p.1 0) (p.1 1)) :=
      hCont_rhoTri.comp (hc0.prodMk hc1)
    have hρ : Continuous (fun p : R3 × ℝ => srbClampRho (srbRhoTri (p.1 0) (p.1 1)) p.2) :=
      hCont_clampRho.comp (hρ₀.prodMk continuous_snd)
    have hσ : Continuous (fun p : R3 × ℝ => srbClampSigma (p.1 2) p.2) :=
      hCont_clampSig.comp (hc2.prodMk continuous_snd)
    have hrat : ContinuousOn
        (fun p : R3 × ℝ => srbClampRho (srbRhoTri (p.1 0) (p.1 1)) p.2 / srbRhoTri (p.1 0) (p.1 1)) S :=
      hρ.continuousOn.div hρ₀.continuousOn (fun p hp => by linarith [hp.1.1])
    refine hContOn_mkR3 ?_ ?_ ?_
    · exact continuousOn_const.add (hrat.mul (hc0.continuousOn.sub continuousOn_const))
    · exact continuousOn_const.add (hrat.mul (hc1.continuousOn.sub continuousOn_const))
    · exact hσ.continuousOn.add continuousOn_const

  have hContOn_invClamp3 : ContinuousOn srbInvClamp3 W_near := by
    have hw0 : Continuous (fun w : R3 => w 0) := hCont_coord 0
    have hw1 : Continuous (fun w : R3 => w 1) := hCont_coord 1
    have hw2 : Continuous (fun w : R3 => w 2) := hCont_coord 2
    have hρ : Continuous (fun w : R3 => srbRhoTri (w 0) (w 1)) :=
      hCont_rhoTri.comp (hw0.prodMk hw1)
    have hσ : Continuous (fun w : R3 => w 2 - 3 / 2) := hw2.sub continuous_const
    have hs : Continuous (fun w : R3 => srbInvS (srbRhoTri (w 0) (w 1)) (w 2 - 3 / 2)) :=
      hCont_invS.comp (hρ.prodMk hσ)
    have hs_ne : ∀ w ∈ W_near, srbInvS (srbRhoTri (w 0) (w 1)) (w 2 - 3 / 2) ≠ 0 :=
      fun w hw => by linarith [hw.2.1]
    have hρ_ne : ∀ w ∈ W_near, srbRhoTri (w 0) (w 1) ≠ 0 := by
      intro w hw
      have hge := (hInv2D_rim (srbRhoTri (w 0) (w 1)) (w 2 - 3 / 2) hw.1 hw.2).1
      linarith
    have hra : Continuous (fun w : R3 => max (srbRhoTri (w 0) (w 1)) (9 / 8)) :=
      hρ.max continuous_const
    have hsa : Continuous (fun w : R3 => max (-(11 / 8 : ℝ)) (min (11 / 8) (w 2 - 3 / 2))) :=
      continuous_const.max (continuous_const.min hσ)
    have hρ₀ : ContinuousOn (fun w : R3 => srbInvRho0 (srbRhoTri (w 0) (w 1)) (w 2 - 3 / 2)) W_near :=
      hra.continuousOn.add (((hρ.sub hra).continuousOn).div hs.continuousOn hs_ne)
    have hσ₀ : ContinuousOn (fun w : R3 => srbInvSigma0 (srbRhoTri (w 0) (w 1)) (w 2 - 3 / 2)) W_near :=
      hsa.continuousOn.add (((hσ.sub hsa).continuousOn).div hs.continuousOn hs_ne)
    have hrat : ContinuousOn
        (fun w : R3 => srbInvRho0 (srbRhoTri (w 0) (w 1)) (w 2 - 3 / 2) / srbRhoTri (w 0) (w 1)) W_near :=
      hρ₀.div hρ.continuousOn hρ_ne
    refine (hContOn_mkR3 ?_ ?_ hσ₀).prodMk hs.continuousOn
    · exact continuousOn_const.add (hrat.mul (hw0.continuousOn.sub continuousOn_const))
    · exact continuousOn_const.add (hrat.mul (hw1.continuousOn.sub continuousOn_const))

  have hFwd3D_all : ∀ c ∈ C_near_surf, ∀ s ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
      let w := srbClamp3 c s
      w ∈ W_near ∧
      (srbInvClamp3 w = (c, s) ∧
      15 / 16 ≤ srbRhoTri (w 0) (w 1) ∧
      srbRhoTri (w 0) (w 1) ≤ 5 / 4 ∧
      -(1 / 16 : ℝ) ≤ w 2 ∧ w 2 ≤ 49 / 16 ∧
      (s = 1 → w = BraidClosure.mkR3 (c 0) (c 1) (c 2 + 3 / 2)) ∧
      (s ≤ 1 ↔ (1 ≤ srbRhoTri (w 0) (w 1) ∧ 0 ≤ w 2 ∧ w 2 ≤ 3)) ∧
      (9 / 8 ≤ srbRhoTri (c 0) (c 1) → c 2 = -(3 / 2 : ℝ) → w = BraidClosure.mkR3 (c 0) (c 1) ((1 - s) / 8)) ∧
      (9 / 8 ≤ srbRhoTri (c 0) (c 1) → c 2 = (3 / 2 : ℝ) → w = BraidClosure.mkR3 (c 0) (c 1) (3 + (s - 1) / 8))) := by
    intro c hc s hs
    rcases hc with ⟨hρ₀_ge, hρ₀_le, hc2_le, hrim⟩
    set ρ₀ := srbRhoTri (c 0) (c 1)
    set ρ := srbClampRho ρ₀ s
    set σ := srbClampSigma (c 2) s
    obtain ⟨hInvS_eq, hInvRho0_eq, hInvSig0_eq, hρ_lo, hρ_hi, hw2_lo, hw2_hi, hs_le1_iff⟩ :=
      hFwd2D_rim ρ₀ (c 2) s hρ₀_ge hρ₀_le hc2_le hrim hs
    have hρ₀_pos : 0 < ρ₀ := by linarith
    have hρ₀_ne : ρ₀ ≠ 0 := ne_of_gt hρ₀_pos
    have hρ_pos : 0 < ρ := by linarith
    have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
    have hrat_nn : 0 ≤ ρ / ρ₀ := le_of_lt (div_pos hρ_pos hρ₀_pos)
    set w := srbClamp3 c s
    have hw0 : w 0 = (srbScaleU (ρ / ρ₀) (c 0) (c 1)).1 := hMk0 _ _ _
    have hw1 : w 1 = (srbScaleU (ρ / ρ₀) (c 0) (c 1)).2 := hMk1 _ _ _
    have hw2 : w 2 = σ + 3 / 2 := hMk2 _ _ _
    have hw_rho : srbRhoTri (w 0) (w 1) = ρ := by
      rw [hw0, hw1, hRho_scale _ _ _ hrat_nn, div_mul_cancel₀ _ hρ₀_ne]
    have hw_sig : w 2 - 3 / 2 = σ := by rw [hw2]; ring
    have hw_mem : w ∈ W_near := by
      refine ⟨?_, ?_⟩
      · rw [hw_rho]; exact hρ_hi
      · rw [hw_rho, hw_sig, hInvS_eq]; exact hs
    have hLeft_inv : srbInvClamp3 w = (c, s) := by
      dsimp only [srbInvClamp3]
      rw [hw_rho, hw_sig, hInvRho0_eq, hInvSig0_eq, hInvS_eq, hw0, hw1, hScale_comp]
      have hmul1 : ρ₀ / ρ * (ρ / ρ₀) = 1 := by field_simp [hρ_ne, hρ₀_ne]
      rw [hmul1, hScale_one, hMk_eta]
    have hs1_eq : s = 1 → w = BraidClosure.mkR3 (c 0) (c 1) (c 2 + 3 / 2) := by
      intro hs1
      have hρ_eq : ρ = ρ₀ := by dsimp only [ρ, srbClampRho]; rw [hs1]; ring
      have hσ_eq : σ = c 2 := by dsimp only [σ, srbClampSigma]; rw [hs1]; ring
      dsimp only [w, srbClamp3]
      change BraidClosure.mkR3 (srbScaleU (ρ / ρ₀) (c 0) (c 1)).1
        (srbScaleU (ρ / ρ₀) (c 0) (c 1)).2 (σ + 3 / 2) = _
      rw [hρ_eq, div_self hρ₀_ne, hScale_one, hσ_eq]
    have hcap_bot : 9 / 8 ≤ ρ₀ → c 2 = -(3 / 2 : ℝ) →
        w = BraidClosure.mkR3 (c 0) (c 1) ((1 - s) / 8) := by
      intro h98 hc2_eq
      have hρ_eq : ρ = ρ₀ := by
        dsimp only [ρ, srbClampRho]; rw [max_eq_left h98]; ring
      have hσ_eq : σ + 3 / 2 = (1 - s) / 8 := by
        dsimp only [σ, srbClampSigma]
        rw [hc2_eq, min_eq_right (by norm_num), max_eq_left (by norm_num)]
        ring
      dsimp only [w, srbClamp3]
      change BraidClosure.mkR3 (srbScaleU (ρ / ρ₀) (c 0) (c 1)).1
        (srbScaleU (ρ / ρ₀) (c 0) (c 1)).2 (σ + 3 / 2) = _
      rw [hρ_eq, div_self hρ₀_ne, hScale_one, hσ_eq]
    have hcap_top : 9 / 8 ≤ ρ₀ → c 2 = (3 / 2 : ℝ) →
        w = BraidClosure.mkR3 (c 0) (c 1) (3 + (s - 1) / 8) := by
      intro h98 hc2_eq
      have hρ_eq : ρ = ρ₀ := by
        dsimp only [ρ, srbClampRho]; rw [max_eq_left h98]; ring
      have hσ_eq : σ + 3 / 2 = 3 + (s - 1) / 8 := by
        dsimp only [σ, srbClampSigma]
        rw [hc2_eq, min_eq_left (by norm_num), max_eq_right (by norm_num)]
        ring
      dsimp only [w, srbClamp3]
      change BraidClosure.mkR3 (srbScaleU (ρ / ρ₀) (c 0) (c 1)).1
        (srbScaleU (ρ / ρ₀) (c 0) (c 1)).2 (σ + 3 / 2) = _
      rw [hρ_eq, div_self hρ₀_ne, hScale_one, hσ_eq]
    refine ⟨hw_mem, hLeft_inv, ?_, ?_, ?_, ?_, hs1_eq, ?_, hcap_bot, hcap_top⟩
    · rw [hw_rho]; exact hρ_lo
    · rw [hw_rho]; exact hρ_hi
    · rw [hw2]; exact hw2_lo
    · rw [hw2]; exact hw2_hi
    · rw [hw_rho, hw2]; exact hs_le1_iff

  have hInv3D_all : ∀ w ∈ W_near,
      srbInvClamp3 w ∈ C_near_surf ×ˢ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧
      srbClamp3 (srbInvClamp3 w).1 (srbInvClamp3 w).2 = w := by
    intro w hw
    rcases hw with ⟨hρ_le, hs_mem⟩
    set ρ := srbRhoTri (w 0) (w 1)
    set σ := w 2 - 3 / 2
    set s := srbInvS ρ σ
    set ρ₀ := srbInvRho0 ρ σ
    set σ₀ := srbInvSigma0 ρ σ
    obtain ⟨hρ_ge, hρ₀_ge, hρ₀_le, hσ₀_le, hDisj, hClamp_ρ, hClamp_σ⟩ :=
      hInv2D_rim ρ σ hρ_le hs_mem
    have hρ_pos : 0 < ρ := by linarith
    have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
    have hρ₀_pos : 0 < ρ₀ := by linarith
    have hρ₀_ne : ρ₀ ≠ 0 := ne_of_gt hρ₀_pos
    have hrat_nn : 0 ≤ ρ₀ / ρ := le_of_lt (div_pos hρ₀_pos hρ_pos)
    set c := (srbInvClamp3 w).1
    have hc0 : c 0 = (srbScaleU (ρ₀ / ρ) (w 0) (w 1)).1 := hMk0 _ _ _
    have hc1 : c 1 = (srbScaleU (ρ₀ / ρ) (w 0) (w 1)).2 := hMk1 _ _ _
    have hc2 : c 2 = σ₀ := hMk2 _ _ _
    have hc_rho : srbRhoTri (c 0) (c 1) = ρ₀ := by
      rw [hc0, hc1, hRho_scale _ _ _ hrat_nn, div_mul_cancel₀ _ hρ_ne]
    have hc_mem : c ∈ C_near_surf := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hc_rho]; exact hρ₀_ge
      · rw [hc_rho]; exact hρ₀_le
      · rw [hc2]; exact hσ₀_le
      · rw [hc_rho, hc2]; exact hDisj
    have hRight_inv : srbClamp3 c (srbInvClamp3 w).2 = w := by
      change srbClamp3 c s = w
      dsimp only [srbClamp3]
      rw [hc_rho, hc2, hClamp_ρ, hClamp_σ, hc0, hc1, hScale_comp]
      have hmul1 : ρ / ρ₀ * (ρ₀ / ρ) = 1 := by field_simp [hρ_ne, hρ₀_ne]
      have hz : σ + 3 / 2 = w 2 := by dsimp only [σ]; ring
      rw [hmul1, hScale_one, hz, hMk_eta]
    exact ⟨⟨hc_mem, hs_mem⟩, hRight_inv⟩

  have hOuter_iff : ∀ ρ σ : ℝ, ρ ≤ 5 / 4 → 0 ≤ σ + 3 / 2 → σ + 3 / 2 ≤ 3 → 9 / 8 ≤ ρ →
      (srbInvS ρ σ ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2) ↔ (σ + 3 / 2 < 1 / 16 ∨ 47 / 16 < σ + 3 / 2)) := by
    intro ρ σ _hρ54 hσ_lo hσ_hi hρ98
    have hmax_simp : max 0 (max (9 / 8 - ρ) (|σ| - 11 / 8)) = max 0 (|σ| - 11 / 8) := by
      rw [hMax0_max, max_eq_left (by linarith : 9 / 8 - ρ ≤ 0), max_eq_right (le_max_left 0 _)]
    have hInvS_simp : srbInvS ρ σ = 8 * max 0 (|σ| - 11 / 8) := by
      dsimp only [srbInvS]; rw [hmax_simp]
    have habs_le : |σ| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [hInvS_simp]
    have hIoo_iff : (8 * max 0 (|σ| - 11 / 8) ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2)) ↔ 23 / 16 < |σ| := by
      simp only [Set.mem_Ioo]
      constructor
      · rintro ⟨hgt, _⟩
        have h116 : (1 / 16 : ℝ) < max 0 (|σ| - 11 / 8) := by linarith
        rcases lt_max_iff.mp h116 with hbad | hok
        · norm_num at hbad
        · linarith
      · intro hgt
        have hle : |σ| - 11 / 8 ≤ max 0 (|σ| - 11 / 8) := le_max_right _ _
        have hm : max 0 (|σ| - 11 / 8) ≤ 1 / 8 := max_le (by norm_num) (by linarith)
        exact ⟨by linarith, by linarith⟩
    rw [hIoo_iff]
    by_cases hσ0 : 0 ≤ σ
    · rw [abs_of_nonneg hσ0]
      exact ⟨fun h => Or.inr (by linarith),
             fun h => by rcases h with h1 | h2 <;> linarith⟩
    · rw [abs_of_neg (not_le.mp hσ0)]
      exact ⟨fun h => Or.inl (by linarith),
             fun h => by rcases h with h1 | h2 <;> linarith⟩

  refine ⟨hCont_rhoTri, hCont_clampRho, hCont_clampSig, hCont_invS,
    hRho_nn, hRho_scale, hScale_comp, hScale_one, hRho_iff,
    hContOn_clamp3, hContOn_invClamp3,
    fun p hp => (hFwd3D_all p.1 hp.1 p.2 hp.2).1,
    fun w hw => (hInv3D_all w hw).1,
    fun c hc s hs => (hFwd3D_all c hc s hs).2,
    fun w hw => (hInv3D_all w hw).2,
    hOuter_iff⟩


theorem srb_extended_wide_tube_and_collar_openness : ∀ (M₃ : ZHCombMan3)
    (H_col : ((Fin M₃.n → ℝ) × ℝ) → (Fin M₃.n → ℝ))
    (H_col_inv : (Fin M₃.n → ℝ) → ((Fin M₃.n → ℝ) × ℝ))
    (Φ_wide : R3 → (Fin M₃.n → ℝ)),
    let D_prism_model := {u : R3 | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 + u 1 ≤ 1 ∧ 0 ≤ u 2 ∧ u 2 ≤ 1}
    let M₃_ext := (M₃.bdryCarrier ×ˢ Set.Icc (-1 : ℝ) 0) ∪ (M₃.carrier ×ˢ {(0 : ℝ)})
    let D_wide := {u : R3 | -(1 / 12 : ℝ) ≤ u 0 ∧ -(1 / 12 : ℝ) ≤ u 1 ∧
      u 0 + u 1 ≤ 13 / 12 ∧ 0 ≤ u 2 ∧ u 2 ≤ 1}
    let O_wide_full := {u : R3 | -(1 / 12 : ℝ) < u 0 ∧ -(1 / 12 : ℝ) < u 1 ∧
      u 0 + u 1 < 13 / 12 ∧ 0 ≤ u 2 ∧ u 2 ≤ 1}
    let Φ_tube := srbPhiTube H_col Φ_wide
    IsClosed M₃.bdryCarrier →
    ContinuousOn H_col M₃_ext →
    ContinuousOn H_col_inv M₃.carrier →
    Set.MapsTo H_col M₃_ext M₃.carrier →
    Set.MapsTo H_col_inv M₃.carrier M₃_ext →
    (∀ p ∈ M₃_ext, H_col_inv (H_col p) = p) →
    (∀ w ∈ M₃.carrier, H_col (H_col_inv w) = w) →
    (∀ b ∈ M₃.bdryCarrier, H_col (b, -1) = b) →
    (∀ p ∈ M₃_ext, H_col p ∈ M₃.bdryCarrier ↔ (p.1 ∈ M₃.bdryCarrier ∧ p.2 = -1)) →
    ContinuousOn Φ_wide D_wide →
    Set.InjOn Φ_wide D_wide →
    Set.MapsTo Φ_wide D_wide M₃.carrier →
    (∀ u ∈ D_wide, Φ_wide u ∈ M₃.bdryCarrier ↔ (u 2 = 0 ∨ u 2 = 1)) →
    (∃ U_tube : Set (Fin M₃.n → ℝ), IsOpen U_tube ∧ U_tube ∩ M₃.carrier = Φ_wide '' O_wide_full) →
    ContinuousOn (srbExtTube Φ_wide) srbDExtWide ∧
    Set.InjOn (srbExtTube Φ_wide) srbDExtWide ∧
    Set.MapsTo (srbExtTube Φ_wide) srbDExtWide M₃_ext ∧
    (∀ r_cut : ℝ, r_cut ≤ 5 / 4 →
      IsCompact (M₃_ext \ srbExtTube Φ_wide '' {w ∈ srbDExtWide | srbRhoTri (w 0) (w 1) < r_cut})) ∧
    ContinuousOn Φ_tube D_prism_model ∧
    Set.InjOn Φ_tube D_prism_model ∧
    Set.MapsTo Φ_tube D_prism_model M₃.carrier ∧
    (∀ u ∈ D_prism_model, Φ_tube u ∈ M₃.bdryCarrier ↔ (u 2 = 0 ∨ u 2 = 1)) ∧
    (∀ u ∈ D_prism_model, u 2 = 0 → Φ_tube u = Φ_wide (BraidClosure.mkR3 (u 0) (u 1) 0)) ∧
    (∀ u ∈ D_prism_model, u 2 = 1 → Φ_tube u = Φ_wide (BraidClosure.mkR3 (u 0) (u 1) 1)) ∧
    IsCompact (M₃.carrier \ Φ_tube '' {u ∈ D_prism_model | 0 < u 0 ∧ 0 < u 1 ∧ u 0 + u 1 < 1}) :=
by
  classical
  intro M₃ H_col H_col_inv Φ_wide
    D_prism_model M₃_ext D_wide O_wide_full Φ_tube
    hClosed_bdry hCont_Hcol hCont_Hcol_inv hMaps_Hcol hMaps_Hcol_inv
    hLeft_Hcol hRight_Hcol hBdryFix_Hcol hBdryIff_Hcol
    hCont_Φwide hInj_Φwide hMaps_Φwide hBdry_Φwide hEx_Utube

  have hBdrySub : M₃.bdryCarrier ⊆ M₃.carrier := by
    rintro x ⟨f, hf, hx⟩
    have hlen : 0 < (M₃.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
      rw [hf.2]; exact zero_lt_one
    obtain ⟨t, ht_mem⟩ := List.exists_mem_of_length_pos hlen
    rw [List.mem_filter] at ht_mem
    have hf_sub : f ⊆ zhTetFinset t := of_decide_eq_true ht_mem.2
    exact ⟨t, ht_mem.1, hx.1, hx.2.1, fun i hi => hx.2.2 i (fun hif => hi (hf_sub hif))⟩

  have hComp_simp : ∀ (n : ℕ) (s : Finset (Fin n)), IsCompact (zhSimplexCarrier n s) := by
    intro n s
    let box_n : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n => Set.Icc (0 : ℝ) 1)
    have hComp_box : IsCompact box_n := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hClosed_simp : IsClosed (zhSimplexCarrier n s) := by
      have hEq : zhSimplexCarrier n s =
          (⋂ i : Fin n, {x : Fin n → ℝ | 0 ≤ x i}) ∩
          {x : Fin n → ℝ | ∑ i : Fin n, x i = 1} ∩
          (⋂ i : Fin n, {x : Fin n → ℝ | i ∉ s → x i = 0}) := by
        ext x
        simp only [zhSimplexCarrier, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
      rw [hEq]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const)).inter ?_
      refine isClosed_iInter fun i => ?_
      by_cases his : i ∈ s
      · have hUniv : {x : Fin n → ℝ | i ∉ s → x i = 0} = Set.univ := by
          ext x; simp [his]
        rw [hUniv]; exact isClosed_univ
      · have hZero : {x : Fin n → ℝ | i ∉ s → x i = 0} = {x : Fin n → ℝ | x i = 0} := by
          ext x; simp [his]
        rw [hZero]; exact isClosed_eq (continuous_apply i) continuous_const
    refine IsCompact.of_isClosed_subset hComp_box hClosed_simp ?_
    intro x hx i _
    refine ⟨hx.1 i, ?_⟩
    calc x i ≤ ∑ j : Fin n, x j := Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
      _ = 1 := hx.2.1

  have hComp_M3 : IsCompact M₃.carrier := by
    have hEq : M₃.carrier =
        ⋃ t ∈ M₃.tets.toFinset, zhSimplexCarrier M₃.n (zhTetFinset t) := by
      ext x
      simp only [ZHCombMan3.carrier, Set.mem_setOf_eq, Set.mem_iUnion, List.mem_toFinset]
      exact ⟨fun ⟨t, ht, hx⟩ => ⟨t, ht, hx⟩, fun ⟨t, ht, hx⟩ => ⟨t, ht, hx⟩⟩
    rw [hEq]
    exact Finset.isCompact_biUnion M₃.tets.toFinset (fun t _ => hComp_simp M₃.n (zhTetFinset t))

  have hComp_bdry : IsCompact M₃.bdryCarrier :=
    IsCompact.of_isClosed_subset hComp_M3 hClosed_bdry hBdrySub

  have hComp_M3ext : IsCompact M₃_ext :=
    (hComp_bdry.prod isCompact_Icc).union (hComp_M3.prod isCompact_singleton)

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_mkR3 : ∀ {X : Type} [TopologicalSpace X] {f₀ f₁ f₂ : X → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
    intro X _ f₀ f₁ f₂ h0 h1 h2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> [exact h0; exact h1; exact h2]
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have hMkR3_eta : ∀ u : R3, BraidClosure.mkR3 (u 0) (u 1) (u 2) = u := by
    intro u; ext i; fin_cases i <;> rfl

  have hClosed_Dext : IsClosed srbDExtWide := by
    have hEq : srbDExtWide =
        {w : R3 | -(1 / 12 : ℝ) ≤ w 0} ∩ {w : R3 | -(1 / 12 : ℝ) ≤ w 1} ∩
        {w : R3 | w 0 + w 1 ≤ 13 / 12} ∩ {w : R3 | 0 ≤ w 2} ∩ {w : R3 | w 2 ≤ 3} := by
      ext w; simp [srbDExtWide, and_assoc]
    rw [hEq]
    exact ((((isClosed_le continuous_const (hCont_coord 0)).inter
      (isClosed_le continuous_const (hCont_coord 1))).inter
      (isClosed_le ((hCont_coord 0).add (hCont_coord 1)) continuous_const)).inter
      (isClosed_le continuous_const (hCont_coord 2))).inter
      (isClosed_le (hCont_coord 2) continuous_const)

  have hComp_Dext : IsCompact srbDExtWide := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 6) hClosed_Dext ?_
    intro w ⟨h0, h1, h01, h2a, h2b⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hb0 : |w 0| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hb1 : |w 1| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hb2 : |w 2| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq0 : |w 0| ^ 2 ≤ 9 := by have := abs_nonneg (w 0); nlinarith
    have hsq1 : |w 1| ^ 2 ≤ 9 := by have := abs_nonneg (w 1); nlinarith
    have hsq2 : |w 2| ^ 2 ≤ 9 := by have := abs_nonneg (w 2); nlinarith
    have hnorm_sq : ‖w‖ ^ 2 = ∑ i : Fin 3, ‖w.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) w
    rw [Fin.sum_univ_three] at hnorm_sq
    have e0 : ‖w.ofLp 0‖ ^ 2 = |w 0| ^ 2 := by simp [Real.norm_eq_abs]
    have e1 : ‖w.ofLp 1‖ ^ 2 = |w 1| ^ 2 := by simp [Real.norm_eq_abs]
    have e2 : ‖w.ofLp 2‖ ^ 2 = |w 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hnn := norm_nonneg w
    nlinarith

  let zOf : ℝ → ℝ := fun t => max 0 (min 1 (t - 1))
  let sOf : ℝ → ℝ := fun t => min 0 (min (t - 1) (2 - t))
  let uOf : R3 → R3 := fun w => BraidClosure.mkR3 (w 0) (w 1) (zOf (w 2))

  have hzOf_le1 : ∀ t : ℝ, t ≤ 1 → zOf t = 0 ∧ sOf t = t - 1 := by
    intro t ht
    dsimp [zOf, sOf]
    have hm1 : min 1 (t - 1) = t - 1 := min_eq_right (by linarith)
    have hm2 : min (t - 1) (2 - t) = t - 1 := min_eq_left (by linarith)
    rw [hm1, hm2]
    exact ⟨max_eq_left (by linarith), min_eq_right (by linarith)⟩

  have hzOf_mid : ∀ t : ℝ, 1 < t → t ≤ 2 → zOf t = t - 1 ∧ sOf t = 0 := by
    intro t ht1 ht2
    dsimp [zOf, sOf]
    have hm1 : min 1 (t - 1) = t - 1 := min_eq_right (by linarith)
    have hm2 : 0 ≤ min (t - 1) (2 - t) := le_min (by linarith) (by linarith)
    rw [hm1]
    exact ⟨max_eq_right (by linarith), min_eq_left hm2⟩

  have hzOf_gt2 : ∀ t : ℝ, 2 < t → zOf t = 1 ∧ sOf t = 2 - t := by
    intro t ht
    dsimp [zOf, sOf]
    have hm1 : min 1 (t - 1) = 1 := min_eq_left (by linarith)
    have hm2 : min (t - 1) (2 - t) = 2 - t := min_eq_right (by linarith)
    rw [hm1, hm2]
    exact ⟨max_eq_right zero_le_one, min_eq_right (by linarith)⟩

  have hzOf_mem : ∀ t : ℝ, 0 ≤ zOf t ∧ zOf t ≤ 1 := by
    intro t
    exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩

  have hInv_zs : ∀ t : ℝ, 1 + zOf t + (1 - 2 * zOf t) * sOf t = t := by
    intro t
    by_cases ht1 : t ≤ 1
    · obtain ⟨hz, hs⟩ := hzOf_le1 t ht1
      rw [hz, hs]; ring
    · by_cases ht2 : t ≤ 2
      · obtain ⟨hz, hs⟩ := hzOf_mid t (not_le.mp ht1) ht2
        rw [hz, hs]; ring
      · obtain ⟨hz, hs⟩ := hzOf_gt2 t (not_le.mp ht2)
        rw [hz, hs]; ring

  have hExt_eq : ∀ w : R3, srbExtTube Φ_wide w = (Φ_wide (uOf w), sOf (w 2)) := by
    intro w
    dsimp only [srbExtTube, uOf]
    by_cases hw1 : w 2 ≤ 1
    · obtain ⟨hz, hs⟩ := hzOf_le1 (w 2) hw1
      rw [if_pos hw1, hz, hs]
    · rw [if_neg hw1]
      by_cases hw2 : w 2 ≤ 2
      · obtain ⟨hz, hs⟩ := hzOf_mid (w 2) (not_le.mp hw1) hw2
        rw [if_pos hw2, hz, hs]
      · obtain ⟨hz, hs⟩ := hzOf_gt2 (w 2) (not_le.mp hw2)
        rw [if_neg hw2, hz, hs]

  have hCont_zOf : Continuous zOf :=
    continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))
  have hCont_sOf : Continuous sOf :=
    continuous_const.min ((continuous_id.sub continuous_const).min (continuous_const.sub continuous_id))
  have hCont_uOf : Continuous uOf :=
    hCont_mkR3 (hCont_coord 0) (hCont_coord 1) (hCont_zOf.comp (hCont_coord 2))
  have hMaps_uOf : Set.MapsTo uOf srbDExtWide D_wide := by
    intro w ⟨h0, h1, h01, _, _⟩
    obtain ⟨hz0, hz1⟩ := hzOf_mem (w 2)
    exact ⟨h0, h1, h01, hz0, hz1⟩

  have hCont_extTube : ContinuousOn (srbExtTube Φ_wide) srbDExtWide := by
    have hCont_pair : ContinuousOn (fun w : R3 => (Φ_wide (uOf w), sOf (w 2))) srbDExtWide :=
      (hCont_Φwide.comp hCont_uOf.continuousOn hMaps_uOf).prodMk
        (hCont_sOf.comp (hCont_coord 2)).continuousOn
    exact hCont_pair.congr (fun w _ => hExt_eq w)

  have hInj_extTube : Set.InjOn (srbExtTube Φ_wide) srbDExtWide := by
    intro w₁ hw₁ w₂ hw₂ hEq
    rw [hExt_eq w₁, hExt_eq w₂, Prod.mk.injEq] at hEq
    have hu_eq : uOf w₁ = uOf w₂ := hInj_Φwide (hMaps_uOf hw₁) (hMaps_uOf hw₂) hEq.1
    have h0_eq : w₁ 0 = w₂ 0 := by simpa only [uOf, hMk0] using congrArg (fun v : R3 => v 0) hu_eq
    have h1_eq : w₁ 1 = w₂ 1 := by simpa only [uOf, hMk1] using congrArg (fun v : R3 => v 1) hu_eq
    have hz_eq : zOf (w₁ 2) = zOf (w₂ 2) := congrArg (fun v : R3 => v 2) hu_eq
    have h2_eq : w₁ 2 = w₂ 2 := by
      calc w₁ 2 = 1 + zOf (w₁ 2) + (1 - 2 * zOf (w₁ 2)) * sOf (w₁ 2) := (hInv_zs (w₁ 2)).symm
        _ = 1 + zOf (w₂ 2) + (1 - 2 * zOf (w₂ 2)) * sOf (w₂ 2) := by rw [hz_eq, hEq.2]
        _ = w₂ 2 := hInv_zs (w₂ 2)
    ext i
    fin_cases i <;> [exact h0_eq; exact h1_eq; exact h2_eq]

  have hMaps_extTube : Set.MapsTo (srbExtTube Φ_wide) srbDExtWide M₃_ext := by
    intro w hw
    rw [hExt_eq w]
    have hu_wide : uOf w ∈ D_wide := hMaps_uOf hw
    by_cases hw1 : w 2 ≤ 1
    · obtain ⟨hz, hs⟩ := hzOf_le1 (w 2) hw1
      have hbdry : Φ_wide (uOf w) ∈ M₃.bdryCarrier :=
        (hBdry_Φwide (uOf w) hu_wide).mpr (Or.inl (by change zOf (w 2) = 0; exact hz))
      exact Or.inl ⟨hbdry, by rw [hs]; linarith [hw.2.2.2.1], by rw [hs]; linarith⟩
    · by_cases hw2 : w 2 ≤ 2
      · obtain ⟨_, hs⟩ := hzOf_mid (w 2) (not_le.mp hw1) hw2
        exact Or.inr ⟨hMaps_Φwide hu_wide, hs⟩
      · obtain ⟨hz, hs⟩ := hzOf_gt2 (w 2) (not_le.mp hw2)
        have hbdry : Φ_wide (uOf w) ∈ M₃.bdryCarrier :=
          (hBdry_Φwide (uOf w) hu_wide).mpr (Or.inr (by change zOf (w 2) = 1; exact hz))
        exact Or.inl ⟨hbdry, by rw [hs]; linarith [hw.2.2.2.2], by rw [hs]; linarith⟩

  have hRho_lt54 : ∀ u0 u1 : ℝ,
      srbRhoTri u0 u1 < 5 / 4 ↔ (-(1 / 12 : ℝ) < u0 ∧ -(1 / 12 : ℝ) < u1 ∧ u0 + u1 < 13 / 12) := by
    intro u0 u1
    simp only [srbRhoTri, max_lt_iff]
    constructor
    · rintro ⟨h0, h1, h01⟩
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h0, h1, h01⟩
      exact ⟨by linarith, by linarith, by linarith⟩

  have hRho_lt1 : ∀ u0 u1 : ℝ,
      srbRhoTri u0 u1 < 1 ↔ (0 < u0 ∧ 0 < u1 ∧ u0 + u1 < 1) := by
    intro u0 u1
    simp only [srbRhoTri, max_lt_iff]
    constructor
    · rintro ⟨h0, h1, h01⟩
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h0, h1, h01⟩
      exact ⟨by linarith, by linarith, by linarith⟩

  obtain ⟨U_tube, hOpen_U, hUTube_eq⟩ := hEx_Utube
  let W_open : Set R3 := {w ∈ srbDExtWide | srbRhoTri (w 0) (w 1) < 5 / 4}

  have hSeam_eq : srbExtTube Φ_wide '' W_open = (U_tube ×ˢ Set.univ) ∩ M₃_ext := by
    ext ⟨x, s⟩
    constructor
    · rintro ⟨w, ⟨hw_ext, hrho⟩, hw_eq⟩
      have hp_ext : (x, s) ∈ M₃_ext := hw_eq ▸ hMaps_extTube hw_ext
      rw [hExt_eq w, Prod.mk.injEq] at hw_eq
      obtain ⟨hu0, hu1, hu01⟩ := (hRho_lt54 (w 0) (w 1)).mp hrho
      obtain ⟨hz0, hz1⟩ := hzOf_mem (w 2)
      have hu_open : uOf w ∈ O_wide_full := ⟨hu0, hu1, hu01, hz0, hz1⟩
      have hx_img : x ∈ Φ_wide '' O_wide_full := ⟨uOf w, hu_open, hw_eq.1⟩
      rw [← hUTube_eq] at hx_img
      exact ⟨⟨hx_img.1, Set.mem_univ s⟩, hp_ext⟩
    · rintro ⟨⟨hx_U, _⟩, hp_ext⟩
      have hx_M3 : x ∈ M₃.carrier := by
        rcases hp_ext with ⟨hx_bd, _⟩ | ⟨hx_c, _⟩
        · exact hBdrySub hx_bd
        · exact hx_c
      have hx_img : x ∈ Φ_wide '' O_wide_full := by
        rw [← hUTube_eq]; exact ⟨hx_U, hx_M3⟩
      obtain ⟨u, ⟨hu0, hu1, hu01, hu2_lo, hu2_hi⟩, rfl⟩ := hx_img
      have hu_wide : u ∈ D_wide := ⟨le_of_lt hu0, le_of_lt hu1, le_of_lt hu01, hu2_lo, hu2_hi⟩
      have hrho_u : srbRhoTri (u 0) (u 1) < 5 / 4 := (hRho_lt54 (u 0) (u 1)).mpr ⟨hu0, hu1, hu01⟩
      let t : ℝ := 1 + u 2 + (1 - 2 * u 2) * s
      let w : R3 := BraidClosure.mkR3 (u 0) (u 1) t
      have ht_spec : 0 ≤ t ∧ t ≤ 3 ∧ zOf t = u 2 ∧ sOf t = s := by
        rcases hp_ext with ⟨hu_bd, hs_lo, hs_hi⟩ | ⟨_, hs_zero⟩
        · rcases (hBdry_Φwide u hu_wide).mp hu_bd with hu2_0 | hu2_1
          · have ht_val : t = 1 + s := by dsimp [t]; rw [hu2_0]; ring
            obtain ⟨hz, hs_eq⟩ := hzOf_le1 t (by linarith)
            exact ⟨by linarith, by linarith, by rw [hz, hu2_0], by rw [hs_eq, ht_val]; ring⟩
          · have ht_val : t = 2 - s := by dsimp [t]; rw [hu2_1]; ring
            by_cases hs0 : s = 0
            · have ht2 : t = 2 := by linarith
              obtain ⟨hz, hs_eq⟩ := hzOf_mid t (by linarith) (by linarith)
              exact ⟨by linarith, by linarith, by rw [hz, ht2, hu2_1]; ring, by rw [hs_eq, hs0]⟩
            · have hs_neg : s < 0 := lt_of_le_of_ne hs_hi hs0
              obtain ⟨hz, hs_eq⟩ := hzOf_gt2 t (by linarith)
              exact ⟨by linarith, by linarith, by rw [hz, hu2_1], by rw [hs_eq, ht_val]; ring⟩
        · have hs0 : s = 0 := Set.mem_singleton_iff.mp hs_zero
          have ht_val : t = 1 + u 2 := by dsimp [t]; rw [hs0]; ring
          refine ⟨by linarith, by linarith, ?_, ?_⟩
          · dsimp [zOf]
            rw [min_eq_right (by linarith), max_eq_right (by linarith)]
            linarith
          · dsimp [sOf]
            rw [hs0]
            exact min_eq_left (le_min (by linarith) (by linarith))
      obtain ⟨ht0, ht3, hz_t, hs_t⟩ := ht_spec
      have hw_open : w ∈ W_open := by
        refine ⟨⟨le_of_lt hu0, le_of_lt hu1, le_of_lt hu01, ht0, ht3⟩, ?_⟩
        simpa only [w, hMk0, hMk1] using hrho_u
      have huOf_w : uOf w = u := by
        dsimp [uOf, w]
        rw [hMk0, hMk1, hMk2, hz_t]
        exact hMkR3_eta u
      refine ⟨w, hw_open, ?_⟩
      rw [hExt_eq w, huOf_w]
      change (Φ_wide u, sOf t) = (Φ_wide u, s)
      rw [hs_t]

  have hCont_gρ : Continuous (fun w : R3 => srbRhoTri (w 0) (w 1)) := by
    unfold srbRhoTri
    exact (continuous_const.sub (continuous_const.mul (hCont_coord 0))).max
      ((continuous_const.sub (continuous_const.mul (hCont_coord 1))).max
        ((continuous_const.mul ((hCont_coord 0).add (hCont_coord 1))).sub continuous_const))

  have hComp_extDiff : ∀ r_cut : ℝ, r_cut ≤ 5 / 4 →
      IsCompact (M₃_ext \ srbExtTube Φ_wide '' {w ∈ srbDExtWide | srbRhoTri (w 0) (w 1) < r_cut}) := by
    intro r_cut hrcut
    let K_ring : Set R3 := {w ∈ srbDExtWide | r_cut ≤ srbRhoTri (w 0) (w 1)}
    let C_ring : Set ((Fin M₃.n → ℝ) × ℝ) := srbExtTube Φ_wide '' K_ring
    have hClosed_Kring : IsClosed K_ring :=
      hClosed_Dext.inter (isClosed_le continuous_const hCont_gρ)
    have hComp_Kring : IsCompact K_ring :=
      IsCompact.of_isClosed_subset hComp_Dext hClosed_Kring (fun _ hw => hw.1)
    have hComp_Cring : IsCompact C_ring :=
      hComp_Kring.image_of_continuousOn (hCont_extTube.mono (fun _ hw => hw.1))
    let V_cut : Set ((Fin M₃.n → ℝ) × ℝ) := (U_tube ×ˢ Set.univ) \ C_ring
    have hOpen_Vcut : IsOpen V_cut := (hOpen_U.prod isOpen_univ).sdiff hComp_Cring.isClosed
    have hSub_eq :
        srbExtTube Φ_wide '' {w ∈ srbDExtWide | srbRhoTri (w 0) (w 1) < r_cut} =
          V_cut ∩ M₃_ext := by
      ext p
      constructor
      · rintro ⟨w, ⟨hw_ext, hlt⟩, rfl⟩
        have hw_open : w ∈ W_open := ⟨hw_ext, lt_of_lt_of_le hlt hrcut⟩
        have hp_seam : srbExtTube Φ_wide w ∈ (U_tube ×ˢ Set.univ) ∩ M₃_ext := by
          rw [← hSeam_eq]; exact Set.mem_image_of_mem _ hw_open
        refine ⟨⟨hp_seam.1, ?_⟩, hp_seam.2⟩
        rintro ⟨w', ⟨hw'_ext, hge⟩, hw'_eq⟩
        have hw_eq : w' = w := hInj_extTube hw'_ext hw_ext hw'_eq
        rw [hw_eq] at hge
        linarith
      · rintro ⟨⟨hp_U, hp_notC⟩, hp_ext⟩
        have hp_seam : p ∈ srbExtTube Φ_wide '' W_open := by
          rw [hSeam_eq]; exact ⟨hp_U, hp_ext⟩
        obtain ⟨w, ⟨hw_ext, _⟩, rfl⟩ := hp_seam
        refine ⟨w, ⟨hw_ext, ?_⟩, rfl⟩
        by_contra hge
        exact hp_notC ⟨w, ⟨hw_ext, not_lt.mp hge⟩, rfl⟩
    have hDiff_eq : M₃_ext \ (V_cut ∩ M₃_ext) = M₃_ext \ V_cut := by
      ext p; simp only [Set.mem_diff, Set.mem_inter_iff]; tauto
    rw [hSub_eq, hDiff_eq]
    exact hComp_M3ext.diff hOpen_Vcut

  let τ₃ : R3 → R3 := fun u => BraidClosure.mkR3 (u 0) (u 1) (3 * u 2)
  have hCont_τ3 : Continuous τ₃ :=
    hCont_mkR3 (hCont_coord 0) (hCont_coord 1) (continuous_const.mul (hCont_coord 2))
  have hInj_τ3 : Function.Injective τ₃ := by
    intro u₁ u₂ hEq
    have h0 : u₁ 0 = u₂ 0 := by simpa only [τ₃, hMk0] using congrArg (fun v : R3 => v 0) hEq
    have h1 : u₁ 1 = u₂ 1 := by simpa only [τ₃, hMk1] using congrArg (fun v : R3 => v 1) hEq
    have h2' : 3 * u₁ 2 = 3 * u₂ 2 := congrArg (fun v : R3 => v 2) hEq
    have h2 : u₁ 2 = u₂ 2 := by linarith
    ext i
    fin_cases i <;> [exact h0; exact h1; exact h2]
  have hMaps_τ3 : Set.MapsTo τ₃ D_prism_model srbDExtWide := by
    intro u ⟨hu0, hu1, hu01, hu2_lo, hu2_hi⟩
    simp only [srbDExtWide, τ₃, Set.mem_setOf_eq, hMk0, hMk1, hMk2]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

  have hCont_Φtube : ContinuousOn Φ_tube D_prism_model :=
    hCont_Hcol.comp (hCont_extTube.comp hCont_τ3.continuousOn hMaps_τ3)
      (hMaps_extTube.comp hMaps_τ3)

  have hInj_Φtube : Set.InjOn Φ_tube D_prism_model := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have hp₁ : srbExtTube Φ_wide (τ₃ u₁) ∈ M₃_ext := hMaps_extTube (hMaps_τ3 hu₁)
    have hp₂ : srbExtTube Φ_wide (τ₃ u₂) ∈ M₃_ext := hMaps_extTube (hMaps_τ3 hu₂)
    have hp_eq : srbExtTube Φ_wide (τ₃ u₁) = srbExtTube Φ_wide (τ₃ u₂) := by
      calc srbExtTube Φ_wide (τ₃ u₁)
          = H_col_inv (H_col (srbExtTube Φ_wide (τ₃ u₁))) := (hLeft_Hcol _ hp₁).symm
        _ = H_col_inv (H_col (srbExtTube Φ_wide (τ₃ u₂))) := congrArg H_col_inv hEq
        _ = srbExtTube Φ_wide (τ₃ u₂) := hLeft_Hcol _ hp₂
    exact hInj_τ3 (hInj_extTube (hMaps_τ3 hu₁) (hMaps_τ3 hu₂) hp_eq)

  have hMaps_Φtube : Set.MapsTo Φ_tube D_prism_model M₃.carrier :=
    hMaps_Hcol.comp (hMaps_extTube.comp hMaps_τ3)

  have hΦtube_0 : ∀ u ∈ D_prism_model, u 2 = 0 →
      Φ_tube u = Φ_wide (BraidClosure.mkR3 (u 0) (u 1) 0) := by
    intro u ⟨hu0, hu1, hu01, _, _⟩ hu2
    let u₀ : R3 := BraidClosure.mkR3 (u 0) (u 1) 0
    have hu₀_wide : u₀ ∈ D_wide :=
      ⟨by change -(1 / 12 : ℝ) ≤ u 0; linarith,
       by change -(1 / 12 : ℝ) ≤ u 1; linarith,
       by change u 0 + u 1 ≤ 13 / 12; linarith,
       le_rfl, zero_le_one⟩
    have hbdry : Φ_wide u₀ ∈ M₃.bdryCarrier := (hBdry_Φwide u₀ hu₀_wide).mpr (Or.inl rfl)
    dsimp only [Φ_tube, srbPhiTube]
    rw [hu2]
    have h30 : (3 : ℝ) * 0 = 0 := by norm_num
    rw [h30]
    have hext : srbExtTube Φ_wide u₀ = (Φ_wide u₀, -1) := by
      dsimp only [srbExtTube, u₀]
      rw [hMk0, hMk1, hMk2, if_pos zero_le_one]
      norm_num
    change H_col (srbExtTube Φ_wide u₀) = Φ_wide u₀
    rw [hext, hBdryFix_Hcol _ hbdry]

  have hΦtube_1 : ∀ u ∈ D_prism_model, u 2 = 1 →
      Φ_tube u = Φ_wide (BraidClosure.mkR3 (u 0) (u 1) 1) := by
    intro u ⟨hu0, hu1, hu01, _, _⟩ hu2
    let u₁ : R3 := BraidClosure.mkR3 (u 0) (u 1) 1
    have hu₁_wide : u₁ ∈ D_wide :=
      ⟨by change -(1 / 12 : ℝ) ≤ u 0; linarith,
       by change -(1 / 12 : ℝ) ≤ u 1; linarith,
       by change u 0 + u 1 ≤ 13 / 12; linarith,
       zero_le_one, le_rfl⟩
    have hbdry : Φ_wide u₁ ∈ M₃.bdryCarrier := (hBdry_Φwide u₁ hu₁_wide).mpr (Or.inr rfl)
    dsimp only [Φ_tube, srbPhiTube]
    rw [hu2]
    have h31 : (3 : ℝ) * 1 = 3 := by norm_num
    rw [h31]
    have hext : srbExtTube Φ_wide (BraidClosure.mkR3 (u 0) (u 1) 3) = (Φ_wide u₁, -1) := by
      dsimp only [srbExtTube, u₁]
      rw [hMk0, hMk1, hMk2]
      norm_num
    rw [hext, hBdryFix_Hcol _ hbdry]

  have hBdry_Φtube : ∀ u ∈ D_prism_model, Φ_tube u ∈ M₃.bdryCarrier ↔ (u 2 = 0 ∨ u 2 = 1) := by
    intro u hu
    constructor
    · intro hbd
      have hp_ext : srbExtTube Φ_wide (τ₃ u) ∈ M₃_ext := hMaps_extTube (hMaps_τ3 hu)
      have hs_eq : (srbExtTube Φ_wide (τ₃ u)).2 = -1 :=
        ((hBdryIff_Hcol _ hp_ext).mp hbd).2
      rw [hExt_eq (τ₃ u)] at hs_eq
      change sOf (3 * u 2) = -1 at hs_eq
      by_cases ht1 : 3 * u 2 ≤ 1
      · obtain ⟨_, hs⟩ := hzOf_le1 (3 * u 2) ht1
        rw [hs] at hs_eq
        exact Or.inl (by linarith)
      · by_cases ht2 : 3 * u 2 ≤ 2
        · obtain ⟨_, hs⟩ := hzOf_mid (3 * u 2) (not_le.mp ht1) ht2
          rw [hs] at hs_eq
          norm_num at hs_eq
        · obtain ⟨_, hs⟩ := hzOf_gt2 (3 * u 2) (not_le.mp ht2)
          rw [hs] at hs_eq
          exact Or.inr (by linarith)
    · rintro (hu2_0 | hu2_1)
      · rw [hΦtube_0 u hu hu2_0]
        rcases hu with ⟨hu0, hu1, hu01, _, _⟩
        refine (hBdry_Φwide _ ⟨?_, ?_, ?_, le_rfl, zero_le_one⟩).mpr (Or.inl rfl)
        · change -(1 / 12 : ℝ) ≤ u 0; linarith
        · change -(1 / 12 : ℝ) ≤ u 1; linarith
        · change u 0 + u 1 ≤ 13 / 12; linarith
      · rw [hΦtube_1 u hu hu2_1]
        rcases hu with ⟨hu0, hu1, hu01, _, _⟩
        refine (hBdry_Φwide _ ⟨?_, ?_, ?_, zero_le_one, le_rfl⟩).mpr (Or.inr rfl)
        · change -(1 / 12 : ℝ) ≤ u 0; linarith
        · change -(1 / 12 : ℝ) ≤ u 1; linarith
        · change u 0 + u 1 ≤ 13 / 12; linarith

  have hComp_drill :
      IsCompact (M₃.carrier \ Φ_tube '' {u ∈ D_prism_model | 0 < u 0 ∧ 0 < u 1 ∧ u 0 + u 1 < 1}) := by
    let D_prism_open : Set R3 := {u ∈ D_prism_model | 0 < u 0 ∧ 0 < u 1 ∧ u 0 + u 1 < 1}
    let W₁ : Set R3 := {w ∈ srbDExtWide | srbRhoTri (w 0) (w 1) < 1}
    have hτ3_img : τ₃ '' D_prism_open = W₁ := by
      ext w
      constructor
      · rintro ⟨u, ⟨hu_mod, hu0, hu1, hu01⟩, rfl⟩
        refine ⟨hMaps_τ3 hu_mod, ?_⟩
        simpa only [τ₃, hMk0, hMk1] using (hRho_lt1 (u 0) (u 1)).mpr ⟨hu0, hu1, hu01⟩
      · rintro ⟨hw_ext, hrho_lt1⟩
        obtain ⟨hw0, hw1, hw01⟩ := (hRho_lt1 (w 0) (w 1)).mp hrho_lt1
        let u : R3 := BraidClosure.mkR3 (w 0) (w 1) (w 2 / 3)
        have hu_open : u ∈ D_prism_open := by
          refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hw0, hw1, hw01⟩
          · change 0 ≤ w 0; linarith
          · change 0 ≤ w 1; linarith
          · change w 0 + w 1 ≤ 1; linarith
          · change 0 ≤ w 2 / 3; linarith [hw_ext.2.2.2.1]
          · change w 2 / 3 ≤ 1; linarith [hw_ext.2.2.2.2]
        refine ⟨u, hu_open, ?_⟩
        dsimp [τ₃, u]
        rw [hMk0, hMk1, hMk2]
        have h3div : 3 * (w 2 / 3) = w 2 := by ring
        rw [h3div]
        exact hMkR3_eta w
    let S₁ : Set ((Fin M₃.n → ℝ) × ℝ) := srbExtTube Φ_wide '' W₁
    have hS1_sub : S₁ ⊆ M₃_ext := by
      rintro _ ⟨w, ⟨hw_ext, _⟩, rfl⟩
      exact hMaps_extTube hw_ext
    have hImg_Φtube : Φ_tube '' D_prism_open = H_col '' S₁ := by
      dsimp only [S₁]
      rw [← hτ3_img]
      ext z
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨srbExtTube Φ_wide (τ₃ u), ⟨τ₃ u, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
        exact ⟨u, hu, rfl⟩
    have hCompl_eq : M₃.carrier \ H_col '' S₁ = H_col '' (M₃_ext \ S₁) := by
      ext z
      constructor
      · rintro ⟨hz_M, hz_not⟩
        refine ⟨H_col_inv z, ⟨hMaps_Hcol_inv hz_M, ?_⟩, hRight_Hcol z hz_M⟩
        intro hp_S1
        exact hz_not ⟨H_col_inv z, hp_S1, hRight_Hcol z hz_M⟩
      · rintro ⟨p, ⟨hp_ext, hp_not⟩, rfl⟩
        refine ⟨hMaps_Hcol hp_ext, ?_⟩
        rintro ⟨p', hp'_S1, hp'_eq⟩
        have hp_eq : p' = p := by
          calc p' = H_col_inv (H_col p') := (hLeft_Hcol p' (hS1_sub hp'_S1)).symm
            _ = H_col_inv (H_col p) := congrArg H_col_inv hp'_eq
            _ = p := hLeft_Hcol p hp_ext
        exact hp_not (hp_eq ▸ hp'_S1)
    change IsCompact (M₃.carrier \ Φ_tube '' D_prism_open)
    rw [hImg_Φtube, hCompl_eq]
    have hComp_K1 : IsCompact (M₃_ext \ S₁) := hComp_extDiff 1 (by norm_num)
    exact hComp_K1.image_of_continuousOn (hCont_Hcol.mono Set.diff_subset)

  exact ⟨hCont_extTube, hInj_extTube, hMaps_extTube, hComp_extDiff,
    hCont_Φtube, hInj_Φtube, hMaps_Φtube, hBdry_Φtube,
    hΦtube_0, hΦtube_1, hComp_drill⟩


theorem srb_end_cap_gauges_and_collar_shells : ∀ (B₀ B₁ B₂ : R3) (b_flip : Bool),
    wtNonCollinearBase B₀ B₁ B₂ →
    Continuous srbCubeNorm ∧
    Continuous (fun p : ℝ × ℝ => srbBetaPlus B₀ B₁ B₂ p.1 p.2) ∧
    Continuous (srbUPlus B₀ B₁ B₂) ∧
    Continuous (srbRhoHatPlus B₀ B₁ B₂) ∧
    Continuous (fun p : ℝ × ℝ => srbBetaIn p.1 p.2) ∧
    Continuous srbUIn ∧
    Continuous srbRhoHatIn ∧
    Continuous wtTetGauge ∧
    Continuous (srbFlip b_flip) ∧
    (∀ u : R3, srbFlip b_flip (srbFlip b_flip u) = u) ∧
    (∀ r : ℝ, ∀ x : R3, (x ∈ closedCube3 r ↔ srbCubeNorm x ≤ r) ∧ (x ∈ openCube3 r ↔ srbCubeNorm x < r)) ∧
    (∀ c : ℝ, 0 ≤ c → ∀ x : R3, srbCubeNorm (c • x) = c * srbCubeNorm x) ∧
    (∀ u0 u1 : ℝ, srbRhoTri u0 u1 ≤ 5 / 4 →
      let α₀ := 2 / 3 - (u0 + u1) / 2
      let α₁ := 1 / 6 + u0 / 2
      let α₂ := 1 / 6 + u1 / 2
      0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
      srbBetaPlus B₀ B₁ B₂ u0 u1 = α₀ • B₀ + α₁ • B₁ + α₂ • B₂ ∧
      srbBetaPlus B₀ B₁ B₂ u0 u1 ∈ wtBaseFace3 ∧
      srbBetaPlus B₀ B₁ B₂ u0 u1 ∈ closedCube3 (1 / 8) \ openCube3 (1 / 8) ∧
      srbCubeNorm (srbBetaPlus B₀ B₁ B₂ u0 u1) = 1 / 8 ∧
      srbUPlus B₀ B₁ B₂ (srbBetaPlus B₀ B₁ B₂ u0 u1) = (u0, u1) ∧
      srbRhoHatPlus B₀ B₁ B₂ (srbBetaPlus B₀ B₁ B₂ u0 u1) = srbRhoTri u0 u1 ∧
      srbBetaIn u0 u1 ∈ wtBdryHomTet (1 / 4) ∧
      srbRhoHatIn (srbBetaIn u0 u1) = srbRhoTri u0 u1) ∧
    (∀ u0 u1 : ℝ,
      let α₀ := 2 / 3 - (u0 + u1) / 2
      let α₁ := 1 / 6 + u0 / 2
      let α₂ := 1 / 6 + u1 / 2
      srbBetaIn u0 u1 = α₀ • wtInnerTetVert 0 + α₁ • wtInnerTetVert 1 + α₂ • wtInnerTetVert 2 ∧
      srbUIn (srbBetaIn u0 u1) = (u0, u1) ∧
      srbFlip b_flip (srbBetaIn u0 u1) = α₀ • wtInnerTetVert 0 +
        (if b_flip then α₂ else α₁) • wtInnerTetVert 1 +
        (if b_flip then α₁ else α₂) • wtInnerTetVert 2) ∧
    (∀ y₀ ∈ closedCube3 (1 / 8) \ openCube3 (1 / 8),
      srbCubeNorm y₀ = 1 / 8 ∧
      (srbRhoHatPlus B₀ B₁ B₂ y₀ < 1 ↔
        y₀ ∈ wtRelOpenTri3 (srbBp B₀ B₁ B₂ 0) (srbBp B₀ B₁ B₂ 1) (srbBp B₀ B₁ B₂ 2)) ∧
      (srbRhoHatPlus B₀ B₁ B₂ y₀ ≤ 5 / 4 ↔
        (y₀ 2 = -(1 / 8 : ℝ) ∧
         srbRhoTri (srbUPlus B₀ B₁ B₂ y₀).1 (srbUPlus B₀ B₁ B₂ y₀).2 ≤ 5 / 4 ∧
         srbBetaPlus B₀ B₁ B₂ (srbUPlus B₀ B₁ B₂ y₀).1 (srbUPlus B₀ B₁ B₂ y₀).2 = y₀))) ∧
    (∀ α : ℝ, 0 < α → ∀ q : R3,
      (q ∈ wtClosedHomTet α ↔ wtTetGauge q ≤ α) ∧
      (q ∈ wtOpenHomTet α ↔ wtTetGauge q < α) ∧
      (q ∈ wtBdryHomTet α ↔ wtTetGauge q = α)) ∧
    (∀ q : R3, wtTetGauge (srbFlip b_flip q) = wtTetGauge q) ∧
    (∀ c : ℝ, 0 ≤ c → ∀ q : R3, wtTetGauge (wtBary3 + c • (q - wtBary3)) = c * wtTetGauge q) ∧
    (∀ q₀ ∈ wtBdryHomTet (1 / 4),
      (srbRhoHatIn q₀ < 1 ↔ (∃ u0 u1 : ℝ, 0 < u0 ∧ 0 < u1 ∧ u0 + u1 < 1 ∧ q₀ = srbBetaIn u0 u1)) ∧
      (srbRhoHatIn q₀ ≤ 5 / 4 ↔
        (q₀ 2 = (3 / 16 : ℝ) ∧
         srbRhoTri (srbUIn q₀).1 (srbUIn q₀).2 ≤ 5 / 4 ∧
         srbBetaIn (srbUIn q₀).1 (srbUIn q₀).2 = q₀))) ∧
    Set.InjOn torus3Proj (closedCube3 (5 / 32)) ∧
    (∀ y ∈ closedCube3 (5 / 32) \ openCube3 (1 / 8),
      torus3Proj y ∈ (Set.univ : Set Torus3) \ (torus3Proj '' openCube3 (1 / 8))) ∧
    IsClosed ((Set.univ : Set Torus3) \ (torus3Proj '' openCube3 (5 / 32))) :=
by
  intro B₀ B₁ B₂ b_flip hNonColl
  rcases hNonColl with ⟨hB₀_face, hB₁_face, hB₂_face, hDetB_pos⟩
  rcases hB₀_face with ⟨hB₀_0, hB₀_1, hB₀_2⟩
  rcases hB₁_face with ⟨hB₁_0, hB₁_1, hB₁_2⟩
  rcases hB₂_face with ⟨hB₂_0, hB₂_1, hB₂_2⟩

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_mkR3 : ∀ {X : Type} [TopologicalSpace X] {f₀ f₁ f₂ : X → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
    intro X _ f₀ f₁ f₂ h₀ h₁ h₂
    unfold BraidClosure.mkR3
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp <;> assumption
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have hMk_eta : ∀ u : R3, BraidClosure.mkR3 (u 0) (u 1) (u 2) = u := by
    intro u; ext i; fin_cases i <;> rfl

  have hCont_rhoTri : Continuous (fun p : ℝ × ℝ => srbRhoTri p.1 p.2) := by
    unfold srbRhoTri
    exact (continuous_const.sub (continuous_const.mul continuous_fst)).max
      ((continuous_const.sub (continuous_const.mul continuous_snd)).max
        ((continuous_const.mul (continuous_fst.add continuous_snd)).sub continuous_const))
  have hRhoTri_nn : ∀ u0 u1 : ℝ, 0 ≤ srbRhoTri u0 u1 := by
    intro u0 u1
    unfold srbRhoTri
    by_contra hlt
    have hlt' : max (1 - 3 * u0) (max (1 - 3 * u1) (3 * (u0 + u1) - 2)) < 0 := not_le.mp hlt
    rcases max_lt_iff.mp hlt' with ⟨h1, h23⟩
    rcases max_lt_iff.mp h23 with ⟨h2, h3⟩
    linarith
  have hRhoTri_lt1 : ∀ u0 u1 : ℝ, srbRhoTri u0 u1 < 1 ↔ (0 < u0 ∧ 0 < u1 ∧ u0 + u1 < 1) := by
    intro u0 u1
    unfold srbRhoTri
    rw [max_lt_iff, max_lt_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
  have hRhoTri_le54 : ∀ u0 u1 : ℝ,
      srbRhoTri u0 u1 ≤ 5 / 4 ↔ (-(1 / 12 : ℝ) ≤ u0 ∧ -(1 / 12 : ℝ) ≤ u1 ∧ u0 + u1 ≤ 13 / 12) := by
    intro u0 u1
    unfold srbRhoTri
    rw [max_le_iff, max_le_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩

  have hCont_cubeNorm : Continuous srbCubeNorm := by
    unfold srbCubeNorm
    exact (hCont_coord 0).abs.max ((hCont_coord 1).abs.max (hCont_coord 2).abs)
  have hCont_betaPlus : Continuous (fun p : ℝ × ℝ => srbBetaPlus B₀ B₁ B₂ p.1 p.2) := by
    unfold srbBetaPlus
    exact ((((continuous_const.sub continuous_fst).sub continuous_snd).smul continuous_const).add
      (continuous_fst.smul continuous_const)).add (continuous_snd.smul continuous_const)
  have hCont_uPlus : Continuous (srbUPlus B₀ B₁ B₂) := by
    unfold srbUPlus
    have hdx : Continuous (fun y : R3 => y 0 - (srbBp B₀ B₁ B₂ 0) 0) :=
      (hCont_coord 0).sub continuous_const
    have hdy : Continuous (fun y : R3 => y 1 - (srbBp B₀ B₁ B₂ 0) 1) :=
      (hCont_coord 1).sub continuous_const
    exact (((hdx.mul continuous_const).sub (hdy.mul continuous_const)).div_const _).prodMk
      (((continuous_const.mul hdy).sub (continuous_const.mul hdx)).div_const _)
  have hCont_rhoHatPlus : Continuous (srbRhoHatPlus B₀ B₁ B₂) := by
    unfold srbRhoHatPlus
    exact (hCont_rhoTri.comp hCont_uPlus).max
      (continuous_const.mul ((hCont_coord 2).add continuous_const))
  have hCont_betaIn : Continuous (fun p : ℝ × ℝ => srbBetaIn p.1 p.2) := by
    unfold srbBetaIn
    exact hCont_mkR3
      (continuous_const.add ((continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ)).div_const (8 : ℝ)))
      (continuous_const.add ((continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ)).div_const (8 : ℝ)))
      continuous_const
  have hCont_uIn : Continuous srbUIn := by
    unfold srbUIn
    exact (continuous_const.mul ((hCont_coord 0).sub continuous_const)).prodMk
      (continuous_const.mul ((hCont_coord 1).sub continuous_const))
  have hCont_rhoHatIn : Continuous srbRhoHatIn := by
    unfold srbRhoHatIn
    exact (hCont_rhoTri.comp hCont_uIn).max
      (continuous_const.mul ((hCont_coord 2).sub continuous_const))
  have hCont_tetGauge : Continuous wtTetGauge := by
    unfold wtTetGauge
    exact continuous_const.mul
      (((((hCont_coord 0).add (hCont_coord 1)).add (hCont_coord 2)).sub continuous_const).max
        ((continuous_const.sub (hCont_coord 0)).max
          ((continuous_const.sub (hCont_coord 1)).max
            (continuous_const.sub (hCont_coord 2)))))
  have hCont_flip : Continuous (srbFlip b_flip) := by
    cases b_flip
    · change Continuous (fun u : R3 => u); exact continuous_id
    · change Continuous (fun u : R3 => BraidClosure.mkR3 (u 1) (u 0) (u 2))
      exact hCont_mkR3 (hCont_coord 1) (hCont_coord 0) (hCont_coord 2)
  have hFlip_inv : ∀ u : R3, srbFlip b_flip (srbFlip b_flip u) = u := by
    intro u; cases b_flip
    · rfl
    · dsimp [srbFlip]
      rw [hMk1, hMk0, hMk2]
      exact hMk_eta u

  have hCoord_le_cubeNorm : ∀ (x : R3) (i : Fin 3), |x i| ≤ srbCubeNorm x := by
    intro x i; unfold srbCubeNorm
    fin_cases i
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hCube_iff : ∀ r : ℝ, ∀ x : R3,
      (x ∈ closedCube3 r ↔ srbCubeNorm x ≤ r) ∧ (x ∈ openCube3 r ↔ srbCubeNorm x < r) := by
    intro r x
    constructor
    · constructor
      · intro hx; unfold srbCubeNorm; exact max_le (hx 0) (max_le (hx 1) (hx 2))
      · intro hle i; exact le_trans (hCoord_le_cubeNorm x i) hle
    · constructor
      · intro hx; unfold srbCubeNorm; exact max_lt (hx 0) (max_lt (hx 1) (hx 2))
      · intro hlt i; exact lt_of_le_of_lt (hCoord_le_cubeNorm x i) hlt
  have hCubeNorm_smul : ∀ c : ℝ, 0 ≤ c → ∀ x : R3, srbCubeNorm (c • x) = c * srbCubeNorm x := by
    intro c hc x
    unfold srbCubeNorm
    have hsm : ∀ i : Fin 3, |(c • x) i| = c * |x i| := by
      intro i
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
    rw [hsm 0, hsm 1, hsm 2, ← mul_max_of_nonneg (|x 1|) (|x 2|) hc,
      ← mul_max_of_nonneg (|x 0|) _ hc]

  have hBary_coord : ∀ i : Fin 3, wtBary3 i = 1 / 4 := by
    intro i; fin_cases i <;> rfl
  have hTetGauge_iff : ∀ α : ℝ, 0 < α → ∀ q : R3,
      (q ∈ wtClosedHomTet α ↔ wtTetGauge q ≤ α) ∧
      (q ∈ wtOpenHomTet α ↔ wtTetGauge q < α) ∧
      (q ∈ wtBdryHomTet α ↔ wtTetGauge q = α) := by
    intro α hα q
    have hα_ne : α ≠ 0 := ne_of_gt hα
    let v₀ : R3 := wtBary3 + α⁻¹ • (q - wtBary3)
    have hv_eq_iff : ∀ v : R3, q = (1 - α) • wtBary3 + α • v ↔ v = v₀ := by
      intro v
      constructor
      · intro hq
        ext i
        have hqi : q i = (1 - α) * wtBary3 i + α * v i := by
          rw [hq]; simp
        have hv₀i : v₀ i = wtBary3 i + α⁻¹ * (q i - wtBary3 i) := rfl
        rw [hv₀i, hqi]
        have hdiff : (1 - α) * wtBary3 i + α * v i - wtBary3 i = α * (v i - wtBary3 i) := by ring
        rw [hdiff, inv_mul_cancel_left₀ hα_ne]
        ring
      · rintro rfl
        ext i
        have hv₀i : v₀ i = wtBary3 i + α⁻¹ * (q i - wtBary3 i) := rfl
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv₀i]
        symm
        calc (1 - α) * wtBary3 i + α * (wtBary3 i + α⁻¹ * (q i - wtBary3 i))
            = (1 - α) * wtBary3 i + α * wtBary3 i + α * (α⁻¹ * (q i - wtBary3 i)) := by ring
          _ = (1 - α) * wtBary3 i + α * wtBary3 i + (q i - wtBary3 i) := by
              rw [mul_inv_cancel_left₀ hα_ne]
          _ = q i := by ring
    have hv₀_mul : ∀ i : Fin 3, α * v₀ i = α / 4 + (q i - 1 / 4) := by
      intro i
      have hv₀i : v₀ i = 1 / 4 + α⁻¹ * (q i - 1 / 4) := by
        dsimp [v₀]
        simp [hBary_coord]
      rw [hv₀i]
      calc α * (1 / 4 + α⁻¹ * (q i - 1 / 4))
          = α / 4 + α * (α⁻¹ * (q i - 1 / 4)) := by ring
        _ = α / 4 + (q i - 1 / 4) := by rw [mul_inv_cancel_left₀ hα_ne]
    have hv₀_sum : α * (v₀ 0 + v₀ 1 + v₀ 2) = 3 * α / 4 + (q 0 + q 1 + q 2 - 3 / 4) := by
      have h0 := hv₀_mul 0
      have h1 := hv₀_mul 1
      have h2 := hv₀_mul 2
      linarith
    have hClosed : q ∈ wtClosedHomTet α ↔ wtTetGauge q ≤ α := by
      unfold wtClosedHomTet stdTetSet3 wtTetGauge
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨v, ⟨hv0, hv1, hv2, hvsum⟩, hq⟩
        have hv : v = v₀ := (hv_eq_iff v).mp hq
        subst hv
        have hm0 : 0 ≤ α * v₀ 0 := mul_nonneg (le_of_lt hα) hv0
        have hm1 : 0 ≤ α * v₀ 1 := mul_nonneg (le_of_lt hα) hv1
        have hm2 : 0 ≤ α * v₀ 2 := mul_nonneg (le_of_lt hα) hv2
        have hms : α * (v₀ 0 + v₀ 1 + v₀ 2) ≤ α * 1 :=
          mul_le_mul_of_nonneg_left hvsum (le_of_lt hα)
        rw [hv₀_mul 0] at hm0
        rw [hv₀_mul 1] at hm1
        rw [hv₀_mul 2] at hm2
        rw [hv₀_sum] at hms
        have hle_max : max (q 0 + q 1 + q 2 - 3 / 4)
            (max (1 / 4 - q 0) (max (1 / 4 - q 1) (1 / 4 - q 2))) ≤ α / 4 :=
          max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))
        linarith
      · intro hg
        have hle_max : max (q 0 + q 1 + q 2 - 3 / 4)
            (max (1 / 4 - q 0) (max (1 / 4 - q 1) (1 / 4 - q 2))) ≤ α / 4 := by linarith
        rcases max_le_iff.mp hle_max with ⟨hms, hm012⟩
        rcases max_le_iff.mp hm012 with ⟨hm0, hm12⟩
        rcases max_le_iff.mp hm12 with ⟨hm1, hm2⟩
        refine ⟨v₀, ⟨?_, ?_, ?_, ?_⟩, (hv_eq_iff v₀).mpr rfl⟩
        · by_contra hlt
          have := mul_lt_mul_of_pos_left (not_le.mp hlt) hα
          linarith [hv₀_mul 0]
        · by_contra hlt
          have := mul_lt_mul_of_pos_left (not_le.mp hlt) hα
          linarith [hv₀_mul 1]
        · by_contra hlt
          have := mul_lt_mul_of_pos_left (not_le.mp hlt) hα
          linarith [hv₀_mul 2]
        · by_contra hgt
          have := mul_lt_mul_of_pos_left (not_le.mp hgt) hα
          linarith [hv₀_sum]
    have hOpen : q ∈ wtOpenHomTet α ↔ wtTetGauge q < α := by
      unfold wtOpenHomTet wtOpenTet3 wtTetGauge
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨v, ⟨hv0, hv1, hv2, hvsum⟩, hq⟩
        have hv : v = v₀ := (hv_eq_iff v).mp hq
        subst hv
        have hm0 : α * 0 < α * v₀ 0 := mul_lt_mul_of_pos_left hv0 hα
        have hm1 : α * 0 < α * v₀ 1 := mul_lt_mul_of_pos_left hv1 hα
        have hm2 : α * 0 < α * v₀ 2 := mul_lt_mul_of_pos_left hv2 hα
        have hms : α * (v₀ 0 + v₀ 1 + v₀ 2) < α * 1 := mul_lt_mul_of_pos_left hvsum hα
        rw [hv₀_mul 0] at hm0
        rw [hv₀_mul 1] at hm1
        rw [hv₀_mul 2] at hm2
        rw [hv₀_sum] at hms
        have hlt_max : max (q 0 + q 1 + q 2 - 3 / 4)
            (max (1 / 4 - q 0) (max (1 / 4 - q 1) (1 / 4 - q 2))) < α / 4 :=
          max_lt (by linarith) (max_lt (by linarith) (max_lt (by linarith) (by linarith)))
        linarith
      · intro hg
        have hlt_max : max (q 0 + q 1 + q 2 - 3 / 4)
            (max (1 / 4 - q 0) (max (1 / 4 - q 1) (1 / 4 - q 2))) < α / 4 := by linarith
        rcases max_lt_iff.mp hlt_max with ⟨hms, hm012⟩
        rcases max_lt_iff.mp hm012 with ⟨hm0, hm12⟩
        rcases max_lt_iff.mp hm12 with ⟨hm1, hm2⟩
        refine ⟨v₀, ⟨?_, ?_, ?_, ?_⟩, (hv_eq_iff v₀).mpr rfl⟩
        · by_contra hle
          have := mul_le_mul_of_nonneg_left (not_lt.mp hle) (le_of_lt hα)
          linarith [hv₀_mul 0]
        · by_contra hle
          have := mul_le_mul_of_nonneg_left (not_lt.mp hle) (le_of_lt hα)
          linarith [hv₀_mul 1]
        · by_contra hle
          have := mul_le_mul_of_nonneg_left (not_lt.mp hle) (le_of_lt hα)
          linarith [hv₀_mul 2]
        · by_contra hge
          have := mul_le_mul_of_nonneg_left (not_lt.mp hge) (le_of_lt hα)
          linarith [hv₀_sum]
    have hBdry : q ∈ wtBdryHomTet α ↔ wtTetGauge q = α := by
      unfold wtBdryHomTet
      rw [Set.mem_sdiff, hClosed, hOpen]
      constructor
      · rintro ⟨hle, hnlt⟩; linarith
      · intro heq; exact ⟨le_of_eq heq, by linarith⟩
    exact ⟨hClosed, hOpen, hBdry⟩

  have hTetGauge_flip : ∀ q : R3, wtTetGauge (srbFlip b_flip q) = wtTetGauge q := by
    intro q; cases b_flip
    · rfl
    · dsimp [srbFlip]
      unfold wtTetGauge
      rw [hMk0, hMk1, hMk2]
      have hsum : q 1 + q 0 + q 2 - 3 / 4 = q 0 + q 1 + q 2 - 3 / 4 := by ring
      rw [hsum, max_left_comm (1 / 4 - q 1) (1 / 4 - q 0) (1 / 4 - q 2)]
  have hTetGauge_homog : ∀ c : ℝ, 0 ≤ c → ∀ q : R3,
      wtTetGauge (wtBary3 + c • (q - wtBary3)) = c * wtTetGauge q := by
    intro c hc q
    let q' := wtBary3 + c • (q - wtBary3)
    change wtTetGauge q' = c * wtTetGauge q
    have hq' : ∀ i : Fin 3, q' i = 1 / 4 + c * (q i - 1 / 4) := by
      intro i; dsimp [q']
      simp [hBary_coord]
    unfold wtTetGauge
    rw [hq' 0, hq' 1, hq' 2]
    have hs : (1 / 4 + c * (q 0 - 1 / 4)) + (1 / 4 + c * (q 1 - 1 / 4)) +
        (1 / 4 + c * (q 2 - 1 / 4)) - 3 / 4 = c * (q 0 + q 1 + q 2 - 3 / 4) := by ring
    have hd0 : 1 / 4 - (1 / 4 + c * (q 0 - 1 / 4)) = c * (1 / 4 - q 0) := by ring
    have hd1 : 1 / 4 - (1 / 4 + c * (q 1 - 1 / 4)) = c * (1 / 4 - q 1) := by ring
    have hd2 : 1 / 4 - (1 / 4 + c * (q 2 - 1 / 4)) = c * (1 / 4 - q 2) := by ring
    rw [hs, hd0, hd1, hd2,
      ← mul_max_of_nonneg (1 / 4 - q 1) (1 / 4 - q 2) hc,
      ← mul_max_of_nonneg (1 / 4 - q 0) _ hc,
      ← mul_max_of_nonneg (q 0 + q 1 + q 2 - 3 / 4) _ hc]
    ring

  have hIV0_def : wtInnerTetVert 0 = (3 / 4 : ℝ) • wtBary3 + (1 / 4 : ℝ) • BraidClosure.mkR3 0 0 0 := rfl
  have hIV1_def : wtInnerTetVert 1 = (3 / 4 : ℝ) • wtBary3 + (1 / 4 : ℝ) • BraidClosure.mkR3 1 0 0 := rfl
  have hIV2_def : wtInnerTetVert 2 = (3 / 4 : ℝ) • wtBary3 + (1 / 4 : ℝ) • BraidClosure.mkR3 0 1 0 := rfl
  have hIV0_0 : (wtInnerTetVert 0) 0 = 3 / 16 := by
    rw [hIV0_def]; simp [PiLp.add_apply, PiLp.smul_apply, hBary_coord, hMk0]; norm_num
  have hIV0_1 : (wtInnerTetVert 0) 1 = 3 / 16 := by
    rw [hIV0_def]; simp [PiLp.add_apply, PiLp.smul_apply, hBary_coord, hMk1]; norm_num
  have hIV0_2 : (wtInnerTetVert 0) 2 = 3 / 16 := by
    rw [hIV0_def]; simp [PiLp.add_apply, PiLp.smul_apply, hBary_coord, hMk2]; norm_num
  have hIV1_0 : (wtInnerTetVert 1) 0 = 7 / 16 := by
    rw [hIV1_def]; simp [PiLp.add_apply, PiLp.smul_apply, hBary_coord, hMk0]; norm_num
  have hIV1_1 : (wtInnerTetVert 1) 1 = 3 / 16 := by
    rw [hIV1_def]; simp [PiLp.add_apply, PiLp.smul_apply, hBary_coord, hMk1]; norm_num
  have hIV1_2 : (wtInnerTetVert 1) 2 = 3 / 16 := by
    rw [hIV1_def]; simp [PiLp.add_apply, PiLp.smul_apply, hBary_coord, hMk2]; norm_num
  have hIV2_0 : (wtInnerTetVert 2) 0 = 3 / 16 := by
    rw [hIV2_def]; simp [PiLp.add_apply, PiLp.smul_apply, hBary_coord, hMk0]; norm_num
  have hIV2_1 : (wtInnerTetVert 2) 1 = 7 / 16 := by
    rw [hIV2_def]; simp [PiLp.add_apply, PiLp.smul_apply, hBary_coord, hMk1]; norm_num
  have hIV2_2 : (wtInnerTetVert 2) 2 = 3 / 16 := by
    rw [hIV2_def]; simp [PiLp.add_apply, PiLp.smul_apply, hBary_coord, hMk2]; norm_num

  have hBetaIn_global : ∀ u0 u1 : ℝ,
      let α₀ := 2 / 3 - (u0 + u1) / 2
      let α₁ := 1 / 6 + u0 / 2
      let α₂ := 1 / 6 + u1 / 2
      srbBetaIn u0 u1 = α₀ • wtInnerTetVert 0 + α₁ • wtInnerTetVert 1 + α₂ • wtInnerTetVert 2 ∧
      srbUIn (srbBetaIn u0 u1) = (u0, u1) ∧
      srbFlip b_flip (srbBetaIn u0 u1) = α₀ • wtInnerTetVert 0 +
        (if b_flip then α₂ else α₁) • wtInnerTetVert 1 +
        (if b_flip then α₁ else α₂) • wtInnerTetVert 2 := by
    intro u0 u1
    dsimp only
    have h1 : srbBetaIn u0 u1 =
        (2 / 3 - (u0 + u1) / 2) • wtInnerTetVert 0 +
        (1 / 6 + u0 / 2) • wtInnerTetVert 1 +
        (1 / 6 + u1 / 2) • wtInnerTetVert 2 := by
      ext i
      fin_cases i
      · change (srbBetaIn u0 u1) 0 =
          ((2 / 3 - (u0 + u1) / 2) • wtInnerTetVert 0 +
           (1 / 6 + u0 / 2) • wtInnerTetVert 1 +
           (1 / 6 + u1 / 2) • wtInnerTetVert 2) 0
        simp only [srbBetaIn, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          hMk0, hIV0_0, hIV1_0, hIV2_0]
        ring
      · change (srbBetaIn u0 u1) 1 =
          ((2 / 3 - (u0 + u1) / 2) • wtInnerTetVert 0 +
           (1 / 6 + u0 / 2) • wtInnerTetVert 1 +
           (1 / 6 + u1 / 2) • wtInnerTetVert 2) 1
        simp only [srbBetaIn, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          hMk1, hIV0_1, hIV1_1, hIV2_1]
        ring
      · change (srbBetaIn u0 u1) 2 =
          ((2 / 3 - (u0 + u1) / 2) • wtInnerTetVert 0 +
           (1 / 6 + u0 / 2) • wtInnerTetVert 1 +
           (1 / 6 + u1 / 2) • wtInnerTetVert 2) 2
        simp only [srbBetaIn, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          hMk2, hIV0_2, hIV1_2, hIV2_2]
        ring
    have h2 : srbUIn (srbBetaIn u0 u1) = (u0, u1) := by
      unfold srbUIn srbBetaIn
      rw [hMk0, hMk1]
      ext <;> dsimp <;> ring
    have h3 : srbFlip b_flip (srbBetaIn u0 u1) =
        (2 / 3 - (u0 + u1) / 2) • wtInnerTetVert 0 +
        (if b_flip then 1 / 6 + u1 / 2 else 1 / 6 + u0 / 2) • wtInnerTetVert 1 +
        (if b_flip then 1 / 6 + u0 / 2 else 1 / 6 + u1 / 2) • wtInnerTetVert 2 := by
      cases b_flip
      · exact h1
      · ext i
        fin_cases i
        · change (srbFlip true (srbBetaIn u0 u1)) 0 =
            ((2 / 3 - (u0 + u1) / 2) • wtInnerTetVert 0 +
             (1 / 6 + u1 / 2) • wtInnerTetVert 1 +
             (1 / 6 + u0 / 2) • wtInnerTetVert 2) 0
          dsimp [srbFlip, srbBetaIn]
          simp only [hMk0, hMk1, hIV0_0, hIV1_0, hIV2_0]
          ring
        · change (srbFlip true (srbBetaIn u0 u1)) 1 =
            ((2 / 3 - (u0 + u1) / 2) • wtInnerTetVert 0 +
             (1 / 6 + u1 / 2) • wtInnerTetVert 1 +
             (1 / 6 + u0 / 2) • wtInnerTetVert 2) 1
          dsimp [srbFlip, srbBetaIn]
          simp only [hMk0, hMk1, hIV0_1, hIV1_1, hIV2_1]
          ring
        · change (srbFlip true (srbBetaIn u0 u1)) 2 =
            ((2 / 3 - (u0 + u1) / 2) • wtInnerTetVert 0 +
             (1 / 6 + u1 / 2) • wtInnerTetVert 1 +
             (1 / 6 + u0 / 2) • wtInnerTetVert 2) 2
          dsimp [srbFlip, srbBetaIn]
          simp only [hMk2, hIV0_2, hIV1_2, hIV2_2]
          ring
    exact ⟨h1, h2, h3⟩

  have hBetaIn_UIn : ∀ q : R3, q 2 = 3 / 16 → srbBetaIn (srbUIn q).1 (srbUIn q).2 = q := by
    intro q hq2
    ext i
    unfold srbBetaIn srbUIn
    fin_cases i
    · change (BraidClosure.mkR3 _ _ _) 0 = q 0; rw [hMk0]; ring
    · change (BraidClosure.mkR3 _ _ _) 1 = q 1; rw [hMk1]; ring
    · change (BraidClosure.mkR3 _ _ _) 2 = q 2; rw [hMk2, hq2]

  let P₀ := srbBp B₀ B₁ B₂ 0
  let P₁ := srbBp B₀ B₁ B₂ 1
  let P₂ := srbBp B₀ B₁ B₂ 2
  have hP0_eq : P₀ = (2 / 3 : ℝ) • B₀ + (1 / 6 : ℝ) • B₁ + (1 / 6 : ℝ) • B₂ := rfl
  have hP1_eq : P₁ = (1 / 6 : ℝ) • B₀ + (2 / 3 : ℝ) • B₁ + (1 / 6 : ℝ) • B₂ := rfl
  have hP2_eq : P₂ = (1 / 6 : ℝ) • B₀ + (1 / 6 : ℝ) • B₁ + (2 / 3 : ℝ) • B₂ := rfl
  have hP1_sub : ∀ i : Fin 3, P₁ i - P₀ i = (1 / 2 : ℝ) * (B₁ i - B₀ i) := by
    intro i; rw [hP1_eq, hP0_eq]; simp [PiLp.add_apply, PiLp.smul_apply]; ring
  have hP2_sub : ∀ i : Fin 3, P₂ i - P₀ i = (1 / 2 : ℝ) * (B₂ i - B₀ i) := by
    intro i; rw [hP2_eq, hP0_eq]; simp [PiLp.add_apply, PiLp.smul_apply]; ring
  have hP0_2 : P₀ 2 = -(1 / 8 : ℝ) := by
    rw [hP0_eq]; simp [PiLp.add_apply, PiLp.smul_apply, hB₀_2, hB₁_2, hB₂_2]; ring
  have hP1_2 : P₁ 2 = -(1 / 8 : ℝ) := by
    rw [hP1_eq]; simp [PiLp.add_apply, PiLp.smul_apply, hB₀_2, hB₁_2, hB₂_2]; ring
  have hP2_2 : P₂ 2 = -(1 / 8 : ℝ) := by
    rw [hP2_eq]; simp [PiLp.add_apply, PiLp.smul_apply, hB₀_2, hB₁_2, hB₂_2]; ring
  let detP : ℝ := (P₁ 0 - P₀ 0) * (P₂ 1 - P₀ 1) - (P₁ 1 - P₀ 1) * (P₂ 0 - P₀ 0)
  have hDetP_eq :
      detP = (1 / 4 : ℝ) * ((B₁ 0 - B₀ 0) * (B₂ 1 - B₀ 1) - (B₁ 1 - B₀ 1) * (B₂ 0 - B₀ 0)) := by
    dsimp [detP]; rw [hP1_sub 0, hP2_sub 1, hP1_sub 1, hP2_sub 0]; ring
  have hDetP_pos : 0 < detP := by linarith
  have hDetP_ne : detP ≠ 0 := ne_of_gt hDetP_pos

  have hBetaPlus_coord : ∀ (u0 u1 : ℝ) (i : Fin 3),
      (srbBetaPlus B₀ B₁ B₂ u0 u1) i = P₀ i + u0 * (P₁ i - P₀ i) + u1 * (P₂ i - P₀ i) := by
    intro u0 u1 i
    change ((1 - u0 - u1) • P₀ + u0 • P₁ + u1 • P₂) i = _
    simp [PiLp.add_apply, PiLp.smul_apply]
    ring
  have hUPlus_Beta : ∀ u0 u1 : ℝ, srbUPlus B₀ B₁ B₂ (srbBetaPlus B₀ B₁ B₂ u0 u1) = (u0, u1) := by
    intro u0 u1
    unfold srbUPlus
    change (((srbBetaPlus B₀ B₁ B₂ u0 u1 0 - P₀ 0) * (P₂ 1 - P₀ 1) -
             (srbBetaPlus B₀ B₁ B₂ u0 u1 1 - P₀ 1) * (P₂ 0 - P₀ 0)) / detP,
            ((P₁ 0 - P₀ 0) * (srbBetaPlus B₀ B₁ B₂ u0 u1 1 - P₀ 1) -
             (P₁ 1 - P₀ 1) * (srbBetaPlus B₀ B₁ B₂ u0 u1 0 - P₀ 0)) / detP) = (u0, u1)
    rw [hBetaPlus_coord u0 u1 0, hBetaPlus_coord u0 u1 1]
    have hn0 : (P₀ 0 + u0 * (P₁ 0 - P₀ 0) + u1 * (P₂ 0 - P₀ 0) - P₀ 0) * (P₂ 1 - P₀ 1) -
        (P₀ 1 + u0 * (P₁ 1 - P₀ 1) + u1 * (P₂ 1 - P₀ 1) - P₀ 1) * (P₂ 0 - P₀ 0) = u0 * detP := by
      dsimp [detP]; ring
    have hn1 : (P₁ 0 - P₀ 0) * (P₀ 1 + u0 * (P₁ 1 - P₀ 1) + u1 * (P₂ 1 - P₀ 1) - P₀ 1) -
        (P₁ 1 - P₀ 1) * (P₀ 0 + u0 * (P₁ 0 - P₀ 0) + u1 * (P₂ 0 - P₀ 0) - P₀ 0) = u1 * detP := by
      dsimp [detP]; ring
    rw [hn0, hn1, mul_div_cancel_right₀ u0 hDetP_ne, mul_div_cancel_right₀ u1 hDetP_ne]

  have hBeta_UPlus_01 : ∀ y : R3,
      let u := srbUPlus B₀ B₁ B₂ y
      (srbBetaPlus B₀ B₁ B₂ u.1 u.2) 0 = y 0 ∧
      (srbBetaPlus B₀ B₁ B₂ u.1 u.2) 1 = y 1 ∧
      (srbBetaPlus B₀ B₁ B₂ u.1 u.2) 2 = -(1 / 8 : ℝ) := by
    intro y
    dsimp only
    rw [hBetaPlus_coord _ _ 0, hBetaPlus_coord _ _ 1, hBetaPlus_coord _ _ 2]
    refine ⟨?_, ?_, ?_⟩
    · change P₀ 0 + (((y 0 - P₀ 0) * (P₂ 1 - P₀ 1) - (y 1 - P₀ 1) * (P₂ 0 - P₀ 0)) / detP) * (P₁ 0 - P₀ 0) +
          (((P₁ 0 - P₀ 0) * (y 1 - P₀ 1) - (P₁ 1 - P₀ 1) * (y 0 - P₀ 0)) / detP) * (P₂ 0 - P₀ 0) = y 0
      have hnum : ((y 0 - P₀ 0) * (P₂ 1 - P₀ 1) - (y 1 - P₀ 1) * (P₂ 0 - P₀ 0)) * (P₁ 0 - P₀ 0) +
          ((P₁ 0 - P₀ 0) * (y 1 - P₀ 1) - (P₁ 1 - P₀ 1) * (y 0 - P₀ 0)) * (P₂ 0 - P₀ 0) =
          (y 0 - P₀ 0) * detP := by
        dsimp [detP]; ring
      calc P₀ 0 + (((y 0 - P₀ 0) * (P₂ 1 - P₀ 1) - (y 1 - P₀ 1) * (P₂ 0 - P₀ 0)) / detP) * (P₁ 0 - P₀ 0) +
            (((P₁ 0 - P₀ 0) * (y 1 - P₀ 1) - (P₁ 1 - P₀ 1) * (y 0 - P₀ 0)) / detP) * (P₂ 0 - P₀ 0)
          = P₀ 0 + (((y 0 - P₀ 0) * (P₂ 1 - P₀ 1) - (y 1 - P₀ 1) * (P₂ 0 - P₀ 0)) * (P₁ 0 - P₀ 0) +
              ((P₁ 0 - P₀ 0) * (y 1 - P₀ 1) - (P₁ 1 - P₀ 1) * (y 0 - P₀ 0)) * (P₂ 0 - P₀ 0)) / detP := by ring
        _ = P₀ 0 + ((y 0 - P₀ 0) * detP) / detP := by rw [hnum]
        _ = P₀ 0 + (y 0 - P₀ 0) := by rw [mul_div_cancel_right₀ _ hDetP_ne]
        _ = y 0 := by ring
    · change P₀ 1 + (((y 0 - P₀ 0) * (P₂ 1 - P₀ 1) - (y 1 - P₀ 1) * (P₂ 0 - P₀ 0)) / detP) * (P₁ 1 - P₀ 1) +
          (((P₁ 0 - P₀ 0) * (y 1 - P₀ 1) - (P₁ 1 - P₀ 1) * (y 0 - P₀ 0)) / detP) * (P₂ 1 - P₀ 1) = y 1
      have hnum : ((y 0 - P₀ 0) * (P₂ 1 - P₀ 1) - (y 1 - P₀ 1) * (P₂ 0 - P₀ 0)) * (P₁ 1 - P₀ 1) +
          ((P₁ 0 - P₀ 0) * (y 1 - P₀ 1) - (P₁ 1 - P₀ 1) * (y 0 - P₀ 0)) * (P₂ 1 - P₀ 1) =
          (y 1 - P₀ 1) * detP := by
        dsimp [detP]; ring
      calc P₀ 1 + (((y 0 - P₀ 0) * (P₂ 1 - P₀ 1) - (y 1 - P₀ 1) * (P₂ 0 - P₀ 0)) / detP) * (P₁ 1 - P₀ 1) +
            (((P₁ 0 - P₀ 0) * (y 1 - P₀ 1) - (P₁ 1 - P₀ 1) * (y 0 - P₀ 0)) / detP) * (P₂ 1 - P₀ 1)
          = P₀ 1 + (((y 0 - P₀ 0) * (P₂ 1 - P₀ 1) - (y 1 - P₀ 1) * (P₂ 0 - P₀ 0)) * (P₁ 1 - P₀ 1) +
              ((P₁ 0 - P₀ 0) * (y 1 - P₀ 1) - (P₁ 1 - P₀ 1) * (y 0 - P₀ 0)) * (P₂ 1 - P₀ 1)) / detP := by ring
        _ = P₀ 1 + ((y 1 - P₀ 1) * detP) / detP := by rw [hnum]
        _ = P₀ 1 + (y 1 - P₀ 1) := by rw [mul_div_cancel_right₀ _ hDetP_ne]
        _ = y 1 := by ring
    · rw [hP0_2, hP1_2, hP2_2]; ring

  have hBeta_wide : ∀ u0 u1 : ℝ, srbRhoTri u0 u1 ≤ 5 / 4 →
      let α₀ := 2 / 3 - (u0 + u1) / 2
      let α₁ := 1 / 6 + u0 / 2
      let α₂ := 1 / 6 + u1 / 2
      0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
      srbBetaPlus B₀ B₁ B₂ u0 u1 = α₀ • B₀ + α₁ • B₁ + α₂ • B₂ ∧
      srbBetaPlus B₀ B₁ B₂ u0 u1 ∈ wtBaseFace3 ∧
      srbBetaPlus B₀ B₁ B₂ u0 u1 ∈ closedCube3 (1 / 8) \ openCube3 (1 / 8) ∧
      srbCubeNorm (srbBetaPlus B₀ B₁ B₂ u0 u1) = 1 / 8 ∧
      srbUPlus B₀ B₁ B₂ (srbBetaPlus B₀ B₁ B₂ u0 u1) = (u0, u1) ∧
      srbRhoHatPlus B₀ B₁ B₂ (srbBetaPlus B₀ B₁ B₂ u0 u1) = srbRhoTri u0 u1 ∧
      srbBetaIn u0 u1 ∈ wtBdryHomTet (1 / 4) ∧
      srbRhoHatIn (srbBetaIn u0 u1) = srbRhoTri u0 u1 := by
    intro u0 u1 hrho
    obtain ⟨hu0, hu1, hu01⟩ := (hRhoTri_le54 u0 u1).mp hrho
    let α₀ := 2 / 3 - (u0 + u1) / 2
    let α₁ := 1 / 6 + u0 / 2
    let α₂ := 1 / 6 + u1 / 2
    have hα₀_pos : 0 < α₀ := by dsimp [α₀]; linarith
    have hα₀_nn : 0 ≤ α₀ := le_of_lt hα₀_pos
    have hα₁_nn : 0 ≤ α₁ := by dsimp [α₁]; linarith
    have hα₂_nn : 0 ≤ α₂ := by dsimp [α₂]; linarith
    have hα_sum : α₀ + α₁ + α₂ = 1 := by dsimp [α₀, α₁, α₂]; ring
    let bp := srbBetaPlus B₀ B₁ B₂ u0 u1
    have hbp_bary : bp = α₀ • B₀ + α₁ • B₁ + α₂ • B₂ := by
      ext i
      change ((1 - u0 - u1) • P₀ + u0 • P₁ + u1 • P₂) i = (α₀ • B₀ + α₁ • B₁ + α₂ • B₂) i
      rw [hP0_eq, hP1_eq, hP2_eq]
      dsimp [α₀, α₁, α₂]
      simp
      ring
    have hbp_xy : ∀ c : Fin 3, |B₀ c| < 1 / 8 → |B₁ c| < 1 / 8 → |B₂ c| < 1 / 8 → |bp c| < 1 / 8 := by
      intro c hc0 hc1 hc2
      have hbpc : bp c = α₀ * B₀ c + α₁ * B₁ c + α₂ * B₂ c := by
        rw [hbp_bary]; simp
      have htri : |bp c| ≤ α₀ * |B₀ c| + α₁ * |B₁ c| + α₂ * |B₂ c| := by
        rw [hbpc]
        calc |α₀ * B₀ c + α₁ * B₁ c + α₂ * B₂ c|
            ≤ |α₀ * B₀ c + α₁ * B₁ c| + |α₂ * B₂ c| := abs_add_le _ _
          _ ≤ |α₀ * B₀ c| + |α₁ * B₁ c| + |α₂ * B₂ c| := add_le_add (abs_add_le _ _) le_rfl
          _ = α₀ * |B₀ c| + α₁ * |B₁ c| + α₂ * |B₂ c| := by
              rw [abs_mul, abs_mul, abs_mul,
                abs_of_nonneg hα₀_nn, abs_of_nonneg hα₁_nn, abs_of_nonneg hα₂_nn]
      have ht0 : α₀ * |B₀ c| < α₀ * (1 / 8) := mul_lt_mul_of_pos_left hc0 hα₀_pos
      have ht1 : α₁ * |B₁ c| ≤ α₁ * (1 / 8) := mul_le_mul_of_nonneg_left (le_of_lt hc1) hα₁_nn
      have ht2 : α₂ * |B₂ c| ≤ α₂ * (1 / 8) := mul_le_mul_of_nonneg_left (le_of_lt hc2) hα₂_nn
      linarith
    have hbp_2 : bp 2 = -(1 / 8 : ℝ) := by
      rw [hbp_bary]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hB₀_2, hB₁_2, hB₂_2]
      linarith
    have hbp_face : bp ∈ wtBaseFace3 :=
      ⟨hbp_xy 0 hB₀_0 hB₁_0 hB₂_0, hbp_xy 1 hB₀_1 hB₁_1 hB₂_1, hbp_2⟩
    have hbp_abs2 : |bp 2| = 1 / 8 := by rw [hbp_2]; norm_num
    have hbp_norm : srbCubeNorm bp = 1 / 8 := by
      unfold srbCubeNorm
      apply le_antisymm
      · exact max_le (le_of_lt hbp_face.1) (max_le (le_of_lt hbp_face.2.1) (le_of_eq hbp_abs2))
      · calc (1 / 8 : ℝ) = |bp 2| := hbp_abs2.symm
          _ ≤ max (|bp 1|) (|bp 2|) := le_max_right _ _
          _ ≤ max (|bp 0|) (max (|bp 1|) (|bp 2|)) := le_max_right _ _
    have hbp_bdry : bp ∈ closedCube3 (1 / 8) \ openCube3 (1 / 8) := by
      rw [Set.mem_sdiff, (hCube_iff (1 / 8) bp).1, (hCube_iff (1 / 8) bp).2, hbp_norm]
      exact ⟨le_rfl, lt_irrefl _⟩
    have hbp_hat : srbRhoHatPlus B₀ B₁ B₂ bp = srbRhoTri u0 u1 := by
      unfold srbRhoHatPlus
      rw [hUPlus_Beta u0 u1, hbp_2]
      have hz : (10 : ℝ) * (-(1 / 8 : ℝ) + 1 / 8) = 0 := by norm_num
      rw [hz]
      exact max_eq_left (hRhoTri_nn u0 u1)
    let q_in := srbBetaIn u0 u1
    have hqin_gauge : wtTetGauge q_in = 1 / 4 := by
      unfold wtTetGauge
      have hq0 : q_in 0 = 11 / 48 + u0 / 8 := rfl
      have hq1 : q_in 1 = 11 / 48 + u1 / 8 := rfl
      have hq2 : q_in 2 = 3 / 16 := rfl
      rw [hq0, hq1, hq2]
      have hmax_eq : max ((11 / 48 + u0 / 8) + (11 / 48 + u1 / 8) + 3 / 16 - 3 / 4)
          (max (1 / 4 - (11 / 48 + u0 / 8))
            (max (1 / 4 - (11 / 48 + u1 / 8)) (1 / 4 - 3 / 16))) = 1 / 16 := by
        apply le_antisymm
        · exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by norm_num)))
        · calc (1 / 16 : ℝ) = 1 / 4 - 3 / 16 := by norm_num
            _ ≤ max (1 / 4 - (11 / 48 + u1 / 8)) (1 / 4 - 3 / 16) := le_max_right _ _
            _ ≤ max (1 / 4 - (11 / 48 + u0 / 8)) _ := le_max_right _ _
            _ ≤ max ((11 / 48 + u0 / 8) + (11 / 48 + u1 / 8) + 3 / 16 - 3 / 4) _ := le_max_right _ _
      rw [hmax_eq]; norm_num
    have hqin_bdry : q_in ∈ wtBdryHomTet (1 / 4) :=
      ((hTetGauge_iff (1 / 4) (by norm_num) q_in).2.2).mpr hqin_gauge
    have hqin_hat : srbRhoHatIn q_in = srbRhoTri u0 u1 := by
      unfold srbRhoHatIn
      have hu_in : srbUIn q_in = (u0, u1) := (hBetaIn_global u0 u1).2.1
      have hq2 : q_in 2 = 3 / 16 := rfl
      rw [hu_in, hq2]
      have hz : (48 : ℝ) * ((3 / 16 : ℝ) - 3 / 16) = 0 := by norm_num
      rw [hz]
      exact max_eq_left (hRhoTri_nn u0 u1)
    exact ⟨hα₀_nn, hα₁_nn, hα₂_nn, hα_sum, hbp_bary, hbp_face, hbp_bdry, hbp_norm,
      hUPlus_Beta u0 u1, hbp_hat, hqin_bdry, hqin_hat⟩

  have hCubeBdry_props : ∀ y₀ ∈ closedCube3 (1 / 8) \ openCube3 (1 / 8),
      srbCubeNorm y₀ = 1 / 8 ∧
      (srbRhoHatPlus B₀ B₁ B₂ y₀ < 1 ↔
        y₀ ∈ wtRelOpenTri3 (srbBp B₀ B₁ B₂ 0) (srbBp B₀ B₁ B₂ 1) (srbBp B₀ B₁ B₂ 2)) ∧
      (srbRhoHatPlus B₀ B₁ B₂ y₀ ≤ 5 / 4 ↔
        (y₀ 2 = -(1 / 8 : ℝ) ∧
         srbRhoTri (srbUPlus B₀ B₁ B₂ y₀).1 (srbUPlus B₀ B₁ B₂ y₀).2 ≤ 5 / 4 ∧
         srbBetaPlus B₀ B₁ B₂ (srbUPlus B₀ B₁ B₂ y₀).1 (srbUPlus B₀ B₁ B₂ y₀).2 = y₀)) := by
    intro y₀ hy₀
    have hy₀_le : srbCubeNorm y₀ ≤ 1 / 8 := ((hCube_iff (1 / 8) y₀).1).mp hy₀.1
    have hy₀_nlt : ¬ srbCubeNorm y₀ < 1 / 8 := fun hlt => hy₀.2 (((hCube_iff (1 / 8) y₀).2).mpr hlt)
    have hy₀_norm : srbCubeNorm y₀ = 1 / 8 := by linarith
    have hLe54 : srbRhoHatPlus B₀ B₁ B₂ y₀ ≤ 5 / 4 ↔
        (y₀ 2 = -(1 / 8 : ℝ) ∧
         srbRhoTri (srbUPlus B₀ B₁ B₂ y₀).1 (srbUPlus B₀ B₁ B₂ y₀).2 ≤ 5 / 4 ∧
         srbBetaPlus B₀ B₁ B₂ (srbUPlus B₀ B₁ B₂ y₀).1 (srbUPlus B₀ B₁ B₂ y₀).2 = y₀) := by
      constructor
      · intro hrh
        unfold srbRhoHatPlus at hrh
        rcases max_le_iff.mp hrh with ⟨hrho_le, hpen_le⟩
        let u := srbUPlus B₀ B₁ B₂ y₀
        have hbp_face : srbBetaPlus B₀ B₁ B₂ u.1 u.2 ∈ wtBaseFace3 :=
          (hBeta_wide u.1 u.2 hrho_le).2.2.2.2.2.1
        obtain ⟨hc0, hc1, hc2⟩ := hBeta_UPlus_01 y₀
        have hy0_0 : |y₀ 0| < 1 / 8 := by rw [← hc0]; exact hbp_face.1
        have hy0_1 : |y₀ 1| < 1 / 8 := by rw [← hc1]; exact hbp_face.2.1
        have hy0_abs2_le : |y₀ 2| ≤ 1 / 8 := by
          linarith [hCoord_le_cubeNorm y₀ 2]
        have hy0_abs2 : |y₀ 2| = 1 / 8 := by
          by_contra hne2
          have hlt2 : |y₀ 2| < 1 / 8 := lt_of_le_of_ne hy0_abs2_le hne2
          have hlt_norm : srbCubeNorm y₀ < 1 / 8 := by
            unfold srbCubeNorm
            exact max_lt hy0_0 (max_lt hy0_1 hlt2)
          linarith
        have hy0_2 : y₀ 2 = -(1 / 8 : ℝ) := by
          rcases le_or_gt 0 (y₀ 2) with hnn | hneg
          · exfalso
            have hpos2 : y₀ 2 = 1 / 8 := by rw [abs_of_nonneg hnn] at hy0_abs2; exact hy0_abs2
            linarith
          · rw [abs_of_neg hneg] at hy0_abs2
            linarith
        have hbeta_eq : srbBetaPlus B₀ B₁ B₂ u.1 u.2 = y₀ := by
          ext i; fin_cases i
          · exact hc0
          · exact hc1
          · change (srbBetaPlus B₀ B₁ B₂ (srbUPlus B₀ B₁ B₂ y₀).1 (srbUPlus B₀ B₁ B₂ y₀).2) 2 = y₀ 2
            rw [hc2, hy0_2]
        exact ⟨hy0_2, hrho_le, hbeta_eq⟩
      · rintro ⟨hy0_2, hrho_le, _⟩
        unfold srbRhoHatPlus
        rw [hy0_2]
        exact max_le hrho_le (by norm_num)
    have hLt1 : srbRhoHatPlus B₀ B₁ B₂ y₀ < 1 ↔
        y₀ ∈ wtRelOpenTri3 (srbBp B₀ B₁ B₂ 0) (srbBp B₀ B₁ B₂ 1) (srbBp B₀ B₁ B₂ 2) := by
      constructor
      · intro hlt
        obtain ⟨_, _, hbeta_eq⟩ := hLe54.mp (by linarith)
        have hrho_lt1 : srbRhoTri (srbUPlus B₀ B₁ B₂ y₀).1 (srbUPlus B₀ B₁ B₂ y₀).2 < 1 := by
          unfold srbRhoHatPlus at hlt
          exact lt_of_le_of_lt (le_max_left _ _) hlt
        obtain ⟨hu0, hu1, hu01⟩ := (hRhoTri_lt1 _ _).mp hrho_lt1
        refine ⟨1 - (srbUPlus B₀ B₁ B₂ y₀).1 - (srbUPlus B₀ B₁ B₂ y₀).2,
          (srbUPlus B₀ B₁ B₂ y₀).1, (srbUPlus B₀ B₁ B₂ y₀).2,
          by linarith, hu0, hu1, by ring, ?_⟩
        exact hbeta_eq.symm
      · rintro ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, hy₀_eq⟩
        have hβ₀_eq : β₀ = 1 - β₁ - β₂ := by linarith
        have hy₀_beta : y₀ = srbBetaPlus B₀ B₁ B₂ β₁ β₂ := by
          rw [hy₀_eq, hβ₀_eq]; rfl
        have hrho_lt1 : srbRhoTri β₁ β₂ < 1 :=
          (hRhoTri_lt1 β₁ β₂).mpr ⟨hβ₁, hβ₂, by linarith⟩
        have hhat_eq : srbRhoHatPlus B₀ B₁ B₂ (srbBetaPlus B₀ B₁ B₂ β₁ β₂) = srbRhoTri β₁ β₂ :=
          (hBeta_wide β₁ β₂ (by linarith)).2.2.2.2.2.2.2.2.2.1
        rw [hy₀_beta, hhat_eq]
        exact hrho_lt1
    exact ⟨hy₀_norm, hLt1, hLe54⟩

  have hTetBdry_props : ∀ q₀ ∈ wtBdryHomTet (1 / 4),
      (srbRhoHatIn q₀ < 1 ↔ (∃ u0 u1 : ℝ, 0 < u0 ∧ 0 < u1 ∧ u0 + u1 < 1 ∧ q₀ = srbBetaIn u0 u1)) ∧
      (srbRhoHatIn q₀ ≤ 5 / 4 ↔
        (q₀ 2 = (3 / 16 : ℝ) ∧
         srbRhoTri (srbUIn q₀).1 (srbUIn q₀).2 ≤ 5 / 4 ∧
         srbBetaIn (srbUIn q₀).1 (srbUIn q₀).2 = q₀)) := by
    intro q₀ hq₀
    have hg : wtTetGauge q₀ = 1 / 4 := ((hTetGauge_iff (1 / 4) (by norm_num) q₀).2.2).mp hq₀
    let M := max (q₀ 0 + q₀ 1 + q₀ 2 - 3 / 4)
      (max (1 / 4 - q₀ 0) (max (1 / 4 - q₀ 1) (1 / 4 - q₀ 2)))
    have hM : M = 1 / 16 := by
      change 4 * M = 1 / 4 at hg
      linarith
    have h14_q2 : 1 / 4 - q₀ 2 ≤ M :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hq2_ge : 3 / 16 ≤ q₀ 2 := by linarith
    have hInLe54 : srbRhoHatIn q₀ ≤ 5 / 4 ↔
        (q₀ 2 = (3 / 16 : ℝ) ∧
         srbRhoTri (srbUIn q₀).1 (srbUIn q₀).2 ≤ 5 / 4 ∧
         srbBetaIn (srbUIn q₀).1 (srbUIn q₀).2 = q₀) := by
      constructor
      · intro hrh
        unfold srbRhoHatIn at hrh
        rcases max_le_iff.mp hrh with ⟨hrho_le, hpen_le⟩
        obtain ⟨hu0, hu1, hu01⟩ := (hRhoTri_le54 _ _).mp hrho_le
        change -(1 / 12 : ℝ) ≤ 8 * (q₀ 0 - 11 / 48) at hu0
        change -(1 / 12 : ℝ) ≤ 8 * (q₀ 1 - 11 / 48) at hu1
        change 8 * (q₀ 0 - 11 / 48) + 8 * (q₀ 1 - 11 / 48) ≤ 13 / 12 at hu01
        have hq2_eq : q₀ 2 = 3 / 16 := by
          by_contra hne
          have hq2_gt : 3 / 16 < q₀ 2 := lt_of_le_of_ne hq2_ge (Ne.symm hne)
          have hlt_M : M < 1 / 16 :=
            max_lt (by linarith) (max_lt (by linarith) (max_lt (by linarith) (by linarith)))
          linarith
        exact ⟨hq2_eq, hrho_le, hBetaIn_UIn q₀ hq2_eq⟩
      · rintro ⟨hq2_eq, hrho_le, _⟩
        unfold srbRhoHatIn
        rw [hq2_eq]
        exact max_le hrho_le (by norm_num)
    have hInLt1 : srbRhoHatIn q₀ < 1 ↔
        (∃ u0 u1 : ℝ, 0 < u0 ∧ 0 < u1 ∧ u0 + u1 < 1 ∧ q₀ = srbBetaIn u0 u1) := by
      constructor
      · intro hlt
        obtain ⟨_, _, hbeta⟩ := hInLe54.mp (by linarith)
        have hrho_lt1 : srbRhoTri (srbUIn q₀).1 (srbUIn q₀).2 < 1 := by
          unfold srbRhoHatIn at hlt
          exact lt_of_le_of_lt (le_max_left _ _) hlt
        obtain ⟨hu0, hu1, hu01⟩ := (hRhoTri_lt1 _ _).mp hrho_lt1
        exact ⟨(srbUIn q₀).1, (srbUIn q₀).2, hu0, hu1, hu01, hbeta.symm⟩
      · rintro ⟨u0, u1, hu0, hu1, hu01, rfl⟩
        have hrho_lt1 : srbRhoTri u0 u1 < 1 :=
          (hRhoTri_lt1 u0 u1).mpr ⟨hu0, hu1, hu01⟩
        have hhat : srbRhoHatIn (srbBetaIn u0 u1) = srbRhoTri u0 u1 :=
          (hBeta_wide u0 u1 (by linarith)).2.2.2.2.2.2.2.2.2.2.2
        rw [hhat]
        exact hrho_lt1
    exact ⟨hInLt1, hInLe54⟩

  have hInj_torus : Set.InjOn torus3Proj (closedCube3 (5 / 32)) := by
    intro x hx y hy hEq
    ext i
    have hqi : (QuotientAddGroup.mk (x i) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (y i) := by
      unfold torus3Proj at hEq
      fin_cases i
      · exact congrArg Prod.fst hEq
      · exact congrArg (fun p => p.2.1) hEq
      · exact congrArg (fun p => p.2.2) hEq
    have hsub : (QuotientAddGroup.mk (x i - y i) : AddCircle (1 : ℝ)) = 0 := by
      rw [QuotientAddGroup.mk_sub, sub_eq_zero]
      exact hqi
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hsub
    have hk' : (k : ℝ) = x i - y i := by simpa [zsmul_one] using hk
    rcases abs_le.mp (hx i) with ⟨hx1, hx2⟩
    rcases abs_le.mp (hy i) with ⟨hy1, hy2⟩
    have hlo : (-1 : ℝ) < (k : ℝ) := by linarith
    have hhi : (k : ℝ) < (1 : ℝ) := by linarith
    have hk_lo : (-1 : ℤ) < k := by exact_mod_cast hlo
    have hk_hi : k < (1 : ℤ) := by exact_mod_cast hhi
    have hk0 : k = 0 := by omega
    simp only [hk0, Int.cast_zero] at hk'
    linarith

  have hCollar_disj : ∀ y ∈ closedCube3 (5 / 32) \ openCube3 (1 / 8),
      torus3Proj y ∈ (Set.univ : Set Torus3) \ (torus3Proj '' openCube3 (1 / 8)) := by
    rintro y ⟨hy_cl, hy_nop⟩
    refine ⟨Set.mem_univ _, ?_⟩
    rintro ⟨y', hy'_op, hy'_eq⟩
    have hy'_cl : y' ∈ closedCube3 (5 / 32) := fun i =>
      le_of_lt (lt_trans (hy'_op i) (by norm_num))
    have heq : y' = y := hInj_torus hy'_cl hy_cl hy'_eq
    exact hy_nop (heq ▸ hy'_op)

  have hClosed_compl : IsClosed ((Set.univ : Set Torus3) \ (torus3Proj '' openCube3 (5 / 32))) := by
    let q1 : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
    let I : Set ℝ := Set.Ioo (-(5 / 32 : ℝ)) (5 / 32)
    have hImg_eq : torus3Proj '' openCube3 (5 / 32) = (q1 '' I) ×ˢ ((q1 '' I) ×ˢ (q1 '' I)) := by
      ext ⟨p₀, p₁, p₂⟩
      constructor
      · rintro ⟨x, hx, hEq⟩
        unfold torus3Proj at hEq
        rcases Prod.mk.inj hEq with ⟨h0, h12⟩
        rcases Prod.mk.inj h12 with ⟨h1, h2⟩
        exact ⟨⟨x 0, abs_lt.mp (hx 0), h0⟩,
          ⟨x 1, abs_lt.mp (hx 1), h1⟩,
          ⟨x 2, abs_lt.mp (hx 2), h2⟩⟩
      · rintro ⟨⟨t₀, ht₀, rfl⟩, ⟨t₁, ht₁, rfl⟩, ⟨t₂, ht₂, rfl⟩⟩
        refine ⟨BraidClosure.mkR3 t₀ t₁ t₂, ?_, rfl⟩
        intro i
        fin_cases i
        · change |(BraidClosure.mkR3 t₀ t₁ t₂) 0| < 5 / 32; rw [hMk0]; exact abs_lt.mpr ht₀
        · change |(BraidClosure.mkR3 t₀ t₁ t₂) 1| < 5 / 32; rw [hMk1]; exact abs_lt.mpr ht₁
        · change |(BraidClosure.mkR3 t₀ t₁ t₂) 2| < 5 / 32; rw [hMk2]; exact abs_lt.mpr ht₂
    have hOpen_qI : IsOpen (q1 '' I) := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
    have hOpen_img : IsOpen (torus3Proj '' openCube3 (5 / 32)) := by
      rw [hImg_eq]
      exact hOpen_qI.prod (hOpen_qI.prod hOpen_qI)
    rw [← Set.compl_eq_univ_sdiff]
    exact isClosed_compl_iff.mpr hOpen_img

  exact ⟨hCont_cubeNorm, hCont_betaPlus, hCont_uPlus, hCont_rhoHatPlus,
    hCont_betaIn, hCont_uIn, hCont_rhoHatIn, hCont_tetGauge, hCont_flip,
    hFlip_inv, hCube_iff, hCubeNorm_smul, hBeta_wide, hBetaIn_global,
    hCubeBdry_props, hTetGauge_iff, hTetGauge_flip, hTetGauge_homog,
    hTetBdry_props, hInj_torus, hCollar_disj, hClosed_compl⟩

