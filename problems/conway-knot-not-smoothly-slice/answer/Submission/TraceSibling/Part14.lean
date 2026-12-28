import ChallengeDeps
import Mathlib
import Submission.TraceSibling.Part13

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem corner_round_avoidance_and_radius_tools : (∀ (V : List R3) (ε : ℝ),
      3 ≤ V.length → 0 < ε → ε ≤ 1 / 4 →
      Set.range (smoothCornerRound V ε) ⊆
        plPolyImage V ∪ ⋃ k : Fin V.length, cornerTri V ε k) ∧
    (∀ (V : List R3) (ε_a ε_b : ℝ),
      ValidRoundingRadius V ε_a → 0 < ε_b → ε_b ≤ ε_a →
      ValidRoundingRadius V ε_b ∧
        ∀ k : Fin V.length, cornerTri V ε_b k ⊆ cornerTri V ε_a k) ∧
    (∀ (avoid : Set R3), IsClosed avoid →
      ∀ (V : List R3), IsSimplePoly V → Disjoint (plPolyImage V) avoid →
        ∃ ε : ℝ, ValidRoundingRadius V ε ∧
          ∀ k : Fin V.length, Disjoint (cornerTri V ε k) avoid) ∧
    (∀ (avoid : Set R3), IsClosed avoid →
      ∀ (A B C : R3) (R : List R3),
        IsSimplePoly (A :: C :: R) →
        Disjoint (plPolyImage (A :: C :: R)) avoid →
        Disjoint (convexHull ℝ ({A, B, C} : Set R3)) avoid →
        ∃ ε_env : ℝ,
          0 < ε_env ∧
          ε_env ≤ 1 / 8 ∧
          ∀ (ε : ℝ), 0 < ε → ε ≤ ε_env →
            ∀ lam ∈ Set.Icc (0 : ℝ) 1,
              let M : R3 := (1 / 2 : ℝ) • (A + C)
              let B_lam : R3 := (1 - lam) • M + lam • B
              let W_lam : List R3 := A :: B_lam :: C :: R
              Disjoint (plPolyImage W_lam) avoid ∧
              (∀ k : Fin W_lam.length, Disjoint (cornerTri W_lam ε k) avoid)) :=
by
  have hidx_eq : ∀ {L : List R3} {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    rintro L a b ha hb rfl; rfl
  have hpl_per : ∀ (V : List R3), 0 < V.length → ∀ t : ℝ,
      plCurve V (t + (V.length : ℝ)) = plCurve V t := by
    intro V hn t
    have hn_ne : V.length ≠ 0 := Nat.ne_of_gt hn
    have hnR_ne : (V.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne
    unfold plCurve
    simp only [hn_ne, dite_false]
    have hdiv : (t + (V.length : ℝ)) / (V.length : ℝ) = t / (V.length : ℝ) + 1 := by
      rw [add_div, div_self hnR_ne]
    have hs : (t + (V.length : ℝ)) - (V.length : ℝ) * (Int.floor ((t + (V.length : ℝ)) / (V.length : ℝ)) : ℝ) =
        t - (V.length : ℝ) * (Int.floor (t / (V.length : ℝ)) : ℝ) := by
      rw [hdiv, Int.floor_add_one]
      push_cast
      ring
    simp only [hs]
  have hpl_seg : ∀ (V : List R3) (hn : 0 < V.length) (m : Fin V.length) (α : ℝ),
      0 ≤ α → α < 1 →
      plCurve V ((m.val : ℝ) + α) =
        (1 - α) • V[m.val]'m.isLt + α • V[(m.val + 1) % V.length]'(Nat.mod_lt _ hn) := by
    intro V hn m α hα0 hα1
    have hn_ne : V.length ≠ 0 := Nat.ne_of_gt hn
    have hnR_pos : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr hn
    have hm1 : (m.val : ℝ) + 1 ≤ (V.length : ℝ) := by exact_mod_cast m.isLt
    have hlt_n : (m.val : ℝ) + α < (V.length : ℝ) := by linarith
    have hnonneg : 0 ≤ (m.val : ℝ) + α := by positivity
    have hfl0 : Int.floor (((m.val : ℝ) + α) / (V.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      refine ⟨?_, ?_⟩
      · simp only [Int.cast_zero]
        exact div_nonneg hnonneg hnR_pos.le
      · simp only [Int.cast_zero, zero_add]
        exact (div_lt_one hnR_pos).mpr hlt_n
    have hfl_m : Int.floor ((m.val : ℝ) + α) = (m.val : ℤ) := by
      rw [Int.floor_eq_iff]
      refine ⟨by simp [hα0], ?_⟩
      simp only [Int.cast_natCast]
      linarith
    have hs_simp : (m.val : ℝ) + α - (V.length : ℝ) * (Int.floor (((m.val : ℝ) + α) / (V.length : ℝ)) : ℝ) =
        (m.val : ℝ) + α := by
      rw [hfl0]
      simp
    unfold plCurve
    simp only [hn_ne, dite_false, hs_simp, hfl_m, Int.toNat_natCast, add_sub_cancel_left]
    congr 2
    exact hidx_eq _ _ (Nat.mod_eq_of_lt m.isLt)
  have hpl_vert : ∀ (V : List R3) (hn : 0 < V.length) (m : Fin V.length),
      plCurve V (m.val : ℝ) = V[m.val]'m.isLt := by
    intro V hn m
    have h := hpl_seg V hn m 0 le_rfl zero_lt_one
    simpa using h
  have hprev_succ : ∀ (n : ℕ), 3 ≤ n → ∀ r : Fin n,
      ((r.val + n - 1) % n + 1) % n = r.val := by
    intro n h3 r
    have h1 : (r.val + n - 1) + 1 = r.val + n := by omega
    calc ((r.val + n - 1) % n + 1) % n
        = ((r.val + n - 1) + 1) % n := Nat.mod_add_mod _ _ _
      _ = (r.val + n) % n := by rw [h1]
      _ = r.val % n := Nat.add_mod_right _ _
      _ = r.val := Nat.mod_eq_of_lt r.isLt
  have hpl_plus : ∀ (V : List R3), 3 ≤ V.length → ∀ (ε : ℝ), 0 ≤ ε → ε < 1 →
      ∀ (r : Fin V.length),
      plCurve V ((r.val : ℝ) + ε) =
        (1 - ε) • V[r.val]'r.isLt +
          ε • V[(r.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) := by
    intro V _ ε hε0 hε1 r
    exact hpl_seg V (Nat.zero_lt_of_lt r.isLt) r ε hε0 hε1
  have hpl_minus : ∀ (V : List R3), 3 ≤ V.length → ∀ (ε : ℝ), 0 < ε → ε < 1 →
      ∀ (r : Fin V.length),
      plCurve V ((r.val : ℝ) - ε) =
        ε • V[(r.val + V.length - 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) +
          (1 - ε) • V[r.val]'r.isLt := by
    intro V h3 ε hε0 hε1 r
    let n := V.length
    have hn_pos : 0 < n := Nat.zero_lt_of_lt r.isLt
    let prev : Fin n := ⟨(r.val + n - 1) % n, Nat.mod_lt _ hn_pos⟩
    have h_eq_arg : plCurve V ((r.val : ℝ) - ε) = plCurve V ((prev.val : ℝ) + (1 - ε)) := by
      rcases Nat.eq_zero_or_pos r.val with hr0 | hr_pos
      · have hp_val : prev.val = n - 1 := by
          dsimp [prev]
          rw [hr0, zero_add, Nat.mod_eq_of_lt (by omega)]
        have harg : (r.val : ℝ) - ε + (n : ℝ) = (prev.val : ℝ) + (1 - ε) := by
          rw [hr0, hp_val, Nat.cast_sub (by omega : 1 ≤ n)]
          push_cast
          ring
        rw [← hpl_per V hn_pos ((r.val : ℝ) - ε), harg]
      · have hp_val : prev.val = r.val - 1 := by
          dsimp [prev]
          have hsum : r.val + n - 1 = (r.val - 1) + n := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have harg : (r.val : ℝ) - ε = (prev.val : ℝ) + (1 - ε) := by
          rw [hp_val, Nat.cast_sub hr_pos]
          push_cast
          ring
        rw [harg]
    rw [h_eq_arg, hpl_seg V hn_pos prev (1 - ε) (by linarith) (by linarith)]
    have h1 : (1 : ℝ) - (1 - ε) = ε := by ring
    rw [h1]
    congr 2
    exact hidx_eq _ _ (hprev_succ n h3 r)
  have hBall_tri : ∀ (V : List R3), 3 ≤ V.length → ∀ (ε M : ℝ),
      0 < ε → ε < 1 → 0 ≤ M →
      (∀ i : Fin V.length,
        ‖V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) -
          V[i.val]'i.isLt‖ ≤ M) →
      ∀ k : Fin V.length, cornerTri V ε k ⊆ Metric.closedBall (V[k.val]'k.isLt) (ε * M) := by
    intro V h3 ε M hε0 hε1 hM0 hEdge k
    have hn_pos : 0 < V.length := Nat.zero_lt_of_lt k.isLt
    refine convexHull_min ?_ (convex_closedBall (V[k.val]'k.isLt) (ε * M))
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    rcases hx with rfl | rfl | rfl
    · rw [hpl_minus V h3 ε hε0 hε1 k]
      let prev : Fin V.length := ⟨(k.val + V.length - 1) % V.length, Nat.mod_lt _ hn_pos⟩
      have hp_next : V[(prev.val + 1) % V.length]'(Nat.mod_lt _ hn_pos) = V[k.val]'k.isLt :=
        hidx_eq _ _ (hprev_succ V.length h3 k)
      have hdiff : ε • V[prev.val]'prev.isLt + (1 - ε) • V[k.val]'k.isLt - V[k.val]'k.isLt =
          (-ε) • (V[(prev.val + 1) % V.length]'(Nat.mod_lt _ hn_pos) - V[prev.val]'prev.isLt) := by
        rw [hp_next]; module
      change ‖ε • V[prev.val]'prev.isLt + (1 - ε) • V[k.val]'k.isLt - V[k.val]'k.isLt‖ ≤ ε * M
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hε0]
      exact mul_le_mul_of_nonneg_left (hEdge prev) hε0.le
    · simp [mul_nonneg hε0.le hM0]
    · rw [hpl_plus V h3 ε hε0.le hε1 k]
      have hdiff : (1 - ε) • V[k.val]'k.isLt +
            ε • V[(k.val + 1) % V.length]'(Nat.mod_lt _ hn_pos) - V[k.val]'k.isLt =
          ε • (V[(k.val + 1) % V.length]'(Nat.mod_lt _ hn_pos) - V[k.val]'k.isLt) := by module
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
      exact mul_le_mul_of_nonneg_left (hEdge k) hε0.le
  have hAvoid_balls : ∀ (avoid : Set R3), IsClosed avoid →
      ∀ (V : List R3), 0 < V.length → Disjoint (plPolyImage V) avoid →
      ∀ k : Fin V.length, ∃ r : ℝ, 0 < r ∧ Metric.ball (V[k.val]'k.isLt) r ⊆ avoidᶜ := by
    intro avoid hClosed V hn hDisj k
    have hmem_poly : V[k.val]'k.isLt ∈ plPolyImage V := by
      refine ⟨(k.val : ℝ), ⟨Nat.cast_nonneg _, by exact_mod_cast k.isLt⟩, ?_⟩
      exact hpl_vert V hn k
    have hmem_compl : V[k.val]'k.isLt ∈ avoidᶜ :=
      Set.disjoint_left.mp hDisj hmem_poly
    exact Metric.isOpen_iff.mp hClosed.isOpen_compl _ hmem_compl
  refine ⟨?_, ?_, ?_, ?_⟩
  · 
    have hSymm_cont : Continuous symmStep := by
      unfold symmStep
      exact ((Real.smoothTransition.continuous.add continuous_const).sub
        (Real.smoothTransition.continuous.comp (continuous_const.sub continuous_id))).div_const 2
    have hSymm_bounds : ∀ x : ℝ, 0 ≤ symmStep x ∧ symmStep x ≤ 1 := by
      intro x
      unfold symmStep
      have h1 := Real.smoothTransition.nonneg x
      have h2 := Real.smoothTransition.le_one x
      have h3 := Real.smoothTransition.nonneg (1 - x)
      have h4 := Real.smoothTransition.le_one (1 - x)
      constructor <;> linarith
    have hSymm_symm : ∀ x : ℝ, symmStep (1 - x) = 1 - symmStep x := by
      intro x
      unfold symmStep
      have h1 : 1 - (1 - x) = x := by ring
      rw [h1]
      ring
    have hSymm_one : ∀ x : ℝ, 1 ≤ x → symmStep x = 1 := by
      intro x hx
      unfold symmStep
      rw [Real.smoothTransition.one_of_one_le hx,
          Real.smoothTransition.zero_of_nonpos (by linarith)]
      norm_num
    have hSymm_half : ∀ x : ℝ, 1 / 2 ≤ x → 1 / 2 ≤ symmStep x := by
      intro x hx
      unfold symmStep
      have hmono := Real.smoothTransition.monotone (by linarith : 1 - x ≤ x)
      linarith
    let ψ : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
    have hψ_cont : Continuous ψ :=
      ((continuous_const.mul (hSymm_cont.comp ((continuous_id.add continuous_const).div_const 2))).sub
        continuous_const)
    have hψ_bounds : ∀ σ : ℝ, -1 ≤ ψ σ ∧ ψ σ ≤ 1 := by
      intro σ
      rcases hSymm_bounds ((σ + 1) / 2) with ⟨h0, h1⟩
      dsimp [ψ]
      constructor <;> linarith
    have hψ_odd : ∀ σ : ℝ, ψ (-σ) = -ψ σ := by
      intro σ
      dsimp [ψ]
      have harg : (-σ + 1) / 2 = 1 - (σ + 1) / 2 := by ring
      rw [harg, hSymm_symm]
      ring
    have hψ_one : ∀ σ : ℝ, 1 ≤ σ → ψ σ = 1 := by
      intro σ hσ
      dsimp [ψ]
      rw [hSymm_one _ (by linarith)]
      ring
    have hψ_nonneg : ∀ σ : ℝ, 0 ≤ σ → 0 ≤ ψ σ := by
      intro σ hσ
      dsimp [ψ]
      have hh := hSymm_half ((σ + 1) / 2) (by linarith)
      linarith
    have hSAU_deriv : ∀ w : ℝ, HasDerivAt smoothAbsUnit (ψ w) w := by
      intro w
      unfold smoothAbsUnit
      exact (intervalIntegral.integral_hasDerivAt_right
        (hψ_cont.intervalIntegrable (-1) w)
        (hψ_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds w))
        hψ_cont.continuousAt).const_add 1
    have hSAU_even : ∀ w : ℝ, smoothAbsUnit (-w) = smoothAbsUnit w := by
      let fev : ℝ → ℝ := fun w => smoothAbsUnit (-w) - smoothAbsUnit w
      have hfev_deriv : ∀ w : ℝ, HasDerivAt fev 0 w := by
        intro w
        have hd1 : HasDerivAt (smoothAbsUnit ∘ Neg.neg) (ψ (-w) * -1) w :=
          HasDerivAt.comp w (hSAU_deriv (-w)) (hasDerivAt_neg w)
        have hd2 : HasDerivAt fev (ψ (-w) * -1 - ψ w) w := hd1.sub (hSAU_deriv w)
        have hz : ψ (-w) * -1 - ψ w = 0 := by rw [hψ_odd]; ring
        rwa [hz] at hd2
      have hconst := is_const_of_deriv_eq_zero
        (fun w => (hfev_deriv w).differentiableAt)
        (fun w => (hfev_deriv w).deriv)
      intro w
      have h0 := hconst w 0
      dsimp [fev] at h0
      simp only [neg_zero, sub_self] at h0
      linarith
    have hSAU_neg1 : smoothAbsUnit (-1) = 1 := by
      unfold smoothAbsUnit
      rw [intervalIntegral.integral_same, add_zero]
    have hSAU_pos1 : smoothAbsUnit 1 = 1 := by
      have h := hSAU_even (-1)
      norm_num at h
      rwa [hSAU_neg1] at h
    let g_diff : ℝ → ℝ := fun w => w - smoothAbsUnit w
    have hg_deriv : ∀ w : ℝ, HasDerivAt g_diff (1 - ψ w) w :=
      fun w => (hasDerivAt_id w).sub (hSAU_deriv w)
    have hg_mono : Monotone g_diff :=
      monotone_of_deriv_nonneg
        (fun w => (hg_deriv w).differentiableAt)
        (fun w => by rw [(hg_deriv w).deriv]; linarith [(hψ_bounds w).2])
    have hg_anti : AntitoneOn g_diff (Set.Ici 1) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 1)
        (fun w _ => (hg_deriv w).continuousAt.continuousWithinAt)
        (fun w _ => (hg_deriv w).differentiableAt.differentiableWithinAt)
        (fun w hw => by
          have hw1 : 1 ≤ w := interior_subset hw
          rw [(hg_deriv w).deriv, hψ_one w hw1]
          norm_num)
    have hg_one : g_diff 1 = 0 := by dsimp [g_diff]; rw [hSAU_pos1, sub_self]
    have hSAU_eq_of_ge : ∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w := by
      intro w hw
      have hle1 : g_diff 1 ≤ g_diff w := hg_mono hw
      have hle2 : g_diff w ≤ g_diff 1 := hg_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw) hw
      have heq : g_diff w = 0 := by linarith
      dsimp [g_diff] at heq
      linarith
    have hSAU_ge_abs : ∀ w : ℝ, |w| ≤ smoothAbsUnit w := by
      have hge : ∀ w : ℝ, w ≤ smoothAbsUnit w := by
        intro w
        rcases le_or_gt w 1 with hw | hw
        · have h := hg_mono hw
          rw [hg_one] at h
          dsimp [g_diff] at h
          linarith
        · rw [hSAU_eq_of_ge w hw.le]
      intro w
      rw [abs_le]
      refine ⟨?_, hge w⟩
      have h := hge (-w)
      rw [hSAU_even] at h
      linarith
    have hSAU_mono_nonneg : MonotoneOn smoothAbsUnit (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun w _ => (hSAU_deriv w).continuousAt.continuousWithinAt)
        (fun w _ => (hSAU_deriv w).differentiableAt.differentiableWithinAt)
        (fun w hw => by
          rw [(hSAU_deriv w).deriv]
          exact hψ_nonneg w (interior_subset hw))
    have hSAU_le_one : ∀ w : ℝ, |w| ≤ 1 → smoothAbsUnit w ≤ 1 := by
      intro w hw
      have habs_eq : smoothAbsUnit |w| = smoothAbsUnit w := by
        rcases le_or_gt 0 w with h0 | h0
        · rw [abs_of_nonneg h0]
        · rw [abs_of_neg h0, hSAU_even]
      rw [← habs_eq, ← hSAU_pos1]
      exact hSAU_mono_nonneg (Set.mem_Ici.mpr (abs_nonneg w)) (Set.mem_Ici.mpr zero_le_one) hw
    intro V ε h3 hε_pos hε_le
    have hSA_ge : ∀ u : ℝ, |u| ≤ smoothAbs ε u := by
      intro u
      unfold smoothAbs
      simp only [not_le_of_gt hε_pos, ite_false]
      calc |u| = ε * |u / ε| := by
            rw [abs_div, abs_of_pos hε_pos, mul_div_cancel₀ |u| (ne_of_gt hε_pos)]
        _ ≤ ε * smoothAbsUnit (u / ε) :=
            mul_le_mul_of_nonneg_left (hSAU_ge_abs (u / ε)) hε_pos.le
    have hSA_le : ∀ u : ℝ, |u| ≤ ε → smoothAbs ε u ≤ ε := by
      intro u hu
      unfold smoothAbs
      simp only [not_le_of_gt hε_pos, ite_false]
      have hdiv : |u / ε| ≤ 1 := by
        rw [abs_div, abs_of_pos hε_pos]
        exact (div_le_one hε_pos).mpr hu
      have h1 := mul_le_mul_of_nonneg_left (hSAU_le_one (u / ε) hdiv) hε_pos.le
      simpa using h1
    have hSA_pos : ∀ u : ℝ, ε ≤ u → smoothAbs ε u = u := by
      intro u hu
      unfold smoothAbs
      simp only [not_le_of_gt hε_pos, ite_false]
      rw [hSAU_eq_of_ge (u / ε) ((one_le_div hε_pos).mpr hu)]
      exact mul_div_cancel₀ u (ne_of_gt hε_pos)
    have hSA_neg : ∀ u : ℝ, u ≤ -ε → smoothAbs ε u = -u := by
      intro u hu
      unfold smoothAbs
      simp only [not_le_of_gt hε_pos, ite_false]
      have hneg : -(u / ε) = (-u) / ε := by ring
      rw [← hSAU_even (u / ε), hneg, hSAU_eq_of_ge ((-u) / ε) ((one_le_div hε_pos).mpr (by linarith))]
      field_simp
    rintro _ ⟨t, rfl⟩
    let n : ℕ := V.length
    have hn_pos : 0 < n := by omega
    have hn_ne : n ≠ 0 := by omega
    let s : ℝ := (n : ℝ) * t / (2 * Real.pi)
    let k : ℤ := Int.floor (s + 1 / 2)
    let u : ℝ := s - (k : ℝ)
    have hu_lo : -1 / 2 ≤ u := by
      have h := Int.floor_le (s + 1 / 2)
      dsimp [u, k]; linarith
    have hu_hi : u < 1 / 2 := by
      have h := Int.lt_floor_add_one (s + 1 / 2)
      dsimp [u, k]; linarith
    let idx : ℕ := (k % (n : ℤ)).toNat
    have hidx : idx < n := by
      have h0 : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (by positivity)
      have hlt : k % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos k (by positivity)
      dsimp [idx]
      omega
    let r : Fin n := ⟨idx, hidx⟩
    let v_prev : R3 := V[(idx + n - 1) % n]'(Nat.mod_lt _ hn_pos)
    let v_curr : R3 := V[idx]'hidx
    let v_next : R3 := V[(idx + 1) % n]'(Nat.mod_lt _ hn_pos)
    let d_in : R3 := v_curr - v_prev
    let d_out : R3 := v_next - v_curr
    let σ : ℝ := smoothAbs ε u
    have hp_eq : smoothCornerRound V ε t =
        v_curr + (u / 2) • (d_in + d_out) + (σ / 2) • (d_out - d_in) := by
      have hlen0 : V.length ≠ 0 := hn_ne
      unfold smoothCornerRound
      simp only [hlen0, dite_false]
      have hvc : V[idx % n]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hlen0)) = v_curr :=
        hidx_eq _ _ (Nat.mod_eq_of_lt hidx)
      dsimp only [n, s, k, u, idx, v_prev, v_next, d_in, d_out, σ]
      rw [hvc]
    rw [hp_eq]
    rcases le_or_gt |u| ε with hu_abs | hu_abs
    · right
      rw [Set.mem_iUnion]
      refine ⟨r, ?_⟩
      have hσ_ge : |u| ≤ σ := hSA_ge u
      have hσ_le : σ ≤ ε := hSA_le u hu_abs
      rcases abs_le.mp hσ_ge with ⟨hu_ge_neg, hu_le_σ⟩
      let w : Fin 3 → ℝ := ![(σ - u) / (2 * ε), 1 - σ / ε, (σ + u) / (2 * ε)]
      let z : Fin 3 → R3 := ![plCurve V ((idx : ℝ) - ε), v_curr, plCurve V ((idx : ℝ) + ε)]
      refine mem_convexHull_of_exists_fintype w z ?_ ?_ ?_ ?_
      · intro i
        fin_cases i <;> dsimp [w]
        · exact div_nonneg (by linarith) (by positivity)
        · have : σ / ε ≤ 1 := (div_le_one hε_pos).mpr hσ_le
          linarith
        · exact div_nonneg (by linarith) (by positivity)
      · rw [Fin.sum_univ_three]
        dsimp [w]
        field_simp
        ring
      · intro i
        fin_cases i <;> dsimp [z, r] <;> simp [v_curr]
      · rw [Fin.sum_univ_three]
        have hz0 : z 0 = v_curr - ε • d_in := by
          dsimp [z]
          change plCurve V ((r.val : ℝ) - ε) = v_curr - ε • d_in
          rw [hpl_minus V h3 ε hε_pos (by linarith) r]
          dsimp [r, v_curr, v_prev, d_in]
          module
        have hz1 : z 1 = v_curr := rfl
        have hz2 : z 2 = v_curr + ε • d_out := by
          dsimp [z]
          change plCurve V ((r.val : ℝ) + ε) = v_curr + ε • d_out
          rw [hpl_plus V h3 ε hε_pos.le (by linarith) r]
          dsimp [r, v_curr, v_next, d_out]
          module
        have hw_sum : w 0 + w 1 + w 2 = 1 := by dsimp [w]; field_simp; ring
        have hw0_mul : w 0 * ε = (σ - u) / 2 := by dsimp [w]; field_simp
        have hw2_mul : w 2 * ε = (σ + u) / 2 := by dsimp [w]; field_simp
        rw [hz0, hz1, hz2]
        calc w 0 • (v_curr - ε • d_in) + w 1 • v_curr + w 2 • (v_curr + ε • d_out)
            = (w 0 + w 1 + w 2) • v_curr - (w 0 * ε) • d_in + (w 2 * ε) • d_out := by module
          _ = (1 : ℝ) • v_curr - ((σ - u) / 2) • d_in + ((σ + u) / 2) • d_out := by
              rw [hw_sum, hw0_mul, hw2_mul]
          _ = v_curr + (u / 2) • (d_in + d_out) + (σ / 2) • (d_out - d_in) := by module
    · left
      rcases lt_abs.mp hu_abs with hu_pos | hu_neg
      · have hσ : σ = u := hSA_pos u hu_pos.le
        have hpt : v_curr + (u / 2) • (d_in + d_out) + (σ / 2) • (d_out - d_in) =
            plCurve V ((r.val : ℝ) + u) := by
          rw [hσ, hpl_seg V hn_pos r u (by linarith) (by linarith)]
          dsimp [r, v_curr, v_next, d_in, d_out]
          module
        rw [hpt]
        have hr0 : (0 : ℝ) ≤ (r.val : ℝ) := Nat.cast_nonneg _
        refine ⟨(r.val : ℝ) + u, ⟨by linarith, ?_⟩, rfl⟩
        have hr1 : (r.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast r.isLt
        linarith
      · have hu_neg' : u < -ε := by linarith
        have hσ : σ = -u := hSA_neg u hu_neg'.le
        let r_prev : Fin n := ⟨(idx + n - 1) % n, Nat.mod_lt _ hn_pos⟩
        have hr_prev_next : V[(r_prev.val + 1) % n]'(Nat.mod_lt _ hn_pos) = v_curr :=
          hidx_eq _ _ (hprev_succ n h3 r)
        have hpt : v_curr + (u / 2) • (d_in + d_out) + (σ / 2) • (d_out - d_in) =
            plCurve V ((r_prev.val : ℝ) + (1 + u)) := by
          rw [hσ, hpl_seg V hn_pos r_prev (1 + u) (by linarith) (by linarith), hr_prev_next]
          dsimp [r_prev, v_prev, v_curr, d_in, d_out]
          module
        rw [hpt]
        refine ⟨(r_prev.val : ℝ) + (1 + u), ⟨?_, ?_⟩, rfl⟩
        · have : (0 : ℝ) ≤ (r_prev.val : ℝ) := Nat.cast_nonneg _
          linarith
        · have hr1 : (r_prev.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast r_prev.isLt
          linarith
  · 
    intro V ε_a ε_b hVa hεb_pos hε_ba
    rcases hVa with ⟨h3, hεa_pos, hεa_le, hDisjTT_a, hDisjTS_a⟩
    have hn_pos : 0 < V.length := by omega
    have hεb_le : ε_b ≤ 1 / 4 := le_trans hε_ba hεa_le
    have hSub : ∀ k : Fin V.length, cornerTri V ε_b k ⊆ cornerTri V ε_a k := by
      intro k
      let r : ℝ := ε_b / ε_a
      have hr0 : 0 ≤ r := div_nonneg hεb_pos.le hεa_pos.le
      have hr1 : r ≤ 1 := (div_le_one hεa_pos).mpr hε_ba
      have hrmul : r * ε_a = ε_b := div_mul_cancel₀ ε_b (ne_of_gt hεa_pos)
      let S_a : Set R3 := {plCurve V ((k.val : ℝ) - ε_a), V[k.val]'k.isLt, plCurve V ((k.val : ℝ) + ε_a)}
      have hConv : Convex ℝ (cornerTri V ε_a k) := convex_convexHull ℝ S_a
      have hSubS : S_a ⊆ cornerTri V ε_a k := subset_convexHull ℝ S_a
      have hvk_mem : V[k.val]'k.isLt ∈ cornerTri V ε_a k := hSubS (by simp [S_a])
      have hminus_mem : plCurve V ((k.val : ℝ) - ε_a) ∈ cornerTri V ε_a k := hSubS (by simp [S_a])
      have hplus_mem : plCurve V ((k.val : ℝ) + ε_a) ∈ cornerTri V ε_a k := hSubS (by simp [S_a])
      refine convexHull_min ?_ hConv
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · have h_eq : plCurve V ((k.val : ℝ) - ε_b) =
            (1 - r) • V[k.val]'k.isLt + r • plCurve V ((k.val : ℝ) - ε_a) := by
          rw [hpl_minus V h3 ε_b hεb_pos (by linarith) k,
              hpl_minus V h3 ε_a hεa_pos (by linarith) k]
          calc ε_b • V[(k.val + V.length - 1) % V.length]'(Nat.mod_lt _ hn_pos) +
                (1 - ε_b) • V[k.val]'k.isLt
              = (r * ε_a) • V[(k.val + V.length - 1) % V.length]'(Nat.mod_lt _ hn_pos) +
                (1 - r * ε_a) • V[k.val]'k.isLt := by rw [hrmul]
            _ = (1 - r) • V[k.val]'k.isLt +
                r • (ε_a • V[(k.val + V.length - 1) % V.length]'(Nat.mod_lt _ hn_pos) +
                  (1 - ε_a) • V[k.val]'k.isLt) := by module
        rw [h_eq]
        exact hConv hvk_mem hminus_mem (by linarith) hr0 (by ring)
      · exact hvk_mem
      · have h_eq : plCurve V ((k.val : ℝ) + ε_b) =
            (1 - r) • V[k.val]'k.isLt + r • plCurve V ((k.val : ℝ) + ε_a) := by
          rw [hpl_plus V h3 ε_b hεb_pos.le (by linarith) k,
              hpl_plus V h3 ε_a hεa_pos.le (by linarith) k]
          calc (1 - ε_b) • V[k.val]'k.isLt +
                ε_b • V[(k.val + 1) % V.length]'(Nat.mod_lt _ hn_pos)
              = (1 - r * ε_a) • V[k.val]'k.isLt +
                (r * ε_a) • V[(k.val + 1) % V.length]'(Nat.mod_lt _ hn_pos) := by rw [hrmul]
            _ = (1 - r) • V[k.val]'k.isLt +
                r • ((1 - ε_a) • V[k.val]'k.isLt +
                  ε_a • V[(k.val + 1) % V.length]'(Nat.mod_lt _ hn_pos)) := by module
        rw [h_eq]
        exact hConv hvk_mem hplus_mem (by linarith) hr0 (by ring)
    refine ⟨⟨h3, hεb_pos, hεb_le, ?_, ?_⟩, hSub⟩
    · intro i j hij
      exact Disjoint.mono (hSub i) (hSub j) (hDisjTT_a i j hij)
    · intro k j hjk1 hjk2
      refine Disjoint.mono_left (hSub k) (Set.disjoint_left.mpr ?_)
      rintro x hx_tri ⟨a, b, ha0, hb0, hab1, rfl⟩
      let v_j : R3 := V[j.val]'j.isLt
      let j' : Fin V.length := ⟨(j.val + 1) % V.length, Nat.mod_lt _ hn_pos⟩
      let v_next : R3 := V[j'.val]'j'.isLt
      have hp_b1 : plCurve V ((j.val : ℝ) + ε_b) = (1 - ε_b) • v_j + ε_b • v_next :=
        hpl_seg V hn_pos j ε_b hεb_pos.le (by linarith)
      have hp_b2 : plCurve V ((j.val : ℝ) + 1 - ε_b) = ε_b • v_j + (1 - ε_b) • v_next := by
        rw [show (j.val : ℝ) + 1 - ε_b = (j.val : ℝ) + (1 - ε_b) by ring,
            hpl_seg V hn_pos j (1 - ε_b) (by linarith) (by linarith)]
        have h1 : (1 : ℝ) - (1 - ε_b) = ε_b := by ring
        rw [h1]
      let s : ℝ := a * ε_b + b * (1 - ε_b)
      have hs_lo : ε_b ≤ s := by dsimp [s]; nlinarith
      have hs_hi : s ≤ 1 - ε_b := by dsimp [s]; nlinarith
      have hx_eq : a • plCurve V ((j.val : ℝ) + ε_b) + b • plCurve V ((j.val : ℝ) + 1 - ε_b) =
          (1 - s) • v_j + s • v_next := by
        rw [hp_b1, hp_b2]
        have hc1 : a * (1 - ε_b) + b * ε_b = 1 - s := by
          dsimp [s]; linear_combination hab1
        calc a • ((1 - ε_b) • v_j + ε_b • v_next) + b • (ε_b • v_j + (1 - ε_b) • v_next)
            = (a * (1 - ε_b) + b * ε_b) • v_j + (a * ε_b + b * (1 - ε_b)) • v_next := by module
          _ = (1 - s) • v_j + s • v_next := by rw [hc1]
      rcases le_or_gt s ε_a with hs1 | hs1
      · let α : ℝ := s / ε_a
        have hα0 : 0 ≤ α := div_nonneg (by linarith) hεa_pos.le
        have hα1 : α ≤ 1 := (div_le_one hεa_pos).mpr hs1
        have hαmul : α * ε_a = s := div_mul_cancel₀ s (ne_of_gt hεa_pos)
        have hp_a1 : plCurve V ((j.val : ℝ) + ε_a) = (1 - ε_a) • v_j + ε_a • v_next :=
          hpl_seg V hn_pos j ε_a hεa_pos.le (by linarith)
        have hx_j : a • plCurve V ((j.val : ℝ) + ε_b) + b • plCurve V ((j.val : ℝ) + 1 - ε_b) ∈
            cornerTri V ε_a j := by
          rw [hx_eq]
          have hlin : (1 - s) • v_j + s • v_next =
              (1 - α) • v_j + α • plCurve V ((j.val : ℝ) + ε_a) := by
            rw [hp_a1, ← hαmul]
            module
          rw [hlin]
          exact (convex_convexHull ℝ _)
            (subset_convexHull ℝ _ (by simp [v_j]))
            (subset_convexHull ℝ _ (by simp))
            (by linarith) hα0 (by ring)
        have hkj : k ≠ j := fun h => hjk1 (congrArg Fin.val h).symm
        exact Set.disjoint_left.mp (hDisjTT_a k j hkj) hx_tri hx_j
      · rcases le_or_gt s (1 - ε_a) with hs2 | hs2
        · have hden : 0 < 1 - 2 * ε_a := by linarith
          let b' : ℝ := (s - ε_a) / (1 - 2 * ε_a)
          let a' : ℝ := 1 - b'
          have hb'0 : 0 ≤ b' := div_nonneg (by linarith) hden.le
          have hb'1 : b' ≤ 1 := (div_le_one hden).mpr (by linarith)
          have hbmul : b' * (1 - 2 * ε_a) = s - ε_a := div_mul_cancel₀ _ (ne_of_gt hden)
          have hp_a1 : plCurve V ((j.val : ℝ) + ε_a) = (1 - ε_a) • v_j + ε_a • v_next :=
            hpl_seg V hn_pos j ε_a hεa_pos.le (by linarith)
          have hp_a2 : plCurve V ((j.val : ℝ) + 1 - ε_a) = ε_a • v_j + (1 - ε_a) • v_next := by
            rw [show (j.val : ℝ) + 1 - ε_a = (j.val : ℝ) + (1 - ε_a) by ring,
                hpl_seg V hn_pos j (1 - ε_a) (by linarith) (by linarith)]
            have h1 : (1 : ℝ) - (1 - ε_a) = ε_a := by ring
            rw [h1]
          have hx_seg : a • plCurve V ((j.val : ℝ) + ε_b) + b • plCurve V ((j.val : ℝ) + 1 - ε_b) ∈
              truncSeg V ε_a j := by
            refine ⟨a', b', by dsimp [a']; linarith, hb'0, by dsimp [a']; ring, ?_⟩
            rw [hx_eq, hp_a1, hp_a2]
            have hc2 : a' * ε_a + b' * (1 - ε_a) = s := by
              dsimp [a']; linear_combination hbmul
            have hc1 : a' * (1 - ε_a) + b' * ε_a = 1 - s := by
              dsimp [a']; linear_combination -hbmul
            calc a' • ((1 - ε_a) • v_j + ε_a • v_next) + b' • (ε_a • v_j + (1 - ε_a) • v_next)
                = (a' * (1 - ε_a) + b' * ε_a) • v_j + (a' * ε_a + b' * (1 - ε_a)) • v_next := by module
              _ = (1 - s) • v_j + s • v_next := by rw [hc1, hc2]
          exact Set.disjoint_left.mp (hDisjTS_a k j hjk1 hjk2) hx_tri hx_seg
        · let β : ℝ := (1 - s) / ε_a
          have hβ0 : 0 ≤ β := div_nonneg (by linarith) hεa_pos.le
          have hβ1 : β ≤ 1 := (div_le_one hεa_pos).mpr (by linarith)
          have hβmul : β * ε_a = 1 - s := div_mul_cancel₀ _ (ne_of_gt hεa_pos)
          have hj'_prev : (j'.val + V.length - 1) % V.length = j.val := by
            dsimp [j']
            have hsub : (j.val + 1) % V.length + V.length - 1 =
                (j.val + 1) % V.length + (V.length - 1) := Nat.add_sub_assoc (by omega) _
            rw [hsub, Nat.mod_add_mod]
            have hsum : j.val + 1 + (V.length - 1) = j.val + V.length := by omega
            rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          have hp_j' : plCurve V ((j'.val : ℝ) - ε_a) = ε_a • v_j + (1 - ε_a) • v_next := by
            rw [hpl_minus V h3 ε_a hεa_pos (by linarith) j']
            congr 2
            exact hidx_eq _ _ hj'_prev
          have hx_j' : a • plCurve V ((j.val : ℝ) + ε_b) + b • plCurve V ((j.val : ℝ) + 1 - ε_b) ∈
              cornerTri V ε_a j' := by
            rw [hx_eq]
            have hs_eq : s = 1 - β * ε_a := by linarith [hβmul]
            have hlin : (1 - s) • v_j + s • v_next =
                β • plCurve V ((j'.val : ℝ) - ε_a) + (1 - β) • v_next := by
              rw [hp_j', ← hβmul, hs_eq]
              module
            rw [hlin]
            exact (convex_convexHull ℝ _)
              (subset_convexHull ℝ _ (by simp))
              (subset_convexHull ℝ _ (by simp [v_next]))
              hβ0 (by linarith) (by ring)
          have hkj' : k ≠ j' := fun h => hjk2 (congrArg Fin.val h).symm
          exact Set.disjoint_left.mp (hDisjTT_a k j' hkj') hx_tri hx_j'
  · 
    intro avoid hClosed V ⟨h3, hInj⟩ hDisj
    let n := V.length
    have hn_pos : 0 < n := by omega
    let edgeLen : Fin n → ℝ := fun i =>
      ‖V[(i.val + 1) % n]'(Nat.mod_lt _ hn_pos) - V[i.val]'i.isLt‖
    let L : ℝ := ∑ i : Fin n, edgeLen i
    have hL_nonneg : 0 ≤ L := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have hL_edge : ∀ i : Fin n,
        ‖V[(i.val + 1) % n]'(Nat.mod_lt _ hn_pos) - V[i.val]'i.isLt‖ ≤ L :=
      fun i => Finset.single_le_sum (f := edgeLen) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    have hDist_vv : ∀ i j : Fin n, i ≠ j → 0 < dist (V[i.val]'i.isLt) (V[j.val]'j.isLt) := by
      intro i j hij
      rw [dist_pos]
      intro heq
      have hpl_eq : plCurve V (i.val : ℝ) = plCurve V (j.val : ℝ) := by
        rw [hpl_vert V hn_pos i, hpl_vert V hn_pos j, heq]
      have hi_mem : (i.val : ℝ) ∈ Set.Ico (0 : ℝ) (n : ℝ) :=
        ⟨Nat.cast_nonneg _, by exact_mod_cast i.isLt⟩
      have hj_mem : (j.val : ℝ) ∈ Set.Ico (0 : ℝ) (n : ℝ) :=
        ⟨Nat.cast_nonneg _, by exact_mod_cast j.isLt⟩
      have hcast := hInj (i.val : ℝ) hi_mem (j.val : ℝ) hj_mem hpl_eq
      exact hij (Fin.ext (Nat.cast_injective hcast))
    have hDist_ve : ∀ k j : Fin n, j.val ≠ k.val → (j.val + 1) % n ≠ k.val →
        ∃ d : ℝ, 0 < d ∧ ∀ x ∈ segment ℝ (V[j.val]'j.isLt) (V[(j.val + 1) % n]'(Nat.mod_lt _ hn_pos)),
          d ≤ dist (V[k.val]'k.isLt) x := by
      intro k j hjk1 hjk2
      let segPt : ℝ → R3 := fun s =>
        (1 - s) • V[j.val]'j.isLt + s • V[(j.val + 1) % n]'(Nat.mod_lt _ hn_pos)
      have hne_pt : ∀ s ∈ Set.Icc (0 : ℝ) 1, V[k.val]'k.isLt ≠ segPt s := by
        intro s hs heq
        rcases lt_or_eq_of_le hs.2 with hs_lt1 | rfl
        · have hpl_s : segPt s = plCurve V ((j.val : ℝ) + s) :=
            (hpl_seg V hn_pos j s hs.1 hs_lt1).symm
          have hpl_k : V[k.val]'k.isLt = plCurve V (k.val : ℝ) :=
            (hpl_vert V hn_pos k).symm
          rw [hpl_k, hpl_s] at heq
          have hk_mem : (k.val : ℝ) ∈ Set.Ico (0 : ℝ) (n : ℝ) :=
            ⟨Nat.cast_nonneg _, by exact_mod_cast k.isLt⟩
          have hs_mem : (j.val : ℝ) + s ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
            have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
            refine ⟨by linarith [hs.1], ?_⟩
            have hj1 : (j.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
            linarith
          have hpar := hInj (k.val : ℝ) hk_mem ((j.val : ℝ) + s) hs_mem heq
          rcases Nat.lt_or_gt_of_ne hjk1 with hlt | hgt
          · have hle : (j.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hlt
            linarith [hs.1]
          · have hle : (k.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hgt
            linarith [hs.1]
        · dsimp [segPt] at heq
          simp only [sub_self, zero_smul, zero_add, one_smul] at heq
          let j' : Fin n := ⟨(j.val + 1) % n, Nat.mod_lt _ hn_pos⟩
          have hkj' : k ≠ j' := fun h => hjk2 (congrArg Fin.val h).symm
          exact dist_pos.mp (hDist_vv k j' hkj') heq
      let g : ℝ → ℝ := fun s => dist (V[k.val]'k.isLt) (segPt s)
      have hg_cont : Continuous g :=
        continuous_const.dist
          (((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const))
      have hIcc_ne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
      obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hg_cont.continuousOn
      refine ⟨g s₀, dist_pos.mpr (hne_pt s₀ hs₀_mem), ?_⟩
      rintro x ⟨a, b, ha0, hb0, hab1, rfl⟩
      have ha_eq : a = 1 - b := by linarith
      have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb0, by linarith⟩
      rw [ha_eq]
      exact isMinOn_iff.mp hs₀_min b hb_mem
    choose r_av hr_av_pos hr_av_sub using hAvoid_balls avoid hClosed V hn_pos hDisj
    let εSeq : ℕ → ℝ := fun N => 1 / ((N : ℝ) + 4)
    have hEv_lt : ∀ (C d : ℝ), 0 ≤ C → 0 < d → ∀ᶠ N : ℕ in Filter.atTop, εSeq N * C < d := by
      intro C d hC0 hd
      rw [Filter.eventually_atTop]
      refine ⟨Nat.ceil ((C + 1) / d), fun N hN => ?_⟩
      have hceil : (C + 1) / d ≤ (N : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
      have hlt_den : (C + 1) / d < (N : ℝ) + 4 := by linarith
      have hmul : C + 1 < ((N : ℝ) + 4) * d := (div_lt_iff₀ hd).mp hlt_den
      have hN4_pos : (0 : ℝ) < (N : ℝ) + 4 := by positivity
      dsimp [εSeq]
      rw [one_div_mul_eq_div, div_lt_iff₀ hN4_pos]
      linarith [mul_comm d ((N : ℝ) + 4)]
    have hEv1 : ∀ᶠ N : ℕ in Filter.atTop,
        ∀ i j : Fin n, i ≠ j → εSeq N * (2 * L) < dist (V[i.val]'i.isLt) (V[j.val]'j.isLt) := by
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      intro j
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall (fun _ h => (h hij).elim)
      · exact (hEv_lt (2 * L) _ (by linarith) (hDist_vv i j hij)).mono (fun _ h _ => h)
    have hEv2 : ∀ᶠ N : ℕ in Filter.atTop,
        ∀ k j : Fin n, j.val ≠ k.val → (j.val + 1) % n ≠ k.val →
          ∀ x ∈ segment ℝ (V[j.val]'j.isLt) (V[(j.val + 1) % n]'(Nat.mod_lt _ hn_pos)),
            εSeq N * L < dist (V[k.val]'k.isLt) x := by
      rw [Filter.eventually_all]
      intro k
      rw [Filter.eventually_all]
      intro j
      by_cases hjk1 : j.val = k.val
      · exact Filter.Eventually.of_forall (fun _ h => (h hjk1).elim)
      · by_cases hjk2 : (j.val + 1) % n = k.val
        · exact Filter.Eventually.of_forall (fun _ _ h => (h hjk2).elim)
        · obtain ⟨d, hd_pos, hd_le⟩ := hDist_ve k j hjk1 hjk2
          exact (hEv_lt L d hL_nonneg hd_pos).mono
            (fun _ h _ _ x hx => lt_of_lt_of_le h (hd_le x hx))
    have hEv3 : ∀ᶠ N : ℕ in Filter.atTop, ∀ k : Fin n, εSeq N * L < r_av k := by
      rw [Filter.eventually_all]
      intro k
      exact hEv_lt L (r_av k) hL_nonneg (hr_av_pos k)
    obtain ⟨N₀, hN1, hN2, hN3⟩ := (hEv1.and (hEv2.and hEv3)).exists
    let ε := εSeq N₀
    have hε_pos : 0 < ε := by dsimp [ε, εSeq]; positivity
    have hε_le : ε ≤ 1 / 4 := by
      dsimp [ε, εSeq]
      have hN0_nonneg : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg _
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hBall_ε : ∀ k : Fin n, cornerTri V ε k ⊆ Metric.closedBall (V[k.val]'k.isLt) (ε * L) :=
      hBall_tri V h3 ε L hε_pos (by linarith) hL_nonneg hL_edge
    refine ⟨ε, ⟨h3, hε_pos, hε_le, ?_, ?_⟩, ?_⟩
    · intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      have hdi : dist x (V[i.val]'i.isLt) ≤ ε * L :=
        Metric.mem_closedBall.mp (hBall_ε i hxi)
      have hdj : dist x (V[j.val]'j.isLt) ≤ ε * L :=
        Metric.mem_closedBall.mp (hBall_ε j hxj)
      have htri : dist (V[i.val]'i.isLt) (V[j.val]'j.isLt) ≤
          dist (V[i.val]'i.isLt) x + dist x (V[j.val]'j.isLt) := dist_triangle _ _ _
      rw [dist_comm (V[i.val]'i.isLt) x] at htri
      have hlt := hN1 i j hij
      linarith
    · intro k j hjk1 hjk2
      rw [Set.disjoint_left]
      intro x hxk hxj
      have hdk : dist x (V[k.val]'k.isLt) ≤ ε * L :=
        Metric.mem_closedBall.mp (hBall_ε k hxk)
      have hseg_sub : truncSeg V ε j ⊆
          segment ℝ (V[j.val]'j.isLt) (V[(j.val + 1) % n]'(Nat.mod_lt _ hn_pos)) := by
        refine (convex_segment _ _).segment_subset ?_ ?_
        · rw [hpl_seg V hn_pos j ε hε_pos.le (by linarith)]
          exact ⟨1 - ε, ε, by linarith, hε_pos.le, by ring, rfl⟩
        · rw [show (j.val : ℝ) + 1 - ε = (j.val : ℝ) + (1 - ε) by ring,
              hpl_seg V hn_pos j (1 - ε) (by linarith) (by linarith)]
          exact ⟨1 - (1 - ε), 1 - ε, by linarith, by linarith, by ring, rfl⟩
      have hlt := hN2 k j hjk1 hjk2 x (hseg_sub hxj)
      rw [dist_comm] at hdk
      linarith
    · intro k
      rw [Set.disjoint_left]
      intro x hxk hx_av
      have h_in_ball : x ∈ Metric.ball (V[k.val]'k.isLt) (r_av k) :=
        Metric.closedBall_subset_ball (hN3 k) (hBall_ε k hxk)
      exact hr_av_sub k h_in_ball hx_av
  · 
    intro avoid hClosed A B C R hSimple hDisjPoly hDisjHull
    let V₀ : List R3 := A :: C :: R
    have hV₀_len : V₀.length = R.length + 2 := rfl
    have h3_V₀ : 3 ≤ V₀.length := hSimple.1
    have hR_pos : 1 ≤ R.length := by omega
    have hV₀_pos : 0 < V₀.length := by omega
    let H : Set R3 := convexHull ℝ ({A, B, C} : Set R3)
    have hConvH : Convex ℝ H := convex_convexHull ℝ _
    have hSubH : ({A, B, C} : Set R3) ⊆ H := subset_convexHull ℝ _
    have hA_H : A ∈ H := hSubH (by simp)
    have hB_H : B ∈ H := hSubH (by simp)
    have hC_H : C ∈ H := hSubH (by simp)
    let M : R3 := (1 / 2 : ℝ) • (A + C)
    have hM_H : M ∈ H := by
      have hm_eq : M = (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • C := smul_add (1 / 2 : ℝ) A C
      rw [hm_eq]
      exact hConvH hA_H hC_H (by norm_num) (by norm_num) (by norm_num)
    let vertNorm : Fin V₀.length → ℝ := fun idx => ‖V₀[idx.val]'idx.isLt‖
    let vSum : ℝ := ∑ idx : Fin V₀.length, vertNorm idx
    have hvSum_nonneg : 0 ≤ vSum := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have hvSum_le : ∀ idx : Fin V₀.length, ‖V₀[idx.val]'idx.isLt‖ ≤ vSum :=
      fun idx => Finset.single_le_sum (f := vertNorm) (fun _ _ => norm_nonneg _) (Finset.mem_univ idx)
    let R_bound : ℝ := ‖A‖ + ‖B‖ + ‖C‖ + vSum + 1
    have hRb_pos : 0 < R_bound := by
      dsimp [R_bound]
      have := norm_nonneg A
      have := norm_nonneg B
      have := norm_nonneg C
      linarith
    choose δ hδ_pos hδ_sub using hAvoid_balls avoid hClosed V₀ hV₀_pos hDisjPoly
    have hne_V₀ : (Finset.univ : Finset (Fin V₀.length)).Nonempty :=
      ⟨⟨0, hV₀_pos⟩, Finset.mem_univ _⟩
    let δ_min : ℝ := Finset.inf' Finset.univ hne_V₀ δ
    have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff hne_V₀).mpr (fun idx _ => hδ_pos idx)
    have hδ_min_le : ∀ idx : Fin V₀.length, δ_min ≤ δ idx :=
      fun idx => Finset.inf'_le δ (Finset.mem_univ idx)
    let ε_env : ℝ := min (1 / 8) (δ_min / (4 * R_bound))
    refine ⟨ε_env, lt_min (by norm_num) (div_pos hδ_min_pos (by positivity)), min_le_left _ _, ?_⟩
    intro ε hε_pos hε_le lam hlam
    dsimp only
    let B_lam : R3 := (1 - lam) • M + lam • B
    let W_lam : List R3 := A :: B_lam :: C :: R
    change Disjoint (plPolyImage W_lam) avoid ∧
      ∀ k : Fin W_lam.length, Disjoint (cornerTri W_lam ε k) avoid
    have hW_len : W_lam.length = R.length + 3 := rfl
    have h4_W : 4 ≤ W_lam.length := by omega
    have h3_W : 3 ≤ W_lam.length := by omega
    have hW_pos : 0 < W_lam.length := by omega
    have hε_le8 : ε ≤ 1 / 8 := le_trans hε_le (min_le_left _ _)
    have hε_rad_lt : ε * (2 * R_bound) < δ_min := by
      have hε_le_div : ε ≤ δ_min / (4 * R_bound) := le_trans hε_le (min_le_right _ _)
      have hmul := mul_le_mul_of_nonneg_right hε_le_div (by positivity : 0 ≤ 2 * R_bound)
      have hsimp : δ_min / (4 * R_bound) * (2 * R_bound) = δ_min / 2 := by
        field_simp [ne_of_gt hRb_pos]
        ring
      linarith
    have hBlam_H : B_lam ∈ H :=
      hConvH hM_H hB_H (by linarith [hlam.2]) hlam.1 (by ring)
    have hW_vert_norm : ∀ i : Fin W_lam.length, ‖W_lam[i.val]'i.isLt‖ ≤ R_bound := by
      rintro ⟨_ | _ | j, hi⟩
      · change ‖A‖ ≤ R_bound
        dsimp [R_bound]
        have := norm_nonneg B; have := norm_nonneg C
        linarith
      · change ‖B_lam‖ ≤ R_bound
        have hM_norm : ‖M‖ ≤ ‖A‖ + ‖C‖ := by
          dsimp [M]
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          have := norm_add_le A C
          have := norm_nonneg A; have := norm_nonneg C
          linarith
        have hB_left : ‖(1 - lam) • M‖ = (1 - lam) * ‖M‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hlam.2])]
        have hB_right : ‖lam • B‖ = lam * ‖B‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam.1]
        have hB1 : ‖B_lam‖ ≤ (1 - lam) * ‖M‖ + lam * ‖B‖ := by
          dsimp [B_lam]
          rw [← hB_left, ← hB_right]
          exact norm_add_le _ _
        have hmulM : (1 - lam) * ‖M‖ ≤ (1 - lam) * (‖A‖ + ‖C‖) :=
          mul_le_mul_of_nonneg_left hM_norm (by linarith [hlam.2])
        dsimp [R_bound]
        have := norm_nonneg A; have := norm_nonneg B; have := norm_nonneg C
        nlinarith [hlam.1, hlam.2]
      · have hj_V₀ : j + 1 < V₀.length := by rw [hW_len] at hi; rw [hV₀_len]; omega
        change ‖V₀[j + 1]'hj_V₀‖ ≤ R_bound
        have hle := hvSum_le ⟨j + 1, hj_V₀⟩
        dsimp [R_bound]
        have := norm_nonneg A; have := norm_nonneg B; have := norm_nonneg C
        nlinarith [hlam.1, hlam.2]
    have hW_edge_norm : ∀ i : Fin W_lam.length,
        ‖W_lam[(i.val + 1) % W_lam.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) -
          W_lam[i.val]'i.isLt‖ ≤ 2 * R_bound := by
      intro i
      have h1 := hW_vert_norm ⟨(i.val + 1) % W_lam.length, Nat.mod_lt _ hW_pos⟩
      have h2 := hW_vert_norm i
      have hsub := norm_sub_le
        (W_lam[(i.val + 1) % W_lam.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
        (W_lam[i.val]'i.isLt)
      linarith
    have hBall_W : ∀ k : Fin W_lam.length,
        cornerTri W_lam ε k ⊆ Metric.closedBall (W_lam[k.val]'k.isLt) (ε * (2 * R_bound)) :=
      hBall_tri W_lam h3_W ε (2 * R_bound) hε_pos (by linarith) (by positivity) hW_edge_norm
    constructor
    · have hSub_poly : plPolyImage W_lam ⊆ H ∪ plPolyImage V₀ := by
        rintro _ ⟨t, ⟨ht0, ht_lt⟩, rfl⟩
        rcases lt_or_ge t 1 with ht1 | ht1
        · left
          have hseg := hpl_seg W_lam hW_pos ⟨0, hW_pos⟩ t ht0 ht1
          simp only [Nat.cast_zero, zero_add] at hseg
          rw [hseg]
          have hnext : W_lam[(0 + 1) % W_lam.length]'(Nat.mod_lt _ hW_pos) = B_lam := by
            have hm : (0 + 1) % W_lam.length = 1 := Nat.mod_eq_of_lt (by omega)
            exact hidx_eq _ (by omega : 1 < W_lam.length) hm
          rw [hnext]
          change (1 - t) • A + t • B_lam ∈ H
          exact hConvH hA_H hBlam_H (by linarith) ht0 (by ring)
        · rcases lt_or_ge t 2 with ht2 | ht2
          · left
            have ht_eq : t = ((1 : ℕ) : ℝ) + (t - 1) := by norm_num
            rw [ht_eq, hpl_seg W_lam hW_pos ⟨1, by omega⟩ (t - 1) (by linarith) (by linarith)]
            have hnext : W_lam[(1 + 1) % W_lam.length]'(Nat.mod_lt _ hW_pos) = C := by
              have hm : (1 + 1) % W_lam.length = 2 := Nat.mod_eq_of_lt (by omega)
              exact hidx_eq _ (by omega : 2 < W_lam.length) hm
            rw [hnext]
            change (1 - (t - 1)) • B_lam + (t - 1) • C ∈ H
            exact hConvH hBlam_H hC_H (by linarith) (by linarith) (by ring)
          · right
            let m_int : ℤ := Int.floor t
            have hm_ge2 : 2 ≤ m_int := Int.le_floor.mpr (by norm_num; linarith)
            have hm_lt : m_int < (W_lam.length : ℤ) := Int.floor_lt.mpr (by exact_mod_cast ht_lt)
            let k_nat : ℕ := m_int.toNat
            have hk_ge2 : 2 ≤ k_nat := by dsimp [k_nat]; omega
            have hk_lt : k_nat < W_lam.length := by dsimp [k_nat]; omega
            have hk_cast : (k_nat : ℝ) = (m_int : ℝ) := by
              exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ m_int)
            let j : ℕ := k_nat - 2
            have hk_eq : k_nat = j + 2 := by omega
            have hj1_lt : j + 1 < V₀.length := by rw [hV₀_len]; rw [hW_len] at hk_lt; omega
            let α : ℝ := t - (k_nat : ℝ)
            have hα0 : 0 ≤ α := by
              dsimp [α]; rw [hk_cast]
              exact sub_nonneg.mpr (Int.floor_le t)
            have hα1 : α < 1 := by
              dsimp [α]; rw [hk_cast]
              have := Int.lt_floor_add_one t
              linarith
            have ht_split : t = ((j + 2 : ℕ) : ℝ) + α := by
              dsimp [α]; rw [hk_eq]; ring
            have ht1_split : t - 1 = ((j + 1 : ℕ) : ℝ) + α := by
              dsimp [α]; rw [hk_eq]; push_cast; ring
            have h_eq_pl : plCurve W_lam t = plCurve V₀ (t - 1) := by
              rw [ht1_split, ht_split,
                  hpl_seg W_lam hW_pos ⟨j + 2, by rw [← hk_eq]; exact hk_lt⟩ α hα0 hα1,
                  hpl_seg V₀ hV₀_pos ⟨j + 1, hj1_lt⟩ α hα0 hα1]
              have hv1 : W_lam[j + 2]'(by rw [← hk_eq]; exact hk_lt) = V₀[j + 1]'hj1_lt := rfl
              have hv2 : W_lam[(j + 2 + 1) % W_lam.length]'(Nat.mod_lt _ hW_pos) =
                  V₀[(j + 1 + 1) % V₀.length]'(Nat.mod_lt _ hV₀_pos) := by
                rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hj1_lt) with hlt_v | heq_v
                · have hmW : (j + 2 + 1) % W_lam.length = j + 3 :=
                    Nat.mod_eq_of_lt (by rw [hW_len]; rw [hV₀_len] at hlt_v; omega)
                  have hmV : (j + 1 + 1) % V₀.length = j + 2 := Nat.mod_eq_of_lt hlt_v
                  rw [hidx_eq _ (by rw [hW_len]; rw [hV₀_len] at hlt_v; omega) hmW,
                      hidx_eq _ hlt_v hmV]
                  rfl
                · have hmW : (j + 2 + 1) % W_lam.length = 0 := by
                    have hsum : j + 2 + 1 = W_lam.length := by
                      rw [hW_len]; rw [hV₀_len] at heq_v; omega
                    rw [hsum, Nat.mod_self]
                  have hmV : (j + 1 + 1) % V₀.length = 0 := by
                    have hsum : j + 1 + 1 = V₀.length := heq_v
                    rw [hsum, Nat.mod_self]
                  rw [hidx_eq _ hW_pos hmW, hidx_eq _ hV₀_pos hmV]
                  rfl
              rw [hv1, hv2]
            rw [h_eq_pl]
            refine ⟨t - 1, ⟨by linarith, ?_⟩, rfl⟩
            have hlen_rel : (W_lam.length : ℝ) = (V₀.length : ℝ) + 1 := by
              rw [hW_len, hV₀_len]; push_cast; ring
            linarith
      exact Disjoint.mono_left hSub_poly (Set.disjoint_union_left.mpr ⟨hDisjHull, hDisjPoly⟩)
    · rintro ⟨_ | _ | j, hk⟩
      · rw [Set.disjoint_left]
        intro x hx_tri hx_av
        have hball := hBall_W ⟨0, hk⟩ hx_tri
        have hlt : ε * (2 * R_bound) < δ ⟨0, hV₀_pos⟩ :=
          lt_of_lt_of_le hε_rad_lt (hδ_min_le ⟨0, hV₀_pos⟩)
        have hin : x ∈ Metric.ball (V₀[0]'hV₀_pos) (δ ⟨0, hV₀_pos⟩) :=
          Metric.closedBall_subset_ball hlt hball
        exact hδ_sub ⟨0, hV₀_pos⟩ hin hx_av
      · have hSub1 : cornerTri W_lam ε ⟨1, hk⟩ ⊆ H := by
          refine convexHull_min ?_ hConvH
          intro x hx
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl
          · change plCurve W_lam (((⟨1, hk⟩ : Fin W_lam.length).val : ℝ) - ε) ∈ H
            rw [hpl_minus W_lam h3_W ε hε_pos (by linarith) ⟨1, hk⟩]
            have hprev0 : W_lam[(1 + W_lam.length - 1) % W_lam.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) = A := by
              have hm : (1 + W_lam.length - 1) % W_lam.length = 0 := by
                have hs : 1 + W_lam.length - 1 = W_lam.length := by omega
                rw [hs, Nat.mod_self]
              exact hidx_eq _ hW_pos hm
            rw [hprev0]
            exact hConvH hA_H hBlam_H hε_pos.le (by linarith) (by ring)
          · exact hBlam_H
          · change plCurve W_lam (((⟨1, hk⟩ : Fin W_lam.length).val : ℝ) + ε) ∈ H
            rw [hpl_plus W_lam h3_W ε hε_pos.le (by linarith) ⟨1, hk⟩]
            have hnext2 : W_lam[(1 + 1) % W_lam.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) = C := by
              have hm : (1 + 1) % W_lam.length = 2 := Nat.mod_eq_of_lt (by omega)
              exact hidx_eq _ (by omega : 2 < W_lam.length) hm
            rw [hnext2]
            exact hConvH hBlam_H hC_H (by linarith) hε_pos.le (by ring)
        exact Disjoint.mono_left hSub1 hDisjHull
      · have hj1_lt : j + 1 < V₀.length := by rw [hV₀_len]; rw [hW_len] at hk; omega
        rw [Set.disjoint_left]
        intro x hx_tri hx_av
        have hball : x ∈ Metric.closedBall (V₀[j + 1]'hj1_lt) (ε * (2 * R_bound)) :=
          hBall_W ⟨j + 2, hk⟩ hx_tri
        have hlt : ε * (2 * R_bound) < δ ⟨j + 1, hj1_lt⟩ :=
          lt_of_lt_of_le hε_rad_lt (hδ_min_le ⟨j + 1, hj1_lt⟩)
        have hin : x ∈ Metric.ball (V₀[j + 1]'hj1_lt) (δ ⟨j + 1, hj1_lt⟩) :=
          Metric.closedBall_subset_ball hlt hball
        exact hδ_sub ⟨j + 1, hj1_lt⟩ hin hx_av


theorem avoiding_pl_chain_ambient_isotopy : AvoidPLChainIsoProp :=
by
  intro avoid hClosed P₁ P₂ hSimpP₁ hSimpP₂ hDisj₁ hChain ε₁ ε₂ hValid₁ hValid₂
    hAvoidTri₁ hAvoidTri₂ K₁ K₂ hK₁ hK₂
  have hSimp₁ : IsSimplePoly P₁.vertices :=
    ⟨P₁.three_le, fun s hs t ht h => hSimpP₁ s t hs ht h⟩
  have hSimp₂ : IsSimplePoly P₂.vertices :=
    ⟨P₂.three_le, fun s hs t ht h => hSimpP₂ s t hs ht h⟩
  let AmbIsoFixing : Set R3 → Set R3 → Prop := fun A B =>
    ∃ Ψ : AmbientIsotopy,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ avoid, Ψ.H t x = x) ∧
      Ψ.H 1 '' A = B
  have hFix_refl : ∀ A : Set R3, AmbIsoFixing A A := by
    intro A
    refine ⟨{
      H := fun _ x => x
      Hinv := fun _ x => x
      smooth := contDiff_snd
      smooth_inv := contDiff_snd
      inv_left := fun _ _ => rfl
      inv_right := fun _ _ => rfl
      start := rfl
    }, fun _ _ _ _ => rfl, ?_⟩
    dsimp only
    exact Set.image_id' A
  have hFix_symm : ∀ {A B : Set R3}, AmbIsoFixing A B → AmbIsoFixing B A := by
    rintro A B ⟨Ψ, hFix, hImg⟩
    refine ⟨{
      H := Ψ.Hinv
      Hinv := Ψ.H
      smooth := Ψ.smooth_inv
      smooth_inv := Ψ.smooth
      inv_left := Ψ.inv_right
      inv_right := Ψ.inv_left
      start := by
        funext x
        calc Ψ.Hinv 0 x = Ψ.Hinv 0 (Ψ.H 0 x) := by rw [Ψ.start]; rfl
          _ = x := Ψ.inv_left 0 x
    }, ?_, ?_⟩
    · intro t ht x hx
      dsimp only
      calc Ψ.Hinv t x = Ψ.Hinv t (Ψ.H t x) := by rw [hFix t ht x hx]
        _ = x := Ψ.inv_left t x
    · dsimp only
      rw [← hImg, Set.image_image]
      simp only [Ψ.inv_left 1, Set.image_id']
  have hFix_trans : ∀ {A B C : Set R3},
      AmbIsoFixing A B → AmbIsoFixing B C → AmbIsoFixing A C := by
    rintro A B C ⟨Ψ₁, hFix₁, hImg₁⟩ ⟨Ψ₂, hFix₂, hImg₂⟩
    refine ⟨{
      H := fun t x => Ψ₂.H t (Ψ₁.H t x)
      Hinv := fun t z => Ψ₁.Hinv t (Ψ₂.Hinv t z)
      smooth := by
        rw [show (Function.uncurry fun t x => Ψ₂.H t (Ψ₁.H t x)) =
          ((Function.uncurry Ψ₂.H) ∘ fun p : ℝ × R3 => (p.1, Function.uncurry Ψ₁.H p)) from rfl]
        exact Ψ₂.smooth.comp (contDiff_fst.prodMk Ψ₁.smooth)
      smooth_inv := by
        rw [show (Function.uncurry fun t z => Ψ₁.Hinv t (Ψ₂.Hinv t z)) =
          ((Function.uncurry Ψ₁.Hinv) ∘ fun p : ℝ × R3 => (p.1, Function.uncurry Ψ₂.Hinv p)) from rfl]
        exact Ψ₁.smooth_inv.comp (contDiff_fst.prodMk Ψ₂.smooth_inv)
      inv_left := fun t x => by rw [Ψ₂.inv_left, Ψ₁.inv_left]
      inv_right := fun t z => by rw [Ψ₁.inv_right, Ψ₂.inv_right]
      start := by funext x; simp [Ψ₁.start, Ψ₂.start]
    }, ?_, ?_⟩
    · intro t ht x hx
      dsimp only
      rw [hFix₁ t ht x hx, hFix₂ t ht x hx]
    · dsimp only
      rw [← Set.image_image, hImg₁, hImg₂]
  have hSymm_smooth : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    unfold symmStep
    exact (((Real.smoothTransition.contDiff.add contDiff_const).sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2)
  have hSymm_zero : symmStep 0 = 0 := by
    unfold symmStep
    rw [Real.smoothTransition.zero_of_nonpos le_rfl,
        Real.smoothTransition.one_of_one_le (by norm_num)]
    norm_num
  have hSymm_one : symmStep 1 = 1 := by
    unfold symmStep
    rw [Real.smoothTransition.one_of_one_le le_rfl,
        Real.smoothTransition.zero_of_nonpos (by norm_num)]
    norm_num
  have hSymm_bounds : ∀ t : ℝ, 0 ≤ symmStep t ∧ symmStep t ≤ 1 := by
    intro t
    unfold symmStep
    have h1 := Real.smoothTransition.nonneg t
    have h2 := Real.smoothTransition.le_one t
    have h3 := Real.smoothTransition.nonneg (1 - t)
    have h4 := Real.smoothTransition.le_one (1 - t)
    constructor <;> linarith
  rcases corner_round_avoidance_and_radius_tools with
    ⟨hRound_sub, hValid_mono, hSafe_exists, hExpand_env⟩
  have hDisj_env : ∀ (V : List R3) (ε : ℝ),
      Disjoint (plPolyImage V) avoid →
      (∀ k : Fin V.length, Disjoint (cornerTri V ε k) avoid) →
      Disjoint (plPolyImage V ∪ ⋃ k : Fin V.length, cornerTri V ε k) avoid := by
    intro V ε hDP hDT
    exact Set.disjoint_union_left.mpr ⟨hDP, Set.disjoint_iUnion_left.mpr hDT⟩
  have hShrinkSafe : ∀ (V : List R3) (ε_s ε₀ : ℝ),
      ValidRoundingRadius V ε_s →
      (∀ k : Fin V.length, Disjoint (cornerTri V ε_s k) avoid) →
      0 < ε₀ → ε₀ ≤ ε_s →
      ValidRoundingRadius V ε₀ ∧
        ∀ k : Fin V.length, Disjoint (cornerTri V ε₀ k) avoid := by
    intro V ε_s ε₀ hVs hAs hε₀_pos hε₀_le
    rcases hValid_mono V ε_s ε₀ hVs hε₀_pos hε₀_le with ⟨hV₀, hSub₀⟩
    exact ⟨hV₀, fun k => Disjoint.mono_left (hSub₀ k) (hAs k)⟩
  have hFamilyAvoidIso : ∀ Γ : ℝ → ℝ → R3,
      IsSmoothKnotFamily Γ →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Disjoint (Set.range (Γ t)) avoid) →
      AmbIsoFixing (Set.range (Γ 0)) (Set.range (Γ 1)) := by
    rintro Γ ⟨hΓ_smooth, hΓ_per, hΓ_inj, hΓ_imm⟩ hΓ_disj
    have hLocal : ∀ t₀ ∈ Set.Icc (0 : ℝ) 1,
        ∃ δ : ℝ, 0 < δ ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ →
            AmbIsoFixing (Set.range (Γ t₀)) (Set.range (Γ t)) := by
      intro t₀ ht₀
      let K₀ : Knot := {
        curve := Γ t₀
        smooth := by
          rw [show Γ t₀ = (Function.uncurry Γ) ∘ (fun θ : ℝ => (t₀, θ)) from rfl]
          exact hΓ_smooth.comp (contDiff_const.prodMk contDiff_id)
        periodic := hΓ_per t₀ ht₀
        injOn := hΓ_inj t₀ ht₀
        immersion := hΓ_imm t₀ ht₀
      }
      obtain ⟨r₀, Φ, hr₀_pos, hr₀_le, hΦ_src, hΦ_diff, hΦ_symm_diff, hΦ_core⟩ :=
        knot_solid_torus_tubular_nhd K₀
      have hCore_eq : Φ '' stdUnitCircle = Set.range (Γ t₀) := by
        unfold stdUnitCircle
        rw [← Set.range_comp']
        congr 1
        funext θ
        exact hΦ_core θ
      obtain ⟨r₁, hr₁_pos, hr₁_le, hDisj_r1, hSecBuilder⟩ :=
        knot_family_avoiding_tubular_sections avoid hClosed Γ
          ⟨hΓ_smooth, hΓ_per, hΓ_inj, hΓ_imm⟩ t₀ ht₀ (hΓ_disj t₀ ht₀)
          r₀ Φ hr₀_pos hr₀_le hΦ_src hΦ_diff hΦ_symm_diff hΦ_core
      obtain ⟨δ_sec, hδ_sec_pos, hSupIso⟩ :=
        supported_solid_torus_section_isotopy r₀ Φ hr₀_pos hr₀_le hΦ_src hΦ_diff hΦ_symm_diff
          r₁ hr₁_pos hr₁_le
      obtain ⟨δ_t, hδ_t_pos, hNear⟩ := hSecBuilder δ_sec hδ_sec_pos
      refine ⟨δ_t, hδ_t_pos, fun t ht hdist => ?_⟩
      obtain ⟨ξ, hξ_sm, hξ_per, hξ_bd, hξ_img⟩ := hNear t ht hdist
      obtain ⟨Ψ, hΨ_supp, hΨ_img⟩ := hSupIso ξ hξ_sm hξ_per hξ_bd
      refine ⟨Ψ, ?_, ?_⟩
      · intro s _ x hx
        exact hΨ_supp s x (fun hx_in => Set.disjoint_left.mp hDisj_r1 hx_in hx)
      · rw [hCore_eq, hξ_img] at hΨ_img
        exact hΨ_img
    let P_iso : ℝ → Prop := fun t => AmbIsoFixing (Set.range (Γ 0)) (Set.range (Γ t))
    let U₁ : Set ℝ := {x : ℝ | ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, P_iso t₀ ∧
      ∃ δ : ℝ, 0 < δ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ →
          AmbIsoFixing (Set.range (Γ t₀)) (Set.range (Γ t))) ∧
        x ∈ Metric.ball t₀ δ}
    let U₂ : Set ℝ := {x : ℝ | ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, ¬ P_iso t₀ ∧
      ∃ δ : ℝ, 0 < δ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ →
          AmbIsoFixing (Set.range (Γ t₀)) (Set.range (Γ t))) ∧
        x ∈ Metric.ball t₀ δ}
    have hU₁_open : IsOpen U₁ := by
      rw [isOpen_iff_mem_nhds]
      rintro x ⟨t₀, ht₀, hP, δ, hδ, hLoc, hx_ball⟩
      exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx_ball)
        (fun y hy => ⟨t₀, ht₀, hP, δ, hδ, hLoc, hy⟩)
    have hU₂_open : IsOpen U₂ := by
      rw [isOpen_iff_mem_nhds]
      rintro x ⟨t₀, ht₀, hnP, δ, hδ, hLoc, hx_ball⟩
      exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx_ball)
        (fun y hy => ⟨t₀, ht₀, hnP, δ, hδ, hLoc, hy⟩)
    have hSub_union : Set.Icc (0 : ℝ) 1 ⊆ U₁ ∪ U₂ := by
      intro t₀ ht₀
      obtain ⟨δ, hδ, hLoc⟩ := hLocal t₀ ht₀
      have hmem_ball : t₀ ∈ Metric.ball t₀ δ := Metric.mem_ball_self hδ
      by_cases hP : P_iso t₀
      · exact Or.inl ⟨t₀, ht₀, hP, δ, hδ, hLoc, hmem_ball⟩
      · exact Or.inr ⟨t₀, ht₀, hP, δ, hδ, hLoc, hmem_ball⟩
    have hDisj : Set.Icc (0 : ℝ) 1 ∩ (U₁ ∩ U₂) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨hx_Icc, ⟨t₁, _, hP₁, δ₁, _, hLoc₁, hx₁⟩, ⟨t₂, _, hnP₂, δ₂, _, hLoc₂, hx₂⟩⟩
      rw [Metric.mem_ball, Real.dist_eq] at hx₁ hx₂
      have hPx : P_iso x := hFix_trans hP₁ (hLoc₁ x hx_Icc hx₁)
      have hxt₂ : AmbIsoFixing (Set.range (Γ x)) (Set.range (Γ t₂)) :=
        hFix_symm (hLoc₂ x hx_Icc hx₂)
      exact hnP₂ (hFix_trans hPx hxt₂)
    have hIcc_or :=
      isPreconnected_iff_subset_of_disjoint.mp isPreconnected_Icc U₁ U₂
        hU₁_open hU₂_open hSub_union hDisj
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h0_U₁ : (0 : ℝ) ∈ U₁ := by
      obtain ⟨δ, hδ, hLoc⟩ := hLocal 0 h0_mem
      exact ⟨0, h0_mem, hFix_refl _, δ, hδ, hLoc, Metric.mem_ball_self hδ⟩
    have hSub_U₁ : Set.Icc (0 : ℝ) 1 ⊆ U₁ := by
      rcases hIcc_or with h1 | h2
      · exact h1
      · exfalso
        have hemp : (0 : ℝ) ∈ (∅ : Set ℝ) := by
          rw [← hDisj]
          exact ⟨h0_mem, h0_U₁, h2 h0_mem⟩
        exact hemp
    have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    rcases hSub_U₁ h1_mem with ⟨t₁, _, hP₁, δ₁, _, hLoc₁, h1_ball⟩
    rw [Metric.mem_ball, Real.dist_eq] at h1_ball
    exact hFix_trans hP₁ (hLoc₁ 1 h1_mem h1_ball)
  have hRadiusAvoidIso : ∀ (V : List R3), IsSimplePoly V →
      Disjoint (plPolyImage V) avoid →
      ∀ (ε_a ε_b : ℝ), ValidRoundingRadius V ε_a → ValidRoundingRadius V ε_b →
      (∀ k : Fin V.length, Disjoint (cornerTri V ε_a k) avoid) →
      (∀ k : Fin V.length, Disjoint (cornerTri V ε_b k) avoid) →
      AmbIsoFixing
        (Set.range (smoothCornerRound V ε_a))
        (Set.range (smoothCornerRound V ε_b)) := by
    intro V hSimp hDV ε_a ε_b hVa hVb hAa hAb
    have hεa_pos : 0 < ε_a := hVa.2.1
    have hεa_le : ε_a ≤ 1 / 4 := hVa.2.2.1
    have hεb_pos : 0 < ε_b := hVb.2.1
    have hεb_le : ε_b ≤ 1 / 4 := hVb.2.2.1
    let ε_fn : ℝ → ℝ := fun t => (1 - symmStep t) * ε_a + symmStep t * ε_b
    have hε_sm : ContDiff ℝ (⊤ : ℕ∞) ε_fn :=
      (((contDiff_const.sub hSymm_smooth).mul contDiff_const).add
        (hSymm_smooth.mul contDiff_const))
    have hε_pos_all : ∀ t : ℝ, 0 < ε_fn t := by
      intro t
      rcases hSymm_bounds t with ⟨hs0, hs1⟩
      have hmin_pos : 0 < min ε_a ε_b := lt_min hεa_pos hεb_pos
      have hmin_a : min ε_a ε_b ≤ ε_a := min_le_left _ _
      have hmin_b : min ε_a ε_b ≤ ε_b := min_le_right _ _
      have hge : min ε_a ε_b ≤ ε_fn t := by
        dsimp [ε_fn]
        nlinarith
      exact lt_of_lt_of_le hmin_pos hge
    have hε_le_max : ∀ t : ℝ, ε_fn t ≤ max ε_a ε_b := by
      intro t
      rcases hSymm_bounds t with ⟨hs0, hs1⟩
      have hmax_a : ε_a ≤ max ε_a ε_b := le_max_left _ _
      have hmax_b : ε_b ≤ max ε_a ε_b := le_max_right _ _
      dsimp [ε_fn]
      nlinarith
    have hmax_le : max ε_a ε_b ≤ 1 / 4 := max_le hεa_le hεb_le
    have hVal_max : ValidRoundingRadius V (max ε_a ε_b) := by
      rcases max_choice ε_a ε_b with h | h <;> rwa [h]
    have hAvoid_max : ∀ k : Fin V.length, Disjoint (cornerTri V (max ε_a ε_b) k) avoid := by
      intro k
      rcases max_choice ε_a ε_b with h | h
      · rw [h]; exact hAa k
      · rw [h]; exact hAb k
    have hSafe_all : ∀ t : ℝ,
        ValidRoundingRadius V (ε_fn t) ∧
          ∀ k : Fin V.length, Disjoint (cornerTri V (ε_fn t) k) avoid :=
      fun t => hShrinkSafe V (max ε_a ε_b) (ε_fn t) hVal_max hAvoid_max
        (hε_pos_all t) (hε_le_max t)
    have hFam : IsSmoothKnotFamily (fun t θ => smoothCornerRound V (ε_fn t) θ) :=
      parametric_corner_round_knot_family V.length (fun _ => V) ε_fn (fun _ => rfl)
        (fun _ => contDiff_const) hε_sm
        (fun t => ⟨hε_pos_all t, le_trans (hε_le_max t) hmax_le⟩)
        (fun _ _ => hSimp)
        (fun t _ => (hSafe_all t).1)
    have hFam_disj : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Disjoint (Set.range (fun θ => smoothCornerRound V (ε_fn t) θ)) avoid := by
      intro t _
      exact Disjoint.mono_left
        (hRound_sub V (ε_fn t) hSimp.1 (hε_pos_all t) (le_trans (hε_le_max t) hmax_le))
        (hDisj_env V (ε_fn t) hDV (hSafe_all t).2)
    have hIso := hFamilyAvoidIso _ hFam hFam_disj
    have h0 : ε_fn 0 = ε_a := by dsimp [ε_fn]; rw [hSymm_zero]; ring
    have h1 : ε_fn 1 = ε_b := by dsimp [ε_fn]; rw [hSymm_one]; ring
    rwa [h0, h1] at hIso
  have hRot : ∀ (L₁ rest : List R3),
      (IsSimplePoly (L₁ ++ rest) ↔ IsSimplePoly (rest ++ L₁)) ∧
      plPolyImage (L₁ ++ rest) = plPolyImage (rest ++ L₁) ∧
      (∀ ε : ℝ, ValidRoundingRadius (L₁ ++ rest) ε ↔ ValidRoundingRadius (rest ++ L₁) ε) ∧
      (∀ ε : ℝ, Set.range (smoothCornerRound (L₁ ++ rest) ε) =
        Set.range (smoothCornerRound (rest ++ L₁) ε)) := by
    intro L₁
    induction L₁ with
    | nil =>
        intro rest
        simp
    | cons v L₁' ih =>
        intro rest
        rcases reindexing_smooth_corner_round_invariance.1 v (L₁' ++ rest) with
          ⟨hS1, hI1, hV1, hR1⟩
        rcases ih (rest ++ [v]) with ⟨hS2, hI2, hV2, hR2⟩
        have ha1 : (v :: L₁') ++ rest = v :: (L₁' ++ rest) := List.cons_append
        have ha2 : (L₁' ++ rest) ++ [v] = L₁' ++ (rest ++ [v]) := List.append_assoc _ _ _
        have ha3 : (rest ++ [v]) ++ L₁' = rest ++ (v :: L₁') := by simp [List.append_assoc]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [ha1, hS1, ha2, hS2, ha3]
        · rw [ha1, hI1, ha2, hI2, ha3]
        · intro ε; rw [ha1, hV1 ε, ha2, hV2 ε, ha3]
        · intro ε; rw [ha1, hR1 ε, ha2, hR2 ε, ha3]
  have hSubdivAvoidIso : ∀ (W₁ W₂ : List R3),
      IsSimplePoly W₁ → IsSimplePoly W₂ →
      Disjoint (plPolyImage W₁) avoid → Disjoint (plPolyImage W₂) avoid →
      AvoidCollinearSubdiv W₁ W₂ →
      ∀ (ε_a ε_b : ℝ), ValidRoundingRadius W₁ ε_a → ValidRoundingRadius W₂ ε_b →
      (∀ k : Fin W₁.length, Disjoint (cornerTri W₁ ε_a k) avoid) →
      (∀ k : Fin W₂.length, Disjoint (cornerTri W₂ ε_b k) avoid) →
      AmbIsoFixing
        (Set.range (smoothCornerRound W₁ ε_a))
        (Set.range (smoothCornerRound W₂ ε_b)) := by
    intro W₁ W₂ hSW₁ hSW₂ hDW₁ hDW₂ ⟨L₁, A, C, L₂, hW₁, hW₂⟩ ε_a ε_b hVa hVb hAa hAb
    let M : R3 := (1 / 2 : ℝ) • (A + C)
    let R : List R3 := L₂ ++ L₁
    have hW₁_rot : W₁ = L₁ ++ (A :: C :: L₂) := by simp [hW₁, List.append_assoc]
    have hW₂_rot : W₂ = L₁ ++ (A :: M :: C :: L₂) := by simp [hW₂, M, List.append_assoc]
    have hACR_eq : (A :: C :: L₂) ++ L₁ = A :: C :: R := by simp [R]
    have hAMCR_eq : (A :: M :: C :: L₂) ++ L₁ = A :: M :: C :: R := by simp [R]
    rcases hRot L₁ (A :: C :: L₂) with ⟨hS_rot1, hI_rot1, _, hR_rot1⟩
    rcases hRot L₁ (A :: M :: C :: L₂) with ⟨_, _, _, hR_rot2⟩
    have hSimp_ACR : IsSimplePoly (A :: C :: R) := by
      rw [← hACR_eq, ← hS_rot1, ← hW₁_rot]
      exact hSW₁
    have hDisj_ACR : Disjoint (plPolyImage (A :: C :: R)) avoid := by
      rw [← hACR_eq, ← hI_rot1, ← hW₁_rot]
      exact hDW₁
    obtain ⟨ε_s1, hV_s1, hA_s1⟩ := hSafe_exists avoid hClosed W₁ hSW₁ hDW₁
    obtain ⟨ε_s1', hV_s1', hA_s1'⟩ :=
      hSafe_exists avoid hClosed (A :: C :: R) hSimp_ACR hDisj_ACR
    obtain ⟨ε_s2, hV_s2, hA_s2⟩ := hSafe_exists avoid hClosed W₂ hSW₂ hDW₂
    let ε₀ : ℝ := min (1 / 8 : ℝ) (min ε_s1 (min ε_s1' ε_s2))
    have hε₀_pos : 0 < ε₀ :=
      lt_min (by norm_num) (lt_min hV_s1.2.1 (lt_min hV_s1'.2.1 hV_s2.2.1))
    have hε₀_le8 : ε₀ ≤ 1 / 8 := min_le_left _ _
    have hε₀_le_s1 : ε₀ ≤ ε_s1 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hε₀_le_s1' : ε₀ ≤ ε_s1' :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hε₀_le_s2 : ε₀ ≤ ε_s2 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    rcases hShrinkSafe W₁ ε_s1 ε₀ hV_s1 hA_s1 hε₀_pos hε₀_le_s1 with ⟨hVal_W₁0, hAvoid_W₁0⟩
    rcases hShrinkSafe (A :: C :: R) ε_s1' ε₀ hV_s1' hA_s1' hε₀_pos hε₀_le_s1' with
      ⟨hVal_ACR0, hAvoid_ACR0⟩
    rcases hShrinkSafe W₂ ε_s2 ε₀ hV_s2 hA_s2 hε₀_pos hε₀_le_s2 with ⟨hVal_W₂0, hAvoid_W₂0⟩
    obtain ⟨Γ_sub, hΓ_fam, hΓ_0, hΓ_1, hΓ_env⟩ :=
      midpoint_subdivision_knot_family_subset A C R ε₀ hSimp_ACR hε₀_pos hε₀_le8 hVal_ACR0
    have hEnv_disj : Disjoint
        (plPolyImage (A :: C :: R) ∪ ⋃ k : Fin (A :: C :: R).length, cornerTri (A :: C :: R) ε₀ k)
        avoid :=
      hDisj_env (A :: C :: R) ε₀ hDisj_ACR hAvoid_ACR0
    have hΓ_disj : ∀ t ∈ Set.Icc (0 : ℝ) 1, Disjoint (Set.range (Γ_sub t)) avoid := by
      intro t ht
      refine Disjoint.mono_left ?_ hEnv_disj
      rintro _ ⟨θ, rfl⟩
      exact hΓ_env t ht θ
    have hIso_mid : AmbIsoFixing
        (Set.range (smoothCornerRound W₁ ε₀))
        (Set.range (smoothCornerRound W₂ ε₀)) := by
      have h := hFamilyAvoidIso Γ_sub hΓ_fam hΓ_disj
      rw [hΓ_0, hΓ_1] at h
      have hRange₁ : Set.range (smoothCornerRound W₁ ε₀) =
          Set.range (smoothCornerRound (A :: C :: R) ε₀) := by
        rw [hW₁_rot, hR_rot1 ε₀, hACR_eq]
      have hRange₂ : Set.range (smoothCornerRound W₂ ε₀) =
          Set.range (smoothCornerRound (A :: M :: C :: R) ε₀) := by
        rw [hW₂_rot, hR_rot2 ε₀, hAMCR_eq]
      rwa [hRange₁, hRange₂]
    exact hFix_trans
      (hRadiusAvoidIso W₁ hSW₁ hDW₁ ε_a ε₀ hVa hVal_W₁0 hAa hAvoid_W₁0)
      (hFix_trans hIso_mid
        (hRadiusAvoidIso W₂ hSW₂ hDW₂ ε₀ ε_b hVal_W₂0 hVb hAvoid_W₂0 hAb))
  have hExpandAvoidIso : ∀ (W₁ W₂ : List R3),
      IsSimplePoly W₁ → IsSimplePoly W₂ →
      Disjoint (plPolyImage W₁) avoid → Disjoint (plPolyImage W₂) avoid →
      AvoidElementaryExpand avoid W₁ W₂ →
      ∀ (ε_a ε_b : ℝ), ValidRoundingRadius W₁ ε_a → ValidRoundingRadius W₂ ε_b →
      (∀ k : Fin W₁.length, Disjoint (cornerTri W₁ ε_a k) avoid) →
      (∀ k : Fin W₂.length, Disjoint (cornerTri W₂ ε_b k) avoid) →
      AmbIsoFixing
        (Set.range (smoothCornerRound W₁ ε_a))
        (Set.range (smoothCornerRound W₂ ε_b)) := by
    intro W₁ W₂ hSW₁ hSW₂ hDW₁ hDW₂
      ⟨L₁, A, B, C, L₂, hW₁, hW₂, hNonCol, hEmpty, hDisjHull⟩ ε_a ε_b hVa hVb hAa hAb
    let M : R3 := (1 / 2 : ℝ) • (A + C)
    let R : List R3 := L₂ ++ L₁
    have hW₁_rot : W₁ = L₁ ++ (A :: C :: L₂) := by simp [hW₁, List.append_assoc]
    have hW₂_rot : W₂ = L₁ ++ (A :: B :: C :: L₂) := by simp [hW₂, List.append_assoc]
    have hACR_eq : (A :: C :: L₂) ++ L₁ = A :: C :: R := by simp [R]
    have hABCR_eq : (A :: B :: C :: L₂) ++ L₁ = A :: B :: C :: R := by simp [R]
    rcases hRot L₁ (A :: C :: L₂) with ⟨hS_rot1, hI_rot1, _, hR_rot1⟩
    rcases hRot L₁ (A :: B :: C :: L₂) with ⟨_, _, _, hR_rot2⟩
    have hSimp_ACR : IsSimplePoly (A :: C :: R) := by
      rw [← hACR_eq, ← hS_rot1, ← hW₁_rot]
      exact hSW₁
    have hImg_ACR : plPolyImage (A :: C :: R) = plPolyImage W₁ := by
      rw [← hACR_eq, ← hI_rot1, ← hW₁_rot]
    have hDisj_ACR : Disjoint (plPolyImage (A :: C :: R)) avoid := by
      rw [hImg_ACR]; exact hDW₁
    have hEmpty_ACR :
        plPolyImage (A :: C :: R) ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C := by
      rw [hImg_ACR]; exact hEmpty
    obtain ⟨ε_tri, hε_tri_pos, hε_tri_le8, _, hFam_ABCR⟩ :=
      head_triangle_expand_uniform_valid_radius A B C R hSimp_ACR hNonCol hEmpty_ACR
    obtain ⟨ε_env, hε_env_pos, _, hEnv_all⟩ :=
      hExpand_env avoid hClosed A B C R hSimp_ACR hDisj_ACR hDisjHull
    obtain ⟨ε_s1, hV_s1, hA_s1⟩ := hSafe_exists avoid hClosed W₁ hSW₁ hDW₁
    obtain ⟨ε_s1', hV_s1', hA_s1'⟩ :=
      hSafe_exists avoid hClosed (A :: C :: R) hSimp_ACR hDisj_ACR
    obtain ⟨ε_s2, hV_s2, hA_s2⟩ := hSafe_exists avoid hClosed W₂ hSW₂ hDW₂
    let ε₀ : ℝ := min (min ε_tri ε_env) (min ε_s1 (min ε_s1' ε_s2))
    have hε₀_pos : 0 < ε₀ :=
      lt_min (lt_min hε_tri_pos hε_env_pos)
        (lt_min hV_s1.2.1 (lt_min hV_s1'.2.1 hV_s2.2.1))
    have hε₀_le_tri : ε₀ ≤ ε_tri := le_trans (min_le_left _ _) (min_le_left _ _)
    have hε₀_le_env : ε₀ ≤ ε_env := le_trans (min_le_left _ _) (min_le_right _ _)
    have hε₀_le8 : ε₀ ≤ 1 / 8 := le_trans hε₀_le_tri hε_tri_le8
    have hε₀_le_s1 : ε₀ ≤ ε_s1 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hε₀_le_s1' : ε₀ ≤ ε_s1' :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hε₀_le_s2 : ε₀ ≤ ε_s2 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    rcases hShrinkSafe W₁ ε_s1 ε₀ hV_s1 hA_s1 hε₀_pos hε₀_le_s1 with ⟨hVal_W₁0, hAvoid_W₁0⟩
    rcases hShrinkSafe (A :: C :: R) ε_s1' ε₀ hV_s1' hA_s1' hε₀_pos hε₀_le_s1' with
      ⟨hVal_ACR0, hAvoid_ACR0⟩
    rcases hShrinkSafe W₂ ε_s2 ε₀ hV_s2 hA_s2 hε₀_pos hε₀_le_s2 with ⟨hVal_W₂0, hAvoid_W₂0⟩
    obtain ⟨Γ_sub, hΓ_sub_fam, hΓ_sub_0, hΓ_sub_1, hΓ_sub_env⟩ :=
      midpoint_subdivision_knot_family_subset A C R ε₀ hSimp_ACR hε₀_pos hε₀_le8 hVal_ACR0
    have hEnv_ACR_disj : Disjoint
        (plPolyImage (A :: C :: R) ∪ ⋃ k : Fin (A :: C :: R).length, cornerTri (A :: C :: R) ε₀ k)
        avoid :=
      hDisj_env (A :: C :: R) ε₀ hDisj_ACR hAvoid_ACR0
    have hΓ_sub_disj : ∀ t ∈ Set.Icc (0 : ℝ) 1, Disjoint (Set.range (Γ_sub t)) avoid := by
      intro t ht
      refine Disjoint.mono_left ?_ hEnv_ACR_disj
      rintro _ ⟨θ, rfl⟩
      exact hΓ_sub_env t ht θ
    have hIso_sub : AmbIsoFixing
        (Set.range (smoothCornerRound (A :: C :: R) ε₀))
        (Set.range (smoothCornerRound (A :: M :: C :: R) ε₀)) := by
      have h := hFamilyAvoidIso Γ_sub hΓ_sub_fam hΓ_sub_disj
      rwa [hΓ_sub_0, hΓ_sub_1] at h
    let B_fn : ℝ → R3 := fun t => (1 - symmStep t) • M + symmStep t • B
    let V_lin : ℝ → List R3 := fun t => A :: B_fn t :: C :: R
    have hLen_lin : ∀ t : ℝ, (V_lin t).length = R.length + 3 := fun _ => rfl
    have hB_sm : ContDiff ℝ (⊤ : ℕ∞) B_fn :=
      (((contDiff_const.sub hSymm_smooth).smul contDiff_const).add
        (hSymm_smooth.smul contDiff_const))
    have hVert_sm : ∀ i : Fin (R.length + 3),
        ContDiff ℝ (⊤ : ℕ∞) (fun t => (V_lin t)[i.val]'(by rw [hLen_lin t]; exact i.isLt)) := by
      rintro ⟨_ | _ | k, hk⟩
      · change ContDiff ℝ (⊤ : ℕ∞) (fun _ => A)
        exact contDiff_const
      · change ContDiff ℝ (⊤ : ℕ∞) B_fn
        exact hB_sm
      · have hk' : k < (C :: R).length := by simpa using hk
        have hfn : (fun t => (V_lin t)[k + 2]'(by rw [hLen_lin t]; exact hk)) =
            (fun _ => (C :: R)[k]'hk') := by
          funext t
          rfl
        rw [hfn]
        exact contDiff_const
    have hVal_lin : ∀ t ∈ Set.Icc (0 : ℝ) 1, ValidRoundingRadius (V_lin t) ε₀ := by
      intro t _
      exact (hValid_mono (V_lin t) ε_tri ε₀
        (hFam_ABCR (symmStep t) (hSymm_bounds t)).2 hε₀_pos hε₀_le_tri).1
    have hFam_lin : IsSmoothKnotFamily (fun t θ => smoothCornerRound (V_lin t) ε₀ θ) :=
      parametric_corner_round_knot_family (R.length + 3) V_lin (fun _ => ε₀) hLen_lin
        hVert_sm contDiff_const
        (fun _ => ⟨hε₀_pos, by linarith⟩)
        (fun t _ => (hFam_ABCR (symmStep t) (hSymm_bounds t)).1)
        hVal_lin
    have hFam_lin_disj : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Disjoint (Set.range (fun θ => smoothCornerRound (V_lin t) ε₀ θ)) avoid := by
      intro t _
      rcases hEnv_all ε₀ hε₀_pos hε₀_le_env (symmStep t) (hSymm_bounds t) with
        ⟨hDP_t, hDT_t⟩
      have h3_lin : 3 ≤ (V_lin t).length := by rw [hLen_lin t]; omega
      exact Disjoint.mono_left
        (hRound_sub (V_lin t) ε₀ h3_lin hε₀_pos (by linarith))
        (hDisj_env (V_lin t) ε₀ hDP_t hDT_t)
    have hIso_lin : AmbIsoFixing
        (Set.range (smoothCornerRound (A :: M :: C :: R) ε₀))
        (Set.range (smoothCornerRound (A :: B :: C :: R) ε₀)) := by
      have h := hFamilyAvoidIso _ hFam_lin hFam_lin_disj
      have hB0 : B_fn 0 = M := by dsimp [B_fn]; rw [hSymm_zero]; simp
      have hB1 : B_fn 1 = B := by dsimp [B_fn]; rw [hSymm_one]; simp
      dsimp only [V_lin] at h
      rwa [hB0, hB1] at h
    have hRange_W₁ : Set.range (smoothCornerRound W₁ ε₀) =
        Set.range (smoothCornerRound (A :: C :: R) ε₀) := by
      rw [hW₁_rot, hR_rot1 ε₀, hACR_eq]
    have hRange_W₂ : Set.range (smoothCornerRound W₂ ε₀) =
        Set.range (smoothCornerRound (A :: B :: C :: R) ε₀) := by
      rw [hW₂_rot, hR_rot2 ε₀, hABCR_eq]
    have hIso_mid : AmbIsoFixing
        (Set.range (smoothCornerRound W₁ ε₀))
        (Set.range (smoothCornerRound W₂ ε₀)) := by
      rw [hRange_W₁, hRange_W₂]
      exact hFix_trans hIso_sub hIso_lin
    exact hFix_trans
      (hRadiusAvoidIso W₁ hSW₁ hDW₁ ε_a ε₀ hVa hVal_W₁0 hAa hAvoid_W₁0)
      (hFix_trans hIso_mid
        (hRadiusAvoidIso W₂ hSW₂ hDW₂ ε₀ ε_b hVal_W₂0 hVb hAvoid_W₂0 hAb))
  have hStepAvoidIso : ∀ (W₁ W₂ : List R3), AvoidPLStep avoid W₁ W₂ →
      ∀ (ε_a ε_b : ℝ), ValidRoundingRadius W₁ ε_a → ValidRoundingRadius W₂ ε_b →
      (∀ k : Fin W₁.length, Disjoint (cornerTri W₁ ε_a k) avoid) →
      (∀ k : Fin W₂.length, Disjoint (cornerTri W₂ ε_b k) avoid) →
      AmbIsoFixing
        (Set.range (smoothCornerRound W₁ ε_a))
        (Set.range (smoothCornerRound W₂ ε_b)) := by
    rintro W₁ W₂ ⟨hSW₁, hSW₂, hDW₁, hDW₂, hStep⟩ ε_a ε_b hVa hVb hAa hAb
    rcases hStep with hCyc | hRev | hSubF | hSubB | hExpF | hExpB
    · rcases hCyc with ⟨v, vs, rfl, rfl⟩
      obtain ⟨ε_s1, hV_s1, hA_s1⟩ := hSafe_exists avoid hClosed (v :: vs) hSW₁ hDW₁
      obtain ⟨ε_s2, hV_s2, hA_s2⟩ := hSafe_exists avoid hClosed (vs ++ [v]) hSW₂ hDW₂
      let ε₀ : ℝ := min ε_s1 ε_s2
      have hε₀_pos : 0 < ε₀ := lt_min hV_s1.2.1 hV_s2.2.1
      rcases hShrinkSafe (v :: vs) ε_s1 ε₀ hV_s1 hA_s1 hε₀_pos (min_le_left _ _) with
        ⟨hVal₁0, hAvoid₁0⟩
      rcases hShrinkSafe (vs ++ [v]) ε_s2 ε₀ hV_s2 hA_s2 hε₀_pos (min_le_right _ _) with
        ⟨hVal₂0, hAvoid₂0⟩
      have hIso1 := hRadiusAvoidIso (v :: vs) hSW₁ hDW₁ ε_a ε₀ hVa hVal₁0 hAa hAvoid₁0
      rw [(reindexing_smooth_corner_round_invariance.1 v vs).2.2.2 ε₀] at hIso1
      exact hFix_trans hIso1
        (hRadiusAvoidIso (vs ++ [v]) hSW₂ hDW₂ ε₀ ε_b hVal₂0 hVb hAvoid₂0 hAb)
    · rw [hRev] at hSW₂ hDW₂ hVb hAb ⊢
      obtain ⟨ε_s1, hV_s1, hA_s1⟩ := hSafe_exists avoid hClosed W₁ hSW₁ hDW₁
      obtain ⟨ε_s2, hV_s2, hA_s2⟩ := hSafe_exists avoid hClosed W₁.reverse hSW₂ hDW₂
      let ε₀ : ℝ := min ε_s1 ε_s2
      have hε₀_pos : 0 < ε₀ := lt_min hV_s1.2.1 hV_s2.2.1
      rcases hShrinkSafe W₁ ε_s1 ε₀ hV_s1 hA_s1 hε₀_pos (min_le_left _ _) with
        ⟨hVal₁0, hAvoid₁0⟩
      rcases hShrinkSafe W₁.reverse ε_s2 ε₀ hV_s2 hA_s2 hε₀_pos (min_le_right _ _) with
        ⟨hVal₂0, hAvoid₂0⟩
      have hIso1 := hRadiusAvoidIso W₁ hSW₁ hDW₁ ε_a ε₀ hVa hVal₁0 hAa hAvoid₁0
      rw [reindexing_smooth_corner_round_invariance.2 W₁ ε₀ hSW₁.1 hε₀_pos hVal₁0.2.2.1] at hIso1
      exact hFix_trans hIso1
        (hRadiusAvoidIso W₁.reverse hSW₂ hDW₂ ε₀ ε_b hVal₂0 hVb hAvoid₂0 hAb)
    · exact hSubdivAvoidIso W₁ W₂ hSW₁ hSW₂ hDW₁ hDW₂ hSubF ε_a ε_b hVa hVb hAa hAb
    · exact hFix_symm
        (hSubdivAvoidIso W₂ W₁ hSW₂ hSW₁ hDW₂ hDW₁ hSubB ε_b ε_a hVb hVa hAb hAa)
    · exact hExpandAvoidIso W₁ W₂ hSW₁ hSW₂ hDW₁ hDW₂ hExpF ε_a ε_b hVa hVb hAa hAb
    · exact hFix_symm
        (hExpandAvoidIso W₂ W₁ hSW₂ hSW₁ hDW₂ hDW₁ hExpB ε_b ε_a hVb hVa hAb hAa)
  have hChainIso : ∀ (Y : List R3),
      Relation.ReflTransGen (AvoidPLStep avoid) P₁.vertices Y →
      IsSimplePoly Y →
      ∀ (ε_b : ℝ), ValidRoundingRadius Y ε_b →
        (∀ k : Fin Y.length, Disjoint (cornerTri Y ε_b k) avoid) →
        AmbIsoFixing
          (Set.range (smoothCornerRound P₁.vertices ε₁))
          (Set.range (smoothCornerRound Y ε_b)) := by
    intro Y hCY
    induction hCY with
    | refl =>
        intro _ ε_b hVb hAb
        exact hRadiusAvoidIso P₁.vertices hSimp₁ hDisj₁ ε₁ ε_b hValid₁ hVb hAvoidTri₁ hAb
    | @tail B C _ hBC ih =>
        intro _ ε_c hVc hAc
        obtain ⟨ε_mid, hV_mid, hA_mid⟩ := hSafe_exists avoid hClosed B hBC.1 hBC.2.2.1
        exact hFix_trans
          (ih hBC.1 ε_mid hV_mid hA_mid)
          (hStepAvoidIso B C hBC ε_mid ε_c hV_mid hVc hA_mid hAc)
  rw [hK₁, hK₂]
  exact hChainIso P₂.vertices hChain hSimp₂ ε₂ hValid₂ hAvoidTri₂


theorem polygonal_projection_rounds_to_smooth_diagram (P : PLKnot) (D : PlanarDiagram)
    (hSimple : P.IsSimple)
    (hProj : ProjectsPolygonalTo P.vertices D) :
    ∃ ε : ℝ, ∃ Ktilde : Knot,
      ValidRoundingRadius P.vertices ε ∧
      Ktilde.curve = smoothCornerRound P.vertices ε ∧
      ProjectsDirectlyTo Ktilde D :=
by
  let V : List R3 := P.vertices
  let n : ℕ := V.length
  have hn3 : 3 ≤ n := P.three_le
  have hn_pos : 0 < n := by omega
  have hn0 : V.length ≠ 0 := by omega
  let N : ℝ := (n : ℝ)
  have hN3 : (3 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast hn3
  have hN_pos : 0 < N := by linarith
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h2pi_ne : 2 * Real.pi ≠ 0 := ne_of_gt h2pi_pos
  have hScale_pos : 0 < N / (2 * Real.pi) := div_pos hN_pos h2pi_pos
  have hInvScale_pos : 0 < 2 * Real.pi / N := div_pos h2pi_pos hN_pos

  rcases hProj with ⟨_, hSingle, hEdge2D, hVertInj2D, τ,
    hτ_mono, hτ_per, hτ_nonint, hτ_open_open, hτ_open_cross, hτ_cross⟩

  
  let projXY_lin : R3 →ₗ[ℝ] ℝ × ℝ := {
    toFun := projXY
    map_add' := fun x y => by ext <;> simp [projXY]
    map_smul' := fun r x => by ext <;> simp [projXY]
  }
  let projXY_clm : R3 →L[ℝ] ℝ × ℝ :=
    ContinuousLinearMap.prod (EuclideanSpace.proj (0 : Fin 3)) (EuclideanSpace.proj (1 : Fin 3))
  have hprojXY_clm_coe : (projXY_clm : R3 → ℝ × ℝ) = projXY := by
    funext p; rfl
  have hprojXY_add : ∀ x y : R3, projXY (x + y) = projXY x + projXY y := projXY_lin.map_add
  have hprojXY_sub : ∀ x y : R3, projXY (x - y) = projXY x - projXY y := projXY_lin.map_sub
  have hprojXY_smul : ∀ (r : ℝ) (x : R3), projXY (r • x) = r • projXY x := projXY_lin.map_smul

  
  have hGetEq : ∀ {a b : ℕ} {ha : a < V.length} (hb : b < V.length), a = b → V[a]'ha = V[b]'hb := by
    intro a b ha hb hab; subst hab; rfl

  
  
  
  let idx : ℤ → ℕ := fun m => (m % (n : ℤ)).toNat
  have hnZ_pos : (0 : ℤ) < (n : ℤ) := by omega
  have hidx_cast : ∀ m : ℤ, ((idx m : ℕ) : ℤ) = m % (n : ℤ) := fun m =>
    Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))
  have hidx_lt : ∀ m : ℤ, idx m < n := by
    intro m
    have h1 := Int.emod_lt_of_pos m hnZ_pos
    have h2 := hidx_cast m
    omega
  have hidx_mod : ∀ m : ℤ, idx m % n = idx m := fun m => Nat.mod_eq_of_lt (hidx_lt m)
  have hidx_nat : ∀ k : ℕ, k < n → idx (k : ℤ) = k := by
    intro k hk
    have h1 : (k : ℤ) % (n : ℤ) = (k : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    dsimp [idx]
    rw [h1]
    exact Int.toNat_natCast k
  have hidx_succ : ∀ m : ℤ, idx (m + 1) = (idx m + 1) % n := by
    intro m
    have h1 : ((idx (m + 1) : ℕ) : ℤ) = (m + 1) % (n : ℤ) := hidx_cast (m + 1)
    have h2 : (((idx m + 1) % n : ℕ) : ℤ) = (m + 1) % (n : ℤ) := by
      rw [Int.natCast_mod, Nat.cast_add, Nat.cast_one, hidx_cast m, Int.emod_add_emod]
    omega
  have hidx_pred : ∀ m : ℤ, (idx m + n - 1) % n = idx (m - 1) := by
    intro m
    let a := idx (m - 1)
    have ha : a < n := hidx_lt (m - 1)
    have hm_eq : idx m = (a + 1) % n := by
      have h1 := hidx_succ (m - 1)
      have h2 : m - 1 + 1 = m := by ring
      rw [h2] at h1
      exact h1
    rw [hm_eq]
    by_cases ha1 : a + 1 < n
    · rw [Nat.mod_eq_of_lt ha1]
      have : a + 1 + n - 1 = a + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    · have ha_eq : a + 1 = n := by omega
      rw [ha_eq, Nat.mod_self]
      have : 0 + n - 1 = a := by omega
      rw [this, Nat.mod_eq_of_lt ha]
  have hidx_add_mul : ∀ m q : ℤ, idx (m + q * (n : ℤ)) = idx m := by
    intro m q
    dsimp [idx]
    rw [Int.add_mul_emod_self_right]

  have hPlCell_lt : ∀ (m : ℤ) (α : ℝ), 0 ≤ α → α < 1 →
      plCurve V ((m : ℝ) + α) =
        (1 - α) • V[idx m]'(hidx_lt m) + α • V[(idx m + 1) % n]'(Nat.mod_lt _ hn_pos) := by
    intro m α hα0 hα1
    unfold plCurve
    rw [dif_neg hn0]
    let q : ℤ := m / (n : ℤ)
    have hm_div : (n : ℤ) * q + (idx m : ℤ) = m := by
      rw [hidx_cast m]
      exact Int.mul_ediv_add_emod m (n : ℤ)
    have hm_real : (m : ℝ) = N * (q : ℝ) + (idx m : ℝ) := by
      have := congrArg (Int.cast : ℤ → ℝ) hm_div
      push_cast at this
      dsimp [N]
      linarith
    have hidx_real_lt : (idx m : ℝ) + α < N := by
      have : idx m + 1 ≤ n := hidx_lt m
      have : (idx m : ℝ) + 1 ≤ N := by dsimp [N]; exact_mod_cast this
      linarith
    have hfloor1 : Int.floor (((m : ℝ) + α) / N) = q := by
      rw [Int.floor_eq_iff]
      have hdiv : ((m : ℝ) + α) / N = (q : ℝ) + ((idx m : ℝ) + α) / N := by
        rw [hm_real]; field_simp; ring
      rw [hdiv]
      have h0 : 0 ≤ ((idx m : ℝ) + α) / N := div_nonneg (by positivity) (le_of_lt hN_pos)
      have h1 : ((idx m : ℝ) + α) / N < 1 := (div_lt_one hN_pos).mpr hidx_real_lt
      constructor <;> linarith
    let s₀ : ℝ := (m : ℝ) + α - N * (Int.floor (((m : ℝ) + α) / N) : ℝ)
    have hs₀ : s₀ = (idx m : ℝ) + α := by
      dsimp [s₀]; rw [hfloor1, hm_real]; ring
    have hfloor2 : Int.floor s₀ = (idx m : ℤ) := by
      rw [hs₀, Int.floor_eq_iff]; push_cast; constructor <;> linarith
    let k₀ : ℕ := (Int.floor s₀).toNat
    have hk₀ : k₀ = idx m := by
      dsimp [k₀]; rw [hfloor2, Int.toNat_natCast]
    have hα_eq : s₀ - (k₀ : ℝ) = α := by
      rw [hs₀, hk₀]; ring
    change (1 - (s₀ - (k₀ : ℝ))) • V[k₀ % n]'(Nat.mod_lt _ hn_pos) +
        (s₀ - (k₀ : ℝ)) • V[(k₀ + 1) % n]'(Nat.mod_lt _ hn_pos) =
      (1 - α) • V[idx m]'(hidx_lt m) + α • V[(idx m + 1) % n]'(Nat.mod_lt _ hn_pos)
    have hv1 : V[k₀ % n]'(Nat.mod_lt _ hn_pos) = V[idx m]'(hidx_lt m) :=
      hGetEq (hidx_lt m) (by rw [hk₀, hidx_mod])
    have hv2 : V[(k₀ + 1) % n]'(Nat.mod_lt _ hn_pos) = V[(idx m + 1) % n]'(Nat.mod_lt _ hn_pos) :=
      hGetEq (Nat.mod_lt _ hn_pos) (by rw [hk₀])
    rw [hα_eq, hv1, hv2]

  have hPlCell : ∀ (m : ℤ) (α : ℝ), 0 ≤ α → α ≤ 1 →
      plCurve V ((m : ℝ) + α) =
        (1 - α) • V[idx m]'(hidx_lt m) + α • V[(idx m + 1) % n]'(Nat.mod_lt _ hn_pos) := by
    intro m α hα0 hα1
    rcases lt_or_eq_of_le hα1 with hlt | rfl
    · exact hPlCell_lt m α hα0 hlt
    · rw [show (m : ℝ) + 1 = ((m + 1 : ℤ) : ℝ) + 0 by push_cast; ring,
        hPlCell_lt (m + 1) 0 le_rfl zero_lt_one]
      simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add]
      exact hGetEq (Nat.mod_lt _ hn_pos) (hidx_succ m)

  have hPlPer : ∀ (t : ℝ) (q : ℤ), plCurve V (t + (q : ℝ) * N) = plCurve V t := by
    intro t q
    unfold plCurve
    rw [dif_neg hn0, dif_neg hn0]
    let body : ℝ → R3 := fun s =>
      let k : ℕ := (Int.floor s).toNat
      let α : ℝ := s - (k : ℝ)
      (1 - α) • V[k % n]'(Nat.mod_lt _ hn_pos) + α • V[(k + 1) % n]'(Nat.mod_lt _ hn_pos)
    change body ((t + (q : ℝ) * N) - N * (Int.floor ((t + (q : ℝ) * N) / N) : ℝ)) =
      body (t - N * (Int.floor (t / N) : ℝ))
    congr 1
    have hdiv : (t + (q : ℝ) * N) / N = t / N + (q : ℝ) := by field_simp
    rw [hdiv, Int.floor_add_intCast]
    push_cast
    ring

  
  
  
  let f_step : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
  have hf_eq : ∀ σ : ℝ,
      f_step σ = Real.smoothTransition ((σ + 1) / 2) - Real.smoothTransition ((1 - σ) / 2) := by
    intro σ
    dsimp [f_step, symmStep]
    have h1 : 1 - (σ + 1) / 2 = (1 - σ) / 2 := by ring
    rw [h1]; ring
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f_step := by
    dsimp [f_step, symmStep]; fun_prop
  have hSAU_deriv : ∀ w : ℝ, HasDerivAt smoothAbsUnit (f_step w) w := by
    intro w
    change HasDerivAt (fun x => 1 + intervalIntegral f_step (-1) x MeasureTheory.volume) (f_step w) w
    have h1 := (hf_smooth.continuous.integral_hasStrictDerivAt (-1) w).hasDerivAt
    simpa using h1.const_add 1
  have hSAU_diff : Differentiable ℝ smoothAbsUnit := fun w => (hSAU_deriv w).differentiableAt
  have hSAU_deriv_eq : deriv smoothAbsUnit = f_step := funext fun w => (hSAU_deriv w).deriv
  have hSAU_smooth : ContDiff ℝ (⊤ : ℕ∞) smoothAbsUnit := by
    rw [contDiff_infty]
    intro m
    induction m with
    | zero => exact contDiff_zero.mpr hSAU_diff.continuous
    | succ m _ =>
      rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 from rfl]
      rw [contDiff_succ_iff_deriv]
      refine ⟨hSAU_diff, by simp, ?_⟩
      rw [hSAU_deriv_eq]
      exact hf_smooth.of_le (by simp)
  have hf_odd : ∀ σ : ℝ, f_step (-σ) = -f_step σ := by
    intro σ
    rw [hf_eq, hf_eq]
    have h1 : (-σ + 1) / 2 = (1 - σ) / 2 := by ring
    have h2 : (1 - -σ) / 2 = (σ + 1) / 2 := by ring
    rw [h1, h2]; ring
  have hSAU_even : ∀ w : ℝ, smoothAbsUnit (-w) = smoothAbsUnit w := by
    let G : ℝ → ℝ := fun w => smoothAbsUnit (-w) - smoothAbsUnit w
    have hG_deriv : ∀ w : ℝ, HasDerivAt G 0 w := by
      intro w
      have hneg : HasDerivAt (fun x : ℝ => -x) (-1) w := (hasDerivAt_id w).neg
      have hcomp : HasDerivAt (fun x => smoothAbsUnit (-x)) (f_step (-w) * -1) w :=
        (hSAU_deriv (-w)).comp w hneg
      have hsub : HasDerivAt G (f_step (-w) * -1 - f_step w) w := hcomp.sub (hSAU_deriv w)
      have hzero : f_step (-w) * -1 - f_step w = 0 := by rw [hf_odd]; ring
      rwa [hzero] at hsub
    have hG_const : ∀ w : ℝ, G w = G 0 := fun w =>
      is_const_of_deriv_eq_zero (fun x => (hG_deriv x).differentiableAt)
        (fun x => (hG_deriv x).deriv) w 0
    intro w
    have hw := hG_const w
    dsimp [G] at hw
    simp only [neg_zero, sub_self] at hw
    linarith
  have hSAU_neg1 : smoothAbsUnit (-1) = 1 := by simp [smoothAbsUnit]
  have hSAU_pos1 : smoothAbsUnit 1 = 1 := by have := hSAU_even 1; linarith
  have hf_bounds : ∀ σ : ℝ, -1 ≤ f_step σ ∧ f_step σ ≤ 1 := by
    intro σ
    rw [hf_eq]
    have h1 := Real.smoothTransition.nonneg ((σ + 1) / 2)
    have h2 := Real.smoothTransition.le_one ((σ + 1) / 2)
    have h3 := Real.smoothTransition.nonneg ((1 - σ) / 2)
    have h4 := Real.smoothTransition.le_one ((1 - σ) / 2)
    constructor <;> linarith
  have hf_one_of_ge : ∀ σ : ℝ, 1 ≤ σ → f_step σ = 1 := by
    intro σ hσ
    rw [hf_eq, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  let L₁ : ℝ → ℝ := fun w => smoothAbsUnit w - w
  have hL₁_deriv : ∀ w : ℝ, HasDerivAt L₁ (f_step w - 1) w :=
    fun w => (hSAU_deriv w).sub (hasDerivAt_id w)
  have hL₁_anti : Antitone L₁ :=
    antitone_of_deriv_nonpos (fun w => (hL₁_deriv w).differentiableAt)
      (fun w => by rw [(hL₁_deriv w).deriv]; linarith [(hf_bounds w).2])
  have hSAU_ge1 : ∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w := by
    have hL₁_mono : MonotoneOn L₁ (Set.Ici 1) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 1)
        (fun w _ => (hL₁_deriv w).continuousAt.continuousWithinAt)
        (fun w _ => (hL₁_deriv w).differentiableAt.differentiableWithinAt)
        (fun w hw => by
          have hw1 : w ∈ Set.Ici (1 : ℝ) := interior_subset hw
          change 1 ≤ w at hw1
          rw [(hL₁_deriv w).deriv, hf_one_of_ge w hw1]; norm_num)
    intro w hw
    have hle1 : L₁ w ≤ L₁ 1 := hL₁_anti hw
    have hge1 : L₁ 1 ≤ L₁ w := hL₁_mono (le_refl (1 : ℝ)) hw hw
    dsimp [L₁] at hle1 hge1
    linarith [hSAU_pos1]
  have hSAU_le_neg1 : ∀ w : ℝ, w ≤ -1 → smoothAbsUnit w = -w := by
    intro w hw
    rw [← hSAU_even w, hSAU_ge1 (-w) (by linarith)]
  have hSAU_ge_abs : ∀ w : ℝ, |w| ≤ smoothAbsUnit w := by
    have h_ge_id : ∀ w : ℝ, w ≤ smoothAbsUnit w := by
      intro w
      rcases le_total w 1 with hw | hw
      · have := hL₁_anti hw
        dsimp [L₁] at this
        linarith [hSAU_pos1]
      · linarith [hSAU_ge1 w hw]
    intro w
    refine abs_le.mpr ⟨?_, h_ge_id w⟩
    have := h_ge_id (-w)
    rw [hSAU_even] at this
    linarith
  have hSAU_le1 : ∀ w : ℝ, |w| ≤ 1 → smoothAbsUnit w ≤ 1 := by
    have h_anti_neg : AntitoneOn smoothAbsUnit (Set.Iic 0) :=
      antitoneOn_of_deriv_nonpos (convex_Iic 0)
        hSAU_diff.continuous.continuousOn
        hSAU_diff.differentiableOn
        (fun w hw => by
          have hw0 : w ∈ Set.Iic (0 : ℝ) := interior_subset hw
          change w ≤ 0 at hw0
          rw [hSAU_deriv_eq, hf_eq]
          have hmono := Real.smoothTransition.monotone (show (w + 1) / 2 ≤ (1 - w) / 2 by linarith)
          linarith)
    intro w hw
    rcases abs_le.mp hw with ⟨hw_lo, hw_hi⟩
    rcases le_total w 0 with hw0 | hw0
    · calc smoothAbsUnit w ≤ smoothAbsUnit (-1) :=
          h_anti_neg (show (-1 : ℝ) ∈ Set.Iic 0 by norm_num) hw0 hw_lo
        _ = 1 := hSAU_neg1
    · rw [← hSAU_even w]
      calc smoothAbsUnit (-w) ≤ smoothAbsUnit (-1) :=
          h_anti_neg (show (-1 : ℝ) ∈ Set.Iic 0 by norm_num)
            (show -w ∈ Set.Iic 0 by change -w ≤ 0; linarith) (by linarith)
        _ = 1 := hSAU_neg1

  
  
  
  
  have hVertDist2D : ∀ i j : Fin n, i ≠ j →
      projXY (V[i.val]'i.isLt) ≠ projXY (V[j.val]'j.isLt) := by
    intro i j hij heq
    have hi : plCurve V ((i.val : ℤ) : ℝ) = V[i.val]'i.isLt := by
      have h1 := hPlCell (i.val : ℤ) 0 le_rfl zero_le_one
      simp only [add_zero, sub_zero, one_smul, zero_smul] at h1
      rw [h1]; exact hGetEq i.isLt (hidx_nat i.val i.isLt)
    have hj : plCurve V ((j.val : ℤ) : ℝ) = V[j.val]'j.isLt := by
      have h1 := hPlCell (j.val : ℤ) 0 le_rfl zero_le_one
      simp only [add_zero, sub_zero, one_smul, zero_smul] at h1
      rw [h1]; exact hGetEq j.isLt (hidx_nat j.val j.isLt)
    have hproj_eq : projXY (plCurve V ((i.val : ℤ) : ℝ)) = projXY (plCurve V ((j.val : ℤ) : ℝ)) := by
      rw [hi, hj, heq]
    obtain ⟨m, hm⟩ := hVertInj2D (i.val : ℤ) ((j.val : ℤ) : ℝ) hproj_eq
    have hmZ : (i.val : ℤ) - (j.val : ℤ) = m * (n : ℤ) := by
      have : (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) = ((m * (n : ℤ) : ℤ) : ℝ) := by
        push_cast; exact hm
      exact_mod_cast this
    have hm0 : m = 0 := by
      have hi_lt : i.val < n := i.isLt
      have hj_lt : j.val < n := j.isLt
      rcases lt_trichotomy m 0 with hneg | rfl | hpos
      · exfalso; nlinarith
      · rfl
      · exfalso; nlinarith
    subst hm0
    simp only [ zero_mul ] at hmZ
    have hij_val : i.val = j.val := by omega
    exact hij (Fin.ext hij_val)

  let f_vv : Fin n × Fin n → ℝ := fun p =>
    if p.1 = p.2 then 1 else dist (projXY (V[p.1.val]'p.1.isLt)) (projXY (V[p.2.val]'p.2.isLt)) / 2
  have hf_vv_pos : ∀ p : Fin n × Fin n, 0 < f_vv p := by
    intro p; dsimp [f_vv]
    split_ifs with hp
    · norm_num
    · exact half_pos (dist_pos.mpr (hVertDist2D p.1 p.2 hp))
  have hUnivPair_ne : (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
    ⟨(⟨0, hn_pos⟩, ⟨0, hn_pos⟩), Finset.mem_univ _⟩
  obtain ⟨p_vv, _, hp_vv_min⟩ := Finset.exists_min_image Finset.univ f_vv hUnivPair_ne
  let δ_vv : ℝ := f_vv p_vv
  have hδ_vv_pos : 0 < δ_vv := hf_vv_pos p_vv
  have hδ_vv_le : ∀ i j : Fin n, i ≠ j →
      2 * δ_vv ≤ dist (projXY (V[i.val]'i.isLt)) (projXY (V[j.val]'j.isLt)) := by
    intro i j hij
    have hle := hp_vv_min (i, j) (Finset.mem_univ _)
    dsimp [δ_vv, f_vv] at hle
    rw [if_neg hij] at hle
    linarith

  
  let E2D : Fin n → Set (ℝ × ℝ) := fun j =>
    segment ℝ (projXY (V[j.val]'j.isLt))
      (projXY (V[(j.val + 1) % n]'(Nat.mod_lt _ hn_pos)))
  have hVertNotMemEdge2D : ∀ k j : Fin n,
      j.val ≠ k.val → (j.val + 1) % n ≠ k.val →
      projXY (V[k.val]'k.isLt) ∉ E2D j := by
    intro k j hjk hjk1 hmem
    dsimp [E2D] at hmem
    rw [segment_eq_image] at hmem
    rcases hmem with ⟨α, ⟨hα0, hα1⟩, hα_eq⟩
    have hk_pl : plCurve V ((k.val : ℤ) : ℝ) = V[k.val]'k.isLt := by
      have h1 := hPlCell (k.val : ℤ) 0 le_rfl zero_le_one
      simp only [add_zero, sub_zero, one_smul, zero_smul] at h1
      rw [h1]; exact hGetEq k.isLt (hidx_nat k.val k.isLt)
    have hj_pl : projXY (plCurve V (((j.val : ℤ) : ℝ) + α)) =
        (1 - α) • projXY (V[j.val]'j.isLt) +
          α • projXY (V[(j.val + 1) % n]'(Nat.mod_lt _ hn_pos)) := by
      rw [hPlCell (j.val : ℤ) α hα0 hα1, hprojXY_add, hprojXY_smul, hprojXY_smul,
        hGetEq j.isLt (hidx_nat j.val j.isLt)]
      have hmod : (idx (j.val : ℤ) + 1) % n = (j.val + 1) % n := by rw [hidx_nat j.val j.isLt]
      rw [hGetEq (Nat.mod_lt _ hn_pos) hmod]
    dsimp only [] at hα_eq
    have hproj_eq : projXY (plCurve V ((k.val : ℤ) : ℝ)) =
        projXY (plCurve V (((j.val : ℤ) : ℝ) + α)) := by
      rw [hk_pl, hj_pl, ← hα_eq]
    obtain ⟨m, hm⟩ := hVertInj2D (k.val : ℤ) (((j.val : ℤ) : ℝ) + α) hproj_eq
    change ((k.val : ℤ) : ℝ) - (((j.val : ℤ) : ℝ) + α) = (m : ℝ) * (n : ℝ) at hm
    let z : ℤ := (k.val : ℤ) - (j.val : ℤ) - m * (n : ℤ)
    have hα_z : α = (z : ℝ) := by dsimp [z]; push_cast at hm ⊢; linarith
    have hz0 : 0 ≤ z := by exact_mod_cast (hα_z ▸ hα0 : (0 : ℝ) ≤ (z : ℝ))
    have hz1 : z ≤ 1 := by exact_mod_cast (hα_z ▸ hα1 : (z : ℝ) ≤ (1 : ℝ))
    have hz_cases : z = 0 ∨ z = 1 := by omega
    rcases hz_cases with hz_zero | hz_one
    · have hk_eq_j : (k.val : ℤ) - (j.val : ℤ) = m * (n : ℤ) := by dsimp [z] at hz_zero; omega
      have hm0 : m = 0 := by
        have hk_lt : k.val < n := k.isLt
        have hj_lt : j.val < n := j.isLt
        rcases lt_trichotomy m 0 with hneg | rfl | hpos
        · exfalso; nlinarith
        · rfl
        · exfalso; nlinarith
      subst hm0
      simp only [zero_mul] at hk_eq_j
      exact hjk (by omega)
    · have hk_mod : (k.val : ℤ) = ((j.val + 1 : ℕ) : ℤ) + m * (n : ℤ) := by
        dsimp [z] at hz_one; push_cast; omega
      have hmodZ := congrArg (· % (n : ℤ)) hk_mod
      rw [Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by omega) (by exact_mod_cast k.isLt),
        ← Int.natCast_mod] at hmodZ
      exact hjk1 (by exact_mod_cast hmodZ.symm)

  have hPairVE : ∀ p : Fin n × Fin n, ∃ d : ℝ, 0 < d ∧
      (p.2.val ≠ p.1.val → (p.2.val + 1) % n ≠ p.1.val →
        ∀ q ∈ E2D p.2, d ≤ dist (projXY (V[p.1.val]'p.1.isLt)) q) := by
    intro p
    by_cases hinc : p.2.val = p.1.val ∨ (p.2.val + 1) % n = p.1.val
    · refine ⟨1, zero_lt_one, fun h1 h2 => ?_⟩
      exfalso; rcases hinc with h | h <;> [exact h1 h; exact h2 h]
    · push_neg at hinc
      have hE_comp : IsCompact (E2D p.2) := by
        dsimp [E2D]; rw [segment_eq_image]
        exact isCompact_Icc.image (by continuity)
      have hE_ne : (E2D p.2).Nonempty := ⟨_, left_mem_segment _ _ _⟩
      obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := hE_comp.exists_isMinOn hE_ne
        (show ContinuousOn (fun q => dist (projXY (V[p.1.val]'p.1.isLt)) q) (E2D p.2) from
          (Continuous.dist continuous_const continuous_id).continuousOn)
      have hq₀_ne : projXY (V[p.1.val]'p.1.isLt) ≠ q₀ := by
        intro heq
        exact hVertNotMemEdge2D p.1 p.2 hinc.1 hinc.2 (heq ▸ hq₀_mem)
      exact ⟨dist (projXY (V[p.1.val]'p.1.isLt)) q₀, dist_pos.mpr hq₀_ne,
        fun _ _ q hq => hq₀_min hq⟩

  let d_ve_fn : Fin n × Fin n → ℝ := fun p => Classical.choose (hPairVE p)
  obtain ⟨p_ve, _, hp_ve_min⟩ := Finset.exists_min_image Finset.univ d_ve_fn hUnivPair_ne
  let δ_ve : ℝ := d_ve_fn p_ve
  have hδ_ve_pos : 0 < δ_ve := (Classical.choose_spec (hPairVE p_ve)).1
  have hδ_ve_le : ∀ k j : Fin n, j.val ≠ k.val → (j.val + 1) % n ≠ k.val →
      ∀ q ∈ E2D j, δ_ve ≤ dist (projXY (V[k.val]'k.isLt)) q := by
    intro k j hjk hjk1 q hq
    exact le_trans (hp_ve_min (k, j) (Finset.mem_univ _))
      ((Classical.choose_spec (hPairVE (k, j))).2 hjk hjk1 q hq)

  
  have hUnivFin_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
  let edgeNorm2D : Fin n → ℝ := fun i =>
    ‖projXY (V[(i.val + 1) % n]'(Nat.mod_lt _ hn_pos) - V[i.val]'i.isLt)‖
  obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image Finset.univ edgeNorm2D hUnivFin_ne
  let M_max : ℝ := edgeNorm2D i_max
  have hM_max_nonneg : 0 ≤ M_max := norm_nonneg _
  let M_edge : ℝ := 1 + M_max
  have hM_edge_pos : 0 < M_edge := by dsimp [M_edge]; linarith
  have hEdgeNorm_le : ∀ i : Fin n, edgeNorm2D i ≤ M_max := fun i => hi_max i (Finset.mem_univ _)

  
  have hWF : isWellFormedDiagramBool D = true := by
    unfold isSingleKnotDiagramBool at hSingle
    simp only [Bool.and_eq_true] at hSingle
    exact hSingle.1.1
  have hD_len_pos : 1 ≤ D.length := by
    unfold isWellFormedDiagramBool at hWF
    simp only [Bool.and_eq_true, Nat.ble_eq] at hWF
    exact hWF.1
  let E_per : ℕ := 2 * D.length
  have hE_pos : 0 < E_per := by dsimp [E_per]; omega
  have hE_Z_pos : (0 : ℤ) < (E_per : ℤ) := by omega

  have hτ_per_mul : ∀ r q : ℤ, τ (r + q * (E_per : ℤ)) = τ r + (q : ℝ) * N := by
    have h_nat : ∀ (r : ℤ) (m : ℕ), τ (r + (m : ℤ) * (E_per : ℤ)) = τ r + (m : ℝ) * N := by
      intro r m
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep : r + ((m + 1 : ℕ) : ℤ) * (E_per : ℤ) =
            (r + (m : ℤ) * (E_per : ℤ)) + (2 * D.length : ℕ) := by
          dsimp [E_per]; push_cast; ring
        rw [hstep, hτ_per]
        change τ (r + (m : ℤ) * (E_per : ℤ)) + N = _
        rw [ih]; push_cast; ring
    have h_neg : ∀ (r : ℤ) (m : ℕ), τ (r - (m : ℤ) * (E_per : ℤ)) = τ r - (m : ℝ) * N := by
      intro r m
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep : (r - ((m + 1 : ℕ) : ℤ) * (E_per : ℤ)) + (2 * D.length : ℕ) =
            r - (m : ℤ) * (E_per : ℤ) := by
          dsimp [E_per]; push_cast; ring
        have h1 := hτ_per (r - ((m + 1 : ℕ) : ℤ) * (E_per : ℤ))
        change τ ((r - ((m + 1 : ℕ) : ℤ) * (E_per : ℤ)) + (2 * D.length : ℕ)) =
          τ (r - ((m + 1 : ℕ) : ℤ) * (E_per : ℤ)) + N at h1
        rw [hstep, ih] at h1
        push_cast at h1 ⊢
        linarith
    intro r q
    rcases le_or_gt 0 q with hq | hq
    · have hqm : ((q.toNat : ℕ) : ℤ) = q := Int.toNat_of_nonneg hq
      have h1 := h_nat r q.toNat
      rw [hqm] at h1
      have hqmR : ((q.toNat : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast hqm
      rwa [hqmR] at h1
    · have hqm : (( (-q).toNat : ℕ) : ℤ) = -q := Int.toNat_of_nonneg (by omega)
      have hqmR : (((-q).toNat : ℕ) : ℝ) = -(q : ℝ) := by
        have := congrArg (Int.cast : ℤ → ℝ) hqm; push_cast at this; exact this
      have h1 := h_neg r (-q).toNat
      have harg : r - (((-q).toNat : ℕ) : ℤ) * (E_per : ℤ) = r + q * (E_per : ℤ) := by
        rw [hqm]; ring
      rw [harg, hqmR] at h1
      linarith

  let g_tau : ℤ → ℝ := fun m =>
    min (τ m - (Int.floor (τ m) : ℝ)) ((Int.floor (τ m) : ℝ) + 1 - τ m)
  have hg_tau_pos : ∀ m : ℤ, 0 < g_tau m := by
    intro m
    have hne := hτ_nonint m (Int.floor (τ m))
    have hle := Int.floor_le (τ m)
    have hlt_lo : (Int.floor (τ m) : ℝ) < τ m := lt_of_le_of_ne hle hne.symm
    have hlt_hi : τ m < (Int.floor (τ m) : ℝ) + 1 := Int.lt_floor_add_one (τ m)
    exact lt_min (by linarith) (by linarith)

  have hUnivE_ne : (Finset.univ : Finset (Fin E_per)).Nonempty := ⟨⟨0, hE_pos⟩, Finset.mem_univ _⟩
  obtain ⟨i_tau, _, hi_tau_min⟩ :=
    Finset.exists_min_image Finset.univ (fun i : Fin E_per => g_tau (i.val : ℤ) / 2) hUnivE_ne
  let δ_τ : ℝ := g_tau (i_tau.val : ℤ) / 2
  have hδ_τ_pos : 0 < δ_τ := half_pos (hg_tau_pos (i_tau.val : ℤ))
  have hg_tau_ge : ∀ k : ℤ, 2 * δ_τ ≤ g_tau k := by
    intro k
    let r_nat : ℕ := (k % (E_per : ℤ)).toNat
    have hr_cast : ((r_nat : ℕ) : ℤ) = k % (E_per : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))
    have hr_lt : r_nat < E_per := by
      have := Int.emod_lt_of_pos k hE_Z_pos
      omega
    let q : ℤ := k / (E_per : ℤ)
    have hk_eq : k = (r_nat : ℤ) + q * (E_per : ℤ) := by
      have h1 := Int.mul_ediv_add_emod k (E_per : ℤ)
      rw [← hr_cast] at h1
      linarith
    have hτ_eq : τ k = τ (r_nat : ℤ) + ((q * (n : ℤ) : ℤ) : ℝ) := by
      conv_lhs => rw [hk_eq]
      rw [hτ_per_mul]
      push_cast; rfl
    have hfl_eq : Int.floor (τ k) = Int.floor (τ (r_nat : ℤ)) + q * (n : ℤ) := by
      rw [hτ_eq, Int.floor_add_intCast]
    have hsub1 : τ k - (Int.floor (τ k) : ℝ) =
        τ (r_nat : ℤ) - (Int.floor (τ (r_nat : ℤ)) : ℝ) := by
      rw [hfl_eq, hτ_eq]; push_cast; ring
    have hsub2 : (Int.floor (τ k) : ℝ) + 1 - τ k =
        (Int.floor (τ (r_nat : ℤ)) : ℝ) + 1 - τ (r_nat : ℤ) := by
      rw [hfl_eq, hτ_eq]; push_cast; ring
    have hg_eq : g_tau k = g_tau (r_nat : ℤ) := by
      dsimp only [g_tau]; rw [hsub1, hsub2]
    rw [hg_eq]
    have hmin := hi_tau_min ⟨r_nat, hr_lt⟩ (Finset.mem_univ _)
    dsimp [δ_τ] at hmin ⊢
    linarith

  
  let ε : ℝ := min (1 / 4) (min δ_τ (min δ_vv δ_ve / M_edge))
  have hε_pos : 0 < ε := by
    dsimp [ε]
    refine lt_min (by norm_num) (lt_min hδ_τ_pos (div_pos (lt_min hδ_vv_pos hδ_ve_pos) hM_edge_pos))
  have hε_le : ε ≤ 1 / 4 := min_le_left _ _
  have hε_le_tau : ε ≤ δ_τ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_edge_le : ε * M_edge ≤ min δ_vv δ_ve := by
    have h1 : ε ≤ min δ_vv δ_ve / M_edge :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    exact (le_div_iff₀ hM_edge_pos).mp h1

  have hτ_clear : ∀ k : ℤ,
      (Int.floor (τ k) : ℝ) + ε < τ k ∧ τ k < (Int.floor (τ k) : ℝ) + 1 - ε := by
    intro k
    have hg := hg_tau_ge k
    have h1 : 2 * δ_τ ≤ τ k - (Int.floor (τ k) : ℝ) := le_trans hg (min_le_left _ _)
    have h2 : 2 * δ_τ ≤ (Int.floor (τ k) : ℝ) + 1 - τ k := le_trans hg (min_le_right _ _)
    constructor <;> linarith

  
  have hPlCornerPlus : ∀ k : Fin n,
      plCurve V ((k.val : ℝ) + ε) =
        V[k.val]'k.isLt + ε • (V[(k.val + 1) % n]'(Nat.mod_lt _ hn_pos) - V[k.val]'k.isLt) := by
    intro k
    rw [show (k.val : ℝ) + ε = ((k.val : ℤ) : ℝ) + ε from rfl,
      hPlCell (k.val : ℤ) ε (le_of_lt hε_pos) (by linarith),
      hGetEq k.isLt (hidx_nat k.val k.isLt),
      hGetEq (Nat.mod_lt _ hn_pos) (show (idx (k.val : ℤ) + 1) % n = (k.val + 1) % n by rw [hidx_nat k.val k.isLt])]
    module
  have hPlCornerMinus : ∀ k : Fin n,
      plCurve V ((k.val : ℝ) - ε) =
        V[k.val]'k.isLt -
          ε • (V[k.val]'k.isLt - V[(k.val + n - 1) % n]'(Nat.mod_lt _ hn_pos)) := by
    intro k
    have h1 : (k.val : ℝ) - ε = (((k.val : ℤ) - 1 : ℤ) : ℝ) + (1 - ε) := by push_cast; ring
    rw [h1, hPlCell ((k.val : ℤ) - 1) (1 - ε) (by linarith) (by linarith)]
    have hprev_idx : idx ((k.val : ℤ) - 1) = (k.val + n - 1) % n := by
      rw [← hidx_pred (k.val : ℤ), hidx_nat k.val k.isLt]
    have hcurr_idx : (idx ((k.val : ℤ) - 1) + 1) % n = k.val := by
      rw [← hidx_succ ((k.val : ℤ) - 1), show (k.val : ℤ) - 1 + 1 = (k.val : ℤ) by ring,
        hidx_nat k.val k.isLt]
    rw [hGetEq (Nat.mod_lt _ hn_pos) hprev_idx, hGetEq k.isLt hcurr_idx]
    module

  have hCornerBall2D : ∀ k : Fin n,
      projXY '' cornerTri V ε k ⊆ Metric.ball (projXY (V[k.val]'k.isLt)) (ε * M_edge) := by
    intro k
    change (projXY_lin : R3 → ℝ × ℝ) '' cornerTri V ε k ⊆ _
    unfold cornerTri
    rw [projXY_lin.image_convexHull]
    refine convexHull_min ?_ (convex_ball _ _)
    rintro _ ⟨x, hx, rfl⟩
    change projXY x ∈ Metric.ball (projXY (V[k.val]'k.isLt)) (ε * M_edge)
    rw [Metric.mem_ball, dist_eq_norm, ← hprojXY_sub]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · rw [hPlCornerMinus k]
      let k_prev : Fin n := ⟨(k.val + n - 1) % n, Nat.mod_lt _ hn_pos⟩
      have hk_prev_next : (k_prev.val + 1) % n = k.val := by
        dsimp [k_prev]
        have := hidx_succ ((k.val : ℤ) - 1)
        rw [show (k.val : ℤ) - 1 + 1 = (k.val : ℤ) by ring, hidx_nat k.val k.isLt] at this
        rw [← hidx_pred (k.val : ℤ), hidx_nat k.val k.isLt] at this
        exact this.symm
      have hsub_eq : V[k.val]'k.isLt - ε • (V[k.val]'k.isLt - V[k_prev.val]'k_prev.isLt) - V[k.val]'k.isLt =
          (-ε) • (V[(k_prev.val + 1) % n]'(Nat.mod_lt _ hn_pos) - V[k_prev.val]'k_prev.isLt) := by
        rw [hGetEq k.isLt hk_prev_next]
        module
      change ‖projXY (V[k.val]'k.isLt - ε • (V[k.val]'k.isLt - V[k_prev.val]'k_prev.isLt) - V[k.val]'k.isLt)‖ < _
      rw [hsub_eq, hprojXY_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hε_pos]
      have hle := hEdgeNorm_le k_prev
      dsimp [edgeNorm2D] at hle
      dsimp [M_edge]
      nlinarith
    · have hprojXY_zero : projXY 0 = 0 := projXY_lin.map_zero
      rw [sub_self, hprojXY_zero, norm_zero]
      exact mul_pos hε_pos hM_edge_pos
    · rw [hPlCornerPlus k]
      have hsub_eq : V[k.val]'k.isLt + ε • (V[(k.val + 1) % n]'(Nat.mod_lt _ hn_pos) - V[k.val]'k.isLt) -
          V[k.val]'k.isLt = ε • (V[(k.val + 1) % n]'(Nat.mod_lt _ hn_pos) - V[k.val]'k.isLt) := by
        module
      rw [hsub_eq, hprojXY_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
      have hle := hEdgeNorm_le k
      dsimp [edgeNorm2D] at hle
      dsimp [M_edge]
      nlinarith

  have hTruncSubE2D : ∀ j : Fin n, projXY '' truncSeg V ε j ⊆ E2D j := by
    intro j
    rintro _ ⟨x, hx, rfl⟩
    unfold truncSeg at hx
    rw [segment_eq_image] at hx
    rcases hx with ⟨μ, ⟨hμ0, hμ1⟩, rfl⟩
    rw [hprojXY_add, hprojXY_smul, hprojXY_smul]
    have hA_mem : projXY (plCurve V ((j.val : ℝ) + ε)) ∈ E2D j := by
      rw [show (j.val : ℝ) + ε = ((j.val : ℤ) : ℝ) + ε from rfl,
        hPlCell (j.val : ℤ) ε (le_of_lt hε_pos) (by linarith),
        hprojXY_add, hprojXY_smul, hprojXY_smul,
        hGetEq j.isLt (hidx_nat j.val j.isLt),
        hGetEq (Nat.mod_lt _ hn_pos) (show (idx (j.val : ℤ) + 1) % n = (j.val + 1) % n by rw [hidx_nat j.val j.isLt])]
      dsimp [E2D]; rw [segment_eq_image]
      exact ⟨ε, ⟨le_of_lt hε_pos, by linarith⟩, rfl⟩
    have hB_mem : projXY (plCurve V ((j.val : ℝ) + 1 - ε)) ∈ E2D j := by
      rw [show (j.val : ℝ) + 1 - ε = ((j.val : ℤ) : ℝ) + (1 - ε) by push_cast; ring,
        hPlCell (j.val : ℤ) (1 - ε) (by linarith) (by linarith),
        hprojXY_add, hprojXY_smul, hprojXY_smul,
        hGetEq j.isLt (hidx_nat j.val j.isLt),
        hGetEq (Nat.mod_lt _ hn_pos) (show (idx (j.val : ℤ) + 1) % n = (j.val + 1) % n by rw [hidx_nat j.val j.isLt])]
      dsimp [E2D]; rw [segment_eq_image]
      exact ⟨1 - ε, ⟨by linarith, by linarith⟩, rfl⟩
    exact (convex_segment _ _).segment_subset hA_mem hB_mem (by rw [segment_eq_image]; exact ⟨μ, ⟨hμ0, hμ1⟩, rfl⟩)

  have hClear2D : ValidPlanar2DClearance V ε := by
    constructor
    · intro i j hij
      rw [Set.disjoint_left]
      intro p hpi hpj
      have hbi := Metric.mem_ball.mp (hCornerBall2D i hpi)
      have hbj := Metric.mem_ball.mp (hCornerBall2D j hpj)
      have hsep := hδ_vv_le i j hij
      have htri := dist_triangle (projXY (V[i.val]'i.isLt)) p (projXY (V[j.val]'j.isLt))
      rw [dist_comm (projXY (V[i.val]'i.isLt)) p] at htri
      have hvv : ε * M_edge ≤ δ_vv := le_trans hε_edge_le (min_le_left _ _)
      linarith
    · intro k j hjk hjk1
      rw [Set.disjoint_left]
      intro p hpk hpj
      have hbk := Metric.mem_ball.mp (hCornerBall2D k hpk)
      rw [dist_comm] at hbk
      have hej := hTruncSubE2D j hpj
      have hsep := hδ_ve_le k j hjk hjk1 p hej
      have hve : ε * M_edge ≤ δ_ve := le_trans hε_edge_le (min_le_right _ _)
      linarith

  have hValid : ValidRoundingRadius V ε :=
    ⟨hn3, hε_pos, hε_le,
      fun i j hij => Disjoint.of_image (hClear2D.1 i j hij),
      fun k j hjk hjk1 => Disjoint.of_image (hClear2D.2 k j hjk hjk1)⟩

  
  have hSA_eq : ∀ u : ℝ, smoothAbs ε u = ε * smoothAbsUnit (u / ε) := by
    intro u; unfold smoothAbs; rw [if_neg (not_le.mpr hε_pos)]
  have hSA_smooth : ContDiff ℝ (⊤ : ℕ∞) (smoothAbs ε) := by
    rw [show smoothAbs ε = fun u => ε * smoothAbsUnit (u / ε) from funext hSA_eq]
    have hdiv_sm : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => u / ε) := by fun_prop
    exact contDiff_const.mul (hSAU_smooth.comp hdiv_sm)
  have hSA_deriv : ∀ u : ℝ, HasDerivAt (smoothAbs ε) (f_step (u / ε)) u := by
    intro u
    rw [show smoothAbs ε = fun x => ε * smoothAbsUnit (x / ε) from funext hSA_eq]
    have hdiv : HasDerivAt (fun x : ℝ => x / ε) (1 / ε) u := by
      simpa using (hasDerivAt_id u).div_const ε
    have hcomp := ((hSAU_deriv (u / ε)).comp u hdiv).const_mul ε
    have hval : ε * (f_step (u / ε) * (1 / ε)) = f_step (u / ε) := by
      field_simp [ne_of_gt hε_pos]
    rwa [hval] at hcomp
  have hSA_ge : ∀ {u : ℝ}, ε ≤ u → smoothAbs ε u = u := by
    intro u hu
    rw [hSA_eq u, hSAU_ge1 (u / ε) ((one_le_div hε_pos).mpr hu)]
    field_simp [ne_of_gt hε_pos]
  have hSA_le : ∀ {u : ℝ}, u ≤ -ε → smoothAbs ε u = -u := by
    intro u hu
    have hdiv_le : u / ε ≤ -1 := by
      rw [div_le_iff₀ hε_pos]; linarith
    rw [hSA_eq u, hSAU_le_neg1 (u / ε) hdiv_le]
    field_simp [ne_of_gt hε_pos]
  have hSA_bounds : ∀ {u : ℝ}, |u| ≤ ε → |u| ≤ smoothAbs ε u ∧ smoothAbs ε u ≤ ε := by
    intro u hu
    rw [hSA_eq u]
    have habs_div : |u / ε| = |u| / ε := by rw [abs_div, abs_of_pos hε_pos]
    have hlo := mul_le_mul_of_nonneg_left (hSAU_ge_abs (u / ε)) (le_of_lt hε_pos)
    rw [habs_div, mul_div_cancel₀ _ (ne_of_gt hε_pos)] at hlo
    have h1 : |u / ε| ≤ 1 := by rw [habs_div, div_le_one hε_pos]; exact hu
    have hhi := mul_le_mul_of_nonneg_left (hSAU_le1 (u / ε) h1) (le_of_lt hε_pos)
    rw [mul_one] at hhi
    exact ⟨hlo, hhi⟩

  
  
  
  let γ : ℝ → R3 := smoothCornerRound V ε
  let u_fn : ℤ → ℝ → ℝ := fun k θ => N * θ / (2 * Real.pi) - (k : ℝ)
  let v_prev : ℤ → R3 := fun k => V[(idx k + n - 1) % n]'(Nat.mod_lt _ hn_pos)
  let v_curr : ℤ → R3 := fun k => V[idx k]'(hidx_lt k)
  let v_next : ℤ → R3 := fun k => V[(idx k + 1) % n]'(Nat.mod_lt _ hn_pos)
  let d_in : ℤ → R3 := fun k => v_curr k - v_prev k
  let d_out : ℤ → R3 := fun k => v_next k - v_curr k
  let localCorner : ℤ → ℝ → R3 := fun k θ =>
    v_curr k + (u_fn k θ / 2) • (d_in k + d_out k) +
      (smoothAbs ε (u_fn k θ) / 2) • (d_out k - d_in k)

  have hWideAgree : ∀ (k : ℤ) (θ : ℝ),
      (k : ℝ) - 1 + ε ≤ N * θ / (2 * Real.pi) →
      N * θ / (2 * Real.pi) ≤ (k : ℝ) + 1 - ε →
      γ θ = localCorner k θ := by
    intro k θ hlo hhi
    dsimp [γ]
    unfold smoothCornerRound
    rw [dif_neg hn0]
    let s : ℝ := N * θ / (2 * Real.pi)
    let m : ℤ := Int.floor (s + 1 / 2)
    have hm_le_s : (m : ℝ) ≤ s + 1 / 2 := Int.floor_le (s + 1 / 2)
    have hs_lt_m1 : s + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (s + 1 / 2)
    have hm_gt : ((k - 2 : ℤ) : ℝ) < (m : ℝ) := by
      dsimp [s] at hm_le_s hs_lt_m1; push_cast; linarith
    have hm_lt : (m : ℝ) < ((k + 2 : ℤ) : ℝ) := by
      dsimp [s] at hm_le_s hs_lt_m1; push_cast; linarith
    have hm_gtZ : k - 2 < m := by exact_mod_cast hm_gt
    have hm_ltZ : m < k + 2 := by exact_mod_cast hm_lt
    have hm_cases : m = k - 1 ∨ m = k ∨ m = k + 1 := by omega
    let scrBody : ℝ → ℕ → R3 := fun u id0 =>
      let vp := V[(id0 + n - 1) % n]'(Nat.mod_lt _ hn_pos)
      let vc := V[id0 % n]'(Nat.mod_lt _ hn_pos)
      let vn := V[(id0 + 1) % n]'(Nat.mod_lt _ hn_pos)
      vc + (u / 2) • ((vc - vp) + (vn - vc)) + (smoothAbs ε u / 2) • ((vn - vc) - (vc - vp))
    change scrBody (s - (m : ℝ)) (idx m) = localCorner k θ
    rcases hm_cases with hm_eq | hm_eq | hm_eq
    · 
      rw [hm_eq] at hs_lt_m1 ⊢
      have hs_half : s < (k : ℝ) - 1 / 2 := by push_cast at hs_lt_m1; linarith
      have hu_m : ε ≤ s - ((k - 1 : ℤ) : ℝ) := by push_cast; dsimp [s]; linarith
      have hu_k : u_fn k θ ≤ -ε := by dsimp [u_fn]; dsimp [s] at hs_half; linarith
      dsimp [scrBody, localCorner, d_in, d_out]
      rw [hSA_ge hu_m, hSA_le hu_k]
      have hvc : V[idx (k - 1) % n]'(Nat.mod_lt _ hn_pos) = v_prev k :=
        hGetEq (Nat.mod_lt _ hn_pos) (by rw [hidx_mod, hidx_pred])
      have hvn : V[(idx (k - 1) + 1) % n]'(Nat.mod_lt _ hn_pos) = v_curr k :=
        hGetEq (hidx_lt k) (by rw [← hidx_succ, show k - 1 + 1 = k by ring])
      rw [hvc, hvn]
      have hcoef : s - ((k - 1 : ℤ) : ℝ) = u_fn k θ + 1 := by dsimp [u_fn, s]; push_cast; ring
      rw [hcoef]
      module
    · 
      rw [hm_eq]
      dsimp [scrBody, localCorner, d_in, d_out, u_fn, s]
      rw [hGetEq (hidx_lt k) (hidx_mod k)]
    · 
      rw [hm_eq] at hm_le_s ⊢
      have hs_half : (k : ℝ) + 1 / 2 ≤ s := by push_cast at hm_le_s; linarith
      have hu_m : s - ((k + 1 : ℤ) : ℝ) ≤ -ε := by push_cast; dsimp [s]; linarith
      have hu_k : ε ≤ u_fn k θ := by dsimp [u_fn]; dsimp [s] at hs_half; linarith
      dsimp [scrBody, localCorner, d_in, d_out]
      rw [hSA_le hu_m, hSA_ge hu_k]
      have hvc : V[idx (k + 1) % n]'(Nat.mod_lt _ hn_pos) = v_next k :=
        hGetEq (Nat.mod_lt _ hn_pos) (by rw [hidx_mod, hidx_succ])
      have hvp : V[(idx (k + 1) + n - 1) % n]'(Nat.mod_lt _ hn_pos) = v_curr k :=
        hGetEq (hidx_lt k) (by rw [hidx_pred, show k + 1 - 1 = k by ring])
      rw [hvc, hvp]
      have hcoef : s - ((k + 1 : ℤ) : ℝ) = u_fn k θ - 1 := by dsimp [u_fn, s]; push_cast; ring
      rw [hcoef]
      module

  have hLocalSmooth : ∀ k : ℤ, ContDiff ℝ (⊤ : ℕ∞) (localCorner k) := by
    intro k
    have hu_sm : ContDiff ℝ (⊤ : ℕ∞) (u_fn k) := by dsimp [u_fn]; fun_prop
    have hsa_sm : ContDiff ℝ (⊤ : ℕ∞) (fun θ => smoothAbs ε (u_fn k θ) / 2) :=
      (hSA_smooth.comp hu_sm).div_const 2
    have hu2_sm : ContDiff ℝ (⊤ : ℕ∞) (fun θ => u_fn k θ / 2) := hu_sm.div_const 2
    exact (contDiff_const.add (hu2_sm.smul contDiff_const)).add (hsa_sm.smul contDiff_const)

  have hγ_smooth : ContDiff ℝ (⊤ : ℕ∞) γ := by
    rw [contDiff_iff_contDiffAt]
    intro θ₀
    let k : ℤ := Int.floor (N * θ₀ / (2 * Real.pi) + 1 / 2)
    have hk_lo : (k : ℝ) - 1 / 2 ≤ N * θ₀ / (2 * Real.pi) := by
      have := Int.floor_le (N * θ₀ / (2 * Real.pi) + 1 / 2); linarith
    have hk_hi : N * θ₀ / (2 * Real.pi) < (k : ℝ) + 1 / 2 := by
      have := Int.lt_floor_add_one (N * θ₀ / (2 * Real.pi) + 1 / 2); linarith
    let U : Set ℝ := {θ : ℝ | (k : ℝ) - 1 + ε < N * θ / (2 * Real.pi)} ∩
                     {θ : ℝ | N * θ / (2 * Real.pi) < (k : ℝ) + 1 - ε}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const)
    have hθ₀_mem : θ₀ ∈ U :=
      ⟨by change (k : ℝ) - 1 + ε < N * θ₀ / (2 * Real.pi); linarith,
       by change N * θ₀ / (2 * Real.pi) < (k : ℝ) + 1 - ε; linarith⟩
    have hev : γ =ᶠ[nhds θ₀] localCorner k :=
      Filter.eventuallyEq_of_mem (hU_open.mem_nhds hθ₀_mem)
        (fun θ hθ => hWideAgree k θ (le_of_lt hθ.1) (le_of_lt hθ.2))
    exact ((hLocalSmooth k).contDiffAt).congr_of_eventuallyEq hev

  have hγ_per_mul : ∀ (θ : ℝ) (q : ℤ), γ (θ + (q : ℝ) * (2 * Real.pi)) = γ θ := by
    intro θ q
    dsimp [γ]
    unfold smoothCornerRound
    rw [dif_neg hn0, dif_neg hn0]
    let scrBody : ℝ → ℕ → R3 := fun u id0 =>
      let vp := V[(id0 + n - 1) % n]'(Nat.mod_lt _ hn_pos)
      let vc := V[id0 % n]'(Nat.mod_lt _ hn_pos)
      let vn := V[(id0 + 1) % n]'(Nat.mod_lt _ hn_pos)
      vc + (u / 2) • ((vc - vp) + (vn - vc)) + (smoothAbs ε u / 2) • ((vn - vc) - (vc - vp))
    let s : ℝ := N * θ / (2 * Real.pi)
    let s' : ℝ := N * (θ + (q : ℝ) * (2 * Real.pi)) / (2 * Real.pi)
    have hs' : s' = s + ((q * (n : ℤ) : ℤ) : ℝ) := by
      dsimp [s, s', N]; field_simp; push_cast; ring
    have hk' : Int.floor (s' + 1 / 2) = Int.floor (s + 1 / 2) + q * (n : ℤ) := by
      rw [hs', show s + ((q * (n : ℤ) : ℤ) : ℝ) + 1 / 2 = (s + 1 / 2) + ((q * (n : ℤ) : ℤ) : ℝ) by ring,
        Int.floor_add_intCast]
    have hu' : s' - (Int.floor (s' + 1 / 2) : ℝ) = s - (Int.floor (s + 1 / 2) : ℝ) := by
      rw [hk', hs']; push_cast; ring
    change scrBody (s' - (Int.floor (s' + 1 / 2) : ℝ)) (idx (Int.floor (s' + 1 / 2))) =
      scrBody (s - (Int.floor (s + 1 / 2) : ℝ)) (idx (Int.floor (s + 1 / 2)))
    rw [hu', hk', hidx_add_mul]

  have hγ_per : ∀ θ : ℝ, γ (θ + 2 * Real.pi) = γ θ := by
    intro θ
    simpa using hγ_per_mul θ 1

  have hCellSeg : ∀ (m : ℤ) (θ : ℝ),
      (m : ℝ) + ε ≤ N * θ / (2 * Real.pi) →
      N * θ / (2 * Real.pi) ≤ (m : ℝ) + 1 - ε →
      γ θ = plCurve V (N * θ / (2 * Real.pi)) := by
    intro m θ hlo hhi
    rw [hWideAgree m θ (by linarith) hhi]
    dsimp [localCorner, d_in, d_out, v_curr, v_next, u_fn]
    have hu_ge : ε ≤ N * θ / (2 * Real.pi) - (m : ℝ) := by linarith
    rw [hSA_ge hu_ge]
    let α : ℝ := N * θ / (2 * Real.pi) - (m : ℝ)
    have hs_eq : N * θ / (2 * Real.pi) = (m : ℝ) + α := by dsimp [α]; ring
    rw [hs_eq, hPlCell m α (by dsimp [α]; linarith) (by dsimp [α]; linarith)]
    dsimp [α]
    module

  have hCellTrunc : ∀ (m : ℤ) (θ : ℝ),
      (m : ℝ) + ε ≤ N * θ / (2 * Real.pi) →
      N * θ / (2 * Real.pi) ≤ (m : ℝ) + 1 - ε →
      γ θ ∈ truncSeg V ε ⟨idx m, hidx_lt m⟩ := by
    intro m θ hlo hhi
    let j : Fin n := ⟨idx m, hidx_lt m⟩
    let α : ℝ := N * θ / (2 * Real.pi) - (m : ℝ)
    have hγ_val : γ θ = (1 - α) • V[j.val]'j.isLt + α • V[(j.val + 1) % n]'(Nat.mod_lt _ hn_pos) := by
      rw [hCellSeg m θ hlo hhi, show N * θ / (2 * Real.pi) = (m : ℝ) + α by dsimp [α]; ring,
        hPlCell m α (by dsimp [α]; linarith) (by dsimp [α]; linarith)]
    unfold truncSeg
    rw [segment_eq_image]
    let μ : ℝ := (α - ε) / (1 - 2 * ε)
    have hden_pos : 0 < 1 - 2 * ε := by linarith
    refine ⟨μ, ⟨div_nonneg (by dsimp [α]; linarith) (le_of_lt hden_pos),
      (div_le_one hden_pos).mpr (by dsimp [α]; linarith)⟩, ?_⟩
    have hA : plCurve V ((j.val : ℝ) + ε) =
        (1 - ε) • V[j.val]'j.isLt + ε • V[(j.val + 1) % n]'(Nat.mod_lt _ hn_pos) := by
      rw [show (j.val : ℝ) + ε = ((j.val : ℤ) : ℝ) + ε from rfl,
        hPlCell (j.val : ℤ) ε (le_of_lt hε_pos) (by linarith),
        hGetEq j.isLt (hidx_nat j.val j.isLt),
        hGetEq (Nat.mod_lt _ hn_pos) (show (idx (j.val : ℤ) + 1) % n = (j.val + 1) % n by rw [hidx_nat j.val j.isLt])]
    have hB : plCurve V ((j.val : ℝ) + 1 - ε) =
        ε • V[j.val]'j.isLt + (1 - ε) • V[(j.val + 1) % n]'(Nat.mod_lt _ hn_pos) := by
      rw [show (j.val : ℝ) + 1 - ε = ((j.val : ℤ) : ℝ) + (1 - ε) by push_cast; ring,
        hPlCell (j.val : ℤ) (1 - ε) (by linarith) (by linarith),
        hGetEq j.isLt (hidx_nat j.val j.isLt),
        hGetEq (Nat.mod_lt _ hn_pos) (show (idx (j.val : ℤ) + 1) % n = (j.val + 1) % n by rw [hidx_nat j.val j.isLt])]
      module
    rw [hA, hB, hγ_val]
    have hμ_mul : μ * (1 - 2 * ε) = α - ε := div_mul_cancel₀ _ (ne_of_gt hden_pos)
    have hc1 : (1 - μ) * (1 - ε) + μ * ε = 1 - α := by linear_combination -hμ_mul
    have hc2 : (1 - μ) * ε + μ * (1 - ε) = α := by linear_combination hμ_mul
    calc (1 - μ) • ((1 - ε) • V[j.val]'j.isLt + ε • V[(j.val + 1) % n]'(Nat.mod_lt _ hn_pos)) +
          μ • (ε • V[j.val]'j.isLt + (1 - ε) • V[(j.val + 1) % n]'(Nat.mod_lt _ hn_pos))
      _ = ((1 - μ) * (1 - ε) + μ * ε) • V[j.val]'j.isLt +
          ((1 - μ) * ε + μ * (1 - ε)) • V[(j.val + 1) % n]'(Nat.mod_lt _ hn_pos) := by module
      _ = (1 - α) • V[j.val]'j.isLt + α • V[(j.val + 1) % n]'(Nat.mod_lt _ hn_pos) := by
          rw [hc1, hc2]

  have hCellTri : ∀ (k : ℤ) (θ : ℝ),
      (k : ℝ) - ε ≤ N * θ / (2 * Real.pi) →
      N * θ / (2 * Real.pi) ≤ (k : ℝ) + ε →
      γ θ ∈ cornerTri V ε ⟨idx k, hidx_lt k⟩ := by
    intro k θ hlo hhi
    rw [hWideAgree k θ (by linarith) (by linarith)]
    let ik : Fin n := ⟨idx k, hidx_lt k⟩
    let u : ℝ := u_fn k θ
    have hu_abs : |u| ≤ ε := abs_le.mpr ⟨by dsimp [u, u_fn]; linarith, by dsimp [u, u_fn]; linarith⟩
    obtain ⟨ha_lo, ha_hi⟩ := hSA_bounds hu_abs
    let a : ℝ := smoothAbs ε u
    have hu_le_a : -a ≤ u ∧ u ≤ a := abs_le.mp ha_lo
    let w : Fin 3 → ℝ := ![((a - u) / (2 * ε)), (1 - a / ε), ((a + u) / (2 * ε))]
    let P_minus : R3 := plCurve V ((ik.val : ℝ) - ε)
    let P_zero : R3 := V[ik.val]'ik.isLt
    let P_plus : R3 := plCurve V ((ik.val : ℝ) + ε)
    let z : Fin 3 → R3 := ![P_minus, P_zero, P_plus]
    unfold cornerTri
    refine mem_convexHull_of_exists_fintype w z ?_ ?_ ?_ ?_
    · intro i
      fin_cases i <;> dsimp [w]
      · exact div_nonneg (by linarith) (by positivity)
      · have : a / ε ≤ 1 := (div_le_one hε_pos).mpr ha_hi
        linarith
      · exact div_nonneg (by linarith) (by positivity)
    · rw [Fin.sum_univ_three]
      dsimp [w]
      field_simp [ne_of_gt hε_pos]
      ring
    · intro i
      fin_cases i <;> simp [z, P_minus, P_zero, P_plus, ik]
    · rw [Fin.sum_univ_three]
      dsimp [w, z, P_minus, P_zero, P_plus, localCorner, d_in, d_out, v_curr, v_prev, v_next, ik]
      rw [hPlCornerMinus ⟨idx k, hidx_lt k⟩, hPlCornerPlus ⟨idx k, hidx_lt k⟩]
      dsimp [a, u]
      have hc1 : (smoothAbs ε (u_fn k θ) - u_fn k θ) / (2 * ε) * ε =
          (smoothAbs ε (u_fn k θ) - u_fn k θ) / 2 := by field_simp [ne_of_gt hε_pos]
      have hc2 : (smoothAbs ε (u_fn k θ) + u_fn k θ) / (2 * ε) * ε =
          (smoothAbs ε (u_fn k θ) + u_fn k θ) / 2 := by field_simp [ne_of_gt hε_pos]
      have h1m : 1 - smoothAbs ε (u_fn k θ) / ε =
          1 - (smoothAbs ε (u_fn k θ) - u_fn k θ) / (2 * ε) -
            (smoothAbs ε (u_fn k θ) + u_fn k θ) / (2 * ε) := by
        field_simp [ne_of_gt hε_pos]; ring
      rw [h1m]
      calc ((smoothAbs ε (u_fn k θ) - u_fn k θ) / (2 * ε)) •
            (V[idx k]'(hidx_lt k) - ε • (V[idx k]'(hidx_lt k) - V[(idx k + n - 1) % n]'(Nat.mod_lt _ hn_pos))) +
          (1 - (smoothAbs ε (u_fn k θ) - u_fn k θ) / (2 * ε) -
            (smoothAbs ε (u_fn k θ) + u_fn k θ) / (2 * ε)) • V[idx k]'(hidx_lt k) +
          ((smoothAbs ε (u_fn k θ) + u_fn k θ) / (2 * ε)) •
            (V[idx k]'(hidx_lt k) + ε • (V[(idx k + 1) % n]'(Nat.mod_lt _ hn_pos) - V[idx k]'(hidx_lt k)))
        _ = V[idx k]'(hidx_lt k) -
            ((smoothAbs ε (u_fn k θ) - u_fn k θ) / (2 * ε) * ε) •
              (V[idx k]'(hidx_lt k) - V[(idx k + n - 1) % n]'(Nat.mod_lt _ hn_pos)) +
            ((smoothAbs ε (u_fn k θ) + u_fn k θ) / (2 * ε) * ε) •
              (V[(idx k + 1) % n]'(Nat.mod_lt _ hn_pos) - V[idx k]'(hidx_lt k)) := by module
        _ = _ := by rw [hc1, hc2]; module

  have hCellDeriv : ∀ (m : ℤ) (s₀ : ℝ),
      (m : ℝ) + ε < s₀ → s₀ < (m : ℝ) + 1 - ε →
      deriv (projXY ∘ γ) ((2 * Real.pi / N) * s₀) =
        (N / (2 * Real.pi)) • deriv (projXY ∘ plCurve V) s₀ := by
    intro m s₀ hlo hhi
    let a_xy : ℝ × ℝ := projXY (V[idx m]'(hidx_lt m))
    let d_xy : ℝ × ℝ := projXY (V[(idx m + 1) % n]'(Nat.mod_lt _ hn_pos)) - a_xy
    let g₁ : ℝ → ℝ × ℝ := fun s => a_xy + (s - (m : ℝ)) • d_xy
    have hg₁_deriv : HasDerivAt g₁ d_xy s₀ := by
      have hsub : HasDerivAt (fun s : ℝ => s - (m : ℝ)) 1 s₀ := (hasDerivAt_id s₀).sub_const (m : ℝ)
      have hsm := hsub.smul_const d_xy
      rw [one_smul] at hsm
      simpa [g₁] using hsm.const_add a_xy
    have hpl_ev : (projXY ∘ plCurve V) =ᶠ[nhds s₀] g₁ := by
      have hI_open : IsOpen (Set.Ioo (m : ℝ) ((m : ℝ) + 1)) := isOpen_Ioo
      have hs₀_mem : s₀ ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1) := ⟨by linarith, by linarith⟩
      refine Filter.eventuallyEq_of_mem (hI_open.mem_nhds hs₀_mem) (fun s hs => ?_)
      change projXY (plCurve V s) = a_xy + (s - (m : ℝ)) • d_xy
      rw [show s = (m : ℝ) + (s - (m : ℝ)) by ring,
        hPlCell m (s - (m : ℝ)) (by linarith [hs.1]) (by linarith [hs.2]),
        hprojXY_add, hprojXY_smul, hprojXY_smul]
      dsimp [a_xy, d_xy]
      have : (m : ℝ) + (s - (m : ℝ)) - (m : ℝ) = s - (m : ℝ) := by ring
      rw [this]
      module
    have hderiv_pl : deriv (projXY ∘ plCurve V) s₀ = d_xy :=
      (hg₁_deriv.congr_of_eventuallyEq hpl_ev).deriv

    let θ₀ : ℝ := (2 * Real.pi / N) * s₀
    have hs₀_back : N * θ₀ / (2 * Real.pi) = s₀ := by
      dsimp [θ₀]; field_simp [hN_ne, h2pi_ne]
    let g₂ : ℝ → ℝ × ℝ := fun θ => a_xy + (N * θ / (2 * Real.pi) - (m : ℝ)) • d_xy
    have hg₂_deriv : HasDerivAt g₂ ((N / (2 * Real.pi)) • d_xy) θ₀ := by
      have hlin_eq : (fun θ : ℝ => N * θ / (2 * Real.pi) - (m : ℝ)) =
          (fun θ : ℝ => θ * (N / (2 * Real.pi)) - (m : ℝ)) := by funext θ; ring
      have hlin : HasDerivAt (fun θ : ℝ => N * θ / (2 * Real.pi) - (m : ℝ))
          (N / (2 * Real.pi)) θ₀ := by
        rw [hlin_eq]
        simpa using ((hasDerivAt_id θ₀).mul_const (N / (2 * Real.pi))).sub_const (m : ℝ)
      simpa [g₂] using (hlin.smul_const d_xy).const_add a_xy
    have hγ_ev : (projXY ∘ γ) =ᶠ[nhds θ₀] g₂ := by
      let U₂ : Set ℝ := {θ : ℝ | (m : ℝ) + ε < N * θ / (2 * Real.pi)} ∩
                        {θ : ℝ | N * θ / (2 * Real.pi) < (m : ℝ) + 1 - ε}
      have hU₂_open : IsOpen U₂ :=
        (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const)
      have hθ₀_mem : θ₀ ∈ U₂ := by
        change (m : ℝ) + ε < N * θ₀ / (2 * Real.pi) ∧ N * θ₀ / (2 * Real.pi) < (m : ℝ) + 1 - ε
        rw [hs₀_back]; exact ⟨hlo, hhi⟩
      refine Filter.eventuallyEq_of_mem (hU₂_open.mem_nhds hθ₀_mem) (fun θ hθ => ?_)
      have hθ1 : (m : ℝ) + ε < N * θ / (2 * Real.pi) := hθ.1
      have hθ2 : N * θ / (2 * Real.pi) < (m : ℝ) + 1 - ε := hθ.2
      change projXY (γ θ) = g₂ θ
      rw [hCellSeg m θ (le_of_lt hθ1) (le_of_lt hθ2)]
      let α : ℝ := N * θ / (2 * Real.pi) - (m : ℝ)
      rw [show N * θ / (2 * Real.pi) = (m : ℝ) + α by dsimp [α]; ring,
        hPlCell m α (by dsimp [α]; linarith) (by dsimp [α]; linarith),
        hprojXY_add, hprojXY_smul, hprojXY_smul]
      dsimp [g₂, a_xy, d_xy, α]
      module
    rw [(hg₂_deriv.congr_of_eventuallyEq hγ_ev).deriv, hderiv_pl]

  
  
  
  have hLocalStrictMono : ∀ k : ℤ, ∃ b₁ b₂ : ℝ,
      ∀ θ : ℝ, ∃ vel : ℝ × ℝ,
        HasDerivAt (projXY ∘ localCorner k) vel θ ∧
        0 < b₁ * vel.1 + b₂ * vel.2 := by
    intro k
    let u_xy : ℝ × ℝ := projXY (d_in k)
    let v_xy : ℝ × ℝ := projXY (d_out k)
    have hv_ne : v_xy ≠ (0, 0) := by
      intro hv0
      have hne := hEdge2D ⟨idx k, hidx_lt k⟩
      dsimp [v_xy, d_out, v_next, v_curr] at hv0
      rw [hprojXY_sub] at hv0
      change projXY _ - projXY _ = 0 at hv0
      rw [sub_eq_zero] at hv0
      exact hne hv0
    have hu_ne : u_xy ≠ (0, 0) := by
      intro hu0
      let kp : Fin n := ⟨idx (k - 1), hidx_lt (k - 1)⟩
      have hne := hEdge2D kp
      have hkp_next : (kp.val + 1) % n = idx k := by
        dsimp [kp]; rw [← hidx_succ (k - 1), show k - 1 + 1 = k by ring]
      have hkp_curr : kp.val = (idx k + n - 1) % n := (hidx_pred k).symm
      dsimp [u_xy, d_in, v_curr, v_prev] at hu0
      rw [hprojXY_sub] at hu0
      change projXY _ - projXY _ = 0 at hu0
      rw [sub_eq_zero] at hu0
      rw [hGetEq (hidx_lt k) hkp_next,
        hGetEq (Nat.mod_lt _ hn_pos) hkp_curr] at hne
      exact hne hu0

    have hNoBacktrack : ∀ c : ℝ, 0 < c → v_xy ≠ (-c) • u_xy := by
      intro c hc hanti
      rcases le_or_gt c 1 with hc1 | hc1
      · let t : ℝ := (k : ℝ) - c
        have ht_eq : t = ((k - 1 : ℤ) : ℝ) + (1 - c) := by dsimp [t]; push_cast; ring
        have hpl_t : projXY (plCurve V t) = projXY (v_next k) := by
          rw [ht_eq, hPlCell (k - 1) (1 - c) (by linarith) (by linarith),
            hGetEq (Nat.mod_lt _ hn_pos) (hidx_pred k).symm,
            hGetEq (hidx_lt k) (show (idx (k - 1) + 1) % n = idx k by rw [← hidx_succ (k - 1), show k - 1 + 1 = k by ring]),
            hprojXY_add, hprojXY_smul, hprojXY_smul]
          have h1 : (1 - (1 - c)) • projXY (v_prev k) + (1 - c) • projXY (v_curr k) =
              projXY (v_curr k) + (-c) • u_xy := by
            dsimp [u_xy, d_in]; rw [hprojXY_sub]; module
          rw [h1, ← hanti]
          dsimp [v_xy, d_out]; rw [hprojXY_sub]; module
        have hpl_k1 : projXY (plCurve V ((k + 1 : ℤ) : ℝ)) = projXY (v_next k) := by
          have h0 := hPlCell (k + 1) 0 le_rfl zero_le_one
          simp only [add_zero, sub_zero, one_smul, zero_smul] at h0
          rw [h0, hGetEq (Nat.mod_lt _ hn_pos) (hidx_succ k)]
        obtain ⟨m, hm⟩ := hVertInj2D (k + 1) t (by rw [hpl_k1, hpl_t])
        have hm_eq : 1 + c = (m : ℝ) * N := by dsimp [t] at hm; push_cast at hm; linarith
        rcases le_or_gt m 0 with hm0 | hm1
        · have hmR : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
          nlinarith
        · have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
          nlinarith
      · let c' : ℝ := 1 / c
        have hc'_pos : 0 < c' := div_pos zero_lt_one (by linarith)
        have hc'_lt1 : c' < 1 := (div_lt_one (by linarith)).mpr hc1
        let t : ℝ := (k : ℝ) + c'
        have hpl_t : projXY (plCurve V t) = projXY (v_prev k) := by
          rw [hPlCell k c' (le_of_lt hc'_pos) (le_of_lt hc'_lt1),
            hprojXY_add, hprojXY_smul, hprojXY_smul]
          have h1 : (1 - c') • projXY (v_curr k) + c' • projXY (v_next k) =
              projXY (v_curr k) + c' • v_xy := by
            dsimp [v_xy, d_out]; rw [hprojXY_sub]; module
          rw [h1, hanti, smul_smul]
          have hmul : c' * (-c) = -1 := by dsimp [c']; field_simp [ne_of_gt hc]
          rw [hmul]
          dsimp [u_xy, d_in]; rw [hprojXY_sub]; module
        have hpl_km1 : projXY (plCurve V ((k - 1 : ℤ) : ℝ)) = projXY (v_prev k) := by
          have h0 := hPlCell (k - 1) 0 le_rfl zero_le_one
          simp only [add_zero, sub_zero, one_smul, zero_smul] at h0
          rw [h0, hGetEq (Nat.mod_lt _ hn_pos) (hidx_pred k).symm]
        obtain ⟨m, hm⟩ := hVertInj2D (k - 1) t (by rw [hpl_km1, hpl_t])
        have hm_eq : 1 + c' = ((-m : ℤ) : ℝ) * N := by dsimp [t] at hm; push_cast at hm ⊢; linarith
        rcases le_or_gt (-m) 0 with hm0 | hm1
        · have hmR : ((-m : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hm0
          nlinarith
        · have hmR : (1 : ℝ) ≤ ((-m : ℤ) : ℝ) := by exact_mod_cast (show 1 ≤ -m by omega)
          nlinarith

    let u₁ : ℝ := u_xy.1
    let u₂ : ℝ := u_xy.2
    let v₁ : ℝ := v_xy.1
    let v₂ : ℝ := v_xy.2
    let Δ : ℝ := u₁ * v₂ - u₂ * v₁
    have hb_exists : ∃ b₁ b₂ : ℝ, 0 < b₁ * u₁ + b₂ * u₂ ∧ 0 < b₁ * v₁ + b₂ * v₂ := by
      rcases lt_trichotomy Δ 0 with hΔ_neg | hΔ_zero | hΔ_pos
      · refine ⟨u₂ - v₂, v₁ - u₁, ?_, ?_⟩
        · have : (u₂ - v₂) * u₁ + (v₁ - u₁) * u₂ = -Δ := by dsimp [Δ]; ring
          linarith
        · have : (u₂ - v₂) * v₁ + (v₁ - u₁) * v₂ = -Δ := by dsimp [Δ]; ring
          linarith
      · refine ⟨u₁, u₂, ?_, ?_⟩
        · have hnot0 : ¬ (u₁ = 0 ∧ u₂ = 0) := by
            rintro ⟨h1, h2⟩; exact hu_ne (Prod.ext h1 h2)
          rcases not_and_or.mp hnot0 with h1 | h2
          · have : 0 < u₁ ^ 2 := sq_pos_of_ne_zero h1; nlinarith [sq_nonneg u₂]
          · have : 0 < u₂ ^ 2 := sq_pos_of_ne_zero h2; nlinarith [sq_nonneg u₁]
        · have hu_sq_pos : 0 < u₁ ^ 2 + u₂ ^ 2 := by
            have hnot0 : ¬ (u₁ = 0 ∧ u₂ = 0) := by rintro ⟨h1, h2⟩; exact hu_ne (Prod.ext h1 h2)
            rcases not_and_or.mp hnot0 with h1 | h2
            · have : 0 < u₁ ^ 2 := sq_pos_of_ne_zero h1; nlinarith [sq_nonneg u₂]
            · have : 0 < u₂ ^ 2 := sq_pos_of_ne_zero h2; nlinarith [sq_nonneg u₁]
          have hv_sq_pos : 0 < v₁ ^ 2 + v₂ ^ 2 := by
            have hnot0 : ¬ (v₁ = 0 ∧ v₂ = 0) := by rintro ⟨h1, h2⟩; exact hv_ne (Prod.ext h1 h2)
            rcases not_and_or.mp hnot0 with h1 | h2
            · have : 0 < v₁ ^ 2 := sq_pos_of_ne_zero h1; nlinarith [sq_nonneg v₂]
            · have : 0 < v₂ ^ 2 := sq_pos_of_ne_zero h2; nlinarith [sq_nonneg v₁]
          have hlag : (u₁ * v₁ + u₂ * v₂) ^ 2 = (u₁ ^ 2 + u₂ ^ 2) * (v₁ ^ 2 + v₂ ^ 2) - Δ ^ 2 := by
            dsimp [Δ]; ring
          rw [hΔ_zero] at hlag
          have hdot_sq_pos : 0 < (u₁ * v₁ + u₂ * v₂) ^ 2 := by nlinarith [mul_pos hu_sq_pos hv_sq_pos]
          by_contra hle
          push_neg at hle
          have hdot_neg : u₁ * v₁ + u₂ * v₂ < 0 := by
            rcases lt_or_eq_of_le hle with hlt | heq
            · exact hlt
            · rw [heq] at hdot_sq_pos; norm_num at hdot_sq_pos
          let c : ℝ := -(u₁ * v₁ + u₂ * v₂) / (u₁ ^ 2 + u₂ ^ 2)
          have hc_pos : 0 < c := div_pos (by linarith) hu_sq_pos
          have hv1 : v₁ = -c * u₁ := by
            have h1 : (u₁ ^ 2 + u₂ ^ 2) * (v₁ + c * u₁) = -u₂ * Δ := by
              dsimp [c, Δ]; field_simp [ne_of_gt hu_sq_pos]; ring
            rw [hΔ_zero, mul_zero] at h1
            have h2 := (mul_eq_zero.mp h1).resolve_left (ne_of_gt hu_sq_pos)
            linarith
          have hv2 : v₂ = -c * u₂ := by
            have h1 : (u₁ ^ 2 + u₂ ^ 2) * (v₂ + c * u₂) = u₁ * Δ := by
              dsimp [c, Δ]; field_simp [ne_of_gt hu_sq_pos]; ring
            rw [hΔ_zero, mul_zero] at h1
            have h2 := (mul_eq_zero.mp h1).resolve_left (ne_of_gt hu_sq_pos)
            linarith
          exact hNoBacktrack c hc_pos (Prod.ext hv1 hv2)
      · refine ⟨v₂ - u₂, u₁ - v₁, ?_, ?_⟩
        · have : (v₂ - u₂) * u₁ + (u₁ - v₁) * u₂ = Δ := by dsimp [Δ]; ring
          linarith
        · have : (v₂ - u₂) * v₁ + (u₁ - v₁) * v₂ = Δ := by dsimp [Δ]; ring
          linarith

    obtain ⟨b₁, b₂, hbu, hbv⟩ := hb_exists
    refine ⟨b₁, b₂, fun θ => ?_⟩
    have hloc_eq : (projXY ∘ localCorner k) = fun t =>
        projXY (v_curr k) + (u_fn k t / 2) • (u_xy + v_xy) +
          (smoothAbs ε (u_fn k t) / 2) • (v_xy - u_xy) := by
      funext t
      change projXY (localCorner k t) = _
      dsimp only [localCorner]
      rw [hprojXY_add, hprojXY_add, hprojXY_smul, hprojXY_smul,
        show projXY (d_in k + d_out k) = u_xy + v_xy from hprojXY_add _ _,
        show projXY (d_out k - d_in k) = v_xy - u_xy from hprojXY_sub _ _]
    have hu_d : HasDerivAt (u_fn k) (N / (2 * Real.pi)) θ := by
      have h1 : u_fn k = fun t => t * (N / (2 * Real.pi)) - (k : ℝ) := by
        funext t; dsimp [u_fn]; ring
      rw [h1]
      simpa using ((hasDerivAt_id θ).mul_const (N / (2 * Real.pi))).sub_const (k : ℝ)
    have h1_d := ((hu_d.div_const 2).smul_const (u_xy + v_xy)).const_add (projXY (v_curr k))
    have h2_d := (((hSA_deriv (u_fn k θ)).comp θ hu_d).div_const 2).smul_const (v_xy - u_xy)
    let lam : ℝ := (1 + f_step (u_fn k θ / ε)) / 2
    have hlam0 : 0 ≤ lam := by dsimp [lam]; linarith [(hf_bounds (u_fn k θ / ε)).1]
    have hlam1 : lam ≤ 1 := by dsimp [lam]; linarith [(hf_bounds (u_fn k θ / ε)).2]
    let vel : ℝ × ℝ := (N / (2 * Real.pi)) • ((1 - lam) • u_xy + lam • v_xy)
    have hvel_eq : ((N / (2 * Real.pi)) / 2) • (u_xy + v_xy) +
        ((f_step (u_fn k θ / ε) * (N / (2 * Real.pi))) / 2) • (v_xy - u_xy) = vel := by
      ext <;> dsimp [vel, lam] <;> ring
    have hfull_d : HasDerivAt (projXY ∘ localCorner k) vel θ := by
      rw [hloc_eq, ← hvel_eq]
      exact h1_d.add h2_d
    refine ⟨vel, hfull_d, ?_⟩
    have hdot_vel : b₁ * vel.1 + b₂ * vel.2 =
        (N / (2 * Real.pi)) * ((1 - lam) * (b₁ * u₁ + b₂ * u₂) + lam * (b₁ * v₁ + b₂ * v₂)) := by
      dsimp [vel, u₁, u₂, v₁, v₂]; ring
    rw [hdot_vel]
    refine mul_pos hScale_pos ?_
    rcases le_or_gt lam (1 / 2) with hhalf | hhalf
    · have ht1 : 0 < (1 - lam) * (b₁ * u₁ + b₂ * u₂) := mul_pos (by linarith) hbu
      have ht2 : 0 ≤ lam * (b₁ * v₁ + b₂ * v₂) := mul_nonneg hlam0 (le_of_lt hbv)
      linarith
    · have ht1 : 0 ≤ (1 - lam) * (b₁ * u₁ + b₂ * u₂) := mul_nonneg (by linarith) (le_of_lt hbu)
      have ht2 : 0 < lam * (b₁ * v₁ + b₂ * v₂) := mul_pos (by linarith) hbv
      linarith

  have hImm2D : ∀ θ₀ : ℝ, deriv (projXY ∘ γ) θ₀ ≠ 0 := by
    intro θ₀
    let k : ℤ := Int.floor (N * θ₀ / (2 * Real.pi) + 1 / 2)
    have hk_lo : (k : ℝ) - 1 / 2 ≤ N * θ₀ / (2 * Real.pi) := by
      have := Int.floor_le (N * θ₀ / (2 * Real.pi) + 1 / 2); linarith
    have hk_hi : N * θ₀ / (2 * Real.pi) < (k : ℝ) + 1 / 2 := by
      have := Int.lt_floor_add_one (N * θ₀ / (2 * Real.pi) + 1 / 2); linarith
    let U : Set ℝ := {θ : ℝ | (k : ℝ) - 1 + ε < N * θ / (2 * Real.pi)} ∩
                     {θ : ℝ | N * θ / (2 * Real.pi) < (k : ℝ) + 1 - ε}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const)
    have hθ₀_mem : θ₀ ∈ U :=
      ⟨by change (k : ℝ) - 1 + ε < N * θ₀ / (2 * Real.pi); linarith,
       by change N * θ₀ / (2 * Real.pi) < (k : ℝ) + 1 - ε; linarith⟩
    have hev : (projXY ∘ γ) =ᶠ[nhds θ₀] (projXY ∘ localCorner k) :=
      Filter.eventuallyEq_of_mem (hU_open.mem_nhds hθ₀_mem)
        (fun θ hθ => congrArg projXY (hWideAgree k θ (le_of_lt hθ.1) (le_of_lt hθ.2)))
    obtain ⟨b₁, b₂, hb⟩ := hLocalStrictMono k
    obtain ⟨vel, hvel_d, hvel_pos⟩ := hb θ₀
    rw [(hvel_d.congr_of_eventuallyEq hev).deriv]
    intro hzero
    rw [hzero] at hvel_pos
    simp at hvel_pos

  have hWideInj2D : ∀ k : ℤ,
      Set.InjOn (projXY ∘ γ)
        {θ : ℝ | (k : ℝ) - 1 + ε ≤ N * θ / (2 * Real.pi) ∧
                 N * θ / (2 * Real.pi) ≤ (k : ℝ) + 1 - ε} := by
    intro k
    obtain ⟨b₁, b₂, hb⟩ := hLocalStrictMono k
    let L_b : (ℝ × ℝ) →L[ℝ] ℝ :=
      b₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + b₂ • ContinuousLinearMap.snd ℝ ℝ ℝ
    let φ : ℝ → ℝ := fun θ => L_b (projXY (localCorner k θ))
    have hφ_deriv_pos : ∀ θ : ℝ, 0 < deriv φ θ := by
      intro θ
      obtain ⟨vel, hvel_d, hvel_pos⟩ := hb θ
      have hφ_d : HasDerivAt φ (L_b vel) θ := L_b.hasFDerivAt.comp_hasDerivAt θ hvel_d
      have hLb : L_b vel = b₁ * vel.1 + b₂ * vel.2 := by simp [L_b]
      rw [hφ_d.deriv, hLb]
      exact hvel_pos
    have hφ_mono : StrictMono φ := strictMono_of_deriv_pos hφ_deriv_pos
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    change projXY (γ θ₁) = projXY (γ θ₂) at heq
    rw [hWideAgree k θ₁ hθ₁.1 hθ₁.2, hWideAgree k θ₂ hθ₂.1 hθ₂.2] at heq
    exact hφ_mono.injective (congrArg L_b heq)

  
  
  
  have hNotInCorner : ∀ θ₁ θ₂ : ℝ,
      projXY (γ θ₁) = projXY (γ θ₂) →
      (¬ ∃ m : ℤ, θ₁ - θ₂ = (m : ℝ) * (2 * Real.pi)) →
      ∀ k₁ : ℤ, ¬ ((k₁ : ℝ) - ε ≤ N * θ₁ / (2 * Real.pi) ∧
                   N * θ₁ / (2 * Real.pi) ≤ (k₁ : ℝ) + ε) := by
    intro θ₁ θ₂ hxy hNonPer k₁ ⟨hk₁_lo, hk₁_hi⟩
    let idx₁ : Fin n := ⟨idx k₁, hidx_lt k₁⟩
    have htri₁ : γ θ₁ ∈ cornerTri V ε idx₁ := hCellTri k₁ θ₁ hk₁_lo hk₁_hi
    let s₂ : ℝ := N * θ₂ / (2 * Real.pi)
    by_cases hInC₂ : ∃ k₂ : ℤ, (k₂ : ℝ) - ε ≤ s₂ ∧ s₂ ≤ (k₂ : ℝ) + ε
    · rcases hInC₂ with ⟨k₂, hk₂_lo, hk₂_hi⟩
      let idx₂ : Fin n := ⟨idx k₂, hidx_lt k₂⟩
      have htri₂ : γ θ₂ ∈ cornerTri V ε idx₂ := hCellTri k₂ θ₂ hk₂_lo hk₂_hi
      by_cases hidx_eq : idx₁ = idx₂
      · have hmod_eq : k₁ % (n : ℤ) = k₂ % (n : ℤ) := by
          have : idx k₁ = idx k₂ := congrArg Fin.val hidx_eq
          have h1 := hidx_cast k₁
          have h2 := hidx_cast k₂
          omega
        let q : ℤ := k₁ / (n : ℤ) - k₂ / (n : ℤ)
        have hk_diff : k₁ = k₂ + q * (n : ℤ) := by
          have hd1 := Int.mul_ediv_add_emod k₁ (n : ℤ)
          have hd2 := Int.mul_ediv_add_emod k₂ (n : ℤ)
          dsimp [q]; rw [hmod_eq] at hd1; nlinarith
        let θ₂' : ℝ := θ₂ + (q : ℝ) * (2 * Real.pi)
        have hγ₂' : γ θ₂' = γ θ₂ := hγ_per_mul θ₂ q
        have hs₂' : N * θ₂' / (2 * Real.pi) = s₂ + (k₁ : ℝ) - (k₂ : ℝ) := by
          dsimp [θ₂', s₂]; have := congrArg (Int.cast : ℤ → ℝ) hk_diff
          push_cast at this; dsimp [N] at *; field_simp [h2pi_ne]; nlinarith
        have hmem₁ : θ₁ ∈ {θ : ℝ | (k₁ : ℝ) - 1 + ε ≤ N * θ / (2 * Real.pi) ∧
                                    N * θ / (2 * Real.pi) ≤ (k₁ : ℝ) + 1 - ε} :=
          ⟨by linarith, by linarith⟩
        have hmem₂' : θ₂' ∈ {θ : ℝ | (k₁ : ℝ) - 1 + ε ≤ N * θ / (2 * Real.pi) ∧
                                      N * θ / (2 * Real.pi) ≤ (k₁ : ℝ) + 1 - ε} := by
          change (k₁ : ℝ) - 1 + ε ≤ N * θ₂' / (2 * Real.pi) ∧ N * θ₂' / (2 * Real.pi) ≤ (k₁ : ℝ) + 1 - ε
          rw [hs₂']; constructor <;> linarith
        have heq_θ : θ₁ = θ₂' := hWideInj2D k₁ hmem₁ hmem₂' (by change projXY (γ θ₁) = projXY (γ θ₂'); rw [hγ₂', hxy])
        exact hNonPer ⟨q, by dsimp [θ₂'] at heq_θ; linarith⟩
      · exact Set.disjoint_left.mp (hClear2D.1 idx₁ idx₂ hidx_eq)
          ⟨γ θ₁, htri₁, rfl⟩ ⟨γ θ₂, htri₂, hxy.symm⟩
    · push_neg at hInC₂
      let e₂ : ℤ := Int.floor s₂
      have he₂_le : (e₂ : ℝ) ≤ s₂ := Int.floor_le s₂
      have hs₂_lt : s₂ < (e₂ : ℝ) + 1 := Int.lt_floor_add_one s₂
      have hs₂_gt_eps : (e₂ : ℝ) + ε < s₂ := by
        have h1 := hInC₂ e₂ (by linarith)
        exact h1
      have hs₂_lt_eps : s₂ < (e₂ : ℝ) + 1 - ε := by
        by_contra hge
        push_neg at hge
        have h1 := hInC₂ (e₂ + 1) (by push_cast; linarith)
        push_cast at h1
        linarith
      let j₂ : Fin n := ⟨idx e₂, hidx_lt e₂⟩
      have htr₂ : γ θ₂ ∈ truncSeg V ε j₂ := hCellTrunc e₂ θ₂ (le_of_lt hs₂_gt_eps) (le_of_lt hs₂_lt_eps)
      by_cases hj_curr : j₂.val = idx₁.val
      · have hmod_eq : k₁ % (n : ℤ) = e₂ % (n : ℤ) := by
          dsimp [j₂, idx₁] at hj_curr
          have h1 := hidx_cast k₁; have h2 := hidx_cast e₂; omega
        let q : ℤ := k₁ / (n : ℤ) - e₂ / (n : ℤ)
        have hk_diff : k₁ = e₂ + q * (n : ℤ) := by
          have hd1 := Int.mul_ediv_add_emod k₁ (n : ℤ)
          have hd2 := Int.mul_ediv_add_emod e₂ (n : ℤ)
          dsimp [q]; rw [hmod_eq] at hd1; nlinarith
        let θ₂' : ℝ := θ₂ + (q : ℝ) * (2 * Real.pi)
        have hγ₂' : γ θ₂' = γ θ₂ := hγ_per_mul θ₂ q
        have hs₂' : N * θ₂' / (2 * Real.pi) = s₂ + (k₁ : ℝ) - (e₂ : ℝ) := by
          dsimp [θ₂', s₂]; have := congrArg (Int.cast : ℤ → ℝ) hk_diff
          push_cast at this; dsimp [N] at *; field_simp [h2pi_ne]; nlinarith
        have hmem₁ : θ₁ ∈ {θ : ℝ | (k₁ : ℝ) - 1 + ε ≤ N * θ / (2 * Real.pi) ∧
                                    N * θ / (2 * Real.pi) ≤ (k₁ : ℝ) + 1 - ε} :=
          ⟨by linarith, by linarith⟩
        have hmem₂' : θ₂' ∈ {θ : ℝ | (k₁ : ℝ) - 1 + ε ≤ N * θ / (2 * Real.pi) ∧
                                      N * θ / (2 * Real.pi) ≤ (k₁ : ℝ) + 1 - ε} := by
          change (k₁ : ℝ) - 1 + ε ≤ N * θ₂' / (2 * Real.pi) ∧ N * θ₂' / (2 * Real.pi) ≤ (k₁ : ℝ) + 1 - ε
          rw [hs₂']; constructor <;> linarith
        have heq_θ : θ₁ = θ₂' := hWideInj2D k₁ hmem₁ hmem₂' (by change projXY (γ θ₁) = projXY (γ θ₂'); rw [hγ₂', hxy])
        exact hNonPer ⟨q, by dsimp [θ₂'] at heq_θ; linarith⟩
      · by_cases hj_next : (j₂.val + 1) % n = idx₁.val
        · have hmod_eq : k₁ % (n : ℤ) = (e₂ + 1) % (n : ℤ) := by
            dsimp [j₂, idx₁] at hj_next
            rw [← hidx_succ e₂] at hj_next
            have h1 := hidx_cast k₁; have h2 := hidx_cast (e₂ + 1); omega
          let q : ℤ := k₁ / (n : ℤ) - (e₂ + 1) / (n : ℤ)
          have hk_diff : k₁ - 1 = e₂ + q * (n : ℤ) := by
            have hd1 := Int.mul_ediv_add_emod k₁ (n : ℤ)
            have hd2 := Int.mul_ediv_add_emod (e₂ + 1) (n : ℤ)
            dsimp [q]; rw [hmod_eq] at hd1; nlinarith
          let θ₂' : ℝ := θ₂ + (q : ℝ) * (2 * Real.pi)
          have hγ₂' : γ θ₂' = γ θ₂ := hγ_per_mul θ₂ q
          have hs₂' : N * θ₂' / (2 * Real.pi) = s₂ + (k₁ : ℝ) - 1 - (e₂ : ℝ) := by
            dsimp [θ₂', s₂]; have := congrArg (Int.cast : ℤ → ℝ) hk_diff
            push_cast at this; dsimp [N] at *; field_simp [h2pi_ne]; nlinarith
          have hmem₁ : θ₁ ∈ {θ : ℝ | (k₁ : ℝ) - 1 + ε ≤ N * θ / (2 * Real.pi) ∧
                                      N * θ / (2 * Real.pi) ≤ (k₁ : ℝ) + 1 - ε} :=
            ⟨by linarith, by linarith⟩
          have hmem₂' : θ₂' ∈ {θ : ℝ | (k₁ : ℝ) - 1 + ε ≤ N * θ / (2 * Real.pi) ∧
                                        N * θ / (2 * Real.pi) ≤ (k₁ : ℝ) + 1 - ε} := by
            change (k₁ : ℝ) - 1 + ε ≤ N * θ₂' / (2 * Real.pi) ∧ N * θ₂' / (2 * Real.pi) ≤ (k₁ : ℝ) + 1 - ε
            rw [hs₂']; constructor <;> linarith
          have heq_θ : θ₁ = θ₂' := hWideInj2D k₁ hmem₁ hmem₂' (by change projXY (γ θ₁) = projXY (γ θ₂'); rw [hγ₂', hxy])
          exact hNonPer ⟨q, by dsimp [θ₂'] at heq_θ; linarith⟩
        · exact Set.disjoint_left.mp (hClear2D.2 idx₁ j₂ hj_curr hj_next)
            ⟨γ θ₁, htri₁, rfl⟩ ⟨γ θ₂, htr₂, hxy.symm⟩

  have hNoCornerDouble : ∀ θ₁ θ₂ : ℝ,
      projXY (γ θ₁) = projXY (γ θ₂) →
      (¬ ∃ m : ℤ, θ₁ - θ₂ = (m : ℝ) * (2 * Real.pi)) →
      γ θ₁ = plCurve V (N * θ₁ / (2 * Real.pi)) ∧
      γ θ₂ = plCurve V (N * θ₂ / (2 * Real.pi)) := by
    have hOneSide : ∀ t : ℝ,
        (∀ k : ℤ, ¬ ((k : ℝ) - ε ≤ N * t / (2 * Real.pi) ∧ N * t / (2 * Real.pi) ≤ (k : ℝ) + ε)) →
        γ t = plCurve V (N * t / (2 * Real.pi)) := by
      intro t hnot
      let m : ℤ := Int.floor (N * t / (2 * Real.pi))
      have hm_le : (m : ℝ) ≤ N * t / (2 * Real.pi) := Int.floor_le _
      have ht_lt : N * t / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
      have hlo : (m : ℝ) + ε ≤ N * t / (2 * Real.pi) := by
        by_contra hlt; push_neg at hlt
        exact hnot m ⟨by linarith, le_of_lt hlt⟩
      have hhi : N * t / (2 * Real.pi) ≤ (m : ℝ) + 1 - ε := by
        by_contra hgt; push_neg at hgt
        exact hnot (m + 1) ⟨by push_cast; linarith, by push_cast; linarith⟩
      exact hCellSeg m t hlo hhi
    intro θ₁ θ₂ hxy hNonPer
    have hNonPer_symm : ¬ ∃ m : ℤ, θ₂ - θ₁ = (m : ℝ) * (2 * Real.pi) := by
      rintro ⟨m, hm⟩
      exact hNonPer ⟨-m, by push_cast; linarith⟩
    exact ⟨hOneSide θ₁ (hNotInCorner θ₁ θ₂ hxy hNonPer),
           hOneSide θ₂ (hNotInCorner θ₂ θ₁ hxy.symm hNonPer_symm)⟩

  
  have hγ_injOn : Set.InjOn γ (Set.Ico 0 (2 * Real.pi)) := by
    intro θ₁ hθ₁ θ₂ hθ₂ hγ_eq
    by_contra hne
    have hNonPer : ¬ ∃ m : ℤ, θ₁ - θ₂ = (m : ℝ) * (2 * Real.pi) := by
      rintro ⟨m, hm⟩
      rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
      · have hmR : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
        nlinarith [hθ₁.1, hθ₂.2]
      · simp at hm; exact hne (by linarith)
      · have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
        nlinarith [hθ₁.2, hθ₂.1]
    obtain ⟨h1, h2⟩ := hNoCornerDouble θ₁ θ₂ (congrArg projXY hγ_eq) hNonPer
    have hpl_eq : plCurve V (N * θ₁ / (2 * Real.pi)) = plCurve V (N * θ₂ / (2 * Real.pi)) := by
      rw [← h1, ← h2, hγ_eq]
    have hs₁_mem : N * θ₁ / (2 * Real.pi) ∈ Set.Ico (0 : ℝ) N :=
      ⟨div_nonneg (mul_nonneg (le_of_lt hN_pos) hθ₁.1) (le_of_lt h2pi_pos),
       (div_lt_iff₀ h2pi_pos).mpr (mul_lt_mul_of_pos_left hθ₁.2 hN_pos)⟩
    have hs₂_mem : N * θ₂ / (2 * Real.pi) ∈ Set.Ico (0 : ℝ) N :=
      ⟨div_nonneg (mul_nonneg (le_of_lt hN_pos) hθ₂.1) (le_of_lt h2pi_pos),
       (div_lt_iff₀ h2pi_pos).mpr (mul_lt_mul_of_pos_left hθ₂.2 hN_pos)⟩
    have hs_eq := hSimple (N * θ₁ / (2 * Real.pi)) (N * θ₂ / (2 * Real.pi)) hs₁_mem hs₂_mem hpl_eq
    have : θ₁ = θ₂ := by field_simp [hN_ne, h2pi_ne] at hs_eq; linarith
    exact hne this

  have hγ_imm : ∀ t : ℝ, deriv γ t ≠ 0 := by
    intro t ht0
    have hdiff_t : DifferentiableAt ℝ γ t := (hγ_smooth.differentiable (by simp)).differentiableAt
    have hcomp_d : HasDerivAt (projXY_clm ∘ γ) (projXY_clm (deriv γ t)) t :=
      projXY_clm.hasFDerivAt.comp_hasDerivAt t hdiff_t.hasDerivAt
    have h2d : deriv (projXY ∘ γ) t = 0 := by
      rw [← hprojXY_clm_coe, hcomp_d.deriv, ht0, map_zero]
    exact hImm2D t h2d

  let Ktilde : Knot := {
    curve := γ
    smooth := hγ_smooth
    periodic := hγ_per
    injOn := hγ_injOn
    immersion := hγ_imm
  }

  
  let τ_sm : ℤ → ℝ := fun k => (2 * Real.pi / N) * τ k
  have hτ_sm_back : ∀ k : ℤ, N * τ_sm k / (2 * Real.pi) = τ k := by
    intro k; dsimp [τ_sm]; field_simp [hN_ne, h2pi_ne]
  have hτ_sm_mono : StrictMono τ_sm := fun a b hab =>
    mul_lt_mul_of_pos_left (hτ_mono hab) hInvScale_pos
  have hτ_sm_per : ∀ k : ℤ, τ_sm (k + (2 * D.length : ℕ)) = τ_sm k + 2 * Real.pi := by
    intro k
    change (2 * Real.pi / N) * τ (k + (2 * D.length : ℕ)) = (2 * Real.pi / N) * τ k + 2 * Real.pi
    rw [hτ_per]
    change (2 * Real.pi / N) * (τ k + N) = (2 * Real.pi / N) * τ k + 2 * Real.pi
    field_simp [hN_ne]
  have hτ_sm_per_mul : ∀ k m : ℤ,
      τ_sm (k + m * (E_per : ℤ)) = τ_sm k + (m : ℝ) * (2 * Real.pi) := by
    intro k m
    dsimp [τ_sm]
    rw [hτ_per_mul k m]
    field_simp [hN_ne]

  have hProjDir : ProjectsDirectlyTo Ktilde D := by
    refine ⟨hSingle, hImm2D, τ_sm, hτ_sm_mono, hτ_sm_per, ?_, ?_, ?_⟩
    · 
      intro j k θ₁ hθ₁ θ₂ hθ₂ hxy
      by_contra hNot
      obtain ⟨h1, h2⟩ := hNoCornerDouble θ₁ θ₂ hxy hNot
      let s₁ : ℝ := N * θ₁ / (2 * Real.pi)
      let s₂ : ℝ := N * θ₂ / (2 * Real.pi)
      have hs₁ : s₁ ∈ Set.Ioo (τ j) (τ (j + 1)) := by
        constructor
        · rw [← hτ_sm_back j]
          exact (div_lt_div_iff_of_pos_right h2pi_pos).mpr (mul_lt_mul_of_pos_left hθ₁.1 hN_pos)
        · rw [← hτ_sm_back (j + 1)]
          exact (div_lt_div_iff_of_pos_right h2pi_pos).mpr (mul_lt_mul_of_pos_left hθ₁.2 hN_pos)
      have hs₂ : s₂ ∈ Set.Ioo (τ k) (τ (k + 1)) := by
        constructor
        · rw [← hτ_sm_back k]
          exact (div_lt_div_iff_of_pos_right h2pi_pos).mpr (mul_lt_mul_of_pos_left hθ₂.1 hN_pos)
        · rw [← hτ_sm_back (k + 1)]
          exact (div_lt_div_iff_of_pos_right h2pi_pos).mpr (mul_lt_mul_of_pos_left hθ₂.2 hN_pos)
      have hxy_pl : projXY (plCurve V s₁) = projXY (plCurve V s₂) := by
        change projXY (γ θ₁) = projXY (γ θ₂) at hxy
        rw [h1, h2] at hxy
        exact hxy
      obtain ⟨m, hm⟩ := hτ_open_open j k s₁ hs₁ s₂ hs₂ hxy_pl
      refine hNot ⟨m, ?_⟩
      dsimp [s₁, s₂] at hm
      field_simp [h2pi_ne] at hm
      have : N * (θ₁ - θ₂) = N * ((m : ℝ) * (2 * Real.pi)) := by linarith
      exact mul_left_cancel₀ hN_ne this
    · 
      intro j k θ₁ hθ₁ hxy
      by_cases hPer : ∃ m : ℤ, θ₁ - τ_sm k = (m : ℝ) * (2 * Real.pi)
      · rcases hPer with ⟨m, hm⟩
        have hθ₁_eq : θ₁ = τ_sm (k + m * (E_per : ℤ)) := by
          rw [hτ_sm_per_mul]; linarith
        have hlt1 : j < k + m * (E_per : ℤ) :=
          hτ_sm_mono.lt_iff_lt.mp (by rw [← hθ₁_eq]; exact hθ₁.1)
        have hlt2 : k + m * (E_per : ℤ) < j + 1 :=
          hτ_sm_mono.lt_iff_lt.mp (by rw [← hθ₁_eq]; exact hθ₁.2)
        omega
      · obtain ⟨h1, h2⟩ := hNoCornerDouble θ₁ (τ_sm k) hxy hPer
        let s₁ : ℝ := N * θ₁ / (2 * Real.pi)
        have hs₁ : s₁ ∈ Set.Ioo (τ j) (τ (j + 1)) := by
          constructor
          · rw [← hτ_sm_back j]
            exact (div_lt_div_iff_of_pos_right h2pi_pos).mpr (mul_lt_mul_of_pos_left hθ₁.1 hN_pos)
          · rw [← hτ_sm_back (j + 1)]
            exact (div_lt_div_iff_of_pos_right h2pi_pos).mpr (mul_lt_mul_of_pos_left hθ₁.2 hN_pos)
        change projXY (γ θ₁) = projXY (γ (τ_sm k)) at hxy
        rw [h1, h2, hτ_sm_back k] at hxy
        exact hτ_open_cross j k s₁ hs₁ hxy
    · 
      have hEvalCross : ∀ k : ℤ, Ktilde.curve (τ_sm k) = plCurve V (τ k) := by
        intro k
        obtain ⟨hlo, hhi⟩ := hτ_clear k
        have hseg := hCellSeg (Int.floor (τ k)) (τ_sm k)
          (by rw [hτ_sm_back]; exact le_of_lt hlo) (by rw [hτ_sm_back]; exact le_of_lt hhi)
        rw [hτ_sm_back] at hseg
        exact hseg
      have hDerivCross : ∀ k : ℤ,
          deriv (projXY ∘ Ktilde.curve) (τ_sm k) =
            (N / (2 * Real.pi)) • deriv (projXY ∘ plCurve V) (τ k) := by
        intro k
        obtain ⟨hlo, hhi⟩ := hτ_clear k
        exact hCellDeriv (Int.floor (τ k)) (τ k) hlo hhi
      intro r
      have hcr := hτ_cross r
      let c := D[r.val]'r.isLt
      change
        let u := τ_sm (c.1 : ℤ)
        let o := τ_sm (crossingOverIn c : ℤ)
        let vo := deriv (projXY ∘ Ktilde.curve) o
        let vu := deriv (projXY ∘ Ktilde.curve) u
        let det := vo.1 * vu.2 - vo.2 * vu.1
        projXY (Ktilde.curve u) = projXY (Ktilde.curve o) ∧
        projZ (Ktilde.curve u) < projZ (Ktilde.curve o) ∧
        (∀ r' : Fin D.length, r' ≠ r →
          projXY (Ktilde.curve u) ≠ projXY (Ktilde.curve (τ_sm ((D[r'.val]'r'.isLt).1 : ℤ)))) ∧
        (if crossingIsPos c then 0 < det else det < 0)
      dsimp only []
      rw [hEvalCross (c.1 : ℤ), hEvalCross (crossingOverIn c : ℤ),
        hDerivCross (crossingOverIn c : ℤ), hDerivCross (c.1 : ℤ)]
      rcases hcr with ⟨hxy_eq, hz_lt, hdist_cr, hdet_sign⟩
      refine ⟨hxy_eq, hz_lt, ?_, ?_⟩
      · intro r' hr'
        rw [hEvalCross ((D[r'.val]'r'.isLt).1 : ℤ)]
        exact hdist_cr r' hr'
      · let vo_p := deriv (projXY ∘ plCurve V) (τ (crossingOverIn c : ℤ))
        let vu_p := deriv (projXY ∘ plCurve V) (τ (c.1 : ℤ))
        have hdet_scale :
            ((N / (2 * Real.pi)) • vo_p).1 * ((N / (2 * Real.pi)) • vu_p).2 -
            ((N / (2 * Real.pi)) • vo_p).2 * ((N / (2 * Real.pi)) • vu_p).1 =
            (N / (2 * Real.pi)) ^ 2 * (vo_p.1 * vu_p.2 - vo_p.2 * vu_p.1) := by
          dsimp; ring
        rw [hdet_scale]
        have hsq_pos : 0 < (N / (2 * Real.pi)) ^ 2 := sq_pos_of_pos hScale_pos
        split_ifs with hpos
        · rw [if_pos hpos] at hdet_sign
          exact mul_pos hsq_pos hdet_sign
        · rw [if_neg hpos] at hdet_sign
          exact mul_neg_of_pos_of_neg hsq_pos hdet_sign

  exact ⟨ε, Ktilde, hValid, rfl, hProjDir⟩


theorem frame6_blue_simple_and_valid_radius : IsSimplePoly frame6BlueVerts ∧
    ValidRoundingRadius frame6BlueVerts (1 / 4096 : ℝ) :=
by
  have hQlen : frame6BlueQ256.length = 112 := by decide
  have hVlen : frame6BlueVerts.length = 112 := by
    unfold frame6BlueVerts
    rw [List.length_map, hQlen]
  have hVne : frame6BlueVerts.length ≠ 0 := by omega
  have h3le : 3 ≤ frame6BlueVerts.length := by omega
  let qAt : ℕ → ℤ × ℤ × ℤ := fun m => frame6BlueQ256.getD m (0, 0, 0)
  have hVertGet : ∀ (m : ℕ) (hm : m < frame6BlueVerts.length),
      frame6BlueVerts[m]'hm = q256ToR3 (qAt m) := by
    intro m hm
    have hmQ : m < frame6BlueQ256.length := by omega
    have h1 : frame6BlueVerts[m]'hm = q256ToR3 (frame6BlueQ256[m]'hmQ) := by
      simp only [frame6BlueVerts, List.getElem_map]
    rw [h1]
    congr 1
    exact (List.getD_eq_getElem frame6BlueQ256 (0, 0, 0) hmQ).symm
  have hCombCoord : ∀ (a b : ℝ) (u v : R3) (c : Fin 3),
      (a • u + b • v) c = a * u c + b * v c := by
    intro a b u v c
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hQ256c0 : ∀ q : ℤ × ℤ × ℤ, (q256ToR3 q) 0 = (q.1 : ℝ) / 256 := fun _ => rfl
  have hQ256c1 : ∀ q : ℤ × ℤ × ℤ, (q256ToR3 q) 1 = (q.2.1 : ℝ) / 256 := fun _ => rfl
  have hQ256c2 : ∀ q : ℤ × ℤ × ℤ, (q256ToR3 q) 2 = (q.2.2 : ℝ) / 256 := fun _ => rfl
  have hPlAt : ∀ (i : ℕ), i < 112 → ∀ (α : ℝ), 0 ≤ α → α < 1 →
      plCurve frame6BlueVerts ((i : ℝ) + α) =
        (1 - α) • q256ToR3 (qAt i) + α • q256ToR3 (qAt ((i + 1) % 112)) := by
    intro i hi α hα0 hα1
    unfold plCurve
    rw [dif_neg hVne]
    dsimp only
    rw [hVertGet, hVertGet, hVlen]
    have hiR0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have hiR1 : (i : ℝ) ≤ 111 := by exact_mod_cast (by omega : i ≤ 111)
    have hfl1 : Int.floor (((i : ℝ) + α) / (112 : ℕ)) = 0 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hfl1]
    have hs : (i : ℝ) + α - (112 : ℕ) * ((0 : ℤ) : ℝ) = (i : ℝ) + α := by norm_num
    rw [hs]
    have hfl2 : Int.floor ((i : ℝ) + α) = (i : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hfl2, Int.toNat_natCast, add_sub_cancel_left, Nat.mod_eq_of_lt hi]
  have hPlIco : ∀ s ∈ Set.Ico (0 : ℝ) (frame6BlueVerts.length : ℝ),
      ∃ (i : ℕ) (α : ℝ), i < 112 ∧ 0 ≤ α ∧ α < 1 ∧ s = (i : ℝ) + α ∧
        plCurve frame6BlueVerts s =
          (1 - α) • q256ToR3 (qAt i) + α • q256ToR3 (qAt ((i + 1) % 112)) := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hs112 : s < 112 := by
      have := hs.2
      rw [hVlen] at this
      exact_mod_cast this
    let z : ℤ := Int.floor s
    have hz0 : 0 ≤ z := Int.floor_nonneg.mpr hs0
    have hz112 : z < 112 := Int.floor_lt.mpr (by exact_mod_cast hs112)
    let i : ℕ := z.toNat
    have hiz : (i : ℤ) = z := Int.toNat_of_nonneg hz0
    have hi : i < 112 := by omega
    have hiR : (i : ℝ) = (z : ℝ) := by exact_mod_cast hiz
    let α : ℝ := s - (i : ℝ)
    have hα0 : 0 ≤ α := by
      have := Int.floor_le s
      dsimp only [α]
      linarith
    have hα1 : α < 1 := by
      have := Int.lt_floor_add_one s
      dsimp only [α]
      linarith
    have hseq : s = (i : ℝ) + α := by dsimp only [α]; ring
    refine ⟨i, α, hi, hα0, hα1, hseq, ?_⟩
    rw [hseq]
    exact hPlAt i hi α hα0 hα1
  
  let dotZ : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℤ :=
    fun L p => L.1 * p.1 + L.2.1 * p.2.1 + L.2.2 * p.2.2
  let axis6 : List (ℤ × ℤ × ℤ) :=
    [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
  let covecs9 : List (ℤ × ℤ × ℤ) :=
    [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1),
     (1, 1, 4), (-1, -1, -4), (2, 7, 0)]
  let covecs14 : List (ℤ × ℤ × ℤ) :=
    [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1),
     (1, 1, 4), (-1, -1, -4), (2, -1, 1), (-2, 1, -1),
     (2, 7, 0), (-2, -7, 0), (1, -1, 0), (-1, 1, 0)]
  have hLocal : (List.range 112).all (fun k =>
      let A := qAt k
      let B := qAt ((k + 1) % 112)
      let C := qAt ((k + 2) % 112)
      let dx1 := B.1 - A.1
      let dy1 := B.2.1 - A.2.1
      let dx2 := C.1 - B.1
      let dy2 := C.2.1 - B.2.1
      decide (0 < dx1 ^ 2 + dy1 ^ 2 ∧
        (dx1 * dy2 - dy1 * dx2 ≠ 0 ∨ 0 < dx1 * dx2 + dy1 * dy2))) = true := by decide
  let qsNext : List (ℤ × ℤ × ℤ) := frame6BlueQ256.tail ++ [(192, 16, 84)]
  let qsPrev : List (ℤ × ℤ × ℤ) := (192, 12, 84) :: frame6BlueQ256.take 111
  let fEdge : ℕ → ℕ × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) :=
    fun i => (i, qAt i, qAt ((i + 1) % 112))
  let edgesFast : List (ℕ × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
    List.zipWith (fun i pq => (i, pq.1, pq.2)) (List.range 112) (List.zip frame6BlueQ256 qsNext)
  have hEdgesEq : edgesFast = (List.range 112).map fEdge := by decide
  have hNonAdj : edgesFast.all (fun e1 => edgesFast.all (fun e2 =>
      (e1.1 == e2.1) || ((e1.1 + 1) % 112 == e2.1) || ((e2.1 + 1) % 112 == e1.1) ||
        covecs14.any (fun L =>
          let m := max (dotZ L e1.2.1) (dotZ L e1.2.2)
          decide (m < dotZ L e2.2.1) && decide (m < dotZ L e2.2.2)))) = true := by decide
  rw [hEdgesEq] at hNonAdj
  
  have hAdjContra : ∀ (k : ℕ), k < 112 → ∀ (γ δ : ℝ), 0 ≤ γ → γ < 1 → 0 ≤ δ →
      (1 - γ) • q256ToR3 (qAt k) + γ • q256ToR3 (qAt ((k + 1) % 112)) =
        (1 - δ) • q256ToR3 (qAt ((k + 1) % 112)) + δ • q256ToR3 (qAt ((k + 2) % 112)) →
      False := by
    intro k hk γ δ hγ0 hγ1 hδ0 heq
    have hkLoc := (List.all_eq_true.mp hLocal) k (List.mem_range.mpr hk)
    simp only [decide_eq_true_eq] at hkLoc
    have h0 := congr_arg (fun p : R3 => p 0) heq
    have h1 := congr_arg (fun p : R3 => p 1) heq
    simp only [hCombCoord, hQ256c0, hQ256c1] at h0 h1
    let dx1 : ℝ := ((qAt ((k + 1) % 112)).1 : ℝ) - ((qAt k).1 : ℝ)
    let dy1 : ℝ := ((qAt ((k + 1) % 112)).2.1 : ℝ) - ((qAt k).2.1 : ℝ)
    let dx2 : ℝ := ((qAt ((k + 2) % 112)).1 : ℝ) - ((qAt ((k + 1) % 112)).1 : ℝ)
    let dy2 : ℝ := ((qAt ((k + 2) % 112)).2.1 : ℝ) - ((qAt ((k + 1) % 112)).2.1 : ℝ)
    have eqx : (1 - γ) * dx1 + δ * dx2 = 0 := by dsimp only [dx1, dx2]; linarith
    have eqy : (1 - γ) * dy1 + δ * dy2 = 0 := by dsimp only [dy1, dy2]; linarith
    have hLenR : (0 : ℝ) < dx1 ^ 2 + dy1 ^ 2 := by
      dsimp only [dx1, dy1]
      exact_mod_cast hkLoc.1
    rcases hkLoc.2 with hCrossZ | hDotZ
    · have hCrossR : dx1 * dy2 - dy1 * dx2 ≠ 0 := by
        dsimp only [dx1, dy1, dx2, dy2]
        exact_mod_cast hCrossZ
      have hMulZero : (1 - γ) * (dx1 * dy2 - dy1 * dx2) = 0 := by
        calc (1 - γ) * (dx1 * dy2 - dy1 * dx2)
            = ((1 - γ) * dx1 + δ * dx2) * dy2 - ((1 - γ) * dy1 + δ * dy2) * dx2 := by ring
          _ = 0 := by rw [eqx, eqy]; ring
      exact mul_ne_zero (by linarith) hCrossR hMulZero
    · have hDotR : (0 : ℝ) < dx1 * dx2 + dy1 * dy2 := by
        dsimp only [dx1, dy1, dx2, dy2]
        exact_mod_cast hDotZ
      have hSumZero : (1 - γ) * (dx1 ^ 2 + dy1 ^ 2) + δ * (dx1 * dx2 + dy1 * dy2) = 0 := by
        calc (1 - γ) * (dx1 ^ 2 + dy1 ^ 2) + δ * (dx1 * dx2 + dy1 * dy2)
            = dx1 * ((1 - γ) * dx1 + δ * dx2) + dy1 * ((1 - γ) * dy1 + δ * dy2) := by ring
          _ = 0 := by rw [eqx, eqy]; ring
      have hPos1 : 0 < (1 - γ) * (dx1 ^ 2 + dy1 ^ 2) := mul_pos (by linarith) hLenR
      have hNonneg2 : 0 ≤ δ * (dx1 * dx2 + dy1 * dy2) := mul_nonneg hδ0 (le_of_lt hDotR)
      linarith
  
  have hSimpleLe : ∀ (i j : ℕ), i ≤ j → j < 112 →
      ∀ (α β : ℝ), 0 ≤ α → α < 1 → 0 ≤ β → β < 1 →
      (1 - α) • q256ToR3 (qAt i) + α • q256ToR3 (qAt ((i + 1) % 112)) =
        (1 - β) • q256ToR3 (qAt j) + β • q256ToR3 (qAt ((j + 1) % 112)) →
      i = j ∧ α = β := by
    intro i j hij hj α β hα0 hα1 hβ0 hβ1 heq
    have hi : i < 112 := by omega
    by_cases hEqIdx : i = j
    · subst hEqIdx
      refine ⟨rfl, ?_⟩
      have hiLoc := (List.all_eq_true.mp hLocal) i (List.mem_range.mpr hi)
      simp only [decide_eq_true_eq] at hiLoc
      have h0 := congr_arg (fun p : R3 => p 0) heq
      have h1 := congr_arg (fun p : R3 => p 1) heq
      simp only [hCombCoord, hQ256c0, hQ256c1] at h0 h1
      let dx1 : ℝ := ((qAt ((i + 1) % 112)).1 : ℝ) - ((qAt i).1 : ℝ)
      let dy1 : ℝ := ((qAt ((i + 1) % 112)).2.1 : ℝ) - ((qAt i).2.1 : ℝ)
      have eqx : (α - β) * dx1 = 0 := by dsimp only [dx1]; linarith
      have eqy : (α - β) * dy1 = 0 := by dsimp only [dy1]; linarith
      have hLenR : (0 : ℝ) < dx1 ^ 2 + dy1 ^ 2 := by
        dsimp only [dx1, dy1]
        exact_mod_cast hiLoc.1
      have hSq : ((α - β) * (α - β)) * (dx1 ^ 2 + dy1 ^ 2) = 0 := by
        calc ((α - β) * (α - β)) * (dx1 ^ 2 + dy1 ^ 2)
            = ((α - β) * dx1) ^ 2 + ((α - β) * dy1) ^ 2 := by ring
          _ = 0 := by rw [eqx, eqy]; ring
      rcases mul_eq_zero.mp hSq with hSub | hLenZero
      · rcases mul_eq_zero.mp hSub with h0 | h0 <;> linarith
      · linarith
    · exfalso
      by_cases hAdj1 : j = i + 1
      · subst hAdj1
        have hmod1 : (i + 1) % 112 = i + 1 := Nat.mod_eq_of_lt hj
        have heq' : (1 - α) • q256ToR3 (qAt i) + α • q256ToR3 (qAt ((i + 1) % 112)) =
            (1 - β) • q256ToR3 (qAt ((i + 1) % 112)) + β • q256ToR3 (qAt ((i + 2) % 112)) := by
          rw [hmod1] at heq ⊢
          exact heq
        exact hAdjContra i hi α β hα0 hα1 hβ0 heq'
      · by_cases hWrap : i = 0 ∧ j = 111
        · rcases hWrap with ⟨rfl, rfl⟩
          exact hAdjContra 111 (by decide) β α hβ0 hβ1 hα0 heq.symm
        · have hijLt : i < j := by omega
          have hij1 : (i + 1) % 112 ≠ j := by omega
          have hji1 : (j + 1) % 112 ≠ i := by omega
          have hMemI : fEdge i ∈ (List.range 112).map fEdge :=
            List.mem_map_of_mem (List.mem_range.mpr hi)
          have hMemJ : fEdge j ∈ (List.range 112).map fEdge :=
            List.mem_map_of_mem (List.mem_range.mpr hj)
          have hRow := (List.all_eq_true.mp hNonAdj) (fEdge i) hMemI
          have hCell := (List.all_eq_true.mp hRow) (fEdge j) hMemJ
          have hb1 : ((fEdge i).1 == (fEdge j).1) = false := by simp [fEdge, hEqIdx]
          have hb2 : (((fEdge i).1 + 1) % 112 == (fEdge j).1) = false := by simp [fEdge, hij1]
          have hb3 : (((fEdge j).1 + 1) % 112 == (fEdge i).1) = false := by simp [fEdge, hji1]
          simp only [hb1, hb2, hb3, Bool.false_or] at hCell
          obtain ⟨L, _, hLSep⟩ := List.any_eq_true.mp hCell
          simp only [Bool.and_eq_true, decide_eq_true_eq, fEdge] at hLSep
          let m : ℤ := max (dotZ L (qAt i)) (dotZ L (qAt ((i + 1) % 112)))
          have hm1 : dotZ L (qAt i) ≤ m := le_max_left _ _
          have hm2 : dotZ L (qAt ((i + 1) % 112)) ≤ m := le_max_right _ _
          have hm3 : m + 1 ≤ dotZ L (qAt j) := by
            have : m < dotZ L (qAt j) := hLSep.1
            omega
          have hm4 : m + 1 ≤ dotZ L (qAt ((j + 1) % 112)) := by
            have : m < dotZ L (qAt ((j + 1) % 112)) := hLSep.2
            omega
          have hm1R : (L.1 : ℝ) * ((qAt i).1 : ℝ) + (L.2.1 : ℝ) * ((qAt i).2.1 : ℝ) +
              (L.2.2 : ℝ) * ((qAt i).2.2 : ℝ) ≤ (m : ℝ) := by
            dsimp only [dotZ] at hm1
            exact_mod_cast hm1
          have hm2R : (L.1 : ℝ) * ((qAt ((i + 1) % 112)).1 : ℝ) +
              (L.2.1 : ℝ) * ((qAt ((i + 1) % 112)).2.1 : ℝ) +
              (L.2.2 : ℝ) * ((qAt ((i + 1) % 112)).2.2 : ℝ) ≤ (m : ℝ) := by
            dsimp only [dotZ] at hm2
            exact_mod_cast hm2
          have hm3R : (m : ℝ) + 1 ≤ (L.1 : ℝ) * ((qAt j).1 : ℝ) +
              (L.2.1 : ℝ) * ((qAt j).2.1 : ℝ) +
              (L.2.2 : ℝ) * ((qAt j).2.2 : ℝ) := by
            dsimp only [dotZ] at hm3
            exact_mod_cast hm3
          have hm4R : (m : ℝ) + 1 ≤ (L.1 : ℝ) * ((qAt ((j + 1) % 112)).1 : ℝ) +
              (L.2.1 : ℝ) * ((qAt ((j + 1) % 112)).2.1 : ℝ) +
              (L.2.2 : ℝ) * ((qAt ((j + 1) % 112)).2.2 : ℝ) := by
            dsimp only [dotZ] at hm4
            exact_mod_cast hm4
          have h0 := congr_arg (fun p : R3 => p 0) heq
          have h1 := congr_arg (fun p : R3 => p 1) heq
          have h2 := congr_arg (fun p : R3 => p 2) heq
          simp only [hCombCoord, hQ256c0, hQ256c1, hQ256c2] at h0 h1 h2
          have hx : (1 - α) * ((qAt i).1 : ℝ) + α * ((qAt ((i + 1) % 112)).1 : ℝ) =
              (1 - β) * ((qAt j).1 : ℝ) + β * ((qAt ((j + 1) % 112)).1 : ℝ) := by linarith
          have hy : (1 - α) * ((qAt i).2.1 : ℝ) + α * ((qAt ((i + 1) % 112)).2.1 : ℝ) =
              (1 - β) * ((qAt j).2.1 : ℝ) + β * ((qAt ((j + 1) % 112)).2.1 : ℝ) := by linarith
          have hz : (1 - α) * ((qAt i).2.2 : ℝ) + α * ((qAt ((i + 1) % 112)).2.2 : ℝ) =
              (1 - β) * ((qAt j).2.2 : ℝ) + β * ((qAt ((j + 1) % 112)).2.2 : ℝ) := by linarith
          have hDotEq :
              (1 - α) * ((L.1 : ℝ) * ((qAt i).1 : ℝ) + (L.2.1 : ℝ) * ((qAt i).2.1 : ℝ) +
                (L.2.2 : ℝ) * ((qAt i).2.2 : ℝ)) +
              α * ((L.1 : ℝ) * ((qAt ((i + 1) % 112)).1 : ℝ) +
                (L.2.1 : ℝ) * ((qAt ((i + 1) % 112)).2.1 : ℝ) +
                (L.2.2 : ℝ) * ((qAt ((i + 1) % 112)).2.2 : ℝ)) =
              (1 - β) * ((L.1 : ℝ) * ((qAt j).1 : ℝ) + (L.2.1 : ℝ) * ((qAt j).2.1 : ℝ) +
                (L.2.2 : ℝ) * ((qAt j).2.2 : ℝ)) +
              β * ((L.1 : ℝ) * ((qAt ((j + 1) % 112)).1 : ℝ) +
                (L.2.1 : ℝ) * ((qAt ((j + 1) % 112)).2.1 : ℝ) +
                (L.2.2 : ℝ) * ((qAt ((j + 1) % 112)).2.2 : ℝ)) := by
            linear_combination (L.1 : ℝ) * hx + (L.2.1 : ℝ) * hy + (L.2.2 : ℝ) * hz
          have hLhsLe1 : (1 - α) * ((L.1 : ℝ) * ((qAt i).1 : ℝ) +
              (L.2.1 : ℝ) * ((qAt i).2.1 : ℝ) + (L.2.2 : ℝ) * ((qAt i).2.2 : ℝ)) ≤
              (1 - α) * (m : ℝ) := mul_le_mul_of_nonneg_left hm1R (by linarith)
          have hLhsLe2 : α * ((L.1 : ℝ) * ((qAt ((i + 1) % 112)).1 : ℝ) +
              (L.2.1 : ℝ) * ((qAt ((i + 1) % 112)).2.1 : ℝ) +
              (L.2.2 : ℝ) * ((qAt ((i + 1) % 112)).2.2 : ℝ)) ≤ α * (m : ℝ) :=
            mul_le_mul_of_nonneg_left hm2R hα0
          have hRhsGe1 : (1 - β) * ((m : ℝ) + 1) ≤ (1 - β) * ((L.1 : ℝ) * ((qAt j).1 : ℝ) +
              (L.2.1 : ℝ) * ((qAt j).2.1 : ℝ) + (L.2.2 : ℝ) * ((qAt j).2.2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hm3R (by linarith)
          have hRhsGe2 : β * ((m : ℝ) + 1) ≤ β * ((L.1 : ℝ) * ((qAt ((j + 1) % 112)).1 : ℝ) +
              (L.2.1 : ℝ) * ((qAt ((j + 1) % 112)).2.1 : ℝ) +
              (L.2.2 : ℝ) * ((qAt ((j + 1) % 112)).2.2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hm4R hβ0
          linarith
  have hIsSimple : IsSimplePoly frame6BlueVerts := by
    refine ⟨h3le, ?_⟩
    intro s hs t ht hEq
    obtain ⟨i, α, hi, hα0, hα1, hsEq, hPlS⟩ := hPlIco s hs
    obtain ⟨j, β, hj, hβ0, hβ1, htEq, hPlT⟩ := hPlIco t ht
    rw [hPlS, hPlT] at hEq
    rcases Nat.le_total i j with hij | hji
    · obtain ⟨rfl, rfl⟩ := hSimpleLe i j hij hj α β hα0 hα1 hβ0 hβ1 hEq
      rw [hsEq, htEq]
    · obtain ⟨rfl, rfl⟩ := hSimpleLe j i hji hi β α hβ0 hβ1 hα0 hα1 hEq.symm
      rw [hsEq, htEq]
  
  let q20ToR3 : (ℤ × ℤ × ℤ) → R3 :=
    fun p => BraidClosure.mkR3 ((p.1 : ℝ) / 1048576) ((p.2.1 : ℝ) / 1048576)
      ((p.2.2 : ℝ) / 1048576)
  have hQ20c0 : ∀ p : ℤ × ℤ × ℤ, (q20ToR3 p) 0 = (p.1 : ℝ) / 1048576 := fun _ => rfl
  have hQ20c1 : ∀ p : ℤ × ℤ × ℤ, (q20ToR3 p) 1 = (p.2.1 : ℝ) / 1048576 := fun _ => rfl
  have hQ20c2 : ∀ p : ℤ × ℤ × ℤ, (q20ToR3 p) 2 = (p.2.2 : ℝ) / 1048576 := fun _ => rfl
  let cornerIn : ℕ → ℤ × ℤ × ℤ := fun k =>
    let qk := qAt k
    let qp := qAt ((k + 111) % 112)
    (4095 * qk.1 + qp.1, 4095 * qk.2.1 + qp.2.1, 4095 * qk.2.2 + qp.2.2)
  let cornerMid : ℕ → ℤ × ℤ × ℤ := fun k =>
    let qk := qAt k
    (4096 * qk.1, 4096 * qk.2.1, 4096 * qk.2.2)
  let cornerOut : ℕ → ℤ × ℤ × ℤ := fun k =>
    let qk := qAt k
    let qn := qAt ((k + 1) % 112)
    (4095 * qk.1 + qn.1, 4095 * qk.2.1 + qn.2.1, 4095 * qk.2.2 + qn.2.2)
  let truncEnd : ℕ → ℤ × ℤ × ℤ := fun j =>
    let qj := qAt j
    let qn := qAt ((j + 1) % 112)
    (qj.1 + 4095 * qn.1, qj.2.1 + 4095 * qn.2.1, qj.2.2 + 4095 * qn.2.2)
  have hCornerEq : ∀ k : Fin frame6BlueVerts.length,
      cornerTri frame6BlueVerts (1 / 4096 : ℝ) k =
        convexHull ℝ ({q20ToR3 (cornerIn k.val), q20ToR3 (cornerMid k.val),
          q20ToR3 (cornerOut k.val)} : Set R3) := by
    intro k
    have hk : k.val < 112 := by omega
    have hLeft : plCurve frame6BlueVerts ((k.val : ℝ) - 1 / 4096) = q20ToR3 (cornerIn k.val) := by
      by_cases hkz : k.val = 0
      · rw [hkz]
        unfold plCurve
        rw [dif_neg hVne]
        dsimp only
        rw [hVertGet, hVertGet, hVlen]
        have hfl1 : Int.floor (((0 : ℕ) - 1 / 4096 : ℝ) / (112 : ℕ)) = -1 := by
          rw [Int.floor_eq_iff]
          norm_num
        rw [hfl1]
        have hs : ((0 : ℕ) : ℝ) - 1 / 4096 - (112 : ℕ) * ((-1 : ℤ) : ℝ) = 458751 / 4096 := by
          norm_num
        rw [hs]
        have hfl2 : Int.floor (458751 / 4096 : ℝ) = 111 := by
          rw [Int.floor_eq_iff]
          norm_num
        rw [hfl2]
        have htn : (111 : ℤ).toNat = 111 := rfl
        rw [htn]
        ext c
        fin_cases c <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            hCombCoord, hQ256c0, hQ256c1, hQ256c2, hQ20c0, hQ20c1, hQ20c2, cornerIn] <;>
          push_cast <;> ring
      · let r : ℕ := k.val - 1
        have hr : r < 112 := by omega
        have hkr : (k.val : ℝ) - 1 / 4096 = (r : ℝ) + 4095 / 4096 := by
          have : k.val = r + 1 := by omega
          rw [this]
          push_cast
          ring
        rw [hkr, hPlAt r hr (4095 / 4096) (by norm_num) (by norm_num)]
        have hrMod1 : r = (k.val + 111) % 112 := by omega
        have hrMod2 : (r + 1) % 112 = k.val := by omega
        rw [hrMod2, hrMod1]
        ext c
        fin_cases c <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            hCombCoord, hQ256c0, hQ256c1, hQ256c2, hQ20c0, hQ20c1, hQ20c2, cornerIn] <;>
          push_cast <;> ring
    have hMid : frame6BlueVerts[k.val]'k.isLt = q20ToR3 (cornerMid k.val) := by
      rw [hVertGet]
      ext c
      fin_cases c <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          hQ256c0, hQ256c1, hQ256c2, hQ20c0, hQ20c1, hQ20c2, cornerMid] <;>
        push_cast <;> ring
    have hRight : plCurve frame6BlueVerts ((k.val : ℝ) + 1 / 4096) =
        q20ToR3 (cornerOut k.val) := by
      rw [hPlAt k.val hk (1 / 4096) (by norm_num) (by norm_num)]
      ext c
      fin_cases c <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          hCombCoord, hQ256c0, hQ256c1, hQ256c2, hQ20c0, hQ20c1, hQ20c2, cornerOut] <;>
        push_cast <;> ring
    unfold cornerTri
    rw [hLeft, hMid, hRight]
  have hTruncSub : ∀ j : Fin frame6BlueVerts.length,
      truncSeg frame6BlueVerts (1 / 4096 : ℝ) j ⊆
        convexHull ℝ ({q20ToR3 (cornerOut j.val), q20ToR3 (truncEnd j.val),
          q20ToR3 (truncEnd j.val)} : Set R3) := by
    intro j
    have hj : j.val < 112 := by omega
    have hStart : plCurve frame6BlueVerts ((j.val : ℝ) + 1 / 4096) =
        q20ToR3 (cornerOut j.val) := by
      rw [hPlAt j.val hj (1 / 4096) (by norm_num) (by norm_num)]
      ext c
      fin_cases c <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          hCombCoord, hQ256c0, hQ256c1, hQ256c2, hQ20c0, hQ20c1, hQ20c2, cornerOut] <;>
        push_cast <;> ring
    have hEnd : plCurve frame6BlueVerts ((j.val : ℝ) + 1 - 1 / 4096) =
        q20ToR3 (truncEnd j.val) := by
      have heqT : (j.val : ℝ) + 1 - 1 / 4096 = (j.val : ℝ) + 4095 / 4096 := by ring
      rw [heqT, hPlAt j.val hj (4095 / 4096) (by norm_num) (by norm_num)]
      ext c
      fin_cases c <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          hCombCoord, hQ256c0, hQ256c1, hQ256c2, hQ20c0, hQ20c1, hQ20c2, truncEnd] <;>
        push_cast <;> ring
    unfold truncSeg
    rw [hStart, hEnd]
    exact segment_subset_convexHull (by simp) (by simp)
  
  have hSep33 : ∀ (a1 b1 c1 a2 b2 c2 L : ℤ × ℤ × ℤ),
      max (dotZ L a1) (max (dotZ L b1) (dotZ L c1)) < dotZ L a2 ∧
      max (dotZ L a1) (max (dotZ L b1) (dotZ L c1)) < dotZ L b2 ∧
      max (dotZ L a1) (max (dotZ L b1) (dotZ L c1)) < dotZ L c2 →
      Disjoint
        (convexHull ℝ ({q20ToR3 a1, q20ToR3 b1, q20ToR3 c1} : Set R3))
        (convexHull ℝ ({q20ToR3 a2, q20ToR3 b2, q20ToR3 c2} : Set R3)) := by
    intro a1 b1 c1 a2 b2 c2 L hSep
    let m : ℤ := max (dotZ L a1) (max (dotZ L b1) (dotZ L c1))
    let H1 : Set R3 := {x : R3 |
      (L.1 : ℝ) * x 0 + (L.2.1 : ℝ) * x 1 + (L.2.2 : ℝ) * x 2 ≤ (m : ℝ) / 1048576}
    let H2 : Set R3 := {y : R3 |
      ((m : ℝ) + 1) / 1048576 ≤ (L.1 : ℝ) * y 0 + (L.2.1 : ℝ) * y 1 + (L.2.2 : ℝ) * y 2}
    have hConv1 : Convex ℝ H1 := by
      rw [convex_iff_forall_pos]
      intro x hx y hy w1 w2 hw1 hw2 hw12
      change (L.1 : ℝ) * (w1 • x + w2 • y) 0 + (L.2.1 : ℝ) * (w1 • x + w2 • y) 1 +
          (L.2.2 : ℝ) * (w1 • x + w2 • y) 2 ≤ (m : ℝ) / 1048576
      simp only [hCombCoord]
      have hx' : (L.1 : ℝ) * x 0 + (L.2.1 : ℝ) * x 1 + (L.2.2 : ℝ) * x 2 ≤ (m : ℝ) / 1048576 := hx
      have hy' : (L.1 : ℝ) * y 0 + (L.2.1 : ℝ) * y 1 + (L.2.2 : ℝ) * y 2 ≤ (m : ℝ) / 1048576 := hy
      have h1 : w1 * ((L.1 : ℝ) * x 0 + (L.2.1 : ℝ) * x 1 + (L.2.2 : ℝ) * x 2) ≤
          w1 * ((m : ℝ) / 1048576) := mul_le_mul_of_nonneg_left hx' (le_of_lt hw1)
      have h2 : w2 * ((L.1 : ℝ) * y 0 + (L.2.1 : ℝ) * y 1 + (L.2.2 : ℝ) * y 2) ≤
          w2 * ((m : ℝ) / 1048576) := mul_le_mul_of_nonneg_left hy' (le_of_lt hw2)
      calc (L.1 : ℝ) * (w1 * x 0 + w2 * y 0) + (L.2.1 : ℝ) * (w1 * x 1 + w2 * y 1) +
            (L.2.2 : ℝ) * (w1 * x 2 + w2 * y 2)
          = w1 * ((L.1 : ℝ) * x 0 + (L.2.1 : ℝ) * x 1 + (L.2.2 : ℝ) * x 2) +
            w2 * ((L.1 : ℝ) * y 0 + (L.2.1 : ℝ) * y 1 + (L.2.2 : ℝ) * y 2) := by ring
        _ ≤ w1 * ((m : ℝ) / 1048576) + w2 * ((m : ℝ) / 1048576) := add_le_add h1 h2
        _ = (w1 + w2) * ((m : ℝ) / 1048576) := by ring
        _ = (m : ℝ) / 1048576 := by rw [hw12]; ring
    have hConv2 : Convex ℝ H2 := by
      rw [convex_iff_forall_pos]
      intro x hx y hy w1 w2 hw1 hw2 hw12
      change ((m : ℝ) + 1) / 1048576 ≤ (L.1 : ℝ) * (w1 • x + w2 • y) 0 +
          (L.2.1 : ℝ) * (w1 • x + w2 • y) 1 + (L.2.2 : ℝ) * (w1 • x + w2 • y) 2
      simp only [hCombCoord]
      have hx' : ((m : ℝ) + 1) / 1048576 ≤
          (L.1 : ℝ) * x 0 + (L.2.1 : ℝ) * x 1 + (L.2.2 : ℝ) * x 2 := hx
      have hy' : ((m : ℝ) + 1) / 1048576 ≤
          (L.1 : ℝ) * y 0 + (L.2.1 : ℝ) * y 1 + (L.2.2 : ℝ) * y 2 := hy
      have h1 : w1 * (((m : ℝ) + 1) / 1048576) ≤
          w1 * ((L.1 : ℝ) * x 0 + (L.2.1 : ℝ) * x 1 + (L.2.2 : ℝ) * x 2) :=
        mul_le_mul_of_nonneg_left hx' (le_of_lt hw1)
      have h2 : w2 * (((m : ℝ) + 1) / 1048576) ≤
          w2 * ((L.1 : ℝ) * y 0 + (L.2.1 : ℝ) * y 1 + (L.2.2 : ℝ) * y 2) :=
        mul_le_mul_of_nonneg_left hy' (le_of_lt hw2)
      calc ((m : ℝ) + 1) / 1048576
          = (w1 + w2) * (((m : ℝ) + 1) / 1048576) := by rw [hw12]; ring
        _ = w1 * (((m : ℝ) + 1) / 1048576) + w2 * (((m : ℝ) + 1) / 1048576) := by ring
        _ ≤ w1 * ((L.1 : ℝ) * x 0 + (L.2.1 : ℝ) * x 1 + (L.2.2 : ℝ) * x 2) +
            w2 * ((L.1 : ℝ) * y 0 + (L.2.1 : ℝ) * y 1 + (L.2.2 : ℝ) * y 2) := add_le_add h1 h2
        _ = (L.1 : ℝ) * (w1 * x 0 + w2 * y 0) + (L.2.1 : ℝ) * (w1 * x 1 + w2 * y 1) +
            (L.2.2 : ℝ) * (w1 * x 2 + w2 * y 2) := by ring
    have hPtLe : ∀ p : ℤ × ℤ × ℤ, dotZ L p ≤ m → q20ToR3 p ∈ H1 := by
      intro p hp
      change (L.1 : ℝ) * (q20ToR3 p) 0 + (L.2.1 : ℝ) * (q20ToR3 p) 1 +
          (L.2.2 : ℝ) * (q20ToR3 p) 2 ≤ (m : ℝ) / 1048576
      simp only [hQ20c0, hQ20c1, hQ20c2]
      have hpR : (L.1 : ℝ) * (p.1 : ℝ) + (L.2.1 : ℝ) * (p.2.1 : ℝ) +
          (L.2.2 : ℝ) * (p.2.2 : ℝ) ≤ (m : ℝ) := by
        dsimp only [dotZ] at hp
        exact_mod_cast hp
      linarith
    have hPtGe : ∀ q : ℤ × ℤ × ℤ, m < dotZ L q → q20ToR3 q ∈ H2 := by
      intro q hq
      change ((m : ℝ) + 1) / 1048576 ≤ (L.1 : ℝ) * (q20ToR3 q) 0 +
          (L.2.1 : ℝ) * (q20ToR3 q) 1 + (L.2.2 : ℝ) * (q20ToR3 q) 2
      simp only [hQ20c0, hQ20c1, hQ20c2]
      have hqZ : m + 1 ≤ dotZ L q := by omega
      have hqR : (m : ℝ) + 1 ≤ (L.1 : ℝ) * (q.1 : ℝ) + (L.2.1 : ℝ) * (q.2.1 : ℝ) +
          (L.2.2 : ℝ) * (q.2.2 : ℝ) := by
        dsimp only [dotZ] at hqZ
        exact_mod_cast hqZ
      linarith
    have hSub1 : ({q20ToR3 a1, q20ToR3 b1, q20ToR3 c1} : Set R3) ⊆ H1 := by
      rintro x (rfl | rfl | rfl)
      · exact hPtLe a1 (le_max_left _ _)
      · exact hPtLe b1 (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact hPtLe c1 (le_trans (le_max_right _ _) (le_max_right _ _))
    have hSub2 : ({q20ToR3 a2, q20ToR3 b2, q20ToR3 c2} : Set R3) ⊆ H2 := by
      rintro y (rfl | rfl | rfl)
      · exact hPtGe a2 hSep.1
      · exact hPtGe b2 hSep.2.1
      · exact hPtGe c2 hSep.2.2
    have hHull1 := convexHull_min hSub1 hConv1
    have hHull2 := convexHull_min hSub2 hConv2
    refine Set.disjoint_left.mpr (fun z hz1 hz2 => ?_)
    have hzLe : (L.1 : ℝ) * z 0 + (L.2.1 : ℝ) * z 1 + (L.2.2 : ℝ) * z 2 ≤
        (m : ℝ) / 1048576 := hHull1 hz1
    have hzGe : ((m : ℝ) + 1) / 1048576 ≤
        (L.1 : ℝ) * z 0 + (L.2.1 : ℝ) * z 1 + (L.2.2 : ℝ) * z 2 := hHull2 hz2
    linarith
  
  let fCorner : ℕ → ℕ × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) :=
    fun k => (k, cornerIn k, cornerMid k, cornerOut k)
  let fTrunc : ℕ → ℕ × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) :=
    fun j => (j, cornerOut j, truncEnd j)
  let cornersFast : List (ℕ × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
    List.zipWith (fun k pqr =>
      let qp := pqr.1
      let qk := pqr.2.1
      let qn := pqr.2.2
      (k,
       (4095 * qk.1 + qp.1, 4095 * qk.2.1 + qp.2.1, 4095 * qk.2.2 + qp.2.2),
       (4096 * qk.1, 4096 * qk.2.1, 4096 * qk.2.2),
       (4095 * qk.1 + qn.1, 4095 * qk.2.1 + qn.2.1, 4095 * qk.2.2 + qn.2.2)))
      (List.range 112) (List.zip qsPrev (List.zip frame6BlueQ256 qsNext))
  let truncsFast : List (ℕ × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
    List.zipWith (fun j pq =>
      let qj := pq.1
      let qn := pq.2
      (j,
       (4095 * qj.1 + qn.1, 4095 * qj.2.1 + qn.2.1, 4095 * qj.2.2 + qn.2.2),
       (qj.1 + 4095 * qn.1, qj.2.1 + 4095 * qn.2.1, qj.2.2 + 4095 * qn.2.2)))
      (List.range 112) (List.zip frame6BlueQ256 qsNext)
  have hCornersEq : cornersFast = (List.range 112).map fCorner := by decide
  have hTruncsEq : truncsFast = (List.range 112).map fTrunc := by decide
  have hCC : cornersFast.all (fun c1 => cornersFast.all (fun c2 =>
      (c1.1 == c2.1) ||
        axis6.any (fun L =>
          let m := max (dotZ L c1.2.1) (max (dotZ L c1.2.2.1) (dotZ L c1.2.2.2))
          decide (m < dotZ L c2.2.1) && decide (m < dotZ L c2.2.2.1) &&
            decide (m < dotZ L c2.2.2.2)))) = true := by decide
  rw [hCornersEq] at hCC
  have hCT : cornersFast.all (fun c => truncsFast.all (fun s =>
      (s.1 == c.1) || ((s.1 + 1) % 112 == c.1) ||
        covecs9.any (fun L =>
          let m := max (dotZ L c.2.1) (max (dotZ L c.2.2.1) (dotZ L c.2.2.2))
          decide (m < dotZ L s.2.1) && decide (m < dotZ L s.2.2)))) = true := by decide
  rw [hCornersEq, hTruncsEq] at hCT
  have hCornerPairsDisj : ∀ i j : Fin frame6BlueVerts.length, i ≠ j →
      Disjoint (cornerTri frame6BlueVerts (1 / 4096 : ℝ) i)
        (cornerTri frame6BlueVerts (1 / 4096 : ℝ) j) := by
    intro i j hij
    have hi : i.val < 112 := by omega
    have hj : j.val < 112 := by omega
    have hijVal : i.val ≠ j.val := Fin.val_ne_of_ne hij
    have hMemI : fCorner i.val ∈ (List.range 112).map fCorner :=
      List.mem_map_of_mem (List.mem_range.mpr hi)
    have hMemJ : fCorner j.val ∈ (List.range 112).map fCorner :=
      List.mem_map_of_mem (List.mem_range.mpr hj)
    have hRow := (List.all_eq_true.mp hCC) (fCorner i.val) hMemI
    have hCell := (List.all_eq_true.mp hRow) (fCorner j.val) hMemJ
    have hb1 : ((fCorner i.val).1 == (fCorner j.val).1) = false := by simp [fCorner, hijVal]
    simp only [hb1, Bool.false_or] at hCell
    obtain ⟨L, _, hLSep⟩ := List.any_eq_true.mp hCell
    simp only [Bool.and_eq_true, decide_eq_true_eq, fCorner] at hLSep
    rw [hCornerEq i, hCornerEq j]
    exact hSep33 _ _ _ _ _ _ L ⟨hLSep.1.1, hLSep.1.2, hLSep.2⟩
  have hCornerTruncDisj : ∀ k j : Fin frame6BlueVerts.length,
      j.val ≠ k.val → (j.val + 1) % frame6BlueVerts.length ≠ k.val →
      Disjoint (cornerTri frame6BlueVerts (1 / 4096 : ℝ) k)
        (truncSeg frame6BlueVerts (1 / 4096 : ℝ) j) := by
    intro k j hjk hj1k
    have hk : k.val < 112 := by omega
    have hj : j.val < 112 := by omega
    have hj1k' : (j.val + 1) % 112 ≠ k.val := by
      rwa [← congr_arg ((j.val + 1) % ·) hVlen]
    have hMemK : fCorner k.val ∈ (List.range 112).map fCorner :=
      List.mem_map_of_mem (List.mem_range.mpr hk)
    have hMemJ : fTrunc j.val ∈ (List.range 112).map fTrunc :=
      List.mem_map_of_mem (List.mem_range.mpr hj)
    have hRow := (List.all_eq_true.mp hCT) (fCorner k.val) hMemK
    have hCell := (List.all_eq_true.mp hRow) (fTrunc j.val) hMemJ
    have hb1 : ((fTrunc j.val).1 == (fCorner k.val).1) = false := by simp [fTrunc, fCorner, hjk]
    have hb2 : (((fTrunc j.val).1 + 1) % 112 == (fCorner k.val).1) = false := by
      simp [fTrunc, fCorner, hj1k']
    simp only [hb1, hb2, Bool.false_or] at hCell
    obtain ⟨L, _, hLSep⟩ := List.any_eq_true.mp hCell
    simp only [Bool.and_eq_true, decide_eq_true_eq, fCorner, fTrunc] at hLSep
    rw [hCornerEq k]
    exact Disjoint.mono_right (hTruncSub j)
      (hSep33 _ _ _ _ _ _ L ⟨hLSep.1, hLSep.2, hLSep.2⟩)
  exact ⟨hIsSimple, h3le, by norm_num, by norm_num, hCornerPairsDisj, hCornerTruncDisj⟩


theorem frame6_blue_poly_and_corners_avoid : Disjoint (plPolyImage frame6BlueVerts)
      (rbgInitAvoid3 ∪ rInTorus3 ∪ meridianCorridor3) ∧
    ∀ k : Fin frame6BlueVerts.length,
      Disjoint (cornerTri frame6BlueVerts (1 / 4096 : ℝ) k)
        (rbgInitAvoid3 ∪ rInTorus3 ∪ meridianCorridor3) :=
by
  let addZ3 : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) :=
    fun a b => (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
  let scaleZ3 : ℤ → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) :=
    fun c a => (c * a.1, c * a.2.1, c * a.2.2)
  let q20ToR3 : (ℤ × ℤ × ℤ) → R3 :=
    fun p => BraidClosure.mkR3 ((p.1 : ℝ) / 1048576) ((p.2.1 : ℝ) / 1048576) ((p.2.2 : ℝ) / 1048576)
  let edgeTri : ℕ → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) := fun i =>
    let p := scaleZ3 4096 (frame6BlueQ256.getD i (0, 0, 0))
    let q := scaleZ3 4096 (frame6BlueQ256.getD ((i + 1) % 112) (0, 0, 0))
    (p, p, q)
  let cornerTriZ : ℕ → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) := fun k =>
    let qk := frame6BlueQ256.getD k (0, 0, 0)
    let qp := frame6BlueQ256.getD ((k + 111) % 112) (0, 0, 0)
    let qn := frame6BlueQ256.getD ((k + 1) % 112) (0, 0, 0)
    (addZ3 (scaleZ3 4095 qk) qp, scaleZ3 4096 qk, addZ3 (scaleZ3 4095 qk) qn)
  let hull3 : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) → Set R3 := fun t =>
    convexHull ℝ ({q20ToR3 t.1, q20ToR3 t.2.1, q20ToR3 t.2.2} : Set R3)
  let annBank2D : List (ℤ × ℤ) := [(1, 0), (-1, 0), (0, -1), (2, -1), (-1, 2)]
  let annSep : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) → Bool := fun t =>
    let p1 := t.1; let p2 := t.2.1; let p3 := t.2.2
    decide (65536 < p1.2.2 ∧ 65536 < p2.2.2 ∧ 65536 < p3.2.2) ||
    decide (p1.2.2 < -65536 ∧ p2.2.2 < -65536 ∧ p3.2.2 < -65536) ||
    decide (p1.1 ^ 2 + p1.2.1 ^ 2 < 549755813888 ∧
            p2.1 ^ 2 + p2.2.1 ^ 2 < 549755813888 ∧
            p3.1 ^ 2 + p3.2.1 ^ 2 < 549755813888) ||
    annBank2D.any (fun a =>
      let m := min (a.1 * p1.1 + a.2 * p1.2.1)
                   (min (a.1 * p2.1 + a.2 * p2.2.1) (a.1 * p3.1 + a.2 * p3.2.1))
      decide (0 < m ∧ 81 * (a.1 ^ 2 + a.2 ^ 2) * (1048576 : ℤ) ^ 2 < 64 * m ^ 2))
  let ballBank3D : List (ℤ × ℤ × ℤ) :=
    [(0, 0, 1), (0, 0, -1), (0, 1, 0), (0, -1, 0), (-1, 0, 0), (1, 0, 0),
     (-1, 0, 1), (-1, -1, 0), (1, 2, 1), (-1, -1, 4)]
  let ballSep : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) → Bool := fun t =>
    let p1 := t.1; let p2 := t.2.1; let p3 := t.2.2
    ballBank3D.any (fun a =>
      let l1 := a.1 * (p1.1 - 1048576) + a.2.1 * p1.2.1 + a.2.2 * p1.2.2
      let l2 := a.1 * (p2.1 - 1048576) + a.2.1 * p2.2.1 + a.2.2 * p2.2.2
      let l3 := a.1 * (p3.1 - 1048576) + a.2.1 * p3.2.1 + a.2.2 * p3.2.2
      let m := min l1 (min l2 l3)
      decide (0 < m ∧ 9 * (a.1 ^ 2 + a.2.1 ^ 2 + a.2.2 ^ 2) * (1048576 : ℤ) ^ 2 < 64 * m ^ 2))
  let boxSep : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) → Bool := fun t =>
    let p1 := t.1; let p2 := t.2.1; let p3 := t.2.2
    decide (p1.1 < 589824 ∧ p2.1 < 589824 ∧ p3.1 < 589824) ||
    decide (1343488 < p1.1 ∧ 1343488 < p2.1 ∧ 1343488 < p3.1) ||
    decide (p1.2.1 < -81920 ∧ p2.2.1 < -81920 ∧ p3.2.1 < -81920) ||
    decide (16384 < p1.2.1 ∧ 16384 < p2.2.1 ∧ 16384 < p3.2.1)
  have hAllOk : ((List.range 112).all (fun idx =>
      let e := edgeTri idx
      let c := cornerTriZ idx
      annSep e && ballSep e && boxSep e && annSep c && ballSep c && boxSep c)) = true := by
    dsimp only [edgeTri, cornerTriZ, annSep, ballSep, boxSep, annBank2D, ballBank3D, addZ3, scaleZ3]
    decide
  have hMkR3_0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := by
    intro x y z; unfold BraidClosure.mkR3; simp
  have hMkR3_1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := by
    intro x y z; unfold BraidClosure.mkR3; simp
  have hMkR3_2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := by
    intro x y z; unfold BraidClosure.mkR3; simp
  have hLin_apply : ∀ (α β : ℝ) (u v : R3) (c : Fin 3),
      (α • u + β • v) c = α * u c + β * v c := by
    intro α β u v c
    simp [PiLp.add_apply, PiLp.smul_apply]
  have hConvLt : ∀ (c : Fin 3) (B : ℝ), Convex ℝ {w : R3 | w c < B} := by
    intro c B
    rw [convex_iff_forall_pos]
    intro u hu v hv α β hα hβ hαβ
    show (α • u + β • v) c < B
    rw [hLin_apply]
    have h1 : α * u c < α * B := mul_lt_mul_of_pos_left hu hα
    have h2 : β * v c < β * B := mul_lt_mul_of_pos_left hv hβ
    have h3 : α * B + β * B = B := by linear_combination B * hαβ
    linarith only [h1, h2, h3]
  have hConvGt : ∀ (c : Fin 3) (B : ℝ), Convex ℝ {w : R3 | B < w c} := by
    intro c B
    rw [convex_iff_forall_pos]
    intro u hu v hv α β hα hβ hαβ
    show B < (α • u + β • v) c
    rw [hLin_apply]
    have h1 : α * B < α * u c := mul_lt_mul_of_pos_left hu hα
    have h2 : β * B < β * v c := mul_lt_mul_of_pos_left hv hβ
    have h3 : α * B + β * B = B := by linear_combination B * hαβ
    linarith only [h1, h2, h3]
  have hV_mid : ∀ A : ℤ × ℤ × ℤ, q256ToR3 A = q20ToR3 (scaleZ3 4096 A) := by
    intro A
    ext c
    fin_cases c <;> simp [q256ToR3, q20ToR3, scaleZ3, BraidClosure.mkR3] <;> ring
  have hV_in : ∀ A B : ℤ × ℤ × ℤ,
      (1 - (4095 / 4096 : ℝ)) • q256ToR3 B + (4095 / 4096 : ℝ) • q256ToR3 A =
        q20ToR3 (addZ3 (scaleZ3 4095 A) B) := by
    intro A B
    ext c
    fin_cases c <;> simp [q256ToR3, q20ToR3, addZ3, scaleZ3, BraidClosure.mkR3] <;> ring
  have hV_out : ∀ A B : ℤ × ℤ × ℤ,
      (1 - (1 / 4096 : ℝ)) • q256ToR3 A + (1 / 4096 : ℝ) • q256ToR3 B =
        q20ToR3 (addZ3 (scaleZ3 4095 A) B) := by
    intro A B
    ext c
    fin_cases c <;> simp [q256ToR3, q20ToR3, addZ3, scaleZ3, BraidClosure.mkR3] <;> ring
  let Ω_ann : Set R3 :=
    {x | (1 / 2 : ℝ) ≤ (x 0) ^ 2 + (x 1) ^ 2 ∧
         (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 ∧ |x 2| ≤ 1 / 16}
  let B_merid : Set R3 :=
    {x | (x 0 - 1) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 ≤ (3 / 8 : ℝ) ^ 2}
  let M_box : Set R3 :=
    {x | 36 / 64 ≤ x 0 ∧ x 0 ≤ 82 / 64 ∧
         -5 / 64 ≤ x 1 ∧ x 1 ≤ 1 / 64 ∧
         -17 / 64 ≤ x 2 ∧ x 2 ≤ 33 / 64}
  have hObsSub : rbgInitAvoid3 ∪ rInTorus3 ∪ meridianCorridor3 ⊆ Ω_ann ∪ B_merid ∪ M_box := by
    intro x hx
    rcases hx with ((hxT | hxB) | hxRin) | (hxB2 | hxBox)
    · have h78 : (1 / 2 : ℝ) ≤ (7 / 8 : ℝ) ^ 2 := by norm_num
      have hxT1 : (7 / 8 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 := hxT.1
      exact Or.inl (Or.inl ⟨by linarith only [h78, hxT1], hxT.2.1, hxT.2.2⟩)
    · exact Or.inl (Or.inr hxB)
    · have h79 : (7 / 8 : ℝ) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := by norm_num
      have hxR2 : (x 0) ^ 2 + (x 1) ^ 2 ≤ (7 / 8 : ℝ) ^ 2 := hxRin.2.1
      exact Or.inl (Or.inl ⟨hxRin.1, by linarith only [h79, hxR2], hxRin.2.2⟩)
    · exact Or.inl (Or.inr hxB2)
    · exact Or.inr hxBox
  have hAnnSound : ∀ t, annSep t = true → Disjoint (hull3 t) Ω_ann := by
    intro t h
    dsimp only [annSep] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    rcases h with ((hZhi | hZlo) | hRin) | ⟨a, _, ha⟩
    · have hSub : hull3 t ⊆ {w : R3 | (1 / 16 : ℝ) < w 2} := by
        refine convexHull_min ?_ (hConvGt 2 (1 / 16 : ℝ))
        rintro w (rfl | rfl | rfl)
        · have h1 : (65536 : ℝ) < (t.1.2.2 : ℝ) := by exact_mod_cast hZhi.1
          show (1 / 16 : ℝ) < (q20ToR3 t.1) 2
          rw [show (q20ToR3 t.1) 2 = (t.1.2.2 : ℝ) / 1048576 from hMkR3_2 _ _ _]
          linarith only [h1]
        · have h2 : (65536 : ℝ) < (t.2.1.2.2 : ℝ) := by exact_mod_cast hZhi.2.1
          show (1 / 16 : ℝ) < (q20ToR3 t.2.1) 2
          rw [show (q20ToR3 t.2.1) 2 = (t.2.1.2.2 : ℝ) / 1048576 from hMkR3_2 _ _ _]
          linarith only [h2]
        · have h3 : (65536 : ℝ) < (t.2.2.2.2 : ℝ) := by exact_mod_cast hZhi.2.2
          show (1 / 16 : ℝ) < (q20ToR3 t.2.2) 2
          rw [show (q20ToR3 t.2.2) 2 = (t.2.2.2.2 : ℝ) / 1048576 from hMkR3_2 _ _ _]
          linarith only [h3]
      exact Set.disjoint_left.mpr (fun x hxH hxO => by
        have hx1 : (1 / 16 : ℝ) < x 2 := hSub hxH
        have hx2 : x 2 ≤ 1 / 16 := (abs_le.mp hxO.2.2).2
        linarith only [hx1, hx2])
    · have hSub : hull3 t ⊆ {w : R3 | w 2 < -(1 / 16 : ℝ)} := by
        refine convexHull_min ?_ (hConvLt 2 (-(1 / 16 : ℝ)))
        rintro w (rfl | rfl | rfl)
        · have h1 : (t.1.2.2 : ℝ) < -65536 := by exact_mod_cast hZlo.1
          show (q20ToR3 t.1) 2 < -(1 / 16 : ℝ)
          rw [show (q20ToR3 t.1) 2 = (t.1.2.2 : ℝ) / 1048576 from hMkR3_2 _ _ _]
          linarith only [h1]
        · have h2 : (t.2.1.2.2 : ℝ) < -65536 := by exact_mod_cast hZlo.2.1
          show (q20ToR3 t.2.1) 2 < -(1 / 16 : ℝ)
          rw [show (q20ToR3 t.2.1) 2 = (t.2.1.2.2 : ℝ) / 1048576 from hMkR3_2 _ _ _]
          linarith only [h2]
        · have h3 : (t.2.2.2.2 : ℝ) < -65536 := by exact_mod_cast hZlo.2.2
          show (q20ToR3 t.2.2) 2 < -(1 / 16 : ℝ)
          rw [show (q20ToR3 t.2.2) 2 = (t.2.2.2.2 : ℝ) / 1048576 from hMkR3_2 _ _ _]
          linarith only [h3]
      exact Set.disjoint_left.mpr (fun x hxH hxO => by
        have hx1 : x 2 < -(1 / 16 : ℝ) := hSub hxH
        have hx2 : -(1 / 16 : ℝ) ≤ x 2 := (abs_le.mp hxO.2.2).1
        linarith only [hx1, hx2])
    · have hSub : hull3 t ⊆ {w : R3 | (w 0) ^ 2 + (w 1) ^ 2 < (1 / 2 : ℝ)} := by
        apply convexHull_min
        · rintro w (rfl | rfl | rfl)
          · have h1 : (t.1.1 : ℝ) ^ 2 + (t.1.2.1 : ℝ) ^ 2 < 549755813888 := by
              exact_mod_cast hRin.1
            show ((q20ToR3 t.1) 0) ^ 2 + ((q20ToR3 t.1) 1) ^ 2 < (1 / 2 : ℝ)
            rw [show (q20ToR3 t.1) 0 = (t.1.1 : ℝ) / 1048576 from hMkR3_0 _ _ _,
                show (q20ToR3 t.1) 1 = (t.1.2.1 : ℝ) / 1048576 from hMkR3_1 _ _ _]
            have hEq : ((t.1.1 : ℝ) / 1048576) ^ 2 + ((t.1.2.1 : ℝ) / 1048576) ^ 2 =
                ((t.1.1 : ℝ) ^ 2 + (t.1.2.1 : ℝ) ^ 2) / 1099511627776 := by ring
            linarith only [h1, hEq]
          · have h2 : (t.2.1.1 : ℝ) ^ 2 + (t.2.1.2.1 : ℝ) ^ 2 < 549755813888 := by
              exact_mod_cast hRin.2.1
            show ((q20ToR3 t.2.1) 0) ^ 2 + ((q20ToR3 t.2.1) 1) ^ 2 < (1 / 2 : ℝ)
            rw [show (q20ToR3 t.2.1) 0 = (t.2.1.1 : ℝ) / 1048576 from hMkR3_0 _ _ _,
                show (q20ToR3 t.2.1) 1 = (t.2.1.2.1 : ℝ) / 1048576 from hMkR3_1 _ _ _]
            have hEq : ((t.2.1.1 : ℝ) / 1048576) ^ 2 + ((t.2.1.2.1 : ℝ) / 1048576) ^ 2 =
                ((t.2.1.1 : ℝ) ^ 2 + (t.2.1.2.1 : ℝ) ^ 2) / 1099511627776 := by ring
            linarith only [h2, hEq]
          · have h3 : (t.2.2.1 : ℝ) ^ 2 + (t.2.2.2.1 : ℝ) ^ 2 < 549755813888 := by
              exact_mod_cast hRin.2.2
            show ((q20ToR3 t.2.2) 0) ^ 2 + ((q20ToR3 t.2.2) 1) ^ 2 < (1 / 2 : ℝ)
            rw [show (q20ToR3 t.2.2) 0 = (t.2.2.1 : ℝ) / 1048576 from hMkR3_0 _ _ _,
                show (q20ToR3 t.2.2) 1 = (t.2.2.2.1 : ℝ) / 1048576 from hMkR3_1 _ _ _]
            have hEq : ((t.2.2.1 : ℝ) / 1048576) ^ 2 + ((t.2.2.2.1 : ℝ) / 1048576) ^ 2 =
                ((t.2.2.1 : ℝ) ^ 2 + (t.2.2.2.1 : ℝ) ^ 2) / 1099511627776 := by ring
            linarith only [h3, hEq]
        · rw [convex_iff_forall_pos]
          intro u hu v hv α β hα hβ hαβ
          show ((α • u + β • v) 0) ^ 2 + ((α • u + β • v) 1) ^ 2 < (1 / 2 : ℝ)
          rw [hLin_apply, hLin_apply]
          have hu' : (u 0) ^ 2 + (u 1) ^ 2 < (1 / 2 : ℝ) := hu
          have hv' : (v 0) ^ 2 + (v 1) ^ 2 < (1 / 2 : ℝ) := hv
          have hβ_eq : β = 1 - α := by linarith only [hαβ]
          have hId : α * ((u 0) ^ 2 + (u 1) ^ 2) + β * ((v 0) ^ 2 + (v 1) ^ 2) -
              ((α * u 0 + β * v 0) ^ 2 + (α * u 1 + β * v 1) ^ 2) =
              α * β * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
            rw [hβ_eq]; ring
          have hNonneg : 0 ≤ α * β * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by positivity
          have h1 : α * ((u 0) ^ 2 + (u 1) ^ 2) < α * (1 / 2 : ℝ) :=
            mul_lt_mul_of_pos_left hu' hα
          have h2 : β * ((v 0) ^ 2 + (v 1) ^ 2) < β * (1 / 2 : ℝ) :=
            mul_lt_mul_of_pos_left hv' hβ
          have h3 : α * (1 / 2 : ℝ) + β * (1 / 2 : ℝ) = (1 / 2 : ℝ) := by
            linear_combination (1 / 2 : ℝ) * hαβ
          linarith only [hId, hNonneg, h1, h2, h3]
      exact Set.disjoint_left.mpr (fun x hxH hxO => by
        have hx1 : (x 0) ^ 2 + (x 1) ^ 2 < (1 / 2 : ℝ) := hSub hxH
        have hx2 : (1 / 2 : ℝ) ≤ (x 0) ^ 2 + (x 1) ^ 2 := hxO.1
        linarith only [hx1, hx2])
    · set m : ℤ := min (a.1 * t.1.1 + a.2 * t.1.2.1)
                       (min (a.1 * t.2.1.1 + a.2 * t.2.1.2.1) (a.1 * t.2.2.1 + a.2 * t.2.2.2.1))
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast ha.1
      have hm_sq : 81 * ((a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2) * (1048576 : ℝ) ^ 2 < 64 * (m : ℝ) ^ 2 := by
        exact_mod_cast ha.2
      have hSub : hull3 t ⊆ {w : R3 | (m : ℝ) / 1048576 ≤ (a.1 : ℝ) * w 0 + (a.2 : ℝ) * w 1} := by
        apply convexHull_min
        · rintro w (rfl | rfl | rfl)
          · have hm1 : m ≤ a.1 * t.1.1 + a.2 * t.1.2.1 := min_le_left _ _
            have hm1R : (m : ℝ) ≤ (a.1 : ℝ) * (t.1.1 : ℝ) + (a.2 : ℝ) * (t.1.2.1 : ℝ) := by
              exact_mod_cast hm1
            show (m : ℝ) / 1048576 ≤ (a.1 : ℝ) * (q20ToR3 t.1) 0 + (a.2 : ℝ) * (q20ToR3 t.1) 1
            rw [show (q20ToR3 t.1) 0 = (t.1.1 : ℝ) / 1048576 from hMkR3_0 _ _ _,
                show (q20ToR3 t.1) 1 = (t.1.2.1 : ℝ) / 1048576 from hMkR3_1 _ _ _]
            linarith only [hm1R]
          · have hm2 : m ≤ a.1 * t.2.1.1 + a.2 * t.2.1.2.1 :=
              le_trans (min_le_right _ _) (min_le_left _ _)
            have hm2R : (m : ℝ) ≤ (a.1 : ℝ) * (t.2.1.1 : ℝ) + (a.2 : ℝ) * (t.2.1.2.1 : ℝ) := by
              exact_mod_cast hm2
            show (m : ℝ) / 1048576 ≤ (a.1 : ℝ) * (q20ToR3 t.2.1) 0 + (a.2 : ℝ) * (q20ToR3 t.2.1) 1
            rw [show (q20ToR3 t.2.1) 0 = (t.2.1.1 : ℝ) / 1048576 from hMkR3_0 _ _ _,
                show (q20ToR3 t.2.1) 1 = (t.2.1.2.1 : ℝ) / 1048576 from hMkR3_1 _ _ _]
            linarith only [hm2R]
          · have hm3 : m ≤ a.1 * t.2.2.1 + a.2 * t.2.2.2.1 :=
              le_trans (min_le_right _ _) (min_le_right _ _)
            have hm3R : (m : ℝ) ≤ (a.1 : ℝ) * (t.2.2.1 : ℝ) + (a.2 : ℝ) * (t.2.2.2.1 : ℝ) := by
              exact_mod_cast hm3
            show (m : ℝ) / 1048576 ≤ (a.1 : ℝ) * (q20ToR3 t.2.2) 0 + (a.2 : ℝ) * (q20ToR3 t.2.2) 1
            rw [show (q20ToR3 t.2.2) 0 = (t.2.2.1 : ℝ) / 1048576 from hMkR3_0 _ _ _,
                show (q20ToR3 t.2.2) 1 = (t.2.2.2.1 : ℝ) / 1048576 from hMkR3_1 _ _ _]
            linarith only [hm3R]
        · rw [convex_iff_forall_pos]
          intro u hu v hv α β hα hβ hαβ
          show (m : ℝ) / 1048576 ≤ (a.1 : ℝ) * (α • u + β • v) 0 + (a.2 : ℝ) * (α • u + β • v) 1
          rw [hLin_apply, hLin_apply]
          have h1 : α * ((m : ℝ) / 1048576) ≤ α * ((a.1 : ℝ) * u 0 + (a.2 : ℝ) * u 1) :=
            mul_le_mul_of_nonneg_left hu (le_of_lt hα)
          have h2 : β * ((m : ℝ) / 1048576) ≤ β * ((a.1 : ℝ) * v 0 + (a.2 : ℝ) * v 1) :=
            mul_le_mul_of_nonneg_left hv (le_of_lt hβ)
          have h3 : (a.1 : ℝ) * (α * u 0 + β * v 0) + (a.2 : ℝ) * (α * u 1 + β * v 1) =
              α * ((a.1 : ℝ) * u 0 + (a.2 : ℝ) * u 1) + β * ((a.1 : ℝ) * v 0 + (a.2 : ℝ) * v 1) := by
            ring
          have h4 : α * ((m : ℝ) / 1048576) + β * ((m : ℝ) / 1048576) = (m : ℝ) / 1048576 := by
            linear_combination ((m : ℝ) / 1048576) * hαβ
          linarith only [h1, h2, h3, h4]
      exact Set.disjoint_left.mpr (fun x hxH hxO => by
        have hphi : (m : ℝ) / 1048576 ≤ (a.1 : ℝ) * x 0 + (a.2 : ℝ) * x 1 := hSub hxH
        set φ : ℝ := (a.1 : ℝ) * x 0 + (a.2 : ℝ) * x 1
        have h1 : (m : ℝ) ≤ 1048576 * φ := by linarith only [hphi]
        have hSq1 : (m : ℝ) * (m : ℝ) ≤ (1048576 * φ) * (1048576 * φ) :=
          mul_le_mul h1 h1 (le_of_lt hm_pos) (by linarith only [hm_pos, h1])
        have hSq1' : 64 * (m : ℝ) ^ 2 ≤ 64 * (1048576 : ℝ) ^ 2 * φ ^ 2 := by
          have hEq1 : (m : ℝ) ^ 2 = (m : ℝ) * (m : ℝ) := by ring
          have hEq2 : (1048576 : ℝ) ^ 2 * φ ^ 2 = (1048576 * φ) * (1048576 * φ) := by ring
          linarith only [hSq1, hEq1, hEq2]
        have hLag : ((a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2) * ((x 0) ^ 2 + (x 1) ^ 2) - φ ^ 2 =
            ((a.1 : ℝ) * x 1 - (a.2 : ℝ) * x 0) ^ 2 := by ring
        have hLagNN : 0 ≤ ((a.1 : ℝ) * x 1 - (a.2 : ℝ) * x 0) ^ 2 := sq_nonneg _
        have hPhiLe : φ ^ 2 ≤ ((a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2) * ((x 0) ^ 2 + (x 1) ^ 2) := by
          linarith only [hLag, hLagNN]
        have hA_nn : 0 ≤ (a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2 := by positivity
        have hxO2 : (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := hxO.2.1
        have h98 : (9 / 8 : ℝ) ^ 2 = 81 / 64 := by norm_num
        have hR_le : (x 0) ^ 2 + (x 1) ^ 2 ≤ 81 / 64 := by linarith only [hxO2, h98]
        have hMul : ((a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2) * ((x 0) ^ 2 + (x 1) ^ 2) ≤
            ((a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2) * (81 / 64) :=
          mul_le_mul_of_nonneg_left hR_le hA_nn
        linarith only [hm_sq, hSq1', hPhiLe, hMul])
  have hBallSound : ∀ t, ballSep t = true → Disjoint (hull3 t) B_merid := by
    intro t h
    dsimp only [ballSep] at h
    simp only [List.any_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨a, _, ha⟩
    set l1 : ℤ := a.1 * (t.1.1 - 1048576) + a.2.1 * t.1.2.1 + a.2.2 * t.1.2.2
    set l2 : ℤ := a.1 * (t.2.1.1 - 1048576) + a.2.1 * t.2.1.2.1 + a.2.2 * t.2.1.2.2
    set l3 : ℤ := a.1 * (t.2.2.1 - 1048576) + a.2.1 * t.2.2.2.1 + a.2.2 * t.2.2.2.2
    set m : ℤ := min l1 (min l2 l3)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast ha.1
    have hm_sq :
        9 * ((a.1 : ℝ) ^ 2 + (a.2.1 : ℝ) ^ 2 + (a.2.2 : ℝ) ^ 2) * (1048576 : ℝ) ^ 2 <
          64 * (m : ℝ) ^ 2 := by
      exact_mod_cast ha.2
    have hSub : hull3 t ⊆
        {w : R3 | (m : ℝ) / 1048576 ≤
          (a.1 : ℝ) * (w 0 - 1) + (a.2.1 : ℝ) * w 1 + (a.2.2 : ℝ) * w 2} := by
      apply convexHull_min
      · rintro w (rfl | rfl | rfl)
        · have hm1 : m ≤ l1 := min_le_left _ _
          have hm1R : (m : ℝ) ≤ (a.1 : ℝ) * ((t.1.1 : ℝ) - 1048576) +
              (a.2.1 : ℝ) * (t.1.2.1 : ℝ) + (a.2.2 : ℝ) * (t.1.2.2 : ℝ) := by
            exact_mod_cast hm1
          show (m : ℝ) / 1048576 ≤
            (a.1 : ℝ) * ((q20ToR3 t.1) 0 - 1) + (a.2.1 : ℝ) * (q20ToR3 t.1) 1 +
              (a.2.2 : ℝ) * (q20ToR3 t.1) 2
          rw [show (q20ToR3 t.1) 0 = (t.1.1 : ℝ) / 1048576 from hMkR3_0 _ _ _,
              show (q20ToR3 t.1) 1 = (t.1.2.1 : ℝ) / 1048576 from hMkR3_1 _ _ _,
              show (q20ToR3 t.1) 2 = (t.1.2.2 : ℝ) / 1048576 from hMkR3_2 _ _ _]
          linarith only [hm1R]
        · have hm2 : m ≤ l2 := le_trans (min_le_right _ _) (min_le_left _ _)
          have hm2R : (m : ℝ) ≤ (a.1 : ℝ) * ((t.2.1.1 : ℝ) - 1048576) +
              (a.2.1 : ℝ) * (t.2.1.2.1 : ℝ) + (a.2.2 : ℝ) * (t.2.1.2.2 : ℝ) := by
            exact_mod_cast hm2
          show (m : ℝ) / 1048576 ≤
            (a.1 : ℝ) * ((q20ToR3 t.2.1) 0 - 1) + (a.2.1 : ℝ) * (q20ToR3 t.2.1) 1 +
              (a.2.2 : ℝ) * (q20ToR3 t.2.1) 2
          rw [show (q20ToR3 t.2.1) 0 = (t.2.1.1 : ℝ) / 1048576 from hMkR3_0 _ _ _,
              show (q20ToR3 t.2.1) 1 = (t.2.1.2.1 : ℝ) / 1048576 from hMkR3_1 _ _ _,
              show (q20ToR3 t.2.1) 2 = (t.2.1.2.2 : ℝ) / 1048576 from hMkR3_2 _ _ _]
          linarith only [hm2R]
        · have hm3 : m ≤ l3 := le_trans (min_le_right _ _) (min_le_right _ _)
          have hm3R : (m : ℝ) ≤ (a.1 : ℝ) * ((t.2.2.1 : ℝ) - 1048576) +
              (a.2.1 : ℝ) * (t.2.2.2.1 : ℝ) + (a.2.2 : ℝ) * (t.2.2.2.2 : ℝ) := by
            exact_mod_cast hm3
          show (m : ℝ) / 1048576 ≤
            (a.1 : ℝ) * ((q20ToR3 t.2.2) 0 - 1) + (a.2.1 : ℝ) * (q20ToR3 t.2.2) 1 +
              (a.2.2 : ℝ) * (q20ToR3 t.2.2) 2
          rw [show (q20ToR3 t.2.2) 0 = (t.2.2.1 : ℝ) / 1048576 from hMkR3_0 _ _ _,
              show (q20ToR3 t.2.2) 1 = (t.2.2.2.1 : ℝ) / 1048576 from hMkR3_1 _ _ _,
              show (q20ToR3 t.2.2) 2 = (t.2.2.2.2 : ℝ) / 1048576 from hMkR3_2 _ _ _]
          linarith only [hm3R]
      · rw [convex_iff_forall_pos]
        intro u hu v hv α β hα hβ hαβ
        show (m : ℝ) / 1048576 ≤
          (a.1 : ℝ) * ((α • u + β • v) 0 - 1) + (a.2.1 : ℝ) * (α • u + β • v) 1 +
            (a.2.2 : ℝ) * (α • u + β • v) 2
        rw [hLin_apply, hLin_apply, hLin_apply]
        have h1 : α * ((m : ℝ) / 1048576) ≤
            α * ((a.1 : ℝ) * (u 0 - 1) + (a.2.1 : ℝ) * u 1 + (a.2.2 : ℝ) * u 2) :=
          mul_le_mul_of_nonneg_left hu (le_of_lt hα)
        have h2 : β * ((m : ℝ) / 1048576) ≤
            β * ((a.1 : ℝ) * (v 0 - 1) + (a.2.1 : ℝ) * v 1 + (a.2.2 : ℝ) * v 2) :=
          mul_le_mul_of_nonneg_left hv (le_of_lt hβ)
        have hβ_eq : β = 1 - α := by linarith only [hαβ]
        have h3 : (a.1 : ℝ) * (α * u 0 + β * v 0 - 1) +
            (a.2.1 : ℝ) * (α * u 1 + β * v 1) + (a.2.2 : ℝ) * (α * u 2 + β * v 2) =
            α * ((a.1 : ℝ) * (u 0 - 1) + (a.2.1 : ℝ) * u 1 + (a.2.2 : ℝ) * u 2) +
            β * ((a.1 : ℝ) * (v 0 - 1) + (a.2.1 : ℝ) * v 1 + (a.2.2 : ℝ) * v 2) := by
          rw [hβ_eq]; ring
        have h4 : α * ((m : ℝ) / 1048576) + β * ((m : ℝ) / 1048576) = (m : ℝ) / 1048576 := by
          rw [hβ_eq]; ring
        linarith only [h1, h2, h3, h4]
    exact Set.disjoint_left.mpr (fun x hxH hxB => by
      have hpsi : (m : ℝ) / 1048576 ≤
          (a.1 : ℝ) * (x 0 - 1) + (a.2.1 : ℝ) * x 1 + (a.2.2 : ℝ) * x 2 := hSub hxH
      set u0 : ℝ := x 0 - 1
      set u1 : ℝ := x 1
      set u2 : ℝ := x 2
      set ψ : ℝ := (a.1 : ℝ) * u0 + (a.2.1 : ℝ) * u1 + (a.2.2 : ℝ) * u2
      have h1 : (m : ℝ) ≤ 1048576 * ψ := by linarith only [hpsi]
      have hSq1 : (m : ℝ) * (m : ℝ) ≤ (1048576 * ψ) * (1048576 * ψ) :=
        mul_le_mul h1 h1 (le_of_lt hm_pos) (by linarith only [hm_pos, h1])
      have hSq1' : 64 * (m : ℝ) ^ 2 ≤ 64 * (1048576 : ℝ) ^ 2 * ψ ^ 2 := by
        have hEq1 : (m : ℝ) ^ 2 = (m : ℝ) * (m : ℝ) := by ring
        have hEq2 : (1048576 : ℝ) ^ 2 * ψ ^ 2 = (1048576 * ψ) * (1048576 * ψ) := by ring
        linarith only [hSq1, hEq1, hEq2]
      have hLag : ((a.1 : ℝ) ^ 2 + (a.2.1 : ℝ) ^ 2 + (a.2.2 : ℝ) ^ 2) *
            (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) - ψ ^ 2 =
          ((a.1 : ℝ) * u1 - (a.2.1 : ℝ) * u0) ^ 2 +
          ((a.2.1 : ℝ) * u2 - (a.2.2 : ℝ) * u1) ^ 2 +
          ((a.2.2 : ℝ) * u0 - (a.1 : ℝ) * u2) ^ 2 := by ring
      have hLagNN : 0 ≤ ((a.1 : ℝ) * u1 - (a.2.1 : ℝ) * u0) ^ 2 +
          ((a.2.1 : ℝ) * u2 - (a.2.2 : ℝ) * u1) ^ 2 +
          ((a.2.2 : ℝ) * u0 - (a.1 : ℝ) * u2) ^ 2 := by positivity
      have hPsiLe : ψ ^ 2 ≤
          ((a.1 : ℝ) ^ 2 + (a.2.1 : ℝ) ^ 2 + (a.2.2 : ℝ) ^ 2) * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) := by
        linarith only [hLag, hLagNN]
      have hA_nn : 0 ≤ (a.1 : ℝ) ^ 2 + (a.2.1 : ℝ) ^ 2 + (a.2.2 : ℝ) ^ 2 := by positivity
      have hxB' : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := hxB
      have h38 : (3 / 8 : ℝ) ^ 2 = 9 / 64 := by norm_num
      have hB_le : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 ≤ 9 / 64 := by linarith only [hxB', h38]
      have hMul' : ((a.1 : ℝ) ^ 2 + (a.2.1 : ℝ) ^ 2 + (a.2.2 : ℝ) ^ 2) *
            (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) ≤
          ((a.1 : ℝ) ^ 2 + (a.2.1 : ℝ) ^ 2 + (a.2.2 : ℝ) ^ 2) * (9 / 64) :=
        mul_le_mul_of_nonneg_left hB_le hA_nn
      linarith only [hm_sq, hSq1', hPsiLe, hMul'])
  have hBoxSound : ∀ t, boxSep t = true → Disjoint (hull3 t) M_box := by
    intro t h
    dsimp only [boxSep] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ((hXlo | hXhi) | hYlo) | hYhi
    · have hSub : hull3 t ⊆ {w : R3 | w 0 < (36 / 64 : ℝ)} := by
        refine convexHull_min ?_ (hConvLt 0 (36 / 64 : ℝ))
        rintro w (rfl | rfl | rfl)
        · have h1 : (t.1.1 : ℝ) < 589824 := by exact_mod_cast hXlo.1
          show (q20ToR3 t.1) 0 < (36 / 64 : ℝ)
          rw [show (q20ToR3 t.1) 0 = (t.1.1 : ℝ) / 1048576 from hMkR3_0 _ _ _]
          linarith only [h1]
        · have h2 : (t.2.1.1 : ℝ) < 589824 := by exact_mod_cast hXlo.2.1
          show (q20ToR3 t.2.1) 0 < (36 / 64 : ℝ)
          rw [show (q20ToR3 t.2.1) 0 = (t.2.1.1 : ℝ) / 1048576 from hMkR3_0 _ _ _]
          linarith only [h2]
        · have h3 : (t.2.2.1 : ℝ) < 589824 := by exact_mod_cast hXlo.2.2
          show (q20ToR3 t.2.2) 0 < (36 / 64 : ℝ)
          rw [show (q20ToR3 t.2.2) 0 = (t.2.2.1 : ℝ) / 1048576 from hMkR3_0 _ _ _]
          linarith only [h3]
      exact Set.disjoint_left.mpr (fun x hxH hxM => by
        have hx1 : x 0 < (36 / 64 : ℝ) := hSub hxH
        have hx2 : (36 / 64 : ℝ) ≤ x 0 := hxM.1
        linarith only [hx1, hx2])
    · have hSub : hull3 t ⊆ {w : R3 | (82 / 64 : ℝ) < w 0} := by
        refine convexHull_min ?_ (hConvGt 0 (82 / 64 : ℝ))
        rintro w (rfl | rfl | rfl)
        · have h1 : (1343488 : ℝ) < (t.1.1 : ℝ) := by exact_mod_cast hXhi.1
          show (82 / 64 : ℝ) < (q20ToR3 t.1) 0
          rw [show (q20ToR3 t.1) 0 = (t.1.1 : ℝ) / 1048576 from hMkR3_0 _ _ _]
          linarith only [h1]
        · have h2 : (1343488 : ℝ) < (t.2.1.1 : ℝ) := by exact_mod_cast hXhi.2.1
          show (82 / 64 : ℝ) < (q20ToR3 t.2.1) 0
          rw [show (q20ToR3 t.2.1) 0 = (t.2.1.1 : ℝ) / 1048576 from hMkR3_0 _ _ _]
          linarith only [h2]
        · have h3 : (1343488 : ℝ) < (t.2.2.1 : ℝ) := by exact_mod_cast hXhi.2.2
          show (82 / 64 : ℝ) < (q20ToR3 t.2.2) 0
          rw [show (q20ToR3 t.2.2) 0 = (t.2.2.1 : ℝ) / 1048576 from hMkR3_0 _ _ _]
          linarith only [h3]
      exact Set.disjoint_left.mpr (fun x hxH hxM => by
        have hx1 : (82 / 64 : ℝ) < x 0 := hSub hxH
        have hx2 : x 0 ≤ (82 / 64 : ℝ) := hxM.2.1
        linarith only [hx1, hx2])
    · have hSub : hull3 t ⊆ {w : R3 | w 1 < (-5 / 64 : ℝ)} := by
        refine convexHull_min ?_ (hConvLt 1 (-5 / 64 : ℝ))
        rintro w (rfl | rfl | rfl)
        · have h1 : (t.1.2.1 : ℝ) < -81920 := by exact_mod_cast hYlo.1
          show (q20ToR3 t.1) 1 < (-5 / 64 : ℝ)
          rw [show (q20ToR3 t.1) 1 = (t.1.2.1 : ℝ) / 1048576 from hMkR3_1 _ _ _]
          linarith only [h1]
        · have h2 : (t.2.1.2.1 : ℝ) < -81920 := by exact_mod_cast hYlo.2.1
          show (q20ToR3 t.2.1) 1 < (-5 / 64 : ℝ)
          rw [show (q20ToR3 t.2.1) 1 = (t.2.1.2.1 : ℝ) / 1048576 from hMkR3_1 _ _ _]
          linarith only [h2]
        · have h3 : (t.2.2.2.1 : ℝ) < -81920 := by exact_mod_cast hYlo.2.2
          show (q20ToR3 t.2.2) 1 < (-5 / 64 : ℝ)
          rw [show (q20ToR3 t.2.2) 1 = (t.2.2.2.1 : ℝ) / 1048576 from hMkR3_1 _ _ _]
          linarith only [h3]
      exact Set.disjoint_left.mpr (fun x hxH hxM => by
        have hx1 : x 1 < (-5 / 64 : ℝ) := hSub hxH
        have hx2 : (-5 / 64 : ℝ) ≤ x 1 := hxM.2.2.1
        linarith only [hx1, hx2])
    · have hSub : hull3 t ⊆ {w : R3 | (1 / 64 : ℝ) < w 1} := by
        refine convexHull_min ?_ (hConvGt 1 (1 / 64 : ℝ))
        rintro w (rfl | rfl | rfl)
        · have h1 : (16384 : ℝ) < (t.1.2.1 : ℝ) := by exact_mod_cast hYhi.1
          show (1 / 64 : ℝ) < (q20ToR3 t.1) 1
          rw [show (q20ToR3 t.1) 1 = (t.1.2.1 : ℝ) / 1048576 from hMkR3_1 _ _ _]
          linarith only [h1]
        · have h2 : (16384 : ℝ) < (t.2.1.2.1 : ℝ) := by exact_mod_cast hYhi.2.1
          show (1 / 64 : ℝ) < (q20ToR3 t.2.1) 1
          rw [show (q20ToR3 t.2.1) 1 = (t.2.1.2.1 : ℝ) / 1048576 from hMkR3_1 _ _ _]
          linarith only [h2]
        · have h3 : (16384 : ℝ) < (t.2.2.2.1 : ℝ) := by exact_mod_cast hYhi.2.2
          show (1 / 64 : ℝ) < (q20ToR3 t.2.2) 1
          rw [show (q20ToR3 t.2.2) 1 = (t.2.2.2.1 : ℝ) / 1048576 from hMkR3_1 _ _ _]
          linarith only [h3]
      exact Set.disjoint_left.mpr (fun x hxH hxM => by
        have hx1 : (1 / 64 : ℝ) < x 1 := hSub hxH
        have hx2 : x 1 ≤ (1 / 64 : ℝ) := hxM.2.2.2.1
        linarith only [hx1, hx2])
  have hIdxDisj : ∀ i : Fin 112,
      Disjoint (hull3 (edgeTri i.val)) (rbgInitAvoid3 ∪ rInTorus3 ∪ meridianCorridor3) ∧
      Disjoint (hull3 (cornerTriZ i.val)) (rbgInitAvoid3 ∪ rInTorus3 ∪ meridianCorridor3) := by
    intro i
    have hi_mem : i.val ∈ List.range 112 := List.mem_range.mpr i.isLt
    have h_i := (List.all_eq_true.mp hAllOk) i.val hi_mem
    simp only [Bool.and_eq_true] at h_i
    rcases h_i with ⟨⟨⟨⟨⟨hEA, hEB⟩, hEX⟩, hCA⟩, hCB⟩, hCX⟩
    have hE : Disjoint (hull3 (edgeTri i.val)) (Ω_ann ∪ B_merid ∪ M_box) :=
      Disjoint.union_right (Disjoint.union_right (hAnnSound _ hEA) (hBallSound _ hEB))
        (hBoxSound _ hEX)
    have hC : Disjoint (hull3 (cornerTriZ i.val)) (Ω_ann ∪ B_merid ∪ M_box) :=
      Disjoint.union_right (Disjoint.union_right (hAnnSound _ hCA) (hBallSound _ hCB))
        (hBoxSound _ hCX)
    exact ⟨Disjoint.mono_right hObsSub hE, Disjoint.mono_right hObsSub hC⟩
  have hQlen : frame6BlueQ256.length = 112 := rfl
  have hVlen : frame6BlueVerts.length = 112 := by
    unfold frame6BlueVerts; rw [List.length_map]; exact hQlen
  have hVne : frame6BlueVerts.length ≠ 0 := by omega
  have hVertEq : ∀ (idx : ℕ) (h : idx < frame6BlueVerts.length),
      frame6BlueVerts[idx]'h = q256ToR3 (frame6BlueQ256.getD idx (0, 0, 0)) := by
    intro idx h
    have hQ : idx < frame6BlueQ256.length := by omega
    simp only [frame6BlueVerts, List.getElem_map, List.getD_eq_getElem _ _ hQ]
  have hPlEval : ∀ (t : ℝ) (q : ℤ) (idx : ℕ) (α : ℝ),
      Int.floor (t / 112) = q →
      Int.floor (t - 112 * (q : ℝ)) = (idx : ℤ) →
      (t - 112 * (q : ℝ)) - (idx : ℝ) = α →
      plCurve frame6BlueVerts t =
        (1 - α) • q256ToR3 (frame6BlueQ256.getD (idx % 112) (0, 0, 0)) +
          α • q256ToR3 (frame6BlueQ256.getD ((idx + 1) % 112) (0, 0, 0)) := by
    intro t q idx α hq hidx hα
    unfold plCurve
    rw [dite_eq_right_of_eq_false (eq_false hVne)]
    dsimp only
    simp only [hVertEq, hVlen]
    push_cast at hq hidx hα ⊢
    rw [hq, hidx, Int.toNat_natCast, hα]
  have hPolySub : plPolyImage frame6BlueVerts ⊆ ⋃ i : Fin 112, hull3 (edgeTri i.val) := by
    rintro x ⟨t, ht, rfl⟩
    have ht0 : 0 ≤ t := ht.1
    have ht112 : t < 112 := by rw [hVlen] at ht; exact ht.2
    have hfl_div : Int.floor (t / 112) = 0 :=
      Int.floor_eq_iff.mpr ⟨by norm_num; linarith only [ht0], by norm_num; linarith only [ht112]⟩
    set z : ℤ := Int.floor t
    have hz0 : 0 ≤ z := Int.floor_nonneg.mpr ht0
    have hz112 : z < 112 := Int.floor_lt.mpr (by norm_num; exact ht112)
    set idx : ℕ := z.toNat
    have hidx_z : (idx : ℤ) = z := Int.toNat_of_nonneg hz0
    have hidx_lt : idx < 112 := by omega
    have hfl_s : Int.floor (t - 112 * ((0 : ℤ) : ℝ)) = (idx : ℤ) := by
      simp only [Int.cast_zero, mul_zero, sub_zero, hidx_z]
      rfl
    have hα_eq : (t - 112 * ((0 : ℤ) : ℝ)) - (idx : ℝ) = t - (idx : ℝ) := by ring
    rw [hPlEval t 0 idx (t - (idx : ℝ)) hfl_div hfl_s hα_eq,
        Nat.mod_eq_of_lt hidx_lt, hV_mid, hV_mid]
    have hα0 : 0 ≤ t - (idx : ℝ) := by
      have h1 : (z : ℝ) ≤ t := Int.floor_le t
      have h2 : (idx : ℝ) = (z : ℝ) := by exact_mod_cast hidx_z
      linarith only [h1, h2]
    have hα1 : 0 ≤ 1 - (t - (idx : ℝ)) := by
      have h1 : t < (z : ℝ) + 1 := Int.lt_floor_add_one t
      have h2 : (idx : ℝ) = (z : ℝ) := by exact_mod_cast hidx_z
      linarith only [h1, h2]
    refine Set.mem_iUnion.mpr ⟨⟨idx, hidx_lt⟩, ?_⟩
    have hP_mem : q20ToR3 (edgeTri idx).1 ∈ hull3 (edgeTri idx) :=
      subset_convexHull ℝ _ (Set.mem_insert _ _)
    have hQ_mem : q20ToR3 (edgeTri idx).2.2 ∈ hull3 (edgeTri idx) :=
      subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    exact convex_convexHull ℝ _ hP_mem hQ_mem hα1 hα0 (by ring)
  have hCornerEq : ∀ k : Fin frame6BlueVerts.length,
      cornerTri frame6BlueVerts (1 / 4096 : ℝ) k = hull3 (cornerTriZ k.val) := by
    intro k
    rcases k with ⟨m, hm_vlen⟩
    have hm_lt : m < 112 := by omega
    change cornerTri frame6BlueVerts (1 / 4096 : ℝ) ⟨m, hm_vlen⟩ = hull3 (cornerTriZ m)
    have hIn : plCurve frame6BlueVerts ((m : ℝ) - (1 / 4096 : ℝ)) =
        q20ToR3 (cornerTriZ m).1 := by
      rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
      · rw [hm0]
        have hfl_div : Int.floor ((((0 : ℕ) : ℝ) - (1 / 4096 : ℝ)) / 112) = -1 :=
          Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
        have hfl_s : Int.floor ((((0 : ℕ) : ℝ) - (1 / 4096 : ℝ)) -
            112 * ((-1 : ℤ) : ℝ)) = (111 : ℤ) :=
          Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
        have hα_eq : ((((0 : ℕ) : ℝ) - (1 / 4096 : ℝ)) -
            112 * ((-1 : ℤ) : ℝ)) - ((111 : ℕ) : ℝ) = (4095 / 4096 : ℝ) := by norm_num
        rw [hPlEval _ (-1) 111 (4095 / 4096 : ℝ) hfl_div hfl_s hα_eq]
        have hm1 : 111 % 112 = (0 + 111) % 112 := rfl
        have hm2 : (111 + 1) % 112 = 0 := rfl
        rw [hm1, hm2, hV_in]
      · set r : ℕ := m - 1
        have hm_r : m = r + 1 := by omega
        have ht_eq : (m : ℝ) - (1 / 4096 : ℝ) = (r : ℝ) + (4095 / 4096 : ℝ) := by
          rw [hm_r]; push_cast; ring
        have hfl_div : Int.floor (((m : ℝ) - (1 / 4096 : ℝ)) / 112) = 0 := by
          rw [ht_eq]
          have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
          have hr_le : (r : ℝ) ≤ 110 := by exact_mod_cast (show r ≤ 110 by omega)
          exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith only [hr_nonneg],
                                      by push_cast; linarith only [hr_le]⟩
        have hfl_s : Int.floor (((m : ℝ) - (1 / 4096 : ℝ)) - 112 * ((0 : ℤ) : ℝ)) = (r : ℤ) := by
          simp only [Int.cast_zero, mul_zero, sub_zero, ht_eq]
          exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith only, by push_cast; linarith only⟩
        have hα_eq : (((m : ℝ) - (1 / 4096 : ℝ)) - 112 * ((0 : ℤ) : ℝ)) - (r : ℝ) =
            (4095 / 4096 : ℝ) := by
          rw [ht_eq]; ring
        rw [hPlEval _ 0 r (4095 / 4096 : ℝ) hfl_div hfl_s hα_eq]
        have hm1 : r % 112 = (m + 111) % 112 := by omega
        have hm2 : (r + 1) % 112 = m := by omega
        rw [hm1, hm2, hV_in]
    have hMid : frame6BlueVerts[m]'hm_vlen = q20ToR3 (cornerTriZ m).2.1 := by
      rw [hVertEq, hV_mid]
    have hOut : plCurve frame6BlueVerts ((m : ℝ) + (1 / 4096 : ℝ)) =
        q20ToR3 (cornerTriZ m).2.2 := by
      have hfl_div : Int.floor (((m : ℝ) + (1 / 4096 : ℝ)) / 112) = 0 := by
        have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hm_le : (m : ℝ) ≤ 111 := by exact_mod_cast (show m ≤ 111 by omega)
        exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith only [hm_nonneg],
                                    by push_cast; linarith only [hm_le]⟩
      have hfl_s : Int.floor (((m : ℝ) + (1 / 4096 : ℝ)) - 112 * ((0 : ℤ) : ℝ)) = (m : ℤ) := by
        simp only [Int.cast_zero, mul_zero, sub_zero]
        exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith only, by push_cast; linarith only⟩
      have hα_eq : (((m : ℝ) + (1 / 4096 : ℝ)) - 112 * ((0 : ℤ) : ℝ)) - (m : ℝ) =
          (1 / 4096 : ℝ) := by ring
      rw [hPlEval _ 0 m (1 / 4096 : ℝ) hfl_div hfl_s hα_eq,
          Nat.mod_eq_of_lt hm_lt, hV_out]
    unfold cornerTri
    dsimp only
    rw [hIn, hMid, hOut]
  refine ⟨?_, ?_⟩
  · exact Disjoint.mono_left hPolySub (Set.disjoint_iUnion_left.mpr (fun i => (hIdxDisj i).1))
  · intro k
    rw [hCornerEq k]
    exact (hIdxDisj ⟨k.val, by omega⟩).2


theorem b6_z3_retract_to_19v_checkpoint : ∃ moves_retract : List B6Z3Move,
      b6RunZ3Moves b6StartZ3 moves_retract = some b6Waypoint19Z3 :=
by
  have hStepFast : ∀ (V : List (ℤ × ℤ × ℤ)) (mv : B6Z3Move),
      b6StepZ3Fast V mv = b6StepZ3 V mv := by
    intro V mv
    cases mv with
    | expand ia B =>
      simp only [b6StepZ3Fast, b6StepZ3, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq,
        decide_eq_true_eq]
    | contract idx =>
      simp only [b6StepZ3Fast, b6StepZ3, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq,
        Nat.beq_eq, decide_eq_true_eq]

  have hRunFast : ∀ (mvs : List B6Z3Move) (V : List (ℤ × ℤ × ℤ)),
      b6RunZ3MovesFast V mvs = b6RunZ3Moves V mvs := by
    intro mvs
    induction mvs with
    | nil =>
      intro V
      rfl
    | cons mv rest ih =>
      intro V
      simp only [b6RunZ3MovesFast, b6RunZ3Moves]
      rw [hStepFast V mv]
      cases b6StepZ3 V mv with
      | none => rfl
      | some V' => exact ih V'

  have hFastAppend : ∀ (m₁ m₂ : List B6Z3Move) (V W Z : List (ℤ × ℤ × ℤ)),
      b6RunZ3MovesFast V m₁ = some W →
      b6RunZ3MovesFast W m₂ = some Z →
      b6RunZ3MovesFast V (m₁ ++ m₂) = some Z := by
    intro m₁ m₂ V W Z h₁ h₂
    induction m₁ generalizing V with
    | nil =>
      simp only [b6RunZ3MovesFast] at h₁
      cases h₁
      simpa only [List.nil_append] using h₂
    | cons mv rest ih =>
      simp only [List.cons_append, b6RunZ3MovesFast] at h₁ ⊢
      cases hs : b6StepZ3Fast V mv with
      | none =>
        rw [hs] at h₁
        cases h₁
      | some V' =>
        rw [hs] at h₁
        exact ih V' h₁

  have hc0 : b6RunZ3MovesFast b6StartZ3 b6RetractChunk0 = some b6RetractWp1 := rfl
  have hc1 : b6RunZ3MovesFast b6RetractWp1 b6RetractChunk1 = some b6RetractWp2 := rfl
  have hc2 : b6RunZ3MovesFast b6RetractWp2 b6RetractChunk2 = some b6RetractWp3 := rfl
  have hc3 : b6RunZ3MovesFast b6RetractWp3 b6RetractChunk3 = some b6RetractWp4 := rfl
  have hc4 : b6RunZ3MovesFast b6RetractWp4 b6RetractChunk4 = some b6RetractWp5 := rfl
  have hc5 : b6RunZ3MovesFast b6RetractWp5 b6RetractChunk5 = some b6Waypoint19Z3 := rfl

  have h01 := hFastAppend b6RetractChunk0 b6RetractChunk1 b6StartZ3 b6RetractWp1 b6RetractWp2 hc0 hc1
  have h02 := hFastAppend _ b6RetractChunk2 b6StartZ3 b6RetractWp2 b6RetractWp3 h01 hc2
  have h03 := hFastAppend _ b6RetractChunk3 b6StartZ3 b6RetractWp3 b6RetractWp4 h02 hc3
  have h04 := hFastAppend _ b6RetractChunk4 b6StartZ3 b6RetractWp4 b6RetractWp5 h03 hc4
  have h05 := hFastAppend _ b6RetractChunk5 b6StartZ3 b6RetractWp5 b6Waypoint19Z3 h04 hc5
  rw [hRunFast] at h05
  exact ⟨_, h05⟩


theorem b6_z3_vogel_and_b5_markov_to_mirror : (∃ moves_vogel : List B6Z3Move,
      b6RunZ3Moves b6Waypoint19Z3 moves_vogel = some b6PreRevEndZ3) ∧
    (∃ moves_markov : List B6Z3Move,
      b6RunZ3Moves b6PreRevEndZ3.reverse moves_markov = some b6MirrorModelZ3) :=
by
  have hAppend : ∀ {m₁ m₂ : List B6Z3Move} {V W Z : List (ℤ × ℤ × ℤ)},
      b6RunZ3Moves V m₁ = some W →
      b6RunZ3Moves W m₂ = some Z →
      b6RunZ3Moves V (m₁ ++ m₂) = some Z := by
    intro m₁ m₂ V W Z h₁ h₂
    induction m₁ generalizing V with
    | nil =>
      rw [List.nil_append]
      unfold b6RunZ3Moves at h₁
      cases h₁
      exact h₂
    | cons mv rest ih =>
      rw [List.cons_append]
      unfold b6RunZ3Moves at h₁ ⊢
      cases hStep : b6StepZ3 V mv with
      | none =>
        rw [hStep] at h₁
        cases h₁
      | some V' =>
        rw [hStep] at h₁
        exact ih h₁
  have hp0 : b6RunZ3Moves b6Waypoint19Z3 b6VogelPruned_p0 = some b6VogelW1Z3 := rfl
  have hp1 : b6RunZ3Moves b6VogelW1Z3 b6VogelPruned_p1 = some b6VogelW2Z3 := rfl
  have hp2 : b6RunZ3Moves b6VogelW2Z3 b6VogelPruned_p2 = some b6VogelMidZ3 := rfl
  have hp3 : b6RunZ3Moves b6VogelMidZ3 b6VogelPruned_p3 = some b6VogelW4Z3 := rfl
  have hp4 : b6RunZ3Moves b6VogelW4Z3 b6VogelPruned_p4 = some b6VogelW5Z3 := rfl
  have hp5 : b6RunZ3Moves b6VogelW5Z3 b6VogelPruned_p5 = some b6PreRevEndZ3 := rfl
  have hMarkov : b6RunZ3Moves b6PreRevEndZ3.reverse b6MarkovPruned_c0 = some b6MirrorModelZ3 := rfl
  have hVogel : b6RunZ3Moves b6Waypoint19Z3
      (b6VogelPruned_p0 ++ (b6VogelPruned_p1 ++ (b6VogelPruned_p2 ++
        (b6VogelPruned_p3 ++ (b6VogelPruned_p4 ++ b6VogelPruned_p5))))) =
      some b6PreRevEndZ3 :=
    hAppend hp0 (hAppend hp1 (hAppend hp2 (hAppend hp3 (hAppend hp4 hp5))))
  exact ⟨⟨_, hVogel⟩, ⟨b6MarkovPruned_c0, hMarkov⟩⟩


theorem frame6_blue_delta_equiv_mirror_model (hSimp6 : IsSimplePoly frame6BlueVerts)
    (hSimpMir : IsSimplePoly b6MirrorModelVerts) :
    ∃ P_b6 P_mir : PLKnot,
      P_b6.vertices = frame6BlueVerts ∧
      P_mir.vertices = b6MirrorModelVerts ∧
      PLDeltaEquiv P_b6 P_mir :=
by
  
  
  
  have hPosAff : ∃ A_init : R3 →ᵃ[ℝ] R3,
      0 < LinearMap.det A_init.linear ∧
      frame6BlueVerts.map A_init = b6StartZ3.map b6Z3ToR3 := by
    let M₀ : Matrix (Fin 3) (Fin 3) ℝ :=
      !![18432, 5120, -4096;
         20480, -4096, 10240;
         -17408, -12288, -24576]
    let e := EuclideanSpace.equiv (Fin 3) ℝ
    let eSymm : (Fin 3 → ℝ) ≃ₗ[ℝ] R3 := e.symm.toLinearEquiv
    let L₀ : R3 →ₗ[ℝ] R3 :=
      eSymm.toLinearMap.comp ((Matrix.toLin' M₀).comp eSymm.symm.toLinearMap)
    let b₀ : R3 := BraidClosure.mkR3 (-4000) (-12400) 13000
    let A_init : R3 →ᵃ[ℝ] R3 := L₀.toAffineMap + AffineMap.const ℝ R3 b₀
    refine ⟨A_init, ?_, ?_⟩
    · have hLin : A_init.linear = L₀ := by
        ext x i; simp [A_init]
      rw [hLin]
      dsimp only [L₀]
      rw [LinearMap.det_conj (Matrix.toLin' M₀) eSymm, LinearMap.det_toLin', Matrix.det_fin_three]
      norm_num [M₀]
    · unfold frame6BlueVerts b6StartZ3
      rw [List.map_map, List.map_map]
      congr 1
      funext q
      ext i
      fin_cases i <;>
        simp [A_init, L₀, eSymm, e, M₀, b₀, q256ToR3, b6Z3ToR3, b6InitAffZ3,
          BraidClosure.mkR3, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three] <;>
        ring

  
  
  
  have hRotInv : ∀ {α : Type} (W : List α) (k : ℕ),
      let Z := W.drop k ++ W.take k
      Z.drop (W.length - k) ++ Z.take (W.length - k) = W := by
    intro α W k Z
    have h1 : (W.drop k).length = W.length - k := List.length_drop
    dsimp only [Z]
    rw [List.drop_left' h1, List.take_left' h1, List.take_append_drop]

  have hListExpand : ∀ {α : Type} (L : List α) (ia : ℕ) (B : α),
      3 ≤ L.length → ia < L.length →
      let U := L.drop ia ++ L.take ia
      let W := L.take (ia + 1) ++ [B] ++ L.drop (ia + 1)
      W.length = L.length + 1 ∧
      ∃ (A C : α) (R : List α),
        U = A :: C :: R ∧
        W.drop ia ++ W.take ia = A :: B :: C :: R := by
    intro α L ia B h3 hia U W
    have hWlen : W.length = L.length + 1 := by
      simp [W, List.length_take, List.length_drop]; omega
    refine ⟨hWlen, ?_⟩
    by_cases hlt : ia + 1 < L.length
    · let A := L[ia]'hia
      let C := L[ia + 1]'hlt
      let R := L.drop (ia + 2) ++ L.take ia
      refine ⟨A, C, R, ?_, ?_⟩
      · dsimp only [U, A, C, R]
        rw [List.drop_eq_getElem_cons hia, List.drop_eq_getElem_cons hlt]
        rfl
      · have htake : L.take (ia + 1) = L.take ia ++ [A] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hia]; rfl
        have hdrop : L.drop (ia + 1) = C :: L.drop (ia + 2) :=
          List.drop_eq_getElem_cons hlt
        have hWeq : W = L.take ia ++ (A :: B :: C :: L.drop (ia + 2)) := by
          dsimp only [W]
          rw [htake, hdrop]
          simp [List.append_assoc]
        have hlen_ia : (L.take ia).length = ia := by simp [List.length_take]; omega
        rw [hWeq, List.drop_left' hlen_ia, List.take_left' hlen_ia]
        rfl
    · have hia1 : ia + 1 = L.length := by omega
      let A := L[ia]'hia
      have hdrop_ia : L.drop ia = [A] := by
        rw [List.drop_eq_getElem_cons hia, hia1, List.drop_length]
      have htake_len : (L.take ia).length = ia := by simp [List.length_take]; omega
      have htake_ne : L.take ia ≠ [] := by
        intro hnil; rw [hnil] at htake_len; simp at htake_len; omega
      obtain ⟨C, R, hCR⟩ := List.exists_cons_of_ne_nil htake_ne
      refine ⟨A, C, R, ?_, ?_⟩
      · dsimp only [U]; rw [hdrop_ia, hCR]; rfl
      · have hWeq : W = (C :: R) ++ [A, B] := by
          dsimp only [W]
          rw [hia1, List.take_length, List.drop_length, List.append_nil]
          conv_lhs => rw [← List.take_append_drop ia L]
          rw [hCR, hdrop_ia]
          simp [List.append_assoc]
        have hCR_len : (C :: R).length = ia := by rw [← hCR, htake_len]
        rw [hWeq, List.drop_left' hCR_len, List.take_left' hCR_len]
        rfl

  have hListContract' : ∀ {α : Type} (L : List α) (idx : ℕ) (h4 : 4 ≤ L.length)
      (hidx : idx < L.length),
      let B := L[idx]'hidx
      let L_small := L.take idx ++ L.drop (idx + 1)
      let m := L.length - 1
      let rot := if idx = 0 then m - 1 else idx - 1
      let rot_big := if idx = 0 then L.length - 1 else idx - 1
      L_small.length = m ∧ rot ≤ m ∧ rot_big ≤ L.length ∧
      ∃ (A C : α) (R : List α),
        L_small.drop rot ++ L_small.take rot = A :: C :: R ∧
        L.drop rot_big ++ L.take rot_big = A :: B :: C :: R := by
    intro α L idx h4 hidx B L_small m rot rot_big
    have hLs_len : L_small.length = m := by
      simp [L_small, m, List.length_take, List.length_drop]; omega
    have hrot_le : rot ≤ m := by dsimp [rot]; split_ifs <;> omega
    have hrot_big_le : rot_big ≤ L.length := by dsimp [rot_big]; split_ifs <;> omega
    refine ⟨hLs_len, hrot_le, hrot_big_le, ?_⟩
    by_cases h0 : idx = 0
    · subst h0
      have hd0 : L = B :: L_small := by
        simpa [B, L_small] using List.drop_eq_getElem_cons hidx
      have hrot_val : rot = m - 1 := by simp [rot]
      have hrot_big_val : rot_big = m := by simp [rot_big, m]
      have hm1 : m - 1 < L_small.length := by omega
      let A := L_small[m - 1]'hm1
      have hLs_drop : L_small.drop (m - 1) = [A] := by
        rw [List.drop_eq_getElem_cons hm1]
        have hm_eq : m - 1 + 1 = L_small.length := by omega
        rw [hm_eq, List.drop_length]
      have hLs_take_len : (L_small.take (m - 1)).length = m - 1 := by
        simp [List.length_take]; omega
      have hLs_take_ne : L_small.take (m - 1) ≠ [] := by
        intro hnil; rw [hnil] at hLs_take_len; simp at hLs_take_len; omega
      obtain ⟨C, R, hCR⟩ := List.exists_cons_of_ne_nil hLs_take_ne
      refine ⟨A, C, R, ?_, ?_⟩
      · rw [hrot_val, hLs_drop, hCR]; rfl
      · have hLs_eq : L_small = (C :: R) ++ [A] := by
          conv_lhs => rw [← List.take_append_drop (m - 1) L_small]
          rw [hCR, hLs_drop]
        have hLeq : L = (B :: C :: R) ++ [A] := by rw [hd0, hLs_eq]; rfl
        have hCR_len : (C :: R).length = m - 1 := by rw [← hCR, hLs_take_len]
        have hBCR_len : (B :: C :: R).length = rot_big := by
          rw [hrot_big_val]
          simp only [List.length_cons] at hCR_len ⊢
          omega
        rw [hLeq, List.drop_left' hBCR_len, List.take_left' hBCR_len]
        rfl
    · let ia := idx - 1
      have hia1 : ia + 1 = idx := by omega
      have hia_lt : ia < L_small.length := by omega
      have h3_Ls : 3 ≤ L_small.length := by omega
      have htake_len : (L.take idx).length = ia + 1 := by simp [List.length_take]; omega
      have hL_from_Ls : L_small.take (ia + 1) ++ [B] ++ L_small.drop (ia + 1) = L := by
        dsimp only [L_small, B]
        rw [List.take_left' htake_len, List.drop_left' htake_len]
        conv_rhs => rw [← List.take_append_drop idx L]
        rw [List.drop_eq_getElem_cons hidx]
        simp
      obtain ⟨_, A, C, R, hU, hW⟩ := hListExpand L_small ia B h3_Ls hia_lt
      rw [hL_from_Ls] at hW
      have hrot_val : rot = ia := by simp [rot, h0, ia]
      have hrot_big_val : rot_big = ia := by simp [rot_big, h0, ia]
      rw [hrot_val, hrot_big_val]
      exact ⟨A, C, R, hU, hW⟩

  let ellZ (n : ℤ × ℤ × ℤ) : R3 →ₗ[ℝ] ℝ := {
    toFun := fun x => (n.1 : ℝ) * x 0 + (n.2.1 : ℝ) * x 1 + (n.2.2 : ℝ) * x 2
    map_add' := fun x y => by simp only [PiLp.add_apply]; ring
    map_smul' := fun r x => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  }
  have hEllZ : ∀ n p : ℤ × ℤ × ℤ, ellZ n (b6Z3ToR3 p) = (b6DotZ3 n p : ℝ) := by
    intro n p; simp [ellZ, b6Z3ToR3, BraidClosure.mkR3, b6DotZ3]

  have hNonCol : ∀ A B C : ℤ × ℤ × ℤ,
      b6CrossZ3 (b6SubZ3 B A) (b6SubZ3 C A) ≠ (0, 0, 0) →
      ¬ Collinear ℝ ({b6Z3ToR3 A, b6Z3ToR3 B, b6Z3ToR3 C} : Set R3) ∧
      b6Z3ToR3 A ≠ b6Z3ToR3 C := by
    intro A B C hCross
    have hNC : ¬ Collinear ℝ ({b6Z3ToR3 A, b6Z3ToR3 B, b6Z3ToR3 C} : Set R3) := by
      intro hCol
      have hMemA : b6Z3ToR3 A ∈ ({b6Z3ToR3 A, b6Z3ToR3 B, b6Z3ToR3 C} : Set R3) := by simp
      obtain ⟨v, hv⟩ := (collinear_iff_of_mem hMemA).mp hCol
      obtain ⟨rB, hrB⟩ := hv (b6Z3ToR3 B) (by simp)
      obtain ⟨rC, hrC⟩ := hv (b6Z3ToR3 C) (by simp)
      rw [vadd_eq_add] at hrB hrC
      have hB0 : (B.1 : ℝ) - (A.1 : ℝ) = rB * v 0 := by
        have h := congrArg (fun p : R3 => p 0) hrB; simp [b6Z3ToR3, BraidClosure.mkR3] at h; linarith
      have hB1 : (B.2.1 : ℝ) - (A.2.1 : ℝ) = rB * v 1 := by
        have h := congrArg (fun p : R3 => p 1) hrB; simp [b6Z3ToR3, BraidClosure.mkR3] at h; linarith
      have hB2 : (B.2.2 : ℝ) - (A.2.2 : ℝ) = rB * v 2 := by
        have h := congrArg (fun p : R3 => p 2) hrB; simp [b6Z3ToR3, BraidClosure.mkR3] at h; linarith
      have hC0 : (C.1 : ℝ) - (A.1 : ℝ) = rC * v 0 := by
        have h := congrArg (fun p : R3 => p 0) hrC; simp [b6Z3ToR3, BraidClosure.mkR3] at h; linarith
      have hC1 : (C.2.1 : ℝ) - (A.2.1 : ℝ) = rC * v 1 := by
        have h := congrArg (fun p : R3 => p 1) hrC; simp [b6Z3ToR3, BraidClosure.mkR3] at h; linarith
      have hC2 : (C.2.2 : ℝ) - (A.2.2 : ℝ) = rC * v 2 := by
        have h := congrArg (fun p : R3 => p 2) hrC; simp [b6Z3ToR3, BraidClosure.mkR3] at h; linarith
      let w := b6CrossZ3 (b6SubZ3 B A) (b6SubZ3 C A)
      have hw1R : (w.1 : ℝ) = 0 := by
        dsimp [w, b6CrossZ3, b6SubZ3]; push_cast; rw [hB1, hB2, hC1, hC2]; ring
      have hw2R : (w.2.1 : ℝ) = 0 := by
        dsimp [w, b6CrossZ3, b6SubZ3]; push_cast; rw [hB0, hB2, hC0, hC2]; ring
      have hw3R : (w.2.2 : ℝ) = 0 := by
        dsimp [w, b6CrossZ3, b6SubZ3]; push_cast; rw [hB0, hB1, hC0, hC1]; ring
      exact hCross (Prod.ext (Int.cast_eq_zero.mp hw1R)
        (Prod.ext (Int.cast_eq_zero.mp hw2R) (Int.cast_eq_zero.mp hw3R)))
    refine ⟨hNC, fun hEqAC => hNC ?_⟩
    have hPair : ({b6Z3ToR3 A, b6Z3ToR3 B, b6Z3ToR3 C} : Set R3) =
        ({b6Z3ToR3 A, b6Z3ToR3 B} : Set R3) := by
      rw [← hEqAC]; ext x; simp; tauto
    rw [hPair]; exact collinear_pair ℝ _ _

  have hLtZ : ∀ a b : ℤ, b6LtZ a b = true ↔ a < b := by
    intro a b
    unfold b6LtZ
    cases hd : b - a with
    | ofNat k =>
      cases k with
      | zero =>
        change (false = true) ↔ a < b
        simp only [Bool.false_eq_true, false_iff]
        have : b - a = 0 := hd; omega
      | succ m =>
        change (true = true) ↔ a < b
        simp only [true_iff]
        have : b - a = ((m + 1 : ℕ) : ℤ) := hd; omega
    | negSucc k =>
      change (false = true) ↔ a < b
      simp only [Bool.false_eq_true, false_iff]
      have : b - a = Int.negSucc k := hd; omega

  have hLeZ : ∀ a b : ℤ, b6LeZ a b = true ↔ a ≤ b := by
    intro a b
    unfold b6LeZ
    cases hd : b - a with
    | ofNat k =>
      change (true = true) ↔ a ≤ b
      simp only [true_iff]
      have : b - a = (k : ℤ) := hd; omega
    | negSucc k =>
      change (false = true) ↔ a ≤ b
      simp only [Bool.false_eq_true, false_iff]
      have : b - a = Int.negSucc k := hd; omega

  have hMaxZ_lt : ∀ a b c : ℤ, b6MaxZ a b < c ↔ a < c ∧ b < c := by
    intro a b c
    unfold b6MaxZ
    cases h : b6LtZ a b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hab : ¬ (a < b) := by rw [← hLtZ, h]; simp
      omega
    | true =>
      simp only [↓reduceIte]
      have hab : a < b := (hLtZ a b).mp h
      omega

  have hMinZ_gt : ∀ c a b : ℤ, c < b6MinZ a b ↔ c < a ∧ c < b := by
    intro c a b
    unfold b6MinZ
    cases h : b6LtZ a b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hab : ¬ (a < b) := by rw [← hLtZ, h]; simp
      omega
    | true =>
      simp only [↓reduceIte]
      have hab : a < b := (hLtZ a b).mp h
      omega

  have hSepSound : ∀ P Q A B C : ℤ × ℤ × ℤ,
      b6HasSepCovec11 P Q A B C = true →
      Disjoint (segment ℝ (b6Z3ToR3 P) (b6Z3ToR3 Q))
        (convexHull ℝ ({b6Z3ToR3 A, b6Z3ToR3 B, b6Z3ToR3 C} : Set R3)) := by
    intro P Q A B C hSep
    have hUnidir : ∀ m : ℤ × ℤ × ℤ,
        max (b6DotZ3 m P) (b6DotZ3 m Q) <
          min (b6DotZ3 m A) (min (b6DotZ3 m B) (b6DotZ3 m C)) →
        Disjoint (segment ℝ (b6Z3ToR3 P) (b6Z3ToR3 Q))
          (convexHull ℝ ({b6Z3ToR3 A, b6Z3ToR3 B, b6Z3ToR3 C} : Set R3)) := by
      intro m hm
      let c : ℝ := (max (b6DotZ3 m P) (b6DotZ3 m Q) : ℝ)
      have hConvLe : Convex ℝ {w : R3 | ellZ m w ≤ c} :=
        convex_halfSpace_le (ellZ m).isLinear c
      have hConvGt : Convex ℝ {w : R3 | c < ellZ m w} :=
        convex_halfSpace_gt (ellZ m).isLinear c
      have hPQ : ({b6Z3ToR3 P, b6Z3ToR3 Q} : Set R3) ⊆ {w : R3 | ellZ m w ≤ c} := by
        rintro w (rfl | rfl)
        · change ellZ m (b6Z3ToR3 P) ≤ c; rw [hEllZ]; dsimp [c]; exact_mod_cast le_max_left _ _
        · change ellZ m (b6Z3ToR3 Q) ≤ c; rw [hEllZ]; dsimp [c]; exact_mod_cast le_max_right _ _
      have hABC : ({b6Z3ToR3 A, b6Z3ToR3 B, b6Z3ToR3 C} : Set R3) ⊆ {w : R3 | c < ellZ m w} := by
        rintro w (rfl | rfl | rfl)
        · change c < ellZ m (b6Z3ToR3 A); rw [hEllZ]; dsimp [c]
          exact_mod_cast lt_of_lt_of_le hm (min_le_left _ _)
        · change c < ellZ m (b6Z3ToR3 B); rw [hEllZ]; dsimp [c]
          exact_mod_cast lt_of_lt_of_le hm (le_trans (min_le_right _ _) (min_le_left _ _))
        · change c < ellZ m (b6Z3ToR3 C); rw [hEllZ]; dsimp [c]
          exact_mod_cast lt_of_lt_of_le hm (le_trans (min_le_right _ _) (min_le_right _ _))
      have hSegSub : segment ℝ (b6Z3ToR3 P) (b6Z3ToR3 Q) ⊆ {w : R3 | ellZ m w ≤ c} := by
        rw [← convexHull_pair]
        exact convexHull_min hPQ hConvLe
      have hTriSub : convexHull ℝ ({b6Z3ToR3 A, b6Z3ToR3 B, b6Z3ToR3 C} : Set R3) ⊆
          {w : R3 | c < ellZ m w} := convexHull_min hABC hConvGt
      refine Set.disjoint_left.mpr (fun x hx1 hx2 => ?_)
      have h1 : ellZ m x ≤ c := hSegSub hx1
      have h2 : c < ellZ m x := hTriSub hx2
      linarith
    have hFromBidir : ∀ n : ℤ × ℤ × ℤ,
        b6SepByCovecBidir n P Q A B C = true →
        Disjoint (segment ℝ (b6Z3ToR3 P) (b6Z3ToR3 Q))
          (convexHull ℝ ({b6Z3ToR3 A, b6Z3ToR3 B, b6Z3ToR3 C} : Set R3)) := by
      intro n hn
      unfold b6SepByCovecBidir b6Sep1D at hn
      rw [Bool.or_eq_true, hLtZ, hLtZ] at hn
      rcases hn with h1 | h2
      · rw [hMaxZ_lt, hMinZ_gt, hMinZ_gt, hMinZ_gt, hMinZ_gt] at h1
        rcases h1 with ⟨⟨_, _, _⟩, _, _, _⟩
        exact hUnidir n (by omega)
      · rw [hMaxZ_lt, hMaxZ_lt, hMinZ_gt, hMinZ_gt, hMinZ_gt] at h2
        rcases h2 with ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩
        apply hUnidir (b6NegZ3 n)
        have hneg : ∀ X : ℤ × ℤ × ℤ, b6DotZ3 (b6NegZ3 n) X = -b6DotZ3 n X := by
          intro X; simp [b6DotZ3, b6NegZ3]; ring
        simp only [hneg]; omega
    unfold b6HasSepCovec11 at hSep
    dsimp only at hSep
    simp only [Bool.or_eq_true, List.any_eq_true] at hSep
    rcases hSep with ((hX | hY) | hZ) | ⟨n, _, hn⟩
    · apply hFromBidir (1, 0, 0)
      simpa [b6SepByCovecBidir, b6DotZ3] using hX
    · apply hFromBidir (0, 1, 0)
      simpa [b6SepByCovecBidir, b6DotZ3] using hY
    · apply hFromBidir (0, 0, 1)
      simpa [b6SepByCovecBidir, b6DotZ3] using hZ
    · exact hFromBidir n hn

  have hConeSound : ∀ Q Vtx X1 X2 : ℤ × ℤ × ℤ,
      b6HasConeCovec6 Q Vtx X1 X2 = true →
      segment ℝ (b6Z3ToR3 Q) (b6Z3ToR3 Vtx) ∩
        convexHull ℝ ({b6Z3ToR3 Vtx, b6Z3ToR3 X1, b6Z3ToR3 X2} : Set R3) ⊆
        {b6Z3ToR3 Vtx} := by
    intro Q Vtx X1 X2 hCone
    unfold b6HasConeCovec6 at hCone
    rw [List.any_eq_true] at hCone
    rcases hCone with ⟨n, _, hn⟩
    unfold b6ConeByCovec at hn
    simp only [Bool.and_eq_true, hLtZ, hLeZ] at hn
    rcases hn with ⟨⟨hQlt, hX1ge⟩, hX2ge⟩
    let c : ℝ := (b6DotZ3 n Vtx : ℝ)
    have hConvGe : Convex ℝ {w : R3 | c ≤ ellZ n w} :=
      convex_halfSpace_ge (ellZ n).isLinear c
    have hTriSub : convexHull ℝ ({b6Z3ToR3 Vtx, b6Z3ToR3 X1, b6Z3ToR3 X2} : Set R3) ⊆
        {w : R3 | c ≤ ellZ n w} := by
      refine convexHull_min ?_ hConvGe
      rintro w (rfl | rfl | rfl)
      · change c ≤ ellZ n (b6Z3ToR3 Vtx); rw [hEllZ]
      · change c ≤ ellZ n (b6Z3ToR3 X1); rw [hEllZ]; dsimp [c]; exact_mod_cast hX1ge
      · change c ≤ ellZ n (b6Z3ToR3 X2); rw [hEllZ]; dsimp [c]; exact_mod_cast hX2ge
    rintro x ⟨hxSeg, hxTri⟩
    have hcx : c ≤ ellZ n x := hTriSub hxTri
    rw [segment_eq_image] at hxSeg
    rcases hxSeg with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    dsimp only at hcx ⊢
    have hEval : ellZ n ((1 - θ) • b6Z3ToR3 Q + θ • b6Z3ToR3 Vtx) =
        (1 - θ) * (b6DotZ3 n Q : ℝ) + θ * c := by
      simp only [map_add, map_smul, smul_eq_mul, hEllZ, c]
    rw [hEval] at hcx
    have hQltR : (b6DotZ3 n Q : ℝ) < c := by dsimp [c]; exact_mod_cast hQlt
    have hθ_eq1 : θ = 1 := by
      by_contra hne
      have hlt1 : θ < 1 := lt_of_le_of_ne hθ1 hne
      have hmul : (1 - θ) * (b6DotZ3 n Q : ℝ) < (1 - θ) * c :=
        mul_lt_mul_of_pos_left hQltR (by linarith)
      linarith
    rw [hθ_eq1]; simp

  have hLastD : ∀ (x : ℤ × ℤ × ℤ) (rest : List (ℤ × ℤ × ℤ)),
      b6LastD (x :: rest) = (x :: rest).getD rest.length (0, 0, 0) := by
    intro x rest
    induction rest generalizing x with
    | nil => rfl
    | cons y ys ih => exact ih y

  have hChainSep : ∀ (A B C : ℤ × ℤ × ℤ) (L : List (ℤ × ℤ × ℤ)),
      b6AllChainSep A B C L = true →
      ∀ r < L.length - 1,
        b6HasSepCovec11 (L.getD r (0, 0, 0)) (L.getD (r + 1) (0, 0, 0)) A B C = true := by
    intro A B C L
    induction L with
    | nil => intro _ r hr; simp at hr
    | cons P tail ih =>
      cases tail with
      | nil => intro _ r hr; simp at hr
      | cons Q rest =>
        intro hCh r hr
        unfold b6AllChainSep at hCh
        simp only [Bool.and_eq_true] at hCh
        rcases r with _ | s
        · exact hCh.1
        · exact ih hCh.2 s (by simp only [List.length_cons] at hr ⊢; omega)

  have hValidEmpty : ∀ (U : List (ℤ × ℤ × ℤ)) (B : ℤ × ℤ × ℤ),
      b6ValidTri11Z3 U B = true →
      3 ≤ U.length ∧
      let m := U.length
      let A := U.getD 0 (0, 0, 0)
      let C := U.getD 1 (0, 0, 0)
      let U' := U.map b6Z3ToR3
      b6HasConeCovec6 (U.getD (m - 1) (0, 0, 0)) A B C = true ∧
      b6HasConeCovec6 (U.getD (2 % m) (0, 0, 0)) C A B = true ∧
      ((List.range (m - 3)).all (fun r =>
        b6HasSepCovec11 (U.getD (r + 2) (0, 0, 0)) (U.getD (r + 3) (0, 0, 0)) A B C) = true) ∧
      ¬ Collinear ℝ ({b6Z3ToR3 A, b6Z3ToR3 B, b6Z3ToR3 C} : Set R3) ∧
      b6Z3ToR3 A ≠ b6Z3ToR3 C ∧
      plEdgeUnion U' ∩ convexHull ℝ ({b6Z3ToR3 A, b6Z3ToR3 B, b6Z3ToR3 C} : Set R3) =
        segment ℝ (b6Z3ToR3 A) (b6Z3ToR3 C) := by
    intro U B hVal
    rcases U with _ | ⟨A₀, _ | ⟨C₀, _ | ⟨D₀, rest⟩⟩⟩
    · cases hVal
    · cases hVal
    · cases hVal
    · let U := A₀ :: C₀ :: D₀ :: rest
      change b6ValidTri11Z3 (A₀ :: C₀ :: D₀ :: rest) B = true at hVal
      unfold b6ValidTri11Z3 at hVal
      simp only [Bool.and_eq_true] at hVal
      rcases hVal with ⟨⟨⟨hNZ, hConeA₀⟩, hConeC₀⟩, hChain⟩
      have hCross : b6CrossZ3 (b6SubZ3 B A₀) (b6SubZ3 C₀ A₀) ≠ (0, 0, 0) := by
        intro h0; rw [h0] at hNZ; cases hNZ
      have hm3 : 3 ≤ U.length := by simp [U]
      have hLastEq : U.getD (U.length - 1) (0, 0, 0) = b6LastD (D₀ :: rest) := by
        rw [hLastD D₀ rest]
        have hlen : U.length - 1 = rest.length + 2 := by simp [U]
        rw [hlen]; rfl
      have hMod2 : U.getD (2 % U.length) (0, 0, 0) = D₀ := by
        have hlt2 : 2 < U.length := by simp [U]
        rw [Nat.mod_eq_of_lt hlt2]; rfl
      have hConeA : b6HasConeCovec6 (U.getD (U.length - 1) (0, 0, 0))
          (U.getD 0 (0, 0, 0)) B (U.getD 1 (0, 0, 0)) = true := by
        rw [hLastEq]; exact hConeA₀
      have hConeC : b6HasConeCovec6 (U.getD (2 % U.length) (0, 0, 0))
          (U.getD 1 (0, 0, 0)) (U.getD 0 (0, 0, 0)) B = true := by
        rw [hMod2]; exact hConeC₀
      have hAllSep : (List.range (U.length - 3)).all (fun r =>
          b6HasSepCovec11 (U.getD (r + 2) (0, 0, 0)) (U.getD (r + 3) (0, 0, 0))
            (U.getD 0 (0, 0, 0)) B (U.getD 1 (0, 0, 0))) = true := by
        rw [List.all_eq_true]
        intro r hr
        rw [List.mem_range] at hr
        have hr_len : r < (D₀ :: rest).length - 1 := by simp [U] at hr ⊢; omega
        exact hChainSep A₀ B C₀ (D₀ :: rest) hChain r hr_len
      refine ⟨hm3, hConeA, hConeC, hAllSep, ?_⟩
      let m := U.length
      let A := U.getD 0 (0, 0, 0)
      let C := U.getD 1 (0, 0, 0)
      let U' := U.map b6Z3ToR3
      have hU'len : U'.length = m := List.length_map _
      have hGetU' : ∀ (k : ℕ) (hk : k < U'.length),
          U'[k]'hk = b6Z3ToR3 (U.getD k (0, 0, 0)) := by
        intro k hk
        have hkU : k < U.length := by rw [hU'len] at hk; exact hk
        rw [List.getD_eq_getElem _ _ hkU]; exact List.getElem_map _
      obtain ⟨hNC, hAC_ne⟩ := hNonCol A B C hCross
      refine ⟨hNC, hAC_ne, ?_⟩
      apply Set.Subset.antisymm
      · rintro x ⟨hxEdge, hxTri⟩
        rw [plEdgeUnion, Set.mem_iUnion] at hxEdge
        rcases hxEdge with ⟨⟨jv, hjv⟩, hxj⟩
        dsimp only at hxj
        have hj_lt : jv < m := by rw [← hU'len]; exact hjv
        have hmod_lt : (jv + 1) % U'.length < U'.length :=
          Nat.mod_lt _ (Nat.zero_lt_of_lt hjv)
        rw [hGetU' jv hjv, hGetU' ((jv + 1) % U'.length) hmod_lt] at hxj
        rw [hU'len] at hxj
        by_cases hj0 : jv = 0
        · have h1m : (0 + 1) % m = 1 := Nat.mod_eq_of_lt (by omega)
          rw [hj0, h1m] at hxj; exact hxj
        · by_cases hj1 : jv = 1
          · rw [hj1] at hxj
            have hxj_symm : x ∈ segment ℝ (b6Z3ToR3 (U.getD (2 % m) (0, 0, 0))) (b6Z3ToR3 C) := by
              rw [segment_symm]; exact hxj
            have hSetEq : ({b6Z3ToR3 C, b6Z3ToR3 A, b6Z3ToR3 B} : Set R3) =
                ({b6Z3ToR3 A, b6Z3ToR3 B, b6Z3ToR3 C} : Set R3) := by
              ext z; simp; tauto
            have hxTri' : x ∈ convexHull ℝ ({b6Z3ToR3 C, b6Z3ToR3 A, b6Z3ToR3 B} : Set R3) := by
              rw [hSetEq]; exact hxTri
            have hxC : x = b6Z3ToR3 C :=
              Set.mem_singleton_iff.mp (hConeSound _ C A B hConeC ⟨hxj_symm, hxTri'⟩)
            rw [hxC]; exact right_mem_segment ℝ _ _
          · by_cases hjm1 : jv = m - 1
            · have hm_mod : (m - 1 + 1) % m = 0 := by
                have : m - 1 + 1 = m := by omega
                rw [this, Nat.mod_self]
              rw [hjm1, hm_mod] at hxj
              have hxA : x = b6Z3ToR3 A :=
                Set.mem_singleton_iff.mp (hConeSound _ A B C hConeA ⟨hxj, hxTri⟩)
              rw [hxA]; exact left_mem_segment ℝ _ _
            · let r := jv - 2
              have hr_lt : r < m - 3 := by omega
              have hr2 : jv = r + 2 := by omega
              have hr3 : (jv + 1) % m = r + 3 := by
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              rw [hr3, hr2] at hxj
              have hSepR := (List.all_eq_true.mp hAllSep) r (List.mem_range.mpr hr_lt)
              exact False.elim (Set.disjoint_left.mp (hSepSound _ _ A B C hSepR) hxj hxTri)
      · intro x hx
        refine ⟨?_, segment_subset_convexHull (by simp) (by simp) hx⟩
        rw [plEdgeUnion, Set.mem_iUnion]
        have h0 : 0 < U'.length := by omega
        refine ⟨⟨0, h0⟩, ?_⟩
        have hmod1 : (0 + 1) % U'.length = 1 := Nat.mod_eq_of_lt (by omega)
        rw [hGetU' 0 h0, hGetU' ((0 + 1) % U'.length) (Nat.mod_lt _ h0), hmod1]
        exact hx

  have hContractSimp : ∀ (A B C : ℤ × ℤ × ℤ) (R : List (ℤ × ℤ × ℤ)),
      b6ValidTri11Z3 (A :: C :: R) B = true →
      SegmentSimple ((A :: B :: C :: R).map b6Z3ToR3) →
      SegmentSimple ((A :: C :: R).map b6Z3ToR3) := by
    intro A B C R hVal hSegZ
    let U := A :: C :: R
    let Z := A :: B :: C :: R
    let U' := U.map b6Z3ToR3
    let Z' := Z.map b6Z3ToR3
    let m := U.length
    obtain ⟨hm3, hConeA, hConeC, hAllSep, _, hAC_ne, _⟩ := hValidEmpty U B hVal
    have hm3' : 3 ≤ m := hm3
    have hU'len : U'.length = m := List.length_map _
    have hZ'len : Z'.length = m + 1 := by simp [Z', Z, m, U]
    have hGetEq : ∀ {L : List R3} {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
        a = b → L[a]'ha = L[b]'hb := by
      rintro L a _ ha hb rfl; rfl
    have hU_A : U.getD 0 (0, 0, 0) = A := rfl
    have hU_C : U.getD 1 (0, 0, 0) = C := rfl
    have hGetU' : ∀ (k : ℕ) (hk : k < U'.length),
        U'[k]'hk = b6Z3ToR3 (U.getD k (0, 0, 0)) := by
      intro k hk
      have hkU : k < U.length := by rw [hU'len] at hk; exact hk
      rw [List.getD_eq_getElem _ _ hkU]; exact List.getElem_map _
    have hShiftLeft : ∀ (k : ℕ) (hkU : k < U'.length) (hkZ : k + 1 < Z'.length),
        1 ≤ k → U'[k]'hkU = Z'[k + 1]'hkZ := by
      intro k hkU hkZ hk1
      rcases k with _ | r
      · omega
      · rfl
    have hShiftRight : ∀ (k : ℕ), 1 ≤ k → k < m →
        ∀ (h1 : (k + 1) % U'.length < U'.length) (h2 : (k + 2) % Z'.length < Z'.length),
        U'[(k + 1) % U'.length]'h1 = Z'[(k + 2) % Z'.length]'h2 := by
      intro k hk1 hkm h1 h2
      by_cases hlt : k + 1 < m
      · have hm1 : (k + 1) % U'.length = k + 1 := by rw [hU'len]; exact Nat.mod_eq_of_lt hlt
        have hm2 : (k + 2) % Z'.length = k + 2 := by
          rw [hZ'len]; exact Nat.mod_eq_of_lt (by omega)
        have hk1U : k + 1 < U'.length := by omega
        have hk2Z : k + 2 < Z'.length := by omega
        rw [hGetEq h1 hk1U hm1, hGetEq h2 hk2Z hm2]
        exact hShiftLeft (k + 1) hk1U hk2Z (by omega)
      · have hk_eq : k + 1 = m := by omega
        have hm1 : (k + 1) % U'.length = 0 := by rw [hU'len, hk_eq, Nat.mod_self]
        have hm2 : (k + 2) % Z'.length = 0 := by
          rw [hZ'len]; have : k + 2 = m + 1 := by omega
          rw [this, Nat.mod_self]
        rw [hGetEq h1 (by omega) hm1, hGetEq h2 (by omega) hm2]; rfl
    rcases hSegZ with ⟨_, hZNeq, hZAdj, hZDisj⟩
    change SegmentSimple U'
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i
      have hi_m : i.val < m := by rw [← hU'len]; exact i.isLt
      by_cases hi0 : i.val = 0
      · have h0U : 0 < U'.length := by omega
        have h1U : 1 < U'.length := by omega
        have hm1 : (i.val + 1) % U'.length = 1 := by
          rw [hi0, hU'len]; exact Nat.mod_eq_of_lt (by omega)
        rw [hGetEq i.isLt h0U hi0,
            hGetEq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) h1U hm1]
        exact hAC_ne
      · have hi1_pos : 1 ≤ i.val := by omega
        let i' : Fin Z'.length := ⟨i.val + 1, by omega⟩
        rw [hShiftLeft i.val i.isLt i'.isLt hi1_pos,
            hShiftRight i.val hi1_pos hi_m
              (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
              (Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt))]
        exact hZNeq i'
    · intro i
      have hi_m : i.val < m := by rw [← hU'len]; exact i.isLt
      by_cases hi0 : i.val = 0
      · have h0U : 0 < U'.length := by omega
        have h1U : 1 < U'.length := by omega
        have h2mU : 2 % m < U'.length := by rw [hU'len]; exact Nat.mod_lt _ (by omega)
        have hm1 : (i.val + 1) % U'.length = 1 := by
          rw [hi0, hU'len]; exact Nat.mod_eq_of_lt (by omega)
        have hm2 : (i.val + 2) % U'.length = 2 % m := by rw [hi0, zero_add, hU'len]
        rw [hGetEq i.isLt h0U hi0,
            hGetEq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) h1U hm1,
            hGetEq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) h2mU hm2,
            hGetU' 0 h0U, hGetU' 1 h1U, hGetU' (2 % m) h2mU, hU_A, hU_C]
        intro x ⟨hxAC, hxCQ⟩
        have hxQC : x ∈ segment ℝ (b6Z3ToR3 (U.getD (2 % m) (0, 0, 0))) (b6Z3ToR3 C) := by
          rw [segment_symm]; exact hxCQ
        exact hConeSound _ C A B hConeC
          ⟨hxQC, segment_subset_convexHull (by simp) (by simp) hxAC⟩
      · by_cases him1 : i.val = m - 1
        · have hm1U : m - 1 < U'.length := by omega
          have h0U : 0 < U'.length := by omega
          have h1U : 1 < U'.length := by omega
          have hmod1 : (i.val + 1) % U'.length = 0 := by
            rw [him1, hU'len]; have : m - 1 + 1 = m := by omega
            rw [this, Nat.mod_self]
          have hmod2 : (i.val + 2) % U'.length = 1 := by
            rw [him1, hU'len]; have hsum : m - 1 + 2 = 1 + m := by omega
            rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hGetEq i.isLt hm1U him1,
              hGetEq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) h0U hmod1,
              hGetEq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) h1U hmod2,
              hGetU' (m - 1) hm1U, hGetU' 0 h0U, hGetU' 1 h1U, hU_A, hU_C]
          intro x ⟨hxPA, hxAC⟩
          exact hConeSound _ A B C hConeA
            ⟨hxPA, segment_subset_convexHull (by simp) (by simp) hxAC⟩
        · have hi1_pos : 1 ≤ i.val := by omega
          have hi1_lt : i.val + 1 < m := by omega
          let i' : Fin Z'.length := ⟨i.val + 1, by omega⟩
          rw [hShiftLeft i.val i.isLt i'.isLt hi1_pos,
              hShiftRight i.val hi1_pos hi_m
                (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
                (Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)),
              hShiftRight (i.val + 1) (by omega) hi1_lt
                (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
                (Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt))]
          exact hZAdj i'
    · rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hij hij1 hji1
      dsimp only at hij hij1 hji1 ⊢
      have hi_m : iv < m := by rw [← hU'len]; exact hiv
      have hj_m : jv < m := by rw [← hU'len]; exact hjv
      rw [hU'len] at hij1 hji1
      have hAgainst0 : ∀ (kv : ℕ) (hkv : kv < U'.length),
          0 ≠ kv → (0 + 1) % m ≠ kv → (kv + 1) % m ≠ 0 →
          Disjoint
            (segment ℝ (U'[0]'(by omega)) (U'[(0 + 1) % U'.length]'(Nat.mod_lt _ (by omega))))
            (segment ℝ (U'[kv]'hkv)
              (U'[(kv + 1) % U'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hkv)))) := by
        intro kv hkv hk0 hk1 hkm1
        have hk_m : kv < m := by rw [← hU'len]; exact hkv
        have h1m : (0 + 1) % m = 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1m] at hk1
        have hk_ne_m1 : kv ≠ m - 1 := by
          intro heq; apply hkm1; rw [heq]
          have : m - 1 + 1 = m := by omega
          rw [this, Nat.mod_self]
        let r := kv - 2
        have hr_lt : r < m - 3 := by omega
        have hSepR := (List.all_eq_true.mp hAllSep) r (List.mem_range.mpr hr_lt)
        have h0U : 0 < U'.length := by omega
        have h1U : 1 < U'.length := by omega
        have hmod01 : (0 + 1) % U'.length = 1 := by rw [hU'len]; exact h1m
        have hr2U : r + 2 < U'.length := by omega
        have hr3U : r + 3 < U'.length := by omega
        rw [hGetEq (Nat.mod_lt _ h0U) h1U hmod01,
            hGetEq hkv hr2U (by omega),
            hGetEq (Nat.mod_lt _ (Nat.zero_lt_of_lt hkv)) hr3U
              (by rw [hU'len, Nat.mod_eq_of_lt (by omega)]; omega),
            hGetU' 0 h0U, hGetU' 1 h1U, hGetU' (r + 2) hr2U, hGetU' (r + 3) hr3U,
            hU_A, hU_C]
        exact Disjoint.mono_left (segment_subset_convexHull (by simp) (by simp))
          (hSepSound _ _ A B C hSepR).symm
      by_cases hi0 : iv = 0
      · have h0U : 0 < U'.length := by omega
        have hmod_eq : (iv + 1) % U'.length = (0 + 1) % U'.length := by rw [hi0]
        rw [hGetEq hiv h0U hi0,
            hGetEq (Nat.mod_lt _ (Nat.zero_lt_of_lt hiv)) (Nat.mod_lt _ h0U) hmod_eq]
        exact hAgainst0 jv hjv (by omega) (by rw [← hi0]; exact hij1) (by rw [← hi0]; exact hji1)
      · by_cases hj0 : jv = 0
        · have h0U : 0 < U'.length := by omega
          have hmod_eq : (jv + 1) % U'.length = (0 + 1) % U'.length := by rw [hj0]
          rw [hGetEq hjv h0U hj0,
              hGetEq (Nat.mod_lt _ (Nat.zero_lt_of_lt hjv)) (Nat.mod_lt _ h0U) hmod_eq]
          exact (hAgainst0 iv hiv (by omega) (by rw [← hj0]; exact hji1) (by rw [← hj0]; exact hij1)).symm
        · have hi1_pos : 1 ≤ iv := by omega
          have hj1_pos : 1 ≤ jv := by omega
          let i' : Fin Z'.length := ⟨iv + 1, by omega⟩
          let j' : Fin Z'.length := ⟨jv + 1, by omega⟩
          rw [hShiftLeft iv hiv i'.isLt hi1_pos,
              hShiftRight iv hi1_pos hi_m
                (Nat.mod_lt _ (Nat.zero_lt_of_lt hiv))
                (Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)),
              hShiftLeft jv hjv j'.isLt hj1_pos,
              hShiftRight jv hj1_pos hj_m
                (Nat.mod_lt _ (Nat.zero_lt_of_lt hjv))
                (Nat.mod_lt _ (Nat.zero_lt_of_lt j'.isLt))]
          apply hZDisj i' j'
          · dsimp [i', j']; omega
          · dsimp [i', j']; rw [hZ'len]
            by_cases hlt : iv + 1 < m
            · rw [Nat.mod_eq_of_lt hlt] at hij1; rw [Nat.mod_eq_of_lt (by omega)]; omega
            · have : iv + 1 + 1 = m + 1 := by omega
              rw [this, Nat.mod_self]; omega
          · dsimp [i', j']; rw [hZ'len]
            by_cases hlt : jv + 1 < m
            · rw [Nat.mod_eq_of_lt hlt] at hji1; rw [Nat.mod_eq_of_lt (by omega)]; omega
            · have : jv + 1 + 1 = m + 1 := by omega
              rw [this, Nat.mod_self]; omega

  have hMapRot : ∀ (L : List (ℤ × ℤ × ℤ)) (k : ℕ),
      (L.drop k ++ L.take k).map b6Z3ToR3 =
        (L.map b6Z3ToR3).drop k ++ (L.map b6Z3ToR3).take k := by
    intro L k; simp [List.map_append, List.map_drop, List.map_take]

  have hStepSound : ∀ (V W : List (ℤ × ℤ × ℤ)) (mv : B6Z3Move),
      IsSimplePoly (V.map b6Z3ToR3) →
      b6StepZ3 V mv = some W →
      IsSimplePoly (W.map b6Z3ToR3) ∧
      Relation.EqvGen PLDeltaStep (V.map b6Z3ToR3) (W.map b6Z3ToR3) := by
    intro V W mv hSimpV hStep
    cases mv with
    | expand ia B =>
      unfold b6StepZ3 at hStep
      dsimp only at hStep
      split_ifs at hStep with hBounds hVal
      have ⟨h3, hia⟩ := of_decide_eq_true hBounds
      have hWeq : V.take (ia + 1) ++ [B] ++ V.drop (ia + 1) = W := Option.some.inj hStep
      obtain ⟨hWlen, A, C, R, hU_eq, hWrot_eq⟩ := hListExpand V ia B h3 hia
      rw [hWeq] at hWlen hWrot_eq
      rw [hU_eq] at hVal
      let V' := V.map b6Z3ToR3
      let W' := W.map b6Z3ToR3
      let U' := (A :: C :: R).map b6Z3ToR3
      let Z' := (A :: B :: C :: R).map b6Z3ToR3
      have hia_le : ia ≤ V'.length := by simp [V']; omega
      obtain ⟨_, _, hSimp_rot, _, hEqv_rot⟩ :=
        (pl_cyclic_and_reverse_delta_equiv V' hSimpV).2 ia hia_le
      have hRotV_eq : V'.drop ia ++ V'.take ia = U' := by
        rw [← hMapRot]; exact congrArg (List.map b6Z3ToR3) hU_eq
      have hSimpU' : IsSimplePoly U' := hRotV_eq ▸ hSimp_rot
      have hEqv_VU : Relation.EqvGen PLDeltaStep V' U' := hRotV_eq ▸ hEqv_rot
      obtain ⟨_, _, _, _, hNC, _, hEmptyEdge⟩ := hValidEmpty (A :: C :: R) B hVal
      have hEmptyPoly : plPolyImage U' ∩
          convexHull ℝ ({b6Z3ToR3 A, b6Z3ToR3 B, b6Z3ToR3 C} : Set R3) =
          segment ℝ (b6Z3ToR3 A) (b6Z3ToR3 C) := by
        rw [(pl_curve_iff_segment_simple U' hSimpU'.1).1]
        exact hEmptyEdge
      obtain ⟨_, _, _, _, hLam⟩ :=
        head_triangle_expand_uniform_valid_radius (b6Z3ToR3 A) (b6Z3ToR3 B) (b6Z3ToR3 C)
          (R.map b6Z3ToR3) hSimpU' hNC hEmptyPoly
      have hSimpZ' : IsSimplePoly Z' := by
        have h1 := (hLam 1 ⟨by norm_num, le_rfl⟩).1
        simpa [Z'] using h1
      have hElem : ElementaryTriangleExpand U' Z' :=
        ⟨[], b6Z3ToR3 A, b6Z3ToR3 B, b6Z3ToR3 C, R.map b6Z3ToR3, rfl, rfl, hNC, hEmptyPoly⟩
      have hDeltaUZ : PLDeltaStep U' Z' :=
        ⟨hSimpU', hSimpZ', Or.inr (Or.inr (Or.inl hElem))⟩
      have hRotW_eq : W'.drop ia ++ W'.take ia = Z' := by
        rw [← hMapRot]; exact congrArg (List.map b6Z3ToR3) hWrot_eq
      have hBack_le : W'.length - ia ≤ Z'.length := by
        rw [← hRotW_eq]; simp [List.length_append, List.length_drop, List.length_take]
      obtain ⟨_, _, hSimp_back, _, hEqv_back⟩ :=
        (pl_cyclic_and_reverse_delta_equiv Z' hSimpZ').2 (W'.length - ia) hBack_le
      have hBack_eq : Z'.drop (W'.length - ia) ++ Z'.take (W'.length - ia) = W' := by
        rw [← hRotW_eq]; exact hRotInv W' ia
      rw [hBack_eq] at hSimp_back hEqv_back
      exact ⟨hSimp_back, Relation.EqvGen.trans _ _ _ hEqv_VU
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hDeltaUZ) hEqv_back)⟩
    | contract idx =>
      unfold b6StepZ3 at hStep
      dsimp only at hStep
      by_cases hBounds : 4 ≤ V.length ∧ idx < V.length
      · have hBdec : decide (4 ≤ V.length ∧ idx < V.length) = true := decide_eq_true hBounds
        rcases hBounds with ⟨h4, hidx⟩
        let rot := if idx = 0 then V.length - 1 - 1 else idx - 1
        let rot_big := if idx = 0 then V.length - 1 else idx - 1
        let B := V[idx]'hidx
        let V_small := V.take idx ++ V.drop (idx + 1)
        change (if decide (4 ≤ V.length ∧ idx < V.length) = true then
            if b6ValidTri11Z3 (V_small.drop rot ++ V_small.take rot)
              (V.getD idx (0, 0, 0)) = true then some V_small else none
          else none) = some W at hStep
        rw [hBdec] at hStep
        simp only [ite_true] at hStep
        cases hVal : b6ValidTri11Z3 (V_small.drop rot ++ V_small.take rot) (V.getD idx (0, 0, 0)) with
        | false =>
          rw [hVal] at hStep
          cases hStep
        | true =>
          rw [hVal] at hStep
          simp only [ite_true] at hStep
          have hWeq : V_small = W := Option.some.inj hStep
          have hB_eq : V.getD idx (0, 0, 0) = B := List.getD_eq_getElem _ _ hidx
          rw [hB_eq, hWeq] at hVal
          obtain ⟨hWlen, hrot_le, hrot_big_le, A, C, R, hU_eq, hVrot_eq⟩ :=
            hListContract' V idx h4 hidx
          change V_small.length = _ at hWlen
          change V_small.drop rot ++ V_small.take rot = A :: C :: R at hU_eq
          change V.drop rot_big ++ V.take rot_big = A :: B :: C :: R at hVrot_eq
          rw [hWeq] at hWlen hU_eq
          rw [hU_eq] at hVal
          let V' := V.map b6Z3ToR3
          let W' := W.map b6Z3ToR3
          let U' := (A :: C :: R).map b6Z3ToR3
          let Z' := (A :: B :: C :: R).map b6Z3ToR3
          have hrb_le : rot_big ≤ V'.length := by simp [V']; exact hrot_big_le
          obtain ⟨_, _, hSimp_rot, _, hEqv_rot⟩ :=
            (pl_cyclic_and_reverse_delta_equiv V' hSimpV).2 rot_big hrb_le
          have hRotV_eq : V'.drop rot_big ++ V'.take rot_big = Z' := by
            rw [← hMapRot]; exact congrArg (List.map b6Z3ToR3) hVrot_eq
          have hSimpZ' : IsSimplePoly Z' := hRotV_eq ▸ hSimp_rot
          have hEqv_VZ : Relation.EqvGen PLDeltaStep V' Z' := hRotV_eq ▸ hEqv_rot
          have hSegZ' : SegmentSimple Z' :=
            (pl_curve_iff_segment_simple Z' hSimpZ'.1).2.1.mp hSimpZ'
          have hSegU' : SegmentSimple U' := hContractSimp A B C R hVal hSegZ'
          have hLenU' : 3 ≤ U'.length := hSegU'.1
          have hSimpU' : IsSimplePoly U' :=
            (pl_curve_iff_segment_simple U' hLenU').2.1.mpr hSegU'
          obtain ⟨_, _, _, _, hNC, _, hEmptyEdge⟩ := hValidEmpty (A :: C :: R) B hVal
          have hEmptyPoly : plPolyImage U' ∩
              convexHull ℝ ({b6Z3ToR3 A, b6Z3ToR3 B, b6Z3ToR3 C} : Set R3) =
              segment ℝ (b6Z3ToR3 A) (b6Z3ToR3 C) := by
            rw [(pl_curve_iff_segment_simple U' hLenU').1]
            exact hEmptyEdge
          have hElem : ElementaryTriangleExpand U' Z' :=
            ⟨[], b6Z3ToR3 A, b6Z3ToR3 B, b6Z3ToR3 C, R.map b6Z3ToR3, rfl, rfl, hNC, hEmptyPoly⟩
          have hDeltaZU : PLDeltaStep Z' U' :=
            ⟨hSimpZ', hSimpU', Or.inr (Or.inr (Or.inr hElem))⟩
          have hRotW_eq : W'.drop rot ++ W'.take rot = U' := by
            rw [← hMapRot]; exact congrArg (List.map b6Z3ToR3) hU_eq
          have hBack_le : W'.length - rot ≤ U'.length := by
            rw [← hRotW_eq]; simp [List.length_append, List.length_drop, List.length_take]
          obtain ⟨_, _, hSimp_back, _, hEqv_back⟩ :=
            (pl_cyclic_and_reverse_delta_equiv U' hSimpU').2 (W'.length - rot) hBack_le
          have hBack_eq : U'.drop (W'.length - rot) ++ U'.take (W'.length - rot) = W' := by
            rw [← hRotW_eq]; exact hRotInv W' rot
          rw [hBack_eq] at hSimp_back hEqv_back
          exact ⟨hSimp_back, Relation.EqvGen.trans _ _ _ hEqv_VZ
            (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hDeltaZU) hEqv_back)⟩
      · simp [hBounds] at hStep

  have hFoldSound : ∀ (mvs : List B6Z3Move) (V W : List (ℤ × ℤ × ℤ)),
      IsSimplePoly (V.map b6Z3ToR3) →
      b6RunZ3Moves V mvs = some W →
      IsSimplePoly (W.map b6Z3ToR3) ∧
      Relation.EqvGen PLDeltaStep (V.map b6Z3ToR3) (W.map b6Z3ToR3) := by
    intro mvs
    induction mvs with
    | nil =>
      intro V W hSimp hFold
      unfold b6RunZ3Moves at hFold
      cases hFold
      exact ⟨hSimp, Relation.EqvGen.refl _⟩
    | cons mv rest ih =>
      intro V W hSimp hFold
      unfold b6RunZ3Moves at hFold
      cases h1 : b6StepZ3 V mv with
      | none => rw [h1] at hFold; cases hFold
      | some V1 =>
        rw [h1] at hFold
        obtain ⟨hSimp1, hEqv1⟩ := hStepSound V V1 mv hSimp h1
        obtain ⟨hSimpW, hEqvRest⟩ := ih V1 W hSimp1 hFold
        exact ⟨hSimpW, Relation.EqvGen.trans _ _ _ hEqv1 hEqvRest⟩

  
  
  
  let P_b6 : PLKnot := ⟨frame6BlueVerts, hSimp6.1⟩
  let P_mir : PLKnot := ⟨b6MirrorModelVerts, hSimpMir.1⟩
  have hPb6_simp : P_b6.IsSimple := fun s t hs ht h => hSimp6.2 s hs t ht h
  have hPmir_simp : P_mir.IsSimple := fun s t hs ht h => hSimpMir.2 s hs t ht h

  obtain ⟨A_init, hDet, hMapEq⟩ := hPosAff
  obtain ⟨Q_start, hQ_verts, hQ_simp, hDelta0⟩ :=
    pl_gl3_pos_affine_delta_equiv P_b6 hPb6_simp A_init hDet
  have hQ_eq : Q_start.vertices = b6StartZ3.map b6Z3ToR3 := hQ_verts.trans hMapEq
  have hSimp_start : IsSimplePoly (b6StartZ3.map b6Z3ToR3) := by
    have hQ : IsSimplePoly Q_start.vertices :=
      ⟨Q_start.three_le, fun s hs t ht h => hQ_simp s t hs ht h⟩
    rwa [hQ_eq] at hQ
  have hEqv0 : Relation.EqvGen PLDeltaStep frame6BlueVerts (b6StartZ3.map b6Z3ToR3) := by
    have h := hDelta0.2.2
    change Relation.EqvGen PLDeltaStep frame6BlueVerts Q_start.vertices at h
    rwa [hQ_eq] at h

  obtain ⟨moves_retract, hRun1⟩ := b6_z3_retract_to_19v_checkpoint
  obtain ⟨hSimp_wp, hEqv1⟩ :=
    hFoldSound moves_retract b6StartZ3 b6Waypoint19Z3 hSimp_start hRun1

  obtain ⟨⟨moves_vogel, hRun2⟩, ⟨moves_markov, hRun3⟩⟩ :=
    b6_z3_vogel_and_b5_markov_to_mirror
  obtain ⟨hSimp_pre, hEqv2⟩ :=
    hFoldSound moves_vogel b6Waypoint19Z3 b6PreRevEndZ3 hSimp_wp hRun2

  obtain ⟨hSimp_rev0, _, hEqv_rev0⟩ :=
    (pl_cyclic_and_reverse_delta_equiv (b6PreRevEndZ3.map b6Z3ToR3) hSimp_pre).1
  have hRevMap : b6PreRevEndZ3.reverse.map b6Z3ToR3 = (b6PreRevEndZ3.map b6Z3ToR3).reverse :=
    List.map_reverse
  have hSimp_rev : IsSimplePoly (b6PreRevEndZ3.reverse.map b6Z3ToR3) := by
    rwa [hRevMap]
  have hEqv_rev : Relation.EqvGen PLDeltaStep
      (b6PreRevEndZ3.map b6Z3ToR3) (b6PreRevEndZ3.reverse.map b6Z3ToR3) := by
    rwa [hRevMap]

  obtain ⟨_, hEqv3⟩ :=
    hFoldSound moves_markov b6PreRevEndZ3.reverse b6MirrorModelZ3 hSimp_rev hRun3

  exact ⟨P_b6, P_mir, rfl, rfl, hPb6_simp, hPmir_simp,
    Relation.EqvGen.trans _ _ _ hEqv0
      (Relation.EqvGen.trans _ _ _ hEqv1
        (Relation.EqvGen.trans _ _ _ hEqv2
          (Relation.EqvGen.trans _ _ _ hEqv_rev hEqv3)))⟩


theorem b6_mirror_model_simple_and_projects : IsSimplePoly b6MirrorModelVerts ∧
    ProjectsPolygonalTo b6MirrorModelVerts mirrorConwayDiagram :=
by
  
  
  
  have hConvBounds : ∀ (a b α : ℝ), 0 ≤ α → α ≤ 1 →
      min a b ≤ (1 - α) * a + α * b ∧ (1 - α) * a + α * b ≤ max a b := by
    intro a b α h0 h1
    constructor
    · calc min a b = (1 - α) * min a b + α * min a b := by ring
        _ ≤ (1 - α) * a + α * b :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_left a b) (by linarith))
                     (mul_le_mul_of_nonneg_left (min_le_right a b) h0)
    · calc (1 - α) * a + α * b ≤ (1 - α) * max a b + α * max a b :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left a b) (by linarith))
                     (mul_le_mul_of_nonneg_left (le_max_right a b) h0)
        _ = max a b := by ring

  have hFracStepLt : ∀ (k₁ n₁ d₁ k₂ n₂ d₂ : ℝ),
      0 < d₁ → 0 < d₂ →
      (k₁ * d₁ + n₁) * d₂ < (k₂ * d₂ + n₂) * d₁ →
      k₁ + n₁ / d₁ < k₂ + n₂ / d₂ := by
    intro k₁ n₁ d₁ k₂ n₂ d₂ hd₁ hd₂ hlt
    have hm₁ : (k₁ + n₁ / d₁) * d₁ = k₁ * d₁ + n₁ := by
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hd₁)]
    have hm₂ : (k₂ + n₂ / d₂) * d₂ = k₂ * d₂ + n₂ := by
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hd₂)]
    have hdiff : 0 < ((k₂ + n₂ / d₂) - (k₁ + n₁ / d₁)) * (d₁ * d₂) := by
      calc 0 < (k₂ * d₂ + n₂) * d₁ - (k₁ * d₁ + n₁) * d₂ := sub_pos.mpr hlt
        _ = ((k₂ + n₂ / d₂) * d₂) * d₁ - ((k₁ + n₁ / d₁) * d₁) * d₂ := by rw [hm₁, hm₂]
        _ = ((k₂ + n₂ / d₂) - (k₁ + n₁ / d₁)) * (d₁ * d₂) := by ring
    by_contra! hle
    have hnonpos : ((k₂ + n₂ / d₂) - (k₁ + n₁ / d₁)) * (d₁ * d₂) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt (mul_pos hd₁ hd₂))
    linarith

  have hLerpEq : ∀ (n₁ d₁ a₁ b₁ n₂ d₂ a₂ b₂ : ℝ),
      0 < d₁ → 0 < d₂ →
      ((d₁ - n₁) * a₁ + n₁ * b₁) * d₂ = ((d₂ - n₂) * a₂ + n₂ * b₂) * d₁ →
      (1 - n₁ / d₁) * a₁ + (n₁ / d₁) * b₁ = (1 - n₂ / d₂) * a₂ + (n₂ / d₂) * b₂ := by
    intro n₁ d₁ a₁ b₁ n₂ d₂ a₂ b₂ hd₁ hd₂ heq
    have hm₁ : ((1 - n₁ / d₁) * a₁ + (n₁ / d₁) * b₁) * d₁ = (d₁ - n₁) * a₁ + n₁ * b₁ := by
      have h := div_mul_cancel₀ n₁ (ne_of_gt hd₁)
      linear_combination (b₁ - a₁) * h
    have hm₂ : ((1 - n₂ / d₂) * a₂ + (n₂ / d₂) * b₂) * d₂ = (d₂ - n₂) * a₂ + n₂ * b₂ := by
      have h := div_mul_cancel₀ n₂ (ne_of_gt hd₂)
      linear_combination (b₂ - a₂) * h
    have hzero : (((1 - n₁ / d₁) * a₁ + (n₁ / d₁) * b₁) -
        ((1 - n₂ / d₂) * a₂ + (n₂ / d₂) * b₂)) * (d₁ * d₂) = 0 := by
      calc (((1 - n₁ / d₁) * a₁ + (n₁ / d₁) * b₁) -
            ((1 - n₂ / d₂) * a₂ + (n₂ / d₂) * b₂)) * (d₁ * d₂)
        _ = (((1 - n₁ / d₁) * a₁ + (n₁ / d₁) * b₁) * d₁) * d₂ -
            (((1 - n₂ / d₂) * a₂ + (n₂ / d₂) * b₂) * d₂) * d₁ := by ring
        _ = ((d₁ - n₁) * a₁ + n₁ * b₁) * d₂ - ((d₂ - n₂) * a₂ + n₂ * b₂) * d₁ := by rw [hm₁, hm₂]
        _ = 0 := sub_eq_zero.mpr heq
    rcases mul_eq_zero.mp hzero with h1 | h2
    · exact sub_eq_zero.mp h1
    · exact False.elim ((ne_of_gt (mul_pos hd₁ hd₂)) h2)

  have hLerpLt : ∀ (n₁ d₁ a₁ b₁ n₂ d₂ a₂ b₂ : ℝ),
      0 < d₁ → 0 < d₂ →
      ((d₁ - n₁) * a₁ + n₁ * b₁) * d₂ < ((d₂ - n₂) * a₂ + n₂ * b₂) * d₁ →
      (1 - n₁ / d₁) * a₁ + (n₁ / d₁) * b₁ < (1 - n₂ / d₂) * a₂ + (n₂ / d₂) * b₂ := by
    intro n₁ d₁ a₁ b₁ n₂ d₂ a₂ b₂ hd₁ hd₂ hlt
    have hm₁ : ((1 - n₁ / d₁) * a₁ + (n₁ / d₁) * b₁) * d₁ = (d₁ - n₁) * a₁ + n₁ * b₁ := by
      have h := div_mul_cancel₀ n₁ (ne_of_gt hd₁)
      linear_combination (b₁ - a₁) * h
    have hm₂ : ((1 - n₂ / d₂) * a₂ + (n₂ / d₂) * b₂) * d₂ = (d₂ - n₂) * a₂ + n₂ * b₂ := by
      have h := div_mul_cancel₀ n₂ (ne_of_gt hd₂)
      linear_combination (b₂ - a₂) * h
    have hdiff : 0 < (((1 - n₂ / d₂) * a₂ + (n₂ / d₂) * b₂) -
        ((1 - n₁ / d₁) * a₁ + (n₁ / d₁) * b₁)) * (d₁ * d₂) := by
      calc 0 < ((d₂ - n₂) * a₂ + n₂ * b₂) * d₁ - ((d₁ - n₁) * a₁ + n₁ * b₁) * d₂ :=
            sub_pos.mpr hlt
        _ = (((1 - n₂ / d₂) * a₂ + (n₂ / d₂) * b₂) * d₂) * d₁ -
            (((1 - n₁ / d₁) * a₁ + (n₁ / d₁) * b₁) * d₁) * d₂ := by rw [hm₁, hm₂]
        _ = (((1 - n₂ / d₂) * a₂ + (n₂ / d₂) * b₂) -
            ((1 - n₁ / d₁) * a₁ + (n₁ / d₁) * b₁)) * (d₁ * d₂) := by ring
    by_contra! hle
    have hnonpos : (((1 - n₂ / d₂) * a₂ + (n₂ / d₂) * b₂) -
        ((1 - n₁ / d₁) * a₁ + (n₁ / d₁) * b₁)) * (d₁ * d₂) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt (mul_pos hd₁ hd₂))
    linarith

  
  
  
  let b6RawCrossTable : List (ℕ × ℤ × ℤ) :=
    [(1, 1575058, 6746355),   (1, 75313, 235440),      (1, 590268, 1408315),
     (2, 1155584, 2246373),   (4, 91676, 769239),      (4, 3299132, 13372923),
     (4, 3190933, 6739119),   (5, 108277, 952935),     (5, 2860402, 15603981),
     (8, 90713, 256413),      (9, 331400, 4457641),    (9, 6292049, 6470027),
     (10, 4661, 94176),       (10, 6857, 67360),       (10, 583409, 1905870),
     (12, 9845605, 15603981), (12, 1269240, 1618073),  (12, 1126417, 1349271),
     (13, 3729279, 6470027),  (13, 222854, 281663),    (14, 18677, 117880),
     (14, 3166162, 11326511)]
  let b6Sep2DBank : List (ℤ × ℤ) :=
    [(1, 0), (0, 1), (-1, 2), (2, 1), (-5, 4), (1, 1)]
  let checkPair2D (k₁ k₂ : ℕ) : Bool :=
    let p₁ := b6MirrorModelZ3.getD k₁ (0, 0, 0)
    let q₁ := b6MirrorModelZ3.getD ((k₁ + 1) % 15) (0, 0, 0)
    let p₂ := b6MirrorModelZ3.getD k₂ (0, 0, 0)
    let q₂ := b6MirrorModelZ3.getD ((k₂ + 1) % 15) (0, 0, 0)
    (k₁ == k₂) ||
    ((k₁ + 1) % 15 == k₂) ||
    ((k₂ + 1) % 15 == k₁) ||
    b6Sep2DBank.any (fun nv =>
      let u₁ := nv.1 * p₁.1 + nv.2 * p₁.2.1
      let v₁ := nv.1 * q₁.1 + nv.2 * q₁.2.1
      let u₂ := nv.1 * p₂.1 + nv.2 * p₂.2.1
      let v₂ := nv.1 * q₂.1 + nv.2 * q₂.2.1
      decide (max u₁ v₁ < min u₂ v₂) || decide (max u₂ v₂ < min u₁ v₁)) ||
    (List.range 22).any (fun i₁ =>
      (List.range 22).any (fun i₂ =>
        let e₁ := b6RawCrossTable.getD i₁ (0, 1, 2)
        let e₂ := b6RawCrossTable.getD i₂ (0, 1, 2)
        let dx₁ := q₁.1 - p₁.1
        let dy₁ := q₁.2.1 - p₁.2.1
        let dx₂ := q₂.1 - p₂.1
        let dy₂ := q₂.2.1 - p₂.2.1
        let detZ := dx₁ * dy₂ - dy₁ * dx₂
        let numC₁ := (p₂.1 - p₁.1) * dy₂ - (p₂.2.1 - p₁.2.1) * dx₂
        let numC₂ := (p₂.1 - p₁.1) * dy₁ - (p₂.2.1 - p₁.2.1) * dx₁
        (e₁.1 == k₁) && (e₂.1 == k₂) && decide (detZ ≠ 0) &&
        decide (numC₁ * e₁.2.2 = e₁.2.1 * detZ) &&
        decide (numC₂ * e₂.2.2 = e₂.2.1 * detZ) &&
        decide (((e₁.2.2 - e₁.2.1) * p₁.2.2 + e₁.2.1 * q₁.2.2) * e₂.2.2 ≠
                ((e₂.2.2 - e₂.2.1) * p₂.2.2 + e₂.2.1 * q₂.2.2) * e₁.2.2)))
  let checkMirCrossAt (r : ℕ) : Bool :=
    let c := mirrorConwayDiagram.getD r (0, 0, 0, 0, false)
    let a_u := c.1
    let a_o := crossingOverIn c
    let i_u : ℕ := (((a_u : ℤ) - 2) % 22).toNat
    let i_o : ℕ := (((a_o : ℤ) - 2) % 22).toNat
    let e_u := b6RawCrossTable.getD i_u (0, 1, 2)
    let e_o := b6RawCrossTable.getD i_o (0, 1, 2)
    let p_u := b6MirrorModelZ3.getD e_u.1 (0, 0, 0)
    let w_u := b6MirrorModelZ3.getD ((e_u.1 + 1) % 15) (0, 0, 0)
    let p_o := b6MirrorModelZ3.getD e_o.1 (0, 0, 0)
    let w_o := b6MirrorModelZ3.getD ((e_o.1 + 1) % 15) (0, 0, 0)
    let detZ : ℤ := (w_o.1 - p_o.1) * (w_u.2.1 - p_u.2.1) - (w_o.2.1 - p_o.2.1) * (w_u.1 - p_u.1)
    decide (((e_u.2.2 - e_u.2.1) * p_u.1 + e_u.2.1 * w_u.1) * e_o.2.2 =
            ((e_o.2.2 - e_o.2.1) * p_o.1 + e_o.2.1 * w_o.1) * e_u.2.2) &&
    decide (((e_u.2.2 - e_u.2.1) * p_u.2.1 + e_u.2.1 * w_u.2.1) * e_o.2.2 =
            ((e_o.2.2 - e_o.2.1) * p_o.2.1 + e_o.2.1 * w_o.2.1) * e_u.2.2) &&
    decide (((e_u.2.2 - e_u.2.1) * p_u.2.2 + e_u.2.1 * w_u.2.2) * e_o.2.2 <
            ((e_o.2.2 - e_o.2.1) * p_o.2.2 + e_o.2.1 * w_o.2.2) * e_u.2.2) &&
    (List.range 11).all (fun r' =>
      (r' == r) ||
      (let a_u' := (mirrorConwayDiagram.getD r' (0, 0, 0, 0, false)).1
       let i_u' : ℕ := (((a_u' : ℤ) - 2) % 22).toNat
       let e_u' := b6RawCrossTable.getD i_u' (0, 1, 2)
       let p_u' := b6MirrorModelZ3.getD e_u'.1 (0, 0, 0)
       let w_u' := b6MirrorModelZ3.getD ((e_u'.1 + 1) % 15) (0, 0, 0)
       decide (((e_u.2.2 - e_u.2.1) * p_u.1 + e_u.2.1 * w_u.1) * e_u'.2.2 ≠
               ((e_u'.2.2 - e_u'.2.1) * p_u'.1 + e_u'.2.1 * w_u'.1) * e_u.2.2))) &&
    ((crossingIsPos c && decide (0 < detZ)) || (!crossingIsPos c && decide (detZ < 0)))

  have hSingleKnot : isSingleKnotDiagramBool mirrorConwayDiagram = true := by decide
  have hDiagLen : mirrorConwayDiagram.length = 11 := by decide
  have hZ3Len : b6MirrorModelZ3.length = 15 := by decide
  have hTblBounds : (List.range 22).all (fun i =>
      let e := b6RawCrossTable.getD i (0, 1, 2)
      decide (e.1 < 15 ∧ 0 < e.2.1 ∧ e.2.1 < e.2.2)) = true := by decide
  have hMonoBool : (List.range 21).all (fun i =>
      let e₁ := b6RawCrossTable.getD i (0, 1, 2)
      let e₂ := b6RawCrossTable.getD (i + 1) (0, 1, 2)
      decide (((e₁.1 : ℤ) * e₁.2.2 + e₁.2.1) * e₂.2.2 <
              ((e₂.1 : ℤ) * e₂.2.2 + e₂.2.1) * e₁.2.2)) = true := by decide
  have hWrapBool :
      (let e₂₁ := b6RawCrossTable.getD 21 (0, 1, 2)
       let e₀ := b6RawCrossTable.getD 0 (0, 1, 2)
       decide (((e₂₁.1 : ℤ) * e₂₁.2.2 + e₂₁.2.1) * e₀.2.2 <
               (((e₀.1 : ℤ) + 15) * e₀.2.2 + e₀.2.1) * e₂₁.2.2)) = true := by decide
  have hD1 : (List.range 15).all (fun k =>
      let p := b6MirrorModelZ3.getD k (0, 0, 0)
      let q := b6MirrorModelZ3.getD ((k + 1) % 15) (0, 0, 0)
      decide (p.1 ≠ q.1 ∨ p.2.1 ≠ q.2.1)) = true := by decide
  have hD2 : (List.range 15).all (fun k =>
      let p := b6MirrorModelZ3.getD k (0, 0, 0)
      let q := b6MirrorModelZ3.getD ((k + 1) % 15) (0, 0, 0)
      let r := b6MirrorModelZ3.getD ((k + 2) % 15) (0, 0, 0)
      decide ((q.1 - p.1) * (r.2.1 - q.2.1) - (q.2.1 - p.2.1) * (r.1 - q.1) ≠ 0)) = true := by
    decide
  have hD3 : (List.range 15).all (fun k₁ =>
      (List.range 15).all (fun k₂ => checkPair2D k₁ k₂)) = true := by decide
  have hCrossCert : (List.range 11).all checkMirCrossAt = true := by decide

  
  
  
  have hVLen : b6MirrorModelVerts.length = 15 := by
    simp [b6MirrorModelVerts, hZ3Len]
  have hVNe : b6MirrorModelVerts.length ≠ 0 := by omega

  have hb6_0 : ∀ v : ℤ × ℤ × ℤ, b6Z3ToR3 v 0 = (v.1 : ℝ) := by
    intro v; simp [b6Z3ToR3, BraidClosure.mkR3]
  have hb6_1 : ∀ v : ℤ × ℤ × ℤ, b6Z3ToR3 v 1 = (v.2.1 : ℝ) := by
    intro v; simp [b6Z3ToR3, BraidClosure.mkR3]
  have hb6_2 : ∀ v : ℤ × ℤ × ℤ, b6Z3ToR3 v 2 = (v.2.2 : ℝ) := by
    intro v; simp [b6Z3ToR3, BraidClosure.mkR3]

  have hVertGetD : ∀ m : ℕ, m < 15 →
      b6MirrorModelVerts.getD m 0 = b6Z3ToR3 (b6MirrorModelZ3.getD m (0, 0, 0)) := by
    intro m hm
    have hmV : m < b6MirrorModelVerts.length := by omega
    have hmZ : m < b6MirrorModelZ3.length := by omega
    rw [List.getD_eq_getElem _ _ hmV, List.getD_eq_getElem _ _ hmZ]
    simp [b6MirrorModelVerts]

  have hPlCurveGetD : ∀ t : ℝ,
      plCurve b6MirrorModelVerts t =
        let s₀ : ℝ := t - 15 * (Int.floor (t / 15) : ℝ)
        let k : ℕ := (Int.floor s₀).toNat
        let α : ℝ := s₀ - (k : ℝ)
        (1 - α) • b6MirrorModelVerts.getD (k % 15) 0 +
          α • b6MirrorModelVerts.getD ((k + 1) % 15) 0 := by
    intro t
    unfold plCurve
    rw [dif_neg hVNe]
    dsimp only
    rw [← List.getD_eq_getElem b6MirrorModelVerts 0,
        ← List.getD_eq_getElem b6MirrorModelVerts 0]
    rw [hVLen]
    norm_num

  have hPeriod : ∀ (s : ℝ) (q : ℤ),
      plCurve b6MirrorModelVerts (s + (q : ℝ) * 15) = plCurve b6MirrorModelVerts s := by
    intro s q
    rw [hPlCurveGetD, hPlCurveGetD]
    have hdiv : (s + (q : ℝ) * 15) / 15 = s / 15 + (q : ℝ) := by ring
    have hfl : Int.floor ((s + (q : ℝ) * 15) / 15) = Int.floor (s / 15) + q := by
      rw [hdiv, Int.floor_add_intCast]
    have hs₀ : (s + (q : ℝ) * 15) - 15 * (Int.floor ((s + (q : ℝ) * 15) / 15) : ℝ) =
        s - 15 * (Int.floor (s / 15) : ℝ) := by
      rw [hfl]
      push_cast
      ring
    dsimp only
    rw [hs₀]

  have hDecomp : ∀ s : ℝ, ∃ (q : ℤ) (k : ℕ) (α : ℝ),
      k < 15 ∧ 0 ≤ α ∧ α < 1 ∧ s = (k : ℝ) + α + (q : ℝ) * 15 := by
    intro s
    let q : ℤ := Int.floor (s / 15)
    let s₀ : ℝ := s - (q : ℝ) * 15
    have hq_le : (q : ℝ) ≤ s / 15 := Int.floor_le (s / 15)
    have hq_lt : s / 15 < (q : ℝ) + 1 := Int.lt_floor_add_one (s / 15)
    have hs₀_nonneg : 0 ≤ s₀ := by dsimp [s₀]; linarith
    have hs₀_lt : s₀ < 15 := by dsimp [s₀]; linarith
    let k_int : ℤ := Int.floor s₀
    have hk_nonneg : 0 ≤ k_int := Int.floor_nonneg.mpr hs₀_nonneg
    have hk_lt_int : k_int < 15 := Int.floor_lt.mpr (by norm_num; exact hs₀_lt)
    let k : ℕ := k_int.toNat
    have hk_eq_int : (k : ℤ) = k_int := Int.toNat_of_nonneg hk_nonneg
    have hk_lt : k < 15 := by omega
    have hk_eq_real : (k : ℝ) = (k_int : ℝ) := by exact_mod_cast hk_eq_int
    let α : ℝ := s₀ - (k : ℝ)
    have hfl_le : (k_int : ℝ) ≤ s₀ := Int.floor_le s₀
    have hfl_lt : s₀ < (k_int : ℝ) + 1 := Int.lt_floor_add_one s₀
    refine ⟨q, k, α, hk_lt, ?_, ?_, ?_⟩
    · dsimp [α]; linarith
    · dsimp [α]; linarith
    · dsimp [α, s₀]; ring

  have hEvalBase : ∀ (k : ℕ) (α : ℝ), k < 15 → 0 ≤ α → α < 1 →
      let p := b6MirrorModelZ3.getD k (0, 0, 0)
      let w := b6MirrorModelZ3.getD ((k + 1) % 15) (0, 0, 0)
      plCurve b6MirrorModelVerts ((k : ℝ) + α) =
        (1 - α) • b6Z3ToR3 p + α • b6Z3ToR3 w := by
    intro k α hk hα0 hα1 p w
    rw [hPlCurveGetD]
    have hk_real_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk_real_le : (k : ℝ) ≤ 14 := by
      have : k ≤ 14 := by omega
      exact_mod_cast this
    have hfl15 : Int.floor (((k : ℝ) + α) / 15) = 0 := by
      rw [Int.floor_eq_iff]
      norm_num
      constructor <;> linarith
    have hs₀ : ((k : ℝ) + α) - 15 * (Int.floor (((k : ℝ) + α) / 15) : ℝ) = (k : ℝ) + α := by
      rw [hfl15]; norm_num
    have hfl_s₀ : Int.floor ((k : ℝ) + α) = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have htoNat : (Int.floor ((k : ℝ) + α)).toNat = k := by
      rw [hfl_s₀, Int.toNat_natCast]
    dsimp only
    rw [hs₀, htoNat, Nat.mod_eq_of_lt hk]
    have hsub : (k : ℝ) + α - (k : ℝ) = α := by ring
    rw [hsub, hVertGetD k hk, hVertGetD ((k + 1) % 15) (Nat.mod_lt _ (by omega))]

  have hEvalShift : ∀ (k : ℕ) (α : ℝ) (q : ℤ), k < 15 → 0 ≤ α → α < 1 →
      let p := b6MirrorModelZ3.getD k (0, 0, 0)
      let w := b6MirrorModelZ3.getD ((k + 1) % 15) (0, 0, 0)
      projXY (plCurve b6MirrorModelVerts ((k : ℝ) + α + (q : ℝ) * 15)) =
        ((1 - α) * (p.1 : ℝ) + α * (w.1 : ℝ), (1 - α) * (p.2.1 : ℝ) + α * (w.2.1 : ℝ)) ∧
      projZ (plCurve b6MirrorModelVerts ((k : ℝ) + α + (q : ℝ) * 15)) =
        (1 - α) * (p.2.2 : ℝ) + α * (w.2.2 : ℝ) := by
    intro k α q hk hα0 hα1 p w
    have hPer := hPeriod ((k : ℝ) + α) q
    have hBase := hEvalBase k α hk hα0 hα1
    dsimp only at hBase
    rw [hPer, hBase]
    constructor
    · unfold projXY
      ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb6_0, hb6_1]; rfl)
    · unfold projZ
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb6_2]
      rfl

  have hDerivShift : ∀ (k : ℕ) (α : ℝ) (q : ℤ), k < 15 → 0 < α → α < 1 →
      let p := b6MirrorModelZ3.getD k (0, 0, 0)
      let w := b6MirrorModelZ3.getD ((k + 1) % 15) (0, 0, 0)
      deriv (projXY ∘ plCurve b6MirrorModelVerts) ((k : ℝ) + α + (q : ℝ) * 15) =
        ((w.1 : ℝ) - (p.1 : ℝ), (w.2.1 : ℝ) - (p.2.1 : ℝ)) := by
    intro k α q hk hα0 hα1 p w
    let c₀ : ℝ := (k : ℝ) + (q : ℝ) * 15
    let x₀ : ℝ := (k : ℝ) + α + (q : ℝ) * 15
    let dx : ℝ := (w.1 : ℝ) - (p.1 : ℝ)
    let dy : ℝ := (w.2.1 : ℝ) - (p.2.1 : ℝ)
    let g : ℝ → ℝ × ℝ := fun x => ((p.1 : ℝ) + (x - c₀) * dx, (p.2.1 : ℝ) + (x - c₀) * dy)
    have hx₀_lo : c₀ < x₀ := by dsimp [c₀, x₀]; linarith
    have hx₀_hi : x₀ < c₀ + 1 := by dsimp [c₀, x₀]; linarith
    have hMemNhds : Set.Ioo c₀ (c₀ + 1) ∈ nhds x₀ := Ioo_mem_nhds hx₀_lo hx₀_hi
    have hEqOn : ∀ x ∈ Set.Ioo c₀ (c₀ + 1),
        (projXY ∘ plCurve b6MirrorModelVerts) x = g x := by
      intro x hx
      let β : ℝ := x - c₀
      have hβ0 : 0 ≤ β := by dsimp [β]; linarith [hx.1]
      have hβ1 : β < 1 := by dsimp [β]; linarith [hx.2]
      have hx_eq : x = (k : ℝ) + β + (q : ℝ) * 15 := by dsimp [β, c₀]; ring
      change projXY (plCurve b6MirrorModelVerts x) = g x
      rw [hx_eq, (hEvalShift k β q hk hβ0 hβ1).1]
      dsimp [g, dx, dy, β, c₀]
      ext <;> ring
    have hEv : (projXY ∘ plCurve b6MirrorModelVerts) =ᶠ[nhds x₀] g :=
      Filter.eventuallyEq_of_mem hMemNhds hEqOn
    have hDg1 : HasDerivAt (fun x : ℝ => (p.1 : ℝ) + (x - c₀) * dx) dx x₀ := by
      simpa [one_mul] using (((hasDerivAt_id' x₀).sub_const c₀).mul_const dx).const_add (p.1 : ℝ)
    have hDg2 : HasDerivAt (fun x : ℝ => (p.2.1 : ℝ) + (x - c₀) * dy) dy x₀ := by
      simpa [one_mul] using (((hasDerivAt_id' x₀).sub_const c₀).mul_const dy).const_add (p.2.1 : ℝ)
    have hDg : HasDerivAt g (dx, dy) x₀ := hDg1.prodMk hDg2
    exact (hDg.congr_of_eventuallyEq hEv).deriv

  
  
  
  have hTblEntry : ∀ i : ℕ, i < 22 →
      let e := b6RawCrossTable.getD i (0, 1, 2)
      e.1 < 15 ∧ 0 < e.2.1 ∧ e.2.1 < e.2.2 := by
    intro i hi
    have h := (List.all_eq_true.mp hTblBounds) i (List.mem_range.mpr hi)
    exact of_decide_eq_true h

  have hEdgeNe : ∀ k : ℕ, k < 15 →
      let p := b6MirrorModelZ3.getD k (0, 0, 0)
      let q := b6MirrorModelZ3.getD ((k + 1) % 15) (0, 0, 0)
      p.1 ≠ q.1 ∨ p.2.1 ≠ q.2.1 := by
    intro k hk
    have h := (List.all_eq_true.mp hD1) k (List.mem_range.mpr hk)
    exact of_decide_eq_true h

  have hAdjDisj : ∀ (k : ℕ) (β₁ β₂ : ℝ), k < 15 → β₁ < 1 →
      let p := b6MirrorModelZ3.getD k (0, 0, 0)
      let q := b6MirrorModelZ3.getD ((k + 1) % 15) (0, 0, 0)
      let r := b6MirrorModelZ3.getD ((k + 2) % 15) (0, 0, 0)
      (1 - β₁) * (p.1 : ℝ) + β₁ * (q.1 : ℝ) = (1 - β₂) * (q.1 : ℝ) + β₂ * (r.1 : ℝ) →
      (1 - β₁) * (p.2.1 : ℝ) + β₁ * (q.2.1 : ℝ) = (1 - β₂) * (q.2.1 : ℝ) + β₂ * (r.2.1 : ℝ) →
      False := by
    intro k β₁ β₂ hk hβ₁ p q r hx hy
    have hDetZ : (q.1 - p.1) * (r.2.1 - q.2.1) - (q.2.1 - p.2.1) * (r.1 - q.1) ≠ 0 :=
      of_decide_eq_true ((List.all_eq_true.mp hD2) k (List.mem_range.mpr hk))
    have hDetR : ((q.1 : ℝ) - (p.1 : ℝ)) * ((r.2.1 : ℝ) - (q.2.1 : ℝ)) -
        ((q.2.1 : ℝ) - (p.2.1 : ℝ)) * ((r.1 : ℝ) - (q.1 : ℝ)) ≠ 0 := by
      exact_mod_cast hDetZ
    have hComb : (1 - β₁) * (((q.1 : ℝ) - (p.1 : ℝ)) * ((r.2.1 : ℝ) - (q.2.1 : ℝ)) -
        ((q.2.1 : ℝ) - (p.2.1 : ℝ)) * ((r.1 : ℝ) - (q.1 : ℝ))) = 0 := by
      linear_combination -((r.2.1 : ℝ) - (q.2.1 : ℝ)) * hx + ((r.1 : ℝ) - (q.1 : ℝ)) * hy
    rcases mul_eq_zero.mp hComb with h1 | h2
    · linarith
    · exact hDetR h2

  have hDoubleClass : ∀ (k₁ k₂ : ℕ) (α₁ α₂ : ℝ),
      k₁ < 15 → k₂ < 15 → 0 ≤ α₁ → α₁ < 1 → 0 ≤ α₂ → α₂ < 1 →
      let p₁ := b6MirrorModelZ3.getD k₁ (0, 0, 0)
      let q₁ := b6MirrorModelZ3.getD ((k₁ + 1) % 15) (0, 0, 0)
      let p₂ := b6MirrorModelZ3.getD k₂ (0, 0, 0)
      let q₂ := b6MirrorModelZ3.getD ((k₂ + 1) % 15) (0, 0, 0)
      (1 - α₁) * (p₁.1 : ℝ) + α₁ * (q₁.1 : ℝ) = (1 - α₂) * (p₂.1 : ℝ) + α₂ * (q₂.1 : ℝ) →
      (1 - α₁) * (p₁.2.1 : ℝ) + α₁ * (q₁.2.1 : ℝ) = (1 - α₂) * (p₂.2.1 : ℝ) + α₂ * (q₂.2.1 : ℝ) →
      (k₁ = k₂ ∧ α₁ = α₂) ∨
        ((∃ i₁ : ℕ, i₁ < 22 ∧
            let e₁ := b6RawCrossTable.getD i₁ (0, 1, 2)
            e₁.1 = k₁ ∧ α₁ = (e₁.2.1 : ℝ) / (e₁.2.2 : ℝ)) ∧
         (∃ i₂ : ℕ, i₂ < 22 ∧
            let e₂ := b6RawCrossTable.getD i₂ (0, 1, 2)
            e₂.1 = k₂ ∧ α₂ = (e₂.2.1 : ℝ) / (e₂.2.2 : ℝ)) ∧
         (1 - α₁) * (p₁.2.2 : ℝ) + α₁ * (q₁.2.2 : ℝ) ≠
           (1 - α₂) * (p₂.2.2 : ℝ) + α₂ * (q₂.2.2 : ℝ)) := by
    intro k₁ k₂ α₁ α₂ hk₁ hk₂ hα₁0 hα₁1 hα₂0 hα₂1 p₁ q₁ p₂ q₂ hx hy
    have hRow := (List.all_eq_true.mp hD3) k₁ (List.mem_range.mpr hk₁)
    have hCell := (List.all_eq_true.mp hRow) k₂ (List.mem_range.mpr hk₂)
    dsimp only [checkPair2D] at hCell
    simp only [Bool.or_eq_true, beq_iff_eq] at hCell
    rcases hCell with (((hDiag | hAdj12) | hAdj21) | hSep) | hCross
    · 
      subst hDiag
      have hdx : (α₁ - α₂) * ((q₁.1 : ℝ) - (p₁.1 : ℝ)) = 0 := by
        dsimp [p₁, q₁, p₂, q₂] at hx ⊢; linear_combination hx
      have hdy : (α₁ - α₂) * ((q₁.2.1 : ℝ) - (p₁.2.1 : ℝ)) = 0 := by
        dsimp [p₁, q₁, p₂, q₂] at hy ⊢; linear_combination hy
      rcases hEdgeNe k₁ hk₁ with hneX | hneY
      · have hneR : (q₁.1 : ℝ) - (p₁.1 : ℝ) ≠ 0 :=
          sub_ne_zero.mpr (Int.cast_injective.ne hneX.symm)
        rcases mul_eq_zero.mp hdx with hα | hbad
        · exact Or.inl ⟨rfl, sub_eq_zero.mp hα⟩
        · exact False.elim (hneR hbad)
      · have hneR : (q₁.2.1 : ℝ) - (p₁.2.1 : ℝ) ≠ 0 :=
          sub_ne_zero.mpr (Int.cast_injective.ne hneY.symm)
        rcases mul_eq_zero.mp hdy with hα | hbad
        · exact Or.inl ⟨rfl, sub_eq_zero.mp hα⟩
        · exact False.elim (hneR hbad)
    · 
      have hk2_next : (k₂ + 1) % 15 = (k₁ + 2) % 15 := by omega
      have hp₂_eq : p₂ = q₁ := by dsimp [p₂, q₁]; rw [hAdj12]
      have hq₂_eq : q₂ = b6MirrorModelZ3.getD ((k₁ + 2) % 15) (0, 0, 0) := by
        dsimp [q₂]; rw [hk2_next]
      rw [hp₂_eq, hq₂_eq] at hx hy
      exact False.elim (hAdjDisj k₁ α₁ α₂ hk₁ hα₁1 hx hy)
    · 
      have hk1_next : (k₁ + 1) % 15 = (k₂ + 2) % 15 := by omega
      have hp₁_eq : p₁ = q₂ := by dsimp [p₁, q₂]; rw [hAdj21]
      have hq₁_eq : q₁ = b6MirrorModelZ3.getD ((k₂ + 2) % 15) (0, 0, 0) := by
        dsimp [q₁]; rw [hk1_next]
      rw [hp₁_eq, hq₁_eq] at hx hy
      exact False.elim (hAdjDisj k₂ α₂ α₁ hk₂ hα₂1 hx.symm hy.symm)
    · 
      rw [List.any_eq_true] at hSep
      rcases hSep with ⟨nv, _, hnv⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hnv
      let u₁ : ℤ := nv.1 * p₁.1 + nv.2 * p₁.2.1
      let v₁ : ℤ := nv.1 * q₁.1 + nv.2 * q₁.2.1
      let u₂ : ℤ := nv.1 * p₂.1 + nv.2 * p₂.2.1
      let v₂ : ℤ := nv.1 * q₂.1 + nv.2 * q₂.2.1
      have hDotEq : (1 - α₁) * (u₁ : ℝ) + α₁ * (v₁ : ℝ) =
          (1 - α₂) * (u₂ : ℝ) + α₂ * (v₂ : ℝ) := by
        dsimp [u₁, v₁, u₂, v₂]
        push_cast
        linear_combination (nv.1 : ℝ) * hx + (nv.2 : ℝ) * hy
      have hBnd₁ := hConvBounds (u₁ : ℝ) (v₁ : ℝ) α₁ hα₁0 (le_of_lt hα₁1)
      have hBnd₂ := hConvBounds (u₂ : ℝ) (v₂ : ℝ) α₂ hα₂0 (le_of_lt hα₂1)
      have hLo₁ := hBnd₁.1
      have hHi₁ := hBnd₁.2
      have hLo₂ := hBnd₂.1
      have hHi₂ := hBnd₂.2
      rcases hnv with hlt12 | hlt21
      · have hCast : max (u₁ : ℝ) (v₁ : ℝ) < min (u₂ : ℝ) (v₂ : ℝ) := by
          rw [← Int.cast_max, ← Int.cast_min]
          exact Int.cast_lt.mpr hlt12
        linarith
      · have hCast : max (u₂ : ℝ) (v₂ : ℝ) < min (u₁ : ℝ) (v₁ : ℝ) := by
          rw [← Int.cast_max, ← Int.cast_min]
          exact Int.cast_lt.mpr hlt21
        linarith
    · 
      rw [List.any_eq_true] at hCross
      rcases hCross with ⟨i₁, hi₁_mem, hi₁_rest⟩
      rw [List.mem_range] at hi₁_mem
      rw [List.any_eq_true] at hi₁_rest
      rcases hi₁_rest with ⟨i₂, hi₂_mem, hCert⟩
      rw [List.mem_range] at hi₂_mem
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCert
      rcases hCert with ⟨⟨⟨⟨⟨he₁k, he₂k⟩, hDetNe⟩, hC₁⟩, hC₂⟩, hZNeInt⟩
      let e₁ := b6RawCrossTable.getD i₁ (0, 1, 2)
      let e₂ := b6RawCrossTable.getD i₂ (0, 1, 2)
      have hb₁ := hTblEntry i₁ hi₁_mem
      have hb₂ := hTblEntry i₂ hi₂_mem
      have hd₁_pos : (0 : ℝ) < (e₁.2.2 : ℝ) := by exact_mod_cast (lt_trans hb₁.2.1 hb₁.2.2)
      have hd₂_pos : (0 : ℝ) < (e₂.2.2 : ℝ) := by exact_mod_cast (lt_trans hb₂.2.1 hb₂.2.2)
      have hd₁_ne : (e₁.2.2 : ℝ) ≠ 0 := ne_of_gt hd₁_pos
      have hd₂_ne : (e₂.2.2 : ℝ) ≠ 0 := ne_of_gt hd₂_pos
      let dx₁ : ℤ := q₁.1 - p₁.1
      let dy₁ : ℤ := q₁.2.1 - p₁.2.1
      let dx₂ : ℤ := q₂.1 - p₂.1
      let dy₂ : ℤ := q₂.2.1 - p₂.2.1
      let detZ : ℤ := dx₁ * dy₂ - dy₁ * dx₂
      let numC₁ : ℤ := (p₂.1 - p₁.1) * dy₂ - (p₂.2.1 - p₁.2.1) * dx₂
      let numC₂ : ℤ := (p₂.1 - p₁.1) * dy₁ - (p₂.2.1 - p₁.2.1) * dx₁
      have hDetNeR : (detZ : ℝ) ≠ 0 := by exact_mod_cast hDetNe
      have hC₁R : (numC₁ : ℝ) * (e₁.2.2 : ℝ) = (e₁.2.1 : ℝ) * (detZ : ℝ) := by
        exact_mod_cast hC₁
      have hC₂R : (numC₂ : ℝ) * (e₂.2.2 : ℝ) = (e₂.2.1 : ℝ) * (detZ : ℝ) := by
        exact_mod_cast hC₂
      have hCram₁ : α₁ * (detZ : ℝ) = (numC₁ : ℝ) := by
        dsimp [detZ, numC₁, dx₁, dy₁, dx₂, dy₂]
        push_cast
        linear_combination ((q₂.2.1 : ℝ) - (p₂.2.1 : ℝ)) * hx -
          ((q₂.1 : ℝ) - (p₂.1 : ℝ)) * hy
      have hCram₂ : α₂ * (detZ : ℝ) = (numC₂ : ℝ) := by
        dsimp [detZ, numC₂, dx₁, dy₁, dx₂, dy₂]
        push_cast
        linear_combination ((q₁.2.1 : ℝ) - (p₁.2.1 : ℝ)) * hx -
          ((q₁.1 : ℝ) - (p₁.1 : ℝ)) * hy
      have hα₁_eq : α₁ = (e₁.2.1 : ℝ) / (e₁.2.2 : ℝ) := by
        have hzero : (α₁ * (e₁.2.2 : ℝ) - (e₁.2.1 : ℝ)) * (detZ : ℝ) = 0 := by
          calc
            (α₁ * (e₁.2.2 : ℝ) - (e₁.2.1 : ℝ)) * (detZ : ℝ) =
                (α₁ * (detZ : ℝ)) * (e₁.2.2 : ℝ) - (e₁.2.1 : ℝ) * (detZ : ℝ) := by ring
            _ = (numC₁ : ℝ) * (e₁.2.2 : ℝ) - (e₁.2.1 : ℝ) * (detZ : ℝ) := by rw [hCram₁]
            _ = 0 := by linarith [hC₁R]
        rcases mul_eq_zero.mp hzero with h1 | h2
        · exact (eq_div_iff hd₁_ne).mpr (sub_eq_zero.mp h1)
        · exact False.elim (hDetNeR h2)
      have hα₂_eq : α₂ = (e₂.2.1 : ℝ) / (e₂.2.2 : ℝ) := by
        have hzero : (α₂ * (e₂.2.2 : ℝ) - (e₂.2.1 : ℝ)) * (detZ : ℝ) = 0 := by
          calc
            (α₂ * (e₂.2.2 : ℝ) - (e₂.2.1 : ℝ)) * (detZ : ℝ) =
                (α₂ * (detZ : ℝ)) * (e₂.2.2 : ℝ) - (e₂.2.1 : ℝ) * (detZ : ℝ) := by ring
            _ = (numC₂ : ℝ) * (e₂.2.2 : ℝ) - (e₂.2.1 : ℝ) * (detZ : ℝ) := by rw [hCram₂]
            _ = 0 := by linarith [hC₂R]
        rcases mul_eq_zero.mp hzero with h1 | h2
        · exact (eq_div_iff hd₂_ne).mpr (sub_eq_zero.mp h1)
        · exact False.elim (hDetNeR h2)
      have hZNeR : (1 - α₁) * (p₁.2.2 : ℝ) + α₁ * (q₁.2.2 : ℝ) ≠
          (1 - α₂) * (p₂.2.2 : ℝ) + α₂ * (q₂.2.2 : ℝ) := by
        intro hzEq
        have hzSc₁ : ((1 - α₁) * (p₁.2.2 : ℝ) + α₁ * (q₁.2.2 : ℝ)) * (e₁.2.2 : ℝ) =
            ((e₁.2.2 : ℝ) - (e₁.2.1 : ℝ)) * (p₁.2.2 : ℝ) + (e₁.2.1 : ℝ) * (q₁.2.2 : ℝ) := by
          rw [hα₁_eq]
          have hmul := div_mul_cancel₀ (e₁.2.1 : ℝ) hd₁_ne
          linear_combination ((q₁.2.2 : ℝ) - (p₁.2.2 : ℝ)) * hmul
        have hzSc₂ : ((1 - α₂) * (p₂.2.2 : ℝ) + α₂ * (q₂.2.2 : ℝ)) * (e₂.2.2 : ℝ) =
            ((e₂.2.2 : ℝ) - (e₂.2.1 : ℝ)) * (p₂.2.2 : ℝ) + (e₂.2.1 : ℝ) * (q₂.2.2 : ℝ) := by
          rw [hα₂_eq]
          have hmul := div_mul_cancel₀ (e₂.2.1 : ℝ) hd₂_ne
          linear_combination ((q₂.2.2 : ℝ) - (p₂.2.2 : ℝ)) * hmul
        have hzCrossR : (((e₁.2.2 : ℝ) - (e₁.2.1 : ℝ)) * (p₁.2.2 : ℝ) +
              (e₁.2.1 : ℝ) * (q₁.2.2 : ℝ)) * (e₂.2.2 : ℝ) =
            (((e₂.2.2 : ℝ) - (e₂.2.1 : ℝ)) * (p₂.2.2 : ℝ) +
              (e₂.2.1 : ℝ) * (q₂.2.2 : ℝ)) * (e₁.2.2 : ℝ) := by
          rw [← hzSc₁, ← hzSc₂, hzEq]
          ring
        have hzCrossZ : ((e₁.2.2 - e₁.2.1) * p₁.2.2 + e₁.2.1 * q₁.2.2) * e₂.2.2 =
            ((e₂.2.2 - e₂.2.1) * p₂.2.2 + e₂.2.1 * q₂.2.2) * e₁.2.2 := by
          exact_mod_cast hzCrossR
        exact hZNeInt hzCrossZ
      exact Or.inr ⟨⟨i₁, hi₁_mem, he₁k, hα₁_eq⟩, ⟨i₂, hi₂_mem, he₂k, hα₂_eq⟩, hZNeR⟩

  
  
  
  let b6MirTau : ℤ → ℝ := fun m =>
    let q : ℤ := (m - 2) / 22
    let r : ℕ := ((m - 2) % 22).toNat
    let e := b6RawCrossTable.getD r (0, 1, 2)
    (e.1 : ℝ) + (e.2.1 : ℝ) / (e.2.2 : ℝ) + (q : ℝ) * 15

  have hTauQuasiPeriod : ∀ (m q : ℤ), b6MirTau (m + 22 * q) = b6MirTau m + (q : ℝ) * 15 := by
    intro m q
    dsimp only [b6MirTau]
    have hq : ((m + 22 * q) - 2) / 22 = (m - 2) / 22 + q := by omega
    have hr : (((m + 22 * q) - 2) % 22).toNat = ((m - 2) % 22).toNat :=
      congrArg Int.toNat (by omega)
    rw [hq, hr]
    push_cast
    ring

  have hTauStrictMono : StrictMono b6MirTau := by
    apply strictMono_int_of_lt_succ
    intro m
    dsimp only [b6MirTau]
    let n : ℤ := m - 2
    let q : ℤ := n / 22
    let rem : ℤ := n % 22
    have hrem0 : 0 ≤ rem := by dsimp [rem]; omega
    have hrem22 : rem < 22 := by dsimp [rem]; omega
    by_cases hlt21 : rem < 21
    · have hq_succ : ((m + 1) - 2) / 22 = q := by dsimp [q, n]; omega
      have hr_succ : (((m + 1) - 2) % 22).toNat = rem.toNat + 1 := by dsimp [rem, n]; omega
      have hr_lt : rem.toNat < 21 := by omega
      have hStepZ :
          (let e₁ := b6RawCrossTable.getD rem.toNat (0, 1, 2)
           let e₂ := b6RawCrossTable.getD (rem.toNat + 1) (0, 1, 2)
           ((e₁.1 : ℤ) * e₁.2.2 + e₁.2.1) * e₂.2.2 <
             ((e₂.1 : ℤ) * e₂.2.2 + e₂.2.1) * e₁.2.2) :=
        of_decide_eq_true ((List.all_eq_true.mp hMonoBool) rem.toNat (List.mem_range.mpr hr_lt))
      let e₁ := b6RawCrossTable.getD rem.toNat (0, 1, 2)
      let e₂ := b6RawCrossTable.getD (rem.toNat + 1) (0, 1, 2)
      have hb₁ := hTblEntry rem.toNat (by omega)
      have hb₂ := hTblEntry (rem.toNat + 1) (by omega)
      have hd₁ : (0 : ℝ) < (e₁.2.2 : ℝ) := by exact_mod_cast (lt_trans hb₁.2.1 hb₁.2.2)
      have hd₂ : (0 : ℝ) < (e₂.2.2 : ℝ) := by exact_mod_cast (lt_trans hb₂.2.1 hb₂.2.2)
      have hStepR : (((e₁.1 : ℝ) * (e₁.2.2 : ℝ) + (e₁.2.1 : ℝ)) * (e₂.2.2 : ℝ)) <
          (((e₂.1 : ℝ) * (e₂.2.2 : ℝ) + (e₂.2.1 : ℝ)) * (e₁.2.2 : ℝ)) := by
        exact_mod_cast hStepZ
      have hBaseLt := hFracStepLt (e₁.1 : ℝ) (e₁.2.1 : ℝ) (e₁.2.2 : ℝ)
        (e₂.1 : ℝ) (e₂.2.1 : ℝ) (e₂.2.2 : ℝ) hd₁ hd₂ hStepR
      rw [hq_succ, hr_succ]
      change (e₁.1 : ℝ) + (e₁.2.1 : ℝ) / (e₁.2.2 : ℝ) + (q : ℝ) * 15 <
        (e₂.1 : ℝ) + (e₂.2.1 : ℝ) / (e₂.2.2 : ℝ) + (q : ℝ) * 15
      linarith
    · have hrem_eq : rem = 21 := by omega
      have hr_curr : ((m - 2) % 22).toNat = 21 := by dsimp [rem, n] at hrem_eq; omega
      have hq_succ : ((m + 1) - 2) / 22 = q + 1 := by dsimp [q, n]; omega
      have hr_succ : (((m + 1) - 2) % 22).toNat = 0 := by dsimp [rem, n] at hrem_eq; omega
      let e₂₁ := b6RawCrossTable.getD 21 (0, 1, 2)
      let e₀ := b6RawCrossTable.getD 0 (0, 1, 2)
      have hb₂₁ := hTblEntry 21 (by omega)
      have hb₀ := hTblEntry 0 (by omega)
      have hd₂₁ : (0 : ℝ) < (e₂₁.2.2 : ℝ) := by exact_mod_cast (lt_trans hb₂₁.2.1 hb₂₁.2.2)
      have hd₀ : (0 : ℝ) < (e₀.2.2 : ℝ) := by exact_mod_cast (lt_trans hb₀.2.1 hb₀.2.2)
      have hWrapZ : ((e₂₁.1 : ℤ) * e₂₁.2.2 + e₂₁.2.1) * e₀.2.2 <
          (((e₀.1 : ℤ) + 15) * e₀.2.2 + e₀.2.1) * e₂₁.2.2 := of_decide_eq_true hWrapBool
      have hWrapR : (((e₂₁.1 : ℝ) * (e₂₁.2.2 : ℝ) + (e₂₁.2.1 : ℝ)) * (e₀.2.2 : ℝ)) <
          ((((e₀.1 : ℝ) + 15) * (e₀.2.2 : ℝ) + (e₀.2.1 : ℝ)) * (e₂₁.2.2 : ℝ)) := by
        exact_mod_cast hWrapZ
      have hBaseLt := hFracStepLt (e₂₁.1 : ℝ) (e₂₁.2.1 : ℝ) (e₂₁.2.2 : ℝ)
        ((e₀.1 : ℝ) + 15) (e₀.2.1 : ℝ) (e₀.2.2 : ℝ) hd₂₁ hd₀ hWrapR
      rw [hr_curr, hq_succ, hr_succ]
      change (e₂₁.1 : ℝ) + (e₂₁.2.1 : ℝ) / (e₂₁.2.2 : ℝ) + (q : ℝ) * 15 <
        (e₀.1 : ℝ) + (e₀.2.1 : ℝ) / (e₀.2.2 : ℝ) + ((q + 1 : ℤ) : ℝ) * 15
      push_cast
      linarith

  have hTauNonInt : ∀ m j : ℤ, b6MirTau m ≠ (j : ℝ) := by
    intro m j hEq
    dsimp only [b6MirTau] at hEq
    let q : ℤ := (m - 2) / 22
    let r : ℕ := ((m - 2) % 22).toNat
    have hr : r < 22 := by dsimp [r]; omega
    let e := b6RawCrossTable.getD r (0, 1, 2)
    have hb := hTblEntry r hr
    have hd_pos : (0 : ℝ) < (e.2.2 : ℝ) := by exact_mod_cast (lt_trans hb.2.1 hb.2.2)
    have hα_pos : 0 < (e.2.1 : ℝ) / (e.2.2 : ℝ) :=
      div_pos (by exact_mod_cast hb.2.1) hd_pos
    have hα_lt : (e.2.1 : ℝ) / (e.2.2 : ℝ) < 1 :=
      (div_lt_one hd_pos).mpr (by exact_mod_cast hb.2.2)
    let N_int : ℤ := (e.1 : ℤ) + q * 15
    have hLoR : (N_int : ℝ) < (j : ℝ) := by
      dsimp [N_int]; push_cast; linarith
    have hHiR : (j : ℝ) < ((N_int + 1 : ℤ) : ℝ) := by
      dsimp [N_int]; push_cast; linarith
    have hLoZ : N_int < j := Int.cast_lt.mp hLoR
    have hHiZ : j < N_int + 1 := Int.cast_lt.mp hHiR
    omega

  have hTauLookup : ∀ (q : ℤ) (i : ℕ), i < 22 →
      let e := b6RawCrossTable.getD i (0, 1, 2)
      (e.1 : ℝ) + (e.2.1 : ℝ) / (e.2.2 : ℝ) + (q : ℝ) * 15 =
        b6MirTau (22 * q + (i : ℤ) + 2) := by
    intro q i hi
    dsimp only [b6MirTau]
    have hq : ((22 * q + (i : ℤ) + 2) - 2) / 22 = q := by omega
    have hr : (((22 * q + (i : ℤ) + 2) - 2) % 22).toNat = i := by omega
    rw [hq, hr]

  
  
  
  have hMaster2D : ∀ s t : ℝ,
      projXY (plCurve b6MirrorModelVerts s) = projXY (plCurve b6MirrorModelVerts t) →
      (∃ m : ℤ, s - t = (m : ℝ) * 15) ∨
        ((∃ ℓ₁ : ℤ, s = b6MirTau ℓ₁) ∧
         (∃ ℓ₂ : ℤ, t = b6MirTau ℓ₂) ∧
         projZ (plCurve b6MirrorModelVerts s) ≠ projZ (plCurve b6MirrorModelVerts t)) := by
    intro s t hXY
    obtain ⟨q₁, k₁, α₁, hk₁, hα₁0, hα₁1, hs_eq⟩ := hDecomp s
    obtain ⟨q₂, k₂, α₂, hk₂, hα₂0, hα₂1, ht_eq⟩ := hDecomp t
    have hEv₁ := hEvalShift k₁ α₁ q₁ hk₁ hα₁0 hα₁1
    have hEv₂ := hEvalShift k₂ α₂ q₂ hk₂ hα₂0 hα₂1
    rw [hs_eq, ht_eq] at hXY
    rw [hEv₁.1, hEv₂.1] at hXY
    injection hXY with hx hy
    rcases hDoubleClass k₁ k₂ α₁ α₂ hk₁ hk₂ hα₁0 hα₁1 hα₂0 hα₂1 hx hy with
      ⟨hk_eq, hα_eq⟩ | ⟨⟨i₁, hi₁, he₁k, hα₁_eq⟩, ⟨i₂, hi₂, he₂k, hα₂_eq⟩, hZNe⟩
    · refine Or.inl ⟨q₁ - q₂, ?_⟩
      rw [hs_eq, ht_eq, hk_eq, hα_eq]
      push_cast
      ring
    · refine Or.inr ⟨⟨22 * q₁ + (i₁ : ℤ) + 2, ?_⟩, ⟨22 * q₂ + (i₂ : ℤ) + 2, ?_⟩, ?_⟩
      · rw [hs_eq, ← he₁k, hα₁_eq]
        exact hTauLookup q₁ i₁ hi₁
      · rw [ht_eq, ← he₂k, hα₂_eq]
        exact hTauLookup q₂ i₂ hi₂
      · rw [hs_eq, ht_eq, hEv₁.2, hEv₂.2]
        exact hZNe

  have hNotRangeTau : ∀ (j : ℤ) (s : ℝ),
      s ∈ Set.Ioo (b6MirTau j) (b6MirTau (j + 1)) → ∀ ℓ : ℤ, s ≠ b6MirTau ℓ := by
    intro j s hs ℓ hEq
    by_cases hle : ℓ ≤ j
    · have := hTauStrictMono.monotone hle
      linarith [hs.1]
    · have hge : j + 1 ≤ ℓ := by omega
      have := hTauStrictMono.monotone hge
      linarith [hs.2]

  have hIsSimple : IsSimplePoly b6MirrorModelVerts := by
    refine ⟨by rw [hVLen]; norm_num, ?_⟩
    intro s hs t ht hEq
    rw [hVLen] at hs ht
    norm_num at hs ht
    rcases hMaster2D s t (congrArg projXY hEq) with ⟨m, hm⟩ | ⟨_, _, hZNe⟩
    · have hmLoR : ((-1 : ℤ) : ℝ) < (m : ℝ) := by norm_num; linarith [hs.1, ht.2]
      have hmHiR : (m : ℝ) < ((1 : ℤ) : ℝ) := by norm_num; linarith [hs.2, ht.1]
      have hmLo : -1 < m := Int.cast_lt.mp hmLoR
      have hmHi : m < 1 := Int.cast_lt.mp hmHiR
      have hm0 : m = 0 := by omega
      subst hm0
      norm_num at hm
      linarith
    · exact False.elim (hZNe (congrArg projZ hEq))

  refine ⟨hIsSimple, ?_⟩
  refine ⟨by rw [hVLen]; norm_num, hSingleKnot, ?_, ?_, ⟨b6MirTau, hTauStrictMono, ?_, hTauNonInt, ?_, ?_, ?_⟩⟩
  · 
    intro k
    have hk15 : k.val < 15 := by have := k.isLt; omega
    rw [← List.getD_eq_getElem b6MirrorModelVerts 0,
        ← List.getD_eq_getElem b6MirrorModelVerts 0]
    simp only [hVLen]
    rw [hVertGetD ((k.val + 1) % 15) (Nat.mod_lt _ (by omega)), hVertGetD k.val hk15]
    unfold projXY
    rw [hb6_0, hb6_1, hb6_0, hb6_1]
    intro hEq
    injection hEq with hx hy
    have hxZ := Int.cast_injective hx
    have hyZ := Int.cast_injective hy
    rcases hEdgeNe k.val hk15 with hneX | hneY
    · exact hneX hxZ.symm
    · exact hneY hyZ.symm
  · 
    intro j t hXY
    rcases hMaster2D (j : ℝ) t hXY with ⟨m, hm⟩ | ⟨⟨ℓ₁, hℓ₁⟩, _, _⟩
    · refine ⟨m, ?_⟩
      rw [hVLen]
      norm_num
      exact hm
    · exact False.elim (hTauNonInt ℓ₁ j hℓ₁.symm)
  · 
    intro k
    rw [hDiagLen, hVLen]
    have h22 : (k + ((2 * 11 : ℕ) : ℤ)) = k + 22 * 1 := by push_cast; ring
    rw [h22, hTauQuasiPeriod k 1]
    norm_num
  · 
    intro j k s hs t ht hXY
    rcases hMaster2D s t hXY with ⟨m, hm⟩ | ⟨⟨ℓ₁, hsℓ⟩, _, _⟩
    · refine ⟨m, ?_⟩
      rw [hVLen]
      norm_num
      exact hm
    · exact False.elim (hNotRangeTau j s hs ℓ₁ hsℓ)
  · 
    intro j k s hs hXY
    rcases hMaster2D s (b6MirTau k) hXY with ⟨m, hm⟩ | ⟨⟨ℓ₁, hsℓ⟩, _, _⟩
    · have hsEq : s = b6MirTau (k + 22 * m) := by
        rw [hTauQuasiPeriod k m]
        linarith
      exact hNotRangeTau j s hs (k + 22 * m) hsEq
    · exact False.elim (hNotRangeTau j s hs ℓ₁ hsℓ)
  · 
    intro r
    have hr11 : r.val < 11 := by have := r.isLt; omega
    have hCert := (List.all_eq_true.mp hCrossCert) r.val (List.mem_range.mpr hr11)
    dsimp only [checkMirCrossAt] at hCert
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCert
    rcases hCert with ⟨⟨⟨⟨hXInt, hYInt⟩, hZInt⟩, hDistAll⟩, hSignBool⟩
    have hc_eq : mirrorConwayDiagram[r.val]'r.isLt =
        mirrorConwayDiagram.getD r.val (0, 0, 0, 0, false) :=
      (List.getD_eq_getElem _ _ r.isLt).symm
    let c := mirrorConwayDiagram.getD r.val (0, 0, 0, 0, false)
    let a_u := c.1
    let a_o := crossingOverIn c
    let q_u : ℤ := ((a_u : ℤ) - 2) / 22
    let i_u : ℕ := (((a_u : ℤ) - 2) % 22).toNat
    let q_o : ℤ := ((a_o : ℤ) - 2) / 22
    let i_o : ℕ := (((a_o : ℤ) - 2) % 22).toNat
    have hi_u : i_u < 22 := by dsimp [i_u]; omega
    have hi_o : i_o < 22 := by dsimp [i_o]; omega
    let e_u := b6RawCrossTable.getD i_u (0, 1, 2)
    let e_o := b6RawCrossTable.getD i_o (0, 1, 2)
    let p_u := b6MirrorModelZ3.getD e_u.1 (0, 0, 0)
    let w_u := b6MirrorModelZ3.getD ((e_u.1 + 1) % 15) (0, 0, 0)
    let p_o := b6MirrorModelZ3.getD e_o.1 (0, 0, 0)
    let w_o := b6MirrorModelZ3.getD ((e_o.1 + 1) % 15) (0, 0, 0)
    let α_u : ℝ := (e_u.2.1 : ℝ) / (e_u.2.2 : ℝ)
    let α_o : ℝ := (e_o.2.1 : ℝ) / (e_o.2.2 : ℝ)
    have hbu := hTblEntry i_u hi_u
    have hbo := hTblEntry i_o hi_o
    have hdu_pos : (0 : ℝ) < (e_u.2.2 : ℝ) := by exact_mod_cast (lt_trans hbu.2.1 hbu.2.2)
    have hdo_pos : (0 : ℝ) < (e_o.2.2 : ℝ) := by exact_mod_cast (lt_trans hbo.2.1 hbo.2.2)
    have hdu_ne : (e_u.2.2 : ℝ) ≠ 0 := ne_of_gt hdu_pos
    have hdo_ne : (e_o.2.2 : ℝ) ≠ 0 := ne_of_gt hdo_pos
    have hαu_pos : 0 < α_u := div_pos (by exact_mod_cast hbu.2.1) hdu_pos
    have hαu_lt : α_u < 1 := (div_lt_one hdu_pos).mpr (by exact_mod_cast hbu.2.2)
    have hαo_pos : 0 < α_o := div_pos (by exact_mod_cast hbo.2.1) hdo_pos
    have hαo_lt : α_o < 1 := (div_lt_one hdo_pos).mpr (by exact_mod_cast hbo.2.2)
    have hu_tau : b6MirTau (a_u : ℤ) = (e_u.1 : ℝ) + α_u + (q_u : ℝ) * 15 := rfl
    have ho_tau : b6MirTau (a_o : ℤ) = (e_o.1 : ℝ) + α_o + (q_o : ℝ) * 15 := rfl
    have hEvU := hEvalShift e_u.1 α_u q_u hbu.1 (le_of_lt hαu_pos) hαu_lt
    have hEvO := hEvalShift e_o.1 α_o q_o hbo.1 (le_of_lt hαo_pos) hαo_lt
    have hDvU := hDerivShift e_u.1 α_u q_u hbu.1 hαu_pos hαu_lt
    have hDvO := hDerivShift e_o.1 α_o q_o hbo.1 hαo_pos hαo_lt
    have hLerpMul : ∀ (n d a b : ℝ), d ≠ 0 →
        ((1 - n / d) * a + (n / d) * b) * d = (d - n) * a + n * b := by
      intro n d a b hd
      have hm := div_mul_cancel₀ n hd
      linear_combination (b - a) * hm
    dsimp only
    rw [hc_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · 
      change projXY (plCurve b6MirrorModelVerts (b6MirTau (a_u : ℤ))) =
        projXY (plCurve b6MirrorModelVerts (b6MirTau (a_o : ℤ)))
      rw [hu_tau, ho_tau, hEvU.1, hEvO.1]
      have hXR : (((e_u.2.2 : ℝ) - (e_u.2.1 : ℝ)) * (p_u.1 : ℝ) +
            (e_u.2.1 : ℝ) * (w_u.1 : ℝ)) * (e_o.2.2 : ℝ) =
          (((e_o.2.2 : ℝ) - (e_o.2.1 : ℝ)) * (p_o.1 : ℝ) +
            (e_o.2.1 : ℝ) * (w_o.1 : ℝ)) * (e_u.2.2 : ℝ) := by
        exact_mod_cast hXInt
      have hYR : (((e_u.2.2 : ℝ) - (e_u.2.1 : ℝ)) * (p_u.2.1 : ℝ) +
            (e_u.2.1 : ℝ) * (w_u.2.1 : ℝ)) * (e_o.2.2 : ℝ) =
          (((e_o.2.2 : ℝ) - (e_o.2.1 : ℝ)) * (p_o.2.1 : ℝ) +
            (e_o.2.1 : ℝ) * (w_o.2.1 : ℝ)) * (e_u.2.2 : ℝ) := by
        exact_mod_cast hYInt
      ext
      · exact hLerpEq (e_u.2.1 : ℝ) (e_u.2.2 : ℝ) (p_u.1 : ℝ) (w_u.1 : ℝ)
          (e_o.2.1 : ℝ) (e_o.2.2 : ℝ) (p_o.1 : ℝ) (w_o.1 : ℝ) hdu_pos hdo_pos hXR
      · exact hLerpEq (e_u.2.1 : ℝ) (e_u.2.2 : ℝ) (p_u.2.1 : ℝ) (w_u.2.1 : ℝ)
          (e_o.2.1 : ℝ) (e_o.2.2 : ℝ) (p_o.2.1 : ℝ) (w_o.2.1 : ℝ) hdu_pos hdo_pos hYR
    · 
      change projZ (plCurve b6MirrorModelVerts (b6MirTau (a_u : ℤ))) <
        projZ (plCurve b6MirrorModelVerts (b6MirTau (a_o : ℤ)))
      rw [hu_tau, ho_tau, hEvU.2, hEvO.2]
      have hZR : (((e_u.2.2 : ℝ) - (e_u.2.1 : ℝ)) * (p_u.2.2 : ℝ) +
            (e_u.2.1 : ℝ) * (w_u.2.2 : ℝ)) * (e_o.2.2 : ℝ) <
          (((e_o.2.2 : ℝ) - (e_o.2.1 : ℝ)) * (p_o.2.2 : ℝ) +
            (e_o.2.1 : ℝ) * (w_o.2.2 : ℝ)) * (e_u.2.2 : ℝ) := by
        exact_mod_cast hZInt
      exact hLerpLt (e_u.2.1 : ℝ) (e_u.2.2 : ℝ) (p_u.2.2 : ℝ) (w_u.2.2 : ℝ)
        (e_o.2.1 : ℝ) (e_o.2.2 : ℝ) (p_o.2.2 : ℝ) (w_o.2.2 : ℝ) hdu_pos hdo_pos hZR
    · 
      intro r' hr'ne hEqXY
      have hr'11 : r'.val < 11 := by have := r'.isLt; omega
      have hr'val_ne : r'.val ≠ r.val := Fin.val_ne_of_ne hr'ne
      have hDistItem := (List.all_eq_true.mp hDistAll) r'.val (List.mem_range.mpr hr'11)
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hDistItem
      rcases hDistItem with hbad | hXNeInt
      · exact hr'val_ne hbad
      · have hc'_eq : mirrorConwayDiagram[r'.val]'r'.isLt =
            mirrorConwayDiagram.getD r'.val (0, 0, 0, 0, false) :=
          (List.getD_eq_getElem _ _ r'.isLt).symm
        rw [hc'_eq] at hEqXY
        let a_u' := (mirrorConwayDiagram.getD r'.val (0, 0, 0, 0, false)).1
        let q_u' : ℤ := ((a_u' : ℤ) - 2) / 22
        let i_u' : ℕ := (((a_u' : ℤ) - 2) % 22).toNat
        have hi_u' : i_u' < 22 := by dsimp [i_u']; omega
        let e_u' := b6RawCrossTable.getD i_u' (0, 1, 2)
        let p_u' := b6MirrorModelZ3.getD e_u'.1 (0, 0, 0)
        let w_u' := b6MirrorModelZ3.getD ((e_u'.1 + 1) % 15) (0, 0, 0)
        let α_u' : ℝ := (e_u'.2.1 : ℝ) / (e_u'.2.2 : ℝ)
        have hbu' := hTblEntry i_u' hi_u'
        have hdu'_pos : (0 : ℝ) < (e_u'.2.2 : ℝ) := by exact_mod_cast (lt_trans hbu'.2.1 hbu'.2.2)
        have hdu'_ne : (e_u'.2.2 : ℝ) ≠ 0 := ne_of_gt hdu'_pos
        have hαu'_pos : 0 < α_u' := div_pos (by exact_mod_cast hbu'.2.1) hdu'_pos
        have hαu'_lt : α_u' < 1 := (div_lt_one hdu'_pos).mpr (by exact_mod_cast hbu'.2.2)
        have hu'_tau : b6MirTau (a_u' : ℤ) = (e_u'.1 : ℝ) + α_u' + (q_u' : ℝ) * 15 := rfl
        have hEvU' := hEvalShift e_u'.1 α_u' q_u' hbu'.1 (le_of_lt hαu'_pos) hαu'_lt
        change projXY (plCurve b6MirrorModelVerts (b6MirTau (a_u : ℤ))) =
          projXY (plCurve b6MirrorModelVerts (b6MirTau (a_u' : ℤ))) at hEqXY
        rw [hu_tau, hu'_tau, hEvU.1, hEvU'.1] at hEqXY
        have hEqX := congrArg Prod.fst hEqXY
        dsimp only [α_u, α_u'] at hEqX
        have hXu := hLerpMul (e_u.2.1 : ℝ) (e_u.2.2 : ℝ) (p_u.1 : ℝ) (w_u.1 : ℝ) hdu_ne
        have hXu' := hLerpMul (e_u'.2.1 : ℝ) (e_u'.2.2 : ℝ) (p_u'.1 : ℝ) (w_u'.1 : ℝ) hdu'_ne
        have hCrossX : (((e_u.2.2 : ℝ) - (e_u.2.1 : ℝ)) * (p_u.1 : ℝ) +
              (e_u.2.1 : ℝ) * (w_u.1 : ℝ)) * (e_u'.2.2 : ℝ) =
            (((e_u'.2.2 : ℝ) - (e_u'.2.1 : ℝ)) * (p_u'.1 : ℝ) +
              (e_u'.2.1 : ℝ) * (w_u'.1 : ℝ)) * (e_u.2.2 : ℝ) := by
          rw [← hXu, ← hXu', hEqX]
          ring
        have hCrossXZ : ((e_u.2.2 - e_u.2.1) * p_u.1 + e_u.2.1 * w_u.1) * e_u'.2.2 =
            ((e_u'.2.2 - e_u'.2.1) * p_u'.1 + e_u'.2.1 * w_u'.1) * e_u.2.2 := by
          exact_mod_cast hCrossX
        exact hXNeInt hCrossXZ
    · 
      change if crossingIsPos c then
          0 < (deriv (projXY ∘ plCurve b6MirrorModelVerts) (b6MirTau (a_o : ℤ))).1 *
                (deriv (projXY ∘ plCurve b6MirrorModelVerts) (b6MirTau (a_u : ℤ))).2 -
              (deriv (projXY ∘ plCurve b6MirrorModelVerts) (b6MirTau (a_o : ℤ))).2 *
                (deriv (projXY ∘ plCurve b6MirrorModelVerts) (b6MirTau (a_u : ℤ))).1
        else
          (deriv (projXY ∘ plCurve b6MirrorModelVerts) (b6MirTau (a_o : ℤ))).1 *
              (deriv (projXY ∘ plCurve b6MirrorModelVerts) (b6MirTau (a_u : ℤ))).2 -
            (deriv (projXY ∘ plCurve b6MirrorModelVerts) (b6MirTau (a_o : ℤ))).2 *
              (deriv (projXY ∘ plCurve b6MirrorModelVerts) (b6MirTau (a_u : ℤ))).1 < 0
      rw [hu_tau, ho_tau, hDvU, hDvO]
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hSignBool
      rcases hSignBool with ⟨hPos, hDetPos⟩ | ⟨hNeg, hDetNeg⟩
      · rw [if_pos hPos]
        have hDetPosR : (0 : ℝ) <
            (((w_o.1 - p_o.1) * (w_u.2.1 - p_u.2.1) -
              (w_o.2.1 - p_o.2.1) * (w_u.1 - p_u.1) : ℤ) : ℝ) := by
          exact_mod_cast hDetPos
        push_cast at hDetPosR
        linarith
      · have hc_neg : ¬ (crossingIsPos c = true) := by
          dsimp [c]; rw [hNeg]; decide
        rw [if_neg hc_neg]
        have hDetNegR :
            (((w_o.1 - p_o.1) * (w_u.2.1 - p_u.2.1) -
              (w_o.2.1 - p_o.2.1) * (w_u.1 - p_u.1) : ℤ) : ℝ) < 0 := by
          exact_mod_cast hDetNeg
        push_cast at hDetNegR
        linarith


theorem conway_b6_diagram_and_avoidance : IsSimplePoly frame6BlueVerts ∧
    ValidRoundingRadius frame6BlueVerts (1 / 4096 : ℝ) ∧
    Disjoint (Set.range (smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ))) rbgInitAvoid3 ∧
    Disjoint (Set.range (smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ))) rInTorus3 ∧
    Disjoint (Set.range (smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ))) meridianCorridor3 ∧
    ∀ B_init : Knot,
      B_init.curve = smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ) →
      RepresentsDiagram B_init mirrorConwayDiagram :=
by
  obtain ⟨hSimp6, hVal6⟩ := frame6_blue_simple_and_valid_radius
  obtain ⟨hPolyAvoid, hCornerAvoid⟩ := frame6_blue_poly_and_corners_avoid
  have hEnvSub : Set.range (smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ)) ⊆
      plPolyImage frame6BlueVerts ∪
        ⋃ k : Fin frame6BlueVerts.length, cornerTri frame6BlueVerts (1 / 4096 : ℝ) k :=
    corner_round_avoidance_and_radius_tools.1 frame6BlueVerts (1 / 4096 : ℝ)
      hSimp6.1 (by norm_num) (by norm_num)
  have hEnvAvoid : Disjoint
      (plPolyImage frame6BlueVerts ∪
        ⋃ k : Fin frame6BlueVerts.length, cornerTri frame6BlueVerts (1 / 4096 : ℝ) k)
      (rbgInitAvoid3 ∪ rInTorus3 ∪ meridianCorridor3) :=
    Disjoint.union_left hPolyAvoid (Set.disjoint_iUnion_left.mpr hCornerAvoid)
  have hRangeAvoid : Disjoint
      (Set.range (smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ)))
      (rbgInitAvoid3 ∪ rInTorus3 ∪ meridianCorridor3) :=
    Disjoint.mono_left hEnvSub hEnvAvoid
  have hAvoidInit : Disjoint
      (Set.range (smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ))) rbgInitAvoid3 :=
    Disjoint.mono_right (fun _ hx => Or.inl (Or.inl hx)) hRangeAvoid
  have hAvoidRin : Disjoint
      (Set.range (smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ))) rInTorus3 :=
    Disjoint.mono_right (fun _ hx => Or.inl (Or.inr hx)) hRangeAvoid
  have hAvoidCorr : Disjoint
      (Set.range (smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ))) meridianCorridor3 :=
    Disjoint.mono_right (fun _ hx => Or.inr hx) hRangeAvoid
  refine ⟨hSimp6, hVal6, hAvoidInit, hAvoidRin, hAvoidCorr, ?_⟩
  intro B_init hB_eq
  obtain ⟨hSimpMir, hProjMir⟩ := b6_mirror_model_simple_and_projects
  obtain ⟨P_b6, P_mir, hVb6, hVmir, hDelta⟩ :=
    frame6_blue_delta_equiv_mirror_model hSimp6 hSimpMir
  have hProjPmir : ProjectsPolygonalTo P_mir.vertices mirrorConwayDiagram := by
    rw [hVmir]
    exact hProjMir
  obtain ⟨ε_mir, Ktilde, hValMir, hKtilde_eq, hProjDir⟩ :=
    polygonal_projection_rounds_to_smooth_diagram P_mir mirrorConwayDiagram hDelta.2.1 hProjPmir
  have hValPb6 : ValidRoundingRadius P_b6.vertices (1 / 4096 : ℝ) := by
    rw [hVb6]
    exact hVal6
  have hBPb6 : B_init.curve = smoothCornerRound P_b6.vertices (1 / 4096 : ℝ) := by
    rw [hVb6]
    exact hB_eq
  obtain ⟨Φ, hΦ⟩ :=
    pl_delta_equiv_rounded_smooth_isotopic P_b6 P_mir hDelta
      (1 / 4096 : ℝ) ε_mir hValPb6 hValMir B_init Ktilde hBPb6 hKtilde_eq
  exact ⟨Φ, Ktilde, hΦ, hProjDir⟩

