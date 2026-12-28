import ChallengeDeps
import Mathlib
import Submission.Defs.TraceSibling.Part01
import Submission.Shared.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem shifted_rounded_inscribed_smooth_isotopic (K : Knot) :
    ∃ N₂ : ℕ, 3 ≤ N₂ ∧
      ∀ N : ℕ, N₂ ≤ N → ∀ θ₀ : ℝ, ∀ P₀ : PLKnot,
        P₀.vertices = shiftedInscribedVertices K θ₀ N →
        P₀.IsSimple →
        ValidRoundingRadius P₀.vertices (1 / 4 : ℝ) →
        ∃ K_ε : Knot,
          K_ε.curve = smoothCornerRound P₀.vertices (1 / 4 : ℝ) ∧
          SmoothlyAmbIsotopicSet (Set.range K.curve) (Set.range K_ε.curve) :=
by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ne : (2 : ℝ) * Real.pi ≠ 0 := ne_of_gt h2pi_pos
  have hget_congr : ∀ (L : List R3) (a b : ℕ) (hab : a = b)
      (ha : a < L.length) (hb : b < L.length), L[a]'ha = L[b]'hb := by
    rintro _ a _ rfl _ _
    rfl

  
  
  
  have hSymmSmooth : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    unfold symmStep
    exact ((Real.smoothTransition.contDiff.add contDiff_const).sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2

  have hSymmIcc : ∀ x : ℝ, symmStep x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    unfold symmStep
    have h1 := Real.smoothTransition.nonneg x
    have h2 := Real.smoothTransition.le_one x
    have h3 := Real.smoothTransition.nonneg (1 - x)
    have h4 := Real.smoothTransition.le_one (1 - x)
    exact ⟨by linarith, by linarith⟩

  have hSymmOne : ∀ x : ℝ, 1 ≤ x → symmStep x = 1 := by
    intro x hx
    unfold symmStep
    rw [Real.smoothTransition.one_of_one_le hx,
        Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring

  have hSymmRefl : ∀ x : ℝ, symmStep (1 - x) = 1 - symmStep x := by
    intro x
    unfold symmStep
    rw [sub_sub_cancel]
    ring

  have hSymmHalf : ∀ x : ℝ, 1 / 2 ≤ x → 1 / 2 ≤ symmStep x := by
    intro x hx
    unfold symmStep
    have hmono : Real.smoothTransition (1 - x) ≤ Real.smoothTransition x :=
      Real.smoothTransition.monotone (by linarith)
    linarith

  let ψ : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    (contDiff_const.mul
      (hSymmSmooth.comp ((contDiff_id.add contDiff_const).div_const 2))).sub contDiff_const
  have hψ_cont : Continuous ψ := hψ_smooth.continuous

  have hUnitDeriv : ∀ w : ℝ, HasDerivAt smoothAbsUnit (ψ w) w := by
    intro w
    unfold smoothAbsUnit
    exact (intervalIntegral.integral_hasDerivAt_right
      (hψ_cont.intervalIntegrable (-1) w)
      (hψ_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds w))
      hψ_cont.continuousAt).const_add 1

  have hUnitDiff : Differentiable ℝ smoothAbsUnit :=
    fun w => (hUnitDeriv w).differentiableAt

  have hUnitEven : ∀ w : ℝ, smoothAbsUnit (-w) = smoothAbsUnit w := by
    let fEven : ℝ → ℝ := fun w => smoothAbsUnit (-w) - smoothAbsUnit w
    have hfDeriv : ∀ w : ℝ, HasDerivAt fEven 0 w := by
      intro w
      have hd1 : HasDerivAt (fun x => smoothAbsUnit (-x)) (ψ (-w) * (-1)) w :=
        (hUnitDeriv (-w)).comp w (hasDerivAt_id w).neg
      have hd2 : HasDerivAt fEven (ψ (-w) * (-1) - ψ w) w := hd1.sub (hUnitDeriv w)
      have hval : ψ (-w) * (-1) - ψ w = 0 := by
        dsimp only [ψ]
        have harg : (-w + 1) / 2 = 1 - (w + 1) / 2 := by ring
        rw [harg, hSymmRefl]
        ring
      rwa [hval] at hd2
    have hfConst := is_const_of_deriv_eq_zero
      (fun w => (hfDeriv w).differentiableAt)
      (fun w => (hfDeriv w).deriv)
    intro w
    have hw0 : fEven w = fEven 0 := hfConst w 0
    dsimp only [fEven] at hw0
    rw [neg_zero, sub_self] at hw0
    linarith

  have hUnitNegOne : smoothAbsUnit (-1) = 1 := by
    unfold smoothAbsUnit
    rw [intervalIntegral.integral_same, add_zero]

  have hUnitOne : smoothAbsUnit 1 = 1 := by
    have h := hUnitEven 1
    rw [hUnitNegOne] at h
    exact h.symm

  have hUnitOuterAndLower :
      (∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w) ∧
      (∀ w : ℝ, w ≤ smoothAbsUnit w) := by
    let g : ℝ → ℝ := fun w => w - smoothAbsUnit w
    have hgDeriv : ∀ w : ℝ, HasDerivAt g (1 - ψ w) w :=
      fun w => (hasDerivAt_id w).sub (hUnitDeriv w)
    have hgDiff : Differentiable ℝ g := fun w => (hgDeriv w).differentiableAt
    have hgMono : Monotone g := by
      apply monotone_of_hasDerivAt_nonneg hgDeriv
      intro w
      change 0 ≤ 1 - ψ w
      dsimp only [ψ]
      have hle1 : symmStep ((w + 1) / 2) ≤ 1 := (hSymmIcc ((w + 1) / 2)).2
      linarith
    have hgAnti : AntitoneOn g (Set.Ici 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 1) hgDiff.continuous.continuousOn
        hgDiff.differentiableOn
      intro x hx
      rw [interior_Ici, Set.mem_Ioi] at hx
      rw [(hgDeriv x).deriv]
      dsimp only [ψ]
      rw [hSymmOne ((x + 1) / 2) (by linarith)]
      linarith
    have hg1 : g 1 = 0 := by
      dsimp only [g]
      rw [hUnitOne, sub_self]
    refine ⟨?_, ?_⟩
    · intro w hw
      have hle : g w ≤ g 1 := hgAnti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw) hw
      have hge : g 1 ≤ g w := hgMono hw
      have hgw : g w = 0 := by linarith
      dsimp only [g] at hgw
      linarith
    · intro w
      rcases le_total w 1 with hw | hw
      · have hle : g w ≤ g 1 := hgMono hw
        dsimp only [g] at hle
        linarith
      · have hle : g w ≤ g 1 := hgAnti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw) hw
        dsimp only [g] at hle
        linarith

  have hUnitUpper : ∀ w : ℝ, |w| ≤ 1 → smoothAbsUnit w ≤ 1 := by
    have hMonoNonneg : MonotoneOn smoothAbsUnit (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hUnitDiff.continuous.continuousOn
        hUnitDiff.differentiableOn
      intro x hx
      rw [interior_Ici, Set.mem_Ioi] at hx
      rw [(hUnitDeriv x).deriv]
      dsimp only [ψ]
      have hhalf : 1 / 2 ≤ symmStep ((x + 1) / 2) :=
        hSymmHalf ((x + 1) / 2) (by linarith)
      linarith
    intro w hw
    have hAbsEq : smoothAbsUnit |w| = smoothAbsUnit w := by
      rcases abs_choice w with h | h <;> rw [h]
      exact hUnitEven w
    rw [← hAbsEq, ← hUnitOne]
    exact hMonoNonneg (Set.mem_Ici.mpr (abs_nonneg w)) (Set.mem_Ici.mpr (by norm_num)) hw

  have hAbsQ_eq : ∀ u : ℝ, smoothAbs (1 / 4 : ℝ) u = (1 / 4 : ℝ) * smoothAbsUnit (4 * u) := by
    intro u
    unfold smoothAbs
    simp only [show ¬ (1 / 4 : ℝ) ≤ 0 by norm_num, ↓reduceIte]
    congr 2
    ring

  have hAbsQ_even : ∀ u : ℝ, smoothAbs (1 / 4 : ℝ) (-u) = smoothAbs (1 / 4 : ℝ) u := by
    intro u
    rw [hAbsQ_eq, hAbsQ_eq, show 4 * (-u) = -(4 * u) by ring, hUnitEven]

  have hAbsQ_ge : ∀ u : ℝ, u ≤ smoothAbs (1 / 4 : ℝ) u := by
    intro u
    rw [hAbsQ_eq]
    linarith [hUnitOuterAndLower.2 (4 * u)]

  have hAbsQ_pos : ∀ u : ℝ, 1 / 4 ≤ u → smoothAbs (1 / 4 : ℝ) u = u := by
    intro u hu
    rw [hAbsQ_eq, hUnitOuterAndLower.1 (4 * u) (by linarith)]
    ring

  have hAbsQ_neg : ∀ u : ℝ, u ≤ -(1 / 4 : ℝ) → smoothAbs (1 / 4 : ℝ) u = -u := by
    intro u hu
    rw [← hAbsQ_even u, hAbsQ_pos (-u) (by linarith)]

  have hAbsQ_le_half : ∀ u : ℝ, |u| ≤ 1 / 2 → smoothAbs (1 / 4 : ℝ) u ≤ 1 / 2 := by
    intro u hu
    rw [abs_le] at hu
    by_cases h1 : u ≤ -(1 / 4 : ℝ)
    · rw [hAbsQ_neg u h1]; linarith
    · by_cases h2 : (1 / 4 : ℝ) ≤ u
      · rw [hAbsQ_pos u h2]; linarith
      · rw [hAbsQ_eq]
        have hw : |4 * u| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        linarith [hUnitUpper (4 * u) hw]

  have hAbsQ_deriv : ∀ u : ℝ, HasDerivAt (smoothAbs (1 / 4 : ℝ)) (ψ (4 * u)) u := by
    intro u
    have hfn : smoothAbs (1 / 4 : ℝ) = fun x : ℝ => (1 / 4 : ℝ) * smoothAbsUnit (4 * x) :=
      funext hAbsQ_eq
    rw [hfn]
    have hd1 : HasDerivAt (fun x : ℝ => 4 * x) (4 * 1) u := (hasDerivAt_id u).const_mul 4
    have hd2 : HasDerivAt (fun x : ℝ => (1 / 4 : ℝ) * smoothAbsUnit (4 * x))
        ((1 / 4 : ℝ) * (ψ (4 * u) * (4 * 1))) u :=
      ((hUnitDeriv (4 * u)).comp u hd1).const_mul (1 / 4 : ℝ)
    have hval : (1 / 4 : ℝ) * (ψ (4 * u) * (4 * 1)) = ψ (4 * u) := by ring
    rwa [hval] at hd2

  have hCornerLocal : ∀ (V : List R3), 3 ≤ V.length →
      ∀ (v : ℤ → R3),
        (∀ (m : ℤ) (hm : (m % (V.length : ℤ)).toNat < V.length),
          V[(m % (V.length : ℤ)).toNat]'hm = v m) →
        ∀ (k : ℤ) (t : ℝ),
          |(V.length : ℝ) * t / (2 * Real.pi) - (k : ℝ)| ≤ 1 / 2 →
          ‖smoothCornerRound V (1 / 4 : ℝ) t - v k‖ ≤
            (1 / 2 : ℝ) * max ‖v k - v (k - 1)‖ ‖v (k + 1) - v k‖ ∧
          ∃ ϑ ∈ Set.Icc (0 : ℝ) 1,
            deriv (smoothCornerRound V (1 / 4 : ℝ)) t =
              ((V.length : ℝ) / (2 * Real.pi)) •
                ((1 - ϑ) • (v k - v (k - 1)) + ϑ • (v (k + 1) - v k)) := by
    intro V hV3 v hv k t htk
    let n : ℕ := V.length
    have hn_ne : V.length ≠ 0 := by omega
    have hn_pos : 0 < n := by omega
    have hnZ_pos : (0 : ℤ) < (n : ℤ) := by omega
    have hnZ_ne : (n : ℤ) ≠ 0 := by omega
    let idx : ℤ → ℕ := fun m => (m % (n : ℤ)).toNat
    have hidx_lt : ∀ m : ℤ, idx m < n := by
      intro m
      dsimp only [idx]
      have h0 := Int.emod_nonneg m hnZ_ne
      have h1 := Int.emod_lt_of_pos m hnZ_pos
      omega
    have hidx_cast : ∀ m : ℤ, (idx m : ℤ) = m % (n : ℤ) := by
      intro m
      exact Int.toNat_of_nonneg (Int.emod_nonneg m hnZ_ne)
    have hidx_curr : ∀ m : ℤ, idx m % n = idx m :=
      fun m => Nat.mod_eq_of_lt (hidx_lt m)
    have hidx_next : ∀ m : ℤ, (idx m + 1) % n = idx (m + 1) := by
      intro m
      suffices h : (((idx m + 1) % n : ℕ) : ℤ) = (idx (m + 1) : ℤ) from Nat.cast_injective h
      rw [Int.natCast_emod, Nat.cast_add, Nat.cast_one, hidx_cast m, hidx_cast (m + 1),
        Int.add_emod, Int.emod_emod, ← Int.add_emod]
    have hidx_prev : ∀ m : ℤ, (idx m + n - 1) % n = idx (m - 1) := by
      intro m
      have hsub : idx m + n - 1 = idx m + (n - 1) := by omega
      rw [hsub]
      suffices h : (((idx m + (n - 1)) % n : ℕ) : ℤ) = (idx (m - 1) : ℤ) from
        Nat.cast_injective h
      rw [Int.natCast_emod, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
        hidx_cast m, hidx_cast (m - 1), Int.add_emod, Int.emod_emod, ← Int.add_emod]
      have hring : m + ((n : ℤ) - 1) = (m - 1) + (n : ℤ) := by ring
      rw [hring, Int.add_emod_right]
    let s_fn : ℝ → ℝ := fun τ => (n : ℝ) * τ / (2 * Real.pi)
    have hSCR_branch : ∀ τ : ℝ,
        let m : ℤ := Int.floor (s_fn τ + 1 / 2)
        let u_m : ℝ := s_fn τ - (m : ℝ)
        smoothCornerRound V (1 / 4 : ℝ) τ =
          v m + (u_m / 2) • ((v m - v (m - 1)) + (v (m + 1) - v m)) +
            (smoothAbs (1 / 4 : ℝ) u_m / 2) • ((v (m + 1) - v m) - (v m - v (m - 1))) := by
      intro τ
      let m : ℤ := Int.floor (s_fn τ + 1 / 2)
      unfold smoothCornerRound
      simp only [hn_ne, ↓reduceDIte]
      have h_prev : V[(idx m + n - 1) % n]'(Nat.mod_lt _ hn_pos) = v (m - 1) :=
        (hget_congr V _ (idx (m - 1)) (hidx_prev m) _ (hidx_lt (m - 1))).trans
          (hv (m - 1) (hidx_lt (m - 1)))
      have h_curr : V[idx m % n]'(Nat.mod_lt _ hn_pos) = v m :=
        (hget_congr V _ (idx m) (hidx_curr m) _ (hidx_lt m)).trans
          (hv m (hidx_lt m))
      have h_next : V[(idx m + 1) % n]'(Nat.mod_lt _ hn_pos) = v (m + 1) :=
        (hget_congr V _ (idx (m + 1)) (hidx_next m) _ (hidx_lt (m + 1))).trans
          (hv (m + 1) (hidx_lt (m + 1)))
      dsimp only [n, s_fn, m, idx] at h_prev h_curr h_next ⊢
      rw [h_prev, h_curr, h_next]
    let d_in : R3 := v k - v (k - 1)
    let d_out : R3 := v (k + 1) - v k
    let F_k : ℝ → R3 := fun τ =>
      v k + ((s_fn τ - (k : ℝ)) / 2) • (d_in + d_out) +
        (smoothAbs (1 / 4 : ℝ) (s_fn τ - (k : ℝ)) / 2) • (d_out - d_in)
    let W_k : Set ℝ := {τ : ℝ | (k : ℝ) - 3 / 4 < s_fn τ ∧ s_fn τ < (k : ℝ) + 3 / 4}
    have hs_cont : Continuous s_fn :=
      (continuous_const.mul continuous_id).div_const (2 * Real.pi)
    have hWk_open : IsOpen W_k :=
      (isOpen_lt continuous_const hs_cont).inter (isOpen_lt hs_cont continuous_const)
    have hEq_Wk : Set.EqOn (smoothCornerRound V (1 / 4 : ℝ)) F_k W_k := by
      intro τ ⟨hlo, hhi⟩
      rw [hSCR_branch τ]
      dsimp only [F_k, d_in, d_out]
      let m : ℤ := Int.floor (s_fn τ + 1 / 2)
      change v m + ((s_fn τ - (m : ℝ)) / 2) • ((v m - v (m - 1)) + (v (m + 1) - v m)) +
          (smoothAbs (1 / 4 : ℝ) (s_fn τ - (m : ℝ)) / 2) •
            ((v (m + 1) - v m) - (v m - v (m - 1))) = _
      have hm_le_real : (m : ℝ) ≤ s_fn τ + 1 / 2 := Int.floor_le _
      have hm_gt_real : s_fn τ + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
      have hm_gt : k - 2 < m := by
        have h : ((k - 2 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
        exact_mod_cast h
      have hm_lt : m < k + 2 := by
        have h : (m : ℝ) < ((k + 2 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast h
      have hm_cases : m = k - 1 ∨ m = k ∨ m = k + 1 := by omega
      rcases hm_cases with hm_eq | hm_eq | hm_eq
      · rw [hm_eq] at hm_gt_real ⊢
        have hu_k : s_fn τ - (k : ℝ) ≤ -(1 / 4 : ℝ) := by push_cast at hm_gt_real; linarith
        have hu_m : (1 / 4 : ℝ) ≤ s_fn τ - ((k - 1 : ℤ) : ℝ) := by push_cast; linarith
        have hmp1 : k - 1 + 1 = k := by omega
        rw [hAbsQ_pos _ hu_m, hAbsQ_neg _ hu_k, hmp1]
        push_cast
        module
      · rw [hm_eq]
      · rw [hm_eq] at hm_le_real ⊢
        have hu_k : (1 / 4 : ℝ) ≤ s_fn τ - (k : ℝ) := by push_cast at hm_le_real; linarith
        have hu_m : s_fn τ - ((k + 1 : ℤ) : ℝ) ≤ -(1 / 4 : ℝ) := by push_cast; linarith
        have hmm1 : k + 1 - 1 = k := by omega
        rw [hAbsQ_neg _ hu_m, hAbsQ_pos _ hu_k, hmm1]
        push_cast
        module
    have ht_Wk : t ∈ W_k := by
      have habs := abs_le.mp htk
      change (k : ℝ) - 3 / 4 < s_fn t ∧ s_fn t < (k : ℝ) + 3 / 4
      dsimp only [s_fn, n]
      exact ⟨by linarith, by linarith⟩
    refine ⟨?_, ?_⟩
    · rw [hEq_Wk ht_Wk]
      dsimp only [F_k]
      let u : ℝ := s_fn t - (k : ℝ)
      let a : ℝ := (smoothAbs (1 / 4 : ℝ) u - u) / 2
      let b : ℝ := (smoothAbs (1 / 4 : ℝ) u + u) / 2
      have ha_nn : 0 ≤ a := by dsimp only [a]; linarith [hAbsQ_ge u]
      have hb_nn : 0 ≤ b := by
        dsimp only [b]
        have h := hAbsQ_ge (-u)
        rw [hAbsQ_even u] at h
        linarith
      have hab_sum : a + b ≤ 1 / 2 := by
        have hsum : a + b = smoothAbs (1 / 4 : ℝ) u := by dsimp only [a, b]; ring
        rw [hsum]
        exact hAbsQ_le_half u htk
      have hdiff_eq : v k + (u / 2) • (d_in + d_out) +
          (smoothAbs (1 / 4 : ℝ) u / 2) • (d_out - d_in) - v k =
          (-a) • d_in + b • d_out := by
        dsimp only [a, b]
        module
      rw [hdiff_eq]
      let M_d : ℝ := max ‖d_in‖ ‖d_out‖
      have hM_nn : 0 ≤ M_d := le_max_of_le_left (norm_nonneg _)
      calc ‖(-a) • d_in + b • d_out‖
          ≤ ‖(-a) • d_in‖ + ‖b • d_out‖ := norm_add_le _ _
        _ = |(-a)| * ‖d_in‖ + |b| * ‖d_out‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ = a * ‖d_in‖ + b * ‖d_out‖ := by
            rw [abs_neg, abs_of_nonneg ha_nn, abs_of_nonneg hb_nn]
        _ ≤ a * M_d + b * M_d :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha_nn)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hb_nn)
        _ = (a + b) * M_d := by ring
        _ ≤ (1 / 2 : ℝ) * M_d := mul_le_mul_of_nonneg_right hab_sum hM_nn
    · let u : ℝ := s_fn t - (k : ℝ)
      let c_spd : ℝ := (n : ℝ) / (2 * Real.pi)
      have hs_deriv : HasDerivAt (fun τ => s_fn τ - (k : ℝ)) c_spd t := by
        have hfn : (fun τ => s_fn τ - (k : ℝ)) = fun τ => c_spd * τ - (k : ℝ) := by
          funext τ
          dsimp only [s_fn, c_spd]
          ring
        rw [hfn]
        have hd := ((hasDerivAt_id t).const_mul c_spd).sub_const (k : ℝ)
        rwa [mul_one] at hd
      have hFk_deriv : HasDerivAt F_k
          ((c_spd / 2) • (d_in + d_out) + ((ψ (4 * u) * c_spd) / 2) • (d_out - d_in)) t := by
        have hd1 : HasDerivAt (fun τ => (s_fn τ - (k : ℝ)) / 2) (c_spd / 2) t :=
          hs_deriv.div_const 2
        have hd2_raw := (hAbsQ_deriv (s_fn t - (k : ℝ))).comp t hs_deriv
        have hd2_comp : HasDerivAt (fun τ => smoothAbs (1 / 4 : ℝ) (s_fn τ - (k : ℝ)))
            (ψ (4 * u) * c_spd) t := hd2_raw
        have hd2 : HasDerivAt (fun τ => smoothAbs (1 / 4 : ℝ) (s_fn τ - (k : ℝ)) / 2)
            ((ψ (4 * u) * c_spd) / 2) t :=
          hd2_comp.div_const 2
        have hd_sum := ((hd1.smul_const (d_in + d_out)).const_add (v k)).add
          (hd2.smul_const (d_out - d_in))
        exact hd_sum
      have hEv : smoothCornerRound V (1 / 4 : ℝ) =ᶠ[nhds t] F_k :=
        Filter.eventuallyEq_of_mem (hWk_open.mem_nhds ht_Wk) hEq_Wk
      have hSCR_deriv : HasDerivAt (smoothCornerRound V (1 / 4 : ℝ))
          ((c_spd / 2) • (d_in + d_out) + ((ψ (4 * u) * c_spd) / 2) • (d_out - d_in)) t :=
        hFk_deriv.congr_of_eventuallyEq hEv
      let ϑ : ℝ := symmStep ((4 * u + 1) / 2)
      refine ⟨ϑ, hSymmIcc ((4 * u + 1) / 2), ?_⟩
      rw [hSCR_deriv.deriv]
      have hψ_eq : ψ (4 * u) = 2 * ϑ - 1 := rfl
      rw [hψ_eq]
      dsimp only [c_spd, n, d_in, d_out]
      module

  
  
  
  have hPerZ : ∀ {E : Type} (f : ℝ → E),
      (∀ x : ℝ, f (x + 2 * Real.pi) = f x) →
      ∀ (x : ℝ) (q : ℤ), f (x + (q : ℝ) * (2 * Real.pi)) = f x := by
    intro E f hper
    have hnat : ∀ (m : ℕ) (x : ℝ), f (x + (m : ℝ) * (2 * Real.pi)) = f x := by
      intro m
      induction m with
      | zero => intro x; simp
      | succ m ih =>
          intro x
          have heq : x + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) =
              (x + (m : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
          rw [heq, hper, ih]
    intro x q
    cases q with
    | ofNat m => simpa using hnat m x
    | negSucc m =>
        have h1 := hnat (m + 1) (x + (Int.negSucc m : ℝ) * (2 * Real.pi))
        have heq : (x + (Int.negSucc m : ℝ) * (2 * Real.pi)) +
            ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) = x := by push_cast; ring
        rw [heq] at h1
        exact h1.symm

  have hGlobalBound_of_per : ∀ (f : ℝ → R3),
      Continuous f → (∀ x : ℝ, f (x + 2 * Real.pi) = f x) →
      ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, ‖f x‖ ≤ M := by
    intro f hcont hper
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (0 : ℝ) (2 * Real.pi)) hcont.continuousOn
    refine ⟨max 1 C, by positivity, fun x => ?_⟩
    let q : ℤ := Int.floor (x / (2 * Real.pi))
    let r : ℝ := x - (q : ℝ) * (2 * Real.pi)
    have hr_mem : r ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have h1 := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (x / (2 * Real.pi)))
      have h2 := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (x / (2 * Real.pi)))
      exact ⟨by dsimp only [r]; linarith, by dsimp only [r]; linarith⟩
    have hx_eq : x = r + (q : ℝ) * (2 * Real.pi) := by dsimp only [r]; ring
    rw [hx_eq, hPerZ f hper r q]
    exact le_trans (hC r hr_mem) (le_max_right 1 C)

  have hK_diff : Differentiable ℝ K.curve := K.smooth.differentiable (by decide)
  have hdK_smooth2 : ContDiff ℝ 2 (deriv K.curve) :=
    (K.smooth.of_le (by decide : ((2 : WithTop ℕ∞) + 1) ≤ (⊤ : ℕ∞))).deriv'
  have hdK_diff : Differentiable ℝ (deriv K.curve) := hdK_smooth2.differentiable (by decide)
  have hdK_cont : Continuous (deriv K.curve) := hdK_smooth2.continuous
  have hddK_cont : Continuous (deriv (deriv K.curve)) :=
    hdK_smooth2.continuous_deriv (by decide)

  have hdK_per : ∀ x : ℝ, deriv K.curve (x + 2 * Real.pi) = deriv K.curve x := by
    intro x
    rw [← deriv_comp_add_const K.curve (2 * Real.pi) x]
    have hfn : (fun y => K.curve (y + 2 * Real.pi)) = K.curve := funext K.periodic
    rw [hfn]

  have hddK_per : ∀ x : ℝ,
      deriv (deriv K.curve) (x + 2 * Real.pi) = deriv (deriv K.curve) x := by
    intro x
    rw [← deriv_comp_add_const (deriv K.curve) (2 * Real.pi) x]
    have hfn : (fun y => deriv K.curve (y + 2 * Real.pi)) = deriv K.curve := funext hdK_per
    rw [hfn]

  obtain ⟨M₁, hM₁_pos, hM₁_bd⟩ := hGlobalBound_of_per (deriv K.curve) hdK_cont hdK_per
  obtain ⟨M₂, hM₂_pos, hM₂_bd⟩ :=
    hGlobalBound_of_per (deriv (deriv K.curve)) hddK_cont hddK_per

  have hK_lip : ∀ x y : ℝ, ‖K.curve y - K.curve x‖ ≤ M₁ * |y - x| := by
    intro x y
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
        (fun z _ => hK_diff z) (fun z _ => hM₁_bd z) convex_univ
        (Set.mem_univ x) (Set.mem_univ y)

  have hdK_lip : ∀ x y : ℝ, ‖deriv K.curve y - deriv K.curve x‖ ≤ M₂ * |y - x| := by
    intro x y
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
        (fun z _ => hdK_diff z) (fun z _ => hM₂_bd z) convex_univ
        (Set.mem_univ x) (Set.mem_univ y)

  have hChordBounds : ∀ (N : ℕ), 3 ≤ N → ∀ (θ₀ : ℝ),
      let V := shiftedInscribedVertices K θ₀ N
      let v : ℤ → R3 := fun m => K.curve (θ₀ + 2 * Real.pi * (m : ℝ) / (N : ℝ))
      (∀ (m : ℤ) (hm : (m % (V.length : ℤ)).toNat < V.length),
        V[(m % (V.length : ℤ)).toNat]'hm = v m) ∧
      (∀ (k : ℤ) (τ : ℝ), |(N : ℝ) * (τ - θ₀) / (2 * Real.pi) - (k : ℝ)| ≤ 1 / 2 →
        ‖v k - v (k - 1)‖ ≤ M₁ * (2 * Real.pi / (N : ℝ)) ∧
        ‖v (k + 1) - v k‖ ≤ M₁ * (2 * Real.pi / (N : ℝ)) ∧
        ‖v k - K.curve τ‖ ≤ (1 / 2 : ℝ) * M₁ * (2 * Real.pi / (N : ℝ)) ∧
        ∀ ϑ ∈ Set.Icc (0 : ℝ) 1,
          ‖((N : ℝ) / (2 * Real.pi)) •
              ((1 - ϑ) • (v k - v (k - 1)) + ϑ • (v (k + 1) - v k)) -
            deriv K.curve τ‖ ≤ (3 / 2 : ℝ) * M₂ * (2 * Real.pi / (N : ℝ))) := by
    intro N hN3 θ₀
    let V := shiftedInscribedVertices K θ₀ N
    let v : ℤ → R3 := fun m => K.curve (θ₀ + 2 * Real.pi * (m : ℝ) / (N : ℝ))
    have hV_len : V.length = N := by
      dsimp only [V, shiftedInscribedVertices]
      exact List.length_ofFn
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    have hNZ_ne : (N : ℤ) ≠ 0 := by omega
    refine ⟨?_, ?_⟩
    · intro m hm
      let r : ℕ := (m % (N : ℤ)).toNat
      have hr_lt : r < N := by
        have hmV : (m % (V.length : ℤ)).toNat < V.length := hm
        rwa [hV_len] at hmV
      have hidx_eq : (m % (V.length : ℤ)).toNat = r := by
        dsimp only [r]
        rw [hV_len]
      have hofFn : (shiftedInscribedVertices K θ₀ N)[r]'(by
            rw [shiftedInscribedVertices, List.length_ofFn]; exact hr_lt) =
          K.curve (θ₀ + 2 * Real.pi * (r : ℝ) / (N : ℝ)) := by
        simp [shiftedInscribedVertices]
      have hget : V[(m % (V.length : ℤ)).toNat]'hm =
          K.curve (θ₀ + 2 * Real.pi * (r : ℝ) / (N : ℝ)) :=
        (hget_congr V _ r hidx_eq hm _).trans hofFn
      rw [hget]
      change K.curve (θ₀ + 2 * Real.pi * (r : ℝ) / (N : ℝ)) =
        K.curve (θ₀ + 2 * Real.pi * (m : ℝ) / (N : ℝ))
      let q : ℤ := m / (N : ℤ)
      have hr_cast : (r : ℤ) = m % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg m hNZ_ne)
      have hdiv_mod : (N : ℤ) * q + (r : ℤ) = m := by
        rw [hr_cast]
        exact Int.mul_ediv_add_emod m (N : ℤ)
      have hdiv_real : (N : ℝ) * (q : ℝ) + (r : ℝ) = (m : ℝ) := by exact_mod_cast hdiv_mod
      have hangle : θ₀ + 2 * Real.pi * (m : ℝ) / (N : ℝ) =
          (θ₀ + 2 * Real.pi * (r : ℝ) / (N : ℝ)) + (q : ℝ) * (2 * Real.pi) := by
        rw [← hdiv_real]
        field_simp [hN_ne]
        ring
      rw [hangle, hPerZ K.curve K.periodic _ q]
    · intro k τ hkτ
      change ‖v k - v (k - 1)‖ ≤ M₁ * (2 * Real.pi / (N : ℝ)) ∧
        ‖v (k + 1) - v k‖ ≤ M₁ * (2 * Real.pi / (N : ℝ)) ∧
        ‖v k - K.curve τ‖ ≤ (1 / 2 : ℝ) * M₁ * (2 * Real.pi / (N : ℝ)) ∧
        ∀ ϑ ∈ Set.Icc (0 : ℝ) 1,
          ‖((N : ℝ) / (2 * Real.pi)) •
              ((1 - ϑ) • (v k - v (k - 1)) + ϑ • (v (k + 1) - v k)) -
            deriv K.curve τ‖ ≤ (3 / 2 : ℝ) * M₂ * (2 * Real.pi / (N : ℝ))
      let h_N : ℝ := 2 * Real.pi / (N : ℝ)
      have hhN_pos : 0 < h_N := div_pos h2pi_pos hN_pos
      have hhN_ne : h_N ≠ 0 := ne_of_gt hhN_pos
      have hv_eq : ∀ m : ℤ, v m = K.curve (θ₀ + (m : ℝ) * h_N) := by
        intro m
        dsimp only [v, h_N]
        congr 1
        ring
      have hdist_τ : |(θ₀ + (k : ℝ) * h_N) - τ| ≤ (1 / 2 : ℝ) * h_N := by
        have h1 : ((N : ℝ) * (τ - θ₀) / (2 * Real.pi) - (k : ℝ)) * h_N =
            τ - (θ₀ + (k : ℝ) * h_N) := by
          dsimp only [h_N]
          field_simp [h2pi_ne, hN_ne]
          ring
        have h2 : |(N : ℝ) * (τ - θ₀) / (2 * Real.pi) - (k : ℝ)| * |h_N| ≤
            (1 / 2 : ℝ) * h_N := by
          rw [abs_of_pos hhN_pos]
          exact mul_le_mul_of_nonneg_right hkτ (le_of_lt hhN_pos)
        rwa [← abs_mul, h1, abs_sub_comm] at h2
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hv_eq k, hv_eq (k - 1)]
        have hdiff : (θ₀ + (k : ℝ) * h_N) - (θ₀ + ((k - 1 : ℤ) : ℝ) * h_N) = h_N := by
          push_cast; ring
        have hlip := hK_lip (θ₀ + ((k - 1 : ℤ) : ℝ) * h_N) (θ₀ + (k : ℝ) * h_N)
        rwa [hdiff, abs_of_pos hhN_pos] at hlip
      · rw [hv_eq (k + 1), hv_eq k]
        have hdiff : (θ₀ + ((k + 1 : ℤ) : ℝ) * h_N) - (θ₀ + (k : ℝ) * h_N) = h_N := by
          push_cast; ring
        have hlip := hK_lip (θ₀ + (k : ℝ) * h_N) (θ₀ + ((k + 1 : ℤ) : ℝ) * h_N)
        rwa [hdiff, abs_of_pos hhN_pos] at hlip
      · rw [hv_eq k]
        have hlip := hK_lip τ (θ₀ + (k : ℝ) * h_N)
        have hmul : M₁ * |(θ₀ + (k : ℝ) * h_N) - τ| ≤ M₁ * ((1 / 2 : ℝ) * h_N) :=
          mul_le_mul_of_nonneg_left hdist_τ (le_of_lt hM₁_pos)
        linarith
      · intro ϑ ⟨hϑ0, hϑ1⟩
        let g : ℝ → R3 := fun θ => K.curve θ - θ • deriv K.curve τ
        have hg_deriv : ∀ θ : ℝ, HasDerivAt g (deriv K.curve θ - deriv K.curve τ) θ := by
          intro θ
          have hd_lin : HasDerivAt (fun y : ℝ => y • deriv K.curve τ)
              ((1 : ℝ) • deriv K.curve τ) θ :=
            (hasDerivAt_id θ).smul_const (deriv K.curve τ)
          rw [one_smul] at hd_lin
          exact (hK_diff θ).hasDerivAt.sub hd_lin
        let I_τ : Set ℝ := Set.Icc (τ - (3 / 2 : ℝ) * h_N) (τ + (3 / 2 : ℝ) * h_N)
        have hg_bd : ∀ θ ∈ I_τ, ‖deriv g θ‖ ≤ (3 / 2 : ℝ) * M₂ * h_N := by
          intro θ ⟨hlo, hhi⟩
          rw [(hg_deriv θ).deriv]
          have habs : |θ - τ| ≤ (3 / 2 : ℝ) * h_N := abs_le.mpr ⟨by linarith, by linarith⟩
          calc ‖deriv K.curve θ - deriv K.curve τ‖
              ≤ M₂ * |θ - τ| := hdK_lip τ θ
            _ ≤ M₂ * ((3 / 2 : ℝ) * h_N) := mul_le_mul_of_nonneg_left habs (le_of_lt hM₂_pos)
            _ = (3 / 2 : ℝ) * M₂ * h_N := by ring
        let a_prev : ℝ := θ₀ + ((k - 1 : ℤ) : ℝ) * h_N
        let a_curr : ℝ := θ₀ + (k : ℝ) * h_N
        let a_next : ℝ := θ₀ + ((k + 1 : ℤ) : ℝ) * h_N
        have hdist_bounds := abs_le.mp hdist_τ
        have ha_prev_mem : a_prev ∈ I_τ := by
          dsimp only [a_prev, I_τ]; push_cast; constructor <;> linarith
        have ha_curr_mem : a_curr ∈ I_τ := by
          dsimp only [a_curr, I_τ]; constructor <;> linarith
        have ha_next_mem : a_next ∈ I_τ := by
          dsimp only [a_next, I_τ]; push_cast; constructor <;> linarith
        have hg_in_raw : ‖g a_curr - g a_prev‖ ≤ ((3 / 2 : ℝ) * M₂ * h_N) * h_N := by
          have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
            (fun θ _ => (hg_deriv θ).differentiableAt) hg_bd (convex_Icc _ _)
            ha_prev_mem ha_curr_mem
          have hstep : a_curr - a_prev = h_N := by dsimp only [a_curr, a_prev]; push_cast; ring
          rwa [Real.norm_eq_abs, hstep, abs_of_pos hhN_pos] at h
        have hg_out_raw : ‖g a_next - g a_curr‖ ≤ ((3 / 2 : ℝ) * M₂ * h_N) * h_N := by
          have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
            (fun θ _ => (hg_deriv θ).differentiableAt) hg_bd (convex_Icc _ _)
            ha_curr_mem ha_next_mem
          have hstep : a_next - a_curr = h_N := by dsimp only [a_next, a_curr]; push_cast; ring
          rwa [Real.norm_eq_abs, hstep, abs_of_pos hhN_pos] at h
        let c_inv : ℝ := (N : ℝ) / (2 * Real.pi)
        have hc_pos : 0 < c_inv := div_pos hN_pos h2pi_pos
        have hc_mul : c_inv * h_N = 1 := by
          dsimp only [c_inv, h_N]
          field_simp [h2pi_ne, hN_ne]
        let E_in : R3 := c_inv • (v k - v (k - 1)) - deriv K.curve τ
        let E_out : R3 := c_inv • (v (k + 1) - v k) - deriv K.curve τ
        have hEin_eq : E_in = c_inv • (g a_curr - g a_prev) := by
          dsimp only [E_in, g]
          rw [hv_eq k, hv_eq (k - 1)]
          have hstep : a_curr - a_prev = h_N := by dsimp only [a_curr, a_prev]; push_cast; ring
          calc c_inv • (K.curve a_curr - K.curve a_prev) - deriv K.curve τ
              = c_inv • (K.curve a_curr - K.curve a_prev) -
                  (c_inv * h_N) • deriv K.curve τ := by rw [hc_mul, one_smul]
            _ = c_inv • (K.curve a_curr - K.curve a_prev) -
                  (c_inv * (a_curr - a_prev)) • deriv K.curve τ := by rw [← hstep]
            _ = c_inv • (K.curve a_curr - a_curr • deriv K.curve τ -
                  (K.curve a_prev - a_prev • deriv K.curve τ)) := by module
        have hEout_eq : E_out = c_inv • (g a_next - g a_curr) := by
          dsimp only [E_out, g]
          rw [hv_eq (k + 1), hv_eq k]
          have hstep : a_next - a_curr = h_N := by dsimp only [a_next, a_curr]; push_cast; ring
          calc c_inv • (K.curve a_next - K.curve a_curr) - deriv K.curve τ
              = c_inv • (K.curve a_next - K.curve a_curr) -
                  (c_inv * h_N) • deriv K.curve τ := by rw [hc_mul, one_smul]
            _ = c_inv • (K.curve a_next - K.curve a_curr) -
                  (c_inv * (a_next - a_curr)) • deriv K.curve τ := by rw [← hstep]
            _ = c_inv • (K.curve a_next - a_next • deriv K.curve τ -
                  (K.curve a_curr - a_curr • deriv K.curve τ)) := by module
        have hEin_bd : ‖E_in‖ ≤ (3 / 2 : ℝ) * M₂ * h_N := by
          rw [hEin_eq, norm_smul, Real.norm_of_nonneg (le_of_lt hc_pos)]
          calc c_inv * ‖g a_curr - g a_prev‖
              ≤ c_inv * (((3 / 2 : ℝ) * M₂ * h_N) * h_N) :=
                mul_le_mul_of_nonneg_left hg_in_raw (le_of_lt hc_pos)
            _ = ((3 / 2 : ℝ) * M₂ * h_N) * (c_inv * h_N) := by ring
            _ = (3 / 2 : ℝ) * M₂ * h_N := by rw [hc_mul, mul_one]
        have hEout_bd : ‖E_out‖ ≤ (3 / 2 : ℝ) * M₂ * h_N := by
          rw [hEout_eq, norm_smul, Real.norm_of_nonneg (le_of_lt hc_pos)]
          calc c_inv * ‖g a_next - g a_curr‖
              ≤ c_inv * (((3 / 2 : ℝ) * M₂ * h_N) * h_N) :=
                mul_le_mul_of_nonneg_left hg_out_raw (le_of_lt hc_pos)
            _ = ((3 / 2 : ℝ) * M₂ * h_N) * (c_inv * h_N) := by ring
            _ = (3 / 2 : ℝ) * M₂ * h_N := by rw [hc_mul, mul_one]
        have hcomb_eq : c_inv • ((1 - ϑ) • (v k - v (k - 1)) + ϑ • (v (k + 1) - v k)) -
            deriv K.curve τ = (1 - ϑ) • E_in + ϑ • E_out := by
          dsimp only [E_in, E_out]
          module
        rw [show ((N : ℝ) / (2 * Real.pi)) = c_inv from rfl, hcomb_eq]
        have h1ϑ_nn : 0 ≤ 1 - ϑ := by linarith
        calc ‖(1 - ϑ) • E_in + ϑ • E_out‖
            ≤ ‖(1 - ϑ) • E_in‖ + ‖ϑ • E_out‖ := norm_add_le _ _
          _ = (1 - ϑ) * ‖E_in‖ + ϑ * ‖E_out‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg h1ϑ_nn, Real.norm_of_nonneg hϑ0]
          _ ≤ (1 - ϑ) * ((3 / 2 : ℝ) * M₂ * h_N) + ϑ * ((3 / 2 : ℝ) * M₂ * h_N) :=
              add_le_add (mul_le_mul_of_nonneg_left hEin_bd h1ϑ_nn)
                (mul_le_mul_of_nonneg_left hEout_bd hϑ0)
          _ = (3 / 2 : ℝ) * M₂ * h_N := by ring

  
  
  
  obtain ⟨r₀, Φ, hr₀_pos, hr₀_le, hΦ_src, hΦ_diff, hΦ_symm_diff, hΦ_core⟩ :=
    knot_solid_torus_tubular_nhd K
  obtain ⟨δ_sec, hδ_pos, hSecIso, _⟩ :=
    solid_torus_section_isotopies r₀ Φ hr₀_pos hr₀_le hΦ_src hΦ_diff hΦ_symm_diff

  have hCore_eq : Φ '' stdUnitCircle = Set.range K.curve := by
    unfold stdUnitCircle
    rw [← Set.range_comp']
    congr 1
    funext θ
    exact hΦ_core θ

  let e₀_vec : R3 := BraidClosure.mkR3 1 0 0
  let e₁_vec : R3 := BraidClosure.mkR3 0 1 0
  let c₀ : ℝ → R3 := fun θ => BraidClosure.mkR3 (Real.cos θ) (Real.sin θ) 0
  let t₀_vec : ℝ → R3 := fun θ => BraidClosure.mkR3 (-Real.sin θ) (Real.cos θ) 0

  have hc₀_coord : ∀ θ : ℝ, (c₀ θ) 0 = Real.cos θ ∧ (c₀ θ) 1 = Real.sin θ ∧ (c₀ θ) 2 = 0 := by
    intro θ
    refine ⟨?_, ?_, ?_⟩ <;> simp [c₀, BraidClosure.mkR3]

  have ht₀_coord : ∀ θ : ℝ,
      (t₀_vec θ) 0 = -Real.sin θ ∧ (t₀_vec θ) 1 = Real.cos θ ∧ (t₀_vec θ) 2 = 0 := by
    intro θ
    refine ⟨?_, ?_, ?_⟩ <;> simp [t₀_vec, BraidClosure.mkR3]

  have hc₀_lin : c₀ = fun θ => Real.cos θ • e₀_vec + Real.sin θ • e₁_vec := by
    funext θ
    ext i
    fin_cases i <;> simp [c₀, e₀_vec, e₁_vec, BraidClosure.mkR3]

  have ht₀_lin : ∀ θ : ℝ, t₀_vec θ = (-Real.sin θ) • e₀_vec + Real.cos θ • e₁_vec := by
    intro θ
    ext i
    fin_cases i <;> simp [t₀_vec, e₀_vec, e₁_vec, BraidClosure.mkR3]

  have hc₀_deriv : ∀ θ : ℝ, HasDerivAt c₀ (t₀_vec θ) θ := by
    intro θ
    rw [hc₀_lin, ht₀_lin θ]
    exact ((Real.hasDerivAt_cos θ).smul_const e₀_vec).add
      ((Real.hasDerivAt_sin θ).smul_const e₁_vec)

  have hc₀_src : ∀ θ : ℝ, c₀ θ ∈ Φ.source := by
    intro θ
    rw [hΦ_src]
    rcases hc₀_coord θ with ⟨h0, h1, h2⟩
    change 1 / 4 < (c₀ θ) 0 ^ 2 + (c₀ θ) 1 ^ 2 ∧
      (Real.sqrt ((c₀ θ) 0 ^ 2 + (c₀ θ) 1 ^ 2) - 1) ^ 2 + (c₀ θ) 2 ^ 2 < r₀ ^ 2
    rw [h0, h1, h2, Real.cos_sq_add_sin_sq, Real.sqrt_one, sub_self]
    exact ⟨by norm_num, by norm_num; positivity⟩

  have hK_tgt : ∀ θ : ℝ, K.curve θ ∈ Φ.target := by
    intro θ
    rw [← hΦ_core θ]
    exact Φ.map_source (hc₀_src θ)

  have hK_symm : ∀ θ : ℝ, Φ.symm (K.curve θ) = c₀ θ := by
    intro θ
    rw [← hΦ_core θ]
    exact Φ.left_inv (hc₀_src θ)

  have hK_range_eq : Set.range K.curve = K.curve '' Set.Icc (0 : ℝ) (2 * Real.pi) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      let q : ℤ := Int.floor (x / (2 * Real.pi))
      let r : ℝ := x - (q : ℝ) * (2 * Real.pi)
      have hr_mem : r ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        have h1 := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (x / (2 * Real.pi)))
        have h2 := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (x / (2 * Real.pi)))
        exact ⟨by dsimp only [r]; linarith, by dsimp only [r]; linarith⟩
      refine ⟨r, hr_mem, ?_⟩
      have hx_eq : x = r + (q : ℝ) * (2 * Real.pi) := by dsimp only [r]; ring
      rw [hx_eq, hPerZ K.curve K.periodic r q]
    · rintro ⟨x, _, rfl⟩
      exact ⟨x, rfl⟩

  have hK_img_compact : IsCompact (Set.range K.curve) := by
    rw [hK_range_eq]
    exact isCompact_Icc.image K.smooth.continuous

  have hK_img_sub : Set.range K.curve ⊆ Φ.target := by
    rintro _ ⟨θ, rfl⟩
    exact hK_tgt θ

  obtain ⟨ρ_t, hρ_t_pos, hTc_sub⟩ :=
    hK_img_compact.exists_cthickening_subset_open Φ.open_target hK_img_sub
  let T_c : Set R3 := Metric.cthickening ρ_t (Set.range K.curve)
  have hTc_compact : IsCompact T_c := hK_img_compact.cthickening

  have hfderiv_cont_tgt : ContinuousOn (fderiv ℝ Φ.symm) Φ.target := by
    have h1 : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
    exact hΦ_symm_diff.continuousOn_fderiv_of_isOpen Φ.open_target h1

  have hfderiv_cont_Tc : ContinuousOn (fderiv ℝ Φ.symm) T_c :=
    hfderiv_cont_tgt.mono hTc_sub

  obtain ⟨C_Φ_raw, hC_Φ_raw⟩ :=
    hTc_compact.exists_bound_of_continuousOn hfderiv_cont_Tc
  let C_Φ : ℝ := max 1 C_Φ_raw
  have hC_Φ_pos : 0 < C_Φ := by positivity
  have hC_Φ_bd : ∀ y ∈ T_c, ‖fderiv ℝ Φ.symm y‖ ≤ C_Φ :=
    fun y hy => le_trans (hC_Φ_raw y hy) (le_max_right 1 C_Φ_raw)

  have hfderiv_uc : UniformContinuousOn (fderiv ℝ Φ.symm) T_c :=
    hTc_compact.uniformContinuousOn_of_continuous hfderiv_cont_Tc
  obtain ⟨η_uc, hη_uc_pos, hη_uc_prop⟩ :=
    Metric.uniformContinuousOn_iff_le.mp hfderiv_uc (1 / (8 * M₁)) (by positivity)

  let r_b : ℝ := min (1 / 16 : ℝ) (δ_sec / 4)
  have hr_b_pos : 0 < r_b := lt_min (by norm_num) (by positivity)
  let ε_c1 : ℝ := min ρ_t (min η_uc (r_b / C_Φ))
  have hε_c1_pos : 0 < ε_c1 := lt_min hρ_t_pos (lt_min hη_uc_pos (div_pos hr_b_pos hC_Φ_pos))

  have hSectionLift : ∀ γ : ℝ → R3,
      ContDiff ℝ (⊤ : ℕ∞) γ →
      (∀ τ : ℝ, γ (τ + 2 * Real.pi) = γ τ) →
      (∀ τ : ℝ, ‖γ τ - K.curve τ‖ ≤ ε_c1 ∧ ‖deriv γ τ - deriv K.curve τ‖ ≤ ε_c1) →
      ∃ ξ : ℝ → ℝ × ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ξ ∧
        (∀ θ : ℝ, ξ (θ + 2 * Real.pi) = ξ θ) ∧
        (∀ θ : ℝ, |(ξ θ).1| ≤ δ_sec ∧ |(ξ θ).2| ≤ δ_sec) ∧
        Φ '' torusSectionSet ξ = Set.range γ := by
    intro γ hγ_smooth hγ_per hγ_c1
    have hε_le_ρt : ε_c1 ≤ ρ_t := min_le_left _ _
    have hε_le_η : ε_c1 ≤ η_uc := le_trans (min_le_right _ _) (min_le_left _ _)
    have hε_le_rb : ε_c1 ≤ r_b / C_Φ := le_trans (min_le_right _ _) (min_le_right _ _)
    have hCΦ_ε_le : C_Φ * ε_c1 ≤ r_b := by
      have h := mul_le_mul_of_nonneg_left hε_le_rb (le_of_lt hC_Φ_pos)
      rwa [mul_div_cancel₀ _ (ne_of_gt hC_Φ_pos)] at h
    have hrb_le_16 : r_b ≤ 1 / 16 := min_le_left _ _
    have hrb_le_δ4 : r_b ≤ δ_sec / 4 := min_le_right _ _
    have hΦ_symm_diffAt : ∀ y ∈ Φ.target, DifferentiableAt ℝ Φ.symm y := by
      intro y hy
      exact (hΦ_symm_diff.contDiffAt (Φ.open_target.mem_nhds hy)).differentiableAt (by decide)
    have hBall_Tc : ∀ τ : ℝ, Metric.closedBall (K.curve τ) ρ_t ⊆ T_c :=
      fun τ => @Metric.closedBall_subset_cthickening R3 _ (K.curve τ) (Set.range K.curve) ⟨τ, rfl⟩ ρ_t
    have hγ_in_ball : ∀ τ : ℝ, γ τ ∈ Metric.closedBall (K.curve τ) ρ_t := by
      intro τ
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact le_trans (hγ_c1 τ).1 hε_le_ρt
    have hγ_Tc : ∀ τ : ℝ, γ τ ∈ T_c := fun τ => hBall_Tc τ (hγ_in_ball τ)
    have hK_Tc : ∀ τ : ℝ, K.curve τ ∈ T_c :=
      fun τ => hBall_Tc τ (Metric.mem_closedBall_self (le_of_lt hρ_t_pos))
    have hγ_tgt : ∀ τ : ℝ, γ τ ∈ Φ.target := fun τ => hTc_sub (hγ_Tc τ)
    let u : ℝ → R3 := fun τ => Φ.symm (γ τ)
    have hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u :=
      hΦ_symm_diff.comp_contDiff hγ_smooth hγ_tgt
    have hu_per : ∀ τ : ℝ, u (τ + 2 * Real.pi) = u τ := by
      intro τ; dsimp only [u]; rw [hγ_per τ]
    have hu_right_inv : ∀ τ : ℝ, Φ (u τ) = γ τ :=
      fun τ => Φ.right_inv (hγ_tgt τ)
    have hu_c0_bd : ∀ τ : ℝ, ‖u τ - c₀ τ‖ ≤ r_b := by
      intro τ
      have hsub_tgt : Metric.closedBall (K.curve τ) ρ_t ⊆ Φ.target :=
        (hBall_Tc τ).trans hTc_sub
      have hconv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun y hy => hΦ_symm_diffAt y (hsub_tgt hy))
        (fun y hy => hC_Φ_bd y (hBall_Tc τ hy))
        (convex_closedBall (K.curve τ) ρ_t)
        (Metric.mem_closedBall_self (le_of_lt hρ_t_pos))
        (hγ_in_ball τ)
      rw [hK_symm τ] at hconv
      calc ‖u τ - c₀ τ‖
          ≤ C_Φ * ‖γ τ - K.curve τ‖ := hconv
        _ ≤ C_Φ * ε_c1 := mul_le_mul_of_nonneg_left (hγ_c1 τ).1 (le_of_lt hC_Φ_pos)
        _ ≤ r_b := hCΦ_ε_le
    have hγ_diff : Differentiable ℝ γ := hγ_smooth.differentiable (by decide)
    have hu_deriv_bd : ∀ τ : ℝ, ‖deriv u τ - t₀_vec τ‖ ≤ 1 / 4 := by
      intro τ
      let L₁ : R3 →L[ℝ] R3 := fderiv ℝ Φ.symm (γ τ)
      let L₀ : R3 →L[ℝ] R3 := fderiv ℝ Φ.symm (K.curve τ)
      have hu_hd : HasDerivAt u (L₁ (deriv γ τ)) τ :=
        (hΦ_symm_diffAt (γ τ) (hγ_tgt τ)).hasFDerivAt.comp_hasDerivAt τ (hγ_diff τ).hasDerivAt
      have hc₀_hd : HasDerivAt (Φ.symm ∘ K.curve) (L₀ (deriv K.curve τ)) τ :=
        (hΦ_symm_diffAt (K.curve τ) (hK_tgt τ)).hasFDerivAt.comp_hasDerivAt τ
          (hK_diff τ).hasDerivAt
      have hc₀_fn : Φ.symm ∘ K.curve = c₀ := funext hK_symm
      rw [hc₀_fn] at hc₀_hd
      have ht₀_eq : t₀_vec τ = L₀ (deriv K.curve τ) := (hc₀_deriv τ).unique hc₀_hd
      rw [hu_hd.deriv, ht₀_eq]
      have hdecomp : L₁ (deriv γ τ) - L₀ (deriv K.curve τ) =
          L₁ (deriv γ τ - deriv K.curve τ) + (L₁ - L₀) (deriv K.curve τ) := by
        rw [map_sub, sub_apply]
        abel
      rw [hdecomp]
      have hdist_η : dist (γ τ) (K.curve τ) ≤ η_uc := by
        rw [dist_eq_norm]
        exact le_trans (hγ_c1 τ).1 hε_le_η
      have hL_diff : ‖L₁ - L₀‖ ≤ 1 / (8 * M₁) := by
        simpa only [dist_eq_norm] using hη_uc_prop (γ τ) (hγ_Tc τ) (K.curve τ) (hK_Tc τ) hdist_η
      have hL₁_bd : ‖L₁‖ ≤ C_Φ := hC_Φ_bd (γ τ) (hγ_Tc τ)
      have hterm1 : ‖L₁ (deriv γ τ - deriv K.curve τ)‖ ≤ 1 / 8 := by
        calc ‖L₁ (deriv γ τ - deriv K.curve τ)‖
            ≤ ‖L₁‖ * ‖deriv γ τ - deriv K.curve τ‖ := L₁.le_opNorm _
          _ ≤ C_Φ * ε_c1 :=
              mul_le_mul hL₁_bd (hγ_c1 τ).2 (norm_nonneg _) (le_of_lt hC_Φ_pos)
          _ ≤ r_b := hCΦ_ε_le
          _ ≤ 1 / 8 := by linarith
      have hterm2 : ‖(L₁ - L₀) (deriv K.curve τ)‖ ≤ 1 / 8 := by
        calc ‖(L₁ - L₀) (deriv K.curve τ)‖
            ≤ ‖L₁ - L₀‖ * ‖deriv K.curve τ‖ := (L₁ - L₀).le_opNorm _
          _ ≤ (1 / (8 * M₁)) * M₁ :=
              mul_le_mul hL_diff (hM₁_bd τ) (norm_nonneg _) (by positivity)
          _ = 1 / 8 := by field_simp [ne_of_gt hM₁_pos]
      calc ‖L₁ (deriv γ τ - deriv K.curve τ) + (L₁ - L₀) (deriv K.curve τ)‖
          ≤ ‖L₁ (deriv γ τ - deriv K.curve τ)‖ + ‖(L₁ - L₀) (deriv K.curve τ)‖ :=
            norm_add_le _ _
        _ ≤ 1 / 8 + 1 / 8 := add_le_add hterm1 hterm2
        _ = 1 / 4 := by norm_num
    let u0 : ℝ → ℝ := fun τ => (u τ) 0
    let u1 : ℝ → ℝ := fun τ => (u τ) 1
    let u2 : ℝ → ℝ := fun τ => (u τ) 2
    have hu0_smooth : ContDiff ℝ (⊤ : ℕ∞) u0 := (inscribedProjR3 0).contDiff.comp hu_smooth
    have hu1_smooth : ContDiff ℝ (⊤ : ℕ∞) u1 := (inscribedProjR3 1).contDiff.comp hu_smooth
    have hu2_smooth : ContDiff ℝ (⊤ : ℕ∞) u2 := (inscribedProjR3 2).contDiff.comp hu_smooth
    let p_fn : ℝ → ℝ := fun τ => u0 τ * Real.cos τ + u1 τ * Real.sin τ
    let q_fn : ℝ → ℝ := fun τ => -u0 τ * Real.sin τ + u1 τ * Real.cos τ
    have hp_smooth : ContDiff ℝ (⊤ : ℕ∞) p_fn :=
      (hu0_smooth.mul Real.contDiff_cos).add (hu1_smooth.mul Real.contDiff_sin)
    have hq_smooth : ContDiff ℝ (⊤ : ℕ∞) q_fn :=
      (hu0_smooth.neg.mul Real.contDiff_sin).add (hu1_smooth.mul Real.contDiff_cos)
    have he_coords : ∀ τ : ℝ,
        |u0 τ - Real.cos τ| ≤ r_b ∧ |u1 τ - Real.sin τ| ≤ r_b ∧ |u2 τ| ≤ r_b := by
      intro τ
      rcases hc₀_coord τ with ⟨hc0, hc1, hc2⟩
      have h0 : |u0 τ - Real.cos τ| ≤ ‖u τ - c₀ τ‖ := by
        rw [← hc0]
        simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (u τ - c₀ τ) 0
      have h1 : |u1 τ - Real.sin τ| ≤ ‖u τ - c₀ τ‖ := by
        rw [← hc1]
        simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (u τ - c₀ τ) 1
      have h2 : |u2 τ| ≤ ‖u τ - c₀ τ‖ := by
        have hz : u2 τ = (u τ - c₀ τ) 2 := by dsimp only [u2]; rw [PiLp.sub_apply, hc2, sub_zero]
        rw [hz]
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (u τ - c₀ τ) 2
      exact ⟨le_trans h0 (hu_c0_bd τ), le_trans h1 (hu_c0_bd τ), le_trans h2 (hu_c0_bd τ)⟩
    have hpq_bounds : ∀ τ : ℝ, |p_fn τ - 1| ≤ 2 * r_b ∧ |q_fn τ| ≤ 2 * r_b := by
      intro τ
      rcases he_coords τ with ⟨he0, he1, _⟩
      have hcos_le : |Real.cos τ| ≤ 1 := Real.abs_cos_le_one τ
      have hsin_le : |Real.sin τ| ≤ 1 := Real.abs_sin_le_one τ
      have hp_id : p_fn τ - 1 =
          (u0 τ - Real.cos τ) * Real.cos τ + (u1 τ - Real.sin τ) * Real.sin τ := by
        dsimp only [p_fn]
        linear_combination Real.cos_sq_add_sin_sq τ
      have hq_id : q_fn τ =
          -(u0 τ - Real.cos τ) * Real.sin τ + (u1 τ - Real.sin τ) * Real.cos τ := by
        dsimp only [q_fn]
        ring
      refine ⟨?_, ?_⟩
      · rw [hp_id]
        calc |(u0 τ - Real.cos τ) * Real.cos τ + (u1 τ - Real.sin τ) * Real.sin τ|
            ≤ |(u0 τ - Real.cos τ) * Real.cos τ| + |(u1 τ - Real.sin τ) * Real.sin τ| :=
              abs_add_le _ _
          _ = |u0 τ - Real.cos τ| * |Real.cos τ| + |u1 τ - Real.sin τ| * |Real.sin τ| := by
              rw [abs_mul, abs_mul]
          _ ≤ r_b * 1 + r_b * 1 :=
              add_le_add (mul_le_mul he0 hcos_le (abs_nonneg _) (by positivity))
                (mul_le_mul he1 hsin_le (abs_nonneg _) (by positivity))
          _ = 2 * r_b := by ring
      · rw [hq_id]
        calc |-(u0 τ - Real.cos τ) * Real.sin τ + (u1 τ - Real.sin τ) * Real.cos τ|
            ≤ |-(u0 τ - Real.cos τ) * Real.sin τ| + |(u1 τ - Real.sin τ) * Real.cos τ| :=
              abs_add_le _ _
          _ = |u0 τ - Real.cos τ| * |Real.sin τ| + |u1 τ - Real.sin τ| * |Real.cos τ| := by
              rw [neg_mul, abs_neg, abs_mul, abs_mul]
          _ ≤ r_b * 1 + r_b * 1 :=
              add_le_add (mul_le_mul he0 hsin_le (abs_nonneg _) (by positivity))
                (mul_le_mul he1 hcos_le (abs_nonneg _) (by positivity))
          _ = 2 * r_b := by ring
    have hp_ge : ∀ τ : ℝ, 7 / 8 ≤ p_fn τ := by
      intro τ
      have h := (abs_le.mp (hpq_bounds τ).1).1
      linarith
    have hp_pos : ∀ τ : ℝ, 0 < p_fn τ := fun τ => lt_of_lt_of_le (by norm_num) (hp_ge τ)
    have hnorm_sq : ∀ τ : ℝ, u0 τ ^ 2 + u1 τ ^ 2 = p_fn τ ^ 2 + q_fn τ ^ 2 := by
      intro τ
      dsimp only [p_fn, q_fn]
      linear_combination (u0 τ ^ 2 + u1 τ ^ 2) * (Real.cos_sq_add_sin_sq τ).symm
    let θ_lift : ℝ → ℝ := fun τ => τ + Real.arctan (q_fn τ / p_fn τ)
    have hθ_smooth : ContDiff ℝ (⊤ : ℕ∞) θ_lift :=
      contDiff_id.add (Real.contDiff_arctan.comp
        (hq_smooth.div hp_smooth (fun τ => ne_of_gt (hp_pos τ))))
    have hp_per : ∀ τ : ℝ, p_fn (τ + 2 * Real.pi) = p_fn τ := by
      intro τ
      dsimp only [p_fn, u0, u1]
      rw [hu_per τ, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hq_per : ∀ τ : ℝ, q_fn (τ + 2 * Real.pi) = q_fn τ := by
      intro τ
      dsimp only [q_fn, u0, u1]
      rw [hu_per τ, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hθ_per : ∀ τ : ℝ, θ_lift (τ + 2 * Real.pi) = θ_lift τ + 2 * Real.pi := by
      intro τ
      dsimp only [θ_lift]
      rw [hq_per τ, hp_per τ]
      ring
    have hu_diff : Differentiable ℝ u := hu_smooth.differentiable (by decide)
    have hθ_deriv_pos : ∀ τ : ℝ,
        ∃ d : ℝ, 3 / 32 ≤ d ∧ HasDerivAt θ_lift d τ := by
      intro τ
      let du0 : ℝ := (deriv u τ) 0
      let du1 : ℝ := (deriv u τ) 1
      have hdu0 : HasDerivAt u0 du0 τ :=
        (inscribedProjR3 0).hasFDerivAt.comp_hasDerivAt τ (hu_diff τ).hasDerivAt
      have hdu1 : HasDerivAt u1 du1 τ :=
        (inscribedProjR3 1).hasFDerivAt.comp_hasDerivAt τ (hu_diff τ).hasDerivAt
      let dp : ℝ := du0 * Real.cos τ + u0 τ * (-Real.sin τ) +
        (du1 * Real.sin τ + u1 τ * Real.cos τ)
      let dq : ℝ := (-du0) * Real.sin τ + (-u0 τ) * Real.cos τ +
        (du1 * Real.cos τ + u1 τ * (-Real.sin τ))
      have hdp : HasDerivAt p_fn dp τ :=
        (hdu0.mul (Real.hasDerivAt_cos τ)).add (hdu1.mul (Real.hasDerivAt_sin τ))
      have hdq : HasDerivAt q_fn dq τ :=
        (hdu0.neg.mul (Real.hasDerivAt_sin τ)).add (hdu1.mul (Real.hasDerivAt_cos τ))
      have hp_ne : p_fn τ ≠ 0 := ne_of_gt (hp_pos τ)
      have hd_div : HasDerivAt (fun s => q_fn s / p_fn s)
          ((dq * p_fn τ - q_fn τ * dp) / p_fn τ ^ 2) τ :=
        hdq.div hdp hp_ne
      let d_raw : ℝ := 1 + (1 / (1 + (q_fn τ / p_fn τ) ^ 2)) *
        ((dq * p_fn τ - q_fn τ * dp) / p_fn τ ^ 2)
      have hd_θ : HasDerivAt θ_lift d_raw τ :=
        (hasDerivAt_id τ).add hd_div.arctan
      refine ⟨d_raw, ?_, hd_θ⟩
      have hu01_pos : 0 < u0 τ ^ 2 + u1 τ ^ 2 := by
        rw [hnorm_sq τ]
        nlinarith [hp_ge τ, sq_nonneg (q_fn τ)]
      have hu01_ne : u0 τ ^ 2 + u1 τ ^ 2 ≠ 0 := ne_of_gt hu01_pos
      have hd_simp : d_raw = (u0 τ * du1 - u1 τ * du0) / (u0 τ ^ 2 + u1 τ ^ 2) := by
        have hden : (1 + (q_fn τ / p_fn τ) ^ 2) * p_fn τ ^ 2 = u0 τ ^ 2 + u1 τ ^ 2 := by
          rw [hnorm_sq τ]
          field_simp [hp_ne]
        have hnum' : (u0 τ ^ 2 + u1 τ ^ 2) + (dq * p_fn τ - q_fn τ * dp) =
            u0 τ * du1 - u1 τ * du0 := by
          rw [hnorm_sq τ]
          dsimp only [p_fn, q_fn, dp, dq]
          calc (u0 τ * Real.cos τ + u1 τ * Real.sin τ) ^ 2 +
                (-u0 τ * Real.sin τ + u1 τ * Real.cos τ) ^ 2 +
                ((-du0 * Real.sin τ + -u0 τ * Real.cos τ +
                    (du1 * Real.cos τ + u1 τ * -Real.sin τ)) *
                  (u0 τ * Real.cos τ + u1 τ * Real.sin τ) -
                  (-u0 τ * Real.sin τ + u1 τ * Real.cos τ) *
                    (du0 * Real.cos τ + u0 τ * -Real.sin τ +
                      (du1 * Real.sin τ + u1 τ * Real.cos τ)))
              = (u0 τ * du1 - u1 τ * du0) * (Real.cos τ ^ 2 + Real.sin τ ^ 2) := by ring
            _ = u0 τ * du1 - u1 τ * du0 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        dsimp only [d_raw]
        rw [div_mul_div_comm, one_mul, hden, one_add_div hu01_ne, hnum']
      rw [hd_simp]
      rcases he_coords τ with ⟨he0_rb, he1_rb, _⟩
      rcases ht₀_coord τ with ⟨ht0_0, ht0_1, _⟩
      have hw0 : |du0 + Real.sin τ| ≤ 1 / 4 := by
        have hsub : du0 + Real.sin τ = (deriv u τ - t₀_vec τ) 0 := by
          dsimp only [du0]; rw [PiLp.sub_apply, ht0_0, sub_neg_eq_add]
        rw [hsub]
        exact le_trans
          (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (deriv u τ - t₀_vec τ) 0)
          (hu_deriv_bd τ)
      have hw1 : |du1 - Real.cos τ| ≤ 1 / 4 := by
        have hsub : du1 - Real.cos τ = (deriv u τ - t₀_vec τ) 1 := by
          dsimp only [du1]; rw [PiLp.sub_apply, ht0_1]
        rw [hsub]
        exact le_trans
          (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (deriv u τ - t₀_vec τ) 1)
          (hu_deriv_bd τ)
      let e0 : ℝ := u0 τ - Real.cos τ
      let e1 : ℝ := u1 τ - Real.sin τ
      let w0 : ℝ := du0 + Real.sin τ
      let w1 : ℝ := du1 - Real.cos τ
      have he0 : |e0| ≤ 1 / 8 := le_trans he0_rb (by linarith)
      have he1 : |e1| ≤ 1 / 8 := le_trans he1_rb (by linarith)
      have hcos_le : |Real.cos τ| ≤ 1 := Real.abs_cos_le_one τ
      have hsin_le : |Real.sin τ| ≤ 1 := Real.abs_sin_le_one τ
      have hb1 : |e0 * Real.cos τ| ≤ 1 / 8 := by
        rw [abs_mul]; nlinarith [abs_nonneg e0, abs_nonneg (Real.cos τ)]
      have hb2 : |e1 * Real.sin τ| ≤ 1 / 8 := by
        rw [abs_mul]; nlinarith [abs_nonneg e1, abs_nonneg (Real.sin τ)]
      have hb3 : |w1 * Real.cos τ| ≤ 1 / 4 := by
        rw [abs_mul]; nlinarith [abs_nonneg w1, abs_nonneg (Real.cos τ), hw1]
      have hb4 : |w0 * Real.sin τ| ≤ 1 / 4 := by
        rw [abs_mul]; nlinarith [abs_nonneg w0, abs_nonneg (Real.sin τ), hw0]
      have hb5 : |e0 * w1| ≤ 1 / 32 := by
        rw [abs_mul]; nlinarith [abs_nonneg e0, abs_nonneg w1, hw1]
      have hb6 : |e1 * w0| ≤ 1 / 32 := by
        rw [abs_mul]; nlinarith [abs_nonneg e1, abs_nonneg w0, hw0]
      have hexp : u0 τ * du1 - u1 τ * du0 =
          1 + e0 * Real.cos τ + e1 * Real.sin τ + w1 * Real.cos τ - w0 * Real.sin τ +
            e0 * w1 - e1 * w0 := by
        dsimp only [e0, e1, w0, w1]
        linear_combination Real.cos_sq_add_sin_sq τ
      have hnum_ge : 3 / 16 ≤ u0 τ * du1 - u1 τ * du0 := by
        rw [hexp]
        linarith [(abs_le.mp hb1).1, (abs_le.mp hb2).1, (abs_le.mp hb3).1,
          (abs_le.mp hb4).2, (abs_le.mp hb5).1, (abs_le.mp hb6).2]
      have hden_le : u0 τ ^ 2 + u1 τ ^ 2 ≤ 2 := by
        rw [hnorm_sq τ]
        have hp_hi : p_fn τ ≤ 9 / 8 := by
          have h := (abs_le.mp (hpq_bounds τ).1).2
          linarith
        have hq_abs : |q_fn τ| ≤ 1 / 8 := le_trans (hpq_bounds τ).2 (by linarith)
        have hq_lo := (abs_le.mp hq_abs).1
        have hq_hi := (abs_le.mp hq_abs).2
        nlinarith [hp_ge τ]
      rw [le_div_iff₀ hu01_pos]
      linarith
    choose d_θ hd_θ_ge hd_θ_has using hθ_deriv_pos
    have hθ_mono : StrictMono θ_lift :=
      strictMono_of_hasDerivAt_pos hd_θ_has
        (fun τ => lt_of_lt_of_le (by norm_num) (hd_θ_ge τ))
    have hθ_surj : Function.Surjective θ_lift := by
      intro y
      have hbound : ∀ τ : ℝ, τ - 2 ≤ θ_lift τ ∧ θ_lift τ ≤ τ + 2 := by
        intro τ
        dsimp only [θ_lift]
        have h1 := Real.neg_pi_div_two_lt_arctan (q_fn τ / p_fn τ)
        have h2 := Real.arctan_lt_pi_div_two (q_fn τ / p_fn τ)
        have hpi := Real.pi_lt_four
        constructor <;> linarith
      have ha : θ_lift (y - 2) ≤ y := by linarith [(hbound (y - 2)).2]
      have hb : y ≤ θ_lift (y + 2) := by linarith [(hbound (y + 2)).1]
      obtain ⟨τ, _, hτy⟩ := intermediate_value_Icc (by linarith : y - 2 ≤ y + 2)
        hθ_smooth.continuous.continuousOn ⟨ha, hb⟩
      exact ⟨τ, hτy⟩
    let e_homeo : ℝ ≃ₜ ℝ := (hθ_mono.orderIsoOfSurjective θ_lift hθ_surj).toHomeomorph
    let σ : ℝ → ℝ := e_homeo.symm
    have hσ_smooth : ContDiff ℝ (⊤ : ℕ∞) σ :=
      e_homeo.contDiff_symm_deriv
        (fun τ => ne_of_gt (lt_of_lt_of_le (by norm_num) (hd_θ_ge τ)))
        hd_θ_has
        hθ_smooth
    have hσ_left : ∀ τ : ℝ, σ (θ_lift τ) = τ := e_homeo.symm_apply_apply
    have hσ_right : ∀ ψ : ℝ, θ_lift (σ ψ) = ψ := e_homeo.apply_symm_apply
    have hσ_per : ∀ ψ : ℝ, σ (ψ + 2 * Real.pi) = σ ψ + 2 * Real.pi := by
      intro ψ
      apply hθ_mono.injective
      rw [hσ_right, hθ_per, hσ_right]
    let ρ_fn : ℝ → ℝ := fun τ => torusRho (u τ)
    have hρ_smooth : ContDiff ℝ (⊤ : ℕ∞) ρ_fn := by
      rw [contDiff_iff_contDiffAt]
      intro τ
      have hsq_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun s => u0 s ^ 2 + u1 s ^ 2) :=
        (hu0_smooth.pow 2).add (hu1_smooth.pow 2)
      have hpos : u0 τ ^ 2 + u1 τ ^ 2 ≠ 0 := by
        rw [hnorm_sq τ]
        nlinarith [hp_ge τ, sq_nonneg (q_fn τ)]
      exact hsq_smooth.contDiffAt.sqrt hpos
    have hρ_bound : ∀ τ : ℝ, |ρ_fn τ - 1| ≤ δ_sec := by
      intro τ
      rcases hpq_bounds τ with ⟨hp_b, hq_b⟩
      have hp_lo : 1 - δ_sec / 2 ≤ p_fn τ := by linarith [(abs_le.mp hp_b).1]
      have hp_hi : p_fn τ ≤ 1 + δ_sec / 2 := by linarith [(abs_le.mp hp_b).2]
      have hq_hi : |q_fn τ| ≤ δ_sec / 2 := by linarith
      have hρ_eq : ρ_fn τ = Real.sqrt (p_fn τ ^ 2 + q_fn τ ^ 2) := by
        dsimp only [ρ_fn, torusRho, u0, u1]; rw [← hnorm_sq τ]
      have hp_pos_τ : 0 < p_fn τ := hp_pos τ
      have hρ_ge : p_fn τ ≤ ρ_fn τ := by
        calc p_fn τ = Real.sqrt (p_fn τ ^ 2) := (Real.sqrt_sq (le_of_lt hp_pos_τ)).symm
          _ ≤ Real.sqrt (p_fn τ ^ 2 + q_fn τ ^ 2) :=
              Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
          _ = ρ_fn τ := hρ_eq.symm
      have hρ_le : ρ_fn τ ≤ p_fn τ + |q_fn τ| := by
        have hsum_nn : 0 ≤ p_fn τ + |q_fn τ| := by positivity
        have hsq_le : p_fn τ ^ 2 + q_fn τ ^ 2 ≤ (p_fn τ + |q_fn τ|) ^ 2 := by
          have hq2 : |q_fn τ| ^ 2 = q_fn τ ^ 2 := sq_abs _
          have hpq : 0 ≤ p_fn τ * |q_fn τ| := mul_nonneg (le_of_lt hp_pos_τ) (abs_nonneg _)
          nlinarith
        calc ρ_fn τ = Real.sqrt (p_fn τ ^ 2 + q_fn τ ^ 2) := hρ_eq
          _ ≤ Real.sqrt ((p_fn τ + |q_fn τ|) ^ 2) := Real.sqrt_le_sqrt hsq_le
          _ = p_fn τ + |q_fn τ| := Real.sqrt_sq hsum_nn
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    let ξ : ℝ → ℝ × ℝ := fun ψ => (ρ_fn (σ ψ) - 1, u2 (σ ψ))
    have hξ_smooth : ContDiff ℝ (⊤ : ℕ∞) ξ :=
      ((hρ_smooth.comp hσ_smooth).sub contDiff_const).prodMk (hu2_smooth.comp hσ_smooth)
    have hξ_per : ∀ ψ : ℝ, ξ (ψ + 2 * Real.pi) = ξ ψ := by
      intro ψ
      dsimp only [ξ, ρ_fn, u2]
      rw [hσ_per ψ, hu_per (σ ψ)]
    have hξ_bound : ∀ ψ : ℝ, |(ξ ψ).1| ≤ δ_sec ∧ |(ξ ψ).2| ≤ δ_sec := by
      intro ψ
      refine ⟨hρ_bound (σ ψ), ?_⟩
      exact le_trans (he_coords (σ ψ)).2.2 (by linarith)
    have hPolar_recon : ∀ τ : ℝ, torusSectionPoint ξ (θ_lift τ) = u τ := by
      intro τ
      unfold torusSectionPoint
      dsimp only [ξ]
      rw [hσ_left τ, add_sub_cancel]
      have hp_pos_τ : 0 < p_fn τ := hp_pos τ
      have hp_ne : p_fn τ ≠ 0 := ne_of_gt hp_pos_τ
      have hρ_eq : ρ_fn τ = Real.sqrt (p_fn τ ^ 2 + q_fn τ ^ 2) := by
        dsimp only [ρ_fn, torusRho, u0, u1]; rw [← hnorm_sq τ]
      have hρ_pos : 0 < ρ_fn τ := by
        rw [hρ_eq]
        exact Real.sqrt_pos.mpr (by nlinarith [hp_ge τ, sq_nonneg (q_fn τ)])
      have hρ_ne : ρ_fn τ ≠ 0 := ne_of_gt hρ_pos
      have hsqrt_div : Real.sqrt (1 + (q_fn τ / p_fn τ) ^ 2) = ρ_fn τ / p_fn τ := by
        have h1 : 1 + (q_fn τ / p_fn τ) ^ 2 =
            (p_fn τ ^ 2 + q_fn τ ^ 2) / (p_fn τ ^ 2) := by
          field_simp [hp_ne]
        rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hp_pos_τ), hρ_eq]
      let α := Real.arctan (q_fn τ / p_fn τ)
      have hcos_α : Real.cos α = p_fn τ / ρ_fn τ := by
        dsimp only [α]
        rw [Real.cos_arctan, hsqrt_div, one_div_div]
      have hsin_α : Real.sin α = q_fn τ / ρ_fn τ := by
        dsimp only [α]
        rw [Real.sin_arctan, hsqrt_div, div_div_div_cancel_right₀ hp_ne]
      have hθ_eq : θ_lift τ = τ + α := rfl
      have hx_coord : ρ_fn τ * Real.cos (θ_lift τ) = (u τ) 0 := by
        rw [hθ_eq, Real.cos_add, hcos_α, hsin_α]
        have hmul : ρ_fn τ * (Real.cos τ * (p_fn τ / ρ_fn τ) -
            Real.sin τ * (q_fn τ / ρ_fn τ)) =
            Real.cos τ * p_fn τ - Real.sin τ * q_fn τ := by
          field_simp [hρ_ne]
        rw [hmul]
        dsimp only [p_fn, q_fn, u0, u1]
        linear_combination (u τ) 0 * (Real.cos_sq_add_sin_sq τ)
      have hy_coord : ρ_fn τ * Real.sin (θ_lift τ) = (u τ) 1 := by
        rw [hθ_eq, Real.sin_add, hcos_α, hsin_α]
        have hmul : ρ_fn τ * (Real.sin τ * (p_fn τ / ρ_fn τ) +
            Real.cos τ * (q_fn τ / ρ_fn τ)) =
            Real.sin τ * p_fn τ + Real.cos τ * q_fn τ := by
          field_simp [hρ_ne]
        rw [hmul]
        dsimp only [p_fn, q_fn, u0, u1]
        linear_combination (u τ) 1 * (Real.cos_sq_add_sin_sq τ)
      ext i
      fin_cases i
      · simpa [BraidClosure.mkR3] using hx_coord
      · simpa [BraidClosure.mkR3] using hy_coord
      · simp [BraidClosure.mkR3, u2]
    refine ⟨ξ, hξ_smooth, hξ_per, hξ_bound, ?_⟩
    ext y
    constructor
    · rintro ⟨w, ⟨ψ, rfl⟩, rfl⟩
      refine ⟨σ ψ, ?_⟩
      have h1 := hPolar_recon (σ ψ)
      rw [hσ_right ψ] at h1
      rw [h1, hu_right_inv (σ ψ)]
    · rintro ⟨τ, rfl⟩
      refine ⟨torusSectionPoint ξ (θ_lift τ), ⟨θ_lift τ, rfl⟩, ?_⟩
      rw [hPolar_recon τ, hu_right_inv τ]

  
  
  
  let B_const : ℝ := 2 * Real.pi * max M₁ ((3 / 2 : ℝ) * M₂)
  let N₂ : ℕ := max 3 (Nat.ceil (B_const / ε_c1))
  refine ⟨N₂, le_max_left _ _, ?_⟩
  intro N hN_ge θ₀ P₀ hP₀_verts hP₀_simp hP₀_valid
  have hN3 : 3 ≤ N := le_trans (le_max_left _ _) hN_ge
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_le : B_const ≤ ε_c1 * (N : ℝ) := by
    have hceil_le : Nat.ceil (B_const / ε_c1) ≤ N := le_trans (le_max_right _ _) hN_ge
    have h1 : B_const / ε_c1 ≤ (Nat.ceil (B_const / ε_c1) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (B_const / ε_c1) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hceil_le
    rw [mul_comm]
    exact (div_le_iff₀ hε_c1_pos).mp (le_trans h1 h2)
  have hM₁_N : M₁ * (2 * Real.pi / (N : ℝ)) ≤ ε_c1 := by
    rw [← mul_div_assoc, div_le_iff₀ hN_pos]
    have hle : M₁ ≤ max M₁ ((3 / 2 : ℝ) * M₂) := le_max_left _ _
    have hmul : M₁ * (2 * Real.pi) ≤ B_const := by
      dsimp only [B_const]
      nlinarith [Real.pi_pos]
    linarith
  have hM₂_N : (3 / 2 : ℝ) * M₂ * (2 * Real.pi / (N : ℝ)) ≤ ε_c1 := by
    rw [← mul_div_assoc, div_le_iff₀ hN_pos]
    have hle : (3 / 2 : ℝ) * M₂ ≤ max M₁ ((3 / 2 : ℝ) * M₂) := le_max_right _ _
    have hmul : (3 / 2 : ℝ) * M₂ * (2 * Real.pi) ≤ B_const := by
      dsimp only [B_const]
      nlinarith [Real.pi_pos]
    linarith

  
  have hSimpPoly₀ : IsSimplePoly P₀.vertices :=
    ⟨P₀.three_le, fun s hs t ht hEq => hP₀_simp s t hs ht hEq⟩
  have hFam : IsSmoothKnotFamily (fun _ θ => smoothCornerRound P₀.vertices (1 / 4 : ℝ) θ) :=
    parametric_corner_round_knot_family P₀.vertices.length
      (fun _ => P₀.vertices) (fun _ => (1 / 4 : ℝ))
      (fun _ => rfl) (fun _ => contDiff_const) contDiff_const
      (fun _ => ⟨by norm_num, by norm_num⟩)
      (fun _ _ => hSimpPoly₀) (fun _ _ => hP₀_valid)
  have h0_Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  let K_ε : Knot := {
    curve := smoothCornerRound P₀.vertices (1 / 4 : ℝ)
    smooth := by
      have hfn : smoothCornerRound P₀.vertices (1 / 4 : ℝ) =
          (Function.uncurry (fun _ θ => smoothCornerRound P₀.vertices (1 / 4 : ℝ) θ)) ∘
            (fun θ : ℝ => ((0 : ℝ), θ)) := rfl
      rw [hfn]
      exact hFam.1.comp (contDiff_const.prodMk contDiff_id)
    periodic := hFam.2.1 0 h0_Icc
    injOn := hFam.2.2.1 0 h0_Icc
    immersion := hFam.2.2.2 0 h0_Icc
  }
  refine ⟨K_ε, rfl, ?_⟩

  
  let γ_un : ℝ → R3 := fun τ => K_ε.curve (τ - θ₀)
  have hγ_smooth : ContDiff ℝ (⊤ : ℕ∞) γ_un :=
    K_ε.smooth.comp (contDiff_id.sub contDiff_const)
  have hγ_per : ∀ τ : ℝ, γ_un (τ + 2 * Real.pi) = γ_un τ := by
    intro τ
    dsimp only [γ_un]
    rw [show τ + 2 * Real.pi - θ₀ = (τ - θ₀) + 2 * Real.pi by ring, K_ε.periodic]
  have hRange_un : Set.range γ_un = Set.range K_ε.curve := by
    ext y
    constructor
    · rintro ⟨τ, rfl⟩
      exact ⟨τ - θ₀, rfl⟩
    · rintro ⟨t, rfl⟩
      refine ⟨t + θ₀, ?_⟩
      dsimp only [γ_un]
      rw [add_sub_cancel_right]

  let V : List R3 := shiftedInscribedVertices K θ₀ N
  have hV_len : V.length = N := by
    dsimp only [V, shiftedInscribedVertices]
    exact List.length_ofFn
  have hV3 : 3 ≤ V.length := by rw [hV_len]; exact hN3
  let v : ℤ → R3 := fun m => K.curve (θ₀ + 2 * Real.pi * (m : ℝ) / (N : ℝ))
  obtain ⟨hVert, hBounds⟩ := hChordBounds N hN3 θ₀

  have hγ_c1 : ∀ τ : ℝ,
      ‖γ_un τ - K.curve τ‖ ≤ ε_c1 ∧ ‖deriv γ_un τ - deriv K.curve τ‖ ≤ ε_c1 := by
    intro τ
    let t : ℝ := τ - θ₀
    let s : ℝ := (N : ℝ) * t / (2 * Real.pi)
    let k : ℤ := Int.floor (s + 1 / 2)
    have hsk : |s - (k : ℝ)| ≤ 1 / 2 := by
      have h1 : (k : ℝ) ≤ s + 1 / 2 := Int.floor_le _
      have h2 : s + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsk_V : |(V.length : ℝ) * t / (2 * Real.pi) - (k : ℝ)| ≤ 1 / 2 := by
      rwa [hV_len]
    obtain ⟨hProx_SCR, ϑ, hϑ_mem, hDeriv_SCR⟩ := hCornerLocal V hV3 v hVert k t hsk_V
    obtain ⟨hCh_in, hCh_out, hVk_K, hVel_bd⟩ := hBounds k τ hsk
    have hCurve_eq : K_ε.curve = smoothCornerRound V (1 / 4 : ℝ) := by
      change smoothCornerRound P₀.vertices (1 / 4 : ℝ) = smoothCornerRound V (1 / 4 : ℝ)
      rw [hP₀_verts]
    refine ⟨?_, ?_⟩
    · have hmax_le : max ‖v k - v (k - 1)‖ ‖v (k + 1) - v k‖ ≤ M₁ * (2 * Real.pi / (N : ℝ)) :=
        max_le hCh_in hCh_out
      have h1 : ‖γ_un τ - v k‖ ≤ (1 / 2 : ℝ) * (M₁ * (2 * Real.pi / (N : ℝ))) := by
        dsimp only [γ_un]
        rw [hCurve_eq]
        exact le_trans hProx_SCR (mul_le_mul_of_nonneg_left hmax_le (by norm_num))
      calc ‖γ_un τ - K.curve τ‖
          ≤ ‖γ_un τ - v k‖ + ‖v k - K.curve τ‖ := by
              simpa only [dist_eq_norm] using dist_triangle (γ_un τ) (v k) (K.curve τ)
        _ ≤ (1 / 2 : ℝ) * (M₁ * (2 * Real.pi / (N : ℝ))) +
              (1 / 2 : ℝ) * M₁ * (2 * Real.pi / (N : ℝ)) := add_le_add h1 hVk_K
        _ = M₁ * (2 * Real.pi / (N : ℝ)) := by ring
        _ ≤ ε_c1 := hM₁_N
    · have hderiv_un : deriv γ_un τ = deriv (smoothCornerRound V (1 / 4 : ℝ)) t := by
        dsimp only [γ_un, t]
        rw [deriv_comp_sub_const K_ε.curve θ₀ τ, hCurve_eq]
      rw [hderiv_un, hDeriv_SCR, hV_len]
      exact le_trans (hVel_bd ϑ hϑ_mem) hM₂_N

  obtain ⟨ξ, hξ_smooth, hξ_per, hξ_bd, hξ_img⟩ := hSectionLift γ_un hγ_smooth hγ_per hγ_c1
  have hIso := hSecIso ξ hξ_smooth hξ_per hξ_bd
  rwa [hCore_eq, hξ_img, hRange_un] at hIso


theorem east_aligned_shifted_inscribed_projection (K : Knot)
    (hK_al : IsEastRayAlignedMirrorKnot K) (N_min : ℕ) :
    ∃ (N : ℕ) (θ₀ : ℝ) (τ_P : ℤ → ℝ) (k_ray : ℕ) (η_ray : ℝ),
      N_min ≤ N ∧
      100 ≤ N ∧
      let V := shiftedInscribedVertices K θ₀ N
      ProjectsPolygonalWith V mirrorConwayDiagram τ_P ∧
      (∀ k : ℤ, Int.floor (τ_P k) + 8 ≤ Int.floor (τ_P (k + 1))) ∧
      τ_P 1 + 3 < (k_ray : ℝ) ∧
      (k_ray : ℝ) + 3 < τ_P 2 ∧
      0 < η_ray ∧
      let p_top := projXY (plCurve V (k_ray : ℝ))
      let p_bot := projXY (plCurve V ((k_ray : ℝ) + 1))
      p_bot.2 < -η_ray ∧
      η_ray < p_top.2 ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1,
        let q := (1 - α) • p_top + α • p_bot
        q.2 ∈ Set.Icc (-η_ray) η_ray →
        ∀ x : ℝ, q.1 < x → (x, q.2) ∉ projXY '' plPolyImage V) :=
by
  classical
  
  have hPigeonhole : ∀ (τ : ℤ → ℝ),
      (∀ k q : ℤ, τ (k + 22 * q) = τ k + (q : ℝ) * (2 * Real.pi)) →
      ∀ (N : ℕ), 1 ≤ N →
      ∃ θ₀ : ℝ,
        0 ≤ θ₀ ∧
        θ₀ < 2 * Real.pi / (N : ℝ) ∧
        (∀ k m : ℤ, (2 * Real.pi / (N : ℝ)) / 48 ≤
          |θ₀ + (m : ℝ) * (2 * Real.pi / (N : ℝ)) - τ k|) ∧
        (∀ m : ℤ, (2 * Real.pi / (N : ℝ)) / 48 ≤
          |θ₀ + (m : ℝ) * (2 * Real.pi / (N : ℝ)) - (τ 1 + τ 2) / 2|) := by
    intro τ hTauPer N hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    let h_N : ℝ := 2 * Real.pi / (N : ℝ)
    have hh_pos : 0 < h_N := div_pos (by positivity) hN_pos
    let T : Fin 23 → ℝ := fun i =>
      if i.val < 22 then τ ((i.val : ℤ) + 1) else (τ 1 + τ 2) / 2
    let B : Fin 23 → Finset ℕ := fun i =>
      (Finset.range 24).filter (fun c =>
        ∃ m : ℤ, |(c : ℝ) / 24 * h_N + (m : ℝ) * h_N - T i| < h_N / 48)
    have hB_le : ∀ i : Fin 23, (B i).card ≤ 1 := by
      intro i
      refine Finset.card_le_one.mpr ?_
      intro c₁ hc₁ c₂ hc₂
      simp only [B, Finset.mem_filter, Finset.mem_range] at hc₁ hc₂
      rcases hc₁ with ⟨hc₁_lt, m₁, hm₁⟩
      rcases hc₂ with ⟨hc₂_lt, m₂, hm₂⟩
      have hdiff : |(((c₂ : ℤ) - (c₁ : ℤ) + 24 * (m₂ - m₁) : ℤ) : ℝ)| * (h_N / 24) <
          h_N / 24 := by
        have htri : |((c₂ : ℝ) / 24 * h_N + (m₂ : ℝ) * h_N - T i) -
            ((c₁ : ℝ) / 24 * h_N + (m₁ : ℝ) * h_N - T i)| < h_N / 24 := by
          calc |((c₂ : ℝ) / 24 * h_N + (m₂ : ℝ) * h_N - T i) -
                ((c₁ : ℝ) / 24 * h_N + (m₁ : ℝ) * h_N - T i)|
              ≤ |(c₂ : ℝ) / 24 * h_N + (m₂ : ℝ) * h_N - T i| +
                |(c₁ : ℝ) / 24 * h_N + (m₁ : ℝ) * h_N - T i| := abs_sub _ _
            _ < h_N / 48 + h_N / 48 := add_lt_add hm₂ hm₁
            _ = h_N / 24 := by ring
        have heq : ((c₂ : ℝ) / 24 * h_N + (m₂ : ℝ) * h_N - T i) -
            ((c₁ : ℝ) / 24 * h_N + (m₁ : ℝ) * h_N - T i) =
            (((c₂ : ℤ) - (c₁ : ℤ) + 24 * (m₂ - m₁) : ℤ) : ℝ) * (h_N / 24) := by
          push_cast
          ring
        rw [heq, abs_mul, abs_of_pos (by positivity : 0 < h_N / 24)] at htri
        exact htri
      have hlt1 : |(((c₂ : ℤ) - (c₁ : ℤ) + 24 * (m₂ - m₁) : ℤ) : ℝ)| < 1 := by
        have hpos24 : 0 < h_N / 24 := by positivity
        nlinarith
      have hlt1_int : |(c₂ : ℤ) - (c₁ : ℤ) + 24 * (m₂ - m₁)| < (1 : ℤ) := by
        exact_mod_cast hlt1
      have hz0 : (c₂ : ℤ) - (c₁ : ℤ) + 24 * (m₂ - m₁) = 0 :=
        Int.abs_lt_one_iff.mp hlt1_int
      omega
    have hcard_lt : (Finset.univ.biUnion B).card < (Finset.range 24).card := by
      calc (Finset.univ.biUnion B).card
          ≤ ∑ i : Fin 23, (B i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin 23, 1 := Finset.sum_le_sum (fun i _ => hB_le i)
        _ = 23 := by simp
        _ < 24 := by omega
        _ = (Finset.range 24).card := (Finset.card_range 24).symm
    obtain ⟨c_star, hc_mem, hc_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    have hc_lt : c_star < 24 := Finset.mem_range.mp hc_mem
    have h_avoid_T : ∀ (i : Fin 23) (m : ℤ),
        h_N / 48 ≤ |(c_star : ℝ) / 24 * h_N + (m : ℝ) * h_N - T i| := by
      intro i m
      by_contra hlt
      push Not at hlt
      apply hc_not_bad
      rw [Finset.mem_biUnion]
      refine ⟨i, Finset.mem_univ i, ?_⟩
      simp only [B, Finset.mem_filter, Finset.mem_range]
      exact ⟨hc_lt, m, hlt⟩
    refine ⟨(c_star : ℝ) / 24 * h_N, by positivity, ?_, ?_, ?_⟩
    · calc (c_star : ℝ) / 24 * h_N
          < 1 * h_N := by
            refine mul_lt_mul_of_pos_right ?_ hh_pos
            have : (c_star : ℝ) < 24 := by exact_mod_cast hc_lt
            linarith
        _ = h_N := one_mul h_N
    · intro k m
      let r₀ : ℕ := ((k - 1) % 22).toNat
      let q : ℤ := (k - 1) / 22
      have hr₀_lt : r₀ < 22 := by
        have h1 : 0 ≤ (k - 1) % 22 := Int.emod_nonneg _ (by omega)
        have h2 : (k - 1) % 22 < 22 := Int.emod_lt_of_pos _ (by omega)
        omega
      have hk_eq : k = ((r₀ : ℤ) + 1) + 22 * q := by
        have h1 : 0 ≤ (k - 1) % 22 := Int.emod_nonneg _ (by omega)
        have hdiv := Int.mul_ediv_add_emod (k - 1) 22
        omega
      have htau_k : τ k = T ⟨r₀, by omega⟩ + ((q * (N : ℤ) : ℤ) : ℝ) * h_N := by
        have hT : T ⟨r₀, by omega⟩ = τ ((r₀ : ℤ) + 1) := by
          simp only [T, hr₀_lt, ↓reduceIte]
        conv_lhs => rw [hk_eq]
        rw [hTauPer, hT]
        have hNh : (N : ℝ) * h_N = 2 * Real.pi := by
          dsimp only [h_N]
          field_simp
        push_cast
        rw [mul_assoc, hNh]
      have hrew : (c_star : ℝ) / 24 * h_N + (m : ℝ) * h_N - τ k =
          (c_star : ℝ) / 24 * h_N + ((m - q * (N : ℤ) : ℤ) : ℝ) * h_N - T ⟨r₀, by omega⟩ := by
        rw [htau_k]
        push_cast
        ring
      rw [hrew]
      exact h_avoid_T ⟨r₀, by omega⟩ (m - q * (N : ℤ))
    · intro m
      have hT22 : T ⟨22, by omega⟩ = (τ 1 + τ 2) / 2 := by
        simp only [T, show ¬ (22 < 22) by omega, ↓reduceIte]
      rw [← hT22]
      exact h_avoid_T ⟨22, by omega⟩ m

  
  let mirrorCrossingMate : ℕ → ℕ := fun a =>
    match mirrorConwayDiagram.find? (fun c => (c.1 == a) || (crossingOverIn c == a)) with
    | some c => if c.1 == a then crossingOverIn c else c.1
    | none => a
  have hDiagLen : mirrorConwayDiagram.length = 11 := rfl
  have hMateCr : ∀ r : Fin mirrorConwayDiagram.length,
      let c := mirrorConwayDiagram[r.val]'r.isLt
      1 ≤ c.1 ∧ c.1 ≤ 22 ∧
      1 ≤ crossingOverIn c ∧ crossingOverIn c ≤ 22 ∧
      c.1 ≠ crossingOverIn c ∧
      mirrorCrossingMate c.1 = crossingOverIn c ∧
      mirrorCrossingMate (crossingOverIn c) = c.1 := by decide
  have hMateArc : ∀ a ∈ Finset.Icc 1 22,
      ∃ r : Fin mirrorConwayDiagram.length,
        let c := mirrorConwayDiagram[r.val]'r.isLt
        (a = c.1 ∧ mirrorCrossingMate a = crossingOverIn c) ∨
        (a = crossingOverIn c ∧ mirrorCrossingMate a = c.1) := by decide

  
  rcases hK_al with ⟨τ, δ_arc, η_strip, r_loc, hProjK, hδ_pos, hη_pos, hr_pos,
    hArc1, hArc2, hMid0, hSouth, hBot_al, hTop_al, hRayIso⟩
  rcases hProjK with ⟨hSingleBool, hImm2D, hMonoTau, hPerTau_raw,
    hOpenInjK, hOpenAvoidK, hCrossK⟩
  let t_mid : ℝ := (τ 1 + τ 2) / 2
  let f : ℝ → ℝ × ℝ := projXY ∘ K.curve
  let z : ℝ → ℝ := projZ ∘ K.curve

  have hPerGen : ∀ {E : Type} (g : ℝ → E),
      (∀ s, g (s + 2 * Real.pi) = g s) →
      ∀ (s : ℝ) (q : ℤ), g (s + (q : ℝ) * (2 * Real.pi)) = g s := by
    intro E g hg s q
    have hnat : ∀ n : ℕ,
        g (s + (n : ℝ) * (2 * Real.pi)) = g s ∧
        g (s - (n : ℝ) * (2 * Real.pi)) = g s := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        constructor
        · have heq : s + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) =
              (s + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
          rw [heq, hg, ih.1]
        · have heq : s - ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) =
              (s - (n : ℝ) * (2 * Real.pi)) - 2 * Real.pi := by push_cast; ring
          have hcan : ((s - (n : ℝ) * (2 * Real.pi)) - 2 * Real.pi) + 2 * Real.pi =
              s - (n : ℝ) * (2 * Real.pi) := by ring
          rw [heq, ← hg ((s - (n : ℝ) * (2 * Real.pi)) - 2 * Real.pi), hcan, ih.2]
    rcases Int.eq_nat_or_neg q with ⟨n, rfl | rfl⟩
    · simpa using (hnat n).1
    · push_cast
      rw [neg_mul, ← sub_eq_add_neg]
      exact (hnat n).2

  have hTauPer : ∀ k q : ℤ, τ (k + 22 * q) = τ k + (q : ℝ) * (2 * Real.pi) := by
    have h22 : ∀ k : ℤ, τ (k + 22) = τ k + 2 * Real.pi := by
      intro k
      simpa [hDiagLen] using hPerTau_raw k
    have hnat : ∀ (n : ℕ) (k : ℤ),
        τ (k + 22 * (n : ℤ)) = τ k + (n : ℝ) * (2 * Real.pi) ∧
        τ (k - 22 * (n : ℤ)) = τ k - (n : ℝ) * (2 * Real.pi) := by
      intro n
      induction n with
      | zero => intro k; simp
      | succ n ih =>
        intro k
        constructor
        · have hk : k + 22 * ((n + 1 : ℕ) : ℤ) = (k + 22 * (n : ℤ)) + 22 := by omega
          rw [hk, h22, (ih k).1]
          push_cast; ring
        · have hk : (k - 22 * ((n + 1 : ℕ) : ℤ)) + 22 = k - 22 * (n : ℤ) := by omega
          have hstep := h22 (k - 22 * ((n + 1 : ℕ) : ℤ))
          rw [hk, (ih k).2] at hstep
          have hcast : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; rfl
          rw [hcast]
          linarith
    intro k q
    rcases Int.eq_nat_or_neg q with ⟨n, rfl | rfl⟩
    · exact (hnat n k).1
    · have h := (hnat n k).2
      have hk : k + 22 * -(n : ℤ) = k - 22 * (n : ℤ) := by omega
      rw [hk, h]
      push_cast; ring

  have hSmoothAll : ∃ (v_min M₁ M₂ M_z Δτ_min D_min Δz_min d_cross c_inv ρ₀ d_sep vy_min : ℝ),
      0 < v_min ∧ 1 ≤ M₁ ∧ 1 ≤ M₂ ∧ 1 ≤ M_z ∧
      0 < Δτ_min ∧ 0 < D_min ∧ 0 < Δz_min ∧ 0 < d_cross ∧
      0 < c_inv ∧ 0 < ρ₀ ∧ 0 < d_sep ∧ 0 < vy_min ∧
      (∀ k : ℤ, Δτ_min ≤ τ (k + 1) - τ k) ∧
      (∀ θ : ℝ, v_min ≤ ‖deriv f θ‖ ∧ ‖deriv f θ‖ ≤ M₁) ∧
      (∀ a b : ℝ, ‖f b - f a‖ ≤ M₁ * |b - a|) ∧
      (∀ a b : ℝ, ‖deriv f b - deriv f a‖ ≤ M₂ * |b - a|) ∧
      (∀ a b : ℝ, |z b - z a| ≤ M_z * |b - a|) ∧
      (∀ θ h : ℝ, ‖f (θ + h) - f θ - h • deriv f θ‖ ≤ M₂ * h ^ 2) ∧
      (∀ r : Fin mirrorConwayDiagram.length,
        let c := mirrorConwayDiagram[r.val]'r.isLt
        let u := τ (c.1 : ℤ)
        let o := τ (crossingOverIn c : ℤ)
        let vo := deriv f o
        let vu := deriv f u
        Δz_min ≤ z o - z u ∧
        D_min ≤ |vo.1 * vu.2 - vo.2 * vu.1| ∧
        (∀ r' : Fin mirrorConwayDiagram.length, r' ≠ r →
          d_cross ≤ ‖f u - f (τ ((mirrorConwayDiagram[r'.val]'r'.isLt).1 : ℤ))‖) ∧
        (∀ a b : ℝ, c_inv * (|a| + |b|) ≤ ‖a • vu - b • vo‖)) ∧
      M₂ * ρ₀ ≤ v_min / 8 ∧
      M₂ * ρ₀ ≤ c_inv / 8 ∧
      (∀ α β : ℝ, ‖f α - f β‖ < d_sep →
        (∃ q : ℤ, |α - β - (q : ℝ) * (2 * Real.pi)| < ρ₀) ∨
        (∃ r : Fin mirrorConwayDiagram.length, ∃ q₁ q₂ : ℤ,
          let c := mirrorConwayDiagram[r.val]'r.isLt
          (|α - (q₁ : ℝ) * (2 * Real.pi) - τ (c.1 : ℤ)| < ρ₀ ∧
           |β - (q₂ : ℝ) * (2 * Real.pi) - τ (crossingOverIn c : ℤ)| < ρ₀) ∨
          (|α - (q₁ : ℝ) * (2 * Real.pi) - τ (crossingOverIn c : ℤ)| < ρ₀ ∧
           |β - (q₂ : ℝ) * (2 * Real.pi) - τ (c.1 : ℤ)| < ρ₀))) ∧
      (∀ a b : ℝ, t_mid - δ_arc ≤ a → a ≤ b → b ≤ t_mid + δ_arc →
        (f b).2 - (f a).2 ≤ -vy_min * (b - a)) := by
    let L_xy : R3 →L[ℝ] ℝ × ℝ := (inscribedProjR3 0).prod (inscribedProjR3 1)
    let L_y : R3 →L[ℝ] ℝ := inscribedProjR3 1
    let L_z : R3 →L[ℝ] ℝ := inscribedProjR3 2
    have hf_eq : f = L_xy ∘ K.curve := rfl
    have hz_eq : z = L_z ∘ K.curve := rfl
    have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f := L_xy.contDiff.comp K.smooth
    have hz_smooth : ContDiff ℝ (⊤ : ℕ∞) z := L_z.contDiff.comp K.smooth
    have hdf_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := hf_smooth.deriv'
    have hddf_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv f)) := hdf_smooth.deriv'
    have hdz_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv z) := hz_smooth.deriv'
    have hf_diff : Differentiable ℝ f := hf_smooth.differentiable (by decide)
    have hdf_diff : Differentiable ℝ (deriv f) := hdf_smooth.differentiable (by decide)
    have hz_diff : Differentiable ℝ z := hz_smooth.differentiable (by decide)
    have hf_per1 : ∀ s, f (s + 2 * Real.pi) = f s := fun s => congrArg projXY (K.periodic s)
    have hz_per1 : ∀ s, z (s + 2 * Real.pi) = z s := fun s => congrArg projZ (K.periodic s)
    have hdf_per1 : ∀ s, deriv f (s + 2 * Real.pi) = deriv f s := by
      intro s
      have hfun : (fun u => f (u + 2 * Real.pi)) = f := funext hf_per1
      calc deriv f (s + 2 * Real.pi)
          = deriv (fun u => f (u + 2 * Real.pi)) s := (deriv_comp_add_const f (2 * Real.pi) s).symm
        _ = deriv f s := by rw [hfun]
    have hddf_per1 : ∀ s, deriv (deriv f) (s + 2 * Real.pi) = deriv (deriv f) s := by
      intro s
      have hfun : (fun u => deriv f (u + 2 * Real.pi)) = deriv f := funext hdf_per1
      calc deriv (deriv f) (s + 2 * Real.pi)
          = deriv (fun u => deriv f (u + 2 * Real.pi)) s :=
            (deriv_comp_add_const (deriv f) (2 * Real.pi) s).symm
        _ = deriv (deriv f) s := by rw [hfun]
    have hdz_per1 : ∀ s, deriv z (s + 2 * Real.pi) = deriv z s := by
      intro s
      have hfun : (fun u => z (u + 2 * Real.pi)) = z := funext hz_per1
      calc deriv z (s + 2 * Real.pi)
          = deriv (fun u => z (u + 2 * Real.pi)) s :=
            (deriv_comp_add_const z (2 * Real.pi) s).symm
        _ = deriv z s := by rw [hfun]
    let I₀ : Set ℝ := Set.Icc 0 (2 * Real.pi)
    have hI₀_comp : IsCompact I₀ := isCompact_Icc
    have hI₀_ne : I₀.Nonempty := ⟨0, Set.left_mem_Icc.mpr (by positivity)⟩
    have hmod_mem : ∀ θ : ℝ, ∃ q : ℤ, θ - (q : ℝ) * (2 * Real.pi) ∈ I₀ := by
      intro θ
      let q : ℤ := Int.floor (θ / (2 * Real.pi))
      refine ⟨q, ?_, ?_⟩
      · have hle := Int.floor_le (θ / (2 * Real.pi))
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        have := (le_div_iff₀ h2pi).mp hle
        linarith
      · have hlt := Int.lt_floor_add_one (θ / (2 * Real.pi))
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        have := (div_lt_iff₀ h2pi).mp hlt
        linarith
    obtain ⟨θ_min, _, hθ_min⟩ := hI₀_comp.exists_isMinOn hI₀_ne
      (hdf_smooth.continuous.norm.continuousOn)
    let v_min : ℝ := ‖deriv f θ_min‖
    have hv_min_pos : 0 < v_min := norm_pos_iff.mpr (hImm2D θ_min)
    have hv_min_le : ∀ θ : ℝ, v_min ≤ ‖deriv f θ‖ := by
      intro θ
      obtain ⟨q, hq⟩ := hmod_mem θ
      have hper := hPerGen (deriv f) hdf_per1 (θ - (q : ℝ) * (2 * Real.pi)) q
      rw [sub_add_cancel] at hper
      rw [hper]
      exact isMinOn_iff.mp hθ_min _ hq
    obtain ⟨C₁, hC₁⟩ := hI₀_comp.exists_bound_of_continuousOn hdf_smooth.continuous.continuousOn
    let M₁ : ℝ := max 1 C₁
    have hM₁_ge1 : 1 ≤ M₁ := le_max_left _ _
    have hM₁_le : ∀ θ : ℝ, ‖deriv f θ‖ ≤ M₁ := by
      intro θ
      obtain ⟨q, hq⟩ := hmod_mem θ
      have hper := hPerGen (deriv f) hdf_per1 (θ - (q : ℝ) * (2 * Real.pi)) q
      rw [sub_add_cancel] at hper
      rw [hper]
      exact (hC₁ _ hq).trans (le_max_right _ _)
    obtain ⟨C₂, hC₂⟩ := hI₀_comp.exists_bound_of_continuousOn hddf_smooth.continuous.continuousOn
    let M₂ : ℝ := max 1 C₂
    have hM₂_ge1 : 1 ≤ M₂ := le_max_left _ _
    have hM₂_le : ∀ θ : ℝ, ‖deriv (deriv f) θ‖ ≤ M₂ := by
      intro θ
      obtain ⟨q, hq⟩ := hmod_mem θ
      have hper := hPerGen (deriv (deriv f)) hddf_per1 (θ - (q : ℝ) * (2 * Real.pi)) q
      rw [sub_add_cancel] at hper
      rw [hper]
      exact (hC₂ _ hq).trans (le_max_right _ _)
    obtain ⟨Cz, hCz⟩ := hI₀_comp.exists_bound_of_continuousOn hdz_smooth.continuous.continuousOn
    let M_z : ℝ := max 1 Cz
    have hMz_ge1 : 1 ≤ M_z := le_max_left _ _
    have hMz_le : ∀ θ : ℝ, ‖deriv z θ‖ ≤ M_z := by
      intro θ
      obtain ⟨q, hq⟩ := hmod_mem θ
      have hper := hPerGen (deriv z) hdz_per1 (θ - (q : ℝ) * (2 * Real.pi)) q
      rw [sub_add_cancel] at hper
      rw [hper]
      exact (hCz _ hq).trans (le_max_right _ _)
    have hf_lip : ∀ a b : ℝ, ‖f b - f a‖ ≤ M₁ * |b - a| := by
      intro a b
      simpa [Real.norm_eq_abs] using
        convex_univ.norm_image_sub_le_of_norm_deriv_le
          (fun x _ => hf_diff x) (fun x _ => hM₁_le x) (Set.mem_univ a) (Set.mem_univ b)
    have hdf_lip : ∀ a b : ℝ, ‖deriv f b - deriv f a‖ ≤ M₂ * |b - a| := by
      intro a b
      simpa [Real.norm_eq_abs] using
        convex_univ.norm_image_sub_le_of_norm_deriv_le
          (fun x _ => hdf_diff x) (fun x _ => hM₂_le x) (Set.mem_univ a) (Set.mem_univ b)
    have hz_lip : ∀ a b : ℝ, |z b - z a| ≤ M_z * |b - a| := by
      intro a b
      simpa [Real.norm_eq_abs] using
        convex_univ.norm_image_sub_le_of_norm_deriv_le
          (fun x _ => hz_diff x) (fun x _ => hMz_le x) (Set.mem_univ a) (Set.mem_univ b)
    have hf_taylor : ∀ θ h : ℝ, ‖f (θ + h) - f θ - h • deriv f θ‖ ≤ M₂ * h ^ 2 := by
      intro θ h
      let g : ℝ → ℝ × ℝ := fun s => f s - s • deriv f θ
      let g' : ℝ → ℝ × ℝ := fun s => deriv f s - deriv f θ
      have hg_deriv : ∀ s ∈ Set.uIcc θ (θ + h),
          HasDerivWithinAt g (g' s) (Set.uIcc θ (θ + h)) s := by
        intro s _
        have h1 : HasDerivAt f (deriv f s) s := (hf_diff s).hasDerivAt
        have h2 : HasDerivAt (fun u : ℝ => u • deriv f θ) (deriv f θ) s := by
          simpa [one_smul] using (hasDerivAt_id s).smul_const (deriv f θ)
        exact (h1.sub h2).hasDerivWithinAt
      have hg_bound : ∀ s ∈ Set.uIcc θ (θ + h), ‖g' s‖ ≤ M₂ * |h| := by
        intro s hs
        have hs_le : |s - θ| ≤ |h| := by
          rw [Set.mem_uIcc] at hs
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;>
            cases abs_cases h <;> linarith
        exact (hdf_lip θ s).trans (mul_le_mul_of_nonneg_left hs_le (by linarith))
      have hmvt := (convex_uIcc θ (θ + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
        hg_deriv hg_bound Set.left_mem_uIcc Set.right_mem_uIcc
      have hsub_eq : g (θ + h) - g θ = f (θ + h) - f θ - h • deriv f θ := by
        dsimp only [g]
        ext <;> simp <;> ring
      rw [hsub_eq] at hmvt
      have hrhs : (M₂ * |h|) * ‖(θ + h) - θ‖ = M₂ * h ^ 2 := by
        rw [add_sub_cancel_left, Real.norm_eq_abs]
        calc (M₂ * |h|) * |h| = M₂ * (|h| ^ 2) := by ring
          _ = M₂ * h ^ 2 := by rw [sq_abs]
      rw [hrhs] at hmvt
      exact hmvt

    
    obtain ⟨i_gap, _, hi_gap⟩ := Finset.exists_min_image
      (Finset.univ : Finset (Fin 22))
      (fun i : Fin 22 => τ ((i.val : ℤ) + 1) - τ (i.val : ℤ))
      ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
    let Δτ_min : ℝ := τ ((i_gap.val : ℤ) + 1) - τ (i_gap.val : ℤ)
    have hΔτ_pos : 0 < Δτ_min := sub_pos.mpr (hMonoTau (by omega))
    have hΔτ_le : ∀ k : ℤ, Δτ_min ≤ τ (k + 1) - τ k := by
      intro k
      let r₀ : ℕ := (k % 22).toNat
      let q : ℤ := k / 22
      have hr₀_lt : r₀ < 22 := by
        have h1 : 0 ≤ k % 22 := Int.emod_nonneg k (by omega)
        have h2 : k % 22 < 22 := Int.emod_lt_of_pos k (by omega)
        omega
      have hk_eq : k = (r₀ : ℤ) + 22 * q := by
        have h1 : 0 ≤ k % 22 := Int.emod_nonneg k (by omega)
        have hdiv := Int.mul_ediv_add_emod k 22
        omega
      have hk1_eq : k + 1 = ((r₀ : ℤ) + 1) + 22 * q := by omega
      have hdiff : τ (k + 1) - τ k = τ ((r₀ : ℤ) + 1) - τ (r₀ : ℤ) := by
        rw [hk1_eq, hk_eq, hTauPer, hTauPer]
        ring
      rw [hdiff]
      exact hi_gap ⟨r₀, hr₀_lt⟩ (Finset.mem_univ _)

    
    have hFin11_ne : (Finset.univ : Finset (Fin mirrorConwayDiagram.length)).Nonempty :=
      ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
    obtain ⟨r_z, _, hr_z⟩ := Finset.exists_min_image
      (Finset.univ : Finset (Fin mirrorConwayDiagram.length))
      (fun r => z (τ (crossingOverIn (mirrorConwayDiagram[r.val]'r.isLt) : ℤ)) -
                z (τ ((mirrorConwayDiagram[r.val]'r.isLt).1 : ℤ)))
      hFin11_ne
    let Δz_min : ℝ := z (τ (crossingOverIn (mirrorConwayDiagram[r_z.val]'r_z.isLt) : ℤ)) -
                      z (τ ((mirrorConwayDiagram[r_z.val]'r_z.isLt).1 : ℤ))
    have hΔz_pos : 0 < Δz_min := sub_pos.mpr (hCrossK r_z).2.1
    obtain ⟨r_d, _, hr_d⟩ := Finset.exists_min_image
      (Finset.univ : Finset (Fin mirrorConwayDiagram.length))
      (fun r =>
        let c := mirrorConwayDiagram[r.val]'r.isLt
        let vo := deriv f (τ (crossingOverIn c : ℤ))
        let vu := deriv f (τ (c.1 : ℤ))
        |vo.1 * vu.2 - vo.2 * vu.1|)
      hFin11_ne
    let D_min : ℝ :=
      let c := mirrorConwayDiagram[r_d.val]'r_d.isLt
      let vo := deriv f (τ (crossingOverIn c : ℤ))
      let vu := deriv f (τ (c.1 : ℤ))
      |vo.1 * vu.2 - vo.2 * vu.1|
    have hD_min_pos : 0 < D_min := by
      have hcr := (hCrossK r_d).2.2.2
      dsimp only [D_min]
      split_ifs at hcr <;> exact abs_pos.mpr (by linarith)
    let P_pairs : Finset (Fin mirrorConwayDiagram.length × Fin mirrorConwayDiagram.length) :=
      Finset.univ.filter (fun p => p.2 ≠ p.1)
    have hP_ne : P_pairs.Nonempty := by
      refine ⟨(⟨0, by decide⟩, ⟨1, by decide⟩), ?_⟩
      simp [P_pairs]
    obtain ⟨p_c, hp_c_mem, hp_c⟩ := Finset.exists_min_image P_pairs
      (fun p => ‖f (τ ((mirrorConwayDiagram[p.1.val]'p.1.isLt).1 : ℤ)) -
                 f (τ ((mirrorConwayDiagram[p.2.val]'p.2.isLt).1 : ℤ))‖)
      hP_ne
    let d_cross : ℝ := ‖f (τ ((mirrorConwayDiagram[p_c.1.val]'p_c.1.isLt).1 : ℤ)) -
                        f (τ ((mirrorConwayDiagram[p_c.2.val]'p_c.2.isLt).1 : ℤ))‖
    have hd_cross_pos : 0 < d_cross := by
      have hne : p_c.2 ≠ p_c.1 := (Finset.mem_filter.mp hp_c_mem).2
      exact norm_pos_iff.mpr (sub_ne_zero.mpr ((hCrossK p_c.1).2.2.1 p_c.2 hne))
    let c_inv : ℝ := D_min / (4 * M₁)
    have hc_inv_pos : 0 < c_inv := by positivity
    have hCrossAll : ∀ r : Fin mirrorConwayDiagram.length,
        let c := mirrorConwayDiagram[r.val]'r.isLt
        let u := τ (c.1 : ℤ)
        let o := τ (crossingOverIn c : ℤ)
        let vo := deriv f o
        let vu := deriv f u
        Δz_min ≤ z o - z u ∧
        D_min ≤ |vo.1 * vu.2 - vo.2 * vu.1| ∧
        (∀ r' : Fin mirrorConwayDiagram.length, r' ≠ r →
          d_cross ≤ ‖f u - f (τ ((mirrorConwayDiagram[r'.val]'r'.isLt).1 : ℤ))‖) ∧
        (∀ a b : ℝ, c_inv * (|a| + |b|) ≤ ‖a • vu - b • vo‖) := by
      intro r
      refine ⟨hr_z r (Finset.mem_univ r), hr_d r (Finset.mem_univ r), ?_, ?_⟩
      · intro r' hr'
        exact hp_c (r, r') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩)
      · intro a b
        let c := mirrorConwayDiagram[r.val]'r.isLt
        let vu := deriv f (τ (c.1 : ℤ))
        let vo := deriv f (τ (crossingOverIn c : ℤ))
        let w : ℝ × ℝ := a • vu - b • vo
        have hD : D_min ≤ |vo.1 * vu.2 - vo.2 * vu.1| := hr_d r (Finset.mem_univ r)
        have hvo_n : ‖vo‖ ≤ M₁ := hM₁_le _
        have hvu_n : ‖vu‖ ≤ M₁ := hM₁_le _
        have hvo1 : |vo.1| ≤ M₁ := (norm_fst_le vo).trans hvo_n
        have hvo2 : |vo.2| ≤ M₁ := (norm_snd_le vo).trans hvo_n
        have hvu1 : |vu.1| ≤ M₁ := (norm_fst_le vu).trans hvu_n
        have hvu2 : |vu.2| ≤ M₁ := (norm_snd_le vu).trans hvu_n
        have hw1 : |w.1| ≤ ‖w‖ := norm_fst_le w
        have hw2 : |w.2| ≤ ‖w‖ := norm_snd_le w
        have hid_a : a * (vo.1 * vu.2 - vo.2 * vu.1) = vo.1 * w.2 - vo.2 * w.1 := by
          dsimp only [w]; simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul]; ring
        have hid_b : b * (vo.1 * vu.2 - vo.2 * vu.1) = vu.1 * w.2 - vu.2 * w.1 := by
          dsimp only [w]; simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul]; ring
        have ha_bd : |a| * D_min ≤ 2 * M₁ * ‖w‖ := by
          calc |a| * D_min
              ≤ |a| * |vo.1 * vu.2 - vo.2 * vu.1| :=
                mul_le_mul_of_nonneg_left hD (abs_nonneg a)
            _ = |a * (vo.1 * vu.2 - vo.2 * vu.1)| := (abs_mul _ _).symm
            _ = |vo.1 * w.2 - vo.2 * w.1| := by rw [hid_a]
            _ ≤ |vo.1 * w.2| + |vo.2 * w.1| := abs_sub _ _
            _ = |vo.1| * |w.2| + |vo.2| * |w.1| := by rw [abs_mul, abs_mul]
            _ ≤ M₁ * ‖w‖ + M₁ * ‖w‖ := add_le_add
                (mul_le_mul hvo1 hw2 (abs_nonneg _) (by linarith))
                (mul_le_mul hvo2 hw1 (abs_nonneg _) (by linarith))
            _ = 2 * M₁ * ‖w‖ := by ring
        have hb_bd : |b| * D_min ≤ 2 * M₁ * ‖w‖ := by
          calc |b| * D_min
              ≤ |b| * |vo.1 * vu.2 - vo.2 * vu.1| :=
                mul_le_mul_of_nonneg_left hD (abs_nonneg b)
            _ = |b * (vo.1 * vu.2 - vo.2 * vu.1)| := (abs_mul _ _).symm
            _ = |vu.1 * w.2 - vu.2 * w.1| := by rw [hid_b]
            _ ≤ |vu.1 * w.2| + |vu.2 * w.1| := abs_sub _ _
            _ = |vu.1| * |w.2| + |vu.2| * |w.1| := by rw [abs_mul, abs_mul]
            _ ≤ M₁ * ‖w‖ + M₁ * ‖w‖ := add_le_add
                (mul_le_mul hvu1 hw2 (abs_nonneg _) (by linarith))
                (mul_le_mul hvu2 hw1 (abs_nonneg _) (by linarith))
            _ = 2 * M₁ * ‖w‖ := by ring
        have hsum : (|a| + |b|) * D_min ≤ 4 * M₁ * ‖w‖ := by linarith
        have hM1_pos : 0 < 4 * M₁ := by linarith
        dsimp only [c_inv]
        exact (div_mul_eq_mul_div D_min (4 * M₁) (|a| + |b|)).trans_le
          ((div_le_iff₀ hM1_pos).mpr (by linarith))

    
    let ρ₀ : ℝ := min (min (Real.pi / 2) (Δτ_min / 4))
                      (min (v_min / (8 * M₂)) (c_inv / (8 * M₂)))
    have hρ₀_pos : 0 < ρ₀ := by
      refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_) <;> positivity
    have hρ₀_pi : ρ₀ ≤ Real.pi / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hρ₀_v : M₂ * ρ₀ ≤ v_min / 8 := by
      have hle : ρ₀ ≤ v_min / (8 * M₂) := (min_le_right _ _).trans (min_le_left _ _)
      have hM2_pos : (0 : ℝ) < M₂ := by linarith
      calc M₂ * ρ₀ ≤ M₂ * (v_min / (8 * M₂)) := mul_le_mul_of_nonneg_left hle (by linarith)
        _ = v_min / 8 := by field_simp
    have hρ₀_c : M₂ * ρ₀ ≤ c_inv / 8 := by
      have hle : ρ₀ ≤ c_inv / (8 * M₂) := (min_le_right _ _).trans (min_le_right _ _)
      have hM2_pos : (0 : ℝ) < M₂ := by linarith
      calc M₂ * ρ₀ ≤ M₂ * (c_inv / (8 * M₂)) := mul_le_mul_of_nonneg_left hle (by linarith)
        _ = c_inv / 8 := by field_simp

    let mod2pi : ℝ → ℝ := fun u => u - (Int.floor (u / (2 * Real.pi)) : ℝ) * (2 * Real.pi)
    have hmod2pi_mem : ∀ u : ℝ, mod2pi u ∈ I₀ := by
      intro u
      dsimp only [mod2pi, I₀]
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      refine ⟨?_, ?_⟩
      · have := (le_div_iff₀ h2pi).mp (Int.floor_le (u / (2 * Real.pi)))
        linarith
      · have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (u / (2 * Real.pi)))
        linarith
    let Away2pi : ℝ → ℝ → Prop := fun x y =>
      ρ₀ ≤ |x - y| ∧ ρ₀ ≤ |x - y - 2 * Real.pi| ∧ ρ₀ ≤ |x - y + 2 * Real.pi|
    have hAway_closed : ∀ g₁ g₂ : ℝ × ℝ → ℝ,
        Continuous g₁ → Continuous g₂ → IsClosed {p : ℝ × ℝ | Away2pi (g₁ p) (g₂ p)} := by
      intro g₁ g₂ hg₁ hg₂
      exact (isClosed_le continuous_const (hg₁.sub hg₂).abs).inter
        ((isClosed_le continuous_const ((hg₁.sub hg₂).sub continuous_const).abs).inter
         (isClosed_le continuous_const ((hg₁.sub hg₂).add continuous_const).abs))
    have hAway_forall_q : ∀ x y : ℝ, x ∈ I₀ → y ∈ I₀ → Away2pi x y →
        ∀ q : ℤ, ρ₀ ≤ |x - y - (q : ℝ) * (2 * Real.pi)| := by
      intro x y hx hy hAw q
      rcases hx with ⟨hx0, hx1⟩
      rcases hy with ⟨hy0, hy1⟩
      by_cases hq0 : q = 0
      · subst hq0; simpa using hAw.1
      · by_cases hq1 : q = 1
        · subst hq1; simpa using hAw.2.1
        · by_cases hqm1 : q = -1
          · subst hqm1
            have : x - y - ((-1 : ℤ) : ℝ) * (2 * Real.pi) = x - y + 2 * Real.pi := by
              push_cast; ring
            rw [this]; exact hAw.2.2
          · by_cases hq_pos : 2 ≤ q
            · have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
              have hmul : 4 * Real.pi ≤ (q : ℝ) * (2 * Real.pi) := by nlinarith [Real.pi_pos]
              have hneg : x - y - (q : ℝ) * (2 * Real.pi) ≤ -2 * Real.pi := by linarith
              rw [abs_of_nonpos (by linarith [Real.pi_pos])]
              linarith [Real.pi_pos]
            · have hq_neg : q ≤ -2 := by omega
              have hqR : (q : ℝ) ≤ -2 := by exact_mod_cast hq_neg
              have hmul : (q : ℝ) * (2 * Real.pi) ≤ -4 * Real.pi := by nlinarith [Real.pi_pos]
              have hpos : 2 * Real.pi ≤ x - y - (q : ℝ) * (2 * Real.pi) := by linarith
              rw [abs_of_nonneg (by linarith [Real.pi_pos])]
              linarith [Real.pi_pos]

    let S_closed : Set (ℝ × ℝ) :=
      {p : ℝ × ℝ | Away2pi p.1 p.2} ∩
      ⋂ r : Fin mirrorConwayDiagram.length,
        let c := mirrorConwayDiagram[r.val]'r.isLt
        let u₀ := mod2pi (τ (c.1 : ℤ))
        let o₀ := mod2pi (τ (crossingOverIn c : ℤ))
        ({p : ℝ × ℝ | Away2pi p.1 u₀} ∪ {p : ℝ × ℝ | Away2pi p.2 o₀}) ∩
        ({p : ℝ × ℝ | Away2pi p.1 o₀} ∪ {p : ℝ × ℝ | Away2pi p.2 u₀})
    have hS_closed : IsClosed S_closed := by
      refine (hAway_closed Prod.fst Prod.snd continuous_fst continuous_snd).inter ?_
      refine isClosed_iInter (fun r => ?_)
      exact ((hAway_closed Prod.fst _ continuous_fst continuous_const).union
             (hAway_closed Prod.snd _ continuous_snd continuous_const)).inter
            ((hAway_closed Prod.fst _ continuous_fst continuous_const).union
             (hAway_closed Prod.snd _ continuous_snd continuous_const))
    let S_away : Set (ℝ × ℝ) := (I₀ ×ˢ I₀) ∩ S_closed
    have hS_comp : IsCompact S_away := (hI₀_comp.prod hI₀_comp).inter_right hS_closed

    
    have hTau_locate : ∀ x : ℝ, ∃ j : ℤ, τ j ≤ x ∧ x < τ (j + 1) := by
      have htau_step_nat : ∀ (j₀ : ℤ) (n : ℕ),
          τ j₀ + (n : ℝ) * Δτ_min ≤ τ (j₀ + (n : ℤ)) ∧
          τ (j₀ - (n : ℤ)) ≤ τ j₀ - (n : ℝ) * Δτ_min := by
        intro j₀ n
        induction n with
        | zero => simp
        | succ n ih =>
          constructor
          · have h1 := hΔτ_le (j₀ + (n : ℤ))
            have hk : j₀ + ((n + 1 : ℕ) : ℤ) = (j₀ + (n : ℤ)) + 1 := by omega
            rw [hk]; push_cast; linarith [ih.1]
          · have h1 := hΔτ_le (j₀ - ((n + 1 : ℕ) : ℤ))
            have hk : (j₀ - ((n + 1 : ℕ) : ℤ)) + 1 = j₀ - (n : ℤ) := by omega
            rw [hk] at h1
            have hcast : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; rfl
            rw [hcast]
            linarith [ih.2]
      intro x
      obtain ⟨n_lo, hn_lo⟩ := exists_nat_ge ((τ 0 - x) / Δτ_min)
      let j₀ : ℤ := -(n_lo : ℤ)
      have hj₀ : τ j₀ ≤ x := by
        have h1 := (htau_step_nat 0 n_lo).2
        have h2 : τ 0 - x ≤ (n_lo : ℝ) * Δτ_min := (div_le_iff₀ hΔτ_pos).mp hn_lo
        dsimp only [j₀]; simpa using (by linarith : τ (0 - (n_lo : ℤ)) ≤ x)
      obtain ⟨n_hi, hn_hi⟩ := exists_nat_gt ((x - τ j₀) / Δτ_min)
      have hex : ∃ m : ℕ, x < τ (j₀ + (m : ℤ)) := by
        refine ⟨n_hi, ?_⟩
        have h1 := (htau_step_nat j₀ n_hi).1
        have h2 : x - τ j₀ < (n_hi : ℝ) * Δτ_min := (div_lt_iff₀ hΔτ_pos).mp hn_hi
        linarith
      let m_star : ℕ := Nat.find hex
      have hm_spec : x < τ (j₀ + (m_star : ℤ)) := Nat.find_spec hex
      have hm_pos : 0 < m_star := by
        by_contra h0
        have hm0 : m_star = 0 := by omega
        rw [hm0] at hm_spec
        simp at hm_spec
        linarith
      let k₀ : ℕ := m_star - 1
      have hk_lt : k₀ < m_star := by omega
      have hk_ge : τ (j₀ + (k₀ : ℤ)) ≤ x := le_of_not_gt (Nat.find_min hex hk_lt)
      refine ⟨j₀ + (k₀ : ℤ), hk_ge, ?_⟩
      have heq : j₀ + (k₀ : ℤ) + 1 = j₀ + (m_star : ℤ) := by omega
      rwa [heq]

    have hS_no_zero : ∀ p ∈ S_away, f p.1 ≠ f p.2 := by
      rintro ⟨x, y⟩ ⟨⟨hxI, hyI⟩, hAw_xy, hAw_cr⟩ hEq
      rw [Set.mem_iInter] at hAw_cr
      obtain ⟨j, hxj_le, hxj_lt⟩ := hTau_locate x
      obtain ⟨k, hyk_le, hyk_lt⟩ := hTau_locate y
      rcases lt_or_eq_of_le hxj_le with hxj | rfl
      · rcases lt_or_eq_of_le hyk_le with hyk | rfl
        · obtain ⟨m, hm⟩ := hOpenInjK j k x ⟨hxj, hxj_lt⟩ y ⟨hyk, hyk_lt⟩ hEq
          have hge := hAway_forall_q x y hxI hyI hAw_xy m
          rw [hm, sub_self, abs_zero] at hge
          linarith
        · exact hOpenAvoidK j k x ⟨hxj, hxj_lt⟩ hEq
      · rcases lt_or_eq_of_le hyk_le with hyk | rfl
        · exact hOpenAvoidK k j y ⟨hyk, hyk_lt⟩ hEq.symm
        · let a : ℕ := ((j - 1) % 22).toNat + 1
          let q₁ : ℤ := (j - 1) / 22
          let b : ℕ := ((k - 1) % 22).toNat + 1
          let q₂ : ℤ := (k - 1) / 22
          have ha_mem : a ∈ Finset.Icc 1 22 := by
            rw [Finset.mem_Icc]
            have h1 := Int.emod_nonneg (j - 1) (by omega : (22 : ℤ) ≠ 0)
            have h2 := Int.emod_lt_of_pos (j - 1) (by omega : (0 : ℤ) < 22)
            omega
          have hb_mem : b ∈ Finset.Icc 1 22 := by
            rw [Finset.mem_Icc]
            have h1 := Int.emod_nonneg (k - 1) (by omega : (22 : ℤ) ≠ 0)
            have h2 := Int.emod_lt_of_pos (k - 1) (by omega : (0 : ℤ) < 22)
            omega
          have hj_eq : j = (a : ℤ) + 22 * q₁ := by
            have h1 := Int.emod_nonneg (j - 1) (by omega : (22 : ℤ) ≠ 0)
            have hdiv := Int.mul_ediv_add_emod (j - 1) 22
            omega
          have hk_eq : k = (b : ℤ) + 22 * q₂ := by
            have h1 := Int.emod_nonneg (k - 1) (by omega : (22 : ℤ) ≠ 0)
            have hdiv := Int.mul_ediv_add_emod (k - 1) 22
            omega
          have htau_j : τ j = τ (a : ℤ) + (q₁ : ℝ) * (2 * Real.pi) := by rw [hj_eq, hTauPer]
          have htau_k : τ k = τ (b : ℤ) + (q₂ : ℝ) * (2 * Real.pi) := by rw [hk_eq, hTauPer]
          have hfa_fb : f (τ (a : ℤ)) = f (τ (b : ℤ)) := by
            have h1 := hPerGen f hf_per1 (τ (a : ℤ)) q₁
            have h2 := hPerGen f hf_per1 (τ (b : ℤ)) q₂
            rw [← htau_j] at h1
            rw [← htau_k] at h2
            rw [← h1, ← h2]
            exact hEq
          obtain ⟨r₁, hr₁⟩ := hMateArc a ha_mem
          obtain ⟨r₂, hr₂⟩ := hMateArc b hb_mem
          have hfu₁ : f (τ ((mirrorConwayDiagram[r₁.val]'r₁.isLt).1 : ℤ)) = f (τ (a : ℤ)) := by
            rcases hr₁ with ⟨ha, _⟩ | ⟨ha, _⟩
            · rw [ha]
            · rw [ha]; exact (hCrossK r₁).1
          have hfu₂ : f (τ ((mirrorConwayDiagram[r₂.val]'r₂.isLt).1 : ℤ)) = f (τ (b : ℤ)) := by
            rcases hr₂ with ⟨hb, _⟩ | ⟨hb, _⟩
            · rw [hb]
            · rw [hb]; exact (hCrossK r₂).1
          have hr_eq : r₁ = r₂ := by
            by_contra hne
            apply (hCrossK r₁).2.2.1 r₂ (Ne.symm hne)
            change f (τ ((mirrorConwayDiagram[r₁.val]'r₁.isLt).1 : ℤ)) =
                   f (τ ((mirrorConwayDiagram[r₂.val]'r₂.isLt).1 : ℤ))
            rw [hfu₁, hfa_fb, ← hfu₂]
          subst hr_eq
          by_cases hab : a = b
          · have hge := hAway_forall_q (τ j) (τ k) hxI hyI hAw_xy (q₁ - q₂)
            have hzero : τ j - τ k - ((q₁ - q₂ : ℤ) : ℝ) * (2 * Real.pi) = 0 := by
              rw [htau_j, htau_k, hab]; push_cast; ring
            rw [hzero, abs_zero] at hge
            linarith
          · have hcr_r₁ := hAw_cr r₁
            let c := mirrorConwayDiagram[r₁.val]'r₁.isLt
            rcases hr₁ with ⟨ha_u, _⟩ | ⟨ha_o, _⟩
            · rcases hr₂ with ⟨hb_u, _⟩ | ⟨hb_o, _⟩
              · exact absurd (ha_u.trans hb_u.symm) hab
              · rcases hcr_r₁.1 with hAw1 | hAw2
                · let qu : ℤ := Int.floor (τ (c.1 : ℤ) / (2 * Real.pi))
                  have hge := hAway_forall_q (τ j) (mod2pi (τ (c.1 : ℤ)))
                    hxI (hmod2pi_mem _) hAw1 (q₁ + qu)
                  have hzero : τ j - mod2pi (τ (c.1 : ℤ)) -
                      ((q₁ + qu : ℤ) : ℝ) * (2 * Real.pi) = 0 := by
                    dsimp only [mod2pi, qu]; rw [htau_j, ha_u]; push_cast; ring
                  rw [hzero, abs_zero] at hge; linarith
                · let qo : ℤ := Int.floor (τ (crossingOverIn c : ℤ) / (2 * Real.pi))
                  have hge := hAway_forall_q (τ k) (mod2pi (τ (crossingOverIn c : ℤ)))
                    hyI (hmod2pi_mem _) hAw2 (q₂ + qo)
                  have hzero : τ k - mod2pi (τ (crossingOverIn c : ℤ)) -
                      ((q₂ + qo : ℤ) : ℝ) * (2 * Real.pi) = 0 := by
                    dsimp only [mod2pi, qo]; rw [htau_k, hb_o]; push_cast; ring
                  rw [hzero, abs_zero] at hge; linarith
            · rcases hr₂ with ⟨hb_u, _⟩ | ⟨hb_o, _⟩
              · rcases hcr_r₁.2 with hAw1 | hAw2
                · let qo : ℤ := Int.floor (τ (crossingOverIn c : ℤ) / (2 * Real.pi))
                  have hge := hAway_forall_q (τ j) (mod2pi (τ (crossingOverIn c : ℤ)))
                    hxI (hmod2pi_mem _) hAw1 (q₁ + qo)
                  have hzero : τ j - mod2pi (τ (crossingOverIn c : ℤ)) -
                      ((q₁ + qo : ℤ) : ℝ) * (2 * Real.pi) = 0 := by
                    dsimp only [mod2pi, qo]; rw [htau_j, ha_o]; push_cast; ring
                  rw [hzero, abs_zero] at hge; linarith
                · let qu : ℤ := Int.floor (τ (c.1 : ℤ) / (2 * Real.pi))
                  have hge := hAway_forall_q (τ k) (mod2pi (τ (c.1 : ℤ)))
                    hyI (hmod2pi_mem _) hAw2 (q₂ + qu)
                  have hzero : τ k - mod2pi (τ (c.1 : ℤ)) -
                      ((q₂ + qu : ℤ) : ℝ) * (2 * Real.pi) = 0 := by
                    dsimp only [mod2pi, qu]; rw [htau_k, hb_u]; push_cast; ring
                  rw [hzero, abs_zero] at hge; linarith
              · exact absurd (ha_o.trans hb_o.symm) hab

    have hd_sep_ex : ∃ d_sep : ℝ, 0 < d_sep ∧ ∀ p ∈ S_away, d_sep ≤ ‖f p.1 - f p.2‖ := by
      by_cases hne : S_away.Nonempty
      · have hcont : ContinuousOn (fun p : ℝ × ℝ => ‖f p.1 - f p.2‖) S_away :=
          ((hf_smooth.continuous.comp continuous_fst).sub
           (hf_smooth.continuous.comp continuous_snd)).norm.continuousOn
        obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hS_comp.exists_isMinOn hne hcont
        refine ⟨‖f p₀.1 - f p₀.2‖, ?_, fun p hp => isMinOn_iff.mp hp₀_min p hp⟩
        exact norm_pos_iff.mpr (sub_ne_zero.mpr (hS_no_zero p₀ hp₀_mem))
      · refine ⟨1, zero_lt_one, ?_⟩
        intro p hp
        exact False.elim (hne ⟨p, hp⟩)
    obtain ⟨d_sep, hd_sep_pos, hd_sep_le⟩ := hd_sep_ex

    have hNotAway : ∀ x u : ℝ, ¬ Away2pi (mod2pi x) (mod2pi u) →
        ∃ q : ℤ, |x - (q : ℝ) * (2 * Real.pi) - u| < ρ₀ := by
      intro x u hnot
      dsimp only [Away2pi] at hnot
      push Not at hnot
      let qx : ℤ := Int.floor (x / (2 * Real.pi))
      let qu : ℤ := Int.floor (u / (2 * Real.pi))
      by_cases h1 : |mod2pi x - mod2pi u| < ρ₀
      · refine ⟨qx - qu, ?_⟩
        have heq : x - ((qx - qu : ℤ) : ℝ) * (2 * Real.pi) - u = mod2pi x - mod2pi u := by
          dsimp only [mod2pi, qx, qu]; push_cast; ring
        rwa [heq]
      · have h1_ge : ρ₀ ≤ |mod2pi x - mod2pi u| := le_of_not_gt h1
        by_cases h2 : |mod2pi x - mod2pi u - 2 * Real.pi| < ρ₀
        · refine ⟨qx - qu + 1, ?_⟩
          have heq : x - ((qx - qu + 1 : ℤ) : ℝ) * (2 * Real.pi) - u =
              mod2pi x - mod2pi u - 2 * Real.pi := by
            dsimp only [mod2pi, qx, qu]; push_cast; ring
          rwa [heq]
        · have h2_ge : ρ₀ ≤ |mod2pi x - mod2pi u - 2 * Real.pi| := le_of_not_gt h2
          have h3 : |mod2pi x - mod2pi u + 2 * Real.pi| < ρ₀ := hnot h1_ge h2_ge
          refine ⟨qx - qu - 1, ?_⟩
          have heq : x - ((qx - qu - 1 : ℤ) : ℝ) * (2 * Real.pi) - u =
              mod2pi x - mod2pi u + 2 * Real.pi := by
            dsimp only [mod2pi, qx, qu]; push_cast; ring
          rwa [heq]

    have hAwaySep : ∀ α β : ℝ, ‖f α - f β‖ < d_sep →
        (∃ q : ℤ, |α - β - (q : ℝ) * (2 * Real.pi)| < ρ₀) ∨
        (∃ r : Fin mirrorConwayDiagram.length, ∃ q₁ q₂ : ℤ,
          let c := mirrorConwayDiagram[r.val]'r.isLt
          (|α - (q₁ : ℝ) * (2 * Real.pi) - τ (c.1 : ℤ)| < ρ₀ ∧
           |β - (q₂ : ℝ) * (2 * Real.pi) - τ (crossingOverIn c : ℤ)| < ρ₀) ∨
          (|α - (q₁ : ℝ) * (2 * Real.pi) - τ (crossingOverIn c : ℤ)| < ρ₀ ∧
           |β - (q₂ : ℝ) * (2 * Real.pi) - τ (c.1 : ℤ)| < ρ₀)) := by
      intro α β hlt
      have hf_mod : f (mod2pi α) = f α ∧ f (mod2pi β) = f β := by
        constructor
        · have h := hPerGen f hf_per1 (mod2pi α) (Int.floor (α / (2 * Real.pi)))
          have hcan : mod2pi α + (Int.floor (α / (2 * Real.pi)) : ℝ) * (2 * Real.pi) = α := by
            dsimp only [mod2pi]; ring
          rw [hcan] at h
          exact h.symm
        · have h := hPerGen f hf_per1 (mod2pi β) (Int.floor (β / (2 * Real.pi)))
          have hcan : mod2pi β + (Int.floor (β / (2 * Real.pi)) : ℝ) * (2 * Real.pi) = β := by
            dsimp only [mod2pi]; ring
          rw [hcan] at h
          exact h.symm
      have hnot_mem : (mod2pi α, mod2pi β) ∉ S_away := by
        intro hmem
        have hge := hd_sep_le _ hmem
        rw [hf_mod.1, hf_mod.2] at hge
        linarith
      by_cases hdiag : Away2pi (mod2pi α) (mod2pi β)
      · right
        have hnot_inter : ¬ ∀ r : Fin mirrorConwayDiagram.length,
            let c := mirrorConwayDiagram[r.val]'r.isLt
            let u₀ := mod2pi (τ (c.1 : ℤ))
            let o₀ := mod2pi (τ (crossingOverIn c : ℤ))
            (Away2pi (mod2pi α) u₀ ∨ Away2pi (mod2pi β) o₀) ∧
            (Away2pi (mod2pi α) o₀ ∨ Away2pi (mod2pi β) u₀) := by
          intro hall
          apply hnot_mem
          refine ⟨⟨hmod2pi_mem α, hmod2pi_mem β⟩, hdiag, ?_⟩
          rw [Set.mem_iInter]
          exact hall
        push Not at hnot_inter
        obtain ⟨r, hr⟩ := hnot_inter
        let c := mirrorConwayDiagram[r.val]'r.isLt
        dsimp only at hr
        rw [not_and] at hr
        by_cases hbranch1 : Away2pi (mod2pi α) (mod2pi (τ (c.1 : ℤ))) ∨
                            Away2pi (mod2pi β) (mod2pi (τ (crossingOverIn c : ℤ)))
        · have hb2 := hr hbranch1
          push Not at hb2
          obtain ⟨q₁, hq₁⟩ := hNotAway α (τ (crossingOverIn c : ℤ)) hb2.1
          obtain ⟨q₂, hq₂⟩ := hNotAway β (τ (c.1 : ℤ)) hb2.2
          exact ⟨r, q₁, q₂, Or.inr ⟨hq₁, hq₂⟩⟩
        · push Not at hbranch1
          obtain ⟨q₁, hq₁⟩ := hNotAway α (τ (c.1 : ℤ)) hbranch1.1
          obtain ⟨q₂, hq₂⟩ := hNotAway β (τ (crossingOverIn c : ℤ)) hbranch1.2
          exact ⟨r, q₁, q₂, Or.inl ⟨hq₁, hq₂⟩⟩
      · left
        obtain ⟨q, hq⟩ := hNotAway α β hdiag
        exact ⟨q, by simpa [sub_right_comm] using hq⟩

    
    let fy : ℝ → ℝ := L_y ∘ K.curve
    have hfy_smooth : ContDiff ℝ (⊤ : ℕ∞) fy := L_y.contDiff.comp K.smooth
    have hdfy_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv fy) := hfy_smooth.deriv'
    have hfy_diff : Differentiable ℝ fy := hfy_smooth.differentiable (by decide)
    have hfy_eq : ∀ s : ℝ, fy s = (f s).2 := fun _ => rfl
    have hdfy_eq : ∀ s : ℝ, deriv fy s = (deriv f s).2 := by
      intro s
      let fx : ℝ → ℝ := inscribedProjR3 0 ∘ K.curve
      have hfx_diff : DifferentiableAt ℝ fx s :=
        ((inscribedProjR3 0).contDiff.comp K.smooth).differentiable (by decide) s
      have hprod : HasDerivAt f (deriv fx s, deriv fy s) s :=
        hfx_diff.hasDerivAt.prodMk (hfy_diff s).hasDerivAt
      rw [hprod.deriv]
    let I_arc : Set ℝ := Set.Icc (t_mid - δ_arc) (t_mid + δ_arc)
    have hI_arc_ne : I_arc.Nonempty := ⟨t_mid, by constructor <;> linarith⟩
    obtain ⟨t_max, ht_max_mem, ht_max⟩ := isCompact_Icc.exists_isMaxOn hI_arc_ne
      hdfy_smooth.continuous.continuousOn
    let vy_min : ℝ := -deriv fy t_max
    have hvy_pos : 0 < vy_min := by
      dsimp only [vy_min]
      rw [hdfy_eq t_max]
      linarith [(hSouth t_max ht_max_mem).1]
    have hSouthMVT : ∀ a b : ℝ, t_mid - δ_arc ≤ a → a ≤ b → b ≤ t_mid + δ_arc →
        (f b).2 - (f a).2 ≤ -vy_min * (b - a) := by
      intro a b ha hab hb
      rw [← hfy_eq b, ← hfy_eq a]
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope fy hlt
          hfy_smooth.continuous.continuousOn hfy_diff.differentiableOn
        have hc_in : c ∈ I_arc := ⟨by linarith [hc_mem.1], by linarith [hc_mem.2]⟩
        have hc_le : deriv fy c ≤ -vy_min := by
          dsimp only [vy_min]
          rw [neg_neg]
          exact isMaxOn_iff.mp ht_max c hc_in
        rw [hc_eq] at hc_le
        exact (div_le_iff₀ (sub_pos.mpr hlt)).mp hc_le

    exact ⟨v_min, M₁, M₂, M_z, Δτ_min, D_min, Δz_min, d_cross, c_inv, ρ₀, d_sep, vy_min,
      hv_min_pos, hM₁_ge1, hM₂_ge1, hMz_ge1, hΔτ_pos, hD_min_pos, hΔz_pos, hd_cross_pos,
      hc_inv_pos, hρ₀_pos, hd_sep_pos, hvy_pos, hΔτ_le, fun θ => ⟨hv_min_le θ, hM₁_le θ⟩,
      hf_lip, hdf_lip, hz_lip, hf_taylor, hCrossAll, hρ₀_v, hρ₀_c, hAwaySep, hSouthMVT⟩

  obtain ⟨v_min, M₁, M₂, M_z, Δτ_min, D_min, Δz_min, d_cross, c_inv, ρ₀, d_sep, vy_min,
    hv_min_pos, hM₁_ge1, hM₂_ge1, hMz_ge1, hΔτ_pos, hD_min_pos, hΔz_pos, hd_cross_pos,
    hc_inv_pos, hρ₀_pos, hd_sep_pos, hvy_pos, hΔτ_le, hvM₁,
    hf_lip, hdf_lip, hz_lip, hf_taylor, hCrossAll, hρ₀_v, hρ₀_c, hAwaySep, hSouthMVT⟩ :=
    hSmoothAll

  
  have hPLProps : ∀ (N : ℕ) (θ₀ : ℝ), 3 ≤ N →
      let V := shiftedInscribedVertices K θ₀ N
      let h_N := 2 * Real.pi / (N : ℝ)
      V.length = N ∧
      (∀ (r : ℕ) (hr : r % V.length < V.length),
        V[r % V.length]'hr = K.curve (θ₀ + (r : ℝ) * h_N)) ∧
      (∀ (t : ℝ) (q : ℤ), plCurve V (t + (q : ℝ) * (N : ℝ)) = plCurve V t) ∧
      (∀ (m : ℤ) (α : ℝ), 0 ≤ α → α ≤ 1 →
        plCurve V ((m : ℝ) + α) =
          (1 - α) • K.curve (θ₀ + (m : ℝ) * h_N) +
          α • K.curve (θ₀ + ((m + 1 : ℤ) : ℝ) * h_N)) ∧
      (∀ (m : ℤ) (u : ℝ), (m : ℝ) < u → u < (m : ℝ) + 1 →
        deriv (projXY ∘ plCurve V) u =
          f (θ₀ + ((m + 1 : ℤ) : ℝ) * h_N) - f (θ₀ + (m : ℝ) * h_N)) ∧
      (∀ u : ℝ, ‖projXY (plCurve V u) - f (θ₀ + u * h_N)‖ ≤ M₁ * h_N) ∧
      (∀ (A B : ℝ) (W : ℝ × ℝ) (ε : ℝ), 0 ≤ ε →
        (∀ m : ℤ, (m : ℝ) < B → A < (m : ℝ) + 1 →
          ‖(projXY (plCurve V ((m : ℝ) + 1)) - projXY (plCurve V (m : ℝ))) - W‖ ≤ ε) →
        ∀ s₁ s₂ : ℝ, A ≤ s₁ → s₁ ≤ B → A ≤ s₂ → s₂ ≤ B →
          ‖(projXY (plCurve V s₂) - projXY (plCurve V s₁)) - (s₂ - s₁) • W‖ ≤
            ε * |s₂ - s₁|) := by
    intro N θ₀ hN3 V h_N
    have hVlen : V.length = N := by simp [V, shiftedInscribedVertices]
    have hVne : V.length ≠ 0 := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    have hh_pos : 0 < h_N := div_pos (by positivity) hN_pos
    have hNh : (N : ℝ) * h_N = 2 * Real.pi := by dsimp only [h_N]; field_simp
    have hV_get : ∀ (r : ℕ) (hr : r % V.length < V.length),
        V[r % V.length]'hr = K.curve (θ₀ + (r : ℝ) * h_N) := by
      intro r hr
      let q_r : ℕ := r / N
      have hr_div : (r : ℝ) = ((r % N : ℕ) : ℝ) + (q_r : ℝ) * (N : ℝ) := by
        have h := (Nat.div_add_mod r N).symm
        calc (r : ℝ) = ((N * q_r + r % N : ℕ) : ℝ) := by dsimp only [q_r]; rw [← h]
          _ = ((r % N : ℕ) : ℝ) + (q_r : ℝ) * (N : ℝ) := by push_cast; ring
      have hget : V[r % V.length]'hr =
          K.curve (θ₀ + 2 * Real.pi * ((r % N : ℕ) : ℝ) / (N : ℝ)) := by
        simp [V, shiftedInscribedVertices]
      rw [hget]
      have harg : θ₀ + (r : ℝ) * h_N =
          (θ₀ + 2 * Real.pi * ((r % N : ℕ) : ℝ) / (N : ℝ)) +
          ((q_r : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hr_div, Int.cast_natCast]
        calc θ₀ + (((r % N : ℕ) : ℝ) + (q_r : ℝ) * (N : ℝ)) * h_N
            = (θ₀ + ((r % N : ℕ) : ℝ) * h_N) + (q_r : ℝ) * ((N : ℝ) * h_N) := by ring
          _ = (θ₀ + 2 * Real.pi * ((r % N : ℕ) : ℝ) / (N : ℝ)) +
              (q_r : ℝ) * (2 * Real.pi) := by
            rw [hNh]; dsimp only [h_N]; ring
      rw [harg, hPerGen K.curve K.periodic]
    have hPL_per : ∀ (t : ℝ) (q : ℤ), plCurve V (t + (q : ℝ) * (N : ℝ)) = plCurve V t := by
      intro t q
      have hV_ne_r : (V.length : ℝ) ≠ 0 := by rw [hVlen]; exact hN_ne
      have hdiv : (t + (q : ℝ) * (N : ℝ)) / (V.length : ℝ) =
          t / (V.length : ℝ) + (q : ℝ) := by
        rw [hVlen]; field_simp
      have hfl : Int.floor ((t + (q : ℝ) * (N : ℝ)) / (V.length : ℝ)) =
          Int.floor (t / (V.length : ℝ)) + q := by rw [hdiv, Int.floor_add_intCast]
      have hs_eq : (t + (q : ℝ) * (N : ℝ)) -
          (V.length : ℝ) * (Int.floor ((t + (q : ℝ) * (N : ℝ)) / (V.length : ℝ)) : ℝ) =
          t - (V.length : ℝ) * (Int.floor (t / (V.length : ℝ)) : ℝ) := by
        rw [hfl, hVlen]; push_cast; ring
      simp only [plCurve, hVne, ↓reduceDIte, hs_eq]
    have hPL_eval_lt : ∀ (m : ℤ) (α : ℝ), 0 ≤ α → α < 1 →
        plCurve V ((m : ℝ) + α) =
          (1 - α) • K.curve (θ₀ + (m : ℝ) * h_N) +
          α • K.curve (θ₀ + ((m + 1 : ℤ) : ℝ) * h_N) := by
      intro m α hα0 hα1
      let r₀ : ℕ := (m % (N : ℤ)).toNat
      let q : ℤ := m / (N : ℤ)
      have hr₀_nonneg : 0 ≤ m % (N : ℤ) := Int.emod_nonneg m (by omega : (N : ℤ) ≠ 0)
      have hr₀_int : (r₀ : ℤ) = m % (N : ℤ) := Int.toNat_of_nonneg hr₀_nonneg
      have hr₀_lt : r₀ < N := by
        have h2 := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < (N : ℤ))
        omega
      have hm_eq : m = (r₀ : ℤ) + q * (N : ℤ) := by
        have hdiv := Int.mul_ediv_add_emod m (N : ℤ)
        have hcomm : (N : ℤ) * q = q * (N : ℤ) := mul_comm _ _
        dsimp only [q] at hcomm ⊢
        linarith
      have hshift : (m : ℝ) + α = ((r₀ : ℝ) + α) + (q : ℝ) * (N : ℝ) := by
        have hmR : (m : ℝ) = (r₀ : ℝ) + (q : ℝ) * (N : ℝ) := by exact_mod_cast hm_eq
        linarith
      rw [hshift, hPL_per]
      have hr₀_lo : 0 ≤ (r₀ : ℝ) + α := by positivity
      have hr₀_hi : (r₀ : ℝ) + α < (N : ℝ) := by
        have : (r₀ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hr₀_lt
        linarith
      have hfl0 : Int.floor (((r₀ : ℝ) + α) / (V.length : ℝ)) = 0 := by
        rw [hVlen, Int.floor_eq_iff]; norm_num
        exact ⟨div_nonneg hr₀_lo (le_of_lt hN_pos), (div_lt_one hN_pos).mpr hr₀_hi⟩
      have hfl_r₀ : Int.floor ((r₀ : ℝ) + α) = (r₀ : ℤ) := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      have hs_r₀ : ((r₀ : ℝ) + α) - (V.length : ℝ) *
          (Int.floor (((r₀ : ℝ) + α) / (V.length : ℝ)) : ℝ) = (r₀ : ℝ) + α := by
        rw [hfl0]; ring
      have hk_r₀ : (Int.floor (((r₀ : ℝ) + α) - (V.length : ℝ) *
          (Int.floor (((r₀ : ℝ) + α) / (V.length : ℝ)) : ℝ))).toNat = r₀ := by
        rw [hs_r₀, hfl_r₀, Int.toNat_natCast]
      simp only [plCurve, hVne, ↓reduceDIte, hk_r₀, hV_get]
      rw [hs_r₀, add_sub_cancel_left]
      have hc0 : K.curve (θ₀ + (m : ℝ) * h_N) = K.curve (θ₀ + (r₀ : ℝ) * h_N) := by
        have hmR : (m : ℝ) = (r₀ : ℝ) + (q : ℝ) * (N : ℝ) := by exact_mod_cast hm_eq
        have harg : θ₀ + (m : ℝ) * h_N =
            (θ₀ + (r₀ : ℝ) * h_N) + (q : ℝ) * (2 * Real.pi) := by
          rw [hmR]; calc θ₀ + ((r₀ : ℝ) + (q : ℝ) * (N : ℝ)) * h_N
              = (θ₀ + (r₀ : ℝ) * h_N) + (q : ℝ) * ((N : ℝ) * h_N) := by ring
            _ = (θ₀ + (r₀ : ℝ) * h_N) + (q : ℝ) * (2 * Real.pi) := by rw [hNh]
        rw [harg, hPerGen K.curve K.periodic]
      have hc1 : K.curve (θ₀ + ((m + 1 : ℤ) : ℝ) * h_N) =
          K.curve (θ₀ + ((r₀ + 1 : ℕ) : ℝ) * h_N) := by
        have hmR : ((m + 1 : ℤ) : ℝ) = ((r₀ + 1 : ℕ) : ℝ) + (q : ℝ) * (N : ℝ) := by
          have : m + 1 = ((r₀ + 1 : ℕ) : ℤ) + q * (N : ℤ) := by omega
          exact_mod_cast this
        have harg : θ₀ + ((m + 1 : ℤ) : ℝ) * h_N =
            (θ₀ + ((r₀ + 1 : ℕ) : ℝ) * h_N) + (q : ℝ) * (2 * Real.pi) := by
          rw [hmR]; calc θ₀ + (((r₀ + 1 : ℕ) : ℝ) + (q : ℝ) * (N : ℝ)) * h_N
              = (θ₀ + ((r₀ + 1 : ℕ) : ℝ) * h_N) + (q : ℝ) * ((N : ℝ) * h_N) := by ring
            _ = (θ₀ + ((r₀ + 1 : ℕ) : ℝ) * h_N) + (q : ℝ) * (2 * Real.pi) := by rw [hNh]
        rw [harg, hPerGen K.curve K.periodic]
      rw [← hc0, ← hc1]
    have hPL_eval : ∀ (m : ℤ) (α : ℝ), 0 ≤ α → α ≤ 1 →
        plCurve V ((m : ℝ) + α) =
          (1 - α) • K.curve (θ₀ + (m : ℝ) * h_N) +
          α • K.curve (θ₀ + ((m + 1 : ℤ) : ℝ) * h_N) := by
      intro m α hα0 hα1
      rcases lt_or_eq_of_le hα1 with hlt | rfl
      · exact hPL_eval_lt m α hα0 hlt
      · have hstep := hPL_eval_lt (m + 1) 0 le_rfl zero_lt_one
        have heq : ((m + 1 : ℤ) : ℝ) + 0 = (m : ℝ) + 1 := by push_cast; ring
        rw [heq] at hstep
        simpa using hstep
    have hprojXY_lin : ∀ (α : ℝ) (p q : R3),
        projXY ((1 - α) • p + α • q) = (1 - α) • projXY p + α • projXY q := by
      intro α p q
      ext <;> simp [projXY]
    have hPL_deriv : ∀ (m : ℤ) (u : ℝ), (m : ℝ) < u → u < (m : ℝ) + 1 →
        deriv (projXY ∘ plCurve V) u =
          f (θ₀ + ((m + 1 : ℤ) : ℝ) * h_N) - f (θ₀ + (m : ℝ) * h_N) := by
      intro m u hu0 hu1
      let A : ℝ × ℝ := f (θ₀ + (m : ℝ) * h_N)
      let B : ℝ × ℝ := f (θ₀ + ((m + 1 : ℤ) : ℝ) * h_N)
      let g : ℝ → ℝ × ℝ := fun x => (A.1 + (x - (m : ℝ)) * (B.1 - A.1),
                                     A.2 + (x - (m : ℝ)) * (B.2 - A.2))
      have hev : (projXY ∘ plCurve V) =ᶠ[nhds u] g := by
        filter_upwards [Ioo_mem_nhds hu0 hu1] with x hx
        have hx_eq : x = (m : ℝ) + (x - (m : ℝ)) := by ring
        conv_lhs => rw [Function.comp_apply, hx_eq]
        rw [hPL_eval m (x - (m : ℝ)) (by linarith [hx.1]) (by linarith [hx.2]), hprojXY_lin]
        dsimp only [A, B, f, g, Function.comp_apply]
        ext <;> simp <;> ring
      have hg_deriv : HasDerivAt g (B - A) u := by
        have h1 : HasDerivAt (fun x : ℝ => A.1 + (x - (m : ℝ)) * (B.1 - A.1)) (B.1 - A.1) u := by
          simpa using (((hasDerivAt_id u).sub_const (m : ℝ)).mul_const (B.1 - A.1)).const_add A.1
        have h2 : HasDerivAt (fun x : ℝ => A.2 + (x - (m : ℝ)) * (B.2 - A.2)) (B.2 - A.2) u := by
          simpa using (((hasDerivAt_id u).sub_const (m : ℝ)).mul_const (B.2 - A.2)).const_add A.2
        exact h1.prodMk h2
      rw [hev.deriv_eq, hg_deriv.deriv]
    have hPL_approx : ∀ u : ℝ, ‖projXY (plCurve V u) - f (θ₀ + u * h_N)‖ ≤ M₁ * h_N := by
      intro u
      let m : ℤ := Int.floor u
      let α : ℝ := u - (m : ℝ)
      have hα0 : 0 ≤ α := sub_nonneg.mpr (Int.floor_le u)
      have hα1 : α ≤ 1 := by linarith [Int.lt_floor_add_one u]
      have hu_eq : u = (m : ℝ) + α := by dsimp only [α]; ring
      conv_lhs => rw [hu_eq]
      rw [hPL_eval m α hα0 hα1, hprojXY_lin]
      let A : ℝ × ℝ := f (θ₀ + (m : ℝ) * h_N)
      let B : ℝ × ℝ := f (θ₀ + ((m + 1 : ℤ) : ℝ) * h_N)
      let P : ℝ × ℝ := f (θ₀ + ((m : ℝ) + α) * h_N)
      have hcomb : ((1 - α) • A + α • B) - P = (1 - α) • (A - P) + α • (B - P) := by
        ext <;> simp <;> ring
      have hA_P : ‖A - P‖ ≤ M₁ * h_N := by
        have h1 := hf_lip (θ₀ + ((m : ℝ) + α) * h_N) (θ₀ + (m : ℝ) * h_N)
        have habs : |(θ₀ + (m : ℝ) * h_N) - (θ₀ + ((m : ℝ) + α) * h_N)| ≤ h_N := by
          have : (θ₀ + (m : ℝ) * h_N) - (θ₀ + ((m : ℝ) + α) * h_N) = -(α * h_N) := by ring
          rw [this, abs_neg, abs_of_nonneg (mul_nonneg hα0 (le_of_lt hh_pos))]
          exact mul_le_of_le_one_left (le_of_lt hh_pos) hα1
        exact h1.trans (mul_le_mul_of_nonneg_left habs (by linarith))
      have hB_P : ‖B - P‖ ≤ M₁ * h_N := by
        have h1 := hf_lip (θ₀ + ((m : ℝ) + α) * h_N) (θ₀ + ((m + 1 : ℤ) : ℝ) * h_N)
        have habs : |(θ₀ + ((m + 1 : ℤ) : ℝ) * h_N) - (θ₀ + ((m : ℝ) + α) * h_N)| ≤ h_N := by
          have : (θ₀ + ((m + 1 : ℤ) : ℝ) * h_N) - (θ₀ + ((m : ℝ) + α) * h_N) =
              (1 - α) * h_N := by push_cast; ring
          rw [this, abs_of_nonneg (mul_nonneg (by linarith) (le_of_lt hh_pos))]
          exact mul_le_of_le_one_left (le_of_lt hh_pos) (by linarith)
        exact h1.trans (mul_le_mul_of_nonneg_left habs (by linarith))
      change ‖((1 - α) • A + α • B) - P‖ ≤ M₁ * h_N
      rw [hcomb]
      calc ‖(1 - α) • (A - P) + α • (B - P)‖
          ≤ ‖(1 - α) • (A - P)‖ + ‖α • (B - P)‖ := norm_add_le _ _
        _ = (1 - α) * ‖A - P‖ + α * ‖B - P‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hα0]
        _ ≤ (1 - α) * (M₁ * h_N) + α * (M₁ * h_N) := add_le_add
          (mul_le_mul_of_nonneg_left hA_P (by linarith))
          (mul_le_mul_of_nonneg_left hB_P hα0)
        _ = M₁ * h_N := by ring
    have hPL_unit_diff : ∀ (m : ℤ) (a b : ℝ),
        (m : ℝ) ≤ a → a ≤ (m : ℝ) + 1 → (m : ℝ) ≤ b → b ≤ (m : ℝ) + 1 →
        projXY (plCurve V b) - projXY (plCurve V a) =
          (b - a) • (projXY (plCurve V ((m : ℝ) + 1)) - projXY (plCurve V (m : ℝ))) := by
      intro m a b ha0 ha1 hb0 hb1
      have ha_eq : a = (m : ℝ) + (a - (m : ℝ)) := by ring
      have hb_eq : b = (m : ℝ) + (b - (m : ℝ)) := by ring
      have hm0_eq : (m : ℝ) = (m : ℝ) + 0 := by ring
      conv_lhs => rw [hb_eq, ha_eq]
      rw [hPL_eval m (b - (m : ℝ)) (by linarith) (by linarith),
          hPL_eval m (a - (m : ℝ)) (by linarith) (by linarith),
          hPL_eval m 1 zero_le_one le_rfl]
      conv_rhs => rw [hm0_eq, hPL_eval m 0 le_rfl zero_le_one]
      simp only [hprojXY_lin]
      ext <;> simp <;> ring
    have hPL_slope_ord : ∀ (A B : ℝ) (W : ℝ × ℝ) (ε : ℝ), 0 ≤ ε →
        (∀ m : ℤ, (m : ℝ) < B → A < (m : ℝ) + 1 →
          ‖(projXY (plCurve V ((m : ℝ) + 1)) - projXY (plCurve V (m : ℝ))) - W‖ ≤ ε) →
        ∀ (n : ℕ) (s₁ s₂ : ℝ),
          A ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ B → (Int.floor s₂ - Int.floor s₁).toNat ≤ n →
          ‖(projXY (plCurve V s₂) - projXY (plCurve V s₁)) - (s₂ - s₁) • W‖ ≤
            ε * (s₂ - s₁) := by
      intro A B W ε hε hEdge n
      induction n with
      | zero =>
        intro s₁ s₂ hAs₁ hs₁₂ hs₂B hcnt
        rcases eq_or_lt_of_le hs₁₂ with rfl | hlt
        · simp
        · let m₁ : ℤ := Int.floor s₁
          have hm₁_le : Int.floor s₁ ≤ Int.floor s₂ := Int.floor_mono hs₁₂
          have hm₁_eq : Int.floor s₂ = m₁ := by omega
          have hs₁_lo : (m₁ : ℝ) ≤ s₁ := Int.floor_le s₁
          have hs₂_hi : s₂ ≤ (m₁ : ℝ) + 1 := by
            have := Int.lt_floor_add_one s₂
            rw [hm₁_eq] at this
            linarith
          have hs₁_hi : s₁ ≤ (m₁ : ℝ) + 1 := hs₁₂.trans hs₂_hi
          have hs₂_lo : (m₁ : ℝ) ≤ s₂ := hs₁_lo.trans hs₁₂
          rw [hPL_unit_diff m₁ s₁ s₂ hs₁_lo hs₁_hi hs₂_lo hs₂_hi]
          have hsmul : (s₂ - s₁) • (projXY (plCurve V ((m₁ : ℝ) + 1)) - projXY (plCurve V (m₁ : ℝ))) -
              (s₂ - s₁) • W =
              (s₂ - s₁) • ((projXY (plCurve V ((m₁ : ℝ) + 1)) - projXY (plCurve V (m₁ : ℝ))) - W) :=
            (smul_sub _ _ _).symm
          rw [hsmul, norm_smul, Real.norm_of_nonneg (by linarith), mul_comm]
          exact mul_le_mul_of_nonneg_right
            (hEdge m₁ (by linarith) (by linarith [Int.lt_floor_add_one s₁])) (by linarith)
      | succ n ih =>
        intro s₁ s₂ hAs₁ hs₁₂ hs₂B hcnt
        rcases eq_or_lt_of_le hs₁₂ with rfl | hlt
        · simp
        · let m₁ : ℤ := Int.floor s₁
          by_cases hs₂_unit : s₂ ≤ (m₁ : ℝ) + 1
          · have hs₁_lo : (m₁ : ℝ) ≤ s₁ := Int.floor_le s₁
            have hs₁_hi : s₁ ≤ (m₁ : ℝ) + 1 := hs₁₂.trans hs₂_unit
            have hs₂_lo : (m₁ : ℝ) ≤ s₂ := hs₁_lo.trans hs₁₂
            rw [hPL_unit_diff m₁ s₁ s₂ hs₁_lo hs₁_hi hs₂_lo hs₂_unit]
            have hsmul : (s₂ - s₁) • (projXY (plCurve V ((m₁ : ℝ) + 1)) - projXY (plCurve V (m₁ : ℝ))) -
                (s₂ - s₁) • W =
                (s₂ - s₁) • ((projXY (plCurve V ((m₁ : ℝ) + 1)) - projXY (plCurve V (m₁ : ℝ))) - W) :=
              (smul_sub _ _ _).symm
            rw [hsmul, norm_smul, Real.norm_of_nonneg (by linarith), mul_comm]
            exact mul_le_mul_of_nonneg_right
              (hEdge m₁ (by linarith) (by linarith [Int.lt_floor_add_one s₁])) (by linarith)
          · push Not at hs₂_unit
            let u : ℝ := ((m₁ + 1 : ℤ) : ℝ)
            have hu_eq : u = (m₁ : ℝ) + 1 := by dsimp only [u]; push_cast; rfl
            have hs₁_u : s₁ < u := by rw [hu_eq]; exact Int.lt_floor_add_one s₁
            have hu_s₂ : u < s₂ := by rw [hu_eq]; exact hs₂_unit
            have hfl_u : Int.floor u = m₁ + 1 := Int.floor_intCast (m₁ + 1)
            have hfl_u_le : m₁ + 1 ≤ Int.floor s₂ := by
              rw [← hfl_u]; exact Int.floor_mono (le_of_lt hu_s₂)
            have hcnt_u : (Int.floor s₂ - Int.floor u).toNat ≤ n := by
              rw [hfl_u]; omega
            have h1 : ‖(projXY (plCurve V u) - projXY (plCurve V s₁)) - (u - s₁) • W‖ ≤
                ε * (u - s₁) := by
              rw [hu_eq, hPL_unit_diff m₁ s₁ ((m₁ : ℝ) + 1)
                (Int.floor_le s₁) (by linarith) (by linarith [Int.floor_le s₁]) le_rfl]
              have hsmul : ((m₁ : ℝ) + 1 - s₁) •
                  (projXY (plCurve V ((m₁ : ℝ) + 1)) - projXY (plCurve V (m₁ : ℝ))) -
                  ((m₁ : ℝ) + 1 - s₁) • W =
                  ((m₁ : ℝ) + 1 - s₁) •
                  ((projXY (plCurve V ((m₁ : ℝ) + 1)) - projXY (plCurve V (m₁ : ℝ))) - W) :=
                (smul_sub _ _ _).symm
              rw [hsmul, norm_smul, Real.norm_of_nonneg (by linarith), mul_comm]
              exact mul_le_mul_of_nonneg_right
                (hEdge m₁ (by linarith) (by linarith)) (by linarith)
            have h2 := ih u s₂ (by linarith) (le_of_lt hu_s₂) hs₂B hcnt_u
            have hsplit : (projXY (plCurve V s₂) - projXY (plCurve V s₁)) - (s₂ - s₁) • W =
                ((projXY (plCurve V u) - projXY (plCurve V s₁)) - (u - s₁) • W) +
                ((projXY (plCurve V s₂) - projXY (plCurve V u)) - (s₂ - u) • W) := by
              ext <;> simp <;> ring
            rw [hsplit]
            calc ‖((projXY (plCurve V u) - projXY (plCurve V s₁)) - (u - s₁) • W) +
                  ((projXY (plCurve V s₂) - projXY (plCurve V u)) - (s₂ - u) • W)‖
                ≤ ‖(projXY (plCurve V u) - projXY (plCurve V s₁)) - (u - s₁) • W‖ +
                  ‖(projXY (plCurve V s₂) - projXY (plCurve V u)) - (s₂ - u) • W‖ := norm_add_le _ _
              _ ≤ ε * (u - s₁) + ε * (s₂ - u) := add_le_add h1 h2
              _ = ε * (s₂ - s₁) := by ring
    have hPL_slope : ∀ (A B : ℝ) (W : ℝ × ℝ) (ε : ℝ), 0 ≤ ε →
        (∀ m : ℤ, (m : ℝ) < B → A < (m : ℝ) + 1 →
          ‖(projXY (plCurve V ((m : ℝ) + 1)) - projXY (plCurve V (m : ℝ))) - W‖ ≤ ε) →
        ∀ s₁ s₂ : ℝ, A ≤ s₁ → s₁ ≤ B → A ≤ s₂ → s₂ ≤ B →
          ‖(projXY (plCurve V s₂) - projXY (plCurve V s₁)) - (s₂ - s₁) • W‖ ≤
            ε * |s₂ - s₁| := by
      intro A B W ε hε hEdge s₁ s₂ hAs₁ hs₁B hAs₂ hs₂B
      rcases le_total s₁ s₂ with hs₁₂ | hs₂₁
      · rw [abs_of_nonneg (by linarith)]
        exact hPL_slope_ord A B W ε hε hEdge (Int.floor s₂ - Int.floor s₁).toNat
          s₁ s₂ hAs₁ hs₁₂ hs₂B le_rfl
      · have hneg : (projXY (plCurve V s₂) - projXY (plCurve V s₁)) - (s₂ - s₁) • W =
            -((projXY (plCurve V s₁) - projXY (plCurve V s₂)) - (s₁ - s₂) • W) := by
          ext <;> simp <;> ring
        rw [hneg, norm_neg, abs_of_nonpos (by linarith), show -(s₂ - s₁) = s₁ - s₂ by ring]
        exact hPL_slope_ord A B W ε hε hEdge (Int.floor s₁ - Int.floor s₂).toNat
          s₂ s₁ hAs₂ hs₂₁ hs₁B le_rfl
    exact ⟨hVlen, hV_get, hPL_per, hPL_eval, hPL_deriv, hPL_approx, hPL_slope⟩

  
  
  have hN_ex : ∃ N : ℕ,
      N_min ≤ N ∧ 100 ≤ N ∧
      let h_N := 2 * Real.pi / (N : ℝ)
      0 < h_N ∧
      10 * h_N ≤ Δτ_min ∧
      16 * M₂ * h_N ≤ v_min ∧
      24 * M₂ * h_N ≤ c_inv ∧
      3 * M₂ * h_N ≤ M₁ ∧
      1600 * M₁ * M₂ * h_N < D_min ∧
      4 * M_z * h_N ≤ Δz_min ∧
      4 * M₁ * h_N ≤ d_cross ∧
      4 * M₁ * h_N ≤ d_sep ∧
      4 * h_N ≤ δ_arc ∧
      4 * M₁ * h_N ≤ η_strip ∧
      4 * M₁ * h_N ≤ r_loc := by
    have hM₁_pos : 0 < M₁ := by linarith
    have hM₂_pos : 0 < M₂ := by linarith
    have hMz_pos : 0 < M_z := by linarith
    let R₁ : ℝ := 2 * Real.pi * (10 / Δτ_min)
    let R₂ : ℝ := 2 * Real.pi * (16 * M₂ / v_min)
    let R₃ : ℝ := 2 * Real.pi * (24 * M₂ / c_inv)
    let R₄ : ℝ := 2 * Real.pi * (3 * M₂ / M₁)
    let R₅ : ℝ := 2 * Real.pi * (1600 * M₁ * M₂ / D_min)
    let R₆ : ℝ := 2 * Real.pi * (4 * M_z / Δz_min)
    let R₇ : ℝ := 2 * Real.pi * (4 * M₁ / d_cross)
    let R₈ : ℝ := 2 * Real.pi * (4 * M₁ / d_sep)
    let R₉ : ℝ := 2 * Real.pi * (4 / δ_arc)
    let R₁₀ : ℝ := 2 * Real.pi * (4 * M₁ / η_strip)
    let R₁₁ : ℝ := 2 * Real.pi * (4 * M₁ / r_loc)
    have hR₁ : 0 < R₁ := by positivity
    have hR₂ : 0 < R₂ := by positivity
    have hR₃ : 0 < R₃ := by positivity
    have hR₄ : 0 < R₄ := by positivity
    have hR₅ : 0 < R₅ := by positivity
    have hR₆ : 0 < R₆ := by positivity
    have hR₇ : 0 < R₇ := by positivity
    have hR₈ : 0 < R₈ := by positivity
    have hR₉ : 0 < R₉ := by positivity
    have hR₁₀ : 0 < R₁₀ := by positivity
    have hR₁₁ : 0 < R₁₁ := by positivity
    let R_sum : ℝ := R₁ + R₂ + R₃ + R₄ + R₅ + R₆ + R₇ + R₈ + R₉ + R₁₀ + R₁₁
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt R_sum
    let N : ℕ := max (max N_min 100) N₀
    have hN_min : N_min ≤ N := (le_max_left _ _).trans (le_max_left _ _)
    have hN_100 : 100 ≤ N := (le_max_right _ _).trans (le_max_left _ _)
    have hN₀_le : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    have hR_lt_N : R_sum < (N : ℝ) := hN₀.trans_le hN₀_le
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    let h_N : ℝ := 2 * Real.pi / (N : ℝ)
    have hh_pos : 0 < h_N := div_pos (by positivity) hN_pos
    have h_bound : ∀ (C B : ℝ), 0 < B → 2 * Real.pi * (C / B) < (N : ℝ) → C * h_N < B := by
      intro C B hB hlt
      have h1 : C * (2 * Real.pi) / B < (N : ℝ) := by
        convert hlt using 1; ring
      have h2 : C * (2 * Real.pi) < B * (N : ℝ) := by
        have := (div_lt_iff₀ hB).mp h1; linarith
      have hrw : C * h_N = C * (2 * Real.pi) / (N : ℝ) := by dsimp only [h_N]; ring
      rw [hrw]
      exact (div_lt_iff₀ hN_pos).mpr h2
    refine ⟨N, hN_min, hN_100, hh_pos,
      le_of_lt (h_bound 10 Δτ_min hΔτ_pos (by linarith)),
      le_of_lt (h_bound (16 * M₂) v_min hv_min_pos (by linarith)),
      le_of_lt (h_bound (24 * M₂) c_inv hc_inv_pos (by linarith)),
      le_of_lt (h_bound (3 * M₂) M₁ hM₁_pos (by linarith)),
      h_bound (1600 * M₁ * M₂) D_min hD_min_pos (by linarith),
      le_of_lt (h_bound (4 * M_z) Δz_min hΔz_pos (by linarith)),
      le_of_lt (h_bound (4 * M₁) d_cross hd_cross_pos (by linarith)),
      le_of_lt (h_bound (4 * M₁) d_sep hd_sep_pos (by linarith)),
      le_of_lt (h_bound 4 δ_arc hδ_pos (by linarith)),
      le_of_lt (h_bound (4 * M₁) η_strip hη_pos (by linarith)),
      le_of_lt (h_bound (4 * M₁) r_loc hr_pos (by linarith))⟩

  obtain ⟨N, hN_min, hN_100, hh_pos, hB_tau, hB_vmin, hB_cinv, hB_M1, hB_Dmin,
    hB_dz, hB_dcross, hB_dsep, hB_darc, hB_eta, hB_rloc⟩ := hN_ex
  let h_N : ℝ := 2 * Real.pi / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hNh : (N : ℝ) * h_N = 2 * Real.pi := by dsimp only [h_N]; field_simp

  obtain ⟨θ₀, _, _, hAvoidTau, hAvoidMid⟩ := hPigeonhole τ hTauPer N (by omega)
  let V : List R3 := shiftedInscribedVertices K θ₀ N
  obtain ⟨hVlen, hV_get, hPL_per, hPL_eval, hPL_deriv, hPL_approx, hPL_slope⟩ :=
    hPLProps N θ₀ (by omega)

  let m_ray : ℤ := Int.floor ((t_mid - θ₀) / h_N)
  let q_sh : ℤ := max 0 (-m_ray)
  have h_mray_nonneg : 0 ≤ m_ray + q_sh * (N : ℤ) := by
    have hq0 : 0 ≤ q_sh := le_max_left 0 (-m_ray)
    have hqm : -m_ray ≤ q_sh := le_max_right 0 (-m_ray)
    have hN1 : (1 : ℤ) ≤ (N : ℤ) := by omega
    have hmul : q_sh * 1 ≤ q_sh * (N : ℤ) := Int.mul_le_mul_of_nonneg_left hN1 hq0
    omega
  let k_ray : ℕ := (m_ray + q_sh * (N : ℤ)).toNat
  have hk_ray_int : (k_ray : ℤ) = m_ray + q_sh * (N : ℤ) := Int.toNat_of_nonneg h_mray_nonneg
  have hk_ray_real : (k_ray : ℝ) = (m_ray : ℝ) + (q_sh : ℝ) * (N : ℝ) := by
    exact_mod_cast hk_ray_int

  let m_arc : ℕ → ℤ := fun a => Int.floor ((τ (a : ℤ) - θ₀) / h_N)
  let A_arc : ℕ → ℝ × ℝ := fun a => f (θ₀ + (m_arc a : ℝ) * h_N)
  let B_arc : ℕ → ℝ × ℝ := fun a => f (θ₀ + ((m_arc a + 1 : ℤ) : ℝ) * h_N)
  let d_arc : ℕ → ℝ × ℝ := fun a => B_arc a - A_arc a
  let α_arc : ℕ → ℝ := fun a =>
    let b := mirrorCrossingMate a
    (((A_arc b).1 - (A_arc a).1) * (d_arc b).2 - ((A_arc b).2 - (A_arc a).2) * (d_arc b).1) /
      ((d_arc a).1 * (d_arc b).2 - (d_arc a).2 * (d_arc b).1)
  let τ_P : ℤ → ℝ := fun k =>
    let a : ℕ := ((k - 1) % 22).toNat + 1
    let q : ℤ := (k - 1) / 22
    (m_arc a : ℝ) + α_arc a + (((q + q_sh) * (N : ℤ) : ℤ) : ℝ)

  
  have hArcLocal :
      (∀ a ∈ Finset.Icc 1 22, 0 < α_arc a ∧ α_arc a < 1) ∧
      (∀ r : Fin mirrorConwayDiagram.length,
        let c := mirrorConwayDiagram[r.val]'r.isLt
        let u := τ_P (c.1 : ℤ)
        let o := τ_P (crossingOverIn c : ℤ)
        let vo := deriv (projXY ∘ plCurve V) o
        let vu := deriv (projXY ∘ plCurve V) u
        let det := vo.1 * vu.2 - vo.2 * vu.1
        projXY (plCurve V u) = projXY (plCurve V o) ∧
        projZ (plCurve V u) < projZ (plCurve V o) ∧
        (∀ r' : Fin mirrorConwayDiagram.length, r' ≠ r →
          projXY (plCurve V u) ≠
            projXY (plCurve V (τ_P ((mirrorConwayDiagram[r'.val]'r'.isLt).1 : ℤ)))) ∧
        (if crossingIsPos c then 0 < det else det < 0)) := by
    have hprojXY_lin : ∀ (α : ℝ) (p q : R3),
        projXY ((1 - α) • p + α • q) = (1 - α) • projXY p + α • projXY q := by
      intro α p q; ext <;> simp [projXY]
    have hprojZ_lin : ∀ (α : ℝ) (p q : R3),
        projZ ((1 - α) • p + α • q) = (1 - α) * projZ p + α * projZ q := by
      intro α p q; simp [projZ]
    have hChordEst : ∀ a : ℕ,
        let α₀ := (τ (a : ℤ) - θ₀) / h_N - (m_arc a : ℝ)
        let W := (1 / h_N) • d_arc a
        let v := deriv f (τ (a : ℤ))
        1 / 48 ≤ α₀ ∧ α₀ ≤ 47 / 48 ∧
        ‖W - v‖ ≤ 2 * M₂ * h_N ∧
        ‖W‖ ≤ 2 * M₁ ∧
        ‖d_arc a‖ ≤ 2 * M₁ * h_N ∧
        ‖(A_arc a + α₀ • d_arc a) - f (τ (a : ℤ))‖ ≤ M₂ * h_N ^ 2 := by
      intro a α₀ W v
      have hm_le : (m_arc a : ℝ) ≤ (τ (a : ℤ) - θ₀) / h_N := Int.floor_le _
      have hm_lt : (τ (a : ℤ) - θ₀) / h_N < (m_arc a : ℝ) + 1 := Int.lt_floor_add_one _
      have hα₀_0 : 0 ≤ α₀ := by dsimp only [α₀]; linarith
      have hα₀_1 : α₀ ≤ 1 := by dsimp only [α₀]; linarith
      have hα₀_lo : 1 / 48 ≤ α₀ := by
        have hav := hAvoidTau (a : ℤ) (m_arc a)
        have hdiff : θ₀ + (m_arc a : ℝ) * h_N - τ (a : ℤ) = -(α₀ * h_N) := by
          dsimp only [α₀, h_N] at *; field_simp; ring
        rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg hα₀_0 (le_of_lt hh_pos))] at hav
        have h1 : (1 / 48 : ℝ) * h_N ≤ α₀ * h_N := by linarith
        exact le_of_mul_le_mul_right h1 hh_pos
      have hα₀_hi : α₀ ≤ 47 / 48 := by
        have hav := hAvoidTau (a : ℤ) (m_arc a + 1)
        have hdiff : θ₀ + ((m_arc a + 1 : ℤ) : ℝ) * h_N - τ (a : ℤ) = (1 - α₀) * h_N := by
          dsimp only [α₀, h_N] at *; push_cast; field_simp; ring
        rw [hdiff, abs_of_nonneg (mul_nonneg (by linarith) (le_of_lt hh_pos))] at hav
        have h1 : (1 / 48 : ℝ) * h_N ≤ (1 - α₀) * h_N := by linarith
        have h2 : 1 / 48 ≤ 1 - α₀ := le_of_mul_le_mul_right h1 hh_pos
        linarith
      let θ₁ : ℝ := θ₀ + (m_arc a : ℝ) * h_N
      have hB_eq : B_arc a = f (θ₁ + h_N) := by
        dsimp only [B_arc, θ₁]; congr 1; push_cast; ring
      have htay1 : ‖d_arc a - h_N • deriv f θ₁‖ ≤ M₂ * h_N ^ 2 := by
        dsimp only [d_arc, A_arc]; rw [hB_eq]; exact hf_taylor θ₁ h_N
      have hW_sub1 : W - deriv f θ₁ = (1 / h_N) • (d_arc a - h_N • deriv f θ₁) := by
        conv_rhs => rw [smul_sub, smul_smul, one_div_mul_cancel (ne_of_gt hh_pos), one_smul]
      have hW_d1 : ‖W - deriv f θ₁‖ ≤ M₂ * h_N := by
        rw [hW_sub1, norm_smul, Real.norm_of_nonneg (by positivity)]
        calc (1 / h_N) * ‖d_arc a - h_N • deriv f θ₁‖
            ≤ (1 / h_N) * (M₂ * h_N ^ 2) := mul_le_mul_of_nonneg_left htay1 (by positivity)
          _ = M₂ * h_N := by field_simp
      have hθ₁_dist : |τ (a : ℤ) - θ₁| ≤ h_N := by
        have heq : τ (a : ℤ) - θ₁ = α₀ * h_N := by
          dsimp only [α₀, θ₁]
          rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hh_pos)]
          ring
        rw [heq, abs_of_nonneg (mul_nonneg hα₀_0 (le_of_lt hh_pos))]
        exact mul_le_of_le_one_left (le_of_lt hh_pos) hα₀_1
      have hdf_d : ‖deriv f θ₁ - v‖ ≤ M₂ * h_N := by
        have h := hdf_lip (τ (a : ℤ)) θ₁
        rw [abs_sub_comm] at h
        exact h.trans (mul_le_mul_of_nonneg_left hθ₁_dist (by linarith))
      have hW_v : ‖W - v‖ ≤ 2 * M₂ * h_N := by
        calc ‖W - v‖ = ‖(W - deriv f θ₁) + (deriv f θ₁ - v)‖ := by congr 1; abel
          _ ≤ ‖W - deriv f θ₁‖ + ‖deriv f θ₁ - v‖ := norm_add_le _ _
          _ ≤ M₂ * h_N + M₂ * h_N := add_le_add hW_d1 hdf_d
          _ = 2 * M₂ * h_N := by ring
      have hW_norm : ‖W‖ ≤ 2 * M₁ := by
        have hv_n : ‖v‖ ≤ M₁ := (hvM₁ (τ (a : ℤ))).2
        calc ‖W‖ = ‖(W - v) + v‖ := by congr 1; abel
          _ ≤ ‖W - v‖ + ‖v‖ := norm_add_le _ _
          _ ≤ 2 * M₂ * h_N + M₁ := add_le_add hW_v hv_n
          _ ≤ M₁ + M₁ := by linarith [hB_M1]
          _ = 2 * M₁ := by ring
      have hd_norm : ‖d_arc a‖ ≤ 2 * M₁ * h_N := by
        have hd_eq : d_arc a = h_N • W := by
          dsimp only [W]; rw [smul_smul, mul_one_div_cancel (ne_of_gt hh_pos), one_smul]
        rw [hd_eq, norm_smul, Real.norm_of_nonneg (le_of_lt hh_pos)]
        calc h_N * ‖W‖ ≤ h_N * (2 * M₁) := mul_le_mul_of_nonneg_left hW_norm (le_of_lt hh_pos)
          _ = 2 * M₁ * h_N := by ring
      have hlin_cancel : ‖(A_arc a + α₀ • d_arc a) - f (τ (a : ℤ))‖ ≤ M₂ * h_N ^ 2 := by
        let u_a : ℝ := τ (a : ℤ)
        let E_A : ℝ × ℝ := A_arc a - f u_a - (-α₀ * h_N) • v
        let E_B : ℝ × ℝ := B_arc a - f u_a - ((1 - α₀) * h_N) • v
        have hEA : ‖E_A‖ ≤ M₂ * h_N ^ 2 := by
          have harg : θ₀ + (m_arc a : ℝ) * h_N = u_a + (-α₀ * h_N) := by
            dsimp only [α₀, u_a]
            rw [neg_mul, sub_mul, div_mul_cancel₀ _ (ne_of_gt hh_pos)]
            ring
          have ht := hf_taylor u_a (-α₀ * h_N)
          dsimp only [E_A, A_arc, v, u_a]
          rw [harg]
          refine ht.trans ?_
          have hsq : (-α₀ * h_N) ^ 2 ≤ h_N ^ 2 := by
            have h1 : |-α₀ * h_N| ≤ |h_N| := by
              rw [abs_mul, abs_neg, abs_of_nonneg hα₀_0, abs_of_pos hh_pos]
              exact mul_le_of_le_one_left (le_of_lt hh_pos) hα₀_1
            exact sq_le_sq.mpr h1
          exact mul_le_mul_of_nonneg_left hsq (by linarith)
        have hEB : ‖E_B‖ ≤ M₂ * h_N ^ 2 := by
          have harg : θ₀ + ((m_arc a + 1 : ℤ) : ℝ) * h_N = u_a + ((1 - α₀) * h_N) := by
            dsimp only [α₀, u_a]
            push_cast
            rw [sub_mul, sub_mul, div_mul_cancel₀ _ (ne_of_gt hh_pos)]
            ring
          have ht := hf_taylor u_a ((1 - α₀) * h_N)
          dsimp only [E_B, B_arc, v, u_a]
          rw [harg]
          refine ht.trans ?_
          have hsq : ((1 - α₀) * h_N) ^ 2 ≤ h_N ^ 2 := by
            have h1 : |(1 - α₀) * h_N| ≤ |h_N| := by
              rw [abs_mul, abs_of_nonneg (by linarith), abs_of_pos hh_pos]
              exact mul_le_of_le_one_left (le_of_lt hh_pos) (by linarith)
            exact sq_le_sq.mpr h1
          exact mul_le_mul_of_nonneg_left hsq (by linarith)
        have hcomb : (A_arc a + α₀ • d_arc a) - f u_a = (1 - α₀) • E_A + α₀ • E_B := by
          dsimp only [E_A, E_B, d_arc]
          ext <;> simp <;> ring
        rw [hcomb]
        calc ‖(1 - α₀) • E_A + α₀ • E_B‖
            ≤ ‖(1 - α₀) • E_A‖ + ‖α₀ • E_B‖ := norm_add_le _ _
          _ = (1 - α₀) * ‖E_A‖ + α₀ * ‖E_B‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hα₀_0]
          _ ≤ (1 - α₀) * (M₂ * h_N ^ 2) + α₀ * (M₂ * h_N ^ 2) := add_le_add
            (mul_le_mul_of_nonneg_left hEA (by linarith))
            (mul_le_mul_of_nonneg_left hEB hα₀_0)
          _ = M₂ * h_N ^ 2 := by ring
      exact ⟨hα₀_lo, hα₀_hi, hW_v, hW_norm, hd_norm, hlin_cancel⟩

    have hDetDiff : ∀ a b : ℕ,
        let W₁ := (1 / h_N) • d_arc a
        let W₂ := (1 / h_N) • d_arc b
        let v₁ := deriv f (τ (a : ℤ))
        let v₂ := deriv f (τ (b : ℤ))
        |(W₁.1 * W₂.2 - W₁.2 * W₂.1) - (v₁.1 * v₂.2 - v₁.2 * v₂.1)| ≤ D_min / 2 := by
      intro a b W₁ W₂ v₁ v₂
      obtain ⟨_, _, hW₁_v, hW₁_n, _, _⟩ := hChordEst a
      obtain ⟨_, _, hW₂_v, hW₂_n, _, _⟩ := hChordEst b
      have hv₁_n : ‖v₁‖ ≤ M₁ := (hvM₁ _).2
      have hid : (W₁.1 * W₂.2 - W₁.2 * W₂.1) - (v₁.1 * v₂.2 - v₁.2 * v₂.1) =
          (W₁.1 - v₁.1) * W₂.2 + v₁.1 * (W₂.2 - v₂.2) -
          ((W₁.2 - v₁.2) * W₂.1 + v₁.2 * (W₂.1 - v₂.1)) := by ring
      have ht1 : |(W₁.1 - v₁.1) * W₂.2| ≤ (2 * M₂ * h_N) * (2 * M₁) := by
        rw [abs_mul]
        exact mul_le_mul ((norm_fst_le (W₁ - v₁)).trans hW₁_v) ((norm_snd_le W₂).trans hW₂_n)
          (abs_nonneg _) (by positivity)
      have ht2 : |v₁.1 * (W₂.2 - v₂.2)| ≤ M₁ * (2 * M₂ * h_N) := by
        rw [abs_mul]
        exact mul_le_mul ((norm_fst_le v₁).trans hv₁_n) ((norm_snd_le (W₂ - v₂)).trans hW₂_v)
          (abs_nonneg _) (by linarith)
      have ht3 : |(W₁.2 - v₁.2) * W₂.1| ≤ (2 * M₂ * h_N) * (2 * M₁) := by
        rw [abs_mul]
        exact mul_le_mul ((norm_snd_le (W₁ - v₁)).trans hW₁_v) ((norm_fst_le W₂).trans hW₂_n)
          (abs_nonneg _) (by positivity)
      have ht4 : |v₁.2 * (W₂.1 - v₂.1)| ≤ M₁ * (2 * M₂ * h_N) := by
        rw [abs_mul]
        exact mul_le_mul ((norm_snd_le v₁).trans hv₁_n) ((norm_fst_le (W₂ - v₂)).trans hW₂_v)
          (abs_nonneg _) (by linarith)
      have htri : |(W₁.1 * W₂.2 - W₁.2 * W₂.1) - (v₁.1 * v₂.2 - v₁.2 * v₂.1)| ≤
          12 * M₁ * M₂ * h_N := by
        rw [hid]
        calc |(W₁.1 - v₁.1) * W₂.2 + v₁.1 * (W₂.2 - v₂.2) -
              ((W₁.2 - v₁.2) * W₂.1 + v₁.2 * (W₂.1 - v₂.1))|
            ≤ |(W₁.1 - v₁.1) * W₂.2 + v₁.1 * (W₂.2 - v₂.2)| +
              |(W₁.2 - v₁.2) * W₂.1 + v₁.2 * (W₂.1 - v₂.1)| := abs_sub _ _
          _ ≤ (|(W₁.1 - v₁.1) * W₂.2| + |v₁.1 * (W₂.2 - v₂.2)|) +
              (|(W₁.2 - v₁.2) * W₂.1| + |v₁.2 * (W₂.1 - v₂.1)|) :=
              add_le_add (abs_add_le _ _) (abs_add_le _ _)
          _ ≤ ((2 * M₂ * h_N) * (2 * M₁) + M₁ * (2 * M₂ * h_N)) +
              ((2 * M₂ * h_N) * (2 * M₁) + M₁ * (2 * M₂ * h_N)) :=
              add_le_add (add_le_add ht1 ht2) (add_le_add ht3 ht4)
          _ = 12 * M₁ * M₂ * h_N := by ring
      have hM1M2_nonneg : 0 ≤ M₁ * M₂ * h_N := by positivity
      linarith [hB_Dmin]

    have hAlphaBounds : ∀ a ∈ Finset.Icc 1 22,
        (d_arc a).1 * (d_arc (mirrorCrossingMate a)).2 -
          (d_arc a).2 * (d_arc (mirrorCrossingMate a)).1 ≠ 0 ∧
        0 < α_arc a ∧ α_arc a < 1 := by
      intro a ha
      let b : ℕ := mirrorCrossingMate a
      obtain ⟨r, hr⟩ := hMateArc a ha
      have hCross_r := hCrossAll r
      have hK_r := hCrossK r
      have hf_ab : f (τ (Nat.cast a)) = f (τ (Nat.cast b)) := by
        rcases hr with ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩
        · dsimp only [b]; rw [hb_eq, ha_eq]; exact hK_r.1
        · dsimp only [b]; rw [hb_eq, ha_eq]; exact hK_r.1.symm
      have hD_ab : D_min ≤
          |(deriv f (τ (Nat.cast a))).1 * (deriv f (τ (Nat.cast b))).2 -
           (deriv f (τ (Nat.cast a))).2 * (deriv f (τ (Nat.cast b))).1| := by
        rcases hr with ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩
        · dsimp only [b]; rw [hb_eq, ha_eq]
          have hneg : (deriv f (τ ((mirrorConwayDiagram[r.val]'r.isLt).1 : ℤ))).1 *
              (deriv f (τ (crossingOverIn (mirrorConwayDiagram[r.val]'r.isLt) : ℤ))).2 -
              (deriv f (τ ((mirrorConwayDiagram[r.val]'r.isLt).1 : ℤ))).2 *
              (deriv f (τ (crossingOverIn (mirrorConwayDiagram[r.val]'r.isLt) : ℤ))).1 =
              -((deriv f (τ (crossingOverIn (mirrorConwayDiagram[r.val]'r.isLt) : ℤ))).1 *
              (deriv f (τ ((mirrorConwayDiagram[r.val]'r.isLt).1 : ℤ))).2 -
              (deriv f (τ (crossingOverIn (mirrorConwayDiagram[r.val]'r.isLt) : ℤ))).2 *
              (deriv f (τ ((mirrorConwayDiagram[r.val]'r.isLt).1 : ℤ))).1) := by ring
          rw [hneg, abs_neg]
          exact hCross_r.2.1
        · dsimp only [b]; rw [hb_eq, ha_eq]
          exact hCross_r.2.1
      let W₁ := (1 / h_N) • d_arc a
      let W₂ := (1 / h_N) • d_arc b
      have hdd := hDetDiff a b
      let det_W : ℝ := W₁.1 * W₂.2 - W₁.2 * W₂.1
      let det_v : ℝ := (deriv f (τ (Nat.cast a))).1 * (deriv f (τ (Nat.cast b))).2 -
        (deriv f (τ (Nat.cast a))).2 * (deriv f (τ (Nat.cast b))).1
      change |det_W - det_v| ≤ D_min / 2 at hdd
      change D_min ≤ |det_v| at hD_ab
      have hΔW_ge : D_min / 2 ≤ |W₁.1 * W₂.2 - W₁.2 * W₂.1| := by
        have htri := abs_sub_abs_le_abs_sub det_v det_W
        rw [abs_sub_comm det_v det_W] at htri
        change D_min / 2 ≤ |det_W|
        linarith
      have hd1_eq : d_arc a = h_N • W₁ := by
        dsimp only [W₁]; rw [smul_smul, mul_one_div_cancel (ne_of_gt hh_pos), one_smul]
      have hd2_eq : d_arc b = h_N • W₂ := by
        dsimp only [W₂]; rw [smul_smul, mul_one_div_cancel (ne_of_gt hh_pos), one_smul]
      have hΔd_eq : (d_arc a).1 * (d_arc b).2 - (d_arc a).2 * (d_arc b).1 =
          h_N ^ 2 * (W₁.1 * W₂.2 - W₁.2 * W₂.1) := by
        rw [hd1_eq, hd2_eq]; simp [smul_eq_mul]; ring
      have hΔd_abs : h_N ^ 2 * (D_min / 2) ≤
          |(d_arc a).1 * (d_arc b).2 - (d_arc a).2 * (d_arc b).1| := by
        rw [hΔd_eq, abs_mul, abs_of_pos (by positivity : 0 < h_N ^ 2)]
        exact mul_le_mul_of_nonneg_left hΔW_ge (by positivity)
      have hΔd_pos : 0 < |(d_arc a).1 * (d_arc b).2 - (d_arc a).2 * (d_arc b).1| :=
        lt_of_lt_of_le (by positivity) hΔd_abs
      have hΔd_ne : (d_arc a).1 * (d_arc b).2 - (d_arc a).2 * (d_arc b).1 ≠ 0 :=
        abs_pos.mp hΔd_pos
      obtain ⟨hα₀_a_lo, hα₀_a_hi, _, _, _, hlin_a⟩ := hChordEst a
      obtain ⟨_, _, _, _, hd2_n, hlin_b⟩ := hChordEst b
      let α₀_a : ℝ := (τ (Nat.cast a) - θ₀) / h_N - (m_arc a : ℝ)
      let α₀_b : ℝ := (τ (Nat.cast b) - θ₀) / h_N - (m_arc b : ℝ)
      let E : ℝ × ℝ := (A_arc b + α₀_b • d_arc b) - (A_arc a + α₀_a • d_arc a)
      have hE_norm : ‖E‖ ≤ 2 * M₂ * h_N ^ 2 := by
        have hE_eq : E = ((A_arc b + α₀_b • d_arc b) - f (τ (Nat.cast b))) -
            ((A_arc a + α₀_a • d_arc a) - f (τ (Nat.cast a))) := by
          dsimp only [E]; rw [hf_ab]; abel
        rw [hE_eq]
        calc ‖((A_arc b + α₀_b • d_arc b) - f (τ (Nat.cast b))) -
              ((A_arc a + α₀_a • d_arc a) - f (τ (Nat.cast a)))‖
            ≤ ‖(A_arc b + α₀_b • d_arc b) - f (τ (Nat.cast b))‖ +
              ‖(A_arc a + α₀_a • d_arc a) - f (τ (Nat.cast a))‖ := norm_sub_le _ _
          _ ≤ M₂ * h_N ^ 2 + M₂ * h_N ^ 2 := add_le_add hlin_b hlin_a
          _ = 2 * M₂ * h_N ^ 2 := by ring
      have hα_diff_eq : α_arc a - α₀_a =
          (E.1 * (d_arc b).2 - E.2 * (d_arc b).1) /
            ((d_arc a).1 * (d_arc b).2 - (d_arc a).2 * (d_arc b).1) := by
        let Δ : ℝ := (d_arc a).1 * (d_arc b).2 - (d_arc a).2 * (d_arc b).1
        have hΔ_ne : Δ ≠ 0 := hΔd_ne
        have hnum_id : ((A_arc b).1 - (A_arc a).1) * (d_arc b).2 -
            ((A_arc b).2 - (A_arc a).2) * (d_arc b).1 =
            (E.1 * (d_arc b).2 - E.2 * (d_arc b).1) + α₀_a * Δ := by
          dsimp only [E, Δ]; simp [smul_eq_mul]; ring
        change (((A_arc b).1 - (A_arc a).1) * (d_arc b).2 -
                ((A_arc b).2 - (A_arc a).2) * (d_arc b).1) / Δ - α₀_a =
               (E.1 * (d_arc b).2 - E.2 * (d_arc b).1) / Δ
        rw [hnum_id, add_div, mul_div_cancel_right₀ _ hΔ_ne, add_sub_cancel_right]
      have hnum_le : |E.1 * (d_arc b).2 - E.2 * (d_arc b).1| ≤ 8 * M₁ * M₂ * h_N ^ 3 := by
        have h1 : |E.1 * (d_arc b).2| ≤ (2 * M₂ * h_N ^ 2) * (2 * M₁ * h_N) := by
          rw [abs_mul]
          exact mul_le_mul ((norm_fst_le E).trans hE_norm) ((norm_snd_le (d_arc b)).trans hd2_n)
            (abs_nonneg _) (by positivity)
        have h2 : |E.2 * (d_arc b).1| ≤ (2 * M₂ * h_N ^ 2) * (2 * M₁ * h_N) := by
          rw [abs_mul]
          exact mul_le_mul ((norm_snd_le E).trans hE_norm) ((norm_fst_le (d_arc b)).trans hd2_n)
            (abs_nonneg _) (by positivity)
        calc |E.1 * (d_arc b).2 - E.2 * (d_arc b).1|
            ≤ |E.1 * (d_arc b).2| + |E.2 * (d_arc b).1| := abs_sub _ _
          _ ≤ (2 * M₂ * h_N ^ 2) * (2 * M₁ * h_N) + (2 * M₂ * h_N ^ 2) * (2 * M₁ * h_N) :=
              add_le_add h1 h2
          _ = 8 * M₁ * M₂ * h_N ^ 3 := by ring
      have hα_err : |α_arc a - α₀_a| < 1 / 96 := by
        rw [hα_diff_eq, abs_div]
        refine (div_lt_iff₀ hΔd_pos).mpr ?_
        have hlt_num : 8 * M₁ * M₂ * h_N ^ 3 < (1 / 96 : ℝ) * (h_N ^ 2 * (D_min / 2)) := by
          have h1 : (8 * M₁ * M₂ * h_N) * h_N ^ 2 < (D_min / 192) * h_N ^ 2 := by
            refine mul_lt_mul_of_pos_right ?_ (by positivity)
            linarith [hB_Dmin]
          linarith
        have hle_den : (1 / 96 : ℝ) * (h_N ^ 2 * (D_min / 2)) ≤
            (1 / 96 : ℝ) * |(d_arc a).1 * (d_arc b).2 - (d_arc a).2 * (d_arc b).1| :=
          mul_le_mul_of_nonneg_left hΔd_abs (by positivity)
        linarith
      rw [abs_lt] at hα_err
      exact ⟨hΔd_ne, by linarith, by linarith⟩

    refine ⟨fun a ha => ⟨(hAlphaBounds a ha).2.1, (hAlphaBounds a ha).2.2⟩, ?_⟩
    intro r
    let c := mirrorConwayDiagram[r.val]'r.isLt
    obtain ⟨hc1_lo, hc1_hi, hco_lo, hco_hi, _, hmate_u, hmate_o⟩ := hMateCr r
    have hu_mem : c.1 ∈ Finset.Icc 1 22 := Finset.mem_Icc.mpr ⟨hc1_lo, hc1_hi⟩
    have ho_mem : crossingOverIn c ∈ Finset.Icc 1 22 := Finset.mem_Icc.mpr ⟨hco_lo, hco_hi⟩
    obtain ⟨hΔ_uo_ne, hαu_0, hαu_1⟩ := hAlphaBounds c.1 hu_mem
    obtain ⟨hΔ_ou_ne, hαo_0, hαo_1⟩ := hAlphaBounds (crossingOverIn c) ho_mem
    have htauP_1_22 : ∀ a : ℕ, 1 ≤ a → a ≤ 22 →
        τ_P (a : ℤ) = ((m_arc a + q_sh * (N : ℤ) : ℤ) : ℝ) + α_arc a := by
      intro a ha1 ha22
      have hmod : (((a : ℤ) - 1) % 22).toNat + 1 = a := by omega
      have hdiv : ((a : ℤ) - 1) / 22 = 0 := by omega
      dsimp only [τ_P]
      rw [hmod, hdiv]
      push_cast
      ring
    have hu_eq : τ_P (c.1 : ℤ) = ((m_arc c.1 + q_sh * (N : ℤ) : ℤ) : ℝ) + α_arc c.1 :=
      htauP_1_22 c.1 hc1_lo hc1_hi
    have ho_eq : τ_P (crossingOverIn c : ℤ) =
        ((m_arc (crossingOverIn c) + q_sh * (N : ℤ) : ℤ) : ℝ) + α_arc (crossingOverIn c) :=
      htauP_1_22 (crossingOverIn c) hco_lo hco_hi
    have hcurve_1_22 : ∀ a : ℕ, 1 ≤ a → a ≤ 22 → 0 ≤ α_arc a → α_arc a ≤ 1 →
        plCurve V (τ_P (a : ℤ)) =
          (1 - α_arc a) • K.curve (θ₀ + (m_arc a : ℝ) * h_N) +
          α_arc a • K.curve (θ₀ + ((m_arc a + 1 : ℤ) : ℝ) * h_N) := by
      intro a ha1 ha22 h0 h1
      rw [htauP_1_22 a ha1 ha22]
      have hsh : ((m_arc a + q_sh * (N : ℤ) : ℤ) : ℝ) + α_arc a =
          ((m_arc a : ℝ) + α_arc a) + (q_sh : ℝ) * (N : ℝ) := by push_cast; ring
      rw [hsh, hPL_per, hPL_eval (m_arc a) (α_arc a) h0 h1]
    have hxy_1_22 : ∀ a : ℕ, 1 ≤ a → a ≤ 22 → 0 ≤ α_arc a → α_arc a ≤ 1 →
        projXY (plCurve V (τ_P (a : ℤ))) = A_arc a + (α_arc a) • d_arc a := by
      intro a ha1 ha22 h0 h1
      rw [hcurve_1_22 a ha1 ha22 h0 h1, hprojXY_lin]
      dsimp only [A_arc, B_arc, d_arc, f, Function.comp_apply]
      ext <;> simp <;> ring

    
    have hCrossXY : projXY (plCurve V (τ_P (c.1 : ℤ))) =
        projXY (plCurve V (τ_P (crossingOverIn c : ℤ))) := by
      rw [hxy_1_22 c.1 hc1_lo hc1_hi (le_of_lt hαu_0) (le_of_lt hαu_1),
          hxy_1_22 (crossingOverIn c) hco_lo hco_hi (le_of_lt hαo_0) (le_of_lt hαo_1)]
      change mirrorCrossingMate c.1 = crossingOverIn c at hmate_u
      change mirrorCrossingMate (crossingOverIn c) = c.1 at hmate_o
      have hα_u_val : α_arc c.1 =
          (((A_arc (crossingOverIn c)).1 - (A_arc c.1).1) * (d_arc (crossingOverIn c)).2 -
           ((A_arc (crossingOverIn c)).2 - (A_arc c.1).2) * (d_arc (crossingOverIn c)).1) /
          ((d_arc c.1).1 * (d_arc (crossingOverIn c)).2 -
           (d_arc c.1).2 * (d_arc (crossingOverIn c)).1) := by
        dsimp only [α_arc]; rw [hmate_u]
      have hα_o_val : α_arc (crossingOverIn c) =
          (((A_arc c.1).1 - (A_arc (crossingOverIn c)).1) * (d_arc c.1).2 -
           ((A_arc c.1).2 - (A_arc (crossingOverIn c)).2) * (d_arc c.1).1) /
          ((d_arc (crossingOverIn c)).1 * (d_arc c.1).2 -
           (d_arc (crossingOverIn c)).2 * (d_arc c.1).1) := by
        dsimp only [α_arc]; rw [hmate_o]
      have hΔ_u : (d_arc c.1).1 * (d_arc (crossingOverIn c)).2 -
          (d_arc c.1).2 * (d_arc (crossingOverIn c)).1 ≠ 0 := by
        rwa [hmate_u] at hΔ_uo_ne
      let Δ_cr : ℝ := (d_arc c.1).1 * (d_arc (crossingOverIn c)).2 -
          (d_arc c.1).2 * (d_arc (crossingOverIn c)).1
      let num_u : ℝ := ((A_arc (crossingOverIn c)).1 - (A_arc c.1).1) * (d_arc (crossingOverIn c)).2 -
          ((A_arc (crossingOverIn c)).2 - (A_arc c.1).2) * (d_arc (crossingOverIn c)).1
      let num_o : ℝ := ((A_arc c.1).1 - (A_arc (crossingOverIn c)).1) * (d_arc c.1).2 -
          ((A_arc c.1).2 - (A_arc (crossingOverIn c)).2) * (d_arc c.1).1
      have hden_neg : (d_arc (crossingOverIn c)).1 * (d_arc c.1).2 -
          (d_arc (crossingOverIn c)).2 * (d_arc c.1).1 = -Δ_cr := by dsimp only [Δ_cr]; ring
      change α_arc c.1 = num_u / Δ_cr at hα_u_val
      rw [hden_neg] at hα_o_val
      change α_arc (crossingOverIn c) = num_o / (-Δ_cr) at hα_o_val
      rw [div_neg] at hα_o_val
      have hΔ_cr_ne : Δ_cr ≠ 0 := hΔ_u
      rw [hα_u_val, hα_o_val]
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        refine mul_right_cancel₀ hΔ_cr_ne ?_
        have hl : ((A_arc c.1).1 + num_u / Δ_cr * (d_arc c.1).1) * Δ_cr =
            (A_arc c.1).1 * Δ_cr + num_u * (d_arc c.1).1 := by
          rw [add_mul, mul_right_comm (num_u / Δ_cr), div_mul_cancel₀ _ hΔ_cr_ne]
        have hr : ((A_arc (crossingOverIn c)).1 + -(num_o / Δ_cr) * (d_arc (crossingOverIn c)).1) * Δ_cr =
            (A_arc (crossingOverIn c)).1 * Δ_cr - num_o * (d_arc (crossingOverIn c)).1 := by
          rw [add_mul, neg_mul, neg_mul, mul_right_comm (num_o / Δ_cr),
              div_mul_cancel₀ _ hΔ_cr_ne, sub_eq_add_neg]
        rw [hl, hr]
        dsimp only [Δ_cr, num_u, num_o]
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        refine mul_right_cancel₀ hΔ_cr_ne ?_
        have hl : ((A_arc c.1).2 + num_u / Δ_cr * (d_arc c.1).2) * Δ_cr =
            (A_arc c.1).2 * Δ_cr + num_u * (d_arc c.1).2 := by
          rw [add_mul, mul_right_comm (num_u / Δ_cr), div_mul_cancel₀ _ hΔ_cr_ne]
        have hr : ((A_arc (crossingOverIn c)).2 + -(num_o / Δ_cr) * (d_arc (crossingOverIn c)).2) * Δ_cr =
            (A_arc (crossingOverIn c)).2 * Δ_cr - num_o * (d_arc (crossingOverIn c)).2 := by
          rw [add_mul, neg_mul, neg_mul, mul_right_comm (num_o / Δ_cr),
              div_mul_cancel₀ _ hΔ_cr_ne, sub_eq_add_neg]
        rw [hl, hr]
        dsimp only [Δ_cr, num_u, num_o]
        ring

    
    have hZ_approx : ∀ a : ℕ, 1 ≤ a → a ≤ 22 → 0 ≤ α_arc a → α_arc a ≤ 1 →
        |projZ (plCurve V (τ_P (a : ℤ))) - z (τ (a : ℤ))| ≤ M_z * h_N := by
      intro a ha1 ha22 h0 h1
      rw [hcurve_1_22 a ha1 ha22 h0 h1, hprojZ_lin]
      change |(1 - α_arc a) * z (θ₀ + (m_arc a : ℝ) * h_N) +
              α_arc a * z (θ₀ + ((m_arc a + 1 : ℤ) : ℝ) * h_N) - z (τ (a : ℤ))| ≤ M_z * h_N
      have hm_le : (m_arc a : ℝ) ≤ (τ (a : ℤ) - θ₀) / h_N := Int.floor_le _
      have hm_lt : (τ (a : ℤ) - θ₀) / h_N < (m_arc a : ℝ) + 1 := Int.lt_floor_add_one _
      have hlo : θ₀ + (m_arc a : ℝ) * h_N ≤ τ (a : ℤ) := by
        have := (le_div_iff₀ hh_pos).mp hm_le; linarith
      have hhi : τ (a : ℤ) < θ₀ + ((m_arc a + 1 : ℤ) : ℝ) * h_N := by
        have := (div_lt_iff₀ hh_pos).mp hm_lt; push_cast; linarith
      have hd0 : |z (θ₀ + (m_arc a : ℝ) * h_N) - z (τ (a : ℤ))| ≤ M_z * h_N := by
        refine (hz_lip (τ (a : ℤ)) _).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        rw [abs_le]; push_cast at hhi; constructor <;> linarith
      have hd1 : |z (θ₀ + ((m_arc a + 1 : ℤ) : ℝ) * h_N) - z (τ (a : ℤ))| ≤ M_z * h_N := by
        refine (hz_lip (τ (a : ℤ)) _).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        rw [abs_le]; push_cast at hhi ⊢; constructor <;> linarith
      have hcomb : (1 - α_arc a) * z (θ₀ + (m_arc a : ℝ) * h_N) +
          α_arc a * z (θ₀ + ((m_arc a + 1 : ℤ) : ℝ) * h_N) - z (τ (a : ℤ)) =
          (1 - α_arc a) * (z (θ₀ + (m_arc a : ℝ) * h_N) - z (τ (a : ℤ))) +
          α_arc a * (z (θ₀ + ((m_arc a + 1 : ℤ) : ℝ) * h_N) - z (τ (a : ℤ))) := by ring
      rw [hcomb]
      calc |(1 - α_arc a) * (z (θ₀ + (m_arc a : ℝ) * h_N) - z (τ (a : ℤ))) +
            α_arc a * (z (θ₀ + ((m_arc a + 1 : ℤ) : ℝ) * h_N) - z (τ (a : ℤ)))|
          ≤ |(1 - α_arc a) * (z (θ₀ + (m_arc a : ℝ) * h_N) - z (τ (a : ℤ)))| +
            |α_arc a * (z (θ₀ + ((m_arc a + 1 : ℤ) : ℝ) * h_N) - z (τ (a : ℤ)))| :=
            abs_add_le _ _
        _ = (1 - α_arc a) * |z (θ₀ + (m_arc a : ℝ) * h_N) - z (τ (a : ℤ))| +
            α_arc a * |z (θ₀ + ((m_arc a + 1 : ℤ) : ℝ) * h_N) - z (τ (a : ℤ))| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg h0]
        _ ≤ (1 - α_arc a) * (M_z * h_N) + α_arc a * (M_z * h_N) := add_le_add
            (mul_le_mul_of_nonneg_left hd0 (by linarith))
            (mul_le_mul_of_nonneg_left hd1 h0)
        _ = M_z * h_N := by ring
    have hCrossZ : projZ (plCurve V (τ_P (c.1 : ℤ))) <
        projZ (plCurve V (τ_P (crossingOverIn c : ℤ))) := by
      have hzu := hZ_approx c.1 hc1_lo hc1_hi (le_of_lt hαu_0) (le_of_lt hαu_1)
      have hzo := hZ_approx (crossingOverIn c) hco_lo hco_hi (le_of_lt hαo_0) (le_of_lt hαo_1)
      rw [abs_le] at hzu hzo
      have hgap := (hCrossAll r).1
      linarith [hB_dz, hΔz_pos]

    
    have hXY_approx : ∀ a : ℕ, 1 ≤ a → a ≤ 22 → 0 ≤ α_arc a → α_arc a ≤ 1 →
        ‖projXY (plCurve V (τ_P (a : ℤ))) - f (τ (a : ℤ))‖ ≤ M₁ * h_N := by
      intro a ha1 ha22 h0 h1
      rw [hcurve_1_22 a ha1 ha22 h0 h1, hprojXY_lin]
      change ‖(1 - α_arc a) • f (θ₀ + (m_arc a : ℝ) * h_N) +
              α_arc a • f (θ₀ + ((m_arc a + 1 : ℤ) : ℝ) * h_N) - f (τ (a : ℤ))‖ ≤ M₁ * h_N
      have hm_le : (m_arc a : ℝ) ≤ (τ (a : ℤ) - θ₀) / h_N := Int.floor_le _
      have hm_lt : (τ (a : ℤ) - θ₀) / h_N < (m_arc a : ℝ) + 1 := Int.lt_floor_add_one _
      have hlo : θ₀ + (m_arc a : ℝ) * h_N ≤ τ (a : ℤ) := by
        have := (le_div_iff₀ hh_pos).mp hm_le; linarith
      have hhi : τ (a : ℤ) < θ₀ + ((m_arc a + 1 : ℤ) : ℝ) * h_N := by
        have := (div_lt_iff₀ hh_pos).mp hm_lt; push_cast; linarith
      have hd0 : ‖f (θ₀ + (m_arc a : ℝ) * h_N) - f (τ (a : ℤ))‖ ≤ M₁ * h_N := by
        refine (hf_lip (τ (a : ℤ)) _).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        rw [abs_le]; push_cast at hhi; constructor <;> linarith
      have hd1 : ‖f (θ₀ + ((m_arc a + 1 : ℤ) : ℝ) * h_N) - f (τ (a : ℤ))‖ ≤ M₁ * h_N := by
        refine (hf_lip (τ (a : ℤ)) _).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        rw [abs_le]; push_cast at hhi ⊢; constructor <;> linarith
      have hcomb : (1 - α_arc a) • f (θ₀ + (m_arc a : ℝ) * h_N) +
          α_arc a • f (θ₀ + ((m_arc a + 1 : ℤ) : ℝ) * h_N) - f (τ (a : ℤ)) =
          (1 - α_arc a) • (f (θ₀ + (m_arc a : ℝ) * h_N) - f (τ (a : ℤ))) +
          α_arc a • (f (θ₀ + ((m_arc a + 1 : ℤ) : ℝ) * h_N) - f (τ (a : ℤ))) := by
        ext <;> simp <;> ring
      rw [hcomb]
      calc ‖(1 - α_arc a) • (f (θ₀ + (m_arc a : ℝ) * h_N) - f (τ (a : ℤ))) +
            α_arc a • (f (θ₀ + ((m_arc a + 1 : ℤ) : ℝ) * h_N) - f (τ (a : ℤ)))‖
          ≤ ‖(1 - α_arc a) • (f (θ₀ + (m_arc a : ℝ) * h_N) - f (τ (a : ℤ)))‖ +
            ‖α_arc a • (f (θ₀ + ((m_arc a + 1 : ℤ) : ℝ) * h_N) - f (τ (a : ℤ)))‖ :=
            norm_add_le _ _
        _ = (1 - α_arc a) * ‖f (θ₀ + (m_arc a : ℝ) * h_N) - f (τ (a : ℤ))‖ +
            α_arc a * ‖f (θ₀ + ((m_arc a + 1 : ℤ) : ℝ) * h_N) - f (τ (a : ℤ))‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg h0]
        _ ≤ (1 - α_arc a) * (M₁ * h_N) + α_arc a * (M₁ * h_N) := add_le_add
            (mul_le_mul_of_nonneg_left hd0 (by linarith))
            (mul_le_mul_of_nonneg_left hd1 h0)
        _ = M₁ * h_N := by ring
    have hCrossDist : ∀ r' : Fin mirrorConwayDiagram.length, r' ≠ r →
        projXY (plCurve V (τ_P (c.1 : ℤ))) ≠
          projXY (plCurve V (τ_P ((mirrorConwayDiagram[r'.val]'r'.isLt).1 : ℤ))) := by
      intro r' hr' hEq
      let c' := mirrorConwayDiagram[r'.val]'r'.isLt
      obtain ⟨hc'1_lo, hc'1_hi, _, _, _, _, _⟩ := hMateCr r'
      have hu'_mem : c'.1 ∈ Finset.Icc 1 22 := Finset.mem_Icc.mpr ⟨hc'1_lo, hc'1_hi⟩
      obtain ⟨_, hαu'_0, hαu'_1⟩ := hAlphaBounds c'.1 hu'_mem
      have hd_r := hXY_approx c.1 hc1_lo hc1_hi (le_of_lt hαu_0) (le_of_lt hαu_1)
      have hd_r' := hXY_approx c'.1 hc'1_lo hc'1_hi (le_of_lt hαu'_0) (le_of_lt hαu'_1)
      have hsep := (hCrossAll r).2.2.1 r' hr'
      have htri : ‖f (τ (c.1 : ℤ)) - f (τ (c'.1 : ℤ))‖ ≤ 2 * M₁ * h_N := by
        have hsplit : f (τ (c.1 : ℤ)) - f (τ (c'.1 : ℤ)) =
            (projXY (plCurve V (τ_P (c'.1 : ℤ))) - f (τ (c'.1 : ℤ))) -
            (projXY (plCurve V (τ_P (c.1 : ℤ))) - f (τ (c.1 : ℤ))) := by
          rw [hEq]; abel
        rw [hsplit]
        calc ‖(projXY (plCurve V (τ_P (c'.1 : ℤ))) - f (τ (c'.1 : ℤ))) -
              (projXY (plCurve V (τ_P (c.1 : ℤ))) - f (τ (c.1 : ℤ)))‖
            ≤ ‖projXY (plCurve V (τ_P (c'.1 : ℤ))) - f (τ (c'.1 : ℤ))‖ +
              ‖projXY (plCurve V (τ_P (c.1 : ℤ))) - f (τ (c.1 : ℤ))‖ := norm_sub_le _ _
          _ ≤ M₁ * h_N + M₁ * h_N := add_le_add hd_r' hd_r
          _ = 2 * M₁ * h_N := by ring
      linarith [hB_dcross, hd_cross_pos]

    
    have hDeriv_1_22 : ∀ a : ℕ, 1 ≤ a → a ≤ 22 → 0 < α_arc a → α_arc a < 1 →
        deriv (projXY ∘ plCurve V) (τ_P (a : ℤ)) = d_arc a := by
      intro a ha1 ha22 h0 h1
      let m_sh : ℤ := m_arc a + q_sh * (N : ℤ)
      have h_in_lo : (m_sh : ℝ) < τ_P (a : ℤ) := by
        rw [htauP_1_22 a ha1 ha22]; dsimp only [m_sh]; linarith
      have h_in_hi : τ_P (a : ℤ) < (m_sh : ℝ) + 1 := by
        rw [htauP_1_22 a ha1 ha22]; dsimp only [m_sh]; linarith
      rw [hPL_deriv m_sh (τ_P (a : ℤ)) h_in_lo h_in_hi]
      have hf_per1 : ∀ s, f (s + 2 * Real.pi) = f s := fun s => congrArg projXY (K.periodic s)
      have hf0 : f (θ₀ + (m_sh : ℝ) * h_N) = A_arc a := by
        have harg : θ₀ + (m_sh : ℝ) * h_N =
            (θ₀ + (m_arc a : ℝ) * h_N) + (q_sh : ℝ) * (2 * Real.pi) := by
          dsimp only [m_sh]; push_cast
          calc θ₀ + ((m_arc a : ℝ) + (q_sh : ℝ) * (N : ℝ)) * h_N
              = (θ₀ + (m_arc a : ℝ) * h_N) + (q_sh : ℝ) * ((N : ℝ) * h_N) := by ring
            _ = (θ₀ + (m_arc a : ℝ) * h_N) + (q_sh : ℝ) * (2 * Real.pi) := by rw [hNh]
        rw [harg, hPerGen f hf_per1]
      have hf1 : f (θ₀ + ((m_sh + 1 : ℤ) : ℝ) * h_N) = B_arc a := by
        have harg : θ₀ + ((m_sh + 1 : ℤ) : ℝ) * h_N =
            (θ₀ + ((m_arc a + 1 : ℤ) : ℝ) * h_N) + (q_sh : ℝ) * (2 * Real.pi) := by
          dsimp only [m_sh]; push_cast
          calc θ₀ + ((m_arc a : ℝ) + (q_sh : ℝ) * (N : ℝ) + 1) * h_N
              = (θ₀ + ((m_arc a : ℝ) + 1) * h_N) + (q_sh : ℝ) * ((N : ℝ) * h_N) := by ring
            _ = (θ₀ + ((m_arc a : ℝ) + 1) * h_N) + (q_sh : ℝ) * (2 * Real.pi) := by rw [hNh]
        rw [harg, hPerGen f hf_per1]
      rw [hf0, hf1]
    have hCrossDet :
        let vo := deriv (projXY ∘ plCurve V) (τ_P (crossingOverIn c : ℤ))
        let vu := deriv (projXY ∘ plCurve V) (τ_P (c.1 : ℤ))
        let det := vo.1 * vu.2 - vo.2 * vu.1
        if crossingIsPos c then 0 < det else det < 0 := by
      dsimp only
      rw [hDeriv_1_22 (crossingOverIn c) hco_lo hco_hi hαo_0 hαo_1,
          hDeriv_1_22 c.1 hc1_lo hc1_hi hαu_0 hαu_1]
      let Wo := (1 / h_N) • d_arc (crossingOverIn c)
      let Wu := (1 / h_N) • d_arc c.1
      have hdo : d_arc (crossingOverIn c) = h_N • Wo := by
        dsimp only [Wo]; rw [smul_smul, mul_one_div_cancel (ne_of_gt hh_pos), one_smul]
      have hdu : d_arc c.1 = h_N • Wu := by
        dsimp only [Wu]; rw [smul_smul, mul_one_div_cancel (ne_of_gt hh_pos), one_smul]
      have hdet_scale : (d_arc (crossingOverIn c)).1 * (d_arc c.1).2 -
          (d_arc (crossingOverIn c)).2 * (d_arc c.1).1 =
          h_N ^ 2 * (Wo.1 * Wu.2 - Wo.2 * Wu.1) := by
        rw [hdo, hdu]; simp [smul_eq_mul]; ring
      rw [hdet_scale]
      have hdd := hDetDiff (crossingOverIn c) c.1
      rw [abs_le] at hdd
      have hD_le := (hCrossAll r).2.1
      have hsignK := (hCrossK r).2.2.2
      change (if crossingIsPos c then 0 < _ else _ < 0) at hsignK
      split_ifs with hpos
      · simp only [hpos, ↓reduceIte] at hsignK
        rw [abs_of_pos hsignK] at hD_le
        have hW_pos : 0 < Wo.1 * Wu.2 - Wo.2 * Wu.1 := by linarith [hD_min_pos]
        exact mul_pos (by positivity) hW_pos
      · simp only [hpos, Bool.false_eq_true, ↓reduceIte] at hsignK
        rw [abs_of_neg hsignK] at hD_le
        have hW_neg : Wo.1 * Wu.2 - Wo.2 * Wu.1 < 0 := by linarith [hD_min_pos]
        exact mul_neg_of_pos_of_neg (by positivity) hW_neg

    exact ⟨hCrossXY, hCrossZ, hCrossDist, hCrossDet⟩

  obtain ⟨hAlphaIoo, hCrossingsP⟩ := hArcLocal

  
  have hFloorFrac : ∀ k : ℤ,
      Int.floor (τ_P k) = Int.floor ((τ k - θ₀) / h_N) + q_sh * (N : ℤ) ∧
      0 < τ_P k - (Int.floor (τ_P k) : ℝ) ∧
      τ_P k - (Int.floor (τ_P k) : ℝ) < 1 := by
    intro k
    let a : ℕ := ((k - 1) % 22).toNat + 1
    let q : ℤ := (k - 1) / 22
    have ha_mem : a ∈ Finset.Icc 1 22 := by
      rw [Finset.mem_Icc]
      have h1 := Int.emod_nonneg (k - 1) (by omega : (22 : ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos (k - 1) (by omega : (0 : ℤ) < 22)
      omega
    obtain ⟨hα0, hα1⟩ := hAlphaIoo a ha_mem
    have hk_eq : k = (a : ℤ) + 22 * q := by
      have h1 := Int.emod_nonneg (k - 1) (by omega : (22 : ℤ) ≠ 0)
      have hdiv := Int.mul_ediv_add_emod (k - 1) 22
      omega
    have htau_k : (τ k - θ₀) / h_N = (τ (a : ℤ) - θ₀) / h_N + ((q * (N : ℤ) : ℤ) : ℝ) := by
      conv_lhs => rw [hk_eq]
      rw [hTauPer]
      have h2pi : (q : ℝ) * (2 * Real.pi) = ((q * (N : ℤ) : ℤ) : ℝ) * h_N := by
        rw [← hNh]; push_cast; ring
      rw [h2pi]
      calc (τ (a : ℤ) + ((q * (N : ℤ) : ℤ) : ℝ) * h_N - θ₀) / h_N
          = (τ (a : ℤ) - θ₀) / h_N + (((q * (N : ℤ) : ℤ) : ℝ) * h_N) / h_N := by ring
        _ = (τ (a : ℤ) - θ₀) / h_N + ((q * (N : ℤ) : ℤ) : ℝ) := by
          rw [mul_div_cancel_right₀ _ (ne_of_gt hh_pos)]
    have hfl_tau : Int.floor ((τ k - θ₀) / h_N) = m_arc a + q * (N : ℤ) := by
      rw [htau_k, Int.floor_add_intCast]
    let M_int : ℤ := m_arc a + (q + q_sh) * (N : ℤ)
    have htauP_eq : τ_P k = (M_int : ℝ) + α_arc a := by
      dsimp only [τ_P, a, q, M_int]; push_cast; ring
    have hfl_P : Int.floor (τ_P k) = M_int := by
      rw [htauP_eq, Int.floor_eq_iff]
      constructor <;> linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hfl_P, hfl_tau]; dsimp only [M_int]; ring
    · rw [hfl_P, htauP_eq]; linarith
    · rw [hfl_P, htauP_eq]; linarith

  have hGap8 : ∀ k : ℤ, Int.floor (τ_P k) + 8 ≤ Int.floor (τ_P (k + 1)) := by
    intro k
    rw [(hFloorFrac k).1, (hFloorFrac (k + 1)).1]
    have hstep : (τ k - θ₀) / h_N + 10 ≤ (τ (k + 1) - θ₀) / h_N := by
      have h1 : 10 * h_N ≤ τ (k + 1) - τ k := hB_tau.trans (hΔτ_le k)
      have h2 : 10 ≤ (τ (k + 1) - τ k) / h_N := (le_div_iff₀ hh_pos).mpr h1
      have h3 : (τ (k + 1) - θ₀) / h_N - (τ k - θ₀) / h_N = (τ (k + 1) - τ k) / h_N := by ring
      linarith
    have hlt_fl : ((Int.floor ((τ k - θ₀) / h_N) + 8 : ℤ) : ℝ) <
        ((Int.floor ((τ (k + 1) - θ₀) / h_N) + 1 : ℤ) : ℝ) := by
      have hlo := Int.floor_le ((τ k - θ₀) / h_N)
      have hhi := Int.lt_floor_add_one ((τ (k + 1) - θ₀) / h_N)
      push_cast; linarith
    have hlt_int : Int.floor ((τ k - θ₀) / h_N) + 8 <
        Int.floor ((τ (k + 1) - θ₀) / h_N) + 1 := by exact_mod_cast hlt_fl
    omega

  have hMonoTauP : StrictMono τ_P := by
    refine strictMono_int_of_lt_succ (fun k => ?_)
    have hg := hGap8 k
    have h1 := (hFloorFrac k).2.2
    have h2 := (hFloorFrac (k + 1)).2.1
    have hgR : (Int.floor (τ_P k) : ℝ) + 8 ≤ (Int.floor (τ_P (k + 1)) : ℝ) := by
      exact_mod_cast hg
    linarith

  have hPerTauP : ∀ k : ℤ,
      τ_P (k + (2 * mirrorConwayDiagram.length : ℕ)) = τ_P k + (V.length : ℝ) := by
    intro k
    rw [hDiagLen, hVlen]
    change τ_P (k + 22) = τ_P k + (N : ℝ)
    have hmod : (((k + 22) - 1) % 22).toNat + 1 = ((k - 1) % 22).toNat + 1 := by omega
    have hdiv : ((k + 22) - 1) / 22 = (k - 1) / 22 + 1 := by omega
    dsimp only [τ_P]
    rw [hmod, hdiv]
    push_cast
    ring

  have hNonIntTauP : ∀ k j : ℤ, τ_P k ≠ (j : ℝ) := by
    intro k j hEq
    have hfl : Int.floor (τ_P k) = j := by rw [hEq, Int.floor_intCast]
    have hpos := (hFloorFrac k).2.1
    rw [hfl, hEq, sub_self] at hpos
    linarith

  have hEdgesNonZero : ∀ k : Fin V.length,
      projXY (V[(k.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ≠
        projXY (V[k.val]'k.isLt) := by
    intro k hEq
    have hv0 : projXY (V[k.val]'k.isLt) = f (θ₀ + (k.val : ℝ) * h_N) := by
      have hget := hV_get k.val (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      have hmod : k.val % (shiftedInscribedVertices K θ₀ N).length = k.val :=
        Nat.mod_eq_of_lt k.isLt
      simp only [V, hmod] at hget ⊢
      rw [hget]
      rfl
    have hv1 : projXY (V[(k.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) =
        f (θ₀ + ((k.val : ℝ) + 1) * h_N) := by
      have hget := hV_get (k.val + 1) (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      change projXY ((shiftedInscribedVertices K θ₀ N)[(k.val + 1) % _]'_) = _
      rw [hget]
      change f (θ₀ + ((k.val + 1 : ℕ) : ℝ) * h_N) = f (θ₀ + ((k.val : ℝ) + 1) * h_N)
      push_cast; rfl
    rw [hv1, hv0] at hEq
    let θ_k : ℝ := θ₀ + (k.val : ℝ) * h_N
    have hB_eq : f (θ₀ + ((k.val : ℝ) + 1) * h_N) = f (θ_k + h_N) := by
      dsimp only [θ_k]; congr 1; ring
    rw [hB_eq] at hEq
    have htay := hf_taylor θ_k h_N
    rw [hEq, sub_self, zero_sub, norm_neg, norm_smul,
        Real.norm_of_nonneg (le_of_lt hh_pos)] at htay
    have hv_lo : h_N * v_min ≤ h_N * ‖deriv f θ_k‖ :=
      mul_le_mul_of_nonneg_left (hvM₁ θ_k).1 (le_of_lt hh_pos)
    have hle : h_N * v_min ≤ M₂ * h_N ^ 2 := hv_lo.trans htay
    have hle2 : v_min ≤ M₂ * h_N := by
      have h1 : v_min * h_N ≤ (M₂ * h_N) * h_N := by linarith
      exact le_of_mul_le_mul_right h1 hh_pos
    linarith [hB_vmin, hv_min_pos]

  
  have hDoublePt : ∀ s t : ℝ,
      projXY (plCurve V s) = projXY (plCurve V t) →
      (∃ m : ℤ, s - t = (m : ℝ) * (N : ℝ)) ∨
      ((∃ k₁ : ℤ, s = τ_P k₁) ∧ (∃ k₂ : ℤ, t = τ_P k₂)) := by
    intro s t hEq
    let s' : ℝ := s - (q_sh : ℝ) * (N : ℝ)
    let t' : ℝ := t - (q_sh : ℝ) * (N : ℝ)
    have hs'_eq : projXY (plCurve V s') = projXY (plCurve V s) := by
      have := hPL_per s (-q_sh)
      dsimp only [s']; push_cast at this; simpa [sub_eq_add_neg, neg_mul] using congrArg projXY this
    have ht'_eq : projXY (plCurve V t') = projXY (plCurve V t) := by
      have := hPL_per t (-q_sh)
      dsimp only [t']; push_cast at this; simpa [sub_eq_add_neg, neg_mul] using congrArg projXY this
    have hEq' : projXY (plCurve V s') = projXY (plCurve V t') := by rw [hs'_eq, ht'_eq, hEq]
    let θ_s : ℝ := θ₀ + s' * h_N
    let θ_t : ℝ := θ₀ + t' * h_N
    have hf_close : ‖f θ_s - f θ_t‖ < d_sep := by
      have h1 := hPL_approx s'
      have h2 := hPL_approx t'
      have hsplit : f θ_s - f θ_t =
          (projXY (plCurve V t') - f θ_t) - (projXY (plCurve V s') - f θ_s) := by
        rw [hEq']; abel
      have hle : ‖f θ_s - f θ_t‖ ≤ 2 * M₁ * h_N := by
        rw [hsplit]
        calc ‖(projXY (plCurve V t') - f θ_t) - (projXY (plCurve V s') - f θ_s)‖
            ≤ ‖projXY (plCurve V t') - f θ_t‖ + ‖projXY (plCurve V s') - f θ_s‖ := norm_sub_le _ _
          _ ≤ M₁ * h_N + M₁ * h_N := add_le_add h2 h1
          _ = 2 * M₁ * h_N := by ring
      linarith [hB_dsep, hd_sep_pos]

    have hEdgeVel : ∀ (θ_ref : ℝ) (m : ℤ) (R_rad : ℝ),
        |(θ₀ + (m : ℝ) * h_N) - θ_ref| ≤ R_rad →
        ‖(projXY (plCurve V ((m : ℝ) + 1)) - projXY (plCurve V (m : ℝ))) -
          h_N • deriv f θ_ref‖ ≤ M₂ * (R_rad + h_N) * h_N := by
      intro θ_ref m R_rad hdist
      let θ_m : ℝ := θ₀ + (m : ℝ) * h_N
      have hm0 : projXY (plCurve V (m : ℝ)) = f θ_m := by
        have h := hPL_eval m 0 le_rfl zero_le_one
        simpa [f, θ_m] using congrArg projXY h
      have hm1 : projXY (plCurve V ((m : ℝ) + 1)) = f (θ_m + h_N) := by
        have h := hPL_eval m 1 zero_le_one le_rfl
        have harg : θ₀ + ((m + 1 : ℤ) : ℝ) * h_N = θ_m + h_N := by
          dsimp only [θ_m]; push_cast; ring
        rw [harg] at h
        simpa [f] using congrArg projXY h
      rw [hm0, hm1]
      have hsplit : (f (θ_m + h_N) - f θ_m) - h_N • deriv f θ_ref =
          (f (θ_m + h_N) - f θ_m - h_N • deriv f θ_m) +
          h_N • (deriv f θ_m - deriv f θ_ref) := by ext <;> simp <;> ring
      rw [hsplit]
      have ht1 := hf_taylor θ_m h_N
      have ht2 : ‖h_N • (deriv f θ_m - deriv f θ_ref)‖ ≤ h_N * (M₂ * R_rad) := by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hh_pos)]
        exact mul_le_mul_of_nonneg_left
          ((hdf_lip θ_ref θ_m).trans (mul_le_mul_of_nonneg_left hdist (by linarith)))
          (le_of_lt hh_pos)
      calc ‖(f (θ_m + h_N) - f θ_m - h_N • deriv f θ_m) + h_N • (deriv f θ_m - deriv f θ_ref)‖
          ≤ ‖f (θ_m + h_N) - f θ_m - h_N • deriv f θ_m‖ +
            ‖h_N • (deriv f θ_m - deriv f θ_ref)‖ := norm_add_le _ _
        _ ≤ M₂ * h_N ^ 2 + h_N * (M₂ * R_rad) := add_le_add ht1 ht2
        _ = M₂ * (R_rad + h_N) * h_N := by ring

    rcases hAwaySep θ_s θ_t hf_close with ⟨q, hq⟩ | ⟨r, q₁, q₂, hcr_branch⟩
    · 
      left
      let t'' : ℝ := t' + (q : ℝ) * (N : ℝ)
      have ht''_eq : projXY (plCurve V t'') = projXY (plCurve V s') := by
        dsimp only [t'']; rw [hPL_per, hEq']
      have hdiff_st : |s' - t''| < ρ₀ / h_N := by
        have heq : θ_s - θ_t - (q : ℝ) * (2 * Real.pi) = (s' - t'') * h_N := by
          dsimp only [θ_s, θ_t, t'']; rw [← hNh]; ring
        rw [heq, abs_mul, abs_of_pos hh_pos] at hq
        exact (lt_div_iff₀ hh_pos).mpr hq
      let A_int : ℝ := s' - ρ₀ / h_N
      let B_int : ℝ := s' + ρ₀ / h_N
      have hEdgeA : ∀ m : ℤ, (m : ℝ) < B_int → A_int < (m : ℝ) + 1 →
          ‖(projXY (plCurve V ((m : ℝ) + 1)) - projXY (plCurve V (m : ℝ))) -
            h_N • deriv f θ_s‖ ≤ (v_min / 4) * h_N := by
        intro m hmB hmA
        have hm_lo : s' - ρ₀ / h_N - 1 < (m : ℝ) := by dsimp only [A_int] at hmA; linarith
        have hm_hi : (m : ℝ) < s' + ρ₀ / h_N := hmB
        have hdist : |(θ₀ + (m : ℝ) * h_N) - θ_s| ≤ ρ₀ + h_N := by
          have h1 : ((m : ℝ) - s') * h_N < ρ₀ := by
            have := mul_lt_mul_of_pos_right (by linarith : (m : ℝ) - s' < ρ₀ / h_N) hh_pos
            rwa [div_mul_cancel₀ _ (ne_of_gt hh_pos)] at this
          have h2 : -(ρ₀ + h_N) < ((m : ℝ) - s') * h_N := by
            have := mul_lt_mul_of_pos_right (by linarith : -(ρ₀ / h_N + 1) < (m : ℝ) - s') hh_pos
            have hrw : -(ρ₀ / h_N + 1) * h_N = -(ρ₀ + h_N) := by
              rw [neg_mul, add_mul, div_mul_cancel₀ _ (ne_of_gt hh_pos), one_mul]
            rwa [hrw] at this
          have heq : (θ₀ + (m : ℝ) * h_N) - θ_s = ((m : ℝ) - s') * h_N := by
            dsimp only [θ_s]; ring
          rw [heq, abs_le]; constructor <;> linarith
        refine (hEdgeVel θ_s m (ρ₀ + h_N) hdist).trans ?_
        have hcoef : M₂ * (ρ₀ + h_N + h_N) ≤ v_min / 4 := by linarith [hρ₀_v, hB_vmin]
        exact mul_le_mul_of_nonneg_right hcoef (le_of_lt hh_pos)
      rw [abs_lt] at hdiff_st
      have hsl := hPL_slope A_int B_int (h_N • deriv f θ_s) ((v_min / 4) * h_N) (by positivity)
        hEdgeA s' t''
        (by dsimp only [A_int]; linarith [div_pos hρ₀_pos hh_pos])
        (by dsimp only [B_int]; linarith [div_pos hρ₀_pos hh_pos])
        (by dsimp only [A_int]; linarith)
        (by dsimp only [B_int]; linarith)
      rw [ht''_eq, sub_self, zero_sub, norm_neg, norm_smul, norm_smul,
          Real.norm_eq_abs, Real.norm_of_nonneg (le_of_lt hh_pos)] at hsl
      have hv_lo : |t'' - s'| * (h_N * v_min) ≤ |t'' - s'| * (h_N * ‖deriv f θ_s‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hvM₁ θ_s).1 (le_of_lt hh_pos)) (abs_nonneg _)
      have hcomb := hv_lo.trans hsl
      have hzero : |t'' - s'| = 0 := by
        have hpos_hv : 0 < h_N * v_min := mul_pos hh_pos hv_min_pos
        have hle_q : |t'' - s'| * (h_N * v_min) ≤ (1 / 4) * (|t'' - s'| * (h_N * v_min)) := by
          linarith
        have hnonneg : 0 ≤ |t'' - s'| * (h_N * v_min) := mul_nonneg (abs_nonneg _) (le_of_lt hpos_hv)
        have hprod0 : |t'' - s'| * (h_N * v_min) = 0 := by linarith
        exact (mul_eq_zero.mp hprod0).resolve_right (ne_of_gt hpos_hv)
      have heq_t : t'' = s' := sub_eq_zero.mp (abs_eq_zero.mp hzero)
      refine ⟨q, ?_⟩
      dsimp only [s', t''] at heq_t
      linarith

    · 
      right
      let c := mirrorConwayDiagram[r.val]'r.isLt
      have hCrossTube : ∀ (a b : ℕ),
          ((a = c.1 ∧ b = crossingOverIn c) ∨ (a = crossingOverIn c ∧ b = c.1)) →
          |θ_s - (q₁ : ℝ) * (2 * Real.pi) - τ (a : ℤ)| < ρ₀ →
          |θ_t - (q₂ : ℝ) * (2 * Real.pi) - τ (b : ℤ)| < ρ₀ →
          (∃ k₁ : ℤ, s = τ_P k₁) ∧ (∃ k₂ : ℤ, t = τ_P k₂) := by
        intro a b hab hθs_near hθt_near
        let k₁ : ℤ := (a : ℤ) + 22 * q₁
        let k₂ : ℤ := (b : ℤ) + 22 * q₂
        let s₁ : ℝ := τ_P k₁ - (q_sh : ℝ) * (N : ℝ)
        let t₁ : ℝ := τ_P k₂ - (q_sh : ℝ) * (N : ℝ)
        have hPerTauP_q : ∀ (k₀ q₀ : ℤ), τ_P (k₀ + 22 * q₀) = τ_P k₀ + (q₀ : ℝ) * (N : ℝ) := by
          have h22 : ∀ k₀ : ℤ, τ_P (k₀ + 22) = τ_P k₀ + (N : ℝ) := by
            intro k₀
            have hp := hPerTauP k₀
            dsimp only [V] at hp
            rwa [hDiagLen, hVlen] at hp
          have hnat : ∀ (n : ℕ) (k₀ : ℤ),
              τ_P (k₀ + 22 * (n : ℤ)) = τ_P k₀ + (n : ℝ) * (N : ℝ) ∧
              τ_P (k₀ - 22 * (n : ℤ)) = τ_P k₀ - (n : ℝ) * (N : ℝ) := by
            intro n
            induction n with
            | zero => intro k₀; simp
            | succ n ih =>
              intro k₀
              constructor
              · have hk : k₀ + 22 * ((n + 1 : ℕ) : ℤ) = (k₀ + 22 * (n : ℤ)) + 22 := by omega
                rw [hk, h22, (ih k₀).1]; push_cast; ring
              · have hk : (k₀ - 22 * ((n + 1 : ℕ) : ℤ)) + 22 = k₀ - 22 * (n : ℤ) := by omega
                have hst := h22 (k₀ - 22 * ((n + 1 : ℕ) : ℤ))
                rw [hk, (ih k₀).2] at hst
                have hcast : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; rfl
                rw [hcast]; linarith
          intro k₀ q₀
          rcases Int.eq_nat_or_neg q₀ with ⟨n, rfl | rfl⟩
          · exact (hnat n k₀).1
          · have h := (hnat n k₀).2
            have hk : k₀ + 22 * -(n : ℤ) = k₀ - 22 * (n : ℤ) := by omega
            rw [hk, h]; push_cast; ring
        have hPL_s₁_t₁ : projXY (plCurve V s₁) = projXY (plCurve V t₁) := by
          have hs₁_eq : plCurve V s₁ = plCurve V (τ_P (a : ℤ)) := by
            have h1 : s₁ = τ_P (a : ℤ) + ((q₁ - q_sh : ℤ) : ℝ) * (N : ℝ) := by
              dsimp only [s₁, k₁]; rw [hPerTauP_q]; push_cast; ring
            rw [h1, hPL_per]
          have ht₁_eq : plCurve V t₁ = plCurve V (τ_P (b : ℤ)) := by
            have h1 : t₁ = τ_P (b : ℤ) + ((q₂ - q_sh : ℤ) : ℝ) * (N : ℝ) := by
              dsimp only [t₁, k₂]; rw [hPerTauP_q]; push_cast; ring
            rw [h1, hPL_per]
          rw [hs₁_eq, ht₁_eq]
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hCrossingsP r).1
          · exact (hCrossingsP r).1.symm

        have hStrandSlope : ∀ (a_idx : ℕ) (q_idx : ℤ) (u_pt : ℝ),
            |θ₀ + u_pt * h_N - (q_idx : ℝ) * (2 * Real.pi) - τ (a_idx : ℤ)| < ρ₀ →
            let k_idx : ℤ := (a_idx : ℤ) + 22 * q_idx
            let u₁ : ℝ := τ_P k_idx - (q_sh : ℝ) * (N : ℝ)
            let v_idx : ℝ × ℝ := deriv f (τ (a_idx : ℤ))
            ‖(projXY (plCurve V u_pt) - projXY (plCurve V u₁)) -
              (u_pt - u₁) • (h_N • v_idx)‖ ≤ (c_inv / 4) * h_N * |u_pt - u₁| := by
          intro a_idx q_idx u_pt hu_near k_idx u₁ v_idx
          let θ_center : ℝ := τ (a_idx : ℤ) + (q_idx : ℝ) * (2 * Real.pi)
          let u_center : ℝ := (θ_center - θ₀) / h_N
          have hu_pt_dist : |u_pt - u_center| < ρ₀ / h_N := by
            have heq : θ₀ + u_pt * h_N - (q_idx : ℝ) * (2 * Real.pi) - τ (a_idx : ℤ) =
                (u_pt - u_center) * h_N := by
              dsimp only [u_center, θ_center]
              rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hh_pos)]
              ring
            rw [heq, abs_mul, abs_of_pos hh_pos] at hu_near
            exact (lt_div_iff₀ hh_pos).mpr hu_near
          have hu₁_dist : |u₁ - u_center| < 1 := by
            obtain ⟨hfl_k, hfr_lo, hfr_hi⟩ := hFloorFrac k_idx
            have htau_k : τ k_idx = θ_center := by dsimp only [k_idx, θ_center]; exact hTauPer _ _
            rw [htau_k] at hfl_k
            have hu₁_lo : (Int.floor u_center : ℝ) < u₁ := by
              have hcast : (Int.floor (τ_P k_idx) : ℝ) =
                  (Int.floor u_center : ℝ) + (q_sh : ℝ) * (N : ℝ) := by exact_mod_cast hfl_k
              dsimp only [u₁, u_center] at hcast ⊢; linarith
            have hu₁_hi : u₁ < (Int.floor u_center : ℝ) + 1 := by
              have hcast : (Int.floor (τ_P k_idx) : ℝ) =
                  (Int.floor u_center : ℝ) + (q_sh : ℝ) * (N : ℝ) := by exact_mod_cast hfl_k
              dsimp only [u₁, u_center] at hcast ⊢; linarith
            have huc_lo : (Int.floor u_center : ℝ) ≤ u_center := Int.floor_le _
            have huc_hi : u_center < (Int.floor u_center : ℝ) + 1 := Int.lt_floor_add_one _
            rw [abs_lt]; constructor <;> linarith
          let R_u : ℝ := ρ₀ / h_N + 1
          let A_u : ℝ := u_center - R_u
          let B_u : ℝ := u_center + R_u
          have hdf_per1 : ∀ x, deriv f (x + 2 * Real.pi) = deriv f x := by
            intro x
            have hfun : (fun w => f (w + 2 * Real.pi)) = f :=
              funext (fun w => congrArg projXY (K.periodic w))
            calc deriv f (x + 2 * Real.pi)
                = deriv (fun w => f (w + 2 * Real.pi)) x :=
                  (deriv_comp_add_const f (2 * Real.pi) x).symm
              _ = deriv f x := by rw [hfun]
          have hv_center : deriv f θ_center = v_idx := hPerGen (deriv f) hdf_per1 _ _
          have hEdgeB : ∀ m : ℤ, (m : ℝ) < B_u → A_u < (m : ℝ) + 1 →
              ‖(projXY (plCurve V ((m : ℝ) + 1)) - projXY (plCurve V (m : ℝ))) -
                h_N • v_idx‖ ≤ (c_inv / 4) * h_N := by
            intro m hmB hmA
            have hm_lo : u_center - R_u - 1 < (m : ℝ) := by dsimp only [A_u] at hmA; linarith
            have hm_hi : (m : ℝ) < u_center + R_u := hmB
            have hdist : |(θ₀ + (m : ℝ) * h_N) - θ_center| ≤ ρ₀ + 2 * h_N := by
              have h1 : ((m : ℝ) - u_center) * h_N < ρ₀ + h_N := by
                have := mul_lt_mul_of_pos_right (by linarith : (m : ℝ) - u_center < R_u) hh_pos
                have hrw : R_u * h_N = ρ₀ + h_N := by
                  dsimp only [R_u]
                  rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hh_pos), one_mul]
                rwa [hrw] at this
              have h2 : -(ρ₀ + 2 * h_N) < ((m : ℝ) - u_center) * h_N := by
                have := mul_lt_mul_of_pos_right
                  (by linarith : -(R_u + 1) < (m : ℝ) - u_center) hh_pos
                have hrw : -(R_u + 1) * h_N = -(ρ₀ + 2 * h_N) := by
                  dsimp only [R_u]
                  rw [neg_mul, add_mul, add_mul, div_mul_cancel₀ _ (ne_of_gt hh_pos)]
                  ring
                rwa [hrw] at this
              have heq : (θ₀ + (m : ℝ) * h_N) - θ_center = ((m : ℝ) - u_center) * h_N := by
                dsimp only [u_center]
                rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hh_pos)]
                ring
              rw [heq, abs_le]; constructor <;> linarith
            rw [← hv_center]
            refine (hEdgeVel θ_center m (ρ₀ + 2 * h_N) hdist).trans ?_
            have hcoef : M₂ * (ρ₀ + 2 * h_N + h_N) ≤ c_inv / 4 := by linarith [hρ₀_c, hB_cinv]
            exact mul_le_mul_of_nonneg_right hcoef (le_of_lt hh_pos)
          rw [abs_lt] at hu_pt_dist hu₁_dist
          have hR_pos : 0 < ρ₀ / h_N := div_pos hρ₀_pos hh_pos
          exact hPL_slope A_u B_u (h_N • v_idx) ((c_inv / 4) * h_N) (by positivity) hEdgeB
            u₁ u_pt
            (by dsimp only [A_u, R_u]; linarith)
            (by dsimp only [B_u, R_u]; linarith)
            (by dsimp only [A_u, R_u]; linarith)
            (by dsimp only [B_u, R_u]; linarith)

        have hsl_s := hStrandSlope a q₁ s' hθs_near
        have hsl_t := hStrandSlope b q₂ t' hθt_near
        let v_a : ℝ × ℝ := deriv f (τ (a : ℤ))
        let v_b : ℝ × ℝ := deriv f (τ (b : ℤ))
        have hcone : c_inv * (|s' - s₁| + |t' - t₁|) ≤
            ‖(s' - s₁) • v_a - (t' - t₁) • v_b‖ := by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hCrossAll r).2.2.2 (s' - s₁) (t' - t₁)
          · have hsym : (s' - s₁) • v_a - (t' - t₁) • v_b =
                -((t' - t₁) • v_b - (s' - s₁) • v_a) := by ext <;> simp
            rw [hsym, norm_neg, add_comm |s' - s₁| |t' - t₁|]
            exact (hCrossAll r).2.2.2 (t' - t₁) (s' - s₁)
        have hlhs : h_N * (c_inv * (|s' - s₁| + |t' - t₁|)) ≤
            ‖(s' - s₁) • (h_N • v_a) - (t' - t₁) • (h_N • v_b)‖ := by
          have hrw : (s' - s₁) • (h_N • v_a) - (t' - t₁) • (h_N • v_b) =
              h_N • ((s' - s₁) • v_a - (t' - t₁) • v_b) := by ext <;> simp <;> ring
          rw [hrw, norm_smul, Real.norm_of_nonneg (le_of_lt hh_pos)]
          exact mul_le_mul_of_nonneg_left hcone (le_of_lt hh_pos)
        have hrhs : ‖(s' - s₁) • (h_N • v_a) - (t' - t₁) • (h_N • v_b)‖ ≤
            (c_inv / 4) * h_N * (|s' - s₁| + |t' - t₁|) := by
          have hid : (s' - s₁) • (h_N • v_a) - (t' - t₁) • (h_N • v_b) =
              ((projXY (plCurve V t') - projXY (plCurve V t₁)) - (t' - t₁) • (h_N • v_b)) -
              ((projXY (plCurve V s') - projXY (plCurve V s₁)) - (s' - s₁) • (h_N • v_a)) := by
            rw [hEq', hPL_s₁_t₁]; ext <;> simp
          rw [hid]
          calc ‖((projXY (plCurve V t') - projXY (plCurve V t₁)) - (t' - t₁) • (h_N • v_b)) -
                ((projXY (plCurve V s') - projXY (plCurve V s₁)) - (s' - s₁) • (h_N • v_a))‖
              ≤ ‖(projXY (plCurve V t') - projXY (plCurve V t₁)) - (t' - t₁) • (h_N • v_b)‖ +
                ‖(projXY (plCurve V s') - projXY (plCurve V s₁)) - (s' - s₁) • (h_N • v_a)‖ :=
                norm_sub_le _ _
            _ ≤ (c_inv / 4) * h_N * |t' - t₁| + (c_inv / 4) * h_N * |s' - s₁| :=
                add_le_add hsl_t hsl_s
            _ = (c_inv / 4) * h_N * (|s' - s₁| + |t' - t₁|) := by ring
        have hcomb := hlhs.trans hrhs
        have hhc_pos : 0 < h_N * c_inv := mul_pos hh_pos hc_inv_pos
        have hsum0 : |s' - s₁| + |t' - t₁| = 0 := by
          have h1 : (h_N * c_inv) * (|s' - s₁| + |t' - t₁|) ≤
              (1 / 4) * ((h_N * c_inv) * (|s' - s₁| + |t' - t₁|)) := by linarith
          have hnonneg : 0 ≤ (h_N * c_inv) * (|s' - s₁| + |t' - t₁|) :=
            mul_nonneg (le_of_lt hhc_pos) (by positivity)
          have hprod0 : (h_N * c_inv) * (|s' - s₁| + |t' - t₁|) = 0 := by linarith
          exact (mul_eq_zero.mp hprod0).resolve_left (ne_of_gt hhc_pos)
        have hs_zero : |s' - s₁| = 0 := by linarith [abs_nonneg (s' - s₁), abs_nonneg (t' - t₁)]
        have ht_zero : |t' - t₁| = 0 := by linarith [abs_nonneg (s' - s₁), abs_nonneg (t' - t₁)]
        have hs_eq : s = τ_P k₁ := by
          have := sub_eq_zero.mp (abs_eq_zero.mp hs_zero)
          dsimp only [s', s₁] at this; linarith
        have ht_eq : t = τ_P k₂ := by
          have := sub_eq_zero.mp (abs_eq_zero.mp ht_zero)
          dsimp only [t', t₁] at this; linarith
        exact ⟨⟨k₁, hs_eq⟩, ⟨k₂, ht_eq⟩⟩

      rcases hcr_branch with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hCrossTube c.1 (crossingOverIn c) (Or.inl ⟨rfl, rfl⟩) h1 h2
      · exact hCrossTube (crossingOverIn c) c.1 (Or.inr ⟨rfl, rfl⟩) h1 h2

  
  have hNoTauInOpen : ∀ (j k₁ : ℤ) (s : ℝ),
      s ∈ Set.Ioo (τ_P j) (τ_P (j + 1)) → s ≠ τ_P k₁ := by
    intro j k₁ s hs hEq
    by_cases hkj : k₁ ≤ j
    · have hle : τ_P k₁ ≤ τ_P j := hMonoTauP.monotone hkj
      linarith [hs.1]
    · have hjk : j + 1 ≤ k₁ := by omega
      have hle : τ_P (j + 1) ≤ τ_P k₁ := hMonoTauP.monotone hjk
      linarith [hs.2]

  have hClause4 : ∀ (j : ℤ) (t : ℝ),
      projXY (plCurve V (j : ℝ)) = projXY (plCurve V t) →
      ∃ m : ℤ, (j : ℝ) - t = (m : ℝ) * (V.length : ℝ) := by
    intro j t hEq
    rcases hDoublePt (j : ℝ) t hEq with ⟨m, hm⟩ | ⟨⟨k₁, hk₁⟩, _⟩
    · exact ⟨m, by rwa [hVlen]⟩
    · exact False.elim (hNonIntTauP k₁ j hk₁.symm)

  have hClause8 : ∀ (j k : ℤ), ∀ s ∈ Set.Ioo (τ_P j) (τ_P (j + 1)),
      ∀ t ∈ Set.Ioo (τ_P k) (τ_P (k + 1)),
      projXY (plCurve V s) = projXY (plCurve V t) →
      ∃ m : ℤ, s - t = (m : ℝ) * (V.length : ℝ) := by
    intro j k s hs t _ hEq
    rcases hDoublePt s t hEq with ⟨m, hm⟩ | ⟨⟨k₁, hk₁⟩, _⟩
    · exact ⟨m, by rwa [hVlen]⟩
    · exact False.elim (hNoTauInOpen j k₁ s hs hk₁)

  have hClause9 : ∀ (j k : ℤ), ∀ s ∈ Set.Ioo (τ_P j) (τ_P (j + 1)),
      projXY (plCurve V s) ≠ projXY (plCurve V (τ_P k)) := by
    intro j k s hs hEq
    rcases hDoublePt s (τ_P k) hEq with ⟨m, hm⟩ | ⟨⟨k₁, hk₁⟩, _⟩
    · have hs_tau : s = τ_P (k + 22 * m) := by
        have hnat : ∀ (n : ℕ) (k₀ : ℤ),
            τ_P (k₀ + 22 * (n : ℤ)) = τ_P k₀ + (n : ℝ) * (N : ℝ) ∧
            τ_P (k₀ - 22 * (n : ℤ)) = τ_P k₀ - (n : ℝ) * (N : ℝ) := by
          have h22 : ∀ k₀ : ℤ, τ_P (k₀ + 22) = τ_P k₀ + (N : ℝ) := by
            intro k₀
            have hp := hPerTauP k₀
            dsimp only [V] at hp
            rwa [hDiagLen, hVlen] at hp
          intro n
          induction n with
          | zero => intro k₀; simp
          | succ n ih =>
            intro k₀
            constructor
            · have hk : k₀ + 22 * ((n + 1 : ℕ) : ℤ) = (k₀ + 22 * (n : ℤ)) + 22 := by omega
              rw [hk, h22, (ih k₀).1]; push_cast; ring
            · have hk : (k₀ - 22 * ((n + 1 : ℕ) : ℤ)) + 22 = k₀ - 22 * (n : ℤ) := by omega
              have hst := h22 (k₀ - 22 * ((n + 1 : ℕ) : ℤ))
              rw [hk, (ih k₀).2] at hst
              have hcast : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; rfl
              rw [hcast]; linarith
        rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
        · push_cast at hm; rw [(hnat n k).1]; linarith
        · have h := (hnat n k).2
          have hk : k + 22 * -(n : ℤ) = k - 22 * (n : ℤ) := by omega
          rw [hk, h]; push_cast at hm ⊢; linarith
      exact hNoTauInOpen j (k + 22 * m) s hs hs_tau
    · exact hNoTauInOpen j k₁ s hs hk₁

  have hProjPoly : ProjectsPolygonalWith V mirrorConwayDiagram τ_P :=
    ⟨by dsimp only [V]; omega, hSingleBool, hEdgesNonZero, hClause4, hMonoTauP, hPerTauP,
      hNonIntTauP, hClause8, hClause9, hCrossingsP⟩

  
  have hRayLo : τ_P 1 + 3 < (k_ray : ℝ) := by
    obtain ⟨hfl1, _, hfr1_hi⟩ := hFloorFrac 1
    have hfl1_R : (Int.floor (τ_P 1) : ℝ) =
        (Int.floor ((τ 1 - θ₀) / h_N) : ℝ) + (q_sh : ℝ) * (N : ℝ) := by exact_mod_cast hfl1
    have h1_le : (Int.floor ((τ 1 - θ₀) / h_N) : ℝ) ≤ (τ 1 - θ₀) / h_N := Int.floor_le _
    have hmray_hi : (t_mid - θ₀) / h_N < (m_ray : ℝ) + 1 := Int.lt_floor_add_one _
    have hgap_arc1 : 8 < (t_mid - τ 1) / h_N := by
      refine (lt_div_iff₀ hh_pos).mpr ?_
      dsimp only [t_mid]
      linarith [hArc1, hB_darc]
    have hdiff1 : (t_mid - θ₀) / h_N - (τ 1 - θ₀) / h_N = (t_mid - τ 1) / h_N := by ring
    linarith [hk_ray_real]

  have hRayHi : (k_ray : ℝ) + 3 < τ_P 2 := by
    obtain ⟨hfl2, hfr2_lo, _⟩ := hFloorFrac 2
    have hfl2_R : (Int.floor (τ_P 2) : ℝ) =
        (Int.floor ((τ 2 - θ₀) / h_N) : ℝ) + (q_sh : ℝ) * (N : ℝ) := by exact_mod_cast hfl2
    have hmray_le : (m_ray : ℝ) ≤ (t_mid - θ₀) / h_N := Int.floor_le _
    have h2_hi : (τ 2 - θ₀) / h_N < (Int.floor ((τ 2 - θ₀) / h_N) : ℝ) + 1 :=
      Int.lt_floor_add_one _
    have hgap_arc2 : 8 < (τ 2 - t_mid) / h_N := by
      refine (lt_div_iff₀ hh_pos).mpr ?_
      dsimp only [t_mid]
      linarith [hArc2, hB_darc]
    have hdiff2 : (τ 2 - θ₀) / h_N - (t_mid - θ₀) / h_N = (τ 2 - t_mid) / h_N := by ring
    linarith [hk_ray_real]

  let η_ray : ℝ := min (vy_min * h_N / 96) η_strip
  have hη_ray_pos : 0 < η_ray := lt_min (by positivity) hη_pos
  have hη_ray_le_strip : η_ray ≤ η_strip := min_le_right _ _
  have hη_ray_lt_48 : η_ray < vy_min * h_N / 48 := by
    have hle : η_ray ≤ vy_min * h_N / 96 := min_le_left _ _
    have hpos : 0 < vy_min * h_N := mul_pos hvy_pos hh_pos
    linarith

  let p_top : ℝ × ℝ := projXY (plCurve V (k_ray : ℝ))
  let p_bot : ℝ × ℝ := projXY (plCurve V ((k_ray : ℝ) + 1))
  let θ_top : ℝ := θ₀ + (m_ray : ℝ) * h_N
  let θ_bot : ℝ := θ₀ + ((m_ray + 1 : ℤ) : ℝ) * h_N

  have hp_top_eq : p_top = f θ_top := by
    dsimp only [p_top]
    rw [hk_ray_real]
    have hsh : (m_ray : ℝ) + (q_sh : ℝ) * (N : ℝ) =
        ((m_ray : ℝ) + 0) + (q_sh : ℝ) * (N : ℝ) := by ring
    rw [hsh, hPL_per, hPL_eval m_ray 0 le_rfl zero_le_one]
    simp only [sub_zero, one_smul, zero_smul, add_zero]
    rfl

  have hp_bot_eq : p_bot = f θ_bot := by
    dsimp only [p_bot]
    rw [hk_ray_real]
    have hsh : (m_ray : ℝ) + (q_sh : ℝ) * (N : ℝ) + 1 =
        ((m_ray : ℝ) + 1) + (q_sh : ℝ) * (N : ℝ) := by ring
    rw [hsh, hPL_per, hPL_eval m_ray 1 zero_le_one le_rfl]
    simp only [sub_self, zero_smul, one_smul, zero_add]
    rfl

  have hθ_top_le_mid : θ_top ≤ t_mid := by
    have hm := (le_div_iff₀ hh_pos).mp (Int.floor_le ((t_mid - θ₀) / h_N))
    dsimp only [θ_top]; linarith
  have hmid_lt_θ_bot : t_mid < θ_bot := by
    have hm := (div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one ((t_mid - θ₀) / h_N))
    dsimp only [θ_bot]; push_cast; linarith
  have hθ_bot_sub_top : θ_bot - θ_top = h_N := by dsimp only [θ_top, θ_bot]; push_cast; ring
  have hθ_top_in : θ_top ∈ Set.Icc (t_mid - δ_arc) (t_mid + δ_arc) :=
    ⟨by linarith [hB_darc], by linarith⟩
  have hθ_bot_in : θ_bot ∈ Set.Icc (t_mid - δ_arc) (t_mid + δ_arc) :=
    ⟨by linarith, by linarith [hB_darc]⟩

  have hp_top_y : η_ray < p_top.2 := by
    have hav := hAvoidMid m_ray
    have hdiff : θ₀ + (m_ray : ℝ) * h_N - t_mid = -(t_mid - θ_top) := by
      dsimp only [θ_top]; ring
    rw [hdiff, abs_neg, abs_of_nonneg (by linarith)] at hav
    have hmvt := hSouthMVT θ_top t_mid hθ_top_in.1 hθ_top_le_mid (by linarith)
    have hmid_y : (f t_mid).2 = 0 := by change (projXY (K.curve t_mid)).2 = 0; rw [hMid0]
    rw [hmid_y, ← hp_top_eq] at hmvt
    have hmul : vy_min * (h_N / 48) ≤ vy_min * (t_mid - θ_top) :=
      mul_le_mul_of_nonneg_left hav (le_of_lt hvy_pos)
    linarith

  have hp_bot_y : p_bot.2 < -η_ray := by
    have hav := hAvoidMid (m_ray + 1)
    have hdiff : θ₀ + ((m_ray + 1 : ℤ) : ℝ) * h_N - t_mid = θ_bot - t_mid := rfl
    rw [hdiff, abs_of_nonneg (by linarith)] at hav
    have hmvt := hSouthMVT t_mid θ_bot (by linarith) (le_of_lt hmid_lt_θ_bot) hθ_bot_in.2
    have hmid_y : (f t_mid).2 = 0 := by change (projXY (K.curve t_mid)).2 = 0; rw [hMid0]
    rw [hmid_y, ← hp_bot_eq] at hmvt
    have hmul : vy_min * (h_N / 48) ≤ vy_min * (θ_bot - t_mid) :=
      mul_le_mul_of_nonneg_left hav (le_of_lt hvy_pos)
    linarith

  have hEastDisj : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      let q := (1 - α) • p_top + α • p_bot
      q.2 ∈ Set.Icc (-η_ray) η_ray →
      ∀ x : ℝ, q.1 < x → (x, q.2) ∉ projXY '' plPolyImage V := by
    intro α hα q hq_in x hx_gt hMem
    rcases hMem with ⟨y_pt, ⟨t_pt, ht_pt, rfl⟩, hy_eq⟩
    let m₀ : ℤ := Int.floor t_pt
    let β : ℝ := t_pt - (m₀ : ℝ)
    have hβ0 : 0 ≤ β := sub_nonneg.mpr (Int.floor_le t_pt)
    have hβ1 : β ≤ 1 := by linarith [Int.lt_floor_add_one t_pt]
    let θ_star : ℝ := θ₀ + t_pt * h_N
    have hptop_x : |p_top.1| < r_loc / 2 := by rw [hp_top_eq]; exact (hSouth θ_top hθ_top_in).2
    have hpbot_x : |p_bot.1| < r_loc / 2 := by rw [hp_bot_eq]; exact (hSouth θ_bot hθ_bot_in).2
    rw [abs_lt] at hptop_x hpbot_x
    have hq_x_gt : -r_loc / 2 < q.1 := by
      have hq1 : q.1 = (1 - α) * p_top.1 + α * p_bot.1 := rfl
      rw [hq1]
      rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
      · simp; linarith
      · have hp1 : -r_loc / 2 ≤ p_top.1 := by linarith [hptop_x.1]
        have hp2 : -r_loc / 2 < p_bot.1 := by linarith [hpbot_x.1]
        have h1 : (1 - α) * (-r_loc / 2) ≤ (1 - α) * p_top.1 :=
          mul_le_mul_of_nonneg_left hp1 (by linarith [hα.2])
        have h2 : α * (-r_loc / 2) < α * p_bot.1 :=
          mul_lt_mul_of_pos_left hp2 hα_pos
        linarith
    have hf_star_approx : ‖(x, q.2) - f θ_star‖ ≤ M₁ * h_N := by
      rw [← hy_eq]; exact hPL_approx t_pt
    have hf_star_x_err : |x - (f θ_star).1| ≤ M₁ * h_N :=
      (norm_fst_le ((x, q.2) - f θ_star)).trans hf_star_approx
    have hf_star_y_err : |q.2 - (f θ_star).2| ≤ M₁ * h_N :=
      (norm_snd_le ((x, q.2) - f θ_star)).trans hf_star_approx
    rw [abs_le] at hf_star_x_err hf_star_y_err
    have hf_star_y_54 : -(5 / 4) * η_strip ≤ (f θ_star).2 ∧ (f θ_star).2 ≤ (5 / 4) * η_strip :=
      ⟨by linarith [hq_in.1, hη_ray_le_strip, hB_eta],
       by linarith [hq_in.2, hη_ray_le_strip, hB_eta]⟩
    have hf_star_x_lo : -r_loc ≤ (f θ_star).1 := by linarith [hB_rloc, hr_pos]

    let q_mod : ℤ := Int.floor (θ_star / (2 * Real.pi))
    let s_star : ℝ := θ_star - (q_mod : ℝ) * (2 * Real.pi)
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hs_star_in : s_star ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
      refine ⟨?_, ?_⟩
      · have := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (θ_star / (2 * Real.pi)))
        dsimp only [s_star, q_mod]; linarith
      · have := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (θ_star / (2 * Real.pi)))
        dsimp only [s_star, q_mod]; linarith
    have hf_per1 : ∀ u, f (u + 2 * Real.pi) = f u := fun u => congrArg projXY (K.periodic u)
    have hf_s_star : f s_star = f θ_star := by
      have h := hPerGen f hf_per1 s_star q_mod
      have hcan : s_star + (q_mod : ℝ) * (2 * Real.pi) = θ_star := by dsimp only [s_star]; ring
      rw [hcan] at h; exact h.symm
    obtain ⟨m', hm'_in⟩ := hRayIso s_star hs_star_in
      ⟨by change -2 * η_strip ≤ (f s_star).2; rw [hf_s_star]; linarith [hf_star_y_54.1, hη_pos],
       by change (f s_star).2 ≤ 2 * η_strip; rw [hf_s_star]; linarith [hf_star_y_54.2, hη_pos]⟩
      (by change -r_loc ≤ (f s_star).1; rw [hf_s_star]; exact hf_star_x_lo)

    let m : ℤ := m₀ + (m' - q_mod) * (N : ℤ)
    let θ_tilde : ℝ := s_star + (m' : ℝ) * (2 * Real.pi)
    let θ_a : ℝ := θ₀ + (m : ℝ) * h_N
    let θ_b : ℝ := θ₀ + ((m + 1 : ℤ) : ℝ) * h_N
    have hθ_tilde_eq : θ_tilde = θ₀ + ((m : ℝ) + β) * h_N := by
      dsimp only [θ_tilde, s_star, θ_star, m, β]
      rw [← hNh]; push_cast; ring
    have hf_tilde : f θ_tilde = f θ_star := by
      dsimp only [θ_tilde]; rw [hPerGen f hf_per1, hf_s_star]
    have hxy_ab : (x, q.2) = (1 - β) • f θ_a + β • f θ_b := by
      have ht_eq : t_pt = (m₀ : ℝ) + β := by dsimp only [β]; ring
      have hcurve_t := hPL_eval m₀ β hβ0 hβ1
      rw [← ht_eq] at hcurve_t
      have hprojXY_lin : ∀ (γ : ℝ) (p₁ p₂ : R3),
          projXY ((1 - γ) • p₁ + γ • p₂) = (1 - γ) • projXY p₁ + γ • projXY p₂ := by
        intro γ p₁ p₂; ext <;> simp [projXY]
      have hxy_m₀ : (x, q.2) =
          (1 - β) • f (θ₀ + (m₀ : ℝ) * h_N) + β • f (θ₀ + ((m₀ + 1 : ℤ) : ℝ) * h_N) := by
        rw [← hy_eq, hcurve_t, hprojXY_lin]
        rfl
      have hfa : f θ_a = f (θ₀ + (m₀ : ℝ) * h_N) := by
        have harg : θ_a = (θ₀ + (m₀ : ℝ) * h_N) + ((m' - q_mod : ℤ) : ℝ) * (2 * Real.pi) := by
          dsimp only [θ_a, m]; rw [← hNh]; push_cast; ring
        rw [harg, hPerGen f hf_per1]
      have hfb : f θ_b = f (θ₀ + ((m₀ + 1 : ℤ) : ℝ) * h_N) := by
        have harg : θ_b =
            (θ₀ + ((m₀ + 1 : ℤ) : ℝ) * h_N) + ((m' - q_mod : ℤ) : ℝ) * (2 * Real.pi) := by
          dsimp only [θ_b, m]; rw [← hNh]; push_cast; ring
        rw [harg, hPerGen f hf_per1]
      rw [hfa, hfb]; exact hxy_m₀

    have hθa_le_tilde : θ_a ≤ θ_tilde := by
      rw [hθ_tilde_eq]; dsimp only [θ_a]
      have := mul_nonneg hβ0 (le_of_lt hh_pos)
      linarith
    have htilde_le_θb : θ_tilde ≤ θ_b := by
      rw [hθ_tilde_eq]; dsimp only [θ_b]; push_cast
      have := mul_nonneg (by linarith : 0 ≤ 1 - β) (le_of_lt hh_pos)
      linarith
    have hθb_sub_θa : θ_b - θ_a = h_N := by dsimp only [θ_a, θ_b]; push_cast; ring

    have hθa_lo : t_mid - δ_arc ≤ θ_a := by
      by_contra hlt
      push Not at hlt
      have hm'_lo : t_mid - δ_arc < θ_tilde := hm'_in.1
      have hdist : |θ_tilde - (t_mid - δ_arc)| ≤ h_N := by
        rw [abs_le]; constructor <;> linarith [hm'_lo, hθa_le_tilde, htilde_le_θb, hθb_sub_θa]
      have hlip_y : |(f θ_tilde).2 - (f (t_mid - δ_arc)).2| ≤ M₁ * h_N :=
        (norm_snd_le (f θ_tilde - f (t_mid - δ_arc))).trans
          ((hf_lip (t_mid - δ_arc) θ_tilde).trans (mul_le_mul_of_nonneg_left hdist (by linarith)))
      rw [abs_le] at hlip_y
      have htop_y : 2 * η_strip < (f (t_mid - δ_arc)).2 := hTop_al
      rw [hf_tilde] at hlip_y
      linarith [hf_star_y_54.2, hB_eta, hη_pos]

    have hθb_hi : θ_b ≤ t_mid + δ_arc := by
      by_contra hgt
      push Not at hgt
      have hm'_hi : θ_tilde < t_mid + δ_arc := hm'_in.2
      have hdist : |θ_tilde - (t_mid + δ_arc)| ≤ h_N := by
        rw [abs_le]; constructor <;> linarith [hm'_hi, hθa_le_tilde, htilde_le_θb, hθb_sub_θa]
      have hlip_y : |(f θ_tilde).2 - (f (t_mid + δ_arc)).2| ≤ M₁ * h_N :=
        (norm_snd_le (f θ_tilde - f (t_mid + δ_arc))).trans
          ((hf_lip (t_mid + δ_arc) θ_tilde).trans (mul_le_mul_of_nonneg_left hdist (by linarith)))
      rw [abs_le] at hlip_y
      have hbot_y : (f (t_mid + δ_arc)).2 < -2 * η_strip := hBot_al
      rw [hf_tilde] at hlip_y
      linarith [hf_star_y_54.1, hB_eta, hη_pos]

    have hm_eq_mray : m = m_ray := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hm1_le : (m + 1 : ℤ) ≤ m_ray := by omega
        have hθb_le_top : θ_b ≤ θ_top := by
          dsimp only [θ_b, θ_top]
          have hcast : ((m + 1 : ℤ) : ℝ) ≤ (m_ray : ℝ) := by exact_mod_cast hm1_le
          have := mul_le_mul_of_nonneg_right hcast (le_of_lt hh_pos)
          linarith
        have hya_ge : p_top.2 ≤ (f θ_a).2 := by
          have hmvt := hSouthMVT θ_a θ_top hθa_lo
            ((hθa_le_tilde.trans htilde_le_θb).trans hθb_le_top) hθ_top_in.2
          have hnonneg : 0 ≤ vy_min * (θ_top - θ_a) :=
            mul_nonneg (le_of_lt hvy_pos)
              (sub_nonneg.mpr ((hθa_le_tilde.trans htilde_le_θb).trans hθb_le_top))
          rw [← hp_top_eq] at hmvt
          linarith
        have hyb_ge : p_top.2 ≤ (f θ_b).2 := by
          have hmvt := hSouthMVT θ_b θ_top (hθa_lo.trans (hθa_le_tilde.trans htilde_le_θb))
            hθb_le_top hθ_top_in.2
          have hnonneg : 0 ≤ vy_min * (θ_top - θ_b) :=
            mul_nonneg (le_of_lt hvy_pos) (sub_nonneg.mpr hθb_le_top)
          rw [← hp_top_eq] at hmvt
          linarith
        have hq2_eq : q.2 = (1 - β) * (f θ_a).2 + β * (f θ_b).2 := congrArg Prod.snd hxy_ab
        have hq2_ge : p_top.2 ≤ q.2 := by
          rw [hq2_eq]
          calc p_top.2 = (1 - β) * p_top.2 + β * p_top.2 := by ring
            _ ≤ (1 - β) * (f θ_a).2 + β * (f θ_b).2 := add_le_add
                (mul_le_mul_of_nonneg_left hya_ge (by linarith))
                (mul_le_mul_of_nonneg_left hyb_ge hβ0)
        linarith [hq_in.2, hp_top_y]
      · have hmray1_le : (m_ray + 1 : ℤ) ≤ m := by omega
        have hbot_le_θa : θ_bot ≤ θ_a := by
          dsimp only [θ_bot, θ_a]
          have hcast : ((m_ray + 1 : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmray1_le
          have := mul_le_mul_of_nonneg_right hcast (le_of_lt hh_pos)
          linarith
        have hya_le : (f θ_a).2 ≤ p_bot.2 := by
          have hmvt := hSouthMVT θ_bot θ_a hθ_bot_in.1 hbot_le_θa
            ((hθa_le_tilde.trans htilde_le_θb).trans hθb_hi)
          have hnonneg : 0 ≤ vy_min * (θ_a - θ_bot) :=
            mul_nonneg (le_of_lt hvy_pos) (sub_nonneg.mpr hbot_le_θa)
          rw [← hp_bot_eq] at hmvt
          linarith
        have hyb_le : (f θ_b).2 ≤ p_bot.2 := by
          have hmvt := hSouthMVT θ_bot θ_b hθ_bot_in.1
            (hbot_le_θa.trans (hθa_le_tilde.trans htilde_le_θb)) hθb_hi
          have hnonneg : 0 ≤ vy_min * (θ_b - θ_bot) :=
            mul_nonneg (le_of_lt hvy_pos)
              (sub_nonneg.mpr (hbot_le_θa.trans (hθa_le_tilde.trans htilde_le_θb)))
          rw [← hp_bot_eq] at hmvt
          linarith
        have hq2_eq : q.2 = (1 - β) * (f θ_a).2 + β * (f θ_b).2 := congrArg Prod.snd hxy_ab
        have hq2_le : q.2 ≤ p_bot.2 := by
          rw [hq2_eq]
          calc (1 - β) * (f θ_a).2 + β * (f θ_b).2
              ≤ (1 - β) * p_bot.2 + β * p_bot.2 := add_le_add
                (mul_le_mul_of_nonneg_left hya_le (by linarith))
                (mul_le_mul_of_nonneg_left hyb_le hβ0)
            _ = p_bot.2 := by ring
        linarith [hq_in.1, hp_bot_y]

    have hfa_top : f θ_a = p_top := by
      dsimp only [θ_a]; rw [hm_eq_mray, hp_top_eq]
    have hfb_bot : f θ_b = p_bot := by
      dsimp only [θ_b]; rw [hm_eq_mray, hp_bot_eq]
    rw [hfa_top, hfb_bot] at hxy_ab
    have hy_rel : (1 - α) * p_top.2 + α * p_bot.2 = (1 - β) * p_top.2 + β * p_bot.2 :=
      congrArg Prod.snd hxy_ab
    have hprod_eq : (β - α) * (p_bot.2 - p_top.2) = 0 := by linarith
    have hdiff_ne : p_bot.2 - p_top.2 ≠ 0 := by linarith [hp_bot_y, hp_top_y, hη_ray_pos]
    have hβα : β = α := sub_eq_zero.mp ((mul_eq_zero.mp hprod_eq).resolve_right hdiff_ne)
    have hx_rel : x = (1 - β) * p_top.1 + β * p_bot.1 := congrArg Prod.fst hxy_ab
    rw [hβα] at hx_rel
    have hq1_def : q.1 = (1 - α) * p_top.1 + α * p_bot.1 := rfl
    linarith

  exact ⟨N, θ₀, τ_P, k_ray, η_ray, hN_min, hN_100, hProjPoly, hGap8,
    hRayLo, hRayHi, hη_ray_pos, hp_bot_y, hp_top_y, hEastDisj⟩

