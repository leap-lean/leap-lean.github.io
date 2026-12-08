import ChallengeDeps
import Mathlib
import Submission.Defs.TraceSibling.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem f6b_rin16_homotopy_and_crossings : RBGGaussHomotopyInv →
    ∀ (B_init R_in : Knot),
      B_init.curve = smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ) →
      IsInnerRLongitude R_in →
      Disjoint (Set.range B_init.curve) rInTorus3 →
      gaussLinking B_init.curve R_in.curve =
        gaussLinking (smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ))
          (smoothCornerRound f6bRin16Verts (1 / 4096 : ℝ)) ∧
      ∃ crs : List (ℕ × ℕ × ℤ),
        f6bPolygonalCrossSpec frame6BlueVerts f6bRin16Verts (1 / 4096 : ℝ) crs ∧
        (crs.map (fun c => c.2.2)).sum = 2 :=
by
  intro hGauss B_init R_in hB6 hRin hB_rin
  have hq0 : ∀ q : ℤ × ℤ × ℤ, q256ToR3 q 0 = (q.1 : ℝ) / 256 := fun _ => rfl
  have hq1 : ∀ q : ℤ × ℤ × ℤ, q256ToR3 q 1 = (q.2.1 : ℝ) / 256 := fun _ => rfl
  have hq2 : ∀ q : ℤ × ℤ × ℤ, q256ToR3 q 2 = (q.2.2 : ℝ) / 256 := fun _ => rfl
  
  
  
  have hSymmSm : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    unfold symmStep
    exact ((Real.smoothTransition.contDiff.add contDiff_const).sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2
  have hSymmBounds : ∀ x : ℝ, 0 ≤ symmStep x ∧ symmStep x ≤ 1 := by
    intro x
    unfold symmStep
    have h1 := Real.smoothTransition.nonneg x
    have h2 := Real.smoothTransition.le_one x
    have h3 := Real.smoothTransition.nonneg (1 - x)
    have h4 := Real.smoothTransition.le_one (1 - x)
    constructor <;> linarith
  have hSymmSym : ∀ x : ℝ, symmStep (1 - x) = 1 - symmStep x := by
    intro x
    unfold symmStep
    have h11 : 1 - (1 - x) = x := by ring
    rw [h11]
    ring
  have hSymmOne : ∀ x : ℝ, 1 ≤ x → symmStep x = 1 := by
    intro x hx
    unfold symmStep
    rw [Real.smoothTransition.one_of_one_le hx,
        Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  have hSymmHalf : ∀ x : ℝ, 1 / 2 ≤ x → 1 / 2 ≤ symmStep x := by
    intro x hx
    unfold symmStep
    have hmono : Real.smoothTransition (1 - x) ≤ Real.smoothTransition x :=
      Real.smoothTransition.monotone (by linarith)
    linarith
  let ψ : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
  have hψ_sm : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun σ : ℝ => 2 * symmStep ((σ + 1) / 2) - 1)
    exact (contDiff_const.mul (hSymmSm.comp ((contDiff_id.add contDiff_const).div_const 2))).sub
      contDiff_const
  have hψ_odd : ∀ σ : ℝ, ψ (-σ) = -ψ σ := by
    intro σ
    dsimp [ψ]
    have harg : (-σ + 1) / 2 = 1 - (σ + 1) / 2 := by ring
    rw [harg, hSymmSym]
    ring
  have hψ_le : ∀ σ : ℝ, ψ σ ≤ 1 := by
    intro σ
    dsimp [ψ]
    have := (hSymmBounds ((σ + 1) / 2)).2
    linarith
  have hψ_one : ∀ σ : ℝ, 1 ≤ σ → ψ σ = 1 := by
    intro σ hσ
    dsimp [ψ]
    rw [hSymmOne _ (by linarith)]
    norm_num
  have hψ_nonneg : ∀ σ : ℝ, 0 ≤ σ → 0 ≤ ψ σ := by
    intro σ hσ
    dsimp [ψ]
    have := hSymmHalf ((σ + 1) / 2) (by linarith)
    linarith
  have hUnitDeriv : ∀ w : ℝ, HasDerivAt smoothAbsUnit (ψ w) w := by
    intro w
    unfold smoothAbsUnit
    have hcont : Continuous ψ := hψ_sm.continuous
    exact (intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable (-1) w)
      (hcont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds w))
      hcont.continuousAt).const_add 1
  have hUnitDiff : Differentiable ℝ smoothAbsUnit := fun w => (hUnitDeriv w).differentiableAt
  have hUnitDerivEq : deriv smoothAbsUnit = ψ := funext fun w => (hUnitDeriv w).deriv
  have hUnitSm : ContDiff ℝ (⊤ : ℕ∞) smoothAbsUnit := by
    rw [contDiff_infty]
    intro m
    induction m with
    | zero => exact contDiff_zero.mpr hUnitDiff.continuous
    | succ m _ =>
        rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
        refine ⟨hUnitDiff, ?_, ?_⟩
        · intro htop
          exact False.elim (WithTop.coe_ne_top htop)
        · rw [hUnitDerivEq]
          exact hψ_sm.of_le (by simp)
  have hUnitNegOne : smoothAbsUnit (-1) = 1 := by
    unfold smoothAbsUnit
    rw [intervalIntegral.integral_same, add_zero]
  have hUnitEven : ∀ w : ℝ, smoothAbsUnit (-w) = smoothAbsUnit w := by
    let E : ℝ → ℝ := fun w => smoothAbsUnit (-w) - smoothAbsUnit w
    have hEDeriv : ∀ w : ℝ, HasDerivAt E 0 w := by
      intro w
      have h1 : HasDerivAt (fun x => smoothAbsUnit (-x)) (ψ (-w) * (-1)) w :=
        (hUnitDeriv (-w)).comp w (hasDerivAt_id w).neg
      have h2 := h1.sub (hUnitDeriv w)
      convert h2 using 1
      have := hψ_odd w
      linarith
    intro w
    have hEq := is_const_of_deriv_eq_zero
      (fun x => (hEDeriv x).differentiableAt)
      (fun x => (hEDeriv x).deriv) w 0
    have hE0 : E 0 = 0 := by dsimp [E]; simp
    have hw : E w = 0 := hEq.trans hE0
    dsimp [E] at hw
    linarith
  have hUnitPosOne : smoothAbsUnit 1 = 1 := by
    have h := hUnitEven 1
    rw [hUnitNegOne] at h
    exact h.symm
  have hUnitEqAndGe : (∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w) ∧
      (∀ w : ℝ, |w| ≤ smoothAbsUnit w) := by
    let g : ℝ → ℝ := fun w => w - smoothAbsUnit w
    have hgDeriv : ∀ w : ℝ, HasDerivAt g (1 - ψ w) w :=
      fun w => (hasDerivAt_id w).sub (hUnitDeriv w)
    have hgDiff : Differentiable ℝ g := fun w => (hgDeriv w).differentiableAt
    have hgMono : Monotone g :=
      monotone_of_deriv_nonneg hgDiff (fun w => by
        rw [(hgDeriv w).deriv]
        linarith [hψ_le w])
    have hgAnti : AntitoneOn g (Set.Ici 1) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 1) hgDiff.continuous.continuousOn
        hgDiff.differentiableOn (fun x hx => by
          have hx1 : 1 ≤ x := interior_subset hx
          rw [(hgDeriv x).deriv, hψ_one x hx1]
          norm_num)
    have hg1 : g 1 = 0 := by dsimp [g]; rw [hUnitPosOne]; ring
    have hEqGe1 : ∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w := by
      intro w hw
      have hle : g w ≤ g 1 := hgAnti (le_rfl : (1 : ℝ) ≤ 1) hw hw
      have hge : g 1 ≤ g w := hgMono hw
      have hgw : g w = 0 := by linarith
      dsimp [g] at hgw
      linarith
    have hGeId : ∀ w : ℝ, w ≤ smoothAbsUnit w := by
      intro w
      by_cases hw : 1 ≤ w
      · linarith [hEqGe1 w hw]
      · have hle : g w ≤ g 1 := hgMono (le_of_not_ge hw)
        dsimp [g] at hle
        linarith
    refine ⟨hEqGe1, ?_⟩
    intro w
    exact abs_le.mpr ⟨by have := hGeId (-w); rw [hUnitEven] at this; linarith, hGeId w⟩
  have hUnitLeOne : ∀ w : ℝ, |w| ≤ 1 → smoothAbsUnit w ≤ 1 := by
    have hMono0 : MonotoneOn smoothAbsUnit (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) hUnitDiff.continuous.continuousOn
        hUnitDiff.differentiableOn (fun x hx => by
          have hx0 : 0 ≤ x := interior_subset hx
          rw [(hUnitDeriv x).deriv]
          exact hψ_nonneg x hx0)
    intro w hw
    have hEqAbs : smoothAbsUnit (|w|) = smoothAbsUnit w := by
      rcases le_total 0 w with hw0 | hw0
      · rw [abs_of_nonneg hw0]
      · rw [abs_of_nonpos hw0, hUnitEven]
    rw [← hEqAbs, ← hUnitPosOne]
    exact hMono0 (abs_nonneg w) (by norm_num) hw
  let ε₀ : ℝ := 1 / 4096
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; norm_num
  have hAbsEq : ∀ u : ℝ, smoothAbs ε₀ u = ε₀ * smoothAbsUnit (u / ε₀) := by
    intro u
    unfold smoothAbs
    split_ifs with hle
    · linarith
    · rfl
  have hAbsSm : ContDiff ℝ (⊤ : ℕ∞) (smoothAbs ε₀) := by
    have hfun : smoothAbs ε₀ = fun u : ℝ => ε₀ * smoothAbsUnit (u / ε₀) := funext hAbsEq
    rw [hfun]
    exact contDiff_const.mul (hUnitSm.comp (contDiff_id.div_const ε₀))
  have hAbsPos : ∀ u : ℝ, ε₀ ≤ u → smoothAbs ε₀ u = u := by
    intro u hu
    rw [hAbsEq, hUnitEqAndGe.1 (u / ε₀) ((one_le_div hε₀_pos).mpr hu)]
    exact mul_div_cancel₀ u (ne_of_gt hε₀_pos)
  have hAbsNeg : ∀ u : ℝ, u ≤ -ε₀ → smoothAbs ε₀ u = -u := by
    intro u hu
    rw [hAbsEq]
    have hneg : -(u / ε₀) = (-u) / ε₀ := by ring
    rw [← hUnitEven (u / ε₀), hneg,
        hUnitEqAndGe.1 ((-u) / ε₀) ((one_le_div hε₀_pos).mpr (by linarith))]
    have := mul_div_cancel₀ (-u) (ne_of_gt hε₀_pos)
    linarith
  have hAbsLower : ∀ u : ℝ, |u| ≤ smoothAbs ε₀ u := by
    intro u
    rw [hAbsEq]
    have h1 := mul_le_mul_of_nonneg_left (hUnitEqAndGe.2 (u / ε₀)) hε₀_pos.le
    rwa [abs_div, abs_of_pos hε₀_pos, mul_div_cancel₀ |u| (ne_of_gt hε₀_pos)] at h1
  have hAbsHalf : ∀ u : ℝ, |u| ≤ 1 / 2 → smoothAbs ε₀ u ≤ 1 / 2 := by
    intro u hu
    rcases le_or_gt |u| ε₀ with hsmall | hbig
    · rw [hAbsEq]
      have hw : |u / ε₀| ≤ 1 := by
        rw [abs_div, abs_of_pos hε₀_pos]
        exact (div_le_one hε₀_pos).mpr hsmall
      have h1 := mul_le_mul_of_nonneg_left (hUnitLeOne (u / ε₀) hw) hε₀_pos.le
      dsimp [ε₀] at h1 ⊢
      linarith
    · rw [lt_abs] at hbig
      have hu_pair := abs_le.mp hu
      rcases hbig with hpos | hneg
      · rw [hAbsPos u hpos.le]
        exact hu_pair.2
      · rw [hAbsNeg u (by linarith)]
        linarith

  
  
  
  have hLenRin : f6bRin16Verts.length = 16 := by
    unfold f6bRin16Verts; rw [List.length_map]; rfl
  have hLenRinQ : f6bRin16Q256.length = 16 := rfl
  have hRinGet : ∀ (m : ℕ) (hm : m < f6bRin16Verts.length),
      f6bRin16Verts[m]'hm = q256ToR3 (f6bRin16Q256.getD m (0, 0, 0)) := by
    intro m hm
    have hm16 : m < f6bRin16Q256.length := by rw [hLenRinQ]; rw [hLenRin] at hm; exact hm
    change (f6bRin16Q256.map q256ToR3)[m]'(by rw [List.length_map]; exact hm16) =
      q256ToR3 (f6bRin16Q256.getD m (0, 0, 0))
    rw [List.getElem_map, List.getD_eq_getElem _ _ hm16]
  let V16 : ℕ → R3 := fun m => q256ToR3 (f6bRin16Q256.getD m (0, 0, 0))
  let s16 : ℝ → ℝ := fun θ => (16 : ℝ) * θ / (2 * Real.pi)
  let idx16 : ℤ → ℕ := fun m => (m % 16).toNat
  have hIdxLt : ∀ m : ℤ, idx16 m < 16 := by
    intro m
    dsimp [idx16]
    have h0 : 0 ≤ m % 16 := Int.emod_nonneg m (by norm_num)
    have h1 : m % 16 < 16 := Int.emod_lt_of_pos m (by norm_num)
    omega
  have hIdxSucc : ∀ m : ℤ, idx16 (m + 1) = (idx16 m + 1) % 16 := by
    intro m
    dsimp [idx16]
    have h0 : 0 ≤ m % 16 := Int.emod_nonneg m (by norm_num)
    have hcast : ((m % 16).toNat : ℤ) = m % 16 := Int.toNat_of_nonneg h0
    have hmod : (m + 1) % 16 = ((((m % 16).toNat + 1) % 16 : ℕ) : ℤ) := by
      rw [Int.add_emod, ← hcast]
      norm_cast
    rw [hmod, Int.toNat_natCast]
  let F_cell : ℤ → ℝ → R3 := fun k θ =>
    let r := idx16 k
    let vp := V16 ((r + 15) % 16)
    let vc := V16 r
    let vn := V16 ((r + 1) % 16)
    let u := s16 θ - (k : ℝ)
    vc + (u / 2) • ((vc - vp) + (vn - vc)) + (smoothAbs ε₀ u / 2) • ((vn - vc) - (vc - vp))
  have hCellSm : ∀ k : ℤ, ContDiff ℝ (⊤ : ℕ∞) (F_cell k) := by
    intro k
    dsimp [F_cell]
    have hs_sm : ContDiff ℝ (⊤ : ℕ∞) s16 :=
      (contDiff_const.mul contDiff_id).div_const (2 * Real.pi)
    have hu_sm : ContDiff ℝ (⊤ : ℕ∞) (fun θ => s16 θ - (k : ℝ)) :=
      hs_sm.sub contDiff_const
    exact (contDiff_const.add ((hu_sm.div_const 2).smul contDiff_const)).add
      (((hAbsSm.comp hu_sm).div_const 2).smul contDiff_const)
  let γ_rin : ℝ → R3 := smoothCornerRound f6bRin16Verts ε₀
  have hGammaEqCell : ∀ θ : ℝ,
      γ_rin θ = F_cell (Int.floor (s16 θ + 1 / 2)) θ := by
    intro θ
    dsimp only [γ_rin]
    unfold smoothCornerRound
    have hne : f6bRin16Verts.length ≠ 0 := by rw [hLenRin]; decide
    split_ifs with h0
    · exact False.elim (hne h0)
    · dsimp only []
      have hs_eq : (f6bRin16Verts.length : ℝ) * θ / (2 * Real.pi) = s16 θ := by
        rw [hLenRin]; rfl
      set k : ℤ := Int.floor ((f6bRin16Verts.length : ℝ) * θ / (2 * Real.pi) + 1 / 2)
      have hk_eq : k = Int.floor (s16 θ + 1 / 2) := by rw [← hs_eq]
      have hidx_eq : (k % (f6bRin16Verts.length : ℤ)).toNat = idx16 k := by
        rw [hLenRin]; rfl
      have hr_lt : idx16 k < 16 := hIdxLt k
      have hv_prev : f6bRin16Verts[((k % (f6bRin16Verts.length : ℤ)).toNat + f6bRin16Verts.length - 1) %
          f6bRin16Verts.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hne)) =
          V16 ((idx16 k + 15) % 16) := by
        rw [hRinGet]; rfl
      have hv_curr : f6bRin16Verts[(k % (f6bRin16Verts.length : ℤ)).toNat % f6bRin16Verts.length]'(
          Nat.mod_lt _ (Nat.pos_of_ne_zero hne)) = V16 (idx16 k) := by
        rw [hRinGet]
        change V16 _ = V16 _
        congr 1
        rw [hidx_eq, hLenRin, Nat.mod_eq_of_lt hr_lt]
      have hv_next : f6bRin16Verts[((k % (f6bRin16Verts.length : ℤ)).toNat + 1) %
          f6bRin16Verts.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hne)) =
          V16 ((idx16 k + 1) % 16) := by
        rw [hRinGet]; rfl
      rw [hv_prev, hv_curr, hv_next, hs_eq, hk_eq]
  have hAdjAgree : ∀ (j : ℤ) (θ : ℝ),
      (j : ℝ) + ε₀ ≤ s16 θ → s16 θ ≤ ((j + 1 : ℤ) : ℝ) - ε₀ →
      F_cell (j + 1) θ = F_cell j θ := by
    intro j θ hlo hhi
    dsimp only [F_cell]
    have hr_lt : idx16 j < 16 := hIdxLt j
    have hsucc : idx16 (j + 1) = (idx16 j + 1) % 16 := hIdxSucc j
    have hprev_succ : (idx16 (j + 1) + 15) % 16 = idx16 j := by
      rw [hsucc]
      omega
    rw [hprev_succ, hsucc]
    have hu1 : s16 θ - ((j + 1 : ℤ) : ℝ) ≤ -ε₀ := by push_cast at hhi ⊢; linarith
    have hu0 : ε₀ ≤ s16 θ - (j : ℝ) := by linarith
    rw [hAbsNeg _ hu1, hAbsPos _ hu0]
    ext coord
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_one]
    ring
  have hγ_sm : ContDiff ℝ (⊤ : ℕ∞) γ_rin := by
    rw [contDiff_iff_contDiffAt]
    intro θ₀
    let k₀ : ℤ := Int.floor (s16 θ₀ + 1 / 2)
    let W : Set ℝ := {θ : ℝ | (k₀ : ℝ) - 3 / 4 < s16 θ ∧ s16 θ < (k₀ : ℝ) + 3 / 4}
    have hs_cont : Continuous s16 :=
      ((continuous_const.mul continuous_id).div_const (2 * Real.pi))
    have hW_open : IsOpen W :=
      (isOpen_lt continuous_const hs_cont).inter (isOpen_lt hs_cont continuous_const)
    have hθ₀_mem : θ₀ ∈ W := by
      have h1 : (k₀ : ℝ) ≤ s16 θ₀ + 1 / 2 := Int.floor_le _
      have h2 : s16 θ₀ + 1 / 2 < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
      exact ⟨by linarith, by linarith⟩
    refine (hCellSm k₀).contDiffAt.congr_of_eventuallyEq ?_
    refine Filter.eventuallyEq_of_mem (hW_open.mem_nhds hθ₀_mem) ?_
    intro θ ⟨hW1, hW2⟩
    change γ_rin θ = F_cell k₀ θ
    rw [hGammaEqCell θ]
    set m : ℤ := Int.floor (s16 θ + 1 / 2)
    have hm1 : (m : ℝ) ≤ s16 θ + 1 / 2 := Int.floor_le _
    have hm2 : s16 θ + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hmk_lo : (k₀ : ℝ) - 5 / 4 < (m : ℝ) := by linarith
    have hmk_hi : (m : ℝ) < (k₀ : ℝ) + 5 / 4 := by linarith
    have hmk_z1 : k₀ - 2 < m := by
      by_contra hle
      have hle' : m ≤ k₀ - 2 := le_of_not_gt hle
      have : (m : ℝ) ≤ (k₀ : ℝ) - 2 := by exact_mod_cast hle'
      linarith
    have hmk_z2 : m < k₀ + 2 := by
      by_contra hge
      have hge' : k₀ + 2 ≤ m := le_of_not_gt hge
      have : (k₀ : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hge'
      linarith
    have hm_cases : m = k₀ - 1 ∨ m = k₀ ∨ m = k₀ + 1 := by omega
    rcases hm_cases with hm_eq | hm_eq | hm_eq
    · rw [hm_eq] at hm2 ⊢
      have hEq := hAdjAgree (k₀ - 1) θ
        (by push_cast; dsimp [ε₀]; linarith)
        (by
          have hk1 : (k₀ - 1 + 1 : ℤ) = k₀ := by ring
          rw [hk1]
          push_cast at hm2
          dsimp [ε₀]
          linarith)
      have hk1 : (k₀ - 1 + 1 : ℤ) = k₀ := by ring
      rw [hk1] at hEq
      exact hEq.symm
    · rw [hm_eq]
    · rw [hm_eq] at hm1 ⊢
      exact hAdjAgree k₀ θ
        (by push_cast at hm1; dsimp [ε₀]; linarith)
        (by push_cast; dsimp [ε₀]; linarith)
  have hγ_per : ∀ θ : ℝ, γ_rin (θ + 2 * Real.pi) = γ_rin θ := by
    intro θ
    rw [hGammaEqCell (θ + 2 * Real.pi), hGammaEqCell θ]
    have hpi : (2 : ℝ) * Real.pi ≠ 0 := ne_of_gt (by positivity)
    have hs_shift : s16 (θ + 2 * Real.pi) = s16 θ + 16 := by
      dsimp [s16]
      field_simp [hpi]
    set k : ℤ := Int.floor (s16 θ + 1 / 2)
    have hfloor_shift : Int.floor (s16 (θ + 2 * Real.pi) + 1 / 2) = k + 16 := by
      rw [hs_shift, Int.floor_eq_iff]
      have h1 : (k : ℝ) ≤ s16 θ + 1 / 2 := Int.floor_le _
      have h2 : s16 θ + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
      push_cast
      exact ⟨by linarith, by linarith⟩
    rw [hfloor_shift]
    dsimp only [F_cell]
    have hidx_shift : idx16 (k + 16) = idx16 k := by
      dsimp [idx16]
      have h16 : k + 16 = k + 16 * 1 := by ring
      rw [h16, Int.add_mul_emod_self_left]
    have hu_shift : s16 (θ + 2 * Real.pi) - ((k + 16 : ℤ) : ℝ) = s16 θ - (k : ℝ) := by
      rw [hs_shift]; push_cast; ring
    rw [hidx_shift, hu_shift]
  have hγ_bary : ∀ θ : ℝ,
      let k : ℤ := Int.floor (s16 θ + 1 / 2)
      let r : ℕ := idx16 k
      |θ - (k : ℝ) * (Real.pi / 8)| ≤ Real.pi / 16 ∧
      ∃ μ₁ μ₂ μ₃ : ℝ,
        0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ 0 ≤ μ₃ ∧ μ₁ + μ₂ + μ₃ = 1 ∧
        γ_rin θ = μ₁ • V16 ((r + 15) % 16) + μ₂ • V16 r + μ₃ • V16 ((r + 1) % 16) := by
    intro θ
    set k : ℤ := Int.floor (s16 θ + 1 / 2)
    set r : ℕ := idx16 k
    set u : ℝ := s16 θ - (k : ℝ)
    set a : ℝ := smoothAbs ε₀ u
    have hfl1 : (k : ℝ) ≤ s16 θ + 1 / 2 := Int.floor_le _
    have hfl2 : s16 θ + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hu_lo : -(1 / 2 : ℝ) ≤ u := by dsimp [u]; linarith
    have hu_hi : u ≤ 1 / 2 := by dsimp [u]; linarith
    have hu_abs : |u| ≤ 1 / 2 := abs_le.mpr ⟨hu_lo, hu_hi⟩
    have ha_lo : |u| ≤ a := hAbsLower u
    have ha_hi : a ≤ 1 / 2 := hAbsHalf u hu_abs
    have hθ_diff : θ - (k : ℝ) * (Real.pi / 8) = u * (Real.pi / 8) := by
      dsimp [u, s16]
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      field_simp [hpi]
      ring
    have hθ_bd : |θ - (k : ℝ) * (Real.pi / 8)| ≤ Real.pi / 16 := by
      rw [hθ_diff, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 8)]
      have h1 := mul_le_mul_of_nonneg_right hu_abs (by positivity : 0 ≤ Real.pi / 8)
      linarith
    refine ⟨hθ_bd, (a - u) / 2, 1 - a, (a + u) / 2, ?_, ?_, ?_, ?_, ?_⟩
    · have := le_abs_self u; linarith
    · linarith
    · have := neg_le_abs u; linarith
    · ring
    · rw [hGammaEqCell θ]
      dsimp only [F_cell]
      ext coord
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring

  
  
  
  have hV16_z_and_rad : ∀ m : ℕ, m < 16 →
      V16 m 2 = 0 ∧ (V16 m 0) ^ 2 + (V16 m 1) ^ 2 ≤ (7 / 8 : ℝ) ^ 2 := by
    let checkVert16 : Bool :=
      (List.range 16).all (fun m =>
        let q := f6bRin16Q256.getD m (0, 0, 0)
        (q.2.2 == 0) && decide (q.1 ^ 2 + q.2.1 ^ 2 ≤ 50176))
    have hChk16 : checkVert16 = true := by decide
    intro m hm
    have hmem : m ∈ List.range 16 := List.mem_range.mpr hm
    have hall := List.all_eq_true.mp hChk16 m hmem
    rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hall
    rcases hall with ⟨hz, hrad⟩
    dsimp only [V16]
    rw [hq0, hq1, hq2, hz]
    constructor
    · norm_num
    · have hradR : ((f6bRin16Q256.getD m (0, 0, 0)).1 : ℝ) ^ 2 +
          ((f6bRin16Q256.getD m (0, 0, 0)).2.1 : ℝ) ^ 2 ≤ 50176 := by
        exact_mod_cast hrad
      linarith only [hradR]
  
  let c₁ : ℝ := Real.cos (Real.pi / 8)
  let s₁ : ℝ := Real.sin (Real.pi / 8)
  let c₂ : ℝ := Real.cos (Real.pi / 4)
  have hc₂_bounds : 7 / 10 < c₂ ∧ c₂ < 99 / 140 := by
    have hc₂_eq : c₂ = Real.sqrt 2 / 2 := Real.cos_pi_div_four
    have hsq : c₂ ^ 2 = 1 / 2 := by
      rw [hc₂_eq, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hc₂_nn : 0 ≤ c₂ := by rw [hc₂_eq]; positivity
    constructor <;> nlinarith only [hsq, hc₂_nn]
  have hc₁_pos : 0 < c₁ := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  have hs₁_pos : 0 < s₁ := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
  have hc₁_sq : 2 * c₁ ^ 2 - 1 = c₂ := by
    have h := Real.cos_two_mul (Real.pi / 8)
    have harg : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
    rw [harg] at h
    exact h.symm
  have hc₁_gt : 92 / 100 < c₁ := by
    nlinarith only [hc₁_sq, hc₂_bounds.1, hc₁_pos]
  have hs₁_gt : 38 / 100 < s₁ := by
    have hcs := Real.cos_sq_add_sin_sq (Real.pi / 8)
    change c₁ ^ 2 + s₁ ^ 2 = 1 at hcs
    nlinarith only [hcs, hc₁_sq, hc₂_bounds.2, hs₁_pos]
  let ray16 : ℕ → ℝ × ℝ := fun r =>
    match r with
    | 0  => (1, 0)
    | 1  => (c₁, s₁)
    | 2  => (c₂, c₂)
    | 3  => (s₁, c₁)
    | 4  => (0, 1)
    | 5  => (-s₁, c₁)
    | 6  => (-c₂, c₂)
    | 7  => (-c₁, s₁)
    | 8  => (-1, 0)
    | 9  => (-c₁, -s₁)
    | 10 => (-c₂, -c₂)
    | 11 => (-s₁, -c₁)
    | 12 => (0, -1)
    | 13 => (s₁, -c₁)
    | 14 => (c₂, -c₂)
    | _  => (c₁, -s₁)
  have hRayBase0 : Real.cos (((0 : ℕ) : ℝ) * (Real.pi / 8)) = 1 ∧
      Real.sin (((0 : ℕ) : ℝ) * (Real.pi / 8)) = 0 := by
    rw [Nat.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero]
    exact ⟨rfl, rfl⟩
  have hRayBase1 : Real.cos (((1 : ℕ) : ℝ) * (Real.pi / 8)) = c₁ ∧
      Real.sin (((1 : ℕ) : ℝ) * (Real.pi / 8)) = s₁ := by
    rw [Nat.cast_one, one_mul]
    exact ⟨rfl, rfl⟩
  have hRayBase2 : Real.cos (((2 : ℕ) : ℝ) * (Real.pi / 8)) = c₂ ∧
      Real.sin (((2 : ℕ) : ℝ) * (Real.pi / 8)) = c₂ := by
    have harg : ((2 : ℕ) : ℝ) * (Real.pi / 8) = Real.pi / 4 := by push_cast; ring
    rw [harg]
    refine ⟨rfl, ?_⟩
    change Real.sin (Real.pi / 4) = Real.cos (Real.pi / 4)
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hRayBase3 : Real.cos (((3 : ℕ) : ℝ) * (Real.pi / 8)) = s₁ ∧
      Real.sin (((3 : ℕ) : ℝ) * (Real.pi / 8)) = c₁ := by
    have harg : ((3 : ℕ) : ℝ) * (Real.pi / 8) = Real.pi / 2 - Real.pi / 8 := by push_cast; ring
    rw [harg, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    exact ⟨rfl, rfl⟩
  have hRayRot4 : ∀ r : ℕ,
      Real.cos (((r + 4 : ℕ) : ℝ) * (Real.pi / 8)) = -Real.sin ((r : ℝ) * (Real.pi / 8)) ∧
      Real.sin (((r + 4 : ℕ) : ℝ) * (Real.pi / 8)) = Real.cos ((r : ℝ) * (Real.pi / 8)) := by
    intro r
    have harg : ((r + 4 : ℕ) : ℝ) * (Real.pi / 8) = (r : ℝ) * (Real.pi / 8) + Real.pi / 2 := by
      push_cast; ring
    rw [harg, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    exact ⟨rfl, rfl⟩
  have hRayRot8 : ∀ r : ℕ,
      Real.cos (((r + 8 : ℕ) : ℝ) * (Real.pi / 8)) = -Real.cos ((r : ℝ) * (Real.pi / 8)) ∧
      Real.sin (((r + 8 : ℕ) : ℝ) * (Real.pi / 8)) = -Real.sin ((r : ℝ) * (Real.pi / 8)) := by
    intro r
    have harg : ((r + 8 : ℕ) : ℝ) * (Real.pi / 8) = (r : ℝ) * (Real.pi / 8) + Real.pi := by
      push_cast; ring
    rw [harg, Real.cos_add_pi, Real.sin_add_pi]
    exact ⟨rfl, rfl⟩
  have hRayBase4 : Real.cos (((4 : ℕ) : ℝ) * (Real.pi / 8)) = 0 ∧
      Real.sin (((4 : ℕ) : ℝ) * (Real.pi / 8)) = 1 := by
    have ⟨hc, hs⟩ := hRayRot4 0
    rw [hRayBase0.2, neg_zero] at hc
    rw [hRayBase0.1] at hs
    exact ⟨hc, hs⟩
  have hRayBase5 : Real.cos (((5 : ℕ) : ℝ) * (Real.pi / 8)) = -s₁ ∧
      Real.sin (((5 : ℕ) : ℝ) * (Real.pi / 8)) = c₁ := by
    have ⟨hc, hs⟩ := hRayRot4 1
    rw [hRayBase1.2] at hc
    rw [hRayBase1.1] at hs
    exact ⟨hc, hs⟩
  have hRayBase6 : Real.cos (((6 : ℕ) : ℝ) * (Real.pi / 8)) = -c₂ ∧
      Real.sin (((6 : ℕ) : ℝ) * (Real.pi / 8)) = c₂ := by
    have ⟨hc, hs⟩ := hRayRot4 2
    rw [hRayBase2.2] at hc
    rw [hRayBase2.1] at hs
    exact ⟨hc, hs⟩
  have hRayBase7 : Real.cos (((7 : ℕ) : ℝ) * (Real.pi / 8)) = -c₁ ∧
      Real.sin (((7 : ℕ) : ℝ) * (Real.pi / 8)) = s₁ := by
    have ⟨hc, hs⟩ := hRayRot4 3
    rw [hRayBase3.2] at hc
    rw [hRayBase3.1] at hs
    exact ⟨hc, hs⟩
  have hRayEq : ∀ r : ℕ, r < 16 →
      (Real.cos ((r : ℝ) * (Real.pi / 8)), Real.sin ((r : ℝ) * (Real.pi / 8))) = ray16 r := by
    intro r hr
    interval_cases r
    · exact Prod.ext hRayBase0.1 hRayBase0.2
    · exact Prod.ext hRayBase1.1 hRayBase1.2
    · exact Prod.ext hRayBase2.1 hRayBase2.2
    · exact Prod.ext hRayBase3.1 hRayBase3.2
    · exact Prod.ext hRayBase4.1 hRayBase4.2
    · exact Prod.ext hRayBase5.1 hRayBase5.2
    · exact Prod.ext hRayBase6.1 hRayBase6.2
    · exact Prod.ext hRayBase7.1 hRayBase7.2
    · have ⟨hc, hs⟩ := hRayRot8 0
      rw [hRayBase0.1] at hc; rw [hRayBase0.2, neg_zero] at hs
      exact Prod.ext hc hs
    · have ⟨hc, hs⟩ := hRayRot8 1
      rw [hRayBase1.1] at hc; rw [hRayBase1.2] at hs
      exact Prod.ext hc hs
    · have ⟨hc, hs⟩ := hRayRot8 2
      rw [hRayBase2.1] at hc; rw [hRayBase2.2] at hs
      exact Prod.ext hc hs
    · have ⟨hc, hs⟩ := hRayRot8 3
      rw [hRayBase3.1] at hc; rw [hRayBase3.2] at hs
      exact Prod.ext hc hs
    · have ⟨hc, hs⟩ := hRayRot8 4
      rw [hRayBase4.1, neg_zero] at hc; rw [hRayBase4.2] at hs
      exact Prod.ext hc hs
    · have ⟨hc, hs⟩ := hRayRot8 5
      rw [hRayBase5.1, neg_neg] at hc; rw [hRayBase5.2] at hs
      exact Prod.ext hc hs
    · have ⟨hc, hs⟩ := hRayRot8 6
      rw [hRayBase6.1, neg_neg] at hc; rw [hRayBase6.2] at hs
      exact Prod.ext hc hs
    · have ⟨hc, hs⟩ := hRayRot8 7
      rw [hRayBase7.1, neg_neg] at hc; rw [hRayBase7.2] at hs
      exact Prod.ext hc hs
  have hSectorDot : ∀ r : ℕ, r < 16 →
      let e := ray16 r
      (91 / 128 : ℝ) ≤ e.1 * V16 ((r + 15) % 16) 0 + e.2 * V16 ((r + 15) % 16) 1 ∧
      (91 / 128 : ℝ) ≤ e.1 * V16 r 0 + e.2 * V16 r 1 ∧
      (91 / 128 : ℝ) ≤ e.1 * V16 ((r + 1) % 16) 0 + e.2 * V16 ((r + 1) % 16) 1 := by
    have hc2_lo := hc₂_bounds.1
    intro r hr
    interval_cases r <;>
      simp only [Nat.reduceAdd, Nat.reduceMod, ray16, V16, f6bRin16Q256,
        List.getD_cons_zero, List.getD_cons_succ, hq0, hq1,
        Int.cast_ofNat, Int.cast_neg, Int.cast_zero] <;>
      refine ⟨by linarith only [hc₁_gt, hs₁_gt, hc2_lo],
              by linarith only [hc₁_gt, hs₁_gt, hc2_lo],
              by linarith only [hc₁_gt, hs₁_gt, hc2_lo]⟩
  
  let γ₁ : ℝ × ℝ → R3 := fun p => B_init.curve p.2
  let γ₂ : ℝ × ℝ → R3 := fun p => (1 - p.1) • R_in.curve p.2 + p.1 • γ_rin p.2
  have hγ₁_sm : ContDiff ℝ (⊤ : ℕ∞) γ₁ := B_init.smooth.comp contDiff_snd
  have hγ₁_per : ∀ u s : ℝ, γ₁ (u, s + 2 * Real.pi) = γ₁ (u, s) :=
    fun _ s => B_init.periodic s
  have hγ₂_sm : ContDiff ℝ (⊤ : ℕ∞) γ₂ :=
    ((contDiff_const.sub contDiff_fst).smul (R_in.smooth.comp contDiff_snd)).add
      (contDiff_fst.smul (hγ_sm.comp contDiff_snd))
  have hγ₂_per : ∀ u t : ℝ, γ₂ (u, t + 2 * Real.pi) = γ₂ (u, t) := by
    intro u t
    dsimp [γ₂]
    rw [R_in.periodic t, hγ_per t]
  have hγ₂_in_torus : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, γ₂ (u, θ) ∈ rInTorus3 := by
    intro u ⟨hu0, hu1⟩ θ
    obtain ⟨hθ_bd, μ₁, μ₂, μ₃, hμ₁, hμ₂, hμ₃, hμ_sum, hγ_eq⟩ := hγ_bary θ
    set k : ℤ := Int.floor (s16 θ + 1 / 2)
    set r : ℕ := idx16 k
    have hr_lt : r < 16 := hIdxLt k
    let m₁ : ℕ := (r + 15) % 16
    let m₂ : ℕ := r
    let m₃ : ℕ := (r + 1) % 16
    have hm₁_lt : m₁ < 16 := Nat.mod_lt _ (by decide)
    have hm₃_lt : m₃ < 16 := Nat.mod_lt _ (by decide)
    obtain ⟨hz₁, hrad₁⟩ := hV16_z_and_rad m₁ hm₁_lt
    obtain ⟨hz₂, hrad₂⟩ := hV16_z_and_rad m₂ hr_lt
    obtain ⟨hz₃, hrad₃⟩ := hV16_z_and_rad m₃ hm₃_lt
    have hRin0 : R_in.curve θ 0 = (3 / 4 : ℝ) * Real.cos θ := by rw [hRin θ]; rfl
    have hRin1 : R_in.curve θ 1 = (3 / 4 : ℝ) * Real.sin θ := by rw [hRin θ]; rfl
    have hRin2 : R_in.curve θ 2 = 0 := by rw [hRin θ]; rfl
    set P : R3 := μ₁ • V16 m₁ + μ₂ • V16 m₂ + μ₃ • V16 m₃
    have hP0 : P 0 = μ₁ * V16 m₁ 0 + μ₂ * V16 m₂ 0 + μ₃ * V16 m₃ 0 := by
      simp [P, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hP1 : P 1 = μ₁ * V16 m₁ 1 + μ₂ * V16 m₂ 1 + μ₃ * V16 m₃ 1 := by
      simp [P, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hP2 : P 2 = 0 := by
      simp [P, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz₁, hz₂, hz₃]
    have hX_eq : γ₂ (u, θ) = (1 - u) • R_in.curve θ + u • P := by
      dsimp [γ₂]; rw [hγ_eq]
    set X : R3 := γ₂ (u, θ)
    have hX0 : X 0 = (1 - u) * ((3 / 4 : ℝ) * Real.cos θ) + u * P 0 := by
      rw [hX_eq]; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hRin0]
    have hX1 : X 1 = (1 - u) * ((3 / 4 : ℝ) * Real.sin θ) + u * P 1 := by
      rw [hX_eq]; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hRin1]
    have hX2 : X 2 = 0 := by
      rw [hX_eq]; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hRin2, hP2]
    
    have hPrad : (P 0) ^ 2 + (P 1) ^ 2 ≤ (7 / 8 : ℝ) ^ 2 := by
      have hid : (μ₁ + μ₂ + μ₃) *
          (μ₁ * ((V16 m₁ 0) ^ 2 + (V16 m₁ 1) ^ 2) +
           μ₂ * ((V16 m₂ 0) ^ 2 + (V16 m₂ 1) ^ 2) +
           μ₃ * ((V16 m₃ 0) ^ 2 + (V16 m₃ 1) ^ 2)) -
          ((P 0) ^ 2 + (P 1) ^ 2) =
          μ₁ * μ₂ * ((V16 m₁ 0 - V16 m₂ 0) ^ 2 + (V16 m₁ 1 - V16 m₂ 1) ^ 2) +
          μ₂ * μ₃ * ((V16 m₂ 0 - V16 m₃ 0) ^ 2 + (V16 m₂ 1 - V16 m₃ 1) ^ 2) +
          μ₃ * μ₁ * ((V16 m₃ 0 - V16 m₁ 0) ^ 2 + (V16 m₃ 1 - V16 m₁ 1) ^ 2) := by
        rw [hP0, hP1]; ring
      have hnn : 0 ≤ μ₁ * μ₂ * ((V16 m₁ 0 - V16 m₂ 0) ^ 2 + (V16 m₁ 1 - V16 m₂ 1) ^ 2) +
          μ₂ * μ₃ * ((V16 m₂ 0 - V16 m₃ 0) ^ 2 + (V16 m₂ 1 - V16 m₃ 1) ^ 2) +
          μ₃ * μ₁ * ((V16 m₃ 0 - V16 m₁ 0) ^ 2 + (V16 m₃ 1 - V16 m₁ 1) ^ 2) := by
        positivity
      rw [hμ_sum, one_mul] at hid
      have h1 : μ₁ * ((V16 m₁ 0) ^ 2 + (V16 m₁ 1) ^ 2) ≤ μ₁ * (7 / 8 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hrad₁ hμ₁
      have h2 : μ₂ * ((V16 m₂ 0) ^ 2 + (V16 m₂ 1) ^ 2) ≤ μ₂ * (7 / 8 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hrad₂ hμ₂
      have h3 : μ₃ * ((V16 m₃ 0) ^ 2 + (V16 m₃ 1) ^ 2) ≤ μ₃ * (7 / 8 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hrad₃ hμ₃
      linarith only [hid, hnn, h1, h2, h3, hμ_sum]
    
    have hX_outer : (X 0) ^ 2 + (X 1) ^ 2 ≤ (7 / 8 : ℝ) ^ 2 := by
      have hRinRad : ((3 / 4 : ℝ) * Real.cos θ) ^ 2 + ((3 / 4 : ℝ) * Real.sin θ) ^ 2 ≤
          (7 / 8 : ℝ) ^ 2 := by
        have hcs := Real.cos_sq_add_sin_sq θ
        nlinarith only [hcs]
      have hid2 : ((1 - u) + u) *
          ((1 - u) * (((3 / 4 : ℝ) * Real.cos θ) ^ 2 + ((3 / 4 : ℝ) * Real.sin θ) ^ 2) +
           u * ((P 0) ^ 2 + (P 1) ^ 2)) - ((X 0) ^ 2 + (X 1) ^ 2) =
          (1 - u) * u * ((((3 / 4 : ℝ) * Real.cos θ - P 0) ^ 2 +
            ((3 / 4 : ℝ) * Real.sin θ - P 1) ^ 2)) := by
        rw [hX0, hX1]; ring
      have hu_sub : 0 ≤ 1 - u := by linarith only [hu1]
      have hnn2 : 0 ≤ (1 - u) * u * ((((3 / 4 : ℝ) * Real.cos θ - P 0) ^ 2 +
          ((3 / 4 : ℝ) * Real.sin θ - P 1) ^ 2)) := by positivity
      have h1 : (1 - u) * (((3 / 4 : ℝ) * Real.cos θ) ^ 2 + ((3 / 4 : ℝ) * Real.sin θ) ^ 2) ≤
          (1 - u) * (7 / 8 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hRinRad hu_sub
      have h2 : u * ((P 0) ^ 2 + (P 1) ^ 2) ≤ u * (7 / 8 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hPrad hu0
      linarith only [hid2, hnn2, h1, h2]
    
    let ek1 : ℝ := Real.cos ((k : ℝ) * (Real.pi / 8))
    let ek2 : ℝ := Real.sin ((k : ℝ) * (Real.pi / 8))
    have hek_eq_ray : (ek1, ek2) = ray16 r := by
      have hmod0 : 0 ≤ k % 16 := Int.emod_nonneg k (by norm_num)
      have hr_cast : (r : ℤ) = k % 16 := Int.toNat_of_nonneg hmod0
      have hk_div : k = (r : ℤ) + 16 * (k / 16) := by
        rw [hr_cast]; exact (Int.emod_add_mul_ediv k 16).symm
      have harg : (k : ℝ) * (Real.pi / 8) =
          (r : ℝ) * (Real.pi / 8) + ((k / 16 : ℤ) : ℝ) * (2 * Real.pi) := by
        conv_lhs => rw [hk_div]
        push_cast
        ring
      dsimp [ek1, ek2]
      rw [harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
      exact hRayEq r hr_lt
    have hek_rin : (91 / 128 : ℝ) ≤
        ek1 * ((3 / 4 : ℝ) * Real.cos θ) + ek2 * ((3 / 4 : ℝ) * Real.sin θ) := by
      let Δ : ℝ := θ - (k : ℝ) * (Real.pi / 8)
      have hΔ_lt : |Δ| < 1 / 4 := by
        dsimp [Δ]
        linarith only [hθ_bd, Real.pi_lt_four]
      have hΔ_sq : Δ ^ 2 ≤ 1 / 16 := by
        have := abs_le.mp hΔ_lt.le
        nlinarith only [this.1, this.2]
      have hcos_lo : 31 / 32 ≤ Real.cos Δ := by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := Δ)
        linarith only [h1, hΔ_sq]
      have hdot_eq : ek1 * ((3 / 4 : ℝ) * Real.cos θ) + ek2 * ((3 / 4 : ℝ) * Real.sin θ) =
          (3 / 4 : ℝ) * Real.cos Δ := by
        dsimp [ek1, ek2, Δ]
        rw [Real.cos_sub]
        ring
      rw [hdot_eq]
      linarith only [hcos_lo]
    have hek_P : (91 / 128 : ℝ) ≤ ek1 * P 0 + ek2 * P 1 := by
      obtain ⟨hd1, hd2, hd3⟩ := hSectorDot r hr_lt
      rw [Prod.mk.injEq] at hek_eq_ray
      rcases hek_eq_ray with ⟨hek1, hek2⟩
      rw [hek1, hek2, hP0, hP1]
      have hlin : (ray16 r).1 * (μ₁ * V16 m₁ 0 + μ₂ * V16 m₂ 0 + μ₃ * V16 m₃ 0) +
          (ray16 r).2 * (μ₁ * V16 m₁ 1 + μ₂ * V16 m₂ 1 + μ₃ * V16 m₃ 1) =
          μ₁ * ((ray16 r).1 * V16 m₁ 0 + (ray16 r).2 * V16 m₁ 1) +
          μ₂ * ((ray16 r).1 * V16 m₂ 0 + (ray16 r).2 * V16 m₂ 1) +
          μ₃ * ((ray16 r).1 * V16 m₃ 0 + (ray16 r).2 * V16 m₃ 1) := by ring
      rw [hlin]
      have h1 := mul_le_mul_of_nonneg_left hd1 hμ₁
      have h2 := mul_le_mul_of_nonneg_left hd2 hμ₂
      have h3 := mul_le_mul_of_nonneg_left hd3 hμ₃
      linarith only [h1, h2, h3, hμ_sum]
    have hek_X : (91 / 128 : ℝ) ≤ ek1 * X 0 + ek2 * X 1 := by
      have hlin : ek1 * X 0 + ek2 * X 1 =
          (1 - u) * (ek1 * ((3 / 4 : ℝ) * Real.cos θ) + ek2 * ((3 / 4 : ℝ) * Real.sin θ)) +
          u * (ek1 * P 0 + ek2 * P 1) := by
        rw [hX0, hX1]; ring
      rw [hlin]
      have hu_sub : 0 ≤ 1 - u := by linarith only [hu1]
      have h1 := mul_le_mul_of_nonneg_left hek_rin hu_sub
      have h2 := mul_le_mul_of_nonneg_left hek_P hu0
      linarith only [h1, h2]
    have hX_inner : (1 / 2 : ℝ) ≤ (X 0) ^ 2 + (X 1) ^ 2 := by
      have hek_unit : ek1 ^ 2 + ek2 ^ 2 = 1 := Real.cos_sq_add_sin_sq _
      have hlag : (X 0) ^ 2 + (X 1) ^ 2 =
          (ek1 * X 0 + ek2 * X 1) ^ 2 + (ek1 * X 1 - ek2 * X 0) ^ 2 := by
        calc (X 0) ^ 2 + (X 1) ^ 2
            = (ek1 ^ 2 + ek2 ^ 2) * ((X 0) ^ 2 + (X 1) ^ 2) := by rw [hek_unit, one_mul]
          _ = (ek1 * X 0 + ek2 * X 1) ^ 2 + (ek1 * X 1 - ek2 * X 0) ^ 2 := by ring
      have hsq_nn : 0 ≤ (ek1 * X 1 - ek2 * X 0) ^ 2 := sq_nonneg _
      nlinarith only [hlag, hek_X, hsq_nn]
    exact ⟨hX_inner, hX_outer, by rw [hX2]; norm_num⟩
  have hDisjHom : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t : ℝ, γ₁ (u, s) ≠ γ₂ (u, t) := by
    intro u hu s t heq
    have hmem1 : γ₁ (u, s) ∈ Set.range B_init.curve := ⟨s, rfl⟩
    have hmem2 : γ₂ (u, t) ∈ rInTorus3 := hγ₂_in_torus u hu t
    rw [heq] at hmem1
    exact Set.disjoint_left.mp hB_rin hmem1 hmem2
  have hLkEq : gaussLinking B_init.curve R_in.curve =
      gaussLinking (smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ))
        (smoothCornerRound f6bRin16Verts (1 / 4096 : ℝ)) := by
    have hraw : gaussLinking B_init.curve (fun t => γ₂ (0, t)) =
        gaussLinking B_init.curve (fun t => γ₂ (1, t)) :=
      (hGauss γ₁ γ₂ hγ₁_sm hγ₁_per hγ₂_sm hγ₂_per hDisjHom).symm
    have hg20 : (fun t => γ₂ (0, t)) = R_in.curve := by
      funext t; dsimp [γ₂]; simp
    have hg21 : (fun t => γ₂ (1, t)) = smoothCornerRound f6bRin16Verts (1 / 4096 : ℝ) := by
      funext t; dsimp [γ₂, γ_rin, ε₀]; simp
    rw [hg20, hg21] at hraw
    rw [← hB6]
    exact hraw

  
  
  
  let crsList : List (ℕ × ℕ × ℤ) :=
    [(16, 15, 1), (28, 5, 1), (32, 1, 1), (40, 12, 1), (47, 13, 1),
     (57, 14, 1), (59, 8, 1), (61, 7, 1), (68, 14, -1), (78, 13, -1),
     (85, 12, -1), (93, 1, -1), (97, 5, -1), (109, 0, -1)]
  have hLenBlue : frame6BlueVerts.length = 112 := by
    unfold frame6BlueVerts; rw [List.length_map]; rfl
  have hLenBlueQ : frame6BlueQ256.length = 112 := rfl
  let q20ToR2 : ℤ × ℤ → ℝ × ℝ := fun p => ((p.1 : ℝ) / 1048576, (p.2 : ℝ) / 1048576)
  let hull2D : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) → Set (ℝ × ℝ) := fun t =>
    convexHull ℝ ({q20ToR2 t.1, q20ToR2 t.2.1, q20ToR2 t.2.2} : Set (ℝ × ℝ))
  let corner2Z : List (ℤ × ℤ × ℤ) → ℕ → ℕ → (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) :=
    fun Q n k =>
      let qk := Q.getD k (0, 0, 0)
      let qp := Q.getD ((k + n - 1) % n) (0, 0, 0)
      let qn := Q.getD ((k + 1) % n) (0, 0, 0)
      ((4095 * qk.1 + qp.1, 4095 * qk.2.1 + qp.2.1),
       (4096 * qk.1, 4096 * qk.2.1),
       (4095 * qk.1 + qn.1, 4095 * qk.2.1 + qn.2.1))
  let trunc2Z : List (ℤ × ℤ × ℤ) → ℕ → ℕ → (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) :=
    fun Q n k =>
      let qk := Q.getD k (0, 0, 0)
      let qn := Q.getD ((k + 1) % n) (0, 0, 0)
      let p := (4095 * qk.1 + qn.1, 4095 * qk.2.1 + qn.2.1)
      let q := (qk.1 + 4095 * qn.1, qk.2.1 + 4095 * qn.2.1)
      (p, p, q)
  have hHullIncl : ∀ (Q : List (ℤ × ℤ × ℤ)) (n : ℕ),
      Q.length = n → 3 ≤ n →
      let V := Q.map q256ToR3
      ∀ k : Fin V.length,
        projXY '' cornerTri V (1 / 4096 : ℝ) k ⊆ hull2D (corner2Z Q n k.val) ∧
        projXY '' truncSeg V (1 / 4096 : ℝ) k ⊆ hull2D (trunc2Z Q n k.val) := by
    intro Q n hQn hn3 V k
    have hVn : V.length = n := by dsimp [V]; rw [List.length_map, hQn]
    have hVne : V.length ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hVget : ∀ (m : ℕ) (hm : m < V.length),
        V[m]'hm = q256ToR3 (Q.getD m (0, 0, 0)) := by
      intro m hm
      have hmQ : m < Q.length := by rw [hQn]; rw [hVn] at hm; exact hm
      change (Q.map q256ToR3)[m]'(by rw [List.length_map]; exact hmQ) =
        q256ToR3 (Q.getD m (0, 0, 0))
      rw [List.getElem_map, List.getD_eq_getElem _ _ hmQ]
    let m : ℕ := k.val
    have hm_lt : m < n := by rw [← hVn]; exact k.isLt
    
    have hPlMinus : projXY (plCurve V ((m : ℝ) - 1 / 4096)) =
        q20ToR2 (corner2Z Q n m).1 := by
      unfold plCurve
      split_ifs with h0
      · exact False.elim (hVne h0)
      · dsimp only []
        rw [hVget, hVget, hVn]
        by_cases hm0 : m = 0
        · rw [hm0, Nat.cast_zero]
          have hfl_div : Int.floor (((0 : ℝ) - 1 / 4096) / (n : ℝ)) = -1 := by
            rw [Int.floor_eq_iff]
            push_cast
            constructor
            · rw [le_div_iff₀ hn_pos]; linarith only [hn3R]
            · rw [div_lt_iff₀ hn_pos]; linarith only [hn3R]
          rw [hfl_div]
          set s0 : ℝ := (0 : ℝ) - 1 / 4096 - (n : ℝ) * ((-1 : ℤ) : ℝ)
          have hs0_eq : s0 = ((n - 1 : ℕ) : ℝ) + 4095 / 4096 := by
            dsimp [s0]
            have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
            rw [hn1]; push_cast; ring
          have hfl_s0 : Int.floor s0 = ((n - 1 : ℕ) : ℤ) := by
            rw [hs0_eq, Int.floor_eq_iff]; push_cast; constructor <;> linarith
          have hk0 : (Int.floor s0).toNat = n - 1 := by
            rw [hfl_s0, Int.toNat_natCast]
          have hα0 : s0 - ((Int.floor s0).toNat : ℝ) = 4095 / 4096 := by
            rw [hk0, hs0_eq]; ring
          have hmod1 : (n - 1) % n = (0 + n - 1) % n := by rw [Nat.zero_add]
          have hmod2 : (n - 1 + 1) % n = 0 := by
            rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
          rw [hα0]
          simp only [hk0, hmod1, hmod2]
          dsimp only [projXY, q20ToR2, corner2Z]
          ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq0, hq1,
            Int.cast_add, Int.cast_mul, Int.cast_ofNat] <;> ring
        · have hm_ge1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
          have hfl_div : Int.floor (((m : ℝ) - 1 / 4096) / (n : ℝ)) = 0 := by
            rw [Int.floor_eq_iff]
            push_cast
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
            have hmn : (m : ℝ) < (n : ℝ) := by exact_mod_cast hm_lt
            constructor
            · rw [le_div_iff₀ hn_pos]; linarith
            · rw [div_lt_iff₀ hn_pos]; linarith
          rw [hfl_div]
          set s0 : ℝ := (m : ℝ) - 1 / 4096 - (n : ℝ) * ((0 : ℤ) : ℝ)
          have hs0_eq : s0 = ((m - 1 : ℕ) : ℝ) + 4095 / 4096 := by
            dsimp [s0]
            have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
              rw [Nat.cast_sub hm_ge1, Nat.cast_one]
            rw [hm1]; push_cast; ring
          have hfl_s0 : Int.floor s0 = ((m - 1 : ℕ) : ℤ) := by
            rw [hs0_eq, Int.floor_eq_iff]; push_cast; constructor <;> linarith
          have hk0 : (Int.floor s0).toNat = m - 1 := by
            rw [hfl_s0, Int.toNat_natCast]
          have hα0 : s0 - ((Int.floor s0).toNat : ℝ) = 4095 / 4096 := by
            rw [hk0, hs0_eq]; ring
          have hmod1 : (m - 1) % n = (m + n - 1) % n := by
            have h1 : m + n - 1 = (m - 1) + n := by omega
            rw [h1, Nat.add_mod_right]
          have hmod2 : (m - 1 + 1) % n = m := by
            rw [Nat.sub_add_cancel hm_ge1, Nat.mod_eq_of_lt hm_lt]
          rw [hα0]
          simp only [hk0, hmod1, hmod2]
          dsimp only [projXY, q20ToR2, corner2Z]
          ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq0, hq1,
            Int.cast_add, Int.cast_mul, Int.cast_ofNat] <;> ring
    
    have hPlPlus : ∀ (δ : ℝ), 0 < δ → δ < 1 →
        plCurve V ((m : ℝ) + δ) =
          (1 - δ) • q256ToR3 (Q.getD m (0, 0, 0)) +
          δ • q256ToR3 (Q.getD ((m + 1) % n) (0, 0, 0)) := by
      intro δ hδ0 hδ1
      unfold plCurve
      split_ifs with h0
      · exact False.elim (hVne h0)
      · dsimp only []
        rw [hVget, hVget, hVn]
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hm_le : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hm_lt
        have hfl_div : Int.floor (((m : ℝ) + δ) / (n : ℝ)) = 0 := by
          rw [Int.floor_eq_iff]; push_cast; constructor
          · rw [le_div_iff₀ hn_pos]; linarith
          · rw [div_lt_iff₀ hn_pos]; linarith
        rw [hfl_div]
        set s0 : ℝ := (m : ℝ) + δ - (n : ℝ) * ((0 : ℤ) : ℝ)
        have hs0_eq : s0 = (m : ℝ) + δ := by dsimp [s0]; push_cast; ring
        have hfl_s0 : Int.floor s0 = (m : ℤ) := by
          rw [hs0_eq, Int.floor_eq_iff]; push_cast; constructor <;> linarith
        have hk0 : (Int.floor s0).toNat = m := by rw [hfl_s0, Int.toNat_natCast]
        have hα0 : s0 - ((Int.floor s0).toNat : ℝ) = δ := by rw [hk0, hs0_eq]; ring
        rw [hα0]
        simp only [hk0, Nat.mod_eq_of_lt hm_lt]
    have hPlEps : projXY (plCurve V ((m : ℝ) + 1 / 4096)) =
        q20ToR2 (corner2Z Q n m).2.2 := by
      rw [hPlPlus (1 / 4096) (by norm_num) (by norm_num)]
      dsimp only [projXY, q20ToR2, corner2Z]
      ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq0, hq1,
        Int.cast_add, Int.cast_mul, Int.cast_ofNat] <;> ring
    have hPlOneSubEps : projXY (plCurve V ((m : ℝ) + 1 - 1 / 4096)) =
        q20ToR2 (trunc2Z Q n m).2.2 := by
      have heq_t : (m : ℝ) + 1 - 1 / 4096 = (m : ℝ) + 4095 / 4096 := by ring
      rw [heq_t, hPlPlus (4095 / 4096) (by norm_num) (by norm_num)]
      dsimp only [projXY, q20ToR2, trunc2Z]
      ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq0, hq1,
        Int.cast_add, Int.cast_mul, Int.cast_ofNat] <;> ring
    have hVertMid : projXY (V[m]'k.isLt) = q20ToR2 (corner2Z Q n m).2.1 := by
      rw [hVget m k.isLt]
      dsimp only [projXY, q20ToR2, corner2Z]
      ext <;> simp only [hq0, hq1, Int.cast_mul, Int.cast_ofNat] <;> ring
    have hConvPre : ∀ t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ),
        Convex ℝ (projXY ⁻¹' hull2D t) := by
      intro t
      rw [convex_iff_forall_pos]
      intro x hx y hy a b ha hb hab
      have hlin : projXY (a • x + b • y) = a • projXY x + b • projXY y := rfl
      change projXY (a • x + b • y) ∈ hull2D t
      rw [hlin]
      exact convex_convexHull ℝ _ hx hy ha.le hb.le hab
    constructor
    · rw [Set.image_subset_iff]
      unfold cornerTri
      refine convexHull_min ?_ (hConvPre (corner2Z Q n m))
      intro p hp
      change projXY p ∈ hull2D (corner2Z Q n m)
      rcases hp with rfl | rfl | rfl
      · rw [hPlMinus]
        exact subset_convexHull ℝ _ (Set.mem_insert _ _)
      · rw [hVertMid]
        exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · rw [hPlEps]
        exact subset_convexHull ℝ _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · rw [Set.image_subset_iff]
      unfold truncSeg
      rw [← convexHull_pair]
      refine convexHull_min ?_ (hConvPre (trunc2Z Q n m))
      intro p hp
      change projXY p ∈ hull2D (trunc2Z Q n m)
      rcases hp with rfl | rfl
      · have hEqStart : (corner2Z Q n m).2.2 = (trunc2Z Q n m).1 := rfl
        rw [hPlEps, hEqStart]
        exact subset_convexHull ℝ _ (Set.mem_insert _ _)
      · rw [hPlOneSubEps]
        exact subset_convexHull ℝ _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  
  let bank2D : List (ℤ × ℤ) :=
    [(1, 0), (0, 1), (1, 2), (-1, 2), (2, 1), (-1, 1), (1, 24)]
  let dot2Z : (ℤ × ℤ) → (ℤ × ℤ) → ℤ := fun a p => a.1 * p.1 + a.2 * p.2
  let sepAxis2Z : (ℤ × ℤ) → ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) →
      ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) → Bool := fun a t₁ t₂ =>
    let d11 := dot2Z a t₁.1
    let d12 := dot2Z a t₁.2.1
    let d13 := dot2Z a t₁.2.2
    let d21 := dot2Z a t₂.1
    let d22 := dot2Z a t₂.2.1
    let d23 := dot2Z a t₂.2.2
    decide (max d11 (max d12 d13) < min d21 (min d22 d23)) ||
    decide (max d21 (max d22 d23) < min d11 (min d12 d13))
  let sepTri2Z : ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) → ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) → Bool :=
    fun t₁ t₂ => bank2D.any (fun a => sepAxis2Z a t₁ t₂)
  have hSepSound : ∀ t₁ t₂ : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ),
      sepTri2Z t₁ t₂ = true → Disjoint (hull2D t₁) (hull2D t₂) := by
    have hDir : ∀ (a : ℤ × ℤ) (u₁ u₂ : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)),
        max (dot2Z a u₁.1) (max (dot2Z a u₁.2.1) (dot2Z a u₁.2.2)) <
        min (dot2Z a u₂.1) (min (dot2Z a u₂.2.1) (dot2Z a u₂.2.2)) →
        Disjoint (hull2D u₁) (hull2D u₂) := by
      intro a u₁ u₂ hlt
      let M : ℤ := max (dot2Z a u₁.1) (max (dot2Z a u₁.2.1) (dot2Z a u₁.2.2))
      let m : ℤ := min (dot2Z a u₂.1) (min (dot2Z a u₂.2.1) (dot2Z a u₂.2.2))
      have hltR : (M : ℝ) < (m : ℝ) := by exact_mod_cast hlt
      let H_lo : Set (ℝ × ℝ) := {w | (a.1 : ℝ) * w.1 + (a.2 : ℝ) * w.2 ≤ (M : ℝ) / 1048576}
      let H_hi : Set (ℝ × ℝ) := {w | (m : ℝ) / 1048576 ≤ (a.1 : ℝ) * w.1 + (a.2 : ℝ) * w.2}
      have hConvLo : Convex ℝ H_lo := by
        rw [convex_iff_forall_pos]
        intro x hx y hy w₁ w₂ hw₁ hw₂ hsum
        change (a.1 : ℝ) * (w₁ * x.1 + w₂ * y.1) + (a.2 : ℝ) * (w₁ * x.2 + w₂ * y.2) ≤ _
        have hx' : (a.1 : ℝ) * x.1 + (a.2 : ℝ) * x.2 ≤ (M : ℝ) / 1048576 := hx
        have hy' : (a.1 : ℝ) * y.1 + (a.2 : ℝ) * y.2 ≤ (M : ℝ) / 1048576 := hy
        have hlin : (a.1 : ℝ) * (w₁ * x.1 + w₂ * y.1) + (a.2 : ℝ) * (w₁ * x.2 + w₂ * y.2) =
            w₁ * ((a.1 : ℝ) * x.1 + (a.2 : ℝ) * x.2) +
            w₂ * ((a.1 : ℝ) * y.1 + (a.2 : ℝ) * y.2) := by ring
        rw [hlin]
        have h1 := mul_le_mul_of_nonneg_left hx' hw₁.le
        have h2 := mul_le_mul_of_nonneg_left hy' hw₂.le
        have h3 : w₁ * ((M : ℝ) / 1048576) + w₂ * ((M : ℝ) / 1048576) = (M : ℝ) / 1048576 := by
          calc w₁ * ((M : ℝ) / 1048576) + w₂ * ((M : ℝ) / 1048576)
              = (w₁ + w₂) * ((M : ℝ) / 1048576) := by ring
            _ = (M : ℝ) / 1048576 := by rw [hsum, one_mul]
        linarith only [h1, h2, h3]
      have hConvHi : Convex ℝ H_hi := by
        rw [convex_iff_forall_pos]
        intro x hx y hy w₁ w₂ hw₁ hw₂ hsum
        change _ ≤ (a.1 : ℝ) * (w₁ * x.1 + w₂ * y.1) + (a.2 : ℝ) * (w₁ * x.2 + w₂ * y.2)
        have hx' : (m : ℝ) / 1048576 ≤ (a.1 : ℝ) * x.1 + (a.2 : ℝ) * x.2 := hx
        have hy' : (m : ℝ) / 1048576 ≤ (a.1 : ℝ) * y.1 + (a.2 : ℝ) * y.2 := hy
        have hlin : (a.1 : ℝ) * (w₁ * x.1 + w₂ * y.1) + (a.2 : ℝ) * (w₁ * x.2 + w₂ * y.2) =
            w₁ * ((a.1 : ℝ) * x.1 + (a.2 : ℝ) * x.2) +
            w₂ * ((a.1 : ℝ) * y.1 + (a.2 : ℝ) * y.2) := by ring
        rw [hlin]
        have h1 := mul_le_mul_of_nonneg_left hx' hw₁.le
        have h2 := mul_le_mul_of_nonneg_left hy' hw₂.le
        have h3 : w₁ * ((m : ℝ) / 1048576) + w₂ * ((m : ℝ) / 1048576) = (m : ℝ) / 1048576 := by
          calc w₁ * ((m : ℝ) / 1048576) + w₂ * ((m : ℝ) / 1048576)
              = (w₁ + w₂) * ((m : ℝ) / 1048576) := by ring
            _ = (m : ℝ) / 1048576 := by rw [hsum, one_mul]
        linarith only [h1, h2, h3]
      have hSubLo : hull2D u₁ ⊆ H_lo := by
        refine convexHull_min ?_ hConvLo
        intro w hw
        rcases hw with rfl | rfl | rfl
        · have h1 : dot2Z a u₁.1 ≤ M := le_max_left _ _
          have h1R : ((dot2Z a u₁.1 : ℤ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1
          dsimp [H_lo, q20ToR2, dot2Z] at h1R ⊢
          push_cast at h1R
          linarith only [h1R]
        · have h1 : dot2Z a u₁.2.1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
          have h1R : ((dot2Z a u₁.2.1 : ℤ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1
          dsimp [H_lo, q20ToR2, dot2Z] at h1R ⊢
          push_cast at h1R
          linarith only [h1R]
        · have h1 : dot2Z a u₁.2.2 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
          have h1R : ((dot2Z a u₁.2.2 : ℤ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1
          dsimp [H_lo, q20ToR2, dot2Z] at h1R ⊢
          push_cast at h1R
          linarith only [h1R]
      have hSubHi : hull2D u₂ ⊆ H_hi := by
        refine convexHull_min ?_ hConvHi
        intro w hw
        rcases hw with rfl | rfl | rfl
        · have h1 : m ≤ dot2Z a u₂.1 := min_le_left _ _
          have h1R : (m : ℝ) ≤ ((dot2Z a u₂.1 : ℤ) : ℝ) := by exact_mod_cast h1
          dsimp [H_hi, q20ToR2, dot2Z] at h1R ⊢
          push_cast at h1R
          linarith only [h1R]
        · have h1 : m ≤ dot2Z a u₂.2.1 := le_trans (min_le_right _ _) (min_le_left _ _)
          have h1R : (m : ℝ) ≤ ((dot2Z a u₂.2.1 : ℤ) : ℝ) := by exact_mod_cast h1
          dsimp [H_hi, q20ToR2, dot2Z] at h1R ⊢
          push_cast at h1R
          linarith only [h1R]
        · have h1 : m ≤ dot2Z a u₂.2.2 := le_trans (min_le_right _ _) (min_le_right _ _)
          have h1R : (m : ℝ) ≤ ((dot2Z a u₂.2.2 : ℤ) : ℝ) := by exact_mod_cast h1
          dsimp [H_hi, q20ToR2, dot2Z] at h1R ⊢
          push_cast at h1R
          linarith only [h1R]
      refine Disjoint.mono hSubLo hSubHi (Set.disjoint_left.mpr ?_)
      intro w hw1 hw2
      have h1 : (a.1 : ℝ) * w.1 + (a.2 : ℝ) * w.2 ≤ (M : ℝ) / 1048576 := hw1
      have h2 : (m : ℝ) / 1048576 ≤ (a.1 : ℝ) * w.1 + (a.2 : ℝ) * w.2 := hw2
      linarith only [h1, h2, hltR]
    intro t₁ t₂ hsep
    rcases List.any_eq_true.mp hsep with ⟨a, _, ha⟩
    dsimp only [sepAxis2Z] at ha
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at ha
    rcases ha with h12 | h21
    · exact hDir a t₁ t₂ h12
    · exact (hDir a t₂ t₁ h21).symm
  let crsPairs : List (ℕ × ℕ) := crsList.map (fun c => (c.1, c.2.1))
  let checkAll7154 : Bool :=
    let c2Arr := (List.range 16).map (corner2Z f6bRin16Q256 16)
    let s2Arr := (List.range 16).map (trunc2Z f6bRin16Q256 16)
    (List.range 112).all (fun i =>
      let tc1 := corner2Z frame6BlueQ256 112 i
      let ts1 := trunc2Z frame6BlueQ256 112 i
      (List.range 16).all (fun j =>
        let tc2 := c2Arr.getD j ((0, 0), (0, 0), (0, 0))
        let ts2 := s2Arr.getD j ((0, 0), (0, 0), (0, 0))
        sepTri2Z tc1 tc2 &&
        sepTri2Z tc1 ts2 &&
        sepTri2Z ts1 tc2 &&
        (crsPairs.contains (i, j) || sepTri2Z ts1 ts2)))
  have hAll7154 : checkAll7154 = true := by
    dsimp only [checkAll7154, crsPairs, crsList, sepTri2Z, sepAxis2Z, dot2Z, bank2D,
      corner2Z, trunc2Z]
    decide
  let checkCrossZ : (ℕ × ℕ × ℤ) → Bool := fun c =>
    let p1z := frame6BlueQ256.getD c.1 (0, 0, 0)
    let p2z := frame6BlueQ256.getD ((c.1 + 1) % 112) (0, 0, 0)
    let q1z := f6bRin16Q256.getD c.2.1 (0, 0, 0)
    let q2z := f6bRin16Q256.getD ((c.2.1 + 1) % 16) (0, 0, 0)
    let dx1 := p2z.1 - p1z.1
    let dy1 := p2z.2.1 - p1z.2.1
    let dz1 := p2z.2.2 - p1z.2.2
    let dx2 := q2z.1 - q1z.1
    let dy2 := q2z.2.1 - q1z.2.1
    let dz2 := q2z.2.2 - q1z.2.2
    let detZ := dx1 * dy2 - dy1 * dx2
    let rx := q1z.1 - p1z.1
    let ry := q1z.2.1 - p1z.2.1
    let numA := rx * dy2 - ry * dx2
    let numB := rx * dy1 - ry * dx1
    let s_det := if 0 < detZ then detZ else -detZ
    let s_A := if 0 < detZ then numA else -numA
    let s_B := if 0 < detZ then numB else -numB
    decide (0 < s_det ∧ 2 * s_det < 4096 * s_A ∧ 4096 * s_A < 4094 * s_det ∧
      2 * s_det < 4096 * s_B ∧ 4096 * s_B < 4094 * s_det ∧
      0 < c.2.2 * (detZ * (p1z.2.2 - q1z.2.2) + numA * dz1 - numB * dz2))
  have hCrs14 : crsList.all checkCrossZ = true := by
    dsimp only [crsList, checkCrossZ]
    decide
  
  have hPairCert : ∀ (i j : ℕ), i < 112 → j < 16 →
      sepTri2Z (corner2Z frame6BlueQ256 112 i) (corner2Z f6bRin16Q256 16 j) = true ∧
      sepTri2Z (corner2Z frame6BlueQ256 112 i) (trunc2Z f6bRin16Q256 16 j) = true ∧
      sepTri2Z (trunc2Z frame6BlueQ256 112 i) (corner2Z f6bRin16Q256 16 j) = true ∧
      ((i, j) ∉ crsPairs →
        sepTri2Z (trunc2Z frame6BlueQ256 112 i) (trunc2Z f6bRin16Q256 16 j) = true) := by
    intro i j hi hj
    have hi_mem : i ∈ List.range 112 := List.mem_range.mpr hi
    have hj_mem : j ∈ List.range 16 := List.mem_range.mpr hj
    have hrow := List.all_eq_true.mp hAll7154 i hi_mem
    have hcell := List.all_eq_true.mp hrow j hj_mem
    have hc2_eq : ((List.range 16).map (corner2Z f6bRin16Q256 16)).getD j ((0, 0), (0, 0), (0, 0)) =
        corner2Z f6bRin16Q256 16 j := by
      have hlen : j < ((List.range 16).map (corner2Z f6bRin16Q256 16)).length := by
        rw [List.length_map, List.length_range]; exact hj
      rw [List.getD_eq_getElem _ _ hlen, List.getElem_map, List.getElem_range]
    have hs2_eq : ((List.range 16).map (trunc2Z f6bRin16Q256 16)).getD j ((0, 0), (0, 0), (0, 0)) =
        trunc2Z f6bRin16Q256 16 j := by
      have hlen : j < ((List.range 16).map (trunc2Z f6bRin16Q256 16)).length := by
        rw [List.length_map, List.length_range]; exact hj
      rw [List.getD_eq_getElem _ _ hlen, List.getElem_map, List.getElem_range]
    rw [hc2_eq, hs2_eq] at hcell
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hcell
    rcases hcell with ⟨⟨⟨hcc, hcs⟩, hsc⟩, hss⟩
    refine ⟨hcc, hcs, hsc, ?_⟩
    intro hnotmem
    rcases hss with hmem | hsep
    · exact False.elim (hnotmem (List.contains_iff_mem.mp hmem))
    · exact hsep
  have hInclBlue := hHullIncl frame6BlueQ256 112 hLenBlueQ (by decide)
  have hInclRin := hHullIncl f6bRin16Q256 16 hLenRinQ (by decide)
  refine ⟨hLkEq, crsList, ?_, rfl⟩
  refine ⟨by rw [hLenBlue]; decide,
          by rw [hLenRin]; decide,
          by norm_num,
          by norm_num,
          by dsimp [crsList]; decide,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hBnd : crsList.all (fun c =>
        decide (c.1 < 112 ∧ c.2.1 < 16 ∧ (c.2.2 = 1 ∨ c.2.2 = -1))) = true := by
      dsimp [crsList]; decide
    intro c hc
    rw [hLenBlue, hLenRin]
    exact of_decide_eq_true (List.all_eq_true.mp hBnd c hc)
  · intro i j
    have hi : i.val < 112 := by rw [← hLenBlue]; exact i.isLt
    have hj : j.val < 16 := by rw [← hLenRin]; exact j.isLt
    exact Disjoint.mono (hInclBlue i).1 (hInclRin j).1
      (hSepSound _ _ (hPairCert i.val j.val hi hj).1)
  · intro i j
    have hi : i.val < 112 := by rw [← hLenBlue]; exact i.isLt
    have hj : j.val < 16 := by rw [← hLenRin]; exact j.isLt
    exact Disjoint.mono (hInclBlue i).1 (hInclRin j).2
      (hSepSound _ _ (hPairCert i.val j.val hi hj).2.1)
  · intro i j
    have hi : i.val < 112 := by rw [← hLenBlue]; exact i.isLt
    have hj : j.val < 16 := by rw [← hLenRin]; exact j.isLt
    exact Disjoint.mono (hInclBlue i).2 (hInclRin j).1
      (hSepSound _ _ (hPairCert i.val j.val hi hj).2.2.1)
  · intro i j hnot
    have hi : i.val < 112 := by rw [← hLenBlue]; exact i.isLt
    have hj : j.val < 16 := by rw [← hLenRin]; exact j.isLt
    exact Disjoint.mono (hInclBlue i).2 (hInclRin j).2
      (hSepSound _ _ ((hPairCert i.val j.val hi hj).2.2.2 hnot))
  · intro c hc hi hj
    have hcc := of_decide_eq_true (List.all_eq_true.mp hCrs14 c hc)
    let p1z := frame6BlueQ256.getD c.1 (0, 0, 0)
    let p2z := frame6BlueQ256.getD ((c.1 + 1) % 112) (0, 0, 0)
    let q1z := f6bRin16Q256.getD c.2.1 (0, 0, 0)
    let q2z := f6bRin16Q256.getD ((c.2.1 + 1) % 16) (0, 0, 0)
    let dx1 : ℤ := p2z.1 - p1z.1
    let dy1 : ℤ := p2z.2.1 - p1z.2.1
    let dz1 : ℤ := p2z.2.2 - p1z.2.2
    let dx2 : ℤ := q2z.1 - q1z.1
    let dy2 : ℤ := q2z.2.1 - q1z.2.1
    let dz2 : ℤ := q2z.2.2 - q1z.2.2
    let detZ : ℤ := dx1 * dy2 - dy1 * dx2
    let rx : ℤ := q1z.1 - p1z.1
    let ry : ℤ := q1z.2.1 - p1z.2.1
    let numA : ℤ := rx * dy2 - ry * dx2
    let numB : ℤ := rx * dy1 - ry * dx1
    let s_det : ℤ := if 0 < detZ then detZ else -detZ
    let s_A : ℤ := if 0 < detZ then numA else -numA
    let s_B : ℤ := if 0 < detZ then numB else -numB
    have hcc' : 0 < s_det ∧ 2 * s_det < 4096 * s_A ∧ 4096 * s_A < 4094 * s_det ∧
        2 * s_det < 4096 * s_B ∧ 4096 * s_B < 4094 * s_det ∧
        0 < c.2.2 * (detZ * (p1z.2.2 - q1z.2.2) + numA * dz1 - numB * dz2) := hcc
    rcases hcc' with ⟨hsdet_pos, hA_lo, hA_hi, hB_lo, hB_hi, hsgn_pos⟩
    have hdetZ_ne : (detZ : ℝ) ≠ 0 := by
      intro h0
      have h0z : detZ = 0 := by exact_mod_cast h0
      dsimp [s_det] at hsdet_pos
      rw [h0z] at hsdet_pos
      omega
    have hBlueGet : ∀ (m : ℕ) (hm : m < frame6BlueVerts.length),
        frame6BlueVerts[m]'hm = q256ToR3 (frame6BlueQ256.getD m (0, 0, 0)) := by
      intro m hm
      have hmQ : m < frame6BlueQ256.length := by rw [hLenBlueQ]; rw [hLenBlue] at hm; exact hm
      change (frame6BlueQ256.map q256ToR3)[m]'(by rw [List.length_map]; exact hmQ) =
        q256ToR3 (frame6BlueQ256.getD m (0, 0, 0))
      rw [List.getElem_map, List.getD_eq_getElem _ _ hmQ]
    have hp1_eq : frame6BlueVerts[c.1]'hi = q256ToR3 p1z := hBlueGet c.1 hi
    have hp2_eq : frame6BlueVerts[(c.1 + 1) % frame6BlueVerts.length]'(
        Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) = q256ToR3 p2z := by
      rw [hBlueGet]; rfl
    have hq1_eq : f6bRin16Verts[c.2.1]'hj = q256ToR3 q1z := hRinGet c.2.1 hj
    have hq2_eq : f6bRin16Verts[(c.2.1 + 1) % f6bRin16Verts.length]'(
        Nat.mod_lt _ (Nat.zero_lt_of_lt hj)) = q256ToR3 q2z := by
      rw [hRinGet]; rfl
    have hdet_eq : ((q256ToR3 p2z - q256ToR3 p1z) 0 * (q256ToR3 q2z - q256ToR3 q1z) 1 -
        (q256ToR3 p2z - q256ToR3 p1z) 1 * (q256ToR3 q2z - q256ToR3 q1z) 0) =
        (detZ : ℝ) / 65536 := by
      dsimp only [detZ, dx1, dy1, dx2, dy2]
      simp only [PiLp.sub_apply, hq0, hq1, Int.cast_sub, Int.cast_mul]
      ring
    dsimp only []
    rw [hp1_eq, hp2_eq, hq1_eq, hq2_eq]
    refine ⟨(numA : ℝ) / (detZ : ℝ), (numB : ℝ) / (detZ : ℝ), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hsdetR : (0 : ℝ) < (s_det : ℝ) := by exact_mod_cast hsdet_pos
      have hAloR : (2 : ℝ) * (s_det : ℝ) < 4096 * (s_A : ℝ) := by exact_mod_cast hA_lo
      have hratio : (numA : ℝ) / (detZ : ℝ) = (s_A : ℝ) / (s_det : ℝ) := by
        dsimp [s_A, s_det]
        split_ifs
        · rfl
        · push_cast; rw [neg_div_neg_eq]
      rw [hratio, lt_div_iff₀ hsdetR]
      linarith only [hAloR]
    · have hsdetR : (0 : ℝ) < (s_det : ℝ) := by exact_mod_cast hsdet_pos
      have hAhiR : (4096 : ℝ) * (s_A : ℝ) < 4094 * (s_det : ℝ) := by exact_mod_cast hA_hi
      have hratio : (numA : ℝ) / (detZ : ℝ) = (s_A : ℝ) / (s_det : ℝ) := by
        dsimp [s_A, s_det]
        split_ifs
        · rfl
        · push_cast; rw [neg_div_neg_eq]
      rw [hratio, div_lt_iff₀ hsdetR]
      linarith only [hAhiR]
    · have hsdetR : (0 : ℝ) < (s_det : ℝ) := by exact_mod_cast hsdet_pos
      have hBloR : (2 : ℝ) * (s_det : ℝ) < 4096 * (s_B : ℝ) := by exact_mod_cast hB_lo
      have hratio : (numB : ℝ) / (detZ : ℝ) = (s_B : ℝ) / (s_det : ℝ) := by
        dsimp [s_B, s_det]
        split_ifs
        · rfl
        · push_cast; rw [neg_div_neg_eq]
      rw [hratio, lt_div_iff₀ hsdetR]
      linarith only [hBloR]
    · have hsdetR : (0 : ℝ) < (s_det : ℝ) := by exact_mod_cast hsdet_pos
      have hBhiR : (4096 : ℝ) * (s_B : ℝ) < 4094 * (s_det : ℝ) := by exact_mod_cast hB_hi
      have hratio : (numB : ℝ) / (detZ : ℝ) = (s_B : ℝ) / (s_det : ℝ) := by
        dsimp [s_B, s_det]
        split_ifs
        · rfl
        · push_cast; rw [neg_div_neg_eq]
      rw [hratio, div_lt_iff₀ hsdetR]
      linarith only [hBhiR]
    · dsimp only [projXY]
      ext <;>
      · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hq0, hq1]
        field_simp [hdetZ_ne]
        dsimp only [numA, numB, detZ, rx, ry, dx1, dy1, dx2, dy2]
        push_cast
        ring
    · rw [hdet_eq]
      exact div_ne_zero hdetZ_ne (by norm_num)
    · have hsgnR : (0 : ℝ) <
          (c.2.2 : ℝ) * ((detZ : ℝ) * ((p1z.2.2 : ℝ) - (q1z.2.2 : ℝ)) +
            (numA : ℝ) * (dz1 : ℝ) - (numB : ℝ) * (dz2 : ℝ)) := by
        exact_mod_cast hsgn_pos
      have hval_eq : (c.2.2 : ℝ) *
          ((q256ToR3 p2z - q256ToR3 p1z) 0 * (q256ToR3 q2z - q256ToR3 q1z) 1 -
           (q256ToR3 p2z - q256ToR3 p1z) 1 * (q256ToR3 q2z - q256ToR3 q1z) 0) *
          ((q256ToR3 p1z 2 + ((numA : ℝ) / (detZ : ℝ)) * (q256ToR3 p2z - q256ToR3 p1z) 2) -
           (q256ToR3 q1z 2 + ((numB : ℝ) / (detZ : ℝ)) * (q256ToR3 q2z - q256ToR3 q1z) 2)) =
          ((c.2.2 : ℝ) * ((detZ : ℝ) * ((p1z.2.2 : ℝ) - (q1z.2.2 : ℝ)) +
            (numA : ℝ) * (dz1 : ℝ) - (numB : ℝ) * (dz2 : ℝ))) / 16777216 := by
        rw [hdet_eq]
        simp only [PiLp.sub_apply, hq2]
        field_simp [hdetZ_ne]
        dsimp only [dz1, dz2]
        push_cast
        ring
      rw [hval_eq]
      exact div_pos hsgnR (by norm_num)


theorem f6b_miter_regularity_and_alignment : ∀ (B_init : Knot),
    B_init.curve = smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ) →
    ContDiff ℝ (⊤ : ℕ∞) (smoothCornerRound f6bMiterVerts (1 / 4096 : ℝ)) ∧
    (∀ θ : ℝ,
      smoothCornerRound f6bMiterVerts (1 / 4096 : ℝ) (θ + 2 * Real.pi) =
        smoothCornerRound f6bMiterVerts (1 / 4096 : ℝ) θ) ∧
    (∀ θ : ℝ,
      smoothCornerRound f6bPushVerts (1 / 4096 : ℝ) θ =
        smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ) θ +
          (1 / 8192 : ℝ) • smoothCornerRound f6bMiterVerts (1 / 4096 : ℝ) θ) ∧
    ContDiff ℝ (⊤ : ℕ∞) (f6bBhor B_init) ∧
    (∀ θ : ℝ, f6bBhor B_init (θ + 2 * Real.pi) = f6bBhor B_init θ) ∧
    (∀ θ : ℝ, (f6bBhor B_init θ 0) ^ 2 + (f6bBhor B_init θ 1) ^ 2 = 1) ∧
    (∀ θ : ℝ,
      (deriv B_init.curve θ 0) * (f6bBhor B_init θ 0) +
        (deriv B_init.curve θ 1) * (f6bBhor B_init θ 1) = 0) ∧
    (∀ θ : ℝ,
      0 < (smoothCornerRound f6bMiterVerts (1 / 4096 : ℝ) θ 0) * (f6bBhor B_init θ 0) +
        (smoothCornerRound f6bMiterVerts (1 / 4096 : ℝ) θ 1) * (f6bBhor B_init θ 1)) :=
by
  intro B_init hB6
  
  have hSymmSmooth : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    unfold symmStep
    exact ((Real.smoothTransition.contDiff.add contDiff_const).sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2
  have hSymmIcc : ∀ x : ℝ, 0 ≤ symmStep x ∧ symmStep x ≤ 1 := by
    intro x
    unfold symmStep
    have h1 := Real.smoothTransition.nonneg x
    have h2 := Real.smoothTransition.le_one x
    have h3 := Real.smoothTransition.nonneg (1 - x)
    have h4 := Real.smoothTransition.le_one (1 - x)
    exact ⟨by linarith, by linarith⟩
  have hSymmZero : ∀ x : ℝ, x ≤ 0 → symmStep x = 0 := by
    intro x hx
    unfold symmStep
    rw [Real.smoothTransition.zero_of_nonpos hx,
        Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 1 - x)]
    ring
  have hSymmOne : ∀ x : ℝ, 1 ≤ x → symmStep x = 1 := by
    intro x hx
    unfold symmStep
    rw [Real.smoothTransition.one_of_one_le hx,
        Real.smoothTransition.zero_of_nonpos (by linarith : 1 - x ≤ 0)]
    ring
  have hSymmRefl : ∀ x : ℝ, symmStep (1 - x) = 1 - symmStep x := by
    intro x
    unfold symmStep
    rw [sub_sub_cancel]
    ring
  have hSymmHalf : ∀ x : ℝ, 1 / 2 ≤ x → 1 / 2 ≤ symmStep x := by
    intro x hx
    unfold symmStep
    have hm : Real.smoothTransition (1 - x) ≤ Real.smoothTransition x :=
      Real.smoothTransition.monotone (by linarith)
    linarith
  have hUnitProps :
      ContDiff ℝ (⊤ : ℕ∞) smoothAbsUnit ∧
      (∀ w : ℝ, HasDerivAt smoothAbsUnit (2 * symmStep ((w + 1) / 2) - 1) w) ∧
      (∀ w : ℝ, smoothAbsUnit (-w) = smoothAbsUnit w) ∧
      (∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w) ∧
      (∀ w : ℝ, |w| ≤ smoothAbsUnit w) ∧
      (∀ w : ℝ, |w| ≤ 1 → smoothAbsUnit w ≤ 1) := by
    let ψ : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
    have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ :=
      (contDiff_const.mul (hSymmSmooth.comp ((contDiff_id.add contDiff_const).div_const 2))).sub
        contDiff_const
    have hψ_cont : Continuous ψ := hψ_smooth.continuous
    have hUnitDeriv : ∀ w : ℝ, HasDerivAt smoothAbsUnit (ψ w) w := by
      intro w
      unfold smoothAbsUnit
      have hInt : HasDerivAt (fun x => intervalIntegral ψ (-1) x MeasureTheory.volume) (ψ w) w :=
        intervalIntegral.integral_hasDerivAt_right
          (hψ_cont.intervalIntegrable (-1) w)
          (hψ_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds w))
          hψ_cont.continuousAt
      simpa using hInt.const_add 1
    have hUnitDiff : Differentiable ℝ smoothAbsUnit := fun w => (hUnitDeriv w).differentiableAt
    have hUnitDerivEq : deriv smoothAbsUnit = ψ := funext fun w => (hUnitDeriv w).deriv
    have hUnitSmooth : ContDiff ℝ (⊤ : ℕ∞) smoothAbsUnit := by
      rw [contDiff_infty]
      intro m
      cases m with
      | zero =>
        rw [Nat.cast_zero]
        exact contDiff_zero.mpr hUnitDiff.continuous
      | succ m =>
        rw [Nat.cast_succ, contDiff_succ_iff_deriv]
        refine ⟨hUnitDiff, ?_, ?_⟩
        · intro hm
          exact False.elim (WithTop.coe_ne_top hm)
        · rw [hUnitDerivEq]
          exact hψ_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
    have hUnitEven : ∀ w : ℝ, smoothAbsUnit (-w) = smoothAbsUnit w := by
      let fev : ℝ → ℝ := fun w => smoothAbsUnit (-w) - smoothAbsUnit w
      have hfev_deriv : ∀ w : ℝ, HasDerivAt fev 0 w := by
        intro w
        have h1 : HasDerivAt (fun x : ℝ => smoothAbsUnit (-x)) (ψ (-w) * (-1)) w := by
          simpa only [Function.comp_def] using (hUnitDeriv (-w)).comp w (hasDerivAt_id w).neg
        have h2 := h1.sub (hUnitDeriv w)
        have hzero : ψ (-w) * (-1) - ψ w = 0 := by
          dsimp [ψ]
          have harg : (-w + 1) / 2 = 1 - (w + 1) / 2 := by ring
          rw [harg, hSymmRefl]
          ring
        rwa [hzero] at h2
      have hfev_diff : Differentiable ℝ fev := fun w => (hfev_deriv w).differentiableAt
      have hfev_d0 : ∀ w : ℝ, deriv fev w = 0 := fun w => (hfev_deriv w).deriv
      intro w
      have hconst := is_const_of_deriv_eq_zero hfev_diff hfev_d0 w 0
      dsimp [fev] at hconst
      simp only [neg_zero, sub_self] at hconst
      linarith
    have hUnitNegOne : smoothAbsUnit (-1) = 1 := by
      unfold smoothAbsUnit
      simp
    have hUnitOne : smoothAbsUnit 1 = 1 := by
      have h := hUnitEven 1
      linarith
    let g1 : ℝ → ℝ := fun w => w - smoothAbsUnit w
    have hg1_deriv : ∀ w : ℝ, HasDerivAt g1 (1 - ψ w) w :=
      fun w => (hasDerivAt_id w).sub (hUnitDeriv w)
    have hg1_mono : Monotone g1 := by
      refine monotone_of_deriv_nonneg (fun w => (hg1_deriv w).differentiableAt) (fun w => ?_)
      rw [(hg1_deriv w).deriv]
      dsimp [ψ]
      linarith [(hSymmIcc ((w + 1) / 2)).2]
    have hg1_anti : AntitoneOn g1 (Set.Ici 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 1)
        (fun w _ => (hg1_deriv w).continuousAt.continuousWithinAt)
        (fun w _ => (hg1_deriv w).differentiableAt.differentiableWithinAt)
        (fun w hw => ?_)
      rw [interior_Ici] at hw
      have hw1 : (1 : ℝ) < w := hw
      rw [(hg1_deriv w).deriv]
      dsimp [ψ]
      rw [hSymmOne ((w + 1) / 2) (by linarith)]
      norm_num
    have hUnitOuter : ∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w := by
      intro w hw
      have hle : g1 w ≤ g1 1 := hg1_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw) hw
      have hge : g1 1 ≤ g1 w := hg1_mono hw
      dsimp [g1] at hle hge
      linarith
    have hUnitGe : ∀ w : ℝ, w ≤ smoothAbsUnit w := by
      intro w
      by_cases hw : w ≤ 1
      · have h := hg1_mono hw
        dsimp [g1] at h
        linarith
      · rw [hUnitOuter w (le_of_not_ge hw)]
    have hUnitAbsLe : ∀ w : ℝ, |w| ≤ smoothAbsUnit w := by
      intro w
      rcases le_total 0 w with hw | hw
      · rw [abs_of_nonneg hw]; exact hUnitGe w
      · rw [abs_of_nonpos hw, ← hUnitEven w]; exact hUnitGe (-w)
    have hUnitMonoPos : MonotoneOn smoothAbsUnit (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        hUnitDiff.continuous.continuousOn
        hUnitDiff.differentiableOn
        (fun w hw => ?_)
      rw [interior_Ici] at hw
      have hw0 : (0 : ℝ) < w := hw
      rw [(hUnitDeriv w).deriv]
      dsimp [ψ]
      have hh := hSymmHalf ((w + 1) / 2) (by linarith)
      linarith
    have hUnitUpper : ∀ w : ℝ, |w| ≤ 1 → smoothAbsUnit w ≤ 1 := by
      intro w hw
      have habs_eq : smoothAbsUnit |w| = smoothAbsUnit w := by
        rcases abs_choice w with h | h <;> simp [h, hUnitEven]
      rw [← habs_eq, ← hUnitOne]
      exact hUnitMonoPos (Set.mem_Ici.mpr (abs_nonneg w))
        (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1)) hw
    exact ⟨hUnitSmooth, hUnitDeriv, hUnitEven, hUnitOuter, hUnitAbsLe, hUnitUpper⟩
  rcases hUnitProps with ⟨hUnitSmooth, hUnitDeriv, hUnitEven, hUnitOuter, hUnitAbsLe, hUnitUpper⟩
  have hAbsEq : ∀ u : ℝ,
      smoothAbs (1 / 4096 : ℝ) u = (1 / 4096 : ℝ) * smoothAbsUnit (u / (1 / 4096 : ℝ)) := by
    intro u
    unfold smoothAbs
    exact if_neg (by norm_num)
  have hAbsSmooth : ContDiff ℝ (⊤ : ℕ∞) (smoothAbs (1 / 4096 : ℝ)) := by
    have hfn : smoothAbs (1 / 4096 : ℝ) =
        fun u => (1 / 4096 : ℝ) * smoothAbsUnit (u / (1 / 4096 : ℝ)) := funext hAbsEq
    rw [hfn]
    exact contDiff_const.mul (hUnitSmooth.comp (contDiff_id.div_const _))
  have hAbsPos : ∀ u : ℝ, (1 / 4096 : ℝ) ≤ u → smoothAbs (1 / 4096 : ℝ) u = u := by
    intro u hu
    rw [hAbsEq u, hUnitOuter (u / (1 / 4096 : ℝ)) (by linarith)]
    ring
  have hAbsNeg : ∀ u : ℝ, u ≤ -(1 / 4096 : ℝ) → smoothAbs (1 / 4096 : ℝ) u = -u := by
    intro u hu
    rw [hAbsEq u, ← hUnitEven (u / (1 / 4096 : ℝ)),
        hUnitOuter (-(u / (1 / 4096 : ℝ))) (by linarith)]
    ring
  have hAbsLower : ∀ u : ℝ, |u| ≤ smoothAbs (1 / 4096 : ℝ) u := by
    intro u
    rw [hAbsEq u]
    have h := hUnitAbsLe (u / (1 / 4096 : ℝ))
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4096)] at h
    linarith
  have hAbsUpper : ∀ u : ℝ, |u| ≤ (1 / 4096 : ℝ) → smoothAbs (1 / 4096 : ℝ) u ≤ (1 / 4096 : ℝ) := by
    intro u hu
    rw [hAbsEq u]
    have h : |u / (1 / 4096 : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4096)]
      linarith
    have h2 := hUnitUpper (u / (1 / 4096 : ℝ)) h
    linarith
  have hAbsDeriv : ∀ u : ℝ,
      HasDerivAt (smoothAbs (1 / 4096 : ℝ))
        (2 * symmStep ((u + (1 / 4096 : ℝ)) / (2 * (1 / 4096 : ℝ))) - 1) u := by
    intro u
    have hfn : smoothAbs (1 / 4096 : ℝ) =
        fun x => (1 / 4096 : ℝ) * smoothAbsUnit (x / (1 / 4096 : ℝ)) := funext hAbsEq
    rw [hfn]
    have h1 : HasDerivAt (fun x : ℝ => x / (1 / 4096 : ℝ)) (1 / (1 / 4096 : ℝ)) u := by
      simpa using (hasDerivAt_id u).div_const (1 / 4096 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => smoothAbsUnit (x / (1 / 4096 : ℝ)))
        ((2 * symmStep ((u / (1 / 4096 : ℝ) + 1) / 2) - 1) * (1 / (1 / 4096 : ℝ))) u := by
      simpa only [Function.comp_def] using (hUnitDeriv (u / (1 / 4096 : ℝ))).comp u h1
    have h3 := h2.const_mul (1 / 4096 : ℝ)
    have hval : (1 / 4096 : ℝ) *
        ((2 * symmStep ((u / (1 / 4096 : ℝ) + 1) / 2) - 1) * (1 / (1 / 4096 : ℝ))) =
        2 * symmStep ((u + (1 / 4096 : ℝ)) / (2 * (1 / 4096 : ℝ))) - 1 := by
      have harg : (u / (1 / 4096 : ℝ) + 1) / 2 =
          (u + (1 / 4096 : ℝ)) / (2 * (1 / 4096 : ℝ)) := by ring
      rw [harg]
      ring
    rwa [hval] at h3
  
  have hSCR_getD : ∀ (L : List R3) (hL : L.length ≠ 0) (θ : ℝ),
      let n : ℕ := L.length
      let s : ℝ := (n : ℝ) * θ / (2 * Real.pi)
      let k : ℤ := Int.floor (s + 1 / 2)
      let u : ℝ := s - (k : ℝ)
      let idx : ℕ := (k % (n : ℤ)).toNat
      let v_prev : R3 := L.getD ((idx + n - 1) % n) 0
      let v_curr : R3 := L.getD (idx % n) 0
      let v_next : R3 := L.getD ((idx + 1) % n) 0
      let d_in : R3 := v_curr - v_prev
      let d_out : R3 := v_next - v_curr
      smoothCornerRound L (1 / 4096 : ℝ) θ =
        v_curr + (u / 2) • (d_in + d_out) +
          (smoothAbs (1 / 4096 : ℝ) u / 2) • (d_out - d_in) := by
    intro L hL θ
    have hGetD : ∀ (j : ℕ) (hj : j < L.length), L[j]'hj = L.getD j 0 :=
      fun j hj => (List.getD_eq_getElem L 0 hj).symm
    unfold smoothCornerRound
    rw [dif_neg hL]
    dsimp only
    simp only [hGetD]
  have hSCR_112 : ∀ (L : List R3) (hL : L.length = 112) (θ : ℝ),
      let s : ℝ := 112 * θ / (2 * Real.pi)
      let k : ℤ := Int.floor (s + 1 / 2)
      let u : ℝ := s - (k : ℝ)
      let idx : ℕ := (k % 112).toNat
      let v_prev : R3 := L.getD ((idx + 111) % 112) 0
      let v_curr : R3 := L.getD (idx % 112) 0
      let v_next : R3 := L.getD ((idx + 1) % 112) 0
      let d_in : R3 := v_curr - v_prev
      let d_out : R3 := v_next - v_curr
      smoothCornerRound L (1 / 4096 : ℝ) θ =
        v_curr + (u / 2) • (d_in + d_out) +
          (smoothAbs (1 / 4096 : ℝ) u / 2) • (d_out - d_in) := by
    intro L hL θ
    have h0 := hSCR_getD L (by omega) θ
    dsimp only at h0 ⊢
    rw [hL] at h0
    simp only [Nat.cast_ofNat] at h0
    exact h0
  have hIdx112 : ∀ m : ℤ,
      ((m + 112) % 112).toNat = (m % 112).toNat ∧
      ((m + 1) % 112).toNat % 112 = ((m % 112).toNat + 1) % 112 ∧
      (((m + 1) % 112).toNat + 111) % 112 = (m % 112).toNat % 112 := by
    intro m
    omega
  have hPoly112 : ∀ (V : List R3) (hV : V.length = 112),
      ContDiff ℝ (⊤ : ℕ∞) (smoothCornerRound V (1 / 4096 : ℝ)) ∧
      (∀ θ : ℝ,
        smoothCornerRound V (1 / 4096 : ℝ) (θ + 2 * Real.pi) =
          smoothCornerRound V (1 / 4096 : ℝ) θ) ∧
      (∀ θ : ℝ,
        let s := 112 * θ / (2 * Real.pi)
        let k := Int.floor (s + 1 / 2)
        let u := s - (k : ℝ)
        let τ := symmStep ((u + (1 / 4096 : ℝ)) / (2 * (1 / 4096 : ℝ)))
        let idx := (k % 112).toNat
        let vp := V.getD ((idx + 111) % 112) 0
        let vc := V.getD (idx % 112) 0
        let vn := V.getD ((idx + 1) % 112) 0
        deriv (smoothCornerRound V (1 / 4096 : ℝ)) θ =
          (112 / (2 * Real.pi)) • ((1 - τ) • (vc - vp) + τ • (vn - vc))) := by
    intro V hV
    let Fk : ℤ → ℝ → R3 := fun k θ =>
      let idx := (k % 112).toNat
      let vp := V.getD ((idx + 111) % 112) 0
      let vc := V.getD (idx % 112) 0
      let vn := V.getD ((idx + 1) % 112) 0
      let u := 112 * θ / (2 * Real.pi) - (k : ℝ)
      vc + (u / 2) • ((vc - vp) + (vn - vc)) +
        (smoothAbs (1 / 4096 : ℝ) u / 2) • ((vn - vc) - (vc - vp))
    have hSCR_eq_Fk : ∀ θ : ℝ,
        smoothCornerRound V (1 / 4096 : ℝ) θ =
          Fk (Int.floor (112 * θ / (2 * Real.pi) + 1 / 2)) θ :=
      fun θ => hSCR_112 V hV θ
    have hFk_smooth : ∀ k : ℤ, ContDiff ℝ (⊤ : ℕ∞) (Fk k) := by
      intro k
      dsimp only [Fk]
      have hu_sm : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => 112 * θ / (2 * Real.pi) - (k : ℝ)) :=
        ((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const
      exact (contDiff_const.add ((hu_sm.div_const 2).smul contDiff_const)).add
        (((hAbsSmooth.comp hu_sm).div_const 2).smul contDiff_const)
    have hFk_deriv : ∀ (k : ℤ) (θ : ℝ),
        let u := 112 * θ / (2 * Real.pi) - (k : ℝ)
        let τ := symmStep ((u + (1 / 4096 : ℝ)) / (2 * (1 / 4096 : ℝ)))
        let idx := (k % 112).toNat
        let vp := V.getD ((idx + 111) % 112) 0
        let vc := V.getD (idx % 112) 0
        let vn := V.getD ((idx + 1) % 112) 0
        HasDerivAt (Fk k)
          ((112 / (2 * Real.pi)) • ((1 - τ) • (vc - vp) + τ • (vn - vc))) θ := by
      intro k θ
      dsimp only [Fk]
      let u := 112 * θ / (2 * Real.pi) - (k : ℝ)
      let τ := symmStep ((u + (1 / 4096 : ℝ)) / (2 * (1 / 4096 : ℝ)))
      let idx := (k % 112).toNat
      let vp := V.getD ((idx + 111) % 112) 0
      let vc := V.getD (idx % 112) 0
      let vn := V.getD ((idx + 1) % 112) 0
      have hs_deriv : HasDerivAt (fun t : ℝ => 112 * t / (2 * Real.pi) - (k : ℝ))
          (112 / (2 * Real.pi)) θ := by
        have h1 : HasDerivAt (fun t : ℝ => 112 * t / (2 * Real.pi))
            (112 * 1 / (2 * Real.pi)) θ :=
          ((hasDerivAt_id θ).const_mul 112).div_const (2 * Real.pi)
        simpa using h1.sub_const (k : ℝ)
      have hu_half : HasDerivAt (fun t : ℝ => (112 * t / (2 * Real.pi) - (k : ℝ)) / 2)
          ((112 / (2 * Real.pi)) / 2) θ := hs_deriv.div_const 2
      have hg_comp : HasDerivAt
          (fun t : ℝ => smoothAbs (1 / 4096 : ℝ) (112 * t / (2 * Real.pi) - (k : ℝ)))
          ((2 * τ - 1) * (112 / (2 * Real.pi))) θ := by
        simpa only [Function.comp_def] using (hAbsDeriv u).comp θ hs_deriv
      have hg_half := hg_comp.div_const 2
      have hsum := ((hu_half.smul_const ((vc - vp) + (vn - vc))).const_add vc).add
        (hg_half.smul_const ((vn - vc) - (vc - vp)))
      convert hsum using 1
      ext c
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hFk_agree : ∀ (k : ℤ) (θ : ℝ),
        (k : ℝ) - 3 / 4 < 112 * θ / (2 * Real.pi) →
        112 * θ / (2 * Real.pi) < (k : ℝ) + 3 / 4 →
        smoothCornerRound V (1 / 4096 : ℝ) θ = Fk k θ := by
      intro k θ hlo hhi
      let s := 112 * θ / (2 * Real.pi)
      let m := Int.floor (s + 1 / 2)
      rw [hSCR_eq_Fk θ]
      change Fk m θ = Fk k θ
      have hm_le : (m : ℝ) ≤ s + 1 / 2 := Int.floor_le (s + 1 / 2)
      have hm_lt : s + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (s + 1 / 2)
      have h1 : ((k - 2 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
      have h2 : (m : ℝ) < ((k + 2 : ℤ) : ℝ) := by push_cast; linarith
      have h1z : k - 2 < m := Int.cast_lt.mp h1
      have h2z : m < k + 2 := Int.cast_lt.mp h2
      have hcases : m = k - 1 ∨ m = k ∨ m = k + 1 := by omega
      rcases hcases with hmk | hmk | hmk
      · rw [hmk]
        have hm_lt' : s + 1 / 2 < ((k - 1 : ℤ) : ℝ) + 1 := by rwa [hmk] at hm_lt
        have hu1 : (1 / 4096 : ℝ) ≤ s - ((k - 1 : ℤ) : ℝ) := by push_cast; linarith
        have hu2 : s - (k : ℝ) ≤ -(1 / 4096 : ℝ) := by push_cast at hm_lt'; linarith
        have hkm1 : (k - 1) + 1 = k := sub_add_cancel k 1
        have hsh1 : (((k - 1) % 112).toNat + 1) % 112 = (k % 112).toNat % 112 := by
          have h := (hIdx112 (k - 1)).2.1
          rw [hkm1] at h
          exact h.symm
        have hsh2 : ((k - 1) % 112).toNat % 112 = ((k % 112).toNat + 111) % 112 := by
          have h := (hIdx112 (k - 1)).2.2
          rw [hkm1] at h
          exact h.symm
        dsimp only [Fk]
        change _ + ((s - ((k - 1 : ℤ) : ℝ)) / 2) • _ +
            (smoothAbs (1 / 4096 : ℝ) (s - ((k - 1 : ℤ) : ℝ)) / 2) • _ =
          _ + ((s - (k : ℝ)) / 2) • _ +
            (smoothAbs (1 / 4096 : ℝ) (s - (k : ℝ)) / 2) • _
        rw [hAbsPos _ hu1, hAbsNeg _ hu2, hsh1, hsh2]
        ext c
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        push_cast
        ring
      · rw [hmk]
      · rw [hmk]
        have hm_le' : ((k + 1 : ℤ) : ℝ) ≤ s + 1 / 2 := by rwa [hmk] at hm_le
        have hu1 : s - ((k + 1 : ℤ) : ℝ) ≤ -(1 / 4096 : ℝ) := by push_cast; linarith
        have hu2 : (1 / 4096 : ℝ) ≤ s - (k : ℝ) := by push_cast at hm_le'; linarith
        have hsh1 := (hIdx112 k).2.1
        have hsh2 := (hIdx112 k).2.2
        dsimp only [Fk]
        change _ + ((s - ((k + 1 : ℤ) : ℝ)) / 2) • _ +
            (smoothAbs (1 / 4096 : ℝ) (s - ((k + 1 : ℤ) : ℝ)) / 2) • _ =
          _ + ((s - (k : ℝ)) / 2) • _ +
            (smoothAbs (1 / 4096 : ℝ) (s - (k : ℝ)) / 2) • _
        rw [hAbsNeg _ hu1, hAbsPos _ hu2, hsh1, hsh2]
        ext c
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        push_cast
        ring
    have hEvAt : ∀ θ₀ : ℝ,
        smoothCornerRound V (1 / 4096 : ℝ) =ᶠ[nhds θ₀]
          Fk (Int.floor (112 * θ₀ / (2 * Real.pi) + 1 / 2)) := by
      intro θ₀
      let k₀ := Int.floor (112 * θ₀ / (2 * Real.pi) + 1 / 2)
      let W : Set ℝ := {θ : ℝ |
        (k₀ : ℝ) - 3 / 4 < 112 * θ / (2 * Real.pi) ∧
        112 * θ / (2 * Real.pi) < (k₀ : ℝ) + 3 / 4}
      have hs_cont : Continuous (fun θ : ℝ => 112 * θ / (2 * Real.pi)) :=
        (continuous_const.mul continuous_id).div_const _
      have hW_open : IsOpen W :=
        (isOpen_lt continuous_const hs_cont).inter (isOpen_lt hs_cont continuous_const)
      have hlo₀ : (k₀ : ℝ) ≤ 112 * θ₀ / (2 * Real.pi) + 1 / 2 := Int.floor_le _
      have hhi₀ : 112 * θ₀ / (2 * Real.pi) + 1 / 2 < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
      have hθ₀_W : θ₀ ∈ W := ⟨by linarith, by linarith⟩
      exact Filter.eventuallyEq_of_mem (hW_open.mem_nhds hθ₀_W)
        (fun θ hθ => hFk_agree k₀ θ hθ.1 hθ.2)
    refine ⟨?_, ?_, ?_⟩
    · exact contDiff_iff_contDiffAt.mpr
        (fun θ₀ => (hFk_smooth _).contDiffAt.congr_of_eventuallyEq (hEvAt θ₀))
    · intro θ
      let s := 112 * θ / (2 * Real.pi)
      let k := Int.floor (s + 1 / 2)
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      have hs_add : 112 * (θ + 2 * Real.pi) / (2 * Real.pi) + 1 / 2 =
          (s + 1 / 2) + ((112 : ℤ) : ℝ) := by
        dsimp [s]
        push_cast
        field_simp [hpi]
        ring
      have hk_add : Int.floor (112 * (θ + 2 * Real.pi) / (2 * Real.pi) + 1 / 2) = k + 112 := by
        rw [hs_add, Int.floor_add_intCast]
      have hu_add : 112 * (θ + 2 * Real.pi) / (2 * Real.pi) - ((k + 112 : ℤ) : ℝ) =
          s - (k : ℝ) := by
        dsimp [s]
        push_cast
        field_simp [hpi]
        ring
      rw [hSCR_eq_Fk (θ + 2 * Real.pi), hSCR_eq_Fk θ, hk_add]
      change Fk (k + 112) (θ + 2 * Real.pi) = Fk k θ
      dsimp only [Fk]
      rw [hu_add, (hIdx112 k).1]
    · intro θ₀
      exact ((hFk_deriv _ θ₀).congr_of_eventuallyEq (hEvAt θ₀)).deriv
  
  have hLenBlueQ : frame6BlueQ256.length = 112 := rfl
  have hLenMiterQ : f6bMiterQ64.length = 112 := rfl
  have hLenBlue : frame6BlueVerts.length = 112 := by
    unfold frame6BlueVerts; rw [List.length_map, hLenBlueQ]
  have hLenMiter : f6bMiterVerts.length = 112 := by
    unfold f6bMiterVerts; rw [List.length_map, hLenMiterQ]
  have hLenPush : f6bPushVerts.length = 112 := by
    unfold f6bPushVerts; rw [List.length_zipWith, hLenBlue, hLenMiter]; rfl
  have hMiterPoly := hPoly112 f6bMiterVerts hLenMiter
  have hBluePoly := hPoly112 frame6BlueVerts hLenBlue
  have hPushGetD : ∀ j : ℕ, j < 112 →
      f6bPushVerts.getD j 0 =
        frame6BlueVerts.getD j 0 + (1 / 8192 : ℝ) • f6bMiterVerts.getD j 0 := by
    intro j hj
    rw [List.getD_eq_getElem f6bPushVerts 0 (by rw [hLenPush]; exact hj),
        List.getD_eq_getElem frame6BlueVerts 0 (by rw [hLenBlue]; exact hj),
        List.getD_eq_getElem f6bMiterVerts 0 (by rw [hLenMiter]; exact hj)]
    unfold f6bPushVerts
    rw [List.getElem_zipWith]
  have hPushEq : ∀ θ : ℝ,
      smoothCornerRound f6bPushVerts (1 / 4096 : ℝ) θ =
        smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ) θ +
          (1 / 8192 : ℝ) • smoothCornerRound f6bMiterVerts (1 / 4096 : ℝ) θ := by
    intro θ
    rw [hSCR_112 f6bPushVerts hLenPush θ,
        hSCR_112 frame6BlueVerts hLenBlue θ,
        hSCR_112 f6bMiterVerts hLenMiter θ]
    let idx := (Int.floor (112 * θ / (2 * Real.pi) + 1 / 2) % 112).toNat
    have hp : (idx + 111) % 112 < 112 := Nat.mod_lt _ (by decide)
    have hc : idx % 112 < 112 := Nat.mod_lt _ (by decide)
    have hn : (idx + 1) % 112 < 112 := Nat.mod_lt _ (by decide)
    change f6bPushVerts.getD (idx % 112) 0 + _ + _ = _
    rw [hPushGetD ((idx + 111) % 112) hp,
        hPushGetD (idx % 112) hc,
        hPushGetD ((idx + 1) % 112) hn]
    generalize frame6BlueVerts.getD ((idx + 111) % 112) 0 = bp
    generalize frame6BlueVerts.getD (idx % 112) 0 = bc
    generalize frame6BlueVerts.getD ((idx + 1) % 112) 0 = bn
    generalize f6bMiterVerts.getD ((idx + 111) % 112) 0 = mp
    generalize f6bMiterVerts.getD (idx % 112) 0 = mc
    generalize f6bMiterVerts.getD ((idx + 1) % 112) 0 = mn
    ext c
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  
  let det2R : R3 → R3 → ℝ := fun a b => a 0 * b 1 - a 1 * b 0
  have hCellPos : ∀ idx : ℕ, idx < 112 →
      let prv := (idx + 111) % 112
      let nxt := (idx + 1) % 112
      let din := frame6BlueVerts.getD idx 0 - frame6BlueVerts.getD prv 0
      let dout := frame6BlueVerts.getD nxt 0 - frame6BlueVerts.getD idx 0
      let Mp := f6bMiterVerts.getD prv 0
      let Mc := f6bMiterVerts.getD idx 0
      let Mn := f6bMiterVerts.getD nxt 0
      let Pm := (4095 / 4096 : ℝ) • Mc + (1 / 4096 : ℝ) • Mp
      let Pp := (4095 / 4096 : ℝ) • Mc + (1 / 4096 : ℝ) • Mn
      0 < det2R din Mp ∧ 0 < det2R din Mc ∧
      0 < det2R dout Mc ∧ 0 < det2R dout Mn ∧
      0 < det2R din Pm ∧ 0 < det2R din Pp ∧
      0 < det2R dout Pm ∧ 0 < det2R dout Pp := by
    let subZ3 : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) :=
      fun a b => (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)
    let lerp4096Z3 : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) :=
      fun mc mnb => (4095 * mc.1 + mnb.1, 4095 * mc.2.1 + mnb.2.1, 4095 * mc.2.2 + mnb.2.2)
    let det2Z : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℤ :=
      fun a b => a.1 * b.2.1 - a.2.1 * b.1
    let check8 : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) →
        (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → Bool :=
      fun dinZ doutZ mp mc mn pm pp =>
        decide (0 < det2Z dinZ mp) && decide (0 < det2Z dinZ mc) &&
        decide (0 < det2Z doutZ mc) && decide (0 < det2Z doutZ mn) &&
        decide (0 < det2Z dinZ pm) && decide (0 < det2Z dinZ pp) &&
        decide (0 < det2Z doutZ pm) && decide (0 < det2Z doutZ pp)
    let cellOk : ℕ → Bool := fun i =>
      let prv := (i + 111) % 112
      let nxt := (i + 1) % 112
      let dinZ := subZ3 (frame6BlueQ256.getD i (0, 0, 0)) (frame6BlueQ256.getD prv (0, 0, 0))
      let doutZ := subZ3 (frame6BlueQ256.getD nxt (0, 0, 0)) (frame6BlueQ256.getD i (0, 0, 0))
      let mp := f6bMiterQ64.getD prv (0, 0, 0)
      let mc := f6bMiterQ64.getD i (0, 0, 0)
      let mn := f6bMiterQ64.getD nxt (0, 0, 0)
      let pm := lerp4096Z3 mc mp
      let pp := lerp4096Z3 mc mn
      check8 dinZ doutZ mp mc mn pm pp
    have hCellsOk : ((List.range 112).all cellOk) = true := by decide
    have hUnpack8 : ∀ (dinZ doutZ mp mc mn pm pp : ℤ × ℤ × ℤ),
        check8 dinZ doutZ mp mc mn pm pp = true →
        0 < det2Z dinZ mp ∧ 0 < det2Z dinZ mc ∧
        0 < det2Z doutZ mc ∧ 0 < det2Z doutZ mn ∧
        0 < det2Z dinZ pm ∧ 0 < det2Z dinZ pp ∧
        0 < det2Z doutZ pm ∧ 0 < det2Z doutZ pp := by
      intro dinZ doutZ mp mc mn pm pp h
      dsimp only [check8] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
      exact h
    have hBridgeSeg : ∀ (q1 q2 m : ℤ × ℤ × ℤ),
        det2R (q256ToR3 q2 - q256ToR3 q1) (q64ToR3 m) =
          (det2Z (subZ3 q2 q1) m : ℝ) / 16384 := by
      intro q1 q2 m
      dsimp only [det2R, det2Z, subZ3]
      simp only [q256ToR3, q64ToR3, BraidClosure.mkR3, PiLp.sub_apply]
      norm_num
      ring
    have hBridgeCor : ∀ (q1 q2 mc mnb : ℤ × ℤ × ℤ),
        det2R (q256ToR3 q2 - q256ToR3 q1)
            ((4095 / 4096 : ℝ) • q64ToR3 mc + (1 / 4096 : ℝ) • q64ToR3 mnb) =
          (det2Z (subZ3 q2 q1) (lerp4096Z3 mc mnb) : ℝ) / 67108864 := by
      intro q1 q2 mc mnb
      dsimp only [det2R, det2Z, subZ3, lerp4096Z3]
      simp only [q256ToR3, q64ToR3, BraidClosure.mkR3,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      norm_num
      ring
    have hBlueGetD : ∀ j : ℕ, j < 112 →
        frame6BlueVerts.getD j 0 = q256ToR3 (frame6BlueQ256.getD j (0, 0, 0)) := by
      intro j hj
      rw [List.getD_eq_getElem frame6BlueVerts 0 (by rw [hLenBlue]; exact hj)]
      unfold frame6BlueVerts
      rw [List.getElem_map]
      exact congrArg q256ToR3
        ((List.getD_eq_getElem frame6BlueQ256 (0, 0, 0) (by rw [hLenBlueQ]; exact hj)).symm)
    have hMiterGetD : ∀ j : ℕ, j < 112 →
        f6bMiterVerts.getD j 0 = q64ToR3 (f6bMiterQ64.getD j (0, 0, 0)) := by
      intro j hj
      rw [List.getD_eq_getElem f6bMiterVerts 0 (by rw [hLenMiter]; exact hj)]
      unfold f6bMiterVerts
      rw [List.getElem_map]
      exact congrArg q64ToR3
        ((List.getD_eq_getElem f6bMiterQ64 (0, 0, 0) (by rw [hLenMiterQ]; exact hj)).symm)
    have hPosSeg : ∀ {z : ℤ}, 0 < z → 0 < (z : ℝ) / 16384 :=
      fun hz => div_pos (Int.cast_pos.mpr hz) (by norm_num)
    have hPosCor : ∀ {z : ℤ}, 0 < z → 0 < (z : ℝ) / 67108864 :=
      fun hz => div_pos (Int.cast_pos.mpr hz) (by norm_num)
    intro idx hidx
    have hok : cellOk idx = true := List.all_eq_true.mp hCellsOk idx (List.mem_range.mpr hidx)
    rcases hUnpack8 _ _ _ _ _ _ _ hok with ⟨hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz8⟩
    have hprv : (idx + 111) % 112 < 112 := Nat.mod_lt _ (by decide)
    have hnxt : (idx + 1) % 112 < 112 := Nat.mod_lt _ (by decide)
    dsimp only
    rw [hBlueGetD idx hidx, hBlueGetD ((idx + 111) % 112) hprv, hBlueGetD ((idx + 1) % 112) hnxt,
        hMiterGetD ((idx + 111) % 112) hprv, hMiterGetD idx hidx, hMiterGetD ((idx + 1) % 112) hnxt]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hBridgeSeg]; exact hPosSeg hz1
    · rw [hBridgeSeg]; exact hPosSeg hz2
    · rw [hBridgeSeg]; exact hPosSeg hz3
    · rw [hBridgeSeg]; exact hPosSeg hz4
    · rw [hBridgeCor]; exact hPosCor hz5
    · rw [hBridgeCor]; exact hPosCor hz6
    · rw [hBridgeCor]; exact hPosCor hz7
    · rw [hBridgeCor]; exact hPosCor hz8
  have hDetPos : ∀ θ : ℝ,
      0 < det2R (deriv B_init.curve θ) (smoothCornerRound f6bMiterVerts (1 / 4096 : ℝ) θ) := by
    have hDetSmulL : ∀ (c : ℝ) (a b : R3), det2R (c • a) b = c * det2R a b := by
      intro c a b; dsimp only [det2R]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
    have hDetCombL : ∀ (α β : ℝ) (a1 a2 b : R3),
        det2R (α • a1 + β • a2) b = α * det2R a1 b + β * det2R a2 b := by
      intro α β a1 a2 b
      dsimp only [det2R]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hDetCombR2 : ∀ (α β : ℝ) (a b1 b2 : R3),
        det2R a (α • b1 + β • b2) = α * det2R a b1 + β * det2R a b2 := by
      intro α β a b1 b2
      dsimp only [det2R]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hDetCombR3 : ∀ (α β γ : ℝ) (a b1 b2 b3 : R3),
        det2R a (α • b1 + β • b2 + γ • b3) =
          α * det2R a b1 + β * det2R a b2 + γ * det2R a b3 := by
      intro α β γ a b1 b2 b3
      dsimp only [det2R]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hConv2Pos : ∀ {w1 w2 x1 x2 : ℝ},
        0 ≤ w1 → 0 ≤ w2 → w1 + w2 = 1 → 0 < x1 → 0 < x2 → 0 < w1 * x1 + w2 * x2 := by
      intro w1 w2 x1 x2 hw1 hw2 hsum hx1 hx2
      by_cases h : w1 ≤ 1 / 2 <;> nlinarith
    have hConv3Pos : ∀ {w1 w2 w3 x1 x2 x3 : ℝ},
        0 ≤ w1 → 0 ≤ w2 → 0 ≤ w3 → w1 + w2 + w3 = 1 →
        0 < x1 → 0 < x2 → 0 < x3 → 0 < w1 * x1 + w2 * x2 + w3 * x3 := by
      intro w1 w2 w3 x1 x2 x3 hw1 hw2 hw3 hsum hx1 hx2 hx3
      by_cases h1 : 1 / 3 ≤ w1
      · nlinarith
      · by_cases h2 : 1 / 3 ≤ w2 <;> nlinarith
    intro θ
    let s := 112 * θ / (2 * Real.pi)
    let k := Int.floor (s + 1 / 2)
    let u := s - (k : ℝ)
    let τ := symmStep ((u + (1 / 4096 : ℝ)) / (2 * (1 / 4096 : ℝ)))
    let idx := (k % 112).toNat
    have hidx : idx < 112 := by dsimp [idx]; omega
    have hidx_mod : idx % 112 = idx := Nat.mod_eq_of_lt hidx
    have hk_le : (k : ℝ) ≤ s + 1 / 2 := Int.floor_le (s + 1 / 2)
    have hk_lt : s + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (s + 1 / 2)
    have hu_lo : -(1 / 2 : ℝ) ≤ u := by dsimp [u]; linarith
    have hu_hi : u < (1 / 2 : ℝ) := by dsimp [u]; linarith
    have hVelEq : deriv B_init.curve θ =
        (112 / (2 * Real.pi)) •
          ((1 - τ) • (frame6BlueVerts.getD idx 0 - frame6BlueVerts.getD ((idx + 111) % 112) 0) +
            τ • (frame6BlueVerts.getD ((idx + 1) % 112) 0 - frame6BlueVerts.getD idx 0)) := by
      rw [hB6]
      have hd := hBluePoly.2.2 θ
      dsimp only at hd
      change deriv (smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ)) θ = _ at hd
      rw [hidx_mod] at hd
      exact hd
    have hXiEq : smoothCornerRound f6bMiterVerts (1 / 4096 : ℝ) θ =
        f6bMiterVerts.getD idx 0 +
          (u / 2) • ((f6bMiterVerts.getD idx 0 - f6bMiterVerts.getD ((idx + 111) % 112) 0) +
            (f6bMiterVerts.getD ((idx + 1) % 112) 0 - f6bMiterVerts.getD idx 0)) +
          (smoothAbs (1 / 4096 : ℝ) u / 2) •
            ((f6bMiterVerts.getD ((idx + 1) % 112) 0 - f6bMiterVerts.getD idx 0) -
              (f6bMiterVerts.getD idx 0 - f6bMiterVerts.getD ((idx + 111) % 112) 0)) := by
      have hx := hSCR_112 f6bMiterVerts hLenMiter θ
      dsimp only at hx
      rw [hidx_mod] at hx
      exact hx
    have h8 := hCellPos idx hidx
    dsimp only at h8
    rw [hVelEq, hXiEq]
    generalize frame6BlueVerts.getD idx 0 - frame6BlueVerts.getD ((idx + 111) % 112) 0 = din at h8 ⊢
    generalize frame6BlueVerts.getD ((idx + 1) % 112) 0 - frame6BlueVerts.getD idx 0 = dout at h8 ⊢
    generalize f6bMiterVerts.getD ((idx + 111) % 112) 0 = Mp at h8 ⊢
    generalize f6bMiterVerts.getD idx 0 = Mc at h8 ⊢
    generalize f6bMiterVerts.getD ((idx + 1) % 112) 0 = Mn at h8 ⊢
    rcases h8 with ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8⟩
    have hc_pos : (0 : ℝ) < 112 / (2 * Real.pi) := by positivity
    rw [hDetSmulL]
    refine mul_pos hc_pos ?_
    have harg_eq : (u + (1 / 4096 : ℝ)) / (2 * (1 / 4096 : ℝ)) = 2048 * u + 1 / 2 := by ring
    by_cases hu_neg : u ≤ -(1 / 4096 : ℝ)
    · have hτ0 : τ = 0 :=
        hSymmZero ((u + (1 / 4096 : ℝ)) / (2 * (1 / 4096 : ℝ))) (by linarith [harg_eq])
      have hg_neg : smoothAbs (1 / 4096 : ℝ) u = -u := hAbsNeg u hu_neg
      have hvecL : (1 - τ) • din + τ • dout = din := by
        rw [hτ0]; simp only [sub_zero, one_smul, zero_smul, add_zero]
      have hvecR : Mc + (u / 2) • ((Mc - Mp) + (Mn - Mc)) +
          (smoothAbs (1 / 4096 : ℝ) u / 2) • ((Mn - Mc) - (Mc - Mp)) =
          (-u) • Mp + (1 + u) • Mc := by
        rw [hg_neg]
        ext c; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hvecL, hvecR, hDetCombR2]
      exact hConv2Pos (by linarith) (by linarith) (by ring) hd1 hd2
    · by_cases hu_pos : (1 / 4096 : ℝ) ≤ u
      · have hτ1 : τ = 1 :=
          hSymmOne ((u + (1 / 4096 : ℝ)) / (2 * (1 / 4096 : ℝ))) (by linarith [harg_eq])
        have hg_pos : smoothAbs (1 / 4096 : ℝ) u = u := hAbsPos u hu_pos
        have hvecL : (1 - τ) • din + τ • dout = dout := by
          rw [hτ1]; simp only [sub_self, zero_smul, one_smul, zero_add]
        have hvecR : Mc + (u / 2) • ((Mc - Mp) + (Mn - Mc)) +
            (smoothAbs (1 / 4096 : ℝ) u / 2) • ((Mn - Mc) - (Mc - Mp)) =
            (1 - u) • Mc + u • Mn := by
          rw [hg_pos]
          ext c; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hvecL, hvecR, hDetCombR2]
        exact hConv2Pos (by linarith) (by linarith) (by ring) hd3 hd4
      · have hu_abs : |u| ≤ (1 / 4096 : ℝ) := abs_le.mpr ⟨le_of_not_ge hu_neg, le_of_not_ge hu_pos⟩
        let g := smoothAbs (1 / 4096 : ℝ) u
        have hg_lo : |u| ≤ g := hAbsLower u
        have hg_hi : g ≤ (1 / 4096 : ℝ) := hAbsUpper u hu_abs
        have hu_g := abs_le.mp hg_lo
        have hτ_icc := hSymmIcc ((u + (1 / 4096 : ℝ)) / (2 * (1 / 4096 : ℝ)))
        have hτ0 : 0 ≤ τ := hτ_icc.1
        have hτ1 : τ ≤ 1 := hτ_icc.2
        let Pm : R3 := (4095 / 4096 : ℝ) • Mc + (1 / 4096 : ℝ) • Mp
        let Pp : R3 := (4095 / 4096 : ℝ) • Mc + (1 / 4096 : ℝ) • Mn
        let wm : ℝ := 2048 * (g - u)
        let w0 : ℝ := 1 - 4096 * g
        let wp : ℝ := 2048 * (g + u)
        have hvecR : Mc + (u / 2) • ((Mc - Mp) + (Mn - Mc)) +
            (g / 2) • ((Mn - Mc) - (Mc - Mp)) =
            wm • Pm + w0 • Mc + wp • Pp := by
          dsimp only [Pm, Pp, wm, w0, wp]
          ext c; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        change 0 < det2R ((1 - τ) • din + τ • dout)
          (Mc + (u / 2) • ((Mc - Mp) + (Mn - Mc)) + (g / 2) • ((Mn - Mc) - (Mc - Mp)))
        rw [hvecR, hDetCombR3]
        have hPm_pos : 0 < det2R ((1 - τ) • din + τ • dout) Pm := by
          rw [hDetCombL]
          exact hConv2Pos (by linarith) hτ0 (by ring) hd5 hd7
        have hMc_pos : 0 < det2R ((1 - τ) • din + τ • dout) Mc := by
          rw [hDetCombL]
          exact hConv2Pos (by linarith) hτ0 (by ring) hd2 hd3
        have hPp_pos : 0 < det2R ((1 - τ) • din + τ • dout) Pp := by
          rw [hDetCombL]
          exact hConv2Pos (by linarith) hτ0 (by ring) hd6 hd8
        exact hConv3Pos (by dsimp [wm]; linarith) (by dsimp [w0]; linarith)
          (by dsimp [wp]; linarith) (by dsimp [wm, w0, wp]; ring)
          hPm_pos hMc_pos hPp_pos
  
  have hSqPos : ∀ θ : ℝ, 0 < (f6bVel B_init θ 0) ^ 2 + (f6bVel B_init θ 1) ^ 2 := by
    intro θ
    by_contra hle
    have hnot : (f6bVel B_init θ 0) ^ 2 + (f6bVel B_init θ 1) ^ 2 ≤ 0 := le_of_not_gt hle
    have hs0 : 0 ≤ (f6bVel B_init θ 0) ^ 2 := sq_nonneg _
    have hs1 : 0 ≤ (f6bVel B_init θ 1) ^ 2 := sq_nonneg _
    have hv0_sq : (f6bVel B_init θ 0) ^ 2 = 0 := by linarith
    have hv1_sq : (f6bVel B_init θ 1) ^ 2 = 0 := by linarith
    have hv0 : deriv B_init.curve θ 0 = 0 := sq_eq_zero_iff.mp hv0_sq
    have hv1 : deriv B_init.curve θ 1 = 0 := sq_eq_zero_iff.mp hv1_sq
    have hd := hDetPos θ
    dsimp only [det2R] at hd
    rw [hv0, hv1] at hd
    norm_num at hd
  have hHPos : ∀ θ : ℝ, 0 < f6bHorNorm B_init θ :=
    fun θ => Real.sqrt_pos.mpr (hSqPos θ)
  have hBhor_sm : ContDiff ℝ (⊤ : ℕ∞) (f6bBhor B_init) := by
    have hv_sm : ContDiff ℝ (⊤ : ℕ∞) (f6bVel B_init) :=
      (contDiff_infty_iff_deriv.mp B_init.smooth).2
    have hv0_sm : ContDiff ℝ (⊤ : ℕ∞) (fun θ => f6bVel B_init θ 0) :=
      (inscribedProjR3 0).contDiff.comp hv_sm
    have hv1_sm : ContDiff ℝ (⊤ : ℕ∞) (fun θ => f6bVel B_init θ 1) :=
      (inscribedProjR3 1).contDiff.comp hv_sm
    have hSq_sm : ContDiff ℝ (⊤ : ℕ∞)
        (fun θ => (f6bVel B_init θ 0) ^ 2 + (f6bVel B_init θ 1) ^ 2) :=
      (hv0_sm.pow 2).add (hv1_sm.pow 2)
    have hH_sm : ContDiff ℝ (⊤ : ℕ∞) (f6bHorNorm B_init) :=
      contDiff_iff_contDiffAt.mpr (fun θ => hSq_sm.contDiffAt.sqrt (ne_of_gt (hSqPos θ)))
    have hc0_sm : ContDiff ℝ (⊤ : ℕ∞) (fun θ => -f6bVel B_init θ 1 / f6bHorNorm B_init θ) :=
      hv1_sm.neg.div hH_sm (fun θ => ne_of_gt (hHPos θ))
    have hc1_sm : ContDiff ℝ (⊤ : ℕ∞) (fun θ => f6bVel B_init θ 0 / f6bHorNorm B_init θ) :=
      hv0_sm.div hH_sm (fun θ => ne_of_gt (hHPos θ))
    let g : ℝ → (Fin 3 → ℝ) := fun θ i =>
      if i.val = 0 then -f6bVel B_init θ 1 / f6bHorNorm B_init θ
      else if i.val = 1 then f6bVel B_init θ 0 / f6bHorNorm B_init θ
      else 0
    have hg : ContDiff ℝ (⊤ : ℕ∞) g := by
      rw [contDiff_pi]
      intro i
      fin_cases i
      · exact hc0_sm
      · exact hc1_sm
      · exact contDiff_const
    have heq : f6bBhor B_init =
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm ∘ g := by
      funext θ; rfl
    rw [heq]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp hg
  have hBhor_per : ∀ θ : ℝ, f6bBhor B_init (θ + 2 * Real.pi) = f6bBhor B_init θ := by
    have hVel_per : ∀ θ : ℝ, f6bVel B_init (θ + 2 * Real.pi) = f6bVel B_init θ := by
      intro θ
      unfold f6bVel
      have h1 : deriv (fun t => B_init.curve (t + 2 * Real.pi)) θ =
          deriv B_init.curve (θ + 2 * Real.pi) :=
        deriv_comp_add_const B_init.curve (2 * Real.pi) θ
      have hfun : (fun t => B_init.curve (t + 2 * Real.pi)) = B_init.curve :=
        funext B_init.periodic
      rw [hfun] at h1
      exact h1.symm
    intro θ
    unfold f6bBhor f6bHorNorm
    rw [hVel_per θ]
  have hBhor0 : ∀ θ : ℝ, f6bBhor B_init θ 0 = -deriv B_init.curve θ 1 / f6bHorNorm B_init θ :=
    fun _ => rfl
  have hBhor1 : ∀ θ : ℝ, f6bBhor B_init θ 1 = deriv B_init.curve θ 0 / f6bHorNorm B_init θ :=
    fun _ => rfl
  refine ⟨hMiterPoly.1, hMiterPoly.2.1, hPushEq, hBhor_sm, hBhor_per, ?_, ?_, ?_⟩
  · intro θ
    rw [hBhor0 θ, hBhor1 θ]
    have hsq : (f6bHorNorm B_init θ) ^ 2 =
        (deriv B_init.curve θ 0) ^ 2 + (deriv B_init.curve θ 1) ^ 2 :=
      Real.sq_sqrt (le_of_lt (hSqPos θ))
    have hsq_ne : (deriv B_init.curve θ 0) ^ 2 + (deriv B_init.curve θ 1) ^ 2 ≠ 0 :=
      ne_of_gt (hSqPos θ)
    calc (-deriv B_init.curve θ 1 / f6bHorNorm B_init θ) ^ 2 +
            (deriv B_init.curve θ 0 / f6bHorNorm B_init θ) ^ 2
        = ((deriv B_init.curve θ 0) ^ 2 + (deriv B_init.curve θ 1) ^ 2) /
            (f6bHorNorm B_init θ) ^ 2 := by ring
      _ = ((deriv B_init.curve θ 0) ^ 2 + (deriv B_init.curve θ 1) ^ 2) /
            ((deriv B_init.curve θ 0) ^ 2 + (deriv B_init.curve θ 1) ^ 2) := by rw [hsq]
      _ = 1 := div_self hsq_ne
  · intro θ
    rw [hBhor0 θ, hBhor1 θ]
    ring
  · intro θ
    rw [hBhor0 θ, hBhor1 θ]
    have halign :
        (smoothCornerRound f6bMiterVerts (1 / 4096 : ℝ) θ 0) *
            (-deriv B_init.curve θ 1 / f6bHorNorm B_init θ) +
          (smoothCornerRound f6bMiterVerts (1 / 4096 : ℝ) θ 1) *
            (deriv B_init.curve θ 0 / f6bHorNorm B_init θ) =
        det2R (deriv B_init.curve θ) (smoothCornerRound f6bMiterVerts (1 / 4096 : ℝ) θ) /
          f6bHorNorm B_init θ := by
      dsimp only [det2R]
      ring
    rw [halign]
    exact div_pos (hDetPos θ) (hHPos θ)


theorem f6b_nanoscale_pushoff_alignment : ∀ (K : Knot) (N ξ : ℝ → R3),
    ContDiff ℝ (⊤ : ℕ∞) N →
    (∀ θ : ℝ, N (θ + 2 * Real.pi) = N θ) →
    ContDiff ℝ (⊤ : ℕ∞) ξ →
    (∀ θ : ℝ, ξ (θ + 2 * Real.pi) = ξ θ) →
    (∀ θ : ℝ, (N θ 0) ^ 2 + (N θ 1) ^ 2 = 1) →
    (∀ θ : ℝ, (deriv K.curve θ 0) * (N θ 0) + (deriv K.curve θ 1) * (N θ 1) = 0) →
    (∀ θ : ℝ, 0 < (ξ θ 0) * (N θ 0) + (ξ θ 1) * (N θ 1)) →
    ∃ ρ_hom : ℝ, 0 < ρ_hom ∧
      ∀ ρ₁ ∈ Set.Ioo (0 : ℝ) ρ_hom,
        ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ s t : ℝ,
            K.curve s ≠ K.curve t + ρ₁ • ((1 - u) • N t + u • ξ t) :=
by
  intro K N ξ hN_sm hN_per hξ_sm hξ_per hN_unit hN_orth hξ_pos
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  
  have hs1 : ∃ c₁ M₂ : ℝ, 0 < c₁ ∧ 0 < M₂ ∧
      (∀ t₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), c₁ ≤ ‖deriv K.curve t₀‖) ∧
      (∀ t₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ h : ℝ, |h| ≤ Real.pi →
        ‖K.curve (t₀ + h) - K.curve t₀ - h • deriv K.curve t₀‖ ≤ M₂ * h ^ 2) := by
    let I₀ : Set ℝ := Set.Icc (0 : ℝ) (2 * Real.pi)
    have hI₀_nonempty : I₀.Nonempty := ⟨0, le_rfl, by positivity⟩
    obtain ⟨hd1, hsm1⟩ := contDiff_infty_iff_deriv.mp K.smooth
    obtain ⟨hd2, hsm2⟩ := contDiff_infty_iff_deriv.mp hsm1
    obtain ⟨t_min, _, ht_min⟩ :=
      isCompact_Icc.exists_isMinOn hI₀_nonempty hsm1.continuous.norm.continuousOn
    let c₁ : ℝ := ‖deriv K.curve t_min‖
    have hc₁_pos : 0 < c₁ := norm_pos_iff.mpr (K.immersion t_min)
    have h_spd : ∀ t₀ ∈ I₀, c₁ ≤ ‖deriv K.curve t₀‖ := isMinOn_iff.mp ht_min
    let J : Set ℝ := Set.Icc (-Real.pi) (3 * Real.pi)
    have hJ_nonempty : J.Nonempty := ⟨0, by linarith, by linarith⟩
    obtain ⟨τ_max, _, hτ_max⟩ :=
      isCompact_Icc.exists_isMaxOn hJ_nonempty hsm2.continuous.norm.continuousOn
    let M₂ : ℝ := ‖deriv (deriv K.curve) τ_max‖ + 1
    have hM₂_pos : 0 < M₂ := by
      have := norm_nonneg (deriv (deriv K.curve) τ_max)
      linarith
    have h_acc : ∀ τ ∈ J, ‖deriv (deriv K.curve) τ‖ ≤ M₂ := by
      intro τ hτ
      have := isMaxOn_iff.mp hτ_max τ hτ
      linarith
    refine ⟨c₁, M₂, hc₁_pos, hM₂_pos, h_spd, ?_⟩
    intro t₀ ⟨ht₀_lo, ht₀_hi⟩ h hh
    rcases abs_le.mp hh with ⟨hh_lo, hh_hi⟩
    let S : Set ℝ := Set.uIcc t₀ (t₀ + h)
    have hS_conv : Convex ℝ S := convex_uIcc t₀ (t₀ + h)
    have ht₀_S : t₀ ∈ S := Set.left_mem_uIcc
    have hth_S : t₀ + h ∈ S := Set.right_mem_uIcc
    have ht₀_J : t₀ ∈ J := ⟨by linarith, by linarith⟩
    have hth_J : t₀ + h ∈ J := ⟨by linarith, by linarith⟩
    have hS_sub : S ⊆ J := Set.uIcc_subset_Icc ht₀_J hth_J
    have hd1_diff : ∀ τ ∈ S, DifferentiableAt ℝ (deriv K.curve) τ := fun τ _ => hd2 τ
    have hd2_bd : ∀ τ ∈ S, ‖deriv (deriv K.curve) τ‖ ≤ M₂ := fun τ hτ => h_acc τ (hS_sub hτ)
    have h_d1_lip : ∀ τ ∈ S, ‖deriv K.curve τ - deriv K.curve t₀‖ ≤ M₂ * |h| := by
      intro τ hτ
      have h1 : ‖deriv K.curve τ - deriv K.curve t₀‖ ≤ M₂ * ‖τ - t₀‖ :=
        Convex.norm_image_sub_le_of_norm_deriv_le hd1_diff hd2_bd hS_conv ht₀_S hτ
      rw [Real.norm_eq_abs] at h1
      have h_abs : |τ - t₀| ≤ |h| := by
        rcases Set.mem_uIcc.mp hτ with ⟨h_le1, h_le2⟩ | ⟨h_le1, h_le2⟩
        · exact abs_le.mpr ⟨by linarith [abs_nonneg h], by linarith [le_abs_self h]⟩
        · exact abs_le.mpr ⟨by linarith [neg_le_abs h], by linarith [abs_nonneg h]⟩
      exact le_trans h1 (mul_le_mul_of_nonneg_left h_abs hM₂_pos.le)
    let g : ℝ → R3 := fun τ => K.curve τ - (τ - t₀) • deriv K.curve t₀
    have hg_deriv : ∀ τ ∈ S,
        HasDerivWithinAt g (deriv K.curve τ - deriv K.curve t₀) S τ := by
      intro τ _
      have h_lin : HasDerivAt (fun x : ℝ => (x - t₀) • deriv K.curve t₀) (deriv K.curve t₀) τ := by
        have h_sub : HasDerivAt (fun x : ℝ => x - t₀) (1 - 0) τ :=
          (hasDerivAt_id τ).sub (hasDerivAt_const τ t₀)
        simpa only [sub_zero, one_smul] using h_sub.smul_const (deriv K.curve t₀)
      exact ((hd1 τ).hasDerivAt.sub h_lin).hasDerivWithinAt
    have hg_mvt : ‖g (t₀ + h) - g t₀‖ ≤ (M₂ * |h|) * ‖(t₀ + h) - t₀‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv h_d1_lip hS_conv ht₀_S hth_S
    have hg_eq : g (t₀ + h) - g t₀ = K.curve (t₀ + h) - K.curve t₀ - h • deriv K.curve t₀ := by
      dsimp [g]
      rw [add_sub_cancel_left, sub_self, zero_smul, sub_zero, sub_right_comm]
    rw [hg_eq, add_sub_cancel_left, Real.norm_eq_abs] at hg_mvt
    calc ‖K.curve (t₀ + h) - K.curve t₀ - h • deriv K.curve t₀‖
        ≤ (M₂ * |h|) * |h| := hg_mvt
      _ = M₂ * |h| ^ 2 := by ring
      _ = M₂ * h ^ 2 := by rw [sq_abs]
  obtain ⟨c₁, M₂, hc₁_pos, hM₂_pos, h_spd, h_tay⟩ := hs1
  
  have hδ₀_exists : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ Real.pi ∧ 2 * M₂ * δ₀ ≤ c₁ := by
    refine ⟨min (Real.pi / 2) (c₁ / (2 * M₂)),
      lt_min (by positivity) (div_pos hc₁_pos (by positivity)),
      le_trans (min_le_left _ _) (by linarith), ?_⟩
    have h2M : 0 < 2 * M₂ := by positivity
    have := (le_div_iff₀ h2M).mp (min_le_right (Real.pi / 2) (c₁ / (2 * M₂)))
    linarith
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le_pi, hδ₀_acc⟩ := hδ₀_exists
  have hs2 : ∃ d_far : ℝ, 0 < d_far ∧
      ∀ t₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ h : ℝ, δ₀ ≤ |h| → |h| ≤ Real.pi →
        d_far ≤ ‖K.curve (t₀ + h) - K.curve t₀‖ := by
    let P : ℝ := 2 * Real.pi
    have hP_pos : 0 < P := by positivity
    let I₀ : Set ℝ := Set.Icc (0 : ℝ) P
    let H_far : Set ℝ := Set.Icc (-Real.pi) (-δ₀) ∪ Set.Icc δ₀ Real.pi
    let K_far : Set (ℝ × ℝ) := Set.prod I₀ H_far
    have hK_far_comp : IsCompact K_far :=
      isCompact_Icc.prod (isCompact_Icc.union isCompact_Icc)
    have hK_far_ne : K_far.Nonempty :=
      ⟨(0, δ₀), ⟨le_rfl, hP_pos.le⟩, Or.inr ⟨le_rfl, hδ₀_le_pi⟩⟩
    let f_chord : ℝ × ℝ → ℝ := fun p => ‖K.curve (p.1 + p.2) - K.curve p.1‖
    have hf_cont : Continuous f_chord :=
      ((K.smooth.continuous.comp (continuous_fst.add continuous_snd)).sub
        (K.smooth.continuous.comp continuous_fst)).norm
    obtain ⟨⟨t_m, h_m⟩, h_pm_mem, h_pm_min⟩ :=
      hK_far_comp.exists_isMinOn hK_far_ne hf_cont.continuousOn
    refine ⟨f_chord (t_m, h_m), ?_, ?_⟩
    · change 0 < ‖K.curve (t_m + h_m) - K.curve t_m‖
      rw [norm_pos_iff, sub_ne_zero]
      intro h_col
      have hh_bounds : h_m ≠ 0 ∧ -P < h_m ∧ h_m < P := by
        rcases h_pm_mem.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by linarith, by dsimp [P]; linarith, by dsimp [P]; linarith⟩
        · exact ⟨by linarith, by dsimp [P]; linarith, by dsimp [P]; linarith⟩
      have hK_per : Function.Periodic K.curve P := K.periodic
      let a : ℝ := t_m + h_m
      let b : ℝ := t_m
      let m_a : ℤ := Int.floor (a / P)
      let m_b : ℤ := Int.floor (b / P)
      let a₀ : ℝ := a - (m_a : ℝ) * P
      let b₀ : ℝ := b - (m_b : ℝ) * P
      have ha₀_mem : a₀ ∈ Set.Ico 0 P := by
        have h1 := (le_div_iff₀ hP_pos).mp (Int.floor_le (a / P))
        have h2 := (div_lt_iff₀ hP_pos).mp (Int.lt_floor_add_one (a / P))
        exact ⟨by dsimp [a₀]; linarith, by dsimp [a₀]; linarith⟩
      have hb₀_mem : b₀ ∈ Set.Ico 0 P := by
        have h1 := (le_div_iff₀ hP_pos).mp (Int.floor_le (b / P))
        have h2 := (div_lt_iff₀ hP_pos).mp (Int.lt_floor_add_one (b / P))
        exact ⟨by dsimp [b₀]; linarith, by dsimp [b₀]; linarith⟩
      have h_eq0 : K.curve a₀ = K.curve b₀ := by
        calc K.curve a₀ = K.curve a := hK_per.sub_int_mul_eq m_a
          _ = K.curve b := h_col
          _ = K.curve b₀ := (hK_per.sub_int_mul_eq m_b).symm
      have hab₀ : a₀ = b₀ := K.injOn ha₀_mem hb₀_mem h_eq0
      let k : ℤ := m_a - m_b
      have hhm_eq : h_m = (k : ℝ) * P := by
        have hk_mul : (k : ℝ) * P = (m_a : ℝ) * P - (m_b : ℝ) * P := by
          dsimp [k]; push_cast; ring
        dsimp [a₀, b₀, a, b] at hab₀
        linarith
      have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [hh_bounds.2.1, hhm_eq, hP_pos]
      have hk_lt : (k : ℝ) < (1 : ℝ) := by nlinarith [hh_bounds.2.2, hhm_eq, hP_pos]
      have hk_gt_z : (-1 : ℤ) < k := by exact_mod_cast hk_gt
      have hk_lt_z : k < (1 : ℤ) := by exact_mod_cast hk_lt
      have hk0 : k = 0 := by omega
      rw [hk0, Int.cast_zero, zero_mul] at hhm_eq
      exact hh_bounds.1 hhm_eq
    · intro t₀ ht₀ h h_ge h_le
      rcases abs_le.mp h_le with ⟨hh_lo, hh_hi⟩
      have hh_mem : h ∈ H_far := by
        rcases le_abs.mp h_ge with hh | hh
        · exact Or.inr ⟨hh, hh_hi⟩
        · exact Or.inl ⟨hh_lo, by linarith⟩
      exact isMinOn_iff.mp h_pm_min (t₀, h) ⟨ht₀, hh_mem⟩
  obtain ⟨d_far, hdfar_pos, h_far⟩ := hs2
  
  have hs3 : ∃ c_dot M_W : ℝ, 0 < c_dot ∧ 0 < M_W ∧
      (∀ t₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ u ∈ Set.Icc (0 : ℝ) 1,
        ‖(1 - u) • N t₀ + u • ξ t₀‖ ≤ M_W ∧
        c_dot ≤ (((1 - u) • N t₀ + u • ξ t₀) 0) * (N t₀ 0) +
                (((1 - u) • N t₀ + u • ξ t₀) 1) * (N t₀ 1)) ∧
      (∀ (t₀ : ℝ) (x : R3), (x 0) * (N t₀ 0) + (x 1) * (N t₀ 1) ≤ ‖x‖) := by
    let I₀ : Set ℝ := Set.Icc (0 : ℝ) (2 * Real.pi)
    have hI₀_nonempty : I₀.Nonempty := ⟨0, le_rfl, by positivity⟩
    have hc_proj0 : Continuous (fun x : R3 => x 0) :=
      (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).continuous
    have hc_proj1 : Continuous (fun x : R3 => x 1) :=
      (EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).continuous
    let φ : ℝ → ℝ := fun θ => (ξ θ 0) * (N θ 0) + (ξ θ 1) * (N θ 1)
    have hφ_cont : Continuous φ :=
      ((hc_proj0.comp hξ_sm.continuous).mul (hc_proj0.comp hN_sm.continuous)).add
        ((hc_proj1.comp hξ_sm.continuous).mul (hc_proj1.comp hN_sm.continuous))
    obtain ⟨t_φ, _, ht_φ⟩ := isCompact_Icc.exists_isMinOn hI₀_nonempty hφ_cont.continuousOn
    let c_dot : ℝ := min 1 (φ t_φ)
    have hcdot_pos : 0 < c_dot := lt_min one_pos (hξ_pos t_φ)
    have hcdot_le1 : c_dot ≤ 1 := min_le_left _ _
    have hφ_ge : ∀ t₀ ∈ I₀, c_dot ≤ φ t₀ := fun t₀ ht₀ =>
      le_trans (min_le_right _ _) (isMinOn_iff.mp ht_φ t₀ ht₀)
    let ψ : ℝ → ℝ := fun θ => ‖N θ‖ + ‖ξ θ‖ + 1
    have hψ_cont : Continuous ψ :=
      (hN_sm.continuous.norm.add hξ_sm.continuous.norm).add continuous_const
    obtain ⟨t_ψ, _, ht_ψ⟩ := isCompact_Icc.exists_isMaxOn hI₀_nonempty hψ_cont.continuousOn
    let M_W : ℝ := ψ t_ψ
    have hMW_pos : 0 < M_W := by
      dsimp [M_W, ψ]
      have := norm_nonneg (N t_ψ)
      have := norm_nonneg (ξ t_ψ)
      linarith
    refine ⟨c_dot, M_W, hcdot_pos, hMW_pos, ?_, ?_⟩
    · intro t₀ ht₀ u ⟨hu0, hu1⟩
      have hψ_le : ψ t₀ ≤ M_W := isMaxOn_iff.mp ht_ψ t₀ ht₀
      refine ⟨?_, ?_⟩
      · have htri : ‖(1 - u) • N t₀ + u • ξ t₀‖ ≤ ‖(1 - u) • N t₀‖ + ‖u • ξ t₀‖ :=
          norm_add_le _ _
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by linarith), abs_of_nonneg hu0] at htri
        dsimp [ψ] at hψ_le
        nlinarith [norm_nonneg (N t₀), norm_nonneg (ξ t₀)]
      · have hφ_t₀ : c_dot ≤ φ t₀ := hφ_ge t₀ ht₀
        have h_exp :
            (((1 - u) • N t₀ + u • ξ t₀) 0) * (N t₀ 0) +
            (((1 - u) • N t₀ + u • ξ t₀) 1) * (N t₀ 1) =
            (1 - u) * ((N t₀ 0) ^ 2 + (N t₀ 1) ^ 2) + u * φ t₀ := by
          change ((1 - u) * (N t₀ 0) + u * (ξ t₀ 0)) * (N t₀ 0) +
            ((1 - u) * (N t₀ 1) + u * (ξ t₀ 1)) * (N t₀ 1) =
            (1 - u) * ((N t₀ 0) ^ 2 + (N t₀ 1) ^ 2) +
            u * ((ξ t₀ 0) * (N t₀ 0) + (ξ t₀ 1) * (N t₀ 1))
          ring
        rw [h_exp, hN_unit t₀]
        nlinarith
    · intro t₀ x
      let A : ℝ := (x 0) * (N t₀ 0) + (x 1) * (N t₀ 1)
      let B : ℝ := (x 0) * (N t₀ 1) - (x 1) * (N t₀ 0)
      have h_norm_sq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
      have h_lag : A ^ 2 + B ^ 2 = ((x 0) ^ 2 + (x 1) ^ 2) * ((N t₀ 0) ^ 2 + (N t₀ 1) ^ 2) := by
        dsimp [A, B]
        ring
      rw [hN_unit t₀, mul_one] at h_lag
      have hA_sq : A ^ 2 ≤ ‖x‖ ^ 2 := by
        nlinarith [sq_nonneg B, sq_nonneg (x 2)]
      nlinarith [norm_nonneg x]
  obtain ⟨c_dot, M_W, hcdot_pos, hMW_pos, hW_bds, h_proj⟩ := hs3
  
  let ρ_hom : ℝ := min (d_far / (2 * M_W)) (c_dot * c₁ ^ 2 / (8 * M₂ * M_W ^ 2))
  have hρ_hom_pos : 0 < ρ_hom := lt_min (by positivity) (by positivity)
  refine ⟨ρ_hom, hρ_hom_pos, ?_⟩
  intro ρ₁ ⟨hρ₁_pos, hρ₁_lt⟩ u hu s t heq
  have hρ₁_far : ρ₁ < d_far / (2 * M_W) := lt_of_lt_of_le hρ₁_lt (min_le_left _ _)
  have hρ₁_near : ρ₁ < c_dot * c₁ ^ 2 / (8 * M₂ * M_W ^ 2) :=
    lt_of_lt_of_le hρ₁_lt (min_le_right _ _)
  have h_red : ∃ t₀ h : ℝ,
      t₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧
      |h| ≤ Real.pi ∧
      K.curve (t₀ + h) = K.curve s ∧
      K.curve t₀ = K.curve t ∧
      N t₀ = N t ∧
      ξ t₀ = ξ t := by
    let P : ℝ := 2 * Real.pi
    have hP_pos : 0 < P := by positivity
    let m_t : ℤ := Int.floor (t / P)
    let t₀ : ℝ := t - (m_t : ℝ) * P
    have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) P := by
      have h1 := (le_div_iff₀ hP_pos).mp (Int.floor_le (t / P))
      have h2 := (div_lt_iff₀ hP_pos).mp (Int.lt_floor_add_one (t / P))
      exact ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
    have hK_per : Function.Periodic K.curve P := K.periodic
    have hN_p : Function.Periodic N P := hN_per
    have hξ_p : Function.Periodic ξ P := hξ_per
    let m_s : ℤ := Int.floor ((s - t₀ + Real.pi) / P)
    let h : ℝ := (s - t₀) - (m_s : ℝ) * P
    have hh_abs : |h| ≤ Real.pi := by
      have h1 := (le_div_iff₀ hP_pos).mp (Int.floor_le ((s - t₀ + Real.pi) / P))
      have h2 := (div_lt_iff₀ hP_pos).mp (Int.lt_floor_add_one ((s - t₀ + Real.pi) / P))
      exact abs_le.mpr ⟨by dsimp [h, P] at *; linarith, by dsimp [h, P] at *; linarith⟩
    have hKs : K.curve (t₀ + h) = K.curve s := by
      have h_arg : t₀ + h = s - (m_s : ℝ) * P := by dsimp [h]; ring
      rw [h_arg]
      exact hK_per.sub_int_mul_eq m_s
    exact ⟨t₀, h, ht₀_mem, hh_abs, hKs,
      hK_per.sub_int_mul_eq m_t, hN_p.sub_int_mul_eq m_t, hξ_p.sub_int_mul_eq m_t⟩
  obtain ⟨t₀, h, ht₀_mem, hh_abs, hKs, hKt, hNt, hξt⟩ := h_red
  let W : R3 := (1 - u) • N t₀ + u • ξ t₀
  let D : R3 := K.curve (t₀ + h) - K.curve t₀
  have hD_eq : D = ρ₁ • W := by
    dsimp [D, W]
    rw [hKs, hKt, hNt, hξt, heq, add_sub_cancel_left]
  obtain ⟨hW_norm, hW_dot⟩ := hW_bds t₀ ht₀_mem u hu
  have hD_norm : ‖D‖ ≤ ρ₁ * M_W := by
    rw [hD_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hρ₁_pos]
    exact mul_le_mul_of_nonneg_left hW_norm hρ₁_pos.le
  by_cases h_ge : δ₀ ≤ |h|
  · 
    have h1 : d_far ≤ ‖D‖ := h_far t₀ ht₀_mem h h_ge hh_abs
    have h2 : ρ₁ * (2 * M_W) < d_far := (lt_div_iff₀ (by positivity)).mp hρ₁_far
    linarith
  · 
    have h_lt : |h| < δ₀ := lt_of_not_ge h_ge
    let R : R3 := D - h • deriv K.curve t₀
    have hR_norm : ‖R‖ ≤ M₂ * h ^ 2 := h_tay t₀ ht₀_mem h hh_abs
    have h_tri : ‖h • deriv K.curve t₀‖ ≤ ‖D‖ + ‖R‖ := by
      have h_sub : D - R = h • deriv K.curve t₀ := sub_sub_cancel D (h • deriv K.curve t₀)
      rw [← h_sub]
      exact norm_sub_le D R
    have h_lhs : |h| * c₁ ≤ ‖h • deriv K.curve t₀‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (h_spd t₀ ht₀_mem) (abs_nonneg h)
    have hR_half : 2 * ‖R‖ ≤ |h| * c₁ := by
      have h_mh : 2 * M₂ * |h| ≤ c₁ := by
        have := mul_le_mul_of_nonneg_left h_lt.le (show 0 ≤ 2 * M₂ by positivity)
        linarith
      calc 2 * ‖R‖
          ≤ 2 * (M₂ * h ^ 2) := mul_le_mul_of_nonneg_left hR_norm (by norm_num)
        _ = 2 * (M₂ * |h| ^ 2) := by rw [sq_abs]
        _ = (2 * M₂ * |h|) * |h| := by ring
        _ ≤ c₁ * |h| := mul_le_mul_of_nonneg_right h_mh (abs_nonneg h)
        _ = |h| * c₁ := mul_comm _ _
    have hh_bd : |h| * c₁ ≤ 2 * M_W * ρ₁ := by
      linarith [h_lhs, h_tri, hD_norm, hR_half]
    have hh_sq_bd : h ^ 2 * c₁ ^ 2 ≤ 4 * M_W ^ 2 * ρ₁ ^ 2 := by
      have h_nn : 0 ≤ |h| * c₁ := mul_nonneg (abs_nonneg h) hc₁_pos.le
      calc h ^ 2 * c₁ ^ 2
          = (|h| * c₁) ^ 2 := by rw [mul_pow, sq_abs]
        _ ≤ (2 * M_W * ρ₁) ^ 2 := pow_le_pow_left₀ h_nn hh_bd 2
        _ = 4 * M_W ^ 2 * ρ₁ ^ 2 := by ring
    have hR_val : R = ρ₁ • W - h • deriv K.curve t₀ := by
      dsimp [R]
      rw [hD_eq]
    have hR_dot_eq :
        (R 0) * (N t₀ 0) + (R 1) * (N t₀ 1) =
        ρ₁ * ((W 0) * (N t₀ 0) + (W 1) * (N t₀ 1)) -
        h * ((deriv K.curve t₀ 0) * (N t₀ 0) + (deriv K.curve t₀ 1) * (N t₀ 1)) := by
      rw [hR_val]
      change (ρ₁ * (W 0) - h * (deriv K.curve t₀ 0)) * (N t₀ 0) +
        (ρ₁ * (W 1) - h * (deriv K.curve t₀ 1)) * (N t₀ 1) =
        ρ₁ * ((W 0) * (N t₀ 0) + (W 1) * (N t₀ 1)) -
        h * ((deriv K.curve t₀ 0) * (N t₀ 0) + (deriv K.curve t₀ 1) * (N t₀ 1))
      ring
    rw [hN_orth t₀, mul_zero, sub_zero] at hR_dot_eq
    have hR_dot_ge : ρ₁ * c_dot ≤ (R 0) * (N t₀ 0) + (R 1) * (N t₀ 1) := by
      rw [hR_dot_eq]
      exact mul_le_mul_of_nonneg_left hW_dot hρ₁_pos.le
    have h_lin_le_quad : ρ₁ * c_dot ≤ M₂ * h ^ 2 :=
      le_trans hR_dot_ge (le_trans (h_proj t₀ R) hR_norm)
    have h_upper : ρ₁ * c_dot * c₁ ^ 2 ≤ 4 * M₂ * M_W ^ 2 * ρ₁ ^ 2 := by
      calc ρ₁ * c_dot * c₁ ^ 2
          ≤ (M₂ * h ^ 2) * c₁ ^ 2 := mul_le_mul_of_nonneg_right h_lin_le_quad (sq_nonneg c₁)
        _ = M₂ * (h ^ 2 * c₁ ^ 2) := by ring
        _ ≤ M₂ * (4 * M_W ^ 2 * ρ₁ ^ 2) := mul_le_mul_of_nonneg_left hh_sq_bd hM₂_pos.le
        _ = 4 * M₂ * M_W ^ 2 * ρ₁ ^ 2 := by ring
    have h_lower1 : ρ₁ * (8 * M₂ * M_W ^ 2) < c_dot * c₁ ^ 2 :=
      (lt_div_iff₀ (by positivity)).mp hρ₁_near
    have h_lower2 : 8 * M₂ * M_W ^ 2 * ρ₁ ^ 2 < ρ₁ * c_dot * c₁ ^ 2 := by
      have := mul_lt_mul_of_pos_left h_lower1 hρ₁_pos
      linarith
    have h_pos_quad : 0 < M₂ * M_W ^ 2 * ρ₁ ^ 2 := by positivity
    linarith


theorem f6b_miter_radial_collision_free : ∀ (lam : ℝ),
    lam ∈ Set.Ioc (0 : ℝ) (1 / 8192) →
    ∀ (s t : ℝ),
      smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ) s ≠
        smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ) t +
          lam • smoothCornerRound f6bMiterVerts (1 / 4096 : ℝ) t :=
by
  
  
  
  have hPillar1 :
      (∀ (V : List R3), V.length = 112 → ∀ (z : ℝ) (m : ℤ),
        smoothCornerRound V (1 / 4096 : ℝ) (2 * Real.pi * (z + (m : ℝ) * 112) / 112) =
          smoothCornerRound V (1 / 4096 : ℝ) (2 * Real.pi * z / 112)) ∧
      (∀ (V : List R3), V.length = 112 → ∀ (k : ℕ), k < 112 → ∀ (α : ℝ),
        α ∈ Set.Icc (1 / 4096 : ℝ) (1 - 1 / 4096) →
          smoothCornerRound V (1 / 4096 : ℝ) (2 * Real.pi * ((k : ℝ) + α) / 112) =
            (1 - α) • V.getD k 0 + α • V.getD ((k + 1) % 112) 0) ∧
      (∀ (r : ℝ), r ∈ Set.Ico (1 / 4096 : ℝ) (1 / 2) → ∀ (u : ℝ), u ∈ Set.Icc (-r) r →
        ∃ w_m w_0 w_p : ℝ,
          0 ≤ w_m ∧ 0 ≤ w_0 ∧ 0 ≤ w_p ∧ w_m + w_0 + w_p = 1 ∧
          ∀ (V : List R3), V.length = 112 → ∀ (k : ℕ), k < 112 →
            smoothCornerRound V (1 / 4096 : ℝ) (2 * Real.pi * ((k : ℝ) + u) / 112) =
              w_m • ((1 - r) • V.getD k 0 + r • V.getD ((k + 111) % 112) 0) +
                w_0 • V.getD k 0 +
                w_p • ((1 - r) • V.getD k 0 + r • V.getD ((k + 1) % 112) 0)) ∧
      (∀ (u₁ u₂ : ℝ), u₁ ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) → u₂ ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) →
        ∃ c_in c_out : ℝ,
          c_in + c_out = u₁ - u₂ ∧
          (u₂ ≤ u₁ → 0 ≤ c_in ∧ 0 ≤ c_out) ∧
          ∀ (V : List R3), V.length = 112 → ∀ (k : ℕ), k < 112 →
            smoothCornerRound V (1 / 4096 : ℝ) (2 * Real.pi * ((k : ℝ) + u₁) / 112) -
                smoothCornerRound V (1 / 4096 : ℝ) (2 * Real.pi * ((k : ℝ) + u₂) / 112) =
              c_in • (V.getD k 0 - V.getD ((k + 111) % 112) 0) +
                c_out • (V.getD ((k + 1) % 112) 0 - V.getD k 0)) := by
    let g : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
    have hg_eq : ∀ σ : ℝ,
        g σ = Real.smoothTransition ((σ + 1) / 2) - Real.smoothTransition ((1 - σ) / 2) := by
      intro σ
      dsimp only [g]
      unfold symmStep
      have hsub : 1 - (σ + 1) / 2 = (1 - σ) / 2 := by ring
      rw [hsub]
      ring
    have hg_cont : Continuous g := by
      have hfn : g = fun σ =>
          Real.smoothTransition ((σ + 1) / 2) - Real.smoothTransition ((1 - σ) / 2) :=
        funext hg_eq
      rw [hfn]
      exact (Real.smoothTransition.continuous.comp
          ((continuous_id.add continuous_const).div_const 2)).sub
        (Real.smoothTransition.continuous.comp
          ((continuous_const.sub continuous_id).div_const 2))
    have hg_int : ∀ a b : ℝ, IntervalIntegrable g MeasureTheory.volume a b :=
      fun a b => hg_cont.intervalIntegrable a b
    have hg_bounds : ∀ σ : ℝ, -1 ≤ g σ ∧ g σ ≤ 1 := by
      intro σ
      rw [hg_eq]
      have h1 := Real.smoothTransition.nonneg ((σ + 1) / 2)
      have h2 := Real.smoothTransition.le_one ((σ + 1) / 2)
      have h3 := Real.smoothTransition.nonneg ((1 - σ) / 2)
      have h4 := Real.smoothTransition.le_one ((1 - σ) / 2)
      exact ⟨by linarith, by linarith⟩
    have hg_odd : ∀ σ : ℝ, g (-σ) = -g σ := by
      intro σ
      rw [hg_eq, hg_eq]
      have h1 : (-σ + 1) / 2 = (1 - σ) / 2 := by ring
      have h2 : (1 - -σ) / 2 = (σ + 1) / 2 := by ring
      rw [h1, h2]
      ring
    have hg_le_neg1 : ∀ σ : ℝ, σ ≤ -1 → g σ = -1 := by
      intro σ hσ
      rw [hg_eq, Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    have hg_ge_1 : ∀ σ : ℝ, 1 ≤ σ → g σ = 1 := by
      intro σ hσ
      rw [hg_eq, Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith)]
      ring
    have hg_nonneg : ∀ σ : ℝ, 0 ≤ σ → 0 ≤ g σ := by
      intro σ hσ
      rw [hg_eq]
      have hm := Real.smoothTransition.monotone (show (1 - σ) / 2 ≤ (σ + 1) / 2 by linarith)
      linarith
    have hg_nonpos : ∀ σ : ℝ, σ ≤ 0 → g σ ≤ 0 := by
      intro σ hσ
      have h0 := hg_nonneg (-σ) (by linarith)
      rw [hg_odd] at h0
      linarith
    have hg_int_zero : intervalIntegral g (-1) 1 MeasureTheory.volume = 0 := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (hg_int (-1) 0) (hg_int 0 1)
      have hneg := @intervalIntegral.integral_comp_neg ℝ _ _ (0 : ℝ) (1 : ℝ) g
      have h0 : -(0 : ℝ) = 0 := by ring
      rw [h0] at hneg
      have hodd_fn : (fun x : ℝ => g (-x)) = (fun x : ℝ => -g x) := funext hg_odd
      rw [hodd_fn, intervalIntegral.integral_neg] at hneg
      linarith
    have hSAU_eq : ∀ w : ℝ, smoothAbsUnit w = 1 + intervalIntegral g (-1) w MeasureTheory.volume :=
      fun _ => rfl
    have hSAU_diff : ∀ w₁ w₂ : ℝ,
        smoothAbsUnit w₂ - smoothAbsUnit w₁ = intervalIntegral g w₁ w₂ MeasureTheory.volume := by
      intro w₁ w₂
      rw [hSAU_eq w₂, hSAU_eq w₁]
      have hadj := intervalIntegral.integral_add_adjacent_intervals (hg_int (-1) w₁) (hg_int w₁ w₂)
      linarith
    have hSAU_neg : ∀ w : ℝ, w ≤ -1 → smoothAbsUnit w = -w := by
      intro w hw
      rw [hSAU_eq w, intervalIntegral.integral_symm w (-1)]
      have hcongr : intervalIntegral g w (-1) MeasureTheory.volume =
          intervalIntegral (fun _ : ℝ => (-1 : ℝ)) w (-1) MeasureTheory.volume := by
        refine intervalIntegral.integral_congr ?_
        intro σ hσ
        rw [Set.uIcc_of_le hw] at hσ
        exact hg_le_neg1 σ hσ.2
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hSAU_pos : ∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w := by
      intro w hw
      rw [hSAU_eq w, ← intervalIntegral.integral_add_adjacent_intervals (hg_int (-1) 1) (hg_int 1 w),
        hg_int_zero]
      have hcongr : intervalIntegral g 1 w MeasureTheory.volume =
          intervalIntegral (fun _ : ℝ => (1 : ℝ)) 1 w MeasureTheory.volume := by
        refine intervalIntegral.integral_congr ?_
        intro σ hσ
        rw [Set.uIcc_of_le hw] at hσ
        exact hg_ge_1 σ hσ.1
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hSAU_lip_le : ∀ w₁ w₂ : ℝ, w₁ ≤ w₂ →
        |smoothAbsUnit w₂ - smoothAbsUnit w₁| ≤ w₂ - w₁ := by
      intro w₁ w₂ hw
      rw [hSAU_diff w₁ w₂, abs_le]
      have hlo := intervalIntegral.integral_mono_on hw intervalIntegrable_const (hg_int w₁ w₂)
        (fun σ _ => (hg_bounds σ).1)
      have hhi := intervalIntegral.integral_mono_on hw (hg_int w₁ w₂) intervalIntegrable_const
        (fun σ _ => (hg_bounds σ).2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
      exact ⟨by linarith, by linarith⟩
    have hSA_eq : ∀ u : ℝ, smoothAbs (1 / 4096 : ℝ) u = (1 / 4096 : ℝ) * smoothAbsUnit (4096 * u) := by
      intro u
      unfold smoothAbs
      rw [if_neg (by norm_num)]
      have hdiv : u / (1 / 4096 : ℝ) = 4096 * u := by ring
      rw [hdiv]
    have hSA_neg : ∀ u : ℝ, u ≤ -(1 / 4096 : ℝ) → smoothAbs (1 / 4096 : ℝ) u = -u := by
      intro u hu
      rw [hSA_eq, hSAU_neg (4096 * u) (by linarith)]
      ring
    have hSA_pos : ∀ u : ℝ, (1 / 4096 : ℝ) ≤ u → smoothAbs (1 / 4096 : ℝ) u = u := by
      intro u hu
      rw [hSA_eq, hSAU_pos (4096 * u) (by linarith)]
      ring
    have hSA_lip : ∀ u₁ u₂ : ℝ,
        |smoothAbs (1 / 4096 : ℝ) u₁ - smoothAbs (1 / 4096 : ℝ) u₂| ≤ |u₁ - u₂| := by
      intro u₁ u₂
      rcases le_total u₁ u₂ with hle | hle
      · have hw : 4096 * u₁ ≤ 4096 * u₂ := by linarith
        have h1 := hSAU_lip_le (4096 * u₁) (4096 * u₂) hw
        rw [hSA_eq u₁, hSA_eq u₂,
          show (1 / 4096 : ℝ) * smoothAbsUnit (4096 * u₁) -
              (1 / 4096 : ℝ) * smoothAbsUnit (4096 * u₂) =
            -((1 / 4096 : ℝ) * (smoothAbsUnit (4096 * u₂) - smoothAbsUnit (4096 * u₁))) by ring,
          abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4096),
          abs_of_nonpos (by linarith : u₁ - u₂ ≤ 0)]
        linarith
      · have hw : 4096 * u₂ ≤ 4096 * u₁ := by linarith
        have h1 := hSAU_lip_le (4096 * u₂) (4096 * u₁) hw
        rw [hSA_eq u₁, hSA_eq u₂,
          show (1 / 4096 : ℝ) * smoothAbsUnit (4096 * u₁) -
              (1 / 4096 : ℝ) * smoothAbsUnit (4096 * u₂) =
            (1 / 4096 : ℝ) * (smoothAbsUnit (4096 * u₁) - smoothAbsUnit (4096 * u₂)) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4096),
          abs_of_nonneg (by linarith : 0 ≤ u₁ - u₂)]
        linarith
    have hSA_window : ∀ r : ℝ, (1 / 4096 : ℝ) ≤ r → ∀ u : ℝ, u ∈ Set.Icc (-r) r →
        |u| ≤ smoothAbs (1 / 4096 : ℝ) u ∧ smoothAbs (1 / 4096 : ℝ) u ≤ r := by
      intro r hr u ⟨hu_lo, hu_hi⟩
      have h_at_r : smoothAbs (1 / 4096 : ℝ) r = r := hSA_pos r hr
      have h_at_nr : smoothAbs (1 / 4096 : ℝ) (-r) = r := by
        rw [hSA_neg (-r) (by linarith)]; ring
      have h_l1 : u ≤ smoothAbs (1 / 4096 : ℝ) u := by
        have h := hSA_lip r u
        rw [h_at_r, abs_of_nonneg (by linarith : 0 ≤ r - u)] at h
        have h' := (abs_le.mp h).2
        linarith
      have h_l2 : -u ≤ smoothAbs (1 / 4096 : ℝ) u := by
        have h := hSA_lip u (-r)
        rw [h_at_nr, show u - -r = u + r by ring, abs_of_nonneg (by linarith : 0 ≤ u + r)] at h
        have h' := (abs_le.mp h).1
        linarith
      refine ⟨abs_le.mpr ⟨by linarith, h_l1⟩, ?_⟩
      rw [hSA_eq u]
      rcases le_total 0 u with hu0 | hu0
      · have hR : smoothAbsUnit (4096 * r) = 4096 * r := hSAU_pos (4096 * r) (by linarith)
        have hd := hSAU_diff (4096 * u) (4096 * r)
        have hnn : 0 ≤ intervalIntegral g (4096 * u) (4096 * r) MeasureTheory.volume :=
          intervalIntegral.integral_nonneg (by linarith) (fun σ hσ => hg_nonneg σ (by linarith [hσ.1]))
        linarith
      · have hR : smoothAbsUnit (4096 * (-r)) = 4096 * r := by
          rw [hSAU_neg (4096 * (-r)) (by linarith)]; ring
        have hd := hSAU_diff (4096 * (-r)) (4096 * u)
        have hnp : intervalIntegral g (4096 * (-r)) (4096 * u) MeasureTheory.volume ≤ 0 := by
          have hm := intervalIntegral.integral_mono_on (by linarith)
            (hg_int (4096 * (-r)) (4096 * u)) intervalIntegrable_const
            (fun σ hσ => hg_nonpos σ (by linarith [hσ.2]))
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at hm
          exact hm
        linarith
    have hParamCancel : ∀ x : ℝ, (112 : ℝ) * (2 * Real.pi * x / 112) / (2 * Real.pi) = x := by
      intro x
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      field_simp [hpi]
    have hPer : ∀ (V : List R3), V.length = 112 → ∀ (z : ℝ) (m : ℤ),
        smoothCornerRound V (1 / 4096 : ℝ) (2 * Real.pi * (z + (m : ℝ) * 112) / 112) =
          smoothCornerRound V (1 / 4096 : ℝ) (2 * Real.pi * z / 112) := by
      intro V hV z m
      have hne : V.length ≠ 0 := by omega
      unfold smoothCornerRound
      rw [dif_neg hne, dif_neg hne]
      simp only [hV, Nat.cast_ofNat, hParamCancel]
      have hfl : Int.floor (z + (m : ℝ) * 112 + 1 / 2) = Int.floor (z + 1 / 2) + m * 112 := by
        have heq : z + (m : ℝ) * 112 + 1 / 2 = (z + 1 / 2) + ((m * 112 : ℤ) : ℝ) := by
          push_cast; ring
        rw [heq, Int.floor_add_intCast]
      have hu : z + (m : ℝ) * 112 - (Int.floor (z + (m : ℝ) * 112 + 1 / 2) : ℝ) =
          z - (Int.floor (z + 1 / 2) : ℝ) := by
        rw [hfl]; push_cast; ring
      have hmod : (Int.floor (z + (m : ℝ) * 112 + 1 / 2)) % (112 : ℤ) =
          (Int.floor (z + 1 / 2)) % (112 : ℤ) := by
        rw [hfl, Int.add_mul_emod_self_right]
      simp only [hu, hmod]
    have hCell : ∀ (V : List R3), V.length = 112 → ∀ (k : ℕ), k < 112 →
        ∀ (u : ℝ), u ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) →
          smoothCornerRound V (1 / 4096 : ℝ) (2 * Real.pi * ((k : ℝ) + u) / 112) =
            V.getD k 0 +
              (u / 2) • ((V.getD k 0 - V.getD ((k + 111) % 112) 0) +
                (V.getD ((k + 1) % 112) 0 - V.getD k 0)) +
              (smoothAbs (1 / 4096 : ℝ) u / 2) •
                ((V.getD ((k + 1) % 112) 0 - V.getD k 0) -
                  (V.getD k 0 - V.getD ((k + 111) % 112) 0)) := by
      intro V hV k hk u ⟨hu_lo, hu_hi⟩
      have hne : V.length ≠ 0 := by omega
      unfold smoothCornerRound
      rw [dif_neg hne]
      simp only [hV, Nat.cast_ofNat, hParamCancel]
      have hfl : Int.floor ((k : ℝ) + u + 1 / 2) = (k : ℤ) := by
        rw [Int.floor_eq_iff]
        push_cast
        exact ⟨by linarith, by linarith⟩
      have hu_eq : (k : ℝ) + u - (Int.floor ((k : ℝ) + u + 1 / 2) : ℝ) = u := by
        rw [hfl]; push_cast; ring
      have hidx : ((Int.floor ((k : ℝ) + u + 1 / 2) % (112 : ℤ)).toNat) = k := by
        rw [hfl]
        omega
      simp only [hu_eq, hidx]
      have hk_mod : k % 112 = k := Nat.mod_eq_of_lt hk
      have hkm1_mod : (k + 112 - 1) % 112 = (k + 111) % 112 := by omega
      have hget_c : V[k % 112]'(by omega) = V.getD k 0 := by
        rw [← List.getD_eq_getElem V 0 (by omega), hk_mod]
      have hget_p : V[(k + 112 - 1) % 112]'(by omega) = V.getD ((k + 111) % 112) 0 := by
        rw [← List.getD_eq_getElem V 0 (by omega), hkm1_mod]
      have hget_n : V[(k + 1) % 112]'(by omega) = V.getD ((k + 1) % 112) 0 := by
        rw [← List.getD_eq_getElem V 0 (by omega)]
      rw [hget_c, hget_p, hget_n]
    refine ⟨hPer, ?_, ?_, ?_⟩
    · intro V hV k hk α ⟨hα_lo, hα_hi⟩
      by_cases hlt : α < 1 / 2
      · rw [hCell V hV k hk α ⟨by linarith, hlt⟩, hSA_pos α hα_lo]
        module
      · push_neg at hlt
        let k1 : ℕ := (k + 1) % 112
        have hk1 : k1 < 112 := Nat.mod_lt _ (by omega)
        have hk1_prev : (k1 + 111) % 112 = k := by dsimp [k1]; omega
        let u' : ℝ := α - 1
        have hu'_mem : u' ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) :=
          ⟨by dsimp [u']; linarith, by dsimp [u']; linarith⟩
        have hu'_neg : u' ≤ -(1 / 4096 : ℝ) := by dsimp [u']; linarith
        have hshift : smoothCornerRound V (1 / 4096 : ℝ) (2 * Real.pi * ((k : ℝ) + α) / 112) =
            smoothCornerRound V (1 / 4096 : ℝ) (2 * Real.pi * ((k1 : ℝ) + u') / 112) := by
          by_cases hk111 : k = 111
          · have hk1_0 : k1 = 0 := by dsimp [k1]; omega
            have hz : (k : ℝ) + α = ((k1 : ℝ) + u') + ((1 : ℤ) : ℝ) * 112 := by
              subst hk111; rw [hk1_0]; dsimp [u']; push_cast; ring
            rw [hz]
            exact hPer V hV ((k1 : ℝ) + u') 1
          · have hk1_eq : k1 = k + 1 := by dsimp [k1]; omega
            have hz : (k : ℝ) + α = (k1 : ℝ) + u' := by
              rw [hk1_eq]; dsimp [u']; push_cast; ring
            rw [hz]
        rw [hshift, hCell V hV k1 hk1 u' hu'_mem, hk1_prev, hSA_neg u' hu'_neg]
        dsimp [u', k1]
        module
    · intro r ⟨hr_lo, hr_hi⟩ u ⟨hu_lo, hu_hi⟩
      have hr_pos : 0 < r := by linarith
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      obtain ⟨ha_lo, ha_hi⟩ := hSA_window r hr_lo u ⟨hu_lo, hu_hi⟩
      have hu_le_a : u ≤ smoothAbs (1 / 4096 : ℝ) u := (abs_le.mp ha_lo).2
      have hnu_le_a : -u ≤ smoothAbs (1 / 4096 : ℝ) u := by
        have := (abs_le.mp ha_lo).1; linarith
      let a := smoothAbs (1 / 4096 : ℝ) u
      refine ⟨(a - u) / (2 * r), 1 - a / r, (a + u) / (2 * r), ?_, ?_, ?_, ?_, ?_⟩
      · exact div_nonneg (by dsimp [a]; linarith) (by positivity)
      · have hdiv_le : a / r ≤ 1 := (div_le_one hr_pos).mpr ha_hi
        linarith
      · exact div_nonneg (by dsimp [a]; linarith) (by positivity)
      · field_simp [hr_ne]; ring
      · intro V hV k hk
        have hu_mem : u ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
        rw [hCell V hV k hk u hu_mem]
        ext idx_c
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        dsimp only [a]
        field_simp [hr_ne]
        ring
    · intro u₁ u₂ hu₁ hu₂
      let du := u₁ - u₂
      let da := smoothAbs (1 / 4096 : ℝ) u₁ - smoothAbs (1 / 4096 : ℝ) u₂
      refine ⟨(du - da) / 2, (du + da) / 2, by ring, ?_, ?_⟩
      · intro hle
        have hlip := hSA_lip u₁ u₂
        rw [abs_of_nonneg (by linarith : 0 ≤ u₁ - u₂)] at hlip
        obtain ⟨hl1, hl2⟩ := abs_le.mp hlip
        exact ⟨by dsimp [du, da]; linarith, by dsimp [du, da]; linarith⟩
      · intro V hV k hk
        rw [hCell V hV k hk u₁ hu₁, hCell V hV k hk u₂ hu₂]
        dsimp [du, da]
        module
  rcases hPillar1 with ⟨hPer, hEdge, hBary, hChord⟩

  
  
  
  have hb6Lt : ∀ a b : ℤ, b6LtZ a b = true ↔ a < b := by
    intro a b
    unfold b6LtZ
    cases hd : b - a with
    | ofNat n =>
      rw [Int.ofNat_eq_coe] at hd
      cases n with
      | zero => simp; omega
      | succ m => simp; omega
    | negSucc n =>
      rw [Int.negSucc_eq] at hd
      simp; omega
  have hb6Max : ∀ a b : ℤ, a ≤ b6MaxZ a b ∧ b ≤ b6MaxZ a b := by
    intro a b
    unfold b6MaxZ
    by_cases h : b6LtZ a b = true
    · rw [if_pos h]; have := (hb6Lt a b).mp h; omega
    · rw [if_neg h]; have : ¬ (a < b) := fun hlt => h ((hb6Lt a b).mpr hlt); omega
  have hb6Min : ∀ a b : ℤ, b6MinZ a b ≤ a ∧ b6MinZ a b ≤ b := by
    intro a b
    unfold b6MinZ
    by_cases h : b6LtZ a b = true
    · rw [if_pos h]; have := (hb6Lt a b).mp h; omega
    · rw [if_neg h]; have : ¬ (a < b) := fun hlt => h ((hb6Lt a b).mpr hlt); omega

  have hLenBQ : frame6BlueQ256.length = 112 := rfl
  have hLenMQ : f6bMiterQ64.length = 112 := rfl
  have hLenB : frame6BlueVerts.length = 112 := by
    unfold frame6BlueVerts; rw [List.length_map]; exact hLenBQ
  have hLenM : f6bMiterVerts.length = 112 := by
    unfold f6bMiterVerts; rw [List.length_map]; exact hLenMQ
  have hBlueGet : ∀ j : ℕ, j < 112 →
      frame6BlueVerts.getD j 0 = q256ToR3 (frame6BlueQ256.getD j (0, 0, 0)) := by
    intro j hj
    unfold frame6BlueVerts
    have hjB : j < (frame6BlueQ256.map q256ToR3).length := by rw [List.length_map, hLenBQ]; exact hj
    have hjQ : j < frame6BlueQ256.length := by rw [hLenBQ]; exact hj
    rw [List.getD_eq_getElem _ 0 hjB, List.getD_eq_getElem _ (0, 0, 0) hjQ, List.getElem_map]
  have hMiterGet : ∀ j : ℕ, j < 112 →
      f6bMiterVerts.getD j 0 = q64ToR3 (f6bMiterQ64.getD j (0, 0, 0)) := by
    intro j hj
    unfold f6bMiterVerts
    have hjM : j < (f6bMiterQ64.map q64ToR3).length := by rw [List.length_map, hLenMQ]; exact hj
    have hjQ : j < f6bMiterQ64.length := by rw [hLenMQ]; exact hj
    rw [List.getD_eq_getElem _ 0 hjM, List.getD_eq_getElem _ (0, 0, 0) hjQ, List.getElem_map]

  
  
  
  have hDetScale : ∀ (bp bc bn mp mc mn : ℤ × ℤ × ℤ),
      let d_in : R3 := q256ToR3 bc - q256ToR3 bp
      let d_out : R3 := q256ToR3 bn - q256ToR3 bc
      let m_prev : R3 := q64ToR3 mp
      let m_curr : R3 := q64ToR3 mc
      let m_next : R3 := q64ToR3 mn
      let q_m : R3 := (63 / 64 : ℝ) • m_curr + (1 / 64 : ℝ) • m_prev
      let q_p : R3 := (63 / 64 : ℝ) • m_curr + (1 / 64 : ℝ) • m_next
      0 < (bc.1 - bp.1) * (63 * mc.2.1 + mp.2.1) - (bc.2.1 - bp.2.1) * (63 * mc.1 + mp.1) →
      0 < (bc.1 - bp.1) * (64 * mc.2.1) - (bc.2.1 - bp.2.1) * (64 * mc.1) →
      0 < (bc.1 - bp.1) * (63 * mc.2.1 + mn.2.1) - (bc.2.1 - bp.2.1) * (63 * mc.1 + mn.1) →
      0 < (bn.1 - bc.1) * (63 * mc.2.1 + mp.2.1) - (bn.2.1 - bc.2.1) * (63 * mc.1 + mp.1) →
      0 < (bn.1 - bc.1) * (64 * mc.2.1) - (bn.2.1 - bc.2.1) * (64 * mc.1) →
      0 < (bn.1 - bc.1) * (63 * mc.2.1 + mn.2.1) - (bn.2.1 - bc.2.1) * (63 * mc.1 + mn.1) →
      0 < d_in 0 * q_m 1 - d_in 1 * q_m 0 ∧
      0 < d_in 0 * m_curr 1 - d_in 1 * m_curr 0 ∧
      0 < d_in 0 * q_p 1 - d_in 1 * q_p 0 ∧
      0 < d_out 0 * q_m 1 - d_out 1 * q_m 0 ∧
      0 < d_out 0 * m_curr 1 - d_out 1 * m_curr 0 ∧
      0 < d_out 0 * q_p 1 - d_out 1 * q_p 0 := by
    intro bp bc bn mp mc mn d_in d_out m_prev m_curr m_next q_m q_p h1 h2 h3 h4 h5 h6
    have h1r : (0 : ℝ) < (((bc.1 - bp.1) * (63 * mc.2.1 + mp.2.1) -
        (bc.2.1 - bp.2.1) * (63 * mc.1 + mp.1) : ℤ) : ℝ) := by exact_mod_cast h1
    have h2r : (0 : ℝ) < (((bc.1 - bp.1) * (64 * mc.2.1) -
        (bc.2.1 - bp.2.1) * (64 * mc.1) : ℤ) : ℝ) := by exact_mod_cast h2
    have h3r : (0 : ℝ) < (((bc.1 - bp.1) * (63 * mc.2.1 + mn.2.1) -
        (bc.2.1 - bp.2.1) * (63 * mc.1 + mn.1) : ℤ) : ℝ) := by exact_mod_cast h3
    have h4r : (0 : ℝ) < (((bn.1 - bc.1) * (63 * mc.2.1 + mp.2.1) -
        (bn.2.1 - bc.2.1) * (63 * mc.1 + mp.1) : ℤ) : ℝ) := by exact_mod_cast h4
    have h5r : (0 : ℝ) < (((bn.1 - bc.1) * (64 * mc.2.1) -
        (bn.2.1 - bc.2.1) * (64 * mc.1) : ℤ) : ℝ) := by exact_mod_cast h5
    have h6r : (0 : ℝ) < (((bn.1 - bc.1) * (63 * mc.2.1 + mn.2.1) -
        (bn.2.1 - bc.2.1) * (63 * mc.1 + mn.1) : ℤ) : ℝ) := by exact_mod_cast h6
    push_cast at h1r h2r h3r h4r h5r h6r
    dsimp only [d_in, d_out, m_prev, m_curr, m_next, q_m, q_p, q256ToR3, q64ToR3]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      BraidClosure.mkR3, WithLp.ofLp_toLp, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

  let winOkZ : ℕ → Bool := fun k =>
    let bp := frame6BlueQ256.getD ((k + 111) % 112) (0, 0, 0)
    let bc := frame6BlueQ256.getD k (0, 0, 0)
    let bn := frame6BlueQ256.getD ((k + 1) % 112) (0, 0, 0)
    let din0 := bc.1 - bp.1
    let din1 := bc.2.1 - bp.2.1
    let dout0 := bn.1 - bc.1
    let dout1 := bn.2.1 - bc.2.1
    let mp := f6bMiterQ64.getD ((k + 111) % 112) (0, 0, 0)
    let mc := f6bMiterQ64.getD k (0, 0, 0)
    let mn := f6bMiterQ64.getD ((k + 1) % 112) (0, 0, 0)
    let qm0 := 63 * mc.1 + mp.1
    let qm1 := 63 * mc.2.1 + mp.2.1
    let q00 := 64 * mc.1
    let q01 := 64 * mc.2.1
    let qp0 := 63 * mc.1 + mn.1
    let qp1 := 63 * mc.2.1 + mn.2.1
    b6LtZ 0 (din0 * qm1 - din1 * qm0) &&
    b6LtZ 0 (din0 * q01 - din1 * q00) &&
    b6LtZ 0 (din0 * qp1 - din1 * qp0) &&
    b6LtZ 0 (dout0 * qm1 - dout1 * qm0) &&
    b6LtZ 0 (dout0 * q01 - dout1 * q00) &&
    b6LtZ 0 (dout0 * qp1 - dout1 * qp0)
  have hWinCert : (List.range 112).all winOkZ = true := by
    dsimp only [winOkZ]
    decide
  have hWinDets : ∀ k : ℕ, k < 112 →
      let d_in : R3 := frame6BlueVerts.getD k 0 - frame6BlueVerts.getD ((k + 111) % 112) 0
      let d_out : R3 := frame6BlueVerts.getD ((k + 1) % 112) 0 - frame6BlueVerts.getD k 0
      let m_prev : R3 := f6bMiterVerts.getD ((k + 111) % 112) 0
      let m_curr : R3 := f6bMiterVerts.getD k 0
      let m_next : R3 := f6bMiterVerts.getD ((k + 1) % 112) 0
      let q_m : R3 := (63 / 64 : ℝ) • m_curr + (1 / 64 : ℝ) • m_prev
      let q_p : R3 := (63 / 64 : ℝ) • m_curr + (1 / 64 : ℝ) • m_next
      0 < d_in 0 * q_m 1 - d_in 1 * q_m 0 ∧
      0 < d_in 0 * m_curr 1 - d_in 1 * m_curr 0 ∧
      0 < d_in 0 * q_p 1 - d_in 1 * q_p 0 ∧
      0 < d_out 0 * q_m 1 - d_out 1 * q_m 0 ∧
      0 < d_out 0 * m_curr 1 - d_out 1 * m_curr 0 ∧
      0 < d_out 0 * q_p 1 - d_out 1 * q_p 0 := by
    intro k hk
    have hkm1 : (k + 111) % 112 < 112 := Nat.mod_lt _ (by omega)
    have hkp1 : (k + 1) % 112 < 112 := Nat.mod_lt _ (by omega)
    have hok : winOkZ k = true := List.all_eq_true.mp hWinCert k (List.mem_range.mpr hk)
    dsimp only [winOkZ] at hok
    simp only [Bool.and_eq_true, hb6Lt] at hok
    rcases hok with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    dsimp only
    rw [hBlueGet k hk, hBlueGet _ hkm1, hBlueGet _ hkp1,
        hMiterGet _ hkm1, hMiterGet k hk, hMiterGet _ hkp1]
    exact hDetScale _ _ _ _ _ _ h1 h2 h3 h4 h5 h6

  
  
  
  let q31ToR3 : (ℤ × ℤ × ℤ) → R3 := fun p =>
    BraidClosure.mkR3 ((p.1 : ℝ) / 2147483648) ((p.2.1 : ℝ) / 2147483648) ((p.2.2 : ℝ) / 2147483648)
  let InTri3 : R3 → ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) → Prop := fun x T =>
    ∃ w₁ w₂ w₃ : ℝ, 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₁ + w₂ + w₃ = 1 ∧
      x = w₁ • q31ToR3 T.1 + w₂ • q31ToR3 T.2.1 + w₃ • q31ToR3 T.2.2
  let InPush3 : R3 →
      ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) →
      ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) → Prop := fun q BV BW =>
    ∃ μ ∈ Set.Icc (0 : ℝ) 1, ∃ q_V q_W : R3,
      InTri3 q_V BV ∧ InTri3 q_W BW ∧ q = (1 - μ) • q_V + μ • q_W
  let lerpZ : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℤ → (ℤ × ℤ × ℤ) := fun A B num =>
    ((4096 - num) * A.1 + num * B.1,
     (4096 - num) * A.2.1 + num * B.2.1,
     (4096 - num) * A.2.2 + num * B.2.2)
  let vAt : ℕ → (ℤ × ℤ × ℤ) := fun k =>
    let q := frame6BlueQ256.getD k (0, 0, 0)
    (2048 * q.1, 2048 * q.2.1, 2048 * q.2.2)
  let wAt : ℕ → (ℤ × ℤ × ℤ) := fun k =>
    let q := frame6BlueQ256.getD k (0, 0, 0)
    let m := f6bMiterQ64.getD k (0, 0, 0)
    (2048 * q.1 + m.1, 2048 * q.2.1 + m.2.1, 2048 * q.2.2 + m.2.2)
  let mkTri : (ℕ → (ℤ × ℤ × ℤ)) → ℕ → ℕ →
      ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) := fun fn kind k =>
    if kind == 0 then
      let p := fn ((k + 111) % 112)
      let c := fn k
      let n := fn ((k + 1) % 112)
      (lerpZ p c 4095, (4096 * c.1, 4096 * c.2.1, 4096 * c.2.2), lerpZ c n 1)
    else
      let c := fn k
      let n := fn ((k + 1) % 112)
      let nlo : ℤ := if kind == 2 then 64 else 1
      let nhi : ℤ := if kind == 3 then 4032 else 4095
      let p1 := lerpZ c n nlo
      let p2 := lerpZ c n nhi
      (p1, p1, p2)
  let sepCov : ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) →
               ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) →
               ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) →
               (ℤ × ℤ × ℤ) → Bool := fun A BV BW c =>
    let a1 := b6DotZ3 c A.1
    let a2 := b6DotZ3 c A.2.1
    let a3 := b6DotZ3 c A.2.2
    let maxA := b6MaxZ a1 (b6MaxZ a2 a3)
    let minA := b6MinZ a1 (b6MinZ a2 a3)
    let bv1 := b6DotZ3 c BV.1
    let bv2 := b6DotZ3 c BV.2.1
    let bv3 := b6DotZ3 c BV.2.2
    let bw1 := b6DotZ3 c BW.1
    let bw2 := b6DotZ3 c BW.2.1
    let bw3 := b6DotZ3 c BW.2.2
    let minB := b6MinZ (b6MinZ bv1 (b6MinZ bv2 bv3)) (b6MinZ bw1 (b6MinZ bw2 bw3))
    let maxB := b6MaxZ (b6MaxZ bv1 (b6MaxZ bv2 bv3)) (b6MaxZ bw1 (b6MaxZ bw2 bw3))
    b6LtZ maxA minB || b6LtZ maxB minA
  let covs : List (ℤ × ℤ × ℤ) :=
    [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 4), (1, -1, 0), (15, 56, 0), (2, 0, 1)]
  let sepBank := fun A BV BW => covs.any (sepCov A BV BW)
  let entryFn := fun j : ℕ => (j, mkTri vAt 0 j, mkTri wAt 0 j, mkTri vAt 1 j, mkTri wAt 1 j)
  let row0 := (List.range 112).map entryFn

  have hSepSound : ∀ A BV BW, sepBank A BV BW = true →
      ∀ (p q : R3), InTri3 p A → InPush3 q BV BW → p ≠ q := by
    intro A BV BW hbank p q hp hq hpq
    dsimp only [sepBank] at hbank
    obtain ⟨c, _, hc⟩ := List.any_eq_true.mp hbank
    let Φ : R3 → ℝ := fun x => (c.1 : ℝ) * x 0 + (c.2.1 : ℝ) * x 1 + (c.2.2 : ℝ) * x 2
    have hΦ_q31 : ∀ P : ℤ × ℤ × ℤ, Φ (q31ToR3 P) = (b6DotZ3 c P : ℝ) / 2147483648 := by
      intro P
      dsimp only [Φ, q31ToR3, b6DotZ3]
      simp only [BraidClosure.mkR3, WithLp.ofLp_toLp, Fin.val_zero, Fin.val_one, Fin.val_two,
        ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
      push_cast
      ring
    have hΦ_tri : ∀ (x : R3) (T : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)), InTri3 x T →
        (b6MinZ (b6DotZ3 c T.1) (b6MinZ (b6DotZ3 c T.2.1) (b6DotZ3 c T.2.2)) : ℝ) / 2147483648 ≤ Φ x ∧
        Φ x ≤ (b6MaxZ (b6DotZ3 c T.1) (b6MaxZ (b6DotZ3 c T.2.1) (b6DotZ3 c T.2.2)) : ℝ) / 2147483648 := by
      rintro x T ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hsum, rfl⟩
      have hlin : Φ (w₁ • q31ToR3 T.1 + w₂ • q31ToR3 T.2.1 + w₃ • q31ToR3 T.2.2) =
          w₁ * Φ (q31ToR3 T.1) + w₂ * Φ (q31ToR3 T.2.1) + w₃ * Φ (q31ToR3 T.2.2) := by
        dsimp only [Φ]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hlin, hΦ_q31, hΦ_q31, hΦ_q31]
      set d₁ := b6DotZ3 c T.1
      set d₂ := b6DotZ3 c T.2.1
      set d₃ := b6DotZ3 c T.2.2
      have hmin1 : b6MinZ d₁ (b6MinZ d₂ d₃) ≤ d₁ := (hb6Min d₁ _).1
      have hmin2 : b6MinZ d₁ (b6MinZ d₂ d₃) ≤ d₂ := le_trans (hb6Min d₁ _).2 (hb6Min d₂ d₃).1
      have hmin3 : b6MinZ d₁ (b6MinZ d₂ d₃) ≤ d₃ := le_trans (hb6Min d₁ _).2 (hb6Min d₂ d₃).2
      have hmax1 : d₁ ≤ b6MaxZ d₁ (b6MaxZ d₂ d₃) := (hb6Max d₁ _).1
      have hmax2 : d₂ ≤ b6MaxZ d₁ (b6MaxZ d₂ d₃) := le_trans (hb6Max d₂ d₃).1 (hb6Max d₁ _).2
      have hmax3 : d₃ ≤ b6MaxZ d₁ (b6MaxZ d₂ d₃) := le_trans (hb6Max d₂ d₃).2 (hb6Max d₁ _).2
      have hmin1r : (b6MinZ d₁ (b6MinZ d₂ d₃) : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hmin1
      have hmin2r : (b6MinZ d₁ (b6MinZ d₂ d₃) : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hmin2
      have hmin3r : (b6MinZ d₁ (b6MinZ d₂ d₃) : ℝ) ≤ (d₃ : ℝ) := by exact_mod_cast hmin3
      have hmax1r : (d₁ : ℝ) ≤ (b6MaxZ d₁ (b6MaxZ d₂ d₃) : ℝ) := by exact_mod_cast hmax1
      have hmax2r : (d₂ : ℝ) ≤ (b6MaxZ d₁ (b6MaxZ d₂ d₃) : ℝ) := by exact_mod_cast hmax2
      have hmax3r : (d₃ : ℝ) ≤ (b6MaxZ d₁ (b6MaxZ d₂ d₃) : ℝ) := by exact_mod_cast hmax3
      have hmin1d : (b6MinZ d₁ (b6MinZ d₂ d₃) : ℝ) / 2147483648 ≤ (d₁ : ℝ) / 2147483648 := by
        linarith only [hmin1r]
      have hmin2d : (b6MinZ d₁ (b6MinZ d₂ d₃) : ℝ) / 2147483648 ≤ (d₂ : ℝ) / 2147483648 := by
        linarith only [hmin2r]
      have hmin3d : (b6MinZ d₁ (b6MinZ d₂ d₃) : ℝ) / 2147483648 ≤ (d₃ : ℝ) / 2147483648 := by
        linarith only [hmin3r]
      have hmax1d : (d₁ : ℝ) / 2147483648 ≤ (b6MaxZ d₁ (b6MaxZ d₂ d₃) : ℝ) / 2147483648 := by
        linarith only [hmax1r]
      have hmax2d : (d₂ : ℝ) / 2147483648 ≤ (b6MaxZ d₁ (b6MaxZ d₂ d₃) : ℝ) / 2147483648 := by
        linarith only [hmax2r]
      have hmax3d : (d₃ : ℝ) / 2147483648 ≤ (b6MaxZ d₁ (b6MaxZ d₂ d₃) : ℝ) / 2147483648 := by
        linarith only [hmax3r]
      have hlo1 := mul_le_mul_of_nonneg_left hmin1d hw₁
      have hlo2 := mul_le_mul_of_nonneg_left hmin2d hw₂
      have hlo3 := mul_le_mul_of_nonneg_left hmin3d hw₃
      have hhi1 := mul_le_mul_of_nonneg_left hmax1d hw₁
      have hhi2 := mul_le_mul_of_nonneg_left hmax2d hw₂
      have hhi3 := mul_le_mul_of_nonneg_left hmax3d hw₃
      have hsum_lo : w₁ * ((b6MinZ d₁ (b6MinZ d₂ d₃) : ℝ) / 2147483648) +
          w₂ * ((b6MinZ d₁ (b6MinZ d₂ d₃) : ℝ) / 2147483648) +
          w₃ * ((b6MinZ d₁ (b6MinZ d₂ d₃) : ℝ) / 2147483648) =
        (b6MinZ d₁ (b6MinZ d₂ d₃) : ℝ) / 2147483648 := by
        calc _ = (w₁ + w₂ + w₃) * ((b6MinZ d₁ (b6MinZ d₂ d₃) : ℝ) / 2147483648) := by ring
          _ = 1 * ((b6MinZ d₁ (b6MinZ d₂ d₃) : ℝ) / 2147483648) := by rw [hsum]
          _ = _ := one_mul _
      have hsum_hi : w₁ * ((b6MaxZ d₁ (b6MaxZ d₂ d₃) : ℝ) / 2147483648) +
          w₂ * ((b6MaxZ d₁ (b6MaxZ d₂ d₃) : ℝ) / 2147483648) +
          w₃ * ((b6MaxZ d₁ (b6MaxZ d₂ d₃) : ℝ) / 2147483648) =
        (b6MaxZ d₁ (b6MaxZ d₂ d₃) : ℝ) / 2147483648 := by
        calc _ = (w₁ + w₂ + w₃) * ((b6MaxZ d₁ (b6MaxZ d₂ d₃) : ℝ) / 2147483648) := by ring
          _ = 1 * ((b6MaxZ d₁ (b6MaxZ d₂ d₃) : ℝ) / 2147483648) := by rw [hsum]
          _ = _ := one_mul _
      exact ⟨by linarith only [hsum_lo, hlo1, hlo2, hlo3], by linarith only [hsum_hi, hhi1, hhi2, hhi3]⟩
    obtain ⟨hp_lo, hp_hi⟩ := hΦ_tri p A hp
    rcases hq with ⟨μ, ⟨hμ0, hμ1⟩, q_V, q_W, hqV, hqW, rfl⟩
    obtain ⟨hqV_lo, hqV_hi⟩ := hΦ_tri q_V BV hqV
    obtain ⟨hqW_lo, hqW_hi⟩ := hΦ_tri q_W BW hqW
    have hΦ_push : Φ ((1 - μ) • q_V + μ • q_W) = (1 - μ) * Φ q_V + μ * Φ q_W := by
      dsimp only [Φ]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hΦ_eq : Φ p = (1 - μ) * Φ q_V + μ * Φ q_W := by rw [hpq, hΦ_push]
    set minBV := b6MinZ (b6DotZ3 c BV.1) (b6MinZ (b6DotZ3 c BV.2.1) (b6DotZ3 c BV.2.2))
    set maxBV := b6MaxZ (b6DotZ3 c BV.1) (b6MaxZ (b6DotZ3 c BV.2.1) (b6DotZ3 c BV.2.2))
    set minBW := b6MinZ (b6DotZ3 c BW.1) (b6MinZ (b6DotZ3 c BW.2.1) (b6DotZ3 c BW.2.2))
    set maxBW := b6MaxZ (b6DotZ3 c BW.1) (b6MaxZ (b6DotZ3 c BW.2.1) (b6DotZ3 c BW.2.2))
    have hmBV : (b6MinZ minBV minBW : ℝ) ≤ (minBV : ℝ) := by exact_mod_cast (hb6Min minBV minBW).1
    have hmBW : (b6MinZ minBV minBW : ℝ) ≤ (minBW : ℝ) := by exact_mod_cast (hb6Min minBV minBW).2
    have hMBV : (maxBV : ℝ) ≤ (b6MaxZ maxBV maxBW : ℝ) := by exact_mod_cast (hb6Max maxBV maxBW).1
    have hMBW : (maxBW : ℝ) ≤ (b6MaxZ maxBV maxBW : ℝ) := by exact_mod_cast (hb6Max maxBV maxBW).2
    have h1mμ : 0 ≤ 1 - μ := by linarith only [hμ1]
    have hq_lo1 : (1 - μ) * ((b6MinZ minBV minBW : ℝ) / 2147483648) ≤ (1 - μ) * Φ q_V :=
      mul_le_mul_of_nonneg_left (by linarith only [hmBV, hqV_lo]) h1mμ
    have hq_lo2 : μ * ((b6MinZ minBV minBW : ℝ) / 2147483648) ≤ μ * Φ q_W :=
      mul_le_mul_of_nonneg_left (by linarith only [hmBW, hqW_lo]) hμ0
    have hq_hi1 : (1 - μ) * Φ q_V ≤ (1 - μ) * ((b6MaxZ maxBV maxBW : ℝ) / 2147483648) :=
      mul_le_mul_of_nonneg_left (by linarith only [hMBV, hqV_hi]) h1mμ
    have hq_hi2 : μ * Φ q_W ≤ μ * ((b6MaxZ maxBV maxBW : ℝ) / 2147483648) :=
      mul_le_mul_of_nonneg_left (by linarith only [hMBW, hqW_hi]) hμ0
    dsimp only [sepCov] at hc
    rw [Bool.or_eq_true, hb6Lt, hb6Lt] at hc
    rcases hc with hlt | hlt
    · have hlt_r : (b6MaxZ (b6DotZ3 c A.1) (b6MaxZ (b6DotZ3 c A.2.1) (b6DotZ3 c A.2.2)) : ℝ) <
          (b6MinZ minBV minBW : ℝ) := by exact_mod_cast hlt
      linarith only [hp_hi, hΦ_eq, hq_lo1, hq_lo2, hlt_r]
    · have hlt_r : (b6MaxZ maxBV maxBW : ℝ) <
          (b6MinZ (b6DotZ3 c A.1) (b6MinZ (b6DotZ3 c A.2.1) (b6DotZ3 c A.2.2)) : ℝ) := by
        exact_mod_cast hlt
      linarith only [hp_lo, hΦ_eq, hq_hi1, hq_hi2, hlt_r]

  
  have hCorPts : ∀ (bp bc bn mp mc mn : ℤ × ℤ × ℤ),
      let vp : ℤ × ℤ × ℤ := (2048 * bp.1, 2048 * bp.2.1, 2048 * bp.2.2)
      let vc : ℤ × ℤ × ℤ := (2048 * bc.1, 2048 * bc.2.1, 2048 * bc.2.2)
      let vn : ℤ × ℤ × ℤ := (2048 * bn.1, 2048 * bn.2.1, 2048 * bn.2.2)
      let wp : ℤ × ℤ × ℤ := (2048 * bp.1 + mp.1, 2048 * bp.2.1 + mp.2.1, 2048 * bp.2.2 + mp.2.2)
      let wc : ℤ × ℤ × ℤ := (2048 * bc.1 + mc.1, 2048 * bc.2.1 + mc.2.1, 2048 * bc.2.2 + mc.2.2)
      let wn : ℤ × ℤ × ℤ := (2048 * bn.1 + mn.1, 2048 * bn.2.1 + mn.2.1, 2048 * bn.2.2 + mn.2.2)
      (1 - (1 / 4096 : ℝ)) • q256ToR3 bc + (1 / 4096 : ℝ) • q256ToR3 bp = q31ToR3 (lerpZ vp vc 4095) ∧
      q256ToR3 bc = q31ToR3 (4096 * vc.1, 4096 * vc.2.1, 4096 * vc.2.2) ∧
      (1 - (1 / 4096 : ℝ)) • q256ToR3 bc + (1 / 4096 : ℝ) • q256ToR3 bn = q31ToR3 (lerpZ vc vn 1) ∧
      ((1 - (1 / 4096 : ℝ)) • q256ToR3 bc + (1 / 4096 : ℝ) • q256ToR3 bp) +
          (1 / 8192 : ℝ) • ((1 - (1 / 4096 : ℝ)) • q64ToR3 mc + (1 / 4096 : ℝ) • q64ToR3 mp) =
        q31ToR3 (lerpZ wp wc 4095) ∧
      q256ToR3 bc + (1 / 8192 : ℝ) • q64ToR3 mc =
        q31ToR3 (4096 * wc.1, 4096 * wc.2.1, 4096 * wc.2.2) ∧
      ((1 - (1 / 4096 : ℝ)) • q256ToR3 bc + (1 / 4096 : ℝ) • q256ToR3 bn) +
          (1 / 8192 : ℝ) • ((1 - (1 / 4096 : ℝ)) • q64ToR3 mc + (1 / 4096 : ℝ) • q64ToR3 mn) =
        q31ToR3 (lerpZ wc wn 1) := by
    intro bp bc bn mp mc mn
    dsimp only [q256ToR3, q64ToR3, q31ToR3, lerpZ]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> {
      ext idx_c
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, BraidClosure.mkR3, WithLp.ofLp_toLp]
      split_ifs <;> push_cast <;> ring
    }

  have hSegInTri : ∀ (bc bn mc mn : ℤ × ℤ × ℤ) (nlo nhi : ℤ),
      nlo < nhi →
      let vc : ℤ × ℤ × ℤ := (2048 * bc.1, 2048 * bc.2.1, 2048 * bc.2.2)
      let vn : ℤ × ℤ × ℤ := (2048 * bn.1, 2048 * bn.2.1, 2048 * bn.2.2)
      let wc : ℤ × ℤ × ℤ := (2048 * bc.1 + mc.1, 2048 * bc.2.1 + mc.2.1, 2048 * bc.2.2 + mc.2.2)
      let wn : ℤ × ℤ × ℤ := (2048 * bn.1 + mn.1, 2048 * bn.2.1 + mn.2.1, 2048 * bn.2.2 + mn.2.2)
      let TV := (lerpZ vc vn nlo, lerpZ vc vn nlo, lerpZ vc vn nhi)
      let TW := (lerpZ wc wn nlo, lerpZ wc wn nlo, lerpZ wc wn nhi)
      ∀ (α : ℝ), α ∈ Set.Icc ((nlo : ℝ) / 4096) ((nhi : ℝ) / 4096) →
        InTri3 ((1 - α) • q256ToR3 bc + α • q256ToR3 bn) TV ∧
        ∀ (lam : ℝ), lam ∈ Set.Icc (0 : ℝ) (1 / 8192) →
          InPush3 ((1 - α) • q256ToR3 bc + α • q256ToR3 bn +
            lam • ((1 - α) • q64ToR3 mc + α • q64ToR3 mn)) TV TW := by
    intro bc bn mc mn nlo nhi hlt vc vn wc wn TV TW α ⟨hα_lo, hα_hi⟩
    have hlt_r : (nlo : ℝ) < (nhi : ℝ) := by exact_mod_cast hlt
    have hdiff_pos : 0 < (nhi : ℝ) - (nlo : ℝ) := by linarith
    have hdiff_ne : (nhi : ℝ) - (nlo : ℝ) ≠ 0 := ne_of_gt hdiff_pos
    let τ : ℝ := (4096 * α - (nlo : ℝ)) / ((nhi : ℝ) - (nlo : ℝ))
    have hτ0 : 0 ≤ τ := div_nonneg (by linarith) hdiff_pos.le
    have hτ1 : τ ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith)
    have hV_eq : (1 - α) • q256ToR3 bc + α • q256ToR3 bn =
        (1 - τ) • q31ToR3 TV.1 + (0 : ℝ) • q31ToR3 TV.2.1 + τ • q31ToR3 TV.2.2 := by
      dsimp only [TV, vc, vn, τ, q256ToR3, q31ToR3, lerpZ]
      ext idx_c
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, BraidClosure.mkR3, WithLp.ofLp_toLp]
      split_ifs <;> { field_simp [hdiff_ne]; push_cast; ring }
    have hV_in : InTri3 ((1 - α) • q256ToR3 bc + α • q256ToR3 bn) TV :=
      ⟨1 - τ, 0, τ, by linarith, le_rfl, hτ0, by ring, hV_eq⟩
    refine ⟨hV_in, ?_⟩
    intro lam ⟨hlam0, hlam1⟩
    let q_W : R3 := (1 - τ) • q31ToR3 TW.1 + (0 : ℝ) • q31ToR3 TW.2.1 + τ • q31ToR3 TW.2.2
    have hW_in : InTri3 q_W TW := ⟨1 - τ, 0, τ, by linarith, le_rfl, hτ0, by ring, rfl⟩
    refine ⟨8192 * lam, ⟨by linarith, by linarith⟩,
      (1 - α) • q256ToR3 bc + α • q256ToR3 bn, q_W, hV_in, hW_in, ?_⟩
    dsimp only [q_W, TW, wc, wn, τ, q256ToR3, q64ToR3, q31ToR3, lerpZ]
    ext idx_c
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, BraidClosure.mkR3, WithLp.ofLp_toLp]
    split_ifs <;> { field_simp [hdiff_ne]; push_cast; ring }

  have hSepCert :
      ((List.range 112).all (fun i =>
         let A0 := mkTri vAt 0 i
         let A1 := mkTri vAt 1 i
         row0.all (fun r =>
           let j := r.1
           let BV0 := r.2.1
           let BW0 := r.2.2.1
           let BV1 := r.2.2.2.1
           let BW1 := r.2.2.2.2
           (if i == j then true else sepBank A0 BV0 BW0) &&
           (if j == i || (j + 1) % 112 == i then true else sepBank A0 BV1 BW1) &&
           (if i == j || (i + 1) % 112 == j then true else sepBank A1 BV0 BW0) &&
           (if i == j || (i + 1) % 112 == j || (j + 1) % 112 == i then true else sepBank A1 BV1 BW1))) &&
       (List.range 112).all (fun k =>
         let km1 := (k + 111) % 112
         sepBank (mkTri vAt 0 k) (mkTri vAt 2 k) (mkTri wAt 2 k) &&
         sepBank (mkTri vAt 0 k) (mkTri vAt 3 km1) (mkTri wAt 3 km1) &&
         sepBank (mkTri vAt 2 k) (mkTri vAt 0 k) (mkTri wAt 0 k) &&
         sepBank (mkTri vAt 3 km1) (mkTri vAt 0 k) (mkTri wAt 0 k) &&
         sepBank (mkTri vAt 3 km1) (mkTri vAt 1 k) (mkTri wAt 1 k) &&
         sepBank (mkTri vAt 1 km1) (mkTri vAt 2 k) (mkTri wAt 2 k) &&
         sepBank (mkTri vAt 1 k) (mkTri vAt 3 km1) (mkTri wAt 3 km1) &&
         sepBank (mkTri vAt 2 k) (mkTri vAt 1 km1) (mkTri wAt 1 km1))) = true := by
    dsimp only [lerpZ, vAt, wAt, mkTri, sepCov, covs, sepBank, entryFn, row0]
    decide
  rw [Bool.and_eq_true] at hSepCert
  rcases hSepCert with ⟨hSepNonInc, hSepTrim⟩

  
  
  
  intro lam ⟨hlam_pos, hlam_hi⟩ s t heq
  let B_tilde : ℝ → R3 := fun z => smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ) (2 * Real.pi * z / 112)
  let Xi_tilde : ℝ → R3 := fun z => smoothCornerRound f6bMiterVerts (1 / 4096 : ℝ) (2 * Real.pi * z / 112)
  have hpi2_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  let x : ℝ := 112 * s / (2 * Real.pi)
  let y : ℝ := 112 * t / (2 * Real.pi)
  have hx_ang : 2 * Real.pi * x / 112 = s := by dsimp [x]; field_simp [hpi2_ne]
  have hy_ang : 2 * Real.pi * y / 112 = t := by dsimp [y]; field_simp [hpi2_ne]
  have heq_xy : B_tilde x = B_tilde y + lam • Xi_tilde y := by
    dsimp only [B_tilde, Xi_tilde]
    rwa [hx_ang, hy_ang]

  
  have hNoSameEdge : ∀ (i : ℕ), i < 112 →
      ∀ x' ∈ Set.Icc ((i : ℝ) + 1 / 4096) ((i : ℝ) + 1 - 1 / 4096),
      ∀ y' ∈ Set.Icc ((i : ℝ) + 1 / 4096) ((i : ℝ) + 1 - 1 / 4096),
        B_tilde x' ≠ B_tilde y' + lam • Xi_tilde y' := by
    intro i hi x' ⟨hx_lo, hx_hi⟩ y' ⟨hy_lo, hy_hi⟩ hcol
    let αx : ℝ := x' - (i : ℝ)
    let αy : ℝ := y' - (i : ℝ)
    have hαx : αx ∈ Set.Icc (1 / 4096 : ℝ) (1 - 1 / 4096) :=
      ⟨by dsimp [αx]; linarith, by dsimp [αx]; linarith⟩
    have hαy : αy ∈ Set.Icc (1 / 4096 : ℝ) (1 - 1 / 4096) :=
      ⟨by dsimp [αy]; linarith, by dsimp [αy]; linarith⟩
    have hBx : B_tilde x' =
        (1 - αx) • frame6BlueVerts.getD i 0 + αx • frame6BlueVerts.getD ((i + 1) % 112) 0 := by
      dsimp only [B_tilde]
      rw [show x' = (i : ℝ) + αx by dsimp [αx]; ring]
      exact hEdge frame6BlueVerts hLenB i hi αx hαx
    have hBy : B_tilde y' =
        (1 - αy) • frame6BlueVerts.getD i 0 + αy • frame6BlueVerts.getD ((i + 1) % 112) 0 := by
      dsimp only [B_tilde]
      rw [show y' = (i : ℝ) + αy by dsimp [αy]; ring]
      exact hEdge frame6BlueVerts hLenB i hi αy hαy
    have hXiy : Xi_tilde y' =
        (1 - αy) • f6bMiterVerts.getD i 0 + αy • f6bMiterVerts.getD ((i + 1) % 112) 0 := by
      dsimp only [Xi_tilde]
      rw [show y' = (i : ℝ) + αy by dsimp [αy]; ring]
      exact hEdge f6bMiterVerts hLenM i hi αy hαy
    let ip1 := (i + 1) % 112
    have hip1 : ip1 < 112 := Nat.mod_lt _ (by omega)
    have hip1_prev : (ip1 + 111) % 112 = i := by dsimp [ip1]; omega
    let dout : R3 := frame6BlueVerts.getD ip1 0 - frame6BlueVerts.getD i 0
    let mi : R3 := f6bMiterVerts.getD i 0
    let mip1 : R3 := f6bMiterVerts.getD ip1 0
    have hD1 : 0 < dout 0 * mi 1 - dout 1 * mi 0 := (hWinDets i hi).2.2.2.2.1
    have hD2 : 0 < dout 0 * mip1 1 - dout 1 * mip1 0 := by
      have h := (hWinDets ip1 hip1).2.1
      dsimp only at h
      rwa [hip1_prev] at h
    have hsub_eq : (αx - αy) • dout = lam • ((1 - αy) • mi + αy • mip1) := by
      have hdiff : B_tilde x' - B_tilde y' = lam • Xi_tilde y' := by
        rw [hcol]; abel
      rw [hBx, hBy, hXiy] at hdiff
      dsimp only [dout, mi, mip1, ip1] at hdiff ⊢
      calc (αx - αy) • (frame6BlueVerts.getD ((i + 1) % 112) 0 - frame6BlueVerts.getD i 0)
          = ((1 - αx) • frame6BlueVerts.getD i 0 + αx • frame6BlueVerts.getD ((i + 1) % 112) 0) -
            ((1 - αy) • frame6BlueVerts.getD i 0 + αy • frame6BlueVerts.getD ((i + 1) % 112) 0) := by
              module
        _ = lam • ((1 - αy) • f6bMiterVerts.getD i 0 + αy • f6bMiterVerts.getD ((i + 1) % 112) 0) :=
            hdiff
    have h0 := congr_arg (fun v : R3 => v 0) hsub_eq
    have h1 := congr_arg (fun v : R3 => v 1) hsub_eq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
    have hdet_simp : lam * ((1 - αy) * (dout 0 * mi 1 - dout 1 * mi 0) +
        αy * (dout 0 * mip1 1 - dout 1 * mip1 0)) = 0 := by
      calc lam * ((1 - αy) * (dout 0 * mi 1 - dout 1 * mi 0) +
              αy * (dout 0 * mip1 1 - dout 1 * mip1 0))
          = dout 0 * (lam * ((1 - αy) * mi 1 + αy * mip1 1)) -
            dout 1 * (lam * ((1 - αy) * mi 0 + αy * mip1 0)) := by ring
        _ = dout 0 * ((αx - αy) * dout 1) - dout 1 * ((αx - αy) * dout 0) := by rw [← h1, ← h0]
        _ = 0 := by ring
    have hαy_lo : (1 / 4096 : ℝ) ≤ αy := hαy.1
    have hαy_hi : αy ≤ 1 - 1 / 4096 := hαy.2
    have hpos_sum : 0 < (1 - αy) * (dout 0 * mi 1 - dout 1 * mi 0) +
        αy * (dout 0 * mip1 1 - dout 1 * mip1 0) :=
      add_pos (mul_pos (by linarith only [hαy_hi]) hD1) (mul_pos (by linarith only [hαy_lo]) hD2)
    have hpos_prod : 0 < lam * ((1 - αy) * (dout 0 * mi 1 - dout 1 * mi 0) +
        αy * (dout 0 * mip1 1 - dout 1 * mip1 0)) := mul_pos hlam_pos hpos_sum
    linarith only [hpos_prod, hdet_simp]

  
  have hNoSameWin : ∀ (k : ℕ), k < 112 →
      ∀ x' ∈ Set.Icc ((k : ℝ) - 1 / 64) ((k : ℝ) + 1 / 64),
      ∀ y' ∈ Set.Icc ((k : ℝ) - 1 / 64) ((k : ℝ) + 1 / 64),
        B_tilde x' ≠ B_tilde y' + lam • Xi_tilde y' := by
    intro k hk x' ⟨hx_lo, hx_hi⟩ y' ⟨hy_lo, hy_hi⟩ hcol
    let u₁ : ℝ := x' - (k : ℝ)
    let u₂ : ℝ := y' - (k : ℝ)
    have hu₁_Ico : u₁ ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) :=
      ⟨by dsimp [u₁]; linarith, by dsimp [u₁]; linarith⟩
    have hu₂_Ico : u₂ ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) :=
      ⟨by dsimp [u₂]; linarith, by dsimp [u₂]; linarith⟩
    have hu₂_r : u₂ ∈ Set.Icc (-(1 / 64 : ℝ)) (1 / 64) :=
      ⟨by dsimp [u₂]; linarith, by dsimp [u₂]; linarith⟩
    obtain ⟨w_m, w_0, w_p, hwm, hw0, hwp, hwsum, hw_eval⟩ :=
      hBary (1 / 64 : ℝ) ⟨by norm_num, by norm_num⟩ u₂ hu₂_r
    have hXi_eq : Xi_tilde y' =
        w_m • ((63 / 64 : ℝ) • f6bMiterVerts.getD k 0 +
            (1 / 64 : ℝ) • f6bMiterVerts.getD ((k + 111) % 112) 0) +
          w_0 • f6bMiterVerts.getD k 0 +
          w_p • ((63 / 64 : ℝ) • f6bMiterVerts.getD k 0 +
            (1 / 64 : ℝ) • f6bMiterVerts.getD ((k + 1) % 112) 0) := by
      dsimp only [Xi_tilde]
      have h := hw_eval f6bMiterVerts hLenM k hk
      rw [show (k : ℝ) + u₂ = y' by dsimp [u₂]; ring,
          show (1 : ℝ) - 1 / 64 = 63 / 64 by norm_num] at h
      exact h
    let din : R3 := frame6BlueVerts.getD k 0 - frame6BlueVerts.getD ((k + 111) % 112) 0
    let dout : R3 := frame6BlueVerts.getD ((k + 1) % 112) 0 - frame6BlueVerts.getD k 0
    let qm : R3 := (63 / 64 : ℝ) • f6bMiterVerts.getD k 0 +
      (1 / 64 : ℝ) • f6bMiterVerts.getD ((k + 111) % 112) 0
    let mc : R3 := f6bMiterVerts.getD k 0
    let qp : R3 := (63 / 64 : ℝ) • f6bMiterVerts.getD k 0 +
      (1 / 64 : ℝ) • f6bMiterVerts.getD ((k + 1) % 112) 0
    have hw_dets := hWinDets k hk
    have hd1 : 0 < din 0 * qm 1 - din 1 * qm 0 := hw_dets.1
    have hd2 : 0 < din 0 * mc 1 - din 1 * mc 0 := hw_dets.2.1
    have hd3 : 0 < din 0 * qp 1 - din 1 * qp 0 := hw_dets.2.2.1
    have hd4 : 0 < dout 0 * qm 1 - dout 1 * qm 0 := hw_dets.2.2.2.1
    have hd5 : 0 < dout 0 * mc 1 - dout 1 * mc 0 := hw_dets.2.2.2.2.1
    have hd6 : 0 < dout 0 * qp 1 - dout 1 * qp 0 := hw_dets.2.2.2.2.2
    let w : R3 := Xi_tilde y'
    have hw_c0 : w 0 = w_m * qm 0 + w_0 * mc 0 + w_p * qp 0 := by
      change (Xi_tilde y') 0 = _
      rw [hXi_eq]
      dsimp only [qm, mc, qp]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hw_c1 : w 1 = w_m * qm 1 + w_0 * mc 1 + w_p * qp 1 := by
      change (Xi_tilde y') 1 = _
      rw [hXi_eq]
      dsimp only [qm, mc, qp]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hBaryPos : ∀ (A B C : ℝ), 0 < A → 0 < B → 0 < C →
        0 < w_m * A + w_0 * B + w_p * C := by
      intro A B C hA hB hC
      let m := min A (min B C)
      have hm_pos : 0 < m := lt_min hA (lt_min hB hC)
      have h1 : w_m * m ≤ w_m * A := mul_le_mul_of_nonneg_left (min_le_left _ _) hwm
      have h2 : w_0 * m ≤ w_0 * B :=
        mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (min_le_left _ _)) hw0
      have h3 : w_p * m ≤ w_p * C :=
        mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (min_le_right _ _)) hwp
      have hsum_m : w_m * m + w_0 * m + w_p * m = m := by
        calc w_m * m + w_0 * m + w_p * m = (w_m + w_0 + w_p) * m := by ring
          _ = 1 * m := by rw [hwsum]
          _ = m := one_mul m
      linarith only [hm_pos, h1, h2, h3, hsum_m]
    have hDin_pos : 0 < din 0 * w 1 - din 1 * w 0 := by
      have heq_det : din 0 * w 1 - din 1 * w 0 =
          w_m * (din 0 * qm 1 - din 1 * qm 0) +
          w_0 * (din 0 * mc 1 - din 1 * mc 0) +
          w_p * (din 0 * qp 1 - din 1 * qp 0) := by
        rw [hw_c0, hw_c1]; ring
      rw [heq_det]
      exact hBaryPos _ _ _ hd1 hd2 hd3
    have hDout_pos : 0 < dout 0 * w 1 - dout 1 * w 0 := by
      have heq_det : dout 0 * w 1 - dout 1 * w 0 =
          w_m * (dout 0 * qm 1 - dout 1 * qm 0) +
          w_0 * (dout 0 * mc 1 - dout 1 * mc 0) +
          w_p * (dout 0 * qp 1 - dout 1 * qp 0) := by
        rw [hw_c0, hw_c1]; ring
      rw [heq_det]
      exact hBaryPos _ _ _ hd4 hd5 hd6
    have hChordPos : ∀ (c_in c_out δ : ℝ),
        0 < δ → c_in + c_out = δ → 0 ≤ c_in → 0 ≤ c_out →
        0 < c_in * (din 0 * w 1 - din 1 * w 0) + c_out * (dout 0 * w 1 - dout 1 * w 0) := by
      intro c_in c_out δ hδ hcsum hcin hcout
      let dm := min (din 0 * w 1 - din 1 * w 0) (dout 0 * w 1 - dout 1 * w 0)
      have hdm_pos : 0 < dm := lt_min hDin_pos hDout_pos
      have hc1 : c_in * dm ≤ c_in * (din 0 * w 1 - din 1 * w 0) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hcin
      have hc2 : c_out * dm ≤ c_out * (dout 0 * w 1 - dout 1 * w 0) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hcout
      have hδ_pos : 0 < δ * dm := mul_pos hδ hdm_pos
      have hsum_dm : c_in * dm + c_out * dm = δ * dm := by
        calc c_in * dm + c_out * dm = (c_in + c_out) * dm := by ring
          _ = δ * dm := by rw [hcsum]
      linarith only [hδ_pos, hc1, hc2, hsum_dm]
    rcases lt_trichotomy u₁ u₂ with hlt | heq_u | hgt
    · obtain ⟨c_in, c_out, hcsum, hcnn, hc_eval⟩ := hChord u₂ u₁ hu₂_Ico hu₁_Ico
      obtain ⟨hcin, hcout⟩ := hcnn (le_of_lt hlt)
      have hB_diff : B_tilde y' - B_tilde x' = c_in • din + c_out • dout := by
        dsimp only [B_tilde, din, dout]
        have h := hc_eval frame6BlueVerts hLenB k hk
        rw [show (k : ℝ) + u₂ = y' by dsimp [u₂]; ring,
            show (k : ℝ) + u₁ = x' by dsimp [u₁]; ring] at h
        exact h
      have hvec : c_in • din + c_out • dout = -(lam • w) := by
        rw [← hB_diff, hcol]; dsimp only [w]; abel
      have hv0 := congr_arg (fun v : R3 => v 0) hvec
      have hv1 := congr_arg (fun v : R3 => v 1) hvec
      simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at hv0 hv1
      have hzero : c_in * (din 0 * w 1 - din 1 * w 0) +
          c_out * (dout 0 * w 1 - dout 1 * w 0) = 0 := by
        calc c_in * (din 0 * w 1 - din 1 * w 0) + c_out * (dout 0 * w 1 - dout 1 * w 0)
            = (c_in * din 0 + c_out * dout 0) * w 1 -
              (c_in * din 1 + c_out * dout 1) * w 0 := by ring
          _ = (-(lam * w 0)) * w 1 - (-(lam * w 1)) * w 0 := by rw [hv0, hv1]
          _ = 0 := by ring
      have hpos := hChordPos c_in c_out (u₂ - u₁) (by linarith only [hlt]) hcsum hcin hcout
      linarith only [hpos, hzero]
    · have hxy_eq : x' = y' := by dsimp [u₁, u₂] at heq_u; linarith
      rw [hxy_eq] at hcol
      have hzero_w : lam • w = 0 := by
        dsimp only [w]
        calc lam • Xi_tilde y' = (B_tilde y' + lam • Xi_tilde y') - B_tilde y' := by abel
          _ = B_tilde y' - B_tilde y' := by rw [← hcol]
          _ = 0 := sub_self _
      have hw0_z : lam * w 0 = 0 := by
        have := congr_arg (fun v : R3 => v 0) hzero_w
        simpa [PiLp.smul_apply, smul_eq_mul] using this
      have hw1_z : lam * w 1 = 0 := by
        have := congr_arg (fun v : R3 => v 1) hzero_w
        simpa [PiLp.smul_apply, smul_eq_mul] using this
      have hw0_eq : w 0 = 0 := (mul_eq_zero.mp hw0_z).resolve_left (ne_of_gt hlam_pos)
      have hw1_eq : w 1 = 0 := (mul_eq_zero.mp hw1_z).resolve_left (ne_of_gt hlam_pos)
      rw [hw0_eq, hw1_eq] at hDin_pos
      norm_num at hDin_pos
    · obtain ⟨c_in, c_out, hcsum, hcnn, hc_eval⟩ := hChord u₁ u₂ hu₁_Ico hu₂_Ico
      obtain ⟨hcin, hcout⟩ := hcnn (le_of_lt hgt)
      have hB_diff : B_tilde x' - B_tilde y' = c_in • din + c_out • dout := by
        dsimp only [B_tilde, din, dout]
        have h := hc_eval frame6BlueVerts hLenB k hk
        rw [show (k : ℝ) + u₁ = x' by dsimp [u₁]; ring,
            show (k : ℝ) + u₂ = y' by dsimp [u₂]; ring] at h
        exact h
      have hvec : c_in • din + c_out • dout = lam • w := by
        rw [← hB_diff, hcol]; dsimp only [w]; abel
      have hv0 := congr_arg (fun v : R3 => v 0) hvec
      have hv1 := congr_arg (fun v : R3 => v 1) hvec
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hv0 hv1
      have hzero : c_in * (din 0 * w 1 - din 1 * w 0) +
          c_out * (dout 0 * w 1 - dout 1 * w 0) = 0 := by
        calc c_in * (din 0 * w 1 - din 1 * w 0) + c_out * (dout 0 * w 1 - dout 1 * w 0)
            = (c_in * din 0 + c_out * dout 0) * w 1 -
              (c_in * din 1 + c_out * dout 1) * w 0 := by ring
          _ = (lam * w 0) * w 1 - (lam * w 1) * w 0 := by rw [hv0, hv1]
          _ = 0 := by ring
      have hpos := hChordPos c_in c_out (u₁ - u₂) (by linarith only [hgt]) hcsum hcin hcout
      linarith only [hpos, hzero]

  
  have hShiftR : ∀ (m k : ℕ), m < 112 → k < 112 → (m + 1) % 112 = k →
      ∀ z₀ ∈ Set.Icc ((m : ℝ) + 1 - 1 / 64) ((m : ℝ) + 1 - 1 / 4096),
        ∃ z' ∈ Set.Icc ((k : ℝ) - 1 / 64) ((k : ℝ) + 1 / 64),
          B_tilde z' = B_tilde z₀ ∧ Xi_tilde z' = Xi_tilde z₀ := by
    intro m k hm hk hmk z₀ ⟨hz_lo, hz_hi⟩
    by_cases hk0 : k = 0
    · have hm111 : m = 111 := by omega
      refine ⟨z₀ - 112, ?_, ?_, ?_⟩
      · subst hk0 hm111
        norm_num at hz_lo hz_hi ⊢
        exact ⟨by linarith, by linarith⟩
      · have hz : z₀ = (z₀ - 112) + ((1 : ℤ) : ℝ) * 112 := by push_cast; ring
        dsimp only [B_tilde]
        conv_rhs => rw [hz]
        exact (hPer frame6BlueVerts hLenB (z₀ - 112) 1).symm
      · have hz : z₀ = (z₀ - 112) + ((1 : ℤ) : ℝ) * 112 := by push_cast; ring
        dsimp only [Xi_tilde]
        conv_rhs => rw [hz]
        exact (hPer f6bMiterVerts hLenM (z₀ - 112) 1).symm
    · have hmk_eq : m + 1 = k := by omega
      have hmk_r : (m : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hmk_eq
      exact ⟨z₀, ⟨by linarith, by linarith⟩, rfl, rfl⟩

  
  have hMemCor : ∀ (k : ℕ), k < 112 →
      ∀ z₀ ∈ Set.Icc ((k : ℝ) - 1 / 4096) ((k : ℝ) + 1 / 4096),
        InTri3 (B_tilde z₀) (mkTri vAt 0 k) ∧
        InPush3 (B_tilde z₀ + lam • Xi_tilde z₀) (mkTri vAt 0 k) (mkTri wAt 0 k) := by
    intro k hk z₀ ⟨hz_lo, hz_hi⟩
    let u : ℝ := z₀ - (k : ℝ)
    have hu_mem : u ∈ Set.Icc (-(1 / 4096 : ℝ)) (1 / 4096) :=
      ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
    obtain ⟨w_m, w_0, w_p, hwm, hw0, hwp, hwsum, hw_eval⟩ :=
      hBary (1 / 4096 : ℝ) ⟨le_rfl, by norm_num⟩ u hu_mem
    have hkm1 : (k + 111) % 112 < 112 := Nat.mod_lt _ (by omega)
    have hkp1 : (k + 1) % 112 < 112 := Nat.mod_lt _ (by omega)
    have hB_eq : B_tilde z₀ =
        w_m • ((1 - (1 / 4096 : ℝ)) • q256ToR3 (frame6BlueQ256.getD k (0, 0, 0)) +
            (1 / 4096 : ℝ) • q256ToR3 (frame6BlueQ256.getD ((k + 111) % 112) (0, 0, 0))) +
          w_0 • q256ToR3 (frame6BlueQ256.getD k (0, 0, 0)) +
          w_p • ((1 - (1 / 4096 : ℝ)) • q256ToR3 (frame6BlueQ256.getD k (0, 0, 0)) +
            (1 / 4096 : ℝ) • q256ToR3 (frame6BlueQ256.getD ((k + 1) % 112) (0, 0, 0))) := by
      dsimp only [B_tilde]
      have h := hw_eval frame6BlueVerts hLenB k hk
      rw [show (k : ℝ) + u = z₀ by dsimp [u]; ring,
          hBlueGet k hk, hBlueGet _ hkm1, hBlueGet _ hkp1] at h
      exact h
    have hM_eq : Xi_tilde z₀ =
        w_m • ((1 - (1 / 4096 : ℝ)) • q64ToR3 (f6bMiterQ64.getD k (0, 0, 0)) +
            (1 / 4096 : ℝ) • q64ToR3 (f6bMiterQ64.getD ((k + 111) % 112) (0, 0, 0))) +
          w_0 • q64ToR3 (f6bMiterQ64.getD k (0, 0, 0)) +
          w_p • ((1 - (1 / 4096 : ℝ)) • q64ToR3 (f6bMiterQ64.getD k (0, 0, 0)) +
            (1 / 4096 : ℝ) • q64ToR3 (f6bMiterQ64.getD ((k + 1) % 112) (0, 0, 0))) := by
      dsimp only [Xi_tilde]
      have h := hw_eval f6bMiterVerts hLenM k hk
      rw [show (k : ℝ) + u = z₀ by dsimp [u]; ring,
          hMiterGet k hk, hMiterGet _ hkm1, hMiterGet _ hkp1] at h
      exact h
    obtain ⟨hcV1, hcV2, hcV3, hcW1, hcW2, hcW3⟩ :=
      hCorPts (frame6BlueQ256.getD ((k + 111) % 112) (0, 0, 0))
              (frame6BlueQ256.getD k (0, 0, 0))
              (frame6BlueQ256.getD ((k + 1) % 112) (0, 0, 0))
              (f6bMiterQ64.getD ((k + 111) % 112) (0, 0, 0))
              (f6bMiterQ64.getD k (0, 0, 0))
              (f6bMiterQ64.getD ((k + 1) % 112) (0, 0, 0))
    have hB_tri : InTri3 (B_tilde z₀) (mkTri vAt 0 k) := by
      refine ⟨w_m, w_0, w_p, hwm, hw0, hwp, hwsum, ?_⟩
      rw [hB_eq, hcV1, hcV3, hcV2]
      rfl
    refine ⟨hB_tri, ?_⟩
    let q_W : R3 := B_tilde z₀ + (1 / 8192 : ℝ) • Xi_tilde z₀
    have hW_tri : InTri3 q_W (mkTri wAt 0 k) := by
      refine ⟨w_m, w_0, w_p, hwm, hw0, hwp, hwsum, ?_⟩
      dsimp only [q_W]
      calc B_tilde z₀ + (1 / 8192 : ℝ) • Xi_tilde z₀
          = w_m • (((1 - (1 / 4096 : ℝ)) • q256ToR3 (frame6BlueQ256.getD k (0, 0, 0)) +
                (1 / 4096 : ℝ) • q256ToR3 (frame6BlueQ256.getD ((k + 111) % 112) (0, 0, 0))) +
              (1 / 8192 : ℝ) • ((1 - (1 / 4096 : ℝ)) • q64ToR3 (f6bMiterQ64.getD k (0, 0, 0)) +
                (1 / 4096 : ℝ) • q64ToR3 (f6bMiterQ64.getD ((k + 111) % 112) (0, 0, 0)))) +
            w_0 • (q256ToR3 (frame6BlueQ256.getD k (0, 0, 0)) +
              (1 / 8192 : ℝ) • q64ToR3 (f6bMiterQ64.getD k (0, 0, 0))) +
            w_p • (((1 - (1 / 4096 : ℝ)) • q256ToR3 (frame6BlueQ256.getD k (0, 0, 0)) +
                (1 / 4096 : ℝ) • q256ToR3 (frame6BlueQ256.getD ((k + 1) % 112) (0, 0, 0))) +
              (1 / 8192 : ℝ) • ((1 - (1 / 4096 : ℝ)) • q64ToR3 (f6bMiterQ64.getD k (0, 0, 0)) +
                (1 / 4096 : ℝ) • q64ToR3 (f6bMiterQ64.getD ((k + 1) % 112) (0, 0, 0)))) := by
              rw [hB_eq, hM_eq]; module
        _ = w_m • q31ToR3 (mkTri wAt 0 k).1 + w_0 • q31ToR3 (mkTri wAt 0 k).2.1 +
            w_p • q31ToR3 (mkTri wAt 0 k).2.2 := by
              rw [hcW1, hcW3, hcW2]; rfl
    refine ⟨8192 * lam, ⟨by linarith, by linarith⟩, B_tilde z₀, q_W, hB_tri, hW_tri, ?_⟩
    dsimp only [q_W]
    ext idx_c
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hMemEdg : ∀ (kind : ℕ), (kind = 1 ∨ kind = 2 ∨ kind = 3) →
      ∀ (k : ℕ), k < 112 →
      let nlo : ℤ := if kind == 2 then 64 else 1
      let nhi : ℤ := if kind == 3 then 4032 else 4095
      ∀ z₀ ∈ Set.Icc ((k : ℝ) + (nlo : ℝ) / 4096) ((k : ℝ) + (nhi : ℝ) / 4096),
        InTri3 (B_tilde z₀) (mkTri vAt kind k) ∧
        InPush3 (B_tilde z₀ + lam • Xi_tilde z₀) (mkTri vAt kind k) (mkTri wAt kind k) := by
    intro kind hkind k hk nlo nhi z₀ ⟨hz_lo, hz_hi⟩
    have hn_bounds : 1 ≤ nlo ∧ nlo < nhi ∧ nhi ≤ 4095 := by
      rcases hkind with rfl | rfl | rfl <;> dsimp [nlo, nhi] <;> omega
    have hkind_ne0 : (kind == 0) = false := by
      rcases hkind with rfl | rfl | rfl <;> rfl
    let α : ℝ := z₀ - (k : ℝ)
    have hα_n : α ∈ Set.Icc ((nlo : ℝ) / 4096) ((nhi : ℝ) / 4096) :=
      ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
    have hnlo_r : (1 : ℝ) ≤ (nlo : ℝ) := by exact_mod_cast hn_bounds.1
    have hnhi_r : (nhi : ℝ) ≤ 4095 := by exact_mod_cast hn_bounds.2.2
    have hα_full : α ∈ Set.Icc (1 / 4096 : ℝ) (1 - 1 / 4096) :=
      ⟨by linarith [hα_n.1], by linarith [hα_n.2]⟩
    have hkp1 : (k + 1) % 112 < 112 := Nat.mod_lt _ (by omega)
    have hB_eq : B_tilde z₀ =
        (1 - α) • q256ToR3 (frame6BlueQ256.getD k (0, 0, 0)) +
          α • q256ToR3 (frame6BlueQ256.getD ((k + 1) % 112) (0, 0, 0)) := by
      dsimp only [B_tilde]
      rw [show z₀ = (k : ℝ) + α by dsimp [α]; ring,
          hEdge frame6BlueVerts hLenB k hk α hα_full,
          hBlueGet k hk, hBlueGet _ hkp1]
    have hM_eq : Xi_tilde z₀ =
        (1 - α) • q64ToR3 (f6bMiterQ64.getD k (0, 0, 0)) +
          α • q64ToR3 (f6bMiterQ64.getD ((k + 1) % 112) (0, 0, 0)) := by
      dsimp only [Xi_tilde]
      rw [show z₀ = (k : ℝ) + α by dsimp [α]; ring,
          hEdge f6bMiterVerts hLenM k hk α hα_full,
          hMiterGet k hk, hMiterGet _ hkp1]
    obtain ⟨hInV, hInP⟩ := hSegInTri
      (frame6BlueQ256.getD k (0, 0, 0))
      (frame6BlueQ256.getD ((k + 1) % 112) (0, 0, 0))
      (f6bMiterQ64.getD k (0, 0, 0))
      (f6bMiterQ64.getD ((k + 1) % 112) (0, 0, 0))
      nlo nhi hn_bounds.2.1 α hα_n
    have hTV : mkTri vAt kind k =
        (lerpZ (vAt k) (vAt ((k + 1) % 112)) nlo,
         lerpZ (vAt k) (vAt ((k + 1) % 112)) nlo,
         lerpZ (vAt k) (vAt ((k + 1) % 112)) nhi) := by
      dsimp only [mkTri, nlo, nhi]
      rw [hkind_ne0]
      rfl
    have hTW : mkTri wAt kind k =
        (lerpZ (wAt k) (wAt ((k + 1) % 112)) nlo,
         lerpZ (wAt k) (wAt ((k + 1) % 112)) nlo,
         lerpZ (wAt k) (wAt ((k + 1) % 112)) nhi) := by
      dsimp only [mkTri, nlo, nhi]
      rw [hkind_ne0]
      rfl
    rw [hB_eq, hM_eq, hTV, hTW]
    exact ⟨hInV, hInP lam ⟨hlam_pos.le, hlam_hi⟩⟩

  have hMemEdg1 : ∀ (k : ℕ), k < 112 →
      ∀ z₀ ∈ Set.Icc ((k : ℝ) + 1 / 4096) ((k : ℝ) + 1 - 1 / 4096),
        InTri3 (B_tilde z₀) (mkTri vAt 1 k) ∧
        InPush3 (B_tilde z₀ + lam • Xi_tilde z₀) (mkTri vAt 1 k) (mkTri wAt 1 k) := by
    intro k hk z₀ ⟨hlo, hhi⟩
    refine hMemEdg 1 (Or.inl rfl) k hk z₀ ⟨?_, ?_⟩
    · change (k : ℝ) + ((1 : ℤ) : ℝ) / 4096 ≤ z₀; norm_num; exact hlo
    · change z₀ ≤ (k : ℝ) + ((4095 : ℤ) : ℝ) / 4096; norm_num; linarith
  have hMemEdg2 : ∀ (k : ℕ), k < 112 →
      ∀ z₀ ∈ Set.Icc ((k : ℝ) + 1 / 64) ((k : ℝ) + 1 - 1 / 4096),
        InTri3 (B_tilde z₀) (mkTri vAt 2 k) ∧
        InPush3 (B_tilde z₀ + lam • Xi_tilde z₀) (mkTri vAt 2 k) (mkTri wAt 2 k) := by
    intro k hk z₀ ⟨hlo, hhi⟩
    refine hMemEdg 2 (Or.inr (Or.inl rfl)) k hk z₀ ⟨?_, ?_⟩
    · change (k : ℝ) + ((64 : ℤ) : ℝ) / 4096 ≤ z₀; norm_num; linarith
    · change z₀ ≤ (k : ℝ) + ((4095 : ℤ) : ℝ) / 4096; norm_num; linarith
  have hMemEdg3 : ∀ (k : ℕ), k < 112 →
      ∀ z₀ ∈ Set.Icc ((k : ℝ) + 1 / 4096) ((k : ℝ) + 1 - 1 / 64),
        InTri3 (B_tilde z₀) (mkTri vAt 3 k) ∧
        InPush3 (B_tilde z₀ + lam • Xi_tilde z₀) (mkTri vAt 3 k) (mkTri wAt 3 k) := by
    intro k hk z₀ ⟨hlo, hhi⟩
    refine hMemEdg 3 (Or.inr (Or.inr rfl)) k hk z₀ ⟨?_, ?_⟩
    · change (k : ℝ) + ((1 : ℤ) : ℝ) / 4096 ≤ z₀; norm_num; exact hlo
    · change z₀ ≤ (k : ℝ) + ((4032 : ℤ) : ℝ) / 4096; norm_num; linarith

  
  have hFundDecomp : ∀ z : ℝ,
      ∃ (idx : ℕ) (z₀ : ℝ),
        idx < 112 ∧
        B_tilde z₀ = B_tilde z ∧
        Xi_tilde z₀ = Xi_tilde z ∧
        (z₀ ∈ Set.Icc ((idx : ℝ) - 1 / 4096) ((idx : ℝ) + 1 / 4096) ∨
         z₀ ∈ Set.Icc ((idx : ℝ) + 1 / 4096) ((idx : ℝ) + 1 - 1 / 4096)) := by
    intro z
    let m : ℤ := Int.floor ((z + 1 / 4096) / 112)
    let z₀ : ℝ := z - (m : ℝ) * 112
    have h112_pos : (0 : ℝ) < 112 := by norm_num
    have hm_le : (m : ℝ) * 112 ≤ z + 1 / 4096 :=
      (le_div_iff₀ h112_pos).mp (Int.floor_le ((z + 1 / 4096) / 112))
    have hm_lt : z + 1 / 4096 < ((m : ℝ) + 1) * 112 :=
      (div_lt_iff₀ h112_pos).mp (Int.lt_floor_add_one ((z + 1 / 4096) / 112))
    have hz₀_lo : 0 ≤ z₀ + 1 / 4096 := by dsimp [z₀]; linarith only [hm_le]
    have hz₀_hi : z₀ + 1 / 4096 < 112 := by dsimp [z₀]; linarith only [hm_lt]
    have hz_eq : z = z₀ + (m : ℝ) * 112 := by dsimp [z₀]; ring
    have hBz : B_tilde z₀ = B_tilde z := by
      dsimp only [B_tilde]
      conv_rhs => rw [hz_eq]
      exact (hPer frame6BlueVerts hLenB z₀ m).symm
    have hXiz : Xi_tilde z₀ = Xi_tilde z := by
      dsimp only [Xi_tilde]
      conv_rhs => rw [hz_eq]
      exact (hPer f6bMiterVerts hLenM z₀ m).symm
    let nz : ℤ := Int.floor (z₀ + 1 / 4096)
    have hnz_nn : 0 ≤ nz := Int.floor_nonneg.mpr hz₀_lo
    have hnz_lt : nz < 112 := Int.floor_lt.mpr (by norm_num; exact hz₀_hi)
    let idx : ℕ := nz.toNat
    have hidx_lt : idx < 112 := by dsimp [idx]; omega
    have hidx_z : (idx : ℤ) = nz := by dsimp [idx]; omega
    have hidx_r : (idx : ℝ) = (nz : ℝ) := by exact_mod_cast hidx_z
    have hfl_le : (idx : ℝ) ≤ z₀ + 1 / 4096 := by rw [hidx_r]; exact Int.floor_le _
    have hfl_lt : z₀ + 1 / 4096 < (idx : ℝ) + 1 := by rw [hidx_r]; exact Int.lt_floor_add_one _
    refine ⟨idx, z₀, hidx_lt, hBz, hXiz, ?_⟩
    rcases le_total z₀ ((idx : ℝ) + 1 / 4096) with hle | hge
    · left; exact ⟨by linarith only [hfl_le], hle⟩
    · right; exact ⟨hge, by linarith only [hfl_lt]⟩

  obtain ⟨i, x₀, hi, hBx₀, _, hx₀_cases⟩ := hFundDecomp x
  obtain ⟨j, y₀, hj, hBy₀, hXiy₀, hy₀_cases⟩ := hFundDecomp y
  have hcol₀ : B_tilde x₀ = B_tilde y₀ + lam • Xi_tilde y₀ := by
    rw [hBx₀, hBy₀, hXiy₀, heq_xy]

  
  have hNonInc : ∀ (i' j' : ℕ), i' < 112 → j' < 112 →
      (i' ≠ j' → sepBank (mkTri vAt 0 i') (mkTri vAt 0 j') (mkTri wAt 0 j') = true) ∧
      (j' ≠ i' → (j' + 1) % 112 ≠ i' →
        sepBank (mkTri vAt 0 i') (mkTri vAt 1 j') (mkTri wAt 1 j') = true) ∧
      (i' ≠ j' → (i' + 1) % 112 ≠ j' →
        sepBank (mkTri vAt 1 i') (mkTri vAt 0 j') (mkTri wAt 0 j') = true) ∧
      (i' ≠ j' → (i' + 1) % 112 ≠ j' → (j' + 1) % 112 ≠ i' →
        sepBank (mkTri vAt 1 i') (mkTri vAt 1 j') (mkTri wAt 1 j') = true) := by
    intro i' j' hi' hj'
    have hrow := List.all_eq_true.mp hSepNonInc i' (List.mem_range.mpr hi')
    have hcell := List.all_eq_true.mp hrow (entryFn j')
      (List.mem_map_of_mem (List.mem_range.mpr hj'))
    dsimp only [entryFn] at hcell
    simp (config := { zeta := false }) only [Bool.and_eq_true] at hcell
    rcases hcell with ⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hne
      have hcnd : (i' == j') = false := beq_false_of_ne hne
      rw [hcnd] at hc1; exact hc1
    · intro hne1 hne2
      have hcnd : (j' == i' || (j' + 1) % 112 == i') = false := by
        rw [beq_false_of_ne hne1, beq_false_of_ne hne2]; rfl
      rw [hcnd] at hc2; exact hc2
    · intro hne1 hne2
      have hcnd : (i' == j' || (i' + 1) % 112 == j') = false := by
        rw [beq_false_of_ne hne1, beq_false_of_ne hne2]; rfl
      rw [hcnd] at hc3; exact hc3
    · intro hne1 hne2 hne3
      have hcnd : (i' == j' || (i' + 1) % 112 == j' || (j' + 1) % 112 == i') = false := by
        rw [beq_false_of_ne hne1, beq_false_of_ne hne2, beq_false_of_ne hne3]; rfl
      rw [hcnd] at hc4; exact hc4

  have hTrimAt : ∀ (k : ℕ), k < 112 →
      let km1 := (k + 111) % 112
      sepBank (mkTri vAt 0 k) (mkTri vAt 2 k) (mkTri wAt 2 k) = true ∧
      sepBank (mkTri vAt 0 k) (mkTri vAt 3 km1) (mkTri wAt 3 km1) = true ∧
      sepBank (mkTri vAt 2 k) (mkTri vAt 0 k) (mkTri wAt 0 k) = true ∧
      sepBank (mkTri vAt 3 km1) (mkTri vAt 0 k) (mkTri wAt 0 k) = true ∧
      sepBank (mkTri vAt 3 km1) (mkTri vAt 1 k) (mkTri wAt 1 k) = true ∧
      sepBank (mkTri vAt 1 km1) (mkTri vAt 2 k) (mkTri wAt 2 k) = true ∧
      sepBank (mkTri vAt 1 k) (mkTri vAt 3 km1) (mkTri wAt 3 km1) = true ∧
      sepBank (mkTri vAt 2 k) (mkTri vAt 1 km1) (mkTri wAt 1 km1) = true := by
    intro k hk
    have h := List.all_eq_true.mp hSepTrim k (List.mem_range.mpr hk)
    dsimp only at h
    simp (config := { zeta := false }) only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨ht1, ht2⟩, ht3⟩, ht4⟩, ht5⟩, ht6⟩, ht7⟩, ht8⟩
    exact ⟨ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8⟩

  
  rcases hx₀_cases with hx_cor | hx_edg
  · rcases hy₀_cases with hy_cor | hy_edg
    · 
      by_cases hij : i = j
      · subst hij
        exact hNoSameWin i hi
          x₀ ⟨by linarith only [hx_cor.1], by linarith only [hx_cor.2]⟩
          y₀ ⟨by linarith only [hy_cor.1], by linarith only [hy_cor.2]⟩
          hcol₀
      · exact hSepSound _ _ _ ((hNonInc i j hi hj).1 hij) _ _
          (hMemCor i hi x₀ hx_cor).1 (hMemCor j hj y₀ hy_cor).2 hcol₀
    · 
      by_cases hji : j = i
      · subst hji
        rcases le_total y₀ ((j : ℝ) + 1 / 64) with hy_win | hy_trL
        · exact hNoSameWin j hj
            x₀ ⟨by linarith only [hx_cor.1], by linarith only [hx_cor.2]⟩
            y₀ ⟨by linarith only [hy_edg.1], hy_win⟩
            hcol₀
        · exact hSepSound _ _ _ (hTrimAt j hj).1 _ _
            (hMemCor j hj x₀ hx_cor).1
            (hMemEdg2 j hj y₀ ⟨hy_trL, hy_edg.2⟩).2 hcol₀
      · by_cases hjp1 : (j + 1) % 112 = i
        · rcases le_total ((j : ℝ) + 1 - 1 / 64) y₀ with hy_win | hy_trR
          · obtain ⟨y', hy'_mem, hBy', hXiy'⟩ :=
              hShiftR j i hj hi hjp1 y₀ ⟨hy_win, hy_edg.2⟩
            exact hNoSameWin i hi
              x₀ ⟨by linarith only [hx_cor.1], by linarith only [hx_cor.2]⟩
              y' hy'_mem (by rw [hBy', hXiy']; exact hcol₀)
          · have hj_eq : j = (i + 111) % 112 := by omega
            have hsep : sepBank (mkTri vAt 0 i) (mkTri vAt 3 j) (mkTri wAt 3 j) = true := by
              rw [hj_eq]; exact (hTrimAt i hi).2.1
            exact hSepSound _ _ _ hsep _ _
              (hMemCor i hi x₀ hx_cor).1
              (hMemEdg3 j hj y₀ ⟨hy_edg.1, hy_trR⟩).2 hcol₀
        · exact hSepSound _ _ _ ((hNonInc i j hi hj).2.1 hji hjp1) _ _
            (hMemCor i hi x₀ hx_cor).1
            (hMemEdg1 j hj y₀ hy_edg).2 hcol₀
  · rcases hy₀_cases with hy_cor | hy_edg
    · 
      by_cases hij : i = j
      · subst hij
        rcases le_total x₀ ((i : ℝ) + 1 / 64) with hx_win | hx_trL
        · exact hNoSameWin i hi
            x₀ ⟨by linarith only [hx_edg.1], hx_win⟩
            y₀ ⟨by linarith only [hy_cor.1], by linarith only [hy_cor.2]⟩
            hcol₀
        · exact hSepSound _ _ _ (hTrimAt i hi).2.2.1 _ _
            (hMemEdg2 i hi x₀ ⟨hx_trL, hx_edg.2⟩).1
            (hMemCor i hi y₀ hy_cor).2 hcol₀
      · by_cases hip1 : (i + 1) % 112 = j
        · rcases le_total ((i : ℝ) + 1 - 1 / 64) x₀ with hx_win | hx_trR
          · obtain ⟨x', hx'_mem, hBx', _⟩ :=
              hShiftR i j hi hj hip1 x₀ ⟨hx_win, hx_edg.2⟩
            exact hNoSameWin j hj
              x' hx'_mem
              y₀ ⟨by linarith only [hy_cor.1], by linarith only [hy_cor.2]⟩
              (by rw [hBx']; exact hcol₀)
          · have hi_eq : i = (j + 111) % 112 := by omega
            have hsep : sepBank (mkTri vAt 3 i) (mkTri vAt 0 j) (mkTri wAt 0 j) = true := by
              rw [hi_eq]; exact (hTrimAt j hj).2.2.2.1
            exact hSepSound _ _ _ hsep _ _
              (hMemEdg3 i hi x₀ ⟨hx_edg.1, hx_trR⟩).1
              (hMemCor j hj y₀ hy_cor).2 hcol₀
        · exact hSepSound _ _ _ ((hNonInc i j hi hj).2.2.1 hij hip1) _ _
            (hMemEdg1 i hi x₀ hx_edg).1
            (hMemCor j hj y₀ hy_cor).2 hcol₀
    · 
      by_cases hij : i = j
      · subst hij
        exact hNoSameEdge i hi x₀ hx_edg y₀ hy_edg hcol₀
      · by_cases hip1 : (i + 1) % 112 = j
        · have hi_eq : i = (j + 111) % 112 := by omega
          rcases le_total x₀ ((i : ℝ) + 1 - 1 / 64) with hx_trR | hx_win
          · have hsep : sepBank (mkTri vAt 3 i) (mkTri vAt 1 j) (mkTri wAt 1 j) = true := by
              rw [hi_eq]; exact (hTrimAt j hj).2.2.2.2.1
            exact hSepSound _ _ _ hsep _ _
              (hMemEdg3 i hi x₀ ⟨hx_edg.1, hx_trR⟩).1
              (hMemEdg1 j hj y₀ hy_edg).2 hcol₀
          · rcases le_total ((j : ℝ) + 1 / 64) y₀ with hy_trL | hy_win
            · have hsep : sepBank (mkTri vAt 1 i) (mkTri vAt 2 j) (mkTri wAt 2 j) = true := by
                rw [hi_eq]; exact (hTrimAt j hj).2.2.2.2.2.1
              exact hSepSound _ _ _ hsep _ _
                (hMemEdg1 i hi x₀ hx_edg).1
                (hMemEdg2 j hj y₀ ⟨hy_trL, hy_edg.2⟩).2 hcol₀
            · obtain ⟨x', hx'_mem, hBx', _⟩ :=
                hShiftR i j hi hj hip1 x₀ ⟨hx_win, hx_edg.2⟩
              exact hNoSameWin j hj
                x' hx'_mem
                y₀ ⟨by linarith only [hy_edg.1], hy_win⟩
                (by rw [hBx']; exact hcol₀)
        · by_cases hjp1 : (j + 1) % 112 = i
          · have hj_eq : j = (i + 111) % 112 := by omega
            rcases le_total y₀ ((j : ℝ) + 1 - 1 / 64) with hy_trR | hy_win
            · have hsep : sepBank (mkTri vAt 1 i) (mkTri vAt 3 j) (mkTri wAt 3 j) = true := by
                rw [hj_eq]; exact (hTrimAt i hi).2.2.2.2.2.2.1
              exact hSepSound _ _ _ hsep _ _
                (hMemEdg1 i hi x₀ hx_edg).1
                (hMemEdg3 j hj y₀ ⟨hy_edg.1, hy_trR⟩).2 hcol₀
            · rcases le_total ((i : ℝ) + 1 / 64) x₀ with hx_trL | hx_win
              · have hsep : sepBank (mkTri vAt 2 i) (mkTri vAt 1 j) (mkTri wAt 1 j) = true := by
                  rw [hj_eq]; exact (hTrimAt i hi).2.2.2.2.2.2.2
                exact hSepSound _ _ _ hsep _ _
                  (hMemEdg2 i hi x₀ ⟨hx_trL, hx_edg.2⟩).1
                  (hMemEdg1 j hj y₀ hy_edg).2 hcol₀
              · obtain ⟨y', hy'_mem, hBy', hXiy'⟩ :=
                  hShiftR j i hj hi hjp1 y₀ ⟨hy_win, hy_edg.2⟩
                exact hNoSameWin i hi
                  x₀ ⟨by linarith only [hx_edg.1], hx_win⟩
                  y' hy'_mem (by rw [hBy', hXiy']; exact hcol₀)
          · exact hSepSound _ _ _ ((hNonInc i j hi hj).2.2.2 hij hip1 hjp1) _ _
              (hMemEdg1 i hi x₀ hx_edg).1
              (hMemEdg1 j hj y₀ hy_edg).2 hcol₀


theorem f6b_miter_polygonal_crossings_cert : ∃ crs : List (ℕ × ℕ × ℤ),
      f6bPolygonalCrossSpec frame6BlueVerts f6bPushVerts (1 / 4096 : ℝ) crs ∧
      (crs.map (fun c => c.2.2)).sum = 0 :=
by
  
  
  
  have hb6Lt : ∀ a b : ℤ, b6LtZ a b = true ↔ a < b := by
    intro a b
    unfold b6LtZ
    cases h : b - a with
    | ofNat k =>
      cases k with
      | zero =>
        simp only [Bool.false_eq_true, false_iff]
        have hz : b - a = 0 := h
        omega
      | succ n =>
        simp only [true_iff]
        have hp : b - a = ((n + 1 : ℕ) : ℤ) := h
        omega
    | negSucc k =>
      simp only [Bool.false_eq_true, false_iff]
      have hn : b - a < 0 := by
        rw [h]
        exact Int.negSucc_lt_zero k
      omega
  have hb6MaxL : ∀ a b : ℤ, a ≤ b6MaxZ a b := by
    intro a b; unfold b6MaxZ; split_ifs with h
    · exact ((hb6Lt a b).mp h).le
    · exact le_rfl
  have hb6MaxR : ∀ a b : ℤ, b ≤ b6MaxZ a b := by
    intro a b; unfold b6MaxZ; split_ifs with h
    · exact le_rfl
    · have hge := mt (hb6Lt a b).mpr h; omega
  have hb6MinL : ∀ a b : ℤ, b6MinZ a b ≤ a := by
    intro a b; unfold b6MinZ; split_ifs with h
    · exact le_rfl
    · have hge := mt (hb6Lt a b).mpr h; omega
  have hb6MinR : ∀ a b : ℤ, b6MinZ a b ≤ b := by
    intro a b; unfold b6MinZ; split_ifs with h
    · exact ((hb6Lt a b).mp h).le
    · exact le_rfl

  
  
  
  let q19ToR3 : (ℤ × ℤ × ℤ) → R3 := fun q =>
    BraidClosure.mkR3 ((q.1 : ℝ) / 524288) ((q.2.1 : ℝ) / 524288) ((q.2.2 : ℝ) / 524288)
  have hq19_0 : ∀ q : ℤ × ℤ × ℤ, q19ToR3 q 0 = (q.1 : ℝ) / 524288 := fun _ => rfl
  have hq19_1 : ∀ q : ℤ × ℤ × ℤ, q19ToR3 q 1 = (q.2.1 : ℝ) / 524288 := fun _ => rfl
  have hq19_2 : ∀ q : ℤ × ℤ × ℤ, q19ToR3 q 2 = (q.2.2 : ℝ) / 524288 := fun _ => rfl
  have hq256_0 : ∀ q : ℤ × ℤ × ℤ, q256ToR3 q 0 = (q.1 : ℝ) / 256 := fun _ => rfl
  have hq256_1 : ∀ q : ℤ × ℤ × ℤ, q256ToR3 q 1 = (q.2.1 : ℝ) / 256 := fun _ => rfl
  have hq256_2 : ∀ q : ℤ × ℤ × ℤ, q256ToR3 q 2 = (q.2.2 : ℝ) / 256 := fun _ => rfl
  have hq64_0 : ∀ q : ℤ × ℤ × ℤ, q64ToR3 q 0 = (q.1 : ℝ) / 64 := fun _ => rfl
  have hq64_1 : ∀ q : ℤ × ℤ × ℤ, q64ToR3 q 1 = (q.2.1 : ℝ) / 64 := fun _ => rfl
  have hq64_2 : ∀ q : ℤ × ℤ × ℤ, q64ToR3 q 2 = (q.2.2 : ℝ) / 64 := fun _ => rfl

  let q31ToR2 : ℤ × ℤ → ℝ × ℝ := fun p =>
    ((p.1 : ℝ) / 2147483648, (p.2 : ℝ) / 2147483648)
  let hull2D : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) → Set (ℝ × ℝ) := fun t =>
    convexHull ℝ ({q31ToR2 t.1, q31ToR2 t.2.1, q31ToR2 t.2.2} : Set (ℝ × ℝ))
  let corner2Z : (ℕ → ℤ × ℤ × ℤ) → ℕ → (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) :=
    fun gf k =>
      let qk := gf k
      let qp := gf ((k + 111) % 112)
      let qn := gf ((k + 1) % 112)
      ((4095 * qk.1 + qp.1, 4095 * qk.2.1 + qp.2.1),
       (4096 * qk.1, 4096 * qk.2.1),
       (4095 * qk.1 + qn.1, 4095 * qk.2.1 + qn.2.1))
  let trunc2Z : (ℕ → ℤ × ℤ × ℤ) → ℕ → (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) :=
    fun gf k =>
      let qk := gf k
      let qn := gf ((k + 1) % 112)
      let p := (4095 * qk.1 + qn.1, 4095 * qk.2.1 + qn.2.1)
      let q := (qk.1 + 4095 * qn.1, qk.2.1 + 4095 * qn.2.1)
      (p, p, q)

  have hHullIncl : ∀ (V : List R3) (gf : ℕ → ℤ × ℤ × ℤ),
      V.length = 112 →
      (∀ (m : ℕ) (hm : m < V.length), V[m]'hm = q19ToR3 (gf m)) →
      ∀ k : Fin V.length,
        projXY '' cornerTri V (1 / 4096 : ℝ) k ⊆ hull2D (corner2Z gf k.val) ∧
        projXY '' truncSeg V (1 / 4096 : ℝ) k ⊆ hull2D (trunc2Z gf k.val) := by
    intro V gf hVn hVget k
    have hVne : V.length ≠ 0 := by rw [hVn]; decide
    let m : ℕ := k.val
    have hm_lt : m < 112 := by rw [← hVn]; exact k.isLt
    have h112_pos : (0 : ℝ) < (112 : ℝ) := by norm_num
    have hPlMinus : projXY (plCurve V ((m : ℝ) - 1 / 4096)) =
        q31ToR2 (corner2Z gf m).1 := by
      unfold plCurve
      split_ifs with h0
      · exact False.elim (hVne h0)
      · dsimp only []
        rw [hVget, hVget, hVn]
        by_cases hm0 : m = 0
        · rw [hm0, Nat.cast_zero]
          have hfl_div : Int.floor (((0 : ℝ) - 1 / 4096) / ((112 : ℕ) : ℝ)) = -1 := by
            rw [Int.floor_eq_iff]
            push_cast
            constructor
            · rw [le_div_iff₀ h112_pos]; norm_num
            · rw [div_lt_iff₀ h112_pos]; norm_num
          rw [hfl_div]
          set s0 : ℝ := (0 : ℝ) - 1 / 4096 - ((112 : ℕ) : ℝ) * ((-1 : ℤ) : ℝ)
          have hs0_eq : s0 = (111 : ℝ) + 4095 / 4096 := by
            dsimp [s0]; push_cast; ring
          have hfl_s0 : Int.floor s0 = (111 : ℤ) := by
            rw [hs0_eq, Int.floor_eq_iff]; push_cast; constructor <;> norm_num
          have hk0 : (Int.floor s0).toNat = 111 := by
            rw [hfl_s0]; rfl
          have hα0 : s0 - ((Int.floor s0).toNat : ℝ) = 4095 / 4096 := by
            rw [hk0, hs0_eq]; push_cast; ring
          have hmod1 : 111 % 112 = (0 + 111) % 112 := rfl
          have hmod2 : (111 + 1) % 112 = 0 := rfl
          rw [hα0]
          simp only [hk0, hmod1, hmod2]
          dsimp only [projXY, q31ToR2, corner2Z]
          ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq19_0, hq19_1,
            Int.cast_add, Int.cast_mul, Int.cast_ofNat] <;> ring
        · have hm_ge1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
          have hfl_div : Int.floor (((m : ℝ) - 1 / 4096) / ((112 : ℕ) : ℝ)) = 0 := by
            rw [Int.floor_eq_iff]
            push_cast
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
            have hmn : (m : ℝ) < (112 : ℝ) := by exact_mod_cast hm_lt
            constructor
            · rw [le_div_iff₀ h112_pos]; linarith
            · rw [div_lt_iff₀ h112_pos]; linarith
          rw [hfl_div]
          set s0 : ℝ := (m : ℝ) - 1 / 4096 - ((112 : ℕ) : ℝ) * ((0 : ℤ) : ℝ)
          have hs0_eq : s0 = ((m - 1 : ℕ) : ℝ) + 4095 / 4096 := by
            dsimp [s0]
            have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
              rw [Nat.cast_sub hm_ge1, Nat.cast_one]
            rw [hm1]; push_cast; ring
          have hfl_s0 : Int.floor s0 = ((m - 1 : ℕ) : ℤ) := by
            rw [hs0_eq, Int.floor_eq_iff]; push_cast; constructor <;> linarith
          have hk0 : (Int.floor s0).toNat = m - 1 := by
            rw [hfl_s0, Int.toNat_natCast]
          have hα0 : s0 - ((Int.floor s0).toNat : ℝ) = 4095 / 4096 := by
            rw [hk0, hs0_eq]; ring
          have hmod1 : (m - 1) % 112 = (m + 111) % 112 := by
            have h1 : m + 111 = (m - 1) + 112 := by omega
            rw [h1, Nat.add_mod_right]
          have hmod2 : (m - 1 + 1) % 112 = m := by
            rw [Nat.sub_add_cancel hm_ge1, Nat.mod_eq_of_lt hm_lt]
          rw [hα0]
          simp only [hk0, hmod1, hmod2]
          dsimp only [projXY, q31ToR2, corner2Z]
          ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq19_0, hq19_1,
            Int.cast_add, Int.cast_mul, Int.cast_ofNat] <;> ring
    have hPlPlus : ∀ (δ : ℝ), 0 < δ → δ < 1 →
        plCurve V ((m : ℝ) + δ) =
          (1 - δ) • q19ToR3 (gf m) +
          δ • q19ToR3 (gf ((m + 1) % 112)) := by
      intro δ hδ0 hδ1
      unfold plCurve
      split_ifs with h0
      · exact False.elim (hVne h0)
      · dsimp only []
        rw [hVget, hVget, hVn]
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hm_le : (m : ℝ) + 1 ≤ (112 : ℝ) := by exact_mod_cast hm_lt
        have hfl_div : Int.floor (((m : ℝ) + δ) / ((112 : ℕ) : ℝ)) = 0 := by
          rw [Int.floor_eq_iff]; push_cast; constructor
          · rw [le_div_iff₀ h112_pos]; linarith
          · rw [div_lt_iff₀ h112_pos]; linarith
        rw [hfl_div]
        set s0 : ℝ := (m : ℝ) + δ - ((112 : ℕ) : ℝ) * ((0 : ℤ) : ℝ)
        have hs0_eq : s0 = (m : ℝ) + δ := by dsimp [s0]; push_cast; ring
        have hfl_s0 : Int.floor s0 = (m : ℤ) := by
          rw [hs0_eq, Int.floor_eq_iff]; push_cast; constructor <;> linarith
        have hk0 : (Int.floor s0).toNat = m := by rw [hfl_s0, Int.toNat_natCast]
        have hα0 : s0 - ((Int.floor s0).toNat : ℝ) = δ := by rw [hk0, hs0_eq]; ring
        rw [hα0]
        simp only [hk0, Nat.mod_eq_of_lt hm_lt]
    have hPlEps : projXY (plCurve V ((m : ℝ) + 1 / 4096)) =
        q31ToR2 (corner2Z gf m).2.2 := by
      rw [hPlPlus (1 / 4096) (by norm_num) (by norm_num)]
      dsimp only [projXY, q31ToR2, corner2Z]
      ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq19_0, hq19_1,
        Int.cast_add, Int.cast_mul, Int.cast_ofNat] <;> ring
    have hPlOneSubEps : projXY (plCurve V ((m : ℝ) + 1 - 1 / 4096)) =
        q31ToR2 (trunc2Z gf m).2.2 := by
      have heq_t : (m : ℝ) + 1 - 1 / 4096 = (m : ℝ) + 4095 / 4096 := by ring
      rw [heq_t, hPlPlus (4095 / 4096) (by norm_num) (by norm_num)]
      dsimp only [projXY, q31ToR2, trunc2Z]
      ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq19_0, hq19_1,
        Int.cast_add, Int.cast_mul, Int.cast_ofNat] <;> ring
    have hVertMid : projXY (V[m]'k.isLt) = q31ToR2 (corner2Z gf m).2.1 := by
      rw [hVget m k.isLt]
      dsimp only [projXY, q31ToR2, corner2Z]
      ext <;> simp only [hq19_0, hq19_1, Int.cast_mul, Int.cast_ofNat] <;> ring
    have hConvPre : ∀ t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ),
        Convex ℝ (projXY ⁻¹' hull2D t) := by
      intro t
      rw [convex_iff_forall_pos]
      intro x hx y hy a b ha hb hab
      have hlin : projXY (a • x + b • y) = a • projXY x + b • projXY y := rfl
      change projXY (a • x + b • y) ∈ hull2D t
      rw [hlin]
      exact convex_convexHull ℝ _ hx hy ha.le hb.le hab
    constructor
    · rw [Set.image_subset_iff]
      unfold cornerTri
      refine convexHull_min ?_ (hConvPre (corner2Z gf m))
      intro p hp
      change projXY p ∈ hull2D (corner2Z gf m)
      rcases hp with rfl | rfl | rfl
      · rw [hPlMinus]
        exact subset_convexHull ℝ _ (Set.mem_insert _ _)
      · rw [hVertMid]
        exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · rw [hPlEps]
        exact subset_convexHull ℝ _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · rw [Set.image_subset_iff]
      unfold truncSeg
      rw [← convexHull_pair]
      refine convexHull_min ?_ (hConvPre (trunc2Z gf m))
      intro p hp
      change projXY p ∈ hull2D (trunc2Z gf m)
      rcases hp with rfl | rfl
      · have hEqStart : (corner2Z gf m).2.2 = (trunc2Z gf m).1 := rfl
        rw [hPlEps, hEqStart]
        exact subset_convexHull ℝ _ (Set.mem_insert _ _)
      · rw [hPlOneSubEps]
        exact subset_convexHull ℝ _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

  
  
  
  let dot2Z : (ℤ × ℤ) → (ℤ × ℤ) → ℤ := fun a p => a.1 * p.1 + a.2 * p.2
  let sepAxis2Z : (ℤ × ℤ) → ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) →
      ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) → Bool := fun a t₁ t₂ =>
    let d11 := dot2Z a t₁.1
    let d12 := dot2Z a t₁.2.1
    let d13 := dot2Z a t₁.2.2
    let d21 := dot2Z a t₂.1
    let d22 := dot2Z a t₂.2.1
    let d23 := dot2Z a t₂.2.2
    b6LtZ (b6MaxZ d11 (b6MaxZ d12 d13)) (b6MinZ d21 (b6MinZ d22 d23)) ||
    b6LtZ (b6MaxZ d21 (b6MaxZ d22 d23)) (b6MinZ d11 (b6MinZ d12 d13))
  let mkBox : ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) →
      (((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) × ℤ × ℤ × ℤ × ℤ) := fun t =>
    (t,
     b6MinZ t.1.1 (b6MinZ t.2.1.1 t.2.2.1),
     b6MaxZ t.1.1 (b6MaxZ t.2.1.1 t.2.2.1),
     b6MinZ t.1.2 (b6MinZ t.2.1.2 t.2.2.2),
     b6MaxZ t.1.2 (b6MaxZ t.2.1.2 t.2.2.2))
  let sepBox2Z : (((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) × ℤ × ℤ × ℤ × ℤ) →
      (((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) × ℤ × ℤ × ℤ × ℤ) → Bool := fun b₁ b₂ =>
    match b₁, b₂ with
    | (t₁, xlo₁, xhi₁, ylo₁, yhi₁), (t₂, xlo₂, xhi₂, ylo₂, yhi₂) =>
        b6LtZ xhi₁ xlo₂ ||
        b6LtZ xhi₂ xlo₁ ||
        b6LtZ yhi₁ ylo₂ ||
        b6LtZ yhi₂ ylo₁ ||
        sepAxis2Z (-(t₁.2.1.2 - t₁.1.2), t₁.2.1.1 - t₁.1.1) t₁ t₂ ||
        sepAxis2Z (-(t₁.2.2.2 - t₁.2.1.2), t₁.2.2.1 - t₁.2.1.1) t₁ t₂ ||
        sepAxis2Z (-(t₁.1.2 - t₁.2.2.2), t₁.1.1 - t₁.2.2.1) t₁ t₂ ||
        sepAxis2Z (-(t₂.2.1.2 - t₂.1.2), t₂.2.1.1 - t₂.1.1) t₁ t₂ ||
        sepAxis2Z (-(t₂.2.2.2 - t₂.2.1.2), t₂.2.2.1 - t₂.2.1.1) t₁ t₂ ||
        sepAxis2Z (-(t₂.1.2 - t₂.2.2.2), t₂.1.1 - t₂.2.2.1) t₁ t₂

  have hBoxSound : ∀ t₁ t₂ : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ),
      sepBox2Z (mkBox t₁) (mkBox t₂) = true → Disjoint (hull2D t₁) (hull2D t₂) := by
    have hDir : ∀ (a : ℤ × ℤ) (u₁ u₂ : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)),
        b6MaxZ (dot2Z a u₁.1) (b6MaxZ (dot2Z a u₁.2.1) (dot2Z a u₁.2.2)) <
        b6MinZ (dot2Z a u₂.1) (b6MinZ (dot2Z a u₂.2.1) (dot2Z a u₂.2.2)) →
        Disjoint (hull2D u₁) (hull2D u₂) := by
      intro a u₁ u₂ hlt
      let M : ℤ := b6MaxZ (dot2Z a u₁.1) (b6MaxZ (dot2Z a u₁.2.1) (dot2Z a u₁.2.2))
      let m : ℤ := b6MinZ (dot2Z a u₂.1) (b6MinZ (dot2Z a u₂.2.1) (dot2Z a u₂.2.2))
      have hltR : (M : ℝ) < (m : ℝ) := by exact_mod_cast hlt
      let H_lo : Set (ℝ × ℝ) := {w | (a.1 : ℝ) * w.1 + (a.2 : ℝ) * w.2 ≤ (M : ℝ) / 2147483648}
      let H_hi : Set (ℝ × ℝ) := {w | (m : ℝ) / 2147483648 ≤ (a.1 : ℝ) * w.1 + (a.2 : ℝ) * w.2}
      have hConvLo : Convex ℝ H_lo := by
        rw [convex_iff_forall_pos]
        intro x hx y hy w₁ w₂ hw₁ hw₂ hsum
        change (a.1 : ℝ) * (w₁ * x.1 + w₂ * y.1) + (a.2 : ℝ) * (w₁ * x.2 + w₂ * y.2) ≤ _
        have hx' : (a.1 : ℝ) * x.1 + (a.2 : ℝ) * x.2 ≤ (M : ℝ) / 2147483648 := hx
        have hy' : (a.1 : ℝ) * y.1 + (a.2 : ℝ) * y.2 ≤ (M : ℝ) / 2147483648 := hy
        have hlin : (a.1 : ℝ) * (w₁ * x.1 + w₂ * y.1) + (a.2 : ℝ) * (w₁ * x.2 + w₂ * y.2) =
            w₁ * ((a.1 : ℝ) * x.1 + (a.2 : ℝ) * x.2) +
            w₂ * ((a.1 : ℝ) * y.1 + (a.2 : ℝ) * y.2) := by ring
        rw [hlin]
        have h1 := mul_le_mul_of_nonneg_left hx' hw₁.le
        have h2 := mul_le_mul_of_nonneg_left hy' hw₂.le
        have h3 : w₁ * ((M : ℝ) / 2147483648) + w₂ * ((M : ℝ) / 2147483648) =
            (M : ℝ) / 2147483648 := by
          calc w₁ * ((M : ℝ) / 2147483648) + w₂ * ((M : ℝ) / 2147483648)
              = (w₁ + w₂) * ((M : ℝ) / 2147483648) := by ring
            _ = (M : ℝ) / 2147483648 := by rw [hsum, one_mul]
        linarith only [h1, h2, h3]
      have hConvHi : Convex ℝ H_hi := by
        rw [convex_iff_forall_pos]
        intro x hx y hy w₁ w₂ hw₁ hw₂ hsum
        change _ ≤ (a.1 : ℝ) * (w₁ * x.1 + w₂ * y.1) + (a.2 : ℝ) * (w₁ * x.2 + w₂ * y.2)
        have hx' : (m : ℝ) / 2147483648 ≤ (a.1 : ℝ) * x.1 + (a.2 : ℝ) * x.2 := hx
        have hy' : (m : ℝ) / 2147483648 ≤ (a.1 : ℝ) * y.1 + (a.2 : ℝ) * y.2 := hy
        have hlin : (a.1 : ℝ) * (w₁ * x.1 + w₂ * y.1) + (a.2 : ℝ) * (w₁ * x.2 + w₂ * y.2) =
            w₁ * ((a.1 : ℝ) * x.1 + (a.2 : ℝ) * x.2) +
            w₂ * ((a.1 : ℝ) * y.1 + (a.2 : ℝ) * y.2) := by ring
        rw [hlin]
        have h1 := mul_le_mul_of_nonneg_left hx' hw₁.le
        have h2 := mul_le_mul_of_nonneg_left hy' hw₂.le
        have h3 : w₁ * ((m : ℝ) / 2147483648) + w₂ * ((m : ℝ) / 2147483648) =
            (m : ℝ) / 2147483648 := by
          calc w₁ * ((m : ℝ) / 2147483648) + w₂ * ((m : ℝ) / 2147483648)
              = (w₁ + w₂) * ((m : ℝ) / 2147483648) := by ring
            _ = (m : ℝ) / 2147483648 := by rw [hsum, one_mul]
        linarith only [h1, h2, h3]
      have hSubLo : hull2D u₁ ⊆ H_lo := by
        refine convexHull_min ?_ hConvLo
        intro w hw
        rcases hw with rfl | rfl | rfl
        · have h1 : dot2Z a u₁.1 ≤ M := hb6MaxL _ _
          have h1R : ((dot2Z a u₁.1 : ℤ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1
          dsimp [H_lo, q31ToR2, dot2Z] at h1R ⊢
          push_cast at h1R
          linarith only [h1R]
        · have h1 : dot2Z a u₁.2.1 ≤ M := le_trans (hb6MaxL _ _) (hb6MaxR _ _)
          have h1R : ((dot2Z a u₁.2.1 : ℤ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1
          dsimp [H_lo, q31ToR2, dot2Z] at h1R ⊢
          push_cast at h1R
          linarith only [h1R]
        · have h1 : dot2Z a u₁.2.2 ≤ M := le_trans (hb6MaxR _ _) (hb6MaxR _ _)
          have h1R : ((dot2Z a u₁.2.2 : ℤ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1
          dsimp [H_lo, q31ToR2, dot2Z] at h1R ⊢
          push_cast at h1R
          linarith only [h1R]
      have hSubHi : hull2D u₂ ⊆ H_hi := by
        refine convexHull_min ?_ hConvHi
        intro w hw
        rcases hw with rfl | rfl | rfl
        · have h1 : m ≤ dot2Z a u₂.1 := hb6MinL _ _
          have h1R : (m : ℝ) ≤ ((dot2Z a u₂.1 : ℤ) : ℝ) := by exact_mod_cast h1
          dsimp [H_hi, q31ToR2, dot2Z] at h1R ⊢
          push_cast at h1R
          linarith only [h1R]
        · have h1 : m ≤ dot2Z a u₂.2.1 := le_trans (hb6MinR _ _) (hb6MinL _ _)
          have h1R : (m : ℝ) ≤ ((dot2Z a u₂.2.1 : ℤ) : ℝ) := by exact_mod_cast h1
          dsimp [H_hi, q31ToR2, dot2Z] at h1R ⊢
          push_cast at h1R
          linarith only [h1R]
        · have h1 : m ≤ dot2Z a u₂.2.2 := le_trans (hb6MinR _ _) (hb6MinR _ _)
          have h1R : (m : ℝ) ≤ ((dot2Z a u₂.2.2 : ℤ) : ℝ) := by exact_mod_cast h1
          dsimp [H_hi, q31ToR2, dot2Z] at h1R ⊢
          push_cast at h1R
          linarith only [h1R]
      refine Disjoint.mono hSubLo hSubHi (Set.disjoint_left.mpr ?_)
      intro w hw1 hw2
      have h1 : (a.1 : ℝ) * w.1 + (a.2 : ℝ) * w.2 ≤ (M : ℝ) / 2147483648 := hw1
      have h2 : (m : ℝ) / 2147483648 ≤ (a.1 : ℝ) * w.1 + (a.2 : ℝ) * w.2 := hw2
      linarith only [h1, h2, hltR]
    have hAxisSound : ∀ (a : ℤ × ℤ) (u₁ u₂ : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)),
        sepAxis2Z a u₁ u₂ = true → Disjoint (hull2D u₁) (hull2D u₂) := by
      intro a u₁ u₂ ha
      dsimp only [sepAxis2Z] at ha
      rw [Bool.or_eq_true, hb6Lt, hb6Lt] at ha
      rcases ha with h12 | h21
      · exact hDir a u₁ u₂ h12
      · exact (hDir a u₂ u₁ h21).symm
    have hDotX : ∀ p : ℤ × ℤ, dot2Z (1, 0) p = p.1 := by
      intro p; dsimp [dot2Z]; omega
    have hDotY : ∀ p : ℤ × ℤ, dot2Z (0, 1) p = p.2 := by
      intro p; dsimp [dot2Z]; omega
    intro t₁ t₂ hsep
    dsimp only [sepBox2Z, mkBox] at hsep
    simp only [Bool.or_eq_true] at hsep
    rcases hsep with ((((((((hx12 | hx21) | hy12) | hy21) | he1) | he2) | he3) | he4) | he5) | he6
    · have hlt := (hb6Lt _ _).mp hx12
      simp only [← hDotX] at hlt
      exact hDir (1, 0) t₁ t₂ hlt
    · have hlt := (hb6Lt _ _).mp hx21
      simp only [← hDotX] at hlt
      exact (hDir (1, 0) t₂ t₁ hlt).symm
    · have hlt := (hb6Lt _ _).mp hy12
      simp only [← hDotY] at hlt
      exact hDir (0, 1) t₁ t₂ hlt
    · have hlt := (hb6Lt _ _).mp hy21
      simp only [← hDotY] at hlt
      exact (hDir (0, 1) t₂ t₁ hlt).symm
    · exact hAxisSound _ t₁ t₂ he1
    · exact hAxisSound _ t₁ t₂ he2
    · exact hAxisSound _ t₁ t₂ he3
    · exact hAxisSound _ t₁ t₂ he4
    · exact hAxisSound _ t₁ t₂ he5
    · exact hAxisSound _ t₁ t₂ he6

  
  
  
  let checkCross4Z : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℤ → Bool :=
    fun p1z p2z q1z q2z sgn =>
      let dx1 := p2z.1 - p1z.1
      let dy1 := p2z.2.1 - p1z.2.1
      let dz1 := p2z.2.2 - p1z.2.2
      let dx2 := q2z.1 - q1z.1
      let dy2 := q2z.2.1 - q1z.2.1
      let dz2 := q2z.2.2 - q1z.2.2
      let detZ := dx1 * dy2 - dy1 * dx2
      let rx := q1z.1 - p1z.1
      let ry := q1z.2.1 - p1z.2.1
      let numA := rx * dy2 - ry * dx2
      let numB := rx * dy1 - ry * dx1
      let s_det := if b6LtZ 0 detZ then detZ else -detZ
      let s_A := if b6LtZ 0 detZ then numA else -numA
      let s_B := if b6LtZ 0 detZ then numB else -numB
      b6LtZ 0 s_det &&
      b6LtZ (2 * s_det) (4096 * s_A) &&
      b6LtZ (4096 * s_A) (4094 * s_det) &&
      b6LtZ (2 * s_det) (4096 * s_B) &&
      b6LtZ (4096 * s_B) (4094 * s_det) &&
      b6LtZ 0 (sgn * (detZ * (p1z.2.2 - q1z.2.2) + numA * dz1 - numB * dz2))

  have hCramerSound : ∀ (p1z p2z q1z q2z : ℤ × ℤ × ℤ) (sgn : ℤ),
      checkCross4Z p1z p2z q1z q2z sgn = true →
      let p₁ := q19ToR3 p1z
      let p₂ := q19ToR3 p2z
      let q₁ := q19ToR3 q1z
      let q₂ := q19ToR3 q2z
      let d₁ := p₂ - p₁
      let d₂ := q₂ - q₁
      let det := d₁ 0 * d₂ 1 - d₁ 1 * d₂ 0
      ∃ α₀ β₀ : ℝ,
        2 * (1 / 4096 : ℝ) < α₀ ∧ α₀ < 1 - 2 * (1 / 4096 : ℝ) ∧
        2 * (1 / 4096 : ℝ) < β₀ ∧ β₀ < 1 - 2 * (1 / 4096 : ℝ) ∧
        projXY (p₁ + α₀ • d₁) = projXY (q₁ + β₀ • d₂) ∧
        det ≠ 0 ∧
        0 < (sgn : ℝ) * det * ((p₁ 2 + α₀ * d₁ 2) - (q₁ 2 + β₀ * d₂ 2)) := by
    intro p1z p2z q1z q2z sgn hchk
    let dx1 : ℤ := p2z.1 - p1z.1
    let dy1 : ℤ := p2z.2.1 - p1z.2.1
    let dz1 : ℤ := p2z.2.2 - p1z.2.2
    let dx2 : ℤ := q2z.1 - q1z.1
    let dy2 : ℤ := q2z.2.1 - q1z.2.1
    let dz2 : ℤ := q2z.2.2 - q1z.2.2
    let detZ : ℤ := dx1 * dy2 - dy1 * dx2
    let rx : ℤ := q1z.1 - p1z.1
    let ry : ℤ := q1z.2.1 - p1z.2.1
    let numA : ℤ := rx * dy2 - ry * dx2
    let numB : ℤ := rx * dy1 - ry * dx1
    let s_det : ℤ := if 0 < detZ then detZ else -detZ
    let s_A : ℤ := if 0 < detZ then numA else -numA
    let s_B : ℤ := if 0 < detZ then numB else -numB
    dsimp only [checkCross4Z] at hchk
    simp only [Bool.and_eq_true, hb6Lt] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨hsdet_pos, hA_lo⟩, hA_hi⟩, hB_lo⟩, hB_hi⟩, hsgn_pos⟩
    have hsdet_pos' : 0 < s_det := hsdet_pos
    have hdetZ_ne : (detZ : ℝ) ≠ 0 := by
      intro h0
      have h0z : detZ = 0 := by exact_mod_cast h0
      dsimp [s_det] at hsdet_pos'
      rw [h0z] at hsdet_pos'
      split_ifs at hsdet_pos' <;> omega
    have hdet_eq : ((q19ToR3 p2z - q19ToR3 p1z) 0 * (q19ToR3 q2z - q19ToR3 q1z) 1 -
        (q19ToR3 p2z - q19ToR3 p1z) 1 * (q19ToR3 q2z - q19ToR3 q1z) 0) =
        (detZ : ℝ) / 274877906944 := by
      dsimp only [detZ, dx1, dy1, dx2, dy2]
      simp only [PiLp.sub_apply, hq19_0, hq19_1, Int.cast_sub, Int.cast_mul]
      ring
    have hsdetR : (0 : ℝ) < (s_det : ℝ) := by exact_mod_cast hsdet_pos'
    have hratioA : (numA : ℝ) / (detZ : ℝ) = (s_A : ℝ) / (s_det : ℝ) := by
      dsimp [s_A, s_det]
      split_ifs
      · rfl
      · push_cast; rw [neg_div_neg_eq]
    have hratioB : (numB : ℝ) / (detZ : ℝ) = (s_B : ℝ) / (s_det : ℝ) := by
      dsimp [s_B, s_det]
      split_ifs
      · rfl
      · push_cast; rw [neg_div_neg_eq]
    dsimp only []
    refine ⟨(numA : ℝ) / (detZ : ℝ), (numB : ℝ) / (detZ : ℝ), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hAloR : (2 : ℝ) * (s_det : ℝ) < 4096 * (s_A : ℝ) := by exact_mod_cast hA_lo
      rw [hratioA, lt_div_iff₀ hsdetR]
      linarith only [hAloR]
    · have hAhiR : (4096 : ℝ) * (s_A : ℝ) < 4094 * (s_det : ℝ) := by exact_mod_cast hA_hi
      rw [hratioA, div_lt_iff₀ hsdetR]
      linarith only [hAhiR]
    · have hBloR : (2 : ℝ) * (s_det : ℝ) < 4096 * (s_B : ℝ) := by exact_mod_cast hB_lo
      rw [hratioB, lt_div_iff₀ hsdetR]
      linarith only [hBloR]
    · have hBhiR : (4096 : ℝ) * (s_B : ℝ) < 4094 * (s_det : ℝ) := by exact_mod_cast hB_hi
      rw [hratioB, div_lt_iff₀ hsdetR]
      linarith only [hBhiR]
    · dsimp only [projXY]
      ext <;>
      · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hq19_0, hq19_1]
        field_simp [hdetZ_ne]
        dsimp only [numA, numB, detZ, rx, ry, dx1, dy1, dx2, dy2]
        push_cast
        ring
    · rw [hdet_eq]
      exact div_ne_zero hdetZ_ne (by norm_num)
    · have hsgnR : (0 : ℝ) <
          (sgn : ℝ) * ((detZ : ℝ) * ((p1z.2.2 : ℝ) - (q1z.2.2 : ℝ)) +
            (numA : ℝ) * (dz1 : ℝ) - (numB : ℝ) * (dz2 : ℝ)) := by
        exact_mod_cast hsgn_pos
      have hval_eq : (sgn : ℝ) *
          ((q19ToR3 p2z - q19ToR3 p1z) 0 * (q19ToR3 q2z - q19ToR3 q1z) 1 -
           (q19ToR3 p2z - q19ToR3 p1z) 1 * (q19ToR3 q2z - q19ToR3 q1z) 0) *
          ((q19ToR3 p1z 2 + ((numA : ℝ) / (detZ : ℝ)) * (q19ToR3 p2z - q19ToR3 p1z) 2) -
           (q19ToR3 q1z 2 + ((numB : ℝ) / (detZ : ℝ)) * (q19ToR3 q2z - q19ToR3 q1z) 2)) =
          ((sgn : ℝ) * ((detZ : ℝ) * ((p1z.2.2 : ℝ) - (q1z.2.2 : ℝ)) +
            (numA : ℝ) * (dz1 : ℝ) - (numB : ℝ) * (dz2 : ℝ))) / 144115188075855872 := by
        rw [hdet_eq]
        simp only [PiLp.sub_apply, hq19_2]
        field_simp [hdetZ_ne]
        dsimp only [dz1, dz2]
        push_cast
        ring
      rw [hval_eq]
      exact div_pos hsgnR (by norm_num)

  
  
  
  let crs72 : List (ℕ × ℕ × ℤ) :=
    [(3, 32, 1), (3, 93, -1), (6, 28, 1), (6, 97, -1), (8, 61, 1), (9, 59, 1),
     (13, 40, 1), (13, 85, -1), (14, 45, 1), (14, 80, -1), (15, 57, 1), (15, 68, -1),
     (17, 107, -1), (20, 32, -1), (20, 93, 1), (25, 100, 1), (27, 99, -1), (28, 6, 1),
     (28, 97, 1), (30, 95, -1), (32, 3, 1), (32, 20, -1), (32, 93, -1), (32, 94, 1),
     (32, 105, 1), (36, 89, 1), (38, 87, -1), (40, 13, 1), (40, 84, -1), (40, 85, 1),
     (41, 81, -1), (41, 82, 1), (44, 81, 1), (45, 14, 1), (45, 80, -1), (54, 71, 1),
     (56, 69, -1), (57, 15, 1), (57, 68, 1), (58, 67, -1), (59, 9, 1), (61, 8, 1),
     (67, 58, -1), (68, 15, -1), (68, 57, 1), (69, 56, -1), (71, 54, 1), (80, 14, -1),
     (80, 45, -1), (81, 41, -1), (81, 44, 1), (82, 41, 1), (84, 40, -1), (85, 13, -1),
     (85, 40, 1), (87, 38, -1), (89, 36, 1), (93, 3, -1), (93, 20, 1), (93, 32, -1),
     (93, 105, -1), (94, 32, 1), (95, 30, -1), (95, 97, -1), (97, 6, -1), (97, 28, 1),
     (97, 95, -1), (99, 27, -1), (100, 25, 1), (105, 32, 1), (105, 93, -1), (108, 18, -1)]

  let getBlue19 : ℕ → ℤ × ℤ × ℤ := fun k =>
    let q := frame6BlueQ256.getD k (0, 0, 0)
    (2048 * q.1, 2048 * q.2.1, 2048 * q.2.2)
  let getPush19 : ℕ → ℤ × ℤ × ℤ := fun k =>
    let q := frame6BlueQ256.getD k (0, 0, 0)
    let m := f6bMiterQ64.getD k (0, 0, 0)
    (2048 * q.1 + m.1, 2048 * q.2.1 + m.2.1, 2048 * q.2.2 + m.2.2)

  have hLenBlueQ : frame6BlueQ256.length = 112 := rfl
  have hLenMiterQ : f6bMiterQ64.length = 112 := rfl
  have hLenBlue : frame6BlueVerts.length = 112 := by
    unfold frame6BlueVerts; rw [List.length_map]; rfl
  have hLenMiter : f6bMiterVerts.length = 112 := by
    unfold f6bMiterVerts; rw [List.length_map]; rfl
  have hLenPush : f6bPushVerts.length = 112 := by
    unfold f6bPushVerts; rw [List.length_zipWith, hLenBlue, hLenMiter]; rfl

  have hBlueGet : ∀ (m : ℕ) (hm : m < frame6BlueVerts.length),
      frame6BlueVerts[m]'hm = q19ToR3 (getBlue19 m) := by
    intro m hm
    have hmB : m < frame6BlueQ256.length := by rw [hLenBlueQ]; rw [hLenBlue] at hm; exact hm
    have h1 : frame6BlueVerts[m]'hm = q256ToR3 (frame6BlueQ256.getD m (0, 0, 0)) := by
      change (frame6BlueQ256.map q256ToR3)[m]'(by rw [List.length_map]; exact hmB) = _
      rw [List.getElem_map, List.getD_eq_getElem _ _ hmB]
    rw [h1]
    dsimp only [getBlue19]
    generalize frame6BlueQ256.getD m (0, 0, 0) = q
    ext coord
    fin_cases coord
    · change q256ToR3 q 0 = q19ToR3 (2048 * q.1, 2048 * q.2.1, 2048 * q.2.2) 0
      rw [hq256_0, hq19_0]; push_cast; ring
    · change q256ToR3 q 1 = q19ToR3 (2048 * q.1, 2048 * q.2.1, 2048 * q.2.2) 1
      rw [hq256_1, hq19_1]; push_cast; ring
    · change q256ToR3 q 2 = q19ToR3 (2048 * q.1, 2048 * q.2.1, 2048 * q.2.2) 2
      rw [hq256_2, hq19_2]; push_cast; ring

  have hPushGet : ∀ (m : ℕ) (hm : m < f6bPushVerts.length),
      f6bPushVerts[m]'hm = q19ToR3 (getPush19 m) := by
    intro m hm
    have hm112 : m < 112 := by rw [hLenPush] at hm; exact hm
    have hmB : m < frame6BlueQ256.length := by rw [hLenBlueQ]; exact hm112
    have hmM : m < f6bMiterQ64.length := by rw [hLenMiterQ]; exact hm112
    have hmBV : m < frame6BlueVerts.length := by rw [hLenBlue]; exact hm112
    have hmMV : m < f6bMiterVerts.length := by rw [hLenMiter]; exact hm112
    have h1 : f6bPushVerts[m]'hm =
        frame6BlueVerts[m]'hmBV + (1 / 8192 : ℝ) • f6bMiterVerts[m]'hmMV := by
      change (List.zipWith (fun v mv => v + (1 / 8192 : ℝ) • mv)
        frame6BlueVerts f6bMiterVerts)[m]'(by
          rw [List.length_zipWith, hLenBlue, hLenMiter]; exact hm112) = _
      rw [List.getElem_zipWith]
    have h1B : frame6BlueVerts[m]'hmBV = q256ToR3 (frame6BlueQ256.getD m (0, 0, 0)) := by
      change (frame6BlueQ256.map q256ToR3)[m]'(by rw [List.length_map]; exact hmB) = _
      rw [List.getElem_map, List.getD_eq_getElem _ _ hmB]
    have h1M : f6bMiterVerts[m]'hmMV = q64ToR3 (f6bMiterQ64.getD m (0, 0, 0)) := by
      change (f6bMiterQ64.map q64ToR3)[m]'(by rw [List.length_map]; exact hmM) = _
      rw [List.getElem_map, List.getD_eq_getElem _ _ hmM]
    rw [h1, h1B, h1M]
    dsimp only [getPush19]
    generalize frame6BlueQ256.getD m (0, 0, 0) = q
    generalize f6bMiterQ64.getD m (0, 0, 0) = u
    ext coord
    fin_cases coord
    · change (q256ToR3 q + (1 / 8192 : ℝ) • q64ToR3 u) 0 =
        q19ToR3 (2048 * q.1 + u.1, 2048 * q.2.1 + u.2.1, 2048 * q.2.2 + u.2.2) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq256_0, hq64_0, hq19_0]
      push_cast; ring
    · change (q256ToR3 q + (1 / 8192 : ℝ) • q64ToR3 u) 1 =
        q19ToR3 (2048 * q.1 + u.1, 2048 * q.2.1 + u.2.1, 2048 * q.2.2 + u.2.2) 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq256_1, hq64_1, hq19_1]
      push_cast; ring
    · change (q256ToR3 q + (1 / 8192 : ℝ) • q64ToR3 u) 2 =
        q19ToR3 (2048 * q.1 + u.1, 2048 * q.2.1 + u.2.1, 2048 * q.2.2 + u.2.2) 2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq256_2, hq64_2, hq19_2]
      push_cast; ring

  let crsPairs : List (ℕ × ℕ) := crs72.map (fun c => (c.1, c.2.1))
  let pushBlks := (List.range 7).map (fun bj =>
    (List.range 16).map (fun rj =>
      let j := 16 * bj + rj
      (j, mkBox (corner2Z getPush19 j), mkBox (trunc2Z getPush19 j))))

  let checkAll50104 : Bool :=
    (List.range 7).all (fun bi =>
      (List.range 16).all (fun ri =>
        let i := 16 * bi + ri
        let bc := mkBox (corner2Z getBlue19 i)
        let bs := mkBox (trunc2Z getBlue19 i)
        pushBlks.all (fun blk =>
          blk.all (fun p =>
            sepBox2Z bc p.2.1 &&
            sepBox2Z bc p.2.2 &&
            sepBox2Z bs p.2.1 &&
            (sepBox2Z bs p.2.2 || crsPairs.contains (i, p.1))))))

  have hAll50104 : checkAll50104 = true := by
    dsimp only [checkAll50104, pushBlks, getBlue19, getPush19, crsPairs, crs72,
      sepBox2Z, mkBox, sepAxis2Z, dot2Z, corner2Z, trunc2Z]
    decide

  let checkAllCross72 : Bool :=
    crs72.all (fun c =>
      checkCross4Z
        (getBlue19 c.1)
        (getBlue19 ((c.1 + 1) % 112))
        (getPush19 c.2.1)
        (getPush19 ((c.2.1 + 1) % 112))
        c.2.2)

  have hCrs72 : checkAllCross72 = true := by
    dsimp only [checkAllCross72, getBlue19, getPush19, crs72, checkCross4Z]
    decide

  have hPairCert : ∀ (i j : ℕ), i < 112 → j < 112 →
      sepBox2Z (mkBox (corner2Z getBlue19 i)) (mkBox (corner2Z getPush19 j)) = true ∧
      sepBox2Z (mkBox (corner2Z getBlue19 i)) (mkBox (trunc2Z getPush19 j)) = true ∧
      sepBox2Z (mkBox (trunc2Z getBlue19 i)) (mkBox (corner2Z getPush19 j)) = true ∧
      ((i, j) ∉ crsPairs →
        sepBox2Z (mkBox (trunc2Z getBlue19 i)) (mkBox (trunc2Z getPush19 j)) = true) := by
    intro i j hi hj
    let bi : ℕ := i / 16
    let ri : ℕ := i % 16
    have hbi : bi < 7 := by dsimp [bi]; omega
    have hri : ri < 16 := by dsimp [ri]; omega
    have hi_eq : 16 * bi + ri = i := by dsimp [bi, ri]; omega
    let bj : ℕ := j / 16
    let rj : ℕ := j % 16
    have hbj : bj < 7 := by dsimp [bj]; omega
    have hrj : rj < 16 := by dsimp [rj]; omega
    have hj_eq : 16 * bj + rj = j := by dsimp [bj, rj]; omega
    have hrow1 := List.all_eq_true.mp hAll50104 bi (List.mem_range.mpr hbi)
    have hrow2 := List.all_eq_true.mp hrow1 ri (List.mem_range.mpr hri)
    let blk_j := (List.range 16).map (fun r =>
      let k := 16 * bj + r
      (k, mkBox (corner2Z getPush19 k), mkBox (trunc2Z getPush19 k)))
    have hblk_mem : blk_j ∈ pushBlks := List.mem_map.mpr ⟨bj, List.mem_range.mpr hbj, rfl⟩
    have hrow3 := List.all_eq_true.mp hrow2 blk_j hblk_mem
    let item_j :=
      (16 * bj + rj,
       mkBox (corner2Z getPush19 (16 * bj + rj)),
       mkBox (trunc2Z getPush19 (16 * bj + rj)))
    have hitem_mem : item_j ∈ blk_j := List.mem_map.mpr ⟨rj, List.mem_range.mpr hrj, rfl⟩
    have hcell := List.all_eq_true.mp hrow3 item_j hitem_mem
    dsimp only [item_j] at hcell
    rw [hi_eq, hj_eq] at hcell
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hcell
    rcases hcell with ⟨⟨⟨hcc, hcs⟩, hsc⟩, hss⟩
    refine ⟨hcc, hcs, hsc, ?_⟩
    intro hnot
    rcases hss with hsep | hmem
    · exact hsep
    · exact False.elim (hnot (List.contains_iff_mem.mp hmem))

  have hInclBlue := hHullIncl frame6BlueVerts getBlue19 hLenBlue hBlueGet
  have hInclPush := hHullIncl f6bPushVerts getPush19 hLenPush hPushGet

  refine ⟨crs72, ?_, rfl⟩
  refine ⟨by rw [hLenBlue]; decide,
          by rw [hLenPush]; decide,
          by norm_num,
          by norm_num,
          by dsimp [crs72]; decide,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hBnd : crs72.all (fun c =>
        decide (c.1 < 112 ∧ c.2.1 < 112 ∧ (c.2.2 = 1 ∨ c.2.2 = -1))) = true := by
      dsimp [crs72]; decide
    intro c hc
    rw [hLenBlue, hLenPush]
    exact of_decide_eq_true (List.all_eq_true.mp hBnd c hc)
  · intro i j
    have hi : i.val < 112 := by rw [← hLenBlue]; exact i.isLt
    have hj : j.val < 112 := by rw [← hLenPush]; exact j.isLt
    exact Disjoint.mono (hInclBlue i).1 (hInclPush j).1
      (hBoxSound _ _ (hPairCert i.val j.val hi hj).1)
  · intro i j
    have hi : i.val < 112 := by rw [← hLenBlue]; exact i.isLt
    have hj : j.val < 112 := by rw [← hLenPush]; exact j.isLt
    exact Disjoint.mono (hInclBlue i).1 (hInclPush j).2
      (hBoxSound _ _ (hPairCert i.val j.val hi hj).2.1)
  · intro i j
    have hi : i.val < 112 := by rw [← hLenBlue]; exact i.isLt
    have hj : j.val < 112 := by rw [← hLenPush]; exact j.isLt
    exact Disjoint.mono (hInclBlue i).2 (hInclPush j).1
      (hBoxSound _ _ (hPairCert i.val j.val hi hj).2.2.1)
  · intro i j hnot
    have hi : i.val < 112 := by rw [← hLenBlue]; exact i.isLt
    have hj : j.val < 112 := by rw [← hLenPush]; exact j.isLt
    exact Disjoint.mono (hInclBlue i).2 (hInclPush j).2
      (hBoxSound _ _ ((hPairCert i.val j.val hi hj).2.2.2 hnot))
  · intro c hc hi hj
    have hcc := List.all_eq_true.mp hCrs72 c hc
    dsimp only []
    rw [hBlueGet c.1 hi,
        hBlueGet ((c.1 + 1) % frame6BlueVerts.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt hi)),
        hPushGet c.2.1 hj,
        hPushGet ((c.2.1 + 1) % f6bPushVerts.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt hj)),
        hLenBlue, hLenPush]
    exact hCramerSound
      (getBlue19 c.1)
      (getBlue19 ((c.1 + 1) % 112))
      (getPush19 c.2.1)
      (getPush19 ((c.2.1 + 1) % 112))
      c.2.2 hcc


theorem f6b_miter_homotopy_and_crossings : RBGGaussHomotopyInv →
    (∀ (V : List R3) (ε : ℝ),
      3 ≤ V.length → 0 < ε → ε ≤ 1 / 4 →
      Set.range (smoothCornerRound V ε) ⊆
        plPolyImage V ∪ ⋃ k : Fin V.length, cornerTri V ε k) →
    ∀ (B_init : Knot),
      B_init.curve = smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ) →
      (∃ ρ_hom : ℝ, 0 < ρ_hom ∧
        ∀ ρ₁ ∈ Set.Ioo (0 : ℝ) ρ_hom,
          gaussLinking B_init.curve (fun θ => B_init.curve θ + ρ₁ • f6bBhor B_init θ) =
            gaussLinking (smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ))
              (smoothCornerRound f6bPushVerts (1 / 4096 : ℝ))) ∧
      ∃ crs : List (ℕ × ℕ × ℤ),
        f6bPolygonalCrossSpec frame6BlueVerts f6bPushVerts (1 / 4096 : ℝ) crs ∧
        (crs.map (fun c => c.2.2)).sum = 0 :=
by
  intro hGauss _hEnv B_init hB6
  refine ⟨?_, f6b_miter_polygonal_crossings_cert⟩
  have hReg := f6b_miter_regularity_and_alignment B_init hB6
  have hRad := f6b_miter_radial_collision_free
  generalize smoothCornerRound f6bMiterVerts (1 / 4096 : ℝ) = ξ at hReg hRad
  generalize smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ) = β at hB6 hReg hRad ⊢
  generalize smoothCornerRound f6bPushVerts (1 / 4096 : ℝ) = ψ at hReg ⊢
  generalize f6bBhor B_init = N at hReg ⊢
  rcases hReg with ⟨hXi_sm, hXi_per, hPush_eq, hN_sm, hN_per, hN_unit, hN_orth, hXi_pos⟩
  obtain ⟨ρ_hom0, hρ0_pos, hStageA_disj⟩ :=
    f6b_nanoscale_pushoff_alignment B_init N ξ
      hN_sm hN_per hXi_sm hXi_per hN_unit hN_orth hXi_pos
  refine ⟨min ρ_hom0 (1 / 8192 : ℝ), lt_min hρ0_pos (by norm_num), ?_⟩
  intro ρ₁ hρ₁
  have hρ₁_pos : 0 < ρ₁ := hρ₁.1
  have hρ₁_lt0 : ρ₁ < ρ_hom0 := lt_of_lt_of_le hρ₁.2 (min_le_left _ _)
  have hρ₁_lt8192 : ρ₁ < (1 / 8192 : ℝ) := lt_of_lt_of_le hρ₁.2 (min_le_right _ _)
  have hγ₁_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => B_init.curve p.2) :=
    B_init.smooth.comp contDiff_snd
  have hγ₁_per : ∀ u s : ℝ, B_init.curve (s + 2 * Real.pi) = B_init.curve s :=
    fun _ s => B_init.periodic s
  have hN2_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => N p.2) :=
    hN_sm.comp contDiff_snd
  have hXi2_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => ξ p.2) :=
    hXi_sm.comp contDiff_snd
  have hc_ρ₁ : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ × ℝ => ρ₁) := contDiff_const
  have hc_1 : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ × ℝ => (1 : ℝ)) := contDiff_const
  have hc_8192 : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ × ℝ => (1 / 8192 : ℝ)) := contDiff_const
  have hγ₂_A_sm :
      ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ => B_init.curve p.2 + ρ₁ • ((1 - p.1) • N p.2 + p.1 • ξ p.2)) :=
    hγ₁_sm.add (hc_ρ₁.smul (((hc_1.sub contDiff_fst).smul hN2_sm).add (contDiff_fst.smul hXi2_sm)))
  have hγ₂_A_per :
      ∀ u t : ℝ,
        B_init.curve (t + 2 * Real.pi) + ρ₁ • ((1 - u) • N (t + 2 * Real.pi) + u • ξ (t + 2 * Real.pi)) =
          B_init.curve t + ρ₁ • ((1 - u) • N t + u • ξ t) := by
    intro u t
    rw [B_init.periodic t, hN_per t, hXi_per t]
  have hγ₂_A_disj :
      ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t : ℝ,
        B_init.curve s ≠ B_init.curve t + ρ₁ • ((1 - u) • N t + u • ξ t) := by
    intro u hu s t
    exact hStageA_disj ρ₁ ⟨hρ₁_pos, hρ₁_lt0⟩ u hu s t
  have hA0 :
      (fun t : ℝ => B_init.curve t + ρ₁ • ((1 - (0 : ℝ)) • N t + (0 : ℝ) • ξ t)) =
        (fun θ : ℝ => B_init.curve θ + ρ₁ • N θ) := by
    funext θ
    simp only [sub_zero, one_smul, zero_smul, add_zero]
  have hA1 :
      (fun t : ℝ => B_init.curve t + ρ₁ • ((1 - (1 : ℝ)) • N t + (1 : ℝ) • ξ t)) =
        (fun θ : ℝ => B_init.curve θ + ρ₁ • ξ θ) := by
    funext θ
    simp only [sub_self, zero_smul, one_smul, zero_add]
  have hLkA :
      gaussLinking B_init.curve (fun θ => B_init.curve θ + ρ₁ • N θ) =
        gaussLinking B_init.curve (fun θ => B_init.curve θ + ρ₁ • ξ θ) := by
    have h :=
      (hGauss
        (fun p : ℝ × ℝ => B_init.curve p.2)
        (fun p : ℝ × ℝ => B_init.curve p.2 + ρ₁ • ((1 - p.1) • N p.2 + p.1 • ξ p.2))
        hγ₁_sm hγ₁_per hγ₂_A_sm hγ₂_A_per hγ₂_A_disj).symm
    rwa [hA0, hA1] at h
  have hγ₂_B_sm :
      ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ => B_init.curve p.2 + ((1 - p.1) * ρ₁ + p.1 * (1 / 8192 : ℝ)) • ξ p.2) :=
    hγ₁_sm.add ((((hc_1.sub contDiff_fst).mul hc_ρ₁).add (contDiff_fst.mul hc_8192)).smul hXi2_sm)
  have hγ₂_B_per :
      ∀ u t : ℝ,
        B_init.curve (t + 2 * Real.pi) +
            ((1 - u) * ρ₁ + u * (1 / 8192 : ℝ)) • ξ (t + 2 * Real.pi) =
          B_init.curve t + ((1 - u) * ρ₁ + u * (1 / 8192 : ℝ)) • ξ t := by
    intro u t
    rw [B_init.periodic t, hXi_per t]
  have hγ₂_B_disj :
      ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t : ℝ,
        B_init.curve s ≠ B_init.curve t + ((1 - u) * ρ₁ + u * (1 / 8192 : ℝ)) • ξ t := by
    intro u hu s t
    have hlam_mem : (1 - u) * ρ₁ + u * (1 / 8192 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 8192) := by
      refine ⟨?_, ?_⟩
      · nlinarith [hu.1, hu.2, hρ₁_pos]
      · nlinarith [hu.1, hu.2, hρ₁_lt8192]
    rw [hB6]
    exact hRad ((1 - u) * ρ₁ + u * (1 / 8192 : ℝ)) hlam_mem s t
  have hB0 :
      (fun t : ℝ => B_init.curve t + ((1 - (0 : ℝ)) * ρ₁ + (0 : ℝ) * (1 / 8192 : ℝ)) • ξ t) =
        (fun θ : ℝ => B_init.curve θ + ρ₁ • ξ θ) := by
    funext θ
    have h0 : (1 - (0 : ℝ)) * ρ₁ + (0 : ℝ) * (1 / 8192 : ℝ) = ρ₁ := by ring
    rw [h0]
  have hB1 :
      (fun t : ℝ => B_init.curve t + ((1 - (1 : ℝ)) * ρ₁ + (1 : ℝ) * (1 / 8192 : ℝ)) • ξ t) = ψ := by
    funext θ
    have h1 : (1 - (1 : ℝ)) * ρ₁ + (1 : ℝ) * (1 / 8192 : ℝ) = (1 / 8192 : ℝ) := by ring
    rw [h1, hB6]
    exact (hPush_eq θ).symm
  have hLkB :
      gaussLinking B_init.curve (fun θ => B_init.curve θ + ρ₁ • ξ θ) =
        gaussLinking B_init.curve ψ := by
    have h :=
      (hGauss
        (fun p : ℝ × ℝ => B_init.curve p.2)
        (fun p : ℝ × ℝ => B_init.curve p.2 + ((1 - p.1) * ρ₁ + p.1 * (1 / 8192 : ℝ)) • ξ p.2)
        hγ₁_sm hγ₁_per hγ₂_B_sm hγ₂_B_per hγ₂_B_disj).symm
    rwa [hB0, hB1] at h
  calc gaussLinking B_init.curve (fun θ => B_init.curve θ + ρ₁ • N θ)
      = gaussLinking B_init.curve (fun θ => B_init.curve θ + ρ₁ • ξ θ) := hLkA
    _ = gaussLinking B_init.curve ψ := hLkB
    _ = gaussLinking β ψ := by rw [hB6]


theorem f6b_frame_regularity_and_straight_collar : ∀ (B_init : Knot),
      B_init.curve = smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ) →
      ContDiff ℝ (⊤ : ℕ∞) (f6bF1 B_init) ∧
      ContDiff ℝ (⊤ : ℕ∞) (f6bBhor B_init) ∧
      (∀ θ : ℝ,
        ‖f6bF1 B_init θ‖ = 1 ∧
        ‖f6bBhor B_init θ‖ = 1 ∧
        0 < det3Vec (deriv B_init.curve θ) (f6bF1 B_init θ) (f6bBhor B_init θ)) ∧
      ∀ ρ₀ ∈ Set.Ioo (0 : ℝ) (1 / 16384),
        let τ₁ := f6bTau1 B_init ρ₀
        ContDiff ℝ (⊤ : ℕ∞) τ₁ ∧
        (∀ θ w, τ₁ (θ + 2 * Real.pi, w) = τ₁ (θ, w)) ∧
        (∀ θ, τ₁ (θ, (0, 0)) = B_init.curve θ) ∧
        (∀ θ ∈ Set.Ioo ((7 / 4) * frame6Delta1) (2 * Real.pi - (7 / 4) * frame6Delta1),
          f6bChiCol θ = 0) ∧
        (∀ θ ∈ Set.Ioo (-Real.pi / 112) (Real.pi / 112), ∀ w : ℝ × ℝ,
          τ₁ (θ, w) = BraidClosure.mkR3
            (3 / 4 - f6bR2 ρ₀ θ * w.2)
            (1 / 16 + 7 * θ / (8 * Real.pi))
            (21 / 64 - f6bR1 ρ₀ θ * w.1)) ∧
        (∀ θ ∈ Set.Ioo (-Real.pi / 112) (Real.pi / 112), ∀ w ∈ openDisk2 1,
          let L := fderiv ℝ τ₁ (θ, w)
          0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1)))) ∧
        (∀ θ ∈ Set.Icc (-(3 / 2) * frame6Delta1) ((3 / 2) * frame6Delta1),
          ∀ w ∈ openDisk2 1,
            τ₁ (θ, w) = frame6BetaBox (θ / frame6Delta1, (-3 / 4 + (1 / 8) * w.1, (1 / 8) * w.2))) ∧
        (∀ θ : ℝ, (3 / 2) * frame6Delta1 ≤ |θ| → |θ| < Real.pi / 112 →
          ∀ w ∈ openDisk2 1,
            τ₁ (θ, ((1 / 2) * w.1, (1 / 2) * w.2)) ∉
              frame6BetaBox '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
                (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)))) :=
by
  intro B_init hB6
  
  have hSymmSmooth : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    unfold symmStep
    exact ((Real.smoothTransition.contDiff.add contDiff_const).sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2
  have hSymmIcc : ∀ x : ℝ, 0 ≤ symmStep x ∧ symmStep x ≤ 1 := by
    intro x
    unfold symmStep
    have h1 := Real.smoothTransition.nonneg x
    have h2 := Real.smoothTransition.le_one x
    have h3 := Real.smoothTransition.nonneg (1 - x)
    have h4 := Real.smoothTransition.le_one (1 - x)
    exact ⟨by linarith, by linarith⟩
  have hSymmZero : ∀ x : ℝ, x ≤ 0 → symmStep x = 0 := by
    intro x hx
    unfold symmStep
    rw [Real.smoothTransition.zero_of_nonpos hx,
        Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 1 - x)]
    ring
  have hSymmOne : ∀ x : ℝ, 1 ≤ x → symmStep x = 1 := by
    intro x hx
    unfold symmStep
    rw [Real.smoothTransition.one_of_one_le hx,
        Real.smoothTransition.zero_of_nonpos (by linarith : 1 - x ≤ 0)]
    ring
  have hSymmRefl : ∀ x : ℝ, symmStep (1 - x) = 1 - symmStep x := by
    intro x
    unfold symmStep
    rw [sub_sub_cancel]
    ring
  have hUnitProps :
      (∀ w : ℝ, HasDerivAt smoothAbsUnit (2 * symmStep ((w + 1) / 2) - 1) w) ∧
      (∀ w : ℝ, smoothAbsUnit (-w) = smoothAbsUnit w) ∧
      (∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w) := by
    let ψ : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
    have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ :=
      (contDiff_const.mul (hSymmSmooth.comp ((contDiff_id.add contDiff_const).div_const 2))).sub
        contDiff_const
    have hψ_cont : Continuous ψ := hψ_smooth.continuous
    have hUnitDeriv : ∀ w : ℝ, HasDerivAt smoothAbsUnit (ψ w) w := by
      intro w
      unfold smoothAbsUnit
      have hInt : HasDerivAt (fun x => intervalIntegral ψ (-1) x MeasureTheory.volume) (ψ w) w :=
        intervalIntegral.integral_hasDerivAt_right
          (hψ_cont.intervalIntegrable (-1) w)
          (hψ_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds w))
          hψ_cont.continuousAt
      simpa using hInt.const_add 1
    have hUnitEven : ∀ w : ℝ, smoothAbsUnit (-w) = smoothAbsUnit w := by
      let fev : ℝ → ℝ := fun w => smoothAbsUnit (-w) - smoothAbsUnit w
      have hfev_deriv : ∀ w : ℝ, HasDerivAt fev 0 w := by
        intro w
        have h1 : HasDerivAt (fun x : ℝ => smoothAbsUnit (-x)) (ψ (-w) * (-1)) w := by
          simpa only [Function.comp_def] using (hUnitDeriv (-w)).comp w (hasDerivAt_id w).neg
        have h2 := h1.sub (hUnitDeriv w)
        have hzero : ψ (-w) * (-1) - ψ w = 0 := by
          dsimp [ψ]
          have harg : (-w + 1) / 2 = 1 - (w + 1) / 2 := by ring
          rw [harg, hSymmRefl]
          ring
        rwa [hzero] at h2
      have hfev_diff : Differentiable ℝ fev := fun w => (hfev_deriv w).differentiableAt
      have hfev_d0 : ∀ w : ℝ, deriv fev w = 0 := fun w => (hfev_deriv w).deriv
      intro w
      have hconst := is_const_of_deriv_eq_zero hfev_diff hfev_d0 w 0
      dsimp [fev] at hconst
      simp only [neg_zero, sub_self] at hconst
      linarith
    let gneg : ℝ → ℝ := fun w => smoothAbsUnit w + w
    have hgneg_deriv : ∀ w : ℝ, HasDerivAt gneg (ψ w + 1) w :=
      fun w => (hUnitDeriv w).add (hasDerivAt_id w)
    have hgneg_mono : Monotone gneg := by
      refine monotone_of_deriv_nonneg (fun w => (hgneg_deriv w).differentiableAt) (fun w => ?_)
      rw [(hgneg_deriv w).deriv]
      dsimp [ψ]
      linarith [(hSymmIcc ((w + 1) / 2)).1]
    have hgneg_anti : AntitoneOn gneg (Set.Iic (-1)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic (-1))
        (fun w _ => (hgneg_deriv w).continuousAt.continuousWithinAt)
        (fun w _ => (hgneg_deriv w).differentiableAt.differentiableWithinAt)
        (fun w hw => ?_)
      rw [interior_Iic] at hw
      have hw1 : w < -1 := hw
      rw [(hgneg_deriv w).deriv]
      dsimp [ψ]
      rw [hSymmZero ((w + 1) / 2) (by linarith)]
      norm_num
    have hgneg_m1 : gneg (-1) = 0 := by
      dsimp [gneg]
      unfold smoothAbsUnit
      simp
    have hUnitNeg : ∀ w : ℝ, w ≤ -1 → smoothAbsUnit w = -w := by
      intro w hw
      have hle : gneg w ≤ gneg (-1) := hgneg_mono hw
      have hge : gneg (-1) ≤ gneg w :=
        hgneg_anti (Set.mem_Iic.mpr hw) (Set.mem_Iic.mpr le_rfl) hw
      dsimp [gneg] at hle hge hgneg_m1
      linarith
    have hUnitOuter : ∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w := by
      intro w hw
      rw [← hUnitEven w, hUnitNeg (-w) (by linarith)]
      ring
    exact ⟨hUnitDeriv, hUnitEven, hUnitOuter⟩
  rcases hUnitProps with ⟨hUnitDeriv, hUnitEven, hUnitOuter⟩
  have hAbsEq : ∀ u : ℝ,
      smoothAbs (1 / 4096 : ℝ) u = (1 / 4096 : ℝ) * smoothAbsUnit (u / (1 / 4096 : ℝ)) := by
    intro u
    unfold smoothAbs
    exact ite_eq_right_iff.mpr (fun h => absurd h (by norm_num))
  have hAbsPos : ∀ u : ℝ, (1 / 4096 : ℝ) ≤ u → smoothAbs (1 / 4096 : ℝ) u = u := by
    intro u hu
    rw [hAbsEq u, hUnitOuter (u / (1 / 4096 : ℝ)) (by linarith)]
    ring
  have hAbsNeg : ∀ u : ℝ, u ≤ -(1 / 4096 : ℝ) → smoothAbs (1 / 4096 : ℝ) u = -u := by
    intro u hu
    rw [hAbsEq u, ← hUnitEven (u / (1 / 4096 : ℝ)),
        hUnitOuter (-(u / (1 / 4096 : ℝ))) (by linarith)]
    ring
  have hAbsDeriv : ∀ u : ℝ,
      HasDerivAt (smoothAbs (1 / 4096 : ℝ))
        (2 * symmStep ((u + (1 / 4096 : ℝ)) / (2 * (1 / 4096 : ℝ))) - 1) u := by
    intro u
    have hfn : smoothAbs (1 / 4096 : ℝ) =
        fun x => (1 / 4096 : ℝ) * smoothAbsUnit (x / (1 / 4096 : ℝ)) := funext hAbsEq
    rw [hfn]
    have h1 : HasDerivAt (fun x : ℝ => x / (1 / 4096 : ℝ)) (1 / (1 / 4096 : ℝ)) u := by
      simpa using (hasDerivAt_id u).div_const (1 / 4096 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => smoothAbsUnit (x / (1 / 4096 : ℝ)))
        ((2 * symmStep ((u / (1 / 4096 : ℝ) + 1) / 2) - 1) * (1 / (1 / 4096 : ℝ))) u := by
      simpa only [Function.comp_def] using (hUnitDeriv (u / (1 / 4096 : ℝ))).comp u h1
    have h3 := h2.const_mul (1 / 4096 : ℝ)
    have hval : (1 / 4096 : ℝ) *
        ((2 * symmStep ((u / (1 / 4096 : ℝ) + 1) / 2) - 1) * (1 / (1 / 4096 : ℝ))) =
        2 * symmStep ((u + (1 / 4096 : ℝ)) / (2 * (1 / 4096 : ℝ))) - 1 := by
      have harg : (u / (1 / 4096 : ℝ) + 1) / 2 =
          (u + (1 / 4096 : ℝ)) / (2 * (1 / 4096 : ℝ)) := by ring
      rw [harg]
      ring
    rwa [hval] at h3

  
  have hLenBlueQ : frame6BlueQ256.length = 112 := rfl
  have hLenBlue : frame6BlueVerts.length = 112 := by
    unfold frame6BlueVerts; rw [List.length_map, hLenBlueQ]
  have hSCR_112 : ∀ θ : ℝ,
      let s : ℝ := 112 * θ / (2 * Real.pi)
      let k : ℤ := Int.floor (s + 1 / 2)
      let u : ℝ := s - (k : ℝ)
      let idx : ℕ := (k % 112).toNat
      let v_prev : R3 := frame6BlueVerts.getD ((idx + 111) % 112) 0
      let v_curr : R3 := frame6BlueVerts.getD (idx % 112) 0
      let v_next : R3 := frame6BlueVerts.getD ((idx + 1) % 112) 0
      let d_in : R3 := v_curr - v_prev
      let d_out : R3 := v_next - v_curr
      smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ) θ =
        v_curr + (u / 2) • (d_in + d_out) +
          (smoothAbs (1 / 4096 : ℝ) u / 2) • (d_out - d_in) := by
    intro θ
    have hne : frame6BlueVerts.length ≠ 0 := by rw [hLenBlue]; decide
    have hGetD : ∀ (j : ℕ) (hj : j < frame6BlueVerts.length),
        frame6BlueVerts[j]'hj = frame6BlueVerts.getD j 0 :=
      fun j hj => (List.getD_eq_getElem frame6BlueVerts 0 hj).symm
    unfold smoothCornerRound
    dsimp only
    split_ifs with h0
    · exact False.elim (hne h0)
    · simp only [hGetD, hLenBlue, Nat.cast_ofNat]
      rfl
  have hIdx112 : ∀ m : ℤ,
      ((m + 1) % 112).toNat % 112 = ((m % 112).toNat + 1) % 112 ∧
      (((m + 1) % 112).toNat + 111) % 112 = (m % 112).toNat % 112 := by
    intro m; omega
  have hBlueVel : ∀ θ : ℝ,
      let s := 112 * θ / (2 * Real.pi)
      let k := Int.floor (s + 1 / 2)
      let u := s - (k : ℝ)
      let τ := symmStep ((u + (1 / 4096 : ℝ)) / (2 * (1 / 4096 : ℝ)))
      let idx := (k % 112).toNat
      let vp := frame6BlueVerts.getD ((idx + 111) % 112) 0
      let vc := frame6BlueVerts.getD (idx % 112) 0
      let vn := frame6BlueVerts.getD ((idx + 1) % 112) 0
      f6bVel B_init θ =
        (112 / (2 * Real.pi)) • ((1 - τ) • (vc - vp) + τ • (vn - vc)) := by
    let Fk : ℤ → ℝ → R3 := fun k θ =>
      let idx := (k % 112).toNat
      let vp := frame6BlueVerts.getD ((idx + 111) % 112) 0
      let vc := frame6BlueVerts.getD (idx % 112) 0
      let vn := frame6BlueVerts.getD ((idx + 1) % 112) 0
      let u := 112 * θ / (2 * Real.pi) - (k : ℝ)
      vc + (u / 2) • ((vc - vp) + (vn - vc)) +
        (smoothAbs (1 / 4096 : ℝ) u / 2) • ((vn - vc) - (vc - vp))
    have hFk_deriv : ∀ (k : ℤ) (θ : ℝ),
        let u := 112 * θ / (2 * Real.pi) - (k : ℝ)
        let τ := symmStep ((u + (1 / 4096 : ℝ)) / (2 * (1 / 4096 : ℝ)))
        let idx := (k % 112).toNat
        let vp := frame6BlueVerts.getD ((idx + 111) % 112) 0
        let vc := frame6BlueVerts.getD (idx % 112) 0
        let vn := frame6BlueVerts.getD ((idx + 1) % 112) 0
        HasDerivAt (Fk k)
          ((112 / (2 * Real.pi)) • ((1 - τ) • (vc - vp) + τ • (vn - vc))) θ := by
      intro k θ
      dsimp only [Fk]
      let u := 112 * θ / (2 * Real.pi) - (k : ℝ)
      let τ := symmStep ((u + (1 / 4096 : ℝ)) / (2 * (1 / 4096 : ℝ)))
      let idx := (k % 112).toNat
      let vp := frame6BlueVerts.getD ((idx + 111) % 112) 0
      let vc := frame6BlueVerts.getD (idx % 112) 0
      let vn := frame6BlueVerts.getD ((idx + 1) % 112) 0
      have hs_deriv : HasDerivAt (fun t : ℝ => 112 * t / (2 * Real.pi) - (k : ℝ))
          (112 / (2 * Real.pi)) θ := by
        have h1 : HasDerivAt (fun t : ℝ => 112 * t / (2 * Real.pi))
            (112 * 1 / (2 * Real.pi)) θ :=
          ((hasDerivAt_id θ).const_mul 112).div_const (2 * Real.pi)
        simpa using h1.sub_const (k : ℝ)
      have hu_half := hs_deriv.div_const 2
      have hg_comp : HasDerivAt
          (fun t : ℝ => smoothAbs (1 / 4096 : ℝ) (112 * t / (2 * Real.pi) - (k : ℝ)))
          ((2 * τ - 1) * (112 / (2 * Real.pi))) θ := by
        simpa only [Function.comp_def] using (hAbsDeriv u).comp θ hs_deriv
      have hg_half := hg_comp.div_const 2
      have hsum := ((hu_half.smul_const ((vc - vp) + (vn - vc))).const_add vc).add
        (hg_half.smul_const ((vn - vc) - (vc - vp)))
      convert hsum using 1
      ext c
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hFk_agree : ∀ (k : ℤ) (θ : ℝ),
        (k : ℝ) - 3 / 4 < 112 * θ / (2 * Real.pi) →
        112 * θ / (2 * Real.pi) < (k : ℝ) + 3 / 4 →
        smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ) θ = Fk k θ := by
      intro k θ hlo hhi
      let s := 112 * θ / (2 * Real.pi)
      let m := Int.floor (s + 1 / 2)
      rw [hSCR_112 θ]
      change Fk m θ = Fk k θ
      have hm_le : (m : ℝ) ≤ s + 1 / 2 := Int.floor_le (s + 1 / 2)
      have hm_lt : s + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (s + 1 / 2)
      have h1 : ((k - 2 : ℤ) : ℝ) < (m : ℝ) := by dsimp [s] at hm_lt; push_cast; linarith
      have h2 : (m : ℝ) < ((k + 2 : ℤ) : ℝ) := by dsimp [s] at hm_le; push_cast; linarith
      have h1z : k - 2 < m := Int.cast_lt.mp h1
      have h2z : m < k + 2 := Int.cast_lt.mp h2
      have hcases : m = k - 1 ∨ m = k ∨ m = k + 1 := by omega
      rcases hcases with hmk | hmk | hmk
      · rw [hmk]
        have hm_lt' : s + 1 / 2 < ((k - 1 : ℤ) : ℝ) + 1 := by rwa [hmk] at hm_lt
        have hu1 : (1 / 4096 : ℝ) ≤ s - ((k - 1 : ℤ) : ℝ) := by push_cast; linarith
        have hu2 : s - (k : ℝ) ≤ -(1 / 4096 : ℝ) := by push_cast at hm_lt'; linarith
        have hkm1 : (k - 1) + 1 = k := sub_add_cancel k 1
        have hsh1 : (((k - 1) % 112).toNat + 1) % 112 = (k % 112).toNat % 112 := by
          have h := (hIdx112 (k - 1)).1; rw [hkm1] at h; exact h.symm
        have hsh2 : ((k - 1) % 112).toNat % 112 = ((k % 112).toNat + 111) % 112 := by
          have h := (hIdx112 (k - 1)).2; rw [hkm1] at h; exact h.symm
        dsimp only [Fk]
        change _ + ((s - ((k - 1 : ℤ) : ℝ)) / 2) • _ +
            (smoothAbs (1 / 4096 : ℝ) (s - ((k - 1 : ℤ) : ℝ)) / 2) • _ =
          _ + ((s - (k : ℝ)) / 2) • _ +
            (smoothAbs (1 / 4096 : ℝ) (s - (k : ℝ)) / 2) • _
        rw [hAbsPos _ hu1, hAbsNeg _ hu2, hsh1, hsh2]
        ext c
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        push_cast; ring
      · rw [hmk]
      · rw [hmk]
        have hm_le' : ((k + 1 : ℤ) : ℝ) ≤ s + 1 / 2 := by rwa [hmk] at hm_le
        have hu1 : s - ((k + 1 : ℤ) : ℝ) ≤ -(1 / 4096 : ℝ) := by push_cast; linarith
        have hu2 : (1 / 4096 : ℝ) ≤ s - (k : ℝ) := by push_cast at hm_le'; linarith
        have hsh1 := (hIdx112 k).1
        have hsh2 := (hIdx112 k).2
        dsimp only [Fk]
        change _ + ((s - ((k + 1 : ℤ) : ℝ)) / 2) • _ +
            (smoothAbs (1 / 4096 : ℝ) (s - ((k + 1 : ℤ) : ℝ)) / 2) • _ =
          _ + ((s - (k : ℝ)) / 2) • _ +
            (smoothAbs (1 / 4096 : ℝ) (s - (k : ℝ)) / 2) • _
        rw [hAbsNeg _ hu1, hAbsPos _ hu2, hsh1, hsh2]
        ext c
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        push_cast; ring
    intro θ₀
    unfold f6bVel
    rw [hB6]
    let k₀ := Int.floor (112 * θ₀ / (2 * Real.pi) + 1 / 2)
    let W : Set ℝ := {θ : ℝ |
      (k₀ : ℝ) - 3 / 4 < 112 * θ / (2 * Real.pi) ∧
      112 * θ / (2 * Real.pi) < (k₀ : ℝ) + 3 / 4}
    have hs_cont : Continuous (fun θ : ℝ => 112 * θ / (2 * Real.pi)) :=
      (continuous_const.mul continuous_id).div_const _
    have hW_open : IsOpen W :=
      (isOpen_lt continuous_const hs_cont).inter (isOpen_lt hs_cont continuous_const)
    have hlo₀ : (k₀ : ℝ) ≤ 112 * θ₀ / (2 * Real.pi) + 1 / 2 := Int.floor_le _
    have hhi₀ : 112 * θ₀ / (2 * Real.pi) + 1 / 2 < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
    have hθ₀_W : θ₀ ∈ W := ⟨by linarith, by linarith⟩
    have hEv : smoothCornerRound frame6BlueVerts (1 / 4096 : ℝ) =ᶠ[nhds θ₀] Fk k₀ :=
      Filter.eventuallyEq_of_mem (hW_open.mem_nhds hθ₀_W)
        (fun θ hθ => hFk_agree k₀ θ hθ.1 hθ.2)
    exact ((hFk_deriv k₀ θ₀).congr_of_eventuallyEq hEv).deriv

  have hHorSq_pos : ∀ θ : ℝ, 0 < (f6bVel B_init θ 0) ^ 2 + (f6bVel B_init θ 1) ^ 2 := by
    let subZ3 : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) :=
      fun a b => (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)
    let det2Z : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℤ :=
      fun a b => a.1 * b.2.1 - a.2.1 * b.1
    let check2 : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → Bool :=
      fun dinZ doutZ mc => decide (0 < det2Z dinZ mc) && decide (0 < det2Z doutZ mc)
    let cellOk2 : ℕ → Bool := fun i =>
      let prv := (i + 111) % 112
      let nxt := (i + 1) % 112
      let dinZ := subZ3 (frame6BlueQ256.getD i (0, 0, 0)) (frame6BlueQ256.getD prv (0, 0, 0))
      let doutZ := subZ3 (frame6BlueQ256.getD nxt (0, 0, 0)) (frame6BlueQ256.getD i (0, 0, 0))
      let mc := f6bMiterQ64.getD i (0, 0, 0)
      check2 dinZ doutZ mc
    have hCellsOk2 : ((List.range 112).all cellOk2) = true := by decide
    have hUnpack2 : ∀ a b c : ℤ × ℤ × ℤ,
        check2 a b c = true → 0 < det2Z a c ∧ 0 < det2Z b c := by
      intro a b c h
      dsimp only [check2] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h
    have hBlueGetD : ∀ j : ℕ, j < 112 →
        frame6BlueVerts.getD j 0 = q256ToR3 (frame6BlueQ256.getD j (0, 0, 0)) := by
      intro j hj
      rw [List.getD_eq_getElem frame6BlueVerts 0 (by rw [hLenBlue]; exact hj)]
      unfold frame6BlueVerts
      rw [List.getElem_map]
      exact congrArg q256ToR3
        ((List.getD_eq_getElem frame6BlueQ256 (0, 0, 0) (by rw [hLenBlueQ]; exact hj)).symm)
    let det2M : R3 → (ℤ × ℤ × ℤ) → ℝ := fun v m => v 0 * (m.2.1 : ℝ) - v 1 * (m.1 : ℝ)
    have hBridge : ∀ (q1 q2 m : ℤ × ℤ × ℤ),
        det2M (q256ToR3 q2 - q256ToR3 q1) m = (det2Z (subZ3 q2 q1) m : ℝ) / 256 := by
      intro q1 q2 m
      dsimp only [det2M, det2Z, subZ3]
      simp only [q256ToR3, BraidClosure.mkR3, PiLp.sub_apply]
      norm_num
      ring
    intro θ
    let s := 112 * θ / (2 * Real.pi)
    let k := Int.floor (s + 1 / 2)
    let u := s - (k : ℝ)
    let τ := symmStep ((u + (1 / 4096 : ℝ)) / (2 * (1 / 4096 : ℝ)))
    let idx := (k % 112).toNat
    have hidx : idx < 112 := by dsimp [idx]; omega
    have hidx_mod : idx % 112 = idx := Nat.mod_eq_of_lt hidx
    have hprv : (idx + 111) % 112 < 112 := Nat.mod_lt _ (by decide)
    have hnxt : (idx + 1) % 112 < 112 := Nat.mod_lt _ (by decide)
    have hok : cellOk2 idx = true := List.all_eq_true.mp hCellsOk2 idx (List.mem_range.mpr hidx)
    rcases hUnpack2 _ _ _ hok with ⟨hz_in, hz_out⟩
    let mc := f6bMiterQ64.getD idx (0, 0, 0)
    have hdin_pos : 0 < det2M
        (frame6BlueVerts.getD idx 0 - frame6BlueVerts.getD ((idx + 111) % 112) 0) mc := by
      rw [hBlueGetD idx hidx, hBlueGetD ((idx + 111) % 112) hprv, hBridge]
      exact div_pos (Int.cast_pos.mpr hz_in) (by norm_num)
    have hdout_pos : 0 < det2M
        (frame6BlueVerts.getD ((idx + 1) % 112) 0 - frame6BlueVerts.getD idx 0) mc := by
      rw [hBlueGetD ((idx + 1) % 112) hnxt, hBlueGetD idx hidx, hBridge]
      exact div_pos (Int.cast_pos.mpr hz_out) (by norm_num)
    have hτ_icc := hSymmIcc ((u + (1 / 4096 : ℝ)) / (2 * (1 / 4096 : ℝ)))
    have hτ0 : 0 ≤ τ := hτ_icc.1
    have hτ1 : τ ≤ 1 := hτ_icc.2
    have hVel_θ : f6bVel B_init θ =
        (112 / (2 * Real.pi)) •
          ((1 - τ) • (frame6BlueVerts.getD idx 0 - frame6BlueVerts.getD ((idx + 111) % 112) 0) +
            τ • (frame6BlueVerts.getD ((idx + 1) % 112) 0 - frame6BlueVerts.getD idx 0)) := by
      have hd := hBlueVel θ
      dsimp only at hd
      rw [hidx_mod] at hd
      exact hd
    have hDetVel : 0 < det2M (f6bVel B_init θ) mc := by
      rw [hVel_θ]
      generalize frame6BlueVerts.getD idx 0 - frame6BlueVerts.getD ((idx + 111) % 112) 0 =
        din at hdin_pos ⊢
      generalize frame6BlueVerts.getD ((idx + 1) % 112) 0 - frame6BlueVerts.getD idx 0 =
        dout at hdout_pos ⊢
      have hlin : det2M ((112 / (2 * Real.pi)) • ((1 - τ) • din + τ • dout)) mc =
          (112 / (2 * Real.pi)) * ((1 - τ) * det2M din mc + τ * det2M dout mc) := by
        dsimp only [det2M]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hlin]
      refine mul_pos (by positivity) ?_
      by_cases hhalf : τ ≤ 1 / 2 <;> nlinarith
    by_contra hle
    have hnot : (f6bVel B_init θ 0) ^ 2 + (f6bVel B_init θ 1) ^ 2 ≤ 0 := le_of_not_gt hle
    have hv0 : f6bVel B_init θ 0 = 0 :=
      sq_eq_zero_iff.mp (by linarith [sq_nonneg (f6bVel B_init θ 0), sq_nonneg (f6bVel B_init θ 1)])
    have hv1 : f6bVel B_init θ 1 = 0 :=
      sq_eq_zero_iff.mp (by linarith [sq_nonneg (f6bVel B_init θ 0), sq_nonneg (f6bVel B_init θ 1)])
    dsimp only [det2M] at hDetVel
    rw [hv0, hv1] at hDetVel
    norm_num at hDetVel

  
  have hSpdSq_pos : ∀ θ : ℝ,
      0 < (f6bVel B_init θ 0) ^ 2 + (f6bVel B_init θ 1) ^ 2 + (f6bVel B_init θ 2) ^ 2 :=
    fun θ => add_pos_of_pos_of_nonneg (hHorSq_pos θ) (sq_nonneg _)
  have hH_pos : ∀ θ : ℝ, 0 < f6bHorNorm B_init θ :=
    fun θ => Real.sqrt_pos.mpr (hHorSq_pos θ)
  have hL_pos : ∀ θ : ℝ, 0 < f6bSpdNorm B_init θ :=
    fun θ => Real.sqrt_pos.mpr (hSpdSq_pos θ)

  let fst3 := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let snd3 := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let w1CLM := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp snd3
  let w2CLM := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp snd3
  let mkR3CLM : (ℝ × (ℝ × ℝ)) →L[ℝ] R3 :=
    fst3.smulRight (BraidClosure.mkR3 1 0 0) +
      (w1CLM.smulRight (BraidClosure.mkR3 0 1 0) + w2CLM.smulRight (BraidClosure.mkR3 0 0 1))
  have hmkR3CLM : ∀ x y z : ℝ, mkR3CLM (x, (y, z)) = BraidClosure.mkR3 x y z := by
    intro x y z
    ext i
    fin_cases i <;> simp [mkR3CLM, fst3, snd3, w1CLM, w2CLM, BraidClosure.mkR3]
  have hmkR3_norm_sq : ∀ x y z : ℝ,
      ‖BraidClosure.mkR3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
    intro x y z
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp [BraidClosure.mkR3, Real.norm_eq_abs, sq_abs]

  have hv_sm : ContDiff ℝ (⊤ : ℕ∞) (f6bVel B_init) :=
    (contDiff_infty_iff_deriv.mp B_init.smooth).2
  have hv0_sm : ContDiff ℝ (⊤ : ℕ∞) (fun θ => f6bVel B_init θ 0) :=
    (inscribedProjR3 0).contDiff.comp hv_sm
  have hv1_sm : ContDiff ℝ (⊤ : ℕ∞) (fun θ => f6bVel B_init θ 1) :=
    (inscribedProjR3 1).contDiff.comp hv_sm
  have hv2_sm : ContDiff ℝ (⊤ : ℕ∞) (fun θ => f6bVel B_init θ 2) :=
    (inscribedProjR3 2).contDiff.comp hv_sm
  have hHorSq_sm : ContDiff ℝ (⊤ : ℕ∞)
      (fun θ => (f6bVel B_init θ 0) ^ 2 + (f6bVel B_init θ 1) ^ 2) :=
    (hv0_sm.pow 2).add (hv1_sm.pow 2)
  have hSpdSq_sm : ContDiff ℝ (⊤ : ℕ∞)
      (fun θ => (f6bVel B_init θ 0) ^ 2 + (f6bVel B_init θ 1) ^ 2 + (f6bVel B_init θ 2) ^ 2) :=
    hHorSq_sm.add (hv2_sm.pow 2)
  have hH_sm : ContDiff ℝ (⊤ : ℕ∞) (f6bHorNorm B_init) :=
    contDiff_iff_contDiffAt.mpr (fun θ => hHorSq_sm.contDiffAt.sqrt (ne_of_gt (hHorSq_pos θ)))
  have hL_sm : ContDiff ℝ (⊤ : ℕ∞) (f6bSpdNorm B_init) :=
    contDiff_iff_contDiffAt.mpr (fun θ => hSpdSq_sm.contDiffAt.sqrt (ne_of_gt (hSpdSq_pos θ)))
  have hLH_sm : ContDiff ℝ (⊤ : ℕ∞) (fun θ => f6bSpdNorm B_init θ * f6bHorNorm B_init θ) :=
    hL_sm.mul hH_sm
  have hLH_ne : ∀ θ : ℝ, f6bSpdNorm B_init θ * f6bHorNorm B_init θ ≠ 0 :=
    fun θ => mul_ne_zero (ne_of_gt (hL_pos θ)) (ne_of_gt (hH_pos θ))

  have hF1_sm : ContDiff ℝ (⊤ : ℕ∞) (f6bF1 B_init) := by
    have heq : f6bF1 B_init = fun θ => mkR3CLM
        (f6bVel B_init θ 0 * f6bVel B_init θ 2 / (f6bSpdNorm B_init θ * f6bHorNorm B_init θ),
         (f6bVel B_init θ 1 * f6bVel B_init θ 2 / (f6bSpdNorm B_init θ * f6bHorNorm B_init θ),
          -f6bHorNorm B_init θ / f6bSpdNorm B_init θ)) := by
      funext θ; exact (hmkR3CLM _ _ _).symm
    rw [heq]
    refine mkR3CLM.contDiff.comp ?_
    exact ((hv0_sm.mul hv2_sm).div hLH_sm hLH_ne).prodMk
      (((hv1_sm.mul hv2_sm).div hLH_sm hLH_ne).prodMk
        (hH_sm.neg.div hL_sm (fun θ => ne_of_gt (hL_pos θ))))

  have hBhor_sm : ContDiff ℝ (⊤ : ℕ∞) (f6bBhor B_init) := by
    have heq : f6bBhor B_init = fun θ => mkR3CLM
        (-f6bVel B_init θ 1 / f6bHorNorm B_init θ,
         (f6bVel B_init θ 0 / f6bHorNorm B_init θ, 0)) := by
      funext θ; exact (hmkR3CLM _ _ _).symm
    rw [heq]
    refine mkR3CLM.contDiff.comp ?_
    exact (hv1_sm.neg.div hH_sm (fun θ => ne_of_gt (hH_pos θ))).prodMk
      ((hv0_sm.div hH_sm (fun θ => ne_of_gt (hH_pos θ))).prodMk contDiff_const)

  have hVel_per : ∀ θ : ℝ, f6bVel B_init (θ + 2 * Real.pi) = f6bVel B_init θ := by
    intro θ
    unfold f6bVel
    have h1 : deriv (fun t => B_init.curve (t + 2 * Real.pi)) θ =
        deriv B_init.curve (θ + 2 * Real.pi) :=
      deriv_comp_add_const B_init.curve (2 * Real.pi) θ
    have hfun : (fun t => B_init.curve (t + 2 * Real.pi)) = B_init.curve :=
      funext B_init.periodic
    rw [hfun] at h1
    exact h1.symm
  have hF1_per : ∀ θ : ℝ, f6bF1 B_init (θ + 2 * Real.pi) = f6bF1 B_init θ := by
    intro θ; unfold f6bF1 f6bSpdNorm f6bHorNorm; rw [hVel_per θ]
  have hBhor_per : ∀ θ : ℝ, f6bBhor B_init (θ + 2 * Real.pi) = f6bBhor B_init θ := by
    intro θ; unfold f6bBhor f6bHorNorm; rw [hVel_per θ]

  have hFrame_orth : ∀ θ : ℝ,
      ‖f6bF1 B_init θ‖ = 1 ∧
      ‖f6bBhor B_init θ‖ = 1 ∧
      0 < det3Vec (deriv B_init.curve θ) (f6bF1 B_init θ) (f6bBhor B_init θ) := by
    intro θ
    have hH_sq : (f6bHorNorm B_init θ) ^ 2 =
        (f6bVel B_init θ 0) ^ 2 + (f6bVel B_init θ 1) ^ 2 :=
      Real.sq_sqrt (le_of_lt (hHorSq_pos θ))
    have hL_sq : (f6bSpdNorm B_init θ) ^ 2 =
        (f6bVel B_init θ 0) ^ 2 + (f6bVel B_init θ 1) ^ 2 + (f6bVel B_init θ 2) ^ 2 :=
      Real.sq_sqrt (le_of_lt (hSpdSq_pos θ))
    have hH_ne : f6bHorNorm B_init θ ≠ 0 := ne_of_gt (hH_pos θ)
    have hL_ne : f6bSpdNorm B_init θ ≠ 0 := ne_of_gt (hL_pos θ)
    refine ⟨?_, ?_, ?_⟩
    · have hsq1 : ‖f6bF1 B_init θ‖ ^ 2 = 1 := by
        unfold f6bF1
        rw [hmkR3_norm_sq]
        field_simp [hH_ne, hL_ne]
        have hH4 : (f6bHorNorm B_init θ) ^ 4 = ((f6bHorNorm B_init θ) ^ 2) ^ 2 := by ring
        rw [hH4, hH_sq, hL_sq]
        ring
      rcases sq_eq_one_iff.mp hsq1 with h1 | hm1
      · exact h1
      · linarith [norm_nonneg (f6bF1 B_init θ)]
    · have hsq2 : ‖f6bBhor B_init θ‖ ^ 2 = 1 := by
        unfold f6bBhor
        rw [hmkR3_norm_sq]
        field_simp [hH_ne]
        rw [hH_sq]
        ring
      rcases sq_eq_one_iff.mp hsq2 with h1 | hm1
      · exact h1
      · linarith [norm_nonneg (f6bBhor B_init θ)]
    · have hdet : det3Vec (deriv B_init.curve θ) (f6bF1 B_init θ) (f6bBhor B_init θ) =
          f6bSpdNorm B_init θ := by
        change det3Vec (f6bVel B_init θ) (f6bF1 B_init θ) (f6bBhor B_init θ) =
          f6bSpdNorm B_init θ
        unfold f6bF1 f6bBhor det3Vec
        simp only [BraidClosure.mkR3]
        norm_num
        field_simp [hH_ne, hL_ne]
        rw [hH_sq, hL_sq]
        ring
      rw [hdet]
      exact hL_pos θ

  
  have hV111 : frame6BlueVerts.getD 111 0 = BraidClosure.mkR3 (3 / 4) (3 / 64) (21 / 64) := by
    ext j; fin_cases j <;> simp [frame6BlueVerts, frame6BlueQ256, q256ToR3, BraidClosure.mkR3] <;>
      norm_num
  have hV0 : frame6BlueVerts.getD 0 0 = BraidClosure.mkR3 (3 / 4) (1 / 16) (21 / 64) := by
    ext j; fin_cases j <;> simp [frame6BlueVerts, frame6BlueQ256, q256ToR3, BraidClosure.mkR3] <;>
      norm_num
  have hV1 : frame6BlueVerts.getD 1 0 = BraidClosure.mkR3 (3 / 4) (5 / 64) (21 / 64) := by
    ext j; fin_cases j <;> simp [frame6BlueVerts, frame6BlueQ256, q256ToR3, BraidClosure.mkR3] <;>
      norm_num
  have hDin0 : frame6BlueVerts.getD 0 0 - frame6BlueVerts.getD 111 0 =
      BraidClosure.mkR3 0 (1 / 64) 0 := by
    rw [hV0, hV111]
    ext j; fin_cases j <;> simp [BraidClosure.mkR3] <;> norm_num
  have hDout0 : frame6BlueVerts.getD 1 0 - frame6BlueVerts.getD 0 0 =
      BraidClosure.mkR3 0 (1 / 64) 0 := by
    rw [hV1, hV0]
    ext j; fin_cases j <;> simp [BraidClosure.mkR3] <;> norm_num

  have hColCore : ∀ θ ∈ Set.Ioo (-Real.pi / 112) (Real.pi / 112),
      B_init.curve θ = BraidClosure.mkR3 (3 / 4) (1 / 16 + 7 * θ / (8 * Real.pi)) (21 / 64) ∧
      f6bF1 B_init θ = BraidClosure.mkR3 0 0 (-1) ∧
      f6bBhor B_init θ = BraidClosure.mkR3 (-1) 0 0 := by
    intro θ hθ
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hs_lo : -(1 / 2 : ℝ) < 112 * θ / (2 * Real.pi) := by
      rw [lt_div_iff₀ h2pi]; linarith [hθ.1]
    have hs_hi : 112 * θ / (2 * Real.pi) < (1 / 2 : ℝ) := by
      rw [div_lt_iff₀ h2pi]; linarith [hθ.2]
    have hk0 : Int.floor (112 * θ / (2 * Real.pi) + 1 / 2) = 0 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hidx0 : (Int.floor (112 * θ / (2 * Real.pi) + 1 / 2) % 112).toNat = 0 := by
      rw [hk0]; rfl
    have hCurve0 : B_init.curve θ =
        BraidClosure.mkR3 (3 / 4) (1 / 16 + 7 * θ / (8 * Real.pi)) (21 / 64) := by
      rw [hB6, hSCR_112 θ, hidx0, hk0]
      change frame6BlueVerts.getD 0 0 +
          (((112 * θ / (2 * Real.pi) - ((0 : ℤ) : ℝ)) / 2) •
            ((frame6BlueVerts.getD 0 0 - frame6BlueVerts.getD 111 0) +
              (frame6BlueVerts.getD 1 0 - frame6BlueVerts.getD 0 0))) +
          ((smoothAbs (1 / 4096 : ℝ) (112 * θ / (2 * Real.pi) - ((0 : ℤ) : ℝ)) / 2) •
            ((frame6BlueVerts.getD 1 0 - frame6BlueVerts.getD 0 0) -
              (frame6BlueVerts.getD 0 0 - frame6BlueVerts.getD 111 0))) = _
      rw [hDin0, hDout0, sub_self, smul_zero, add_zero, hV0]
      ext j
      fin_cases j <;> simp [BraidClosure.mkR3] <;> ring
    have hVel0 : f6bVel B_init θ = BraidClosure.mkR3 0 (7 / (8 * Real.pi)) 0 := by
      have hv := hBlueVel θ
      dsimp only at hv
      rw [hidx0] at hv
      change f6bVel B_init θ =
        (112 / (2 * Real.pi)) •
          ((1 - _) • (frame6BlueVerts.getD 0 0 - frame6BlueVerts.getD 111 0) +
            _ • (frame6BlueVerts.getD 1 0 - frame6BlueVerts.getD 0 0)) at hv
      rw [hDin0, hDout0] at hv
      rw [hv]
      ext j
      fin_cases j <;> simp [BraidClosure.mkR3] <;> ring
    let c₀ : ℝ := 7 / (8 * Real.pi)
    have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
    have hc₀_ne : c₀ ≠ 0 := ne_of_gt hc₀_pos
    have hH0 : f6bHorNorm B_init θ = c₀ := by
      unfold f6bHorNorm
      rw [hVel0]
      have hsq : (BraidClosure.mkR3 0 c₀ 0 0) ^ 2 + (BraidClosure.mkR3 0 c₀ 0 1) ^ 2 = c₀ ^ 2 := by
        simp [BraidClosure.mkR3]
      rw [hsq]
      exact Real.sqrt_sq (le_of_lt hc₀_pos)
    have hL0 : f6bSpdNorm B_init θ = c₀ := by
      unfold f6bSpdNorm
      rw [hVel0]
      have hsq : (BraidClosure.mkR3 0 c₀ 0 0) ^ 2 + (BraidClosure.mkR3 0 c₀ 0 1) ^ 2 +
          (BraidClosure.mkR3 0 c₀ 0 2) ^ 2 = c₀ ^ 2 := by
        simp [BraidClosure.mkR3]
      rw [hsq]
      exact Real.sqrt_sq (le_of_lt hc₀_pos)
    have hF1_0 : f6bF1 B_init θ = BraidClosure.mkR3 0 0 (-1) := by
      unfold f6bF1
      rw [hVel0, hH0, hL0]
      ext j
      fin_cases j <;> simp [BraidClosure.mkR3, c₀, hc₀_ne]
    have hBhor_0 : f6bBhor B_init θ = BraidClosure.mkR3 (-1) 0 0 := by
      unfold f6bBhor
      rw [hVel0, hH0]
      dsimp [c₀] at hc₀_ne ⊢
      ext j
      fin_cases j <;> simp [BraidClosure.mkR3, hc₀_ne]
    exact ⟨hCurve0, hF1_0, hBhor_0⟩

  have hDelta1_eq : frame6Delta1 = (3 / 14336 : ℝ) * Real.pi := by
    unfold frame6Delta1 frame6Delta2; ring
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hDcos_pos : 0 < Real.cos ((3 / 2) * frame6Delta1) - Real.cos ((7 / 4) * frame6Delta1) := by
    have h1 : 0 ≤ (3 / 2 : ℝ) * frame6Delta1 := by rw [hDelta1_eq]; linarith
    have h2 : (7 / 4 : ℝ) * frame6Delta1 ≤ Real.pi := by rw [hDelta1_eq]; linarith
    have h3 : (3 / 2 : ℝ) * frame6Delta1 < (7 / 4 : ℝ) * frame6Delta1 := by
      rw [hDelta1_eq]; linarith
    exact sub_pos.mpr (Real.cos_lt_cos_of_nonneg_of_le_pi h1 h2 h3)

  have hChi_sm : ContDiff ℝ (⊤ : ℕ∞) f6bChiCol := by
    unfold f6bChiCol
    exact hSymmSmooth.comp ((Real.contDiff_cos.sub contDiff_const).div_const _)
  have hChi_per : ∀ θ : ℝ, f6bChiCol (θ + 2 * Real.pi) = f6bChiCol θ := by
    intro θ; unfold f6bChiCol; rw [Real.cos_add_two_pi]
  have hChi_icc : ∀ θ : ℝ, 0 ≤ f6bChiCol θ ∧ f6bChiCol θ ≤ 1 :=
    fun θ => hSymmIcc _
  have hChi_zero : ∀ θ ∈ Set.Ioo ((7 / 4) * frame6Delta1) (2 * Real.pi - (7 / 4) * frame6Delta1),
      f6bChiCol θ = 0 := by
    intro θ hθ
    unfold f6bChiCol
    apply hSymmZero
    have hcos_lt : Real.cos θ < Real.cos ((7 / 4) * frame6Delta1) := by
      have h74_nn : 0 ≤ (7 / 4 : ℝ) * frame6Delta1 := by rw [hDelta1_eq]; linarith
      by_cases hle_pi : θ ≤ Real.pi
      · exact Real.cos_lt_cos_of_nonneg_of_le_pi h74_nn hle_pi hθ.1
      · have hgt_pi : Real.pi < θ := lt_of_not_ge hle_pi
        rw [← Real.cos_two_pi_sub θ]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi h74_nn (by linarith) (by linarith [hθ.2])
    exact le_of_lt (div_neg_of_neg_of_pos (sub_neg.mpr hcos_lt) hDcos_pos)
  have hChi_one : ∀ θ ∈ Set.Icc (-(3 / 2) * frame6Delta1) ((3 / 2) * frame6Delta1),
      f6bChiCol θ = 1 := by
    intro θ hθ
    unfold f6bChiCol
    apply hSymmOne
    have habs_le : |θ| ≤ (3 / 2) * frame6Delta1 := abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
    have h32_le_pi : (3 / 2 : ℝ) * frame6Delta1 ≤ Real.pi := by rw [hDelta1_eq]; linarith
    have hcos_ge : Real.cos ((3 / 2) * frame6Delta1) ≤ Real.cos θ := by
      rw [← Real.cos_abs θ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) h32_le_pi habs_le
    exact (le_div_iff₀ hDcos_pos).mpr (by linarith)

  refine ⟨hF1_sm, hBhor_sm, hFrame_orth, ?_⟩
  intro ρ₀ hρ₀
  rcases hρ₀ with ⟨hρ₀_pos, hρ₀_lt⟩
  let τ₁ := f6bTau1 B_init ρ₀

  have hR1_sm : ContDiff ℝ (⊤ : ℕ∞) (f6bR1 ρ₀) := by
    unfold f6bR1; exact contDiff_const.add (contDiff_const.mul hChi_sm)
  have hR2_sm : ContDiff ℝ (⊤ : ℕ∞) (f6bR2 ρ₀) := by
    unfold f6bR2; exact contDiff_const.add (contDiff_const.mul hChi_sm)
  have hR1_per : ∀ θ : ℝ, f6bR1 ρ₀ (θ + 2 * Real.pi) = f6bR1 ρ₀ θ := by
    intro θ; unfold f6bR1; rw [hChi_per θ]
  have hR2_per : ∀ θ : ℝ, f6bR2 ρ₀ (θ + 2 * Real.pi) = f6bR2 ρ₀ θ := by
    intro θ; unfold f6bR2; rw [hChi_per θ]
  have hR1_bounds : ∀ θ : ℝ, ρ₀ ≤ f6bR1 ρ₀ θ ∧ f6bR1 ρ₀ θ ≤ 3 / 128 := by
    intro θ
    unfold f6bR1
    obtain ⟨hc0, hc1⟩ := hChi_icc θ
    exact ⟨by nlinarith, by nlinarith⟩
  have hR2_bounds : ∀ θ : ℝ, ρ₀ ≤ f6bR2 ρ₀ θ ∧ f6bR2 ρ₀ θ ≤ 1 / 128 := by
    intro θ
    unfold f6bR2
    obtain ⟨hc0, hc1⟩ := hChi_icc θ
    exact ⟨by nlinarith, by nlinarith⟩

  have hTau1_sm : ContDiff ℝ (⊤ : ℕ∞) τ₁ := by
    dsimp [τ₁]
    unfold f6bTau1
    exact ((B_init.smooth.comp contDiff_fst).add
      (((hR1_sm.comp contDiff_fst).mul (contDiff_fst.comp contDiff_snd)).smul
        (hF1_sm.comp contDiff_fst))).add
      (((hR2_sm.comp contDiff_fst).mul (contDiff_snd.comp contDiff_snd)).smul
        (hBhor_sm.comp contDiff_fst))

  have hTau1_per : ∀ θ w, τ₁ (θ + 2 * Real.pi, w) = τ₁ (θ, w) := by
    intro θ w
    dsimp [τ₁]
    unfold f6bTau1
    dsimp only
    rw [B_init.periodic θ, hR1_per θ, hR2_per θ, hF1_per θ, hBhor_per θ]

  have hTau1_core : ∀ θ, τ₁ (θ, (0, 0)) = B_init.curve θ := by
    intro θ
    dsimp [τ₁]
    unfold f6bTau1
    simp

  have hCol_form : ∀ θ ∈ Set.Ioo (-Real.pi / 112) (Real.pi / 112), ∀ w : ℝ × ℝ,
      τ₁ (θ, w) = BraidClosure.mkR3
        (3 / 4 - f6bR2 ρ₀ θ * w.2)
        (1 / 16 + 7 * θ / (8 * Real.pi))
        (21 / 64 - f6bR1 ρ₀ θ * w.1) := by
    intro θ hθ w
    obtain ⟨hC, hF1_0, hBhor_0⟩ := hColCore θ hθ
    dsimp [τ₁]
    unfold f6bTau1
    dsimp only
    rw [hC, hF1_0, hBhor_0]
    ext j
    fin_cases j <;> simp [BraidClosure.mkR3] <;> ring

  
  have hCol_det : ∀ θ ∈ Set.Ioo (-Real.pi / 112) (Real.pi / 112), ∀ w ∈ openDisk2 1,
      let L := fderiv ℝ τ₁ (θ, w)
      0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1))) := by
    intro θ hθ w _hw
    let G : ℝ × (ℝ × ℝ) → R3 := fun p => mkR3CLM
      (3 / 4 - f6bR2 ρ₀ p.1 * p.2.2,
       ((1 / 16 : ℝ) + (7 / (8 * Real.pi)) * p.1,
        21 / 64 - f6bR1 ρ₀ p.1 * p.2.1))
    let U_col : Set (ℝ × (ℝ × ℝ)) := Set.Ioo (-Real.pi / 112) (Real.pi / 112) ×ˢ Set.univ
    have hU_open : IsOpen U_col := isOpen_Ioo.prod isOpen_univ
    have hp_mem : (θ, w) ∈ U_col := ⟨hθ, trivial⟩
    have hev : τ₁ =ᶠ[nhds (θ, w)] G := by
      refine Filter.eventuallyEq_of_mem (hU_open.mem_nhds hp_mem) ?_
      rintro ⟨t, u⟩ ⟨ht, _⟩
      rw [hCol_form t ht u]
      dsimp only [G]
      rw [hmkR3CLM]
      have hy_ring : 1 / 16 + 7 * t / (8 * Real.pi) =
          (1 / 16 : ℝ) + (7 / (8 * Real.pi)) * t := by ring
      rw [hy_ring]
    let D1 : ℝ := deriv (f6bR1 ρ₀) θ
    let D2 : ℝ := deriv (f6bR2 ρ₀) θ
    have hr1 : HasDerivAt (f6bR1 ρ₀) D1 θ :=
      (hR1_sm.differentiable (by simp) θ).hasDerivAt
    have hr2 : HasDerivAt (f6bR2 ρ₀) D2 θ :=
      (hR2_sm.differentiable (by simp) θ).hasDerivAt
    have hd_r1 := HasDerivAt.comp_hasFDerivAt (θ, w) hr1 fst3.hasFDerivAt
    have hd_r2 := HasDerivAt.comp_hasFDerivAt (θ, w) hr2 fst3.hasFDerivAt
    have hd_c0 := (hd_r2.mul (w2CLM.hasFDerivAt (x := (θ, w)))).const_sub (3 / 4 : ℝ)
    have hd_c1 :=
      ((fst3.hasFDerivAt (x := (θ, w))).const_mul (7 / (8 * Real.pi))).const_add (1 / 16 : ℝ)
    have hd_c2 := (hd_r1.mul (w1CLM.hasFDerivAt (x := (θ, w)))).const_sub (21 / 64 : ℝ)
    let L_tup := (-(f6bR2 ρ₀ θ • w2CLM + w.2 • (D2 • fst3))).prod
      (((7 / (8 * Real.pi) : ℝ) • fst3).prod (-(f6bR1 ρ₀ θ • w1CLM + w.1 • (D1 • fst3))))
    have hd_tup := hd_c0.prodMk (hd_c1.prodMk hd_c2)
    have hd_G := mkR3CLM.hasFDerivAt.comp (θ, w) hd_tup
    have hfderiv : fderiv ℝ τ₁ (θ, w) = mkR3CLM.comp L_tup := by
      rw [hev.fderiv_eq]
      exact hd_G.fderiv
    dsimp only
    rw [hfderiv]
    have hCol1 : (mkR3CLM.comp L_tup) (1, (0, 0)) =
        BraidClosure.mkR3 (-(w.2 * D2)) (7 / (8 * Real.pi)) (-(w.1 * D1)) := by
      ext j; fin_cases j <;> simp [mkR3CLM, L_tup, fst3, snd3, w1CLM, w2CLM, BraidClosure.mkR3]
    have hCol2 : (mkR3CLM.comp L_tup) (0, (1, 0)) =
        BraidClosure.mkR3 0 0 (-f6bR1 ρ₀ θ) := by
      ext j; fin_cases j <;> simp [mkR3CLM, L_tup, fst3, snd3, w1CLM, w2CLM, BraidClosure.mkR3]
    have hCol3 : (mkR3CLM.comp L_tup) (0, (0, 1)) =
        BraidClosure.mkR3 (-f6bR2 ρ₀ θ) 0 0 := by
      ext j; fin_cases j <;> simp [mkR3CLM, L_tup, fst3, snd3, w1CLM, w2CLM, BraidClosure.mkR3]
    rw [hCol1, hCol2, hCol3]
    have hdet_eq : det3Vec
        (BraidClosure.mkR3 (-(w.2 * D2)) (7 / (8 * Real.pi)) (-(w.1 * D1)))
        (BraidClosure.mkR3 0 0 (-f6bR1 ρ₀ θ))
        (BraidClosure.mkR3 (-f6bR2 ρ₀ θ) 0 0) =
        (7 / (8 * Real.pi)) * f6bR1 ρ₀ θ * f6bR2 ρ₀ θ := by
      unfold det3Vec
      simp only [BraidClosure.mkR3]
      norm_num
      ring
    rw [hdet_eq]
    have hr1_pos : 0 < f6bR1 ρ₀ θ := lt_of_lt_of_le hρ₀_pos (hR1_bounds θ).1
    have hr2_pos : 0 < f6bR2 ρ₀ θ := lt_of_lt_of_le hρ₀_pos (hR2_bounds θ).1
    positivity

  
  have hBeta_eq : ∀ θ ∈ Set.Icc (-(3 / 2) * frame6Delta1) ((3 / 2) * frame6Delta1),
      ∀ w ∈ openDisk2 1,
        τ₁ (θ, w) = frame6BetaBox (θ / frame6Delta1, (-3 / 4 + (1 / 8) * w.1, (1 / 8) * w.2)) := by
    intro θ hθ w hw
    have hθ_ioo : θ ∈ Set.Ioo (-Real.pi / 112) (Real.pi / 112) := by
      refine ⟨?_, ?_⟩
      · linarith [hθ.1, hDelta1_eq, hpi_pos]
      · linarith [hθ.2, hDelta1_eq, hpi_pos]
    rw [hCol_form θ hθ_ioo w]
    have hchi1 : f6bChiCol θ = 1 := hChi_one θ hθ
    have hr1_eq : f6bR1 ρ₀ θ = 3 / 128 := by unfold f6bR1; rw [hchi1]; ring
    have hr2_eq : f6bR2 ρ₀ θ = 1 / 128 := by unfold f6bR2; rw [hchi1]; ring
    rw [hr1_eq, hr2_eq]
    change w.1 ^ 2 + w.2 ^ 2 < (1 : ℝ) ^ 2 at hw
    have hw1_lt : w.1 < 1 := by nlinarith [sq_nonneg w.2, sq_nonneg (w.1 - 1)]
    have hchi_box : symmStep ((-3 / 4 + (1 / 8) * w.1) + 1 / 2) = 0 :=
      hSymmZero _ (by linarith)
    unfold frame6BetaBox
    dsimp only
    rw [hchi_box]
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
    ext j
    fin_cases j <;> simp [BraidClosure.mkR3, frame6Delta1, frame6Delta2]
    · ring
    · field_simp [hpi_ne]; ring
    · ring

  have hBeta_nonre : ∀ θ : ℝ, (3 / 2) * frame6Delta1 ≤ |θ| → |θ| < Real.pi / 112 →
      ∀ w ∈ openDisk2 1,
        τ₁ (θ, ((1 / 2) * w.1, (1 / 2) * w.2)) ∉
          frame6BetaBox '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
            (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))) := by
    intro θ hθ_lo hθ_hi w hw hmem
    have hθ_ioo : θ ∈ Set.Ioo (-Real.pi / 112) (Real.pi / 112) := by
      have hab := abs_lt.mp hθ_hi
      exact ⟨by linarith [hab.1], hab.2⟩
    rw [hCol_form θ hθ_ioo ((1 / 2) * w.1, (1 / 2) * w.2)] at hmem
    rcases hmem with ⟨⟨u, v, zb⟩, ⟨hu, hv, hzb⟩, heq⟩
    change u ∈ Set.Icc (-5 / 4 : ℝ) (5 / 4) at hu
    change v ∈ Set.Icc (-7 / 8 : ℝ) (7 / 8) at hv
    change zb ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) at hzb
    change w.1 ^ 2 + w.2 ^ 2 < (1 : ℝ) ^ 2 at hw
    have hw1_lo : -1 < w.1 := by nlinarith [sq_nonneg w.2, sq_nonneg (w.1 + 1)]
    have hw1_hi : w.1 < 1 := by nlinarith [sq_nonneg w.2, sq_nonneg (w.1 - 1)]
    obtain ⟨hr1_lo, hr1_hi⟩ := hR1_bounds θ
    have hz_eq : (frame6BetaBox (u, (v, zb))) 2 =
        21 / 64 - f6bR1 ρ₀ θ * ((1 / 2) * w.1) := by
      have h := congr_arg (fun p : R3 => p 2) heq
      simpa [BraidClosure.mkR3] using h
    have hz_lhs : (frame6BetaBox (u, (v, zb))) 2 = (3 / 16 : ℝ) * (1 - v) := by
      unfold frame6BetaBox; simp [BraidClosure.mkR3]
    rw [hz_lhs] at hz_eq
    have hv_lt : v + 1 / 2 ≤ 0 := by nlinarith
    have hchi0 : symmStep (v + 1 / 2) = 0 := hSymmZero _ hv_lt
    have hy_eq : (frame6BetaBox (u, (v, zb))) 1 =
        1 / 16 + 7 * θ / (8 * Real.pi) := by
      have h := congr_arg (fun p : R3 => p 1) heq
      simpa [BraidClosure.mkR3] using h
    have hy_lhs : (frame6BetaBox (u, (v, zb))) 1 =
        1 / 16 + (3 / 16384 : ℝ) * u := by
      unfold frame6BetaBox
      dsimp only
      rw [hchi0]
      simp only [BraidClosure.mkR3, frame6Delta2]
      norm_num
    rw [hy_lhs] at hy_eq
    have hoff_eq : 7 * θ / (8 * Real.pi) = (3 / 16384 : ℝ) * u := by linarith
    have hu_abs : |u| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
    have habs_rhs : |(3 / 16384 : ℝ) * u| ≤ 15 / 65536 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 16384)]
      linarith
    have habs_lhs : (18 / 65536 : ℝ) ≤ |7 * θ / (8 * Real.pi)| := by
      have hrew : 7 * θ / (8 * Real.pi) = (7 / (8 * Real.pi)) * θ := by ring
      rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 7 / (8 * Real.pi))]
      have hmul : (7 / (8 * Real.pi)) * ((3 / 2) * frame6Delta1) ≤
          (7 / (8 * Real.pi)) * |θ| :=
        mul_le_mul_of_nonneg_left hθ_lo (by positivity)
      have hval : (7 / (8 * Real.pi)) * ((3 / 2) * frame6Delta1) = 18 / 65536 := by
        rw [hDelta1_eq]
        field_simp [ne_of_gt hpi_pos]
        ring
      linarith
    have habs_eq : |7 * θ / (8 * Real.pi)| = |(3 / 16384 : ℝ) * u| :=
      congr_arg abs hoff_eq
    linarith

  exact ⟨hTau1_sm, hTau1_per, hTau1_core, hChi_zero, hCol_form, hCol_det, hBeta_eq, hBeta_nonre⟩


theorem f6b_isotropic_arc_tube_shrinking : ∀ (K : Knot) (F₁ F₂ : ℝ → R3) (a b : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) F₁ →
      ContDiff ℝ (⊤ : ℕ∞) F₂ →
      (∀ θ : ℝ, 0 < det3Vec (deriv K.curve θ) (F₁ θ) (F₂ θ)) →
      0 < a → a ≤ b → b < 2 * Real.pi →
      let Ψ : ℝ × (ℝ × ℝ) → R3 := fun p => K.curve p.1 + p.2.1 • F₁ p.1 + p.2.2 • F₂ p.1
      ∃ r_emb : ℝ,
        0 < r_emb ∧
        Set.InjOn Ψ (Set.prod (Set.Icc a b) (openDisk2 r_emb)) ∧
        ∀ θ ∈ Set.Icc a b, ∀ u ∈ openDisk2 r_emb,
          let L := fderiv ℝ Ψ (θ, u)
          0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1))) :=
by
  intro K F₁ F₂ a b hF₁ hF₂ hDet ha hab hb Ψ
  
  obtain ⟨hdK, hsmK'⟩ := contDiff_infty_iff_deriv.mp K.smooth
  obtain ⟨hdK', hsmK''⟩ := contDiff_infty_iff_deriv.mp hsmK'
  obtain ⟨hdF₁, hsmF₁'⟩ := contDiff_infty_iff_deriv.mp hF₁
  obtain ⟨hdF₂, hsmF₂'⟩ := contDiff_infty_iff_deriv.mp hF₂
  let I : Set ℝ := Set.Icc a b
  have hI_compact : IsCompact I := isCompact_Icc
  have hI_ne : I.Nonempty := ⟨a, le_rfl, hab⟩
  have hI_conv : Convex ℝ I := convex_Icc a b
  
  let π₀ : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let π₁ : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let π₂ : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let J₀ : ℝ → ℝ := fun θ => det3Vec (deriv K.curve θ) (F₁ θ) (F₂ θ)
  let A₁ : ℝ → ℝ := fun θ => det3Vec (deriv F₁ θ) (F₁ θ) (F₂ θ)
  let A₂ : ℝ → ℝ := fun θ => det3Vec (deriv F₂ θ) (F₁ θ) (F₂ θ)
  have hJac_eq : ∀ (θ : ℝ) (u : ℝ × ℝ),
      let L := fderiv ℝ Ψ (θ, u)
      det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1))) =
        J₀ θ + u.1 * A₁ θ + u.2 * A₂ θ := by
    intro θ u
    have hd0 : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => K.curve p.1)
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv K.curve θ)).comp π₀) (θ, u) :=
      (hdK θ).hasDerivAt.hasFDerivAt.comp (θ, u) π₀.hasFDerivAt
    have hd1 : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => F₁ p.1)
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv F₁ θ)).comp π₀) (θ, u) :=
      (hdF₁ θ).hasDerivAt.hasFDerivAt.comp (θ, u) π₀.hasFDerivAt
    have hd2 : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => F₂ p.1)
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv F₂ θ)).comp π₀) (θ, u) :=
      (hdF₂ θ).hasDerivAt.hasFDerivAt.comp (θ, u) π₀.hasFDerivAt
    have hs1 : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => p.2.1 • F₁ p.1)
        (π₁ (θ, u) • ((ContinuousLinearMap.toSpanSingleton ℝ (deriv F₁ θ)).comp π₀) +
          π₁.smulRight (F₁ θ)) (θ, u) :=
      (π₁.hasFDerivAt (x := (θ, u))).fun_smul hd1
    have hs2 : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => p.2.2 • F₂ p.1)
        (π₂ (θ, u) • ((ContinuousLinearMap.toSpanSingleton ℝ (deriv F₂ θ)).comp π₀) +
          π₂.smulRight (F₂ θ)) (θ, u) :=
      (π₂.hasFDerivAt (x := (θ, u))).fun_smul hd2
    have hΨ_fd : HasFDerivAt Ψ
        (((ContinuousLinearMap.toSpanSingleton ℝ (deriv K.curve θ)).comp π₀ +
            (π₁ (θ, u) • ((ContinuousLinearMap.toSpanSingleton ℝ (deriv F₁ θ)).comp π₀) +
              π₁.smulRight (F₁ θ))) +
          (π₂ (θ, u) • ((ContinuousLinearMap.toSpanSingleton ℝ (deriv F₂ θ)).comp π₀) +
            π₂.smulRight (F₂ θ))) (θ, u) :=
      (hd0.add hs1).add hs2
    dsimp only
    rw [hΨ_fd.fderiv]
    have hL1 : (((ContinuousLinearMap.toSpanSingleton ℝ (deriv K.curve θ)).comp π₀ +
            (π₁ (θ, u) • ((ContinuousLinearMap.toSpanSingleton ℝ (deriv F₁ θ)).comp π₀) +
              π₁.smulRight (F₁ θ))) +
          (π₂ (θ, u) • ((ContinuousLinearMap.toSpanSingleton ℝ (deriv F₂ θ)).comp π₀) +
            π₂.smulRight (F₂ θ))) (1, (0, 0)) =
        deriv K.curve θ + u.1 • deriv F₁ θ + u.2 • deriv F₂ θ := by
      simp [π₀, π₁, π₂, ContinuousLinearMap.toSpanSingleton_apply]
    have hL2 : (((ContinuousLinearMap.toSpanSingleton ℝ (deriv K.curve θ)).comp π₀ +
            (π₁ (θ, u) • ((ContinuousLinearMap.toSpanSingleton ℝ (deriv F₁ θ)).comp π₀) +
              π₁.smulRight (F₁ θ))) +
          (π₂ (θ, u) • ((ContinuousLinearMap.toSpanSingleton ℝ (deriv F₂ θ)).comp π₀) +
            π₂.smulRight (F₂ θ))) (0, (1, 0)) = F₁ θ := by
      simp [π₀, π₁, π₂, ContinuousLinearMap.toSpanSingleton_apply]
    have hL3 : (((ContinuousLinearMap.toSpanSingleton ℝ (deriv K.curve θ)).comp π₀ +
            (π₁ (θ, u) • ((ContinuousLinearMap.toSpanSingleton ℝ (deriv F₁ θ)).comp π₀) +
              π₁.smulRight (F₁ θ))) +
          (π₂ (θ, u) • ((ContinuousLinearMap.toSpanSingleton ℝ (deriv F₂ θ)).comp π₀) +
            π₂.smulRight (F₂ θ))) (0, (0, 1)) = F₂ θ := by
      simp [π₀, π₁, π₂, ContinuousLinearMap.toSpanSingleton_apply]
    rw [hL1, hL2, hL3]
    dsimp only [J₀, A₁, A₂]
    unfold det3Vec
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  
  have hContDet : ∀ {U V W : ℝ → R3}, Continuous U → Continuous V → Continuous W →
      Continuous (fun θ => det3Vec (U θ) (V θ) (W θ)) := by
    intro U V W hU hV hW
    have hc : ∀ (G : ℝ → R3), Continuous G → ∀ i : Fin 3, Continuous (fun θ => G θ i) :=
      fun G hG i => (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).continuous.comp hG
    unfold det3Vec
    exact (((hc U hU 0).mul (((hc V hV 1).mul (hc W hW 2)).sub ((hc V hV 2).mul (hc W hW 1)))).sub
      ((hc U hU 1).mul (((hc V hV 0).mul (hc W hW 2)).sub ((hc V hV 2).mul (hc W hW 0))))).add
      ((hc U hU 2).mul (((hc V hV 0).mul (hc W hW 1)).sub ((hc V hV 1).mul (hc W hW 0))))
  have hJ₀_cont : Continuous J₀ := hContDet hsmK'.continuous hF₁.continuous hF₂.continuous
  have hA₁_cont : Continuous A₁ := hContDet hsmF₁'.continuous hF₁.continuous hF₂.continuous
  have hA₂_cont : Continuous A₂ := hContDet hsmF₂'.continuous hF₁.continuous hF₂.continuous
  obtain ⟨θ_min, _, hθ_min⟩ := hI_compact.exists_isMinOn hI_ne hJ₀_cont.continuousOn
  let c_J : ℝ := J₀ θ_min
  have hcJ_pos : 0 < c_J := hDet θ_min
  have hcJ_le : ∀ θ ∈ I, c_J ≤ J₀ θ := isMinOn_iff.mp hθ_min
  let gF : ℝ → ℝ := fun θ => ‖F₁ θ‖ + ‖F₂ θ‖ + 1
  have hgF_cont : Continuous gF :=
    ((hF₁.continuous.norm).add (hF₂.continuous.norm)).add continuous_const
  obtain ⟨θ_F, _, hθ_F⟩ := hI_compact.exists_isMaxOn hI_ne hgF_cont.continuousOn
  let M_F : ℝ := gF θ_F
  have hMF_pos : 0 < M_F := by
    dsimp [M_F, gF]
    linarith [norm_nonneg (F₁ θ_F), norm_nonneg (F₂ θ_F)]
  have hMF_le : ∀ θ ∈ I, ‖F₁ θ‖ ≤ M_F ∧ ‖F₂ θ‖ ≤ M_F := by
    intro θ hθ
    have h := isMaxOn_iff.mp hθ_F θ hθ
    dsimp [M_F, gF] at h ⊢
    exact ⟨by linarith [norm_nonneg (F₂ θ)], by linarith [norm_nonneg (F₁ θ)]⟩
  let gA : ℝ → ℝ := fun θ => |A₁ θ| + |A₂ θ| + 1
  have hgA_cont : Continuous gA :=
    ((hA₁_cont.abs).add (hA₂_cont.abs)).add continuous_const
  obtain ⟨θ_A, _, hθ_A⟩ := hI_compact.exists_isMaxOn hI_ne hgA_cont.continuousOn
  let M_A : ℝ := gA θ_A
  have hMA_pos : 0 < M_A := by
    dsimp [M_A, gA]
    linarith [abs_nonneg (A₁ θ_A), abs_nonneg (A₂ θ_A)]
  have hMA_le : ∀ θ ∈ I, |A₁ θ| + |A₂ θ| ≤ M_A := by
    intro θ hθ
    have h := isMaxOn_iff.mp hθ_A θ hθ
    dsimp [M_A, gA] at h ⊢
    linarith
  
  have hCoord : ∀ (v : R3) (i : Fin 3), |v i| ≤ ‖v‖ :=
    fun v i => by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have hDet_ub : ∀ (x : R3) (θ : ℝ), θ ∈ I → |det3Vec x (F₁ θ) (F₂ θ)| ≤ 6 * M_F ^ 2 * ‖x‖ := by
    intro x θ hθ
    obtain ⟨hF1_n, hF2_n⟩ := hMF_le θ hθ
    have htriple : ∀ u v w : ℝ, |u| ≤ ‖x‖ → |v| ≤ M_F → |w| ≤ M_F →
        |u * v * w| ≤ M_F ^ 2 * ‖x‖ := by
      intro u v w hu hv hw
      rw [abs_mul, abs_mul]
      have huv : |u| * |v| ≤ ‖x‖ * M_F :=
        mul_le_mul hu hv (abs_nonneg v) (norm_nonneg x)
      have huvw : |u| * |v| * |w| ≤ (‖x‖ * M_F) * M_F :=
        mul_le_mul huv hw (abs_nonneg w) (mul_nonneg (norm_nonneg x) hMF_pos.le)
      linarith [show (‖x‖ * M_F) * M_F = M_F ^ 2 * ‖x‖ by ring]
    have hx : ∀ i : Fin 3, |x i| ≤ ‖x‖ := fun i => hCoord x i
    have ha' : ∀ j : Fin 3, |F₁ θ j| ≤ M_F := fun j => (hCoord (F₁ θ) j).trans hF1_n
    have hb' : ∀ k : Fin 3, |F₂ θ k| ≤ M_F := fun k => (hCoord (F₂ θ) k).trans hF2_n
    have hdecomp : det3Vec x (F₁ θ) (F₂ θ) =
        ((x 0 * F₁ θ 1 * F₂ θ 2) + -(x 0 * F₁ θ 2 * F₂ θ 1)) +
        ((-(x 1 * F₁ θ 0 * F₂ θ 2) + (x 1 * F₁ θ 2 * F₂ θ 0)) +
         ((x 2 * F₁ θ 0 * F₂ θ 1) + -(x 2 * F₁ θ 1 * F₂ θ 0))) := by
      unfold det3Vec; ring
    rw [hdecomp]
    have ht1 := htriple (x 0) (F₁ θ 1) (F₂ θ 2) (hx 0) (ha' 1) (hb' 2)
    have ht2 := htriple (x 0) (F₁ θ 2) (F₂ θ 1) (hx 0) (ha' 2) (hb' 1)
    have ht3 := htriple (x 1) (F₁ θ 0) (F₂ θ 2) (hx 1) (ha' 0) (hb' 2)
    have ht4 := htriple (x 1) (F₁ θ 2) (F₂ θ 0) (hx 1) (ha' 2) (hb' 0)
    have ht5 := htriple (x 2) (F₁ θ 0) (F₂ θ 1) (hx 2) (ha' 0) (hb' 1)
    have ht6 := htriple (x 2) (F₁ θ 1) (F₂ θ 0) (hx 2) (ha' 1) (hb' 0)
    have h12 : |(x 0 * F₁ θ 1 * F₂ θ 2) + -(x 0 * F₁ θ 2 * F₂ θ 1)| ≤ 2 * (M_F ^ 2 * ‖x‖) := by
      have := abs_add_le (x 0 * F₁ θ 1 * F₂ θ 2) (-(x 0 * F₁ θ 2 * F₂ θ 1))
      rw [abs_neg] at this; linarith
    have h34 : |-(x 1 * F₁ θ 0 * F₂ θ 2) + (x 1 * F₁ θ 2 * F₂ θ 0)| ≤ 2 * (M_F ^ 2 * ‖x‖) := by
      have := abs_add_le (-(x 1 * F₁ θ 0 * F₂ θ 2)) (x 1 * F₁ θ 2 * F₂ θ 0)
      rw [abs_neg] at this; linarith
    have h56 : |(x 2 * F₁ θ 0 * F₂ θ 1) + -(x 2 * F₁ θ 1 * F₂ θ 0)| ≤ 2 * (M_F ^ 2 * ‖x‖) := by
      have := abs_add_le (x 2 * F₁ θ 0 * F₂ θ 1) (-(x 2 * F₁ θ 1 * F₂ θ 0))
      rw [abs_neg] at this; linarith
    have h3456 := abs_add_le (-(x 1 * F₁ θ 0 * F₂ θ 2) + (x 1 * F₁ θ 2 * F₂ θ 0))
      ((x 2 * F₁ θ 0 * F₂ θ 1) + -(x 2 * F₁ θ 1 * F₂ θ 0))
    have hall := abs_add_le ((x 0 * F₁ θ 1 * F₂ θ 2) + -(x 0 * F₁ θ 2 * F₂ θ 1))
      ((-(x 1 * F₁ θ 0 * F₂ θ 2) + (x 1 * F₁ θ 2 * F₂ θ 0)) +
       ((x 2 * F₁ θ 0 * F₂ θ 1) + -(x 2 * F₁ θ 1 * F₂ θ 0)))
    linarith
  
  let r_jac : ℝ := c_J / (2 * M_A)
  have hrjac_pos : 0 < r_jac := div_pos hcJ_pos (by positivity)
  have hrjac_mul : r_jac * M_A = c_J / 2 := by
    dsimp [r_jac]
    have hne : M_A ≠ 0 := ne_of_gt hMA_pos
    field_simp
  have hJac_pos : ∀ θ ∈ I, ∀ u ∈ openDisk2 r_jac,
      let L := fderiv ℝ Ψ (θ, u)
      0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1))) := by
    intro θ hθ u hu
    change u.1 ^ 2 + u.2 ^ 2 < r_jac ^ 2 at hu
    have hu1 : |u.1| < r_jac := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    have hu2 : |u.2| < r_jac := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    have h1 : -r_jac * |A₁ θ| ≤ u.1 * A₁ θ := by
      have habs : -( |u.1| * |A₁ θ| ) ≤ u.1 * A₁ θ := by
        rw [← abs_mul]; exact neg_abs_le _
      nlinarith [abs_nonneg (A₁ θ)]
    have h2 : -r_jac * |A₂ θ| ≤ u.2 * A₂ θ := by
      have habs : -( |u.2| * |A₂ θ| ) ≤ u.2 * A₂ θ := by
        rw [← abs_mul]; exact neg_abs_le _
      nlinarith [abs_nonneg (A₂ θ)]
    dsimp only
    rw [hJac_eq θ u]
    have hcJ_θ := hcJ_le θ hθ
    have hMA_θ := hMA_le θ hθ
    nlinarith [hrjac_pos, hrjac_mul, hcJ_pos]
  
  let gK2 : ℝ → ℝ := fun τ => ‖deriv (deriv K.curve) τ‖ + 1
  have hgK2_cont : Continuous gK2 := (hsmK''.continuous.norm).add continuous_const
  obtain ⟨τ_K, _, hτ_K⟩ := hI_compact.exists_isMaxOn hI_ne hgK2_cont.continuousOn
  let M_K2 : ℝ := gK2 τ_K
  have hMK2_pos : 0 < M_K2 := by
    dsimp [M_K2, gK2]; linarith [norm_nonneg (deriv (deriv K.curve) τ_K)]
  have hMK2_le : ∀ τ ∈ I, ‖deriv (deriv K.curve) τ‖ ≤ M_K2 := by
    intro τ hτ
    have h := isMaxOn_iff.mp hτ_K τ hτ
    dsimp [M_K2, gK2] at h ⊢; linarith
  let gFd : ℝ → ℝ := fun τ => ‖deriv F₁ τ‖ + ‖deriv F₂ τ‖ + 1
  have hgFd_cont : Continuous gFd :=
    ((hsmF₁'.continuous.norm).add (hsmF₂'.continuous.norm)).add continuous_const
  obtain ⟨τ_F, _, hτ_F⟩ := hI_compact.exists_isMaxOn hI_ne hgFd_cont.continuousOn
  let M_Fd : ℝ := gFd τ_F
  have hMFd_pos : 0 < M_Fd := by
    dsimp [M_Fd, gFd]; linarith [norm_nonneg (deriv F₁ τ_F), norm_nonneg (deriv F₂ τ_F)]
  have hMFd_le : ∀ τ ∈ I, ‖deriv F₁ τ‖ ≤ M_Fd ∧ ‖deriv F₂ τ‖ ≤ M_Fd := by
    intro τ hτ
    have h := isMaxOn_iff.mp hτ_F τ hτ
    dsimp [M_Fd, gFd] at h ⊢
    exact ⟨by linarith [norm_nonneg (deriv F₂ τ)], by linarith [norm_nonneg (deriv F₁ τ)]⟩
  have hLipF₁ : ∀ θ₁ ∈ I, ∀ θ₂ ∈ I, ‖F₁ θ₂ - F₁ θ₁‖ ≤ M_Fd * |θ₂ - θ₁| := by
    intro θ₁ hθ₁ θ₂ hθ₂
    simpa [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le
        (fun τ _ => hdF₁ τ) (fun τ hτ => (hMFd_le τ hτ).1) hI_conv hθ₁ hθ₂
  have hLipF₂ : ∀ θ₁ ∈ I, ∀ θ₂ ∈ I, ‖F₂ θ₂ - F₂ θ₁‖ ≤ M_Fd * |θ₂ - θ₁| := by
    intro θ₁ hθ₁ θ₂ hθ₂
    simpa [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le
        (fun τ _ => hdF₂ τ) (fun τ hτ => (hMFd_le τ hτ).2) hI_conv hθ₁ hθ₂
  have hTaylorK : ∀ θ₁ ∈ I, ∀ θ₂ ∈ I,
      ‖K.curve θ₂ - K.curve θ₁ - (θ₂ - θ₁) • deriv K.curve θ₁‖ ≤ M_K2 * (θ₂ - θ₁) ^ 2 := by
    intro θ₁ hθ₁ θ₂ hθ₂
    let S : Set ℝ := Set.uIcc θ₁ θ₂
    have hS_conv : Convex ℝ S := convex_uIcc θ₁ θ₂
    have hS_sub : S ⊆ I := Set.uIcc_subset_Icc hθ₁ hθ₂
    let g : ℝ → R3 := fun τ => K.curve τ - (τ - θ₁) • deriv K.curve θ₁
    have hg_deriv : ∀ τ ∈ S, HasDerivWithinAt g (deriv K.curve τ - deriv K.curve θ₁) S τ := by
      intro τ _
      have h1 : HasDerivAt K.curve (deriv K.curve τ) τ := (hdK τ).hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => (t - θ₁) • deriv K.curve θ₁)
          (((1 : ℝ) - 0) • deriv K.curve θ₁) τ :=
        ((hasDerivAt_id τ).sub (hasDerivAt_const τ θ₁)).smul_const (deriv K.curve θ₁)
      rw [sub_zero, one_smul] at h2
      exact (h1.sub h2).hasDerivWithinAt
    have hg'_bound : ∀ τ ∈ S, ‖deriv K.curve τ - deriv K.curve θ₁‖ ≤ M_K2 * |θ₂ - θ₁| := by
      intro τ hτ
      have hmvt : ‖deriv K.curve τ - deriv K.curve θ₁‖ ≤ M_K2 * |τ - θ₁| := by
        simpa [Real.norm_eq_abs] using
          Convex.norm_image_sub_le_of_norm_deriv_le
            (fun t _ => hdK' t) (fun t ht => hMK2_le t ht) hI_conv hθ₁ (hS_sub hτ)
      have hdist : |τ - θ₁| ≤ |θ₂ - θ₁| := by
        rcases Set.mem_uIcc.mp hτ with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      exact hmvt.trans (mul_le_mul_of_nonneg_left hdist hMK2_pos.le)
    have hmvt2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hg_deriv hg'_bound hS_conv Set.left_mem_uIcc Set.right_mem_uIcc
    rw [Real.norm_eq_abs] at hmvt2
    have hg_eq : g θ₂ - g θ₁ = K.curve θ₂ - K.curve θ₁ - (θ₂ - θ₁) • deriv K.curve θ₁ := by
      dsimp [g]
      ext i
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hrhs : (M_K2 * |θ₂ - θ₁|) * |θ₂ - θ₁| = M_K2 * (θ₂ - θ₁) ^ 2 := by
      calc (M_K2 * |θ₂ - θ₁|) * |θ₂ - θ₁| = M_K2 * |θ₂ - θ₁| ^ 2 := by ring
        _ = M_K2 * (θ₂ - θ₁) ^ 2 := by rw [sq_abs]
    rwa [hg_eq, hrhs] at hmvt2
  
  let δ₁ : ℝ := c_J / (24 * M_F ^ 2 * M_K2)
  have hδ₁_pos : 0 < δ₁ := div_pos hcJ_pos (by positivity)
  have hδ₁_mul : δ₁ * (24 * M_F ^ 2 * M_K2) = c_J :=
    div_mul_cancel₀ c_J (ne_of_gt (by positivity))
  let K_far : Set (ℝ × ℝ) := (Set.prod I I) ∩ {q : ℝ × ℝ | δ₁ ≤ |q.2 - q.1|}
  have hKfar_compact : IsCompact K_far := by
    refine (hI_compact.prod hI_compact).of_isClosed_subset ?_ Set.inter_subset_left
    exact (isClosed_Icc.prod isClosed_Icc).inter
      (isClosed_le continuous_const (continuous_snd.sub continuous_fst).abs)
  have hFar_ex : ∃ c_far : ℝ, 0 < c_far ∧
      ∀ θ₁ ∈ I, ∀ θ₂ ∈ I, δ₁ ≤ |θ₂ - θ₁| → c_far ≤ ‖K.curve θ₂ - K.curve θ₁‖ := by
    by_cases hKne : K_far.Nonempty
    · let f_ch : ℝ × ℝ → ℝ := fun q => ‖K.curve q.2 - K.curve q.1‖
      have hf_cont : Continuous f_ch :=
        ((K.smooth.continuous.comp continuous_snd).sub
          (K.smooth.continuous.comp continuous_fst)).norm
      obtain ⟨⟨t₁, t₂⟩, hq_mem, hq_min⟩ :=
        hKfar_compact.exists_isMinOn hKne hf_cont.continuousOn
      rcases hq_mem with ⟨⟨ht₁, ht₂⟩, hδ_t⟩
      let c_far : ℝ := f_ch (t₁, t₂)
      have hcfar_pos : 0 < c_far := by
        dsimp [c_far, f_ch]
        rw [norm_pos_iff, sub_ne_zero]
        intro heq
        have ht₁_ico : t₁ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
        have ht₂_ico : t₂ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
        have hteq : t₂ = t₁ := K.injOn ht₂_ico ht₁_ico heq
        change δ₁ ≤ |t₂ - t₁| at hδ_t
        rw [hteq, sub_self, abs_zero] at hδ_t
        linarith
      refine ⟨c_far, hcfar_pos, ?_⟩
      intro θ₁ hθ₁ θ₂ hθ₂ hδ
      exact isMinOn_iff.mp hq_min (θ₁, θ₂) ⟨⟨hθ₁, hθ₂⟩, hδ⟩
    · refine ⟨1, one_pos, ?_⟩
      intro θ₁ hθ₁ θ₂ hθ₂ hδ
      exact False.elim (hKne ⟨(θ₁, θ₂), ⟨⟨hθ₁, hθ₂⟩, hδ⟩⟩)
  obtain ⟨c_far, hcfar_pos, hFar⟩ := hFar_ex
  
  let r_cram : ℝ := c_J / (48 * M_F ^ 2 * M_Fd)
  let r_ch : ℝ := c_far / (8 * M_F)
  have hrcram_pos : 0 < r_cram := div_pos hcJ_pos (by positivity)
  have hrch_pos : 0 < r_ch := div_pos hcfar_pos (by positivity)
  let r_emb : ℝ := min r_jac (min r_cram r_ch)
  have hremb_pos : 0 < r_emb := lt_min hrjac_pos (lt_min hrcram_pos hrch_pos)
  have hremb_jac : r_emb ≤ r_jac := min_le_left _ _
  have hremb_cram : r_emb * (48 * M_F ^ 2 * M_Fd) ≤ c_J := by
    have hle : r_emb ≤ r_cram := (min_le_right _ _).trans (min_le_left _ _)
    exact (le_div_iff₀ (by positivity)).mp hle
  have hremb_ch : r_emb * (8 * M_F) ≤ c_far := by
    have hle : r_emb ≤ r_ch := (min_le_right _ _).trans (min_le_right _ _)
    exact (le_div_iff₀ (by positivity)).mp hle
  have hw_abs : ∀ w ∈ openDisk2 r_emb, |w.1| < r_emb ∧ |w.2| < r_emb := by
    intro w hw
    change w.1 ^ 2 + w.2 ^ 2 < r_emb ^ 2 at hw
    exact ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩,
           abs_lt.mpr ⟨by nlinarith, by nlinarith⟩⟩
  refine ⟨r_emb, hremb_pos, ?_, ?_⟩
  · 
    rintro ⟨θ₁, u⟩ ⟨hθ₁, hu⟩ ⟨θ₂, v⟩ ⟨hθ₂, hv⟩ heq
    change θ₁ ∈ I at hθ₁
    change θ₂ ∈ I at hθ₂
    change u ∈ openDisk2 r_emb at hu
    change v ∈ openDisk2 r_emb at hv
    obtain ⟨hu1, hu2⟩ := hw_abs u hu
    obtain ⟨hv1, hv2⟩ := hw_abs v hv
    obtain ⟨hF1_1, hF2_1⟩ := hMF_le θ₁ hθ₁
    obtain ⟨hF1_2, hF2_2⟩ := hMF_le θ₂ hθ₂
    by_cases h_far : δ₁ ≤ |θ₂ - θ₁|
    · 
      have h_chord_eq : K.curve θ₂ - K.curve θ₁ =
          (u.1 • F₁ θ₁ + u.2 • F₂ θ₁) - (v.1 • F₁ θ₂ + v.2 • F₂ θ₂) := by
        have hsub : Ψ (θ₂, v) - Ψ (θ₁, u) = 0 := sub_eq_zero.mpr heq.symm
        dsimp [Ψ] at hsub
        ext i
        have hi := congr_arg (fun w : R3 => w i) hsub
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hi ⊢
        linarith
      have h_ub : ‖K.curve θ₂ - K.curve θ₁‖ ≤ 4 * M_F * r_emb := by
        rw [h_chord_eq]
        have hsm1 : ‖u.1 • F₁ θ₁‖ ≤ r_emb * M_F := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul hu1.le hF1_1 (norm_nonneg _) hremb_pos.le
        have hsm2 : ‖u.2 • F₂ θ₁‖ ≤ r_emb * M_F := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul hu2.le hF2_1 (norm_nonneg _) hremb_pos.le
        have hsm3 : ‖v.1 • F₁ θ₂‖ ≤ r_emb * M_F := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul hv1.le hF1_2 (norm_nonneg _) hremb_pos.le
        have hsm4 : ‖v.2 • F₂ θ₂‖ ≤ r_emb * M_F := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul hv2.le hF2_2 (norm_nonneg _) hremb_pos.le
        have h12 := norm_add_le (u.1 • F₁ θ₁) (u.2 • F₂ θ₁)
        have h34 := norm_add_le (v.1 • F₁ θ₂) (v.2 • F₂ θ₂)
        have hdiff := norm_sub_le (u.1 • F₁ θ₁ + u.2 • F₂ θ₁) (v.1 • F₁ θ₂ + v.2 • F₂ θ₂)
        linarith
      have h_lb := hFar θ₁ hθ₁ θ₂ hθ₂ h_far
      linarith [hcfar_pos, hremb_ch]
    · 
      have h_near : |θ₂ - θ₁| < δ₁ := not_le.mp h_far
      let dθ : ℝ := θ₂ - θ₁
      let R_K : R3 := K.curve θ₂ - K.curve θ₁ - dθ • deriv K.curve θ₁
      let W : R3 := dθ • deriv K.curve θ₁ + (v.1 - u.1) • F₁ θ₁ + (v.2 - u.2) • F₂ θ₁
      let W_rhs : R3 := -(R_K + v.1 • (F₁ θ₂ - F₁ θ₁) + v.2 • (F₂ θ₂ - F₂ θ₁))
      have hW_eq : W = W_rhs := by
        have hsub : Ψ (θ₂, v) - Ψ (θ₁, u) = 0 := sub_eq_zero.mpr heq.symm
        dsimp [Ψ] at hsub
        ext i
        have hi := congr_arg (fun w : R3 => w i) hsub
        dsimp [W, W_rhs, R_K, dθ]
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
          PiLp.zero_apply, smul_eq_mul] at hi ⊢
        linarith
      have hRK_bd : ‖R_K‖ ≤ M_K2 * |dθ| ^ 2 := by
        simpa [R_K, dθ, sq_abs] using hTaylorK θ₁ hθ₁ θ₂ hθ₂
      have hDF1_bd : ‖F₁ θ₂ - F₁ θ₁‖ ≤ M_Fd * |dθ| := hLipF₁ θ₁ hθ₁ θ₂ hθ₂
      have hDF2_bd : ‖F₂ θ₂ - F₂ θ₁‖ ≤ M_Fd * |dθ| := hLipF₂ θ₁ hθ₁ θ₂ hθ₂
      have hWrhs_bd : ‖W_rhs‖ ≤ M_K2 * |dθ| ^ 2 + 2 * r_emb * M_Fd * |dθ| := by
        dsimp [W_rhs]
        rw [norm_neg]
        have hvDF1 : ‖v.1 • (F₁ θ₂ - F₁ θ₁)‖ ≤ r_emb * (M_Fd * |dθ|) := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul hv1.le hDF1_bd (norm_nonneg _) hremb_pos.le
        have hvDF2 : ‖v.2 • (F₂ θ₂ - F₂ θ₁)‖ ≤ r_emb * (M_Fd * |dθ|) := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul hv2.le hDF2_bd (norm_nonneg _) hremb_pos.le
        have h1 := norm_add_le R_K (v.1 • (F₁ θ₂ - F₁ θ₁))
        have h2 := norm_add_le (R_K + v.1 • (F₁ θ₂ - F₁ θ₁)) (v.2 • (F₂ θ₂ - F₂ θ₁))
        linarith
      have hDetW : det3Vec W (F₁ θ₁) (F₂ θ₁) = dθ * J₀ θ₁ := by
        dsimp [W, J₀]
        unfold det3Vec
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hcJ_1 : c_J ≤ J₀ θ₁ := hcJ_le θ₁ hθ₁
      have hJ0_pos : 0 < J₀ θ₁ := lt_of_lt_of_le hcJ_pos hcJ_1
      have hDet_lb : c_J * |dθ| ≤ |det3Vec W_rhs (F₁ θ₁) (F₂ θ₁)| := by
        rw [← hW_eq, hDetW, abs_mul, abs_of_pos hJ0_pos]
        linarith [mul_le_mul_of_nonneg_right hcJ_1 (abs_nonneg dθ)]
      have hDet_upper : |det3Vec W_rhs (F₁ θ₁) (F₂ θ₁)| ≤
          (6 * M_F ^ 2 * M_K2 * |dθ| + 12 * M_F ^ 2 * M_Fd * r_emb) * |dθ| := by
        calc |det3Vec W_rhs (F₁ θ₁) (F₂ θ₁)|
            ≤ 6 * M_F ^ 2 * ‖W_rhs‖ := hDet_ub W_rhs θ₁ hθ₁
          _ ≤ 6 * M_F ^ 2 * (M_K2 * |dθ| ^ 2 + 2 * r_emb * M_Fd * |dθ|) :=
              mul_le_mul_of_nonneg_left hWrhs_bd (by positivity)
          _ = (6 * M_F ^ 2 * M_K2 * |dθ| + 12 * M_F ^ 2 * M_Fd * r_emb) * |dθ| := by ring
      have h_term1 : 6 * M_F ^ 2 * M_K2 * |dθ| ≤ c_J / 4 := by
        have hle : |dθ| ≤ δ₁ := h_near.le
        have hmul : 24 * M_F ^ 2 * M_K2 * |dθ| ≤ 24 * M_F ^ 2 * M_K2 * δ₁ :=
          mul_le_mul_of_nonneg_left hle (by positivity)
        linarith [hδ₁_mul]
      have h_term2 : 12 * M_F ^ 2 * M_Fd * r_emb ≤ c_J / 4 := by
        linarith [hremb_cram]
      have h_half : c_J * |dθ| ≤ (c_J / 2) * |dθ| := by
        have hbr : 6 * M_F ^ 2 * M_K2 * |dθ| + 12 * M_F ^ 2 * M_Fd * r_emb ≤ c_J / 2 := by
          linarith
        have hmul := mul_le_mul_of_nonneg_right hbr (abs_nonneg dθ)
        linarith
      have hdθ_zero : |dθ| = 0 := by nlinarith [hcJ_pos, abs_nonneg dθ]
      have hθ_eq : θ₁ = θ₂ := (sub_eq_zero.mp (abs_eq_zero.mp hdθ_zero)).symm
      subst hθ_eq
      
      let Z : R3 := (u.1 - v.1) • F₁ θ₁ + (u.2 - v.2) • F₂ θ₁
      have hZ_zero : Z = 0 := by
        have hsub : Ψ (θ₁, u) - Ψ (θ₁, v) = 0 := sub_eq_zero.mpr heq
        dsimp [Ψ] at hsub
        ext i
        have hi := congr_arg (fun w : R3 => w i) hsub
        dsimp [Z]
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
          smul_eq_mul] at hi ⊢
        linarith
      have hCram1 : (u.1 - v.1) * J₀ θ₁ = 0 := by
        have h1 : det3Vec (deriv K.curve θ₁) Z (F₂ θ₁) = (u.1 - v.1) * J₀ θ₁ := by
          dsimp [Z, J₀]
          unfold det3Vec
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        have h2 : det3Vec (deriv K.curve θ₁) Z (F₂ θ₁) = 0 := by
          rw [hZ_zero]
          unfold det3Vec
          simp only [PiLp.zero_apply]
          ring
        linarith
      have hCram2 : (u.2 - v.2) * J₀ θ₁ = 0 := by
        have h1 : det3Vec (deriv K.curve θ₁) (F₁ θ₁) Z = (u.2 - v.2) * J₀ θ₁ := by
          dsimp [Z, J₀]
          unfold det3Vec
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        have h2 : det3Vec (deriv K.curve θ₁) (F₁ θ₁) Z = 0 := by
          rw [hZ_zero]
          unfold det3Vec
          simp only [PiLp.zero_apply]
          ring
        linarith
      have hu1_eq : u.1 = v.1 := by nlinarith [hJ0_pos]
      have hu2_eq : u.2 = v.2 := by nlinarith [hJ0_pos]
      exact Prod.ext rfl (Prod.ext hu1_eq hu2_eq)
  · 
    intro θ hθ u hu
    have hu_jac : u ∈ openDisk2 r_jac := by
      change u.1 ^ 2 + u.2 ^ 2 < r_emb ^ 2 at hu
      change u.1 ^ 2 + u.2 ^ 2 < r_jac ^ 2
      nlinarith [hremb_pos, hremb_jac]
    exact hJac_pos θ hθ u hu_jac

