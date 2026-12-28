import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part95

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem clamped_miter_outer_arc_and_collar_simple : ∀ (c_star δ ε_clear : ℝ) (A : List (ℝ × ℝ)),
      0 < ε_clear →
      IsValidRightCapPushInput c_star δ A →
      (let P_dom := capChainDomIn c_star δ A
       let P_tgt := capChainTgtIn c_star δ A
       let B := ccmBasePoly c_star δ A
       let T_tgt := ccmTgtTrapSet c_star δ A
       3 ≤ B.length →
       P_dom.length = B.length + 2 →
       P_dom.length = P_tgt.length →
       IsSimplePoly2D B →
       polyEdgeSet2D B = polyEdgeSet2D P_dom →
       polyChainSet2D B = polyChainSet2D P_dom →
       IsSimplePoly2D P_tgt →
       polyEdgeSet2D P_tgt ⊆ T_tgt →
       (∀ (hB0 : 0 < B.length) (hBL : B.length - 1 < B.length)
          (hD0 : 0 < P_dom.length) (hDL : P_dom.length - 1 < P_dom.length)
          (hT0 : 0 < P_tgt.length) (hTL : P_tgt.length - 1 < P_tgt.length),
         B[0]'hB0 = P_dom[0]'hD0 ∧
         P_tgt[0]'hT0 = P_dom[0]'hD0 ∧
         B[B.length - 1]'hBL = P_dom[P_dom.length - 1]'hDL ∧
         P_tgt[P_tgt.length - 1]'hTL = P_dom[P_dom.length - 1]'hDL ∧
         (P_dom[0]'hD0).1 = c_star - 2 * δ ∧
         (P_dom[P_dom.length - 1]'hDL).1 = c_star - 2 * δ ∧
         (P_dom[0]'hD0).2 < (P_dom[P_dom.length - 1]'hDL).2) →
       (∀ j : ℕ, ∀ hj : j + 1 < B.length, 0 < j →
         c_star < (B[j]'(Nat.lt_of_succ_lt hj)).1 ∧
         (B[j]'(Nat.lt_of_succ_lt hj)).1 < c_star + 1 - 3 * δ) →
       (∀ p ∈ B, |p.2| < 3 / 16) →
       (∀ j : ℕ, ∀ hj : j + 1 < P_dom.length, 0 < j →
         c_star - δ ≤ (P_dom[j]'(Nat.lt_of_succ_lt hj)).1) →
       (∀ j : ℕ, ∀ hj : j + 1 < P_tgt.length, 0 < j →
         (P_tgt[j]'(Nat.lt_of_succ_lt hj)).1 = c_star - δ) →
       ∃ ε : ℝ, 0 < ε ∧
         (let outerArc := ccmMiterOuterArc c_star δ A ε
          let Q_outer := ccmOuterPoly c_star δ A ε
          let P_dom_col := outerArc ++ P_dom.reverse
          let P_tgt_col := outerArc ++ P_tgt.reverse
          outerArc.length = B.length ∧
          (∀ (hA0 : 0 < outerArc.length) (hAL : outerArc.length - 1 < outerArc.length)
             (hD0 : 0 < P_dom.length) (hDL : P_dom.length - 1 < P_dom.length),
            Q_outer = outerArc ++ [P_dom[P_dom.length - 1]'hDL, P_dom[0]'hD0] ∧
            (outerArc[0]'hA0).1 = c_star - 2 * δ ∧
            (outerArc[0]'hA0).2 < (P_dom[0]'hD0).2 ∧
            (outerArc[outerArc.length - 1]'hAL).1 = c_star - 2 * δ ∧
            (P_dom[P_dom.length - 1]'hDL).2 < (outerArc[outerArc.length - 1]'hAL).2) ∧
          (∀ j : ℕ, ∀ hj : j + 1 < outerArc.length, 0 < j →
            c_star < (outerArc[j]'(Nat.lt_of_succ_lt hj)).1) ∧
          IsSimplePoly2D Q_outer ∧
          IsSimplePoly2D P_dom_col ∧
          IsSimplePoly2D P_tgt_col ∧
          (∀ q ∈ Q_outer,
            c_star - 2 * δ ≤ q.1 ∧ q.1 < c_star + 1 - (5 / 2) * δ ∧ |q.2| < 3 / 16) ∧
          (∀ q ∈ polyEdgeSet2D Q_outer, ∃ p ∈ polyEdgeSet2D P_dom, ‖q - p‖ < ε_clear) ∧
          Disjoint (polyChainSet2D outerArc) (polyEdgeSet2D P_dom) ∧
          Disjoint (polyChainSet2D outerArc) (polyEdgeSet2D P_tgt))) :=
by
  intro c_star δ ε_clear A hε_clear_pos hValid

  have hGetCongr : ∀ (L : List (ℝ × ℝ)) {a b : ℕ} (h : a = b) (ha : a < L.length) (hb : b < L.length),
      L[a]'ha = L[b]'hb := by
    rintro L a _ rfl ha _; rfl

  have hListEqGet : ∀ {L₁ L₂ : List (ℝ × ℝ)} (hL : L₁ = L₂) (j : ℕ)
      (h1 : j < L₁.length) (h2 : j < L₂.length), L₁[j]'h1 = L₂[j]'h2 := by
    rintro L₁ _ rfl j h1 _; rfl

  have hDifPos : ∀ {α : Type} {c : Prop} [Decidable c] (hc : c) {t : c → α} {e : ¬ c → α},
      dite c t e = t hc := by
    intro α c _ hc t e; split_ifs; rfl

  have hDifNeg : ∀ {α : Type} {c : Prop} [Decidable c] (hnc : ¬ c) {t : c → α} {e : ¬ c → α},
      dite c t e = e hnc := by
    intro α c _ hnc t e; split_ifs; rfl

  
  
  
  have hPolyToChain : ∀ P : List (ℝ × ℝ), IsSimplePoly2D P → IsOpenSimpleChain2D P := by
    intro P hSimp
    obtain ⟨h3, hNe, hAdj, hDisj⟩ := hSimp
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i hi
      have h0 : i < P.length := Nat.lt_of_succ_lt hi
      have hmod : (i + 1) % P.length = i + 1 := Nat.mod_eq_of_lt hi
      have h := hNe ⟨i, h0⟩
      rwa [hGetCongr P hmod _ hi] at h
    · intro i hi
      have h0 : i < P.length := by omega
      have h1 : i + 1 < P.length := by omega
      have m1 : (i + 1) % P.length = i + 1 := Nat.mod_eq_of_lt h1
      have m2 : (i + 2) % P.length = i + 2 := Nat.mod_eq_of_lt hi
      have h := hAdj ⟨i, h0⟩
      rwa [hGetCongr P m1 _ h1, hGetCongr P m2 _ hi] at h
    · intro i j hi hj hij
      have hi0 : i < P.length := Nat.lt_of_succ_lt hi
      have hj0 : j < P.length := Nat.lt_of_succ_lt hj
      have mi : (i + 1) % P.length = i + 1 := Nat.mod_eq_of_lt hi
      have mj : (j + 1) % P.length = j + 1 := Nat.mod_eq_of_lt hj
      have h := hDisj ⟨i, hi0⟩ ⟨j, hj0⟩ (by dsimp; omega)
        (by dsimp; rw [mi]; omega) (by dsimp; rw [mj]; omega)
      rwa [hGetCongr P mi _ hi, hGetCongr P mj _ hj] at h

  
  
  
  have hCollarSimple :
      ∀ (x₀ : ℝ) (outerArc C : List (ℝ × ℝ)),
        3 ≤ outerArc.length →
        IsOpenSimpleChain2D outerArc →
        IsOpenSimpleChain2D C →
        ∀ (hA0 : 0 < outerArc.length) (hAL : outerArc.length - 1 < outerArc.length)
          (hC0 : 0 < C.length) (hCL : C.length - 1 < C.length),
          (outerArc[0]'hA0).1 = x₀ →
          (outerArc[outerArc.length - 1]'hAL).1 = x₀ →
          (C[0]'hC0).1 = x₀ →
          (C[C.length - 1]'hCL).1 = x₀ →
          (outerArc[0]'hA0).2 < (C[0]'hC0).2 →
          (C[0]'hC0).2 < (C[C.length - 1]'hCL).2 →
          (C[C.length - 1]'hCL).2 < (outerArc[outerArc.length - 1]'hAL).2 →
          (∀ j : ℕ, ∀ hj : j + 1 < outerArc.length, 0 < j →
            x₀ < (outerArc[j]'(Nat.lt_of_succ_lt hj)).1) →
          (∀ j : ℕ, ∀ hj : j + 1 < C.length, 0 < j →
            x₀ < (C[j]'(Nat.lt_of_succ_lt hj)).1) →
          Disjoint (polyChainSet2D outerArc) (polyChainSet2D C) →
          IsSimplePoly2D (outerArc ++ C.reverse) := by
    intro x₀ outerArc C hA_len3 hChainA hChainC hA0 hAL hC0 hCL
      hAx0 hAxL hCx0 hCxL hy_A0_C0 hy_C0_CL hy_CL_AL hA_int hC_int hDisjAC
    obtain ⟨_, hA_ne, hA_adj, hA_disj⟩ := hChainA
    obtain ⟨hC_len2, hC_ne, hC_adj, hC_disj⟩ := hChainC
    let Alen : ℕ := outerArc.length
    let M : ℕ := C.length
    set P := outerArc ++ C.reverse with hP_def
    have hP_len : P.length = Alen + M := by
      rw [hP_def, List.length_append, List.length_reverse]
    have hP_len3 : 3 ≤ P.length := by omega
    have hP_pos : 0 < P.length := by omega

    have hA_wall : ∀ (k : ℕ) (hk : k + 1 < Alen) (q : ℝ × ℝ),
        q ∈ segment ℝ (outerArc[k]'(Nat.lt_of_succ_lt hk)) (outerArc[k + 1]'hk) →
        q.1 = x₀ →
        (k = 0 ∧ q = outerArc[0]'hA0) ∨
        (k = Alen - 2 ∧ q = outerArc[Alen - 1]'hAL) := by
      intro k hk q hq hqx
      rw [segment_eq_image] at hq
      rcases hq with ⟨α, ⟨hα0, hα1⟩, rfl⟩
      have h1α0 : 0 ≤ 1 - α := by linarith
      have hk0 : k < Alen := Nat.lt_of_succ_lt hk
      have hqx' : ((1 : ℝ) - α) * (outerArc[k]'hk0).1 + α * (outerArc[k + 1]'hk).1 = x₀ := hqx
      by_cases hc0 : k = 0
      · left
        refine ⟨hc0, ?_⟩
        subst hc0
        have h1_lt : 1 + 1 < Alen := by omega
        have hx1 : x₀ < (outerArc[1]'hk).1 := hA_int 1 h1_lt (by omega)
        have hx0' : (outerArc[0]'hk0).1 = x₀ := hAx0
        have hα_eq : α = 0 := by nlinarith
        subst hα_eq
        simp
      · by_cases hcL : k = Alen - 2
        · right
          refine ⟨hcL, ?_⟩
          have hk_gt : x₀ < (outerArc[k]'hk0).1 := hA_int k hk (by omega)
          have hk1_eq : (outerArc[k + 1]'hk).1 = x₀ := by
            rw [hGetCongr outerArc (by omega) hk hAL]
            exact hAxL
          have hα_eq : α = 1 := by nlinarith
          subst hα_eq
          simp only [sub_self, zero_smul, one_smul, zero_add]
          exact hGetCongr outerArc (by omega) hk hAL
        · exfalso
          have hk_gt : x₀ < (outerArc[k]'hk0).1 := hA_int k hk (by omega)
          have hk1_gt : x₀ < (outerArc[k + 1]'hk).1 := hA_int (k + 1) (by omega) (by omega)
          rcases eq_or_lt_of_le hα0 with rfl | hα_pos
          · linarith
          · have h1 : 0 ≤ ((1 : ℝ) - α) * ((outerArc[k]'hk0).1 - x₀) :=
              mul_nonneg h1α0 (by linarith)
            have h2 : 0 < α * ((outerArc[k + 1]'hk).1 - x₀) :=
              mul_pos hα_pos (by linarith)
            linarith

    have hC_wall : ∀ (r : ℕ) (hr : r + 1 < M) (q : ℝ × ℝ),
        q ∈ segment ℝ (C[r]'(Nat.lt_of_succ_lt hr)) (C[r + 1]'hr) →
        q.1 = x₀ →
        (C[0]'hC0).2 ≤ q.2 ∧ q.2 ≤ (C[M - 1]'hCL).2 ∧
        ((C[M - 1]'hCL).2 ≤ q.2 → r = M - 2 ∧ q = C[M - 1]'hCL) ∧
        (q.2 ≤ (C[0]'hC0).2 → r = 0 ∧ q = C[0]'hC0) := by
      intro r hr q hq hqx
      rw [segment_eq_image] at hq
      rcases hq with ⟨α, ⟨hα0, hα1⟩, rfl⟩
      have h1α0 : 0 ≤ 1 - α := by linarith
      have hr0 : r < M := Nat.lt_of_succ_lt hr
      have hqx' : ((1 : ℝ) - α) * (C[r]'hr0).1 + α * (C[r + 1]'hr).1 = x₀ := hqx
      by_cases hM2 : M = 2
      · have hr_eq0 : r = 0 := by omega
        have hr1_eq : r + 1 = M - 1 := by omega
        have hCr0 : C[r]'hr0 = C[0]'hC0 := hGetCongr C hr_eq0 hr0 hC0
        have hCr1 : C[r + 1]'hr = C[M - 1]'hCL := hGetCongr C hr1_eq hr hCL
        have hqy : (((1 : ℝ) - α) • (C[r]'hr0) + α • (C[r + 1]'hr)).2 =
            ((1 : ℝ) - α) * (C[0]'hC0).2 + α * (C[M - 1]'hCL).2 := by
          rw [hCr0, hCr1]; rfl
        refine ⟨by rw [hqy]; nlinarith, by rw [hqy]; nlinarith, ?_, ?_⟩
        · intro hge
          rw [hqy] at hge
          have hα_eq : α = 1 := by nlinarith
          refine ⟨by omega, ?_⟩
          rw [hα_eq, hCr1]
          simp
        · intro hle
          rw [hqy] at hle
          have hα_eq : α = 0 := by nlinarith
          refine ⟨hr_eq0, ?_⟩
          rw [hα_eq, hCr0]
          simp
      · have hM3 : 3 ≤ M := by omega
        have hcases : (r = 0 ∧ α = 0) ∨ (r = M - 2 ∧ α = 1) := by
          by_cases hr_z : r = 0
          · left
            refine ⟨hr_z, ?_⟩
            subst hr_z
            have hx1 : x₀ < (C[1]'hr).1 := hC_int 1 (by omega) (by omega)
            have hx0' : (C[0]'hr0).1 = x₀ := hCx0
            nlinarith
          · by_cases hr_L : r = M - 2
            · right
              refine ⟨hr_L, ?_⟩
              have hx_r : x₀ < (C[r]'hr0).1 := hC_int r hr (by omega)
              have hx_r1 : (C[r + 1]'hr).1 = x₀ := by
                rw [hGetCongr C (by omega) hr hCL]
                exact hCxL
              nlinarith
            · exfalso
              have hx_r : x₀ < (C[r]'hr0).1 := hC_int r hr (by omega)
              have hx_r1 : x₀ < (C[r + 1]'hr).1 := hC_int (r + 1) (by omega) (by omega)
              rcases eq_or_lt_of_le hα0 with rfl | hα_pos
              · linarith
              · have h1 : 0 ≤ ((1 : ℝ) - α) * ((C[r]'hr0).1 - x₀) :=
                  mul_nonneg h1α0 (by linarith)
                have h2 : 0 < α * ((C[r + 1]'hr).1 - x₀) :=
                  mul_pos hα_pos (by linarith)
                linarith
        rcases hcases with ⟨hr0_eq, rfl⟩ | ⟨hr_eq, rfl⟩
        · simp only [sub_zero, one_smul, zero_smul, add_zero]
          have hCr0 : C[r]'hr0 = C[0]'hC0 := hGetCongr C hr0_eq hr0 hC0
          rw [hCr0]
          refine ⟨le_rfl, le_of_lt hy_C0_CL, ?_, fun _ => ⟨hr0_eq, rfl⟩⟩
          intro hge
          exfalso; linarith
        · simp only [sub_self, zero_smul, one_smul, zero_add]
          have hCr1 : C[r + 1]'hr = C[M - 1]'hCL := hGetCongr C (by omega) hr hCL
          rw [hCr1]
          refine ⟨le_of_lt hy_C0_CL, le_rfl, fun _ => ⟨hr_eq, rfl⟩, ?_⟩
          intro hle
          exfalso; linarith

    have hP_getA : ∀ (k : ℕ) (hk : k < Alen) (hkP : k < P.length),
        P[k]'hkP = outerArc[k]'hk := by
      intro k hk hkP
      dsimp only [P]
      exact List.getElem_append_left hk

    have hP_getC : ∀ (k : ℕ) (hk1 : Alen ≤ k) (hkP : k < P.length)
        (hr : Alen + M - 1 - k < M),
        P[k]'hkP = C[Alen + M - 1 - k]'hr := by
      intro k hk1 hkP hr
      dsimp only [P]
      rw [List.getElem_append_right hk1, List.getElem_reverse]
      exact hGetCongr C (by omega) _ hr

    have hSegT : ∀ q ∈ segment ℝ (outerArc[Alen - 1]'hAL) (C[M - 1]'hCL),
        q.1 = x₀ ∧ (C[M - 1]'hCL).2 ≤ q.2 ∧ q.2 ≤ (outerArc[Alen - 1]'hAL).2 := by
      intro q hq
      rw [segment_eq_image] at hq
      rcases hq with ⟨α, ⟨hα0, hα1⟩, rfl⟩
      have h1α0 : 0 ≤ 1 - α := by linarith
      dsimp only
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [hAxL, hCxL]
      exact ⟨by ring, by nlinarith, by nlinarith⟩

    have hSegB : ∀ q ∈ segment ℝ (C[0]'hC0) (outerArc[0]'hA0),
        q.1 = x₀ ∧ (outerArc[0]'hA0).2 ≤ q.2 ∧ q.2 ≤ (C[0]'hC0).2 := by
      intro q hq
      rw [segment_eq_image] at hq
      rcases hq with ⟨α, ⟨hα0, hα1⟩, rfl⟩
      have h1α0 : 0 ≤ 1 - α := by linarith
      dsimp only
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [hCx0, hAx0]
      exact ⟨by ring, by nlinarith, by nlinarith⟩

    have hInChainA : ∀ (k : ℕ) (hk : k + 1 < Alen),
        segment ℝ (outerArc[k]'(Nat.lt_of_succ_lt hk)) (outerArc[k + 1]'hk) ⊆
          polyChainSet2D outerArc := by
      intro k hk q hq
      exact Set.mem_iUnion.mpr ⟨⟨k, by omega⟩, hq⟩

    have hInChainC : ∀ (r : ℕ) (hr : r + 1 < M),
        segment ℝ (C[r]'(Nat.lt_of_succ_lt hr)) (C[r + 1]'hr) ⊆ polyChainSet2D C := by
      intro r hr q hq
      exact Set.mem_iUnion.mpr ⟨⟨r, by omega⟩, hq⟩

    have hEdgeClass : ∀ (k : ℕ) (hk : k < P.length),
        let kn := (k + 1) % P.length
        have hkn : kn < P.length := Nat.mod_lt _ hP_pos
        (∀ hkA : k + 1 < Alen,
          P[k]'hk = outerArc[k]'(Nat.lt_of_succ_lt hkA) ∧
          P[kn]'hkn = outerArc[k + 1]'hkA) ∧
        (k = Alen - 1 →
          P[k]'hk = outerArc[Alen - 1]'hAL ∧
          P[kn]'hkn = C[M - 1]'hCL) ∧
        (∀ (hk1 : Alen ≤ k) (hk2 : k + 1 < Alen + M),
          P[k]'hk = C[Alen + M - 1 - k]'(by omega) ∧
          P[kn]'hkn = C[Alen + M - 2 - k]'(by omega)) ∧
        (k = Alen + M - 1 →
          P[k]'hk = C[0]'hC0 ∧
          P[kn]'hkn = outerArc[0]'hA0) := by
      intro k hk
      dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hkA
        have hkn_eq : (k + 1) % P.length = k + 1 := Nat.mod_eq_of_lt (by omega)
        have hk1P : k + 1 < P.length := by omega
        exact ⟨hP_getA k (Nat.lt_of_succ_lt hkA) hk,
          (hGetCongr P hkn_eq _ hk1P).trans (hP_getA (k + 1) hkA hk1P)⟩
      · intro hk_eq
        have hkn_eq : (k + 1) % P.length = Alen := by
          rw [show k + 1 = Alen by omega]
          exact Nat.mod_eq_of_lt (by omega)
        have hAP : Alen < P.length := by omega
        refine ⟨(hP_getA k (by omega) hk).trans (hGetCongr outerArc hk_eq _ hAL), ?_⟩
        exact (hGetCongr P hkn_eq _ hAP).trans
          ((hP_getC Alen (le_refl Alen) hAP (by omega)).trans (hGetCongr C (by omega) _ hCL))
      · intro hk1 hk2
        have hkn_eq : (k + 1) % P.length = k + 1 := Nat.mod_eq_of_lt (by omega)
        have hk1P : k + 1 < P.length := by omega
        refine ⟨hP_getC k hk1 hk (by omega), ?_⟩
        exact (hGetCongr P hkn_eq _ hk1P).trans
          ((hP_getC (k + 1) (by omega) hk1P (by omega)).trans (hGetCongr C (by omega) _ _))
      · intro hk_eq
        have hkn_eq : (k + 1) % P.length = 0 := by
          rw [show k + 1 = P.length by omega, Nat.mod_self]
        have h0P : 0 < P.length := hP_pos
        refine ⟨(hP_getC k (by omega) hk (by omega)).trans (hGetCongr C (by omega) _ hC0), ?_⟩
        exact (hGetCongr P hkn_eq _ h0P).trans (hP_getA 0 hA0 h0P)

    have hDisjOrdered : ∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length),
        i + 2 ≤ j → ¬ (i = 0 ∧ j = P.length - 1) →
        Disjoint
          (segment ℝ (P[i]'hi) (P[(i + 1) % P.length]'(Nat.mod_lt _ hP_pos)))
          (segment ℝ (P[j]'hj) (P[(j + 1) % P.length]'(Nat.mod_lt _ hP_pos))) := by
      intro i j hi hj hij hNotWrap
      obtain ⟨hiA, hiT, hiC, hiB⟩ := hEdgeClass i hi
      obtain ⟨hjA, hjT, hjC, hjB⟩ := hEdgeClass j hj
      by_cases ciA : i + 1 < Alen
      · obtain ⟨hi0, hi1⟩ := hiA ciA
        rw [hi0, hi1]
        by_cases cjA : j + 1 < Alen
        · obtain ⟨hj0, hj1⟩ := hjA cjA
          rw [hj0, hj1]
          exact hA_disj i j ciA cjA (by omega)
        · by_cases cjT : j = Alen - 1
          · obtain ⟨hj0, hj1⟩ := hjT cjT
            rw [hj0, hj1, Set.disjoint_left]
            intro q hqi hqj
            obtain ⟨hqx, hqy_lo, _⟩ := hSegT q hqj
            rcases hA_wall i ciA q hqi hqx with ⟨_, rfl⟩ | ⟨hi_eq, _⟩
            · linarith
            · omega
          · by_cases cjC : Alen ≤ j ∧ j + 1 < Alen + M
            · obtain ⟨hj0, hj1⟩ := hjC cjC.1 cjC.2
              rw [hj0, hj1, segment_symm ℝ (C[Alen + M - 1 - j]'(by omega)),
                hGetCongr C (show Alen + M - 1 - j = Alen + M - 2 - j + 1 by omega) (by omega) (by omega)]
              exact hDisjAC.mono (hInChainA i ciA) (hInChainC (Alen + M - 2 - j) (by omega))
            · have cjB : j = Alen + M - 1 := by omega
              obtain ⟨hj0, hj1⟩ := hjB cjB
              rw [hj0, hj1, Set.disjoint_left]
              intro q hqi hqj
              obtain ⟨hqx, _, hqy_hi⟩ := hSegB q hqj
              rcases hA_wall i ciA q hqi hqx with ⟨hi_eq, _⟩ | ⟨_, rfl⟩
              · exact hNotWrap ⟨hi_eq, by omega⟩
              · linarith
      · by_cases ciT : i = Alen - 1
        · obtain ⟨hi0, hi1⟩ := hiT ciT
          rw [hi0, hi1]
          by_cases cjC : j + 1 < Alen + M
          · obtain ⟨hj0, hj1⟩ := hjC (by omega) cjC
            rw [hj0, hj1, segment_symm ℝ (C[Alen + M - 1 - j]'(by omega)),
              hGetCongr C (show Alen + M - 1 - j = Alen + M - 2 - j + 1 by omega) (by omega) (by omega),
              Set.disjoint_left]
            intro q hqi hqj
            obtain ⟨hqx, hqy_lo, _⟩ := hSegT q hqi
            have hr_eq := (hC_wall (Alen + M - 2 - j) (by omega) q hqj hqx).2.2.1 hqy_lo
            omega
          · have cjB : j = Alen + M - 1 := by omega
            obtain ⟨hj0, hj1⟩ := hjB cjB
            rw [hj0, hj1, Set.disjoint_left]
            intro q hqi hqj
            obtain ⟨_, hqy_lo, _⟩ := hSegT q hqi
            obtain ⟨_, _, hqy_hi⟩ := hSegB q hqj
            linarith
        · have ciC : Alen ≤ i ∧ i + 1 < Alen + M := ⟨by omega, by omega⟩
          obtain ⟨hi0, hi1⟩ := hiC ciC.1 ciC.2
          rw [hi0, hi1, segment_symm ℝ (C[Alen + M - 1 - i]'(by omega)),
            hGetCongr C (show Alen + M - 1 - i = Alen + M - 2 - i + 1 by omega) (by omega) (by omega)]
          by_cases cjC : j + 1 < Alen + M
          · obtain ⟨hj0, hj1⟩ := hjC (by omega) cjC
            rw [hj0, hj1, segment_symm ℝ (C[Alen + M - 1 - j]'(by omega)),
              hGetCongr C (show Alen + M - 1 - j = Alen + M - 2 - j + 1 by omega) (by omega) (by omega)]
            exact (hC_disj (Alen + M - 2 - j) (Alen + M - 2 - i)
              (by omega) (by omega) (by omega)).symm
          · have cjB : j = Alen + M - 1 := by omega
            obtain ⟨hj0, hj1⟩ := hjB cjB
            rw [hj0, hj1, Set.disjoint_left]
            intro q hqi hqj
            obtain ⟨hqx, _, hqy_hi⟩ := hSegB q hqj
            have hr_eq := (hC_wall (Alen + M - 2 - i) (by omega) q hqi hqx).2.2.2 hqy_hi
            omega

    refine ⟨hP_len3, ?_, ?_, ?_⟩
    · intro k
      obtain ⟨hkA, hkT, hkC, hkB⟩ := hEdgeClass k.val k.isLt
      by_cases ckA : k.val + 1 < Alen
      · obtain ⟨h0, h1⟩ := hkA ckA
        rw [h0, h1]
        exact hA_ne k.val ckA
      · by_cases ckT : k.val = Alen - 1
        · obtain ⟨h0, h1⟩ := hkT ckT
          rw [h0, h1]
          intro hEq
          have hy := congrArg Prod.snd hEq
          linarith
        · by_cases ckC : Alen ≤ k.val ∧ k.val + 1 < Alen + M
          · obtain ⟨h0, h1⟩ := hkC ckC.1 ckC.2
            rw [h0, h1, hGetCongr C (show Alen + M - 1 - k.val = Alen + M - 2 - k.val + 1 by omega) (by omega) (by omega)]
            exact Ne.symm (hC_ne (Alen + M - 2 - k.val) (by omega))
          · have ckB : k.val = Alen + M - 1 := by omega
            obtain ⟨h0, h1⟩ := hkB ckB
            rw [h0, h1]
            intro hEq
            have hy := congrArg Prod.snd hEq
            linarith
    · intro k
      have hk1_lt : (k.val + 1) % P.length < P.length := Nat.mod_lt _ hP_pos
      have hk2_lt : (k.val + 2) % P.length < P.length := Nat.mod_lt _ hP_pos
      have hmod_step : ((k.val + 1) % P.length + 1) % P.length = (k.val + 2) % P.length := by
        rw [Nat.mod_add_mod]
      have hSeg2_eq :
          segment ℝ (P[(k.val + 1) % P.length]'hk1_lt) (P[(k.val + 2) % P.length]'hk2_lt) =
          segment ℝ (P[(k.val + 1) % P.length]'hk1_lt)
            (P[((k.val + 1) % P.length + 1) % P.length]'(Nat.mod_lt _ hP_pos)) := by
        rw [hGetCongr P hmod_step.symm hk2_lt (Nat.mod_lt _ hP_pos)]
      rw [hSeg2_eq]
      obtain ⟨hkA, hkT, hkC, hkB⟩ := hEdgeClass k.val k.isLt
      obtain ⟨hnA, hnT, hnC, hnB⟩ := hEdgeClass ((k.val + 1) % P.length) hk1_lt
      by_cases c1 : k.val + 2 < Alen
      · have hm1 : (k.val + 1) % P.length = k.val + 1 := Nat.mod_eq_of_lt (by omega)
        obtain ⟨h0, h1⟩ := hkA (by omega)
        obtain ⟨_, h3⟩ := hnA (by rw [hm1]; exact c1)
        intro q hq
        rw [h0, h1, h3] at hq
        have hq' : q ∈ segment ℝ (outerArc[k.val]'(by omega)) (outerArc[k.val + 1]'(by omega)) ∩
            segment ℝ (outerArc[k.val + 1]'(by omega)) (outerArc[k.val + 2]'c1) := by
          simpa only [hGetCongr outerArc (show (k.val + 1) % P.length + 1 = k.val + 2 by omega) (by omega) c1] using hq
        have hmem := hA_adj k.val c1 hq'
        rw [Set.mem_singleton_iff] at hmem ⊢
        rw [h1]
        exact hmem
      · by_cases c2 : k.val = Alen - 2
        · have hm1 : (k.val + 1) % P.length = Alen - 1 := by
            rw [show k.val + 1 = Alen - 1 by omega]
            exact Nat.mod_eq_of_lt (by omega)
          obtain ⟨h0, h1⟩ := hkA (by omega)
          obtain ⟨h2, h3⟩ := hnT hm1
          rintro q ⟨hq1, hq2⟩
          rw [h0, h1] at hq1
          rw [h2, h3] at hq2
          obtain ⟨hqx, _, _⟩ := hSegT q hq2
          rcases hA_wall k.val (by omega) q hq1 hqx with ⟨hk0, _⟩ | ⟨_, hq_eq⟩
          · omega
          · rw [Set.mem_singleton_iff, h2]
            exact hq_eq
        · by_cases c3 : k.val = Alen - 1
          · have hm1 : (k.val + 1) % P.length = Alen := by
              rw [show k.val + 1 = Alen by omega]
              exact Nat.mod_eq_of_lt (by omega)
            obtain ⟨h0, h1⟩ := hkT c3
            obtain ⟨h2, h3⟩ := hnC (by omega) (by omega)
            rintro q ⟨hq1, hq2⟩
            rw [h0, h1] at hq1
            rw [h2, h3, segment_symm ℝ,
              hGetCongr C (show Alen + M - 1 - (k.val + 1) % P.length = Alen + M - 2 - (k.val + 1) % P.length + 1 by omega) (by omega) (by omega)] at hq2
            obtain ⟨hqx, hqy_lo, _⟩ := hSegT q hq1
            have hq_eq := (hC_wall (Alen + M - 2 - (k.val + 1) % P.length) (by omega) q hq2 hqx).2.2.1 hqy_lo
            rw [Set.mem_singleton_iff, h1]
            exact hq_eq.2
          · by_cases c4 : Alen ≤ k.val ∧ k.val + 2 < Alen + M
            · have hm1 : (k.val + 1) % P.length = k.val + 1 := Nat.mod_eq_of_lt (by omega)
              obtain ⟨h0, h1⟩ := hkC c4.1 (by omega)
              obtain ⟨h2, h3⟩ := hnC (by omega) (by omega)
              rintro q ⟨hq1, hq2⟩
              rw [h0, h1, segment_symm ℝ] at hq1
              rw [h2, h3, segment_symm ℝ] at hq2
              let r' : ℕ := Alen + M - 3 - k.val
              have hr'2 : r' + 2 < M := by dsimp [r']; omega
              have hq_in : q ∈ segment ℝ (C[r']'(by omega)) (C[r' + 1]'(by omega)) ∩
                  segment ℝ (C[r' + 1]'(by omega)) (C[r' + 2]'hr'2) := by
                refine ⟨?_, ?_⟩
                · simpa only [hGetCongr C (show Alen + M - 2 - (k.val + 1) % P.length = r' by dsimp [r']; omega) (by omega) (by omega),
                    hGetCongr C (show Alen + M - 1 - (k.val + 1) % P.length = r' + 1 by dsimp [r']; omega) (by omega) (by omega)] using hq2
                · simpa only [hGetCongr C (show Alen + M - 2 - k.val = r' + 1 by dsimp [r']; omega) (by omega) (by omega),
                    hGetCongr C (show Alen + M - 1 - k.val = r' + 2 by dsimp [r']; omega) (by omega) hr'2] using hq1
              have hmem := hC_adj r' hr'2 hq_in
              rw [Set.mem_singleton_iff] at hmem ⊢
              rw [h1]
              exact hmem.trans (hGetCongr C (by dsimp [r']; omega) _ _)
            · by_cases c5 : k.val = Alen + M - 2
              · have hm1 : (k.val + 1) % P.length = Alen + M - 1 := by
                  rw [show k.val + 1 = Alen + M - 1 by omega]
                  exact Nat.mod_eq_of_lt (by omega)
                obtain ⟨h0, h1⟩ := hkC (by omega) (by omega)
                obtain ⟨h2, h3⟩ := hnB hm1
                rintro q ⟨hq1, hq2⟩
                rw [h0, h1, segment_symm ℝ,
                  hGetCongr C (show Alen + M - 1 - k.val = Alen + M - 2 - k.val + 1 by omega) (by omega) (by omega)] at hq1
                rw [h2, h3] at hq2
                obtain ⟨hqx, _, hqy_hi⟩ := hSegB q hq2
                have hq_eq := (hC_wall (Alen + M - 2 - k.val) (by omega) q hq1 hqx).2.2.2 hqy_hi
                rw [Set.mem_singleton_iff, h2]
                exact hq_eq.2
              · have c6 : k.val = Alen + M - 1 := by omega
                have hm1 : (k.val + 1) % P.length = 0 := by
                  rw [show k.val + 1 = P.length by omega, Nat.mod_self]
                obtain ⟨h0, h1⟩ := hkB c6
                obtain ⟨h2, h3⟩ := hnA (by rw [hm1]; omega)
                rintro q ⟨hq1, hq2⟩
                rw [h0, h1] at hq1
                rw [h2, h3] at hq2
                obtain ⟨hqx, _, _⟩ := hSegB q hq1
                rcases hA_wall ((k.val + 1) % P.length) (by rw [hm1]; omega) q hq2 hqx with
                  ⟨_, hq_eq⟩ | ⟨hm_eq, _⟩
                · rw [Set.mem_singleton_iff, h1]
                  exact hq_eq
                · omega
    · intro i j hij hne1 hne2
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · have hij2 : i.val + 2 ≤ j.val := by
          have hm : (i.val + 1) % P.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          omega
        have hnw : ¬ (i.val = 0 ∧ j.val = P.length - 1) := by
          rintro ⟨hi0, hjL⟩
          apply hne2
          rw [show j.val + 1 = P.length by omega, Nat.mod_self, hi0]
        exact hDisjOrdered i.val j.val i.isLt j.isLt hij2 hnw
      · exact absurd heq hij
      · have hji2 : j.val + 2 ≤ i.val := by
          have hm : (j.val + 1) % P.length = j.val + 1 := Nat.mod_eq_of_lt (by omega)
          omega
        have hnw : ¬ (j.val = 0 ∧ i.val = P.length - 1) := by
          rintro ⟨hj0, hiL⟩
          apply hne1
          rw [show i.val + 1 = P.length by omega, Nat.mod_self, hj0]
        exact (hDisjOrdered j.val i.val j.isLt i.isLt hji2 hnw).symm

  
  
  
  have hMiterCore :
      ∀ (B : List (ℝ × ℝ)) (hB_len3 : 3 ≤ B.length) (hSimp_B : IsSimplePoly2D B),
        (∀ (h0 : 0 < B.length) (h1 : 1 < B.length), (B[0]'h0).1 < (B[1]'h1).1) →
        (∀ (hKm1 : B.length - 2 < B.length) (hK : B.length - 1 < B.length),
          (B[B.length - 1]'hK).1 < (B[B.length - 2]'hKm1).1) →
        ∀ (uVec : Fin B.length → ℝ × ℝ),
          (∀ j : Fin B.length,
            uVec j =
              let curr := B[j.val]'j.isLt
              if hj0 : j.val = 0 then
                let nxt := B[1]'(by omega)
                ((0 : ℝ), -ccmVecLen2D (nxt - curr) / (nxt.1 - curr.1))
              else if hjM : j.val = B.length - 1 then
                let prv := B[B.length - 1 - 1]'(by omega)
                ((0 : ℝ), ccmVecLen2D (curr - prv) / (prv.1 - curr.1))
              else
                let prv := B[j.val - 1]'(by have := j.isLt; omega)
                let nxt := B[j.val + 1]'(by have := j.isLt; omega)
                ccmRightNorm2D (ccmUnitVec2D prv curr) + ccmRightNorm2D (ccmUnitVec2D curr nxt)) →
          ∃ (ε_miter U_max : ℝ), 0 < ε_miter ∧ 0 < U_max ∧
            (∀ j : Fin B.length, |(uVec j).1| + |(uVec j).2| < U_max ∧ ‖uVec j‖ < U_max) ∧
            ∀ (ε : ℝ), 0 < ε → ε ≤ ε_miter →
              ∀ (outerArc : List (ℝ × ℝ)) (hArc_len : outerArc.length = B.length),
                (∀ (j : ℕ) (hj : j < B.length) (hj' : j < outerArc.length),
                  outerArc[j]'hj' = B[j]'hj + ε • uVec ⟨j, hj⟩) →
                IsOpenSimpleChain2D outerArc ∧
                Disjoint (polyChainSet2D outerArc) (polyChainSet2D B) ∧
                (∀ (r : ℕ) (hr : r + 1 < B.length) (hr' : r + 1 < outerArc.length),
                  ∀ q ∈ segment ℝ (outerArc[r]'(Nat.lt_of_succ_lt hr')) (outerArc[r + 1]'hr'),
                    det2D (B[r + 1]'hr - B[r]'(Nat.lt_of_succ_lt hr))
                      (q - B[r]'(Nat.lt_of_succ_lt hr)) < 0) ∧
                (∀ (r : Fin (B.length - 1)) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
                  let p := ((1 : ℝ) - α) • (outerArc[r.val]'(by omega)) + α • (outerArc[r.val + 1]'(by omega))
                  let p₀ := ((1 : ℝ) - α) • (B[r.val]'(by omega)) + α • (B[r.val + 1]'(by omega))
                  p₀ ∈ segment ℝ (B[r.val]'(by omega)) (B[r.val + 1]'(by omega)) ∧
                  ‖p - p₀‖ < ε * U_max) := by
    intro B hB_len3 hSimp_B hB0_lt_B1 hBK_lt_BKm1 uVec huVec_spec
    let K : ℕ := B.length - 1
    have hK2 : 2 ≤ K := by omega
    have hK_pos : 0 < K := by omega
    have hB_pos : 0 < B.length := by omega

    have hB_consec_ne : ∀ r : ℕ, ∀ hr : r + 1 < B.length,
        B[r]'(Nat.lt_of_succ_lt hr) ≠ B[r + 1]'hr := by
      intro r hr
      have h0 : r < B.length := Nat.lt_of_succ_lt hr
      have hm : (r + 1) % B.length = r + 1 := Nat.mod_eq_of_lt hr
      have h := hSimp_B.2.1 ⟨r, h0⟩
      rwa [hGetCongr B hm _ hr] at h

    let vEdge : Fin K → ℝ × ℝ := fun r =>
      B[r.val + 1]'(by omega) - B[r.val]'(by omega)
    let LEdge : Fin K → ℝ := fun r => ccmVecLen2D (vEdge r)
    let eEdge : Fin K → ℝ × ℝ := fun r =>
      ccmUnitVec2D (B[r.val]'(by omega)) (B[r.val + 1]'(by omega))

    have hv_sq_pos : ∀ r : Fin K, 0 < (vEdge r).1 ^ 2 + (vEdge r).2 ^ 2 := by
      intro r
      by_contra hnot
      have hle : (vEdge r).1 ^ 2 + (vEdge r).2 ^ 2 ≤ 0 := le_of_not_gt hnot
      have h1 : (vEdge r).1 = 0 := by nlinarith [sq_nonneg (vEdge r).1, sq_nonneg (vEdge r).2]
      have h2 : (vEdge r).2 = 0 := by nlinarith [sq_nonneg (vEdge r).1, sq_nonneg (vEdge r).2]
      apply hB_consec_ne r.val (by omega)
      exact Prod.ext (by dsimp [vEdge] at h1; linarith) (by dsimp [vEdge] at h2; linarith)

    have hL_pos : ∀ r : Fin K, 0 < LEdge r := fun r => Real.sqrt_pos.mpr (hv_sq_pos r)
    have hL_sq : ∀ r : Fin K, (LEdge r) ^ 2 = (vEdge r).1 ^ 2 + (vEdge r).2 ^ 2 :=
      fun r => Real.sq_sqrt (le_of_lt (hv_sq_pos r))

    have he_smul : ∀ r : Fin K, (LEdge r) • (eEdge r) = vEdge r := by
      intro r
      have hne : LEdge r ≠ 0 := ne_of_gt (hL_pos r)
      exact Prod.ext (mul_div_cancel₀ _ hne) (mul_div_cancel₀ _ hne)

    have he_unit : ∀ r : Fin K, (eEdge r).1 ^ 2 + (eEdge r).2 ^ 2 = 1 := by
      intro r
      have hne : LEdge r ≠ 0 := ne_of_gt (hL_pos r)
      change ((vEdge r).1 / LEdge r) ^ 2 + ((vEdge r).2 / LEdge r) ^ 2 = 1
      field_simp [hne]
      exact (hL_sq r).symm

    have he_abs : ∀ r : Fin K, |(eEdge r).1| ≤ 1 ∧ |(eEdge r).2| ≤ 1 := by
      intro r
      have hu := he_unit r
      have h1 : |(eEdge r).1| ^ 2 ≤ 1 := by rw [sq_abs]; nlinarith [sq_nonneg (eEdge r).2]
      have h2 : |(eEdge r).2| ^ 2 ≤ 1 := by rw [sq_abs]; nlinarith [sq_nonneg (eEdge r).1]
      exact ⟨by nlinarith [abs_nonneg (eEdge r).1], by nlinarith [abs_nonneg (eEdge r).2]⟩

    let cCos : Fin B.length → ℝ := fun j =>
      if hj0 : j.val = 0 then 1
      else if hjK : j.val = K then 1
      else
        let ein := eEdge ⟨j.val - 1, by omega⟩
        let eout := eEdge ⟨j.val, by omega⟩
        1 + (ein.1 * eout.1 + ein.2 * eout.2)

    have hc_pos : ∀ j : Fin B.length, 0 < cCos j := by
      intro j
      dsimp only [cCos]
      split_ifs with hj0 hjK
      · norm_num
      · norm_num
      · let r_in : Fin K := ⟨j.val - 1, by omega⟩
        let r_out : Fin K := ⟨j.val, by omega⟩
        have hu_in := he_unit r_in
        have hu_out := he_unit r_out
        by_contra hnot
        have hle : 1 + ((eEdge r_in).1 * (eEdge r_out).1 + (eEdge r_in).2 * (eEdge r_out).2) ≤ 0 :=
          le_of_not_gt hnot
        have hsum_sq : ((eEdge r_in).1 + (eEdge r_out).1) ^ 2 +
            ((eEdge r_in).2 + (eEdge r_out).2) ^ 2 ≤ 0 := by nlinarith
        have he1_opp : (eEdge r_out).1 = -(eEdge r_in).1 := by
          nlinarith [sq_nonneg ((eEdge r_in).1 + (eEdge r_out).1),
                     sq_nonneg ((eEdge r_in).2 + (eEdge r_out).2)]
        have he2_opp : (eEdge r_out).2 = -(eEdge r_in).2 := by
          nlinarith [sq_nonneg ((eEdge r_in).1 + (eEdge r_out).1),
                     sq_nonneg ((eEdge r_in).2 + (eEdge r_out).2)]
        have hj_prv : j.val - 1 < B.length := by omega
        have hj_cur : j.val < B.length := j.isLt
        have hj_nxt : j.val + 1 < B.length := by omega
        have hAdj_j : segment ℝ (B[j.val - 1]'hj_prv) (B[j.val]'hj_cur) ∩
            segment ℝ (B[j.val]'hj_cur) (B[j.val + 1]'hj_nxt) ⊆ {B[j.val]'hj_cur} := by
          have hm1 : (j.val - 1 + 1) % B.length = j.val := by
            rw [show j.val - 1 + 1 = j.val by omega]
            exact Nat.mod_eq_of_lt hj_cur
          have hm2 : (j.val - 1 + 2) % B.length = j.val + 1 := by
            rw [show j.val - 1 + 2 = j.val + 1 by omega]
            exact Nat.mod_eq_of_lt hj_nxt
          have h := hSimp_B.2.2.1 ⟨j.val - 1, hj_prv⟩
          simpa only [hGetCongr B hm1 (by omega) hj_cur, hGetCongr B hm2 (by omega) hj_nxt] using h
        have hv_in_eq : B[j.val]'hj_cur - B[j.val - 1]'hj_prv = LEdge r_in • eEdge r_in := by
          have h := (he_smul r_in).symm
          simpa only [vEdge, hGetCongr B (show r_in.val + 1 = j.val by dsimp [r_in]; omega) (by omega) hj_cur] using h
        have hv_out_eq : B[j.val + 1]'hj_nxt - B[j.val]'hj_cur = LEdge r_out • eEdge r_out :=
          (he_smul r_out).symm
        rcases le_total (LEdge r_out) (LEdge r_in) with hL_le | hL_ge
        · let lam : ℝ := LEdge r_out / LEdge r_in
          have hlam0 : 0 ≤ lam := div_nonneg (le_of_lt (hL_pos r_out)) (le_of_lt (hL_pos r_in))
          have hlam1 : lam ≤ 1 := div_le_one_of_le₀ hL_le (le_of_lt (hL_pos r_in))
          have hcomb : (1 - (1 - lam)) • (B[j.val - 1]'hj_prv) + (1 - lam) • (B[j.val]'hj_cur) =
              B[j.val + 1]'hj_nxt := by
            have hin_ne : LEdge r_in ≠ 0 := ne_of_gt (hL_pos r_in)
            have h1 : (B[j.val]'hj_cur).1 - (B[j.val - 1]'hj_prv).1 = LEdge r_in * (eEdge r_in).1 :=
              congrArg Prod.fst hv_in_eq
            have h2 : (B[j.val]'hj_cur).2 - (B[j.val - 1]'hj_prv).2 = LEdge r_in * (eEdge r_in).2 :=
              congrArg Prod.snd hv_in_eq
            have h3 : (B[j.val + 1]'hj_nxt).1 - (B[j.val]'hj_cur).1 = LEdge r_out * (eEdge r_out).1 :=
              congrArg Prod.fst hv_out_eq
            have h4 : (B[j.val + 1]'hj_nxt).2 - (B[j.val]'hj_cur).2 = LEdge r_out * (eEdge r_out).2 :=
              congrArg Prod.snd hv_out_eq
            have hcancel : lam * LEdge r_in = LEdge r_out := div_mul_cancel₀ _ hin_ne
            refine Prod.ext ?_ ?_
            · change (1 - (1 - lam)) * (B[j.val - 1]'hj_prv).1 + (1 - lam) * (B[j.val]'hj_cur).1 =
                (B[j.val + 1]'hj_nxt).1
              calc (1 - (1 - lam)) * (B[j.val - 1]'hj_prv).1 + (1 - lam) * (B[j.val]'hj_cur).1
                  = (B[j.val]'hj_cur).1 - lam * ((B[j.val]'hj_cur).1 - (B[j.val - 1]'hj_prv).1) := by ring
                _ = (B[j.val]'hj_cur).1 - (lam * LEdge r_in) * (eEdge r_in).1 := by rw [h1]; ring
                _ = (B[j.val]'hj_cur).1 + LEdge r_out * (eEdge r_out).1 := by rw [hcancel, he1_opp]; ring
                _ = (B[j.val + 1]'hj_nxt).1 := by linarith [h3]
            · change (1 - (1 - lam)) * (B[j.val - 1]'hj_prv).2 + (1 - lam) * (B[j.val]'hj_cur).2 =
                (B[j.val + 1]'hj_nxt).2
              calc (1 - (1 - lam)) * (B[j.val - 1]'hj_prv).2 + (1 - lam) * (B[j.val]'hj_cur).2
                  = (B[j.val]'hj_cur).2 - lam * ((B[j.val]'hj_cur).2 - (B[j.val - 1]'hj_prv).2) := by ring
                _ = (B[j.val]'hj_cur).2 - (lam * LEdge r_in) * (eEdge r_in).2 := by rw [h2]; ring
                _ = (B[j.val]'hj_cur).2 + LEdge r_out * (eEdge r_out).2 := by rw [hcancel, he2_opp]; ring
                _ = (B[j.val + 1]'hj_nxt).2 := by linarith [h4]
          have hmem1 : B[j.val + 1]'hj_nxt ∈ segment ℝ (B[j.val - 1]'hj_prv) (B[j.val]'hj_cur) := by
            rw [segment_eq_image]
            exact ⟨1 - lam, ⟨by linarith, by linarith⟩, hcomb⟩
          have hmem2 : B[j.val + 1]'hj_nxt ∈ segment ℝ (B[j.val]'hj_cur) (B[j.val + 1]'hj_nxt) :=
            right_mem_segment ℝ _ _
          have hEq : B[j.val + 1]'hj_nxt = B[j.val]'hj_cur :=
            Set.mem_singleton_iff.mp (hAdj_j ⟨hmem1, hmem2⟩)
          exact hB_consec_ne j.val hj_nxt hEq.symm
        · let mu : ℝ := LEdge r_in / LEdge r_out
          have hmu0 : 0 ≤ mu := div_nonneg (le_of_lt (hL_pos r_in)) (le_of_lt (hL_pos r_out))
          have hmu1 : mu ≤ 1 := div_le_one_of_le₀ hL_ge (le_of_lt (hL_pos r_out))
          have hcomb : (1 - mu) • (B[j.val]'hj_cur) + mu • (B[j.val + 1]'hj_nxt) =
              B[j.val - 1]'hj_prv := by
            have hout_ne : LEdge r_out ≠ 0 := ne_of_gt (hL_pos r_out)
            have h1 : (B[j.val]'hj_cur).1 - (B[j.val - 1]'hj_prv).1 = LEdge r_in * (eEdge r_in).1 :=
              congrArg Prod.fst hv_in_eq
            have h2 : (B[j.val]'hj_cur).2 - (B[j.val - 1]'hj_prv).2 = LEdge r_in * (eEdge r_in).2 :=
              congrArg Prod.snd hv_in_eq
            have h3 : (B[j.val + 1]'hj_nxt).1 - (B[j.val]'hj_cur).1 = LEdge r_out * (eEdge r_out).1 :=
              congrArg Prod.fst hv_out_eq
            have h4 : (B[j.val + 1]'hj_nxt).2 - (B[j.val]'hj_cur).2 = LEdge r_out * (eEdge r_out).2 :=
              congrArg Prod.snd hv_out_eq
            have hcancel : mu * LEdge r_out = LEdge r_in := div_mul_cancel₀ _ hout_ne
            refine Prod.ext ?_ ?_
            · change (1 - mu) * (B[j.val]'hj_cur).1 + mu * (B[j.val + 1]'hj_nxt).1 =
                (B[j.val - 1]'hj_prv).1
              calc (1 - mu) * (B[j.val]'hj_cur).1 + mu * (B[j.val + 1]'hj_nxt).1
                  = (B[j.val]'hj_cur).1 + mu * ((B[j.val + 1]'hj_nxt).1 - (B[j.val]'hj_cur).1) := by ring
                _ = (B[j.val]'hj_cur).1 + (mu * LEdge r_out) * (eEdge r_out).1 := by rw [h3]; ring
                _ = (B[j.val]'hj_cur).1 - LEdge r_in * (eEdge r_in).1 := by rw [hcancel, he1_opp]; ring
                _ = (B[j.val - 1]'hj_prv).1 := by linarith [h1]
            · change (1 - mu) * (B[j.val]'hj_cur).2 + mu * (B[j.val + 1]'hj_nxt).2 =
                (B[j.val - 1]'hj_prv).2
              calc (1 - mu) * (B[j.val]'hj_cur).2 + mu * (B[j.val + 1]'hj_nxt).2
                  = (B[j.val]'hj_cur).2 + mu * ((B[j.val + 1]'hj_nxt).2 - (B[j.val]'hj_cur).2) := by ring
                _ = (B[j.val]'hj_cur).2 + (mu * LEdge r_out) * (eEdge r_out).2 := by rw [h4]; ring
                _ = (B[j.val]'hj_cur).2 - LEdge r_in * (eEdge r_in).2 := by rw [hcancel, he2_opp]; ring
                _ = (B[j.val - 1]'hj_prv).2 := by linarith [h2]
          have hmem1 : B[j.val - 1]'hj_prv ∈ segment ℝ (B[j.val - 1]'hj_prv) (B[j.val]'hj_cur) :=
            left_mem_segment ℝ _ _
          have hmem2 : B[j.val - 1]'hj_prv ∈ segment ℝ (B[j.val]'hj_cur) (B[j.val + 1]'hj_nxt) := by
            rw [segment_eq_image]
            exact ⟨mu, ⟨hmu0, hmu1⟩, hcomb⟩
          have hEq : B[j.val - 1]'hj_prv = B[j.val]'hj_cur :=
            Set.mem_singleton_iff.mp (hAdj_j ⟨hmem1, hmem2⟩)
          exact hB_consec_ne (j.val - 1) (by omega)
            (hEq.trans (hGetCongr B (by omega) hj_cur _))

    let wBis : (j : ℕ) → 0 < j → j < K → ℝ × ℝ := fun j hj0 hjK =>
      let ein := eEdge ⟨j - 1, by omega⟩
      let eout := eEdge ⟨j, by omega⟩
      (ein.1 + eout.1, ein.2 + eout.2)

    let ell : (j : ℕ) → 0 < j → j < K → (ℝ × ℝ) → ℝ := fun j hj0 hjK z =>
      (wBis j hj0 hjK).1 * z.1 + (wBis j hj0 hjK).2 * z.2

    have hIntProps : ∀ (j : ℕ) (hj0 : 0 < j) (hjK : j < K),
        let jf : Fin B.length := ⟨j, by omega⟩
        let r_in : Fin K := ⟨j - 1, by omega⟩
        let r_out : Fin K := ⟨j, by omega⟩
        uVec jf = ((wBis j hj0 hjK).2, -(wBis j hj0 hjK).1) ∧
        (uVec jf).1 ^ 2 + (uVec jf).2 ^ 2 = 2 * cCos jf ∧
        uVec jf ≠ (0, 0) ∧
        ell j hj0 hjK (uVec jf) = 0 ∧
        ell j hj0 hjK (eEdge r_in) = cCos jf ∧
        ell j hj0 hjK (eEdge r_out) = cCos jf ∧
        (∀ z : ℝ × ℝ, |ell j hj0 hjK z| ≤ 2 * (|z.1| + |z.2|)) ∧
        det2D (eEdge r_in) (uVec jf) = -cCos jf ∧
        det2D (eEdge r_out) (uVec jf) = -cCos jf := by
      intro j hj0 hjK jf r_in r_out
      have hj_ne0 : jf.val ≠ 0 := by dsimp [jf]; omega
      have hj_neK : jf.val ≠ B.length - 1 := by dsimp [jf]; omega
      have hj_neK' : jf.val ≠ K := hj_neK
      have hu_eq : uVec jf = ccmRightNorm2D (eEdge r_in) + ccmRightNorm2D (eEdge r_out) := by
        rw [huVec_spec jf]
        dsimp only
        rw [hDifNeg hj_ne0, hDifNeg hj_neK]
        congr 2
        exact congrArg (ccmUnitVec2D _) (hGetCongr B (by dsimp [jf, r_in]; omega) _ _)
      have hc_eq : cCos jf = 1 + ((eEdge r_in).1 * (eEdge r_out).1 + (eEdge r_in).2 * (eEdge r_out).2) := by
        dsimp only [cCos]
        rw [hDifNeg hj_ne0, hDifNeg hj_neK']
      have hu_in := he_unit r_in
      have hu_out := he_unit r_out
      have hu_w : uVec jf = ((wBis j hj0 hjK).2, -(wBis j hj0 hjK).1) := by
        rw [hu_eq]
        dsimp only [ccmRightNorm2D, wBis]
        exact Prod.ext rfl (by dsimp; ring)
      have hsq_u : (uVec jf).1 ^ 2 + (uVec jf).2 ^ 2 = 2 * cCos jf := by
        rw [hu_w, hc_eq]
        dsimp only [wBis]
        linarith
      have hu_ne : uVec jf ≠ (0, 0) := by
        intro h0
        rw [h0] at hsq_u
        dsimp at hsq_u
        linarith [hc_pos jf]
      have hell_u : ell j hj0 hjK (uVec jf) = 0 := by
        rw [hu_w]
        dsimp only [ell]
        ring
      have hell_in : ell j hj0 hjK (eEdge r_in) = cCos jf := by
        rw [hc_eq]
        dsimp only [ell, wBis]
        linarith
      have hell_out : ell j hj0 hjK (eEdge r_out) = cCos jf := by
        rw [hc_eq]
        dsimp only [ell, wBis]
        linarith
      have hell_bound : ∀ z : ℝ × ℝ, |ell j hj0 hjK z| ≤ 2 * (|z.1| + |z.2|) := by
        intro z
        obtain ⟨hain1, hain2⟩ := he_abs r_in
        obtain ⟨haout1, haout2⟩ := he_abs r_out
        have hw1 : |(wBis j hj0 hjK).1| ≤ 2 := by
          dsimp only [wBis]
          linarith [abs_add_le (eEdge r_in).1 (eEdge r_out).1]
        have hw2 : |(wBis j hj0 hjK).2| ≤ 2 := by
          dsimp only [wBis]
          linarith [abs_add_le (eEdge r_in).2 (eEdge r_out).2]
        calc |ell j hj0 hjK z|
            ≤ |(wBis j hj0 hjK).1 * z.1| + |(wBis j hj0 hjK).2 * z.2| := abs_add_le _ _
          _ = |(wBis j hj0 hjK).1| * |z.1| + |(wBis j hj0 hjK).2| * |z.2| := by rw [abs_mul, abs_mul]
          _ ≤ 2 * |z.1| + 2 * |z.2| :=
              add_le_add (mul_le_mul_of_nonneg_right hw1 (abs_nonneg _))
                         (mul_le_mul_of_nonneg_right hw2 (abs_nonneg _))
          _ = 2 * (|z.1| + |z.2|) := by ring
      have hdet_in : det2D (eEdge r_in) (uVec jf) = -cCos jf := by
        rw [hu_w, hc_eq]
        dsimp only [det2D, wBis]
        linarith
      have hdet_out : det2D (eEdge r_out) (uVec jf) = -cCos jf := by
        rw [hu_w, hc_eq]
        dsimp only [det2D, wBis]
        linarith
      exact ⟨hu_w, hsq_u, hu_ne, hell_u, hell_in, hell_out, hell_bound, hdet_in, hdet_out⟩

    have hDetEdgeMiter : ∀ r : Fin K,
        det2D (eEdge r) (uVec ⟨r.val, by omega⟩) = -cCos ⟨r.val, by omega⟩ ∧
        det2D (eEdge r) (uVec ⟨r.val + 1, by omega⟩) = -cCos ⟨r.val + 1, by omega⟩ := by
      intro r
      constructor
      · by_cases hr0 : r.val = 0
        · have hu0 : uVec ⟨r.val, by omega⟩ =
              ((0 : ℝ), -LEdge ⟨0, hK_pos⟩ / ((B[1]'(by omega)).1 - (B[0]'hB_pos).1)) := by
            rw [huVec_spec ⟨r.val, by omega⟩]
            dsimp only [LEdge, vEdge]
            rw [hDifPos hr0, hGetCongr B hr0 _ hB_pos]
          have hc0 : cCos ⟨r.val, by omega⟩ = 1 := by
            dsimp only [cCos]
            rw [hDifPos hr0]
          have hr_eq : r = ⟨0, hK_pos⟩ := Fin.ext hr0
          have he0 : eEdge r = eEdge ⟨0, hK_pos⟩ := congrArg eEdge hr_eq
          have hdx_pos : (0 : ℝ) < (B[1]'(by omega)).1 - (B[0]'hB_pos).1 := by
            linarith [hB0_lt_B1 hB_pos (by omega)]
          have hdx_ne : (B[1]'(by omega)).1 - (B[0]'hB_pos).1 ≠ 0 := ne_of_gt hdx_pos
          have hL0_ne : LEdge ⟨0, hK_pos⟩ ≠ 0 := ne_of_gt (hL_pos ⟨0, hK_pos⟩)
          rw [hu0, hc0, he0]
          change (((B[1]'(by omega)).1 - (B[0]'hB_pos).1) / LEdge ⟨0, hK_pos⟩) *
              (-LEdge ⟨0, hK_pos⟩ / ((B[1]'(by omega)).1 - (B[0]'hB_pos).1)) -
            (((B[1]'(by omega)).2 - (B[0]'hB_pos).2) / LEdge ⟨0, hK_pos⟩) * 0 = -1
          field_simp [hL0_ne, hdx_ne]
          ring
        · exact (hIntProps r.val (by omega) r.isLt).2.2.2.2.2.2.2.2
      · by_cases hr1 : r.val + 1 = K
        · have hr1_B : r.val + 1 = B.length - 1 := hr1
          have hr1_ne0 : r.val + 1 ≠ 0 := by omega
          have huK : uVec ⟨r.val + 1, by omega⟩ =
              ((0 : ℝ), LEdge ⟨K - 1, by omega⟩ / ((B[K - 1]'(by omega)).1 - (B[K]'(by omega)).1)) := by
            rw [huVec_spec ⟨r.val + 1, by omega⟩]
            dsimp only [LEdge, vEdge]
            rw [hDifNeg hr1_ne0, hDifPos hr1_B, hGetCongr B hr1 _ (by omega),
              hGetCongr B (show (⟨K - 1, by omega⟩ : Fin K).val + 1 = K by dsimp; omega) _ (by omega)]
          have hcK : cCos ⟨r.val + 1, by omega⟩ = 1 := by
            dsimp only [cCos]
            rw [hDifNeg hr1_ne0, hDifPos hr1]
          have hr_eq : r = ⟨K - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have heK : eEdge r = eEdge ⟨K - 1, by omega⟩ := congrArg eEdge hr_eq
          have hdx_pos : (0 : ℝ) < (B[K - 1]'(by omega)).1 - (B[K]'(by omega)).1 := by
            have hlt := hBK_lt_BKm1 (by omega) (by omega)
            have h1 : B[B.length - 1]'(by omega) = B[K]'(by omega) := rfl
            have h2 : B[B.length - 2]'(by omega) = B[K - 1]'(by omega) :=
              hGetCongr B (by omega) _ _
            linarith [congrArg Prod.fst h1, congrArg Prod.fst h2]
          have hdx_ne : (B[K - 1]'(by omega)).1 - (B[K]'(by omega)).1 ≠ 0 := ne_of_gt hdx_pos
          have hLK_ne : LEdge ⟨K - 1, by omega⟩ ≠ 0 := ne_of_gt (hL_pos ⟨K - 1, by omega⟩)
          rw [huK, hcK, heK]
          have hB_idx : B[(⟨K - 1, by omega⟩ : Fin K).val + 1]'(by omega) = B[K]'(by omega) :=
            hGetCongr B (by dsimp; omega) _ _
          change ((B[(⟨K - 1, by omega⟩ : Fin K).val + 1]'(by omega) - B[K - 1]'(by omega)).1 /
              LEdge ⟨K - 1, by omega⟩) *
              (LEdge ⟨K - 1, by omega⟩ / ((B[K - 1]'(by omega)).1 - (B[K]'(by omega)).1)) -
            ((B[(⟨K - 1, by omega⟩ : Fin K).val + 1]'(by omega) - B[K - 1]'(by omega)).2 /
              LEdge ⟨K - 1, by omega⟩) * 0 = -1
          rw [hB_idx]
          change (((B[K]'(by omega)).1 - (B[K - 1]'(by omega)).1) / LEdge ⟨K - 1, by omega⟩) *
              (LEdge ⟨K - 1, by omega⟩ / ((B[K - 1]'(by omega)).1 - (B[K]'(by omega)).1)) -
            (((B[K]'(by omega)).2 - (B[K - 1]'(by omega)).2) / LEdge ⟨K - 1, by omega⟩) * 0 = -1
          field_simp [hLK_ne, hdx_ne]
          ring
        · exact (hIntProps (r.val + 1) (by omega) (by omega)).2.2.2.2.2.2.2.1

    obtain ⟨j_umax, _, hj_umax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin B.length))
      (fun j => |(uVec j).1| + |(uVec j).2|) ⟨⟨0, hB_pos⟩, Finset.mem_univ _⟩
    let U_max : ℝ := 2 + (|(uVec j_umax).1| + |(uVec j_umax).2|)
    have hU_ge2 : 2 ≤ U_max := by
      dsimp only [U_max]
      linarith [abs_nonneg (uVec j_umax).1, abs_nonneg (uVec j_umax).2]
    have hU_pos : 0 < U_max := by linarith
    have hu_l1_lt : ∀ j : Fin B.length, |(uVec j).1| + |(uVec j).2| < U_max := by
      intro j
      have hle := hj_umax j (Finset.mem_univ j)
      dsimp only [U_max]
      linarith
    have hu_norm_lt : ∀ j : Fin B.length, ‖uVec j‖ < U_max := by
      intro j
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact lt_of_le_of_lt (max_le (by linarith [abs_nonneg (uVec j).2])
                                  (by linarith [abs_nonneg (uVec j).1])) (hu_l1_lt j)

    obtain ⟨r_lmin, _, hr_lmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin K))
      LEdge ⟨⟨0, hK_pos⟩, Finset.mem_univ _⟩
    let L_min : ℝ := LEdge r_lmin
    have hLmin_pos : 0 < L_min := hL_pos r_lmin
    have hLmin_le : ∀ r : Fin K, L_min ≤ LEdge r := fun r => hr_lmin r (Finset.mem_univ r)

    obtain ⟨j_cmin, _, hj_cmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin B.length))
      cCos ⟨⟨0, hB_pos⟩, Finset.mem_univ _⟩
    let c_min : ℝ := cCos j_cmin
    have hcmin_pos : 0 < c_min := hc_pos j_cmin
    have hcmin_le : ∀ j : Fin B.length, c_min ≤ cCos j := fun j => hj_cmin j (Finset.mem_univ j)

    let segB : Fin K → Set (ℝ × ℝ) := fun r =>
      segment ℝ (B[r.val]'(by omega)) (B[r.val + 1]'(by omega))

    have hFarSepExists : ∀ p : Fin K × Fin K,
        ∃ d : ℝ, 0 < d ∧
          (p.1.val + 2 ≤ p.2.val → ∀ x ∈ segB p.1, ∀ y ∈ segB p.2, d ≤ ‖x - y‖) := by
      intro p
      by_cases hfar : p.1.val + 2 ≤ p.2.val
      · have hCompSeg : ∀ r : Fin K, IsCompact (segB r) := by
          intro r
          dsimp only [segB]
          rw [segment_eq_image]
          refine isCompact_Icc.image ?_
          exact (((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const))
        have hNeSeg : ∀ r : Fin K, (segB r).Nonempty :=
          fun r => ⟨B[r.val]'(by omega), left_mem_segment ℝ _ _⟩
        have hDisjPair : Disjoint (segB p.1) (segB p.2) := by
          have hm1 : (p.1.val + 1) % B.length = p.1.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hm2 : (p.2.val + 1) % B.length = p.2.val + 1 := Nat.mod_eq_of_lt (by omega)
          have h := hSimp_B.2.2.2 ⟨p.1.val, by omega⟩ ⟨p.2.val, by omega⟩
            (by dsimp; omega) (by dsimp; rw [hm1]; omega) (by dsimp; rw [hm2]; omega)
          simpa only [segB, hGetCongr B hm1 (by omega) (by omega), hGetCongr B hm2 (by omega) (by omega)] using h
        obtain ⟨pq₀, hpq₀_mem, hpq₀_min⟩ :=
          ((hCompSeg p.1).prod (hCompSeg p.2)).exists_isMinOn
            ((hNeSeg p.1).prod (hNeSeg p.2))
            (continuous_fst.sub continuous_snd).norm.continuousOn
        have hne_pq : pq₀.1 ≠ pq₀.2 := fun hEq =>
          Set.disjoint_left.mp hDisjPair hpq₀_mem.1 (hEq ▸ hpq₀_mem.2)
        refine ⟨‖pq₀.1 - pq₀.2‖, norm_sub_pos_iff.mpr hne_pq, ?_⟩
        intro _ x hx y hy
        exact isMinOn_iff.mp hpq₀_min (x, y) ⟨hx, hy⟩
      · exact ⟨1, by norm_num, fun h => absurd h hfar⟩

    let dPair : Fin K × Fin K → ℝ := fun p => Classical.choose (hFarSepExists p)
    have hdPair_pos : ∀ p : Fin K × Fin K, 0 < dPair p :=
      fun p => (Classical.choose_spec (hFarSepExists p)).1
    have hdPair_le : ∀ (r s : Fin K), r.val + 2 ≤ s.val →
        ∀ x ∈ segB r, ∀ y ∈ segB s, dPair (r, s) ≤ ‖x - y‖ :=
      fun r s h x hx y hy => (Classical.choose_spec (hFarSepExists (r, s))).2 h x hx y hy

    obtain ⟨p_dmin, _, hp_dmin⟩ := Finset.exists_min_image
      (Finset.univ : Finset (Fin K × Fin K)) dPair
      ⟨(⟨0, hK_pos⟩, ⟨0, hK_pos⟩), Finset.mem_univ _⟩
    let d_sep : ℝ := dPair p_dmin
    have hdsep_pos : 0 < d_sep := hdPair_pos p_dmin
    have hdsep_le : ∀ (r s : Fin K), r.val + 2 ≤ s.val →
        ∀ x ∈ segB r, ∀ y ∈ segB s, d_sep ≤ ‖x - y‖ := by
      intro r s hrs x hx y hy
      exact le_trans (hp_dmin (r, s) (Finset.mem_univ _)) (hdPair_le r s hrs x hx y hy)

    let ε_miter : ℝ := min (L_min * c_min / (8 * U_max)) (d_sep / (4 * U_max))
    have hε_miter_pos : 0 < ε_miter :=
      lt_min (div_pos (mul_pos hLmin_pos hcmin_pos) (by linarith))
             (div_pos hdsep_pos (by linarith))

    refine ⟨ε_miter, U_max, hε_miter_pos, hU_pos, fun j => ⟨hu_l1_lt j, hu_norm_lt j⟩, ?_⟩
    intro ε hε_pos hε_le outerArc hArc_len hArc_get
    have hε_le1 : ε ≤ L_min * c_min / (8 * U_max) := le_trans hε_le (min_le_left _ _)
    have hε_le2 : ε ≤ d_sep / (4 * U_max) := le_trans hε_le (min_le_right _ _)
    have h2εU : 2 * ε * U_max ≤ (1 / 4 : ℝ) * (L_min * c_min) := by
      have h := (le_div_iff₀ (show (0 : ℝ) < 8 * U_max by linarith)).mp hε_le1
      linarith
    have hεU_dsep : ε * U_max ≤ d_sep / 4 := by
      have h := (le_div_iff₀ (show (0 : ℝ) < 4 * U_max by linarith)).mp hε_le2
      linarith

    have hSegShiftDist : ∀ (r : Fin K) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
        let p := ((1 : ℝ) - α) • (outerArc[r.val]'(by omega)) + α • (outerArc[r.val + 1]'(by omega))
        let p₀ := ((1 : ℝ) - α) • (B[r.val]'(by omega)) + α • (B[r.val + 1]'(by omega))
        p₀ ∈ segB r ∧ ‖p - p₀‖ < ε * U_max := by
      intro r α ⟨hα0, hα1⟩ p p₀
      have h1α0 : 0 ≤ 1 - α := by linarith
      have hp₀_mem : p₀ ∈ segB r := by
        dsimp only [segB, p₀]
        rw [segment_eq_image]
        exact ⟨α, ⟨hα0, hα1⟩, rfl⟩
      have hdiff : p - p₀ =
          ((1 : ℝ) - α) • (ε • uVec ⟨r.val, by omega⟩) + α • (ε • uVec ⟨r.val + 1, by omega⟩) := by
        dsimp only [p, p₀]
        rw [hArc_get r.val (by omega) (by omega), hArc_get (r.val + 1) (by omega) (by omega)]
        ext <;> simp <;> ring
      have hn0 : ‖ε • uVec ⟨r.val, by omega⟩‖ < ε * U_max := by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hε_pos)]
        exact mul_lt_mul_of_pos_left (hu_norm_lt ⟨r.val, by omega⟩) hε_pos
      have hn1 : ‖ε • uVec ⟨r.val + 1, by omega⟩‖ < ε * U_max := by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hε_pos)]
        exact mul_lt_mul_of_pos_left (hu_norm_lt ⟨r.val + 1, by omega⟩) hε_pos
      refine ⟨hp₀_mem, ?_⟩
      rw [hdiff]
      calc ‖((1 : ℝ) - α) • (ε • uVec ⟨r.val, by omega⟩) + α • (ε • uVec ⟨r.val + 1, by omega⟩)‖
          ≤ ‖((1 : ℝ) - α) • (ε • uVec ⟨r.val, by omega⟩)‖ + ‖α • (ε • uVec ⟨r.val + 1, by omega⟩)‖ :=
            norm_add_le _ _
        _ = ((1 : ℝ) - α) * ‖ε • uVec ⟨r.val, by omega⟩‖ + α * ‖ε • uVec ⟨r.val + 1, by omega⟩‖ := by
            rw [norm_smul ((1 : ℝ) - α), norm_smul α, Real.norm_of_nonneg h1α0, Real.norm_of_nonneg hα0]
        _ < ((1 : ℝ) - α) * (ε * U_max) + α * (ε * U_max) := by
            rcases eq_or_lt_of_le hα0 with rfl | hα_pos
            · linarith
            · have h1 : ((1 : ℝ) - α) * ‖ε • uVec ⟨r.val, by omega⟩‖ ≤
                  ((1 : ℝ) - α) * (ε * U_max) :=
                mul_le_mul_of_nonneg_left (le_of_lt hn0) h1α0
              have h2 : α * ‖ε • uVec ⟨r.val + 1, by omega⟩‖ < α * (ε * U_max) :=
                mul_lt_mul_of_pos_left hn1 hα_pos
              linarith
        _ = ε * U_max := by ring

    have hEdgeDetNeg : ∀ (r : ℕ) (hr : r + 1 < B.length) (hr' : r + 1 < outerArc.length),
        ∀ q ∈ segment ℝ (outerArc[r]'(Nat.lt_of_succ_lt hr')) (outerArc[r + 1]'hr'),
          det2D (B[r + 1]'hr - B[r]'(Nat.lt_of_succ_lt hr))
            (q - B[r]'(Nat.lt_of_succ_lt hr)) < 0 := by
      intro r hr hr' q hq
      rw [segment_eq_image] at hq
      rcases hq with ⟨α, ⟨hα0, hα1⟩, rfl⟩
      have h1α0 : 0 ≤ 1 - α := by linarith
      let rf : Fin K := ⟨r, by omega⟩
      have hr0 : r < B.length := Nat.lt_of_succ_lt hr
      have hAr0 := hArc_get r hr0 (Nat.lt_of_succ_lt hr')
      have hAr1 := hArc_get (r + 1) hr hr'
      dsimp only
      rw [hAr0, hAr1]
      have hv_eq : B[r + 1]'hr - B[r]'hr0 = LEdge rf • eEdge rf := (he_smul rf).symm
      obtain ⟨hd0, hd1⟩ := hDetEdgeMiter rf
      have hdet_id :
          det2D (B[r + 1]'hr - B[r]'hr0)
            ((((1 : ℝ) - α) • (B[r]'hr0 + ε • uVec ⟨r, hr0⟩) + α • (B[r + 1]'hr + ε • uVec ⟨r + 1, hr⟩)) -
              B[r]'hr0) =
          LEdge rf * (ε * (1 - α) * det2D (eEdge rf) (uVec ⟨r, hr0⟩) +
                      ε * α * det2D (eEdge rf) (uVec ⟨r + 1, hr⟩)) := by
        have hsub : (((1 : ℝ) - α) • (B[r]'hr0 + ε • uVec ⟨r, hr0⟩) +
            α • (B[r + 1]'hr + ε • uVec ⟨r + 1, hr⟩)) - B[r]'hr0 =
            α • (B[r + 1]'hr - B[r]'hr0) + (ε * (1 - α)) • uVec ⟨r, hr0⟩ +
              (ε * α) • uVec ⟨r + 1, hr⟩ := by
          ext <;> simp <;> ring
        rw [hsub, hv_eq]
        dsimp only [det2D]
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        ring
      rw [hdet_id, hd0, hd1]
      have hfac : LEdge rf * (ε * (1 - α) * -cCos ⟨r, hr0⟩ + ε * α * -cCos ⟨r + 1, hr⟩) =
          -(LEdge rf * ε) * ((1 - α) * cCos ⟨r, hr0⟩ + α * cCos ⟨r + 1, hr⟩) := by ring
      rw [hfac]
      have hcomb_pos : 0 < (1 - α) * cCos ⟨r, hr0⟩ + α * cCos ⟨r + 1, hr⟩ := by
        rcases eq_or_lt_of_le hα0 with rfl | hα_pos
        · simp [hc_pos ⟨r, hr0⟩]
        · exact add_pos_of_nonneg_of_pos
            (mul_nonneg h1α0 (le_of_lt (hc_pos ⟨r, hr0⟩)))
            (mul_pos hα_pos (hc_pos ⟨r + 1, hr⟩))
      have hLE_pos : 0 < LEdge rf * ε := mul_pos (hL_pos rf) hε_pos
      linarith [mul_pos hLE_pos hcomb_pos]

    have hBisStepPos : ∀ (j : ℕ) (hj0 : 0 < j) (hjK : j < K),
        0 < ell j hj0 hjK (outerArc[j]'(by omega) - outerArc[j - 1]'(by omega)) ∧
        0 < ell j hj0 hjK (outerArc[j + 1]'(by omega) - outerArc[j]'(by omega)) := by
      intro j hj0 hjK
      obtain ⟨_, _, _, hell_u, hell_in, hell_out, hell_bnd, _, _⟩ := hIntProps j hj0 hjK
      let jf : Fin B.length := ⟨j, by omega⟩
      let jprv : Fin B.length := ⟨j - 1, by omega⟩
      let jnxt : Fin B.length := ⟨j + 1, by omega⟩
      let r_in : Fin K := ⟨j - 1, by omega⟩
      let r_out : Fin K := ⟨j, by omega⟩
      have hLC_ge : L_min * c_min ≤ LEdge r_in * cCos jf :=
        mul_le_mul (hLmin_le r_in) (hcmin_le jf) (le_of_lt hcmin_pos) (le_of_lt (hL_pos r_in))
      have hLC_ge' : L_min * c_min ≤ LEdge r_out * cCos jf :=
        mul_le_mul (hLmin_le r_out) (hcmin_le jf) (le_of_lt hcmin_pos) (le_of_lt (hL_pos r_out))
      have hLC_pos : 0 < L_min * c_min := mul_pos hLmin_pos hcmin_pos
      have hbnd_prv : |ell j hj0 hjK (uVec jprv)| ≤ 2 * U_max :=
        le_trans (hell_bnd (uVec jprv)) (by linarith [hu_l1_lt jprv])
      have hbnd_nxt : |ell j hj0 hjK (uVec jnxt)| ≤ 2 * U_max :=
        le_trans (hell_bnd (uVec jnxt)) (by linarith [hu_l1_lt jnxt])
      constructor
      · have hdiff : outerArc[j]'(by omega) - outerArc[j - 1]'(by omega) =
            LEdge r_in • eEdge r_in + ε • uVec jf - ε • uVec jprv := by
          rw [hArc_get j (by omega) (by omega), hArc_get (j - 1) (by omega) (by omega)]
          have hv : B[j]'(by omega) - B[j - 1]'(by omega) = LEdge r_in • eEdge r_in := by
            have h := (he_smul r_in).symm
            simpa only [vEdge, hGetCongr B (show r_in.val + 1 = j by dsimp [r_in]; omega) (by omega) (by omega)] using h
          calc (B[j]'(by omega) + ε • uVec jf) - (B[j - 1]'(by omega) + ε • uVec jprv)
              = (B[j]'(by omega) - B[j - 1]'(by omega)) + ε • uVec jf - ε • uVec jprv := by
                  ext <;> simp <;> ring
            _ = LEdge r_in • eEdge r_in + ε • uVec jf - ε • uVec jprv := by rw [hv]
        have hell_calc : ell j hj0 hjK (outerArc[j]'(by omega) - outerArc[j - 1]'(by omega)) =
            LEdge r_in * cCos jf - ε * ell j hj0 hjK (uVec jprv) := by
          rw [hdiff]
          calc ell j hj0 hjK (LEdge r_in • eEdge r_in + ε • uVec jf - ε • uVec jprv)
              = LEdge r_in * ell j hj0 hjK (eEdge r_in) + ε * ell j hj0 hjK (uVec jf) -
                  ε * ell j hj0 hjK (uVec jprv) := by dsimp [ell]; ring
            _ = LEdge r_in * cCos jf - ε * ell j hj0 hjK (uVec jprv) := by
                  rw [hell_in, hell_u]; ring
        rw [hell_calc]
        have h_abs := (abs_le.mp hbnd_prv).2
        have hε_ell : ε * ell j hj0 hjK (uVec jprv) ≤ 2 * ε * U_max := by
          have := mul_le_mul_of_nonneg_left h_abs (le_of_lt hε_pos)
          linarith
        linarith
      · have hdiff : outerArc[j + 1]'(by omega) - outerArc[j]'(by omega) =
            LEdge r_out • eEdge r_out + ε • uVec jnxt - ε • uVec jf := by
          rw [hArc_get (j + 1) (by omega) (by omega), hArc_get j (by omega) (by omega)]
          have hv : B[j + 1]'(by omega) - B[j]'(by omega) = LEdge r_out • eEdge r_out :=
            (he_smul r_out).symm
          calc (B[j + 1]'(by omega) + ε • uVec jnxt) - (B[j]'(by omega) + ε • uVec jf)
              = (B[j + 1]'(by omega) - B[j]'(by omega)) + ε • uVec jnxt - ε • uVec jf := by
                  ext <;> simp <;> ring
            _ = LEdge r_out • eEdge r_out + ε • uVec jnxt - ε • uVec jf := by rw [hv]
        have hell_calc : ell j hj0 hjK (outerArc[j + 1]'(by omega) - outerArc[j]'(by omega)) =
            LEdge r_out * cCos jf + ε * ell j hj0 hjK (uVec jnxt) := by
          rw [hdiff]
          calc ell j hj0 hjK (LEdge r_out • eEdge r_out + ε • uVec jnxt - ε • uVec jf)
              = LEdge r_out * ell j hj0 hjK (eEdge r_out) + ε * ell j hj0 hjK (uVec jnxt) -
                  ε * ell j hj0 hjK (uVec jf) := by dsimp [ell]; ring
            _ = LEdge r_out * cCos jf + ε * ell j hj0 hjK (uVec jnxt) := by
                  rw [hell_out, hell_u]; ring
        rw [hell_calc]
        have h_abs := (abs_le.mp hbnd_nxt).1
        have hε_ell : -(2 * ε * U_max) ≤ ε * ell j hj0 hjK (uVec jnxt) := by
          have := mul_le_mul_of_nonneg_left h_abs (le_of_lt hε_pos)
          linarith
        linarith

    refine ⟨?_, ?_, hEdgeDetNeg, hSegShiftDist⟩
    · refine ⟨by omega, ?_, ?_, ?_⟩
      · intro r hr
        by_cases hr0 : r = 0
        · subst hr0
          intro hEq
          have hpos := (hBisStepPos 1 (by omega) (by omega)).1
          have hsub : outerArc[1]'hr - outerArc[0]'(Nat.lt_of_succ_lt hr) = (0, 0) := by
            rw [hEq]; exact sub_self _
          have hzero : ell 1 (by omega) (by omega)
              (outerArc[1]'(by omega) - outerArc[0]'(by omega)) = 0 := by
            rw [hsub]; dsimp [ell]; ring
          linarith
        · intro hEq
          have hpos := (hBisStepPos r (by omega) (by omega)).2
          have hsub : outerArc[r + 1]'hr - outerArc[r]'(Nat.lt_of_succ_lt hr) = (0, 0) := by
            rw [hEq]; exact sub_self _
          have hzero : ell r (by omega) (by omega)
              (outerArc[r + 1]'(by omega) - outerArc[r]'(by omega)) = 0 := by
            rw [hsub]; dsimp [ell]; ring
          linarith
      · intro r hr q ⟨hq1, hq2⟩
        rw [segment_eq_image] at hq1 hq2
        rcases hq1 with ⟨α, ⟨hα0, hα1⟩, rfl⟩
        rcases hq2 with ⟨β, ⟨hβ0, hβ1⟩, hEq⟩
        dsimp only at hEq ⊢
        let j : ℕ := r + 1
        have hj0 : 0 < j := by omega
        have hjK : j < K := by omega
        obtain ⟨hstep_in, hstep_out⟩ := hBisStepPos j hj0 hjK
        have h1α0 : 0 ≤ 1 - α := by linarith
        have hell_lhs : ell j hj0 hjK
            ((((1 : ℝ) - α) • (outerArc[r]'(by omega)) + α • (outerArc[r + 1]'(by omega))) -
              outerArc[j]'(by omega)) =
            -(1 - α) * ell j hj0 hjK (outerArc[j]'(by omega) - outerArc[j - 1]'(by omega)) := by
          have h0_idx : outerArc[r]'(by omega) = outerArc[j - 1]'(by omega) := rfl
          have h1_idx : outerArc[r + 1]'(by omega) = outerArc[j]'(by omega) := rfl
          rw [h0_idx, h1_idx]
          dsimp only [ell]
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          ring
        have hell_rhs : ell j hj0 hjK
            ((((1 : ℝ) - β) • (outerArc[r + 1]'(by omega)) + β • (outerArc[r + 2]'hr)) -
              outerArc[j]'(by omega)) =
            β * ell j hj0 hjK (outerArc[j + 1]'(by omega) - outerArc[j]'(by omega)) := by
          have h1_idx : outerArc[r + 1]'(by omega) = outerArc[j]'(by omega) := rfl
          have h2_idx : outerArc[r + 2]'hr = outerArc[j + 1]'(by omega) := rfl
          rw [h1_idx, h2_idx]
          dsimp only [ell]
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          ring
        have heq_ell :
            -(1 - α) * ell j hj0 hjK (outerArc[j]'(by omega) - outerArc[j - 1]'(by omega)) =
            β * ell j hj0 hjK (outerArc[j + 1]'(by omega) - outerArc[j]'(by omega)) := by
          rw [← hell_lhs, ← hell_rhs, hEq]
        have h_nonneg1 : 0 ≤ (1 - α) * ell j hj0 hjK (outerArc[j]'(by omega) - outerArc[j - 1]'(by omega)) :=
          mul_nonneg h1α0 (le_of_lt hstep_in)
        have h_nonneg2 : 0 ≤ β * ell j hj0 hjK (outerArc[j + 1]'(by omega) - outerArc[j]'(by omega)) :=
          mul_nonneg hβ0 (le_of_lt hstep_out)
        have h_prod_zero : β * ell j hj0 hjK (outerArc[j + 1]'(by omega) - outerArc[j]'(by omega)) = 0 := by
          linarith
        have hβ_zero : β = 0 := (mul_eq_zero.mp h_prod_zero).resolve_right (ne_of_gt hstep_out)
        rw [Set.mem_singleton_iff, ← hEq, hβ_zero]
        simp
      · intro r s hr hs hrs
        rw [Set.disjoint_left]
        intro q hqr hqs
        rw [segment_eq_image] at hqr hqs
        rcases hqr with ⟨α, hα, rfl⟩
        rcases hqs with ⟨β, hβ, hEq⟩
        dsimp only at hEq
        let rf : Fin K := ⟨r, by omega⟩
        let sf : Fin K := ⟨s, by omega⟩
        obtain ⟨hp₀_mem, hdist_p⟩ := hSegShiftDist rf α hα
        obtain ⟨hq₀_mem, hdist_q⟩ := hSegShiftDist sf β hβ
        have hsep : d_sep ≤ ‖(((1 : ℝ) - α) • (B[r]'(by omega)) + α • (B[r + 1]'(by omega))) -
            (((1 : ℝ) - β) • (B[s]'(by omega)) + β • (B[s + 1]'(by omega)))‖ :=
          hdsep_le rf sf (by dsimp [rf, sf]; omega) _ hp₀_mem _ hq₀_mem
        let p := ((1 : ℝ) - α) • (outerArc[r]'(by omega)) + α • (outerArc[r + 1]'hr)
        let q' := ((1 : ℝ) - β) • (outerArc[s]'(by omega)) + β • (outerArc[s + 1]'hs)
        let p₀ := ((1 : ℝ) - α) • (B[r]'(by omega)) + α • (B[r + 1]'(by omega))
        let q₀ := ((1 : ℝ) - β) • (B[s]'(by omega)) + β • (B[s + 1]'(by omega))
        have hpq_eq : p = q' := hEq.symm
        have htri : ‖p₀ - q₀‖ ≤ ‖p - p₀‖ + ‖q' - q₀‖ := by
          calc ‖p₀ - q₀‖ = ‖(p₀ - p) + (q' - q₀)‖ := by rw [hpq_eq]; congr 1; abel
            _ ≤ ‖p₀ - p‖ + ‖q' - q₀‖ := norm_add_le _ _
            _ = ‖p - p₀‖ + ‖q' - q₀‖ := by rw [norm_sub_rev]
        linarith
    · rw [Set.disjoint_left]
      intro q hqA hqB
      rcases Set.mem_iUnion.mp hqA with ⟨ri, hq_r⟩
      rcases Set.mem_iUnion.mp hqB with ⟨si, hq_s⟩
      let r : ℕ := ri.val
      let s : ℕ := si.val
      have hrK : r < K := by dsimp [r, K]; have := ri.isLt; omega
      have hsK : s < K := by dsimp [s, K]; have := si.isLt; omega
      have hq_r' : q ∈ segment ℝ (outerArc[r]'(by omega)) (outerArc[r + 1]'(by omega)) := hq_r
      have hq_s' : q ∈ segment ℝ (B[s]'(by omega)) (B[s + 1]'(by omega)) := hq_s
      by_cases h_eq : r = s
      · have hlt0 := hEdgeDetNeg r (by omega) (by omega) q hq_r'
        have hq_s'' : q ∈ segment ℝ (B[r]'(by omega)) (B[r + 1]'(by omega)) := by
          simpa only [hGetCongr B h_eq.symm (by omega) (by omega),
            hGetCongr B (show s + 1 = r + 1 by omega) (by omega) (by omega)] using hq_s'
        rw [segment_eq_image] at hq_s''
        rcases hq_s'' with ⟨β, _, rfl⟩
        dsimp only at hlt0
        have hzero : det2D (B[r + 1]'(by omega) - B[r]'(by omega))
            ((((1 : ℝ) - β) • (B[r]'(by omega)) + β • (B[r + 1]'(by omega))) - B[r]'(by omega)) = 0 := by
          dsimp only [det2D]
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          ring
        linarith
      · by_cases h_adj1 : s + 1 = r
        · have hr_pos : 0 < r := by omega
          obtain ⟨_, _, hu_ne, hell_u, hell_in, _, _, _, _⟩ := hIntProps r hr_pos hrK
          obtain ⟨_, hstep_out⟩ := hBisStepPos r hr_pos hrK
          rw [segment_eq_image] at hq_r' hq_s'
          rcases hq_r' with ⟨α, ⟨hα0, hα1⟩, hq_r_eq⟩
          rcases hq_s' with ⟨β, ⟨hβ0, hβ1⟩, hq_s_eq⟩
          dsimp only at hq_r_eq hq_s_eq
          have h1β0 : 0 ≤ 1 - β := by linarith
          have hell_1 : ell r hr_pos hrK (q - B[r]'(by omega)) =
              α * ell r hr_pos hrK (outerArc[r + 1]'(by omega) - outerArc[r]'(by omega)) := by
            have hsub : q - B[r]'(by omega) =
                ε • uVec ⟨r, by omega⟩ +
                  α • (outerArc[r + 1]'(by omega) - outerArc[r]'(by omega)) := by
              rw [← hq_r_eq, hArc_get r (by omega) (by omega)]
              ext <;> simp <;> ring
            rw [hsub]
            calc ell r hr_pos hrK (ε • uVec ⟨r, by omega⟩ +
                  α • (outerArc[r + 1]'(by omega) - outerArc[r]'(by omega)))
                = ε * ell r hr_pos hrK (uVec ⟨r, by omega⟩) +
                  α * ell r hr_pos hrK (outerArc[r + 1]'(by omega) - outerArc[r]'(by omega)) := by
                    dsimp [ell]; ring
              _ = α * ell r hr_pos hrK (outerArc[r + 1]'(by omega) - outerArc[r]'(by omega)) := by
                    rw [hell_u]; ring
          have hell_2 : ell r hr_pos hrK (q - B[r]'(by omega)) =
              -(1 - β) * (LEdge ⟨r - 1, by omega⟩ * cCos ⟨r, by omega⟩) := by
            have hs_eq0 : B[s]'(by omega) = B[r - 1]'(by omega) := hGetCongr B (by omega) _ _
            have hs_eq1 : B[s + 1]'(by omega) = B[r]'(by omega) := hGetCongr B h_adj1 _ _
            have hv : B[r]'(by omega) - B[r - 1]'(by omega) =
                LEdge ⟨r - 1, by omega⟩ • eEdge ⟨r - 1, by omega⟩ := by
              have h := (he_smul ⟨r - 1, by omega⟩).symm
              simpa only [vEdge, hGetCongr B (show r - 1 + 1 = r by omega) (by omega) (by omega)] using h
            have hsub : q - B[r]'(by omega) =
                (-(1 - β) * LEdge ⟨r - 1, by omega⟩) • eEdge ⟨r - 1, by omega⟩ := by
              rw [← hq_s_eq, hs_eq0, hs_eq1]
              have hsub0 : (((1 : ℝ) - β) • (B[r - 1]'(by omega)) + β • (B[r]'(by omega))) - B[r]'(by omega) =
                  (-(1 - β)) • (B[r]'(by omega) - B[r - 1]'(by omega)) := by
                ext <;> simp <;> ring
              rw [hsub0, hv, smul_smul]
            rw [hsub]
            calc ell r hr_pos hrK (((-(1 - β) * LEdge ⟨r - 1, by omega⟩)) • eEdge ⟨r - 1, by omega⟩)
                = (-(1 - β) * LEdge ⟨r - 1, by omega⟩) * ell r hr_pos hrK (eEdge ⟨r - 1, by omega⟩) := by
                    dsimp [ell]; ring
              _ = -(1 - β) * (LEdge ⟨r - 1, by omega⟩ * cCos ⟨r, by omega⟩) := by
                    rw [hell_in]; ring
          have hLC_pos : 0 < LEdge ⟨r - 1, by omega⟩ * cCos ⟨r, by omega⟩ :=
            mul_pos (hL_pos _) (hc_pos _)
          have h_nn1 : 0 ≤ α * ell r hr_pos hrK (outerArc[r + 1]'(by omega) - outerArc[r]'(by omega)) :=
            mul_nonneg hα0 (le_of_lt hstep_out)
          have h_nn2 : 0 ≤ (1 - β) * (LEdge ⟨r - 1, by omega⟩ * cCos ⟨r, by omega⟩) :=
            mul_nonneg h1β0 (le_of_lt hLC_pos)
          have hz1 : α * ell r hr_pos hrK (outerArc[r + 1]'(by omega) - outerArc[r]'(by omega)) = 0 := by
            linarith
          have hz2 : (1 - β) * (LEdge ⟨r - 1, by omega⟩ * cCos ⟨r, by omega⟩) = 0 := by
            linarith
          have hα_zero : α = 0 := (mul_eq_zero.mp hz1).resolve_right (ne_of_gt hstep_out)
          have hβ_one : β = 1 := by
            have := (mul_eq_zero.mp hz2).resolve_right (ne_of_gt hLC_pos)
            linarith
          have hArc_eq_B : outerArc[r]'(by omega) = B[r]'(by omega) := by
            have h1 : q = outerArc[r]'(by omega) := by rw [← hq_r_eq, hα_zero]; simp
            have h2 : q = B[r]'(by omega) := by
              rw [← hq_s_eq, hβ_one]; simp [hGetCongr B h_adj1 (by omega) (by omega)]
            exact h1.symm.trans h2
          rw [hArc_get r (by omega) (by omega)] at hArc_eq_B
          have hsmul0 : ε • uVec ⟨r, by omega⟩ = (0, 0) := by
            have h1 := congrArg Prod.fst hArc_eq_B
            have h2 := congrArg Prod.snd hArc_eq_B
            simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
            exact Prod.ext (by dsimp; linarith) (by dsimp; linarith)
          exact hu_ne ((smul_eq_zero.mp hsmul0).resolve_left (ne_of_gt hε_pos))
        · by_cases h_adj2 : r + 1 = s
          · have hs_pos : 0 < s := by omega
            obtain ⟨_, _, hu_ne, hell_u, _, hell_out, _, _, _⟩ := hIntProps s hs_pos hsK
            obtain ⟨hstep_in, _⟩ := hBisStepPos s hs_pos hsK
            rw [segment_eq_image] at hq_r' hq_s'
            rcases hq_r' with ⟨α, ⟨hα0, hα1⟩, hq_r_eq⟩
            rcases hq_s' with ⟨β, ⟨hβ0, hβ1⟩, hq_s_eq⟩
            dsimp only at hq_r_eq hq_s_eq
            have h1α0 : 0 ≤ 1 - α := by linarith
            have hell_1 : ell s hs_pos hsK (q - B[s]'(by omega)) =
                -(1 - α) * ell s hs_pos hsK (outerArc[s]'(by omega) - outerArc[s - 1]'(by omega)) := by
              have hr_eq0 : outerArc[r]'(by omega) = outerArc[s - 1]'(by omega) :=
                hGetCongr outerArc (by omega) _ _
              have hr_eq1 : outerArc[r + 1]'(by omega) = outerArc[s]'(by omega) :=
                hGetCongr outerArc h_adj2 _ _
              have hsub : q - B[s]'(by omega) =
                  ε • uVec ⟨s, by omega⟩ -
                    (1 - α) • (outerArc[s]'(by omega) - outerArc[s - 1]'(by omega)) := by
                rw [← hq_r_eq, hr_eq0, hr_eq1]
                have hArc_s := hArc_get s (by omega) (by omega)
                calc (((1 : ℝ) - α) • (outerArc[s - 1]'(by omega)) + α • (outerArc[s]'(by omega))) -
                      B[s]'(by omega)
                    = (outerArc[s]'(by omega) - B[s]'(by omega)) -
                        ((1 : ℝ) - α) • (outerArc[s]'(by omega) - outerArc[s - 1]'(by omega)) := by
                        ext <;> simp <;> ring
                  _ = ε • uVec ⟨s, by omega⟩ -
                        ((1 : ℝ) - α) • (outerArc[s]'(by omega) - outerArc[s - 1]'(by omega)) := by
                        rw [hArc_s, add_sub_cancel_left]
              rw [hsub]
              calc ell s hs_pos hsK (ε • uVec ⟨s, by omega⟩ -
                    ((1 : ℝ) - α) • (outerArc[s]'(by omega) - outerArc[s - 1]'(by omega)))
                  = ε * ell s hs_pos hsK (uVec ⟨s, by omega⟩) -
                    (1 - α) * ell s hs_pos hsK (outerArc[s]'(by omega) - outerArc[s - 1]'(by omega)) := by
                      dsimp [ell]; ring
                _ = -(1 - α) * ell s hs_pos hsK (outerArc[s]'(by omega) - outerArc[s - 1]'(by omega)) := by
                      rw [hell_u]; ring
            have hell_2 : ell s hs_pos hsK (q - B[s]'(by omega)) =
                β * (LEdge ⟨s, hsK⟩ * cCos ⟨s, by omega⟩) := by
              have hv : B[s + 1]'(by omega) - B[s]'(by omega) =
                  LEdge ⟨s, hsK⟩ • eEdge ⟨s, hsK⟩ := (he_smul ⟨s, hsK⟩).symm
              have hsub : q - B[s]'(by omega) = (β * LEdge ⟨s, hsK⟩) • eEdge ⟨s, hsK⟩ := by
                rw [← hq_s_eq]
                have hsub0 : (((1 : ℝ) - β) • (B[s]'(by omega)) + β • (B[s + 1]'(by omega))) - B[s]'(by omega) =
                    β • (B[s + 1]'(by omega) - B[s]'(by omega)) := by
                  ext <;> simp <;> ring
                rw [hsub0, hv, smul_smul]
              rw [hsub]
              calc ell s hs_pos hsK ((β * LEdge ⟨s, hsK⟩) • eEdge ⟨s, hsK⟩)
                  = (β * LEdge ⟨s, hsK⟩) * ell s hs_pos hsK (eEdge ⟨s, hsK⟩) := by
                      dsimp [ell]; ring
                _ = β * (LEdge ⟨s, hsK⟩ * cCos ⟨s, by omega⟩) := by rw [hell_out]; ring
            have hLC_pos : 0 < LEdge ⟨s, hsK⟩ * cCos ⟨s, by omega⟩ :=
              mul_pos (hL_pos _) (hc_pos _)
            have h_nn1 : 0 ≤ (1 - α) * ell s hs_pos hsK (outerArc[s]'(by omega) - outerArc[s - 1]'(by omega)) :=
              mul_nonneg h1α0 (le_of_lt hstep_in)
            have h_nn2 : 0 ≤ β * (LEdge ⟨s, hsK⟩ * cCos ⟨s, by omega⟩) :=
              mul_nonneg hβ0 (le_of_lt hLC_pos)
            have hz1 : (1 - α) * ell s hs_pos hsK (outerArc[s]'(by omega) - outerArc[s - 1]'(by omega)) = 0 := by
              linarith
            have hz2 : β * (LEdge ⟨s, hsK⟩ * cCos ⟨s, by omega⟩) = 0 := by
              linarith
            have hα_one : α = 1 := by
              have := (mul_eq_zero.mp hz1).resolve_right (ne_of_gt hstep_in)
              linarith
            have hβ_zero : β = 0 := (mul_eq_zero.mp hz2).resolve_right (ne_of_gt hLC_pos)
            have hArc_eq_B : outerArc[s]'(by omega) = B[s]'(by omega) := by
              have h1 : q = outerArc[s]'(by omega) := by
                rw [← hq_r_eq, hα_one]; simp [hGetCongr outerArc h_adj2 (by omega) (by omega)]
              have h2 : q = B[s]'(by omega) := by rw [← hq_s_eq, hβ_zero]; simp
              exact h1.symm.trans h2
            rw [hArc_get s (by omega) (by omega)] at hArc_eq_B
            have hsmul0 : ε • uVec ⟨s, by omega⟩ = (0, 0) := by
              have h1 := congrArg Prod.fst hArc_eq_B
              have h2 := congrArg Prod.snd hArc_eq_B
              simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
              exact Prod.ext (by dsimp; linarith) (by dsimp; linarith)
            exact hu_ne ((smul_eq_zero.mp hsmul0).resolve_left (ne_of_gt hε_pos))
          · rw [segment_eq_image] at hq_r'
            rcases hq_r' with ⟨α, hα, hq_r_eq⟩
            dsimp only at hq_r_eq
            obtain ⟨hp₀_mem, hdist_p⟩ := hSegShiftDist ⟨r, hrK⟩ α hα
            let p₀ := ((1 : ℝ) - α) • (B[r]'(by omega)) + α • (B[r + 1]'(by omega))
            have hdist_q : ‖q - p₀‖ < d_sep / 4 := by
              rw [← hq_r_eq]
              exact lt_of_lt_of_le hdist_p hεU_dsep
            have hsep : d_sep ≤ ‖p₀ - q‖ := by
              by_cases hrs : r + 2 ≤ s
              · exact hdsep_le ⟨r, hrK⟩ ⟨s, hsK⟩ hrs p₀ hp₀_mem q hq_s'
              · have hsr : s + 2 ≤ r := by omega
                rw [norm_sub_rev]
                exact hdsep_le ⟨s, hsK⟩ ⟨r, hrK⟩ hsr q hq_s' p₀ hp₀_mem
            rw [norm_sub_rev] at hsep
            linarith

  
  
  
  obtain ⟨hδ_pos, hδ_lt, hA_len3, hA_ends, hA_int, hSimp_Dom, _, _⟩ := hValid
  have hA_len2 : 2 ≤ A.length := by omega
  have hA1_gt_c : c_star < (A[1]'(by omega)).1 := (hA_int 1 (by omega) (by omega)).1
  have hAKm1_gt_c : c_star < (A[A.length - 2]'(by omega)).1 :=
    (hA_int (A.length - 2) (by omega) (by omega)).1

  have hBaseEndsSpec :
      ∀ (B₀ : List (ℝ × ℝ)), ccmBasePoly c_star δ A = B₀ →
        ∀ (h0 : 0 < B₀.length) (h1 : 1 < B₀.length)
          (hKm1 : B₀.length - 2 < B₀.length) (hK : B₀.length - 1 < B₀.length),
          B₀[0]'h0 = (c_star - 2 * δ,
            (A[0]'(by omega)).2 - 2 * δ * ((A[1]'(by omega)).2 - (A[0]'(by omega)).2) /
              ((A[1]'(by omega)).1 - c_star)) ∧
          B₀[1]'h1 = A[1]'(by omega) ∧
          B₀[B₀.length - 2]'hKm1 = A[A.length - 2]'(by omega) ∧
          B₀[B₀.length - 1]'hK = (c_star - 2 * δ,
            (A[A.length - 1]'(by omega)).2 - 2 * δ *
              ((A[A.length - 2]'(by omega)).2 - (A[A.length - 1]'(by omega)).2) /
              ((A[A.length - 2]'(by omega)).1 - c_star)) := by
    rintro _ rfl h0 h1 hKm1 hK
    have hUnf : ccmBasePoly c_star δ A =
        [(c_star - 2 * δ,
            (A[0]'(by omega)).2 - 2 * δ * ((A[1]'(by omega)).2 - (A[0]'(by omega)).2) /
              ((A[1]'(by omega)).1 - c_star))] ++
          (A.drop 1).dropLast ++
          [(c_star - 2 * δ,
            (A[A.length - 1]'(by omega)).2 - 2 * δ *
              ((A[A.length - 2]'(by omega)).2 - (A[A.length - 1]'(by omega)).2) /
              ((A[A.length - 2]'(by omega)).1 - c_star))] := by
      dsimp only [ccmBasePoly]
      rw [hDifPos hA_len2]
      norm_num
    have hMid_len : ((A.drop 1).dropLast).length = A.length - 2 := by
      rw [List.length_dropLast, List.length_drop]; omega
    have hLen : (ccmBasePoly c_star δ A).length = A.length := by
      rw [hUnf, List.length_append, List.length_append, hMid_len]
      simp only [List.length_singleton]; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hListEqGet hUnf 0 h0 (by simp),
        List.getElem_append_left (by simp), List.getElem_append_left (by simp)]
      norm_num
    · rw [hListEqGet hUnf 1 h1 (by rw [List.length_append, List.length_append, hMid_len]; simp only [List.length_singleton]; omega),
        List.getElem_append_left (by rw [List.length_append, hMid_len]; simp only [List.length_singleton]; omega),
        List.getElem_append_right (by simp), List.getElem_dropLast, List.getElem_drop]
      exact hGetCongr A (by simp) _ _
    · rw [hListEqGet hUnf ((ccmBasePoly c_star δ A).length - 2) hKm1
          (by rw [List.length_append, List.length_append, hMid_len]; simp; omega),
        List.getElem_append_left (by rw [List.length_append, hMid_len]; simp; omega),
        List.getElem_append_right (by simp; omega), List.getElem_dropLast, List.getElem_drop]
      exact hGetCongr A (by simp; omega) _ _
    · rw [hListEqGet hUnf ((ccmBasePoly c_star δ A).length - 1) hK
          (by rw [List.length_append, List.length_append, hMid_len]; simp; omega),
        List.getElem_append_right (by rw [List.length_append, hMid_len]; simp; omega)]
      have hidx0 : (ccmBasePoly c_star δ A).length - 1 -
          ([(c_star - 2 * δ,
              (A[0]'(by omega)).2 - 2 * δ * ((A[1]'(by omega)).2 - (A[0]'(by omega)).2) /
                ((A[1]'(by omega)).1 - c_star))] ++ (A.drop 1).dropLast).length = 0 := by
        rw [List.length_append, hMid_len]; simp [hLen]; omega
      exact hGetCongr
        [(c_star - 2 * δ,
            (A[A.length - 1]'(by omega)).2 - 2 * δ *
              ((A[A.length - 2]'(by omega)).2 - (A[A.length - 1]'(by omega)).2) /
              ((A[A.length - 2]'(by omega)).1 - c_star))]
        hidx0 _ (by simp)

  have hTrapSpec :
      ∀ (T₀ : Set (ℝ × ℝ)), ccmTgtTrapSet c_star δ A = T₀ →
        ∀ q ∈ T₀,
          c_star - 2 * δ ≤ q.1 ∧ q.1 ≤ c_star - δ ∧
          (A[0]'(by omega)).2 +
            (q.1 - c_star) * (((A[1]'(by omega)).2 - (A[0]'(by omega)).2) /
              ((A[1]'(by omega)).1 - c_star)) ≤ q.2 ∧
          q.2 ≤ (A[A.length - 1]'(by omega)).2 +
            (q.1 - c_star) * (((A[A.length - 2]'(by omega)).2 - (A[A.length - 1]'(by omega)).2) /
              ((A[A.length - 2]'(by omega)).1 - c_star)) := by
    rintro _ rfl q hq
    dsimp only [ccmTgtTrapSet] at hq
    rw [hDifPos hA_len2] at hq
    exact hq

  have hArcOuterSpec :
      ∀ (B₀ : List (ℝ × ℝ)), ccmBasePoly c_star δ A = B₀ →
        ∀ (hB3 : 3 ≤ B₀.length) (ε : ℝ) (uVec : Fin B₀.length → ℝ × ℝ),
          (∀ j : Fin B₀.length,
            uVec j =
              let curr := B₀[j.val]'j.isLt
              if hj0 : j.val = 0 then
                let nxt := B₀[1]'(by omega)
                ((0 : ℝ), -ccmVecLen2D (nxt - curr) / (nxt.1 - curr.1))
              else if hjM : j.val = B₀.length - 1 then
                let prv := B₀[B₀.length - 1 - 1]'(by omega)
                ((0 : ℝ), ccmVecLen2D (curr - prv) / (prv.1 - curr.1))
              else
                let prv := B₀[j.val - 1]'(by have := j.isLt; omega)
                let nxt := B₀[j.val + 1]'(by have := j.isLt; omega)
                ccmRightNorm2D (ccmUnitVec2D prv curr) + ccmRightNorm2D (ccmUnitVec2D curr nxt)) →
          (ccmMiterOuterArc c_star δ A ε).length = B₀.length ∧
          (∀ (j : ℕ) (hj : j < B₀.length) (hj' : j < (ccmMiterOuterArc c_star δ A ε).length),
            (ccmMiterOuterArc c_star δ A ε)[j]'hj' = B₀[j]'hj + ε • uVec ⟨j, hj⟩) ∧
          ccmOuterPoly c_star δ A ε =
            ccmMiterOuterArc c_star δ A ε ++
              [B₀[B₀.length - 1]'(by omega), B₀[0]'(by omega)] := by
    rintro _ rfl hB3 ε uVec huVec
    let fArc : Fin (ccmBasePoly c_star δ A).length → ℝ × ℝ := fun j =>
      let curr := (ccmBasePoly c_star δ A)[j.val]'j.isLt
      if hj0 : j.val = 0 then
        let nxt := (ccmBasePoly c_star δ A)[1]'(by omega)
        (curr.1, curr.2 - ε * ccmVecLen2D (nxt - curr) / (nxt.1 - curr.1))
      else if hjM : j.val = (ccmBasePoly c_star δ A).length - 1 then
        let prv := (ccmBasePoly c_star δ A)[(ccmBasePoly c_star δ A).length - 1 - 1]'(by omega)
        (curr.1, curr.2 + ε * ccmVecLen2D (curr - prv) / (prv.1 - curr.1))
      else
        let prv := (ccmBasePoly c_star δ A)[j.val - 1]'(by omega)
        let nxt := (ccmBasePoly c_star δ A)[j.val + 1]'(by omega)
        curr + ε • (ccmRightNorm2D (ccmUnitVec2D prv curr) + ccmRightNorm2D (ccmUnitVec2D curr nxt))
    have hEqFn : ccmMiterOuterArc c_star δ A ε = List.ofFn fArc := by
      dsimp only [ccmMiterOuterArc, fArc]
      rw [hDifPos hB3]
    refine ⟨by rw [hEqFn, List.length_ofFn], ?_, ?_⟩
    · intro j hj hj'
      rw [hListEqGet hEqFn j hj' (by rw [List.length_ofFn]; exact hj), List.getElem_ofFn,
        huVec ⟨j, hj⟩]
      dsimp only [fArc]
      by_cases hj0 : j = 0
      · rw [hDifPos hj0, hDifPos hj0]
        ext <;> simp <;> ring
      · by_cases hjM : j = (ccmBasePoly c_star δ A).length - 1
        · rw [hDifNeg hj0, hDifPos hjM, hDifNeg hj0, hDifPos hjM]
          ext <;> simp <;> ring
        · rw [hDifNeg hj0, hDifNeg hjM, hDifNeg hj0, hDifNeg hjM]
    · dsimp only [ccmOuterPoly]
      rw [hDifPos hB3]

  
  
  
  dsimp only
  generalize hDom_def : capChainDomIn c_star δ A = P_dom at hSimp_Dom ⊢
  generalize hTgt_def : capChainTgtIn c_star δ A = P_tgt
  generalize hB_def : ccmBasePoly c_star δ A = B
  generalize hTrap_def : ccmTgtTrapSet c_star δ A = T_tgt

  intro hB_len3 hDom_len hDomTgt_len hSimp_B
    hEdgeB_eq hChainB_eq hSimp_Tgt hTgtSub hEndPts hB_int hB_y hDom_int hTgt_int

  have hB_pos : 0 < B.length := by omega
  have hB1_lt : 1 < B.length := by omega
  have hBKm1_lt : B.length - 2 < B.length := by omega
  have hBL_lt : B.length - 1 < B.length := by omega
  have hD0_lt : 0 < P_dom.length := by omega
  have hDL_lt : P_dom.length - 1 < P_dom.length := by omega
  have hT0_lt : 0 < P_tgt.length := by omega
  have hTL_lt : P_tgt.length - 1 < P_tgt.length := by omega

  obtain ⟨hB0_eq_D0, hT0_eq_D0, hBL_eq_DL, hTL_eq_DL, hD0_x, hDL_x, hD0_lt_DL_y⟩ :=
    hEndPts hB_pos hBL_lt hD0_lt hDL_lt hT0_lt hTL_lt

  have hB0_x : (B[0]'hB_pos).1 = c_star - 2 * δ := by rw [hB0_eq_D0]; exact hD0_x
  have hBL_x : (B[B.length - 1]'hBL_lt).1 = c_star - 2 * δ := by rw [hBL_eq_DL]; exact hDL_x
  have hB0_lt_BL_y : (B[0]'hB_pos).2 < (B[B.length - 1]'hBL_lt).2 := by
    rw [hB0_eq_D0, hBL_eq_DL]; exact hD0_lt_DL_y

  have hB0_lt_B1 : ∀ (h0 : 0 < B.length) (h1 : 1 < B.length), (B[0]'h0).1 < (B[1]'h1).1 := by
    intro h0 h1
    have h1_gt : c_star < (B[1]'h1).1 := (hB_int 1 (by omega) (by omega)).1
    linarith [hB0_x]

  have hBK_lt_BKm1 : ∀ (hKm1 : B.length - 2 < B.length) (hK : B.length - 1 < B.length),
      (B[B.length - 1]'hK).1 < (B[B.length - 2]'hKm1).1 := by
    intro hKm1 hK
    have hKm1_gt : c_star < (B[B.length - 2]'hKm1).1 :=
      (hB_int (B.length - 2) (by omega) (by omega)).1
    linarith [hBL_x]

  obtain ⟨hB0_val, hB1_val, hBKm1_val, hBK_val⟩ :=
    hBaseEndsSpec B hB_def hB_pos hB1_lt hBKm1_lt hBL_lt

  
  
  
  obtain ⟨uVec, huVec_spec⟩ : ∃ uVec : Fin B.length → ℝ × ℝ,
      ∀ j : Fin B.length,
        uVec j =
          let curr := B[j.val]'j.isLt
          if hj0 : j.val = 0 then
            let nxt := B[1]'hB1_lt
            ((0 : ℝ), -ccmVecLen2D (nxt - curr) / (nxt.1 - curr.1))
          else if hjM : j.val = B.length - 1 then
            let prv := B[B.length - 1 - 1]'(by omega)
            ((0 : ℝ), ccmVecLen2D (curr - prv) / (prv.1 - curr.1))
          else
            let prv := B[j.val - 1]'(by have := j.isLt; omega)
            let nxt := B[j.val + 1]'(by have := j.isLt; omega)
            ccmRightNorm2D (ccmUnitVec2D prv curr) + ccmRightNorm2D (ccmUnitVec2D curr nxt) :=
    ⟨fun j =>
      let curr := B[j.val]'j.isLt
      if hj0 : j.val = 0 then
        let nxt := B[1]'hB1_lt
        ((0 : ℝ), -ccmVecLen2D (nxt - curr) / (nxt.1 - curr.1))
      else if hjM : j.val = B.length - 1 then
        let prv := B[B.length - 1 - 1]'(by omega)
        ((0 : ℝ), ccmVecLen2D (curr - prv) / (prv.1 - curr.1))
      else
        let prv := B[j.val - 1]'(by have := j.isLt; omega)
        let nxt := B[j.val + 1]'(by have := j.isLt; omega)
        ccmRightNorm2D (ccmUnitVec2D prv curr) + ccmRightNorm2D (ccmUnitVec2D curr nxt),
      fun _ => rfl⟩

  obtain ⟨ε_miter, U_max, hε_miter_pos, hU_pos, hu_bounds, hMiterApply⟩ :=
    hMiterCore B hB_len3 hSimp_B hB0_lt_B1 hBK_lt_BKm1 uVec huVec_spec

  obtain ⟨x_slack, hxslack_pos, hxslack_le⟩ : ∃ x_slack : ℝ, 0 < x_slack ∧
      ∀ (j : ℕ) (hj : j + 1 < B.length), 0 < j →
        x_slack ≤ (B[j]'(Nat.lt_of_succ_lt hj)).1 - c_star := by
    let xGap : Fin B.length → ℝ := fun j =>
      if hj : 0 < j.val ∧ j.val + 1 < B.length then (B[j.val]'j.isLt).1 - c_star else 1
    have hxGap_pos : ∀ j : Fin B.length, 0 < xGap j := by
      intro j
      dsimp only [xGap]
      split_ifs with hj
      · linarith [(hB_int j.val hj.2 hj.1).1]
      · norm_num
    obtain ⟨j_xmin, _, hj_xmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin B.length))
      xGap ⟨⟨0, hB_pos⟩, Finset.mem_univ _⟩
    refine ⟨xGap j_xmin, hxGap_pos j_xmin, ?_⟩
    intro j hj hj0
    have h := hj_xmin ⟨j, Nat.lt_of_succ_lt hj⟩ (Finset.mem_univ _)
    have hval : xGap ⟨j, Nat.lt_of_succ_lt hj⟩ = (B[j]'(Nat.lt_of_succ_lt hj)).1 - c_star := by
      dsimp only [xGap]
      rw [hDifPos (show 0 < j ∧ j + 1 < B.length from ⟨hj0, hj⟩)]
    rwa [hval] at h

  obtain ⟨y_slack, hyslack_pos, hyslack_le⟩ : ∃ y_slack : ℝ, 0 < y_slack ∧
      ∀ j : Fin B.length, y_slack ≤ (3 / 16 : ℝ) - |(B[j.val]'j.isLt).2| := by
    let yGap : Fin B.length → ℝ := fun j => (3 / 16 : ℝ) - |(B[j.val]'j.isLt).2|
    have hyGap_pos : ∀ j : Fin B.length, 0 < yGap j := by
      intro j
      dsimp only [yGap]
      linarith [hB_y (B[j.val]'j.isLt) (List.getElem_mem j.isLt)]
    obtain ⟨j_ymin, _, hj_ymin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin B.length))
      yGap ⟨⟨0, hB_pos⟩, Finset.mem_univ _⟩
    exact ⟨yGap j_ymin, hyGap_pos j_ymin, fun j => hj_ymin j (Finset.mem_univ j)⟩

  obtain ⟨ε, hε_pos, hε_le_miter, hεU_clear, hεU_x, hεU_δ, hεU_y⟩ :
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε_miter ∧ ε * U_max ≤ ε_clear ∧
        ε * U_max ≤ x_slack / 2 ∧ ε * U_max ≤ δ / 2 ∧ ε * U_max ≤ y_slack / 2 := by
    let c₂ : ℝ := ε_clear / U_max
    let c₃ : ℝ := x_slack / (2 * U_max)
    let c₄ : ℝ := δ / (2 * U_max)
    let c₅ : ℝ := y_slack / (2 * U_max)
    let ε₀ : ℝ := min ε_miter (min c₂ (min c₃ (min c₄ c₅)))
    have hc₂ : 0 < c₂ := div_pos hε_clear_pos hU_pos
    have hc₃ : 0 < c₃ := div_pos hxslack_pos (by linarith)
    have hc₄ : 0 < c₄ := div_pos hδ_pos (by linarith)
    have hc₅ : 0 < c₅ := div_pos hyslack_pos (by linarith)
    have hε₀_pos : 0 < ε₀ := lt_min hε_miter_pos (lt_min hc₂ (lt_min hc₃ (lt_min hc₄ hc₅)))
    have hle1 : ε₀ ≤ ε_miter := min_le_left _ _
    have hle2 : ε₀ ≤ c₂ := le_trans (min_le_right _ _) (min_le_left _ _)
    have hle3 : ε₀ ≤ c₃ := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hle4 : ε₀ ≤ c₄ := le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hle5 : ε₀ ≤ c₅ := le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _)))
    refine ⟨ε₀, hε₀_pos, hle1, (le_div_iff₀ hU_pos).mp hle2, ?_, ?_, ?_⟩
    · have := (le_div_iff₀ (show (0 : ℝ) < 2 * U_max by linarith)).mp hle3; linarith
    · have := (le_div_iff₀ (show (0 : ℝ) < 2 * U_max by linarith)).mp hle4; linarith
    · have := (le_div_iff₀ (show (0 : ℝ) < 2 * U_max by linarith)).mp hle5; linarith

  refine ⟨ε, hε_pos, ?_⟩
  obtain ⟨hArc_len, hArc_get, hQ_eq_B⟩ := hArcOuterSpec B hB_def hB_len3 ε uVec huVec_spec
  generalize hArc_gen : ccmMiterOuterArc c_star δ A ε = outerArc at hArc_len hArc_get hQ_eq_B ⊢
  generalize hQ_gen : ccmOuterPoly c_star δ A ε = Q_outer at hQ_eq_B ⊢

  obtain ⟨hChainArc, hDisjArcChainB, hEdgeDetNeg, hSegShiftDist⟩ :=
    hMiterApply ε hε_pos hε_le_miter outerArc hArc_len hArc_get

  
  
  
  have hA0_lt : 0 < outerArc.length := by omega
  have hAL_lt : outerArc.length - 1 < outerArc.length := by omega

  have hB_ne01 : B[0]'hB_pos ≠ B[1]'hB1_lt := by
    have hm : (0 + 1) % B.length = 1 := Nat.mod_eq_of_lt hB1_lt
    have h := hSimp_B.2.1 ⟨0, hB_pos⟩
    rwa [hGetCongr B hm _ hB1_lt] at h

  have hB_neKm1K : B[B.length - 2]'hBKm1_lt ≠ B[B.length - 1]'hBL_lt := by
    have hm : (B.length - 2 + 1) % B.length = B.length - 1 := by
      rw [show B.length - 2 + 1 = B.length - 1 by omega]
      exact Nat.mod_eq_of_lt hBL_lt
    have h := hSimp_B.2.1 ⟨B.length - 2, hBKm1_lt⟩
    rwa [hGetCongr B hm _ hBL_lt] at h

  have hLen0_pos : (0 : ℝ) < ccmVecLen2D (B[1]'hB1_lt - B[0]'hB_pos) := by
    apply Real.sqrt_pos.mpr
    by_contra hnot
    have hle : (B[1]'hB1_lt - B[0]'hB_pos).1 ^ 2 + (B[1]'hB1_lt - B[0]'hB_pos).2 ^ 2 ≤ 0 :=
      le_of_not_gt hnot
    have h1 : (B[1]'hB1_lt - B[0]'hB_pos).1 = 0 :=
      by nlinarith [sq_nonneg (B[1]'hB1_lt - B[0]'hB_pos).1, sq_nonneg (B[1]'hB1_lt - B[0]'hB_pos).2]
    have h2 : (B[1]'hB1_lt - B[0]'hB_pos).2 = 0 :=
      by nlinarith [sq_nonneg (B[1]'hB1_lt - B[0]'hB_pos).1, sq_nonneg (B[1]'hB1_lt - B[0]'hB_pos).2]
    exact hB_ne01 (Prod.ext (by simp at h1; linarith) (by simp at h2; linarith))

  have hLenK_pos : (0 : ℝ) < ccmVecLen2D (B[B.length - 1]'hBL_lt - B[B.length - 1 - 1]'(by omega)) := by
    apply Real.sqrt_pos.mpr
    by_contra hnot
    let v := B[B.length - 1]'hBL_lt - B[B.length - 1 - 1]'(by omega)
    have hle : v.1 ^ 2 + v.2 ^ 2 ≤ 0 := le_of_not_gt hnot
    have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have hEq : B[B.length - 1 - 1]'(by omega) = B[B.length - 1]'hBL_lt :=
      Prod.ext (by dsimp [v] at h1; linarith) (by dsimp [v] at h2; linarith)
    exact hB_neKm1K ((hGetCongr B (by omega) hBKm1_lt _).trans hEq)

  have hArc0_val : outerArc[0]'hA0_lt =
      ((B[0]'hB_pos).1,
       (B[0]'hB_pos).2 -
         ε * ccmVecLen2D (B[1]'hB1_lt - B[0]'hB_pos) / ((B[1]'hB1_lt).1 - (B[0]'hB_pos).1)) := by
    rw [hArc_get 0 hB_pos hA0_lt, huVec_spec ⟨0, hB_pos⟩]
    dsimp only
    rw [hDifPos (rfl : 0 = 0)]
    ext <;> simp <;> ring

  have hArcL_val : outerArc[outerArc.length - 1]'hAL_lt =
      ((B[B.length - 1]'hBL_lt).1,
       (B[B.length - 1]'hBL_lt).2 +
         ε * ccmVecLen2D (B[B.length - 1]'hBL_lt - B[B.length - 1 - 1]'(by omega)) /
           ((B[B.length - 1 - 1]'(by omega)).1 - (B[B.length - 1]'hBL_lt).1)) := by
    have hidx : outerArc.length - 1 = B.length - 1 := by omega
    rw [hGetCongr outerArc hidx hAL_lt (by omega),
      hArc_get (B.length - 1) hBL_lt (by omega), huVec_spec ⟨B.length - 1, hBL_lt⟩]
    dsimp only
    rw [hDifNeg (show B.length - 1 ≠ 0 by omega), hDifPos (rfl : B.length - 1 = B.length - 1)]
    ext <;> simp <;> ring

  have hArc0_x : (outerArc[0]'hA0_lt).1 = c_star - 2 * δ := by
    rw [hArc0_val]; exact hB0_x
  have hArcL_x : (outerArc[outerArc.length - 1]'hAL_lt).1 = c_star - 2 * δ := by
    rw [hArcL_val]; exact hBL_x

  have hArc0_y_lt : (outerArc[0]'hA0_lt).2 < (B[0]'hB_pos).2 := by
    rw [hArc0_val]
    dsimp only
    have hdx : (0 : ℝ) < (B[1]'hB1_lt).1 - (B[0]'hB_pos).1 := by
      linarith [hB0_lt_B1 hB_pos hB1_lt]
    have hpos : (0 : ℝ) < ε * ccmVecLen2D (B[1]'hB1_lt - B[0]'hB_pos) /
        ((B[1]'hB1_lt).1 - (B[0]'hB_pos).1) :=
      div_pos (mul_pos hε_pos hLen0_pos) hdx
    linarith

  have hArcL_y_gt : (B[B.length - 1]'hBL_lt).2 < (outerArc[outerArc.length - 1]'hAL_lt).2 := by
    rw [hArcL_val]
    dsimp only
    have h1 : B[B.length - 2]'hBKm1_lt = B[B.length - 1 - 1]'(by omega) :=
      hGetCongr B (by omega) _ _
    have hdx : (0 : ℝ) < (B[B.length - 1 - 1]'(by omega)).1 - (B[B.length - 1]'hBL_lt).1 := by
      linarith [hBK_lt_BKm1 hBKm1_lt hBL_lt, congrArg Prod.fst h1]
    have hpos : (0 : ℝ) < ε * ccmVecLen2D (B[B.length - 1]'hBL_lt - B[B.length - 1 - 1]'(by omega)) /
        ((B[B.length - 1 - 1]'(by omega)).1 - (B[B.length - 1]'hBL_lt).1) :=
      div_pos (mul_pos hε_pos hLenK_pos) hdx
    linarith

  have hArc_int_x : ∀ (j : ℕ) (hj : j + 1 < outerArc.length), 0 < j →
      c_star < (outerArc[j]'(Nat.lt_of_succ_lt hj)).1 ∧
      (outerArc[j]'(Nat.lt_of_succ_lt hj)).1 < c_star + 1 - (5 / 2) * δ := by
    intro j hj hj0
    have hjB1 : j + 1 < B.length := by omega
    have hjB : j < B.length := Nat.lt_of_succ_lt hjB1
    rw [hArc_get j hjB (Nat.lt_of_succ_lt hj)]
    dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    have hu_lt : |(uVec ⟨j, hjB⟩).1| < U_max :=
      lt_of_le_of_lt (by linarith [abs_nonneg (uVec ⟨j, hjB⟩).2]) (hu_bounds ⟨j, hjB⟩).1
    have hshift_abs : |ε * (uVec ⟨j, hjB⟩).1| < ε * U_max := by
      rw [abs_mul, abs_of_pos hε_pos]
      exact mul_lt_mul_of_pos_left hu_lt hε_pos
    obtain ⟨hsh_lo, hsh_hi⟩ := abs_lt.mp hshift_abs
    have hBx_lo := hxslack_le j hjB1 hj0
    have hBx_hi := (hB_int j hjB1 hj0).2
    exact ⟨by linarith, by linarith⟩

  
  
  
  have hDisjArcTrap : Disjoint (polyChainSet2D outerArc) T_tgt := by
    rw [Set.disjoint_left]
    intro q hqA hqT
    obtain ⟨_, hqx_hi, hqy_bot, hqy_top⟩ := hTrapSpec T_tgt hTrap_def q hqT
    let A₀ := A[0]'(by omega)
    let A₁ := A[1]'(by omega)
    let AKm1 := A[A.length - 2]'(by omega)
    let AK := A[A.length - 1]'(by omega)
    let m_bot : ℝ := (A₁.2 - A₀.2) / (A₁.1 - c_star)
    let m_top : ℝ := (AKm1.2 - AK.2) / (AKm1.1 - c_star)
    change A₀.2 + (q.1 - c_star) * m_bot ≤ q.2 at hqy_bot
    change q.2 ≤ AK.2 + (q.1 - c_star) * m_top at hqy_top
    rcases Set.mem_iUnion.mp hqA with ⟨ri, hq_r⟩
    let r : ℕ := ri.val
    have hrK : r < B.length - 1 := by dsimp [r]; have := ri.isLt; omega
    have hq_seg : q ∈ segment ℝ (outerArc[r]'(by omega)) (outerArc[r + 1]'(by omega)) := hq_r
    by_cases hr0 : r = 0
    · have hq_seg0 : q ∈ segment ℝ (outerArc[0]'(by omega)) (outerArc[1]'(by omega)) := by
        rw [hGetCongr outerArc hr0 (by omega) (by omega),
          hGetCongr outerArc (show r + 1 = 1 by omega) (by omega) (by omega)] at hq_seg
        exact hq_seg
      have hdet_lt := hEdgeDetNeg 0 hB1_lt (by omega) q hq_seg0
      have hdx0 : (0 : ℝ) < A₁.1 - c_star := by linarith [hA1_gt_c]
      have hdx0_ne : A₁.1 - c_star ≠ 0 := ne_of_gt hdx0
      have hm_cancel : A₁.2 - A₀.2 = m_bot * (A₁.1 - c_star) := by
        dsimp only [m_bot]
        exact (div_mul_cancel₀ _ hdx0_ne).symm
      have hA1_y : (A[1]'(by omega)).2 = A₀.2 + m_bot * ((A[1]'(by omega)).1 - c_star) := by
        dsimp only [A₁] at hm_cancel
        linarith
      have hB0_2 : (B[0]'hB_pos).2 = A₀.2 - 2 * δ * m_bot := by
        rw [hB0_val]
        dsimp only [A₀, A₁, m_bot]
        ring
      have hdet_eq : det2D (B[1]'hB1_lt - B[0]'hB_pos) (q - B[0]'hB_pos) =
          (A₁.1 - c_star + 2 * δ) * (q.2 - (A₀.2 + (q.1 - c_star) * m_bot)) := by
        dsimp only [det2D]
        simp only [Prod.fst_sub, Prod.snd_sub]
        rw [hB0_x, hB0_2, hB1_val, hA1_y]
        dsimp only [A₁]
        ring
      have hdet_nonneg : (0 : ℝ) ≤ det2D (B[1]'hB1_lt - B[0]'hB_pos) (q - B[0]'hB_pos) := by
        rw [hdet_eq]
        exact mul_nonneg
          (le_of_lt (add_pos hdx0 (mul_pos (zero_lt_two : (0 : ℝ) < 2) hδ_pos)))
          (sub_nonneg.mpr hqy_bot)
      exact absurd hdet_lt (not_lt_of_ge hdet_nonneg)
    · by_cases hrL : r = B.length - 2
      · have hq_segL : q ∈ segment ℝ (outerArc[B.length - 2]'(by omega))
            (outerArc[B.length - 2 + 1]'(by omega)) := by
          rw [hGetCongr outerArc hrL (by omega) (by omega),
            hGetCongr outerArc (show r + 1 = B.length - 2 + 1 by omega) (by omega) (by omega)] at hq_seg
          exact hq_seg
        have hdet_lt := hEdgeDetNeg (B.length - 2) (by omega) (by omega) q hq_segL
        have hdxK : (0 : ℝ) < AKm1.1 - c_star := by linarith [hAKm1_gt_c]
        have hdxK_ne : AKm1.1 - c_star ≠ 0 := ne_of_gt hdxK
        have hm_cancel : AKm1.2 - AK.2 = m_top * (AKm1.1 - c_star) := by
          dsimp only [m_top]
          exact (div_mul_cancel₀ _ hdxK_ne).symm
        have hAKm1_y : (A[A.length - 2]'(by omega)).2 =
            AK.2 + m_top * ((A[A.length - 2]'(by omega)).1 - c_star) := by
          dsimp only [AKm1] at hm_cancel
          linarith
        have hBK_2 : (B[B.length - 1]'hBL_lt).2 = AK.2 - 2 * δ * m_top := by
          rw [hBK_val]
          dsimp only [AKm1, AK, m_top]
          ring
        have hB_idx1 : B[B.length - 2 + 1]'(by omega) = B[B.length - 1]'hBL_lt :=
          hGetCongr B (by omega) _ _
        have hdet_eq : det2D (B[B.length - 2 + 1]'(by omega) - B[B.length - 2]'hBKm1_lt)
            (q - B[B.length - 2]'hBKm1_lt) =
            (AKm1.1 - c_star + 2 * δ) * ((AK.2 + (q.1 - c_star) * m_top) - q.2) := by
          rw [hB_idx1]
          dsimp only [det2D]
          simp only [Prod.fst_sub, Prod.snd_sub]
          rw [hBL_x, hBK_2, hBKm1_val, hAKm1_y]
          dsimp only [AKm1]
          ring
        have hdet_nonneg : (0 : ℝ) ≤ det2D (B[B.length - 2 + 1]'(by omega) - B[B.length - 2]'hBKm1_lt)
            (q - B[B.length - 2]'hBKm1_lt) := by
          rw [hdet_eq]
          exact mul_nonneg
            (le_of_lt (add_pos hdxK (mul_pos (zero_lt_two : (0 : ℝ) < 2) hδ_pos)))
            (sub_nonneg.mpr hqy_top)
        exact absurd hdet_lt (not_lt_of_ge hdet_nonneg)
      · rw [segment_eq_image] at hq_seg
        rcases hq_seg with ⟨α, ⟨hα0, hα1⟩, rfl⟩
        have h1α0 : 0 ≤ 1 - α := by linarith
        have hx_r : c_star < (outerArc[r]'(by omega)).1 :=
          (hArc_int_x r (by omega) (by omega)).1
        have hx_r1 : c_star < (outerArc[r + 1]'(by omega)).1 :=
          (hArc_int_x (r + 1) (by omega) (by omega)).1
        dsimp only at hqx_hi
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hqx_hi
        rcases eq_or_lt_of_le hα0 with rfl | hα_pos
        · linarith
        · have h1 : 0 ≤ ((1 : ℝ) - α) * ((outerArc[r]'(by omega)).1 - c_star) :=
            mul_nonneg h1α0 (by linarith)
          have h2 : 0 < α * ((outerArc[r + 1]'(by omega)).1 - c_star) :=
            mul_pos hα_pos (by linarith)
          linarith

  have hDisjArcVert : Disjoint (polyChainSet2D outerArc)
      (segment ℝ (B[0]'hB_pos) (B[B.length - 1]'hBL_lt)) := by
    rw [Set.disjoint_left]
    intro q hqA hqV
    rw [segment_eq_image] at hqV
    rcases hqV with ⟨β, ⟨hβ0, hβ1⟩, hqV_eq⟩
    dsimp only at hqV_eq
    have h1β0 : 0 ≤ 1 - β := by linarith
    have hqx : q.1 = c_star - 2 * δ := by
      rw [← hqV_eq]
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hB0_x, hBL_x]
      ring
    have hqy_lo : (B[0]'hB_pos).2 ≤ q.2 := by
      rw [← hqV_eq]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      have h1 : (0 : ℝ) ≤ β * ((B[B.length - 1]'hBL_lt).2 - (B[0]'hB_pos).2) :=
        mul_nonneg hβ0 (by linarith [hB0_lt_BL_y])
      linarith
    have hqy_hi : q.2 ≤ (B[B.length - 1]'hBL_lt).2 := by
      rw [← hqV_eq]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      have h1 : (0 : ℝ) ≤ ((1 : ℝ) - β) * ((B[B.length - 1]'hBL_lt).2 - (B[0]'hB_pos).2) :=
        mul_nonneg h1β0 (by linarith [hB0_lt_BL_y])
      linarith
    rcases Set.mem_iUnion.mp hqA with ⟨ri, hq_r⟩
    let r : ℕ := ri.val
    have hrK : r < B.length - 1 := by dsimp [r]; have := ri.isLt; omega
    have hq_seg : q ∈ segment ℝ (outerArc[r]'(by omega)) (outerArc[r + 1]'(by omega)) := hq_r
    rw [segment_eq_image] at hq_seg
    rcases hq_seg with ⟨α, ⟨hα0, hα1⟩, hqA_eq⟩
    dsimp only at hqA_eq
    have h1α0 : 0 ≤ 1 - α := by linarith
    have hqx_comb : ((1 : ℝ) - α) * (outerArc[r]'(by omega)).1 + α * (outerArc[r + 1]'(by omega)).1 =
        c_star - 2 * δ := by
      have h := congrArg Prod.fst hqA_eq
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h
      linarith
    by_cases hr0 : r = 0
    · have hx0 : (outerArc[r]'(by omega)).1 = c_star - 2 * δ := by
        rw [hGetCongr outerArc hr0 _ hA0_lt]; exact hArc0_x
      have hx1 : c_star < (outerArc[r + 1]'(by omega)).1 :=
        (hArc_int_x (r + 1) (by omega) (by omega)).1
      rw [hx0] at hqx_comb
      have hprod0 : α * ((outerArc[r + 1]'(by omega)).1 - (c_star - 2 * δ)) = 0 := by linarith
      have hα_zero : α = 0 :=
        (mul_eq_zero.mp hprod0).resolve_right (ne_of_gt (by linarith))
      have hq_eq0 : q = outerArc[0]'hA0_lt := by
        rw [← hqA_eq, hα_zero]
        simp [hGetCongr outerArc hr0 (by omega) hA0_lt]
      rw [hq_eq0] at hqy_lo
      linarith [hArc0_y_lt]
    · by_cases hrL : r = B.length - 2
      · have hx0 : c_star < (outerArc[r]'(by omega)).1 :=
          (hArc_int_x r (by omega) (by omega)).1
        have hx1 : (outerArc[r + 1]'(by omega)).1 = c_star - 2 * δ := by
          rw [hGetCongr outerArc (show r + 1 = outerArc.length - 1 by omega) _ hAL_lt]
          exact hArcL_x
        rw [hx1] at hqx_comb
        have hprod0 : ((1 : ℝ) - α) * ((outerArc[r]'(by omega)).1 - (c_star - 2 * δ)) = 0 := by
          linarith
        have hα_one : α = 1 := by
          have := (mul_eq_zero.mp hprod0).resolve_right (ne_of_gt (by linarith))
          linarith
        have hq_eqL : q = outerArc[outerArc.length - 1]'hAL_lt := by
          rw [← hqA_eq, hα_one]
          simp [hGetCongr outerArc (show r + 1 = outerArc.length - 1 by omega) (by omega) hAL_lt]
        rw [hq_eqL] at hqy_hi
        linarith [hArcL_y_gt]
      · have hx0 : c_star < (outerArc[r]'(by omega)).1 :=
          (hArc_int_x r (by omega) (by omega)).1
        have hx1 : c_star < (outerArc[r + 1]'(by omega)).1 :=
          (hArc_int_x (r + 1) (by omega) (by omega)).1
        rcases eq_or_lt_of_le hα0 with rfl | hα_pos
        · linarith
        · have h1 : 0 ≤ ((1 : ℝ) - α) * ((outerArc[r]'(by omega)).1 - (c_star - 2 * δ)) :=
            mul_nonneg h1α0 (by linarith)
          have h2 : 0 < α * ((outerArc[r + 1]'(by omega)).1 - (c_star - 2 * δ)) :=
            mul_pos hα_pos (by linarith)
          linarith

  have hDisjArcEdgeDom : Disjoint (polyChainSet2D outerArc) (polyEdgeSet2D P_dom) := by
    rw [← hEdgeB_eq, Set.disjoint_left]
    intro q hqA hqB
    rcases Set.mem_iUnion.mp hqB with ⟨i, hqi⟩
    by_cases hiL : i.val + 1 < B.length
    · have hm : (i.val + 1) % B.length = i.val + 1 := Nat.mod_eq_of_lt hiL
      have hqi' : q ∈ segment ℝ (B[i.val]'i.isLt) (B[i.val + 1]'hiL) := by
        rwa [hGetCongr B hm (Nat.mod_lt _ hB_pos) hiL] at hqi
      have hmemC : q ∈ polyChainSet2D B := Set.mem_iUnion.mpr ⟨⟨i.val, by omega⟩, hqi'⟩
      exact Set.disjoint_left.mp hDisjArcChainB hqA hmemC
    · have hi_eq : i.val = B.length - 1 := by omega
      have hm : (i.val + 1) % B.length = 0 := by
        rw [show i.val + 1 = B.length by omega, Nat.mod_self]
      have hqi' : q ∈ segment ℝ (B[0]'hB_pos) (B[B.length - 1]'hBL_lt) := by
        rw [segment_symm ℝ]
        rwa [hGetCongr B hi_eq i.isLt hBL_lt, hGetCongr B hm (Nat.mod_lt _ hB_pos) hB_pos] at hqi
      exact Set.disjoint_left.mp hDisjArcVert hqA hqi'

  have hDisjArcEdgeTgt : Disjoint (polyChainSet2D outerArc) (polyEdgeSet2D P_tgt) :=
    hDisjArcTrap.mono_right hTgtSub

  have hChainSubEdge : ∀ P : List (ℝ × ℝ), polyChainSet2D P ⊆ polyEdgeSet2D P := by
    intro P q hq
    rcases Set.mem_iUnion.mp hq with ⟨i, hqi⟩
    have hi1 : i.val + 1 < P.length := Nat.add_lt_of_lt_sub i.isLt
    have hP0 : 0 < P.length := by omega
    have hm : (i.val + 1) % P.length = i.val + 1 := Nat.mod_eq_of_lt hi1
    refine Set.mem_iUnion.mpr ⟨⟨i.val, Nat.lt_of_succ_lt hi1⟩, ?_⟩
    rwa [hGetCongr P hm (Nat.mod_lt _ hP0) hi1]

  
  
  
  refine ⟨hArc_len, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hDisjArcEdgeDom, hDisjArcEdgeTgt⟩

  
  · intro hA0 hAL hD0 hDL
    refine ⟨?_, hArc0_x, ?_, hArcL_x, ?_⟩
    · rw [hQ_eq_B, hBL_eq_DL, hB0_eq_D0]
    · rw [← hB0_eq_D0]; exact hArc0_y_lt
    · rw [← hBL_eq_DL]; exact hArcL_y_gt

  
  · intro j hj hj0
    exact (hArc_int_x j hj hj0).1

  
  · let C_two : List (ℝ × ℝ) := [B[0]'hB_pos, B[B.length - 1]'hBL_lt]
    have hQ_rev : Q_outer = outerArc ++ C_two.reverse := hQ_eq_B
    rw [hQ_rev]
    have hChainTwo : IsOpenSimpleChain2D C_two := by
      refine ⟨by simp [C_two], ?_, ?_, ?_⟩
      · intro i hi
        have hi0 : i = 0 := by simp [C_two] at hi; omega
        subst hi0
        intro hEq
        have hy := congrArg Prod.snd hEq
        dsimp [C_two] at hy
        linarith [hB0_lt_BL_y]
      · intro i hi
        simp [C_two] at hi
      · intro i j hi hj hij
        simp [C_two] at hi hj
        omega
    have hDisjTwo : Disjoint (polyChainSet2D outerArc) (polyChainSet2D C_two) := by
      refine hDisjArcVert.mono_right ?_
      intro q hq
      rcases Set.mem_iUnion.mp hq with ⟨i, hqi⟩
      have hi0 : i.val = 0 := by
        have hlt := i.isLt
        dsimp only [C_two] at hlt
        simp only [List.length_cons, List.length_nil] at hlt
        omega
      rw [hGetCongr C_two hi0 _ (by simp [C_two]),
        hGetCongr C_two (show i.val + 1 = 1 by omega) _ (by simp [C_two])] at hqi
      exact hqi
    exact hCollarSimple (c_star - 2 * δ) outerArc C_two (by omega) hChainArc hChainTwo
      hA0_lt hAL_lt (by simp [C_two]) (by simp [C_two])
      hArc0_x hArcL_x hB0_x hBL_x
      hArc0_y_lt hB0_lt_BL_y hArcL_y_gt
      (fun j hj hj0 => by linarith [(hArc_int_x j hj hj0).1])
      (fun j hj hj0 => by simp [C_two] at hj; omega)
      hDisjTwo

  
  · have hDisjDomChain : Disjoint (polyChainSet2D outerArc) (polyChainSet2D P_dom) := by
      rwa [← hChainB_eq]
    exact hCollarSimple (c_star - 2 * δ) outerArc P_dom (by omega) hChainArc
      (hPolyToChain P_dom hSimp_Dom)
      hA0_lt hAL_lt hD0_lt hDL_lt
      hArc0_x hArcL_x hD0_x hDL_x
      (by rw [← hB0_eq_D0]; exact hArc0_y_lt)
      hD0_lt_DL_y
      (by rw [← hBL_eq_DL]; exact hArcL_y_gt)
      (fun j hj hj0 => by linarith [(hArc_int_x j hj hj0).1])
      (fun j hj hj0 => by linarith [hDom_int j hj hj0])
      hDisjDomChain

  
  · have hDisjTgtChain : Disjoint (polyChainSet2D outerArc) (polyChainSet2D P_tgt) :=
      hDisjArcEdgeTgt.mono_right (hChainSubEdge P_tgt)
    exact hCollarSimple (c_star - 2 * δ) outerArc P_tgt (by omega) hChainArc
      (hPolyToChain P_tgt hSimp_Tgt)
      hA0_lt hAL_lt hT0_lt hTL_lt
      hArc0_x hArcL_x
      (by rw [hT0_eq_D0]; exact hD0_x)
      (by rw [hTL_eq_DL]; exact hDL_x)
      (by rw [hT0_eq_D0, ← hB0_eq_D0]; exact hArc0_y_lt)
      (by rw [hT0_eq_D0, hTL_eq_DL]; exact hD0_lt_DL_y)
      (by rw [hTL_eq_DL, ← hBL_eq_DL]; exact hArcL_y_gt)
      (fun j hj hj0 => by linarith [(hArc_int_x j hj hj0).1])
      (fun j hj hj0 => by linarith [hTgt_int j hj hj0])
      hDisjTgtChain

  
  · intro q hq
    rw [hQ_eq_B, List.mem_append] at hq
    rcases hq with hq_arc | hq_two
    · rcases List.mem_iff_getElem.mp hq_arc with ⟨j, hj, rfl⟩
      have hjB : j < B.length := by omega
      have hy_bound : |(outerArc[j]'hj).2| < 3 / 16 := by
        rw [hArc_get j hjB hj]
        dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        have hu2 : |(uVec ⟨j, hjB⟩).2| < U_max :=
          lt_of_le_of_lt (by linarith [abs_nonneg (uVec ⟨j, hjB⟩).1]) (hu_bounds ⟨j, hjB⟩).1
        have hsh : |ε * (uVec ⟨j, hjB⟩).2| < ε * U_max := by
          rw [abs_mul, abs_of_pos hε_pos]
          exact mul_lt_mul_of_pos_left hu2 hε_pos
        have htri := abs_add_le (B[j]'hjB).2 (ε * (uVec ⟨j, hjB⟩).2)
        have hBy := hyslack_le ⟨j, hjB⟩
        linarith
      by_cases hj0 : j = 0
      · have hx : (outerArc[j]'hj).1 = c_star - 2 * δ := by
          rw [hGetCongr outerArc hj0 hj hA0_lt]; exact hArc0_x
        exact ⟨by linarith, by linarith, hy_bound⟩
      · by_cases hjL : j = outerArc.length - 1
        · have hx : (outerArc[j]'hj).1 = c_star - 2 * δ := by
            rw [hGetCongr outerArc hjL hj hAL_lt]; exact hArcL_x
          exact ⟨by linarith, by linarith, hy_bound⟩
        · obtain ⟨hx_lo, hx_hi⟩ := hArc_int_x j (by omega) (by omega)
          exact ⟨by linarith, hx_hi, hy_bound⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_two
      rcases hq_two with rfl | rfl
      · exact ⟨by linarith [hBL_x], by linarith [hBL_x], hB_y _ (List.getElem_mem hBL_lt)⟩
      · exact ⟨by linarith [hB0_x], by linarith [hB0_x], hB_y _ (List.getElem_mem hB_pos)⟩

  
  · intro q hq
    rw [← hEdgeB_eq]
    have hQ_len : Q_outer.length = B.length + 2 := by
      rw [hQ_eq_B, List.length_append]
      simp [hArc_len]
    have hQ_pos : 0 < Q_outer.length := by omega
    have hQ_get_arc : ∀ (k : ℕ) (hk : k < outerArc.length) (hkQ : k < Q_outer.length),
        Q_outer[k]'hkQ = outerArc[k]'hk := by
      intro k hk hkQ
      rw [hListEqGet hQ_eq_B k hkQ (by rw [List.length_append]; omega)]
      exact List.getElem_append_left hk
    have hQ_get_BL : ∀ hkQ : B.length < Q_outer.length,
        Q_outer[B.length]'hkQ = B[B.length - 1]'hBL_lt := by
      intro hkQ
      rw [hListEqGet hQ_eq_B B.length hkQ (by rw [List.length_append]; simp [hArc_len]),
        List.getElem_append_right (by omega)]
      exact hGetCongr [B[B.length - 1]'hBL_lt, B[0]'hB_pos]
        (show B.length - outerArc.length = 0 by omega) _ (by simp)
    have hQ_get_B0 : ∀ hkQ : B.length + 1 < Q_outer.length,
        Q_outer[B.length + 1]'hkQ = B[0]'hB_pos := by
      intro hkQ
      rw [hListEqGet hQ_eq_B (B.length + 1) hkQ (by rw [List.length_append]; simp [hArc_len]),
        List.getElem_append_right (by omega)]
      exact hGetCongr [B[B.length - 1]'hBL_lt, B[0]'hB_pos]
        (show B.length + 1 - outerArc.length = 1 by omega) _ (by simp)
    have hB0_in_Edge : B[0]'hB_pos ∈ polyEdgeSet2D B :=
      Set.mem_iUnion.mpr ⟨⟨0, hB_pos⟩, left_mem_segment ℝ _ _⟩
    have hBL_in_Edge : B[B.length - 1]'hBL_lt ∈ polyEdgeSet2D B :=
      Set.mem_iUnion.mpr ⟨⟨B.length - 1, hBL_lt⟩, left_mem_segment ℝ _ _⟩

    rcases Set.mem_iUnion.mp hq with ⟨i, hqi⟩
    by_cases ci1 : i.val + 1 < B.length
    · have hmQ : (i.val + 1) % Q_outer.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hqi' : q ∈ segment ℝ (outerArc[i.val]'(by omega)) (outerArc[i.val + 1]'(by omega)) := by
        rw [hQ_get_arc i.val (by omega) i.isLt,
          hGetCongr Q_outer hmQ (Nat.mod_lt _ hQ_pos) (by omega),
          hQ_get_arc (i.val + 1) (by omega) (by omega)] at hqi
        exact hqi
      rw [segment_eq_image] at hqi'
      rcases hqi' with ⟨α, hα, rfl⟩
      dsimp only
      obtain ⟨hp₀_mem, hdist⟩ := hSegShiftDist ⟨i.val, by omega⟩ α hα
      have hmB : (i.val + 1) % B.length = i.val + 1 := Nat.mod_eq_of_lt ci1
      have hp₀_edge : ((1 : ℝ) - α) • (B[i.val]'(by omega)) + α • (B[i.val + 1]'ci1) ∈
          polyEdgeSet2D B := by
        refine Set.mem_iUnion.mpr ⟨⟨i.val, by omega⟩, ?_⟩
        rwa [hGetCongr B hmB (Nat.mod_lt _ hB_pos) ci1]
      exact ⟨_, hp₀_edge, lt_of_lt_of_le hdist hεU_clear⟩
    · by_cases ci2 : i.val = B.length - 1
      · have hmQ : (i.val + 1) % Q_outer.length = B.length := by
          rw [show i.val + 1 = B.length by omega]
          exact Nat.mod_eq_of_lt (by omega)
        have hBL_arc : B.length - 1 < outerArc.length := by omega
        have hqi' : q ∈ segment ℝ (outerArc[B.length - 1]'hBL_arc) (B[B.length - 1]'hBL_lt) := by
          rw [hGetCongr Q_outer ci2 i.isLt (by omega),
            hQ_get_arc (B.length - 1) hBL_arc (by omega),
            hGetCongr Q_outer hmQ (Nat.mod_lt _ hQ_pos) (by omega),
            hQ_get_BL (by omega)] at hqi
          exact hqi
        rw [segment_eq_image] at hqi'
        rcases hqi' with ⟨α, ⟨hα0, hα1⟩, rfl⟩
        have h1α0 : 0 ≤ 1 - α := by linarith
        refine ⟨B[B.length - 1]'hBL_lt, hBL_in_Edge, ?_⟩
        dsimp only
        have hsub : (((1 : ℝ) - α) • (outerArc[B.length - 1]'hBL_arc) + α • (B[B.length - 1]'hBL_lt)) -
            B[B.length - 1]'hBL_lt =
            (((1 : ℝ) - α) * ε) • uVec ⟨B.length - 1, hBL_lt⟩ := by
          rw [hArc_get (B.length - 1) hBL_lt hBL_arc]
          ext <;> simp <;> ring
        rw [hsub, norm_smul, Real.norm_of_nonneg (mul_nonneg h1α0 (le_of_lt hε_pos))]
        have hn : ‖uVec ⟨B.length - 1, hBL_lt⟩‖ < U_max := (hu_bounds _).2
        have hstrict : (((1 : ℝ) - α) * ε) * ‖uVec ⟨B.length - 1, hBL_lt⟩‖ < ε * U_max := by
          rcases eq_or_lt_of_le h1α0 with h0 | hpos
          · rw [← h0, zero_mul, zero_mul]; exact mul_pos hε_pos hU_pos
          · calc (((1 : ℝ) - α) * ε) * ‖uVec ⟨B.length - 1, hBL_lt⟩‖
                < ((1 : ℝ) - α) * (ε * U_max) := by
                  rw [mul_assoc]
                  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hn hε_pos) hpos
              _ ≤ 1 * (ε * U_max) :=
                  mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (mul_pos hε_pos hU_pos))
              _ = ε * U_max := one_mul _
        exact lt_of_lt_of_le hstrict hεU_clear
      · by_cases ci3 : i.val = B.length
        · have hmQ : (i.val + 1) % Q_outer.length = B.length + 1 := by
            rw [show i.val + 1 = B.length + 1 by omega]
            exact Nat.mod_eq_of_lt (by omega)
          have hqi' : q ∈ segment ℝ (B[B.length - 1]'hBL_lt) (B[0]'hB_pos) := by
            rw [hGetCongr Q_outer ci3 i.isLt (by omega),
              hQ_get_BL (by omega),
              hGetCongr Q_outer hmQ (Nat.mod_lt _ hQ_pos) (by omega),
              hQ_get_B0 (by omega)] at hqi
            exact hqi
          have hmB : (B.length - 1 + 1) % B.length = 0 := by
            rw [show B.length - 1 + 1 = B.length by omega, Nat.mod_self]
          have hq_edge : q ∈ polyEdgeSet2D B := by
            refine Set.mem_iUnion.mpr ⟨⟨B.length - 1, hBL_lt⟩, ?_⟩
            rwa [hGetCongr B hmB (Nat.mod_lt _ hB_pos) hB_pos]
          exact ⟨q, hq_edge, by simpa using hε_clear_pos⟩
        · have ci4 : i.val = B.length + 1 := by omega
          have hmQ : (i.val + 1) % Q_outer.length = 0 := by
            rw [show i.val + 1 = Q_outer.length by omega, Nat.mod_self]
          have hqi' : q ∈ segment ℝ (B[0]'hB_pos) (outerArc[0]'hA0_lt) := by
            rw [hGetCongr Q_outer ci4 i.isLt (by omega),
              hQ_get_B0 (by omega),
              hGetCongr Q_outer hmQ (Nat.mod_lt _ hQ_pos) (by omega),
              hQ_get_arc 0 hA0_lt (by omega)] at hqi
            exact hqi
          rw [segment_eq_image] at hqi'
          rcases hqi' with ⟨α, ⟨hα0, hα1⟩, rfl⟩
          refine ⟨B[0]'hB_pos, hB0_in_Edge, ?_⟩
          dsimp only
          have hsub : (((1 : ℝ) - α) • (B[0]'hB_pos) + α • (outerArc[0]'hA0_lt)) - B[0]'hB_pos =
              (α * ε) • uVec ⟨0, hB_pos⟩ := by
            rw [hArc_get 0 hB_pos hA0_lt]
            ext <;> simp <;> ring
          rw [hsub, norm_smul, Real.norm_of_nonneg (mul_nonneg hα0 (le_of_lt hε_pos))]
          have hn : ‖uVec ⟨0, hB_pos⟩‖ < U_max := (hu_bounds _).2
          have hstrict : (α * ε) * ‖uVec ⟨0, hB_pos⟩‖ < ε * U_max := by
            rcases eq_or_lt_of_le hα0 with rfl | hpos
            · rw [zero_mul, zero_mul]; exact mul_pos hε_pos hU_pos
            · calc (α * ε) * ‖uVec ⟨0, hB_pos⟩‖
                  < α * (ε * U_max) := by
                    rw [mul_assoc]
                    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hn hε_pos) hpos
                _ ≤ 1 * (ε * U_max) :=
                    mul_le_mul_of_nonneg_right hα1 (le_of_lt (mul_pos hε_pos hU_pos))
                _ = ε * U_max := one_mul _
          exact lt_of_lt_of_le hstrict hεU_clear


theorem collar_winding_additivity_and_disk_split : WindingEngineSpec →
    MeistersParabolaProp →
    ∀ (x₀ : ℝ) (outerArc P : List (ℝ × ℝ)),
      3 ≤ outerArc.length →
      3 ≤ P.length →
      (∀ (hA0 : 0 < outerArc.length) (hAL : outerArc.length - 1 < outerArc.length)
         (hP0 : 0 < P.length) (hPL : P.length - 1 < P.length),
        let Ep_bot := outerArc[0]'hA0
        let Ep_top := outerArc[outerArc.length - 1]'hAL
        let E_bot := P[0]'hP0
        let E_top := P[P.length - 1]'hPL
        let Q_outer := outerArc ++ [E_top, E_bot]
        let P_col := outerArc ++ P.reverse
        Ep_bot.1 = x₀ →
        Ep_top.1 = x₀ →
        E_bot.1 = x₀ →
        E_top.1 = x₀ →
        Ep_bot.2 < E_bot.2 →
        E_bot.2 < E_top.2 →
        E_top.2 < Ep_top.2 →
        (∀ j : ℕ, ∀ hj : j + 1 < outerArc.length, 0 < j →
          x₀ < (outerArc[j]'(Nat.lt_of_succ_lt hj)).1) →
        (∀ j : ℕ, ∀ hj : j + 1 < P.length, 0 < j →
          x₀ < (P[j]'(Nat.lt_of_succ_lt hj)).1) →
        IsSimplePoly2D Q_outer →
        IsSimplePoly2D P →
        IsSimplePoly2D P_col →
        Disjoint (polyChainSet2D outerArc) (polyEdgeSet2D P) →
        ∃ (tris_out tris_P tris_col : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
          PolyTriangulationData Q_outer 1 tris_out ∧
          (⋃ t ∈ tris_out, triHull2D t) = filledPoly2D Q_outer ∧
          PolyTriangulationData P 1 tris_P ∧
          (⋃ t ∈ tris_P, triHull2D t) = filledPoly2D P ∧
          PolyTriangulationData P_col 1 tris_col ∧
          (⋃ t ∈ tris_col, triHull2D t) = filledPoly2D P_col ∧
          IsClosed (filledPoly2D P) ∧
          IsClosed (filledPoly2D P_col) ∧
          (∀ x : ℝ × ℝ, wRay P x + wRay P_col x = wRay Q_outer x) ∧
          polyEdgeSet2D P ⊆ filledPoly2D Q_outer ∧
          filledPoly2D P ∪ filledPoly2D P_col = filledPoly2D Q_outer ∧
          filledPoly2D P ∩ filledPoly2D P_col = polyChainSet2D P) :=
by
  intro hWind hMeisters x₀ outerArc P hA3 hP3 hA0 hAL hP0 hPL
    Ep_bot Ep_top E_bot E_top Q_outer P_col
    hEp_bot_x hEp_top_x hE_bot_x hE_top_x
    hEp_E_bot hE_bot_top hE_Ep_top
    hArc_gt hP_gt
    hSimp_Q hSimp_P hSimp_col hDisj_arc_P

  let d0 : ℝ × ℝ := (0, 0)
  let A : ℕ := outerArc.length
  let M : ℕ := P.length

  have hGetCongr : ∀ {L : List (ℝ × ℝ)} {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    rintro L a _ ha _ rfl; rfl

  have hMemEdge_iff : ∀ (L : List (ℝ × ℝ)) (x : ℝ × ℝ),
      x ∈ polyEdgeSet2D L ↔
        ∃ k < L.length, x ∈ segment ℝ (L.getD k d0) (L.getD ((k + 1) % L.length) d0) := by
    intro L x
    simp only [polyEdgeSet2D, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hx⟩
      refine ⟨i.val, i.isLt, ?_⟩
      rwa [List.getD_eq_getElem _ _ i.isLt,
        List.getD_eq_getElem _ _ (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))]
    · rintro ⟨k, hk, hx⟩
      refine ⟨⟨k, hk⟩, ?_⟩
      rwa [← List.getD_eq_getElem _ d0 hk,
        ← List.getD_eq_getElem _ d0 (Nat.mod_lt _ (Nat.zero_lt_of_lt hk))]

  have hMemChain_iff : ∀ (C : List (ℝ × ℝ)) (x : ℝ × ℝ),
      x ∈ polyChainSet2D C ↔
        ∃ k < C.length - 1, x ∈ segment ℝ (C.getD k d0) (C.getD (k + 1) d0) := by
    intro C x
    simp only [polyChainSet2D, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hx⟩
      have hk0 : i.val < C.length := Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)
      have hk1 : i.val + 1 < C.length := Nat.add_lt_of_lt_sub i.isLt
      refine ⟨i.val, i.isLt, ?_⟩
      rwa [List.getD_eq_getElem _ _ hk0, List.getD_eq_getElem _ _ hk1]
    · rintro ⟨k, hk, hx⟩
      have hk0 : k < C.length := Nat.lt_of_lt_of_le hk (Nat.sub_le _ _)
      have hk1 : k + 1 < C.length := Nat.add_lt_of_lt_sub hk
      refine ⟨⟨k, hk⟩, ?_⟩
      rwa [← List.getD_eq_getElem _ d0 hk0, ← List.getD_eq_getElem _ d0 hk1]

  have hwRay_sum : ∀ (L : List (ℝ × ℝ)) (x : ℝ × ℝ),
      wRay L x = ∑ k ∈ Finset.range L.length,
        edgeCrossInt (L.getD k d0) (L.getD ((k + 1) % L.length) d0) x := by
    intro L x
    unfold wRay
    rw [← Fin.sum_univ_def]
    have hcongr : ∀ i : Fin L.length,
        edgeCrossInt (L[i.val]'i.isLt)
          (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) x =
        edgeCrossInt (L.getD i.val d0) (L.getD ((i.val + 1) % L.length) d0) x := by
      intro i
      rw [List.getD_eq_getElem _ _ i.isLt,
        List.getD_eq_getElem _ _ (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))]
    simp_rw [hcongr]
    exact Fin.sum_univ_eq_sum_range
      (fun k => edgeCrossInt (L.getD k d0) (L.getD ((k + 1) % L.length) d0) x) L.length

  
  have hLeftWallCCW : ∀ (R : List (ℝ × ℝ)),
      IsSimplePoly2D R →
      (∀ q ∈ R, x₀ ≤ q.1) →
      (∃ i₀ : Fin R.length,
        let a := R[i₀.val]'i₀.isLt
        let b := R[(i₀.val + 1) % R.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt))
        a.1 = x₀ ∧ b.1 = x₀ ∧ b.2 < a.2) →
      ∃ tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        PolyTriangulationData R 1 tris ∧
        (⋃ t ∈ tris, triHull2D t) = filledPoly2D R ∧
        IsClosed (filledPoly2D R) ∧
        (∀ x : ℝ × ℝ, wRay R x = 0 ∨ wRay R x = 1) ∧
        (∀ x : ℝ × ℝ, x.1 < x₀ → x ∉ polyEdgeSet2D R ∧ wRay R x = 0) := by
    intro R hSimp hRight hDown
    obtain ⟨ε, tris, hPT, _⟩ := hMeisters R hSimp
    obtain ⟨hε, hVerts, hPairw, hEdgeSub, hOff, hOne⟩ := hPT
    let H : Set (ℝ × ℝ) := {z : ℝ × ℝ | x₀ ≤ z.1}
    have hConvH : Convex ℝ H := by
      intro u hu v hv α β hα hβ hαβ
      change x₀ ≤ α * u.1 + β * v.1
      have hu' : x₀ ≤ u.1 := hu
      have hv' : x₀ ≤ v.1 := hv
      calc x₀ = (α + β) * x₀ := by rw [hαβ, one_mul]
        _ = α * x₀ + β * x₀ := by ring
        _ ≤ α * u.1 + β * v.1 :=
          add_le_add (mul_le_mul_of_nonneg_left hu' hα) (mul_le_mul_of_nonneg_left hv' hβ)
    have hHullSub : (⋃ t ∈ tris, triHull2D t) ⊆ H := by
      refine Set.iUnion₂_subset fun t ht => convexHull_min ?_ hConvH
      rintro q (rfl | rfl | rfl)
      · exact hRight _ (hVerts t ht).1
      · exact hRight _ (hVerts t ht).2.1
      · exact hRight _ (hVerts t ht).2.2.1
    have hWest : ∀ x : ℝ × ℝ, x.1 < x₀ → x ∉ polyEdgeSet2D R ∧ wRay R x = 0 := by
      intro x hx_lt
      have hx_not_D : x ∉ ⋃ t ∈ tris, triHull2D t := by
        intro hxD
        have hxH : x₀ ≤ x.1 := hHullSub hxD
        linarith
      have hx_not_edge : x ∉ polyEdgeSet2D R := fun hxe => hx_not_D (hEdgeSub hxe)
      refine ⟨hx_not_edge, ?_⟩
      obtain ⟨hIff, hDisjW⟩ := hOff x hx_not_edge
      rcases hDisjW with hw0 | hwε
      · exact hw0
      · exfalso; exact hx_not_D (hIff.mpr hwε)
    rcases hDown with ⟨i₀, ha1, hb1, hba2⟩
    let a := R[i₀.val]'i₀.isLt
    let b := R[(i₀.val + 1) % R.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt))
    let mid : ℝ × ℝ := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
    let nL : ℝ × ℝ := (-(b.2 - a.2), b.1 - a.1)
    obtain ⟨δ₀, hδ₀, hJump⟩ := hWind.2.2.2.1 R hSimp i₀
    let δ : ℝ := δ₀ / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have hδ_lt : δ < δ₀ := by dsimp [δ]; linarith
    obtain ⟨hzp_ne, _, hw_diff⟩ := hJump δ hδ_pos hδ_lt
    have hzm_lt : (mid - δ • nL).1 < x₀ := by
      have ha1' : a.1 = x₀ := ha1
      have hb1' : b.1 = x₀ := hb1
      have hba2' : b.2 < a.2 := hba2
      change (1 / 2 : ℝ) * a.1 + (1 / 2 : ℝ) * b.1 - δ * (-(b.2 - a.2)) < x₀
      rw [ha1', hb1']
      nlinarith
    have hzm_w0 : wRay R (mid - δ • nL) = 0 := (hWest _ hzm_lt).2
    have hzp_w1 : wRay R (mid + δ • nL) = 1 := by
      change wRay R (mid + δ • nL) - wRay R (mid - δ • nL) = 1 at hw_diff
      omega
    have hε_eq : ε = 1 := by
      rcases (hOff (mid + δ • nL) hzp_ne).2 with hw0 | hwε
      · omega
      · omega
    subst hε_eq
    have hPT1 : PolyTriangulationData R 1 tris :=
      ⟨Or.inl rfl, hVerts, hPairw, hEdgeSub, hOff, hOne⟩
    have hHull_eq : (⋃ t ∈ tris, triHull2D t) = filledPoly2D R := by
      ext x
      by_cases hxe : x ∈ polyEdgeSet2D R
      · exact ⟨fun _ => Or.inl hxe, fun _ => hEdgeSub hxe⟩
      · simp only [filledPoly2D, Set.mem_ofPred_eq, hxe, false_or]
        exact (hOff x hxe).1
    have hClosed : IsClosed (filledPoly2D R) := by
      rw [← hHull_eq]
      refine tris.finite_toSet.isClosed_biUnion fun t _ => ?_
      let a0 := t.1
      let b0 := t.2.1
      let c0 := t.2.2
      let gTri : ℝ × ℝ → ℝ × ℝ := fun p =>
        (1 - p.1) • a0 + p.1 • ((1 - p.2) • b0 + p.2 • c0)
      have hContG : Continuous gTri :=
        ((continuous_const.sub continuous_fst).smul continuous_const).add
          (continuous_fst.smul
            (((continuous_const.sub continuous_snd).smul continuous_const).add
              (continuous_snd.smul continuous_const)))
      let S_bary : Set (ℝ × ℝ) :=
        {x | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          α • a0 + β • b0 + γ • c0 = x}
      have hConvS : Convex ℝ S_bary := by
        rintro x ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩
          y ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, rfl⟩ u v hu hv huv
        refine ⟨u * α₁ + v * α₂, u * β₁ + v * β₂, u * γ₁ + v * γ₂,
          by positivity, by positivity, by positivity,
          by linear_combination u * hsum₁ + v * hsum₂ + huv, ?_⟩
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] <;> ring
      have hSub1 : triHull2D t ⊆ S_bary := by
        refine convexHull_min ?_ hConvS
        rintro q (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp [a0]⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp [b0]⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp [c0]⟩
      have hSub2 : S_bary ⊆ gTri '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
        rintro x ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
        by_cases hα1 : α = 1
        · have hβ0 : β = 0 := by linarith
          have hγ0 : γ = 0 := by linarith
          refine ⟨(0, 0), ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩, ?_⟩
          subst hα1; subst hβ0; subst hγ0
          simp [gTri, a0]
        · have hs_pos : 0 < 1 - α := by
            rcases lt_or_eq_of_le (show α ≤ 1 by linarith) with hlt | heq
            · linarith
            · exact absurd heq hα1
          let s : ℝ := 1 - α
          let w : ℝ := γ / s
          have hs_ne : s ≠ 0 := ne_of_gt hs_pos
          have hw0 : 0 ≤ w := div_nonneg hγ (le_of_lt hs_pos)
          have hw1 : w ≤ 1 := (div_le_one hs_pos).mpr (by linarith)
          refine ⟨(s, w), ⟨⟨le_of_lt hs_pos, by dsimp [s]; linarith⟩, ⟨hw0, hw1⟩⟩, ?_⟩
          have hsw : s * w = γ := mul_div_cancel₀ γ hs_ne
          have hs1w : s * (1 - w) = β := by
            calc s * (1 - w) = s - s * w := by ring
              _ = (1 - α) - γ := by rw [hsw]
              _ = β := by linarith
          have h1s : 1 - s = α := by dsimp [s]; ring
          ext
          · simp only [gTri, a0, b0, c0, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            calc (1 - s) * t.1.1 + s * ((1 - w) * t.2.1.1 + w * t.2.2.1)
                = (1 - s) * t.1.1 + (s * (1 - w)) * t.2.1.1 + (s * w) * t.2.2.1 := by ring
              _ = α * t.1.1 + β * t.2.1.1 + γ * t.2.2.1 := by rw [h1s, hs1w, hsw]
          · simp only [gTri, a0, b0, c0, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            calc (1 - s) * t.1.2 + s * ((1 - w) * t.2.1.2 + w * t.2.2.2)
                = (1 - s) * t.1.2 + (s * (1 - w)) * t.2.1.2 + (s * w) * t.2.2.2 := by ring
              _ = α * t.1.2 + β * t.2.1.2 + γ * t.2.2.2 := by rw [h1s, hs1w, hsw]
      have hImgSub : gTri '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ⊆ triHull2D t := by
        rintro _ ⟨⟨s, w⟩, ⟨⟨hs0, hs1⟩, ⟨hw0, hw1⟩⟩, rfl⟩
        have ha_in : a0 ∈ triHull2D t := subset_convexHull ℝ _ (Or.inl rfl)
        have hb_in : b0 ∈ triHull2D t := subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
        have hc_in : c0 ∈ triHull2D t := subset_convexHull ℝ _ (Or.inr (Or.inr rfl))
        have hbc_in : (1 - w) • b0 + w • c0 ∈ triHull2D t :=
          (convex_convexHull ℝ _) hb_in hc_in (by linarith) hw0 (by ring)
        exact (convex_convexHull ℝ _) ha_in hbc_in (by linarith) hs0 (by ring)
      have hEqTri : triHull2D t = gTri '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
        Set.Subset.antisymm (Set.Subset.trans hSub1 hSub2) hImgSub
      rw [hEqTri]
      exact ((isCompact_Icc.prod isCompact_Icc).image hContG).isClosed
    exact ⟨tris, hPT1, hHull_eq, hClosed, hOne rfl, hWest⟩

  
  have hArc_x0 : ∀ q ∈ outerArc, x₀ ≤ q.1 := by
    intro q hq
    rcases List.mem_iff_getElem.mp hq with ⟨j, hj, rfl⟩
    by_cases hj0 : j = 0
    · subst hj0; exact le_of_eq hEp_bot_x.symm
    · by_cases hjL : j = outerArc.length - 1
      · rw [hGetCongr hj hAL hjL]; exact le_of_eq hEp_top_x.symm
      · exact le_of_lt (hArc_gt j (by omega) (by omega))

  have hP_x0 : ∀ q ∈ P, x₀ ≤ q.1 := by
    intro q hq
    rcases List.mem_iff_getElem.mp hq with ⟨j, hj, rfl⟩
    by_cases hj0 : j = 0
    · subst hj0; exact le_of_eq hE_bot_x.symm
    · by_cases hjL : j = P.length - 1
      · rw [hGetCongr hj hPL hjL]; exact le_of_eq hE_top_x.symm
      · exact le_of_lt (hP_gt j (by omega) (by omega))

  have hQ_x0 : ∀ q ∈ Q_outer, x₀ ≤ q.1 := by
    intro q hq
    rcases List.mem_append.mp hq with hqA | hqE
    · exact hArc_x0 q hqA
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hqE
      rcases hqE with rfl | rfl
      · exact le_of_eq hE_top_x.symm
      · exact le_of_eq hE_bot_x.symm

  have hCol_x0 : ∀ q ∈ P_col, x₀ ≤ q.1 := by
    intro q hq
    rcases List.mem_append.mp hq with hqA | hqP
    · exact hArc_x0 q hqA
    · exact hP_x0 q (List.mem_reverse.mp hqP)

  have hQ_len : Q_outer.length = A + 2 := by simp [Q_outer, A]
  have hCol_len : P_col.length = A + M := by simp [P_col, A, M]
  have hQ3 : 3 ≤ Q_outer.length := by omega
  have hCol3 : 3 ≤ P_col.length := by omega

  
  have hDown_Q : ∃ i₀ : Fin Q_outer.length,
      let a := Q_outer[i₀.val]'i₀.isLt
      let b := Q_outer[(i₀.val + 1) % Q_outer.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt))
      a.1 = x₀ ∧ b.1 = x₀ ∧ b.2 < a.2 := by
    have hi : A - 1 < Q_outer.length := by omega
    refine ⟨⟨A - 1, hi⟩, ?_⟩
    have ha_eq : Q_outer[A - 1]'hi = Ep_top := by
      dsimp only [Q_outer, Ep_top, A]
      exact List.getElem_append_left hAL
    have hmod : (A - 1 + 1) % Q_outer.length = A := by
      rw [show A - 1 + 1 = A by omega]
      exact Nat.mod_eq_of_lt (by omega)
    have hb_lt : A < Q_outer.length := by omega
    have hb_eq : Q_outer[(A - 1 + 1) % Q_outer.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) = E_top := by
      rw [hGetCongr _ hb_lt hmod]
      dsimp only [Q_outer, A]
      rw [List.getElem_append_right (le_refl outerArc.length)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
    dsimp only
    rw [ha_eq, hb_eq]
    exact ⟨hEp_top_x, hE_top_x, hE_Ep_top⟩

  have hDown_P : ∃ i₀ : Fin P.length,
      let a := P[i₀.val]'i₀.isLt
      let b := P[(i₀.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt))
      a.1 = x₀ ∧ b.1 = x₀ ∧ b.2 < a.2 := by
    refine ⟨⟨P.length - 1, hPL⟩, ?_⟩
    have hmod : (P.length - 1 + 1) % P.length = 0 := by
      rw [show P.length - 1 + 1 = P.length by omega, Nat.mod_self]
    have hb_eq : P[(P.length - 1 + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hPL)) = E_bot :=
      hGetCongr _ hP0 hmod
    dsimp only
    rw [hb_eq]
    exact ⟨hE_top_x, hE_bot_x, hE_bot_top⟩

  have hDown_col : ∃ i₀ : Fin P_col.length,
      let a := P_col[i₀.val]'i₀.isLt
      let b := P_col[(i₀.val + 1) % P_col.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt))
      a.1 = x₀ ∧ b.1 = x₀ ∧ b.2 < a.2 := by
    have hi : A - 1 < P_col.length := by omega
    refine ⟨⟨A - 1, hi⟩, ?_⟩
    have ha_eq : P_col[A - 1]'hi = Ep_top := by
      dsimp only [P_col, Ep_top, A]
      exact List.getElem_append_left hAL
    have hmod : (A - 1 + 1) % P_col.length = A := by
      rw [show A - 1 + 1 = A by omega]
      exact Nat.mod_eq_of_lt (by omega)
    have hb_lt : A < P_col.length := by omega
    have hb_eq : P_col[(A - 1 + 1) % P_col.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) = E_top := by
      rw [hGetCongr _ hb_lt hmod]
      dsimp only [P_col, E_top, A]
      rw [List.getElem_append_right (le_refl outerArc.length), List.getElem_reverse]
      exact hGetCongr _ hPL (by omega)
    dsimp only
    rw [ha_eq, hb_eq]
    exact ⟨hEp_top_x, hE_top_x, hE_Ep_top⟩

  obtain ⟨tris_out, hPT_out, hHull_out, _, h01_out, _⟩ := hLeftWallCCW Q_outer hSimp_Q hQ_x0 hDown_Q
  obtain ⟨tris_P, hPT_P, hHull_P, hClosed_P, h01_P, hWest_P⟩ := hLeftWallCCW P hSimp_P hP_x0 hDown_P
  obtain ⟨tris_col, hPT_col, hHull_col, hClosed_col, h01_col, hWest_col⟩ :=
    hLeftWallCCW P_col hSimp_col hCol_x0 hDown_col

  
  have hArc_0 : outerArc.getD 0 d0 = Ep_bot := List.getD_eq_getElem _ _ hA0
  have hArc_L : outerArc.getD (A - 1) d0 = Ep_top := List.getD_eq_getElem _ _ hAL
  have hP_0 : P.getD 0 d0 = E_bot := List.getD_eq_getElem _ _ hP0
  have hP_L : P.getD (M - 1) d0 = E_top := List.getD_eq_getElem _ _ hPL

  have hQ_left : ∀ k < A, Q_outer.getD k d0 = outerArc.getD k d0 := by
    intro k hk
    have hkQ : k < Q_outer.length := by omega
    rw [List.getD_eq_getElem _ _ hkQ, List.getD_eq_getElem _ _ hk]
    exact List.getElem_append_left hk

  have hQ_A : Q_outer.getD A d0 = E_top := by
    have hkQ : A < Q_outer.length := by omega
    rw [List.getD_eq_getElem _ _ hkQ]
    dsimp only [Q_outer, A]
    rw [List.getElem_append_right (le_refl outerArc.length)]
    simp only [Nat.sub_self, List.getElem_cons_zero]

  have hQ_A1 : Q_outer.getD (A + 1) d0 = E_bot := by
    have hkQ : A + 1 < Q_outer.length := by omega
    rw [List.getD_eq_getElem _ _ hkQ]
    dsimp only [Q_outer, A]
    rw [List.getElem_append_right (Nat.le_succ outerArc.length)]
    have hsub : outerArc.length + 1 - outerArc.length = 1 := by omega
    exact @hGetCongr [E_top, E_bot] _ 1 _ (by simp) hsub

  have hCol_left : ∀ k < A, P_col.getD k d0 = outerArc.getD k d0 := by
    intro k hk
    have hkC : k < P_col.length := by omega
    rw [List.getD_eq_getElem _ _ hkC, List.getD_eq_getElem _ _ hk]
    exact List.getElem_append_left hk

  have hCol_right : ∀ s < M, P_col.getD (A + s) d0 = P.getD (M - 1 - s) d0 := by
    intro s hs
    have hkC : A + s < P_col.length := by omega
    have hkP : M - 1 - s < P.length := by dsimp [M]; omega
    rw [List.getD_eq_getElem _ _ hkC, List.getD_eq_getElem _ _ hkP]
    dsimp only [P_col]
    rw [List.getElem_append_right (by dsimp [A]; omega), List.getElem_reverse]
    exact hGetCongr _ hkP (by dsimp [A, M]; omega)

  have hEdge_P : polyEdgeSet2D P = polyChainSet2D P ∪ segment ℝ E_top E_bot := by
    ext x
    rw [hMemEdge_iff, Set.mem_union, hMemChain_iff]
    constructor
    · rintro ⟨k, hk, hx⟩
      by_cases hk_lt : k < M - 1
      · left
        refine ⟨k, hk_lt, ?_⟩
        rwa [Nat.mod_eq_of_lt (by dsimp [M] at hk_lt; omega)] at hx
      · right
        have hk_eq : k = M - 1 := by omega
        subst hk_eq
        have hmod : (M - 1 + 1) % P.length = 0 := by
          rw [show M - 1 + 1 = P.length by omega, Nat.mod_self]
        rwa [hmod, hP_L, hP_0] at hx
    · rintro (⟨k, hk, hx⟩ | hx)
      · refine ⟨k, by omega, ?_⟩
        rwa [Nat.mod_eq_of_lt (by omega)]
      · refine ⟨M - 1, hPL, ?_⟩
        have hmod : (M - 1 + 1) % P.length = 0 := by
          rw [show M - 1 + 1 = P.length by omega, Nat.mod_self]
        rwa [hmod, hP_L, hP_0]

  have hEdge_Q : polyEdgeSet2D Q_outer =
      (polyChainSet2D outerArc ∪ segment ℝ Ep_top E_top) ∪
      (segment ℝ E_top E_bot ∪ segment ℝ E_bot Ep_bot) := by
    ext x
    rw [hMemEdge_iff, Set.mem_union, Set.mem_union, Set.mem_union, hMemChain_iff]
    constructor
    · rintro ⟨k, hk, hx⟩
      rw [hQ_len] at hk
      by_cases hk1 : k < A - 1
      · left; left
        refine ⟨k, hk1, ?_⟩
        have hmod : (k + 1) % Q_outer.length = k + 1 := Nat.mod_eq_of_lt (by omega)
        rwa [hmod, hQ_left k (by omega), hQ_left (k + 1) (by omega)] at hx
      · by_cases hk2 : k = A - 1
        · left; right
          subst hk2
          have hmod : (A - 1 + 1) % Q_outer.length = A := by
            rw [show A - 1 + 1 = A by omega]; exact Nat.mod_eq_of_lt (by omega)
          rwa [hmod, hQ_left (A - 1) (by omega), hArc_L, hQ_A] at hx
        · by_cases hk3 : k = A
          · right; left
            subst hk3
            have hmod : (A + 1) % Q_outer.length = A + 1 := Nat.mod_eq_of_lt (by omega)
            rwa [hmod, hQ_A, hQ_A1] at hx
          · right; right
            have hk4 : k = A + 1 := by omega
            subst hk4
            have hmod : (A + 1 + 1) % Q_outer.length = 0 := by
              rw [show A + 1 + 1 = Q_outer.length by omega, Nat.mod_self]
            rwa [hmod, hQ_A1, hQ_left 0 hA0, hArc_0] at hx
    · rintro ((⟨k, hk, hx⟩ | hx) | (hx | hx))
      · refine ⟨k, by omega, ?_⟩
        have hmod : (k + 1) % Q_outer.length = k + 1 := Nat.mod_eq_of_lt (by omega)
        rwa [hmod, hQ_left k (by omega), hQ_left (k + 1) (by omega)]
      · refine ⟨A - 1, by omega, ?_⟩
        have hmod : (A - 1 + 1) % Q_outer.length = A := by
          rw [show A - 1 + 1 = A by omega]; exact Nat.mod_eq_of_lt (by omega)
        rwa [hmod, hQ_left (A - 1) (by omega), hArc_L, hQ_A]
      · refine ⟨A, by omega, ?_⟩
        have hmod : (A + 1) % Q_outer.length = A + 1 := Nat.mod_eq_of_lt (by omega)
        rwa [hmod, hQ_A, hQ_A1]
      · refine ⟨A + 1, by omega, ?_⟩
        have hmod : (A + 1 + 1) % Q_outer.length = 0 := by
          rw [show A + 1 + 1 = Q_outer.length by omega, Nat.mod_self]
        rwa [hmod, hQ_A1, hQ_left 0 hA0, hArc_0]

  have hEdge_col : polyEdgeSet2D P_col =
      (polyChainSet2D outerArc ∪ segment ℝ Ep_top E_top) ∪
      (polyChainSet2D P ∪ segment ℝ E_bot Ep_bot) := by
    ext x
    rw [hMemEdge_iff, Set.mem_union, Set.mem_union, Set.mem_union, hMemChain_iff, hMemChain_iff]
    constructor
    · rintro ⟨k, hk, hx⟩
      rw [hCol_len] at hk
      by_cases hk1 : k < A - 1
      · left; left
        refine ⟨k, hk1, ?_⟩
        have hmod : (k + 1) % P_col.length = k + 1 := Nat.mod_eq_of_lt (by omega)
        rwa [hmod, hCol_left k (by omega), hCol_left (k + 1) (by omega)] at hx
      · by_cases hk2 : k = A - 1
        · left; right
          subst hk2
          have hmod : (A - 1 + 1) % P_col.length = A := by
            rw [show A - 1 + 1 = A by omega]; exact Nat.mod_eq_of_lt (by omega)
          have hCA : P_col.getD A d0 = E_top := by
            have := hCol_right 0 hP0
            simpa only [Nat.add_zero, Nat.sub_zero, hP_L] using this
          rwa [hmod, hCol_left (A - 1) (by omega), hArc_L, hCA] at hx
        · by_cases hk3 : k < A + M - 1
          · right; left
            let s : ℕ := k - A
            let r : ℕ := M - 2 - s
            have hs_lt : s < M - 1 := by omega
            have hr_lt : r < M - 1 := by omega
            have hk_eq : k = A + s := by omega
            have hk1_eq : (k + 1) % P_col.length = A + (s + 1) := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            rw [hk1_eq, hk_eq, hCol_right s (by omega), hCol_right (s + 1) (by omega)] at hx
            rw [show M - 1 - s = r + 1 by omega, show M - 1 - (s + 1) = r by omega,
              segment_symm ℝ] at hx
            exact ⟨r, hr_lt, hx⟩
          · right; right
            have hk4 : k = A + (M - 1) := by omega
            subst hk4
            have hmod : (A + (M - 1) + 1) % P_col.length = 0 := by
              rw [show A + (M - 1) + 1 = P_col.length by omega, Nat.mod_self]
            have hCE : P_col.getD (A + (M - 1)) d0 = E_bot := by
              rw [hCol_right (M - 1) (by omega), Nat.sub_self, hP_0]
            rwa [hmod, hCE, hCol_left 0 hA0, hArc_0] at hx
    · rintro ((⟨k, hk, hx⟩ | hx) | (⟨r, hr, hx⟩ | hx))
      · refine ⟨k, by omega, ?_⟩
        have hmod : (k + 1) % P_col.length = k + 1 := Nat.mod_eq_of_lt (by omega)
        rwa [hmod, hCol_left k (by omega), hCol_left (k + 1) (by omega)]
      · refine ⟨A - 1, by omega, ?_⟩
        have hmod : (A - 1 + 1) % P_col.length = A := by
          rw [show A - 1 + 1 = A by omega]; exact Nat.mod_eq_of_lt (by omega)
        have hCA : P_col.getD A d0 = E_top := by
          have := hCol_right 0 hP0
          simpa only [Nat.add_zero, Nat.sub_zero, hP_L] using this
        rwa [hmod, hCol_left (A - 1) (by omega), hArc_L, hCA]
      · let s : ℕ := M - 2 - r
        refine ⟨A + s, by omega, ?_⟩
        have hmod : (A + s + 1) % P_col.length = A + (s + 1) := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [hmod, hCol_right s (by omega), hCol_right (s + 1) (by omega),
          show M - 1 - s = r + 1 by omega, show M - 1 - (s + 1) = r by omega,
          segment_symm ℝ]
        exact hx
      · refine ⟨A + (M - 1), by omega, ?_⟩
        have hmod : (A + (M - 1) + 1) % P_col.length = 0 := by
          rw [show A + (M - 1) + 1 = P_col.length by omega, Nat.mod_self]
        have hCE : P_col.getD (A + (M - 1)) d0 = E_bot := by
          rw [hCol_right (M - 1) (by omega), Nat.sub_self, hP_0]
        rwa [hmod, hCE, hCol_left 0 hA0, hArc_0]

  have hAdd : ∀ x : ℝ × ℝ, wRay P x + wRay P_col x = wRay Q_outer x := by
    intro x
    let S_arc : ℤ := ∑ k ∈ Finset.range (A - 1),
      edgeCrossInt (outerArc.getD k d0) (outerArc.getD (k + 1) d0) x
    let S_P : ℤ := ∑ r ∈ Finset.range (M - 1),
      edgeCrossInt (P.getD r d0) (P.getD (r + 1) d0) x
    have hwP : wRay P x = S_P + edgeCrossInt E_top E_bot x := by
      let fP : ℕ → ℤ := fun k => edgeCrossInt (P.getD k d0) (P.getD ((k + 1) % P.length) d0) x
      change wRay P x = _
      rw [hwRay_sum P x]
      change ∑ k ∈ Finset.range P.length, fP k = _
      rw [show P.length = (M - 1) + 1 by dsimp [M]; omega, Finset.sum_range_succ]
      have h1 : ∑ k ∈ Finset.range (M - 1), fP k = S_P := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_lt : k < M - 1 := Finset.mem_range.mp hk
        dsimp only [fP]
        rw [Nat.mod_eq_of_lt (by dsimp [M] at hk_lt; omega)]
      have h2 : fP (M - 1) = edgeCrossInt E_top E_bot x := by
        dsimp only [fP]
        rw [show (M - 1 + 1) % P.length = 0 by
              rw [show M - 1 + 1 = P.length by dsimp [M]; omega, Nat.mod_self],
          hP_L, hP_0]
      rw [h1, h2]
    have hwQ : wRay Q_outer x =
        S_arc + edgeCrossInt Ep_top E_top x +
        edgeCrossInt E_top E_bot x + edgeCrossInt E_bot Ep_bot x := by
      let fQ : ℕ → ℤ := fun k =>
        edgeCrossInt (Q_outer.getD k d0) (Q_outer.getD ((k + 1) % Q_outer.length) d0) x
      rw [hwRay_sum Q_outer x]
      change ∑ k ∈ Finset.range Q_outer.length, fQ k = _
      rw [show Q_outer.length = (((A - 1) + 1) + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : ∑ k ∈ Finset.range (A - 1), fQ k = S_arc := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_lt : k < A - 1 := Finset.mem_range.mp hk
        dsimp only [fQ]
        rw [Nat.mod_eq_of_lt (by omega), hQ_left k (by omega), hQ_left (k + 1) (by omega)]
      have h2 : fQ (A - 1) = edgeCrossInt Ep_top E_top x := by
        dsimp only [fQ]
        rw [show (A - 1 + 1) % Q_outer.length = A by
              rw [show A - 1 + 1 = A by omega]; exact Nat.mod_eq_of_lt (by omega),
          hQ_left (A - 1) (by omega), hArc_L, hQ_A]
      have h3 : fQ ((A - 1) + 1) = edgeCrossInt E_top E_bot x := by
        dsimp only [fQ]
        rw [show (A - 1) + 1 = A by omega, Nat.mod_eq_of_lt (by omega), hQ_A, hQ_A1]
      have h4 : fQ (((A - 1) + 1) + 1) = edgeCrossInt E_bot Ep_bot x := by
        dsimp only [fQ]
        rw [show ((A - 1) + 1) + 1 = A + 1 by omega,
          show (A + 1 + 1) % Q_outer.length = 0 by
            rw [show A + 1 + 1 = Q_outer.length by omega, Nat.mod_self],
          hQ_A1, hQ_left 0 hA0, hArc_0]
      rw [h1, h2, h3, h4]
    have hwCol : wRay P_col x =
        (S_arc + edgeCrossInt Ep_top E_top x) + (-S_P + edgeCrossInt E_bot Ep_bot x) := by
      let fC : ℕ → ℤ := fun k =>
        edgeCrossInt (P_col.getD k d0) (P_col.getD ((k + 1) % P_col.length) d0) x
      rw [hwRay_sum P_col x]
      change ∑ k ∈ Finset.range P_col.length, fC k = _
      rw [hCol_len, Finset.sum_range_add]
      have hLeftSum : ∑ k ∈ Finset.range A, fC k = S_arc + edgeCrossInt Ep_top E_top x := by
        rw [show A = (A - 1) + 1 by omega, Finset.sum_range_succ]
        have h1 : ∑ k ∈ Finset.range (A - 1), fC k = S_arc := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk_lt : k < A - 1 := Finset.mem_range.mp hk
          dsimp only [fC]
          rw [Nat.mod_eq_of_lt (by omega), hCol_left k (by omega), hCol_left (k + 1) (by omega)]
        have h2 : fC (A - 1) = edgeCrossInt Ep_top E_top x := by
          dsimp only [fC]
          have hCA : P_col.getD A d0 = E_top := by
            have := hCol_right 0 hP0
            simpa only [Nat.add_zero, Nat.sub_zero, hP_L] using this
          rw [show (A - 1 + 1) % P_col.length = A by
                rw [show A - 1 + 1 = A by omega]; exact Nat.mod_eq_of_lt (by omega),
            hCol_left (A - 1) (by omega), hArc_L, hCA]
        rw [h1, h2]
      have hRightSum : ∑ s ∈ Finset.range M, fC (A + s) = -S_P + edgeCrossInt E_bot Ep_bot x := by
        rw [show M = (M - 1) + 1 by omega, Finset.sum_range_succ]
        have hRev : ∑ s ∈ Finset.range (M - 1), fC (A + s) = -S_P := by
          let gRev : ℕ → ℤ := fun r => edgeCrossInt (P.getD (r + 1) d0) (P.getD r d0) x
          have hStep1 : ∑ s ∈ Finset.range (M - 1), fC (A + s) =
              ∑ s ∈ Finset.range (M - 1), gRev ((M - 1) - 1 - s) := by
            refine Finset.sum_congr rfl fun s hs => ?_
            have hs_lt : s < M - 1 := Finset.mem_range.mp hs
            dsimp only [fC, gRev]
            rw [show (A + s + 1) % P_col.length = A + (s + 1) by
                  rw [Nat.mod_eq_of_lt (by omega)]; omega,
              hCol_right s (by omega), hCol_right (s + 1) (by omega),
              show M - 1 - s = ((M - 1) - 1 - s) + 1 by omega,
              show M - 1 - (s + 1) = (M - 1) - 1 - s by omega]
          rw [hStep1, Finset.sum_range_reflect gRev (M - 1)]
          have hAnti : ∑ r ∈ Finset.range (M - 1), gRev r =
              ∑ r ∈ Finset.range (M - 1), -(edgeCrossInt (P.getD r d0) (P.getD (r + 1) d0) x) := by
            refine Finset.sum_congr rfl fun r _ => hWind.1 _ _ _
          rw [hAnti, Finset.sum_neg_distrib]
        have hLast : fC (A + (M - 1)) = edgeCrossInt E_bot Ep_bot x := by
          dsimp only [fC]
          have hCE : P_col.getD (A + (M - 1)) d0 = E_bot := by
            rw [hCol_right (M - 1) (by omega), Nat.sub_self, hP_0]
          rw [show (A + (M - 1) + 1) % P_col.length = 0 by
                rw [show A + (M - 1) + 1 = P_col.length by omega, Nat.mod_self],
            hCE, hCol_left 0 hA0, hArc_0]
        rw [hRev, hLast]
      rw [hLeftSum, hRightSum]
    rw [hwP, hwCol, hwQ]
    omega

  
  let S_in : Set (ℝ × ℝ) := polyChainSet2D P \ ({E_bot, E_top} : Set (ℝ × ℝ))
  let fSeg : ℝ × ℝ → ℝ × ℝ → ℝ → ℝ × ℝ := fun a b α => (1 - α) • a + α • b

  have hCont_fSeg : ∀ a b : ℝ × ℝ, Continuous (fSeg a b) := fun a b =>
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)

  have hP_getD_gt : ∀ j : ℕ, 0 < j → j + 1 < M → x₀ < (P.getD j d0).1 := by
    intro j hj0 hj1
    have hj_lt : j < P.length := by dsimp [M] at hj1; omega
    rw [List.getD_eq_getElem _ _ hj_lt]
    exact hP_gt j hj1 hj0

  have hP_getD_ge : ∀ j : ℕ, j < M → x₀ ≤ (P.getD j d0).1 := by
    intro j hj
    rw [List.getD_eq_getElem _ _ hj]
    exact hP_x0 _ (List.getElem_mem hj)

  have hSin_x0 : ∀ q ∈ S_in, x₀ < q.1 := by
    rintro q ⟨hq_ch, hq_ne⟩
    rw [hMemChain_iff] at hq_ch
    rcases hq_ch with ⟨r, hr, hq_seg⟩
    rw [segment_eq_image] at hq_seg
    rcases hq_seg with ⟨α, ⟨hα0, hα1⟩, rfl⟩
    have hr0_ge : x₀ ≤ (P.getD r d0).1 := hP_getD_ge r (by omega)
    have hr1_ge : x₀ ≤ (P.getD (r + 1) d0).1 := hP_getD_ge (r + 1) (by omega)
    rcases eq_or_lt_of_le hα0 with rfl | hα0_pos
    · simp only [sub_zero, one_smul, zero_smul, add_zero] at hq_ne ⊢
      by_cases hr0 : r = 0
      · exfalso; subst hr0; rw [hP_0] at hq_ne; exact hq_ne (Or.inl rfl)
      · exact hP_getD_gt r (by omega) (by omega)
    · rcases eq_or_lt_of_le hα1 with rfl | hα1_lt
      · simp only [sub_self, zero_smul, one_smul, zero_add] at hq_ne ⊢
        by_cases hrL : r + 1 = M - 1
        · exfalso; rw [hrL, hP_L] at hq_ne; exact hq_ne (Or.inr rfl)
        · exact hP_getD_gt (r + 1) (by omega) (by omega)
      · change x₀ < (1 - α) * (P.getD r d0).1 + α * (P.getD (r + 1) d0).1
        by_cases hr0 : r = 0
        · subst hr0
          have h1_gt : x₀ < (P.getD 1 d0).1 := hP_getD_gt 1 (by omega) (by omega)
          nlinarith
        · have hr_gt : x₀ < (P.getD r d0).1 := hP_getD_gt r (by omega) (by omega)
          nlinarith

  have hWallSeg_x0 : ∀ {a b z : ℝ × ℝ}, a.1 = x₀ → b.1 = x₀ → z ∈ segment ℝ a b → z.1 = x₀ := by
    intro a b z ha hb hz
    rw [segment_eq_image] at hz
    rcases hz with ⟨α, _, rfl⟩
    change (1 - α) * a.1 + α * b.1 = x₀
    rw [ha, hb]; ring

  have hChainP_sub_EdgeP : polyChainSet2D P ⊆ polyEdgeSet2D P := by
    rw [hEdge_P]; exact Set.subset_union_left

  have hDisj_Sin_Q : Disjoint S_in (polyEdgeSet2D Q_outer) := by
    rw [Set.disjoint_left]
    intro q hq hqQ
    have hqx : x₀ < q.1 := hSin_x0 q hq
    rw [hEdge_Q] at hqQ
    rcases hqQ with (hqArc | hq1) | (hq2 | hq3)
    · exact Set.disjoint_left.mp hDisj_arc_P hqArc (hChainP_sub_EdgeP hq.1)
    · linarith [hWallSeg_x0 hEp_top_x hE_top_x hq1]
    · linarith [hWallSeg_x0 hE_top_x hE_bot_x hq2]
    · linarith [hWallSeg_x0 hE_bot_x hEp_bot_x hq3]

  have hClosed_edgeQ : IsClosed (polyEdgeSet2D Q_outer) := by
    unfold polyEdgeSet2D
    refine isClosed_iUnion_of_finite fun i => ?_
    rw [segment_eq_image]
    exact (isCompact_Icc.image (hCont_fSeg _ _)).isClosed

  let p1 : ℝ × ℝ := P.getD 1 d0
  have hp1_gt : x₀ < p1.1 := hP_getD_gt 1 (by omega) (by omega)
  let mid₀ : ℝ × ℝ := (1 / 2 : ℝ) • E_bot + (1 / 2 : ℝ) • p1

  have hC0_sub : fSeg E_bot p1 '' Set.Ioc (0 : ℝ) 1 ⊆ S_in := by
    rintro z ⟨α, ⟨hα0, hα1⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hMemChain_iff]
      refine ⟨0, by omega, ?_⟩
      rw [hP_0, segment_eq_image]
      exact ⟨α, ⟨le_of_lt hα0, hα1⟩, rfl⟩
    · have hz1 : x₀ < (fSeg E_bot p1 α).1 := by
        change x₀ < (1 - α) * E_bot.1 + α * p1.1
        rw [hE_bot_x]; nlinarith
      rintro (hEq | hEq) <;> rw [hEq] at hz1
      · linarith [hE_bot_x]
      · linarith [hE_top_x]

  have hmid0_C0 : mid₀ ∈ fSeg E_bot p1 '' Set.Ioc (0 : ℝ) 1 := by
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    ext <;> simp only [fSeg, mid₀, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] <;> ring

  have hmid0_not_edgeQ : mid₀ ∈ (polyEdgeSet2D Q_outer)ᶜ :=
    Set.disjoint_left.mp hDisj_Sin_Q (hC0_sub hmid0_C0)

  obtain ⟨ρ_Q, hρ_Q, hBall_sub⟩ :=
    Metric.isOpen_iff.mp hClosed_edgeQ.isOpen_compl mid₀ hmid0_not_edgeQ

  have hDisj_ball_Q : Disjoint (Metric.ball mid₀ ρ_Q) (polyEdgeSet2D Q_outer) :=
    Set.disjoint_left.mpr fun z hz hze => hBall_sub hz hze

  have hMid0_wQ : wRay Q_outer mid₀ = 1 := by
    obtain ⟨δ₀, hδ₀, hJump0⟩ := hWind.2.2.2.1 P hSimp_P ⟨0, hP0⟩
    have hp1_eq : P[(0 + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hP0)) = p1 := by
      have h1_lt : 1 < P.length := by omega
      rw [hGetCongr _ h1_lt (Nat.mod_eq_of_lt h1_lt)]
      exact (List.getD_eq_getElem P d0 h1_lt).symm
    let nL : ℝ × ℝ := (-(p1.2 - E_bot.2), p1.1 - E_bot.1)
    let δ : ℝ := min (δ₀ / 2) (ρ_Q / (2 * (‖nL‖ + 1)))
    have hDen_pos : 0 < 2 * (‖nL‖ + 1) := by linarith [norm_nonneg nL]
    have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hρ_Q hDen_pos)
    have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    obtain ⟨_, _, hw_diff⟩ := hJump0 δ hδ_pos hδ_lt
    dsimp only at hw_diff
    rw [hp1_eq] at hw_diff
    change wRay P (mid₀ + δ • nL) - wRay P (mid₀ - δ • nL) = 1 at hw_diff
    have hzp_wP : wRay P (mid₀ + δ • nL) = 1 := by
      rcases h01_P (mid₀ + δ • nL) with h1 | h1 <;>
      rcases h01_P (mid₀ - δ • nL) with h2 | h2 <;> omega
    have hzp_wQ : wRay Q_outer (mid₀ + δ • nL) = 1 := by
      have hA_zp := hAdd (mid₀ + δ • nL)
      rcases h01_col (mid₀ + δ • nL) with hc | hc <;>
      rcases h01_out (mid₀ + δ • nL) with ho | ho <;> omega
    have hzp_ball : mid₀ + δ • nL ∈ Metric.ball mid₀ ρ_Q := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (le_of_lt hδ_pos)]
      have hδ_le : δ ≤ ρ_Q / (2 * (‖nL‖ + 1)) := min_le_right _ _
      have hmul : δ * ‖nL‖ ≤ (ρ_Q / (2 * (‖nL‖ + 1))) * ‖nL‖ :=
        mul_le_mul_of_nonneg_right hδ_le (norm_nonneg nL)
      have hlt : (ρ_Q / (2 * (‖nL‖ + 1))) * ‖nL‖ < ρ_Q := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hDen_pos]
        nlinarith [norm_nonneg nL]
      linarith
    exact hWind.2.2.1 Q_outer hQ3 (Metric.ball mid₀ ρ_Q)
      (convex_ball mid₀ ρ_Q).isPreconnected hDisj_ball_Q
      mid₀ (Metric.mem_ball_self hρ_Q) (mid₀ + δ • nL) hzp_ball |>.trans hzp_wQ

  have hC0_wQ : ∀ x ∈ fSeg E_bot p1 '' Set.Ioc (0 : ℝ) 1, wRay Q_outer x = 1 := by
    intro x hx
    exact (hWind.2.2.1 Q_outer hQ3 _
      (isPreconnected_Ioc.image _ (hCont_fSeg _ _).continuousOn)
      (hDisj_Sin_Q.mono_left hC0_sub) x hx mid₀ hmid0_C0).trans hMid0_wQ

  have hp1_C0 : p1 ∈ fSeg E_bot p1 '' Set.Ioc (0 : ℝ) 1 := by
    refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
    simp [fSeg]

  have hIntSeg_sub : ∀ r : ℕ, 1 ≤ r → r + 2 < M →
      segment ℝ (P.getD r d0) (P.getD (r + 1) d0) ⊆ S_in := by
    intro r hr1 hr2 z hz
    refine ⟨?_, ?_⟩
    · rw [hMemChain_iff]
      exact ⟨r, by omega, hz⟩
    · rw [segment_eq_image] at hz
      rcases hz with ⟨α, ⟨hα0, hα1⟩, hz_eq⟩
      dsimp only at hz_eq
      have h1α : 0 ≤ 1 - α := by linarith
      have h0_gt : x₀ < (P.getD r d0).1 := hP_getD_gt r (by omega) (by omega)
      have h1_gt : x₀ < (P.getD (r + 1) d0).1 := hP_getD_gt (r + 1) (by omega) (by omega)
      have hz1 : x₀ < z.1 := by
        rw [← hz_eq]
        change x₀ < (1 - α) * (P.getD r d0).1 + α * (P.getD (r + 1) d0).1
        rcases eq_or_lt_of_le hα0 with rfl | hα_pos
        · linarith
        · nlinarith
      rintro (rfl | rfl)
      · linarith [hE_bot_x]
      · linarith [hE_top_x]

  have hVert_wQ : ∀ d : ℕ, 1 + d ≤ M - 2 → wRay Q_outer (P.getD (1 + d) d0) = 1 := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa only [Nat.add_zero] using hC0_wQ p1 hp1_C0
    | succ d ih =>
      intro hd
      let r : ℕ := 1 + d
      have hr_wQ : wRay Q_outer (P.getD r d0) = 1 := ih (by omega)
      have hsub := hIntSeg_sub r (by omega) (by omega)
      have hEq := hWind.2.2.1 Q_outer hQ3
        (segment ℝ (P.getD r d0) (P.getD (r + 1) d0))
        (convex_segment _ _).isPreconnected
        (hDisj_Sin_Q.mono_left hsub)
        (P.getD (r + 1) d0) (right_mem_segment ℝ _ _)
        (P.getD r d0) (left_mem_segment ℝ _ _)
      simpa only [show 1 + (d + 1) = r + 1 by omega] using hEq.trans hr_wQ

  have hClast_sub : fSeg (P.getD (M - 2) d0) E_top '' Set.Ico (0 : ℝ) 1 ⊆ S_in := by
    rintro z ⟨α, ⟨hα0, hα1⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hMemChain_iff]
      refine ⟨M - 2, by omega, ?_⟩
      rw [show M - 2 + 1 = M - 1 by omega, hP_L, segment_eq_image]
      exact ⟨α, ⟨hα0, le_of_lt hα1⟩, rfl⟩
    · have hM2_gt : x₀ < (P.getD (M - 2) d0).1 := hP_getD_gt (M - 2) (by omega) (by omega)
      have hz1 : x₀ < (fSeg (P.getD (M - 2) d0) E_top α).1 := by
        change x₀ < (1 - α) * (P.getD (M - 2) d0).1 + α * E_top.1
        rw [hE_top_x]; nlinarith
      rintro (hEq | hEq) <;> rw [hEq] at hz1
      · linarith [hE_bot_x]
      · linarith [hE_top_x]

  have hpM2_Clast : P.getD (M - 2) d0 ∈
      fSeg (P.getD (M - 2) d0) E_top '' Set.Ico (0 : ℝ) 1 := by
    refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
    simp [fSeg]

  have hpM2_wQ : wRay Q_outer (P.getD (M - 2) d0) = 1 := by
    have := hVert_wQ (M - 3) (by omega)
    rwa [show 1 + (M - 3) = M - 2 by omega] at this

  have hClast_wQ :
      ∀ x ∈ fSeg (P.getD (M - 2) d0) E_top '' Set.Ico (0 : ℝ) 1, wRay Q_outer x = 1 := by
    intro x hx
    exact (hWind.2.2.1 Q_outer hQ3 _
      (isPreconnected_Ico.image _ (hCont_fSeg _ _).continuousOn)
      (hDisj_Sin_Q.mono_left hClast_sub) x hx (P.getD (M - 2) d0) hpM2_Clast).trans hpM2_wQ

  have hSin_wQ : ∀ x ∈ S_in, wRay Q_outer x = 1 := by
    rintro x ⟨hx_ch, hx_ne⟩
    rw [hMemChain_iff] at hx_ch
    rcases hx_ch with ⟨r, hr, hx_seg⟩
    by_cases hr0 : r = 0
    · subst hr0
      rw [hP_0, segment_eq_image] at hx_seg
      rcases hx_seg with ⟨α, ⟨hα0, hα1⟩, rfl⟩
      rcases eq_or_lt_of_le hα0 with rfl | hα0_pos
      · exfalso; simp only [sub_zero, one_smul, zero_smul, add_zero] at hx_ne
        exact hx_ne (Or.inl rfl)
      · exact hC0_wQ _ ⟨α, ⟨hα0_pos, hα1⟩, rfl⟩
    · by_cases hrL : r = M - 2
      · subst hrL
        rw [show M - 2 + 1 = M - 1 by omega, hP_L, segment_eq_image] at hx_seg
        rcases hx_seg with ⟨α, ⟨hα0, hα1⟩, rfl⟩
        rcases eq_or_lt_of_le hα1 with rfl | hα1_lt
        · exfalso; simp only [sub_self, zero_smul, one_smul, zero_add] at hx_ne
          exact hx_ne (Or.inr rfl)
        · exact hClast_wQ _ ⟨α, ⟨hα0, hα1_lt⟩, rfl⟩
      · have hr1 : 1 ≤ r := by omega
        have hr2 : r + 2 < M := by omega
        have hr_wQ : wRay Q_outer (P.getD r d0) = 1 := by
          have := hVert_wQ (r - 1) (by omega)
          rwa [show 1 + (r - 1) = r by omega] at this
        exact (hWind.2.2.1 Q_outer hQ3 _
          (convex_segment _ _).isPreconnected
          (hDisj_Sin_Q.mono_left (hIntSeg_sub r hr1 hr2))
          x hx_seg (P.getD r d0) (left_mem_segment ℝ _ _)).trans hr_wQ

  
  have hWestNudge : ∀ (R : List (ℝ × ℝ)),
      3 ≤ R.length →
      (∀ z : ℝ × ℝ, z.1 < x₀ → z ∉ polyEdgeSet2D R ∧ wRay R z = 0) →
      ∀ p : ℝ × ℝ, p.1 = x₀ → p ∉ polyEdgeSet2D R → wRay R p = 0 := by
    intro R hR3 hWest p hp1 hp_ne
    let pw : ℝ × ℝ := (x₀ - 1, p.2)
    have hDisjW : Disjoint (segment ℝ pw p) (polyEdgeSet2D R) := by
      rw [Set.disjoint_left]
      intro z hz
      rw [segment_eq_image] at hz
      rcases hz with ⟨α, ⟨hα0, hα1⟩, rfl⟩
      rcases eq_or_lt_of_le hα1 with rfl | hα1_lt
      · simpa only [sub_self, zero_smul, one_smul, zero_add] using hp_ne
      · have hz_lt : ((1 - α) • pw + α • p).1 < x₀ := by
          change (1 - α) * (x₀ - 1) + α * p.1 < x₀
          rw [hp1]; linarith
        exact (hWest _ hz_lt).1
    have hpw_w0 : wRay R pw = 0 := (hWest pw (by dsimp [pw]; linarith)).2
    exact (hWind.2.2.1 R hR3 (segment ℝ pw p) (convex_segment pw p).isPreconnected
      hDisjW p (right_mem_segment ℝ pw p) pw (left_mem_segment ℝ pw p)).trans hpw_w0

  have hSegYBounds : ∀ {a b z : ℝ × ℝ}, b.2 < a.2 → z ∈ segment ℝ a b →
      b.2 ≤ z.2 ∧ z.2 ≤ a.2 ∧ (z ≠ a → b.2 ≤ z.2 ∧ z.2 < a.2) ∧ (z ≠ b → b.2 < z.2) := by
    intro a b z hba hz
    rw [segment_eq_image] at hz
    rcases hz with ⟨α, ⟨hα0, hα1⟩, hz_eq⟩
    dsimp only at hz_eq
    have h1α : 0 ≤ 1 - α := by linarith
    have hz2 : z.2 = (1 - α) * a.2 + α * b.2 := by
      rw [← hz_eq]
      simp [smul_eq_mul]
    refine ⟨by rw [hz2]; nlinarith, by rw [hz2]; nlinarith, ?_, ?_⟩
    · intro hza
      have hα_pos : 0 < α := by
        rcases eq_or_lt_of_le hα0 with rfl | hpos
        · exfalso; apply hza; rw [← hz_eq]; simp
        · exact hpos
      exact ⟨by rw [hz2]; nlinarith, by rw [hz2]; nlinarith⟩
    · intro hzb
      have h1α_pos : 0 < 1 - α := by
        rcases eq_or_lt_of_le hα1 with rfl | hlt
        · exfalso; apply hzb; rw [← hz_eq]; simp
        · linarith
      rw [hz2]; nlinarith

  have hWall_inner :
      ∀ x ∈ segment ℝ E_top E_bot \ ({E_bot, E_top} : Set (ℝ × ℝ)),
        x ∉ polyEdgeSet2D P_col ∧ wRay P_col x = 0 := by
    rintro x ⟨hx_seg, hx_ne⟩
    have hx1 : x.1 = x₀ := hWallSeg_x0 hE_top_x hE_bot_x hx_seg
    have hx_ne_bot : x ≠ E_bot := fun h => hx_ne (Or.inl h)
    have hx_ne_top : x ≠ E_top := fun h => hx_ne (Or.inr h)
    obtain ⟨_, _, h_lt_top, h_gt_bot⟩ := hSegYBounds hE_bot_top hx_seg
    have hx_y_hi : x.2 < E_top.2 := (h_lt_top hx_ne_top).2
    have hx_y_lo : E_bot.2 < x.2 := h_gt_bot hx_ne_bot
    have hx_in_P : x ∈ polyEdgeSet2D P := by rw [hEdge_P]; exact Or.inr hx_seg
    have hx_not_col : x ∉ polyEdgeSet2D P_col := by
      rw [hEdge_col]
      rintro ((hxArc | hxTop) | (hxChP | hxBot))
      · exact Set.disjoint_left.mp hDisj_arc_P hxArc hx_in_P
      · linarith [(hSegYBounds hE_Ep_top hxTop).1]
      · linarith [hSin_x0 x ⟨hxChP, hx_ne⟩]
      · linarith [(hSegYBounds hEp_E_bot hxBot).2.1]
    exact ⟨hx_not_col, hWestNudge P_col hCol3 hWest_col x hx1 hx_not_col⟩

  have hArc_wP : ∀ x ∈ polyChainSet2D outerArc, x ∉ polyEdgeSet2D P ∧ wRay P x = 0 := by
    have hDisj_arc : ∀ z ∈ polyChainSet2D outerArc, z ∉ polyEdgeSet2D P :=
      fun z hz hze => Set.disjoint_left.mp hDisj_arc_P hz hze
    have hArcSeg_sub : ∀ k < A - 1,
        segment ℝ (outerArc.getD k d0) (outerArc.getD (k + 1) d0) ⊆ polyChainSet2D outerArc := by
      intro k hk z hz
      rw [hMemChain_iff]
      exact ⟨k, hk, hz⟩
    have hEp_bot_in : Ep_bot ∈ polyChainSet2D outerArc := by
      rw [← hArc_0]
      exact hArcSeg_sub 0 (by omega) (left_mem_segment ℝ _ _)
    have hArcVert_w0 : ∀ k : ℕ, k ≤ A - 1 → wRay P (outerArc.getD k d0) = 0 := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [hArc_0]
        exact hWestNudge P hP3 hWest_P Ep_bot hEp_bot_x (hDisj_arc Ep_bot hEp_bot_in)
      | succ k ih =>
        intro hk
        have hk_w0 : wRay P (outerArc.getD k d0) = 0 := ih (by omega)
        have hDisj_seg : Disjoint
            (segment ℝ (outerArc.getD k d0) (outerArc.getD (k + 1) d0)) (polyEdgeSet2D P) :=
          hDisj_arc_P.mono_left (hArcSeg_sub k (by omega))
        exact (hWind.2.2.1 P hP3 _ (convex_segment _ _).isPreconnected hDisj_seg
          (outerArc.getD (k + 1) d0) (right_mem_segment ℝ _ _)
          (outerArc.getD k d0) (left_mem_segment ℝ _ _)).trans hk_w0
    intro x hx
    refine ⟨hDisj_arc x hx, ?_⟩
    rw [hMemChain_iff] at hx
    rcases hx with ⟨k, hk, hx_seg⟩
    have hDisj_seg : Disjoint
        (segment ℝ (outerArc.getD k d0) (outerArc.getD (k + 1) d0)) (polyEdgeSet2D P) :=
      hDisj_arc_P.mono_left (hArcSeg_sub k hk)
    exact (hWind.2.2.1 P hP3 _ (convex_segment _ _).isPreconnected hDisj_seg
      x hx_seg (outerArc.getD k d0) (left_mem_segment ℝ _ _)).trans
      (hArcVert_w0 k (le_of_lt hk))

  have hCollar_outer :
      ∀ x ∈ ((polyChainSet2D outerArc ∪ segment ℝ Ep_top E_top) ∪ segment ℝ E_bot Ep_bot) \
          ({E_bot, E_top} : Set (ℝ × ℝ)),
        x ∉ polyEdgeSet2D P ∧ wRay P x = 0 := by
    rintro x ⟨(hxArc | hxTop) | hxBot, hx_ne⟩
    · exact hArc_wP x hxArc
    · have hx1 : x.1 = x₀ := hWallSeg_x0 hEp_top_x hE_top_x hxTop
      have hx_ne_top : x ≠ E_top := fun h => hx_ne (Or.inr h)
      have hx_y_gt : E_top.2 < x.2 := (hSegYBounds hE_Ep_top hxTop).2.2.2 hx_ne_top
      have hx_not_P : x ∉ polyEdgeSet2D P := by
        rw [hEdge_P]
        rintro (hxChP | hxSegP)
        · linarith [hSin_x0 x ⟨hxChP, hx_ne⟩]
        · linarith [(hSegYBounds hE_bot_top hxSegP).2.1]
      exact ⟨hx_not_P, hWestNudge P hP3 hWest_P x hx1 hx_not_P⟩
    · have hx1 : x.1 = x₀ := hWallSeg_x0 hE_bot_x hEp_bot_x hxBot
      have hx_ne_bot : x ≠ E_bot := fun h => hx_ne (Or.inl h)
      have hx_y_lt : x.2 < E_bot.2 := ((hSegYBounds hEp_E_bot hxBot).2.2.1 hx_ne_bot).2
      have hx_not_P : x ∉ polyEdgeSet2D P := by
        rw [hEdge_P]
        rintro (hxChP | hxSegP)
        · linarith [hSin_x0 x ⟨hxChP, hx_ne⟩]
        · linarith [(hSegYBounds hE_bot_top hxSegP).1]
      exact ⟨hx_not_P, hWestNudge P hP3 hWest_P x hx1 hx_not_P⟩

  
  have hEdgeP_sub_Q : polyEdgeSet2D P ⊆ filledPoly2D Q_outer := by
    intro x hx
    rw [hEdge_P] at hx
    rcases hx with hxCh | hxSeg
    · by_cases hxe : x ∈ ({E_bot, E_top} : Set (ℝ × ℝ))
      · left
        rw [hEdge_Q]
        rcases hxe with rfl | rfl
        · exact Or.inr (Or.inl (right_mem_segment ℝ E_top E_bot))
        · exact Or.inr (Or.inl (left_mem_segment ℝ E_top E_bot))
      · exact Or.inr (hSin_wQ x ⟨hxCh, hxe⟩)
    · left
      rw [hEdge_Q]
      exact Or.inr (Or.inl hxSeg)

  have hEdgeCol_sub_Q : polyEdgeSet2D P_col ⊆ filledPoly2D Q_outer := by
    intro x hx
    rw [hEdge_col] at hx
    rcases hx with (hxArc | hxTop) | (hxChP | hxBot)
    · left; rw [hEdge_Q]; exact Or.inl (Or.inl hxArc)
    · left; rw [hEdge_Q]; exact Or.inl (Or.inr hxTop)
    · exact hEdgeP_sub_Q (hChainP_sub_EdgeP hxChP)
    · left; rw [hEdge_Q]; exact Or.inr (Or.inr hxBot)

  have hUnion_eq : filledPoly2D P ∪ filledPoly2D P_col = filledPoly2D Q_outer := by
    ext x
    constructor
    · rintro ((hxP_e | hxP_w) | (hxC_e | hxC_w))
      · exact hEdgeP_sub_Q hxP_e
      · right
        have hA_x := hAdd x
        rcases h01_col x with hc | hc <;> rcases h01_out x with ho | ho <;> omega
      · exact hEdgeCol_sub_Q hxC_e
      · right
        have hA_x := hAdd x
        rcases h01_P x with hp | hp <;> rcases h01_out x with ho | ho <;> omega
    · rintro (hxQ_e | hxQ_w)
      · rw [hEdge_Q] at hxQ_e
        rcases hxQ_e with (hxArc | hxTop) | (hxMid | hxBot)
        · right; left; rw [hEdge_col]; exact Or.inl (Or.inl hxArc)
        · right; left; rw [hEdge_col]; exact Or.inl (Or.inr hxTop)
        · left; left; rw [hEdge_P]; exact Or.inr hxMid
        · right; left; rw [hEdge_col]; exact Or.inr (Or.inr hxBot)
      · have hA_x := hAdd x
        rcases h01_P x with hp | hp <;> rcases h01_col x with hc | hc
        · omega
        · exact Or.inr (Or.inr hc)
        · exact Or.inl (Or.inr hp)
        · omega

  have hEbot_in_ch : E_bot ∈ polyChainSet2D P := by
    rw [hMemChain_iff]
    refine ⟨0, by omega, ?_⟩
    rw [hP_0]
    exact left_mem_segment ℝ _ _

  have hEtop_in_ch : E_top ∈ polyChainSet2D P := by
    rw [hMemChain_iff]
    refine ⟨M - 2, by omega, ?_⟩
    rw [show M - 2 + 1 = M - 1 by omega, hP_L]
    exact right_mem_segment ℝ _ _

  have hInter_eq : filledPoly2D P ∩ filledPoly2D P_col = polyChainSet2D P := by
    ext x
    constructor
    · rintro ⟨hxP, hxC⟩
      by_contra hx_nch
      have hx_ne : x ∉ ({E_bot, E_top} : Set (ℝ × ℝ)) := by
        rintro (rfl | rfl)
        · exact hx_nch hEbot_in_ch
        · exact hx_nch hEtop_in_ch
      by_cases hx_eP : x ∈ polyEdgeSet2D P
      · rw [hEdge_P] at hx_eP
        rcases hx_eP with hxCh | hxSeg
        · exact hx_nch hxCh
        · obtain ⟨hx_not_eC, hx_wC0⟩ := hWall_inner x ⟨hxSeg, hx_ne⟩
          rcases hxC with hxC_e | hxC_w
          · exact hx_not_eC hxC_e
          · omega
      · have hx_wP1 : wRay P x = 1 := by
          rcases hxP with hxP_e | hxP_w
          · exact absurd hxP_e hx_eP
          · exact hxP_w
        have hx_wC_ne1 : wRay P_col x ≠ 1 := by
          have hA_x := hAdd x
          rcases h01_out x with ho | ho <;> omega
        have hx_eC : x ∈ polyEdgeSet2D P_col := by
          rcases hxC with hxC_e | hxC_w
          · exact hxC_e
          · exact absurd hxC_w hx_wC_ne1
        rw [hEdge_col] at hx_eC
        have hx_outer : x ∈
            ((polyChainSet2D outerArc ∪ segment ℝ Ep_top E_top) ∪ segment ℝ E_bot Ep_bot) \
              ({E_bot, E_top} : Set (ℝ × ℝ)) := by
          refine ⟨?_, hx_ne⟩
          rcases hx_eC with h1 | (hxChP | h2)
          · exact Or.inl h1
          · exact absurd hxChP hx_nch
          · exact Or.inr h2
        have hx_wP0 : wRay P x = 0 := (hCollar_outer x hx_outer).2
        omega
    · intro hxCh
      refine ⟨Or.inl (hChainP_sub_EdgeP hxCh), Or.inl ?_⟩
      rw [hEdge_col]
      exact Or.inr (Or.inl hxCh)

  exact ⟨tris_out, tris_P, tris_col,
    hPT_out, hHull_out,
    hPT_P, hHull_P,
    hPT_col, hHull_col,
    hClosed_P, hClosed_col,
    hAdd, hEdgeP_sub_Q, hUnion_eq, hInter_eq⟩


theorem parabola_prism_pair_and_seam_paste_homeo : PAOpenAndSubPartitionProp →
    MeistersParabolaProp →
    (∀ (P₁ P₂ : List (ℝ × ℝ))
       (tris₁ tris₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      P₁.length = P₂.length →
      IsSimplePoly2D P₁ →
      IsSimplePoly2D P₂ →
      PolyTriangulationData P₁ 1 tris₁ →
      PolyTriangulationData P₂ 1 tris₂ →
      ∃ (φ φ_inv : ℝ × ℝ → ℝ × ℝ),
        IsPLHomeoOn (ccmPrism3D (filledPoly2D P₁)) (ccmPrism3D (filledPoly2D P₂))
          (liftStrip2D φ) (liftStrip2D φ_inv) ∧
        Set.MapsTo φ (filledPoly2D P₁) (filledPoly2D P₂) ∧
        Set.MapsTo φ_inv (filledPoly2D P₂) (filledPoly2D P₁) ∧
        (∀ q ∈ filledPoly2D P₁, φ_inv (φ q) = q) ∧
        (∀ q ∈ filledPoly2D P₂, φ (φ_inv q) = q) ∧
        (∀ i : Fin P₁.length, ∀ hi₂ : i.val < P₂.length,
          ∀ hj₂ : (i.val + 1) % P₁.length < P₂.length,
          ∀ α ∈ Set.Icc (0 : ℝ) 1,
            let p₀ := P₁[i.val]'i.isLt
            let p₁ := P₁[(i.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
            let q₀ := P₂[i.val]'hi₂
            let q₁ := P₂[(i.val + 1) % P₁.length]'hj₂
            φ ((1 - α) • p₀ + α • p₁) = (1 - α) • q₀ + α • q₁ ∧
            φ_inv ((1 - α) • q₀ + α • q₁) = (1 - α) • p₀ + α • p₁)) ∧
    (∀ (P_dom P_tgt : List (ℝ × ℝ))
       (D_dom D_dom_col D_tgt D_tgt_col D_out : Set (ℝ × ℝ))
       (ψ_in ψ_in_inv ψ_col ψ_col_inv ψ ψ_inv : ℝ × ℝ → ℝ × ℝ),
      IsSimplePoly2D P_dom →
      IsSimplePoly2D P_tgt →
      IsClosed D_dom →
      IsClosed D_dom_col →
      IsClosed D_tgt →
      IsClosed D_tgt_col →
      D_dom ∪ D_dom_col = D_out →
      D_tgt ∪ D_tgt_col = D_out →
      D_dom ∩ D_dom_col ⊆ polyEdgeSet2D P_dom →
      D_tgt ∩ D_tgt_col ⊆ polyEdgeSet2D P_tgt →
      IsPLHomeoOn (ccmPrism3D D_dom) (ccmPrism3D D_tgt)
        (liftStrip2D ψ_in) (liftStrip2D ψ_in_inv) →
      IsPLHomeoOn (ccmPrism3D D_dom_col) (ccmPrism3D D_tgt_col)
        (liftStrip2D ψ_col) (liftStrip2D ψ_col_inv) →
      Set.EqOn ψ ψ_in D_dom →
      Set.EqOn ψ ψ_col D_dom_col →
      Set.EqOn ψ_inv ψ_in_inv D_tgt →
      Set.EqOn ψ_inv ψ_col_inv D_tgt_col →
      IsPLHomeoOn (ccmPrism3D D_out) (ccmPrism3D D_out)
        (liftStrip2D ψ) (liftStrip2D ψ_inv)) :=
by
  classical
  intro hPAOpen hMeisters

  have hR3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hMk_eta : ∀ x : R3, BraidClosure.mkR3 (x 0) (x 1) (x 2) = x :=
    fun x => hR3_ext rfl rfl rfl

  have hInner_mk : ∀ (a₀ a₁ a₂ : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 a₀ a₁ a₂) x = a₀ * x 0 + a₁ * x 1 + a₂ * x 2 := by
    intro a₀ a₁ a₂ x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change x 0 * a₀ + x 1 * a₁ + x 2 * a₂ = a₀ * x 0 + a₁ * x 1 + a₂ * x 2
    ring

  have hInner_expand : ∀ (n x : R3),
      inner ℝ n x = n 0 * x 0 + n 1 * x 1 + n 2 * x 2 := by
    intro n x
    conv_lhs => rw [← hMk_eta n]
    exact hInner_mk (n 0) (n 1) (n 2) x

  
  have hAvoidEdges : ∀ (P : List (ℝ × ℝ)) (q_c : ℝ × ℝ) (r : ℝ),
      0 < r →
      ∃ z : ℝ × ℝ,
        |z.1 - q_c.1| < r / 2 ∧ |z.2 - q_c.2| < r / 2 ∧ z ∉ polyEdgeSet2D P := by
    intro P q_c r hr
    let M : ℕ := P.length
    let denom : ℝ := 2 * ((M : ℝ) + 2)
    have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
    have hdenom_ne : denom ≠ 0 := ne_of_gt hdenom_pos
    have hr_ne : r ≠ 0 := ne_of_gt hr
    let g : ℝ → ℕ → ℝ := fun c₀ k => c₀ + (((k : ℝ) + 1) / denom) * r
    have hg_inj : ∀ c₀ : ℝ, Function.Injective (g c₀) := by
      intro c₀ k₁ k₂ hEq
      dsimp only [g] at hEq
      have h1 : (((k₁ : ℝ) + 1) / denom) * r = (((k₂ : ℝ) + 1) / denom) * r := by linarith
      have h2 : ((k₁ : ℝ) + 1) / denom = ((k₂ : ℝ) + 1) / denom := mul_right_cancel₀ hr_ne h1
      have h3 : (k₁ : ℝ) + 1 = (k₂ : ℝ) + 1 := (div_left_inj' hdenom_ne).mp h2
      have h4 : (k₁ : ℝ) = (k₂ : ℝ) := by linarith
      exact Nat.cast_injective h4
    have hg_bound : ∀ (c₀ : ℝ) (k : ℕ), k < M + 1 → |g c₀ k - c₀| < r / 2 := by
      intro c₀ k hk
      have hk_real : (k : ℝ) + 1 ≤ (M : ℝ) + 1 := by exact_mod_cast hk
      have hnum_pos : 0 < (k : ℝ) + 1 := by positivity
      have hfrac_pos : 0 < ((k : ℝ) + 1) / denom := div_pos hnum_pos hdenom_pos
      have hfrac_lt : ((k : ℝ) + 1) / denom < 1 / 2 := by
        rw [div_lt_div_iff₀ hdenom_pos (by norm_num : (0 : ℝ) < 2)]
        dsimp [denom]
        linarith
      have hdiff_eq : g c₀ k - c₀ = (((k : ℝ) + 1) / denom) * r := by dsimp [g]; ring
      rw [hdiff_eq, abs_of_pos (mul_pos hfrac_pos hr)]
      nlinarith
    let candX : Finset ℝ := (Finset.range (M + 1)).image (g q_c.1)
    let badX : Finset ℝ := P.toFinset.image Prod.fst
    have hcandX_card : candX.card = M + 1 := by
      rw [Finset.card_image_of_injective _ (hg_inj q_c.1), Finset.card_range]
    have hbadX_card : badX.card < candX.card := by
      rw [hcandX_card]
      have h1 : badX.card ≤ P.toFinset.card := Finset.card_image_le
      have h2 : P.toFinset.card ≤ M := List.toFinset_card_le P
      omega
    obtain ⟨x_star, hx_cand, hx_not_bad⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card hbadX_card
    rcases Finset.mem_image.mp hx_cand with ⟨kx, hkx_mem, rfl⟩
    have hkx_lt : kx < M + 1 := Finset.mem_range.mp hkx_mem
    let x₀ : ℝ := g q_c.1 kx
    have hx₀_bound : |x₀ - q_c.1| < r / 2 := hg_bound q_c.1 kx hkx_lt
    let yHit : Fin M → ℝ := fun i =>
      let a := P[i.val]'i.isLt
      let b := P[(i.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      a.2 + ((x₀ - a.1) / (b.1 - a.1)) * (b.2 - a.2)
    let candY : Finset ℝ := (Finset.range (M + 1)).image (g q_c.2)
    let badY : Finset ℝ := (Finset.univ : Finset (Fin M)).image yHit
    have hcandY_card : candY.card = M + 1 := by
      rw [Finset.card_image_of_injective _ (hg_inj q_c.2), Finset.card_range]
    have hbadY_card : badY.card < candY.card := by
      rw [hcandY_card]
      have h1 : badY.card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_image_le
      rw [Finset.card_univ, Fintype.card_fin] at h1
      omega
    obtain ⟨y_star, hy_cand, hy_not_bad⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card hbadY_card
    rcases Finset.mem_image.mp hy_cand with ⟨ky, hky_mem, rfl⟩
    have hky_lt : ky < M + 1 := Finset.mem_range.mp hky_mem
    let y₀ : ℝ := g q_c.2 ky
    have hy₀_bound : |y₀ - q_c.2| < r / 2 := hg_bound q_c.2 ky hky_lt
    refine ⟨(x₀, y₀), hx₀_bound, hy₀_bound, ?_⟩
    intro hInEdge
    rcases Set.mem_iUnion.mp hInEdge with ⟨i, hi_seg⟩
    rw [segment_eq_image] at hi_seg
    rcases hi_seg with ⟨θ, _, hθ_eq⟩
    let a := P[i.val]'i.isLt
    let b := P[(i.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    have hθ1 : (1 - θ) * a.1 + θ * b.1 = x₀ := congrArg Prod.fst hθ_eq
    have hθ2 : (1 - θ) * a.2 + θ * b.2 = y₀ := congrArg Prod.snd hθ_eq
    by_cases hba : b.1 = a.1
    · have hx_eq : x₀ = a.1 := by rw [hba] at hθ1; linarith
      have ha_mem : a ∈ P.toFinset := List.mem_toFinset.mpr (List.getElem_mem i.isLt)
      have ha1_bad : a.1 ∈ badX := Finset.mem_image_of_mem Prod.fst ha_mem
      apply hx_not_bad
      change x₀ ∈ badX
      rwa [hx_eq]
    · have hsub_ne : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hba
      have hθ_val : θ = (x₀ - a.1) / (b.1 - a.1) := by
        apply (eq_div_iff hsub_ne).mpr
        linarith
      have hy_eq : y₀ = yHit i := by
        dsimp only [yHit, a, b]
        rw [← hθ_val]
        linarith
      apply hy_not_bad
      change y₀ ∈ badY
      rw [hy_eq]
      exact Finset.mem_image_of_mem yHit (Finset.mem_univ i)

  
  have hStrictHalf : ∀ (H : PolyCell3) (n : R3) (r : ℝ) (x : R3),
      (n, r) ∈ H → n ≠ 0 → x ∈ interior (polyCellSet H) → inner ℝ n x < r := by
    intro H n r x hp hn hx
    have hle : inner ℝ n x ≤ r := (interior_subset hx) (n, r) hp
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      have hnorm_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn
      have hnorm_ne : ‖n‖ ≠ 0 := ne_of_gt hnorm_pos
      let t : ℝ := ε / (2 * ‖n‖)
      have ht_pos : 0 < t := div_pos hε (by positivity)
      let y : R3 := x + t • n
      have hy_ball : y ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, dist_eq_norm, show y - x = t • n by dsimp [y]; abel,
          norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
        have hcalc : t * ‖n‖ = ε / 2 := by
          dsimp [t]
          field_simp [hnorm_ne]
        linarith
      have hy_le : inner ℝ n y ≤ r := (interior_subset (hBall hy_ball)) (n, r) hp
      have hy_inner : inner ℝ n y = r + t * (‖n‖ ^ 2) := by
        dsimp [y]
        rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, heq]
      have hpos_add : 0 < t * (‖n‖ ^ 2) := mul_pos ht_pos (sq_pos_of_pos hnorm_pos)
      linarith

  
  have hTriPrismProps : ∀ (u : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (u.2.1 - u.1) (u.2.2 - u.1) →
      ((1 / 3 : ℝ) • u.1 + (1 / 3 : ℝ) • u.2.1 + (1 / 3 : ℝ) • u.2.2) ∈ triInt2D u ∧
      IsOpen (triInt2D u) ∧
      polyCellSet (ccmTriPrismCell3 u) = ccmPrism3D (triHull2D u) ∧
      interior (polyCellSet (ccmTriPrismCell3 u)) =
        {x : R3 | (x 0, x 1) ∈ triInt2D u ∧ x 2 ∈ Set.Ioo (0 : ℝ) 1} ∧
      (interior (polyCellSet (ccmTriPrismCell3 u))).Nonempty ∧
      interior (triHull2D u) = triInt2D u := by
    intro u hD
    let a := u.1
    let b := u.2.1
    let c := u.2.2
    let D := det2D (b - a) (c - a)
    have hD_pos : 0 < D := hD
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    have hbary_sum : ∀ q : ℝ × ℝ, pcr_bary0 u q + pcr_bary1 u q + pcr_bary2 u q = 1 := by
      intro q; unfold pcr_bary0; ring
    have hDivLin : ∀ (x y u₀ u₁ u₂ : ℝ),
        (1 - x / D - y / D) * u₀ + (x / D) * u₁ + (y / D) * u₂ =
          ((D - x - y) * u₀ + x * u₁ + y * u₂) / D := by
      intro x y u₀ u₁ u₂
      rw [eq_div_iff hD_ne]
      calc ((1 - x / D - y / D) * u₀ + x / D * u₁ + y / D * u₂) * D
          = (D - x / D * D - y / D * D) * u₀ + (x / D * D) * u₁ + (y / D * D) * u₂ := by ring
        _ = (D - x - y) * u₀ + x * u₁ + y * u₂ := by
            rw [div_mul_cancel₀ x hD_ne, div_mul_cancel₀ y hD_ne]
    have hbary_rec : ∀ q : ℝ × ℝ,
        pcr_bary0 u q • a + pcr_bary1 u q • b + pcr_bary2 u q • c = q := by
      intro q
      apply Prod.ext
      · change pcr_bary0 u q * a.1 + pcr_bary1 u q * b.1 + pcr_bary2 u q * c.1 = q.1
        unfold pcr_bary0 pcr_bary1 pcr_bary2
        change (1 - det2D (q - a) (c - a) / D - det2D (b - a) (q - a) / D) * a.1 +
          (det2D (q - a) (c - a) / D) * b.1 + (det2D (b - a) (q - a) / D) * c.1 = q.1
        rw [hDivLin, div_eq_iff hD_ne]
        simp only [D, det2D, a, b, c, Prod.fst_sub, Prod.snd_sub]
        ring
      · change pcr_bary0 u q * a.2 + pcr_bary1 u q * b.2 + pcr_bary2 u q * c.2 = q.2
        unfold pcr_bary0 pcr_bary1 pcr_bary2
        change (1 - det2D (q - a) (c - a) / D - det2D (b - a) (q - a) / D) * a.2 +
          (det2D (q - a) (c - a) / D) * b.2 + (det2D (b - a) (q - a) / D) * c.2 = q.2
        rw [hDivLin, div_eq_iff hD_ne]
        simp only [D, det2D, a, b, c, Prod.fst_sub, Prod.snd_sub]
        ring
    have hbary_eval : ∀ (α β γ : ℝ), α + β + γ = 1 →
        let q := α • a + β • b + γ • c
        pcr_bary0 u q = α ∧ pcr_bary1 u q = β ∧ pcr_bary2 u q = γ := by
      intro α β γ hsum
      dsimp only
      have hα : α = 1 - β - γ := by linarith
      have h1 : pcr_bary1 u (α • a + β • b + γ • c) = β := by
        unfold pcr_bary1
        change det2D ((α • a + β • b + γ • c) - a) (c - a) / D = β
        rw [div_eq_iff hD_ne, hα]
        simp only [D, det2D, a, b, c, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have h2 : pcr_bary2 u (α • a + β • b + γ • c) = γ := by
        unfold pcr_bary2
        change det2D (b - a) ((α • a + β • b + γ • c) - a) / D = γ
        rw [div_eq_iff hD_ne, hα]
        simp only [D, det2D, a, b, c, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      refine ⟨?_, h1, h2⟩
      unfold pcr_bary0
      rw [h1, h2]
      linarith
    have hbary_aff : ∀ (p₁ p₂ : ℝ × ℝ) (s t : ℝ), s + t = 1 →
        pcr_bary1 u (s • p₁ + t • p₂) = s * pcr_bary1 u p₁ + t * pcr_bary1 u p₂ ∧
        pcr_bary2 u (s • p₁ + t • p₂) = s * pcr_bary2 u p₁ + t * pcr_bary2 u p₂ := by
      intro p₁ p₂ s t hst
      have hs : s = 1 - t := by linarith
      constructor
      · apply mul_right_cancel₀ hD_ne
        unfold pcr_bary1
        change (det2D ((s • p₁ + t • p₂) - a) (c - a) / D) * D =
          (s * (det2D (p₁ - a) (c - a) / D) + t * (det2D (p₂ - a) (c - a) / D)) * D
        have hrhs :
            (s * (det2D (p₁ - a) (c - a) / D) + t * (det2D (p₂ - a) (c - a) / D)) * D =
              s * (det2D (p₁ - a) (c - a) / D * D) + t * (det2D (p₂ - a) (c - a) / D * D) := by
          ring
        rw [hrhs, div_mul_cancel₀ _ hD_ne, div_mul_cancel₀ _ hD_ne, div_mul_cancel₀ _ hD_ne, hs]
        simp only [det2D, a, c, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      · apply mul_right_cancel₀ hD_ne
        unfold pcr_bary2
        change (det2D (b - a) ((s • p₁ + t • p₂) - a) / D) * D =
          (s * (det2D (b - a) (p₁ - a) / D) + t * (det2D (b - a) (p₂ - a) / D)) * D
        have hrhs :
            (s * (det2D (b - a) (p₁ - a) / D) + t * (det2D (b - a) (p₂ - a) / D)) * D =
              s * (det2D (b - a) (p₁ - a) / D * D) + t * (det2D (b - a) (p₂ - a) / D * D) := by
          ring
        rw [hrhs, div_mul_cancel₀ _ hD_ne, div_mul_cancel₀ _ hD_ne, div_mul_cancel₀ _ hD_ne, hs]
        simp only [det2D, a, b, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
    have hHull_iff : ∀ q : ℝ × ℝ,
        q ∈ triHull2D u ↔ 0 ≤ pcr_bary0 u q ∧ 0 ≤ pcr_bary1 u q ∧ 0 ≤ pcr_bary2 u q := by
      have hSub : triHull2D u ⊆
          {q : ℝ × ℝ | 0 ≤ pcr_bary0 u q ∧ 0 ≤ pcr_bary1 u q ∧ 0 ≤ pcr_bary2 u q} := by
        refine convexHull_min ?_ ?_
        · intro q hq
          rcases hq with rfl | rfl | rfl
          · have he := hbary_eval 1 0 0 (by ring)
            simp only [one_smul, zero_smul, add_zero] at he
            exact ⟨by linarith [he.1], by linarith [he.2.1], by linarith [he.2.2]⟩
          · have he := hbary_eval 0 1 0 (by ring)
            simp only [one_smul, zero_smul, zero_add, add_zero] at he
            exact ⟨by linarith [he.1], by linarith [he.2.1], by linarith [he.2.2]⟩
          · have he := hbary_eval 0 0 1 (by ring)
            simp only [one_smul, zero_smul, zero_add] at he
            exact ⟨by linarith [he.1], by linarith [he.2.1], by linarith [he.2.2]⟩
        · intro p₁ hp₁ p₂ hp₂ s t hs ht hst
          obtain ⟨haff1, haff2⟩ := hbary_aff p₁ p₂ s t hst
          have haff0 : pcr_bary0 u (s • p₁ + t • p₂) =
              s * pcr_bary0 u p₁ + t * pcr_bary0 u p₂ := by
            unfold pcr_bary0
            rw [haff1, haff2]
            linear_combination -hst
          refine ⟨?_, ?_, ?_⟩
          · rw [haff0]; exact add_nonneg (mul_nonneg hs hp₁.1) (mul_nonneg ht hp₂.1)
          · rw [haff1]; exact add_nonneg (mul_nonneg hs hp₁.2.1) (mul_nonneg ht hp₂.2.1)
          · rw [haff2]; exact add_nonneg (mul_nonneg hs hp₁.2.2) (mul_nonneg ht hp₂.2.2)
      intro q
      constructor
      · exact fun hq => hSub hq
      · rintro ⟨h0, h1, h2⟩
        have ha_in : a ∈ triHull2D u := subset_convexHull ℝ _ (by simp [a])
        have hb_in : b ∈ triHull2D u := subset_convexHull ℝ _ (by simp [b])
        have hc_in : c ∈ triHull2D u := subset_convexHull ℝ _ (by simp [c])
        have hConv : Convex ℝ (triHull2D u) := convex_convexHull ℝ _
        rcases eq_or_lt_of_le (add_nonneg h1 h2) with hs0 | hs_pos
        · have hb1_0 : pcr_bary1 u q = 0 := by linarith
          have hb2_0 : pcr_bary2 u q = 0 := by linarith
          have hb0_1 : pcr_bary0 u q = 1 := by linarith [hbary_sum q]
          have hq_eq : q = a := by
            rw [← hbary_rec q, hb0_1, hb1_0, hb2_0]
            simp
          rwa [hq_eq]
        · let s : ℝ := pcr_bary1 u q + pcr_bary2 u q
          have hs_ne : s ≠ 0 := ne_of_gt hs_pos
          let w : ℝ × ℝ := (pcr_bary1 u q / s) • b + (pcr_bary2 u q / s) • c
          have hw_in : w ∈ triHull2D u :=
            hConv hb_in hc_in (div_nonneg h1 (le_of_lt hs_pos))
              (div_nonneg h2 (le_of_lt hs_pos))
              (by rw [← add_div]; exact div_self hs_ne)
          have hcomb_in : pcr_bary0 u q • a + s • w ∈ triHull2D u :=
            hConv ha_in hw_in h0 (le_of_lt hs_pos) (by dsimp [s]; linarith [hbary_sum q])
          have hcomb_eq : pcr_bary0 u q • a + s • w = q := by
            calc pcr_bary0 u q • a + s • w
                = pcr_bary0 u q • a + pcr_bary1 u q • b + pcr_bary2 u q • c := by
                    apply Prod.ext <;> dsimp only [w, Prod.fst_add, Prod.snd_add,
                      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
                    · calc pcr_bary0 u q * a.1 +
                            s * (pcr_bary1 u q / s * b.1 + pcr_bary2 u q / s * c.1)
                          = pcr_bary0 u q * a.1 + (pcr_bary1 u q / s * s) * b.1 +
                              (pcr_bary2 u q / s * s) * c.1 := by ring
                        _ = pcr_bary0 u q * a.1 + pcr_bary1 u q * b.1 + pcr_bary2 u q * c.1 := by
                            rw [div_mul_cancel₀ _ hs_ne, div_mul_cancel₀ _ hs_ne]
                    · calc pcr_bary0 u q * a.2 +
                            s * (pcr_bary1 u q / s * b.2 + pcr_bary2 u q / s * c.2)
                          = pcr_bary0 u q * a.2 + (pcr_bary1 u q / s * s) * b.2 +
                              (pcr_bary2 u q / s * s) * c.2 := by ring
                        _ = pcr_bary0 u q * a.2 + pcr_bary1 u q * b.2 + pcr_bary2 u q * c.2 := by
                            rw [div_mul_cancel₀ _ hs_ne, div_mul_cancel₀ _ hs_ne]
              _ = q := hbary_rec q
          rwa [hcomb_eq] at hcomb_in
    have hInt_iff : ∀ q : ℝ × ℝ,
        q ∈ triInt2D u ↔ 0 < pcr_bary0 u q ∧ 0 < pcr_bary1 u q ∧ 0 < pcr_bary2 u q := by
      intro q
      constructor
      · rintro ⟨hq_hull, hq_not_edge⟩
        obtain ⟨h0, h1, h2⟩ := (hHull_iff q).mp hq_hull
        have h0_ne : pcr_bary0 u q ≠ 0 := by
          intro he0
          apply hq_not_edge
          left; right
          rw [segment_eq_image]
          refine ⟨pcr_bary2 u q, ⟨h2, by linarith [hbary_sum q]⟩, ?_⟩
          have hb1_eq : pcr_bary1 u q = 1 - pcr_bary2 u q := by linarith [hbary_sum q]
          conv_rhs => rw [← hbary_rec q, he0, hb1_eq]
          simp [b, c]
        have h1_ne : pcr_bary1 u q ≠ 0 := by
          intro he1
          apply hq_not_edge
          right
          rw [segment_eq_image]
          refine ⟨pcr_bary0 u q, ⟨h0, by linarith [hbary_sum q]⟩, ?_⟩
          have hb2_eq : pcr_bary2 u q = 1 - pcr_bary0 u q := by linarith [hbary_sum q]
          conv_rhs => rw [← hbary_rec q, he1, hb2_eq]
          ext <;> simp [a, c] <;> ring
        have h2_ne : pcr_bary2 u q ≠ 0 := by
          intro he2
          apply hq_not_edge
          left; left
          rw [segment_eq_image]
          refine ⟨pcr_bary1 u q, ⟨h1, by linarith [hbary_sum q]⟩, ?_⟩
          have hb0_eq : pcr_bary0 u q = 1 - pcr_bary1 u q := by linarith [hbary_sum q]
          conv_rhs => rw [← hbary_rec q, he2, hb0_eq]
          simp [a, b]
        exact ⟨lt_of_le_of_ne h0 h0_ne.symm,
          lt_of_le_of_ne h1 h1_ne.symm,
          lt_of_le_of_ne h2 h2_ne.symm⟩
      · rintro ⟨h0, h1, h2⟩
        refine ⟨(hHull_iff q).mpr ⟨le_of_lt h0, le_of_lt h1, le_of_lt h2⟩, ?_⟩
        rintro ((hab | hbc) | hca)
        · rw [segment_eq_image] at hab
          rcases hab with ⟨t, _, rfl⟩
          have he := hbary_eval (1 - t) t 0 (by ring)
          simp only [zero_smul, add_zero] at he
          linarith [he.2.2]
        · rw [segment_eq_image] at hbc
          rcases hbc with ⟨t, _, rfl⟩
          have he := hbary_eval 0 (1 - t) t (by ring)
          simp only [zero_smul, zero_add] at he
          linarith [he.1]
        · rw [segment_eq_image] at hca
          rcases hca with ⟨t, _, hEq⟩
          have hEq' : t • a + (0 : ℝ) • b + (1 - t) • c = q := by
            rw [← hEq]; ext <;> simp [a, c] <;> ring
          have he := hbary_eval t 0 (1 - t) (by ring)
          dsimp only at he
          rw [hEq'] at he
          linarith [he.2.1]
    have hCtr_int : ((1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c) ∈ triInt2D u := by
      rw [hInt_iff]
      obtain ⟨e0, e1, e2⟩ := hbary_eval (1 / 3) (1 / 3) (1 / 3) (by ring)
      exact ⟨by linarith, by linarith, by linarith⟩
    have hCont_b1 : Continuous (pcr_bary1 u) := by
      unfold pcr_bary1 det2D
      exact (((continuous_fst.sub continuous_const).mul continuous_const).sub
        ((continuous_snd.sub continuous_const).mul continuous_const)).div_const _
    have hCont_b2 : Continuous (pcr_bary2 u) := by
      unfold pcr_bary2 det2D
      exact ((continuous_const.mul (continuous_snd.sub continuous_const)).sub
        (continuous_const.mul (continuous_fst.sub continuous_const))).div_const _
    have hCont_b0 : Continuous (pcr_bary0 u) :=
      (continuous_const.sub hCont_b1).sub hCont_b2
    have hOpen_int2D : IsOpen (triInt2D u) := by
      have hEq : triInt2D u =
          {q | 0 < pcr_bary0 u q} ∩ ({q | 0 < pcr_bary1 u q} ∩ {q | 0 < pcr_bary2 u q}) := by
        ext q; exact hInt_iff q
      rw [hEq]
      exact (isOpen_lt continuous_const hCont_b0).inter
        ((isOpen_lt continuous_const hCont_b1).inter (isOpen_lt continuous_const hCont_b2))
    let n₁ := BraidClosure.mkR3 (-(c.2 - a.2)) (c.1 - a.1) 0
    let r₁ := -(c.2 - a.2) * a.1 + (c.1 - a.1) * a.2
    let n₂ := BraidClosure.mkR3 (b.2 - a.2) (-(b.1 - a.1)) 0
    let r₂ := (b.2 - a.2) * a.1 - (b.1 - a.1) * a.2
    let n₃ := -n₁ - n₂
    let r₃ := D - r₁ - r₂
    have hSlack1 : ∀ x : R3, inner ℝ n₁ x - r₁ = -D * pcr_bary1 u (x 0, x 1) := by
      intro x
      dsimp only [n₁, r₁]
      rw [hInner_mk]
      unfold pcr_bary1
      change -(c.2 - a.2) * x 0 + (c.1 - a.1) * x 1 + 0 * x 2 -
        (-(c.2 - a.2) * a.1 + (c.1 - a.1) * a.2) =
        -D * (det2D ((x 0, x 1) - a) (c - a) / D)
      have hmul : -D * (det2D ((x 0, x 1) - a) (c - a) / D) =
          -(det2D ((x 0, x 1) - a) (c - a) / D * D) := by ring
      rw [hmul, div_mul_cancel₀ _ hD_ne]
      simp only [det2D, a, c, Prod.fst_sub, Prod.snd_sub]
      ring
    have hSlack2 : ∀ x : R3, inner ℝ n₂ x - r₂ = -D * pcr_bary2 u (x 0, x 1) := by
      intro x
      dsimp only [n₂, r₂]
      rw [hInner_mk]
      unfold pcr_bary2
      change (b.2 - a.2) * x 0 + -(b.1 - a.1) * x 1 + 0 * x 2 -
        ((b.2 - a.2) * a.1 - (b.1 - a.1) * a.2) =
        -D * (det2D (b - a) ((x 0, x 1) - a) / D)
      have hmul : -D * (det2D (b - a) ((x 0, x 1) - a) / D) =
          -(det2D (b - a) ((x 0, x 1) - a) / D * D) := by ring
      rw [hmul, div_mul_cancel₀ _ hD_ne]
      simp only [det2D, a, b, Prod.fst_sub, Prod.snd_sub]
      ring
    have hSlack3 : ∀ x : R3, inner ℝ n₃ x - r₃ = -D * pcr_bary0 u (x 0, x 1) := by
      intro x
      dsimp only [n₃, r₃]
      rw [inner_sub_left, inner_neg_left]
      have hs1 := hSlack1 x
      have hs2 := hSlack2 x
      unfold pcr_bary0
      linarith
    have hSlack4 : ∀ x : R3, inner ℝ (BraidClosure.mkR3 0 0 (-1)) x = -x 2 := by
      intro x; rw [hInner_mk]; ring
    have hSlack5 : ∀ x : R3, inner ℝ (BraidClosure.mkR3 0 0 1) x = x 2 := by
      intro x; rw [hInner_mk]; ring
    have hCell_eq : polyCellSet (ccmTriPrismCell3 u) = ccmPrism3D (triHull2D u) := by
      ext x
      simp only [polyCellSet, ccmTriPrismCell3, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, ccmPrism3D, Set.mem_ofPred_eq, Set.mem_Icc, hHull_iff]
      change (inner ℝ n₁ x ≤ r₁ ∧ inner ℝ n₂ x ≤ r₂ ∧ inner ℝ n₃ x ≤ r₃ ∧
          inner ℝ (BraidClosure.mkR3 0 0 (-1)) x ≤ 0 ∧
          inner ℝ (BraidClosure.mkR3 0 0 1) x ≤ 1) ↔
        ((0 ≤ pcr_bary0 u (x 0, x 1) ∧ 0 ≤ pcr_bary1 u (x 0, x 1) ∧
          0 ≤ pcr_bary2 u (x 0, x 1)) ∧ 0 ≤ x 2 ∧ x 2 ≤ 1)
      have hs1 := hSlack1 x
      have hs2 := hSlack2 x
      have hs3 := hSlack3 x
      rw [hSlack4 x, hSlack5 x]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        refine ⟨⟨by nlinarith, by nlinarith, by nlinarith⟩, by linarith, h5⟩
      · rintro ⟨⟨hb0, hb1, hb2⟩, hx0, hx1⟩
        exact ⟨by nlinarith, by nlinarith, by nlinarith, by linarith, hx1⟩
    have hn1_ne : n₁ ≠ 0 := by
      intro h0
      have hc0 : -(c.2 - a.2) = 0 := congrArg (fun v : R3 => v 0) h0
      have hc1 : c.1 - a.1 = 0 := congrArg (fun v : R3 => v 1) h0
      have hc2_eq : c.2 = a.2 := by linarith
      have hc1_eq : c.1 = a.1 := by linarith
      have hD0 : D = 0 := by dsimp [D, det2D]; rw [hc1_eq, hc2_eq]; ring
      exact hD_ne hD0
    have hn2_ne : n₂ ≠ 0 := by
      intro h0
      have hb0 : b.2 - a.2 = 0 := congrArg (fun v : R3 => v 0) h0
      have hb1 : -(b.1 - a.1) = 0 := congrArg (fun v : R3 => v 1) h0
      have hb2_eq : b.2 = a.2 := by linarith
      have hb1_eq : b.1 = a.1 := by linarith
      have hD0 : D = 0 := by dsimp [D, det2D]; rw [hb1_eq, hb2_eq]; ring
      exact hD_ne hD0
    have hn3_ne : n₃ ≠ 0 := by
      intro h0
      have hk0 : n₃ 0 = 0 := congrArg (fun v : R3 => v 0) h0
      have hk1 : n₃ 1 = 0 := congrArg (fun v : R3 => v 1) h0
      change -(-(c.2 - a.2)) - (b.2 - a.2) = 0 at hk0
      change -(c.1 - a.1) - (-(b.1 - a.1)) = 0 at hk1
      have hcb2 : c.2 = b.2 := by linarith
      have hcb1 : c.1 = b.1 := by linarith
      have hD0 : D = 0 := by dsimp [D, det2D]; rw [hcb1, hcb2]; ring
      exact hD_ne hD0
    have hn4_ne : BraidClosure.mkR3 0 0 (-1) ≠ 0 := by
      intro h0
      have h := congrArg (fun v : R3 => v 2) h0
      change (-1 : ℝ) = 0 at h
      norm_num at h
    have hn5_ne : BraidClosure.mkR3 0 0 1 ≠ 0 := by
      intro h0
      have h := congrArg (fun v : R3 => v 2) h0
      change (1 : ℝ) = 0 at h
      norm_num at h
    have hOpen_prismInt :
        IsOpen {x : R3 | (x 0, x 1) ∈ triInt2D u ∧ x 2 ∈ Set.Ioo (0 : ℝ) 1} :=
      (hOpen_int2D.preimage ((hCont_coord 0).prodMk (hCont_coord 1))).inter
        (isOpen_Ioo.preimage (hCont_coord 2))
    have hPrismInt_eq : interior (polyCellSet (ccmTriPrismCell3 u)) =
        {x : R3 | (x 0, x 1) ∈ triInt2D u ∧ x 2 ∈ Set.Ioo (0 : ℝ) 1} := by
      refine Set.Subset.antisymm ?_ ?_
      · intro x hx
        have hlt1 : inner ℝ n₁ x < r₁ :=
          hStrictHalf (ccmTriPrismCell3 u) n₁ r₁ x List.mem_cons_self hn1_ne hx
        have hlt2 : inner ℝ n₂ x < r₂ :=
          hStrictHalf (ccmTriPrismCell3 u) n₂ r₂ x
            (List.mem_cons_of_mem _ List.mem_cons_self) hn2_ne hx
        have hlt3 : inner ℝ n₃ x < r₃ :=
          hStrictHalf (ccmTriPrismCell3 u) n₃ r₃ x
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hn3_ne hx
        have hlt4 : inner ℝ (BraidClosure.mkR3 0 0 (-1)) x < 0 :=
          hStrictHalf (ccmTriPrismCell3 u) _ 0 x
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self))) hn4_ne hx
        have hlt5 : inner ℝ (BraidClosure.mkR3 0 0 1) x < 1 :=
          hStrictHalf (ccmTriPrismCell3 u) _ 1 x
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) hn5_ne hx
        have hs1 := hSlack1 x
        have hs2 := hSlack2 x
        have hs3 := hSlack3 x
        rw [hSlack4 x] at hlt4
        rw [hSlack5 x] at hlt5
        refine ⟨(hInt_iff (x 0, x 1)).mpr ⟨by nlinarith, by nlinarith, by nlinarith⟩,
          ⟨by linarith, hlt5⟩⟩
      · refine interior_maximal ?_ hOpen_prismInt
        rw [hCell_eq]
        rintro x ⟨hx_int, hx_z⟩
        exact ⟨hx_int.1, Set.Ioo_subset_Icc_self hx_z⟩
    have hPrismInt_ne : (interior (polyCellSet (ccmTriPrismCell3 u))).Nonempty := by
      rw [hPrismInt_eq]
      let q_c := (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c
      refine ⟨BraidClosure.mkR3 q_c.1 q_c.2 (1 / 2), ?_⟩
      change (q_c.1, q_c.2) ∈ triInt2D u ∧ (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1
      exact ⟨hCtr_int, by norm_num, by norm_num⟩
    have hTriInt_eq : interior (triHull2D u) = triInt2D u := by
      refine Set.Subset.antisymm ?_ (interior_maximal Set.sdiff_subset hOpen_int2D)
      intro q hq
      let U₃ : Set R3 :=
        {x : R3 | (x 0, x 1) ∈ interior (triHull2D u) ∧ x 2 ∈ Set.Ioo (0 : ℝ) 1}
      have hOpen_U₃ : IsOpen U₃ :=
        (isOpen_interior.preimage ((hCont_coord 0).prodMk (hCont_coord 1))).inter
          (isOpen_Ioo.preimage (hCont_coord 2))
      have hSub_U₃ : U₃ ⊆ polyCellSet (ccmTriPrismCell3 u) := by
        rw [hCell_eq]
        rintro x ⟨hx1, hx2⟩
        exact ⟨interior_subset hx1, Set.Ioo_subset_Icc_self hx2⟩
      have hMem_U₃ : BraidClosure.mkR3 q.1 q.2 (1 / 2) ∈ U₃ := by
        change (q.1, q.2) ∈ interior (triHull2D u) ∧ (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1
        exact ⟨hq, by norm_num, by norm_num⟩
      have hInInt := interior_maximal hSub_U₃ hOpen_U₃ hMem_U₃
      rw [hPrismInt_eq] at hInInt
      exact hInInt.1
    exact ⟨hCtr_int, hOpen_int2D, hCell_eq, hPrismInt_eq, hPrismInt_ne, hTriInt_eq⟩

  
  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq]; exact isClosed_univ
    | cons p rest ih =>
      have hEq : polyCellSet (p :: rest) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet rest := by
        ext x; simp [polyCellSet]
      rw [hEq]
      have hCont_lin : Continuous (fun x : R3 => inner ℝ p.1 x) := by
        have hfun : (fun x : R3 => inner ℝ p.1 x) =
            fun x : R3 => p.1 0 * x 0 + p.1 1 * x 1 + p.1 2 * x 2 := by
          funext x; exact hInner_expand p.1 x
        rw [hfun]
        exact (((continuous_const.mul (hCont_coord 0)).add
          (continuous_const.mul (hCont_coord 1))).add
          (continuous_const.mul (hCont_coord 2)))
      exact (isClosed_le hCont_lin continuous_const).inter ih

  have hPAOfCells : ∀ {X : Set R3} {cells : List PolyCell3} {F : R3 → R3},
      IsPolyCellPartition X cells →
      (∀ H ∈ cells, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn F A (polyCellSet H)) →
      IsPiecewiseAffineMapOn X F := by
    intro X cells F hPart hAff
    have hListCont : ∀ L : List PolyCell3,
        (∀ H ∈ L, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn F A (polyCellSet H)) →
        IsClosed {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} ∧
          ContinuousOn F {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} := by
      intro L
      induction L with
      | nil =>
        intro _
        have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
          ext x; simp
        rw [hEq]
        exact ⟨isClosed_empty, continuousOn_empty F⟩
      | cons H₀ rest ih =>
        intro hL
        obtain ⟨A₀, hA₀⟩ := hL H₀ List.mem_cons_self
        obtain ⟨hCl_rest, hCont_rest⟩ :=
          ih (fun H hH => hL H (List.mem_cons_of_mem H₀ hH))
        have hEq : {x : R3 | ∃ H ∈ H₀ :: rest, x ∈ polyCellSet H} =
            polyCellSet H₀ ∪ {x : R3 | ∃ H ∈ rest, x ∈ polyCellSet H} := by
          ext x; simp [List.mem_cons, exists_eq_or_imp]
        rw [hEq]
        have hCont₀ : ContinuousOn F (polyCellSet H₀) :=
          A₀.continuous_of_finiteDimensional.continuousOn.congr hA₀
        exact ⟨(hClosedCell H₀).union hCl_rest,
          hCont₀.union_of_isClosed hCont_rest (hClosedCell H₀) hCl_rest⟩
    have hContX : ContinuousOn F X := by
      rw [hPart.2.2]
      exact (hListCont cells hAff).2
    exact ⟨hContX, cells, hPart, hAff⟩

  have hPACongr : ∀ {Y : Set R3} {F G : R3 → R3},
      IsPiecewiseAffineMapOn Y F → Set.EqOn G F Y → IsPiecewiseAffineMapOn Y G := by
    intro Y F G hPA hEq
    obtain ⟨cells, hPart, hAff⟩ := hPA.2
    refine ⟨hPA.1.congr hEq, cells, hPart, ?_⟩
    intro H hH
    obtain ⟨A, hA⟩ := hAff H hH
    refine ⟨A, (hEq.mono ?_).trans hA⟩
    intro x hx
    rw [hPart.2.2]
    exact ⟨H, hH, hx⟩

  have hAppendPart : ∀ {X₁ X₂ : Set R3} {L₁ L₂ : List PolyCell3},
      IsPolyCellPartition X₁ L₁ →
      IsPolyCellPartition X₂ L₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPolyCellPartition (X₁ ∪ X₂) (L₁ ++ L₂) := by
    intro X₁ X₂ L₁ L₂ hP₁ hP₂ hDisjInt
    have hSub₁ : ∀ H ∈ L₁, polyCellSet H ⊆ X₁ := by
      intro H hH x hx; rw [hP₁.2.2]; exact ⟨H, hH, hx⟩
    have hSub₂ : ∀ H ∈ L₂, polyCellSet H ⊆ X₂ := by
      intro H hH x hx; rw [hP₂.2.2]; exact ⟨H, hH, hx⟩
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · exact hP₁.1 H h1
      · exact hP₂.1 H h2
    · intro i j hij
      have hi_len : i.val < L₁.length + L₂.length := by
        simpa only [List.length_append] using i.isLt
      have hj_len : j.val < L₁.length + L₂.length := by
        simpa only [List.length_append] using j.isLt
      by_cases hi : i.val < L₁.length <;> by_cases hj : j.val < L₁.length
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_left hj]
        refine hP₁.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ ?_
        intro h; exact hij (Fin.ext (Fin.mk.inj h))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
        exact hDisjInt.mono (interior_mono (hSub₁ _ (List.getElem_mem _)))
          (interior_mono (hSub₂ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
        exact hDisjInt.symm.mono (interior_mono (hSub₂ _ (List.getElem_mem _)))
          (interior_mono (hSub₁ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        have hi2 : i.val - L₁.length < L₂.length := by omega
        have hj2 : j.val - L₁.length < L₂.length := by omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hi),
          List.getElem_append_right (Nat.le_of_not_lt hj)]
        refine hP₂.2.1 ⟨i.val - L₁.length, hi2⟩ ⟨j.val - L₁.length, hj2⟩ ?_
        intro h
        have hval : i.val - L₁.length = j.val - L₁.length := Fin.mk.inj h
        exact hij (Fin.ext (by omega))
    · ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append, hP₁.2.2, hP₂.2.2]
      constructor
      · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
        · exact ⟨H, Or.inl hH, hx⟩
        · exact ⟨H, Or.inr hH, hx⟩
      · rintro ⟨H, hH | hH, hx⟩
        · exact Or.inl ⟨H, hH, hx⟩
        · exact Or.inr ⟨H, hH, hx⟩

  have hPastePA : ∀ {X₁ X₂ : Set R3} {F F₁ F₂ : R3 → R3},
      IsClosed X₁ →
      IsClosed X₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPiecewiseAffineMapOn X₁ F₁ →
      IsPiecewiseAffineMapOn X₂ F₂ →
      Set.EqOn F F₁ X₁ →
      Set.EqOn F F₂ X₂ →
      IsPiecewiseAffineMapOn (X₁ ∪ X₂) F := by
    intro X₁ X₂ F F₁ F₂ hCl₁ hCl₂ hDisj hPA₁ hPA₂ hEq₁ hEq₂
    have hCont : ContinuousOn F (X₁ ∪ X₂) :=
      (hPA₁.1.congr hEq₁).union_of_isClosed (hPA₂.1.congr hEq₂) hCl₁ hCl₂
    obtain ⟨L₁, hP₁, hA₁⟩ := hPA₁.2
    obtain ⟨L₂, hP₂, hA₂⟩ := hPA₂.2
    refine ⟨hCont, L₁ ++ L₂, hAppendPart hP₁ hP₂ hDisj, ?_⟩
    intro H hH
    rcases List.mem_append.mp hH with h1 | h2
    · obtain ⟨A, hA⟩ := hA₁ H h1
      refine ⟨A, (hEq₁.mono ?_).trans hA⟩
      intro x hx; rw [hP₁.2.2]; exact ⟨H, h1, hx⟩
    · obtain ⟨A, hA⟩ := hA₂ H h2
      refine ⟨A, (hEq₂.mono ?_).trans hA⟩
      intro x hx; rw [hP₂.2.2]; exact ⟨H, h2, hx⟩

  have hCompactPrism : ∀ {S : Set (ℝ × ℝ)}, IsCompact S → IsCompact (ccmPrism3D S) := by
    intro S hS
    let mkP : (ℝ × ℝ) × ℝ → R3 := fun r => BraidClosure.mkR3 r.1.1 r.1.2 r.2
    have hCont_mkP : Continuous mkP := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [mkP, BraidClosure.mkR3]
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd.comp continuous_fst
      · exact continuous_snd
    have hEq : ccmPrism3D S = mkP '' (S ×ˢ Set.Icc (0 : ℝ) 1) := by
      ext x
      constructor
      · rintro ⟨hxS, hxZ⟩
        exact ⟨((x 0, x 1), x 2), ⟨hxS, hxZ⟩, hMk_eta x⟩
      · rintro ⟨⟨q, z⟩, ⟨hq, hz⟩, rfl⟩
        exact ⟨hq, hz⟩
    rw [hEq]
    exact (hS.prod isCompact_Icc).image hCont_mkP

  
  have hSingleChart : ∀ (P : List (ℝ × ℝ))
      (tris₀ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      IsSimplePoly2D P →
      PolyTriangulationData P 1 tris₀ →
      let convC : Set (ℝ × ℝ) := convexHull ℝ {p | p ∈ parabolaPoly P.length}
      ∃ (Φ Φ_inv : ℝ × ℝ → ℝ × ℝ)
        (tris' uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        ParabolaHomeoData P tris' uTris Φ ∧
        IsCompact (ccmPrism3D convC) ∧
        IsCompact (ccmPrism3D (filledPoly2D P)) ∧
        IsPLHomeoOn (ccmPrism3D convC) (ccmPrism3D (filledPoly2D P))
          (liftStrip2D Φ) (liftStrip2D Φ_inv) ∧
        Set.MapsTo Φ convC (filledPoly2D P) ∧
        Set.MapsTo Φ_inv (filledPoly2D P) convC ∧
        (∀ u ∈ convC, Φ_inv (Φ u) = u) ∧
        (∀ q ∈ filledPoly2D P, Φ (Φ_inv q) = q) := by
    intro P tris₀ hSimp hPT₀
    dsimp only
    obtain ⟨ε', tris', hPT', hPH'⟩ := hMeisters P hSimp
    have hP_pos : 0 < P.length := Nat.lt_of_lt_of_le (by decide : 0 < 3) hSimp.1
    have hp0_edge : P[0]'hP_pos ∈ polyEdgeSet2D P :=
      Set.mem_iUnion.mpr ⟨⟨0, hP_pos⟩, left_mem_segment ℝ _ _⟩
    have hp0_D0 : P[0]'hP_pos ∈ ⋃ t ∈ tris₀, triHull2D t := hPT₀.2.2.2.1 hp0_edge
    rcases Set.mem_iUnion₂.mp hp0_D0 with ⟨t₀, ht₀_mem, _⟩
    have ht₀_det : 0 < det2D (t₀.2.1 - t₀.1) (t₀.2.2 - t₀.1) := by
      have h := (hPT₀.2.1 t₀ ht₀_mem).2.2.2
      norm_num at h
      exact h
    obtain ⟨hCtr_t0, hOpen_t0, _, _, _, _⟩ := hTriPrismProps t₀ ht₀_det
    let q_ctr := (1 / 3 : ℝ) • t₀.1 + (1 / 3 : ℝ) • t₀.2.1 + (1 / 3 : ℝ) • t₀.2.2
    obtain ⟨r₀, hr₀, hBall_t0⟩ := Metric.isOpen_iff.mp hOpen_t0 q_ctr hCtr_t0
    obtain ⟨z₀, hz0_1, hz0_2, hz0_not_edge⟩ := hAvoidEdges P q_ctr r₀ hr₀
    have hz0_ball : z₀ ∈ Metric.ball q_ctr r₀ := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (by linarith) (by linarith)
    have hz0_D0 : z₀ ∈ ⋃ t ∈ tris₀, triHull2D t :=
      Set.mem_iUnion₂.mpr ⟨t₀, ht₀_mem, (hBall_t0 hz0_ball).1⟩
    have hw_z0 : wRay P z₀ = 1 := ((hPT₀.2.2.2.2.1 z₀ hz0_not_edge).1).mp hz0_D0
    have hε'_cases := (hPT'.2.2.2.2.1 z₀ hz0_not_edge).2
    have hε'_one : ε' = 1 := by omega
    subst hε'_one
    obtain ⟨uTris, Φ, hParab⟩ := hPH' rfl
    let convC : Set (ℝ × ℝ) := convexHull ℝ {p | p ∈ parabolaPoly P.length}
    let D' : Set (ℝ × ℝ) := ⋃ t ∈ tris', triHull2D t
    have hD'_eq : D' = filledPoly2D P := by
      ext x
      simp only [filledPoly2D, Set.mem_ofPred_eq]
      by_cases hx : x ∈ polyEdgeSet2D P
      · exact ⟨fun _ => Or.inl hx, fun _ => hPT'.2.2.2.1 hx⟩
      · have hiff := (hPT'.2.2.2.2.1 x hx).1
        exact ⟨fun hD => Or.inr (hiff.mp hD),
          fun hF => hiff.mpr (hF.resolve_left hx)⟩
    have hAffPullInt : ∀ (k : Fin uTris.length),
        let hk' : k.val < tris'.length := hParab.1 ▸ k.isLt
        Φ '' triInt2D (uTris[k.val]'k.isLt) = triInt2D (tris'[k.val]'hk') := by
      intro k
      let hk' : k.val < tris'.length := hParab.1 ▸ k.isLt
      let u_k := uTris[k.val]'k.isLt
      let t_k := tris'[k.val]'hk'
      obtain ⟨hImg_hull, m00, m01, m10, m11, b0, b1, hDet_k, hAff_k⟩ :=
        hParab.2.2.2.2.2.2.1 ⟨k.val, hk'⟩ k.isLt
      let d_k : ℝ := m00 * m11 - m01 * m10
      have hd_ne : d_k ≠ 0 := ne_of_gt hDet_k
      let e_k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := {
        toFun := fun p => (m00 * p.1 + m01 * p.2 + b0, m10 * p.1 + m11 * p.2 + b1)
        invFun := fun q =>
          ((m11 * (q.1 - b0) - m01 * (q.2 - b1)) / d_k,
           (-m10 * (q.1 - b0) + m00 * (q.2 - b1)) / d_k)
        left_inv := fun p => by
          apply Prod.ext <;> dsimp only
          · rw [div_eq_iff hd_ne]; dsimp only [d_k]; ring
          · rw [div_eq_iff hd_ne]; dsimp only [d_k]; ring
        right_inv := fun q => by
          apply Prod.ext <;> dsimp only
          · apply mul_right_cancel₀ hd_ne
            calc (m00 * ((m11 * (q.1 - b0) - m01 * (q.2 - b1)) / d_k) +
                    m01 * ((-m10 * (q.1 - b0) + m00 * (q.2 - b1)) / d_k) + b0) * d_k
                = m00 * ((m11 * (q.1 - b0) - m01 * (q.2 - b1)) / d_k * d_k) +
                    m01 * ((-m10 * (q.1 - b0) + m00 * (q.2 - b1)) / d_k * d_k) + b0 * d_k := by
                    ring
              _ = m00 * (m11 * (q.1 - b0) - m01 * (q.2 - b1)) +
                    m01 * (-m10 * (q.1 - b0) + m00 * (q.2 - b1)) + b0 * d_k := by
                    rw [div_mul_cancel₀ _ hd_ne, div_mul_cancel₀ _ hd_ne]
              _ = q.1 * d_k := by dsimp only [d_k]; ring
          · apply mul_right_cancel₀ hd_ne
            calc (m10 * ((m11 * (q.1 - b0) - m01 * (q.2 - b1)) / d_k) +
                    m11 * ((-m10 * (q.1 - b0) + m00 * (q.2 - b1)) / d_k) + b1) * d_k
                = m10 * ((m11 * (q.1 - b0) - m01 * (q.2 - b1)) / d_k * d_k) +
                    m11 * ((-m10 * (q.1 - b0) + m00 * (q.2 - b1)) / d_k * d_k) + b1 * d_k := by
                    ring
              _ = m10 * (m11 * (q.1 - b0) - m01 * (q.2 - b1)) +
                    m11 * (-m10 * (q.1 - b0) + m00 * (q.2 - b1)) + b1 * d_k := by
                    rw [div_mul_cancel₀ _ hd_ne, div_mul_cancel₀ _ hd_ne]
              _ = q.2 * d_k := by dsimp only [d_k]; ring
        continuous_toFun :=
          (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).add
            continuous_const).prodMk
          (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).add
            continuous_const)
        continuous_invFun :=
          ((((continuous_const.mul (continuous_fst.sub continuous_const)).sub
            (continuous_const.mul (continuous_snd.sub continuous_const))).div_const _).prodMk
          (((continuous_const.mul (continuous_fst.sub continuous_const)).add
            (continuous_const.mul (continuous_snd.sub continuous_const))).div_const _))
      }
      have hu_det : 0 < det2D (u_k.2.1 - u_k.1) (u_k.2.2 - u_k.1) :=
        hParab.2.2.2.1 u_k (List.getElem_mem k.isLt)
      have ht_det : 0 < det2D (t_k.2.1 - t_k.1) (t_k.2.2 - t_k.1) :=
        (hParab.2.2.1 t_k (List.getElem_mem hk')).2.2.2
      have hu_int := (hTriPrismProps u_k hu_det).2.2.2.2.2
      have ht_int := (hTriPrismProps t_k ht_det).2.2.2.2.2
      have hEq_hull : (⇑e_k) '' triHull2D u_k = triHull2D t_k := by
        rw [← hImg_hull]
        exact Set.image_congr (fun p hp => (hAff_k p hp).symm)
      have hEq_int : Φ '' triInt2D u_k = (⇑e_k) '' triInt2D u_k :=
        Set.image_congr (fun p hp => hAff_k p hp.1)
      rw [hEq_int, ← hu_int, e_k.image_interior, hEq_hull, ht_int]
    have hDisj_uTris : ∀ i j : Fin uTris.length, i ≠ j →
        Disjoint (triInt2D (uTris[i.val]'i.isLt)) (triInt2D (uTris[j.val]'j.isLt)) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro q hqi hqj
      have hi' : i.val < tris'.length := hParab.1 ▸ i.isLt
      have hj' : j.val < tris'.length := hParab.1 ▸ j.isLt
      have hΦi : Φ q ∈ triInt2D (tris'[i.val]'hi') := by
        rw [← hAffPullInt i]; exact Set.mem_image_of_mem Φ hqi
      have hΦj : Φ q ∈ triInt2D (tris'[j.val]'hj') := by
        rw [← hAffPullInt j]; exact Set.mem_image_of_mem Φ hqj
      have hPair := List.pairwise_iff_getElem.mp hPT'.2.2.1
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact Set.disjoint_left.mp (hPair i.val j.val hi' hj' hlt) hΦi hΦj
      · exact Set.disjoint_left.mp (hPair j.val i.val hj' hi' hgt) hΦj hΦi
    have hPart_C : IsPolyCellPartition (ccmPrism3D convC) (uTris.map ccmTriPrismCell3) := by
      refine ⟨?_, ?_, ?_⟩
      · intro H hH
        rcases List.mem_map.mp hH with ⟨u, hu, rfl⟩
        exact (hTriPrismProps u (hParab.2.2.2.1 u hu)).2.2.2.2.1
      · intro i j hij
        have hi_u : i.val < uTris.length := by simpa [List.length_map] using i.isLt
        have hj_u : j.val < uTris.length := by simpa [List.length_map] using j.isLt
        change Disjoint (interior (polyCellSet ((uTris.map ccmTriPrismCell3)[i.val]'i.isLt)))
          (interior (polyCellSet ((uTris.map ccmTriPrismCell3)[j.val]'j.isLt)))
        rw [List.getElem_map, List.getElem_map,
          (hTriPrismProps (uTris[i.val]'hi_u) (hParab.2.2.2.1 _ (List.getElem_mem hi_u))).2.2.2.1,
          (hTriPrismProps (uTris[j.val]'hj_u) (hParab.2.2.2.1 _ (List.getElem_mem hj_u))).2.2.2.1,
          Set.disjoint_left]
        intro x hxi hxj
        have hij_u : (⟨i.val, hi_u⟩ : Fin uTris.length) ≠ ⟨j.val, hj_u⟩ := by
          intro h; exact hij (Fin.ext (Fin.mk.inj h))
        exact Set.disjoint_left.mp (hDisj_uTris ⟨i.val, hi_u⟩ ⟨j.val, hj_u⟩ hij_u) hxi.1 hxj.1
      · ext x
        simp only [Set.mem_ofPred_eq, List.mem_map]
        constructor
        · intro hx
          have hx_union : (x 0, x 1) ∈ ⋃ u ∈ uTris, triHull2D u := by
            rw [hParab.2.1]; exact hx.1
          rcases Set.mem_iUnion₂.mp hx_union with ⟨u, hu, hxu⟩
          refine ⟨ccmTriPrismCell3 u, ⟨u, hu, rfl⟩, ?_⟩
          rw [(hTriPrismProps u (hParab.2.2.2.1 u hu)).2.2.1]
          exact ⟨hxu, hx.2⟩
        · rintro ⟨_, ⟨u, hu, rfl⟩, hx_cell⟩
          rw [(hTriPrismProps u (hParab.2.2.2.1 u hu)).2.2.1] at hx_cell
          refine ⟨?_, hx_cell.2⟩
          dsimp only [convC]
          rw [← hParab.2.1]
          exact Set.mem_iUnion₂.mpr ⟨u, hu, hx_cell.1⟩
    have hPA_Φ : IsPiecewiseAffineMapOn (ccmPrism3D convC) (liftStrip2D Φ) := by
      refine hPAOfCells hPart_C ?_
      intro H hH
      rcases List.mem_map.mp hH with ⟨u, hu, rfl⟩
      rcases List.mem_iff_getElem.mp hu with ⟨k, hk_u, rfl⟩
      have hk_t : k < tris'.length := hParab.1 ▸ hk_u
      obtain ⟨_, m00, m01, m10, m11, b0, b1, _, hAff_k⟩ :=
        hParab.2.2.2.2.2.2.1 ⟨k, hk_t⟩ hk_u
      let L₃ : R3 →ₗ[ℝ] R3 := {
        toFun := fun x => BraidClosure.mkR3 (m00 * x 0 + m01 * x 1) (m10 * x 0 + m11 * x 1) (x 2)
        map_add' := fun x y => by
          apply hR3_ext
          · change m00 * (x 0 + y 0) + m01 * (x 1 + y 1) =
              (m00 * x 0 + m01 * x 1) + (m00 * y 0 + m01 * y 1); ring
          · change m10 * (x 0 + y 0) + m11 * (x 1 + y 1) =
              (m10 * x 0 + m11 * x 1) + (m10 * y 0 + m11 * y 1); ring
          · rfl
        map_smul' := fun r x => by
          apply hR3_ext
          · change m00 * (r * x 0) + m01 * (r * x 1) = r * (m00 * x 0 + m01 * x 1); ring
          · change m10 * (r * x 0) + m11 * (r * x 1) = r * (m10 * x 0 + m11 * x 1); ring
          · rfl
      }
      let A₃ : R3 →ᵃ[ℝ] R3 := L₃.toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 b0 b1 0)
      refine ⟨A₃, ?_⟩
      intro x hx
      rw [(hTriPrismProps (uTris[k]'hk_u) (hParab.2.2.2.1 _ (List.getElem_mem hk_u))).2.2.1] at hx
      have hΦx := hAff_k (x 0, x 1) hx.1
      unfold liftStrip2D
      rw [hΦx]
      apply hR3_ext
      · change m00 * x 0 + m01 * x 1 + b0 = (m00 * x 0 + m01 * x 1) + b0; ring
      · change m10 * x 0 + m11 * x 1 + b1 = (m10 * x 0 + m11 * x 1) + b1; ring
      · change x 2 = x 2 + 0; ring
    have hBij_Φ : Set.BijOn Φ convC (filledPoly2D P) := hD'_eq ▸ hParab.2.2.2.2.1
    have hInj_liftΦ : Set.InjOn (liftStrip2D Φ) (ccmPrism3D convC) := by
      intro x₁ hx₁ x₂ hx₂ hEq
      have h0 : (Φ (x₁ 0, x₁ 1)).1 = (Φ (x₂ 0, x₂ 1)).1 := congrArg (fun v : R3 => v 0) hEq
      have h1 : (Φ (x₁ 0, x₁ 1)).2 = (Φ (x₂ 0, x₂ 1)).2 := congrArg (fun v : R3 => v 1) hEq
      have h2 : (liftStrip2D Φ x₁) 2 = (liftStrip2D Φ x₂) 2 := congrArg (fun v : R3 => v 2) hEq
      have hΦ_eq : Φ (x₁ 0, x₁ 1) = Φ (x₂ 0, x₂ 1) := Prod.ext h0 h1
      have hxy := hBij_Φ.injOn hx₁.1 hx₂.1 hΦ_eq
      exact hR3_ext (congrArg Prod.fst hxy) (congrArg Prod.snd hxy) h2
    have hImg_liftΦ : (liftStrip2D Φ) '' ccmPrism3D convC = ccmPrism3D (filledPoly2D P) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hBij_Φ.mapsTo hx.1, hx.2⟩
      · rintro ⟨hy_F, hy_z⟩
        obtain ⟨u, hu_C, hu_eq⟩ := hBij_Φ.surjOn hy_F
        refine ⟨BraidClosure.mkR3 u.1 u.2 (y 2), ⟨hu_C, hy_z⟩, ?_⟩
        unfold liftStrip2D
        change BraidClosure.mkR3 (Φ (u.1, u.2)).1 (Φ (u.1, u.2)).2 (y 2) = y
        rw [Prod.mk.eta, hu_eq]
        exact hMk_eta y
    have hComp_convC : IsCompact convC :=
      Set.Finite.isCompact_convexHull ℝ (List.finite_toSet (parabolaPoly P.length))
    have hComp_filled : IsCompact (filledPoly2D P) := by
      rw [← hD'_eq]
      dsimp only [D']
      have hListComp : ∀ L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
          IsCompact (⋃ t ∈ L, triHull2D t) := by
        intro L
        induction L with
        | nil => simp
        | cons t rest ih =>
          have hEqU : (⋃ x ∈ t :: rest, triHull2D x) = triHull2D t ∪ ⋃ x ∈ rest, triHull2D x := by
            ext p; simp [List.mem_cons]
          rw [hEqU]
          have hFin_t : ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)).Finite :=
            ((Set.finite_singleton t.2.2).insert t.2.1).insert t.1
          exact (Set.Finite.isCompact_convexHull ℝ hFin_t).union ih
      exact hListComp tris'
    have hComp_prismC : IsCompact (ccmPrism3D convC) := hCompactPrism hComp_convC
    have hComp_prismP : IsCompact (ccmPrism3D (filledPoly2D P)) := hCompactPrism hComp_filled
    obtain ⟨F_inv, hPL_F⟩ :=
      (hPAOpen.1 (ccmPrism3D convC) (liftStrip2D Φ) hComp_prismC hPA_Φ hInj_liftΦ).2
    rw [hImg_liftΦ] at hPL_F
    let Φ_inv : ℝ × ℝ → ℝ × ℝ := fun q =>
      let w := F_inv (BraidClosure.mkR3 q.1 q.2 0)
      (w 0, w 1)
    have hLeft_2D : ∀ u ∈ convC, Φ_inv (Φ u) = u := by
      intro u hu
      let x₀ : R3 := BraidClosure.mkR3 u.1 u.2 0
      have hx₀ : x₀ ∈ ccmPrism3D convC := by
        change (u.1, u.2) ∈ convC ∧ (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1
        exact ⟨hu, by norm_num, by norm_num⟩
      have hLift_x₀ : liftStrip2D Φ x₀ = BraidClosure.mkR3 (Φ u).1 (Φ u).2 0 := rfl
      have hInv_x₀ : F_inv (BraidClosure.mkR3 (Φ u).1 (Φ u).2 0) = x₀ := by
        rw [← hLift_x₀]
        exact hPL_F.2.2.2.2.1 x₀ hx₀
      dsimp only [Φ_inv]
      rw [hInv_x₀]
      rfl
    have hMaps_inv_2D : Set.MapsTo Φ_inv (filledPoly2D P) convC := by
      intro q hq
      let y₀ : R3 := BraidClosure.mkR3 q.1 q.2 0
      have hy₀ : y₀ ∈ ccmPrism3D (filledPoly2D P) := by
        change (q.1, q.2) ∈ filledPoly2D P ∧ (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1
        exact ⟨hq, by norm_num, by norm_num⟩
      exact (hPL_F.2.2.2.1 hy₀).1
    have hRight_2D : ∀ q ∈ filledPoly2D P, Φ (Φ_inv q) = q := by
      intro q hq
      let y₀ : R3 := BraidClosure.mkR3 q.1 q.2 0
      have hy₀ : y₀ ∈ ccmPrism3D (filledPoly2D P) := by
        change (q.1, q.2) ∈ filledPoly2D P ∧ (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1
        exact ⟨hq, by norm_num, by norm_num⟩
      have hFwd := hPL_F.2.2.2.2.2 y₀ hy₀
      have h0 : (Φ (Φ_inv q)).1 = q.1 := congrArg (fun v : R3 => v 0) hFwd
      have h1 : (Φ (Φ_inv q)).2 = q.2 := congrArg (fun v : R3 => v 1) hFwd
      exact Prod.ext h0 h1
    have hEq_lift_inv : Set.EqOn (liftStrip2D Φ_inv) F_inv (ccmPrism3D (filledPoly2D P)) := by
      intro y hy
      let u := Φ_inv (y 0, y 1)
      have hu_C : u ∈ convC := hMaps_inv_2D hy.1
      have hΦu : Φ u = (y 0, y 1) := hRight_2D (y 0, y 1) hy.1
      let x : R3 := BraidClosure.mkR3 u.1 u.2 (y 2)
      have hx : x ∈ ccmPrism3D convC := ⟨hu_C, hy.2⟩
      have hLift_x : liftStrip2D Φ x = y := by
        unfold liftStrip2D
        change BraidClosure.mkR3 (Φ (u.1, u.2)).1 (Φ (u.1, u.2)).2 (y 2) = y
        rw [Prod.mk.eta, hΦu]
        exact hMk_eta y
      have hFinv_y : F_inv y = x := by
        rw [← hLift_x]
        exact hPL_F.2.2.2.2.1 x hx
      rw [hFinv_y]
      rfl
    have hPL_slice : IsPLHomeoOn (ccmPrism3D convC) (ccmPrism3D (filledPoly2D P))
        (liftStrip2D Φ) (liftStrip2D Φ_inv) :=
      ⟨hPL_F.1,
       hPACongr hPL_F.2.1 hEq_lift_inv,
       hPL_F.2.2.1,
       fun y hy => ⟨hMaps_inv_2D hy.1, hy.2⟩,
       fun x hx => by
         rw [hEq_lift_inv (hPL_F.2.2.1 hx)]
         exact hPL_F.2.2.2.2.1 x hx,
       fun y hy => by
         rw [hEq_lift_inv hy]
         exact hPL_F.2.2.2.2.2 y hy⟩
    exact ⟨Φ, Φ_inv, tris', uTris, hParab, hComp_prismC, hComp_prismP, hPL_slice,
      hBij_Φ.mapsTo, hMaps_inv_2D, hLeft_2D, hRight_2D⟩

  refine ⟨?_, ?_⟩
  · 
    intro P₁ P₂ tris₁ tris₂ hLen hSimp₁ hSimp₂ hPT₁ hPT₂
    obtain ⟨Φ₁, Φ₁_inv, tris'₁, uTris₁, hParab₁, hComp_C, hComp_P₁, hPL₁,
        hMaps_Φ₁, hMaps_Φ₁_inv, hLeft_Φ₁, hRight_Φ₁⟩ :=
      hSingleChart P₁ tris₁ hSimp₁ hPT₁
    obtain ⟨Φ₂, Φ₂_inv, tris'₂, uTris₂, hParab₂, _, hComp_P₂, hPL₂,
        hMaps_Φ₂, hMaps_Φ₂_inv, hLeft_Φ₂, hRight_Φ₂⟩ :=
      hSingleChart P₂ tris₂ hSimp₂ hPT₂
    rw [← hLen] at hPL₂ hMaps_Φ₂ hMaps_Φ₂_inv hLeft_Φ₂
    let convC : Set (ℝ × ℝ) := convexHull ℝ {p | p ∈ parabolaPoly P₁.length}
    let φ : ℝ × ℝ → ℝ × ℝ := fun q => Φ₂ (Φ₁_inv q)
    let φ_inv : ℝ × ℝ → ℝ × ℝ := fun q => Φ₁ (Φ₂_inv q)
    have hLiftComp₁ : (fun x : R3 => liftStrip2D Φ₂ (liftStrip2D Φ₁_inv x)) = liftStrip2D φ := by
      funext x; rfl
    have hLiftComp₂ : (fun x : R3 => liftStrip2D Φ₁ (liftStrip2D Φ₂_inv x)) = liftStrip2D φ_inv := by
      funext x; rfl
    have hPA_φ : IsPiecewiseAffineMapOn (ccmPrism3D (filledPoly2D P₁)) (liftStrip2D φ) := by
      rw [← hLiftComp₁]
      exact hPAOpen.2.1 (ccmPrism3D (filledPoly2D P₁)) (ccmPrism3D convC)
        (liftStrip2D Φ₁_inv) (liftStrip2D Φ₂)
        hComp_P₁ hComp_C hPL₁.2.2.2.1 hPL₁.2.1 hPL₂.1
    have hPA_φ_inv : IsPiecewiseAffineMapOn (ccmPrism3D (filledPoly2D P₂)) (liftStrip2D φ_inv) := by
      rw [← hLiftComp₂]
      exact hPAOpen.2.1 (ccmPrism3D (filledPoly2D P₂)) (ccmPrism3D convC)
        (liftStrip2D Φ₂_inv) (liftStrip2D Φ₁)
        hComp_P₂ hComp_C hPL₂.2.2.2.1 hPL₂.2.1 hPL₁.1
    have hMaps_φ_2D : Set.MapsTo φ (filledPoly2D P₁) (filledPoly2D P₂) :=
      fun q hq => hMaps_Φ₂ (hMaps_Φ₁_inv hq)
    have hMaps_φ_inv_2D : Set.MapsTo φ_inv (filledPoly2D P₂) (filledPoly2D P₁) :=
      fun q hq => hMaps_Φ₁ (hMaps_Φ₂_inv hq)
    have hLeft_φ_2D : ∀ q ∈ filledPoly2D P₁, φ_inv (φ q) = q := by
      intro q hq
      dsimp only [φ, φ_inv]
      rw [hLeft_Φ₂ _ (hMaps_Φ₁_inv hq), hRight_Φ₁ q hq]
    have hRight_φ_2D : ∀ q ∈ filledPoly2D P₂, φ (φ_inv q) = q := by
      intro q hq
      dsimp only [φ, φ_inv]
      rw [hLeft_Φ₁ _ (hMaps_Φ₂_inv hq), hRight_Φ₂ q hq]
    have hPL_pair : IsPLHomeoOn (ccmPrism3D (filledPoly2D P₁)) (ccmPrism3D (filledPoly2D P₂))
        (liftStrip2D φ) (liftStrip2D φ_inv) := by
      refine ⟨hPA_φ, hPA_φ_inv,
        fun x hx => ⟨hMaps_φ_2D hx.1, hx.2⟩,
        fun y hy => ⟨hMaps_φ_inv_2D hy.1, hy.2⟩,
        ?_, ?_⟩
      · intro x hx
        unfold liftStrip2D
        change BraidClosure.mkR3 (φ_inv (φ (x 0, x 1))).1 (φ_inv (φ (x 0, x 1))).2 (x 2) = x
        rw [hLeft_φ_2D (x 0, x 1) hx.1]
        exact hMk_eta x
      · intro y hy
        unfold liftStrip2D
        change BraidClosure.mkR3 (φ (φ_inv (y 0, y 1))).1 (φ (φ_inv (y 0, y 1))).2 (y 2) = y
        rw [hRight_φ_2D (y 0, y 1) hy.1]
        exact hMk_eta y
    refine ⟨φ, φ_inv, hPL_pair, hMaps_φ_2D, hMaps_φ_inv_2D, hLeft_φ_2D, hRight_φ_2D, ?_⟩
    intro i hi₂ hj₂ α hα
    dsimp only
    let M := P₁.length
    let j := (i.val + 1) % M
    have hj_M : j < M := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
    let c₀ : ℝ × ℝ := ((i.val : ℝ), (i.val : ℝ) ^ 2)
    let c₁ : ℝ × ℝ := ((j : ℝ), (j : ℝ) ^ 2)
    let u_α : ℝ × ℝ := (1 - α) • c₀ + α • c₁
    have hc₀_mem : c₀ ∈ {p | p ∈ parabolaPoly M} := by
      have h : (parabolaPoly M)[i.val]'(by simp [parabolaPoly, M, i.isLt]) = c₀ := by
        simp [parabolaPoly, c₀]
      rw [← h]
      exact List.getElem_mem _
    have hc₁_mem : c₁ ∈ {p | p ∈ parabolaPoly M} := by
      have h : (parabolaPoly M)[j]'(by simp [parabolaPoly, M, hj_M]) = c₁ := by
        simp [parabolaPoly, c₁]
      rw [← h]
      exact List.getElem_mem _
    have hu_α_C : u_α ∈ convC :=
      (convex_convexHull ℝ {p | p ∈ parabolaPoly M})
        (subset_convexHull ℝ {p | p ∈ parabolaPoly M} hc₀_mem)
        (subset_convexHull ℝ {p | p ∈ parabolaPoly M} hc₁_mem)
        (by linarith [hα.2]) hα.1 (by ring)
    have hΦ₁_eval :
        Φ₁ u_α = (1 - α) • (P₁[i.val]'i.isLt) + α • (P₁[j]'hj_M) :=
      hParab₁.2.2.2.2.2.2.2 i α hα
    have hGetCongr : ∀ (L : List (ℝ × ℝ)) {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
        a = b → L[a]'ha = L[b]'hb := by
      rintro L a _ ha _ rfl; rfl
    have hj_eq : (i.val + 1) % P₂.length = j :=
      congrArg (fun n => (i.val + 1) % n) hLen.symm
    have hΦ₂_eval :
        Φ₂ u_α = (1 - α) • (P₂[i.val]'hi₂) + α • (P₂[j]'hj₂) := by
      have h := hParab₂.2.2.2.2.2.2.2 ⟨i.val, hi₂⟩ α hα
      dsimp only at h
      have hc1_eq : (((i.val + 1) % P₂.length : ℕ) : ℝ) = (j : ℝ) := by exact_mod_cast hj_eq
      have hpt_eq :
          ((((i.val + 1) % P₂.length : ℕ) : ℝ),
           (((i.val + 1) % P₂.length : ℕ) : ℝ) ^ 2) = c₁ := by
        dsimp only [c₁]; rw [hc1_eq]
      rw [hpt_eq, hGetCongr P₂ _ hj₂ hj_eq] at h
      exact h
    constructor
    · dsimp only [φ]
      rw [← hΦ₁_eval, hLeft_Φ₁ u_α hu_α_C, hΦ₂_eval]
    · dsimp only [φ_inv]
      rw [← hΦ₂_eval, hLeft_Φ₂ u_α hu_α_C, hΦ₁_eval]

  · 
    have hEmptyPrismInt : ∀ (P : List (ℝ × ℝ)) (x : R3),
        x ∉ interior (ccmPrism3D (polyEdgeSet2D P)) := by
      intro P x hx
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      have hx_mem : x ∈ ccmPrism3D (polyEdgeSet2D P) := interior_subset hx
      obtain ⟨z, hz1, hz2, hz_not⟩ := hAvoidEdges P (x 0, x 1) ε hε
      let y : R3 := BraidClosure.mkR3 z.1 z.2 (x 2)
      have hy_ball : y ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsq1 : |z.1 - x 0| ^ 2 < (ε / 2) ^ 2 := by
          nlinarith [abs_nonneg (z.1 - x 0)]
        have hsq2 : |z.2 - x 1| ^ 2 < (ε / 2) ^ 2 := by
          nlinarith [abs_nonneg (z.2 - x 1)]
        have hnorm_sq : ‖y - x‖ ^ 2 = ∑ i : Fin 3, ‖(y - x).ofLp i‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (y - x)
        rw [Fin.sum_univ_three] at hnorm_sq
        have h0' : ‖(y - x).ofLp 0‖ ^ 2 = |z.1 - x 0| ^ 2 := by
          simp [Real.norm_eq_abs]; rfl
        have h1' : ‖(y - x).ofLp 1‖ ^ 2 = |z.2 - x 1| ^ 2 := by
          simp [Real.norm_eq_abs]; rfl
        have h2' : ‖(y - x).ofLp 2‖ ^ 2 = 0 := by
          have hz_sub : (y - x).ofLp 2 = x 2 - x 2 := rfl
          rw [hz_sub, sub_self, norm_zero, zero_pow (by decide)]
        rw [h0', h1', h2'] at hnorm_sq
        nlinarith [norm_nonneg (y - x)]
      exact hz_not (interior_subset (hBall hy_ball)).1
    have hDisjSeam : ∀ (D₁ D₂ : Set (ℝ × ℝ)) (P : List (ℝ × ℝ)),
        D₁ ∩ D₂ ⊆ polyEdgeSet2D P →
        Disjoint (interior (ccmPrism3D D₁)) (interior (ccmPrism3D D₂)) := by
      intro D₁ D₂ P hSub
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have hx_inter : x ∈ interior (ccmPrism3D D₁ ∩ ccmPrism3D D₂) := by
        rw [interior_inter]; exact ⟨hx₁, hx₂⟩
      have hSub_prism : ccmPrism3D D₁ ∩ ccmPrism3D D₂ ⊆ ccmPrism3D (polyEdgeSet2D P) :=
        fun p hp => ⟨hSub ⟨hp.1.1, hp.2.1⟩, hp.1.2⟩
      exact hEmptyPrismInt P x (interior_mono hSub_prism hx_inter)
    have hClosedPrism : ∀ {D : Set (ℝ × ℝ)}, IsClosed D → IsClosed (ccmPrism3D D) := by
      intro D hD
      have hEq : ccmPrism3D D =
          (fun p : R3 => (p 0, p 1)) ⁻¹' D ∩ (fun p : R3 => p 2) ⁻¹' Set.Icc (0 : ℝ) 1 := rfl
      rw [hEq]
      exact (hD.preimage ((hCont_coord 0).prodMk (hCont_coord 1))).inter
        (isClosed_Icc.preimage (hCont_coord 2))
    have hLiftEqOn : ∀ {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ × ℝ},
        Set.EqOn f g D → Set.EqOn (liftStrip2D f) (liftStrip2D g) (ccmPrism3D D) := by
      intro D f g hEq p hp
      unfold liftStrip2D
      rw [hEq hp.1]
    intro P_dom P_tgt D_dom D_dom_col D_tgt D_tgt_col D_out
      ψ_in ψ_in_inv ψ_col ψ_col_inv ψ ψ_inv
      _ _ hCl_dom hCl_dom_col hCl_tgt hCl_tgt_col
      hUnion_dom hUnion_tgt hInter_dom hInter_tgt
      hPL_in hPL_col hEq_dom hEq_dom_col hEq_tgt hEq_tgt_col
    have hPrismUnion_dom : ccmPrism3D D_dom ∪ ccmPrism3D D_dom_col = ccmPrism3D D_out := by
      ext p
      simp only [ccmPrism3D, Set.mem_union, Set.mem_ofPred_eq, ← hUnion_dom]
      exact (or_and_right).symm
    have hPrismUnion_tgt : ccmPrism3D D_tgt ∪ ccmPrism3D D_tgt_col = ccmPrism3D D_out := by
      ext p
      simp only [ccmPrism3D, Set.mem_union, Set.mem_ofPred_eq, ← hUnion_tgt]
      exact (or_and_right).symm
    have hLift_dom := hLiftEqOn hEq_dom
    have hLift_dom_col := hLiftEqOn hEq_dom_col
    have hLift_tgt := hLiftEqOn hEq_tgt
    have hLift_tgt_col := hLiftEqOn hEq_tgt_col
    have hPA_ψ : IsPiecewiseAffineMapOn (ccmPrism3D D_out) (liftStrip2D ψ) := by
      rw [← hPrismUnion_dom]
      exact hPastePA (hClosedPrism hCl_dom) (hClosedPrism hCl_dom_col)
        (hDisjSeam D_dom D_dom_col P_dom hInter_dom)
        hPL_in.1 hPL_col.1 hLift_dom hLift_dom_col
    have hPA_ψ_inv : IsPiecewiseAffineMapOn (ccmPrism3D D_out) (liftStrip2D ψ_inv) := by
      rw [← hPrismUnion_tgt]
      exact hPastePA (hClosedPrism hCl_tgt) (hClosedPrism hCl_tgt_col)
        (hDisjSeam D_tgt D_tgt_col P_tgt hInter_tgt)
        hPL_in.2.1 hPL_col.2.1 hLift_tgt hLift_tgt_col
    refine ⟨hPA_ψ, hPA_ψ_inv, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [← hPrismUnion_dom] at hx
      rw [← hPrismUnion_tgt]
      rcases hx with hx_d | hx_c
      · rw [hLift_dom hx_d]; exact Or.inl (hPL_in.2.2.1 hx_d)
      · rw [hLift_dom_col hx_c]; exact Or.inr (hPL_col.2.2.1 hx_c)
    · intro y hy
      rw [← hPrismUnion_tgt] at hy
      rw [← hPrismUnion_dom]
      rcases hy with hy_t | hy_c
      · rw [hLift_tgt hy_t]; exact Or.inl (hPL_in.2.2.2.1 hy_t)
      · rw [hLift_tgt_col hy_c]; exact Or.inr (hPL_col.2.2.2.1 hy_c)
    · intro x hx
      rw [← hPrismUnion_dom] at hx
      rcases hx with hx_d | hx_c
      · rw [hLift_dom hx_d, hLift_tgt (hPL_in.2.2.1 hx_d)]
        exact hPL_in.2.2.2.2.1 x hx_d
      · rw [hLift_dom_col hx_c, hLift_tgt_col (hPL_col.2.2.1 hx_c)]
        exact hPL_col.2.2.2.2.1 x hx_c
    · intro y hy
      rw [← hPrismUnion_tgt] at hy
      rcases hy with hy_t | hy_c
      · rw [hLift_tgt hy_t, hLift_dom (hPL_in.2.2.2.1 hy_t)]
        exact hPL_in.2.2.2.2.2 y hy_t
      · rw [hLift_tgt_col hy_c, hLift_dom_col (hPL_col.2.2.2.1 hy_c)]
        exact hPL_col.2.2.2.2.2 y hy_c


theorem clamped_cap_miter_polygon_push_homeo : PAOpenAndSubPartitionProp →
    WindingEngineSpec →
    MeistersParabolaProp →
    ∀ (c_star δ ε_clear : ℝ) (A : List (ℝ × ℝ)),
      0 < ε_clear →
      IsValidRightCapPushInput c_star δ A →
      ∃ (Q_outer : List (ℝ × ℝ)) (tris_out : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (ψ ψ_inv : ℝ × ℝ → ℝ × ℝ),
        IsSimplePoly2D Q_outer ∧
        PolyTriangulationData Q_outer 1 tris_out ∧
        (let D_outer : Set (ℝ × ℝ) := ⋃ t ∈ tris_out, triHull2D t
         let X_out : Set R3 := {p : R3 | (p 0, p 1) ∈ D_outer ∧ p 2 ∈ Set.Icc (0 : ℝ) 1}
         let P_dom := capChainDomIn c_star δ A
         let P_tgt := capChainTgtIn c_star δ A
         (∀ q ∈ Q_outer,
           c_star - 2 * δ ≤ q.1 ∧ q.1 < c_star + 1 - (5 / 2) * δ ∧ |q.2| < 3 / 16) ∧
         (∀ q ∈ polyEdgeSet2D Q_outer, ∃ p ∈ polyEdgeSet2D P_dom, ‖q - p‖ < ε_clear) ∧
         polyEdgeSet2D P_dom ⊆ D_outer ∧
         IsPLHomeoOn X_out X_out (liftStrip2D ψ) (liftStrip2D ψ_inv) ∧
         (∀ q ∈ polyEdgeSet2D Q_outer, ψ q = q) ∧
         P_dom.length = P_tgt.length ∧
         (∀ (i : ℕ) (hi_d : i + 1 < P_dom.length) (hi_t : i + 1 < P_tgt.length),
           ∀ α ∈ Set.Icc (0 : ℝ) 1,
             ψ ((1 - α) • (P_dom[i]'(Nat.lt_of_succ_lt hi_d)) + α • (P_dom[i + 1]'hi_d)) =
               (1 - α) • (P_tgt[i]'(Nat.lt_of_succ_lt hi_t)) + α • (P_tgt[i + 1]'hi_t))) :=
by
  classical
  intro hPAOpen hWind hMeisters c_star δ ε_clear A hε_clear hValid
  have hδ_pos : 0 < δ := hValid.1
  have hSimp_Pdom_raw : IsSimplePoly2D (capChainDomIn c_star δ A) := hValid.2.2.2.2.2.1

  obtain ⟨hB_len3, hPdom_lenB, hLen_eq, hSimp_B, hEdge_B, hChain_B,
    hSimp_Ptgt, hPtgt_sub_T, hEnds_S1, hB_int_x, hB_y, hPdom_int_x, hPtgt_int_x⟩ :=
    cap_base_and_tgt_trapezoid_simple c_star δ A hValid

  obtain ⟨ε, _, hArc_len, hOuter_ends, hArc_int_x, hSimp_Q, hSimp_Dcol, hSimp_Tcol,
    hQ_bnds, hQ_close, hDisj_dom, hDisj_tgt⟩ :=
    clamped_miter_outer_arc_and_collar_simple c_star δ ε_clear A hε_clear hValid
      hB_len3 hPdom_lenB hLen_eq hSimp_B hEdge_B hChain_B hSimp_Ptgt hPtgt_sub_T
      hEnds_S1 hB_int_x hB_y hPdom_int_x hPtgt_int_x

  set P_dom := capChainDomIn c_star δ A
  set P_tgt := capChainTgtIn c_star δ A
  set B := ccmBasePoly c_star δ A
  set outerArc := ccmMiterOuterArc c_star δ A ε
  set Q_outer := ccmOuterPoly c_star δ A ε
  set P_dom_col := outerArc ++ P_dom.reverse with hPdom_col_def
  set P_tgt_col := outerArc ++ P_tgt.reverse with hPtgt_col_def

  have hSimp_Pdom : IsSimplePoly2D P_dom := hSimp_Pdom_raw
  have hArc_len3 : 3 ≤ outerArc.length := by omega
  have hPdom_len3 : 3 ≤ P_dom.length := by omega
  have hPtgt_len3 : 3 ≤ P_tgt.length := by omega
  have hB0 : 0 < B.length := by omega
  have hBL : B.length - 1 < B.length := by omega
  have hD0 : 0 < P_dom.length := by omega
  have hDL : P_dom.length - 1 < P_dom.length := by omega
  have hT0 : 0 < P_tgt.length := by omega
  have hTL : P_tgt.length - 1 < P_tgt.length := by omega
  have hA0 : 0 < outerArc.length := by omega
  have hAL : outerArc.length - 1 < outerArc.length := by omega

  obtain ⟨_, hPtgt0_eq, _, hPtgtL_eq, hEbot_x, hEtop_x, hEbot_lt_Etop⟩ :=
    hEnds_S1 hB0 hBL hD0 hDL hT0 hTL
  obtain ⟨hQ_eq, hEp_bot_x, hEp_bot_lt, hEp_top_x, hEp_top_gt⟩ :=
    hOuter_ends hA0 hAL hD0 hDL

  have hQ_eq_tgt :
      Q_outer = outerArc ++ [P_tgt[P_tgt.length - 1]'hTL, P_tgt[0]'hT0] := by
    rw [hPtgtL_eq, hPtgt0_eq, ← hQ_eq]

  let x₀ : ℝ := c_star - 2 * δ
  have hArc_gt_x0 : ∀ j : ℕ, ∀ hj : j + 1 < outerArc.length, 0 < j →
      x₀ < (outerArc[j]'(Nat.lt_of_succ_lt hj)).1 := by
    intro j hj hj0
    have hgt := hArc_int_x j hj hj0
    dsimp only [x₀]
    linarith
  have hPdom_gt_x0 : ∀ j : ℕ, ∀ hj : j + 1 < P_dom.length, 0 < j →
      x₀ < (P_dom[j]'(Nat.lt_of_succ_lt hj)).1 := by
    intro j hj hj0
    have hge := hPdom_int_x j hj hj0
    dsimp only [x₀]
    linarith
  have hPtgt_gt_x0 : ∀ j : ℕ, ∀ hj : j + 1 < P_tgt.length, 0 < j →
      x₀ < (P_tgt[j]'(Nat.lt_of_succ_lt hj)).1 := by
    intro j hj hj0
    have heq := hPtgt_int_x j hj hj0
    dsimp only [x₀]
    linarith

  have hSplit_dom :=
    collar_winding_additivity_and_disk_split hWind hMeisters x₀ outerArc P_dom
      hArc_len3 hPdom_len3 hA0 hAL hD0 hDL
      hEp_bot_x hEp_top_x hEbot_x hEtop_x
      hEp_bot_lt hEbot_lt_Etop hEp_top_gt
      hArc_gt_x0 hPdom_gt_x0
      (hQ_eq ▸ hSimp_Q) hSimp_Pdom (hPdom_col_def ▸ hSimp_Dcol) hDisj_dom
  rw [← hQ_eq, ← hPdom_col_def] at hSplit_dom
  obtain ⟨tris_out, tris_dom, tris_dom_col,
    hTri_out, hDout_eq, hTri_dom, _, hTri_dom_col, _,
    hClosed_dom, hClosed_dom_col, _, hPdom_sub_out, hUnion_dom, hInter_dom⟩ := hSplit_dom

  have hSplit_tgt :=
    collar_winding_additivity_and_disk_split hWind hMeisters x₀ outerArc P_tgt
      hArc_len3 hPtgt_len3 hA0 hAL hT0 hTL
      hEp_bot_x hEp_top_x
      (by rw [hPtgt0_eq]; exact hEbot_x)
      (by rw [hPtgtL_eq]; exact hEtop_x)
      (by rw [hPtgt0_eq]; exact hEp_bot_lt)
      (by rw [hPtgt0_eq, hPtgtL_eq]; exact hEbot_lt_Etop)
      (by rw [hPtgtL_eq]; exact hEp_top_gt)
      hArc_gt_x0 hPtgt_gt_x0
      (hQ_eq_tgt ▸ hSimp_Q) hSimp_Ptgt (hPtgt_col_def ▸ hSimp_Tcol) hDisj_tgt
  rw [← hQ_eq_tgt, ← hPtgt_col_def] at hSplit_tgt
  obtain ⟨_, tris_tgt, tris_tgt_col,
    _, _, hTri_tgt, _, hTri_tgt_col, _,
    hClosed_tgt, hClosed_tgt_col, _, _, hUnion_tgt, hInter_tgt⟩ := hSplit_tgt

  obtain ⟨hPair, hPaste⟩ := parabola_prism_pair_and_seam_paste_homeo hPAOpen hMeisters

  obtain ⟨ψ_in, ψ_in_inv, hPL_in, _, _, _, _, hAff_in⟩ :=
    hPair P_dom P_tgt tris_dom tris_tgt hLen_eq hSimp_Pdom hSimp_Ptgt hTri_dom hTri_tgt

  have hLen_col : P_dom_col.length = P_tgt_col.length := by
    rw [hPdom_col_def, hPtgt_col_def, List.length_append, List.length_append,
      List.length_reverse, List.length_reverse, hLen_eq]

  obtain ⟨ψ_col, ψ_col_inv, hPL_col, _, _, _, _, hAff_col⟩ :=
    hPair P_dom_col P_tgt_col tris_dom_col tris_tgt_col
      hLen_col hSimp_Dcol hSimp_Tcol hTri_dom_col hTri_tgt_col

  let ψ : ℝ × ℝ → ℝ × ℝ := fun q =>
    if q ∈ filledPoly2D P_dom then ψ_in q else ψ_col q
  let ψ_inv : ℝ × ℝ → ℝ × ℝ := fun q =>
    if q ∈ filledPoly2D P_tgt then ψ_in_inv q else ψ_col_inv q

  have hSegInFilled : ∀ (P : List (ℝ × ℝ)) (i : Fin P.length) (α : ℝ),
      α ∈ Set.Icc (0 : ℝ) 1 →
      (1 - α) • (P[i.val]'i.isLt) +
        α • (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
        filledPoly2D P := by
    intro P i α hα
    left
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    rw [segment_eq_image]
    exact ⟨α, hα, rfl⟩

  have hChainSubEdge : ∀ P : List (ℝ × ℝ), polyChainSet2D P ⊆ polyEdgeSet2D P := by
    intro P q hq
    rcases Set.mem_iUnion.mp hq with ⟨i, hi_seg⟩
    have hi_lt1 : i.val + 1 < P.length := Nat.add_lt_of_lt_sub i.isLt
    have hi_lt0 : i.val < P.length := Nat.lt_of_succ_lt hi_lt1
    refine Set.mem_iUnion.mpr ⟨⟨i.val, hi_lt0⟩, ?_⟩
    have hmod : (i.val + 1) % P.length = i.val + 1 := Nat.mod_eq_of_lt hi_lt1
    simpa only [hmod] using hi_seg

  have hRevSeamAgree :
      ∀ (C₁ C₂ : List (ℝ × ℝ)) (φ_a φ_b : ℝ × ℝ → ℝ × ℝ),
        C₁.length = C₂.length →
        (∀ i : Fin C₁.length, ∀ hi₂ : i.val < C₂.length,
          ∀ hj₂ : (i.val + 1) % C₁.length < C₂.length,
          ∀ α ∈ Set.Icc (0 : ℝ) 1,
            φ_a ((1 - α) • (C₁[i.val]'i.isLt) +
                α • (C₁[(i.val + 1) % C₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
              (1 - α) • (C₂[i.val]'hi₂) + α • (C₂[(i.val + 1) % C₁.length]'hj₂)) →
        (∀ k : Fin (outerArc ++ C₁.reverse).length,
          ∀ hk₂ : k.val < (outerArc ++ C₂.reverse).length,
          ∀ hm₂ : (k.val + 1) % (outerArc ++ C₁.reverse).length < (outerArc ++ C₂.reverse).length,
          ∀ β ∈ Set.Icc (0 : ℝ) 1,
            φ_b ((1 - β) • ((outerArc ++ C₁.reverse)[k.val]'k.isLt) +
                β • ((outerArc ++ C₁.reverse)[(k.val + 1) % (outerArc ++ C₁.reverse).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) =
              (1 - β) • ((outerArc ++ C₂.reverse)[k.val]'hk₂) +
              β • ((outerArc ++ C₂.reverse)[(k.val + 1) % (outerArc ++ C₁.reverse).length]'hm₂)) →
        ∀ q ∈ polyChainSet2D C₁, φ_a q = φ_b q := by
    intro C₁ C₂ φ_a φ_b hC_len hA_edge hB_edge q hq
    rcases Set.mem_iUnion.mp hq with ⟨r_fin, hr_seg⟩
    rw [segment_eq_image] at hr_seg
    rcases hr_seg with ⟨α, hα, rfl⟩
    let r : ℕ := r_fin.val
    have hr1 : r + 1 < C₁.length := Nat.add_lt_of_lt_sub r_fin.isLt
    have hr0 : r < C₁.length := Nat.lt_of_succ_lt hr1
    have hr1_C2 : r + 1 < C₂.length := hC_len ▸ hr1
    have hr0_C2 : r < C₂.length := hC_len ▸ hr0
    have hmod_r : (r + 1) % C₁.length = r + 1 := Nat.mod_eq_of_lt hr1
    have hVal_a :
        φ_a ((1 - α) • (C₁[r]'hr0) + α • (C₁[r + 1]'hr1)) =
          (1 - α) • (C₂[r]'hr0_C2) + α • (C₂[r + 1]'hr1_C2) := by
      have h := hA_edge ⟨r, hr0⟩ hr0_C2 (by rw [hmod_r]; exact hr1_C2) α hα
      simpa only [hmod_r] using h
    let s : ℕ := outerArc.length + (C₁.length - 2 - r)
    have hs1_lt1 : s + 1 < (outerArc ++ C₁.reverse).length := by
      simp only [s, List.length_append, List.length_reverse]
      omega
    have hs0_lt1 : s < (outerArc ++ C₁.reverse).length := Nat.lt_of_succ_lt hs1_lt1
    have hs1_lt2 : s + 1 < (outerArc ++ C₂.reverse).length := by
      simp only [s, List.length_append, List.length_reverse]
      omega
    have hs0_lt2 : s < (outerArc ++ C₂.reverse).length := Nat.lt_of_succ_lt hs1_lt2
    have hmod_s : (s + 1) % (outerArc ++ C₁.reverse).length = s + 1 :=
      Nat.mod_eq_of_lt hs1_lt1
    have hs_ge : outerArc.length ≤ s := by dsimp only [s]; omega
    have hs1_ge : outerArc.length ≤ s + 1 := by dsimp only [s]; omega
    have hidx_r1_1 : C₁.length - 1 - (s - outerArc.length) = r + 1 := by dsimp only [s]; omega
    have hidx_r0_1 : C₁.length - 1 - (s + 1 - outerArc.length) = r := by dsimp only [s]; omega
    have hidx_r1_2 : C₂.length - 1 - (s - outerArc.length) = r + 1 := by dsimp only [s]; omega
    have hidx_r0_2 : C₂.length - 1 - (s + 1 - outerArc.length) = r := by dsimp only [s]; omega
    have hC1_s : (outerArc ++ C₁.reverse)[s]'hs0_lt1 = C₁[r + 1]'hr1 := by
      rw [List.getElem_append_right hs_ge, List.getElem_reverse]
      simp only [hidx_r1_1]
    have hC1_s1 : (outerArc ++ C₁.reverse)[s + 1]'hs1_lt1 = C₁[r]'hr0 := by
      rw [List.getElem_append_right hs1_ge, List.getElem_reverse]
      simp only [hidx_r0_1]
    have hC2_s : (outerArc ++ C₂.reverse)[s]'hs0_lt2 = C₂[r + 1]'hr1_C2 := by
      rw [List.getElem_append_right hs_ge, List.getElem_reverse]
      simp only [hidx_r1_2]
    have hC2_s1 : (outerArc ++ C₂.reverse)[s + 1]'hs1_lt2 = C₂[r]'hr0_C2 := by
      rw [List.getElem_append_right hs1_ge, List.getElem_reverse]
      simp only [hidx_r0_2]
    have hβ : 1 - α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
    have hSwap_in :
        (1 - (1 - α)) • (C₁[r + 1]'hr1) + (1 - α) • (C₁[r]'hr0) =
          (1 - α) • (C₁[r]'hr0) + α • (C₁[r + 1]'hr1) := by
      ext <;> simp <;> ring
    have hSwap_out :
        (1 - (1 - α)) • (C₂[r + 1]'hr1_C2) + (1 - α) • (C₂[r]'hr0_C2) =
          (1 - α) • (C₂[r]'hr0_C2) + α • (C₂[r + 1]'hr1_C2) := by
      ext <;> simp <;> ring
    have hVal_b := hB_edge ⟨s, hs0_lt1⟩ hs0_lt2 (by rw [hmod_s]; exact hs1_lt2) (1 - α) hβ
    dsimp only at hVal_b
    simp only [hmod_s, hC1_s, hC1_s1, hC2_s, hC2_s1, hSwap_in, hSwap_out] at hVal_b
    exact hVal_a.trans hVal_b.symm

  have hEq_dom : Set.EqOn ψ ψ_in (filledPoly2D P_dom) := by
    intro q hq
    dsimp only [ψ]
    simp only [hq, ↓reduceIte]

  have hEq_dom_col : Set.EqOn ψ ψ_col (filledPoly2D P_dom_col) := by
    intro q hq_col
    dsimp only [ψ]
    by_cases hq_dom : q ∈ filledPoly2D P_dom
    · simp only [hq_dom, ↓reduceIte]
      have hq_chain : q ∈ polyChainSet2D P_dom := by
        rw [← hInter_dom]
        exact ⟨hq_dom, hq_col⟩
      exact hRevSeamAgree P_dom P_tgt ψ_in ψ_col hLen_eq
        (fun i hi₂ hj₂ α hα => (hAff_in i hi₂ hj₂ α hα).1)
        (fun k hk₂ hm₂ β hβ => by
          have hk₁ : k.val < P_dom_col.length := by rw [hPdom_col_def]; exact k.isLt
          have hk₂' : k.val < P_tgt_col.length := by rw [hPtgt_col_def]; exact hk₂
          have hm₂' : (k.val + 1) % P_dom_col.length < P_tgt_col.length := by
            rw [hPdom_col_def, hPtgt_col_def]; exact hm₂
          have h := (hAff_col ⟨k.val, hk₁⟩ hk₂' hm₂' β hβ).1
          dsimp only at h
          simpa only [hPdom_col_def, hPtgt_col_def] using h)
        q hq_chain
    · simp only [hq_dom, ↓reduceIte]

  have hEq_tgt : Set.EqOn ψ_inv ψ_in_inv (filledPoly2D P_tgt) := by
    intro q hq
    dsimp only [ψ_inv]
    simp only [hq, ↓reduceIte]

  have hEq_tgt_col : Set.EqOn ψ_inv ψ_col_inv (filledPoly2D P_tgt_col) := by
    intro q hq_col
    dsimp only [ψ_inv]
    by_cases hq_tgt : q ∈ filledPoly2D P_tgt
    · simp only [hq_tgt, ↓reduceIte]
      have hq_chain : q ∈ polyChainSet2D P_tgt := by
        rw [← hInter_tgt]
        exact ⟨hq_tgt, hq_col⟩
      exact hRevSeamAgree P_tgt P_dom ψ_in_inv ψ_col_inv hLen_eq.symm
        (fun i hi₁ hj₁ α hα => by
          have hi₂ : i.val < P_tgt.length := i.isLt
          have hj₂ : (i.val + 1) % P_dom.length < P_tgt.length := by
            rw [hLen_eq]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
          have h := (hAff_in ⟨i.val, hi₁⟩ hi₂ hj₂ α hα).2
          dsimp only at h
          simpa only [hLen_eq] using h)
        (fun k hk₁ hm₁ β hβ => by
          have hk₁' : k.val < P_dom_col.length := by rw [hPdom_col_def]; exact hk₁
          have hk₂' : k.val < P_tgt_col.length := by rw [hPtgt_col_def]; exact k.isLt
          have hm₂' : (k.val + 1) % P_dom_col.length < P_tgt_col.length := by
            rw [hLen_col]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt hk₂')
          have h := (hAff_col ⟨k.val, hk₁'⟩ hk₂' hm₂' β hβ).2
          dsimp only at h
          simpa only [hPdom_col_def, hPtgt_col_def, List.length_append, List.length_reverse,
            hLen_eq] using h)
        q hq_chain
    · simp only [hq_tgt, ↓reduceIte]

  have hPL_out : IsPLHomeoOn
      (ccmPrism3D (filledPoly2D Q_outer))
      (ccmPrism3D (filledPoly2D Q_outer))
      (liftStrip2D ψ) (liftStrip2D ψ_inv) :=
    hPaste P_dom P_tgt
      (filledPoly2D P_dom) (filledPoly2D P_dom_col)
      (filledPoly2D P_tgt) (filledPoly2D P_tgt_col)
      (filledPoly2D Q_outer)
      ψ_in ψ_in_inv ψ_col ψ_col_inv ψ ψ_inv
      hSimp_Pdom hSimp_Ptgt
      hClosed_dom hClosed_dom_col hClosed_tgt hClosed_tgt_col
      hUnion_dom hUnion_tgt
      (Set.Subset.trans (le_of_eq hInter_dom) (hChainSubEdge P_dom))
      (Set.Subset.trans (le_of_eq hInter_tgt) (hChainSubEdge P_tgt))
      hPL_in hPL_col hEq_dom hEq_dom_col hEq_tgt hEq_tgt_col

  have hGetCongr : ∀ {L : List (ℝ × ℝ)} {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    rintro L a _ ha _ rfl; rfl
  have hGetListCongr : ∀ {L₁ L₂ : List (ℝ × ℝ)} {a : ℕ} (h : L₁ = L₂)
      (h₁ : a < L₁.length) (h₂ : a < L₂.length),
      L₁[a]'h₁ = L₂[a]'h₂ := by
    rintro L₁ _ a rfl _ _; rfl

  have hFix_Q : ∀ q ∈ polyEdgeSet2D Q_outer, ψ q = q := by
    intro q hq
    rcases Set.mem_iUnion.mp hq with ⟨i, hi_seg⟩
    rw [segment_eq_image] at hi_seg
    rcases hi_seg with ⟨α, hα, rfl⟩
    have hQ_len : Q_outer.length = outerArc.length + 2 := by
      rw [hQ_eq, List.length_append]
      rfl
    have hi_bound : i.val < outerArc.length + 2 := hQ_len ▸ i.isLt
    by_cases hc1 : i.val + 1 < outerArc.length
    · have hi_arc : i.val < outerArc.length := Nat.lt_of_succ_lt hc1
      have hi1_Q : i.val + 1 < Q_outer.length := by omega
      have hmod_Q : (i.val + 1) % Q_outer.length = i.val + 1 := Nat.mod_eq_of_lt hi1_Q
      have hi_Dc : i.val < P_dom_col.length := by
        rw [hPdom_col_def, List.length_append]; omega
      have hi1_Dc : i.val + 1 < P_dom_col.length := by
        rw [hPdom_col_def, List.length_append]; omega
      have hmod_Dc : (i.val + 1) % P_dom_col.length = i.val + 1 := Nat.mod_eq_of_lt hi1_Dc
      have hi_Tc : i.val < P_tgt_col.length := hLen_col ▸ hi_Dc
      have hi1_Tc : i.val + 1 < P_tgt_col.length := hLen_col ▸ hi1_Dc
      have hQ0 : Q_outer[i.val]'i.isLt = outerArc[i.val]'hi_arc :=
        (hGetListCongr hQ_eq _ (by rw [List.length_append]; omega)).trans
          (List.getElem_append_left hi_arc)
      have hQ1 : Q_outer[(i.val + 1) % Q_outer.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          outerArc[i.val + 1]'hc1 :=
        (hGetCongr _ hi1_Q hmod_Q).trans
          ((hGetListCongr hQ_eq _ (by rw [List.length_append]; omega)).trans
            (List.getElem_append_left hc1))
      have hD0_eq : P_dom_col[i.val]'hi_Dc = outerArc[i.val]'hi_arc :=
        (hGetListCongr hPdom_col_def _ (by rw [List.length_append]; omega)).trans
          (List.getElem_append_left hi_arc)
      have hD1_eq : P_dom_col[(i.val + 1) % P_dom_col.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi_Dc)) =
          outerArc[i.val + 1]'hc1 :=
        (hGetCongr _ hi1_Dc hmod_Dc).trans
          ((hGetListCongr hPdom_col_def _ (by rw [List.length_append]; omega)).trans
            (List.getElem_append_left hc1))
      have hT0_eq : P_tgt_col[i.val]'hi_Tc = outerArc[i.val]'hi_arc :=
        (hGetListCongr hPtgt_col_def _ (by rw [List.length_append]; omega)).trans
          (List.getElem_append_left hi_arc)
      have hT1_eq : P_tgt_col[(i.val + 1) % P_dom_col.length]'(by rw [hmod_Dc]; exact hi1_Tc) =
          outerArc[i.val + 1]'hc1 :=
        (hGetCongr _ hi1_Tc hmod_Dc).trans
          ((hGetListCongr hPtgt_col_def _ (by rw [List.length_append]; omega)).trans
            (List.getElem_append_left hc1))
      have hmem :
          (1 - α) • (Q_outer[i.val]'i.isLt) +
            α • (Q_outer[(i.val + 1) % Q_outer.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
            filledPoly2D P_dom_col := by
        rw [hQ0, hQ1, ← hD0_eq, ← hD1_eq]
        exact hSegInFilled P_dom_col ⟨i.val, hi_Dc⟩ α hα
      rw [hEq_dom_col hmem, hQ0, hQ1]
      have hEval := (hAff_col ⟨i.val, hi_Dc⟩ hi_Tc (by rw [hmod_Dc]; exact hi1_Tc) α hα).1
      dsimp only at hEval
      rwa [hD0_eq, hD1_eq, hT0_eq, hT1_eq] at hEval
    · by_cases hc2 : i.val = outerArc.length - 1
      · have hi_arc : i.val < outerArc.length := by omega
        have hi1_eq : i.val + 1 = outerArc.length := by omega
        have hiA_Q : outerArc.length < Q_outer.length := by omega
        have hmod_Q : (i.val + 1) % Q_outer.length = outerArc.length := by
          rw [hi1_eq]; exact Nat.mod_eq_of_lt hiA_Q
        have hi_Dc : i.val < P_dom_col.length := by
          rw [hPdom_col_def, List.length_append, List.length_reverse]; omega
        have hi1_Dc : outerArc.length < P_dom_col.length := by
          rw [hPdom_col_def, List.length_append, List.length_reverse]; omega
        have hmod_Dc : (i.val + 1) % P_dom_col.length = outerArc.length := by
          rw [hi1_eq]; exact Nat.mod_eq_of_lt hi1_Dc
        have hi_Tc : i.val < P_tgt_col.length := hLen_col ▸ hi_Dc
        have hi1_Tc : outerArc.length < P_tgt_col.length := hLen_col ▸ hi1_Dc
        have hQ0 : Q_outer[i.val]'i.isLt = outerArc[i.val]'hi_arc :=
          (hGetListCongr hQ_eq _ (by rw [List.length_append]; omega)).trans
            (List.getElem_append_left hi_arc)
        have hQ1 : Q_outer[(i.val + 1) % Q_outer.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            P_dom[P_dom.length - 1]'hDL := by
          refine (hGetCongr _ hiA_Q hmod_Q).trans
            ((hGetListCongr hQ_eq _ (by rw [List.length_append]; dsimp; omega)).trans ?_)
          rw [List.getElem_append_right (le_refl outerArc.length)]
          simp only [Nat.sub_self]
          rfl
        have hD0_eq : P_dom_col[i.val]'hi_Dc = outerArc[i.val]'hi_arc :=
          (hGetListCongr hPdom_col_def _ (by rw [List.length_append]; omega)).trans
            (List.getElem_append_left hi_arc)
        have hD1_eq : P_dom_col[(i.val + 1) % P_dom_col.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi_Dc)) =
            P_dom[P_dom.length - 1]'hDL := by
          refine (hGetCongr _ hi1_Dc hmod_Dc).trans
            ((hGetListCongr hPdom_col_def _ (by rw [List.length_append, List.length_reverse]; omega)).trans ?_)
          rw [List.getElem_append_right (le_refl outerArc.length), List.getElem_reverse]
          exact hGetCongr _ hDL (by omega)
        have hT0_eq : P_tgt_col[i.val]'hi_Tc = outerArc[i.val]'hi_arc :=
          (hGetListCongr hPtgt_col_def _ (by rw [List.length_append]; omega)).trans
            (List.getElem_append_left hi_arc)
        have hT1_eq : P_tgt_col[(i.val + 1) % P_dom_col.length]'(by rw [hmod_Dc]; exact hi1_Tc) =
            P_dom[P_dom.length - 1]'hDL := by
          refine (hGetCongr _ hi1_Tc hmod_Dc).trans
            ((hGetListCongr hPtgt_col_def _ (by rw [List.length_append, List.length_reverse]; omega)).trans ?_)
          rw [List.getElem_append_right (le_refl outerArc.length), List.getElem_reverse]
          exact (hGetCongr _ hTL (by omega)).trans hPtgtL_eq
        have hmem :
            (1 - α) • (Q_outer[i.val]'i.isLt) +
              α • (Q_outer[(i.val + 1) % Q_outer.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
              filledPoly2D P_dom_col := by
          rw [hQ0, hQ1, ← hD0_eq, ← hD1_eq]
          exact hSegInFilled P_dom_col ⟨i.val, hi_Dc⟩ α hα
        rw [hEq_dom_col hmem, hQ0, hQ1]
        have hEval := (hAff_col ⟨i.val, hi_Dc⟩ hi_Tc (by rw [hmod_Dc]; exact hi1_Tc) α hα).1
        dsimp only at hEval
        rwa [hD0_eq, hD1_eq, hT0_eq, hT1_eq] at hEval
      · by_cases hc3 : i.val = outerArc.length
        · have hiA_Q : outerArc.length < Q_outer.length := by omega
          have hi1_Q : outerArc.length + 1 < Q_outer.length := by omega
          have hmod_Q : (i.val + 1) % Q_outer.length = outerArc.length + 1 := by
            rw [hc3]; exact Nat.mod_eq_of_lt hi1_Q
          have hQ0 : Q_outer[i.val]'i.isLt = P_dom[P_dom.length - 1]'hDL := by
            refine (hGetCongr _ hiA_Q hc3).trans
              ((hGetListCongr hQ_eq _ (by rw [List.length_append]; dsimp; omega)).trans ?_)
            rw [List.getElem_append_right (le_refl outerArc.length)]
            simp only [Nat.sub_self]
            rfl
          have hQ1 : Q_outer[(i.val + 1) % Q_outer.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              P_dom[0]'hD0 := by
            refine (hGetCongr _ hi1_Q hmod_Q).trans
              ((hGetListCongr hQ_eq _ (by rw [List.length_append]; dsimp; omega)).trans ?_)
            rw [List.getElem_append_right (Nat.le_succ outerArc.length)]
            exact @hGetCongr [P_dom[P_dom.length - 1]'hDL, P_dom[0]'hD0] _ 1 _ (by simp) (by omega)
          let k : ℕ := P_dom.length - 1
          have hk_D : k < P_dom.length := hDL
          have hk_T : k < P_tgt.length := hLen_eq ▸ hk_D
          have hk1 : k + 1 = P_dom.length := by dsimp only [k]; omega
          have hmod_k : (k + 1) % P_dom.length = 0 := by rw [hk1, Nat.mod_self]
          have hD0_eq : P_dom[k]'hk_D = P_dom[P_dom.length - 1]'hDL := rfl
          have hD1_eq : P_dom[(k + 1) % P_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk_D)) =
              P_dom[0]'hD0 := hGetCongr _ hD0 hmod_k
          have hT0_eq : P_tgt[k]'hk_T = P_dom[P_dom.length - 1]'hDL :=
            (hGetCongr _ hTL (by dsimp only [k]; omega)).trans hPtgtL_eq
          have hT1_eq : P_tgt[(k + 1) % P_dom.length]'(by rw [hmod_k]; exact hT0) =
              P_dom[0]'hD0 := (hGetCongr _ hT0 hmod_k).trans hPtgt0_eq
          have hmem :
              (1 - α) • (Q_outer[i.val]'i.isLt) +
                α • (Q_outer[(i.val + 1) % Q_outer.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
                filledPoly2D P_dom := by
            rw [hQ0, hQ1, ← hD0_eq, ← hD1_eq]
            exact hSegInFilled P_dom ⟨k, hk_D⟩ α hα
          rw [hEq_dom hmem, hQ0, hQ1]
          have hEval := (hAff_in ⟨k, hk_D⟩ hk_T (by rw [hmod_k]; exact hT0) α hα).1
          dsimp only at hEval
          rwa [hD0_eq, hD1_eq, hT0_eq, hT1_eq] at hEval
        · have hc4 : i.val = outerArc.length + 1 := by omega
          have hi1_Q : outerArc.length + 1 < Q_outer.length := by omega
          have h0_Q : 0 < Q_outer.length := by omega
          have hi1_eq : i.val + 1 = Q_outer.length := by omega
          have hmod_Q : (i.val + 1) % Q_outer.length = 0 := by rw [hi1_eq, Nat.mod_self]
          have hQ0 : Q_outer[i.val]'i.isLt = P_dom[0]'hD0 := by
            refine (hGetCongr _ hi1_Q hc4).trans
              ((hGetListCongr hQ_eq _ (by rw [List.length_append]; dsimp; omega)).trans ?_)
            rw [List.getElem_append_right (Nat.le_succ outerArc.length)]
            exact @hGetCongr [P_dom[P_dom.length - 1]'hDL, P_dom[0]'hD0] _ 1 _ (by simp) (by omega)
          have hQ1 : Q_outer[(i.val + 1) % Q_outer.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              outerArc[0]'hA0 :=
            (hGetCongr _ h0_Q hmod_Q).trans
              ((hGetListCongr hQ_eq _ (by rw [List.length_append]; omega)).trans
                (List.getElem_append_left hA0))
          let k : ℕ := P_dom_col.length - 1
          have hk_Dc : k < P_dom_col.length := by
            dsimp only [k]; rw [hPdom_col_def, List.length_append, List.length_reverse]; omega
          have hk_Tc : k < P_tgt_col.length := hLen_col ▸ hk_Dc
          have h0_Dc : 0 < P_dom_col.length := by
            rw [hPdom_col_def, List.length_append]; omega
          have h0_Tc : 0 < P_tgt_col.length := by
            rw [hPtgt_col_def, List.length_append]; omega
          have hk1 : k + 1 = P_dom_col.length := by
            dsimp only [k]; rw [hPdom_col_def, List.length_append, List.length_reverse]; omega
          have hmod_k : (k + 1) % P_dom_col.length = 0 := by rw [hk1, Nat.mod_self]
          have hk_ge : outerArc.length ≤ k := by
            dsimp only [k]; rw [hPdom_col_def, List.length_append, List.length_reverse]; omega
          have hk_sub1 : P_dom.length - 1 - (k - outerArc.length) = 0 := by
            dsimp only [k]; rw [hPdom_col_def, List.length_append, List.length_reverse]; omega
          have hk_sub2 : P_tgt.length - 1 - (k - outerArc.length) = 0 := by
            dsimp only [k]; rw [hPdom_col_def, List.length_append, List.length_reverse]; omega
          have hDc0 : P_dom_col[k]'hk_Dc = P_dom[0]'hD0 := by
            refine (hGetListCongr hPdom_col_def _
              (by rw [List.length_append, List.length_reverse]; dsimp only [k];
                  rw [hPdom_col_def, List.length_append, List.length_reverse]; omega)).trans ?_
            rw [List.getElem_append_right hk_ge, List.getElem_reverse]
            exact hGetCongr _ hD0 hk_sub1
          have hDc1 : P_dom_col[(k + 1) % P_dom_col.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk_Dc)) =
              outerArc[0]'hA0 :=
            (hGetCongr _ h0_Dc hmod_k).trans
              ((hGetListCongr hPdom_col_def _ (by rw [List.length_append]; omega)).trans
                (List.getElem_append_left hA0))
          have hTc0 : P_tgt_col[k]'hk_Tc = P_dom[0]'hD0 := by
            refine (hGetListCongr hPtgt_col_def _
              (by rw [List.length_append, List.length_reverse]; dsimp only [k];
                  rw [hPdom_col_def, List.length_append, List.length_reverse]; omega)).trans ?_
            rw [List.getElem_append_right hk_ge, List.getElem_reverse]
            exact (hGetCongr _ hT0 hk_sub2).trans hPtgt0_eq
          have hTc1 : P_tgt_col[(k + 1) % P_dom_col.length]'(by rw [hmod_k]; exact h0_Tc) =
              outerArc[0]'hA0 :=
            (hGetCongr _ h0_Tc hmod_k).trans
              ((hGetListCongr hPtgt_col_def _ (by rw [List.length_append]; omega)).trans
                (List.getElem_append_left hA0))
          have hmem :
              (1 - α) • (Q_outer[i.val]'i.isLt) +
                α • (Q_outer[(i.val + 1) % Q_outer.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
                filledPoly2D P_dom_col := by
            rw [hQ0, hQ1, ← hDc0, ← hDc1]
            exact hSegInFilled P_dom_col ⟨k, hk_Dc⟩ α hα
          rw [hEq_dom_col hmem, hQ0, hQ1]
          have hEval := (hAff_col ⟨k, hk_Dc⟩ hk_Tc (by rw [hmod_k]; exact h0_Tc) α hα).1
          dsimp only at hEval
          rwa [hDc0, hDc1, hTc0, hTc1] at hEval

  refine ⟨Q_outer, tris_out, ψ, ψ_inv, hSimp_Q, hTri_out, ?_⟩
  refine ⟨hQ_bnds, hQ_close, ?_, ?_, hFix_Q, hLen_eq, ?_⟩
  · rwa [hDout_eq]
  · change IsPLHomeoOn (ccmPrism3D (⋃ t ∈ tris_out, triHull2D t))
      (ccmPrism3D (⋃ t ∈ tris_out, triHull2D t)) (liftStrip2D ψ) (liftStrip2D ψ_inv)
    rwa [hDout_eq]
  · intro i hi_d hi_t α hα
    have hi_d0 : i < P_dom.length := Nat.lt_of_succ_lt hi_d
    have hi_t0 : i < P_tgt.length := Nat.lt_of_succ_lt hi_t
    have hmod_i : (i + 1) % P_dom.length = i + 1 := Nat.mod_eq_of_lt hi_d
    have hmem :
        (1 - α) • (P_dom[i]'hi_d0) + α • (P_dom[i + 1]'hi_d) ∈ filledPoly2D P_dom := by
      have h := hSegInFilled P_dom ⟨i, hi_d0⟩ α hα
      simpa only [hmod_i] using h
    rw [hEq_dom hmem]
    have hEval := (hAff_in ⟨i, hi_d0⟩ hi_t0 (by rw [hmod_i]; exact hi_t) α hα).1
    simpa only [hmod_i] using hEval


theorem meridian_cell_slice_and_pigeonhole_trace : (∀ φ₀ φ₀_inv : ℝ × ℝ → ℝ × ℝ,
      IsZEquivStripPL2D φ₀ φ₀_inv →
      ∃ (a_star : ℝ) (ts₀ : List ℝ), IsTransverseStripTrace a_star φ₀ ts₀) ∧
    (∀ φ φ_inv : ℝ × ℝ → ℝ × ℝ,
      IsZEquivStripPL2D φ φ_inv →
      tgtIsValidStripMeridian2D φ) :=
by
  classical
  let ι₁ : ℝ → R3 := fun t => BraidClosure.mkR3 0 (-(3 / 16) + (3 / 8) * t) 0
  have hCont_ι₁ : Continuous ι₁ := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [ι₁, BraidClosure.mkR3]
    · exact continuous_const
    · exact continuous_const.add (continuous_const.mul continuous_id)
    · exact continuous_const
  have hMaps_ι₁ : Set.MapsTo ι₁ (Set.Icc (0 : ℝ) 1) (stripSlab3 0 1) := by
    intro t ht
    refine ⟨by change (0 : ℝ) ≤ 0; norm_num,
      by change (0 : ℝ) ≤ 1; norm_num,
      ?_,
      by change (0 : ℝ) ≤ 0; norm_num,
      by change (0 : ℝ) ≤ 1; norm_num⟩
    change |-(3 / 16 : ℝ) + (3 / 8) * t| ≤ 3 / 16
    exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hCombo_ι₁ : ∀ a b t₀ t₁ : ℝ, a + b = 1 →
      ι₁ (a * t₀ + b * t₁) = a • ι₁ t₀ + b • ι₁ t₁ := by
    intro a b t₀ t₁ hab
    ext i
    fin_cases i
    · change (0 : ℝ) = a * 0 + b * 0
      ring
    · change -(3 / 16 : ℝ) + (3 / 8) * (a * t₀ + b * t₁) =
        a * (-(3 / 16) + (3 / 8) * t₀) + b * (-(3 / 16) + (3 / 8) * t₁)
      calc -(3 / 16 : ℝ) + (3 / 8) * (a * t₀ + b * t₁)
          = (a + b) * (-(3 / 16)) + (3 / 8) * (a * t₀ + b * t₁) := by rw [hab, one_mul]
        _ = a * (-(3 / 16) + (3 / 8) * t₀) + b * (-(3 / 16) + (3 / 8) * t₁) := by ring
    · change (0 : ℝ) = a * 0 + b * 0
      ring
  have hClosed_cell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    have hEq : polyCellSet H = ⋂ p : R3 × ℝ, ⋂ (_ : p ∈ H), {x : R3 | inner ℝ p.1 x ≤ p.2} := by
      ext x
      simp [polyCellSet]
    rw [hEq]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_le (continuous_const.inner continuous_id) continuous_const
  constructor
  · intro φ₀ φ₀_inv hPL₀
    have hPA₀ : IsPiecewiseAffineMapOn (stripSlab3 0 1) (liftStrip2D φ₀) :=
      hPL₀.2.2.2.2.2.2.2.1
    obtain ⟨_, cells, hPart, hAff⟩ := hPA₀
    let sliceSet : PolyCell3 → Set ℝ := fun H => Set.Icc (0 : ℝ) 1 ∩ ι₁ ⁻¹' polyCellSet H
    have hClosed_slice : ∀ H : PolyCell3, IsClosed (sliceSet H) := fun H =>
      isClosed_Icc.inter ((hClosed_cell H).preimage hCont_ι₁)
    have hComp_slice : ∀ H : PolyCell3, IsCompact (sliceSet H) := fun H =>
      IsCompact.of_isClosed_subset isCompact_Icc (hClosed_slice H) Set.inter_subset_left
    have hConv_slice : ∀ H : PolyCell3, Convex ℝ (sliceSet H) := by
      intro H t₀ ht₀ t₁ ht₁ a b ha hb hab
      refine ⟨convex_Icc (0 : ℝ) 1 ht₀.1 ht₁.1 ha hb hab, ?_⟩
      intro p hp
      change inner ℝ p.1 (ι₁ (a * t₀ + b * t₁)) ≤ p.2
      rw [hCombo_ι₁ a b t₀ t₁ hab, inner_add_right, inner_smul_right, inner_smul_right]
      calc a * inner ℝ p.1 (ι₁ t₀) + b * inner ℝ p.1 (ι₁ t₁)
          ≤ a * p.2 + b * p.2 :=
            add_le_add (mul_le_mul_of_nonneg_left (ht₀.2 p hp) ha)
              (mul_le_mul_of_nonneg_left (ht₁.2 p hp) hb)
        _ = (a + b) * p.2 := by ring
        _ = p.2 := by rw [hab, one_mul]
    have hSlice_eq : ∀ H : PolyCell3, (sliceSet H).Nonempty →
        sliceSet H = Set.Icc (sInf (sliceSet H)) (sSup (sliceSet H)) := by
      intro H hne
      have hInf_mem : sInf (sliceSet H) ∈ sliceSet H := (hComp_slice H).sInf_mem hne
      have hSup_mem : sSup (sliceSet H) ∈ sliceSet H := (hComp_slice H).sSup_mem hne
      exact Set.Subset.antisymm
        (fun t ht => ⟨csInf_le (hComp_slice H).bddBelow ht, le_csSup (hComp_slice H).bddAbove ht⟩)
        ((hConv_slice H).ordConnected.out hInf_mem hSup_mem)
    let cellEnds : PolyCell3 → Finset ℝ := fun H =>
      if (sliceSet H).Nonempty then {sInf (sliceSet H), sSup (sliceSet H)} else ∅
    let S₀ : Finset ℝ := {(0 : ℝ), (1 : ℝ)} ∪ cells.toFinset.biUnion cellEnds
    let ts₀ : List ℝ := S₀.sort (· ≤ ·)
    have h0_S₀ : (0 : ℝ) ∈ S₀ := Finset.mem_union_left _ (by simp)
    have h1_S₀ : (1 : ℝ) ∈ S₀ := Finset.mem_union_left _ (by simp)
    have hS₀_Icc : ∀ x ∈ S₀, x ∈ Set.Icc (0 : ℝ) 1 := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx01 | hxCells
      · rcases Finset.mem_insert.mp hx01 with rfl | hx1
        · exact ⟨le_rfl, by norm_num⟩
        · rw [Finset.mem_singleton.mp hx1]
          exact ⟨by norm_num, le_rfl⟩
      · rcases Finset.mem_biUnion.mp hxCells with ⟨H, _, hxH⟩
        dsimp only [cellEnds] at hxH
        split_ifs at hxH with hne
        · rcases Finset.mem_insert.mp hxH with rfl | hxSup
          · exact ((hComp_slice H).sInf_mem hne).1
          · rw [Finset.mem_singleton.mp hxSup]
            exact ((hComp_slice H).sSup_mem hne).1
        · simp at hxH
    have hLen_eq : ts₀.length = S₀.card := S₀.length_sort (· ≤ ·)
    have hCard_gt1 : 1 < S₀.card :=
      Finset.one_lt_card_iff.mpr ⟨0, 1, h0_S₀, h1_S₀, by norm_num⟩
    have hLen2 : 2 ≤ ts₀.length := by omega
    have hPairwise : ts₀.Pairwise (· ≤ ·) := S₀.pairwise_sort (· ≤ ·)
    have hNodup : ts₀.Nodup := S₀.sort_nodup (· ≤ ·)
    have hStrict : ∀ (i j : ℕ) (hi : i < ts₀.length) (hj : j < ts₀.length),
        i < j → ts₀[i]'hi < ts₀[j]'hj := by
      intro i j hi hj hij
      have hle : ts₀[i]'hi ≤ ts₀[j]'hj :=
        List.pairwise_iff_getElem.mp hPairwise i j hi hj hij
      have hne : ts₀[i]'hi ≠ ts₀[j]'hj := by
        intro hEq
        have hFin : (⟨i, hi⟩ : Fin ts₀.length) = ⟨j, hj⟩ :=
          (List.nodup_iff_injective_getElem.mp hNodup) hEq
        exact Nat.ne_of_lt hij (Fin.mk.inj hFin)
      exact lt_of_le_of_ne hle hne
    have hts₀_mem_S₀ : ∀ (i : ℕ) (hi : i < ts₀.length), ts₀[i]'hi ∈ S₀ := by
      intro i hi
      exact (S₀.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    have hFirst : ∀ h0 : 0 < ts₀.length, ts₀[0]'h0 = 0 := by
      intro h0
      have hge0 : (0 : ℝ) ≤ ts₀[0]'h0 := (hS₀_Icc _ (hts₀_mem_S₀ 0 h0)).1
      have h0_mem : (0 : ℝ) ∈ ts₀ := (S₀.mem_sort (· ≤ ·)).mpr h0_S₀
      rcases List.mem_iff_getElem.mp h0_mem with ⟨k, hk, hk_eq⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact hk_eq
      · exfalso
        have hlt := hStrict 0 k h0 hk hk_pos
        linarith
    have hLast : ∀ hL : ts₀.length - 1 < ts₀.length, ts₀[ts₀.length - 1]'hL = 1 := by
      intro hL
      have hle1 : ts₀[ts₀.length - 1]'hL ≤ 1 :=
        (hS₀_Icc _ (hts₀_mem_S₀ (ts₀.length - 1) hL)).2
      have h1_mem : (1 : ℝ) ∈ ts₀ := (S₀.mem_sort (· ≤ ·)).mpr h1_S₀
      rcases List.mem_iff_getElem.mp h1_mem with ⟨k, hk, hk_eq⟩
      have hk_le : k ≤ ts₀.length - 1 := by omega
      rcases Nat.lt_or_eq_of_le hk_le with hk_lt | hk_eq_idx
      · exfalso
        have hlt := hStrict k (ts₀.length - 1) hk hL hk_lt
        linarith
      · subst hk_eq_idx
        exact hk_eq
    have hGap : ∀ (i : ℕ) (hi : i + 1 < ts₀.length) (x : ℝ), x ∈ S₀ →
        ¬ (ts₀[i]'(Nat.lt_of_succ_lt hi) < x ∧ x < ts₀[i + 1]'hi) := by
      intro i hi x hx ⟨hlt1, hlt2⟩
      have hx_mem : x ∈ ts₀ := (S₀.mem_sort (· ≤ ·)).mpr hx
      rcases List.mem_iff_getElem.mp hx_mem with ⟨r, hr, rfl⟩
      by_cases hri : r ≤ i
      · rcases Nat.lt_or_eq_of_le hri with hlt_r | rfl
        · linarith [hStrict r i hr (Nat.lt_of_succ_lt hi) hlt_r]
        · linarith
      · have hir : i + 1 ≤ r := by omega
        rcases Nat.lt_or_eq_of_le hir with hgt_r | hr_eq
        · linarith [hStrict (i + 1) r hi hr hgt_r]
        · subst hr_eq
          linarith
    have hAffSeg : ∀ (i : ℕ) (hi : i + 1 < ts₀.length), ∀ α ∈ Set.Icc (0 : ℝ) 1,
        let t₀ := ts₀[i]'(Nat.lt_of_succ_lt hi)
        let t₁ := ts₀[i + 1]'hi
        stripMeridianPt φ₀ ((1 - α) * t₀ + α * t₁) =
          (1 - α) • stripMeridianPt φ₀ t₀ + α • stripMeridianPt φ₀ t₁ := by
      intro i hi α hα
      let t₀ : ℝ := ts₀[i]'(Nat.lt_of_succ_lt hi)
      let t₁ : ℝ := ts₀[i + 1]'hi
      change stripMeridianPt φ₀ ((1 - α) * t₀ + α * t₁) =
        (1 - α) • stripMeridianPt φ₀ t₀ + α • stripMeridianPt φ₀ t₁
      have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) 1 :=
        hS₀_Icc t₀ (hts₀_mem_S₀ i (Nat.lt_of_succ_lt hi))
      have ht₁_Icc : t₁ ∈ Set.Icc (0 : ℝ) 1 := hS₀_Icc t₁ (hts₀_mem_S₀ (i + 1) hi)
      have ht₀₁ : t₀ < t₁ := hStrict i (i + 1) (Nat.lt_of_succ_lt hi) hi (Nat.lt_succ_self i)
      let m_i : ℝ := (t₀ + t₁) / 2
      have hm_Icc : m_i ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by dsimp [m_i]; linarith [ht₀_Icc.1, ht₁_Icc.1],
         by dsimp [m_i]; linarith [ht₀_Icc.2, ht₁_Icc.2]⟩
      have hm_slab : ι₁ m_i ∈ stripSlab3 0 1 := hMaps_ι₁ hm_Icc
      rw [hPart.2.2] at hm_slab
      obtain ⟨H_i, hHi_mem, hm_cell⟩ := hm_slab
      have hm_slice : m_i ∈ sliceSet H_i := ⟨hm_Icc, hm_cell⟩
      have hne_i : (sliceSet H_i).Nonempty := ⟨m_i, hm_slice⟩
      let a_i : ℝ := sInf (sliceSet H_i)
      let b_i : ℝ := sSup (sliceSet H_i)
      have ha_S₀ : a_i ∈ S₀ := by
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨H_i, List.mem_toFinset.mpr hHi_mem, ?_⟩)
        dsimp only [cellEnds, a_i]
        rw [ite_eq_left hne_i]
        exact Finset.mem_insert_self _ _
      have hb_S₀ : b_i ∈ S₀ := by
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨H_i, List.mem_toFinset.mpr hHi_mem, ?_⟩)
        dsimp only [cellEnds, b_i]
        rw [ite_eq_left hne_i]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hm_ab : m_i ∈ Set.Icc a_i b_i := by
        rwa [← hSlice_eq H_i hne_i]
      have ha_le : a_i ≤ t₀ := by
        by_contra hlt
        exact hGap i hi a_i ha_S₀ ⟨not_le.mp hlt, by dsimp [m_i] at hm_ab; linarith [hm_ab.1]⟩
      have hb_ge : t₁ ≤ b_i := by
        by_contra hlt
        exact hGap i hi b_i hb_S₀ ⟨by dsimp [m_i] at hm_ab; linarith [hm_ab.2], not_le.mp hlt⟩
      have hSub_cell : ∀ t ∈ Set.Icc t₀ t₁, ι₁ t ∈ polyCellSet H_i := by
        intro t ht
        have ht_ab : t ∈ Set.Icc a_i b_i := ⟨le_trans ha_le ht.1, le_trans ht.2 hb_ge⟩
        rw [← hSlice_eq H_i hne_i] at ht_ab
        exact ht_ab.2
      have ht₀_cell : ι₁ t₀ ∈ polyCellSet H_i := hSub_cell t₀ ⟨le_rfl, le_of_lt ht₀₁⟩
      have ht₁_cell : ι₁ t₁ ∈ polyCellSet H_i := hSub_cell t₁ ⟨le_of_lt ht₀₁, le_rfl⟩
      have hcomb_mem : (1 - α) * t₀ + α * t₁ ∈ Set.Icc t₀ t₁ :=
        convex_Icc t₀ t₁ ⟨le_rfl, le_of_lt ht₀₁⟩ ⟨le_of_lt ht₀₁, le_rfl⟩
          (by linarith [hα.2]) hα.1 (by ring)
      have hcomb_cell : ι₁ ((1 - α) * t₀ + α * t₁) ∈ polyCellSet H_i :=
        hSub_cell _ hcomb_mem
      obtain ⟨A_i, hEq_Ai⟩ := hAff H_i hHi_mem
      have hLift_eq : liftStrip2D φ₀ (ι₁ ((1 - α) * t₀ + α * t₁)) =
          (1 - α) • liftStrip2D φ₀ (ι₁ t₀) + α • liftStrip2D φ₀ (ι₁ t₁) := by
        rw [hEq_Ai hcomb_cell, hEq_Ai ht₀_cell, hEq_Ai ht₁_cell,
          hCombo_ι₁ (1 - α) α t₀ t₁ (by ring),
          ← AffineMap.lineMap_apply_module, AffineMap.apply_lineMap,
          AffineMap.lineMap_apply_module]
      refine Prod.ext ?_ ?_
      · exact congrArg (fun v : R3 => v 0) hLift_eq
      · exact congrArg (fun v : R3 => v 1) hLift_eq
    let xs : List ℝ := ts₀.map (fun t => (stripMeridianPt φ₀ t).1)
    let N₀ : ℕ := xs.length
    let D : ℝ := 2 * ((N₀ : ℝ) + 2)
    have hD_pos : 0 < D := by
      dsimp only [D]
      linarith [Nat.cast_nonneg (α := ℝ) N₀]
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    let g : ℕ → ℝ := fun m => 1 / 4 + ((m : ℝ) + 1) / D
    have hInj_g : Function.Injective g := by
      intro m₁ m₂ hEq
      have hdiv : ((m₁ : ℝ) + 1) / D = ((m₂ : ℝ) + 1) / D := by
        dsimp only [g] at hEq
        linarith
      have hnum : (m₁ : ℝ) + 1 = (m₂ : ℝ) + 1 := (div_left_inj' hD_ne).mp hdiv
      have hcast : (m₁ : ℝ) = (m₂ : ℝ) := by linarith
      exact Nat.cast_injective hcast
    let T_cand : Finset ℝ := (Finset.range (N₀ + 1)).image g
    let B_bad : Finset ℝ := xs.toFinset.image (fun x : ℝ => x - (Int.floor x : ℝ))
    have hCard_T : T_cand.card = N₀ + 1 := by
      dsimp only [T_cand]
      rw [Finset.card_image_of_injective _ hInj_g, Finset.card_range]
    have hCard_B : B_bad.card ≤ N₀ := by
      dsimp only [B_bad, N₀]
      exact le_trans Finset.card_image_le (List.toFinset_card_le xs)
    have hCard_lt : B_bad.card < T_cand.card := by omega
    obtain ⟨a_star, ha_in, ha_out⟩ := Finset.exists_mem_notMem_of_card_lt_card hCard_lt
    rcases Finset.mem_image.mp ha_in with ⟨m, hm_range, rfl⟩
    have hm_le : m ≤ N₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_range)
    have hm_real_le : (m : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr hm_le
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hfrac_pos : 0 < ((m : ℝ) + 1) / D := div_pos (by linarith) hD_pos
    have hfrac_lt : ((m : ℝ) + 1) / D < 1 / 2 := by
      rw [div_lt_div_iff₀ hD_pos (by norm_num : (0 : ℝ) < 2)]
      dsimp only [D]
      linarith
    have ha_Ioo : g m ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4) := by
      dsimp only [g]
      exact ⟨by linarith, by linarith⟩
    refine ⟨g m, ts₀, ha_Ioo, hLen2, hFirst, hLast,
      fun i hi => hStrict i (i + 1) (Nat.lt_of_succ_lt hi) hi (Nat.lt_succ_self i),
      hAffSeg, ?_⟩
    intro t ht k hEq
    let x : ℝ := (stripMeridianPt φ₀ t).1
    have hx_xs : x ∈ xs := List.mem_map_of_mem ht
    have hx_eq : x = (k : ℝ) + g m := hEq
    have hfloor : Int.floor x = k := by
      rw [Int.floor_eq_iff, hx_eq]
      exact ⟨by linarith [ha_Ioo.1], by linarith [ha_Ioo.2]⟩
    have hfract : x - (Int.floor x : ℝ) = g m := by
      rw [hfloor, hx_eq]
      ring
    have hmem_bad : g m ∈ B_bad :=
      Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr hx_xs, hfract⟩
    exact ha_out hmem_bad
  · intro φ φ_inv hPL
    obtain ⟨hBnd_φ, _, hLeft_inv, _, hEquiv1, _, hBdry_fix, hPA_φ, _⟩ := hPL
    have hCont_proj : Continuous (fun p : R3 => (p 0, p 1)) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).prodMk
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)
    have hMerid_comp : stripMeridianPt φ = fun t => ((liftStrip2D φ (ι₁ t)) 0, (liftStrip2D φ (ι₁ t)) 1) := by
      funext t
      exact (Prod.mk.eta).symm
    have hCont_merid : ContinuousOn (stripMeridianPt φ) (Set.Icc (0 : ℝ) 1) := by
      rw [hMerid_comp]
      exact hCont_proj.comp_continuousOn (hPA_φ.1.comp hCont_ι₁.continuousOn hMaps_ι₁)
    have hEnd0 : stripMeridianPt φ 0 = (0, -(3 / 16)) := by
      unfold stripMeridianPt
      rw [show -(3 / 16 : ℝ) + (3 / 8) * 0 = -(3 / 16) by ring]
      exact (hBdry_fix 0).1
    have hEnd1 : stripMeridianPt φ 1 = (0, 3 / 16) := by
      unfold stripMeridianPt
      rw [show -(3 / 16 : ℝ) + (3 / 8) * 1 = 3 / 16 by ring]
      exact (hBdry_fix 0).2
    have hInt_bnd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |(stripMeridianPt φ t).2| < 3 / 16 := by
      intro t ht
      let z : ℝ := -(3 / 16) + (3 / 8) * t
      have hz_lo : -(3 / 16 : ℝ) < z := by dsimp [z]; linarith [ht.1]
      have hz_hi : z < 3 / 16 := by dsimp [z]; linarith [ht.2]
      have hz_abs : |z| ≤ 3 / 16 := abs_le.mpr ⟨le_of_lt hz_lo, le_of_lt hz_hi⟩
      have hle : |(φ (0, z)).2| ≤ 3 / 16 := hBnd_φ 0 z hz_abs
      change |(φ (0, z)).2| < 3 / 16
      by_contra hNot
      have hAbsEq : |(φ (0, z)).2| = 3 / 16 := le_antisymm hle (not_lt.mp hNot)
      let θ' : ℝ := (φ (0, z)).1
      rcases le_or_gt 0 (φ (0, z)).2 with hnonneg | hneg
      · have hy : (φ (0, z)).2 = 3 / 16 := by
          rwa [abs_of_nonneg hnonneg] at hAbsEq
        have hEq_φ : φ (0, z) = φ (θ', 3 / 16) := by
          rw [(hBdry_fix θ').2]
          exact Prod.ext rfl hy
        have hPair : ((0 : ℝ), z) = (θ', (3 / 16 : ℝ)) := by
          calc ((0 : ℝ), z) = φ_inv (φ (0, z)) := (hLeft_inv 0 z hz_abs).symm
            _ = φ_inv (φ (θ', 3 / 16)) := by rw [hEq_φ]
            _ = (θ', 3 / 16) := hLeft_inv θ' (3 / 16) (by norm_num)
        have hz_eq : z = 3 / 16 := congrArg Prod.snd hPair
        linarith
      · have hy : (φ (0, z)).2 = -(3 / 16) := by
          rw [abs_of_neg hneg] at hAbsEq
          linarith
        have hEq_φ : φ (0, z) = φ (θ', -(3 / 16)) := by
          rw [(hBdry_fix θ').1]
          exact Prod.ext rfl hy
        have hPair : ((0 : ℝ), z) = (θ', -(3 / 16 : ℝ)) := by
          calc ((0 : ℝ), z) = φ_inv (φ (0, z)) := (hLeft_inv 0 z hz_abs).symm
            _ = φ_inv (φ (θ', -(3 / 16))) := by rw [hEq_φ]
            _ = (θ', -(3 / 16)) := hLeft_inv θ' (-(3 / 16)) (by norm_num)
        have hz_eq : z = -(3 / 16) := congrArg Prod.snd hPair
        linarith
    have hEquivNat : ∀ (n : ℕ) (θ z : ℝ),
        φ (θ + (n : ℝ), z) = ((φ (θ, z)).1 + (n : ℝ), (φ (θ, z)).2) := by
      intro n
      induction n with
      | zero =>
        intro θ z
        simp
      | succ n ih =>
        intro θ z
        rw [show θ + ((n + 1 : ℕ) : ℝ) = (θ + (n : ℝ)) + 1 by push_cast; ring,
          hEquiv1 (θ + (n : ℝ)) z, ih θ z]
        refine Prod.ext ?_ rfl
        dsimp only
        push_cast
        ring
    have hEquivZ : ∀ (m : ℤ) (θ z : ℝ),
        φ (θ + (m : ℝ), z) = ((φ (θ, z)).1 + (m : ℝ), (φ (θ, z)).2) := by
      intro m θ z
      cases m with
      | ofNat n =>
        simpa using hEquivNat n θ z
      | negSucc n =>
        have hStep := hEquivNat (n + 1) (θ + (Int.negSucc n : ℝ)) z
        have hAdd : (θ + (Int.negSucc n : ℝ)) + ((n + 1 : ℕ) : ℝ) = θ := by
          push_cast
          ring
        rw [hAdd] at hStep
        have h1 : (φ (θ, z)).1 = (φ (θ + (Int.negSucc n : ℝ), z)).1 + ((n + 1 : ℕ) : ℝ) := by
          simpa only using congrArg Prod.fst hStep
        have h2 : (φ (θ, z)).2 = (φ (θ + (Int.negSucc n : ℝ), z)).2 := by
          simpa only using congrArg Prod.snd hStep
        refine Prod.ext ?_ h2.symm
        push_cast at h1 ⊢
        linarith
    have hTrans_eq : ∀ (m : ℤ) (t : ℝ),
        tgtTranslatePt φ m t = φ ((m : ℝ), -(3 / 16) + (3 / 8) * t) := by
      intro m t
      unfold tgtTranslatePt stripMeridianPt
      have h := hEquivZ m 0 (-(3 / 16) + (3 / 8) * t)
      rw [zero_add] at h
      exact h.symm
    refine ⟨hCont_merid, hEnd0, hEnd1, hInt_bnd, ?_⟩
    intro m₁ m₂ t₁ t₂ ht₁ ht₂ hEq
    rw [hTrans_eq m₁ t₁, hTrans_eq m₂ t₂] at hEq
    let z₁ : ℝ := -(3 / 16) + (3 / 8) * t₁
    let z₂ : ℝ := -(3 / 16) + (3 / 8) * t₂
    have hz₁ : |z₁| ≤ 3 / 16 := abs_le.mpr ⟨by dsimp [z₁]; linarith [ht₁.1], by dsimp [z₁]; linarith [ht₁.2]⟩
    have hz₂ : |z₂| ≤ 3 / 16 := abs_le.mpr ⟨by dsimp [z₂]; linarith [ht₂.1], by dsimp [z₂]; linarith [ht₂.2]⟩
    have hPair : ((m₁ : ℝ), z₁) = ((m₂ : ℝ), z₂) := by
      calc ((m₁ : ℝ), z₁) = φ_inv (φ ((m₁ : ℝ), z₁)) := (hLeft_inv (m₁ : ℝ) z₁ hz₁).symm
        _ = φ_inv (φ ((m₂ : ℝ), z₂)) := by rw [hEq]
        _ = ((m₂ : ℝ), z₂) := hLeft_inv (m₂ : ℝ) z₂ hz₂
    have hm_eq : m₁ = m₂ := Int.cast_injective (congrArg Prod.fst hPair)
    have hz_eq : z₁ = z₂ := congrArg Prod.snd hPair
    exact ⟨hm_eq, by dsimp [z₁, z₂] at hz_eq; linarith⟩

