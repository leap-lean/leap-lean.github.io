import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part05

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem ssbccp_mitered_cup_bicollar_and_separation : SSBCCP3DPAEngineSpec →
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
      SSBCCPPlugInterface N m S_fam ι_fam bic_fam U_pos U_neg u_N c_in c_out j_a E_N →
      SSBCCPBicollarEvalInterface N m S_fam ι_fam bic_fam U_pos U_neg u_N c_in c_out j_a E_N :=
by
  have hShell :
      (∀ a b c : ℝ,
        (BraidClosure.mkR3 a b c) 0 = a ∧
        (BraidClosure.mkR3 a b c) 1 = b ∧
        (BraidClosure.mkR3 a b c) 2 = c) ∧
      (∀ x : R3, BraidClosure.mkR3 (x 0) (x 1) (x 2) = x) ∧
      (∀ i : Fin 3, Continuous (fun x : R3 => x i)) ∧
      Continuous ssbcTauPlug ∧
      polyCellSet (ssbccpBoxCell 2 1) = ssbcPlugBox ∧
      (interior (polyCellSet (ssbccpBoxCell 2 1))).Nonempty ∧
      ({x : R3 | max (|x 0|) (|x 1|) < 2 ∧ |x 2| < 1} ⊆
        interior (polyCellSet (ssbccpBoxCell 2 1))) ∧
      IsCompact ssbcPlugBox ∧
      IsCompact ssbccpCupPlusSet ∧
      IsCompact ssbccpCupMinusSet ∧
      Continuous reflectZ ∧
      (∀ x : R3, reflectZ (reflectZ x) = x) ∧
      (∀ x : R3, (reflectZ x) 0 = x 0 ∧ (reflectZ x) 1 = x 1 ∧ (reflectZ x) 2 = -(x 2)) ∧
      Set.MapsTo reflectZ ssbcPlugBox ssbcPlugBox ∧
      Set.MapsTo reflectZ ssbccpCupMinusSet ssbccpCupPlusSet ∧
      Set.MapsTo reflectZ ssbccpCupPlusSet ssbccpCupMinusSet ∧
      (∀ y : R3, ssbcTauPlug (reflectZ y) = ssbcTauPlug y) ∧
      (∀ x₀ x₁ : ℝ,
        let r := max (|x₀|) (|x₁|)
        r ∈ Set.Icc (1 : ℝ) 2 →
        let q := ssbccpRhoSym2D x₀ x₁
        max (|q.1|) (|q.2|) = 1 ∧ ssbccpISym2D r q = (x₀, x₁)) ∧
      (∀ r ∈ Set.Icc (1 : ℝ) 2, ∀ q : ℝ × ℝ, max (|q.1|) (|q.2|) = 1 →
        let xy := ssbccpISym2D r q
        max (|xy.1|) (|xy.2|) = r ∧ ssbccpRhoSym2D xy.1 xy.2 = q) ∧
      ContinuousOn (fun p : R3 × ℝ => ssbccpCupPlusFwd p.1 p.2)
        (ssbccpCupPlusSet ×ˢ Set.Icc (-2 : ℝ) 2) ∧
      (∀ x ∈ ssbccpCupPlusSet, ∀ τ ∈ Set.Icc (-2 : ℝ) 2,
        let y := ssbccpCupPlusFwd x τ
        y ∈ ssbcPlugBox ∧
        (3 / 8 : ℝ) ≤ y 2 ∧
        ssbcTauPlug y = τ ∧
        ssbccpCupPlusInv y = (x, τ) ∧
        (τ = 0 → y = x) ∧
        (x 2 < 7 / 8 → y 2 < 7 / 8 ∧ max (|y 0|) (|y 1|) ≤ 13 / 8)) ∧
      (∀ y ∈ ssbcPlugBox, ssbcTauPlug y ∈ Set.Icc (-2 : ℝ) 2 →
        (3 / 8 : ℝ) ≤ |y 2| ∧
        (0 < y 2 →
          (ssbccpCupPlusInv y).1 ∈ ssbccpCupPlusSet ∧
          (ssbccpCupPlusInv y).2 = ssbcTauPlug y ∧
          ssbccpCupPlusFwd (ssbccpCupPlusInv y).1 (ssbccpCupPlusInv y).2 = y)) ∧
      (∀ x ∈ ssbccpCupPlusSet, (3 / 4 : ℝ) ≤ x 2 → ∀ τ ∈ Set.Icc (-2 : ℝ) 2,
        max (|x 0|) (|x 1|) = 3 / 2 ∧
        let q := ssbccpRhoSym2D (x 0) (x 1)
        let xy := ssbccpISym2D (3 / 2 - τ / 16) q
        ssbccpCupPlusFwd x τ = BraidClosure.mkR3 xy.1 xy.2 (x 2)) := by
    have hMk : ∀ a b c : ℝ,
        (BraidClosure.mkR3 a b c) 0 = a ∧
        (BraidClosure.mkR3 a b c) 1 = b ∧
        (BraidClosure.mkR3 a b c) 2 = c := by
      intro a b c
      exact ⟨by simp [BraidClosure.mkR3], by simp [BraidClosure.mkR3], by simp [BraidClosure.mkR3]⟩
    have hMkSelf : ∀ x : R3, BraidClosure.mkR3 (x 0) (x 1) (x 2) = x := by
      intro x
      ext i
      fin_cases i <;> simp [BraidClosure.mkR3]
    have hContCoord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hContMk : ∀ {α : Type} [TopologicalSpace α] {f₀ f₁ f₂ : α → ℝ},
        Continuous f₀ → Continuous f₁ → Continuous f₂ →
        Continuous (fun a => BraidClosure.mkR3 (f₀ a) (f₁ a) (f₂ a)) := by
      intro α _ f₀ f₁ f₂ h0 h1 h2
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i
      · simpa using h0
      · simpa using h1
      · simpa using h2
    have hContOnMk : ∀ {α : Type} [TopologicalSpace α] {s : Set α} {f₀ f₁ f₂ : α → ℝ},
        ContinuousOn f₀ s → ContinuousOn f₁ s → ContinuousOn f₂ s →
        ContinuousOn (fun a => BraidClosure.mkR3 (f₀ a) (f₁ a) (f₂ a)) s := by
      intro α _ s f₀ f₁ f₂ h0 h1 h2
      rw [continuousOn_iff_continuous_domRestrict] at h0 h1 h2 ⊢
      exact hContMk h0 h1 h2
    have hContTau : Continuous ssbcTauPlug := by
      unfold ssbcTauPlug
      exact continuous_const.mul (((hContCoord 2).abs.sub continuous_const).min
        (continuous_const.sub ((hContCoord 0).abs.max (hContCoord 1).abs)))
    have hBoxEq : polyCellSet (ssbccpBoxCell 2 1) = ssbcPlugBox := by
      ext x
      simp only [polyCellSet, ssbccpBoxCell, ssbcPlugBox, Set.mem_ofPred_eq,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
      have h0 := hMk 1 0 0; have h1 := hMk (-1) 0 0
      have h2 := hMk 0 1 0; have h3 := hMk 0 (-1) 0
      have h4 := hMk 0 0 1; have h5 := hMk 0 0 (-1)
      change ((x 0 * (BraidClosure.mkR3 1 0 0) 0 + x 1 * (BraidClosure.mkR3 1 0 0) 1 +
                x 2 * (BraidClosure.mkR3 1 0 0) 2 ≤ 2) ∧
              (x 0 * (BraidClosure.mkR3 (-1) 0 0) 0 + x 1 * (BraidClosure.mkR3 (-1) 0 0) 1 +
                x 2 * (BraidClosure.mkR3 (-1) 0 0) 2 ≤ 2) ∧
              (x 0 * (BraidClosure.mkR3 0 1 0) 0 + x 1 * (BraidClosure.mkR3 0 1 0) 1 +
                x 2 * (BraidClosure.mkR3 0 1 0) 2 ≤ 2) ∧
              (x 0 * (BraidClosure.mkR3 0 (-1) 0) 0 + x 1 * (BraidClosure.mkR3 0 (-1) 0) 1 +
                x 2 * (BraidClosure.mkR3 0 (-1) 0) 2 ≤ 2) ∧
              (x 0 * (BraidClosure.mkR3 0 0 1) 0 + x 1 * (BraidClosure.mkR3 0 0 1) 1 +
                x 2 * (BraidClosure.mkR3 0 0 1) 2 ≤ 1) ∧
              (x 0 * (BraidClosure.mkR3 0 0 (-1)) 0 + x 1 * (BraidClosure.mkR3 0 0 (-1)) 1 +
                x 2 * (BraidClosure.mkR3 0 0 (-1)) 2 ≤ 1)) ↔
             (max (|x 0|) (|x 1|) ≤ 2 ∧ |x 2| ≤ 1)
      rw [h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2,
          h3.1, h3.2.1, h3.2.2, h4.1, h4.2.1, h4.2.2, h5.1, h5.2.1, h5.2.2]
      simp only [max_le_iff, abs_le]
      constructor
      · rintro ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
        exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ⟨by linarith, by linarith⟩⟩
      · rintro ⟨⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩, ⟨h2a, h2b⟩⟩
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hSubInt : {x : R3 | max (|x 0|) (|x 1|) < 2 ∧ |x 2| < 1} ⊆
        interior (polyCellSet (ssbccpBoxCell 2 1)) := by
      rw [hBoxEq]
      refine interior_maximal (fun x hx => ⟨le_of_lt hx.1, le_of_lt hx.2⟩) ?_
      exact (isOpen_lt ((hContCoord 0).abs.max (hContCoord 1).abs) continuous_const).inter
        (isOpen_lt (hContCoord 2).abs continuous_const)
    have hIntNe : (interior (polyCellSet (ssbccpBoxCell 2 1))).Nonempty := by
      refine ⟨0, hSubInt ?_⟩
      have h0 : ∀ i : Fin 3, (0 : R3) i = 0 := fun _ => rfl
      simp only [Set.mem_ofPred_eq, h0, abs_zero, max_self]
      norm_num
    have hCompactCube2 : IsCompact (closedCube3 2) := by
      have hClosed : IsClosed (closedCube3 2) := by
        have hEq : closedCube3 2 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 2} := by
          ext x; simp [closedCube3]
        rw [hEq]
        exact isClosed_iInter fun i => isClosed_le (hContCoord i).abs continuous_const
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 4) hClosed ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      have ha0 : 0 ≤ |x 0| := abs_nonneg _; have ha1 : 0 ≤ |x 1| := abs_nonneg _
      have ha2 : 0 ≤ |x 2| := abs_nonneg _
      have hsq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
      rw [Fin.sum_univ_three] at hsq
      have e0 : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
      have e1 : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
      have e2 : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
      have hn : 0 ≤ ‖x‖ := norm_nonneg x
      nlinarith
    have hCompactPlug : IsCompact ssbcPlugBox := by
      refine IsCompact.of_isClosed_subset hCompactCube2
        ((isClosed_le ((hContCoord 0).abs.max (hContCoord 1).abs) continuous_const).inter
          (isClosed_le (hContCoord 2).abs continuous_const)) ?_
      intro x hx i
      fin_cases i
      · exact le_trans (le_max_left _ _) hx.1
      · exact le_trans (le_max_right _ _) hx.1
      · exact le_trans hx.2 (by norm_num)
    have hClosedLidPos : IsClosed ssbcLidPos :=
      (isClosed_le ((hContCoord 0).abs.max (hContCoord 1).abs) continuous_const).inter
        (isClosed_eq (hContCoord 2) continuous_const)
    have hClosedLidNeg : IsClosed ssbcLidNeg :=
      (isClosed_le ((hContCoord 0).abs.max (hContCoord 1).abs) continuous_const).inter
        (isClosed_eq (hContCoord 2) continuous_const)
    have hClosedCupPlus : IsClosed ssbccpCupPlusSet :=
      hClosedLidPos.union ((isClosed_eq ((hContCoord 0).abs.max (hContCoord 1).abs) continuous_const).inter
        ((isClosed_le continuous_const (hContCoord 2)).inter (isClosed_le (hContCoord 2) continuous_const)))
    have hClosedCupMinus : IsClosed ssbccpCupMinusSet :=
      hClosedLidNeg.union ((isClosed_eq ((hContCoord 0).abs.max (hContCoord 1).abs) continuous_const).inter
        ((isClosed_le continuous_const (hContCoord 2)).inter (isClosed_le (hContCoord 2) continuous_const)))
    have hSubCupPlusPlug : ssbccpCupPlusSet ⊆ ssbcPlugBox := by
      rintro x (⟨hr, hz⟩ | ⟨hr, hz1, hz2⟩)
      · exact ⟨le_trans hr (by norm_num), by rw [hz]; norm_num⟩
      · exact ⟨by linarith, abs_le.mpr ⟨by linarith, hz2⟩⟩
    have hSubCupMinusPlug : ssbccpCupMinusSet ⊆ ssbcPlugBox := by
      rintro x (⟨hr, hz⟩ | ⟨hr, hz1, hz2⟩)
      · exact ⟨le_trans hr (by norm_num), by rw [hz]; norm_num⟩
      · exact ⟨by linarith, abs_le.mpr ⟨hz1, by linarith⟩⟩
    have hCompactCupPlus : IsCompact ssbccpCupPlusSet :=
      IsCompact.of_isClosed_subset hCompactPlug hClosedCupPlus hSubCupPlusPlug
    have hCompactCupMinus : IsCompact ssbccpCupMinusSet :=
      IsCompact.of_isClosed_subset hCompactPlug hClosedCupMinus hSubCupMinusPlug
    have hReflCoord : ∀ x : R3,
        (reflectZ x) 0 = x 0 ∧ (reflectZ x) 1 = x 1 ∧ (reflectZ x) 2 = -(x 2) := by
      intro x
      exact ⟨by simp [reflectZ], by simp [reflectZ], by simp [reflectZ]⟩
    have hReflEqMk : reflectZ = fun x : R3 => BraidClosure.mkR3 (x 0) (x 1) (-(x 2)) := by
      funext x
      ext i
      fin_cases i <;> simp [reflectZ, BraidClosure.mkR3]
    have hContRefl : Continuous reflectZ := by
      rw [hReflEqMk]
      exact hContMk (hContCoord 0) (hContCoord 1) (hContCoord 2).neg
    have hReflInv : ∀ x : R3, reflectZ (reflectZ x) = x := by
      intro x
      ext i
      fin_cases i <;> simp [reflectZ]
    have hReflPlug : Set.MapsTo reflectZ ssbcPlugBox ssbcPlugBox := by
      intro x hx
      have hc := hReflCoord x
      exact ⟨by rw [hc.1, hc.2.1]; exact hx.1, by rw [hc.2.2, abs_neg]; exact hx.2⟩
    have hReflMinusPlus : Set.MapsTo reflectZ ssbccpCupMinusSet ssbccpCupPlusSet := by
      rintro x (⟨hr, hz⟩ | ⟨hr, hz1, hz2⟩)
      · left
        have hc := hReflCoord x
        exact ⟨by rw [hc.1, hc.2.1]; exact hr, by rw [hc.2.2, hz]; ring⟩
      · right
        have hc := hReflCoord x
        exact ⟨by rw [hc.1, hc.2.1]; exact hr, by rw [hc.2.2]; linarith, by rw [hc.2.2]; linarith⟩
    have hReflPlusMinus : Set.MapsTo reflectZ ssbccpCupPlusSet ssbccpCupMinusSet := by
      rintro x (⟨hr, hz⟩ | ⟨hr, hz1, hz2⟩)
      · left
        have hc := hReflCoord x
        exact ⟨by rw [hc.1, hc.2.1]; exact hr, by rw [hc.2.2, hz]⟩
      · right
        have hc := hReflCoord x
        exact ⟨by rw [hc.1, hc.2.1]; exact hr, by rw [hc.2.2]; linarith, by rw [hc.2.2]; linarith⟩
    have hReflTau : ∀ y : R3, ssbcTauPlug (reflectZ y) = ssbcTauPlug y := by
      intro y
      have hc := hReflCoord y
      simp only [ssbcTauPlug, hc.1, hc.2.1, hc.2.2, abs_neg]
    have hYSym1D : ∀ r ∈ Set.Icc (1 : ℝ) 2,
        ssbccpYSym r 1 = r ∧
        ssbccpYSym r (-1) = -r ∧
        (∀ u ∈ Set.Icc (-1 : ℝ) 1,
          |ssbccpYSym r u| ≤ r ∧
          ssbccpEtaSym r (ssbccpYSym r u) = u ∧
          (u < 1 → ssbccpYSym r u < r) ∧
          (-1 < u → -r < ssbccpYSym r u)) ∧
        ssbccpEtaSym r r = 1 ∧
        ssbccpEtaSym r (-r) = -1 ∧
        (∀ y ∈ Set.Icc (-r) r,
          |ssbccpEtaSym r y| ≤ 1 ∧
          ssbccpYSym r (ssbccpEtaSym r y) = y ∧
          (y < r → ssbccpEtaSym r y < 1) ∧
          (-r < y → -1 < ssbccpEtaSym r y)) := by
      rintro r ⟨hr1, hr2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [ssbccpYSym, show (0 : ℝ) ≤ 1 by norm_num, ↓reduceIte]
        have hm : min (2 * (1 : ℝ)) (1 + r - 1) = 1 + r - 1 := min_eq_right (by linarith)
        linarith
      · simp only [ssbccpYSym, show ¬ ((0 : ℝ) ≤ -1) by norm_num, ↓reduceIte]
        have hm : max (2 * (-1 : ℝ)) (-1 - (r - 1)) = -1 - (r - 1) := max_eq_right (by linarith)
        linarith
      · rintro u ⟨hu1, hu2⟩
        by_cases hu0 : 0 ≤ u
        · by_cases hcase : u ≤ r - 1
          · have hy : ssbccpYSym r u = 2 * u := by
              simp only [ssbccpYSym, hu0, ↓reduceIte, min_eq_left_iff]; linarith
            rw [hy]
            refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_, fun hlt => by linarith, fun _ => by linarith⟩
            have hy0 : 0 ≤ 2 * u := by linarith
            simp only [ssbccpEtaSym, hy0, ↓reduceIte]
            have hmax : max (2 * u / 2) (2 * u - (r - 1)) = 2 * u / 2 := max_eq_left (by linarith)
            linarith
          · have hy : ssbccpYSym r u = u + r - 1 := by
              simp only [ssbccpYSym, hu0, ↓reduceIte, min_eq_right_iff]; linarith
            rw [hy]
            refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_, fun hlt => by linarith, fun _ => by linarith⟩
            have hy0 : 0 ≤ u + r - 1 := by linarith
            simp only [ssbccpEtaSym, hy0, ↓reduceIte]
            have hmax : max ((u + r - 1) / 2) (u + r - 1 - (r - 1)) = u + r - 1 - (r - 1) :=
              max_eq_right (by linarith)
            linarith
        · have hu0' : u < 0 := lt_of_not_ge hu0
          by_cases hcase : -(r - 1) ≤ u
          · have hy : ssbccpYSym r u = 2 * u := by
              simp only [ssbccpYSym, hu0, ↓reduceIte, max_eq_left_iff]; linarith
            rw [hy]
            have hy0 : ¬ (0 ≤ 2 * u) := not_le.mpr (by linarith)
            refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_, fun _ => by linarith, fun _ => by linarith⟩
            simp only [ssbccpEtaSym, hy0, ↓reduceIte]
            have hmin : min (2 * u / 2) (2 * u + (r - 1)) = 2 * u / 2 := min_eq_left (by linarith)
            linarith
          · have hy : ssbccpYSym r u = u - (r - 1) := by
              simp only [ssbccpYSym, hu0, ↓reduceIte, max_eq_right_iff]; linarith
            rw [hy]
            have hy0 : ¬ (0 ≤ u - (r - 1)) := not_le.mpr (by linarith)
            refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_, fun _ => by linarith, fun hgt => by linarith⟩
            simp only [ssbccpEtaSym, hy0, ↓reduceIte]
            have hmin : min ((u - (r - 1)) / 2) (u - (r - 1) + (r - 1)) = u - (r - 1) + (r - 1) :=
              min_eq_right (by linarith)
            linarith
      · have hr0 : 0 ≤ r := by linarith
        simp only [ssbccpEtaSym, hr0, ↓reduceIte]
        have hmax : max (r / 2) (r - (r - 1)) = r - (r - 1) := max_eq_right (by linarith)
        linarith
      · have hr0 : ¬ (0 ≤ -r) := not_le.mpr (by linarith)
        simp only [ssbccpEtaSym, hr0, ↓reduceIte]
        have hmin : min (-r / 2) (-r + (r - 1)) = -r + (r - 1) := min_eq_right (by linarith)
        linarith
      · rintro y ⟨hy1, hy2⟩
        by_cases hy0 : 0 ≤ y
        · by_cases hcase : y ≤ 2 * (r - 1)
          · have he : ssbccpEtaSym r y = y / 2 := by
              simp only [ssbccpEtaSym, hy0, ↓reduceIte, max_eq_left_iff]; linarith
            rw [he]
            have he0 : 0 ≤ y / 2 := by linarith
            refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_, fun hlt => by linarith, fun _ => by linarith⟩
            simp only [ssbccpYSym, he0, ↓reduceIte]
            have hmin : min (2 * (y / 2)) (y / 2 + r - 1) = 2 * (y / 2) := min_eq_left (by linarith)
            linarith
          · have he : ssbccpEtaSym r y = y - (r - 1) := by
              simp only [ssbccpEtaSym, hy0, ↓reduceIte, max_eq_right_iff]; linarith
            rw [he]
            have he0 : 0 ≤ y - (r - 1) := by linarith
            refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_, fun hlt => by linarith, fun _ => by linarith⟩
            simp only [ssbccpYSym, he0, ↓reduceIte]
            have hmin : min (2 * (y - (r - 1))) (y - (r - 1) + r - 1) = y - (r - 1) + r - 1 :=
              min_eq_right (by linarith)
            linarith
        · have hy0' : y < 0 := lt_of_not_ge hy0
          by_cases hcase : -2 * (r - 1) ≤ y
          · have he : ssbccpEtaSym r y = y / 2 := by
              simp only [ssbccpEtaSym, hy0, ↓reduceIte, min_eq_left_iff]; linarith
            rw [he]
            have he0 : ¬ (0 ≤ y / 2) := not_le.mpr (by linarith)
            refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_, fun _ => by linarith, fun hgt => by linarith⟩
            simp only [ssbccpYSym, he0, ↓reduceIte]
            have hmax : max (2 * (y / 2)) (y / 2 - (r - 1)) = 2 * (y / 2) := max_eq_left (by linarith)
            linarith
          · have he : ssbccpEtaSym r y = y + (r - 1) := by
              simp only [ssbccpEtaSym, hy0, ↓reduceIte, min_eq_right_iff]; linarith
            rw [he]
            have he0 : ¬ (0 ≤ y + (r - 1)) := not_le.mpr (by linarith)
            refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_, fun _ => by linarith, fun hgt => by linarith⟩
            simp only [ssbccpYSym, he0, ↓reduceIte]
            have hmax : max (2 * (y + (r - 1))) (y + (r - 1) - (r - 1)) = y + (r - 1) - (r - 1) :=
              max_eq_right (by linarith)
            linarith
    have hRhoI : ∀ x₀ x₁ : ℝ,
        let r := max (|x₀|) (|x₁|)
        r ∈ Set.Icc (1 : ℝ) 2 →
        let q := ssbccpRhoSym2D x₀ x₁
        max (|q.1|) (|q.2|) = 1 ∧ ssbccpISym2D r q = (x₀, x₁) := by
      intro x₀ x₁ r hr
      have h1D := hYSym1D r hr
      have hx₀ : x₀ ∈ Set.Icc (-r) r := abs_le.mp (le_max_left _ _)
      have hx₁ : x₁ ∈ Set.Icc (-r) r := abs_le.mp (le_max_right _ _)
      dsimp only [ssbccpRhoSym2D]
      change max (|(if x₀ = r then (1, ssbccpEtaSym r x₁)
          else if x₁ = r then (ssbccpEtaSym r x₀, 1)
          else if -x₀ = r then (-1, ssbccpEtaSym r x₁)
          else (ssbccpEtaSym r x₀, -1)).1|)
        (|(if x₀ = r then (1, ssbccpEtaSym r x₁)
          else if x₁ = r then (ssbccpEtaSym r x₀, 1)
          else if -x₀ = r then (-1, ssbccpEtaSym r x₁)
          else (ssbccpEtaSym r x₀, -1)).2|) = 1 ∧
        ssbccpISym2D r (if x₀ = r then (1, ssbccpEtaSym r x₁)
          else if x₁ = r then (ssbccpEtaSym r x₀, 1)
          else if -x₀ = r then (-1, ssbccpEtaSym r x₁)
          else (ssbccpEtaSym r x₀, -1)) = (x₀, x₁)
      by_cases hE : x₀ = r
      · simp only [hE, ↓reduceIte]
        have he1 := h1D.2.2.2.2.2 x₁ hx₁
        have hm : max (|(1 : ℝ)|) (|ssbccpEtaSym r x₁|) = 1 := by
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 1), max_eq_left he1.1]
        exact ⟨hm, by simp only [ssbccpISym2D, ↓reduceIte, he1.2.1]⟩
      · by_cases hN : x₁ = r
        · simp only [hE, hN, ↓reduceIte]
          have hx₀_lt : x₀ < r := lt_of_le_of_ne hx₀.2 hE
          have he0 := h1D.2.2.2.2.2 x₀ hx₀
          have hlt1 : ssbccpEtaSym r x₀ < 1 := he0.2.2.1 hx₀_lt
          have hm : max (|ssbccpEtaSym r x₀|) (|(1 : ℝ)|) = 1 := by
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 1), max_eq_right he0.1]
          exact ⟨hm, by simp only [ssbccpISym2D, ne_of_lt hlt1, ↓reduceIte, he0.2.1]⟩
        · by_cases hW : -x₀ = r
          · simp only [hE, hN, hW, ↓reduceIte]
            have hx₁_lt : x₁ < r := lt_of_le_of_ne hx₁.2 hN
            have he1 := h1D.2.2.2.2.2 x₁ hx₁
            have hlt1 : ssbccpEtaSym r x₁ < 1 := he1.2.2.1 hx₁_lt
            have hm : max (|(-1 : ℝ)|) (|ssbccpEtaSym r x₁|) = 1 := by
              rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1), max_eq_left he1.1]
            refine ⟨hm, ?_⟩
            simp only [ssbccpISym2D, show (-1 : ℝ) ≠ 1 by norm_num, ne_of_lt hlt1, ↓reduceIte, he1.2.1]
            exact Prod.ext (by linarith) rfl
          · simp only [hE, hN, hW, ↓reduceIte]
            have hS : -x₁ = r := by
              rcases max_choice (|x₀|) (|x₁|) with hm0 | hm1
              · exfalso
                have hEq : |x₀| = r := hm0.symm
                rcases abs_cases x₀ with ⟨h, _⟩ | ⟨h, _⟩
                · exact hE (by linarith)
                · exact hW (by linarith)
              · have hEq : |x₁| = r := hm1.symm
                rcases abs_cases x₁ with ⟨h, _⟩ | ⟨h, _⟩
                · exfalso; exact hN (by linarith)
                · linarith
            have hx₀_lt : x₀ < r := lt_of_le_of_ne hx₀.2 hE
            have hx₀_gt : -r < x₀ := lt_of_le_of_ne hx₀.1 (fun h => hW (by linarith))
            have he0 := h1D.2.2.2.2.2 x₀ hx₀
            have hlt1 : ssbccpEtaSym r x₀ < 1 := he0.2.2.1 hx₀_lt
            have hgt1 : -1 < ssbccpEtaSym r x₀ := he0.2.2.2 hx₀_gt
            have hm : max (|ssbccpEtaSym r x₀|) (|(-1 : ℝ)|) = 1 := by
              rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1), max_eq_right he0.1]
            refine ⟨hm, ?_⟩
            simp only [ssbccpISym2D, ne_of_lt hlt1, show (-1 : ℝ) ≠ 1 by norm_num,
              ne_of_gt hgt1, ↓reduceIte, he0.2.1]
            exact Prod.ext rfl (by linarith)
    have hIRho : ∀ r ∈ Set.Icc (1 : ℝ) 2, ∀ q : ℝ × ℝ, max (|q.1|) (|q.2|) = 1 →
        let xy := ssbccpISym2D r q
        max (|xy.1|) (|xy.2|) = r ∧ ssbccpRhoSym2D xy.1 xy.2 = q := by
      intro r hr q hq
      have h1D := hYSym1D r hr
      have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
      have hq1 : q.1 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (le_trans (le_max_left _ _) (le_of_eq hq))
      have hq2 : q.2 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (le_trans (le_max_right _ _) (le_of_eq hq))
      dsimp only [ssbccpISym2D]
      by_cases h1 : q.1 = 1
      · simp only [h1, ↓reduceIte]
        have hy2 := h1D.2.2.1 q.2 hq2
        have hm : max (|r|) (|ssbccpYSym r q.2|) = r := by
          rw [abs_of_pos hr_pos, max_eq_left hy2.1]
        refine ⟨hm, ?_⟩
        unfold ssbccpRhoSym2D
        simp only [hm, ↓reduceIte, hy2.2.1]
        exact Prod.ext h1.symm rfl
      · by_cases h2 : q.2 = 1
        · simp only [h1, h2, ↓reduceIte]
          have hq1_lt : q.1 < 1 := lt_of_le_of_ne hq1.2 h1
          have hy1 := h1D.2.2.1 q.1 hq1
          have hlt_r : ssbccpYSym r q.1 < r := hy1.2.2.1 hq1_lt
          have hm : max (|ssbccpYSym r q.1|) (|r|) = r := by
            rw [abs_of_pos hr_pos, max_eq_right hy1.1]
          refine ⟨hm, ?_⟩
          unfold ssbccpRhoSym2D
          simp only [hm, ne_of_lt hlt_r, ↓reduceIte, hy1.2.1]
          exact Prod.ext rfl h2.symm
        · by_cases h3 : q.1 = -1
          · rw [if_neg h1, if_neg h2, if_pos h3]
            dsimp only
            have hq2_lt : q.2 < 1 := lt_of_le_of_ne hq2.2 h2
            have hy2 := h1D.2.2.1 q.2 hq2
            have hlt_r : ssbccpYSym r q.2 < r := hy2.2.2.1 hq2_lt
            have hm : max (|-r|) (|ssbccpYSym r q.2|) = r := by
              rw [abs_neg, abs_of_pos hr_pos, max_eq_left hy2.1]
            refine ⟨hm, ?_⟩
            unfold ssbccpRhoSym2D
            simp only [hm, show -r ≠ r by linarith, ne_of_lt hlt_r, neg_neg, ↓reduceIte, hy2.2.1]
            exact Prod.ext h3.symm rfl
          · simp only [h1, h2, h3, ↓reduceIte]
            have h4 : q.2 = -1 := by
              rcases max_choice (|q.1|) (|q.2|) with hm1 | hm2
              · exfalso
                have hEq : |q.1| = 1 := hm1.symm.trans hq
                rcases abs_cases q.1 with ⟨h, _⟩ | ⟨h, _⟩
                · exact h1 (by linarith)
                · exact h3 (by linarith)
              · have hEq : |q.2| = 1 := hm2.symm.trans hq
                rcases abs_cases q.2 with ⟨h, _⟩ | ⟨h, _⟩
                · exfalso; exact h2 (by linarith)
                · linarith
            have hq1_lt : q.1 < 1 := lt_of_le_of_ne hq1.2 h1
            have hq1_gt : -1 < q.1 := lt_of_le_of_ne hq1.1 (Ne.symm h3)
            have hy1 := h1D.2.2.1 q.1 hq1
            have hlt_r : ssbccpYSym r q.1 < r := hy1.2.2.1 hq1_lt
            have hgt_r : -r < ssbccpYSym r q.1 := hy1.2.2.2 hq1_gt
            have hm : max (|ssbccpYSym r q.1|) (|-r|) = r := by
              rw [abs_neg, abs_of_pos hr_pos, max_eq_right hy1.1]
            refine ⟨hm, ?_⟩
            unfold ssbccpRhoSym2D
            simp only [hm, ne_of_lt hlt_r, show -r ≠ r by linarith,
              show -ssbccpYSym r q.1 ≠ r by linarith, ↓reduceIte, hy1.2.1]
            exact Prod.ext rfl h4.symm
    have hContYSym : ContinuousOn (fun p : ℝ × ℝ => ssbccpYSym p.1 p.2)
        ({p : ℝ × ℝ | 1 ≤ p.1}) := by
      let S_pos : Set (ℝ × ℝ) := {p | 1 ≤ p.1 ∧ 0 ≤ p.2}
      let S_neg : Set (ℝ × ℝ) := {p | 1 ≤ p.1 ∧ p.2 ≤ 0}
      have hUnion : {p : ℝ × ℝ | 1 ≤ p.1} = S_pos ∪ S_neg := by
        ext p; simp only [S_pos, S_neg, Set.mem_ofPred_eq, Set.mem_union]
        exact ⟨fun h => (le_total 0 p.2).imp (fun h0 => ⟨h, h0⟩) (fun h0 => ⟨h, h0⟩),
          fun h => h.elim And.left And.left⟩
      rw [hUnion]
      refine ContinuousOn.union_of_isClosed ?_ ?_
        ((isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_const continuous_snd))
        ((isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_snd continuous_const))
      · refine ((show Continuous (fun p : ℝ × ℝ => min (2 * p.2) (p.2 + p.1 - 1)) from
            (continuous_const.mul continuous_snd).min
              ((continuous_snd.add continuous_fst).sub continuous_const)).continuousOn).congr ?_
        rintro ⟨r, u⟩ ⟨_, hu⟩
        simp only [ssbccpYSym, hu, ↓reduceIte]
      · refine ((show Continuous (fun p : ℝ × ℝ => max (2 * p.2) (p.2 - (p.1 - 1))) from
            (continuous_const.mul continuous_snd).max
              (continuous_snd.sub (continuous_fst.sub continuous_const))).continuousOn).congr ?_
        rintro ⟨r, u⟩ ⟨hr, hu⟩
        by_cases hu0 : 0 ≤ u
        · have hu_eq : u = 0 := le_antisymm hu hu0
          subst hu_eq
          simp only [ssbccpYSym, le_refl, ↓reduceIte, mul_zero, zero_add, zero_sub,
            min_eq_left (by linarith : (0 : ℝ) ≤ r - 1), max_eq_left (by linarith : -(r - 1) ≤ (0 : ℝ))]
        · simp only [ssbccpYSym, hu0, ↓reduceIte]
    have hContEtaSym : ContinuousOn (fun p : ℝ × ℝ => ssbccpEtaSym p.1 p.2)
        ({p : ℝ × ℝ | 1 ≤ p.1}) := by
      let S_pos : Set (ℝ × ℝ) := {p | 1 ≤ p.1 ∧ 0 ≤ p.2}
      let S_neg : Set (ℝ × ℝ) := {p | 1 ≤ p.1 ∧ p.2 ≤ 0}
      have hUnion : {p : ℝ × ℝ | 1 ≤ p.1} = S_pos ∪ S_neg := by
        ext p; simp only [S_pos, S_neg, Set.mem_ofPred_eq, Set.mem_union]
        exact ⟨fun h => (le_total 0 p.2).imp (fun h0 => ⟨h, h0⟩) (fun h0 => ⟨h, h0⟩),
          fun h => h.elim And.left And.left⟩
      rw [hUnion]
      refine ContinuousOn.union_of_isClosed ?_ ?_
        ((isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_const continuous_snd))
        ((isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_snd continuous_const))
      · refine ((show Continuous (fun p : ℝ × ℝ => max (p.2 / 2) (p.2 - (p.1 - 1))) from
            (continuous_snd.div_const 2).max
              (continuous_snd.sub (continuous_fst.sub continuous_const))).continuousOn).congr ?_
        rintro ⟨r, y⟩ ⟨_, hy⟩
        simp only [ssbccpEtaSym, hy, ↓reduceIte]
      · refine ((show Continuous (fun p : ℝ × ℝ => min (p.2 / 2) (p.2 + (p.1 - 1))) from
            (continuous_snd.div_const 2).min
              (continuous_snd.add (continuous_fst.sub continuous_const))).continuousOn).congr ?_
        rintro ⟨r, y⟩ ⟨hr, hy⟩
        by_cases hy0 : 0 ≤ y
        · have hy_eq : y = 0 := le_antisymm hy hy0
          subst hy_eq
          simp only [ssbccpEtaSym, le_refl, ↓reduceIte, zero_div, zero_sub, zero_add,
            max_eq_left (by linarith : -(r - 1) ≤ (0 : ℝ)), min_eq_left (by linarith : (0 : ℝ) ≤ r - 1)]
        · simp only [ssbccpEtaSym, hy0, ↓reduceIte]
    have hContRho2D : ContinuousOn (fun p : ℝ × ℝ => ssbccpRhoSym2D p.1 p.2)
        {p : ℝ × ℝ | max (|p.1|) (|p.2|) ∈ Set.Icc (1 : ℝ) 2} := by
      let A12 : Set (ℝ × ℝ) := {p | max (|p.1|) (|p.2|) ∈ Set.Icc (1 : ℝ) 2}
      have hClA : IsClosed A12 :=
        (isClosed_le continuous_const (continuous_fst.abs.max continuous_snd.abs)).inter
          (isClosed_le (continuous_fst.abs.max continuous_snd.abs) continuous_const)
      let QE : Set (ℝ × ℝ) := {p ∈ A12 | |p.2| ≤ p.1}
      let QN : Set (ℝ × ℝ) := {p ∈ A12 | |p.1| ≤ p.2}
      let QW : Set (ℝ × ℝ) := {p ∈ A12 | |p.2| ≤ -p.1}
      let QS : Set (ℝ × ℝ) := {p ∈ A12 | |p.1| ≤ -p.2}
      have hClE : IsClosed QE := hClA.inter (isClosed_le continuous_snd.abs continuous_fst)
      have hClN : IsClosed QN := hClA.inter (isClosed_le continuous_fst.abs continuous_snd)
      have hClW : IsClosed QW := hClA.inter (isClosed_le continuous_snd.abs continuous_fst.neg)
      have hClS : IsClosed QS := hClA.inter (isClosed_le continuous_fst.abs continuous_snd.neg)
      have hCov : A12 = ((QE ∪ QN) ∪ QW) ∪ QS := by
        ext p
        simp only [QE, QN, QW, QS, Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · intro hp
          rcases le_total (|p.1|) (|p.2|) with h12 | h21
          · rcases abs_cases p.2 with ⟨_, hpos⟩ | ⟨_, hneg⟩
            · left; left; right; exact ⟨hp, by linarith⟩
            · right; exact ⟨hp, by linarith⟩
          · rcases abs_cases p.1 with ⟨_, hpos⟩ | ⟨_, hneg⟩
            · left; left; left; exact ⟨hp, by linarith⟩
            · left; right; exact ⟨hp, by linarith⟩
        · rintro (((h | h) | h) | h) <;> exact h.1
      have hContR : Continuous (fun p : ℝ × ℝ => max (|p.1|) (|p.2|)) :=
        continuous_fst.abs.max continuous_snd.abs
      have hSubR : ∀ p ∈ A12, (max (|p.1|) (|p.2|), p.1) ∈ {q : ℝ × ℝ | 1 ≤ q.1} ∧
          (max (|p.1|) (|p.2|), p.2) ∈ {q : ℝ × ℝ | 1 ≤ q.1} :=
        fun p hp => ⟨hp.1, hp.1⟩
      have hCE : ContinuousOn (fun p : ℝ × ℝ => ssbccpRhoSym2D p.1 p.2) QE := by
        refine ((continuousOn_const (c := (1 : ℝ))).prodMk
          (hContEtaSym.comp (hContR.prodMk continuous_snd).continuousOn
            (fun p hp => (hSubR p hp.1).2))).congr ?_
        rintro ⟨x₀, x₁⟩ ⟨hp, hle⟩
        dsimp only [Function.comp_apply] at *
        have hx0_nonneg : 0 ≤ x₀ := le_trans (abs_nonneg _) hle
        have hr : max (|x₀|) (|x₁|) = x₀ := by rw [abs_of_nonneg hx0_nonneg, max_eq_left hle]
        unfold ssbccpRhoSym2D
        rw [hr, if_pos rfl]
      have hCN : ContinuousOn (fun p : ℝ × ℝ => ssbccpRhoSym2D p.1 p.2) QN := by
        refine ((hContEtaSym.comp (hContR.prodMk continuous_fst).continuousOn
            (fun p hp => (hSubR p hp.1).1)).prodMk (continuousOn_const (c := (1 : ℝ)))).congr ?_
        rintro ⟨x₀, x₁⟩ ⟨hp, hle⟩
        dsimp only [Function.comp_apply] at *
        have hx1_nonneg : 0 ≤ x₁ := le_trans (abs_nonneg _) hle
        have hr : max (|x₀|) (|x₁|) = x₁ := by rw [abs_of_nonneg hx1_nonneg, max_eq_right hle]
        have h1D := hYSym1D x₁ (hr ▸ hp)
        unfold ssbccpRhoSym2D
        rw [hr]
        by_cases hx0 : x₀ = x₁
        · rw [if_pos hx0, hx0, h1D.2.2.2.1]
        · rw [if_neg hx0, if_pos rfl]
      have hCW : ContinuousOn (fun p : ℝ × ℝ => ssbccpRhoSym2D p.1 p.2) QW := by
        refine ((continuousOn_const (c := (-1 : ℝ))).prodMk
          (hContEtaSym.comp (hContR.prodMk continuous_snd).continuousOn
            (fun p hp => (hSubR p hp.1).2))).congr ?_
        rintro ⟨x₀, x₁⟩ ⟨hp, hle⟩
        dsimp only [Function.comp_apply] at *
        have hx0_nonpos : x₀ ≤ 0 := by linarith [abs_nonneg x₁]
        have hr : max (|x₀|) (|x₁|) = -x₀ := by rw [abs_of_nonpos hx0_nonpos, max_eq_left hle]
        have hr_pos : 1 ≤ -x₀ := hr ▸ hp.1
        have h1D := hYSym1D (-x₀) (hr ▸ hp)
        unfold ssbccpRhoSym2D
        rw [hr, if_neg (by linarith : x₀ ≠ -x₀)]
        by_cases hx1 : x₁ = -x₀
        · rw [if_pos hx1, hx1, h1D.2.2.2.1]
          have he_neg : ssbccpEtaSym (-x₀) x₀ = -1 := by
            simpa [neg_neg] using h1D.2.2.2.2.1
          rw [he_neg]
        · rw [if_neg hx1, if_pos rfl]
      have hCS : ContinuousOn (fun p : ℝ × ℝ => ssbccpRhoSym2D p.1 p.2) QS := by
        refine ((hContEtaSym.comp (hContR.prodMk continuous_fst).continuousOn
            (fun p hp => (hSubR p hp.1).1)).prodMk (continuousOn_const (c := (-1 : ℝ)))).congr ?_
        rintro ⟨x₀, x₁⟩ ⟨hp, hle⟩
        dsimp only [Function.comp_apply] at *
        have hx1_nonpos : x₁ ≤ 0 := by linarith [abs_nonneg x₀]
        have hr : max (|x₀|) (|x₁|) = -x₁ := by rw [abs_of_nonpos hx1_nonpos, max_eq_right hle]
        have hr_pos : 1 ≤ -x₁ := hr ▸ hp.1
        have h1D := hYSym1D (-x₁) (hr ▸ hp)
        unfold ssbccpRhoSym2D
        rw [hr]
        by_cases hx0 : x₀ = -x₁
        · rw [if_pos hx0, hx0, h1D.2.2.2.1]
          have he_neg : ssbccpEtaSym (-x₁) x₁ = -1 := by
            simpa [neg_neg] using h1D.2.2.2.2.1
          rw [he_neg]
        · rw [if_neg hx0, if_neg (by linarith : x₁ ≠ -x₁)]
          by_cases hx0' : -x₀ = -x₁
          · rw [if_pos hx0']
            have hx0_eq : x₀ = x₁ := by linarith
            subst hx0_eq
            have he_neg : ssbccpEtaSym (-x₀) x₀ = -1 := by
              simpa [neg_neg] using h1D.2.2.2.2.1
            rw [he_neg]
          · rw [if_neg hx0']
      change ContinuousOn _ A12
      rw [hCov]
      exact ((hCE.union_of_isClosed hCN hClE hClN).union_of_isClosed hCW (hClE.union hClN) hClW).union_of_isClosed
        hCS ((hClE.union hClN).union hClW) hClS
    have hContI2D : ContinuousOn (fun rq : ℝ × (ℝ × ℝ) => ssbccpISym2D rq.1 rq.2)
        (Set.Icc (1 : ℝ) 2 ×ˢ {q : ℝ × ℝ | max (|q.1|) (|q.2|) = 1}) := by
      let D0 : Set (ℝ × (ℝ × ℝ)) := Set.Icc (1 : ℝ) 2 ×ˢ {q : ℝ × ℝ | max (|q.1|) (|q.2|) = 1}
      have hClD0 : IsClosed D0 := isClosed_Icc.prod
        (isClosed_eq (continuous_fst.abs.max continuous_snd.abs) continuous_const)
      let DE : Set (ℝ × (ℝ × ℝ)) := {rq ∈ D0 | rq.2.1 = 1}
      let DN : Set (ℝ × (ℝ × ℝ)) := {rq ∈ D0 | rq.2.2 = 1}
      let DW : Set (ℝ × (ℝ × ℝ)) := {rq ∈ D0 | rq.2.1 = -1}
      let DS : Set (ℝ × (ℝ × ℝ)) := {rq ∈ D0 | rq.2.2 = -1}
      have hClDE : IsClosed DE := hClD0.inter (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const)
      have hClDN : IsClosed DN := hClD0.inter (isClosed_eq (continuous_snd.comp continuous_snd) continuous_const)
      have hClDW : IsClosed DW := hClD0.inter (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const)
      have hClDS : IsClosed DS := hClD0.inter (isClosed_eq (continuous_snd.comp continuous_snd) continuous_const)
      have hCov : D0 = ((DE ∪ DN) ∪ DW) ∪ DS := by
        ext ⟨r, q⟩
        simp only [DE, DN, DW, DS, Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · intro h
          have hq : max (|q.1|) (|q.2|) = 1 := h.2
          rcases max_choice (|q.1|) (|q.2|) with hm1 | hm2
          · have ha : |q.1| = 1 := hm1.symm.trans hq
            rcases abs_cases q.1 with ⟨he, _⟩ | ⟨he, _⟩
            · left; left; left; exact ⟨h, by linarith⟩
            · left; right; exact ⟨h, by linarith⟩
          · have ha : |q.2| = 1 := hm2.symm.trans hq
            rcases abs_cases q.2 with ⟨he, _⟩ | ⟨he, _⟩
            · left; left; right; exact ⟨h, by linarith⟩
            · right; exact ⟨h, by linarith⟩
        · rintro (((h | h) | h) | h) <;> exact h.1
      have hCE : ContinuousOn (fun rq : ℝ × (ℝ × ℝ) => ssbccpISym2D rq.1 rq.2) DE := by
        refine (continuous_fst.continuousOn.prodMk
          (hContYSym.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
            (fun rq hrq => hrq.1.1.1))).congr ?_
        rintro ⟨r, q⟩ ⟨_, hq1⟩
        dsimp only [Function.comp_apply] at *
        simp only [ssbccpISym2D, hq1, ↓reduceIte]
      have hCN : ContinuousOn (fun rq : ℝ × (ℝ × ℝ) => ssbccpISym2D rq.1 rq.2) DN := by
        refine ((hContYSym.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
            (fun rq hrq => hrq.1.1.1)).prodMk continuous_fst.continuousOn).congr ?_
        rintro ⟨r, q⟩ ⟨⟨hr, _⟩, hq2⟩
        dsimp only [Function.comp_apply] at *
        have h1D := hYSym1D r hr
        unfold ssbccpISym2D
        by_cases hq1 : q.1 = 1
        · rw [if_pos hq1, hq1, hq2, h1D.1]
        · rw [if_neg hq1, if_pos hq2]
      have hCW : ContinuousOn (fun rq : ℝ × (ℝ × ℝ) => ssbccpISym2D rq.1 rq.2) DW := by
        refine (continuous_fst.neg.continuousOn.prodMk
          (hContYSym.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
            (fun rq hrq => hrq.1.1.1))).congr ?_
        rintro ⟨r, q⟩ ⟨⟨hr, _⟩, hq1⟩
        dsimp only [Function.comp_apply, Pi.neg_apply] at *
        have h1D := hYSym1D r hr
        unfold ssbccpISym2D
        rw [if_neg (by linarith : q.1 ≠ 1)]
        by_cases hq2 : q.2 = 1
        · rw [if_pos hq2, hq1, hq2, h1D.2.1, h1D.1]
        · rw [if_neg hq2, if_pos hq1]
      have hCS : ContinuousOn (fun rq : ℝ × (ℝ × ℝ) => ssbccpISym2D rq.1 rq.2) DS := by
        refine ((hContYSym.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
            (fun rq hrq => hrq.1.1.1)).prodMk continuous_fst.neg.continuousOn).congr ?_
        rintro ⟨r, q⟩ ⟨⟨hr, _⟩, hq2⟩
        dsimp only [Function.comp_apply, Pi.neg_apply] at *
        have h1D := hYSym1D r hr
        unfold ssbccpISym2D
        by_cases hq1 : q.1 = 1
        · rw [if_pos hq1, hq1, hq2, h1D.1, h1D.2.1]
        · rw [if_neg hq1, if_neg (by linarith : q.2 ≠ 1)]
          by_cases hq1' : q.1 = -1
          · rw [if_pos hq1', hq1', hq2, h1D.2.1]
          · rw [if_neg hq1']
      change ContinuousOn _ D0
      rw [hCov]
      exact ((hCE.union_of_isClosed hCN hClDE hClDN).union_of_isClosed hCW (hClDE.union hClDN) hClDW).union_of_isClosed
        hCS ((hClDE.union hClDN).union hClDW) hClDS
    clear hYSym1D hContYSym hContEtaSym
    have hRLidProps : ∀ tp ∈ Set.Icc (-1 : ℝ) 1,
        ssbccpRLid 1 tp = 1 ∧
        ssbccpRLid (3 / 2) tp = 3 / 2 - tp / 8 ∧
        (∀ r ∈ Set.Icc (1 : ℝ) (3 / 2),
          ssbccpRLid r tp ∈ Set.Icc (1 : ℝ) (3 / 2 - tp / 8) ∧
          (1 < r → 1 < ssbccpRLid r tp) ∧
          ssbccpRLidInv (ssbccpRLid r tp) tp = r) ∧
        (∀ rp : ℝ, 1 < rp → rp ≤ 3 / 2 - tp / 8 →
          1 < ssbccpRLidInv rp tp ∧ ssbccpRLidInv rp tp ≤ 3 / 2 ∧
          ssbccpRLid (ssbccpRLidInv rp tp) tp = rp) := by
      rintro tp ⟨htp1, htp2⟩
      by_cases htp0 : 0 ≤ tp
      · refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [ssbccpRLid, htp0, ↓reduceIte]
          have h : max (1 - tp / 8) ((1 + 1) / 2) = (1 + 1) / 2 := max_eq_right (by linarith)
          linarith
        · simp only [ssbccpRLid, htp0, ↓reduceIte, max_eq_left_iff]; linarith
        · rintro r ⟨hr1, hr2⟩
          by_cases hcase : 1 + tp / 4 ≤ r
          · have heq : ssbccpRLid r tp = r - tp / 8 := by
              simp only [ssbccpRLid, htp0, ↓reduceIte, max_eq_left_iff]; linarith
            rw [heq]
            refine ⟨⟨by linarith, by linarith⟩, fun _ => by linarith, ?_⟩
            simp only [ssbccpRLidInv, htp0, ↓reduceIte]
            have hm : min (r - tp / 8 + tp / 8) (2 * (r - tp / 8) - 1) = r - tp / 8 + tp / 8 :=
              min_eq_left (by linarith)
            linarith
          · have heq : ssbccpRLid r tp = (r + 1) / 2 := by
              simp only [ssbccpRLid, htp0, ↓reduceIte, max_eq_right_iff]; linarith
            rw [heq]
            refine ⟨⟨by linarith, by linarith⟩, fun hgt => by linarith, ?_⟩
            simp only [ssbccpRLidInv, htp0, ↓reduceIte]
            have hm : min ((r + 1) / 2 + tp / 8) (2 * ((r + 1) / 2) - 1) = 2 * ((r + 1) / 2) - 1 :=
              min_eq_right (by linarith)
            linarith
        · intro rp hrp1 hrp2
          by_cases hcase : 1 + tp / 8 ≤ rp
          · have heq : ssbccpRLidInv rp tp = rp + tp / 8 := by
              simp only [ssbccpRLidInv, htp0, ↓reduceIte, min_eq_left_iff]; linarith
            rw [heq]
            refine ⟨by linarith, by linarith, ?_⟩
            simp only [ssbccpRLid, htp0, ↓reduceIte]
            have hm : max (rp + tp / 8 - tp / 8) ((rp + tp / 8 + 1) / 2) = rp + tp / 8 - tp / 8 :=
              max_eq_left (by linarith)
            linarith
          · have heq : ssbccpRLidInv rp tp = 2 * rp - 1 := by
              simp only [ssbccpRLidInv, htp0, ↓reduceIte, min_eq_right_iff]; linarith
            rw [heq]
            refine ⟨by linarith, by linarith, ?_⟩
            simp only [ssbccpRLid, htp0, ↓reduceIte]
            have hm : max (2 * rp - 1 - tp / 8) ((2 * rp - 1 + 1) / 2) = (2 * rp - 1 + 1) / 2 :=
              max_eq_right (by linarith)
            linarith
      · have htp0' : tp < 0 := lt_of_not_ge htp0
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [ssbccpRLid, htp0, ↓reduceIte]
          have h : min (1 - tp / 8) (2 * 1 - 1) = 2 * 1 - 1 := min_eq_right (by linarith)
          linarith
        · simp only [ssbccpRLid, htp0, ↓reduceIte, min_eq_left_iff]; linarith
        · rintro r ⟨hr1, hr2⟩
          by_cases hcase : 1 - tp / 8 ≤ r
          · have heq : ssbccpRLid r tp = r - tp / 8 := by
              simp only [ssbccpRLid, htp0, ↓reduceIte, min_eq_left_iff]; linarith
            rw [heq]
            refine ⟨⟨by linarith, by linarith⟩, fun _ => by linarith, ?_⟩
            simp only [ssbccpRLidInv, htp0, ↓reduceIte]
            have hm : max (r - tp / 8 + tp / 8) ((r - tp / 8 + 1) / 2) = r - tp / 8 + tp / 8 :=
              max_eq_left (by linarith)
            linarith
          · have heq : ssbccpRLid r tp = 2 * r - 1 := by
              simp only [ssbccpRLid, htp0, ↓reduceIte, min_eq_right_iff]; linarith
            rw [heq]
            refine ⟨⟨by linarith, by linarith⟩, fun hgt => by linarith, ?_⟩
            simp only [ssbccpRLidInv, htp0, ↓reduceIte]
            have hm : max (2 * r - 1 + tp / 8) ((2 * r - 1 + 1) / 2) = (2 * r - 1 + 1) / 2 :=
              max_eq_right (by linarith)
            linarith
        · intro rp hrp1 hrp2
          by_cases hcase : 1 - tp / 4 ≤ rp
          · have heq : ssbccpRLidInv rp tp = rp + tp / 8 := by
              simp only [ssbccpRLidInv, htp0, ↓reduceIte, max_eq_left_iff]; linarith
            rw [heq]
            refine ⟨by linarith, by linarith, ?_⟩
            simp only [ssbccpRLid, htp0, ↓reduceIte]
            have hm : min (rp + tp / 8 - tp / 8) (2 * (rp + tp / 8) - 1) = rp + tp / 8 - tp / 8 :=
              min_eq_left (by linarith)
            linarith
          · have heq : ssbccpRLidInv rp tp = (rp + 1) / 2 := by
              simp only [ssbccpRLidInv, htp0, ↓reduceIte, max_eq_right_iff]; linarith
            rw [heq]
            refine ⟨by linarith, by linarith, ?_⟩
            simp only [ssbccpRLid, htp0, ↓reduceIte]
            have hm : min ((rp + 1) / 2 - tp / 8) (2 * ((rp + 1) / 2) - 1) = 2 * ((rp + 1) / 2) - 1 :=
              min_eq_right (by linarith)
            linarith
    have hZWallProps : ∀ tp ∈ Set.Icc (-1 : ℝ) 1,
        ssbccpZWall34 (1 / 2) tp = 1 / 2 + tp / 8 ∧
        (∀ z : ℝ, 3 / 4 ≤ z → ssbccpZWall34 z tp = z) ∧
        (∀ z ∈ Set.Icc (1 / 2 : ℝ) 1,
          ssbccpZWall34 z tp ∈ Set.Icc (1 / 2 + tp / 8) 1 ∧
          (1 / 2 < z → 1 / 2 + tp / 8 < ssbccpZWall34 z tp) ∧
          (z < 7 / 8 → ssbccpZWall34 z tp < 7 / 8) ∧
          ssbccpZWall34Inv (ssbccpZWall34 z tp) tp = z) ∧
        (∀ zp : ℝ, 1 / 2 + tp / 8 < zp → zp ≤ 1 →
          1 / 2 < ssbccpZWall34Inv zp tp ∧ ssbccpZWall34Inv zp tp ≤ 1 ∧
          ssbccpZWall34 (ssbccpZWall34Inv zp tp) tp = zp) := by
      rintro tp ⟨htp1, htp2⟩
      refine ⟨?_, fun z hz => by simp [ssbccpZWall34, hz], ?_, ?_⟩
      · simp only [ssbccpZWall34, show ¬ ((3 / 4 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte]
        by_cases htp0 : 0 ≤ tp
        · simp only [htp0, ↓reduceIte, min_eq_left_iff]; linarith
        · simp only [htp0, ↓reduceIte]
          have hm : max (1 / 2 + tp / 8) (2 * (1 / 2 : ℝ) - 3 / 4) = 1 / 2 + tp / 8 :=
            max_eq_left (by linarith)
          exact hm
      · rintro z ⟨hz1, hz2⟩
        by_cases hz34 : 3 / 4 ≤ z
        · simp only [ssbccpZWall34, hz34, ↓reduceIte, ssbccpZWall34Inv]
          exact ⟨⟨by linarith, hz2⟩, fun _ => by linarith, fun hlt => hlt, trivial⟩
        · by_cases htp0 : 0 ≤ tp
          · by_cases hcase : z ≤ 3 / 4 - tp / 4
            · have heq : ssbccpZWall34 z tp = z + tp / 8 := by
                simp only [ssbccpZWall34, hz34, htp0, ↓reduceIte, min_eq_left_iff]; linarith
              rw [heq]
              have hlt34 : ¬ (3 / 4 ≤ z + tp / 8) := not_le.mpr (by linarith)
              refine ⟨⟨by linarith, by linarith⟩, fun hgt => by linarith, fun _ => by linarith, ?_⟩
              simp only [ssbccpZWall34Inv, hlt34, htp0, ↓reduceIte]
              have hm : max (z + tp / 8 - tp / 8) (2 * (z + tp / 8) - 3 / 4) = z + tp / 8 - tp / 8 :=
                max_eq_left (by linarith)
              linarith
            · have heq : ssbccpZWall34 z tp = (z + 3 / 4) / 2 := by
                simp only [ssbccpZWall34, hz34, htp0, ↓reduceIte, min_eq_right_iff]; linarith
              rw [heq]
              have hlt34 : ¬ (3 / 4 ≤ (z + 3 / 4) / 2) := not_le.mpr (by linarith)
              refine ⟨⟨by linarith, by linarith⟩, fun _ => by linarith, fun _ => by linarith, ?_⟩
              simp only [ssbccpZWall34Inv, hlt34, htp0, ↓reduceIte]
              have hm : max ((z + 3 / 4) / 2 - tp / 8) (2 * ((z + 3 / 4) / 2) - 3 / 4) =
                  2 * ((z + 3 / 4) / 2) - 3 / 4 := max_eq_right (by linarith)
              linarith
          · by_cases hcase : 3 / 4 + tp / 8 ≤ z
            · have heq : ssbccpZWall34 z tp = 2 * z - 3 / 4 := by
                simp only [ssbccpZWall34, hz34, htp0, ↓reduceIte, max_eq_right_iff]; linarith
              rw [heq]
              have hlt34 : ¬ (3 / 4 ≤ 2 * z - 3 / 4) := not_le.mpr (by linarith)
              refine ⟨⟨by linarith, by linarith⟩, fun _ => by linarith, fun _ => by linarith, ?_⟩
              simp only [ssbccpZWall34Inv, hlt34, htp0, ↓reduceIte]
              have hm : min (2 * z - 3 / 4 - tp / 8) ((2 * z - 3 / 4 + 3 / 4) / 2) =
                  (2 * z - 3 / 4 + 3 / 4) / 2 := min_eq_right (by linarith)
              linarith
            · have heq : ssbccpZWall34 z tp = z + tp / 8 := by
                simp only [ssbccpZWall34, hz34, htp0, ↓reduceIte, max_eq_left_iff]; linarith
              rw [heq]
              have hlt34 : ¬ (3 / 4 ≤ z + tp / 8) := not_le.mpr (by linarith)
              refine ⟨⟨by linarith, by linarith⟩, fun hgt => by linarith, fun _ => by linarith, ?_⟩
              simp only [ssbccpZWall34Inv, hlt34, htp0, ↓reduceIte]
              have hm : min (z + tp / 8 - tp / 8) ((z + tp / 8 + 3 / 4) / 2) = z + tp / 8 - tp / 8 :=
                min_eq_left (by linarith)
              linarith
      · intro zp hzp1 hzp2
        by_cases hz34 : 3 / 4 ≤ zp
        · simp only [ssbccpZWall34Inv, hz34, ↓reduceIte, ssbccpZWall34]
          exact ⟨by linarith, hzp2, trivial⟩
        · by_cases htp0 : 0 ≤ tp
          · by_cases hcase : zp ≤ 3 / 4 - tp / 8
            · have heq : ssbccpZWall34Inv zp tp = zp - tp / 8 := by
                simp only [ssbccpZWall34Inv, hz34, htp0, ↓reduceIte, max_eq_left_iff]; linarith
              rw [heq]
              have hlt34 : ¬ (3 / 4 ≤ zp - tp / 8) := not_le.mpr (by linarith)
              refine ⟨by linarith, by linarith, ?_⟩
              simp only [ssbccpZWall34, hlt34, htp0, ↓reduceIte]
              have hm : min (zp - tp / 8 + tp / 8) ((zp - tp / 8 + 3 / 4) / 2) = zp - tp / 8 + tp / 8 :=
                min_eq_left (by linarith)
              linarith
            · have heq : ssbccpZWall34Inv zp tp = 2 * zp - 3 / 4 := by
                simp only [ssbccpZWall34Inv, hz34, htp0, ↓reduceIte, max_eq_right_iff]; linarith
              rw [heq]
              have hlt34 : ¬ (3 / 4 ≤ 2 * zp - 3 / 4) := not_le.mpr (by linarith)
              refine ⟨by linarith, by linarith, ?_⟩
              simp only [ssbccpZWall34, hlt34, htp0, ↓reduceIte]
              have hm : min (2 * zp - 3 / 4 + tp / 8) ((2 * zp - 3 / 4 + 3 / 4) / 2) =
                  (2 * zp - 3 / 4 + 3 / 4) / 2 := min_eq_right (by linarith)
              linarith
          · by_cases hcase : zp ≤ 3 / 4 + 2 * tp / 8
            · have heq : ssbccpZWall34Inv zp tp = zp - tp / 8 := by
                simp only [ssbccpZWall34Inv, hz34, htp0, ↓reduceIte, min_eq_left_iff]; linarith
              rw [heq]
              have hlt34 : ¬ (3 / 4 ≤ zp - tp / 8) := not_le.mpr (by linarith)
              refine ⟨by linarith, by linarith, ?_⟩
              simp only [ssbccpZWall34, hlt34, htp0, ↓reduceIte]
              have hm : max (zp - tp / 8 + tp / 8) (2 * (zp - tp / 8) - 3 / 4) = zp - tp / 8 + tp / 8 :=
                max_eq_left (by linarith)
              linarith
            · have heq : ssbccpZWall34Inv zp tp = (zp + 3 / 4) / 2 := by
                simp only [ssbccpZWall34Inv, hz34, htp0, ↓reduceIte, min_eq_right_iff]; linarith
              rw [heq]
              have hlt34 : ¬ (3 / 4 ≤ (zp + 3 / 4) / 2) := not_le.mpr (by linarith)
              refine ⟨by linarith, by linarith, ?_⟩
              simp only [ssbccpZWall34, hlt34, htp0, ↓reduceIte]
              have hm : max ((zp + 3 / 4) / 2 + tp / 8) (2 * ((zp + 3 / 4) / 2) - 3 / 4) =
                  2 * ((zp + 3 / 4) / 2) - 3 / 4 := max_eq_right (by linarith)
              linarith
    have hContRLid : ContinuousOn (fun p : ℝ × ℝ => ssbccpRLid p.1 p.2)
        (Set.Icc (1 : ℝ) (3 / 2) ×ˢ Set.Icc (-1 : ℝ) 1) := by
      let D := Set.Icc (1 : ℝ) (3 / 2) ×ˢ Set.Icc (-1 : ℝ) 1
      have hClD : IsClosed D := isClosed_Icc.prod isClosed_Icc
      let D_pos : Set (ℝ × ℝ) := {p ∈ D | 0 ≤ p.2}
      let D_neg : Set (ℝ × ℝ) := {p ∈ D | p.2 ≤ 0}
      have hCov : D = D_pos ∪ D_neg := by
        ext p; simp only [D_pos, D_neg, Set.mem_ofPred_eq, Set.mem_union]
        exact ⟨fun h => (le_total 0 p.2).imp (fun h0 => ⟨h, h0⟩) (fun h0 => ⟨h, h0⟩),
          fun h => h.elim And.left And.left⟩
      change ContinuousOn _ D
      rw [hCov]
      refine ContinuousOn.union_of_isClosed ?_ ?_
        (hClD.inter (isClosed_le continuous_const continuous_snd))
        (hClD.inter (isClosed_le continuous_snd continuous_const))
      · refine ((show Continuous (fun p : ℝ × ℝ => max (p.1 - p.2 / 8) ((p.1 + 1) / 2)) from
            (continuous_fst.sub (continuous_snd.div_const 8)).max
              ((continuous_fst.add continuous_const).div_const 2)).continuousOn).congr ?_
        rintro ⟨r, tp⟩ ⟨_, htp⟩
        simp only [ssbccpRLid, htp, ↓reduceIte]
      · refine ((show Continuous (fun p : ℝ × ℝ => min (p.1 - p.2 / 8) (2 * p.1 - 1)) from
            (continuous_fst.sub (continuous_snd.div_const 8)).min
              ((continuous_const.mul continuous_fst).sub continuous_const)).continuousOn).congr ?_
        rintro ⟨r, tp⟩ ⟨⟨hr, _⟩, htp⟩
        dsimp only at hr htp
        by_cases htp0 : 0 ≤ tp
        · have h0 : tp = 0 := le_antisymm htp htp0
          subst h0
          simp only [ssbccpRLid, le_refl, ↓reduceIte, zero_div, sub_zero]
          rw [max_eq_left (by linarith [hr.1] : (r + 1) / 2 ≤ r),
            min_eq_left (by linarith [hr.1] : r ≤ 2 * r - 1)]
        · simp only [ssbccpRLid, htp0, ↓reduceIte]
    have hContZWall : ContinuousOn (fun p : ℝ × ℝ => ssbccpZWall34 p.1 p.2)
        (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) := by
      let D := Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
      have hClD : IsClosed D := isClosed_Icc.prod isClosed_Icc
      let D_hi : Set (ℝ × ℝ) := {p ∈ D | 3 / 4 ≤ p.1}
      let D_lo_pos : Set (ℝ × ℝ) := {p ∈ D | p.1 ≤ 3 / 4 ∧ 0 ≤ p.2}
      let D_lo_neg : Set (ℝ × ℝ) := {p ∈ D | p.1 ≤ 3 / 4 ∧ p.2 ≤ 0}
      have hClHi : IsClosed D_hi := hClD.inter (isClosed_le continuous_const continuous_fst)
      have hClLoPos : IsClosed D_lo_pos := hClD.inter
        ((isClosed_le continuous_fst continuous_const).inter (isClosed_le continuous_const continuous_snd))
      have hClLoNeg : IsClosed D_lo_neg := hClD.inter
        ((isClosed_le continuous_fst continuous_const).inter (isClosed_le continuous_snd continuous_const))
      have hCov : D = D_hi ∪ (D_lo_pos ∪ D_lo_neg) := by
        ext p; simp only [D_hi, D_lo_pos, D_lo_neg, Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · intro h
          rcases le_total (3 / 4 : ℝ) p.1 with h1 | h1
          · exact Or.inl ⟨h, h1⟩
          · exact Or.inr ((le_total 0 p.2).imp (fun h2 => ⟨h, h1, h2⟩) (fun h2 => ⟨h, h1, h2⟩))
        · rintro (h | h | h) <;> exact h.1
      change ContinuousOn _ D
      rw [hCov]
      refine ContinuousOn.union_of_isClosed ?_
        (ContinuousOn.union_of_isClosed ?_ ?_ hClLoPos hClLoNeg)
        hClHi (hClLoPos.union hClLoNeg)
      · refine continuous_fst.continuousOn.congr ?_
        rintro ⟨z, tp⟩ ⟨_, hz⟩
        simp only [ssbccpZWall34, hz, ↓reduceIte]
      · refine ((show Continuous (fun p : ℝ × ℝ => min (p.1 + p.2 / 8) ((p.1 + 3 / 4) / 2)) from
            (continuous_fst.add (continuous_snd.div_const 8)).min
              ((continuous_fst.add continuous_const).div_const 2)).continuousOn).congr ?_
        rintro ⟨z, tp⟩ ⟨_, hz, htp⟩
        by_cases hz34 : 3 / 4 ≤ z
        · have hz_eq : z = 3 / 4 := le_antisymm hz hz34
          subst hz_eq
          simp only [ssbccpZWall34, le_refl, ↓reduceIte]
          have hm : min (3 / 4 + tp / 8) ((3 / 4 + 3 / 4) / 2) = 3 / 4 := by
            have h1 : ((3 / 4 : ℝ) + 3 / 4) / 2 = 3 / 4 := by norm_num
            rw [h1]
            exact min_eq_right (by linarith)
          exact hm.symm
        · simp only [ssbccpZWall34, hz34, htp, ↓reduceIte]
      · refine ((show Continuous (fun p : ℝ × ℝ => max (p.1 + p.2 / 8) (2 * p.1 - 3 / 4)) from
            (continuous_fst.add (continuous_snd.div_const 8)).max
              ((continuous_const.mul continuous_fst).sub continuous_const)).continuousOn).congr ?_
        rintro ⟨z, tp⟩ ⟨_, hz, htp⟩
        by_cases hz34 : 3 / 4 ≤ z
        · have hz_eq : z = 3 / 4 := le_antisymm hz hz34
          subst hz_eq
          simp only [ssbccpZWall34, le_refl, ↓reduceIte]
          have hm : max (3 / 4 + tp / 8) (2 * (3 / 4 : ℝ) - 3 / 4) = 3 / 4 := by
            have h1 : 2 * (3 / 4 : ℝ) - 3 / 4 = 3 / 4 := by norm_num
            rw [h1]
            exact max_eq_right (by linarith)
          exact hm.symm
        · by_cases htp0 : 0 ≤ tp
          · have h0 : tp = 0 := le_antisymm htp htp0
            subst h0
            simp only [ssbccpZWall34, hz34, le_refl, ↓reduceIte, zero_div, add_zero,
              min_eq_left (by linarith : z ≤ (z + 3 / 4) / 2),
              max_eq_left (by linarith : 2 * z - 3 / 4 ≤ z)]
          · simp only [ssbccpZWall34, htp0, hz34, ↓reduceIte]
    have hContCupFwd : ContinuousOn (fun p : R3 × ℝ => ssbccpCupPlusFwd p.1 p.2)
        (ssbccpCupPlusSet ×ˢ Set.Icc (-2 : ℝ) 2) := by
      let LidIn : Set (R3 × ℝ) :=
        {x ∈ ssbcLidPos | max (|x 0|) (|x 1|) ≤ 1} ×ˢ Set.Icc (-2 : ℝ) 2
      let LidOut : Set (R3 × ℝ) :=
        {x ∈ ssbcLidPos | 1 ≤ max (|x 0|) (|x 1|)} ×ˢ Set.Icc (-2 : ℝ) 2
      let WallP : Set (R3 × ℝ) :=
        {x : R3 | max (|x 0|) (|x 1|) = 3 / 2 ∧ 1 / 2 ≤ x 2 ∧ x 2 ≤ 1} ×ˢ Set.Icc (-2 : ℝ) 2
      have hClIn : IsClosed LidIn :=
        (hClosedLidPos.inter (isClosed_le ((hContCoord 0).abs.max (hContCoord 1).abs) continuous_const)).prod
          isClosed_Icc
      have hClOut : IsClosed LidOut :=
        (hClosedLidPos.inter (isClosed_le continuous_const ((hContCoord 0).abs.max (hContCoord 1).abs))).prod
          isClosed_Icc
      have hClWall : IsClosed WallP :=
        ((isClosed_eq ((hContCoord 0).abs.max (hContCoord 1).abs) continuous_const).inter
          ((isClosed_le continuous_const (hContCoord 2)).inter (isClosed_le (hContCoord 2) continuous_const))).prod
          isClosed_Icc
      have hCov : ssbccpCupPlusSet ×ˢ Set.Icc (-2 : ℝ) 2 = (LidIn ∪ LidOut) ∪ WallP := by
        ext ⟨x, τ⟩
        simp only [ssbccpCupPlusSet, LidIn, LidOut, WallP, Set.mem_prod, Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hx | hx, hτ⟩
          · rcases le_total (max (|x 0|) (|x 1|)) 1 with hle | hge
            · exact Or.inl (Or.inl ⟨⟨hx, hle⟩, hτ⟩)
            · exact Or.inl (Or.inr ⟨⟨hx, hge⟩, hτ⟩)
          · exact Or.inr ⟨hx, hτ⟩
        · rintro ((⟨⟨hx, _⟩, hτ⟩ | ⟨⟨hx, _⟩, hτ⟩) | ⟨hx, hτ⟩)
          · exact ⟨Or.inl hx, hτ⟩
          · exact ⟨Or.inl hx, hτ⟩
          · exact ⟨Or.inr hx, hτ⟩
      have hContZLin : Continuous (fun p : R3 × ℝ => (1 / 2 : ℝ) + (p.2 / 2) / 8) :=
        continuous_const.add ((continuous_snd.div_const 2).div_const 8)
      have hCIn : ContinuousOn (fun p : R3 × ℝ => ssbccpCupPlusFwd p.1 p.2) LidIn := by
        refine (hContOnMk ((hContCoord 0).comp continuous_fst).continuousOn
          ((hContCoord 1).comp continuous_fst).continuousOn
          hContZLin.continuousOn).congr ?_
        rintro ⟨x, τ⟩ ⟨⟨⟨hr32, hz⟩, hr1⟩, _⟩
        dsimp only [Function.comp_apply] at *
        unfold ssbccpCupPlusFwd
        dsimp only
        rw [if_pos ⟨hz, hr32⟩, if_pos hr1]
      have hContR_fst : Continuous (fun p : R3 × ℝ => max (|p.1 0|) (|p.1 1|)) :=
        ((hContCoord 0).comp continuous_fst).abs.max ((hContCoord 1).comp continuous_fst).abs
      have hContXY_fst : Continuous (fun p : R3 × ℝ => (p.1 0, p.1 1)) :=
        ((hContCoord 0).comp continuous_fst).prodMk ((hContCoord 1).comp continuous_fst)
      have hContHalfSnd : Continuous (fun p : R3 × ℝ => p.2 / 2) := continuous_snd.div_const 2
      have hCOut : ContinuousOn (fun p : R3 × ℝ => ssbccpCupPlusFwd p.1 p.2) LidOut := by
        have hSubRho : Set.MapsTo (fun p : R3 × ℝ => (p.1 0, p.1 1)) LidOut
            {q : ℝ × ℝ | max (|q.1|) (|q.2|) ∈ Set.Icc (1 : ℝ) 2} :=
          fun ⟨x, _⟩ ⟨⟨⟨hr32, _⟩, hr1⟩, _⟩ => ⟨hr1, le_trans hr32 (by norm_num)⟩
        have hSubRLid : Set.MapsTo (fun p : R3 × ℝ => (max (|p.1 0|) (|p.1 1|), p.2 / 2)) LidOut
            (Set.Icc (1 : ℝ) (3 / 2) ×ˢ Set.Icc (-1 : ℝ) 1) :=
          fun ⟨x, τ⟩ ⟨⟨⟨hr32, _⟩, hr1⟩, hτ⟩ => ⟨⟨hr1, hr32⟩, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩⟩
        let fRLid : R3 × ℝ → ℝ := fun p => ssbccpRLid (max (|p.1 0|) (|p.1 1|)) (p.2 / 2)
        let fRho : R3 × ℝ → ℝ × ℝ := fun p => ssbccpRhoSym2D (p.1 0) (p.1 1)
        have hContFRLid : ContinuousOn fRLid LidOut :=
          hContRLid.comp (hContR_fst.prodMk hContHalfSnd).continuousOn hSubRLid
        have hContFRho : ContinuousOn fRho LidOut :=
          hContRho2D.comp hContXY_fst.continuousOn hSubRho
        have hSubI : Set.MapsTo (fun p : R3 × ℝ => (fRLid p, fRho p)) LidOut
            (Set.Icc (1 : ℝ) 2 ×ˢ {q : ℝ × ℝ | max (|q.1|) (|q.2|) = 1}) := by
          rintro ⟨x, τ⟩ ⟨⟨⟨hr32, _⟩, hr1⟩, hτ⟩
          have htp : τ / 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
          have hrp := (hRLidProps (τ / 2) htp).2.2.1 _ ⟨hr1, hr32⟩
          exact ⟨⟨hrp.1.1, by linarith [hrp.1.2, htp.1]⟩,
            (hRhoI (x 0) (x 1) ⟨hr1, le_trans hr32 (by norm_num)⟩).1⟩
        have hContXY' : ContinuousOn (fun p : R3 × ℝ => ssbccpISym2D (fRLid p) (fRho p)) LidOut :=
          hContI2D.comp (hContFRLid.prodMk hContFRho) hSubI
        refine (hContOnMk (continuous_fst.comp_continuousOn hContXY')
          (continuous_snd.comp_continuousOn hContXY')
          hContZLin.continuousOn).congr ?_
        rintro ⟨x, τ⟩ ⟨⟨⟨hr32, hz⟩, hr1⟩, hτ⟩
        dsimp only [Function.comp_apply, fRLid, fRho] at *
        have htp : τ / 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        unfold ssbccpCupPlusFwd
        dsimp only
        rw [if_pos ⟨hz, hr32⟩]
        by_cases hle1 : max (|x 0|) (|x 1|) ≤ 1
        · have heq1 : max (|x 0|) (|x 1|) = 1 := le_antisymm hle1 hr1
          rw [if_pos hle1, heq1, (hRLidProps (τ / 2) htp).1]
          have hxy_id : ssbccpISym2D 1 (ssbccpRhoSym2D (x 0) (x 1)) = (x 0, x 1) := by
            have h := (hRhoI (x 0) (x 1) (by rw [heq1]; exact ⟨le_rfl, by norm_num⟩)).2
            simpa only [heq1] using h
          rw [hxy_id]
        · rw [if_neg hle1]
      have hCWall : ContinuousOn (fun p : R3 × ℝ => ssbccpCupPlusFwd p.1 p.2) WallP := by
        have hSubRho : Set.MapsTo (fun p : R3 × ℝ => (p.1 0, p.1 1)) WallP
            {q : ℝ × ℝ | max (|q.1|) (|q.2|) ∈ Set.Icc (1 : ℝ) 2} :=
          fun ⟨x, _⟩ ⟨⟨hr32, _, _⟩, _⟩ => ⟨by linarith, by linarith⟩
        let fRho : R3 × ℝ → ℝ × ℝ := fun p => ssbccpRhoSym2D (p.1 0) (p.1 1)
        have hContFRho : ContinuousOn fRho WallP :=
          hContRho2D.comp hContXY_fst.continuousOn hSubRho
        let fRWall : R3 × ℝ → ℝ := fun p => (3 / 2 : ℝ) - (p.2 / 2) / 8
        have hContFRWall : ContinuousOn fRWall WallP :=
          (show Continuous fRWall from continuous_const.sub (hContHalfSnd.div_const 8)).continuousOn
        have hSubI : Set.MapsTo (fun p : R3 × ℝ => (fRWall p, fRho p)) WallP
            (Set.Icc (1 : ℝ) 2 ×ˢ {q : ℝ × ℝ | max (|q.1|) (|q.2|) = 1}) := by
          rintro ⟨x, τ⟩ ⟨⟨hr32, _, _⟩, hτ⟩
          exact ⟨⟨by dsimp [fRWall]; linarith [hτ.2], by dsimp [fRWall]; linarith [hτ.1]⟩,
            (hRhoI (x 0) (x 1) ⟨by linarith, by linarith⟩).1⟩
        have hContXY' : ContinuousOn (fun p : R3 × ℝ => ssbccpISym2D (fRWall p) (fRho p)) WallP :=
          hContI2D.comp (hContFRWall.prodMk hContFRho) hSubI
        have hSubZ : Set.MapsTo (fun p : R3 × ℝ => (p.1 2, p.2 / 2)) WallP
            (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) :=
          fun ⟨x, τ⟩ ⟨⟨_, hz1, hz2⟩, hτ⟩ => ⟨⟨hz1, hz2⟩, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩⟩
        have hContZ' : ContinuousOn (fun p : R3 × ℝ => ssbccpZWall34 (p.1 2) (p.2 / 2)) WallP :=
          hContZWall.comp (((hContCoord 2).comp continuous_fst).prodMk hContHalfSnd).continuousOn
            hSubZ
        refine (hContOnMk (continuous_fst.comp_continuousOn hContXY')
          (continuous_snd.comp_continuousOn hContXY') hContZ').congr ?_
        rintro ⟨x, τ⟩ ⟨⟨hr32, hz1, hz2⟩, hτ⟩
        dsimp only [Function.comp_apply, fRWall, fRho] at *
        have htp : τ / 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        unfold ssbccpCupPlusFwd
        dsimp only
        by_cases hz_eq : x 2 = 1 / 2
        · rw [if_pos ⟨hz_eq, by rw [hr32]⟩, if_neg (by rw [hr32]; norm_num),
            hr32, hz_eq, (hRLidProps (τ / 2) htp).2.1, (hZWallProps (τ / 2) htp).1]
        · rw [if_neg (fun h => hz_eq h.1)]
      rw [hCov]
      exact (hCIn.union_of_isClosed hCOut hClIn hClOut).union_of_isClosed hCWall (hClIn.union hClOut) hClWall
    clear hContOnMk hContMk hCompactCube2 hClosedLidPos hClosedLidNeg hClosedCupPlus hClosedCupMinus
      hReflEqMk hContRho2D hContI2D hContRLid hContZWall
    have hCupFwdProps : ∀ x ∈ ssbccpCupPlusSet, ∀ τ ∈ Set.Icc (-2 : ℝ) 2,
        let y := ssbccpCupPlusFwd x τ
        y ∈ ssbcPlugBox ∧
        (3 / 8 : ℝ) ≤ y 2 ∧
        ssbcTauPlug y = τ ∧
        ssbccpCupPlusInv y = (x, τ) ∧
        (τ = 0 → y = x) ∧
        (x 2 < 7 / 8 → y 2 < 7 / 8 ∧ max (|y 0|) (|y 1|) ≤ 13 / 8) := by
      intro x hx τ hτ
      let tp := τ / 2
      let r := max (|x 0|) (|x 1|)
      have htp : tp ∈ Set.Icc (-1 : ℝ) 1 := ⟨by dsimp [tp]; linarith [hτ.1], by dsimp [tp]; linarith [hτ.2]⟩
      by_cases hLid : x 2 = 1 / 2 ∧ r ≤ 3 / 2
      · by_cases hr1 : r ≤ 1
        · have hy_eq : ssbccpCupPlusFwd x τ = BraidClosure.mkR3 (x 0) (x 1) (1 / 2 + tp / 8) := by
            unfold ssbccpCupPlusFwd
            change (if x 2 = 1 / 2 ∧ r ≤ 3 / 2 then
                if r ≤ 1 then BraidClosure.mkR3 (x 0) (x 1) (1 / 2 + tp / 8)
                else
                  let q := ssbccpRhoSym2D (x 0) (x 1)
                  let xy := ssbccpISym2D (ssbccpRLid r tp) q
                  BraidClosure.mkR3 xy.1 xy.2 (1 / 2 + tp / 8)
              else _) = _
            rw [if_pos hLid, if_pos hr1]
          have hc := hMk (x 0) (x 1) (1 / 2 + tp / 8)
          dsimp only
          rw [hy_eq]
          have hrp : max (|(BraidClosure.mkR3 (x 0) (x 1) (1 / 2 + tp / 8)) 0|)
              (|(BraidClosure.mkR3 (x 0) (x 1) (1 / 2 + tp / 8)) 1|) = r := by
            rw [hc.1, hc.2.1]
          have hz_pos : (3 / 8 : ℝ) ≤ (BraidClosure.mkR3 (x 0) (x 1) (1 / 2 + tp / 8)) 2 := by
            rw [hc.2.2]; linarith [htp.1]
          have hz_hi : (BraidClosure.mkR3 (x 0) (x 1) (1 / 2 + tp / 8)) 2 ≤ 5 / 8 := by
            rw [hc.2.2]; linarith [htp.2]
          refine ⟨⟨by rw [hrp]; linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩, hz_pos, ?_, ?_, ?_, ?_⟩
          · unfold ssbcTauPlug
            rw [hrp, hc.2.2, abs_of_nonneg (by linarith : 0 ≤ 1 / 2 + tp / 8)]
            have hm : min (1 / 2 + tp / 8 - 1 / 2) (3 / 2 - r) = 1 / 2 + tp / 8 - 1 / 2 :=
              min_eq_left (by linarith [htp.2])
            rw [hm]; dsimp [tp]; ring
          · unfold ssbccpCupPlusInv
            rw [hrp, hc.1, hc.2.1, hc.2.2]
            have hcond : r + (1 / 2 + tp / 8) ≤ 2 := by linarith [htp.2]
            simp only [hcond, hr1, ↓reduceIte]
            refine Prod.ext ?_ (by dsimp [tp]; ring)
            rw [← hLid.1, hMkSelf x]
          · intro hτ0
            have htp0 : tp = 0 := by dsimp [tp]; linarith
            rw [htp0, show (1 / 2 : ℝ) + 0 / 8 = x 2 by rw [hLid.1]; ring, hMkSelf x]
          · intro _
            exact ⟨by linarith, by rw [hrp]; linarith⟩
        · have hr1' : 1 < r := lt_of_not_ge hr1
          let q := ssbccpRhoSym2D (x 0) (x 1)
          let r' := ssbccpRLid r tp
          let xy := ssbccpISym2D r' q
          have hy_eq : ssbccpCupPlusFwd x τ = BraidClosure.mkR3 xy.1 xy.2 (1 / 2 + tp / 8) := by
            unfold ssbccpCupPlusFwd
            change (if x 2 = 1 / 2 ∧ r ≤ 3 / 2 then
                if r ≤ 1 then BraidClosure.mkR3 (x 0) (x 1) (1 / 2 + tp / 8)
                else BraidClosure.mkR3 xy.1 xy.2 (1 / 2 + tp / 8)
              else _) = _
            rw [if_pos hLid, if_neg hr1]
          have hr_mem : r ∈ Set.Icc (1 : ℝ) 2 := ⟨le_of_lt hr1', le_trans hLid.2 (by norm_num)⟩
          have hq := hRhoI (x 0) (x 1) hr_mem
          have hr'_props := (hRLidProps tp htp).2.2.1 r ⟨le_of_lt hr1', hLid.2⟩
          have hr'_gt1 : 1 < r' := hr'_props.2.1 hr1'
          have hr'_mem : r' ∈ Set.Icc (1 : ℝ) 2 := ⟨hr'_props.1.1, by linarith [hr'_props.1.2, htp.1]⟩
          have hxy := hIRho r' hr'_mem q hq.1
          have hc := hMk xy.1 xy.2 (1 / 2 + tp / 8)
          dsimp only
          rw [hy_eq]
          have hrp : max (|(BraidClosure.mkR3 xy.1 xy.2 (1 / 2 + tp / 8)) 0|)
              (|(BraidClosure.mkR3 xy.1 xy.2 (1 / 2 + tp / 8)) 1|) = r' := by
            rw [hc.1, hc.2.1, hxy.1]
          refine ⟨⟨by rw [hrp]; exact hr'_mem.2,
              abs_le.mpr ⟨by rw [hc.2.2]; linarith [htp.1], by rw [hc.2.2]; linarith [htp.2]⟩⟩,
            by rw [hc.2.2]; linarith [htp.1], ?_, ?_, ?_, ?_⟩
          · unfold ssbcTauPlug
            rw [hrp, hc.2.2, abs_of_nonneg (by linarith [htp.1] : 0 ≤ 1 / 2 + tp / 8)]
            have hm : min (1 / 2 + tp / 8 - 1 / 2) (3 / 2 - r') = 1 / 2 + tp / 8 - 1 / 2 :=
              min_eq_left (by linarith [hr'_props.1.2])
            rw [hm]; dsimp [tp]; ring
          · unfold ssbccpCupPlusInv
            rw [hrp, hc.1, hc.2.1, hc.2.2]
            have hcond : r' + (1 / 2 + tp / 8) ≤ 2 := by linarith [hr'_props.1.2]
            simp only [hcond, not_le.mpr hr'_gt1, ↓reduceIte]
            have htp_eq : 8 * (1 / 2 + tp / 8 - 1 / 2) = tp := by ring
            rw [htp_eq, hxy.2, show ssbccpRLidInv r' tp = r from hr'_props.2.2,
              show ssbccpISym2D r q = (x 0, x 1) from hq.2]
            exact Prod.ext (by rw [← hLid.1, hMkSelf x]) (by dsimp [tp]; ring)
          · intro hτ0
            have htp0 : tp = 0 := by dsimp [tp]; linarith
            have hr'_eq : r' = r := by
              change ssbccpRLid r tp = r; rw [htp0]
              simp only [ssbccpRLid, le_refl, ↓reduceIte, zero_div, sub_zero, max_eq_left_iff]
              linarith
            have hxy_eq : xy = (x 0, x 1) := by
              change ssbccpISym2D r' q = (x 0, x 1)
              rw [hr'_eq]; exact hq.2
            rw [hxy_eq, htp0, show (1 / 2 : ℝ) + 0 / 8 = x 2 by rw [hLid.1]; ring, hMkSelf x]
          · intro _
            exact ⟨by rw [hc.2.2]; linarith [htp.2], by rw [hrp]; linarith [hr'_props.1.2, htp.1]⟩
      · have hWall : r = 3 / 2 ∧ 1 / 2 < x 2 ∧ x 2 ≤ 1 := by
          rcases hx with ⟨hr32, hz⟩ | ⟨hr32, hz1, hz2⟩
          · exfalso; exact hLid ⟨hz, hr32⟩
          · exact ⟨hr32, lt_of_le_of_ne hz1 (fun h => hLid ⟨h.symm, le_of_eq hr32⟩), hz2⟩
        let q := ssbccpRhoSym2D (x 0) (x 1)
        let r' := 3 / 2 - tp / 8
        let xy := ssbccpISym2D r' q
        let z' := ssbccpZWall34 (x 2) tp
        have hy_eq : ssbccpCupPlusFwd x τ = BraidClosure.mkR3 xy.1 xy.2 z' := by
          unfold ssbccpCupPlusFwd
          change (if x 2 = 1 / 2 ∧ r ≤ 3 / 2 then _ else BraidClosure.mkR3 xy.1 xy.2 z') = _
          simp only [hLid, ↓reduceIte]
        have hr_mem : r ∈ Set.Icc (1 : ℝ) 2 := ⟨by linarith [hWall.1], by linarith [hWall.1]⟩
        have hq := hRhoI (x 0) (x 1) hr_mem
        have hr'_mem : r' ∈ Set.Icc (1 : ℝ) 2 := ⟨by dsimp [r']; linarith [htp.2], by dsimp [r']; linarith [htp.1]⟩
        have hxy := hIRho r' hr'_mem q hq.1
        have hz'_props := (hZWallProps tp htp).2.2.1 (x 2) ⟨le_of_lt hWall.2.1, hWall.2.2⟩
        have hz'_gt : 1 / 2 + tp / 8 < z' := hz'_props.2.1 hWall.2.1
        have hc := hMk xy.1 xy.2 z'
        dsimp only
        rw [hy_eq]
        have hrp : max (|(BraidClosure.mkR3 xy.1 xy.2 z') 0|)
            (|(BraidClosure.mkR3 xy.1 xy.2 z') 1|) = r' := by
          rw [hc.1, hc.2.1, hxy.1]
        refine ⟨⟨by rw [hrp]; exact hr'_mem.2,
            abs_le.mpr ⟨by rw [hc.2.2]; linarith [htp.1], by rw [hc.2.2]; exact hz'_props.1.2⟩⟩,
          by rw [hc.2.2]; linarith [htp.1], ?_, ?_, ?_, ?_⟩
        · unfold ssbcTauPlug
          rw [hrp, hc.2.2, abs_of_nonneg (by linarith [htp.1] : 0 ≤ z')]
          have hm : min (z' - 1 / 2) (3 / 2 - r') = 3 / 2 - r' :=
            min_eq_right (by dsimp [r']; linarith)
          rw [hm]; dsimp [r', tp]; ring
        · unfold ssbccpCupPlusInv
          rw [hrp, hc.1, hc.2.1, hc.2.2]
          have hcond : ¬ (r' + z' ≤ 2) := not_le.mpr (by dsimp [r']; linarith)
          simp only [hcond, ↓reduceIte]
          have htp_eq : 8 * (3 / 2 - r') = tp := by dsimp [r']; ring
          rw [htp_eq, hxy.2, show ssbccpZWall34Inv z' tp = x 2 from hz'_props.2.2.2,
            ← hWall.1, show ssbccpISym2D r q = (x 0, x 1) from hq.2]
          exact Prod.ext (hMkSelf x) (by dsimp [tp]; ring)
        · intro hτ0
          have htp0 : tp = 0 := by dsimp [tp]; linarith
          have hr'_eq : r' = r := by change 3 / 2 - tp / 8 = r; rw [htp0, hWall.1]; ring
          have hxy_eq : xy = (x 0, x 1) := by
            change ssbccpISym2D r' q = (x 0, x 1); rw [hr'_eq]; exact hq.2
          have hz'_eq : z' = x 2 := by
            change ssbccpZWall34 (x 2) tp = x 2; rw [htp0]
            by_cases hz34 : 3 / 4 ≤ x 2
            · simp [ssbccpZWall34, hz34]
            · simp only [ssbccpZWall34, hz34, le_refl, ↓reduceIte, zero_div, add_zero, min_eq_left_iff]
              linarith
          rw [hxy_eq, hz'_eq, hMkSelf x]
        · intro hx78
          exact ⟨by rw [hc.2.2]; exact hz'_props.2.2.1 hx78, by rw [hrp]; dsimp [r']; linarith [htp.1]⟩
    have hCupInvProps : ∀ y ∈ ssbcPlugBox, ssbcTauPlug y ∈ Set.Icc (-2 : ℝ) 2 →
        (3 / 8 : ℝ) ≤ |y 2| ∧
        (0 < y 2 →
          (ssbccpCupPlusInv y).1 ∈ ssbccpCupPlusSet ∧
          (ssbccpCupPlusInv y).2 = ssbcTauPlug y ∧
          ssbccpCupPlusFwd (ssbccpCupPlusInv y).1 (ssbccpCupPlusInv y).2 = y) := by
      intro y hy hτ
      let rp := max (|y 0|) (|y 1|)
      have hz38 : (3 / 8 : ℝ) ≤ |y 2| := by
        have hle : min (|y 2| - 1 / 2) (3 / 2 - rp) ≤ |y 2| - 1 / 2 := min_le_left _ _
        have htau_lo : -2 ≤ 16 * min (|y 2| - 1 / 2) (3 / 2 - rp) := hτ.1
        linarith
      refine ⟨hz38, fun hy_pos => ?_⟩
      have hy2_abs : |y 2| = y 2 := abs_of_pos hy_pos
      by_cases hsum : rp + y 2 ≤ 2
      · have hmin : min (|y 2| - 1 / 2) (3 / 2 - rp) = y 2 - 1 / 2 := by
          rw [hy2_abs]; exact min_eq_left (by linarith)
        have htau_eq : ssbcTauPlug y = 16 * (y 2 - 1 / 2) := by unfold ssbcTauPlug; rw [hmin]
        let tp := 8 * (y 2 - 1 / 2)
        have htp_tau : 2 * tp = ssbcTauPlug y := by rw [htau_eq]; dsimp [tp]; ring
        have htp_mem : tp ∈ Set.Icc (-1 : ℝ) 1 :=
          ⟨by linarith [hτ.1, htp_tau], by linarith [hτ.2, htp_tau]⟩
        have hrp_hi : rp ≤ 3 / 2 - tp / 8 := by dsimp [tp]; linarith
        by_cases hrp1 : rp ≤ 1
        · have hinv_eq : ssbccpCupPlusInv y = (BraidClosure.mkR3 (y 0) (y 1) (1 / 2), 2 * tp) := by
            unfold ssbccpCupPlusInv
            change (if rp + y 2 ≤ 2 then
                if rp ≤ 1 then (BraidClosure.mkR3 (y 0) (y 1) (1 / 2), 2 * tp) else _
              else _) = _
            simp only [hsum, hrp1, ↓reduceIte]
          rw [hinv_eq]
          have hc := hMk (y 0) (y 1) (1 / 2)
          have hx_lid : BraidClosure.mkR3 (y 0) (y 1) (1 / 2) ∈ ssbcLidPos :=
            ⟨by rw [hc.1, hc.2.1]; linarith, hc.2.2⟩
          refine ⟨Or.inl hx_lid, htp_tau, ?_⟩
          dsimp only [ssbccpCupPlusFwd]
          rw [hc.1, hc.2.1, hc.2.2]
          have hrp32 : rp ≤ 3 / 2 := by linarith
          change (if (1 / 2 : ℝ) = 1 / 2 ∧ rp ≤ 3 / 2 then
              if rp ≤ 1 then BraidClosure.mkR3 (y 0) (y 1) (1 / 2 + (2 * tp / 2) / 8) else _
            else _) = y
          simp only [hrp32, and_self, hrp1, ↓reduceIte]
          have hz_eq : 1 / 2 + (2 * tp / 2) / 8 = y 2 := by dsimp [tp]; ring
          rw [hz_eq, hMkSelf y]
        · have hrp1' : 1 < rp := lt_of_not_ge hrp1
          let q := ssbccpRhoSym2D (y 0) (y 1)
          let r := ssbccpRLidInv rp tp
          let xy := ssbccpISym2D r q
          have hinv_eq : ssbccpCupPlusInv y = (BraidClosure.mkR3 xy.1 xy.2 (1 / 2), 2 * tp) := by
            unfold ssbccpCupPlusInv
            change (if rp + y 2 ≤ 2 then
                if rp ≤ 1 then _ else (BraidClosure.mkR3 xy.1 xy.2 (1 / 2), 2 * tp)
              else _) = _
            simp only [hsum, hrp1, ↓reduceIte]
          rw [hinv_eq]
          have hr_props := (hRLidProps tp htp_mem).2.2.2 rp hrp1' hrp_hi
          have hq := hRhoI (y 0) (y 1) ⟨le_of_lt hrp1', hy.1⟩
          have hxy := hIRho r ⟨le_of_lt hr_props.1, le_trans hr_props.2.1 (by norm_num)⟩ q hq.1
          have hc := hMk xy.1 xy.2 (1 / 2)
          have hx_lid : BraidClosure.mkR3 xy.1 xy.2 (1 / 2) ∈ ssbcLidPos :=
            ⟨by rw [hc.1, hc.2.1, hxy.1]; exact hr_props.2.1, hc.2.2⟩
          refine ⟨Or.inl hx_lid, htp_tau, ?_⟩
          dsimp only [ssbccpCupPlusFwd]
          rw [hc.1, hc.2.1, hc.2.2, show max (|xy.1|) (|xy.2|) = r from hxy.1]
          rw [if_pos ⟨rfl, hr_props.2.1⟩, if_neg (not_le.mpr hr_props.1)]
          have htp_div : 2 * tp / 2 = tp := by ring
          have hz_eq : 1 / 2 + tp / 8 = y 2 := by dsimp [tp]; ring
          rw [htp_div, show ssbccpRLid r tp = rp from hr_props.2.2,
            show ssbccpRhoSym2D xy.1 xy.2 = q from hxy.2,
            show ssbccpISym2D rp q = (y 0, y 1) from hq.2, hz_eq, hMkSelf y]
      · have hsum' : 2 < rp + y 2 := lt_of_not_ge hsum
        have hmin : min (|y 2| - 1 / 2) (3 / 2 - rp) = 3 / 2 - rp := by
          rw [hy2_abs]; exact min_eq_right (by linarith)
        have htau_eq : ssbcTauPlug y = 16 * (3 / 2 - rp) := by unfold ssbcTauPlug; rw [hmin]
        let tp := 8 * (3 / 2 - rp)
        have htp_tau : 2 * tp = ssbcTauPlug y := by rw [htau_eq]; dsimp [tp]; ring
        have htp_mem : tp ∈ Set.Icc (-1 : ℝ) 1 :=
          ⟨by linarith [hτ.1, htp_tau], by linarith [hτ.2, htp_tau]⟩
        have hrp_eq : rp = 3 / 2 - tp / 8 := by dsimp [tp]; ring
        have hrp_mem : rp ∈ Set.Icc (1 : ℝ) 2 := ⟨by linarith [htp_mem.2], hy.1⟩
        have hzp_gt : 1 / 2 + tp / 8 < y 2 := by linarith
        have hzp_hi : y 2 ≤ 1 := by linarith [(abs_le.mp hy.2).2]
        let q := ssbccpRhoSym2D (y 0) (y 1)
        let xy := ssbccpISym2D (3 / 2) q
        let z := ssbccpZWall34Inv (y 2) tp
        have hinv_eq : ssbccpCupPlusInv y = (BraidClosure.mkR3 xy.1 xy.2 z, 2 * tp) := by
          unfold ssbccpCupPlusInv
          change (if rp + y 2 ≤ 2 then _ else (BraidClosure.mkR3 xy.1 xy.2 z, 2 * tp)) = _
          simp only [hsum, ↓reduceIte]
        rw [hinv_eq]
        have hq := hRhoI (y 0) (y 1) hrp_mem
        have hxy := hIRho (3 / 2) ⟨by norm_num, by norm_num⟩ q hq.1
        have hz_props := (hZWallProps tp htp_mem).2.2.2 (y 2) hzp_gt hzp_hi
        have hc := hMk xy.1 xy.2 z
        have hx_wall : BraidClosure.mkR3 xy.1 xy.2 z ∈
            {x : R3 | max (|x 0|) (|x 1|) = 3 / 2 ∧ 1 / 2 ≤ x 2 ∧ x 2 ≤ 1} :=
          ⟨by rw [hc.1, hc.2.1, hxy.1], by rw [hc.2.2]; exact le_of_lt hz_props.1,
            by rw [hc.2.2]; exact hz_props.2.1⟩
        refine ⟨Or.inr hx_wall, htp_tau, ?_⟩
        dsimp only [ssbccpCupPlusFwd]
        rw [hc.1, hc.2.1, hc.2.2]
        have hnot_lid : ¬ (z = 1 / 2 ∧ max (|xy.1|) (|xy.2|) ≤ 3 / 2) :=
          fun h => ne_of_gt hz_props.1 h.1
        simp only [hnot_lid, ↓reduceIte]
        have htp_div : 2 * tp / 2 = tp := by ring
        rw [htp_div, ← hrp_eq, show ssbccpRhoSym2D xy.1 xy.2 = q from hxy.2,
          show ssbccpISym2D rp q = (y 0, y 1) from hq.2,
          show ssbccpZWall34 z tp = y 2 from hz_props.2.2, hMkSelf y]
    have hBand34 : ∀ x ∈ ssbccpCupPlusSet, (3 / 4 : ℝ) ≤ x 2 → ∀ τ ∈ Set.Icc (-2 : ℝ) 2,
        max (|x 0|) (|x 1|) = 3 / 2 ∧
        let q := ssbccpRhoSym2D (x 0) (x 1)
        let xy := ssbccpISym2D (3 / 2 - τ / 16) q
        ssbccpCupPlusFwd x τ = BraidClosure.mkR3 xy.1 xy.2 (x 2) := by
      intro x hx hz34 τ hτ
      rcases hx with ⟨_, hz12⟩ | ⟨hr32, _, _⟩
      · linarith
      · refine ⟨hr32, ?_⟩
        have htp : τ / 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        unfold ssbccpCupPlusFwd
        simp only [show x 2 ≠ 1 / 2 by linarith, false_and, ↓reduceIte,
          (hZWallProps (τ / 2) htp).2.1 (x 2) hz34, show (τ / 2) / 8 = τ / 16 by ring]
    exact ⟨hMk, hMkSelf, hContCoord, hContTau, hBoxEq, hIntNe, hSubInt,
      hCompactPlug, hCompactCupPlus, hCompactCupMinus,
      hContRefl, hReflInv, hReflCoord, hReflPlug, hReflMinusPlus, hReflPlusMinus, hReflTau,
      hRhoI, hIRho, hContCupFwd, hCupFwdProps, hCupInvProps, hBand34⟩
  have hSdiffInter : ∀ {α : Type} (A B C : Set α), (A \ B) ∩ C = (A ∩ C) \ B := by
    intro α A B C; ext z; exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  have hContLeftInv : ∀ {α β : Type} [TopologicalSpace α] [TopologicalSpace β] [T2Space β]
      {K : Set α} {f : α → β} {g : β → α},
      IsCompact K → ContinuousOn f K → (∀ a ∈ K, g (f a) = a) →
      ContinuousOn g (f '' K) := by
    intro α β _ _ _ K f g hK hf hgf
    rw [continuousOn_iff_isClosed]
    intro F hF
    have hCompImg : IsCompact (f '' (K ∩ F)) :=
      (hK.inter_right hF).image_of_continuousOn (hf.mono Set.inter_subset_left)
    have hIff : ∀ w ∈ f '' K, (g w ∈ F ↔ w ∈ f '' (K ∩ F)) := by
      rintro _ ⟨a, haK, rfl⟩
      rw [hgf a haK]
      exact ⟨fun haF => ⟨a, ⟨haK, haF⟩, rfl⟩,
        fun ⟨a', ⟨ha'K, ha'F⟩, heq⟩ => by
          have ha_eq : a' = a := by
            calc a' = g (f a') := (hgf a' ha'K).symm
              _ = g (f a) := by rw [heq]
              _ = a := hgf a haK
          rwa [← ha_eq]⟩
    refine ⟨f '' (K ∩ F), hCompImg.isClosed, ?_⟩
    ext w
    by_cases hw : w ∈ f '' K
    · simp [hw, hIff w hw]
    · simp [hw]
  have hCompSurf : ∀ S : PBTCCombSurf2, IsCompact S.carrier := by
    intro S
    have hCompSimp : ∀ s : Finset (Fin S.n), IsCompact (zhSimplexCarrier S.n s) := by
      intro s
      have hCl : IsClosed (zhSimplexCarrier S.n s) := by
        have hEq : zhSimplexCarrier S.n s =
            (⋂ i : Fin S.n, {w | 0 ≤ w i}) ∩
            {w | ∑ i : Fin S.n, w i = 1} ∩
            (⋂ i : Fin S.n, {w | i ∉ s → w i = 0}) := by
          ext w; simp [zhSimplexCarrier, and_assoc]
        rw [hEq]
        refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)).inter
          (isClosed_iInter fun i => ?_)
        by_cases hi : i ∈ s
        · simp [hi]
        · simp only [hi, not_false_eq_true, forall_true_left]
          exact isClosed_eq (continuous_apply i) continuous_const
      refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ : Fin S.n => isCompact_Icc (a := (0 : ℝ)) (b := 1))
        hCl ?_
      intro w hw i _
      exact ⟨hw.1 i, le_trans (Finset.single_le_sum (fun k _ => hw.1 k) (Finset.mem_univ i)) (le_of_eq hw.2.1)⟩
    have hList : ∀ L : List (Fin S.n × Fin S.n × Fin S.n),
        IsCompact {w : Fin S.n → ℝ | ∃ f ∈ L, w ∈ zhSimplexCarrier S.n (pbtcTriFinset f)} := by
      intro L
      induction L with
      | nil =>
          convert isCompact_empty
          ext w; simp
      | cons f fs ih =>
          have hEq : {w : Fin S.n → ℝ | ∃ g ∈ f :: fs, w ∈ zhSimplexCarrier S.n (pbtcTriFinset g)} =
              zhSimplexCarrier S.n (pbtcTriFinset f) ∪
              {w : Fin S.n → ℝ | ∃ g ∈ fs, w ∈ zhSimplexCarrier S.n (pbtcTriFinset g)} := by
            ext w; simp [List.mem_cons, or_and_right, exists_or]
          rw [hEq]
          exact (hCompSimp (pbtcTriFinset f)).union ih
    exact hList S.tris
  have hContPush : ∀ {k n : ℕ} (ι : Fin k → Fin n), Continuous (pbtcPushLinear ι) := by
    intro k n ι
    change Continuous (fun u : Fin k → ℝ => ∑ i : Fin k, u i • Pi.single (ι i) (1 : ℝ))
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  intro hEng N B_in B_out m S_fam ι_fam bic_fam U_in U_out U_pos U_neg u_N c_in c_out j_a E_N
    hStarN hSep hBic_u hU_pair hSides_ja hHandle hPlug
  rcases hShell with ⟨hMk, hMkSelf, hContCoord, hContTau, hBoxEq, hIntNe, hSubInt,
    hCompactPlug, hCompactCupPlus, hCompactCupMinus,
    hContRefl, hReflInv, hReflCoord, hReflPlug, hReflMinusPlus, hReflPlusMinus, hReflTau,
    hRhoI, hIRho, hContCupFwd, hCupFwdProps, hCupInvProps, hBand34⟩
  rcases hSep with ⟨_, _, _, _, ⟨O_in, O_out, hOpenIn, hOpenOut, hUin_eq, hUout_eq⟩,
    hDisjU_io, hPart_orig, _, _, hSurf_j, hDisj_bic, hSides_io⟩
  rcases hPlug with ⟨hPA_Ehat, hInj_Ehat, hEhat_cube1, hMaps_Ehat, _, hDisj_inact,
    hRim32_to_Sa, hSa_inter_plug, hComp_X0, hComp_Sall, hX0_def, _, hSall_def,
    hDisj_X0_inact, hRimFormula, hPlugSides⟩
  let S_orig : Fin m → Set (Fin N.n → ℝ) := fun j => pbtcPushLinear (ι_fam j) '' (S_fam j).carrier
  let E_hat := ssbccpEHat S_fam bic_fam j_a E_N
  let X_rem := S_orig j_a \ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 1 / 2}
  let X_0 := ssbccpX0 S_fam ι_fam E_hat j_a
  let S_all := ssbccpSAll S_fam ι_fam E_hat j_a
  let B_all := ssbccpBAll S_fam ι_fam bic_fam E_hat
  let π_surf := fun w => (ssbccpCollarInv S_all B_all w).1
  let τ_B := fun w => (ssbccpCollarInv S_all B_all w).2
  let U_pos_new := ssbccpUPosNew U_pos E_hat
  let U_neg_new := ssbccpUNegNew U_neg E_hat
  have hX0_def : X_0 = X_rem ∪ E_hat '' ssbcLidPos ∪ E_hat '' ssbcLidNeg := hX0_def
  have hSall_def : S_all = X_0 ∪ ⋃ j ∈ Finset.univ.erase j_a, S_orig j := hSall_def
  have hSa_inter_plug : ∀ w ∈ S_orig j_a ∩ E_hat '' ssbcPlugBox,
      ∃ x ∈ ssbcPlugBox, max (|x 0|) (|x 1|) = 3 / 2 ∧ E_hat x = w := hSa_inter_plug
  have hCont_Ehat : ContinuousOn E_hat ssbcPlugBox := hPA_Ehat.1
  have hMaps_Ehat_carr : Set.MapsTo E_hat ssbcPlugBox N.carrier :=
    fun x hx => (hMaps_Ehat hx).1.1
  have hAmbOpenBox : ∀ O : Set R3, IsOpen O →
      O ⊆ {x : R3 | max (|x 0|) (|x 1|) < 2 ∧ |x 2| < 1} →
      ∃ O_amb : Set (Fin N.n → ℝ), IsOpen O_amb ∧ O_amb ∩ N.carrier = E_hat '' O := by
    intro O hOpenO hSubO
    exact hEng.2.2.2 N (ssbccpBoxCell 2 1) E_hat hStarN hIntNe
      (by rwa [hBoxEq]) (by rwa [hBoxEq]) (by rwa [hBoxEq]) O hOpenO (hSubO.trans hSubInt)
  have hBicCont : ∀ j : Fin m, ContinuousOn (bic_fam j) ((S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2) :=
    fun j => (hSurf_j j).2.2.2.2.1
  have hBicInj : ∀ j : Fin m, Set.InjOn (bic_fam j) ((S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2) :=
    fun j => (hSurf_j j).2.2.2.2.2.1
  have hBicMaps : ∀ j : Fin m, Set.MapsTo (bic_fam j) ((S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2)
      (N.carrier \ N.bdryCarrier) :=
    fun j => (hSurf_j j).2.2.2.2.2.2.1
  have hBicZero : ∀ j : Fin m, ∀ u ∈ (S_fam j).carrier, bic_fam j (u, 0) = pbtcPushLinear (ι_fam j) u :=
    fun j => (hSurf_j j).2.2.2.2.2.2.2.1
  have hBicOpen2 : ∀ j : Fin m, ∃ O_bic2 : Set (Fin N.n → ℝ), IsOpen O_bic2 ∧
      O_bic2 ∩ N.carrier = bic_fam j '' ((S_fam j).carrier ×ˢ Set.Ioo (-2 : ℝ) 2) :=
    fun j => (hSurf_j j).2.2.2.2.2.2.2.2.2.1
  clear hSurf_j hEng
  have hCompOrig : ∀ j : Fin m, IsCompact (S_orig j) :=
    fun j => (hCompSurf (S_fam j)).image (hContPush (ι_fam j))
  have hSubCupPlusPlug : ssbccpCupPlusSet ⊆ ssbcPlugBox := by
    rintro x (⟨hr, hz⟩ | ⟨hr, hz1, hz2⟩)
    · exact ⟨le_trans hr (by norm_num), by rw [hz]; norm_num⟩
    · exact ⟨by linarith, abs_le.mpr ⟨by linarith, hz2⟩⟩
  have hSubCupMinusPlug : ssbccpCupMinusSet ⊆ ssbcPlugBox := by
    rintro x (⟨hr, hz⟩ | ⟨hr, hz1, hz2⟩)
    · exact ⟨le_trans hr (by norm_num), by rw [hz]; norm_num⟩
    · exact ⟨by linarith, abs_le.mpr ⟨hz1, by linarith⟩⟩
  have hPlugInvLeft : ∀ x ∈ ssbcPlugBox, ssbccpPlugInv E_hat (E_hat x) = x := by
    intro x hx
    have hex : ∃ x' ∈ ssbcPlugBox, E_hat x' = E_hat x := ⟨x, hx, rfl⟩
    have hspec := Classical.choose_spec hex
    have heq : ssbccpPlugInv E_hat (E_hat x) = Classical.choose hex := by
      simp only [ssbccpPlugInv, hex, ↓reduceDIte]
    rw [heq]
    exact hInj_Ehat hspec.1 hx hspec.2
  have hContPlugInv : ContinuousOn (ssbccpPlugInv E_hat) (E_hat '' ssbcPlugBox) :=
    hContLeftInv hCompactPlug hCont_Ehat hPlugInvLeft
  have hBicInvLeft : ∀ j : Fin m, ∀ q ∈ (S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2,
      ssbccpBicInvPair S_fam bic_fam j (bic_fam j q) = q := by
    intro j q hq
    have hex : ∃ q' ∈ (S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2, bic_fam j q' = bic_fam j q := ⟨q, hq, rfl⟩
    have hspec := Classical.choose_spec hex
    have heq : ssbccpBicInvPair S_fam bic_fam j (bic_fam j q) = Classical.choose hex := by
      simp only [ssbccpBicInvPair, hex, ↓reduceDIte]
    rw [heq]
    exact hBicInj j hspec.1 hq hspec.2
  have hBicInvZero : ∀ j : Fin m, ∀ u ∈ (S_fam j).carrier,
      (ssbccpBicInvPair S_fam bic_fam j (pbtcPushLinear (ι_fam j) u)).1 = u := by
    intro j u hu
    rw [← hBicZero j u hu, hBicInvLeft j (u, 0) ⟨hu, by norm_num, by norm_num⟩]
  have hContBicInv : ∀ j : Fin m, ContinuousOn (ssbccpBicInvPair S_fam bic_fam j)
      (bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2)) :=
    fun j => hContLeftInv ((hCompSurf (S_fam j)).prod isCompact_Icc) (hBicCont j) (hBicInvLeft j)
  have hOrigUnique : ∀ {j₁ j₂ : Fin m} {p : Fin N.n → ℝ},
      p ∈ S_orig j₁ → p ∈ S_orig j₂ → j₁ = j₂ := by
    rintro j₁ j₂ p ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, heq⟩
    by_contra hne
    have hm1 : pbtcPushLinear (ι_fam j₁) u₁ ∈ bic_fam j₁ '' ((S_fam j₁).carrier ×ˢ Set.Icc (-2 : ℝ) 2) :=
      ⟨(u₁, 0), ⟨hu₁, by norm_num, by norm_num⟩, hBicZero j₁ u₁ hu₁⟩
    have hm2 : pbtcPushLinear (ι_fam j₁) u₁ ∈ bic_fam j₂ '' ((S_fam j₂).carrier ×ˢ Set.Icc (-2 : ℝ) 2) :=
      ⟨(u₂, 0), ⟨hu₂, by norm_num, by norm_num⟩, (hBicZero j₂ u₂ hu₂).trans heq⟩
    exact Set.disjoint_left.mp (hDisj_bic j₁ j₂ hne) hm1 hm2
  have hDisjCups : Disjoint (E_hat '' ssbccpCupPlusSet) (E_hat '' ssbccpCupMinusSet) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    have hx_eq : x₁ = x₂ := hInj_Ehat (hSubCupPlusPlug hx₁) (hSubCupMinusPlug hx₂) heq.symm
    subst hx_eq
    have hz_pos : 1 / 2 ≤ x₁ 2 := by rcases hx₁ with ⟨_, h⟩ | ⟨_, h, _⟩ <;> linarith
    have hz_neg : x₁ 2 ≤ -(1 / 2) := by rcases hx₂ with ⟨_, h⟩ | ⟨_, _, h⟩ <;> linarith
    linarith
  have hC16 : ∀ x ∈ ssbccpCupPlusSet, ∀ τ ∈ Set.Icc (-2 : ℝ) 2,
      B_all (E_hat x, τ) = E_hat (ssbccpCupPlusFwd x τ) := by
    intro x hx τ _
    have hmem : E_hat x ∈ E_hat '' ssbccpCupPlusSet := Set.mem_image_of_mem _ hx
    simp only [B_all, ssbccpBAll, hmem, ↓reduceIte, hPlugInvLeft x (hSubCupPlusPlug hx)]
  have hC17 : ∀ x ∈ ssbccpCupMinusSet, ∀ τ ∈ Set.Icc (-2 : ℝ) 2,
      B_all (E_hat x, τ) = E_hat (reflectZ (ssbccpCupPlusFwd (reflectZ x) τ)) := by
    intro x hx τ _
    have hmem : E_hat x ∈ E_hat '' ssbccpCupMinusSet := Set.mem_image_of_mem _ hx
    have hnot : E_hat x ∉ E_hat '' ssbccpCupPlusSet := Set.disjoint_right.mp hDisjCups hmem
    simp only [B_all, ssbccpBAll, hnot, hmem, ↓reduceIte, hPlugInvLeft x (hSubCupMinusPlug hx)]
  have hCupPlusSubX0 : E_hat '' ssbccpCupPlusSet ⊆ X_0 := by
    rintro _ ⟨x, hx | ⟨hr32, hz1, hz2⟩, rfl⟩
    · rw [hX0_def]; exact Or.inl (Or.inr (Set.mem_image_of_mem _ hx))
    · rw [hX0_def]; left; left
      have hxP : x ∈ ssbcPlugBox := ⟨by linarith, abs_le.mpr ⟨by linarith, hz2⟩⟩
      refine ⟨hRim32_to_Sa x hxP hr32, ?_⟩
      rintro ⟨x', ⟨hx'P, hz'⟩, heq⟩
      have hxx' : x' = x := hInj_Ehat hx'P hxP heq
      subst hxx'
      linarith [(abs_lt.mp hz').2]
  have hCupMinusSubX0 : E_hat '' ssbccpCupMinusSet ⊆ X_0 := by
    rintro _ ⟨x, hx | ⟨hr32, hz1, hz2⟩, rfl⟩
    · rw [hX0_def]; exact Or.inr (Set.mem_image_of_mem _ hx)
    · rw [hX0_def]; left; left
      have hxP : x ∈ ssbcPlugBox := ⟨by linarith, abs_le.mpr ⟨hz1, by linarith⟩⟩
      refine ⟨hRim32_to_Sa x hxP hr32, ?_⟩
      rintro ⟨x', ⟨hx'P, hz'⟩, heq⟩
      have hxx' : x' = x := hInj_Ehat hx'P hxP heq
      subst hxx'
      linarith [(abs_lt.mp hz').1]
  have hX0_cov_le34 : X_0 =
      (E_hat '' {x ∈ ssbccpCupPlusSet | x 2 ≤ 3 / 4}) ∪
      (E_hat '' {x ∈ ssbccpCupMinusSet | -(3 / 4 : ℝ) ≤ x 2}) ∪
      (S_orig j_a \ E_hat '' {x ∈ ssbcPlugBox | |x 2| ≤ 3 / 4}) := by
    ext w
    constructor
    · intro hw
      rw [hX0_def] at hw
      rcases hw with (⟨hwSa, hwNot12⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
      · by_cases hw34 : w ∈ E_hat '' {x ∈ ssbcPlugBox | |x 2| ≤ 3 / 4}
        · rcases hw34 with ⟨y, ⟨hyP, hy34⟩, rfl⟩
          obtain ⟨x, hxP, hrx, hxy_eq⟩ := hSa_inter_plug _ ⟨hwSa, Set.mem_image_of_mem _ hyP⟩
          have hxy : x = y := hInj_Ehat hxP hyP hxy_eq
          subst hxy
          have hz_ge12 : 1 / 2 ≤ |x 2| := by
            by_contra hlt; rw [not_le] at hlt
            exact hwNot12 ⟨x, ⟨hxP, hlt⟩, rfl⟩
          rcases le_total 0 (x 2) with hz0 | hz0
          · left; left
            refine ⟨x, ⟨Or.inr ⟨hrx, ?_, (abs_le.mp hxP.2).2⟩, (abs_le.mp hy34).2⟩, rfl⟩
            rwa [abs_of_nonneg hz0] at hz_ge12
          · left; right
            refine ⟨x, ⟨Or.inr ⟨hrx, (abs_le.mp hxP.2).1, ?_⟩, (abs_le.mp hy34).1⟩, rfl⟩
            rw [abs_of_nonpos hz0] at hz_ge12; linarith
        · exact Or.inr ⟨hwSa, hw34⟩
      · left; left; exact ⟨x, ⟨Or.inl hx, by linarith [hx.2]⟩, rfl⟩
      · left; right; exact ⟨x, ⟨Or.inl hx, by linarith [hx.2]⟩, rfl⟩
    · rintro ((⟨x, ⟨hx, _⟩, rfl⟩ | ⟨x, ⟨hx, _⟩, rfl⟩) | ⟨hwSa, hwNot⟩)
      · exact hCupPlusSubX0 (Set.mem_image_of_mem _ hx)
      · exact hCupMinusSubX0 (Set.mem_image_of_mem _ hx)
      · rw [hX0_def]; left; left
        exact ⟨hwSa, fun ⟨x, ⟨hxP, hz⟩, heq⟩ => hwNot ⟨x, ⟨hxP, by linarith⟩, heq⟩⟩
  have hX0_cov_lt34 : X_0 =
      (E_hat '' ssbccpCupPlusSet) ∪
      (E_hat '' ssbccpCupMinusSet) ∪
      (S_orig j_a \ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 3 / 4}) := by
    ext w
    constructor
    · intro hw
      rw [hX0_cov_le34] at hw
      rcases hw with (⟨x, ⟨hx, _⟩, rfl⟩ | ⟨x, ⟨hx, _⟩, rfl⟩) | ⟨hwSa, hwNot⟩
      · exact Or.inl (Or.inl (Set.mem_image_of_mem _ hx))
      · exact Or.inl (Or.inr (Set.mem_image_of_mem _ hx))
      · exact Or.inr ⟨hwSa, fun ⟨x, ⟨hxP, hz⟩, heq⟩ => hwNot ⟨x, ⟨hxP, le_of_lt hz⟩, heq⟩⟩
    · rintro ((hw | hw) | ⟨hwSa, hwNot⟩)
      · exact hCupPlusSubX0 hw
      · exact hCupMinusSubX0 hw
      · rw [hX0_def]; left; left
        exact ⟨hwSa, fun ⟨x, ⟨hxP, hz⟩, heq⟩ => hwNot ⟨x, ⟨hxP, by linarith⟩, heq⟩⟩
  have hSall_not_cups : ∀ p ∈ S_all,
      p ∉ E_hat '' ssbccpCupPlusSet → p ∉ E_hat '' ssbccpCupMinusSet →
      (p ∈ S_orig j_a ∧ p ∉ E_hat '' ssbcPlugBox) ∨
      ∃ j ∈ Finset.univ.erase j_a, p ∈ S_orig j := by
    intro p hp hnP hnM
    rw [hSall_def] at hp
    rcases hp with hpX | hpIn
    · left
      rw [hX0_def] at hpX
      rcases hpX with (⟨hpSa, hpNot12⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
      · refine ⟨hpSa, fun hpPlug => ?_⟩
        obtain ⟨x, hxP, hrx, rfl⟩ := hSa_inter_plug _ ⟨hpSa, hpPlug⟩
        have hz_ge12 : 1 / 2 ≤ |x 2| := by
          by_contra hlt; rw [not_le] at hlt
          exact hpNot12 ⟨x, ⟨hxP, hlt⟩, rfl⟩
        rcases le_total 0 (x 2) with hz0 | hz0
        · rw [abs_of_nonneg hz0] at hz_ge12
          exact hnP (Set.mem_image_of_mem _ (Or.inr ⟨hrx, hz_ge12, (abs_le.mp hxP.2).2⟩))
        · rw [abs_of_nonpos hz0] at hz_ge12
          exact hnM (Set.mem_image_of_mem _ (Or.inr ⟨hrx, (abs_le.mp hxP.2).1, by linarith⟩))
      · exact False.elim (hnP (Set.mem_image_of_mem _ (Or.inl hx)))
      · exact False.elim (hnM (Set.mem_image_of_mem _ (Or.inl hx)))
    · right
      simpa only [Set.mem_iUnion, exists_prop] using hpIn
  have hActCollarPlug : ∀ u ∈ (S_fam j_a).carrier, ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
      ∀ y ∈ ssbcPlugBox, bic_fam j_a (u, s) = E_hat y →
      ∃ x ∈ ssbcPlugBox, max (|x 0|) (|x 1|) = 3 / 2 ∧ x 2 = y 2 ∧
        E_hat x = pbtcPushLinear (ι_fam j_a) u := by
    intro u hu s hs y hy heq
    have hry_gt1 : 1 < max (|y 0|) (|y 1|) := by
      by_contra hle; rw [not_lt] at hle
      have hy_cube1 : y ∈ closedCube3 1 := by
        intro i; fin_cases i
        · exact le_trans (le_max_left _ _) hle
        · exact le_trans (le_max_right _ _) hle
        · exact hy.2
      have hEN_eq : E_N y = bic_fam j_a (u, s) := (hEhat_cube1 y hy_cube1).symm.trans heq.symm
      have hNotCol : E_N y ∉ ⋃ j : Fin m, bic_fam j '' ((S_fam j).carrier ×ˢ Set.Ioo (-1 : ℝ) 1) :=
        (hHandle.2.2.1 hy_cube1).2
      exact hNotCol (Set.mem_iUnion.mpr ⟨j_a, ⟨(u, s), ⟨hu, hs⟩, hEN_eq.symm⟩⟩)
    set ry := max (|y 0|) (|y 1|)
    have hry_mem : ry ∈ Set.Icc (1 : ℝ) 2 := ⟨le_of_lt hry_gt1, hy.1⟩
    set q := ssbccpRhoSym2D (y 0) (y 1)
    have hq := hRhoI (y 0) (y 1) hry_mem
    have hy_mk : BraidClosure.mkR3 (ssbccpISym2D ry q).1 (ssbccpISym2D ry q).2 (y 2) = y := by
      rw [hq.2, hMkSelf y]
    have hz_mem : y 2 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hy.2
    have hRim_ry := hRimFormula q hq.1 (y 2) hz_mem ry hry_mem
    dsimp only at hRim_ry
    rw [hy_mk] at hRim_ry
    let u_q := (ssbccpBicInvPair S_fam bic_fam j_a (E_N (BraidClosure.mkR3 q.1 q.2 (y 2)))).1
    have hbic_eq : bic_fam j_a (u_q, 3 - 2 * ry) = bic_fam j_a (u, s) :=
      hRim_ry.2.symm.trans heq.symm
    have hq1_mem : (u_q, 3 - 2 * ry) ∈ (S_fam j_a).carrier ×ˢ Set.Icc (-2 : ℝ) 2 :=
      ⟨hRim_ry.1, by linarith [hry_mem.2], by linarith [hry_mem.1]⟩
    have hq2_mem : (u, s) ∈ (S_fam j_a).carrier ×ˢ Set.Icc (-2 : ℝ) 2 :=
      ⟨hu, by linarith [hs.1], by linarith [hs.2]⟩
    have hu_eq : u_q = u := congrArg Prod.fst (hBicInj j_a hq1_mem hq2_mem hbic_eq)
    set xy32 := ssbccpISym2D (3 / 2) q
    have hxy32 := hIRho (3 / 2) ⟨by norm_num, by norm_num⟩ q hq.1
    let x := BraidClosure.mkR3 xy32.1 xy32.2 (y 2)
    have hcx := hMk xy32.1 xy32.2 (y 2)
    have hrx : max (|x 0|) (|x 1|) = 3 / 2 := by rw [hcx.1, hcx.2.1, hxy32.1]
    have hxP : x ∈ ssbcPlugBox := ⟨by linarith, by rw [hcx.2.2]; exact hy.2⟩
    have hRim_32 := hRimFormula q hq.1 (y 2) hz_mem (3 / 2) ⟨by norm_num, by norm_num⟩
    dsimp only at hRim_32
    refine ⟨x, hxP, hrx, hcx.2.2, ?_⟩
    calc E_hat x = bic_fam j_a (u_q, 3 - 2 * (3 / 2 : ℝ)) := hRim_32.2
      _ = bic_fam j_a (u, 0) := by rw [hu_eq]; ring_nf
      _ = pbtcPushLinear (ι_fam j_a) u := hBicZero j_a u hu
  have hBAll_third : ∀ (j : Fin m) (u : Fin (S_fam j).n → ℝ), u ∈ (S_fam j).carrier →
      ∀ τ : ℝ, pbtcPushLinear (ι_fam j) u ∉ E_hat '' ssbccpCupPlusSet →
      pbtcPushLinear (ι_fam j) u ∉ E_hat '' ssbccpCupMinusSet →
      B_all (pbtcPushLinear (ι_fam j) u, τ) = bic_fam j (u, τ / 8) := by
    intro j u hu τ hnP hnM
    let p := pbtcPushLinear (ι_fam j) u
    have hex : ∃ j' : Fin m, p ∈ pbtcPushLinear (ι_fam j') '' (S_fam j').carrier :=
      ⟨j, Set.mem_image_of_mem _ hu⟩
    have hj_eq : Classical.choose hex = j :=
      hOrigUnique (Classical.choose_spec hex) (Set.mem_image_of_mem _ hu)
    unfold B_all ssbccpBAll
    dsimp only
    rw [if_neg hnP, if_neg hnM, dif_pos hex, hj_eq, hBicInvZero j u hu]
  have hC20 : ∀ j : Fin m, ∀ u ∈ (S_fam j).carrier, ∀ τ ∈ Set.Icc (-2 : ℝ) 2,
      (j ≠ j_a ∨ pbtcPushLinear (ι_fam j) u ∉ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 3 / 4}) →
      B_all (pbtcPushLinear (ι_fam j) u, τ) = bic_fam j (u, τ / 8) ∧
      (j = j_a → pbtcPushLinear (ι_fam j) u ∉ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 3 / 4} →
        bic_fam j (u, τ / 8) ∉ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 3 / 4}) := by
    intro j
    rcases eq_or_ne j_a j with rfl | hj
    · intro u hu τ hτ hCond
      set p := pbtcPushLinear (ι_fam j_a) u
      have hs_mem : τ / 8 ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hSec : j_a = j_a → p ∉ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 3 / 4} →
          bic_fam j_a (u, τ / 8) ∉ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 3 / 4} := by
        rintro _ hpNot ⟨y, ⟨hyP, hy34⟩, heq⟩
        obtain ⟨x, hxP, _, hxz, hx_eq⟩ := hActCollarPlug u hu (τ / 8) hs_mem y hyP heq.symm
        exact hpNot ⟨x, ⟨hxP, by rwa [hxz]⟩, hx_eq⟩
      refine ⟨?_, hSec⟩
      have hpNot34 : p ∉ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 3 / 4} := by
        rcases hCond with hne | hnot
        · exact False.elim (hne rfl)
        · exact hnot
      by_cases hpPlug : p ∈ E_hat '' ssbcPlugBox
      · obtain ⟨x, hxP, hrx, hx_eq⟩ := hSa_inter_plug _ ⟨Set.mem_image_of_mem _ hu, hpPlug⟩
        have hz_ge34 : 3 / 4 ≤ |x 2| := by
          by_contra hlt; rw [not_le] at hlt
          exact hpNot34 ⟨x, ⟨hxP, hlt⟩, hx_eq⟩
        set q := ssbccpRhoSym2D (x 0) (x 1)
        have hq := hRhoI (x 0) (x 1) ⟨by linarith, by linarith⟩
        have hx_mk : BraidClosure.mkR3 (ssbccpISym2D (3 / 2) q).1 (ssbccpISym2D (3 / 2) q).2 (x 2) = x := by
          rw [← hrx, hq.2, hMkSelf x]
        have hz_mem : x 2 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hxP.2
        have hRim_32 := hRimFormula q hq.1 (x 2) hz_mem (3 / 2) ⟨by norm_num, by norm_num⟩
        dsimp only at hRim_32
        rw [hx_mk] at hRim_32
        let u_q := (ssbccpBicInvPair S_fam bic_fam j_a (E_N (BraidClosure.mkR3 q.1 q.2 (x 2)))).1
        have hu_eq : u_q = u := by
          have h1 : bic_fam j_a (u_q, 0) = bic_fam j_a (u, 0) := by
            calc bic_fam j_a (u_q, 0)
                = bic_fam j_a (u_q, 3 - 2 * (3 / 2 : ℝ)) := by ring_nf
              _ = E_hat x := hRim_32.2.symm
              _ = p := hx_eq
              _ = bic_fam j_a (u, 0) := (hBicZero j_a u hu).symm
          have hq1_m : (u_q, (0 : ℝ)) ∈ (S_fam j_a).carrier ×ˢ Set.Icc (-2 : ℝ) 2 :=
            ⟨hRim_32.1, by norm_num, by norm_num⟩
          have hq2_m : (u, (0 : ℝ)) ∈ (S_fam j_a).carrier ×ˢ Set.Icc (-2 : ℝ) 2 :=
            ⟨hu, by norm_num, by norm_num⟩
          exact congrArg Prod.fst (hBicInj j_a hq1_m hq2_m h1)
        set r' := 3 / 2 - τ / 16
        have hr'_mem : r' ∈ Set.Icc (1 : ℝ) 2 :=
          ⟨by dsimp [r']; linarith [hτ.2], by dsimp [r']; linarith [hτ.1]⟩
        set xy := ssbccpISym2D r' q
        have hRim_r' := hRimFormula q hq.1 (x 2) hz_mem r' hr'_mem
        dsimp only at hRim_r'
        have hTarget : E_hat (BraidClosure.mkR3 xy.1 xy.2 (x 2)) = bic_fam j_a (u, τ / 8) := by
          calc E_hat (BraidClosure.mkR3 xy.1 xy.2 (x 2))
              = bic_fam j_a (u_q, 3 - 2 * r') := hRim_r'.2
            _ = bic_fam j_a (u, τ / 8) := by rw [hu_eq]; dsimp [r']; ring_nf
        dsimp only [p]
        rw [← hx_eq]
        rcases le_total 0 (x 2) with hz0 | hz0
        · rw [abs_of_nonneg hz0] at hz_ge34
          have hxCup : x ∈ ssbccpCupPlusSet :=
            Or.inr ⟨hrx, by linarith, (abs_le.mp hxP.2).2⟩
          rw [hC16 x hxCup τ hτ, (hBand34 x hxCup hz_ge34 τ hτ).2, hTarget]
        · rw [abs_of_nonpos hz0] at hz_ge34
          have hxCup : x ∈ ssbccpCupMinusSet :=
            Or.inr ⟨hrx, (abs_le.mp hxP.2).1, by linarith⟩
          have hrx_refl : reflectZ x ∈ ssbccpCupPlusSet := hReflMinusPlus hxCup
          have hc_rx := hReflCoord x
          have hz_rx : 3 / 4 ≤ (reflectZ x) 2 := by rw [hc_rx.2.2]; linarith
          have hq_rx : ssbccpRhoSym2D ((reflectZ x) 0) ((reflectZ x) 1) = q := by
            rw [hc_rx.1, hc_rx.2.1]
          have hFwd_rx : ssbccpCupPlusFwd (reflectZ x) τ = BraidClosure.mkR3 xy.1 xy.2 (-(x 2)) := by
            have hb := (hBand34 (reflectZ x) hrx_refl hz_rx τ hτ).2
            dsimp only at hb
            rw [hq_rx, hc_rx.2.2] at hb
            exact hb
          have hRefl_back : reflectZ (BraidClosure.mkR3 xy.1 xy.2 (-(x 2))) =
              BraidClosure.mkR3 xy.1 xy.2 (x 2) := by
            have hc_mk := hMk xy.1 xy.2 (-(x 2))
            have hc_rf := hReflCoord (BraidClosure.mkR3 xy.1 xy.2 (-(x 2)))
            calc reflectZ (BraidClosure.mkR3 xy.1 xy.2 (-(x 2)))
                = BraidClosure.mkR3 ((reflectZ (BraidClosure.mkR3 xy.1 xy.2 (-(x 2)))) 0)
                    ((reflectZ (BraidClosure.mkR3 xy.1 xy.2 (-(x 2)))) 1)
                    ((reflectZ (BraidClosure.mkR3 xy.1 xy.2 (-(x 2)))) 2) := (hMkSelf _).symm
              _ = BraidClosure.mkR3 xy.1 xy.2 (x 2) := by
                  rw [hc_rf.1, hc_rf.2.1, hc_rf.2.2, hc_mk.1, hc_mk.2.1, hc_mk.2.2, neg_neg]
          rw [hC17 x hxCup τ hτ, hFwd_rx, hRefl_back, hTarget]
      · exact hBAll_third j_a u hu τ
          (fun h => hpPlug (Set.image_mono hSubCupPlusPlug h))
          (fun h => hpPlug (Set.image_mono hSubCupMinusPlug h))
    · intro u hu τ _ _
      set p := pbtcPushLinear (ι_fam j) u
      refine ⟨?_, fun h => False.elim (hj h.symm)⟩
      have hpNotPlug : p ∉ E_hat '' ssbcPlugBox := by
        intro hpP
        have hpBic : p ∈ bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc (-1 : ℝ) 1) :=
          ⟨(u, 0), ⟨hu, by norm_num, by norm_num⟩, hBicZero j u hu⟩
        exact Set.disjoint_left.mp (hDisj_inact j hj.symm) hpP hpBic
      exact hBAll_third j u hu τ
        (fun h => hpNotPlug (Set.image_mono hSubCupPlusPlug h))
        (fun h => hpNotPlug (Set.image_mono hSubCupMinusPlug h))
  have hC1 : ContinuousOn B_all (S_all ×ˢ Set.Icc (-2 : ℝ) 2) := by
    let O_34 : Set R3 := {x : R3 | max (|x 0|) (|x 1|) < 2 ∧ |x 2| < 3 / 4}
    have hOpen34 : IsOpen O_34 :=
      (isOpen_lt ((hContCoord 0).abs.max (hContCoord 1).abs) continuous_const).inter
        (isOpen_lt (hContCoord 2).abs continuous_const)
    obtain ⟨O_amb34, hOpenAmb34, hAmb34_eq⟩ :=
      hAmbOpenBox O_34 hOpen34 (fun x hx => ⟨hx.1, by linarith [hx.2]⟩)
    let C_a_ext : Set (Fin N.n → ℝ) := S_orig j_a \ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 3 / 4}
    have hCa_eq : C_a_ext = S_orig j_a \ O_amb34 := by
      ext w
      simp only [C_a_ext, Set.mem_sdiff]
      refine and_congr_right fun hwSa => not_congr ?_
      have hwCarr : w ∈ N.carrier := by
        rcases hwSa with ⟨u, hu, rfl⟩
        rw [← hBicZero j_a u hu]
        exact (hBicMaps j_a ⟨hu, by norm_num, by norm_num⟩).1
      have hMemAmb : w ∈ O_amb34 ↔ w ∈ E_hat '' O_34 := by
        rw [← hAmb34_eq]; exact ⟨fun h => ⟨h, hwCarr⟩, fun h => h.1⟩
      rw [hMemAmb]
      constructor
      · rintro ⟨x, ⟨hxP, hz34⟩, rfl⟩
        obtain ⟨x', hx'P, hrx', hx'_eq⟩ := hSa_inter_plug _ ⟨hwSa, Set.mem_image_of_mem _ hxP⟩
        have hxx' : x' = x := hInj_Ehat hx'P hxP hx'_eq
        subst hxx'
        exact ⟨x', ⟨by linarith, hz34⟩, rfl⟩
      · rintro ⟨x, ⟨hrx, hz34⟩, rfl⟩
        exact ⟨x, ⟨⟨le_of_lt hrx, by linarith⟩, hz34⟩, rfl⟩
    have hClCa : IsClosed C_a_ext := by
      rw [hCa_eq]
      exact ((hCompOrig j_a).diff hOpenAmb34).isClosed
    let I2 := Set.Icc (-2 : ℝ) 2
    let D_plus := (E_hat '' ssbccpCupPlusSet) ×ˢ I2
    let D_minus := (E_hat '' ssbccpCupMinusSet) ×ˢ I2
    let D_a := C_a_ext ×ˢ I2
    let D_inact := ⋃ j ∈ Finset.univ.erase j_a, (S_orig j ×ˢ I2)
    have hClPlus : IsClosed D_plus :=
      ((hCompactCupPlus.image_of_continuousOn (hCont_Ehat.mono hSubCupPlusPlug)).isClosed).prod isClosed_Icc
    have hClMinus : IsClosed D_minus :=
      ((hCompactCupMinus.image_of_continuousOn (hCont_Ehat.mono hSubCupMinusPlug)).isClosed).prod isClosed_Icc
    have hClDa : IsClosed D_a := hClCa.prod isClosed_Icc
    have hCov : S_all ×ˢ I2 = ((D_plus ∪ D_minus) ∪ D_a) ∪ D_inact := by
      have hInactEq : (⋃ j ∈ Finset.univ.erase j_a, S_orig j) ×ˢ I2 = D_inact := by
        ext ⟨p, τ⟩
        simp only [D_inact, Set.mem_prod, Set.mem_iUnion, exists_prop]
        exact ⟨fun ⟨⟨j, hj, hp⟩, hτ⟩ => ⟨j, hj, hp, hτ⟩, fun ⟨j, hj, hp, hτ⟩ => ⟨⟨j, hj, hp⟩, hτ⟩⟩
      rw [hSall_def, Set.union_prod, hInactEq, hX0_cov_lt34, Set.union_prod, Set.union_prod]
    have hContPlus : ContinuousOn B_all D_plus := by
      have hSub1 : Set.MapsTo (fun q : (Fin N.n → ℝ) × ℝ => ssbccpPlugInv E_hat q.1) D_plus ssbccpCupPlusSet := by
        rintro ⟨_, τ⟩ ⟨⟨x, hx, rfl⟩, _⟩
        dsimp only
        rw [hPlugInvLeft x (hSubCupPlusPlug hx)]
        exact hx
      have hContInv1 : ContinuousOn (fun q : (Fin N.n → ℝ) × ℝ => ssbccpPlugInv E_hat q.1) D_plus :=
        (hContPlugInv.mono (Set.image_mono hSubCupPlusPlug)).comp continuous_fst.continuousOn (fun _ hq => hq.1)
      have hContFwd1 : ContinuousOn
          (fun q : (Fin N.n → ℝ) × ℝ => ssbccpCupPlusFwd (ssbccpPlugInv E_hat q.1) q.2) D_plus :=
        hContCupFwd.comp (hContInv1.prodMk continuous_snd.continuousOn) (fun q hq => ⟨hSub1 hq, hq.2⟩)
      refine (hCont_Ehat.comp hContFwd1 (fun q hq => (hCupFwdProps _ (hSub1 hq) q.2 hq.2).1)).congr ?_
      rintro ⟨_, τ⟩ ⟨⟨x, hx, rfl⟩, hτ⟩
      dsimp only [Function.comp_apply] at *
      rw [hC16 x hx τ hτ, hPlugInvLeft x (hSubCupPlusPlug hx)]
    have hContMinus : ContinuousOn B_all D_minus := by
      have hSub1 : Set.MapsTo (fun q : (Fin N.n → ℝ) × ℝ => reflectZ (ssbccpPlugInv E_hat q.1)) D_minus
          ssbccpCupPlusSet := by
        rintro ⟨_, τ⟩ ⟨⟨x, hx, rfl⟩, _⟩
        dsimp only
        rw [hPlugInvLeft x (hSubCupMinusPlug hx)]
        exact hReflMinusPlus hx
      have hContInv1 : ContinuousOn (fun q : (Fin N.n → ℝ) × ℝ => reflectZ (ssbccpPlugInv E_hat q.1)) D_minus :=
        hContRefl.comp_continuousOn ((hContPlugInv.mono (Set.image_mono hSubCupMinusPlug)).comp
          continuous_fst.continuousOn (fun _ hq => hq.1))
      have hContFwd1 : ContinuousOn
          (fun q : (Fin N.n → ℝ) × ℝ => reflectZ (ssbccpCupPlusFwd (reflectZ (ssbccpPlugInv E_hat q.1)) q.2))
          D_minus :=
        hContRefl.comp_continuousOn (hContCupFwd.comp (hContInv1.prodMk continuous_snd.continuousOn)
          (fun q hq => ⟨hSub1 hq, hq.2⟩))
      refine (hCont_Ehat.comp hContFwd1
        (fun q hq => hReflPlug (hCupFwdProps _ (hSub1 hq) q.2 hq.2).1)).congr ?_
      rintro ⟨_, τ⟩ ⟨⟨x, hx, rfl⟩, hτ⟩
      dsimp only [Function.comp_apply] at *
      rw [hC17 x hx τ hτ, hPlugInvLeft x (hSubCupMinusPlug hx)]
    have hContOrigPiece : ∀ (j : Fin m) (S_sub : Set (Fin N.n → ℝ)),
        S_sub ⊆ S_orig j →
        (∀ u ∈ (S_fam j).carrier, pbtcPushLinear (ι_fam j) u ∈ S_sub →
          ∀ τ ∈ I2, B_all (pbtcPushLinear (ι_fam j) u, τ) = bic_fam j (u, τ / 8)) →
        ContinuousOn B_all (S_sub ×ˢ I2) := by
      intro j S_sub hSub heval
      have hSubBic : S_sub ⊆ bic_fam j '' ((S_fam j).carrier ×ˢ I2) := by
        intro p hp
        rcases hSub hp with ⟨u, hu, rfl⟩
        exact ⟨(u, 0), ⟨hu, by norm_num, by norm_num⟩, hBicZero j u hu⟩
      have hContU : ContinuousOn
          (fun q : (Fin N.n → ℝ) × ℝ => (ssbccpBicInvPair S_fam bic_fam j q.1).1) (S_sub ×ˢ I2) :=
        continuous_fst.comp_continuousOn ((hContBicInv j).comp continuous_fst.continuousOn
          (fun _ hq => hSubBic hq.1))
      have hSubDom : Set.MapsTo
          (fun q : (Fin N.n → ℝ) × ℝ => ((ssbccpBicInvPair S_fam bic_fam j q.1).1, q.2 / 8))
          (S_sub ×ˢ I2) ((S_fam j).carrier ×ˢ I2) := by
        rintro ⟨p, τ⟩ ⟨hp, hτ⟩
        dsimp only at *
        rcases hSub hp with ⟨u, hu, rfl⟩
        rw [hBicInvZero j u hu]
        exact ⟨hu, by linarith [hτ.1], by linarith [hτ.2]⟩
      refine ((hBicCont j).comp (hContU.prodMk (continuous_snd.div_const 8).continuousOn) hSubDom).congr ?_
      rintro ⟨p, τ⟩ ⟨hp, hτ⟩
      dsimp only [Function.comp_apply] at *
      rcases hSub hp with ⟨u, hu, rfl⟩
      rw [heval u hu hp τ hτ, hBicInvZero j u hu]
    have hContDa : ContinuousOn B_all D_a :=
      hContOrigPiece j_a C_a_ext Set.sdiff_subset (fun u hu hp τ hτ => (hC20 j_a u hu τ hτ (Or.inr hp.2)).1)
    have hInact : ∀ s : Finset (Fin m), s ⊆ Finset.univ.erase j_a →
        IsClosed (⋃ j ∈ s, (S_orig j ×ˢ I2)) ∧
        ContinuousOn B_all (⋃ j ∈ s, (S_orig j ×ˢ I2)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          intro _
          simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
          exact ⟨isClosed_empty, continuousOn_empty B_all⟩
      | @insert j s hjs ih =>
          intro hsub
          have hj_mem : j ∈ Finset.univ.erase j_a := hsub (Finset.mem_insert_self j s)
          have hj_ne : j ≠ j_a := (Finset.mem_erase.mp hj_mem).1
          have hs_sub : s ⊆ Finset.univ.erase j_a :=
            fun k hk => hsub (Finset.mem_insert_of_mem hk)
          obtain ⟨hClS, hContS⟩ := ih hs_sub
          have hClJ : IsClosed (S_orig j ×ˢ I2) := ((hCompOrig j).isClosed).prod isClosed_Icc
          have hContJ : ContinuousOn B_all (S_orig j ×ˢ I2) :=
            hContOrigPiece j (S_orig j) Set.Subset.rfl
              (fun u hu _ τ hτ => (hC20 j u hu τ hτ (Or.inl hj_ne)).1)
          have hUnionEq : (⋃ k ∈ insert j s, (S_orig k ×ˢ I2)) =
              (S_orig j ×ˢ I2) ∪ ⋃ k ∈ s, (S_orig k ×ˢ I2) := by
            ext z
            simp only [Finset.mem_insert, Set.mem_iUnion, Set.mem_union, exists_prop]
            exact ⟨fun ⟨k, hk, hz⟩ => hk.elim (fun h => Or.inl (h ▸ hz)) (fun h => Or.inr ⟨k, h, hz⟩),
              fun h => h.elim (fun hz => ⟨j, Or.inl rfl, hz⟩) (fun ⟨k, hk, hz⟩ => ⟨k, Or.inr hk, hz⟩)⟩
          rw [hUnionEq]
          exact ⟨hClJ.union hClS, hContJ.union_of_isClosed hContS hClJ hClS⟩
    obtain ⟨hClInact, hContInact⟩ := hInact (Finset.univ.erase j_a) Finset.Subset.rfl
    rw [hCov]
    exact (((hContPlus.union_of_isClosed hContMinus hClPlus hClMinus).union_of_isClosed
      hContDa (hClPlus.union hClMinus) hClDa).union_of_isClosed
      hContInact ((hClPlus.union hClMinus).union hClDa) hClInact)
  have hOutsideMissesPlug : ∀ p ∈ S_all,
      p ∉ E_hat '' ssbccpCupPlusSet → p ∉ E_hat '' ssbccpCupMinusSet →
      ∀ τ ∈ Set.Icc (-2 : ℝ) 2, B_all (p, τ) ∉ E_hat '' ssbcPlugBox := by
    intro p hp hnP hnM τ hτ
    rcases hSall_not_cups p hp hnP hnM with ⟨⟨u, hu, rfl⟩, hpNotPlug⟩ | ⟨j, hjErase, ⟨u, hu, rfl⟩⟩
    · rw [hBAll_third j_a u hu τ hnP hnM]
      rintro ⟨y, hyP, heq⟩
      obtain ⟨x, hxP, _, _, hx_eq⟩ :=
        hActCollarPlug u hu (τ / 8) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ y hyP heq.symm
      exact hpNotPlug ⟨x, hxP, hx_eq⟩
    · have hj_ne : j ≠ j_a := (Finset.mem_erase.mp hjErase).1
      rw [(hC20 j u hu τ hτ (Or.inl hj_ne)).1]
      intro hmem
      have hbic_mem : bic_fam j (u, τ / 8) ∈ bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc (-1 : ℝ) 1) :=
        ⟨(u, τ / 8), ⟨hu, by linarith [hτ.1], by linarith [hτ.2]⟩, rfl⟩
      exact Set.disjoint_left.mp (hDisj_inact j hj_ne) hmem hbic_mem
  have hC2 : Set.InjOn B_all (S_all ×ˢ Set.Icc (-2 : ℝ) 2) := by
    rintro ⟨p₁, τ₁⟩ ⟨hp₁, hτ₁⟩ ⟨p₂, τ₂⟩ ⟨hp₂, hτ₂⟩ heq
    by_cases h1P : p₁ ∈ E_hat '' ssbccpCupPlusSet
    · rcases h1P with ⟨x₁, hx₁, rfl⟩
      have hB1 := hC16 x₁ hx₁ τ₁ hτ₁
      have hFwd1 := hCupFwdProps x₁ hx₁ τ₁ hτ₁
      have hwPlug : B_all (E_hat x₁, τ₁) ∈ E_hat '' ssbcPlugBox :=
        by rw [hB1]; exact Set.mem_image_of_mem _ hFwd1.1
      by_cases h2P : p₂ ∈ E_hat '' ssbccpCupPlusSet
      · rcases h2P with ⟨x₂, hx₂, rfl⟩
        have hB2 := hC16 x₂ hx₂ τ₂ hτ₂
        have hFwd2 := hCupFwdProps x₂ hx₂ τ₂ hτ₂
        have hy_eq : ssbccpCupPlusFwd x₁ τ₁ = ssbccpCupPlusFwd x₂ τ₂ :=
          hInj_Ehat hFwd1.1 hFwd2.1 (hB1.symm.trans (heq.trans hB2))
        have hpair : (x₁, τ₁) = (x₂, τ₂) :=
          hFwd1.2.2.2.1.symm.trans ((congrArg ssbccpCupPlusInv hy_eq).trans hFwd2.2.2.2.1)
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hpair
        rfl
      · by_cases h2M : p₂ ∈ E_hat '' ssbccpCupMinusSet
        · exfalso
          rcases h2M with ⟨x₂, hx₂, rfl⟩
          have hB2 := hC17 x₂ hx₂ τ₂ hτ₂
          have hFwd2 := hCupFwdProps (reflectZ x₂) (hReflMinusPlus hx₂) τ₂ hτ₂
          have hy_eq : ssbccpCupPlusFwd x₁ τ₁ = reflectZ (ssbccpCupPlusFwd (reflectZ x₂) τ₂) :=
            hInj_Ehat hFwd1.1 (hReflPlug hFwd2.1) (hB1.symm.trans (heq.trans hB2))
          have hz1 : (3 / 8 : ℝ) ≤ (ssbccpCupPlusFwd x₁ τ₁) 2 := hFwd1.2.1
          have hz2 : (reflectZ (ssbccpCupPlusFwd (reflectZ x₂) τ₂)) 2 ≤ -(3 / 8) := by
            rw [(hReflCoord _).2.2]; linarith [hFwd2.2.1]
          rw [hy_eq] at hz1; linarith
        · exfalso
          exact hOutsideMissesPlug p₂ hp₂ h2P h2M τ₂ hτ₂ (heq ▸ hwPlug)
    · by_cases h1M : p₁ ∈ E_hat '' ssbccpCupMinusSet
      · rcases h1M with ⟨x₁, hx₁, rfl⟩
        have hB1 := hC17 x₁ hx₁ τ₁ hτ₁
        have hFwd1 := hCupFwdProps (reflectZ x₁) (hReflMinusPlus hx₁) τ₁ hτ₁
        have hwPlug : B_all (E_hat x₁, τ₁) ∈ E_hat '' ssbcPlugBox :=
          by rw [hB1]; exact Set.mem_image_of_mem _ (hReflPlug hFwd1.1)
        by_cases h2P : p₂ ∈ E_hat '' ssbccpCupPlusSet
        · exfalso
          rcases h2P with ⟨x₂, hx₂, rfl⟩
          have hB2 := hC16 x₂ hx₂ τ₂ hτ₂
          have hFwd2 := hCupFwdProps x₂ hx₂ τ₂ hτ₂
          have hy_eq : reflectZ (ssbccpCupPlusFwd (reflectZ x₁) τ₁) = ssbccpCupPlusFwd x₂ τ₂ :=
            hInj_Ehat (hReflPlug hFwd1.1) hFwd2.1 (hB1.symm.trans (heq.trans hB2))
          have hz1 : (reflectZ (ssbccpCupPlusFwd (reflectZ x₁) τ₁)) 2 ≤ -(3 / 8) := by
            rw [(hReflCoord _).2.2]; linarith [hFwd1.2.1]
          have hz2 : (3 / 8 : ℝ) ≤ (ssbccpCupPlusFwd x₂ τ₂) 2 := hFwd2.2.1
          rw [hy_eq] at hz1; linarith
        · by_cases h2M : p₂ ∈ E_hat '' ssbccpCupMinusSet
          · rcases h2M with ⟨x₂, hx₂, rfl⟩
            have hB2 := hC17 x₂ hx₂ τ₂ hτ₂
            have hFwd2 := hCupFwdProps (reflectZ x₂) (hReflMinusPlus hx₂) τ₂ hτ₂
            have hy_eq : reflectZ (ssbccpCupPlusFwd (reflectZ x₁) τ₁) =
                reflectZ (ssbccpCupPlusFwd (reflectZ x₂) τ₂) :=
              hInj_Ehat (hReflPlug hFwd1.1) (hReflPlug hFwd2.1) (hB1.symm.trans (heq.trans hB2))
            have hy_eq' : ssbccpCupPlusFwd (reflectZ x₁) τ₁ = ssbccpCupPlusFwd (reflectZ x₂) τ₂ := by
              calc ssbccpCupPlusFwd (reflectZ x₁) τ₁
                  = reflectZ (reflectZ (ssbccpCupPlusFwd (reflectZ x₁) τ₁)) := (hReflInv _).symm
                _ = reflectZ (reflectZ (ssbccpCupPlusFwd (reflectZ x₂) τ₂)) := by rw [hy_eq]
                _ = ssbccpCupPlusFwd (reflectZ x₂) τ₂ := hReflInv _
            have hpair : (reflectZ x₁, τ₁) = (reflectZ x₂, τ₂) :=
              hFwd1.2.2.2.1.symm.trans ((congrArg ssbccpCupPlusInv hy_eq').trans hFwd2.2.2.2.1)
            obtain ⟨hrx_eq, rfl⟩ := Prod.ext_iff.mp hpair
            dsimp only at hrx_eq
            have hx_eq : x₁ = x₂ := by
              rw [← hReflInv x₁, hrx_eq, hReflInv x₂]
            rw [hx_eq]
          · exfalso
            exact hOutsideMissesPlug p₂ hp₂ h2P h2M τ₂ hτ₂ (heq ▸ hwPlug)
      · have hwNot1 := hOutsideMissesPlug p₁ hp₁ h1P h1M τ₁ hτ₁
        have h2P : p₂ ∉ E_hat '' ssbccpCupPlusSet := by
          rintro ⟨x₂, hx₂, rfl⟩
          exact hwNot1 (heq.symm ▸ (hC16 x₂ hx₂ τ₂ hτ₂ ▸ Set.mem_image_of_mem _ (hCupFwdProps x₂ hx₂ τ₂ hτ₂).1))
        have h2M : p₂ ∉ E_hat '' ssbccpCupMinusSet := by
          rintro ⟨x₂, hx₂, rfl⟩
          exact hwNot1 (heq.symm ▸ (hC17 x₂ hx₂ τ₂ hτ₂ ▸ Set.mem_image_of_mem _
            (hReflPlug (hCupFwdProps (reflectZ x₂) (hReflMinusPlus hx₂) τ₂ hτ₂).1)))
        obtain ⟨j₁, u₁, hu₁, rfl⟩ : ∃ j₁ : Fin m, ∃ u₁ ∈ (S_fam j₁).carrier, pbtcPushLinear (ι_fam j₁) u₁ = p₁ := by
          rcases hSall_not_cups p₁ hp₁ h1P h1M with ⟨⟨u, hu, rfl⟩, _⟩ | ⟨j, _, ⟨u, hu, rfl⟩⟩
          · exact ⟨j_a, u, hu, rfl⟩
          · exact ⟨j, u, hu, rfl⟩
        obtain ⟨j₂, u₂, hu₂, rfl⟩ : ∃ j₂ : Fin m, ∃ u₂ ∈ (S_fam j₂).carrier, pbtcPushLinear (ι_fam j₂) u₂ = p₂ := by
          rcases hSall_not_cups p₂ hp₂ h2P h2M with ⟨⟨u, hu, rfl⟩, _⟩ | ⟨j, _, ⟨u, hu, rfl⟩⟩
          · exact ⟨j_a, u, hu, rfl⟩
          · exact ⟨j, u, hu, rfl⟩
        rw [hBAll_third j₁ u₁ hu₁ τ₁ h1P h1M, hBAll_third j₂ u₂ hu₂ τ₂ h2P h2M] at heq
        have hj_eq : j₁ = j₂ := by
          by_contra hne
          exact Set.disjoint_left.mp (hDisj_bic j₁ j₂ hne)
            ⟨(u₁, τ₁ / 8), ⟨hu₁, by linarith [hτ₁.1], by linarith [hτ₁.2]⟩, rfl⟩
            ⟨(u₂, τ₂ / 8), ⟨hu₂, by linarith [hτ₂.1], by linarith [hτ₂.2]⟩, heq.symm⟩
        subst hj_eq
        have hpair := hBicInj j₁ ⟨hu₁, by linarith [hτ₁.1], by linarith [hτ₁.2]⟩
          ⟨hu₂, by linarith [hτ₂.1], by linarith [hτ₂.2]⟩ heq
        have hu_eq : u₁ = u₂ := congrArg Prod.fst hpair
        have hs_eq : τ₁ / 8 = τ₂ / 8 := congrArg Prod.snd hpair
        exact Prod.ext (by rw [hu_eq]) (by linarith)
  have hC3 : Set.MapsTo B_all (S_all ×ˢ Set.Icc (-2 : ℝ) 2)
      {w ∈ N.carrier \ N.bdryCarrier | pecsLinEval u_N w ∈ Set.Ioo c_in c_out} := by
    rintro ⟨p, τ⟩ ⟨hp, hτ⟩
    by_cases hP : p ∈ E_hat '' ssbccpCupPlusSet
    · rcases hP with ⟨x, hx, rfl⟩
      rw [hC16 x hx τ hτ]
      exact hMaps_Ehat (hCupFwdProps x hx τ hτ).1
    · by_cases hM : p ∈ E_hat '' ssbccpCupMinusSet
      · rcases hM with ⟨x, hx, rfl⟩
        rw [hC17 x hx τ hτ]
        exact hMaps_Ehat (hReflPlug (hCupFwdProps (reflectZ x) (hReflMinusPlus hx) τ hτ).1)
      · obtain ⟨j, u, hu, rfl⟩ : ∃ j : Fin m, ∃ u ∈ (S_fam j).carrier, pbtcPushLinear (ι_fam j) u = p := by
          rcases hSall_not_cups p hp hP hM with ⟨⟨u, hu, rfl⟩, _⟩ | ⟨j, _, ⟨u, hu, rfl⟩⟩
          · exact ⟨j_a, u, hu, rfl⟩
          · exact ⟨j, u, hu, rfl⟩
        rw [hBAll_third j u hu τ hP hM]
        have hq : (u, τ / 8) ∈ (S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2 :=
          ⟨hu, by linarith [hτ.1], by linarith [hτ.2]⟩
        exact ⟨hBicMaps j hq, hBic_u j (u, τ / 8) hq⟩
  have hC4 : ∀ p ∈ S_all, B_all (p, 0) = p := by
    intro p hp
    have h0 : (0 : ℝ) ∈ Set.Icc (-2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
    by_cases hP : p ∈ E_hat '' ssbccpCupPlusSet
    · rcases hP with ⟨x, hx, rfl⟩
      rw [hC16 x hx 0 h0, (hCupFwdProps x hx 0 h0).2.2.2.2.1 rfl]
    · by_cases hM : p ∈ E_hat '' ssbccpCupMinusSet
      · rcases hM with ⟨x, hx, rfl⟩
        rw [hC17 x hx 0 h0, (hCupFwdProps (reflectZ x) (hReflMinusPlus hx) 0 h0).2.2.2.2.1 rfl, hReflInv x]
      · obtain ⟨j, u, hu, rfl⟩ : ∃ j : Fin m, ∃ u ∈ (S_fam j).carrier, pbtcPushLinear (ι_fam j) u = p := by
          rcases hSall_not_cups p hp hP hM with ⟨⟨u, hu, rfl⟩, _⟩ | ⟨j, _, ⟨u, hu, rfl⟩⟩
          · exact ⟨j_a, u, hu, rfl⟩
          · exact ⟨j, u, hu, rfl⟩
        rw [hBAll_third j u hu 0 hP hM, show (0 : ℝ) / 8 = 0 by ring, hBicZero j u hu]
  have hCollarInvLeft : ∀ q ∈ S_all ×ˢ Set.Icc (-2 : ℝ) 2,
      ssbccpCollarInv S_all B_all (B_all q) = q := by
    intro q hq
    have hex : ∃ q' ∈ S_all ×ˢ Set.Icc (-2 : ℝ) 2, B_all q' = B_all q := ⟨q, hq, rfl⟩
    have hspec := Classical.choose_spec hex
    have heq : ssbccpCollarInv S_all B_all (B_all q) = Classical.choose hex := by
      simp only [ssbccpCollarInv, hex, ↓reduceDIte]
    rw [heq]
    exact hC2 hspec.1 hq hspec.2
  have hC7 : ∀ q ∈ S_all ×ˢ Set.Icc (-2 : ℝ) 2, π_surf (B_all q) = q.1 ∧ τ_B (B_all q) = q.2 := by
    intro q hq
    dsimp only [π_surf, τ_B]
    rw [hCollarInvLeft q hq]
    exact ⟨rfl, rfl⟩
  have hContCollarInv : ContinuousOn (ssbccpCollarInv S_all B_all)
      (B_all '' (S_all ×ˢ Set.Icc (-2 : ℝ) 2)) :=
    hContLeftInv (hComp_Sall.prod isCompact_Icc) hC1 hCollarInvLeft
  have hC5 : ContinuousOn π_surf (B_all '' (S_all ×ˢ Set.Icc (-2 : ℝ) 2)) :=
    continuous_fst.comp_continuousOn hContCollarInv
  have hC6 : ContinuousOn τ_B (B_all '' (S_all ×ˢ Set.Icc (-2 : ℝ) 2)) :=
    continuous_snd.comp_continuousOn hContCollarInv
  have hC18_19 : (∀ y ∈ ssbcPlugBox, ∀ I : Set ℝ, I ⊆ Set.Icc (-2 : ℝ) 2 →
      (E_hat y ∈ B_all '' (S_all ×ˢ I) ↔ ssbcTauPlug y ∈ I)) ∧
      (∀ y ∈ ssbcPlugBox, ssbcTauPlug y ∈ Set.Icc (-2 : ℝ) 2 →
        τ_B (E_hat y) = ssbcTauPlug y ∧
        ((0 < y 2 → π_surf (E_hat y) = E_hat (ssbccpCupPlusInv y).1) ∧
         (y 2 < 0 → π_surf (E_hat y) = E_hat (reflectZ (ssbccpCupPlusInv (reflectZ y)).1)))) := by
    have hLift : ∀ y ∈ ssbcPlugBox, ssbcTauPlug y ∈ Set.Icc (-2 : ℝ) 2 →
        (0 < y 2 →
          E_hat (ssbccpCupPlusInv y).1 ∈ S_all ∧
          B_all (E_hat (ssbccpCupPlusInv y).1, ssbcTauPlug y) = E_hat y) ∧
        (y 2 < 0 →
          E_hat (reflectZ (ssbccpCupPlusInv (reflectZ y)).1) ∈ S_all ∧
          B_all (E_hat (reflectZ (ssbccpCupPlusInv (reflectZ y)).1), ssbcTauPlug y) = E_hat y) := by
      intro y hy hτ
      refine ⟨fun hpos => ?_, fun hneg => ?_⟩
      · have hinv := (hCupInvProps y hy hτ).2 hpos
        have hxS : E_hat (ssbccpCupPlusInv y).1 ∈ S_all := by
          rw [hSall_def]; left; exact hCupPlusSubX0 (Set.mem_image_of_mem _ hinv.1)
        refine ⟨hxS, ?_⟩
        rw [hC16 _ hinv.1 (ssbcTauPlug y) hτ, ← hinv.2.1, hinv.2.2]
      · have hy_r : reflectZ y ∈ ssbcPlugBox := hReflPlug hy
        have hτ_r : ssbcTauPlug (reflectZ y) ∈ Set.Icc (-2 : ℝ) 2 := by rwa [hReflTau]
        have hpos_r : 0 < (reflectZ y) 2 := by rw [(hReflCoord y).2.2]; linarith
        have hinv := (hCupInvProps (reflectZ y) hy_r hτ_r).2 hpos_r
        set x := reflectZ (ssbccpCupPlusInv (reflectZ y)).1
        have hxM : x ∈ ssbccpCupMinusSet := hReflPlusMinus hinv.1
        have hxS : E_hat x ∈ S_all := by
          rw [hSall_def]; left; exact hCupMinusSubX0 (Set.mem_image_of_mem _ hxM)
        refine ⟨hxS, ?_⟩
        rw [hC17 x hxM (ssbcTauPlug y) hτ]
        dsimp only [x]
        rw [hReflInv, ← hReflTau y, ← hinv.2.1, hinv.2.2, hReflInv]
    refine ⟨?_, ?_⟩
    · intro y hy I hI
      constructor
      · rintro ⟨⟨p, τ⟩, ⟨hp, hτI⟩, heq⟩
        have hτ2 : τ ∈ Set.Icc (-2 : ℝ) 2 := hI hτI
        by_cases hP : p ∈ E_hat '' ssbccpCupPlusSet
        · rcases hP with ⟨x, hx, rfl⟩
          have hFwd := hCupFwdProps x hx τ hτ2
          have hy_eq : ssbccpCupPlusFwd x τ = y :=
            hInj_Ehat hFwd.1 hy ((hC16 x hx τ hτ2).symm.trans heq)
          rwa [← hy_eq, hFwd.2.2.1]
        · by_cases hM : p ∈ E_hat '' ssbccpCupMinusSet
          · rcases hM with ⟨x, hx, rfl⟩
            have hFwd := hCupFwdProps (reflectZ x) (hReflMinusPlus hx) τ hτ2
            have hy_eq : reflectZ (ssbccpCupPlusFwd (reflectZ x) τ) = y :=
              hInj_Ehat (hReflPlug hFwd.1) hy ((hC17 x hx τ hτ2).symm.trans heq)
            rwa [← hy_eq, hReflTau, hFwd.2.2.1]
          · exfalso
            exact hOutsideMissesPlug p hp hP hM τ hτ2 (heq ▸ Set.mem_image_of_mem _ hy)
      · intro hτI
        have hτ2 : ssbcTauPlug y ∈ Set.Icc (-2 : ℝ) 2 := hI hτI
        have hz38 : (3 / 8 : ℝ) ≤ |y 2| := (hCupInvProps y hy hτ2).1
        rcases lt_trichotomy 0 (y 2) with hpos | hzero | hneg
        · obtain ⟨hxS, hBeq⟩ := (hLift y hy hτ2).1 hpos
          exact ⟨(_, ssbcTauPlug y), ⟨hxS, hτI⟩, hBeq⟩
        · exfalso; rw [← hzero, abs_zero] at hz38; linarith
        · obtain ⟨hxS, hBeq⟩ := (hLift y hy hτ2).2 hneg
          exact ⟨(_, ssbcTauPlug y), ⟨hxS, hτI⟩, hBeq⟩
    · intro y hy hτ2
      have hz38 : (3 / 8 : ℝ) ≤ |y 2| := (hCupInvProps y hy hτ2).1
      refine ⟨?_, fun hpos => ?_, fun hneg => ?_⟩
      · rcases lt_trichotomy 0 (y 2) with hpos | hzero | hneg
        · obtain ⟨hxS, hBeq⟩ := (hLift y hy hτ2).1 hpos
          rw [← hBeq]; exact (hC7 (_, ssbcTauPlug y) ⟨hxS, hτ2⟩).2
        · exfalso; rw [← hzero, abs_zero] at hz38; linarith
        · obtain ⟨hxS, hBeq⟩ := (hLift y hy hτ2).2 hneg
          rw [← hBeq]; exact (hC7 (_, ssbcTauPlug y) ⟨hxS, hτ2⟩).2
      · obtain ⟨hxS, hBeq⟩ := (hLift y hy hτ2).1 hpos
        rw [← hBeq]; exact (hC7 (_, ssbcTauPlug y) ⟨hxS, hτ2⟩).1
      · obtain ⟨hxS, hBeq⟩ := (hLift y hy hτ2).2 hneg
        rw [← hBeq]; exact (hC7 (_, ssbcTauPlug y) ⟨hxS, hτ2⟩).1
  have hOpenCollarR : ∀ R : ℝ, 0 < R → R ≤ 2 →
      ∀ C : Set (Fin N.n → ℝ), C ⊆ S_all → IsClosed (S_all \ C) →
      ∃ O_C : Set (Fin N.n → ℝ), IsOpen O_C ∧ O_C ∩ N.carrier = B_all '' (C ×ˢ Set.Ioo (-R) R) := by
    intro R hR_pos hR_le2 C hC_sub hCl_diff
    let W_plug : Set R3 :=
      {y : R3 | max (|y 0|) (|y 1|) < 2 ∧ |y 2| < 7 / 8 ∧ -R < ssbcTauPlug y ∧ ssbcTauPlug y < R}
    have hOpenW : IsOpen W_plug :=
      (isOpen_lt ((hContCoord 0).abs.max (hContCoord 1).abs) continuous_const).inter
        ((isOpen_lt (hContCoord 2).abs continuous_const).inter
          ((isOpen_lt continuous_const hContTau).inter (isOpen_lt hContTau continuous_const)))
    obtain ⟨O_plug, hOpenOplug, hOplug_eq⟩ :=
      hAmbOpenBox W_plug hOpenW (fun y hy => ⟨hy.1, by linarith [hy.2.1]⟩)
    let K_34 : Set (Fin N.n → ℝ) := E_hat '' {x ∈ ssbcPlugBox | |x 2| ≤ 3 / 4}
    have hCompK34 : IsCompact K_34 := by
      refine (IsCompact.of_isClosed_subset hCompactPlug ?_ (fun _ h => h.1)).image_of_continuousOn
        (hCont_Ehat.mono (fun _ h => h.1))
      exact ((isClosed_le ((hContCoord 0).abs.max (hContCoord 1).abs) continuous_const).inter
        (isClosed_le (hContCoord 2).abs continuous_const)).inter
        (isClosed_le (hContCoord 2).abs continuous_const)
    obtain ⟨O_bic2_a, hOpenBic2_a, hBic2_a_eq⟩ := hBicOpen2 j_a
    let F_a : Set ((Fin (S_fam j_a).n → ℝ) × ℝ) :=
      {q ∈ (S_fam j_a).carrier ×ˢ Set.Icc (-2 : ℝ) 2 |
        pbtcPushLinear (ι_fam j_a) q.1 ∈ K_34 ∨ R / 8 ≤ |q.2|}
    have hCompFa : IsCompact F_a := by
      refine IsCompact.of_isClosed_subset ((hCompSurf (S_fam j_a)).prod isCompact_Icc) ?_ (fun _ h => h.1)
      exact (((hCompSurf (S_fam j_a)).isClosed).prod isClosed_Icc).inter
        ((hCompK34.isClosed.preimage ((hContPush (ι_fam j_a)).comp continuous_fst)).union
          (isClosed_le continuous_const continuous_snd.abs))
    let O_a : Set (Fin N.n → ℝ) := O_bic2_a \ (bic_fam j_a '' F_a)
    have hOpenOa : IsOpen O_a :=
      hOpenBic2_a.sdiff (hCompFa.image_of_continuousOn ((hBicCont j_a).mono (fun _ h => h.1))).isClosed
    have hInactOpen : ∀ j : Fin m, ∃ O_j : Set (Fin N.n → ℝ), IsOpen O_j ∧
        O_j ∩ N.carrier = bic_fam j '' ((S_fam j).carrier ×ˢ Set.Ioo (-R / 8) (R / 8)) := by
      intro j
      obtain ⟨O_bic2_j, hOpenBic2_j, hBic2_j_eq⟩ := hBicOpen2 j
      let F_j : Set ((Fin (S_fam j).n → ℝ) × ℝ) :=
        {q ∈ (S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2 | R / 8 ≤ |q.2|}
      have hCompFj : IsCompact F_j := by
        refine IsCompact.of_isClosed_subset ((hCompSurf (S_fam j)).prod isCompact_Icc) ?_ (fun _ h => h.1)
        exact (((hCompSurf (S_fam j)).isClosed).prod isClosed_Icc).inter
          (isClosed_le continuous_const continuous_snd.abs)
      refine ⟨O_bic2_j \ (bic_fam j '' F_j),
        hOpenBic2_j.sdiff (hCompFj.image_of_continuousOn ((hBicCont j).mono (fun _ h => h.1))).isClosed, ?_⟩
      rw [hSdiffInter, hBic2_j_eq]
      ext w
      simp only [Set.mem_sdiff, Set.mem_image, Set.mem_prod, Set.mem_Ioo]
      constructor
      · rintro ⟨⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩, hnot⟩
        refine ⟨(u, s), ⟨hu, ?_⟩, rfl⟩
        have hs_lt : |s| < R / 8 := by
          by_contra hge; rw [not_lt] at hge
          exact hnot ⟨(u, s), ⟨⟨hu, le_of_lt hs.1, le_of_lt hs.2⟩, hge⟩, rfl⟩
        exact ⟨by linarith [(abs_lt.mp hs_lt).1], by linarith [(abs_lt.mp hs_lt).2]⟩
      · rintro ⟨⟨u, s⟩, ⟨hu, hs1, hs2⟩, rfl⟩
        refine ⟨⟨(u, s), ⟨hu, by linarith, by linarith⟩, rfl⟩, ?_⟩
        rintro ⟨⟨u', s'⟩, ⟨hq', hge⟩, heq⟩
        have hpair := hBicInj j hq' ⟨hu, by linarith, by linarith⟩ heq
        have hs_eq : s' = s := congrArg Prod.snd hpair
        rw [hs_eq] at hge
        have habs : |s| < R / 8 := abs_lt.mpr ⟨by linarith, by linarith⟩
        linarith
    choose O_j hOpenOj hOj_eq using hInactOpen
    let O_tot : Set (Fin N.n → ℝ) := (O_plug ∪ O_a) ∪ ⋃ j ∈ Finset.univ.erase j_a, O_j j
    have hOpenTot : IsOpen O_tot :=
      (hOpenOplug.union hOpenOa).union (isOpen_biUnion fun j _ => hOpenOj j)
    have hOa_eq : O_a ∩ N.carrier =
        bic_fam j_a '' ({u ∈ (S_fam j_a).carrier | pbtcPushLinear (ι_fam j_a) u ∉ K_34} ×ˢ
          Set.Ioo (-R / 8) (R / 8)) := by
      change (O_bic2_a \ (bic_fam j_a '' F_a)) ∩ N.carrier = _
      rw [hSdiffInter, hBic2_a_eq]
      ext w
      simp only [Set.mem_sdiff, Set.mem_image, Set.mem_prod, Set.mem_Ioo, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩, hnot⟩
        refine ⟨(u, s), ⟨⟨hu, fun hK => hnot ⟨(u, s), ⟨⟨hu, le_of_lt hs.1, le_of_lt hs.2⟩, Or.inl hK⟩, rfl⟩⟩, ?_⟩, rfl⟩
        have hs_lt : |s| < R / 8 := by
          by_contra hge; rw [not_lt] at hge
          exact hnot ⟨(u, s), ⟨⟨hu, le_of_lt hs.1, le_of_lt hs.2⟩, Or.inr hge⟩, rfl⟩
        exact ⟨by linarith [(abs_lt.mp hs_lt).1], by linarith [(abs_lt.mp hs_lt).2]⟩
      · rintro ⟨⟨u, s⟩, ⟨⟨hu, huNotK⟩, hs1, hs2⟩, rfl⟩
        refine ⟨⟨(u, s), ⟨hu, by linarith, by linarith⟩, rfl⟩, ?_⟩
        rintro ⟨⟨u', s'⟩, ⟨hq', hcond⟩, heq⟩
        have hpair := hBicInj j_a hq' ⟨hu, by linarith, by linarith⟩ heq
        have hu_eq : u' = u := congrArg Prod.fst hpair
        have hs_eq : s' = s := congrArg Prod.snd hpair
        rw [hu_eq, hs_eq] at hcond
        rcases hcond with hK | hge
        · exact huNotK hK
        · have habs : |s| < R / 8 := abs_lt.mpr ⟨by linarith, by linarith⟩
          linarith
    have hOtot_eq : O_tot ∩ N.carrier = B_all '' (S_all ×ˢ Set.Ioo (-R) R) := by
      have hDist : O_tot ∩ N.carrier =
          (O_plug ∩ N.carrier) ∪ (O_a ∩ N.carrier) ∪
          ⋃ j ∈ Finset.univ.erase j_a, (O_j j ∩ N.carrier) := by
        change (((O_plug ∪ O_a) ∪ ⋃ j ∈ Finset.univ.erase j_a, O_j j) ∩ N.carrier) = _
        rw [Set.union_inter_distrib_right, Set.union_inter_distrib_right]
        congr 1
        ext w
        simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
        exact ⟨fun ⟨⟨j, hj, hw⟩, hc⟩ => ⟨j, hj, hw, hc⟩, fun ⟨j, hj, hw, hc⟩ => ⟨⟨j, hj, hw⟩, hc⟩⟩
      rw [hDist, hOplug_eq]
      have hIsub : Set.Ioo (-R) R ⊆ Set.Icc (-2 : ℝ) 2 :=
        fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      ext w
      constructor
      · rintro ((⟨y, hyW, rfl⟩ | hwOa) | hwIn)
        · exact (hC18_19.1 y ⟨le_of_lt hyW.1, by linarith [hyW.2.1]⟩ (Set.Ioo (-R) R) hIsub).mpr hyW.2.2
        · rw [hOa_eq] at hwOa
          rcases hwOa with ⟨⟨u, s⟩, ⟨⟨hu, huNotK⟩, hs1, hs2⟩, rfl⟩
          have hpS : pbtcPushLinear (ι_fam j_a) u ∈ S_all := by
            rw [hSall_def]; left; rw [hX0_cov_le34]; right
            exact ⟨Set.mem_image_of_mem _ hu, huNotK⟩
          have hpNot34 : pbtcPushLinear (ι_fam j_a) u ∉ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 3 / 4} :=
            fun ⟨x, ⟨hxP, hz⟩, heq⟩ => huNotK ⟨x, ⟨hxP, le_of_lt hz⟩, heq⟩
          refine ⟨(pbtcPushLinear (ι_fam j_a) u, 8 * s), ⟨hpS, by linarith, by linarith⟩, ?_⟩
          rw [(hC20 j_a u hu (8 * s) ⟨by linarith, by linarith⟩ (Or.inr hpNot34)).1]
          ring_nf
        · simp only [Set.mem_iUnion, exists_prop] at hwIn
          rcases hwIn with ⟨j, hjErase, hwOj⟩
          rw [hOj_eq j] at hwOj
          rcases hwOj with ⟨⟨u, s⟩, ⟨hu, hs1, hs2⟩, rfl⟩
          have hj_ne : j ≠ j_a := (Finset.mem_erase.mp hjErase).1
          have hpS : pbtcPushLinear (ι_fam j) u ∈ S_all := by
            rw [hSall_def]; right; exact Set.mem_biUnion hjErase (Set.mem_image_of_mem _ hu)
          refine ⟨(pbtcPushLinear (ι_fam j) u, 8 * s), ⟨hpS, by linarith, by linarith⟩, ?_⟩
          rw [(hC20 j u hu (8 * s) ⟨by linarith, by linarith⟩ (Or.inl hj_ne)).1]
          ring_nf
      · rintro ⟨⟨p, τ⟩, ⟨hpS, hτ⟩, rfl⟩
        have hτ2 : τ ∈ Set.Icc (-2 : ℝ) 2 := hIsub hτ
        rw [hSall_def] at hpS
        rcases hpS with hpX | hpIn
        · rw [hX0_cov_le34] at hpX
          rcases hpX with (⟨x, ⟨hxCup, hx34⟩, rfl⟩ | ⟨x, ⟨hxCup, hx34⟩, rfl⟩) | ⟨⟨u, hu, rfl⟩, hpNotK⟩
          · left; left
            have hFwd := hCupFwdProps x hxCup τ hτ2
            obtain ⟨hy78, hy138⟩ := hFwd.2.2.2.2.2 (by linarith)
            rw [hC16 x hxCup τ hτ2]
            refine ⟨ssbccpCupPlusFwd x τ, ⟨by linarith, ?_, ?_⟩, rfl⟩
            · rw [abs_of_nonneg (by linarith [hFwd.2.1])]; exact hy78
            · rw [hFwd.2.2.1]; exact ⟨hτ.1, hτ.2⟩
          · left; left
            have hrxCup : reflectZ x ∈ ssbccpCupPlusSet := hReflMinusPlus hxCup
            have hrx34 : (reflectZ x) 2 ≤ 3 / 4 := by rw [(hReflCoord x).2.2]; linarith
            have hFwd := hCupFwdProps (reflectZ x) hrxCup τ hτ2
            obtain ⟨hy78, hy138⟩ := hFwd.2.2.2.2.2 (by linarith)
            rw [hC17 x hxCup τ hτ2]
            set y := reflectZ (ssbccpCupPlusFwd (reflectZ x) τ)
            have hcy := hReflCoord (ssbccpCupPlusFwd (reflectZ x) τ)
            refine ⟨y, ⟨by dsimp [y]; rw [hcy.1, hcy.2.1]; linarith, ?_, ?_⟩, rfl⟩
            · dsimp [y]; rw [hcy.2.2, abs_neg, abs_of_nonneg (by linarith [hFwd.2.1])]; exact hy78
            · dsimp [y]; rw [hReflTau, hFwd.2.2.1]; exact ⟨hτ.1, hτ.2⟩
          · left; right; rw [hOa_eq]
            have hpNot34 : pbtcPushLinear (ι_fam j_a) u ∉ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 3 / 4} :=
              fun ⟨x, ⟨hxP, hz⟩, heq⟩ => hpNotK ⟨x, ⟨hxP, le_of_lt hz⟩, heq⟩
            rw [(hC20 j_a u hu τ hτ2 (Or.inr hpNot34)).1]
            exact ⟨(u, τ / 8), ⟨⟨hu, hpNotK⟩, by linarith [hτ.1], by linarith [hτ.2]⟩, rfl⟩
        · right
          simp only [Set.mem_iUnion, exists_prop] at hpIn ⊢
          rcases hpIn with ⟨j, hjErase, ⟨u, hu, rfl⟩⟩
          have hj_ne : j ≠ j_a := (Finset.mem_erase.mp hjErase).1
          refine ⟨j, hjErase, ?_⟩
          rw [hOj_eq j, (hC20 j u hu τ hτ2 (Or.inl hj_ne)).1]
          exact ⟨(u, τ / 8), ⟨hu, by linarith [hτ.1], by linarith [hτ.2]⟩, rfl⟩
    have hCompDiff : IsCompact (S_all \ C) :=
      IsCompact.of_isClosed_subset hComp_Sall hCl_diff Set.sdiff_subset
    have hSubDom : (S_all \ C) ×ˢ Set.Icc (-R) R ⊆ S_all ×ˢ Set.Icc (-2 : ℝ) 2 :=
      fun ⟨_, s⟩ ⟨hp, hs⟩ => ⟨hp.1, by linarith [hs.1], by linarith [hs.2]⟩
    let K_comp : Set (Fin N.n → ℝ) := B_all '' ((S_all \ C) ×ˢ Set.Icc (-R) R)
    have hCompKcomp : IsCompact K_comp :=
      (hCompDiff.prod isCompact_Icc).image_of_continuousOn (hC1.mono hSubDom)
    refine ⟨O_tot \ K_comp, hOpenTot.sdiff hCompKcomp.isClosed, ?_⟩
    rw [hSdiffInter, hOtot_eq]
    ext w
    simp only [K_comp, Set.mem_sdiff, Set.mem_image, Set.mem_prod, Set.mem_Ioo, Set.mem_Icc]
    constructor
    · rintro ⟨⟨⟨p, τ⟩, ⟨hpS, hτ⟩, rfl⟩, hnot⟩
      have hpC : p ∈ C := by
        by_contra hnC
        exact hnot ⟨(p, τ), ⟨⟨hpS, hnC⟩, le_of_lt hτ.1, le_of_lt hτ.2⟩, rfl⟩
      exact ⟨(p, τ), ⟨hpC, hτ⟩, rfl⟩
    · rintro ⟨⟨p, τ⟩, ⟨hpC, hτ⟩, rfl⟩
      refine ⟨⟨(p, τ), ⟨hC_sub hpC, hτ⟩, rfl⟩, ?_⟩
      rintro ⟨⟨p', τ'⟩, ⟨⟨hp'S, hp'nC⟩, hτ'⟩, heq⟩
      have hpair := hC2 ⟨hp'S, by linarith [hτ'.1], by linarith [hτ'.2]⟩
        ⟨hC_sub hpC, by linarith [hτ.1], by linarith [hτ.2]⟩ heq
      exact hp'nC ((congrArg Prod.fst hpair) ▸ hpC)
  have hC8 : ∀ C : Set (Fin N.n → ℝ), C ⊆ S_all → IsClosed C → IsClosed (S_all \ C) →
      (∃ O₁ : Set (Fin N.n → ℝ), IsOpen O₁ ∧ O₁ ∩ N.carrier = B_all '' (C ×ˢ Set.Ioo (-1 : ℝ) 1)) ∧
      (∃ O₂ : Set (Fin N.n → ℝ), IsOpen O₂ ∧ O₂ ∩ N.carrier = B_all '' (C ×ˢ Set.Ioo (-2 : ℝ) 2)) :=
    fun C hC_sub _ hCl_diff =>
      ⟨hOpenCollarR 1 (by norm_num) (by norm_num) C hC_sub hCl_diff,
       hOpenCollarR 2 (by norm_num) (by norm_num) C hC_sub hCl_diff⟩
  have hU_base : (∃ O_pos0 O_neg0 : Set (Fin N.n → ℝ),
      IsOpen O_pos0 ∧ IsOpen O_neg0 ∧ U_pos = O_pos0 ∩ N.carrier ∧ U_neg = O_neg0 ∩ N.carrier) ∧
      Disjoint U_pos U_neg ∧
      N.carrier \ (⋃ j : Fin m, S_orig j) = U_pos ∪ U_neg := by
    rcases hU_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨O_out, O_in, hOpenOut, hOpenIn, hUout_eq, hUin_eq⟩,
        hDisjU_io.symm, by rw [hPart_orig, Set.union_comm]⟩
    · exact ⟨⟨O_in, O_out, hOpenIn, hOpenOut, hUin_eq, hUout_eq⟩, hDisjU_io, hPart_orig⟩
  rcases hU_base with ⟨⟨O_pos0, O_neg0, hOpenPos0, hOpenNeg0, hUpos0_eq, hUneg0_eq⟩,
    hDisj_pn, hPart_pn⟩
  let F_flip : Set R3 := {x ∈ ssbcPlugBox | |x 2| ≤ 1 / 2 ∧ max (|x 0|) (|x 1|) ≤ 3 / 2}
  let K_flip : Set (Fin N.n → ℝ) := E_hat '' F_flip
  have hCompKflip : IsCompact K_flip := by
    refine (IsCompact.of_isClosed_subset hCompactPlug ?_ (fun _ h => h.1)).image_of_continuousOn
      (hCont_Ehat.mono (fun _ h => h.1))
    exact ((isClosed_le ((hContCoord 0).abs.max (hContCoord 1).abs) continuous_const).inter
      (isClosed_le (hContCoord 2).abs continuous_const)).inter
      ((isClosed_le (hContCoord 2).abs continuous_const).inter
        (isClosed_le ((hContCoord 0).abs.max (hContCoord 1).abs) continuous_const))
  let O_add_box : Set R3 := {x : R3 | |x 2| < 1 / 2 ∧ max (|x 0|) (|x 1|) < 7 / 4}
  have hSubAddPlug : O_add_box ⊆ ssbcPlugBox :=
    fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨O_add, hOpenOadd, hOadd_eq⟩ := hAmbOpenBox O_add_box
    ((isOpen_lt (hContCoord 2).abs continuous_const).inter
      (isOpen_lt ((hContCoord 0).abs.max (hContCoord 1).abs) continuous_const))
    (fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  have hC9 : ∃ O_pos O_neg : Set (Fin N.n → ℝ),
      IsOpen O_pos ∧ IsOpen O_neg ∧ U_pos_new = O_pos ∩ N.carrier ∧ U_neg_new = O_neg ∩ N.carrier := by
    refine ⟨O_pos0 \ K_flip, O_neg0 ∪ O_add,
      hOpenPos0.sdiff hCompKflip.isClosed, hOpenNeg0.union hOpenOadd, ?_, ?_⟩
    · change U_pos \ K_flip = (O_pos0 \ K_flip) ∩ N.carrier
      rw [hSdiffInter, ← hUpos0_eq]
    · ext w
      change w ∈ U_neg ∪ E_hat '' O_add_box ↔ w ∈ (O_neg0 ∪ O_add) ∩ N.carrier
      rw [Set.union_inter_distrib_right, ← hUneg0_eq, hOadd_eq]
  have hC10 : Disjoint U_pos_new U_neg_new := by
    rw [Set.disjoint_left]
    rintro w ⟨hwPos, hwNotFlip⟩ (hwNeg | ⟨x, hxAdd, rfl⟩)
    · exact Set.disjoint_left.mp hDisj_pn hwPos hwNeg
    · have hxP : x ∈ ssbcPlugBox := hSubAddPlug hxAdd
      rcases le_or_gt (max (|x 0|) (|x 1|)) (3 / 2) with hle | hgt
      · exact hwNotFlip ⟨x, ⟨hxP, le_of_lt hxAdd.1, hle⟩, rfl⟩
      · exact Set.disjoint_left.mp hDisj_pn hwPos ((hPlugSides x hxP).2 hgt)
  have hPlugNotBdry : ∀ x ∈ ssbcPlugBox, E_hat x ∉ N.bdryCarrier :=
    fun x hx => (hMaps_Ehat hx).1.2
  have hC12 : N.bdryCarrier ∩ U_pos_new = N.bdryCarrier ∩ U_pos := by
    ext w
    simp only [U_pos_new, ssbccpUPosNew, Set.mem_inter_iff, Set.mem_sdiff]
    exact ⟨fun ⟨hb, hp, _⟩ => ⟨hb, hp⟩,
      fun ⟨hb, hp⟩ => ⟨hb, hp, fun ⟨x, ⟨hxP, _⟩, heq⟩ => hPlugNotBdry x hxP (heq ▸ hb)⟩⟩
  have hC13 : N.bdryCarrier ∩ U_neg_new = N.bdryCarrier ∩ U_neg := by
    ext w
    simp only [U_neg_new, ssbccpUNegNew, Set.mem_inter_iff, Set.mem_union]
    exact ⟨fun ⟨hb, hn⟩ => ⟨hb, hn.elim id (fun ⟨x, hxAdd, heq⟩ =>
        False.elim (hPlugNotBdry x (hSubAddPlug hxAdd) (heq ▸ hb)))⟩,
      fun ⟨hb, hn⟩ => ⟨hb, Or.inl hn⟩⟩
  have hUpos_sub : U_pos ⊆ N.carrier \ ⋃ j : Fin m, S_orig j := by
    intro w hw; rw [hPart_pn]; exact Or.inl hw
  have hUneg_sub : U_neg ⊆ N.carrier \ ⋃ j : Fin m, S_orig j := by
    intro w hw; rw [hPart_pn]; exact Or.inr hw
  have hC11 : N.carrier \ S_all = U_pos_new ∪ U_neg_new := by
    ext w
    constructor
    · rintro ⟨hwCarr, hwNotS⟩
      by_cases hwOrig : w ∈ ⋃ j : Fin m, S_orig j
      · right; right
        rcases Set.mem_iUnion.mp hwOrig with ⟨j, hwSj⟩
        by_cases hj : j = j_a
        · rw [hj] at hwSj
          have hwPlug12 : w ∈ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 1 / 2} := by
            by_contra hnot
            apply hwNotS
            rw [hSall_def]; left; rw [hX0_def]; left; left
            exact ⟨hwSj, hnot⟩
          rcases hwPlug12 with ⟨y, ⟨hyP, hy12⟩, rfl⟩
          obtain ⟨x, hxP, hrx, hx_eq⟩ := hSa_inter_plug _ ⟨hwSj, Set.mem_image_of_mem _ hyP⟩
          have hxy : x = y := hInj_Ehat hxP hyP hx_eq
          subst hxy
          exact ⟨x, ⟨hy12, by linarith⟩, rfl⟩
        · exfalso
          apply hwNotS
          rw [hSall_def]; right
          exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) hwSj
      · have hwPN : w ∈ U_pos ∪ U_neg := by rw [← hPart_pn]; exact ⟨hwCarr, hwOrig⟩
        rcases hwPN with hwPos | hwNeg
        · by_cases hwFlip : w ∈ K_flip
          · right; right
            rcases hwFlip with ⟨x, ⟨hxP, hx12, hrx32⟩, rfl⟩
            have hz_ne12 : |x 2| ≠ 1 / 2 := by
              intro heq12
              apply hwNotS
              rw [hSall_def]; left; rw [hX0_def]
              rcases abs_cases (x 2) with ⟨h, _⟩ | ⟨h, _⟩
              · left; right; exact Set.mem_image_of_mem _ ⟨hrx32, by linarith⟩
              · right; exact Set.mem_image_of_mem _ ⟨hrx32, by linarith⟩
            exact ⟨x, ⟨lt_of_le_of_ne hx12 hz_ne12, by linarith⟩, rfl⟩
          · exact Or.inl ⟨hwPos, hwFlip⟩
        · exact Or.inr (Or.inl hwNeg)
    · rintro (⟨hwPos, hwNotFlip⟩ | (hwNeg | ⟨x, hxAdd, rfl⟩))
      · have hwSub := hUpos_sub hwPos
        refine ⟨hwSub.1, fun hwS => ?_⟩
        rw [hSall_def] at hwS
        rcases hwS with hpX | hpIn
        · rw [hX0_def] at hpX
          rcases hpX with (⟨hwSa, _⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
          · exact hwSub.2 (Set.mem_iUnion.mpr ⟨j_a, hwSa⟩)
          · exact hwNotFlip ⟨x, ⟨hSubCupPlusPlug (Or.inl hx), by rw [hx.2]; norm_num, hx.1⟩, rfl⟩
          · exact hwNotFlip ⟨x, ⟨hSubCupMinusPlug (Or.inl hx), by rw [hx.2]; norm_num, hx.1⟩, rfl⟩
        · rcases Set.mem_iUnion₂.mp hpIn with ⟨j, _, hwSj⟩
          exact hwSub.2 (Set.mem_iUnion.mpr ⟨j, hwSj⟩)
      · have hwSub := hUneg_sub hwNeg
        refine ⟨hwSub.1, fun hwS => ?_⟩
        rw [hSall_def] at hwS
        rcases hwS with hpX | hpIn
        · rw [hX0_def] at hpX
          rcases hpX with (⟨hwSa, _⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
          · exact hwSub.2 (Set.mem_iUnion.mpr ⟨j_a, hwSa⟩)
          · have hxP : x ∈ ssbcPlugBox := hSubCupPlusPlug (Or.inl hx)
            rcases lt_or_eq_of_le hx.1 with hlt | heq
            · exact Set.disjoint_left.mp hDisj_pn ((hPlugSides x hxP).1 hlt) hwNeg
            · exact hwSub.2 (Set.mem_iUnion.mpr ⟨j_a, hRim32_to_Sa x hxP heq⟩)
          · have hxP : x ∈ ssbcPlugBox := hSubCupMinusPlug (Or.inl hx)
            rcases lt_or_eq_of_le hx.1 with hlt | heq
            · exact Set.disjoint_left.mp hDisj_pn ((hPlugSides x hxP).1 hlt) hwNeg
            · exact hwSub.2 (Set.mem_iUnion.mpr ⟨j_a, hRim32_to_Sa x hxP heq⟩)
        · rcases Set.mem_iUnion₂.mp hpIn with ⟨j, _, hwSj⟩
          exact hwSub.2 (Set.mem_iUnion.mpr ⟨j, hwSj⟩)
      · have hxP : x ∈ ssbcPlugBox := hSubAddPlug hxAdd
        refine ⟨hMaps_Ehat_carr hxP, fun hwS => ?_⟩
        rw [hSall_def] at hwS
        rcases hwS with hpX | hpIn
        · rw [hX0_def] at hpX
          rcases hpX with (⟨_, hwNot12⟩ | ⟨x', hx', heq⟩) | ⟨x', hx', heq⟩
          · exact hwNot12 ⟨x, ⟨hxP, hxAdd.1⟩, rfl⟩
          · have hxx' : x' = x := hInj_Ehat (hSubCupPlusPlug (Or.inl hx')) hxP heq
            subst hxx'; linarith [hx'.2, (abs_lt.mp hxAdd.1).2]
          · have hxx' : x' = x := hInj_Ehat (hSubCupMinusPlug (Or.inl hx')) hxP heq
            subst hxx'; linarith [hx'.2, (abs_lt.mp hxAdd.1).1]
        · rcases Set.mem_iUnion₂.mp hpIn with ⟨j, hjErase, ⟨u, hu, heq⟩⟩
          have hj_ne : j ≠ j_a := (Finset.mem_erase.mp hjErase).1
          have hmemBic : E_hat x ∈ bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc (-1 : ℝ) 1) :=
            ⟨(u, 0), ⟨hu, by norm_num, by norm_num⟩, (hBicZero j u hu).trans heq⟩
          exact Set.disjoint_left.mp (hDisj_inact j hj_ne) (Set.mem_image_of_mem _ hxP) hmemBic
  have hPlugShellSide : ∀ y ∈ ssbcPlugBox, ∀ s : ℝ, ssbcTauPlug y = s →
      (s ∈ Set.Ico (-2 : ℝ) 0 → E_hat y ∈ U_neg_new) ∧
      (s ∈ Set.Ioc (0 : ℝ) 2 → E_hat y ∈ U_pos_new) := by
    intro y hy s hs_eq
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · have hs1 : -2 ≤ ssbcTauPlug y := hs_eq ▸ hs.1
      have hs2 : ssbcTauPlug y < 0 := hs_eq ▸ hs.2
      unfold ssbcTauPlug at hs1 hs2
      have hr_le : max (|y 0|) (|y 1|) ≤ 13 / 8 := by
        have h1 : min (|y 2| - 1 / 2) (3 / 2 - max (|y 0|) (|y 1|)) ≤ 3 / 2 - max (|y 0|) (|y 1|) :=
          min_le_right _ _
        linarith
      have hmin_neg : min (|y 2| - 1 / 2) (3 / 2 - max (|y 0|) (|y 1|)) < 0 := by linarith
      rcases min_lt_iff.mp hmin_neg with hz_lt | hr_lt
      · right; exact ⟨y, ⟨by linarith, by linarith⟩, rfl⟩
      · left; exact (hPlugSides y hy).2 (by linarith)
    · have hs1 : 0 < ssbcTauPlug y := hs_eq ▸ hs.1
      unfold ssbcTauPlug at hs1
      have hmin_pos : 0 < min (|y 2| - 1 / 2) (3 / 2 - max (|y 0|) (|y 1|)) := by linarith
      obtain ⟨hz_gt, hr_gt⟩ := lt_min_iff.mp hmin_pos
      refine ⟨(hPlugSides y hy).1 (by linarith), ?_⟩
      rintro ⟨x, ⟨hxP, hx12, _⟩, heq⟩
      have hxy : x = y := hInj_Ehat hxP hy heq
      subst hxy; linarith
  have hC14 : ∀ p ∈ X_0,
      (∀ s ∈ Set.Ico (-2 : ℝ) 0, B_all (p, s) ∈ U_neg_new) ∧
      (∀ s ∈ Set.Ioc (0 : ℝ) 2, B_all (p, s) ∈ U_pos_new) := by
    intro p hp
    rw [hX0_cov_lt34] at hp
    rcases hp with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨⟨u, hu, rfl⟩, hpNot34⟩
    · refine ⟨fun s hs => ?_, fun s hs => ?_⟩
      · have hs2 : s ∈ Set.Icc (-2 : ℝ) 2 := ⟨hs.1, by linarith [hs.2]⟩
        have hFwd := hCupFwdProps x hx s hs2
        rw [hC16 x hx s hs2]
        exact (hPlugShellSide _ hFwd.1 s hFwd.2.2.1).1 hs
      · have hs2 : s ∈ Set.Icc (-2 : ℝ) 2 := ⟨by linarith [hs.1], hs.2⟩
        have hFwd := hCupFwdProps x hx s hs2
        rw [hC16 x hx s hs2]
        exact (hPlugShellSide _ hFwd.1 s hFwd.2.2.1).2 hs
    · refine ⟨fun s hs => ?_, fun s hs => ?_⟩
      · have hs2 : s ∈ Set.Icc (-2 : ℝ) 2 := ⟨hs.1, by linarith [hs.2]⟩
        have hFwd := hCupFwdProps (reflectZ x) (hReflMinusPlus hx) s hs2
        rw [hC17 x hx s hs2]
        exact (hPlugShellSide _ (hReflPlug hFwd.1) s ((hReflTau _).trans hFwd.2.2.1)).1 hs
      · have hs2 : s ∈ Set.Icc (-2 : ℝ) 2 := ⟨by linarith [hs.1], hs.2⟩
        have hFwd := hCupFwdProps (reflectZ x) (hReflMinusPlus hx) s hs2
        rw [hC17 x hx s hs2]
        exact (hPlugShellSide _ (hReflPlug hFwd.1) s ((hReflTau _).trans hFwd.2.2.1)).2 hs
    · refine ⟨fun s hs => ?_, fun s hs => ?_⟩
      · have hs2 : s ∈ Set.Icc (-2 : ℝ) 2 := ⟨hs.1, by linarith [hs.2]⟩
        rw [(hC20 j_a u hu s hs2 (Or.inr hpNot34)).1]
        exact Or.inl ((hSides_ja u hu).1 (s / 8) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      · have hs2 : s ∈ Set.Icc (-2 : ℝ) 2 := ⟨by linarith [hs.1], hs.2⟩
        have h20 := hC20 j_a u hu s hs2 (Or.inr hpNot34)
        rw [h20.1]
        refine ⟨(hSides_ja u hu).2 (s / 8) ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
        rintro ⟨x, ⟨hxP, hx12, _⟩, heq⟩
        exact h20.2 rfl hpNot34 ⟨x, ⟨hxP, by linarith⟩, heq⟩
  have hC15 : ∀ j : Fin m, j ≠ j_a →
      ((∀ p ∈ S_orig j,
          (∀ s ∈ Set.Ico (-2 : ℝ) 0, B_all (p, s) ∈ U_neg_new) ∧
          (∀ s ∈ Set.Ioc (0 : ℝ) 2, B_all (p, s) ∈ U_pos_new)) ∨
       (∀ p ∈ S_orig j,
          (∀ s ∈ Set.Ico (-2 : ℝ) 0, B_all (p, s) ∈ U_pos_new) ∧
          (∀ s ∈ Set.Ioc (0 : ℝ) 2, B_all (p, s) ∈ U_neg_new))) := by
    intro j hj
    have hMissFlip : ∀ u ∈ (S_fam j).carrier, ∀ s ∈ Set.Icc (-2 : ℝ) 2,
        bic_fam j (u, s / 8) ∉ K_flip := by
      rintro u hu s hs ⟨x, ⟨hxP, _⟩, heq⟩
      exact Set.disjoint_left.mp (hDisj_inact j hj) (Set.mem_image_of_mem _ hxP)
        ⟨(u, s / 8), ⟨hu, by linarith [hs.1], by linarith [hs.2]⟩, heq.symm⟩
    have hSides_pn :
        (∀ u ∈ (S_fam j).carrier,
          (∀ s ∈ Set.Ico (-2 : ℝ) 0, bic_fam j (u, s) ∈ U_neg) ∧
          (∀ s ∈ Set.Ioc (0 : ℝ) 2, bic_fam j (u, s) ∈ U_pos)) ∨
        (∀ u ∈ (S_fam j).carrier,
          (∀ s ∈ Set.Ico (-2 : ℝ) 0, bic_fam j (u, s) ∈ U_pos) ∧
          (∀ s ∈ Set.Ioc (0 : ℝ) 2, bic_fam j (u, s) ∈ U_neg)) := by
      rcases hU_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hSides_io j
      · exact (hSides_io j).symm
    rcases hSides_pn with hNP | hPN
    · left
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨fun s hs => ?_, fun s hs => ?_⟩
      · rw [(hC20 j u hu s ⟨hs.1, by linarith [hs.2]⟩ (Or.inl hj)).1]
        exact Or.inl ((hNP u hu).1 (s / 8) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      · rw [(hC20 j u hu s ⟨by linarith [hs.1], hs.2⟩ (Or.inl hj)).1]
        exact ⟨(hNP u hu).2 (s / 8) ⟨by linarith [hs.1], by linarith [hs.2]⟩,
          hMissFlip u hu s ⟨by linarith [hs.1], hs.2⟩⟩
    · right
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨fun s hs => ?_, fun s hs => ?_⟩
      · rw [(hC20 j u hu s ⟨hs.1, by linarith [hs.2]⟩ (Or.inl hj)).1]
        exact ⟨(hPN u hu).1 (s / 8) ⟨by linarith [hs.1], by linarith [hs.2]⟩,
          hMissFlip u hu s ⟨hs.1, by linarith [hs.2]⟩⟩
      · rw [(hC20 j u hu s ⟨by linarith [hs.1], hs.2⟩ (Or.inl hj)).1]
        exact Or.inl ((hPN u hu).2 (s / 8) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  exact ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hC10, hC11, hC12, hC13, hC14, hC15,
    hC16, hC17, hC18_19.1, hC18_19.2, hC20⟩


theorem ssbccp_uca_collar_boxes_cup_pa_comp : SSBCCP3DPAEngineSpec → SSBCCPUcaCollarCupEngineSpec :=
by
  intro hEngine
  have hEngPAFin := hEngine.1
  have hEngPAR3 := hEngine.2.1

  
  
  
  have hMkR3_0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun a b c => by
    simp [BraidClosure.mkR3]
  have hMkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun a b c => by
    simp [BraidClosure.mkR3]
  have hMkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun a b c => by
    simp [BraidClosure.mkR3]
  have hMkR3_ext : ∀ x : R3, BraidClosure.mkR3 (x 0) (x 1) (x 2) = x := by
    intro x; ext i; fin_cases i <;> simp [BraidClosure.mkR3]
  have hInnerMk : ∀ (a b c : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 a b c) x = a * x 0 + b * x 1 + c * x 2 := by
    intro a b c x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring
  have hContCoord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hContMkR3 : ∀ {α : Type} [TopologicalSpace α] {f₀ f₁ f₂ : α → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun a => BraidClosure.mkR3 (f₀ a) (f₁ a) (f₂ a)) := by
    intro α _ f₀ f₁ f₂ h₀ h₁ h₂
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simpa [BraidClosure.mkR3]
  have hContOnMkR3 : ∀ {α : Type} [TopologicalSpace α] {s : Set α} {f₀ f₁ f₂ : α → ℝ},
      ContinuousOn f₀ s → ContinuousOn f₁ s → ContinuousOn f₂ s →
      ContinuousOn (fun a => BraidClosure.mkR3 (f₀ a) (f₁ a) (f₂ a)) s := by
    intro α _ s f₀ f₁ f₂ h₀ h₁ h₂
    have hModel : Continuous (fun t : ℝ × ℝ × ℝ => BraidClosure.mkR3 t.1 t.2.1 t.2.2) :=
      hContMkR3 (continuous_fst : Continuous fun t : ℝ × ℝ × ℝ => t.1)
        ((continuous_fst : Continuous fun q : ℝ × ℝ => q.1).comp
          (continuous_snd : Continuous fun t : ℝ × ℝ × ℝ => t.2))
        ((continuous_snd : Continuous fun q : ℝ × ℝ => q.2).comp
          (continuous_snd : Continuous fun t : ℝ × ℝ × ℝ => t.2))
    exact hModel.comp_continuousOn (h₀.prodMk (h₁.prodMk h₂))
  have hPolyAppend : ∀ H₁ H₂ : PolyCell3,
      polyCellSet (H₁ ++ H₂) = polyCellSet H₁ ∩ polyCellSet H₂ := by
    intro H₁ H₂; ext x; simp [polyCellSet, or_imp, forall_and]
  have hPolyClosed : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq]; exact isClosed_univ
    | cons p rest ih =>
      have hEq : polyCellSet (p :: rest) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet rest := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih
  have hPolyConv : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 := add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
            (mul_le_mul_of_nonneg_left (hy p hp) hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]
  have hBoxEq : ∀ a b : R3,
      polyCellSet (boxPolyCell a b) =
        {x : R3 | a 0 ≤ x 0 ∧ x 0 ≤ b 0 ∧ a 1 ≤ x 1 ∧ x 1 ≤ b 1 ∧ a 2 ≤ x 2 ∧ x 2 ≤ b 2} := by
    intro a b; ext x
    simp only [boxPolyCell, polyCellSet, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Set.mem_setOf_eq, hInnerMk]
    constructor
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hBoxInt : ∀ a b : R3, a 0 < b 0 → a 1 < b 1 → a 2 < b 2 →
      (interior (polyCellSet (boxPolyCell a b))).Nonempty := by
    intro a b h0 h1 h2
    let U : Set R3 :=
      {x : R3 | a 0 < x 0 ∧ x 0 < b 0 ∧ a 1 < x 1 ∧ x 1 < b 1 ∧ a 2 < x 2 ∧ x 2 < b 2}
    have hOpen : IsOpen U :=
      (isOpen_lt continuous_const (hContCoord 0)).inter
        ((isOpen_lt (hContCoord 0) continuous_const).inter
          ((isOpen_lt continuous_const (hContCoord 1)).inter
            ((isOpen_lt (hContCoord 1) continuous_const).inter
              ((isOpen_lt continuous_const (hContCoord 2)).inter
                (isOpen_lt (hContCoord 2) continuous_const)))))
    have hSub : U ⊆ polyCellSet (boxPolyCell a b) := by
      intro x hx
      rw [hBoxEq]
      exact ⟨le_of_lt hx.1, le_of_lt hx.2.1, le_of_lt hx.2.2.1,
        le_of_lt hx.2.2.2.1, le_of_lt hx.2.2.2.2.1, le_of_lt hx.2.2.2.2.2⟩
    refine ⟨BraidClosure.mkR3 ((a 0 + b 0) / 2) ((a 1 + b 1) / 2) ((a 2 + b 2) / 2),
      mem_interior.mpr ⟨U, hSub, hOpen, ?_⟩⟩
    dsimp [U]
    rw [hMkR3_0, hMkR3_1, hMkR3_2]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

  
  
  
  have hStrictInt : ∀ (H : PolyCell3) (q : R3 × ℝ),
      (interior (polyCellSet H)).Nonempty →
      (∃ x₀ ∈ polyCellSet H, inner ℝ q.1 x₀ < q.2) →
      (interior (polyCellSet (H ++ [q]))).Nonempty := by
    rintro H q ⟨z₀, hz₀⟩ ⟨x₀, hx₀, hlt⟩
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz₀) with ⟨ρ, hρ_pos, hBall⟩
    let δ : ℝ := q.2 - inner ℝ q.1 x₀
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    let M : ℝ := |inner ℝ q.1 (z₀ - x₀)| + 1
    have hM_pos : 0 < M := by positivity
    let t : ℝ := min (1 / 2) (δ / (2 * M))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
    have ht_le : t ≤ 1 / 2 := min_le_left _ _
    have ht_le_div : t ≤ δ / (2 * M) := min_le_right _ _
    let w : R3 := (1 - t) • x₀ + t • z₀
    have hw_lt : inner ℝ q.1 w < q.2 := by
      have hdiff : w = x₀ + t • (z₀ - x₀) := by dsimp [w]; module
      have hbd : t * inner ℝ q.1 (z₀ - x₀) ≤ δ / 2 := by
        have h1 : inner ℝ q.1 (z₀ - x₀) ≤ M := by
          dsimp [M]; linarith [le_abs_self (inner ℝ q.1 (z₀ - x₀))]
        calc t * inner ℝ q.1 (z₀ - x₀)
            ≤ t * M := mul_le_mul_of_nonneg_left h1 (le_of_lt ht_pos)
          _ ≤ (δ / (2 * M)) * M := mul_le_mul_of_nonneg_right ht_le_div (le_of_lt hM_pos)
          _ = δ / 2 := by field_simp [ne_of_gt hM_pos]
      rw [hdiff, inner_add_right, real_inner_smul_right]
      dsimp [δ] at hbd
      linarith
    let U : Set R3 := Metric.ball w (t * ρ) ∩ {y : R3 | inner ℝ q.1 y < q.2}
    have hOpenU : IsOpen U :=
      Metric.isOpen_ball.inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const)
    have hwU : w ∈ U := ⟨Metric.mem_ball_self (mul_pos ht_pos hρ_pos), hw_lt⟩
    refine ⟨w, mem_interior.mpr ⟨U, ?_, hOpenU, hwU⟩⟩
    rintro y ⟨hyBall, hyLt⟩
    rw [hPolyAppend]
    refine ⟨?_, ?_⟩
    · let z : R3 := z₀ + t⁻¹ • (y - w)
      have hzBall : z ∈ Metric.ball z₀ ρ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : z - z₀ = t⁻¹ • (y - w) := by dsimp [z]; abel
        rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt ht_pos))]
        rw [Metric.mem_ball, dist_eq_norm] at hyBall
        exact (inv_mul_lt_iff₀ ht_pos).mpr hyBall
      have hy_conv : (1 - t) • x₀ + t • z = y := by
        dsimp [z, w]
        rw [smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt ht_pos), one_smul]
        abel
      rw [← hy_conv]
      exact hPolyConv H hx₀ (hBall hzBall) (by linarith) (le_of_lt ht_pos) (by ring)
    · intro r hr
      simp only [List.mem_singleton] at hr
      subst hr
      exact le_of_lt hyLt

  have hSplitSingle : ∀ (p : R3 × ℝ) (H : PolyCell3),
      (interior (polyCellSet H)).Nonempty →
      let subH := ocSplitPolyCellByPlane p H
      IsPolyCellPartition (polyCellSet H) subH ∧
      (∀ K ∈ subH, polyCellSet K ⊆ polyCellSet H) ∧
      (∀ K ∈ subH,
        (∀ x ∈ polyCellSet K, inner ℝ p.1 x ≤ p.2) ∨
        (∀ x ∈ polyCellSet K, p.2 ≤ inner ℝ p.1 x)) := by
    intro p H hIntH
    dsimp only [ocSplitPolyCellByPlane]
    by_cases hp0' : p.1 = 0
    · have hp0 : @decide (p.1 = 0) (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) hp0'
      rw [if_pos hp0]
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · intro K hK; simp only [List.mem_singleton] at hK; subst hK; exact hIntH
      · intro i j hij; exfalso; apply hij
        exact Fin.ext (by have hi : i.val < 1 := i.isLt; have hj : j.val < 1 := j.isLt; omega)
      · ext x; simp
      · intro K hK; simp only [List.mem_singleton] at hK; subst hK; exact Set.Subset.rfl
      · intro K _; rcases le_total 0 p.2 with hle | hge
        · left; intro x _; simp [hp0', hle]
        · right; intro x _; simp [hp0', hge]
    · have hp0 : ¬ (@decide (p.1 = 0) (Classical.propDecidable _) = true) :=
        fun hd => hp0' (@of_decide_eq_true _ (Classical.propDecidable _) hd)
      rw [if_neg hp0]
      have hp_ne : p.1 ≠ 0 := hp0'
      have hnorm_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp_ne
      let H_le : PolyCell3 := H ++ [p]
      let H_ge : PolyCell3 := H ++ [(-p.1, -p.2)]
      let pred : PolyCell3 → Bool := fun H' =>
        @decide (interior (polyCellSet H')).Nonempty (Classical.propDecidable _)
      have hPredIff : ∀ H', pred H' = true ↔ (interior (polyCellSet H')).Nonempty :=
        fun H' => ⟨@of_decide_eq_true _ (Classical.propDecidable _),
          @decide_eq_true _ (Classical.propDecidable _)⟩
      let subH : List PolyCell3 := ([H_le, H_ge]).filter pred
      change IsPolyCellPartition (polyCellSet H) subH ∧
        (∀ K ∈ subH, polyCellSet K ⊆ polyCellSet H) ∧
        (∀ K ∈ subH,
          (∀ x ∈ polyCellSet K, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet K, p.2 ≤ inner ℝ p.1 x))
      have hDisjLeGe : Disjoint (interior (polyCellSet H_le)) (interior (polyCellSet H_ge)) := by
        rw [Set.disjoint_left]
        intro w hw1 hw2
        rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw1) with ⟨ε₁, hε₁, hB₁⟩
        rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw2) with ⟨ε₂, hε₂, hB₂⟩
        let ε : ℝ := min ε₁ ε₂
        have hε : 0 < ε := lt_min hε₁ hε₂
        let c : ℝ := ε / (2 * ‖p.1‖)
        have hc_pos : 0 < c := div_pos hε (by positivity)
        let u : R3 := c • p.1
        have hu_norm : ‖u‖ < ε := by
          dsimp [u, c]
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt hc_pos)]
          have hhalf : ε / (2 * ‖p.1‖) * ‖p.1‖ = ε / 2 := by field_simp [ne_of_gt hnorm_pos]
          linarith
        have hw_plus : w + u ∈ polyCellSet H_le := by
          apply hB₁
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          exact lt_of_lt_of_le hu_norm (min_le_left _ _)
        have hw_minus : w - u ∈ polyCellSet H_ge := by
          apply hB₂
          rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
          exact lt_of_lt_of_le hu_norm (min_le_right _ _)
        rw [hPolyAppend] at hw_plus hw_minus
        have hle_p : inner ℝ p.1 (w + u) ≤ p.2 := hw_plus.2 p (by simp)
        have hge_p : inner ℝ (-p.1) (w - u) ≤ -p.2 := hw_minus.2 (-p.1, -p.2) (by simp)
        rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hle_p
        rw [inner_neg_left, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq] at hge_p
        have hpos_term : 0 < c * ‖p.1‖ ^ 2 := by positivity
        linarith
      have hIntMem : ∀ K ∈ subH, (interior (polyCellSet K)).Nonempty := by
        intro K hK
        exact (hPredIff K).mp (List.mem_filter.mp hK).2
      have hSubMem : ∀ K ∈ subH, polyCellSet K ⊆ polyCellSet H := by
        intro K hK x hx
        have hKmem := (List.mem_filter.mp hK).1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hKmem
        rcases hKmem with rfl | rfl <;> (rw [hPolyAppend] at hx; exact hx.1)
      have hSideMem : ∀ K ∈ subH,
          (∀ x ∈ polyCellSet K, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet K, p.2 ≤ inner ℝ p.1 x) := by
        intro K hK
        have hKmem := (List.mem_filter.mp hK).1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hKmem
        rcases hKmem with rfl | rfl
        · left; intro x hx; rw [hPolyAppend] at hx; exact hx.2 p (by simp)
        · right; intro x hx; rw [hPolyAppend] at hx
          have hneg := hx.2 (-p.1, -p.2) (by simp)
          rw [inner_neg_left] at hneg; linarith
      have hDisjSub : ∀ i j : Fin subH.length, i ≠ j →
          Disjoint (interior (polyCellSet subH[i])) (interior (polyCellSet subH[j])) := by
        have hCases : subH = [] ∨ subH = [H_le] ∨ subH = [H_ge] ∨ subH = [H_le, H_ge] := by
          dsimp only [subH, List.filter]
          cases pred H_le <;> cases pred H_ge <;> simp
        have hAux : ∀ L : List PolyCell3,
            (L = [] ∨ L = [H_le] ∨ L = [H_ge] ∨ L = [H_le, H_ge]) →
            ∀ i j : Fin L.length, i ≠ j →
              Disjoint (interior (polyCellSet L[i])) (interior (polyCellSet L[j])) := by
          rintro _ (rfl | rfl | rfl | rfl)
          · intro i; exact Fin.elim0 i
          · intro i j hij; exfalso; apply hij
            exact Fin.ext (by have hi : i.val < 1 := i.isLt; have hj : j.val < 1 := j.isLt; omega)
          · intro i j hij; exfalso; apply hij
            exact Fin.ext (by have hi : i.val < 1 := i.isLt; have hj : j.val < 1 := j.isLt; omega)
          · intro i j hij
            fin_cases i <;> fin_cases j
            · exact absurd rfl hij
            · exact hDisjLeGe
            · exact hDisjLeGe.symm
            · exact absurd rfl hij
        exact hAux subH hCases
      have hUnion : polyCellSet H = {x : R3 | ∃ K ∈ subH, x ∈ polyCellSet K} := by
        ext x
        constructor
        · intro hx
          have hmemLe : x ∈ polyCellSet H_le ↔ inner ℝ p.1 x ≤ p.2 := by
            rw [hPolyAppend]
            exact ⟨fun h => h.2 p (by simp), fun h => ⟨hx, fun q hq => by
              simp only [List.mem_singleton] at hq; subst hq; exact h⟩⟩
          have hmemGe : x ∈ polyCellSet H_ge ↔ p.2 ≤ inner ℝ p.1 x := by
            rw [hPolyAppend]
            exact ⟨fun h => by
              have hn := h.2 (-p.1, -p.2) (by simp); rw [inner_neg_left] at hn; linarith,
              fun h => ⟨hx, fun q hq => by
                simp only [List.mem_singleton] at hq; subst hq
                dsimp; rw [inner_neg_left]; linarith⟩⟩
          rcases lt_trichotomy (inner ℝ p.1 x) p.2 with hlt | heq | hgt
          · have hneLe : (interior (polyCellSet H_le)).Nonempty :=
              hStrictInt H p hIntH ⟨x, hx, hlt⟩
            exact ⟨H_le, List.mem_filter.mpr ⟨by simp, (hPredIff H_le).mpr hneLe⟩,
              hmemLe.mpr (le_of_lt hlt)⟩
          · obtain ⟨z₀, hz₀⟩ := hIntH
            rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz₀) with ⟨ρ, hρ, hBz₀⟩
            let c₀ : ℝ := ρ / (2 * ‖p.1‖)
            have hc₀ : 0 < c₀ := div_pos hρ (by positivity)
            let v₀ : R3 := c₀ • p.1
            have hv₀_norm : ‖v₀‖ < ρ := by
              dsimp [v₀, c₀]
              rw [norm_smul, Real.norm_of_nonneg (le_of_lt hc₀)]
              have hhalf : ρ / (2 * ‖p.1‖) * ‖p.1‖ = ρ / 2 := by field_simp [ne_of_gt hnorm_pos]
              linarith
            have hz_minus : z₀ - v₀ ∈ polyCellSet H := by
              apply hBz₀
              rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
              exact hv₀_norm
            have hz_plus : z₀ + v₀ ∈ polyCellSet H := by
              apply hBz₀
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
              exact hv₀_norm
            have hgap : inner ℝ p.1 (z₀ - v₀) < inner ℝ p.1 (z₀ + v₀) := by
              rw [inner_sub_right, inner_add_right, real_inner_smul_right,
                real_inner_self_eq_norm_sq]
              have : 0 < c₀ * ‖p.1‖ ^ 2 := by positivity
              linarith
            have hor : inner ℝ p.1 (z₀ - v₀) < p.2 ∨ p.2 < inner ℝ p.1 (z₀ + v₀) := by
              rcases lt_or_ge (inner ℝ p.1 (z₀ - v₀)) p.2 with hlt_z | hge_z
              · exact Or.inl hlt_z
              · exact Or.inr (by linarith)
            rcases hor with hlt_z | hgt_z
            · have hneLe : (interior (polyCellSet H_le)).Nonempty :=
                hStrictInt H p ⟨z₀, hz₀⟩ ⟨z₀ - v₀, hz_minus, hlt_z⟩
              exact ⟨H_le, List.mem_filter.mpr ⟨by simp, (hPredIff H_le).mpr hneLe⟩,
                hmemLe.mpr (le_of_eq heq)⟩
            · have hneGe : (interior (polyCellSet H_ge)).Nonempty := by
                refine hStrictInt H (-p.1, -p.2) ⟨z₀, hz₀⟩ ⟨z₀ + v₀, hz_plus, ?_⟩
                dsimp; rw [inner_neg_left]; linarith
              exact ⟨H_ge, List.mem_filter.mpr ⟨by simp, (hPredIff H_ge).mpr hneGe⟩,
                hmemGe.mpr (le_of_eq heq.symm)⟩
          · have hneGe : (interior (polyCellSet H_ge)).Nonempty := by
              refine hStrictInt H (-p.1, -p.2) hIntH ⟨x, hx, ?_⟩
              dsimp; rw [inner_neg_left]; linarith
            exact ⟨H_ge, List.mem_filter.mpr ⟨by simp, (hPredIff H_ge).mpr hneGe⟩,
              hmemGe.mpr (le_of_lt hgt)⟩
        · rintro ⟨K, hK, hxK⟩
          exact hSubMem K hK hxK
      exact ⟨⟨hIntMem, hDisjSub, hUnion⟩, hSubMem, hSideMem⟩

  have hSplitList : ∀ (p : R3 × ℝ) (X : Set R3) (cells : List PolyCell3),
      IsPolyCellPartition X cells →
      let cells' := ocSplitPolyCellsList p cells
      IsPolyCellPartition X cells' ∧
      (∀ K ∈ cells', ∃ H ∈ cells, polyCellSet K ⊆ polyCellSet H) ∧
      (∀ K ∈ cells',
        (∀ x ∈ polyCellSet K, inner ℝ p.1 x ≤ p.2) ∨
        (∀ x ∈ polyCellSet K, p.2 ≤ inner ℝ p.1 x)) := by
    intro p X cells hPart
    induction cells generalizing X with
    | nil =>
      rcases hPart with ⟨_, _, hX⟩
      refine ⟨⟨by simp [ocSplitPolyCellsList], fun i => Fin.elim0 i, ?_⟩,
        by simp [ocSplitPolyCellsList], by simp [ocSplitPolyCellsList]⟩
      simpa [ocSplitPolyCellsList] using hX
    | cons H rest ih =>
      rcases hPart with ⟨hIntAll, hDisjAll, hX⟩
      have hIntH : (interior (polyCellSet H)).Nonempty := hIntAll H (by simp)
      let X_rest : Set R3 := {x : R3 | ∃ H' ∈ rest, x ∈ polyCellSet H'}
      have hPartRest : IsPolyCellPartition X_rest rest := by
        refine ⟨fun H' hH' => hIntAll H' (by simp [hH']), ?_, rfl⟩
        intro i j hij
        have hi' : i.val + 1 < (H :: rest).length := by simp [i.isLt]
        have hj' : j.val + 1 < (H :: rest).length := by simp [j.isLt]
        have hne : (⟨i.val + 1, hi'⟩ : Fin (H :: rest).length) ≠ ⟨j.val + 1, hj'⟩ := by
          intro heq; apply hij; ext; simpa using congrArg Fin.val heq
        simpa using hDisjAll ⟨i.val + 1, hi'⟩ ⟨j.val + 1, hj'⟩ hne
      obtain ⟨hPartH, hSubH, hSideH⟩ := hSplitSingle p H hIntH
      obtain ⟨hPartR, hSubR, hSideR⟩ := ih X_rest hPartRest
      dsimp only [ocSplitPolyCellsList]
      let L₁ := ocSplitPolyCellByPlane p H
      let L₂ := ocSplitPolyCellsList p rest
      change IsPolyCellPartition X (L₁ ++ L₂) ∧ _ ∧ _
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · intro K hK
        rcases List.mem_append.mp hK with h1 | h2
        · exact hPartH.1 K h1
        · exact hPartR.1 K h2
      · intro i j hij
        have hCross : ∀ (a : Fin L₁.length) (b : Fin L₂.length),
            Disjoint (interior (polyCellSet L₁[a])) (interior (polyCellSet L₂[b])) := by
          intro a b
          have hSubA : polyCellSet L₁[a] ⊆ polyCellSet H := hSubH L₁[a] (List.getElem_mem _)
          obtain ⟨H_b, hHb_mem, hSubB⟩ := hSubR L₂[b] (List.getElem_mem _)
          obtain ⟨idx_b, hidx_lt, rfl⟩ := List.getElem_of_mem hHb_mem
          have hDisj0 := hDisjAll ⟨0, by simp⟩ ⟨idx_b + 1, by simp [hidx_lt]⟩ (by simp)
          exact Disjoint.mono (interior_mono hSubA) (interior_mono hSubB) hDisj0
        have hi_sum : i.val < L₁.length + L₂.length := by
          simpa only [List.length_append] using i.isLt
        have hj_sum : j.val < L₁.length + L₂.length := by
          simpa only [List.length_append] using j.isLt
        change Disjoint (interior (polyCellSet (L₁ ++ L₂)[i.val]))
          (interior (polyCellSet (L₁ ++ L₂)[j.val]))
        by_cases hi : i.val < L₁.length
        · by_cases hj : j.val < L₁.length
          · have hne : (⟨i.val, hi⟩ : Fin L₁.length) ≠ ⟨j.val, hj⟩ := by
              intro heq; apply hij; ext
              exact congrArg (fun k : Fin L₁.length => k.val) heq
            rw [List.getElem_append_left hi, List.getElem_append_left hj]
            exact hPartH.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hne
          · have hj2 : j.val - L₁.length < L₂.length := by omega
            rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
            exact hCross ⟨i.val, hi⟩ ⟨j.val - L₁.length, hj2⟩
        · by_cases hj : j.val < L₁.length
          · have hi2 : i.val - L₁.length < L₂.length := by omega
            rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
            exact (hCross ⟨j.val, hj⟩ ⟨i.val - L₁.length, hi2⟩).symm
          · have hi2 : i.val - L₁.length < L₂.length := by omega
            have hj2 : j.val - L₁.length < L₂.length := by omega
            have hne : (⟨i.val - L₁.length, hi2⟩ : Fin L₂.length) ≠ ⟨j.val - L₁.length, hj2⟩ := by
              intro heq; apply hij; ext
              have := congrArg Fin.val heq; dsimp at this; omega
            rw [List.getElem_append_right (Nat.le_of_not_lt hi),
              List.getElem_append_right (Nat.le_of_not_lt hj)]
            exact hPartR.2.1 ⟨i.val - L₁.length, hi2⟩ ⟨j.val - L₁.length, hj2⟩ hne
      · rw [hX]
        ext x
        simp only [Set.mem_setOf_eq, List.mem_cons, List.mem_append]
        constructor
        · rintro ⟨H', rfl | hH'rest, hxH'⟩
          · rw [hPartH.2.2] at hxH'
            rcases hxH' with ⟨K, hKL₁, hxK⟩
            exact ⟨K, Or.inl hKL₁, hxK⟩
          · have hxR : x ∈ X_rest := ⟨H', hH'rest, hxH'⟩
            rw [hPartR.2.2] at hxR
            rcases hxR with ⟨K, hKL₂, hxK⟩
            exact ⟨K, Or.inr hKL₂, hxK⟩
        · rintro ⟨K, hKL₁ | hKL₂, hxK⟩
          · exact ⟨H, Or.inl rfl, hSubH K hKL₁ hxK⟩
          · obtain ⟨H', hH', hSub'⟩ := hSubR K hKL₂
            exact ⟨H', Or.inr hH', hSub' hxK⟩
      · intro K hK
        rcases List.mem_append.mp hK with h1 | h2
        · exact ⟨H, by simp, hSubH K h1⟩
        · obtain ⟨H', hH', hSub'⟩ := hSubR K h2
          exact ⟨H', by simp [hH'], hSub'⟩
      · intro K hK
        rcases List.mem_append.mp hK with h1 | h2
        · exact hSideH K h1
        · exact hSideR K h2

  have hClause1 : ∀ (X : Set R3) (planes : List (R3 × ℝ)) (cells : List PolyCell3),
      IsPolyCellPartition X cells →
      let cells' := ocSplitPolyCellsMany planes cells
      IsPolyCellPartition X cells' ∧
      (∀ K ∈ cells', ∃ H ∈ cells, polyCellSet K ⊆ polyCellSet H) ∧
      (∀ K ∈ cells', ∀ p ∈ planes,
        (∀ x ∈ polyCellSet K, inner ℝ p.1 x ≤ p.2) ∨
        (∀ x ∈ polyCellSet K, p.2 ≤ inner ℝ p.1 x)) := by
    intro X planes
    induction planes with
    | nil =>
      intro cells hPart
      exact ⟨hPart, fun K hK => ⟨K, hK, Set.Subset.rfl⟩, fun _ _ p hp => by simp at hp⟩
    | cons p ps ih =>
      intro cells hPart
      obtain ⟨hPart1, hSub1, hSide1⟩ := hSplitList p X cells hPart
      obtain ⟨hPart2, hSub2, hSide2⟩ := ih (ocSplitPolyCellsList p cells) hPart1
      dsimp only [ocSplitPolyCellsMany]
      refine ⟨hPart2, ?_, ?_⟩
      · intro K hK
        obtain ⟨K₁, hK₁, hSubK₁⟩ := hSub2 K hK
        obtain ⟨H, hH, hSubH⟩ := hSub1 K₁ hK₁
        exact ⟨H, hH, hSubK₁.trans hSubH⟩
      · intro K hK q hq
        rcases List.mem_cons.mp hq with rfl | hq_ps
        · obtain ⟨K₁, hK₁, hSubK₁⟩ := hSub2 K hK
          rcases hSide1 K₁ hK₁ with hle | hge
          · left; intro x hx; exact hle x (hSubK₁ hx)
          · right; intro x hx; exact hge x (hSubK₁ hx)
        · exact hSide2 K hK q hq_ps

  
  
  
  have hPullbackMem : ∀ (M : R3 →ᵃ[ℝ] R3) (H_E : PolyCell3) (x : R3),
      x ∈ polyCellSet (H_E.map (pullbackPlane3 M)) ↔ M x ∈ polyCellSet H_E := by
    intro M H_E x
    simp only [polyCellSet, Set.mem_setOf_eq, List.mem_map, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, pullbackPlane3]
    have hMx : M x = M.linear x + M 0 := by simpa [vadd_eq_add] using M.map_vadd 0 x
    rw [hMx]
    refine forall₂_congr fun p _ => ?_
    rw [LinearMap.adjoint_inner_left, inner_add_right]
    constructor <;> intro h <;> linarith

  have hClause2 : ∀ (H_X : PolyCell3) (Y : Set R3) (n : ℕ) (G : R3 → R3) (E : R3 → (Fin n → ℝ)),
      let X := polyCellSet H_X
      (interior X).Nonempty →
      IsPiecewiseAffineMapOn X G →
      Set.MapsTo G X Y →
      IsZHChartPAOn Y E →
      IsZHChartPAOn X (E ∘ G) := by
    intro H_X Y n G E X hIntX hPAG hMaps hPAE
    rcases hPAG with ⟨hContG, cellsG, hPartG, hAffG⟩
    rcases hPAE with ⟨hContE, cellsE, hPartE, hAffE⟩
    let affG : PolyCell3 → (R3 →ᵃ[ℝ] R3) := fun H =>
      if h : H ∈ cellsG then Classical.choose (hAffG H h) else AffineMap.id ℝ R3
    let affE : PolyCell3 → (R3 →ᵃ[ℝ] (Fin n → ℝ)) := fun H =>
      if h : H ∈ cellsE then Classical.choose (hAffE H h) else AffineMap.const ℝ R3 0
    have hAffG_spec : ∀ H (h : H ∈ cellsG), Set.EqOn G (affG H) (polyCellSet H) := by
      intro H h; dsimp [affG]; rw [dif_pos h]; exact Classical.choose_spec (hAffG H h)
    have hAffE_spec : ∀ H (h : H ∈ cellsE), Set.EqOn E (affE H) (polyCellSet H) := by
      intro H h; dsimp [affE]; rw [dif_pos h]; exact Classical.choose_spec (hAffE H h)
    let pieces : List (PolyCell3 × (R3 →ᵃ[ℝ] (Fin n → ℝ))) :=
      cellsG.flatMap fun H_G =>
        cellsE.map fun H_E =>
          (H_G ++ H_E.map (pullbackPlane3 (affG H_G)), (affE H_E).comp (affG H_G))
    refine hEngPAFin H_X n (E ∘ G) pieces hIntX (hContE.comp hContG hMaps) ?_ ?_
    · intro x hx
      have hxG : x ∈ {z : R3 | ∃ H ∈ cellsG, z ∈ polyCellSet H} := hPartG.2.2 ▸ hx
      rcases hxG with ⟨H_G, hHG, hxHG⟩
      have hGx_eq : G x = affG H_G x := hAffG_spec H_G hHG hxHG
      have hGxY : G x ∈ {z : R3 | ∃ H ∈ cellsE, z ∈ polyCellSet H} := hPartE.2.2 ▸ hMaps hx
      rcases hGxY with ⟨H_E, hHE, hGxHE⟩
      rw [hGx_eq, ← hPullbackMem] at hGxHE
      refine ⟨(H_G ++ H_E.map (pullbackPlane3 (affG H_G)), (affE H_E).comp (affG H_G)), ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨H_G, hHG, List.mem_map.mpr ⟨H_E, hHE, rfl⟩⟩
      · rw [hPolyAppend]; exact ⟨hxHG, hGxHE⟩
    · rintro ⟨H_p, A_p⟩ hp x ⟨_, hxHp⟩
      rcases List.mem_flatMap.mp hp with ⟨H_G, hHG, hpE⟩
      rcases List.mem_map.mp hpE with ⟨H_E, hHE, hPairEq⟩
      rcases Prod.mk.inj hPairEq with ⟨rfl, rfl⟩
      rw [hPolyAppend] at hxHp
      have hGx : G x = affG H_G x := hAffG_spec H_G hHG hxHp.1
      have hAffInHE : affG H_G x ∈ polyCellSet H_E := (hPullbackMem (affG H_G) H_E x).mp hxHp.2
      change E (G x) = affE H_E (affG H_G x)
      rw [hGx]
      exact hAffE_spec H_E hHE hAffInHE

  
  
  
  have hClause3 : ∀ (n : ℕ) (C : Set (Fin n → ℝ)) (Qs : List (List ((Fin n → ℝ) →ᵃ[ℝ] ℝ))),
      Convex ℝ C →
      C.Nonempty →
      (∀ w ∈ C, ∃ I ∈ Qs, ∀ u ∈ I, u w ≤ 0) →
      (∀ I ∈ Qs, ∀ u ∈ I, (∀ w ∈ C, u w ≤ 0) ∨ (∀ w ∈ C, 0 ≤ u w)) →
      ∃ I ∈ Qs, ∀ w ∈ C, ∀ u ∈ I, u w ≤ 0 := by
    intro n C Qs hConv hNonempty hCov hSign
    by_contra hNot
    rcases hNonempty with ⟨w₀, hw₀⟩
    obtain ⟨I₀, hI₀_mem, _⟩ := hCov w₀ hw₀
    let M : ℕ := Qs.length
    have hM_pos : 0 < M := List.length_pos_of_mem hI₀_mem
    have hEach : ∀ r : Fin M, ∃ w ∈ C, ∃ u ∈ Qs[r], 0 < u w := by
      intro r
      have hr_mem : Qs[r] ∈ Qs := List.getElem_mem _
      by_contra hAllLe
      push_neg at hAllLe
      exact hNot ⟨Qs[r], hr_mem, hAllLe⟩
    choose w_pt hw_mem u_fn hu_mem hu_pos using hEach
    have hu_nonneg : ∀ (r : Fin M) (w : Fin n → ℝ), w ∈ C → 0 ≤ u_fn r w := by
      intro r w hw
      rcases hSign Qs[r] (List.getElem_mem _) (u_fn r) (hu_mem r) with hAllLe | hAllGe
      · exfalso; linarith [hAllLe (w_pt r) (hw_mem r), hu_pos r]
      · exact hAllGe w hw
    let c : ℝ := (M : ℝ)⁻¹
    have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hc_pos : 0 < c := inv_pos.mpr hM_rpos
    have hsum_c : ∑ _r : Fin M, c = 1 := by
      simp [c, ne_of_gt hM_rpos]
    let w_bar : Fin n → ℝ := ∑ r : Fin M, c • w_pt r
    have hw_bar_mem : w_bar ∈ C :=
      hConv.sum_mem (fun _ _ => le_of_lt hc_pos) hsum_c (fun r _ => hw_mem r)
    obtain ⟨I_star, hI_star_mem, hI_star_le⟩ := hCov w_bar hw_bar_mem
    obtain ⟨idx, hidx_lt, hI_eq⟩ := List.getElem_of_mem hI_star_mem
    let r₀ : Fin M := ⟨idx, hidx_lt⟩
    have hr₀_le : u_fn r₀ w_bar ≤ 0 := by
      apply hI_star_le (u_fn r₀)
      rw [← hI_eq]
      exact hu_mem r₀
    have hAffEval : ∀ (u : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (z : Fin n → ℝ),
        u z = u.linear z + u 0 := fun u z => by
      simpa [vadd_eq_add] using u.map_vadd 0 z
    have hr₀_sum : u_fn r₀ w_bar = ∑ r : Fin M, c * u_fn r₀ (w_pt r) := by
      calc u_fn r₀ w_bar
          = (u_fn r₀).linear (∑ r : Fin M, c • w_pt r) + u_fn r₀ 0 := hAffEval (u_fn r₀) w_bar
        _ = (∑ r : Fin M, c * (u_fn r₀).linear (w_pt r)) + (∑ _r : Fin M, c) * u_fn r₀ 0 := by
            rw [map_sum, hsum_c, one_mul]
            congr 1
            exact Finset.sum_congr rfl fun r _ => by simp [map_smul, smul_eq_mul]
        _ = ∑ r : Fin M, c * ((u_fn r₀).linear (w_pt r) + u_fn r₀ 0) := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun r _ => by ring
        _ = ∑ r : Fin M, c * u_fn r₀ (w_pt r) :=
            Finset.sum_congr rfl fun r _ => by rw [← hAffEval (u_fn r₀) (w_pt r)]
    have hrest_nonneg : 0 ≤ ∑ r ∈ Finset.univ.erase r₀, c * u_fn r₀ (w_pt r) :=
      Finset.sum_nonneg fun r _ => mul_nonneg (le_of_lt hc_pos) (hu_nonneg r₀ (w_pt r) (hw_mem r))
    have hsplit := Finset.add_sum_erase Finset.univ (fun r : Fin M => c * u_fn r₀ (w_pt r))
      (Finset.mem_univ r₀)
    have hterm_pos : 0 < c * u_fn r₀ (w_pt r₀) := mul_pos hc_pos (hu_pos r₀)
    linarith

  
  
  
  let coordAff : Fin 3 → (R3 →ᵃ[ℝ] ℝ) := fun i =>
    LinearMap.toAffineMap
      { toFun := fun x => x i
        map_add' := fun x y => by simp [PiLp.add_apply]
        map_smul' := fun c x => by simp [PiLp.smul_apply] }
  let gradAff : (R3 →ᵃ[ℝ] ℝ) → R3 := fun A =>
    BraidClosure.mkR3 (A.linear (BraidClosure.mkR3 1 0 0))
      (A.linear (BraidClosure.mkR3 0 1 0))
      (A.linear (BraidClosure.mkR3 0 0 1))
  let lePlane : (R3 →ᵃ[ℝ] ℝ) → (R3 →ᵃ[ℝ] ℝ) → (R3 × ℝ) :=
    fun A₁ A₂ => (gradAff (A₁ - A₂), -((A₁ - A₂) 0))
  have hLePlane : ∀ (A₁ A₂ : R3 →ᵃ[ℝ] ℝ) (x : R3),
      x ∈ polyCellSet [lePlane A₁ A₂] ↔ A₁ x ≤ A₂ x := by
    intro A₁ A₂ x
    simp only [polyCellSet, List.mem_singleton, forall_eq, Set.mem_setOf_eq, lePlane, gradAff]
    rw [hInnerMk]
    have hx_decomp : x = x 0 • BraidClosure.mkR3 1 0 0 + x 1 • BraidClosure.mkR3 0 1 0 +
        x 2 • BraidClosure.mkR3 0 0 1 := by
      ext i; fin_cases i <;> simp [BraidClosure.mkR3]
    have hLin : (A₁ - A₂).linear x =
        (A₁ - A₂).linear (BraidClosure.mkR3 1 0 0) * x 0 +
        (A₁ - A₂).linear (BraidClosure.mkR3 0 1 0) * x 1 +
        (A₁ - A₂).linear (BraidClosure.mkR3 0 0 1) * x 2 := by
      conv_lhs => rw [hx_decomp]
      simp only [map_add, map_smul, smul_eq_mul]
      ring
    have hAff : (A₁ - A₂) x = (A₁ - A₂).linear x + (A₁ - A₂) 0 := by
      simpa [vadd_eq_add] using (A₁ - A₂).map_vadd 0 x
    have hSub : (A₁ - A₂) x = A₁ x - A₂ x := rfl
    constructor <;> intro h <;> linarith
  have hContPA3 : ∀ e : PSSPAExpr 3, Continuous (fun x : R3 => pssEvalPAExpr e (fun i => x i)) := by
    intro e
    induction e with
    | var i => exact hContCoord i
    | const c => exact continuous_const
    | add e₁ e₂ ih₁ ih₂ => exact ih₁.add ih₂
    | smul c e ih => exact continuous_const.mul ih
    | max e₁ e₂ ih₁ ih₂ => exact ih₁.max ih₂
    | min e₁ e₂ ih₁ ih₂ => exact ih₁.min ih₂
  have hExPiecesPA3 : ∀ e : PSSPAExpr 3, ∃ ps : List (PolyCell3 × (R3 →ᵃ[ℝ] ℝ)),
      (∀ x : R3, ∃ p ∈ ps, x ∈ polyCellSet p.1) ∧
      (∀ p ∈ ps, ∀ x ∈ polyCellSet p.1, pssEvalPAExpr e (fun i => x i) = p.2 x) := by
    intro e
    induction e with
    | var i =>
      refine ⟨[([], coordAff i)], fun x => ⟨([], coordAff i), by simp, by simp [polyCellSet]⟩, ?_⟩
      intro p hp x _; simp only [List.mem_singleton] at hp; subst hp; rfl
    | const c =>
      refine ⟨[([], AffineMap.const ℝ R3 c)],
        fun x => ⟨([], AffineMap.const ℝ R3 c), by simp, by simp [polyCellSet]⟩, ?_⟩
      intro p hp x _; simp only [List.mem_singleton] at hp; subst hp; rfl
    | add e₁ e₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨ps₁, hCov₁, hEv₁⟩
      rcases ih₂ with ⟨ps₂, hCov₂, hEv₂⟩
      refine ⟨ps₁.flatMap fun p₁ => ps₂.map fun p₂ => (p₁.1 ++ p₂.1, p₁.2 + p₂.2), ?_, ?_⟩
      · intro x
        obtain ⟨p₁, hp₁, hx₁⟩ := hCov₁ x
        obtain ⟨p₂, hp₂, hx₂⟩ := hCov₂ x
        refine ⟨(p₁.1 ++ p₂.1, p₁.2 + p₂.2),
          List.mem_flatMap.mpr ⟨p₁, hp₁, List.mem_map.mpr ⟨p₂, hp₂, rfl⟩⟩, ?_⟩
        rw [hPolyAppend]; exact ⟨hx₁, hx₂⟩
      · intro p hp x hx
        rcases List.mem_flatMap.mp hp with ⟨p₁, hp₁, hp'⟩
        rcases List.mem_map.mp hp' with ⟨p₂, hp₂, rfl⟩
        rw [hPolyAppend] at hx
        dsimp [pssEvalPAExpr]
        rw [hEv₁ p₁ hp₁ x hx.1, hEv₂ p₂ hp₂ x hx.2]
    | smul c e ih =>
      rcases ih with ⟨ps, hCov, hEv⟩
      refine ⟨ps.map fun p => (p.1, c • p.2), ?_, ?_⟩
      · intro x
        obtain ⟨p, hp, hx⟩ := hCov x
        exact ⟨(p.1, c • p.2), List.mem_map.mpr ⟨p, hp, rfl⟩, hx⟩
      · intro p hp x hx
        rcases List.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩
        dsimp [pssEvalPAExpr]; rw [hEv p₀ hp₀ x hx]
    | max e₁ e₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨ps₁, hCov₁, hEv₁⟩
      rcases ih₂ with ⟨ps₂, hCov₂, hEv₂⟩
      refine ⟨ps₁.flatMap fun p₁ => ps₂.flatMap fun p₂ =>
        [(p₁.1 ++ p₂.1 ++ [lePlane p₂.2 p₁.2], p₁.2),
         (p₁.1 ++ p₂.1 ++ [lePlane p₁.2 p₂.2], p₂.2)], ?_, ?_⟩
      · intro x
        obtain ⟨p₁, hp₁, hx₁⟩ := hCov₁ x
        obtain ⟨p₂, hp₂, hx₂⟩ := hCov₂ x
        rcases le_total (p₂.2 x) (p₁.2 x) with hle | hge
        · refine ⟨(p₁.1 ++ p₂.1 ++ [lePlane p₂.2 p₁.2], p₁.2),
            List.mem_flatMap.mpr ⟨p₁, hp₁, List.mem_flatMap.mpr ⟨p₂, hp₂, by simp⟩⟩, ?_⟩
          rw [hPolyAppend, hPolyAppend, Set.mem_inter_iff, Set.mem_inter_iff, hLePlane]
          exact ⟨⟨hx₁, hx₂⟩, hle⟩
        · refine ⟨(p₁.1 ++ p₂.1 ++ [lePlane p₁.2 p₂.2], p₂.2),
            List.mem_flatMap.mpr ⟨p₁, hp₁, List.mem_flatMap.mpr ⟨p₂, hp₂, by simp⟩⟩, ?_⟩
          rw [hPolyAppend, hPolyAppend, Set.mem_inter_iff, Set.mem_inter_iff, hLePlane]
          exact ⟨⟨hx₁, hx₂⟩, hge⟩
      · intro p hp x hx
        rcases List.mem_flatMap.mp hp with ⟨p₁, hp₁, hp'⟩
        rcases List.mem_flatMap.mp hp' with ⟨p₂, hp₂, hp''⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp''
        rcases hp'' with rfl | rfl
        · rw [hPolyAppend, hPolyAppend, Set.mem_inter_iff, Set.mem_inter_iff, hLePlane] at hx
          dsimp [pssEvalPAExpr]
          rw [hEv₁ p₁ hp₁ x hx.1.1, hEv₂ p₂ hp₂ x hx.1.2]
          exact max_eq_left hx.2
        · rw [hPolyAppend, hPolyAppend, Set.mem_inter_iff, Set.mem_inter_iff, hLePlane] at hx
          dsimp [pssEvalPAExpr]
          rw [hEv₁ p₁ hp₁ x hx.1.1, hEv₂ p₂ hp₂ x hx.1.2]
          exact max_eq_right hx.2
    | min e₁ e₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨ps₁, hCov₁, hEv₁⟩
      rcases ih₂ with ⟨ps₂, hCov₂, hEv₂⟩
      refine ⟨ps₁.flatMap fun p₁ => ps₂.flatMap fun p₂ =>
        [(p₁.1 ++ p₂.1 ++ [lePlane p₁.2 p₂.2], p₁.2),
         (p₁.1 ++ p₂.1 ++ [lePlane p₂.2 p₁.2], p₂.2)], ?_, ?_⟩
      · intro x
        obtain ⟨p₁, hp₁, hx₁⟩ := hCov₁ x
        obtain ⟨p₂, hp₂, hx₂⟩ := hCov₂ x
        rcases le_total (p₁.2 x) (p₂.2 x) with hle | hge
        · refine ⟨(p₁.1 ++ p₂.1 ++ [lePlane p₁.2 p₂.2], p₁.2),
            List.mem_flatMap.mpr ⟨p₁, hp₁, List.mem_flatMap.mpr ⟨p₂, hp₂, by simp⟩⟩, ?_⟩
          rw [hPolyAppend, hPolyAppend, Set.mem_inter_iff, Set.mem_inter_iff, hLePlane]
          exact ⟨⟨hx₁, hx₂⟩, hle⟩
        · refine ⟨(p₁.1 ++ p₂.1 ++ [lePlane p₂.2 p₁.2], p₂.2),
            List.mem_flatMap.mpr ⟨p₁, hp₁, List.mem_flatMap.mpr ⟨p₂, hp₂, by simp⟩⟩, ?_⟩
          rw [hPolyAppend, hPolyAppend, Set.mem_inter_iff, Set.mem_inter_iff, hLePlane]
          exact ⟨⟨hx₁, hx₂⟩, hge⟩
      · intro p hp x hx
        rcases List.mem_flatMap.mp hp with ⟨p₁, hp₁, hp'⟩
        rcases List.mem_flatMap.mp hp' with ⟨p₂, hp₂, hp''⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp''
        rcases hp'' with rfl | rfl
        · rw [hPolyAppend, hPolyAppend, Set.mem_inter_iff, Set.mem_inter_iff, hLePlane] at hx
          dsimp [pssEvalPAExpr]
          rw [hEv₁ p₁ hp₁ x hx.1.1, hEv₂ p₂ hp₂ x hx.1.2]
          exact min_eq_left hx.2
        · rw [hPolyAppend, hPolyAppend, Set.mem_inter_iff, Set.mem_inter_iff, hLePlane] at hx
          dsimp [pssEvalPAExpr]
          rw [hEv₁ p₁ hp₁ x hx.1.1, hEv₂ p₂ hp₂ x hx.1.2]
          exact min_eq_right hx.2
  let piecesPA3 : PSSPAExpr 3 → List (PolyCell3 × (R3 →ᵃ[ℝ] ℝ)) :=
    fun e => Classical.choose (hExPiecesPA3 e)
  have hCovPA3 : ∀ (e : PSSPAExpr 3) (x : R3), ∃ p ∈ piecesPA3 e, x ∈ polyCellSet p.1 :=
    fun e => (Classical.choose_spec (hExPiecesPA3 e)).1
  have hEvalPA3 : ∀ (e : PSSPAExpr 3) (p : PolyCell3 × (R3 →ᵃ[ℝ] ℝ)),
      p ∈ piecesPA3 e → ∀ x ∈ polyCellSet p.1,
        pssEvalPAExpr e (fun i => x i) = p.2 x :=
    fun e => (Classical.choose_spec (hExPiecesPA3 e)).2
  let mkR3Aff : (R3 →ᵃ[ℝ] ℝ) → (R3 →ᵃ[ℝ] ℝ) → (R3 →ᵃ[ℝ] ℝ) → (R3 →ᵃ[ℝ] R3) :=
    fun A₀ A₁ A₂ =>
      { toFun := fun x => BraidClosure.mkR3 (A₀ x) (A₁ x) (A₂ x)
        linear :=
          { toFun := fun v => BraidClosure.mkR3 (A₀.linear v) (A₁.linear v) (A₂.linear v)
            map_add' := fun u v => by ext i; fin_cases i <;> simp [BraidClosure.mkR3]
            map_smul' := fun c v => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] }
        map_vadd' := fun p v => by
          ext i
          have h0 := A₀.map_vadd p v
          have h1 := A₁.map_vadd p v
          have h2 := A₂.map_vadd p v
          fin_cases i <;> simp [BraidClosure.mkR3, vadd_eq_add] at h0 h1 h2 ⊢ <;> assumption }
  have hPA3Branch : ∀ (H_X : PolyCell3) (F : R3 → R3)
      (bs : List (PolyCell3 × PSSPAExpr 3 × PSSPAExpr 3 × PSSPAExpr 3)),
      (interior (polyCellSet H_X)).Nonempty →
      (∀ x ∈ polyCellSet H_X, ∃ b ∈ bs, x ∈ polyCellSet b.1) →
      (∀ b ∈ bs, ∀ x ∈ polyCellSet H_X ∩ polyCellSet b.1,
        F x = BraidClosure.mkR3
          (pssEvalPAExpr b.2.1 (fun i => x i))
          (pssEvalPAExpr b.2.2.1 (fun i => x i))
          (pssEvalPAExpr b.2.2.2 (fun i => x i))) →
      IsPiecewiseAffineMapOn (polyCellSet H_X) F := by
    intro H_X F bs hIntX hCovB hEqB
    have hUnionClosedCont : ∀ (L : List (PolyCell3 × PSSPAExpr 3 × PSSPAExpr 3 × PSSPAExpr 3)),
        (∀ b ∈ L, ∀ x ∈ polyCellSet H_X ∩ polyCellSet b.1,
          F x = BraidClosure.mkR3
            (pssEvalPAExpr b.2.1 (fun i => x i))
            (pssEvalPAExpr b.2.2.1 (fun i => x i))
            (pssEvalPAExpr b.2.2.2 (fun i => x i))) →
        IsClosed {x : R3 | ∃ b ∈ L, x ∈ polyCellSet H_X ∩ polyCellSet b.1} ∧
        ContinuousOn F {x : R3 | ∃ b ∈ L, x ∈ polyCellSet H_X ∩ polyCellSet b.1} := by
      intro L
      induction L with
      | nil =>
        intro _
        have hEqEmpty : {x : R3 | ∃ b ∈ ([] : List (PolyCell3 × PSSPAExpr 3 × PSSPAExpr 3 × PSSPAExpr 3)),
            x ∈ polyCellSet H_X ∩ polyCellSet b.1} = ∅ := by
          ext x; simp
        rw [hEqEmpty]
        exact ⟨isClosed_empty, continuousOn_empty F⟩
      | cons b rest ih =>
        intro hEqL
        obtain ⟨hClRest, hContRest⟩ := ih (fun b' hb' => hEqL b' (List.mem_cons_of_mem _ hb'))
        let S_b : Set R3 := polyCellSet H_X ∩ polyCellSet b.1
        let S_rest : Set R3 := {x : R3 | ∃ b' ∈ rest, x ∈ polyCellSet H_X ∩ polyCellSet b'.1}
        have hSetEq : {x : R3 | ∃ b' ∈ b :: rest, x ∈ polyCellSet H_X ∩ polyCellSet b'.1} =
            S_b ∪ S_rest := by
          ext x; simp [S_b, S_rest]
        rw [hSetEq]
        have hClB : IsClosed S_b := (hPolyClosed H_X).inter (hPolyClosed b.1)
        have hContModel : Continuous (fun x : R3 => BraidClosure.mkR3
            (pssEvalPAExpr b.2.1 (fun i => x i))
            (pssEvalPAExpr b.2.2.1 (fun i => x i))
            (pssEvalPAExpr b.2.2.2 (fun i => x i))) :=
          hContMkR3 (hContPA3 b.2.1) (hContPA3 b.2.2.1) (hContPA3 b.2.2.2)
        have hContB : ContinuousOn F S_b :=
          hContModel.continuousOn.congr (fun x hx => hEqL b (by simp) x hx)
        exact ⟨hClB.union hClRest, hContB.union_of_isClosed hContRest hClB hClRest⟩
    have hSetHX : polyCellSet H_X = {x : R3 | ∃ b ∈ bs, x ∈ polyCellSet H_X ∩ polyCellSet b.1} := by
      ext x
      constructor
      · intro hx; obtain ⟨b, hb, hxb⟩ := hCovB x hx; exact ⟨b, hb, hx, hxb⟩
      · rintro ⟨b, _, hx, _⟩; exact hx
    have hContF : ContinuousOn F (polyCellSet H_X) := by
      rw [hSetHX]; exact (hUnionClosedCont bs hEqB).2
    let pieces : List (PolyCell3 × (R3 →ᵃ[ℝ] R3)) :=
      bs.flatMap fun b =>
        (piecesPA3 b.2.1).flatMap fun p₀ =>
          (piecesPA3 b.2.2.1).flatMap fun p₁ =>
            (piecesPA3 b.2.2.2).map fun p₂ =>
              (b.1 ++ p₀.1 ++ p₁.1 ++ p₂.1, mkR3Aff p₀.2 p₁.2 p₂.2)
    refine hEngPAR3 H_X F pieces hIntX hContF ?_ ?_
    · intro x hx
      obtain ⟨b, hb, hxb⟩ := hCovB x hx
      obtain ⟨p₀, hp₀, hxp₀⟩ := hCovPA3 b.2.1 x
      obtain ⟨p₁, hp₁, hxp₁⟩ := hCovPA3 b.2.2.1 x
      obtain ⟨p₂, hp₂, hxp₂⟩ := hCovPA3 b.2.2.2 x
      refine ⟨(b.1 ++ p₀.1 ++ p₁.1 ++ p₂.1, mkR3Aff p₀.2 p₁.2 p₂.2), ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨b, hb, List.mem_flatMap.mpr ⟨p₀, hp₀,
          List.mem_flatMap.mpr ⟨p₁, hp₁, List.mem_map.mpr ⟨p₂, hp₂, rfl⟩⟩⟩⟩
      · rw [hPolyAppend, hPolyAppend, hPolyAppend]
        exact ⟨⟨⟨hxb, hxp₀⟩, hxp₁⟩, hxp₂⟩
    · rintro ⟨H_p, A_p⟩ hp x ⟨hxX, hxHp⟩
      rcases List.mem_flatMap.mp hp with ⟨b, hb, hp₀⟩
      rcases List.mem_flatMap.mp hp₀ with ⟨p₀, hp₀_mem, hp₁⟩
      rcases List.mem_flatMap.mp hp₁ with ⟨p₁, hp₁_mem, hp₂⟩
      rcases List.mem_map.mp hp₂ with ⟨p₂, hp₂_mem, hPair⟩
      rcases Prod.mk.inj hPair with ⟨rfl, rfl⟩
      rw [hPolyAppend, hPolyAppend, hPolyAppend] at hxHp
      rw [hEqB b hb x ⟨hxX, hxHp.1.1.1⟩,
        hEvalPA3 b.2.1 p₀ hp₀_mem x hxHp.1.1.2,
        hEvalPA3 b.2.2.1 p₁ hp₁_mem x hxHp.1.2,
        hEvalPA3 b.2.2.2 p₂ hp₂_mem x hxHp.2]
      rfl

  
  
  
  have hEtaComb : ∀ r y : ℝ, 1 ≤ r →
      ssbccpEtaSym r y = min (max (y / 2) (y - r + 1)) (y + r - 1) := by
    intro r y hr
    dsimp [ssbccpEtaSym]
    have hsub : y - (r - 1) = y - r + 1 := by ring
    have hadd : y + (r - 1) = y + r - 1 := by ring
    rw [hsub, hadd]
    split_ifs with hy
    · symm; apply min_eq_left
      exact max_le (by linarith) (by linarith)
    · rw [max_eq_left (by linarith)]
  have hYSymComb : ∀ r u : ℝ, 1 ≤ r →
      ssbccpYSym r u = max (min (2 * u) (u + r - 1)) (u - r + 1) := by
    intro r u hr
    dsimp [ssbccpYSym]
    have hsub : u - (r - 1) = u - r + 1 := by ring
    rw [hsub]
    split_ifs with hu
    · symm; apply max_eq_left
      exact le_min (by linarith) (by linarith)
    · rw [min_eq_left (by linarith)]
  have hEtaYSym : ∀ r u : ℝ, 1 ≤ r → ssbccpEtaSym r (ssbccpYSym r u) = u := by
    intro r u hr
    dsimp [ssbccpYSym, ssbccpEtaSym]
    by_cases hu : 0 ≤ u
    · rw [if_pos hu]
      have hy0 : 0 ≤ min (2 * u) (u + r - 1) := le_min (by linarith) (by linarith)
      rw [if_pos hy0]
      rcases le_total (2 * u) (u + r - 1) with h1 | h2
      · rw [min_eq_left h1, show 2 * u / 2 = u by ring]
        exact max_eq_left (by linarith)
      · rw [min_eq_right h2, show u + r - 1 - (r - 1) = u by ring]
        exact max_eq_right (by linarith)
    · rw [if_neg hu]
      have hy0 : ¬ (0 ≤ max (2 * u) (u - (r - 1))) := by
        have : max (2 * u) (u - (r - 1)) < 0 := max_lt (by linarith) (by linarith)
        linarith
      rw [if_neg hy0]
      rcases le_total (u - (r - 1)) (2 * u) with h1 | h2
      · rw [max_eq_left h1, show 2 * u / 2 = u by ring]
        exact min_eq_left (by linarith)
      · rw [max_eq_right h2, show u - (r - 1) + (r - 1) = u by ring]
        exact min_eq_right (by linarith)
  have hYSymEta : ∀ r y : ℝ, 1 ≤ r → ssbccpYSym r (ssbccpEtaSym r y) = y := by
    intro r y hr
    dsimp [ssbccpEtaSym, ssbccpYSym]
    by_cases hy : 0 ≤ y
    · rw [if_pos hy]
      have hu0 : 0 ≤ max (y / 2) (y - (r - 1)) := le_trans (by linarith) (le_max_left _ _)
      rw [if_pos hu0]
      rcases le_total (y - (r - 1)) (y / 2) with h1 | h2
      · rw [max_eq_left h1, show 2 * (y / 2) = y by ring]
        exact min_eq_left (by linarith)
      · rw [max_eq_right h2, show y - (r - 1) + r - 1 = y by ring]
        exact min_eq_right (by linarith)
    · rw [if_neg hy]
      have hu0 : ¬ (0 ≤ min (y / 2) (y + (r - 1))) := by
        have : min (y / 2) (y + (r - 1)) < 0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        linarith
      rw [if_neg hu0]
      rcases le_total (y / 2) (y + (r - 1)) with h1 | h2
      · rw [min_eq_left h1, show 2 * (y / 2) = y by ring]
        exact max_eq_left (by linarith)
      · rw [min_eq_right h2, show y + (r - 1) - (r - 1) = y by ring]
        exact max_eq_right (by linarith)
  have hYSymPos1 : ∀ r : ℝ, 1 ≤ r → r ≤ 2 → ssbccpYSym r 1 = r := by
    intro r hr1 hr2
    rw [hYSymComb r 1 hr1, min_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  have hYSymNeg1 : ∀ r : ℝ, 1 ≤ r → r ≤ 2 → ssbccpYSym r (-1) = -r := by
    intro r hr1 hr2
    rw [hYSymComb r (-1) hr1, min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  have hEtaBds : ∀ r y : ℝ, 1 ≤ r → r ≤ 2 → |y| ≤ r → |ssbccpEtaSym r y| ≤ 1 := by
    intro r y hr1 hr2 hy
    rcases abs_le.mp hy with ⟨hy1, hy2⟩
    rw [abs_le]
    dsimp [ssbccpEtaSym]
    split_ifs with h0
    · exact ⟨le_trans (by linarith) (le_max_left _ _), max_le (by linarith) (by linarith)⟩
    · exact ⟨le_min (by linarith) (by linarith), le_trans (min_le_left _ _) (by linarith)⟩
  have hYSymBds : ∀ r u : ℝ, 1 ≤ r → r ≤ 2 → |u| ≤ 1 → |ssbccpYSym r u| ≤ r := by
    intro r u hr1 hr2 hu
    rcases abs_le.mp hu with ⟨hu1, hu2⟩
    rw [abs_le]
    dsimp [ssbccpYSym]
    split_ifs with h0
    · exact ⟨le_min (by linarith) (by linarith), le_trans (min_le_right _ _) (by linarith)⟩
    · exact ⟨le_trans (by linarith) (le_max_right _ _), max_le (by linarith) (by linarith)⟩
  have hYSymEqPos1 : ∀ r u : ℝ, 1 ≤ r → r ≤ 2 → (ssbccpYSym r u = r ↔ u = 1) := by
    intro r u hr1 hr2
    constructor
    · intro h
      have h' : ssbccpYSym r u = ssbccpYSym r 1 := h.trans (hYSymPos1 r hr1 hr2).symm
      have := congrArg (ssbccpEtaSym r) h'
      rwa [hEtaYSym r u hr1, hEtaYSym r 1 hr1] at this
    · intro hu; subst hu; exact hYSymPos1 r hr1 hr2
  have hEtaEqPos1 : ∀ r y : ℝ, 1 ≤ r → r ≤ 2 → (ssbccpEtaSym r y = 1 ↔ y = r) := by
    intro r y hr1 hr2
    constructor
    · intro h
      have := congrArg (ssbccpYSym r) h
      rwa [hYSymEta r y hr1, hYSymPos1 r hr1 hr2] at this
    · intro hy; subst y
      have := congrArg (ssbccpEtaSym r) (hYSymPos1 r hr1 hr2)
      rw [hEtaYSym r 1 hr1] at this
      exact this.symm

  
  have hMaxAbsCases : ∀ u₀ u₁ : ℝ,
      let r := max (|u₀|) (|u₁|)
      u₀ = r ∨ u₁ = r ∨ -u₀ = r ∨ -u₁ = r := by
    intro u₀ u₁
    dsimp only
    rcases le_total (|u₁|) (|u₀|) with h01 | h10
    · rw [max_eq_left h01]
      rcases le_total 0 u₀ with hp | hn
      · left; exact (abs_of_nonneg hp).symm
      · right; right; left; rw [abs_of_nonpos hn]
    · rw [max_eq_right h10]
      rcases le_total 0 u₁ with hp | hn
      · right; left; exact (abs_of_nonneg hp).symm
      · right; right; right; rw [abs_of_nonpos hn]

  have hSectorE : ∀ (r' u₀ u₁ : ℝ), 1 ≤ r' → r' ≤ 2 →
      1 ≤ max (|u₀|) (|u₁|) → max (|u₀|) (|u₁|) ≤ 2 →
      u₀ = max (|u₀|) (|u₁|) →
      ssbccpISym2D r' (ssbccpRhoSym2D u₀ u₁) =
        (r', ssbccpYSym r' (ssbccpEtaSym u₀ u₁)) := by
    intro r' u₀ u₁ _ _ _ _ hu₀
    have hRho : ssbccpRhoSym2D u₀ u₁ = (1, ssbccpEtaSym u₀ u₁) := by
      dsimp only [ssbccpRhoSym2D]
      rw [if_pos hu₀, ← hu₀]
    rw [hRho]
    simp [ssbccpISym2D]

  have hSectorN : ∀ (r' u₀ u₁ : ℝ), 1 ≤ r' → r' ≤ 2 →
      1 ≤ max (|u₀|) (|u₁|) → max (|u₀|) (|u₁|) ≤ 2 →
      u₁ = max (|u₀|) (|u₁|) →
      ssbccpISym2D r' (ssbccpRhoSym2D u₀ u₁) =
        (ssbccpYSym r' (ssbccpEtaSym u₁ u₀), r') := by
    intro r' u₀ u₁ hr'1 hr'2 hr1 hr2 hu₁
    dsimp only [ssbccpRhoSym2D]
    by_cases hE : u₀ = max (|u₀|) (|u₁|)
    · rw [if_pos hE]
      have hu₀1 : u₀ = u₁ := hE.trans hu₁.symm
      have hr_u₁1 : 1 ≤ u₁ := hu₁ ▸ hr1
      have hr_u₁2 : u₁ ≤ 2 := hu₁ ▸ hr2
      have hEta1 : ssbccpEtaSym u₁ u₁ = 1 := (hEtaEqPos1 u₁ u₁ hr_u₁1 hr_u₁2).mpr rfl
      rw [← hu₁, hu₀1, hEta1]
      simp [ssbccpISym2D, hYSymPos1 r' hr'1 hr'2]
    · rw [if_neg hE, if_pos hu₁, ← hu₁]
      have hr_u₁1 : 1 ≤ u₁ := hu₁ ▸ hr1
      have hr_u₁2 : u₁ ≤ 2 := hu₁ ▸ hr2
      have hNot1 : ssbccpEtaSym u₁ u₀ ≠ 1 := by
        intro hbad
        exact hE (((hEtaEqPos1 u₁ u₀ hr_u₁1 hr_u₁2).mp hbad).trans hu₁)
      dsimp only [ssbccpISym2D]
      rw [if_neg hNot1, if_pos rfl]

  have hSectorW : ∀ (r' u₀ u₁ : ℝ), 1 ≤ r' → r' ≤ 2 →
      1 ≤ max (|u₀|) (|u₁|) → max (|u₀|) (|u₁|) ≤ 2 →
      -u₀ = max (|u₀|) (|u₁|) →
      ssbccpISym2D r' (ssbccpRhoSym2D u₀ u₁) =
        (-r', ssbccpYSym r' (ssbccpEtaSym (-u₀) u₁)) := by
    intro r' u₀ u₁ hr'1 hr'2 hr1 hr2 hnu₀
    have hr_1 : 1 ≤ -u₀ := hnu₀ ▸ hr1
    have hr_2 : -u₀ ≤ 2 := hnu₀ ▸ hr2
    have hNotE : u₀ ≠ max (|u₀|) (|u₁|) := by linarith
    dsimp only [ssbccpRhoSym2D]
    rw [if_neg hNotE]
    by_cases hN : u₁ = max (|u₀|) (|u₁|)
    · rw [if_pos hN, ← hnu₀]
      have hu₁_eq : u₁ = -u₀ := hN.trans hnu₀.symm
      have hEtaNeg1 : ssbccpEtaSym (-u₀) u₀ = -1 := by
        have := congrArg (ssbccpEtaSym (-u₀)) (hYSymNeg1 (-u₀) hr_1 hr_2)
        rw [hEtaYSym (-u₀) (-1) hr_1] at this
        simpa using this.symm
      have hEtaPos1 : ssbccpEtaSym (-u₀) u₁ = 1 :=
        (hEtaEqPos1 (-u₀) u₁ hr_1 hr_2).mpr hu₁_eq
      rw [hEtaNeg1, hEtaPos1]
      dsimp only [ssbccpISym2D]
      rw [if_neg (by norm_num), if_pos rfl, hYSymNeg1 r' hr'1 hr'2, hYSymPos1 r' hr'1 hr'2]
    · rw [if_neg hN, if_pos hnu₀, ← hnu₀]
      have hNot1 : ssbccpEtaSym (-u₀) u₁ ≠ 1 := by
        intro hbad
        exact hN (((hEtaEqPos1 (-u₀) u₁ hr_1 hr_2).mp hbad).trans hnu₀)
      dsimp only [ssbccpISym2D]
      rw [if_neg (by norm_num), if_neg hNot1, if_pos rfl]

  have hSectorS : ∀ (r' u₀ u₁ : ℝ), 1 ≤ r' → r' ≤ 2 →
      1 ≤ max (|u₀|) (|u₁|) → max (|u₀|) (|u₁|) ≤ 2 →
      -u₁ = max (|u₀|) (|u₁|) →
      ssbccpISym2D r' (ssbccpRhoSym2D u₀ u₁) =
        (ssbccpYSym r' (ssbccpEtaSym (-u₁) u₀), -r') := by
    intro r' u₀ u₁ hr'1 hr'2 hr1 hr2 hnu₁
    have hr_1 : 1 ≤ -u₁ := hnu₁ ▸ hr1
    have hr_2 : -u₁ ≤ 2 := hnu₁ ▸ hr2
    have hNotN : u₁ ≠ max (|u₀|) (|u₁|) := by linarith
    dsimp only [ssbccpRhoSym2D]
    by_cases hE : u₀ = max (|u₀|) (|u₁|)
    · rw [if_pos hE, ← hnu₁]
      have hu₀_eq : u₀ = -u₁ := hE.trans hnu₁.symm
      have hEtaNeg1 : ssbccpEtaSym (-u₁) u₁ = -1 := by
        have := congrArg (ssbccpEtaSym (-u₁)) (hYSymNeg1 (-u₁) hr_1 hr_2)
        rw [hEtaYSym (-u₁) (-1) hr_1] at this
        simpa using this.symm
      have hEtaPos1 : ssbccpEtaSym (-u₁) u₀ = 1 :=
        (hEtaEqPos1 (-u₁) u₀ hr_1 hr_2).mpr hu₀_eq
      rw [hEtaNeg1, hEtaPos1]
      dsimp only [ssbccpISym2D]
      rw [if_pos rfl, hYSymNeg1 r' hr'1 hr'2, hYSymPos1 r' hr'1 hr'2]
    · rw [if_neg hE, if_neg hNotN]
      by_cases hW : -u₀ = max (|u₀|) (|u₁|)
      · rw [if_pos hW, ← hnu₁]
        have hu₀_eq : u₀ = u₁ := by linarith
        have hEtaNeg1 : ssbccpEtaSym (-u₁) u₁ = -1 := by
          have := congrArg (ssbccpEtaSym (-u₁)) (hYSymNeg1 (-u₁) hr_1 hr_2)
          rw [hEtaYSym (-u₁) (-1) hr_1] at this
          simpa using this.symm
        rw [hu₀_eq, hEtaNeg1]
        dsimp only [ssbccpISym2D]
        rw [if_neg (by norm_num), if_neg (by norm_num), if_pos rfl, hYSymNeg1 r' hr'1 hr'2]
      · rw [if_neg hW, ← hnu₁]
        have hNot1 : ssbccpEtaSym (-u₁) u₀ ≠ 1 := by
          intro hbad
          exact hE (((hEtaEqPos1 (-u₁) u₀ hr_1 hr_2).mp hbad).trans hnu₁)
        have hNotNeg1 : ssbccpEtaSym (-u₁) u₀ ≠ -1 := by
          intro hbad
          have := congrArg (ssbccpYSym (-u₁)) hbad
          rw [hYSymEta (-u₁) u₀ hr_1, hYSymNeg1 (-u₁) hr_1 hr_2] at this
          exact hW (by linarith)
        dsimp only [ssbccpISym2D]
        rw [if_neg hNot1, if_neg (by norm_num), if_neg hNotNeg1]

  
  have hISymRhoSelf : ∀ u₀ u₁ : ℝ,
      1 ≤ max (|u₀|) (|u₁|) → max (|u₀|) (|u₁|) ≤ 2 →
      ssbccpISym2D (max (|u₀|) (|u₁|)) (ssbccpRhoSym2D u₀ u₁) = (u₀, u₁) := by
    intro u₀ u₁ hr1 hr2
    rcases hMaxAbsCases u₀ u₁ with hE | hN | hW | hS
    · rw [hSectorE _ u₀ u₁ hr1 hr2 hr1 hr2 hE, ← hE, hYSymEta u₀ u₁ (hE ▸ hr1)]
    · rw [hSectorN _ u₀ u₁ hr1 hr2 hr1 hr2 hN, ← hN, hYSymEta u₁ u₀ (hN ▸ hr1)]
    · rw [hSectorW _ u₀ u₁ hr1 hr2 hr1 hr2 hW, ← hW, neg_neg, hYSymEta (-u₀) u₁ (hW ▸ hr1)]
    · rw [hSectorS _ u₀ u₁ hr1 hr2 hr1 hr2 hS, ← hS, neg_neg, hYSymEta (-u₁) u₀ (hS ▸ hr1)]

  have hISymRhoNorm : ∀ (r' u₀ u₁ : ℝ), 1 ≤ r' → r' ≤ 2 →
      1 ≤ max (|u₀|) (|u₁|) → max (|u₀|) (|u₁|) ≤ 2 →
      max (|(ssbccpISym2D r' (ssbccpRhoSym2D u₀ u₁)).1|)
        (|(ssbccpISym2D r' (ssbccpRhoSym2D u₀ u₁)).2|) = r' := by
    intro r' u₀ u₁ hr'1 hr'2 hr1 hr2
    have hr'0 : 0 ≤ r' := by linarith
    rcases hMaxAbsCases u₀ u₁ with hE | hN | hW | hS
    · rw [hSectorE r' u₀ u₁ hr'1 hr'2 hr1 hr2 hE]
      have hb : |ssbccpYSym r' (ssbccpEtaSym u₀ u₁)| ≤ r' :=
        hYSymBds r' _ hr'1 hr'2 (hEtaBds u₀ u₁ (hE ▸ hr1) (hE ▸ hr2) (hE ▸ le_max_right _ _))
      dsimp; rw [abs_of_nonneg hr'0]; exact max_eq_left hb
    · rw [hSectorN r' u₀ u₁ hr'1 hr'2 hr1 hr2 hN]
      have hb : |ssbccpYSym r' (ssbccpEtaSym u₁ u₀)| ≤ r' :=
        hYSymBds r' _ hr'1 hr'2 (hEtaBds u₁ u₀ (hN ▸ hr1) (hN ▸ hr2) (hN ▸ le_max_left _ _))
      dsimp; rw [abs_of_nonneg hr'0]; exact max_eq_right hb
    · rw [hSectorW r' u₀ u₁ hr'1 hr'2 hr1 hr2 hW]
      have hb : |ssbccpYSym r' (ssbccpEtaSym (-u₀) u₁)| ≤ r' :=
        hYSymBds r' _ hr'1 hr'2 (hEtaBds (-u₀) u₁ (hW ▸ hr1) (hW ▸ hr2) (hW ▸ le_max_right _ _))
      dsimp; rw [abs_neg, abs_of_nonneg hr'0]; exact max_eq_left hb
    · rw [hSectorS r' u₀ u₁ hr'1 hr'2 hr1 hr2 hS]
      have hb : |ssbccpYSym r' (ssbccpEtaSym (-u₁) u₀)| ≤ r' :=
        hYSymBds r' _ hr'1 hr'2 (hEtaBds (-u₁) u₀ (hS ▸ hr1) (hS ▸ hr2) (hS ▸ le_max_left _ _))
      dsimp; rw [abs_neg, abs_of_nonneg hr'0]; exact max_eq_right hb

  have hRhoISym : ∀ (r' u₀ u₁ : ℝ), 1 ≤ r' → r' ≤ 2 →
      1 ≤ max (|u₀|) (|u₁|) → max (|u₀|) (|u₁|) ≤ 2 →
      let w := ssbccpISym2D r' (ssbccpRhoSym2D u₀ u₁)
      ssbccpRhoSym2D w.1 w.2 = ssbccpRhoSym2D u₀ u₁ := by
    intro r' u₀ u₁ hr'1 hr'2 hr1 hr2
    dsimp only
    let w := ssbccpISym2D r' (ssbccpRhoSym2D u₀ u₁)
    have hw_norm : max (|w.1|) (|w.2|) = r' := hISymRhoNorm r' u₀ u₁ hr'1 hr'2 hr1 hr2
    rcases hMaxAbsCases u₀ u₁ with hE | hN | hW | hS
    · have hw : w = (r', ssbccpYSym r' (ssbccpEtaSym u₀ u₁)) :=
        hSectorE r' u₀ u₁ hr'1 hr'2 hr1 hr2 hE
      have h1 : ssbccpRhoSym2D w.1 w.2 = (1, ssbccpEtaSym u₀ u₁) := by
        dsimp only [ssbccpRhoSym2D]
        rw [hw_norm, hw]; dsimp
        rw [if_pos rfl, hEtaYSym r' _ hr'1]
      have h2 : ssbccpRhoSym2D u₀ u₁ = (1, ssbccpEtaSym u₀ u₁) := by
        dsimp only [ssbccpRhoSym2D]; rw [if_pos hE, ← hE]
      exact h1.trans h2.symm
    · by_cases hE : u₀ = max (|u₀|) (|u₁|)
      · have hw : w = (r', ssbccpYSym r' (ssbccpEtaSym u₀ u₁)) :=
          hSectorE r' u₀ u₁ hr'1 hr'2 hr1 hr2 hE
        have h1 : ssbccpRhoSym2D w.1 w.2 = (1, ssbccpEtaSym u₀ u₁) := by
          dsimp only [ssbccpRhoSym2D]
          rw [hw_norm, hw]; dsimp
          rw [if_pos rfl, hEtaYSym r' _ hr'1]
        have h2 : ssbccpRhoSym2D u₀ u₁ = (1, ssbccpEtaSym u₀ u₁) := by
          dsimp only [ssbccpRhoSym2D]; rw [if_pos hE, ← hE]
        exact h1.trans h2.symm
      · have hw : w = (ssbccpYSym r' (ssbccpEtaSym u₁ u₀), r') :=
          hSectorN r' u₀ u₁ hr'1 hr'2 hr1 hr2 hN
        have hNotE' : ssbccpYSym r' (ssbccpEtaSym u₁ u₀) ≠ r' := by
          intro hbad
          have hEta1 := (hYSymEqPos1 r' _ hr'1 hr'2).mp hbad
          exact hE (((hEtaEqPos1 u₁ u₀ (hN ▸ hr1) (hN ▸ hr2)).mp hEta1).trans hN)
        have h1 : ssbccpRhoSym2D w.1 w.2 = (ssbccpEtaSym u₁ u₀, 1) := by
          dsimp only [ssbccpRhoSym2D]
          rw [hw_norm, hw]; dsimp
          rw [if_neg hNotE', if_pos rfl, hEtaYSym r' _ hr'1]
        have h2 : ssbccpRhoSym2D u₀ u₁ = (ssbccpEtaSym u₁ u₀, 1) := by
          dsimp only [ssbccpRhoSym2D]; rw [if_neg hE, if_pos hN, ← hN]
        exact h1.trans h2.symm
    · have hNotE : u₀ ≠ max (|u₀|) (|u₁|) := by linarith
      by_cases hN : u₁ = max (|u₀|) (|u₁|)
      · have hw : w = (ssbccpYSym r' (ssbccpEtaSym u₁ u₀), r') :=
          hSectorN r' u₀ u₁ hr'1 hr'2 hr1 hr2 hN
        have hNotE' : ssbccpYSym r' (ssbccpEtaSym u₁ u₀) ≠ r' := by
          intro hbad
          have hEta1 := (hYSymEqPos1 r' _ hr'1 hr'2).mp hbad
          exact hNotE (((hEtaEqPos1 u₁ u₀ (hN ▸ hr1) (hN ▸ hr2)).mp hEta1).trans hN)
        have h1 : ssbccpRhoSym2D w.1 w.2 = (ssbccpEtaSym u₁ u₀, 1) := by
          dsimp only [ssbccpRhoSym2D]
          rw [hw_norm, hw]; dsimp
          rw [if_neg hNotE', if_pos rfl, hEtaYSym r' _ hr'1]
        have h2 : ssbccpRhoSym2D u₀ u₁ = (ssbccpEtaSym u₁ u₀, 1) := by
          dsimp only [ssbccpRhoSym2D]; rw [if_neg hNotE, if_pos hN, ← hN]
        exact h1.trans h2.symm
      · have hw : w = (-r', ssbccpYSym r' (ssbccpEtaSym (-u₀) u₁)) :=
          hSectorW r' u₀ u₁ hr'1 hr'2 hr1 hr2 hW
        have hNotN' : ssbccpYSym r' (ssbccpEtaSym (-u₀) u₁) ≠ r' := by
          intro hbad
          have hEta1 := (hYSymEqPos1 r' _ hr'1 hr'2).mp hbad
          exact hN (((hEtaEqPos1 (-u₀) u₁ (hW ▸ hr1) (hW ▸ hr2)).mp hEta1).trans hW)
        have h1 : ssbccpRhoSym2D w.1 w.2 = (-1, ssbccpEtaSym (-u₀) u₁) := by
          dsimp only [ssbccpRhoSym2D]
          rw [hw_norm, hw]; dsimp
          rw [if_neg (by linarith), if_neg hNotN', if_pos (by ring), hEtaYSym r' _ hr'1]
        have h2 : ssbccpRhoSym2D u₀ u₁ = (-1, ssbccpEtaSym (-u₀) u₁) := by
          dsimp only [ssbccpRhoSym2D]; rw [if_neg hNotE, if_neg hN, if_pos hW, ← hW]
        exact h1.trans h2.symm
    · have hNotN : u₁ ≠ max (|u₀|) (|u₁|) := by linarith
      by_cases hE : u₀ = max (|u₀|) (|u₁|)
      · have hw : w = (r', ssbccpYSym r' (ssbccpEtaSym u₀ u₁)) :=
          hSectorE r' u₀ u₁ hr'1 hr'2 hr1 hr2 hE
        have h1 : ssbccpRhoSym2D w.1 w.2 = (1, ssbccpEtaSym u₀ u₁) := by
          dsimp only [ssbccpRhoSym2D]
          rw [hw_norm, hw]; dsimp
          rw [if_pos rfl, hEtaYSym r' _ hr'1]
        have h2 : ssbccpRhoSym2D u₀ u₁ = (1, ssbccpEtaSym u₀ u₁) := by
          dsimp only [ssbccpRhoSym2D]; rw [if_pos hE, ← hE]
        exact h1.trans h2.symm
      · by_cases hW : -u₀ = max (|u₀|) (|u₁|)
        · have hw : w = (-r', ssbccpYSym r' (ssbccpEtaSym (-u₀) u₁)) :=
            hSectorW r' u₀ u₁ hr'1 hr'2 hr1 hr2 hW
          have hNotN' : ssbccpYSym r' (ssbccpEtaSym (-u₀) u₁) ≠ r' := by
            intro hbad
            have hEta1 := (hYSymEqPos1 r' _ hr'1 hr'2).mp hbad
            exact hNotN (((hEtaEqPos1 (-u₀) u₁ (hW ▸ hr1) (hW ▸ hr2)).mp hEta1).trans hW)
          have h1 : ssbccpRhoSym2D w.1 w.2 = (-1, ssbccpEtaSym (-u₀) u₁) := by
            dsimp only [ssbccpRhoSym2D]
            rw [hw_norm, hw]; dsimp
            rw [if_neg (by linarith), if_neg hNotN', if_pos (by ring), hEtaYSym r' _ hr'1]
          have h2 : ssbccpRhoSym2D u₀ u₁ = (-1, ssbccpEtaSym (-u₀) u₁) := by
            dsimp only [ssbccpRhoSym2D]; rw [if_neg hE, if_neg hNotN, if_pos hW, ← hW]
          exact h1.trans h2.symm
        · have hw : w = (ssbccpYSym r' (ssbccpEtaSym (-u₁) u₀), -r') :=
            hSectorS r' u₀ u₁ hr'1 hr'2 hr1 hr2 hS
          have hNotE' : ssbccpYSym r' (ssbccpEtaSym (-u₁) u₀) ≠ r' := by
            intro hbad
            have hEta1 := (hYSymEqPos1 r' _ hr'1 hr'2).mp hbad
            exact hE (((hEtaEqPos1 (-u₁) u₀ (hS ▸ hr1) (hS ▸ hr2)).mp hEta1).trans hS)
          have hNotW' : -(ssbccpYSym r' (ssbccpEtaSym (-u₁) u₀)) ≠ r' := by
            intro hbad
            have hYNeg : ssbccpYSym r' (ssbccpEtaSym (-u₁) u₀) = -r' := by linarith
            have hEtaNeg1 : ssbccpEtaSym (-u₁) u₀ = -1 := by
              have h' : ssbccpYSym r' (ssbccpEtaSym (-u₁) u₀) = ssbccpYSym r' (-1) :=
                hYNeg.trans (hYSymNeg1 r' hr'1 hr'2).symm
              have := congrArg (ssbccpEtaSym r') h'
              rwa [hEtaYSym r' _ hr'1, hEtaYSym r' (-1) hr'1] at this
            have hu₀_neg : u₀ = -(-u₁) := by
              have := congrArg (ssbccpYSym (-u₁)) hEtaNeg1
              rwa [hYSymEta (-u₁) u₀ (hS ▸ hr1), hYSymNeg1 (-u₁) (hS ▸ hr1) (hS ▸ hr2)] at this
            exact hW (by linarith)
          have h1 : ssbccpRhoSym2D w.1 w.2 = (ssbccpEtaSym (-u₁) u₀, -1) := by
            dsimp only [ssbccpRhoSym2D]
            rw [hw_norm, hw]; dsimp
            rw [if_neg hNotE', if_neg (by linarith), if_neg hNotW', hEtaYSym r' _ hr'1]
          have h2 : ssbccpRhoSym2D u₀ u₁ = (ssbccpEtaSym (-u₁) u₀, -1) := by
            dsimp only [ssbccpRhoSym2D]; rw [if_neg hE, if_neg hNotN, if_neg hW, ← hS]
          exact h1.trans h2.symm

  
  have hContShell : ContinuousOn
      (fun p : ℝ × ℝ × ℝ => ssbccpISym2D p.1 (ssbccpRhoSym2D p.2.1 p.2.2))
      {p : ℝ × ℝ × ℝ | 1 ≤ p.1 ∧ p.1 ≤ 2 ∧
        1 ≤ max (|p.2.1|) (|p.2.2|) ∧ max (|p.2.1|) (|p.2.2|) ≤ 2} := by
    let D : Set (ℝ × ℝ × ℝ) := {p | 1 ≤ p.1 ∧ p.1 ≤ 2 ∧
      1 ≤ max (|p.2.1|) (|p.2.2|) ∧ max (|p.2.1|) (|p.2.2|) ≤ 2}
    let c₀ : Continuous (fun p : ℝ × ℝ × ℝ => p.1) := continuous_fst
    let c₁ : Continuous (fun p : ℝ × ℝ × ℝ => p.2.1) := continuous_fst.comp continuous_snd
    let c₂ : Continuous (fun p : ℝ × ℝ × ℝ => p.2.2) := continuous_snd.comp continuous_snd
    let cMax : Continuous (fun p : ℝ × ℝ × ℝ => max (|p.2.1|) (|p.2.2|)) := c₁.abs.max c₂.abs
    have hClD : IsClosed D :=
      (isClosed_le continuous_const c₀).inter
        ((isClosed_le c₀ continuous_const).inter
          ((isClosed_le continuous_const cMax).inter (isClosed_le cMax continuous_const)))
    let S_E : Set (ℝ × ℝ × ℝ) := D ∩ {p | p.2.1 = max (|p.2.1|) (|p.2.2|)}
    let S_N : Set (ℝ × ℝ × ℝ) := D ∩ {p | p.2.2 = max (|p.2.1|) (|p.2.2|)}
    let S_W : Set (ℝ × ℝ × ℝ) := D ∩ {p | -p.2.1 = max (|p.2.1|) (|p.2.2|)}
    let S_S : Set (ℝ × ℝ × ℝ) := D ∩ {p | -p.2.2 = max (|p.2.1|) (|p.2.2|)}
    have hClE : IsClosed S_E := hClD.inter (isClosed_eq c₁ cMax)
    have hClN : IsClosed S_N := hClD.inter (isClosed_eq c₂ cMax)
    have hClW : IsClosed S_W := hClD.inter (isClosed_eq c₁.neg cMax)
    have hClS : IsClosed S_S := hClD.inter (isClosed_eq c₂.neg cMax)
    have hContComb : ∀ {f_r' f_r f_y : (ℝ × ℝ × ℝ) → ℝ},
        Continuous f_r' → Continuous f_r → Continuous f_y →
        Continuous (fun p =>
          let e := min (max (f_y p / 2) (f_y p - f_r p + 1)) (f_y p + f_r p - 1)
          max (min (2 * e) (e + f_r' p - 1)) (e - f_r' p + 1)) := by
      intro f_r' f_r f_y hr' hr hy
      have he : Continuous (fun p => min (max (f_y p / 2) (f_y p - f_r p + 1)) (f_y p + f_r p - 1)) :=
        (((hy.div_const 2).max ((hy.sub hr).add continuous_const)).min
          ((hy.add hr).sub continuous_const))
      exact (((continuous_const.mul he).min ((he.add hr').sub continuous_const)).max
        ((he.sub hr').add continuous_const))
    have hContE : ContinuousOn
        (fun p : ℝ × ℝ × ℝ => ssbccpISym2D p.1 (ssbccpRhoSym2D p.2.1 p.2.2)) S_E := by
      refine (c₀.prodMk (hContComb c₀ c₁ c₂)).continuousOn.congr fun p hp => ?_
      rw [hSectorE p.1 p.2.1 p.2.2 hp.1.1 hp.1.2.1 hp.1.2.2.1 hp.1.2.2.2 hp.2,
        hYSymComb p.1 _ hp.1.1, hEtaComb p.2.1 p.2.2 (hp.2 ▸ hp.1.2.2.1)]
    have hContN : ContinuousOn
        (fun p : ℝ × ℝ × ℝ => ssbccpISym2D p.1 (ssbccpRhoSym2D p.2.1 p.2.2)) S_N := by
      refine ((hContComb c₀ c₂ c₁).prodMk c₀).continuousOn.congr fun p hp => ?_
      rw [hSectorN p.1 p.2.1 p.2.2 hp.1.1 hp.1.2.1 hp.1.2.2.1 hp.1.2.2.2 hp.2,
        hYSymComb p.1 _ hp.1.1, hEtaComb p.2.2 p.2.1 (hp.2 ▸ hp.1.2.2.1)]
    have hContW : ContinuousOn
        (fun p : ℝ × ℝ × ℝ => ssbccpISym2D p.1 (ssbccpRhoSym2D p.2.1 p.2.2)) S_W := by
      refine (c₀.neg.prodMk (hContComb c₀ c₁.neg c₂)).continuousOn.congr fun p hp => ?_
      rw [hSectorW p.1 p.2.1 p.2.2 hp.1.1 hp.1.2.1 hp.1.2.2.1 hp.1.2.2.2 hp.2,
        hYSymComb p.1 _ hp.1.1, hEtaComb (-p.2.1) p.2.2 (hp.2 ▸ hp.1.2.2.1)]
      rfl
    have hContS : ContinuousOn
        (fun p : ℝ × ℝ × ℝ => ssbccpISym2D p.1 (ssbccpRhoSym2D p.2.1 p.2.2)) S_S := by
      refine ((hContComb c₀ c₂.neg c₁).prodMk c₀.neg).continuousOn.congr fun p hp => ?_
      rw [hSectorS p.1 p.2.1 p.2.2 hp.1.1 hp.1.2.1 hp.1.2.2.1 hp.1.2.2.2 hp.2,
        hYSymComb p.1 _ hp.1.1, hEtaComb (-p.2.2) p.2.1 (hp.2 ▸ hp.1.2.2.1)]
      rfl
    have hDEq : D = (S_E ∪ S_N) ∪ (S_W ∪ S_S) := by
      ext p
      constructor
      · intro hp
        rcases hMaxAbsCases p.2.1 p.2.2 with h1 | h2 | h3 | h4
        · exact Or.inl (Or.inl ⟨hp, h1⟩)
        · exact Or.inl (Or.inr ⟨hp, h2⟩)
        · exact Or.inr (Or.inl ⟨hp, h3⟩)
        · exact Or.inr (Or.inr ⟨hp, h4⟩)
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | (⟨hp, _⟩ | ⟨hp, _⟩)) <;> exact hp
    change ContinuousOn _ D
    rw [hDEq]
    exact (hContE.union_of_isClosed hContN hClE hClN).union_of_isClosed
      (hContW.union_of_isClosed hContS hClW hClS)
      (hClE.union hClN) (hClW.union hClS)

  
  
  
  have hChiWall : ∀ x : R3, max (|x 0|) (|x 1|) = 3 / 2 → 1 / 2 ≤ x 2 → x 2 ≤ 1 →
      ssbccpUcaChiPlus x = ssbccpISym2D (x 2 + 1) (ssbccpRhoSym2D (x 0) (x 1)) := by
    intro x hr hz1 hz2
    dsimp only [ssbccpUcaChiPlus]
    split_ifs with hLid
    · rw [hLid.1, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, ← hr,
        hISymRhoSelf (x 0) (x 1) (by linarith) (by linarith)]
    · rfl

  have hClause4 : ContinuousOn ssbccpUcaChiPlus ssbccpCupPlusSet := by
    let W : Set R3 := {x : R3 | max (|x 0|) (|x 1|) = 3 / 2 ∧ 1 / 2 ≤ x 2 ∧ x 2 ≤ 1}
    have hClLid : IsClosed ssbcLidPos :=
      (isClosed_le ((hContCoord 0).abs.max (hContCoord 1).abs) continuous_const).inter
        (isClosed_eq (hContCoord 2) continuous_const)
    have hClWall : IsClosed W :=
      (isClosed_eq ((hContCoord 0).abs.max (hContCoord 1).abs) continuous_const).inter
        ((isClosed_le continuous_const (hContCoord 2)).inter
          (isClosed_le (hContCoord 2) continuous_const))
    have hContLid : ContinuousOn ssbccpUcaChiPlus ssbcLidPos := by
      refine ((hContCoord 0).prodMk (hContCoord 1)).continuousOn.congr fun x hx => ?_
      dsimp only [ssbccpUcaChiPlus]
      rw [if_pos ⟨hx.2, hx.1⟩]
    have hContWall : ContinuousOn ssbccpUcaChiPlus W := by
      have hArg : Continuous (fun x : R3 => (x 2 + 1, x 0, x 1)) :=
        ((hContCoord 2).add continuous_const).prodMk ((hContCoord 0).prodMk (hContCoord 1))
      have hMapsW : Set.MapsTo (fun x : R3 => (x 2 + 1, x 0, x 1)) W
          {p : ℝ × ℝ × ℝ | 1 ≤ p.1 ∧ p.1 ≤ 2 ∧
            1 ≤ max (|p.2.1|) (|p.2.2|) ∧ max (|p.2.1|) (|p.2.2|) ≤ 2} := by
        intro x hx
        dsimp
        exact ⟨by linarith [hx.2.1], by linarith [hx.2.2],
          by linarith [hx.1], by linarith [hx.1]⟩
      exact (hContShell.comp hArg.continuousOn hMapsW).congr fun x hx =>
        hChiWall x hx.1 hx.2.1 hx.2.2
    exact hContLid.union_of_isClosed hContWall hClLid hClWall

  have hClause5 : ContinuousOn ssbccpUcaChiPlusInv {u : ℝ × ℝ | max (|u.1|) (|u.2|) ≤ 2} := by
    let U_in : Set (ℝ × ℝ) := {u | max (|u.1|) (|u.2|) ≤ 3 / 2}
    let U_out : Set (ℝ × ℝ) := {u | 3 / 2 ≤ max (|u.1|) (|u.2|) ∧ max (|u.1|) (|u.2|) ≤ 2}
    let cMaxU : Continuous (fun u : ℝ × ℝ => max (|u.1|) (|u.2|)) :=
      continuous_fst.abs.max continuous_snd.abs
    have hClIn : IsClosed U_in := isClosed_le cMaxU continuous_const
    have hClOut : IsClosed U_out :=
      (isClosed_le continuous_const cMaxU).inter (isClosed_le cMaxU continuous_const)
    have hContIn : ContinuousOn ssbccpUcaChiPlusInv U_in := by
      have hModIn : Continuous (fun u : ℝ × ℝ => BraidClosure.mkR3 u.1 u.2 (1 / 2)) :=
        hContMkR3 (continuous_fst : Continuous fun u : ℝ × ℝ => u.1)
          (continuous_snd : Continuous fun u : ℝ × ℝ => u.2) continuous_const
      refine hModIn.continuousOn.congr fun u hu => ?_
      have hu' : max (|u.1|) (|u.2|) ≤ 3 / 2 := hu
      dsimp only [ssbccpUcaChiPlusInv]
      rw [if_pos hu']
    have hContOut : ContinuousOn ssbccpUcaChiPlusInv U_out := by
      have hArg : Continuous (fun u : ℝ × ℝ => ((3 / 2 : ℝ), u.1, u.2)) :=
        continuous_const.prodMk (continuous_fst.prodMk continuous_snd)
      have hMapsO : Set.MapsTo (fun u : ℝ × ℝ => ((3 / 2 : ℝ), u.1, u.2)) U_out
          {p : ℝ × ℝ × ℝ | 1 ≤ p.1 ∧ p.1 ≤ 2 ∧
            1 ≤ max (|p.2.1|) (|p.2.2|) ∧ max (|p.2.1|) (|p.2.2|) ≤ 2} := by
        intro u hu
        dsimp
        exact ⟨by norm_num, by norm_num, by linarith [hu.1], hu.2⟩
      have hXY : ContinuousOn (fun u : ℝ × ℝ => ssbccpISym2D (3 / 2) (ssbccpRhoSym2D u.1 u.2)) U_out :=
        hContShell.comp hArg.continuousOn hMapsO
      have hModel : ContinuousOn (fun u : ℝ × ℝ =>
          let xy := ssbccpISym2D (3 / 2) (ssbccpRhoSym2D u.1 u.2)
          BraidClosure.mkR3 xy.1 xy.2 (max (|u.1|) (|u.2|) - 1)) U_out :=
        hContOnMkR3 ((continuous_fst : Continuous fun q : ℝ × ℝ => q.1).comp_continuousOn hXY)
          ((continuous_snd : Continuous fun q : ℝ × ℝ => q.2).comp_continuousOn hXY)
          (cMaxU.sub continuous_const).continuousOn
      refine hModel.congr fun u hu => ?_
      dsimp only [ssbccpUcaChiPlusInv]
      split_ifs with hle
      · have hru : max (|u.1|) (|u.2|) = 3 / 2 := le_antisymm hle hu.1
        rw [hru, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← hru,
          hISymRhoSelf u.1 u.2 (by linarith) (by linarith)]
      · rfl
    have hDomEq : {u : ℝ × ℝ | max (|u.1|) (|u.2|) ≤ 2} = U_in ∪ U_out := by
      ext u; simp only [Set.mem_setOf_eq, Set.mem_union, U_in, U_out]
      constructor
      · intro h; rcases le_total (max (|u.1|) (|u.2|)) (3 / 2) with h1 | h2
        · exact Or.inl h1
        · exact Or.inr ⟨h2, h⟩
      · rintro (h1 | ⟨_, h2⟩)
        · linarith
        · exact h2
    rw [hDomEq]
    exact hContIn.union_of_isClosed hContOut hClIn hClOut

  have hClause6 : Set.MapsTo ssbccpUcaChiPlus ssbccpCupPlusSet
      {u : ℝ × ℝ | max (|u.1|) (|u.2|) ≤ 2} := by
    rintro x (hxLid | hxWall)
    · rcases hxLid with ⟨hxL1, hxL2⟩
      dsimp only [ssbccpUcaChiPlus]
      rw [if_pos ⟨hxL2, hxL1⟩]
      show max (|x 0|) (|x 1|) ≤ 2
      linarith
    · show max (|(ssbccpUcaChiPlus x).1|) (|(ssbccpUcaChiPlus x).2|) ≤ 2
      rw [hChiWall x hxWall.1 hxWall.2.1 hxWall.2.2,
        hISymRhoNorm (x 2 + 1) (x 0) (x 1) (by linarith [hxWall.2.1]) (by linarith [hxWall.2.2])
          (by linarith [hxWall.1]) (by linarith [hxWall.1])]
      linarith [hxWall.2.2]

  have hClause7 : Set.MapsTo ssbccpUcaChiPlusInv
      {u : ℝ × ℝ | max (|u.1|) (|u.2|) ≤ 2} ssbccpCupPlusSet := by
    intro u hu
    have hu' : max (|u.1|) (|u.2|) ≤ 2 := hu
    dsimp only [ssbccpUcaChiPlusInv]
    split_ifs with hle
    · left
      show max _ _ ≤ 3 / 2 ∧ _ = 1 / 2
      rw [hMkR3_0, hMkR3_1, hMkR3_2]
      exact ⟨hle, rfl⟩
    · right
      show max _ _ = 3 / 2 ∧ 1 / 2 ≤ _ ∧ _ ≤ 1
      rw [hMkR3_0, hMkR3_1, hMkR3_2,
        hISymRhoNorm (3 / 2) u.1 u.2 (by norm_num) (by norm_num) (by linarith) hu']
      exact ⟨rfl, by linarith, by linarith⟩

  have hClause8 : ∀ x ∈ ssbccpCupPlusSet, ssbccpUcaChiPlusInv (ssbccpUcaChiPlus x) = x := by
    rintro x (hxLid | hxWall)
    · have hChi : ssbccpUcaChiPlus x = (x 0, x 1) := by
        dsimp only [ssbccpUcaChiPlus]; rw [if_pos ⟨hxLid.2, hxLid.1⟩]
      rw [hChi]
      dsimp only [ssbccpUcaChiPlusInv]
      rw [if_pos hxLid.1, ← hxLid.2, hMkR3_ext]
    · rw [hChiWall x hxWall.1 hxWall.2.1 hxWall.2.2]
      let u := ssbccpISym2D (x 2 + 1) (ssbccpRhoSym2D (x 0) (x 1))
      have hu_norm : max (|u.1|) (|u.2|) = x 2 + 1 :=
        hISymRhoNorm (x 2 + 1) (x 0) (x 1) (by linarith [hxWall.2.1]) (by linarith [hxWall.2.2])
          (by linarith [hxWall.1]) (by linarith [hxWall.1])
      change ssbccpUcaChiPlusInv u = x
      dsimp only [ssbccpUcaChiPlusInv]
      split_ifs with hle
      · have hz : x 2 = 1 / 2 := by linarith [hxWall.2.1]
        have hu_eq : u = (x 0, x 1) := by
          dsimp [u]
          rw [hz, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, ← hxWall.1]
          exact hISymRhoSelf (x 0) (x 1) (by linarith [hxWall.1]) (by linarith [hxWall.1])
        rw [hu_eq, ← hz, hMkR3_ext]
      · have hRho_u : ssbccpRhoSym2D u.1 u.2 = ssbccpRhoSym2D (x 0) (x 1) :=
          hRhoISym (x 2 + 1) (x 0) (x 1) (by linarith [hxWall.2.1]) (by linarith [hxWall.2.2])
            (by linarith [hxWall.1]) (by linarith [hxWall.1])
        have hxy : ssbccpISym2D (3 / 2) (ssbccpRhoSym2D u.1 u.2) = (x 0, x 1) := by
          rw [hRho_u, ← hxWall.1]
          exact hISymRhoSelf (x 0) (x 1) (by linarith [hxWall.1]) (by linarith [hxWall.1])
        rw [hxy, hu_norm, show x 2 + 1 - 1 = x 2 by ring, hMkR3_ext]

  have hClause9 : ∀ u : ℝ × ℝ, max (|u.1|) (|u.2|) ≤ 2 →
      ssbccpUcaChiPlus (ssbccpUcaChiPlusInv u) = u := by
    intro u hu
    dsimp only [ssbccpUcaChiPlusInv]
    split_ifs with hle
    · dsimp only [ssbccpUcaChiPlus]
      rw [hMkR3_0, hMkR3_1, hMkR3_2, if_pos ⟨rfl, hle⟩]
    · let xy := ssbccpISym2D (3 / 2) (ssbccpRhoSym2D u.1 u.2)
      let x := BraidClosure.mkR3 xy.1 xy.2 (max (|u.1|) (|u.2|) - 1)
      have hx_norm : max (|x 0|) (|x 1|) = 3 / 2 := by
        dsimp [x]; rw [hMkR3_0, hMkR3_1]
        exact hISymRhoNorm (3 / 2) u.1 u.2 (by norm_num) (by norm_num) (by linarith) hu
      have hx_z1 : 1 / 2 ≤ x 2 := by dsimp [x]; rw [hMkR3_2]; linarith
      have hx_z2 : x 2 ≤ 1 := by dsimp [x]; rw [hMkR3_2]; linarith
      change ssbccpUcaChiPlus x = u
      rw [hChiWall x hx_norm hx_z1 hx_z2]
      dsimp [x]
      rw [hMkR3_0, hMkR3_1, hMkR3_2, show max (|u.1|) (|u.2|) - 1 + 1 = max (|u.1|) (|u.2|) by ring]
      have hRho : ssbccpRhoSym2D xy.1 xy.2 = ssbccpRhoSym2D u.1 u.2 :=
        hRhoISym (3 / 2) u.1 u.2 (by norm_num) (by norm_num) (by linarith) hu
      rw [hRho]
      exact hISymRhoSelf u.1 u.2 (by linarith) hu

  have hClause10 : ∀ x ∈ ssbccpCupPlusSet, x 2 ≤ 13 / 16 →
      max (|(ssbccpUcaChiPlus x).1|) (|(ssbccpUcaChiPlus x).2|) ≤ 29 / 16 := by
    rintro x (hxLid | hxWall) hzx
    · dsimp only [ssbccpUcaChiPlus]
      rw [if_pos ⟨hxLid.2, hxLid.1⟩]; linarith [hxLid.1]
    · rw [hChiWall x hxWall.1 hxWall.2.1 hxWall.2.2,
        hISymRhoNorm (x 2 + 1) (x 0) (x 1) (by linarith [hxWall.2.1]) (by linarith [hxWall.2.2])
          (by linarith [hxWall.1]) (by linarith [hxWall.1])]
      linarith

  have hClause11 : ssbccpCupPlusSet =
      {x : R3 | ∃ F ∈ ssbccpUcaCupPlusFaceCells, x ∈ polyCellSet F} := by
    ext x
    simp only [ssbccpCupPlusSet, ssbcLidPos, ssbccpUcaCupPlusFaceCells, polyCellSet,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      forall_eq_or_imp, forall_eq, Set.mem_union, Set.mem_setOf_eq, hInnerMk,
      max_le_iff, abs_le]
    constructor
    · rintro (⟨⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩⟩, hxz⟩ | ⟨hMaxEq, hz1, hz2⟩)
      · left
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · have hMaxLe : max (|x 0|) (|x 1|) ≤ 3 / 2 := le_of_eq hMaxEq
        rcases abs_le.mp (le_trans (le_max_left _ _) hMaxLe) with ⟨hx0a, hx0b⟩
        rcases abs_le.mp (le_trans (le_max_right _ _) hMaxLe) with ⟨hx1a, hx1b⟩
        rcases hMaxAbsCases (x 0) (x 1) with hE | hN | hW | hS
        · right; left
          exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
        · right; right; right; left
          exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
        · right; right; left
          exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
        · right; right; right; right
          exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · rintro (⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩ |
        ⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩)
      · left; exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, by linarith⟩
      · right
        have hx0 : x 0 = 3 / 2 := by linarith
        have hx0_abs : |x 0| = 3 / 2 := by rw [hx0]; norm_num
        have hx1_abs : |x 1| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact ⟨by rw [hx0_abs]; exact max_eq_left hx1_abs, by linarith, by linarith⟩
      · right
        have hx0 : x 0 = -(3 / 2) := by linarith
        have hx0_abs : |x 0| = 3 / 2 := by rw [hx0]; norm_num
        have hx1_abs : |x 1| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact ⟨by rw [hx0_abs]; exact max_eq_left hx1_abs, by linarith, by linarith⟩
      · right
        have hx1 : x 1 = 3 / 2 := by linarith
        have hx1_abs : |x 1| = 3 / 2 := by rw [hx1]; norm_num
        have hx0_abs : |x 0| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact ⟨by rw [hx1_abs]; exact max_eq_right hx0_abs, by linarith, by linarith⟩
      · right
        have hx1 : x 1 = -(3 / 2) := by linarith
        have hx1_abs : |x 1| = 3 / 2 := by rw [hx1]; norm_num
        have hx0_abs : |x 0| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact ⟨by rw [hx1_abs]; exact max_eq_right hx0_abs, by linarith, by linarith⟩

  
  
  
  have hRLidComb : ∀ r tp : ℝ, 1 ≤ r →
      ssbccpRLid r tp = min (max (r - tp / 8) ((r + 1) / 2)) (2 * r - 1) := by
    intro r tp hr
    dsimp [ssbccpRLid]
    split_ifs with htp
    · symm; apply min_eq_left
      exact max_le (by linarith) (by linarith)
    · rw [max_eq_left (by linarith)]
  have hRLidBds : ∀ r tp : ℝ, 1 ≤ r → r ≤ 3 / 2 → -1 ≤ tp → tp ≤ 1 →
      1 ≤ ssbccpRLid r tp ∧ ssbccpRLid r tp ≤ 2 := by
    intro r tp hr1 hr2 htp1 htp2
    rw [hRLidComb r tp hr1]
    exact ⟨le_min (le_trans (by linarith) (le_max_right _ _)) (by linarith),
      le_trans (min_le_right _ _) (by linarith)⟩
  have hRLidAt1 : ∀ tp : ℝ, ssbccpRLid 1 tp = 1 := by
    intro tp
    rw [hRLidComb 1 tp le_rfl]
    exact le_antisymm (le_trans (min_le_right _ _) (by norm_num))
      (le_min (le_trans (by norm_num) (le_max_right _ _)) (by norm_num))
  have hRLidAt32 : ∀ tp : ℝ, -1 ≤ tp → tp ≤ 1 → ssbccpRLid (3 / 2) tp = 3 / 2 - tp / 8 := by
    intro tp htp1 htp2
    rw [hRLidComb (3 / 2) tp (by norm_num), max_eq_left (by linarith), min_eq_left (by linarith)]

  have hZWallComb : ∀ z tp : ℝ,
      ssbccpZWall34 z tp =
        max (min (min z (3 / 4) + tp / 8) ((min z (3 / 4) + 3 / 4) / 2))
          (2 * min z (3 / 4) - 3 / 4) + max 0 (z - 3 / 4) := by
    intro z tp
    dsimp [ssbccpZWall34]
    split_ifs with hz htp
    · rw [show min z (3 / 4) = 3 / 4 from min_eq_right hz,
        show max (0 : ℝ) (z - 3 / 4) = z - 3 / 4 from max_eq_right (by linarith),
        show ((3 / 4 : ℝ) + 3 / 4) / 2 = 3 / 4 by norm_num,
        show 2 * (3 / 4 : ℝ) - 3 / 4 = 3 / 4 by norm_num,
        max_eq_right (min_le_right _ _)]
      ring
    · have hzle : z ≤ 3 / 4 := le_of_not_ge hz
      rw [show min z (3 / 4) = z from min_eq_left hzle,
        show max (0 : ℝ) (z - 3 / 4) = 0 from max_eq_left (by linarith), add_zero]
      symm; apply max_eq_left
      exact le_min (by linarith) (by linarith)
    · have hzle : z ≤ 3 / 4 := le_of_not_ge hz
      rw [show min z (3 / 4) = z from min_eq_left hzle,
        show max (0 : ℝ) (z - 3 / 4) = 0 from max_eq_left (by linarith), add_zero,
        show min (z + tp / 8) ((z + 3 / 4) / 2) = z + tp / 8 from min_eq_left (by linarith)]
  have hZWallBds : ∀ z tp : ℝ, 1 / 2 ≤ z → z ≤ 1 → -1 ≤ tp → tp ≤ 1 →
      1 / 4 ≤ ssbccpZWall34 z tp ∧ ssbccpZWall34 z tp ≤ 1 := by
    intro z tp hz1 hz2 htp1 htp2
    dsimp [ssbccpZWall34]
    split_ifs with hz htp
    · exact ⟨by linarith, hz2⟩
    · exact ⟨le_min (by linarith) (by linarith), le_trans (min_le_right _ _) (by linarith)⟩
    · exact ⟨le_trans (by linarith) (le_max_right _ _), max_le (by linarith) (by linarith)⟩
  have hZWallAt12 : ∀ tp : ℝ, -1 ≤ tp → tp ≤ 1 → ssbccpZWall34 (1 / 2) tp = 1 / 2 + tp / 8 := by
    intro tp htp1 htp2
    rw [hZWallComb (1 / 2) tp,
      show min (1 / 2 : ℝ) (3 / 4) = 1 / 2 from min_eq_left (by norm_num),
      show max (0 : ℝ) (1 / 2 - 3 / 4) = 0 from max_eq_left (by norm_num), add_zero,
      show min (1 / 2 + tp / 8) ((1 / 2 + 3 / 4) / 2) = 1 / 2 + tp / 8 from min_eq_left (by linarith),
      max_eq_left (by linarith)]

  have hClause12 : ∀ x ∈ ssbccpCupPlusSet, ∀ τ ∈ Set.Icc (-2 : ℝ) 2,
      ssbccpCupPlusFwd x τ ∈ ssbcPlugBox := by
    intro x hx τ hτ
    rcases hτ with ⟨hτ1, hτ2⟩
    have htp1 : -1 ≤ τ / 2 := by linarith
    have htp2 : τ / 2 ≤ 1 := by linarith
    dsimp only [ssbccpCupPlusFwd]
    split_ifs with hLid hCore
    · show max _ _ ≤ 2 ∧ |_| ≤ 1
      rw [hMkR3_0, hMkR3_1, hMkR3_2]
      exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · show max _ _ ≤ 2 ∧ |_| ≤ 1
      rw [hMkR3_0, hMkR3_1, hMkR3_2]
      have hr1 : 1 ≤ max (|x 0|) (|x 1|) := by linarith
      obtain ⟨hrL1, hrL2⟩ := hRLidBds (max (|x 0|) (|x 1|)) (τ / 2) hr1 hLid.2 htp1 htp2
      rw [hISymRhoNorm _ (x 0) (x 1) hrL1 hrL2 hr1 (by linarith [hLid.2])]
      exact ⟨hrL2, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · rcases hx with hxL | hxW
      · exfalso; exact hLid ⟨hxL.2, hxL.1⟩
      · show max _ _ ≤ 2 ∧ |_| ≤ 1
        rw [hMkR3_0, hMkR3_1, hMkR3_2]
        rw [hISymRhoNorm (3 / 2 - (τ / 2) / 8) (x 0) (x 1) (by linarith) (by linarith)
          (by linarith [hxW.1]) (by linarith [hxW.1])]
        obtain ⟨hzB1, hzB2⟩ := hZWallBds (x 2) (τ / 2) hxW.2.1 hxW.2.2 htp1 htp2
        exact ⟨by linarith, abs_le.mpr ⟨by linarith, hzB2⟩⟩

  
  let linPA3 : ℝ → ℝ → ℝ → ℝ → PSSPAExpr 3 := fun c₀ c₁ c₂ d =>
    .add (.add (.add (.smul c₀ (.var 0)) (.smul c₁ (.var 1))) (.smul c₂ (.var 2))) (.const d)
  have hEvLinPA3 : ∀ (c₀ c₁ c₂ d : ℝ) (x : R3),
      pssEvalPAExpr (linPA3 c₀ c₁ c₂ d) (fun i => x i) =
        c₀ * x 0 + c₁ * x 1 + c₂ * x 2 + d := fun c₀ c₁ c₂ d x => rfl
  let subPA3 : PSSPAExpr 3 → PSSPAExpr 3 → PSSPAExpr 3 :=
    fun e₁ e₂ => .add e₁ (.smul (-1) e₂)
  let etaPA3 : PSSPAExpr 3 → PSSPAExpr 3 → PSSPAExpr 3 := fun er ey =>
    .min (.max (.smul (1 / 2) ey) (.add (subPA3 ey er) (.const 1)))
      (.add (.add ey er) (.const (-1)))
  have hEvEtaPA3 : ∀ (er ey : PSSPAExpr 3) (x : R3),
      1 ≤ pssEvalPAExpr er (fun i => x i) →
      pssEvalPAExpr (etaPA3 er ey) (fun i => x i) =
        ssbccpEtaSym (pssEvalPAExpr er (fun i => x i)) (pssEvalPAExpr ey (fun i => x i)) := by
    intro er ey x hr
    rw [hEtaComb _ _ hr]
    dsimp [etaPA3, subPA3, pssEvalPAExpr]
    congr 2 <;> ring
  let ySymPA3 : PSSPAExpr 3 → PSSPAExpr 3 → PSSPAExpr 3 := fun er eu =>
    .max (.min (.smul 2 eu) (.add (.add eu er) (.const (-1))))
      (.add (subPA3 eu er) (.const 1))
  have hEvYSymPA3 : ∀ (er eu : PSSPAExpr 3) (x : R3),
      1 ≤ pssEvalPAExpr er (fun i => x i) →
      pssEvalPAExpr (ySymPA3 er eu) (fun i => x i) =
        ssbccpYSym (pssEvalPAExpr er (fun i => x i)) (pssEvalPAExpr eu (fun i => x i)) := by
    intro er eu x hr
    rw [hYSymComb _ _ hr]
    dsimp [ySymPA3, subPA3, pssEvalPAExpr]
    congr 2 <;> ring
  let rLidPA3 : PSSPAExpr 3 → PSSPAExpr 3 → PSSPAExpr 3 := fun er etp =>
    .min (.max (.add er (.smul (-(1 / 8)) etp)) (.smul (1 / 2) (.add er (.const 1))))
      (.add (.smul 2 er) (.const (-1)))
  have hEvRLidPA3 : ∀ (er etp : PSSPAExpr 3) (x : R3),
      1 ≤ pssEvalPAExpr er (fun i => x i) →
      pssEvalPAExpr (rLidPA3 er etp) (fun i => x i) =
        ssbccpRLid (pssEvalPAExpr er (fun i => x i)) (pssEvalPAExpr etp (fun i => x i)) := by
    intro er etp x hr
    rw [hRLidComb _ _ hr]
    dsimp [rLidPA3, pssEvalPAExpr]
    congr 2 <;> ring
  let zWallPA3 : PSSPAExpr 3 → PSSPAExpr 3 → PSSPAExpr 3 := fun ez etp =>
    let zc := PSSPAExpr.min ez (.const (3 / 4))
    .add (.max (.min (.add zc (.smul (1 / 8) etp)) (.smul (1 / 2) (.add zc (.const (3 / 4)))))
      (.add (.smul 2 zc) (.const (-(3 / 4)))))
      (.max (.const 0) (.add ez (.const (-(3 / 4)))))
  have hEvZWallPA3 : ∀ (ez etp : PSSPAExpr 3) (x : R3),
      pssEvalPAExpr (zWallPA3 ez etp) (fun i => x i) =
        ssbccpZWall34 (pssEvalPAExpr ez (fun i => x i)) (pssEvalPAExpr etp (fun i => x i)) := by
    intro ez etp x
    rw [hZWallComb]
    dsimp [zWallPA3, pssEvalPAExpr]
    congr 3 <;> ring

  
  have hFwdLidGe : ∀ (u : R3) (τ : ℝ),
      u 2 = 1 / 2 → 1 ≤ max (|u 0|) (|u 1|) → max (|u 0|) (|u 1|) ≤ 3 / 2 →
      -2 ≤ τ → τ ≤ 2 →
      let xy := ssbccpISym2D (ssbccpRLid (max (|u 0|) (|u 1|)) (τ / 2))
        (ssbccpRhoSym2D (u 0) (u 1))
      ssbccpCupPlusFwd u τ = BraidClosure.mkR3 xy.1 xy.2 (1 / 2 + (τ / 2) / 8) := by
    intro u τ hz hr1 hr2 hτ1 hτ2
    dsimp only [ssbccpCupPlusFwd]
    rw [if_pos ⟨hz, hr2⟩]
    split_ifs with hCore
    · have hrEq1 : max (|u 0|) (|u 1|) = 1 := le_antisymm hCore hr1
      rw [hrEq1, hRLidAt1 (τ / 2), ← hrEq1, hISymRhoSelf (u 0) (u 1) hr1 (by linarith)]
    · rfl
  have hFwdWall : ∀ (u : R3) (τ : ℝ),
      max (|u 0|) (|u 1|) = 3 / 2 → 1 / 2 ≤ u 2 → u 2 ≤ 1 → -2 ≤ τ → τ ≤ 2 →
      let xy := ssbccpISym2D (3 / 2 - (τ / 2) / 8) (ssbccpRhoSym2D (u 0) (u 1))
      ssbccpCupPlusFwd u τ = BraidClosure.mkR3 xy.1 xy.2 (ssbccpZWall34 (u 2) (τ / 2)) := by
    intro u τ hr hz1 hz2 hτ1 hτ2
    dsimp only [ssbccpCupPlusFwd]
    split_ifs with hLid hCore
    · exfalso; linarith
    · rw [hLid.1, hr, hRLidAt32 (τ / 2) (by linarith) (by linarith),
        hZWallAt12 (τ / 2) (by linarith) (by linarith)]
    · rfl

  have hClause13 : ∀ F ∈ ssbccpUcaCupPlusFaceCells,
      ∀ x₀ ∈ polyCellSet F, ∀ x₁ ∈ polyCellSet F, ∀ x₂ ∈ polyCellSet F,
      IsPiecewiseAffineMapOn (pecsStdTriPrism3 (-2) 2)
        (fun x => ssbccpCupPlusFwd ((1 - x 0 - x 1) • x₀ + x 0 • x₁ + x 1 • x₂) (x 2)) := by
    let H_prism : PolyCell3 :=
      [(BraidClosure.mkR3 (-1) 0 0, 0), (BraidClosure.mkR3 0 (-1) 0, 0),
       (BraidClosure.mkR3 1 1 0, 1),
       (BraidClosure.mkR3 0 0 (-1), 2), (BraidClosure.mkR3 0 0 1, 2)]
    have hPrismEq : pecsStdTriPrism3 (-2) 2 = polyCellSet H_prism := by
      ext x
      simp only [pecsStdTriPrism3, H_prism, polyCellSet, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, Set.mem_setOf_eq, hInnerMk]
      constructor
      · rintro ⟨h0, h1, h2, h3, h4⟩
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨h0, h1, h2, h3, h4⟩
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hPrismInt : (interior (polyCellSet H_prism)).Nonempty := by
      let U : Set R3 :=
        {x : R3 | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1 ∧ (-2 : ℝ) < x 2 ∧ x 2 < 2}
      have hOpenU : IsOpen U :=
        (isOpen_lt continuous_const (hContCoord 0)).inter
          ((isOpen_lt continuous_const (hContCoord 1)).inter
            ((isOpen_lt ((hContCoord 0).add (hContCoord 1)) continuous_const).inter
              ((isOpen_lt continuous_const (hContCoord 2)).inter
                (isOpen_lt (hContCoord 2) continuous_const))))
      have hSubU : U ⊆ polyCellSet H_prism := by
        intro x hx; rw [← hPrismEq]
        exact ⟨le_of_lt hx.1, le_of_lt hx.2.1, le_of_lt hx.2.2.1,
          le_of_lt hx.2.2.2.1, le_of_lt hx.2.2.2.2⟩
      refine ⟨BraidClosure.mkR3 (1 / 4) (1 / 4) 0, mem_interior.mpr ⟨U, hSubU, hOpenU, ?_⟩⟩
      dsimp [U]; rw [hMkR3_0, hMkR3_1, hMkR3_2]; norm_num
    rw [hPrismEq]
    intro F hF x₀ hx₀ x₁ hx₁ x₂ hx₂
    let xt : R3 → R3 := fun x => (1 - x 0 - x 1) • x₀ + x 0 • x₁ + x 1 • x₂
    have hXtInF : ∀ x ∈ polyCellSet H_prism, xt x ∈ polyCellSet F := by
      intro x hx p hp
      rw [← hPrismEq] at hx
      have hw0 : 0 ≤ 1 - x 0 - x 1 := by linarith [hx.2.2.1]
      have hw1 : 0 ≤ x 0 := hx.1
      have hw2 : 0 ≤ x 1 := hx.2.1
      dsimp only [xt]
      rw [inner_add_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right]
      calc (1 - x 0 - x 1) * inner ℝ p.1 x₀ + x 0 * inner ℝ p.1 x₁ + x 1 * inner ℝ p.1 x₂
          ≤ (1 - x 0 - x 1) * p.2 + x 0 * p.2 + x 1 * p.2 :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hx₀ p hp) hw0)
              (mul_le_mul_of_nonneg_left (hx₁ p hp) hw1))
              (mul_le_mul_of_nonneg_left (hx₂ p hp) hw2)
        _ = p.2 := by ring
    let eU0 : PSSPAExpr 3 := linPA3 (x₁ 0 - x₀ 0) (x₂ 0 - x₀ 0) 0 (x₀ 0)
    let eU1 : PSSPAExpr 3 := linPA3 (x₁ 1 - x₀ 1) (x₂ 1 - x₀ 1) 0 (x₀ 1)
    let eU2 : PSSPAExpr 3 := linPA3 (x₁ 2 - x₀ 2) (x₂ 2 - x₀ 2) 0 (x₀ 2)
    let eTp : PSSPAExpr 3 := .smul (1 / 2) (.var 2)
    have hEvU : ∀ (x : R3),
        pssEvalPAExpr eU0 (fun i => x i) = (xt x) 0 ∧
        pssEvalPAExpr eU1 (fun i => x i) = (xt x) 1 ∧
        pssEvalPAExpr eU2 (fun i => x i) = (xt x) 2 := by
      intro x
      rw [hEvLinPA3, hEvLinPA3, hEvLinPA3]
      dsimp only [xt]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact ⟨by ring, by ring, by ring⟩
    have hEvTp : ∀ x : R3, pssEvalPAExpr eTp (fun i => x i) = x 2 / 2 := fun x => by
      dsimp [eTp, pssEvalPAExpr]; ring
    have hCoordAff : ∀ (i : Fin 3) (x : R3), coordAff i x = x i := fun _ _ => rfl
    have hNegAff : ∀ (A : R3 →ᵃ[ℝ] ℝ) (x : R3), (-A) x = -(A x) := fun _ _ => rfl
    have hAddAff : ∀ (A B : R3 →ᵃ[ℝ] ℝ) (x : R3), (A + B) x = A x + B x := fun _ _ _ => rfl
    have hSmulAff : ∀ (c : ℝ) (A : R3 →ᵃ[ℝ] ℝ) (x : R3), (c • A) x = c * A x := fun _ _ _ => rfl
    have hConstAff : ∀ (c : ℝ) (x : R3), AffineMap.const ℝ R3 c x = c := fun _ _ => rfl
    let affU0 : R3 →ᵃ[ℝ] ℝ :=
      (x₁ 0 - x₀ 0) • coordAff 0 + (x₂ 0 - x₀ 0) • coordAff 1 + AffineMap.const ℝ R3 (x₀ 0)
    let affU1 : R3 →ᵃ[ℝ] ℝ :=
      (x₁ 1 - x₀ 1) • coordAff 0 + (x₂ 1 - x₀ 1) • coordAff 1 + AffineMap.const ℝ R3 (x₀ 1)
    have hAffU0 : ∀ x : R3, affU0 x = (xt x) 0 := fun x => by
      dsimp only [affU0, xt]
      simp only [hAddAff, hSmulAff, hCoordAff, hConstAff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hAffU1 : ∀ x : R3, affU1 x = (xt x) 1 := fun x => by
      dsimp only [affU1, xt]
      simp only [hAddAff, hSmulAff, hCoordAff, hConstAff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    let cAff1 : R3 →ᵃ[ℝ] ℝ := AffineMap.const ℝ R3 1
    let cAffNeg1 : R3 →ᵃ[ℝ] ℝ := AffineMap.const ℝ R3 (-1)
    simp only [ssbccpUcaCupPlusFaceCells, List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl | rfl | rfl
    · 
      let eZ : PSSPAExpr 3 := linPA3 0 0 (1 / 16) (1 / 2)
      let H_core : PolyCell3 :=
        [lePlane affU0 cAff1, lePlane cAffNeg1 affU0, lePlane affU1 cAff1, lePlane cAffNeg1 affU1]
      let H_E : PolyCell3 :=
        [lePlane cAff1 affU0, lePlane affU1 affU0, lePlane (-affU1) affU0]
      let H_N : PolyCell3 :=
        [lePlane cAff1 affU1, lePlane affU0 affU1, lePlane (-affU0) affU1]
      let H_W : PolyCell3 :=
        [lePlane cAff1 (-affU0), lePlane affU1 (-affU0), lePlane (-affU1) (-affU0)]
      let H_S : PolyCell3 :=
        [lePlane cAff1 (-affU1), lePlane affU0 (-affU1), lePlane (-affU0) (-affU1)]
      let rE := rLidPA3 eU0 eTp
      let rN := rLidPA3 eU1 eTp
      let rW := rLidPA3 (.smul (-1) eU0) eTp
      let rS := rLidPA3 (.smul (-1) eU1) eTp
      let bs0 : List (PolyCell3 × PSSPAExpr 3 × PSSPAExpr 3 × PSSPAExpr 3) :=
        [ (H_core, eU0, eU1, eZ),
          (H_E, rE, ySymPA3 rE (etaPA3 eU0 eU1), eZ),
          (H_N, ySymPA3 rN (etaPA3 eU1 eU0), rN, eZ),
          (H_W, .smul (-1) rW, ySymPA3 rW (etaPA3 (.smul (-1) eU0) eU1), eZ),
          (H_S, ySymPA3 rS (etaPA3 (.smul (-1) eU1) eU0), .smul (-1) rS, eZ) ]
      refine hPA3Branch H_prism _ bs0 hPrismInt ?_ ?_
      · intro x _
        have hMem3 : ∀ (A₁ B₁ A₂ B₂ A₃ B₃ : R3 →ᵃ[ℝ] ℝ),
            A₁ x ≤ B₁ x → A₂ x ≤ B₂ x → A₃ x ≤ B₃ x →
            x ∈ polyCellSet [lePlane A₁ B₁, lePlane A₂ B₂, lePlane A₃ B₃] := by
          intro A₁ B₁ A₂ B₂ A₃ B₃ h1 h2 h3
          change x ∈ polyCellSet ([lePlane A₁ B₁] ++ ([lePlane A₂ B₂] ++ [lePlane A₃ B₃]))
          rw [hPolyAppend, hPolyAppend, Set.mem_inter_iff, Set.mem_inter_iff,
            hLePlane, hLePlane, hLePlane]
          exact ⟨h1, h2, h3⟩
        rcases le_total (max (|(xt x) 0|) (|(xt x) 1|)) 1 with hle1 | hge1
        · refine ⟨(H_core, eU0, eU1, eZ), by simp [bs0], ?_⟩
          rcases abs_le.mp (le_trans (le_max_left _ _) hle1) with ⟨h0a, h0b⟩
          rcases abs_le.mp (le_trans (le_max_right _ _) hle1) with ⟨h1a, h1b⟩
          change x ∈ polyCellSet ([lePlane affU0 cAff1] ++ ([lePlane cAffNeg1 affU0] ++
            ([lePlane affU1 cAff1] ++ [lePlane cAffNeg1 affU1])))
          rw [hPolyAppend, hPolyAppend, hPolyAppend, Set.mem_inter_iff, Set.mem_inter_iff,
            Set.mem_inter_iff, hLePlane, hLePlane, hLePlane, hLePlane]
          simp only [hAffU0, hAffU1, cAff1, cAffNeg1, hConstAff]
          exact ⟨h0b, h0a, h1b, h1a⟩
        · rcases hMaxAbsCases ((xt x) 0) ((xt x) 1) with hSc | hSc | hSc | hSc
          · refine ⟨(H_E, rE, ySymPA3 rE (etaPA3 eU0 eU1), eZ), by simp [bs0], hMem3 _ _ _ _ _ _ ?_ ?_ ?_⟩ <;>
              (simp only [hNegAff, hAffU0, hAffU1, cAff1, hConstAff];
               linarith [le_max_right (|(xt x) 0|) (|(xt x) 1|), le_abs_self ((xt x) 1), neg_le_abs ((xt x) 1)])
          · refine ⟨(H_N, ySymPA3 rN (etaPA3 eU1 eU0), rN, eZ), by simp [bs0], hMem3 _ _ _ _ _ _ ?_ ?_ ?_⟩ <;>
              (simp only [hNegAff, hAffU0, hAffU1, cAff1, hConstAff];
               linarith [le_max_left (|(xt x) 0|) (|(xt x) 1|), le_abs_self ((xt x) 0), neg_le_abs ((xt x) 0)])
          · refine ⟨(H_W, .smul (-1) rW, ySymPA3 rW (etaPA3 (.smul (-1) eU0) eU1), eZ), by simp [bs0],
              hMem3 _ _ _ _ _ _ ?_ ?_ ?_⟩ <;>
              (simp only [hNegAff, hAffU0, hAffU1, cAff1, hConstAff];
               linarith [le_max_right (|(xt x) 0|) (|(xt x) 1|), le_abs_self ((xt x) 1), neg_le_abs ((xt x) 1)])
          · refine ⟨(H_S, ySymPA3 rS (etaPA3 (.smul (-1) eU1) eU0), .smul (-1) rS, eZ), by simp [bs0],
              hMem3 _ _ _ _ _ _ ?_ ?_ ?_⟩ <;>
              (simp only [hNegAff, hAffU0, hAffU1, cAff1, hConstAff];
               linarith [le_max_left (|(xt x) 0|) (|(xt x) 1|), le_abs_self ((xt x) 0), neg_le_abs ((xt x) 0)])
      · intro b hb x ⟨hxP, hxB⟩
        have hxF := hXtInF x hxP
        simp only [polyCellSet, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Set.mem_setOf_eq, hInnerMk] at hxF
        have hxtZ : (xt x) 2 = 1 / 2 := by linarith [hxF.2.2.2.2.1, hxF.2.2.2.2.2]
        have hxtR : max (|(xt x) 0|) (|(xt x) 1|) ≤ 3 / 2 :=
          max_le (abs_le.mpr ⟨by linarith [hxF.2.1], by linarith [hxF.1]⟩)
            (abs_le.mpr ⟨by linarith [hxF.2.2.2.1], by linarith [hxF.2.2.1]⟩)
        rw [← hPrismEq] at hxP
        obtain ⟨hEv0, hEv1, _⟩ := hEvU x
        have hEvZ : pssEvalPAExpr eZ (fun i => x i) = 1 / 2 + (x 2 / 2) / 8 := by
          rw [hEvLinPA3]; ring
        have hUnpack3 : ∀ {A₁ B₁ A₂ B₂ A₃ B₃ : R3 →ᵃ[ℝ] ℝ},
            x ∈ polyCellSet [lePlane A₁ B₁, lePlane A₂ B₂, lePlane A₃ B₃] →
            A₁ x ≤ B₁ x ∧ A₂ x ≤ B₂ x ∧ A₃ x ≤ B₃ x := by
          intro A₁ B₁ A₂ B₂ A₃ B₃ hm
          change x ∈ polyCellSet ([lePlane A₁ B₁] ++ ([lePlane A₂ B₂] ++ [lePlane A₃ B₃])) at hm
          rw [hPolyAppend, hPolyAppend, Set.mem_inter_iff, Set.mem_inter_iff,
            hLePlane, hLePlane, hLePlane] at hm
          exact hm
        simp only [bs0, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl
        · change x ∈ polyCellSet ([lePlane affU0 cAff1] ++ ([lePlane cAffNeg1 affU0] ++
            ([lePlane affU1 cAff1] ++ [lePlane cAffNeg1 affU1]))) at hxB
          rw [hPolyAppend, hPolyAppend, hPolyAppend, Set.mem_inter_iff, Set.mem_inter_iff,
            Set.mem_inter_iff, hLePlane, hLePlane, hLePlane, hLePlane] at hxB
          simp only [hAffU0, hAffU1, cAff1, cAffNeg1, hConstAff] at hxB
          have hr1 : max (|(xt x) 0|) (|(xt x) 1|) ≤ 1 :=
            max_le (abs_le.mpr ⟨hxB.2.1, hxB.1⟩) (abs_le.mpr ⟨hxB.2.2.2, hxB.2.2.1⟩)
          dsimp only [ssbccpCupPlusFwd]
          rw [if_pos ⟨hxtZ, hxtR⟩, if_pos hr1, hEv0, hEv1, hEvZ]
        · obtain ⟨h1, h2, h3⟩ := hUnpack3 hxB
          simp only [hNegAff, hAffU0, hAffU1, cAff1, hConstAff] at h1 h2 h3
          have huMax : (xt x) 0 = max (|(xt x) 0|) (|(xt x) 1|) := by
            rw [abs_of_nonneg (by linarith : 0 ≤ (xt x) 0)]
            exact (max_eq_left (abs_le.mpr ⟨by linarith, h2⟩)).symm
          have hr1 : 1 ≤ max (|(xt x) 0|) (|(xt x) 1|) := huMax ▸ h1
          obtain ⟨hrL1, hrL2⟩ := hRLidBds _ (x 2 / 2) hr1 hxtR (by linarith [hxP.2.2.2.1]) (by linarith [hxP.2.2.2.2])
          have hEvRE : pssEvalPAExpr rE (fun i => x i) = ssbccpRLid ((xt x) 0) (x 2 / 2) := by
            dsimp [rE]; rw [hEvRLidPA3 _ _ x (by rw [hEv0]; exact h1), hEv0, hEvTp]
          rw [hFwdLidGe (xt x) (x 2) hxtZ hr1 hxtR hxP.2.2.2.1 hxP.2.2.2.2]
          dsimp only
          rw [hSectorE _ ((xt x) 0) ((xt x) 1) hrL1 hrL2 hr1 (by linarith) huMax, ← huMax,
            hEvYSymPA3 _ _ x (by rw [hEvRE, huMax]; exact hrL1), hEvRE,
            hEvEtaPA3 _ _ x (by rw [hEv0]; exact h1), hEv0, hEv1, hEvZ]
        · obtain ⟨h1, h2, h3⟩ := hUnpack3 hxB
          simp only [hNegAff, hAffU0, hAffU1, cAff1, hConstAff] at h1 h2 h3
          have huMax : (xt x) 1 = max (|(xt x) 0|) (|(xt x) 1|) := by
            rw [abs_of_nonneg (by linarith : 0 ≤ (xt x) 1)]
            exact (max_eq_right (abs_le.mpr ⟨by linarith, h2⟩)).symm
          have hr1 : 1 ≤ max (|(xt x) 0|) (|(xt x) 1|) := huMax ▸ h1
          obtain ⟨hrL1, hrL2⟩ := hRLidBds _ (x 2 / 2) hr1 hxtR (by linarith [hxP.2.2.2.1]) (by linarith [hxP.2.2.2.2])
          have hEvRN : pssEvalPAExpr rN (fun i => x i) = ssbccpRLid ((xt x) 1) (x 2 / 2) := by
            dsimp [rN]; rw [hEvRLidPA3 _ _ x (by rw [hEv1]; exact h1), hEv1, hEvTp]
          rw [hFwdLidGe (xt x) (x 2) hxtZ hr1 hxtR hxP.2.2.2.1 hxP.2.2.2.2]
          dsimp only
          rw [hSectorN _ ((xt x) 0) ((xt x) 1) hrL1 hrL2 hr1 (by linarith) huMax, ← huMax,
            hEvYSymPA3 _ _ x (by rw [hEvRN, huMax]; exact hrL1), hEvRN,
            hEvEtaPA3 _ _ x (by rw [hEv1]; exact h1), hEv0, hEv1, hEvZ]
        · obtain ⟨h1, h2, h3⟩ := hUnpack3 hxB
          simp only [hNegAff, hAffU0, hAffU1, cAff1, hConstAff] at h1 h2 h3
          have huMax : -(xt x) 0 = max (|(xt x) 0|) (|(xt x) 1|) := by
            rw [abs_of_nonpos (by linarith : (xt x) 0 ≤ 0)]
            exact (max_eq_left (abs_le.mpr ⟨by linarith, h2⟩)).symm
          have hr1 : 1 ≤ max (|(xt x) 0|) (|(xt x) 1|) := huMax ▸ h1
          obtain ⟨hrL1, hrL2⟩ := hRLidBds _ (x 2 / 2) hr1 hxtR (by linarith [hxP.2.2.2.1]) (by linarith [hxP.2.2.2.2])
          have hEvNeg0 : pssEvalPAExpr (.smul (-1) eU0) (fun i => x i) = -(xt x) 0 := by
            dsimp [pssEvalPAExpr]; rw [hEv0]; ring
          have hEvRW : pssEvalPAExpr rW (fun i => x i) = ssbccpRLid (-(xt x) 0) (x 2 / 2) := by
            dsimp [rW]; rw [hEvRLidPA3 _ _ x (by rw [hEvNeg0]; exact h1), hEvNeg0, hEvTp]
          rw [hFwdLidGe (xt x) (x 2) hxtZ hr1 hxtR hxP.2.2.2.1 hxP.2.2.2.2]
          dsimp only
          rw [hSectorW _ ((xt x) 0) ((xt x) 1) hrL1 hrL2 hr1 (by linarith) huMax, ← huMax,
            hEvYSymPA3 _ _ x (by rw [hEvRW, huMax]; exact hrL1),
            show pssEvalPAExpr (.smul (-1) rW) (fun i => x i) = -pssEvalPAExpr rW (fun i => x i) by
              dsimp [pssEvalPAExpr]; ring,
            hEvRW, hEvEtaPA3 _ _ x (by rw [hEvNeg0]; exact h1), hEvNeg0, hEv1, hEvZ]
        · obtain ⟨h1, h2, h3⟩ := hUnpack3 hxB
          simp only [hNegAff, hAffU0, hAffU1, cAff1, hConstAff] at h1 h2 h3
          have huMax : -(xt x) 1 = max (|(xt x) 0|) (|(xt x) 1|) := by
            rw [abs_of_nonpos (by linarith : (xt x) 1 ≤ 0)]
            exact (max_eq_right (abs_le.mpr ⟨by linarith, h2⟩)).symm
          have hr1 : 1 ≤ max (|(xt x) 0|) (|(xt x) 1|) := huMax ▸ h1
          obtain ⟨hrL1, hrL2⟩ := hRLidBds _ (x 2 / 2) hr1 hxtR (by linarith [hxP.2.2.2.1]) (by linarith [hxP.2.2.2.2])
          have hEvNeg1 : pssEvalPAExpr (.smul (-1) eU1) (fun i => x i) = -(xt x) 1 := by
            dsimp [pssEvalPAExpr]; rw [hEv1]; ring
          have hEvRS : pssEvalPAExpr rS (fun i => x i) = ssbccpRLid (-(xt x) 1) (x 2 / 2) := by
            dsimp [rS]; rw [hEvRLidPA3 _ _ x (by rw [hEvNeg1]; exact h1), hEvNeg1, hEvTp]
          rw [hFwdLidGe (xt x) (x 2) hxtZ hr1 hxtR hxP.2.2.2.1 hxP.2.2.2.2]
          dsimp only
          rw [hSectorS _ ((xt x) 0) ((xt x) 1) hrL1 hrL2 hr1 (by linarith) huMax, ← huMax,
            hEvYSymPA3 _ _ x (by rw [hEvRS, huMax]; exact hrL1),
            show pssEvalPAExpr (.smul (-1) rS) (fun i => x i) = -pssEvalPAExpr rS (fun i => x i) by
              dsimp [pssEvalPAExpr]; ring,
            hEvRS, hEvEtaPA3 _ _ x (by rw [hEvNeg1]; exact h1), hEvNeg1, hEv0, hEvZ]
    · 
      let rW := linPA3 0 0 (-(1 / 16)) (3 / 2)
      let b1 : PolyCell3 × PSSPAExpr 3 × PSSPAExpr 3 × PSSPAExpr 3 :=
        ([], rW, ySymPA3 rW (etaPA3 (.const (3 / 2)) eU1), zWallPA3 eU2 eTp)
      let bs1 : List (PolyCell3 × PSSPAExpr 3 × PSSPAExpr 3 × PSSPAExpr 3) := [b1]
      refine hPA3Branch H_prism _ bs1 hPrismInt
        (fun x _ => ⟨b1, by simp [bs1], by simp [b1, polyCellSet]⟩) ?_
      intro b hb x ⟨hxP, _⟩
      simp only [bs1, List.mem_singleton] at hb; subst hb
      have hxF := hXtInF x hxP
      simp only [polyCellSet, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Set.mem_setOf_eq, hInnerMk] at hxF
      have hu0 : (xt x) 0 = 3 / 2 := by linarith [hxF.1, hxF.2.1]
      have hMax : max (|(xt x) 0|) (|(xt x) 1|) = 3 / 2 := by
        rw [hu0, show |(3 / 2 : ℝ)| = 3 / 2 by norm_num]
        exact max_eq_left (abs_le.mpr ⟨by linarith [hxF.2.2.2.1], by linarith [hxF.2.2.1]⟩)
      rw [← hPrismEq] at hxP
      obtain ⟨_, hEv1, hEv2⟩ := hEvU x
      have hEvRW : pssEvalPAExpr rW (fun i => x i) = 3 / 2 - (x 2 / 2) / 8 := by
        rw [hEvLinPA3]; ring
      rw [hFwdWall (xt x) (x 2) hMax (by linarith [hxF.2.2.2.2.2]) (by linarith [hxF.2.2.2.2.1])
        hxP.2.2.2.1 hxP.2.2.2.2]
      dsimp only [b1]
      rw [hSectorE _ ((xt x) 0) ((xt x) 1) (by linarith [hxP.2.2.2.2]) (by linarith [hxP.2.2.2.1])
        (by linarith [hMax]) (by linarith [hMax]) (hu0.trans hMax.symm), hu0,
        hEvYSymPA3 _ _ x (by rw [hEvRW]; linarith [hxP.2.2.2.2]), hEvRW,
        hEvEtaPA3 _ _ x (by dsimp [pssEvalPAExpr]; norm_num), hEvZWallPA3, hEv1, hEv2, hEvTp]
      rfl
    · 
      let rW := linPA3 0 0 (-(1 / 16)) (3 / 2)
      let b2 : PolyCell3 × PSSPAExpr 3 × PSSPAExpr 3 × PSSPAExpr 3 :=
        ([], .smul (-1) rW, ySymPA3 rW (etaPA3 (.const (3 / 2)) eU1), zWallPA3 eU2 eTp)
      let bs2 : List (PolyCell3 × PSSPAExpr 3 × PSSPAExpr 3 × PSSPAExpr 3) := [b2]
      refine hPA3Branch H_prism _ bs2 hPrismInt
        (fun x _ => ⟨b2, by simp [bs2], by simp [b2, polyCellSet]⟩) ?_
      intro b hb x ⟨hxP, _⟩
      simp only [bs2, List.mem_singleton] at hb; subst hb
      have hxF := hXtInF x hxP
      simp only [polyCellSet, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Set.mem_setOf_eq, hInnerMk] at hxF
      have hu0 : (xt x) 0 = -(3 / 2) := by linarith [hxF.1, hxF.2.1]
      have hMax : max (|(xt x) 0|) (|(xt x) 1|) = 3 / 2 := by
        rw [hu0, show |(-(3 / 2 : ℝ))| = 3 / 2 by norm_num]
        exact max_eq_left (abs_le.mpr ⟨by linarith [hxF.2.2.2.1], by linarith [hxF.2.2.1]⟩)
      rw [← hPrismEq] at hxP
      obtain ⟨_, hEv1, hEv2⟩ := hEvU x
      have hEvRW : pssEvalPAExpr rW (fun i => x i) = 3 / 2 - (x 2 / 2) / 8 := by
        rw [hEvLinPA3]; ring
      rw [hFwdWall (xt x) (x 2) hMax (by linarith [hxF.2.2.2.2.2]) (by linarith [hxF.2.2.2.2.1])
        hxP.2.2.2.1 hxP.2.2.2.2]
      dsimp only [b2]
      rw [hSectorW _ ((xt x) 0) ((xt x) 1) (by linarith [hxP.2.2.2.2]) (by linarith [hxP.2.2.2.1])
        (by linarith [hMax]) (by linarith [hMax]) (by linarith [hu0, hMax]),
        show -((xt x) 0) = 3 / 2 by linarith,
        hEvYSymPA3 _ _ x (by rw [hEvRW]; linarith [hxP.2.2.2.2]),
        show pssEvalPAExpr (.smul (-1) rW) (fun i => x i) = -pssEvalPAExpr rW (fun i => x i) by
          dsimp [pssEvalPAExpr]; ring,
        hEvRW, hEvEtaPA3 _ _ x (by dsimp [pssEvalPAExpr]; norm_num), hEvZWallPA3, hEv1, hEv2, hEvTp]
      rfl
    · 
      let rW := linPA3 0 0 (-(1 / 16)) (3 / 2)
      let b3 : PolyCell3 × PSSPAExpr 3 × PSSPAExpr 3 × PSSPAExpr 3 :=
        ([], ySymPA3 rW (etaPA3 (.const (3 / 2)) eU0), rW, zWallPA3 eU2 eTp)
      let bs3 : List (PolyCell3 × PSSPAExpr 3 × PSSPAExpr 3 × PSSPAExpr 3) := [b3]
      refine hPA3Branch H_prism _ bs3 hPrismInt
        (fun x _ => ⟨b3, by simp [bs3], by simp [b3, polyCellSet]⟩) ?_
      intro b hb x ⟨hxP, _⟩
      simp only [bs3, List.mem_singleton] at hb; subst hb
      have hxF := hXtInF x hxP
      simp only [polyCellSet, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Set.mem_setOf_eq, hInnerMk] at hxF
      have hu1 : (xt x) 1 = 3 / 2 := by linarith [hxF.2.2.1, hxF.2.2.2.1]
      have hMax : max (|(xt x) 0|) (|(xt x) 1|) = 3 / 2 := by
        rw [hu1, show |(3 / 2 : ℝ)| = 3 / 2 by norm_num]
        exact max_eq_right (abs_le.mpr ⟨by linarith [hxF.2.1], by linarith [hxF.1]⟩)
      rw [← hPrismEq] at hxP
      obtain ⟨hEv0, _, hEv2⟩ := hEvU x
      have hEvRW : pssEvalPAExpr rW (fun i => x i) = 3 / 2 - (x 2 / 2) / 8 := by
        rw [hEvLinPA3]; ring
      rw [hFwdWall (xt x) (x 2) hMax (by linarith [hxF.2.2.2.2.2]) (by linarith [hxF.2.2.2.2.1])
        hxP.2.2.2.1 hxP.2.2.2.2]
      dsimp only [b3]
      rw [hSectorN _ ((xt x) 0) ((xt x) 1) (by linarith [hxP.2.2.2.2]) (by linarith [hxP.2.2.2.1])
        (by linarith [hMax]) (by linarith [hMax]) (hu1.trans hMax.symm), hu1,
        hEvYSymPA3 _ _ x (by rw [hEvRW]; linarith [hxP.2.2.2.2]), hEvRW,
        hEvEtaPA3 _ _ x (by dsimp [pssEvalPAExpr]; norm_num), hEvZWallPA3, hEv0, hEv2, hEvTp]
      rfl
    · 
      let rW := linPA3 0 0 (-(1 / 16)) (3 / 2)
      let b4 : PolyCell3 × PSSPAExpr 3 × PSSPAExpr 3 × PSSPAExpr 3 :=
        ([], ySymPA3 rW (etaPA3 (.const (3 / 2)) eU0), .smul (-1) rW, zWallPA3 eU2 eTp)
      let bs4 : List (PolyCell3 × PSSPAExpr 3 × PSSPAExpr 3 × PSSPAExpr 3) := [b4]
      refine hPA3Branch H_prism _ bs4 hPrismInt
        (fun x _ => ⟨b4, by simp [bs4], by simp [b4, polyCellSet]⟩) ?_
      intro b hb x ⟨hxP, _⟩
      simp only [bs4, List.mem_singleton] at hb; subst hb
      have hxF := hXtInF x hxP
      simp only [polyCellSet, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Set.mem_setOf_eq, hInnerMk] at hxF
      have hu1 : (xt x) 1 = -(3 / 2) := by linarith [hxF.2.2.1, hxF.2.2.2.1]
      have hMax : max (|(xt x) 0|) (|(xt x) 1|) = 3 / 2 := by
        rw [hu1, show |(-(3 / 2 : ℝ))| = 3 / 2 by norm_num]
        exact max_eq_right (abs_le.mpr ⟨by linarith [hxF.2.1], by linarith [hxF.1]⟩)
      rw [← hPrismEq] at hxP
      obtain ⟨hEv0, _, hEv2⟩ := hEvU x
      have hEvRW : pssEvalPAExpr rW (fun i => x i) = 3 / 2 - (x 2 / 2) / 8 := by
        rw [hEvLinPA3]; ring
      rw [hFwdWall (xt x) (x 2) hMax (by linarith [hxF.2.2.2.2.2]) (by linarith [hxF.2.2.2.2.1])
        hxP.2.2.2.1 hxP.2.2.2.2]
      dsimp only [b4]
      rw [hSectorS _ ((xt x) 0) ((xt x) 1) (by linarith [hxP.2.2.2.2]) (by linarith [hxP.2.2.2.1])
        (by linarith [hMax]) (by linarith [hMax]) (by linarith [hu1, hMax]),
        show -((xt x) 1) = 3 / 2 by linarith,
        hEvYSymPA3 _ _ x (by rw [hEvRW]; linarith [hxP.2.2.2.2]),
        show pssEvalPAExpr (.smul (-1) rW) (fun i => x i) = -pssEvalPAExpr rW (fun i => x i) by
          dsimp [pssEvalPAExpr]; ring,
        hEvRW, hEvEtaPA3 _ _ x (by dsimp [pssEvalPAExpr]; norm_num), hEvZWallPA3, hEv0, hEv2, hEvTp]
      rfl

  
  
  
  have hRLidInvComb : ∀ rp tp : ℝ, 1 ≤ rp →
      ssbccpRLidInv rp tp = max (min (rp + tp / 8) (2 * rp - 1)) ((rp + 1) / 2) := by
    intro rp tp hrp
    dsimp [ssbccpRLidInv]
    split_ifs with htp
    · symm; apply max_eq_left
      exact le_min (by linarith) (by linarith)
    · rw [min_eq_left (by linarith)]
  have hRLidInvAt1 : ∀ tp : ℝ, ssbccpRLidInv 1 tp = 1 := by
    intro tp
    rw [hRLidInvComb 1 tp le_rfl]
    exact le_antisymm (max_le (le_trans (min_le_right _ _) (by norm_num)) (by norm_num))
      (le_trans (by norm_num) (le_max_right _ _))
  have hZWallInvComb : ∀ zp tp : ℝ,
      ssbccpZWall34Inv zp tp =
        min (max (min zp (3 / 4) - tp / 8) (2 * min zp (3 / 4) - 3 / 4))
          ((min zp (3 / 4) + 3 / 4) / 2) + max 0 (zp - 3 / 4) := by
    intro zp tp
    dsimp [ssbccpZWall34Inv]
    split_ifs with hzp htp
    · rw [show min zp (3 / 4) = 3 / 4 from min_eq_right hzp,
        show max (0 : ℝ) (zp - 3 / 4) = zp - 3 / 4 from max_eq_right (by linarith),
        show 2 * (3 / 4 : ℝ) - 3 / 4 = 3 / 4 by norm_num,
        show ((3 / 4 : ℝ) + 3 / 4) / 2 = 3 / 4 by norm_num,
        min_eq_right (le_max_right _ _)]
      ring
    · have hzle : zp ≤ 3 / 4 := le_of_not_ge hzp
      rw [show min zp (3 / 4) = zp from min_eq_left hzle,
        show max (0 : ℝ) (zp - 3 / 4) = 0 from max_eq_left (by linarith), add_zero]
      symm; apply min_eq_left
      exact max_le (by linarith) (by linarith)
    · have hzle : zp ≤ 3 / 4 := le_of_not_ge hzp
      rw [show min zp (3 / 4) = zp from min_eq_left hzle,
        show max (0 : ℝ) (zp - 3 / 4) = 0 from max_eq_left (by linarith), add_zero,
        show max (zp - tp / 8) (2 * zp - 3 / 4) = zp - tp / 8 from max_eq_left (by linarith)]

  have hBoxPlusIff : ∀ y : R3,
      y ∈ polyCellSet ssbccpUcaBoxPlusCell ↔
        max (|y 0|) (|y 1|) ≤ 7 / 4 ∧ 3 / 8 ≤ y 2 ∧ y 2 ≤ 7 / 8 := by
    intro y
    simp only [ssbccpUcaBoxPlusCell, polyCellSet, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, Set.mem_setOf_eq, hInnerMk, max_le_iff, abs_le]
    constructor
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩
      exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, by linarith, by linarith⟩
    · rintro ⟨⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩, hz1, hz2⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

  have hRLidInvBoxBds : ∀ (rp y2 : ℝ), 1 ≤ rp → 3 / 8 ≤ y2 → rp + y2 ≤ 2 →
      1 ≤ ssbccpRLidInv rp (8 * (y2 - 1 / 2)) ∧
      ssbccpRLidInv rp (8 * (y2 - 1 / 2)) ≤ 3 / 2 := by
    intro rp y2 hrp hy2 hsum
    rw [hRLidInvComb rp (8 * (y2 - 1 / 2)) hrp]
    exact ⟨le_trans (by linarith) (le_max_right _ _),
      max_le (le_trans (min_le_left _ _) (by linarith)) (by linarith)⟩

  have hZWallInvBoxStrict : ∀ (rp y2 : ℝ), 3 / 8 ≤ y2 → y2 ≤ 7 / 8 → 2 < rp + y2 →
      1 / 2 < ssbccpZWall34Inv y2 (8 * (3 / 2 - rp)) ∧
      ssbccpZWall34Inv y2 (8 * (3 / 2 - rp)) ≤ 7 / 8 := by
    intro rp y2 hy2a hy2b hsum
    dsimp [ssbccpZWall34Inv]
    split_ifs with hzp htp
    · exact ⟨by linarith, hy2b⟩
    · exact ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_le (by linarith) (by linarith)⟩
    · exact ⟨lt_min (by linarith) (by linarith), le_trans (min_le_right _ _) (by linarith)⟩

  have hClause14 : ∀ y ∈ polyCellSet ssbccpUcaBoxPlusCell,
      (ssbccpCupPlusInv y).1 ∈ ssbccpCupPlusSet := by
    intro y hy
    obtain ⟨hrp74, hy2a, hy2b⟩ := (hBoxPlusIff y).mp hy
    dsimp only [ssbccpCupPlusInv]
    split_ifs with hMiter hCore
    · left
      show max _ _ ≤ 3 / 2 ∧ _ = 1 / 2
      rw [hMkR3_0, hMkR3_1, hMkR3_2]
      exact ⟨by linarith, rfl⟩
    · left
      show max _ _ ≤ 3 / 2 ∧ _ = 1 / 2
      rw [hMkR3_0, hMkR3_1, hMkR3_2]
      have hrp1 : 1 ≤ max (|y 0|) (|y 1|) := by linarith
      obtain ⟨hB1, hB2⟩ := hRLidInvBoxBds _ (y 2) hrp1 hy2a hMiter
      rw [hISymRhoNorm _ (y 0) (y 1) hB1 (by linarith) hrp1 (by linarith)]
      exact ⟨hB2, rfl⟩
    · right
      show max _ _ = 3 / 2 ∧ 1 / 2 ≤ _ ∧ _ ≤ 1
      rw [hMkR3_0, hMkR3_1, hMkR3_2]
      have hrp1 : 1 ≤ max (|y 0|) (|y 1|) := by linarith
      rw [hISymRhoNorm (3 / 2) (y 0) (y 1) (by norm_num) (by norm_num) hrp1 (by linarith)]
      obtain ⟨hZ1, hZ2⟩ := hZWallInvBoxStrict (max (|y 0|) (|y 1|)) (y 2) hy2a hy2b (by linarith)
      exact ⟨rfl, le_of_lt hZ1, by linarith⟩

  have hClause15 : {y ∈ polyCellSet ssbccpUcaBoxPlusCell | ssbcTauPlug y ≤ 2} =
      {y : R3 | ∃ B ∈ ssbccpUcaCollarBoxPlusCells, y ∈ polyCellSet B} := by
    ext y
    simp only [Set.mem_setOf_eq, hBoxPlusIff, ssbcTauPlug, ssbccpUcaCollarBoxPlusCells,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      hBoxEq, hMkR3_0, hMkR3_1, hMkR3_2, max_le_iff, abs_le]
    constructor
    · rintro ⟨⟨⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩, hz1, hz2⟩, htau⟩
      rw [abs_of_nonneg (by linarith : 0 ≤ y 2)] at htau
      have hmin : min (y 2 - 1 / 2) (3 / 2 - max (|y 0|) (|y 1|)) ≤ 1 / 8 := by linarith
      rcases min_le_iff.mp hmin with hzy | hrp
      · left; exact ⟨h0a, h0b, h1a, h1b, hz1, by linarith⟩
      · have hrp11 : 11 / 8 ≤ max (|y 0|) (|y 1|) := by linarith
        rcases hMaxAbsCases (y 0) (y 1) with hSc | hSc | hSc | hSc
        · right; left; exact ⟨by linarith, h0b, h1a, h1b, hz1, hz2⟩
        · right; right; right; left; exact ⟨h0a, h0b, by linarith, h1b, hz1, hz2⟩
        · right; right; left; exact ⟨h0a, by linarith, h1a, h1b, hz1, hz2⟩
        · right; right; right; right; exact ⟨h0a, h0b, h1a, by linarith, hz1, hz2⟩
    · rintro (⟨h0a, h0b, h1a, h1b, hz1, hz2⟩ | ⟨h0a, h0b, h1a, h1b, hz1, hz2⟩ |
        ⟨h0a, h0b, h1a, h1b, hz1, hz2⟩ | ⟨h0a, h0b, h1a, h1b, hz1, hz2⟩ |
        ⟨h0a, h0b, h1a, h1b, hz1, hz2⟩)
      · refine ⟨⟨⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩, hz1, by linarith⟩, ?_⟩
        rw [abs_of_nonneg (by linarith : 0 ≤ y 2)]
        linarith [min_le_left (y 2 - 1 / 2) (3 / 2 - max (|y 0|) (|y 1|))]
      · refine ⟨⟨⟨⟨by linarith, h0b⟩, ⟨h1a, h1b⟩⟩, hz1, hz2⟩, ?_⟩
        have hm : 11 / 8 ≤ max (|y 0|) (|y 1|) :=
          le_trans (by linarith [le_abs_self (y 0)]) (le_max_left _ _)
        linarith [min_le_right (|y 2| - 1 / 2) (3 / 2 - max (|y 0|) (|y 1|))]
      · refine ⟨⟨⟨⟨h0a, by linarith⟩, ⟨h1a, h1b⟩⟩, hz1, hz2⟩, ?_⟩
        have hm : 11 / 8 ≤ max (|y 0|) (|y 1|) :=
          le_trans (by linarith [neg_le_abs (y 0)]) (le_max_left _ _)
        linarith [min_le_right (|y 2| - 1 / 2) (3 / 2 - max (|y 0|) (|y 1|))]
      · refine ⟨⟨⟨⟨h0a, h0b⟩, ⟨by linarith, h1b⟩⟩, hz1, hz2⟩, ?_⟩
        have hm : 11 / 8 ≤ max (|y 0|) (|y 1|) :=
          le_trans (by linarith [le_abs_self (y 1)]) (le_max_right _ _)
        linarith [min_le_right (|y 2| - 1 / 2) (3 / 2 - max (|y 0|) (|y 1|))]
      · refine ⟨⟨⟨⟨h0a, h0b⟩, ⟨h1a, by linarith⟩⟩, hz1, hz2⟩, ?_⟩
        have hm : 11 / 8 ≤ max (|y 0|) (|y 1|) :=
          le_trans (by linarith [neg_le_abs (y 1)]) (le_max_right _ _)
        linarith [min_le_right (|y 2| - 1 / 2) (3 / 2 - max (|y 0|) (|y 1|))]

  
  have hChiInvLe : ∀ y : R3, y ∈ polyCellSet ssbccpUcaBoxPlusCell →
      1 ≤ max (|y 0|) (|y 1|) → max (|y 0|) (|y 1|) + y 2 ≤ 2 →
      ssbccpUcaChiPlus (ssbccpCupPlusInv y).1 =
        ssbccpISym2D (ssbccpRLidInv (max (|y 0|) (|y 1|)) (8 * (y 2 - 1 / 2)))
          (ssbccpRhoSym2D (y 0) (y 1)) := by
    intro y hy hrp1 hMiter
    obtain ⟨hrp74, hy2a, _⟩ := (hBoxPlusIff y).mp hy
    dsimp only [ssbccpCupPlusInv]
    rw [if_pos hMiter]
    split_ifs with hCore
    · have hrpEq1 : max (|y 0|) (|y 1|) = 1 := le_antisymm hCore hrp1
      dsimp only [ssbccpUcaChiPlus]
      rw [hMkR3_0, hMkR3_1, hMkR3_2, if_pos ⟨rfl, by linarith⟩,
        hrpEq1, hRLidInvAt1, ← hrpEq1, (hISymRhoSelf (y 0) (y 1) hrp1 (by linarith)).symm]
    · obtain ⟨hB1, hB2⟩ := hRLidInvBoxBds _ (y 2) hrp1 hy2a hMiter
      dsimp only [ssbccpUcaChiPlus]
      rw [hMkR3_0, hMkR3_1, hMkR3_2]
      have hNorm : max (|(ssbccpISym2D (ssbccpRLidInv (max (|y 0|) (|y 1|)) (8 * (y 2 - 1 / 2)))
          (ssbccpRhoSym2D (y 0) (y 1))).1|)
          (|(ssbccpISym2D (ssbccpRLidInv (max (|y 0|) (|y 1|)) (8 * (y 2 - 1 / 2)))
          (ssbccpRhoSym2D (y 0) (y 1))).2|) ≤ 3 / 2 := by
        rw [hISymRhoNorm _ (y 0) (y 1) hB1 (by linarith) hrp1 (by linarith)]
        exact hB2
      rw [if_pos ⟨rfl, hNorm⟩]

  have hChiInvGe : ∀ y : R3, y ∈ polyCellSet ssbccpUcaBoxPlusCell →
      ssbcTauPlug y ≤ 2 → 1 ≤ max (|y 0|) (|y 1|) → 2 ≤ max (|y 0|) (|y 1|) + y 2 →
      let r_eff := 1 + ssbccpZWall34Inv (y 2) (8 * (3 / 2 - max (|y 0|) (|y 1|)))
      (1 ≤ r_eff ∧ r_eff ≤ 2) ∧
      ssbccpUcaChiPlus (ssbccpCupPlusInv y).1 =
        ssbccpISym2D r_eff (ssbccpRhoSym2D (y 0) (y 1)) := by
    intro y hy htau hrp1 hMiterGe
    obtain ⟨hrp74, hy2a, hy2b⟩ := (hBoxPlusIff y).mp hy
    dsimp only
    rcases lt_or_eq_of_le hMiterGe with hGt | hEq2
    · obtain ⟨hZ1, hZ2⟩ := hZWallInvBoxStrict _ (y 2) hy2a hy2b hGt
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      dsimp only [ssbccpCupPlusInv]
      rw [if_neg (by linarith)]
      let xy := ssbccpISym2D (3 / 2) (ssbccpRhoSym2D (y 0) (y 1))
      let zw := ssbccpZWall34Inv (y 2) (8 * (3 / 2 - max (|y 0|) (|y 1|)))
      let x := BraidClosure.mkR3 xy.1 xy.2 zw
      have hxNorm : max (|x 0|) (|x 1|) = 3 / 2 := by
        dsimp [x]; rw [hMkR3_0, hMkR3_1]
        exact hISymRhoNorm (3 / 2) (y 0) (y 1) (by norm_num) (by norm_num) hrp1 (by linarith)
      have hxZ1 : 1 / 2 ≤ x 2 := by dsimp [x]; rw [hMkR3_2]; exact le_of_lt hZ1
      have hxZ2 : x 2 ≤ 1 := by dsimp [x]; rw [hMkR3_2]; linarith
      change ssbccpUcaChiPlus x = ssbccpISym2D (1 + zw) (ssbccpRhoSym2D (y 0) (y 1))
      rw [hChiWall x hxNorm hxZ1 hxZ2]
      dsimp [x]; rw [hMkR3_0, hMkR3_1, hMkR3_2]
      have hRho : ssbccpRhoSym2D xy.1 xy.2 = ssbccpRhoSym2D (y 0) (y 1) :=
        hRhoISym (3 / 2) (y 0) (y 1) (by norm_num) (by norm_num) hrp1 (by linarith)
      rw [hRho, add_comm]
    · 
      dsimp only [ssbcTauPlug] at htau
      rw [abs_of_nonneg (by linarith : 0 ≤ y 2)] at htau
      have hmin : min (y 2 - 1 / 2) (3 / 2 - max (|y 0|) (|y 1|)) ≤ 1 / 8 := by linarith
      have hy2_58 : y 2 ≤ 5 / 8 := by
        rcases min_le_iff.mp hmin with h1 | h2 <;> linarith
      have hrpEq : max (|y 0|) (|y 1|) = 2 - y 2 := by linarith
      have hRLid32 : ssbccpRLidInv (max (|y 0|) (|y 1|)) (8 * (y 2 - 1 / 2)) = 3 / 2 := by
        rw [hRLidInvComb _ _ hrp1, hrpEq,
          show min (2 - y 2 + 8 * (y 2 - 1 / 2) / 8) (2 * (2 - y 2) - 1) =
            2 - y 2 + 8 * (y 2 - 1 / 2) / 8 from min_eq_left (by linarith),
          max_eq_left (by linarith)]
        ring
      have hZW12 : ssbccpZWall34Inv (y 2) (8 * (3 / 2 - max (|y 0|) (|y 1|))) = 1 / 2 := by
        rw [hZWallInvComb,
          show min (y 2) (3 / 4) = y 2 from min_eq_left (by linarith),
          show max (0 : ℝ) (y 2 - 3 / 4) = 0 from max_eq_left (by linarith), add_zero,
          hrpEq,
          show max (y 2 - 8 * (3 / 2 - (2 - y 2)) / 8) (2 * y 2 - 3 / 4) =
            y 2 - 8 * (3 / 2 - (2 - y 2)) / 8 from max_eq_left (by linarith),
          min_eq_left (by linarith)]
        ring
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [hChiInvLe y hy hrp1 (le_of_eq hEq2.symm), hRLid32, hZW12,
        show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]

  have hClause16 : ∀ B ∈ ssbccpUcaCollarBoxPlusCells,
      IsPiecewiseAffineMapOn (polyCellSet B)
        (fun y => BraidClosure.mkR3
          (ssbccpUcaChiPlus (ssbccpCupPlusInv y).1).1
          (ssbccpUcaChiPlus (ssbccpCupPlusInv y).1).2
          (ssbcTauPlug y)) := by
    have hCoordAff : ∀ (i : Fin 3) (y : R3), coordAff i y = y i := fun _ _ => rfl
    have hNegAff : ∀ (A : R3 →ᵃ[ℝ] ℝ) (y : R3), (-A) y = -(A y) := fun _ _ => rfl
    have hAddAff : ∀ (A C : R3 →ᵃ[ℝ] ℝ) (y : R3), (A + C) y = A y + C y := fun _ _ _ => rfl
    have hConstAff : ∀ (c : ℝ) (y : R3), AffineMap.const ℝ R3 c y = c := fun _ _ => rfl
    let rLidInvPA3 : PSSPAExpr 3 → PSSPAExpr 3 → PSSPAExpr 3 := fun erp etp =>
      .max (.min (.add erp (.smul (1 / 8) etp)) (.add (.smul 2 erp) (.const (-1))))
        (.smul (1 / 2) (.add erp (.const 1)))
    have hEvRLidInvPA3 : ∀ (erp etp : PSSPAExpr 3) (y : R3),
        1 ≤ pssEvalPAExpr erp (fun i => y i) →
        pssEvalPAExpr (rLidInvPA3 erp etp) (fun i => y i) =
          ssbccpRLidInv (pssEvalPAExpr erp (fun i => y i)) (pssEvalPAExpr etp (fun i => y i)) := by
      intro erp etp y hrp
      rw [hRLidInvComb _ _ hrp]
      dsimp [rLidInvPA3, pssEvalPAExpr]
      congr 1
      · congr 1 <;> ring
      · ring
    let rWallEffPA3 : PSSPAExpr 3 → PSSPAExpr 3 → PSSPAExpr 3 := fun ezp etp =>
      let zc := PSSPAExpr.min ezp (.const (3 / 4))
      .add (.const 1)
        (.add (.min (.max (.add zc (.smul (-(1 / 8)) etp)) (.add (.smul 2 zc) (.const (-(3 / 4)))))
          (.smul (1 / 2) (.add zc (.const (3 / 4)))))
          (.max (.const 0) (.add ezp (.const (-(3 / 4))))))
    have hEvRWallEffPA3 : ∀ (ezp etp : PSSPAExpr 3) (y : R3),
        pssEvalPAExpr (rWallEffPA3 ezp etp) (fun i => y i) =
          1 + ssbccpZWall34Inv (pssEvalPAExpr ezp (fun i => y i))
            (pssEvalPAExpr etp (fun i => y i)) := by
      intro ezp etp y
      rw [hZWallInvComb]
      dsimp [rWallEffPA3, pssEvalPAExpr]
      congr 1; congr 1
      congr 1
      · congr 1 <;> ring
      · ring
    let eMaxAbsY : PSSPAExpr 3 :=
      .max (.max (.var 0) (.smul (-1) (.var 0))) (.max (.var 1) (.smul (-1) (.var 1)))
    let eTau : PSSPAExpr 3 :=
      .smul 16 (.min (.add (.var 2) (.const (-(1 / 2))))
        (.add (.const (3 / 2)) (.smul (-1) eMaxAbsY)))
    have hEvTau : ∀ y : R3, 0 ≤ y 2 →
        pssEvalPAExpr eTau (fun i => y i) = ssbcTauPlug y := by
      have hAbsMax : ∀ t : ℝ, max t (-1 * t) = |t| := fun t => by
        rcases le_total 0 t with h | h
        · rw [abs_of_nonneg h]; exact max_eq_left (by linarith)
        · rw [abs_of_nonpos h, max_eq_right (by linarith)]; ring
      intro y hy2
      dsimp [eTau, eMaxAbsY, ssbcTauPlug, pssEvalPAExpr]
      rw [abs_of_nonneg hy2, hAbsMax (y 0), hAbsMax (y 1)]
      congr 1; congr 1 <;> ring
    let cA1 : R3 →ᵃ[ℝ] ℝ := AffineMap.const ℝ R3 1
    let cANeg1 : R3 →ᵃ[ℝ] ℝ := AffineMap.const ℝ R3 (-1)
    let cA2 : R3 →ᵃ[ℝ] ℝ := AffineMap.const ℝ R3 2
    let a0 := coordAff 0
    let a1 := coordAff 1
    let a2 := coordAff 2
    let eTpLid : PSSPAExpr 3 := linPA3 0 0 8 (-4)
    have hEvTpLid : ∀ y : R3, pssEvalPAExpr eTpLid (fun i => y i) = 8 * (y 2 - 1 / 2) :=
      fun y => by rw [hEvLinPA3]; ring
    let mkTpWall : PSSPAExpr 3 → PSSPAExpr 3 := fun erp =>
      .add (.const 12) (.smul (-8) erp)
    have hEvTpWall : ∀ (erp : PSSPAExpr 3) (y : R3),
        pssEvalPAExpr (mkTpWall erp) (fun i => y i) =
          8 * (3 / 2 - pssEvalPAExpr erp (fun i => y i)) := by
      intro erp y; dsimp [mkTpWall, pssEvalPAExpr]; ring
    let H_c : PolyCell3 :=
      [lePlane a0 cA1, lePlane cANeg1 a0, lePlane a1 cA1, lePlane cANeg1 a1]
    let mkSecMiterLe : (R3 →ᵃ[ℝ] ℝ) → (R3 →ᵃ[ℝ] ℝ) → PolyCell3 := fun ar ao =>
      [lePlane cA1 ar, lePlane ao ar, lePlane (-ao) ar, lePlane (ar + a2) cA2]
    let mkSecMiterGe : (R3 →ᵃ[ℝ] ℝ) → (R3 →ᵃ[ℝ] ℝ) → PolyCell3 := fun ar ao =>
      [lePlane cA1 ar, lePlane ao ar, lePlane (-ao) ar, lePlane cA2 (ar + a2)]
    let eY0 : PSSPAExpr 3 := .var 0
    let eY1 : PSSPAExpr 3 := .var 1
    let eNY0 : PSSPAExpr 3 := .smul (-1) (.var 0)
    let eNY1 : PSSPAExpr 3 := .smul (-1) (.var 1)
    let eY2 : PSSPAExpr 3 := .var 2
    let rELe := rLidInvPA3 eY0 eTpLid
    let rEGe := rWallEffPA3 eY2 (mkTpWall eY0)
    let rNLe := rLidInvPA3 eY1 eTpLid
    let rNGe := rWallEffPA3 eY2 (mkTpWall eY1)
    let rWLe := rLidInvPA3 eNY0 eTpLid
    let rWGe := rWallEffPA3 eY2 (mkTpWall eNY0)
    let rSLe := rLidInvPA3 eNY1 eTpLid
    let rSGe := rWallEffPA3 eY2 (mkTpWall eNY1)
    let bC0 : PolyCell3 × PSSPAExpr 3 × PSSPAExpr 3 × PSSPAExpr 3 := (H_c, eY0, eY1, eTau)
    let bC1 : PolyCell3 × PSSPAExpr 3 × PSSPAExpr 3 × PSSPAExpr 3 :=
      (mkSecMiterLe a0 a1, rELe, ySymPA3 rELe (etaPA3 eY0 eY1), eTau)
    let bC2 : PolyCell3 × PSSPAExpr 3 × PSSPAExpr 3 × PSSPAExpr 3 :=
      (mkSecMiterGe a0 a1, rEGe, ySymPA3 rEGe (etaPA3 eY0 eY1), eTau)
    let bC3 : PolyCell3 × PSSPAExpr 3 × PSSPAExpr 3 × PSSPAExpr 3 :=
      (mkSecMiterLe a1 a0, ySymPA3 rNLe (etaPA3 eY1 eY0), rNLe, eTau)
    let bC4 : PolyCell3 × PSSPAExpr 3 × PSSPAExpr 3 × PSSPAExpr 3 :=
      (mkSecMiterGe a1 a0, ySymPA3 rNGe (etaPA3 eY1 eY0), rNGe, eTau)
    let bC5 : PolyCell3 × PSSPAExpr 3 × PSSPAExpr 3 × PSSPAExpr 3 :=
      (mkSecMiterLe (-a0) a1, .smul (-1) rWLe, ySymPA3 rWLe (etaPA3 eNY0 eY1), eTau)
    let bC6 : PolyCell3 × PSSPAExpr 3 × PSSPAExpr 3 × PSSPAExpr 3 :=
      (mkSecMiterGe (-a0) a1, .smul (-1) rWGe, ySymPA3 rWGe (etaPA3 eNY0 eY1), eTau)
    let bC7 : PolyCell3 × PSSPAExpr 3 × PSSPAExpr 3 × PSSPAExpr 3 :=
      (mkSecMiterLe (-a1) a0, ySymPA3 rSLe (etaPA3 eNY1 eY0), .smul (-1) rSLe, eTau)
    let bC8 : PolyCell3 × PSSPAExpr 3 × PSSPAExpr 3 × PSSPAExpr 3 :=
      (mkSecMiterGe (-a1) a0, ySymPA3 rSGe (etaPA3 eNY1 eY0), .smul (-1) rSGe, eTau)
    let bsCol : List (PolyCell3 × PSSPAExpr 3 × PSSPAExpr 3 × PSSPAExpr 3) :=
      [bC0, bC1, bC2, bC3, bC4, bC5, bC6, bC7, bC8]
    have hMem4 : ∀ (y : R3) (A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ : R3 →ᵃ[ℝ] ℝ),
        A₁ y ≤ B₁ y → A₂ y ≤ B₂ y → A₃ y ≤ B₃ y → A₄ y ≤ B₄ y →
        y ∈ polyCellSet [lePlane A₁ B₁, lePlane A₂ B₂, lePlane A₃ B₃, lePlane A₄ B₄] := by
      intro y A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ h1 h2 h3 h4
      change y ∈ polyCellSet ([lePlane A₁ B₁] ++ ([lePlane A₂ B₂] ++
        ([lePlane A₃ B₃] ++ [lePlane A₄ B₄])))
      rw [hPolyAppend, hPolyAppend, hPolyAppend, Set.mem_inter_iff, Set.mem_inter_iff,
        Set.mem_inter_iff, hLePlane, hLePlane, hLePlane, hLePlane]
      exact ⟨h1, h2, h3, h4⟩
    have hUnpack4 : ∀ {y : R3} {A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ : R3 →ᵃ[ℝ] ℝ},
        y ∈ polyCellSet [lePlane A₁ B₁, lePlane A₂ B₂, lePlane A₃ B₃, lePlane A₄ B₄] →
        A₁ y ≤ B₁ y ∧ A₂ y ≤ B₂ y ∧ A₃ y ≤ B₃ y ∧ A₄ y ≤ B₄ y := by
      intro y A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ hm
      change y ∈ polyCellSet ([lePlane A₁ B₁] ++ ([lePlane A₂ B₂] ++
        ([lePlane A₃ B₃] ++ [lePlane A₄ B₄]))) at hm
      rw [hPolyAppend, hPolyAppend, hPolyAppend, Set.mem_inter_iff, Set.mem_inter_iff,
        Set.mem_inter_iff, hLePlane, hLePlane, hLePlane, hLePlane] at hm
      exact hm
    intro B hB
    have hSubBoxTau : polyCellSet B ⊆
        {y ∈ polyCellSet ssbccpUcaBoxPlusCell | ssbcTauPlug y ≤ 2} := by
      intro y hyB
      rw [hClause15]
      exact ⟨B, hB, hyB⟩
    have hIntB : (interior (polyCellSet B)).Nonempty := by
      simp only [ssbccpUcaCollarBoxPlusCells, List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl | rfl | rfl | rfl <;>
        (apply hBoxInt <;> simp only [hMkR3_0, hMkR3_1, hMkR3_2] <;> norm_num)
    refine hPA3Branch B _ bsCol hIntB ?_ ?_
    · intro y _
      rcases le_total (max (|y 0|) (|y 1|)) 1 with hle1 | hge1
      · refine ⟨bC0, by simp [bsCol], ?_⟩
        rcases abs_le.mp (le_trans (le_max_left _ _) hle1) with ⟨h0a, h0b⟩
        rcases abs_le.mp (le_trans (le_max_right _ _) hle1) with ⟨h1a, h1b⟩
        exact hMem4 y a0 cA1 cANeg1 a0 a1 cA1 cANeg1 a1 h0b h0a h1b h1a
      · rcases hMaxAbsCases (y 0) (y 1) with hSc | hSc | hSc | hSc
        · rcases le_total (y 0 + y 2) 2 with hmLe | hmGe
          · refine ⟨bC1, by simp [bsCol], hMem4 y _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_⟩ <;>
              (dsimp only [a0, a1, a2, cA1, cA2];
               simp only [hNegAff, hAddAff, hConstAff, hCoordAff];
               linarith [le_max_right (|y 0|) (|y 1|), le_abs_self (y 1), neg_le_abs (y 1)])
          · refine ⟨bC2, by simp [bsCol], hMem4 y _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_⟩ <;>
              (dsimp only [a0, a1, a2, cA1, cA2];
               simp only [hNegAff, hAddAff, hConstAff, hCoordAff];
               linarith [le_max_right (|y 0|) (|y 1|), le_abs_self (y 1), neg_le_abs (y 1)])
        · rcases le_total (y 1 + y 2) 2 with hmLe | hmGe
          · refine ⟨bC3, by simp [bsCol], hMem4 y _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_⟩ <;>
              (dsimp only [a0, a1, a2, cA1, cA2];
               simp only [hNegAff, hAddAff, hConstAff, hCoordAff];
               linarith [le_max_left (|y 0|) (|y 1|), le_abs_self (y 0), neg_le_abs (y 0)])
          · refine ⟨bC4, by simp [bsCol], hMem4 y _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_⟩ <;>
              (dsimp only [a0, a1, a2, cA1, cA2];
               simp only [hNegAff, hAddAff, hConstAff, hCoordAff];
               linarith [le_max_left (|y 0|) (|y 1|), le_abs_self (y 0), neg_le_abs (y 0)])
        · rcases le_total (-y 0 + y 2) 2 with hmLe | hmGe
          · refine ⟨bC5, by simp [bsCol], hMem4 y _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_⟩ <;>
              (dsimp only [a0, a1, a2, cA1, cA2];
               simp only [hNegAff, hAddAff, hConstAff, hCoordAff];
               linarith [le_max_right (|y 0|) (|y 1|), le_abs_self (y 1), neg_le_abs (y 1)])
          · refine ⟨bC6, by simp [bsCol], hMem4 y _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_⟩ <;>
              (dsimp only [a0, a1, a2, cA1, cA2];
               simp only [hNegAff, hAddAff, hConstAff, hCoordAff];
               linarith [le_max_right (|y 0|) (|y 1|), le_abs_self (y 1), neg_le_abs (y 1)])
        · rcases le_total (-y 1 + y 2) 2 with hmLe | hmGe
          · refine ⟨bC7, by simp [bsCol], hMem4 y _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_⟩ <;>
              (dsimp only [a0, a1, a2, cA1, cA2];
               simp only [hNegAff, hAddAff, hConstAff, hCoordAff];
               linarith [le_max_left (|y 0|) (|y 1|), le_abs_self (y 0), neg_le_abs (y 0)])
          · refine ⟨bC8, by simp [bsCol], hMem4 y _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_⟩ <;>
              (dsimp only [a0, a1, a2, cA1, cA2];
               simp only [hNegAff, hAddAff, hConstAff, hCoordAff];
               linarith [le_max_left (|y 0|) (|y 1|), le_abs_self (y 0), neg_le_abs (y 0)])
    · intro b hb y ⟨hyB, hyBr⟩
      obtain ⟨hyBox, hyTau2⟩ := hSubBoxTau hyB
      obtain ⟨hrp74, hy2a, hy2b⟩ := (hBoxPlusIff y).mp hyBox
      have hy20 : 0 ≤ y 2 := by linarith
      have hTauEq : pssEvalPAExpr eTau (fun i => y i) = ssbcTauPlug y := hEvTau y hy20
      simp only [bsCol, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · 
        obtain ⟨h1, h2, h3, h4⟩ := hUnpack4 hyBr
        dsimp only [a0, a1, cA1, cANeg1] at h1 h2 h3 h4
        simp only [hConstAff, hCoordAff] at h1 h2 h3 h4
        have hrp1 : max (|y 0|) (|y 1|) ≤ 1 :=
          max_le (abs_le.mpr ⟨h2, h1⟩) (abs_le.mpr ⟨h4, h3⟩)
        have hCup : (ssbccpCupPlusInv y).1 = BraidClosure.mkR3 (y 0) (y 1) (1 / 2) := by
          dsimp only [ssbccpCupPlusInv]
          rw [if_pos (by linarith), if_pos hrp1]
        have hChi : ssbccpUcaChiPlus (ssbccpCupPlusInv y).1 = (y 0, y 1) := by
          rw [hCup]; dsimp only [ssbccpUcaChiPlus]
          rw [hMkR3_0, hMkR3_1, hMkR3_2, if_pos ⟨rfl, by linarith⟩]
        dsimp only [bC0]
        rw [hChi, hTauEq]; rfl
      · 
        obtain ⟨h1, h2, h3, h4⟩ := hUnpack4 hyBr
        dsimp only [a0, a1, a2, cA1, cA2] at h1 h2 h3 h4
        simp only [hNegAff, hAddAff, hConstAff, hCoordAff] at h1 h2 h3 h4
        have huMax : y 0 = max (|y 0|) (|y 1|) := by
          rw [abs_of_nonneg (by linarith)]; exact (max_eq_left (abs_le.mpr ⟨by linarith, h2⟩)).symm
        have hrp1 : 1 ≤ max (|y 0|) (|y 1|) := huMax ▸ h1
        have hMit : max (|y 0|) (|y 1|) + y 2 ≤ 2 := by linarith
        obtain ⟨hB1, hB2⟩ := hRLidInvBoxBds _ (y 2) hrp1 hy2a hMit
        have hEvR : pssEvalPAExpr rELe (fun i => y i) =
            ssbccpRLidInv (y 0) (8 * (y 2 - 1 / 2)) := by
          dsimp [rELe]; rw [hEvRLidInvPA3 _ _ y (by dsimp [eY0, pssEvalPAExpr]; exact h1), hEvTpLid]; rfl
        dsimp only [bC1]
        rw [hChiInvLe y hyBox hrp1 hMit,
          hSectorE _ (y 0) (y 1) hB1 (by linarith) hrp1 (by linarith) huMax, ← huMax,
          hEvYSymPA3 _ _ y (by rw [hEvR, huMax]; exact hB1), hEvR,
          hEvEtaPA3 _ _ y (by dsimp [eY0, pssEvalPAExpr]; exact h1), hTauEq]; rfl
      · 
        obtain ⟨h1, h2, h3, h4⟩ := hUnpack4 hyBr
        dsimp only [a0, a1, a2, cA1, cA2] at h1 h2 h3 h4
        simp only [hNegAff, hAddAff, hConstAff, hCoordAff] at h1 h2 h3 h4
        have huMax : y 0 = max (|y 0|) (|y 1|) := by
          rw [abs_of_nonneg (by linarith)]; exact (max_eq_left (abs_le.mpr ⟨by linarith, h2⟩)).symm
        have hrp1 : 1 ≤ max (|y 0|) (|y 1|) := huMax ▸ h1
        have hMit : 2 ≤ max (|y 0|) (|y 1|) + y 2 := by linarith
        obtain ⟨⟨hB1, hB2⟩, hChiEq⟩ := hChiInvGe y hyBox hyTau2 hrp1 hMit
        have hEvR : pssEvalPAExpr rEGe (fun i => y i) =
            1 + ssbccpZWall34Inv (y 2) (8 * (3 / 2 - y 0)) := by
          dsimp [rEGe]; rw [hEvRWallEffPA3, hEvTpWall]; rfl
        dsimp only [bC2]
        rw [hChiEq, hSectorE _ (y 0) (y 1) hB1 hB2 hrp1 (by linarith) huMax, ← huMax,
          hEvYSymPA3 _ _ y (by rw [hEvR, huMax]; exact hB1), hEvR,
          hEvEtaPA3 _ _ y (by dsimp [eY0, pssEvalPAExpr]; exact h1), hTauEq]; rfl
      · 
        obtain ⟨h1, h2, h3, h4⟩ := hUnpack4 hyBr
        dsimp only [a0, a1, a2, cA1, cA2] at h1 h2 h3 h4
        simp only [hNegAff, hAddAff, hConstAff, hCoordAff] at h1 h2 h3 h4
        have huMax : y 1 = max (|y 0|) (|y 1|) := by
          rw [abs_of_nonneg (by linarith : 0 ≤ y 1)]
          exact (max_eq_right (abs_le.mpr ⟨by linarith, h2⟩)).symm
        have hrp1 : 1 ≤ max (|y 0|) (|y 1|) := huMax ▸ h1
        have hMit : max (|y 0|) (|y 1|) + y 2 ≤ 2 := by linarith
        obtain ⟨hB1, hB2⟩ := hRLidInvBoxBds _ (y 2) hrp1 hy2a hMit
        have hEvR : pssEvalPAExpr rNLe (fun i => y i) =
            ssbccpRLidInv (y 1) (8 * (y 2 - 1 / 2)) := by
          dsimp [rNLe]; rw [hEvRLidInvPA3 _ _ y (by dsimp [eY1, pssEvalPAExpr]; exact h1), hEvTpLid]; rfl
        dsimp only [bC3]
        rw [hChiInvLe y hyBox hrp1 hMit,
          hSectorN _ (y 0) (y 1) hB1 (by linarith) hrp1 (by linarith) huMax, ← huMax,
          hEvYSymPA3 _ _ y (by rw [hEvR, huMax]; exact hB1), hEvR,
          hEvEtaPA3 _ _ y (by dsimp [eY1, pssEvalPAExpr]; exact h1), hTauEq]; rfl
      · 
        obtain ⟨h1, h2, h3, h4⟩ := hUnpack4 hyBr
        dsimp only [a0, a1, a2, cA1, cA2] at h1 h2 h3 h4
        simp only [hNegAff, hAddAff, hConstAff, hCoordAff] at h1 h2 h3 h4
        have huMax : y 1 = max (|y 0|) (|y 1|) := by
          rw [abs_of_nonneg (by linarith : 0 ≤ y 1)]
          exact (max_eq_right (abs_le.mpr ⟨by linarith, h2⟩)).symm
        have hrp1 : 1 ≤ max (|y 0|) (|y 1|) := huMax ▸ h1
        have hMit : 2 ≤ max (|y 0|) (|y 1|) + y 2 := by linarith
        obtain ⟨⟨hB1, hB2⟩, hChiEq⟩ := hChiInvGe y hyBox hyTau2 hrp1 hMit
        have hEvR : pssEvalPAExpr rNGe (fun i => y i) =
            1 + ssbccpZWall34Inv (y 2) (8 * (3 / 2 - y 1)) := by
          dsimp [rNGe]; rw [hEvRWallEffPA3, hEvTpWall]; rfl
        dsimp only [bC4]
        rw [hChiEq, hSectorN _ (y 0) (y 1) hB1 hB2 hrp1 (by linarith) huMax, ← huMax,
          hEvYSymPA3 _ _ y (by rw [hEvR, huMax]; exact hB1), hEvR,
          hEvEtaPA3 _ _ y (by dsimp [eY1, pssEvalPAExpr]; exact h1), hTauEq]; rfl
      · 
        obtain ⟨h1, h2, h3, h4⟩ := hUnpack4 hyBr
        dsimp only [a0, a1, a2, cA1, cA2] at h1 h2 h3 h4
        simp only [hNegAff, hAddAff, hConstAff, hCoordAff] at h1 h2 h3 h4
        have huMax : -y 0 = max (|y 0|) (|y 1|) := by
          rw [abs_of_nonpos (by linarith : y 0 ≤ 0)]
          exact (max_eq_left (abs_le.mpr ⟨by linarith, h2⟩)).symm
        have hrp1 : 1 ≤ max (|y 0|) (|y 1|) := huMax ▸ h1
        have hMit : max (|y 0|) (|y 1|) + y 2 ≤ 2 := by linarith
        obtain ⟨hB1, hB2⟩ := hRLidInvBoxBds _ (y 2) hrp1 hy2a hMit
        have hEvNY0 : pssEvalPAExpr eNY0 (fun i => y i) = -y 0 := by
          dsimp [eNY0, pssEvalPAExpr]; ring
        have hEvR : pssEvalPAExpr rWLe (fun i => y i) =
            ssbccpRLidInv (-y 0) (8 * (y 2 - 1 / 2)) := by
          dsimp [rWLe]; rw [hEvRLidInvPA3 _ _ y (by rw [hEvNY0]; exact h1), hEvNY0, hEvTpLid]
        dsimp only [bC5]
        rw [hChiInvLe y hyBox hrp1 hMit,
          hSectorW _ (y 0) (y 1) hB1 (by linarith) hrp1 (by linarith) huMax, ← huMax,
          hEvYSymPA3 _ _ y (by rw [hEvR, huMax]; exact hB1),
          show pssEvalPAExpr (.smul (-1) rWLe) (fun i => y i) = -pssEvalPAExpr rWLe (fun i => y i) by
            dsimp [pssEvalPAExpr]; ring,
          hEvR, hEvEtaPA3 _ _ y (by rw [hEvNY0]; exact h1), hEvNY0, hTauEq]; rfl
      · 
        obtain ⟨h1, h2, h3, h4⟩ := hUnpack4 hyBr
        dsimp only [a0, a1, a2, cA1, cA2] at h1 h2 h3 h4
        simp only [hNegAff, hAddAff, hConstAff, hCoordAff] at h1 h2 h3 h4
        have huMax : -y 0 = max (|y 0|) (|y 1|) := by
          rw [abs_of_nonpos (by linarith : y 0 ≤ 0)]
          exact (max_eq_left (abs_le.mpr ⟨by linarith, h2⟩)).symm
        have hrp1 : 1 ≤ max (|y 0|) (|y 1|) := huMax ▸ h1
        have hMit : 2 ≤ max (|y 0|) (|y 1|) + y 2 := by linarith
        obtain ⟨⟨hB1, hB2⟩, hChiEq⟩ := hChiInvGe y hyBox hyTau2 hrp1 hMit
        have hEvNY0 : pssEvalPAExpr eNY0 (fun i => y i) = -y 0 := by
          dsimp [eNY0, pssEvalPAExpr]; ring
        have hEvR : pssEvalPAExpr rWGe (fun i => y i) =
            1 + ssbccpZWall34Inv (y 2) (8 * (3 / 2 - (-y 0))) := by
          dsimp [rWGe]; rw [hEvRWallEffPA3, hEvTpWall, hEvNY0]; rfl
        dsimp only [bC6]
        rw [hChiEq, hSectorW _ (y 0) (y 1) hB1 hB2 hrp1 (by linarith) huMax, ← huMax,
          hEvYSymPA3 _ _ y (by rw [hEvR, huMax]; exact hB1),
          show pssEvalPAExpr (.smul (-1) rWGe) (fun i => y i) = -pssEvalPAExpr rWGe (fun i => y i) by
            dsimp [pssEvalPAExpr]; ring,
          hEvR, hEvEtaPA3 _ _ y (by rw [hEvNY0]; exact h1), hEvNY0, hTauEq]; rfl
      · 
        obtain ⟨h1, h2, h3, h4⟩ := hUnpack4 hyBr
        dsimp only [a0, a1, a2, cA1, cA2] at h1 h2 h3 h4
        simp only [hNegAff, hAddAff, hConstAff, hCoordAff] at h1 h2 h3 h4
        have huMax : -y 1 = max (|y 0|) (|y 1|) := by
          rw [abs_of_nonpos (by linarith : y 1 ≤ 0)]
          exact (max_eq_right (abs_le.mpr ⟨by linarith, h2⟩)).symm
        have hrp1 : 1 ≤ max (|y 0|) (|y 1|) := huMax ▸ h1
        have hMit : max (|y 0|) (|y 1|) + y 2 ≤ 2 := by linarith
        obtain ⟨hB1, hB2⟩ := hRLidInvBoxBds _ (y 2) hrp1 hy2a hMit
        have hEvNY1 : pssEvalPAExpr eNY1 (fun i => y i) = -y 1 := by
          dsimp [eNY1, pssEvalPAExpr]; ring
        have hEvR : pssEvalPAExpr rSLe (fun i => y i) =
            ssbccpRLidInv (-y 1) (8 * (y 2 - 1 / 2)) := by
          dsimp [rSLe]; rw [hEvRLidInvPA3 _ _ y (by rw [hEvNY1]; exact h1), hEvNY1, hEvTpLid]
        dsimp only [bC7]
        rw [hChiInvLe y hyBox hrp1 hMit,
          hSectorS _ (y 0) (y 1) hB1 (by linarith) hrp1 (by linarith) huMax, ← huMax,
          hEvYSymPA3 _ _ y (by rw [hEvR, huMax]; exact hB1),
          show pssEvalPAExpr (.smul (-1) rSLe) (fun i => y i) = -pssEvalPAExpr rSLe (fun i => y i) by
            dsimp [pssEvalPAExpr]; ring,
          hEvR, hEvEtaPA3 _ _ y (by rw [hEvNY1]; exact h1), hEvNY1, hTauEq]; rfl
      · 
        obtain ⟨h1, h2, h3, h4⟩ := hUnpack4 hyBr
        dsimp only [a0, a1, a2, cA1, cA2] at h1 h2 h3 h4
        simp only [hNegAff, hAddAff, hConstAff, hCoordAff] at h1 h2 h3 h4
        have huMax : -y 1 = max (|y 0|) (|y 1|) := by
          rw [abs_of_nonpos (by linarith : y 1 ≤ 0)]
          exact (max_eq_right (abs_le.mpr ⟨by linarith, h2⟩)).symm
        have hrp1 : 1 ≤ max (|y 0|) (|y 1|) := huMax ▸ h1
        have hMit : 2 ≤ max (|y 0|) (|y 1|) + y 2 := by linarith
        obtain ⟨⟨hB1, hB2⟩, hChiEq⟩ := hChiInvGe y hyBox hyTau2 hrp1 hMit
        have hEvNY1 : pssEvalPAExpr eNY1 (fun i => y i) = -y 1 := by
          dsimp [eNY1, pssEvalPAExpr]; ring
        have hEvR : pssEvalPAExpr rSGe (fun i => y i) =
            1 + ssbccpZWall34Inv (y 2) (8 * (3 / 2 - (-y 1))) := by
          dsimp [rSGe]; rw [hEvRWallEffPA3, hEvTpWall, hEvNY1]; rfl
        dsimp only [bC8]
        rw [hChiEq, hSectorS _ (y 0) (y 1) hB1 hB2 hrp1 (by linarith) huMax, ← huMax,
          hEvYSymPA3 _ _ y (by rw [hEvR, huMax]; exact hB1),
          show pssEvalPAExpr (.smul (-1) rSGe) (fun i => y i) = -pssEvalPAExpr rSGe (fun i => y i) by
            dsimp [pssEvalPAExpr]; ring,
          hEvR, hEvEtaPA3 _ _ y (by rw [hEvNY1]; exact h1), hEvNY1, hTauEq]; rfl

  exact ⟨hClause1, hClause2, hClause3, hClause4, hClause5, hClause6,
    hClause7, hClause8, hClause9, hClause10, hClause11, hClause12,
    hClause13, hClause14, hClause15, hClause16⟩

