import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part01
import Submission.ConwayDiagram.ZeroHandle.Part002
import Submission.ConwayDiagram.ZeroHandle.Part003

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem zh_simplicial_grid_disk_approx : ∀ (M : ZHCombMan3) (C₀ O_B : Set (Fin M.n → ℝ)) (γ₀ : ℝ → (Fin M.n → ℝ))
      (ε_B : ℝ) (K₀ : ZHLoopMan3 M.n),
      IsCompact C₀ →
      0 < ε_B →
      (∀ z : Fin M.n → ℝ, (∃ t ∈ Set.Icc (0 : ℝ) 1, dist z (γ₀ t) < ε_B) → z ∈ O_B) →
      ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) →
      γ₀ 0 = γ₀ 1 →
      Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (C₀ ∩ M.bdryCarrier) →
      IsZHNullhomotopicLoopIn C₀ γ₀ →
      ¬ IsZHNullhomotopicLoopIn (O_B ∩ M.bdryCarrier) γ₀ →
      Set.InjOn K₀.baseMap K₀.carrier →
      K₀.baseMap '' K₀.carrier = C₀ →
      (∀ w ∈ K₀.carrier, K₀.baseMap w ∈ M.bdryCarrier ↔ w ∈ K₀.bdryCarrier) →
      (∀ f_b : Finset (Fin K₀.n), f_b ∈ K₀.oldBdry ↔ K₀.isBdryFace f_b) →
      (∀ f_b ∈ K₀.oldBdry, K₀.baseMap '' (simplexCarrier K₀.n f_b) ⊆ M.bdryCarrier) →
      (∀ t ∈ K₀.tets, ∀ u ∈ tetFinset t, ∀ v ∈ tetFinset t,
        ‖K₀.baseVert u - K₀.baseVert v‖ < ε_B / 4) →
      ∃ (m : ℕ) (f₀ : GridVert m → Fin K₀.n),
        IsValidZHGridDiskMap O_B M.bdryCarrier m K₀ f₀ :=
by
  classical
  intro M C₀ O_B γ₀ ε_B K₀ hComp_C₀ hε_B hBall_OB hCont_γ hClosed_γ
    hMaps_γ hNull_C₀ hNotNull_OB hInj_K₀ hImg_K₀ hBdryIff hOldBdry hOldSub hMesh_K₀
  have h0_Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hDist0 : ∀ q : ℝ × ℝ, dist q (0, 0) = max (|q.1|) (|q.2|) :=
    fun q => by simp [Prod.dist_eq]
  have hClosedSq : IsClosed (closedSquare2 1) :=
    (isClosed_le continuous_fst.abs continuous_const).inter
      (isClosed_le continuous_snd.abs continuous_const)

  
  have hStep1 : ∃ f_raw : ℝ × ℝ → (Fin M.n → ℝ),
      ContinuousOn f_raw (closedSquare2 1) ∧
      Set.MapsTo f_raw (closedSquare2 1) C₀ ∧
      (∀ p ∈ closedSquare2 1, max (|p.1|) (|p.2|) = 1 →
        ∃ t ∈ Set.Icc (0 : ℝ) 1, f_raw p = γ₀ t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        sqPerimParam 1 (8 * t) ∈ closedSquare2 1 ∧
        max (|(sqPerimParam 1 (8 * t)).1|) (|(sqPerimParam 1 (8 * t)).2|) = 1 ∧
        f_raw (sqPerimParam 1 (8 * t)) = γ₀ t) := by
    obtain ⟨H, p₀, hp₀_C₀, hCont_H, hMaps_H, hPer_H, hEnd_H⟩ := hNull_C₀
    let I₂ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    have hUC_H : ∀ ε > 0, ∃ δ > 0, ∀ a ∈ I₂, ∀ b ∈ I₂, dist a b < δ → dist (H a) (H b) < ε :=
      Metric.uniformContinuousOn_iff.mp
        ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hCont_H)
    have hSector : ∀ (T : Set (ℝ × ℝ)) (r θ : ℝ × ℝ → ℝ),
        Continuous r →
        ContinuousOn θ {q : ℝ × ℝ | r q ≠ 0} →
        (∀ q ∈ T, 0 ≤ r q ∧ r q ≤ 1 ∧ r q ≤ dist q (0, 0) ∧
          (r q = 0 → q = (0, 0)) ∧ (r q ≠ 0 → θ q ∈ Set.Icc (0 : ℝ) 1)) →
        ContinuousOn (fun q => if r q = 0 then p₀ else H (1 - r q, θ q)) T ∧
        Set.MapsTo (fun q => if r q = 0 then p₀ else H (1 - r q, θ q)) T C₀ := by
      intro T r θ hCont_r hCont_θ hProps
      refine ⟨?_, ?_⟩
      · intro q₀ hq₀
        obtain ⟨_, _, _, hEq0, _⟩ := hProps q₀ hq₀
        by_cases hz₀ : r q₀ = 0
        · have hq₀_eq : q₀ = (0, 0) := hEq0 hz₀
          rw [Metric.continuousWithinAt_iff]
          intro ε hε
          obtain ⟨δ, hδ, hH_δ⟩ := hUC_H ε hε
          refine ⟨δ, hδ, ?_⟩
          intro q hq hdist
          simp only [hz₀, ↓reduceIte]
          obtain ⟨hr0, hr1, hr_dist, _, hθ⟩ := hProps q hq
          by_cases hz : r q = 0
          · simp only [hz, ↓reduceIte, dist_self]; exact hε
          · simp only [hz, ↓reduceIte]
            have hθ_mem : θ q ∈ Set.Icc (0 : ℝ) 1 := hθ hz
            have ha_mem : (1 - r q, θ q) ∈ I₂ := ⟨⟨by linarith, by linarith⟩, hθ_mem⟩
            have hb_mem : ((1 : ℝ), θ q) ∈ I₂ := ⟨h1_Icc, hθ_mem⟩
            rw [← (hEnd_H (θ q) hθ_mem).2]
            refine hH_δ (1 - r q, θ q) ha_mem ((1 : ℝ), θ q) hb_mem ?_
            have hdist_ab : dist (1 - r q, θ q) ((1 : ℝ), θ q) = r q := by
              rw [Prod.dist_eq, dist_self, Real.dist_eq]
              have hsub : (1 - r q) - 1 = -r q := by ring
              rw [hsub, abs_neg, abs_of_nonneg hr0, max_eq_left hr0]
            rw [hdist_ab]
            rw [hq₀_eq] at hdist
            exact lt_of_le_of_lt hr_dist hdist
        · let U_r : Set (ℝ × ℝ) := {q : ℝ × ℝ | r q ≠ 0}
          have hOpen_Ur : IsOpen U_r := isOpen_ne_fun hCont_r continuous_const
          let φ : ℝ × ℝ → ℝ × ℝ := fun q => (1 - r q, θ q)
          have hCont_φ : ContinuousOn φ (T ∩ U_r) :=
            (continuous_const.sub hCont_r).continuousOn.prodMk
              (hCont_θ.mono Set.inter_subset_right)
          have hMaps_φ : Set.MapsTo φ (T ∩ U_r) I₂ := by
            rintro q ⟨hqT, hqU⟩
            obtain ⟨hr0, hr1, _, _, hθ⟩ := hProps q hqT
            exact ⟨⟨by linarith, by linarith⟩, hθ hqU⟩
          have hCont_TU :
              ContinuousOn (fun q => if r q = 0 then p₀ else H (1 - r q, θ q)) (T ∩ U_r) := by
            refine (hCont_H.comp hCont_φ hMaps_φ).congr ?_
            rintro q ⟨_, hqU⟩
            exact ite_eq_right hqU
          exact (hCont_TU q₀ ⟨hq₀, hz₀⟩).mono_of_mem_nhdsWithin
            (inter_mem_nhdsWithin T (hOpen_Ur.mem_nhds hz₀))
      · intro q hq
        obtain ⟨hr0, hr1, _, _, hθ⟩ := hProps q hq
        by_cases hz : r q = 0
        · simp only [hz, ↓reduceIte]; exact hp₀_C₀
        · simp only [hz, ↓reduceIte]
          exact hMaps_H (1 - r q) ⟨by linarith, by linarith⟩ (θ q) (hθ hz)

    let T_E : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ |p.2| ≤ p.1}
    let T_N : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ |p.1| ≤ p.2}
    let T_W : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ |p.2| ≤ -p.1}
    let T_S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ |p.1| ≤ -p.2}
    let θ_E : ℝ × ℝ → ℝ := fun p => (p.1 + p.2) / (8 * p.1)
    let θ_N : ℝ × ℝ → ℝ := fun p => (3 * p.2 - p.1) / (8 * p.2)
    let θ_W : ℝ × ℝ → ℝ := fun p => (5 * (-p.1) - p.2) / (8 * (-p.1))
    let θ_S : ℝ × ℝ → ℝ := fun p => (7 * (-p.2) + p.1) / (8 * (-p.2))
    let g_E : ℝ × ℝ → (Fin M.n → ℝ) := fun p => if p.1 = 0 then p₀ else H (1 - p.1, θ_E p)
    let g_N : ℝ × ℝ → (Fin M.n → ℝ) := fun p => if p.2 = 0 then p₀ else H (1 - p.2, θ_N p)
    let g_W : ℝ × ℝ → (Fin M.n → ℝ) := fun p => if -p.1 = 0 then p₀ else H (1 - (-p.1), θ_W p)
    let g_S : ℝ × ℝ → (Fin M.n → ℝ) := fun p => if -p.2 = 0 then p₀ else H (1 - (-p.2), θ_S p)
    let f_raw : ℝ × ℝ → (Fin M.n → ℝ) := fun p =>
      if |p.2| ≤ p.1 then g_E p
      else if |p.1| ≤ p.2 then g_N p
      else if |p.2| ≤ -p.1 then g_W p
      else g_S p

    have hCl_E : IsClosed T_E := hClosedSq.inter (isClosed_le continuous_snd.abs continuous_fst)
    have hCl_N : IsClosed T_N := hClosedSq.inter (isClosed_le continuous_fst.abs continuous_snd)
    have hCl_W : IsClosed T_W := hClosedSq.inter (isClosed_le continuous_snd.abs continuous_fst.neg)
    have hCl_S : IsClosed T_S := hClosedSq.inter (isClosed_le continuous_fst.abs continuous_snd.neg)

    have hCoverSq : closedSquare2 1 = (T_E ∪ T_N) ∪ (T_W ∪ T_S) := by
      ext p
      simp only [T_E, T_N, T_W, T_S, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · intro hp
        rcases le_total (|p.2|) (|p.1|) with h21 | h12
        · rcases le_abs.mp h21 with hp1 | hp1
          · exact Or.inl (Or.inl ⟨hp, hp1⟩)
          · exact Or.inr (Or.inl ⟨hp, hp1⟩)
        · rcases le_abs.mp h12 with hp2 | hp2
          · exact Or.inl (Or.inr ⟨hp, hp2⟩)
          · exact Or.inr (Or.inr ⟨hp, hp2⟩)
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | (⟨hp, _⟩ | ⟨hp, _⟩)) <;> exact hp

    have hθE_mem : ∀ q ∈ T_E, q.1 ≠ 0 → θ_E q ∈ Set.Icc (0 : ℝ) 1 := by
      intro q hq hne
      have hpos : 0 < q.1 := lt_of_le_of_ne (le_trans (abs_nonneg _) hq.2) (Ne.symm hne)
      rcases abs_le.mp hq.2 with ⟨hlo, hhi⟩
      exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    have hθN_mem : ∀ q ∈ T_N, q.2 ≠ 0 → θ_N q ∈ Set.Icc (0 : ℝ) 1 := by
      intro q hq hne
      have hpos : 0 < q.2 := lt_of_le_of_ne (le_trans (abs_nonneg _) hq.2) (Ne.symm hne)
      rcases abs_le.mp hq.2 with ⟨hlo, hhi⟩
      exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    have hθW_mem : ∀ q ∈ T_W, -q.1 ≠ 0 → θ_W q ∈ Set.Icc (0 : ℝ) 1 := by
      intro q hq hne
      have hpos : 0 < -q.1 := lt_of_le_of_ne (le_trans (abs_nonneg _) hq.2) (Ne.symm hne)
      rcases abs_le.mp hq.2 with ⟨hlo, hhi⟩
      exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    have hθS_mem : ∀ q ∈ T_S, -q.2 ≠ 0 → θ_S q ∈ Set.Icc (0 : ℝ) 1 := by
      intro q hq hne
      have hpos : 0 < -q.2 := lt_of_le_of_ne (le_trans (abs_nonneg _) hq.2) (Ne.symm hne)
      rcases abs_le.mp hq.2 with ⟨hlo, hhi⟩
      exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

    obtain ⟨hCont_gE, hMaps_gE⟩ := hSector T_E Prod.fst θ_E continuous_fst
      (((continuous_fst.add continuous_snd).continuousOn).div
        ((continuous_const.mul continuous_fst).continuousOn)
        (fun _ hne => mul_ne_zero (by norm_num) hne))
      (fun q hq => ⟨le_trans (abs_nonneg _) hq.2, le_trans (le_abs_self _) hq.1.1,
        by rw [hDist0]; exact le_trans (le_abs_self _) (le_max_left _ _),
        fun hz => Prod.ext hz (abs_nonpos_iff.mp (hz ▸ hq.2)), hθE_mem q hq⟩)
    obtain ⟨hCont_gN, hMaps_gN⟩ := hSector T_N Prod.snd θ_N continuous_snd
      ((((continuous_const.mul continuous_snd).sub continuous_fst).continuousOn).div
        ((continuous_const.mul continuous_snd).continuousOn)
        (fun _ hne => mul_ne_zero (by norm_num) hne))
      (fun q hq => ⟨le_trans (abs_nonneg _) hq.2, le_trans (le_abs_self _) hq.1.2,
        by rw [hDist0]; exact le_trans (le_abs_self _) (le_max_right _ _),
        fun hz => Prod.ext (abs_nonpos_iff.mp (hz ▸ hq.2)) hz, hθN_mem q hq⟩)
    obtain ⟨hCont_gW, hMaps_gW⟩ := hSector T_W (fun q => -q.1) θ_W continuous_fst.neg
      ((((continuous_const.mul continuous_fst.neg).sub continuous_snd).continuousOn).div
        ((continuous_const.mul continuous_fst.neg).continuousOn)
        (fun _ hne => mul_ne_zero (by norm_num) hne))
      (fun q hq => ⟨le_trans (abs_nonneg _) hq.2, le_trans (neg_le_abs _) hq.1.1,
        by rw [hDist0]; exact le_trans (neg_le_abs _) (le_max_left _ _),
        fun hz => by
          have hq1 : q.1 = 0 := neg_eq_zero.mp hz
          exact Prod.ext hq1 (abs_nonpos_iff.mp (hz ▸ hq.2)), hθW_mem q hq⟩)
    obtain ⟨hCont_gS, hMaps_gS⟩ := hSector T_S (fun q => -q.2) θ_S continuous_snd.neg
      ((((continuous_const.mul continuous_snd.neg).add continuous_fst).continuousOn).div
        ((continuous_const.mul continuous_snd.neg).continuousOn)
        (fun _ hne => mul_ne_zero (by norm_num) hne))
      (fun q hq => ⟨le_trans (abs_nonneg _) hq.2, le_trans (neg_le_abs _) hq.1.2,
        by rw [hDist0]; exact le_trans (neg_le_abs _) (le_max_right _ _),
        fun hz => by
          have hq2 : q.2 = 0 := neg_eq_zero.mp hz
          exact Prod.ext (abs_nonpos_iff.mp (hz ▸ hq.2)) hq2, hθS_mem q hq⟩)

    have hEq_E : Set.EqOn f_raw g_E T_E := fun p hp => ite_eq_left hp.2
    have hEq_N : Set.EqOn f_raw g_N T_N := by
      intro p hp
      dsimp only [f_raw]
      by_cases hE : |p.2| ≤ p.1
      · rw [ite_eq_left hE]
        have heq : p.1 = p.2 := le_antisymm (le_trans (le_abs_self _) hp.2)
          (le_trans (le_abs_self _) hE)
        dsimp only [g_E, g_N, θ_E, θ_N]
        rw [heq]
        by_cases hz : p.2 = 0
        · simp [hz]
        · simp only [hz, ↓reduceIte]
          congr 1; ext <;> [rfl; (field_simp; ring)]
      · rw [ite_eq_right hE, ite_eq_left hp.2]
    have hEq_W : Set.EqOn f_raw g_W T_W := by
      intro p hp
      dsimp only [f_raw]
      by_cases hE : |p.2| ≤ p.1
      · rw [ite_eq_left hE]
        have hp1 : p.1 = 0 := le_antisymm
          (by linarith [abs_nonneg p.2, hp.2]) (le_trans (abs_nonneg _) hE)
        dsimp only [g_E, g_W]
        simp [hp1]
      · rw [ite_eq_right hE]
        by_cases hN : |p.1| ≤ p.2
        · rw [ite_eq_left hN]
          have heq : p.2 = -p.1 := le_antisymm
            (le_trans (le_abs_self _) hp.2) (le_trans (neg_le_abs _) hN)
          dsimp only [g_N, g_W, θ_N, θ_W]
          rw [heq]
          by_cases hz : -p.1 = 0
          · simp [hz]
          · have hp1_ne : p.1 ≠ 0 := neg_ne_zero.mp hz
            simp only [hz, ↓reduceIte]
            congr 1; ext <;> [rfl; (field_simp; ring)]
        · rw [ite_eq_right hN, ite_eq_left hp.2]
    have hEq_S : Set.EqOn f_raw g_S T_S := by
      intro p hp
      dsimp only [f_raw]
      by_cases hE : |p.2| ≤ p.1
      · rw [ite_eq_left hE]
        have heq : p.1 = -p.2 := le_antisymm
          (le_trans (le_abs_self _) hp.2) (le_trans (neg_le_abs _) hE)
        dsimp only [g_E, g_S, θ_E, θ_S]
        rw [heq]
        by_cases hz : -p.2 = 0
        · simp [hz]
        · have hp2_ne : p.2 ≠ 0 := neg_ne_zero.mp hz
          simp only [hz, ↓reduceIte]
          have hr_le : -p.2 ≤ 1 := le_trans (neg_le_abs _) hp.1.2
          have hr_ge : 0 ≤ -p.2 := le_trans (abs_nonneg _) hp.2
          have ht0 : (-p.2 + p.2) / (8 * -p.2) = 0 := by field_simp; ring
          have ht1 : (7 * -p.2 + -p.2) / (8 * -p.2) = 1 := by field_simp; ring
          rw [ht0, ht1]
          exact hPer_H (1 - -p.2) ⟨by linarith, by linarith⟩
      · rw [ite_eq_right hE]
        by_cases hN : |p.1| ≤ p.2
        · rw [ite_eq_left hN]
          have hp2 : p.2 = 0 := le_antisymm
            (by linarith [abs_nonneg p.1, hp.2]) (le_trans (abs_nonneg _) hN)
          dsimp only [g_N, g_S]
          simp [hp2]
        · rw [ite_eq_right hN]
          by_cases hW : |p.2| ≤ -p.1
          · rw [ite_eq_left hW]
            have heq : -p.1 = -p.2 := le_antisymm
              (by linarith [neg_le_abs p.1, hp.2]) (by linarith [neg_le_abs p.2, hW])
            dsimp only [g_W, g_S, θ_W, θ_S]
            have hp12 : p.1 = p.2 := by linarith
            rw [hp12]
            by_cases hz : -p.2 = 0
            · simp [hz]
            · have hp2_ne : p.2 ≠ 0 := neg_ne_zero.mp hz
              simp only [hz, ↓reduceIte]
              congr 1; ext <;> [rfl; (field_simp; ring)]
          · rw [ite_eq_right hW]

    have hCont_fraw : ContinuousOn f_raw (closedSquare2 1) := by
      rw [hCoverSq]
      exact ((hCont_gE.congr hEq_E).union_of_isClosed (hCont_gN.congr hEq_N) hCl_E hCl_N).union_of_isClosed
        ((hCont_gW.congr hEq_W).union_of_isClosed (hCont_gS.congr hEq_S) hCl_W hCl_S)
        (hCl_E.union hCl_N) (hCl_W.union hCl_S)

    have hMaps_fraw : Set.MapsTo f_raw (closedSquare2 1) C₀ := by
      intro p hp
      rw [hCoverSq] at hp
      rcases hp with (hpE | hpN) | (hpW | hpS)
      · rw [hEq_E hpE]; exact hMaps_gE hpE
      · rw [hEq_N hpN]; exact hMaps_gN hpN
      · rw [hEq_W hpW]; exact hMaps_gW hpW
      · rw [hEq_S hpS]; exact hMaps_gS hpS

    refine ⟨f_raw, hCont_fraw, hMaps_fraw, ?_, ?_⟩
    · intro p hp hmax
      have hp_u : p ∈ (T_E ∪ T_N) ∪ (T_W ∪ T_S) := hCoverSq ▸ hp
      rcases hp_u with (hpE | hpN) | (hpW | hpS)
      · have hr1 : p.1 = 1 := le_antisymm (le_trans (le_abs_self _) hp.1)
          (by rw [← hmax]; exact max_le (abs_le.mpr ⟨by linarith [abs_nonneg p.2, hpE.2], le_rfl⟩) hpE.2)
        have hne : p.1 ≠ 0 := by linarith
        refine ⟨θ_E p, hθE_mem p hpE hne, ?_⟩
        rw [hEq_E hpE]
        dsimp only [g_E]
        simp only [hr1, one_ne_zero, ↓reduceIte, sub_self]
        exact (hEnd_H (θ_E p) (hθE_mem p hpE hne)).1
      · have hr1 : p.2 = 1 := le_antisymm (le_trans (le_abs_self _) hp.2)
          (by rw [← hmax]; exact max_le hpN.2 (abs_le.mpr ⟨by linarith [abs_nonneg p.1, hpN.2], le_rfl⟩))
        have hne : p.2 ≠ 0 := by linarith
        refine ⟨θ_N p, hθN_mem p hpN hne, ?_⟩
        rw [hEq_N hpN]
        dsimp only [g_N]
        simp only [hr1, one_ne_zero, ↓reduceIte, sub_self]
        exact (hEnd_H (θ_N p) (hθN_mem p hpN hne)).1
      · have hr1 : -p.1 = 1 := le_antisymm (le_trans (neg_le_abs _) hp.1)
          (by rw [← hmax]; exact max_le (abs_le.mpr ⟨by linarith, by linarith [abs_nonneg p.2, hpW.2]⟩) hpW.2)
        have hne : -p.1 ≠ 0 := by linarith
        refine ⟨θ_W p, hθW_mem p hpW hne, ?_⟩
        rw [hEq_W hpW]
        dsimp only [g_W]
        simp only [hr1, one_ne_zero, ↓reduceIte, sub_self]
        exact (hEnd_H (θ_W p) (hθW_mem p hpW hne)).1
      · have hr1 : -p.2 = 1 := le_antisymm (le_trans (neg_le_abs _) hp.2)
          (by rw [← hmax]; exact max_le hpS.2 (abs_le.mpr ⟨by linarith, by linarith [abs_nonneg p.1, hpS.2]⟩))
        have hne : -p.2 ≠ 0 := by linarith
        refine ⟨θ_S p, hθS_mem p hpS hne, ?_⟩
        rw [hEq_S hpS]
        dsimp only [g_S]
        simp only [hr1, one_ne_zero, ↓reduceIte, sub_self]
        exact (hEnd_H (θ_S p) (hθS_mem p hpS hne)).1
    · intro t ht
      rcases lt_or_eq_of_le ht.2 with ht_lt | rfl
      · have hdiv : (8 * t) / (8 * (1 : ℝ)) = t := by ring
        have hfl : Int.floor t = 0 := by
          rw [Int.floor_eq_iff]
          exact ⟨by norm_num; exact ht.1, by norm_num; exact ht_lt⟩
        have hparam : sqPerimParam 1 (8 * t) =
            if 8 * t < 2 then (1, -1 + 8 * t)
            else if 8 * t < 4 then (3 - 8 * t, 1)
            else if 8 * t < 6 then (-1, 5 - 8 * t)
            else (-7 + 8 * t, -1) := by
          unfold sqPerimParam
          rw [ite_eq_right (by norm_num : ¬ ((1 : ℝ) ≤ 0))]
          dsimp only
          rw [hdiv, hfl]
          norm_num
        rw [hparam]
        split_ifs with h2 h4 h6
        · have habs : |-1 + 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith⟩
          have hpE : ((1 : ℝ), -1 + 8 * t) ∈ T_E := ⟨⟨by norm_num, habs⟩, habs⟩
          refine ⟨hpE.1, by rw [abs_one, max_eq_left habs], ?_⟩
          rw [hEq_E hpE]
          dsimp only [g_E, θ_E]
          simp only [one_ne_zero, ↓reduceIte, sub_self]
          have hθ : (1 + (-1 + 8 * t)) / (8 * 1) = t := by ring
          rw [hθ, (hEnd_H t ht).1]
        · have habs : |3 - 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          have hpN : (3 - 8 * t, (1 : ℝ)) ∈ T_N := ⟨⟨habs, by norm_num⟩, habs⟩
          refine ⟨hpN.1, by rw [abs_one, max_eq_right habs], ?_⟩
          rw [hEq_N hpN]
          dsimp only [g_N, θ_N]
          simp only [one_ne_zero, ↓reduceIte, sub_self]
          have hθ : (3 * 1 - (3 - 8 * t)) / (8 * 1) = t := by ring
          rw [hθ, (hEnd_H t ht).1]
        · have habs : |5 - 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          have hpW : ((-1 : ℝ), 5 - 8 * t) ∈ T_W := ⟨⟨by norm_num, habs⟩, by norm_num; exact habs⟩
          refine ⟨hpW.1, by rw [abs_neg, abs_one, max_eq_left habs], ?_⟩
          rw [hEq_W hpW]
          dsimp only [g_W, θ_W]
          have hneg1 : -(-1 : ℝ) = 1 := by norm_num
          simp only [hneg1, one_ne_zero, ↓reduceIte, sub_self]
          have hθ : (5 * 1 - (5 - 8 * t)) / (8 * 1) = t := by ring
          rw [hθ, (hEnd_H t ht).1]
        · have habs : |-7 + 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          have hpS : (-7 + 8 * t, (-1 : ℝ)) ∈ T_S := ⟨⟨habs, by norm_num⟩, by norm_num; exact habs⟩
          refine ⟨hpS.1, by rw [abs_neg, abs_one, max_eq_right habs], ?_⟩
          rw [hEq_S hpS]
          dsimp only [g_S, θ_S]
          have hneg1 : -(-1 : ℝ) = 1 := by norm_num
          simp only [hneg1, one_ne_zero, ↓reduceIte, sub_self]
          have hθ : (7 * 1 + (-7 + 8 * t)) / (8 * 1) = t := by ring
          rw [hθ, (hEnd_H t ht).1]
      · have hparam1 : sqPerimParam 1 (8 * 1) = (1, -1) := by
          unfold sqPerimParam
          norm_num
        rw [hparam1]
        have hpE : ((1 : ℝ), (-1 : ℝ)) ∈ T_E := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
        refine ⟨hpE.1, by norm_num, ?_⟩
        rw [hEq_E hpE]
        dsimp only [g_E, θ_E]
        norm_num
        rw [(hEnd_H 0 h0_Icc).1, hClosed_γ]

  
  have hComp_simp : ∀ s : Finset (Fin K₀.n), IsCompact (simplexCarrier K₀.n s) := by
    intro s
    have hCl1 : IsClosed {w : Fin K₀.n → ℝ | ∀ i : Fin K₀.n, 0 ≤ w i} := by
      have hEq : {w : Fin K₀.n → ℝ | ∀ i : Fin K₀.n, 0 ≤ w i} =
          ⋂ i : Fin K₀.n, {w : Fin K₀.n → ℝ | 0 ≤ w i} := by ext w; simp
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have hCl2 : IsClosed {w : Fin K₀.n → ℝ | ∑ i : Fin K₀.n, w i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    have hCl3 : IsClosed {w : Fin K₀.n → ℝ | ∀ i : Fin K₀.n, i ∉ s → w i = 0} := by
      have hEq : {w : Fin K₀.n → ℝ | ∀ i : Fin K₀.n, i ∉ s → w i = 0} =
          ⋂ i : Fin K₀.n, {w : Fin K₀.n → ℝ | i ∉ s → w i = 0} := by ext w; simp
      rw [hEq]
      refine isClosed_iInter fun i => ?_
      by_cases hi : i ∈ s
      · have hUniv : {w : Fin K₀.n → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [hi]
        rw [hUniv]; exact isClosed_univ
      · have hZero : {w : Fin K₀.n → ℝ | i ∉ s → w i = 0} = {w : Fin K₀.n → ℝ | w i = 0} := by
          ext w; simp [hi]
        rw [hZero]; exact isClosed_eq (continuous_apply i) continuous_const
    have hCl : IsClosed (simplexCarrier K₀.n s) := by
      have hEq : simplexCarrier K₀.n s =
          {w | ∀ i, 0 ≤ w i} ∩ ({w | ∑ i, w i = 1} ∩ {w | ∀ i, i ∉ s → w i = 0}) := rfl
      rw [hEq]
      exact hCl1.inter (hCl2.inter hCl3)
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin K₀.n => (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1))) hCl ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    rw [← hw.2.1]
    exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)

  have hComp_list : ∀ L : List (Finset (Fin K₀.n)),
      IsCompact {w : Fin K₀.n → ℝ | ∃ s ∈ L, w ∈ simplexCarrier K₀.n s} := by
    intro L
    induction L with
    | nil =>
      have hEmpty : {w : Fin K₀.n → ℝ | ∃ s ∈ ([] : List (Finset (Fin K₀.n))),
          w ∈ simplexCarrier K₀.n s} = ∅ := by ext w; simp
      rw [hEmpty]; exact isCompact_empty
    | cons s rest ih =>
      have hUnion : {w : Fin K₀.n → ℝ | ∃ s' ∈ s :: rest,
          w ∈ simplexCarrier K₀.n s'} =
          simplexCarrier K₀.n s ∪
          {w : Fin K₀.n → ℝ | ∃ s' ∈ rest, w ∈ simplexCarrier K₀.n s'} := by
        ext w; simp [List.mem_cons, exists_eq_or_imp]
      rw [hUnion]
      exact (hComp_simp s).union ih

  have hComp_carrier : IsCompact K₀.carrier := by
    have hEq : K₀.carrier =
        {w : Fin K₀.n → ℝ | ∃ s ∈ K₀.tets.map tetFinset, w ∈ simplexCarrier K₀.n s} := by
      ext w
      change (∃ t ∈ K₀.tets, w ∈ simplexCarrier K₀.n (tetFinset t)) ↔
        (∃ s ∈ K₀.tets.map tetFinset, w ∈ simplexCarrier K₀.n s)
      simp
    rw [hEq]
    exact hComp_list (K₀.tets.map tetFinset)

  have hComp_bdryCarrier : IsCompact K₀.bdryCarrier := by
    have hEq : K₀.bdryCarrier =
        {w : Fin K₀.n → ℝ | ∃ f_b ∈ K₀.oldBdry, w ∈ simplexCarrier K₀.n f_b} := by
      ext w
      change (∃ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b ∧ w ∈ simplexCarrier K₀.n f_b) ↔
        (∃ f_b ∈ K₀.oldBdry, w ∈ simplexCarrier K₀.n f_b)
      constructor
      · rintro ⟨f_b, hf_b, hw⟩
        exact ⟨f_b, (hOldBdry f_b).mpr hf_b, hw⟩
      · rintro ⟨f_b, hf_old, hw⟩
        exact ⟨f_b, (hOldBdry f_b).mp hf_old, hw⟩
    rw [hEq]
    exact hComp_list K₀.oldBdry

  have hExTet : ∀ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b →
      ∃ t ∈ K₀.tets, f_b ⊆ tetFinset t := by
    intro f_b hf
    cases hL : K₀.tets.filter (fun t => decide (f_b ⊆ tetFinset t)) with
    | nil =>
      have hlen := hf.2; rw [hL] at hlen; simp at hlen
    | cons t rest =>
      have ht_mem : t ∈ K₀.tets.filter (fun t => decide (f_b ⊆ tetFinset t)) := by
        rw [hL]; exact List.mem_cons_self
      rw [List.mem_filter] at ht_mem
      exact ⟨t, ht_mem.1, of_decide_eq_true ht_mem.2⟩

  have hBdrySub : K₀.bdryCarrier ⊆ K₀.carrier := by
    rintro w ⟨f_b, hf_b, hw_fb⟩
    obtain ⟨t, ht, hf_sub⟩ := hExTet f_b hf_b
    exact ⟨t, ht, hw_fb.1, hw_fb.2.1, fun i hi => hw_fb.2.2 i (fun h => hi (hf_sub h))⟩

  have hImgBdry_K₀ : K₀.baseMap '' K₀.bdryCarrier = C₀ ∩ M.bdryCarrier := by
    ext y
    constructor
    · rintro ⟨w, hw_bdry, rfl⟩
      have hw_car : w ∈ K₀.carrier := hBdrySub hw_bdry
      refine ⟨?_, (hBdryIff w hw_car).mpr hw_bdry⟩
      rw [← hImg_K₀]
      exact Set.mem_image_of_mem _ hw_car
    · rintro ⟨hy_C₀, hy_bdry⟩
      rw [← hImg_K₀] at hy_C₀
      rcases hy_C₀ with ⟨w, hw_car, rfl⟩
      exact ⟨w, (hBdryIff w hw_car).mp hy_bdry, rfl⟩

  have hCont_base : Continuous K₀.baseMap := by
    unfold ZHLoopMan3.baseMap
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

  have hComp_bdry : IsCompact (C₀ ∩ M.bdryCarrier) := by
    rw [← hImgBdry_K₀]
    exact hComp_bdryCarrier.image hCont_base

  let U : Fin K₀.n → Set (Fin M.n → ℝ) := fun v =>
    (K₀.baseMap '' (K₀.carrier ∩ {w : Fin K₀.n → ℝ | w v = 0}))ᶜ
  have hOpen_U : ∀ v : Fin K₀.n, IsOpen (U v) := fun v =>
    isOpen_compl_iff.mpr
      (((hComp_carrier.inter_right (isClosed_eq (continuous_apply v) continuous_const)).image
        hCont_base).isClosed)

  have hStar_iff : ∀ w ∈ K₀.carrier, ∀ v : Fin K₀.n, K₀.baseMap w ∈ U v ↔ 0 < w v := by
    intro w hw_car v
    rcases hw_car with ⟨t_w, ht_w, hw⟩
    have hw_car' : w ∈ K₀.carrier := ⟨t_w, ht_w, hw⟩
    constructor
    · intro hU
      have hne : w v ≠ 0 := fun hz =>
        hU ⟨w, ⟨hw_car', hz⟩, rfl⟩
      exact lt_of_le_of_ne (hw.1 v) (Ne.symm hne)
    · rintro hpos ⟨w', ⟨hw'_car, hw'_z⟩, hEq_base⟩
      have heq : w' = w := hInj_K₀ hw'_car hw_car' hEq_base
      have hz : w v = 0 := heq ▸ hw'_z
      linarith

  have hExistsPosWeight : ∀ {s : Finset (Fin K₀.n)} {w : Fin K₀.n → ℝ},
      w ∈ simplexCarrier K₀.n s → ∃ v ∈ s, 0 < w v := by
    intro s w hw
    by_contra hnone
    push Not at hnone
    have hall0 : ∀ i : Fin K₀.n, w i = 0 := by
      intro i
      by_cases hi : i ∈ s
      · exact le_antisymm (hnone i hi) (hw.1 i)
      · exact hw.2.2 i hi
    have hsum0 : ∑ i : Fin K₀.n, w i = 0 := Finset.sum_eq_zero fun i _ => hall0 i
    linarith [hw.2.1]

  let bdryVerts : Finset (Fin K₀.n) :=
    Finset.univ.filter (fun v : Fin K₀.n => ∃ f_b ∈ K₀.oldBdry, v ∈ f_b)

  have hCover_C₀ : C₀ ⊆ ⋃ v : Fin K₀.n, U v := by
    intro y hy
    rw [← hImg_K₀] at hy
    rcases hy with ⟨w, hw_car, rfl⟩
    rcases hw_car with ⟨t, ht, hw⟩
    obtain ⟨v, _, hv_pos⟩ := hExistsPosWeight hw
    exact Set.mem_iUnion.mpr ⟨v, (hStar_iff w ⟨t, ht, hw⟩ v).mpr hv_pos⟩

  have hCover_bdry : C₀ ∩ M.bdryCarrier ⊆ ⋃ v : bdryVerts, U v.1 := by
    intro y hy
    rw [← hImgBdry_K₀] at hy
    rcases hy with ⟨w, ⟨f_b, hf_b, hw_fb⟩, rfl⟩
    have hf_old : f_b ∈ K₀.oldBdry := (hOldBdry f_b).mpr hf_b
    obtain ⟨v, hv_fb, hv_pos⟩ := hExistsPosWeight hw_fb
    have hv_bv : v ∈ bdryVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ v, f_b, hf_old, hv_fb⟩
    exact Set.mem_iUnion.mpr ⟨⟨v, hv_bv⟩,
      (hStar_iff w (hBdrySub ⟨f_b, hf_b, hw_fb⟩) v).mpr hv_pos⟩

  have hConvLin : ∀ (s : Finset (Fin K₀.n)) (w₁ w₂ : Fin K₀.n → ℝ) (α : ℝ),
      w₁ ∈ simplexCarrier K₀.n s → w₂ ∈ simplexCarrier K₀.n s → α ∈ Set.Icc (0 : ℝ) 1 →
      (1 - α) • w₁ + α • w₂ ∈ simplexCarrier K₀.n s ∧
      K₀.baseMap ((1 - α) • w₁ + α • w₂) = (1 - α) • K₀.baseMap w₁ + α • K₀.baseMap w₂ := by
    intro s w₁ w₂ α hw₁ hw₂ hα
    have hα0 : 0 ≤ α := hα.1
    have h1α0 : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      change 0 ≤ (1 - α) * w₁ i + α * w₂ i
      exact add_nonneg (mul_nonneg h1α0 (hw₁.1 i)) (mul_nonneg hα0 (hw₂.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        hw₁.2.1, hw₂.2.1]
      ring
    · intro i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw₁.2.2 i hi, hw₂.2.2 i hi, mul_zero,
        add_zero]
    · ext j
      simp only [ZHLoopMan3.baseMap, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]

  have hTetBall : ∀ t ∈ K₀.tets, ∀ v ∈ tetFinset t, ∀ w ∈ simplexCarrier K₀.n (tetFinset t),
      ‖K₀.baseMap w - K₀.baseVert v‖ < ε_B / 4 := by
    intro t ht v hv w hw
    have hbase_sub : K₀.baseMap w = ∑ i ∈ tetFinset t, w i • K₀.baseVert i := by
      unfold ZHLoopMan3.baseMap
      exact (Finset.sum_subset (Finset.subset_univ _)
        (fun i _ hi => by rw [hw.2.2 i hi, zero_smul])).symm
    have hsum_w : ∑ i ∈ tetFinset t, w i = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)]
      exact hw.2.1
    have hdiff : K₀.baseMap w - K₀.baseVert v =
        ∑ i ∈ tetFinset t, w i • (K₀.baseVert i - K₀.baseVert v) := by
      rw [hbase_sub]
      conv_lhs => rw [← one_smul ℝ (K₀.baseVert v), ← hsum_w, Finset.sum_smul]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => (smul_sub (w i) (K₀.baseVert i) (K₀.baseVert v)).symm
    rw [hdiff]
    obtain ⟨i₀, hi₀_tet, hi₀_pos⟩ := hExistsPosWeight hw
    calc ‖∑ i ∈ tetFinset t, w i • (K₀.baseVert i - K₀.baseVert v)‖
        ≤ ∑ i ∈ tetFinset t, ‖w i • (K₀.baseVert i - K₀.baseVert v)‖ := norm_sum_le _ _
      _ = ∑ i ∈ tetFinset t, w i * ‖K₀.baseVert i - K₀.baseVert v‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_smul, Real.norm_of_nonneg (hw.1 i)]
      _ < ∑ i ∈ tetFinset t, w i * (ε_B / 4) := by
          refine Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left
            (le_of_lt (hMesh_K₀ t ht i hi v hv)) (hw.1 i)) ⟨i₀, hi₀_tet, ?_⟩
          exact mul_lt_mul_of_pos_left (hMesh_K₀ t ht i₀ hi₀_tet v hv) hi₀_pos
      _ = (∑ i ∈ tetFinset t, w i) * (ε_B / 4) := (Finset.sum_mul _ _ _).symm
      _ = ε_B / 4 := by rw [hsum_w, one_mul]

  have hTwoHop : ∀ (v : Fin K₀.n) (y : Fin M.n → ℝ), y ∈ C₀ → y ∈ U v →
      ∀ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b → v ∈ f_b →
      ∀ z ∈ K₀.baseMap '' (simplexCarrier K₀.n f_b), dist z y < ε_B / 2 := by
    intro v y hy_C₀ hy_U f_b hf_b hv_fb z hz
    rw [← hImg_K₀] at hy_C₀
    rcases hy_C₀ with ⟨w₁, hw₁_car, rfl⟩
    have hw₁_pos : 0 < w₁ v := (hStar_iff w₁ hw₁_car v).mp hy_U
    rcases hw₁_car with ⟨t₁, ht₁, hw₁⟩
    have hv_t₁ : v ∈ tetFinset t₁ := by
      by_contra hnv
      linarith [hw₁.2.2 v hnv]
    have hd₁ : dist (K₀.baseVert v) (K₀.baseMap w₁) < ε_B / 4 := by
      rw [dist_comm, dist_eq_norm]
      exact hTetBall t₁ ht₁ v hv_t₁ w₁ hw₁
    obtain ⟨t₂, ht₂, hf_sub₂⟩ := hExTet f_b hf_b
    rcases hz with ⟨w₂, hw₂_fb, rfl⟩
    have hw₂_tet : w₂ ∈ simplexCarrier K₀.n (tetFinset t₂) :=
      ⟨hw₂_fb.1, hw₂_fb.2.1, fun i hi => hw₂_fb.2.2 i (fun h => hi (hf_sub₂ h))⟩
    have hd₂ : dist (K₀.baseMap w₂) (K₀.baseVert v) < ε_B / 4 := by
      rw [dist_eq_norm]
      exact hTetBall t₂ ht₂ v (hf_sub₂ hv_fb) w₂ hw₂_tet
    linarith [dist_triangle (K₀.baseMap w₂) (K₀.baseVert v) (K₀.baseMap w₁)]

  
  obtain ⟨f_raw, hCont_fraw, hMaps_fraw, hBdry_fraw, hPerim_fraw⟩ := hStep1
  obtain ⟨lam_int, hlam_int, hLeb_int⟩ :=
    lebesgue_number_lemma_of_metric hComp_C₀ hOpen_U hCover_C₀
  obtain ⟨lam_bdry, hlam_bdry, hLeb_bdry⟩ :=
    lebesgue_number_lemma_of_metric hComp_bdry
      (fun v : bdryVerts => hOpen_U v.1) hCover_bdry
  let lam_star : ℝ := min lam_int lam_bdry
  have hlam_star : 0 < lam_star := lt_min hlam_int hlam_bdry

  have hComp_sq : IsCompact (closedSquare2 1) := by
    have hEq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
      ext p
      simp only [closedSquare2, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, abs_le]
    rw [hEq]
    exact isCompact_Icc.prod isCompact_Icc

  obtain ⟨δ_sq, hδ_sq, hUC_fraw⟩ :=
    Metric.uniformContinuousOn_iff.mp
      (hComp_sq.uniformContinuousOn_of_continuous hCont_fraw) lam_star hlam_star

  let m : ℕ := Nat.ceil (2 / δ_sq) + 1
  have hm : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hInv_lt_δ : 1 / (m : ℝ) < δ_sq := by
    have hle_ceil : 2 / δ_sq ≤ (Nat.ceil (2 / δ_sq) : ℝ) := Nat.le_ceil _
    have hm_cast : (m : ℝ) = (Nat.ceil (2 / δ_sq) : ℝ) + 1 := by simp [m]
    have hlt_m : 2 / δ_sq < (m : ℝ) := by linarith
    have hmul : 2 < (m : ℝ) * δ_sq := (div_lt_iff₀ hδ_sq).mp hlt_m
    exact (div_lt_iff₀ hm_pos).mpr (by linarith)

  
  have hCoord_abs : ∀ k : ℕ, k ≤ 2 * m → |-1 + (k : ℝ) / (m : ℝ)| ≤ 1 := by
    intro k hk
    have hk_r : (k : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hk
    have h0 : 0 ≤ (k : ℝ) / (m : ℝ) := div_nonneg (Nat.cast_nonneg k) (le_of_lt hm_pos)
    have h2 : (k : ℝ) / (m : ℝ) ≤ 2 := (div_le_iff₀ hm_pos).mpr (by linarith)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

  have hCoord_end : ∀ k : ℕ, (k = 0 ∨ k = 2 * m) → |-1 + (k : ℝ) / (m : ℝ)| = 1 := by
    rintro k (rfl | rfl)
    · simp
    · have h2 : ((2 * m : ℕ) : ℝ) / (m : ℝ) = 2 := by
        push_cast; field_simp
      rw [h2]; norm_num

  have hGridSq : ∀ u : GridVert m, gridVertNom2D m u ∈ closedSquare2 1 := fun u =>
    ⟨hCoord_abs u.1.val (by omega), hCoord_abs u.2.val (by omega)⟩

  have hGridBdryMax : ∀ u : GridVert m, isGridBdryVert m u →
      max (|(gridVertNom2D m u).1|) (|(gridVertNom2D m u).2|) = 1 := by
    intro u hb
    have hsq := hGridSq u
    rcases hb with h1 | h1 | h2 | h2
    · have ha : |(gridVertNom2D m u).1| = 1 := hCoord_end u.1.val (Or.inl h1)
      rw [ha, max_eq_left hsq.2]
    · have ha : |(gridVertNom2D m u).1| = 1 := hCoord_end u.1.val (Or.inr h1)
      rw [ha, max_eq_left hsq.2]
    · have ha : |(gridVertNom2D m u).2| = 1 := hCoord_end u.2.val (Or.inl h2)
      rw [ha, max_eq_right hsq.1]
    · have ha : |(gridVertNom2D m u).2| = 1 := hCoord_end u.2.val (Or.inr h2)
      rw [ha, max_eq_right hsq.1]

  have hGridStepDist : ∀ u v : GridVert m,
      |(u.1.val : ℝ) - (v.1.val : ℝ)| ≤ 1 →
      |(u.2.val : ℝ) - (v.2.val : ℝ)| ≤ 1 →
      dist (gridVertNom2D m u) (gridVertNom2D m v) ≤ 1 / (m : ℝ) := by
    intro u v hdx hdy
    unfold gridVertNom2D
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hx : |(-1 + (u.1.val : ℝ) / (m : ℝ)) - (-1 + (v.1.val : ℝ) / (m : ℝ))| ≤ 1 / (m : ℝ) := by
      have hsub : (-1 + (u.1.val : ℝ) / (m : ℝ)) - (-1 + (v.1.val : ℝ) / (m : ℝ)) =
          ((u.1.val : ℝ) - (v.1.val : ℝ)) / (m : ℝ) := by ring
      rw [hsub, abs_div, abs_of_pos hm_pos]
      exact div_le_div_of_nonneg_right hdx (le_of_lt hm_pos)
    have hy : |(-1 + (u.2.val : ℝ) / (m : ℝ)) - (-1 + (v.2.val : ℝ) / (m : ℝ))| ≤ 1 / (m : ℝ) := by
      have hsub : (-1 + (u.2.val : ℝ) / (m : ℝ)) - (-1 + (v.2.val : ℝ) / (m : ℝ)) =
          ((u.2.val : ℝ) - (v.2.val : ℝ)) / (m : ℝ) := by ring
      rw [hsub, abs_div, abs_of_pos hm_pos]
      exact div_le_div_of_nonneg_right hdy (le_of_lt hm_pos)
    exact max_le hx hy

  have hClamp1D : ∀ x : ℝ, |x| ≤ 1 →
      let u : ℝ := (m : ℝ) * (x + 1)
      let i : ℕ := min (2 * m - 1) (Int.floor u).toNat
      let t : ℝ := u - (i : ℝ)
      i ≤ 2 * m - 1 ∧
      0 ≤ t ∧ t ≤ 1 ∧
      |x - (-1 + (i : ℝ) / (m : ℝ))| ≤ 1 / (m : ℝ) ∧
      |x - (-1 + ((i + 1 : ℕ) : ℝ) / (m : ℝ))| ≤ 1 / (m : ℝ) ∧
      (x = -1 → i = 0 ∧ t = 0) ∧
      (x = 1 → i = 2 * m - 1 ∧ t = 1) := by
    intro x hx
    dsimp only
    rcases abs_le.mp hx with ⟨hx_lo, hx_hi⟩
    let u : ℝ := (m : ℝ) * (x + 1)
    let i : ℕ := min (2 * m - 1) (Int.floor u).toNat
    let t : ℝ := u - (i : ℝ)
    have hu0 : 0 ≤ u := mul_nonneg (le_of_lt hm_pos) (by linarith)
    have hu2m : u ≤ 2 * (m : ℝ) := by dsimp only [u]; nlinarith
    have hfl_nonneg : 0 ≤ Int.floor u := Int.floor_nonneg.mpr hu0
    have htoNat_z : ((Int.floor u).toNat : ℤ) = Int.floor u := Int.toNat_of_nonneg hfl_nonneg
    have htoNat_r : ((Int.floor u).toNat : ℝ) = (Int.floor u : ℝ) := by exact_mod_cast htoNat_z
    have hfl_le_u : (Int.floor u : ℝ) ≤ u := Int.floor_le u
    have htoNat_le_2m : (Int.floor u).toNat ≤ 2 * m := by
      have hr : ((Int.floor u).toNat : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
        rw [htoNat_r]; push_cast; linarith
      exact_mod_cast hr
    have hi_le : i ≤ 2 * m - 1 := Nat.min_le_left _ _
    have ht_bounds : 0 ≤ t ∧ t ≤ 1 := by
      by_cases hle : (Int.floor u).toNat ≤ 2 * m - 1
      · have hi_eq : i = (Int.floor u).toNat := Nat.min_eq_right hle
        have hi_r : (i : ℝ) = (Int.floor u : ℝ) := by rw [hi_eq, htoNat_r]
        dsimp only [t]
        rw [hi_r]
        exact ⟨by linarith, le_of_lt (by linarith [Int.lt_floor_add_one u])⟩
      · have h2m_eq : (Int.floor u).toNat = 2 * m := by omega
        have hu_eq : u = 2 * (m : ℝ) := by
          have hge : 2 * (m : ℝ) ≤ (Int.floor u : ℝ) := by
            rw [← htoNat_r, h2m_eq]; push_cast; rfl
          linarith
        have hi_eq : i = 2 * m - 1 := Nat.min_eq_left (by omega)
        have hi_r : (i : ℝ) = 2 * (m : ℝ) - 1 := by
          rw [hi_eq, Nat.cast_sub (by omega)]; push_cast; rfl
        dsimp only [t]
        rw [hu_eq, hi_r]
        exact ⟨by norm_num, by norm_num⟩
    have hx_eq : x = -1 + ((i : ℝ) + t) / (m : ℝ) := by
      have hu_def : u = (m : ℝ) * (x + 1) := rfl
      have ht_def : (i : ℝ) + t = u := by dsimp only [t]; ring
      rw [ht_def, hu_def, mul_div_cancel_left₀ _ hm_ne]
      ring
    have hd0 : |x - (-1 + (i : ℝ) / (m : ℝ))| ≤ 1 / (m : ℝ) := by
      have hsub : x - (-1 + (i : ℝ) / (m : ℝ)) = t / (m : ℝ) := by rw [hx_eq]; ring
      rw [hsub, abs_div, abs_of_nonneg ht_bounds.1, abs_of_pos hm_pos]
      exact div_le_div_of_nonneg_right ht_bounds.2 (le_of_lt hm_pos)
    have hd1 : |x - (-1 + ((i + 1 : ℕ) : ℝ) / (m : ℝ))| ≤ 1 / (m : ℝ) := by
      have hsub : x - (-1 + ((i + 1 : ℕ) : ℝ) / (m : ℝ)) = -(1 - t) / (m : ℝ) := by
        rw [hx_eq]; push_cast; ring
      rw [hsub, abs_div, abs_neg, abs_of_nonneg (by linarith [ht_bounds.2]), abs_of_pos hm_pos]
      exact div_le_div_of_nonneg_right (by linarith [ht_bounds.1]) (le_of_lt hm_pos)
    refine ⟨hi_le, ht_bounds.1, ht_bounds.2, hd0, hd1, ?_, ?_⟩
    · intro hxm1
      have hu_z : u = 0 := by dsimp only [u]; rw [hxm1]; ring
      have hi_z : i = 0 := by simp [i, hu_z]
      refine ⟨hi_z, ?_⟩
      show u - (i : ℝ) = 0
      rw [hu_z, hi_z]; norm_num
    · intro hx1
      have hu_2m : u = ((2 * m : ℕ) : ℝ) := by
        dsimp only [u]; rw [hx1]; push_cast; ring
      have hfl_2m : (Int.floor u).toNat = 2 * m := by
        rw [hu_2m, Int.floor_natCast]; rfl
      have hi_2m1 : i = 2 * m - 1 := by
        dsimp only [i]; rw [hfl_2m]; exact Nat.min_eq_left (by omega)
      refine ⟨hi_2m1, ?_⟩
      show u - (i : ℝ) = 1
      rw [hu_2m, hi_2m1, Nat.cast_sub (by omega)]
      push_cast; ring

  let twoPtBary : Fin K₀.n → Fin K₀.n → ℝ → (Fin K₀.n → ℝ) := fun a b α k =>
    (if k = a then 1 - α else 0) + (if k = b then α else 0)

  have hTwoPtCarrier : ∀ (a b : Fin K₀.n) (α : ℝ) (s : Finset (Fin K₀.n)),
      0 ≤ α → α ≤ 1 → a ∈ s → b ∈ s → twoPtBary a b α ∈ simplexCarrier K₀.n s := by
    intro a b α s hα0 hα1 ha hb
    refine ⟨?_, ?_, ?_⟩
    · intro k
      dsimp only [twoPtBary]
      refine add_nonneg ?_ ?_ <;> split_ifs <;> linarith
    · dsimp only [twoPtBary]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ a), ite_eq_left (Finset.mem_univ b)]
      ring
    · intro k hk
      have hka : k ≠ a := fun h => hk (h ▸ ha)
      have hkb : k ≠ b := fun h => hk (h ▸ hb)
      simp [twoPtBary, hka, hkb]

  have hBdryBarySupport : ∀ (f : GridVert m → Fin K₀.n) (p : ℝ × ℝ),
      p ∈ closedSquare2 1 → max (|p.1|) (|p.2|) = 1 →
      ∃ u₁ u₂ : GridVert m,
        isGridBdryVert m u₁ ∧ isGridBdryVert m u₂ ∧
        dist p (gridVertNom2D m u₁) ≤ 1 / (m : ℝ) ∧
        dist p (gridVertNom2D m u₂) ≤ 1 / (m : ℝ) ∧
        ∀ s : Finset (Fin K₀.n), f u₁ ∈ s → f u₂ ∈ s →
          gridDiskBary m f p ∈ simplexCarrier K₀.n s := by
    intro f p hp hmax
    obtain ⟨hix_le, htx0, htx1, hdx0, hdx1, hx_m1, hx_p1⟩ := hClamp1D p.1 hp.1
    obtain ⟨hiy_le, hty0, hty1, hdy0, hdy1, hy_m1, hy_p1⟩ := hClamp1D p.2 hp.2
    let ux : ℝ := (m : ℝ) * (p.1 + 1)
    let uy : ℝ := (m : ℝ) * (p.2 + 1)
    let ix : ℕ := min (2 * m - 1) (Int.floor ux).toNat
    let iy : ℕ := min (2 * m - 1) (Int.floor uy).toNat
    let tx : ℝ := ux - (ix : ℝ)
    let ty : ℝ := uy - (iy : ℝ)
    have hix0 : ix < 2 * m + 1 := by omega
    have hix1 : ix + 1 < 2 * m + 1 := by omega
    have hiy0 : iy < 2 * m + 1 := by omega
    have hiy1 : iy + 1 < 2 * m + 1 := by omega
    let v00 : GridVert m := (⟨ix, hix0⟩, ⟨iy, hiy0⟩)
    let v10 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy, hiy0⟩)
    let v01 : GridVert m := (⟨ix, hix0⟩, ⟨iy + 1, hiy1⟩)
    let v11 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy + 1, hiy1⟩)
    have hd_v00 : dist p (gridVertNom2D m v00) ≤ 1 / (m : ℝ) := by
      unfold gridVertNom2D; rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_le hdx0 hdy0
    have hd_v10 : dist p (gridVertNom2D m v10) ≤ 1 / (m : ℝ) := by
      unfold gridVertNom2D; rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_le hdx1 hdy0
    have hd_v01 : dist p (gridVertNom2D m v01) ≤ 1 / (m : ℝ) := by
      unfold gridVertNom2D; rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_le hdx0 hdy1
    have hd_v11 : dist p (gridVertNom2D m v11) ≤ 1 / (m : ℝ) := by
      unfold gridVertNom2D; rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_le hdx1 hdy1
    have hBaryUnfold : gridDiskBary m f p =
        if ty ≤ tx then
          fun k => (if k = f v00 then 1 - tx else 0) +
            (if k = f v10 then tx - ty else 0) + (if k = f v11 then ty else 0)
        else
          fun k => (if k = f v00 then 1 - ty else 0) +
            (if k = f v01 then ty - tx else 0) + (if k = f v11 then tx else 0) := by
      unfold gridDiskBary
      rw [dite_eq_left hm]
    rcases max_eq_iff.mp hmax with ⟨hp1_abs, _⟩ | ⟨hp2_abs, _⟩
    · rcases eq_or_eq_neg_of_abs_eq hp1_abs with hp1 | hp1
      · obtain ⟨hix_eq, htx_eq⟩ := hx_p1 hp1
        have hix_val : ix = 2 * m - 1 := hix_eq
        have htx_val : tx = 1 := htx_eq
        have hix1_2m : ix + 1 = 2 * m := by omega
        refine ⟨v10, v11, Or.inr (Or.inl hix1_2m), Or.inr (Or.inl hix1_2m),
          hd_v10, hd_v11, ?_⟩
        intro s hs1 hs2
        have hEq : gridDiskBary m f p = twoPtBary (f v10) (f v11) ty := by
          rw [hBaryUnfold, ite_eq_left (show ty ≤ tx by linarith)]
          funext k
          dsimp only [twoPtBary]
          rw [htx_val]
          simp only [sub_self, ite_self, zero_add]
        rw [hEq]
        exact hTwoPtCarrier (f v10) (f v11) ty s hty0 hty1 hs1 hs2
      · obtain ⟨hix_eq, htx_eq⟩ := hx_m1 hp1
        have hix_val : ix = 0 := hix_eq
        have htx_val : tx = 0 := htx_eq
        refine ⟨v00, v01, Or.inl hix_val, Or.inl hix_val, hd_v00, hd_v01, ?_⟩
        intro s hs1 hs2
        have hEq : gridDiskBary m f p = twoPtBary (f v00) (f v01) ty := by
          rw [hBaryUnfold]
          split_ifs with hle
          · have hty_z : ty = 0 := le_antisymm (by linarith) hty0
            funext k; dsimp only [twoPtBary]; rw [htx_val, hty_z]; simp
          · funext k; dsimp only [twoPtBary]; rw [htx_val]; simp
        rw [hEq]
        exact hTwoPtCarrier (f v00) (f v01) ty s hty0 hty1 hs1 hs2
    · rcases eq_or_eq_neg_of_abs_eq hp2_abs with hp2 | hp2
      · obtain ⟨hiy_eq, hty_eq⟩ := hy_p1 hp2
        have hiy_val : iy = 2 * m - 1 := hiy_eq
        have hty_val : ty = 1 := hty_eq
        have hiy1_2m : iy + 1 = 2 * m := by omega
        refine ⟨v01, v11, Or.inr (Or.inr (Or.inr hiy1_2m)),
          Or.inr (Or.inr (Or.inr hiy1_2m)), hd_v01, hd_v11, ?_⟩
        intro s hs1 hs2
        have hEq : gridDiskBary m f p = twoPtBary (f v01) (f v11) tx := by
          rw [hBaryUnfold]
          split_ifs with hle
          · have htx_1 : tx = 1 := le_antisymm htx1 (by linarith)
            funext k; dsimp only [twoPtBary]; rw [htx_1, hty_val]; simp
          · funext k; dsimp only [twoPtBary]; rw [hty_val]; simp
        rw [hEq]
        exact hTwoPtCarrier (f v01) (f v11) tx s htx0 htx1 hs1 hs2
      · obtain ⟨hiy_eq, hty_eq⟩ := hy_m1 hp2
        have hiy_val : iy = 0 := hiy_eq
        have hty_val : ty = 0 := hty_eq
        refine ⟨v00, v10, Or.inr (Or.inr (Or.inl hiy_val)),
          Or.inr (Or.inr (Or.inl hiy_val)), hd_v00, hd_v10, ?_⟩
        intro s hs1 hs2
        have hEq : gridDiskBary m f p = twoPtBary (f v00) (f v10) tx := by
          rw [hBaryUnfold, ite_eq_left (show ty ≤ tx by linarith)]
          funext k; dsimp only [twoPtBary]; rw [hty_val]; simp
        rw [hEq]
        exact hTwoPtCarrier (f v00) (f v10) tx s htx0 htx1 hs1 hs2

  
  have hSegHomotopy : ∀ (X : Set (Fin M.n → ℝ)) (rim : ℝ → (Fin M.n → ℝ)),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ α ∈ Set.Icc (0 : ℝ) 1, (1 - α) • γ₀ t + α • rim t ∈ X) →
      ¬ IsZHNullhomotopicLoopIn X γ₀ →
      ¬ IsZHNullhomotopicLoopIn X rim := by
    rintro X rim hSeg hNotNull ⟨H_rim, q₀, hq₀_X, hCont_Hrim, hMaps_Hrim, hPer_Hrim, hEnd_Hrim⟩
    have hCont_rim : ContinuousOn rim (Set.Icc (0 : ℝ) 1) := by
      have hComp0 : ContinuousOn (fun t : ℝ => H_rim (0, t)) (Set.Icc (0 : ℝ) 1) :=
        hCont_Hrim.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun t ht => ⟨h0_Icc, ht⟩)
      exact hComp0.congr (fun t ht => (hEnd_Hrim t ht).1.symm)
    have hClosed_rim : rim 0 = rim 1 := by
      calc rim 0 = H_rim (0, 0) := (hEnd_Hrim 0 h0_Icc).1.symm
        _ = H_rim (0, 1) := hPer_Hrim 0 h0_Icc
        _ = rim 1 := (hEnd_Hrim 1 h1_Icc).1
    let F₁ : ℝ × ℝ → (Fin M.n → ℝ) := fun p => (1 - 2 * p.1) • γ₀ p.2 + (2 * p.1) • rim p.2
    let F₂ : ℝ × ℝ → (Fin M.n → ℝ) := fun p => H_rim (2 * p.1 - 1, p.2)
    let H_comb : ℝ × ℝ → (Fin M.n → ℝ) := fun p =>
      if p.1 ≤ 1 / 2 then F₁ p else F₂ p
    let S₁ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1
    let S₂ : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    have hCl_S₁ : IsClosed S₁ := isClosed_Icc.prod isClosed_Icc
    have hCl_S₂ : IsClosed S₂ := isClosed_Icc.prod isClosed_Icc
    have hCoverI₂ : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 = S₁ ∪ S₂ := by
      ext p
      simp only [S₁, S₂, Set.mem_prod, Set.mem_union, Set.mem_Icc]
      constructor
      · rintro ⟨⟨hs0, hs1⟩, ht⟩
        rcases le_total p.1 (1 / 2) with h12 | h12
        · exact Or.inl ⟨⟨hs0, h12⟩, ht⟩
        · exact Or.inr ⟨⟨h12, hs1⟩, ht⟩
      · rintro (⟨⟨hs0, hs1⟩, ht⟩ | ⟨⟨hs0, hs1⟩, ht⟩)
        · exact ⟨⟨hs0, by linarith⟩, ht⟩
        · exact ⟨⟨by linarith, hs1⟩, ht⟩
    have hCont_F₁ : ContinuousOn F₁ S₁ :=
      ((continuous_const.sub (continuous_const.mul continuous_fst)).continuousOn.smul
        (hCont_γ.comp continuous_snd.continuousOn (fun _ hp => hp.2))).add
      (((continuous_const.mul continuous_fst).continuousOn).smul
        (hCont_rim.comp continuous_snd.continuousOn (fun _ hp => hp.2)))
    have hCont_F₂ : ContinuousOn F₂ S₂ :=
      hCont_Hrim.comp
        (((continuous_const.mul continuous_fst).sub continuous_const).prodMk
          continuous_snd).continuousOn
        (fun _ hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩)
    have hEq_S₁ : Set.EqOn H_comb F₁ S₁ := fun p hp => ite_eq_left hp.1.2
    have hEq_S₂ : Set.EqOn H_comb F₂ S₂ := by
      intro p hp
      dsimp only [H_comb]
      by_cases h12 : p.1 ≤ 1 / 2
      · rw [ite_eq_left h12]
        have hs : p.1 = 1 / 2 := le_antisymm h12 hp.1.1
        dsimp only [F₁, F₂]
        rw [hs, show (1 : ℝ) - 2 * (1 / 2) = 0 by ring,
          show (2 : ℝ) * (1 / 2) - 1 = 0 by ring,
          show (2 : ℝ) * (1 / 2) = 1 by ring,
          zero_smul, one_smul, zero_add]
        exact (hEnd_Hrim p.2 hp.2).1.symm
      · rw [ite_eq_right h12]
    have hCont_comb : ContinuousOn H_comb (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
      rw [hCoverI₂]
      exact (hCont_F₁.congr hEq_S₁).union_of_isClosed (hCont_F₂.congr hEq_S₂) hCl_S₁ hCl_S₂
    refine hNotNull ⟨H_comb, q₀, hq₀_X, hCont_comb, ?_, ?_, ?_⟩
    · intro s hs t ht
      dsimp only [H_comb, F₁, F₂]
      split_ifs with h12
      · exact hSeg t ht (2 * s) ⟨by linarith [hs.1], by linarith⟩
      · exact hMaps_Hrim (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩ t ht
    · intro s hs
      dsimp only [H_comb, F₁, F₂]
      split_ifs with h12
      · rw [hClosed_γ, hClosed_rim]
      · exact hPer_Hrim (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩
    · intro t ht
      refine ⟨?_, ?_⟩
      · dsimp only [H_comb, F₁]
        rw [ite_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        simp
      · dsimp only [H_comb, F₂]
        rw [ite_eq_right (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2))]
        rw [show (2 : ℝ) * 1 - 1 = 1 by ring]
        exact (hEnd_Hrim t ht).2

  
  have hBdryVertImg : ∀ u : GridVert m, isGridBdryVert m u →
      f_raw (gridVertNom2D m u) ∈ C₀ ∩ M.bdryCarrier := by
    intro u hb
    obtain ⟨t_u, ht_u, heq_u⟩ := hBdry_fraw (gridVertNom2D m u) (hGridSq u) (hGridBdryMax u hb)
    rw [heq_u]
    exact hMaps_γ ht_u

  let f₀ : GridVert m → Fin K₀.n := fun u =>
    if hb : isGridBdryVert m u then
      (Classical.choose (hLeb_bdry (f_raw (gridVertNom2D m u)) (hBdryVertImg u hb))).1
    else
      Classical.choose (hLeb_int (f_raw (gridVertNom2D m u)) (hMaps_fraw (hGridSq u)))

  have hf₀_bdry : ∀ u : GridVert m, isGridBdryVert m u →
      ∃ f_b ∈ K₀.oldBdry, f₀ u ∈ f_b := by
    intro u hb
    have hf₀_eq : f₀ u =
        (Classical.choose (hLeb_bdry (f_raw (gridVertNom2D m u)) (hBdryVertImg u hb))).1 :=
      dite_eq_left hb
    have hmem_bv : f₀ u ∈ bdryVerts := by
      rw [hf₀_eq]
      exact (Classical.choose (hLeb_bdry (f_raw (gridVertNom2D m u)) (hBdryVertImg u hb))).2
    exact (Finset.mem_filter.mp hmem_bv).2

  have hf₀_ball : ∀ u : GridVert m,
      Metric.ball (f_raw (gridVertNom2D m u)) lam_star ⊆ U (f₀ u) := by
    intro u
    by_cases hb : isGridBdryVert m u
    · have hf₀_eq : f₀ u =
          (Classical.choose (hLeb_bdry (f_raw (gridVertNom2D m u)) (hBdryVertImg u hb))).1 :=
        dite_eq_left hb
      rw [hf₀_eq]
      exact Set.Subset.trans (Metric.ball_subset_ball (min_le_right _ _))
        (Classical.choose_spec (hLeb_bdry (f_raw (gridVertNom2D m u)) (hBdryVertImg u hb)))
    · have hf₀_eq : f₀ u =
          Classical.choose (hLeb_int (f_raw (gridVertNom2D m u)) (hMaps_fraw (hGridSq u))) :=
        dite_eq_right hb
      rw [hf₀_eq]
      exact Set.Subset.trans (Metric.ball_subset_ball (min_le_left _ _))
        (Classical.choose_spec (hLeb_int (f_raw (gridVertNom2D m u)) (hMaps_fraw (hGridSq u))))

  have hStar : ∀ (u : GridVert m) (q : ℝ × ℝ), q ∈ closedSquare2 1 →
      dist q (gridVertNom2D m u) ≤ 1 / (m : ℝ) → f_raw q ∈ U (f₀ u) := by
    intro u q hq_sq hdist_le
    have hdist_lt : dist q (gridVertNom2D m u) < δ_sq := lt_of_le_of_lt hdist_le hInv_lt_δ
    have hdist_f : dist (f_raw q) (f_raw (gridVertNom2D m u)) < lam_star :=
      hUC_fraw q hq_sq (gridVertNom2D m u) (hGridSq u) hdist_lt
    exact hf₀_ball u (Metric.mem_ball.mpr hdist_f)

  have hSimpInTet : ∀ (q : ℝ × ℝ) (s : Finset (Fin K₀.n)), q ∈ closedSquare2 1 →
      (∀ a ∈ s, f_raw q ∈ U a) → ∃ t ∈ K₀.tets, s ⊆ tetFinset t := by
    intro q s hq_sq hall
    have hy : f_raw q ∈ C₀ := hMaps_fraw hq_sq
    rw [← hImg_K₀] at hy
    rcases hy with ⟨w, ⟨t, ht, hw⟩, heq_w⟩
    refine ⟨t, ht, ?_⟩
    intro a ha
    have hw_pos : 0 < w a := (hStar_iff w ⟨t, ht, hw⟩ a).mp (heq_w.symm ▸ hall a ha)
    by_contra hna
    linarith [hw.2.2 a hna]

  have hEdgeInOldBdry : ∀ (u₁ u₂ : GridVert m), isGridBdryVert m u₁ →
      dist (gridVertNom2D m u₁) (gridVertNom2D m u₂) ≤ 1 / (m : ℝ) →
      ∃ f_b ∈ K₀.oldBdry, ({f₀ u₁, f₀ u₂} : Finset (Fin K₀.n)) ⊆ f_b := by
    intro u₁ u₂ hb₁ hdist₁₂
    have hy_bdry : f_raw (gridVertNom2D m u₁) ∈ C₀ ∩ M.bdryCarrier := hBdryVertImg u₁ hb₁
    rw [← hImgBdry_K₀] at hy_bdry
    rcases hy_bdry with ⟨w, ⟨f_b, hf_b, hw_fb⟩, heq_w⟩
    have hw_car : w ∈ K₀.carrier := hBdrySub ⟨f_b, hf_b, hw_fb⟩
    refine ⟨f_b, (hOldBdry f_b).mpr hf_b, ?_⟩
    intro a ha
    have hInU : f_raw (gridVertNom2D m u₁) ∈ U a := by
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact hStar u₁ (gridVertNom2D m u₁) (hGridSq u₁)
          (by rw [dist_self]; exact div_nonneg zero_le_one (le_of_lt hm_pos))
      · rw [Finset.mem_singleton.mp ha']
        exact hStar u₂ (gridVertNom2D m u₁) (hGridSq u₁) hdist₁₂
    have hw_pos : 0 < w a := (hStar_iff w hw_car a).mp (heq_w.symm ▸ hInU)
    by_contra hna
    linarith [hw_fb.2.2 a hna]

  have hClause6 : ∀ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b →
      (∃ u : GridVert m, isGridBdryVert m u ∧ f₀ u ∈ f_b) →
      f_b ∈ K₀.oldBdry ∧ K₀.baseMap '' (simplexCarrier K₀.n f_b) ⊆ O_B := by
    rintro f_b hf_b ⟨u, hb_u, hfu_fb⟩
    refine ⟨(hOldBdry f_b).mpr hf_b, ?_⟩
    intro z hz
    obtain ⟨t_u, ht_u, heq_u⟩ :=
      hBdry_fraw (gridVertNom2D m u) (hGridSq u) (hGridBdryMax u hb_u)
    have hy_C₀ : f_raw (gridVertNom2D m u) ∈ C₀ := hMaps_fraw (hGridSq u)
    have hy_U : f_raw (gridVertNom2D m u) ∈ U (f₀ u) :=
      hStar u (gridVertNom2D m u) (hGridSq u)
        (by rw [dist_self]; exact div_nonneg zero_le_one (le_of_lt hm_pos))
    have hd_half : dist z (f_raw (gridVertNom2D m u)) < ε_B / 2 :=
      hTwoHop (f₀ u) (f_raw (gridVertNom2D m u)) hy_C₀ hy_U f_b hf_b hfu_fb z hz
    rw [heq_u] at hd_half
    exact hBall_OB z ⟨t_u, ht_u, by linarith⟩

  refine ⟨m, f₀, hm, ?_, hf₀_bdry, ?_, ?_, hClause6, ?_⟩
  · 
    intro ix iy hix1 hiy1
    let v00 : GridVert m := (⟨ix, by omega⟩, ⟨iy, by omega⟩)
    let v10 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy, by omega⟩)
    let v01 : GridVert m := (⟨ix, by omega⟩, ⟨iy + 1, hiy1⟩)
    let v11 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy + 1, hiy1⟩)
    have hd00 : dist (gridVertNom2D m v00) (gridVertNom2D m v00) ≤ 1 / (m : ℝ) := by
      rw [dist_self]; exact div_nonneg zero_le_one (le_of_lt hm_pos)
    have hd10 : dist (gridVertNom2D m v00) (gridVertNom2D m v10) ≤ 1 / (m : ℝ) :=
      hGridStepDist v00 v10 (by dsimp only [v00, v10]; push_cast; norm_num)
        (by dsimp only [v00, v10]; simp)
    have hd01 : dist (gridVertNom2D m v00) (gridVertNom2D m v01) ≤ 1 / (m : ℝ) :=
      hGridStepDist v00 v01 (by dsimp only [v00, v01]; simp)
        (by dsimp only [v00, v01]; push_cast; norm_num)
    have hd11 : dist (gridVertNom2D m v00) (gridVertNom2D m v11) ≤ 1 / (m : ℝ) :=
      hGridStepDist v00 v11 (by dsimp only [v00, v11]; push_cast; norm_num)
        (by dsimp only [v00, v11]; push_cast; norm_num)
    refine ⟨?_, ?_⟩
    · refine hSimpInTet (gridVertNom2D m v00) {f₀ v00, f₀ v10, f₀ v11} (hGridSq v00) ?_
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hStar v00 (gridVertNom2D m v00) (hGridSq v00) hd00
      · rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hStar v10 (gridVertNom2D m v00) (hGridSq v00) hd10
        · rw [Finset.mem_singleton.mp ha]
          exact hStar v11 (gridVertNom2D m v00) (hGridSq v00) hd11
    · refine hSimpInTet (gridVertNom2D m v00) {f₀ v00, f₀ v01, f₀ v11} (hGridSq v00) ?_
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hStar v00 (gridVertNom2D m v00) (hGridSq v00) hd00
      · rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hStar v01 (gridVertNom2D m v00) (hGridSq v00) hd01
        · rw [Finset.mem_singleton.mp ha]
          exact hStar v11 (gridVertNom2D m v00) (hGridSq v00) hd11
  · 
    intro ix hix1
    refine ⟨?_, ?_⟩
    · exact hEdgeInOldBdry (⟨ix, by omega⟩, ⟨0, by omega⟩) (⟨ix + 1, hix1⟩, ⟨0, by omega⟩)
        (Or.inr (Or.inr (Or.inl rfl)))
        (hGridStepDist _ _ (by push_cast; norm_num) (by simp))
    · exact hEdgeInOldBdry (⟨ix, by omega⟩, ⟨2 * m, by omega⟩) (⟨ix + 1, hix1⟩, ⟨2 * m, by omega⟩)
        (Or.inr (Or.inr (Or.inr rfl)))
        (hGridStepDist _ _ (by push_cast; norm_num) (by simp))
  · 
    intro iy hiy1
    refine ⟨?_, ?_⟩
    · exact hEdgeInOldBdry (⟨0, by omega⟩, ⟨iy, by omega⟩) (⟨0, by omega⟩, ⟨iy + 1, hiy1⟩)
        (Or.inl rfl)
        (hGridStepDist _ _ (by simp) (by push_cast; norm_num))
    · exact hEdgeInOldBdry (⟨2 * m, by omega⟩, ⟨iy, by omega⟩) (⟨2 * m, by omega⟩, ⟨iy + 1, hiy1⟩)
        (Or.inr (Or.inl rfl))
        (hGridStepDist _ _ (by simp) (by push_cast; norm_num))
  · 
    refine hSegHomotopy (O_B ∩ M.bdryCarrier)
      (fun t => K₀.baseMap (gridDiskBary m f₀ (sqPerimParam 1 (8 * t)))) ?_ hNotNull_OB
    intro t ht α hα
    let p_t : ℝ × ℝ := sqPerimParam 1 (8 * t)
    obtain ⟨hp_sq, hp_max, hp_val⟩ := hPerim_fraw t ht
    have hγ_bdry : γ₀ t ∈ C₀ ∩ M.bdryCarrier := hMaps_γ ht
    rw [← hImgBdry_K₀] at hγ_bdry
    rcases hγ_bdry with ⟨w_t, ⟨f_b, hf_b, hw_fb⟩, hw_base⟩
    have hw_car : w_t ∈ K₀.carrier := hBdrySub ⟨f_b, hf_b, hw_fb⟩
    obtain ⟨u₁, u₂, hb₁, _, hd₁, hd₂, hSupp⟩ := hBdryBarySupport f₀ p_t hp_sq hp_max
    have hfu₁ : f₀ u₁ ∈ f_b := by
      have hU₁ : K₀.baseMap w_t ∈ U (f₀ u₁) := by
        rw [hw_base, ← hp_val]
        exact hStar u₁ p_t hp_sq hd₁
      have hpos₁ : 0 < w_t (f₀ u₁) := (hStar_iff w_t hw_car (f₀ u₁)).mp hU₁
      by_contra hna
      linarith [hw_fb.2.2 (f₀ u₁) hna]
    have hfu₂ : f₀ u₂ ∈ f_b := by
      have hU₂ : K₀.baseMap w_t ∈ U (f₀ u₂) := by
        rw [hw_base, ← hp_val]
        exact hStar u₂ p_t hp_sq hd₂
      have hpos₂ : 0 < w_t (f₀ u₂) := (hStar_iff w_t hw_car (f₀ u₂)).mp hU₂
      by_contra hna
      linarith [hw_fb.2.2 (f₀ u₂) hna]
    have hb_fb : gridDiskBary m f₀ p_t ∈ simplexCarrier K₀.n f_b := hSupp f_b hfu₁ hfu₂
    obtain ⟨hz_fb, hz_base⟩ := hConvLin f_b w_t (gridDiskBary m f₀ p_t) α hw_fb hb_fb hα
    have hSegEq : (1 - α) • γ₀ t + α • K₀.baseMap (gridDiskBary m f₀ p_t) =
        K₀.baseMap ((1 - α) • w_t + α • gridDiskBary m f₀ p_t) := by
      rw [hz_base, hw_base]
    rw [hSegEq]
    refine ⟨?_, ?_⟩
    · exact (hClause6 f_b hf_b ⟨u₁, hb₁, hfu₁⟩).2 (Set.mem_image_of_mem _ hz_fb)
    · exact hOldSub f_b ((hOldBdry f_b).mpr hf_b) (Set.mem_image_of_mem _ hz_fb)


theorem zh_manifold_component_subdiv_and_grid_disk : ∀ (M : ZHCombMan3) (O_B : Set (Fin M.n → ℝ)) (γ₀ : ℝ → (Fin M.n → ℝ)),
      IsZHOrientablePLMan3 M →
      IsOpen O_B →
      ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) →
      γ₀ 0 = γ₀ 1 →
      Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (O_B ∩ M.bdryCarrier) →
      IsZHNullhomotopicLoopIn M.carrier γ₀ →
      ¬ IsZHNullhomotopicLoopIn (O_B ∩ M.bdryCarrier) γ₀ →
      ∃ (K₀ : ZHLoopMan3 M.n) (m : ℕ) (f₀ : GridVert m → Fin K₀.n),
        IsValidZHLoopMan3 M.carrier M.bdryCarrier K₀ ∧
        Set.InjOn K₀.baseMap K₀.carrier ∧
        (∀ w ∈ K₀.carrier, K₀.baseMap w ∈ M.bdryCarrier ↔ w ∈ K₀.bdryCarrier) ∧
        IsValidZHGridDiskMap O_B M.bdryCarrier m K₀ f₀ :=
by
  intro M O_B γ₀ hMan hOpen hContγ hCloseγ hMapsγ hNull hEss
  have hMaps_bdry : Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) M.bdryCarrier :=
    fun _ ht => (hMapsγ ht).2
  have hComp_γ : IsCompact (γ₀ '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hContγ
  have hCov_γ : γ₀ '' Set.Icc (0 : ℝ) 1 ⊆ ⋃ (_ : Unit), O_B := by
    rintro _ ⟨t, ht, rfl⟩
    exact Set.mem_iUnion.mpr ⟨(), (hMapsγ ht).1⟩
  obtain ⟨ε_B, hε_B, hLeb⟩ :=
    lebesgue_number_lemma_of_metric hComp_γ (fun _ : Unit => hOpen) hCov_γ
  have hBall_OB : ∀ z : Fin M.n → ℝ,
      (∃ t ∈ Set.Icc (0 : ℝ) 1, dist z (γ₀ t) < ε_B) → z ∈ O_B := by
    rintro z ⟨t, ht, hdist⟩
    obtain ⟨_, hSub_OB⟩ := hLeb (γ₀ t) (Set.mem_image_of_mem γ₀ ht)
    exact hSub_OB hdist
  obtain ⟨T₀, C₀, φ_star, cells_vt, hClopenSpec, hMaps_C₀, hNull_C₀⟩ :=
    zh_clopen_component_and_star_chart_balls M γ₀ hMan hContγ hMaps_bdry hNull
  have hC₀_sub : C₀ ⊆ M.carrier := hClopenSpec.2.2.2.2.2.2.1
  have hC₀_comp : IsCompact C₀ := hClopenSpec.2.2.2.2.2.2.2.1
  have hC₀_pre : IsPreconnected C₀ := hClopenSpec.2.2.2.2.2.2.2.2.1
  have hδ_pos : 0 < ε_B / 4 := div_pos hε_B (by norm_num)
  obtain ⟨K_raw, hRawSpec⟩ :=
    zh_global_arrangement_flag_refinement arrangement_face_poset_barycenters_and_carrier_bij
      M T₀ C₀ φ_star cells_vt (ε_B / 4) hClopenSpec hδ_pos
  obtain ⟨K₀, hVal₀, hInj₀, hImg₀, hBdryIff₀, hOldBdry₀, hMesh₀⟩ :=
    zh_star_cone_links_and_euler M C₀ (ε_B / 4) K_raw hC₀_sub hC₀_pre hRawSpec
  have hOldSub₀ : ∀ f_b ∈ K₀.oldBdry,
      K₀.baseMap '' (simplexCarrier K₀.n f_b) ⊆ M.bdryCarrier :=
    fun f_b hf_b => (hVal₀.2.2.2.2.2.2.2.2.2.2.2 f_b hf_b).2
  obtain ⟨m, f₀, hGrid₀⟩ :=
    zh_simplicial_grid_disk_approx M C₀ O_B γ₀ ε_B K₀
      hC₀_comp hε_B hBall_OB hContγ hCloseγ hMaps_C₀ hNull_C₀ hEss
      hInj₀ hImg₀ hBdryIff₀ hOldBdry₀ hOldSub₀ hMesh₀
  exact ⟨K₀, m, f₀, hVal₀, hInj₀, hBdryIff₀, hGrid₀⟩


theorem zh_chordal_edge_bisection_to_grid_one_full : ∀ (N_base : ℕ) (M_carr M_bdry O_B : Set (Fin N_base → ℝ))
      (m : ℕ) (K : ZHLoopMan3 N_base) (f : GridVert m → Fin K.n),
      IsValidZHLoopMan3 M_carr M_bdry K →
      IsValidZHGridDiskMap O_B M_bdry m K f →
      ∃ (K' : ZHLoopMan3 N_base) (ι₁ : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
        (f' : GridVert m → Fin K'.n),
        IsValidZHLoopMan3 M_carr M_bdry K' ∧
        IsZHSubmanifoldInclusion K' K ι₁ ∧
        IsValidZHGridDiskMap O_B M_bdry m K' f' ∧
        gridSingComplexity m f' = gridSingComplexity m f ∧
        (∀ t ∈ K'.tets, ∀ a ∈ tetFinset t, ∀ b ∈ tetFinset t,
          (∃ u : GridVert m, f' u = a) →
          (∃ v : GridVert m, f' v = b) →
          IsGridEdge f' a b) :=
by
  have hIncRefl : ∀ {N_base : ℕ} (K : ZHLoopMan3 N_base),
      IsZHSubmanifoldInclusion K K LinearMap.id := by
    intro N_base K
    refine ⟨fun _ hw => hw, fun _ _ _ _ hEq => hEq, fun _ => rfl, ?_,
      fun _ _ hb => hb, fun _ hb hnn => ⟨hb, hnn⟩⟩
    intro t ht
    refine ⟨t, ht, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hw
  have hIncComp : ∀ {N_base : ℕ} (V K₁ K₂ : ZHLoopMan3 N_base)
      (ι₂ : (Fin V.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K₂.n → ℝ)),
      IsZHSubmanifoldInclusion V K₁ ι₂ →
      IsZHSubmanifoldInclusion K₁ K₂ ι₁ →
      IsZHSubmanifoldInclusion V K₂ (ι₁.comp ι₂) := by
    rintro N_base V K₁ K₂ ι₂ ι₁
      ⟨hMaps₂, hInj₂, hBase₂, hSimp₂, hBdry₂, hOld₂⟩
      ⟨hMaps₁, hInj₁, hBase₁, hSimp₁, hBdry₁, hOld₁⟩
    refine ⟨hMaps₁.comp hMaps₂,
      fun _ hw₁ _ hw₂ hEq => hInj₂ hw₁ hw₂ (hInj₁ (hMaps₂ hw₁) (hMaps₂ hw₂) hEq),
      fun w => (hBase₁ (ι₂ w)).trans (hBase₂ w),
      ?_,
      fun w hw hB => hBdry₂ w hw (hBdry₁ (ι₂ w) (hMaps₂ hw) hB),
      fun w hw hNN =>
        let ⟨hb₁, hnn₁⟩ := hOld₂ w hw hNN
        hOld₁ (ι₂ w) hb₁ hnn₁⟩
    intro t₀ ht₀
    obtain ⟨t₁, ht₁, hS₂⟩ := hSimp₂ t₀ ht₀
    obtain ⟨t₂, ht₂, hS₁⟩ := hSimp₁ t₁ ht₁
    refine ⟨t₂, ht₂, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hS₁ (Set.mem_image_of_mem _ (hS₂ (Set.mem_image_of_mem _ hw)))
  have hSubstInj : ∀ {n : ℕ} (c : Fin n), Function.Injective (chordBisectSubst c) := by
    intro n c u v hEq
    dsimp only [chordBisectSubst] at hEq
    by_cases hu : u = c <;> by_cases hv : v = c
    · exact hu.trans hv.symm
    · simp only [hu, hv, ↓reduceIte] at hEq
      exact False.elim (Fin.castSucc_ne_last v hEq.symm)
    · simp only [hu, hv, ↓reduceIte] at hEq
      exact False.elim (Fin.castSucc_ne_last u hEq)
    · simp only [hu, hv, ↓reduceIte] at hEq
      exact Fin.castSucc_inj.mp hEq
  have hCastNotMemSubst : ∀ {n : ℕ} (c : Fin n) (s : Finset (Fin n)),
      Fin.castSucc c ∉ s.image (chordBisectSubst c) := by
    intro n c s hMem
    rcases Finset.mem_image.mp hMem with ⟨u, _, huEq⟩
    dsimp only [chordBisectSubst] at huEq
    by_cases hu : u = c
    · simp only [hu, ↓reduceIte] at huEq
      exact Fin.castSucc_ne_last c huEq.symm
    · simp only [hu, ↓reduceIte] at huEq
      exact hu (Fin.castSucc_inj.mp huEq)
  have hLastMemSubst : ∀ {n : ℕ} (c : Fin n) (s : Finset (Fin n)),
      Fin.last n ∈ s.image (chordBisectSubst c) ↔ c ∈ s := by
    intro n c s
    constructor
    · intro hMem
      rcases Finset.mem_image.mp hMem with ⟨u, huS, huEq⟩
      dsimp only [chordBisectSubst] at huEq
      by_cases hu : u = c
      · rwa [← hu]
      · simp only [hu, ↓reduceIte] at huEq
        exact False.elim (Fin.castSucc_ne_last u huEq)
    · intro hc
      exact Finset.mem_image.mpr ⟨c, hc, by simp [chordBisectSubst]⟩
  have hCastMemSubst : ∀ {n : ℕ} (c u : Fin n) (s : Finset (Fin n)),
      Fin.castSucc u ∈ s.image (chordBisectSubst c) ↔ (u ≠ c ∧ u ∈ s) := by
    intro n c u s
    constructor
    · intro hMem
      rcases Finset.mem_image.mp hMem with ⟨v, hvS, hvEq⟩
      dsimp only [chordBisectSubst] at hvEq
      by_cases hv : v = c
      · simp only [hv, ↓reduceIte] at hvEq
        exact False.elim (Fin.castSucc_ne_last u hvEq.symm)
      · simp only [hv, ↓reduceIte] at hvEq
        have huv : v = u := Fin.castSucc_inj.mp hvEq
        subst huv
        exact ⟨hv, hvS⟩
    · rintro ⟨hu_ne, hu_s⟩
      exact Finset.mem_image.mpr ⟨u, hu_s, by simp [chordBisectSubst, hu_ne]⟩
  have hImageSubstOfNotMem : ∀ {n : ℕ} (c : Fin n) (s : Finset (Fin n)),
      c ∉ s → s.image (chordBisectSubst c) = s.image Fin.castSucc := by
    intro n c s hc
    refine Finset.image_congr (fun u hu => ?_)
    have hne : u ≠ c := fun h => hc (h ▸ hu)
    simp [chordBisectSubst, hne]
  have hMapTetFinset : ∀ {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂)
      (t : Fin n₁ × Fin n₁ × Fin n₁ × Fin n₁),
      tetFinset (chordBisectMapTet φ t) = (tetFinset t).image φ := by
    intro n₁ n₂ φ t
    simp [tetFinset, chordBisectMapTet]
  have hSymmRTG : ∀ {α : Type} {R : α → α → Prop},
      (∀ x y, R x y → R y x) → ∀ x y, Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := by
    intro α R hSym x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact (Relation.ReflTransGen.single (hSym _ _ hbc)).trans ih
  have hFlatMapFilterEq : ∀ {α β : Type} (L : List α) (p : α → Bool) (F : α → List β) (g : α → β),
      (∀ x ∈ L, F x = if p x = true then [g x] else []) →
      L.flatMap F = (L.filter p).map g := by
    intro α β L p F g hFG
    induction L with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.flatMap_cons, List.filter_cons]
      rw [hFG hd List.mem_cons_self, ih (fun x hx => hFG x (List.mem_cons_of_mem hd hx))]
      cases p hd <;> simp
  have hFlatMapFilterList : ∀ {α β : Type} (L : List α) (p : α → Bool) (F G : α → List β),
      (∀ x ∈ L, F x = if p x = true then G x else []) →
      L.flatMap F = (L.filter p).flatMap G := by
    intro α β L p F G hFG
    induction L with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.flatMap_cons, List.filter_cons]
      rw [hFG hd List.mem_cons_self, ih (fun x hx => hFG x (List.mem_cons_of_mem hd hx))]
      cases p hd <;> simp
  have hPairInj : ∀ {α : Type} [DecidableEq α] (x : α),
      Function.Injective (fun y : α => ({x, y} : Finset α)) := by
    intro α _ x y₁ y₂ hEq
    dsimp only at hEq
    by_cases hy₁ : y₁ = x
    · subst hy₁
      have hMem : y₂ ∈ ({y₁, y₁} : Finset α) := hEq.symm ▸ by simp
      exact (by simpa using hMem : y₂ = y₁).symm
    · have hMem : y₁ ∈ ({x, y₂} : Finset α) := hEq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hMem
      rcases hMem with rfl | rfl
      · exact False.elim (hy₁ rfl)
      · rfl
  have hVolZero : ∀ p₀ p₁ p₂ p₃ : R3,
      (p₀ = p₁ ∨ p₀ = p₂ ∨ p₀ = p₃ ∨ p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃) →
      det3Vec (p₁ - p₀) (p₂ - p₀) (p₃ - p₀) = 0 := by
    intro p₀ p₁ p₂ p₃ hEq
    rcases hEq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [det3Vec, PiLp.sub_apply] <;> ring
  have hVolMid0 : ∀ p₀ q p₁ p₂ p₃ : R3,
      det3Vec (p₁ - (1 / 2 : ℝ) • (p₀ + q))
        (p₂ - (1 / 2 : ℝ) • (p₀ + q))
        (p₃ - (1 / 2 : ℝ) • (p₀ + q)) =
      (1 / 2 : ℝ) * det3Vec (p₁ - p₀) (p₂ - p₀) (p₃ - p₀) +
      (1 / 2 : ℝ) * det3Vec (p₁ - q) (p₂ - q) (p₃ - q) := by
    intro p₀ q p₁ p₂ p₃
    simp only [det3Vec, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hVolMid1 : ∀ p₀ p₁ q p₂ p₃ : R3,
      det3Vec ((1 / 2 : ℝ) • (p₁ + q) - p₀) (p₂ - p₀) (p₃ - p₀) =
      (1 / 2 : ℝ) * det3Vec (p₁ - p₀) (p₂ - p₀) (p₃ - p₀) +
      (1 / 2 : ℝ) * det3Vec (q - p₀) (p₂ - p₀) (p₃ - p₀) := by
    intro p₀ p₁ q p₂ p₃
    simp only [det3Vec, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hVolMid2 : ∀ p₀ p₁ p₂ q p₃ : R3,
      det3Vec (p₁ - p₀) ((1 / 2 : ℝ) • (p₂ + q) - p₀) (p₃ - p₀) =
      (1 / 2 : ℝ) * det3Vec (p₁ - p₀) (p₂ - p₀) (p₃ - p₀) +
      (1 / 2 : ℝ) * det3Vec (p₁ - p₀) (q - p₀) (p₃ - p₀) := by
    intro p₀ p₁ p₂ q p₃
    simp only [det3Vec, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hVolMid3 : ∀ p₀ p₁ p₂ p₃ q : R3,
      det3Vec (p₁ - p₀) (p₂ - p₀) ((1 / 2 : ℝ) • (p₃ + q) - p₀) =
      (1 / 2 : ℝ) * det3Vec (p₁ - p₀) (p₂ - p₀) (p₃ - p₀) +
      (1 / 2 : ℝ) * det3Vec (p₁ - p₀) (p₂ - p₀) (q - p₀) := by
    intro p₀ p₁ p₂ p₃ q
    simp only [det3Vec, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hTetDistinct : ∀ {n : ℕ} (q : Fin n × Fin n × Fin n × Fin n),
      (tetFinset q).card = 4 →
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 := by
    intro n q hCard
    have hSub3 : ∀ (x y z : Fin n),
        tetFinset q ⊆ ({x, y, z} : Finset (Fin n)) → False := by
      intro x y z hSub
      have hle : (tetFinset q).card ≤ ({x, y, z} : Finset (Fin n)).card := Finset.card_le_card hSub
      have hc3 : ({x, y, z} : Finset (Fin n)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _)
          (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _)
            (Nat.add_le_add_right (by simp) 1)) 1)
      omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hEq
    · exact hSub3 q.2.1 q.2.2.1 q.2.2.2 (by
        intro u hu; simp only [tetFinset, hEq, Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto)
    · exact hSub3 q.2.1 q.2.2.1 q.2.2.2 (by
        intro u hu; simp only [tetFinset, hEq, Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto)
    · exact hSub3 q.2.1 q.2.2.1 q.2.2.2 (by
        intro u hu; simp only [tetFinset, hEq, Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto)
    · exact hSub3 q.1 q.2.2.1 q.2.2.2 (by
        intro u hu; simp only [tetFinset, hEq, Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto)
    · exact hSub3 q.1 q.2.2.1 q.2.2.2 (by
        intro u hu; simp only [tetFinset, hEq, Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto)
    · exact hSub3 q.1 q.2.1 q.2.2.2 (by
        intro u hu; simp only [tetFinset, hEq, Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto)
  have hOriFaceProps : ∀ {n : ℕ} (q : Fin n × Fin n × Fin n × Fin n),
      (tetFinset q).card = 4 →
      ∀ (a b c : Fin n), zhTetHasOrientedFace q a b c = true →
      ({a, b, c} : Finset (Fin n)).card = 3 ∧
      ({a, b, c} : Finset (Fin n)) ⊆ tetFinset q ∧
      ∀ (P : Fin n → R3) (δ : Fin n), δ ∈ tetFinset q → δ ∉ ({a, b, c} : Finset (Fin n)) →
        det3Vec (P b - P a) (P c - P a) (P δ - P a) =
        -det3Vec (P q.2.1 - P q.1) (P q.2.2.1 - P q.1) (P q.2.2.2 - P q.1) := by
    intro n q hCard a b c hOri
    have hEvenProps : ∀ (x y z : Fin n),
        zhEvenCycle3 x y z a b c = true →
        ({a, b, c} : Finset (Fin n)) = {x, y, z} ∧
        ∀ (P : Fin n → R3) (δ : Fin n),
          det3Vec (P b - P a) (P c - P a) (P δ - P a) =
          det3Vec (P y - P x) (P z - P x) (P δ - P x) := by
      intro x y z hEv
      dsimp only [zhEvenCycle3] at hEv
      rcases of_decide_eq_true hEv with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨rfl, fun _ _ => rfl⟩
      · refine ⟨?_, fun P δ => ?_⟩
        · ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · simp only [det3Vec, PiLp.sub_apply]; ring
      · refine ⟨?_, fun P δ => ?_⟩
        · ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · simp only [det3Vec, PiLp.sub_apply]; ring
    rcases hTetDistinct q hCard with ⟨h01, h02, h03, h12, h13, h23⟩
    dsimp only [zhTetHasOrientedFace] at hOri
    simp only [Bool.or_eq_true] at hOri
    rcases hOri with ((h1 | h2) | h3) | h4
    · obtain ⟨hSetEq, hDetEq⟩ := hEvenProps q.2.1 q.2.2.1 q.2.2.2 h1
      refine ⟨?_, ?_, fun P δ hδ_in hδ_not => ?_⟩
      · rw [hSetEq, Finset.card_insert_of_notMem (by simp [h12, h13]),
            Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      · rw [hSetEq]; intro u hu
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto
      · rw [hSetEq] at hδ_not
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hδ_in hδ_not
        have hδ : δ = q.1 := by tauto
        rw [hδ, hDetEq]; simp only [det3Vec, PiLp.sub_apply]; ring
    · obtain ⟨hSetEq, hDetEq⟩ := hEvenProps q.1 q.2.2.2 q.2.2.1 h2
      refine ⟨?_, ?_, fun P δ hδ_in hδ_not => ?_⟩
      · rw [hSetEq, Finset.card_insert_of_notMem (by simp [h03, h02]),
            Finset.card_insert_of_notMem (by simp [h23.symm]), Finset.card_singleton]
      · rw [hSetEq]; intro u hu
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto
      · rw [hSetEq] at hδ_not
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hδ_in hδ_not
        have hδ : δ = q.2.1 := by tauto
        rw [hδ, hDetEq]; simp only [det3Vec, PiLp.sub_apply]; ring
    · obtain ⟨hSetEq, hDetEq⟩ := hEvenProps q.1 q.2.1 q.2.2.2 h3
      refine ⟨?_, ?_, fun P δ hδ_in hδ_not => ?_⟩
      · rw [hSetEq, Finset.card_insert_of_notMem (by simp [h01, h03]),
            Finset.card_insert_of_notMem (by simp [h13]), Finset.card_singleton]
      · rw [hSetEq]; intro u hu
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto
      · rw [hSetEq] at hδ_not
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hδ_in hδ_not
        have hδ : δ = q.2.2.1 := by tauto
        rw [hδ, hDetEq]; simp only [det3Vec, PiLp.sub_apply]; ring
    · obtain ⟨hSetEq, hDetEq⟩ := hEvenProps q.1 q.2.2.1 q.2.1 h4
      refine ⟨?_, ?_, fun P δ hδ_in hδ_not => ?_⟩
      · rw [hSetEq, Finset.card_insert_of_notMem (by simp [h02, h01]),
            Finset.card_insert_of_notMem (by simp [h12.symm]), Finset.card_singleton]
      · rw [hSetEq]; intro u hu
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto
      · rw [hSetEq] at hδ_not
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hδ_in hδ_not
        have hδ : δ = q.2.2.2 := by tauto
        rw [hδ, hDetEq]; simp only [det3Vec, PiLp.sub_apply]; ring
  have hOriMapInj : ∀ {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂),
      Function.Injective φ →
      ∀ (t : Fin n₁ × Fin n₁ × Fin n₁ × Fin n₁) (a b c : Fin n₁),
      zhTetHasOrientedFace (chordBisectMapTet φ t) (φ a) (φ b) (φ c) =
      zhTetHasOrientedFace t a b c := by
    intro n₁ n₂ φ hφ t a b c
    have hEv : ∀ x y z : Fin n₁,
        zhEvenCycle3 (φ x) (φ y) (φ z) (φ a) (φ b) (φ c) = zhEvenCycle3 x y z a b c := by
      intro x y z
      simp [zhEvenCycle3, hφ.eq_iff]
    simp [zhTetHasOrientedFace, chordBisectMapTet, hEv]
  have hLinInclEval : ∀ {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
      (a₀ b₀ : Fin n), a₀ ≠ b₀ → ∀ (P : Fin n → V) (w : Fin (n + 1) → ℝ),
      let P' : Fin (n + 1) → V := Fin.snoc P ((1 / 2 : ℝ) • (P a₀ + P b₀))
      ∑ i : Fin n, (chordBisectIncl n a₀ b₀ w i) • P i = ∑ k : Fin (n + 1), w k • P' k := by
    intro n V _ _ a₀ b₀ hab P w P'
    have hIte : ∀ (c : ℝ) (i : Fin n),
        (if i = a₀ ∨ i = b₀ then c else 0) =
        (if i = a₀ then c else 0) + (if i = b₀ then c else 0) := by
      intro c i
      by_cases ha : i = a₀
      · subst ha; simp [hab]
      · by_cases hb : i = b₀
        · subst hb; simp [hab.symm]
        · simp [ha, hb]
    have h1 : ∀ i : Fin n, (chordBisectIncl n a₀ b₀ w i) • P i =
        w (Fin.castSucc i) • P i +
        (if i = a₀ then ((1 / 2 : ℝ) * w (Fin.last n)) • P i else 0) +
        (if i = b₀ then ((1 / 2 : ℝ) * w (Fin.last n)) • P i else 0) := by
      intro i
      change (w (Fin.castSucc i) +
        (if i = a₀ ∨ i = b₀ then (1 / 2 : ℝ) * w (Fin.last n) else 0)) • P i = _
      rw [hIte, ← add_assoc, add_smul, add_smul]
      by_cases ha : i = a₀ <;> by_cases hb : i = b₀ <;> simp [ha, hb]
    simp_rw [h1]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Fin.sum_univ_castSucc]
    simp only [P', Fin.snoc_castSucc, Fin.snoc_last]
    rw [add_assoc]
    congr 1
    rw [smul_smul, mul_comm (w (Fin.last n)) (1 / 2 : ℝ), smul_add]
  have hPillar1 : ∀ {N_base : ℕ} (M_carr M_bdry : Set (Fin N_base → ℝ))
      (K : ZHLoopMan3 N_base) (a₀ b₀ : Fin K.n),
      IsValidZHLoopMan3 M_carr M_bdry K →
      a₀ ≠ b₀ →
      (∃ t₀ ∈ K.tets, ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t₀) →
      let K' := zhChordBisectMan K a₀ b₀
      (K'.tets ≠ [] ∧
       (K'.tets.map tetFinset).Nodup ∧
       (∀ t ∈ K'.tets, (tetFinset t).card = 4) ∧
       (∀ v : Fin K'.n, ∃ t ∈ K'.tets, v ∈ tetFinset t) ∧
       (∀ t₁ ∈ K'.tets, ∀ t₂ ∈ K'.tets, t₁ ≠ t₂ → ∀ a b c : Fin K'.n,
         ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true)) ∧
       (∀ v : Fin K'.n,
         (∀ t ∈ K'.tets, v ∈ tetFinset t →
           0 < det3Vec (K'.starPos v t.2.1 - K'.starPos v t.1)
             (K'.starPos v t.2.2.1 - K'.starPos v t.1)
             (K'.starPos v t.2.2.2 - K'.starPos v t.1)) ∧
         Set.InjOn (K'.starGeom v) (K'.closedStar v)) ∧
       (∀ f : Finset (Fin K'.n), f.card = 3 → K'.isSimplexOf f →
         (K'.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 ∨
         (K'.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 2) ∧
       IsPreconnected K'.carrier ∧
       Set.MapsTo K'.baseMap K'.carrier M_carr ∧
       (∀ f ∈ K'.oldBdry, K'.isBdryFace f ∧ K'.baseMap '' (simplexCarrier K'.n f) ⊆ M_bdry) ∧
       IsZHSubmanifoldInclusion K' K (chordBisectIncl K.n a₀ b₀)) ∧
      (∀ t' ∈ (zhChordBisectMan K a₀ b₀).tets,
        ¬ (({Fin.castSucc a₀, Fin.castSucc b₀} : Finset (Fin (K.n + 1))) ⊆ tetFinset t')) ∧
      (∀ s : Finset (Fin K.n),
        (chordBisectIncl K.n a₀ b₀) '' (simplexCarrier (K.n + 1) (s.image Fin.castSucc)) ⊆
          simplexCarrier K.n s) ∧
      (∀ (s : Finset (Fin K.n)) (c : Fin K.n),
        ({a₀, b₀} : Finset (Fin K.n)) ⊆ s →
        (chordBisectIncl K.n a₀ b₀) '' (simplexCarrier (K.n + 1) (s.image (chordBisectSubst c))) ⊆
          simplexCarrier K.n s) ∧
      (∀ f' : Finset (Fin (zhChordBisectMan K a₀ b₀).n),
        (zhChordBisectMan K a₀ b₀).isBdryFace f' →
        (∃ f₀ : Finset (Fin K.n), K.isBdryFace f₀ ∧
          ¬ (({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀) ∧ f' = f₀.image Fin.castSucc) ∨
        (∃ (f₀ : Finset (Fin K.n)) (c d : Fin K.n), K.isBdryFace f₀ ∧
          ({c, d} : Finset (Fin K.n)) = {a₀, b₀} ∧
          ({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀ ∧ f' = f₀.image (chordBisectSubst d))) ∧
      (∀ f₀ : Finset (Fin K.n),
        K.isBdryFace f₀ → ¬ (({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀) →
        (zhChordBisectMan K a₀ b₀).isBdryFace (f₀.image Fin.castSucc)) ∧
      (∀ (f₀ : Finset (Fin K.n)) (c d : Fin K.n),
        K.isBdryFace f₀ → ({c, d} : Finset (Fin K.n)) = {a₀, b₀} →
        ({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀ →
        (zhChordBisectMan K a₀ b₀).isBdryFace (f₀.image (chordBisectSubst d))) := by
    intro N_base M_carr M_bdry K a₀ b₀ hValid hab hExTet₀
    rcases hValid with ⟨_hTetsNe, hNodupMap, hTetCard4, hVertCov, hZH5_K, hZH6_K,
      hFaceCntK, _hEdgeLkK, _hVertLkK, hPreconnK, hMapsBaseK, hOldBdryK⟩
    have hNodupTets : K.tets.Nodup := hNodupMap.of_map tetFinset
    dsimp only
    let K' := zhChordBisectMan K a₀ b₀
    let ι := chordBisectIncl K.n a₀ b₀
    obtain ⟨t₀, ht₀_mem, ht₀_sub⟩ := hExTet₀
    have ha₀_t₀ : a₀ ∈ tetFinset t₀ := ht₀_sub (by simp)
    have hSumFilterLen : ∀ {α : Type} (L : List α) (p : α → Bool),
        (L.map (fun x => if p x then 1 else 0)).sum = (L.filter p).length := by
      intro α L p
      induction L with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        cases p hd <;> simp [ih] <;> omega
    have hNoBoth : ∀ t' ∈ K'.tets,
        ¬ (({Fin.castSucc a₀, Fin.castSucc b₀} : Finset (Fin (K.n + 1))) ⊆ tetFinset t') := by
      intro t' ht' hSub
      rcases List.mem_flatMap.mp ht' with ⟨t, _, ht'Mem⟩
      by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t
      · simp only [chordBisectTet, h_ab, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht'Mem
        rcases ht'Mem with rfl | rfl <;> rw [hMapTetFinset] at hSub
        · exact hCastNotMemSubst a₀ (tetFinset t) (hSub (by simp))
        · exact hCastNotMemSubst b₀ (tetFinset t) (hSub (by simp))
      · simp only [chordBisectTet, h_ab, ↓reduceIte, List.mem_singleton] at ht'Mem
        subst ht'Mem
        rw [hMapTetFinset] at hSub
        apply h_ab
        intro u hu
        have huCast : Fin.castSucc u ∈ ({Fin.castSucc a₀, Fin.castSucc b₀} : Finset (Fin (K.n + 1))) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
          rcases hu with rfl | rfl <;> simp
        rcases Finset.mem_image.mp (hSub huCast) with ⟨v, hv, hvEq⟩
        rwa [Fin.castSucc_inj.mp hvEq] at hv
    have hZH1 : K'.tets ≠ [] := by
      intro hEmpty
      have hMem : chordBisectMapTet (chordBisectSubst a₀) t₀ ∈ K'.tets :=
        List.mem_flatMap.mpr ⟨t₀, ht₀_mem, by simp [chordBisectTet, ht₀_sub]⟩
      rw [hEmpty] at hMem
      exact List.not_mem_nil hMem
    have hZH2 : (K'.tets.map tetFinset).Nodup := by
      let recParent : Finset (Fin (K.n + 1)) → Finset (Fin K.n) := fun S =>
        if Fin.last K.n ∉ S then
          Finset.univ.filter (fun u => Fin.castSucc u ∈ S)
        else if Fin.castSucc b₀ ∈ S then
          (Finset.univ.filter (fun u => Fin.castSucc u ∈ S)) ∪ {a₀}
        else
          (Finset.univ.filter (fun u => Fin.castSucc u ∈ S)) ∪ {b₀}
      have hRec : ∀ t ∈ K.tets, ∀ S ∈ (chordBisectTet a₀ b₀ t).map tetFinset,
          recParent S = tetFinset t := by
        intro t _ S hS
        dsimp only [chordBisectTet] at hS
        split_ifs at hS with h_ab
        · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hS
          have ha_mem : a₀ ∈ tetFinset t := h_ab (by simp)
          have hb_mem : b₀ ∈ tetFinset t := h_ab (by simp)
          rcases hS with rfl | rfl
          · rw [hMapTetFinset]
            have hLast : Fin.last K.n ∈ (tetFinset t).image (chordBisectSubst a₀) :=
              (hLastMemSubst a₀ (tetFinset t)).mpr ha_mem
            have hbCast : Fin.castSucc b₀ ∈ (tetFinset t).image (chordBisectSubst a₀) :=
              (hCastMemSubst a₀ b₀ (tetFinset t)).mpr ⟨hab.symm, hb_mem⟩
            dsimp only [recParent]
            rw [if_neg (not_not.mpr hLast), if_pos hbCast]
            ext u
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, hCastMemSubst]
            by_cases hu : u = a₀
            · subst hu; simp [ha_mem]
            · simp [hu]
          · rw [hMapTetFinset]
            have hLast : Fin.last K.n ∈ (tetFinset t).image (chordBisectSubst b₀) :=
              (hLastMemSubst b₀ (tetFinset t)).mpr hb_mem
            have hbNot : Fin.castSucc b₀ ∉ (tetFinset t).image (chordBisectSubst b₀) :=
              hCastNotMemSubst b₀ (tetFinset t)
            dsimp only [recParent]
            rw [if_neg (not_not.mpr hLast), if_neg hbNot]
            ext u
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, hCastMemSubst]
            by_cases hu : u = b₀
            · subst hu; simp [hb_mem]
            · simp [hu]
        · simp only [List.map_singleton, List.mem_singleton] at hS
          subst hS
          rw [hMapTetFinset]
          have hLastNot : Fin.last K.n ∉ (tetFinset t).image Fin.castSucc := by
            intro hMem
            rcases Finset.mem_image.mp hMem with ⟨u, _, huEq⟩
            exact Fin.castSucc_ne_last u huEq
          dsimp only [recParent]
          rw [if_pos hLastNot]
          ext u
          simp [Fin.castSucc_inj]
      change ((K.tets.flatMap (chordBisectTet a₀ b₀)).map tetFinset).Nodup
      rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro t _
        dsimp only [chordBisectTet]
        split_ifs with h_ab
        · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
            List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
          intro hEq
          rw [hMapTetFinset, hMapTetFinset] at hEq
          have hb_mem : Fin.castSucc b₀ ∈ (tetFinset t).image (chordBisectSubst a₀) :=
            (hCastMemSubst a₀ b₀ (tetFinset t)).mpr ⟨hab.symm, h_ab (by simp)⟩
          rw [hEq] at hb_mem
          exact hCastNotMemSubst b₀ (tetFinset t) hb_mem
        · simp
      · refine hNodupTets.pairwise_of_forall_ne (fun t₁ ht₁ t₂ ht₂ hne => ?_)
        dsimp only [Function.onFun]
        rw [List.disjoint_left]
        intro S hS₁ hS₂
        have hEqTet : tetFinset t₁ = tetFinset t₂ :=
          (hRec t₁ ht₁ S hS₁).symm.trans (hRec t₂ ht₂ S hS₂)
        exact hne ((List.nodup_map_iff_inj_on hNodupTets).mp hNodupMap t₁ ht₁ t₂ ht₂ hEqTet)
    have hZH3 : ∀ t' ∈ K'.tets, (tetFinset t').card = 4 := by
      intro t' ht'
      rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_in⟩
      by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t
      · simp only [chordBisectTet, h_ab, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht'_in
        rcases ht'_in with rfl | rfl <;> rw [hMapTetFinset]
        · rw [Finset.card_image_of_injective _ (hSubstInj a₀), hTetCard4 t ht]
        · rw [Finset.card_image_of_injective _ (hSubstInj b₀), hTetCard4 t ht]
      · simp only [chordBisectTet, h_ab, ↓reduceIte, List.mem_singleton] at ht'_in
        subst ht'_in
        rw [hMapTetFinset, Finset.card_image_of_injective _ (Fin.castSucc_injective K.n), hTetCard4 t ht]
    have hZH4 : ∀ v : Fin K'.n, ∃ t' ∈ K'.tets, v ∈ tetFinset t' := by
      intro v
      refine Fin.lastCases ?_ ?_ v
      · refine ⟨chordBisectMapTet (chordBisectSubst a₀) t₀,
          List.mem_flatMap.mpr ⟨t₀, ht₀_mem, by simp [chordBisectTet, ht₀_sub]⟩, ?_⟩
        rw [hMapTetFinset]
        exact (hLastMemSubst a₀ (tetFinset t₀)).mpr ha₀_t₀
      · intro u
        obtain ⟨t, ht_mem, hu_mem⟩ := hVertCov u
        by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t
        · by_cases hua : u = a₀
          · subst hua
            refine ⟨chordBisectMapTet (chordBisectSubst b₀) t,
              List.mem_flatMap.mpr ⟨t, ht_mem, by simp [chordBisectTet, h_ab]⟩, ?_⟩
            rw [hMapTetFinset]
            exact (hCastMemSubst b₀ u (tetFinset t)).mpr ⟨hab, hu_mem⟩
          · refine ⟨chordBisectMapTet (chordBisectSubst a₀) t,
              List.mem_flatMap.mpr ⟨t, ht_mem, by simp [chordBisectTet, h_ab]⟩, ?_⟩
            rw [hMapTetFinset]
            exact (hCastMemSubst a₀ u (tetFinset t)).mpr ⟨hua, hu_mem⟩
        · refine ⟨chordBisectMapTet Fin.castSucc t,
            List.mem_flatMap.mpr ⟨t, ht_mem, by simp [chordBisectTet, h_ab]⟩, ?_⟩
          rw [hMapTetFinset]
          exact Finset.mem_image_of_mem Fin.castSucc hu_mem
    have hInclSum : ∀ w : Fin (K.n + 1) → ℝ, ∑ i : Fin K.n, ι w i = ∑ k : Fin (K.n + 1), w k := by
      intro w
      have hEval := hLinInclEval a₀ b₀ hab (fun _ : Fin K.n => (1 : ℝ)) w
      dsimp only at hEval
      simp only [smul_eq_mul, mul_one] at hEval
      rw [hEval, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_one]
      ring
    have hI3 : ∀ w : Fin K'.n → ℝ, K.baseMap (ι w) = K'.baseMap w := by
      intro w
      exact hLinInclEval a₀ b₀ hab K.baseVert w
    have hStarGeomEq : ∀ (v' : Fin K'.n) (w : Fin K'.n → ℝ),
        K.starGeom (Fin.lastCases a₀ id v') (ι w) = K'.starGeom v' w := by
      intro v' w
      exact hLinInclEval a₀ b₀ hab (K.starPos (Fin.lastCases a₀ id v')) w
    have hInclSimplexCast : ∀ (s : Finset (Fin K.n)),
        ι '' (simplexCarrier (K.n + 1) (s.image Fin.castSucc)) ⊆ simplexCarrier K.n s := by
      rintro s _ ⟨w, ⟨hw0, hw1, hwSupp⟩, rfl⟩
      have hwLast : w (Fin.last K.n) = 0 := by
        refine hwSupp (Fin.last K.n) (fun hMem => ?_)
        rcases Finset.mem_image.mp hMem with ⟨u, _, huEq⟩
        exact Fin.castSucc_ne_last u huEq
      refine ⟨?_, (hInclSum w).trans hw1, ?_⟩
      · intro i
        change 0 ≤ w (Fin.castSucc i) + (if i = a₀ ∨ i = b₀ then (1 / 2 : ℝ) * w (Fin.last K.n) else 0)
        rw [hwLast]
        simp [hw0 (Fin.castSucc i)]
      · intro i hi
        change w (Fin.castSucc i) + (if i = a₀ ∨ i = b₀ then (1 / 2 : ℝ) * w (Fin.last K.n) else 0) = 0
        have hi' : Fin.castSucc i ∉ s.image Fin.castSucc := by
          intro hMem
          rcases Finset.mem_image.mp hMem with ⟨u, hu, huEq⟩
          exact hi (Fin.castSucc_inj.mp huEq ▸ hu)
        rw [hwSupp (Fin.castSucc i) hi', hwLast]
        simp
    have hInclSimplexSubst : ∀ (s : Finset (Fin K.n)) (c : Fin K.n),
        ({a₀, b₀} : Finset (Fin K.n)) ⊆ s →
        ι '' (simplexCarrier (K.n + 1) (s.image (chordBisectSubst c))) ⊆ simplexCarrier K.n s := by
      rintro s c h_ab _ ⟨w, ⟨hw0, hw1, hwSupp⟩, rfl⟩
      refine ⟨?_, (hInclSum w).trans hw1, ?_⟩
      · intro i
        change 0 ≤ w (Fin.castSucc i) + (if i = a₀ ∨ i = b₀ then (1 / 2 : ℝ) * w (Fin.last K.n) else 0)
        have h1 := hw0 (Fin.castSucc i)
        have h2 := hw0 (Fin.last K.n)
        split_ifs <;> linarith
      · intro i hi
        have hna : i ≠ a₀ := fun h => hi (h ▸ h_ab (by simp))
        have hnb : i ≠ b₀ := fun h => hi (h ▸ h_ab (by simp))
        have hi' : Fin.castSucc i ∉ s.image (chordBisectSubst c) := by
          rw [hCastMemSubst]
          exact fun h => hi h.2
        change w (Fin.castSucc i) + (if i = a₀ ∨ i = b₀ then (1 / 2 : ℝ) * w (Fin.last K.n) else 0) = 0
        rw [hwSupp (Fin.castSucc i) hi', if_neg (by tauto), add_zero]
    have hI4 : ∀ t' ∈ K'.tets, ∃ t ∈ K.tets,
        ι '' (simplexCarrier K'.n (tetFinset t')) ⊆ simplexCarrier K.n (tetFinset t) := by
      intro t' ht'
      rcases List.mem_flatMap.mp ht' with ⟨t, ht_mem, ht'_in⟩
      refine ⟨t, ht_mem, ?_⟩
      by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t
      · simp only [chordBisectTet, h_ab, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht'_in
        rcases ht'_in with rfl | rfl <;> rw [hMapTetFinset]
        · exact hInclSimplexSubst (tetFinset t) a₀ h_ab
        · exact hInclSimplexSubst (tetFinset t) b₀ h_ab
      · simp only [chordBisectTet, h_ab, ↓reduceIte, List.mem_singleton] at ht'_in
        subst ht'_in
        rw [hMapTetFinset]
        exact hInclSimplexCast (tetFinset t)
    have hI1 : Set.MapsTo ι K'.carrier K.carrier := by
      rintro w ⟨t', ht', hw⟩
      obtain ⟨t, ht, hSub⟩ := hI4 t' ht'
      exact ⟨t, ht, hSub (Set.mem_image_of_mem ι hw)⟩
    let psiStep : (Fin K.n → ℝ) → (Fin (K.n + 1) → ℝ) := fun z =>
      Fin.snoc
        (fun i => if i = a₀ ∨ i = b₀ then z i - min (z a₀) (z b₀) else z i)
        (2 * min (z a₀) (z b₀))
    have hInclPsi : ∀ z : Fin K.n → ℝ, ι (psiStep z) = z := by
      intro z
      ext i
      change psiStep z (Fin.castSucc i) +
        (if i = a₀ ∨ i = b₀ then (1 / 2 : ℝ) * psiStep z (Fin.last K.n) else 0) = z i
      dsimp only [psiStep]
      rw [Fin.snoc_castSucc, Fin.snoc_last]
      by_cases h : i = a₀ ∨ i = b₀ <;> simp [h] <;> ring
    have hPsiIncl : ∀ w ∈ K'.carrier, psiStep (ι w) = w := by
      change ∀ w : Fin (K.n + 1) → ℝ, w ∈ K'.carrier → psiStep (ι w) = w
      rintro w ⟨t', ht', hw0, _, hwSupp⟩
      dsimp only [K', zhChordBisectMan] at hw0
      have hNotBoth := hNoBoth t' ht'
      have hZeroAB : w (Fin.castSucc a₀) = 0 ∨ w (Fin.castSucc b₀) = 0 := by
        by_cases ha : Fin.castSucc a₀ ∈ tetFinset t'
        · right
          refine hwSupp (Fin.castSucc b₀) (fun hb => hNotBoth ?_)
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · exact Or.inl (hwSupp (Fin.castSucc a₀) ha)
      have hMinIncl : min (ι w a₀) (ι w b₀) = (1 / 2 : ℝ) * w (Fin.last K.n) := by
        have ha_eq : ι w a₀ = w (Fin.castSucc a₀) + (1 / 2 : ℝ) * w (Fin.last K.n) := by
          change w (Fin.castSucc a₀) +
            (if a₀ = a₀ ∨ a₀ = b₀ then (1 / 2 : ℝ) * w (Fin.last K.n) else 0) = _
          simp
        have hb_eq : ι w b₀ = w (Fin.castSucc b₀) + (1 / 2 : ℝ) * w (Fin.last K.n) := by
          change w (Fin.castSucc b₀) +
            (if b₀ = a₀ ∨ b₀ = b₀ then (1 / 2 : ℝ) * w (Fin.last K.n) else 0) = _
          simp
        rw [ha_eq, hb_eq]
        have hwa0 : 0 ≤ w (Fin.castSucc a₀) := hw0 (Fin.castSucc a₀)
        have hwb0 : 0 ≤ w (Fin.castSucc b₀) := hw0 (Fin.castSucc b₀)
        rcases hZeroAB with h0 | h0 <;> rw [h0]
        · rw [zero_add]; exact min_eq_left (by linarith [hwb0])
        · rw [zero_add]; exact min_eq_right (by linarith [hwa0])
      ext k
      refine Fin.lastCases ?_ ?_ k
      · dsimp only [psiStep]; rw [Fin.snoc_last, hMinIncl]; ring
      · intro i
        dsimp only [psiStep]
        rw [Fin.snoc_castSucc, hMinIncl]
        change (if i = a₀ ∨ i = b₀ then
          (w (Fin.castSucc i) + (if i = a₀ ∨ i = b₀ then (1 / 2 : ℝ) * w (Fin.last K.n) else 0)) -
            (1 / 2 : ℝ) * w (Fin.last K.n)
          else w (Fin.castSucc i) + (if i = a₀ ∨ i = b₀ then (1 / 2 : ℝ) * w (Fin.last K.n) else 0)) =
          w (Fin.castSucc i)
        by_cases h : i = a₀ ∨ i = b₀ <;> simp [h]
    have hI2 : Set.InjOn ι K'.carrier := by
      intro w₁ hw₁ w₂ hw₂ hEq
      calc w₁ = psiStep (ι w₁) := (hPsiIncl w₁ hw₁).symm
        _ = psiStep (ι w₂) := by rw [hEq]
        _ = w₂ := hPsiIncl w₂ hw₂
    have hPsiSimplex : ∀ (s : Finset (Fin K.n)) (z : Fin K.n → ℝ),
        z ∈ simplexCarrier K.n s →
        ((¬ ({a₀, b₀} : Finset (Fin K.n)) ⊆ s) →
          psiStep z ∈ simplexCarrier (K.n + 1) (s.image Fin.castSucc)) ∧
        (({a₀, b₀} : Finset (Fin K.n)) ⊆ s →
          psiStep z ∈ simplexCarrier (K.n + 1) (s.image (chordBisectSubst a₀)) ∨
          psiStep z ∈ simplexCarrier (K.n + 1) (s.image (chordBisectSubst b₀))) := by
      intro s z ⟨hz0, hz1, hzSupp⟩
      have hPsiNonneg : ∀ k : Fin (K.n + 1), 0 ≤ psiStep z k := by
        intro k
        refine Fin.lastCases ?_ ?_ k
        · dsimp only [psiStep]; rw [Fin.snoc_last]; linarith [le_min (hz0 a₀) (hz0 b₀)]
        · intro i
          dsimp only [psiStep]; rw [Fin.snoc_castSucc]
          split_ifs with h
          · rcases h with rfl | rfl
            · linarith [min_le_left (z i) (z b₀)]
            · linarith [min_le_right (z a₀) (z i)]
          · exact hz0 i
      have hPsiSum : ∑ k : Fin (K.n + 1), psiStep z k = 1 := by
        rw [← hInclSum (psiStep z), hInclPsi z, hz1]
      refine ⟨?_, ?_⟩
      · intro hNotSub
        have hMinZero : min (z a₀) (z b₀) = 0 := by
          by_cases ha : a₀ ∈ s
          · have hb : b₀ ∉ s := fun hb => hNotSub (by
              intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl <;> assumption)
            rw [hzSupp b₀ hb]; exact min_eq_right (hz0 a₀)
          · rw [hzSupp a₀ ha]; exact min_eq_left (hz0 b₀)
        refine ⟨hPsiNonneg, hPsiSum, ?_⟩
        intro k
        refine Fin.lastCases ?_ ?_ k
        · intro _; dsimp only [psiStep]; rw [Fin.snoc_last, hMinZero, mul_zero]
        · intro i hk
          have hi : i ∉ s := fun hi_s => hk (Finset.mem_image_of_mem Fin.castSucc hi_s)
          dsimp only [psiStep]; rw [Fin.snoc_castSucc, hMinZero, hzSupp i hi]; simp
      · intro hSub
        rcases le_total (z a₀) (z b₀) with hle | hle
        · left
          refine ⟨hPsiNonneg, hPsiSum, ?_⟩
          intro k
          refine Fin.lastCases ?_ ?_ k
          · intro hk; exact False.elim (hk ((hLastMemSubst a₀ s).mpr (hSub (by simp))))
          · intro i hk
            dsimp only [psiStep]; rw [Fin.snoc_castSucc, min_eq_left hle]
            by_cases hia : i = a₀
            · subst hia; simp
            · have hi_not : i ∉ s := fun hi_s => hk ((hCastMemSubst a₀ i s).mpr ⟨hia, hi_s⟩)
              have hib : i ≠ b₀ := fun h => hi_not (h ▸ hSub (by simp))
              rw [if_neg (by tauto)]; exact hzSupp i hi_not
        · right
          refine ⟨hPsiNonneg, hPsiSum, ?_⟩
          intro k
          refine Fin.lastCases ?_ ?_ k
          · intro hk; exact False.elim (hk ((hLastMemSubst b₀ s).mpr (hSub (by simp))))
          · intro i hk
            dsimp only [psiStep]; rw [Fin.snoc_castSucc, min_eq_right hle]
            by_cases hib : i = b₀
            · subst hib; simp
            · have hi_not : i ∉ s := fun hi_s => hk ((hCastMemSubst b₀ i s).mpr ⟨hib, hi_s⟩)
              have hia : i ≠ a₀ := fun h => hi_not (h ▸ hSub (by simp))
              rw [if_neg (by tauto)]; exact hzSupp i hi_not
    have hZH10 : IsPreconnected K'.carrier := by
      have hContPsi : Continuous psiStep := by
        refine continuous_pi (fun k => ?_)
        refine Fin.lastCases ?_ ?_ k
        · dsimp only [psiStep]; simp only [Fin.snoc_last]
          exact continuous_const.mul ((continuous_apply a₀).min (continuous_apply b₀))
        · intro i
          dsimp only [psiStep]; simp only [Fin.snoc_castSucc]
          by_cases h : i = a₀ ∨ i = b₀ <;> simp only [h, ↓reduceIte]
          · exact (continuous_apply i).sub ((continuous_apply a₀).min (continuous_apply b₀))
          · exact continuous_apply i
      have hCarrierEq : K'.carrier = psiStep '' K.carrier := by
        ext w
        constructor
        · intro hw; exact ⟨ι w, hI1 hw, hPsiIncl w hw⟩
        · rintro ⟨z, ⟨t, ht, hz⟩, rfl⟩
          have hPS := hPsiSimplex (tetFinset t) z hz
          by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t
          · rcases hPS.2 h_ab with hA | hB
            · refine ⟨chordBisectMapTet (chordBisectSubst a₀) t,
                List.mem_flatMap.mpr ⟨t, ht, by simp [chordBisectTet, h_ab]⟩, ?_⟩
              rwa [hMapTetFinset]
            · refine ⟨chordBisectMapTet (chordBisectSubst b₀) t,
                List.mem_flatMap.mpr ⟨t, ht, by simp [chordBisectTet, h_ab]⟩, ?_⟩
              rwa [hMapTetFinset]
          · refine ⟨chordBisectMapTet Fin.castSucc t,
              List.mem_flatMap.mpr ⟨t, ht, by simp [chordBisectTet, h_ab]⟩, ?_⟩
            rw [hMapTetFinset]; exact hPS.1 h_ab
      rw [hCarrierEq]
      exact hPreconnK.image psiStep hContPsi.continuousOn
    have hZH11 : Set.MapsTo K'.baseMap K'.carrier M_carr := by
      intro w hw
      rw [← hI3 w]
      exact hMapsBaseK (hI1 hw)
    have hParentCenterMem : ∀ (v' : Fin K'.n) (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
        (t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
        t' ∈ chordBisectTet a₀ b₀ t → v' ∈ tetFinset t' →
        Fin.lastCases a₀ id v' ∈ tetFinset t := by
      intro v' t t' ht'_in hv'_mem
      refine Fin.lastCases ?_ ?_ v' hv'_mem
      · intro hLastMem
        rw [Fin.lastCases_last]
        by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t
        · exact h_ab (by simp)
        · simp only [chordBisectTet, h_ab, ↓reduceIte, List.mem_singleton] at ht'_in
          subst ht'_in
          rw [hMapTetFinset] at hLastMem
          rcases Finset.mem_image.mp hLastMem with ⟨u, _, huEq⟩
          exact False.elim (Fin.castSucc_ne_last u huEq)
      · intro u huMem
        rw [Fin.lastCases_castSucc]
        by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t
        · simp only [chordBisectTet, h_ab, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht'_in
          rcases ht'_in with rfl | rfl <;> rw [hMapTetFinset] at huMem
          · exact ((hCastMemSubst a₀ u (tetFinset t)).mp huMem).2
          · exact ((hCastMemSubst b₀ u (tetFinset t)).mp huMem).2
        · simp only [chordBisectTet, h_ab, ↓reduceIte, List.mem_singleton] at ht'_in
          subst ht'_in
          rw [hMapTetFinset] at huMem
          rcases Finset.mem_image.mp huMem with ⟨w, hw, hwEq⟩
          rwa [Fin.castSucc_inj.mp hwEq] at hw
    have hPosSubstDet : ∀ (P : Fin K.n → R3) (pos' : Fin (K.n + 1) → R3) (c d : Fin K.n)
        (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        t ∈ K.tets → c ≠ d → c ∈ tetFinset t → d ∈ tetFinset t →
        (∀ u : Fin K.n, pos' (Fin.castSucc u) = P u) →
        pos' (Fin.last K.n) = (1 / 2 : ℝ) • (P c + P d) →
        let t' := chordBisectMapTet (chordBisectSubst c) t
        det3Vec (pos' t'.2.1 - pos' t'.1)
          (pos' t'.2.2.1 - pos' t'.1) (pos' t'.2.2.2 - pos' t'.1) =
        (1 / 2 : ℝ) * det3Vec (P t.2.1 - P t.1) (P t.2.2.1 - P t.1) (P t.2.2.2 - P t.1) := by
      intro P pos' c d t ht hcd hc_mem hd_mem hCastEq hLastPos
      rcases hTetDistinct t (hTetCard4 t ht) with ⟨h01, h02, h03, h12, h13, h23⟩
      have hPosCast : ∀ u : Fin K.n, u ≠ c → pos' (chordBisectSubst c u) = P u := by
        intro u hne; dsimp only [chordBisectSubst]; rw [if_neg hne, hCastEq u]
      have hPosC : pos' (chordBisectSubst c c) = (1 / 2 : ℝ) • (P c + P d) := by
        dsimp only [chordBisectSubst]; rw [if_pos rfl, hLastPos]
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hc_mem hd_mem
      dsimp only [chordBisectMapTet]
      rcases hc_mem with rfl | rfl | rfl | rfl
      · rw [hPosC, hPosCast t.2.1 h01.symm, hPosCast t.2.2.1 h02.symm, hPosCast t.2.2.2 h03.symm, hVolMid0]
        rcases hd_mem with rfl | rfl | rfl | rfl
        · exact False.elim (hcd rfl)
        · rw [hVolZero _ _ _ _ (Or.inl rfl)]; ring
        · rw [hVolZero _ _ _ _ (Or.inr (Or.inl rfl))]; ring
        · rw [hVolZero _ _ _ _ (Or.inr (Or.inr (Or.inl rfl)))]; ring
      · rw [hPosCast t.1 h01, hPosC, hPosCast t.2.2.1 h12.symm, hPosCast t.2.2.2 h13.symm, hVolMid1]
        rcases hd_mem with rfl | rfl | rfl | rfl
        · rw [hVolZero _ _ _ _ (Or.inl rfl)]; ring
        · exact False.elim (hcd rfl)
        · rw [hVolZero _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; ring
        · rw [hVolZero _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]; ring
      · rw [hPosCast t.1 h02, hPosCast t.2.1 h12, hPosC, hPosCast t.2.2.2 h23.symm, hVolMid2]
        rcases hd_mem with rfl | rfl | rfl | rfl
        · rw [hVolZero _ _ _ _ (Or.inr (Or.inl rfl))]; ring
        · rw [hVolZero _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; ring
        · exact False.elim (hcd rfl)
        · rw [hVolZero _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]; ring
      · rw [hPosCast t.1 h03, hPosCast t.2.1 h13, hPosCast t.2.2.1 h23, hPosC, hVolMid3]
        rcases hd_mem with rfl | rfl | rfl | rfl
        · rw [hVolZero _ _ _ _ (Or.inr (Or.inr (Or.inl rfl)))]; ring
        · rw [hVolZero _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]; ring
        · rw [hVolZero _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]; ring
        · exact False.elim (hcd rfl)
    have hZH6 : ∀ v' : Fin K'.n,
        (∀ t' ∈ K'.tets, v' ∈ tetFinset t' →
          0 < det3Vec (K'.starPos v' t'.2.1 - K'.starPos v' t'.1)
            (K'.starPos v' t'.2.2.1 - K'.starPos v' t'.1)
            (K'.starPos v' t'.2.2.2 - K'.starPos v' t'.1)) ∧
        Set.InjOn (K'.starGeom v') (K'.closedStar v') := by
      intro v'
      let pc : Fin K.n := Fin.lastCases a₀ id v'
      refine ⟨?_, ?_⟩
      · intro t' ht' hv'_mem
        rcases List.mem_flatMap.mp ht' with ⟨t, ht_mem, ht'_in⟩
        have hpc_mem : pc ∈ tetFinset t := hParentCenterMem v' t t' ht'_in hv'_mem
        have hOldPos := (hZH6_K pc).1 t ht_mem hpc_mem
        by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t
        · simp only [chordBisectTet, h_ab, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht'_in
          rcases ht'_in with rfl | rfl
          · have hEq := hPosSubstDet (K.starPos pc) (K'.starPos v') a₀ b₀ t ht_mem hab
              (h_ab (by simp)) (h_ab (by simp))
              (fun u => by dsimp [K', zhChordBisectMan, pc]; rw [Fin.snoc_castSucc])
              (by dsimp [K', zhChordBisectMan, pc]; rw [Fin.snoc_last])
            linarith
          · have hEq := hPosSubstDet (K.starPos pc) (K'.starPos v') b₀ a₀ t ht_mem hab.symm
              (h_ab (by simp)) (h_ab (by simp))
              (fun u => by dsimp [K', zhChordBisectMan, pc]; rw [Fin.snoc_castSucc])
              (by dsimp [K', zhChordBisectMan, pc]; rw [Fin.snoc_last, add_comm])
            linarith
        · simp only [chordBisectTet, h_ab, ↓reduceIte, List.mem_singleton] at ht'_in
          subst ht'_in
          dsimp only [K', zhChordBisectMan, chordBisectMapTet]
          simp only [Fin.snoc_castSucc]
          exact hOldPos
      · have hMapsStar : Set.MapsTo ι (K'.closedStar v') (K.closedStar pc) := by
          rintro w ⟨t', ht', hv'_mem, hw_mem⟩
          rcases List.mem_flatMap.mp ht' with ⟨t, ht_mem, ht'_in⟩
          have hpc_mem : pc ∈ tetFinset t := hParentCenterMem v' t t' ht'_in hv'_mem
          refine ⟨t, ht_mem, hpc_mem, ?_⟩
          by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t
          · simp only [chordBisectTet, h_ab, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht'_in
            rcases ht'_in with rfl | rfl <;> rw [hMapTetFinset] at hw_mem
            · exact hInclSimplexSubst (tetFinset t) a₀ h_ab (Set.mem_image_of_mem ι hw_mem)
            · exact hInclSimplexSubst (tetFinset t) b₀ h_ab (Set.mem_image_of_mem ι hw_mem)
          · simp only [chordBisectTet, h_ab, ↓reduceIte, List.mem_singleton] at ht'_in
            subst ht'_in
            rw [hMapTetFinset] at hw_mem
            exact hInclSimplexCast (tetFinset t) (Set.mem_image_of_mem ι hw_mem)
        intro w₁ hw₁ w₂ hw₂ hGeomEq
        have hw₁_car : w₁ ∈ K'.carrier := by rcases hw₁ with ⟨t', ht', _, hw⟩; exact ⟨t', ht', hw⟩
        have hw₂_car : w₂ ∈ K'.carrier := by rcases hw₂ with ⟨t', ht', _, hw⟩; exact ⟨t', ht', hw⟩
        have hGeomIncl : K.starGeom pc (ι w₁) = K.starGeom pc (ι w₂) := by
          dsimp only [pc]; rw [hStarGeomEq v' w₁, hStarGeomEq v' w₂, hGeomEq]
        exact hI2 hw₁_car hw₂_car ((hZH6_K pc).2 (hMapsStar hw₁) (hMapsStar hw₂) hGeomIncl)
    have hZH5 : ∀ t'₁ ∈ K'.tets, ∀ t'₂ ∈ K'.tets, t'₁ ≠ t'₂ → ∀ a' b' c' : Fin K'.n,
        ¬ (zhTetHasOrientedFace t'₁ a' b' c' = true ∧ zhTetHasOrientedFace t'₂ a' b' c' = true) := by
      rintro t'₁ ht'₁ t'₂ ht'₂ ht'_ne a' b' c' ⟨hOri₁, hOri₂⟩
      obtain ⟨hCardF', hSubF'₁, _⟩ := hOriFaceProps t'₁ (hZH3 t'₁ ht'₁) a' b' c' hOri₁
      obtain ⟨_, hSubF'₂, _⟩ := hOriFaceProps t'₂ (hZH3 t'₂ ht'₂) a' b' c' hOri₂
      let F' : Finset (Fin (K.n + 1)) := {a', b', c'}
      rcases List.mem_flatMap.mp ht'₁ with ⟨t₁, ht₁, ht'₁_in⟩
      rcases List.mem_flatMap.mp ht'₂ with ⟨t₂, ht₂, ht'₂_in⟩
      by_cases hSameT : t₁ = t₂
      · subst hSameT
        by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t₁
        · simp only [chordBisectTet, h_ab, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht'₁_in ht'₂_in
          let t_A := chordBisectMapTet (chordBisectSubst a₀) t₁
          let t_B := chordBisectMapTet (chordBisectSubst b₀) t₁
          have htA_mem : t_A ∈ K'.tets := List.mem_flatMap.mpr ⟨t₁, ht₁, by simp [t_A, chordBisectTet, h_ab]⟩
          have htB_mem : t_B ∈ K'.tets := List.mem_flatMap.mpr ⟨t₁, ht₁, by simp [t_B, chordBisectTet, h_ab]⟩
          have hOriAB : zhTetHasOrientedFace t_A a' b' c' = true ∧ zhTetHasOrientedFace t_B a' b' c' = true := by
            rcases ht'₁_in with rfl | rfl <;> rcases ht'₂_in with rfl | rfl
            · exact False.elim (ht'_ne rfl)
            · exact ⟨hOri₁, hOri₂⟩
            · exact ⟨hOri₂, hOri₁⟩
            · exact False.elim (ht'_ne rfl)
          obtain ⟨_, hSubA, hDetOppA⟩ := hOriFaceProps t_A (hZH3 t_A htA_mem) a' b' c' hOriAB.1
          obtain ⟨_, hSubB, hDetOppB⟩ := hOriFaceProps t_B (hZH3 t_B htB_mem) a' b' c' hOriAB.2
          have hb_tA : Fin.castSucc b₀ ∈ tetFinset t_A := by
            rw [hMapTetFinset]; exact (hCastMemSubst a₀ b₀ (tetFinset t₁)).mpr ⟨hab.symm, h_ab (by simp)⟩
          have hb_not_F' : Fin.castSucc b₀ ∉ F' := fun h => by
            have hb_tB := hSubB h; rw [hMapTetFinset] at hb_tB; exact hCastNotMemSubst b₀ (tetFinset t₁) hb_tB
          have ha_tB : Fin.castSucc a₀ ∈ tetFinset t_B := by
            rw [hMapTetFinset]; exact (hCastMemSubst b₀ a₀ (tetFinset t₁)).mpr ⟨hab, h_ab (by simp)⟩
          have ha_not_F' : Fin.castSucc a₀ ∉ F' := fun h => by
            have ha_tA := hSubA h; rw [hMapTetFinset] at ha_tA; exact hCastNotMemSubst a₀ (tetFinset t₁) ha_tA
          have hLast_F' : Fin.last K.n ∈ F' := by
            by_contra hNoL
            have hSubRem : F' ⊆ (tetFinset t₁ \ {a₀, b₀}).image Fin.castSucc := by
              intro k hk
              refine Fin.lastCases ?_ ?_ k hk
              · intro hL; exact False.elim (hNoL hL)
              · intro u huF
                have huA := hSubA huF; rw [hMapTetFinset, hCastMemSubst] at huA
                have huB := hSubB huF; rw [hMapTetFinset, hCastMemSubst] at huB
                exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨huA.2, by simp [huA.1, huB.1]⟩)
            have hcRem : ((tetFinset t₁ \ {a₀, b₀}).image Fin.castSucc).card = 2 := by
              rw [Finset.card_image_of_injective _ (Fin.castSucc_injective K.n),
                  Finset.card_sdiff, Finset.inter_eq_left.mpr h_ab, hTetCard4 t₁ ht₁, Finset.card_pair hab]
            have hle := Finset.card_le_card hSubRem
            rw [hCardF', hcRem] at hle; omega
          let P : Fin K'.n → R3 := K'.starPos (Fin.last K.n)
          have hLast_tA : Fin.last K.n ∈ tetFinset t_A := by
            rw [hMapTetFinset]; exact (hLastMemSubst a₀ (tetFinset t₁)).mpr (h_ab (by simp))
          have hLast_tB : Fin.last K.n ∈ tetFinset t_B := by
            rw [hMapTetFinset]; exact (hLastMemSubst b₀ (tetFinset t₁)).mpr (h_ab (by simp))
          have hDA_pos : 0 < det3Vec (P t_A.2.1 - P t_A.1) (P t_A.2.2.1 - P t_A.1) (P t_A.2.2.2 - P t_A.1) :=
            (hZH6 (Fin.last K.n)).1 t_A htA_mem hLast_tA
          have hDB_pos : 0 < det3Vec (P t_B.2.1 - P t_B.1) (P t_B.2.2.1 - P t_B.1) (P t_B.2.2.2 - P t_B.1) :=
            (hZH6 (Fin.last K.n)).1 t_B htB_mem hLast_tB
          have hOppA := hDetOppA P (Fin.castSucc b₀) hb_tA hb_not_F'
          have hOppB := hDetOppB P (Fin.castSucc a₀) ha_tB ha_not_F'
          have hPLast : P (Fin.last K.n) = (1 / 2 : ℝ) • (P (Fin.castSucc a₀) + P (Fin.castSucc b₀)) := by
            dsimp only [P, K', zhChordBisectMan]
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
          have hMidDet : det3Vec (P b' - P a') (P c' - P a') (P (Fin.last K.n) - P a') =
              (1 / 2 : ℝ) * det3Vec (P b' - P a') (P c' - P a') (P (Fin.castSucc a₀) - P a') +
              (1 / 2 : ℝ) * det3Vec (P b' - P a') (P c' - P a') (P (Fin.castSucc b₀) - P a') := by
            rw [hPLast]; exact hVolMid3 (P a') (P b') (P c') (P (Fin.castSucc a₀)) (P (Fin.castSucc b₀))
          have hZeroLast : det3Vec (P b' - P a') (P c' - P a') (P (Fin.last K.n) - P a') = 0 := by
            simp only [F', Finset.mem_insert, Finset.mem_singleton] at hLast_F'
            rcases hLast_F' with rfl | rfl | rfl
            · exact hVolZero _ _ _ _ (Or.inr (Or.inr (Or.inl rfl)))
            · exact hVolZero _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
            · exact hVolZero _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
          linarith
        · simp only [chordBisectTet, h_ab, ↓reduceIte, List.mem_singleton] at ht'₁_in ht'₂_in
          exact ht'_ne (ht'₁_in.trans ht'₂_in.symm)
      · have hPullCast : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
            (t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) (x y z : Fin K.n),
            t ∈ K.tets → t' ∈ chordBisectTet a₀ b₀ t →
            ({Fin.castSucc x, Fin.castSucc y, Fin.castSucc z} : Finset (Fin (K.n + 1))) ⊆ tetFinset t' →
            zhTetHasOrientedFace t' (Fin.castSucc x) (Fin.castSucc y) (Fin.castSucc z) = true →
            zhTetHasOrientedFace t x y z = true := by
          intro t t' x y z _ ht'_in hSubXYZ hOriXYZ
          by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t
          · simp only [chordBisectTet, h_ab, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht'_in
            rcases ht'_in with rfl | rfl
            · rw [hMapTetFinset] at hSubXYZ
              have hxa : x ≠ a₀ := ((hCastMemSubst a₀ x (tetFinset t)).mp (hSubXYZ (by simp))).1
              have hya : y ≠ a₀ := ((hCastMemSubst a₀ y (tetFinset t)).mp (hSubXYZ (by simp))).1
              have hza : z ≠ a₀ := ((hCastMemSubst a₀ z (tetFinset t)).mp (hSubXYZ (by simp))).1
              have hEqX : Fin.castSucc x = chordBisectSubst a₀ x := by simp [chordBisectSubst, hxa]
              have hEqY : Fin.castSucc y = chordBisectSubst a₀ y := by simp [chordBisectSubst, hya]
              have hEqZ : Fin.castSucc z = chordBisectSubst a₀ z := by simp [chordBisectSubst, hza]
              rw [hEqX, hEqY, hEqZ, hOriMapInj (chordBisectSubst a₀) (hSubstInj a₀)] at hOriXYZ
              exact hOriXYZ
            · rw [hMapTetFinset] at hSubXYZ
              have hxb : x ≠ b₀ := ((hCastMemSubst b₀ x (tetFinset t)).mp (hSubXYZ (by simp))).1
              have hyb : y ≠ b₀ := ((hCastMemSubst b₀ y (tetFinset t)).mp (hSubXYZ (by simp))).1
              have hzb : z ≠ b₀ := ((hCastMemSubst b₀ z (tetFinset t)).mp (hSubXYZ (by simp))).1
              have hEqX : Fin.castSucc x = chordBisectSubst b₀ x := by simp [chordBisectSubst, hxb]
              have hEqY : Fin.castSucc y = chordBisectSubst b₀ y := by simp [chordBisectSubst, hyb]
              have hEqZ : Fin.castSucc z = chordBisectSubst b₀ z := by simp [chordBisectSubst, hzb]
              rw [hEqX, hEqY, hEqZ, hOriMapInj (chordBisectSubst b₀) (hSubstInj b₀)] at hOriXYZ
              exact hOriXYZ
          · simp only [chordBisectTet, h_ab, ↓reduceIte, List.mem_singleton] at ht'_in
            subst ht'_in
            rwa [hOriMapInj Fin.castSucc (Fin.castSucc_injective K.n)] at hOriXYZ
        by_cases hLastF : Fin.last K.n ∈ F'
        · have hFromSubst : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
              (t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
              t' ∈ chordBisectTet a₀ b₀ t → Fin.last K.n ∈ tetFinset t' →
              ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t ∧
              ∃ d ∈ ({a₀, b₀} : Finset (Fin K.n)), t' = chordBisectMapTet (chordBisectSubst d) t := by
            intro t t' ht'_in hL_in
            by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t
            · simp only [chordBisectTet, h_ab, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht'_in
              refine ⟨h_ab, ?_⟩
              rcases ht'_in with rfl | rfl
              · exact ⟨a₀, by simp, rfl⟩
              · exact ⟨b₀, by simp, rfl⟩
            · simp only [chordBisectTet, h_ab, ↓reduceIte, List.mem_singleton] at ht'_in
              subst ht'_in; rw [hMapTetFinset] at hL_in
              rcases Finset.mem_image.mp hL_in with ⟨u, _, huEq⟩
              exact False.elim (Fin.castSucc_ne_last u huEq)
          obtain ⟨h_ab₁, d₁, hd₁_mem, rfl⟩ := hFromSubst t₁ t'₁ ht'₁_in (hSubF'₁ hLastF)
          obtain ⟨h_ab₂, d₂, hd₂_mem, rfl⟩ := hFromSubst t₂ t'₂ ht'₂_in (hSubF'₂ hLastF)
          by_cases hd_eq : d₁ = d₂
          · subst hd_eq
            let φ := chordBisectSubst d₁
            rw [hMapTetFinset] at hSubF'₁
            rcases Finset.mem_image.mp (hSubF'₁ (show a' ∈ F' by simp [F'])) with ⟨a, _, ha_eq⟩
            rcases Finset.mem_image.mp (hSubF'₁ (show b' ∈ F' by simp [F'])) with ⟨b, _, hb_eq⟩
            rcases Finset.mem_image.mp (hSubF'₁ (show c' ∈ F' by simp [F'])) with ⟨c, _, hc_eq⟩
            rw [← ha_eq, ← hb_eq, ← hc_eq, hOriMapInj φ (hSubstInj d₁)] at hOri₁ hOri₂
            exact hZH5_K t₁ ht₁ t₂ ht₂ hSameT a b c ⟨hOri₁, hOri₂⟩
          · have ha_notF : Fin.castSucc a₀ ∉ F' := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hd₁_mem hd₂_mem
              rcases hd₁_mem with rfl | rfl <;> rcases hd₂_mem with rfl | rfl
              · exact False.elim (hd_eq rfl)
              · exact fun h => hCastNotMemSubst d₁ (tetFinset t₁) (hMapTetFinset _ _ ▸ hSubF'₁ h)
              · exact fun h => hCastNotMemSubst d₂ (tetFinset t₂) (hMapTetFinset _ _ ▸ hSubF'₂ h)
              · exact False.elim (hd_eq rfl)
            have hb_notF : Fin.castSucc b₀ ∉ F' := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hd₁_mem hd₂_mem
              rcases hd₁_mem with rfl | rfl <;> rcases hd₂_mem with rfl | rfl
              · exact False.elim (hd_eq rfl)
              · exact fun h => hCastNotMemSubst d₂ (tetFinset t₂) (hMapTetFinset _ _ ▸ hSubF'₂ h)
              · exact fun h => hCastNotMemSubst d₁ (tetFinset t₁) (hMapTetFinset _ _ ▸ hSubF'₁ h)
              · exact False.elim (hd_eq rfl)
            let S₀ : Finset (Fin K.n) := Finset.univ.filter (fun u => Fin.castSucc u ∈ F')
            have hF'_eq : F' = S₀.image Fin.castSucc ∪ {Fin.last K.n} := by
              ext k; refine Fin.lastCases ?_ ?_ k
              · simp [hLastF, Fin.castSucc_ne_last]
              · intro u; simp [S₀, Fin.castSucc_inj, (Fin.castSucc_ne_last u).symm]
            have hDisjS₀ : Disjoint (S₀.image Fin.castSucc) {Fin.last K.n} := by
              rw [Finset.disjoint_singleton_right]; intro hm
              rcases Finset.mem_image.mp hm with ⟨u, _, huEq⟩; exact Fin.castSucc_ne_last u huEq
            have hCardS₀ : S₀.card = 2 := by
              have hc := congrArg Finset.card hF'_eq
              rw [hCardF', Finset.card_union_of_disjoint hDisjS₀,
                  Finset.card_image_of_injective _ (Fin.castSucc_injective K.n), Finset.card_singleton] at hc
              omega
            have hDisjAB : Disjoint S₀ {a₀, b₀} := by
              rw [Finset.disjoint_left]; intro u hu h_in
              simp only [Finset.mem_insert, Finset.mem_singleton] at h_in
              rcases h_in with rfl | rfl
              · exact ha_notF (Finset.mem_filter.mp hu).2
              · exact hb_notF (Finset.mem_filter.mp hu).2
            have hCardQ : (S₀ ∪ {a₀, b₀}).card = 4 := by
              rw [Finset.card_union_of_disjoint hDisjAB, hCardS₀, Finset.card_pair hab]
            have hSubQ₁ : S₀ ∪ {a₀, b₀} ⊆ tetFinset t₁ := Finset.union_subset
              (fun u hu => ((hCastMemSubst d₁ u (tetFinset t₁)).mp
                (hMapTetFinset _ _ ▸ hSubF'₁ (Finset.mem_filter.mp hu).2)).2) h_ab₁
            have hSubQ₂ : S₀ ∪ {a₀, b₀} ⊆ tetFinset t₂ := Finset.union_subset
              (fun u hu => ((hCastMemSubst d₂ u (tetFinset t₂)).mp
                (hMapTetFinset _ _ ▸ hSubF'₂ (Finset.mem_filter.mp hu).2)).2) h_ab₂
            have hEqT₁ : tetFinset t₁ = S₀ ∪ {a₀, b₀} :=
              (Finset.eq_of_subset_of_card_le hSubQ₁ (by rw [hTetCard4 t₁ ht₁, hCardQ])).symm
            have hEqT₂ : tetFinset t₂ = S₀ ∪ {a₀, b₀} :=
              (Finset.eq_of_subset_of_card_le hSubQ₂ (by rw [hTetCard4 t₂ ht₂, hCardQ])).symm
            exact hSameT ((List.nodup_map_iff_inj_on hNodupTets).mp hNodupMap t₁ ht₁ t₂ ht₂
              (hEqT₁.trans hEqT₂.symm))
        · have hExCast : ∀ x' ∈ F', ∃ x : Fin K.n, x' = Fin.castSucc x := by
            intro x' hx'
            refine Fin.lastCases ?_ ?_ x' hx'
            · intro hL; exact False.elim (hLastF hL)
            · intro x _; exact ⟨x, rfl⟩
          obtain ⟨a, rfl⟩ := hExCast a' (by simp [F'])
          obtain ⟨b, rfl⟩ := hExCast b' (by simp [F'])
          obtain ⟨c, rfl⟩ := hExCast c' (by simp [F'])
          exact hZH5_K t₁ ht₁ t₂ ht₂ hSameT a b c
            ⟨hPullCast t₁ t'₁ a b c ht₁ ht'₁_in hSubF'₁ hOri₁,
             hPullCast t₂ t'₂ a b c ht₂ ht'₂_in hSubF'₂ hOri₂⟩
    have hCountCast : ∀ f₀ : Finset (Fin K.n),
        f₀.card = 3 → ¬ (({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀) →
        (K'.tets.filter (fun t' => decide (f₀.image Fin.castSucc ⊆ tetFinset t'))).length =
        (K.tets.filter (fun t => decide (f₀ ⊆ tetFinset t))).length := by
      intro f₀ hf₀_card hNotAB
      dsimp only [K', zhChordBisectMan]
      rw [List.filter_flatMap]
      have hPerTet : ∀ t ∈ K.tets,
          ((chordBisectTet a₀ b₀ t).filter
            (fun t' => decide (f₀.image Fin.castSucc ⊆ tetFinset t'))).length =
          if decide (f₀ ⊆ tetFinset t) = true then 1 else 0 := by
        intro t ht
        by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t
        · simp only [chordBisectTet, h_ab, ↓reduceIte]
          by_cases hf_sub : f₀ ⊆ tetFinset t
          · have hCardT : (tetFinset t).card = 4 := hTetCard4 t ht
            have hOneIn : a₀ ∈ f₀ ∨ b₀ ∈ f₀ := by
              by_contra hNeither
              push_neg at hNeither
              have hf_erase : f₀ ⊆ ((tetFinset t).erase a₀).erase b₀ := by
                intro x hx
                simp [hf_sub hx, show x ≠ a₀ from fun h => hNeither.1 (h ▸ hx),
                  show x ≠ b₀ from fun h => hNeither.2 (h ▸ hx)]
              have hc1 : ((tetFinset t).erase a₀).card = 3 := by
                rw [Finset.card_erase_of_mem (h_ab (by simp)), hCardT]
              have hc2 : (((tetFinset t).erase a₀).erase b₀).card = 2 := by
                rw [Finset.card_erase_of_mem
                  (Finset.mem_erase.mpr ⟨hab.symm, h_ab (by simp)⟩), hc1]
              have hle := Finset.card_le_card hf_erase
              omega
            rcases hOneIn with ha_in | hb_in
            · have hb_not : b₀ ∉ f₀ := fun hb_in => hNotAB (by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption)
              have hSubB : f₀.image Fin.castSucc ⊆ tetFinset (chordBisectMapTet (chordBisectSubst b₀) t) := by
                rw [hMapTetFinset, ← hImageSubstOfNotMem b₀ f₀ hb_not]
                exact Finset.image_subset_image hf_sub
              have hNotSubA : ¬ (f₀.image Fin.castSucc ⊆ tetFinset (chordBisectMapTet (chordBisectSubst a₀) t)) := by
                rw [hMapTetFinset]; intro hSubA
                exact hCastNotMemSubst a₀ (tetFinset t) (hSubA (Finset.mem_image_of_mem _ ha_in))
              simp [hf_sub, hSubB, hNotSubA]
            · have ha_not : a₀ ∉ f₀ := fun ha_in => hNotAB (by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption)
              have hSubA : f₀.image Fin.castSucc ⊆ tetFinset (chordBisectMapTet (chordBisectSubst a₀) t) := by
                rw [hMapTetFinset, ← hImageSubstOfNotMem a₀ f₀ ha_not]
                exact Finset.image_subset_image hf_sub
              have hNotSubB : ¬ (f₀.image Fin.castSucc ⊆ tetFinset (chordBisectMapTet (chordBisectSubst b₀) t)) := by
                rw [hMapTetFinset]; intro hSubB
                exact hCastNotMemSubst b₀ (tetFinset t) (hSubB (Finset.mem_image_of_mem _ hb_in))
              simp [hf_sub, hSubA, hNotSubB]
          · have hNotA : ¬ (f₀.image Fin.castSucc ⊆ tetFinset (chordBisectMapTet (chordBisectSubst a₀) t)) := by
              rw [hMapTetFinset]; intro hSubA
              exact hf_sub (fun u hu => ((hCastMemSubst a₀ u (tetFinset t)).mp (hSubA (Finset.mem_image_of_mem _ hu))).2)
            have hNotB : ¬ (f₀.image Fin.castSucc ⊆ tetFinset (chordBisectMapTet (chordBisectSubst b₀) t)) := by
              rw [hMapTetFinset]; intro hSubB
              exact hf_sub (fun u hu => ((hCastMemSubst b₀ u (tetFinset t)).mp (hSubB (Finset.mem_image_of_mem _ hu))).2)
            simp [hf_sub, hNotA, hNotB]
        · simp only [chordBisectTet, h_ab, ↓reduceIte, List.filter_cons, List.filter_nil,
            hMapTetFinset, Finset.image_subset_image_iff (Fin.castSucc_injective K.n)]
          by_cases hf_sub : f₀ ⊆ tetFinset t <;> simp [hf_sub]
      rw [List.length_flatMap]
      exact (congrArg List.sum (List.map_congr_left hPerTet)).trans
        (hSumFilterLen K.tets (fun t => decide (f₀ ⊆ tetFinset t)))
    have hCountSubst : ∀ (f₀ : Finset (Fin K.n)) (c d : Fin K.n),
        ({c, d} : Finset (Fin K.n)) = {a₀, b₀} →
        ({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀ →
        (K'.tets.filter (fun t' => decide (f₀.image (chordBisectSubst d) ⊆ tetFinset t'))).length =
        (K.tets.filter (fun t => decide (f₀ ⊆ tetFinset t))).length := by
      intro f₀ c d hcdEq h_ab_f₀
      have hc_f₀ : c ∈ f₀ := h_ab_f₀ (hcdEq ▸ by simp)
      have hcd_ne : c ≠ d := by
        intro hEq; subst hEq
        have hcard := congrArg Finset.card hcdEq
        simp only [Finset.mem_singleton, Finset.insert_eq_of_mem, Finset.card_singleton,
          Finset.card_pair hab] at hcard; omega
      have hcd_cases : (c = a₀ ∧ d = b₀) ∨ (c = b₀ ∧ d = a₀) := by
        have hc_mem : c ∈ ({a₀, b₀} : Finset (Fin K.n)) := hcdEq ▸ by simp
        have hd_mem : d ∈ ({a₀, b₀} : Finset (Fin K.n)) := hcdEq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem hd_mem
        rcases hc_mem with hc | hc <;> rcases hd_mem with hd | hd
        · exact False.elim (hcd_ne (hc.trans hd.symm))
        · exact Or.inl ⟨hc, hd⟩
        · exact Or.inr ⟨hc, hd⟩
        · exact False.elim (hcd_ne (hc.trans hd.symm))
      dsimp only [K', zhChordBisectMan]
      rw [List.filter_flatMap]
      have hPerTet : ∀ t ∈ K.tets,
          ((chordBisectTet a₀ b₀ t).filter
            (fun t' => decide (f₀.image (chordBisectSubst d) ⊆ tetFinset t'))).length =
          if decide (f₀ ⊆ tetFinset t) = true then 1 else 0 := by
        intro t _
        by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t
        · simp only [chordBisectTet, h_ab, ↓reduceIte]
          rcases hcd_cases with ⟨hc, hd⟩ | ⟨hc, hd⟩
          · rw [hd]
            have ha_f₀ : a₀ ∈ f₀ := hc ▸ hc_f₀
            have hNotA : ¬ (f₀.image (chordBisectSubst b₀) ⊆ (tetFinset t).image (chordBisectSubst a₀)) := by
              intro hSub
              exact hCastNotMemSubst a₀ (tetFinset t) (hSub ((hCastMemSubst b₀ a₀ f₀).mpr ⟨hab, ha_f₀⟩))
            simp only [List.filter_cons, List.filter_nil, hMapTetFinset, Finset.image_subset_image_iff (hSubstInj b₀)]
            by_cases hf : f₀ ⊆ tetFinset t <;> simp [hf, hNotA]
          · rw [hd]
            have hb_f₀ : b₀ ∈ f₀ := hc ▸ hc_f₀
            have hNotB : ¬ (f₀.image (chordBisectSubst a₀) ⊆ (tetFinset t).image (chordBisectSubst b₀)) := by
              intro hSub
              exact hCastNotMemSubst b₀ (tetFinset t) (hSub ((hCastMemSubst a₀ b₀ f₀).mpr ⟨hab.symm, hb_f₀⟩))
            simp only [List.filter_cons, List.filter_nil, hMapTetFinset, Finset.image_subset_image_iff (hSubstInj a₀)]
            by_cases hf : f₀ ⊆ tetFinset t <;> simp [hf, hNotB]
        · simp only [chordBisectTet, h_ab, ↓reduceIte]
          have hNotSub : ¬ (f₀ ⊆ tetFinset t) := fun hf => h_ab (h_ab_f₀.trans hf)
          have hNotCast : ¬ (f₀.image (chordBisectSubst d) ⊆ tetFinset (chordBisectMapTet Fin.castSucc t)) := by
            rw [hMapTetFinset]; intro hSub
            have hLast : Fin.last K.n ∈ f₀.image (chordBisectSubst d) :=
              (hLastMemSubst d f₀).mpr (h_ab_f₀ (hcdEq ▸ by simp))
            rcases Finset.mem_image.mp (hSub hLast) with ⟨u, _, huEq⟩
            exact Fin.castSucc_ne_last u huEq
          simp [hNotSub, hNotCast]
      rw [List.length_flatMap]
      exact (congrArg List.sum (List.map_congr_left hPerTet)).trans
        (hSumFilterLen K.tets (fun t => decide (f₀ ⊆ tetFinset t)))
    have hClassifyFace3 : ∀ f' : Finset (Fin K'.n),
        f'.card = 3 → K'.isSimplexOf f' →
        (∃ f₀ : Finset (Fin K.n), f₀.card = 3 ∧ K.isSimplexOf f₀ ∧
          ¬ (({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀) ∧ f' = f₀.image Fin.castSucc) ∨
        (∃ (f₀ : Finset (Fin K.n)) (c d : Fin K.n), f₀.card = 3 ∧ K.isSimplexOf f₀ ∧
          ({c, d} : Finset (Fin K.n)) = {a₀, b₀} ∧
          ({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀ ∧ f' = f₀.image (chordBisectSubst d)) ∨
        ((K'.tets.filter (fun t' => decide (f' ⊆ tetFinset t'))).length = 2 ∧
          Fin.last K.n ∈ f' ∧ Fin.castSucc a₀ ∉ f' ∧ Fin.castSucc b₀ ∉ f') := by
      intro f' hf'_card ⟨_, t'_w, ht'_w, hf'_sub⟩
      have hNotBothF : ¬ (({Fin.castSucc a₀, Fin.castSucc b₀} : Finset (Fin (K.n + 1))) ⊆ f') :=
        fun h => hNoBoth t'_w ht'_w (h.trans hf'_sub)
      let S₀ : Finset (Fin K.n) := Finset.univ.filter (fun u => Fin.castSucc u ∈ f')
      by_cases hLast : Fin.last K.n ∈ f'
      · have hf'_eq : f' = S₀.image Fin.castSucc ∪ {Fin.last K.n} := by
          ext k; refine Fin.lastCases ?_ ?_ k
          · simp [hLast, Fin.castSucc_ne_last]
          · intro u; simp [S₀, Fin.castSucc_inj, (Fin.castSucc_ne_last u).symm]
        have hDisjS₀ : Disjoint (S₀.image Fin.castSucc) {Fin.last K.n} := by
          rw [Finset.disjoint_singleton_right]; intro hMem
          rcases Finset.mem_image.mp hMem with ⟨u, _, huEq⟩; exact Fin.castSucc_ne_last u huEq
        have hCardS₀ : S₀.card = 2 := by
          have hc := congrArg Finset.card hf'_eq
          rw [hf'_card, Finset.card_union_of_disjoint hDisjS₀,
            Finset.card_image_of_injective _ (Fin.castSucc_injective K.n), Finset.card_singleton] at hc
          omega
        have hParentSub : ∃ t ∈ K.tets, S₀ ∪ {a₀, b₀} ⊆ tetFinset t := by
          rcases List.mem_flatMap.mp ht'_w with ⟨t, ht, ht'_in⟩
          by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t
          · simp only [chordBisectTet, h_ab, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht'_in
            refine ⟨t, ht, Finset.union_subset (fun u hu => ?_) h_ab⟩
            have hu' : Fin.castSucc u ∈ tetFinset t'_w := hf'_sub (Finset.mem_filter.mp hu).2
            rcases ht'_in with rfl | rfl <;> rw [hMapTetFinset] at hu'
            · exact ((hCastMemSubst a₀ u (tetFinset t)).mp hu').2
            · exact ((hCastMemSubst b₀ u (tetFinset t)).mp hu').2
          · simp only [chordBisectTet, h_ab, ↓reduceIte, List.mem_singleton] at ht'_in
            subst ht'_in
            have hL : Fin.last K.n ∈ (tetFinset t).image Fin.castSucc :=
              hMapTetFinset Fin.castSucc t ▸ hf'_sub hLast
            rcases Finset.mem_image.mp hL with ⟨u, _, huEq⟩
            exact False.elim (Fin.castSucc_ne_last u huEq)
        obtain ⟨t_p, ht_p, hSub_p⟩ := hParentSub
        by_cases haS₀ : a₀ ∈ S₀
        · have hbS₀ : b₀ ∉ S₀ := fun hb => hNotBothF (by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact (Finset.mem_filter.mp haS₀).2
            · exact (Finset.mem_filter.mp hb).2)
          let f₀ : Finset (Fin K.n) := S₀ ∪ {b₀}
          have hf₀_card : f₀.card = 3 := by
            dsimp only [f₀]
            rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hbS₀), hCardS₀, Finset.card_singleton]
          have hf₀_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀ := by
            intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · exact Finset.mem_union_left _ haS₀
            · exact Finset.mem_union_right _ (by simp)
          have hf'_img : f' = f₀.image (chordBisectSubst b₀) := by
            rw [hf'_eq]; ext k; refine Fin.lastCases ?_ ?_ k
            · simp [hLastMemSubst, show b₀ ∈ f₀ from Finset.mem_union_right _ (by simp)]
            · intro u
              simp only [Finset.mem_union, Finset.mem_image, Fin.castSucc_inj, exists_eq_right,
                Finset.mem_singleton, (Fin.castSucc_ne_last u).symm, or_false, hCastMemSubst]
              dsimp only [f₀]; simp only [Finset.mem_union, Finset.mem_singleton]
              by_cases hub : u = b₀
              · subst hub; simp [hbS₀]
              · simp [hub]
          exact Or.inr (Or.inl ⟨f₀, a₀, b₀, hf₀_card,
            ⟨⟨a₀, hf₀_ab (by simp)⟩, t_p, ht_p,
              (Finset.union_subset_union_right (by simp : ({b₀} : Finset (Fin K.n)) ⊆ {a₀, b₀})).trans hSub_p⟩,
            rfl, hf₀_ab, hf'_img⟩)
        · by_cases hbS₀ : b₀ ∈ S₀
          · let f₀ : Finset (Fin K.n) := S₀ ∪ {a₀}
            have hf₀_card : f₀.card = 3 := by
              dsimp only [f₀]
              rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr haS₀), hCardS₀, Finset.card_singleton]
            have hf₀_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀ := by
              intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl
              · exact Finset.mem_union_right _ (by simp)
              · exact Finset.mem_union_left _ hbS₀
            have hf'_img : f' = f₀.image (chordBisectSubst a₀) := by
              rw [hf'_eq]; ext k; refine Fin.lastCases ?_ ?_ k
              · simp [hLastMemSubst, show a₀ ∈ f₀ from Finset.mem_union_right _ (by simp)]
              · intro u
                simp only [Finset.mem_union, Finset.mem_image, Fin.castSucc_inj, exists_eq_right,
                  Finset.mem_singleton, (Fin.castSucc_ne_last u).symm, or_false, hCastMemSubst]
                dsimp only [f₀]; simp only [Finset.mem_union, Finset.mem_singleton]
                by_cases hua : u = a₀
                · subst hua; simp [haS₀]
                · simp [hua]
            exact Or.inr (Or.inl ⟨f₀, b₀, a₀, hf₀_card,
              ⟨⟨a₀, hf₀_ab (by simp)⟩, t_p, ht_p,
                (Finset.union_subset_union_right (by simp : ({a₀} : Finset (Fin K.n)) ⊆ {a₀, b₀})).trans hSub_p⟩,
              Finset.pair_comm b₀ a₀, hf₀_ab, hf'_img⟩)
          · right; right
            have haNotF : Fin.castSucc a₀ ∉ f' := fun h => haS₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hbNotF : Fin.castSucc b₀ ∉ f' := fun h => hbS₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            refine ⟨?_, hLast, haNotF, hbNotF⟩
            let Q : Finset (Fin K.n) := S₀ ∪ {a₀, b₀}
            have hDisjQ : Disjoint S₀ {a₀, b₀} := by
              rw [Finset.disjoint_left]; intro u hu h_ab
              simp only [Finset.mem_insert, Finset.mem_singleton] at h_ab
              rcases h_ab with rfl | rfl
              · exact haS₀ hu
              · exact hbS₀ hu
            have hCardQ : Q.card = 4 := by
              dsimp only [Q]; rw [Finset.card_union_of_disjoint hDisjQ, hCardS₀, Finset.card_pair hab]
            have hEqTp : tetFinset t_p = Q :=
              (Finset.eq_of_subset_of_card_le hSub_p (by rw [hTetCard4 t_p ht_p, hCardQ])).symm
            dsimp only [K', zhChordBisectMan]
            rw [List.filter_flatMap, List.length_flatMap]
            have hPerTet : ∀ t ∈ K.tets,
                ((chordBisectTet a₀ b₀ t).filter (fun t' => decide (f' ⊆ tetFinset t'))).length =
                if t = t_p then 2 else 0 := by
              intro t ht
              by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t
              · simp only [chordBisectTet, h_ab, ↓reduceIte]
                by_cases hEqT : t = t_p
                · subst hEqT
                  have hSubA : f' ⊆ tetFinset (chordBisectMapTet (chordBisectSubst a₀) t) := by
                    rw [hf'_eq, hMapTetFinset]; refine Finset.union_subset ?_ ?_
                    · intro x hx; rcases Finset.mem_image.mp hx with ⟨u, huS, rfl⟩
                      exact (hCastMemSubst a₀ u (tetFinset t)).mpr
                        ⟨fun h => haS₀ (h ▸ huS), hSub_p (Finset.mem_union_left _ huS)⟩
                    · rw [Finset.singleton_subset_iff, hLastMemSubst]; exact h_ab (by simp)
                  have hSubB : f' ⊆ tetFinset (chordBisectMapTet (chordBisectSubst b₀) t) := by
                    rw [hf'_eq, hMapTetFinset]; refine Finset.union_subset ?_ ?_
                    · intro x hx; rcases Finset.mem_image.mp hx with ⟨u, huS, rfl⟩
                      exact (hCastMemSubst b₀ u (tetFinset t)).mpr
                        ⟨fun h => hbS₀ (h ▸ huS), hSub_p (Finset.mem_union_left _ huS)⟩
                    · rw [Finset.singleton_subset_iff, hLastMemSubst]; exact h_ab (by simp)
                  simp [hSubA, hSubB]
                · have hNotS₀ : ¬ (S₀ ⊆ tetFinset t) := by
                    intro hSubS₀
                    have hSubQ : Q ⊆ tetFinset t := Finset.union_subset hSubS₀ h_ab
                    have hEqTet : tetFinset t = Q :=
                      (Finset.eq_of_subset_of_card_le hSubQ (by rw [hTetCard4 t ht, hCardQ])).symm
                    exact hEqT ((List.nodup_map_iff_inj_on hNodupTets).mp hNodupMap t ht t_p ht_p
                      (hEqTet.trans hEqTp.symm))
                  have hNotA : ¬ (f' ⊆ tetFinset (chordBisectMapTet (chordBisectSubst a₀) t)) := by
                    rw [hf'_eq, hMapTetFinset]; intro hSubA; apply hNotS₀
                    intro u huS; exact ((hCastMemSubst a₀ u (tetFinset t)).mp
                      (hSubA (Finset.mem_union_left _ (Finset.mem_image_of_mem _ huS)))).2
                  have hNotB : ¬ (f' ⊆ tetFinset (chordBisectMapTet (chordBisectSubst b₀) t)) := by
                    rw [hf'_eq, hMapTetFinset]; intro hSubB; apply hNotS₀
                    intro u huS; exact ((hCastMemSubst b₀ u (tetFinset t)).mp
                      (hSubB (Finset.mem_union_left _ (Finset.mem_image_of_mem _ huS)))).2
                  simp [hEqT, hNotA, hNotB]
              · simp only [chordBisectTet, h_ab, ↓reduceIte]
                have hNeT : t ≠ t_p := fun hEq => by subst hEq; exact h_ab (Finset.subset_union_right.trans hSub_p)
                have hNotCast : ¬ (f' ⊆ tetFinset (chordBisectMapTet Fin.castSucc t)) := by
                  rw [hMapTetFinset]; intro hSub
                  rcases Finset.mem_image.mp (hSub hLast) with ⟨u, _, huEq⟩
                  exact Fin.castSucc_ne_last u huEq
                simp [hNeT, hNotCast]
            rw [congrArg List.sum (List.map_congr_left hPerTet)]
            clear hPerTet
            have hSumUnique : ∀ (L : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n)),
                L.Nodup → t_p ∈ L → (L.map (fun t => if t = t_p then 2 else 0)).sum = 2 := by
              intro L hNd hMem
              induction L with
              | nil => cases hMem
              | cons hd tl ih =>
                rw [List.nodup_cons] at hNd; rw [List.mem_cons] at hMem
                simp only [List.map_cons, List.sum_cons]
                rcases hMem with hEqHd | hTl
                · simp only [← hEqHd, ↓reduceIte]
                  have hZero : (tl.map (fun t => if t = t_p then 2 else 0)).sum = 0 := by
                    refine List.sum_eq_zero (fun x hx => ?_)
                    rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
                    have hne : t ≠ t_p := fun h => hNd.1 (hEqHd ▸ h ▸ ht)
                    simp [hne]
                  rw [hZero]
                · have hne : hd ≠ t_p := fun h => hNd.1 (h ▸ hTl)
                  simp [hne, ih hNd.2 hTl]
            exact hSumUnique K.tets hNodupTets ht_p
      · left
        have hf'_eq : f' = S₀.image Fin.castSucc := by
          ext k; refine Fin.lastCases ?_ ?_ k
          · simp [hLast, (Fin.castSucc_ne_last _)]
          · intro u; simp [S₀, Fin.castSucc_inj]
        have hCardS₀ : S₀.card = 3 := by
          have hc := congrArg Finset.card hf'_eq
          rw [hf'_card, Finset.card_image_of_injective _ (Fin.castSucc_injective K.n)] at hc
          exact hc.symm
        have hNotABS₀ : ¬ (({a₀, b₀} : Finset (Fin K.n)) ⊆ S₀) := by
          intro hSub; apply hNotBothF; rw [hf'_eq]
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_image_of_mem _ (hSub (by simp))
          · exact Finset.mem_image_of_mem _ (hSub (by simp))
        have hSimpS₀ : K.isSimplexOf S₀ := by
          have hNeS₀ : S₀.Nonempty := Finset.card_pos.mp (by omega)
          rcases List.mem_flatMap.mp ht'_w with ⟨t, ht, ht'_in⟩
          refine ⟨hNeS₀, t, ht, ?_⟩
          intro u hu
          have hu' : Fin.castSucc u ∈ tetFinset t'_w := hf'_sub (hf'_eq ▸ Finset.mem_image_of_mem _ hu)
          by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t
          · simp only [chordBisectTet, h_ab, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht'_in
            rcases ht'_in with rfl | rfl <;> rw [hMapTetFinset] at hu'
            · exact ((hCastMemSubst a₀ u (tetFinset t)).mp hu').2
            · exact ((hCastMemSubst b₀ u (tetFinset t)).mp hu').2
          · simp only [chordBisectTet, h_ab, ↓reduceIte, List.mem_singleton] at ht'_in
            subst ht'_in; rw [hMapTetFinset] at hu'
            rcases Finset.mem_image.mp hu' with ⟨v, hv, hvEq⟩
            rwa [Fin.castSucc_inj.mp hvEq] at hv
        exact ⟨S₀, hCardS₀, hSimpS₀, hNotABS₀, hf'_eq⟩
    have hZH7 : ∀ f' : Finset (Fin K'.n),
        f'.card = 3 → K'.isSimplexOf f' →
        (K'.tets.filter (fun t' => decide (f' ⊆ tetFinset t'))).length = 1 ∨
        (K'.tets.filter (fun t' => decide (f' ⊆ tetFinset t'))).length = 2 := by
      intro f' hf'_card hf'_simp
      rcases hClassifyFace3 f' hf'_card hf'_simp with
        ⟨f₀, hf₀_card, hf₀_simp, hNotAB, rfl⟩ |
        ⟨f₀, c, d, hf₀_card, hf₀_simp, hcdEq, hAB, rfl⟩ |
        ⟨hLen2, _, _, _⟩
      · rw [hCountCast f₀ hf₀_card hNotAB]; exact hFaceCntK f₀ hf₀_card hf₀_simp
      · rw [hCountSubst f₀ c d hcdEq hAB]; exact hFaceCntK f₀ hf₀_card hf₀_simp
      · exact Or.inr hLen2
    have hBdryFaceFwd : ∀ f' : Finset (Fin K'.n),
        K'.isBdryFace f' →
        (∃ f₀ : Finset (Fin K.n), K.isBdryFace f₀ ∧
          ¬ (({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀) ∧ f' = f₀.image Fin.castSucc) ∨
        (∃ (f₀ : Finset (Fin K.n)) (c d : Fin K.n), K.isBdryFace f₀ ∧
          ({c, d} : Finset (Fin K.n)) = {a₀, b₀} ∧
          ({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀ ∧ f' = f₀.image (chordBisectSubst d)) := by
      rintro f' ⟨hf'_card, hLen1⟩
      have hf'_simp : K'.isSimplexOf f' := by
        refine ⟨Finset.card_pos.mp (by omega), ?_⟩
        cases hL : K'.tets.filter (fun t' => decide (f' ⊆ tetFinset t')) with
        | nil => rw [hL] at hLen1; simp at hLen1
        | cons t' _ =>
          have hMem : t' ∈ K'.tets.filter (fun t' => decide (f' ⊆ tetFinset t')) := by
            rw [hL]; exact List.mem_cons_self
          rw [List.mem_filter] at hMem
          exact ⟨t', hMem.1, of_decide_eq_true hMem.2⟩
      rcases hClassifyFace3 f' hf'_card hf'_simp with
        ⟨f₀, hf₀_card, _, hNotAB, hEq⟩ |
        ⟨f₀, c, d, hf₀_card, _, hcdEq, hAB, hEq⟩ |
        ⟨hLen2, _, _, _⟩
      · rw [hEq, hCountCast f₀ hf₀_card hNotAB] at hLen1
        exact Or.inl ⟨f₀, ⟨hf₀_card, hLen1⟩, hNotAB, hEq⟩
      · rw [hEq, hCountSubst f₀ c d hcdEq hAB] at hLen1
        exact Or.inr ⟨f₀, c, d, ⟨hf₀_card, hLen1⟩, hcdEq, hAB, hEq⟩
      · omega
    have hBdryFaceCast : ∀ f₀ : Finset (Fin K.n),
        K.isBdryFace f₀ → ¬ (({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀) →
        K'.isBdryFace (f₀.image Fin.castSucc) := by
      rintro f₀ ⟨hf₀_card, hLen1⟩ hNotAB
      refine ⟨?_, ?_⟩
      · rw [Finset.card_image_of_injective _ (Fin.castSucc_injective K.n), hf₀_card]
      · rw [hCountCast f₀ hf₀_card hNotAB, hLen1]
    have hBdryFaceSubst : ∀ (f₀ : Finset (Fin K.n)) (c d : Fin K.n),
        K.isBdryFace f₀ → ({c, d} : Finset (Fin K.n)) = {a₀, b₀} →
        ({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀ →
        K'.isBdryFace (f₀.image (chordBisectSubst d)) := by
      rintro f₀ c d ⟨hf₀_card, hLen1⟩ hcdEq hAB
      refine ⟨?_, ?_⟩
      · rw [Finset.card_image_of_injective _ (hSubstInj d), hf₀_card]
      · rw [hCountSubst f₀ c d hcdEq hAB, hLen1]
    have hZH12 : ∀ f' ∈ K'.oldBdry, K'.isBdryFace f' ∧ K'.baseMap '' (simplexCarrier K'.n f') ⊆ M_bdry := by
      intro f' hf'_old
      rcases List.mem_flatMap.mp hf'_old with ⟨f₀, hf₀_old, hf'_in⟩
      obtain ⟨hf₀_bdry, hf₀_Mbdry⟩ := hOldBdryK f₀ hf₀_old
      by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀
      · simp only [chordBisectFace, h_ab, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hf'_in
        rcases hf'_in with rfl | rfl
        · refine ⟨hBdryFaceSubst f₀ b₀ a₀ hf₀_bdry (Finset.pair_comm b₀ a₀) h_ab, ?_⟩
          rintro _ ⟨w, hw, rfl⟩
          rw [← hI3 w]
          exact hf₀_Mbdry (Set.mem_image_of_mem _ (hInclSimplexSubst f₀ a₀ h_ab (Set.mem_image_of_mem _ hw)))
        · refine ⟨hBdryFaceSubst f₀ a₀ b₀ hf₀_bdry rfl h_ab, ?_⟩
          rintro _ ⟨w, hw, rfl⟩
          rw [← hI3 w]
          exact hf₀_Mbdry (Set.mem_image_of_mem _ (hInclSimplexSubst f₀ b₀ h_ab (Set.mem_image_of_mem _ hw)))
      · simp only [chordBisectFace, h_ab, ↓reduceIte, List.mem_singleton] at hf'_in
        subst hf'_in
        refine ⟨hBdryFaceCast f₀ hf₀_bdry h_ab, ?_⟩
        rintro _ ⟨w, hw, rfl⟩
        rw [← hI3 w]
        exact hf₀_Mbdry (Set.mem_image_of_mem _ (hInclSimplexCast f₀ (Set.mem_image_of_mem _ hw)))
    have hI5 : ∀ w ∈ K'.carrier, ι w ∈ K.bdryCarrier → w ∈ K'.bdryCarrier := by
      rintro w hw_car ⟨f₀, hf₀_bdry, hzw⟩
      have hw_eq : w = psiStep (ι w) := (hPsiIncl w hw_car).symm
      have hPS := hPsiSimplex f₀ (ι w) hzw
      by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀
      · rcases hPS.2 h_ab with hA | hB
        · exact ⟨f₀.image (chordBisectSubst a₀),
            hBdryFaceSubst f₀ b₀ a₀ hf₀_bdry (Finset.pair_comm b₀ a₀) h_ab, hw_eq ▸ hA⟩
        · exact ⟨f₀.image (chordBisectSubst b₀),
            hBdryFaceSubst f₀ a₀ b₀ hf₀_bdry rfl h_ab, hw_eq ▸ hB⟩
      · exact ⟨f₀.image Fin.castSucc, hBdryFaceCast f₀ hf₀_bdry h_ab, hw_eq ▸ hPS.1 h_ab⟩
    have hBdrySubCar : K'.bdryCarrier ⊆ K'.carrier := by
      rintro w ⟨f', ⟨_, hLen1⟩, hw_f'⟩
      cases hL : K'.tets.filter (fun t' => decide (f' ⊆ tetFinset t')) with
      | nil => rw [hL] at hLen1; simp at hLen1
      | cons t' _ =>
        have hMem : t' ∈ K'.tets.filter (fun t' => decide (f' ⊆ tetFinset t')) := by
          rw [hL]; exact List.mem_cons_self
        rw [List.mem_filter] at hMem
        have hf'_sub : f' ⊆ tetFinset t' := of_decide_eq_true hMem.2
        exact ⟨t', hMem.1, hw_f'.1, hw_f'.2.1, fun k hk => hw_f'.2.2 k (fun hk' => hk (hf'_sub hk'))⟩
    have hOldBdryInv : ∀ (f₀ : Finset (Fin K.n)),
        ((¬ ({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀) →
          f₀.image Fin.castSucc ∈ K'.oldBdry → f₀ ∈ K.oldBdry) ∧
        (({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀ → ∀ d ∈ ({a₀, b₀} : Finset (Fin K.n)),
          f₀.image (chordBisectSubst d) ∈ K'.oldBdry → f₀ ∈ K.oldBdry) := by
      intro f₀
      refine ⟨?_, ?_⟩
      · intro _hNotAB hMem
        rcases List.mem_flatMap.mp hMem with ⟨g, hg_mem, hIn⟩
        by_cases hg_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ g
        · simp only [chordBisectFace, hg_ab, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hIn
          rcases hIn with hEq | hEq
          · have hL : Fin.last K.n ∈ f₀.image Fin.castSucc := hEq ▸ (hLastMemSubst a₀ g).mpr (hg_ab (by simp))
            rcases Finset.mem_image.mp hL with ⟨u, _, huEq⟩
            exact False.elim (Fin.castSucc_ne_last u huEq)
          · have hL : Fin.last K.n ∈ f₀.image Fin.castSucc := hEq ▸ (hLastMemSubst b₀ g).mpr (hg_ab (by simp))
            rcases Finset.mem_image.mp hL with ⟨u, _, huEq⟩
            exact False.elim (Fin.castSucc_ne_last u huEq)
        · simp only [chordBisectFace, hg_ab, ↓reduceIte, List.mem_singleton] at hIn
          rwa [Finset.image_injective (Fin.castSucc_injective K.n) hIn]
      · intro hAB d hd hMem
        rcases List.mem_flatMap.mp hMem with ⟨g, hg_mem, hIn⟩
        by_cases hg_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ g
        · simp only [chordBisectFace, hg_ab, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hIn
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl
          · rcases hIn with hEq | hEq
            · rwa [Finset.image_injective (hSubstInj d) hEq]
            · exfalso
              have hb_in : Fin.castSucc b₀ ∈ f₀.image (chordBisectSubst d) :=
                (hCastMemSubst d b₀ f₀).mpr ⟨hab.symm, hAB (by simp)⟩
              rw [hEq] at hb_in
              exact hCastNotMemSubst b₀ g hb_in
          · rcases hIn with hEq | hEq
            · exfalso
              have ha_in : Fin.castSucc a₀ ∈ f₀.image (chordBisectSubst d) :=
                (hCastMemSubst d a₀ f₀).mpr ⟨hab, hAB (by simp)⟩
              rw [hEq] at ha_in
              exact hCastNotMemSubst a₀ g ha_in
            · rwa [Finset.image_injective (hSubstInj d) hEq]
        · simp only [chordBisectFace, hg_ab, ↓reduceIte, List.mem_singleton] at hIn
          have hL : Fin.last K.n ∈ g.image Fin.castSucc := hIn ▸ (hLastMemSubst d f₀).mpr (hAB hd)
          rcases Finset.mem_image.mp hL with ⟨u, _, huEq⟩
          exact False.elim (Fin.castSucc_ne_last u huEq)
    have hI6 : ∀ w ∈ K'.bdryCarrier,
        w ∉ K'.newBdryCarrier →
        ι w ∈ K.bdryCarrier ∧ ι w ∉ K.newBdryCarrier := by
      intro w hw_bdry hw_not_new
      have hw_car : w ∈ K'.carrier := hBdrySubCar hw_bdry
      refine ⟨?_, ?_⟩
      · rcases hw_bdry with ⟨f', hf'_bdry, hw_f'⟩
        rcases hBdryFaceFwd f' hf'_bdry with
          ⟨f₀, hf₀_bdry, _, rfl⟩ | ⟨f₀, _, d, hf₀_bdry, _, hAB, rfl⟩
        · exact ⟨f₀, hf₀_bdry, hInclSimplexCast f₀ (Set.mem_image_of_mem ι hw_f')⟩
        · exact ⟨f₀, hf₀_bdry, hInclSimplexSubst f₀ d hAB (Set.mem_image_of_mem ι hw_f')⟩
      · rintro ⟨f₀, hf₀_bdry, hf₀_not_old, hzw⟩
        have hw_eq : w = psiStep (ι w) := (hPsiIncl w hw_car).symm
        have hPS := hPsiSimplex f₀ (ι w) hzw
        by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀
        · rcases hPS.2 h_ab with hA | hB
          · exact hw_not_new ⟨f₀.image (chordBisectSubst a₀),
              hBdryFaceSubst f₀ b₀ a₀ hf₀_bdry (Finset.pair_comm b₀ a₀) h_ab,
              fun hOld => hf₀_not_old ((hOldBdryInv f₀).2 h_ab a₀ (by simp) hOld),
              hw_eq ▸ hA⟩
          · exact hw_not_new ⟨f₀.image (chordBisectSubst b₀),
              hBdryFaceSubst f₀ a₀ b₀ hf₀_bdry rfl h_ab,
              fun hOld => hf₀_not_old ((hOldBdryInv f₀).2 h_ab b₀ (by simp) hOld),
              hw_eq ▸ hB⟩
        · exact hw_not_new ⟨f₀.image Fin.castSucc,
            hBdryFaceCast f₀ hf₀_bdry h_ab,
            fun hOld => hf₀_not_old ((hOldBdryInv f₀).1 h_ab hOld),
            hw_eq ▸ hPS.1 h_ab⟩
    exact ⟨⟨hZH1, hZH2, hZH3, hZH4, hZH5, hZH6, hZH7, hZH10, hZH11, hZH12,
      ⟨hI1, hI2, hI3, hI4, hI5, hI6⟩⟩,
      hNoBoth, hInclSimplexCast, hInclSimplexSubst,
      hBdryFaceFwd, hBdryFaceCast, hBdryFaceSubst⟩
  have hPillar2 : ∀ {N_base : ℕ} (M_carr M_bdry : Set (Fin N_base → ℝ))
      (K : ZHLoopMan3 N_base) (a₀ b₀ : Fin K.n),
      IsValidZHLoopMan3 M_carr M_bdry K → a₀ ≠ b₀ →
      (∀ t' ∈ (zhChordBisectMan K a₀ b₀).tets,
        ¬ (({Fin.castSucc a₀, Fin.castSucc b₀} : Finset (Fin (K.n + 1))) ⊆ tetFinset t')) →
      (∀ f' : Finset (Fin (zhChordBisectMan K a₀ b₀).n),
        (zhChordBisectMan K a₀ b₀).isBdryFace f' →
        (∃ f₀ : Finset (Fin K.n), K.isBdryFace f₀ ∧
          ¬ (({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀) ∧ f' = f₀.image Fin.castSucc) ∨
        (∃ (f₀ : Finset (Fin K.n)) (c d : Fin K.n), K.isBdryFace f₀ ∧
          ({c, d} : Finset (Fin K.n)) = {a₀, b₀} ∧
          ({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀ ∧ f' = f₀.image (chordBisectSubst d))) →
      (∀ f₀ : Finset (Fin K.n),
        K.isBdryFace f₀ → ¬ (({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀) →
        (zhChordBisectMan K a₀ b₀).isBdryFace (f₀.image Fin.castSucc)) →
      (∀ (f₀ : Finset (Fin K.n)) (c d : Fin K.n),
        K.isBdryFace f₀ → ({c, d} : Finset (Fin K.n)) = {a₀, b₀} →
        ({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀ →
        (zhChordBisectMan K a₀ b₀).isBdryFace (f₀.image (chordBisectSubst d))) →
      ∀ e : Finset (Fin (zhChordBisectMan K a₀ b₀).n),
        e.card = 2 → (zhChordBisectMan K a₀ b₀).isSimplexOf e →
        let lkEdges := ((zhChordBisectMan K a₀ b₀).tets.filter
          (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ f : Finset (Fin (zhChordBisectMan K a₀ b₀).n),
            (zhChordBisectMan K a₀ b₀).isBdryFace f ∧ e ⊆ f) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ f : Finset (Fin (zhChordBisectMan K a₀ b₀).n),
            (zhChordBisectMan K a₀ b₀).isBdryFace f ∧ e ⊆ f) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro N_base M_carr M_bdry K a₀ b₀ hValid hab hNoBoth hBdryFwd hBdryCast hBdrySubst
    rcases hValid with ⟨_, hNodupMap, hTetCard4, _, _, _, hFaceCntK, hEdgeLkK, _, _, _, _⟩
    have hNodupTets : K.tets.Nodup := hNodupMap.of_map tetFinset
    have hEdgeLkTransport : ∀ (e : Finset (Fin (K.n + 1))) (e₀ : Finset (Fin K.n))
        (φ : Fin K.n → Fin (K.n + 1)),
        e₀.card = 2 → K.isSimplexOf e₀ → Function.Injective φ →
        let lkEdges₀ := (K.tets.filter (fun t => decide (e₀ ⊆ tetFinset t))).map (fun t => tetFinset t \ e₀)
        let lkEdges' := ((zhChordBisectMan K a₀ b₀).tets.filter
          (fun t' => decide (e ⊆ tetFinset t'))).map (fun t' => tetFinset t' \ e)
        let lkVerts' := Finset.univ.filter (fun u' => ∃ s' ∈ lkEdges', u' ∈ s')
        lkEdges' = lkEdges₀.map (Finset.image φ) →
        ((∃ f' : Finset (Fin (K.n + 1)), (zhChordBisectMan K a₀ b₀).isBdryFace f' ∧ e ⊆ f') ↔
          (∃ f₀ : Finset (Fin K.n), K.isBdryFace f₀ ∧ e₀ ⊆ f₀)) →
        IsSimpleGraphConn lkVerts' lkEdges' ∧
        ((∃ f' : Finset (Fin (K.n + 1)), (zhChordBisectMan K a₀ b₀).isBdryFace f' ∧ e ⊆ f') →
          (lkVerts'.filter (fun u' => (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 1)).card = 2 ∧
          ∀ u' ∈ lkVerts', (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 1 ∨
            (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 2) ∧
        ((¬ ∃ f' : Finset (Fin (K.n + 1)), (zhChordBisectMan K a₀ b₀).isBdryFace f' ∧ e ⊆ f') →
          ∀ u' ∈ lkVerts', (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 2) := by
      intro e e₀ φ he₀_card he₀_simp hφ lkEdges₀ lkEdges' lkVerts' hEdgesEq hBdryIff
      let lkVerts₀ := Finset.univ.filter (fun u => ∃ s ∈ lkEdges₀, u ∈ s)
      have hK_lk := hEdgeLkK e₀ he₀_card he₀_simp
      have hVertsEq : lkVerts' = lkVerts₀.image φ := by
        ext u'
        simp only [lkVerts', lkVerts₀, hEdgesEq, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map]
        constructor
        · rintro ⟨_, ⟨s, hs, rfl⟩, hu'_img⟩
          rcases Finset.mem_image.mp hu'_img with ⟨w, hw_s, rfl⟩
          exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, hw_s⟩, rfl⟩
        · intro hu'_img
          rcases Finset.mem_image.mp hu'_img with ⟨w, hw_lk, rfl⟩
          rcases (Finset.mem_filter.mp hw_lk).2 with ⟨s, hs, hw_s⟩
          exact ⟨s.image φ, ⟨s, hs, rfl⟩, Finset.mem_image_of_mem φ hw_s⟩
      have hDegEq : ∀ u : Fin K.n,
          (lkEdges'.filter (fun s' => decide (φ u ∈ s'))).length =
          (lkEdges₀.filter (fun s => decide (u ∈ s))).length := by
        intro u
        rw [hEdgesEq, List.filter_map, List.length_map]
        congr 1
        refine List.filter_congr (fun s _ => ?_)
        simp [Finset.mem_image, hφ.eq_iff]
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨hVertsEq ▸ hK_lk.1.1.image φ, ?_⟩
        intro u' hu' v' hv'
        rw [hVertsEq] at hu' hv'
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
        clear hu' hv'
        have hWalk := hK_lk.1.2 u hu v hv
        clear hu hv
        induction hWalk with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hStep ih =>
          rcases hStep with ⟨s, hs, ha_s, hb_s⟩
          refine ih.tail ⟨s.image φ, ?_, Finset.mem_image_of_mem φ ha_s, Finset.mem_image_of_mem φ hb_s⟩
          rw [hEdgesEq]; exact List.mem_map_of_mem hs
      · intro hBdry'
        obtain ⟨hCard2, hDeg12⟩ := hK_lk.2.1 (hBdryIff.mp hBdry')
        refine ⟨?_, ?_⟩
        · have hFiltEq : lkVerts'.filter
              (fun u' => (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 1) =
              (lkVerts₀.filter
                (fun u => (lkEdges₀.filter (fun s => decide (u ∈ s))).length = 1)).image φ := by
            ext u'; rw [hVertsEq]
            simp only [Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨u, hu, rfl⟩, h1⟩; rw [hDegEq u] at h1; exact ⟨u, ⟨hu, h1⟩, rfl⟩
            · rintro ⟨u, ⟨hu, h1⟩, rfl⟩; rw [hDegEq u]; exact ⟨⟨u, hu, rfl⟩, h1⟩
          rw [hFiltEq, Finset.card_image_of_injective _ hφ]; exact hCard2
        · intro u' hu'
          rw [hVertsEq] at hu'
          rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
          rw [hDegEq u]; exact hDeg12 u hu
      · intro hNotBdry' u' hu'
        have hDeg2 := hK_lk.2.2 (fun h => hNotBdry' (hBdryIff.mpr h))
        rw [hVertsEq] at hu'
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        rw [hDegEq u]; exact hDeg2 u hu
    intro e he_card ⟨_, t'_w, ht'_w, he_sub⟩
    dsimp only
    have hNotBothE : ¬ (({Fin.castSucc a₀, Fin.castSucc b₀} : Finset (Fin (K.n + 1))) ⊆ e) :=
      fun h => hNoBoth t'_w ht'_w (h.trans he_sub)
    let S₀ : Finset (Fin K.n) := Finset.univ.filter (fun u => Fin.castSucc u ∈ e)
    by_cases hLast : Fin.last K.n ∈ e
    · have he_eq₀ : e = S₀.image Fin.castSucc ∪ {Fin.last K.n} := by
        ext k; refine Fin.lastCases ?_ ?_ k
        · simp [hLast, Fin.castSucc_ne_last]
        · intro u; simp [S₀, Fin.castSucc_inj, (Fin.castSucc_ne_last u).symm]
      have hDisjS₀ : Disjoint (S₀.image Fin.castSucc) {Fin.last K.n} := by
        rw [Finset.disjoint_singleton_right]; intro hMem
        rcases Finset.mem_image.mp hMem with ⟨u, _, huEq⟩; exact Fin.castSucc_ne_last u huEq
      have hCardS₀ : S₀.card = 1 := by
        have hc := congrArg Finset.card he_eq₀
        rw [he_card, Finset.card_union_of_disjoint hDisjS₀,
          Finset.card_image_of_injective _ (Fin.castSucc_injective K.n), Finset.card_singleton] at hc
        omega
      obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.mp hCardS₀
      have he_eq : e = {Fin.castSucc u₀, Fin.last K.n} := by
        rw [he_eq₀, hu₀_eq]; ext k; simp
      have hParentU₀ : ∃ t_p ∈ K.tets, ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t_p ∧ u₀ ∈ tetFinset t_p := by
        rcases List.mem_flatMap.mp ht'_w with ⟨t, ht, ht'_in⟩
        have hu₀_in_e : Fin.castSucc u₀ ∈ e := he_eq ▸ by simp
        by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t
        · simp only [chordBisectTet, h_ab, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht'_in
          refine ⟨t, ht, h_ab, ?_⟩
          have hu₀' : Fin.castSucc u₀ ∈ tetFinset t'_w := he_sub hu₀_in_e
          rcases ht'_in with rfl | rfl <;> rw [hMapTetFinset] at hu₀'
          · exact ((hCastMemSubst a₀ u₀ (tetFinset t)).mp hu₀').2
          · exact ((hCastMemSubst b₀ u₀ (tetFinset t)).mp hu₀').2
        · simp only [chordBisectTet, h_ab, ↓reduceIte, List.mem_singleton] at ht'_in
          subst ht'_in
          have hL : Fin.last K.n ∈ (tetFinset t).image Fin.castSucc :=
            hMapTetFinset Fin.castSucc t ▸ he_sub hLast
          rcases Finset.mem_image.mp hL with ⟨v, _, hvEq⟩
          exact False.elim (Fin.castSucc_ne_last v hvEq)
      obtain ⟨t_p, ht_p, h_ab_tp, hu₀_tp⟩ := hParentU₀
      by_cases hu₀_ab : u₀ = a₀ ∨ u₀ = b₀
      · have he₀_simp : K.isSimplexOf {a₀, b₀} := ⟨⟨a₀, by simp⟩, t_p, ht_p, h_ab_tp⟩
        refine hEdgeLkTransport e {a₀, b₀} Fin.castSucc (Finset.card_pair hab) he₀_simp
          (Fin.castSucc_injective K.n) ?_ ?_
        · dsimp only [zhChordBisectMan]
          rw [List.filter_flatMap, List.map_flatMap, List.map_map]
          refine hFlatMapFilterEq K.tets (fun t => decide (({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t))
            _ (fun t => (tetFinset t \ {a₀, b₀}).image Fin.castSucc) (fun t _ => ?_)
          by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t
          · simp only [chordBisectTet, h_ab, ↓reduceIte, decide_true]
            rcases hu₀_ab with rfl | rfl
            · have hNotA : ¬ (e ⊆ tetFinset (chordBisectMapTet (chordBisectSubst u₀) t)) := by
                rw [he_eq, hMapTetFinset]; intro hSub
                exact hCastNotMemSubst u₀ (tetFinset t) (hSub (by simp))
              have hSubB : e ⊆ tetFinset (chordBisectMapTet (chordBisectSubst b₀) t) := by
                rw [he_eq, hMapTetFinset]; intro k hk
                simp only [Finset.mem_insert, Finset.mem_singleton] at hk
                rcases hk with rfl | rfl
                · exact (hCastMemSubst b₀ u₀ (tetFinset t)).mpr ⟨hab, h_ab (by simp)⟩
                · exact (hLastMemSubst b₀ (tetFinset t)).mpr (h_ab (by simp))
              simp only [List.filter_cons, List.filter_nil, hNotA, hSubB, decide_false, decide_true,
                Bool.false_eq_true, ↓reduceIte, List.map_singleton]
              rw [hMapTetFinset, he_eq]; congr 1; ext k
              refine Fin.lastCases ?_ ?_ k
              · simp [Fin.castSucc_ne_last]
              · intro v
                simp only [Finset.mem_sdiff, hCastMemSubst, Finset.mem_insert, Finset.mem_singleton,
                  Fin.castSucc_inj, Fin.castSucc_ne_last, (Fin.castSucc_ne_last v).symm, or_false, Finset.mem_image]
                constructor
                · rintro ⟨⟨hvb, hvt⟩, hva⟩; exact ⟨v, ⟨hvt, by simp [hva, hvb]⟩, rfl⟩
                · rintro ⟨w, ⟨hwt, hw_ab⟩, hwEq⟩; subst hwEq
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_ab
                  exact ⟨⟨hw_ab.2, hwt⟩, hw_ab.1⟩
            · have hSubA : e ⊆ tetFinset (chordBisectMapTet (chordBisectSubst a₀) t) := by
                rw [he_eq, hMapTetFinset]; intro k hk
                simp only [Finset.mem_insert, Finset.mem_singleton] at hk
                rcases hk with rfl | rfl
                · exact (hCastMemSubst a₀ u₀ (tetFinset t)).mpr ⟨hab.symm, h_ab (by simp)⟩
                · exact (hLastMemSubst a₀ (tetFinset t)).mpr (h_ab (by simp))
              have hNotB : ¬ (e ⊆ tetFinset (chordBisectMapTet (chordBisectSubst u₀) t)) := by
                rw [he_eq, hMapTetFinset]; intro hSub
                exact hCastNotMemSubst u₀ (tetFinset t) (hSub (by simp))
              simp only [List.filter_cons, List.filter_nil, hSubA, hNotB, decide_true, decide_false,
                Bool.false_eq_true, ↓reduceIte, List.map_singleton]
              rw [hMapTetFinset, he_eq]; congr 1; ext k
              refine Fin.lastCases ?_ ?_ k
              · simp [Fin.castSucc_ne_last]
              · intro v
                simp only [Finset.mem_sdiff, hCastMemSubst, Finset.mem_insert, Finset.mem_singleton,
                  Fin.castSucc_inj, Fin.castSucc_ne_last, (Fin.castSucc_ne_last v).symm, or_false, Finset.mem_image]
                constructor
                · rintro ⟨⟨hva, hvt⟩, hvb⟩; exact ⟨v, ⟨hvt, by simp [hva, hvb]⟩, rfl⟩
                · rintro ⟨w, ⟨hwt, hw_ab⟩, hwEq⟩; subst hwEq
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_ab
                  exact ⟨⟨hw_ab.1, hwt⟩, hw_ab.2⟩
          · simp only [chordBisectTet, h_ab, ↓reduceIte, decide_false, Bool.false_eq_true]
            have hNotCast : ¬ (e ⊆ tetFinset (chordBisectMapTet Fin.castSucc t)) := by
              rw [hMapTetFinset]; intro hSub
              rcases Finset.mem_image.mp (hSub hLast) with ⟨v, _, hvEq⟩
              exact Fin.castSucc_ne_last v hvEq
            simp [hNotCast]
        · constructor
          · rintro ⟨f', hf'_bdry, he_f'⟩
            rcases hBdryFwd f' hf'_bdry with
              ⟨f₀, _, _, rfl⟩ | ⟨f₀, _, _, hf₀_bdry, _, hAB, _⟩
            · rcases Finset.mem_image.mp (he_f' hLast) with ⟨v, _, hvEq⟩
              exact False.elim (Fin.castSucc_ne_last v hvEq)
            · exact ⟨f₀, hf₀_bdry, hAB⟩
          · rintro ⟨f₀, hf₀_bdry, hAB⟩
            rcases hu₀_ab with rfl | rfl
            · refine ⟨f₀.image (chordBisectSubst b₀), hBdrySubst f₀ u₀ b₀ hf₀_bdry rfl hAB, ?_⟩
              rw [he_eq]; intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
              rcases hk with rfl | rfl
              · exact (hCastMemSubst b₀ u₀ f₀).mpr ⟨hab, hAB (by simp)⟩
              · exact (hLastMemSubst b₀ f₀).mpr (hAB (by simp))
            · refine ⟨f₀.image (chordBisectSubst a₀),
                hBdrySubst f₀ u₀ a₀ hf₀_bdry (Finset.pair_comm u₀ a₀) hAB, ?_⟩
              rw [he_eq]; intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
              rcases hk with rfl | rfl
              · exact (hCastMemSubst a₀ u₀ f₀).mpr ⟨hab.symm, hAB (by simp)⟩
              · exact (hLastMemSubst a₀ f₀).mpr (hAB (by simp))
      · push_neg at hu₀_ab
        rcases hu₀_ab with ⟨hu₀_ne_a, hu₀_ne_b⟩
        let f_abu : Finset (Fin K.n) := {a₀, b₀, u₀}
        have hf_abu_card : f_abu.card = 3 := by
          dsimp only [f_abu]
          rw [Finset.card_insert_of_notMem (by simp [hab, hu₀_ne_a.symm]),
              Finset.card_insert_of_notMem (by simp [hu₀_ne_b.symm]),
              Finset.card_singleton]
        have hf_abu_tp : f_abu ⊆ tetFinset t_p := by
          intro x hx; simp only [f_abu, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact h_ab_tp (by simp)
          · exact h_ab_tp (by simp)
          · exact hu₀_tp
        have hf_abu_simp : K.isSimplexOf f_abu := ⟨⟨a₀, by simp [f_abu]⟩, t_p, ht_p, hf_abu_tp⟩
        let L := K.tets.filter (fun t => decide (f_abu ⊆ tetFinset t))
        have hEdgesE3 : ((zhChordBisectMan K a₀ b₀).tets.filter
            (fun t' => decide (e ⊆ tetFinset t'))).map (fun t' => tetFinset t' \ e) =
            L.flatMap (fun t =>
              [(tetFinset t).image (chordBisectSubst a₀) \ e,
               (tetFinset t).image (chordBisectSubst b₀) \ e]) := by
          dsimp only [zhChordBisectMan, L]
          rw [List.filter_flatMap, List.map_flatMap]
          refine hFlatMapFilterList K.tets (fun t => decide (f_abu ⊆ tetFinset t)) _ _ (fun t _ => ?_)
          by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t
          · simp only [chordBisectTet, h_ab, ↓reduceIte]
            by_cases hu₀_t : u₀ ∈ tetFinset t
            · have hf_sub : f_abu ⊆ tetFinset t := by
                intro x hx; simp only [f_abu, Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl
                · exact h_ab (by simp)
                · exact h_ab (by simp)
                · exact hu₀_t
              have hSubA : e ⊆ tetFinset (chordBisectMapTet (chordBisectSubst a₀) t) := by
                rw [he_eq, hMapTetFinset]; intro k hk
                simp only [Finset.mem_insert, Finset.mem_singleton] at hk
                rcases hk with rfl | rfl
                · exact (hCastMemSubst a₀ u₀ (tetFinset t)).mpr ⟨hu₀_ne_a, hu₀_t⟩
                · exact (hLastMemSubst a₀ (tetFinset t)).mpr (h_ab (by simp))
              have hSubB : e ⊆ tetFinset (chordBisectMapTet (chordBisectSubst b₀) t) := by
                rw [he_eq, hMapTetFinset]; intro k hk
                simp only [Finset.mem_insert, Finset.mem_singleton] at hk
                rcases hk with rfl | rfl
                · exact (hCastMemSubst b₀ u₀ (tetFinset t)).mpr ⟨hu₀_ne_b, hu₀_t⟩
                · exact (hLastMemSubst b₀ (tetFinset t)).mpr (h_ab (by simp))
              simp only [hf_sub, decide_true, ↓reduceIte, List.filter_cons, List.filter_nil,
                hSubA, hSubB, List.map_cons, List.map_nil]
              rw [hMapTetFinset, hMapTetFinset]
            · have hf_not : ¬ (f_abu ⊆ tetFinset t) := fun h => hu₀_t (h (by simp [f_abu]))
              have hNotA : ¬ (e ⊆ tetFinset (chordBisectMapTet (chordBisectSubst a₀) t)) := by
                rw [he_eq, hMapTetFinset]; intro hSub
                exact hu₀_t ((hCastMemSubst a₀ u₀ (tetFinset t)).mp (hSub (by simp))).2
              have hNotB : ¬ (e ⊆ tetFinset (chordBisectMapTet (chordBisectSubst b₀) t)) := by
                rw [he_eq, hMapTetFinset]; intro hSub
                exact hu₀_t ((hCastMemSubst b₀ u₀ (tetFinset t)).mp (hSub (by simp))).2
              simp [hf_not, hNotA, hNotB]
          · have hf_not : ¬ (f_abu ⊆ tetFinset t) := fun h => h_ab (fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> exact h (by simp [f_abu]))
            have hNotCast : ¬ (e ⊆ tetFinset (chordBisectMapTet Fin.castSucc t)) := by
              rw [hMapTetFinset]; intro hSub
              rcases Finset.mem_image.mp (hSub hLast) with ⟨v, _, hvEq⟩
              exact Fin.castSucc_ne_last v hvEq
            simp [chordBisectTet, h_ab, hf_not, hNotCast]
        have hTetFourth : ∀ t ∈ L, ∃ z : Fin K.n,
            z ∉ f_abu ∧ tetFinset t = insert z f_abu ∧
            (tetFinset t).image (chordBisectSubst a₀) \ e = {Fin.castSucc b₀, Fin.castSucc z} ∧
            (tetFinset t).image (chordBisectSubst b₀) \ e = {Fin.castSucc a₀, Fin.castSucc z} := by
          intro t htL
          rw [List.mem_filter] at htL
          have hf_sub : f_abu ⊆ tetFinset t := of_decide_eq_true htL.2
          have hCardDiff : (tetFinset t \ f_abu).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hf_sub, hTetCard4 t htL.1, hf_abu_card]
          obtain ⟨z, hzEq⟩ := Finset.card_eq_one.mp hCardDiff
          have hzMem : z ∈ tetFinset t \ f_abu := hzEq ▸ Finset.mem_singleton_self z
          have hz_t : z ∈ tetFinset t := (Finset.mem_sdiff.mp hzMem).1
          have hz_not : z ∉ f_abu := (Finset.mem_sdiff.mp hzMem).2
          have hza : z ≠ a₀ := fun h => hz_not (h ▸ by simp [f_abu])
          have hzb : z ≠ b₀ := fun h => hz_not (h ▸ by simp [f_abu])
          have hzu : z ≠ u₀ := fun h => hz_not (h ▸ by simp [f_abu])
          have hTetEq : tetFinset t = insert z f_abu := by
            ext v; constructor
            · intro hvt
              by_cases hvf : v ∈ f_abu
              · exact Finset.mem_insert_of_mem hvf
              · have hvz : v ∈ ({z} : Finset (Fin K.n)) := hzEq ▸ Finset.mem_sdiff.mpr ⟨hvt, hvf⟩
                exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hvz))
            · intro hvi
              rcases Finset.mem_insert.mp hvi with rfl | hvf
              · exact hz_t
              · exact hf_sub hvf
          refine ⟨z, hz_not, hTetEq, ?_, ?_⟩
          · rw [hTetEq, he_eq]; ext k; refine Fin.lastCases ?_ ?_ k
            · simp [(Fin.castSucc_ne_last _).symm]
            · intro v
              simp only [Finset.mem_sdiff, hCastMemSubst, Finset.mem_insert, Finset.mem_singleton,
                f_abu, Fin.castSucc_inj, Fin.castSucc_ne_last, or_false]
              constructor
              · rintro ⟨⟨hva, rfl | rfl | rfl | rfl⟩, hvu⟩
                · exact Or.inr rfl
                · exact False.elim (hva rfl)
                · exact Or.inl rfl
                · exact False.elim (hvu rfl)
              · rintro (rfl | rfl)
                · exact ⟨⟨hab.symm, Or.inr (Or.inr (Or.inl rfl))⟩, hu₀_ne_b.symm⟩
                · exact ⟨⟨hza, Or.inl rfl⟩, hzu⟩
          · rw [hTetEq, he_eq]; ext k; refine Fin.lastCases ?_ ?_ k
            · simp [(Fin.castSucc_ne_last _).symm]
            · intro v
              simp only [Finset.mem_sdiff, hCastMemSubst, Finset.mem_insert, Finset.mem_singleton,
                f_abu, Fin.castSucc_inj, Fin.castSucc_ne_last, or_false]
              constructor
              · rintro ⟨⟨hvb, rfl | rfl | rfl | rfl⟩, hvu⟩
                · exact Or.inr rfl
                · exact Or.inl rfl
                · exact False.elim (hvb rfl)
                · exact False.elim (hvu rfl)
              · rintro (rfl | rfl)
                · exact ⟨⟨hab, Or.inr (Or.inl rfl)⟩, hu₀_ne_a.symm⟩
                · exact ⟨⟨hzb, Or.inl rfl⟩, hzu⟩
        have hBdryE3 : (∃ f' : Finset (Fin (K.n + 1)),
            (zhChordBisectMan K a₀ b₀).isBdryFace f' ∧ e ⊆ f') ↔ L.length = 1 := by
          constructor
          · rintro ⟨f', hf'_bdry, he_f'⟩
            rcases hBdryFwd f' hf'_bdry with
              ⟨f₀, _, _, rfl⟩ | ⟨f₀, _, d, hf₀_bdry, _, hAB, rfl⟩
            · rcases Finset.mem_image.mp (he_f' hLast) with ⟨v, _, hvEq⟩
              exact False.elim (Fin.castSucc_ne_last v hvEq)
            · have hu₀_f₀ : u₀ ∈ f₀ := ((hCastMemSubst d u₀ f₀).mp (he_f' (he_eq ▸ by simp))).2
              have hSubF : f_abu ⊆ f₀ := by
                intro x hx; simp only [f_abu, Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl
                · exact hAB (by simp)
                · exact hAB (by simp)
                · exact hu₀_f₀
              have hEqF : f_abu = f₀ := Finset.eq_of_subset_of_card_le hSubF (by rw [hf₀_bdry.1, hf_abu_card])
              dsimp only [L]; rw [hEqF]; exact hf₀_bdry.2
          · intro hLen1
            have hf_bdry : K.isBdryFace f_abu := ⟨hf_abu_card, hLen1⟩
            refine ⟨f_abu.image (chordBisectSubst a₀),
              hBdrySubst f_abu b₀ a₀ hf_bdry (Finset.pair_comm b₀ a₀)
                (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl <;> simp [f_abu]),
              ?_⟩
            rw [he_eq]; intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl
            · exact (hCastMemSubst a₀ u₀ f_abu).mpr ⟨hu₀_ne_a, by simp [f_abu]⟩
            · exact (hLastMemSubst a₀ f_abu).mpr (by simp [f_abu])
        rcases hFaceCntK f_abu hf_abu_card hf_abu_simp with hLen1 | hLen2
        · change L.length = 1 at hLen1
          obtain ⟨t₁, hL_eq⟩ := List.length_eq_one_iff.mp hLen1
          have ht₁_L : t₁ ∈ L := hL_eq ▸ List.mem_singleton_self t₁
          obtain ⟨z₁, hz₁_not, _, hEqA₁, hEqB₁⟩ := hTetFourth t₁ ht₁_L
          have hz₁a : z₁ ≠ a₀ := fun h => hz₁_not (h ▸ by simp [f_abu])
          have hz₁b : z₁ ≠ b₀ := fun h => hz₁_not (h ▸ by simp [f_abu])
          let lkE : List (Finset (Fin (K.n + 1))) :=
            [{Fin.castSucc b₀, Fin.castSucc z₁}, {Fin.castSucc a₀, Fin.castSucc z₁}]
          have hLkE_eq : ((zhChordBisectMan K a₀ b₀).tets.filter
              (fun t' => decide (e ⊆ tetFinset t'))).map (fun t' => tetFinset t' \ e) = lkE := by
            rw [hEdgesE3]; change L.flatMap _ = lkE; rw [hL_eq, List.flatMap_singleton, hEqA₁, hEqB₁]
          rw [hLkE_eq]
          let lkV : Finset (Fin (K.n + 1)) := {Fin.castSucc a₀, Fin.castSucc b₀, Fin.castSucc z₁}
          have hLkV_eq : Finset.univ.filter (fun u => ∃ s ∈ lkE, u ∈ s) = lkV := by
            ext k; simp only [lkE, lkV, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
              List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Finset.mem_insert,
              Finset.mem_singleton]; tauto
          rw [hLkV_eq]
          have hDegA : (lkE.filter (fun s => decide (Fin.castSucc a₀ ∈ s))).length = 1 := by
            simp [lkE, Fin.castSucc_inj, hab, hz₁a.symm]
          have hDegB : (lkE.filter (fun s => decide (Fin.castSucc b₀ ∈ s))).length = 1 := by
            simp [lkE, Fin.castSucc_inj, hab.symm, hz₁b.symm]
          have hDegZ : (lkE.filter (fun s => decide (Fin.castSucc z₁ ∈ s))).length = 2 := by
            simp [lkE]
          refine ⟨?_, ?_, ?_⟩
          · refine ⟨⟨Fin.castSucc z₁, by simp [lkV]⟩, ?_⟩
            have hToZ : ∀ x ∈ lkV,
                Relation.ReflTransGen (fun p q => ∃ c ∈ lkE, p ∈ c ∧ q ∈ c) x (Fin.castSucc z₁) := by
              intro x hx; simp only [lkV, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact Relation.ReflTransGen.single ⟨{Fin.castSucc a₀, Fin.castSucc z₁}, by simp [lkE], by simp, by simp⟩
              · exact Relation.ReflTransGen.single ⟨{Fin.castSucc b₀, Fin.castSucc z₁}, by simp [lkE], by simp, by simp⟩
              · exact Relation.ReflTransGen.refl
            intro x hx y hy
            exact (hToZ x hx).trans (hSymmRTG (fun p q ⟨c, hc, hp, hq⟩ => ⟨c, hc, hq, hp⟩) _ _ (hToZ y hy))
          · intro _
            refine ⟨?_, ?_⟩
            · have hFilt : lkV.filter (fun u => (lkE.filter (fun s => decide (u ∈ s))).length = 1) =
                  {Fin.castSucc a₀, Fin.castSucc b₀} := by
                ext k; simp only [Finset.mem_filter, lkV, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl | rfl, h1⟩
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                  · rw [hDegZ] at h1; omega
                · rintro (rfl | rfl)
                  · exact ⟨Or.inl rfl, hDegA⟩
                  · exact ⟨Or.inr (Or.inl rfl), hDegB⟩
              rw [hFilt]; exact Finset.card_pair (Fin.castSucc_inj.not.mpr hab)
            · intro x hx; simp only [lkV, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact Or.inl hDegA
              · exact Or.inl hDegB
              · exact Or.inr hDegZ
          · intro hNotBdry; exact False.elim (hNotBdry (hBdryE3.mpr hLen1))
        · change L.length = 2 at hLen2
          obtain ⟨t₁, t₂, hL_eq⟩ := List.length_eq_two.mp hLen2
          have hNdL : L.Nodup := hNodupTets.filter _
          rw [hL_eq, List.nodup_cons, List.mem_singleton] at hNdL
          have ht₁_ne_t₂ : t₁ ≠ t₂ := hNdL.1
          have ht₁_L : t₁ ∈ L := hL_eq ▸ List.mem_cons_self
          have ht₂_L : t₂ ∈ L := hL_eq ▸ List.mem_cons_of_mem t₁ (List.mem_singleton_self t₂)
          obtain ⟨z₁, hz₁_not, hTet₁, hEqA₁, hEqB₁⟩ := hTetFourth t₁ ht₁_L
          obtain ⟨z₂, hz₂_not, hTet₂, hEqA₂, hEqB₂⟩ := hTetFourth t₂ ht₂_L
          have hz₁₂ : z₁ ≠ z₂ := by
            intro hEqZ
            have hEqTet : tetFinset t₁ = tetFinset t₂ := by rw [hTet₁, hTet₂, hEqZ]
            dsimp only [L] at ht₁_L ht₂_L; rw [List.mem_filter] at ht₁_L ht₂_L
            exact ht₁_ne_t₂ ((List.nodup_map_iff_inj_on hNodupTets).mp hNodupMap t₁ ht₁_L.1 t₂ ht₂_L.1 hEqTet)
          have hz₁a : z₁ ≠ a₀ := fun h => hz₁_not (h ▸ by simp [f_abu])
          have hz₁b : z₁ ≠ b₀ := fun h => hz₁_not (h ▸ by simp [f_abu])
          have hz₂a : z₂ ≠ a₀ := fun h => hz₂_not (h ▸ by simp [f_abu])
          have hz₂b : z₂ ≠ b₀ := fun h => hz₂_not (h ▸ by simp [f_abu])
          let lkE : List (Finset (Fin (K.n + 1))) :=
            [{Fin.castSucc b₀, Fin.castSucc z₁}, {Fin.castSucc a₀, Fin.castSucc z₁},
             {Fin.castSucc b₀, Fin.castSucc z₂}, {Fin.castSucc a₀, Fin.castSucc z₂}]
          have hLkE_eq : ((zhChordBisectMan K a₀ b₀).tets.filter
              (fun t' => decide (e ⊆ tetFinset t'))).map (fun t' => tetFinset t' \ e) = lkE := by
            rw [hEdgesE3]; change L.flatMap _ = lkE
            rw [hL_eq, List.flatMap_cons, List.flatMap_singleton, hEqA₁, hEqB₁, hEqA₂, hEqB₂]; rfl
          rw [hLkE_eq]
          let lkV : Finset (Fin (K.n + 1)) := {Fin.castSucc a₀, Fin.castSucc b₀, Fin.castSucc z₁, Fin.castSucc z₂}
          have hLkV_eq : Finset.univ.filter (fun u => ∃ s ∈ lkE, u ∈ s) = lkV := by
            ext k; simp only [lkE, lkV, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
              List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Finset.mem_insert,
              Finset.mem_singleton]; tauto
          rw [hLkV_eq]
          have hAllDeg2 : ∀ x ∈ lkV, (lkE.filter (fun s => decide (x ∈ s))).length = 2 := by
            intro x hx; simp only [lkV, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · simp [lkE, Fin.castSucc_inj, hab, hz₁a.symm, hz₂a.symm]
            · simp [lkE, Fin.castSucc_inj, hab.symm, hz₁b.symm, hz₂b.symm]
            · simp [lkE, Fin.castSucc_inj, hz₁a, hz₁b, hz₁₂]
            · simp [lkE, Fin.castSucc_inj, hz₂a, hz₂b, hz₁₂.symm]
          refine ⟨?_, ?_, fun _ x hx => hAllDeg2 x hx⟩
          · refine ⟨⟨Fin.castSucc z₁, by simp [lkV]⟩, ?_⟩
            have hToZ₁ : ∀ x ∈ lkV,
                Relation.ReflTransGen (fun p q => ∃ c ∈ lkE, p ∈ c ∧ q ∈ c) x (Fin.castSucc z₁) := by
              intro x hx; simp only [lkV, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl
              · exact Relation.ReflTransGen.single ⟨{Fin.castSucc a₀, Fin.castSucc z₁}, by simp [lkE], by simp, by simp⟩
              · exact Relation.ReflTransGen.single ⟨{Fin.castSucc b₀, Fin.castSucc z₁}, by simp [lkE], by simp, by simp⟩
              · exact Relation.ReflTransGen.refl
              · exact (Relation.ReflTransGen.single (b := Fin.castSucc a₀)
                  ⟨{Fin.castSucc a₀, Fin.castSucc z₂}, by simp [lkE], by simp, by simp⟩).trans
                  (Relation.ReflTransGen.single ⟨{Fin.castSucc a₀, Fin.castSucc z₁}, by simp [lkE], by simp, by simp⟩)
            intro x hx y hy
            exact (hToZ₁ x hx).trans (hSymmRTG (fun p q ⟨c, hc, hp, hq⟩ => ⟨c, hc, hq, hp⟩) _ _ (hToZ₁ y hy))
          · intro hBdry; have h1 : L.length = 1 := hBdryE3.mp hBdry; omega
    · have he_eq : e = S₀.image Fin.castSucc := by
        ext k; refine Fin.lastCases ?_ ?_ k
        · simp [hLast, Fin.castSucc_ne_last]
        · intro u; simp [S₀, Fin.castSucc_inj]
      have hCardS₀ : S₀.card = 2 := by
        have hc := congrArg Finset.card he_eq
        rw [he_card, Finset.card_image_of_injective _ (Fin.castSucc_injective K.n)] at hc
        exact hc.symm
      have hNotABS₀ : ¬ (({a₀, b₀} : Finset (Fin K.n)) ⊆ S₀) := by
        intro hSub; apply hNotBothE; rw [he_eq]
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact Finset.mem_image_of_mem _ (hSub (by simp))
        · exact Finset.mem_image_of_mem _ (hSub (by simp))
      have hSimpS₀ : K.isSimplexOf S₀ := by
        refine ⟨Finset.card_pos.mp (by omega), ?_⟩
        rcases List.mem_flatMap.mp ht'_w with ⟨t, ht, ht'_in⟩
        refine ⟨t, ht, fun u hu => ?_⟩
        have hu' : Fin.castSucc u ∈ tetFinset t'_w := he_sub (he_eq ▸ Finset.mem_image_of_mem _ hu)
        by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t
        · simp only [chordBisectTet, h_ab, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht'_in
          rcases ht'_in with rfl | rfl <;> rw [hMapTetFinset] at hu'
          · exact ((hCastMemSubst a₀ u (tetFinset t)).mp hu').2
          · exact ((hCastMemSubst b₀ u (tetFinset t)).mp hu').2
        · simp only [chordBisectTet, h_ab, ↓reduceIte, List.mem_singleton] at ht'_in
          subst ht'_in; rw [hMapTetFinset] at hu'
          rcases Finset.mem_image.mp hu' with ⟨v, hv, hvEq⟩
          rwa [Fin.castSucc_inj.mp hvEq] at hv
      by_cases hMeet : a₀ ∈ S₀ ∨ b₀ ∈ S₀
      · have hCaseE1b : ∀ (c d : Fin K.n),
            ({c, d} : Finset (Fin K.n)) = {a₀, b₀} → c ≠ d → c ∈ S₀ → d ∉ S₀ →
            let lkEdges := ((zhChordBisectMan K a₀ b₀).tets.filter
              (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
            let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
            IsSimpleGraphConn lkVerts lkEdges ∧
            ((∃ f : Finset (Fin (zhChordBisectMan K a₀ b₀).n),
                (zhChordBisectMan K a₀ b₀).isBdryFace f ∧ e ⊆ f) →
              (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
              ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
                (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
            ((¬ ∃ f : Finset (Fin (zhChordBisectMan K a₀ b₀).n),
                (zhChordBisectMan K a₀ b₀).isBdryFace f ∧ e ⊆ f) →
              ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
          intro c d hcdEq hcd_ne hc_S₀ hd_notS₀
          have he_subst : e = S₀.image (chordBisectSubst d) := by
            rw [he_eq, hImageSubstOfNotMem d S₀ hd_notS₀]
          have hcd_cases : (c = a₀ ∧ d = b₀) ∨ (c = b₀ ∧ d = a₀) := by
            have hc_m : c ∈ ({a₀, b₀} : Finset (Fin K.n)) := hcdEq ▸ by simp
            have hd_m : d ∈ ({a₀, b₀} : Finset (Fin K.n)) := hcdEq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hc_m hd_m
            rcases hc_m with hc | hc <;> rcases hd_m with hd | hd
            · exact False.elim (hcd_ne (hc.trans hd.symm))
            · exact Or.inl ⟨hc, hd⟩
            · exact Or.inr ⟨hc, hd⟩
            · exact False.elim (hcd_ne (hc.trans hd.symm))
          refine hEdgeLkTransport e S₀ (chordBisectSubst d) hCardS₀ hSimpS₀ (hSubstInj d) ?_ ?_
          · dsimp only [zhChordBisectMan]
            rw [List.filter_flatMap, List.map_flatMap, List.map_map]
            refine hFlatMapFilterEq K.tets (fun t => decide (S₀ ⊆ tetFinset t))
              _ (fun t => (tetFinset t \ S₀).image (chordBisectSubst d)) (fun t _ => ?_)
            by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t
            · simp only [chordBisectTet, h_ab, ↓reduceIte]
              rcases hcd_cases with ⟨hc, hd⟩ | ⟨hc, hd⟩
              · rw [hd]
                have ha_S₀ : a₀ ∈ S₀ := hc ▸ hc_S₀
                have hNotA : ¬ (e ⊆ tetFinset (chordBisectMapTet (chordBisectSubst a₀) t)) := by
                  rw [he_eq, hMapTetFinset]; intro hSub
                  exact hCastNotMemSubst a₀ (tetFinset t) (hSub (Finset.mem_image_of_mem _ ha_S₀))
                have hIffB : (e ⊆ tetFinset (chordBisectMapTet (chordBisectSubst b₀) t)) ↔ S₀ ⊆ tetFinset t := by
                  rw [he_subst, hd, hMapTetFinset, Finset.image_subset_image_iff (hSubstInj b₀)]
                by_cases hS : S₀ ⊆ tetFinset t
                · simp only [List.filter_cons, List.filter_nil, hNotA, hIffB.mpr hS, hS,
                    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, List.map_singleton]
                  rw [hMapTetFinset, he_subst, hd, ← Finset.image_sdiff _ _ (hSubstInj b₀)]
                · simp [hNotA, show ¬ (e ⊆ tetFinset (chordBisectMapTet (chordBisectSubst b₀) t))
                    from fun h => hS (hIffB.mp h), hS]
              · rw [hd]
                have hb_S₀ : b₀ ∈ S₀ := hc ▸ hc_S₀
                have hNotB : ¬ (e ⊆ tetFinset (chordBisectMapTet (chordBisectSubst b₀) t)) := by
                  rw [he_eq, hMapTetFinset]; intro hSub
                  exact hCastNotMemSubst b₀ (tetFinset t) (hSub (Finset.mem_image_of_mem _ hb_S₀))
                have hIffA : (e ⊆ tetFinset (chordBisectMapTet (chordBisectSubst a₀) t)) ↔ S₀ ⊆ tetFinset t := by
                  rw [he_subst, hd, hMapTetFinset, Finset.image_subset_image_iff (hSubstInj a₀)]
                by_cases hS : S₀ ⊆ tetFinset t
                · simp only [List.filter_cons, List.filter_nil, hIffA.mpr hS, hNotB, hS,
                    decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.map_singleton]
                  rw [hMapTetFinset, he_subst, hd, ← Finset.image_sdiff _ _ (hSubstInj a₀)]
                · simp [show ¬ (e ⊆ tetFinset (chordBisectMapTet (chordBisectSubst a₀) t))
                    from fun h => hS (hIffA.mp h), hNotB, hS]
            · simp only [chordBisectTet, h_ab, ↓reduceIte, List.filter_cons, List.filter_nil]
              have hIff : (e ⊆ tetFinset (chordBisectMapTet Fin.castSucc t)) ↔ S₀ ⊆ tetFinset t := by
                rw [he_eq, hMapTetFinset, Finset.image_subset_image_iff (Fin.castSucc_injective K.n)]
              by_cases hS : S₀ ⊆ tetFinset t
              · have hd_notT : d ∉ tetFinset t := by
                  intro hdT; apply h_ab; rw [← hcdEq]
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl
                  · exact hS hc_S₀
                  · exact hdT
                have hd_notDiff : d ∉ tetFinset t \ S₀ := fun h => hd_notT (Finset.mem_sdiff.mp h).1
                simp only [hIff.mpr hS, hS, decide_true, ↓reduceIte, List.map_singleton]
                rw [hMapTetFinset, he_eq, ← Finset.image_sdiff _ _ (Fin.castSucc_injective K.n),
                  hImageSubstOfNotMem d (tetFinset t \ S₀) hd_notDiff]
              · simp [show ¬ (e ⊆ tetFinset (chordBisectMapTet Fin.castSucc t)) from fun h => hS (hIff.mp h), hS]
          · constructor
            · rintro ⟨f', hf'_bdry, he_f'⟩
              rcases hBdryFwd f' hf'_bdry with
                ⟨f₀, hf₀_bdry, _, rfl⟩ | ⟨f₀, _, d', hf₀_bdry, _, _, rfl⟩
              · rw [he_eq, Finset.image_subset_image_iff (Fin.castSucc_injective K.n)] at he_f'
                exact ⟨f₀, hf₀_bdry, he_f'⟩
              · refine ⟨f₀, hf₀_bdry, fun u hu => ?_⟩
                exact ((hCastMemSubst d' u f₀).mp (he_f' (he_eq ▸ Finset.mem_image_of_mem _ hu))).2
            · rintro ⟨f₀, hf₀_bdry, hS_f₀⟩
              by_cases h_ab_f₀ : ({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀
              · refine ⟨f₀.image (chordBisectSubst d), hBdrySubst f₀ c d hf₀_bdry hcdEq h_ab_f₀, ?_⟩
                rw [he_subst]; exact Finset.image_subset_image hS_f₀
              · refine ⟨f₀.image Fin.castSucc, hBdryCast f₀ hf₀_bdry h_ab_f₀, ?_⟩
                rw [he_eq]; exact Finset.image_subset_image hS_f₀
        rcases hMeet with ha_S₀ | hb_S₀
        · have hb_not : b₀ ∉ S₀ := fun hb => hNotABS₀ (by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption)
          exact hCaseE1b a₀ b₀ rfl hab ha_S₀ hb_not
        · have ha_not : a₀ ∉ S₀ := fun ha => hNotABS₀ (by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption)
          exact hCaseE1b b₀ a₀ (Finset.pair_comm b₀ a₀) hab.symm hb_S₀ ha_not
      · push_neg at hMeet
        rcases hMeet with ⟨ha_notS₀, hb_notS₀⟩
        let Q : Finset (Fin K.n) := S₀ ∪ {a₀, b₀}
        have hDisjQ : Disjoint S₀ {a₀, b₀} := by
          rw [Finset.disjoint_left]; intro u hu h_ab
          simp only [Finset.mem_insert, Finset.mem_singleton] at h_ab
          rcases h_ab with rfl | rfl
          · exact ha_notS₀ hu
          · exact hb_notS₀ hu
        have hCardQ : Q.card = 4 := by
          dsimp only [Q]; rw [Finset.card_union_of_disjoint hDisjQ, hCardS₀, Finset.card_pair hab]
        have hBdryE1a : (∃ f' : Finset (Fin (K.n + 1)),
            (zhChordBisectMan K a₀ b₀).isBdryFace f' ∧ e ⊆ f') ↔
            (∃ f₀ : Finset (Fin K.n), K.isBdryFace f₀ ∧ S₀ ⊆ f₀) := by
          constructor
          · rintro ⟨f', hf'_bdry, he_f'⟩
            rcases hBdryFwd f' hf'_bdry with
              ⟨f₀, hf₀_bdry, _, rfl⟩ | ⟨f₀, _, d, hf₀_bdry, _, _, rfl⟩
            · rw [he_eq, Finset.image_subset_image_iff (Fin.castSucc_injective K.n)] at he_f'
              exact ⟨f₀, hf₀_bdry, he_f'⟩
            · refine ⟨f₀, hf₀_bdry, fun u hu => ?_⟩
              exact ((hCastMemSubst d u f₀).mp (he_f' (he_eq ▸ Finset.mem_image_of_mem _ hu))).2
          · rintro ⟨f₀, hf₀_bdry, hS_f₀⟩
            have hNotABF₀ : ¬ (({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀) := by
              intro hAB
              have hle := Finset.card_le_card (Finset.union_subset hS_f₀ hAB)
              rw [hCardQ, hf₀_bdry.1] at hle; omega
            refine ⟨f₀.image Fin.castSucc, hBdryCast f₀ hf₀_bdry hNotABF₀, ?_⟩
            rw [he_eq]; exact Finset.image_subset_image hS_f₀
        by_cases hHasQ : ∃ tStar ∈ K.tets, tetFinset tStar = Q
        · obtain ⟨tStar, htStar, hQStar⟩ := hHasQ
          let lkEdges₀ := (K.tets.filter (fun t => decide (S₀ ⊆ tetFinset t))).map (fun t => tetFinset t \ S₀)
          let lkVerts₀ := Finset.univ.filter (fun u => ∃ s ∈ lkEdges₀, u ∈ s)
          let lkEdges' := ((zhChordBisectMan K a₀ b₀).tets.filter
            (fun t' => decide (e ⊆ tetFinset t'))).map (fun t' => tetFinset t' \ e)
          let lkVerts' := Finset.univ.filter (fun u' => ∃ s' ∈ lkEdges', u' ∈ s')
          let sA : Finset (Fin (K.n + 1)) := {Fin.last K.n, Fin.castSucc b₀}
          let sB : Finset (Fin (K.n + 1)) := {Fin.castSucc a₀, Fin.last K.n}
          have hPerTetE1a : ∀ t ∈ K.tets,
              (((chordBisectTet a₀ b₀ t).filter (fun t' => decide (e ⊆ tetFinset t'))).map
                (fun t' => tetFinset t' \ e)) =
              if t = tStar then [sA, sB]
              else if decide (S₀ ⊆ tetFinset t) = true then [(tetFinset t \ S₀).image Fin.castSucc]
              else [] := by
            intro t ht
            by_cases hEqT : t = tStar
            · rw [hEqT]
              have h_abStar : ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset tStar := hQStar ▸ Finset.subset_union_right
              have hSStar : S₀ ⊆ tetFinset tStar := hQStar ▸ Finset.subset_union_left
              have hSubA : e ⊆ tetFinset (chordBisectMapTet (chordBisectSubst a₀) tStar) := by
                rw [he_eq, hMapTetFinset, ← hImageSubstOfNotMem a₀ S₀ ha_notS₀]
                exact Finset.image_subset_image hSStar
              have hSubB : e ⊆ tetFinset (chordBisectMapTet (chordBisectSubst b₀) tStar) := by
                rw [he_eq, hMapTetFinset, ← hImageSubstOfNotMem b₀ S₀ hb_notS₀]
                exact Finset.image_subset_image hSStar
              simp only [chordBisectTet, h_abStar, ↓reduceIte, List.filter_cons, List.filter_nil,
                hSubA, hSubB, decide_true, List.map_cons, List.map_nil]
              rw [hMapTetFinset, hMapTetFinset]
              have hDiffA : (tetFinset tStar).image (chordBisectSubst a₀) \ e = sA := by
                rw [hQStar, he_eq]; ext k; refine Fin.lastCases ?_ ?_ k
                · simp [sA, hLastMemSubst, Q, chordBisectSubst, (Fin.castSucc_ne_last _).symm]
                · intro v
                  simp only [sA, Q, Finset.mem_sdiff, hCastMemSubst, Finset.mem_union,
                    Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Fin.castSucc_inj,
                    exists_eq_right, Fin.castSucc_ne_last, (Fin.castSucc_ne_last v).symm, false_or]
                  constructor
                  · rintro ⟨⟨hva, hvS | rfl | rfl⟩, hvNotS⟩
                    · exact False.elim (hvNotS hvS)
                    · exact False.elim (hva rfl)
                    · rfl
                  · rintro rfl; exact ⟨⟨hab.symm, Or.inr (Or.inr rfl)⟩, hb_notS₀⟩
              have hDiffB : (tetFinset tStar).image (chordBisectSubst b₀) \ e = sB := by
                rw [hQStar, he_eq]; ext k; refine Fin.lastCases ?_ ?_ k
                · simp [sB, hLastMemSubst, Q, chordBisectSubst, (Fin.castSucc_ne_last _).symm]
                · intro v
                  simp only [sB, Q, Finset.mem_sdiff, hCastMemSubst, Finset.mem_union,
                    Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Fin.castSucc_inj,
                    exists_eq_right, Fin.castSucc_ne_last, (Fin.castSucc_ne_last v).symm, or_false]
                  constructor
                  · rintro ⟨⟨hvb, hvS | rfl | rfl⟩, hvNotS⟩
                    · exact False.elim (hvNotS hvS)
                    · rfl
                    · exact False.elim (hvb rfl)
                  · rintro rfl; exact ⟨⟨hab, Or.inr (Or.inl rfl)⟩, ha_notS₀⟩
              rw [hDiffA, hDiffB]
            · simp only [hEqT, ↓reduceIte]
              by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t
              · have hNotS : ¬ (S₀ ⊆ tetFinset t) := by
                  intro hS
                  have hEqTet : tetFinset t = Q :=
                    (Finset.eq_of_subset_of_card_le (Finset.union_subset hS h_ab) (by rw [hTetCard4 t ht, hCardQ])).symm
                  exact hEqT ((List.nodup_map_iff_inj_on hNodupTets).mp hNodupMap t ht tStar htStar (hEqTet.trans hQStar.symm))
                have hNotA : ¬ (e ⊆ tetFinset (chordBisectMapTet (chordBisectSubst a₀) t)) := by
                  rw [he_eq, hMapTetFinset]; intro hSub
                  exact hNotS (fun u hu => ((hCastMemSubst a₀ u (tetFinset t)).mp (hSub (Finset.mem_image_of_mem _ hu))).2)
                have hNotB : ¬ (e ⊆ tetFinset (chordBisectMapTet (chordBisectSubst b₀) t)) := by
                  rw [he_eq, hMapTetFinset]; intro hSub
                  exact hNotS (fun u hu => ((hCastMemSubst b₀ u (tetFinset t)).mp (hSub (Finset.mem_image_of_mem _ hu))).2)
                simp [chordBisectTet, h_ab, hNotS, hNotA, hNotB]
              · simp only [chordBisectTet, h_ab, ↓reduceIte, List.filter_cons, List.filter_nil]
                have hIff : (e ⊆ tetFinset (chordBisectMapTet Fin.castSucc t)) ↔ S₀ ⊆ tetFinset t := by
                  rw [he_eq, hMapTetFinset, Finset.image_subset_image_iff (Fin.castSucc_injective K.n)]
                by_cases hS : S₀ ⊆ tetFinset t
                · simp only [hIff.mpr hS, hS, decide_true, ↓reduceIte, List.map_singleton]
                  rw [hMapTetFinset, he_eq, ← Finset.image_sdiff _ _ (Fin.castSucc_injective K.n)]
                · simp [show ¬ (e ⊆ tetFinset (chordBisectMapTet Fin.castSucc t)) from fun h => hS (hIff.mp h), hS]
          have hLkEdgesFlat : lkEdges' = K.tets.flatMap (fun t =>
              if t = tStar then [sA, sB]
              else if decide (S₀ ⊆ tetFinset t) = true then [(tetFinset t \ S₀).image Fin.castSucc]
              else []) := by
            dsimp only [lkEdges', zhChordBisectMan]
            rw [List.filter_flatMap, List.map_flatMap]
            exact List.flatMap_congr hPerTetE1a
          have hDegLast : (lkEdges'.filter (fun s' => decide (Fin.last K.n ∈ s'))).length = 2 := by
            rw [hLkEdgesFlat, List.filter_flatMap, List.length_flatMap]
            have hPer : ∀ t ∈ K.tets,
                (((if t = tStar then [sA, sB]
                   else if decide (S₀ ⊆ tetFinset t) = true then [(tetFinset t \ S₀).image Fin.castSucc]
                   else []).filter (fun s' => decide (Fin.last K.n ∈ s'))).length) =
                if t = tStar then 2 else 0 := by
              intro t _
              by_cases hEq : t = tStar
              · simp [hEq, sA, sB]
              · simp only [hEq, ↓reduceIte]
                by_cases hS : S₀ ⊆ tetFinset t
                · have hNotL : Fin.last K.n ∉ (tetFinset t \ S₀).image Fin.castSucc := by
                    intro hMem; rcases Finset.mem_image.mp hMem with ⟨v, _, hvEq⟩
                    exact Fin.castSucc_ne_last v hvEq
                  simp [hS, hNotL]
                · simp [hS]
            rw [congrArg List.sum (List.map_congr_left hPer)]
            clear hPer
            have hSumUnique : ∀ (L₀ : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n)),
                L₀.Nodup → tStar ∈ L₀ → (L₀.map (fun t => if t = tStar then 2 else 0)).sum = 2 := by
              intro L₀ hNd hMem
              induction L₀ with
              | nil => cases hMem
              | cons hd tl ih =>
                rw [List.nodup_cons] at hNd; rw [List.mem_cons] at hMem
                simp only [List.map_cons, List.sum_cons]
                rcases hMem with hEqHd | hTl
                · simp only [← hEqHd, ↓reduceIte]
                  have hZero : (tl.map (fun t => if t = tStar then 2 else 0)).sum = 0 := by
                    refine List.sum_eq_zero (fun x hx => ?_)
                    rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
                    have hne : t ≠ tStar := fun h => hNd.1 (hEqHd ▸ h ▸ ht)
                    simp [hne]
                  rw [hZero]
                · have hne : hd ≠ tStar := fun h => hNd.1 (h ▸ hTl)
                  simp [hne, ih hNd.2 hTl]
            exact hSumUnique K.tets hNodupTets htStar
          have hDiffStar : tetFinset tStar \ S₀ = {a₀, b₀} := by
            rw [hQStar]; ext v
            simp only [Q, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hvS | rfl | rfl, hvNotS⟩
              · exact False.elim (hvNotS hvS)
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), ha_notS₀⟩
              · exact ⟨Or.inr (Or.inr rfl), hb_notS₀⟩
          have hDegCast : ∀ u : Fin K.n,
              (lkEdges'.filter (fun s' => decide (Fin.castSucc u ∈ s'))).length =
              (lkEdges₀.filter (fun s => decide (u ∈ s))).length := by
            intro u
            rw [hLkEdgesFlat, List.filter_flatMap, List.length_flatMap]
            have hPer : ∀ t ∈ K.tets,
                (((if t = tStar then [sA, sB]
                   else if decide (S₀ ⊆ tetFinset t) = true then [(tetFinset t \ S₀).image Fin.castSucc]
                   else []).filter (fun s' => decide (Fin.castSucc u ∈ s'))).length) =
                if (decide (S₀ ⊆ tetFinset t) && decide (u ∈ tetFinset t \ S₀)) = true then 1 else 0 := by
              intro t _
              by_cases hEq : t = tStar
              · rw [hEq]
                have hSStar : S₀ ⊆ tetFinset tStar := hQStar ▸ Finset.subset_union_left
                simp only [↓reduceIte, hSStar, decide_true, Bool.true_and, hDiffStar, sA, sB,
                  List.filter_cons, List.filter_nil, Finset.mem_insert, Finset.mem_singleton,
                  Fin.castSucc_inj, (Fin.castSucc_ne_last u), false_or, or_false]
                by_cases hua : u = a₀
                · subst hua; simp [hab]
                · by_cases hub : u = b₀
                  · subst hub; simp [hab.symm]
                  · simp [hua, hub]
              · simp only [hEq, ↓reduceIte]
                by_cases hS : S₀ ⊆ tetFinset t
                · by_cases hu : u ∈ tetFinset t \ S₀
                  · have hMemImg : Fin.castSucc u ∈ (tetFinset t \ S₀).image Fin.castSucc :=
                      Finset.mem_image_of_mem _ hu
                    simp only [hS, hu, hMemImg, decide_true, Bool.true_and, ↓reduceIte,
                      List.filter_cons, List.filter_nil, List.length_singleton]
                  · have hNotImg : Fin.castSucc u ∉ (tetFinset t \ S₀).image Fin.castSucc := by
                      intro hm; rcases Finset.mem_image.mp hm with ⟨w, hw, hwEq⟩
                      exact hu (Fin.castSucc_inj.mp hwEq ▸ hw)
                    simp only [hS, hu, hNotImg, decide_true, decide_false, Bool.true_and,
                      Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.filter_nil, List.length_nil]
                · simp [hS]
            rw [congrArg List.sum (List.map_congr_left hPer)]
            clear hPer
            dsimp only [lkEdges₀]
            rw [List.filter_map, List.length_map, List.filter_filter]
            dsimp only [Function.comp]
            induction K.tets with
            | nil => simp
            | cons hd tl ih =>
              simp only [List.map_cons, List.sum_cons, List.filter_cons]
              cases hB : (decide (u ∈ tetFinset hd \ S₀) && decide (S₀ ⊆ tetFinset hd)) with
              | false =>
                have hF : (decide (S₀ ⊆ tetFinset hd) && decide (u ∈ tetFinset hd \ S₀)) = false := by
                  rw [Bool.and_comm]; exact hB
                rw [hF]; simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; exact ih
              | true =>
                have hT : (decide (S₀ ⊆ tetFinset hd) && decide (u ∈ tetFinset hd \ S₀)) = true := by
                  rw [Bool.and_comm]; exact hB
                rw [hT]; simp only [↓reduceIte, List.length_cons, ih]; omega
          have hsA_mem : sA ∈ lkEdges' := by rw [hLkEdgesFlat]; exact List.mem_flatMap.mpr ⟨tStar, htStar, by simp⟩
          have hsB_mem : sB ∈ lkEdges' := by rw [hLkEdgesFlat]; exact List.mem_flatMap.mpr ⟨tStar, htStar, by simp⟩
          have hAB_lk₀ : ({a₀, b₀} : Finset (Fin K.n)) ∈ lkEdges₀ := by
            rw [← hDiffStar]
            exact List.mem_map_of_mem (List.mem_filter.mpr ⟨htStar, decide_eq_true (hQStar ▸ Finset.subset_union_left)⟩)
          have hVertsE1a : lkVerts' = lkVerts₀.image Fin.castSucc ∪ {Fin.last K.n} := by
            ext k; refine Fin.lastCases ?_ ?_ k
            · simp only [lkVerts', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_singleton, or_true, iff_true]
              exact ⟨sA, hsA_mem, by simp [sA]⟩
            · intro u
              have hNeU : (Fin.castSucc u = Fin.last K.n) = False := propext ⟨Fin.castSucc_ne_last u, False.elim⟩
              simp only [lkVerts', lkVerts₀, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_union, Finset.mem_image, Fin.castSucc_inj, exists_eq_right,
                Finset.mem_singleton, hNeU, or_false]
              constructor
              · rintro ⟨s', hs', hu_s'⟩
                rw [hLkEdgesFlat, List.mem_flatMap] at hs'
                rcases hs' with ⟨t, ht, hs'_in⟩
                by_cases hEq : t = tStar
                · rw [hEq] at hs'_in
                  simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hs'_in
                  rcases hs'_in with rfl | rfl
                  · simp only [sA, Finset.mem_insert, Finset.mem_singleton, hNeU, false_or, Fin.castSucc_inj] at hu_s'
                    exact ⟨{a₀, b₀}, hAB_lk₀, hu_s' ▸ by simp⟩
                  · simp only [sB, Finset.mem_insert, Finset.mem_singleton, hNeU, or_false, Fin.castSucc_inj] at hu_s'
                    exact ⟨{a₀, b₀}, hAB_lk₀, hu_s' ▸ by simp⟩
                · simp only [hEq, ↓reduceIte] at hs'_in
                  by_cases hS : S₀ ⊆ tetFinset t
                  · simp only [hS, decide_true, ↓reduceIte, List.mem_singleton] at hs'_in
                    rw [hs'_in] at hu_s'
                    rcases Finset.mem_image.mp hu_s' with ⟨v, hv, hvEq⟩
                    exact ⟨tetFinset t \ S₀,
                      List.mem_map_of_mem (List.mem_filter.mpr ⟨ht, decide_eq_true hS⟩),
                      Fin.castSucc_inj.mp hvEq ▸ hv⟩
                  · simp [hS] at hs'_in
              · rintro ⟨s, hs, hu_s⟩
                rcases List.mem_map.mp hs with ⟨t, ht_filt, rfl⟩
                rw [List.mem_filter] at ht_filt
                have hS : S₀ ⊆ tetFinset t := of_decide_eq_true ht_filt.2
                by_cases hEq : t = tStar
                · rw [hEq, hDiffStar] at hu_s
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu_s
                  rcases hu_s with rfl | rfl
                  · exact ⟨sB, hsB_mem, by simp [sB]⟩
                  · exact ⟨sA, hsA_mem, by simp [sA]⟩
                · refine ⟨(tetFinset t \ S₀).image Fin.castSucc, ?_, Finset.mem_image_of_mem _ hu_s⟩
                  rw [hLkEdgesFlat]; exact List.mem_flatMap.mpr ⟨t, ht_filt.1, by simp [hEq, hS]⟩
          have hK_lk := hEdgeLkK S₀ hCardS₀ hSimpS₀
          change IsSimpleGraphConn lkVerts' lkEdges' ∧
            ((∃ f, (zhChordBisectMan K a₀ b₀).isBdryFace f ∧ e ⊆ f) →
              (lkVerts'.filter (fun u => (lkEdges'.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
              ∀ u ∈ lkVerts', (lkEdges'.filter (fun s => decide (u ∈ s))).length = 1 ∨
                (lkEdges'.filter (fun s => decide (u ∈ s))).length = 2) ∧
            ((¬ ∃ f, (zhChordBisectMan K a₀ b₀).isBdryFace f ∧ e ⊆ f) →
              ∀ u ∈ lkVerts', (lkEdges'.filter (fun s => decide (u ∈ s))).length = 2)
          refine ⟨?_, ?_, ?_⟩
          · refine ⟨⟨Fin.last K.n, hVertsE1a ▸ by simp⟩, ?_⟩
            have hLiftWalk : ∀ u v : Fin K.n,
                Relation.ReflTransGen (fun p q => ∃ s ∈ lkEdges₀, p ∈ s ∧ q ∈ s) u v →
                Relation.ReflTransGen (fun p' q' => ∃ s' ∈ lkEdges', p' ∈ s' ∧ q' ∈ s')
                  (Fin.castSucc u) (Fin.castSucc v) := by
              intro u v hW
              induction hW with
              | refl => exact Relation.ReflTransGen.refl
              | tail _ hStep ih =>
                rcases hStep with ⟨s, hs, hp_s, hq_s⟩
                rcases List.mem_map.mp hs with ⟨t, ht_filt, rfl⟩
                rw [List.mem_filter] at ht_filt
                have hS : S₀ ⊆ tetFinset t := of_decide_eq_true ht_filt.2
                by_cases hEq : t = tStar
                · rw [hEq, hDiffStar] at hp_s hq_s
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hp_s hq_s
                  rcases hp_s with rfl | rfl <;> rcases hq_s with rfl | rfl
                  · exact ih
                  · exact ih.trans ((Relation.ReflTransGen.single (b := Fin.last K.n)
                      ⟨sB, hsB_mem, by simp [sB], by simp [sB]⟩).trans
                      (Relation.ReflTransGen.single ⟨sA, hsA_mem, by simp [sA], by simp [sA]⟩))
                  · exact ih.trans ((Relation.ReflTransGen.single (b := Fin.last K.n)
                      ⟨sA, hsA_mem, by simp [sA], by simp [sA]⟩).trans
                      (Relation.ReflTransGen.single ⟨sB, hsB_mem, by simp [sB], by simp [sB]⟩))
                  · exact ih
                · have hs'_mem : (tetFinset t \ S₀).image Fin.castSucc ∈ lkEdges' := by
                    rw [hLkEdgesFlat]; exact List.mem_flatMap.mpr ⟨t, ht_filt.1, by simp [hEq, hS]⟩
                  exact ih.tail ⟨(tetFinset t \ S₀).image Fin.castSucc, hs'_mem,
                    Finset.mem_image_of_mem _ hp_s, Finset.mem_image_of_mem _ hq_s⟩
            have ha_lk₀ : a₀ ∈ lkVerts₀ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, {a₀, b₀}, hAB_lk₀, by simp⟩
            have hToA : ∀ k ∈ lkVerts',
                Relation.ReflTransGen (fun p' q' => ∃ s' ∈ lkEdges', p' ∈ s' ∧ q' ∈ s')
                  k (Fin.castSucc a₀) := by
              intro k hk; rw [hVertsE1a] at hk
              rcases Finset.mem_union.mp hk with hkCast | hkLast
              · rcases Finset.mem_image.mp hkCast with ⟨u, hu, rfl⟩
                exact hLiftWalk u a₀ (hK_lk.1.2 u hu a₀ ha_lk₀)
              · rw [Finset.mem_singleton.mp hkLast]
                exact Relation.ReflTransGen.single ⟨sB, hsB_mem, by simp [sB], by simp [sB]⟩
            intro x hx y hy
            exact (hToA x hx).trans (hSymmRTG (fun p q ⟨c, hc, hp, hq⟩ => ⟨c, hc, hq, hp⟩) _ _ (hToA y hy))
          · intro hBdry'
            obtain ⟨hCard2, hDeg12⟩ := hK_lk.2.1 (hBdryE1a.mp hBdry')
            refine ⟨?_, ?_⟩
            · have hFiltEq : lkVerts'.filter
                  (fun u' => (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 1) =
                  (lkVerts₀.filter
                    (fun u => (lkEdges₀.filter (fun s => decide (u ∈ s))).length = 1)).image Fin.castSucc := by
                ext k; refine Fin.lastCases ?_ ?_ k
                · simp [hDegLast, Fin.castSucc_ne_last]
                · intro u; rw [hVertsE1a]
                  simp [hDegCast u, Fin.castSucc_inj, (Fin.castSucc_ne_last u).symm]
              rw [hFiltEq, Finset.card_image_of_injective _ (Fin.castSucc_injective K.n)]; exact hCard2
            · intro k; refine Fin.lastCases ?_ ?_ k
              · intro _; exact Or.inr hDegLast
              · intro u hk; rw [hVertsE1a] at hk
                rcases Finset.mem_union.mp hk with hk0 | hkL
                · rcases Finset.mem_image.mp hk0 with ⟨w, hw, hwEq⟩
                  rw [hDegCast u]; exact hDeg12 u (Fin.castSucc_inj.mp hwEq ▸ hw)
                · exact False.elim (Fin.castSucc_ne_last u (Finset.mem_singleton.mp hkL))
          · intro hNotBdry'
            have hDeg2 := hK_lk.2.2 (fun h => hNotBdry' (hBdryE1a.mpr h))
            intro k; refine Fin.lastCases ?_ ?_ k
            · intro _; exact hDegLast
            · intro u hk; rw [hVertsE1a] at hk
              rcases Finset.mem_union.mp hk with hk0 | hkL
              · rcases Finset.mem_image.mp hk0 with ⟨w, hw, hwEq⟩
                rw [hDegCast u]; exact hDeg2 u (Fin.castSucc_inj.mp hwEq ▸ hw)
              · exact False.elim (Fin.castSucc_ne_last u (Finset.mem_singleton.mp hkL))
        · refine hEdgeLkTransport e S₀ Fin.castSucc hCardS₀ hSimpS₀ (Fin.castSucc_injective K.n) ?_ hBdryE1a
          dsimp only [zhChordBisectMan]
          rw [List.filter_flatMap, List.map_flatMap, List.map_map]
          refine hFlatMapFilterEq K.tets (fun t => decide (S₀ ⊆ tetFinset t))
            _ (fun t => (tetFinset t \ S₀).image Fin.castSucc) (fun t ht => ?_)
          by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t
          · have hNotS : ¬ (S₀ ⊆ tetFinset t) := by
              intro hS
              have hEqTet : tetFinset t = Q :=
                (Finset.eq_of_subset_of_card_le (Finset.union_subset hS h_ab) (by rw [hTetCard4 t ht, hCardQ])).symm
              exact hHasQ ⟨t, ht, hEqTet⟩
            have hNotA : ¬ (e ⊆ tetFinset (chordBisectMapTet (chordBisectSubst a₀) t)) := by
              rw [he_eq, hMapTetFinset]; intro hSub
              exact hNotS (fun u hu => ((hCastMemSubst a₀ u (tetFinset t)).mp (hSub (Finset.mem_image_of_mem _ hu))).2)
            have hNotB : ¬ (e ⊆ tetFinset (chordBisectMapTet (chordBisectSubst b₀) t)) := by
              rw [he_eq, hMapTetFinset]; intro hSub
              exact hNotS (fun u hu => ((hCastMemSubst b₀ u (tetFinset t)).mp (hSub (Finset.mem_image_of_mem _ hu))).2)
            simp [chordBisectTet, h_ab, hNotS, hNotA, hNotB]
          · simp only [chordBisectTet, h_ab, ↓reduceIte, List.filter_cons, List.filter_nil]
            have hIff : (e ⊆ tetFinset (chordBisectMapTet Fin.castSucc t)) ↔ S₀ ⊆ tetFinset t := by
              rw [he_eq, hMapTetFinset, Finset.image_subset_image_iff (Fin.castSucc_injective K.n)]
            by_cases hS : S₀ ⊆ tetFinset t
            · simp only [hIff.mpr hS, hS, decide_true, ↓reduceIte, List.map_singleton]
              rw [hMapTetFinset, he_eq, ← Finset.image_sdiff _ _ (Fin.castSucc_injective K.n)]
            · simp [show ¬ (e ⊆ tetFinset (chordBisectMapTet Fin.castSucc t)) from fun h => hS (hIff.mp h), hS]
  have hPillar3 : ∀ {N_base : ℕ} (M_carr M_bdry : Set (Fin N_base → ℝ))
      (K : ZHLoopMan3 N_base) (a₀ b₀ : Fin K.n),
      IsValidZHLoopMan3 M_carr M_bdry K → a₀ ≠ b₀ →
      (∃ t₀ ∈ K.tets, ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t₀) →
      (∀ f' : Finset (Fin (zhChordBisectMan K a₀ b₀).n),
        (zhChordBisectMan K a₀ b₀).isBdryFace f' →
        (∃ f₀ : Finset (Fin K.n), K.isBdryFace f₀ ∧
          ¬ (({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀) ∧ f' = f₀.image Fin.castSucc) ∨
        (∃ (f₀ : Finset (Fin K.n)) (c d : Fin K.n), K.isBdryFace f₀ ∧
          ({c, d} : Finset (Fin K.n)) = {a₀, b₀} ∧
          ({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀ ∧ f' = f₀.image (chordBisectSubst d))) →
      (∀ f₀ : Finset (Fin K.n),
        K.isBdryFace f₀ → ¬ (({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀) →
        (zhChordBisectMan K a₀ b₀).isBdryFace (f₀.image Fin.castSucc)) →
      (∀ (f₀ : Finset (Fin K.n)) (c d : Fin K.n),
        K.isBdryFace f₀ → ({c, d} : Finset (Fin K.n)) = {a₀, b₀} →
        ({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀ →
        (zhChordBisectMan K a₀ b₀).isBdryFace (f₀.image (chordBisectSubst d))) →
      ∀ v : Fin (zhChordBisectMan K a₀ b₀).n,
        let lkTris := ((zhChordBisectMan K a₀ b₀).tets.filter
          (fun t => decide (v ∈ tetFinset t))).map (fun t => tetFinset t \ {v})
        let lkEdgesSet := (Finset.univ : Finset (Finset (Fin (zhChordBisectMan K a₀ b₀).n))).filter
          (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
        let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
        IsSimpleGraphConn lkVerts lkTris ∧
        ((∃ f : Finset (Fin (zhChordBisectMan K a₀ b₀).n),
            (zhChordBisectMan K a₀ b₀).isBdryFace f ∧ v ∈ f) →
          (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 1) ∧
        ((¬ ∃ f : Finset (Fin (zhChordBisectMan K a₀ b₀).n),
            (zhChordBisectMan K a₀ b₀).isBdryFace f ∧ v ∈ f) →
          (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 2) := by
    intro N_base M_carr M_bdry K a₀ b₀ hValid hab hExTet₀ hBdryFwd hBdryCast hBdrySubst
    rcases hValid with ⟨_, hNodupMap, hTetCard4, _, _, _, hFaceCntK, hEdgeLkK, hVertLkK, _, _, _⟩
    have hNodupTets : K.tets.Nodup := hNodupMap.of_map tetFinset
    have hVertLkTransport : ∀ (v' : Fin (K.n + 1)) (v₀ : Fin K.n) (φ : Fin K.n → Fin (K.n + 1)),
        Function.Injective φ →
        let lkTris₀ := (K.tets.filter (fun t => decide (v₀ ∈ tetFinset t))).map (fun t => tetFinset t \ {v₀})
        let lkTris' := ((zhChordBisectMan K a₀ b₀).tets.filter
          (fun t' => decide (v' ∈ tetFinset t'))).map (fun t' => tetFinset t' \ {v'})
        let lkEdgesSet' := (Finset.univ : Finset (Finset (Fin (K.n + 1)))).filter
          (fun s => s.card = 2 ∧ ∃ f ∈ lkTris', s ⊆ f)
        let lkVerts' := Finset.univ.filter (fun u' => ∃ f ∈ lkTris', u' ∈ f)
        lkTris' = lkTris₀.map (Finset.image φ) →
        ((∃ f' : Finset (Fin (K.n + 1)), (zhChordBisectMan K a₀ b₀).isBdryFace f' ∧ v' ∈ f') ↔
          (∃ f₀ : Finset (Fin K.n), K.isBdryFace f₀ ∧ v₀ ∈ f₀)) →
        IsSimpleGraphConn lkVerts' lkTris' ∧
        ((∃ f' : Finset (Fin (K.n + 1)), (zhChordBisectMan K a₀ b₀).isBdryFace f' ∧ v' ∈ f') →
          (lkVerts'.card : ℤ) - (lkEdgesSet'.card : ℤ) + (lkTris'.length : ℤ) = 1) ∧
        ((¬ ∃ f' : Finset (Fin (K.n + 1)), (zhChordBisectMan K a₀ b₀).isBdryFace f' ∧ v' ∈ f') →
          (lkVerts'.card : ℤ) - (lkEdgesSet'.card : ℤ) + (lkTris'.length : ℤ) = 2) := by
      intro v' v₀ φ hφ lkTris₀ lkTris' lkEdgesSet' lkVerts' hTrisEq hBdryIff
      let lkEdgesSet₀ := (Finset.univ : Finset (Finset (Fin K.n))).filter
        (fun s => s.card = 2 ∧ ∃ f ∈ lkTris₀, s ⊆ f)
      let lkVerts₀ := Finset.univ.filter (fun u => ∃ f ∈ lkTris₀, u ∈ f)
      have hK_vlk := hVertLkK v₀
      have hVertsEq : lkVerts' = lkVerts₀.image φ := by
        ext u'
        simp only [lkVerts', lkVerts₀, hTrisEq, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map]
        constructor
        · rintro ⟨_, ⟨f, hf, rfl⟩, hu'_img⟩
          rcases Finset.mem_image.mp hu'_img with ⟨w, hw_f, rfl⟩
          exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hw_f⟩, rfl⟩
        · intro hu'_img
          rcases Finset.mem_image.mp hu'_img with ⟨w, hw_lk, rfl⟩
          rcases (Finset.mem_filter.mp hw_lk).2 with ⟨f, hf, hw_f⟩
          exact ⟨f.image φ, ⟨f, hf, rfl⟩, Finset.mem_image_of_mem φ hw_f⟩
      have hEdgesSetEq : lkEdgesSet' = lkEdgesSet₀.image (Finset.image φ) := by
        ext q
        simp only [lkEdgesSet', lkEdgesSet₀, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hq_card, f', hf'_mem, hq_sub⟩
          rw [hTrisEq, List.mem_map] at hf'_mem
          rcases hf'_mem with ⟨f, hf_mem, rfl⟩
          let s : Finset (Fin K.n) := f.filter (fun u => φ u ∈ q)
          have hs_sub : s ⊆ f := Finset.filter_subset _ f
          have hs_img : s.image φ = q := by
            ext x'; constructor
            · intro hx'; rcases Finset.mem_image.mp hx' with ⟨u, hu_s, rfl⟩
              exact (Finset.mem_filter.mp hu_s).2
            · intro hx'; rcases Finset.mem_image.mp (hq_sub hx') with ⟨u, hu_f, rfl⟩
              exact Finset.mem_image_of_mem φ (Finset.mem_filter.mpr ⟨hu_f, hx'⟩)
          have hs_card : s.card = 2 := by
            have hc := congrArg Finset.card hs_img
            rw [hq_card, Finset.card_image_of_injective _ hφ] at hc; exact hc
          exact Finset.mem_image.mpr
            ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_card, f, hf_mem, hs_sub⟩, hs_img⟩
        · intro hq_img
          rcases Finset.mem_image.mp hq_img with ⟨s, hs_mem, rfl⟩
          rcases (Finset.mem_filter.mp hs_mem).2 with ⟨hs_card, f, hf_mem, hs_sub⟩
          refine ⟨?_, f.image φ, ?_, Finset.image_subset_image hs_sub⟩
          · rw [Finset.card_image_of_injective _ hφ, hs_card]
          · rw [hTrisEq]; exact List.mem_map_of_mem hf_mem
      have hCardV : lkVerts'.card = lkVerts₀.card := by
        rw [hVertsEq, Finset.card_image_of_injective _ hφ]
      have hCardE : lkEdgesSet'.card = lkEdgesSet₀.card := by
        rw [hEdgesSetEq, Finset.card_image_of_injective _ (Finset.image_injective hφ)]
      have hLenF : lkTris'.length = lkTris₀.length := by
        rw [hTrisEq, List.length_map]
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨hVertsEq ▸ hK_vlk.1.1.image φ, ?_⟩
        intro u' hu' w' hw'
        rw [hVertsEq] at hu' hw'
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hw' with ⟨w, hw, rfl⟩
        clear hu' hw'
        have hWalk := hK_vlk.1.2 u hu w hw
        clear hu hw
        induction hWalk with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hStep ih =>
          rcases hStep with ⟨f, hf, ha_f, hb_f⟩
          refine ih.tail ⟨f.image φ, ?_, Finset.mem_image_of_mem φ ha_f, Finset.mem_image_of_mem φ hb_f⟩
          rw [hTrisEq]; exact List.mem_map_of_mem hf
      · intro hBdry'
        rw [hCardV, hCardE, hLenF]
        exact hK_vlk.2.1 (hBdryIff.mp hBdry')
      · intro hNotBdry'
        rw [hCardV, hCardE, hLenF]
        exact hK_vlk.2.2 (fun h => hNotBdry' (hBdryIff.mpr h))
    intro v
    refine Fin.lastCases ?_ ?_ v
    · dsimp only
      obtain ⟨t₀, ht₀_mem, ht₀_sub⟩ := hExTet₀
      let e_ab : Finset (Fin K.n) := {a₀, b₀}
      have he_ab_card : e_ab.card = 2 := Finset.card_pair hab
      have he_ab_simp : K.isSimplexOf e_ab := ⟨⟨a₀, by simp [e_ab]⟩, t₀, ht₀_mem, ht₀_sub⟩
      let L_ab := K.tets.filter (fun t => decide (e_ab ⊆ tetFinset t))
      let lkEdges_ab := L_ab.map (fun t => tetFinset t \ e_ab)
      let lkVerts_ab := Finset.univ.filter (fun u => ∃ s ∈ lkEdges_ab, u ∈ s)
      let lkTris' := ((zhChordBisectMan K a₀ b₀).tets.filter
        (fun t => decide (Fin.last K.n ∈ tetFinset t))).map (fun t => tetFinset t \ {Fin.last K.n})
      let lkEdgesSet' := (Finset.univ : Finset (Finset (Fin (K.n + 1)))).filter
        (fun s => s.card = 2 ∧ ∃ f ∈ lkTris', s ⊆ f)
      let lkVerts' := Finset.univ.filter (fun u => ∃ f ∈ lkTris', u ∈ f)
      change IsSimpleGraphConn lkVerts' lkTris' ∧
        ((∃ f, (zhChordBisectMan K a₀ b₀).isBdryFace f ∧ Fin.last K.n ∈ f) →
          (lkVerts'.card : ℤ) - (lkEdgesSet'.card : ℤ) + (lkTris'.length : ℤ) = 1) ∧
        ((¬ ∃ f, (zhChordBisectMan K a₀ b₀).isBdryFace f ∧ Fin.last K.n ∈ f) →
          (lkVerts'.card : ℤ) - (lkEdgesSet'.card : ℤ) + (lkTris'.length : ℤ) = 2)
      have hEdgeProps_ab : ∀ s ∈ lkEdges_ab,
          s.card = 2 ∧ a₀ ∉ s ∧ b₀ ∉ s ∧ s ⊆ lkVerts_ab := by
        intro s hs
        rcases List.mem_map.mp hs with ⟨t, ht_filt, rfl⟩
        rw [List.mem_filter] at ht_filt
        have hSub : e_ab ⊆ tetFinset t := of_decide_eq_true ht_filt.2
        refine ⟨?_, by simp [e_ab], by simp [e_ab], ?_⟩
        · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSub, hTetCard4 t ht_filt.1, he_ab_card]
        · intro u hu
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, tetFinset t \ e_ab, hs, hu⟩
      have hNotVertsAB : a₀ ∉ lkVerts_ab ∧ b₀ ∉ lkVerts_ab := by
        refine ⟨fun ha => ?_, fun hb => ?_⟩
        · rcases (Finset.mem_filter.mp ha).2 with ⟨s, hs, ha_s⟩
          exact (hEdgeProps_ab s hs).2.1 ha_s
        · rcases (Finset.mem_filter.mp hb).2 with ⟨s, hs, hb_s⟩
          exact (hEdgeProps_ab s hs).2.2.1 hb_s
      have hNodupEdgesAB : lkEdges_ab.Nodup := by
        dsimp only [lkEdges_ab]
        rw [List.nodup_map_iff_inj_on (hNodupTets.filter _)]
        intro t₁ ht₁ t₂ ht₂ hDiffEq
        rw [List.mem_filter] at ht₁ ht₂
        have hSub₁ : e_ab ⊆ tetFinset t₁ := of_decide_eq_true ht₁.2
        have hSub₂ : e_ab ⊆ tetFinset t₂ := of_decide_eq_true ht₂.2
        have hTetEq : tetFinset t₁ = tetFinset t₂ := by
          rw [← Finset.sdiff_union_of_subset hSub₁, hDiffEq, Finset.sdiff_union_of_subset hSub₂]
        exact (List.nodup_map_iff_inj_on hNodupTets).mp hNodupMap t₁ ht₁.1 t₂ ht₂.1 hTetEq
      have hLkTrisV1 : lkTris' = lkEdges_ab.flatMap
          (fun s => [s.image Fin.castSucc ∪ {Fin.castSucc b₀},
                     s.image Fin.castSucc ∪ {Fin.castSucc a₀}]) := by
        dsimp only [lkTris', lkEdges_ab, L_ab, zhChordBisectMan]
        rw [List.filter_flatMap, List.map_flatMap, List.flatMap_map]
        refine hFlatMapFilterList K.tets (fun t => decide (e_ab ⊆ tetFinset t)) _ _ (fun t _ => ?_)
        by_cases h_ab : e_ab ⊆ tetFinset t
        · have h_ab' : ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t := h_ab
          have hLastA : Fin.last K.n ∈ tetFinset (chordBisectMapTet (chordBisectSubst a₀) t) := by
            rw [hMapTetFinset]; exact (hLastMemSubst a₀ (tetFinset t)).mpr (h_ab (by simp [e_ab]))
          have hLastB : Fin.last K.n ∈ tetFinset (chordBisectMapTet (chordBisectSubst b₀) t) := by
            rw [hMapTetFinset]; exact (hLastMemSubst b₀ (tetFinset t)).mpr (h_ab (by simp [e_ab]))
          simp only [chordBisectTet, h_ab', h_ab, ↓reduceIte, decide_true, List.filter_cons,
            List.filter_nil, hLastA, hLastB, List.map_cons, List.map_nil]
          rw [hMapTetFinset, hMapTetFinset]
          have hDiffA : (tetFinset t).image (chordBisectSubst a₀) \ {Fin.last K.n} =
              (tetFinset t \ e_ab).image Fin.castSucc ∪ {Fin.castSucc b₀} := by
            ext k; refine Fin.lastCases ?_ ?_ k
            · simp [Fin.castSucc_ne_last, (Fin.castSucc_ne_last b₀).symm]
            · intro u
              simp only [Finset.mem_sdiff, hCastMemSubst, Finset.mem_singleton,
                Fin.castSucc_ne_last, not_false_eq_true, and_true, Finset.mem_union,
                Finset.mem_image, Fin.castSucc_inj, exists_eq_right, e_ab, Finset.mem_insert]
              constructor
              · rintro ⟨hua, hut⟩
                by_cases hub : u = b₀
                · exact Or.inr hub
                · exact Or.inl ⟨hut, by simp [hua, hub]⟩
              · rintro (⟨hut, hu_ab⟩ | rfl)
                · simp only [not_or] at hu_ab; exact ⟨hu_ab.1, hut⟩
                · exact ⟨hab.symm, h_ab (by simp [e_ab])⟩
          have hDiffB : (tetFinset t).image (chordBisectSubst b₀) \ {Fin.last K.n} =
              (tetFinset t \ e_ab).image Fin.castSucc ∪ {Fin.castSucc a₀} := by
            ext k; refine Fin.lastCases ?_ ?_ k
            · simp [Fin.castSucc_ne_last, (Fin.castSucc_ne_last a₀).symm]
            · intro u
              simp only [Finset.mem_sdiff, hCastMemSubst, Finset.mem_singleton,
                Fin.castSucc_ne_last, not_false_eq_true, and_true, Finset.mem_union,
                Finset.mem_image, Fin.castSucc_inj, exists_eq_right, e_ab, Finset.mem_insert]
              constructor
              · rintro ⟨hub, hut⟩
                by_cases hua : u = a₀
                · exact Or.inr hua
                · exact Or.inl ⟨hut, by simp [hua, hub]⟩
              · rintro (⟨hut, hu_ab⟩ | rfl)
                · simp only [not_or] at hu_ab; exact ⟨hu_ab.2, hut⟩
                · exact ⟨hab, h_ab (by simp [e_ab])⟩
          rw [hDiffA, hDiffB]
        · have h_ab' : ¬ (({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t) := h_ab
          have hNotL : Fin.last K.n ∉ tetFinset (chordBisectMapTet Fin.castSucc t) := by
            rw [hMapTetFinset]; intro hMem
            rcases Finset.mem_image.mp hMem with ⟨u, _, huEq⟩
            exact Fin.castSucc_ne_last u huEq
          simp [chordBisectTet, h_ab', h_ab, hNotL]
      have hLenTrisV1 : lkTris'.length = 2 * lkEdges_ab.length := by
        rw [hLkTrisV1]
        have hTwo : ∀ (es : List (Finset (Fin K.n))),
            (es.flatMap (fun s => [s.image Fin.castSucc ∪ {Fin.castSucc b₀},
              s.image Fin.castSucc ∪ {Fin.castSucc a₀}])).length = 2 * es.length := by
          intro es; induction es with
          | nil => simp
          | cons hd tl ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega
        exact hTwo lkEdges_ab
      let s₀ : Finset (Fin K.n) := tetFinset t₀ \ e_ab
      have hs₀_mem : s₀ ∈ lkEdges_ab :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨ht₀_mem, decide_eq_true ht₀_sub⟩)
      have hVertsV1 : lkVerts' = lkVerts_ab.image Fin.castSucc ∪ {Fin.castSucc a₀, Fin.castSucc b₀} := by
        ext k; refine Fin.lastCases ?_ ?_ k
        · have hNotRhs : Fin.last K.n ∉ lkVerts_ab.image Fin.castSucc ∪ {Fin.castSucc a₀, Fin.castSucc b₀} := by
            intro hMem
            rcases Finset.mem_union.mp hMem with h1 | h2
            · rcases Finset.mem_image.mp h1 with ⟨u, _, huEq⟩; exact Fin.castSucc_ne_last u huEq
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
              rcases h2 with h2 | h2 <;> exact Fin.castSucc_ne_last _ h2.symm
          have hNotLhs : Fin.last K.n ∉ lkVerts' := by
            intro hMem
            rcases (Finset.mem_filter.mp hMem).2 with ⟨f', hf', hL⟩
            rw [hLkTrisV1, List.mem_flatMap] at hf'
            rcases hf' with ⟨s, _, hf'_in⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'_in
            rcases hf'_in with rfl | rfl
            · rcases Finset.mem_union.mp hL with hLs | hLb
              · rcases Finset.mem_image.mp hLs with ⟨u, _, huEq⟩; exact Fin.castSucc_ne_last u huEq
              · exact Fin.castSucc_ne_last b₀ (Finset.mem_singleton.mp hLb).symm
            · rcases Finset.mem_union.mp hL with hLs | hLa
              · rcases Finset.mem_image.mp hLs with ⟨u, _, huEq⟩; exact Fin.castSucc_ne_last u huEq
              · exact Fin.castSucc_ne_last a₀ (Finset.mem_singleton.mp hLa).symm
          exact iff_of_false hNotLhs hNotRhs
        · intro u
          simp only [lkVerts', lkVerts_ab, hLkTrisV1, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union, Finset.mem_image, Fin.castSucc_inj, exists_eq_right,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨f', hf', hu_f'⟩
            rcases List.mem_flatMap.mp hf' with ⟨s, hs, hf'_in⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'_in
            rcases hf'_in with rfl | rfl
            · simp only [Finset.mem_union, Finset.mem_image, Fin.castSucc_inj, exists_eq_right,
                Finset.mem_singleton] at hu_f'
              rcases hu_f' with hu_s | rfl
              · exact Or.inl ⟨s, hs, hu_s⟩
              · exact Or.inr (Or.inr rfl)
            · simp only [Finset.mem_union, Finset.mem_image, Fin.castSucc_inj, exists_eq_right,
                Finset.mem_singleton] at hu_f'
              rcases hu_f' with hu_s | rfl
              · exact Or.inl ⟨s, hs, hu_s⟩
              · exact Or.inr (Or.inl rfl)
          · rintro (⟨s, hs, hu_s⟩ | rfl | rfl)
            · exact ⟨s.image Fin.castSucc ∪ {Fin.castSucc b₀},
                List.mem_flatMap.mpr ⟨s, hs, by simp⟩,
                Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu_s)⟩
            · exact ⟨s₀.image Fin.castSucc ∪ {Fin.castSucc u},
                List.mem_flatMap.mpr ⟨s₀, hs₀_mem, by simp⟩,
                Finset.mem_union_right _ (by simp)⟩
            · exact ⟨s₀.image Fin.castSucc ∪ {Fin.castSucc u},
                List.mem_flatMap.mpr ⟨s₀, hs₀_mem, by simp⟩,
                Finset.mem_union_right _ (by simp)⟩
      have hCardVertsV1 : lkVerts'.card = lkVerts_ab.card + 2 := by
        have hDisj : Disjoint (lkVerts_ab.image Fin.castSucc) {Fin.castSucc a₀, Fin.castSucc b₀} := by
          rw [Finset.disjoint_left]; intro k hk h_ab
          rcases Finset.mem_image.mp hk with ⟨u, hu, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.castSucc_inj] at h_ab
          rcases h_ab with rfl | rfl
          · exact hNotVertsAB.1 hu
          · exact hNotVertsAB.2 hu
        rw [hVertsV1, Finset.card_union_of_disjoint hDisj,
          Finset.card_image_of_injective _ (Fin.castSucc_injective K.n),
          Finset.card_pair (Fin.castSucc_inj.not.mpr hab)]
      let E₀ := lkEdges_ab.toFinset.image (Finset.image Fin.castSucc)
      let E_a := lkVerts_ab.image (fun u => ({Fin.castSucc a₀, Fin.castSucc u} : Finset (Fin (K.n + 1))))
      let E_b := lkVerts_ab.image (fun u => ({Fin.castSucc b₀, Fin.castSucc u} : Finset (Fin (K.n + 1))))
      have hEdgesSetV1 : lkEdgesSet' = E₀ ∪ (E_a ∪ E_b) := by
        ext q
        simp only [lkEdgesSet', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨hq_card, f', hf', hq_sub⟩
          rw [hLkTrisV1, List.mem_flatMap] at hf'
          rcases hf' with ⟨s, hs, hf'_in⟩
          obtain ⟨hs_card, _ha_not_s, _hb_not_s, hs_sub_verts⟩ := hEdgeProps_ab s hs
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'_in
          rcases hf'_in with rfl | rfl
          · by_cases hb_q : Fin.castSucc b₀ ∈ q
            · obtain ⟨x₁, x₂, hx₁₂, rfl⟩ := Finset.card_eq_two.mp hq_card
              simp only [Finset.mem_insert, Finset.mem_singleton] at hb_q
              rcases hb_q with hbx | hbx
              · rw [← hbx] at hx₁₂ hq_sub ⊢
                have hx₂_mem := hq_sub (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self x₂)))
                simp only [Finset.mem_union, Finset.mem_singleton] at hx₂_mem
                rcases hx₂_mem with hx₂_s | hx₂_b
                · rcases Finset.mem_image.mp hx₂_s with ⟨u, hu_s, rfl⟩
                  exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨u, hs_sub_verts hu_s, rfl⟩))
                · exact False.elim (hx₁₂ hx₂_b.symm)
              · rw [← hbx, Finset.pair_comm x₁ (Fin.castSucc b₀)]
                have hx₁_mem := hq_sub (Finset.mem_insert_self x₁ _)
                simp only [Finset.mem_union, Finset.mem_singleton] at hx₁_mem
                rcases hx₁_mem with hx₁_s | hx₁_b
                · rcases Finset.mem_image.mp hx₁_s with ⟨u, hu_s, rfl⟩
                  exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨u, hs_sub_verts hu_s, rfl⟩))
                · exact False.elim (hx₁₂ (hx₁_b.trans hbx))
            · have hq_s : q ⊆ s.image Fin.castSucc := by
                intro x hx
                rcases Finset.mem_union.mp (hq_sub hx) with hx_s | hx_b
                · exact hx_s
                · exact False.elim (hb_q (Finset.mem_singleton.mp hx_b ▸ hx))
              have hEqQ : q = s.image Fin.castSucc :=
                Finset.eq_of_subset_of_card_le hq_s
                  (by rw [Finset.card_image_of_injective _ (Fin.castSucc_injective K.n), hs_card, hq_card])
              exact Or.inl (hEqQ ▸ Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hs))
          · by_cases ha_q : Fin.castSucc a₀ ∈ q
            · obtain ⟨x₁, x₂, hx₁₂, rfl⟩ := Finset.card_eq_two.mp hq_card
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha_q
              rcases ha_q with hax | hax
              · rw [← hax] at hx₁₂ hq_sub ⊢
                have hx₂_mem := hq_sub (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self x₂)))
                simp only [Finset.mem_union, Finset.mem_singleton] at hx₂_mem
                rcases hx₂_mem with hx₂_s | hx₂_a
                · rcases Finset.mem_image.mp hx₂_s with ⟨u, hu_s, rfl⟩
                  exact Or.inr (Or.inl (Finset.mem_image.mpr ⟨u, hs_sub_verts hu_s, rfl⟩))
                · exact False.elim (hx₁₂ hx₂_a.symm)
              · rw [← hax, Finset.pair_comm x₁ (Fin.castSucc a₀)]
                have hx₁_mem := hq_sub (Finset.mem_insert_self x₁ _)
                simp only [Finset.mem_union, Finset.mem_singleton] at hx₁_mem
                rcases hx₁_mem with hx₁_s | hx₁_a
                · rcases Finset.mem_image.mp hx₁_s with ⟨u, hu_s, rfl⟩
                  exact Or.inr (Or.inl (Finset.mem_image.mpr ⟨u, hs_sub_verts hu_s, rfl⟩))
                · exact False.elim (hx₁₂ (hx₁_a.trans hax))
            · have hq_s : q ⊆ s.image Fin.castSucc := by
                intro x hx
                rcases Finset.mem_union.mp (hq_sub hx) with hx_s | hx_a
                · exact hx_s
                · exact False.elim (ha_q (Finset.mem_singleton.mp hx_a ▸ hx))
              have hEqQ : q = s.image Fin.castSucc :=
                Finset.eq_of_subset_of_card_le hq_s
                  (by rw [Finset.card_image_of_injective _ (Fin.castSucc_injective K.n), hs_card, hq_card])
              exact Or.inl (hEqQ ▸ Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hs))
        · rintro (hq0 | hqa | hqb)
          · rcases Finset.mem_image.mp hq0 with ⟨s, hs_tf, rfl⟩
            have hs : s ∈ lkEdges_ab := List.mem_toFinset.mp hs_tf
            refine ⟨?_, s.image Fin.castSucc ∪ {Fin.castSucc b₀}, ?_, Finset.subset_union_left⟩
            · rw [Finset.card_image_of_injective _ (Fin.castSucc_injective K.n), (hEdgeProps_ab s hs).1]
            · rw [hLkTrisV1]; exact List.mem_flatMap.mpr ⟨s, hs, by simp⟩
          · rcases Finset.mem_image.mp hqa with ⟨u, hu_v, rfl⟩
            rcases (Finset.mem_filter.mp hu_v).2 with ⟨s, hs, hu_s⟩
            have hua : a₀ ≠ u := fun h => hNotVertsAB.1 (h ▸ hu_v)
            refine ⟨Finset.card_pair (Fin.castSucc_inj.not.mpr hua),
              s.image Fin.castSucc ∪ {Fin.castSucc a₀}, ?_, ?_⟩
            · rw [hLkTrisV1]; exact List.mem_flatMap.mpr ⟨s, hs, by simp⟩
            · intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
              rcases hk with rfl | rfl
              · exact Finset.mem_union_right _ (by simp)
              · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu_s)
          · rcases Finset.mem_image.mp hqb with ⟨u, hu_v, rfl⟩
            rcases (Finset.mem_filter.mp hu_v).2 with ⟨s, hs, hu_s⟩
            have hub : b₀ ≠ u := fun h => hNotVertsAB.2 (h ▸ hu_v)
            refine ⟨Finset.card_pair (Fin.castSucc_inj.not.mpr hub),
              s.image Fin.castSucc ∪ {Fin.castSucc b₀}, ?_, ?_⟩
            · rw [hLkTrisV1]; exact List.mem_flatMap.mpr ⟨s, hs, by simp⟩
            · intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
              rcases hk with rfl | rfl
              · exact Finset.mem_union_right _ (by simp)
              · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu_s)
      have hCardEdgesV1 : lkEdgesSet'.card = lkEdges_ab.length + 2 * lkVerts_ab.card := by
        have hDisjAB : Disjoint E_a E_b := by
          rw [Finset.disjoint_left]; intro q hqa hqb
          rcases Finset.mem_image.mp hqa with ⟨u₁, hu₁, rfl⟩
          rcases Finset.mem_image.mp hqb with ⟨u₂, _, hEq⟩
          have hb_mem : Fin.castSucc b₀ ∈ ({Fin.castSucc a₀, Fin.castSucc u₁} : Finset (Fin (K.n + 1))) := hEq ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.castSucc_inj] at hb_mem
          rcases hb_mem with rfl | rfl
          · exact hab rfl
          · exact hNotVertsAB.2 hu₁
        have hDisj0 : Disjoint E₀ (E_a ∪ E_b) := by
          rw [Finset.disjoint_left]; intro q hq0 hqab
          rcases Finset.mem_image.mp hq0 with ⟨s, hs_tf, rfl⟩
          have hs := List.mem_toFinset.mp hs_tf
          rcases Finset.mem_union.mp hqab with hqa | hqb
          · rcases Finset.mem_image.mp hqa with ⟨u, _, hEq⟩
            have ha_in : Fin.castSucc a₀ ∈ s.image Fin.castSucc := hEq ▸ by simp
            rcases Finset.mem_image.mp ha_in with ⟨w, hw_s, hwEq⟩
            exact (hEdgeProps_ab s hs).2.1 (Fin.castSucc_inj.mp hwEq ▸ hw_s)
          · rcases Finset.mem_image.mp hqb with ⟨u, _, hEq⟩
            have hb_in : Fin.castSucc b₀ ∈ s.image Fin.castSucc := hEq ▸ by simp
            rcases Finset.mem_image.mp hb_in with ⟨w, hw_s, hwEq⟩
            exact (hEdgeProps_ab s hs).2.2.1 (Fin.castSucc_inj.mp hwEq ▸ hw_s)
        have hCardE0 : E₀.card = lkEdges_ab.length := by
          dsimp only [E₀]
          rw [Finset.card_image_of_injective _ (Finset.image_injective (Fin.castSucc_injective K.n)),
            List.toFinset_card_of_nodup hNodupEdgesAB]
        have hCardEa : E_a.card = lkVerts_ab.card :=
          Finset.card_image_of_injective lkVerts_ab (fun _ _ hEq => Fin.castSucc_inj.mp (hPairInj (Fin.castSucc a₀) hEq))
        have hCardEb : E_b.card = lkVerts_ab.card :=
          Finset.card_image_of_injective lkVerts_ab (fun _ _ hEq => Fin.castSucc_inj.mp (hPairInj (Fin.castSucc b₀) hEq))
        rw [hEdgesSetV1, Finset.card_union_of_disjoint hDisj0, Finset.card_union_of_disjoint hDisjAB,
          hCardE0, hCardEa, hCardEb]
        omega
      have hHandshake : ∑ u ∈ lkVerts_ab, (lkEdges_ab.filter (fun s => decide (u ∈ s))).length =
          2 * lkEdges_ab.length := by
        have hGen : ∀ es : List (Finset (Fin K.n)),
            (∀ s ∈ es, s.card = 2 ∧ s ⊆ lkVerts_ab) →
            ∑ u ∈ lkVerts_ab, (es.filter (fun s => decide (u ∈ s))).length = 2 * es.length := by
          intro es hes
          induction es with
          | nil => simp
          | cons s tl ih =>
            obtain ⟨hs_card, hs_sub⟩ := hes s List.mem_cons_self
            have hStep : ∀ u : Fin K.n,
                ((s :: tl).filter (fun q => decide (u ∈ q))).length =
                (if u ∈ s then 1 else 0) + (tl.filter (fun q => decide (u ∈ q))).length := by
              intro u; by_cases hu : u ∈ s <;> simp [List.filter_cons, hu] <;> omega
            simp_rw [hStep]
            rw [Finset.sum_add_distrib, ← Finset.card_filter]
            have hFiltS : lkVerts_ab.filter (fun u => u ∈ s) = s := by
              ext u; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun hu => ⟨hs_sub hu, hu⟩⟩
            rw [hFiltS, hs_card, ih (fun q hq => hes q (List.mem_cons_of_mem s hq))]
            simp only [List.length_cons]; omega
        exact hGen lkEdges_ab (fun s hs => ⟨(hEdgeProps_ab s hs).1, (hEdgeProps_ab s hs).2.2.2⟩)
      have hBdryV1 : (∃ f' : Finset (Fin (K.n + 1)),
          (zhChordBisectMan K a₀ b₀).isBdryFace f' ∧ Fin.last K.n ∈ f') ↔
          (∃ f₀ : Finset (Fin K.n), K.isBdryFace f₀ ∧ e_ab ⊆ f₀) := by
        constructor
        · rintro ⟨f', hf'_bdry, hLast_f'⟩
          rcases hBdryFwd f' hf'_bdry with
            ⟨f₀, _, _, rfl⟩ | ⟨f₀, _, _, hf₀_bdry, _, hAB, _⟩
          · rcases Finset.mem_image.mp hLast_f' with ⟨u, _, huEq⟩
            exact False.elim (Fin.castSucc_ne_last u huEq)
          · exact ⟨f₀, hf₀_bdry, hAB⟩
        · rintro ⟨f₀, hf₀_bdry, hAB⟩
          exact ⟨f₀.image (chordBisectSubst a₀),
            hBdrySubst f₀ b₀ a₀ hf₀_bdry (Finset.pair_comm b₀ a₀) hAB,
            (hLastMemSubst a₀ f₀).mpr (hAB (by simp [e_ab]))⟩
      have hK_lk_ab := hEdgeLkK e_ab he_ab_card he_ab_simp
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨⟨Fin.castSucc a₀, hVertsV1 ▸ by simp⟩, ?_⟩
        obtain ⟨u₀, hu₀_s₀⟩ := Finset.card_pos.mp (by rw [(hEdgeProps_ab s₀ hs₀_mem).1]; omega)
        have hToA : ∀ k ∈ lkVerts',
            Relation.ReflTransGen (fun p q => ∃ f' ∈ lkTris', p ∈ f' ∧ q ∈ f') k (Fin.castSucc a₀) := by
          intro k hk; rw [hVertsV1] at hk
          rcases Finset.mem_union.mp hk with hkV | hkAB
          · rcases Finset.mem_image.mp hkV with ⟨u, hu_v, rfl⟩
            rcases (Finset.mem_filter.mp hu_v).2 with ⟨s, hs, hu_s⟩
            refine Relation.ReflTransGen.single ⟨s.image Fin.castSucc ∪ {Fin.castSucc a₀}, ?_,
              Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu_s),
              Finset.mem_union_right _ (by simp)⟩
            rw [hLkTrisV1]; exact List.mem_flatMap.mpr ⟨s, hs, by simp⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hkAB
            rcases hkAB with rfl | rfl
            · exact Relation.ReflTransGen.refl
            · refine (Relation.ReflTransGen.single (b := Fin.castSucc u₀)
                ⟨s₀.image Fin.castSucc ∪ {Fin.castSucc b₀}, ?_,
                  Finset.mem_union_right _ (by simp),
                  Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu₀_s₀)⟩).trans
                (Relation.ReflTransGen.single
                  ⟨s₀.image Fin.castSucc ∪ {Fin.castSucc a₀}, ?_,
                    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu₀_s₀),
                    Finset.mem_union_right _ (by simp)⟩)
              · rw [hLkTrisV1]; exact List.mem_flatMap.mpr ⟨s₀, hs₀_mem, by simp⟩
              · rw [hLkTrisV1]; exact List.mem_flatMap.mpr ⟨s₀, hs₀_mem, by simp⟩
        intro x hx y hy
        exact (hToA x hx).trans (hSymmRTG (fun p q ⟨c, hc, hp, hq⟩ => ⟨c, hc, hq, hp⟩) _ _ (hToA y hy))
      · intro hBdry'
        obtain ⟨hCardDeg1, hDeg12⟩ := hK_lk_ab.2.1 (hBdryV1.mp hBdry')
        let deg : Fin K.n → ℕ := fun u => (lkEdges_ab.filter (fun s => decide (u ∈ s))).length
        have hCardSplit := Finset.card_filter_add_card_filter_not (s := lkVerts_ab) (fun u => deg u = 1)
        have hSumSplit := Finset.sum_filter_add_sum_filter_not lkVerts_ab (fun u => deg u = 1) deg
        have hSum1 : ∑ u ∈ lkVerts_ab.filter (fun u => deg u = 1), deg u =
            (lkVerts_ab.filter (fun u => deg u = 1)).card := by
          calc ∑ u ∈ lkVerts_ab.filter (fun u => deg u = 1), deg u
              = ∑ _u ∈ lkVerts_ab.filter (fun u => deg u = 1), 1 :=
                Finset.sum_congr rfl (fun u hu => (Finset.mem_filter.mp hu).2)
            _ = (lkVerts_ab.filter (fun u => deg u = 1)).card := by simp
        have hSum2 : ∑ u ∈ lkVerts_ab.filter (fun u => ¬ deg u = 1), deg u =
            2 * (lkVerts_ab.filter (fun u => ¬ deg u = 1)).card := by
          calc ∑ u ∈ lkVerts_ab.filter (fun u => ¬ deg u = 1), deg u
              = ∑ _u ∈ lkVerts_ab.filter (fun u => ¬ deg u = 1), 2 := by
                refine Finset.sum_congr rfl (fun u hu => ?_)
                rcases Finset.mem_filter.mp hu with ⟨hu_v, hnot1⟩
                rcases hDeg12 u hu_v with h1 | h2
                · exact False.elim (hnot1 h1)
                · exact h2
            _ = 2 * (lkVerts_ab.filter (fun u => ¬ deg u = 1)).card := by simp [mul_comm]
        have hCardDeg1' : (lkVerts_ab.filter (fun u => deg u = 1)).card = 2 := hCardDeg1
        have hHandshake' : ∑ u ∈ lkVerts_ab, deg u = 2 * lkEdges_ab.length := hHandshake
        rw [hSum1, hSum2, hCardDeg1', hHandshake'] at hSumSplit
        rw [hCardDeg1'] at hCardSplit
        rw [hCardVertsV1, hCardEdgesV1, hLenTrisV1]; omega
      · intro hNotBdry'
        have hDeg2 := hK_lk_ab.2.2 (fun h => hNotBdry' (hBdryV1.mpr h))
        have hSum2 : ∑ u ∈ lkVerts_ab, (lkEdges_ab.filter (fun s => decide (u ∈ s))).length =
            2 * lkVerts_ab.card := by
          calc ∑ u ∈ lkVerts_ab, (lkEdges_ab.filter (fun s => decide (u ∈ s))).length
              = ∑ _u ∈ lkVerts_ab, 2 := Finset.sum_congr rfl (fun u hu => hDeg2 u hu)
            _ = 2 * lkVerts_ab.card := by simp [mul_comm]
        rw [hCardVertsV1, hCardEdgesV1, hLenTrisV1]; omega
    · intro u
      dsimp only
      by_cases hu_ab : u = a₀ ∨ u = b₀
      · have hCaseV2 : ∀ (c d : Fin K.n),
            ({c, d} : Finset (Fin K.n)) = {a₀, b₀} → c ≠ d →
            let lkTris := ((zhChordBisectMan K a₀ b₀).tets.filter
              (fun t => decide (Fin.castSucc c ∈ tetFinset t))).map (fun t => tetFinset t \ {Fin.castSucc c})
            let lkEdgesSet := (Finset.univ : Finset (Finset (Fin (K.n + 1)))).filter
              (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
            let lkVerts := Finset.univ.filter (fun x => ∃ f ∈ lkTris, x ∈ f)
            IsSimpleGraphConn lkVerts lkTris ∧
            ((∃ f : Finset (Fin (K.n + 1)), (zhChordBisectMan K a₀ b₀).isBdryFace f ∧ Fin.castSucc c ∈ f) →
              (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 1) ∧
            ((¬ ∃ f : Finset (Fin (K.n + 1)), (zhChordBisectMan K a₀ b₀).isBdryFace f ∧ Fin.castSucc c ∈ f) →
              (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 2) := by
          intro c d hcdEq hcd_ne
          have hcd_cases : (c = a₀ ∧ d = b₀) ∨ (c = b₀ ∧ d = a₀) := by
            have hc_m : c ∈ ({a₀, b₀} : Finset (Fin K.n)) := hcdEq ▸ by simp
            have hd_m : d ∈ ({a₀, b₀} : Finset (Fin K.n)) := hcdEq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hc_m hd_m
            rcases hc_m with hc | hc <;> rcases hd_m with hd | hd
            · exact False.elim (hcd_ne (hc.trans hd.symm))
            · exact Or.inl ⟨hc, hd⟩
            · exact Or.inr ⟨hc, hd⟩
            · exact False.elim (hcd_ne (hc.trans hd.symm))
          have hc_subst : chordBisectSubst d c = Fin.castSucc c := by simp [chordBisectSubst, hcd_ne]
          refine hVertLkTransport (Fin.castSucc c) c (chordBisectSubst d) (hSubstInj d) ?_ ?_
          · dsimp only [zhChordBisectMan]
            rw [List.filter_flatMap, List.map_flatMap, List.map_map]
            refine hFlatMapFilterEq K.tets (fun t => decide (c ∈ tetFinset t))
              _ (fun t => (tetFinset t \ {c}).image (chordBisectSubst d)) (fun t _ => ?_)
            by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t
            · simp only [chordBisectTet, h_ab, ↓reduceIte]
              have hc_t : c ∈ tetFinset t := h_ab (hcdEq ▸ by simp)
              rcases hcd_cases with ⟨hc, hd⟩ | ⟨hc, hd⟩
              · rw [hc] at hc_t
                rw [hc, hd] at hc_subst ⊢
                have hNotA : Fin.castSucc a₀ ∉ tetFinset (chordBisectMapTet (chordBisectSubst a₀) t) := by
                  rw [hMapTetFinset]; exact hCastNotMemSubst a₀ (tetFinset t)
                have hInB : Fin.castSucc a₀ ∈ tetFinset (chordBisectMapTet (chordBisectSubst b₀) t) := by
                  rw [hMapTetFinset]; exact (hCastMemSubst b₀ a₀ (tetFinset t)).mpr ⟨hab, hc_t⟩
                simp only [hc_t, decide_true, ↓reduceIte, List.filter_cons, List.filter_nil,
                  hNotA, hInB, decide_false, Bool.false_eq_true, List.map_singleton]
                rw [hMapTetFinset, ← hc_subst, ← Finset.image_singleton,
                  Finset.image_sdiff _ _ (hSubstInj b₀)]
              · rw [hc] at hc_t
                rw [hc, hd] at hc_subst ⊢
                have hInA : Fin.castSucc b₀ ∈ tetFinset (chordBisectMapTet (chordBisectSubst a₀) t) := by
                  rw [hMapTetFinset]; exact (hCastMemSubst a₀ b₀ (tetFinset t)).mpr ⟨hab.symm, hc_t⟩
                have hNotB : Fin.castSucc b₀ ∉ tetFinset (chordBisectMapTet (chordBisectSubst b₀) t) := by
                  rw [hMapTetFinset]; exact hCastNotMemSubst b₀ (tetFinset t)
                simp only [hc_t, decide_true, ↓reduceIte, List.filter_cons, List.filter_nil,
                  hInA, hNotB, decide_false, Bool.false_eq_true, List.map_singleton]
                rw [hMapTetFinset, ← hc_subst, ← Finset.image_singleton,
                  Finset.image_sdiff _ _ (hSubstInj a₀)]
            · simp only [chordBisectTet, h_ab, ↓reduceIte, List.filter_cons, List.filter_nil]
              have hIff : Fin.castSucc c ∈ tetFinset (chordBisectMapTet Fin.castSucc t) ↔ c ∈ tetFinset t := by
                rw [hMapTetFinset]; simp [Fin.castSucc_inj]
              by_cases hc_t : c ∈ tetFinset t
              · have hd_notT : d ∉ tetFinset t := by
                  intro hdT; apply h_ab; rw [← hcdEq]
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl <;> assumption
                have hd_notDiff : d ∉ tetFinset t \ {c} := fun h => hd_notT (Finset.mem_sdiff.mp h).1
                simp only [hIff.mpr hc_t, hc_t, decide_true, ↓reduceIte, List.map_singleton]
                rw [hMapTetFinset, ← Finset.image_singleton,
                  ← Finset.image_sdiff _ _ (Fin.castSucc_injective K.n),
                  hImageSubstOfNotMem d (tetFinset t \ {c}) hd_notDiff]
              · simp [show Fin.castSucc c ∉ tetFinset (chordBisectMapTet Fin.castSucc t)
                  from fun h => hc_t (hIff.mp h), hc_t]
          · constructor
            · rintro ⟨f', hf'_bdry, hc_f'⟩
              rcases hBdryFwd f' hf'_bdry with
                ⟨f₀, hf₀_bdry, _, rfl⟩ | ⟨f₀, _, d', hf₀_bdry, _, _, rfl⟩
              · rcases Finset.mem_image.mp hc_f' with ⟨w, hw_f₀, hwEq⟩
                exact ⟨f₀, hf₀_bdry, Fin.castSucc_inj.mp hwEq ▸ hw_f₀⟩
              · exact ⟨f₀, hf₀_bdry, ((hCastMemSubst d' c f₀).mp hc_f').2⟩
            · rintro ⟨f₀, hf₀_bdry, hc_f₀⟩
              by_cases h_ab_f₀ : ({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀
              · exact ⟨f₀.image (chordBisectSubst d), hBdrySubst f₀ c d hf₀_bdry hcdEq h_ab_f₀,
                  (hCastMemSubst d c f₀).mpr ⟨hcd_ne, hc_f₀⟩⟩
              · exact ⟨f₀.image Fin.castSucc, hBdryCast f₀ hf₀_bdry h_ab_f₀,
                  Finset.mem_image_of_mem _ hc_f₀⟩
        rcases hu_ab with rfl | rfl
        · exact hCaseV2 u b₀ rfl hab
        · exact hCaseV2 u a₀ (Finset.pair_comm u a₀) hab.symm
      · push_neg at hu_ab
        rcases hu_ab with ⟨hu_ne_a, hu_ne_b⟩
        let f_abu : Finset (Fin K.n) := {a₀, b₀, u}
        have hf_abu_card : f_abu.card = 3 := by
          dsimp only [f_abu]
          rw [Finset.card_insert_of_notMem (by simp [hab, hu_ne_a.symm]),
              Finset.card_insert_of_notMem (by simp [hu_ne_b.symm]),
              Finset.card_singleton]
        have hBdryU : (∃ f' : Finset (Fin (K.n + 1)),
            (zhChordBisectMan K a₀ b₀).isBdryFace f' ∧ Fin.castSucc u ∈ f') ↔
            (∃ f₀ : Finset (Fin K.n), K.isBdryFace f₀ ∧ u ∈ f₀) := by
          constructor
          · rintro ⟨f', hf'_bdry, hu_f'⟩
            rcases hBdryFwd f' hf'_bdry with
              ⟨f₀, hf₀_bdry, _, rfl⟩ | ⟨f₀, _, d, hf₀_bdry, _, _, rfl⟩
            · rcases Finset.mem_image.mp hu_f' with ⟨w, hw_f₀, hwEq⟩
              exact ⟨f₀, hf₀_bdry, Fin.castSucc_inj.mp hwEq ▸ hw_f₀⟩
            · exact ⟨f₀, hf₀_bdry, ((hCastMemSubst d u f₀).mp hu_f').2⟩
          · rintro ⟨f₀, hf₀_bdry, hu_f₀⟩
            by_cases h_ab_f₀ : ({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀
            · exact ⟨f₀.image (chordBisectSubst a₀),
                hBdrySubst f₀ b₀ a₀ hf₀_bdry (Finset.pair_comm b₀ a₀) h_ab_f₀,
                (hCastMemSubst a₀ u f₀).mpr ⟨hu_ne_a, hu_f₀⟩⟩
            · exact ⟨f₀.image Fin.castSucc, hBdryCast f₀ hf₀_bdry h_ab_f₀,
                Finset.mem_image_of_mem _ hu_f₀⟩
        by_cases hSimpABU : K.isSimplexOf f_abu
        · let lkTris₀ := (K.tets.filter (fun t => decide (u ∈ tetFinset t))).map (fun t => tetFinset t \ {u})
          let lkEdgesSet₀ := (Finset.univ : Finset (Finset (Fin K.n))).filter
            (fun s => s.card = 2 ∧ ∃ f ∈ lkTris₀, s ⊆ f)
          let lkVerts₀ := Finset.univ.filter (fun x => ∃ f ∈ lkTris₀, x ∈ f)
          let lkTris' := ((zhChordBisectMan K a₀ b₀).tets.filter
            (fun t => decide (Fin.castSucc u ∈ tetFinset t))).map (fun t => tetFinset t \ {Fin.castSucc u})
          let lkEdgesSet' := (Finset.univ : Finset (Finset (Fin (K.n + 1)))).filter
            (fun s => s.card = 2 ∧ ∃ f ∈ lkTris', s ⊆ f)
          let lkVerts' := Finset.univ.filter (fun x => ∃ f ∈ lkTris', x ∈ f)
          change IsSimpleGraphConn lkVerts' lkTris' ∧
            ((∃ f, (zhChordBisectMan K a₀ b₀).isBdryFace f ∧ Fin.castSucc u ∈ f) →
              (lkVerts'.card : ℤ) - (lkEdgesSet'.card : ℤ) + (lkTris'.length : ℤ) = 1) ∧
            ((¬ ∃ f, (zhChordBisectMan K a₀ b₀).isBdryFace f ∧ Fin.castSucc u ∈ f) →
              (lkVerts'.card : ℤ) - (lkEdgesSet'.card : ℤ) + (lkTris'.length : ℤ) = 2)
          let L := K.tets.filter (fun t => decide (f_abu ⊆ tetFinset t))
          have hPerTetV4 : ∀ t ∈ K.tets,
              (((chordBisectTet a₀ b₀ t).filter
                (fun t' => decide (Fin.castSucc u ∈ tetFinset t'))).map
                (fun t' => tetFinset t' \ {Fin.castSucc u})) =
              if decide (f_abu ⊆ tetFinset t) = true then
                [(tetFinset t \ {u}).image (chordBisectSubst a₀),
                 (tetFinset t \ {u}).image (chordBisectSubst b₀)]
              else if decide (u ∈ tetFinset t) = true then
                [(tetFinset t \ {u}).image Fin.castSucc]
              else [] := by
            intro t _
            by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t
            · simp only [chordBisectTet, h_ab, ↓reduceIte]
              by_cases hu_t : u ∈ tetFinset t
              · have hf_sub : f_abu ⊆ tetFinset t := by
                  intro x hx; simp only [f_abu, Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl
                  · exact h_ab (by simp)
                  · exact h_ab (by simp)
                  · exact hu_t
                have hInA : Fin.castSucc u ∈ tetFinset (chordBisectMapTet (chordBisectSubst a₀) t) := by
                  rw [hMapTetFinset]; exact (hCastMemSubst a₀ u (tetFinset t)).mpr ⟨hu_ne_a, hu_t⟩
                have hInB : Fin.castSucc u ∈ tetFinset (chordBisectMapTet (chordBisectSubst b₀) t) := by
                  rw [hMapTetFinset]; exact (hCastMemSubst b₀ u (tetFinset t)).mpr ⟨hu_ne_b, hu_t⟩
                have hu_substA : chordBisectSubst a₀ u = Fin.castSucc u := by simp [chordBisectSubst, hu_ne_a]
                have hu_substB : chordBisectSubst b₀ u = Fin.castSucc u := by simp [chordBisectSubst, hu_ne_b]
                simp only [hf_sub, decide_true, ↓reduceIte, List.filter_cons, List.filter_nil,
                  hInA, hInB, List.map_cons, List.map_nil]
                rw [hMapTetFinset, hMapTetFinset]
                have hDA : (tetFinset t).image (chordBisectSubst a₀) \ {Fin.castSucc u} =
                    (tetFinset t \ {u}).image (chordBisectSubst a₀) := by
                  rw [← hu_substA, ← Finset.image_singleton, Finset.image_sdiff _ _ (hSubstInj a₀)]
                have hDB : (tetFinset t).image (chordBisectSubst b₀) \ {Fin.castSucc u} =
                    (tetFinset t \ {u}).image (chordBisectSubst b₀) := by
                  rw [← hu_substB, ← Finset.image_singleton, Finset.image_sdiff _ _ (hSubstInj b₀)]
                rw [hDA, hDB]
              · have hf_not : ¬ (f_abu ⊆ tetFinset t) := fun h => hu_t (h (by simp [f_abu]))
                have hNotA : Fin.castSucc u ∉ tetFinset (chordBisectMapTet (chordBisectSubst a₀) t) := by
                  rw [hMapTetFinset, hCastMemSubst]; exact fun h => hu_t h.2
                have hNotB : Fin.castSucc u ∉ tetFinset (chordBisectMapTet (chordBisectSubst b₀) t) := by
                  rw [hMapTetFinset, hCastMemSubst]; exact fun h => hu_t h.2
                simp [hf_not, hu_t, hNotA, hNotB]
            · have hf_not : ¬ (f_abu ⊆ tetFinset t) := fun h => h_ab (fun x hx => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> exact h (by simp [f_abu]))
              simp only [chordBisectTet, h_ab, hf_not, decide_false, Bool.false_eq_true, ↓reduceIte,
                List.filter_cons, List.filter_nil]
              have hIff : Fin.castSucc u ∈ tetFinset (chordBisectMapTet Fin.castSucc t) ↔ u ∈ tetFinset t := by
                rw [hMapTetFinset]; simp [Fin.castSucc_inj]
              by_cases hu_t : u ∈ tetFinset t
              · simp only [hIff.mpr hu_t, hu_t, decide_true, ↓reduceIte, List.map_singleton]
                rw [hMapTetFinset, ← Finset.image_singleton, Finset.image_sdiff _ _ (Fin.castSucc_injective K.n)]
              · simp [show Fin.castSucc u ∉ tetFinset (chordBisectMapTet Fin.castSucc t)
                  from fun h => hu_t (hIff.mp h), hu_t]
          have hLkTrisFlat : lkTris' = K.tets.flatMap (fun t =>
              if decide (f_abu ⊆ tetFinset t) = true then
                [(tetFinset t \ {u}).image (chordBisectSubst a₀),
                 (tetFinset t \ {u}).image (chordBisectSubst b₀)]
              else if decide (u ∈ tetFinset t) = true then
                [(tetFinset t \ {u}).image Fin.castSucc]
              else []) := by
            dsimp only [lkTris', zhChordBisectMan]
            rw [List.filter_flatMap, List.map_flatMap]
            exact List.flatMap_congr hPerTetV4
          have hLenTrisV4 : lkTris'.length = lkTris₀.length + L.length := by
            rw [hLkTrisFlat, List.length_flatMap]
            dsimp only [lkTris₀, L]; rw [List.length_map]
            have hGenSum : ∀ ts : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n),
                (ts.map (fun t =>
                  (if decide (f_abu ⊆ tetFinset t) = true then
                    [(tetFinset t \ {u}).image (chordBisectSubst a₀),
                     (tetFinset t \ {u}).image (chordBisectSubst b₀)]
                  else if decide (u ∈ tetFinset t) = true then
                    [(tetFinset t \ {u}).image Fin.castSucc]
                  else []).length)).sum =
                (ts.filter (fun t => decide (u ∈ tetFinset t))).length +
                (ts.filter (fun t => decide (f_abu ⊆ tetFinset t))).length := by
              intro ts; induction ts with
              | nil => simp
              | cons hd tl ih =>
                simp only [List.map_cons, List.sum_cons, List.filter_cons]
                by_cases hf : f_abu ⊆ tetFinset hd
                · have hu_hd : u ∈ tetFinset hd := hf (by simp [f_abu])
                  simp only [hf, hu_hd, decide_true, ↓reduceIte, List.length_cons, List.length_nil, ih]; omega
                · by_cases hu_hd : u ∈ tetFinset hd
                  · simp only [hf, hu_hd, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
                      List.length_cons, List.length_nil, ih]; omega
                  · simp only [hf, hu_hd, decide_false, Bool.false_eq_true, ↓reduceIte,
                      List.length_nil, zero_add, ih]
            exact hGenSum K.tets
          have ⟨_, t_p, ht_p, hf_abu_tp⟩ := hSimpABU
          have hAB_lkEdges₀ : ({a₀, b₀} : Finset (Fin K.n)) ∈ lkEdgesSet₀ := by
            simp only [lkEdgesSet₀, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨Finset.card_pair hab, tetFinset t_p \ {u},
              List.mem_map_of_mem (List.mem_filter.mpr ⟨ht_p, decide_eq_true (hf_abu_tp (by simp [f_abu]))⟩), ?_⟩
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_sdiff.mpr ⟨hf_abu_tp (by simp [f_abu]), by simp [hu_ne_a.symm]⟩
            · exact Finset.mem_sdiff.mpr ⟨hf_abu_tp (by simp [f_abu]), by simp [hu_ne_b.symm]⟩
          have hVertsV4 : lkVerts' = lkVerts₀.image Fin.castSucc ∪ {Fin.last K.n} := by
            ext k; refine Fin.lastCases ?_ ?_ k
            · simp only [lkVerts', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_singleton, or_true, iff_true]
              refine ⟨(tetFinset t_p \ {u}).image (chordBisectSubst a₀), ?_,
                (hLastMemSubst a₀ (tetFinset t_p \ {u})).mpr
                  (Finset.mem_sdiff.mpr ⟨hf_abu_tp (by simp [f_abu]), by simp [hu_ne_a.symm]⟩)⟩
              rw [hLkTrisFlat]; exact List.mem_flatMap.mpr ⟨t_p, ht_p, by simp [hf_abu_tp]⟩
            · intro x
              simp only [lkVerts', lkVerts₀, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_union, Finset.mem_image, Fin.castSucc_inj, exists_eq_right,
                Finset.mem_singleton, Fin.castSucc_ne_last, (Fin.castSucc_ne_last x).symm, or_false]
              constructor
              · rintro ⟨f', hf', hx_f'⟩
                rw [hLkTrisFlat, List.mem_flatMap] at hf'
                rcases hf' with ⟨t, ht, hf'_in⟩
                by_cases hf_t : f_abu ⊆ tetFinset t
                · simp only [hf_t, decide_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hf'_in
                  have hu_t : u ∈ tetFinset t := hf_t (by simp [f_abu])
                  rcases hf'_in with rfl | rfl
                  · exact ⟨tetFinset t \ {u},
                      List.mem_map_of_mem (List.mem_filter.mpr ⟨ht, decide_eq_true hu_t⟩),
                      ((hCastMemSubst a₀ x (tetFinset t \ {u})).mp hx_f').2⟩
                  · exact ⟨tetFinset t \ {u},
                      List.mem_map_of_mem (List.mem_filter.mpr ⟨ht, decide_eq_true hu_t⟩),
                      ((hCastMemSubst b₀ x (tetFinset t \ {u})).mp hx_f').2⟩
                · simp only [hf_t, decide_false, Bool.false_eq_true, ↓reduceIte] at hf'_in
                  by_cases hu_t : u ∈ tetFinset t
                  · simp only [hu_t, decide_true, ↓reduceIte, List.mem_singleton] at hf'_in
                    rw [hf'_in] at hx_f'
                    rcases Finset.mem_image.mp hx_f' with ⟨w, hw, hwEq⟩
                    exact ⟨tetFinset t \ {u},
                      List.mem_map_of_mem (List.mem_filter.mpr ⟨ht, decide_eq_true hu_t⟩),
                      Fin.castSucc_inj.mp hwEq ▸ hw⟩
                  · simp [hu_t] at hf'_in
              · rintro ⟨f, hf, hx_f⟩
                rcases List.mem_map.mp hf with ⟨t, ht_filt, rfl⟩
                rw [List.mem_filter] at ht_filt
                have hu_t : u ∈ tetFinset t := of_decide_eq_true ht_filt.2
                by_cases hf_t : f_abu ⊆ tetFinset t
                · by_cases hxa : x = a₀
                  · subst hxa
                    refine ⟨(tetFinset t \ {u}).image (chordBisectSubst b₀), ?_,
                      (hCastMemSubst b₀ x (tetFinset t \ {u})).mpr ⟨hab, hx_f⟩⟩
                    rw [hLkTrisFlat]; exact List.mem_flatMap.mpr ⟨t, ht_filt.1, by simp [hf_t]⟩
                  · refine ⟨(tetFinset t \ {u}).image (chordBisectSubst a₀), ?_,
                      (hCastMemSubst a₀ x (tetFinset t \ {u})).mpr ⟨hxa, hx_f⟩⟩
                    rw [hLkTrisFlat]; exact List.mem_flatMap.mpr ⟨t, ht_filt.1, by simp [hf_t]⟩
                · refine ⟨(tetFinset t \ {u}).image Fin.castSucc, ?_, Finset.mem_image_of_mem _ hx_f⟩
                  rw [hLkTrisFlat]; exact List.mem_flatMap.mpr ⟨t, ht_filt.1, by simp [hf_t, hu_t]⟩
          have hCardVertsV4 : lkVerts'.card = lkVerts₀.card + 1 := by
            have hDisj : Disjoint (lkVerts₀.image Fin.castSucc) {Fin.last K.n} := by
              rw [Finset.disjoint_singleton_right]; intro hMem
              rcases Finset.mem_image.mp hMem with ⟨x, _, hxEq⟩; exact Fin.castSucc_ne_last x hxEq
            rw [hVertsV4, Finset.card_union_of_disjoint hDisj,
              Finset.card_image_of_injective _ (Fin.castSucc_injective K.n), Finset.card_singleton]
          have hEdgesNoLast : lkEdgesSet'.filter (fun q => Fin.last K.n ∉ q) =
              (lkEdgesSet₀.erase {a₀, b₀}).image (Finset.image Fin.castSucc) := by
            ext q
            simp only [Finset.mem_filter, lkEdgesSet', Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨hq_card, f', hf', hq_sub⟩, hNoL⟩
              let s : Finset (Fin K.n) := Finset.univ.filter (fun x => Fin.castSucc x ∈ q)
              have hq_eq : q = s.image Fin.castSucc := by
                ext k; refine Fin.lastCases ?_ ?_ k
                · simp [hNoL, Fin.castSucc_ne_last]
                · intro x; simp [s, Fin.castSucc_inj]
              have hs_card : s.card = 2 := by
                have hc := congrArg Finset.card hq_eq
                rw [hq_card, Finset.card_image_of_injective _ (Fin.castSucc_injective K.n)] at hc
                exact hc.symm
              rw [hLkTrisFlat, List.mem_flatMap] at hf'
              rcases hf' with ⟨t, ht, hf'_in⟩
              have hs_ne_ab : s ≠ {a₀, b₀} := by
                intro hEqS
                by_cases hf_t : f_abu ⊆ tetFinset t
                · simp only [hf_t, decide_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hf'_in
                  rcases hf'_in with rfl | rfl
                  · exact hCastNotMemSubst a₀ (tetFinset t \ {u})
                      (hq_sub (hq_eq ▸ hEqS ▸ Finset.mem_image_of_mem _ (by simp)))
                  · exact hCastNotMemSubst b₀ (tetFinset t \ {u})
                      (hq_sub (hq_eq ▸ hEqS ▸ Finset.mem_image_of_mem _ (by simp)))
                · simp only [hf_t, decide_false, Bool.false_eq_true, ↓reduceIte] at hf'_in
                  by_cases hu_t : u ∈ tetFinset t
                  · simp only [hu_t, decide_true, ↓reduceIte, List.mem_singleton] at hf'_in
                    rw [hf'_in, hq_eq, hEqS, Finset.image_subset_image_iff (Fin.castSucc_injective K.n)] at hq_sub
                    apply hf_t; intro x hx; simp only [f_abu, Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl | rfl
                    · exact (Finset.mem_sdiff.mp (hq_sub (by simp))).1
                    · exact (Finset.mem_sdiff.mp (hq_sub (by simp))).1
                    · exact hu_t
                  · simp [hu_t] at hf'_in
              have hs_lk₀ : s ∈ lkEdgesSet₀ := by
                simp only [lkEdgesSet₀, Finset.mem_filter, Finset.mem_univ, true_and]
                by_cases hf_t : f_abu ⊆ tetFinset t
                · simp only [hf_t, decide_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hf'_in
                  have hu_t : u ∈ tetFinset t := hf_t (by simp [f_abu])
                  refine ⟨hs_card, tetFinset t \ {u},
                    List.mem_map_of_mem (List.mem_filter.mpr ⟨ht, decide_eq_true hu_t⟩), fun x hx => ?_⟩
                  have hx' : Fin.castSucc x ∈ f' := hq_sub (Finset.mem_filter.mp hx).2
                  rcases hf'_in with rfl | rfl
                  · exact ((hCastMemSubst a₀ x (tetFinset t \ {u})).mp hx').2
                  · exact ((hCastMemSubst b₀ x (tetFinset t \ {u})).mp hx').2
                · simp only [hf_t, decide_false, Bool.false_eq_true, ↓reduceIte] at hf'_in
                  by_cases hu_t : u ∈ tetFinset t
                  · simp only [hu_t, decide_true, ↓reduceIte, List.mem_singleton] at hf'_in
                    rw [hf'_in, hq_eq, Finset.image_subset_image_iff (Fin.castSucc_injective K.n)] at hq_sub
                    exact ⟨hs_card, tetFinset t \ {u},
                      List.mem_map_of_mem (List.mem_filter.mpr ⟨ht, decide_eq_true hu_t⟩), hq_sub⟩
                  · simp [hu_t] at hf'_in
              exact Finset.mem_image.mpr ⟨s, Finset.mem_erase.mpr ⟨hs_ne_ab, hs_lk₀⟩, hq_eq.symm⟩
            · intro hq_img
              rcases Finset.mem_image.mp hq_img with ⟨s, hs_er, rfl⟩
              rcases Finset.mem_erase.mp hs_er with ⟨hs_ne_ab, hs_lk₀⟩
              rcases (Finset.mem_filter.mp hs_lk₀).2 with ⟨hs_card, f, hf_mem, hs_sub⟩
              have hNoL : Fin.last K.n ∉ s.image Fin.castSucc := by
                intro hMem; rcases Finset.mem_image.mp hMem with ⟨x, _, hxEq⟩; exact Fin.castSucc_ne_last x hxEq
              refine ⟨⟨?_, ?_⟩, hNoL⟩
              · rw [Finset.card_image_of_injective _ (Fin.castSucc_injective K.n), hs_card]
              · rcases List.mem_map.mp hf_mem with ⟨t, ht_filt, rfl⟩
                rw [List.mem_filter] at ht_filt
                have hu_t : u ∈ tetFinset t := of_decide_eq_true ht_filt.2
                by_cases hf_t : f_abu ⊆ tetFinset t
                · have hNotSubAB : ¬ (({a₀, b₀} : Finset (Fin K.n)) ⊆ s) := fun hSubAB =>
                    hs_ne_ab (Finset.eq_of_subset_of_card_le hSubAB (by rw [hs_card, Finset.card_pair hab])).symm
                  by_cases ha_s : a₀ ∈ s
                  · have hb_not_s : b₀ ∉ s := fun hb_s => hNotSubAB (by
                      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                      rcases hx with rfl | rfl <;> assumption)
                    refine ⟨(tetFinset t \ {u}).image (chordBisectSubst b₀), ?_, ?_⟩
                    · rw [hLkTrisFlat]; exact List.mem_flatMap.mpr ⟨t, ht_filt.1, by simp [hf_t]⟩
                    · rw [← hImageSubstOfNotMem b₀ s hb_not_s]; exact Finset.image_subset_image hs_sub
                  · refine ⟨(tetFinset t \ {u}).image (chordBisectSubst a₀), ?_, ?_⟩
                    · rw [hLkTrisFlat]; exact List.mem_flatMap.mpr ⟨t, ht_filt.1, by simp [hf_t]⟩
                    · rw [← hImageSubstOfNotMem a₀ s ha_s]; exact Finset.image_subset_image hs_sub
                · refine ⟨(tetFinset t \ {u}).image Fin.castSucc, ?_, Finset.image_subset_image hs_sub⟩
                  rw [hLkTrisFlat]; exact List.mem_flatMap.mpr ⟨t, ht_filt.1, by simp [hf_t, hu_t]⟩
          have hCardNoLast : (lkEdgesSet'.filter (fun q => Fin.last K.n ∉ q)).card + 1 = lkEdgesSet₀.card := by
            rw [hEdgesNoLast,
              Finset.card_image_of_injective _ (Finset.image_injective (Fin.castSucc_injective K.n)),
              Finset.card_erase_of_mem hAB_lkEdges₀]
            have hPos : 0 < lkEdgesSet₀.card := Finset.card_pos.mpr ⟨{a₀, b₀}, hAB_lkEdges₀⟩
            omega
          have hTetFourth : ∀ t ∈ L, ∃ z : Fin K.n,
              z ∉ f_abu ∧ tetFinset t = insert z f_abu ∧
              (tetFinset t \ {u}).image (chordBisectSubst a₀) =
                {Fin.last K.n, Fin.castSucc b₀, Fin.castSucc z} ∧
              (tetFinset t \ {u}).image (chordBisectSubst b₀) =
                {Fin.castSucc a₀, Fin.last K.n, Fin.castSucc z} := by
            intro t htL
            dsimp only [L] at htL; rw [List.mem_filter] at htL
            have hf_sub : f_abu ⊆ tetFinset t := of_decide_eq_true htL.2
            have hCardDiff : (tetFinset t \ f_abu).card = 1 := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hf_sub, hTetCard4 t htL.1, hf_abu_card]
            obtain ⟨z, hzEq⟩ := Finset.card_eq_one.mp hCardDiff
            have hzMem : z ∈ tetFinset t \ f_abu := hzEq ▸ Finset.mem_singleton_self z
            have hz_t : z ∈ tetFinset t := (Finset.mem_sdiff.mp hzMem).1
            have hz_not : z ∉ f_abu := (Finset.mem_sdiff.mp hzMem).2
            have hza : z ≠ a₀ := fun h => hz_not (h ▸ by simp [f_abu])
            have hzb : z ≠ b₀ := fun h => hz_not (h ▸ by simp [f_abu])
            have hzu : z ≠ u := fun h => hz_not (h ▸ by simp [f_abu])
            have hTetEq : tetFinset t = insert z f_abu := by
              ext x; constructor
              · intro hxt
                by_cases hxf : x ∈ f_abu
                · exact Finset.mem_insert_of_mem hxf
                · have hxz : x ∈ ({z} : Finset (Fin K.n)) := hzEq ▸ Finset.mem_sdiff.mpr ⟨hxt, hxf⟩
                  exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hxz))
              · intro hxi; rcases Finset.mem_insert.mp hxi with rfl | hxf
                · exact hz_t
                · exact hf_sub hxf
            have hDiffU : tetFinset t \ {u} = {a₀, b₀, z} := by
              rw [hTetEq]; ext x
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, f_abu]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hxu⟩
                · exact Or.inr (Or.inr rfl)
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact False.elim (hxu rfl)
              · rintro (rfl | rfl | rfl)
                · exact ⟨Or.inr (Or.inl rfl), hu_ne_a.symm⟩
                · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hu_ne_b.symm⟩
                · exact ⟨Or.inl rfl, hzu⟩
            refine ⟨z, hz_not, hTetEq, ?_, ?_⟩
            · rw [hDiffU]; ext k; refine Fin.lastCases ?_ ?_ k
              · simp [hLastMemSubst, chordBisectSubst, (Fin.castSucc_ne_last _).symm]
              · intro x
                simp only [hCastMemSubst, Finset.mem_insert, Finset.mem_singleton,
                  Fin.castSucc_inj, Fin.castSucc_ne_last, false_or]
                constructor
                · rintro ⟨hxa, rfl | rfl | rfl⟩
                  · exact False.elim (hxa rfl)
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                · rintro (rfl | rfl)
                  · exact ⟨hab.symm, Or.inr (Or.inl rfl)⟩
                  · exact ⟨hza, Or.inr (Or.inr rfl)⟩
            · rw [hDiffU]; ext k; refine Fin.lastCases ?_ ?_ k
              · simp [hLastMemSubst, chordBisectSubst, (Fin.castSucc_ne_last _).symm]
              · intro x
                simp only [hCastMemSubst, Finset.mem_insert, Finset.mem_singleton,
                  Fin.castSucc_inj, Fin.castSucc_ne_last, false_or]
                constructor
                · rintro ⟨hxb, rfl | rfl | rfl⟩
                  · exact Or.inl rfl
                  · exact False.elim (hxb rfl)
                  · exact Or.inr rfl
                · rintro (rfl | rfl)
                  · exact ⟨hab, Or.inl rfl⟩
                  · exact ⟨hzb, Or.inr (Or.inr rfl)⟩
          have hTrisWithLast : ∀ f' ∈ lkTris', Fin.last K.n ∈ f' →
              ∃ t ∈ L, f' = (tetFinset t \ {u}).image (chordBisectSubst a₀) ∨
                       f' = (tetFinset t \ {u}).image (chordBisectSubst b₀) := by
            intro f' hf' hLf'
            rw [hLkTrisFlat, List.mem_flatMap] at hf'
            rcases hf' with ⟨t, ht, hf'_in⟩
            by_cases hf_t : f_abu ⊆ tetFinset t
            · simp only [hf_t, decide_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hf'_in
              exact ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hf_t⟩, hf'_in⟩
            · simp only [hf_t, decide_false, Bool.false_eq_true, ↓reduceIte] at hf'_in
              by_cases hu_t : u ∈ tetFinset t
              · simp only [hu_t, decide_true, ↓reduceIte, List.mem_singleton] at hf'_in
                rw [hf'_in] at hLf'; rcases Finset.mem_image.mp hLf' with ⟨x, _, hxEq⟩
                exact False.elim (Fin.castSucc_ne_last x hxEq)
              · simp [hu_t] at hf'_in
          have hCardHasLast : (lkEdgesSet'.filter (fun q => Fin.last K.n ∈ q)).card = 2 + L.length := by
            let mkLastEdge : Fin K.n → Finset (Fin (K.n + 1)) := fun x => {Fin.last K.n, Fin.castSucc x}
            have hMkInj : Function.Injective mkLastEdge :=
              (hPairInj (Fin.last K.n)).comp (Fin.castSucc_injective K.n)
            rcases hFaceCntK f_abu hf_abu_card hSimpABU with hLen1 | hLen2
            · change L.length = 1 at hLen1
              obtain ⟨t₁, hL_eq⟩ := List.length_eq_one_iff.mp hLen1
              have ht₁_L : t₁ ∈ L := hL_eq ▸ List.mem_singleton_self t₁
              obtain ⟨z₁, hz₁_not, _, hTriA₁, hTriB₁⟩ := hTetFourth t₁ ht₁_L
              have hz₁a : z₁ ≠ a₀ := fun h => hz₁_not (h ▸ by simp [f_abu])
              have hz₁b : z₁ ≠ b₀ := fun h => hz₁_not (h ▸ by simp [f_abu])
              have hEqSet : lkEdgesSet'.filter (fun q => Fin.last K.n ∈ q) =
                  ({a₀, b₀, z₁} : Finset (Fin K.n)).image mkLastEdge := by
                ext q; simp only [Finset.mem_filter, lkEdgesSet', Finset.mem_univ, true_and]
                constructor
                · rintro ⟨⟨hq_card, f', hf', hq_sub⟩, hLq⟩
                  obtain ⟨t, htL, hf'_ab⟩ := hTrisWithLast f' hf' (hq_sub hLq)
                  rw [hL_eq, List.mem_singleton] at htL; subst htL
                  obtain ⟨x₁, x₂, hx₁₂, rfl⟩ := Finset.card_eq_two.mp hq_card
                  have hExtract : ∀ y : Fin (K.n + 1), y ≠ Fin.last K.n → y ∈ f' →
                      ∃ x ∈ ({a₀, b₀, z₁} : Finset (Fin K.n)), y = Fin.castSucc x := by
                    intro y hy_ne hy_f'
                    rcases hf'_ab with rfl | rfl
                    · rw [hTriA₁] at hy_f'
                      simp only [Finset.mem_insert, Finset.mem_singleton, hy_ne, false_or] at hy_f'
                      rcases hy_f' with rfl | rfl
                      · exact ⟨b₀, by simp, rfl⟩
                      · exact ⟨z₁, by simp, rfl⟩
                    · rw [hTriB₁] at hy_f'
                      simp only [Finset.mem_insert, Finset.mem_singleton, hy_ne, false_or] at hy_f'
                      rcases hy_f' with rfl | rfl
                      · exact ⟨a₀, by simp, rfl⟩
                      · exact ⟨z₁, by simp, rfl⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hLq
                  rcases hLq with hLx | hLx
                  · rw [← hLx] at hx₁₂ hq_sub ⊢
                    obtain ⟨x, hx_mem, rfl⟩ := hExtract x₂ hx₁₂.symm
                      (hq_sub (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self x₂))))
                    exact Finset.mem_image_of_mem mkLastEdge hx_mem
                  · rw [← hLx, Finset.pair_comm x₁ (Fin.last K.n)]
                    obtain ⟨x, hx_mem, rfl⟩ := hExtract x₁ (fun h => hx₁₂ (h.trans hLx))
                      (hq_sub (Finset.mem_insert_self x₁ _))
                    exact Finset.mem_image_of_mem mkLastEdge hx_mem
                · intro hq_img
                  rcases Finset.mem_image.mp hq_img with ⟨x, hx_mem, rfl⟩
                  refine ⟨⟨Finset.card_pair (Fin.castSucc_ne_last x).symm, ?_⟩, by simp [mkLastEdge]⟩
                  have ht₁_mem : t₁ ∈ K.tets ∧ f_abu ⊆ tetFinset t₁ := by
                    dsimp only [L] at ht₁_L; rw [List.mem_filter] at ht₁_L
                    exact ⟨ht₁_L.1, of_decide_eq_true ht₁_L.2⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem
                  rcases hx_mem with rfl | rfl | rfl
                  · refine ⟨(tetFinset t₁ \ {u}).image (chordBisectSubst b₀), ?_, ?_⟩
                    · rw [hLkTrisFlat]; exact List.mem_flatMap.mpr ⟨t₁, ht₁_mem.1, by simp [ht₁_mem.2]⟩
                    · rw [hTriB₁]; intro k hk
                      simp only [mkLastEdge, Finset.mem_insert, Finset.mem_singleton] at hk ⊢; tauto
                  · refine ⟨(tetFinset t₁ \ {u}).image (chordBisectSubst a₀), ?_, ?_⟩
                    · rw [hLkTrisFlat]; exact List.mem_flatMap.mpr ⟨t₁, ht₁_mem.1, by simp [ht₁_mem.2]⟩
                    · rw [hTriA₁]; intro k hk
                      simp only [mkLastEdge, Finset.mem_insert, Finset.mem_singleton] at hk ⊢; tauto
                  · refine ⟨(tetFinset t₁ \ {u}).image (chordBisectSubst a₀), ?_, ?_⟩
                    · rw [hLkTrisFlat]; exact List.mem_flatMap.mpr ⟨t₁, ht₁_mem.1, by simp [ht₁_mem.2]⟩
                    · rw [hTriA₁]; intro k hk
                      simp only [mkLastEdge, Finset.mem_insert, Finset.mem_singleton] at hk ⊢; tauto
              rw [hEqSet, hLen1, Finset.card_image_of_injective _ hMkInj,
                Finset.card_insert_of_notMem (by simp [hab, hz₁a.symm]),
                Finset.card_insert_of_notMem (by simp [hz₁b.symm]),
                Finset.card_singleton]
            · change L.length = 2 at hLen2
              obtain ⟨t₁, t₂, hL_eq⟩ := List.length_eq_two.mp hLen2
              have hNdL : L.Nodup := hNodupTets.filter _
              rw [hL_eq, List.nodup_cons, List.mem_singleton] at hNdL
              have ht₁_ne_t₂ : t₁ ≠ t₂ := hNdL.1
              have ht₁_L : t₁ ∈ L := hL_eq ▸ List.mem_cons_self
              have ht₂_L : t₂ ∈ L := hL_eq ▸ List.mem_cons_of_mem t₁ (List.mem_singleton_self t₂)
              obtain ⟨z₁, hz₁_not, hTet₁, hTriA₁, hTriB₁⟩ := hTetFourth t₁ ht₁_L
              obtain ⟨z₂, hz₂_not, hTet₂, hTriA₂, hTriB₂⟩ := hTetFourth t₂ ht₂_L
              have hz₁₂ : z₁ ≠ z₂ := by
                intro hEqZ
                have hEqTet : tetFinset t₁ = tetFinset t₂ := by rw [hTet₁, hTet₂, hEqZ]
                dsimp only [L] at ht₁_L ht₂_L; rw [List.mem_filter] at ht₁_L ht₂_L
                exact ht₁_ne_t₂ ((List.nodup_map_iff_inj_on hNodupTets).mp hNodupMap t₁ ht₁_L.1 t₂ ht₂_L.1 hEqTet)
              have hz₁a : z₁ ≠ a₀ := fun h => hz₁_not (h ▸ by simp [f_abu])
              have hz₁b : z₁ ≠ b₀ := fun h => hz₁_not (h ▸ by simp [f_abu])
              have hz₂a : z₂ ≠ a₀ := fun h => hz₂_not (h ▸ by simp [f_abu])
              have hz₂b : z₂ ≠ b₀ := fun h => hz₂_not (h ▸ by simp [f_abu])
              have hEqSet : lkEdgesSet'.filter (fun q => Fin.last K.n ∈ q) =
                  ({a₀, b₀, z₁, z₂} : Finset (Fin K.n)).image mkLastEdge := by
                ext q; simp only [Finset.mem_filter, lkEdgesSet', Finset.mem_univ, true_and]
                constructor
                · rintro ⟨⟨hq_card, f', hf', hq_sub⟩, hLq⟩
                  obtain ⟨t, htL, hf'_ab⟩ := hTrisWithLast f' hf' (hq_sub hLq)
                  rw [hL_eq, List.mem_cons, List.mem_singleton] at htL
                  obtain ⟨x₁, x₂, hx₁₂, rfl⟩ := Finset.card_eq_two.mp hq_card
                  have hExtract : ∀ y : Fin (K.n + 1), y ≠ Fin.last K.n → y ∈ f' →
                      ∃ x ∈ ({a₀, b₀, z₁, z₂} : Finset (Fin K.n)), y = Fin.castSucc x := by
                    intro y hy_ne hy_f'
                    rcases htL with rfl | rfl <;> rcases hf'_ab with rfl | rfl
                    · rw [hTriA₁] at hy_f'
                      simp only [Finset.mem_insert, Finset.mem_singleton, hy_ne, false_or] at hy_f'
                      rcases hy_f' with rfl | rfl
                      · exact ⟨b₀, by simp, rfl⟩
                      · exact ⟨z₁, by simp, rfl⟩
                    · rw [hTriB₁] at hy_f'
                      simp only [Finset.mem_insert, Finset.mem_singleton, hy_ne, false_or] at hy_f'
                      rcases hy_f' with rfl | rfl
                      · exact ⟨a₀, by simp, rfl⟩
                      · exact ⟨z₁, by simp, rfl⟩
                    · rw [hTriA₂] at hy_f'
                      simp only [Finset.mem_insert, Finset.mem_singleton, hy_ne, false_or] at hy_f'
                      rcases hy_f' with rfl | rfl
                      · exact ⟨b₀, by simp, rfl⟩
                      · exact ⟨z₂, by simp, rfl⟩
                    · rw [hTriB₂] at hy_f'
                      simp only [Finset.mem_insert, Finset.mem_singleton, hy_ne, false_or] at hy_f'
                      rcases hy_f' with rfl | rfl
                      · exact ⟨a₀, by simp, rfl⟩
                      · exact ⟨z₂, by simp, rfl⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hLq
                  rcases hLq with hLx | hLx
                  · rw [← hLx] at hx₁₂ hq_sub ⊢
                    obtain ⟨x, hx_mem, rfl⟩ := hExtract x₂ hx₁₂.symm
                      (hq_sub (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self x₂))))
                    exact Finset.mem_image_of_mem mkLastEdge hx_mem
                  · rw [← hLx, Finset.pair_comm x₁ (Fin.last K.n)]
                    obtain ⟨x, hx_mem, rfl⟩ := hExtract x₁ (fun h => hx₁₂ (h.trans hLx))
                      (hq_sub (Finset.mem_insert_self x₁ _))
                    exact Finset.mem_image_of_mem mkLastEdge hx_mem
                · intro hq_img
                  rcases Finset.mem_image.mp hq_img with ⟨x, hx_mem, rfl⟩
                  refine ⟨⟨Finset.card_pair (Fin.castSucc_ne_last x).symm, ?_⟩, by simp [mkLastEdge]⟩
                  have ht₁_mem : t₁ ∈ K.tets ∧ f_abu ⊆ tetFinset t₁ := by
                    dsimp only [L] at ht₁_L; rw [List.mem_filter] at ht₁_L
                    exact ⟨ht₁_L.1, of_decide_eq_true ht₁_L.2⟩
                  have ht₂_mem : t₂ ∈ K.tets ∧ f_abu ⊆ tetFinset t₂ := by
                    dsimp only [L] at ht₂_L; rw [List.mem_filter] at ht₂_L
                    exact ⟨ht₂_L.1, of_decide_eq_true ht₂_L.2⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem
                  rcases hx_mem with rfl | rfl | rfl | rfl
                  · refine ⟨(tetFinset t₁ \ {u}).image (chordBisectSubst b₀), ?_, ?_⟩
                    · rw [hLkTrisFlat]; exact List.mem_flatMap.mpr ⟨t₁, ht₁_mem.1, by simp [ht₁_mem.2]⟩
                    · rw [hTriB₁]; intro k hk
                      simp only [mkLastEdge, Finset.mem_insert, Finset.mem_singleton] at hk ⊢; tauto
                  · refine ⟨(tetFinset t₁ \ {u}).image (chordBisectSubst a₀), ?_, ?_⟩
                    · rw [hLkTrisFlat]; exact List.mem_flatMap.mpr ⟨t₁, ht₁_mem.1, by simp [ht₁_mem.2]⟩
                    · rw [hTriA₁]; intro k hk
                      simp only [mkLastEdge, Finset.mem_insert, Finset.mem_singleton] at hk ⊢; tauto
                  · refine ⟨(tetFinset t₁ \ {u}).image (chordBisectSubst a₀), ?_, ?_⟩
                    · rw [hLkTrisFlat]; exact List.mem_flatMap.mpr ⟨t₁, ht₁_mem.1, by simp [ht₁_mem.2]⟩
                    · rw [hTriA₁]; intro k hk
                      simp only [mkLastEdge, Finset.mem_insert, Finset.mem_singleton] at hk ⊢; tauto
                  · refine ⟨(tetFinset t₂ \ {u}).image (chordBisectSubst a₀), ?_, ?_⟩
                    · rw [hLkTrisFlat]; exact List.mem_flatMap.mpr ⟨t₂, ht₂_mem.1, by simp [ht₂_mem.2]⟩
                    · rw [hTriA₂]; intro k hk
                      simp only [mkLastEdge, Finset.mem_insert, Finset.mem_singleton] at hk ⊢; tauto
              rw [hEqSet, hLen2, Finset.card_image_of_injective _ hMkInj,
                Finset.card_insert_of_notMem (by simp [hab, hz₁a.symm, hz₂a.symm]),
                Finset.card_insert_of_notMem (by simp [hz₁b.symm, hz₂b.symm]),
                Finset.card_insert_of_notMem (by simp [hz₁₂]),
                Finset.card_singleton]
          have hCardEdgesV4 : lkEdgesSet'.card = lkEdgesSet₀.card + 1 + L.length := by
            have hSplit := Finset.card_filter_add_card_filter_not (s := lkEdgesSet') (fun q => Fin.last K.n ∈ q)
            rw [hCardHasLast] at hSplit
            omega
          have hK_vlk := hVertLkK u
          refine ⟨?_, ?_, ?_⟩
          · refine ⟨⟨Fin.last K.n, hVertsV4 ▸ by simp⟩, ?_⟩
            have hLiftWalk : ∀ x y : Fin K.n,
                Relation.ReflTransGen (fun p q => ∃ f ∈ lkTris₀, p ∈ f ∧ q ∈ f) x y →
                Relation.ReflTransGen (fun p' q' => ∃ f' ∈ lkTris', p' ∈ f' ∧ q' ∈ f')
                  (Fin.castSucc x) (Fin.castSucc y) := by
              intro x y hW; induction hW with
              | refl => exact Relation.ReflTransGen.refl
              | tail _ hStep ih =>
                rcases hStep with ⟨f, hf, hp_f, hq_f⟩
                rcases List.mem_map.mp hf with ⟨t, ht_filt, rfl⟩
                rw [List.mem_filter] at ht_filt
                have hu_t : u ∈ tetFinset t := of_decide_eq_true ht_filt.2
                by_cases hf_t : f_abu ⊆ tetFinset t
                · have hStepToLast : ∀ w ∈ tetFinset t \ {u},
                      Relation.ReflTransGen (fun p' q' => ∃ f' ∈ lkTris', p' ∈ f' ∧ q' ∈ f')
                        (Fin.castSucc w) (Fin.last K.n) := by
                    intro w hw
                    by_cases hwa : w = a₀
                    · subst hwa
                      refine Relation.ReflTransGen.single
                        ⟨(tetFinset t \ {u}).image (chordBisectSubst b₀), ?_,
                          (hCastMemSubst b₀ w (tetFinset t \ {u})).mpr ⟨hab, hw⟩,
                          (hLastMemSubst b₀ (tetFinset t \ {u})).mpr
                            (Finset.mem_sdiff.mpr ⟨hf_t (by simp [f_abu]), by simp [hu_ne_b.symm]⟩)⟩
                      rw [hLkTrisFlat]; exact List.mem_flatMap.mpr ⟨t, ht_filt.1, by simp [hf_t]⟩
                    · refine Relation.ReflTransGen.single
                        ⟨(tetFinset t \ {u}).image (chordBisectSubst a₀), ?_,
                          (hCastMemSubst a₀ w (tetFinset t \ {u})).mpr ⟨hwa, hw⟩,
                          (hLastMemSubst a₀ (tetFinset t \ {u})).mpr
                            (Finset.mem_sdiff.mpr ⟨hf_t (by simp [f_abu]), by simp [hu_ne_a.symm]⟩)⟩
                      rw [hLkTrisFlat]; exact List.mem_flatMap.mpr ⟨t, ht_filt.1, by simp [hf_t]⟩
                  exact ih.trans ((hStepToLast _ hp_f).trans
                    (hSymmRTG (fun p' q' ⟨c, hc, hp, hq⟩ => ⟨c, hc, hq, hp⟩) _ _ (hStepToLast _ hq_f)))
                · refine ih.tail ⟨(tetFinset t \ {u}).image Fin.castSucc, ?_,
                    Finset.mem_image_of_mem _ hp_f, Finset.mem_image_of_mem _ hq_f⟩
                  rw [hLkTrisFlat]; exact List.mem_flatMap.mpr ⟨t, ht_filt.1, by simp [hf_t, hu_t]⟩
            have hb_lk₀ : b₀ ∈ lkVerts₀ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, tetFinset t_p \ {u},
                List.mem_map_of_mem (List.mem_filter.mpr ⟨ht_p, decide_eq_true (hf_abu_tp (by simp [f_abu]))⟩),
                Finset.mem_sdiff.mpr ⟨hf_abu_tp (by simp [f_abu]), by simp [hu_ne_b.symm]⟩⟩
            have hToB : ∀ k ∈ lkVerts',
                Relation.ReflTransGen (fun p' q' => ∃ f' ∈ lkTris', p' ∈ f' ∧ q' ∈ f')
                  k (Fin.castSucc b₀) := by
              intro k hk; rw [hVertsV4] at hk
              rcases Finset.mem_union.mp hk with hkCast | hkLast
              · rcases Finset.mem_image.mp hkCast with ⟨x, hx, rfl⟩
                exact hLiftWalk x b₀ (hK_vlk.1.2 x hx b₀ hb_lk₀)
              · rw [Finset.mem_singleton.mp hkLast]
                refine Relation.ReflTransGen.single
                  ⟨(tetFinset t_p \ {u}).image (chordBisectSubst a₀), ?_,
                    (hLastMemSubst a₀ (tetFinset t_p \ {u})).mpr
                      (Finset.mem_sdiff.mpr ⟨hf_abu_tp (by simp [f_abu]), by simp [hu_ne_a.symm]⟩),
                    (hCastMemSubst a₀ b₀ (tetFinset t_p \ {u})).mpr
                      ⟨hab.symm, Finset.mem_sdiff.mpr ⟨hf_abu_tp (by simp [f_abu]), by simp [hu_ne_b.symm]⟩⟩⟩
                rw [hLkTrisFlat]; exact List.mem_flatMap.mpr ⟨t_p, ht_p, by simp [hf_abu_tp]⟩
            intro x hx y hy
            exact (hToB x hx).trans (hSymmRTG (fun p q ⟨c, hc, hp, hq⟩ => ⟨c, hc, hq, hp⟩) _ _ (hToB y hy))
          · intro hBdry'
            have hChi0 : (lkVerts₀.card : ℤ) - (lkEdgesSet₀.card : ℤ) + (lkTris₀.length : ℤ) = 1 :=
              hK_vlk.2.1 (hBdryU.mp hBdry')
            rw [hCardVertsV4, hCardEdgesV4, hLenTrisV4]; omega
          · intro hNotBdry'
            have hChi0 : (lkVerts₀.card : ℤ) - (lkEdgesSet₀.card : ℤ) + (lkTris₀.length : ℤ) = 2 :=
              hK_vlk.2.2 (fun h => hNotBdry' (hBdryU.mpr h))
            rw [hCardVertsV4, hCardEdgesV4, hLenTrisV4]; omega
        · refine hVertLkTransport (Fin.castSucc u) u Fin.castSucc (Fin.castSucc_injective K.n) ?_ hBdryU
          dsimp only [zhChordBisectMan]
          rw [List.filter_flatMap, List.map_flatMap, List.map_map]
          refine hFlatMapFilterEq K.tets (fun t => decide (u ∈ tetFinset t))
            _ (fun t => (tetFinset t \ {u}).image Fin.castSucc) (fun t ht => ?_)
          by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t
          · have hu_notT : u ∉ tetFinset t := by
              intro hu_t; apply hSimpABU
              refine ⟨⟨a₀, by simp [f_abu]⟩, t, ht, fun x hx => ?_⟩
              simp only [f_abu, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact h_ab (by simp)
              · exact h_ab (by simp)
              · exact hu_t
            have hNotA : Fin.castSucc u ∉ tetFinset (chordBisectMapTet (chordBisectSubst a₀) t) := by
              rw [hMapTetFinset, hCastMemSubst]; exact fun h => hu_notT h.2
            have hNotB : Fin.castSucc u ∉ tetFinset (chordBisectMapTet (chordBisectSubst b₀) t) := by
              rw [hMapTetFinset, hCastMemSubst]; exact fun h => hu_notT h.2
            simp [chordBisectTet, h_ab, hu_notT, hNotA, hNotB]
          · simp only [chordBisectTet, h_ab, ↓reduceIte, List.filter_cons, List.filter_nil]
            have hIff : Fin.castSucc u ∈ tetFinset (chordBisectMapTet Fin.castSucc t) ↔ u ∈ tetFinset t := by
              rw [hMapTetFinset]; simp [Fin.castSucc_inj]
            by_cases hu_t : u ∈ tetFinset t
            · simp only [hIff.mpr hu_t, hu_t, decide_true, ↓reduceIte, List.map_singleton]
              rw [hMapTetFinset, ← Finset.image_singleton,
                Finset.image_sdiff _ _ (Fin.castSucc_injective K.n)]
            · simp [show Fin.castSucc u ∉ tetFinset (chordBisectMapTet Fin.castSucc t)
                from fun h => hu_t (hIff.mp h), hu_t]
  have hPillar4 : ∀ {N_base : ℕ} (O_B M_bdry : Set (Fin N_base → ℝ)) (m : ℕ)
      (K : ZHLoopMan3 N_base) (f : GridVert m → Fin K.n),
      IsValidZHGridDiskMap O_B M_bdry m K f →
      ((zhBadChordEdges K f = ∅) →
        ∀ t ∈ K.tets, ∀ a ∈ tetFinset t, ∀ b ∈ tetFinset t,
          (∃ u : GridVert m, f u = a) →
          (∃ v : GridVert m, f v = b) →
          IsGridEdge f a b) ∧
      (∀ (a₀ b₀ : Fin K.n),
        a₀ ≠ b₀ →
        ({a₀, b₀} : Finset (Fin K.n)) ∈ zhBadChordEdges K f →
        (∀ t' ∈ (zhChordBisectMan K a₀ b₀).tets,
          ¬ (({Fin.castSucc a₀, Fin.castSucc b₀} : Finset (Fin (K.n + 1))) ⊆ tetFinset t')) →
        (∀ w : Fin (zhChordBisectMan K a₀ b₀).n → ℝ,
          K.baseMap (chordBisectIncl K.n a₀ b₀ w) = (zhChordBisectMan K a₀ b₀).baseMap w) →
        (∀ s : Finset (Fin K.n),
          (chordBisectIncl K.n a₀ b₀) '' (simplexCarrier (K.n + 1) (s.image Fin.castSucc)) ⊆
            simplexCarrier K.n s) →
        (∀ (s : Finset (Fin K.n)) (c : Fin K.n),
          ({a₀, b₀} : Finset (Fin K.n)) ⊆ s →
          (chordBisectIncl K.n a₀ b₀) '' (simplexCarrier (K.n + 1) (s.image (chordBisectSubst c))) ⊆
            simplexCarrier K.n s) →
        (∀ f' : Finset (Fin (zhChordBisectMan K a₀ b₀).n),
          (zhChordBisectMan K a₀ b₀).isBdryFace f' →
          (∃ f₀ : Finset (Fin K.n), K.isBdryFace f₀ ∧
            ¬ (({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀) ∧ f' = f₀.image Fin.castSucc) ∨
          (∃ (f₀ : Finset (Fin K.n)) (c d : Fin K.n), K.isBdryFace f₀ ∧
            ({c, d} : Finset (Fin K.n)) = {a₀, b₀} ∧
            ({a₀, b₀} : Finset (Fin K.n)) ⊆ f₀ ∧ f' = f₀.image (chordBisectSubst d))) →
        let f' : GridVert m → Fin (zhChordBisectMan K a₀ b₀).n := fun u => Fin.castSucc (f u)
        IsValidZHGridDiskMap O_B M_bdry m (zhChordBisectMan K a₀ b₀) f' ∧
        gridSingComplexity m f' = gridSingComplexity m f ∧
        (zhBadChordEdges (zhChordBisectMan K a₀ b₀) f').card < (zhBadChordEdges K f).card) := by
    intro N_base O_B M_bdry m K f hDisk
    have hm1 : 1 ≤ m := hDisk.1
    have hIsGridSymm : ∀ {n : ℕ} (g : GridVert m → Fin n) (x y : Fin n),
        IsGridEdge g x y → IsGridEdge g y x := by
      rintro n g x y ⟨ix, iy, hix1, hiy1, hSub⟩
      refine ⟨ix, iy, hix1, hiy1, ?_⟩
      rwa [Finset.pair_comm]
    refine ⟨?_, ?_⟩
    · intro hEmpty t ht a ha b hb ⟨u, hfu⟩ ⟨v, hfv⟩
      subst hfu
      by_cases hab_eq : f u = b
      · subst hab_eq
        let ix : ℕ := min u.1.val (2 * m - 1)
        let iy : ℕ := min u.2.val (2 * m - 1)
        have hu1 : u.1.val < 2 * m + 1 := u.1.isLt
        have hu2 : u.2.val < 2 * m + 1 := u.2.isLt
        have hix1 : ix + 1 < 2 * m + 1 := by omega
        have hiy1 : iy + 1 < 2 * m + 1 := by omega
        have hx_cases : u.1.val = ix ∨ u.1.val = ix + 1 := by omega
        have hy_cases : u.2.val = iy ∨ u.2.val = iy + 1 := by omega
        refine ⟨ix, iy, hix1, hiy1, ?_⟩
        rcases hx_cases with hx0 | hx1 <;> rcases hy_cases with hy0 | hy1
        · left; have hu_eq : u = (⟨ix, by omega⟩, ⟨iy, by omega⟩) := Prod.ext (Fin.ext hx0) (Fin.ext hy0)
          rw [hu_eq]; simp
        · right; have hu_eq : u = (⟨ix, by omega⟩, ⟨iy + 1, hiy1⟩) := Prod.ext (Fin.ext hx0) (Fin.ext hy1)
          rw [hu_eq]; simp
        · left; have hu_eq : u = (⟨ix + 1, hix1⟩, ⟨iy, by omega⟩) := Prod.ext (Fin.ext hx1) (Fin.ext hy0)
          rw [hu_eq]; simp
        · left; have hu_eq : u = (⟨ix + 1, hix1⟩, ⟨iy + 1, hiy1⟩) := Prod.ext (Fin.ext hx1) (Fin.ext hy1)
          rw [hu_eq]; simp
      · by_contra hNotGrid
        have hMemBad : ({f u, b} : Finset (Fin K.n)) ∈ zhBadChordEdges K f := by
          dsimp only [zhBadChordEdges]
          rw [@Finset.mem_filter]
          refine ⟨Finset.mem_univ _, Finset.card_pair hab_eq, ⟨t, ht, ?_⟩, ?_, ?_⟩
          · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact ⟨u, rfl⟩
            · exact ⟨v, hfv⟩
          · intro x hx y hy hxy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact False.elim (hxy rfl)
            · exact hNotGrid
            · exact fun hg => hNotGrid (hIsGridSymm f _ _ hg)
            · exact False.elim (hxy rfl)
        rw [hEmpty] at hMemBad
        exact Finset.notMem_empty _ hMemBad
    · intro a₀ b₀ hab he₀ hNoBoth hI3 hInclCast hInclSubst hBdryFwd
      let f' : GridVert m → Fin (zhChordBisectMan K a₀ b₀).n := fun u => Fin.castSucc (f u)
      have he₀_unp := he₀
      dsimp only [zhBadChordEdges] at he₀_unp
      rw [@Finset.mem_filter] at he₀_unp
      have hNotGridAB : ¬ IsGridEdge f a₀ b₀ := he₀_unp.2.2.2.2 a₀ (by simp) b₀ (by simp) hab
      have hLiftTet : ∀ S : Finset (Fin K.n),
          ¬ (({a₀, b₀} : Finset (Fin K.n)) ⊆ S) →
          (∃ t ∈ K.tets, S ⊆ tetFinset t) →
          ∃ t' ∈ (zhChordBisectMan K a₀ b₀).tets, S.image Fin.castSucc ⊆ tetFinset t' := by
        rintro S hNotSub ⟨t, ht, hSubT⟩
        by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t
        · by_cases ha_S : a₀ ∈ S
          · have hb_not : b₀ ∉ S := fun hb => hNotSub (by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption)
            refine ⟨chordBisectMapTet (chordBisectSubst b₀) t,
              List.mem_flatMap.mpr ⟨t, ht, by simp [chordBisectTet, h_ab]⟩, ?_⟩
            rw [hMapTetFinset, ← hImageSubstOfNotMem b₀ S hb_not]
            exact Finset.image_subset_image hSubT
          · refine ⟨chordBisectMapTet (chordBisectSubst a₀) t,
              List.mem_flatMap.mpr ⟨t, ht, by simp [chordBisectTet, h_ab]⟩, ?_⟩
            rw [hMapTetFinset, ← hImageSubstOfNotMem a₀ S ha_S]
            exact Finset.image_subset_image hSubT
        · refine ⟨chordBisectMapTet Fin.castSucc t,
            List.mem_flatMap.mpr ⟨t, ht, by simp [chordBisectTet, h_ab]⟩, ?_⟩
          rw [hMapTetFinset]; exact Finset.image_subset_image hSubT
      have hLiftOldBdry : ∀ S : Finset (Fin K.n),
          ¬ (({a₀, b₀} : Finset (Fin K.n)) ⊆ S) →
          (∃ f_b ∈ K.oldBdry, S ⊆ f_b) →
          ∃ f'_b ∈ (zhChordBisectMan K a₀ b₀).oldBdry, S.image Fin.castSucc ⊆ f'_b := by
        rintro S hNotSub ⟨f_b, hfb, hSubF⟩
        by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ f_b
        · by_cases ha_S : a₀ ∈ S
          · have hb_not : b₀ ∉ S := fun hb => hNotSub (by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption)
            refine ⟨f_b.image (chordBisectSubst b₀),
              List.mem_flatMap.mpr ⟨f_b, hfb, by simp [chordBisectFace, h_ab]⟩, ?_⟩
            rw [← hImageSubstOfNotMem b₀ S hb_not]; exact Finset.image_subset_image hSubF
          · refine ⟨f_b.image (chordBisectSubst a₀),
              List.mem_flatMap.mpr ⟨f_b, hfb, by simp [chordBisectFace, h_ab]⟩, ?_⟩
            rw [← hImageSubstOfNotMem a₀ S ha_S]; exact Finset.image_subset_image hSubF
        · refine ⟨f_b.image Fin.castSucc,
            List.mem_flatMap.mpr ⟨f_b, hfb, by simp [chordBisectFace, h_ab]⟩,
            Finset.image_subset_image hSubF⟩
      rcases hDisk with ⟨_, hKuhn, hBdryV, hBdryHoriz, hBdryVert, hRimSafe, hEssLoop⟩
      refine ⟨⟨hm1, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, ?_⟩
      · intro ix iy hix1 hiy1
        let v00 : GridVert m := (⟨ix, by omega⟩, ⟨iy, by omega⟩)
        let v10 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy, by omega⟩)
        let v01 : GridVert m := (⟨ix, by omega⟩, ⟨iy + 1, hiy1⟩)
        let v11 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy + 1, hiy1⟩)
        obtain ⟨hT1, hT2⟩ := hKuhn ix iy hix1 hiy1
        refine ⟨?_, ?_⟩
        · obtain ⟨t', ht', hSub'⟩ := hLiftTet {f v00, f v10, f v11}
            (fun hSub => hNotGridAB ⟨ix, iy, hix1, hiy1, Or.inl hSub⟩) hT1
          exact ⟨t', ht', by simpa [f'] using hSub'⟩
        · obtain ⟨t', ht', hSub'⟩ := hLiftTet {f v00, f v01, f v11}
            (fun hSub => hNotGridAB ⟨ix, iy, hix1, hiy1, Or.inr hSub⟩) hT2
          exact ⟨t', ht', by simpa [f'] using hSub'⟩
      · intro u hu_bdry
        obtain ⟨f_b, hfb, hfu⟩ := hBdryV u hu_bdry
        have hNotSub : ¬ (({a₀, b₀} : Finset (Fin K.n)) ⊆ {f u}) := by
          intro hSub
          have ha : a₀ = f u := Finset.mem_singleton.mp (hSub (by simp))
          have hb : b₀ = f u := Finset.mem_singleton.mp (hSub (by simp))
          exact hab (ha.trans hb.symm)
        obtain ⟨f'_b, hf'b, hSub'⟩ := hLiftOldBdry {f u} hNotSub
          ⟨f_b, hfb, Finset.singleton_subset_iff.mpr hfu⟩
        exact ⟨f'_b, hf'b, hSub' (by simp)⟩
      · intro ix hix1
        obtain ⟨hBot, hTop⟩ := hBdryHoriz ix hix1
        refine ⟨?_, ?_⟩
        · have hNotBot : ¬ (({a₀, b₀} : Finset (Fin K.n)) ⊆
              {f (⟨ix, by omega⟩, ⟨0, by omega⟩), f (⟨ix + 1, hix1⟩, ⟨0, by omega⟩)}) := by
            intro hSub
            refine hNotGridAB ⟨ix, 0, hix1, by omega, Or.inl (hSub.trans ?_)⟩
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl <;> tauto
          obtain ⟨f'_b, hf'b, hSub'⟩ := hLiftOldBdry _ hNotBot hBot
          exact ⟨f'_b, hf'b, by simpa [f'] using hSub'⟩
        · have hNotTop : ¬ (({a₀, b₀} : Finset (Fin K.n)) ⊆
              {f (⟨ix, by omega⟩, ⟨2 * m, by omega⟩), f (⟨ix + 1, hix1⟩, ⟨2 * m, by omega⟩)}) := by
            intro hSub
            let iy : ℕ := 2 * m - 1
            have hiy1 : iy + 1 < 2 * m + 1 := by omega
            have hFinEq : (⟨iy + 1, hiy1⟩ : Fin (2 * m + 1)) = ⟨2 * m, by omega⟩ := Fin.ext (by dsimp [iy]; omega)
            refine hNotGridAB ⟨ix, iy, hix1, hiy1, Or.inr (hSub.trans ?_)⟩
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · right; left; congr 1; exact Prod.ext rfl hFinEq.symm
            · right; right; congr 1; exact Prod.ext rfl hFinEq.symm
          obtain ⟨f'_b, hf'b, hSub'⟩ := hLiftOldBdry _ hNotTop hTop
          exact ⟨f'_b, hf'b, by simpa [f'] using hSub'⟩
      · intro iy hiy1
        obtain ⟨hLeft, hRight⟩ := hBdryVert iy hiy1
        refine ⟨?_, ?_⟩
        · have hNotLeft : ¬ (({a₀, b₀} : Finset (Fin K.n)) ⊆
              {f (⟨0, by omega⟩, ⟨iy, by omega⟩), f (⟨0, by omega⟩, ⟨iy + 1, hiy1⟩)}) := by
            intro hSub
            refine hNotGridAB ⟨0, iy, by omega, hiy1, Or.inr (hSub.trans ?_)⟩
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl <;> tauto
          obtain ⟨f'_b, hf'b, hSub'⟩ := hLiftOldBdry _ hNotLeft hLeft
          exact ⟨f'_b, hf'b, by simpa [f'] using hSub'⟩
        · have hNotRight : ¬ (({a₀, b₀} : Finset (Fin K.n)) ⊆
              {f (⟨2 * m, by omega⟩, ⟨iy, by omega⟩), f (⟨2 * m, by omega⟩, ⟨iy + 1, hiy1⟩)}) := by
            intro hSub
            let ix : ℕ := 2 * m - 1
            have hix1 : ix + 1 < 2 * m + 1 := by omega
            have hFinEq : (⟨ix + 1, hix1⟩ : Fin (2 * m + 1)) = ⟨2 * m, by omega⟩ := Fin.ext (by dsimp [ix]; omega)
            refine hNotGridAB ⟨ix, iy, hix1, hiy1, Or.inl (hSub.trans ?_)⟩
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · right; left; congr 1; exact Prod.ext hFinEq.symm rfl
            · right; right; congr 1; exact Prod.ext hFinEq.symm rfl
          obtain ⟨f'_b, hf'b, hSub'⟩ := hLiftOldBdry _ hNotRight hRight
          exact ⟨f'_b, hf'b, by simpa [f'] using hSub'⟩
      · rintro f'_b hf'_bdry ⟨u, hu_bdry, hfu_mem⟩
        rcases hBdryFwd f'_b hf'_bdry with
          ⟨f₀, hf₀_bdry, hNotAB, rfl⟩ | ⟨f₀, c, d, hf₀_bdry, hcdEq, hAB, rfl⟩
        · rcases Finset.mem_image.mp hfu_mem with ⟨v, hv_f₀, hvEq⟩
          have hvu : v = f u := Fin.castSucc_inj.mp hvEq; subst hvu
          obtain ⟨hf₀_old, hf₀_OB⟩ := hRimSafe f₀ hf₀_bdry ⟨u, hu_bdry, hv_f₀⟩
          refine ⟨List.mem_flatMap.mpr ⟨f₀, hf₀_old, by simp [chordBisectFace, hNotAB]⟩, ?_⟩
          rintro _ ⟨w, hw, rfl⟩; rw [← hI3 w]
          exact hf₀_OB (Set.mem_image_of_mem _ (hInclCast f₀ (Set.mem_image_of_mem _ hw)))
        · have hfu_f₀ : f u ∈ f₀ := ((hCastMemSubst d (f u) f₀).mp hfu_mem).2
          obtain ⟨hf₀_old, hf₀_OB⟩ := hRimSafe f₀ hf₀_bdry ⟨u, hu_bdry, hfu_f₀⟩
          have hd_mem : d ∈ ({a₀, b₀} : Finset (Fin K.n)) := hcdEq ▸ by simp
          refine ⟨List.mem_flatMap.mpr ⟨f₀, hf₀_old, ?_⟩, ?_⟩
          · simp only [chordBisectFace, hAB, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem
            rcases hd_mem with rfl | rfl <;> tauto
          · rintro _ ⟨w, hw, rfl⟩; rw [← hI3 w]
            exact hf₀_OB (Set.mem_image_of_mem _ (hInclSubst f₀ d hAB (Set.mem_image_of_mem _ hw)))
      · have hBaryBase : ∀ p : ℝ × ℝ,
            (zhChordBisectMan K a₀ b₀).baseMap (gridDiskBary m f' p) =
            K.baseMap (gridDiskBary m f p) := by
          intro p
          have hLast0 : gridDiskBary m f' p (Fin.last K.n) = 0 := by
            dsimp only [gridDiskBary, f']; rw [dif_pos hm1]
            split_ifs <;> simp [(Fin.castSucc_ne_last _).symm]
          have hCastEq : ∀ i : Fin K.n,
              gridDiskBary m f' p (Fin.castSucc i) = gridDiskBary m f p i := by
            intro i; dsimp only [gridDiskBary, f']; rw [dif_pos hm1, dif_pos hm1]
            split_ifs <;> simp [Fin.castSucc_inj]
          have hInclBary : chordBisectIncl K.n a₀ b₀ (gridDiskBary m f' p) = gridDiskBary m f p := by
            ext i
            change gridDiskBary m f' p (Fin.castSucc i) +
              (if i = a₀ ∨ i = b₀ then (1 / 2 : ℝ) * gridDiskBary m f' p (Fin.last K.n) else 0) = _
            rw [hCastEq i, hLast0]; simp
          rw [← hI3 (gridDiskBary m f' p), hInclBary]
        have hLoopEq :
            (fun t => (zhChordBisectMan K a₀ b₀).baseMap (gridDiskBary m f' (sqPerimParam 1 (8 * t)))) =
            (fun t => K.baseMap (gridDiskBary m f (sqPerimParam 1 (8 * t)))) := by
          funext t; exact hBaryBase (sqPerimParam 1 (8 * t))
        rwa [hLoopEq]
      · have hSubBad : zhBadChordEdges (zhChordBisectMan K a₀ b₀) f' ⊆
            ((zhBadChordEdges K f).erase {a₀, b₀}).image (Finset.image Fin.castSucc) := by
          intro e' he'
          dsimp only [zhBadChordEdges] at he'
          rw [@Finset.mem_filter] at he'
          rcases he'.2 with ⟨he'_card, ⟨t', ht', he'_sub⟩, he'_rng, he'_notGrid⟩
          have hLastNot : Fin.last K.n ∉ e' := by
            intro hMem
            obtain ⟨u, huEq⟩ := he'_rng (Fin.last K.n) hMem
            exact Fin.castSucc_ne_last (f u) huEq
          let e : Finset (Fin K.n) := Finset.univ.filter (fun x => Fin.castSucc x ∈ e')
          have he'_eq : e' = e.image Fin.castSucc := by
            ext k; refine Fin.lastCases ?_ ?_ k
            · simp [hLastNot, Fin.castSucc_ne_last]
            · intro x; simp [e, Fin.castSucc_inj]
          have he_card : e.card = 2 := by
            have hc := congrArg Finset.card he'_eq
            rw [he'_card, Finset.card_image_of_injective _ (Fin.castSucc_injective K.n)] at hc
            exact hc.symm
          have he_ne_ab : e ≠ {a₀, b₀} := by
            intro hEq; apply hNoBoth t' ht'
            refine (?_ : ({Fin.castSucc a₀, Fin.castSucc b₀} : Finset (Fin (K.n + 1))) ⊆ e').trans he'_sub
            rw [he'_eq, hEq]; intro k hk
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl <;> exact Finset.mem_image_of_mem _ (by simp)
          have he_tet : ∃ t ∈ K.tets, e ⊆ tetFinset t := by
            rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_in⟩
            refine ⟨t, ht, fun x hx => ?_⟩
            have hx' : Fin.castSucc x ∈ tetFinset t' := he'_sub (Finset.mem_filter.mp hx).2
            by_cases h_ab : ({a₀, b₀} : Finset (Fin K.n)) ⊆ tetFinset t
            · simp only [chordBisectTet, h_ab, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht'_in
              rcases ht'_in with rfl | rfl <;> rw [hMapTetFinset] at hx'
              · exact ((hCastMemSubst a₀ x (tetFinset t)).mp hx').2
              · exact ((hCastMemSubst b₀ x (tetFinset t)).mp hx').2
            · simp only [chordBisectTet, h_ab, ↓reduceIte, List.mem_singleton] at ht'_in
              subst ht'_in; rw [hMapTetFinset] at hx'
              rcases Finset.mem_image.mp hx' with ⟨v, hv, hvEq⟩
              rwa [Fin.castSucc_inj.mp hvEq] at hv
          have he_rng : ∀ x ∈ e, ∃ u : GridVert m, f u = x := by
            intro x hx
            obtain ⟨u, huEq⟩ := he'_rng (Fin.castSucc x) (Finset.mem_filter.mp hx).2
            exact ⟨u, Fin.castSucc_inj.mp huEq⟩
          have he_notGrid : ∀ x ∈ e, ∀ y ∈ e, x ≠ y → ¬ IsGridEdge f x y := by
            intro x hx y hy hxy ⟨ix, iy, hix1, hiy1, hSubG⟩
            apply he'_notGrid (Fin.castSucc x) (Finset.mem_filter.mp hx).2
              (Fin.castSucc y) (Finset.mem_filter.mp hy).2
              (fun h => hxy (Fin.castSucc_inj.mp h))
            refine ⟨ix, iy, hix1, hiy1, ?_⟩
            rcases hSubG with h1 | h2
            · left; intro k hk
              simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
              rcases hk with rfl | rfl
              · have hmem := h1 (Finset.mem_insert_self x {y})
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with hEq | hEq | hEq <;> simp [f', hEq]
              · have hmem := h1 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self y)))
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with hEq | hEq | hEq <;> simp [f', hEq]
            · right; intro k hk
              simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
              rcases hk with rfl | rfl
              · have hmem := h2 (Finset.mem_insert_self x {y})
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with hEq | hEq | hEq <;> simp [f', hEq]
              · have hmem := h2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self y)))
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with hEq | hEq | hEq <;> simp [f', hEq]
          refine Finset.mem_image.mpr ⟨e, Finset.mem_erase.mpr ⟨he_ne_ab, ?_⟩, he'_eq.symm⟩
          dsimp only [zhBadChordEdges]
          rw [@Finset.mem_filter]
          exact ⟨Finset.mem_univ _, he_card, he_tet, he_rng, he_notGrid⟩
        calc (zhBadChordEdges (zhChordBisectMan K a₀ b₀) f').card
            ≤ (((zhBadChordEdges K f).erase {a₀, b₀}).image (Finset.image Fin.castSucc)).card :=
              Finset.card_le_card hSubBad
          _ ≤ ((zhBadChordEdges K f).erase {a₀, b₀}).card := Finset.card_image_le
          _ < (zhBadChordEdges K f).card := Finset.card_erase_lt_of_mem he₀
  intro N_base M_carr M_bdry O_B m K₀ f₀ hValid₀ hDisk₀
  have hMain : ∀ (c : ℕ) (K : ZHLoopMan3 N_base) (f : GridVert m → Fin K.n),
      (zhBadChordEdges K f).card ≤ c →
      IsValidZHLoopMan3 M_carr M_bdry K →
      IsValidZHGridDiskMap O_B M_bdry m K f →
      ∃ (K' : ZHLoopMan3 N_base) (ι₁ : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
        (f' : GridVert m → Fin K'.n),
        IsValidZHLoopMan3 M_carr M_bdry K' ∧
        IsZHSubmanifoldInclusion K' K ι₁ ∧
        IsValidZHGridDiskMap O_B M_bdry m K' f' ∧
        gridSingComplexity m f' = gridSingComplexity m f ∧
        (∀ t ∈ K'.tets, ∀ a ∈ tetFinset t, ∀ b ∈ tetFinset t,
          (∃ u : GridVert m, f' u = a) →
          (∃ v : GridVert m, f' v = b) →
          IsGridEdge f' a b) := by
    intro c
    induction c with
    | zero =>
      intro K f hc hValid hDisk
      have hEmpty : zhBadChordEdges K f = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
      exact ⟨K, LinearMap.id, f, hValid, hIncRefl K, hDisk, rfl,
        (hPillar4 O_B M_bdry m K f hDisk).1 hEmpty⟩
    | succ c ih =>
      intro K f hc hValid hDisk
      by_cases hNe : (zhBadChordEdges K f).Nonempty
      · obtain ⟨e₀, he₀⟩ := hNe
        have he₀_mem := he₀
        dsimp only [zhBadChordEdges] at he₀_mem
        rw [@Finset.mem_filter] at he₀_mem
        obtain ⟨he₀_card, hExTet₀, _, _⟩ := he₀_mem.2
        obtain ⟨a₀, b₀, hab, rfl⟩ := Finset.card_eq_two.mp he₀_card
        obtain ⟨⟨hZH1, hZH2, hZH3, hZH4, hZH5, hZH6, hZH7, hZH10, hZH11, hZH12, hInc₁⟩,
          hNoBoth, hInclCast, hInclSubst, hBdryFwd, hBdryCast, hBdrySubst⟩ :=
          hPillar1 M_carr M_bdry K a₀ b₀ hValid hab hExTet₀
        have hZH8 := hPillar2 M_carr M_bdry K a₀ b₀ hValid hab hNoBoth hBdryFwd hBdryCast hBdrySubst
        have hZH9 := hPillar3 M_carr M_bdry K a₀ b₀ hValid hab hExTet₀ hBdryFwd hBdryCast hBdrySubst
        have hValid₁ : IsValidZHLoopMan3 M_carr M_bdry (zhChordBisectMan K a₀ b₀) :=
          ⟨hZH1, hZH2, hZH3, hZH4, hZH5, hZH6, hZH7, hZH8, hZH9, hZH10, hZH11, hZH12⟩
        obtain ⟨hDisk₁, hSing₁, hCardLt⟩ :=
          (hPillar4 O_B M_bdry m K f hDisk).2 a₀ b₀ hab he₀ hNoBoth
            hInc₁.2.2.1 hInclCast hInclSubst hBdryFwd
        have hLe : (zhBadChordEdges (zhChordBisectMan K a₀ b₀) (fun u => Fin.castSucc (f u))).card ≤ c := by
          omega
        obtain ⟨K', ι₂, f', hValid', hInc₂, hDisk', hSing₂, hFull⟩ :=
          ih (zhChordBisectMan K a₀ b₀) (fun u => Fin.castSucc (f u)) hLe hValid₁ hDisk₁
        exact ⟨K', (chordBisectIncl K.n a₀ b₀).comp ι₂, f',
          hValid',
          hIncComp K' (zhChordBisectMan K a₀ b₀) K ι₂ (chordBisectIncl K.n a₀ b₀) hInc₂ hInc₁,
          hDisk',
          hSing₂.trans hSing₁,
          hFull⟩
      · have hEmpty : zhBadChordEdges K f = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNe
        exact ⟨K, LinearMap.id, f, hValid, hIncRefl K, hDisk, rfl,
          (hPillar4 O_B M_bdry m K f hDisk).1 hEmpty⟩
  exact hMain (zhBadChordEdges K₀ f₀).card K₀ f₀ le_rfl hValid₀ hDisk₀

