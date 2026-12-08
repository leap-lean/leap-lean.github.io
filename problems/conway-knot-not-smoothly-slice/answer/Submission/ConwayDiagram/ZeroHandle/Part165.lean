import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part03

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem star_shaped_tab_partition_and_barycentric_affine_map : ∀ (B₀ B₁ B₂ : R3),
      wtNonCollinearBase B₀ B₁ B₂ →
      ∃ (P_prism R_star : Set R3)
        (Ψ_in Ψ_in_inv Ψ_prism Ψ_prism_inv Ψ_star Ψ_star_inv : R3 → R3)
        (δ₁ : ℝ)
        (Λ₀ : R3 →ᵃ[ℝ] (Fin 4 → ℝ)),
        let Δ_top := wtDeltaTop B₀ B₁ B₂
        let c_dt := wtDeltaTopBary B₀ B₁ B₂
        let M_b0 := wtTabMid B₀ B₁ B₂ B₀
        let M_b1 := wtTabMid B₀ B₁ B₂ B₁
        let M_b2 := wtTabMid B₀ B₁ B₂ B₂
        let D_prism_model := {u : R3 | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 + u 1 ≤ 1 ∧ 0 ≤ u 2 ∧ u 2 ≤ 1}
        let U_in_tet := wtClosedHomTet (1 / 4)
        IsClosed Δ_top ∧
        IsClosed P_prism ∧
        IsClosed R_star ∧
        Δ_top ⊆ openCube3 (1 / 8) ∧
        Δ_top ∪ P_prism ∪ R_star = closedCube3 (1 / 8) ∧
        Δ_top ∩ P_prism = convexHull ℝ {M_b0, M_b1, M_b2} ∧
        P_prism ∩ (closedCube3 (1 / 8) \ openCube3 (1 / 8)) = convexHull ℝ {B₀, B₁, B₂} ∧
        R_star ∩ (closedCube3 (1 / 8) \ openCube3 (1 / 8)) =
          (closedCube3 (1 / 8) \ openCube3 (1 / 8)) \ wtRelOpenTri3 B₀ B₁ B₂ ∧
        Δ_top ∩ R_star = (Δ_top \ interior Δ_top) \ wtRelOpenTri3 M_b0 M_b1 M_b2 ∧
        P_prism ∩ R_star =
          {y : R3 | ∃ u ∈ D_prism_model, (u 0 = 0 ∨ u 1 = 0 ∨ u 0 + u 1 = 1) ∧ y = Ψ_prism u} ∧
        ContinuousOn Ψ_in Δ_top ∧
        ContinuousOn Ψ_in_inv U_in_tet ∧
        Set.MapsTo Ψ_in Δ_top U_in_tet ∧
        Set.MapsTo Ψ_in_inv U_in_tet Δ_top ∧
        (∀ y ∈ Δ_top, Ψ_in_inv (Ψ_in y) = y) ∧
        (∀ u ∈ U_in_tet, Ψ_in (Ψ_in_inv u) = u) ∧
        Ψ_in c_dt = wtBary3 ∧
        Ψ_in '' (Δ_top \ interior Δ_top) = wtBdryHomTet (1 / 4) ∧
        ContinuousOn Ψ_prism D_prism_model ∧
        ContinuousOn Ψ_prism_inv P_prism ∧
        Set.MapsTo Ψ_prism D_prism_model P_prism ∧
        Set.MapsTo Ψ_prism_inv P_prism D_prism_model ∧
        (∀ u ∈ D_prism_model, Ψ_prism_inv (Ψ_prism u) = u) ∧
        (∀ y ∈ P_prism, Ψ_prism (Ψ_prism_inv y) = y) ∧
        (∀ u ∈ D_prism_model, u 2 = 0 →
          Ψ_prism u = (1 - u 0 - u 1) • B₀ + u 0 • B₁ + u 1 • B₂) ∧
        (∀ u ∈ D_prism_model, u 2 = 1 →
          Ψ_prism u = (1 - u 0 - u 1) • M_b0 + u 0 • M_b1 + u 1 • M_b2 ∧
          Ψ_in (Ψ_prism u) =
            ((2 / 3 - (u 0 + u 1) / 2) • wtInnerTetVert 0) +
            ((1 / 6 + u 0 / 2) • wtInnerTetVert 1) +
            ((1 / 6 + u 1 / 2) • wtInnerTetVert 2)) ∧
        ContinuousOn Ψ_star (closedCube3 1) ∧
        ContinuousOn Ψ_star_inv R_star ∧
        Set.MapsTo Ψ_star (closedCube3 1) R_star ∧
        Set.MapsTo Ψ_star_inv R_star (closedCube3 1) ∧
        (∀ x ∈ closedCube3 1, Ψ_star_inv (Ψ_star x) = x) ∧
        (∀ y ∈ R_star, Ψ_star (Ψ_star_inv y) = y) ∧
        Ψ_star '' (closedCube3 1 \ openCube3 1) =
          ((closedCube3 (1 / 8) \ openCube3 (1 / 8)) \ wtRelOpenTri3 B₀ B₁ B₂) ∪
          (P_prism ∩ R_star) ∪ (Δ_top ∩ R_star) ∧
        δ₁ ∈ Set.Ioo (0 : ℝ) (1 / 16) ∧
        Λ₀ 0 = (fun _ => 1 / 4) ∧
        (∀ z ∈ closedCube3 δ₁,
          c_dt + z ∈ Δ_top ∧
          (∀ j : Fin 4, 0 ≤ Λ₀ z j) ∧
          (∑ j : Fin 4, Λ₀ z j = 1) ∧
          ![1 - Ψ_in (c_dt + z) 0 - Ψ_in (c_dt + z) 1 - Ψ_in (c_dt + z) 2,
            Ψ_in (c_dt + z) 0, Ψ_in (c_dt + z) 1, Ψ_in (c_dt + z) 2] = Λ₀ z) :=
by
  intro B₀ B₁ B₂ hBase
  have hPart1 :
      Continuous stpThetaTet ∧
      Continuous stpThetaTetInv ∧
      Set.MapsTo stpThetaTet stdTetSet3 stdTetSet3 ∧
      Set.MapsTo stpThetaTetInv stdTetSet3 stdTetSet3 ∧
      (∀ v ∈ stdTetSet3, stpThetaTetInv (stpThetaTet v) = v) ∧
      (∀ w ∈ stdTetSet3, stpThetaTet (stpThetaTetInv w) = w) ∧
      stpThetaTet '' (stdTetSet3 \ wtOpenTet3) = stdTetSet3 \ wtOpenTet3 ∧
      (∀ v : R3, 1 / 8 ≤ 1 - v 0 - v 1 - v 2 → 1 / 8 ≤ v 0 → 1 / 8 ≤ v 1 → 1 / 8 ≤ v 2 →
        stpThetaTet v = v) ∧
      (∀ u₀ u₁ : ℝ, 0 ≤ u₀ → 0 ≤ u₁ → u₀ + u₁ ≤ 1 →
        stpThetaTet (BraidClosure.mkR3 u₀ u₁ 0) =
          BraidClosure.mkR3 (1 / 6 + u₀ / 2) (1 / 6 + u₁ / 2) 0) := by
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hCont_mkR3 : ∀ {f g h : R3 → ℝ},
        Continuous f → Continuous g → Continuous h →
        Continuous (fun x => BraidClosure.mkR3 (f x) (g x) (h x)) := by
      intro f g h hf hg hh
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simpa using ‹_›
    have hUnlam_lam : ∀ v : R3, stpUnlam (stpLam v) = v := by
      intro v; ext i; fin_cases i <;> rfl
    have hLam_sum : ∀ v : R3, ∑ j : Fin 4, stpLam v j = 1 := by
      intro v; rw [Fin.sum_univ_four]; simp [stpLam]; ring
    have hLam_unlam : ∀ l : Fin 4 → ℝ, ∑ j : Fin 4, l j = 1 → stpLam (stpUnlam l) = l := by
      intro l hsum
      rw [Fin.sum_univ_four] at hsum
      ext j
      fin_cases j
      · change 1 - l 1 - l 2 - l 3 = l 0; linarith
      · rfl
      · rfl
      · rfl
    have hStdTet_iff : ∀ v : R3, v ∈ stdTetSet3 ↔ 0 ≤ stpMin4 (stpLam v) := by
      intro v
      simp only [stdTetSet3, Set.mem_ofPred_eq, stpMin4, stpMin3, stpLam, le_min_iff]
      change (0 ≤ v 0 ∧ 0 ≤ v 1 ∧ 0 ≤ v 2 ∧ v 0 + v 1 + v 2 ≤ 1) ↔
        ((0 ≤ 1 - v 0 - v 1 - v 2 ∧ 0 ≤ v 0 ∧ 0 ≤ v 1) ∧ 0 ≤ v 2)
      constructor
      · intro h; exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩
      · intro h; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hOpenTet_iff : ∀ v : R3, v ∈ wtOpenTet3 ↔ 0 < stpMin4 (stpLam v) := by
      intro v
      simp only [wtOpenTet3, Set.mem_ofPred_eq, stpMin4, stpMin3, stpLam, lt_min_iff]
      change (0 < v 0 ∧ 0 < v 1 ∧ 0 < v 2 ∧ v 0 + v 1 + v 2 < 1) ↔
        ((0 < 1 - v 0 - v 1 - v 2 ∧ 0 < v 0 ∧ 0 < v 1) ∧ 0 < v 2)
      constructor
      · intro h; exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩
      · intro h; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    let IsBdry4 : (Fin 4 → ℝ) → Prop := fun l =>
      (∀ j : Fin 4, 0 ≤ l j) ∧ (∑ j : Fin 4, l j = 1) ∧ stpMin4 l = 0
    have hMin3_diff : ∀ l : Fin 4 → ℝ,
        min (l 0 - stpMin3 l) (min (l 1 - stpMin3 l) (l 2 - stpMin3 l)) = 0 := by
      intro l
      have hle0 : stpMin3 l ≤ l 0 := min_le_left _ _
      have hle1 : stpMin3 l ≤ l 1 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hle2 : stpMin3 l ≤ l 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      apply le_antisymm
      · rcases min_choice (l 0) (min (l 1) (l 2)) with h0 | h12
        · have hm : stpMin3 l = l 0 := h0
          linarith [min_le_left (l 0 - stpMin3 l) (min (l 1 - stpMin3 l) (l 2 - stpMin3 l))]
        · rcases min_choice (l 1) (l 2) with h1 | h2
          · have hm : stpMin3 l = l 1 := h12.trans h1
            have ha : min (l 1 - stpMin3 l) (l 2 - stpMin3 l) ≤ l 1 - stpMin3 l := min_le_left _ _
            linarith [min_le_right (l 0 - stpMin3 l) (min (l 1 - stpMin3 l) (l 2 - stpMin3 l))]
          · have hm : stpMin3 l = l 2 := h12.trans h2
            have ha : min (l 1 - stpMin3 l) (l 2 - stpMin3 l) ≤ l 2 - stpMin3 l := min_le_right _ _
            linarith [min_le_right (l 0 - stpMin3 l) (min (l 1 - stpMin3 l) (l 2 - stpMin3 l))]
      · exact le_min (by linarith) (le_min (by linarith) (by linarith))
    have hMin3_add_const : ∀ c d₀ d₁ d₂ : ℝ,
        min (c + d₀) (min (c + d₁) (c + d₂)) = c + min d₀ (min d₁ d₂) := by
      intro c d₀ d₁ d₂
      apply le_antisymm
      · rcases min_choice d₀ (min d₁ d₂) with h0 | h12
        · rw [h0]; exact min_le_left _ _
        · rw [h12]
          rcases min_choice d₁ d₂ with h1 | h2
          · rw [h1]; exact le_trans (min_le_right _ _) (min_le_left _ _)
          · rw [h2]; exact le_trans (min_le_right _ _) (min_le_right _ _)
      · exact le_min (by linarith [min_le_left d₀ (min d₁ d₂)])
          (le_min (by linarith [min_le_right d₀ (min d₁ d₂), min_le_left d₁ d₂])
                  (by linarith [min_le_right d₀ (min d₁ d₂), min_le_right d₁ d₂]))
    have hBdryDecomp : ∀ l : Fin 4 → ℝ, IsBdry4 l →
        let m := stpMin3 l
        let t := 1 - l 3 + 3 * m
        0 ≤ t ∧ t ≤ 2 ∧
        0 ≤ l 0 - m ∧ 0 ≤ l 1 - m ∧ 0 ≤ l 2 - m ∧
        min (l 0 - m) (min (l 1 - m) (l 2 - m)) = 0 ∧
        (l 0 - m) + (l 1 - m) + (l 2 - m) = min t (2 - t) ∧
        stpBdryBuild t (l 0 - m) (l 1 - m) (l 2 - m) = l := by
      intro l ⟨hnn, hsum, hm4⟩
      rw [Fin.sum_univ_four] at hsum
      dsimp only
      have hm_nn : 0 ≤ stpMin3 l := le_min (hnn 0) (le_min (hnn 1) (hnn 2))
      have hd0 : 0 ≤ l 0 - stpMin3 l := sub_nonneg.mpr (min_le_left _ _)
      have hd1 : 0 ≤ l 1 - stpMin3 l := sub_nonneg.mpr (le_trans (min_le_right _ _) (min_le_left _ _))
      have hd2 : 0 ≤ l 2 - stpMin3 l := sub_nonneg.mpr (le_trans (min_le_right _ _) (min_le_right _ _))
      have hm_or_l3 : stpMin3 l = 0 ∨ l 3 = 0 := by
        dsimp [stpMin4] at hm4
        rcases min_choice (stpMin3 l) (l 3) with h1 | h2
        · left; linarith [hm4]
        · right; linarith [hm4]
      rcases hm_or_l3 with hm0 | hl30
      · have hl3_le1 : l 3 ≤ 1 := by linarith [hnn 0, hnn 1, hnn 2]
        have ht0 : 0 ≤ 1 - l 3 + 3 * stpMin3 l := by linarith [hnn 3]
        have ht1 : 1 - l 3 + 3 * stpMin3 l ≤ 1 := by linarith [hnn 3]
        refine ⟨ht0, by linarith, hd0, hd1, hd2, hMin3_diff l, ?_, ?_⟩
        · rw [min_eq_left (by linarith)]; linarith
        · have hmax1 : max (0 : ℝ) ((1 - l 3 + 3 * stpMin3 l) - 1) = 0 :=
            max_eq_left (by linarith)
          have hmax2 : max (0 : ℝ) (1 - (1 - l 3 + 3 * stpMin3 l)) = l 3 := by
            have : 1 - (1 - l 3 + 3 * stpMin3 l) = l 3 := by linarith
            rw [this]; exact max_eq_right (hnn 3)
          ext j
          dsimp only [stpBdryBuild]
          rw [hmax1, hmax2]
          fin_cases j <;> simp [hm0]
      · have hm_le : 3 * stpMin3 l ≤ 1 := by
          linarith [min_le_left (l 0) (min (l 1) (l 2)),
                    le_trans (min_le_right (l 0) (min (l 1) (l 2))) (min_le_left (l 1) (l 2)),
                    le_trans (min_le_right (l 0) (min (l 1) (l 2))) (min_le_right (l 1) (l 2))]
        have ht1 : 1 ≤ 1 - l 3 + 3 * stpMin3 l := by linarith
        have ht2 : 1 - l 3 + 3 * stpMin3 l ≤ 2 := by linarith
        refine ⟨by linarith, ht2, hd0, hd1, hd2, hMin3_diff l, ?_, ?_⟩
        · rw [min_eq_right (by linarith)]; linarith
        · have hmax1 : max (0 : ℝ) ((1 - l 3 + 3 * stpMin3 l) - 1) = 3 * stpMin3 l := by
            have : (1 - l 3 + 3 * stpMin3 l) - 1 = 3 * stpMin3 l := by linarith
            rw [this]; exact max_eq_right (by linarith)
          have hmax2 : max (0 : ℝ) (1 - (1 - l 3 + 3 * stpMin3 l)) = 0 :=
            max_eq_left (by linarith)
          ext j
          dsimp only [stpBdryBuild]
          rw [hmax1, hmax2]
          fin_cases j <;> simp [hl30]
    have hBdryBuild_props : ∀ t₀ d₀ d₁ d₂ : ℝ,
        0 ≤ t₀ → t₀ ≤ 2 →
        0 ≤ d₀ → 0 ≤ d₁ → 0 ≤ d₂ →
        min d₀ (min d₁ d₂) = 0 →
        d₀ + d₁ + d₂ = min t₀ (2 - t₀) →
        let b := stpBdryBuild t₀ d₀ d₁ d₂
        IsBdry4 b ∧
        stpMin3 b = max 0 (t₀ - 1) / 3 ∧
        b 0 - stpMin3 b = d₀ ∧
        b 1 - stpMin3 b = d₁ ∧
        b 2 - stpMin3 b = d₂ ∧
        1 - b 3 + 3 * stpMin3 b = t₀ := by
      intro t₀ d₀ d₁ d₂ ht0 ht2 hd0 hd1 hd2 hdmin hdsum
      dsimp only
      set m_out := max (0 : ℝ) (t₀ - 1) / 3
      have hm_nn : 0 ≤ max (0 : ℝ) (t₀ - 1) / 3 := by positivity
      have hm_eq : stpMin3 (stpBdryBuild t₀ d₀ d₁ d₂) = m_out := by
        dsimp [stpMin3, stpBdryBuild]
        rw [hMin3_add_const m_out d₀ d₁ d₂, hdmin, add_zero]
      have hb_nn : ∀ j : Fin 4, 0 ≤ stpBdryBuild t₀ d₀ d₁ d₂ j := by
        intro j; fin_cases j <;> dsimp [stpBdryBuild] <;> linarith [le_max_left (0 : ℝ) (1 - t₀)]
      have hb_sum : ∑ j : Fin 4, stpBdryBuild t₀ d₀ d₁ d₂ j = 1 := by
        rw [Fin.sum_univ_four]
        dsimp [stpBdryBuild]
        rcases le_total t₀ 1 with hle | hge
        · have h1 : max (0 : ℝ) (t₀ - 1) = 0 := max_eq_left (by linarith)
          have h2 : max (0 : ℝ) (1 - t₀) = 1 - t₀ := max_eq_right (by linarith)
          have h3 : min t₀ (2 - t₀) = t₀ := min_eq_left (by linarith)
          linarith
        · have h1 : max (0 : ℝ) (t₀ - 1) = t₀ - 1 := max_eq_right (by linarith)
          have h2 : max (0 : ℝ) (1 - t₀) = 0 := max_eq_left (by linarith)
          have h3 : min t₀ (2 - t₀) = 2 - t₀ := min_eq_right (by linarith)
          linarith
      have hb_m4 : stpMin4 (stpBdryBuild t₀ d₀ d₁ d₂) = 0 := by
        dsimp [stpMin4]
        rw [hm_eq]
        dsimp [stpBdryBuild, m_out]
        rcases le_total t₀ 1 with hle | hge
        · have h1 : max (0 : ℝ) (t₀ - 1) = 0 := max_eq_left (by linarith)
          rw [h1, zero_div]; exact min_eq_left (le_max_left 0 (1 - t₀))
        · have h2 : max (0 : ℝ) (1 - t₀) = 0 := max_eq_left (by linarith)
          rw [h2]; exact min_eq_right (by positivity)
      have hb_t : 1 - stpBdryBuild t₀ d₀ d₁ d₂ 3 + 3 * stpMin3 (stpBdryBuild t₀ d₀ d₁ d₂) = t₀ := by
        rw [hm_eq]
        dsimp [stpBdryBuild, m_out]
        rcases le_total t₀ 1 with hle | hge
        · rw [max_eq_left (by linarith : t₀ - 1 ≤ 0), max_eq_right (by linarith : 0 ≤ 1 - t₀)]; ring
        · rw [max_eq_right (by linarith : 0 ≤ t₀ - 1), max_eq_left (by linarith : 1 - t₀ ≤ 0)]; ring
      refine ⟨⟨hb_nn, hb_sum, hb_m4⟩, hm_eq, ?_, ?_, ?_, hb_t⟩
      · rw [hm_eq]; dsimp [stpBdryBuild, m_out]; ring
      · rw [hm_eq]; dsimp [stpBdryBuild, m_out]; ring
      · rw [hm_eq]; dsimp [stpBdryBuild, m_out]; ring
    have hMerFG : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
        (∀ t : ℝ, 0 ≤ t → t ≤ 2 →
          0 ≤ stpMerF τ t ∧ stpMerF τ t ≤ 2 ∧
          stpMerG τ (stpMerF τ t) = t ∧
          0 < stpScaleFwd τ t ∧
          stpScaleFwd τ t * min t (2 - t) = min (stpMerF τ t) (2 - stpMerF τ t) ∧
          stpScaleInv τ (stpMerF τ t) * stpScaleFwd τ t = 1) ∧
        (∀ s : ℝ, 0 ≤ s → s ≤ 2 →
          0 ≤ stpMerG τ s ∧ stpMerG τ s ≤ 2 ∧
          stpMerF τ (stpMerG τ s) = s ∧
          0 < stpScaleInv τ s ∧
          stpScaleInv τ s * min s (2 - s) = min (stpMerG τ s) (2 - stpMerG τ s) ∧
          stpScaleFwd τ (stpMerG τ s) * stpScaleInv τ s = 1) := by
      intro τ hτ0 hτ1
      set cp := 1 + τ / 2
      set cn := 1 - τ / 2
      have hcp_pos : 0 < cp := by dsimp [cp]; linarith
      have hcp_ge1 : 1 ≤ cp := by dsimp [cp]; linarith
      have hcp_le : cp ≤ 3 / 2 := by dsimp [cp]; linarith
      have hcn_pos : 0 < cn := by dsimp [cn]; linarith
      have hcp_ne : cp ≠ 0 := ne_of_gt hcp_pos
      have hcn_ne : cn ≠ 0 := ne_of_gt hcn_pos
      have hsum_c : cp + cn = 2 := by dsimp [cp, cn]; ring
      have hinv_le1 : 1 / cp ≤ 1 := div_le_one_of_le₀ hcp_ge1 (le_of_lt hcp_pos)
      have hinv_pos : 0 < 1 / cp := div_pos one_pos hcp_pos
      constructor
      · intro t ht0 ht2
        rcases le_total t (1 / cp) with htA | htA'
        · have ht_le1 : t ≤ 1 := le_trans htA hinv_le1
          have hFt : stpMerF τ t = cp * t := by
            dsimp [stpMerF]
            rw [min_eq_left ht_le1, max_eq_right (by linarith : t - 1 ≤ 0)]
            change cp * t + cn * 0 = cp * t; ring
          have hFt_le1 : cp * t ≤ 1 := by
            have := (le_div_iff₀ hcp_pos).mp htA; linarith
          have hFt_nn : 0 ≤ cp * t := mul_nonneg (le_of_lt hcp_pos) ht0
          have hGt : stpMerG τ (cp * t) = t := by
            dsimp [stpMerG]
            change min (cp * t) cp / cp + max 0 (cp * t - cp) / cn = t
            rw [min_eq_left (by linarith), max_eq_left (by linarith)]
            field_simp [hcp_ne]; ring
          have hcl_t : stpClamp t (1 / cp) 1 = 1 / cp := by
            dsimp [stpClamp]; rw [min_eq_right ht_le1, max_eq_left htA]
          have hSf : stpScaleFwd τ t = cp := by
            dsimp [stpScaleFwd]; change 2 / stpClamp t (1 / cp) 1 - cp = cp
            rw [hcl_t]; field_simp [hcp_ne]; ring
          have hcl_s : stpClamp (cp * t) 1 cp = 1 := by
            dsimp [stpClamp]; rw [min_eq_right (by linarith), max_eq_left hFt_le1]
          have hSi : stpScaleInv τ (cp * t) = 1 / cp := by
            dsimp [stpScaleInv]
            change stpClamp (cp * t) 1 cp / (cp * (2 - stpClamp (cp * t) 1 cp)) = 1 / cp
            rw [hcl_s]; field_simp [hcp_ne]; ring
          rw [hFt]
          refine ⟨hFt_nn, by linarith, hGt, by linarith, ?_, ?_⟩
          · rw [hSf, min_eq_left (by linarith), min_eq_left (by linarith)]
          · rw [hSi, hSf]; field_simp [hcp_ne]
        · rcases le_total t 1 with htB | htC
          · have ht_pos : 0 < t := lt_of_lt_of_le hinv_pos htA'
            have ht_ne : t ≠ 0 := ne_of_gt ht_pos
            have hFt : stpMerF τ t = cp * t := by
              dsimp [stpMerF]
              rw [min_eq_left htB, max_eq_right (by linarith : t - 1 ≤ 0)]
              change cp * t + cn * 0 = cp * t; ring
            have hFt_ge1 : 1 ≤ cp * t := by
              have := (div_le_iff₀ hcp_pos).mp htA'; linarith
            have hFt_le_cp : cp * t ≤ cp := by nlinarith
            have hGt : stpMerG τ (cp * t) = t := by
              dsimp [stpMerG]
              change min (cp * t) cp / cp + max 0 (cp * t - cp) / cn = t
              rw [min_eq_left hFt_le_cp, max_eq_left (by linarith)]
              field_simp [hcp_ne]; ring
            have hcl_t : stpClamp t (1 / cp) 1 = t := by
              dsimp [stpClamp]; rw [min_eq_right htB, max_eq_right htA']
            have hSf : stpScaleFwd τ t = (2 - cp * t) / t := by
              dsimp [stpScaleFwd]; change 2 / stpClamp t (1 / cp) 1 - cp = (2 - cp * t) / t
              rw [hcl_t]; field_simp [ht_ne]
            have h2m_pos : 0 < 2 - cp * t := by linarith
            have h2m_ne : 2 - cp * t ≠ 0 := ne_of_gt h2m_pos
            have hSf_pos : 0 < stpScaleFwd τ t := by rw [hSf]; exact div_pos h2m_pos ht_pos
            have hcl_s : stpClamp (cp * t) 1 cp = cp * t := by
              dsimp [stpClamp]; rw [min_eq_right hFt_le_cp, max_eq_right hFt_ge1]
            have hSi : stpScaleInv τ (cp * t) = t / (2 - cp * t) := by
              dsimp [stpScaleInv]
              change stpClamp (cp * t) 1 cp / (cp * (2 - stpClamp (cp * t) 1 cp)) = t / (2 - cp * t)
              rw [hcl_s]; field_simp [hcp_ne, h2m_ne]
            rw [hFt]
            refine ⟨by linarith, by linarith, hGt, hSf_pos, ?_, ?_⟩
            · rw [hSf, min_eq_left (by linarith), min_eq_right (by linarith)]
              field_simp [ht_ne]
            · rw [hSi, hSf]
              have h2m_ne' : 2 - t * cp ≠ 0 := by linarith
              field_simp [ht_ne, h2m_ne, h2m_ne']
          · have hFt : stpMerF τ t = cp + cn * (t - 1) := by
              dsimp [stpMerF]
              rw [min_eq_right htC, max_eq_left (by linarith : 0 ≤ t - 1)]
              change cp * 1 + cn * (t - 1) = cp + cn * (t - 1); ring
            have hFt_ge_cp : cp ≤ cp + cn * (t - 1) := by nlinarith
            have hFt_le2 : cp + cn * (t - 1) ≤ 2 := by nlinarith
            have hGt : stpMerG τ (cp + cn * (t - 1)) = t := by
              dsimp [stpMerG]
              change min (cp + cn * (t - 1)) cp / cp + max 0 (cp + cn * (t - 1) - cp) / cn = t
              rw [min_eq_right hFt_ge_cp, max_eq_right (by nlinarith)]
              field_simp [hcp_ne, hcn_ne]; ring
            have hcl_t : stpClamp t (1 / cp) 1 = 1 := by
              dsimp [stpClamp]; rw [min_eq_left htC, max_eq_right hinv_le1]
            have hSf : stpScaleFwd τ t = cn := by
              dsimp [stpScaleFwd]; change 2 / stpClamp t (1 / cp) 1 - cp = cn
              rw [hcl_t]; linarith
            have hcl_s : stpClamp (cp + cn * (t - 1)) 1 cp = cp := by
              dsimp [stpClamp]; rw [min_eq_left hFt_ge_cp, max_eq_right hcp_ge1]
            have hSi : stpScaleInv τ (cp + cn * (t - 1)) = 1 / cn := by
              dsimp [stpScaleInv]
              change stpClamp (cp + cn * (t - 1)) 1 cp /
                (cp * (2 - stpClamp (cp + cn * (t - 1)) 1 cp)) = 1 / cn
              rw [hcl_s, show 2 - cp = cn by linarith]
              field_simp [hcp_ne, hcn_ne]
            rw [hFt]
            refine ⟨by linarith, hFt_le2, hGt, by linarith, ?_, ?_⟩
            · rw [hSf, min_eq_right (by linarith), min_eq_right (by linarith)]; linarith
            · rw [hSi, hSf]; field_simp [hcn_ne]
      · intro s hs0 hs2
        rcases le_total s 1 with hsA | hsA'
        · have hs_le_cp : s ≤ cp := le_trans hsA hcp_ge1
          have hGs : stpMerG τ s = s / cp := by
            dsimp [stpMerG]
            change min s cp / cp + max 0 (s - cp) / cn = s / cp
            rw [min_eq_left hs_le_cp, max_eq_left (by linarith)]; ring
          have hGs_nn : 0 ≤ s / cp := div_nonneg hs0 (le_of_lt hcp_pos)
          have hGs_le : s / cp ≤ 1 / cp := div_le_div_of_nonneg_right hsA (le_of_lt hcp_pos)
          have hGs_le1 : s / cp ≤ 1 := le_trans hGs_le hinv_le1
          have hFs : stpMerF τ (s / cp) = s := by
            dsimp [stpMerF]
            rw [min_eq_left hGs_le1, max_eq_right (by linarith : s / cp - 1 ≤ 0)]
            change cp * (s / cp) + cn * 0 = s
            field_simp [hcp_ne]; ring
          have hcl_s : stpClamp s 1 cp = 1 := by
            dsimp [stpClamp]; rw [min_eq_right hs_le_cp, max_eq_left hsA]
          have hSi : stpScaleInv τ s = 1 / cp := by
            dsimp [stpScaleInv]
            change stpClamp s 1 cp / (cp * (2 - stpClamp s 1 cp)) = 1 / cp
            rw [hcl_s]; field_simp [hcp_ne]; ring
          have hcl_t : stpClamp (s / cp) (1 / cp) 1 = 1 / cp := by
            dsimp [stpClamp]; rw [min_eq_right hGs_le1, max_eq_left hGs_le]
          have hSf : stpScaleFwd τ (s / cp) = cp := by
            dsimp [stpScaleFwd]; change 2 / stpClamp (s / cp) (1 / cp) 1 - cp = cp
            rw [hcl_t]; field_simp [hcp_ne]; ring
          rw [hGs]
          refine ⟨hGs_nn, by linarith, hFs, by linarith, ?_, ?_⟩
          · rw [hSi, min_eq_left (by linarith), min_eq_left (by linarith)]; ring
          · rw [hSf, hSi]; field_simp [hcp_ne]
        · rcases le_total s cp with hsB | hsC
          · have hs_pos : 0 < s := lt_of_lt_of_le one_pos hsA'
            have hs_ne : s ≠ 0 := ne_of_gt hs_pos
            have h2s_pos : 0 < 2 - s := by linarith
            have h2s_ne : 2 - s ≠ 0 := ne_of_gt h2s_pos
            have hGs : stpMerG τ s = s / cp := by
              dsimp [stpMerG]
              change min s cp / cp + max 0 (s - cp) / cn = s / cp
              rw [min_eq_left hsB, max_eq_left (by linarith)]; ring
            have hGs_ge : 1 / cp ≤ s / cp := div_le_div_of_nonneg_right hsA' (le_of_lt hcp_pos)
            have hGs_le1 : s / cp ≤ 1 := (div_le_one hcp_pos).mpr hsB
            have hFs : stpMerF τ (s / cp) = s := by
              dsimp [stpMerF]
              rw [min_eq_left hGs_le1, max_eq_right (by linarith : s / cp - 1 ≤ 0)]
              change cp * (s / cp) + cn * 0 = s
              field_simp [hcp_ne]; ring
            have hcl_s : stpClamp s 1 cp = s := by
              dsimp [stpClamp]; rw [min_eq_right hsB, max_eq_right hsA']
            have hSi : stpScaleInv τ s = s / (cp * (2 - s)) := by
              dsimp [stpScaleInv]
              change stpClamp s 1 cp / (cp * (2 - stpClamp s 1 cp)) = s / (cp * (2 - s))
              rw [hcl_s]
            have hSi_pos : 0 < stpScaleInv τ s := by
              rw [hSi]; exact div_pos hs_pos (mul_pos hcp_pos h2s_pos)
            have hcl_t : stpClamp (s / cp) (1 / cp) 1 = s / cp := by
              dsimp [stpClamp]; rw [min_eq_right hGs_le1, max_eq_right hGs_ge]
            have hSf : stpScaleFwd τ (s / cp) = cp * (2 - s) / s := by
              dsimp [stpScaleFwd]
              change 2 / stpClamp (s / cp) (1 / cp) 1 - cp = cp * (2 - s) / s
              rw [hcl_t]; field_simp [hcp_ne, hs_ne]
            rw [hGs]
            refine ⟨by positivity, by linarith, hFs, hSi_pos, ?_, ?_⟩
            · rw [hSi, min_eq_right (by linarith), min_eq_left (by linarith)]
              field_simp [hcp_ne, h2s_ne]
            · rw [hSf, hSi]; field_simp [hcp_ne, hs_ne, h2s_ne]
          · have hGs : stpMerG τ s = 1 + (s - cp) / cn := by
              dsimp [stpMerG]
              change min s cp / cp + max 0 (s - cp) / cn = 1 + (s - cp) / cn
              rw [min_eq_right hsC, max_eq_right (by linarith)]
              field_simp [hcp_ne, hcn_ne]
            have hGs_ge1 : 1 ≤ 1 + (s - cp) / cn := by
              linarith [div_nonneg (by linarith : 0 ≤ s - cp) (le_of_lt hcn_pos)]
            have hGs_le2 : 1 + (s - cp) / cn ≤ 2 := by
              have : (s - cp) / cn ≤ 1 := (div_le_one hcn_pos).mpr (by linarith)
              linarith
            have hFs : stpMerF τ (1 + (s - cp) / cn) = s := by
              dsimp [stpMerF]
              rw [min_eq_right hGs_ge1, max_eq_left (by linarith : 0 ≤ (1 + (s - cp) / cn) - 1)]
              change cp * 1 + cn * ((1 + (s - cp) / cn) - 1) = s
              field_simp [hcn_ne]; ring
            have hcl_s : stpClamp s 1 cp = cp := by
              dsimp [stpClamp]; rw [min_eq_left hsC, max_eq_right hcp_ge1]
            have hSi : stpScaleInv τ s = 1 / cn := by
              dsimp [stpScaleInv]
              change stpClamp s 1 cp / (cp * (2 - stpClamp s 1 cp)) = 1 / cn
              rw [hcl_s, show 2 - cp = cn by linarith]
              field_simp [hcp_ne, hcn_ne]
            have hcl_t : stpClamp (1 + (s - cp) / cn) (1 / cp) 1 = 1 := by
              dsimp [stpClamp]; rw [min_eq_left hGs_ge1, max_eq_right hinv_le1]
            have hSf : stpScaleFwd τ (1 + (s - cp) / cn) = cn := by
              dsimp [stpScaleFwd]
              change 2 / stpClamp (1 + (s - cp) / cn) (1 / cp) 1 - cp = cn
              rw [hcl_t]; linarith
            rw [hGs]
            refine ⟨by linarith, hGs_le2, hFs, by rw [hSi]; positivity, ?_, ?_⟩
            · rw [hSi, min_eq_right (by linarith), min_eq_right (by linarith)]
              field_simp [hcn_ne]; linarith
            · rw [hSf, hSi]; field_simp [hcn_ne]
    have hBeta_props : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
        (∀ l : Fin 4 → ℝ, IsBdry4 l →
          IsBdry4 (stpBetaFwd τ l) ∧ stpBetaInv τ (stpBetaFwd τ l) = l) ∧
        (∀ lp : Fin 4 → ℝ, IsBdry4 lp →
          IsBdry4 (stpBetaInv τ lp) ∧ stpBetaFwd τ (stpBetaInv τ lp) = lp) := by
      intro τ hτ0 hτ1
      obtain ⟨hF, hG⟩ := hMerFG τ hτ0 hτ1
      constructor
      · intro l hl
        obtain ⟨ht0, ht2, hd0, hd1, hd2, hdmin, hdsum, hl_eq⟩ := hBdryDecomp l hl
        set m := stpMin3 l
        set t := 1 - l 3 + 3 * m
        obtain ⟨hFt0, hFt2, hGFt, hSf_pos, hSf_sum, hSiSf⟩ := hF t ht0 ht2
        set sf := stpScaleFwd τ t
        have hsf_nn : 0 ≤ sf := le_of_lt hSf_pos
        have hd_min' : min (sf * (l 0 - m)) (min (sf * (l 1 - m)) (sf * (l 2 - m))) = 0 := by
          rw [← mul_min_of_nonneg _ _ hsf_nn, ← mul_min_of_nonneg _ _ hsf_nn, hdmin, mul_zero]
        have hd_sum' : sf * (l 0 - m) + sf * (l 1 - m) + sf * (l 2 - m) =
            min (stpMerF τ t) (2 - stpMerF τ t) := by
          calc sf * (l 0 - m) + sf * (l 1 - m) + sf * (l 2 - m)
              = sf * ((l 0 - m) + (l 1 - m) + (l 2 - m)) := by ring
            _ = sf * min t (2 - t) := by rw [hdsum]
            _ = min (stpMerF τ t) (2 - stpMerF τ t) := hSf_sum
        obtain ⟨hB_bdry, hB_m, hB_d0, hB_d1, hB_d2, hB_t⟩ :=
          hBdryBuild_props (stpMerF τ t) (sf * (l 0 - m)) (sf * (l 1 - m)) (sf * (l 2 - m))
            hFt0 hFt2 (mul_nonneg hsf_nn hd0) (mul_nonneg hsf_nn hd1) (mul_nonneg hsf_nn hd2)
            hd_min' hd_sum'
        refine ⟨hB_bdry, ?_⟩
        change stpBetaInv τ (stpBdryBuild (stpMerF τ t) (sf * (l 0 - m)) (sf * (l 1 - m)) (sf * (l 2 - m))) = l
        dsimp only [stpBetaInv]
        rw [hB_t, hGFt, hB_d0, hB_d1, hB_d2]
        have hmul0 : stpScaleInv τ (stpMerF τ t) * (sf * (l 0 - m)) = l 0 - m := by
          calc stpScaleInv τ (stpMerF τ t) * (sf * (l 0 - m))
              = (stpScaleInv τ (stpMerF τ t) * sf) * (l 0 - m) := by ring
            _ = 1 * (l 0 - m) := by rw [hSiSf]
            _ = l 0 - m := one_mul _
        have hmul1 : stpScaleInv τ (stpMerF τ t) * (sf * (l 1 - m)) = l 1 - m := by
          calc stpScaleInv τ (stpMerF τ t) * (sf * (l 1 - m))
              = (stpScaleInv τ (stpMerF τ t) * sf) * (l 1 - m) := by ring
            _ = 1 * (l 1 - m) := by rw [hSiSf]
            _ = l 1 - m := one_mul _
        have hmul2 : stpScaleInv τ (stpMerF τ t) * (sf * (l 2 - m)) = l 2 - m := by
          calc stpScaleInv τ (stpMerF τ t) * (sf * (l 2 - m))
              = (stpScaleInv τ (stpMerF τ t) * sf) * (l 2 - m) := by ring
            _ = 1 * (l 2 - m) := by rw [hSiSf]
            _ = l 2 - m := one_mul _
        rw [hmul0, hmul1, hmul2, hl_eq]
      · intro lp hlp
        obtain ⟨hs0, hs2, hd0, hd1, hd2, hdmin, hdsum, hlp_eq⟩ := hBdryDecomp lp hlp
        set mp := stpMin3 lp
        set s := 1 - lp 3 + 3 * mp
        obtain ⟨hGs0, hGs2, hFGs, hSi_pos, hSi_sum, hSfSi⟩ := hG s hs0 hs2
        set si := stpScaleInv τ s
        have hsi_nn : 0 ≤ si := le_of_lt hSi_pos
        have hd_min' : min (si * (lp 0 - mp)) (min (si * (lp 1 - mp)) (si * (lp 2 - mp))) = 0 := by
          rw [← mul_min_of_nonneg _ _ hsi_nn, ← mul_min_of_nonneg _ _ hsi_nn, hdmin, mul_zero]
        have hd_sum' : si * (lp 0 - mp) + si * (lp 1 - mp) + si * (lp 2 - mp) =
            min (stpMerG τ s) (2 - stpMerG τ s) := by
          calc si * (lp 0 - mp) + si * (lp 1 - mp) + si * (lp 2 - mp)
              = si * ((lp 0 - mp) + (lp 1 - mp) + (lp 2 - mp)) := by ring
            _ = si * min s (2 - s) := by rw [hdsum]
            _ = min (stpMerG τ s) (2 - stpMerG τ s) := hSi_sum
        obtain ⟨hB_bdry, hB_m, hB_d0, hB_d1, hB_d2, hB_t⟩ :=
          hBdryBuild_props (stpMerG τ s) (si * (lp 0 - mp)) (si * (lp 1 - mp)) (si * (lp 2 - mp))
            hGs0 hGs2 (mul_nonneg hsi_nn hd0) (mul_nonneg hsi_nn hd1) (mul_nonneg hsi_nn hd2)
            hd_min' hd_sum'
        refine ⟨hB_bdry, ?_⟩
        change stpBetaFwd τ (stpBdryBuild (stpMerG τ s) (si * (lp 0 - mp)) (si * (lp 1 - mp)) (si * (lp 2 - mp))) = lp
        dsimp only [stpBetaFwd]
        rw [hB_t, hFGs, hB_d0, hB_d1, hB_d2]
        have hmul0 : stpScaleFwd τ (stpMerG τ s) * (si * (lp 0 - mp)) = lp 0 - mp := by
          calc stpScaleFwd τ (stpMerG τ s) * (si * (lp 0 - mp))
              = (stpScaleFwd τ (stpMerG τ s) * si) * (lp 0 - mp) := by ring
            _ = 1 * (lp 0 - mp) := by rw [hSfSi]
            _ = lp 0 - mp := one_mul _
        have hmul1 : stpScaleFwd τ (stpMerG τ s) * (si * (lp 1 - mp)) = lp 1 - mp := by
          calc stpScaleFwd τ (stpMerG τ s) * (si * (lp 1 - mp))
              = (stpScaleFwd τ (stpMerG τ s) * si) * (lp 1 - mp) := by ring
            _ = 1 * (lp 1 - mp) := by rw [hSfSi]
            _ = lp 1 - mp := one_mul _
        have hmul2 : stpScaleFwd τ (stpMerG τ s) * (si * (lp 2 - mp)) = lp 2 - mp := by
          calc stpScaleFwd τ (stpMerG τ s) * (si * (lp 2 - mp))
              = (stpScaleFwd τ (stpMerG τ s) * si) * (lp 2 - mp) := by ring
            _ = 1 * (lp 2 - mp) := by rw [hSfSi]
            _ = lp 2 - mp := one_mul _
        rw [hmul0, hmul1, hmul2, hlp_eq]
    have hBeta_zero : ∀ l : Fin 4 → ℝ, IsBdry4 l →
        stpBetaFwd 0 l = l ∧ stpBetaInv 0 l = l := by
      intro l hl
      obtain ⟨ht0, ht2, _, _, _, _, _, hl_eq⟩ := hBdryDecomp l hl
      set m := stpMin3 l
      set t := 1 - l 3 + 3 * m
      have hF0 : stpMerF 0 t = t := by
        dsimp [stpMerF]; norm_num
        rcases le_total t 1 with h | h
        · rw [min_eq_left h, max_eq_right (by linarith)]; ring
        · rw [min_eq_right h, max_eq_left (by linarith)]; ring
      have hG0 : stpMerG 0 t = t := by
        dsimp [stpMerG]; norm_num
        rcases le_total t 1 with h | h
        · rw [min_eq_left h, max_eq_left (by linarith)]; ring
        · rw [min_eq_right h, max_eq_right (by linarith)]; ring
      have hSf0 : stpScaleFwd 0 t = 1 := by dsimp [stpScaleFwd, stpClamp]; norm_num
      have hSi0 : stpScaleInv 0 t = 1 := by dsimp [stpScaleInv, stpClamp]; norm_num
      constructor
      · dsimp only [stpBetaFwd]
        change stpBdryBuild (stpMerF 0 t) (stpScaleFwd 0 t * (l 0 - m))
          (stpScaleFwd 0 t * (l 1 - m)) (stpScaleFwd 0 t * (l 2 - m)) = l
        rw [hF0, hSf0, one_mul, one_mul, one_mul, hl_eq]
      · dsimp only [stpBetaInv]
        change stpBdryBuild (stpMerG 0 t) (stpScaleInv 0 t * (l 0 - m))
          (stpScaleInv 0 t * (l 1 - m)) (stpScaleInv 0 t * (l 2 - m)) = l
        rw [hG0, hSi0, one_mul, one_mul, one_mul, hl_eq]
    have hMin4_affine : ∀ (a b : ℝ) (l : Fin 4 → ℝ), 0 ≤ b →
        stpMin4 (fun j => a + b * l j) = a + b * stpMin4 l := by
      intro a b l hb
      dsimp [stpMin4, stpMin3]
      have hadd : ∀ x y : ℝ, min (a + x) (a + y) = a + min x y := by
        intro x y
        rcases le_total x y with h | h
        · rw [min_eq_left h, min_eq_left (by linarith)]
        · rw [min_eq_right h, min_eq_right (by linarith)]
      rw [hadd, hadd, hadd,
          ← mul_min_of_nonneg _ _ hb, ← mul_min_of_nonneg _ _ hb, ← mul_min_of_nonneg _ _ hb]
    have hPi_bdry : ∀ l : Fin 4 → ℝ,
        (∑ j : Fin 4, l j = 1) → 0 ≤ stpMin4 l → 0 < 1 - 4 * stpMin4 l →
        let ρ := 1 - 4 * stpMin4 l
        IsBdry4 (fun j => 1 / 4 + (l j - 1 / 4) / ρ) := by
      intro l hsum hm4_nn hρ_pos
      dsimp only
      set ρ := 1 - 4 * stpMin4 l
      have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
      have hm4_le : ∀ j : Fin 4, stpMin4 l ≤ l j := by
        intro j
        fin_cases j
        · exact le_trans (min_le_left _ _) (min_le_left _ _)
        · exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
        · exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
        · exact min_le_right _ _
      refine ⟨?_, ?_, ?_⟩
      · intro j
        dsimp only
        have hj := hm4_le j
        have hnum : 0 ≤ ρ / 4 + (l j - 1 / 4) := by dsimp [ρ]; linarith
        have hdiv : 0 ≤ (ρ / 4 + (l j - 1 / 4)) / ρ := div_nonneg hnum (le_of_lt hρ_pos)
        have heq : 1 / 4 + (l j - 1 / 4) / ρ = (ρ / 4 + (l j - 1 / 4)) / ρ := by
          field_simp [hρ_ne]
        rw [heq]; exact hdiv
      · rw [Fin.sum_univ_four] at hsum ⊢
        field_simp [hρ_ne]; linarith
      · have heq : (fun j => 1 / 4 + (l j - 1 / 4) / ρ) =
            (fun j => (1 / 4 - (1 / 4) / ρ) + (1 / ρ) * l j) := by ext j; ring
        rw [heq, hMin4_affine _ _ l (by positivity)]
        field_simp [hρ_ne]; dsimp [ρ]; ring
    have hCont_lam : ∀ j : Fin 4, Continuous (fun v : R3 => stpLam v j) := by
      intro j
      fin_cases j
      · exact ((continuous_const.sub (hCont_coord 0)).sub (hCont_coord 1)).sub (hCont_coord 2)
      · exact hCont_coord 0
      · exact hCont_coord 1
      · exact hCont_coord 2
    have hCont_min3 : ∀ {F : R3 → Fin 4 → ℝ}, (∀ j, Continuous (fun v => F v j)) →
        Continuous (fun v => stpMin3 (F v)) :=
      fun hF => (hF 0).min ((hF 1).min (hF 2))
    have hCont_min4 : Continuous (fun v : R3 => stpMin4 (stpLam v)) :=
      (hCont_min3 hCont_lam).min (hCont_lam 3)
    have hCont_rho : Continuous (fun v : R3 => 1 - 4 * stpMin4 (stpLam v)) :=
      continuous_const.sub (continuous_const.mul hCont_min4)
    let r_fn : R3 → ℝ := fun v => max (1 - 4 * stpMin4 (stpLam v)) (1 / 2)
    let τ_fn : R3 → ℝ := fun v => stpClamp (2 * (1 - 4 * stpMin4 (stpLam v)) - 1) 0 1
    let pi_fn : R3 → Fin 4 → ℝ := fun v j => 1 / 4 + (stpLam v j - 1 / 4) / r_fn v
    have hCont_r : Continuous r_fn := hCont_rho.max continuous_const
    have hr_ne : ∀ v : R3, r_fn v ≠ 0 := fun v => ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
    have hCont_tau : Continuous τ_fn :=
      continuous_const.max (continuous_const.min ((continuous_const.mul hCont_rho).sub continuous_const))
    have htau_bounds : ∀ v : R3, 0 ≤ τ_fn v ∧ τ_fn v ≤ 1 :=
      fun _ => ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 _)⟩
    have hCont_pi : ∀ j : Fin 4, Continuous (fun v : R3 => pi_fn v j) :=
      fun j => continuous_const.add (((hCont_lam j).sub continuous_const).div hCont_r hr_ne)
    let elseFwd : R3 → R3 := fun v =>
      stpUnlam (fun j => (1 - r_fn v) * (1 / 4) + r_fn v * stpBetaFwd (τ_fn v) (pi_fn v) j)
    let elseInv : R3 → R3 := fun v =>
      stpUnlam (fun j => (1 - r_fn v) * (1 / 4) + r_fn v * stpBetaInv (τ_fn v) (pi_fn v) j)
    have hCont_elseFwd : Continuous elseFwd := by
      have hm_c : Continuous (fun v => stpMin3 (pi_fn v)) := hCont_min3 hCont_pi
      have ht_c : Continuous (fun v => 1 - pi_fn v 3 + 3 * stpMin3 (pi_fn v)) :=
        (continuous_const.sub (hCont_pi 3)).add (continuous_const.mul hm_c)
      have hcp_c : Continuous (fun v => 1 + τ_fn v / 2) :=
        continuous_const.add (hCont_tau.div_const 2)
      have hcn_c : Continuous (fun v => 1 - τ_fn v / 2) :=
        continuous_const.sub (hCont_tau.div_const 2)
      have hcp_ne : ∀ v : R3, 1 + τ_fn v / 2 ≠ 0 := fun v => by linarith [(htau_bounds v).1]
      have htcl_c : Continuous (fun v => stpClamp (1 - pi_fn v 3 + 3 * stpMin3 (pi_fn v))
          (1 / (1 + τ_fn v / 2)) 1) :=
        (continuous_const.div hcp_c hcp_ne).max (continuous_const.min ht_c)
      have htcl_ne : ∀ v : R3, stpClamp (1 - pi_fn v 3 + 3 * stpMin3 (pi_fn v))
          (1 / (1 + τ_fn v / 2)) 1 ≠ 0 := by
        intro v
        have hpos : 0 < 1 / (1 + τ_fn v / 2) := div_pos one_pos (by linarith [(htau_bounds v).1])
        exact ne_of_gt (lt_of_lt_of_le hpos (le_max_left _ _))
      have hsf_c : Continuous (fun v => stpScaleFwd (τ_fn v) (1 - pi_fn v 3 + 3 * stpMin3 (pi_fn v))) :=
        (continuous_const.div htcl_c htcl_ne).sub hcp_c
      have hFt_c : Continuous (fun v => stpMerF (τ_fn v) (1 - pi_fn v 3 + 3 * stpMin3 (pi_fn v))) :=
        (hcp_c.mul (ht_c.min continuous_const)).add
          (hcn_c.mul ((ht_c.sub continuous_const).max continuous_const))
      have hbm_c : Continuous (fun v => max 0 (stpMerF (τ_fn v) (1 - pi_fn v 3 + 3 * stpMin3 (pi_fn v)) - 1) / 3) :=
        (continuous_const.max (hFt_c.sub continuous_const)).div_const 3
      have hbl3_c : Continuous (fun v => max 0 (1 - stpMerF (τ_fn v) (1 - pi_fn v 3 + 3 * stpMin3 (pi_fn v)))) :=
        continuous_const.max (continuous_const.sub hFt_c)
      have hb_coord : ∀ j : Fin 4, Continuous (fun v => stpBetaFwd (τ_fn v) (pi_fn v) j) := by
        intro j
        fin_cases j
        · exact hbm_c.add (hsf_c.mul ((hCont_pi 0).sub hm_c))
        · exact hbm_c.add (hsf_c.mul ((hCont_pi 1).sub hm_c))
        · exact hbm_c.add (hsf_c.mul ((hCont_pi 2).sub hm_c))
        · exact hbl3_c
      have hout : ∀ j : Fin 4, Continuous (fun v =>
          (1 - r_fn v) * (1 / 4) + r_fn v * stpBetaFwd (τ_fn v) (pi_fn v) j) :=
        fun j => ((continuous_const.sub hCont_r).mul continuous_const).add (hCont_r.mul (hb_coord j))
      exact hCont_mkR3 (hout 1) (hout 2) (hout 3)
    have hCont_elseInv : Continuous elseInv := by
      have hm_c : Continuous (fun v => stpMin3 (pi_fn v)) := hCont_min3 hCont_pi
      have hs_c : Continuous (fun v => 1 - pi_fn v 3 + 3 * stpMin3 (pi_fn v)) :=
        (continuous_const.sub (hCont_pi 3)).add (continuous_const.mul hm_c)
      have hcp_c : Continuous (fun v => 1 + τ_fn v / 2) :=
        continuous_const.add (hCont_tau.div_const 2)
      have hcn_c : Continuous (fun v => 1 - τ_fn v / 2) :=
        continuous_const.sub (hCont_tau.div_const 2)
      have hcp_ne : ∀ v : R3, 1 + τ_fn v / 2 ≠ 0 := fun v => by linarith [(htau_bounds v).1]
      have hcn_ne : ∀ v : R3, 1 - τ_fn v / 2 ≠ 0 := fun v => by linarith [(htau_bounds v).2]
      have hscl_c : Continuous (fun v => stpClamp (1 - pi_fn v 3 + 3 * stpMin3 (pi_fn v))
          1 (1 + τ_fn v / 2)) :=
        continuous_const.max (hcp_c.min hs_c)
      have hden_c : Continuous (fun v => (1 + τ_fn v / 2) *
          (2 - stpClamp (1 - pi_fn v 3 + 3 * stpMin3 (pi_fn v)) 1 (1 + τ_fn v / 2))) :=
        hcp_c.mul (continuous_const.sub hscl_c)
      have hden_ne : ∀ v : R3, (1 + τ_fn v / 2) *
          (2 - stpClamp (1 - pi_fn v 3 + 3 * stpMin3 (pi_fn v)) 1 (1 + τ_fn v / 2)) ≠ 0 := by
        intro v
        have hcp_pos : 0 < 1 + τ_fn v / 2 := by linarith [(htau_bounds v).1]
        have hscl_le : stpClamp (1 - pi_fn v 3 + 3 * stpMin3 (pi_fn v)) 1 (1 + τ_fn v / 2) ≤ 3 / 2 := by
          dsimp [stpClamp]
          exact max_le (by norm_num) (le_trans (min_le_left _ _) (by linarith [(htau_bounds v).2]))
        exact ne_of_gt (mul_pos hcp_pos (by linarith))
      have hsi_c : Continuous (fun v => stpScaleInv (τ_fn v) (1 - pi_fn v 3 + 3 * stpMin3 (pi_fn v))) :=
        hscl_c.div hden_c hden_ne
      have hGs_c : Continuous (fun v => stpMerG (τ_fn v) (1 - pi_fn v 3 + 3 * stpMin3 (pi_fn v))) :=
        ((hs_c.min hcp_c).div hcp_c hcp_ne).add
          ((continuous_const.max (hs_c.sub hcp_c)).div hcn_c hcn_ne)
      have hbm_c : Continuous (fun v => max 0 (stpMerG (τ_fn v) (1 - pi_fn v 3 + 3 * stpMin3 (pi_fn v)) - 1) / 3) :=
        (continuous_const.max (hGs_c.sub continuous_const)).div_const 3
      have hbl3_c : Continuous (fun v => max 0 (1 - stpMerG (τ_fn v) (1 - pi_fn v 3 + 3 * stpMin3 (pi_fn v)))) :=
        continuous_const.max (continuous_const.sub hGs_c)
      have hb_coord : ∀ j : Fin 4, Continuous (fun v => stpBetaInv (τ_fn v) (pi_fn v) j) := by
        intro j
        fin_cases j
        · exact hbm_c.add (hsi_c.mul ((hCont_pi 0).sub hm_c))
        · exact hbm_c.add (hsi_c.mul ((hCont_pi 1).sub hm_c))
        · exact hbm_c.add (hsi_c.mul ((hCont_pi 2).sub hm_c))
        · exact hbl3_c
      have hout : ∀ j : Fin 4, Continuous (fun v =>
          (1 - r_fn v) * (1 / 4) + r_fn v * stpBetaInv (τ_fn v) (pi_fn v) j) :=
        fun j => ((continuous_const.sub hCont_r).mul continuous_const).add (hCont_r.mul (hb_coord j))
      exact hCont_mkR3 (hout 1) (hout 2) (hout 3)
    have hSeamEq : ∀ v : R3, 1 - 4 * stpMin4 (stpLam v) = 1 / 2 →
        elseFwd v = v ∧ elseInv v = v := by
      intro v hρ
      have hm4 : stpMin4 (stpLam v) = 1 / 8 := by linarith
      have hr : r_fn v = 1 / 2 := by dsimp [r_fn]; rw [hρ, max_self]
      have hτ : τ_fn v = 0 := by dsimp [τ_fn, stpClamp]; rw [hρ]; norm_num
      have hpi_bdry : IsBdry4 (pi_fn v) := by
        have hbd := hPi_bdry (stpLam v) (hLam_sum v) (by linarith) (by linarith)
        simpa only [pi_fn, hr, hρ] using hbd
      obtain ⟨hbF0, hbI0⟩ := hBeta_zero (pi_fn v) hpi_bdry
      have hrec : (fun j => (1 - r_fn v) * (1 / 4) + r_fn v * pi_fn v j) = stpLam v := by
        ext j; dsimp [pi_fn]; rw [hr]; ring
      constructor
      · dsimp [elseFwd]; rw [hτ, hbF0, hrec, hUnlam_lam]
      · dsimp [elseInv]; rw [hτ, hbI0, hrec, hUnlam_lam]
    have hUnivSplit : (Set.univ : Set R3) =
        {v : R3 | 1 - 4 * stpMin4 (stpLam v) ≤ 1 / 2} ∪
        {v : R3 | 1 / 2 ≤ 1 - 4 * stpMin4 (stpLam v)} := by
      ext v
      simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff]
      exact le_total _ _
    have hCont_ThetaTet : Continuous stpThetaTet := by
      rw [← continuousOn_univ, hUnivSplit]
      refine ContinuousOn.union_of_isClosed ?_ ?_
        (isClosed_le hCont_rho continuous_const)
        (isClosed_le continuous_const hCont_rho)
      · refine continuous_id.continuousOn.congr (fun v hv => ?_)
        change 1 - 4 * stpMin4 (stpLam v) ≤ 1 / 2 at hv
        dsimp [stpThetaTet, stpThetaBary]
        rw [if_pos hv, hUnlam_lam]
      · refine hCont_elseFwd.continuousOn.congr (fun v hv => ?_)
        change 1 / 2 ≤ 1 - 4 * stpMin4 (stpLam v) at hv
        rcases lt_or_eq_of_le hv with hlt | heq
        · dsimp [stpThetaTet, stpThetaBary]
          rw [if_neg (not_le.mpr hlt)]
        · dsimp [stpThetaTet, stpThetaBary]
          rw [if_pos (le_of_eq heq.symm), hUnlam_lam, (hSeamEq v heq.symm).1]
    have hCont_ThetaTetInv : Continuous stpThetaTetInv := by
      rw [← continuousOn_univ, hUnivSplit]
      refine ContinuousOn.union_of_isClosed ?_ ?_
        (isClosed_le hCont_rho continuous_const)
        (isClosed_le continuous_const hCont_rho)
      · refine continuous_id.continuousOn.congr (fun v hv => ?_)
        change 1 - 4 * stpMin4 (stpLam v) ≤ 1 / 2 at hv
        dsimp [stpThetaTetInv, stpThetaBaryInv]
        rw [if_pos hv, hUnlam_lam]
      · refine hCont_elseInv.continuousOn.congr (fun v hv => ?_)
        change 1 / 2 ≤ 1 - 4 * stpMin4 (stpLam v) at hv
        rcases lt_or_eq_of_le hv with hlt | heq
        · dsimp [stpThetaTetInv, stpThetaBaryInv]
          rw [if_neg (not_le.mpr hlt)]
        · dsimp [stpThetaTetInv, stpThetaBaryInv]
          rw [if_pos (le_of_eq heq.symm), hUnlam_lam, (hSeamEq v heq.symm).2]
    have hMin4_le_quarter : ∀ l : Fin 4 → ℝ, ∑ j : Fin 4, l j = 1 → stpMin4 l ≤ 1 / 4 := by
      intro l hsum
      rw [Fin.sum_univ_four] at hsum
      have h0 : stpMin4 l ≤ l 0 := le_trans (min_le_left _ _) (min_le_left _ _)
      have h1 : stpMin4 l ≤ l 1 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      have h2 : stpMin4 l ≤ l 2 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      have h3 : stpMin4 l ≤ l 3 := min_le_right _ _
      linarith
    have hThetaBary_props : ∀ l : Fin 4 → ℝ,
        0 ≤ stpMin4 l → ∑ j : Fin 4, l j = 1 →
        (∑ j : Fin 4, stpThetaBary l j = 1) ∧
        stpMin4 (stpThetaBary l) = stpMin4 l ∧
        stpThetaBaryInv (stpThetaBary l) = l ∧
        (∑ j : Fin 4, stpThetaBaryInv l j = 1) ∧
        stpMin4 (stpThetaBaryInv l) = stpMin4 l ∧
        stpThetaBary (stpThetaBaryInv l) = l := by
      intro l hm4_nn hsum
      have hm4_le : stpMin4 l ≤ 1 / 4 := hMin4_le_quarter l hsum
      set ρ := 1 - 4 * stpMin4 l
      have hρ_le1 : ρ ≤ 1 := by dsimp [ρ]; linarith
      by_cases hρ_half : ρ ≤ 1 / 2
      · have hF : stpThetaBary l = l := by dsimp [stpThetaBary]; exact if_pos hρ_half
        have hI : stpThetaBaryInv l = l := by dsimp [stpThetaBaryInv]; exact if_pos hρ_half
        simp only [hF, hI]
        exact ⟨hsum, trivial, trivial, hsum, trivial, trivial⟩
      · have hρ_gt : 1 / 2 < ρ := not_le.mp hρ_half
        have hρ_pos : 0 < ρ := by linarith
        have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
        have hr : max (1 - 4 * stpMin4 l) (1 / 2) = ρ := max_eq_left (le_of_lt hρ_gt)
        set τ := stpClamp (2 * ρ - 1) 0 1
        have hτ0 : 0 ≤ τ := le_max_left 0 _
        have hτ1 : τ ≤ 1 := max_le (by norm_num) (min_le_left 1 _)
        let pi_l : Fin 4 → ℝ := fun j => 1 / 4 + (l j - 1 / 4) / ρ
        have hpi_bdry : IsBdry4 pi_l := hPi_bdry l hsum hm4_nn hρ_pos
        obtain ⟨hbF_all, hbI_all⟩ := hBeta_props τ hτ0 hτ1
        obtain ⟨⟨hbF_nn, hbF_sum, hbF_m4⟩, hInv_bF⟩ := hbF_all pi_l hpi_bdry
        obtain ⟨⟨hbI_nn, hbI_sum, hbI_m4⟩, hFwd_bI⟩ := hbI_all pi_l hpi_bdry
        have hF_eq : stpThetaBary l = fun j => (1 - ρ) * (1 / 4) + ρ * stpBetaFwd τ pi_l j := by
          dsimp only [stpThetaBary]
          rw [if_neg hρ_half, hr]
        have hI_eq : stpThetaBaryInv l = fun j => (1 - ρ) * (1 / 4) + ρ * stpBetaInv τ pi_l j := by
          dsimp only [stpThetaBaryInv]
          rw [if_neg hρ_half, hr]
        have hF_sum : ∑ j : Fin 4, stpThetaBary l j = 1 := by
          rw [hF_eq, Fin.sum_univ_four]
          rw [Fin.sum_univ_four] at hbF_sum
          nlinarith
        have hI_sum : ∑ j : Fin 4, stpThetaBaryInv l j = 1 := by
          rw [hI_eq, Fin.sum_univ_four]
          rw [Fin.sum_univ_four] at hbI_sum
          nlinarith
        have hF_m4 : stpMin4 (stpThetaBary l) = stpMin4 l := by
          rw [hF_eq, hMin4_affine _ _ _ (le_of_lt hρ_pos), hbF_m4]
          dsimp [ρ]; ring
        have hI_m4 : stpMin4 (stpThetaBaryInv l) = stpMin4 l := by
          rw [hI_eq, hMin4_affine _ _ _ (le_of_lt hρ_pos), hbI_m4]
          dsimp [ρ]; ring
        have hIF : stpThetaBaryInv (stpThetaBary l) = l := by
          dsimp only [stpThetaBaryInv]
          rw [hF_m4, if_neg hρ_half, hr]
          have hpi_back : (fun j => 1 / 4 + (stpThetaBary l j - 1 / 4) / ρ) = stpBetaFwd τ pi_l := by
            ext j; rw [hF_eq]; field_simp [hρ_ne]; ring
          change (fun j => (1 - ρ) * (1 / 4) + ρ *
            stpBetaInv τ (fun j => 1 / 4 + (stpThetaBary l j - 1 / 4) / ρ) j) = l
          rw [hpi_back, hInv_bF]
          ext j; dsimp [pi_l]; field_simp [hρ_ne]; ring
        have hFI : stpThetaBary (stpThetaBaryInv l) = l := by
          dsimp only [stpThetaBary]
          rw [hI_m4, if_neg hρ_half, hr]
          have hpi_back : (fun j => 1 / 4 + (stpThetaBaryInv l j - 1 / 4) / ρ) = stpBetaInv τ pi_l := by
            ext j; rw [hI_eq]; field_simp [hρ_ne]; ring
          change (fun j => (1 - ρ) * (1 / 4) + ρ *
            stpBetaFwd τ (fun j => 1 / 4 + (stpThetaBaryInv l j - 1 / 4) / ρ) j) = l
          rw [hpi_back, hFwd_bI]
          ext j; dsimp [pi_l]; field_simp [hρ_ne]; ring
        exact ⟨hF_sum, hF_m4, hIF, hI_sum, hI_m4, hFI⟩
    have hMaps_fwd : Set.MapsTo stpThetaTet stdTetSet3 stdTetSet3 := by
      intro v hv
      rw [hStdTet_iff] at hv ⊢
      obtain ⟨hsum, hm4, _, _, _, _⟩ := hThetaBary_props (stpLam v) hv (hLam_sum v)
      dsimp [stpThetaTet]; rw [hLam_unlam _ hsum, hm4]; exact hv
    have hMaps_inv : Set.MapsTo stpThetaTetInv stdTetSet3 stdTetSet3 := by
      intro v hv
      rw [hStdTet_iff] at hv ⊢
      obtain ⟨_, _, _, hsum, hm4, _⟩ := hThetaBary_props (stpLam v) hv (hLam_sum v)
      dsimp [stpThetaTetInv]; rw [hLam_unlam _ hsum, hm4]; exact hv
    have hLeft_tet : ∀ v ∈ stdTetSet3, stpThetaTetInv (stpThetaTet v) = v := by
      intro v hv
      rw [hStdTet_iff] at hv
      obtain ⟨hsum, _, hIF, _, _, _⟩ := hThetaBary_props (stpLam v) hv (hLam_sum v)
      dsimp [stpThetaTet, stpThetaTetInv]
      rw [hLam_unlam _ hsum, hIF, hUnlam_lam]
    have hRight_tet : ∀ w ∈ stdTetSet3, stpThetaTet (stpThetaTetInv w) = w := by
      intro w hw
      rw [hStdTet_iff] at hw
      obtain ⟨_, _, _, hsum, _, hFI⟩ := hThetaBary_props (stpLam w) hw (hLam_sum w)
      dsimp [stpThetaTet, stpThetaTetInv]
      rw [hLam_unlam _ hsum, hFI, hUnlam_lam]
    have hBdry_img : stpThetaTet '' (stdTetSet3 \ wtOpenTet3) = stdTetSet3 \ wtOpenTet3 := by
      ext w
      constructor
      · rintro ⟨v, ⟨hv_std, hv_not_open⟩, rfl⟩
        rw [hStdTet_iff] at hv_std
        rw [hOpenTet_iff] at hv_not_open
        obtain ⟨hsum, hm4, _, _, _, _⟩ := hThetaBary_props (stpLam v) hv_std (hLam_sum v)
        refine ⟨hMaps_fwd ((hStdTet_iff v).mpr hv_std), ?_⟩
        rw [hOpenTet_iff]; dsimp [stpThetaTet]; rw [hLam_unlam _ hsum, hm4]
        exact hv_not_open
      · rintro ⟨hw_std, hw_not_open⟩
        refine ⟨stpThetaTetInv w, ⟨hMaps_inv hw_std, ?_⟩, hRight_tet w hw_std⟩
        rw [hStdTet_iff] at hw_std
        rw [hOpenTet_iff] at hw_not_open ⊢
        obtain ⟨_, _, _, hsum, hm4, _⟩ := hThetaBary_props (stpLam w) hw_std (hLam_sum w)
        dsimp [stpThetaTetInv]; rw [hLam_unlam _ hsum, hm4]
        exact hw_not_open
    have hCore_id : ∀ v : R3, 1 / 8 ≤ 1 - v 0 - v 1 - v 2 → 1 / 8 ≤ v 0 → 1 / 8 ≤ v 1 → 1 / 8 ≤ v 2 →
        stpThetaTet v = v := by
      intro v h0 h1 h2 h3
      have hm4 : 1 / 8 ≤ stpMin4 (stpLam v) := by
        dsimp [stpMin4, stpMin3, stpLam]
        exact le_min (le_min h0 (le_min h1 h2)) h3
      have hρ : 1 - 4 * stpMin4 (stpLam v) ≤ 1 / 2 := by linarith
      dsimp [stpThetaTet, stpThetaBary]
      rw [if_pos hρ, hUnlam_lam]
    have hBot_face : ∀ u₀ u₁ : ℝ, 0 ≤ u₀ → 0 ≤ u₁ → u₀ + u₁ ≤ 1 →
        stpThetaTet (BraidClosure.mkR3 u₀ u₁ 0) =
          BraidClosure.mkR3 (1 / 6 + u₀ / 2) (1 / 6 + u₁ / 2) 0 := by
      intro u₀ u₁ hu0 hu1 hu01
      set v := BraidClosure.mkR3 u₀ u₁ 0
      have hv0 : v 0 = u₀ := rfl
      have hv1 : v 1 = u₁ := rfl
      have hv2 : v 2 = 0 := rfl
      have hl0 : stpLam v 0 = 1 - u₀ - u₁ := by simp [stpLam, hv0, hv1, hv2]
      have hl1 : stpLam v 1 = u₀ := by simp [stpLam, hv0]
      have hl2 : stpLam v 2 = u₁ := by simp [stpLam, hv1]
      have hl3 : stpLam v 3 = 0 := by simp [stpLam, hv2]
      have hm_nn : 0 ≤ stpMin3 (stpLam v) := by
        dsimp [stpMin3]; rw [hl0, hl1, hl2]
        exact le_min (by linarith) (le_min hu0 hu1)
      have hm4 : stpMin4 (stpLam v) = 0 := by
        dsimp [stpMin4]; rw [hl3]; exact min_eq_right hm_nn
      have hρ : 1 - 4 * stpMin4 (stpLam v) = 1 := by rw [hm4]; norm_num
      have hnot : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
      have hr : max (1 : ℝ) (1 / 2) = 1 := by norm_num
      have hτ : stpClamp (2 * (1 : ℝ) - 1) 0 1 = 1 := by dsimp [stpClamp]; norm_num
      have hpi : (fun j => 1 / 4 + (stpLam v j - 1 / 4) / (1 : ℝ)) = stpLam v := by ext j; ring
      dsimp [stpThetaTet, stpThetaBary]
      rw [hρ, if_neg hnot]
      simp only [hr, hτ, hpi]
      set m := stpMin3 (stpLam v)
      have ht : 1 - stpLam v 3 + 3 * m = 1 + 3 * m := by rw [hl3]; ring
      have ht_ge1 : 1 ≤ 1 + 3 * m := by linarith
      have hFt : stpMerF 1 (1 + 3 * m) = 3 / 2 + (3 / 2) * m := by
        dsimp [stpMerF]
        rw [min_eq_right ht_ge1, max_eq_left (by linarith : 0 ≤ (1 + 3 * m) - 1)]
        ring
      have hSf : stpScaleFwd 1 (1 + 3 * m) = 1 / 2 := by
        dsimp [stpScaleFwd, stpClamp]
        rw [min_eq_left ht_ge1, max_eq_right (by norm_num : (1 / (1 + 1 / 2) : ℝ) ≤ 1)]
        norm_num
      have hb : ∀ j : Fin 4, (1 - (1 : ℝ)) * (1 / 4) + 1 * stpBetaFwd 1 (stpLam v) j =
          stpBetaFwd 1 (stpLam v) j := fun j => by ring
      simp only [hb]
      dsimp [stpBetaFwd, stpUnlam]
      rw [ht, hFt, hSf]
      have hmax1 : max (0 : ℝ) (3 / 2 + 3 / 2 * m - 1) = 1 / 2 + 3 / 2 * m := by
        have : 3 / 2 + 3 / 2 * m - 1 = 1 / 2 + 3 / 2 * m := by ring
        rw [this]; exact max_eq_right (by linarith)
      have hmax2 : max (0 : ℝ) (1 - (3 / 2 + 3 / 2 * m)) = 0 := max_eq_left (by linarith)
      dsimp [stpBdryBuild]
      rw [hmax1, hmax2, hl1, hl2]
      ext i
      fin_cases i
      · change (1 / 2 + 3 / 2 * m) / 3 + 1 / 2 * (u₀ - m) = 1 / 6 + u₀ / 2; ring
      · change (1 / 2 + 3 / 2 * m) / 3 + 1 / 2 * (u₁ - m) = 1 / 6 + u₁ / 2; ring
      · rfl
    exact ⟨hCont_ThetaTet, hCont_ThetaTetInv, hMaps_fwd, hMaps_inv,
      hLeft_tet, hRight_tet, hBdry_img, hCore_id, hBot_face⟩

  have hPart2 :
      let Δ_top := wtDeltaTop B₀ B₁ B₂
      let M_b0 := wtTabMid B₀ B₁ B₂ B₀
      let M_b1 := wtTabMid B₀ B₁ B₂ B₁
      let M_b2 := wtTabMid B₀ B₁ B₂ B₂
      let P_prism := stpPPrism B₀ B₁ B₂
      let R_star := stpRStar B₀ B₁ B₂
      let Ψ_prism := stpPsiPrism B₀ B₁ B₂
      let Ψ_prism_inv := stpPsiPrismInv B₀ B₁ B₂
      let D_prism_model := {u : R3 | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 + u 1 ≤ 1 ∧ 0 ≤ u 2 ∧ u 2 ≤ 1}
      (∀ y : R3, ∑ j : Fin 4, stpBaryFull B₀ B₁ B₂ y j = 1) ∧
      (∀ y : R3, let w := stpBaryFull B₀ B₁ B₂ y;
        w 0 • B₀ + w 1 • B₁ + w 2 • B₂ + w 3 • wtTabApex B₀ B₁ B₂ = y) ∧
      (∀ α₀ α₁ α₂ α₃ : ℝ, α₀ + α₁ + α₂ + α₃ = 1 →
        stpBaryFull B₀ B₁ B₂ (α₀ • B₀ + α₁ • B₁ + α₂ • B₂ + α₃ • wtTabApex B₀ B₁ B₂) =
          ![α₀, α₁, α₂, α₃]) ∧
      (∀ y : R3, y ∈ Δ_top ↔ (let w := stpBaryFull B₀ B₁ B₂ y;
        0 ≤ w 0 ∧ 0 ≤ w 1 ∧ 0 ≤ w 2 ∧ 1 / 2 ≤ w 3)) ∧
      (∀ y : R3, y ∈ interior Δ_top ↔ (let w := stpBaryFull B₀ B₁ B₂ y;
        0 < w 0 ∧ 0 < w 1 ∧ 0 < w 2 ∧ 1 / 2 < w 3)) ∧
      IsClosed Δ_top ∧
      IsClosed P_prism ∧
      IsClosed R_star ∧
      Δ_top ⊆ openCube3 (1 / 8) ∧
      Δ_top ∪ P_prism ∪ R_star = closedCube3 (1 / 8) ∧
      Δ_top ∩ P_prism = convexHull ℝ {M_b0, M_b1, M_b2} ∧
      P_prism ∩ (closedCube3 (1 / 8) \ openCube3 (1 / 8)) = convexHull ℝ {B₀, B₁, B₂} ∧
      R_star ∩ (closedCube3 (1 / 8) \ openCube3 (1 / 8)) =
        (closedCube3 (1 / 8) \ openCube3 (1 / 8)) \ wtRelOpenTri3 B₀ B₁ B₂ ∧
      Δ_top ∩ R_star = (Δ_top \ interior Δ_top) \ wtRelOpenTri3 M_b0 M_b1 M_b2 ∧
      P_prism ∩ R_star =
        {y : R3 | ∃ u ∈ D_prism_model, (u 0 = 0 ∨ u 1 = 0 ∨ u 0 + u 1 = 1) ∧ y = Ψ_prism u} ∧
      ContinuousOn Ψ_prism D_prism_model ∧
      ContinuousOn Ψ_prism_inv P_prism ∧
      Set.MapsTo Ψ_prism D_prism_model P_prism ∧
      Set.MapsTo Ψ_prism_inv P_prism D_prism_model ∧
      (∀ u ∈ D_prism_model, Ψ_prism_inv (Ψ_prism u) = u) ∧
      (∀ y ∈ P_prism, Ψ_prism (Ψ_prism_inv y) = y) ∧
      (∀ u ∈ D_prism_model, u 2 = 0 →
        Ψ_prism u = (1 - u 0 - u 1) • B₀ + u 0 • B₁ + u 1 • B₂) ∧
      (∀ u ∈ D_prism_model, u 2 = 1 →
        Ψ_prism u = (1 - u 0 - u 1) • M_b0 + u 0 • M_b1 + u 1 • M_b2) := by
    intro Δ_top M_b0 M_b1 M_b2 P_prism R_star Ψ_prism Ψ_prism_inv D_prism_model
    obtain ⟨⟨hB0_0, hB0_1, hB0_2⟩, ⟨hB1_0, hB1_1, hB1_2⟩, ⟨hB2_0, hB2_1, hB2_2⟩, hArea⟩ := hBase
    have hArea_ne : stpArea2 B₀ B₁ B₂ ≠ 0 := ne_of_gt hArea
    set q₀ := wtTabApex B₀ B₁ B₂
    have hq0_0_eq : q₀ 0 = (B₀ 0 + B₁ 0 + B₂ 0) / 3 := rfl
    have hq0_1_eq : q₀ 1 = (B₀ 1 + B₁ 1 + B₂ 1) / 3 := rfl
    have hq0_2 : q₀ 2 = -(1 / 16 : ℝ) := rfl
    have hq0_0 : |q₀ 0| < 1 / 8 := by
      rw [hq0_0_eq]
      rcases abs_lt.mp hB0_0 with ⟨a0, b0⟩
      rcases abs_lt.mp hB1_0 with ⟨a1, b1⟩
      rcases abs_lt.mp hB2_0 with ⟨a2, b2⟩
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hq0_1 : |q₀ 1| < 1 / 8 := by
      rw [hq0_1_eq]
      rcases abs_lt.mp hB0_1 with ⟨a0, b0⟩
      rcases abs_lt.mp hB1_1 with ⟨a1, b1⟩
      rcases abs_lt.mp hB2_1 with ⟨a2, b2⟩
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hCont_mkR3 : ∀ {f g h : R3 → ℝ},
        ContinuousOn f P_prism → ContinuousOn g P_prism → ContinuousOn h P_prism →
        ContinuousOn (fun x => BraidClosure.mkR3 (f x) (g x) (h x)) P_prism := by
      intro f g h hf hg hh
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn
        (continuousOn_pi.mpr fun i => ?_)
      fin_cases i <;> simpa using ‹_›
    have hv4_0 : ∀ a b c d : ℝ, (![a, b, c, d] : Fin 4 → ℝ) 0 = a := fun _ _ _ _ => rfl
    have hv4_1 : ∀ a b c d : ℝ, (![a, b, c, d] : Fin 4 → ℝ) 1 = b := fun _ _ _ _ => rfl
    have hv4_2 : ∀ a b c d : ℝ, (![a, b, c, d] : Fin 4 → ℝ) 2 = c := fun _ _ _ _ => rfl
    have hv4_3 : ∀ a b c d : ℝ, (![a, b, c, d] : Fin 4 → ℝ) 3 = d := fun _ _ _ _ => rfl
    have hBary_apply : ∀ (y : R3) (j : Fin 4),
        stpBaryFull B₀ B₁ B₂ y j = stpBaryLin B₀ B₁ B₂ y j + stpBaryZero B₀ B₁ B₂ j :=
      fun _ _ => rfl
    have hCont_w : ∀ j : Fin 4, Continuous (fun y : R3 => stpBaryFull B₀ B₁ B₂ y j) := by
      have hCont_l3 : Continuous (fun y : R3 => 16 * y 2) :=
        continuous_const.mul (hCont_coord 2)
      have hCont_qx : Continuous (fun y : R3 => y 0 - (16 * y 2) * (q₀ 0 - B₀ 0)) :=
        (hCont_coord 0).sub (hCont_l3.mul continuous_const)
      have hCont_qy : Continuous (fun y : R3 => y 1 - (16 * y 2) * (q₀ 1 - B₀ 1)) :=
        (hCont_coord 1).sub (hCont_l3.mul continuous_const)
      have hCont_l1 : Continuous (fun y : R3 => stpBaryLin B₀ B₁ B₂ y 1) :=
        ((hCont_qx.mul continuous_const).sub (hCont_qy.mul continuous_const)).div_const _
      have hCont_l2 : Continuous (fun y : R3 => stpBaryLin B₀ B₁ B₂ y 2) :=
        ((continuous_const.mul hCont_qy).sub (continuous_const.mul hCont_qx)).div_const _
      intro j
      have hlin : Continuous (fun y : R3 => stpBaryLin B₀ B₁ B₂ y j) := by
        fin_cases j
        · exact ((hCont_l1.neg).sub hCont_l2).sub hCont_l3
        · exact hCont_l1
        · exact hCont_l2
        · exact hCont_l3
      exact hlin.add continuous_const
    have hW_sum : ∀ y : R3, ∑ j : Fin 4, stpBaryFull B₀ B₁ B₂ y j = 1 := by
      intro y
      rw [Fin.sum_univ_four]
      simp only [hBary_apply, stpBaryLin, stpBaryZero, LinearMap.coe_mk, AddHom.coe_mk,
        hv4_0, hv4_1, hv4_2, hv4_3]
      ring
    have hW_3 : ∀ y : R3, stpBaryFull B₀ B₁ B₂ y 3 = 16 * y 2 + 2 := by
      intro y
      simp only [hBary_apply, stpBaryLin, stpBaryZero, LinearMap.coe_mk, AddHom.coe_mk, hv4_3]
    have hW_recons : ∀ y : R3,
        let w := stpBaryFull B₀ B₁ B₂ y
        w 0 • B₀ + w 1 • B₁ + w 2 • B₂ + w 3 • q₀ = y := by
      intro y
      set w := stpBaryFull B₀ B₁ B₂ y
      have hsum := hW_sum y
      rw [Fin.sum_univ_four] at hsum
      have hw0 : w 0 = 1 - w 1 - w 2 - w 3 := by change stpBaryFull B₀ B₁ B₂ y 0 = _; linarith
      ext d
      fin_cases d
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue]
        rw [hw0]; dsimp only [w]
        simp only [hBary_apply, stpBaryLin, stpBaryZero, LinearMap.coe_mk, AddHom.coe_mk,
          hv4_1, hv4_2, hv4_3]
        field_simp [hArea_ne]; dsimp only [stpArea2]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
        rw [hw0]; dsimp only [w]
        simp only [hBary_apply, stpBaryLin, stpBaryZero, LinearMap.coe_mk, AddHom.coe_mk,
          hv4_1, hv4_2, hv4_3]
        field_simp [hArea_ne]; dsimp only [stpArea2]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.reduceFinMk, Fin.isValue]
        have hw3 : w 3 = 16 * y 2 + 2 := hW_3 y
        rw [hB0_2, hB1_2, hB2_2, hq0_2, hw0, hw3]; ring
    have hEval_B0 : stpBaryFull B₀ B₁ B₂ B₀ = ![1, 0, 0, 0] := by
      ext j
      fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          hBary_apply, stpBaryLin, stpBaryZero, LinearMap.coe_mk, AddHom.coe_mk,
          hv4_0, hv4_1, hv4_2, hv4_3, hB0_2]
      · field_simp [hArea_ne]; ring
      · field_simp [hArea_ne]; ring
      · field_simp [hArea_ne]; ring
      · ring
    have hEval_B1 : stpBaryFull B₀ B₁ B₂ B₁ = ![0, 1, 0, 0] := by
      ext j
      fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          hBary_apply, stpBaryLin, stpBaryZero, LinearMap.coe_mk, AddHom.coe_mk,
          hv4_0, hv4_1, hv4_2, hv4_3, hB1_2]
      · field_simp [hArea_ne]; dsimp only [stpArea2]; ring
      · field_simp [hArea_ne]; dsimp only [stpArea2]; ring
      · field_simp [hArea_ne]; dsimp only [stpArea2]; ring
      · ring
    have hEval_B2 : stpBaryFull B₀ B₁ B₂ B₂ = ![0, 0, 1, 0] := by
      ext j
      fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          hBary_apply, stpBaryLin, stpBaryZero, LinearMap.coe_mk, AddHom.coe_mk,
          hv4_0, hv4_1, hv4_2, hv4_3, hB2_2]
      · field_simp [hArea_ne]; dsimp only [stpArea2]; ring
      · field_simp [hArea_ne]; dsimp only [stpArea2]; ring
      · field_simp [hArea_ne]; dsimp only [stpArea2]; ring
      · ring
    have hEval_q0 : stpBaryFull B₀ B₁ B₂ q₀ = ![0, 0, 0, 1] := by
      ext j
      fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          hBary_apply, stpBaryLin, stpBaryZero, LinearMap.coe_mk, AddHom.coe_mk,
          hv4_0, hv4_1, hv4_2, hv4_3]
      · rw [show (wtTabApex B₀ B₁ B₂) 2 = -(1 / 16 : ℝ) from rfl]
        field_simp [hArea_ne]; ring
      · rw [show (wtTabApex B₀ B₁ B₂) 2 = -(1 / 16 : ℝ) from rfl]
        field_simp [hArea_ne]; ring
      · rw [show (wtTabApex B₀ B₁ B₂) 2 = -(1 / 16 : ℝ) from rfl]
        field_simp [hArea_ne]; ring
      · rw [hq0_2]; norm_num
    have hW_uniq : ∀ α₀ α₁ α₂ α₃ : ℝ, α₀ + α₁ + α₂ + α₃ = 1 →
        stpBaryFull B₀ B₁ B₂ (α₀ • B₀ + α₁ • B₁ + α₂ • B₂ + α₃ • q₀) = ![α₀, α₁, α₂, α₃] := by
      intro α₀ α₁ α₂ α₃ hsum
      ext j
      have hlin : stpBaryLin B₀ B₁ B₂ (α₀ • B₀ + α₁ • B₁ + α₂ • B₂ + α₃ • q₀) j =
          α₀ * stpBaryLin B₀ B₁ B₂ B₀ j + α₁ * stpBaryLin B₀ B₁ B₂ B₁ j +
          α₂ * stpBaryLin B₀ B₁ B₂ B₂ j + α₃ * stpBaryLin B₀ B₁ B₂ q₀ j := by
        simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have heq : stpBaryFull B₀ B₁ B₂ (α₀ • B₀ + α₁ • B₁ + α₂ • B₂ + α₃ • q₀) j =
          α₀ * stpBaryFull B₀ B₁ B₂ B₀ j + α₁ * stpBaryFull B₀ B₁ B₂ B₁ j +
          α₂ * stpBaryFull B₀ B₁ B₂ B₂ j + α₃ * stpBaryFull B₀ B₁ B₂ q₀ j := by
        simp only [hBary_apply]; rw [hlin]
        calc α₀ * stpBaryLin B₀ B₁ B₂ B₀ j + α₁ * stpBaryLin B₀ B₁ B₂ B₁ j +
              α₂ * stpBaryLin B₀ B₁ B₂ B₂ j + α₃ * stpBaryLin B₀ B₁ B₂ q₀ j +
              stpBaryZero B₀ B₁ B₂ j
            = α₀ * stpBaryLin B₀ B₁ B₂ B₀ j + α₁ * stpBaryLin B₀ B₁ B₂ B₁ j +
              α₂ * stpBaryLin B₀ B₁ B₂ B₂ j + α₃ * stpBaryLin B₀ B₁ B₂ q₀ j +
              (α₀ + α₁ + α₂ + α₃) * stpBaryZero B₀ B₁ B₂ j := by rw [hsum, one_mul]
          _ = _ := by ring
      rw [heq, hEval_B0, hEval_B1, hEval_B2, hEval_q0]
      fin_cases j <;> simp
    have hConv3 : ∀ P₀ P₁ P₂ : R3,
        convexHull ℝ ({P₀, P₁, P₂} : Set R3) =
        {x : R3 | ∃ a₀ a₁ a₂ : ℝ, 0 ≤ a₀ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧
          a₀ + a₁ + a₂ = 1 ∧ x = a₀ • P₀ + a₁ • P₁ + a₂ • P₂} := by
      intro P₀ P₁ P₂
      apply Set.Subset.antisymm
      · refine convexHull_min ?_ ?_
        · intro x hx
          rcases hx with rfl | rfl | rfl
          · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
          · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
          · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · rintro x ⟨a₀, a₁, a₂, ha0, ha1, ha2, hasum, rfl⟩
            y ⟨b₀, b₁, b₂, hb0, hb1, hb2, hbsum, rfl⟩ u v hu hv huv
          refine ⟨u * a₀ + v * b₀, u * a₁ + v * b₁, u * a₂ + v * b₂,
            by positivity, by positivity, by positivity, by nlinarith, ?_⟩
          ext d; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · rintro x ⟨a₀, a₁, a₂, ha0, ha1, ha2, hasum, rfl⟩
        have hC : Convex ℝ (convexHull ℝ ({P₀, P₁, P₂} : Set R3)) := convex_convexHull ℝ _
        have h0 : P₀ ∈ convexHull ℝ ({P₀, P₁, P₂} : Set R3) := subset_convexHull ℝ _ (by simp)
        have h1 : P₁ ∈ convexHull ℝ ({P₀, P₁, P₂} : Set R3) := subset_convexHull ℝ _ (by simp)
        have h2 : P₂ ∈ convexHull ℝ ({P₀, P₁, P₂} : Set R3) := subset_convexHull ℝ _ (by simp)
        rcases eq_or_lt_of_le (show 0 ≤ a₁ + a₂ by linarith) with hzero | hpos
        · have ha1_0 : a₁ = 0 := by linarith
          have ha2_0 : a₂ = 0 := by linarith
          have ha0_1 : a₀ = 1 := by linarith
          rw [ha0_1, ha1_0, ha2_0]; simpa using h0
        · have hs_ne : a₁ + a₂ ≠ 0 := ne_of_gt hpos
          let q : R3 := (a₁ / (a₁ + a₂)) • P₁ + (a₂ / (a₁ + a₂)) • P₂
          have hq : q ∈ convexHull ℝ ({P₀, P₁, P₂} : Set R3) :=
            hC h1 h2 (by positivity) (by positivity) (by field_simp [hs_ne])
          have heq : a₀ • P₀ + a₁ • P₁ + a₂ • P₂ = a₀ • P₀ + (a₁ + a₂) • q := by
            ext d; simp [q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            field_simp [hs_ne]; ring
          rw [heq]
          exact hC h0 hq ha0 (le_of_lt hpos) (by linarith)
    have hConv4 : ∀ P₀ P₁ P₂ P₃ : R3,
        convexHull ℝ ({P₀, P₁, P₂, P₃} : Set R3) =
        {x : R3 | ∃ a₀ a₁ a₂ a₃ : ℝ, 0 ≤ a₀ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧
          a₀ + a₁ + a₂ + a₃ = 1 ∧ x = a₀ • P₀ + a₁ • P₁ + a₂ • P₂ + a₃ • P₃} := by
      intro P₀ P₁ P₂ P₃
      apply Set.Subset.antisymm
      · refine convexHull_min ?_ ?_
        · intro x hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact ⟨1, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
          · exact ⟨0, 1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
          · exact ⟨0, 0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
          · exact ⟨0, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · rintro x ⟨a₀, a₁, a₂, a₃, ha0, ha1, ha2, ha3, hasum, rfl⟩
            y ⟨b₀, b₁, b₂, b₃, hb0, hb1, hb2, hb3, hbsum, rfl⟩ u v hu hv huv
          refine ⟨u * a₀ + v * b₀, u * a₁ + v * b₁, u * a₂ + v * b₂, u * a₃ + v * b₃,
            by positivity, by positivity, by positivity, by positivity, by nlinarith, ?_⟩
          ext d; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · rintro x ⟨a₀, a₁, a₂, a₃, ha0, ha1, ha2, ha3, hasum, rfl⟩
        have hC : Convex ℝ (convexHull ℝ ({P₀, P₁, P₂, P₃} : Set R3)) := convex_convexHull ℝ _
        have h3 : P₃ ∈ convexHull ℝ ({P₀, P₁, P₂, P₃} : Set R3) := subset_convexHull ℝ _ (by simp)
        rcases eq_or_lt_of_le (show 0 ≤ a₀ + a₁ + a₂ by linarith) with hzero | hpos
        · have ha0_0 : a₀ = 0 := by linarith
          have ha1_0 : a₁ = 0 := by linarith
          have ha2_0 : a₂ = 0 := by linarith
          have ha3_1 : a₃ = 1 := by linarith
          rw [ha0_0, ha1_0, ha2_0, ha3_1]; simpa using h3
        · have hs_ne : a₀ + a₁ + a₂ ≠ 0 := ne_of_gt hpos
          let s := a₀ + a₁ + a₂
          let q : R3 := (a₀ / s) • P₀ + (a₁ / s) • P₁ + (a₂ / s) • P₂
          have hq3 : q ∈ convexHull ℝ ({P₀, P₁, P₂} : Set R3) := by
            rw [hConv3]
            exact ⟨a₀ / s, a₁ / s, a₂ / s, by positivity, by positivity, by positivity,
              by dsimp [s]; field_simp [hs_ne], rfl⟩
          have hq4 : q ∈ convexHull ℝ ({P₀, P₁, P₂, P₃} : Set R3) :=
            convexHull_mono (by intro z hz; simp at hz ⊢; tauto) hq3
          have heq : a₀ • P₀ + a₁ • P₁ + a₂ • P₂ + a₃ • P₃ = s • q + a₃ • P₃ := by
            ext d; simp [q, s, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            field_simp [hs_ne]
          rw [heq]
          exact hC hq4 h3 (le_of_lt hpos) ha3 (by dsimp [s]; linarith)
    have hMid_comb : ∀ a₀ a₁ a₂ a₃ : ℝ,
        a₀ • M_b0 + a₁ • M_b1 + a₂ • M_b2 + a₃ • q₀ =
        (a₀ / 2) • B₀ + (a₁ / 2) • B₁ + (a₂ / 2) • B₂ + ((a₀ + a₁ + a₂) / 2 + a₃) • q₀ := by
      intro a₀ a₁ a₂ a₃; ext d; dsimp [M_b0, M_b1, M_b2, wtTabMid, q₀]
      ring
    have hDeltaTop_iff : ∀ y : R3, y ∈ Δ_top ↔
        (let w := stpBaryFull B₀ B₁ B₂ y; 0 ≤ w 0 ∧ 0 ≤ w 1 ∧ 0 ≤ w 2 ∧ 1 / 2 ≤ w 3) := by
      intro y
      dsimp only [Δ_top, wtDeltaTop]
      rw [hConv4]
      constructor
      · rintro ⟨a₀, a₁, a₂, a₃, ha0, ha1, ha2, ha3, hasum, rfl⟩
        change 0 ≤ _ ∧ _
        rw [show M_b0 = wtTabMid B₀ B₁ B₂ B₀ from rfl] at *
        have hcomb := hMid_comb a₀ a₁ a₂ a₃
        dsimp [M_b0, M_b1, M_b2, q₀] at hcomb
        rw [hcomb, hW_uniq (a₀ / 2) (a₁ / 2) (a₂ / 2) ((a₀ + a₁ + a₂) / 2 + a₃) (by linarith)]
        simp only [hv4_0, hv4_1, hv4_2, hv4_3]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · intro ⟨hw0, hw1, hw2, hw3⟩
        set w := stpBaryFull B₀ B₁ B₂ y
        have hsum := hW_sum y
        rw [Fin.sum_univ_four] at hsum
        refine ⟨2 * w 0, 2 * w 1, 2 * w 2, 2 * w 3 - 1,
          by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
        have hcomb := hMid_comb (2 * w 0) (2 * w 1) (2 * w 2) (2 * w 3 - 1)
        dsimp [M_b0, M_b1, M_b2, q₀] at hcomb
        rw [hcomb]
        have h3eq : (2 * w 0 + 2 * w 1 + 2 * w 2) / 2 + (2 * w 3 - 1) = w 3 := by linarith
        rw [show 2 * w 0 / 2 = w 0 by ring, show 2 * w 1 / 2 = w 1 by ring,
            show 2 * w 2 / 2 = w 2 by ring, h3eq]
        exact (hW_recons y).symm
    have hCdt_w : stpBaryFull B₀ B₁ B₂ (wtDeltaTopBary B₀ B₁ B₂) = ![1 / 8, 1 / 8, 1 / 8, 5 / 8] := by
      have heq : wtDeltaTopBary B₀ B₁ B₂ =
          (1 / 8 : ℝ) • B₀ + (1 / 8 : ℝ) • B₁ + (1 / 8 : ℝ) • B₂ + (5 / 8 : ℝ) • q₀ := by
        ext d; dsimp [wtDeltaTopBary, wtTabMid, q₀]
        ring
      rw [heq]; exact hW_uniq (1 / 8) (1 / 8) (1 / 8) (5 / 8) (by norm_num)
    have hIntDeltaTop_iff : ∀ y : R3, y ∈ interior Δ_top ↔
        (let w := stpBaryFull B₀ B₁ B₂ y; 0 < w 0 ∧ 0 < w 1 ∧ 0 < w 2 ∧ 1 / 2 < w 3) := by
      let O_dt : Set R3 := {y : R3 |
        0 < stpBaryFull B₀ B₁ B₂ y 0 ∧ 0 < stpBaryFull B₀ B₁ B₂ y 1 ∧
        0 < stpBaryFull B₀ B₁ B₂ y 2 ∧ 1 / 2 < stpBaryFull B₀ B₁ B₂ y 3}
      have hOpen_Odt : IsOpen O_dt :=
        (isOpen_lt continuous_const (hCont_w 0)).inter
          ((isOpen_lt continuous_const (hCont_w 1)).inter
            ((isOpen_lt continuous_const (hCont_w 2)).inter
              (isOpen_lt continuous_const (hCont_w 3))))
      have hSub_Odt : O_dt ⊆ Δ_top := fun y ⟨h0, h1, h2, h3⟩ =>
        (hDeltaTop_iff y).mpr ⟨le_of_lt h0, le_of_lt h1, le_of_lt h2, le_of_lt h3⟩
      intro y
      constructor
      · intro hy
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
        set c_dt := wtDeltaTopBary B₀ B₁ B₂
        set v := y - c_dt
        let δ : ℝ := ε / (2 * (‖v‖ + 1))
        have hδ_pos : 0 < δ := div_pos hε (by positivity)
        let y_δ : R3 := y + δ • v
        have hy_ball : y_δ ∈ Metric.ball y ε := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : y_δ - y = δ • v := add_sub_cancel_left y (δ • v)
          rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
          have hden : 0 < 2 * (‖v‖ + 1) := by positivity
          have hlt : ε * ‖v‖ < ε * (2 * (‖v‖ + 1)) := by nlinarith [norm_nonneg v]
          calc ε / (2 * (‖v‖ + 1)) * ‖v‖ = (ε * ‖v‖) / (2 * (‖v‖ + 1)) := by ring
            _ < ε := (div_lt_iff₀ hden).mpr (by linarith)
        have hy_dt : y_δ ∈ Δ_top := interior_subset (hball hy_ball)
        obtain ⟨hw0_d, hw1_d, hw2_d, hw3_d⟩ := (hDeltaTop_iff y_δ).mp hy_dt
        have hw_yd : ∀ j : Fin 4, stpBaryFull B₀ B₁ B₂ y_δ j =
            (1 + δ) * stpBaryFull B₀ B₁ B₂ y j - δ * stpBaryFull B₀ B₁ B₂ c_dt j := by
          intro j
          simp only [y_δ, v, hBary_apply, map_add, map_smul, map_sub,
            Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          ring
        have hcdt0 : stpBaryFull B₀ B₁ B₂ c_dt 0 = 1 / 8 := by rw [hCdt_w]; rfl
        have hcdt1 : stpBaryFull B₀ B₁ B₂ c_dt 1 = 1 / 8 := by rw [hCdt_w]; rfl
        have hcdt2 : stpBaryFull B₀ B₁ B₂ c_dt 2 = 1 / 8 := by rw [hCdt_w]; rfl
        have hcdt3 : stpBaryFull B₀ B₁ B₂ c_dt 3 = 5 / 8 := by rw [hCdt_w]; rfl
        rw [hw_yd 0, hcdt0] at hw0_d
        rw [hw_yd 1, hcdt1] at hw1_d
        rw [hw_yd 2, hcdt2] at hw2_d
        rw [hw_yd 3, hcdt3] at hw3_d
        refine ⟨?_, ?_, ?_, ?_⟩
        · by_contra hle; push_neg at hle; nlinarith
        · by_contra hle; push_neg at hle; nlinarith
        · by_contra hle; push_neg at hle; nlinarith
        · by_contra hle; push_neg at hle; nlinarith
      · intro h
        exact interior_maximal hSub_Odt hOpen_Odt h
    have hTetCube : ∀ y : R3,
        let w := stpBaryFull B₀ B₁ B₂ y
        0 ≤ w 0 → 0 ≤ w 1 → 0 ≤ w 2 → 0 ≤ w 3 →
        |y 0| < 1 / 8 ∧ |y 1| < 1 / 8 ∧ y ∈ closedCube3 (1 / 8) ∧
        (y ∈ openCube3 (1 / 8) ↔ 0 < w 3) := by
      intro y; dsimp only; intro hw0 hw1 hw2 hw3
      set w := stpBaryFull B₀ B₁ B₂ y
      have hsum := hW_sum y
      rw [Fin.sum_univ_four] at hsum
      have hrec := hW_recons y
      have hy0_eq : y 0 = w 0 * B₀ 0 + w 1 * B₁ 0 + w 2 * B₂ 0 + w 3 * q₀ 0 := by
        have := congrArg (fun x : R3 => x 0) hrec.symm
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
      have hy1_eq : y 1 = w 0 * B₀ 1 + w 1 * B₁ 1 + w 2 * B₂ 1 + w 3 * q₀ 1 := by
        have := congrArg (fun x : R3 => x 1) hrec.symm
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
      have hw3_eq : w 3 = 16 * y 2 + 2 := hW_3 y
      have hw3_le1 : w 3 ≤ 1 := by linarith
      have hStrictComb : ∀ {c₀ c₁ c₂ c₃ : ℝ},
          |c₀| < 1 / 8 → |c₁| < 1 / 8 → |c₂| < 1 / 8 → |c₃| < 1 / 8 →
          |w 0 * c₀ + w 1 * c₁ + w 2 * c₂ + w 3 * c₃| < 1 / 8 := by
        intro c₀ c₁ c₂ c₃ hc0 hc1 hc2 hc3
        rcases abs_lt.mp hc0 with ⟨l0, u0⟩
        rcases abs_lt.mp hc1 with ⟨l1, u1⟩
        rcases abs_lt.mp hc2 with ⟨l2, u2⟩
        rcases abs_lt.mp hc3 with ⟨l3, u3⟩
        have m0_lo := mul_le_mul_of_nonneg_left (le_of_lt l0) hw0
        have m0_hi := mul_le_mul_of_nonneg_left (le_of_lt u0) hw0
        have m1_lo := mul_le_mul_of_nonneg_left (le_of_lt l1) hw1
        have m1_hi := mul_le_mul_of_nonneg_left (le_of_lt u1) hw1
        have m2_lo := mul_le_mul_of_nonneg_left (le_of_lt l2) hw2
        have m2_hi := mul_le_mul_of_nonneg_left (le_of_lt u2) hw2
        have m3_lo := mul_le_mul_of_nonneg_left (le_of_lt l3) hw3
        have m3_hi := mul_le_mul_of_nonneg_left (le_of_lt u3) hw3
        have hpos_ex : 0 < w 0 ∨ 0 < w 1 ∨ 0 < w 2 ∨ 0 < w 3 := by
          by_contra hall; push_neg at hall; linarith
        apply abs_lt.mpr
        rcases hpos_ex with hp0 | hp1 | hp2 | hp3
        · exact ⟨by linarith [mul_lt_mul_of_pos_left l0 hp0],
                 by linarith [mul_lt_mul_of_pos_left u0 hp0]⟩
        · exact ⟨by linarith [mul_lt_mul_of_pos_left l1 hp1],
                 by linarith [mul_lt_mul_of_pos_left u1 hp1]⟩
        · exact ⟨by linarith [mul_lt_mul_of_pos_left l2 hp2],
                 by linarith [mul_lt_mul_of_pos_left u2 hp2]⟩
        · exact ⟨by linarith [mul_lt_mul_of_pos_left l3 hp3],
                 by linarith [mul_lt_mul_of_pos_left u3 hp3]⟩
      have hy0_lt : |y 0| < 1 / 8 := by rw [hy0_eq]; exact hStrictComb hB0_0 hB1_0 hB2_0 hq0_0
      have hy1_lt : |y 1| < 1 / 8 := by rw [hy1_eq]; exact hStrictComb hB0_1 hB1_1 hB2_1 hq0_1
      have hy2_lo : -(1 / 8 : ℝ) ≤ y 2 := by linarith
      have hy2_hi : y 2 < 1 / 8 := by linarith
      have hy2_abs : |y 2| ≤ 1 / 8 := abs_le.mpr ⟨hy2_lo, le_of_lt hy2_hi⟩
      have hy_cl : y ∈ closedCube3 (1 / 8) := by
        intro i; fin_cases i
        · exact le_of_lt hy0_lt
        · exact le_of_lt hy1_lt
        · exact hy2_abs
      refine ⟨hy0_lt, hy1_lt, hy_cl, ?_⟩
      constructor
      · intro ho; have h2 := abs_lt.mp (ho 2); linarith
      · intro hw3_pos i
        fin_cases i
        · exact hy0_lt
        · exact hy1_lt
        · change |y 2| < 1 / 8; exact abs_lt.mpr ⟨by linarith, hy2_hi⟩
    have hClosed_cube18 : IsClosed (closedCube3 (1 / 8)) := by
      have hEq : closedCube3 (1 / 8) = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1 / 8} := by
        ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    have hCl_Δtop : IsClosed Δ_top := by
      have hEq : Δ_top = {y : R3 | 0 ≤ stpBaryFull B₀ B₁ B₂ y 0 ∧ 0 ≤ stpBaryFull B₀ B₁ B₂ y 1 ∧
          0 ≤ stpBaryFull B₀ B₁ B₂ y 2 ∧ 1 / 2 ≤ stpBaryFull B₀ B₁ B₂ y 3} := by
        ext y; exact hDeltaTop_iff y
      rw [hEq]
      exact (isClosed_le continuous_const (hCont_w 0)).inter
        ((isClosed_le continuous_const (hCont_w 1)).inter
          ((isClosed_le continuous_const (hCont_w 2)).inter
            (isClosed_le continuous_const (hCont_w 3))))
    have hCl_Pprism : IsClosed P_prism :=
      (isClosed_le continuous_const (hCont_w 0)).inter
        ((isClosed_le continuous_const (hCont_w 1)).inter
          ((isClosed_le continuous_const (hCont_w 2)).inter
            ((isClosed_le continuous_const (hCont_w 3)).inter
              (isClosed_le (hCont_w 3) continuous_const))))
    have hCl_Rstar : IsClosed R_star :=
      hClosed_cube18.inter
        (isClosed_le ((hCont_w 0).min ((hCont_w 1).min (hCont_w 2))) continuous_const)
    have hΔtop_sub18 : Δ_top ⊆ openCube3 (1 / 8) := by
      intro y hy
      obtain ⟨hw0, hw1, hw2, hw3⟩ := (hDeltaTop_iff y).mp hy
      exact ((hTetCube y hw0 hw1 hw2 (by linarith)).2.2.2).mpr (by linarith)
    have hUnion_cube18 : Δ_top ∪ P_prism ∪ R_star = closedCube3 (1 / 8) := by
      ext y
      constructor
      · rintro ((hy | hy) | hy)
        · exact fun i => le_of_lt (hΔtop_sub18 hy i)
        · exact (hTetCube y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1).2.2.1
        · exact hy.1
      · intro hy
        have hy2 : -(1 / 8 : ℝ) ≤ y 2 := (abs_le.mp (hy 2)).1
        have hw3_nn : 0 ≤ stpBaryFull B₀ B₁ B₂ y 3 := by rw [hW_3 y]; linarith
        by_cases hmin : min (stpBaryFull B₀ B₁ B₂ y 0)
            (min (stpBaryFull B₀ B₁ B₂ y 1) (stpBaryFull B₀ B₁ B₂ y 2)) ≤ 0
        · exact Or.inr ⟨hy, hmin⟩
        · push_neg at hmin
          rw [lt_min_iff, lt_min_iff] at hmin
          rcases hmin with ⟨hw0, hw1, hw2⟩
          rcases le_total (stpBaryFull B₀ B₁ B₂ y 3) (1 / 2) with hle | hge
          · exact Or.inl (Or.inr ⟨le_of_lt hw0, le_of_lt hw1, le_of_lt hw2, hw3_nn, hle⟩)
          · exact Or.inl (Or.inl ((hDeltaTop_iff y).mpr ⟨le_of_lt hw0, le_of_lt hw1, le_of_lt hw2, hge⟩))
    have hInter_ΔP : Δ_top ∩ P_prism = convexHull ℝ {M_b0, M_b1, M_b2} := by
      rw [hConv3]
      ext y
      constructor
      · rintro ⟨hyD, hyP⟩
        obtain ⟨hw0, hw1, hw2, hw3_ge⟩ := (hDeltaTop_iff y).mp hyD
        have hw3_eq : stpBaryFull B₀ B₁ B₂ y 3 = 1 / 2 := le_antisymm hyP.2.2.2.2 hw3_ge
        have hsum := hW_sum y
        rw [Fin.sum_univ_four] at hsum
        set w := stpBaryFull B₀ B₁ B₂ y
        refine ⟨2 * w 0, 2 * w 1, 2 * w 2, by linarith, by linarith, by linarith, by linarith, ?_⟩
        have hcomb := hMid_comb (2 * w 0) (2 * w 1) (2 * w 2) 0
        simp only [zero_smul, add_zero] at hcomb
        rw [hcomb]
        have h3 : (2 * w 0 + 2 * w 1 + 2 * w 2) / 2 = w 3 := by linarith
        rw [show 2 * w 0 / 2 = w 0 by ring, show 2 * w 1 / 2 = w 1 by ring,
            show 2 * w 2 / 2 = w 2 by ring, h3]
        exact (hW_recons y).symm
      · rintro ⟨a₀, a₁, a₂, ha0, ha1, ha2, hasum, rfl⟩
        have hcomb := hMid_comb a₀ a₁ a₂ 0
        simp only [zero_smul, add_zero] at hcomb
        have hw_eq : stpBaryFull B₀ B₁ B₂ (a₀ • M_b0 + a₁ • M_b1 + a₂ • M_b2) =
            ![a₀ / 2, a₁ / 2, a₂ / 2, 1 / 2] := by
          rw [hcomb, show (a₀ + a₁ + a₂) / 2 = 1 / 2 by linarith]
          exact hW_uniq (a₀ / 2) (a₁ / 2) (a₂ / 2) (1 / 2) (by linarith)
        refine ⟨(hDeltaTop_iff _).mpr ?_, ?_⟩
        · dsimp only; rw [hw_eq]; simp only [hv4_0, hv4_1, hv4_2, hv4_3]
          exact ⟨by linarith, by linarith, by linarith, le_rfl⟩
        · dsimp [P_prism, stpPPrism]; rw [hw_eq]; simp only [hv4_0, hv4_1, hv4_2, hv4_3]
          exact ⟨by linarith, by linarith, by linarith, by norm_num, le_rfl⟩
    have hInter_Pbdry : P_prism ∩ (closedCube3 (1 / 8) \ openCube3 (1 / 8)) =
        convexHull ℝ {B₀, B₁, B₂} := by
      rw [hConv3]
      ext y
      constructor
      · rintro ⟨⟨hw0, hw1, hw2, hw3, _⟩, ⟨_, hnot_open⟩⟩
        have hw3_0 : stpBaryFull B₀ B₁ B₂ y 3 = 0 := by
          have hiff := (hTetCube y hw0 hw1 hw2 hw3).2.2.2
          by_contra hne
          exact hnot_open (hiff.mpr (lt_of_le_of_ne hw3 (Ne.symm hne)))
        have hsum := hW_sum y
        rw [Fin.sum_univ_four] at hsum
        set w := stpBaryFull B₀ B₁ B₂ y
        refine ⟨w 0, w 1, w 2, hw0, hw1, hw2, by linarith, ?_⟩
        have hrec : y = w 0 • B₀ + w 1 • B₁ + w 2 • B₂ + w 3 • q₀ := (hW_recons y).symm
        rw [hw3_0, zero_smul, add_zero] at hrec; exact hrec
      · rintro ⟨a₀, a₁, a₂, ha0, ha1, ha2, hasum, rfl⟩
        have hw_eq : stpBaryFull B₀ B₁ B₂ (a₀ • B₀ + a₁ • B₁ + a₂ • B₂) = ![a₀, a₁, a₂, 0] := by
          simpa using hW_uniq a₀ a₁ a₂ 0 (by linarith)
        have hp : a₀ • B₀ + a₁ • B₁ + a₂ • B₂ ∈ P_prism := by
          dsimp [P_prism, stpPPrism]; rw [hw_eq]; simp only [hv4_0, hv4_1, hv4_2, hv4_3]
          exact ⟨ha0, ha1, ha2, le_rfl, by norm_num⟩
        obtain ⟨_, _, hcl, hiff⟩ := hTetCube _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1
        refine ⟨hp, hcl, fun ho => ?_⟩
        have hpos := hiff.mp ho
        rw [hw_eq, hv4_3] at hpos; norm_num at hpos
    have hInter_Rbdry : R_star ∩ (closedCube3 (1 / 8) \ openCube3 (1 / 8)) =
        (closedCube3 (1 / 8) \ openCube3 (1 / 8)) \ wtRelOpenTri3 B₀ B₁ B₂ := by
      ext y
      constructor
      · rintro ⟨⟨_, hmin⟩, hbdry⟩
        refine ⟨hbdry, ?_⟩
        rintro ⟨α₀, α₁, α₂, hα0, hα1, hα2, hαsum, rfl⟩
        have hw_eq : stpBaryFull B₀ B₁ B₂ (α₀ • B₀ + α₁ • B₁ + α₂ • B₂) = ![α₀, α₁, α₂, 0] := by
          simpa using hW_uniq α₀ α₁ α₂ 0 (by linarith)
        rw [hw_eq] at hmin
        simp only [hv4_0, hv4_1, hv4_2] at hmin
        linarith [lt_min hα0 (lt_min hα1 hα2)]
      · rintro ⟨⟨hcl, hnot_open⟩, hnot_tri⟩
        refine ⟨⟨hcl, ?_⟩, ⟨hcl, hnot_open⟩⟩
        by_contra hgt; push_neg at hgt
        rw [lt_min_iff, lt_min_iff] at hgt
        rcases hgt with ⟨hw0, hw1, hw2⟩
        have hy2 : -(1 / 8 : ℝ) ≤ y 2 := (abs_le.mp (hcl 2)).1
        have hw3_nn : 0 ≤ stpBaryFull B₀ B₁ B₂ y 3 := by rw [hW_3 y]; linarith
        obtain ⟨_, _, _, hiff⟩ := hTetCube y (le_of_lt hw0) (le_of_lt hw1) (le_of_lt hw2) hw3_nn
        have hw3_0 : stpBaryFull B₀ B₁ B₂ y 3 = 0 := by
          by_contra hne
          exact hnot_open (hiff.mpr (lt_of_le_of_ne hw3_nn (Ne.symm hne)))
        have hsum := hW_sum y
        rw [Fin.sum_univ_four] at hsum
        set w := stpBaryFull B₀ B₁ B₂ y
        apply hnot_tri
        refine ⟨w 0, w 1, w 2, hw0, hw1, hw2, by linarith, ?_⟩
        have hrec : y = w 0 • B₀ + w 1 • B₁ + w 2 • B₂ + w 3 • q₀ := (hW_recons y).symm
        rw [hw3_0, zero_smul, add_zero] at hrec; exact hrec
    have hInter_ΔR : Δ_top ∩ R_star =
        (Δ_top \ interior Δ_top) \ wtRelOpenTri3 M_b0 M_b1 M_b2 := by
      ext y
      constructor
      · rintro ⟨hyD, ⟨_, hmin⟩⟩
        refine ⟨⟨hyD, ?_⟩, ?_⟩
        · intro hint
          obtain ⟨hw0, hw1, hw2, _⟩ := (hIntDeltaTop_iff y).mp hint
          linarith [lt_min hw0 (lt_min hw1 hw2)]
        · rintro ⟨α₀, α₁, α₂, hα0, hα1, hα2, hαsum, rfl⟩
          have hcomb := hMid_comb α₀ α₁ α₂ 0
          simp only [zero_smul, add_zero] at hcomb
          have hw_eq : stpBaryFull B₀ B₁ B₂ (α₀ • M_b0 + α₁ • M_b1 + α₂ • M_b2) =
              ![α₀ / 2, α₁ / 2, α₂ / 2, 1 / 2] := by
            rw [hcomb, show (α₀ + α₁ + α₂) / 2 = 1 / 2 by linarith]
            exact hW_uniq (α₀ / 2) (α₁ / 2) (α₂ / 2) (1 / 2) (by linarith)
          rw [hw_eq] at hmin
          simp only [hv4_0, hv4_1, hv4_2] at hmin
          have hgt : 0 < min (α₀ / 2) (min (α₁ / 2) (α₂ / 2)) :=
            lt_min (by linarith) (lt_min (by linarith) (by linarith))
          linarith
      · rintro ⟨⟨hyD, hnot_int⟩, hnot_tri⟩
        obtain ⟨hw0, hw1, hw2, hw3⟩ := (hDeltaTop_iff y).mp hyD
        have hcl : y ∈ closedCube3 (1 / 8) := fun i => le_of_lt (hΔtop_sub18 hyD i)
        refine ⟨hyD, ⟨hcl, ?_⟩⟩
        by_contra hgt; push_neg at hgt
        rw [lt_min_iff, lt_min_iff] at hgt
        rcases hgt with ⟨hw0_pos, hw1_pos, hw2_pos⟩
        rcases lt_or_eq_of_le hw3 with hw3_gt | hw3_eq
        · exact hnot_int ((hIntDeltaTop_iff y).mpr ⟨hw0_pos, hw1_pos, hw2_pos, hw3_gt⟩)
        · apply hnot_tri
          have hsum := hW_sum y
          rw [Fin.sum_univ_four] at hsum
          set w := stpBaryFull B₀ B₁ B₂ y
          refine ⟨2 * w 0, 2 * w 1, 2 * w 2, by linarith, by linarith, by linarith, by linarith, ?_⟩
          have hcomb := hMid_comb (2 * w 0) (2 * w 1) (2 * w 2) 0
          simp only [zero_smul, add_zero] at hcomb
          rw [hcomb, show (2 * w 0 + 2 * w 1 + 2 * w 2) / 2 = w 3 by linarith,
              show 2 * w 0 / 2 = w 0 by ring, show 2 * w 1 / 2 = w 1 by ring,
              show 2 * w 2 / 2 = w 2 by ring]
          exact (hW_recons y).symm
    have hPsiPrism_comb : ∀ u : R3,
        Ψ_prism u = ((1 - u 2 / 2) * (1 - u 0 - u 1)) • B₀ +
                    ((1 - u 2 / 2) * u 0) • B₁ +
                    ((1 - u 2 / 2) * u 1) • B₂ +
                    (u 2 / 2) • q₀ := by
      intro u; ext d; dsimp [Ψ_prism, stpPsiPrism, wtTabMid, q₀]
      ring
    have hPsiPrism_w : ∀ u : R3,
        stpBaryFull B₀ B₁ B₂ (Ψ_prism u) =
        ![(1 - u 2 / 2) * (1 - u 0 - u 1), (1 - u 2 / 2) * u 0, (1 - u 2 / 2) * u 1, u 2 / 2] := by
      intro u; rw [hPsiPrism_comb u]; exact hW_uniq _ _ _ _ (by ring)
    have hCont_Ψprism : ContinuousOn Ψ_prism D_prism_model := by
      have h0 := hCont_coord 0; have h1 := hCont_coord 1; have h2 := hCont_coord 2
      have hbot : Continuous (fun u : R3 => (1 - u 0 - u 1) • B₀ + u 0 • B₁ + u 1 • B₂) :=
        ((((continuous_const.sub h0).sub h1).smul continuous_const).add (h0.smul continuous_const)).add
          (h1.smul continuous_const)
      have htop : Continuous (fun u : R3 => (1 - u 0 - u 1) • M_b0 + u 0 • M_b1 + u 1 • M_b2) :=
        ((((continuous_const.sub h0).sub h1).smul continuous_const).add (h0.smul continuous_const)).add
          (h1.smul continuous_const)
      exact (((continuous_const.sub h2).smul hbot).add (h2.smul htop)).continuousOn
    have hCont_Ψprism_inv : ContinuousOn Ψ_prism_inv P_prism := by
      have hden_ne : ∀ y ∈ P_prism, 1 - stpBaryFull B₀ B₁ B₂ y 3 ≠ 0 := by
        intro y hy; linarith [hy.2.2.2.2]
      have hden_c : ContinuousOn (fun y : R3 => 1 - stpBaryFull B₀ B₁ B₂ y 3) P_prism :=
        (continuous_const.sub (hCont_w 3)).continuousOn
      exact hCont_mkR3
        ((hCont_w 1).continuousOn.div hden_c hden_ne)
        ((hCont_w 2).continuousOn.div hden_c hden_ne)
        (continuous_const.mul (hCont_w 3)).continuousOn
    have hMaps_Ψprism : Set.MapsTo Ψ_prism D_prism_model P_prism := by
      rintro u ⟨hu0, hu1, hu01, hu2_0, hu2_1⟩
      dsimp [P_prism, stpPPrism]; rw [hPsiPrism_w u]
      simp only [hv4_0, hv4_1, hv4_2, hv4_3]
      have h12 : 0 ≤ 1 - u 2 / 2 := by linarith
      exact ⟨mul_nonneg h12 (by linarith), mul_nonneg h12 hu0, mul_nonneg h12 hu1,
        by linarith, by linarith⟩
    have hMaps_Ψprism_inv : Set.MapsTo Ψ_prism_inv P_prism D_prism_model := by
      rintro y ⟨hw0, hw1, hw2, hw3, hw3_hi⟩
      set w := stpBaryFull B₀ B₁ B₂ y
      have hsum := hW_sum y
      rw [Fin.sum_univ_four] at hsum
      have hden_pos : 0 < 1 - w 3 := by linarith
      dsimp [D_prism_model, Ψ_prism_inv, stpPsiPrismInv]
      change 0 ≤ w 1 / (1 - w 3) ∧ 0 ≤ w 2 / (1 - w 3) ∧
        w 1 / (1 - w 3) + w 2 / (1 - w 3) ≤ 1 ∧ 0 ≤ 2 * w 3 ∧ 2 * w 3 ≤ 1
      refine ⟨div_nonneg hw1 (le_of_lt hden_pos), div_nonneg hw2 (le_of_lt hden_pos), ?_,
        by linarith, by linarith⟩
      rw [← add_div]; exact (div_le_one hden_pos).mpr (by linarith)
    have hLeft_Ψprism : ∀ u ∈ D_prism_model, Ψ_prism_inv (Ψ_prism u) = u := by
      rintro u ⟨_, _, _, _, hu2_1⟩
      have hden_ne : 1 - u 2 / 2 ≠ 0 := by linarith
      have h2_ne : 2 - u 2 ≠ 0 := by linarith
      dsimp [Ψ_prism_inv, stpPsiPrismInv]
      rw [hPsiPrism_w u]; simp only [hv4_1, hv4_2, hv4_3]
      ext i
      fin_cases i
      · change ((1 - u 2 / 2) * u 0) / (1 - u 2 / 2) = u 0; field_simp [hden_ne, h2_ne]
      · change ((1 - u 2 / 2) * u 1) / (1 - u 2 / 2) = u 1; field_simp [hden_ne, h2_ne]
      · change 2 * (u 2 / 2) = u 2; ring
    have hRight_Ψprism : ∀ y ∈ P_prism, Ψ_prism (Ψ_prism_inv y) = y := by
      rintro y ⟨hw0, hw1, hw2, hw3, hw3_hi⟩
      set w := stpBaryFull B₀ B₁ B₂ y
      have hsum := hW_sum y
      rw [Fin.sum_univ_four] at hsum
      have hden_ne : 1 - w 3 ≠ 0 := by linarith
      rw [hPsiPrism_comb (Ψ_prism_inv y)]
      have hu0 : (Ψ_prism_inv y) 0 = w 1 / (1 - w 3) := rfl
      have hu1 : (Ψ_prism_inv y) 1 = w 2 / (1 - w 3) := rfl
      have hu2 : (Ψ_prism_inv y) 2 = 2 * w 3 := rfl
      rw [hu0, hu1, hu2]
      have hc0 : (1 - 2 * w 3 / 2) * (1 - w 1 / (1 - w 3) - w 2 / (1 - w 3)) = w 0 := by
        field_simp [hden_ne]; linarith
      have hc1 : (1 - 2 * w 3 / 2) * (w 1 / (1 - w 3)) = w 1 := by field_simp [hden_ne]
      have hc2 : (1 - 2 * w 3 / 2) * (w 2 / (1 - w 3)) = w 2 := by field_simp [hden_ne]
      have hc3 : 2 * w 3 / 2 = w 3 := by ring
      rw [hc0, hc1, hc2, hc3]; exact hW_recons y
    have hΨprism_0 : ∀ u ∈ D_prism_model, u 2 = 0 →
        Ψ_prism u = (1 - u 0 - u 1) • B₀ + u 0 • B₁ + u 1 • B₂ := by
      intro u _ hu2; dsimp [Ψ_prism, stpPsiPrism]; rw [hu2]; simp
    have hΨprism_1 : ∀ u ∈ D_prism_model, u 2 = 1 →
        Ψ_prism u = (1 - u 0 - u 1) • M_b0 + u 0 • M_b1 + u 1 • M_b2 := by
      intro u _ hu2; dsimp [Ψ_prism, stpPsiPrism, M_b0, M_b1, M_b2]; rw [hu2]; simp
    have hInter_PR : P_prism ∩ R_star =
        {y : R3 | ∃ u ∈ D_prism_model, (u 0 = 0 ∨ u 1 = 0 ∨ u 0 + u 1 = 1) ∧ y = Ψ_prism u} := by
      ext y
      constructor
      · rintro ⟨hyP, ⟨_, hmin⟩⟩
        let u := Ψ_prism_inv y
        have hu_mem : u ∈ D_prism_model := hMaps_Ψprism_inv hyP
        have hy_eq : y = Ψ_prism u := (hRight_Ψprism y hyP).symm
        refine ⟨u, hu_mem, ?_, hy_eq⟩
        rw [hy_eq, hPsiPrism_w u] at hmin
        simp only [hv4_0, hv4_1, hv4_2] at hmin
        have hpos : 0 < 1 - u 2 / 2 := by linarith [hu_mem.2.2.2.2]
        by_contra hall; push_neg at hall
        rcases hall with ⟨hne0, hne1, hne01⟩
        have hu0_pos : 0 < u 0 := lt_of_le_of_ne hu_mem.1 (Ne.symm hne0)
        have hu1_pos : 0 < u 1 := lt_of_le_of_ne hu_mem.2.1 (Ne.symm hne1)
        have h101_pos : 0 < 1 - u 0 - u 1 := by
          have hlt : u 0 + u 1 < 1 := lt_of_le_of_ne hu_mem.2.2.1 hne01
          linarith
        have hgt : 0 < min ((1 - u 2 / 2) * (1 - u 0 - u 1))
            (min ((1 - u 2 / 2) * u 0) ((1 - u 2 / 2) * u 1)) :=
          lt_min (mul_pos hpos h101_pos) (lt_min (mul_pos hpos hu0_pos) (mul_pos hpos hu1_pos))
        linarith
      · rintro ⟨u, hu_mem, hside, rfl⟩
        have hyP : Ψ_prism u ∈ P_prism := hMaps_Ψprism hu_mem
        have hcl : Ψ_prism u ∈ closedCube3 (1 / 8) :=
          (hTetCube _ hyP.1 hyP.2.1 hyP.2.2.1 hyP.2.2.2.1).2.2.1
        refine ⟨hyP, hcl, ?_⟩
        rw [hPsiPrism_w u]; simp only [hv4_0, hv4_1, hv4_2]
        rcases hside with h0 | h1 | h01
        · rw [h0, mul_zero]; exact le_trans (min_le_right _ _) (min_le_left _ _)
        · rw [h1, mul_zero]; exact le_trans (min_le_right _ _) (min_le_right _ _)
        · have hsub : 1 - u 0 - u 1 = 0 := by linarith
          rw [hsub, mul_zero]; exact min_le_left _ _
    exact ⟨hW_sum, hW_recons, hW_uniq, hDeltaTop_iff, hIntDeltaTop_iff,
      hCl_Δtop, hCl_Pprism, hCl_Rstar, hΔtop_sub18, hUnion_cube18,
      hInter_ΔP, hInter_Pbdry, hInter_Rbdry, hInter_ΔR, hInter_PR,
      hCont_Ψprism, hCont_Ψprism_inv, hMaps_Ψprism, hMaps_Ψprism_inv,
      hLeft_Ψprism, hRight_Ψprism, hΨprism_0, hΨprism_1⟩

  have hPart3 :
      let R_star := stpRStar B₀ B₁ B₂
      let Ψ_star := stpPsiStar B₀ B₁ B₂
      let Ψ_star_inv := stpPsiStarInv B₀ B₁ B₂
      ContinuousOn Ψ_star (closedCube3 1) ∧
      ContinuousOn Ψ_star_inv R_star ∧
      Set.MapsTo Ψ_star (closedCube3 1) R_star ∧
      Set.MapsTo Ψ_star_inv R_star (closedCube3 1) ∧
      (∀ x ∈ closedCube3 1, Ψ_star_inv (Ψ_star x) = x) ∧
      (∀ y ∈ R_star, Ψ_star (Ψ_star_inv y) = y) ∧
      Ψ_star '' (closedCube3 1 \ openCube3 1) =
        {y : R3 | y ∈ R_star ∧
          (y ∉ openCube3 (1 / 8) ∨
           min (stpBaryFull B₀ B₁ B₂ y 0)
             (min (stpBaryFull B₀ B₁ B₂ y 1) (stpBaryFull B₀ B₁ B₂ y 2)) = 0)} := by
    intro R_star Ψ_star Ψ_star_inv
    have hW_uniq := hPart2.2.2.1
    obtain ⟨⟨hB0_0, hB0_1, hB0_2⟩, ⟨hB1_0, hB1_1, hB1_2⟩, ⟨hB2_0, hB2_1, hB2_2⟩, _⟩ := hBase
    have hv4_0 : ∀ a b c d : ℝ, (![a, b, c, d] : Fin 4 → ℝ) 0 = a := fun _ _ _ _ => rfl
    have hv4_1 : ∀ a b c d : ℝ, (![a, b, c, d] : Fin 4 → ℝ) 1 = b := fun _ _ _ _ => rfl
    have hv4_2 : ∀ a b c d : ℝ, (![a, b, c, d] : Fin 4 → ℝ) 2 = c := fun _ _ _ _ => rfl
    have hv4_3 : ∀ a b c d : ℝ, (![a, b, c, d] : Fin 4 → ℝ) 3 = d := fun _ _ _ _ => rfl
    set c_top := stpCTop B₀ B₁ B₂
    have hc0_eq : c_top 0 = (B₀ 0 + B₁ 0 + B₂ 0) / 3 := rfl
    have hc1_eq : c_top 1 = (B₀ 1 + B₁ 1 + B₂ 1) / 3 := rfl
    have hc2_eq : c_top 2 = (1 / 16 : ℝ) := rfl
    have hc_abs : ∀ i : Fin 3, |c_top i| < 1 / 8 := by
      intro i
      fin_cases i
      · change |(B₀ 0 + B₁ 0 + B₂ 0) / 3| < 1 / 8
        rcases abs_lt.mp hB0_0 with ⟨a0, b0⟩
        rcases abs_lt.mp hB1_0 with ⟨a1, b1⟩
        rcases abs_lt.mp hB2_0 with ⟨a2, b2⟩
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · change |(B₀ 1 + B₁ 1 + B₂ 1) / 3| < 1 / 8
        rcases abs_lt.mp hB0_1 with ⟨a0, b0⟩
        rcases abs_lt.mp hB1_1 with ⟨a1, b1⟩
        rcases abs_lt.mp hB2_1 with ⟨a2, b2⟩
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · change |(1 / 16 : ℝ)| < 1 / 8; norm_num
    have hd_pos : ∀ i : Fin 3, 0 < 1 / 8 - c_top i ∧ 1 / 8 - c_top i < 1 / 4 := by
      intro i; rcases abs_lt.mp (hc_abs i) with ⟨lo, hi⟩; exact ⟨by linarith, by linarith⟩
    have hd_neg : ∀ i : Fin 3, 0 < 1 / 8 + c_top i ∧ 1 / 8 + c_top i < 1 / 4 := by
      intro i; rcases abs_lt.mp (hc_abs i) with ⟨lo, hi⟩; exact ⟨by linarith, by linarith⟩
    have hCTop_comb : c_top =
        (-(2 / 3 : ℝ)) • B₀ + (-(2 / 3 : ℝ)) • B₁ + (-(2 / 3 : ℝ)) • B₂ +
        (3 : ℝ) • wtTabApex B₀ B₁ B₂ := by
      ext d
      fin_cases d
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue]
        rw [hc0_eq, show (wtTabApex B₀ B₁ B₂) 0 = (B₀ 0 + B₁ 0 + B₂ 0) / 3 from rfl]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
        rw [hc1_eq, show (wtTabApex B₀ B₁ B₂) 1 = (B₀ 1 + B₁ 1 + B₂ 1) / 3 from rfl]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.reduceFinMk, Fin.isValue]
        rw [hc2_eq, hB0_2, hB1_2, hB2_2, show (wtTabApex B₀ B₁ B₂) 2 = -(1 / 16 : ℝ) from rfl]; ring
    have hCTop_w : stpBaryFull B₀ B₁ B₂ c_top = ![-2 / 3, -2 / 3, -2 / 3, 3] := by
      rw [hCTop_comb]
      simpa [neg_div] using hW_uniq (-(2 / 3)) (-(2 / 3)) (-(2 / 3)) 3 (by norm_num)
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hCont_sup : Continuous stpSupNorm3 :=
      (hCont_coord 0).abs.max ((hCont_coord 1).abs.max (hCont_coord 2).abs)
    have hCont_lin : ∀ j : Fin 4, Continuous (fun v : R3 => stpBaryLin B₀ B₁ B₂ v j) := by
      have hCont_l3 : Continuous (fun v : R3 => 16 * v 2) :=
        continuous_const.mul (hCont_coord 2)
      have hCont_qx : Continuous (fun v : R3 => v 0 - (16 * v 2) * ((wtTabApex B₀ B₁ B₂) 0 - B₀ 0)) :=
        (hCont_coord 0).sub (hCont_l3.mul continuous_const)
      have hCont_qy : Continuous (fun v : R3 => v 1 - (16 * v 2) * ((wtTabApex B₀ B₁ B₂) 1 - B₀ 1)) :=
        (hCont_coord 1).sub (hCont_l3.mul continuous_const)
      have hCont_l1 : Continuous (fun v : R3 => stpBaryLin B₀ B₁ B₂ v 1) :=
        ((hCont_qx.mul continuous_const).sub (hCont_qy.mul continuous_const)).div_const _
      have hCont_l2 : Continuous (fun v : R3 => stpBaryLin B₀ B₁ B₂ v 2) :=
        ((continuous_const.mul hCont_qy).sub (continuous_const.mul hCont_qx)).div_const _
      intro j
      fin_cases j
      · exact ((hCont_l1.neg).sub hCont_l2).sub hCont_l3
      · exact hCont_l1
      · exact hCont_l2
      · exact hCont_l3
    have hCont_GCube : Continuous (stpGCube B₀ B₁ B₂) := by
      have hc_coord : ∀ i : Fin 3, Continuous (fun v : R3 =>
          max (v i / (1 / 8 - c_top i)) ((-v i) / (1 / 8 + c_top i))) :=
        fun i => ((hCont_coord i).div_const _).max ((hCont_coord i).neg.div_const _)
      exact (hc_coord 0).max ((hc_coord 1).max (hc_coord 2))
    have hCont_NStar : Continuous (stpNStar B₀ B₁ B₂) :=
      hCont_GCube.max (continuous_const.mul ((hCont_lin 0).min ((hCont_lin 1).min (hCont_lin 2))))
    have hSup_nonneg : ∀ x : R3, 0 ≤ stpSupNorm3 x :=
      fun x => le_trans (abs_nonneg (x 0)) (le_max_left _ _)
    have hSup_zero_iff : ∀ x : R3, stpSupNorm3 x = 0 ↔ x = 0 := by
      intro x
      constructor
      · intro h0
        ext i
        have hi : |x i| ≤ stpSupNorm3 x := by
          fin_cases i
          · exact le_max_left _ _
          · exact le_trans (le_max_left _ _) (le_max_right _ _)
          · exact le_trans (le_max_right _ _) (le_max_right _ _)
        have heq : |x i| = 0 := le_antisymm (h0 ▸ hi) (abs_nonneg _)
        simpa using abs_eq_zero.mp heq
      · rintro rfl; simp [stpSupNorm3]
    have hNorm_le_two_sup : ∀ x : R3, ‖x‖ ≤ 2 * stpSupNorm3 x := by
      intro x
      set M := stpSupNorm3 x
      have hM0 : 0 ≤ M := hSup_nonneg x
      have h0 : |x 0| ≤ M := le_max_left _ _
      have h1 : |x 1| ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
      have h2 : |x 2| ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
      have hsq0 : |x 0| ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg (x 0)]
      have hsq1 : |x 1| ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg (x 1)]
      have hsq2 : |x 2| ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg (x 2)]
      have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
      rw [Fin.sum_univ_three] at hnorm_sq
      have e0 : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
      have e1 : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
      have e2 : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
      nlinarith [norm_nonneg x]
    have hSup_smul : ∀ (r : ℝ) (v : R3), 0 ≤ r → stpSupNorm3 (r • v) = r * stpSupNorm3 v := by
      intro r v hr
      dsimp [stpSupNorm3]
      simp only [ abs_mul, abs_of_nonneg hr ]
      rw [← mul_max_of_nonneg _ _ hr, ← mul_max_of_nonneg _ _ hr]
    have hNStar_smul : ∀ (r : ℝ) (v : R3), 0 ≤ r →
        stpNStar B₀ B₁ B₂ (r • v) = r * stpNStar B₀ B₁ B₂ v := by
      intro r v hr
      have hG_smul : stpGCube B₀ B₁ B₂ (r • v) = r * stpGCube B₀ B₁ B₂ v := by
        dsimp [stpGCube]
        have hd : ∀ a d : ℝ, (r * a) / d = r * (a / d) := fun a d => mul_div_assoc r a d
        have hdn : ∀ a d : ℝ, -(r * a) / d = r * ((-a) / d) := fun a d => by ring
        simp only [hd, hdn]
        rw [← mul_max_of_nonneg _ _ hr, ← mul_max_of_nonneg _ _ hr, ← mul_max_of_nonneg _ _ hr,
            ← mul_max_of_nonneg _ _ hr, ← mul_max_of_nonneg _ _ hr]
      have hL_smul : (3 / 2 : ℝ) * min (stpBaryLin B₀ B₁ B₂ (r • v) 0)
          (min (stpBaryLin B₀ B₁ B₂ (r • v) 1) (stpBaryLin B₀ B₁ B₂ (r • v) 2)) =
          r * ((3 / 2 : ℝ) * min (stpBaryLin B₀ B₁ B₂ v 0)
            (min (stpBaryLin B₀ B₁ B₂ v 1) (stpBaryLin B₀ B₁ B₂ v 2))) := by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul]
        rw [← mul_min_of_nonneg _ _ hr, ← mul_min_of_nonneg _ _ hr]
        ring
      dsimp [stpNStar]
      rw [hG_smul, hL_smul, ← mul_max_of_nonneg _ _ hr]
    have hNStar_zero : stpNStar B₀ B₁ B₂ 0 = 0 := by
      have := hNStar_smul 0 0 le_rfl
      simpa using this
    have hFourSup_le_NStar : ∀ v : R3, 4 * stpSupNorm3 v ≤ stpNStar B₀ B₁ B₂ v := by
      intro v
      have hcoord : ∀ i : Fin 3,
          4 * |v i| ≤ max (v i / (1 / 8 - c_top i)) ((-v i) / (1 / 8 + c_top i)) := by
        intro i
        obtain ⟨hdp0, hdp4⟩ := hd_pos i
        obtain ⟨hdn0, hdn4⟩ := hd_neg i
        rcases le_total 0 (v i) with hv | hv
        · rw [abs_of_nonneg hv]
          refine le_trans ?_ (le_max_left _ _)
          rw [le_div_iff₀ hdp0]; nlinarith
        · rw [abs_of_nonpos hv]
          refine le_trans ?_ (le_max_right _ _)
          rw [le_div_iff₀ hdn0]; nlinarith
      have hG : 4 * stpSupNorm3 v ≤ stpGCube B₀ B₁ B₂ v := by
        dsimp [stpSupNorm3, stpGCube]
        rw [mul_max_of_nonneg _ _ (by norm_num), mul_max_of_nonneg _ _ (by norm_num)]
        exact max_le (le_trans (hcoord 0) (le_max_left _ _))
          (max_le (le_trans (hcoord 1) (le_trans (le_max_left _ _) (le_max_right _ _)))
                  (le_trans (hcoord 2) (le_trans (le_max_right _ _) (le_max_right _ _))))
      exact le_trans hG (le_max_left _ _)
    have hGCube_le1_iff : ∀ y : R3, stpGCube B₀ B₁ B₂ (y - c_top) ≤ 1 ↔ y ∈ closedCube3 (1 / 8) := by
      intro y
      have hcoord_iff : ∀ i : Fin 3,
          max ((y - c_top) i / (1 / 8 - c_top i)) ((-(y - c_top) i) / (1 / 8 + c_top i)) ≤ 1 ↔
          |y i| ≤ 1 / 8 := by
        intro i
        rw [max_le_iff, div_le_one (hd_pos i).1, div_le_one (hd_neg i).1, abs_le]
        simp only [PiLp.sub_apply]
        constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      change max (max ((y - c_top) 0 / (1 / 8 - c_top 0)) ((-(y - c_top) 0) / (1 / 8 + c_top 0)))
          (max (max ((y - c_top) 1 / (1 / 8 - c_top 1)) ((-(y - c_top) 1) / (1 / 8 + c_top 1)))
               (max ((y - c_top) 2 / (1 / 8 - c_top 2)) ((-(y - c_top) 2) / (1 / 8 + c_top 2)))) ≤ 1 ↔
          ∀ i : Fin 3, |y i| ≤ 1 / 8
      rw [max_le_iff, hcoord_iff 0, max_le_iff, hcoord_iff 1, hcoord_iff 2]
      constructor
      · intro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
      · intro h; exact ⟨h 0, h 1, h 2⟩
    have hGCube_lt1_iff : ∀ y : R3, stpGCube B₀ B₁ B₂ (y - c_top) < 1 ↔ y ∈ openCube3 (1 / 8) := by
      intro y
      have hcoord_iff : ∀ i : Fin 3,
          max ((y - c_top) i / (1 / 8 - c_top i)) ((-(y - c_top) i) / (1 / 8 + c_top i)) < 1 ↔
          |y i| < 1 / 8 := by
        intro i
        rw [max_lt_iff, div_lt_one (hd_pos i).1, div_lt_one (hd_neg i).1, abs_lt]
        simp only [PiLp.sub_apply]
        constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      change max (max ((y - c_top) 0 / (1 / 8 - c_top 0)) ((-(y - c_top) 0) / (1 / 8 + c_top 0)))
          (max (max ((y - c_top) 1 / (1 / 8 - c_top 1)) ((-(y - c_top) 1) / (1 / 8 + c_top 1)))
               (max ((y - c_top) 2 / (1 / 8 - c_top 2)) ((-(y - c_top) 2) / (1 / 8 + c_top 2)))) < 1 ↔
          ∀ i : Fin 3, |y i| < 1 / 8
      rw [max_lt_iff, hcoord_iff 0, max_lt_iff, hcoord_iff 1, hcoord_iff 2]
      constructor
      · intro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
      · intro h; exact ⟨h 0, h 1, h 2⟩
    have hLmin_shift : ∀ y : R3,
        (3 / 2 : ℝ) * min (stpBaryLin B₀ B₁ B₂ (y - c_top) 0)
          (min (stpBaryLin B₀ B₁ B₂ (y - c_top) 1) (stpBaryLin B₀ B₁ B₂ (y - c_top) 2)) =
        1 + (3 / 2 : ℝ) * min (stpBaryFull B₀ B₁ B₂ y 0)
          (min (stpBaryFull B₀ B₁ B₂ y 1) (stpBaryFull B₀ B₁ B₂ y 2)) := by
      intro y
      have hw_shift : ∀ k : Fin 4,
          stpBaryLin B₀ B₁ B₂ (y - c_top) k =
          stpBaryFull B₀ B₁ B₂ y k - stpBaryFull B₀ B₁ B₂ c_top k := by
        intro k
        change stpBaryLin B₀ B₁ B₂ (y - c_top) k =
          (stpBaryLin B₀ B₁ B₂ y k + stpBaryZero B₀ B₁ B₂ k) -
          (stpBaryLin B₀ B₁ B₂ c_top k + stpBaryZero B₀ B₁ B₂ k)
        simp only [map_sub, Pi.sub_apply]; ring
      have hk0 : stpBaryLin B₀ B₁ B₂ (y - c_top) 0 = stpBaryFull B₀ B₁ B₂ y 0 + 2 / 3 := by
        rw [hw_shift 0, hCTop_w, hv4_0]; ring
      have hk1 : stpBaryLin B₀ B₁ B₂ (y - c_top) 1 = stpBaryFull B₀ B₁ B₂ y 1 + 2 / 3 := by
        rw [hw_shift 1, hCTop_w, hv4_1]; ring
      have hk2 : stpBaryLin B₀ B₁ B₂ (y - c_top) 2 = stpBaryFull B₀ B₁ B₂ y 2 + 2 / 3 := by
        rw [hw_shift 2, hCTop_w, hv4_2]; ring
      rw [hk0, hk1, hk2]
      have hadd : ∀ a b : ℝ, min (a + 2 / 3) (b + 2 / 3) = min a b + 2 / 3 := by
        intro a b
        rcases le_total a b with h | h
        · rw [min_eq_left h, min_eq_left (by linarith)]
        · rw [min_eq_right h, min_eq_right (by linarith)]
      rw [hadd, hadd]; ring
    have hNStar_le1_iff : ∀ y : R3, stpNStar B₀ B₁ B₂ (y - c_top) ≤ 1 ↔ y ∈ R_star := by
      intro y
      dsimp [stpNStar, R_star, stpRStar]
      rw [max_le_iff, hGCube_le1_iff y, hLmin_shift y]
      exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
    have hNStar_eq1_iff : ∀ y : R3, stpNStar B₀ B₁ B₂ (y - c_top) = 1 ↔
        y ∈ R_star ∧
        (y ∉ openCube3 (1 / 8) ∨
         min (stpBaryFull B₀ B₁ B₂ y 0)
           (min (stpBaryFull B₀ B₁ B₂ y 1) (stpBaryFull B₀ B₁ B₂ y 2)) = 0) := by
      intro y
      set A := stpGCube B₀ B₁ B₂ (y - c_top)
      set m_w := min (stpBaryFull B₀ B₁ B₂ y 0)
        (min (stpBaryFull B₀ B₁ B₂ y 1) (stpBaryFull B₀ B₁ B₂ y 2))
      have hN_eq : stpNStar B₀ B₁ B₂ (y - c_top) = max A (1 + (3 / 2 : ℝ) * m_w) := by
        dsimp [stpNStar]; rw [hLmin_shift y]
      rw [hN_eq]
      constructor
      · intro h1
        have hle : max A (1 + (3 / 2 : ℝ) * m_w) ≤ 1 := le_of_eq h1
        have hyR : y ∈ R_star := (hNStar_le1_iff y).mp (by rw [hN_eq]; exact hle)
        refine ⟨hyR, ?_⟩
        rcases max_choice A (1 + (3 / 2 : ℝ) * m_w) with hA | hB
        · left; intro ho; linarith [h1, hA, (hGCube_lt1_iff y).mpr ho]
        · right; linarith [h1, hB]
      · rintro ⟨hyR, hbdry⟩
        have hle : max A (1 + (3 / 2 : ℝ) * m_w) ≤ 1 := by
          rw [← hN_eq]; exact (hNStar_le1_iff y).mpr hyR
        apply le_antisymm hle
        rcases hbdry with hno | hm0
        · have hge1 : 1 ≤ A := by
            by_contra hlt; push_neg at hlt
            exact hno ((hGCube_lt1_iff y).mp hlt)
          exact le_trans hge1 (le_max_left _ _)
        · rw [hm0]; simp
    have hCube1_iff : ∀ x : R3, x ∈ closedCube3 1 ↔ stpSupNorm3 x ≤ 1 := by
      intro x
      dsimp [closedCube3, stpSupNorm3]
      rw [max_le_iff, max_le_iff]
      constructor
      · intro h; exact ⟨h 0, h 1, h 2⟩
      · intro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
    have hBdryCube1_iff : ∀ x : R3, x ∈ closedCube3 1 \ openCube3 1 ↔ stpSupNorm3 x = 1 := by
      intro x
      rw [Set.mem_sdiff, hCube1_iff x]
      have hOpen_iff : x ∈ openCube3 1 ↔ stpSupNorm3 x < 1 := by
        dsimp [openCube3, stpSupNorm3]
        rw [max_lt_iff, max_lt_iff]
        constructor
        · intro h; exact ⟨h 0, h 1, h 2⟩
        · intro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
      rw [hOpen_iff]
      constructor
      · intro ⟨hle, hnlt⟩; linarith
      · intro heq; exact ⟨le_of_eq heq, by linarith⟩
    have hPsiStar_gauge : ∀ x : R3, stpNStar B₀ B₁ B₂ (Ψ_star x - c_top) = stpSupNorm3 x := by
      intro x
      dsimp [Ψ_star, stpPsiStar]
      by_cases hx0 : stpSupNorm3 x = 0
      · rw [if_pos hx0, sub_self, hNStar_zero, hx0]
      · rw [if_neg hx0, add_sub_cancel_left]
        have hs_pos : 0 < stpSupNorm3 x := lt_of_le_of_ne (hSup_nonneg x) (Ne.symm hx0)
        have hN_pos : 0 < stpNStar B₀ B₁ B₂ x := lt_of_lt_of_le (by linarith) (hFourSup_le_NStar x)
        have hN_ne : stpNStar B₀ B₁ B₂ x ≠ 0 := ne_of_gt hN_pos
        rw [hNStar_smul _ _ (div_nonneg (le_of_lt hs_pos) (le_of_lt hN_pos))]
        field_simp [hN_ne]
    have hPsiStarInv_sup : ∀ y : R3, stpSupNorm3 (Ψ_star_inv y) = stpNStar B₀ B₁ B₂ (y - c_top) := by
      intro y
      dsimp [Ψ_star_inv, stpPsiStarInv]
      set v := y - c_top
      by_cases hv0 : stpSupNorm3 v = 0
      · rw [if_pos hv0]
        have hv_eq : v = 0 := (hSup_zero_iff v).mp hv0
        rw [hv_eq, hNStar_zero, (hSup_zero_iff 0).mpr rfl]
      · rw [if_neg hv0]
        have hs_pos : 0 < stpSupNorm3 v := lt_of_le_of_ne (hSup_nonneg v) (Ne.symm hv0)
        have hN_nn : 0 ≤ stpNStar B₀ B₁ B₂ v := le_trans (by linarith) (hFourSup_le_NStar v)
        rw [hSup_smul _ _ (div_nonneg hN_nn (le_of_lt hs_pos))]
        field_simp [hv0]
    have hLeft_all : ∀ x : R3, Ψ_star_inv (Ψ_star x) = x := by
      intro x
      by_cases hx0 : stpSupNorm3 x = 0
      · have hx_eq : x = 0 := (hSup_zero_iff x).mp hx0
        subst hx_eq
        dsimp [Ψ_star, stpPsiStar, Ψ_star_inv, stpPsiStarInv]
        rw [if_pos hx0, sub_self, if_pos hx0]
      · have hs_pos : 0 < stpSupNorm3 x := lt_of_le_of_ne (hSup_nonneg x) (Ne.symm hx0)
        have hN_pos : 0 < stpNStar B₀ B₁ B₂ x := lt_of_lt_of_le (by linarith) (hFourSup_le_NStar x)
        have hN_ne : stpNStar B₀ B₁ B₂ x ≠ 0 := ne_of_gt hN_pos
        have hv_eq : Ψ_star x - c_top = (stpSupNorm3 x / stpNStar B₀ B₁ B₂ x) • x := by
          dsimp [Ψ_star, stpPsiStar]; rw [if_neg hx0, add_sub_cancel_left]
        have hsup_v : stpSupNorm3 (Ψ_star x - c_top) = (stpSupNorm3 x) ^ 2 / stpNStar B₀ B₁ B₂ x := by
          rw [hv_eq, hSup_smul _ _ (div_nonneg (le_of_lt hs_pos) (le_of_lt hN_pos))]; ring
        have hsup_v_ne : stpSupNorm3 (Ψ_star x - c_top) ≠ 0 := by rw [hsup_v]; positivity
        have hN_v : stpNStar B₀ B₁ B₂ (Ψ_star x - c_top) = stpSupNorm3 x := hPsiStar_gauge x
        dsimp [Ψ_star_inv, stpPsiStarInv]
        change (if stpSupNorm3 (Ψ_star x - c_top) = 0 then (0 : R3)
          else (stpNStar B₀ B₁ B₂ (Ψ_star x - c_top) / stpSupNorm3 (Ψ_star x - c_top)) •
            (Ψ_star x - c_top)) = x
        rw [if_neg hsup_v_ne, hN_v, hsup_v, hv_eq, smul_smul]
        have hsc : (stpSupNorm3 x / (stpSupNorm3 x ^ 2 / stpNStar B₀ B₁ B₂ x)) *
            (stpSupNorm3 x / stpNStar B₀ B₁ B₂ x) = 1 := by field_simp [hx0, hN_ne]
        rw [hsc, one_smul]
    have hRight_all : ∀ y : R3, Ψ_star (Ψ_star_inv y) = y := by
      intro y
      set v := y - c_top
      by_cases hv0 : stpSupNorm3 v = 0
      · have hv_eq : v = 0 := (hSup_zero_iff v).mp hv0
        have hy_eq : y = c_top := sub_eq_zero.mp hv_eq
        subst hy_eq
        dsimp [Ψ_star_inv, stpPsiStarInv, Ψ_star, stpPsiStar]
        rw [sub_self, if_pos ((hSup_zero_iff 0).mpr rfl), if_pos ((hSup_zero_iff 0).mpr rfl)]
      · have hs_pos : 0 < stpSupNorm3 v := lt_of_le_of_ne (hSup_nonneg v) (Ne.symm hv0)
        have hN_pos : 0 < stpNStar B₀ B₁ B₂ v := lt_of_lt_of_le (by linarith) (hFourSup_le_NStar v)
        have hN_ne : stpNStar B₀ B₁ B₂ v ≠ 0 := ne_of_gt hN_pos
        have hinv_eq : Ψ_star_inv y = (stpNStar B₀ B₁ B₂ v / stpSupNorm3 v) • v := by
          dsimp [Ψ_star_inv, stpPsiStarInv]; exact if_neg hv0
        have hsup_x : stpSupNorm3 (Ψ_star_inv y) = stpNStar B₀ B₁ B₂ v := hPsiStarInv_sup y
        have hsup_x_ne : stpSupNorm3 (Ψ_star_inv y) ≠ 0 := by rw [hsup_x]; exact hN_ne
        have hN_x : stpNStar B₀ B₁ B₂ (Ψ_star_inv y) =
            (stpNStar B₀ B₁ B₂ v) ^ 2 / stpSupNorm3 v := by
          rw [hinv_eq, hNStar_smul _ _ (div_nonneg (le_of_lt hN_pos) (le_of_lt hs_pos))]; ring
        dsimp [Ψ_star, stpPsiStar]
        change (if stpSupNorm3 (Ψ_star_inv y) = 0 then c_top
          else c_top + (stpSupNorm3 (Ψ_star_inv y) / stpNStar B₀ B₁ B₂ (Ψ_star_inv y)) •
            Ψ_star_inv y) = y
        rw [if_neg hsup_x_ne, hsup_x, hN_x, hinv_eq, smul_smul]
        have hsc : (stpNStar B₀ B₁ B₂ v / (stpNStar B₀ B₁ B₂ v ^ 2 / stpSupNorm3 v)) *
            (stpNStar B₀ B₁ B₂ v / stpSupNorm3 v) = 1 := by field_simp [hv0, hN_ne]
        rw [hsc, one_smul]; dsimp [v]; abel
    have hCont_Ψstar : Continuous Ψ_star := by
      rw [continuous_iff_continuousAt]
      intro x₀
      by_cases hx0 : stpSupNorm3 x₀ = 0
      · have hx0_eq : x₀ = 0 := (hSup_zero_iff x₀).mp hx0
        subst hx0_eq
        rw [Metric.continuousAt_iff]
        intro ε hε
        refine ⟨ε, hε, fun x hx => ?_⟩
        rw [dist_zero_right] at hx
        have h0_val : Ψ_star 0 = c_top := by dsimp [Ψ_star, stpPsiStar]; exact if_pos hx0
        rw [h0_val, dist_eq_norm]
        by_cases hx_s : stpSupNorm3 x = 0
        · have : Ψ_star x = c_top := by dsimp [Ψ_star, stpPsiStar]; exact if_pos hx_s
          rw [this, sub_self, norm_zero]; exact hε
        · have h_val : Ψ_star x = c_top + (stpSupNorm3 x / stpNStar B₀ B₁ B₂ x) • x := by
            dsimp [Ψ_star, stpPsiStar]; exact if_neg hx_s
          have hs_pos : 0 < stpSupNorm3 x := lt_of_le_of_ne (hSup_nonneg x) (Ne.symm hx_s)
          have hN_pos : 0 < stpNStar B₀ B₁ B₂ x := lt_of_lt_of_le (by linarith) (hFourSup_le_NStar x)
          have hrat_nn : 0 ≤ stpSupNorm3 x / stpNStar B₀ B₁ B₂ x :=
            div_nonneg (le_of_lt hs_pos) (le_of_lt hN_pos)
          have hrat_le1 : stpSupNorm3 x / stpNStar B₀ B₁ B₂ x ≤ 1 :=
            (div_le_one hN_pos).mpr (le_trans (by linarith) (hFourSup_le_NStar x))
          rw [h_val, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrat_nn]
          calc (stpSupNorm3 x / stpNStar B₀ B₁ B₂ x) * ‖x‖
              ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hrat_le1 (norm_nonneg x)
            _ = ‖x‖ := one_mul _
            _ < ε := hx
      · have hs_pos : 0 < stpSupNorm3 x₀ := lt_of_le_of_ne (hSup_nonneg x₀) (Ne.symm hx0)
        have hN_ne : stpNStar B₀ B₁ B₂ x₀ ≠ 0 :=
          ne_of_gt (lt_of_lt_of_le (by linarith) (hFourSup_le_NStar x₀))
        let f_nz : R3 → R3 := fun x => c_top + (stpSupNorm3 x / stpNStar B₀ B₁ B₂ x) • x
        have hca : ContinuousAt f_nz x₀ :=
          continuousAt_const.add
            ((hCont_sup.continuousAt.div hCont_NStar.continuousAt hN_ne).smul continuousAt_id)
        refine hca.congr ?_
        filter_upwards [(isOpen_lt continuous_const hCont_sup).mem_nhds hs_pos] with x hx
        dsimp [f_nz, Ψ_star, stpPsiStar]; rw [if_neg (ne_of_gt hx)]
    have hCont_Ψstar_inv : Continuous Ψ_star_inv := by
      rw [continuous_iff_continuousAt]
      intro y₀
      by_cases hv0 : stpSupNorm3 (y₀ - c_top) = 0
      · have hy0_eq : y₀ = c_top := sub_eq_zero.mp ((hSup_zero_iff _).mp hv0)
        subst hy0_eq
        rw [Metric.continuousAt_iff]
        intro ε hε
        let g_bd : R3 → ℝ := fun y => 2 * stpNStar B₀ B₁ B₂ (y - c_top)
        have hCont_g : Continuous g_bd :=
          continuous_const.mul (hCont_NStar.comp (continuous_id.sub continuous_const))
        have hg0 : g_bd c_top = 0 := by dsimp [g_bd]; rw [sub_self, hNStar_zero, mul_zero]
        obtain ⟨δ, hδ, hδ_bd⟩ := Metric.continuousAt_iff.mp hCont_g.continuousAt ε hε
        refine ⟨δ, hδ, fun y hy => ?_⟩
        have hinv0 : Ψ_star_inv c_top = 0 := by
          dsimp [Ψ_star_inv, stpPsiStarInv]; rw [sub_self, if_pos ((hSup_zero_iff 0).mpr rfl)]
        rw [hinv0, dist_zero_right]
        have hg_lt : |g_bd y| < ε := by simpa [Real.dist_eq, hg0] using hδ_bd hy
        have hN_nn : 0 ≤ stpNStar B₀ B₁ B₂ (y - c_top) :=
          le_trans (by linarith [hSup_nonneg (y - c_top)]) (hFourSup_le_NStar (y - c_top))
        have hg_lt' : 2 * stpNStar B₀ B₁ B₂ (y - c_top) < ε := by
          have hnn : 0 ≤ g_bd y := by dsimp [g_bd]; linarith
          simpa [g_bd, abs_of_nonneg hnn] using hg_lt
        calc ‖Ψ_star_inv y‖
            ≤ 2 * stpSupNorm3 (Ψ_star_inv y) := hNorm_le_two_sup (Ψ_star_inv y)
          _ = 2 * stpNStar B₀ B₁ B₂ (y - c_top) := by rw [hPsiStarInv_sup y]
          _ < ε := hg_lt'
      · have hs_pos : 0 < stpSupNorm3 (y₀ - c_top) :=
          lt_of_le_of_ne (hSup_nonneg _) (Ne.symm hv0)
        have hCont_sub : Continuous (fun y : R3 => y - c_top) := continuous_id.sub continuous_const
        let g_nz : R3 → R3 := fun y =>
          (stpNStar B₀ B₁ B₂ (y - c_top) / stpSupNorm3 (y - c_top)) • (y - c_top)
        have hca : ContinuousAt g_nz y₀ :=
          (((hCont_NStar.comp hCont_sub).continuousAt.div
            (hCont_sup.comp hCont_sub).continuousAt hv0).smul hCont_sub.continuousAt)
        refine hca.congr ?_
        filter_upwards [(isOpen_lt continuous_const (hCont_sup.comp hCont_sub)).mem_nhds hs_pos]
          with y hy
        have hy_ne : stpSupNorm3 (y - stpCTop B₀ B₁ B₂) ≠ 0 := ne_of_gt hy
        dsimp [g_nz, Ψ_star_inv, stpPsiStarInv]; rw [if_neg hy_ne]
    have hMaps_Ψstar : Set.MapsTo Ψ_star (closedCube3 1) R_star := by
      intro x hx
      rw [← hNStar_le1_iff (Ψ_star x), hPsiStar_gauge x]
      exact (hCube1_iff x).mp hx
    have hMaps_Ψstar_inv : Set.MapsTo Ψ_star_inv R_star (closedCube3 1) := by
      intro y hy
      rw [hCube1_iff (Ψ_star_inv y), hPsiStarInv_sup y]
      exact (hNStar_le1_iff y).mpr hy
    have hImg_bdry : Ψ_star '' (closedCube3 1 \ openCube3 1) =
        {y : R3 | y ∈ R_star ∧
          (y ∉ openCube3 (1 / 8) ∨
           min (stpBaryFull B₀ B₁ B₂ y 0)
             (min (stpBaryFull B₀ B₁ B₂ y 1) (stpBaryFull B₀ B₁ B₂ y 2)) = 0)} := by
      ext y
      rw [Set.mem_ofPred_eq, ← hNStar_eq1_iff y]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hPsiStar_gauge x]; exact (hBdryCube1_iff x).mp hx
      · intro hN1
        refine ⟨Ψ_star_inv y, ?_, hRight_all y⟩
        rw [hBdryCube1_iff (Ψ_star_inv y), hPsiStarInv_sup y]; exact hN1
    exact ⟨hCont_Ψstar.continuousOn, hCont_Ψstar_inv.continuousOn,
      hMaps_Ψstar, hMaps_Ψstar_inv,
      fun x _ => hLeft_all x, fun y _ => hRight_all y, hImg_bdry⟩

  let Θ_tet := stpThetaTet
  let Θ_tet_inv := stpThetaTetInv
  let Ψ_prism := stpPsiPrism B₀ B₁ B₂
  let Ψ_prism_inv := stpPsiPrismInv B₀ B₁ B₂
  let Ψ_star := stpPsiStar B₀ B₁ B₂
  let Ψ_star_inv := stpPsiStarInv B₀ B₁ B₂
  obtain ⟨hCont_Θ, hCont_Θinv, hMaps_Θ, hMaps_Θinv, hLeft_Θ, hRight_Θ,
    hBdry_Θ, hCore_Θ, hBot_Θ⟩ := hPart1
  obtain ⟨hW_sum, hW_recons, hW_uniq, hDeltaTop_iff, hIntDeltaTop_iff,
    hCl_Δtop, hCl_Pprism, hCl_Rstar, hΔtop_sub18, hUnion_cube18,
    hInter_ΔP, hInter_Pbdry, hInter_Rbdry, hInter_ΔR, hInter_PR,
    hCont_Ψprism, hCont_Ψprism_inv, hMaps_Ψprism, hMaps_Ψprism_inv,
    hLeft_Ψprism, hRight_Ψprism, hΨprism_0, hΨprism_1⟩ := hPart2
  obtain ⟨hCont_Ψstar, hCont_Ψstar_inv, hMaps_Ψstar, hMaps_Ψstar_inv,
    hLeft_Ψstar, hRight_Ψstar, hImg_Ψstar_raw⟩ := hPart3

  have hv4_0 : ∀ a b c d : ℝ, (![a, b, c, d] : Fin 4 → ℝ) 0 = a := fun _ _ _ _ => rfl
  have hv4_1 : ∀ a b c d : ℝ, (![a, b, c, d] : Fin 4 → ℝ) 1 = b := fun _ _ _ _ => rfl
  have hv4_2 : ∀ a b c d : ℝ, (![a, b, c, d] : Fin 4 → ℝ) 2 = c := fun _ _ _ _ => rfl
  have hv4_3 : ∀ a b c d : ℝ, (![a, b, c, d] : Fin 4 → ℝ) 3 = d := fun _ _ _ _ => rfl

  set Δ_top := wtDeltaTop B₀ B₁ B₂
  set c_dt := wtDeltaTopBary B₀ B₁ B₂
  set q₀ := wtTabApex B₀ B₁ B₂
  set M_b0 := wtTabMid B₀ B₁ B₂ B₀
  set M_b1 := wtTabMid B₀ B₁ B₂ B₁
  set M_b2 := wtTabMid B₀ B₁ B₂ B₂
  set P_prism := stpPPrism B₀ B₁ B₂
  set R_star := stpRStar B₀ B₁ B₂
  set D_prism_model := {u : R3 | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 + u 1 ≤ 1 ∧ 0 ≤ u 2 ∧ u 2 ≤ 1}
  set U_in_tet := wtClosedHomTet (1 / 4)

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_mkR3 : ∀ {f g h : R3 → ℝ},
      Continuous f → Continuous g → Continuous h →
      Continuous (fun x => BraidClosure.mkR3 (f x) (g x) (h x)) := by
    intro f g h hf hg hh
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simpa using ‹_›

  let h_qtr : R3 → R3 := fun v => (3 / 4 : ℝ) • wtBary3 + (1 / 4 : ℝ) • v
  let h_qtr_inv : R3 → R3 := fun u => (4 : ℝ) • u - (3 : ℝ) • wtBary3
  have hCont_hqtr : Continuous h_qtr :=
    continuous_const.add (continuous_id.const_smul (1 / 4 : ℝ))
  have hCont_hqtr_inv : Continuous h_qtr_inv :=
    (continuous_id.const_smul (4 : ℝ)).sub continuous_const
  have hLeft_hqtr : ∀ v : R3, h_qtr_inv (h_qtr v) = v := by
    intro v; ext i; simp [h_qtr, h_qtr_inv, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring
  have hRight_hqtr : ∀ u : R3, h_qtr (h_qtr_inv u) = u := by
    intro u; ext i; simp [h_qtr, h_qtr_inv, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring
  have hInj_hqtr : Function.Injective h_qtr := Function.LeftInverse.injective hLeft_hqtr
  have hHqtr_bary : h_qtr wtBary3 = wtBary3 := by
    ext i; simp [h_qtr, PiLp.add_apply, PiLp.smul_apply]; ring
  have hUin_eq : U_in_tet = h_qtr '' stdTetSet3 := by
    ext u
    simp only [U_in_tet, wtClosedHomTet, Set.mem_ofPred_eq, Set.mem_image, h_qtr]
    rw [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
  have hOpenHom_eq : wtOpenHomTet (1 / 4) = h_qtr '' wtOpenTet3 := by
    ext u
    simp only [wtOpenHomTet, Set.mem_ofPred_eq, Set.mem_image, h_qtr]
    rw [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
  have hBdryHom_eq : wtBdryHomTet (1 / 4) = h_qtr '' (stdTetSet3 \ wtOpenTet3) := by
    change U_in_tet \ wtOpenHomTet (1 / 4) = _
    rw [hUin_eq, hOpenHom_eq, ← Set.image_sdiff hInj_hqtr]

  let A_std : R3 → R3 := fun y =>
    let w := stpBaryFull B₀ B₁ B₂ y
    BraidClosure.mkR3 (2 * w 1) (2 * w 2) (2 * w 3 - 1)
  let A_std_inv : R3 → R3 := fun v =>
    (1 - v 0 - v 1 - v 2) • M_b0 + v 0 • M_b1 + v 1 • M_b2 + v 2 • q₀

  have hCont_w : ∀ j : Fin 4, Continuous (fun y : R3 => stpBaryFull B₀ B₁ B₂ y j) := by
    have hCont_l3 : Continuous (fun y : R3 => 16 * y 2) :=
      continuous_const.mul (hCont_coord 2)
    have hCont_qx : Continuous (fun y : R3 => y 0 - (16 * y 2) * (q₀ 0 - B₀ 0)) :=
      (hCont_coord 0).sub (hCont_l3.mul continuous_const)
    have hCont_qy : Continuous (fun y : R3 => y 1 - (16 * y 2) * (q₀ 1 - B₀ 1)) :=
      (hCont_coord 1).sub (hCont_l3.mul continuous_const)
    have hCont_l1 : Continuous (fun y : R3 => stpBaryLin B₀ B₁ B₂ y 1) :=
      ((hCont_qx.mul continuous_const).sub (hCont_qy.mul continuous_const)).div_const _
    have hCont_l2 : Continuous (fun y : R3 => stpBaryLin B₀ B₁ B₂ y 2) :=
      ((continuous_const.mul hCont_qy).sub (continuous_const.mul hCont_qx)).div_const _
    intro j
    have hlin : Continuous (fun y : R3 => stpBaryLin B₀ B₁ B₂ y j) := by
      fin_cases j
      · exact ((hCont_l1.neg).sub hCont_l2).sub hCont_l3
      · exact hCont_l1
      · exact hCont_l2
      · exact hCont_l3
    exact hlin.add continuous_const

  have hCont_Astd : Continuous A_std :=
    hCont_mkR3 (continuous_const.mul (hCont_w 1)) (continuous_const.mul (hCont_w 2))
      ((continuous_const.mul (hCont_w 3)).sub continuous_const)

  have hCont_Astd_inv : Continuous A_std_inv := by
    have h0 := hCont_coord 0; have h1 := hCont_coord 1; have h2 := hCont_coord 2
    exact ((((((continuous_const.sub h0).sub h1).sub h2).smul continuous_const).add
      (h0.smul continuous_const)).add (h1.smul continuous_const)).add (h2.smul continuous_const)

  have hMid_comb : ∀ a₀ a₁ a₂ a₃ : ℝ,
      a₀ • M_b0 + a₁ • M_b1 + a₂ • M_b2 + a₃ • q₀ =
      (a₀ / 2) • B₀ + (a₁ / 2) • B₁ + (a₂ / 2) • B₂ + ((a₀ + a₁ + a₂) / 2 + a₃) • q₀ := by
    intro a₀ a₁ a₂ a₃; ext d; dsimp [M_b0, M_b1, M_b2, wtTabMid, q₀]
    ring

  have hLeft_Astd : ∀ y : R3, A_std_inv (A_std y) = y := by
    intro y
    set w := stpBaryFull B₀ B₁ B₂ y
    have hsum := hW_sum y
    rw [Fin.sum_univ_four] at hsum
    have ha0 : (A_std y) 0 = 2 * w 1 := rfl
    have ha1 : (A_std y) 1 = 2 * w 2 := rfl
    have ha2 : (A_std y) 2 = 2 * w 3 - 1 := rfl
    dsimp [A_std_inv]
    rw [ha0, ha1, ha2, hMid_comb]
    have c0 : (1 - 2 * w 1 - 2 * w 2 - (2 * w 3 - 1)) / 2 = w 0 := by linarith
    have c1 : 2 * w 1 / 2 = w 1 := by ring
    have c2 : 2 * w 2 / 2 = w 2 := by ring
    have c3 : ((1 - 2 * w 1 - 2 * w 2 - (2 * w 3 - 1)) + 2 * w 1 + 2 * w 2) / 2 + (2 * w 3 - 1) = w 3 := by linarith
    rw [c0, c1, c2, c3]; exact hW_recons y

  have hRight_Astd : ∀ v : R3, A_std (A_std_inv v) = v := by
    intro v
    have hw_eq : stpBaryFull B₀ B₁ B₂ (A_std_inv v) =
        ![(1 - v 0 - v 1 - v 2) / 2, v 0 / 2, v 1 / 2, (1 + v 2) / 2] := by
      dsimp [A_std_inv]; rw [hMid_comb]
      have h3 : ((1 - v 0 - v 1 - v 2) + v 0 + v 1) / 2 + v 2 = (1 + v 2) / 2 := by ring
      rw [h3]; exact hW_uniq _ _ _ _ (by ring)
    dsimp [A_std]; rw [hw_eq, hv4_1, hv4_2, hv4_3]
    ext i
    fin_cases i
    · change 2 * (v 0 / 2) = v 0; ring
    · change 2 * (v 1 / 2) = v 1; ring
    · change 2 * ((1 + v 2) / 2) - 1 = v 2; ring

  have hInj_Astd : Function.Injective A_std := Function.LeftInverse.injective hLeft_Astd

  have hAstd_std_iff : ∀ y : R3, y ∈ Δ_top ↔ A_std y ∈ stdTetSet3 := by
    intro y
    rw [hDeltaTop_iff y]
    set w := stpBaryFull B₀ B₁ B₂ y
    have hsum := hW_sum y
    rw [Fin.sum_univ_four] at hsum
    dsimp [stdTetSet3]
    change (0 ≤ w 0 ∧ 0 ≤ w 1 ∧ 0 ≤ w 2 ∧ 1 / 2 ≤ w 3) ↔
      (0 ≤ 2 * w 1 ∧ 0 ≤ 2 * w 2 ∧ 0 ≤ 2 * w 3 - 1 ∧ 2 * w 1 + 2 * w 2 + (2 * w 3 - 1) ≤ 1)
    constructor
    · intro ⟨h0, h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · intro ⟨h1, h2, h3, h0⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

  have hAstd_open_iff : ∀ y : R3, y ∈ interior Δ_top ↔ A_std y ∈ wtOpenTet3 := by
    intro y
    rw [hIntDeltaTop_iff y]
    set w := stpBaryFull B₀ B₁ B₂ y
    have hsum := hW_sum y
    rw [Fin.sum_univ_four] at hsum
    dsimp [wtOpenTet3]
    change (0 < w 0 ∧ 0 < w 1 ∧ 0 < w 2 ∧ 1 / 2 < w 3) ↔
      (0 < 2 * w 1 ∧ 0 < 2 * w 2 ∧ 0 < 2 * w 3 - 1 ∧ 2 * w 1 + 2 * w 2 + (2 * w 3 - 1) < 1)
    constructor
    · intro ⟨h0, h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · intro ⟨h1, h2, h3, h0⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

  have hAstd_img_std : A_std '' Δ_top = stdTetSet3 := by
    ext v
    constructor
    · rintro ⟨y, hy, rfl⟩; exact (hAstd_std_iff y).mp hy
    · intro hv; exact ⟨A_std_inv v, (hAstd_std_iff _).mpr (by rw [hRight_Astd]; exact hv), hRight_Astd v⟩

  have hAstd_img_open : A_std '' interior Δ_top = wtOpenTet3 := by
    ext v
    constructor
    · rintro ⟨y, hy, rfl⟩; exact (hAstd_open_iff y).mp hy
    · intro hv; exact ⟨A_std_inv v, (hAstd_open_iff _).mpr (by rw [hRight_Astd]; exact hv), hRight_Astd v⟩

  have hAstd_bdry : A_std '' (Δ_top \ interior Δ_top) = stdTetSet3 \ wtOpenTet3 := by
    rw [Set.image_sdiff hInj_Astd, hAstd_img_std, hAstd_img_open]

  have hCdt_w : stpBaryFull B₀ B₁ B₂ c_dt = ![1 / 8, 1 / 8, 1 / 8, 5 / 8] := by
    have heq : c_dt =
        (1 / 8 : ℝ) • B₀ + (1 / 8 : ℝ) • B₁ + (1 / 8 : ℝ) • B₂ + (5 / 8 : ℝ) • q₀ := by
      ext d; dsimp [c_dt, wtDeltaTopBary, wtTabMid, q₀]
      ring
    rw [heq]; exact hW_uniq (1 / 8) (1 / 8) (1 / 8) (5 / 8) (by norm_num)

  have hAstd_cdt : A_std c_dt = wtBary3 := by
    dsimp [A_std, wtBary3]
    rw [hCdt_w, hv4_1, hv4_2, hv4_3]
    ext i; fin_cases i <;> norm_num

  let Ψ_in : R3 → R3 := fun y => h_qtr (Θ_tet (A_std y))
  let Ψ_in_inv : R3 → R3 := fun u => A_std_inv (Θ_tet_inv (h_qtr_inv u))

  have hCont_Ψin : ContinuousOn Ψ_in Δ_top :=
    (hCont_hqtr.comp (hCont_Θ.comp hCont_Astd)).continuousOn
  have hCont_Ψin_inv : ContinuousOn Ψ_in_inv U_in_tet :=
    (hCont_Astd_inv.comp (hCont_Θinv.comp hCont_hqtr_inv)).continuousOn

  have hMaps_Ψin : Set.MapsTo Ψ_in Δ_top U_in_tet := by
    intro y hy; rw [hUin_eq]
    exact ⟨Θ_tet (A_std y), hMaps_Θ ((hAstd_std_iff y).mp hy), rfl⟩

  have hMaps_Ψin_inv : Set.MapsTo Ψ_in_inv U_in_tet Δ_top := by
    intro u hu; rw [hUin_eq] at hu
    rcases hu with ⟨v, hv, rfl⟩
    dsimp [Ψ_in_inv]; rw [hLeft_hqtr v]
    exact (hAstd_std_iff _).mpr (by rw [hRight_Astd]; exact hMaps_Θinv hv)

  have hLeft_Ψin : ∀ y ∈ Δ_top, Ψ_in_inv (Ψ_in y) = y := by
    intro y hy; dsimp [Ψ_in, Ψ_in_inv, Θ_tet, Θ_tet_inv]
    rw [hLeft_hqtr, hLeft_Θ _ ((hAstd_std_iff y).mp hy), hLeft_Astd]

  have hRight_Ψin : ∀ u ∈ U_in_tet, Ψ_in (Ψ_in_inv u) = u := by
    intro u hu; rw [hUin_eq] at hu
    rcases hu with ⟨v, hv, rfl⟩
    dsimp [Ψ_in, Ψ_in_inv, Θ_tet, Θ_tet_inv]; rw [hLeft_hqtr v, hRight_Astd, hRight_Θ v hv]

  have hΨin_cdt : Ψ_in c_dt = wtBary3 := by
    dsimp [Ψ_in]; rw [hAstd_cdt]
    have hΘ_bary : Θ_tet wtBary3 = wtBary3 :=
      hCore_Θ wtBary3 (by change 1 / 8 ≤ 1 - 1 / 4 - 1 / 4 - 1 / 4; norm_num)
        (by change 1 / 8 ≤ (1 / 4 : ℝ); norm_num)
        (by change 1 / 8 ≤ (1 / 4 : ℝ); norm_num)
        (by change 1 / 8 ≤ (1 / 4 : ℝ); norm_num)
    rw [hΘ_bary, hHqtr_bary]

  have hImg_Ψin_bdry : Ψ_in '' (Δ_top \ interior Δ_top) = wtBdryHomTet (1 / 4) := by
    have hcomp : Ψ_in '' (Δ_top \ interior Δ_top) =
        h_qtr '' (stpThetaTet '' (A_std '' (Δ_top \ interior Δ_top))) := by
      simp [Ψ_in, Θ_tet, Set.image_image]
    rw [hcomp, hAstd_bdry, hBdry_Θ, hBdryHom_eq]

  have hΨprism_1_both : ∀ u ∈ D_prism_model, u 2 = 1 →
      Ψ_prism u = (1 - u 0 - u 1) • M_b0 + u 0 • M_b1 + u 1 • M_b2 ∧
      Ψ_in (Ψ_prism u) =
        ((2 / 3 - (u 0 + u 1) / 2) • wtInnerTetVert 0) +
        ((1 / 6 + u 0 / 2) • wtInnerTetVert 1) +
        ((1 / 6 + u 1 / 2) • wtInnerTetVert 2) := by
    intro u hu hu2
    have h1 := hΨprism_1 u hu hu2
    refine ⟨h1, ?_⟩
    have ha_eq : Ψ_prism u = A_std_inv (BraidClosure.mkR3 (u 0) (u 1) 0) := by
      dsimp [Ψ_prism]; rw [h1]; dsimp [A_std_inv]
      have h00 : (BraidClosure.mkR3 (u 0) (u 1) 0) 0 = u 0 := rfl
      have h01 : (BraidClosure.mkR3 (u 0) (u 1) 0) 1 = u 1 := rfl
      have h02 : (BraidClosure.mkR3 (u 0) (u 1) 0) 2 = 0 := rfl
      rw [h00, h01, h02, sub_zero, zero_smul, add_zero]
    dsimp [Ψ_in, Θ_tet]
    rw [ha_eq, hRight_Astd, hBot_Θ (u 0) (u 1) hu.1 hu.2.1 hu.2.2.1]
    ext d
    have hi0 : wtInnerTetVert 0 = (3 / 4 : ℝ) • wtBary3 + (1 / 4 : ℝ) • BraidClosure.mkR3 0 0 0 := rfl
    have hi1 : wtInnerTetVert 1 = (3 / 4 : ℝ) • wtBary3 + (1 / 4 : ℝ) • BraidClosure.mkR3 1 0 0 := rfl
    have hi2 : wtInnerTetVert 2 = (3 / 4 : ℝ) • wtBary3 + (1 / 4 : ℝ) • BraidClosure.mkR3 0 1 0 := rfl
    rw [hi0, hi1, hi2]
    fin_cases d <;>
      simp only [h_qtr, wtBary3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      change _ = _ <;> dsimp [BraidClosure.mkR3] <;> ring

  have hImg_Ψstar_bdry : Ψ_star '' (closedCube3 1 \ openCube3 1) =
      ((closedCube3 (1 / 8) \ openCube3 (1 / 8)) \ wtRelOpenTri3 B₀ B₁ B₂) ∪
      (P_prism ∩ R_star) ∪ (Δ_top ∩ R_star) := by
    rw [hImg_Ψstar_raw, ← hInter_Rbdry]
    ext y
    constructor
    · rintro ⟨hyR, hno | hm0⟩
      · exact Or.inl (Or.inl ⟨hyR, hyR.1, hno⟩)
      · have hy2 : -(1 / 8 : ℝ) ≤ y 2 := (abs_le.mp (hyR.1 2)).1
        have hw3_eq : stpBaryFull B₀ B₁ B₂ y 3 = 16 * y 2 + 2 := by
          change stpBaryLin B₀ B₁ B₂ y 3 + stpBaryZero B₀ B₁ B₂ 3 = 16 * y 2 + 2
          simp [stpBaryLin, stpBaryZero, hv4_3]
        have hw3_nn : 0 ≤ stpBaryFull B₀ B₁ B₂ y 3 := by linarith
        have hw0_nn : 0 ≤ stpBaryFull B₀ B₁ B₂ y 0 := by
          linarith [min_le_left (stpBaryFull B₀ B₁ B₂ y 0)
            (min (stpBaryFull B₀ B₁ B₂ y 1) (stpBaryFull B₀ B₁ B₂ y 2))]
        have hw1_nn : 0 ≤ stpBaryFull B₀ B₁ B₂ y 1 := by
          linarith [le_trans (min_le_right (stpBaryFull B₀ B₁ B₂ y 0)
            (min (stpBaryFull B₀ B₁ B₂ y 1) (stpBaryFull B₀ B₁ B₂ y 2))) (min_le_left _ _)]
        have hw2_nn : 0 ≤ stpBaryFull B₀ B₁ B₂ y 2 := by
          linarith [le_trans (min_le_right (stpBaryFull B₀ B₁ B₂ y 0)
            (min (stpBaryFull B₀ B₁ B₂ y 1) (stpBaryFull B₀ B₁ B₂ y 2))) (min_le_right _ _)]
        rcases le_total (stpBaryFull B₀ B₁ B₂ y 3) (1 / 2) with hle | hge
        · exact Or.inl (Or.inr ⟨⟨hw0_nn, hw1_nn, hw2_nn, hw3_nn, hle⟩, hyR⟩)
        · exact Or.inr ⟨(hDeltaTop_iff y).mpr ⟨hw0_nn, hw1_nn, hw2_nn, hge⟩, hyR⟩
    · rintro ((⟨hyR, _, hno⟩ | ⟨hyP, hyR⟩) | ⟨hyD, hyR⟩)
      · exact ⟨hyR, Or.inl hno⟩
      · refine ⟨hyR, Or.inr (le_antisymm hyR.2 ?_)⟩
        exact le_min hyP.1 (le_min hyP.2.1 hyP.2.2.1)
      · obtain ⟨hw0, hw1, hw2, _⟩ := (hDeltaTop_iff y).mp hyD
        refine ⟨hyR, Or.inr (le_antisymm hyR.2 ?_)⟩
        exact le_min hw0 (le_min hw1 hw2)

  let Λ₀ : R3 →ᵃ[ℝ] (Fin 4 → ℝ) :=
    ((1 / 2 : ℝ) • stpBaryLin B₀ B₁ B₂).toAffineMap +
    AffineMap.const ℝ R3 (fun _ : Fin 4 => (1 / 4 : ℝ))
  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  let K_lip : ℝ := 1 + ∑ j : Fin 4,
    (|stpBaryLin B₀ B₁ B₂ e₀ j| + |stpBaryLin B₀ B₁ B₂ e₁ j| + |stpBaryLin B₀ B₁ B₂ e₂ j|)
  have hK_ge1 : 1 ≤ K_lip := by
    dsimp [K_lip]
    have hnn : 0 ≤ ∑ j : Fin 4,
        (|stpBaryLin B₀ B₁ B₂ e₀ j| + |stpBaryLin B₀ B₁ B₂ e₁ j| + |stpBaryLin B₀ B₁ B₂ e₂ j|) :=
      Finset.sum_nonneg fun j _ => by positivity
    linarith
  have hK_pos : 0 < K_lip := by linarith
  let δ₁ : ℝ := min (1 / 32) (1 / (16 * K_lip))
  have hδ₁_pos : 0 < δ₁ := lt_min (by norm_num) (div_pos one_pos (by positivity))
  have hδ₁_lt : δ₁ < 1 / 16 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ₁_mem : δ₁ ∈ Set.Ioo (0 : ℝ) (1 / 16) := ⟨hδ₁_pos, hδ₁_lt⟩
  have hΛ₀_apply : ∀ (z : R3) (j : Fin 4),
      Λ₀ z j = (1 / 2 : ℝ) * stpBaryLin B₀ B₁ B₂ z j + 1 / 4 := fun _ _ => rfl
  have hΛ₀_zero : Λ₀ 0 = (fun _ => 1 / 4) := by
    ext j; rw [hΛ₀_apply, map_zero, Pi.zero_apply, mul_zero, zero_add]
  have hLin_sum_zero : ∀ z : R3, ∑ j : Fin 4, stpBaryLin B₀ B₁ B₂ z j = 0 := by
    intro z; rw [Fin.sum_univ_four]
    simp only [stpBaryLin, LinearMap.coe_mk, AddHom.coe_mk, hv4_0, hv4_1, hv4_2, hv4_3]; ring

  have hΛ₀_cube : ∀ z ∈ closedCube3 δ₁,
      c_dt + z ∈ Δ_top ∧
      (∀ j : Fin 4, 0 ≤ Λ₀ z j) ∧
      (∑ j : Fin 4, Λ₀ z j = 1) ∧
      ![1 - Ψ_in (c_dt + z) 0 - Ψ_in (c_dt + z) 1 - Ψ_in (c_dt + z) 2,
        Ψ_in (c_dt + z) 0, Ψ_in (c_dt + z) 1, Ψ_in (c_dt + z) 2] = Λ₀ z := by
    intro z hz
    have hz_decomp : z = z 0 • e₀ + z 1 • e₁ + z 2 • e₂ := by
      ext i; fin_cases i <;> simp [e₀, e₁, e₂, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply]
    have hLin_bd : ∀ j₀ : Fin 4, |stpBaryLin B₀ B₁ B₂ z j₀| ≤ 1 / 16 := by
      intro j₀
      have hlin_z : stpBaryLin B₀ B₁ B₂ z j₀ =
          z 0 * stpBaryLin B₀ B₁ B₂ e₀ j₀ +
          z 1 * stpBaryLin B₀ B₁ B₂ e₁ j₀ +
          z 2 * stpBaryLin B₀ B₁ B₂ e₂ j₀ := by
        conv_lhs => rw [hz_decomp]
        simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have habs1 : |stpBaryLin B₀ B₁ B₂ z j₀| ≤
          |z 0| * |stpBaryLin B₀ B₁ B₂ e₀ j₀| +
          |z 1| * |stpBaryLin B₀ B₁ B₂ e₁ j₀| +
          |z 2| * |stpBaryLin B₀ B₁ B₂ e₂ j₀| := by
        rw [hlin_z]
        calc |z 0 * stpBaryLin B₀ B₁ B₂ e₀ j₀ + z 1 * stpBaryLin B₀ B₁ B₂ e₁ j₀ +
                z 2 * stpBaryLin B₀ B₁ B₂ e₂ j₀|
            ≤ |z 0 * stpBaryLin B₀ B₁ B₂ e₀ j₀ + z 1 * stpBaryLin B₀ B₁ B₂ e₁ j₀| +
              |z 2 * stpBaryLin B₀ B₁ B₂ e₂ j₀| := abs_add_le _ _
          _ ≤ |z 0 * stpBaryLin B₀ B₁ B₂ e₀ j₀| + |z 1 * stpBaryLin B₀ B₁ B₂ e₁ j₀| +
              |z 2 * stpBaryLin B₀ B₁ B₂ e₂ j₀| := add_le_add (abs_add_le _ _) le_rfl
          _ = _ := by rw [abs_mul, abs_mul, abs_mul]
      have hterm_le : |stpBaryLin B₀ B₁ B₂ e₀ j₀| + |stpBaryLin B₀ B₁ B₂ e₁ j₀| +
          |stpBaryLin B₀ B₁ B₂ e₂ j₀| ≤ K_lip := by
        dsimp [K_lip]; rw [Fin.sum_univ_four]
        have hnn : ∀ j : Fin 4,
            0 ≤ |stpBaryLin B₀ B₁ B₂ e₀ j| + |stpBaryLin B₀ B₁ B₂ e₁ j| +
              |stpBaryLin B₀ B₁ B₂ e₂ j| := fun _ => by positivity
        have h0 := hnn 0; have h1 := hnn 1; have h2 := hnn 2; have h3 := hnn 3
        fin_cases j₀ <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> linarith
      have hz0 := hz 0; have hz1 := hz 1; have hz2 := hz 2
      have habs2 : |z 0| * |stpBaryLin B₀ B₁ B₂ e₀ j₀| +
          |z 1| * |stpBaryLin B₀ B₁ B₂ e₁ j₀| +
          |z 2| * |stpBaryLin B₀ B₁ B₂ e₂ j₀| ≤
          δ₁ * (|stpBaryLin B₀ B₁ B₂ e₀ j₀| + |stpBaryLin B₀ B₁ B₂ e₁ j₀| +
                |stpBaryLin B₀ B₁ B₂ e₂ j₀|) := by
        nlinarith [abs_nonneg (stpBaryLin B₀ B₁ B₂ e₀ j₀),
                   abs_nonneg (stpBaryLin B₀ B₁ B₂ e₁ j₀),
                   abs_nonneg (stpBaryLin B₀ B₁ B₂ e₂ j₀)]
      have hδ_le : δ₁ ≤ 1 / (16 * K_lip) := min_le_right _ _
      have hprod : δ₁ * K_lip ≤ 1 / 16 := by
        calc δ₁ * K_lip ≤ (1 / (16 * K_lip)) * K_lip :=
              mul_le_mul_of_nonneg_right hδ_le (le_of_lt hK_pos)
          _ = 1 / 16 := by field_simp [ne_of_gt hK_pos]
      calc |stpBaryLin B₀ B₁ B₂ z j₀|
          ≤ δ₁ * (|stpBaryLin B₀ B₁ B₂ e₀ j₀| + |stpBaryLin B₀ B₁ B₂ e₁ j₀| +
                  |stpBaryLin B₀ B₁ B₂ e₂ j₀|) := le_trans habs1 habs2
        _ ≤ δ₁ * K_lip := mul_le_mul_of_nonneg_left hterm_le (le_of_lt hδ₁_pos)
        _ ≤ 1 / 16 := hprod
    have hw_cdtz : ∀ j : Fin 4,
        stpBaryFull B₀ B₁ B₂ (c_dt + z) j = stpBaryFull B₀ B₁ B₂ c_dt j + stpBaryLin B₀ B₁ B₂ z j := by
      intro j
      change stpBaryLin B₀ B₁ B₂ (c_dt + z) j + stpBaryZero B₀ B₁ B₂ j =
        (stpBaryLin B₀ B₁ B₂ c_dt j + stpBaryZero B₀ B₁ B₂ j) + stpBaryLin B₀ B₁ B₂ z j
      simp only [map_add, Pi.add_apply]; ring
    have hbd0 := abs_le.mp (hLin_bd 0)
    have hbd1 := abs_le.mp (hLin_bd 1)
    have hbd2 := abs_le.mp (hLin_bd 2)
    have hbd3 := abs_le.mp (hLin_bd 3)
    have hw0_val : stpBaryFull B₀ B₁ B₂ (c_dt + z) 0 = 1 / 8 + stpBaryLin B₀ B₁ B₂ z 0 := by
      rw [hw_cdtz 0, hCdt_w, hv4_0]
    have hw1_val : stpBaryFull B₀ B₁ B₂ (c_dt + z) 1 = 1 / 8 + stpBaryLin B₀ B₁ B₂ z 1 := by
      rw [hw_cdtz 1, hCdt_w, hv4_1]
    have hw2_val : stpBaryFull B₀ B₁ B₂ (c_dt + z) 2 = 1 / 8 + stpBaryLin B₀ B₁ B₂ z 2 := by
      rw [hw_cdtz 2, hCdt_w, hv4_2]
    have hw3_val : stpBaryFull B₀ B₁ B₂ (c_dt + z) 3 = 5 / 8 + stpBaryLin B₀ B₁ B₂ z 3 := by
      rw [hw_cdtz 3, hCdt_w, hv4_3]
    have hcdtz_mem : c_dt + z ∈ Δ_top :=
      (hDeltaTop_iff _).mpr ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hΛ_nn : ∀ j : Fin 4, 0 ≤ Λ₀ z j := by
      intro j; have hj := (abs_le.mp (hLin_bd j)).1; rw [hΛ₀_apply]; linarith
    have hΛ_sum : ∑ j : Fin 4, Λ₀ z j = 1 := by
      have hls := hLin_sum_zero z
      rw [Fin.sum_univ_four] at hls ⊢; simp only [hΛ₀_apply]; linarith
    have hA_core : Θ_tet (A_std (c_dt + z)) = A_std (c_dt + z) := by
      have hv0 : (A_std (c_dt + z)) 0 = 1 / 4 + 2 * stpBaryLin B₀ B₁ B₂ z 1 := by
        change 2 * stpBaryFull B₀ B₁ B₂ (c_dt + z) 1 = _; rw [hw1_val]; ring
      have hv1 : (A_std (c_dt + z)) 1 = 1 / 4 + 2 * stpBaryLin B₀ B₁ B₂ z 2 := by
        change 2 * stpBaryFull B₀ B₁ B₂ (c_dt + z) 2 = _; rw [hw2_val]; ring
      have hv2 : (A_std (c_dt + z)) 2 = 1 / 4 + 2 * stpBaryLin B₀ B₁ B₂ z 3 := by
        change 2 * stpBaryFull B₀ B₁ B₂ (c_dt + z) 3 - 1 = _; rw [hw3_val]; ring
      have hls := hLin_sum_zero z
      rw [Fin.sum_univ_four] at hls
      apply hCore_Θ
      · rw [hv0, hv1, hv2]; linarith
      · rw [hv0]; linarith
      · rw [hv1]; linarith
      · rw [hv2]; linarith
    have hΨ_eq : Ψ_in (c_dt + z) = h_qtr (A_std (c_dt + z)) := by
      dsimp [Ψ_in]; rw [hA_core]
    have hΨ0 : Ψ_in (c_dt + z) 0 = Λ₀ z 1 := by
      rw [hΨ_eq, hΛ₀_apply]
      change (3 / 4 : ℝ) * (1 / 4) + (1 / 4) * (2 * stpBaryFull B₀ B₁ B₂ (c_dt + z) 1) = _
      rw [hw1_val]; ring
    have hΨ1 : Ψ_in (c_dt + z) 1 = Λ₀ z 2 := by
      rw [hΨ_eq, hΛ₀_apply]
      change (3 / 4 : ℝ) * (1 / 4) + (1 / 4) * (2 * stpBaryFull B₀ B₁ B₂ (c_dt + z) 2) = _
      rw [hw2_val]; ring
    have hΨ2 : Ψ_in (c_dt + z) 2 = Λ₀ z 3 := by
      rw [hΨ_eq, hΛ₀_apply]
      change (3 / 4 : ℝ) * (1 / 4) + (1 / 4) * (2 * stpBaryFull B₀ B₁ B₂ (c_dt + z) 3 - 1) = _
      rw [hw3_val]; ring
    refine ⟨hcdtz_mem, hΛ_nn, hΛ_sum, ?_⟩
    rw [Fin.sum_univ_four] at hΛ_sum
    funext j
    fin_cases j <;> dsimp only <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · rw [hv4_0, hΨ0, hΨ1, hΨ2]; linarith
    · rw [hv4_1, hΨ0]
    · rw [hv4_2, hΨ1]
    · rw [hv4_3, hΨ2]

  exact ⟨P_prism, R_star, Ψ_in, Ψ_in_inv, Ψ_prism, Ψ_prism_inv, Ψ_star, Ψ_star_inv, δ₁, Λ₀,
    hCl_Δtop, hCl_Pprism, hCl_Rstar, hΔtop_sub18, hUnion_cube18,
    hInter_ΔP, hInter_Pbdry, hInter_Rbdry, hInter_ΔR, hInter_PR,
    hCont_Ψin, hCont_Ψin_inv, hMaps_Ψin, hMaps_Ψin_inv, hLeft_Ψin, hRight_Ψin,
    hΨin_cdt, hImg_Ψin_bdry,
    hCont_Ψprism, hCont_Ψprism_inv, hMaps_Ψprism, hMaps_Ψprism_inv,
    hLeft_Ψprism, hRight_Ψprism, hΨprism_0, hΨprism_1_both,
    hCont_Ψstar, hCont_Ψstar_inv, hMaps_Ψstar, hMaps_Ψstar_inv,
    hLeft_Ψstar, hRight_Ψstar, hImg_Ψstar_bdry,
    hδ₁_mem, hΛ₀_zero, hΛ₀_cube⟩


theorem zh_comb_man3_external_collar_absorption : ∀ (M : ZHCombMan3),
    IsZHOrientablePLMan3 M →
    ∃ (H_col : ((Fin M.n → ℝ) × ℝ) → (Fin M.n → ℝ))
      (H_col_inv : (Fin M.n → ℝ) → ((Fin M.n → ℝ) × ℝ)),
      let M_ext := (M.bdryCarrier ×ˢ Set.Icc (-1 : ℝ) 0) ∪ (M.carrier ×ˢ {(0 : ℝ)})
      ContinuousOn H_col M_ext ∧
      ContinuousOn H_col_inv M.carrier ∧
      Set.MapsTo H_col M_ext M.carrier ∧
      Set.MapsTo H_col_inv M.carrier M_ext ∧
      (∀ p ∈ M_ext, H_col_inv (H_col p) = p) ∧
      (∀ w ∈ M.carrier, H_col (H_col_inv w) = w) ∧
      (∀ b ∈ M.bdryCarrier, H_col (b, -1) = b) ∧
      (∀ p ∈ M_ext, H_col p ∈ M.bdryCarrier ↔ (p.1 ∈ M.bdryCarrier ∧ p.2 = -1)) :=
by
  classical
  intro M hMan
  let M_ext : Set ((Fin M.n → ℝ) × ℝ) :=
    (M.bdryCarrier ×ˢ Set.Icc (-1 : ℝ) 0) ∪ (M.carrier ×ˢ {(0 : ℝ)})
  obtain ⟨_hTets_ne, _hNodup_M, _hCard4_M, _hCover_M, _hFaceCnt_M, _hOrient_M, hCharts_M⟩ := hMan

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hMkR3_0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hCont_mkR3 : ∀ {f₀ f₁ f₂ : R3 → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun a : R3 => BraidClosure.mkR3 (f₀ a) (f₁ a) (f₂ a)) := by
    intro f₀ f₁ f₂ h0 h1 h2
    change Continuous ((WithLp.toLp 2) ∘ fun (a : R3) (i : Fin 3) =>
      if i.val = 0 then f₀ a else if i.val = 1 then f₁ a else f₂ a)
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp
    · exact h0
    · exact h1
    · exact h2
  have hContOn_mkR3 : ∀ {S : Set R3} {f₀ f₁ f₂ : R3 → ℝ},
      ContinuousOn f₀ S → ContinuousOn f₁ S → ContinuousOn f₂ S →
      ContinuousOn (fun a : R3 => BraidClosure.mkR3 (f₀ a) (f₁ a) (f₂ a)) S := by
    intro S f₀ f₁ f₂ h0 h1 h2
    change ContinuousOn ((WithLp.toLp 2) ∘ fun (a : R3) (i : Fin 3) =>
      if i.val = 0 then f₀ a else if i.val = 1 then f₁ a else f₂ a) S
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn
      (continuousOn_pi.mpr fun i => ?_)
    fin_cases i <;> dsimp
    · exact h0
    · exact h1
    · exact h2

  have hSimpMono : ∀ {s₁ s₂ : Finset (Fin M.n)}, s₁ ⊆ s₂ →
      zhSimplexCarrier M.n s₁ ⊆ zhSimplexCarrier M.n s₂ :=
    fun hSub _ hw => ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun hs₁ => hi (hSub hs₁))⟩

  have hCarrProps : ∀ w ∈ M.carrier, (∀ i : Fin M.n, 0 ≤ w i) ∧ (∑ i : Fin M.n, w i = 1) := by
    rintro w ⟨t, _, hw⟩
    exact ⟨hw.1, hw.2.1⟩

  have hBdrySubCarr : M.bdryCarrier ⊆ M.carrier := by
    rintro w ⟨f, ⟨_, hLen1⟩, hw_f⟩
    have hpos : 0 < (M.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
      rw [hLen1]; exact zero_lt_one
    obtain ⟨t, ht_mem⟩ := List.exists_mem_of_length_pos hpos
    rw [List.mem_filter] at ht_mem
    exact ⟨t, ht_mem.1, hSimpMono (of_decide_eq_true ht_mem.2) hw_f⟩

  have hStarSubCarr : ∀ v : Fin M.n, M.closedStar v ⊆ M.carrier := by
    rintro v w ⟨t, ht, _, hw⟩
    exact ⟨t, ht, hw⟩

  have hCarrOrZero : ∀ w ∈ M.carrier, ∀ v : Fin M.n, w ∈ M.closedStar v ∨ w v = 0 := by
    rintro w ⟨t, ht, hw⟩ v
    by_cases hv : v ∈ zhTetFinset t
    · exact Or.inl ⟨t, ht, hv, hw⟩
    · exact Or.inr (hw.2.2 v hv)

  have hClosedSimp : ∀ s : Finset (Fin M.n), IsClosed (zhSimplexCarrier M.n s) := by
    intro s
    have hEq : zhSimplexCarrier M.n s =
        (⋂ i : Fin M.n, {w : Fin M.n → ℝ | 0 ≤ w i}) ∩
        {w : Fin M.n → ℝ | ∑ i : Fin M.n, w i = 1} ∩
        (⋂ i : Fin M.n, {w : Fin M.n → ℝ | i ∉ s → w i = 0}) := by
      ext w; simp [zhSimplexCarrier, and_assoc]
    rw [hEq]
    refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const)).inter
      (isClosed_iInter fun i => ?_)
    by_cases his : i ∈ s
    · have hEq_i : {w : Fin M.n → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [his]
      rw [hEq_i]; exact isClosed_univ
    · have hEq_i : {w : Fin M.n → ℝ | i ∉ s → w i = 0} = {w : Fin M.n → ℝ | w i = 0} := by
        ext w; simp [his]
      rw [hEq_i]; exact isClosed_eq (continuous_apply i) continuous_const

  have hClosedCarr : IsClosed M.carrier := by
    have hEq : M.carrier = ⋃ t ∈ M.tets.toFinset, zhSimplexCarrier M.n (zhTetFinset t) := by
      ext w; simp [ZHCombMan3.carrier]
    rw [hEq]
    exact isClosed_biUnion_finset (fun t _ => hClosedSimp (zhTetFinset t))

  have hClosedStar : ∀ v : Fin M.n, IsClosed (M.closedStar v) := by
    intro v
    let S_v := (M.tets.filter (fun t => decide (v ∈ zhTetFinset t))).toFinset
    have hEq : M.closedStar v = ⋃ t ∈ S_v, zhSimplexCarrier M.n (zhTetFinset t) := by
      ext w
      simp only [ZHCombMan3.closedStar, S_v, List.mem_toFinset, List.mem_filter,
        decide_eq_true_eq, Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
      tauto
    rw [hEq]
    exact isClosed_biUnion_finset (fun t _ => hClosedSimp (zhTetFinset t))

  have hClosedBdry : IsClosed M.bdryCarrier := by
    let bdryFacesFin : Finset (Finset (Fin M.n)) :=
      Finset.univ.filter (fun f => decide (M.isBdryFace f))
    have hEq : M.bdryCarrier = ⋃ f ∈ bdryFacesFin, zhSimplexCarrier M.n f := by
      ext w
      simp only [ZHCombMan3.bdryCarrier, bdryFacesFin, Finset.mem_filter, Finset.mem_univ,
        true_and, decide_eq_true_eq, Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
    rw [hEq]
    exact isClosed_biUnion_finset (fun f _ => hClosedSimp f)

  have hClosedMext : IsClosed M_ext :=
    (hClosedBdry.prod isClosed_Icc).union (hClosedCarr.prod isClosed_singleton)

  have hMextProps : ∀ p ∈ M_ext, p.1 ∈ M.carrier ∧ p.2 ∈ Set.Icc (-1 : ℝ) 0 := by
    rintro p (⟨hb, hs⟩ | ⟨hw, hs⟩)
    · exact ⟨hBdrySubCarr hb, hs⟩
    · rw [Set.mem_singleton_iff] at hs
      exact ⟨hw, by rw [hs]; exact ⟨by norm_num, le_rfl⟩⟩

  let M_of : ((Fin M.n → ℝ) → ℝ) → Set ((Fin M.n → ℝ) × ℝ) :=
    fun η => ((M.bdryCarrier ×ˢ Set.Icc (-1 : ℝ) 0) ∩ {p | -η p.1 ≤ p.2}) ∪
      (M.carrier ×ˢ {(0 : ℝ)})

  have hMof_sub : ∀ η, M_of η ⊆ M_ext := by
    rintro η p (⟨hp, _⟩ | hp)
    · exact Or.inl hp
    · exact Or.inr hp

  have hClosedMof : ∀ {η : (Fin M.n → ℝ) → ℝ}, Continuous η → IsClosed (M_of η) := by
    intro η hCη
    exact ((hClosedBdry.prod isClosed_Icc).inter
      (isClosed_le (hCη.comp continuous_fst).neg continuous_snd)).union
      (hClosedCarr.prod isClosed_singleton)

  let IsBdryVert : Fin M.n → Prop := fun v => ∃ f : Finset (Fin M.n), M.isBdryFace f ∧ v ∈ f
  let H_plus : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}
  let S_ext : Fin M.n → Set ((Fin M.n → ℝ) × ℝ) := fun v => {p ∈ M_ext | p.1 ∈ M.closedStar v}
  have hClosedSext : ∀ v : Fin M.n, IsClosed (S_ext v) :=
    fun v => hClosedMext.inter ((hClosedStar v).preimage continuous_fst)

  have hSingleStep : ∀ (v : Fin M.n), IsBdryVert v →
      ∀ (η_old η_new : (Fin M.n → ℝ) → ℝ),
        Continuous η_old →
        Continuous η_new →
        (∀ b ∈ M.bdryCarrier, 0 ≤ η_old b ∧ η_old b ≤ η_new b ∧ η_new b ≤ 1) →
        (∀ b ∈ M.bdryCarrier, b v = 0 → η_new b = η_old b) →
        ∃ (G G_inv : ((Fin M.n → ℝ) × ℝ) → ((Fin M.n → ℝ) × ℝ)),
          ContinuousOn G (M_of η_new) ∧
          ContinuousOn G_inv (M_of η_old) ∧
          Set.MapsTo G (M_of η_new) (M_of η_old) ∧
          Set.MapsTo G_inv (M_of η_old) (M_of η_new) ∧
          (∀ p ∈ M_of η_new, G_inv (G p) = p) ∧
          (∀ q ∈ M_of η_old, G (G_inv q) = q) ∧
          (∀ b ∈ M.bdryCarrier, G (b, -η_new b) = (b, -η_old b)) := by
    intro v hv_bdry η_old η_new hCont_old hCont_new hBounds hEqZero
    obtain ⟨φ_v, ψ_v, hCont_φv, hPA_ψv, _hPA_tet, hMaps_φv, hMaps_ψv,
        hLeft_v, hRight_v, _hOrigin_v, hImgBdry_v, hImgLink_v⟩ := (hCharts_M v).2 hv_bdry
    have hCont_ψv : ContinuousOn ψ_v H_plus := hPA_ψv.1

    have hInj_φv : Set.InjOn φ_v (M.closedStar v) := by
      intro w₁ hw₁ w₂ hw₂ hEq
      calc w₁ = ψ_v (φ_v w₁) := (hLeft_v w₁ hw₁).symm
        _ = ψ_v (φ_v w₂) := by rw [hEq]
        _ = w₂ := hLeft_v w₂ hw₂
    have hBdryChar : ∀ w ∈ M.closedStar v, w ∈ M.bdryCarrier ↔ (φ_v w) 2 = 0 := by
      intro w hw
      constructor
      · intro hwb
        have hmem : φ_v w ∈ φ_v '' (M.closedStar v ∩ M.bdryCarrier) :=
          Set.mem_image_of_mem _ ⟨hw, hwb⟩
        rw [hImgBdry_v] at hmem
        exact hmem.2
      · intro hz0
        have hmem : φ_v w ∈ {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} :=
          ⟨(hMaps_φv hw).1, hz0⟩
        rw [← hImgBdry_v] at hmem
        obtain ⟨w', ⟨hw'_star, hw'_bdry⟩, hEq⟩ := hmem
        exact (hInj_φv hw'_star hw hEq) ▸ hw'_bdry
    have hLinkFwd : ∀ w ∈ M.closedStar v, w v = 0 → φ_v w ∈ closedCube3 1 \ openCube3 1 := by
      intro w hw hw0
      have hmem : φ_v w ∈ φ_v '' {w' ∈ M.closedStar v | w' v = 0} :=
        Set.mem_image_of_mem _ ⟨hw, hw0⟩
      rw [hImgLink_v] at hmem
      exact hmem.1
    have hLinkPush : ∀ x ∈ H_plus, x ∉ openCube3 1 → (ψ_v x) v = 0 := by
      intro x hx hx_nop
      have hmem : x ∈ {y : R3 | y ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ y 2} :=
        ⟨⟨hx.1, hx_nop⟩, hx.2⟩
      rw [← hImgLink_v] at hmem
      obtain ⟨w, ⟨hw_star, hw0⟩, rfl⟩ := hmem
      rw [hLeft_v w hw_star]
      exact hw0

    let e_2 : R3 := BraidClosure.mkR3 0 0 1
    let φ_hat : ((Fin M.n → ℝ) × ℝ) → R3 := fun p => φ_v p.1 + p.2 • e_2
    let x_plus : R3 → R3 := fun x => BraidClosure.mkR3 (x 0) (x 1) (max (x 2) 0)
    let x_0 : R3 → R3 := fun x => BraidClosure.mkR3 (x 0) (x 1) 0
    let ψ_hat : R3 → ((Fin M.n → ℝ) × ℝ) := fun x => (ψ_v (x_plus x), min (x 2) 0)
    let b_proj : R3 → (Fin M.n → ℝ) := fun x => ψ_v (x_0 x)

    have hCont_xplus : Continuous x_plus := by
      dsimp only [x_plus]
      exact hCont_mkR3 (hCont_coord 0) (hCont_coord 1) ((hCont_coord 2).max continuous_const)
    have hCont_x0 : Continuous x_0 := by
      dsimp only [x_0]
      exact hCont_mkR3 (hCont_coord 0) (hCont_coord 1) continuous_const
    have hMaps_xplus : Set.MapsTo x_plus (closedCube3 1) H_plus := by
      intro x hx
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i
        · simpa [x_plus, BraidClosure.mkR3] using hx 0
        · simpa [x_plus, BraidClosure.mkR3] using hx 1
        · change |max (x 2) 0| ≤ 1
          rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le (abs_le.mp (hx 2)).2 zero_le_one
      · change 0 ≤ max (x 2) 0
        exact le_max_right _ _
    have hMaps_x0 : Set.MapsTo x_0 (closedCube3 1) H_plus := by
      intro x hx
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i
        · simpa [x_0, BraidClosure.mkR3] using hx 0
        · simpa [x_0, BraidClosure.mkR3] using hx 1
        · change |(0 : ℝ)| ≤ 1; norm_num
      · change (0 : ℝ) ≤ 0; exact le_rfl
    have hCont_bproj : ContinuousOn b_proj (closedCube3 1) :=
      hCont_ψv.comp hCont_x0.continuousOn hMaps_x0
    have hbproj_mem : ∀ x ∈ closedCube3 1, b_proj x ∈ M.closedStar v ∧ b_proj x ∈ M.bdryCarrier := by
      intro x hx
      have hstar : b_proj x ∈ M.closedStar v := hMaps_ψv (hMaps_x0 hx)
      refine ⟨hstar, (hBdryChar (b_proj x) hstar).mpr ?_⟩
      dsimp [b_proj]
      rw [hRight_v (x_0 x) (hMaps_x0 hx)]
      rfl
    have hCont_φhat : ContinuousOn φ_hat (S_ext v) :=
      (hCont_φv.comp continuous_fst.continuousOn (fun _ hp => hp.2)).add
        (continuous_snd.smul continuous_const).continuousOn
    have hCont_ψhat : ContinuousOn ψ_hat (closedCube3 1) :=
      (hCont_ψv.comp hCont_xplus.continuousOn hMaps_xplus).prodMk
        ((hCont_coord 2).min continuous_const).continuousOn

    have hφhat_coords : ∀ p : (Fin M.n → ℝ) × ℝ,
        (φ_hat p) 0 = (φ_v p.1) 0 ∧
        (φ_hat p) 1 = (φ_v p.1) 1 ∧
        (φ_hat p) 2 = (φ_v p.1) 2 + p.2 := by
      intro p
      dsimp [φ_hat, e_2]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMkR3_0, hMkR3_1, hMkR3_2,
        mul_zero, add_zero, mul_one]
      exact ⟨trivial, trivial, trivial⟩

    have hBproj_bdry : ∀ p : (Fin M.n → ℝ) × ℝ,
        p.1 ∈ M.closedStar v → p.1 ∈ M.bdryCarrier →
        b_proj (φ_hat p) = p.1 ∧ (φ_hat p) 2 = p.2 := by
      intro p hp_star hp_bdry
      have hz0 : (φ_v p.1) 2 = 0 := (hBdryChar p.1 hp_star).mp hp_bdry
      have hc := hφhat_coords p
      have hx0_eq : x_0 (φ_hat p) = φ_v p.1 := by
        ext i; fin_cases i
        · exact hc.1
        · exact hc.2.1
        · change (0 : ℝ) = (φ_v p.1) 2; exact hz0.symm
      refine ⟨?_, by linarith [hc.2.2, hz0]⟩
      dsimp [b_proj]
      rw [hx0_eq, hLeft_v p.1 hp_star]

    have hMaps_φhat : Set.MapsTo φ_hat (S_ext v) (closedCube3 1) := by
      rintro p ⟨hp_ext, hp_star⟩ i
      have hφ_H : φ_v p.1 ∈ H_plus := hMaps_φv hp_star
      have hc := hφhat_coords p
      fin_cases i
      · change |(φ_hat p) 0| ≤ 1
        rw [hc.1]; exact hφ_H.1 0
      · change |(φ_hat p) 1| ≤ 1
        rw [hc.2.1]; exact hφ_H.1 1
      · change |(φ_hat p) 2| ≤ 1
        rcases hp_ext with ⟨hp_bdry, hp_Icc⟩ | ⟨_, hp_zero⟩
        · rw [(hBproj_bdry p hp_star hp_bdry).2]
          exact abs_le.mpr ⟨hp_Icc.1, le_trans hp_Icc.2 zero_le_one⟩
        · rw [Set.mem_singleton_iff] at hp_zero
          rw [hc.2.2, hp_zero, add_zero]
          exact hφ_H.1 2

    have hLeft_hat : ∀ p ∈ S_ext v, ψ_hat (φ_hat p) = p := by
      rintro p ⟨hp_ext, hp_star⟩
      have hφ_H : φ_v p.1 ∈ H_plus := hMaps_φv hp_star
      have hc := hφhat_coords p
      rcases hp_ext with ⟨hp_bdry, hp_Icc⟩ | ⟨_, hp_zero⟩
      · have hb := hBproj_bdry p hp_star hp_bdry
        have hz0 : (φ_v p.1) 2 = 0 := (hBdryChar p.1 hp_star).mp hp_bdry
        have hxplus_eq : x_plus (φ_hat p) = φ_v p.1 := by
          ext i; fin_cases i
          · exact hc.1
          · exact hc.2.1
          · change max ((φ_hat p) 2) 0 = (φ_v p.1) 2
            rw [hb.2, max_eq_right hp_Icc.2, hz0]
        dsimp [ψ_hat]
        rw [hxplus_eq, hLeft_v p.1 hp_star, hb.2, min_eq_left hp_Icc.2]
      · rw [Set.mem_singleton_iff] at hp_zero
        have hz_eq : (φ_hat p) 2 = (φ_v p.1) 2 := by rw [hc.2.2, hp_zero, add_zero]
        have hxplus_eq : x_plus (φ_hat p) = φ_v p.1 := by
          ext i; fin_cases i
          · exact hc.1
          · exact hc.2.1
          · change max ((φ_hat p) 2) 0 = (φ_v p.1) 2
            rw [hz_eq, max_eq_left hφ_H.2]
        dsimp [ψ_hat]
        rw [hxplus_eq, hLeft_v p.1 hp_star, hz_eq, min_eq_right hφ_H.2, ← hp_zero]

    have hMaps_ψhat : Set.MapsTo ψ_hat (closedCube3 1) (S_ext v) := by
      intro x hx
      have hstar : (ψ_hat x).1 ∈ M.closedStar v := hMaps_ψv (hMaps_xplus hx)
      refine ⟨?_, hstar⟩
      by_cases hx2 : x 2 ≤ 0
      · left
        have hxplus_eq : x_plus x = x_0 x := by
          ext i; fin_cases i <;> dsimp [x_plus, x_0, BraidClosure.mkR3]
          rw [max_eq_right hx2]
        have h1 : (ψ_hat x).1 = b_proj x := by dsimp [ψ_hat, b_proj]; rw [hxplus_eq]
        have h2 : (ψ_hat x).2 = x 2 := min_eq_left hx2
        exact ⟨h1 ▸ (hbproj_mem x hx).2, h2 ▸ ⟨(abs_le.mp (hx 2)).1, hx2⟩⟩
      · right
        have hx2_pos : 0 ≤ x 2 := le_of_lt (not_le.mp hx2)
        exact ⟨hStarSubCarr v hstar, Set.mem_singleton_iff.mpr (min_eq_right hx2_pos)⟩

    have hRight_hat : ∀ x ∈ closedCube3 1, φ_hat (ψ_hat x) = x := by
      intro x hx
      have hφ_eq : φ_v (ψ_hat x).1 = x_plus x := hRight_v (x_plus x) (hMaps_xplus hx)
      have hc := hφhat_coords (ψ_hat x)
      rw [hφ_eq] at hc
      ext i; fin_cases i
      · exact hc.1
      · exact hc.2.1
      · change (φ_hat (ψ_hat x)) 2 = x 2
        rw [hc.2.2]
        change max (x 2) 0 + min (x 2) 0 = x 2
        simpa using max_add_min (x 2) 0

    have hSublevelPsiHat : ∀ (η : (Fin M.n → ℝ) → ℝ),
        (∀ b ∈ M.bdryCarrier, 0 ≤ η b) →
        ∀ x ∈ closedCube3 1, ψ_hat x ∈ M_of η ↔ -η (b_proj x) ≤ x 2 := by
      intro η hη_nn x hx
      have hb_bdry : b_proj x ∈ M.bdryCarrier := (hbproj_mem x hx).2
      have hη_b : 0 ≤ η (b_proj x) := hη_nn (b_proj x) hb_bdry
      by_cases hx2 : 0 ≤ x 2
      · constructor
        · intro _; linarith
        · intro _
          right
          exact ⟨hStarSubCarr v (hMaps_ψv (hMaps_xplus hx)),
            Set.mem_singleton_iff.mpr (min_eq_right hx2)⟩
      · have hx2_lt : x 2 < 0 := not_le.mp hx2
        have hx2_le : x 2 ≤ 0 := le_of_lt hx2_lt
        have hxplus_eq : x_plus x = x_0 x := by
          ext i; fin_cases i <;> dsimp [x_plus, x_0, BraidClosure.mkR3]
          rw [max_eq_right hx2_le]
        have hψ1 : (ψ_hat x).1 = b_proj x := by dsimp [ψ_hat, b_proj]; rw [hxplus_eq]
        have hψ2 : (ψ_hat x).2 = x 2 := min_eq_left hx2_le
        constructor
        · rintro (⟨_, hle⟩ | ⟨_, hzero⟩)
          · change -η (ψ_hat x).1 ≤ (ψ_hat x).2 at hle
            rwa [hψ1, hψ2] at hle
          · rw [Set.mem_singleton_iff, hψ2] at hzero
            linarith
        · intro hle
          left
          refine ⟨⟨hψ1 ▸ hb_bdry, ?_⟩, ?_⟩
          · rw [hψ2]; exact ⟨(abs_le.mp (hx 2)).1, hx2_le⟩
          · change -η (ψ_hat x).1 ≤ (ψ_hat x).2
            rwa [hψ1, hψ2]

    have hSublevelPhiHat : ∀ (η : (Fin M.n → ℝ) → ℝ),
        (∀ b ∈ M.bdryCarrier, 0 ≤ η b) →
        ∀ p ∈ S_ext v, p ∈ M_of η ↔ -η (b_proj (φ_hat p)) ≤ (φ_hat p) 2 := by
      intro η hη_nn p hp
      have h := hSublevelPsiHat η hη_nn (φ_hat p) (hMaps_φhat hp)
      rwa [hLeft_hat p hp] at h

    let η_til_old : R3 → ℝ := fun x => η_old (b_proj x)
    let η_til_new : R3 → ℝ := fun x => η_new (b_proj x)
    have hCont_til_old : ContinuousOn η_til_old (closedCube3 1) :=
      hCont_old.comp_continuousOn hCont_bproj
    have hCont_til_new : ContinuousOn η_til_new (closedCube3 1) :=
      hCont_new.comp_continuousOn hCont_bproj
    have hTil_bounds : ∀ x ∈ closedCube3 1,
        0 ≤ η_til_old x ∧ η_til_old x ≤ η_til_new x ∧ η_til_new x ≤ 1 :=
      fun x hx => hBounds (b_proj x) (hbproj_mem x hx).2
    have hDen_old_ne : ∀ x ∈ closedCube3 1, 1 + η_til_old x ≠ 0 := by
      intro x hx; linarith [(hTil_bounds x hx).1]
    have hDen_new_ne : ∀ x ∈ closedCube3 1, 1 + η_til_new x ≠ 0 := by
      intro x hx; have hb := hTil_bounds x hx; linarith [hb.1, hb.2.1]

    let Θ : R3 → R3 := fun x =>
      BraidClosure.mkR3 (x 0) (x 1)
        (1 - ((1 + η_til_old x) / (1 + η_til_new x)) * (1 - x 2))
    let Θ_inv : R3 → R3 := fun y =>
      BraidClosure.mkR3 (y 0) (y 1)
        (1 - ((1 + η_til_new y) / (1 + η_til_old y)) * (1 - y 2))

    have hCont_Θ : ContinuousOn Θ (closedCube3 1) :=
      hContOn_mkR3 (hCont_coord 0).continuousOn (hCont_coord 1).continuousOn
        (continuousOn_const.sub
          (((continuousOn_const.add hCont_til_old).div
            (continuousOn_const.add hCont_til_new) hDen_new_ne).mul
            (continuousOn_const.sub (hCont_coord 2).continuousOn)))
    have hCont_Θinv : ContinuousOn Θ_inv (closedCube3 1) :=
      hContOn_mkR3 (hCont_coord 0).continuousOn (hCont_coord 1).continuousOn
        (continuousOn_const.sub
          (((continuousOn_const.add hCont_til_new).div
            (continuousOn_const.add hCont_til_old) hDen_old_ne).mul
            (continuousOn_const.sub (hCont_coord 2).continuousOn)))

    have hbproj_Θ : ∀ x : R3, b_proj (Θ x) = b_proj x := by
      intro x; dsimp [b_proj, x_0, Θ, BraidClosure.mkR3]
    have hbproj_Θinv : ∀ y : R3, b_proj (Θ_inv y) = b_proj y := by
      intro y; dsimp [b_proj, x_0, Θ_inv, BraidClosure.mkR3]

    have hLeft_Θ : ∀ x ∈ closedCube3 1, Θ_inv (Θ x) = x := by
      intro x hx
      have hold_eq : η_til_old (Θ x) = η_til_old x := congrArg η_old (hbproj_Θ x)
      have hnew_eq : η_til_new (Θ x) = η_til_new x := congrArg η_new (hbproj_Θ x)
      have h1 : 1 + η_til_old x ≠ 0 := hDen_old_ne x hx
      have h2 : 1 + η_til_new x ≠ 0 := hDen_new_ne x hx
      ext i; fin_cases i
      · rfl
      · rfl
      · change 1 - ((1 + η_til_new (Θ x)) / (1 + η_til_old (Θ x))) *
            (1 - (1 - ((1 + η_til_old x) / (1 + η_til_new x)) * (1 - x 2))) = x 2
        rw [hold_eq, hnew_eq]
        field_simp [h1, h2]
        ring

    have hRight_Θ : ∀ y ∈ closedCube3 1, Θ (Θ_inv y) = y := by
      intro y hy
      have hold_eq : η_til_old (Θ_inv y) = η_til_old y := congrArg η_old (hbproj_Θinv y)
      have hnew_eq : η_til_new (Θ_inv y) = η_til_new y := congrArg η_new (hbproj_Θinv y)
      have h1 : 1 + η_til_old y ≠ 0 := hDen_old_ne y hy
      have h2 : 1 + η_til_new y ≠ 0 := hDen_new_ne y hy
      ext i; fin_cases i
      · rfl
      · rfl
      · change 1 - ((1 + η_til_old (Θ_inv y)) / (1 + η_til_new (Θ_inv y))) *
            (1 - (1 - ((1 + η_til_new y) / (1 + η_til_old y)) * (1 - y 2))) = y 2
        rw [hold_eq, hnew_eq]
        field_simp [h1, h2]
        ring

    let P_new : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ -η_til_new x ≤ x 2}
    let P_old : Set R3 := {y : R3 | y ∈ closedCube3 1 ∧ -η_til_old y ≤ y 2}
    have hMaps_Θ_sub : Set.MapsTo Θ P_new P_old := by
      rintro x ⟨hx_cube, hx_sub⟩
      have hb := hTil_bounds x hx_cube
      have ha_pos : 0 < 1 + η_til_old x := by linarith [hb.1]
      have hb_pos : 0 < 1 + η_til_new x := by linarith [hb.1, hb.2.1]
      have hx2_le1 : x 2 ≤ 1 := (abs_le.mp (hx_cube 2)).2
      have h1mx_nn : 0 ≤ 1 - x 2 := by linarith
      have h1mx_le : 1 - x 2 ≤ 1 + η_til_new x := by linarith
      have hprod_nn : 0 ≤ ((1 + η_til_old x) / (1 + η_til_new x)) * (1 - x 2) :=
        mul_nonneg (div_nonneg (le_of_lt ha_pos) (le_of_lt hb_pos)) h1mx_nn
      have hprod_le : ((1 + η_til_old x) / (1 + η_til_new x)) * (1 - x 2) ≤ 1 + η_til_old x := by
        calc ((1 + η_til_old x) / (1 + η_til_new x)) * (1 - x 2)
            ≤ ((1 + η_til_old x) / (1 + η_til_new x)) * (1 + η_til_new x) :=
              mul_le_mul_of_nonneg_left h1mx_le (div_nonneg (le_of_lt ha_pos) (le_of_lt hb_pos))
          _ = 1 + η_til_old x := div_mul_cancel₀ _ (ne_of_gt hb_pos)
      have hΘ2_lo : -η_til_old x ≤ (Θ x) 2 := by
        change -η_til_old x ≤ 1 - ((1 + η_til_old x) / (1 + η_til_new x)) * (1 - x 2)
        linarith
      have hΘ2_hi : (Θ x) 2 ≤ 1 := by
        change 1 - ((1 + η_til_old x) / (1 + η_til_new x)) * (1 - x 2) ≤ 1
        linarith
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i
        · exact hx_cube 0
        · exact hx_cube 1
        · change |(Θ x) 2| ≤ 1
          exact abs_le.mpr ⟨by linarith [hb.2.1, hb.2.2], hΘ2_hi⟩
      · change -η_old (b_proj (Θ x)) ≤ (Θ x) 2
        rw [hbproj_Θ x]
        exact hΘ2_lo

    have hMaps_Θinv_sub : Set.MapsTo Θ_inv P_old P_new := by
      rintro y ⟨hy_cube, hy_sub⟩
      have hb := hTil_bounds y hy_cube
      have ha_pos : 0 < 1 + η_til_old y := by linarith [hb.1]
      have hb_pos : 0 < 1 + η_til_new y := by linarith [hb.1, hb.2.1]
      have hy2_le1 : y 2 ≤ 1 := (abs_le.mp (hy_cube 2)).2
      have h1my_nn : 0 ≤ 1 - y 2 := by linarith
      have h1my_le : 1 - y 2 ≤ 1 + η_til_old y := by linarith
      have hprod_nn : 0 ≤ ((1 + η_til_new y) / (1 + η_til_old y)) * (1 - y 2) :=
        mul_nonneg (div_nonneg (le_of_lt hb_pos) (le_of_lt ha_pos)) h1my_nn
      have hprod_le : ((1 + η_til_new y) / (1 + η_til_old y)) * (1 - y 2) ≤ 1 + η_til_new y := by
        calc ((1 + η_til_new y) / (1 + η_til_old y)) * (1 - y 2)
            ≤ ((1 + η_til_new y) / (1 + η_til_old y)) * (1 + η_til_old y) :=
              mul_le_mul_of_nonneg_left h1my_le (div_nonneg (le_of_lt hb_pos) (le_of_lt ha_pos))
          _ = 1 + η_til_new y := div_mul_cancel₀ _ (ne_of_gt ha_pos)
      have hΘ2_lo : -η_til_new y ≤ (Θ_inv y) 2 := by
        change -η_til_new y ≤ 1 - ((1 + η_til_new y) / (1 + η_til_old y)) * (1 - y 2)
        linarith
      have hΘ2_hi : (Θ_inv y) 2 ≤ 1 := by
        change 1 - ((1 + η_til_new y) / (1 + η_til_old y)) * (1 - y 2) ≤ 1
        linarith
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i
        · exact hy_cube 0
        · exact hy_cube 1
        · change |(Θ_inv y) 2| ≤ 1
          exact abs_le.mpr ⟨by linarith [hb.2.2], hΘ2_hi⟩
      · change -η_new (b_proj (Θ_inv y)) ≤ (Θ_inv y) 2
        rw [hbproj_Θinv y]
        exact hΘ2_lo

    have hSeamFix : ∀ p ∈ S_ext v, p.1 v = 0 →
        Θ (φ_hat p) = φ_hat p ∧ Θ_inv (φ_hat p) = φ_hat p := by
      intro p hp hpv0
      let x := φ_hat p
      have hx_cube : x ∈ closedCube3 1 := hMaps_φhat hp
      have hDich : x 2 = 1 ∨ η_til_new x = η_til_old x := by
        by_cases hpb : p.1 ∈ M.bdryCarrier
        · right
          dsimp [η_til_new, η_til_old, x]
          rw [(hBproj_bdry p hp.2 hpb).1]
          exact hEqZero p.1 hpb hpv0
        · rcases hp.1 with ⟨hpb', _⟩ | ⟨_, hp_zero⟩
          · exact False.elim (hpb hpb')
          · rw [Set.mem_singleton_iff] at hp_zero
            have hx_eq_φ : x = φ_v p.1 := by
              ext i; fin_cases i
              · exact (hφhat_coords p).1
              · exact (hφhat_coords p).2.1
              · change (φ_hat p) 2 = (φ_v p.1) 2
                rw [(hφhat_coords p).2.2, hp_zero, add_zero]
            have hx_H : x ∈ H_plus := hx_eq_φ ▸ hMaps_φv hp.2
            have hx_bdry1 : x ∈ closedCube3 1 \ openCube3 1 :=
              hx_eq_φ ▸ hLinkFwd p.1 hp.2 hpv0
            by_cases hx2 : x 2 = 1
            · exact Or.inl hx2
            · right
              have hx2_lt1 : x 2 < 1 := lt_of_le_of_ne (abs_le.mp (hx_cube 2)).2 hx2
              have hx2_abs_lt1 : |x 2| < 1 := by
                rw [abs_of_nonneg hx_H.2]; exact hx2_lt1
              have hx0_nop : x_0 x ∉ openCube3 1 := by
                intro ho
                apply hx_bdry1.2
                intro i
                fin_cases i
                · exact ho 0
                · exact ho 1
                · exact hx2_abs_lt1
              have hbv0 : (b_proj x) v = 0 := hLinkPush (x_0 x) (hMaps_x0 hx_cube) hx0_nop
              exact hEqZero (b_proj x) (hbproj_mem x hx_cube).2 hbv0
      rcases hDich with hx2 | hEqη
      · constructor
        · ext i; fin_cases i
          · rfl
          · rfl
          · change 1 - ((1 + η_til_old x) / (1 + η_til_new x)) * (1 - x 2) = x 2
            rw [hx2]; ring
        · ext i; fin_cases i
          · rfl
          · rfl
          · change 1 - ((1 + η_til_new x) / (1 + η_til_old x)) * (1 - x 2) = x 2
            rw [hx2]; ring
      · have h1 : 1 + η_til_old x ≠ 0 := hDen_old_ne x hx_cube
        constructor
        · ext i; fin_cases i
          · rfl
          · rfl
          · change 1 - ((1 + η_til_old x) / (1 + η_til_new x)) * (1 - x 2) = x 2
            rw [hEqη, div_self h1]; ring
        · ext i; fin_cases i
          · rfl
          · rfl
          · change 1 - ((1 + η_til_new x) / (1 + η_til_old x)) * (1 - x 2) = x 2
            rw [hEqη, div_self h1]; ring

    have hBotStar : ∀ b ∈ M.closedStar v, b ∈ M.bdryCarrier →
        ψ_hat (Θ (φ_hat (b, -η_new b))) = (b, -η_old b) := by
      intro b hb_star hb_bdry
      have hb_bds := hBounds b hb_bdry
      have hp_old : (b, -η_old b) ∈ S_ext v :=
        ⟨Or.inl ⟨hb_bdry, ⟨by linarith, by linarith⟩⟩, hb_star⟩
      have hb1 := hBproj_bdry (b, -η_new b) hb_star hb_bdry
      have hb2 := hBproj_bdry (b, -η_old b) hb_star hb_bdry
      have hΘ_eq : Θ (φ_hat (b, -η_new b)) = φ_hat (b, -η_old b) := by
        have hc_new := hφhat_coords (b, -η_new b)
        have hc_old := hφhat_coords (b, -η_old b)
        have hden : 1 + η_new b ≠ 0 := by linarith [hb_bds.1, hb_bds.2.1]
        ext i; fin_cases i
        · change (φ_hat (b, -η_new b)) 0 = (φ_hat (b, -η_old b)) 0
          rw [hc_new.1, hc_old.1]
        · change (φ_hat (b, -η_new b)) 1 = (φ_hat (b, -η_old b)) 1
          rw [hc_new.2.1, hc_old.2.1]
        · change 1 - ((1 + η_old (b_proj (φ_hat (b, -η_new b)))) /
              (1 + η_new (b_proj (φ_hat (b, -η_new b))))) *
              (1 - (φ_hat (b, -η_new b)) 2) = (φ_hat (b, -η_old b)) 2
          rw [hb1.1, hb1.2, hb2.2]
          have h1m : 1 - -η_new b = 1 + η_new b := by ring
          rw [h1m, div_mul_cancel₀ _ hden]
          ring
      rw [hΘ_eq, hLeft_hat (b, -η_old b) hp_old]

    let G : ((Fin M.n → ℝ) × ℝ) → ((Fin M.n → ℝ) × ℝ) :=
      fun p => if p ∈ S_ext v then ψ_hat (Θ (φ_hat p)) else p
    let G_inv : ((Fin M.n → ℝ) × ℝ) → ((Fin M.n → ℝ) × ℝ) :=
      fun q => if q ∈ S_ext v then ψ_hat (Θ_inv (φ_hat q)) else q
    let Z_zero : Set ((Fin M.n → ℝ) × ℝ) := {p | p.1 v = 0}
    have hClosedZ : IsClosed Z_zero :=
      isClosed_eq ((continuous_apply v).comp continuous_fst) continuous_const
    have hSplitMof : ∀ η : (Fin M.n → ℝ) → ℝ,
        M_of η = (M_of η ∩ S_ext v) ∪ (M_of η ∩ Z_zero) := by
      intro η
      ext p
      constructor
      · intro hp
        have hp_carr : p.1 ∈ M.carrier := (hMextProps p (hMof_sub η hp)).1
        rcases hCarrOrZero p.1 hp_carr v with hstar | hv0
        · exact Or.inl ⟨hp, ⟨hMof_sub η hp, hstar⟩⟩
        · exact Or.inr ⟨hp, hv0⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp

    have hMaps_φhat_new : Set.MapsTo φ_hat (M_of η_new ∩ S_ext v) P_new := by
      rintro p ⟨hp_mof, hp_sext⟩
      exact ⟨hMaps_φhat hp_sext,
        (hSublevelPhiHat η_new (fun b hb => by have h := hBounds b hb; linarith [h.1, h.2.1])
          p hp_sext).mp hp_mof⟩
    have hMaps_φhat_old : Set.MapsTo φ_hat (M_of η_old ∩ S_ext v) P_old := by
      rintro q ⟨hq_mof, hq_sext⟩
      exact ⟨hMaps_φhat hq_sext,
        (hSublevelPhiHat η_old (fun b hb => (hBounds b hb).1) q hq_sext).mp hq_mof⟩

    have hCont_G_star : ContinuousOn G (M_of η_new ∩ S_ext v) := by
      have hComp : ContinuousOn (fun p => ψ_hat (Θ (φ_hat p))) (M_of η_new ∩ S_ext v) :=
        hCont_ψhat.comp
          ((hCont_Θ.mono (fun _ hx => hx.1)).comp (hCont_φhat.mono Set.inter_subset_right)
            hMaps_φhat_new)
          (fun p hp => (hMaps_Θ_sub (hMaps_φhat_new hp)).1)
      exact hComp.congr (fun p hp => if_pos hp.2)

    have hCont_G_zero : ContinuousOn G (M_of η_new ∩ Z_zero) := by
      refine continuousOn_id.congr (fun p ⟨_, hpv0⟩ => ?_)
      dsimp only [G]
      by_cases hp_s : p ∈ S_ext v
      · rw [if_pos hp_s, (hSeamFix p hp_s hpv0).1, hLeft_hat p hp_s]; rfl
      · exact if_neg hp_s

    have hCont_G : ContinuousOn G (M_of η_new) := by
      rw [hSplitMof η_new]
      exact hCont_G_star.union_of_isClosed hCont_G_zero
        ((hClosedMof hCont_new).inter (hClosedSext v))
        ((hClosedMof hCont_new).inter hClosedZ)

    have hCont_Ginv_star : ContinuousOn G_inv (M_of η_old ∩ S_ext v) := by
      have hComp : ContinuousOn (fun q => ψ_hat (Θ_inv (φ_hat q))) (M_of η_old ∩ S_ext v) :=
        hCont_ψhat.comp
          ((hCont_Θinv.mono (fun _ hy => hy.1)).comp (hCont_φhat.mono Set.inter_subset_right)
            hMaps_φhat_old)
          (fun q hq => (hMaps_Θinv_sub (hMaps_φhat_old hq)).1)
      exact hComp.congr (fun q hq => if_pos hq.2)

    have hCont_Ginv_zero : ContinuousOn G_inv (M_of η_old ∩ Z_zero) := by
      refine continuousOn_id.congr (fun q ⟨_, hqv0⟩ => ?_)
      dsimp only [G_inv]
      by_cases hq_s : q ∈ S_ext v
      · rw [if_pos hq_s, (hSeamFix q hq_s hqv0).2, hLeft_hat q hq_s]; rfl
      · exact if_neg hq_s

    have hCont_Ginv : ContinuousOn G_inv (M_of η_old) := by
      rw [hSplitMof η_old]
      exact hCont_Ginv_star.union_of_isClosed hCont_Ginv_zero
        ((hClosedMof hCont_old).inter (hClosedSext v))
        ((hClosedMof hCont_old).inter hClosedZ)

    have hMaps_G : Set.MapsTo G (M_of η_new) (M_of η_old) := by
      intro p hp
      by_cases hp_s : p ∈ S_ext v
      · dsimp only [G]
        rw [if_pos hp_s]
        have hΘp : Θ (φ_hat p) ∈ P_old := hMaps_Θ_sub (hMaps_φhat_new ⟨hp, hp_s⟩)
        exact (hSublevelPsiHat η_old (fun b hb => (hBounds b hb).1) _ hΘp.1).mpr hΘp.2
      · dsimp only [G]
        rw [if_neg hp_s]
        have hp_ext : p ∈ M_ext := hMof_sub η_new hp
        have hp_nstar : p.1 ∉ M.closedStar v := fun hst => hp_s ⟨hp_ext, hst⟩
        have hpv0 : p.1 v = 0 :=
          (hCarrOrZero p.1 (hMextProps p hp_ext).1 v).resolve_left hp_nstar
        rcases hp with ⟨⟨hpb, hp_Icc⟩, hle⟩ | hp_carr
        · left
          refine ⟨⟨hpb, hp_Icc⟩, ?_⟩
          change -η_old p.1 ≤ p.2
          rw [← hEqZero p.1 hpb hpv0]
          exact hle
        · exact Or.inr hp_carr

    have hMaps_Ginv : Set.MapsTo G_inv (M_of η_old) (M_of η_new) := by
      intro q hq
      by_cases hq_s : q ∈ S_ext v
      · dsimp only [G_inv]
        rw [if_pos hq_s]
        have hΘq : Θ_inv (φ_hat q) ∈ P_new := hMaps_Θinv_sub (hMaps_φhat_old ⟨hq, hq_s⟩)
        exact (hSublevelPsiHat η_new
          (fun b hb => by have h := hBounds b hb; linarith [h.1, h.2.1]) _ hΘq.1).mpr hΘq.2
      · dsimp only [G_inv]
        rw [if_neg hq_s]
        have hq_ext : q ∈ M_ext := hMof_sub η_old hq
        have hq_nstar : q.1 ∉ M.closedStar v := fun hst => hq_s ⟨hq_ext, hst⟩
        have hqv0 : q.1 v = 0 :=
          (hCarrOrZero q.1 (hMextProps q hq_ext).1 v).resolve_left hq_nstar
        rcases hq with ⟨⟨hqb, hq_Icc⟩, hle⟩ | hq_carr
        · left
          refine ⟨⟨hqb, hq_Icc⟩, ?_⟩
          change -η_new q.1 ≤ q.2
          rw [hEqZero q.1 hqb hqv0]
          exact hle
        · exact Or.inr hq_carr

    have hLeft_G : ∀ p ∈ M_of η_new, G_inv (G p) = p := by
      intro p hp
      by_cases hp_s : p ∈ S_ext v
      · have hΘp : Θ (φ_hat p) ∈ P_old := hMaps_Θ_sub (hMaps_φhat_new ⟨hp, hp_s⟩)
        have hGp_s : ψ_hat (Θ (φ_hat p)) ∈ S_ext v := hMaps_ψhat hΘp.1
        dsimp only [G, G_inv]
        rw [if_pos hp_s, if_pos hGp_s, hRight_hat _ hΘp.1, hLeft_Θ _ (hMaps_φhat hp_s),
          hLeft_hat p hp_s]
      · dsimp only [G, G_inv]
        rw [if_neg hp_s, if_neg hp_s]

    have hRight_G : ∀ q ∈ M_of η_old, G (G_inv q) = q := by
      intro q hq
      by_cases hq_s : q ∈ S_ext v
      · have hΘq : Θ_inv (φ_hat q) ∈ P_new := hMaps_Θinv_sub (hMaps_φhat_old ⟨hq, hq_s⟩)
        have hGq_s : ψ_hat (Θ_inv (φ_hat q)) ∈ S_ext v := hMaps_ψhat hΘq.1
        dsimp only [G, G_inv]
        rw [if_pos hq_s, if_pos hGq_s, hRight_hat _ hΘq.1, hRight_Θ _ (hMaps_φhat hq_s),
          hLeft_hat q hq_s]
      · dsimp only [G, G_inv]
        rw [if_neg hq_s, if_neg hq_s]

    have hBot_G : ∀ b ∈ M.bdryCarrier, G (b, -η_new b) = (b, -η_old b) := by
      intro b hb
      have hb_bds := hBounds b hb
      by_cases hb_star : b ∈ M.closedStar v
      · have hp_s : (b, -η_new b) ∈ S_ext v :=
          ⟨Or.inl ⟨hb, ⟨by linarith, by linarith⟩⟩, hb_star⟩
        dsimp only [G]
        rw [if_pos hp_s]
        exact hBotStar b hb_star hb
      · have hp_ns : (b, -η_new b) ∉ S_ext v := fun hs => hb_star hs.2
        have hbv0 : b v = 0 := (hCarrOrZero b (hBdrySubCarr hb) v).resolve_left hb_star
        dsimp only [G]
        rw [if_neg hp_ns, hEqZero b hb hbv0]

    exact ⟨G, G_inv, hCont_G, hCont_Ginv, hMaps_G, hMaps_Ginv, hLeft_G, hRight_G, hBot_G⟩

  let etaList : List (Fin M.n) → (Fin M.n → ℝ) → ℝ :=
    fun L w => (1 / 2 : ℝ) * (L.map (fun v => w v)).sum

  have hCont_eta : ∀ L : List (Fin M.n), Continuous (etaList L) := by
    intro L
    have hSum : Continuous (fun w : Fin M.n → ℝ => (L.map (fun v => w v)).sum) := by
      induction L with
      | nil => exact continuous_const
      | cons v vs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (continuous_apply v).add ih
    exact continuous_const.mul hSum

  have hBounds_eta : ∀ L : List (Fin M.n), L.Nodup →
      ∀ w ∈ M.carrier, 0 ≤ etaList L w ∧ etaList L w ≤ 1 / 2 := by
    intro L hNodup w hw
    obtain ⟨hnn, hsum⟩ := hCarrProps w hw
    have hEqSum : (L.map (fun v => w v)).sum = L.toFinset.sum (fun v => w v) :=
      (List.sum_toFinset (fun v => w v) hNodup).symm
    have h0 : 0 ≤ L.toFinset.sum (fun v => w v) := Finset.sum_nonneg (fun v _ => hnn v)
    have h1 : L.toFinset.sum (fun v => w v) ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg hnn).trans (le_of_eq hsum)
    dsimp [etaList]
    rw [hEqSum]
    exact ⟨by linarith, by linarith⟩

  have hCons_eta : ∀ (v : Fin M.n) (vs : List (Fin M.n)) (w : Fin M.n → ℝ),
      etaList (v :: vs) w = (1 / 2 : ℝ) * w v + etaList vs w := by
    intro v vs w
    dsimp [etaList]
    simp only [List.map_cons, List.sum_cons]
    ring

  have hListInd : ∀ (L : List (Fin M.n)), L.Nodup → (∀ v ∈ L, IsBdryVert v) →
      ∃ (F_L : ((Fin M.n → ℝ) × ℝ) → (Fin M.n → ℝ))
        (F_L_inv : (Fin M.n → ℝ) → ((Fin M.n → ℝ) × ℝ)),
        ContinuousOn F_L (M_of (etaList L)) ∧
        ContinuousOn F_L_inv M.carrier ∧
        Set.MapsTo F_L (M_of (etaList L)) M.carrier ∧
        Set.MapsTo F_L_inv M.carrier (M_of (etaList L)) ∧
        (∀ p ∈ M_of (etaList L), F_L_inv (F_L p) = p) ∧
        (∀ w ∈ M.carrier, F_L (F_L_inv w) = w) ∧
        (∀ b ∈ M.bdryCarrier, F_L (b, -etaList L b) = b) := by
    intro L
    induction L with
    | nil =>
      intro _ _
      have hEtaNil : ∀ w : Fin M.n → ℝ, etaList [] w = 0 := fun _ => by simp [etaList]
      have hM0_sub : M_of (etaList []) ⊆ M.carrier ×ˢ {(0 : ℝ)} := by
        rintro p (⟨⟨hpb, hp_Icc⟩, hle⟩ | hp_carr)
        · change -etaList [] p.1 ≤ p.2 at hle
          rw [hEtaNil p.1, neg_zero] at hle
          exact ⟨hBdrySubCarr hpb, Set.mem_singleton_iff.mpr (le_antisymm hp_Icc.2 hle)⟩
        · exact hp_carr
      refine ⟨Prod.fst, fun w => (w, (0 : ℝ)),
        continuous_fst.continuousOn,
        (continuous_id.prodMk continuous_const).continuousOn,
        fun p hp => (hM0_sub hp).1,
        fun w hw => Or.inr ⟨hw, Set.mem_singleton 0⟩,
        ?_, fun _ _ => rfl, fun _ _ => rfl⟩
      intro p hp
      have hp0 : p.2 = 0 := Set.mem_singleton_iff.mp (hM0_sub hp).2
      exact Prod.ext rfl hp0.symm
    | cons v vs ih =>
      intro hNodup hAllBdry
      obtain ⟨_, hvs_nodup⟩ := List.nodup_cons.mp hNodup
      have hv_bdry : IsBdryVert v := hAllBdry v (List.mem_cons.mpr (Or.inl rfl))
      obtain ⟨F_vs, F_vs_inv, hCont_Fvs, hCont_Fvsinv, hMaps_Fvs, hMaps_Fvsinv,
          hLeft_Fvs, hRight_Fvs, hBot_Fvs⟩ :=
        ih hvs_nodup (fun u hu => hAllBdry u (List.mem_cons.mpr (Or.inr hu)))
      obtain ⟨G_v, G_v_inv, hCont_Gv, hCont_Gvinv, hMaps_Gv, hMaps_Gvinv,
          hLeft_Gv, hRight_Gv, hBot_Gv⟩ :=
        hSingleStep v hv_bdry (etaList vs) (etaList (v :: vs))
          (hCont_eta vs) (hCont_eta (v :: vs))
          (fun b hb => by
            have hb_carr := hBdrySubCarr hb
            have hnn_v : 0 ≤ b v := (hCarrProps b hb_carr).1 v
            have hb_vs := hBounds_eta vs hvs_nodup b hb_carr
            have hb_cons := hBounds_eta (v :: vs) hNodup b hb_carr
            refine ⟨hb_vs.1, ?_, by linarith [hb_cons.2]⟩
            rw [hCons_eta]
            linarith)
          (fun b _ hbv0 => by rw [hCons_eta, hbv0, mul_zero, zero_add])
      refine ⟨F_vs ∘ G_v, G_v_inv ∘ F_vs_inv,
        hCont_Fvs.comp hCont_Gv hMaps_Gv,
        hCont_Gvinv.comp hCont_Fvsinv hMaps_Fvsinv,
        hMaps_Fvs.comp hMaps_Gv,
        hMaps_Gvinv.comp hMaps_Fvsinv,
        ?_, ?_, ?_⟩
      · intro p hp
        dsimp only [Function.comp_apply]
        rw [hLeft_Fvs (G_v p) (hMaps_Gv hp), hLeft_Gv p hp]
      · intro w hw
        dsimp only [Function.comp_apply]
        rw [hRight_Gv (F_vs_inv w) (hMaps_Fvsinv hw), hRight_Fvs w hw]
      · intro b hb
        dsimp only [Function.comp_apply]
        rw [hBot_Gv b hb, hBot_Fvs b hb]

  let bdryVerts : List (Fin M.n) :=
    (List.finRange M.n).filter (fun v => decide (IsBdryVert v))
  have hNodup_bv : bdryVerts.Nodup := (List.nodup_finRange M.n).filter _
  have hMem_bv : ∀ v : Fin M.n, v ∈ bdryVerts ↔ IsBdryVert v := by
    intro v
    simp [bdryVerts, List.mem_finRange]

  have hEtaHalf : ∀ b ∈ M.bdryCarrier, etaList bdryVerts b = 1 / 2 := by
    rintro b ⟨f, hf_bdry, hb_f⟩
    have hEqSum : (bdryVerts.map (fun v => b v)).sum = bdryVerts.toFinset.sum (fun v => b v) :=
      (List.sum_toFinset (fun v => b v) hNodup_bv).symm
    have hSum1 : bdryVerts.toFinset.sum (fun v => b v) = ∑ v : Fin M.n, b v := by
      refine Finset.sum_subset (Finset.subset_univ _) (fun v _ hv_nmem => ?_)
      rw [List.mem_toFinset, hMem_bv] at hv_nmem
      exact hb_f.2.2 v (fun hv_f => hv_nmem ⟨f, hf_bdry, hv_f⟩)
    dsimp [etaList]
    rw [hEqSum, hSum1, hb_f.2.1, mul_one]

  obtain ⟨F_bv, F_bv_inv, hCont_Fbv, hCont_Fbvinv, hMaps_Fbv, hMaps_Fbvinv,
      hLeft_Fbv, hRight_Fbv, hBot_Fbv⟩ :=
    hListInd bdryVerts hNodup_bv (fun v hv => (hMem_bv v).mp hv)

  let S_half : ((Fin M.n → ℝ) × ℝ) → ((Fin M.n → ℝ) × ℝ) :=
    fun p => (p.1, (1 / 2 : ℝ) * p.2)
  let S_dbl : ((Fin M.n → ℝ) × ℝ) → ((Fin M.n → ℝ) × ℝ) :=
    fun q => (q.1, (2 : ℝ) * q.2)
  have hCont_Shalf : Continuous S_half :=
    continuous_fst.prodMk (continuous_const.mul continuous_snd)
  have hCont_Sdbl : Continuous S_dbl :=
    continuous_fst.prodMk (continuous_const.mul continuous_snd)
  have hLeft_S : ∀ p : (Fin M.n → ℝ) × ℝ, S_dbl (S_half p) = p :=
    fun p => Prod.ext rfl (by dsimp [S_half, S_dbl]; ring)
  have hRight_S : ∀ q : (Fin M.n → ℝ) × ℝ, S_half (S_dbl q) = q :=
    fun q => Prod.ext rfl (by dsimp [S_half, S_dbl]; ring)

  have hMaps_Shalf : Set.MapsTo S_half M_ext (M_of (etaList bdryVerts)) := by
    rintro p (⟨hpb, hp_Icc⟩ | ⟨hp_carr, hp_zero⟩)
    · left
      refine ⟨⟨hpb, ⟨by dsimp [S_half]; linarith [hp_Icc.1],
                     by dsimp [S_half]; linarith [hp_Icc.2]⟩⟩, ?_⟩
      change -etaList bdryVerts p.1 ≤ (1 / 2 : ℝ) * p.2
      rw [hEtaHalf p.1 hpb]
      linarith [hp_Icc.1]
    · right
      rw [Set.mem_singleton_iff] at hp_zero
      exact ⟨hp_carr, Set.mem_singleton_iff.mpr (by dsimp [S_half]; rw [hp_zero, mul_zero])⟩

  have hMaps_Sdbl : Set.MapsTo S_dbl (M_of (etaList bdryVerts)) M_ext := by
    rintro q (⟨⟨hqb, hq_Icc⟩, hle⟩ | ⟨hq_carr, hq_zero⟩)
    · left
      change -etaList bdryVerts q.1 ≤ q.2 at hle
      rw [hEtaHalf q.1 hqb] at hle
      exact ⟨hqb, ⟨by dsimp [S_dbl]; linarith, by dsimp [S_dbl]; linarith [hq_Icc.2]⟩⟩
    · right
      rw [Set.mem_singleton_iff] at hq_zero
      exact ⟨hq_carr, Set.mem_singleton_iff.mpr (by dsimp [S_dbl]; rw [hq_zero, mul_zero])⟩

  let H_col : ((Fin M.n → ℝ) × ℝ) → (Fin M.n → ℝ) := F_bv ∘ S_half
  let H_col_inv : (Fin M.n → ℝ) → ((Fin M.n → ℝ) × ℝ) := S_dbl ∘ F_bv_inv

  have hLeft_Hcol : ∀ p ∈ M_ext, H_col_inv (H_col p) = p := by
    intro p hp
    dsimp only [H_col, H_col_inv, Function.comp_apply]
    rw [hLeft_Fbv (S_half p) (hMaps_Shalf hp), hLeft_S p]

  have hRight_Hcol : ∀ w ∈ M.carrier, H_col (H_col_inv w) = w := by
    intro w hw
    dsimp only [H_col, H_col_inv, Function.comp_apply]
    rw [hRight_S (F_bv_inv w), hRight_Fbv w hw]

  have hFixBdry_Hcol : ∀ b ∈ M.bdryCarrier, H_col (b, -1) = b := by
    intro b hb
    dsimp only [H_col, S_half, Function.comp_apply]
    have h12 : (1 / 2 : ℝ) * (-1 : ℝ) = -etaList bdryVerts b := by
      rw [hEtaHalf b hb]; ring
    rw [h12]
    exact hBot_Fbv b hb

  refine ⟨H_col, H_col_inv,
    hCont_Fbv.comp hCont_Shalf.continuousOn hMaps_Shalf,
    hCont_Sdbl.continuousOn.comp hCont_Fbvinv hMaps_Fbvinv,
    hMaps_Fbv.comp hMaps_Shalf,
    hMaps_Sdbl.comp hMaps_Fbvinv,
    hLeft_Hcol,
    hRight_Hcol,
    hFixBdry_Hcol,
    ?_⟩
  intro p hp
  constructor
  · intro hb_img
    let b := H_col p
    have hq_ext : (b, (-1 : ℝ)) ∈ M_ext :=
      Or.inl ⟨hb_img, ⟨le_rfl, by norm_num⟩⟩
    have hEq_img : H_col p = H_col (b, -1) := (hFixBdry_Hcol b hb_img).symm
    have hp_eq : p = (b, -1) := by
      calc p = H_col_inv (H_col p) := (hLeft_Hcol p hp).symm
        _ = H_col_inv (H_col (b, -1)) := by rw [hEq_img]
        _ = (b, -1) := hLeft_Hcol (b, -1) hq_ext
    exact ⟨by rw [hp_eq]; exact hb_img, congrArg Prod.snd hp_eq⟩
  · rintro ⟨hpb, hp2⟩
    have hp_eq : p = (p.1, -1) := Prod.ext rfl hp2
    rw [hp_eq, hFixBdry_Hcol p.1 hpb]
    exact hpb

